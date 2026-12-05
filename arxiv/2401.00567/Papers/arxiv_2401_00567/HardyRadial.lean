module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.Defs
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Hardy Pointwise Bounds, Boundary Algebra, and Radial $L^r$ Convergence (`arXiv:2401.00567`, §3)

Formalizes the foundational Hardy-space machinery used throughout Section 3 of el Houcein el
Abdalaoui and Michael Lin:
- Circle rotations $\theta_\alpha(t) \equiv t + 2\pi\alpha \pmod{2\pi}$ on $(0, 2\pi]$, Hardy
  coboundary range $(I - T)H^r(\mathbb{T})$, and its $L^r(\mathbb{T})$-metric closure;
- `hardy_pointwise_bound` (`Lemma \ref{MSO}`, Zygmund Vol. I, Ch. VII, pp. 284–285): pointwise
  growth bound $|F(z)| \le M / (1 - R)^{1/r}$ for $F \in H^r(\mathbb{D})$ ($0 < r < 1$);
- Monotonicity of circle $L^r$ means, $L^r(\mathbb{T})$ integrability of radial limits, vector-space
  and Koopman invariance of $H^r(\mathbb{T})$, membership of $(1 - e^{it})^{-1} \in H^r(\mathbb{T})$
  for all $0 < r < 1$, and radial $L^r$ convergence $\lim_{R \to 1^-} d_r(F(R e^{i\cdot}), f) = 0$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2401_00567

section CircleRotationAndHardyCoboundary

/-- Circle rotation $\theta_\alpha(t) \equiv t + 2\pi\alpha \pmod{2\pi}$ on $(0, 2\pi]$
representing $T_\alpha$ on $(\mathbb{R}, \mathrm{circleMeasure})$. -/
@[expose] noncomputable def circleRot (α : ℝ) (t : ℝ) : ℝ :=
  toIocMod Real.two_pi_pos 0 (t + 2 * Real.pi * α)

theorem circleRot_def (α : ℝ) (t : ℝ) :
    circleRot α t = toIocMod Real.two_pi_pos 0 (t + 2 * Real.pi * α) := rfl

theorem circleRot_mem_Ioc (α t : ℝ) : circleRot α t ∈ Set.Ioc 0 (2 * Real.pi) := by
  simpa [circleRot] using toIocMod_mem_Ioc Real.two_pi_pos 0 (t + 2 * Real.pi * α)

theorem circleRot_periodic (α : ℝ) : Function.Periodic (circleRot α) (2 * Real.pi) := fun t ↦ by
  simp only [circleRot]; rw [add_right_comm]; exact toIocMod_periodic Real.two_pi_pos 0 _

theorem measurable_circleRot (α : ℝ) : Measurable (circleRot α) := by
  rw [show circleRot α = fun t : ℝ ↦ 2 * Real.pi -
      Int.fract ((2 * Real.pi - (t + 2 * Real.pi * α)) / (2 * Real.pi)) * (2 * Real.pi) from
    funext fun t ↦ by simp [circleRot, toIocMod_eq_sub_fract_mul]]
  exact measurable_const.sub ((measurable_fract.comp
    ((measurable_const.sub (measurable_id.add_const _)).div_const _)).mul_const _)

theorem exists_circleRot_eq_add_zsmul (α t : ℝ) :
    ∃ m : ℤ, circleRot α t = t + 2 * Real.pi * α + (m : ℝ) * (2 * Real.pi) := by
  refine ⟨-toIocDiv Real.two_pi_pos 0 (t + 2 * Real.pi * α), ?_⟩
  have h := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (t + 2 * Real.pi * α)
  rw [zsmul_eq_mul] at h; dsimp [circleRot]; push_cast; linarith

theorem exists_circleRot_iterate_eq_add_zsmul (α : ℝ) (k : ℕ) (t : ℝ) :
    ∃ m : ℤ,
      (circleRot α)^[k] t = t + (k : ℝ) * (2 * Real.pi * α) + (m : ℝ) * (2 * Real.pi) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
      obtain ⟨m₁, hm₁⟩ := ih
      obtain ⟨m₂, hm₂⟩ := exists_circleRot_eq_add_zsmul α ((circleRot α)^[k] t)
      refine ⟨m₁ + m₂, ?_⟩
      rw [Function.iterate_succ_apply', hm₂, hm₁]; push_cast; ring

private lemma exp_add_int_mul_two_pi (x : ℝ) (m : ℤ) :
    Complex.exp (((x + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add,
    show ((((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I)
      by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exp_circleRot (α t : ℝ) :
    Complex.exp ((circleRot α t : ℂ) * Complex.I) =
      Complex.exp (((t + 2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨m, hm⟩ := exists_circleRot_eq_add_zsmul α t; rw [hm]; exact exp_add_int_mul_two_pi _ m

theorem exp_circleRot_iterate (α : ℝ) (k : ℕ) (t : ℝ) :
    Complex.exp (((circleRot α)^[k] t : ℂ) * Complex.I) =
      Complex.exp (((t + (k : ℝ) * (2 * Real.pi * α) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨m, hm⟩ := exists_circleRot_iterate_eq_add_zsmul α k t; rw [hm]
  exact exp_add_int_mul_two_pi _ m

theorem periodic_comp_circleRot {E : Type*} {f : ℝ → E}
    (hf : Function.Periodic f (2 * Real.pi)) (α t : ℝ) :
    f (circleRot α t) = f (t + 2 * Real.pi * α) := by
  obtain ⟨m, hm⟩ := exists_circleRot_eq_add_zsmul α t; rw [hm]
  exact (hf.int_mul m) (t + 2 * Real.pi * α)

theorem periodic_koopman_circleRot_iterate_eval {E : Type*} {f : ℝ → E}
    (hf : Function.Periodic f (2 * Real.pi)) (α : ℝ) (k : ℕ) (t : ℝ) :
    (koopman (circleRot α))^[k] f t = f (t + (k : ℝ) * (2 * Real.pi * α)) := by
  rw [koopman_iterate_apply]
  obtain ⟨m, hm⟩ := exists_circleRot_iterate_eq_add_zsmul α k t; rw [hm]
  exact (hf.int_mul m) (t + (k : ℝ) * (2 * Real.pi * α))

/-- The Hardy coboundary range $(I - T)H^r(\mathbb{T})$ up to `circleMeasure`-a.e. equality. -/
@[expose] def hardyCoboundarySet (θ : ℝ → ℝ) (r : ℝ) : Set (ℝ → ℂ) :=
  {f : ℝ → ℂ | ∃ g, MemCircleHardy r g ∧ Function.Periodic g (2 * Real.pi) ∧
    ∀ᵐ t ∂circleMeasure, f t = g t - koopman θ g t}

theorem hardyCoboundarySet_def (θ : ℝ → ℝ) (r : ℝ) :
    hardyCoboundarySet θ r =
      {f : ℝ → ℂ | ∃ g, MemCircleHardy r g ∧ Function.Periodic g (2 * Real.pi) ∧
        ∀ᵐ t ∂circleMeasure, f t = g t - koopman θ g t} :=
  rfl

@[simp]
theorem mem_hardyCoboundarySet_iff {θ : ℝ → ℝ} {r : ℝ} {f : ℝ → ℂ} :
    f ∈ hardyCoboundarySet θ r ↔
      ∃ g, MemCircleHardy r g ∧ Function.Periodic g (2 * Real.pi) ∧
        ∀ᵐ t ∂circleMeasure, f t = g t - koopman θ g t := Iff.rfl

/-- Membership in the $L^r(\mathbb{T})$-metric closure $\overline{(I - T)H^r(\mathbb{T})}$. -/
@[expose] def InHardycoboundaryClosure (θ : ℝ → ℝ) (r : ℝ) (f : ℝ → ℂ) : Prop :=
  MemLr circleMeasure r f ∧ ∀ ε > 0, ∃ h ∈ hardyCoboundarySet θ r,
    Integrable (fun t ↦ ‖f t - h t‖ ^ r) circleMeasure ∧ lrDist circleMeasure r f h < ε

theorem inHardycoboundaryClosure_def (θ : ℝ → ℝ) (r : ℝ) (f : ℝ → ℂ) :
    InHardycoboundaryClosure θ r f ↔
      MemLr circleMeasure r f ∧ ∀ ε > 0, ∃ h ∈ hardyCoboundarySet θ r,
        Integrable (fun t ↦ ‖f t - h t‖ ^ r) circleMeasure ∧
          lrDist circleMeasure r f h < ε := Iff.rfl

theorem inHardycoboundaryClosure_iff {θ : ℝ → ℝ} {r : ℝ} {f : ℝ → ℂ} :
    InHardycoboundaryClosure θ r f ↔
      MemLr circleMeasure r f ∧ ∀ ε > 0, ∃ h ∈ hardyCoboundarySet θ r,
        Integrable (fun t ↦ ‖f t - h t‖ ^ r) circleMeasure ∧
          lrDist circleMeasure r f h < ε := Iff.rfl

theorem InHardycoboundaryClosure.memLr {θ : ℝ → ℝ} {r : ℝ} {f : ℝ → ℂ}
    (h : InHardycoboundaryClosure θ r f) : MemLr circleMeasure r f := h.1

theorem exp_circle_periodic (t : ℝ) :
    Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    simpa [mul_comm] using Complex.exp_two_pi_mul_I
  rw [h2pi, mul_one]

theorem integral_circleMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ t, f t ∂circleMeasure = (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  rw [circleMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

theorem integral_circleMeasure_real_eq (f : ℝ → ℝ) :
    ∫ t, f t ∂circleMeasure = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  rw [integral_circleMeasure_eq, smul_eq_mul]

theorem integral_circleMeasure_add_const_of_periodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Function.Periodic f (2 * Real.pi)) (c : ℝ) :
    ∫ t, f (t + c) ∂circleMeasure = ∫ t, f t ∂circleMeasure := by
  rw [integral_circleMeasure_eq, integral_circleMeasure_eq]
  congr 1
  rw [intervalIntegral.integral_comp_add_right, add_comm (2 * Real.pi) c]
  simpa using hf.intervalIntegral_add_eq c 0

theorem circleMeasure_eq_zero_iff {S : Set ℝ} :
    circleMeasure S = 0 ↔ volume (S ∩ Set.Ioc 0 (2 * Real.pi)) = 0 := by
  rw [circleMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero,
    Measure.restrict_apply' measurableSet_Ioc, ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (not_le.mpr (inv_pos.mpr Real.two_pi_pos)), Or.inr⟩

theorem ae_circleMeasure_add_const_of_periodic {p : ℝ → Prop}
    (hp : ∀ t, p (t + 2 * Real.pi) ↔ p t)
    (hae : ∀ᵐ t ∂circleMeasure, p t) (c : ℝ) :
    ∀ᵐ t ∂circleMeasure, p (t + c) := by
  rw [ae_iff, circleMeasure_eq_zero_iff] at hae ⊢
  have hp_z : ∀ (k : ℤ) (t : ℝ), p (t + (k : ℝ) * (2 * Real.pi)) ↔ p t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ k ih =>
        intro t
        have h1 : t + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (t + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [h1, hp]
        exact ih t
    | pred k ih =>
        intro t
        have h1 : t + ((-k : ℤ) : ℝ) * (2 * Real.pi) =
            (t + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        have h2 := hp (t + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi))
        rw [← h1] at h2
        exact h2.symm.trans (ih t)
  have hvol_zero : volume {t : ℝ | ¬ p t} = 0 := by
    have huniv : {t : ℝ | ¬ p t} =
        ⋃ k : ℤ, ({t : ℝ | ¬ p t} ∩ Set.Ioc ((k : ℝ) * (2 * Real.pi))
          (((k : ℝ) + 1) * (2 * Real.pi))) := by
      ext t
      simp only [mem_iUnion, mem_inter_iff, mem_Ioc]
      refine ⟨fun ht ↦ ⟨⌈t / (2 * Real.pi)⌉ - 1, ht, ?_, ?_⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
      · have hlt : ((⌈t / (2 * Real.pi)⌉ - 1 : ℤ) : ℝ) < t / (2 * Real.pi) := by
          push_cast; linarith [Int.ceil_lt_add_one (t / (2 * Real.pi))]
        exact (lt_div_iff₀ Real.two_pi_pos).mp hlt
      · have hle : t / (2 * Real.pi) ≤ (((⌈t / (2 * Real.pi)⌉ - 1 : ℤ) : ℝ) + 1) := by
          push_cast; linarith [Int.le_ceil (t / (2 * Real.pi))]
        exact (div_le_iff₀ Real.two_pi_pos).mp hle
    rw [huniv]
    refine measure_iUnion_null fun k ↦ ?_
    have hsub : {t : ℝ | ¬ p t} ∩ Set.Ioc ((k : ℝ) * (2 * Real.pi))
        (((k : ℝ) + 1) * (2 * Real.pi)) ⊆
        (fun x : ℝ ↦ x + -((k : ℝ) * (2 * Real.pi))) ⁻¹'
          ({t : ℝ | ¬ p t} ∩ Set.Ioc 0 (2 * Real.pi)) := by
      rintro t ⟨ht, hlo, hhi⟩
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Ioc]
      refine ⟨fun hp_sub ↦ ?_, ?_, ?_⟩
      · have htmp := (hp_z k (t + -((k : ℝ) * (2 * Real.pi)))).mpr hp_sub
        rw [neg_add_cancel_right] at htmp
        exact ht htmp
      · linarith
      · linarith
    exact measure_mono_null hsub (by rw [measure_preimage_add_right]; exact hae)
  have hsub : {t : ℝ | ¬ p (t + c)} ∩ Set.Ioc 0 (2 * Real.pi) ⊆
      (fun t : ℝ ↦ t + c) ⁻¹' {t : ℝ | ¬ p t} := fun _ ht ↦ ht.1
  exact measure_mono_null hsub (by rw [measure_preimage_add_right]; exact hvol_zero)

end CircleRotationAndHardyCoboundary

section HardyPointwiseAndRadialBounds

open MeromorphicOn in
private lemma blaschke_factor_normSq_diff (ρ₀ : ℝ) (u w : ℂ) :
    Complex.normSq ((ρ₀ : ℂ) ^ 2 - starRingEnd ℂ u * w) -
      Complex.normSq ((ρ₀ : ℂ) * (w - u)) =
      (ρ₀ ^ 2 - Complex.normSq u) * (ρ₀ ^ 2 - Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

theorem exists_log_on_ball {G : ℂ → ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 ρ₀))
    (hne : ∀ w ∈ Metric.ball 0 ρ₀, G w ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 ρ₀) ∧
      ∀ w ∈ Metric.ball 0 ρ₀, Complex.exp (L w) = G w := by
  let q : ℂ → ℂ := fun ζ ↦ deriv G ζ / G ζ
  have hq : DifferentiableOn ℂ q (Metric.ball 0 ρ₀) :=
    (hG.deriv isOpen_ball).div hG hne
  let L : ℂ → ℂ := fun w ↦ Complex.wedgeIntegral 0 w q + Complex.log (G 0)
  have hL : DifferentiableOn ℂ L (Metric.ball 0 ρ₀) := fun w hw ↦
    ((hq.isConservativeOn.hasDerivAt_wedgeIntegral hq.continuousOn hw).differentiableAt.add_const
      _).differentiableWithinAt
  refine ⟨L, hL, fun w hw ↦ ?_⟩
  let Q : ℂ → ℂ := fun ζ ↦ G ζ * Complex.exp (-L ζ)
  have hQ : DifferentiableOn ℂ Q (Metric.ball 0 ρ₀) := hG.mul hL.neg.cexp
  have hQ_deriv : ∀ ζ ∈ Metric.ball 0 ρ₀, deriv Q ζ = 0 := by
    intro ζ hζ
    have hG_at : HasDerivAt G (deriv G ζ) ζ :=
      (hG.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hL_at : HasDerivAt L (q ζ) ζ := by
      simpa [L] using
        (hq.isConservativeOn.hasDerivAt_wedgeIntegral hq.continuousOn hζ).add_const
          (Complex.log (G 0))
    have hQ_at : HasDerivAt Q
        (deriv G ζ * Complex.exp (-L ζ) + G ζ * (Complex.exp (-L ζ) * (-q ζ))) ζ :=
      hG_at.mul (hL_at.neg.cexp)
    rw [hQ_at.deriv]
    dsimp [q]
    have hGζ : G ζ ≠ 0 := hne ζ hζ
    field_simp [hGζ]
    ring
  have hQ_const : Q w = Q 0 :=
    (convex_ball (0 : ℂ) ρ₀).is_const_of_fderivWithin_eq_zero hQ (fun ζ hζ ↦ by
      rw [fderivWithin_of_isOpen isOpen_ball hζ,
        (hQ.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt.hasFDerivAt.fderiv]
      simp [hQ_deriv ζ hζ])
      hw (Metric.mem_ball_self hρ₀)
  have hQ0 : Q 0 = 1 := by
    simp only [Q, L, Complex.wedgeIntegral, intervalIntegral.integral_same, smul_zero, add_zero,
      zero_add]
    rw [Complex.exp_neg, Complex.exp_log (hne 0 (Metric.mem_ball_self hρ₀)),
      mul_inv_cancel₀ (hne 0 (Metric.mem_ball_self hρ₀))]
  rw [hQ0] at hQ_const
  calc
    Complex.exp (L w) = 1 * Complex.exp (L w) := (one_mul _).symm
    _ = Q w * Complex.exp (L w) := by rw [hQ_const]
    _ = G w := by
      simp only [Q, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

open MeromorphicOn in
theorem exists_zerofree_majorant_on_ball {F : ℂ → ℂ} {z : ℂ} {ρ₀ : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hz0 : F z ≠ 0)
    (hz : z ∈ Metric.closedBall 0 ρ₀) (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ < 1) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.closedBall 0 ρ₀) ∧
      (∀ w ∈ Metric.ball 0 ρ₀, G w ≠ 0) ∧
      (∀ w ∈ Metric.ball 0 ρ₀, ‖F w‖ ≤ ‖G w‖) ∧
      (∀ w ∈ Metric.sphere 0 ρ₀, ‖G w‖ = ‖F w‖) := by
  let CB : Set ℂ := Metric.closedBall 0 ρ₀
  have hCB_sub : CB ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball hρ₀1
  have hF_an : AnalyticOnNhd ℂ F CB := fun w hw ↦
    hF.analyticAt (isOpen_ball.mem_nhds (hCB_sub hw))
  have hne_top : ∀ u : CB, meromorphicOrderAt F u ≠ ⊤ := by
    have hall := hF_an.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      ⟨⟨z, hz⟩, (convex_closedBall (0 : ℂ) ρ₀).isPreconnected⟩
    refine hall.mp ⟨⟨z, hz⟩, ?_⟩
    rw [(hF_an z hz).meromorphicOrderAt_eq, (hF_an z hz).analyticOrderAt_eq_zero.mpr hz0]
    simp
  have hfin : (divisor F CB).support.Finite :=
    (divisor F CB).finiteSupport (isCompact_closedBall 0 ρ₀)
  obtain ⟨g, hg_an, hg_ne, hfac⟩ := hF_an.meromorphicOn.extract_zeros_poles hne_top hfin
  let S : Finset ℂ := hfin.toFinset
  let m : ℂ → ℕ := fun u ↦ (divisor F CB u).toNat
  have hm_cast : ∀ u : ℂ, (m u : ℤ) = divisor F CB u := fun u ↦
    Int.toNat_of_nonneg (hF_an.divisor_nonneg u)
  let P : ℂ → ℂ := fun w ↦ ∏ u ∈ S, (w - u) ^ m u
  have hfac_eq : ∀ w ∈ CB, F w = P w * g w := by
    have hcodis : F =ᶠ[codiscreteWithin CB] P * g := by
      filter_upwards [hfac] with w hw
      rw [hw, Pi.smul_apply', smul_eq_mul, Pi.mul_apply]
      congr 1
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun u hu ↦ by
        rw [Finset.mem_coe, hfin.mem_toFinset]; intro h0; exact hu (by simp [h0]))]
      rw [Finset.prod_apply]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [← hm_cast u, zpow_natCast, Pi.pow_apply]
    have hball_eq : ∀ w ∈ Metric.ball (0 : ℂ) ρ₀, F w = P w * g w := by
      intro w hw
      have hnhds : ∀ᶠ y in 𝓝[≠] w, F y = (P * g) y := by
        have hdisj := mem_codiscreteWithin.mp hcodis w (Metric.ball_subset_closedBall hw)
        rw [Filter.disjoint_principal_right] at hdisj
        filter_upwards [hdisj, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)] with y hy hyb
        by_contra hne_y
        exact hy ⟨Metric.ball_subset_closedBall hyb, hne_y⟩
      have hP_cont : Continuous P := by fun_prop
      have hg_cont : ContinuousAt g w :=
        (hg_an w (Metric.ball_subset_closedBall hw)).continuousAt
      have hF_cont : ContinuousAt F w :=
        (hF_an w (Metric.ball_subset_closedBall hw)).continuousAt
      exact tendsto_nhds_unique (hF_cont.tendsto.mono_left nhdsWithin_le_nhds)
        (((hP_cont.continuousAt.mul hg_cont).tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hnhds.mono fun _ hy ↦ hy.symm))
    intro w hw
    have hF_cont : ContinuousOn F CB := hF_an.continuousOn
    have hPg_cont : ContinuousOn (P * g) CB := by
      have hP_cont : Continuous P := by fun_prop
      exact hP_cont.continuousOn.mul hg_an.continuousOn
    have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) ρ₀) := by
      rw [closure_ball 0 hρ₀0.ne']; exact hw
    rw [mem_closure_iff_nhdsWithin_neBot] at hw_cl
    have : (𝓝[Metric.ball (0 : ℂ) ρ₀] w).NeBot := hw_cl
    exact tendsto_nhds_unique
      ((hF_cont w hw).mono_left (nhdsWithin_mono w Metric.ball_subset_closedBall))
      (((hPg_cont w hw).mono_left (nhdsWithin_mono w Metric.ball_subset_closedBall)).congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hball_eq y hy).symm))
  let G : ℂ → ℂ := fun w ↦
    (∏ u ∈ S, (((ρ₀ : ℂ) ^ 2 - starRingEnd ℂ u * w) / (ρ₀ : ℂ)) ^ m u) * g w
  have hρ₀c : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀0.ne'
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · have hprod_an : AnalyticOnNhd ℂ
        (fun w ↦ ∏ u ∈ S, (((ρ₀ : ℂ) ^ 2 - starRingEnd ℂ u * w) / (ρ₀ : ℂ)) ^ m u) CB := by
      intro w _
      fun_prop
    exact hprod_an.mul hg_an
  · intro w hw
    dsimp [G]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun u hu ↦ pow_ne_zero _ (div_ne_zero ?_ hρ₀c))
      (hg_ne ⟨w, Metric.ball_subset_closedBall hw⟩)
    intro hzero
    have hu_cb : u ∈ CB := (divisor F CB).supportWithinDomain (hfin.mem_toFinset.mp hu)
    have hun : ‖u‖ ≤ ρ₀ := mem_closedBall_zero_iff.mp hu_cb
    have hwn : ‖w‖ < ρ₀ := mem_ball_zero_iff.mp hw
    have hmul_lt : ‖starRingEnd ℂ u * w‖ < ρ₀ ^ 2 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg u, norm_nonneg w]
    have heq : (ρ₀ : ℂ) ^ 2 = starRingEnd ℂ u * w := sub_eq_zero.mp hzero
    have hnorm_eq : ‖(ρ₀ : ℂ) ^ 2‖ = ‖starRingEnd ℂ u * w‖ := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ₀0.le] at hnorm_eq
    linarith
  · intro w hw
    rw [hfac_eq w (Metric.ball_subset_closedBall hw)]
    dsimp [P, G]
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun u hu ↦ ?_
    rw [norm_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have hu_cb : u ∈ CB := (divisor F CB).supportWithinDomain (hfin.mem_toFinset.mp hu)
    have hun : ‖u‖ ≤ ρ₀ := mem_closedBall_zero_iff.mp hu_cb
    have hwn : ‖w‖ < ρ₀ := mem_ball_zero_iff.mp hw
    have hdiff_nn : 0 ≤ (ρ₀ ^ 2 - Complex.normSq u) * (ρ₀ ^ 2 - Complex.normSq w) := by
      have hu2 : Complex.normSq u ≤ ρ₀ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hun 2
      have hw2 : Complex.normSq w ≤ ρ₀ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hwn.le 2
      exact mul_nonneg (sub_nonneg.mpr hu2) (sub_nonneg.mpr hw2)
    have hsq_le : ‖(ρ₀ : ℂ) * (w - u)‖ ^ 2 ≤ ‖(ρ₀ : ℂ) ^ 2 - starRingEnd ℂ u * w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      linarith [blaschke_factor_normSq_diff ρ₀ u w]
    have hnorm_le : ρ₀ * ‖w - u‖ ≤ ‖(ρ₀ : ℂ) ^ 2 - starRingEnd ℂ u * w‖ := by
      have h1 : ‖(ρ₀ : ℂ) * (w - u)‖ ≤ ‖(ρ₀ : ℂ) ^ 2 - starRingEnd ℂ u * w‖ :=
        le_of_sq_le_sq hsq_le (norm_nonneg _)
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀0.le] at h1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ₀0.le, le_div_iff₀ hρ₀0]
    linarith [mul_comm ρ₀ ‖w - u‖]
  · intro w hw
    rw [hfac_eq w (Metric.sphere_subset_closedBall hw)]
    dsimp [P, G]
    rw [norm_mul, norm_mul]
    congr 1
    rw [norm_prod, norm_prod]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [norm_pow, norm_pow]
    congr 1
    have hwn : ‖w‖ = ρ₀ := mem_sphere_zero_iff_norm.mp hw
    have hw2 : Complex.normSq w = ρ₀ ^ 2 := by rw [Complex.normSq_eq_norm_sq, hwn]
    have hsq_eq : ‖(ρ₀ : ℂ) ^ 2 - starRingEnd ℂ u * w‖ ^ 2 = ‖(ρ₀ : ℂ) * (w - u)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      have hd := blaschke_factor_normSq_diff ρ₀ u w
      rw [hw2, sub_self, mul_zero] at hd
      linarith
    have hnorm_eq : ‖(ρ₀ : ℂ) ^ 2 - starRingEnd ℂ u * w‖ = ρ₀ * ‖w - u‖ := by
      have h1 : ‖(ρ₀ : ℂ) ^ 2 - starRingEnd ℂ u * w‖ = ‖(ρ₀ : ℂ) * (w - u)‖ :=
        sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq_eq
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀0.le] at h1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ₀0.le, hnorm_eq,
      mul_div_cancel_left₀ _ hρ₀0.ne']

theorem holomorphic_ball_cauchy_coeffs {H : ℂ → ℂ} {ρ₀ ρ₁ : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball 0 ρ₀)) (hρ₁0 : 0 < ρ₁) (hρ₁ρ₀ : ρ₁ < ρ₀) :
    ∃ c : ℕ → ℂ,
      (∀ w ∈ Metric.closedBall 0 ρ₁, HasSum (fun n : ℕ ↦ c n * w ^ n) (H w)) ∧
      Summable (fun n : ℕ ↦ ‖c n‖ * ρ₁ ^ n) := by
  have hr₂_pos : (0 : ℝ) < (ρ₁ + ρ₀) / 2 := by linarith
  have hr₂_lt : (ρ₁ + ρ₀) / 2 < ρ₀ := by linarith
  let r₂ : NNReal := ⟨(ρ₁ + ρ₀) / 2, hr₂_pos.le⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries H 0 r₂
  have hfp : HasFPowerSeriesOnBall H p 0 (r₂ : ℝ≥0∞) :=
    (hH.mono (Metric.closedBall_subset_ball hr₂_lt)).hasFPowerSeriesOnBall hr₂_pos
  let c : ℕ → ℂ := fun n ↦ p n (fun _ ↦ 1)
  have hp_app : ∀ (n : ℕ) (w : ℂ), p n (fun _ ↦ w) = c n * w ^ n := fun n w ↦ by
    have h := (p n).map_smul_univ (fun _ : Fin n ↦ w) (fun _ : Fin n ↦ (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h, mul_comm]
  refine ⟨c, fun w hw ↦ ?_, ?_⟩
  · have hmem : w ∈ Metric.eball (0 : ℂ) (r₂ : ℝ≥0∞) := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
      change ‖w‖ < (ρ₁ + ρ₀) / 2
      linarith [mem_closedBall_zero_iff.mp hw]
    simpa [hp_app] using hfp.hasSum hmem
  · let r₁ : NNReal := ⟨ρ₁, hρ₁0.le⟩
    have hrad : (r₁ : ℝ≥0∞) < p.radius :=
      (ENNReal.coe_lt_coe.mpr (Subtype.mk_lt_mk.mpr (by linarith))).trans_le hfp.r_le
    refine (p.summable_norm_mul_pow hrad).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    exact mul_le_mul_of_nonneg_right (((p n).le_opNorm _).trans_eq (by simp)) (by positivity)

theorem integral_exp_int_mul_I (k : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) = if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [intervalIntegral.integral_const]
  · have hkc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hd : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ ↦ ((k : ℂ) * Complex.I)⁻¹ *
          Complex.exp ((k : ℂ) * (s : ℂ) * Complex.I))
          (Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ (k : ℂ) * (s : ℂ) * Complex.I)
          ((k : ℂ) * Complex.I) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul (k : ℂ)).mul_const Complex.I
      refine (((Complex.hasDerivAt_exp _).comp t h1).const_mul
        (((k : ℂ) * Complex.I)⁻¹)).congr_deriv ?_
      field_simp [hkc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h2pi : Complex.exp ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have : (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = k * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2pi]
    simp

theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s, f i t) =
      ∑ i ∈ s, ∫ t in (0 : ℝ)..(2 * Real.pi), f i t := by
  classical
  have hcont : ∀ s' : Finset ι, (∀ i ∈ s', Continuous (f i)) →
      Continuous fun t ↦ ∑ i ∈ s', f i t := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact continuous_const
    | insert a s' ha ih =>
        intro hs'
        simp_rw [Finset.sum_insert ha]
        exact (hs' a (Finset.mem_insert_self a s')).add
          (ih fun i hi ↦ hs' i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add
        ((hf a (Finset.mem_insert_self a s)).intervalIntegrable _ _)
        ((hcont s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable _ _),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem parseval_circle_integral_sq {c : ℕ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsumm : Summable (fun n : ℕ ↦ ‖c n‖ * ρ ^ n)) {g : ℝ → ℂ}
    (hg : ∀ t : ℝ,
      HasSum (fun n : ℕ ↦ c n * (ρ : ℂ) ^ n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)) (g t)) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2 =
      ∑' n : ℕ, ‖c n‖ ^ 2 * ρ ^ (2 * n) := by
  let S : ℕ → ℝ → ℂ := fun N t ↦
    ∑ n ∈ Finset.range N, c n * (ρ : ℂ) ^ n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)
  have hpart : ∀ N : ℕ,
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖S N t‖ ^ 2 =
        ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * ρ ^ (2 * n) := by
    intro N
    have hsq_eq : ∀ t : ℝ, ((‖S N t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (c n * (ρ : ℂ) ^ n * starRingEnd ℂ (c m * (ρ : ℂ) ^ m)) *
            Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
      intro t
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hexp_conj : starRingEnd ℂ (Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) =
          Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
      rw [map_mul, hexp_conj]
      have hexp_prod : Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) *
          Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) =
          Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        starRingEnd ℂ (c m * (ρ : ℂ) ^ m) * Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) *
            (c n * (ρ : ℂ) ^ n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I))
          = (c n * (ρ : ℂ) ^ n * starRingEnd ℂ (c m * (ρ : ℂ) ^ m)) *
              (Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) *
                Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I)) := by ring
        _ = _ := by rw [hexp_prod]
    have hint_c : (∫ t in (0 : ℝ)..(2 * Real.pi), ((‖S N t‖ ^ 2 : ℝ) : ℂ)) =
        (((2 * Real.pi) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * ρ ^ (2 * n) : ℝ) : ℂ) := by
      simp_rw [hsq_eq]
      rw [intervalIntegral_finset_sum (Finset.range N) fun _ _ ↦ by fun_prop]
      have hinner : ∀ m ∈ Finset.range N,
          (∫ t in (0 : ℝ)..(2 * Real.pi), ∑ n ∈ Finset.range N,
            (c n * (ρ : ℂ) ^ n * starRingEnd ℂ (c m * (ρ : ℂ) ^ m)) *
              Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (t : ℂ) * Complex.I)) =
          ∑ n ∈ Finset.range N,
            (c n * (ρ : ℂ) ^ n * starRingEnd ℂ (c m * (ρ : ℂ) ^ m)) *
              (if (n : ℤ) - (m : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
        intro m _
        rw [intervalIntegral_finset_sum (Finset.range N) fun _ _ ↦ by fun_prop]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, ← Int.cast_sub, integral_exp_int_mul_I]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Complex.ofReal_mul, Complex.ofReal_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.sum_eq_single n (fun m _ hmn ↦ by
        have hsub : (n : ℤ) - (m : ℤ) ≠ 0 :=
          sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hmn.symm)
        simp [hsub]) (fun h ↦ absurd hn h)]
      simp only [sub_self, ↓reduceIte]
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm _ (2 * (Real.pi : ℂ))]
      congr 1
      rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hρ, mul_pow, ← pow_mul, mul_comm 2 n]
    have hint_r : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖S N t‖ ^ 2 =
        (2 * Real.pi) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * ρ ^ (2 * n) := by
      have hre := congrArg Complex.re hint_c
      have hcont_sq : Continuous (fun t : ℝ ↦ ((‖S N t‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
      have hl := (Complex.reCLM.intervalIntegral_comp_comm
        (hcont_sq.intervalIntegrable (μ := volume) 0 (2 * Real.pi))).symm
      simp only [Complex.reCLM_apply, Complex.ofReal_re] at hl
      rw [hl, Complex.ofReal_re] at hre
      exact hre
    rw [hint_r, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  have hcont_g : Continuous g := by
    have heq_g : g = fun t : ℝ ↦
        ∑' n : ℕ, c n * (ρ : ℂ) ^ n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) :=
      funext fun t ↦ (hg t).tsum_eq.symm
    rw [heq_g, ← continuousOn_univ]
    refine (tendstoUniformlyOn_tsum hsumm (fun n t _ ↦ ?_)).continuousOn
      (Eventually.frequently (Eventually.of_forall fun s : Finset ℕ ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          ∑ n ∈ s, c n * (ρ : ℂ) ^ n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)).continuousOn))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ,
      show (n : ℂ) * (t : ℂ) * Complex.I = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlim : Tendsto (fun N : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖S N t‖ ^ 2)
      atTop (nhds ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2)) := by
    refine Tendsto.const_mul _ ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (∑' n : ℕ, ‖c n‖ * ρ ^ n) ^ 2)
      (Eventually.of_forall fun N ↦
        (by fun_prop : Continuous fun t ↦ ‖S N t‖ ^ 2).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun t _ ↦ ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ ↦ ((hg t).tendsto_sum_nat.norm.pow 2))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc
      ‖S N t‖ ≤ ∑ n ∈ Finset.range N,
          ‖c n * (ρ : ℂ) ^ n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, ‖c n‖ * ρ ^ n := Finset.sum_congr rfl fun n _ ↦ by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ,
          show (n : ℂ) * (t : ℂ) * Complex.I = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ ∑' n : ℕ, ‖c n‖ * ρ ^ n := hsumm.sum_le_tsum _ fun _ _ ↦ by positivity
  have hhas : HasSum (fun n : ℕ ↦ ‖c n‖ ^ 2 * ρ ^ (2 * n))
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
    simp only [hpart] at hlim
    exact hlim
  exact hhas.tsum_eq.symm

/-- **Hardy Pointwise Growth Bound** (`Lemma \label{MSO}`, Zygmund Vol. I, Ch. VII, pp. 284–285):
if $F$ is holomorphic on $\mathbb{D}$ with $\sup_{0 < \rho < 1} M_r(\rho, F) \le M$ ($0 < r < 1$),
then $|F(z)| \le M / (1 - R)^{1/r}$ for all $|z| \le R < 1$. -/
theorem hardy_pointwise_bound {r M R : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hM0 : 0 ≤ M)
    (hM : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖F ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤ M ^ r)
    {z : ℂ} (hz : ‖z‖ ≤ R) (hR : R < 1) :
    ‖F z‖ ≤ M / (1 - R) ^ (1 / r) := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  have h1mR : 0 < 1 - R := sub_pos.mpr hR
  by_cases hz0 : F z = 0
  · rw [hz0, norm_zero]; positivity
  · have hpow_le : ∀ ρ₀ ∈ Set.Ioo R 1, ‖F z‖ ^ r ≤ M ^ r / (1 - R / ρ₀) := by
      intro ρ₀ hρ₀
      have hρ₀0 : 0 < ρ₀ := lt_of_le_of_lt hR0 hρ₀.1
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) ρ₀ :=
        mem_closedBall_zero_iff.mpr (hz.trans hρ₀.1.le)
      obtain ⟨G, hG_an, hG_ne, hFG_ball, hFG_sph⟩ :=
        exists_zerofree_majorant_on_ball hF hz0 hz_cb hρ₀0 hρ₀.2
      have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 ρ₀) := fun w hw ↦
        (hG_an w (Metric.ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt
      obtain ⟨L, hL_diff, hL_exp⟩ := exists_log_on_ball hρ₀0 hG_diff hG_ne
      let H : ℂ → ℂ := fun w ↦ Complex.exp (((r / 2 : ℝ) : ℂ) * L w)
      have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 ρ₀) :=
        (hL_diff.const_mul _).cexp
      have hH_norm : ∀ w ∈ Metric.ball 0 ρ₀, ‖H w‖ ^ 2 = ‖G w‖ ^ r := by
        intro w hw
        have h1 : ‖H w‖ = Real.exp ((r / 2) * (L w).re) := by
          simp [H, Complex.norm_exp, Complex.mul_re]
        have h2 : ‖G w‖ = Real.exp (L w).re := by
          rw [← hL_exp w hw, Complex.norm_exp]
        rw [h1, h2, ← Real.exp_nat_mul, ← Real.exp_mul]
        congr 1; push_cast; ring
      have hρ₁_bound : ∀ ρ₁ ∈ Set.Ioo R ρ₀,
          ‖F z‖ ^ r ≤ ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r) / (1 - (R / ρ₁) ^ 2) := by
        intro ρ₁ hρ₁
        have hρ₁0 : 0 < ρ₁ := lt_of_le_of_lt hR0 hρ₁.1
        have hRρ₁_lt : R / ρ₁ < 1 := (div_lt_one hρ₁0).mpr hρ₁.1
        have hden_pos : 0 < 1 - (R / ρ₁) ^ 2 := by nlinarith [div_nonneg hR0 hρ₁0.le]
        obtain ⟨c, hc_sum, hc_abs⟩ := holomorphic_ball_cauchy_coeffs hH_diff hρ₁0 hρ₁.2
        have htsum_eq : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r =
            ∑' n : ℕ, ‖c n‖ ^ 2 * ρ₁ ^ (2 * n) := by
          have hcongr : ∀ t : ℝ, ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r =
              ‖H ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ 2 := fun t ↦ by
            refine (hH_norm _ ?_).symm
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₁0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hρ₁.2
          simp_rw [hcongr]
          refine parseval_circle_integral_sq hρ₁0.le hc_abs fun t ↦ ?_
          have hmem : (ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.closedBall 0 ρ₁ := by
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₁0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          simpa [mul_pow, ← Complex.exp_nat_mul, mul_assoc] using
            hc_sum ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) hmem
        have hsumm_sq : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2 * ρ₁ ^ (2 * n)) := by
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
            (hc_abs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
          rw [← summable_nat_add_iff N₀]
          refine ((summable_nat_add_iff N₀).mpr hc_abs).of_nonneg_of_le
            (fun _ ↦ by positivity) fun n ↦ ?_
          have hle := (hN₀ (n + N₀) (Nat.le_add_left _ _)).le
          calc
            ‖c (n + N₀)‖ ^ 2 * ρ₁ ^ (2 * (n + N₀))
              = (‖c (n + N₀)‖ * ρ₁ ^ (n + N₀)) * (‖c (n + N₀)‖ * ρ₁ ^ (n + N₀)) := by ring
            _ ≤ (‖c (n + N₀)‖ * ρ₁ ^ (n + N₀)) * 1 :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ = ‖c (n + N₀)‖ * ρ₁ ^ (n + N₀) := mul_one _
        have hcs_part : ∀ N : ℕ,
            ‖∑ n ∈ Finset.range N, c n * z ^ n‖ ^ 2 ≤
              (∑' n : ℕ, ‖c n‖ ^ 2 * ρ₁ ^ (2 * n)) * (1 - (R / ρ₁) ^ 2)⁻¹ := by
          intro N
          have h1 : ‖∑ n ∈ Finset.range N, c n * z ^ n‖ ≤
              ∑ n ∈ Finset.range N, (‖c n‖ * ρ₁ ^ n) * ((R / ρ₁) ^ n) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
            rw [norm_mul, norm_pow, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hρ₁0.ne')]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)
          have h2 : (∑ n ∈ Finset.range N, (‖c n‖ * ρ₁ ^ n) * ((R / ρ₁) ^ n)) ^ 2 ≤
              (∑ n ∈ Finset.range N, (‖c n‖ * ρ₁ ^ n) ^ 2) *
                (∑ n ∈ Finset.range N, ((R / ρ₁) ^ n) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          have h3 : ∑ n ∈ Finset.range N, (‖c n‖ * ρ₁ ^ n) ^ 2 ≤
              ∑' n : ℕ, ‖c n‖ ^ 2 * ρ₁ ^ (2 * n) := by
            have hrew : ∀ n : ℕ, (‖c n‖ * ρ₁ ^ n) ^ 2 = ‖c n‖ ^ 2 * ρ₁ ^ (2 * n) := fun n ↦ by ring
            simp_rw [hrew]
            exact hsumm_sq.sum_le_tsum _ fun _ _ ↦ by positivity
          have h4 : ∑ n ∈ Finset.range N, ((R / ρ₁) ^ n) ^ 2 ≤ (1 - (R / ρ₁) ^ 2)⁻¹ := by
            have hgeom : ∀ n : ℕ, ((R / ρ₁) ^ n) ^ 2 = ((R / ρ₁) ^ 2) ^ n := fun n ↦ by ring
            simp_rw [hgeom]
            exact sum_le_hasSum _ (fun _ _ ↦ by positivity)
              (hasSum_geometric_of_lt_one (sq_nonneg _) (by nlinarith [div_nonneg hR0 hρ₁0.le]))
          calc
            ‖∑ n ∈ Finset.range N, c n * z ^ n‖ ^ 2
              ≤ (∑ n ∈ Finset.range N, (‖c n‖ * ρ₁ ^ n) * ((R / ρ₁) ^ n)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ ≤ (∑ n ∈ Finset.range N, (‖c n‖ * ρ₁ ^ n) ^ 2) *
                  (∑ n ∈ Finset.range N, ((R / ρ₁) ^ n) ^ 2) := h2
            _ ≤ (∑' n : ℕ, ‖c n‖ ^ 2 * ρ₁ ^ (2 * n)) * (1 - (R / ρ₁) ^ 2)⁻¹ :=
                mul_le_mul h3 h4 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                  (tsum_nonneg fun _ ↦ by positivity)
        have hz_cb₁ : z ∈ Metric.closedBall (0 : ℂ) ρ₁ :=
          mem_closedBall_zero_iff.mpr (hz.trans hρ₁.1.le)
        have hHz_sq : ‖H z‖ ^ 2 ≤
            (∑' n : ℕ, ‖c n‖ ^ 2 * ρ₁ ^ (2 * n)) * (1 - (R / ρ₁) ^ 2)⁻¹ :=
          le_of_tendsto ((hc_sum z hz_cb₁).tendsto_sum_nat.norm.pow 2)
            (Eventually.of_forall hcs_part)
        have hFz_le : ‖F z‖ ^ r ≤ ‖G z‖ ^ r :=
          Real.rpow_le_rpow (norm_nonneg _)
            (hFG_ball z (mem_ball_zero_iff.mpr (hz.trans_lt hρ₀.1))) hr0.le
        calc
          ‖F z‖ ^ r ≤ ‖G z‖ ^ r := hFz_le
          _ = ‖H z‖ ^ 2 := (hH_norm z (mem_ball_zero_iff.mpr (hz.trans_lt hρ₀.1))).symm
          _ ≤ (∑' n : ℕ, ‖c n‖ ^ 2 * ρ₁ ^ (2 * n)) * (1 - (R / ρ₁) ^ 2)⁻¹ := hHz_sq
          _ = ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
                ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r) / (1 - (R / ρ₁) ^ 2) := by
              rw [← htsum_eq, ← div_eq_mul_inv]
      have hG_lim : Tendsto (fun ρ₁ : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r)
          (nhdsWithin ρ₀ (Set.Iio ρ₀))
          (nhds ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r)) := by
        obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : ℂ) ρ₀).exists_bound_of_continuousOn
          hG_an.continuousOn
        have hG_cont_cb : ContinuousOn G (Metric.closedBall 0 ρ₀) := hG_an.continuousOn
        refine Tendsto.const_mul _ ?_
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ (max MG 0) ^ r) ?_ ?_ intervalIntegrable_const ?_
        · filter_upwards [Ioo_mem_nhdsLT hρ₀.1] with ρ₁ hρ₁
          have hcomp : Continuous (fun t : ℝ ↦
              ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r) :=
            ((hG_cont_cb.comp_continuous
              (f := fun t : ℝ ↦ (ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop)
              fun t ↦ by
                rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (lt_of_le_of_lt hR0 hρ₁.1).le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
                exact hρ₁.2.le).norm).rpow_const fun _ ↦ Or.inr hr0.le
          exact hcomp.aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhdsLT hρ₀.1] with ρ₁ hρ₁
          refine Eventually.of_forall fun t _ ↦ ?_
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          refine Real.rpow_le_rpow (norm_nonneg _) ((hMG _ ?_).trans (le_max_left _ _)) hr0.le
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (lt_of_le_of_lt hR0 hρ₁.1).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hρ₁.2.le
        · refine Eventually.of_forall fun t _ ↦ ?_
          have hmem0 : (ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈
              Metric.closedBall (0 : ℂ) ρ₀ := by
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hlin : ContinuousAt
              (fun ρ₁ : ℝ ↦ (ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ρ₀ :=
            (by fun_prop : Continuous fun ρ₁ : ℝ ↦
              (ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).continuousAt
          have hcont_t : ContinuousAt (fun ρ₁ : ℝ ↦
              ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r) ρ₀ :=
            (ContinuousAt.comp (f := fun ρ₁ : ℝ ↦
              (ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
              (hG_an _ hmem0).continuousAt hlin).norm.rpow_const (Or.inr hr0.le)
          exact hcont_t.tendsto.mono_left nhdsWithin_le_nhds
      have hden_lim : Tendsto (fun ρ₁ : ℝ ↦ 1 - (R / ρ₁) ^ 2)
          (nhdsWithin ρ₀ (Set.Iio ρ₀)) (nhds (1 - (R / ρ₀) ^ 2)) :=
        ((tendsto_const_nhds.sub ((tendsto_const_nhds.div tendsto_id hρ₀0.ne').pow 2))).mono_left
          nhdsWithin_le_nhds
      have hRρ₀_lt : R / ρ₀ < 1 := (div_lt_one hρ₀0).mpr hρ₀.1
      have hden₀_pos : 0 < 1 - (R / ρ₀) ^ 2 := by nlinarith [div_nonneg hR0 hρ₀0.le]
      have hlim_le : ‖F z‖ ^ r ≤ ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖G ((ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r) / (1 - (R / ρ₀) ^ 2) := by
        refine ge_of_tendsto (hG_lim.div hden_lim hden₀_pos.ne') ?_
        filter_upwards [Ioo_mem_nhdsLT hρ₀.1] with ρ₁ hρ₁
        exact hρ₁_bound ρ₁ hρ₁
      have hG_sph_eq : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖G ((ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r =
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖F ((ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := by
        congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        congr 1
        refine hFG_sph _ ?_
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hG_sph_eq] at hlim_le
      have hM_le : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖F ((ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤ M ^ r :=
        hM ρ₀ ⟨hρ₀0, hρ₀.2⟩
      have h1m_le : 1 - R / ρ₀ ≤ 1 - (R / ρ₀) ^ 2 := by
        have hnonneg : 0 ≤ R / ρ₀ := div_nonneg hR0 hρ₀0.le
        nlinarith
      exact hlim_le.trans (div_le_div₀ (Real.rpow_nonneg hM0 r) hM_le (sub_pos.mpr hRρ₀_lt) h1m_le)
    have hlim1 : ‖F z‖ ^ r ≤ M ^ r / (1 - R) := by
      have ht1 : Tendsto (fun ρ₀ : ℝ ↦ M ^ r / (1 - R / ρ₀))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (M ^ r / (1 - R))) := by
        have hsub : Tendsto (fun ρ₀ : ℝ ↦ 1 - R / ρ₀)
            (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - R)) := by
          have h : Tendsto (fun ρ₀ : ℝ ↦ 1 - R / ρ₀) (nhds (1 : ℝ)) (nhds (1 - R / 1)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div tendsto_id one_ne_zero)
          simpa [div_one] using h.mono_left nhdsWithin_le_nhds
        exact tendsto_const_nhds.div hsub h1mR.ne'
      refine ge_of_tendsto ht1 ?_
      filter_upwards [Ioo_mem_nhdsLT hR] with ρ₀ hρ₀
      exact hpow_le ρ₀ hρ₀
    calc
      ‖F z‖ = (‖F z‖ ^ r) ^ (1 / r) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one]
      _ ≤ (M ^ r / (1 - R)) ^ (1 / r) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlim1 (by positivity)
      _ = M / (1 - R) ^ (1 / r) := by
        rw [Real.div_rpow (Real.rpow_nonneg hM0 r) h1mR.le, ← Real.rpow_mul hM0,
          mul_one_div_cancel hr0.ne', Real.rpow_one]

theorem inHardySpace_circleIntegral_le {r : ℝ} (hr0 : 0 < r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFH : Complex.InHardySpace r F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖F ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤ M ^ r := by
  obtain ⟨C, hC0, hC⟩ := (Complex.inHardySpace_iff_exists_bound hr0).mp hFH
  refine ⟨(C / (2 * Real.pi)) ^ (1 / r), by positivity, fun ρ hρ ↦ ?_⟩
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one,
    le_div_iff₀' Real.two_pi_pos, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have hcont : Continuous fun t : ℝ ↦
      ‖F ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := by
    have hsub : ∀ t : ℝ, (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 :=
      fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ.2
    exact ((hF.continuousOn.comp_continuous
      (f := fun t : ℝ ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop)
      hsub).norm).rpow_const fun _ ↦ Or.inr hr0.le
  have hlint : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (‖F ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r) ≤
      ENNReal.ofReal C := by
    refine (lintegral_mono fun t ↦ ?_).trans (hC ρ hρ)
    rw [circleMap_zero, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← ENNReal.ofReal_le_ofReal_iff hC0,
    ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact hlint

theorem hardy_disk_mean_mono {r : ℝ} (hr0 : 0 < r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {ρ ρ₀ : ℝ}
    (hρ : 0 < ρ) (hρρ₀ : ρ ≤ ρ₀) (hρ₀1 : ρ₀ < 1) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      ‖F ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      ‖F ((ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := by
  rcases eq_or_lt_of_le hρρ₀ with rfl | hlt
  · exact le_rfl
  · by_cases hall0 : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ₀, F w = 0
    · have hl0 : ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖F ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r = 0 := by
        have hz_t : ∀ t : ℝ, ‖F ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r = 0 := by
          intro t
          have hm : (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) ρ₀ := by
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hlt.le
          rw [hall0 _ hm, norm_zero, Real.zero_rpow hr0.ne']
        simp_rw [hz_t]
        exact intervalIntegral.integral_zero
      rw [hl0, mul_zero]
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.two_pi_pos.le
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    · push Not at hall0
      obtain ⟨z₀, hz₀_cb, hz₀_ne⟩ := hall0
      have hρ₀0 : 0 < ρ₀ := hρ.trans hlt
      obtain ⟨G, hG_an, hG_ne, hFG_ball, hFG_sph⟩ :=
        exists_zerofree_majorant_on_ball hF hz₀_ne hz₀_cb hρ₀0 hρ₀1
      have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 ρ₀) := fun w hw ↦
        (hG_an w (Metric.ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt
      obtain ⟨L, hL_diff, hL_exp⟩ := exists_log_on_ball hρ₀0 hG_diff hG_ne
      let H : ℂ → ℂ := fun w ↦ Complex.exp (((r / 2 : ℝ) : ℂ) * L w)
      have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 ρ₀) := (hL_diff.const_mul _).cexp
      have hH_norm : ∀ w ∈ Metric.ball 0 ρ₀, ‖H w‖ ^ 2 = ‖G w‖ ^ r := fun w hw ↦ by
        have h1 : ‖H w‖ = Real.exp ((r / 2) * (L w).re) := by
          simp [H, Complex.norm_exp, Complex.mul_re]
        have h2 : ‖G w‖ = Real.exp (L w).re := by rw [← hL_exp w hw, Complex.norm_exp]
        rw [h1, h2, ← Real.exp_nat_mul, ← Real.exp_mul]
        congr 1; push_cast; ring
      have hG_mono : ∀ ρ₁ ∈ Set.Ioo ρ ρ₀,
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := by
        intro ρ₁ hρ₁
        have hρ₁0 : 0 < ρ₁ := hρ.trans hρ₁.1
        obtain ⟨c, hc_sum, hc_abs⟩ := holomorphic_ball_cauchy_coeffs hH_diff hρ₁0 hρ₁.2
        have hc_abs_ρ : Summable (fun n : ℕ ↦ ‖c n‖ * ρ ^ n) :=
          hc_abs.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρ₁.1.le n) (norm_nonneg _)
        have htsum_ρ : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r =
            ∑' n : ℕ, ‖c n‖ ^ 2 * ρ ^ (2 * n) := by
          simp_rw [fun t : ℝ ↦ (hH_norm ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hlt)).symm]
          refine parseval_circle_integral_sq hρ.le hc_abs_ρ fun t ↦ ?_
          simpa [mul_pow, ← Complex.exp_nat_mul, mul_assoc] using
            hc_sum ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
                Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ₁.1.le)
        have htsum_ρ₁ : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r =
            ∑' n : ℕ, ‖c n‖ ^ 2 * ρ₁ ^ (2 * n) := by
          simp_rw [fun t : ℝ ↦ (hH_norm ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₁0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ₁.2)).symm]
          refine parseval_circle_integral_sq hρ₁0.le hc_abs fun t ↦ ?_
          simpa [mul_pow, ← Complex.exp_nat_mul, mul_assoc] using
            hc_sum ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₁0.le,
                Complex.norm_exp_ofReal_mul_I, mul_one])
        have hsumm_sq₁ : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2 * ρ₁ ^ (2 * n)) := by
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
            (hc_abs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
          rw [← summable_nat_add_iff N₀]
          refine ((summable_nat_add_iff N₀).mpr hc_abs).of_nonneg_of_le
            (fun _ ↦ by positivity) fun n ↦ ?_
          have hle := (hN₀ (n + N₀) (Nat.le_add_left _ _)).le
          calc
            ‖c (n + N₀)‖ ^ 2 * ρ₁ ^ (2 * (n + N₀))
              = (‖c (n + N₀)‖ * ρ₁ ^ (n + N₀)) * (‖c (n + N₀)‖ * ρ₁ ^ (n + N₀)) := by ring
            _ ≤ (‖c (n + N₀)‖ * ρ₁ ^ (n + N₀)) * 1 :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ = ‖c (n + N₀)‖ * ρ₁ ^ (n + N₀) := mul_one _
        rw [htsum_ρ, htsum_ρ₁]
        have hsumm_sq : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2 * ρ ^ (2 * n)) :=
          hsumm_sq₁.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρ₁.1.le (2 * n)) (sq_nonneg _)
        exact hsumm_sq.tsum_mono hsumm_sq₁ fun n ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρ₁.1.le (2 * n)) (sq_nonneg _)
      obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : ℂ) ρ₀).exists_bound_of_continuousOn
        hG_an.continuousOn
      have hG_lim : Tendsto (fun ρ₁ : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r)
          (nhdsWithin ρ₀ (Set.Iio ρ₀))
          (nhds ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r)) := by
        refine Tendsto.const_mul _ ?_
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ (max MG 0) ^ r) ?_ ?_ intervalIntegrable_const ?_
        · filter_upwards [Ioo_mem_nhdsLT hlt] with ρ₁ hρ₁
          have hcomp : Continuous fun t : ℝ ↦
              ‖G ((ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r :=
            ((hG_an.continuousOn.comp_continuous
              (f := fun t : ℝ ↦ (ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop)
              fun t ↦ by
                rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hρ.trans hρ₁.1).le, Complex.norm_exp_ofReal_mul_I, mul_one]
                exact hρ₁.2.le).norm).rpow_const fun _ ↦ Or.inr hr0.le
          exact hcomp.aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhdsLT hlt] with ρ₁ hρ₁
          refine Eventually.of_forall fun t _ ↦ ?_
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          refine Real.rpow_le_rpow (norm_nonneg _) ((hMG _ ?_).trans (le_max_left _ _)) hr0.le
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ.trans hρ₁.1).le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hρ₁.2.le
        · refine Eventually.of_forall fun t _ ↦ ?_
          have hmem0 : (ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈
              Metric.closedBall (0 : ℂ) ρ₀ := by
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hlin : ContinuousAt
              (fun ρ₁ : ℝ ↦ (ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ρ₀ :=
            (by fun_prop : Continuous fun ρ₁ : ℝ ↦
              (ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).continuousAt
          exact ((ContinuousAt.comp (f := fun ρ₁ : ℝ ↦
            (ρ₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            (hG_an _ hmem0).continuousAt hlin).norm.rpow_const (Or.inr hr0.le)).tendsto.mono_left
            nhdsWithin_le_nhds
      have hF_le_G : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖F ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖G ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := by
        have hcont_Fρ : Continuous fun t : ℝ ↦
            ‖F ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r :=
          ((hF.continuousOn.comp_continuous
            (f := fun t : ℝ ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop)
            fun t ↦ by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
                Complex.norm_exp_ofReal_mul_I, mul_one]; exact hlt.trans hρ₀1).norm).rpow_const
            fun _ ↦ Or.inr hr0.le
        have hcont_Gρ : Continuous fun t : ℝ ↦
            ‖G ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r :=
          ((hG_an.continuousOn.comp_continuous
            (f := fun t : ℝ ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop)
            fun t ↦ by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
                Complex.norm_exp_ofReal_mul_I, mul_one]; exact hlt.le).norm).rpow_const
            fun _ ↦ Or.inr hr0.le
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (hcont_Fρ.intervalIntegrable _ _) (hcont_Gρ.intervalIntegrable _ _)
          fun t _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hFG_ball _ (by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hlt)) hr0.le) (by positivity)
      have hG_sph_eq : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖G ((ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r =
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖F ((ρ₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := by
        congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        congr 1
        refine hFG_sph _ ?_
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [← hG_sph_eq]
      exact hF_le_G.trans (ge_of_tendsto hG_lim (by
        filter_upwards [Ioo_mem_nhdsLT hlt] with ρ₁ hρ₁
        exact hG_mono ρ₁ hρ₁))

theorem hardy_radial_memLr {r : ℝ} (hr0 : 0 < r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFH : Complex.InHardySpace r F) {f : ℝ → ℂ}
    (hf : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t))) :
    MemLr circleMeasure r f := by
  obtain ⟨M, hM0, hM⟩ := inHardySpace_circleIntegral_le hr0 hF hFH
  let ρ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hρ_mem : ∀ n : ℕ, ρ n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨sub_pos.mpr ((div_lt_one hp).mpr (by linarith)), sub_lt_self _ (by positivity)⟩
  have hρ_lim : Tendsto ρ atTop (nhdsWithin 1 (Set.Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hρ_mem n).2⟩
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ρ] using tendsto_const_nhds.sub h0
  have hcont_F : ∀ n : ℕ, Continuous fun t : ℝ ↦
      F ((ρ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := fun n ↦
    hF.continuousOn.comp_continuous
      (f := fun t : ℝ ↦ (ρ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop) fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hρ_mem n).1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hρ_mem n).2
  have hf_meas : AEStronglyMeasurable f circleMeasure :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hcont_F n).aestronglyMeasurable)
      (hf.mono fun (t : ℝ) ht ↦ ht.comp hρ_lim)
  have hlint_le : ∫⁻ t, ‖f t‖ₑ ^ r ∂circleMeasure ≤ ENNReal.ofReal (M ^ r) := by
    have hliminf : ∀ᵐ (t : ℝ) ∂circleMeasure, ‖f t‖ₑ ^ r ≤
        Filter.liminf (fun n ↦ ‖F ((ρ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ₑ ^ r)
          atTop := by
      filter_upwards [hf] with t ht
      have hconv : Tendsto (fun n : ℕ ↦ ‖F ((ρ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ₑ ^ r)
          atTop (nhds (‖f t‖ₑ ^ r)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp (ht.comp hρ_lim).eNorm
      exact hconv.liminf_eq.ge
    refine (lintegral_mono_ae hliminf).trans ((lintegral_liminf_le fun n ↦ ?_).trans ?_)
    · exact ((hcont_F n).measurable.eNorm.pow_const r)
    · refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
      obtain ⟨n, hbn⟩ := hb.exists
      refine hbn.trans ?_
      rw [circleMeasure_def, lintegral_smul_measure, smul_eq_mul]
      have hcont_n : Continuous fun t : ℝ ↦
          ‖F ((ρ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r :=
        (hcont_F n).norm.rpow_const fun _ ↦ Or.inr hr0.le
      have hrew : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖F ((ρ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ₑ ^ r =
          ENNReal.ofReal (∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖F ((ρ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r) := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
          ofReal_integral_eq_lintegral_ofReal hcont_n.integrableOn_Ioc
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
      rw [hrew, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hM (ρ n) (hρ_mem n))
  refine ⟨hf_meas, (hf_meas.norm.aemeasurable.pow_const r).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun t ↦ ?_).trans_lt (hlint_le.trans_lt ENNReal.ofReal_lt_top)
  simp [Real.eNorm_rpow_of_nonneg (norm_nonneg _) hr0.le]

theorem memCircleHardy_const {r : ℝ} (hr0 : 0 < r) (c : ℂ) :
    MemCircleHardy r (fun _ ↦ c) :=
  ⟨fun _ ↦ c, differentiableOn_const c, Complex.inHardySpace_const hr0 c,
    Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩

theorem memCircleHardy_koopman {r : ℝ} {f : ℝ → ℂ} (hf : MemCircleHardy r f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (α : ℝ) :
    MemCircleHardy r (koopman (circleRot α) f) := by
  obtain ⟨F, hF_diff, hFH, hF_rad⟩ := hf
  let ω : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let Fα : ℂ → ℂ := fun z ↦ F (ω * z)
  have hmap : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hω_norm, one_mul]
    exact mem_ball_zero_iff.mp hz
  refine ⟨Fα, hF_diff.comp (differentiableOn_const ω |>.mul differentiableOn_id) hmap, ?_, ?_⟩
  · obtain ⟨C, hC0, hC⟩ := (Complex.inHardySpace_iff_exists_bound hFH.pos).mp hFH
    refine (Complex.inHardySpace_iff_exists_bound hFH.pos).mpr ⟨C, hC0, fun ρ hρ ↦ ?_⟩
    have hcongr : ∀ t : ℝ, Fα (circleMap 0 ρ t) = F (circleMap 0 ρ (t + 2 * Real.pi * α)) := by
      intro t
      simp only [Fα, ω, circleMap_zero]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hcongr]
    have hper : Function.Periodic (fun t : ℝ ↦ ‖F (circleMap 0 ρ t)‖ ^ r) (2 * Real.pi) := by
      intro t
      have hc : circleMap 0 ρ (t + 2 * Real.pi) = circleMap 0 ρ t := by
        simp only [circleMap_zero]; congr 1; exact exp_circle_periodic t
      dsimp only; rw [hc]
    have hcont : Continuous fun t : ℝ ↦ ‖F (circleMap 0 ρ t)‖ ^ r := by
      have hsub : ∀ t : ℝ, circleMap 0 ρ t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
        rw [circleMap_zero, mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
      exact ((hF_diff.continuousOn.comp_continuous (by fun_prop) hsub).norm).rpow_const
        fun _ ↦ Or.inr hFH.pos.le
    have hrew : ∀ s : ℝ, ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖F (circleMap 0 ρ (t + s))‖ₑ ^ r =
        ENNReal.ofReal (∫ t in (0 : ℝ)..(2 * Real.pi), ‖F (circleMap 0 ρ (t + s))‖ ^ r) := by
      intro s
      have hcont_s : Continuous fun t : ℝ ↦ ‖F (circleMap 0 ρ (t + s))‖ ^ r :=
        hcont.comp (by fun_prop : Continuous fun t : ℝ ↦ t + s)
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        ofReal_integral_eq_lintegral_ofReal hcont_s.integrableOn_Ioc
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hFH.pos.le, ofReal_norm]
    have hrew0 : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖F (circleMap 0 ρ t)‖ₑ ^ r =
        ENNReal.ofReal (∫ t in (0 : ℝ)..(2 * Real.pi), ‖F (circleMap 0 ρ t)‖ ^ r) := by
      simpa using hrew 0
    rw [hrew (2 * Real.pi * α),
      show ∫ t in (0 : ℝ)..(2 * Real.pi), ‖F (circleMap 0 ρ (t + 2 * Real.pi * α))‖ ^ r =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ‖F (circleMap 0 ρ t)‖ ^ r from by
        have h1 := integral_circleMeasure_add_const_of_periodic hper (2 * Real.pi * α)
        rw [integral_circleMeasure_real_eq, integral_circleMeasure_real_eq,
          mul_right_inj' (inv_ne_zero Real.two_pi_pos.ne')] at h1
        exact h1,
      ← hrew0]
    exact hC ρ hρ
  · have hper_p : ∀ t : ℝ,
        Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I)))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (f (t + 2 * Real.pi))) ↔
        Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)) := fun t ↦ by
      simp_rw [exp_circle_periodic, hf_per t]
    have hae_shift := ae_circleMeasure_add_const_of_periodic hper_p hF_rad (2 * Real.pi * α)
    filter_upwards [hae_shift] with t ht
    have hcongr_R : (fun R : ℝ ↦ Fα ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        fun R : ℝ ↦ F ((R : ℂ) * Complex.exp (((t + 2 * Real.pi * α : ℝ) : ℂ) * Complex.I)) := by
      ext R
      simp only [Fα, ω]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 3; push_cast; ring
    rw [hcongr_R, koopman_apply, periodic_comp_circleRot hf_per α t]
    exact ht

theorem memCircleHardy_add {r : ℝ} (hr1 : r ≤ 1) {f g : ℝ → ℂ}
    (hf : MemCircleHardy r f) (hg : MemCircleHardy r g) :
    MemCircleHardy r (f + g) := by
  obtain ⟨F, hF_diff, hFH, hF_rad⟩ := hf
  obtain ⟨G, hG_diff, hGH, hG_rad⟩ := hg
  refine ⟨fun z ↦ F z + G z, hF_diff.add hG_diff, ?_, ?_⟩
  · obtain ⟨CF, hCF0, hCF⟩ := (Complex.inHardySpace_iff_exists_bound hFH.pos).mp hFH
    obtain ⟨CG, hCG0, hCG⟩ := (Complex.inHardySpace_iff_exists_bound hFH.pos).mp hGH
    refine (Complex.inHardySpace_iff_exists_bound hFH.pos).mpr
      ⟨CF + CG, by positivity, fun ρ hρ ↦ ?_⟩
    have hmono : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (‖F (circleMap 0 ρ t) + G (circleMap 0 ρ t)‖ ^ r) ≤
        ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
          (ENNReal.ofReal (‖F (circleMap 0 ρ t)‖ ^ r) +
            ENNReal.ofReal (‖G (circleMap 0 ρ t)‖ ^ r)) := by
      refine lintegral_mono fun t ↦ ?_
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (norm_add_rpow_le hFH.pos hr1)
    have hrew : ∀ H : ℂ → ℂ, ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (‖H (circleMap 0 ρ t)‖ ^ r) =
        ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖H (circleMap 0 ρ t)‖ₑ ^ r := fun H ↦
      setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hFH.pos.le, ofReal_norm]
    have hcont_F : Continuous fun t : ℝ ↦ ‖F (circleMap 0 ρ t)‖ ^ r := by
      have hsub : ∀ t : ℝ, circleMap 0 ρ t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
        rw [circleMap_zero, mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
      exact ((hF_diff.continuousOn.comp_continuous (by fun_prop) hsub).norm).rpow_const
        fun _ ↦ Or.inr hFH.pos.le
    rw [← hrew (fun z ↦ F z + G z), ENNReal.ofReal_add hCF0 hCG0]
    calc
      ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (‖F (circleMap 0 ρ t) + G (circleMap 0 ρ t)‖ ^ r)
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (ENNReal.ofReal (‖F (circleMap 0 ρ t)‖ ^ r) +
              ENNReal.ofReal (‖G (circleMap 0 ρ t)‖ ^ r)) := hmono
      _ = (∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (‖F (circleMap 0 ρ t)‖ ^ r)) +
            ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (‖G (circleMap 0 ρ t)‖ ^ r) :=
          lintegral_add_left' hcont_F.measurable.ennreal_ofReal.aemeasurable _
      _ ≤ ENNReal.ofReal CF + ENNReal.ofReal CG := by
          rw [hrew F, hrew G]; exact add_le_add (hCF ρ hρ) (hCG ρ hρ)
  · filter_upwards [hF_rad, hG_rad] with t hFt hGt
    exact hFt.add hGt

theorem memCircleHardy_smul {r : ℝ} (c : ℂ) {f : ℝ → ℂ} (hf : MemCircleHardy r f) :
    MemCircleHardy r (fun t ↦ c * f t) := by
  obtain ⟨F, hF_diff, hFH, hF_rad⟩ := hf
  refine ⟨fun z ↦ c * F z, (differentiableOn_const c).mul hF_diff, hFH.const_mul c, ?_⟩
  filter_upwards [hF_rad] with t hFt
  exact tendsto_const_nhds.mul hFt

theorem memCircleHardy_sub {r : ℝ} (hr1 : r ≤ 1) {f g : ℝ → ℂ}
    (hf : MemCircleHardy r f) (hg : MemCircleHardy r g) :
    MemCircleHardy r (f - g) := by
  have hneg : MemCircleHardy r (fun t ↦ (-1 : ℂ) * g t) := memCircleHardy_smul (-1 : ℂ) hg
  have hsum := memCircleHardy_add hr1 hf hneg
  convert hsum using 1
  ext t
  simp [sub_eq_add_neg]

theorem memCircleHardy_exp_nat {r : ℝ} (hr0 : 0 < r) (k : ℕ) :
    MemCircleHardy r (fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) := by
  refine ⟨fun z ↦ z ^ k, differentiableOn_id.pow k,
    Complex.inHardySpace_of_bounded hr0 (C := 1) fun z hz ↦ ?_, ?_⟩
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le
  · refine Eventually.of_forall fun t ↦ ?_
    have hcont : Continuous fun R : ℝ ↦ ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ k := by
      fun_prop
    have htend : Tendsto (fun R : ℝ ↦ ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ k)
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (((1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ k)) := by
      have hc := hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1))
      simpa using hc
    have h1 : ((1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ k =
        Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) := by
      rw [Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
      congr 1; ring
    rw [h1] at htend
    simpa [mul_pow, ← Complex.exp_nat_mul, mul_assoc] using htend

/-- Membership $(1 - e^{it})^{-1} \in H^r(\mathbb{T})$ for every $0 < r < 1$
(`Proposition \ref{Hr-ConzeII}` & `Remark 3` of `arXiv:2401.00567`). -/
theorem one_sub_exp_inv_memCircleHardy {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    MemCircleHardy r (fun t : ℝ ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹) := by
  refine ⟨fun z ↦ (1 - z)⁻¹, ?_, ?_, ?_⟩
  · refine ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).inv fun z hz ↦ ?_
    intro h0
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := mem_ball_zero_iff.mp hz
    rw [hz1, norm_one] at hnorm
    linarith
  · have hbound_pt : ∀ (ρ : ℝ) (t : ℝ), ρ ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) →
        ‖(1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹‖ ≤
          max 2 ((Real.sqrt 2 * Real.sin (t / 2))⁻¹) := by
      intro ρ t hρ ht
      have hsin_pos : 0 < Real.sin (t / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      by_cases hρ_half : ρ < 1 / 2
      · have hlow : 1 / 2 ≤ ‖1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
          calc
            1 / 2 ≤ 1 - ρ := by linarith
            _ = ‖(1 : ℂ)‖ - ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
                rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
            _ ≤ ‖1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := norm_sub_norm_le _ _
        rw [norm_inv]
        refine (inv_anti₀ (by positivity) hlow).trans ?_
        norm_num
      · push Not at hρ_half
        have hsq : 2 * (Real.sin (t / 2)) ^ 2 ≤
            ‖1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
            zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero]
          have hcos_sin : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
            have h := Real.cos_two_mul (t / 2)
            rw [mul_div_cancel₀ _ two_ne_zero] at h
            linarith [Real.sin_sq_add_cos_sq (t / 2)]
          have h1 : (1 - ρ * Real.cos t) * (1 - ρ * Real.cos t) +
              (0 - ρ * Real.sin t) * (0 - ρ * Real.sin t) =
              (1 - ρ) ^ 2 + 4 * ρ * (Real.sin (t / 2)) ^ 2 := by
            calc
              (1 - ρ * Real.cos t) * (1 - ρ * Real.cos t) +
                  (0 - ρ * Real.sin t) * (0 - ρ * Real.sin t)
                = 1 - 2 * ρ * Real.cos t + ρ ^ 2 * ((Real.sin t) ^ 2 + (Real.cos t) ^ 2) := by ring
              _ = 1 - 2 * ρ * (1 - 2 * (Real.sin (t / 2)) ^ 2) + ρ ^ 2 * 1 := by
                  rw [Real.sin_sq_add_cos_sq, hcos_sin]
              _ = (1 - ρ) ^ 2 + 4 * ρ * (Real.sin (t / 2)) ^ 2 := by ring
          rw [h1]
          nlinarith [sq_nonneg (1 - ρ), sq_nonneg (Real.sin (t / 2))]
        have hlow : Real.sqrt 2 * Real.sin (t / 2) ≤
            ‖1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
          have hsq2 : (Real.sqrt 2 * Real.sin (t / 2)) ^ 2 ≤
              ‖1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt zero_le_two]
            exact hsq
          exact le_of_sq_le_sq hsq2 (norm_nonneg _)
        rw [norm_inv]
        exact (inv_anti₀ (by positivity) hlow).trans (le_max_right _ _)
    let dom : ℝ → ℝ := fun t ↦
      (2 : ℝ) ^ r + (Real.sqrt 2 / Real.pi) ^ (-r) * (t ^ (-r) + (2 * Real.pi - t) ^ (-r))
    have hdom_int : IntervalIntegrable dom volume 0 (2 * Real.pi) := by
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-r)) volume 0 (2 * Real.pi) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hint2 :
          IntervalIntegrable (fun t : ℝ ↦ (2 * Real.pi - t) ^ (-r)) volume 0 (2 * Real.pi) := by
        have hcomp := hint1.comp_sub_left (2 * Real.pi)
        simpa [sub_self, sub_zero] using hcomp.symm
      exact (intervalIntegrable_const).add ((hint1.add hint2).const_mul _)
    let C : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), dom t
    have hC0 : 0 ≤ C := by
      refine intervalIntegral.integral_nonneg Real.two_pi_pos.le fun t ht ↦ ?_
      dsimp [dom]
      have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ r := by positivity
      have h2 : (0 : ℝ) ≤ (Real.sqrt 2 / Real.pi) ^ (-r) := Real.rpow_nonneg (by positivity) _
      have h3 : (0 : ℝ) ≤ t ^ (-r) := Real.rpow_nonneg ht.1 _
      have h4 : (0 : ℝ) ≤ (2 * Real.pi - t) ^ (-r) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
      positivity
    refine (Complex.inHardySpace_iff_exists_bound hr0).mpr ⟨C, hC0, fun ρ hρ ↦ ?_⟩
    have hcont_ρ : Continuous fun t : ℝ ↦
        ‖(1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹‖ ^ r := by
      have hne : ∀ t : ℝ, 1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := fun t h0 ↦ by
        have h1 : (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h0).symm
        have hn := congrArg norm h1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hn
        linarith [hρ.2]
      exact ((by fun_prop : Continuous fun t : ℝ ↦
        (1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹).norm).rpow_const
        fun _ ↦ Or.inr hr0.le
    have hpt_le : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        ‖(1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹‖ ^ r ≤ dom t := by
      intro t ht
      have hsin_pos : 0 < Real.sin (t / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      have h1 : ‖(1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹‖ ^ r ≤
          (max 2 ((Real.sqrt 2 * Real.sin (t / 2))⁻¹)) ^ r :=
        Real.rpow_le_rpow (norm_nonneg _) (hbound_pt ρ t hρ ht) hr0.le
      have hmax_le : (max 2 ((Real.sqrt 2 * Real.sin (t / 2))⁻¹)) ^ r ≤
          (2 : ℝ) ^ r + ((Real.sqrt 2 * Real.sin (t / 2))⁻¹) ^ r := by
        have hsin_inv_nn : 0 ≤ (Real.sqrt 2 * Real.sin (t / 2))⁻¹ :=
          inv_nonneg.mpr (by positivity)
        rcases le_total 2 ((Real.sqrt 2 * Real.sin (t / 2))⁻¹) with hle | hle
        · rw [max_eq_right hle]
          linarith [Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) r]
        · rw [max_eq_left hle]
          linarith [Real.rpow_nonneg hsin_inv_nn r]
      have hsin_low : (Real.sqrt 2 / Real.pi) * min t (2 * Real.pi - t) ≤
          Real.sqrt 2 * Real.sin (t / 2) := by
        rcases le_total t Real.pi with hle | hle
        · have hj := Real.mul_le_sin (x := t / 2) (by linarith [ht.1]) (by linarith)
          have hmin : min t (2 * Real.pi - t) = t := min_eq_left (by linarith)
          rw [hmin]
          calc
            (Real.sqrt 2 / Real.pi) * t = Real.sqrt 2 * (2 / Real.pi * (t / 2)) := by ring
            _ ≤ Real.sqrt 2 * Real.sin (t / 2) := mul_le_mul_of_nonneg_left hj (by positivity)
        · have hj := Real.mul_le_sin (x := Real.pi - t / 2) (by linarith [ht.2]) (by linarith)
          have hsin_sym : Real.sin (Real.pi - t / 2) = Real.sin (t / 2) := Real.sin_pi_sub _
          rw [hsin_sym] at hj
          have hmin : min t (2 * Real.pi - t) = 2 * Real.pi - t := min_eq_right (by linarith)
          rw [hmin]
          calc
            (Real.sqrt 2 / Real.pi) * (2 * Real.pi - t) =
                Real.sqrt 2 * (2 / Real.pi * (Real.pi - t / 2)) := by ring
            _ ≤ Real.sqrt 2 * Real.sin (t / 2) := mul_le_mul_of_nonneg_left hj (by positivity)
      have hterm2 : ((Real.sqrt 2 * Real.sin (t / 2))⁻¹) ^ r ≤
          (Real.sqrt 2 / Real.pi) ^ (-r) * (t ^ (-r) + (2 * Real.pi - t) ^ (-r)) := by
        have hmin_pos : 0 < min t (2 * Real.pi - t) := lt_min ht.1 (by linarith [ht.2])
        have hinv_le : (Real.sqrt 2 * Real.sin (t / 2))⁻¹ ≤
            ((Real.sqrt 2 / Real.pi) * min t (2 * Real.pi - t))⁻¹ :=
          inv_anti₀ (by positivity) hsin_low
        calc
          ((Real.sqrt 2 * Real.sin (t / 2))⁻¹) ^ r
            ≤ (((Real.sqrt 2 / Real.pi) * min t (2 * Real.pi - t))⁻¹) ^ r :=
              Real.rpow_le_rpow (by positivity) hinv_le hr0.le
          _ = ((Real.sqrt 2 / Real.pi) * min t (2 * Real.pi - t)) ^ (-r) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity), neg_one_mul]
          _ = (Real.sqrt 2 / Real.pi) ^ (-r) * (min t (2 * Real.pi - t)) ^ (-r) :=
              Real.mul_rpow (by positivity) hmin_pos.le
          _ ≤ (Real.sqrt 2 / Real.pi) ^ (-r) * (t ^ (-r) + (2 * Real.pi - t) ^ (-r)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
              rcases le_total t (2 * Real.pi - t) with hle | hle
              · rw [min_eq_left hle]
                linarith [Real.rpow_nonneg (show 0 ≤ 2 * Real.pi - t by linarith [ht.2]) (-r)]
              · rw [min_eq_right hle]
                linarith [Real.rpow_nonneg ht.1.le (-r)]
      dsimp [dom]
      linarith
    have hint_le : ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖(1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹‖ ^ r ≤ C := by
      refine intervalIntegral.integral_mono_ae_restrict Real.two_pi_pos.le
        (hcont_ρ.intervalIntegrable _ _) hdom_int ?_
      have hdiff : ∀ᵐ t ∂volume.restrict (Icc 0 (2 * Real.pi)), t ≠ 0 ∧ t ≠ 2 * Real.pi :=
        ae_restrict_of_ae ((ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp)))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hdiff] with t ht ⟨ht0, ht2pi⟩
      exact hpt_le t ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht2pi⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hC0] at hint_le
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal hcont_ρ.integrableOn_Ioc
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hint_le
    refine (lintegral_mono fun t ↦ ?_).trans hint_le
    rw [circleMap_zero, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
  · rw [ae_iff, circleMeasure_eq_zero_iff]
    have hsub : {t : ℝ | ¬ Tendsto (fun R : ℝ ↦ (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹)
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹))} ∩
        Set.Ioc 0 (2 * Real.pi) ⊆ {2 * Real.pi} := by
      rintro t ⟨ht_not, ht_ioc⟩
      simp only [mem_singleton_iff]
      by_contra ht2pi
      have ht_ioo : t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 ht2pi⟩
      have hexp_ne : Complex.exp ((t : ℂ) * Complex.I) ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have him := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.intCast_im,
          Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
        have htn : t = (n : ℝ) * (2 * Real.pi) := by linarith
        have hn0 : (0 : ℝ) < n := by
          by_contra hle; push Not at hle
          have hnonpos : (n : ℝ) * (2 * Real.pi) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hle Real.two_pi_pos.le
          linarith [ht_ioo.1]
        have hn1 : (1 : ℤ) ≤ n := Int.cast_pos.mp hn0
        have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hge : (1 : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hn1r Real.two_pi_pos.le
        linarith [ht_ioo.2]
      have hden_ne : 1 - ((1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := by
        simpa using sub_ne_zero.mpr hexp_ne.symm
      have hcont_R : ContinuousAt
          (fun R : ℝ ↦ (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹) 1 :=
        (continuousAt_const.sub
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).inv₀ hden_ne
      exact ht_not (by simpa using hcont_R.tendsto.mono_left nhdsWithin_le_nhds)
    exact measure_mono_null hsub (measure_singleton _)

end HardyPointwiseAndRadialBounds

end Papers.arxiv_2401_00567
