module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.ConstrainedPositivity
public import TauCeti.Analysis.Sobolev.Circle.Multiplier
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

/-!
# Sobolev Realization of the Linearized Wave Operator

Constructs the Sobolev realization of the linearized operator
$\mathcal{L} = -\partial_u (c^2 - 2\eta) \partial_u - 1 + 2\eta''$ (`lin-operator`) and the
shifted coercive Sturm–Liouville operator $\mathcal{L}_\mu = \mathcal{L} + \mu I$ on
$H^1_{\mathrm{per}}(\mathbb{T})$, together with Parseval, reality, and Gårding energy identities.

## Main declarations
- `fourierPairing_add_left`, `fourierPairing_add_right`, `fourierPairing_smul_left`,
  `fourierPairing_smul_right`, `fourierPairing_re_eq_inner`: algebraic linearity and $L^2$ inner
  product bridge for `fourierPairing`.
- `liftPeriodicCircle`, `liftPeriodicContinuous`, `realProfile`, `sobolevOfSmoothPeriodic₁`,
  `sobolevOfSmoothPeriodic₂`: canonical bridge between $2\pi$-periodic smooth functions on
  $\mathbb{R}$ and `TauCeti.CircleSobolev s ℂ`.
- `re_fourierPairing_eq_l2InnerPer`: Parseval identity equating
  $\mathrm{Re}\,\langle a, b \rangle_{L^2(\mathbb{T})}$ with
  $\int_{-\pi}^{\pi} (\mathrm{realProfile}\,a)(u) (\mathrm{realProfile}\,b)(u)\,du$.
- `smoothMulOp`, `slShiftMu`, `slSobolevOp`, `shiftedSlSobolevOp`, `slEnergyPairing`,
  `slEnergyPairing_inclusion`, `slEnergyPairing_bounds`, `fourierPairing_smoothMulOp_symm`:
  Sobolev realization of $\mathcal{L}$, shifted coercive operator $\mathcal{L}_\mu$, Green's
  identity, and Gårding norm equivalence on $H^1_{\mathrm{per}}(\mathbb{T})$.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `lin-model` (eq. 264), `lin-operator` (eq. 637), and the energy-method setup in the proof of
    `theorem-2` (line 888).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral TauCeti
open scoped Topology InnerProductSpace

local instance instFactTwoPiPosSob : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Fourier Pairing Linearity and Real-Valued Subspace API -/

private lemma summable_fourierPairing {s : ℝ}
    (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    Summable fun n : ℤ ↦ a.coeff n * starRingEnd ℂ (b.coeff n) := by
  refine Summable.of_norm_bounded
    (((CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable.add
      (CircleSobolev.hasSum_sq_weight_mul_norm_coeff b).summable).mul_left (1 / 2)) fun n ↦ ?_
  rw [norm_mul, starRingEnd_apply, norm_star]
  have hw := CircleSobolev.weight_mul_weight_neg s n
  set x := CircleSobolev.weight s n * ‖a.coeff n‖
  set y := CircleSobolev.weight (-s) n * ‖b.coeff n‖
  have hxy : ‖a.coeff n‖ * ‖b.coeff n‖ = x * y := by
    calc ‖a.coeff n‖ * ‖b.coeff n‖ = 1 * (‖a.coeff n‖ * ‖b.coeff n‖) := by ring
      _ = x * y := by rw [← hw]; dsimp [x, y]; ring
  rw [hxy]; nlinarith [sq_nonneg (x - y)]

/-- Additivity in the first argument of `fourierPairing`. -/
theorem fourierPairing_add_left {s : ℝ} (a₁ a₂ : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    fourierPairing (a₁ + a₂) b = fourierPairing a₁ b + fourierPairing a₂ b := by
  rw [fourierPairing_def, fourierPairing_def, fourierPairing_def, ← mul_add, ← Summable.tsum_add
    (summable_fourierPairing a₁ b) (summable_fourierPairing a₂ b)]
  congr 1; refine tsum_congr fun n ↦ ?_
  simp [CircleSobolev.coeff_add, Pi.add_apply, add_mul]

/-- Additivity in the second argument of `fourierPairing`. -/
theorem fourierPairing_add_right {s : ℝ} (a : CircleSobolev s ℂ) (b₁ b₂ : CircleSobolev (-s) ℂ) :
    fourierPairing a (b₁ + b₂) = fourierPairing a b₁ + fourierPairing a b₂ := by
  rw [fourierPairing_def, fourierPairing_def, fourierPairing_def, ← mul_add, ← Summable.tsum_add
    (summable_fourierPairing a b₁) (summable_fourierPairing a b₂)]
  congr 1; refine tsum_congr fun n ↦ ?_
  simp [CircleSobolev.coeff_add, Pi.add_apply, map_add, mul_add]

/-- Real homogeneity in the first argument of `fourierPairing`. -/
theorem fourierPairing_smul_left {s : ℝ} (r : ℝ)
    (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    fourierPairing (r • a) b = (r : ℂ) * fourierPairing a b := by
  rw [fourierPairing_def, fourierPairing_def]
  have hfn : (fun n : ℤ ↦ (r • a).coeff n * starRingEnd ℂ (b.coeff n)) =
      fun n ↦ (r : ℂ) * (a.coeff n * starRingEnd ℂ (b.coeff n)) := funext fun n ↦ by
    rw [← Complex.coe_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, tsum_mul_left]; ring

/-- Real homogeneity in the second argument of `fourierPairing`. -/
theorem fourierPairing_smul_right {s : ℝ} (r : ℝ)
    (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    fourierPairing a (r • b) = (r : ℂ) * fourierPairing a b := by
  rw [fourierPairing_def, fourierPairing_def]
  have hfn : (fun n : ℤ ↦ a.coeff n * starRingEnd ℂ ((r • b).coeff n)) =
      fun n ↦ (r : ℂ) * (a.coeff n * starRingEnd ℂ (b.coeff n)) := funext fun n ↦ by
    rw [← Complex.coe_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, map_mul,
      Complex.conj_ofReal]
    ring
  rw [hfn, tsum_mul_left]; ring

/-- Negation in the first argument of `fourierPairing`. -/
theorem fourierPairing_neg_left {s : ℝ} (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    fourierPairing (-a) b = -fourierPairing a b := by
  simpa using fourierPairing_smul_left (-1) a b

/-- Zero in the first argument of `fourierPairing`. -/
@[simp]
theorem fourierPairing_zero_left {s : ℝ} (b : CircleSobolev (-s) ℂ) :
    fourierPairing (0 : CircleSobolev s ℂ) b = 0 := by
  simpa using fourierPairing_smul_left 0 (0 : CircleSobolev s ℂ) b

/-- Bridge from `fourierPairing` on $H^0(\mathbb{T})$ to the complex $L^2(\mathbb{T})$ inner
product. -/
theorem fourierPairing_zero_eq_inner (a : CircleSobolev 0 ℂ)
    {b : CircleSobolev (-0) ℂ} {b' : CircleSobolev 0 ℂ} (hb : ∀ n, b.coeff n = b'.coeff n) :
    fourierPairing a b = (2 * Real.pi : ℂ) *
      inner ℂ (CircleSobolev.toLpₗᵢ (2 * Real.pi) b')
        (CircleSobolev.toLpₗᵢ (2 * Real.pi) a) := by
  rw [fourierPairing_def, LinearIsometryEquiv.inner_map_map, CircleSobolev.inner_eq_tsum]
  congr 1; refine tsum_congr fun n ↦ ?_
  simp only [hb n, zero_mul, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    RCLike.inner_apply, mul_comm]

/-- Real part of `fourierPairing f (inclusion v)` as a continuous $\mathbb{R}$-linear inner product
on $H^1(\mathbb{T})$. -/
theorem fourierPairing_re_eq_inner (f : CircleSobolev 0 ℂ) (v : CircleSobolev 1 ℂ) :
    (fourierPairing f (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v)).re =
      (2 * Real.pi) *
        (inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v) f).re := by
  have h1 := fourierPairing_zero_eq_inner f
    (b := CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v)
    (b' := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v)
    fun n ↦ by simp [CircleSobolev.coeff_inclusion]
  rw [h1, LinearIsometryEquiv.inner_map_map]
  have hpi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi, Complex.re_ofReal_mul]

/-- The zero Sobolev element is real-valued. -/
theorem isRealValued_zero {s : ℝ} : IsRealValued (0 : CircleSobolev s ℂ) :=
  (isRealValued_iff _).mpr fun n ↦ by simp

/-- Sum of real-valued Sobolev elements is real-valued. -/
theorem isRealValued_add {s : ℝ} {a b : CircleSobolev s ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) : IsRealValued (a + b) :=
  (isRealValued_iff _).mpr fun n ↦ by
    simp [(isRealValued_iff a).mp ha n, (isRealValued_iff b).mp hb n]

/-- Difference of real-valued Sobolev elements is real-valued. -/
theorem isRealValued_sub {s : ℝ} {a b : CircleSobolev s ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) : IsRealValued (a - b) :=
  (isRealValued_iff _).mpr fun n ↦ by
    simp [(isRealValued_iff a).mp ha n, (isRealValued_iff b).mp hb n]

/-- Real scalar multiple of a real-valued Sobolev element is real-valued. -/
theorem isRealValued_real_smul {s : ℝ} (r : ℝ) {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (r • a) :=
  (isRealValued_iff _).mpr fun n ↦ by
    simp [Complex.real_smul, (isRealValued_iff a).mp ha n]

/-- Negation preserves `IsRealValued`. -/
theorem isRealValued_neg {s : ℝ} {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (-a) := by
  simpa using isRealValued_real_smul (-1) ha

/-- Sobolev inclusions preserve `IsRealValued`. -/
theorem isRealValued_inclusion {s t : ℝ} (h : t ≤ s) {a : CircleSobolev s ℂ}
    (ha : IsRealValued a) : IsRealValued (CircleSobolev.inclusion h a) :=
  (isRealValued_iff _).mpr fun n ↦ by
    simp [(isRealValued_iff a).mp ha n]

/-- Spatial differentiation on $\mathbb{T}$ preserves `IsRealValued`. -/
theorem isRealValued_derivative {s t : ℝ} (h : s + 1 ≤ t) {a : CircleSobolev t ℂ}
    (ha : IsRealValued a) :
    IsRealValued (CircleSobolev.derivative (2 * Real.pi) h a) := by
  refine (isRealValued_iff _).mpr fun n ↦ ?_
  simp only [CircleSobolev.coeff_derivative, smul_eq_mul, map_mul, map_div₀, Complex.conj_I,
    map_intCast, Complex.conj_ofReal, map_ofNat]
  rw [(isRealValued_iff a).mp ha n]
  push_cast; ring

/-- The zero-mean projection $\Pi_0$ preserves `IsRealValued`. -/
theorem isRealValued_projZeroMean {s : ℝ} {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (projZeroMean a) :=
  (isRealValued_iff _).mpr fun n ↦ by
    simp only [coeff_projZeroMean, neg_eq_zero]
    split_ifs
    · simp
    · exact (isRealValued_iff a).mp ha n

/-- The periodic antiderivative $\Pi_0 \partial_u^{-1} \Pi_0$ preserves `IsRealValued`. -/
theorem isRealValued_invDerivZeroMean {s : ℝ} {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (invDerivZeroMean a) :=
  (isRealValued_iff _).mpr fun n ↦ by
    simp only [coeff_invDerivZeroMean, neg_eq_zero]
    split_ifs with hn
    · simp
    · simp only [map_mul, map_inv₀, Complex.conj_I, map_intCast]
      rw [(isRealValued_iff a).mp ha n]
      push_cast; ring

/-! ### Periodic Lifting, Continuous Profiles, and Parseval Bridge -/

private lemma cd_step_sob {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) := hf.deriv'

/-- Smoothness (`ContDiff ℝ ⊤`) is preserved under differentiation. -/
theorem contDiff_top_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_infty.mpr fun n ↦ cd_step_sob (hf.of_le (by simp))

/-- Periodicity with period $2\pi$ is preserved under differentiation. -/
theorem periodic_deriv_two_pi {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun u ↦ by
  have h1 : deriv (fun v ↦ f (v + 2 * Real.pi)) u = deriv f (u + 2 * Real.pi) := by
    simpa using deriv_comp_add_const f (2 * Real.pi) u
  rw [← h1, show (fun v ↦ f (v + 2 * Real.pi)) = f from funext hf]

/-- Lift a $2\pi$-periodic real function $f : \mathbb{R} \to \mathbb{R}$ to
$\mathbb{T} = \mathrm{AddCircle}(2\pi) \to \mathbb{C}$. -/
noncomputable def liftPeriodicCircle (f : ℝ → ℝ) (hf : Function.Periodic f (2 * Real.pi)) :
    AddCircle (2 * Real.pi) → ℂ :=
  Function.Periodic.lift (f := fun x : ℝ ↦ (f x : ℂ)) fun x ↦ by simp [hf x]

@[simp]
theorem liftPeriodicCircle_coe (f : ℝ → ℝ) (hf : Function.Periodic f (2 * Real.pi)) (x : ℝ) :
    liftPeriodicCircle f hf (x : AddCircle (2 * Real.pi)) = (f x : ℂ) :=
  Function.Periodic.lift_coe (f := fun y : ℝ ↦ (f y : ℂ)) (fun y ↦ by simp [hf y]) x

/-- Continuous bundled map on $\mathrm{AddCircle}(2\pi)$ lifted from a continuous $2\pi$-periodic
real function. -/
noncomputable def liftPeriodicContinuous (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨liftPeriodicCircle f hf, continuous_coinduced_dom.2 (Complex.continuous_ofReal.comp hcont)⟩

@[simp]
theorem liftPeriodicContinuous_coe (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) (x : ℝ) :
    liftPeriodicContinuous f hf hcont (x : AddCircle (2 * Real.pi)) = (f x : ℂ) :=
  liftPeriodicCircle_coe f hf x

/-- Real-valued continuous $2\pi$-periodic profile extracted from
$a \in H^1_{\mathrm{per}}(\mathbb{T})$ via Sobolev embedding
$H^1(\mathbb{T}) \hookrightarrow C(\mathbb{T})$. -/
@[expose] noncomputable def realProfile (a : CircleSobolev 1 ℂ) (u : ℝ) : ℝ :=
  (CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1) a
    (u : AddCircle (2 * Real.pi))).re

/-- Definitional unfolding of `realProfile`. -/
theorem realProfile_def (a : CircleSobolev 1 ℂ) (u : ℝ) :
    realProfile a u =
      (CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1) a
        (u : AddCircle (2 * Real.pi))).re := rfl

theorem realProfile_periodic (a : CircleSobolev 1 ℂ) :
    Function.Periodic (realProfile a) (2 * Real.pi) := fun u ↦ by
  simp only [realProfile_def]
  rw [show ((u + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (u : AddCircle (2 * Real.pi)) from
    QuotientAddGroup.eq.mpr (by
      rw [show -(u + 2 * Real.pi) + u = -(2 * Real.pi) by ring]
      exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples (2 * Real.pi)))]

theorem realProfile_continuous (a : CircleSobolev 1 ℂ) : Continuous (realProfile a) :=
  Complex.continuous_re.comp
    ((CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1) a).continuous.comp
      (AddCircle.continuous_mk' (2 * Real.pi)))

@[simp]
theorem realProfile_zero (u : ℝ) : realProfile 0 u = 0 := by
  simp [realProfile_def]

@[simp]
theorem realProfile_add (a b : CircleSobolev 1 ℂ) (u : ℝ) :
    realProfile (a + b) u = realProfile a u + realProfile b u := by
  simp [realProfile_def]

@[simp]
theorem realProfile_sub (a b : CircleSobolev 1 ℂ) (u : ℝ) :
    realProfile (a - b) u = realProfile a u - realProfile b u := by
  simp [realProfile_def]

@[simp]
theorem realProfile_real_smul (r : ℝ) (a : CircleSobolev 1 ℂ) (u : ℝ) :
    realProfile (r • a) u = r * realProfile a u := by
  rw [realProfile_def, realProfile_def, ContinuousLinearMap.map_smul_of_tower,
    ContinuousMap.coe_smul, Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul]

/-- Uniform bound on `|realProfile a u|` in terms of `‖a‖` via the Sobolev embedding
$H^1(\mathbb{T}) \hookrightarrow C(\mathbb{T})$. -/
theorem abs_realProfile_le (a : CircleSobolev 1 ℂ) :
    ∃ K > 0, ∀ u : ℝ, |realProfile a u| ≤ K * ‖a‖ := by
  set K := √(∑' n, CircleSobolev.weight (-(2 * (1 : ℝ))) n)
  have hK : 0 < K := by
    refine Real.sqrt_pos.mpr ?_
    have hsum := CircleSobolev.summable_weight (r := -(2 * (1 : ℝ))) (by norm_num)
    have h0 : 0 < CircleSobolev.weight (-(2 * (1 : ℝ))) 0 := CircleSobolev.weight_pos _ _
    exact h0.trans_le (Summable.le_tsum hsum 0 fun n _ ↦ CircleSobolev.weight_nonneg _ n)
  refine ⟨K, hK, fun u ↦ ?_⟩
  rw [realProfile_def]
  calc |((CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1) a)
          (u : AddCircle (2 * Real.pi))).re|
      ≤ ‖(CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1) a)
          (u : AddCircle (2 * Real.pi))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1) a‖ :=
        ContinuousMap.norm_coe_le_norm _ _
    _ ≤ K * ‖a‖ := CircleSobolev.norm_toContinuousMap_le (2 * Real.pi) (by norm_num) a

private lemma toContinuousMap_real_of_isRealValued {s : ℝ} (hs : 1 / 2 < s)
    {a : CircleSobolev s ℂ} (ha : IsRealValued a) (x : AddCircle (2 * Real.pi)) :
    (CircleSobolev.toContinuousMap (2 * Real.pi) hs a x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have heval := (ContinuousMap.evalCLM ℂ x).hasSum
    ((CircleSobolev.toContinuousMap (2 * Real.pi) hs).hasSum (CircleSobolev.hasSum_single a))
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasSum heval
  have heq : (fun n : ℤ ↦ Complex.conjCLE.toContinuousLinearMap
      ((ContinuousMap.evalCLM ℂ x)
        (CircleSobolev.toContinuousMap (2 * Real.pi) hs (CircleSobolev.single n (a.coeff n))))) =
      fun n : ℤ ↦ (ContinuousMap.evalCLM ℂ x)
        (CircleSobolev.toContinuousMap (2 * Real.pi) hs
          (CircleSobolev.single (-n) (a.coeff (-n)))) := funext fun n ↦ by
    rw [ContinuousMap.evalCLM_apply, ContinuousMap.evalCLM_apply,
      CircleSobolev.toContinuousMap_single, CircleSobolev.toContinuousMap_single]
    change starRingEnd ℂ (fourier n x • a.coeff n) = fourier (-n) x • a.coeff (-n)
    rw [smul_eq_mul, smul_eq_mul, map_mul, ← fourier_neg, ← (isRealValued_iff a).mp ha n]
  have heval_neg : HasSum (fun n : ℤ ↦ (ContinuousMap.evalCLM ℂ x)
      (CircleSobolev.toContinuousMap (2 * Real.pi) hs (CircleSobolev.single (-n) (a.coeff (-n)))))
      (CircleSobolev.toContinuousMap (2 * Real.pi) hs a x) :=
    (Equiv.neg ℤ).hasSum_iff.mpr heval
  change HasSum (fun n : ℤ ↦ Complex.conjCLE.toContinuousLinearMap
      ((ContinuousMap.evalCLM ℂ x)
        (CircleSobolev.toContinuousMap (2 * Real.pi) hs (CircleSobolev.single n (a.coeff n)))))
      _ at hconj
  rw [heq] at hconj
  exact hconj.unique heval_neg

/-- Parseval identity equating the real Fourier pairing of two real-valued $H^1(\mathbb{T})$
elements with the real $L^2([-\pi, \pi])$ inner product of their continuous profiles. -/
theorem re_fourierPairing_eq_l2InnerPer {a b : CircleSobolev 1 ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) :
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b)).re =
      l2InnerPer (realProfile a) (realProfile b) := by
  set Fa := CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1) a
  set Fb := CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1) b
  have hinner_lp := fourierPairing_zero_eq_inner
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
    (b := CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b)
    (b' := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b)
    fun n ↦ by simp [CircleSobolev.coeff_inclusion]
  rw [CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * Real.pi)
      (by norm_num : (1 : ℝ) / 2 < 1),
    CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * Real.pi)
      (by norm_num : (1 : ℝ) / 2 < 1),
    L2.inner_def] at hinner_lp
  have hhae : (fun x : AddCircle (2 * Real.pi) ↦
      inner ℂ (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ Fb x)
        (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ Fa x)) =ᶠ[ae AddCircle.haarAddCircle]
      fun x ↦ Fa x * starRingEnd ℂ (Fb x) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle Fa,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle Fb] with x hxa hxb
    dsimp only [Fa, Fb] at hxa hxb
    rw [hxa, hxb, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hhae, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, Complex.real_smul] at hinner_lp
  have hfp : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b) =
      ∫ u in (-Real.pi)..Real.pi, Fa u * starRingEnd ℂ (Fb u) := by
    rw [hinner_lp]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [hpi]
  rw [hfp, ← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm]
  · rw [l2InnerPer_def]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have h1 := toContinuousMap_real_of_isRealValued (by norm_num : (1 : ℝ) / 2 < 1) ha u
    have h2 := toContinuousMap_real_of_isRealValued (by norm_num : (1 : ℝ) / 2 < 1) hb u
    simp [Complex.reCLM_apply, realProfile_def, Fa, Fb, h1, h2]
  · exact ((Fa.continuous.mul (Complex.continuous_conj.comp Fb.continuous)).comp
      (AddCircle.continuous_mk' (2 * Real.pi))).intervalIntegrable _ _

private lemma fourierCoeff_liftPeriodicContinuous_deriv (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℤ) :
    fourierCoeff (liftPeriodicContinuous (deriv f) (periodic_deriv_two_pi hf)
      (contDiff_top_deriv hsm).continuous) n =
      (2 * Real.pi * Complex.I * (n : ℂ) / (2 * Real.pi : ℝ)) *
        fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) n := by
  rw [fourierCoeff_eq_intervalIntegral _ n (-Real.pi),
    fourierCoeff_eq_intervalIntegral _ n (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, Complex.real_smul, Complex.real_smul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  set α : ℂ := -2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ)
  have hderiv_exp : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ ↦ Complex.exp (α * (y : ℂ))) (α * Complex.exp (α * (x : ℂ))) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ α * (y : ℂ)) (α * 1) x :=
      (Complex.ofRealCLM.hasDerivAt).const_mul α
    exact h1.cexp.congr_deriv (by ring)
  have hderiv_f : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (f y : ℂ)) ((deriv f x : ℝ) : ℂ) x := fun x ↦
    ((hsm.differentiable (by simp) x).hasDerivAt).ofReal_comp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Real.pi) (b := Real.pi)
    (fun x _ ↦ hderiv_exp x) (fun x _ ↦ hderiv_f x)
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).const_mul α
      |>.intervalIntegrable _ _)
    ((Complex.continuous_ofReal.comp (contDiff_top_deriv hsm).continuous).intervalIntegrable _ _)
  have hper_exp : Complex.exp (α * (Real.pi : ℂ)) =
      Complex.exp (α * ((-Real.pi : ℝ) : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-n, ?_⟩
    dsimp [α]; push_cast; field_simp [hpiC]; ring
  have hper_f : (f Real.pi : ℂ) = (f (-Real.pi) : ℂ) := by
    have h := hf (-Real.pi)
    have hpi2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hpi2] at h; exact congrArg Complex.ofReal h
  rw [hper_exp, hper_f, sub_self, zero_sub] at hibp
  have hlhs : ∫ x in (-Real.pi)..Real.pi,
      fourier (-n) (x : AddCircle (2 * Real.pi)) •
        liftPeriodicContinuous (deriv f) (periodic_deriv_two_pi hf)
          (contDiff_top_deriv hsm).continuous (x : AddCircle (2 * Real.pi)) =
      ∫ x in (-Real.pi)..Real.pi,
        Complex.exp (α * (x : ℂ)) * ((deriv f x : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hexp : fourier (-n) (x : AddCircle (2 * Real.pi)) = Complex.exp (α * (x : ℂ)) := by
      rw [fourier_coe_apply]; congr 1; dsimp only [α]; push_cast; ring
    rw [liftPeriodicContinuous_coe, smul_eq_mul, hexp]
  have hrhs : ∫ x in (-Real.pi)..Real.pi,
      fourier (-n) (x : AddCircle (2 * Real.pi)) •
        liftPeriodicContinuous f hf hsm.continuous (x : AddCircle (2 * Real.pi)) =
      ∫ x in (-Real.pi)..Real.pi, Complex.exp (α * (x : ℂ)) * (f x : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hexp : fourier (-n) (x : AddCircle (2 * Real.pi)) = Complex.exp (α * (x : ℂ)) := by
      rw [fourier_coe_apply]; congr 1; dsimp only [α]; push_cast; ring
    rw [liftPeriodicContinuous_coe, smul_eq_mul, hexp]
  rw [hlhs, hrhs, hibp, ← intervalIntegral.integral_neg,
    show (fun x : ℝ ↦ -(α * Complex.exp (α * (x : ℂ)) * (f x : ℂ))) =
      fun x : ℝ ↦ (-α) * (Complex.exp (α * (x : ℂ)) * (f x : ℂ)) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul]
  have halpha : -α = 2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ) := by
    dsimp [α]; ring
  rw [halpha]; ring

/-- Canonical $H^1_{\mathrm{per}}(\mathbb{T})$ embedding of a smooth $2\pi$-periodic real
function, realizing `realProfile` and `IsRealValued`. -/
noncomputable def sobolevOfSmoothPeriodic₁ (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    CircleSobolev 1 ℂ :=
  (CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq (2 * Real.pi)
    (liftPeriodicContinuous f hf hsm.continuous)
    (liftPeriodicContinuous (deriv f) (periodic_deriv_two_pi hf)
      (contDiff_top_deriv hsm).continuous)
    fun x ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ (f y : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
        ((hsm.differentiable (by simp) x).hasDerivAt).ofReal_comp
      simpa [liftPeriodicContinuous_coe] using hd).choose

theorem sobolevOfSmoothPeriodic₁_props (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    let a := sobolevOfSmoothPeriodic₁ f hf hsm
    CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1) a =
      liftPeriodicContinuous f hf hsm.continuous ∧
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) a =
      CircleSobolev.ofContinuousMap (2 * Real.pi)
        (liftPeriodicContinuous (deriv f) (periodic_deriv_two_pi hf)
          (contDiff_top_deriv hsm).continuous) ∧
    realProfile a = f ∧ IsRealValued a := by
  dsimp only
  have hspec := (CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq (2 * Real.pi)
    (liftPeriodicContinuous f hf hsm.continuous)
    (liftPeriodicContinuous (deriv f) (periodic_deriv_two_pi hf)
      (contDiff_top_deriv hsm).continuous)
    fun x ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ (f y : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
        ((hsm.differentiable (by simp) x).hasDerivAt).ofReal_comp
      simpa [liftPeriodicContinuous_coe] using hd).choose_spec
  have hcm : CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
      (sobolevOfSmoothPeriodic₁ f hf hsm) = liftPeriodicContinuous f hf hsm.continuous := hspec.1
  refine ⟨hspec.1, hspec.2, funext fun u ↦ ?_, (isRealValued_iff _).mpr fun n ↦ ?_⟩
  · rw [realProfile_def, hcm, liftPeriodicContinuous_coe, Complex.ofReal_re]
  · have hcoeff : ∀ k : ℤ, (sobolevOfSmoothPeriodic₁ f hf hsm).coeff k =
        fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) k := fun k ↦ by
      have h := (CircleSobolev.toContinuousMap_eq_iff (2 * Real.pi)
        (by norm_num : (1 : ℝ) / 2 < 1) (sobolevOfSmoothPeriodic₁ f hf hsm)
        (liftPeriodicContinuous f hf hsm.continuous)).mp hspec.1 k
      exact h.symm
    rw [hcoeff (-n), hcoeff n, fourierCoeff_eq_intervalIntegral _ (-n) (-Real.pi),
      fourierCoeff_eq_intervalIntegral _ n (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring, Complex.real_smul, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    have hint_f : IntervalIntegrable (fun x : ℝ ↦
        fourier (-n) (x : AddCircle (2 * Real.pi)) •
          liftPeriodicContinuous f hf hsm.continuous (x : AddCircle (2 * Real.pi)))
        volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hcont_l : Continuous (fun x : ℝ ↦
          liftPeriodicContinuous f hf hsm.continuous (x : AddCircle (2 * Real.pi))) :=
        (liftPeriodicContinuous f hf hsm.continuous).continuous.comp
          (AddCircle.continuous_mk' (2 * Real.pi))
      exact ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).smul hcont_l
    have hconj_int : starRingEnd ℂ
        (∫ x in (-Real.pi)..Real.pi,
          fourier (-n) (x : AddCircle (2 * Real.pi)) •
            liftPeriodicContinuous f hf hsm.continuous (x : AddCircle (2 * Real.pi))) =
        ∫ x in (-Real.pi)..Real.pi, starRingEnd ℂ
          (fourier (-n) (x : AddCircle (2 * Real.pi)) •
            liftPeriodicContinuous f hf hsm.continuous (x : AddCircle (2 * Real.pi))) := by
      rw [← Complex.conjCLE_apply]
      change Complex.conjCLE.toContinuousLinearMap _ = _
      rw [((Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm hint_f).symm]
      rfl
    rw [hconj_int]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [liftPeriodicContinuous_coe, smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal,
      ← fourier_neg]

/-- Canonical $H^2_{\mathrm{per}}(\mathbb{T})$ embedding of a smooth $2\pi$-periodic real
function. -/
noncomputable def sobolevOfSmoothPeriodic₂ (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    CircleSobolev 2 ℂ :=
  CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 1 + 1)
    (CircleSobolev.exists_inclusion_eq_and_derivative_eq (2 * Real.pi)
      (sobolevOfSmoothPeriodic₁ f hf hsm)
      (sobolevOfSmoothPeriodic₁ (deriv f) (periodic_deriv_two_pi hf) (contDiff_top_deriv hsm))
      fun n ↦ by
        have h1 := (sobolevOfSmoothPeriodic₁_props f hf hsm).1
        have h2 := (sobolevOfSmoothPeriodic₁_props (deriv f) (periodic_deriv_two_pi hf)
          (contDiff_top_deriv hsm)).1
        have hc1 := ((CircleSobolev.toContinuousMap_eq_iff (2 * Real.pi)
          (by norm_num : (1 : ℝ) / 2 < 1) _ _).mp h1 n).symm
        have hc2 := ((CircleSobolev.toContinuousMap_eq_iff (2 * Real.pi)
          (by norm_num : (1 : ℝ) / 2 < 1) _ _).mp h2 n).symm
        rw [hc1, hc2, smul_eq_mul, fourierCoeff_liftPeriodicContinuous_deriv f hf hsm n]).choose

theorem sobolevOfSmoothPeriodic₂_props (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    let a := sobolevOfSmoothPeriodic₂ f hf hsm
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a =
      sobolevOfSmoothPeriodic₁ f hf hsm ∧
    CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num) a =
      sobolevOfSmoothPeriodic₁ (deriv f) (periodic_deriv_two_pi hf) (contDiff_top_deriv hsm) := by
  have hspec := (CircleSobolev.exists_inclusion_eq_and_derivative_eq (2 * Real.pi)
    (sobolevOfSmoothPeriodic₁ f hf hsm)
    (sobolevOfSmoothPeriodic₁ (deriv f) (periodic_deriv_two_pi hf) (contDiff_top_deriv hsm))
    fun n ↦ by
      have h1 := (sobolevOfSmoothPeriodic₁_props f hf hsm).1
      have h2 := (sobolevOfSmoothPeriodic₁_props (deriv f) (periodic_deriv_two_pi hf)
        (contDiff_top_deriv hsm)).1
      have hc1 := ((CircleSobolev.toContinuousMap_eq_iff (2 * Real.pi)
        (by norm_num : (1 : ℝ) / 2 < 1) _ _).mp h1 n).symm
      have hc2 := ((CircleSobolev.toContinuousMap_eq_iff (2 * Real.pi)
        (by norm_num : (1 : ℝ) / 2 < 1) _ _).mp h2 n).symm
      rw [hc1, hc2, smul_eq_mul, fourierCoeff_liftPeriodicContinuous_deriv f hf hsm n]).choose_spec
  refine ⟨?_, ?_⟩
  · dsimp only [sobolevOfSmoothPeriodic₂]
    rw [CircleSobolev.inclusion_inclusion]
    exact hspec.1
  · dsimp only [sobolevOfSmoothPeriodic₂]
    rw [CircleSobolev.derivative_inclusion]
    exact hspec.2

/-- Realness of `sobolevOfSmoothPeriodic₂`. -/
theorem isRealValued_sobolevOfSmoothPeriodic₂ (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    IsRealValued (sobolevOfSmoothPeriodic₂ f hf hsm) := by
  have hinc := (sobolevOfSmoothPeriodic₂_props f hf hsm).1
  have hr := (sobolevOfSmoothPeriodic₁_props f hf hsm).2.2.2
  refine (isRealValued_iff _).mpr fun n ↦ ?_
  have hc : ∀ m, (sobolevOfSmoothPeriodic₂ f hf hsm).coeff m =
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (sobolevOfSmoothPeriodic₂ f hf hsm)).coeff m := fun m ↦
    (congrFun (CircleSobolev.coeff_inclusion _ _) m).symm
  rw [hc (-n), hc n, hinc]
  exact (isRealValued_iff _).mp hr n

/-! ### Multiplication Operators and Sobolev Sturm–Liouville Realization -/

/-- Bounded multiplication operator $a \mapsto f \cdot a$ on $H^s(\mathbb{T}; \mathbb{C})$ for a
continuous $2\pi$-periodic real function $f$. -/
@[expose] noncomputable def smoothMulOp (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) {s : ℝ} :
    CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  CircleSobolev.mulFourierSeries (fourierCoeff (liftPeriodicContinuous f hf hcont))

/-- Definitional unfolding of `smoothMulOp`. -/
theorem smoothMulOp_def (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) {s : ℝ} :
    smoothMulOp f hf hcont (s := s) =
      CircleSobolev.mulFourierSeries (fourierCoeff (liftPeriodicContinuous f hf hcont)) := rfl

/-- Real-valued $2\pi$-periodic smooth multiplication preserves `IsRealValued`. -/
theorem isRealValued_smoothMulOp {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f)
    {s : ℝ} {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (smoothMulOp f hf hsm.continuous a) := by
  have hsm_lift : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦
      liftPeriodicContinuous f hf hsm.continuous (x : AddCircle (2 * Real.pi)) := by
    simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hsm
  have hsum := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hsm_lift |s|
  have hfc : ∀ m : ℤ,
      fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) (-m) =
        starRingEnd ℂ (fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) m) :=
    fun m ↦ by
      have h1 := (sobolevOfSmoothPeriodic₁_props f hf hsm).1
      have hc : ∀ k, (sobolevOfSmoothPeriodic₁ f hf hsm).coeff k =
          fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) k := fun k ↦
        ((CircleSobolev.toContinuousMap_eq_iff (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
          _ _).mp h1 k).symm
      rw [← hc (-m), ← hc m]
      exact (isRealValued_iff _).mp (sobolevOfSmoothPeriodic₁_props f hf hsm).2.2.2 m
  refine (isRealValued_iff _).mpr fun n ↦ ?_
  rw [smoothMulOp_def, CircleSobolev.coeff_mulFourierSeries hsum,
    CircleSobolev.coeff_mulFourierSeries hsum]
  have hs_sum : Summable fun m : ℤ ↦
      fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) m • a.coeff (n - m) := by
    have h := ((CircleSobolev.hasSum_mulFourierSeries_apply hsum a).mapL
      (CircleSobolev.coeffCLM n)).summable
    simpa [CircleSobolev.coeffCLM_apply, CircleSobolev.coeff_smul,
      CircleSobolev.coeff_shift] using h
  have hconj : starRingEnd ℂ
      (∑' m : ℤ, fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) m • a.coeff (n - m)) =
      ∑' m : ℤ, starRingEnd ℂ
        (fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) m • a.coeff (n - m)) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum hs_sum.hasSum).tsum_eq.symm
  rw [hconj]
  conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, smul_eq_mul, map_mul, hfc m, Complex.conj_conj]
  rw [← (isRealValued_iff a).mp ha (n - -m)]
  congr 2; ring

/-- Real-valued $L^2(\mathbb{T})$ symmetry of `smoothMulOp f` under `fourierPairing`. -/
theorem fourierPairing_smoothMulOp_symm {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f)
    (a b : CircleSobolev 0 ℂ) :
    fourierPairing (smoothMulOp f hf hsm.continuous a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b) =
      fourierPairing a
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (smoothMulOp f hf hsm.continuous b)) := by
  rw [fourierPairing_zero_eq_inner (smoothMulOp f hf hsm.continuous a)
      (b' := b) fun n ↦ by simp [CircleSobolev.coeff_inclusion],
    fourierPairing_zero_eq_inner a
      (b' := smoothMulOp f hf hsm.continuous b) fun n ↦ by simp [CircleSobolev.coeff_inclusion]]
  congr 1
  have hsm_lift : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦
      liftPeriodicContinuous f hf hsm.continuous (x : AddCircle (2 * Real.pi)) := by
    simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hsm
  have hmul_eq : (smoothMulOp f hf hsm.continuous : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ) =
      CircleSobolev.multiplicationOperator (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ
        (liftPeriodicContinuous f hf hsm.continuous)) := by
    rw [smoothMulOp_def]
    exact CircleSobolev.mulFourierSeries_fourierCoeff_eq_multiplicationOperator hsm_lift
  rw [hmul_eq, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [CircleSobolev.toLpₗᵢ_multiplicationOperator_ae
      (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ
        (liftPeriodicContinuous f hf hsm.continuous)) a,
    CircleSobolev.toLpₗᵢ_multiplicationOperator_ae
      (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ
        (liftPeriodicContinuous f hf hsm.continuous)) b,
    ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) AddCircle.haarAddCircle
      (liftPeriodicContinuous f hf hsm.continuous)] with x hxa hxb hxf
  rw [hxa, hxb, hxf]
  induction x using QuotientAddGroup.induction_on with
  | H u =>
    simp only [liftPeriodicContinuous_coe, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring

private lemma re_fourierPairing_smoothMulOp_bounds {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f)
    {m M : ℝ} (hm : ∀ u, m ≤ f u) (hM : ∀ u, f u ≤ M) (w : CircleSobolev 0 ℂ) :
    (2 * Real.pi) * m * ‖w‖ ^ 2 ≤
      (fourierPairing (smoothMulOp f hf hsm.continuous w)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) w)).re ∧
    (fourierPairing (smoothMulOp f hf hsm.continuous w)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) w)).re ≤
      (2 * Real.pi) * M * ‖w‖ ^ 2 := by
  have hsm_lift : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦
      liftPeriodicContinuous f hf hsm.continuous (x : AddCircle (2 * Real.pi)) := by
    simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hsm
  have hmul_eq : (smoothMulOp f hf hsm.continuous : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ) =
      CircleSobolev.multiplicationOperator (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ
        (liftPeriodicContinuous f hf hsm.continuous)) := by
    rw [smoothMulOp_def]
    exact CircleSobolev.mulFourierSeries_fourierCoeff_eq_multiplicationOperator hsm_lift
  have hfp := fourierPairing_zero_eq_inner (smoothMulOp f hf hsm.continuous w)
    (b := CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) w)
    (b' := w) fun n ↦ by simp [CircleSobolev.coeff_inclusion]
  have hae : (fun x : AddCircle (2 * Real.pi) ↦
      inner ℂ (CircleSobolev.toLpₗᵢ (2 * Real.pi) w x)
        (CircleSobolev.toLpₗᵢ (2 * Real.pi)
          (CircleSobolev.multiplicationOperator (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ
            (liftPeriodicContinuous f hf hsm.continuous)) w) x)) =ᶠ[ae AddCircle.haarAddCircle]
      fun x ↦ liftPeriodicContinuous f hf hsm.continuous x *
        (‖CircleSobolev.toLpₗᵢ (2 * Real.pi) w x‖ ^ 2 : ℂ) := by
    filter_upwards [CircleSobolev.toLpₗᵢ_multiplicationOperator_ae
        (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ
          (liftPeriodicContinuous f hf hsm.continuous)) w,
      ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) AddCircle.haarAddCircle
        (liftPeriodicContinuous f hf hsm.continuous)] with x hxw hxf
    rw [hxw, hxf]
    induction x using QuotientAddGroup.induction_on with
    | H u =>
      rw [liftPeriodicContinuous_coe, RCLike.inner_apply, mul_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre_fp : (fourierPairing (smoothMulOp f hf hsm.continuous w)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) w)).re =
      (2 * Real.pi) * (∫ x : AddCircle (2 * Real.pi),
        liftPeriodicContinuous f hf hsm.continuous x *
          (‖CircleSobolev.toLpₗᵢ (2 * Real.pi) w x‖ ^ 2 : ℂ) ∂AddCircle.haarAddCircle).re := by
    rw [hfp, hmul_eq, L2.inner_def, integral_congr_ae hae,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  have hint_prod : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      liftPeriodicContinuous f hf hsm.continuous x *
        (‖CircleSobolev.toLpₗᵢ (2 * Real.pi) w x‖ ^ 2 : ℂ)) AddCircle.haarAddCircle :=
    (L2.integrable_inner (𝕜 := ℂ) (CircleSobolev.toLpₗᵢ (2 * Real.pi) w)
      (CircleSobolev.toLpₗᵢ (2 * Real.pi)
        (CircleSobolev.multiplicationOperator (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ
          (liftPeriodicContinuous f hf hsm.continuous)) w))).congr hae
  have hcomm : (∫ x : AddCircle (2 * Real.pi),
        liftPeriodicContinuous f hf hsm.continuous x *
          (‖CircleSobolev.toLpₗᵢ (2 * Real.pi) w x‖ ^ 2 : ℂ) ∂AddCircle.haarAddCircle).re =
      ∫ x : AddCircle (2 * Real.pi),
        (liftPeriodicContinuous f hf hsm.continuous x *
          (‖CircleSobolev.toLpₗᵢ (2 * Real.pi) w x‖ ^ 2 : ℂ)).re ∂AddCircle.haarAddCircle := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_prod]; rfl
  have hnorm_sq : ∫ x : AddCircle (2 * Real.pi),
      ‖CircleSobolev.toLpₗᵢ (2 * Real.pi) w x‖ ^ 2 ∂AddCircle.haarAddCircle = ‖w‖ ^ 2 := by
    have h1 : RCLike.re (inner ℂ (CircleSobolev.toLpₗᵢ (2 * Real.pi) w)
        (CircleSobolev.toLpₗᵢ (2 * Real.pi) w)) = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
    change (inner ℂ (CircleSobolev.toLpₗᵢ (2 * Real.pi) w)
        (CircleSobolev.toLpₗᵢ (2 * Real.pi) w)).re = ‖w‖ ^ 2 at h1
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hint1 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      ‖CircleSobolev.toLpₗᵢ (2 * Real.pi) w x‖ ^ 2) AddCircle.haarAddCircle := by
    have hre_int : Integrable (fun x ↦
        (inner ℂ (CircleSobolev.toLpₗᵢ (2 * Real.pi) w x)
          (CircleSobolev.toLpₗᵢ (2 * Real.pi) w x)).re) AddCircle.haarAddCircle :=
      (L2.integrable_inner (𝕜 := ℂ) (CircleSobolev.toLpₗᵢ (2 * Real.pi) w)
        (CircleSobolev.toLpₗᵢ (2 * Real.pi) w)).re
    exact hre_int.congr (Eventually.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re])
  have hint2 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      (liftPeriodicContinuous f hf hsm.continuous x *
        (‖CircleSobolev.toLpₗᵢ (2 * Real.pi) w x‖ ^ 2 : ℂ)).re) AddCircle.haarAddCircle :=
    hint_prod.re
  rw [hre_fp, hcomm]
  refine ⟨?_, ?_⟩
  · have hle : m * ‖w‖ ^ 2 ≤ ∫ x : AddCircle (2 * Real.pi),
        (liftPeriodicContinuous f hf hsm.continuous x *
          (‖CircleSobolev.toLpₗᵢ (2 * Real.pi) w x‖ ^ 2 : ℂ)).re ∂AddCircle.haarAddCircle := by
      rw [← hnorm_sq, ← MeasureTheory.integral_const_mul]
      refine integral_mono (hint1.const_mul m) hint2 fun x ↦ ?_
      induction x using QuotientAddGroup.induction_on with
      | H u =>
        simp only [liftPeriodicContinuous_coe]
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_right (hm u) (sq_nonneg _)
    nlinarith [Real.two_pi_pos]
  · have hge : ∫ x : AddCircle (2 * Real.pi),
        (liftPeriodicContinuous f hf hsm.continuous x *
          (‖CircleSobolev.toLpₗᵢ (2 * Real.pi) w x‖ ^ 2 : ℂ)).re ∂AddCircle.haarAddCircle ≤
        M * ‖w‖ ^ 2 := by
      rw [← hnorm_sq, ← MeasureTheory.integral_const_mul]
      refine integral_mono hint2 (hint1.const_mul M) fun x ↦ ?_
      induction x using QuotientAddGroup.induction_on with
      | H u =>
        simp only [liftPeriodicContinuous_coe]
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_right (hM u) (sq_nonneg _)
    nlinarith [Real.two_pi_pos]

/-- Coercivity shift $\mu > 0$ ensuring $q(u) + \mu \ge p_{\min} > 0$ on $\mathbb{T}$. -/
@[expose] noncomputable def slShiftMu {c : ℝ} (hc : c ∈ Ioo 1 cStar) : ℝ :=
  1 + (smoothWave_sl_coeff_props hc).2.2.2.2.2.2.2.2.2.2.2.choose +
    (smoothWave_sl_coeff_props hc).2.2.2.2.2.2.1.choose

theorem slShiftMu_pos {c : ℝ} (hc : c ∈ Ioo 1 cStar) : 0 < slShiftMu hc := by
  have hp := (smoothWave_sl_coeff_props hc).2.2.2.2.2.2.1.choose_spec.1
  have hq := (smoothWave_sl_coeff_props hc).2.2.2.2.2.2.2.2.2.2.2.choose_spec.1
  dsimp [slShiftMu]; linarith

/-- Sobolev realization $\mathcal{L}_{\mathrm{sob}} : H^2_{\mathrm{per}}(\mathbb{T}) \to
L^2(\mathbb{T})$ of the linearized operator $\mathcal{L} v = -\partial_u((c^2 - 2\eta)\partial_u v)
+ (2\eta'' - 1) v$ (`lin-operator`, eq. 637). -/
@[expose] noncomputable def slSobolevOp {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  let hprops := smoothWave_sl_coeff_props hc
  let d1 : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 1 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
  let d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  let mp : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ :=
    smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
  let mq : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
  ((-d0).comp (mp.comp d1)) + mq.comp (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2))

/-- Definitional unfolding of `slSobolevOp`. -/
theorem slSobolevOp_def {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u : CircleSobolev 2 ℂ) :
    let hprops := smoothWave_sl_coeff_props hc
    slSobolevOp hc u =
      -(CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
        (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
          (CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num) u))) +
        smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
          hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) := rfl

/-- Shifted coercive Sturm–Liouville operator
$\mathcal{L}_\mu = \mathcal{L}_{\mathrm{sob}} + \mu I :
H^2_{\mathrm{per}}(\mathbb{T}) \to L^2(\mathbb{T})$. -/
@[expose] noncomputable def shiftedSlSobolevOp {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  slSobolevOp hc + slShiftMu hc • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)

/-- Definitional unfolding of `shiftedSlSobolevOp`. -/
theorem shiftedSlSobolevOp_def {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u : CircleSobolev 2 ℂ) :
    shiftedSlSobolevOp hc u =
      slSobolevOp hc u +
        slShiftMu hc • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u := rfl

/-- `slSobolevOp` preserves `IsRealValued`. -/
theorem isRealValued_slSobolevOp {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u : CircleSobolev 2 ℂ} (hu : IsRealValued u) :
    IsRealValued (slSobolevOp hc u) := by
  have hprops := smoothWave_sl_coeff_props hc
  rw [slSobolevOp_def]
  exact isRealValued_add
    (isRealValued_neg (isRealValued_derivative (by norm_num : (0 : ℝ) + 1 ≤ 1)
      (isRealValued_smoothMulOp hprops.2.2.2.1 hprops.2.2.2.2.2.1
        (isRealValued_derivative (by norm_num : (1 : ℝ) + 1 ≤ 2) hu))))
    (isRealValued_smoothMulOp hprops.2.2.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.2.2.2.1
      (isRealValued_inclusion (by norm_num : (0 : ℝ) ≤ 2) hu))

/-- `shiftedSlSobolevOp` preserves `IsRealValued`. -/
theorem isRealValued_shiftedSlSobolevOp {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u : CircleSobolev 2 ℂ} (hu : IsRealValued u) :
    IsRealValued (shiftedSlSobolevOp hc u) := by
  rw [shiftedSlSobolevOp_def]
  exact isRealValued_add (isRealValued_slSobolevOp hc hu)
    (isRealValued_real_smul _ (isRealValued_inclusion (by norm_num : (0 : ℝ) ≤ 2) hu))

/-- Sesquilinear energy pairing $\mathcal{B}_\mu(u, v) = \mathrm{Re}\big(\langle M_p \partial_u u,
\partial_u v\rangle_{L^2} + \langle M_{q + \mu} u, v\rangle_{L^2}\big)$ on
$H^1_{\mathrm{per}}(\mathbb{T})$. -/
@[expose] noncomputable def slEnergyPairing {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u v : CircleSobolev 1 ℂ) : ℝ :=
  let hprops := smoothWave_sl_coeff_props hc
  let d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  let mp : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
  let mq : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
  let inc : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
  let inc0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-0) ℂ :=
    CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
  (fourierPairing (mp (d0 u)) (inc0 (d0 v)) +
    fourierPairing (mq (inc u) + slShiftMu hc • inc u) (inc0 (inc v))).re

/-- Definitional unfolding of `slEnergyPairing`. -/
theorem slEnergyPairing_def {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u v : CircleSobolev 1 ℂ) :
    let hprops := smoothWave_sl_coeff_props hc
    let d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
      CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
    let inc : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
    let inc0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-0) ℂ :=
      CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
    slEnergyPairing hc u v =
      (fourierPairing (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
        hprops.2.2.2.2.2.1.continuous (d0 u)) (inc0 (d0 v)) +
        fourierPairing (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
          hprops.2.2.2.2.2.2.2.2.2.2.1.continuous (inc u) + slShiftMu hc • inc u)
          (inc0 (inc v))).re := rfl

/-- Green's integration-by-parts identity $\mathcal{B}_\mu(\iota u, v) =
\mathrm{Re}\,\langle \mathcal{L}_\mu u, v \rangle_{L^2(\mathbb{T})}$ for
$u \in H^2_{\mathrm{per}}(\mathbb{T})$ and $v \in H^1_{\mathrm{per}}(\mathbb{T})$. -/
theorem slEnergyPairing_inclusion {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u : CircleSobolev 2 ℂ) (v : CircleSobolev 1 ℂ) :
    slEnergyPairing hc (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u) v =
      (fourierPairing (shiftedSlSobolevOp hc u)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v)).re := by
  have hprops := smoothWave_sl_coeff_props hc
  set d1 : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 1 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
  set d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  set w : CircleSobolev 1 ℂ :=
    smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous (d1 u)
  have hinc_w : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w =
      smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
        (d0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)) := by
    dsimp [w, d1, d0]
    have hp_sm : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦
        liftPeriodicContinuous (slCoeffP c (smoothWave c)) hprops.2.2.2.1
          hprops.2.2.2.2.2.1.continuous (x : AddCircle (2 * Real.pi)) := by
      simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hprops.2.2.2.2.2.1
    rw [smoothMulOp_def, smoothMulOp_def, CircleSobolev.inclusion_mulFourierSeries
      (by norm_num : (0 : ℝ) ≤ 1)
      (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hp_sm |1|)
      (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hp_sm |0|),
      CircleSobolev.inclusion_derivative, CircleSobolev.derivative_inclusion]
  have hibp_deriv : fourierPairing (-d0 w)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v) =
      fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (d0 v)) := by
    simp only [d0, fourierPairing_def, CircleSobolev.coeff_neg, Pi.neg_apply,
      CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion, smul_eq_mul]
    congr 1; refine tsum_congr fun n ↦ ?_
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hfac : 2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (n : ℂ) := by push_cast; field_simp [hpi]
    rw [hfac, map_mul, map_mul, Complex.conj_I, map_intCast]; ring
  have hop_eq : shiftedSlSobolevOp hc u =
      (-d0 w) +
        (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
            hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)) +
          slShiftMu hc • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)) := by
    simp only [shiftedSlSobolevOp_def, slSobolevOp_def, CircleSobolev.inclusion_inclusion,
      w, d1, d0]
    abel
  have hrhs_inc : fourierPairing
      (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
          hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)) +
        slShiftMu hc • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v) =
      fourierPairing
        (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
            hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)) +
          slShiftMu hc • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v)) := by
    simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
  rw [hop_eq]
  conv_lhs => rw [slEnergyPairing_def, Complex.add_re]
  conv_rhs => rw [fourierPairing_add_left, Complex.add_re, hibp_deriv, hinc_w, hrhs_inc]

/-- Gårding norm equivalence for `slEnergyPairing`: there exist explicit constants $0 < c_1 \le c_2$
such that $c_1 \|u\|_{H^1}^2 \le \mathcal{B}_\mu(u, u) \le c_2 \|u\|_{H^1}^2$ for all
$u \in H^1_{\mathrm{per}}(\mathbb{T})$. -/
theorem slEnergyPairing_bounds {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ u : CircleSobolev 1 ℂ,
      c₁ * ‖u‖ ^ 2 ≤ slEnergyPairing hc u u ∧ slEnergyPairing hc u u ≤ c₂ * ‖u‖ ^ 2 := by
  have hprops := smoothWave_sl_coeff_props hc
  set p_min := hprops.2.2.2.2.2.2.1.choose
  have hp_min_pos : 0 < p_min := hprops.2.2.2.2.2.2.1.choose_spec.1
  have hp_low : ∀ x, p_min ≤ slCoeffP c (smoothWave c) x :=
    hprops.2.2.2.2.2.2.1.choose_spec.2
  obtain ⟨p_max, hp_max_pos, hp_high⟩ := hprops.2.2.2.2.2.2.2.1
  set q_max := hprops.2.2.2.2.2.2.2.2.2.2.2.choose
  have hq_bound : ∀ x, |slCoeffQ (smoothWave c) x| ≤ q_max :=
    hprops.2.2.2.2.2.2.2.2.2.2.2.choose_spec.2
  have hmu_pos := slShiftMu_pos hc
  have hmu_def : slShiftMu hc = 1 + q_max + p_min := rfl
  have hq_min_le : p_min ≤ -q_max + slShiftMu hc := by rw [hmu_def]; linarith
  set c₁ := Real.pi * p_min
  set c₂ := 2 * Real.pi * max p_max (q_max + slShiftMu hc)
  refine ⟨c₁, c₂, mul_pos Real.pi_pos hp_min_pos,
    mul_pos Real.two_pi_pos (lt_max_of_lt_left hp_max_pos), fun u ↦ ?_⟩
  set d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  set inc : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
  set inc0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-0) ℂ :=
    CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
  have hb1 := re_fourierPairing_smoothMulOp_bounds hprops.2.2.2.1
    hprops.2.2.2.2.2.1 hp_low hp_high (d0 u)
  have hb2 := re_fourierPairing_smoothMulOp_bounds hprops.2.2.2.2.2.2.2.2.1
    hprops.2.2.2.2.2.2.2.2.2.2.1
    (fun x ↦ neg_le_of_abs_le (hq_bound x)) (fun x ↦ le_of_abs_le (hq_bound x)) (inc u)
  have hinc_re : (fourierPairing (slShiftMu hc • inc u) (inc0 (inc u))).re =
      (2 * Real.pi) * slShiftMu hc * ‖inc u‖ ^ 2 := by
    rw [fourierPairing_smul_left, Complex.re_ofReal_mul, fourierPairing_def,
      CircleSobolev.norm_sq_eq_tsum]
    have hpi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    have hsum_inc : Summable fun n : ℤ ↦
        (inc u).coeff n * starRingEnd ℂ ((inc0 (inc u)).coeff n) := by
      refine Summable.of_norm_bounded (CircleSobolev.hasSum_norm_sq (inc u)).summable fun n ↦ ?_
      simp only [inc0, CircleSobolev.coeff_inclusion, norm_mul, starRingEnd_apply, norm_star,
        ← sq, CircleSobolev.weight_def, mul_zero, Real.rpow_zero, one_mul, le_rfl]
    rw [hpi, Complex.re_ofReal_mul, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_inc]
    have htsum : (∑' n : ℤ, Complex.reCLM
        ((inc u).coeff n * starRingEnd ℂ ((inc0 (inc u)).coeff n))) =
        ∑' n : ℤ, CircleSobolev.weight (2 * 0) n * ‖(inc u).coeff n‖ ^ 2 := by
      refine tsum_congr fun n ↦ ?_
      simp only [inc0, CircleSobolev.coeff_inclusion, Complex.reCLM_apply, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [CircleSobolev.weight_def, mul_zero, Real.rpow_zero, one_mul]
    rw [htsum]; ring
  have hq_shift_re : (fourierPairing
      (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
        hprops.2.2.2.2.2.2.2.2.2.2.1.continuous (inc u) + slShiftMu hc • inc u)
      (inc0 (inc u))).re =
      (fourierPairing (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
        hprops.2.2.2.2.2.2.2.2.2.2.1.continuous (inc u)) (inc0 (inc u))).re +
      (fourierPairing (slShiftMu hc • inc u) (inc0 (inc u))).re := by
    rw [fourierPairing_add_left, Complex.add_re]
  have hsum_norms : ‖u‖ ^ 2 ≤ 2 * (‖inc u‖ ^ 2 + ‖d0 u‖ ^ 2) ∧
      ‖inc u‖ ^ 2 + ‖d0 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 := CircleSobolev.norm_sq_le_of_derivative (T := 2 * Real.pi)
      (show (0 : ℝ) + 1 = 1 by norm_num) u
    have h2 : ‖d0 u‖ ≤ ‖u‖ := by
      calc ‖d0 u‖ ≤ 2 * Real.pi / (2 * Real.pi) * ‖u‖ :=
            CircleSobolev.norm_derivative_le (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u
        _ = ‖u‖ := by rw [div_self Real.two_pi_pos.ne', one_mul]
    have h3 : ‖inc u‖ ≤ ‖u‖ := CircleSobolev.norm_inclusion_le _ u
    have h2sq : ‖d0 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg (d0 u), norm_nonneg u]
    have h3sq : ‖inc u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg (inc u), norm_nonneg u]
    rw [div_self Real.two_pi_pos.ne', one_pow, mul_one] at h1
    refine ⟨by linarith, ?_⟩
    rw [CircleSobolev.norm_sq_eq_tsum u, CircleSobolev.norm_sq_eq_tsum (inc u),
      CircleSobolev.norm_sq_eq_tsum (d0 u), ← Summable.tsum_add
        (CircleSobolev.hasSum_norm_sq (inc u)).summable
        (CircleSobolev.hasSum_norm_sq (d0 u)).summable]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      ((CircleSobolev.hasSum_norm_sq (inc u)).summable.add
        (CircleSobolev.hasSum_norm_sq (d0 u)).summable)
      (CircleSobolev.hasSum_norm_sq u).summable
    simp only [inc, d0, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative,
      smul_eq_mul, norm_mul]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hfac : ‖2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ)‖ = |(n : ℝ)| := by
      rw [show 2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (n : ℂ) by push_cast; field_simp [hpi], norm_mul, Complex.norm_I, one_mul,
        Complex.norm_intCast]
    simp only [hfac, CircleSobolev.weight_def, mul_zero, Real.rpow_zero, one_mul]
    rw [show (2 : ℝ) * 1 = 2 by norm_num, Real.rpow_two]
    nlinarith [abs_nonneg (n : ℝ), sq_nonneg ‖u.coeff n‖]
  have hep : slEnergyPairing hc u u =
      (fourierPairing (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
        hprops.2.2.2.2.2.1.continuous (d0 u)) (inc0 (d0 u))).re +
      (fourierPairing (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
        hprops.2.2.2.2.2.2.2.2.2.2.1.continuous (inc u) + slShiftMu hc • inc u)
        (inc0 (inc u))).re := slEnergyPairing_def hc u u ▸ Complex.add_re _ _
  rw [hep, hq_shift_re, hinc_re]
  have hmax_le1 : p_max ≤ max p_max (q_max + slShiftMu hc) := le_max_left _ _
  have hmax_le2 : q_max + slShiftMu hc ≤ max p_max (q_max + slShiftMu hc) := le_max_right _ _
  refine ⟨?_, ?_⟩
  · have hlow1 : 2 * Real.pi * p_min * (‖inc u‖ ^ 2 + ‖d0 u‖ ^ 2) ≤
        (fourierPairing (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
          hprops.2.2.2.2.2.1.continuous (d0 u)) (inc0 (d0 u))).re +
        ((fourierPairing (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
          hprops.2.2.2.2.2.2.2.2.2.2.1.continuous (inc u)) (inc0 (inc u))).re +
          2 * Real.pi * slShiftMu hc * ‖inc u‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right hq_min_le
        (mul_nonneg Real.two_pi_pos.le (sq_nonneg ‖inc u‖))
      linarith [hb1.1, hb2.1]
    have := mul_le_mul_of_nonneg_left hsum_norms.1
      (mul_nonneg Real.pi_pos.le hp_min_pos.le)
    dsimp [c₁]; linarith
  · have hhi1 : (fourierPairing (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
          hprops.2.2.2.2.2.1.continuous (d0 u)) (inc0 (d0 u))).re +
        ((fourierPairing (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
          hprops.2.2.2.2.2.2.2.2.2.2.1.continuous (inc u)) (inc0 (inc u))).re +
          2 * Real.pi * slShiftMu hc * ‖inc u‖ ^ 2) ≤
        2 * Real.pi * max p_max (q_max + slShiftMu hc) * (‖inc u‖ ^ 2 + ‖d0 u‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right hmax_le1
        (mul_nonneg Real.two_pi_pos.le (sq_nonneg ‖d0 u‖))
      have := mul_le_mul_of_nonneg_right hmax_le2
        (mul_nonneg Real.two_pi_pos.le (sq_nonneg ‖inc u‖))
      linarith [hb1.2, hb2.2]
    have hle_max : 0 ≤ max p_max (q_max + slShiftMu hc) :=
      le_trans hp_max_pos.le (le_max_left p_max (q_max + slShiftMu hc))
    have := mul_le_mul_of_nonneg_left hsum_norms.2 (mul_nonneg Real.two_pi_pos.le hle_max)
    dsimp [c₂]; linarith

end Papers.arxiv_2406_06722
