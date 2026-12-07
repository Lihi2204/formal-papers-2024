module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Seyyed Shaho Alaviani,
   Olugbenga Moses Anubi, "Distributed Model-Predictive Energy Management Strategy for Shipboard
   Power Systems Considering Battery Degradation", arXiv:2407.14917,
   https://arxiv.org/abs/2407.14917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.OutputGain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shipboard Power System Component Physics, Signal Spaces, and Battery Degradation

Physics-based continuous-time and discrete-time mathematical foundations for shipboard DC
microgrids under standard Lean axioms: horizon vector norms and polyhedral constraint sets,
bounded and square-integrable continuous-time signals, power generation module (PGM) RL dynamics
and closed-loop proportional-feedforward tracking control, battery energy storage / power
conversion module (PCM) circuit algebra and state-of-charge (SoC) evolution, Arrhenius
ampere-hour capacity-loss degradation and its Cauchy–Schwarz upper bound against truncated
$\mathcal{L}_2$ current energy, static resistive loads, and unified DC-bus power-flow balance.

## Main declarations

- **Horizon vectors, norms, polyhedra, and signals**: `oneVec`, `VecLe`, `vecL1Norm`,
  `norm_le_vecL1Norm`, `vecL1Norm_le_sqrt_mul_norm`, `polyhedronSet`,
  `isConvexPolyhedron_polyhedronSet`, `IsBoundedOnIci`, `signalEnergyReal`,
  `ofReal_signalEnergyReal_eq_l2EnergySq`.
- **PGM dynamics and closed-loop DLC**: `pgmVoltageDiff`, `IsPGMTrajectory`, `pgmRefCurrent`,
  `pgmTrackingError`, `HasFiniteDLCTrackingEnergy`, `pgmDLCVoltage`, `pgmClosedLoopCurrent`,
  `isPGMTrajectory_pgmClosedLoopCurrent`, `tendsto_pgmTrackingError_pgmClosedLoopCurrent`,
  `hasFiniteDLCTrackingEnergy_pgmClosedLoopCurrent`,
  `signalEnergyReal_pgmTrackingError_pgmClosedLoopCurrent`.
- **BESS / PCM circuit and SoC**: `pcmVoltageSource`, `pcmCurrent`, `pcmCurrent_pcmVoltageSource`,
  `pcm_kirchhoff_power_balance`, `IsSoCTrajectory`, `soc_eq_sub_div_integral_of_isSoCTrajectory`,
  `socDiscreteStep`, `socPowerStep`, `soc_add_eq_socDiscreteStep_of_isSoCTrajectory`,
  `socDiscreteStep_pcmCurrent_pcmVoltageSource`.
- **Arrhenius capacity loss and $\mathcal{L}_2$ bound**: `ahThroughput`,
  `ahThroughput_sq_le_mul_truncatedL2EnergySq`, `arrheniusPrefactor`, `arrheniusCapacityLoss`,
  `arrheniusCapacityLoss_le_mul_sqrt_truncatedL2EnergySq`, `remainingCapacityPct`,
  `capacityLossPct`, `remainingCapacityPct_add_capacityLossPct`.
- **Load circuit and DC-bus power flow**: `loadVoltage`, `loadCurrent`, `loadCurrent_loadVoltage`,
  `load_kirchhoff_power_balance`, `IsSPSPowerBalanced`,
  `isSPSPowerBalanced_iff_bus_current_balance`,
  `bus_kirchhoff_current_balance_of_isSPSPowerBalanced`.

## Source correspondence

In `main.tex` (`arXiv:2407.14917v2`):
- Section 2 (`\label{sec:notations}`, lines 77–79): `oneVec`, `norm_oneVec_sq`, `norm_oneVec`,
  `inner_oneVec_right`, `inner_oneVec_left`, `inner_smul_oneVec_right`, `inner_smul_oneVec_left`,
  `VecLe`, `vecLe_refl`, `vecLe_trans`, `vecLe_antisymm`, `vecLe_add`, `vecLe_smul_of_nonneg`,
  `vecL1Norm`, `vecL1Norm_nonneg`, `vecL1Norm_eq_zero_iff`, `vecL1Norm_smul`, `vecL1Norm_add_le`,
  `vecL1Norm_oneVec`, `norm_le_vecL1Norm`, `vecL1Norm_le_sqrt_mul_norm`, `polyhedronSet`,
  `isConvexPolyhedron_polyhedronSet`, `convex_polyhedronSet`, `isClosed_polyhedronSet`,
  `IsBoundedOnIci`, `isBoundedOnIci_zero`, `isBoundedOnIci_const`, `IsBoundedOnIci.neg`,
  `IsBoundedOnIci.add`, `IsBoundedOnIci.sub`, `IsBoundedOnIci.const_mul`, `IsBoundedOnIci.smul`,
  `IsBoundedOnIci.div_const`, `signalEnergyReal`, `signalEnergyReal_eq_integral_sq`,
  `signalEnergyReal_nonneg`, `signalEnergyReal_const_mul`, `signalEnergyReal_smul`,
  `ofReal_signalEnergyReal_eq_l2EnergySq`, `integrableOn_sq_iff_isL2Signal`,
  `ofReal_signalEnergyReal_eq_l2EnergySq_of_isL2Signal`.
- Section 3 (`\label{Sec: Model}`, lines 80–130):
  - Eq. (1) (`\label{gen_dynamics}`, lines 83–89): `pgmVoltageDiff`, `IsPGMTrajectory`,
    `mul_deriv_eq_of_isPGMTrajectory`, `pgmRefCurrent`, `vBus_mul_pgmRefCurrent`,
    `isBoundedOnIci_pgmRefCurrent`, `isBoundedOnIci_pgmRefCurrent_iff`, `pgmTrackingError`,
    `HasFiniteDLCTrackingEnergy`, `hasFiniteDLCTrackingEnergy_self`, `pgmDLCVoltage`,
    `pgmClosedLoopCurrent`, `pgmTrackingError_pgmClosedLoopCurrent`,
    `isPGMTrajectory_pgmClosedLoopCurrent`, `tendsto_pgmTrackingError_pgmClosedLoopCurrent`,
    `hasFiniteDLCTrackingEnergy_pgmClosedLoopCurrent`,
    `signalEnergyReal_pgmTrackingError_pgmClosedLoopCurrent`.
  - PCM circuit & Eqs. (2)–(3) (`\label{SoC}`, `\label{SoC_Power_Discrete}`, lines 93–102):
    `pcmVoltageSource`, `pcmCurrent`, `pcmCurrent_pcmVoltageSource`,
    `vBus_mul_pcmCurrent_pcmVoltageSource`, `pcm_kirchhoff_power_balance`, `IsSoCTrajectory`,
    `mul_deriv_eq_neg_of_isSoCTrajectory`, `mul_sub_soc_eq_neg_integral_of_isSoCTrajectory`,
    `soc_eq_sub_div_integral_of_isSoCTrajectory`, `socDiscreteStep`, `socPowerStep`,
    `soc_add_eq_socDiscreteStep_of_isSoCTrajectory`, `socDiscreteStep_pcmCurrent_pcmVoltageSource`.
  - Eq. (4) & line 115 (Arrhenius capacity loss): `ahThroughput`, `ahThroughput_const_mul`,
    `ahThroughput_nonneg`, `ahThroughput_mono`, `ahThroughput_sq_le_mul_truncatedL2EnergySq`,
    `ahThroughput_le_sqrt_mul_sqrt_truncatedL2EnergySq`, `arrheniusPrefactor`,
    `arrheniusPrefactor_pos`, `arrheniusPrefactor_nonneg`, `arrheniusPrefactor_strictMono_cRate`,
    `arrheniusCapacityLoss`, `arrheniusCapacityLoss_nonneg`,
    `arrheniusCapacityLoss_le_of_ahThroughput_le`, `arrheniusCapacityLoss_mono_time`,
    `arrheniusCapacityLoss_sq_le_mul_truncatedL2EnergySq`,
    `arrheniusCapacityLoss_le_mul_sqrt_truncatedL2EnergySq`, `remainingCapacityPct`
    (remaining capacity percentage $\frac{Q - Q_L(t)}{Q} \times 100$), `capacityLossPct`
    (complementary relative capacity loss percentage $\frac{Q_L(t)}{Q} \times 100$),
    `remainingCapacityPct_add_capacityLossPct`, `capacityLossPct_strictMono`,
    `remainingCapacityPct_strictAnti`.
  - Eqs. (5)–(6) (`\label{power_load}`, `\label{PowerFlow}`, lines 118–129): `loadVoltage`,
    `loadVoltage_eq_pcmVoltageSource_zero`, `loadCurrent`, `loadCurrent_eq_pcmCurrent_zero`,
    `loadCurrent_loadVoltage`, `vBus_mul_loadCurrent_loadVoltage`, `load_kirchhoff_power_balance`,
    `IsSPSPowerBalanced`, `isSPSPowerBalanced_iff_sum_eq`, `isSPSPowerBalanced_iff_forall_step`,
    `isSPSPowerBalanced_iff_bus_current_balance`,
    `bus_kirchhoff_current_balance_of_isSPSPowerBalanced`.
-/

@[expose] public section

open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2407_14917

/-! ### Horizon vectors, componentwise order, norms, polyhedra, and signal spaces -/

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^h$ in Euclidean horizon space. -/
noncomputable def oneVec (h : ℕ) : EuclideanSpace ℝ (Fin h) := WithLp.toLp 2 (fun _ ↦ 1)
theorem oneVec_def (h : ℕ) : oneVec h = WithLp.toLp 2 (fun _ ↦ 1) := rfl
@[simp, grind =] theorem oneVec_ofLp (h : ℕ) (k : Fin h) : (oneVec h).ofLp k = 1 := rfl
/-- Squared Euclidean norm of `oneVec h`: $\|\mathbf{1}\|_2^2 = h$. -/
theorem norm_oneVec_sq (h : ℕ) : ‖oneVec h‖ ^ 2 = (h : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; simp
/-- Euclidean norm of `oneVec h`: $\|\mathbf{1}\|_2 = \sqrt{h}$. -/
theorem norm_oneVec (h : ℕ) : ‖oneVec h‖ = Real.sqrt (h : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (oneVec h)), norm_oneVec_sq]
/-- Inner product with `oneVec h` on the right sums the coordinates of `x`. -/
theorem inner_oneVec_right {h : ℕ} (x : EuclideanSpace ℝ (Fin h)) :
    inner ℝ x (oneVec h) = ∑ k : Fin h, x.ofLp k := by rw [PiLp.inner_apply]; simp
/-- Inner product with `oneVec h` on the left sums the coordinates of `x`. -/
theorem inner_oneVec_left {h : ℕ} (x : EuclideanSpace ℝ (Fin h)) :
    inner ℝ (oneVec h) x = ∑ k : Fin h, x.ofLp k := by rw [real_inner_comm, inner_oneVec_right]
/-- Inner product with `c • oneVec h` on the right scales the coordinate sum. -/
theorem inner_smul_oneVec_right {h : ℕ} (x : EuclideanSpace ℝ (Fin h)) (c : ℝ) :
    inner ℝ x (c • oneVec h) = c * ∑ k : Fin h, x.ofLp k := by
  rw [inner_smul_right, inner_oneVec_right]
/-- Inner product with `c • oneVec h` on the left scales the coordinate sum. -/
theorem inner_smul_oneVec_left {h : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin h)) :
    inner ℝ (c • oneVec h) x = c * ∑ k : Fin h, x.ofLp k := by
  rw [real_inner_smul_left, inner_oneVec_left]

/-- Componentwise inequality $\mathbf{x} \preceq \mathbf{y}$ on Euclidean horizon vectors. -/
def VecLe {h : ℕ} (x y : EuclideanSpace ℝ (Fin h)) : Prop := ∀ k : Fin h, x.ofLp k ≤ y.ofLp k
theorem vecLe_def {h : ℕ} (x y : EuclideanSpace ℝ (Fin h)) :
    VecLe x y = ∀ k : Fin h, x.ofLp k ≤ y.ofLp k := rfl
@[simp, grind =] theorem vecLe_iff {h : ℕ} {x y : EuclideanSpace ℝ (Fin h)} :
    VecLe x y ↔ ∀ k : Fin h, x.ofLp k ≤ y.ofLp k := Iff.rfl
/-- Reflexivity of componentwise inequality `VecLe`. -/
theorem vecLe_refl {h : ℕ} (x : EuclideanSpace ℝ (Fin h)) : VecLe x x := fun _ ↦ le_rfl
/-- Transitivity of componentwise inequality `VecLe`. -/
theorem vecLe_trans {h : ℕ} {x y z : EuclideanSpace ℝ (Fin h)}
    (hxy : VecLe x y) (hyz : VecLe y z) : VecLe x z := fun k ↦ (hxy k).trans (hyz k)
/-- Antisymmetry of componentwise inequality `VecLe`. -/
theorem vecLe_antisymm {h : ℕ} {x y : EuclideanSpace ℝ (Fin h)}
    (hxy : VecLe x y) (hyx : VecLe y x) : x = y := by ext k; exact le_antisymm (hxy k) (hyx k)
/-- Componentwise inequality `VecLe` is preserved under vector addition. -/
theorem vecLe_add {h : ℕ} {x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin h)}
    (hx : VecLe x₁ y₁) (hy : VecLe x₂ y₂) : VecLe (x₁ + x₂) (y₁ + y₂) :=
  fun k ↦ add_le_add (hx k) (hy k)
/-- Componentwise inequality `VecLe` is preserved under nonnegative scalar multiplication. -/
theorem vecLe_smul_of_nonneg {h : ℕ} {c : ℝ} (hc : 0 ≤ c) {x y : EuclideanSpace ℝ (Fin h)}
    (hxy : VecLe x y) : VecLe (c • x) (c • y) := fun k ↦ mul_le_mul_of_nonneg_left (hxy k) hc

/-- Vector $1$-norm $\|\mathbf{x}\|_1 = \sum_{k=1}^h |x_k|$ on `EuclideanSpace ℝ (Fin h)`. -/
def vecL1Norm {h : ℕ} (x : EuclideanSpace ℝ (Fin h)) : ℝ := ∑ k : Fin h, |x.ofLp k|
theorem vecL1Norm_def {h : ℕ} (x : EuclideanSpace ℝ (Fin h)) :
    vecL1Norm x = ∑ k : Fin h, |x.ofLp k| := rfl
@[simp, grind =] theorem vecL1Norm_zero {h : ℕ} :
    vecL1Norm (0 : EuclideanSpace ℝ (Fin h)) = 0 := by simp [vecL1Norm]
@[simp, grind =] theorem vecL1Norm_neg {h : ℕ} (x : EuclideanSpace ℝ (Fin h)) :
    vecL1Norm (-x) = vecL1Norm x := by simp [vecL1Norm]
/-- Nonnegativity of `vecL1Norm`. -/
theorem vecL1Norm_nonneg {h : ℕ} (x : EuclideanSpace ℝ (Fin h)) : 0 ≤ vecL1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Definite vanishing of `vecL1Norm`: $\|\mathbf{x}\|_1 = 0$ if and only if $\mathbf{x} = 0$. -/
theorem vecL1Norm_eq_zero_iff {h : ℕ} {x : EuclideanSpace ℝ (Fin h)} : vecL1Norm x = 0 ↔ x = 0 := by
  rw [vecL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine ⟨fun hx ↦ ?_, fun hx k _ ↦ by simp [hx]⟩
  ext k; exact abs_eq_zero.mp (hx k (Finset.mem_univ k))
/-- Absolute homogeneity of `vecL1Norm` under scalar multiplication. -/
theorem vecL1Norm_smul {h : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin h)) :
    vecL1Norm (c • x) = |c| * vecL1Norm x := by
  simp only [vecL1Norm_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
/-- Triangle inequality for `vecL1Norm`. -/
theorem vecL1Norm_add_le {h : ℕ} (x y : EuclideanSpace ℝ (Fin h)) :
    vecL1Norm (x + y) ≤ vecL1Norm x + vecL1Norm y := by
  rw [vecL1Norm_def, vecL1Norm_def, vecL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ abs_add_le (x.ofLp k) (y.ofLp k)
/-- The $1$-norm of `oneVec h` equals `h`. -/
theorem vecL1Norm_oneVec (h : ℕ) : vecL1Norm (oneVec h) = (h : ℝ) := by simp [vecL1Norm]

private theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, (f i) ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [ih hs0, mul_nonneg ha0 (Finset.sum_nonneg hs0)]

/-- Euclidean $2$-norm is bounded above by the $1$-norm: $\|\mathbf{x}\|_2 \le \|\mathbf{x}\|_1$. -/
theorem norm_le_vecL1Norm {h : ℕ} (x : EuclideanSpace ℝ (Fin h)) : ‖x‖ ≤ vecL1Norm x := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨vecL1Norm_nonneg x, ?_⟩
  have hterm : (∑ k : Fin h, ‖x.ofLp k‖ ^ 2) = ∑ k : Fin h, |x.ofLp k| ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs]
  rw [hterm, vecL1Norm_def]
  exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ abs_nonneg _

/-- **Cauchy–Schwarz $1$-norm vs $2$-norm bound**:
$\|\mathbf{x}\|_1 \le \sqrt{h}\,\|\mathbf{x}\|_2$ for every $\mathbf{x} \in \mathbb{R}^h$. -/
theorem vecL1Norm_le_sqrt_mul_norm {h : ℕ} (x : EuclideanSpace ℝ (Fin h)) :
    vecL1Norm x ≤ Real.sqrt (h : ℝ) * ‖x‖ := by
  let y : EuclideanSpace ℝ (Fin h) := WithLp.toLp 2 (fun k ↦ |x.ofLp k|)
  have hy_norm : ‖y‖ = ‖x‖ := by simp only [y, EuclideanSpace.norm_eq, Real.norm_eq_abs, abs_abs]
  calc vecL1Norm x = inner ℝ (oneVec h) y := by rw [inner_oneVec_left]; rfl
    _ ≤ ‖oneVec h‖ * ‖y‖ := real_inner_le_norm (oneVec h) y
    _ = Real.sqrt (h : ℝ) * ‖x‖ := by rw [norm_oneVec, hy_norm]

/-- Polyhedral inclusion constraint set $\{\mathbf{x} \in \mathbb{R}^n \mid
A_i \mathbf{x} \preceq \mathbf{b}_i,\, A_e \mathbf{x} = \mathbf{b}_e\}$. -/
def polyhedronSet {n : ℕ} {mi me : Type*}
    (aIneq : Matrix mi (Fin n) ℝ) (bIneq : mi → ℝ)
    (aEq : Matrix me (Fin n) ℝ) (bEq : me → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ r, (aIneq *ᵥ x.ofLp) r ≤ bIneq r) ∧ aEq *ᵥ x.ofLp = bEq}
theorem polyhedronSet_def {n : ℕ} {mi me : Type*}
    (aIneq : Matrix mi (Fin n) ℝ) (bIneq : mi → ℝ)
    (aEq : Matrix me (Fin n) ℝ) (bEq : me → ℝ) :
    polyhedronSet aIneq bIneq aEq bEq =
      {x | (∀ r, (aIneq *ᵥ x.ofLp) r ≤ bIneq r) ∧ aEq *ᵥ x.ofLp = bEq} := rfl
@[simp, grind =] theorem mem_polyhedronSet_iff {n : ℕ} {mi me : Type*}
    {aIneq : Matrix mi (Fin n) ℝ} {bIneq : mi → ℝ}
    {aEq : Matrix me (Fin n) ℝ} {bEq : me → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyhedronSet aIneq bIneq aEq bEq ↔
      (∀ r, (aIneq *ᵥ x.ofLp) r ≤ bIneq r) ∧ aEq *ᵥ x.ofLp = bEq := Iff.rfl

private noncomputable def rowContinuousAffine {n : ℕ} (w : Fin n → ℝ) (c : ℝ) :
    EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) c

private theorem rowContinuousAffine_apply {n : ℕ} (w : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rowContinuousAffine w c x = (∑ j : Fin n, w j * x.ofLp j) - c := by
  rw [rowContinuousAffine, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
    Function.const_apply]
  change inner ℝ (WithLp.toLp 2 w) x - c = (∑ j : Fin n, w j * x.ofLp j) - c
  rw [PiLp.inner_apply]; simp [mul_comm]

/-- Every `polyhedronSet` cut out by finite linear inequality and equality matrices is a
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_polyhedronSet {n : ℕ} {mi me : Type*} [Finite mi] [Finite me]
    (aIneq : Matrix mi (Fin n) ℝ) (bIneq : mi → ℝ)
    (aEq : Matrix me (Fin n) ℝ) (bEq : me → ℝ) :
    TauCeti.IsConvexPolyhedron (polyhedronSet aIneq bIneq aEq bEq) := by
  classical
  cases nonempty_fintype mi
  cases nonempty_fintype me
  let g : mi ⊕ (me ⊕ me) → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ)
    | Sum.inl r => rowContinuousAffine (aIneq r) (bIneq r)
    | Sum.inr (Sum.inl r) => rowContinuousAffine (aEq r) (bEq r)
    | Sum.inr (Sum.inr r) => rowContinuousAffine (-aEq r) (-bEq r)
  have hEqSet : polyhedronSet aIneq bIneq aEq bEq = {x | ∀ idx, g idx x ≤ 0} := by
    ext x; rw [mem_polyhedronSet_iff, Set.mem_ofPred_eq, funext_iff]
    simp only [Sum.forall, g, rowContinuousAffine_apply, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
    refine ⟨fun ⟨hineq, heq⟩ ↦ ⟨fun r ↦ sub_nonpos.mpr (hineq r), fun r ↦ by linarith [heq r],
      fun r ↦ by linarith [heq r]⟩, fun ⟨hineq, hle, hge⟩ ↦
      ⟨fun r ↦ sub_nonpos.mp (hineq r), fun r ↦ by linarith [hle r, hge r]⟩⟩
  rw [hEqSet]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Convexity of `polyhedronSet`. -/
theorem convex_polyhedronSet {n : ℕ} {mi me : Type*} [Finite mi] [Finite me]
    (aIneq : Matrix mi (Fin n) ℝ) (bIneq : mi → ℝ) (aEq : Matrix me (Fin n) ℝ) (bEq : me → ℝ) :
    Convex ℝ (polyhedronSet aIneq bIneq aEq bEq) :=
  (isConvexPolyhedron_polyhedronSet aIneq bIneq aEq bEq).convex

/-- Topological closedness of `polyhedronSet`. -/
theorem isClosed_polyhedronSet {n : ℕ} {mi me : Type*} [Finite mi] [Finite me]
    (aIneq : Matrix mi (Fin n) ℝ) (bIneq : mi → ℝ) (aEq : Matrix me (Fin n) ℝ) (bEq : me → ℝ) :
    IsClosed (polyhedronSet aIneq bIneq aEq bEq) :=
  (isConvexPolyhedron_polyhedronSet aIneq bIneq aEq bEq).isClosed

/-- Membership in $\mathcal{L}_\infty[0, \infty)$: uniform bound on $|x(t)|$ over $[0, \infty)$. -/
def IsBoundedOnIci (x : ℝ → ℝ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |x t| ≤ M
theorem isBoundedOnIci_def (x : ℝ → ℝ) :
    IsBoundedOnIci x = (∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |x t| ≤ M) := rfl
@[simp, grind =] theorem isBoundedOnIci_iff (x : ℝ → ℝ) :
    IsBoundedOnIci x ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |x t| ≤ M := Iff.rfl
/-- The zero signal is bounded on $[0, \infty)$. -/
theorem isBoundedOnIci_zero : IsBoundedOnIci 0 := ⟨0, le_rfl, fun _ _ ↦ by simp⟩
/-- Every constant signal is bounded on $[0, \infty)$. -/
theorem isBoundedOnIci_const (c : ℝ) : IsBoundedOnIci (fun _ ↦ c) :=
  ⟨|c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩
/-- Closure of `IsBoundedOnIci` under negation. -/
theorem IsBoundedOnIci.neg {x : ℝ → ℝ} (hx : IsBoundedOnIci x) : IsBoundedOnIci (-x) := by
  obtain ⟨M, hM0, hM⟩ := hx; exact ⟨M, hM0, fun t ht ↦ by simpa using hM t ht⟩
/-- Closure of `IsBoundedOnIci` under addition. -/
theorem IsBoundedOnIci.add {x y : ℝ → ℝ} (hx : IsBoundedOnIci x) (hy : IsBoundedOnIci y) :
    IsBoundedOnIci (x + y) := by
  obtain ⟨Mx, hMx0, hMx⟩ := hx; obtain ⟨My, hMy0, hMy⟩ := hy
  exact ⟨Mx + My, add_nonneg hMx0 hMy0, fun t ht ↦
    (abs_add_le (x t) (y t)).trans (add_le_add (hMx t ht) (hMy t ht))⟩
/-- Closure of `IsBoundedOnIci` under subtraction. -/
theorem IsBoundedOnIci.sub {x y : ℝ → ℝ} (hx : IsBoundedOnIci x) (hy : IsBoundedOnIci y) :
    IsBoundedOnIci (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg
/-- Closure of `IsBoundedOnIci` under pointwise multiplication by a constant. -/
theorem IsBoundedOnIci.const_mul {x : ℝ → ℝ} (c : ℝ) (hx : IsBoundedOnIci x) :
    IsBoundedOnIci (fun t ↦ c * x t) := by
  obtain ⟨M, hM0, hM⟩ := hx
  exact ⟨|c| * M, mul_nonneg (abs_nonneg c) hM0, fun t ht ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM t ht) (abs_nonneg c)⟩
/-- Closure of `IsBoundedOnIci` under scalar multiplication. -/
theorem IsBoundedOnIci.smul {x : ℝ → ℝ} (c : ℝ) (hx : IsBoundedOnIci x) :
    IsBoundedOnIci (c • x) := hx.const_mul c
/-- Closure of `IsBoundedOnIci` under division by a nonzero constant. -/
theorem IsBoundedOnIci.div_const {x : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (hx : IsBoundedOnIci x) :
    IsBoundedOnIci (fun t ↦ x t / c) := by
  obtain ⟨M, hM0, hM⟩ := hx
  have hpos : 0 < |c| := abs_pos.mpr hc
  refine ⟨M / |c|, div_nonneg hM0 hpos.le, fun t ht ↦ ?_⟩
  rw [abs_div, div_le_iff₀ hpos, div_mul_cancel₀ _ hpos.ne']; exact hM t ht

/-- Real-valued infinite-horizon signal energy $E(x) = \int_0^\infty |x(t)|^2\,dt$. -/
noncomputable def signalEnergyReal (x : ℝ → ℝ) : ℝ := ∫ t in Set.Ici (0 : ℝ), |x t| ^ 2
theorem signalEnergyReal_def (x : ℝ → ℝ) :
    signalEnergyReal x = ∫ t in Set.Ici (0 : ℝ), |x t| ^ 2 := rfl
@[simp, grind =] theorem signalEnergyReal_zero : signalEnergyReal 0 = 0 := by
  simp [signalEnergyReal]
@[simp, grind =] theorem signalEnergyReal_neg (x : ℝ → ℝ) :
    signalEnergyReal (-x) = signalEnergyReal x := by simp [signalEnergyReal]
/-- Rewriting `|x t| ^ 2` as `(x t) ^ 2` inside `signalEnergyReal`. -/
theorem signalEnergyReal_eq_integral_sq (x : ℝ → ℝ) :
    signalEnergyReal x = ∫ t in Set.Ici (0 : ℝ), (x t) ^ 2 := by simp [signalEnergyReal, sq_abs]
/-- Nonnegativity of `signalEnergyReal`. -/
theorem signalEnergyReal_nonneg (x : ℝ → ℝ) : 0 ≤ signalEnergyReal x :=
  MeasureTheory.integral_nonneg fun t ↦ sq_nonneg |x t|
/-- Quadratic homogeneity of `signalEnergyReal` under pointwise scaling. -/
theorem signalEnergyReal_const_mul (c : ℝ) (x : ℝ → ℝ) :
    signalEnergyReal (fun t ↦ c * x t) = c ^ 2 * signalEnergyReal x := by
  simp only [signalEnergyReal_eq_integral_sq, mul_pow, MeasureTheory.integral_const_mul]
/-- Quadratic homogeneity of `signalEnergyReal` under `SMul`. -/
theorem signalEnergyReal_smul (c : ℝ) (x : ℝ → ℝ) :
    signalEnergyReal (c • x) = c ^ 2 * signalEnergyReal x := signalEnergyReal_const_mul c x
/-- Agreement of `ENNReal.ofReal (signalEnergyReal x)` with `Dynamics.l2EnergySq x`. -/
theorem ofReal_signalEnergyReal_eq_l2EnergySq {x : ℝ → ℝ}
    (hx : MeasureTheory.IntegrableOn (fun t ↦ (x t) ^ 2) (Set.Ici (0 : ℝ))
      MeasureTheory.volume) : ENNReal.ofReal (signalEnergyReal x) = Dynamics.l2EnergySq x := by
  rw [signalEnergyReal_eq_integral_sq, Dynamics.l2EnergySq_def,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hx
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg (x t))]
/-- Integrability of $t \mapsto x(t)^2$ on $[0, \infty)$ is equivalent to `Dynamics.IsL2Signal`. -/
theorem integrableOn_sq_iff_isL2Signal {x : ℝ → ℝ}
    (hmeas : MeasureTheory.AEStronglyMeasurable x (MeasureTheory.volume.restrict (Set.Ici 0))) :
    MeasureTheory.IntegrableOn (fun t ↦ (x t) ^ 2) (Set.Ici (0 : ℝ)) MeasureTheory.volume ↔
      Dynamics.IsL2Signal x := by
  rw [Dynamics.isL2Signal_iff, MeasureTheory.IntegrableOn, MeasureTheory.Integrable,
    MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg (x t)), ← Dynamics.l2EnergySq_def]
  exact ⟨fun h ↦ ⟨hmeas, h.2⟩, fun h ↦ ⟨h.1.pow 2, h.2⟩⟩
/-- `ENNReal.ofReal (signalEnergyReal x) = Dynamics.l2EnergySq x` for `Dynamics.IsL2Signal x`. -/
theorem ofReal_signalEnergyReal_eq_l2EnergySq_of_isL2Signal {x : ℝ → ℝ}
    (hx : Dynamics.IsL2Signal x) : ENNReal.ofReal (signalEnergyReal x) = Dynamics.l2EnergySq x :=
  ofReal_signalEnergyReal_eq_l2EnergySq ((integrableOn_sq_iff_isL2Signal hx.1).mpr hx)

/-! ### DC generator / PGM RL dynamics and closed-loop device-level control -/

/-- Bus-to-generator voltage difference $\Delta v(t) = v_{\mathrm{bus}}(t) - v_g(t)$. -/
def pgmVoltageDiff (vBus vG : ℝ → ℝ) (t : ℝ) : ℝ := vBus t - vG t
theorem pgmVoltageDiff_def (vBus vG : ℝ → ℝ) (t : ℝ) :
    pgmVoltageDiff vBus vG t = vBus t - vG t := rfl
@[simp, grind =] theorem pgmVoltageDiff_apply (vBus vG : ℝ → ℝ) (t : ℝ) :
    pgmVoltageDiff vBus vG t = vBus t - vG t := rfl

/-- Continuous-time RL current dynamics $l_g \dot{i}_g = -r_g i_g + (v_{\mathrm{bus}} - v_g)$. -/
def IsPGMTrajectory (lG resG : ℝ) (vBus vG iG : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt iG ((-resG * iG t + pgmVoltageDiff vBus vG t) / lG) t
theorem isPGMTrajectory_def (lG resG : ℝ) (vBus vG iG : ℝ → ℝ) :
    IsPGMTrajectory lG resG vBus vG iG =
      (∀ t : ℝ, 0 ≤ t → HasDerivAt iG ((-resG * iG t + pgmVoltageDiff vBus vG t) / lG) t) := rfl
@[simp, grind =] theorem isPGMTrajectory_iff {lG resG : ℝ} {vBus vG iG : ℝ → ℝ} :
    IsPGMTrajectory lG resG vBus vG iG ↔
      ∀ t : ℝ, 0 ≤ t → HasDerivAt iG ((-resG * iG t + pgmVoltageDiff vBus vG t) / lG) t := Iff.rfl
/-- Differential form $l_g \dot{i}_g(t) = -r_g i_g(t) + \Delta v(t)$ when $l_g \ne 0$. -/
theorem mul_deriv_eq_of_isPGMTrajectory {lG resG : ℝ} {vBus vG iG : ℝ → ℝ}
    (htraj : IsPGMTrajectory lG resG vBus vG iG) (hlG : lG ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    lG * deriv iG t = -resG * iG t + pgmVoltageDiff vBus vG t := by
  rw [(htraj t ht).deriv, mul_div_cancel₀ _ hlG]

/-- PGM reference current $i_{g_r}(t) = p_{g_r}(t) / v_{\mathrm{bus}}$ at bus voltage
$v_{\mathrm{bus}}$. -/
noncomputable def pgmRefCurrent (vBus : ℝ) (pGr : ℝ → ℝ) (t : ℝ) : ℝ := pGr t / vBus
theorem pgmRefCurrent_def (vBus : ℝ) (pGr : ℝ → ℝ) (t : ℝ) :
    pgmRefCurrent vBus pGr t = pGr t / vBus := rfl
@[simp, grind =] theorem pgmRefCurrent_apply (vBus : ℝ) (pGr : ℝ → ℝ) (t : ℝ) :
    pgmRefCurrent vBus pGr t = pGr t / vBus := rfl
/-- Exact active-power recovery $v_{\mathrm{bus}} i_{g_r}(t) = p_{g_r}(t)$ for $v_{\mathrm{bus}}
\ne 0$. -/
theorem vBus_mul_pgmRefCurrent {vBus : ℝ} (hvBus : vBus ≠ 0) (pGr : ℝ → ℝ) (t : ℝ) :
    vBus * pgmRefCurrent vBus pGr t = pGr t := mul_div_cancel₀ (pGr t) hvBus
/-- A bounded power command induces a bounded PGM reference current when $v_{\mathrm{bus}} \ne 0$.
-/
theorem isBoundedOnIci_pgmRefCurrent {vBus : ℝ} (hvBus : vBus ≠ 0) {pGr : ℝ → ℝ}
    (hpGr : IsBoundedOnIci pGr) : IsBoundedOnIci (pgmRefCurrent vBus pGr) := hpGr.div_const hvBus
/-- Equivalence between boundedness of `pgmRefCurrent` and boundedness of `pGr` for
$v_{\mathrm{bus}} \ne 0$. -/
theorem isBoundedOnIci_pgmRefCurrent_iff {vBus : ℝ} (hvBus : vBus ≠ 0) (pGr : ℝ → ℝ) :
    IsBoundedOnIci (pgmRefCurrent vBus pGr) ↔ IsBoundedOnIci pGr := by
  refine ⟨fun hi ↦ ?_, isBoundedOnIci_pgmRefCurrent hvBus⟩
  have heq : pGr = fun t ↦ vBus * pgmRefCurrent vBus pGr t :=
    funext fun t ↦ (vBus_mul_pgmRefCurrent hvBus pGr t).symm
  rw [heq]; exact hi.const_mul vBus

/-- PGM current tracking error $\tilde{i}_g(t) = i_g(t) - i_{g_r}(t)$. -/
def pgmTrackingError (iG iGr : ℝ → ℝ) (t : ℝ) : ℝ := iG t - iGr t
theorem pgmTrackingError_def (iG iGr : ℝ → ℝ) (t : ℝ) : pgmTrackingError iG iGr t = iG t - iGr t :=
  rfl
@[simp, grind =] theorem pgmTrackingError_apply (iG iGr : ℝ → ℝ) (t : ℝ) :
    pgmTrackingError iG iGr t = iG t - iGr t := rfl
/-- DLC $\mathcal{L}_2[0, \infty)$ tracking objective $\int_0^\infty (i_g(t) - i_{g_r}(t))^2\,dt
< \infty$. -/
def HasFiniteDLCTrackingEnergy (iG iGr : ℝ → ℝ) : Prop :=
  Dynamics.IsL2Signal (pgmTrackingError iG iGr)
theorem hasFiniteDLCTrackingEnergy_def (iG iGr : ℝ → ℝ) :
    HasFiniteDLCTrackingEnergy iG iGr = Dynamics.IsL2Signal (pgmTrackingError iG iGr) := rfl
@[simp, grind =] theorem hasFiniteDLCTrackingEnergy_iff (iG iGr : ℝ → ℝ) :
    HasFiniteDLCTrackingEnergy iG iGr ↔ Dynamics.IsL2Signal (pgmTrackingError iG iGr) := Iff.rfl
/-- Exact reference tracking ($i_g = i_{g_r}$) trivially has finite DLC tracking energy. -/
theorem hasFiniteDLCTrackingEnergy_self (iGr : ℝ → ℝ) : HasFiniteDLCTrackingEnergy iGr iGr := by
  have hzero : pgmTrackingError iGr iGr = 0 := funext fun _ ↦ by simp
  rw [hasFiniteDLCTrackingEnergy_iff, hzero]; exact Dynamics.isL2Signal_zero

/-- Proportional-feedforward DLC voltage law
$v_g = v_{\mathrm{bus}} - r_g i_{g_r} - l_g \dot{i}_{g_r} + k_p (i_g - i_{g_r})$. -/
def pgmDLCVoltage (lG resG kP : ℝ) (vBus iGr iGrDeriv iG : ℝ → ℝ) (t : ℝ) : ℝ :=
  vBus t - resG * iGr t - lG * iGrDeriv t + kP * (iG t - iGr t)
theorem pgmDLCVoltage_def (lG resG kP : ℝ) (vBus iGr iGrDeriv iG : ℝ → ℝ) (t : ℝ) :
    pgmDLCVoltage lG resG kP vBus iGr iGrDeriv iG t =
      vBus t - resG * iGr t - lG * iGrDeriv t + kP * (iG t - iGr t) := rfl
@[simp, grind =] theorem pgmDLCVoltage_apply (lG resG kP : ℝ) (vBus iGr iGrDeriv iG : ℝ → ℝ)
    (t : ℝ) : pgmDLCVoltage lG resG kP vBus iGr iGrDeriv iG t =
      vBus t - resG * iGr t - lG * iGrDeriv t + kP * (iG t - iGr t) := rfl
/-- Closed-loop PGM current $i_g(t) = i_{g_r}(t) + (i_0 - i_{g_r}(0))
\exp\!\big(-\frac{r_g + k_p}{l_g} t\big)$. -/
noncomputable def pgmClosedLoopCurrent (lG resG kP i0 : ℝ) (iGr : ℝ → ℝ) (t : ℝ) : ℝ :=
  iGr t + (i0 - iGr 0) * Real.exp (-((resG + kP) / lG) * t)
theorem pgmClosedLoopCurrent_def (lG resG kP i0 : ℝ) (iGr : ℝ → ℝ) (t : ℝ) :
    pgmClosedLoopCurrent lG resG kP i0 iGr t =
      iGr t + (i0 - iGr 0) * Real.exp (-((resG + kP) / lG) * t) := rfl
@[simp, grind =] theorem pgmClosedLoopCurrent_apply (lG resG kP i0 : ℝ) (iGr : ℝ → ℝ) (t : ℝ) :
    pgmClosedLoopCurrent lG resG kP i0 iGr t =
      iGr t + (i0 - iGr 0) * Real.exp (-((resG + kP) / lG) * t) := rfl
/-- Initial-condition evaluation of `pgmClosedLoopCurrent` at $t = 0$. -/
@[grind =] theorem pgmClosedLoopCurrent_zero (lG resG kP i0 : ℝ) (iGr : ℝ → ℝ) :
    pgmClosedLoopCurrent lG resG kP i0 iGr 0 = i0 := by simp [pgmClosedLoopCurrent]
/-- Exponential decay formula for the tracking error of `pgmClosedLoopCurrent`. -/
theorem pgmTrackingError_pgmClosedLoopCurrent (lG resG kP i0 : ℝ) (iGr : ℝ → ℝ) (t : ℝ) :
    pgmTrackingError (pgmClosedLoopCurrent lG resG kP i0 iGr) iGr t =
      (i0 - iGr 0) * Real.exp (-((resG + kP) / lG) * t) := by
  simp [pgmTrackingError, pgmClosedLoopCurrent]

private theorem hasDerivAt_exp_const_mul (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (k * s)) (Real.exp (k * t) * k) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul k
  exact hlin.exp

/-- `pgmClosedLoopCurrent` satisfies `IsPGMTrajectory` under `pgmDLCVoltage`. -/
theorem isPGMTrajectory_pgmClosedLoopCurrent {lG : ℝ} (hlG : 0 < lG) (resG kP i0 : ℝ)
    (vBus : ℝ → ℝ) {iGr iGrDeriv : ℝ → ℝ}
    (hiGr : ∀ t : ℝ, 0 ≤ t → HasDerivAt iGr (iGrDeriv t) t) :
    IsPGMTrajectory lG resG vBus
      (pgmDLCVoltage lG resG kP vBus iGr iGrDeriv (pgmClosedLoopCurrent lG resG kP i0 iGr))
      (pgmClosedLoopCurrent lG resG kP i0 iGr) := by
  intro t ht
  have hexp := hasDerivAt_exp_const_mul (-((resG + kP) / lG)) t
  refine ((hiGr t ht).add (hexp.const_mul (i0 - iGr 0))).congr_deriv ?_
  have hlG_ne : lG ≠ 0 := hlG.ne'
  simp only [pgmVoltageDiff_apply, pgmDLCVoltage_apply, pgmClosedLoopCurrent_apply]
  field_simp; ring

private theorem tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) Filter.atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Filter.tendsto_id)

private theorem integrableOn_and_integral_exp_neg_mul_Ici {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ici 0) MeasureTheory.volume ∧
      (∫ t in Set.Ici (0 : ℝ), Real.exp (-a * t)) = 1 / a := by
  let F : ℝ → ℝ := fun t ↦ -(1 / a) * Real.exp (-a * t)
  have hF_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-a * t)) t := by
    intro t _
    refine ((hasDerivAt_exp_const_mul (-a) t).const_mul (-(1 / a))).congr_deriv ?_
    have ha_ne : a ≠ 0 := ha.ne'; field_simp
  have hF_tendsto : Filter.Tendsto F Filter.atTop (𝓝 0) := by
    simpa [F, mul_zero] using (tendsto_exp_neg_mul_atTop ha).const_mul (-(1 / a))
  have hint_Ioi : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ioi 0)
      MeasureTheory.volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hF_deriv
      (fun t _ ↦ (Real.exp_pos _).le) hF_tendsto
  have hint_Ici : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ici 0)
      MeasureTheory.volume := by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨hint_Ici, ?_⟩
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_Ioi hF_tendsto]
  simp [F]

/-- Asymptotic tracking $i_g(t) - i_{g_r}(t) \to 0$ as $t \to \infty$ for `pgmClosedLoopCurrent`. -/
theorem tendsto_pgmTrackingError_pgmClosedLoopCurrent {lG resG kP : ℝ}
    (hlG : 0 < lG) (hresG : 0 < resG) (hkP : 0 ≤ kP) (i0 : ℝ) (iGr : ℝ → ℝ) :
    Filter.Tendsto (pgmTrackingError (pgmClosedLoopCurrent lG resG kP i0 iGr) iGr)
      Filter.atTop (𝓝 0) := by
  have hrate : 0 < (resG + kP) / lG := div_pos (by linarith) hlG
  have heq : pgmTrackingError (pgmClosedLoopCurrent lG resG kP i0 iGr) iGr =
      fun t ↦ (i0 - iGr 0) * Real.exp (-((resG + kP) / lG) * t) :=
    funext fun t ↦ pgmTrackingError_pgmClosedLoopCurrent lG resG kP i0 iGr t
  rw [heq]; simpa [mul_zero] using (tendsto_exp_neg_mul_atTop hrate).const_mul (i0 - iGr 0)

/-- Constructive finite $\mathcal{L}_2[0, \infty)$ DLC tracking energy for `pgmClosedLoopCurrent`.
-/
theorem hasFiniteDLCTrackingEnergy_pgmClosedLoopCurrent {lG resG kP : ℝ}
    (hlG : 0 < lG) (hresG : 0 < resG) (hkP : 0 ≤ kP) (i0 : ℝ) (iGr : ℝ → ℝ) :
    HasFiniteDLCTrackingEnergy (pgmClosedLoopCurrent lG resG kP i0 iGr) iGr := by
  let a : ℝ := 2 * ((resG + kP) / lG)
  have ha : 0 < a := mul_pos zero_lt_two (div_pos (by linarith) hlG)
  have herr_cont : Continuous (pgmTrackingError (pgmClosedLoopCurrent lG resG kP i0 iGr) iGr) := by
    have heq : pgmTrackingError (pgmClosedLoopCurrent lG resG kP i0 iGr) iGr =
        fun t ↦ (i0 - iGr 0) * Real.exp (-((resG + kP) / lG) * t) :=
      funext fun t ↦ pgmTrackingError_pgmClosedLoopCurrent lG resG kP i0 iGr t
    rw [heq]; fun_prop
  rw [hasFiniteDLCTrackingEnergy_iff,
    ← integrableOn_sq_iff_isL2Signal herr_cont.aestronglyMeasurable]
  have hsq : (fun t ↦ (pgmTrackingError (pgmClosedLoopCurrent lG resG kP i0 iGr) iGr t) ^ 2) =
      fun t ↦ (i0 - iGr 0) ^ 2 * Real.exp (-a * t) := by
    ext t; rw [pgmTrackingError_pgmClosedLoopCurrent, mul_pow, ← Real.exp_nat_mul]
    congr 1; dsimp [a]; ring_nf
  rw [hsq]
  exact (integrableOn_and_integral_exp_neg_mul_Ici ha).1.const_mul ((i0 - iGr 0) ^ 2)

/-- Closed-form infinite-horizon tracking energy
$\int_0^\infty (i_g(t) - i_{g_r}(t))^2\,dt = \frac{l_g}{2 (r_g + k_p)} (i_0 - i_{g_r}(0))^2$
for `pgmClosedLoopCurrent`. -/
theorem signalEnergyReal_pgmTrackingError_pgmClosedLoopCurrent {lG resG kP : ℝ}
    (hlG : 0 < lG) (hresG : 0 < resG) (hkP : 0 ≤ kP) (i0 : ℝ) (iGr : ℝ → ℝ) :
    signalEnergyReal (pgmTrackingError (pgmClosedLoopCurrent lG resG kP i0 iGr) iGr) =
      lG / (2 * (resG + kP)) * (i0 - iGr 0) ^ 2 := by
  let a : ℝ := 2 * ((resG + kP) / lG)
  have ha : 0 < a := mul_pos zero_lt_two (div_pos (by linarith) hlG)
  have hsq : (fun t ↦ (pgmTrackingError (pgmClosedLoopCurrent lG resG kP i0 iGr) iGr t) ^ 2) =
      fun t ↦ (i0 - iGr 0) ^ 2 * Real.exp (-a * t) := by
    ext t; rw [pgmTrackingError_pgmClosedLoopCurrent, mul_pow, ← Real.exp_nat_mul]
    congr 1; dsimp [a]; ring_nf
  rw [signalEnergyReal_eq_integral_sq, hsq, MeasureTheory.integral_const_mul,
    (integrableOn_and_integral_exp_neg_mul_Ici ha).2]
  dsimp [a]
  have hlG_ne : lG ≠ 0 := hlG.ne'
  have hsum_ne : resG + kP ≠ 0 := by linarith
  field_simp

/-! ### BESS / PCM algebraic circuit and continuous/discrete SoC dynamics -/

/-- PCM series voltage source $v_b = (v_{\mathrm{bus}}^2 - p_b r_b - v_{\mathrm{bus}}
v_{\mathrm{oc}}) / v_{\mathrm{bus}}$ realizing bus power $p_b$. -/
noncomputable def pcmVoltageSource (vBus resB vOc pB : ℝ) : ℝ :=
  (vBus ^ 2 - pB * resB - vBus * vOc) / vBus
theorem pcmVoltageSource_def (vBus resB vOc pB : ℝ) :
    pcmVoltageSource vBus resB vOc pB = (vBus ^ 2 - pB * resB - vBus * vOc) / vBus := rfl
@[simp, grind =] theorem pcmVoltageSource_zero_power {vBus : ℝ} (hvBus : vBus ≠ 0)
    (resB vOc : ℝ) : pcmVoltageSource vBus resB vOc 0 = vBus - vOc := by
  rw [pcmVoltageSource_def]; field_simp; ring
/-- PCM current $i_b = (v_{\mathrm{bus}} - v_b - v_{\mathrm{oc}}) / r_b$ injected into the bus. -/
noncomputable def pcmCurrent (vBus resB vOc vB : ℝ) : ℝ := (vBus - vB - vOc) / resB
theorem pcmCurrent_def (vBus resB vOc vB : ℝ) :
    pcmCurrent vBus resB vOc vB = (vBus - vB - vOc) / resB := rfl
@[simp, grind =] theorem pcmCurrent_self_sub_vOc (vBus resB vOc : ℝ) :
    pcmCurrent vBus resB vOc (vBus - vOc) = 0 := by simp [pcmCurrent]
/-- Substituting `pcmVoltageSource` into `pcmCurrent` yields $i_b = p_b / v_{\mathrm{bus}}$
whenever $v_{\mathrm{bus}} \ne 0$ and $r_b \ne 0$. -/
@[simp, grind =] theorem pcmCurrent_pcmVoltageSource {vBus resB : ℝ}
    (hvBus : vBus ≠ 0) (hresB : resB ≠ 0) (vOc pB : ℝ) :
    pcmCurrent vBus resB vOc (pcmVoltageSource vBus resB vOc pB) = pB / vBus := by
  rw [pcmCurrent_def, pcmVoltageSource_def]; field_simp; ring
/-- Bus-terminal power delivered by `pcmVoltageSource` equals the commanded power $p_b$. -/
theorem vBus_mul_pcmCurrent_pcmVoltageSource {vBus resB : ℝ}
    (hvBus : vBus ≠ 0) (hresB : resB ≠ 0) (vOc pB : ℝ) :
    vBus * pcmCurrent vBus resB vOc (pcmVoltageSource vBus resB vOc pB) = pB := by
  rw [pcmCurrent_pcmVoltageSource hvBus hresB, mul_div_cancel₀ _ hvBus]
/-- Kirchhoff circuit power balance for the series PCM circuit ($r_b \ne 0$). -/
theorem pcm_kirchhoff_power_balance {resB : ℝ} (hresB : resB ≠ 0) (vBus vOc vB : ℝ) :
    (vB + vOc) * pcmCurrent vBus resB vOc vB + resB * (pcmCurrent vBus resB vOc vB) ^ 2 =
      vBus * pcmCurrent vBus resB vOc vB := by rw [pcmCurrent_def]; field_simp; ring

/-- Continuous-time battery SoC dynamics $\dot{\mathrm{SoC}}(t) = -(1 / Q) i_b(t)$ on $[0, \infty)$.
-/
def IsSoCTrajectory (capQ : ℝ) (iB soc : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt soc (-(1 / capQ) * iB t) t
theorem isSoCTrajectory_def (capQ : ℝ) (iB soc : ℝ → ℝ) :
    IsSoCTrajectory capQ iB soc =
      (∀ t : ℝ, 0 ≤ t → HasDerivAt soc (-(1 / capQ) * iB t) t) := rfl
@[simp, grind =] theorem isSoCTrajectory_iff {capQ : ℝ} {iB soc : ℝ → ℝ} :
    IsSoCTrajectory capQ iB soc ↔
      ∀ t : ℝ, 0 ≤ t → HasDerivAt soc (-(1 / capQ) * iB t) t := Iff.rfl
/-- Charge-rate identity $Q \cdot \mathrm{SoC}'(t) = -i_b(t)$ when $Q \ne 0$. -/
theorem mul_deriv_eq_neg_of_isSoCTrajectory {capQ : ℝ} {iB soc : ℝ → ℝ}
    (hsoc : IsSoCTrajectory capQ iB soc) (hQ : capQ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    capQ * deriv soc t = -iB t := by rw [(hsoc t ht).deriv]; field_simp
/-- Integral charge conservation
$Q (\mathrm{SoC}(t) - \mathrm{SoC}(0)) = -\int_0^t i_b(\tau)\,d\tau$. -/
theorem mul_sub_soc_eq_neg_integral_of_isSoCTrajectory {capQ : ℝ} {iB soc : ℝ → ℝ}
    (hsoc : IsSoCTrajectory capQ iB soc) (hQ : capQ ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn iB (Set.Icc 0 t)) :
    capQ * (soc t - soc 0) = -∫ τ in (0 : ℝ)..t, iB τ := by
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s ↦ capQ * soc s) (-iB τ) τ := by
    intro τ hτ; rw [Set.uIcc_of_le ht] at hτ
    refine ((hsoc τ hτ.1).const_mul capQ).congr_deriv ?_; field_simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.neg.intervalIntegrable_of_Icc ht)
  rw [intervalIntegral.integral_neg] at hftc; linarith
/-- FTC formula $\mathrm{SoC}(t) = \mathrm{SoC}(0) - \frac{1}{Q} \int_0^t i_b(\tau)\,d\tau$ for a
continuous SoC trajectory. -/
theorem soc_eq_sub_div_integral_of_isSoCTrajectory {capQ : ℝ} {iB soc : ℝ → ℝ}
    (hsoc : IsSoCTrajectory capQ iB soc) (hQ : capQ ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn iB (Set.Icc 0 t)) :
    soc t = soc 0 - (1 / capQ) * ∫ τ in (0 : ℝ)..t, iB τ := by
  have hcharge := mul_sub_soc_eq_neg_integral_of_isSoCTrajectory hsoc hQ ht hcont
  apply mul_left_cancel₀ hQ
  calc capQ * soc t = capQ * soc 0 + capQ * (soc t - soc 0) := by ring
    _ = capQ * soc 0 + -∫ τ in (0 : ℝ)..t, iB τ := by rw [hcharge]
    _ = capQ * (soc 0 - (1 / capQ) * ∫ τ in (0 : ℝ)..t, iB τ) := by field_simp; ring

/-- Discrete current-driven SoC update $\mathrm{SoC}_{k+1} = \mathrm{SoC}_k - \frac{T_d}{Q}
i_{b,k}$. -/
noncomputable def socDiscreteStep (capQ tD socK iBk : ℝ) : ℝ := socK - (tD / capQ) * iBk
theorem socDiscreteStep_def (capQ tD socK iBk : ℝ) :
    socDiscreteStep capQ tD socK iBk = socK - (tD / capQ) * iBk := rfl
@[simp, grind =] theorem socDiscreteStep_zero_current (capQ tD socK : ℝ) :
    socDiscreteStep capQ tD socK 0 = socK := by simp [socDiscreteStep]
@[simp, grind =] theorem socDiscreteStep_zero_step (capQ socK iBk : ℝ) :
    socDiscreteStep capQ 0 socK iBk = socK := by simp [socDiscreteStep]
/-- Discrete bus-power SoC update $\mathrm{SoC}_{k+1} = \mathrm{SoC}_k - \frac{T_d}{Q
v_{\mathrm{bus}}} p_{b,k}$. -/
noncomputable def socPowerStep (capQ vBus tD socK pBk : ℝ) : ℝ :=
  socK - (tD / (capQ * vBus)) * pBk
theorem socPowerStep_def (capQ vBus tD socK pBk : ℝ) :
    socPowerStep capQ vBus tD socK pBk = socK - (tD / (capQ * vBus)) * pBk := rfl
@[simp, grind =] theorem socPowerStep_zero_power (capQ vBus tD socK : ℝ) :
    socPowerStep capQ vBus tD socK 0 = socK := by simp [socPowerStep]
@[simp, grind =] theorem socPowerStep_zero_step (capQ vBus socK pBk : ℝ) :
    socPowerStep capQ vBus 0 socK pBk = socK := by simp [socPowerStep]

/-- **Exact zero-order-hold (ZOH) discretization**: if $i_b(\tau) = i_{b,k}$ is constant on
$[t_0, t_0 + T_d]$, then any continuous `IsSoCTrajectory` satisfies
$\mathrm{SoC}(t_0 + T_d) = \mathrm{socDiscreteStep}(Q, T_d, \mathrm{SoC}(t_0), i_{b,k})$. -/
theorem soc_add_eq_socDiscreteStep_of_isSoCTrajectory {capQ : ℝ} {iB soc : ℝ → ℝ}
    (hsoc : IsSoCTrajectory capQ iB soc) (hQ : capQ ≠ 0) {t0 tD iBk : ℝ}
    (ht0 : 0 ≤ t0) (htD : 0 ≤ tD) (hzoh : ∀ τ ∈ Set.Icc t0 (t0 + tD), iB τ = iBk) :
    soc (t0 + tD) = socDiscreteStep capQ tD (soc t0) iBk := by
  have hle : t0 ≤ t0 + tD := le_add_of_nonneg_right htD
  have hderiv : ∀ τ ∈ Set.uIcc t0 (t0 + tD), HasDerivAt (fun s ↦ capQ * soc s) (-iBk) τ := by
    intro τ hτ; rw [Set.uIcc_of_le hle] at hτ
    refine ((hsoc τ (ht0.trans hτ.1)).const_mul capQ).congr_deriv ?_
    rw [hzoh τ hτ]; field_simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hftc
  rw [socDiscreteStep_def]; apply mul_left_cancel₀ hQ
  calc capQ * soc (t0 + tD) = capQ * soc t0 + (capQ * soc (t0 + tD) - capQ * soc t0) := by ring
    _ = capQ * soc t0 + tD * -iBk := by rw [← hftc]
    _ = capQ * (soc t0 - tD / capQ * iBk) := by field_simp; ring

/-- Substituting the PCM algebraic current induced by bus power $p_{b,k}$ transforms
`socDiscreteStep` into `socPowerStep`. -/
theorem socDiscreteStep_pcmCurrent_pcmVoltageSource {vBus resB : ℝ}
    (hvBus : vBus ≠ 0) (hresB : resB ≠ 0) (capQ tD socK vOc pBk : ℝ) :
    socDiscreteStep capQ tD socK (pcmCurrent vBus resB vOc (pcmVoltageSource vBus resB vOc pBk)) =
      socPowerStep capQ vBus tD socK pBk := by
  rw [pcmCurrent_pcmVoltageSource hvBus hresB, socDiscreteStep_def, socPowerStep_def]; ring

/-! ### Arrhenius battery capacity loss and Cauchy–Schwarz $\mathcal{L}_2$ upper bound -/

/-- Ampere-hour throughput $\int_0^t |i_b(\tau)|\,d\tau$ accumulated over $[0, t]$. -/
noncomputable def ahThroughput (iB : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, |iB τ|
theorem ahThroughput_def (iB : ℝ → ℝ) (t : ℝ) : ahThroughput iB t = ∫ τ in (0 : ℝ)..t, |iB τ| := rfl
@[simp, grind =] theorem ahThroughput_zero_time (iB : ℝ → ℝ) : ahThroughput iB 0 = 0 := by
  simp [ahThroughput]
@[simp, grind =] theorem ahThroughput_zero_current (t : ℝ) : ahThroughput 0 t = 0 := by
  simp [ahThroughput]
@[simp, grind =] theorem ahThroughput_neg (iB : ℝ → ℝ) (t : ℝ) :
    ahThroughput (-iB) t = ahThroughput iB t := by simp [ahThroughput]
/-- Absolute homogeneity of `ahThroughput` under constant current scaling. -/
theorem ahThroughput_const_mul (c : ℝ) (iB : ℝ → ℝ) (t : ℝ) :
    ahThroughput (fun τ ↦ c * iB τ) t = |c| * ahThroughput iB t := by
  simp only [ahThroughput_def, abs_mul, intervalIntegral.integral_const_mul]
/-- Nonnegativity of `ahThroughput` for $0 \le t$. -/
theorem ahThroughput_nonneg (iB : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ahThroughput iB t :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _

/-- Monotonicity of `ahThroughput` in time over $0 \le t_1 \le t_2$. -/
theorem ahThroughput_mono {iB : ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hint : IntervalIntegrable (fun τ ↦ |iB τ|) MeasureTheory.volume 0 t₂) :
    ahThroughput iB t₁ ≤ ahThroughput iB t₂ := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  have hint₁ : IntervalIntegrable (fun τ ↦ |iB τ|) MeasureTheory.volume 0 t₁ :=
    hint.mono_set (by
      rw [Set.uIcc_of_le ht₁, Set.uIcc_of_le ht₂]; exact Set.Icc_subset_Icc_right ht₁₂)
  have hint₂ : IntervalIntegrable (fun τ ↦ |iB τ|) MeasureTheory.volume t₁ t₂ :=
    hint.mono_set (by
      rw [Set.uIcc_of_le ht₁₂, Set.uIcc_of_le ht₂]; exact Set.Icc_subset_Icc_left ht₁)
  have htail : 0 ≤ ∫ τ in t₁..t₂, |iB τ| :=
    intervalIntegral.integral_nonneg ht₁₂ fun τ _ ↦ abs_nonneg (iB τ)
  rw [ahThroughput_def, ahThroughput_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  linarith

/-- **Cauchy–Schwarz quadratic upper bound on ampere-hour throughput**:
$\big(\int_0^t |i_b(\tau)|\,d\tau\big)^2 \le t \int_0^t i_b(\tau)^2\,d\tau$. -/
theorem ahThroughput_sq_le_mul_truncatedL2EnergySq {iB : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn iB (Set.Icc 0 t)) :
    (ahThroughput iB t) ^ 2 ≤ t * Dynamics.truncatedL2EnergySq iB t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  let A : ℝ := ahThroughput iB t
  let B : ℝ := Dynamics.truncatedL2EnergySq iB t
  let c : ℝ := A / t
  have habs_int : IntervalIntegrable (fun τ ↦ |iB τ|) MeasureTheory.volume 0 t :=
    hcont.abs.intervalIntegrable_of_Icc ht
  have hsq_int : IntervalIntegrable (fun τ ↦ (iB τ) ^ 2) MeasureTheory.volume 0 t :=
    (hcont.pow 2).intervalIntegrable_of_Icc ht
  have hnonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, (|iB τ| - c) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun τ _ ↦ sq_nonneg (|iB τ| - c)
  have hexpand : (fun τ ↦ (|iB τ| - c) ^ 2) =
      fun τ ↦ ((iB τ) ^ 2 - 2 * c * |iB τ|) + c ^ 2 := by
    ext τ
    calc (|iB τ| - c) ^ 2 = |iB τ| ^ 2 - 2 * c * |iB τ| + c ^ 2 := by ring
      _ = ((iB τ) ^ 2 - 2 * c * |iB τ|) + c ^ 2 := by rw [sq_abs]
  rw [hexpand,
    intervalIntegral.integral_add (hsq_int.sub (habs_int.const_mul (2 * c)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub hsq_int (habs_int.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, ← ahThroughput_def, ← Dynamics.truncatedL2EnergySq_def] at hnonneg
  change 0 ≤ B - 2 * c * A + t * c ^ 2 at hnonneg
  have hmul : 0 ≤ t * (B - 2 * (A / t) * A + t * (A / t) ^ 2) :=
    mul_nonneg ht (by simpa [c] using hnonneg)
  have halg : t * (B - 2 * (A / t) * A + t * (A / t) ^ 2) = t * B - A ^ 2 := by
    have ht_ne : t ≠ 0 := ht_pos.ne'; field_simp; ring
  linarith

/-- Square-root Cauchy–Schwarz bound
$\int_0^t |i_b(\tau)|\,d\tau \le \sqrt{t}\,\sqrt{\int_0^t i_b(\tau)^2\,d\tau}$. -/
theorem ahThroughput_le_sqrt_mul_sqrt_truncatedL2EnergySq {iB : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn iB (Set.Icc 0 t)) :
    ahThroughput iB t ≤ Real.sqrt t * Real.sqrt (Dynamics.truncatedL2EnergySq iB t) := by
  rw [← Real.sqrt_mul ht, ← Real.sqrt_sq (ahThroughput_nonneg iB ht)]
  exact Real.sqrt_le_sqrt (ahThroughput_sq_le_mul_truncatedL2EnergySq ht hcont)

/-- Arrhenius prefactor $\zeta_1 \exp\!\big(\frac{-\zeta_2 + T C_r}{R T}\big)$. -/
noncomputable def arrheniusPrefactor (ζ1 ζ2 gasR tempK cRate : ℝ) : ℝ :=
  ζ1 * Real.exp ((-ζ2 + tempK * cRate) / (gasR * tempK))
theorem arrheniusPrefactor_def (ζ1 ζ2 gasR tempK cRate : ℝ) :
    arrheniusPrefactor ζ1 ζ2 gasR tempK cRate =
      ζ1 * Real.exp ((-ζ2 + tempK * cRate) / (gasR * tempK)) := rfl
@[simp, grind =] theorem arrheniusPrefactor_zero_left (ζ2 gasR tempK cRate : ℝ) :
    arrheniusPrefactor 0 ζ2 gasR tempK cRate = 0 := by simp [arrheniusPrefactor]
/-- Strict positivity of `arrheniusPrefactor` for $0 < \zeta_1$. -/
theorem arrheniusPrefactor_pos {ζ1 : ℝ} (hζ1 : 0 < ζ1) (ζ2 gasR tempK cRate : ℝ) :
    0 < arrheniusPrefactor ζ1 ζ2 gasR tempK cRate := mul_pos hζ1 (Real.exp_pos _)
/-- Nonnegativity of `arrheniusPrefactor` for $0 \le \zeta_1$. -/
theorem arrheniusPrefactor_nonneg {ζ1 : ℝ} (hζ1 : 0 ≤ ζ1) (ζ2 gasR tempK cRate : ℝ) :
    0 ≤ arrheniusPrefactor ζ1 ζ2 gasR tempK cRate := mul_nonneg hζ1 (Real.exp_pos _).le
/-- Strict monotonicity of `arrheniusPrefactor` in C-rate when $\zeta_1, R, T > 0$. -/
theorem arrheniusPrefactor_strictMono_cRate {ζ1 ζ2 gasR tempK : ℝ}
    (hζ1 : 0 < ζ1) (hR : 0 < gasR) (hT : 0 < tempK) :
    StrictMono (arrheniusPrefactor ζ1 ζ2 gasR tempK) := by
  intro c₁ c₂ hc; rw [arrheniusPrefactor_def, arrheniusPrefactor_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hζ1
  exact div_lt_div_of_pos_right (by linarith [mul_lt_mul_of_pos_left hc hT]) (mul_pos hR hT)

/-- Arrhenius capacity loss $Q_L(t) = \zeta_1 \exp\!\big(\frac{-\zeta_2 + T C_r}{R T}\big)
\int_0^t |i_b(\tau)|\,d\tau$. -/
noncomputable def arrheniusCapacityLoss (ζ1 ζ2 gasR tempK cRate : ℝ) (iB : ℝ → ℝ) (t : ℝ) : ℝ :=
  arrheniusPrefactor ζ1 ζ2 gasR tempK cRate * ahThroughput iB t
theorem arrheniusCapacityLoss_def (ζ1 ζ2 gasR tempK cRate : ℝ) (iB : ℝ → ℝ) (t : ℝ) :
    arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate iB t =
      arrheniusPrefactor ζ1 ζ2 gasR tempK cRate * ahThroughput iB t := rfl
@[simp, grind =] theorem arrheniusCapacityLoss_zero_time (ζ1 ζ2 gasR tempK cRate : ℝ)
    (iB : ℝ → ℝ) : arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate iB 0 = 0 := by
  simp [arrheniusCapacityLoss]
@[simp, grind =] theorem arrheniusCapacityLoss_zero_current (ζ1 ζ2 gasR tempK cRate t : ℝ) :
    arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate 0 t = 0 := by simp [arrheniusCapacityLoss]
/-- Nonnegativity of `arrheniusCapacityLoss` for $0 \le \zeta_1$ and $0 \le t$. -/
theorem arrheniusCapacityLoss_nonneg {ζ1 : ℝ} (hζ1 : 0 ≤ ζ1) (ζ2 gasR tempK cRate : ℝ)
    (iB : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate iB t :=
  mul_nonneg (arrheniusPrefactor_nonneg hζ1 ζ2 gasR tempK cRate) (ahThroughput_nonneg iB ht)
/-- Monotonicity of `arrheniusCapacityLoss` with respect to ampere-hour throughput. -/
theorem arrheniusCapacityLoss_le_of_ahThroughput_le {ζ1 : ℝ} (hζ1 : 0 ≤ ζ1)
    (ζ2 gasR tempK cRate : ℝ) {iB₁ iB₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hah : ahThroughput iB₁ t₁ ≤ ahThroughput iB₂ t₂) :
    arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate iB₁ t₁ ≤
      arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate iB₂ t₂ :=
  mul_le_mul_of_nonneg_left hah (arrheniusPrefactor_nonneg hζ1 ζ2 gasR tempK cRate)
/-- Monotonicity of `arrheniusCapacityLoss` in time over $0 \le t_1 \le t_2$. -/
theorem arrheniusCapacityLoss_mono_time {ζ1 : ℝ} (hζ1 : 0 ≤ ζ1) (ζ2 gasR tempK cRate : ℝ)
    {iB : ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hint : IntervalIntegrable (fun τ ↦ |iB τ|) MeasureTheory.volume 0 t₂) :
    arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate iB t₁ ≤
      arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate iB t₂ :=
  arrheniusCapacityLoss_le_of_ahThroughput_le hζ1 ζ2 gasR tempK cRate
    (ahThroughput_mono ht₁ ht₁₂ hint)
/-- Quadratic Cauchy–Schwarz upper bound on `arrheniusCapacityLoss`. -/
theorem arrheniusCapacityLoss_sq_le_mul_truncatedL2EnergySq {ζ1 : ℝ}
    (ζ2 gasR tempK cRate : ℝ) {iB : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn iB (Set.Icc 0 t)) :
    (arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate iB t) ^ 2 ≤
      (arrheniusPrefactor ζ1 ζ2 gasR tempK cRate) ^ 2 *
        (t * Dynamics.truncatedL2EnergySq iB t) := by
  rw [arrheniusCapacityLoss_def, mul_pow]
  exact mul_le_mul_of_nonneg_left (ahThroughput_sq_le_mul_truncatedL2EnergySq ht hcont)
    (sq_nonneg _)
/-- **$\mathcal{L}_2$-heuristic bound on Arrhenius capacity loss** via truncated current energy. -/
theorem arrheniusCapacityLoss_le_mul_sqrt_truncatedL2EnergySq {ζ1 : ℝ} (hζ1 : 0 ≤ ζ1)
    (ζ2 gasR tempK cRate : ℝ) {iB : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn iB (Set.Icc 0 t)) :
    arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate iB t ≤
      arrheniusPrefactor ζ1 ζ2 gasR tempK cRate *
        (Real.sqrt t * Real.sqrt (Dynamics.truncatedL2EnergySq iB t)) :=
  mul_le_mul_of_nonneg_left (ahThroughput_le_sqrt_mul_sqrt_truncatedL2EnergySq ht hcont)
    (arrheniusPrefactor_nonneg hζ1 ζ2 gasR tempK cRate)

/-- Remaining battery capacity percentage $\frac{Q - Q_L}{Q} \times 100$. -/
noncomputable def remainingCapacityPct (capQ qL : ℝ) : ℝ := (capQ - qL) / capQ * 100
theorem remainingCapacityPct_def (capQ qL : ℝ) :
    remainingCapacityPct capQ qL = (capQ - qL) / capQ * 100 := rfl
@[simp, grind =] theorem remainingCapacityPct_zero_loss {capQ : ℝ} (hQ : capQ ≠ 0) :
    remainingCapacityPct capQ 0 = 100 := by simp [remainingCapacityPct, hQ]
@[simp, grind =] theorem remainingCapacityPct_full_loss (capQ : ℝ) :
    remainingCapacityPct capQ capQ = 0 := by simp [remainingCapacityPct]
/-- Relative battery capacity loss percentage $\frac{Q_L}{Q} \times 100$. -/
noncomputable def capacityLossPct (capQ qL : ℝ) : ℝ := qL / capQ * 100
theorem capacityLossPct_def (capQ qL : ℝ) : capacityLossPct capQ qL = qL / capQ * 100 := rfl
@[simp, grind =] theorem capacityLossPct_zero_loss (capQ : ℝ) : capacityLossPct capQ 0 = 0 := by
  simp [capacityLossPct]
@[simp, grind =] theorem capacityLossPct_full_loss {capQ : ℝ} (hQ : capQ ≠ 0) :
    capacityLossPct capQ capQ = 100 := by simp [capacityLossPct, hQ]
/-- Partition identity: `remainingCapacityPct` and `capacityLossPct` sum to `100` for $Q \ne 0$. -/
theorem remainingCapacityPct_add_capacityLossPct {capQ : ℝ} (hQ : capQ ≠ 0) (qL : ℝ) :
    remainingCapacityPct capQ qL + capacityLossPct capQ qL = 100 := by
  rw [remainingCapacityPct_def, capacityLossPct_def]; field_simp; ring
/-- `capacityLossPct` is strictly increasing in capacity loss $Q_L$ for $Q > 0$. -/
theorem capacityLossPct_strictMono {capQ : ℝ} (hQ : 0 < capQ) :
    StrictMono (capacityLossPct capQ) := fun _ _ hq ↦ by
  rw [capacityLossPct_def, capacityLossPct_def]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hq hQ) (by norm_num)
/-- `remainingCapacityPct` is strictly decreasing in capacity loss $Q_L$ for $Q > 0$. -/
theorem remainingCapacityPct_strictAnti {capQ : ℝ} (hQ : 0 < capQ) :
    StrictAnti (remainingCapacityPct capQ) := fun _ _ hq ↦ by
  rw [remainingCapacityPct_def, remainingCapacityPct_def]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hQ) (by norm_num)

/-! ### Static resistive load circuit and unified DC-bus power-flow balance -/

/-- Load terminal voltage $v_L = (v_{\mathrm{bus}}^2 - p_L r_L) / v_{\mathrm{bus}}$ for power
$p_L$. -/
noncomputable def loadVoltage (vBus resL pL : ℝ) : ℝ := (vBus ^ 2 - pL * resL) / vBus
theorem loadVoltage_def (vBus resL pL : ℝ) :
    loadVoltage vBus resL pL = (vBus ^ 2 - pL * resL) / vBus := rfl
@[simp, grind =] theorem loadVoltage_zero_power {vBus : ℝ} (hvBus : vBus ≠ 0) (resL : ℝ) :
    loadVoltage vBus resL 0 = vBus := by rw [loadVoltage_def]; field_simp; ring
/-- `loadVoltage` is the zero-open-circuit-voltage specialization of `pcmVoltageSource`. -/
theorem loadVoltage_eq_pcmVoltageSource_zero (vBus resL pL : ℝ) :
    loadVoltage vBus resL pL = pcmVoltageSource vBus resL 0 pL := by
  simp [loadVoltage_def, pcmVoltageSource_def]
/-- Load current $i_L = (v_{\mathrm{bus}} - v_L) / r_L$ drawn from the DC bus. -/
noncomputable def loadCurrent (vBus resL vL : ℝ) : ℝ := (vBus - vL) / resL
theorem loadCurrent_def (vBus resL vL : ℝ) : loadCurrent vBus resL vL = (vBus - vL) / resL := rfl
@[simp, grind =] theorem loadCurrent_self (vBus resL : ℝ) : loadCurrent vBus resL vBus = 0 := by
  simp [loadCurrent]
/-- `loadCurrent` is the zero-open-circuit-voltage specialization of `pcmCurrent`. -/
theorem loadCurrent_eq_pcmCurrent_zero (vBus resL vL : ℝ) :
    loadCurrent vBus resL vL = pcmCurrent vBus resL 0 vL := by
  simp [loadCurrent_def, pcmCurrent_def]
/-- Substituting `loadVoltage` into `loadCurrent` yields $i_L = p_L / v_{\mathrm{bus}}$ whenever
$v_{\mathrm{bus}} \ne 0$ and $r_L \ne 0$. -/
@[simp, grind =] theorem loadCurrent_loadVoltage {vBus resL : ℝ}
    (hvBus : vBus ≠ 0) (hresL : resL ≠ 0) (pL : ℝ) :
    loadCurrent vBus resL (loadVoltage vBus resL pL) = pL / vBus := by
  rw [loadCurrent_eq_pcmCurrent_zero, loadVoltage_eq_pcmVoltageSource_zero]
  exact pcmCurrent_pcmVoltageSource hvBus hresL 0 pL
/-- DC-bus power consumed by the resistive load equals the demanded active power $p_L$. -/
theorem vBus_mul_loadCurrent_loadVoltage {vBus resL : ℝ}
    (hvBus : vBus ≠ 0) (hresL : resL ≠ 0) (pL : ℝ) :
    vBus * loadCurrent vBus resL (loadVoltage vBus resL pL) = pL := by
  rw [loadCurrent_loadVoltage hvBus hresL, mul_div_cancel₀ _ hvBus]
/-- Kirchhoff resistive load power balance ($r_L \ne 0$): load terminal power plus $i_L^2 r_L$
dissipation equals bus power $v_{\mathrm{bus}} i_L$. -/
theorem load_kirchhoff_power_balance {resL : ℝ} (hresL : resL ≠ 0) (vBus vL : ℝ) :
    vL * loadCurrent vBus resL vL + resL * (loadCurrent vBus resL vL) ^ 2 =
      vBus * loadCurrent vBus resL vL := by
  simpa [loadCurrent_eq_pcmCurrent_zero] using pcm_kirchhoff_power_balance hresL vBus 0 vL

/-- Shipboard power-flow balance across $n_g$ generators and $n_b$ batteries over horizon $h$:
$\sum_{i=1}^{n_g} \mathbf{p}_{g,i} + \sum_{j=1}^{n_b} \mathbf{p}_{b,j} - \mathbf{p}_L = 0$. -/
def IsSPSPowerBalanced {nG nB h : ℕ} (pG : Fin nG → EuclideanSpace ℝ (Fin h))
    (pB : Fin nB → EuclideanSpace ℝ (Fin h)) (pL : EuclideanSpace ℝ (Fin h)) : Prop :=
  (∑ i, pG i) + (∑ j, pB j) - pL = 0
theorem isSPSPowerBalanced_def {nG nB h : ℕ} (pG : Fin nG → EuclideanSpace ℝ (Fin h))
    (pB : Fin nB → EuclideanSpace ℝ (Fin h)) (pL : EuclideanSpace ℝ (Fin h)) :
    IsSPSPowerBalanced pG pB pL = ((∑ i, pG i) + (∑ j, pB j) - pL = 0) := rfl
@[simp, grind =] theorem isSPSPowerBalanced_iff {nG nB h : ℕ}
    {pG : Fin nG → EuclideanSpace ℝ (Fin h)} {pB : Fin nB → EuclideanSpace ℝ (Fin h)}
    {pL : EuclideanSpace ℝ (Fin h)} :
    IsSPSPowerBalanced pG pB pL ↔ (∑ i, pG i) + (∑ j, pB j) - pL = 0 := Iff.rfl
/-- Supply-equals-demand vector form of `IsSPSPowerBalanced`. -/
theorem isSPSPowerBalanced_iff_sum_eq {nG nB h : ℕ} {pG : Fin nG → EuclideanSpace ℝ (Fin h)}
    {pB : Fin nB → EuclideanSpace ℝ (Fin h)} {pL : EuclideanSpace ℝ (Fin h)} :
    IsSPSPowerBalanced pG pB pL ↔ (∑ i, pG i) + (∑ j, pB j) = pL := sub_eq_zero
/-- Stepwise horizon characterization of `IsSPSPowerBalanced`. -/
theorem isSPSPowerBalanced_iff_forall_step {nG nB h : ℕ} {pG : Fin nG → EuclideanSpace ℝ (Fin h)}
    {pB : Fin nB → EuclideanSpace ℝ (Fin h)} {pL : EuclideanSpace ℝ (Fin h)} :
    IsSPSPowerBalanced pG pB pL ↔
      ∀ k : Fin h, (∑ i, (pG i).ofLp k) + (∑ j, (pB j).ofLp k) = pL.ofLp k := by
  rw [isSPSPowerBalanced_iff_sum_eq]
  refine ⟨fun hbal k ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin h) ↦ v.ofLp k) hbal,
    fun hstep ↦ ?_⟩
  ext k; simpa using hstep k
/-- **DC-bus Kirchhoff current-balance equivalence** for $v_{\mathrm{bus}} \ne 0$. -/
theorem isSPSPowerBalanced_iff_bus_current_balance {nG nB h : ℕ} {vBus : ℝ} (hvBus : vBus ≠ 0)
    (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h))
    (pL : EuclideanSpace ℝ (Fin h)) : IsSPSPowerBalanced pG pB pL ↔
      ∀ k : Fin h,
        (∑ i, (pG i).ofLp k / vBus) + (∑ j, (pB j).ofLp k / vBus) = pL.ofLp k / vBus := by
  rw [isSPSPowerBalanced_iff_forall_step]
  exact forall_congr' fun _ ↦ by
    rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, div_left_inj₀ hvBus]
/-- End-to-end circuit Kirchhoff current conservation on the unified DC bus at every step. -/
theorem bus_kirchhoff_current_balance_of_isSPSPowerBalanced {nG nB h : ℕ}
    {vBus resL : ℝ} (hvBus : vBus ≠ 0) (hresL : resL ≠ 0)
    {resB : Fin nB → ℝ} (hresB : ∀ j, resB j ≠ 0) (vOc : Fin nB → ℝ)
    {pG : Fin nG → EuclideanSpace ℝ (Fin h)} {pB : Fin nB → EuclideanSpace ℝ (Fin h)}
    {pL : EuclideanSpace ℝ (Fin h)} (hbal : IsSPSPowerBalanced pG pB pL) (k : Fin h) :
    (∑ i, pgmRefCurrent vBus (fun _ ↦ (pG i).ofLp k) 0) +
        (∑ j, pcmCurrent vBus (resB j) (vOc j)
          (pcmVoltageSource vBus (resB j) (vOc j) ((pB j).ofLp k))) =
      loadCurrent vBus resL (loadVoltage vBus resL (pL.ofLp k)) := by
  simp only [pgmRefCurrent_apply, loadCurrent_loadVoltage hvBus hresL]
  have hpcm : (∑ j, pcmCurrent vBus (resB j) (vOc j)
        (pcmVoltageSource vBus (resB j) (vOc j) ((pB j).ofLp k))) =
      ∑ j, (pB j).ofLp k / vBus :=
    Finset.sum_congr rfl fun j _ ↦ pcmCurrent_pcmVoltageSource hvBus (hresB j) (vOc j) _
  rw [hpcm]; exact (isSPSPowerBalanced_iff_bus_current_balance hvBus pG pB pL).mp hbal k

end Papers.arxiv_2407_14917
