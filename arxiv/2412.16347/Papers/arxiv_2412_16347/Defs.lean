module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Dorothea Hinsen,
   "Dissipative energy functionals of passive linear time-varying systems", arXiv:2412.16347,
   https://arxiv.org/abs/2412.16347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Matrix.L2OpNorm
public import PaperLib.Analysis.Sobolev.RealLineLocal
public import PaperLib.Analysis.Convolution.WeightedMollification

/-!
# Core Definitions for Passive Linear Time-Varying Systems

This module defines the core mathematical objects of Riccardo Morandin and Dorothea Hinsen,
*Dissipative energy functionals of passive linear time-varying systems* (`arXiv:2412.16347`):

* Open time intervals `IsOpenInterval` ($\mathbb{T} \subseteq \mathbb{R}$),
* Linear time-varying (LTV) systems `LTVSystem` with coefficients
  $A \in L^1_{\mathrm{loc}}$, $B \in L^2_{\mathrm{loc}}$, $C \in L^2_{\mathrm{loc}}$,
  $D \in L^\infty_{\mathrm{loc}}$ equipped with the spectral norm (`Matrix.Norms.L2Operator`),
* State-input-output solutions `IsStateInputOutputSol`, storage functions `IsStorageFunction`,
  passivity `IsPassive` (Definition 1.1), and quadratic storage functions `quadStorage`,
* Fundamental solution matrices `IsFundamentalMatrix` (§2.1),
* Weakly monotonically increasing / decreasing Hermitian matrix functions
  `IsWeaklyIncreasing`, `IsWeaklyDecreasing` (Definition 2.3),
* Real-valued and Hermitian matrix-valued (locally) absolutely upper semicontinuous functions
  `IsRealAUC`, `IsRealAUCLoc`, `IsMatrixAUC`, `IsMatrixAUCLoc` (Definitions 2.2 and 2.5).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

/-! ### Real normed space structure on rectangular matrices with spectral norm -/

/-- Scoped real `NormedSpace` structure on rectangular complex matrices with the `ℓ²` operator
(spectral) norm, extending scalar restriction from `ℂ`. -/
scoped instance instMatrixL2OpNormedSpaceReal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] : NormedSpace ℝ (Matrix m n ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix m n ℂ)

/-! ### Open time intervals -/

/-- A nonempty open interval `T ⊆ ℝ` (possibly unbounded), representing the time domain `𝕋`. -/
def IsOpenInterval (T : Set ℝ) : Prop :=
  IsOpen T ∧ OrdConnected T ∧ T.Nonempty

theorem isOpenInterval_def (T : Set ℝ) :
    IsOpenInterval T = (IsOpen T ∧ OrdConnected T ∧ T.Nonempty) := by rfl

@[simp]
theorem isOpenInterval_iff {T : Set ℝ} :
    IsOpenInterval T ↔ IsOpen T ∧ OrdConnected T ∧ T.Nonempty := by rfl

theorem IsOpenInterval.isOpen {T : Set ℝ} (hT : IsOpenInterval T) : IsOpen T := hT.1

theorem IsOpenInterval.ordConnected {T : Set ℝ} (hT : IsOpenInterval T) : OrdConnected T := hT.2.1

theorem IsOpenInterval.nonempty {T : Set ℝ} (hT : IsOpenInterval T) : T.Nonempty := hT.2.2

theorem IsOpenInterval.Icc_subset {T : Set ℝ} (hT : IsOpenInterval T) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) : Icc a b ⊆ T :=
  hT.ordConnected.out ha hb

theorem IsOpenInterval.uIcc_subset {T : Set ℝ} (hT : IsOpenInterval T) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) : uIcc a b ⊆ T :=
  hT.ordConnected.uIcc_subset ha hb

theorem IsOpenInterval.mem_nhds {T : Set ℝ} (hT : IsOpenInterval T) {t : ℝ} (ht : t ∈ T) :
    T ∈ 𝓝 t :=
  hT.isOpen.mem_nhds ht

theorem IsOpenInterval.exists_Icc_mem_nhds {T : Set ℝ} (hT : IsOpenInterval T) {t : ℝ}
    (ht : t ∈ T) : ∃ a b : ℝ, a < t ∧ t < b ∧ Icc a b ⊆ T := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT.isOpen t ht
  refine ⟨t - ε / 2, t + ε / 2, by linarith, by linarith, ?_⟩
  intro x hx
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2]

theorem IsOpenInterval.exists_lt_mem {T : Set ℝ} (hT : IsOpenInterval T) {t : ℝ} (ht : t ∈ T) :
    ∃ s ∈ T, s < t := by
  obtain ⟨a, b, hat, htb, hab⟩ := hT.exists_Icc_mem_nhds ht
  exact ⟨a, hab ⟨le_rfl, (hat.trans htb).le⟩, hat⟩

theorem IsOpenInterval.exists_gt_mem {T : Set ℝ} (hT : IsOpenInterval T) {t : ℝ} (ht : t ∈ T) :
    ∃ s ∈ T, t < s := by
  obtain ⟨a, b, hat, htb, hab⟩ := hT.exists_Icc_mem_nhds ht
  exact ⟨b, hab ⟨(hat.trans htb).le, le_rfl⟩, htb⟩

theorem IsOpenInterval.exists_Icc_superset_compact {T : Set ℝ} (hT : IsOpenInterval T)
    {K : Set ℝ} (hK : IsCompact K) (hKT : K ⊆ T) :
    ∃ a b : ℝ, a ∈ T ∧ b ∈ T ∧ a ≤ b ∧ K ⊆ Icc a b := by
  by_cases hne : K.Nonempty
  · obtain ⟨a, haK, ha_min⟩ := hK.exists_isMinOn hne continuousOn_id
    obtain ⟨b, hbK, hb_max⟩ := hK.exists_isMaxOn hne continuousOn_id
    exact ⟨a, b, hKT haK, hKT hbK, ha_min hbK, fun x hx => ⟨ha_min hx, hb_max hx⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨t₀, ht₀⟩ := hT.nonempty
    exact ⟨t₀, t₀, ht₀, ht₀, le_rfl, by simp [hne]⟩

theorem isOpenInterval_univ : IsOpenInterval (univ : Set ℝ) :=
  ⟨isOpen_univ, ordConnected_univ, ⟨0, trivial⟩⟩

theorem isOpenInterval_Ioo {a b : ℝ} (hab : a < b) :
    IsOpenInterval (Ioo a b) :=
  ⟨isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.mpr hab⟩

/-! ### Helper bridges for `MemLpLocReal` -/

theorem memLpLocReal_one_iff_locallyIntegrableOn {E : Type*} [NormedAddCommGroup E]
    {T : Set ℝ} (hT : IsOpen T) {f : ℝ → E} :
    TauCeti.MemLpLocReal 1 T f ↔ LocallyIntegrableOn f T volume := by
  rw [TauCeti.memLpLocReal_iff]
  constructor
  · intro h x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT x hx
    have hK_sub : Metric.closedBall x (ε / 2) ⊆ T := by
      intro y hy
      apply hball
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hy
      linarith
    have hint : IntegrableOn f (Metric.closedBall x (ε / 2)) volume :=
      (memLp_one_iff_integrable.mp (h _ hK_sub (isCompact_closedBall x (ε / 2))))
    refine ⟨Metric.closedBall x (ε / 2), ?_, hint⟩
    exact nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hε))
  · intro h K hKT hK
    exact memLp_one_iff_integrable.mpr (h.integrableOn_compact_subset hKT hK)

theorem memLpLocReal_one_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {T : Set ℝ} (hT : IsOpenInterval T) {f : ℝ → E} (hf : TauCeti.MemLpLocReal 1 T f)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    IntervalIntegrable f volume a b := by
  have hint : IntegrableOn f (uIcc a b) volume :=
    memLp_one_iff_integrable.mp (hf (uIcc a b) (hT.uIcc_subset ha hb) isCompact_uIcc)
  exact hint.intervalIntegrable

/-! ### Linear time-varying systems (Section 1.2) -/

/-- A linear time-varying (LTV) system on an open time interval `T ⊆ ℝ`:
$$\dot x(t) = A(t)x(t) + B(t)u(t), \qquad y(t) = C(t)x(t) + D(t)u(t),$$
with $A \in L^1_{\mathrm{loc}}(T, \mathbb{C}^{n,n})$,
$B \in L^2_{\mathrm{loc}}(T, \mathbb{C}^{n,m})$,
$C \in L^2_{\mathrm{loc}}(T, \mathbb{C}^{m,n})$, and
$D \in L^\infty_{\mathrm{loc}}(T, \mathbb{C}^{m,m})$ (Section 1.2, eq. (1)). -/
structure LTVSystem (n m : ℕ) (T : Set ℝ) where
  /-- State dynamics matrix function `A ∈ L¹_loc(T, ℂ^{n×n})`. -/
  A : ℝ → Matrix (Fin n) (Fin n) ℂ
  /-- Input matrix function `B ∈ L²_loc(T, ℂ^{n×m})`. -/
  B : ℝ → Matrix (Fin n) (Fin m) ℂ
  /-- Output matrix function `C ∈ L²_loc(T, ℂ^{m×n})`. -/
  C : ℝ → Matrix (Fin m) (Fin n) ℂ
  /-- Feedthrough matrix function `D ∈ L∞_loc(T, ℂ^{m×m})`. -/
  D : ℝ → Matrix (Fin m) (Fin m) ℂ
  /-- Local integrability of `A`. -/
  hA : TauCeti.MemLpLocReal 1 T A
  /-- Local `L²`-integrability of `B`. -/
  hB : TauCeti.MemLpLocReal 2 T B
  /-- Local `L²`-integrability of `C`. -/
  hC : TauCeti.MemLpLocReal 2 T C
  /-- Local essential boundedness of `D`. -/
  hD : TauCeti.MemLpLocReal ⊤ T D

/-- A state-input-output solution `(x, u, y)` of the LTV system `sys` on `T`:
`x ∈ W^{1,1}_loc(T, ℂ^n)` (locally absolutely continuous), `u, y ∈ L²_loc(T, ℂ^m)`,
and the state and output equations hold a.e. on `T` (Section 1.2, eq. (1)). -/
def IsStateInputOutputSol {n m : ℕ} {T : Set ℝ} (sys : LTVSystem n m T)
    (x : ℝ → Fin n → ℂ) (u y : ℝ → Fin m → ℂ) : Prop :=
  LocallyAbsolutelyContinuousOn x T ∧
    TauCeti.MemLpLocReal 2 T u ∧
    TauCeti.MemLpLocReal 2 T y ∧
    (∀ᵐ t ∂volume.restrict T, deriv x t = sys.A t *ᵥ x t + sys.B t *ᵥ u t) ∧
    (∀ᵐ t ∂volume.restrict T, y t = sys.C t *ᵥ x t + sys.D t *ᵥ u t)

theorem isStateInputOutputSol_def {n m : ℕ} {T : Set ℝ} (sys : LTVSystem n m T)
    (x : ℝ → Fin n → ℂ) (u y : ℝ → Fin m → ℂ) :
    IsStateInputOutputSol sys x u y =
      (LocallyAbsolutelyContinuousOn x T ∧
        TauCeti.MemLpLocReal 2 T u ∧
        TauCeti.MemLpLocReal 2 T y ∧
        (∀ᵐ t ∂volume.restrict T, deriv x t = sys.A t *ᵥ x t + sys.B t *ᵥ u t) ∧
        (∀ᵐ t ∂volume.restrict T, y t = sys.C t *ᵥ x t + sys.D t *ᵥ u t)) := by rfl

@[simp]
theorem isStateInputOutputSol_iff {n m : ℕ} {T : Set ℝ} {sys : LTVSystem n m T}
    {x : ℝ → Fin n → ℂ} {u y : ℝ → Fin m → ℂ} :
    IsStateInputOutputSol sys x u y ↔
      LocallyAbsolutelyContinuousOn x T ∧
        TauCeti.MemLpLocReal 2 T u ∧
        TauCeti.MemLpLocReal 2 T y ∧
        (∀ᵐ t ∂volume.restrict T, deriv x t = sys.A t *ᵥ x t + sys.B t *ᵥ u t) ∧
        (∀ᵐ t ∂volume.restrict T, y t = sys.C t *ᵥ x t + sys.D t *ᵥ u t) := by rfl

/-- The impedance supply rate `Re(y(t)ᴴ u(t))` at time `t`. -/
def supplyRate {m : ℕ} (u y : ℝ → Fin m → ℂ) (t : ℝ) : ℝ :=
  (star (y t) ⬝ᵥ u t).re

theorem supplyRate_def {m : ℕ} (u y : ℝ → Fin m → ℂ) :
    supplyRate u y = fun t => (star (y t) ⬝ᵥ u t).re := by rfl

@[simp]
theorem supplyRate_apply {m : ℕ} (u y : ℝ → Fin m → ℂ) (t : ℝ) :
    supplyRate u y t = (star (y t) ⬝ᵥ u t).re := by rfl

/-- Storage function for an LTV system (Definition 1.1, eq. (2)):
nonnegative, vanishing at zero state, and satisfying the dissipation inequality along every
state-input-output solution. -/
def IsStorageFunction {n m : ℕ} {T : Set ℝ} (sys : LTVSystem n m T)
    (V : ℝ → (Fin n → ℂ) → ℝ) : Prop :=
  (∀ t ∈ T, ∀ x : Fin n → ℂ, 0 ≤ V t x) ∧
    (∀ t ∈ T, V t 0 = 0) ∧
    ∀ x u y, IsStateInputOutputSol sys x u y →
      ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ →
        V t₁ (x t₁) - V t₀ (x t₀) ≤ ∫ t in t₀..t₁, supplyRate u y t

theorem isStorageFunction_def {n m : ℕ} {T : Set ℝ} (sys : LTVSystem n m T)
    (V : ℝ → (Fin n → ℂ) → ℝ) :
    IsStorageFunction sys V =
      ((∀ t ∈ T, ∀ x : Fin n → ℂ, 0 ≤ V t x) ∧
        (∀ t ∈ T, V t 0 = 0) ∧
        ∀ x u y, IsStateInputOutputSol sys x u y →
          ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ →
            V t₁ (x t₁) - V t₀ (x t₀) ≤ ∫ t in t₀..t₁, supplyRate u y t) := by rfl

@[simp]
theorem isStorageFunction_iff {n m : ℕ} {T : Set ℝ} {sys : LTVSystem n m T}
    {V : ℝ → (Fin n → ℂ) → ℝ} :
    IsStorageFunction sys V ↔
      (∀ t ∈ T, ∀ x : Fin n → ℂ, 0 ≤ V t x) ∧
        (∀ t ∈ T, V t 0 = 0) ∧
        ∀ x u y, IsStateInputOutputSol sys x u y →
          ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ →
            V t₁ (x t₁) - V t₀ (x t₀) ≤ ∫ t in t₀..t₁, supplyRate u y t := by rfl

/-- An LTV system is passive if it admits a storage function (Definition 1.1). -/
def IsPassive {n m : ℕ} {T : Set ℝ} (sys : LTVSystem n m T) : Prop :=
  ∃ V : ℝ → (Fin n → ℂ) → ℝ, IsStorageFunction sys V

theorem isPassive_def {n m : ℕ} {T : Set ℝ} (sys : LTVSystem n m T) :
    IsPassive sys = (∃ V : ℝ → (Fin n → ℂ) → ℝ, IsStorageFunction sys V) := by rfl

@[simp]
theorem isPassive_iff {n m : ℕ} {T : Set ℝ} {sys : LTVSystem n m T} :
    IsPassive sys ↔ ∃ V : ℝ → (Fin n → ℂ) → ℝ, IsStorageFunction sys V := by rfl

/-- State-quadratic functional `V_Q(t, x) = (1/2) Re(xᴴ Q(t) x)` associated to a matrix function
`Q` (eq. (3)). For Hermitian `Q(t)`, `xᴴ Q(t) x` is real. -/
def quadStorage {n : ℕ} (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (x : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (star x ⬝ᵥ Q t *ᵥ x).re

theorem quadStorage_def {n : ℕ} (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) :
    quadStorage Q = fun t x => (1 / 2 : ℝ) * (star x ⬝ᵥ Q t *ᵥ x).re := by rfl

@[simp]
theorem quadStorage_apply {n : ℕ} (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (x : Fin n → ℂ) :
    quadStorage Q t x = (1 / 2 : ℝ) * (star x ⬝ᵥ Q t *ᵥ x).re := by rfl

theorem quadStorage_zero {n : ℕ} (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    quadStorage Q t 0 = 0 := by
  simp [quadStorage_apply]

theorem quadStorage_nonneg {n : ℕ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hQ : (Q t).PosSemidef) (x : Fin n → ℂ) : 0 ≤ quadStorage Q t x := by
  rw [quadStorage_apply]
  exact mul_nonneg (by norm_num) (hQ.re_dotProduct_nonneg x)

/-! ### Fundamental solution matrices (Section 2.1) -/

/-- The fundamental solution matrix `X ∈ W^{1,1}_loc(T, ℂ^{n×n})` of the homogeneous equation
`Ẋ(t) = A(t) X(t)` with initial condition `X(t₀) = I_n` (Section 2.1). -/
def IsFundamentalMatrix {n : ℕ} (T : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (t₀ : ℝ) (X : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  LocallyAbsolutelyContinuousOn X T ∧
    (∀ᵐ t ∂volume.restrict T, deriv X t = A t * X t) ∧
    X t₀ = 1

theorem isFundamentalMatrix_def {n : ℕ} (T : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (t₀ : ℝ) (X : ℝ → Matrix (Fin n) (Fin n) ℂ) :
    IsFundamentalMatrix T A t₀ X =
      (LocallyAbsolutelyContinuousOn X T ∧
        (∀ᵐ t ∂volume.restrict T, deriv X t = A t * X t) ∧
        X t₀ = 1) := by rfl

@[simp]
theorem isFundamentalMatrix_iff {n : ℕ} {T : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {t₀ : ℝ} {X : ℝ → Matrix (Fin n) (Fin n) ℂ} :
    IsFundamentalMatrix T A t₀ X ↔
      LocallyAbsolutelyContinuousOn X T ∧
        (∀ᵐ t ∂volume.restrict T, deriv X t = A t * X t) ∧
        X t₀ = 1 := by rfl

/-! ### Weakly monotone matrix functions and AUC spaces (Section 2.3) -/

/-- A pointwise Hermitian matrix function `Q` on `T` is weakly monotonically increasing if
`Q(t₀) ≤ Q(t₁)` in the Loewner order for all `t₀ ≤ t₁` in `T` (Definition 2.3). -/
def IsWeaklyIncreasing {n : ℕ} (T : Set ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ t ∈ T, (Q t).IsHermitian) ∧ MonotoneOn Q T

theorem isWeaklyIncreasing_def {n : ℕ} (T : Set ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) :
    IsWeaklyIncreasing T Q = ((∀ t ∈ T, (Q t).IsHermitian) ∧ MonotoneOn Q T) := by rfl

@[simp]
theorem isWeaklyIncreasing_iff {n : ℕ} {T : Set ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} :
    IsWeaklyIncreasing T Q ↔ (∀ t ∈ T, (Q t).IsHermitian) ∧ MonotoneOn Q T := by rfl

/-- A pointwise Hermitian matrix function `Q` on `T` is weakly monotonically decreasing if
`Q(t₁) ≤ Q(t₀)` in the Loewner order for all `t₀ ≤ t₁` in `T` (Definition 2.3). -/
def IsWeaklyDecreasing {n : ℕ} (T : Set ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ t ∈ T, (Q t).IsHermitian) ∧ AntitoneOn Q T

theorem isWeaklyDecreasing_def {n : ℕ} (T : Set ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) :
    IsWeaklyDecreasing T Q = ((∀ t ∈ T, (Q t).IsHermitian) ∧ AntitoneOn Q T) := by rfl

@[simp]
theorem isWeaklyDecreasing_iff {n : ℕ} {T : Set ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} :
    IsWeaklyDecreasing T Q ↔ (∀ t ∈ T, (Q t).IsHermitian) ∧ AntitoneOn Q T := by rfl

/-- Real-valued absolutely upper semicontinuous function on `[t₀, t₁]` (Definition 2.2(b);
proved equivalent to (a), (c), and (d) in `AUC.lean`). -/
def IsRealAUC (t₀ t₁ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntegrableOn g (Icc t₀ t₁) volume ∧
    ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → f s - f r ≤ ∫ t in r..s, g t

theorem isRealAUC_def (t₀ t₁ : ℝ) (f : ℝ → ℝ) :
    IsRealAUC t₀ t₁ f =
      (∃ g : ℝ → ℝ, IntegrableOn g (Icc t₀ t₁) volume ∧
        ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → f s - f r ≤ ∫ t in r..s, g t) := by rfl

@[simp]
theorem isRealAUC_iff {t₀ t₁ : ℝ} {f : ℝ → ℝ} :
    IsRealAUC t₀ t₁ f ↔
      ∃ g : ℝ → ℝ, IntegrableOn g (Icc t₀ t₁) volume ∧
        ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → f s - f r ≤ ∫ t in r..s, g t := by rfl

/-- Real-valued locally absolutely upper semicontinuous function on `T` (Definition 2.2). -/
def IsRealAUCLoc (T : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → IsRealAUC t₀ t₁ f

theorem isRealAUCLoc_def (T : Set ℝ) (f : ℝ → ℝ) :
    IsRealAUCLoc T f = (∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → IsRealAUC t₀ t₁ f) := by rfl

@[simp]
theorem isRealAUCLoc_iff {T : Set ℝ} {f : ℝ → ℝ} :
    IsRealAUCLoc T f ↔ ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → IsRealAUC t₀ t₁ f := by rfl

/-- Hermitian matrix-valued absolutely upper semicontinuous function on `[t₀, t₁]`
(Definition 2.5 via Theorem 2.4(iii); proved equivalent to all five conditions in
`AUCMatrix.lean`). -/
def IsMatrixAUC {n : ℕ} (t₀ t₁ : ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ t ∈ Icc t₀ t₁, (Q t).IsHermitian) ∧
    ∃ G : ℝ → Matrix (Fin n) (Fin n) ℂ,
      (∀ t ∈ Icc t₀ t₁, (G t).IsHermitian) ∧
      IntegrableOn G (Icc t₀ t₁) volume ∧
      ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → Q s - Q r ≤ ∫ t in r..s, G t

theorem isMatrixAUC_def {n : ℕ} (t₀ t₁ : ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) :
    IsMatrixAUC t₀ t₁ Q =
      ((∀ t ∈ Icc t₀ t₁, (Q t).IsHermitian) ∧
        ∃ G : ℝ → Matrix (Fin n) (Fin n) ℂ,
          (∀ t ∈ Icc t₀ t₁, (G t).IsHermitian) ∧
          IntegrableOn G (Icc t₀ t₁) volume ∧
          ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → Q s - Q r ≤ ∫ t in r..s, G t) := by rfl

@[simp]
theorem isMatrixAUC_iff {n : ℕ} {t₀ t₁ : ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} :
    IsMatrixAUC t₀ t₁ Q ↔
      (∀ t ∈ Icc t₀ t₁, (Q t).IsHermitian) ∧
        ∃ G : ℝ → Matrix (Fin n) (Fin n) ℂ,
          (∀ t ∈ Icc t₀ t₁, (G t).IsHermitian) ∧
          IntegrableOn G (Icc t₀ t₁) volume ∧
          ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → Q s - Q r ≤ ∫ t in r..s, G t := by rfl

/-- Hermitian matrix-valued locally absolutely upper semicontinuous function on `T`
(Definition 2.5). -/
def IsMatrixAUCLoc {n : ℕ} (T : Set ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ t ∈ T, (Q t).IsHermitian) ∧
    ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → IsMatrixAUC t₀ t₁ Q

theorem isMatrixAUCLoc_def {n : ℕ} (T : Set ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) :
    IsMatrixAUCLoc T Q =
      ((∀ t ∈ T, (Q t).IsHermitian) ∧
        ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → IsMatrixAUC t₀ t₁ Q) := by rfl

@[simp]
theorem isMatrixAUCLoc_iff {n : ℕ} {T : Set ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} :
    IsMatrixAUCLoc T Q ↔
      (∀ t ∈ T, (Q t).IsHermitian) ∧
        ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → IsMatrixAUC t₀ t₁ Q := by rfl

end Papers.arxiv_2412_16347
