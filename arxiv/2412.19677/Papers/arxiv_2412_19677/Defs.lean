module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.SubspaceSensing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Core Definitions for Deep ReLU Network Injectivity Capacity Upper Bounds

Formalizes the mathematical setup, weak and strong injectivity notions, proportional-growth
regimes, injectivity capacity, primal `ℓ₀`-spherical perceptron minimax programs, and random
dual objectives from Mihailo Stojnic, *"Deep ReLU networks -- injectivity capacity upper bounds"*,
`arXiv:2412.19677v1` (Sections 2–5).

## Source Correspondence

- `InjectivityMode`, `fInj`: Equations `(eq:ex1a4a0a4)`, `(eq:ta11a0)`, `(eq:3layta11a0)`.
- `IsProportionalRegime`, `relExpansion`: Equations `(eq:ex15)` and `(eq:ex15a0)`.
- `IsTypicallyInjective`, `IsTypicallyWeaklyInjective`, `IsTypicallyInjectiveByMode`,
  `IsInjectivelyAdmissible`, `IsMinimallyInjectivelyAdmissible`, `injectivityCapacity`:
  Equations `(eq:ex1a3)`, `(eq:ex1a3a0)`, and Section 3 (L1112).
- `phiRp2`, `fRp2`, `fRp2Ball`, `phiRp3`, `fRp3`, `fRp3Ball`, `phiRpMulti`, `fRpMulti`:
  Equations `(eq:ex3)`, `(eq:ta11)`, `(eq:3layex3)`, `(eq:3layta11)`, and Section 3.2.
- `GaussianDual2`, `phiRd2`, `fRd2`, `fRd2Ball`, `phi0_2`, `phi0TwoBall`,
  `GaussianDual3`, `phiRd3`, `fRd3`, `fRd3Ball`, `phi0Three`, `phi0ThreeBall`:
  Equations `(eq:ta16)` and `(eq:3layta16)` (along with operator-norm ball regularizations).
- `fRdLifted2AtR`, `fRdLifted2`, `phiBar0_2`, `fRdLifted2AtRBall`, `liftedDualPot2`,
  `phiBar0TwoScaledBall`, `phiRd2Unscaled`: Equation `(eq:plta16)` and `(eq:plhrd5)`–`(eq:plhrd6)`.
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2412_19677

/-- Weak versus strong injectivity modes from `(eq:ex1a4a0a4)`. -/
public inductive InjectivityMode : Type
  | weak
  | strong
  deriving DecidableEq, Repr

public section

/-- Active-support threshold `n` (weak mode) or `2n` (strong mode) in `(eq:ex1a4a0a4)`. -/
def InjectivityMode.threshold : InjectivityMode → ℕ → ℕ
  | .weak, n => n
  | .strong, n => 2 * n

@[simp]
theorem InjectivityMode.threshold_weak (n : ℕ) : InjectivityMode.weak.threshold n = n := by
  unfold InjectivityMode.threshold; rfl

@[simp]
theorem InjectivityMode.threshold_strong (n : ℕ) : InjectivityMode.strong.threshold n = 2 * n := by
  unfold InjectivityMode.threshold; rfl

/-- Active-support excess function `f_inj(t) = ‖max(t, 0)‖₀ - k n` (`k = 1` for weak, `k = 2`
for strong) from `(eq:ex1a4a0a4)`. -/
noncomputable def fInj (mode : InjectivityMode) (n : ℕ) {m : ℕ} (t : Fin m → ℝ) : ℝ :=
  (activeSupportCard t : ℝ) - (mode.threshold n : ℝ)

theorem fInj_def (mode : InjectivityMode) (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    fInj mode n t = (activeSupportCard t : ℝ) - (mode.threshold n : ℝ) := by
  unfold fInj; rfl

@[simp]
theorem fInj_weak (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    fInj .weak n t = (activeSupportCard t : ℝ) - (n : ℝ) := by
  rw [fInj_def, InjectivityMode.threshold_weak]

@[simp]
theorem fInj_strong (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    fInj .strong n t = (activeSupportCard t : ℝ) - (2 * n : ℕ) := by
  rw [fInj_def, InjectivityMode.threshold_strong]

@[simp]
theorem fInj_lt_zero_iff (mode : InjectivityMode) (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    fInj mode n t < 0 ↔ activeSupportCard t < mode.threshold n := by
  rw [fInj_def, sub_lt_zero, Nat.cast_lt]

/-- Euclidean `ℓ₂` norm `‖v‖₂ = √(∑ i, v i ^ 2)` on `Fin d → ℝ`. -/
noncomputable def euclNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  √(∑ i : Fin d, v i ^ 2)

theorem euclNorm_def {d : ℕ} (v : Fin d → ℝ) :
    euclNorm v = √(∑ i : Fin d, v i ^ 2) := by
  unfold euclNorm; rfl

@[simp]
theorem euclNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ euclNorm v := by
  rw [euclNorm_def]; exact Real.sqrt_nonneg _

@[simp]
theorem euclNorm_sq {d : ℕ} (v : Fin d → ℝ) : euclNorm v ^ 2 = ∑ i : Fin d, v i ^ 2 := by
  rw [euclNorm_def]; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem euclNorm_zero (d : ℕ) : euclNorm (0 : Fin d → ℝ) = 0 := by
  simp [euclNorm_def]

theorem euclNorm_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) : euclNorm v = 0 ↔ v = 0 := by
  rw [euclNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [funext_iff]

theorem euclNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    euclNorm (c • v) = |c| * euclNorm v := by
  rw [euclNorm_def, euclNorm_def, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem euclNorm_eq_norm_toLp {d : ℕ} (v : Fin d → ℝ) :
    euclNorm v = ‖WithLp.toLp 2 v‖ := by
  rw [euclNorm_def, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Proportional high-dimensional growth regime `m_0 = n` and `m_i / n → α_i` from `(eq:ex15)`. -/
def IsProportionalRegime {L : ℕ} (m : ℕ → Fin (L + 1) → ℕ) (α : Fin (L + 1) → ℝ) : Prop :=
  (∀ n, m n 0 = n) ∧ α 0 = 1 ∧
    ∀ i : Fin (L + 1), Tendsto (fun n ↦ (m n i : ℝ) / (n : ℝ)) atTop (nhds (α i))

theorem isProportionalRegime_iff {L : ℕ} (m : ℕ → Fin (L + 1) → ℕ) (α : Fin (L + 1) → ℝ) :
    IsProportionalRegime m α ↔
      (∀ n, m n 0 = n) ∧ α 0 = 1 ∧
        ∀ i : Fin (L + 1), Tendsto (fun n ↦ (m n i : ℝ) / (n : ℝ)) atTop (nhds (α i)) := by
  unfold IsProportionalRegime; rfl

/-- Relative layer-wise expansion ratio `ζ_i = α_i / α_{i-1}` from `(eq:ex15a0)`. -/
noncomputable def relExpansion {L : ℕ} (α : Fin (L + 1) → ℝ) (i : Fin L) : ℝ :=
  α i.succ / α i.castSucc

theorem relExpansion_def {L : ℕ} (α : Fin (L + 1) → ℝ) (i : Fin L) :
    relExpansion α i = α i.succ / α i.castSucc := by
  unfold relExpansion; rfl

/-- Typical global (strong) injectivity of an `L`-layer Gaussian ReLU network: the probability
that `reluNet (m n) W` is globally injective tends to `1` as `n → ∞`, as in `(eq:ex1a3)` and
Section 3 (L1111). -/
noncomputable def IsTypicallyInjective {L : ℕ} (m : ℕ → Fin (L + 1) → ℕ) : Prop :=
  Tendsto
    (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
      {W | Function.Injective (reluNet (m n) W)})
    atTop (nhds 1)

theorem isTypicallyInjective_iff {L : ℕ} (m : ℕ → Fin (L + 1) → ℕ) :
    IsTypicallyInjective m ↔
      Tendsto
        (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
          {W | Function.Injective (reluNet (m n) W)})
        atTop (nhds 1) := by
  unfold IsTypicallyInjective; rfl

/-- Typical weak (fixed-generative-input) injectivity of an `L`-layer Gaussian ReLU network: for
every input family `xBar`, the probability that `xBar n` is the unique preimage of
`reluNet (m n) W (xBar n)` tends to `1` as `n → ∞`, as in Section 3 (L1112). -/
noncomputable def IsTypicallyWeaklyInjective {L : ℕ} (m : ℕ → Fin (L + 1) → ℕ) : Prop :=
  ∀ xBar : (n : ℕ) → Fin (m n 0) → ℝ,
    Tendsto
      (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
        {W | ∀ x, reluNet (m n) W x = reluNet (m n) W (xBar n) → x = xBar n})
      atTop (nhds 1)

theorem isTypicallyWeaklyInjective_iff {L : ℕ} (m : ℕ → Fin (L + 1) → ℕ) :
    IsTypicallyWeaklyInjective m ↔
      ∀ xBar : (n : ℕ) → Fin (m n 0) → ℝ,
        Tendsto
          (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
            {W | ∀ x, reluNet (m n) W x = reluNet (m n) W (xBar n) → x = xBar n})
          atTop (nhds 1) := by
  unfold IsTypicallyWeaklyInjective; rfl

/-- Mode-indexed typical injectivity (`IsTypicallyWeaklyInjective` for `.weak`,
`IsTypicallyInjective` for `.strong`), matching the mode dispatch in Theorem 1 (`(eq:ta17)`),
Theorem 2 (`(eq:3layta17)`), and Theorem 3 (`(eq:plta17)`). -/
noncomputable def IsTypicallyInjectiveByMode (mode : InjectivityMode) {L : ℕ}
    (m : ℕ → Fin (L + 1) → ℕ) : Prop :=
  match mode with
  | .weak => IsTypicallyWeaklyInjective m
  | .strong => IsTypicallyInjective m

theorem isTypicallyInjectiveByMode_def (mode : InjectivityMode) {L : ℕ}
    (m : ℕ → Fin (L + 1) → ℕ) :
    IsTypicallyInjectiveByMode mode m ↔
      match mode with
      | .weak => IsTypicallyWeaklyInjective m
      | .strong => IsTypicallyInjective m := by
  unfold IsTypicallyInjectiveByMode; rfl

@[simp]
theorem isTypicallyInjectiveByMode_weak {L : ℕ} (m : ℕ → Fin (L + 1) → ℕ) :
    IsTypicallyInjectiveByMode .weak m ↔ IsTypicallyWeaklyInjective m := by
  unfold IsTypicallyInjectiveByMode; rfl

@[simp]
theorem isTypicallyInjectiveByMode_strong {L : ℕ} (m : ℕ → Fin (L + 1) → ℕ) :
    IsTypicallyInjectiveByMode .strong m ↔ IsTypicallyInjective m := by
  unfold IsTypicallyInjectiveByMode; rfl

/-- Prefix expansion profile `(1, α_1, …, α_{k+1}) : Fin (k + 2) → ℝ` of the `(k + 1)`-layer
subnetwork `𝒩_{1:(k+1)}`. -/
def prefixProfile {L : ℕ} (α : Fin L → ℝ) (k : Fin L) : Fin (k.val + 2) → ℝ :=
  Fin.cons 1 fun i : Fin (k.val + 1) ↦
    α ⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) k.isLt⟩

theorem prefixProfile_def {L : ℕ} (α : Fin L → ℝ) (k : Fin L) :
    prefixProfile α k = Fin.cons 1 fun i : Fin (k.val + 1) ↦
      α ⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) k.isLt⟩ := by
  unfold prefixProfile; rfl

@[simp]
theorem prefixProfile_zero {L : ℕ} (α : Fin L → ℝ) (k : Fin L) :
    prefixProfile α k 0 = 1 := by
  unfold prefixProfile; rfl

@[simp]
theorem prefixProfile_succ {L : ℕ} (α : Fin L → ℝ) (k : Fin L) (i : Fin (k.val + 1)) :
    prefixProfile α k i.succ =
      α ⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) k.isLt⟩ := by
  unfold prefixProfile; simp

/-- An expansion sequence `(α_1, …, α_L)` is injectively admissible if every prefix subnetwork
admits a proportional dimension sequence that is typically injective (Section 2, L950). -/
noncomputable def IsInjectivelyAdmissible {L : ℕ} (α : Fin L → ℝ) : Prop :=
  ∀ k : Fin L, ∃ m : ℕ → Fin (k.val + 2) → ℕ,
    IsProportionalRegime m (prefixProfile α k) ∧ IsTypicallyInjective m

theorem isInjectivelyAdmissible_iff {L : ℕ} (α : Fin L → ℝ) :
    IsInjectivelyAdmissible α ↔
      ∀ k : Fin L, ∃ m : ℕ → Fin (k.val + 2) → ℕ,
        IsProportionalRegime m (prefixProfile α k) ∧ IsTypicallyInjective m := by
  unfold IsInjectivelyAdmissible; rfl

/-- Injectivity capacity `α_{ReLU}^{(inj)}(α_1, …, α_{l-1})` from `(eq:ex1a3)`: the infimum of
final-layer expansion ratios `α_l > 0` admitting a typically injective proportional architecture
with prefix profile `Fin.cons 1 αPrev`. -/
noncomputable def injectivityCapacity {L : ℕ} (αPrev : Fin L → ℝ) : ℝ :=
  sInf {αL : ℝ | 0 < αL ∧ ∃ m : ℕ → Fin (L + 2) → ℕ,
    IsProportionalRegime m (Fin.snoc (Fin.cons 1 αPrev) αL) ∧ IsTypicallyInjective m}

theorem injectivityCapacity_def {L : ℕ} (αPrev : Fin L → ℝ) :
    injectivityCapacity αPrev =
      sInf {αL : ℝ | 0 < αL ∧ ∃ m : ℕ → Fin (L + 2) → ℕ,
        IsProportionalRegime m (Fin.snoc (Fin.cons 1 αPrev) αL) ∧ IsTypicallyInjective m} := by
  unfold injectivityCapacity; rfl

/-- Minimally injectively admissible expansion sequence `α_i = α_{ReLU}^{(inj)}(α_1, …, α_{i-1})`
from `(eq:ex1a3a0)`. -/
noncomputable def IsMinimallyInjectivelyAdmissible {L : ℕ} (α : Fin L → ℝ) : Prop :=
  IsInjectivelyAdmissible α ∧
    ∀ k : Fin L, α k = injectivityCapacity fun j : Fin k.val ↦
      α ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩

theorem isMinimallyInjectivelyAdmissible_iff {L : ℕ} (α : Fin L → ℝ) :
    IsMinimallyInjectivelyAdmissible α ↔
      IsInjectivelyAdmissible α ∧
        ∀ k : Fin L, α k = injectivityCapacity fun j : Fin k.val ↦
          α ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ := by
  unfold IsMinimallyInjectivelyAdmissible; rfl

/-- Bilinear Lagrangian objective for the 2-layer `ℓ₀`-spherical perceptron in `(eq:ta11)`. -/
noncomputable def phiRp2 {n m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) : ℝ :=
  (∑ i : Fin m₁, y₁ i * (A₁.mulVec x i - z i)) +
    (∑ j : Fin m₂, y₂ j * (A₂.mulVec (reluVec z) j - t j))

theorem phiRp2_def {n m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) :
    phiRp2 A₁ A₂ x z t y₁ y₂ =
      (∑ i : Fin m₁, y₁ i * (A₁.mulVec x i - z i)) +
        (∑ j : Fin m₂, y₂ j * (A₂.mulVec (reluVec z) j - t j)) := by
  unfold phiRp2; rfl

/-- Primal random-feasibility minimax value `f_{rp}(𝒜_{1:2})` from `(eq:ta11)`. -/
noncomputable def fRp2 (mode : InjectivityMode) {n m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ fInj mode n t < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧
        w = phiRp2 A₁ A₂ x z t y₁ y₂}}

/-- Trilinear Lagrangian objective for the 3-layer `ℓ₀`-spherical perceptron in `(eq:3layta11)`. -/
noncomputable def phiRp3 {n m₁ m₂ m₃ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ)
    (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ) : ℝ :=
  (∑ i : Fin m₁, y₁ i * (A₁.mulVec x i - z i)) +
    (∑ j : Fin m₂, y₂ j * (A₂.mulVec (reluVec z) j - t j)) +
    (∑ k : Fin m₃, y₃ k * (A₃.mulVec (reluVec t) k - t₁ k))

theorem phiRp3_def {n m₁ m₂ m₃ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ)
    (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ) :
    phiRp3 A₁ A₂ A₃ x z t t₁ y₁ y₂ y₃ =
      (∑ i : Fin m₁, y₁ i * (A₁.mulVec x i - z i)) +
        (∑ j : Fin m₂, y₂ j * (A₂.mulVec (reluVec z) j - t j)) +
        (∑ k : Fin m₃, y₃ k * (A₃.mulVec (reluVec t) k - t₁ k)) := by
  unfold phiRp3; rfl

/-- Primal random-feasibility minimax value `f_{rp}(𝒜_{1:3})` from `(eq:3layta11)`. -/
noncomputable def fRp3 (mode : InjectivityMode) {n m₁ m₂ m₃ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
      euclNorm x = 1 ∧ fInj mode n t₁ < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧ euclNorm y₃ = (n : ℝ)⁻¹ ∧
        w = phiRp3 A₁ A₂ A₃ x z t t₁ y₁ y₂ y₃}}

/-- General `L`-layer Lagrangian objective `ϕ_{rp}^{(L)}` extending `(eq:ta11)` and
`(eq:3layta11)` to arbitrary depth `L`. -/
noncomputable def phiRpMulti {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (s : (j : Fin (L + 1)) → Fin (dims j) → ℝ)
    (y : (l : Fin L) → Fin (dims l.succ) → ℝ) : ℝ :=
  ∑ l : Fin L, ∑ i : Fin (dims l.succ),
    y l i * ((W l).mulVec (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) i -
      s l.succ i)

/-- General `L`-layer primal random-feasibility minimax value `f_{rp}(𝒜_{1:L})`. -/
noncomputable def fRpMulti (mode : InjectivityMode) {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) : ℝ :=
  (√(dims 0 : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ s : (j : Fin (L + 1)) → Fin (dims j) → ℝ,
      euclNorm (s 0) = 1 ∧ fInj mode (dims 0) (s (Fin.last L)) < 0 ∧
      v = sSup {w : ℝ | ∃ y : (l : Fin L) → Fin (dims l.succ) → ℝ,
        (∀ l : Fin L, euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
        w = phiRpMulti dims W s y}}

/-- 2-layer Gaussian dual tuple `𝒢_{(2)} = (g^{(1)}, g^{(2)}, h^{(1)}, h^{(2)})` in `(eq:ta16)`. -/
abbrev GaussianDual2 (m₀ m₁ m₂ : ℕ) :=
  (Fin m₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₀ → ℝ) × (Fin m₁ → ℝ)

/-- Standard i.i.d. normal product measure on `GaussianDual2 m₀ m₁ m₂`. -/
noncomputable def gaussianDual2Measure (m₀ m₁ m₂ : ℕ) : Measure (GaussianDual2 m₀ m₁ m₂) :=
  (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
    ((Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1).prod
      ((Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1)))

theorem gaussianDual2Measure_def (m₀ m₁ m₂ : ℕ) :
    gaussianDual2Measure m₀ m₁ m₂ =
      (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
        ((Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1).prod
          ((Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1))) := by
  unfold gaussianDual2Measure; rfl

instance isProbabilityMeasure_gaussianDual2Measure (m₀ m₁ m₂ : ℕ) :
    IsProbabilityMeasure (gaussianDual2Measure m₀ m₁ m₂) := by
  unfold gaussianDual2Measure
  infer_instance

/-- 2-layer random dual objective `ϕ(x, z, t, y_{(1)}, y_{(2)})` from `(eq:ta16)`. -/
noncomputable def phiRd2 {m₀ m₁ m₂ : ℕ} (G : GaussianDual2 m₀ m₁ m₂)
    (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) : ℝ :=
  (∑ i : Fin m₁, y₁ i * G.1 i) + (∑ a : Fin m₀, x a * G.2.2.1 a) +
    euclNorm (reluVec z) * (∑ j : Fin m₂, y₂ j * G.2.1 j) +
    (√(m₀ : ℝ))⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) -
    (∑ i : Fin m₁, y₁ i * z i) - (∑ j : Fin m₂, y₂ j * t j)

theorem phiRd2_def {m₀ m₁ m₂ : ℕ} (G : GaussianDual2 m₀ m₁ m₂)
    (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) :
    phiRd2 G x z t y₁ y₂ =
      (∑ i : Fin m₁, y₁ i * G.1 i) + (∑ a : Fin m₀, x a * G.2.2.1 a) +
        euclNorm (reluVec z) * (∑ j : Fin m₂, y₂ j * G.2.1 j) +
        (√(m₀ : ℝ))⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) -
        (∑ i : Fin m₁, y₁ i * z i) - (∑ j : Fin m₂, y₂ j * t j) := by
  unfold phiRd2; rfl

/-- 2-layer random dual minimax value `f_{rd}(𝒢_{(2)})` from `(eq:ta16)`. -/
noncomputable def fRd2 (mode : InjectivityMode) {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) : ℝ :=
  (√(m₀ : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ fInj mode m₀ t < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧
        w = phiRd2 G x z t y₁ y₂}}

/-- Asymptotic expected 2-layer random dual value `ϕ₀ = lim_{n → ∞} 𝔼[f_{rd}(𝒢_{(2)})]`
from `(eq:ta16)`. -/
noncomputable def phi0_2 (mode : InjectivityMode) (m : ℕ → Fin 3 → ℕ) : ℝ :=
  limUnder atTop fun n : ℕ ↦
    ∫ G, fRd2 mode G ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2))

/-- 3-layer Gaussian dual tuple
`𝒢_{(3)} = (g^{(1)}, g^{(2)}, g^{(3)}, h^{(1)}, h^{(2)}, h^{(3)})` from `(eq:3layta16)`. -/
abbrev GaussianDual3 (m₀ m₁ m₂ m₃ : ℕ) :=
  (Fin m₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₃ → ℝ) ×
    (Fin m₀ → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ)

/-- Standard i.i.d. normal product measure on `GaussianDual3 m₀ m₁ m₂ m₃`. -/
noncomputable def gaussianDual3Measure (m₀ m₁ m₂ m₃ : ℕ) : Measure (GaussianDual3 m₀ m₁ m₂ m₃) :=
  (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
    ((Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1).prod
      ((Measure.pi fun _ : Fin m₃ ↦ gaussianReal 0 1).prod
        ((Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1).prod
          ((Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1)))))

theorem gaussianDual3Measure_def (m₀ m₁ m₂ m₃ : ℕ) :
    gaussianDual3Measure m₀ m₁ m₂ m₃ =
      (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
        ((Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1).prod
          ((Measure.pi fun _ : Fin m₃ ↦ gaussianReal 0 1).prod
            ((Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1).prod
              ((Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
                (Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1))))) := by
  unfold gaussianDual3Measure; rfl

instance isProbabilityMeasure_gaussianDual3Measure (m₀ m₁ m₂ m₃ : ℕ) :
    IsProbabilityMeasure (gaussianDual3Measure m₀ m₁ m₂ m₃) := by
  unfold gaussianDual3Measure
  infer_instance

/-- 3-layer random dual objective `ϕ_{rd}^{(3)}` from `(eq:3layta16)`. -/
noncomputable def phiRd3 {m₀ m₁ m₂ m₃ : ℕ} (G : GaussianDual3 m₀ m₁ m₂ m₃)
    (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ) : ℝ :=
  (∑ i : Fin m₁, y₁ i * G.1 i) + (∑ a : Fin m₀, x a * G.2.2.2.1 a) +
    euclNorm (reluVec z) * (∑ j : Fin m₂, y₂ j * G.2.1 j) +
    (√(m₀ : ℝ))⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2.2.1 i) +
    euclNorm (reluVec t) * (∑ k : Fin m₃, y₃ k * G.2.2.1 k) +
    (m₀ : ℝ)⁻¹ * (∑ j : Fin m₂, relu (t j) * G.2.2.2.2.2 j) -
    (∑ i : Fin m₁, y₁ i * z i) - (∑ j : Fin m₂, y₂ j * t j) - (∑ k : Fin m₃, y₃ k * t₁ k)

theorem phiRd3_def {m₀ m₁ m₂ m₃ : ℕ} (G : GaussianDual3 m₀ m₁ m₂ m₃)
    (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ) :
    phiRd3 G x z t t₁ y₁ y₂ y₃ =
      (∑ i : Fin m₁, y₁ i * G.1 i) + (∑ a : Fin m₀, x a * G.2.2.2.1 a) +
        euclNorm (reluVec z) * (∑ j : Fin m₂, y₂ j * G.2.1 j) +
        (√(m₀ : ℝ))⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2.2.1 i) +
        euclNorm (reluVec t) * (∑ k : Fin m₃, y₃ k * G.2.2.1 k) +
        (m₀ : ℝ)⁻¹ * (∑ j : Fin m₂, relu (t j) * G.2.2.2.2.2 j) -
        (∑ i : Fin m₁, y₁ i * z i) - (∑ j : Fin m₂, y₂ j * t j) -
        (∑ k : Fin m₃, y₃ k * t₁ k) := by
  unfold phiRd3; rfl

/-- 3-layer random dual minimax value `f_{rd}(𝒢_{(3)})` from `(eq:3layta16)`. -/
noncomputable def fRd3 (mode : InjectivityMode) {m₀ m₁ m₂ m₃ : ℕ}
    (G : GaussianDual3 m₀ m₁ m₂ m₃) : ℝ :=
  (√(m₀ : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
      euclNorm x = 1 ∧ fInj mode m₀ t₁ < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ euclNorm y₃ = (m₀ : ℝ)⁻¹ ∧
        w = phiRd3 G x z t t₁ y₁ y₂ y₃}}

/-- Asymptotic expected 3-layer random dual value `ϕ₀ = lim_{n → ∞} 𝔼[f_{rd}(𝒢_{(3)})]`
from `(eq:3layta16)`. -/
noncomputable def phi0Three (mode : InjectivityMode) (m : ℕ → Fin 4 → ℕ) : ℝ :=
  limUnder atTop fun n : ℕ ↦
    ∫ G, fRd3 mode G ∂(gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3))

/-- Fixed-`r` 2-layer partially lifted random dual objective `f̄_{rd}(𝒢_{(2)}; r)` in
`(eq:plta16)`. -/
noncomputable def fRdLifted2AtR (mode : InjectivityMode) {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) (r : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
    euclNorm x = 1 ∧ euclNorm (reluVec z) = r ∧ fInj mode m₀ t < 0 ∧
    v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧
      w = phiRd2 G x z t y₁ y₂}}

/-- Unconstrained 2-layer partially lifted random dual objective `f̄_{rd}(𝒢_{(2)})` from
`(eq:plta16)`. -/
noncomputable def fRdLifted2 (mode : InjectivityMode) {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) : ℝ :=
  sInf {v : ℝ | ∃ (r : ℝ) (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
    0 < r ∧ euclNorm x = 1 ∧ euclNorm (reluVec z) = r ∧ fInj mode m₀ t < 0 ∧
    v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧
      w = phiRd2 G x z t y₁ y₂}}

/-- Partially lifted random dual asymptotic potential `φ̄₀(c₃)` from `(eq:plta16)` (evaluated
at the fixed-`r` random dual `f̄_{rd}(𝒢_{(2)}; r)` matching the variance gap `(1 + r² / n)`). -/
noncomputable def phiBar0_2 (mode : InjectivityMode) (m : ℕ → Fin 3 → ℕ) (c₃ : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ r : ℝ, 0 < r ∧
    val = limUnder atTop fun n : ℕ ↦
      (√(n : ℝ))⁻¹ * (c₃ / 2 + c₃ / (2 * (n : ℝ)) * r ^ 2 -
        c₃⁻¹ * Real.log (∫ G, Real.exp (-c₃ * fRdLifted2AtR mode G r)
          ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2))))}

/-- Literal unscaled `(eq:plta16)` objective omitting the `1 / √n` prefactor on
`max(z, 0)ᵀ h⁽²⁾` (see `README.md`, `## Formalization Notes`). -/
noncomputable def phiRd2Unscaled {m₀ m₁ m₂ : ℕ} (G : GaussianDual2 m₀ m₁ m₂)
    (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) : ℝ :=
  (∑ i : Fin m₁, y₁ i * G.1 i) + (∑ a : Fin m₀, x a * G.2.2.1 a) +
    euclNorm (reluVec z) * (∑ j : Fin m₂, y₂ j * G.2.1 j) +
    (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) -
    (∑ i : Fin m₁, y₁ i * z i) - (∑ j : Fin m₂, y₂ j * t j)

/-- Operator-norm ball-regularized 2-layer primal minimax value `f_{rp}^{ball}(𝒜_{1:2})`
restricting `‖z‖₂ ≤ R₁ √n` and `‖t‖₂ ≤ R₂ n` (see `README.md`, `## Formalization Notes`). -/
noncomputable def fRp2Ball (mode : InjectivityMode) (R₁ R₂ : ℝ) {n m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(n : ℝ) ∧ euclNorm t ≤ R₂ * (n : ℝ) ∧
      fInj mode n t < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧
        w = phiRp2 A₁ A₂ x z t y₁ y₂}}

/-- Operator-norm ball-regularized 2-layer random dual minimax value `f_{rd}^{ball}(𝒢_{(2)})`
restricting `‖z‖₂ ≤ R₁ √m₀` and `‖t‖₂ ≤ R₂ m₀` so the outer infimum is bounded below and
Lipschitz-concentrated on Gaussian space (see `README.md`, `## Formalization Notes`). -/
noncomputable def fRd2Ball (mode : InjectivityMode) (R₁ R₂ : ℝ) {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) : ℝ :=
  (√(m₀ : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
      fInj mode m₀ t < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧
        w = phiRd2 G x z t y₁ y₂}}

/-- Asymptotic expected ball-regularized 2-layer random dual value
`ϕ₀^{ball} = lim_{n → ∞} 𝔼[f_{rd}^{ball}(𝒢_{(2)})]`. -/
noncomputable def phi0TwoBall (mode : InjectivityMode) (R₁ R₂ : ℝ) (m : ℕ → Fin 3 → ℕ) : ℝ :=
  limUnder atTop fun n : ℕ ↦
    ∫ G, fRd2Ball mode R₁ R₂ G ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2))

/-- Operator-norm ball-regularized 3-layer primal minimax value `f_{rp}^{ball}(𝒜_{1:3})`
restricting `‖z‖₂ ≤ R₁ √n`, `‖t‖₂ ≤ R₂ n`, and `‖t₁‖₂ ≤ R₃ n √n`. -/
noncomputable def fRp3Ball (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ) {n m₁ m₂ m₃ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(n : ℝ) ∧ euclNorm t ≤ R₂ * (n : ℝ) ∧
      euclNorm t₁ ≤ R₃ * (n : ℝ) * √(n : ℝ) ∧ fInj mode n t₁ < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧ euclNorm y₃ = (n : ℝ)⁻¹ ∧
        w = phiRp3 A₁ A₂ A₃ x z t t₁ y₁ y₂ y₃}}

/-- Operator-norm ball-regularized 3-layer random dual minimax value `f_{rd}^{ball}(𝒢_{(3)})`. -/
noncomputable def fRd3Ball (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ) {m₀ m₁ m₂ m₃ : ℕ}
    (G : GaussianDual3 m₀ m₁ m₂ m₃) : ℝ :=
  (√(m₀ : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
      euclNorm t₁ ≤ R₃ * (m₀ : ℝ) * √(m₀ : ℝ) ∧ fInj mode m₀ t₁ < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ euclNorm y₃ = (m₀ : ℝ)⁻¹ ∧
        w = phiRd3 G x z t t₁ y₁ y₂ y₃}}

/-- Asymptotic expected ball-regularized 3-layer random dual value
`ϕ₀^{ball} = lim_{n → ∞} 𝔼[f_{rd}^{ball}(𝒢_{(3)})]`. -/
noncomputable def phi0ThreeBall (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ)
    (m : ℕ → Fin 4 → ℕ) : ℝ :=
  limUnder atTop fun n : ℕ ↦
    ∫ G, fRd3Ball mode R₁ R₂ R₃ G ∂(gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3))

/-- Ball-regularized 2-layer partially lifted random dual objective `f̄_{rd}^{ball}(𝒢_{(2)}; R)`
at unscaled active radius `‖max(z, 0)‖₂ = R` with `‖z‖₂ ≤ R₁ √m₀` and `‖t‖₂ ≤ R₂ m₀`. -/
noncomputable def fRdLifted2AtRBall (mode : InjectivityMode) (R₁ R₂ : ℝ) {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) (R : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
    euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
    euclNorm (reluVec z) = R ∧ fInj mode m₀ t < 0 ∧
    v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧
      w = phiRd2 G x z t y₁ y₂}}

/-- Finite-`n` partially lifted dual potential under the proportional scaling `c₃ ↦ c₃ √n`,
`r ↦ r √n` of `(eq:plta16)` and Section 4.1 (L2201–2207). -/
noncomputable def liftedDualPot2 (mode : InjectivityMode) (R₁ R₂ c₃ r : ℝ)
    (m : ℕ → Fin 3 → ℕ) (n : ℕ) : ℝ :=
  c₃ / 2 + c₃ / 2 * r ^ 2 -
    (c₃ * (n : ℝ))⁻¹ *
      Real.log (∫ G, Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
        ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2)))

/-- Asymptotic partially lifted random dual potential `φ̄₀(c₃)` under proportional scaling
`c₃ ↦ c₃ √n`, `r ↦ r √n` over normalized radii `0 < r ≤ R₁` (`(eq:plta16)`, `(eq:plhrd6)`). -/
noncomputable def phiBar0TwoScaledBall (mode : InjectivityMode) (R₁ R₂ : ℝ)
    (m : ℕ → Fin 3 → ℕ) (c₃ : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ r : ℝ, 0 < r ∧ r ≤ R₁ ∧
    val = limUnder atTop (liftedDualPot2 mode R₁ R₂ c₃ r m)}

theorem fRp2Ball_def (mode : InjectivityMode) (R₁ R₂ : ℝ) {n m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ) :
    fRp2Ball mode R₁ R₂ A₁ A₂ = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(n : ℝ) ∧ euclNorm t ≤ R₂ * (n : ℝ) ∧
        fInj mode n t < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧
          w = phiRp2 A₁ A₂ x z t y₁ y₂}} := by
  unfold fRp2Ball; rfl

theorem fRd2Ball_def (mode : InjectivityMode) (R₁ R₂ : ℝ) {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) :
    fRd2Ball mode R₁ R₂ G = (√(m₀ : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
        fInj mode m₀ t < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧
          w = phiRd2 G x z t y₁ y₂}} := by
  unfold fRd2Ball; rfl

theorem phi0_2Ball_def (mode : InjectivityMode) (R₁ R₂ : ℝ) (m : ℕ → Fin 3 → ℕ) :
    phi0TwoBall mode R₁ R₂ m = limUnder atTop fun n : ℕ ↦
      ∫ G, fRd2Ball mode R₁ R₂ G ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2)) := by
  unfold phi0TwoBall; rfl

theorem fRp3Ball_def (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ) {n m₁ m₂ m₃ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ) :
    fRp3Ball mode R₁ R₂ R₃ A₁ A₂ A₃ = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(n : ℝ) ∧ euclNorm t ≤ R₂ * (n : ℝ) ∧
        euclNorm t₁ ≤ R₃ * (n : ℝ) * √(n : ℝ) ∧ fInj mode n t₁ < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧ euclNorm y₃ = (n : ℝ)⁻¹ ∧
          w = phiRp3 A₁ A₂ A₃ x z t t₁ y₁ y₂ y₃}} := by
  unfold fRp3Ball; rfl

theorem fRd3Ball_def (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ) {m₀ m₁ m₂ m₃ : ℕ}
    (G : GaussianDual3 m₀ m₁ m₂ m₃) :
    fRd3Ball mode R₁ R₂ R₃ G = (√(m₀ : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
        euclNorm t₁ ≤ R₃ * (m₀ : ℝ) * √(m₀ : ℝ) ∧ fInj mode m₀ t₁ < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ euclNorm y₃ = (m₀ : ℝ)⁻¹ ∧
          w = phiRd3 G x z t t₁ y₁ y₂ y₃}} := by
  unfold fRd3Ball; rfl

theorem phi0_3Ball_def (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ) (m : ℕ → Fin 4 → ℕ) :
    phi0ThreeBall mode R₁ R₂ R₃ m = limUnder atTop fun n : ℕ ↦
      ∫ G, fRd3Ball mode R₁ R₂ R₃ G ∂(gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)) := by
  unfold phi0ThreeBall; rfl

theorem fRdLifted2AtRBall_def (mode : InjectivityMode) (R₁ R₂ : ℝ) {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) (R : ℝ) :
    fRdLifted2AtRBall mode R₁ R₂ G R =
      sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
        euclNorm (reluVec z) = R ∧ fInj mode m₀ t < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧
          w = phiRd2 G x z t y₁ y₂}} := by
  unfold fRdLifted2AtRBall; rfl

theorem liftedDualPot2_def (mode : InjectivityMode) (R₁ R₂ c₃ r : ℝ)
    (m : ℕ → Fin 3 → ℕ) (n : ℕ) :
    liftedDualPot2 mode R₁ R₂ c₃ r m n =
      c₃ / 2 + c₃ / 2 * r ^ 2 -
        (c₃ * (n : ℝ))⁻¹ *
          Real.log (∫ G, Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
            ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2))) := by
  unfold liftedDualPot2; rfl

theorem phiBar0_2ScaledBall_def (mode : InjectivityMode) (R₁ R₂ : ℝ)
    (m : ℕ → Fin 3 → ℕ) (c₃ : ℝ) :
    phiBar0TwoScaledBall mode R₁ R₂ m c₃ =
      sInf {val : ℝ | ∃ r : ℝ, 0 < r ∧ r ≤ R₁ ∧
        val = limUnder atTop (liftedDualPot2 mode R₁ R₂ c₃ r m)} := by
  unfold phiBar0TwoScaledBall; rfl

theorem fRp2_def (mode : InjectivityMode) {n m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ) :
    fRp2 mode A₁ A₂ = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm x = 1 ∧ fInj mode n t < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧
          w = phiRp2 A₁ A₂ x z t y₁ y₂}} := by
  unfold fRp2; rfl

theorem fRp3_def (mode : InjectivityMode) {n m₁ m₂ m₃ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ) :
    fRp3 mode A₁ A₂ A₃ = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        euclNorm x = 1 ∧ fInj mode n t₁ < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧ euclNorm y₃ = (n : ℝ)⁻¹ ∧
          w = phiRp3 A₁ A₂ A₃ x z t t₁ y₁ y₂ y₃}} := by
  unfold fRp3; rfl

theorem phiRpMulti_def {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (s : (j : Fin (L + 1)) → Fin (dims j) → ℝ)
    (y : (l : Fin L) → Fin (dims l.succ) → ℝ) :
    phiRpMulti dims W s y = ∑ l : Fin L, ∑ i : Fin (dims l.succ),
      y l i * ((W l).mulVec (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) i -
        s l.succ i) := by
  unfold phiRpMulti; rfl

theorem fRpMulti_def (mode : InjectivityMode) {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    fRpMulti mode dims W = (√(dims 0 : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ s : (j : Fin (L + 1)) → Fin (dims j) → ℝ,
        euclNorm (s 0) = 1 ∧ fInj mode (dims 0) (s (Fin.last L)) < 0 ∧
        v = sSup {w : ℝ | ∃ y : (l : Fin L) → Fin (dims l.succ) → ℝ,
          (∀ l : Fin L, euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
          w = phiRpMulti dims W s y}} := by
  unfold fRpMulti; rfl

theorem fRd2_def (mode : InjectivityMode) {m₀ m₁ m₂ : ℕ} (G : GaussianDual2 m₀ m₁ m₂) :
    fRd2 mode G = (√(m₀ : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm x = 1 ∧ fInj mode m₀ t < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧
          w = phiRd2 G x z t y₁ y₂}} := by
  unfold fRd2; rfl

theorem phi0_2_def (mode : InjectivityMode) (m : ℕ → Fin 3 → ℕ) :
    phi0_2 mode m = limUnder atTop fun n : ℕ ↦
      ∫ G, fRd2 mode G ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2)) := by
  unfold phi0_2; rfl

theorem fRd3_def (mode : InjectivityMode) {m₀ m₁ m₂ m₃ : ℕ} (G : GaussianDual3 m₀ m₁ m₂ m₃) :
    fRd3 mode G = (√(m₀ : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        euclNorm x = 1 ∧ fInj mode m₀ t₁ < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ euclNorm y₃ = (m₀ : ℝ)⁻¹ ∧
          w = phiRd3 G x z t t₁ y₁ y₂ y₃}} := by
  unfold fRd3; rfl

theorem phi0_3_def (mode : InjectivityMode) (m : ℕ → Fin 4 → ℕ) :
    phi0Three mode m = limUnder atTop fun n : ℕ ↦
      ∫ G, fRd3 mode G ∂(gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)) := by
  unfold phi0Three; rfl

theorem fRdLifted2AtR_def (mode : InjectivityMode) {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) (r : ℝ) :
    fRdLifted2AtR mode G r =
      sInf {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm x = 1 ∧ euclNorm (reluVec z) = r ∧ fInj mode m₀ t < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧
          w = phiRd2 G x z t y₁ y₂}} := by
  unfold fRdLifted2AtR; rfl

theorem fRdLifted2_def (mode : InjectivityMode) {m₀ m₁ m₂ : ℕ} (G : GaussianDual2 m₀ m₁ m₂) :
    fRdLifted2 mode G =
      sInf {v : ℝ | ∃ (r : ℝ) (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        0 < r ∧ euclNorm x = 1 ∧ euclNorm (reluVec z) = r ∧ fInj mode m₀ t < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧
          w = phiRd2 G x z t y₁ y₂}} := by
  unfold fRdLifted2; rfl

theorem phiBar0_2_def (mode : InjectivityMode) (m : ℕ → Fin 3 → ℕ) (c₃ : ℝ) :
    phiBar0_2 mode m c₃ = sInf {val : ℝ | ∃ r : ℝ, 0 < r ∧
      val = limUnder atTop fun n : ℕ ↦
        (√(n : ℝ))⁻¹ * (c₃ / 2 + c₃ / (2 * (n : ℝ)) * r ^ 2 -
          c₃⁻¹ * Real.log (∫ G, Real.exp (-c₃ * fRdLifted2AtR mode G r)
            ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2))))} := by
  unfold phiBar0_2; rfl

theorem phiRd2Unscaled_def {m₀ m₁ m₂ : ℕ} (G : GaussianDual2 m₀ m₁ m₂)
    (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) :
    phiRd2Unscaled G x z t y₁ y₂ =
      (∑ i : Fin m₁, y₁ i * G.1 i) + (∑ a : Fin m₀, x a * G.2.2.1 a) +
        euclNorm (reluVec z) * (∑ j : Fin m₂, y₂ j * G.2.1 j) +
        (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) -
        (∑ i : Fin m₁, y₁ i * z i) - (∑ j : Fin m₂, y₂ j * t j) := by
  unfold phiRd2Unscaled; rfl

/-- Cauchy–Schwarz inner-product bound `|∑ i, y i * v i| ≤ euclNorm y * euclNorm v`. -/
theorem abs_sum_mul_le_euclNorm {d : ℕ} (y v : Fin d → ℝ) :
    |∑ i : Fin d, y i * v i| ≤ euclNorm y * euclNorm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) y v
  have hsq : |∑ i : Fin d, y i * v i| ^ 2 ≤ (euclNorm y * euclNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, euclNorm_sq, euclNorm_sq]
    exact hcs
  have hprod : 0 ≤ euclNorm y * euclNorm v := mul_nonneg (euclNorm_nonneg y) (euclNorm_nonneg v)
  nlinarith [abs_nonneg (∑ i : Fin d, y i * v i)]

/-- Dual-norm supremum over a sphere of radius `c ≥ 0` in `ℝᵈ` (`d ≥ 1`):
`sup_{‖y‖₂ = c} ⟨y, v⟩ = c * ‖v‖₂`. -/
theorem sSup_inner_eq_mul_euclNorm {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 ≤ c) (v : Fin d → ℝ) :
    sSup {w : ℝ | ∃ y : Fin d → ℝ, euclNorm y = c ∧ w = ∑ i : Fin d, y i * v i} =
      c * euclNorm v := by
  let S : Set ℝ := {w : ℝ | ∃ y : Fin d → ℝ, euclNorm y = c ∧ w = ∑ i : Fin d, y i * v i}
  have hne : S.Nonempty := by
    refine ⟨∑ i : Fin d, (c • Pi.single (0 : Fin d) (1 : ℝ)) i * v i,
      c • Pi.single (0 : Fin d) (1 : ℝ), ?_, rfl⟩
    rw [euclNorm_smul, abs_of_nonneg hc, euclNorm_def]
    simp [Pi.single_apply]
  have hbdd : BddAbove S := by
    refine ⟨c * euclNorm v, ?_⟩
    rintro w ⟨y, hy, rfl⟩
    calc ∑ i : Fin d, y i * v i ≤ |∑ i : Fin d, y i * v i| := le_abs_self _
      _ ≤ euclNorm y * euclNorm v := abs_sum_mul_le_euclNorm y v
      _ = c * euclNorm v := by rw [hy]
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ?_)
  · rintro w ⟨y, hy, rfl⟩
    calc ∑ i : Fin d, y i * v i ≤ |∑ i : Fin d, y i * v i| := le_abs_self _
      _ ≤ euclNorm y * euclNorm v := abs_sum_mul_le_euclNorm y v
      _ = c * euclNorm v := by rw [hy]
  · by_cases hv : v = 0
    · subst hv
      refine ⟨c • Pi.single (0 : Fin d) (1 : ℝ), ?_, ?_⟩
      · rw [euclNorm_smul, abs_of_nonneg hc, euclNorm_def]
        simp [Pi.single_apply]
      · simp
    · have hnv : 0 < euclNorm v :=
        lt_of_le_of_ne (euclNorm_nonneg v) (Ne.symm (mt (euclNorm_eq_zero_iff v).mp hv))
      refine ⟨(c / euclNorm v) • v, ?_, ?_⟩
      · rw [euclNorm_smul, abs_of_nonneg (div_nonneg hc hnv.le), div_mul_cancel₀ _ hnv.ne']
      · simp only [Pi.smul_apply, smul_eq_mul]
        refine Eq.symm ?_
        calc ∑ i : Fin d, c / euclNorm v * v i * v i
            = (c / euclNorm v) * ∑ i : Fin d, v i ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (c / euclNorm v) * euclNorm v ^ 2 := by rw [euclNorm_sq]
          _ = c * euclNorm v := by field_simp [hnv.ne']

/-- Dual-norm infimum over the unit sphere in `ℝᵈ` (`d ≥ 1`):
`inf_{‖x‖₂ = 1} ⟨x, h⟩ = -‖h‖₂`. -/
theorem sInf_inner_eq_neg_euclNorm {d : ℕ} [NeZero d] (h : Fin d → ℝ) :
    sInf {w : ℝ | ∃ x : Fin d → ℝ, euclNorm x = 1 ∧ w = ∑ i : Fin d, x i * h i} =
      -euclNorm h := by
  let S : Set ℝ := {w : ℝ | ∃ x : Fin d → ℝ, euclNorm x = 1 ∧ w = ∑ i : Fin d, x i * h i}
  have hne : S.Nonempty := by
    let x₀ : Fin d → ℝ := Pi.single (0 : Fin d) (1 : ℝ)
    refine ⟨∑ i : Fin d, x₀ i * h i, x₀, by simp [x₀, euclNorm_def, Pi.single_apply], rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨-euclNorm h, ?_⟩
    rintro w ⟨x, hx, rfl⟩
    have habs : -(euclNorm x * euclNorm h) ≤ ∑ i : Fin d, x i * h i :=
      neg_le_of_abs_le (abs_sum_mul_le_euclNorm x h)
    rw [hx, one_mul] at habs
    exact habs
  refine le_antisymm (csInf_le hbdd ?_) (le_csInf hne ?_)
  · by_cases hh : h = 0
    · subst hh
      refine ⟨Pi.single (0 : Fin d) (1 : ℝ), by rw [euclNorm_def]; simp [Pi.single_apply], by simp⟩
    · have hnh : 0 < euclNorm h :=
        lt_of_le_of_ne (euclNorm_nonneg h) (Ne.symm (mt (euclNorm_eq_zero_iff h).mp hh))
      refine ⟨(-(euclNorm h)⁻¹) • h, ?_, ?_⟩
      · rw [euclNorm_smul, abs_neg, abs_of_pos (inv_pos.mpr hnh), inv_mul_cancel₀ hnh.ne']
      · simp only [Pi.smul_apply, smul_eq_mul]
        refine Eq.symm ?_
        calc ∑ i : Fin d, -(euclNorm h)⁻¹ * h i * h i
            = -(euclNorm h)⁻¹ * ∑ i : Fin d, h i ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = -(euclNorm h)⁻¹ * euclNorm h ^ 2 := by rw [euclNorm_sq]
          _ = -euclNorm h := by field_simp [hnh.ne']
  · rintro w ⟨x, hx, rfl⟩
    have habs := neg_le_of_abs_le (abs_sum_mul_le_euclNorm x h)
    rw [hx, one_mul] at habs
    exact habs

end

end Papers.arxiv_2412_19677
