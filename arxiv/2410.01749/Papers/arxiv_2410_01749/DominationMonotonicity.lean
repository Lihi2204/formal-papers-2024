module

public import Papers.arxiv_2410_01749.MatrixBounds
public import Papers.arxiv_2410_01749.Spaces

/-!
# FBS$\Delta$E Coefficients and Domination-Monotonicity Conditions (`arXiv:2410.01749`)

Formalization of Section 3 (`ass:3.1`, `ass:3.2`, `eq:3.1`–`eq:3.3`, `rmk:3.1` reductions) of
Zhipeng Niu, Qingxin Meng, Xun Li, and Maoning Tang,
*Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.IsFBSDECoeff`: uniform Lipschitz and measurability regularity for
  coefficients $(\Lambda, \Phi, f, b, \sigma)$ (Assumption 3.1).
* `Papers.arxiv_2410_01749.IsDominationMonotone`: domination-monotonicity condition
  (Assumption 3.2, `eq:3.1`, `eq:3.2`).
* `Papers.arxiv_2410_01749.IsSymmetricDominationMonotone`,
  `Papers.arxiv_2410_01749.IsSymmetricDominationMonotone.negBackward`: symmetric
  domination-monotonicity (`eq:3.3`, Remark 3.1-(ii)) and reduction via $y \mapsto -y$.
* `Papers.arxiv_2410_01749.IsDominationMonotoneScaled`,
  `Papers.arxiv_2410_01749.IsDominationMonotoneScaled.to_isDominationMonotone`: scaled
  domination-monotonicity with constant $K > 0$ (Remark 3.1-(i)) and reduction via $c = \max K 1$.

## Source correspondence & errata

`FBSDE2500801new.tex` (`arXiv:2410.01749`), Section 3 (`sec:3`,
lines 597–785). Source discrepancies: None.
-/

public section

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_01749

local notation "Vec" n:max => EuclideanSpace ℝ (Fin n)
local notation "Tri" n:max =>
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Assumption 3.1: FBSDE Regularity and Lipschitz Coefficients -/

section Coefficients
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n : ℕ} (ℱ : Filtration (Fin N) mΩ)
  (P : Measure Ω) (Λ : Vec n → Vec n) (Φ : Ω → Vec n → Vec n)
  (f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (L : ℝ)

/-- Regularity and uniform Lipschitz condition (Assumption 3.1) on $(\Lambda, \Phi, f, b, \sigma)$
with Lipschitz constant `L > 0`. -/
def IsFBSDECoeff : Prop :=
  0 < L ∧ (∀ x, AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] (fun ω ↦ Φ ω x) P) ∧
  MemLp (fun ω ↦ Φ ω 0) 2 P ∧ (∀ k x y' z',
    AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ f k ω x y' z') P ∧
    AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ b k ω x y' z') P ∧
    AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ σ k ω x y' z') P) ∧
  (∀ k, MemLp (fun ω ↦ f k ω 0 0 0) 2 P ∧ MemLp (fun ω ↦ b k ω 0 0 0) 2 P ∧
    MemLp (fun ω ↦ σ k ω 0 0 0) 2 P) ∧ (∀ y y_bar, ‖Λ y - Λ y_bar‖ ≤ L * ‖y - y_bar‖) ∧
  (∀ᵐ ω ∂P, ∀ x x_bar, ‖Φ ω x - Φ ω x_bar‖ ≤ L * ‖x - x_bar‖) ∧ (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ θ θ_bar,
    ‖f k ω θ.1 θ.2.1 θ.2.2 - f k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ L * tripleNorm (θ - θ_bar) ∧
    ‖b k ω θ.1 θ.2.1 θ.2.2 - b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ L * tripleNorm (θ - θ_bar) ∧
    ‖σ k ω θ.1 θ.2.1 θ.2.2 - σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ L * tripleNorm (θ - θ_bar))

/-- Definitional equality for `IsFBSDECoeff`. -/
theorem isFBSDECoeff_def : IsFBSDECoeff ℱ P Λ Φ f b σ L = (0 < L ∧
    (∀ x, AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] (fun ω ↦ Φ ω x) P) ∧
    MemLp (fun ω ↦ Φ ω 0) 2 P ∧ (∀ k x y' z',
      AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ f k ω x y' z') P ∧
      AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ b k ω x y' z') P ∧
      AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ σ k ω x y' z') P) ∧
    (∀ k, MemLp (fun ω ↦ f k ω 0 0 0) 2 P ∧ MemLp (fun ω ↦ b k ω 0 0 0) 2 P ∧
      MemLp (fun ω ↦ σ k ω 0 0 0) 2 P) ∧ (∀ y y_bar, ‖Λ y - Λ y_bar‖ ≤ L * ‖y - y_bar‖) ∧
    (∀ᵐ ω ∂P, ∀ x x_bar, ‖Φ ω x - Φ ω x_bar‖ ≤ L * ‖x - x_bar‖) ∧ (∀ k : Fin N, ∀ᵐ ω ∂P,
      ∀ θ θ_bar, ‖f k ω θ.1 θ.2.1 θ.2.2 - f k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤
          L * tripleNorm (θ - θ_bar) ∧
        ‖b k ω θ.1 θ.2.1 θ.2.2 - b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤
          L * tripleNorm (θ - θ_bar) ∧
        ‖σ k ω θ.1 θ.2.1 θ.2.2 - σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤
          L * tripleNorm (θ - θ_bar))) := by rfl

/-- Characterization equivalence for `IsFBSDECoeff`. -/
@[simp, grind =] theorem isFBSDECoeff_iff : IsFBSDECoeff ℱ P Λ Φ f b σ L ↔ 0 < L ∧
    (∀ x, AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] (fun ω ↦ Φ ω x) P) ∧
    MemLp (fun ω ↦ Φ ω 0) 2 P ∧ (∀ k x y' z',
      AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ f k ω x y' z') P ∧
      AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ b k ω x y' z') P ∧
      AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ σ k ω x y' z') P) ∧
    (∀ k, MemLp (fun ω ↦ f k ω 0 0 0) 2 P ∧ MemLp (fun ω ↦ b k ω 0 0 0) 2 P ∧
      MemLp (fun ω ↦ σ k ω 0 0 0) 2 P) ∧ (∀ y y_bar, ‖Λ y - Λ y_bar‖ ≤ L * ‖y - y_bar‖) ∧
    (∀ᵐ ω ∂P, ∀ x x_bar, ‖Φ ω x - Φ ω x_bar‖ ≤ L * ‖x - x_bar‖) ∧ (∀ k : Fin N, ∀ᵐ ω ∂P,
      ∀ θ θ_bar, ‖f k ω θ.1 θ.2.1 θ.2.2 - f k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤
          L * tripleNorm (θ - θ_bar) ∧
        ‖b k ω θ.1 θ.2.1 θ.2.2 - b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤
          L * tripleNorm (θ - θ_bar) ∧
        ‖σ k ω θ.1 θ.2.1 θ.2.2 - σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤
          L * tripleNorm (θ - θ_bar)) := by rfl

/-- `IsFBSDECoeff` is preserved under backward negation `y ↦ -y`. -/
theorem IsFBSDECoeff.negBackward {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω} {Λ : Vec n → Vec n}
    {Φ : Ω → Vec n → Vec n} {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ}
    (h : IsFBSDECoeff ℱ P Λ Φ f b σ L) :
    IsFBSDECoeff ℱ P (fun y ↦ Λ (-y)) (fun ω x ↦ -Φ ω x)
      (fun k ω x y' z' ↦ -f k ω x (-y') (-z')) (fun k ω x y' z' ↦ b k ω x (-y') (-z'))
      (fun k ω x y' z' ↦ σ k ω x (-y') (-z')) L := by
  rw [isFBSDECoeff_iff] at h ⊢; rcases h with ⟨hL, hΦm, hΦ0, hgm, hg0, hΛL, hΦL, hgL⟩
  have hneg : ∀ u v : Vec n, -u - -v = -(u - v) := fun _ _ ↦ by abel
  refine ⟨hL, fun x ↦ (hΦm x).neg, hΦ0.neg, fun k x y' z' ↦ ⟨(hgm k x (-y') (-z')).1.neg,
      (hgm k x (-y') (-z')).2.1, (hgm k x (-y') (-z')).2.2⟩,
    fun k ↦ by simpa only [neg_zero] using ⟨(hg0 k).1.neg, (hg0 k).2.1, (hg0 k).2.2⟩,
    fun y y_bar ↦ by simpa only [hneg, norm_neg] using hΛL (-y) (-y_bar),
    hΦL.mono fun ω hω x x_bar ↦ by rw [hneg, norm_neg]; exact hω x x_bar, fun k ↦ ?_⟩
  filter_upwards [hgL k] with ω hω θ θ_bar
  have htri : tripleNorm ((θ.1, -θ.2.1, -θ.2.2) - (θ_bar.1, -θ_bar.2.1, -θ_bar.2.2)) =
      tripleNorm (θ - θ_bar) := by
    simp only [tripleNorm_def, Prod.fst_sub, Prod.snd_sub, hneg, norm_neg]
  simpa only [htri, hneg, norm_neg] using
    hω (θ.1, -θ.2.1, -θ.2.2) (θ_bar.1, -θ_bar.2.1, -θ_bar.2.2)
end Coefficients

/-! ### 2. Assumption 3.2 and Remark 3.1: Domination-Monotonicity Conditions -/

section DominationMonotone
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m_bar m_tilde m : ℕ}
  (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (Λ : Vec n → Vec n) (Φ : Ω → Vec n → Vec n)
  (f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (μ ν : ℝ)
  (M : Matrix (Fin m_bar) (Fin n) ℝ) (G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ)
  (A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)

private def DominationCore (K : ℝ) : Prop :=
  IsTerminalEssBounded ℱ P G ∧ IsAdaptedEssBounded ℱ P A ∧ IsAdaptedEssBounded ℱ P B ∧
  IsAdaptedEssBounded ℱ P C ∧ ((0 < μ ∧ ν = 0) ∨ (μ = 0 ∧ 0 < ν)) ∧
  (0 < μ → (∀ y y_bar, μ * ‖Λ y - Λ y_bar‖ ≤ K * ‖euclMul M (y - y_bar)‖) ∧
    (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x y z y_bar z_bar,
      μ * ‖b k ω x y z - b k ω x y_bar z_bar‖ ≤
        K * ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖ ∧
      μ * ‖σ k ω x y z - σ k ω x y_bar z_bar‖ ≤
        K * ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖)) ∧
  (0 < ν → (∀ᵐ ω ∂P, ∀ x x_bar, ν * ‖Φ ω x - Φ ω x_bar‖ ≤ K * ‖euclMul (G ω) (x - x_bar)‖) ∧
    (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x x_bar y z,
      ν * ‖f k ω x y z - f k ω x_bar y z‖ ≤ K * ‖euclMul (A k ω) (x - x_bar)‖))

private def MonotoneCore : Prop :=
  (∀ y y_bar, inner ℝ (Λ y - Λ y_bar) (y - y_bar) ≤ -μ * ‖euclMul M (y - y_bar)‖ ^ 2) ∧
  (∀ᵐ ω ∂P, ∀ x x_bar,
    ν * ‖euclMul (G ω) (x - x_bar)‖ ^ 2 ≤ inner ℝ (Φ ω x - Φ ω x_bar) (x - x_bar)) ∧
  (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ θ θ_bar,
    driverInner (f k ω θ.1 θ.2.1 θ.2.2 - f k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
      b k ω θ.1 θ.2.1 θ.2.2 - b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
      σ k ω θ.1 θ.2.1 θ.2.2 - σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2) (θ - θ_bar) ≤
      -ν * ‖euclMul (A k ω) (θ.1 - θ_bar.1)‖ ^ 2 -
      μ * ‖euclMul (B k ω) (θ.2.1 - θ_bar.2.1) + euclMul (C k ω) (θ.2.2 - θ_bar.2.2)‖ ^ 2)

/-- Domination-monotonicity condition (Assumption 3.2, `eq:3.1`, `eq:3.2`). -/
def IsDominationMonotone : Prop :=
  DominationCore ℱ P Λ Φ f b σ μ ν M G A B C 1 ∧ MonotoneCore P Λ Φ f b σ μ ν M G A B C

/-- Definitional equality for `IsDominationMonotone`. -/
theorem isDominationMonotone_def : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C =
    (IsTerminalEssBounded ℱ P G ∧ IsAdaptedEssBounded ℱ P A ∧ IsAdaptedEssBounded ℱ P B ∧
    IsAdaptedEssBounded ℱ P C ∧ ((0 < μ ∧ ν = 0) ∨ (μ = 0 ∧ 0 < ν)) ∧
    (0 < μ → (∀ y y_bar, μ * ‖Λ y - Λ y_bar‖ ≤ ‖euclMul M (y - y_bar)‖) ∧
      (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x y z y_bar z_bar, μ * ‖b k ω x y z - b k ω x y_bar z_bar‖ ≤
        ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖ ∧
        μ * ‖σ k ω x y z - σ k ω x y_bar z_bar‖ ≤
          ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖)) ∧
    (0 < ν → (∀ᵐ ω ∂P, ∀ x x_bar, ν * ‖Φ ω x - Φ ω x_bar‖ ≤ ‖euclMul (G ω) (x - x_bar)‖) ∧
      (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x x_bar y z,
        ν * ‖f k ω x y z - f k ω x_bar y z‖ ≤ ‖euclMul (A k ω) (x - x_bar)‖)) ∧
    (∀ y y_bar, inner ℝ (Λ y - Λ y_bar) (y - y_bar) ≤ -μ * ‖euclMul M (y - y_bar)‖ ^ 2) ∧
    (∀ᵐ ω ∂P, ∀ x x_bar,
      ν * ‖euclMul (G ω) (x - x_bar)‖ ^ 2 ≤ inner ℝ (Φ ω x - Φ ω x_bar) (x - x_bar)) ∧
    (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ θ θ_bar,
      driverInner (f k ω θ.1 θ.2.1 θ.2.2 - f k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
        b k ω θ.1 θ.2.1 θ.2.2 - b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
        σ k ω θ.1 θ.2.1 θ.2.2 - σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2) (θ - θ_bar) ≤
        -ν * ‖euclMul (A k ω) (θ.1 - θ_bar.1)‖ ^ 2 - μ * ‖euclMul (B k ω) (θ.2.1 - θ_bar.2.1) +
          euclMul (C k ω) (θ.2.2 - θ_bar.2.2)‖ ^ 2)) := by
  simp only [IsDominationMonotone, DominationCore, MonotoneCore, one_mul, and_assoc]

/-- Characterization equivalence for `IsDominationMonotone`. -/
@[simp, grind =] theorem isDominationMonotone_iff :
    IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C ↔
      IsTerminalEssBounded ℱ P G ∧ IsAdaptedEssBounded ℱ P A ∧ IsAdaptedEssBounded ℱ P B ∧
      IsAdaptedEssBounded ℱ P C ∧ ((0 < μ ∧ ν = 0) ∨ (μ = 0 ∧ 0 < ν)) ∧
      (0 < μ → (∀ y y_bar, μ * ‖Λ y - Λ y_bar‖ ≤ ‖euclMul M (y - y_bar)‖) ∧
        (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x y z y_bar z_bar, μ * ‖b k ω x y z - b k ω x y_bar z_bar‖ ≤
          ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖ ∧
          μ * ‖σ k ω x y z - σ k ω x y_bar z_bar‖ ≤
            ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖)) ∧
      (0 < ν → (∀ᵐ ω ∂P, ∀ x x_bar, ν * ‖Φ ω x - Φ ω x_bar‖ ≤ ‖euclMul (G ω) (x - x_bar)‖) ∧
        (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x x_bar y z,
          ν * ‖f k ω x y z - f k ω x_bar y z‖ ≤ ‖euclMul (A k ω) (x - x_bar)‖)) ∧
      (∀ y y_bar, inner ℝ (Λ y - Λ y_bar) (y - y_bar) ≤ -μ * ‖euclMul M (y - y_bar)‖ ^ 2) ∧
      (∀ᵐ ω ∂P, ∀ x x_bar,
        ν * ‖euclMul (G ω) (x - x_bar)‖ ^ 2 ≤ inner ℝ (Φ ω x - Φ ω x_bar) (x - x_bar)) ∧
      (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ θ θ_bar,
        driverInner (f k ω θ.1 θ.2.1 θ.2.2 - f k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
          b k ω θ.1 θ.2.1 θ.2.2 - b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
          σ k ω θ.1 θ.2.1 θ.2.2 - σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2) (θ - θ_bar) ≤
          -ν * ‖euclMul (A k ω) (θ.1 - θ_bar.1)‖ ^ 2 - μ * ‖euclMul (B k ω) (θ.2.1 - θ_bar.2.1) +
            euclMul (C k ω) (θ.2.2 - θ_bar.2.2)‖ ^ 2) := by
  simp only [IsDominationMonotone, DominationCore, MonotoneCore, one_mul, and_assoc]

/-- Symmetric domination-monotonicity condition (`rmk:3.1`-(ii), `eq:3.3`). -/
def IsSymmetricDominationMonotone : Prop :=
  DominationCore ℱ P Λ Φ f b σ μ ν M G A B C 1 ∧
  (∀ y y_bar, μ * ‖euclMul M (y - y_bar)‖ ^ 2 ≤ inner ℝ (Λ y - Λ y_bar) (y - y_bar)) ∧
  (∀ᵐ ω ∂P, ∀ x x_bar,
    inner ℝ (Φ ω x - Φ ω x_bar) (x - x_bar) ≤ -ν * ‖euclMul (G ω) (x - x_bar)‖ ^ 2) ∧
  (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ θ θ_bar,
    ν * ‖euclMul (A k ω) (θ.1 - θ_bar.1)‖ ^ 2 +
      μ * ‖euclMul (B k ω) (θ.2.1 - θ_bar.2.1) + euclMul (C k ω) (θ.2.2 - θ_bar.2.2)‖ ^ 2 ≤
      driverInner (f k ω θ.1 θ.2.1 θ.2.2 - f k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
        b k ω θ.1 θ.2.1 θ.2.2 - b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
        σ k ω θ.1 θ.2.1 θ.2.2 - σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2) (θ - θ_bar))

/-- Characterization equivalence for `IsSymmetricDominationMonotone`. -/
@[simp, grind =] theorem isSymmetricDominationMonotone_iff :
    IsSymmetricDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C ↔
      IsTerminalEssBounded ℱ P G ∧ IsAdaptedEssBounded ℱ P A ∧ IsAdaptedEssBounded ℱ P B ∧
      IsAdaptedEssBounded ℱ P C ∧ ((0 < μ ∧ ν = 0) ∨ (μ = 0 ∧ 0 < ν)) ∧
      (0 < μ → (∀ y y_bar, μ * ‖Λ y - Λ y_bar‖ ≤ ‖euclMul M (y - y_bar)‖) ∧
        (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x y z y_bar z_bar, μ * ‖b k ω x y z - b k ω x y_bar z_bar‖ ≤
          ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖ ∧
          μ * ‖σ k ω x y z - σ k ω x y_bar z_bar‖ ≤
            ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖)) ∧
      (0 < ν → (∀ᵐ ω ∂P, ∀ x x_bar, ν * ‖Φ ω x - Φ ω x_bar‖ ≤ ‖euclMul (G ω) (x - x_bar)‖) ∧
        (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x x_bar y z,
          ν * ‖f k ω x y z - f k ω x_bar y z‖ ≤ ‖euclMul (A k ω) (x - x_bar)‖)) ∧
      (∀ y y_bar, μ * ‖euclMul M (y - y_bar)‖ ^ 2 ≤ inner ℝ (Λ y - Λ y_bar) (y - y_bar)) ∧
      (∀ᵐ ω ∂P, ∀ x x_bar,
        inner ℝ (Φ ω x - Φ ω x_bar) (x - x_bar) ≤ -ν * ‖euclMul (G ω) (x - x_bar)‖ ^ 2) ∧
      (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ θ θ_bar,
        ν * ‖euclMul (A k ω) (θ.1 - θ_bar.1)‖ ^ 2 + μ * ‖euclMul (B k ω) (θ.2.1 - θ_bar.2.1) +
          euclMul (C k ω) (θ.2.2 - θ_bar.2.2)‖ ^ 2 ≤
          driverInner (f k ω θ.1 θ.2.1 θ.2.2 - f k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
            b k ω θ.1 θ.2.1 θ.2.2 - b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
            σ k ω θ.1 θ.2.1 θ.2.2 - σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2) (θ - θ_bar)) := by
  simp only [IsSymmetricDominationMonotone, DominationCore, one_mul, and_assoc]

/-- Scaled domination-monotonicity condition (`rmk:3.1`-(i)) with constant `K > 0`. -/
def IsDominationMonotoneScaled (K : ℝ) : Prop :=
  0 < K ∧ DominationCore ℱ P Λ Φ f b σ μ ν M G A B C K ∧ MonotoneCore P Λ Φ f b σ μ ν M G A B C

/-- Characterization equivalence for `IsDominationMonotoneScaled`. -/
@[simp, grind =] theorem isDominationMonotoneScaled_iff (K : ℝ) :
    IsDominationMonotoneScaled ℱ P Λ Φ f b σ μ ν M G A B C K ↔
      0 < K ∧ IsTerminalEssBounded ℱ P G ∧ IsAdaptedEssBounded ℱ P A ∧
      IsAdaptedEssBounded ℱ P B ∧ IsAdaptedEssBounded ℱ P C ∧
      ((0 < μ ∧ ν = 0) ∨ (μ = 0 ∧ 0 < ν)) ∧
      (0 < μ → (∀ y y_bar, μ * ‖Λ y - Λ y_bar‖ ≤ K * ‖euclMul M (y - y_bar)‖) ∧
        (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x y z y_bar z_bar, μ * ‖b k ω x y z - b k ω x y_bar z_bar‖ ≤
          K * ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖ ∧
          μ * ‖σ k ω x y z - σ k ω x y_bar z_bar‖ ≤
            K * ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖)) ∧
      (0 < ν → (∀ᵐ ω ∂P, ∀ x x_bar, ν * ‖Φ ω x - Φ ω x_bar‖ ≤ K * ‖euclMul (G ω) (x - x_bar)‖) ∧
        (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x x_bar y z,
          ν * ‖f k ω x y z - f k ω x_bar y z‖ ≤ K * ‖euclMul (A k ω) (x - x_bar)‖)) ∧
      (∀ y y_bar, inner ℝ (Λ y - Λ y_bar) (y - y_bar) ≤ -μ * ‖euclMul M (y - y_bar)‖ ^ 2) ∧
      (∀ᵐ ω ∂P, ∀ x x_bar,
        ν * ‖euclMul (G ω) (x - x_bar)‖ ^ 2 ≤ inner ℝ (Φ ω x - Φ ω x_bar) (x - x_bar)) ∧
      (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ θ θ_bar,
        driverInner (f k ω θ.1 θ.2.1 θ.2.2 - f k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
          b k ω θ.1 θ.2.1 θ.2.2 - b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
          σ k ω θ.1 θ.2.1 θ.2.2 - σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2) (θ - θ_bar) ≤
          -ν * ‖euclMul (A k ω) (θ.1 - θ_bar.1)‖ ^ 2 - μ * ‖euclMul (B k ω) (θ.2.1 - θ_bar.2.1) +
            euclMul (C k ω) (θ.2.2 - θ_bar.2.2)‖ ^ 2) := by
  simp only [IsDominationMonotoneScaled, DominationCore, MonotoneCore, and_assoc]

variable {ℱ P Λ Φ f b σ μ ν M G A B C}

/-- Reduction from `IsSymmetricDominationMonotone` (`eq:3.3`) to `IsDominationMonotone` (`eq:3.2`)
via backward-component negation `y ↦ -y` (Remark 3.1-(ii)). -/
theorem IsSymmetricDominationMonotone.negBackward
    (h : IsSymmetricDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C) :
    IsDominationMonotone ℱ P (fun y ↦ Λ (-y)) (fun ω x ↦ -Φ ω x)
      (fun k ω x y' z' ↦ -f k ω x (-y') (-z')) (fun k ω x y' z' ↦ b k ω x (-y') (-z'))
      (fun k ω x y' z' ↦ σ k ω x (-y') (-z')) μ ν M G A B C := by
  rw [isSymmetricDominationMonotone_iff] at h; rw [isDominationMonotone_iff]
  rcases h with ⟨hG, hA, hB, hC, hcase, hμdom, hνdom, hΛm, hΦm, hgm⟩
  have hneg : ∀ u v : Vec n, -u - -v = -(u - v) := fun _ _ ↦ by abel
  refine ⟨hG, hA, hB, hC, hcase, fun hμ ↦ ⟨fun y y_bar ↦ by
    simpa only [hneg, euclMul_neg_right, norm_neg] using (hμdom hμ).1 (-y) (-y_bar),
    fun k ↦ (hμdom hμ).2 k |>.mono fun ω hω x y z y_bar z_bar ↦ by
      simpa only [hneg, euclMul_neg_right, ← neg_add, norm_neg]
        using hω x (-y) (-z) (-y_bar) (-z_bar)⟩,
    fun hν ↦ ⟨(hνdom hν).1.mono fun ω hω x x_bar ↦ by rw [hneg, norm_neg]; exact hω x x_bar,
      fun k ↦ (hνdom hν).2 k |>.mono fun ω hω x x_bar y z ↦ by
        rw [hneg, norm_neg]; exact hω x x_bar (-y) (-z)⟩,
    fun y y_bar ↦ by have h1 := hΛm (-y) (-y_bar)
                     rw [hneg, euclMul_neg_right, norm_neg, inner_neg_right] at h1; linarith,
    hΦm.mono fun ω hω x x_bar ↦ by rw [hneg, inner_neg_left]; linarith [hω x x_bar], fun k ↦ ?_⟩
  filter_upwards [hgm k] with ω hω θ θ_bar
  have h1 := hω (θ.1, -θ.2.1, -θ.2.2) (θ_bar.1, -θ_bar.2.1, -θ_bar.2.2)
  have h2 : driverInner (-f k ω θ.1 (-θ.2.1) (-θ.2.2) - -f k ω θ_bar.1 (-θ_bar.2.1)
        (-θ_bar.2.2), b k ω θ.1 (-θ.2.1) (-θ.2.2) - b k ω θ_bar.1 (-θ_bar.2.1) (-θ_bar.2.2),
        σ k ω θ.1 (-θ.2.1) (-θ.2.2) - σ k ω θ_bar.1 (-θ_bar.2.1) (-θ_bar.2.2)) (θ - θ_bar) =
      -driverInner (f k ω θ.1 (-θ.2.1) (-θ.2.2) - f k ω θ_bar.1 (-θ_bar.2.1) (-θ_bar.2.2),
        b k ω θ.1 (-θ.2.1) (-θ.2.2) - b k ω θ_bar.1 (-θ_bar.2.1) (-θ_bar.2.2),
        σ k ω θ.1 (-θ.2.1) (-θ.2.2) - σ k ω θ_bar.1 (-θ_bar.2.1) (-θ_bar.2.2))
        ((θ.1, -θ.2.1, -θ.2.2) - (θ_bar.1, -θ_bar.2.1, -θ_bar.2.2)) := by
    simp only [driverInner_def, Prod.fst_sub, Prod.snd_sub, hneg, inner_neg_left,
      inner_neg_right]; ring
  dsimp only at h1; rw [hneg, hneg, euclMul_neg_right, euclMul_neg_right, ← neg_add, norm_neg]
    at h1; linarith

private lemma scaled_dom_le {K r d : ℝ} (hd : 0 ≤ d) (h : r ≤ K * d) :
    let c := max K 1; r / c ^ 2 ≤ c * d := by
  intro c; rw [div_le_iff₀ (by positivity)]
  calc r ≤ K * d := h
    _ ≤ c ^ 3 * d := mul_le_mul_of_nonneg_right
        ((le_max_left K 1).trans (le_self_pow₀ (le_max_right K 1) (by norm_num))) hd
    _ = c * d * c ^ 2 := by ring

/-- Rescaling reduction from `IsDominationMonotoneScaled` (`rmk:3.1`-(i)) to
`IsDominationMonotone` via `c = max K 1`. -/
theorem IsDominationMonotoneScaled.to_isDominationMonotone {K : ℝ}
    (h : IsDominationMonotoneScaled ℱ P Λ Φ f b σ μ ν M G A B C K) :
    let c := max K 1
    IsDominationMonotone ℱ P Λ Φ f b σ (μ / c ^ 2) (ν / c ^ 2) (c • M)
      (fun ω ↦ c • G ω) (fun k ω ↦ c • A k ω) (fun k ω ↦ c • B k ω) (fun k ω ↦ c • C k ω) := by
  intro c; rw [isDominationMonotoneScaled_iff] at h; rw [isDominationMonotone_iff]
  rcases h with ⟨_, hG, hA, hB, hC, hcase, hμdom, hνdom, hΛm, hΦm, hgm⟩
  rw [isTerminalEssBounded_iff] at hG; rw [isAdaptedEssBounded_iff] at hA hB hC
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hsm : ∀ {l : ℕ} (X : Matrix (Fin l) (Fin n) ℝ) (v : Vec n),
      ‖euclMul (c • X) v‖ = c * ‖euclMul X v‖ := fun X v ↦ by
    rw [euclMul_smul_left, norm_smul, Real.norm_of_nonneg hc.le]
  have hsq : ∀ {l : ℕ} (s : ℝ) (X : Matrix (Fin l) (Fin n) ℝ) (v : Vec n),
      (s / c ^ 2) * ‖euclMul (c • X) v‖ ^ 2 = s * ‖euclMul X v‖ ^ 2 := fun s X v ↦ by
    rw [hsm X v, mul_pow]; field_simp [hc.ne']
  have hpos_of : ∀ {s : ℝ}, 0 < s / c ^ 2 → 0 < s := fun hs ↦ by_contra fun hle ↦
    absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (sq_nonneg c)) (not_le_of_gt hs)
  refine ⟨(isTerminalEssBounded_iff _ _ _).mpr ⟨hG.1.const_smul c, hG.2.const_smul c⟩,
    (isAdaptedEssBounded_iff _ _ _).mpr fun k ↦ ⟨(hA k).1.const_smul c, (hA k).2.const_smul c⟩,
    (isAdaptedEssBounded_iff _ _ _).mpr fun k ↦ ⟨(hB k).1.const_smul c, (hB k).2.const_smul c⟩,
    (isAdaptedEssBounded_iff _ _ _).mpr fun k ↦ ⟨(hC k).1.const_smul c, (hC k).2.const_smul c⟩,
    hcase.imp (fun ⟨hμ, hv⟩ ↦ ⟨div_pos hμ (sq_pos_of_pos hc), by simp [hv]⟩)
      (fun ⟨hm, hν⟩ ↦ ⟨by simp [hm], div_pos hν (sq_pos_of_pos hc)⟩),
    fun hμ' ↦ ⟨fun y y_bar ↦ by
        rw [div_mul_eq_mul_div, hsm]
        exact scaled_dom_le (norm_nonneg _) ((hμdom (hpos_of hμ')).1 y y_bar),
      fun k ↦ ((hμdom (hpos_of hμ')).2 k).mono fun ω hω x y z y_bar z_bar ↦ by
        have hq : ‖euclMul (c • B k ω) (y - y_bar) + euclMul (c • C k ω) (z - z_bar)‖ =
            c * ‖euclMul (B k ω) (y - y_bar) + euclMul (C k ω) (z - z_bar)‖ := by
          simp only [euclMul_smul_left, ← smul_add, norm_smul, Real.norm_of_nonneg hc.le]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hq]
        exact ⟨scaled_dom_le (norm_nonneg _) (hω x y z y_bar z_bar).1,
          scaled_dom_le (norm_nonneg _) (hω x y z y_bar z_bar).2⟩⟩,
    fun hν' ↦ ⟨((hνdom (hpos_of hν')).1).mono fun ω hω x x_bar ↦ by
        rw [div_mul_eq_mul_div, hsm]; exact scaled_dom_le (norm_nonneg _) (hω x x_bar),
      fun k ↦ ((hνdom (hpos_of hν')).2 k).mono fun ω hω x x_bar y z ↦ by
        rw [div_mul_eq_mul_div, hsm]; exact scaled_dom_le (norm_nonneg _) (hω x x_bar y z)⟩,
    fun y y_bar ↦ by have := hΛm y y_bar; have := hsq μ M (y - y_bar); linarith,
    hΦm.mono fun ω hω x x_bar ↦ by rw [hsq ν (G ω) (x - x_bar)]; exact hω x x_bar,
    fun k ↦ (hgm k).mono fun ω hω θ θ_bar ↦ ?_⟩
  have hq2 : (μ / c ^ 2) * ‖euclMul (c • B k ω) (θ.2.1 - θ_bar.2.1) +
        euclMul (c • C k ω) (θ.2.2 - θ_bar.2.2)‖ ^ 2 =
      μ * ‖euclMul (B k ω) (θ.2.1 - θ_bar.2.1) + euclMul (C k ω) (θ.2.2 - θ_bar.2.2)‖ ^ 2 := by
    simp only [euclMul_smul_left, ← smul_add, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    field_simp [hc.ne']
  have ha2 := hsq ν (A k ω) (θ.1 - θ_bar.1); linarith [hω θ θ_bar]
end DominationMonotone

end Papers.arxiv_2410_01749
