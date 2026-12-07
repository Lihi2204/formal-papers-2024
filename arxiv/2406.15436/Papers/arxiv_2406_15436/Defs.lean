module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Choonkil
   Park, "Stability of additive-quadratic functional equation in modular space",
   arXiv:2406.15436 (v1), https://arxiv.org/abs/2406.15436. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ModularSpace.Basic

/-!
# Additive-Quadratic Functional Equation and Modular Preliminaries

Core definitions, Section 1 modular-space preliminary properties, and Section 2 algebraic
characterization (`Lemma 2.1`) for the additive-quadratic functional equation
$$\phi(x + y, z + w) + \phi(x - y, z - w) - 2 \phi(x, z) - 2 \phi(x, w) = 0$$
from `arXiv:2406.15436v1` (*Stability of additive-quadratic functional equation in modular space*,
by Abderrahman Baza, Mohamed Rossafi, and Choonkil Park).

## Main declarations

- `Papers.arxiv_2406_15436.addQuadDiff`: the additive-quadratic Cauchy–Jensen difference
  operator.
- `Papers.arxiv_2406_15436.IsAddQuadEq`: solutions of the additive-quadratic functional
  equation vanishing on `{0} × X` and `X × {0}`.
- `Papers.arxiv_2406_15436.IsAdditiveQuadratic`: mappings additive in the first variable and
  quadratic in the second variable.
- `Papers.arxiv_2406_15436.IsAddQuadEq.isAdditiveQuadratic`: algebraic characterization showing
  that every solution of the additive-quadratic functional equation vanishing on the axes is
  additive in the first variable and quadratic in the second variable.
- `Papers.arxiv_2406_15436.fatouPhi`, `Papers.arxiv_2406_15436.fatouPsi`: bounding series for
  the Fatou-property stability theorem.
- `Papers.arxiv_2406_15436.delta2Phi`, `Papers.arxiv_2406_15436.delta2Psi`: bounding series
  for the $\Delta_2$-condition stability theorem.

## Source correspondence

- `Definition 1.1`, `Definition 1.2`: realized directly via
  `FunctionModular`, `FunctionModular.IsConvex`, `FunctionModular.HasFatouProperty`,
  `FunctionModular.space`, `FunctionModular.HasDelta2`, `FunctionModular.Tendsto`,
  `FunctionModular.IsCauchySeq`, and `FunctionModular.IsCompleteSpace` in
  `PaperLib.Analysis.ModularSpace.Basic`.
- `Proposition 1.3` (`main.tex:83-89`) and `Remark 1.4` (`main.tex:91-103`): recorded via
  `modular_tendsto_add_const`, `modular_tendsto_smul_add_smul`, `modular_mono_real_smul`,
  `modular_map_smul_le`, `modular_map_sum_real_smul_le`, `modular_tendsto_smul_of_abs_le_one`,
  `modular_eq_zero_of_delta2_lt_two`, and `modular_delta2_two_le`.
- `Lemma 2.1` (`main.tex:120-126`): formalized as `IsAddQuadEq.isAdditiveQuadratic`.
- Equations `(2.1)`, `(2.2)` (`main.tex:132-138`): formalized as `fatouPhi` and `fatouPsi`.
- Equations `(3.1)`, `(3.2)` (`main.tex:369-375`): formalized as `delta2Phi` and `delta2Psi`.

## Formalization notes

- `Proposition 1.3` (`main.tex:87`) writes `α + β ≤ 1` with `α, β ≥ 1`, which is unsatisfiable;
  `modular_tendsto_smul_add_smul` uses the intended `0 ≤ α`, `0 ≤ β`, `α + β ≤ 1`.
- `Remark 1.4` (`main.tex:94, 96, 101-102`) writes `ρ(α u) ≤ α ρ(u)` for `|α| ≤ 1` (repaired to
  `|α| ρ(u)` in `modular_map_smul_le`), omits `∑_{i=1}^n λ_i ≤ 1` in the finite convex-combination
  bound (added in `modular_map_sum_real_smul_le`), and requires `[Nontrivial ρ.space]` for `2 ≤ τ`
  (added in `modular_delta2_two_le`). See `Papers/arxiv_2406_15436/README.md`.
-/

public section

namespace Papers.arxiv_2406_15436

section FunctionalEquationDefs

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℝ Y]

/-- The additive-quadratic functional equation difference
`φ (x + y, z + w) + φ (x - y, z - w) - 2 • φ (x, z) - 2 • φ (x, w)`. -/
def addQuadDiff (φ : X × X → Y) (x y z w : X) : Y :=
  φ (x + y, z + w) + φ (x - y, z - w) - (2 : ℝ) • φ (x, z) - (2 : ℝ) • φ (x, w)

/-- Definitional unfolding of `addQuadDiff`. -/
theorem addQuadDiff_def (φ : X × X → Y) (x y z w : X) :
    addQuadDiff φ x y z w =
      φ (x + y, z + w) + φ (x - y, z - w) - (2 : ℝ) • φ (x, z) - (2 : ℝ) • φ (x, w) := by
  unfold addQuadDiff; rfl

/-- Evaluation rule for `addQuadDiff`. -/
@[simp, grind =]
theorem addQuadDiff_apply (φ : X × X → Y) (x y z w : X) :
    addQuadDiff φ x y z w =
      φ (x + y, z + w) + φ (x - y, z - w) - (2 : ℝ) • φ (x, z) - (2 : ℝ) • φ (x, w) := by
  unfold addQuadDiff; rfl

/-- The zero map has vanishing `addQuadDiff`. -/
theorem addQuadDiff_zero (x y z w : X) :
    addQuadDiff (fun _ : X × X ↦ (0 : Y)) x y z w = 0 := by
  simp

/-- Predicate that `φ : X × X → Y` vanishes on the coordinate axes and satisfies the
additive-quadratic functional equation `addQuadDiff φ x y z w = 0` everywhere. -/
def IsAddQuadEq (φ : X × X → Y) : Prop :=
  (∀ z : X, φ (0, z) = 0) ∧ (∀ x : X, φ (x, 0) = 0) ∧
    ∀ x y z w : X, addQuadDiff φ x y z w = 0

/-- Definitional unfolding of `IsAddQuadEq`. -/
theorem isAddQuadEq_def (φ : X × X → Y) :
    IsAddQuadEq φ =
      ((∀ z : X, φ (0, z) = 0) ∧ (∀ x : X, φ (x, 0) = 0) ∧
        ∀ x y z w : X, addQuadDiff φ x y z w = 0) := by
  unfold IsAddQuadEq; rfl

/-- Logical equivalence unfolding `IsAddQuadEq`. -/
@[grind =]
theorem isAddQuadEq_iff (φ : X × X → Y) :
    IsAddQuadEq φ ↔
      (∀ z : X, φ (0, z) = 0) ∧ (∀ x : X, φ (x, 0) = 0) ∧
        ∀ x y z w : X, addQuadDiff φ x y z w = 0 := by
  unfold IsAddQuadEq; exact Iff.rfl

/-- Predicate that `φ : X × X → Y` is an additive-quadratic mapping: additive in the first
argument and quadratic in the second argument. -/
def IsAdditiveQuadratic (φ : X × X → Y) : Prop :=
  (∀ x y z : X, φ (x + y, z) = φ (x, z) + φ (y, z)) ∧
    ∀ x z w : X, φ (x, z + w) + φ (x, z - w) = (2 : ℝ) • φ (x, z) + (2 : ℝ) • φ (x, w)

/-- Definitional unfolding of `IsAdditiveQuadratic`. -/
theorem isAdditiveQuadratic_def (φ : X × X → Y) :
    IsAdditiveQuadratic φ =
      ((∀ x y z : X, φ (x + y, z) = φ (x, z) + φ (y, z)) ∧
        ∀ x z w : X, φ (x, z + w) + φ (x, z - w) = (2 : ℝ) • φ (x, z) + (2 : ℝ) • φ (x, w)) := by
  unfold IsAdditiveQuadratic; rfl

/-- Logical equivalence unfolding `IsAdditiveQuadratic`. -/
@[grind =]
theorem isAdditiveQuadratic_iff (φ : X × X → Y) :
    IsAdditiveQuadratic φ ↔
      (∀ x y z : X, φ (x + y, z) = φ (x, z) + φ (y, z)) ∧
        ∀ x z w : X, φ (x, z + w) + φ (x, z - w) = (2 : ℝ) • φ (x, z) + (2 : ℝ) • φ (x, w) := by
  unfold IsAdditiveQuadratic; exact Iff.rfl

/-- The zero map is additive-quadratic. -/
theorem isAdditiveQuadratic_zero : IsAdditiveQuadratic (fun _ : X × X ↦ (0 : Y)) := by
  simp [isAdditiveQuadratic_iff]

/-- Every solution of `IsAddQuadEq` is additive in the first variable and quadratic in the
second variable (`Lemma 2.1`). -/
theorem IsAddQuadEq.isAdditiveQuadratic {φ : X × X → Y} (hφ : IsAddQuadEq φ) :
    IsAdditiveQuadratic φ := by
  rcases hφ with ⟨h0z, hx0, heq⟩
  refine ⟨fun x y z ↦ ?_, fun x z w ↦ ?_⟩
  · have h1 : φ (x + y, z) + φ (x - y, z) = (2 : ℝ) • φ (x, z) := by
      have h := heq x y z 0
      simp only [addQuadDiff_def, add_zero, sub_zero, hx0, smul_zero, sub_eq_zero] at h
      exact h
    have h2 : φ (y + x, z) + φ (y - x, z) = (2 : ℝ) • φ (y, z) := by
      have h := heq y x z 0
      simp only [addQuadDiff_def, add_zero, sub_zero, hx0, smul_zero, sub_eq_zero] at h
      exact h
    have hneg : ∀ u : X, φ (-u, z) = -φ (u, z) := by
      intro u
      have h := heq 0 u z 0
      simp only [addQuadDiff_def, zero_add, zero_sub, add_zero, sub_zero, h0z, smul_zero,
        sub_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have hsub : φ (y - x, z) = -φ (x - y, z) := by
      rw [← neg_sub x y, hneg]
    have hsum : (2 : ℝ) • φ (x + y, z) = (2 : ℝ) • (φ (x, z) + φ (y, z)) := by
      calc
        (2 : ℝ) • φ (x + y, z) = φ (x + y, z) + φ (y + x, z) := by
          rw [two_smul, add_comm y x]
        _ = (φ (x + y, z) + φ (x - y, z)) + (φ (y + x, z) + φ (y - x, z)) := by
          rw [hsub]; abel
        _ = (2 : ℝ) • φ (x, z) + (2 : ℝ) • φ (y, z) := by rw [h1, h2]
        _ = (2 : ℝ) • (φ (x, z) + φ (y, z)) := by rw [smul_add]
    have hhalf := congrArg (fun v : Y ↦ (2⁻¹ : ℝ) • v) hsum
    simpa [smul_smul] using hhalf
  · have h := heq x 0 z w
    simp only [addQuadDiff_def, add_zero, sub_zero, sub_eq_zero] at h
    exact (eq_add_of_sub_eq h).trans (add_comm _ _)

/-- Additivity in the first coordinate gives `φ (0, z) = 0`. -/
theorem IsAdditiveQuadratic.map_zero_left {φ : X × X → Y} (hφ : IsAdditiveQuadratic φ) (z : X) :
    φ (0, z) = 0 := by
  have h := hφ.1 0 0 z
  simpa using h

/-- Quadraticity in the second coordinate gives `φ (x, 0) = 0`. -/
theorem IsAdditiveQuadratic.map_zero_right {φ : X × X → Y} (hφ : IsAdditiveQuadratic φ) (x : X) :
    φ (x, 0) = 0 := by
  have h := hφ.2 x 0 0
  simp only [add_zero, sub_zero, ← two_smul ℝ] at h
  have h2 : (2 : ℝ) • φ (x, 0) = 0 := by
    calc
      (2 : ℝ) • φ (x, 0) = (2 : ℝ) • (2 : ℝ) • φ (x, 0) - (2 : ℝ) • φ (x, 0) := by
        module
      _ = (2 : ℝ) • φ (x, 0) - (2 : ℝ) • φ (x, 0) := by rw [← h]
      _ = 0 := sub_self _
  have hhalf := congrArg (fun v : Y ↦ (2⁻¹ : ℝ) • v) h2
  simpa [smul_smul] using hhalf

end FunctionalEquationDefs

section AdditiveQuadraticScaling

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Doubling the first argument scales `φ` by `2`. -/
theorem IsAdditiveQuadratic.map_two_smul_left {φ : X × X → Y} (hφ : IsAdditiveQuadratic φ)
    (x z : X) : φ ((2 : ℝ) • x, z) = (2 : ℝ) • φ (x, z) := by
  rw [two_smul, hφ.1 x x z, two_smul]

/-- Scaling the first argument by `2 ^ n` scales `φ` by `2 ^ n`. -/
theorem IsAdditiveQuadratic.map_pow_two_smul_left {φ : X × X → Y} (hφ : IsAdditiveQuadratic φ)
    (n : ℕ) (x z : X) : φ (((2 : ℝ) ^ n) • x, z) = ((2 : ℝ) ^ n) • φ (x, z) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, ih, hφ.map_two_smul_left, ← mul_smul, ← pow_succ]

/-- Scaling the first argument by `(2⁻¹) ^ n` scales `φ` by `(2⁻¹) ^ n`. -/
theorem IsAdditiveQuadratic.map_pow_two_inv_smul_left {φ : X × X → Y}
    (hφ : IsAdditiveQuadratic φ) (n : ℕ) (x z : X) :
    φ (((2⁻¹ : ℝ) ^ n) • x, z) = ((2⁻¹ : ℝ) ^ n) • φ (x, z) := by
  have h := hφ.map_pow_two_smul_left n (((2⁻¹ : ℝ) ^ n) • x) z
  rw [smul_smul, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_smul] at h
  have h2 := congrArg (fun v : Y ↦ ((2⁻¹ : ℝ) ^ n) • v) h
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_smul] at h2
  exact h2.symm

/-- Doubling the second argument scales `φ` by `4`. -/
theorem IsAdditiveQuadratic.map_two_smul_right {φ : X × X → Y} (hφ : IsAdditiveQuadratic φ)
    (x z : X) : φ (x, (2 : ℝ) • z) = (4 : ℝ) • φ (x, z) := by
  have h := hφ.2 x z z
  rw [← two_smul ℝ z, sub_self, hφ.map_zero_right, add_zero] at h
  calc
    φ (x, (2 : ℝ) • z) = (2 : ℝ) • φ (x, z) + (2 : ℝ) • φ (x, z) := h
    _ = (4 : ℝ) • φ (x, z) := by module

/-- Scaling the second argument by `2 ^ n` scales `φ` by `4 ^ n`. -/
theorem IsAdditiveQuadratic.map_pow_two_smul_right {φ : X × X → Y} (hφ : IsAdditiveQuadratic φ)
    (n : ℕ) (x z : X) : φ (x, ((2 : ℝ) ^ n) • z) = ((4 : ℝ) ^ n) • φ (x, z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, ih, hφ.map_two_smul_right, ← mul_smul, ← pow_succ]

/-- Scaling the second argument by `(2⁻¹) ^ n` scales `φ` by `(4⁻¹) ^ n`. -/
theorem IsAdditiveQuadratic.map_pow_two_inv_smul_right {φ : X × X → Y}
    (hφ : IsAdditiveQuadratic φ) (n : ℕ) (x z : X) :
    φ (x, ((2⁻¹ : ℝ) ^ n) • z) = ((4⁻¹ : ℝ) ^ n) • φ (x, z) := by
  have h := hφ.map_pow_two_smul_right n x (((2⁻¹ : ℝ) ^ n) • z)
  rw [smul_smul, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_smul] at h
  have h2 := congrArg (fun v : Y ↦ ((4⁻¹ : ℝ) ^ n) • v) h
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow, one_smul] at h2
  exact h2.symm

end AdditiveQuadraticScaling

section BoundingSeries

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Control series `φ(x, y) = ∑_{j=0}^∞ 2^{-(j+1)} α(2^j x, 2^j y)` from Section 2
(Equation `(2.1)`). -/
noncomputable def fatouPhi (α : X × X → ℝ) (x y : X) : ℝ :=
  ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)

/-- Definitional unfolding of `fatouPhi`. -/
theorem fatouPhi_def (α : X × X → ℝ) (x y : X) :
    fatouPhi α x y = ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y) := by
  unfold fatouPhi; rfl

/-- Evaluation rule for `fatouPhi`. -/
@[simp, grind =]
theorem fatouPhi_apply (α : X × X → ℝ) (x y : X) :
    fatouPhi α x y = ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y) := by
  unfold fatouPhi; rfl

/-- Control series `ψ(x, y) = ∑_{j=0}^∞ 4^{-(j+1)} α(2^j x, 2^j y)` from Section 2
(Equation `(2.2)`). -/
noncomputable def fatouPsi (α : X × X → ℝ) (x y : X) : ℝ :=
  ∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)

/-- Definitional unfolding of `fatouPsi`. -/
theorem fatouPsi_def (α : X × X → ℝ) (x y : X) :
    fatouPsi α x y = ∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y) := by
  unfold fatouPsi; rfl

/-- Evaluation rule for `fatouPsi`. -/
@[simp, grind =]
theorem fatouPsi_apply (α : X × X → ℝ) (x y : X) :
    fatouPsi α x y = ∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y) := by
  unfold fatouPsi; rfl

/-- Control series `φ_τ(x, y) = ∑_{j=0}^∞ (τ^2 / 2)^{j+1} α(2^{-(j+1)} x, 2^{-(j+1)} y)` from
Section 3 (Equation `(3.1)`). -/
noncomputable def delta2Phi (τ : ℝ) (α : X × X → ℝ) (x y : X) : ℝ :=
  ∑' j : ℕ, (τ ^ 2 / 2) ^ (j + 1) *
    α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y)

/-- Definitional unfolding of `delta2Phi`. -/
theorem delta2Phi_def (τ : ℝ) (α : X × X → ℝ) (x y : X) :
    delta2Phi τ α x y =
      ∑' j : ℕ, (τ ^ 2 / 2) ^ (j + 1) *
        α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y) := by
  unfold delta2Phi; rfl

/-- Evaluation rule for `delta2Phi`. -/
@[simp, grind =]
theorem delta2Phi_apply (τ : ℝ) (α : X × X → ℝ) (x y : X) :
    delta2Phi τ α x y =
      ∑' j : ℕ, (τ ^ 2 / 2) ^ (j + 1) *
        α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y) := by
  unfold delta2Phi; rfl

/-- Control series `ψ_τ(x, y) = ∑_{j=0}^∞ (τ^3 / 2)^{j+1} α(2^{-(j+1)} x, 2^{-(j+1)} y)` from
Section 3 (Equation `(3.2)`). -/
noncomputable def delta2Psi (τ : ℝ) (α : X × X → ℝ) (x y : X) : ℝ :=
  ∑' j : ℕ, (τ ^ 3 / 2) ^ (j + 1) *
    α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y)

/-- Definitional unfolding of `delta2Psi`. -/
theorem delta2Psi_def (τ : ℝ) (α : X × X → ℝ) (x y : X) :
    delta2Psi τ α x y =
      ∑' j : ℕ, (τ ^ 3 / 2) ^ (j + 1) *
        α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y) := by
  unfold delta2Psi; rfl

/-- Evaluation rule for `delta2Psi`. -/
@[simp, grind =]
theorem delta2Psi_apply (τ : ℝ) (α : X × X → ℝ) (x y : X) :
    delta2Psi τ α x y =
      ∑' j : ℕ, (τ ^ 3 / 2) ^ (j + 1) *
        α (((2⁻¹ : ℝ) ^ (j + 1)) • x, ((2⁻¹ : ℝ) ^ (j + 1)) • y) := by
  unfold delta2Psi; rfl

/-- Nonnegativity of `fatouPhi` when `α` is nonnegative. -/
theorem fatouPhi_nonneg {α : X × X → ℝ} (hα : ∀ p : X × X, 0 ≤ α p) (x y : X) :
    0 ≤ fatouPhi α x y :=
  tsum_nonneg fun j ↦ mul_nonneg (by positivity) (hα _)

/-- Nonnegativity of `fatouPsi` when `α` is nonnegative. -/
theorem fatouPsi_nonneg {α : X × X → ℝ} (hα : ∀ p : X × X, 0 ≤ α p) (x y : X) :
    0 ≤ fatouPsi α x y :=
  tsum_nonneg fun j ↦ mul_nonneg (by positivity) (hα _)

/-- Nonnegativity of `delta2Phi` when `α` is nonnegative. -/
theorem delta2Phi_nonneg {τ : ℝ} {α : X × X → ℝ} (hα : ∀ p : X × X, 0 ≤ α p)
    (x y : X) : 0 ≤ delta2Phi τ α x y :=
  tsum_nonneg fun j ↦ mul_nonneg (by positivity) (hα _)

/-- Nonnegativity of `delta2Psi` when `α` is nonnegative. -/
theorem delta2Psi_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {α : X × X → ℝ} (hα : ∀ p : X × X, 0 ≤ α p)
    (x y : X) : 0 ≤ delta2Psi τ α x y :=
  tsum_nonneg fun j ↦ mul_nonneg (by positivity) (hα _)

end BoundingSeries

section ModularPreliminaries

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Translation invariance of modular convergence (`Proposition 1.3`, bullet 1). -/
theorem modular_tendsto_add_const (ρ : FunctionModular ℝ Y) {u : ℕ → Y} {x a : Y}
    (hu : ρ.Tendsto u Filter.atTop x) :
    ρ.Tendsto (fun n ↦ u n + a) Filter.atTop (x + a) :=
  ρ.tendsto_add_const hu a

/-- Subconvex linear combinations preserve modular convergence (`Proposition 1.3`, bullet 2,
repaired with `0 ≤ α`, `0 ≤ β`, `α + β ≤ 1`). -/
theorem modular_tendsto_smul_add_smul (ρ : FunctionModular ℝ Y) {u v : ℕ → Y} {x y : Y}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (hu : ρ.Tendsto u Filter.atTop x) (hv : ρ.Tendsto v Filter.atTop y) :
    ρ.Tendsto (fun n ↦ α • u n + β • v n) Filter.atTop (α • x + β • y) :=
  ρ.tendsto_real_smul_add_smul hα hβ hαβ hu hv

/-- Monotonicity of `a ↦ ρ (a • u)` on `[0, ∞)` (`Remark 1.4`, part 1). -/
theorem modular_mono_real_smul (ρ : FunctionModular ℝ Y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (u : Y) : ρ (a • u) ≤ ρ (b • u) :=
  ρ.mono_real_smul ha hab u

/-- Scalar contraction bound `ρ (α • u) ≤ ENNReal.ofReal |α| * ρ u` for `|α| ≤ 1` in a convex
modular space (`Remark 1.4`, part 2, with `|α|`). -/
theorem modular_map_smul_le (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {α : ℝ} (hα : |α| ≤ 1)
    (u : Y) : ρ (α • u) ≤ ENNReal.ofReal |α| * ρ u := by
  simpa [Real.norm_eq_abs] using ρ.map_smul_le_of_norm_le_one (𝕜 := ℝ) hα u

/-- Finite subconvex combination inequality (`Remark 1.4`, part 3, with `∑ i ∈ s, w i ≤ 1`). -/
theorem modular_map_sum_real_smul_le (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {ι : Type*}
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i ≤ 1) (u : ι → Y) :
    ρ (∑ i ∈ s, w i • u i) ≤ ∑ i ∈ s, ENNReal.ofReal (w i) * ρ (u i) :=
  ρ.map_sum_real_smul_le s hw hsum u

/-- Scalar contraction preserves modular convergence (`Remark 1.4`, part 4). -/
theorem modular_tendsto_smul_of_abs_le_one (ρ : FunctionModular ℝ Y) {u : ℕ → Y} {x : Y}
    {c : ℝ} (hc : |c| ≤ 1) (hu : ρ.Tendsto u Filter.atTop x) :
    ρ.Tendsto (fun n ↦ c • u n) Filter.atTop (c • x) :=
  ρ.tendsto_smul_of_norm_le_one (𝕜 := ℝ) hc hu

/-- If a convex modular `ρ` satisfies the `Δ_2`-condition with `τ < 2`, then `ρ` vanishes on
`ρ.space` (`Remark 1.4`, part 5). -/
theorem modular_eq_zero_of_delta2_lt_two (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {τ : ℝ}
    (hΔ : ρ.HasDelta2 τ) (hτ : τ < 2) {u : Y} (hu : u ∈ ρ.space) : ρ u = 0 :=
  (ρ.map_eq_zero_iff u).2 (ρ.eq_zero_of_hasDeltaK_lt one_lt_two hΔ hτ hu)

/-- Lower bound `2 ≤ τ` on the `Δ_2` constant of a nontrivial convex modular space
(`Remark 1.4`, part 5). -/
theorem modular_delta2_two_le (ρ : FunctionModular ℝ Y) [ρ.IsConvex] [Nontrivial ρ.space]
    {τ : ℝ} (hΔ : ρ.HasDelta2 τ) : 2 ≤ τ :=
  ρ.hasDelta2_two_le_of_nontrivial hΔ

end ModularPreliminaries

end Papers.arxiv_2406_15436
