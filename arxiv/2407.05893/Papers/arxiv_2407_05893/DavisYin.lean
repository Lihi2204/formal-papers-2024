module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Dirk A. Lorenz, Emanuele
   Naldi, "A general framework for inexact splitting algorithms with relative errors and
   applications to Chambolle-Pock and Davis-Yin methods", arXiv:2407.05893,
   https://arxiv.org/abs/2407.05893. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05893.DegenerateHPE

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.ProximalGradient
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Inexact Davis–Yin Three-Operator Splitting via Degenerate HPE

Formalization of Section 3.3 of Alves–Lorenz–Naldi (`arXiv:2407.05893`,
under standard Lean axioms).

## Main declarations

- `dyVec`, `dyFactorC`, `dyPrecondM`, `dyBlockOp`, `dyAlpha`, `dyTau`: the 3-fold product space
  $\mathcal{H} = H^3$ (`PiLp 2 (fun _ : Fin 3 ↦ H)`), the onto decomposition
  $\mathcal{M} = \mathcal{C}\mathcal{C}^*$, and the block operator `\eqref{eq:A_block_DY}`.
- `mem_zeroSet_dyBlockOp_iff`, `nonempty_zeroSet_dyBlockOp_iff`: exact equivalence between zeros of
  $\mathcal{A}$ and solutions of the three-operator inclusion $0 \in A_1 x + A_2 x + B x$.
- `isMaximalMonotone_dyBlockOp`, `isAdmissiblePreconditioner_dyPrecondM`,
  `isSingleValuedInvOn_dyPrecondM`: maximal monotonicity of $\mathcal{A}$ (via monotone Lipschitz
  perturbation), admissibility of $\mathcal{M}$, and explicit resolvent inversion & Lipschitz
  continuity of $(\mathcal{M} + \mathcal{A})^{-1}$.
- `InexactDavisYinIter`, `InexactDavisYinIter.toReducedHPEIter`, `thm_inexact_davis_yin`,
  `thm_inexact_davis_yin_with_shadow`: Algorithm 3, its reduction to
  `ReducedHPEIter` ($\lambda_k \equiv 1$), and weak convergence of $\tilde{x}_1^k, \tilde{x}_2^k$
  (and $\tilde{w}^k$) to a solution of $0 \in A_1 x + A_2 x + B x$.
- `inexactDavisYinIter_sigma_zero`: reduction at $\sigma = 0$ to exact relaxed Davis–Yin
  splitting.
- `mem_dyBlockOp_zero_right_zero_alpha_iff`, `inexactDavisYin_of_zero`: $B = 0$ recovery of
  Eckstein–Yao / Douglas–Rachford splitting.
- `isCocoercive_gradient_of_convexOn_lipschitz`, `mem_zeroSet_subdifferential_add_iff_isMinOn`,
  `thm_inexact_davis_yin_convex_minimization`: convex composite minimization
  $\min_x f_1(x) + f_2(x) + g(x)$ via Baillon–Haddad and Moreau–Rockafellar.
- `exists_nontrivial_inexactDavisYinIter_witness`: non-degenerate witness on any nontrivial real
  Hilbert space with set-valued $A_2$, nonzero $B$, strictly inexact step at $k = 0$, and nonzero
  solution.

## Source correspondence

- `main.tex`:
  - `\eqref{eq:3op_problem}`, `\eqref{eq:A_block_DY}`: `dyFactorC`, `dyPrecondM`, `dyBlockOp`,
    `mem_zeroSet_dyBlockOp_iff`, `isMaximalMonotone_dyBlockOp`,
    `isAdmissiblePreconditioner_dyPrecondM`, `isSingleValuedInvOn_dyPrecondM`.
  - Algorithm 3: `InexactDavisYinIter`,
    `InexactDavisYinIter.toReducedHPEIter`.
  - Theorem in `\label{sec:DY}`: `thm_inexact_davis_yin`, `thm_inexact_davis_yin_with_shadow`.
  - Remarks in `\label{sec:DY}` (`B = 0`): `isCocoercive_zero`,
    `mem_dyBlockOp_zero_right_zero_alpha_iff`, `inexactDavisYin_of_zero`,
    `isCocoercive_gradient_of_convexOn_lipschitz`, `mem_zeroSet_subdifferential_add_iff_isMinOn`,
    `thm_inexact_davis_yin_convex_minimization`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped InnerProductSpace NNReal BigOperators Pointwise

namespace Papers.arxiv_2407_05893

/-! ### Three-Fold Product Geometry and Davis–Yin Block Operators -/

section BlockOperators

section PiLpVec

variable {H : Type*}

/-- Construct an element `(x₁, x₂, q)` of the 3-fold $L^2$-Hilbert product
`PiLp 2 (fun _ : Fin 3 ↦ H)`. -/
def dyVec (x₁ x₂ q : H) : PiLp 2 (fun _ : Fin 3 ↦ H) :=
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => x₁
    | 1 => x₂
    | 2 => q

/-- Definitional unfolding of `dyVec`. -/
theorem dyVec_def (x₁ x₂ q : H) :
    dyVec x₁ x₂ q = WithLp.toLp 2 (fun i : Fin 3 ↦ match i with
      | 0 => x₁ | 1 => x₂ | 2 => q) :=
  rfl

@[simp, grind =] theorem dyVec_zero (x₁ x₂ q : H) : dyVec x₁ x₂ q 0 = x₁ := rfl
@[simp, grind =] theorem dyVec_one (x₁ x₂ q : H) : dyVec x₁ x₂ q 1 = x₂ := rfl
@[simp, grind =] theorem dyVec_two (x₁ x₂ q : H) : dyVec x₁ x₂ q 2 = q := rfl

/-- Eta reconstruction for elements of `PiLp 2 (fun _ : Fin 3 ↦ H)`. -/
theorem dyVec_eta (u : PiLp 2 (fun _ : Fin 3 ↦ H)) : dyVec (u 0) (u 1) (u 2) = u := by
  ext i
  fin_cases i <;> rfl

/-- Extensionality for `PiLp 2 (fun _ : Fin 3 ↦ H)` by the three coordinates `0, 1, 2`. -/
theorem dy_piLp_ext {u v : PiLp 2 (fun _ : Fin 3 ↦ H)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

private lemma dy_norm_sq_eq [NormedAddCommGroup H] (u : PiLp 2 (fun _ : Fin 3 ↦ H)) :
    ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]

private lemma dy_inner_apply [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : PiLp 2 (fun _ : Fin 3 ↦ H)) :
    ⟪u, v⟫_ℝ = ⟪u 0, v 0⟫_ℝ + ⟪u 1, v 1⟫_ℝ + ⟪u 2, v 2⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]

end PiLpVec

/-- The Davis–Yin parameter $\alpha = \frac{\gamma \beta}{4 - \gamma \beta}$. -/
noncomputable def dyAlpha (γ β : ℝ) : ℝ := γ * β / (4 - γ * β)

/-- Definitional unfolding of `dyAlpha`. -/
theorem dyAlpha_def (γ β : ℝ) : dyAlpha γ β = γ * β / (4 - γ * β) := rfl

/-- The Davis–Yin rescaled step size $\tau = (1 + \alpha)\gamma$. -/
noncomputable def dyTau (γ β : ℝ) : ℝ := (1 + dyAlpha γ β) * γ

/-- Definitional unfolding of `dyTau`. -/
theorem dyTau_def (γ β : ℝ) : dyTau γ β = (1 + dyAlpha γ β) * γ := rfl

/-- Positivity and upper bound $0 < \alpha < 1$ when $0 < \beta$ and $0 < \gamma < 2/\beta$. -/
theorem dyAlpha_pos_and_lt_one {γ β : ℝ} (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 2 / β) :
    0 < dyAlpha γ β ∧ dyAlpha γ β < 1 := by
  have hγβ : γ * β < 2 := (lt_div_iff₀ hβ).mp hγ₁
  have hden : 0 < 4 - γ * β := by linarith
  refine ⟨div_pos (mul_pos hγ₀ hβ) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Positivity of `1 + dyAlpha γ β` and `dyTau γ β`, plus the exact identity
`dyTau γ β * β = 4 * dyAlpha γ β`. -/
theorem dyTau_mul_beta_eq {γ β : ℝ} (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 2 / β) :
    0 < 1 + dyAlpha γ β ∧ 0 < dyTau γ β ∧ dyTau γ β * β = 4 * dyAlpha γ β := by
  have ⟨hα_pos, _⟩ := dyAlpha_pos_and_lt_one hβ hγ₀ hγ₁
  have h1α : 0 < 1 + dyAlpha γ β := by linarith
  have hγβ : γ * β < 2 := (lt_div_iff₀ hβ).mp hγ₁
  have hden : (4 - γ * β) ≠ 0 := by linarith
  have h1α_eq : 1 + dyAlpha γ β = 4 / (4 - γ * β) := by
    rw [dyAlpha_def]
    field_simp [hden]
    ring
  refine ⟨h1α, mul_pos h1α hγ₀, ?_⟩
  rw [dyTau_def, h1α_eq, dyAlpha_def]
  field_simp [hden]

section HilbertBlockDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The onto decomposition factor $\mathcal{C} : H \to_L H^3$, $\mathcal{C} w = (w, -w, w)$. -/
noncomputable def dyFactorC : H →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ H) where
  toFun w := dyVec w (-w) w
  map_add' x y := dy_piLp_ext rfl (neg_add x y) rfl
  map_smul' c x := dy_piLp_ext rfl (smul_neg c x).symm rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ H)).comp <|
    continuous_pi fun i ↦ by fin_cases i <;> fun_prop

/-- Coordinate formula for `dyFactorC`. -/
@[simp, grind =]
theorem dyFactorC_apply (w : H) : dyFactorC w = dyVec w (-w) w := rfl

/-- `dyFactorC` is injective. -/
theorem dyFactorC_injective : Function.Injective (dyFactorC (H := H)) := fun x y hxy ↦ by
  simpa using congrArg (fun u : PiLp 2 (fun _ : Fin 3 ↦ H) ↦ u 0) hxy

section HilbertFactor

variable [CompleteSpace H]

/-- Explicit formula for the adjoint $\mathcal{C}^* u = u_0 - u_1 + u_2$. -/
@[simp, grind =]
theorem dyFactorC_adjoint_apply (u : PiLp 2 (fun _ : Fin 3 ↦ H)) :
    (dyFactorC (H := H)).adjoint u = u 0 - u 1 + u 2 := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, dyFactorC_apply, dy_inner_apply]
  simp only [dyVec_zero, dyVec_one, dyVec_two, inner_neg_left, inner_add_right, inner_sub_right]
  ring

/-- $\mathcal{C}^*$ is surjective (`C.adjoint (dyVec w 0 0) = w`). -/
theorem dyFactorC_adjoint_surjective :
    Function.Surjective (dyFactorC (H := H)).adjoint := fun w ↦
  ⟨dyVec w 0 0, by simp⟩

/-- The degenerate Davis–Yin preconditioner $\mathcal{M} = \mathcal{C} \mathcal{C}^*$. -/
noncomputable def dyPrecondM :
    PiLp 2 (fun _ : Fin 3 ↦ H) →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ H) :=
  (dyFactorC (H := H)).comp (dyFactorC (H := H)).adjoint

/-- Definitional unfolding of `dyPrecondM`. -/
theorem dyPrecondM_def :
    (dyPrecondM (H := H)) = (dyFactorC (H := H)).comp (dyFactorC (H := H)).adjoint :=
  rfl

/-- Explicit block-matrix application formula for `dyPrecondM`:
$\mathcal{M}(x_1, x_2, q) = (x_1 - x_2 + q,\; -x_1 + x_2 - q,\; x_1 - x_2 + q)$. -/
@[simp, grind =]
theorem dyPrecondM_apply (u : PiLp 2 (fun _ : Fin 3 ↦ H)) :
    dyPrecondM u =
      dyVec (u 0 - u 1 + u 2) (-(u 0 - u 1 + u 2)) (u 0 - u 1 + u 2) := by
  simp [dyPrecondM_def]

end HilbertFactor

/-- Diagonal set-valued part of the Davis–Yin block operator:
$(x_1, x_2, q) \mapsto (\tau A_1 x_1) \times (\tau A_2 x_2) \times \{0\}$. -/
def dyDiagOp (A₁ A₂ : H → Set H) (τ : ℝ) :
    PiLp 2 (fun _ : Fin 3 ↦ H) → Set (PiLp 2 (fun _ : Fin 3 ↦ H)) :=
  MonotoneOperator.prodOp fun i : Fin 3 ↦ match i with
    | 0 => MonotoneOperator.opSmul τ A₁
    | 1 => MonotoneOperator.opSmul τ A₂
    | 2 => MonotoneOperator.ofFun 0

/-- Definitional unfolding of `dyDiagOp`. -/
theorem dyDiagOp_def (A₁ A₂ : H → Set H) (τ : ℝ) :
    dyDiagOp A₁ A₂ τ = MonotoneOperator.prodOp (fun i : Fin 3 ↦ match i with
      | 0 => MonotoneOperator.opSmul τ A₁
      | 1 => MonotoneOperator.opSmul τ A₂
      | 2 => MonotoneOperator.ofFun 0) :=
  rfl

/-- Single-valued skew-plus-forward perturbation in the Davis–Yin block operator:
$G(x_1, x_2, q) = (\alpha x_1 + x_2 - q,\; -(1 + 2\alpha)x_1 + \tau B x_1 + \alpha x_2 + q,\;
x_1 - x_2)$. -/
def dyShiftOp (B : H → H) (τ α : ℝ) (u : PiLp 2 (fun _ : Fin 3 ↦ H)) :
    PiLp 2 (fun _ : Fin 3 ↦ H) :=
  dyVec (α • u 0 + u 1 - u 2)
    (-(1 + 2 * α) • u 0 + τ • B (u 0) + α • u 1 + u 2)
    (u 0 - u 1)

/-- Definitional unfolding of `dyShiftOp`. -/
theorem dyShiftOp_def (B : H → H) (τ α : ℝ) (u : PiLp 2 (fun _ : Fin 3 ↦ H)) :
    dyShiftOp B τ α u = dyVec (α • u 0 + u 1 - u 2)
      (-(1 + 2 * α) • u 0 + τ • B (u 0) + α • u 1 + u 2) (u 0 - u 1) :=
  rfl

/-- The Davis–Yin block operator $\mathcal{A}$ on $H^3$:
$$\mathcal{A} = \begin{bmatrix} \alpha I + \tau A_1 & I & -I \\
-I - 2\alpha I + \tau B & \alpha I + \tau A_2 & I \\ I & -I & 0 \end{bmatrix}.$$ -/
def dyBlockOp (A₁ A₂ : H → Set H) (B : H → H) (τ α : ℝ) :
    PiLp 2 (fun _ : Fin 3 ↦ H) → Set (PiLp 2 (fun _ : Fin 3 ↦ H)) :=
  MonotoneOperator.opAdd (dyDiagOp A₁ A₂ τ) (MonotoneOperator.ofFun (dyShiftOp B τ α))

/-- Definitional unfolding of `dyBlockOp`. -/
theorem dyBlockOp_def (A₁ A₂ : H → Set H) (B : H → H) (τ α : ℝ) :
    dyBlockOp A₁ A₂ B τ α =
      MonotoneOperator.opAdd (dyDiagOp A₁ A₂ τ) (MonotoneOperator.ofFun (dyShiftOp B τ α)) :=
  rfl

/-- Membership characterization for `dyBlockOp A₁ A₂ B τ α`. -/
@[simp, grind =]
theorem mem_dyBlockOp_iff {A₁ A₂ : H → Set H} {B : H → H} {τ α : ℝ}
    {u w : PiLp 2 (fun _ : Fin 3 ↦ H)} :
    w ∈ dyBlockOp A₁ A₂ B τ α u ↔
      ∃ a₁ ∈ A₁ (u 0), ∃ a₂ ∈ A₂ (u 1),
        w 0 = α • u 0 + τ • a₁ + u 1 - u 2 ∧
        w 1 = -(1 + 2 * α) • u 0 + τ • B (u 0) + α • u 1 + τ • a₂ + u 2 ∧
        w 2 = u 0 - u 1 := by
  simp only [dyBlockOp_def, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff,
    dyDiagOp_def, MonotoneOperator.mem_prodOp_iff]
  constructor
  · rintro ⟨d, hd, _, rfl, rfl⟩
    obtain ⟨a₁, ha₁, hd0⟩ := MonotoneOperator.mem_opSmul_iff.mp (hd 0)
    obtain ⟨a₂, ha₂, hd1⟩ := MonotoneOperator.mem_opSmul_iff.mp (hd 1)
    have hd2 : d 2 = 0 := MonotoneOperator.mem_ofFun_iff.mp (hd 2)
    refine ⟨a₁, ha₁, a₂, ha₂, ?_, ?_, ?_⟩
    · change d 0 + (dyShiftOp B τ α u) 0 = _
      rw [← hd0, dyShiftOp_def, dyVec_zero]; abel
    · change d 1 + (dyShiftOp B τ α u) 1 = _
      rw [← hd1, dyShiftOp_def, dyVec_one]; abel
    · change d 2 + (dyShiftOp B τ α u) 2 = _
      rw [hd2, zero_add, dyShiftOp_def, dyVec_two]
  · rintro ⟨a₁, ha₁, a₂, ha₂, hw0, hw1, hw2⟩
    refine ⟨dyVec (τ • a₁) (τ • a₂) 0, fun i ↦ ?_, dyShiftOp B τ α u, rfl, ?_⟩
    · fin_cases i
      · exact MonotoneOperator.mem_opSmul_iff.mpr ⟨a₁, ha₁, rfl⟩
      · exact MonotoneOperator.mem_opSmul_iff.mpr ⟨a₂, ha₂, rfl⟩
      · exact MonotoneOperator.mem_ofFun_iff.mpr rfl
    · refine dy_piLp_ext ?_ ?_ ?_
      · change τ • a₁ + (dyShiftOp B τ α u) 0 = w 0
        rw [dyShiftOp_def, dyVec_zero, hw0]; abel
      · change τ • a₂ + (dyShiftOp B τ α u) 1 = w 1
        rw [dyShiftOp_def, dyVec_one, hw1]; abel
      · change 0 + (dyShiftOp B τ α u) 2 = w 2
        rw [zero_add, dyShiftOp_def, dyVec_two, hw2]

end HilbertBlockDefs

end BlockOperators

/-! ### Zero Set, Maximal Monotonicity, Admissibility, and Lipschitz Inverse -/

section BlockProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of the zero set of `dyBlockOp A₁ A₂ B τ α` when `τ ≠ 0`. -/
theorem mem_zeroSet_dyBlockOp_iff {A₁ A₂ : H → Set H} {B : H → H} {τ α : ℝ} (hτ : τ ≠ 0)
    {u : PiLp 2 (fun _ : Fin 3 ↦ H)} :
    u ∈ MonotoneOperator.zeroSet (dyBlockOp A₁ A₂ B τ α) ↔
      u 0 = u 1 ∧ ∃ a₁ ∈ A₁ (u 0), ∃ a₂ ∈ A₂ (u 0),
        u 2 = (1 + α) • u 0 + τ • a₁ ∧ a₁ + a₂ + B (u 0) = 0 := by
  rw [MonotoneOperator.mem_zeroSet_iff, mem_dyBlockOp_iff]
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, h0, h1, h2⟩
    have h01 : u 0 = u 1 := sub_eq_zero.mp (by simpa using h2.symm)
    rw [← h01] at ha₂ h1 h0
    have hq : u 2 = (1 + α) • u 0 + τ • a₁ := by
      have hz : (0 : H) = α • u 0 + τ • a₁ + u 0 - u 2 := h0
      rw [add_smul, one_smul]
      calc u 2 = u 2 + (α • u 0 + τ • a₁ + u 0 - u 2) := by rw [← hz, add_zero]
        _ = u 0 + α • u 0 + τ • a₁ := by abel
    have hsum_τ : τ • (a₁ + a₂ + B (u 0)) = 0 := by
      have hz : (0 : H) = -(1 + 2 * α) • u 0 + τ • B (u 0) + α • u 0 + τ • a₂ + u 2 := h1
      rw [hq] at hz
      have hid : -(1 + 2 * α) • u 0 + τ • B (u 0) + α • u 0 + τ • a₂ +
          ((1 + α) • u 0 + τ • a₁) = τ • (a₁ + a₂ + B (u 0)) := by
        module
      rwa [hid, eq_comm] at hz
    have hsum : a₁ + a₂ + B (u 0) = 0 := (smul_eq_zero.mp hsum_τ).resolve_left hτ
    exact ⟨h01, a₁, ha₁, a₂, ha₂, hq, hsum⟩
  · rintro ⟨h01, a₁, ha₁, a₂, ha₂, hq, hsum⟩
    refine ⟨a₁, ha₁, a₂, ?_, ?_, ?_, ?_⟩
    · rwa [← h01]
    · change 0 = α • u 0 + τ • a₁ + u 1 - u 2
      rw [← h01, hq]
      module
    · change 0 = -(1 + 2 * α) • u 0 + τ • B (u 0) + α • u 1 + τ • a₂ + u 2
      have hsum_τ : τ • (a₁ + a₂ + B (u 0)) = 0 := by rw [hsum, smul_zero]
      rw [← h01, hq]
      calc (0 : H) = τ • (a₁ + a₂ + B (u 0)) := hsum_τ.symm
        _ = -(1 + 2 * α) • u 0 + τ • B (u 0) + α • u 0 + τ • a₂ +
            ((1 + α) • u 0 + τ • a₁) := by module
    · change 0 = u 0 - u 1
      rw [h01, sub_self]

/-- Every zero `u` of `dyBlockOp A₁ A₂ B τ α` (`τ ≠ 0`) projects via `u 0 = u 1` to a zero of
`A₁ + A₂ + B`. -/
theorem mem_zeroSet_of_mem_zeroSet_dyBlockOp {A₁ A₂ : H → Set H} {B : H → H} {τ α : ℝ}
    (hτ : τ ≠ 0) {u : PiLp 2 (fun _ : Fin 3 ↦ H)}
    (hu : u ∈ MonotoneOperator.zeroSet (dyBlockOp A₁ A₂ B τ α)) :
    u 0 = u 1 ∧
      u 0 ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
        (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun B))) := by
  obtain ⟨h01, a₁, ha₁, a₂, ha₂, _, hsum⟩ := (mem_zeroSet_dyBlockOp_iff hτ).mp hu
  refine ⟨h01, MonotoneOperator.mem_zeroSet_iff.mpr ?_⟩
  refine MonotoneOperator.mem_opAdd_iff.mpr ⟨a₁, ha₁, a₂ + B (u 0),
    MonotoneOperator.mem_opAdd_iff.mpr ⟨a₂, ha₂, B (u 0), rfl, rfl⟩, ?_⟩
  simpa [add_assoc] using hsum

/-- Lifting any zero of `A₁ + A₂ + B` to a zero of `dyBlockOp A₁ A₂ B τ α`. -/
theorem exists_mem_zeroSet_dyBlockOp_of_mem_zeroSet {A₁ A₂ : H → Set H} {B : H → H} {τ α : ℝ}
    (hτ : τ ≠ 0) {x : H}
    (hx : x ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
      (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun B)))) :
    ∃ q : H, dyVec x x q ∈ MonotoneOperator.zeroSet (dyBlockOp A₁ A₂ B τ α) := by
  obtain ⟨a₁, ha₁, _, ⟨a₂, ha₂, _, hB, rfl⟩, hsum⟩ :=
    MonotoneOperator.mem_opAdd_iff.mp (MonotoneOperator.mem_zeroSet_iff.mp hx)
  rw [MonotoneOperator.mem_ofFun_iff] at hB
  subst hB
  refine ⟨(1 + α) • x + τ • a₁, (mem_zeroSet_dyBlockOp_iff hτ).mpr ?_⟩
  refine ⟨rfl, a₁, ha₁, a₂, ha₂, rfl, ?_⟩
  simpa [add_assoc] using hsum

/-- Nonemptiness equivalence between `zeroSet (dyBlockOp A₁ A₂ B τ α)` and
`zeroSet (A₁ + A₂ + B)` for `τ ≠ 0`. -/
theorem nonempty_zeroSet_dyBlockOp_iff {A₁ A₂ : H → Set H} {B : H → H} {τ α : ℝ} (hτ : τ ≠ 0) :
    (MonotoneOperator.zeroSet (dyBlockOp A₁ A₂ B τ α)).Nonempty ↔
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
        (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun B)))).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u 0, (mem_zeroSet_of_mem_zeroSet_dyBlockOp hτ hu).2⟩
  · rintro ⟨x, hx⟩
    obtain ⟨q, hq⟩ := exists_mem_zeroSet_dyBlockOp_of_mem_zeroSet hτ hx
    exact ⟨dyVec x x q, hq⟩

private lemma dy_shift_inner_identity {α β τ : ℝ} (hβ : β ≠ 0) (hrel : τ * β = 4 * α)
    (dx₁ dx₂ dq dB : H) :
    ⟪α • dx₁ + dx₂ - dq, dx₁⟫_ℝ +
        ⟪-(1 + 2 * α) • dx₁ + τ • dB + α • dx₂ + dq, dx₂⟫_ℝ +
        ⟪dx₁ - dx₂, dq⟫_ℝ =
      α * ‖(dx₁ - dx₂) - (2 / β) • dB‖ ^ 2 + τ * (⟪dB, dx₁⟫_ℝ - (1 / β) * ‖dB‖ ^ 2) := by
  have hsq : ‖(dx₁ - dx₂) - (2 / β) • dB‖ ^ 2 =
      ‖dx₁‖ ^ 2 - 2 * ⟪dx₁, dx₂⟫_ℝ + ‖dx₂‖ ^ 2 -
        2 * (2 / β) * (⟪dB, dx₁⟫_ℝ - ⟪dB, dx₂⟫_ℝ) + (2 / β) ^ 2 * ‖dB‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, inner_sub_left, real_inner_comm dx₁ dB, real_inner_comm dx₂ dB]
    ring
  rw [hsq]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, neg_smul, inner_neg_left,
    real_inner_self_eq_norm_sq, real_inner_comm dx₁ dx₂, real_inner_comm dq dx₁,
    real_inner_comm dq dx₂]
  have hα : α = τ * β / 4 := by linarith
  rw [hα]
  field_simp [hβ]
  ring

/-- Monotonicity of the single-valued perturbation `dyShiftOp B τ α` whenever `B` is
`(1 / β)`-cocoercive (`0 < β`), `0 ≤ α`, `0 ≤ τ`, and `τ * β = 4 * α`. -/
theorem isMonotoneOperator_dyShiftOp {B : H → H} {β τ α : ℝ}
    (hβ : 0 < β) (hB : IsCocoercive (1 / β) B) (hα : 0 ≤ α) (hτ : 0 ≤ τ)
    (hrel : τ * β = 4 * α) :
    IsMonotoneOperator (dyShiftOp B τ α) := by
  rw [isMonotoneOperator_iff]
  intro u v
  rw [dy_inner_apply]
  have h0 : (dyShiftOp B τ α u - dyShiftOp B τ α v) 0 =
      α • (u 0 - v 0) + (u 1 - v 1) - (u 2 - v 2) := by
    change (dyShiftOp B τ α u) 0 - (dyShiftOp B τ α v) 0 = _
    simp only [dyShiftOp_def, dyVec_zero]; module
  have h1 : (dyShiftOp B τ α u - dyShiftOp B τ α v) 1 =
      -(1 + 2 * α) • (u 0 - v 0) + τ • (B (u 0) - B (v 0)) +
        α • (u 1 - v 1) + (u 2 - v 2) := by
    change (dyShiftOp B τ α u) 1 - (dyShiftOp B τ α v) 1 = _
    simp only [dyShiftOp_def, dyVec_one]; module
  have h2 : (dyShiftOp B τ α u - dyShiftOp B τ α v) 2 = (u 0 - v 0) - (u 1 - v 1) := by
    change (dyShiftOp B τ α u) 2 - (dyShiftOp B τ α v) 2 = _
    simp only [dyShiftOp_def, dyVec_two]; module
  change 0 ≤ ⟪(dyShiftOp B τ α u - dyShiftOp B τ α v) 0, u 0 - v 0⟫_ℝ +
      ⟪(dyShiftOp B τ α u - dyShiftOp B τ α v) 1, u 1 - v 1⟫_ℝ +
      ⟪(dyShiftOp B τ α u - dyShiftOp B τ α v) 2, u 2 - v 2⟫_ℝ
  rw [h0, h1, h2, dy_shift_inner_identity hβ.ne' hrel (u 0 - v 0) (u 1 - v 1) (u 2 - v 2)
    (B (u 0) - B (v 0))]
  have hB_in : 0 ≤ ⟪B (u 0) - B (v 0), u 0 - v 0⟫_ℝ - (1 / β) * ‖B (u 0) - B (v 0)‖ ^ 2 :=
    sub_nonneg.mpr (hB (u 0) (v 0))
  exact add_nonneg (mul_nonneg hα (sq_nonneg _)) (mul_nonneg hτ hB_in)

/-- Global Lipschitz continuity of `dyShiftOp B τ α` when `B` is `(1 / β)`-cocoercive (`0 < β`).
-/
theorem exists_lipschitzWith_dyShiftOp {B : H → H} {β : ℝ} (hβ : 0 < β)
    (hB : IsCocoercive (1 / β) B) (τ α : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (dyShiftOp B τ α) := by
  have hB_lip : ∀ x y : H, ‖B x - B y‖ ≤ β * ‖x - y‖ := fun x y ↦ by
    have hl := hB.norm_sub_le (one_div_pos.mpr hβ) x y
    simpa [one_div, inv_inv] using hl
  let c₀ : ℝ := |α| + 2
  let c₁ : ℝ := |1 + 2 * α| + |τ| * β + |α| + 1
  let c₂ : ℝ := 2
  let K : ℝ≥0 := Real.toNNReal (Real.sqrt (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2))
  refine ⟨K, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hcoord : ∀ i : Fin 3, ‖u i - v i‖ ≤ ‖u - v‖ := fun i ↦ PiLp.norm_apply_le (u - v) i
  have hd0 : ‖(dyShiftOp B τ α u) 0 - (dyShiftOp B τ α v) 0‖ ≤ c₀ * ‖u - v‖ := by
    simp only [dyShiftOp_def, dyVec_zero]
    have hrew : (α • u 0 + u 1 - u 2) - (α • v 0 + v 1 - v 2) =
        α • (u 0 - v 0) + (u 1 - v 1) - (u 2 - v 2) := by module
    rw [hrew]
    calc ‖α • (u 0 - v 0) + (u 1 - v 1) - (u 2 - v 2)‖
        ≤ ‖α • (u 0 - v 0) + (u 1 - v 1)‖ + ‖u 2 - v 2‖ := norm_sub_le _ _
      _ ≤ (‖α • (u 0 - v 0)‖ + ‖u 1 - v 1‖) + ‖u 2 - v 2‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = |α| * ‖u 0 - v 0‖ + ‖u 1 - v 1‖ + ‖u 2 - v 2‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |α| * ‖u - v‖ + ‖u - v‖ + ‖u - v‖ :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hcoord 0) (abs_nonneg α))
            (hcoord 1)) (hcoord 2)
      _ = c₀ * ‖u - v‖ := by dsimp only [c₀]; ring
  have hd1 : ‖(dyShiftOp B τ α u) 1 - (dyShiftOp B τ α v) 1‖ ≤ c₁ * ‖u - v‖ := by
    simp only [dyShiftOp_def, dyVec_one]
    have hrew : (-(1 + 2 * α) • u 0 + τ • B (u 0) + α • u 1 + u 2) -
          (-(1 + 2 * α) • v 0 + τ • B (v 0) + α • v 1 + v 2) =
        -(1 + 2 * α) • (u 0 - v 0) + τ • (B (u 0) - B (v 0)) +
          α • (u 1 - v 1) + (u 2 - v 2) := by
      module
    rw [hrew]
    calc ‖-(1 + 2 * α) • (u 0 - v 0) + τ • (B (u 0) - B (v 0)) +
            α • (u 1 - v 1) + (u 2 - v 2)‖
        ≤ ‖-(1 + 2 * α) • (u 0 - v 0) + τ • (B (u 0) - B (v 0)) + α • (u 1 - v 1)‖ +
            ‖u 2 - v 2‖ := norm_add_le _ _
      _ ≤ (‖-(1 + 2 * α) • (u 0 - v 0) + τ • (B (u 0) - B (v 0))‖ +
            ‖α • (u 1 - v 1)‖) + ‖u 2 - v 2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖-(1 + 2 * α) • (u 0 - v 0)‖ + ‖τ • (B (u 0) - B (v 0))‖) +
            ‖α • (u 1 - v 1)‖) + ‖u 2 - v 2‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = |1 + 2 * α| * ‖u 0 - v 0‖ + |τ| * ‖B (u 0) - B (v 0)‖ +
            |α| * ‖u 1 - v 1‖ + ‖u 2 - v 2‖ := by
          rw [neg_smul, norm_neg, norm_smul, norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |1 + 2 * α| * ‖u - v‖ + |τ| * (β * ‖u 0 - v 0‖) +
            |α| * ‖u - v‖ + ‖u - v‖ := by
          gcongr
          · exact hcoord 0
          · exact hB_lip (u 0) (v 0)
          · exact hcoord 1
          · exact hcoord 2
      _ ≤ |1 + 2 * α| * ‖u - v‖ + |τ| * (β * ‖u - v‖) +
            |α| * ‖u - v‖ + ‖u - v‖ := by
          gcongr; exact hcoord 0
      _ = c₁ * ‖u - v‖ := by dsimp only [c₁]; ring
  have hd2 : ‖(dyShiftOp B τ α u) 2 - (dyShiftOp B τ α v) 2‖ ≤ c₂ * ‖u - v‖ := by
    simp only [dyShiftOp_def, dyVec_two]
    have hrew : (u 0 - u 1) - (v 0 - v 1) = (u 0 - v 0) - (u 1 - v 1) := by abel
    rw [hrew]
    calc ‖(u 0 - v 0) - (u 1 - v 1)‖ ≤ ‖u 0 - v 0‖ + ‖u 1 - v 1‖ := norm_sub_le _ _
      _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add (hcoord 0) (hcoord 1)
      _ = c₂ * ‖u - v‖ := by dsimp only [c₂]; ring
  have hsq : ‖dyShiftOp B τ α u - dyShiftOp B τ α v‖ ^ 2 ≤
      (Real.sqrt (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) * ‖u - v‖) ^ 2 := by
    rw [dy_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have h0' := pow_le_pow_left₀ (norm_nonneg _) hd0 2
    have h1' := pow_le_pow_left₀ (norm_nonneg _) hd1 2
    have h2' := pow_le_pow_left₀ (norm_nonneg _) hd2 2
    change ‖(dyShiftOp B τ α u) 0 - (dyShiftOp B τ α v) 0‖ ^ 2 +
        ‖(dyShiftOp B τ α u) 1 - (dyShiftOp B τ α v) 1‖ ^ 2 +
        ‖(dyShiftOp B τ α u) 2 - (dyShiftOp B τ α v) 2‖ ^ 2 ≤ _
    nlinarith
  have hle := le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  simpa only [K, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using hle

variable [CompleteSpace H]

private lemma isMaximalMonotone_opAdd_ofFun_of_lipschitzWith {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : E → Set E} (hA : MonotoneOperator.IsMaximalMonotone A)
    {G : E → E} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith K G) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun G)) := by
  have hmono : MonotoneOperator.IsSetMonotone
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun G)) :=
    MonotoneOperator.isSetMonotone_opAdd hA.isSetMonotone
      (MonotoneOperator.isSetMonotone_ofFun_iff.mpr hG_mono)
  let γ : ℝ := ((K : ℝ) + 1)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (by positivity)
  have hγK_lt : γ * (K : ℝ) < 1 := by
    dsimp only [γ]
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  let q : ℝ≥0 := ⟨γ * (K : ℝ), mul_nonneg hγ_pos.le K.coe_nonneg⟩
  have hq_lt : q < 1 := by exact_mod_cast hγK_lt
  have hsurj : ∀ y : E, ∃ x : E,
      y - x ∈ MonotoneOperator.opSmul γ
        (MonotoneOperator.opAdd A (MonotoneOperator.ofFun G)) x := by
    intro y
    let Φ : E → E := fun x ↦ MonotoneOperator.resolvent A γ (y - γ • G x)
    have hΦ_lip : LipschitzWith q Φ := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      have hres := (hA.isFirmlyNonexpansive_resolvent hγ_pos).lipschitzWith_one.dist_le_mul
        (y - γ • G x₁) (y - γ • G x₂)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hres
      have hsub : (y - γ • G x₁) - (y - γ • G x₂) = -(γ • (G x₁ - G x₂)) := by
        rw [smul_sub]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le] at hres
      have hG := hG_lip.dist_le_mul x₁ x₂
      rw [dist_eq_norm, dist_eq_norm] at hG
      change dist (Φ x₁) (Φ x₂) ≤ (γ * (K : ℝ)) * dist x₁ x₂
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖Φ x₁ - Φ x₂‖ ≤ γ * ‖G x₁ - G x₂‖ := hres
        _ ≤ γ * ((K : ℝ) * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hG hγ_pos.le
        _ = (γ * (K : ℝ)) * ‖x₁ - x₂‖ := by ring
    have hcontr : ContractingWith q Φ := ⟨hq_lt, hΦ_lip⟩
    let x : E := hcontr.fixedPoint Φ
    have hx_fix : Φ x = x := hcontr.fixedPoint_isFixedPt
    have hmemA : γ⁻¹ • ((y - γ • G x) - x) ∈ A x := by
      have h := hA.sub_resolvent_mem hγ_pos (y - γ • G x)
      change γ⁻¹ • ((y - γ • G x) - Φ x) ∈ A (Φ x) at h
      rwa [hx_fix] at h
    refine ⟨x, γ⁻¹ • ((y - γ • G x) - x) + G x,
      ⟨γ⁻¹ • ((y - γ • G x) - x), hmemA, G x, rfl, rfl⟩, ?_⟩
    dsimp only
    rw [smul_add, smul_inv_smul₀ hγ_pos.ne']
    abel
  have hmax_scaled : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opSmul γ (MonotoneOperator.opAdd A (MonotoneOperator.ofFun G))) :=
    (MonotoneOperator.isSetMonotone_opSmul hγ_pos.le hmono).isMaximalMonotone_of_surjective_id_add
      hsurj
  have hback := hmax_scaled.opSmul (inv_pos.mpr hγ_pos)
  rwa [MonotoneOperator.opSmul_smul, inv_mul_cancel₀ hγ_pos.ne',
    MonotoneOperator.opSmul_one] at hback

/-- Maximal monotonicity of the Davis–Yin block operator `dyBlockOp A₁ A₂ B τ α` when `A₁, A₂`
are maximally monotone, `B` is `(1/β)`-cocoercive (`0 < β`), `0 ≤ α`, `0 < τ`, and `τ * β = 4 * α`.
-/
theorem isMaximalMonotone_dyBlockOp {A₁ A₂ : H → Set H} {B : H → H} {β τ α : ℝ}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hβ : 0 < β) (hB : IsCocoercive (1 / β) B) (hα : 0 ≤ α) (hτ : 0 < τ)
    (hrel : τ * β = 4 * α) :
    MonotoneOperator.IsMaximalMonotone (dyBlockOp A₁ A₂ B τ α) := by
  have hdiag : MonotoneOperator.IsMaximalMonotone (dyDiagOp A₁ A₂ τ) := by
    rw [dyDiagOp_def]
    refine MonotoneOperator.IsMaximalMonotone.prodOp fun i ↦ ?_
    fin_cases i
    · exact hA₁.opSmul hτ
    · exact hA₂.opSmul hτ
    · exact MonotoneOperator.isMaximalMonotone_zero
  obtain ⟨K, hK⟩ := exists_lipschitzWith_dyShiftOp hβ hB τ α
  exact isMaximalMonotone_opAdd_ofFun_of_lipschitzWith hdiag
    (isMonotoneOperator_dyShiftOp hβ hB hα hτ.le hrel) hK

/-- Explicit single-valued inverse `(M + A)⁻¹(y)` of `M + dyBlockOp A₁ A₂ B τ α` for
`τ = (1 + α) * γ` (`γ > 0`, `0 ≤ α`). -/
noncomputable def dyPrecondInv (A₁ A₂ : H → Set H) (B : H → H) (γ α : ℝ)
    (y : PiLp 2 (fun _ : Fin 3 ↦ H)) : PiLp 2 (fun _ : Fin 3 ↦ H) :=
  let x₁ := MonotoneOperator.resolvent A₁ γ ((1 + α)⁻¹ • y 0)
  let x₂ := MonotoneOperator.resolvent A₂ γ ((2 : ℝ) • x₁ - γ • B x₁ + (1 + α)⁻¹ • y 1)
  let q := y 2 - (2 : ℝ) • x₁ + (2 : ℝ) • x₂
  dyVec x₁ x₂ q

omit [CompleteSpace H] in
/-- Definitional unfolding of `dyPrecondInv`. -/
theorem dyPrecondInv_def (A₁ A₂ : H → Set H) (B : H → H) (γ α : ℝ)
    (y : PiLp 2 (fun _ : Fin 3 ↦ H)) :
    dyPrecondInv A₁ A₂ B γ α y =
      let x₁ := MonotoneOperator.resolvent A₁ γ ((1 + α)⁻¹ • y 0)
      let x₂ := MonotoneOperator.resolvent A₂ γ ((2 : ℝ) • x₁ - γ • B x₁ + (1 + α)⁻¹ • y 1)
      let q := y 2 - (2 : ℝ) • x₁ + (2 : ℝ) • x₂
      dyVec x₁ x₂ q :=
  rfl

/-- Exact graph characterization of `(dyPrecondM + dyBlockOp A₁ A₂ B τ α)⁻¹`: when
`τ = (1 + α) * γ` with `γ > 0` and `1 + α ≠ 0`, `y ∈ precondMap dyPrecondM (dyBlockOp ...) u`
if and only if `u = dyPrecondInv A₁ A₂ B γ α y`. -/
theorem mem_precondMap_dyPrecondM_iff {A₁ A₂ : H → Set H} {B : H → H} {γ τ α : ℝ}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hγ : 0 < γ) (h1α : 1 + α ≠ 0) (hτ : τ = (1 + α) * γ)
    {u y : PiLp 2 (fun _ : Fin 3 ↦ H)} :
    y ∈ precondMap dyPrecondM (dyBlockOp A₁ A₂ B τ α) u ↔
      u = dyPrecondInv A₁ A₂ B γ α y := by
  subst hτ
  rw [mem_precondMap_iff, mem_dyBlockOp_iff]
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, h0, h1, h2⟩
    change y 0 - (dyPrecondM u) 0 = _ at h0
    change y 1 - (dyPrecondM u) 1 = _ at h1
    change y 2 - (dyPrecondM u) 2 = _ at h2
    simp only [dyPrecondM_apply, dyVec_zero, dyVec_one, dyVec_two] at h0 h1 h2
    have hx₁ : u 0 = MonotoneOperator.resolvent A₁ γ ((1 + α)⁻¹ • y 0) := by
      refine (hA₁.eq_resolvent_iff hγ).mpr ⟨a₁, ha₁, ?_⟩
      have hy0 : y 0 = (1 + α) • (u 0 + γ • a₁) := by
        have hstep : y 0 = (u 0 - u 1 + u 2) +
            (α • u 0 + ((1 + α) * γ) • a₁ + u 1 - u 2) := by
          rw [← h0, add_sub_cancel]
        rw [hstep]
        module
      rw [hy0, inv_smul_smul₀ h1α]
    have hx₂ : u 1 = MonotoneOperator.resolvent A₂ γ
        ((2 : ℝ) • u 0 - γ • B (u 0) + (1 + α)⁻¹ • y 1) := by
      refine (hA₂.eq_resolvent_iff hγ).mpr ⟨a₂, ha₂, ?_⟩
      have hy1 : y 1 = (1 + α) • (-(2 : ℝ) • u 0 + γ • B (u 0) + u 1 + γ • a₂) := by
        have hstep : y 1 = -(u 0 - u 1 + u 2) +
            (-(1 + 2 * α) • u 0 + ((1 + α) * γ) • B (u 0) + α • u 1 +
              ((1 + α) * γ) • a₂ + u 2) := by
          rw [← h1, add_sub_cancel]
        rw [hstep]
        module
      rw [hy1, inv_smul_smul₀ h1α]
      module
    have hq : u 2 = y 2 - (2 : ℝ) • u 0 + (2 : ℝ) • u 1 := by
      have hstep : y 2 = (u 0 - u 1) + (u 0 - u 1 + u 2) := eq_add_of_sub_eq h2
      rw [hstep]
      module
    refine dy_piLp_ext hx₁ ?_ ?_
    · rw [dyPrecondInv_def, dyVec_one, ← hx₁]; exact hx₂
    · rw [dyPrecondInv_def, dyVec_two, ← hx₁, ← hx₂]; exact hq
  · rintro rfl
    set x₁ := MonotoneOperator.resolvent A₁ γ ((1 + α)⁻¹ • y 0)
    set x₂ := MonotoneOperator.resolvent A₂ γ ((2 : ℝ) • x₁ - γ • B x₁ + (1 + α)⁻¹ • y 1)
    set q := y 2 - (2 : ℝ) • x₁ + (2 : ℝ) • x₂
    obtain ⟨a₁, ha₁, heq₁⟩ := hA₁.resolvent_spec hγ ((1 + α)⁻¹ • y 0)
    obtain ⟨a₂, ha₂, heq₂⟩ := hA₂.resolvent_spec hγ ((2 : ℝ) • x₁ - γ • B x₁ + (1 + α)⁻¹ • y 1)
    change x₁ + γ • a₁ = (1 + α)⁻¹ • y 0 at heq₁
    change x₂ + γ • a₂ = (2 : ℝ) • x₁ - γ • B x₁ + (1 + α)⁻¹ • y 1 at heq₂
    have hy0 : y 0 = (1 + α) • (x₁ + γ • a₁) := by
      have hmul := congrArg (fun z : H ↦ (1 + α) • z) heq₁
      dsimp only at hmul
      rw [smul_inv_smul₀ h1α] at hmul
      exact hmul.symm
    have hy1 : y 1 = (1 + α) • (x₂ + γ • a₂ - (2 : ℝ) • x₁ + γ • B x₁) := by
      have hmul := congrArg (fun z : H ↦ (1 + α) • z) heq₂
      dsimp only at hmul
      rw [smul_add, smul_add, smul_inv_smul₀ h1α] at hmul
      calc y 1 = (1 + α) • x₂ + (1 + α) • γ • a₂ - (1 + α) • ((2 : ℝ) • x₁ - γ • B x₁) :=
            eq_sub_of_add_eq' hmul.symm
        _ = (1 + α) • (x₂ + γ • a₂ - (2 : ℝ) • x₁ + γ • B x₁) := by module
    refine ⟨a₁, ha₁, a₂, ha₂, ?_, ?_, ?_⟩
    · change y 0 - (dyPrecondM (dyVec x₁ x₂ q)) 0 =
          α • x₁ + ((1 + α) * γ) • a₁ + x₂ - q
      simp only [dyPrecondM_apply, dyVec_zero, dyVec_one, dyVec_two]
      rw [hy0]
      module
    · change y 1 - (dyPrecondM (dyVec x₁ x₂ q)) 1 =
          -(1 + 2 * α) • x₁ + ((1 + α) * γ) • B x₁ + α • x₂ + ((1 + α) * γ) • a₂ + q
      simp only [dyPrecondM_apply, dyVec_zero, dyVec_one, dyVec_two]
      rw [hy1]
      module
    · change y 2 - (dyPrecondM (dyVec x₁ x₂ q)) 2 = x₁ - x₂
      simp only [dyPrecondM_apply, dyVec_zero, dyVec_one, dyVec_two]
      dsimp only [q]
      module

/-- Admissibility of $\mathcal{M} = \mathcal{C}\mathcal{C}^*$ as a preconditioner of
`dyBlockOp A₁ A₂ B τ α` whenever `A₁, A₂` are maximally monotone, `γ > 0`, `1 + α ≠ 0`, and
`τ = (1 + α) * γ`. -/
theorem isAdmissiblePreconditioner_dyPrecondM {A₁ A₂ : H → Set H} {B : H → H} {γ τ α : ℝ}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hγ : 0 < γ) (h1α : 1 + α ≠ 0) (hτ : τ = (1 + α) * γ) :
    IsAdmissiblePreconditioner dyPrecondM (dyBlockOp A₁ A₂ B τ α) := by
  refine ⟨isPositive_comp_adjoint (dyFactorC (H := H)), fun x ↦ ?_⟩
  refine ⟨dyPrecondInv A₁ A₂ B γ α (dyPrecondM x), ?_, fun u hu ↦ ?_⟩
  · exact (mem_precondMap_dyPrecondM_iff hA₁ hA₂ hγ h1α hτ).mpr rfl
  · exact (mem_precondMap_dyPrecondM_iff hA₁ hA₂ hγ h1α hτ).mp hu

/-- Lipschitz continuity of `(dyPrecondM + dyBlockOp A₁ A₂ B τ α)⁻¹` on its domain
(`IsSingleValuedInvOn`). -/
theorem isSingleValuedInvOn_dyPrecondM {A₁ A₂ : H → Set H} {B : H → H} {β γ τ α : ℝ}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hβ : 0 < β) (hB : IsCocoercive (1 / β) B)
    (hγ : 0 < γ) (h1α : 1 + α ≠ 0) (hτ : τ = (1 + α) * γ) :
    ∃ L : ℝ≥0, IsSingleValuedInvOn dyPrecondM (dyBlockOp A₁ A₂ B τ α) L := by
  have hB_lip : ∀ x y : H, ‖B x - B y‖ ≤ β * ‖x - y‖ := fun x y ↦ by
    simpa [one_div, inv_inv] using hB.norm_sub_le (one_div_pos.mpr hβ) x y
  have hJ1 := (hA₁.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
  have hJ2 := (hA₂.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
  let c₁ : ℝ := |1 + α|⁻¹
  let c₂ : ℝ := (2 + γ * β) * c₁ + c₁
  let c₃ : ℝ := 1 + 2 * c₁ + 2 * c₂
  let L : ℝ≥0 := Real.toNNReal (Real.sqrt (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2))
  refine ⟨L, fun y₁ y₂ u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  rw [mem_precondMap_dyPrecondM_iff hA₁ hA₂ hγ h1α hτ] at hu₁ hu₂
  subst hu₁; subst hu₂
  have hyc : ∀ i : Fin 3, ‖y₁ i - y₂ i‖ ≤ ‖y₁ - y₂‖ := fun i ↦ PiLp.norm_apply_le (y₁ - y₂) i
  have hx₁ : ‖(dyPrecondInv A₁ A₂ B γ α y₁) 0 - (dyPrecondInv A₁ A₂ B γ α y₂) 0‖ ≤
      c₁ * ‖y₁ - y₂‖ := by
    simp only [dyPrecondInv_def, dyVec_zero]
    have hl := hJ1.dist_le_mul ((1 + α)⁻¹ • y₁ 0) ((1 + α)⁻¹ • y₂ 0)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hl
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (hyc 0) (inv_nonneg.mpr (abs_nonneg _)))
  have hx₂ : ‖(dyPrecondInv A₁ A₂ B γ α y₁) 1 - (dyPrecondInv A₁ A₂ B γ α y₂) 1‖ ≤
      c₂ * ‖y₁ - y₂‖ := by
    let p₁ := (dyPrecondInv A₁ A₂ B γ α y₁) 0
    let p₂ := (dyPrecondInv A₁ A₂ B γ α y₂) 0
    change ‖MonotoneOperator.resolvent A₂ γ ((2 : ℝ) • p₁ - γ • B p₁ + (1 + α)⁻¹ • y₁ 1) -
        MonotoneOperator.resolvent A₂ γ ((2 : ℝ) • p₂ - γ • B p₂ + (1 + α)⁻¹ • y₂ 1)‖ ≤
      c₂ * ‖y₁ - y₂‖
    have hl := hJ2.dist_le_mul ((2 : ℝ) • p₁ - γ • B p₁ + (1 + α)⁻¹ • y₁ 1)
      ((2 : ℝ) • p₂ - γ • B p₂ + (1 + α)⁻¹ • y₂ 1)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hl
    have hrew : ((2 : ℝ) • p₁ - γ • B p₁ + (1 + α)⁻¹ • y₁ 1) -
          ((2 : ℝ) • p₂ - γ • B p₂ + (1 + α)⁻¹ • y₂ 1) =
        (2 : ℝ) • (p₁ - p₂) - γ • (B p₁ - B p₂) + (1 + α)⁻¹ • (y₁ 1 - y₂ 1) := by
      rw [smul_sub, smul_sub, smul_sub]; abel
    rw [hrew] at hl
    have hbd : ‖(2 : ℝ) • (p₁ - p₂) - γ • (B p₁ - B p₂) + (1 + α)⁻¹ • (y₁ 1 - y₂ 1)‖ ≤
        c₂ * ‖y₁ - y₂‖ := by
      have h1 : ‖p₁ - p₂‖ ≤ c₁ * ‖y₁ - y₂‖ := hx₁
      have h2 : ‖B p₁ - B p₂‖ ≤ β * ‖p₁ - p₂‖ := hB_lip p₁ p₂
      have h3 : ‖y₁ 1 - y₂ 1‖ ≤ ‖y₁ - y₂‖ := hyc 1
      calc ‖(2 : ℝ) • (p₁ - p₂) - γ • (B p₁ - B p₂) + (1 + α)⁻¹ • (y₁ 1 - y₂ 1)‖
          ≤ ‖(2 : ℝ) • (p₁ - p₂) - γ • (B p₁ - B p₂)‖ + ‖(1 + α)⁻¹ • (y₁ 1 - y₂ 1)‖ :=
            norm_add_le _ _
        _ ≤ (‖(2 : ℝ) • (p₁ - p₂)‖ + ‖γ • (B p₁ - B p₂)‖) + ‖(1 + α)⁻¹ • (y₁ 1 - y₂ 1)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ = 2 * ‖p₁ - p₂‖ + γ * ‖B p₁ - B p₂‖ + c₁ * ‖y₁ 1 - y₂ 1‖ := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_ofNat, Real.norm_of_nonneg hγ.le,
              norm_inv, Real.norm_eq_abs]
        _ ≤ 2 * (c₁ * ‖y₁ - y₂‖) + γ * (β * (c₁ * ‖y₁ - y₂‖)) + c₁ * ‖y₁ - y₂‖ := by
            have h2' : ‖B p₁ - B p₂‖ ≤ β * (c₁ * ‖y₁ - y₂‖) :=
              h2.trans (mul_le_mul_of_nonneg_left h1 hβ.le)
            linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2),
              mul_le_mul_of_nonneg_left h2' hγ.le,
              mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (abs_nonneg (1 + α)))]
        _ = c₂ * ‖y₁ - y₂‖ := by dsimp only [c₂]; ring
    exact hl.trans hbd
  have hq : ‖(dyPrecondInv A₁ A₂ B γ α y₁) 2 - (dyPrecondInv A₁ A₂ B γ α y₂) 2‖ ≤
      c₃ * ‖y₁ - y₂‖ := by
    let p₁ := (dyPrecondInv A₁ A₂ B γ α y₁) 0
    let p₂ := (dyPrecondInv A₁ A₂ B γ α y₂) 0
    let q₁ := (dyPrecondInv A₁ A₂ B γ α y₁) 1
    let q₂ := (dyPrecondInv A₁ A₂ B γ α y₂) 1
    change ‖(y₁ 2 - (2 : ℝ) • p₁ + (2 : ℝ) • q₁) - (y₂ 2 - (2 : ℝ) • p₂ + (2 : ℝ) • q₂)‖ ≤
      c₃ * ‖y₁ - y₂‖
    have hrew : (y₁ 2 - (2 : ℝ) • p₁ + (2 : ℝ) • q₁) - (y₂ 2 - (2 : ℝ) • p₂ + (2 : ℝ) • q₂) =
        (y₁ 2 - y₂ 2) - (2 : ℝ) • (p₁ - p₂) + (2 : ℝ) • (q₁ - q₂) := by
      rw [smul_sub, smul_sub]; abel
    rw [hrew]
    calc ‖(y₁ 2 - y₂ 2) - (2 : ℝ) • (p₁ - p₂) + (2 : ℝ) • (q₁ - q₂)‖
        ≤ ‖(y₁ 2 - y₂ 2) - (2 : ℝ) • (p₁ - p₂)‖ + ‖(2 : ℝ) • (q₁ - q₂)‖ := norm_add_le _ _
      _ ≤ (‖y₁ 2 - y₂ 2‖ + ‖(2 : ℝ) • (p₁ - p₂)‖) + ‖(2 : ℝ) • (q₁ - q₂)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖y₁ 2 - y₂ 2‖ + 2 * ‖p₁ - p₂‖ + 2 * ‖q₁ - q₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_ofNat]
      _ ≤ ‖y₁ - y₂‖ + 2 * (c₁ * ‖y₁ - y₂‖) + 2 * (c₂ * ‖y₁ - y₂‖) := by
          linarith [hyc 2, mul_le_mul_of_nonneg_left hx₁ (by norm_num : (0 : ℝ) ≤ 2),
            mul_le_mul_of_nonneg_left hx₂ (by norm_num : (0 : ℝ) ≤ 2)]
      _ = c₃ * ‖y₁ - y₂‖ := by dsimp only [c₃]; ring
  have hsq : ‖dyPrecondInv A₁ A₂ B γ α y₁ - dyPrecondInv A₁ A₂ B γ α y₂‖ ^ 2 ≤
      (Real.sqrt (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) * ‖y₁ - y₂‖) ^ 2 := by
    rw [dy_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have h1' := pow_le_pow_left₀ (norm_nonneg _) hx₁ 2
    have h2' := pow_le_pow_left₀ (norm_nonneg _) hx₂ 2
    have h3' := pow_le_pow_left₀ (norm_nonneg _) hq 2
    change ‖(dyPrecondInv A₁ A₂ B γ α y₁) 0 - (dyPrecondInv A₁ A₂ B γ α y₂) 0‖ ^ 2 +
        ‖(dyPrecondInv A₁ A₂ B γ α y₁) 1 - (dyPrecondInv A₁ A₂ B γ α y₂) 1‖ ^ 2 +
        ‖(dyPrecondInv A₁ A₂ B γ α y₁) 2 - (dyPrecondInv A₁ A₂ B γ α y₂) 2‖ ^ 2 ≤ _
    nlinarith
  have hle := le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  simpa only [L, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using hle

end BlockProperties

/-! ### Inexact Davis–Yin Algorithm (Algorithm 3) and Weak Convergence -/

section InexactDavisYin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Inexact Davis–Yin iteration with relative errors** for solving
$0 \in A_1 x + A_2 x + B x$, where $B$ is $(1/\beta)$-cocoercive, $\gamma \in (0, 2/\beta)$,
$\alpha = \frac{\gamma\beta}{4 - \gamma\beta}$, and $\sigma \in [0, 1)$. -/
structure InexactDavisYinIter (A₁ A₂ : H → Set H) (B : H → H)
    (wTilde x1Tilde x2Tilde a1 : ℕ → H) (β γ σ : ℝ) : Prop where
  beta_pos : 0 < β
  gamma_pos : 0 < γ
  gamma_lt : γ < 2 / β
  sigma_nonneg : 0 ≤ σ
  sigma_lt_one : σ < 1
  a1_mem : ∀ k : ℕ, a1 (k + 1) ∈ A₁ (x1Tilde (k + 1))
  x2_eq : ∀ k : ℕ,
    x2Tilde (k + 1) = MonotoneOperator.resolvent A₂ γ
      (x1Tilde (k + 1) - γ • a1 (k + 1) - γ • B (x1Tilde (k + 1)))
  error_cond : ∀ k : ℕ,
    let α := dyAlpha γ β
    ‖x1Tilde (k + 1) + γ • a1 (k + 1) - wTilde k‖ ≤
      σ * ‖(1 + α)⁻¹ • (α • x1Tilde (k + 1) + x2Tilde (k + 1)) +
        γ • a1 (k + 1) - wTilde k‖
  update : ∀ k : ℕ,
    let α := dyAlpha γ β
    wTilde (k + 1) = wTilde k + (1 + α)⁻¹ • (x2Tilde (k + 1) - x1Tilde (k + 1))

/-- Exact equivalence between `InexactDavisYinIter` and `ReducedHPEIter` for `dyFactorC` and
`dyBlockOp A₁ A₂ B (dyTau γ β) (dyAlpha γ β)` with $\lambda_k \equiv 1$. -/
theorem InexactDavisYinIter.toReducedHPEIter {A₁ A₂ : H → Set H} {B : H → H}
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    {wTilde x1Tilde x2Tilde a1 : ℕ → H} {β γ σ : ℝ}
    (hIter : InexactDavisYinIter A₁ A₂ B wTilde x1Tilde x2Tilde a1 β γ σ) :
    let α := dyAlpha γ β
    let τ := dyTau γ β
    let w : ℕ → H := fun k ↦ (1 + α) • wTilde k
    let z : ℕ → H := fun k ↦ match k with
      | 0 => 0
      | m + 1 => x1Tilde (m + 1) - x2Tilde (m + 1)
    let qTilde : ℕ → H := fun k ↦ match k with
      | 0 => 0
      | m + 1 => α • x1Tilde (m + 1) + τ • a1 (m + 1) +
          (2 : ℝ) • x2Tilde (m + 1) - x1Tilde (m + 1)
    let uTilde : ℕ → PiLp 2 (fun _ : Fin 3 ↦ H) := fun k ↦
      dyVec (x1Tilde k) (x2Tilde k) (qTilde k)
    ReducedHPEIter dyFactorC (dyBlockOp A₁ A₂ B τ α) w z uTilde (fun _ ↦ 1) σ := by
  intro α τ w z qTilde uTilde
  obtain ⟨h1α, _, _⟩ := dyTau_mul_beta_eq hIter.beta_pos hIter.gamma_pos hIter.gamma_lt
  refine ⟨fun _ ↦ zero_lt_one, hIter.sigma_nonneg, hIter.sigma_lt_one, ?_, ?_, ?_⟩
  · intro k
    change dyFactorC (z (k + 1)) ∈ dyBlockOp A₁ A₂ B τ α (uTilde (k + 1))
    rw [dyFactorC_apply, mem_dyBlockOp_iff]
    obtain ⟨a₂, ha₂, ha₂_eq⟩ := (hA₂.eq_resolvent_iff hIter.gamma_pos).mp (hIter.x2_eq k)
    have ha₂_scaled : (1 + α) • x2Tilde (k + 1) + τ • a₂ =
        (1 + α) • x1Tilde (k + 1) - τ • a1 (k + 1) - τ • B (x1Tilde (k + 1)) := by
      have hmul := congrArg (fun v : H ↦ (1 + α) • v) ha₂_eq
      rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, ← dyTau_def] at hmul
      exact hmul
    refine ⟨a1 (k + 1), hIter.a1_mem k, a₂, ha₂, ?_, ?_, ?_⟩
    · change z (k + 1) =
          α • x1Tilde (k + 1) + τ • a1 (k + 1) + x2Tilde (k + 1) - qTilde (k + 1)
      dsimp only [z, qTilde]
      module
    · change -z (k + 1) = -(1 + 2 * α) • x1Tilde (k + 1) + τ • B (x1Tilde (k + 1)) +
          α • x2Tilde (k + 1) + τ • a₂ + qTilde (k + 1)
      dsimp only [z, qTilde]
      have htau_a2 : τ • a₂ = (1 + α) • x1Tilde (k + 1) - (1 + α) • x2Tilde (k + 1) -
          τ • a1 (k + 1) - τ • B (x1Tilde (k + 1)) := by
        calc τ • a₂ = ((1 + α) • x2Tilde (k + 1) + τ • a₂) - (1 + α) • x2Tilde (k + 1) := by abel
          _ = _ := by rw [ha₂_scaled]; abel
      rw [htau_a2]
      module
    · rfl
  · intro k
    have hleft : (1 : ℝ) • z (k + 1) + dyFactorC.adjoint (uTilde (k + 1)) - w k =
        (1 + α) • (x1Tilde (k + 1) + γ • a1 (k + 1) - wTilde k) := by
      rw [one_smul, dyFactorC_adjoint_apply]
      change z (k + 1) + (x1Tilde (k + 1) - x2Tilde (k + 1) + qTilde (k + 1)) -
          (1 + α) • wTilde k = _
      dsimp only [z, qTilde]
      rw [smul_sub, smul_add, smul_smul, ← dyTau_def]
      module
    have hright : dyFactorC.adjoint (uTilde (k + 1)) - w k =
        (1 + α) • ((1 + α)⁻¹ • (α • x1Tilde (k + 1) + x2Tilde (k + 1)) +
          γ • a1 (k + 1) - wTilde k) := by
      rw [dyFactorC_adjoint_apply]
      change (x1Tilde (k + 1) - x2Tilde (k + 1) + qTilde (k + 1)) - (1 + α) • wTilde k = _
      dsimp only [qTilde]
      rw [smul_sub, smul_add, smul_inv_smul₀ h1α.ne', smul_smul, ← dyTau_def]
      module
    rw [hleft, hright, norm_smul, norm_smul, Real.norm_of_nonneg h1α.le]
    have hmul := mul_le_mul_of_nonneg_left (hIter.error_cond k) h1α.le
    linarith
  · intro k
    change (1 + α) • wTilde (k + 1) = (1 + α) • wTilde k - (1 : ℝ) • z (k + 1)
    rw [hIter.update k, smul_add, smul_inv_smul₀ h1α.ne', one_smul]
    dsimp only [z]
    abel

/-- Full weak convergence of the inexact Davis–Yin iteration (`InexactDavisYinIter`):
$\tilde{x}_1^k$ and $\tilde{x}_2^k$ converge weakly to a common solution
$x^* \in \mathrm{zer}(A_1 + A_2 + B)$, while $\tilde{w}^k$ converges weakly to a shadow limit
$\tilde{w}^*$ satisfying $x^* = J_{\gamma A_1}(\tilde{w}^*)$. -/
theorem thm_inexact_davis_yin_with_shadow
    {A₁ A₂ : H → Set H} {B : H → H} {β γ σ : ℝ}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hB : IsCocoercive (1 / β) B)
    (hne : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
      (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun B)))).Nonempty)
    {wTilde x1Tilde x2Tilde a1 : ℕ → H}
    (hIter : InexactDavisYinIter A₁ A₂ B wTilde x1Tilde x2Tilde a1 β γ σ) :
    ∃ xStar wTildeStar : H,
      xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
        (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun B))) ∧
      xStar = MonotoneOperator.resolvent A₁ γ wTildeStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x1Tilde k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x2Tilde k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (wTilde k)) atTop (𝓝 (toWeakSpace ℝ H wTildeStar)) := by
  let α := dyAlpha γ β
  let τ := dyTau γ β
  obtain ⟨hα_pos, _⟩ := dyAlpha_pos_and_lt_one hIter.beta_pos hIter.gamma_pos hIter.gamma_lt
  obtain ⟨h1α, hτ_pos, hrel⟩ :=
    dyTau_mul_beta_eq hIter.beta_pos hIter.gamma_pos hIter.gamma_lt
  let w : ℕ → H := fun k ↦ (1 + α) • wTilde k
  let z : ℕ → H := fun k ↦ match k with
    | 0 => 0
    | m + 1 => x1Tilde (m + 1) - x2Tilde (m + 1)
  let qTilde : ℕ → H := fun k ↦ match k with
    | 0 => 0
    | m + 1 => α • x1Tilde (m + 1) + τ • a1 (m + 1) +
        (2 : ℝ) • x2Tilde (m + 1) - x1Tilde (m + 1)
  let uTilde : ℕ → PiLp 2 (fun _ : Fin 3 ↦ H) := fun k ↦
    dyVec (x1Tilde k) (x2Tilde k) (qTilde k)
  have hRed := hIter.toReducedHPEIter hA₂
  have hA_max : MonotoneOperator.IsMaximalMonotone (dyBlockOp A₁ A₂ B τ α) :=
    isMaximalMonotone_dyBlockOp hA₁ hA₂ hIter.beta_pos hB hα_pos.le hτ_pos hrel
  have hA_ne : (MonotoneOperator.zeroSet (dyBlockOp A₁ A₂ B τ α)).Nonempty :=
    (nonempty_zeroSet_dyBlockOp_iff hτ_pos.ne').mpr hne
  have hAdm := isAdmissiblePreconditioner_dyPrecondM (B := B) hA₁ hA₂ hIter.gamma_pos h1α.ne' rfl
  obtain ⟨L, hLip⟩ :=
    isSingleValuedInvOn_dyPrecondM hA₁ hA₂ hIter.beta_pos hB hIter.gamma_pos h1α.ne' rfl
  obtain ⟨wStar, _, hw_weak, hspec, huStar_zero, huTilde_weak⟩ :=
    thm_convergence_reduced_HPE hA_max hA_ne dyFactorC_injective dyFactorC_adjoint_surjective
      hAdm hRed ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
  have hu_weak := huTilde_weak L hLip
  let uStar := precondInvOp dyPrecondM (dyBlockOp A₁ A₂ B τ α) (dyFactorC wStar)
  have huStar_inv : uStar = dyPrecondInv A₁ A₂ B γ α (dyFactorC wStar) :=
    (mem_precondMap_dyPrecondM_iff hA₁ hA₂ hIter.gamma_pos h1α.ne' rfl).mp hspec
  obtain ⟨h01, hxStar_zero⟩ := mem_zeroSet_of_mem_zeroSet_dyBlockOp hτ_pos.ne' huStar_zero
  let xStar : H := uStar 0
  let wTildeStar : H := (1 + α)⁻¹ • wStar
  have hxStar_res : xStar = MonotoneOperator.resolvent A₁ γ wTildeStar := by
    change uStar 0 = _
    rw [huStar_inv, dyPrecondInv_def, dyVec_zero, dyFactorC_apply, dyVec_zero]
  let π₀ : PiLp 2 (fun _ : Fin 3 ↦ H) →L[ℝ] H := PiLp.proj 2 (fun _ : Fin 3 ↦ H) 0
  let π₁ : PiLp 2 (fun _ : Fin 3 ↦ H) →L[ℝ] H := PiLp.proj 2 (fun _ : Fin 3 ↦ H) 1
  have hx1_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x1Tilde k)) atTop
      (𝓝 (toWeakSpace ℝ H xStar)) :=
    tendsto_toWeakSpace_clm π₀ hu_weak
  have hx2_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x2Tilde k)) atTop
      (𝓝 (toWeakSpace ℝ H xStar)) := by
    change Tendsto (fun k ↦ toWeakSpace ℝ H (π₁ (uTilde k))) atTop
      (𝓝 (toWeakSpace ℝ H (uStar 0)))
    have h01' : uStar 0 = π₁ uStar := h01
    rw [h01']
    exact tendsto_toWeakSpace_clm π₁ hu_weak
  have hwTilde_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (wTilde k)) atTop
      (𝓝 (toWeakSpace ℝ H wTildeStar)) := by
    have hsm := tendsto_toWeakSpace_clm ((1 + α)⁻¹ • ContinuousLinearMap.id ℝ H) hw_weak
    refine hsm.congr fun k ↦ ?_
    change toWeakSpace ℝ H ((1 + α)⁻¹ • w k) = toWeakSpace ℝ H (wTilde k)
    dsimp only [w, α]
    rw [inv_smul_smul₀ h1α.ne']
  exact ⟨xStar, wTildeStar, hxStar_zero, hxStar_res, hx1_weak, hx2_weak, hwTilde_weak⟩

/-- **Weak convergence of the inexact Davis–Yin method**: if $A_1, A_2$ are maximally monotone,
$B$ is $(1/\beta)$-cocoercive, $0 \in A_1 x + A_2 x + B x$ admits a solution, and
`InexactDavisYinIter A₁ A₂ B wTilde x1Tilde x2Tilde a1 β γ σ` holds, then both $\{\tilde{x}_1^k\}$
and $\{\tilde{x}_2^k\}$ converge weakly to a solution of $0 \in A_1 x + A_2 x + B x$. -/
theorem thm_inexact_davis_yin
    {A₁ A₂ : H → Set H} {B : H → H} {β γ σ : ℝ}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hB : IsCocoercive (1 / β) B)
    (hne : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
      (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun B)))).Nonempty)
    {wTilde x1Tilde x2Tilde a1 : ℕ → H}
    (hIter : InexactDavisYinIter A₁ A₂ B wTilde x1Tilde x2Tilde a1 β γ σ) :
    ∃ xStar : H,
      xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
        (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun B))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x1Tilde k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x2Tilde k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, _, hxStar_zero, _, hx1, hx2, _⟩ :=
    thm_inexact_davis_yin_with_shadow hA₁ hA₂ hB hne hIter
  exact ⟨xStar, hxStar_zero, hx1, hx2⟩

end InexactDavisYin

/-! ### Exact Special Case (`σ = 0`), Eckstein–Yao Reduction (`B = 0`), and Convex Objectives -/

section SpecialCasesAndRemarks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- At $\sigma = 0$, the inexact Davis–Yin iteration (`InexactDavisYinIter`) reduces to exact
relaxed Davis–Yin splitting with relaxation factor $(1 + \alpha)^{-1} = 1 - \gamma\beta/4$. -/
theorem inexactDavisYinIter_sigma_zero {A₁ A₂ : H → Set H} {B : H → H}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    {wTilde x1Tilde x2Tilde a1 : ℕ → H} {β γ : ℝ}
    (hIter : InexactDavisYinIter A₁ A₂ B wTilde x1Tilde x2Tilde a1 β γ 0) (k : ℕ) :
    x1Tilde (k + 1) = MonotoneOperator.resolvent A₁ γ (wTilde k) ∧
      x2Tilde (k + 1) = MonotoneOperator.resolvent A₂ γ
        ((2 : ℝ) • x1Tilde (k + 1) - wTilde k - γ • B (x1Tilde (k + 1))) ∧
      wTilde (k + 1) =
        wTilde k + (1 + dyAlpha γ β)⁻¹ • (x2Tilde (k + 1) - x1Tilde (k + 1)) := by
  have herr := hIter.error_cond k
  dsimp only at herr
  rw [zero_mul] at herr
  have hzero : x1Tilde (k + 1) + γ • a1 (k + 1) - wTilde k = 0 :=
    norm_le_zero_iff.mp herr
  have heq1 : x1Tilde (k + 1) + γ • a1 (k + 1) = wTilde k := sub_eq_zero.mp hzero
  have hx1 : x1Tilde (k + 1) = MonotoneOperator.resolvent A₁ γ (wTilde k) :=
    (hA₁.eq_resolvent_iff hIter.gamma_pos).mpr ⟨a1 (k + 1), hIter.a1_mem k, heq1⟩
  have harg : x1Tilde (k + 1) - γ • a1 (k + 1) - γ • B (x1Tilde (k + 1)) =
      (2 : ℝ) • x1Tilde (k + 1) - wTilde k - γ • B (x1Tilde (k + 1)) := by
    have hga : γ • a1 (k + 1) = wTilde k - x1Tilde (k + 1) := eq_sub_of_add_eq' heq1
    rw [hga, two_smul]
    abel
  refine ⟨hx1, ?_, hIter.update k⟩
  rw [hIter.x2_eq k, harg]

omit [CompleteSpace H] in
/-- The zero map is $(1 / \beta)$-cocoercive for any $\beta \in \mathbb{R}$. -/
theorem isCocoercive_zero (β : ℝ) : IsCocoercive (1 / β) (0 : H → H) := fun _ _ ↦ by
  simp

omit [CompleteSpace H] in
/-- Setting $B = 0$ and $\alpha = 0$ in `dyBlockOp A₁ A₂ B τ α` recovers the Douglas–Rachford /
Eckstein–Yao block operator. -/
theorem mem_dyBlockOp_zero_right_zero_alpha_iff {A₁ A₂ : H → Set H} {τ : ℝ}
    {u w : PiLp 2 (fun _ : Fin 3 ↦ H)} :
    w ∈ dyBlockOp A₁ A₂ (0 : H → H) τ 0 u ↔
      ∃ a₁ ∈ A₁ (u 0), ∃ a₂ ∈ A₂ (u 1),
        w 0 = τ • a₁ + u 1 - u 2 ∧
        w 1 = -u 0 + τ • a₂ + u 2 ∧
        w 2 = u 0 - u 1 := by
  rw [mem_dyBlockOp_iff]
  simp only [zero_smul, mul_zero, add_zero, neg_smul, one_smul, Pi.zero_apply, smul_zero, zero_add]

/-- Specialization of `thm_inexact_davis_yin` to $B = 0$, recovering weak convergence for
two-operator splitting $0 \in A_1 x + A_2 x$. -/
theorem inexactDavisYin_of_zero {A₁ A₂ : H → Set H} {β γ σ : ℝ}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hne : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁ A₂)).Nonempty)
    {wTilde x1Tilde x2Tilde a1 : ℕ → H}
    (hIter : InexactDavisYinIter A₁ A₂ (0 : H → H) wTilde x1Tilde x2Tilde a1 β γ σ) :
    ∃ xStar : H,
      xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁ A₂) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x1Tilde k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x2Tilde k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hop : MonotoneOperator.opAdd A₁ (MonotoneOperator.opAdd A₂
      (MonotoneOperator.ofFun (0 : H → H))) = MonotoneOperator.opAdd A₁ A₂ := by
    funext x; ext w
    simp [MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
  have hne' : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
      (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun (0 : H → H))))).Nonempty := by
    simpa [hop] using hne
  obtain ⟨xStar, hxStar, hx1, hx2⟩ :=
    thm_inexact_davis_yin hA₁ hA₂ (isCocoercive_zero β) hne' hIter
  exact ⟨xStar, hop ▸ hxStar, hx1, hx2⟩

/-- Baillon–Haddad cocoercivity for convex smooth objectives: if $g : H \to \mathbb{R}$ is convex
with $\beta$-Lipschitz gradient $\nabla g$ ($\beta > 0$), then $\nabla g$ is
$(1 / \beta)$-cocoercive. -/
theorem isCocoercive_gradient_of_convexOn_lipschitz {g : H → ℝ} {β : ℝ} (hβ : 0 < β)
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_grad : ∀ x : H, HasGradientAt g (gradient g x) x)
    (hg_lip : ∀ x y : H, ‖gradient g x - gradient g y‖ ≤ β * ‖x - y‖) :
    IsCocoercive (1 / β) (gradient g) :=
  (baillon_haddad_isCocoercive_iff_of_hasGradientAt hβ hg_grad).mp ⟨hg_conv, hg_lip⟩

/-- Optimality-to-zero equivalence for composite convex minimization: for proper convex
$f_1, f_2 : H \to \overline{\mathbb{R}}$ satisfying Rockafellar's qualification and convex
differentiable $g : H \to \mathbb{R}$, $x^* \in \mathrm{zer}(\partial f_1 + \partial f_2 +
\nabla g)$ if and only if $x^*$ globally minimizes $f_1 + f_2 + g$. -/
theorem mem_zeroSet_subdifferential_add_iff_isMinOn
    {f₁ f₂ : H → EReal} {g : H → ℝ}
    (hf₁_prop : VariationalAnalysis.IsProperPotential f₁)
    (hf₁_conv : Convex ℝ {p : H × ℝ | f₁ p.1 ≤ p.2})
    (hf₂_prop : VariationalAnalysis.IsProperPotential f₂)
    (hf₂_conv : Convex ℝ {p : H × ℝ | f₂ p.1 ≤ p.2})
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_grad : ∀ x : H, HasGradientAt g (gradient g x) x)
    (hqual : ∃ x₀ : H, f₁ x₀ ≠ ⊤ ∧ f₂ x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, f₂ w ≤ M)
    {xStar : H} :
    xStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f₁)
        (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f₂)
          (MonotoneOperator.ofFun (gradient g)))) ↔
      IsMinOn (fun x : H ↦ f₁ x + f₂ x + (g x : EReal)) Set.univ xStar := by
  have hf₁_bot : ∀ x, f₁ x ≠ ⊥ := hf₁_prop.ne_bot
  have hf₂_bot : ∀ x, f₂ x ≠ ⊥ := hf₂_prop.ne_bot
  have h12_prop : TauCeti.IsProper (f₁ + f₂) := by
    refine TauCeti.isProper_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · rw [Pi.add_apply, EReal.add_ne_bot_iff]; exact ⟨hf₁_bot x, hf₂_bot x⟩
    · obtain ⟨x₀, h1, h2, -⟩ := hqual
      exact ⟨x₀, EReal.add_ne_top h1 h2⟩
  have h12_conv : Convex ℝ {p : H × ℝ | (f₁ + f₂) p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hp hq ⊢
    have hft : ∀ {r : H × ℝ}, f₁ r.1 + f₂ r.1 ≤ (r.2 : EReal) →
        f₁ r.1 ≠ ⊤ ∧ f₂ r.1 ≠ ⊤ := fun {r} hr ↦
      ⟨fun htop ↦ by
        rw [htop, EReal.top_add_of_ne_bot (hf₂_bot r.1)] at hr
        exact (not_le_of_gt (EReal.coe_lt_top r.2)) hr,
      fun htop ↦ by
        rw [htop, EReal.add_top_of_ne_bot (hf₁_bot r.1)] at hr
        exact (not_le_of_gt (EReal.coe_lt_top r.2)) hr⟩
    obtain ⟨h1p, h2p⟩ := hft hp
    obtain ⟨h1q, h2q⟩ := hft hq
    have hle1 := TauCeti.le_coe_of_convex_epigraph hf₁_conv h1p h1q ha hb hab
    have hle2 := TauCeti.le_coe_of_convex_epigraph hf₂_conv h2p h2q ha hb hab
    have hp_real : (f₁ p.1).toReal + (f₂ p.1).toReal ≤ p.2 := by
      rw [← EReal.coe_toReal h1p (hf₁_bot p.1), ← EReal.coe_toReal h2p (hf₂_bot p.1),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
      exact hp
    have hq_real : (f₁ q.1).toReal + (f₂ q.1).toReal ≤ q.2 := by
      rw [← EReal.coe_toReal h1q (hf₁_bot q.1), ← EReal.coe_toReal h2q (hf₂_bot q.1),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
      exact hq
    refine (add_le_add hle1 hle2).trans ?_
    rw [← EReal.coe_add, show ((a • p + b • q).2 : ℝ) = a * p.2 + b * q.2 from rfl,
      EReal.coe_le_coe_iff]
    nlinarith
  have hg_fderiv : ∀ x : H, HasFDerivAt g (innerSL ℝ (gradient g x)) x := fun x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg_grad x)
  have hsum_eq : TauCeti.subdifferential (innerₗ H) (f₁ + f₂) xStar =
      TauCeti.subdifferential (innerₗ H) f₁ xStar +
        TauCeti.subdifferential (innerₗ H) f₂ xStar :=
    TauCeti.subdifferential_innerₗ_add_eq hf₁_conv hf₂_conv hf₁_bot hf₂_bot hqual xStar
  have hneg_iff : -gradient g xStar ∈ TauCeti.subdifferential (innerₗ H) (f₁ + f₂) xStar ↔
      IsMinOn (fun x : H ↦ f₁ x + f₂ x + (g x : EReal)) Set.univ xStar := by
    rw [TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
      h12_prop h12_conv hg_conv hg_fderiv xStar, isMinOn_univ_iff]
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · simpa [TauCeti.erealCompositeObj_def, Pi.add_apply, add_comm, add_left_comm, add_assoc]
        using h y
    · simpa [TauCeti.erealCompositeObj_def, Pi.add_apply, add_comm, add_left_comm, add_assoc]
        using h y
  rw [← hneg_iff, hsum_eq, MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨v₁, hv₁, _, ⟨v₂, hv₂, _, hg, rfl⟩, hsum⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hg
    subst hg
    have hv12 : v₁ + v₂ = -gradient g xStar := by
      have h0 : (v₁ + v₂) + gradient g xStar = 0 := by simpa [add_assoc] using hsum
      exact eq_neg_of_add_eq_zero_left h0
    exact hv12 ▸ Set.add_mem_add hv₁ hv₂
  · rintro ⟨v₁, hv₁, v₂, hv₂, hv12⟩
    change v₁ + v₂ = -gradient g xStar at hv12
    refine ⟨v₁, hv₁, v₂ + gradient g xStar,
      MonotoneOperator.mem_opAdd_iff.mpr ⟨v₂, hv₂, gradient g xStar, rfl, rfl⟩, ?_⟩
    rw [← add_assoc, hv12, neg_add_cancel]

/-- **Inexact Davis–Yin for convex composite optimization**: weak convergence to a global
minimizer of $\min_x f_1(x) + f_2(x) + g(x)$ for proper convex lower-semicontinuous
$f_1, f_2$ satisfying Rockafellar's qualification and convex $g : H \to \mathbb{R}$ with
$\beta$-Lipschitz gradient ($\beta > 0$). -/
theorem thm_inexact_davis_yin_convex_minimization
    {f₁ f₂ : H → EReal} {g : H → ℝ} {β γ σ : ℝ}
    (hf₁_prop : VariationalAnalysis.IsProperPotential f₁)
    (hf₁_conv : Convex ℝ {p : H × ℝ | f₁ p.1 ≤ p.2})
    (hf₁_lsc : LowerSemicontinuous f₁)
    (hf₂_prop : VariationalAnalysis.IsProperPotential f₂)
    (hf₂_conv : Convex ℝ {p : H × ℝ | f₂ p.1 ≤ p.2})
    (hf₂_lsc : LowerSemicontinuous f₂)
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hβ : 0 < β)
    (hg_grad : ∀ x : H, HasGradientAt g (gradient g x) x)
    (hg_lip : ∀ x y : H, ‖gradient g x - gradient g y‖ ≤ β * ‖x - y‖)
    (hqual : ∃ x₀ : H, f₁ x₀ ≠ ⊤ ∧ f₂ x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, f₂ w ≤ M)
    (hmin_ne : ∃ x : H, IsMinOn (fun z : H ↦ f₁ z + f₂ z + (g z : EReal)) Set.univ x)
    {wTilde x1Tilde x2Tilde a1 : ℕ → H}
    (hIter : InexactDavisYinIter
      (TauCeti.subdifferential (innerₗ H) f₁)
      (TauCeti.subdifferential (innerₗ H) f₂)
      (gradient g) wTilde x1Tilde x2Tilde a1 β γ σ) :
    ∃ xStar : H,
      IsMinOn (fun z : H ↦ f₁ z + f₂ z + (g z : EReal)) Set.univ xStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x1Tilde k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x2Tilde k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hA₁ := MonotoneOperator.isMaximalMonotone_subdifferential hf₁_prop hf₁_conv hf₁_lsc
  have hA₂ := MonotoneOperator.isMaximalMonotone_subdifferential hf₂_prop hf₂_conv hf₂_lsc
  have hB := isCocoercive_gradient_of_convexOn_lipschitz hβ hg_conv hg_grad hg_lip
  have hiff : ∀ x : H,
      x ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f₁)
          (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f₂)
            (MonotoneOperator.ofFun (gradient g)))) ↔
      IsMinOn (fun z : H ↦ f₁ z + f₂ z + (g z : EReal)) Set.univ x := fun x ↦
    mem_zeroSet_subdifferential_add_iff_isMinOn
      hf₁_prop hf₁_conv hf₂_prop hf₂_conv hg_conv hg_grad hqual
  obtain ⟨x₀, hx₀⟩ := hmin_ne
  obtain ⟨xStar, hxStar_zero, hx1, hx2⟩ :=
    thm_inexact_davis_yin hA₁ hA₂ hB ⟨x₀, (hiff x₀).mpr hx₀⟩ hIter
  exact ⟨xStar, (hiff xStar).mp hxStar_zero, hx1, hx2⟩

end SpecialCasesAndRemarks

/-! ### Nontrivial Non-Vacuity Witness -/

section Witnesses

private noncomputable def dyWitnessWTilde {H : Type*} [AddCommGroup H] [Module ℝ H] (v : H) :
    ℕ → H
  | 0 => 0
  | 1 => (27 / 40 : ℝ) • v
  | k + 2 => (5 / 8 : ℝ) • dyWitnessWTilde v (k + 1) + (3 / 4 : ℝ) • v

private noncomputable def dyWitnessX1Tilde {H : Type*} [AddCommGroup H] [Module ℝ H] (v : H) :
    ℕ → H
  | 0 => 0
  | 1 => (1 / 10 : ℝ) • v
  | k + 2 => (1 / 2 : ℝ) • dyWitnessWTilde v (k + 1)

/-- Nontrivial witness for `InexactDavisYinIter` and `thm_inexact_davis_yin` on any nontrivial
real Hilbert space $H$, with genuinely set-valued $A_2 = N_{\{v\}}$, nonzero $B = \mathrm{id}$,
strictly positive relative error at step $k = 0$, and weak convergence to the nonzero solution
$v \neq 0$. -/
theorem exists_nontrivial_inexactDavisYinIter_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A₁ A₂ : H → Set H) (B : H → H) (wTilde x1Tilde x2Tilde a1 : ℕ → H) (v : H),
      v ≠ 0 ∧
      MonotoneOperator.IsMaximalMonotone A₁ ∧
      MonotoneOperator.IsMaximalMonotone A₂ ∧
      IsCocoercive (1 / 1) B ∧
      InexactDavisYinIter A₁ A₂ B wTilde x1Tilde x2Tilde a1 1 1 (1 / 2) ∧
      0 < ‖x1Tilde 1 + (1 : ℝ) • a1 1 - wTilde 0‖ ∧
      v ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
        (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun B))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x1Tilde k)) atTop (𝓝 (toWeakSpace ℝ H v)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x2Tilde k)) atTop (𝓝 (toWeakSpace ℝ H v)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A₁ : H → Set H := MonotoneOperator.ofFun (id : H → H)
  let A₂ : H → Set H := VariationalAnalysis.convexNormalCone ({v} : Set H)
  let B : H → H := id
  have hA₁ : MonotoneOperator.IsMaximalMonotone A₁ :=
    MonotoneOperator.isMaximalMonotone_ofFun_id
  have hA₂ : MonotoneOperator.IsMaximalMonotone A₂ :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone
      ⟨v, rfl⟩ isClosed_singleton (convex_singleton v)
  have hB : IsCocoercive (1 / 1) B := fun x y ↦ by
    simp [B]
  have hres₂ : ∀ y : H, MonotoneOperator.resolvent A₂ 1 y = v := fun y ↦ by
    symm
    refine (hA₂.eq_resolvent_iff zero_lt_one).mpr ⟨y - v, ?_, by rw [one_smul]; abel⟩
    simp [A₂, VariationalAnalysis.mem_convexNormalCone_iff]
  let wTilde := dyWitnessWTilde v
  let x1Tilde := dyWitnessX1Tilde v
  let x2Tilde : ℕ → H := fun k ↦ if k = 0 then 0 else v
  let a1 : ℕ → H := x1Tilde
  have hα_val : dyAlpha 1 1 = 1 / 3 := by
    rw [dyAlpha_def]; norm_num
  have h1α_val : (1 + dyAlpha 1 1)⁻¹ = 3 / 4 := by
    rw [hα_val]; norm_num
  have hIter : InexactDavisYinIter A₁ A₂ B wTilde x1Tilde x2Tilde a1 1 1 (1 / 2) := by
    refine ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num,
      fun _ ↦ rfl, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · simp [x2Tilde, hres₂]
    · dsimp only
      rw [h1α_val, hα_val]
      cases k with
      | zero =>
        have hLHS : ‖x1Tilde 1 + (1 : ℝ) • a1 1 - wTilde 0‖ = (1 / 5 : ℝ) * ‖v‖ := by
          simp only [x1Tilde, a1, wTilde, dyWitnessX1Tilde, dyWitnessWTilde, one_smul, sub_zero]
          rw [← add_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
          norm_num
        have hRHS : ‖(3 / 4 : ℝ) • ((1 / 3 : ℝ) • x1Tilde 1 + x2Tilde 1) +
            (1 : ℝ) • a1 1 - wTilde 0‖ = (7 / 8 : ℝ) * ‖v‖ := by
          simp only [x1Tilde, x2Tilde, a1, wTilde, dyWitnessX1Tilde, dyWitnessWTilde,
            one_ne_zero, ↓reduceIte, sub_zero, smul_smul, smul_add]
          rw [← add_smul, ← add_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
          norm_num
        rw [hLHS, hRHS]
        linarith [norm_nonneg v]
      | succ m =>
        have hLHS : x1Tilde (m + 2) + (1 : ℝ) • a1 (m + 2) - wTilde (m + 1) = 0 := by
          dsimp only [x1Tilde, a1, wTilde]
          simp only [dyWitnessX1Tilde]
          module
        rw [hLHS, norm_zero]
        exact mul_nonneg (by norm_num) (norm_nonneg _)
    · dsimp only
      rw [h1α_val]
      cases k with
      | zero =>
        simp only [wTilde, x1Tilde, x2Tilde, dyWitnessWTilde, dyWitnessX1Tilde,
          one_ne_zero, ↓reduceIte, zero_add]
        module
      | succ m =>
        simp only [wTilde, x1Tilde, x2Tilde, dyWitnessWTilde, dyWitnessX1Tilde,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        module
  have hstrict : 0 < ‖x1Tilde 1 + (1 : ℝ) • a1 1 - wTilde 0‖ := by
    simp only [x1Tilde, a1, wTilde, dyWitnessX1Tilde, dyWitnessWTilde, one_smul, sub_zero]
    rw [← add_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_pos (by norm_num) (norm_pos_iff.mpr hv)
  have hv_zero : v ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
      (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun B))) := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨v, rfl, -(2 : ℝ) • v + v, MonotoneOperator.mem_opAdd_iff.mpr
      ⟨-(2 : ℝ) • v, ?_, v, rfl, rfl⟩, ?_⟩
    · simp [A₂, VariationalAnalysis.mem_convexNormalCone_iff]
    · rw [neg_smul, two_smul]; abel
  obtain ⟨xStar, _, hx1_weak, hx2_weak⟩ :=
    thm_inexact_davis_yin hA₁ hA₂ hB ⟨v, hv_zero⟩ hIter
  have hx2_ev : ∀ᶠ k in atTop, toWeakSpace ℝ H (x2Tilde k) = toWeakSpace ℝ H v := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
    simp [x2Tilde, hk0]
  have hx2_v : Tendsto (fun k ↦ toWeakSpace ℝ H (x2Tilde k)) atTop (𝓝 (toWeakSpace ℝ H v)) :=
    tendsto_const_nhds.congr' (Eventually.mono hx2_ev fun _ h ↦ h.symm)
  have hxStar_eq : xStar = v :=
    (toWeakSpace ℝ H).injective (tendsto_nhds_unique hx2_weak hx2_v)
  rw [hxStar_eq] at hx1_weak
  exact ⟨A₁, A₂, B, wTilde, x1Tilde, x2Tilde, a1, v, hv, hA₁, hA₂, hB, hIter, hstrict,
    hv_zero, hx1_weak, hx2_v⟩

end Witnesses

end Papers.arxiv_2407_05893
