module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Alomar, Tatjana Chavdarova, "On the
   Hypomonotone Class of Variational Inequalities", arXiv:2410.09182 (v2),
   https://arxiv.org/abs/2410.09182v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.Extragradient
public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone

/-!
# Variational Inequalities, Extragradient, and Hypomonotone Operators

Core definitions and foundational equivalences from Sections 1, 2, 3, and Appendix A of
Alomar and Chavdarova, *On the Hypomonotone Class of Variational Inequalities*
(`arXiv:2410.09182v2`), stated on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- **Variational inequality (`\eqref{eq:vi}`)**: `isVariationalInequalitySol_univ_iff`,
  `isVariationalInequalitySol_univ_iff_eq_zero`.
- **Extragradient algorithm (`\eqref{eq:eg}`)**: `egMid`, `egMid_def`, `egMid_eq`, `egSeq`,
  `egSeq_def`, `egSeq_zero`, `egSeq_succ`, `egMid_eq_extragradientMid`,
  `egSeq_eq_extragradientSeq`.
- **Monotonicity, hypomonotonicity, and Lipschitz continuity**: `IsMonotoneOp`, `isMonotoneOp_def`,
  `isMonotoneOp_iff`, `isMonotoneOp_iff_isMonotoneOperatorOn_univ`,
  `isMonotoneOp_iff_isSetMonotone_ofFun`, `IsHypomonotoneOp`, `isHypomonotoneOp_def`,
  `isHypomonotoneOp_iff`, `IsHypomonotone`, `isHypomonotone_def`, `isHypomonotone_iff`,
  `isMonotoneOp_iff_isHypomonotoneOp_zero`, `IsMonotoneOp.isHypomonotoneOp`,
  `isHypomonotoneOp_of_lipschitzWith`.
- **Normal matrices**: `isStarNormal_matrix_iff`.
- **Operator graph, relational inverse, and cohypomonotonicity**: `opGraph`, `opGraph_def`,
  `mem_opGraph_iff`, `singleOpGraph`, `singleOpGraph_def`, `mem_singleOpGraph_iff`, `opInv`,
  `opInv_def`, `mem_opGraph_opInv_iff`, `opGraph_opInv_eq_image_swap`,
  `not_opInv_comp_eq_id_const`, `IsCohypomonotoneOp`, `isCohypomonotoneOp_def`,
  `isCohypomonotoneOp_iff`, `isHypomonotone_iff_opInv_isCohypomonotone`.

## Source correspondence

- `\eqref{eq:vi}` (`main.tex:61-63`): `isVariationalInequalitySol_univ_iff`,
  `isVariationalInequalitySol_univ_iff_eq_zero`.
- `\eqref{eq:eg}` (`main.tex:154-160`): `egMid`, `egMid_eq`, `egSeq`, `egSeq_zero`, `egSeq_succ`,
  `egMid_eq_extragradientMid`, `egSeq_eq_extragradientSeq`.
- `\label{def:monotone}` (`main.tex:166-172`): `IsMonotoneOp`,
  `isMonotoneOp_iff_isMonotoneOperatorOn_univ`, `isMonotoneOp_iff_isSetMonotone_ofFun`.
- `\label{def:hypomonotone}` (`main.tex:180-185`): `IsHypomonotoneOp`, `IsHypomonotone`,
  `isMonotoneOp_iff_isHypomonotoneOp_zero`, `IsMonotoneOp.isHypomonotoneOp`.
- `\label{def:lip}` (`main.tex:195-200`): `isHypomonotoneOp_of_lipschitzWith`.
- `\label{def:normal}` (`main.tex:205-210`): `isStarNormal_matrix_iff`.
- `\label{def:graph}` (`main.tex:506-512`): `opGraph`, `singleOpGraph`.
- `\label{def:invese-operator}` (`main.tex:515-524`): `opInv`, `opGraph_opInv_eq_image_swap`,
  `not_opInv_comp_eq_id_const`.
- `\label{def:cohypomonotone}` (`main.tex:532-537`) & Section 2 (`main.tex:122`):
  `IsCohypomonotoneOp`, `isHypomonotone_iff_opInv_isCohypomonotone`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2410_09182

/-! ### Unconstrained Variational Inequalities and Extragradient Updates -/

section VIAndExtragradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of an unconstrained variational inequality solution (`\eqref{eq:vi}`) on
`Set.univ`: $\langle x - x^\star, F(x^\star) \rangle \ge 0$ for all $x \in H$. -/
theorem isVariationalInequalitySol_univ_iff {F : H → H} {xStar : H} :
    GameTheory.IsVariationalInequalitySol Set.univ F xStar ↔
      ∀ x : H, 0 ≤ ⟪x - xStar, F xStar⟫_ℝ := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  simp [real_inner_comm]

/-- On the whole space $H$, $x^\star$ solves the variational inequality for $F$ if and only if
$F(x^\star) = 0$. -/
theorem isVariationalInequalitySol_univ_iff_eq_zero {F : H → H} {xStar : H} :
    GameTheory.IsVariationalInequalitySol Set.univ F xStar ↔ F xStar = 0 := by
  rw [isVariationalInequalitySol_univ_iff]
  refine ⟨fun h ↦ ?_, fun h x ↦ by simp [h]⟩
  have hneg := h (xStar - F xStar)
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_self_eq_norm_sq, Left.nonneg_neg_iff] at hneg
  have hnorm : ‖F xStar‖ = 0 := by nlinarith [norm_nonneg (F xStar)]
  exact norm_eq_zero.mp hnorm

/-- Extragradient predictor step `y_{k+1} = x_k - γ • F x_k` (`\eqref{eq:eg}`). -/
def egMid (F : H → H) (γ : ℝ) (x : H) : H :=
  x - γ • F x

/-- Definitional unfolding of `egMid`. -/
theorem egMid_def (F : H → H) (γ : ℝ) :
    egMid F γ = fun x : H ↦ x - γ • F x :=
  rfl

/-- Evaluation formula for `egMid`. -/
@[simp, grind =]
theorem egMid_eq (F : H → H) (γ : ℝ) (x : H) : egMid F γ x = x - γ • F x :=
  rfl

/-- On a Hilbert space (`[CompleteSpace H]`), `egMid` coincides with
`Optimization.extragradientMid` on `Set.univ`. -/
theorem egMid_eq_extragradientMid [CompleteSpace H] (F : H → H) (γ : ℝ) (x : H) :
    egMid F γ x =
      Optimization.extragradientMid Set.univ Set.univ_nonempty isComplete_univ
        convex_univ F γ x := by
  rw [egMid_eq, Optimization.extragradientMid_apply]
  exact (GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)).symm

/-- Extragradient iterate sequence `x_k` (`\eqref{eq:eg}`) starting from `x₀` with step size `γ`. -/
def egSeq (F : H → H) (γ : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => egSeq F γ x₀ k - γ • F (egMid F γ (egSeq F γ x₀ k))

/-- Definitional unfolding of `egSeq`. -/
theorem egSeq_def (F : H → H) (γ : ℝ) (x₀ : H) :
    ∀ k : ℕ, egSeq F γ x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => egSeq F γ x₀ m - γ • F (egMid F γ (egSeq F γ x₀ m))
  | 0 => rfl
  | _ + 1 => rfl

/-- The initial extragradient iterate `egSeq F γ x₀ 0` equals `x₀`. -/
@[simp, grind =]
theorem egSeq_zero (F : H → H) (γ : ℝ) (x₀ : H) : egSeq F γ x₀ 0 = x₀ :=
  rfl

/-- The extragradient recurrence `x_{k+1} = x_k - γ • F (x_k - γ • F x_k)` (`\eqref{eq:eg}`). -/
@[simp, grind =]
theorem egSeq_succ (F : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) :
    egSeq F γ x₀ (k + 1) = egSeq F γ x₀ k - γ • F (egMid F γ (egSeq F γ x₀ k)) :=
  rfl

/-- On a Hilbert space (`[CompleteSpace H]`), `egSeq` coincides with
`Optimization.extragradientSeq` on `Set.univ`. -/
theorem egSeq_eq_extragradientSeq [CompleteSpace H] (F : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) :
    egSeq F γ x₀ k =
      Optimization.extragradientSeq Set.univ Set.univ_nonempty isComplete_univ convex_univ
        F γ x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [egSeq_succ, ih, Optimization.extragradientSeq_succ, Optimization.extragradientStep_apply,
        egMid_eq_extragradientMid]
      exact (GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)).symm

end VIAndExtragradient

/-! ### Monotone, Hypomonotone, and Lipschitz Operators -/

section MonotoneHypomonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $F : H \to H$ is *monotone* if
$\langle F(x) - F(y), x - y \rangle \ge 0$ for all $x, y \in H$. -/
def IsMonotoneOp (F : H → H) : Prop :=
  ∀ x y : H, 0 ≤ ⟪F x - F y, x - y⟫_ℝ

/-- Definitional unfolding of `IsMonotoneOp`. -/
theorem isMonotoneOp_def (F : H → H) :
    IsMonotoneOp F ↔ ∀ x y : H, 0 ≤ ⟪F x - F y, x - y⟫_ℝ :=
  Iff.rfl

/-- Unfolding characterization of `IsMonotoneOp`. -/
@[simp, grind =]
theorem isMonotoneOp_iff {F : H → H} :
    IsMonotoneOp F ↔ ∀ x y : H, 0 ≤ ⟪F x - F y, x - y⟫_ℝ :=
  Iff.rfl

/-- `IsMonotoneOp F` coincides with `GameTheory.IsMonotoneOperatorOn Set.univ F`. -/
theorem isMonotoneOp_iff_isMonotoneOperatorOn_univ {F : H → H} :
    IsMonotoneOp F ↔ GameTheory.IsMonotoneOperatorOn Set.univ F := by
  simp [isMonotoneOp_iff, GameTheory.isMonotoneOperatorOn_iff]

/-- `IsMonotoneOp F` coincides with set-valued monotonicity `MonotoneOperator.IsSetMonotone` of
`MonotoneOperator.ofFun F`. -/
theorem isMonotoneOp_iff_isSetMonotone_ofFun {F : H → H} :
    IsMonotoneOp F ↔ MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F) := by
  simp only [isMonotoneOp_iff, MonotoneOperator.isSetMonotone_iff, MonotoneOperator.mem_ofFun_iff]
  refine ⟨fun h x y u v hu hv ↦ ?_, fun h x y ↦ ?_⟩
  · subst hu; subst hv; rw [real_inner_comm]; exact h x y
  · rw [real_inner_comm]; exact h rfl rfl

/-- An operator $F : H \to H$ is *$\mu$-hypomonotone* with modulus
$\mu \ge 0$ if $\langle F(x) - F(y), x - y \rangle \ge -\mu \|x - y\|^2$ for all $x, y \in H$,
packaged over the canonical `MonotoneOperator.IsSetHypomonotone` carrier. -/
def IsHypomonotoneOp (μ : ℝ) (F : H → H) : Prop :=
  0 ≤ μ ∧ MonotoneOperator.IsSetHypomonotone μ (MonotoneOperator.ofFun F)

/-- Definitional unfolding of `IsHypomonotoneOp`. -/
theorem isHypomonotoneOp_def (μ : ℝ) (F : H → H) :
    IsHypomonotoneOp μ F ↔
      0 ≤ μ ∧ MonotoneOperator.IsSetHypomonotone μ (MonotoneOperator.ofFun F) :=
  Iff.rfl

/-- Pointwise inner-product characterization of `IsHypomonotoneOp`. -/
@[simp, grind =]
theorem isHypomonotoneOp_iff {μ : ℝ} {F : H → H} :
    IsHypomonotoneOp μ F ↔ 0 ≤ μ ∧ ∀ x y : H, -μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ := by
  simp only [isHypomonotoneOp_def, MonotoneOperator.isSetHypomonotone_iff,
    MonotoneOperator.mem_ofFun_iff, and_congr_right_iff]
  intro _
  refine ⟨fun h x y ↦ ?_, fun h x y u v hu hv ↦ ?_⟩
  · rw [real_inner_comm]; exact h rfl rfl
  · subst hu; subst hv; rw [real_inner_comm]; exact h x y

/-- An operator $F : H \to H$ is *hypomonotone* if it is
$\mu$-hypomonotone for some modulus $\mu \ge 0$. -/
def IsHypomonotone (F : H → H) : Prop :=
  ∃ μ : ℝ, IsHypomonotoneOp μ F

/-- Definitional unfolding of `IsHypomonotone`. -/
theorem isHypomonotone_def (F : H → H) :
    IsHypomonotone F ↔ ∃ μ : ℝ, IsHypomonotoneOp μ F :=
  Iff.rfl

/-- Unfolding characterization of `IsHypomonotone`. -/
@[simp, grind =]
theorem isHypomonotone_iff {F : H → H} :
    IsHypomonotone F ↔ ∃ μ : ℝ, IsHypomonotoneOp μ F :=
  Iff.rfl

/-- Monotonicity coincides with $0$-hypomonotonicity. -/
theorem isMonotoneOp_iff_isHypomonotoneOp_zero {F : H → H} :
    IsMonotoneOp F ↔ IsHypomonotoneOp 0 F := by
  simp [isMonotoneOp_iff, isHypomonotoneOp_iff]

/-- Every monotone operator is $\mu$-hypomonotone for any $\mu \ge 0$. -/
theorem IsMonotoneOp.isHypomonotoneOp {F : H → H} (hF : IsMonotoneOp F) {μ : ℝ} (hμ : 0 ≤ μ) :
    IsHypomonotoneOp μ F :=
  ⟨hμ, (isMonotoneOp_iff_isSetMonotone_ofFun.mp hF).isSetHypomonotone hμ⟩

/-- Every $L$-Lipschitz operator is $L$-hypomonotone. -/
theorem isHypomonotoneOp_of_lipschitzWith {L : ℝ≥0} {F : H → H} (hF : LipschitzWith L F) :
    IsHypomonotoneOp (L : ℝ) F :=
  ⟨L.coe_nonneg, MonotoneOperator.isSetHypomonotone_of_lipschitzWith hF⟩

end MonotoneHypomonotone

/-! ### Normal Matrices -/

section NormalMatrix

/-- A complex square matrix $A \in \mathbb{C}^{n \times n}$ satisfies `IsStarNormal A` if and only
if $A A^\dagger = A^\dagger A$. -/
theorem isStarNormal_matrix_iff {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    IsStarNormal A ↔ A * Aᴴ = Aᴴ * A := by
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose, eq_comm]

end NormalMatrix

/-! ### Operator Graph, Relational Inverse, and Cohypomonotonicity (Appendix A) -/

section GraphAndCohypomonotone

/-- The graph $\mathrm{Graph}(F) = \{(x, u) \mid u \in F(x)\}$ of a set-valued operator
$F : X \to \mathcal{P}(Y)$, identified with `MonotoneOperator.graph F`. -/
def opGraph {X Y : Type*} (F : X → Set Y) : Set (X × Y) :=
  MonotoneOperator.graph F

/-- Definitional unfolding of `opGraph`. -/
theorem opGraph_def {X Y : Type*} (F : X → Set Y) :
    opGraph F = MonotoneOperator.graph F :=
  rfl

/-- Membership characterization for `opGraph`. -/
@[simp, grind =]
theorem mem_opGraph_iff {X Y : Type*} {F : X → Set Y} {p : X × Y} :
    p ∈ opGraph F ↔ p.2 ∈ F p.1 :=
  Iff.rfl

/-- The graph $\{(x, f(x)) \mid x \in X\}$ of a single-valued operator $f : X \to Y$. -/
def singleOpGraph {X Y : Type*} (f : X → Y) : Set (X × Y) :=
  opGraph (MonotoneOperator.ofFun f)

/-- Definitional unfolding of `singleOpGraph`. -/
theorem singleOpGraph_def {X Y : Type*} (f : X → Y) :
    singleOpGraph f = opGraph (MonotoneOperator.ofFun f) :=
  rfl

/-- Membership characterization for `singleOpGraph`. -/
@[simp, grind =]
theorem mem_singleOpGraph_iff {X Y : Type*} {f : X → Y} {p : X × Y} :
    p ∈ singleOpGraph f ↔ p.2 = f p.1 :=
  Iff.rfl

/-- The relational inverse $F^{-1} : Y \to \mathcal{P}(X)$ of a set-valued operator
$F : X \to \mathcal{P}(Y)$, identified with
`MonotoneOperator.opInv F`. -/
def opInv {X Y : Type*} (F : X → Set Y) : Y → Set X :=
  MonotoneOperator.opInv F

/-- Definitional unfolding of `opInv`. -/
theorem opInv_def {X Y : Type*} (F : X → Set Y) :
    opInv F = MonotoneOperator.opInv F :=
  rfl

/-- Membership characterization for the relational inverse `opInv F`. -/
@[simp, grind =]
theorem mem_opInv_iff {X Y : Type*} {F : X → Set Y} {u : Y} {x : X} :
    x ∈ opInv F u ↔ u ∈ F x :=
  Iff.rfl

/-- Graph membership characterization for the relational inverse `opInv F`. -/
theorem mem_opGraph_opInv_iff {X Y : Type*} {F : X → Set Y} {p : Y × X} :
    p ∈ opGraph (opInv F) ↔ (p.2, p.1) ∈ opGraph F :=
  Iff.rfl

/-- The graph of $F^{-1}$ is the swap image of the graph of $F$:
$\mathrm{Graph}(F^{-1}) = \{(u, x) \mid (x, u) \in \mathrm{Graph}(F)\}$. -/
theorem opGraph_opInv_eq_image_swap {X Y : Type*} (F : X → Set Y) :
    opGraph (opInv F) = Prod.swap '' opGraph F := by
  ext ⟨u, x⟩
  simp only [mem_opGraph_opInv_iff, Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨x, u, h, rfl, rfl⟩, fun ⟨x', u', h, hx, hu⟩ ↦ hx ▸ hu ▸ h⟩

/-- Unlike function inversion, the relational composition $F^{-1} \circ F$ need not equal the
identity graph (Appendix A, line 524): for the constant zero operator on $\mathbb{R}$,
$(0, 1) \in \mathrm{Graph}(F^{-1} \circ F)$. -/
theorem not_opInv_comp_eq_id_const :
    let F : ℝ → Set ℝ := MonotoneOperator.ofFun (fun _ ↦ (0 : ℝ))
    (1 : ℝ) ∈ opInv F 0 ∧ (0 : ℝ) ≠ 1 := by
  refine ⟨?_, zero_ne_one⟩
  simp [opInv_def, MonotoneOperator.opInv_def, MonotoneOperator.ofFun_def]

/-- A set-valued operator $F : H \to \mathcal{P}(H)$ is *$\rho$-cohypomonotone* with modulus
$\rho \ge 0$ if
$\langle x - y, u - v \rangle \ge -\rho \|u - v\|^2$ for all
$(x, u), (y, v) \in \mathrm{Graph}(F)$. -/
def IsCohypomonotoneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ρ : ℝ) (F : H → Set H) : Prop :=
  0 ≤ ρ ∧ MonotoneOperator.IsSetCohypomonotone ρ F

/-- Definitional unfolding of `IsCohypomonotoneOp`. -/
theorem isCohypomonotoneOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ρ : ℝ) (F : H → Set H) :
    IsCohypomonotoneOp ρ F ↔ 0 ≤ ρ ∧ MonotoneOperator.IsSetCohypomonotone ρ F :=
  Iff.rfl

/-- Graph-point characterization of `IsCohypomonotoneOp`. -/
@[simp, grind =]
theorem isCohypomonotoneOp_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ : ℝ} {F : H → Set H} :
    IsCohypomonotoneOp ρ F ↔
      0 ≤ ρ ∧ ∀ ⦃x y u v : H⦄, (x, u) ∈ opGraph F → (y, v) ∈ opGraph F →
        -ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ :=
  Iff.rfl

/-- Section 2 equivalence (`main.tex:122`): a set-valued operator $F : H \to \mathcal{P}(H)$ is
$\rho$-hypomonotone if and only if its operator inverse $F^{-1}$ is $\rho$-cohypomonotone. -/
theorem isHypomonotone_iff_opInv_isCohypomonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ρ : ℝ) (F : H → Set H) :
    (0 ≤ ρ ∧ MonotoneOperator.IsSetHypomonotone ρ F) ↔ IsCohypomonotoneOp ρ (opInv F) := by
  rw [isCohypomonotoneOp_def, opInv_def, MonotoneOperator.isSetCohypomonotone_iff_opInv,
    MonotoneOperator.opInv_opInv]

end GraphAndCohypomonotone

end Papers.arxiv_2410_09182
