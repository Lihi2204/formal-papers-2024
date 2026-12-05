module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Boucetta, "Kenmotsu Lie groups",
   arXiv:2407.16506, https://arxiv.org/abs/2407.16506. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricLieGroup.Kahler
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Papers.arxiv_2407_16506.Defs

import PaperLib.Algebra.Lie.InvertibleDerivation

/-!
# Algebraic Structure, Classification, and Ricci Curvature of Kenmotsu Lie Algebras

Formalizes the Lie-algebraic theory of Kenmotsu Lie algebras under standard Lean axioms: the
complex-linear normal form for skew-shifted endomorphisms, the structural identities of a Kenmotsu
Lie algebra, the horizontal Kähler ideal `HorizontalIdeal` and its invertible derivation
`horizontalDeriv`, the algebraic classification via Jacobson's theorem and the Hano–Benson–Gordon
theorem, and the constant sectional curvature and Ricci curvature formulas.

## Main declarations
- `lemma_complex_skew_normal_form`: orthonormal normal form `(e_1, J e_1, ..., e_n, J e_n)` for a
  complex-linear endomorphism `D` satisfying `D + D^t = -2 Id` on a `2n`-dimensional real inner
  product space.
- `IsKenmotsuLieAlgebra.η`, `IsKenmotsuLieAlgebra.φ_ξ`, `IsKenmotsuLieAlgebra.η_φ`,
  `IsKenmotsuLieAlgebra.inner_φ_left`, `IsKenmotsuLieAlgebra.adjoint_φ_add_φ`,
  `IsKenmotsuLieAlgebra.metricLeviCivita_ξ`, `IsKenmotsuLieAlgebra.metricLeviCivita_ξ_φ`,
  `IsKenmotsuLieAlgebra.inner_metricLeviCivita_ξ`, `IsKenmotsuLieAlgebra.inner_lie_ξ`, and
  `prop_kenmotsu_algebra_identities`: fundamental algebraic identities of a Kenmotsu Lie algebra.
- `horizontalLieIdeal`, `HorizontalIdeal`, `finrank_horizontalIdeal`, `horizontalJ`,
  `horizontalDeriv`: the codimension-one horizontal ideal `ξ^⊥`, its complex structure, and its
  adjoint derivation `ad_ξ`.
- `horizontal_metricLeviCivita_eq`, `horizontal_metricLeviCivita_eq_sub`,
  `isKahlerLieAlgebra_horizontalJ`, `horizontalDeriv_add_adjoint`, `horizontalDeriv_bijective`,
  `horizontal_metricLeviCivita_ξ_eq`, `horizontalDeriv_comm_horizontalJ`, and
  `prop_horizontal_kahler_and_derivation`: Kähler structure of the horizontal ideal and properties
  of `horizontalDeriv`.
- `isNilpotent_horizontalIdeal`, `isLieAbelian_horizontalIdeal`,
  `exists_finrank_eq_two_mul_add_one`, `exists_kenmotsu_basis`,
  `metricLeviCivita_eq_of_isKenmotsuLieAlgebra`, `metricCurvature_eq_of_isKenmotsuLieAlgebra`, and
  `metricRicci_eq_neg_two_mul_finrank`: nilpotency, abelianness, model orthonormal basis, constant
  curvature `-1`, and Einstein Ricci formula `Ric = -2n g`.

## Source correspondence
Formalizes Section 2 of Mohamed Boucetta, "Kenmotsu Lie groups" (`arXiv:2407.16506`,
`main.tex`):
- Lemma `\label{le}` (lines 312–326): `lemma_complex_skew_normal_form`.
- Proposition `\label{pr}` (lines 344–362): `prop_kenmotsu_algebra_identities` and its component
  lemmas in `IsKenmotsuLieAlgebra`.
- Horizontal ideal and unlabeled Proposition (lines 363–389): `horizontalLieIdeal`,
  `HorizontalIdeal`, `horizontalJ`, `horizontalDeriv`, `horizontal_metricLeviCivita_eq`, and
  `prop_horizontal_kahler_and_derivation`.
- Algebraic classification and Ricci formula (lines 394–397): `isNilpotent_horizontalIdeal`,
  `isLieAbelian_horizontalIdeal`, `exists_kenmotsu_basis`, and
  `metricRicci_eq_neg_two_mul_finrank`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_16506

open PaperLib
open scoped RealInnerProductSpace

/-! ### Complex-Linear Normal Form -/

section ComplexSkewNormalForm

/-- Normal form for a linear endomorphism `D` commuting with a skew-symmetric complex structure `J`
and satisfying `D + D^t = -2 Id` on a `2n`-dimensional real inner product space: there exist
real scalars `lam : Fin n → ℝ` and an orthonormal basis `(e_1, J e_1, ..., e_n, J e_n)` in which
`D e_j = -e_j - lam j • J e_j` and `D (J e_j) = -J e_j + lam j • e_j`. -/
theorem lemma_complex_skew_normal_form
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n)
    {J D : V →ₗ[ℝ] V}
    (hJ_sq : ∀ v : V, J (J v) = -v)
    (hJ_skew : ∀ u v : V, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJD : ∀ v : V, J (D v) = D (J v))
    (hD_adj : D + LinearMap.adjoint D = (-2 : ℝ) • LinearMap.id) :
    ∃ (lam : Fin n → ℝ) (e : OrthonormalBasis (Fin n × Fin 2) ℝ V),
      (∀ j : Fin n, e (j, 1) = J (e (j, 0))) ∧
      (∀ j : Fin n, D (e (j, 0)) = -e (j, 0) - lam j • J (e (j, 0))) ∧
      (∀ j : Fin n, D (J (e (j, 0))) = -J (e (j, 0)) + lam j • e (j, 0)) := by
  simpa only [neg_one_smul] using
    PaperLib.InnerProductSpace.exists_orthonormalBasis_complex_shifted_skew_adjoint
      (c := -1) hdim hJ_sq hJ_skew hJD (by simpa only [mul_neg, mul_one] using hD_adj)

end ComplexSkewNormalForm

/-! ### Fundamental Identities of a Kenmotsu Lie Algebra -/

section KenmotsuIdentities

variable {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]

/-- The metric dual linear functional `X ↦ ⟪X, ξ⟫` associated to a vector `ξ` in a real metric
Lie algebra. -/
def IsKenmotsuLieAlgebra.η (ξ : L) : L →ₗ[ℝ] ℝ where
  toFun X := ⟪X, ξ⟫
  map_add' X Y := inner_add_left X Y ξ
  map_smul' c X := by simp [real_inner_smul_left]

/-- Definitional unfolding of `IsKenmotsuLieAlgebra.η`. -/
theorem IsKenmotsuLieAlgebra.η_def (ξ : L) :
    IsKenmotsuLieAlgebra.η ξ =
      { toFun := fun X ↦ ⟪X, ξ⟫
        map_add' := fun X Y ↦ inner_add_left X Y ξ
        map_smul' := fun c X ↦ by simp [real_inner_smul_left] } := by
  rfl

/-- Evaluation formula for `IsKenmotsuLieAlgebra.η`. -/
@[simp, grind =]
theorem IsKenmotsuLieAlgebra.η_apply (ξ X : L) :
    IsKenmotsuLieAlgebra.η ξ X = ⟪X, ξ⟫ := by
  rfl

variable [FiniteDimensional ℝ L] {φ : L →ₗ[ℝ] L} {ξ : L}

/-- In a Kenmotsu Lie algebra, `φ ξ = 0`. -/
theorem IsKenmotsuLieAlgebra.φ_ξ (hK : IsKenmotsuLieAlgebra φ ξ) : φ ξ = 0 := by
  have h := hK.inner_φ_φ ξ ξ
  rw [hK.inner_ξ_ξ] at h
  norm_num at h
  exact h

/-- In a Kenmotsu Lie algebra, the image of `φ` is orthogonal to `ξ`: `⟪φ X, ξ⟫ = 0`. -/
theorem IsKenmotsuLieAlgebra.η_φ (hK : IsKenmotsuLieAlgebra φ ξ) (X : L) : ⟪φ X, ξ⟫ = 0 := by
  have h1 : φ (φ (φ X)) = -φ X := by
    rw [hK.φ_apply_φ X, map_add, map_neg, map_smul, hK.φ_ξ, smul_zero, add_zero]
  have h2 : φ (φ (φ X)) = -φ X + ⟪φ X, ξ⟫ • ξ := hK.φ_apply_φ (φ X)
  have h3 : ⟪φ X, ξ⟫ • ξ = 0 := by
    have heq : -φ X + ⟪φ X, ξ⟫ • ξ = -φ X := h2.symm.trans h1
    calc
      ⟪φ X, ξ⟫ • ξ = (-φ X + ⟪φ X, ξ⟫ • ξ) - (-φ X) := by abel
      _ = -φ X - (-φ X) := by rw [heq]
      _ = 0 := sub_self _
  have h4 := congrArg (fun v : L ↦ ⟪v, ξ⟫) h3
  rw [real_inner_smul_left, hK.inner_ξ_ξ, mul_one, inner_zero_left] at h4
  exact h4

/-- In a Kenmotsu Lie algebra, `φ` is skew-symmetric: `⟪φ X, Y⟫ = -⟪X, φ Y⟫`. -/
theorem IsKenmotsuLieAlgebra.inner_φ_left (hK : IsKenmotsuLieAlgebra φ ξ) (X Y : L) :
    ⟪φ X, Y⟫ = -⟪X, φ Y⟫ := by
  have h1 := hK.inner_φ_φ X (φ Y)
  rw [hK.η_φ Y, mul_zero, sub_zero] at h1
  rw [hK.φ_apply_φ Y, inner_add_right, inner_neg_right, real_inner_smul_right, hK.η_φ X,
    mul_zero, add_zero] at h1
  linarith

/-- In a Kenmotsu Lie algebra, `φ` satisfies `φ^t + φ = 0`. -/
theorem IsKenmotsuLieAlgebra.adjoint_φ_add_φ (hK : IsKenmotsuLieAlgebra φ ξ) :
    LinearMap.adjoint φ + φ = 0 := by
  have _ := FiniteDimensional.completeSpace ℝ L
  ext X
  refine ext_inner_right ℝ fun Y ↦ ?_
  rw [LinearMap.add_apply, LinearMap.zero_apply, inner_add_left, inner_zero_left,
    LinearMap.adjoint_inner_left, hK.inner_φ_left]
  ring

/-- In a Kenmotsu Lie algebra, `∇_X ξ = X - ⟪X, ξ⟫ • ξ`. -/
theorem IsKenmotsuLieAlgebra.metricLeviCivita_ξ (hK : IsKenmotsuLieAlgebra φ ξ) (X : L) :
    LieAlgebra.metricLeviCivita X ξ = X - ⟪X, ξ⟫ • ξ := by
  have hφ : φ (LieAlgebra.metricLeviCivita X ξ) = φ X := by
    have h := hK.metricLeviCivita_φ X ξ
    rw [hK.φ_ξ, LieAlgebra.metricLeviCivita_zero_right, zero_sub, hK.η_φ X, zero_smul,
      hK.inner_ξ_ξ, one_smul, zero_sub] at h
    exact neg_inj.mp h
  have hη : ⟪LieAlgebra.metricLeviCivita X ξ, ξ⟫ = 0 := by
    have h := LieAlgebra.inner_metricLeviCivita_add X ξ ξ
    rw [real_inner_comm (LieAlgebra.metricLeviCivita X ξ) ξ] at h
    linarith
  have hsq := congrArg φ hφ
  rw [hK.φ_apply_φ, hK.φ_apply_φ, hη, zero_smul, add_zero] at hsq
  calc
    LieAlgebra.metricLeviCivita X ξ = -(-LieAlgebra.metricLeviCivita X ξ) := (neg_neg _).symm
    _ = -(-X + ⟪X, ξ⟫ • ξ) := by rw [hsq]
    _ = X - ⟪X, ξ⟫ • ξ := by abel

/-- In a Kenmotsu Lie algebra, `∇_ξ` commutes with `φ`. -/
theorem IsKenmotsuLieAlgebra.metricLeviCivita_ξ_φ (hK : IsKenmotsuLieAlgebra φ ξ) (X : L) :
    LieAlgebra.metricLeviCivita ξ (φ X) = φ (LieAlgebra.metricLeviCivita ξ X) := by
  have h := hK.metricLeviCivita_φ ξ X
  rw [hK.φ_ξ, inner_zero_left, zero_smul, smul_zero, sub_zero] at h
  exact sub_eq_zero.mp h

/-- In a Kenmotsu Lie algebra, `⟪∇_X Y, ξ⟫ = -⟪X, Y⟫ + ⟪X, ξ⟫ * ⟪Y, ξ⟫`. -/
theorem IsKenmotsuLieAlgebra.inner_metricLeviCivita_ξ (hK : IsKenmotsuLieAlgebra φ ξ) (X Y : L) :
    ⟪LieAlgebra.metricLeviCivita X Y, ξ⟫ = -⟪X, Y⟫ + ⟪X, ξ⟫ * ⟪Y, ξ⟫ := by
  have h := LieAlgebra.inner_metricLeviCivita_add X Y ξ
  rw [hK.metricLeviCivita_ξ X, inner_sub_right, real_inner_smul_right, real_inner_comm X Y] at h
  linarith

/-- In a Kenmotsu Lie algebra, the derived algebra is orthogonal to `ξ` (equivalently `dη = 0`). -/
theorem IsKenmotsuLieAlgebra.inner_lie_ξ (hK : IsKenmotsuLieAlgebra φ ξ) (X Y : L) :
    ⟪⁅X, Y⁆, ξ⟫ = 0 := by
  rw [← LieAlgebra.metricLeviCivita_sub_swap X Y, inner_sub_left, hK.inner_metricLeviCivita_ξ X Y,
    hK.inner_metricLeviCivita_ξ Y X, real_inner_comm X Y]
  ring

/-- Bundled fundamental identities of a Kenmotsu Lie algebra: `φ ξ = 0`, `η ∘ φ = 0`, `φ^t + φ = 0`,
`∇_X ξ = X - η(X) ξ`, `[∇_ξ, φ] = 0`, `η(∇_X Y) = -⟪X, Y⟫ + η(X) η(Y)`, and `dη = 0`. -/
theorem prop_kenmotsu_algebra_identities (hK : IsKenmotsuLieAlgebra φ ξ) :
    φ ξ = 0 ∧
      (∀ X : L, ⟪φ X, ξ⟫ = 0) ∧
      LinearMap.adjoint φ + φ = 0 ∧
      (∀ X : L, LieAlgebra.metricLeviCivita X ξ = X - ⟪X, ξ⟫ • ξ) ∧
      (∀ X : L, LieAlgebra.metricLeviCivita ξ (φ X) = φ (LieAlgebra.metricLeviCivita ξ X)) ∧
      (∀ X Y : L, ⟪LieAlgebra.metricLeviCivita X Y, ξ⟫ = -⟪X, Y⟫ + ⟪X, ξ⟫ * ⟪Y, ξ⟫) ∧
      (∀ X Y : L, ⟪⁅X, Y⁆, ξ⟫ = 0) :=
  ⟨hK.φ_ξ, hK.η_φ, hK.adjoint_φ_add_φ, hK.metricLeviCivita_ξ, hK.metricLeviCivita_ξ_φ,
    hK.inner_metricLeviCivita_ξ, hK.inner_lie_ξ⟩

end KenmotsuIdentities

/-! ### Horizontal Ideal, Complex Structure, and Adjoint Derivation -/

section HorizontalIdealSection

variable {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L] {φ : L →ₗ[ℝ] L} {ξ : L}

/-- The codimension-one horizontal ideal `ξ^⊥ = ker η` of a Kenmotsu Lie algebra. -/
def horizontalLieIdeal (hK : IsKenmotsuLieAlgebra φ ξ) : LieIdeal ℝ L where
  carrier := {X : L | ⟪X, ξ⟫ = 0}
  add_mem' {X Y} hX hY := by
    change ⟪X + Y, ξ⟫ = 0
    rw [inner_add_left, hX, hY, add_zero]
  zero_mem' := inner_zero_left ξ
  smul_mem' c {X} hX := by
    change ⟪c • X, ξ⟫ = 0
    rw [real_inner_smul_left, hX, mul_zero]
  lie_mem {X Y} _ := hK.inner_lie_ξ X Y

/-- Membership characterization for `horizontalLieIdeal`. -/
@[simp, grind =]
theorem mem_horizontalLieIdeal_iff (hK : IsKenmotsuLieAlgebra φ ξ) (X : L) :
    X ∈ horizontalLieIdeal hK ↔ ⟪X, ξ⟫ = 0 := by
  rfl

/-- Paper-local carrier for the horizontal ideal `h = ξ^⊥` of a Kenmotsu Lie algebra, avoiding
orphan global metric Lie algebra instances on `Subtype`. -/
@[expose] def HorizontalIdeal (hK : IsKenmotsuLieAlgebra φ ξ) : Type _ :=
  ↥(horizontalLieIdeal hK)

namespace HorizontalIdeal

/-- Underlying vector in `L` of an element of `HorizontalIdeal hK`. -/
def val {hK : IsKenmotsuLieAlgebra φ ξ} (X : HorizontalIdeal hK) : L :=
  Subtype.val X

/-- Construct an element of `HorizontalIdeal hK` from a vector orthogonal to `ξ`. -/
def mk {hK : IsKenmotsuLieAlgebra φ ξ} (X : L) (hX : ⟪X, ξ⟫ = 0) : HorizontalIdeal hK :=
  ⟨X, hX⟩

/-- Every element of `HorizontalIdeal hK` is orthogonal to `ξ`. -/
theorem val_inner_ξ {hK : IsKenmotsuLieAlgebra φ ξ} (X : HorizontalIdeal hK) :
    ⟪X.val, ξ⟫ = 0 :=
  X.2

/-- Cancellation `(mk X hX).val = X`. -/
@[simp, grind =]
theorem val_mk {hK : IsKenmotsuLieAlgebra φ ξ} (X : L) (hX : ⟪X, ξ⟫ = 0) :
    (mk (hK := hK) X hX).val = X := by
  rfl

/-- Cancellation `mk X.val X.val_inner_ξ = X`. -/
@[simp, grind =]
theorem mk_val {hK : IsKenmotsuLieAlgebra φ ξ} (X : HorizontalIdeal hK) :
    mk (hK := hK) X.val X.val_inner_ξ = X := by
  rfl

/-- Extensionality on `HorizontalIdeal hK` via underlying vectors in `L`. -/
@[ext]
theorem ext {hK : IsKenmotsuLieAlgebra φ ξ} {X Y : HorizontalIdeal hK} (h : X.val = Y.val) :
    X = Y :=
  Subtype.ext h

instance instNormedLieRing (hK : IsKenmotsuLieAlgebra φ ξ) :
    PaperLib.NormedLieRing (HorizontalIdeal hK) :=
  let instN : NormedAddCommGroup ↥(horizontalLieIdeal hK).toSubmodule := inferInstance
  { toNormedAddCommGroup := instN
    bracket := fun X Y ↦ mk ⁅X.val, Y.val⁆ (hK.inner_lie_ξ X.val Y.val)
    add_lie := fun X Y Z ↦ by
      apply ext
      exact add_lie X.val Y.val Z.val
    lie_add := fun X Y Z ↦ by
      apply ext
      exact lie_add X.val Y.val Z.val
    lie_self := fun X ↦ by
      apply ext
      exact lie_self X.val
    leibniz_lie := fun X Y Z ↦ by
      apply ext
      exact leibniz_lie X.val Y.val Z.val
    exists_norm_lie_le := by
      obtain ⟨C, hC, hle⟩ := PaperLib.NormedLieRing.exists_norm_lie_le (𝔤 := L)
      exact ⟨C, hC, fun X Y ↦ hle X.val Y.val⟩ }

instance instInnerProductLieAlgebra (hK : IsKenmotsuLieAlgebra φ ξ) :
    LieAlgebra.InnerProductLieAlgebra ℝ (HorizontalIdeal hK) :=
  let instIPS : InnerProductSpace ℝ ↥(horizontalLieIdeal hK).toSubmodule := inferInstance
  { toNormedSpace := instIPS.toNormedSpace
    toInner := instIPS.toInner
    norm_sq_eq_re_inner := instIPS.norm_sq_eq_re_inner
    conj_inner_symm := instIPS.conj_inner_symm
    add_left := instIPS.add_left
    smul_left := instIPS.smul_left
    lie_smul := fun c X Y ↦ by
      apply ext
      exact lie_smul c X.val Y.val }

/-- Underlying vector of `0 : HorizontalIdeal hK`. -/
@[simp, grind =]
theorem val_zero {hK : IsKenmotsuLieAlgebra φ ξ} : (0 : HorizontalIdeal hK).val = 0 := by
  rfl

/-- Underlying vector of a sum in `HorizontalIdeal hK`. -/
@[simp, grind =]
theorem val_add {hK : IsKenmotsuLieAlgebra φ ξ} (X Y : HorizontalIdeal hK) :
    (X + Y).val = X.val + Y.val := by
  rfl

/-- Underlying vector of a difference in `HorizontalIdeal hK`. -/
@[simp, grind =]
theorem val_sub {hK : IsKenmotsuLieAlgebra φ ξ} (X Y : HorizontalIdeal hK) :
    (X - Y).val = X.val - Y.val := by
  rfl

/-- Underlying vector of a negation in `HorizontalIdeal hK`. -/
@[simp, grind =]
theorem val_neg {hK : IsKenmotsuLieAlgebra φ ξ} (X : HorizontalIdeal hK) :
    (-X).val = -X.val := by
  rfl

/-- Underlying vector of a scalar multiple in `HorizontalIdeal hK`. -/
@[simp, grind =]
theorem val_smul {hK : IsKenmotsuLieAlgebra φ ξ} (c : ℝ) (X : HorizontalIdeal hK) :
    (c • X).val = c • X.val := by
  rfl

/-- Underlying vector of a Lie bracket in `HorizontalIdeal hK`. -/
@[simp, grind =]
theorem val_bracket {hK : IsKenmotsuLieAlgebra φ ξ} (X Y : HorizontalIdeal hK) :
    ⁅X, Y⁆.val = ⁅X.val, Y.val⁆ := by
  rfl

/-- Inner product on `HorizontalIdeal hK` agrees with the ambient inner product on `L`. -/
@[simp, grind =]
theorem inner_eq {hK : IsKenmotsuLieAlgebra φ ξ} (X Y : HorizontalIdeal hK) :
    ⟪X, Y⟫ = ⟪X.val, Y.val⟫ := by
  rfl

/-- Orthogonal projection `X ↦ X - ⟪X, ξ⟫ • ξ` onto `HorizontalIdeal hK`. -/
def proj (hK : IsKenmotsuLieAlgebra φ ξ) (X : L) : HorizontalIdeal hK :=
  mk (X - ⟪X, ξ⟫ • ξ) (by
    rw [inner_sub_left, real_inner_smul_left, hK.inner_ξ_ξ, mul_one, sub_self])

/-- Evaluation of `HorizontalIdeal.proj`. -/
@[simp, grind =]
theorem val_proj (hK : IsKenmotsuLieAlgebra φ ξ) (X : L) :
    (proj hK X).val = X - ⟪X, ξ⟫ • ξ := by
  rfl

/-- Orthogonal decomposition `X = (proj hK X).val + ⟪X, ξ⟫ • ξ` in a Kenmotsu Lie algebra. -/
theorem eq_proj_add_smul_ξ (hK : IsKenmotsuLieAlgebra φ ξ) (X : L) :
    X = (proj hK X).val + ⟪X, ξ⟫ • ξ := by
  rw [val_proj]
  abel

/-- Linear equivalence `(HorizontalIdeal hK × ℝ) ≃ₗ[ℝ] L` via `(X, t) ↦ X.val + t • ξ`. -/
def prodRealEquiv (hK : IsKenmotsuLieAlgebra φ ξ) : (HorizontalIdeal hK × ℝ) ≃ₗ[ℝ] L where
  toFun p := p.1.val + p.2 • ξ
  invFun X := (proj hK X, ⟪X, ξ⟫)
  left_inv := fun ⟨X, t⟩ ↦ by
    apply Prod.ext
    · apply ext
      simp only [val_proj, inner_add_left, X.val_inner_ξ, zero_add, real_inner_smul_left,
        hK.inner_ξ_ξ, mul_one]
      abel
    · simp only [inner_add_left, X.val_inner_ξ, zero_add, real_inner_smul_left, hK.inner_ξ_ξ,
        mul_one]
  right_inv X := (eq_proj_add_smul_ξ hK X).symm
  map_add' := fun ⟨X₁, t₁⟩ ⟨X₂, t₂⟩ ↦ by
    simp only [Prod.fst_add, Prod.snd_add, val_add, add_smul]
    abel
  map_smul' := fun c ⟨X, t⟩ ↦ by
    simp only [Prod.smul_fst, Prod.smul_snd, val_smul, smul_eq_mul, RingHom.id_apply, smul_add,
      mul_smul]

/-- Forward evaluation formula for `HorizontalIdeal.prodRealEquiv`. -/
@[simp, grind =]
theorem prodRealEquiv_apply (hK : IsKenmotsuLieAlgebra φ ξ) (p : HorizontalIdeal hK × ℝ) :
    prodRealEquiv hK p = p.1.val + p.2 • ξ := by
  rfl

/-- Inverse evaluation formula for `HorizontalIdeal.prodRealEquiv`. -/
@[simp, grind =]
theorem prodRealEquiv_symm_apply (hK : IsKenmotsuLieAlgebra φ ξ) (X : L) :
    (prodRealEquiv hK).symm X = (proj hK X, ⟪X, ξ⟫) := by
  rfl

instance instFiniteDimensional (hK : IsKenmotsuLieAlgebra φ ξ) :
    FiniteDimensional ℝ (HorizontalIdeal hK) := by
  have _ : FiniteDimensional ℝ (HorizontalIdeal hK × ℝ) :=
    (prodRealEquiv hK).symm.finiteDimensional
  exact Module.Finite.of_injective (LinearMap.inl ℝ (HorizontalIdeal hK) ℝ)
    LinearMap.inl_injective

end HorizontalIdeal

/-- The horizontal ideal `HorizontalIdeal hK` has codimension one in `L`. -/
theorem finrank_horizontalIdeal (hK : IsKenmotsuLieAlgebra φ ξ) :
    Module.finrank ℝ (HorizontalIdeal hK) + 1 = Module.finrank ℝ L := by
  have h := (HorizontalIdeal.prodRealEquiv hK).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h
  exact h

/-- Restriction `J` of `φ` to the horizontal ideal `HorizontalIdeal hK`. -/
def horizontalJ (hK : IsKenmotsuLieAlgebra φ ξ) : HorizontalIdeal hK →ₗ[ℝ] HorizontalIdeal hK where
  toFun X := HorizontalIdeal.mk (φ X.val) (hK.η_φ X.val)
  map_add' X Y := HorizontalIdeal.ext (by
    simp only [HorizontalIdeal.val_mk, HorizontalIdeal.val_add, map_add])
  map_smul' c X := HorizontalIdeal.ext (by
    simp only [HorizontalIdeal.val_mk, HorizontalIdeal.val_smul, RingHom.id_apply, map_smul])

/-- Definitional unfolding of `horizontalJ`. -/
theorem horizontalJ_def (hK : IsKenmotsuLieAlgebra φ ξ) :
    horizontalJ hK =
      { toFun := fun X ↦ HorizontalIdeal.mk (φ X.val) (hK.η_φ X.val)
        map_add' := fun X Y ↦ HorizontalIdeal.ext (by
          simp only [HorizontalIdeal.val_mk, HorizontalIdeal.val_add, map_add])
        map_smul' := fun c X ↦ HorizontalIdeal.ext (by
          simp only [HorizontalIdeal.val_mk, HorizontalIdeal.val_smul, RingHom.id_apply,
            map_smul]) } := by
  rfl

/-- Underlying vector formula for `horizontalJ`. -/
@[simp, grind =]
theorem horizontalJ_val (hK : IsKenmotsuLieAlgebra φ ξ) (X : HorizontalIdeal hK) :
    (horizontalJ hK X).val = φ X.val := by
  rfl

/-- Restriction `D = (ad_ξ)|_h` of `ad_ξ` as a Lie derivation of `HorizontalIdeal hK`. -/
def horizontalDeriv (hK : IsKenmotsuLieAlgebra φ ξ) :
    LieDerivation ℝ (HorizontalIdeal hK) (HorizontalIdeal hK) where
  toFun X := HorizontalIdeal.mk ⁅ξ, X.val⁆ (hK.inner_lie_ξ ξ X.val)
  map_add' X Y := HorizontalIdeal.ext (by
    simp only [HorizontalIdeal.val_mk, HorizontalIdeal.val_add, lie_add])
  map_smul' c X := HorizontalIdeal.ext (by
    simp only [HorizontalIdeal.val_mk, HorizontalIdeal.val_smul, RingHom.id_apply, lie_smul])
  leibniz' X Y := HorizontalIdeal.ext (by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, HorizontalIdeal.val_mk, HorizontalIdeal.val_sub,
      HorizontalIdeal.val_bracket]
    rw [leibniz_lie, ← lie_skew Y.val ⁅ξ, X.val⁆, sub_neg_eq_add, add_comm])

/-- Underlying vector formula for `horizontalDeriv`. -/
@[simp, grind =]
theorem horizontalDeriv_val (hK : IsKenmotsuLieAlgebra φ ξ) (X : HorizontalIdeal hK) :
    (horizontalDeriv hK X).val = ⁅ξ, X.val⁆ := by
  rfl

end HorizontalIdealSection

/-! ### Kähler Structure of the Horizontal Ideal and Properties of `horizontalDeriv` -/

section HorizontalKahler

variable {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L] {φ : L →ₗ[ℝ] L} {ξ : L}

private theorem inner_horizontal_metricLeviCivita (hK : IsKenmotsuLieAlgebra φ ξ)
    (X Y Z : HorizontalIdeal hK) :
    ⟪LieAlgebra.metricLeviCivita X.val Y.val, Z.val⟫ =
      ⟪(LieAlgebra.metricLeviCivita X Y).val, Z.val⟫ := by
  have h1 := LieAlgebra.two_mul_inner_metricLeviCivita X.val Y.val Z.val
  have h2 := LieAlgebra.two_mul_inner_metricLeviCivita X Y Z
  simp only [HorizontalIdeal.inner_eq, HorizontalIdeal.val_bracket] at h2
  linarith

private theorem two_mul_inner_horizontal_metricLeviCivita_ξ (hK : IsKenmotsuLieAlgebra φ ξ)
    (X Y : HorizontalIdeal hK) :
    2 * ⟪LieAlgebra.metricLeviCivita X.val Y.val, ξ⟫ =
      ⟪horizontalDeriv hK X, Y⟫ + ⟪horizontalDeriv hK Y, X⟫ := by
  rw [LieAlgebra.two_mul_inner_metricLeviCivita, hK.inner_lie_ξ X.val Y.val, zero_sub,
    ← lie_skew Y.val ξ, inner_neg_left, neg_neg]
  simp only [HorizontalIdeal.inner_eq, horizontalDeriv_val]
  ring

/-- Gauss-type relation between the ambient Levi-Civita product on `L` and the intrinsic
Levi-Civita product on `HorizontalIdeal hK` in terms of `horizontalDeriv`. -/
theorem horizontal_metricLeviCivita_eq (hK : IsKenmotsuLieAlgebra φ ξ)
    (X Y : HorizontalIdeal hK) :
    LieAlgebra.metricLeviCivita X.val Y.val =
      (LieAlgebra.metricLeviCivita X Y).val +
        ((1 / 2 : ℝ) * (⟪horizontalDeriv hK X, Y⟫ + ⟪horizontalDeriv hK Y, X⟫)) • ξ := by
  refine ext_inner_right ℝ fun W ↦ ?_
  conv_lhs => rw [HorizontalIdeal.eq_proj_add_smul_ξ hK W]
  conv_rhs => rw [HorizontalIdeal.eq_proj_add_smul_ξ hK W]
  rw [inner_add_right, inner_add_right, inner_add_left, inner_add_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (HorizontalIdeal.proj hK W).val ξ,
    (HorizontalIdeal.proj hK W).val_inner_ξ,
    (LieAlgebra.metricLeviCivita X Y).val_inner_ξ,
    hK.inner_ξ_ξ, inner_horizontal_metricLeviCivita hK X Y (HorizontalIdeal.proj hK W)]
  have hξ := two_mul_inner_horizontal_metricLeviCivita_ξ hK X Y
  linear_combination (1 / 2 : ℝ) * ⟪W, ξ⟫ * hξ

/-- Explicit form `∇_X Y = ∇^h_X Y - ⟪X, Y⟫ • ξ` of the ambient Levi-Civita product on
`HorizontalIdeal hK`. -/
theorem horizontal_metricLeviCivita_eq_sub (hK : IsKenmotsuLieAlgebra φ ξ)
    (X Y : HorizontalIdeal hK) :
    LieAlgebra.metricLeviCivita X.val Y.val =
      (LieAlgebra.metricLeviCivita X Y).val - ⟪X, Y⟫ • ξ := by
  rw [horizontal_metricLeviCivita_eq hK X Y]
  have h1 := two_mul_inner_horizontal_metricLeviCivita_ξ hK X Y
  have h2 := hK.inner_metricLeviCivita_ξ X.val Y.val
  rw [X.val_inner_ξ, Y.val_inner_ξ, mul_zero, add_zero] at h2
  have hcoeff :
      (1 / 2 : ℝ) * (⟪horizontalDeriv hK X, Y⟫ + ⟪horizontalDeriv hK Y, X⟫) = -⟪X, Y⟫ := by
    simp only [HorizontalIdeal.inner_eq] at h1 ⊢
    linarith
  rw [hcoeff, neg_smul, sub_eq_add_neg]

/-- The horizontal ideal `(HorizontalIdeal hK, horizontalJ hK)` is a Kähler metric Lie algebra. -/
theorem isKahlerLieAlgebra_horizontalJ (hK : IsKenmotsuLieAlgebra φ ξ) :
    LieAlgebra.IsKahlerLieAlgebra (horizontalJ hK) where
  apply_apply X := HorizontalIdeal.ext <| by
    simp only [horizontalJ_val, HorizontalIdeal.val_neg, hK.φ_apply_φ X.val, X.val_inner_ξ,
      zero_smul, add_zero]
  inner_map_map X Y := by
    simp only [HorizontalIdeal.inner_eq, horizontalJ_val, hK.inner_φ_φ X.val Y.val,
      X.val_inner_ξ, Y.val_inner_ξ, mul_zero, sub_zero]
  metricLeviCivita_apply X Y := by
    refine ext_inner_right ℝ fun Z ↦ ?_
    have hKeq := hK.metricLeviCivita_φ X.val Y.val
    rw [Y.val_inner_ξ, zero_smul, sub_zero] at hKeq
    have h1 := horizontal_metricLeviCivita_eq_sub hK X (horizontalJ hK Y)
    have h2 := horizontal_metricLeviCivita_eq_sub hK X Y
    rw [horizontalJ_val] at h1
    rw [h1, h2, map_sub, map_smul, hK.φ_ξ, smul_zero, sub_zero] at hKeq
    have hproj := congrArg (fun v : L ↦ ⟪v, Z.val⟫) hKeq
    simp only [inner_sub_left, real_inner_smul_left, real_inner_comm Z.val ξ, Z.val_inner_ξ,
      mul_zero, sub_zero] at hproj
    rw [HorizontalIdeal.inner_eq, HorizontalIdeal.inner_eq, horizontalJ_val]
    exact sub_eq_zero.mp hproj

/-- The derivation `D = horizontalDeriv hK` satisfies `D + D^t = -2 Id`. -/
theorem horizontalDeriv_add_adjoint (hK : IsKenmotsuLieAlgebra φ ξ) :
    (horizontalDeriv hK).toLinearMap + LinearMap.adjoint (horizontalDeriv hK).toLinearMap =
      (-2 : ℝ) • LinearMap.id := by
  have _ := FiniteDimensional.completeSpace ℝ (HorizontalIdeal hK)
  refine LinearMap.ext fun X ↦ ?_
  refine ext_inner_right ℝ fun Y ↦ ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
    real_inner_smul_left, LinearMap.adjoint_inner_left,
    real_inner_comm ((horizontalDeriv hK).toLinearMap Y) X]
  have h1 := two_mul_inner_horizontal_metricLeviCivita_ξ hK X Y
  have h2 := hK.inner_metricLeviCivita_ξ X.val Y.val
  rw [X.val_inner_ξ, Y.val_inner_ξ, mul_zero, add_zero] at h2
  change ⟪horizontalDeriv hK X, Y⟫ + ⟪horizontalDeriv hK Y, X⟫ = -2 * ⟪X, Y⟫
  rw [HorizontalIdeal.inner_eq X Y]
  linarith

/-- The derivation `horizontalDeriv hK` is bijective on `HorizontalIdeal hK`. -/
theorem horizontalDeriv_bijective (hK : IsKenmotsuLieAlgebra φ ξ) :
    Function.Bijective (horizontalDeriv hK) := by
  have _ := FiniteDimensional.completeSpace ℝ (HorizontalIdeal hK)
  have hinj : Function.Injective (horizontalDeriv hK).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have hadj := congrArg (fun T : HorizontalIdeal hK →ₗ[ℝ] HorizontalIdeal hK ↦ ⟪T X, X⟫)
      (horizontalDeriv_add_adjoint hK)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
      real_inner_smul_left, LinearMap.adjoint_inner_left, hX, inner_zero_left, inner_zero_right,
      add_zero] at hadj
    have hnorm : ⟪X, X⟫ = 0 := by linarith
    exact inner_self_eq_zero.mp hnorm
  have hsurj : Function.Surjective (horizontalDeriv hK).toLinearMap :=
    (LinearMap.injective_iff_surjective (f := (horizontalDeriv hK).toLinearMap)).mp hinj
  exact ⟨hinj, hsurj⟩

/-- Action of `∇_ξ` on `HorizontalIdeal hK`: `∇_ξ X = (1 / 2)(D - D^t) X`. -/
theorem horizontal_metricLeviCivita_ξ_eq (hK : IsKenmotsuLieAlgebra φ ξ)
    (X : HorizontalIdeal hK) :
    LieAlgebra.metricLeviCivita ξ X.val =
      ((1 / 2 : ℝ) •
        ((horizontalDeriv hK).toLinearMap -
          LinearMap.adjoint (horizontalDeriv hK).toLinearMap) X).val := by
  have _ := FiniteDimensional.completeSpace ℝ (HorizontalIdeal hK)
  refine ext_inner_right ℝ fun W ↦ ?_
  conv_lhs => rw [HorizontalIdeal.eq_proj_add_smul_ξ hK W]
  conv_rhs => rw [HorizontalIdeal.eq_proj_add_smul_ξ hK W]
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hK.inner_metricLeviCivita_ξ ξ X.val, real_inner_comm X.val ξ, X.val_inner_ξ,
    neg_zero, mul_zero, add_zero, HorizontalIdeal.val_inner_ξ, mul_zero,
    add_zero, add_zero]
  set Z := HorizontalIdeal.proj hK W
  have h2 := LieAlgebra.two_mul_inner_metricLeviCivita ξ X.val Z.val
  rw [hK.inner_lie_ξ X.val Z.val, sub_zero, ← lie_skew Z.val ξ, inner_neg_left] at h2
  have hD : ⟪((1 / 2 : ℝ) •
      ((horizontalDeriv hK).toLinearMap -
        LinearMap.adjoint (horizontalDeriv hK).toLinearMap) X).val, Z.val⟫ =
      (1 / 2 : ℝ) * (⟪⁅ξ, X.val⁆, Z.val⟫ - ⟪⁅ξ, Z.val⁆, X.val⟫) := by
    rw [← HorizontalIdeal.inner_eq, real_inner_smul_left, LinearMap.sub_apply, inner_sub_left,
      LinearMap.adjoint_inner_left, real_inner_comm ((horizontalDeriv hK).toLinearMap Z) X]
    change (1 / 2 : ℝ) * (⟪horizontalDeriv hK X, Z⟫ - ⟪horizontalDeriv hK Z, X⟫) = _
    simp only [HorizontalIdeal.inner_eq, horizontalDeriv_val]
  rw [hD]
  linarith

/-- Simplified formula `∇_ξ X = D X + X` on `HorizontalIdeal hK`. -/
theorem horizontal_metricLeviCivita_ξ_eq_add (hK : IsKenmotsuLieAlgebra φ ξ)
    (X : HorizontalIdeal hK) :
    LieAlgebra.metricLeviCivita ξ X.val = (horizontalDeriv hK X + X).val := by
  have htor := LieAlgebra.metricLeviCivita_sub_swap ξ X.val
  rw [hK.metricLeviCivita_ξ X.val, X.val_inner_ξ, zero_smul, sub_zero] at htor
  calc
    LieAlgebra.metricLeviCivita ξ X.val
        = (LieAlgebra.metricLeviCivita ξ X.val - X.val) + X.val := by abel
    _ = ⁅ξ, X.val⁆ + X.val := by rw [htor]
    _ = (horizontalDeriv hK X + X).val := by
      rw [HorizontalIdeal.val_add, horizontalDeriv_val]

/-- The derivation `horizontalDeriv hK` commutes with the complex structure `horizontalJ hK`. -/
theorem horizontalDeriv_comm_horizontalJ (hK : IsKenmotsuLieAlgebra φ ξ)
    (X : HorizontalIdeal hK) :
    horizontalDeriv hK (horizontalJ hK X) = horizontalJ hK (horizontalDeriv hK X) := by
  apply HorizontalIdeal.ext
  have hcomm := hK.metricLeviCivita_ξ_φ X.val
  have hL := horizontal_metricLeviCivita_ξ_eq_add hK (horizontalJ hK X)
  have hR := horizontal_metricLeviCivita_ξ_eq_add hK X
  rw [horizontalJ_val] at hL
  rw [hL, hR, HorizontalIdeal.val_add, HorizontalIdeal.val_add, horizontalJ_val, map_add] at hcomm
  rw [horizontalJ_val]
  calc
    (horizontalDeriv hK (horizontalJ hK X)).val
        = ((horizontalDeriv hK (horizontalJ hK X)).val + φ X.val) - φ X.val := by abel
    _ = (φ (horizontalDeriv hK X).val + φ X.val) - φ X.val := by rw [hcomm]
    _ = φ (horizontalDeriv hK X).val := by abel

/-- Bundled horizontal-ideal theorem: `(HorizontalIdeal hK, horizontalJ hK)` is a Kähler metric
Lie algebra and `horizontalDeriv hK` is an invertible derivation commuting with `horizontalJ hK`
and satisfying `D + D^t = -2 Id`. -/
theorem prop_horizontal_kahler_and_derivation (hK : IsKenmotsuLieAlgebra φ ξ) :
    LieAlgebra.IsKahlerLieAlgebra (horizontalJ hK) ∧
      Function.Bijective (horizontalDeriv hK) ∧
      (∀ X : HorizontalIdeal hK,
        horizontalDeriv hK (horizontalJ hK X) = horizontalJ hK (horizontalDeriv hK X)) ∧
      ((horizontalDeriv hK).toLinearMap + LinearMap.adjoint (horizontalDeriv hK).toLinearMap =
        (-2 : ℝ) • LinearMap.id) :=
  ⟨isKahlerLieAlgebra_horizontalJ hK, horizontalDeriv_bijective hK,
    horizontalDeriv_comm_horizontalJ hK, horizontalDeriv_add_adjoint hK⟩

end HorizontalKahler

/-! ### Algebraic Classification and Curvature Formulas -/

section ClassificationAndRicci

variable {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L] {φ : L →ₗ[ℝ] L} {ξ : L}

/-- By Jacobson's theorem, the horizontal ideal `HorizontalIdeal hK` is nilpotent. -/
theorem isNilpotent_horizontalIdeal (hK : IsKenmotsuLieAlgebra φ ξ) :
    LieRing.IsNilpotent (HorizontalIdeal hK) :=
  LieAlgebra.isNilpotent_of_bijective_lieDerivation (horizontalDeriv hK)
    (horizontalDeriv_bijective hK)

/-- By the Hano–Benson–Gordon theorem, the nilpotent Kähler ideal `HorizontalIdeal hK` is
abelian. -/
theorem isLieAbelian_horizontalIdeal (hK : IsKenmotsuLieAlgebra φ ξ) :
    IsLieAbelian (HorizontalIdeal hK) := by
  have _ : LieRing.IsNilpotent (HorizontalIdeal hK) := isNilpotent_horizontalIdeal hK
  exact (isKahlerLieAlgebra_horizontalJ hK).isLieAbelian_of_isNilpotent

/-- Every finite-dimensional Kenmotsu Lie algebra has odd dimension `2 * n + 1`. -/
theorem exists_finrank_eq_two_mul_add_one (hK : IsKenmotsuLieAlgebra φ ξ) :
    ∃ n : ℕ, Module.finrank ℝ L = 2 * n + 1 := by
  obtain ⟨n, hn⟩ := (isKahlerLieAlgebra_horizontalJ hK).exists_finrank_eq_two_mul
  refine ⟨n, ?_⟩
  have hcodim := finrank_horizontalIdeal hK
  omega

/-- Algebraic classification basis of a `(2n + 1)`-dimensional Kenmotsu Lie algebra: there exist
parameters `lam : Fin n → ℝ` and an orthonormal basis indexed by `Option (Fin n × Fin 2)` matching
the brackets and almost contact structure of the model Lie algebra `G_λ`. -/
theorem exists_kenmotsu_basis (hK : IsKenmotsuLieAlgebra φ ξ)
    {n : ℕ} (hdim : Module.finrank ℝ L = 2 * n + 1) :
    ∃ (lam : Fin n → ℝ) (b : OrthonormalBasis (Option (Fin n × Fin 2)) ℝ L),
      b none = ξ ∧
      (∀ j : Fin n, b (some (j, 1)) = φ (b (some (j, 0))) ∧
        φ (b (some (j, 1))) = -b (some (j, 0))) ∧
      (∀ j k : Fin n,
        ⁅b (some (j, 0)), b (some (k, 0))⁆ = 0 ∧
        ⁅b (some (j, 1)), b (some (k, 1))⁆ = 0 ∧
        ⁅b (some (j, 0)), b (some (k, 1))⁆ = 0) ∧
      (∀ j : Fin n, ⁅ξ, b (some (j, 0))⁆ = -b (some (j, 0)) - lam j • b (some (j, 1))) ∧
      (∀ j : Fin n, ⁅ξ, b (some (j, 1))⁆ = -b (some (j, 1)) + lam j • b (some (j, 0))) := by
  have hdimH : Module.finrank ℝ (HorizontalIdeal hK) = 2 * n := by
    have hcodim := finrank_horizontalIdeal hK
    omega
  have hKahler := isKahlerLieAlgebra_horizontalJ hK
  obtain ⟨lam, e, he1, hDe0, hDe1⟩ := lemma_complex_skew_normal_form hdimH
    hKahler.apply_apply hKahler.inner_left
    (fun X ↦ (horizontalDeriv_comm_horizontalJ hK X).symm)
    (horizontalDeriv_add_adjoint hK)
  let v : Option (Fin n × Fin 2) → L := fun i ↦
    match i with
    | none => ξ
    | some jk => (e jk).val
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (rfl | jk₁) (rfl | jk₂)
    · simp only [v, ↓reduceIte, hK.inner_ξ_ξ]
    · simp only [v, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm (e jk₂).val ξ, (e jk₂).val_inner_ξ]
    · simp only [v, reduceCtorEq, ↓reduceIte, (e jk₁).val_inner_ξ]
    · simp only [v, Option.some.injEq, ← HorizontalIdeal.inner_eq, e.inner_eq_ite]
  have hcard : Fintype.card (Option (Fin n × Fin 2)) = Module.finrank ℝ L := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdim]
    ring
  let bas : Module.Basis (Option (Fin n × Fin 2)) ℝ L :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_orth.linearIndependent hcard
  have hbas : (bas : Option (Fin n × Fin 2) → L) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' v hv_orth.linearIndependent hcard
  let b : OrthonormalBasis (Option (Fin n × Fin 2)) ℝ L :=
    bas.toOrthonormalBasis (hbas.symm ▸ hv_orth)
  have hb_eq (i : Option (Fin n × Fin 2)) : b i = v i := by
    change (bas.toOrthonormalBasis (hbas.symm ▸ hv_orth)) i = v i
    rw [Module.Basis.coe_toOrthonormalBasis, hbas]
  have hab : IsLieAbelian (HorizontalIdeal hK) := isLieAbelian_horizontalIdeal hK
  have hbr_zero (a b' : HorizontalIdeal hK) : ⁅a.val, b'.val⁆ = 0 := by
    rw [← HorizontalIdeal.val_bracket, hab.trivial a b', HorizontalIdeal.val_zero]
  refine ⟨lam, b, ?_, fun j ↦ ⟨?_, ?_⟩, fun j k ↦ ⟨?_, ?_, ?_⟩, fun j ↦ ?_, fun j ↦ ?_⟩
  · exact hb_eq none
  · rw [hb_eq (some (j, 1)), hb_eq (some (j, 0))]
    simp only [v, he1 j, horizontalJ_val]
  · rw [hb_eq (some (j, 1)), hb_eq (some (j, 0))]
    simp only [v, he1 j, horizontalJ_val, hK.φ_apply_φ, (e (j, 0)).val_inner_ξ, zero_smul,
      add_zero]
  · rw [hb_eq (some (j, 0)), hb_eq (some (k, 0))]
    exact hbr_zero (e (j, 0)) (e (k, 0))
  · rw [hb_eq (some (j, 1)), hb_eq (some (k, 1))]
    exact hbr_zero (e (j, 1)) (e (k, 1))
  · rw [hb_eq (some (j, 0)), hb_eq (some (k, 1))]
    exact hbr_zero (e (j, 0)) (e (k, 1))
  · rw [hb_eq (some (j, 0)), hb_eq (some (j, 1))]
    have hD : (horizontalDeriv hK (e (j, 0))).val =
        (-e (j, 0) - lam j • horizontalJ hK (e (j, 0))).val :=
      congrArg HorizontalIdeal.val (hDe0 j)
    simpa only [v, horizontalDeriv_val, HorizontalIdeal.val_sub, HorizontalIdeal.val_neg,
      HorizontalIdeal.val_smul, he1 j] using hD
  · rw [hb_eq (some (j, 1)), hb_eq (some (j, 0))]
    have hD : (horizontalDeriv hK (horizontalJ hK (e (j, 0)))).val =
        (-horizontalJ hK (e (j, 0)) + lam j • e (j, 0)).val :=
      congrArg HorizontalIdeal.val (hDe1 j)
    simpa only [v, horizontalDeriv_val, HorizontalIdeal.val_add, HorizontalIdeal.val_neg,
      HorizontalIdeal.val_smul, ← he1 j] using hD

private theorem bracket_eq_of_isKenmotsuLieAlgebra (hK : IsKenmotsuLieAlgebra φ ξ) (X Y : L) :
    ⁅X, Y⁆ = ⟪X, ξ⟫ • ⁅ξ, Y⁆ - ⟪Y, ξ⟫ • ⁅ξ, X⁆ := by
  have hab : IsLieAbelian (HorizontalIdeal hK) := isLieAbelian_horizontalIdeal hK
  have hhh : ⁅(HorizontalIdeal.proj hK X).val, (HorizontalIdeal.proj hK Y).val⁆ = 0 := by
    rw [← HorizontalIdeal.val_bracket, hab.trivial, HorizontalIdeal.val_zero]
  have hX := HorizontalIdeal.eq_proj_add_smul_ξ hK X
  have hY := HorizontalIdeal.eq_proj_add_smul_ξ hK Y
  have hξX : ⁅ξ, (HorizontalIdeal.proj hK X).val⁆ = ⁅ξ, X⁆ := by
    rw [HorizontalIdeal.val_proj, lie_sub, lie_smul, lie_self, smul_zero, sub_zero]
  have hξY : ⁅ξ, (HorizontalIdeal.proj hK Y).val⁆ = ⁅ξ, Y⁆ := by
    rw [HorizontalIdeal.val_proj, lie_sub, lie_smul, lie_self, smul_zero, sub_zero]
  calc
    ⁅X, Y⁆ = ⁅(HorizontalIdeal.proj hK X).val + ⟪X, ξ⟫ • ξ,
        (HorizontalIdeal.proj hK Y).val + ⟪Y, ξ⟫ • ξ⁆ := by rw [← hX, ← hY]
    _ = ⁅(HorizontalIdeal.proj hK X).val, (HorizontalIdeal.proj hK Y).val⁆ +
          ⟪Y, ξ⟫ • ⁅(HorizontalIdeal.proj hK X).val, ξ⁆ +
          (⟪X, ξ⟫ • ⁅ξ, (HorizontalIdeal.proj hK Y).val⁆ +
            ⟪X, ξ⟫ • (⟪Y, ξ⟫ • ⁅ξ, ξ⁆)) := by
      simp only [add_lie, lie_add, smul_lie, lie_smul, smul_add, smul_smul]
      module
    _ = ⟪X, ξ⟫ • ⁅ξ, Y⁆ - ⟪Y, ξ⟫ • ⁅ξ, X⁆ := by
      rw [hhh, lie_self, smul_zero, smul_zero, add_zero, zero_add,
        ← lie_skew (HorizontalIdeal.proj hK X).val ξ, hξX, hξY, smul_neg]
      abel

private def kenmotsuSkewOp (ξ : L) : L →ₗ[ℝ] L where
  toFun Y := ⁅ξ, Y⁆ + Y - ⟪Y, ξ⟫ • ξ
  map_add' Y₁ Y₂ := by
    simp only [lie_add, inner_add_left, add_smul]
    abel
  map_smul' c Y := by
    simp only [lie_smul, real_inner_smul_left, RingHom.id_apply, smul_sub, smul_add, mul_smul]

omit [FiniteDimensional ℝ L] in
private theorem kenmotsuSkewOp_apply (ξ Y : L) :
    kenmotsuSkewOp ξ Y = ⁅ξ, Y⁆ + Y - ⟪Y, ξ⟫ • ξ := by
  rfl

private theorem kenmotsuSkewOp_ξ (hK : IsKenmotsuLieAlgebra φ ξ) :
    kenmotsuSkewOp ξ ξ = 0 := by
  rw [kenmotsuSkewOp_apply, lie_self, zero_add, hK.inner_ξ_ξ, one_smul, sub_self]

private theorem inner_kenmotsuSkewOp_ξ (hK : IsKenmotsuLieAlgebra φ ξ) (Y : L) :
    ⟪kenmotsuSkewOp ξ Y, ξ⟫ = 0 := by
  rw [kenmotsuSkewOp_apply, inner_sub_left, inner_add_left, hK.inner_lie_ξ ξ Y, zero_add,
    real_inner_smul_left, hK.inner_ξ_ξ, mul_one, sub_self]

private theorem inner_kenmotsuSkewOp_add (hK : IsKenmotsuLieAlgebra φ ξ) (Y Z : L) :
    ⟪kenmotsuSkewOp ξ Y, Z⟫ + ⟪Y, kenmotsuSkewOp ξ Z⟫ = 0 := by
  have hY : kenmotsuSkewOp ξ Y =
      (horizontalDeriv hK (HorizontalIdeal.proj hK Y) + HorizontalIdeal.proj hK Y).val := by
    rw [kenmotsuSkewOp_apply, HorizontalIdeal.val_add, horizontalDeriv_val,
      HorizontalIdeal.val_proj, lie_sub, lie_smul, lie_self, smul_zero, sub_zero]
    abel
  have hZ : kenmotsuSkewOp ξ Z =
      (horizontalDeriv hK (HorizontalIdeal.proj hK Z) + HorizontalIdeal.proj hK Z).val := by
    rw [kenmotsuSkewOp_apply, HorizontalIdeal.val_add, horizontalDeriv_val,
      HorizontalIdeal.val_proj, lie_sub, lie_smul, lie_self, smul_zero, sub_zero]
    abel
  have hD : ⟪horizontalDeriv hK (HorizontalIdeal.proj hK Y), HorizontalIdeal.proj hK Z⟫ +
      ⟪horizontalDeriv hK (HorizontalIdeal.proj hK Z), HorizontalIdeal.proj hK Y⟫ =
      -2 * ⟪HorizontalIdeal.proj hK Y, HorizontalIdeal.proj hK Z⟫ := by
    have h1 := two_mul_inner_horizontal_metricLeviCivita_ξ hK
      (HorizontalIdeal.proj hK Y) (HorizontalIdeal.proj hK Z)
    have h2 := hK.inner_metricLeviCivita_ξ
      (HorizontalIdeal.proj hK Y).val (HorizontalIdeal.proj hK Z).val
    rw [(HorizontalIdeal.proj hK Y).val_inner_ξ, (HorizontalIdeal.proj hK Z).val_inner_ξ,
      mul_zero, add_zero, ← HorizontalIdeal.inner_eq] at h2
    linarith
  have hterm1 : ⟪kenmotsuSkewOp ξ Y, Z⟫ =
      ⟪kenmotsuSkewOp ξ Y, (HorizontalIdeal.proj hK Z).val⟫ := by
    conv_lhs => rw [HorizontalIdeal.eq_proj_add_smul_ξ hK Z]
    rw [inner_add_right, real_inner_smul_right, inner_kenmotsuSkewOp_ξ hK Y, mul_zero, add_zero]
  have hterm2 : ⟪Y, kenmotsuSkewOp ξ Z⟫ =
      ⟪(HorizontalIdeal.proj hK Y).val, kenmotsuSkewOp ξ Z⟫ := by
    conv_lhs => rw [HorizontalIdeal.eq_proj_add_smul_ξ hK Y]
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (kenmotsuSkewOp ξ Z) ξ,
      inner_kenmotsuSkewOp_ξ hK Z, mul_zero, add_zero]
  rw [hterm1, hterm2, hY, hZ]
  simp only [← HorizontalIdeal.inner_eq, inner_add_left, inner_add_right,
    real_inner_comm (horizontalDeriv hK (HorizontalIdeal.proj hK Z)) (HorizontalIdeal.proj hK Y)]
  linarith

/-- Global formula for the Levi-Civita product on any Kenmotsu Lie algebra:
`∇_X Y = ⟪Y, ξ⟫ • X - ⟪X, Y⟫ • ξ + ⟪X, ξ⟫ • (⁅ξ, Y⁆ + Y - ⟪Y, ξ⟫ • ξ)`. -/
theorem metricLeviCivita_eq_of_isKenmotsuLieAlgebra (hK : IsKenmotsuLieAlgebra φ ξ) (X Y : L) :
    LieAlgebra.metricLeviCivita X Y =
      ⟪Y, ξ⟫ • X - ⟪X, Y⟫ • ξ + ⟪X, ξ⟫ • (⁅ξ, Y⁆ + Y - ⟪Y, ξ⟫ • ξ) := by
  let U : L → L → L := fun A B ↦ ⟪B, ξ⟫ • A - ⟪A, B⟫ • ξ + ⟪A, ξ⟫ • kenmotsuSkewOp ξ B
  have htor : ∀ A B : L, U A B - U B A = ⁅A, B⁆ := fun A B ↦ by
    simp only [U, kenmotsuSkewOp_apply, real_inner_comm A B, smul_sub, smul_add,
      bracket_eq_of_isKenmotsuLieAlgebra hK A B]
    module
  have hmet : ∀ A B C : L, ⟪U A B, C⟫ + ⟪B, U A C⟫ = 0 := fun A B C ↦ by
    simp only [U, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm C ξ, real_inner_comm A B,
      real_inner_comm ξ B]
    linear_combination ⟪A, ξ⟫ * inner_kenmotsuSkewOp_add hK B C
  exact (LieAlgebra.eq_metricLeviCivita_of_torsionFree_of_metricCompatible U htor hmet X Y).symm

/-- Every Kenmotsu Lie algebra has constant sectional curvature `-1`:
`R(W, X) Y = ⟪W, Y⟫ • X - ⟪X, Y⟫ • W`. -/
theorem metricCurvature_eq_of_isKenmotsuLieAlgebra (hK : IsKenmotsuLieAlgebra φ ξ) (W X Y : L) :
    LieAlgebra.metricCurvature W X Y = ⟪W, Y⟫ • X - ⟪X, Y⟫ • W := by
  let A := kenmotsuSkewOp ξ
  have hU (P Q : L) :
      LieAlgebra.metricLeviCivita P Q = ⟪Q, ξ⟫ • P - ⟪P, Q⟫ • ξ + ⟪P, ξ⟫ • A Q :=
    metricLeviCivita_eq_of_isKenmotsuLieAlgebra hK P Q
  have hAξ : A ξ = 0 := kenmotsuSkewOp_ξ hK
  have hinnerAξ (Q : L) : ⟪A Q, ξ⟫ = 0 := inner_kenmotsuSkewOp_ξ hK Q
  have hAskew (P Q : L) : ⟪A P, Q⟫ = -⟪P, A Q⟫ := by
    linarith [inner_kenmotsuSkewOp_add hK P Q]
  have hbr (P Q : L) :
      ⁅P, Q⁆ = ⟪P, ξ⟫ • A Q - ⟪P, ξ⟫ • Q - ⟪Q, ξ⟫ • A P + ⟪Q, ξ⟫ • P := by
    rw [bracket_eq_of_isKenmotsuLieAlgebra hK P Q]
    simp only [A, kenmotsuSkewOp_apply]
    module
  have hUU (P Q R : L) :
      LieAlgebra.metricLeviCivita P (LieAlgebra.metricLeviCivita Q R) =
        (-⟪Q, R⟫ + ⟪Q, ξ⟫ * ⟪R, ξ⟫) • P -
          (⟪R, ξ⟫ * ⟪P, Q⟫ - ⟪Q, R⟫ * ⟪P, ξ⟫ + ⟪Q, ξ⟫ * ⟪P, A R⟫) • ξ +
          ⟪P, ξ⟫ • (⟪R, ξ⟫ • A Q + ⟪Q, ξ⟫ • A (A R)) := by
    rw [hU P (LieAlgebra.metricLeviCivita Q R), hU Q R]
    have h1 : ⟪⟪R, ξ⟫ • Q - ⟪Q, R⟫ • ξ + ⟪Q, ξ⟫ • A R, ξ⟫ =
        -⟪Q, R⟫ + ⟪Q, ξ⟫ * ⟪R, ξ⟫ := by
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hK.inner_ξ_ξ, hinnerAξ R]
      ring
    have h2 : ⟪P, ⟪R, ξ⟫ • Q - ⟪Q, R⟫ • ξ + ⟪Q, ξ⟫ • A R⟫ =
        ⟪R, ξ⟫ * ⟪P, Q⟫ - ⟪Q, R⟫ * ⟪P, ξ⟫ + ⟪Q, ξ⟫ * ⟪P, A R⟫ := by
      rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right]
    have h3 : A (⟪R, ξ⟫ • Q - ⟪Q, R⟫ • ξ + ⟪Q, ξ⟫ • A R) =
        ⟪R, ξ⟫ • A Q + ⟪Q, ξ⟫ • A (A R) := by
      rw [map_add, map_sub, map_smul, map_smul, map_smul, hAξ, smul_zero, sub_zero]
    rw [h1, h2, h3]
  have hbrU :
      LieAlgebra.metricLeviCivita ⁅W, X⁆ Y =
        ⟪Y, ξ⟫ • (⟪W, ξ⟫ • A X - ⟪W, ξ⟫ • X - ⟪X, ξ⟫ • A W + ⟪X, ξ⟫ • W) -
          (-⟪W, ξ⟫ * ⟪X, A Y⟫ - ⟪W, ξ⟫ * ⟪X, Y⟫ +
            ⟪X, ξ⟫ * ⟪W, A Y⟫ + ⟪X, ξ⟫ * ⟪W, Y⟫) • ξ := by
    rw [hU ⁅W, X⁆ Y, hK.inner_lie_ξ W X, zero_smul, add_zero, hbr W X]
    congr 2
    rw [inner_add_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      hAskew X Y, hAskew W Y]
    ring
  rw [LieAlgebra.metricCurvature_def, hUU W X Y, hUU X W Y, hbrU, real_inner_comm W X]
  module

/-- Every `(2n + 1)`-dimensional Kenmotsu Lie algebra is Einstein with Ricci curvature
`Ric(X, Y) = -2n ⟪X, Y⟫`. -/
theorem metricRicci_eq_neg_two_mul_finrank (hK : IsKenmotsuLieAlgebra φ ξ)
    {n : ℕ} (hdim : Module.finrank ℝ L = 2 * n + 1) (X Y : L) :
    LieAlgebra.metricRicci X Y = (-2 * (n : ℝ)) * ⟪X, Y⟫ := by
  let b := stdOrthonormalBasis ℝ L
  rw [LieAlgebra.metricRicci_eq_sum_inner b]
  have hterm (i : Fin (Module.finrank ℝ L)) :
      ⟪b i, LieAlgebra.metricCurvature (b i) X Y⟫ =
        ⟪X, b i⟫ * ⟪b i, Y⟫ - ⟪X, Y⟫ := by
    rw [metricCurvature_eq_of_isKenmotsuLieAlgebra hK (b i) X Y, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm X (b i),
      b.inner_eq_ite i i, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one, mul_comm]
  simp_rw [hterm, Finset.sum_sub_distrib, b.sum_inner_mul_inner X Y, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
  push_cast
  ring

end ClassificationAndRicci

end Papers.arxiv_2407_16506
