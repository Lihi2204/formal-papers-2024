module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_03766.RiccatiDRE

/-!
# Projection-Free Coupled Differential Riccati Equation

This module formalizes Theorem 4.6 (`\label{thm-general-p}`, equations (4.19)–(4.24)) and the
decoupled special case (`ex_article.tex:868`) of Ala' Alalabi and Kirsten Morris,
*Finite-time Linear-Quadratic optimal control of partial differential-algebraic equations*
(`arXiv:2404.03766v1`).

## Main declarations

* `RadialPDAE.E1InvToX1`, `RadialPDAE.A0StarInv`: bounded inverse operators `E₁⁻¹ : Z →L[ℝ] X₁`
  and `A₀⁻† : X →L[ℝ] Z` on the Weierstrass subspaces.
* `RadialPDAE.QuadraticWeights.Pi0`, `RadialPDAE.QuadraticWeights.Pi0Tilde` (equations (4.19),
  (4.20b)): algebraic Riccati operators `Π₀ = -A₀⁻† Q₀` and `Π̃₀ = P^{Z₀}† Π₀ P^{X₀}`.
* `RadialPDAE.QuadraticWeights.Pi1Tilde` (equation (4.20a)): lifted Riccati operator
  `Π̃₁(t) = P^{Z₁}† E₁⁻† Π₁(t) E₁⁻¹ P^{Z₁} : Z →L[ℝ] Z`.
* `RadialPDAE.QuadraticWeights.optControl_eq_noProjection_feedback` (Theorem 4.6(1),
  equation (4.21)): optimal feedback law `u^{opt}(t) = -R⁻¹ B† (Π̃₀ + Π̃₁(t) E) x^{opt}(t)`.
* `RadialPDAE.QuadraticWeights.A_adjoint_Pi0Tilde_apply`,
  `RadialPDAE.QuadraticWeights.Pi0Tilde_unique_on_X0` (Theorem 4.6(2), equation (4.22)):
  algebraic equation `A† Π̃₀ x = -Q P^{X₀} x` and uniqueness on `X₀`.
* `RadialPDAE.QuadraticWeights.Pi1Tilde_hasDerivWithinAt_dre_reduced`,
  `RadialPDAE.QuadraticWeights.Pi1Tilde_hasDerivWithinAt_dre_along_optState`,
  `RadialPDAE.QuadraticWeights.Pi1Tilde_hasDerivWithinAt_dre_of_Q_comp_PX0_eq_zero`,
  `RadialPDAE.QuadraticWeights.Pi1Tilde_final` (Theorem 4.6(3), equations (4.23a)–(4.23b)):
  projection-free differential Riccati equations and terminal condition `E† Π̃₁(t_f) E = G`.
* `RadialPDAE.QuadraticWeights.cost_optControl_eq_Pi1Tilde` (Theorem 4.6(4), equation (4.24)):
  minimum cost `J(x_i, u^{opt}; t₀, t_f) = ⟨E x_i, Π̃₁(t₀) E x_i⟩_Z`.

## Source correspondence

Corresponds to `ex_article.tex` (`arXiv:2404.03766v1`):
* `\label{thm-general-p}` (Theorem 4.6, equations (4.19)–(4.24)): `Pi0`, `Pi0Tilde`,
  `Pi1Tilde`, `optControl_eq_noProjection_feedback`, `A_adjoint_Pi0Tilde_apply`,
  `Pi0Tilde_unique_on_X0`, `Pi1Tilde_hasDerivWithinAt_dre_reduced`,
  `Pi1Tilde_hasDerivWithinAt_dre_along_optState`, `Pi1Tilde_final`,
  `cost_optControl_eq_Pi1Tilde`.
* Section 4 remark (`ex_article.tex:868`): `Pi0Tilde_eq_zero_of_Q_comp_PX0_eq_zero`,
  `Pi1Tilde_hasDerivWithinAt_dre_of_Q_comp_PX0_eq_zero`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 4.6 equation (4.23a): the `R⁻¹` / `Π̃₀` form
holds identically along all optimal trajectories `x^{opt}(t)` (and on all of `D(A)` whenever
`Q P^{X₀} = 0` or `E† Π̃₁(t) B R⁻¹ B† Π̃₀ = 0`), whereas on general `x ∈ D(A)` outside the
algebraic consistency manifold `Π̃₁(t)` satisfies the `R̃⁻¹` projection-free DRE
(`Pi1Tilde_hasDerivWithinAt_dre_reduced`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_03766

namespace RadialPDAE

section NoProjection

variable {X Z U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-! ### 1. Lifted Weierstrass Inverse Operators `E₁⁻¹` and `A₀⁻†` -/

/-- The bounded inverse `E₁⁻¹` viewed as a continuous linear map `Z →L[ℝ] X₁`. -/
def E1InvToX1 (sys : RadialPDAE X Z U) : Z →L[ℝ] sys.X1 :=
  sys.E1Inv.codRestrict sys.X1 fun z ↦ by
    rw [sys.mem_X1_iff]
    exact sys.PX1_E1Inv_apply z

@[simp, grind =]
theorem coe_E1InvToX1_apply (sys : RadialPDAE X Z U) (z : Z) :
    (sys.E1InvToX1 z : X) = sys.E1Inv z := by rfl

@[simp]
theorem E1InvToX1_comp_PZ1 (sys : RadialPDAE X Z U) :
    sys.E1InvToX1.comp sys.PZ1 = sys.E1InvToX1 := by
  ext z : 1
  exact Subtype.ext (sys.E1Inv_PZ1_apply z)

@[simp]
theorem E1InvToX1_comp_E (sys : RadialPDAE X Z U) :
    sys.E1InvToX1.comp sys.E = sys.projX1 := by
  ext x : 1
  exact Subtype.ext (sys.E1Inv_E_apply x)

@[simp]
theorem E_comp_inclX1_comp_E1InvToX1 (sys : RadialPDAE X Z U) :
    sys.E.comp (sys.inclX1.comp sys.E1InvToX1) = sys.PZ1 := by
  ext z
  exact sys.E_E1Inv_apply z

/-- Adjoint intertwining `⟪E x, E1InvToX1† x₁⟫_Z = ⟪projX1 x, x₁⟫_{X₁}`. -/
theorem inner_E_E1InvToX1_adjoint (sys : RadialPDAE X Z U) (x : X) (x1 : sys.X1) :
    ⟪sys.E x, sys.E1InvToX1.adjoint x1⟫ = ⟪sys.projX1 x, x1⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h : sys.E1InvToX1 (sys.E x) = sys.projX1 x :=
    DFunLike.congr_fun sys.E1InvToX1_comp_E x
  rw [h]

/-- Adjoint intertwining `⟪B u, E1InvToX1† x₁⟫_Z = ⟪B̃₁ u, x₁⟫_{X₁}`. -/
theorem inner_B_E1InvToX1_adjoint (sys : RadialPDAE X Z U) (u : U) (x1 : sys.X1) :
    ⟪sys.B u, sys.E1InvToX1.adjoint x1⟫ = ⟪sys.B1Tilde u, x1⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- `B† (E1InvToX1† x₁) = B̃₁† x₁` for every `x₁ ∈ X₁`. -/
theorem B_adjoint_E1InvToX1_adjoint (sys : RadialPDAE X Z U) (x1 : sys.X1) :
    sys.B.adjoint (sys.E1InvToX1.adjoint x1) = sys.B1Tilde.adjoint x1 := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, sys.inner_B_E1InvToX1_adjoint u x1,
    ContinuousLinearMap.adjoint_inner_right]

/-- The bounded inverse `A₀⁻† : X →L[ℝ] Z` defined as the Hilbert-space adjoint of `A₀⁻¹`. -/
def A0StarInv (sys : RadialPDAE X Z U) : X →L[ℝ] Z :=
  sys.A0Inv.adjoint

theorem A0StarInv_def (sys : RadialPDAE X Z U) : sys.A0StarInv = sys.A0Inv.adjoint := by rfl

/-- For every `x ∈ X`, `A₀⁻† x` lies in `D(A†)`. -/
theorem A0StarInv_mem_adjoint_domain (sys : RadialPDAE X Z U) (x : X) :
    sys.A0StarInv x ∈ sys.A.adjoint.domain := by
  refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨sys.PX0.adjoint x, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, sys.PX0 (v : X)⟫ = ⟪sys.A0Inv.adjoint x, sys.A v⟫
  rw [ContinuousLinearMap.adjoint_inner_left, sys.A0Inv_A v, PX0_apply]

/-- Right inverse identity `A† (A₀⁻† x) = P^{X₀}† x` for every `x ∈ X`. -/
theorem A_adjoint_A0StarInv (sys : RadialPDAE X Z U) (x : X) :
    sys.A.adjoint ⟨sys.A0StarInv x, sys.A0StarInv_mem_adjoint_domain x⟩ = sys.PX0.adjoint x := by
  refine LinearPMap.adjoint_apply_eq sys.dense_domain_A _ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, sys.PX0 (v : X)⟫ = ⟪sys.A0Inv.adjoint x, sys.A v⟫
  rw [ContinuousLinearMap.adjoint_inner_left, sys.A0Inv_A v, PX0_apply]

/-- Left inverse identity `A₀⁻† (A† y) = P^{Z₀}† y` for every `y ∈ D(A†)`. -/
theorem A0StarInv_A_adjoint (sys : RadialPDAE X Z U) (y : sys.A.adjoint.domain) :
    sys.A0StarInv (sys.A.adjoint y) = sys.PZ0.adjoint (y : Z) := by
  refine ext_inner_left ℝ fun z ↦ ?_
  rw [A0StarInv_def, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
    LinearPMap.adjoint_isFormalAdjoint sys.dense_domain_A y ⟨sys.A0Inv z, sys.A0Inv_mem_domain z⟩,
    sys.A_A0Inv z, PZ0_apply, real_inner_comm]

@[simp]
theorem PZ0Adj_comp_A0StarInv (sys : RadialPDAE X Z U) :
    sys.PZ0.adjoint.comp sys.A0StarInv = sys.A0StarInv := by
  ext x
  refine ext_inner_left ℝ fun z ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    A0StarInv_def, sys.A0Inv_PZ0_apply]

@[simp]
theorem PZ1Adj_comp_A0StarInv (sys : RadialPDAE X Z U) :
    sys.PZ1.adjoint.comp sys.A0StarInv = 0 := by
  ext x
  refine ext_inner_left ℝ fun z ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    A0StarInv_def, zero_apply, inner_zero_right]
  have h : sys.A0Inv (sys.PZ1 z) = 0 := DFunLike.congr_fun sys.A0Inv_comp_PZ1 z
  rw [h, inner_zero_left]

@[simp]
theorem A0StarInv_comp_PX0Adj (sys : RadialPDAE X Z U) :
    sys.A0StarInv.comp sys.PX0.adjoint = sys.A0StarInv := by
  ext x
  refine ext_inner_left ℝ fun z ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, A0StarInv_def,
    ContinuousLinearMap.adjoint_inner_right, sys.PX0_A0Inv_apply]

@[simp]
theorem A0StarInv_comp_PX1Adj (sys : RadialPDAE X Z U) :
    sys.A0StarInv.comp sys.PX1.adjoint = 0 := by
  ext x
  refine ext_inner_left ℝ fun z ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, A0StarInv_def,
    ContinuousLinearMap.adjoint_inner_right, zero_apply, inner_zero_right]
  have h : sys.PX1 (sys.A0Inv z) = 0 := DFunLike.congr_fun sys.PX1_comp_A0Inv z
  rw [h, inner_zero_left]

/-- `B† (A₀⁻† (x₀ : X)) = B̃₀† x₀` for every `x₀ ∈ X₀`. -/
theorem B_adjoint_A0StarInv_coe (sys : RadialPDAE X Z U) (x0 : sys.X0) :
    sys.B.adjoint (sys.A0StarInv (x0 : X)) = sys.B0Tilde.adjoint x0 := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, A0StarInv_def,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  rfl

namespace QuadraticWeights

variable {sys : RadialPDAE X Z U}

/-! ### 2. Lifted Riccati Operators `Π₀`, `Π̃₀`, and `Π̃₁(t)` (Equations (4.19)–(4.20)) -/

/-- The algebraic Riccati operator `Π₀ = -A₀⁻† Q₀ : X₀ →L[ℝ] Z` (equation (4.19)), taking values in
`range P^{Z₀}† ⊂ Z`. -/
def Pi0 (w : QuadraticWeights sys) : sys.X0 →L[ℝ] Z :=
  -(sys.A0StarInv.comp (sys.inclX0.comp w.Q0))

theorem Pi0_def (w : QuadraticWeights sys) :
    w.Pi0 = -(sys.A0StarInv.comp (sys.inclX0.comp w.Q0)) := by rfl

@[simp]
theorem PZ0Adj_comp_Pi0 (w : QuadraticWeights sys) :
    sys.PZ0.adjoint.comp w.Pi0 = w.Pi0 := by
  ext x0
  simp only [ContinuousLinearMap.comp_apply, Pi0_def, neg_apply, map_neg]
  congr 1
  exact DFunLike.congr_fun sys.PZ0Adj_comp_A0StarInv _

/-- The lifted algebraic Riccati operator `Π̃₀ = P^{Z₀}† Π₀ P^{X₀} : X →L[ℝ] Z`
(equation (4.20b)). -/
def Pi0Tilde (w : QuadraticWeights sys) : X →L[ℝ] Z :=
  w.Pi0.comp sys.projX0

theorem Pi0Tilde_def (w : QuadraticWeights sys) : w.Pi0Tilde = w.Pi0.comp sys.projX0 := by rfl

theorem Pi0Tilde_eq_neg_A0StarInv_Q_PX0 (w : QuadraticWeights sys) :
    w.Pi0Tilde = -(sys.A0StarInv.comp (w.Q.comp sys.PX0)) := by
  ext x
  refine ext_inner_left ℝ fun z ↦ ?_
  simp only [Pi0Tilde_def, Pi0_def, ContinuousLinearMap.comp_apply,
    neg_apply, inner_neg_right, A0StarInv_def,
    ContinuousLinearMap.adjoint_inner_right, inclX0_apply]
  congr 1
  have hz_eq : sys.A0Inv z = (sys.projX0 (sys.A0Inv z) : X) := (sys.PX0_A0Inv_apply z).symm
  have h1 : ⟪sys.A0Inv z, ((w.Q0 (sys.projX0 x) : sys.X0) : X)⟫ =
      ⟪sys.projX0 (sys.A0Inv z), w.Q0 (sys.projX0 x)⟫ := by
    conv_lhs => rw [hz_eq]
    rfl
  rw [h1, w.inner_Q0, ← hz_eq]
  rfl

@[simp]
theorem Pi0Tilde_comp_PX0 (w : QuadraticWeights sys) : w.Pi0Tilde.comp sys.PX0 = w.Pi0Tilde := by
  ext x
  simp [Pi0Tilde_eq_neg_A0StarInv_Q_PX0]

@[simp]
theorem Pi0Tilde_comp_PX1 (w : QuadraticWeights sys) : w.Pi0Tilde.comp sys.PX1 = 0 := by
  ext x
  have h0 : sys.PX0 (sys.PX1 x) = 0 := DFunLike.congr_fun sys.PX0_comp_PX1 x
  simp [Pi0Tilde_eq_neg_A0StarInv_Q_PX0, h0]

@[simp]
theorem PZ0Adj_comp_Pi0Tilde (w : QuadraticWeights sys) :
    sys.PZ0.adjoint.comp w.Pi0Tilde = w.Pi0Tilde := by
  ext x
  simp only [Pi0Tilde_def, ContinuousLinearMap.comp_apply]
  exact DFunLike.congr_fun w.PZ0Adj_comp_Pi0 (sys.projX0 x)

@[simp]
theorem PZ1Adj_comp_Pi0Tilde (w : QuadraticWeights sys) :
    sys.PZ1.adjoint.comp w.Pi0Tilde = 0 := by
  ext x
  simp only [Pi0Tilde_eq_neg_A0StarInv_Q_PX0, ContinuousLinearMap.comp_apply,
    neg_apply, map_neg, zero_apply, neg_eq_zero]
  exact DFunLike.congr_fun sys.PZ1Adj_comp_A0StarInv _

/-- `B† (Π̃₀ x) = -B̃₀† (Q₀ (projX0 x))` for every `x ∈ X`. -/
theorem B_adjoint_Pi0Tilde_apply (w : QuadraticWeights sys) (x : X) :
    sys.B.adjoint (w.Pi0Tilde x) = -(sys.B0Tilde.adjoint (w.Q0 (sys.projX0 x))) := by
  rw [Pi0Tilde_def, ContinuousLinearMap.comp_apply, Pi0_def, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_neg]
  congr 1
  exact sys.B_adjoint_A0StarInv_coe _

/-- **Theorem 4.6(2), equation (4.22)**: for every `x ∈ X`, `Π̃₀ x ∈ D(A†)` and
`A† (Π̃₀ x) = -Q P^{X₀} x`. -/
theorem Pi0Tilde_mem_adjoint_domain (w : QuadraticWeights sys) (x : X) :
    w.Pi0Tilde x ∈ sys.A.adjoint.domain := by
  rw [Pi0Tilde_eq_neg_A0StarInv_Q_PX0]
  simp only [ContinuousLinearMap.comp_apply, neg_apply]
  exact sys.A.adjoint.domain.neg_mem (sys.A0StarInv_mem_adjoint_domain _)

/-- **Theorem 4.6(2), equation (4.22)**: `A† (Π̃₀ x) = -Q P^{X₀} x` for every `x ∈ X`. -/
theorem A_adjoint_Pi0Tilde_apply (w : QuadraticWeights sys) (x : X) :
    sys.A.adjoint ⟨w.Pi0Tilde x, w.Pi0Tilde_mem_adjoint_domain x⟩ = -(w.Q (sys.PX0 x)) := by
  have heq : (⟨w.Pi0Tilde x, w.Pi0Tilde_mem_adjoint_domain x⟩ : sys.A.adjoint.domain) =
      -⟨sys.A0StarInv (w.Q (sys.PX0 x)), sys.A0StarInv_mem_adjoint_domain _⟩ := by
    apply Subtype.ext
    change w.Pi0Tilde x = -(sys.A0StarInv (w.Q (sys.PX0 x)))
    rw [Pi0Tilde_eq_neg_A0StarInv_Q_PX0]
    rfl
  rw [heq, sys.A.adjoint.map_neg, sys.A_adjoint_A0StarInv]
  congr 1
  have hid : sys.PX1.adjoint + sys.PX0.adjoint = ContinuousLinearMap.id ℝ X := by
    rw [← map_add, sys.PX1_add_PX0, ContinuousLinearMap.adjoint_id]
  have h10 : sys.PX1.adjoint (w.Q (sys.PX0 x)) = 0 := DFunLike.congr_fun w.PX1Adj_Q_PX0 x
  calc sys.PX0.adjoint (w.Q (sys.PX0 x))
      = sys.PX1.adjoint (w.Q (sys.PX0 x)) + sys.PX0.adjoint (w.Q (sys.PX0 x)) := by
          rw [h10, zero_add]
    _ = (sys.PX1.adjoint + sys.PX0.adjoint) (w.Q (sys.PX0 x)) := rfl
    _ = w.Q (sys.PX0 x) := by rw [hid, ContinuousLinearMap.id_apply]

/-- **Theorem 4.6(2), uniqueness on `X₀`**: any `P₀ : X →L[ℝ] Z` taking values in `range P^{Z₀}†`
and vanishing on `X₁` that solves `A† (P₀ x) = -Q P^{X₀} x` for all `x ∈ X` equals `Π̃₀`. -/
theorem Pi0Tilde_unique_on_X0 (w : QuadraticWeights sys) (P0 : X →L[ℝ] Z)
    (hZ0 : sys.PZ0.adjoint.comp P0 = P0)
    (_hX1 : P0.comp sys.PX1 = 0)
    (heq : ∀ x : X, ∃ hx : P0 x ∈ sys.A.adjoint.domain,
      sys.A.adjoint ⟨P0 x, hx⟩ = -(w.Q (sys.PX0 x))) :
    P0 = w.Pi0Tilde := by
  ext x
  obtain ⟨hx, hAx⟩ := heq x
  have hPZ0 : P0 x = sys.PZ0.adjoint (P0 x) := (DFunLike.congr_fun hZ0 x).symm
  have hrec := sys.A0StarInv_A_adjoint ⟨P0 x, hx⟩
  rw [hAx, ← hPZ0] at hrec
  rw [Pi0Tilde_eq_neg_A0StarInv_Q_PX0]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at hrec ⊢
  exact hrec.symm

/-- **Section 4 remark (`ex_article.tex:868`)**: when `Q P^{X₀} = 0` (i.e., no state penalty on
the algebraic subspace `X₀`), `Π̃₀ = 0`. -/
theorem Pi0Tilde_eq_zero_of_Q_comp_PX0_eq_zero (w : QuadraticWeights sys)
    (hQ0 : w.Q.comp sys.PX0 = 0) :
    w.Pi0Tilde = 0 := by
  rw [Pi0Tilde_eq_neg_A0StarInv_Q_PX0, hQ0, ContinuousLinearMap.comp_zero, neg_zero]

/-- The lifted differential Riccati operator
`Π̃₁(t) = P^{Z₁}† E₁⁻† Π₁(t) E₁⁻¹ P^{Z₁} : Z →L[ℝ] Z` (Theorem 4.6, equation (4.20a)). -/
def Pi1Tilde (w : QuadraticWeights sys) (t tf : ℝ) : Z →L[ℝ] Z :=
  sys.E1InvToX1.adjoint.comp ((w.Pi1 t tf).comp sys.E1InvToX1)

theorem Pi1Tilde_def (w : QuadraticWeights sys) (t tf : ℝ) :
    w.Pi1Tilde t tf = sys.E1InvToX1.adjoint.comp ((w.Pi1 t tf).comp sys.E1InvToX1) := by rfl

@[simp]
theorem Pi1Tilde_comp_PZ1 (w : QuadraticWeights sys) (t tf : ℝ) :
    (w.Pi1Tilde t tf).comp sys.PZ1 = w.Pi1Tilde t tf := by
  ext z : 1
  simp only [Pi1Tilde_def, ContinuousLinearMap.comp_apply]
  have h : sys.E1InvToX1 (sys.PZ1 z) = sys.E1InvToX1 z :=
    DFunLike.congr_fun sys.E1InvToX1_comp_PZ1 z
  rw [h]

@[simp]
theorem Pi1Tilde_comp_PZ0 (w : QuadraticWeights sys) (t tf : ℝ) :
    (w.Pi1Tilde t tf).comp sys.PZ0 = 0 := by
  ext z : 1
  have h0 : sys.E1Inv (sys.PZ0 z) = 0 := by
    calc sys.E1Inv (sys.PZ0 z) = sys.E1Inv (sys.PZ1 (sys.PZ0 z)) := by rw [sys.E1Inv_PZ1_apply]
      _ = 0 := by
          have h : sys.PZ1 (sys.PZ0 z) = 0 := DFunLike.congr_fun sys.PZ1_comp_PZ0 z
          rw [h, map_zero]
  have hsub : sys.E1InvToX1 (sys.PZ0 z) = 0 := Subtype.ext h0
  simp only [Pi1Tilde_def, ContinuousLinearMap.comp_apply, hsub, map_zero, zero_apply]

@[simp]
theorem PZ1Adj_comp_Pi1Tilde (w : QuadraticWeights sys) (t tf : ℝ) :
    sys.PZ1.adjoint.comp (w.Pi1Tilde t tf) = w.Pi1Tilde t tf := by
  ext z : 1
  refine ext_inner_left ℝ fun y ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    Pi1Tilde_def]
  have h : sys.E1InvToX1 (sys.PZ1 y) = sys.E1InvToX1 y :=
    DFunLike.congr_fun sys.E1InvToX1_comp_PZ1 y
  rw [h]

@[simp]
theorem PZ0Adj_comp_Pi1Tilde (w : QuadraticWeights sys) (t tf : ℝ) :
    sys.PZ0.adjoint.comp (w.Pi1Tilde t tf) = 0 := by
  ext z : 1
  refine ext_inner_left ℝ fun y ↦ ?_
  simp only [Pi1Tilde_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, zero_apply, inner_zero_right]
  have h1 : sys.E1InvToX1 (sys.PZ1 y) = sys.E1InvToX1 y := Subtype.ext (sys.E1Inv_PZ1_apply y)
  have h0 : sys.E1InvToX1 (sys.PZ0 y) = 0 := by
    rw [PZ0_apply, map_sub, h1, sub_self]
  rw [h0, inner_zero_left]

/-- `Π̃₁(t)` is self-adjoint on `Z` for all `t ≤ t_f`. -/
theorem isSelfAdjoint_Pi1Tilde (w : QuadraticWeights sys) {t tf : ℝ} (ht : t ≤ tf) :
    IsSelfAdjoint (w.Pi1Tilde t tf) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro y z
  change ⟪w.Pi1Tilde t tf y, z⟫ = ⟪y, w.Pi1Tilde t tf z⟫
  simp only [Pi1Tilde_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (w.isSelfAdjoint_Pi1 ht) _ _

/-- `Π̃₁(t)` is nonnegative on `Z` for all `t ≤ t_f`. -/
theorem Pi1Tilde_nonneg (w : QuadraticWeights sys) {t tf : ℝ} (ht : t ≤ tf) (z : Z) :
    0 ≤ ⟪z, w.Pi1Tilde t tf z⟫ := by
  simp only [Pi1Tilde_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  exact w.Pi1_nonneg ht _

/-- Strong continuity of `t ↦ Π̃₁(t) z` on `[t₀, t_f]` for every `z ∈ Z`. -/
theorem continuousOn_Pi1Tilde_apply (w : QuadraticWeights sys) {t0 tf : ℝ} (ht0 : t0 ≤ tf)
    (z : Z) :
    ContinuousOn (fun t ↦ w.Pi1Tilde t tf z) (Icc t0 tf) :=
  sys.E1InvToX1.adjoint.continuous.comp_continuousOn
    (w.continuousOn_Pi1_apply ht0 (sys.E1InvToX1 z))

/-- Fundamental pullback identity `⟪E x, Π̃₁(t) E y⟫_Z = ⟪projX1 x, Π₁(t) (projX1 y)⟫_{X₁}`. -/
theorem inner_E_Pi1Tilde_E_eq (w : QuadraticWeights sys) (t tf : ℝ) (x y : X) :
    ⟪sys.E x, w.Pi1Tilde t tf (sys.E y)⟫ = ⟪sys.projX1 x, w.Pi1 t tf (sys.projX1 y)⟫ := by
  simp only [Pi1Tilde_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have hx : sys.E1InvToX1 (sys.E x) = sys.projX1 x := DFunLike.congr_fun sys.E1InvToX1_comp_E x
  have hy : sys.E1InvToX1 (sys.E y) = sys.projX1 y := DFunLike.congr_fun sys.E1InvToX1_comp_E y
  rw [hx, hy]

/-- Operator pullback identity `E† Π̃₁(t) E = projX1† Π₁(t) projX1`. -/
theorem E_adjoint_Pi1Tilde_E_eq (w : QuadraticWeights sys) (t tf : ℝ) :
    sys.E.adjoint.comp ((w.Pi1Tilde t tf).comp sys.E) =
      sys.projX1.adjoint.comp ((w.Pi1 t tf).comp sys.projX1) := by
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact w.inner_E_Pi1Tilde_E_eq t tf x y

/-- Feedback pullback identity `B† (Π̃₁(t) E x) = B̃₁† (Π₁(t) (projX1 x))`. -/
theorem B_adjoint_Pi1Tilde_E_apply (w : QuadraticWeights sys) (t tf : ℝ) (x : X) :
    sys.B.adjoint (w.Pi1Tilde t tf (sys.E x)) =
      sys.B1Tilde.adjoint (w.Pi1 t tf (sys.projX1 x)) := by
  simp only [Pi1Tilde_def, ContinuousLinearMap.comp_apply, sys.B_adjoint_E1InvToX1_adjoint]
  have hx : sys.E1InvToX1 (sys.E x) = sys.projX1 x := DFunLike.congr_fun sys.E1InvToX1_comp_E x
  rw [hx]

/-! ### 3. Main Results of Theorem 4.6 -/

/-- **Theorem 4.6(1) (Projection-free feedback optimal control, equation (4.21))**:
For every `t ∈ [t₀, t_f]`,
$$u^{opt}(t) = -R^{-1} B^\dagger \bigl(\tilde{\Pi}_0 + \tilde{\Pi}_1(t) E\bigr) x^{opt}(t).$$ -/
theorem optControl_eq_noProjection_feedback (w : QuadraticWeights sys) (xi : X)
    {t0 t tf : ℝ} (h0 : t0 ≤ t) (hf : t ≤ tf) :
    w.optControl xi t0 tf t =
      -(w.RInv (sys.B.adjoint
        (w.Pi0Tilde (w.optState xi t0 tf t) +
          w.Pi1Tilde t tf (sys.E (w.optState xi t0 tf t))))) := by
  have hproj1 : sys.projX1 (w.optState xi t0 tf t) = w.optState1 xi t0 tf t := by
    apply Subtype.ext
    rw [coe_projX1_apply, optState_eq_add, map_add,
      sys.mem_X1_iff.mp (w.optState1 xi t0 tf t).2]
    have h0' : sys.PX1 (w.optState0 xi t0 tf t : X) = 0 := by
      rw [← sys.mem_X0_iff.mp (w.optState0 xi t0 tf t).2]
      exact DFunLike.congr_fun sys.PX1_comp_PX0 _
    rw [h0', add_zero]
  have hproj0 : sys.projX0 (w.optState xi t0 tf t) = w.optState0 xi t0 tf t := by
    apply Subtype.ext
    rw [coe_projX0_apply, optState_eq_add, map_add,
      sys.mem_X0_iff.mp (w.optState0 xi t0 tf t).2]
    have h1' : sys.PX0 (w.optState1 xi t0 tf t : X) = 0 := by
      rw [← sys.mem_X1_iff.mp (w.optState1 xi t0 tf t).2]
      exact DFunLike.congr_fun sys.PX0_comp_PX1 _
    rw [h1', zero_add]
  have hB :
      sys.B.adjoint
        (w.Pi0Tilde (w.optState xi t0 tf t) + w.Pi1Tilde t tf (sys.E (w.optState xi t0 tf t))) =
      sys.B1Tilde.adjoint (w.Pi1 t tf (w.optState1 xi t0 tf t)) -
        sys.B0Tilde.adjoint (w.Q0 (w.optState0 xi t0 tf t)) := by
    rw [map_add, w.B_adjoint_Pi0Tilde_apply, w.B_adjoint_Pi1Tilde_E_apply, hproj1, hproj0]
    abel
  have hpi1 := w.optControl_eq_Pi1_feedback xi h0 hf
  have hRT : w.RTilde (w.optControl xi t0 tf t) =
      -(sys.B1Tilde.adjoint (w.Pi1 t tf (w.optState1 xi t0 tf t))) := by
    calc w.RTilde (w.optControl xi t0 tf t)
        = w.RTilde (-(w.RTildeInv
            (sys.B1Tilde.adjoint (w.Pi1 t tf (w.optState1 xi t0 tf t))))) := by
            rw [hpi1]
      _ = -(w.RTilde (w.RTildeInv
            (sys.B1Tilde.adjoint (w.Pi1 t tf (w.optState1 xi t0 tf t))))) :=
            map_neg _ _
      _ = -(sys.B1Tilde.adjoint (w.Pi1 t tf (w.optState1 xi t0 tf t))) := by
            rw [w.RTilde_RTildeInv_apply]
  have hRu : w.R (w.optControl xi t0 tf t) =
      -(sys.B1Tilde.adjoint (w.Pi1 t tf (w.optState1 xi t0 tf t)) -
        sys.B0Tilde.adjoint (w.Q0 (w.optState0 xi t0 tf t))) := by
    rw [RTilde_apply] at hRT
    have hx0 : sys.B0Tilde (w.optControl xi t0 tf t) = -(w.optState0 xi t0 tf t) := by
      rw [optState0_def, state0_def, neg_neg]
    rw [hx0, map_neg, map_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hRT
    rw [hRT]
    abel
  rw [hB]
  calc w.optControl xi t0 tf t = w.RInv (w.R (w.optControl xi t0 tf t)) :=
        (w.RInv_R_apply _).symm
    _ = w.RInv _ := congrArg w.RInv hRu
    _ = _ := map_neg _ _

/-- **Unconditional projection-free weak DRE for `Π̃₁(t)`** on `D(A)`:
for all `x^a, x^b ∈ D(A)` and `r ∈ [t₀, t_f]` (with `t₀ < t_f`),
$$\begin{aligned}
\frac{d}{dt}\langle E x^a, \tilde{\Pi}_1(t) E x^b\rangle_Z\big|_{t=r}
&= -\langle E x^a, \tilde{\Pi}_1(r) A x^b\rangle_Z
   - \langle A x^a, \tilde{\Pi}_1(r) E x^b\rangle_Z \\
&\quad + \langle E x^a, \tilde{\Pi}_1(r) B \tilde{R}^{-1} B^\dagger \tilde{\Pi}_1(r) E x^b\rangle_Z
  - \langle x^a, Q P^{\mathcal{X}_1} x^b\rangle_X.
\end{aligned}$$ -/
theorem Pi1Tilde_hasDerivWithinAt_dre_reduced (w : QuadraticWeights sys) {t0 tf : ℝ} (ht0 : t0 < tf)
    (xa xb : sys.A.domain) {r : ℝ} (hr : r ∈ Icc t0 tf) :
    HasDerivWithinAt (fun t ↦ ⟪sys.E xa, w.Pi1Tilde t tf (sys.E xb)⟫)
      (-⟪sys.E xa, w.Pi1Tilde r tf (sys.A xb)⟫
       - ⟪sys.A xa, w.Pi1Tilde r tf (sys.E xb)⟫
       + ⟪sys.E xa, w.Pi1Tilde r tf
           (sys.B (w.RTildeInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E xb)))))⟫
       - ⟪(xa : X), w.Q (sys.PX1 xb)⟫)
      (Icc t0 tf) r := by
  let ya : sys.X1 := sys.projX1 (xa : X)
  let yb : sys.X1 := sys.projX1 (xb : X)
  have hya_dom : ya ∈ sys.T.domain :=
    (sys.mem_T_domain_iff ya).mpr (sys.PX1_mem_domain xa)
  have hyb_dom : yb ∈ sys.T.domain :=
    (sys.mem_T_domain_iff yb).mpr (sys.PX1_mem_domain xb)
  have hgen_ya :
      sys.T.generator ⟨ya, sys.T.generator_domain.symm ▸ hya_dom⟩ = sys.E1InvToX1 (sys.A xa) := by
    apply Subtype.ext
    rw [sys.T_generator_apply ya hya_dom, coe_E1InvToX1_apply]
    have h1 : (⟨(ya : X), (sys.mem_T_domain_iff ya).mp hya_dom⟩ : sys.A.domain) =
        ⟨sys.PX1 (xa : X), sys.PX1_mem_domain xa⟩ := rfl
    rw [h1, ← sys.intertwine_A xa]
    exact sys.E1Inv_PZ1_apply (sys.A xa)
  have hgen_yb :
      sys.T.generator ⟨yb, sys.T.generator_domain.symm ▸ hyb_dom⟩ = sys.E1InvToX1 (sys.A xb) := by
    apply Subtype.ext
    rw [sys.T_generator_apply yb hyb_dom, coe_E1InvToX1_apply]
    have h1 : (⟨(yb : X), (sys.mem_T_domain_iff yb).mp hyb_dom⟩ : sys.A.domain) =
        ⟨sys.PX1 (xb : X), sys.PX1_mem_domain xb⟩ := rfl
    rw [h1, ← sys.intertwine_A xb]
    exact sys.E1Inv_PZ1_apply (sys.A xb)
  have hd := w.Pi1_hasDerivWithinAt_dre ht0 hya_dom hyb_dom hr
  have hfn : (fun t ↦ ⟪ya, w.Pi1 t tf yb⟫) =
      fun t ↦ ⟪sys.E xa, w.Pi1Tilde t tf (sys.E xb)⟫ := by
    ext t
    exact (w.inner_E_Pi1Tilde_E_eq t tf (xa : X) (xb : X)).symm
  rw [hfn] at hd
  have ht1 : ⟪ya, w.Pi1 r tf (sys.T.generator ⟨yb, sys.T.generator_domain.symm ▸ hyb_dom⟩)⟫ =
      ⟪sys.E xa, w.Pi1Tilde r tf (sys.A xb)⟫ := by
    rw [hgen_yb, Pi1Tilde_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    have hx : sys.E1InvToX1 (sys.E xa) = ya := DFunLike.congr_fun sys.E1InvToX1_comp_E (xa : X)
    rw [hx]
  have ht2 : ⟪sys.T.generator ⟨ya, sys.T.generator_domain.symm ▸ hya_dom⟩, w.Pi1 r tf yb⟫ =
      ⟪sys.A xa, w.Pi1Tilde r tf (sys.E xb)⟫ := by
    rw [hgen_ya, Pi1Tilde_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    have hx : sys.E1InvToX1 (sys.E xb) = yb := DFunLike.congr_fun sys.E1InvToX1_comp_E (xb : X)
    rw [hx]
  have htQ : ⟪ya, w.Q1 yb⟫ = ⟪(xa : X), w.Q (sys.PX1 xb)⟫ := by
    rw [w.inner_Q1]
    have hsplit : ⟪(xa : X), w.Q (sys.PX1 xb)⟫ =
        ⟪sys.PX1 (xa : X), w.Q (sys.PX1 (sys.PX1 xb))⟫ +
          ⟪sys.PX0 (xa : X), w.Q (sys.PX0 (sys.PX1 xb))⟫ :=
      w.inner_Q_split (xa : X) (sys.PX1 xb)
    have h0 : sys.PX0 (sys.PX1 (xb : X)) = 0 := DFunLike.congr_fun sys.PX0_comp_PX1 (xb : X)
    rw [hsplit, sys.PX1_apply_PX1, h0, map_zero, inner_zero_right, add_zero]
    rfl
  have htB :
      ⟪w.Pi1 r tf ya, sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 r tf yb)))⟫ =
      ⟪sys.E xa, w.Pi1Tilde r tf
        (sys.B (w.RTildeInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E xb)))))⟫ := by
    rw [w.B_adjoint_Pi1Tilde_E_apply]
    let u : U := w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 r tf yb))
    have hself := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (w.isSelfAdjoint_Pi1Tilde hr.2) (sys.E xa) (sys.B u)
    change ⟪w.Pi1 r tf ya, sys.B1Tilde u⟫ = ⟪sys.E xa, w.Pi1Tilde r tf (sys.B u)⟫
    have hx : sys.E1InvToX1 (sys.E xa) = ya := DFunLike.congr_fun sys.E1InvToX1_comp_E (xa : X)
    calc ⟪w.Pi1 r tf ya, sys.B1Tilde u⟫
        = ⟪w.Pi1 r tf (sys.E1InvToX1 (sys.E xa)), sys.B1Tilde u⟫ := by rw [hx]
      _ = ⟪w.Pi1Tilde r tf (sys.E xa), sys.B u⟫ := by
          simp only [Pi1Tilde_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.adjoint_inner_left]
          rfl
      _ = ⟪sys.E xa, w.Pi1Tilde r tf (sys.B u)⟫ := hself
  convert hd using 1
  rw [ht1, ht2, htQ, htB]

/-- **Algebraic consistency identity**: whenever `x ∈ X` satisfies the algebraic constraint
`x₀ = -B̃₀ u` where `u = -R̃⁻¹ B† Π̃₁(r) E x` (in particular, along any optimal trajectory
`x^{opt}(r)`), we have `R⁻¹ B† (Π̃₁(r) E x + Π̃₀ x) = R̃⁻¹ B† Π̃₁(r) E x`. -/
theorem RInv_B_adjoint_Pi1Tilde_add_Pi0Tilde_eq_RTildeInv (w : QuadraticWeights sys)
    {r tf : ℝ} {x : X}
    (hcons : sys.projX0 x =
      -(sys.B0Tilde (-(w.RTildeInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E x))))))) :
    w.RInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E x)) + sys.B.adjoint (w.Pi0Tilde x)) =
      w.RTildeInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E x))) := by
  let u : U := w.RTildeInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E x)))
  have hu_def : w.RTilde u = sys.B.adjoint (w.Pi1Tilde r tf (sys.E x)) := w.RTilde_RTildeInv_apply _
  have hB0 : sys.B.adjoint (w.Pi0Tilde x) = -(sys.B0Tilde.adjoint (w.Q0 (sys.B0Tilde u))) := by
    rw [w.B_adjoint_Pi0Tilde_apply, hcons, map_neg]
    dsimp only [u]
    simp only [map_neg, neg_neg]
  have hsum : sys.B.adjoint (w.Pi1Tilde r tf (sys.E x)) + sys.B.adjoint (w.Pi0Tilde x) = w.R u := by
    rw [hB0, ← hu_def, RTilde_apply]
    abel
  rw [hsum, w.RInv_R_apply]

/-- **Theorem 4.6(3), equation (4.23a) along optimal trajectories**:
for any `x_i ∈ D(A)` and `r ∈ [t₀, t_f]` (with `t₀ < t_f`), evaluating at `x^b = x^{opt}(r) ∈ D(A)`
gives the coupled `R⁻¹` / `Π̃₀` differential Riccati identity (4.23a). -/
theorem Pi1Tilde_hasDerivWithinAt_dre_along_optState (w : QuadraticWeights sys) (xi : X)
    {t0 tf : ℝ} (ht0 : t0 < tf) (xa : sys.A.domain) {r : ℝ} (hr : r ∈ Icc t0 tf)
    (hxopt_dom : w.optState xi t0 tf r ∈ sys.A.domain) :
    HasDerivWithinAt (fun t ↦ ⟪sys.E xa, w.Pi1Tilde t tf (sys.E (w.optState xi t0 tf r))⟫)
      (-⟪sys.E xa, w.Pi1Tilde r tf (sys.A ⟨w.optState xi t0 tf r, hxopt_dom⟩)⟫
       - ⟪sys.A xa, w.Pi1Tilde r tf (sys.E (w.optState xi t0 tf r))⟫
       + ⟪sys.E xa, w.Pi1Tilde r tf
           (sys.B (w.RInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E (w.optState xi t0 tf r))))))⟫
       + ⟪sys.E xa, w.Pi1Tilde r tf
           (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde (w.optState xi t0 tf r)))))⟫
       - ⟪(xa : X), w.Q (sys.PX1 (w.optState xi t0 tf r))⟫)
      (Icc t0 tf) r := by
  let xb : sys.A.domain := ⟨w.optState xi t0 tf r, hxopt_dom⟩
  have hcons : sys.projX0 (xb : X) =
      -(sys.B0Tilde (-(w.RTildeInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E xb)))))) := by
    have hproj0 : sys.projX0 (w.optState xi t0 tf r) = w.optState0 xi t0 tf r := by
      apply Subtype.ext
      rw [coe_projX0_apply, optState_eq_add, map_add,
        sys.mem_X0_iff.mp (w.optState0 xi t0 tf r).2]
      have h1' : sys.PX0 (w.optState1 xi t0 tf r : X) = 0 := by
        rw [← sys.mem_X1_iff.mp (w.optState1 xi t0 tf r).2]
        exact DFunLike.congr_fun sys.PX0_comp_PX1 _
      rw [h1', zero_add]
    have hproj1 : sys.projX1 (w.optState xi t0 tf r) = w.optState1 xi t0 tf r := by
      apply Subtype.ext
      rw [coe_projX1_apply, optState_eq_add, map_add,
        sys.mem_X1_iff.mp (w.optState1 xi t0 tf r).2]
      have h0' : sys.PX1 (w.optState0 xi t0 tf r : X) = 0 := by
        rw [← sys.mem_X0_iff.mp (w.optState0 xi t0 tf r).2]
        exact DFunLike.congr_fun sys.PX1_comp_PX0 _
      rw [h0', add_zero]
    change sys.projX0 (w.optState xi t0 tf r) = _
    rw [hproj0, optState0_def, state0_def]
    congr 2
    rw [w.optControl_eq_Pi1_feedback xi hr.1 hr.2, w.B_adjoint_Pi1Tilde_E_apply, hproj1]
  have hR := w.RInv_B_adjoint_Pi1Tilde_add_Pi0Tilde_eq_RTildeInv (r := r) (tf := tf) hcons
  have hd := w.Pi1Tilde_hasDerivWithinAt_dre_reduced ht0 xa xb hr
  have hterm :
      ⟪sys.E xa, w.Pi1Tilde r tf
          (sys.B (w.RTildeInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E xb)))))⟫ =
      ⟪sys.E xa, w.Pi1Tilde r tf
          (sys.B (w.RInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E xb)))))⟫ +
      ⟪sys.E xa, w.Pi1Tilde r tf
          (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde xb))))⟫ := by
    rw [← hR, map_add, map_add, map_add, inner_add_right]
  convert hd using 1
  rw [hterm]
  ring

/-- **Theorem 4.6(3), equation (4.23a) for all `x^a, x^b ∈ D(A)` when `Q P^{X₀} = 0`**
(including Section 4 remark `ex_article.tex:868` and Section 5 equation (5.3)):
when `Q P^{X₀} = 0`, `Π̃₀ = 0`, `R̃ = R`, and `Π̃₁(t)` solves equation (4.23a) for all
`x^a, x^b ∈ D(A)`. -/
theorem Pi1Tilde_hasDerivWithinAt_dre_of_Q_comp_PX0_eq_zero (w : QuadraticWeights sys)
    (hQ0 : w.Q.comp sys.PX0 = 0) {t0 tf : ℝ} (ht0 : t0 < tf)
    (xa xb : sys.A.domain) {r : ℝ} (hr : r ∈ Icc t0 tf) :
    HasDerivWithinAt (fun t ↦ ⟪sys.E xa, w.Pi1Tilde t tf (sys.E xb)⟫)
      (-⟪sys.E xa, w.Pi1Tilde r tf (sys.A xb)⟫
       - ⟪sys.A xa, w.Pi1Tilde r tf (sys.E xb)⟫
       + ⟪sys.E xa, w.Pi1Tilde r tf
           (sys.B (w.RInv (sys.B.adjoint (w.Pi1Tilde r tf (sys.E xb)))))⟫
       + ⟪sys.E xa, w.Pi1Tilde r tf
           (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde xb))))⟫
       - ⟪(xa : X), w.Q (sys.PX1 xb)⟫)
      (Icc t0 tf) r := by
  have hPi0 : w.Pi0Tilde = 0 := w.Pi0Tilde_eq_zero_of_Q_comp_PX0_eq_zero hQ0
  have hQ0_zero : w.Q0 = 0 := by
    ext x0 : 1
    refine ext_inner_left ℝ fun y0 : sys.X0 ↦ ?_
    rw [w.inner_Q0]
    have hpx0 : (x0 : X) = sys.PX0 (x0 : X) := (sys.mem_X0_iff.mp x0.2).symm
    have hq : w.Q (sys.PX0 (x0 : X)) = 0 := DFunLike.congr_fun hQ0 (x0 : X)
    rw [hpx0, hq, inner_zero_right]
    simp
  have hRT_eq_R : w.RTilde = w.R := by
    rw [RTilde_def, hQ0_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
      add_zero]
  have hRTInv_eq : w.RTildeInv = w.RInv := by
    ext u
    calc w.RTildeInv u = w.RInv (w.R (w.RTildeInv u)) := (w.RInv_R_apply _).symm
      _ = w.RInv (w.RTilde (w.RTildeInv u)) := by rw [hRT_eq_R]
      _ = w.RInv u := by rw [w.RTilde_RTildeInv_apply]
  have hd := w.Pi1Tilde_hasDerivWithinAt_dre_reduced ht0 xa xb hr
  rw [hRTInv_eq] at hd
  convert hd using 1
  simp [hPi0]

/-- **Theorem 4.6(3), terminal condition (equation (4.23b))**:
`E† Π̃₁(t_f) E = G`. -/
theorem Pi1Tilde_final (w : QuadraticWeights sys) (tf : ℝ) :
    sys.E.adjoint.comp ((w.Pi1Tilde tf tf).comp sys.E) = w.G := by
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [w.inner_E_Pi1Tilde_E_eq tf tf x y, w.Pi1_final tf, w.inner_G1, w.inner_G_split x y]
  rfl

/-- **Theorem 4.6(4) (Minimum cost in terms of `Π̃₁`, equation (4.24))**:
$$J(x_i, u^{opt}(\cdot; x_i, t_0, t_f); t_0, t_f)
  = \langle E x_i, \tilde{\Pi}_1(t_0) E x_i \rangle_Z.$$ -/
theorem cost_optControl_eq_Pi1Tilde (w : QuadraticWeights sys) (xi : X)
    {t0 tf : ℝ} (ht : t0 ≤ tf) :
    w.cost xi (w.optControl xi t0 tf) t0 tf =
      ⟪sys.E xi, w.Pi1Tilde t0 tf (sys.E xi)⟫ := by
  rw [w.cost_optControl_eq_Pi1 xi ht, w.inner_E_Pi1Tilde_E_eq t0 tf xi xi]

end QuadraticWeights

end NoProjection

end RadialPDAE

end Papers.arxiv_2404_03766
