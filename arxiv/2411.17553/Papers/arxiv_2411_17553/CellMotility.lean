module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurij Salmaniw, Alexander P Browning,
   "Structural identifiability of linear-in-parameter parabolic PDEs through auxiliary elliptic
   operators", arXiv:2411.17553, https://arxiv.org/abs/2411.17553. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SturmLiouville.RobinPeriodic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2411_17553.HomogeneousOperator

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Two-Species Linear Cell Motility System and Continuous Non-Identifiability

Formalizes Section 4.2 (`\label{eq:cell_motility_system}`, `main.tex:752--773`) of
`arXiv:2411.17553` under standard Lean axioms using unified `Interval1DBridge` and
closure-regularized `GeneralFramework` carriers:

1. **Two-species coupled PDE predicate**: `IsCellMotilitySol` on canonical parameters
   `((d_u, d_v), A) : (ℝ × ℝ) × Matrix (Fin 2) (Fin 2) ℝ` (requiring joint continuity on
   $\overline{\Omega} \times [0, T)$, $C^2(\Omega) \cap C(\overline{\Omega})$ spatial slices,
   boundary conditions, and agreement with initial data on $\overline{\Omega}$).
2. **Continuous non-identifiability family**: `cellMotilityParamFamily` and
   `thm_cell_motility_continuous_nonidentifiable`, establishing injectivity of
   $(\delta_1, \delta_2) \mapsto ((d_u, d_v), A(\delta))$ and strict positivity
   $a_{ij} > 0$ across $\delta_i > \max(0, -c_i)$.
3. **Concrete 1D witnesses**: `cell_motility_dirichlet_witness`, `cell_motility_neumann_witness`,
   and `cell_motility_robin_witness` on `openInterval1D ℓ`.

## Main declarations

* `Papers.«arxiv-2411.17553».IsCellMotilitySol`,
  `Papers.«arxiv-2411.17553».cellMotilityParamFamily`,
  `Papers.«arxiv-2411.17553».thm_cell_motility_continuous_nonidentifiable`,
  `Papers.«arxiv-2411.17553».cell_motility_dirichlet_witness`,
  `Papers.«arxiv-2411.17553».cell_motility_neumann_witness`,
  `Papers.«arxiv-2411.17553».cell_motility_robin_witness`.

## Source correspondence

Formalizes `arXiv:2411.17553` (`main.tex`), Section 4.2 (Eq. (4.5), lines 752--773).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17553

open InnerProductSpace Laplacian Set
open scoped RealInnerProductSpace Gradient

section
variable {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
  (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (P : (ℝ × ℝ) × Matrix (Fin 2) (Fin 2) ℝ)
  (u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)

/-- Classical solution predicate for the coupled cell motility system
$u_t - d_u \Delta u = a_{11} u - a_{12} v$, $v_t - d_v \Delta v = -a_{21} u + a_{22} v$ on
$\Omega \times (0, T)$ parameterized by `P = ((d_u, d_v), A)` with joint continuity on
$\overline{\Omega} \times [0, T)$ and $C^2(\Omega) \cap C(\overline{\Omega})$ spatial slices. -/
def IsCellMotilitySol : Prop :=
  (ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ico 0 T) ∧
      ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Ico 0 T)) ∧
    (∀ t ∈ Ioo 0 T,
      (ContinuousOn (fun x ↦ u x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
      (ContinuousOn (fun x ↦ v x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ v x t) Ω)) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
      HasDerivAt (u x)
        (P.1.1 * Δ (fun y ↦ u y t) x + P.2 0 0 * u x t - P.2 0 1 * v x t) t ∧
      HasDerivAt (v x)
        (P.1.2 * Δ (fun y ↦ v y t) x - P.2 1 0 * u x t + P.2 1 1 * v x t) t) ∧
    (∀ t ∈ Ioo 0 T, bc (fun x ↦ u x t) ∧ bc (fun x ↦ v x t)) ∧
    (∀ x ∈ closure Ω,
      (u x 0 = u₀ x ∧ ContinuousWithinAt (u x) (Ici 0) 0) ∧
      (v x 0 = v₀ x ∧ ContinuousWithinAt (v x) (Ici 0) 0))

/-- Unapplied definitional equality for `IsCellMotilitySol`. -/
theorem isCellMotilitySol_def : IsCellMotilitySol Ω T bc P u₀ v₀ u v =
    ((ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ico 0 T) ∧
        ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Ico 0 T)) ∧
      (∀ t ∈ Ioo 0 T,
        (ContinuousOn (fun x ↦ u x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
        (ContinuousOn (fun x ↦ v x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ v x t) Ω)) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
        HasDerivAt (u x)
          (P.1.1 * Δ (fun y ↦ u y t) x + P.2 0 0 * u x t - P.2 0 1 * v x t) t ∧
        HasDerivAt (v x)
          (P.1.2 * Δ (fun y ↦ v y t) x - P.2 1 0 * u x t + P.2 1 1 * v x t) t) ∧
      (∀ t ∈ Ioo 0 T, bc (fun x ↦ u x t) ∧ bc (fun x ↦ v x t)) ∧
      (∀ x ∈ closure Ω,
        (u x 0 = u₀ x ∧ ContinuousWithinAt (u x) (Ici 0) 0) ∧
        (v x 0 = v₀ x ∧ ContinuousWithinAt (v x) (Ici 0) 0))) := by rfl

@[simp, grind =]
theorem isCellMotilitySol_iff : IsCellMotilitySol Ω T bc P u₀ v₀ u v ↔
    (ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ico 0 T) ∧
        ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Ico 0 T)) ∧
      (∀ t ∈ Ioo 0 T,
        (ContinuousOn (fun x ↦ u x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
        (ContinuousOn (fun x ↦ v x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ v x t) Ω)) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
        HasDerivAt (u x)
          (P.1.1 * Δ (fun y ↦ u y t) x + P.2 0 0 * u x t - P.2 0 1 * v x t) t ∧
        HasDerivAt (v x)
          (P.1.2 * Δ (fun y ↦ v y t) x - P.2 1 0 * u x t + P.2 1 1 * v x t) t) ∧
      (∀ t ∈ Ioo 0 T, bc (fun x ↦ u x t) ∧ bc (fun x ↦ v x t)) ∧
      (∀ x ∈ closure Ω,
        (u x 0 = u₀ x ∧ ContinuousWithinAt (u x) (Ici 0) 0) ∧
        (v x 0 = v₀ x ∧ ContinuousWithinAt (v x) (Ici 0) 0)) := by exact Iff.rfl
end

/-- Two-parameter continuum of cell motility parameter pairs $((d_1, d_2), A(\delta))$
generated from $(d_1, c_1)$, $(d_2, c_2)$ and positive scaling constants $(\kappa_u, \kappa_v)$. -/
def cellMotilityParamFamily (d₁ c₁ d₂ c₂ κu κv : ℝ) (δ : ℝ × ℝ) :
    (ℝ × ℝ) × Matrix (Fin 2) (Fin 2) ℝ :=
  ((d₁, d₂), Matrix.of ![![c₁ + δ.1, δ.1 * (κu / κv)], ![δ.2 * (κv / κu), c₂ + δ.2]])

/-- Unapplied definitional equality for `cellMotilityParamFamily`. -/
theorem cellMotilityParamFamily_def (d₁ c₁ d₂ c₂ κu κv : ℝ) :
    cellMotilityParamFamily d₁ c₁ d₂ c₂ κu κv = fun δ ↦
      ((d₁, d₂), Matrix.of ![![c₁ + δ.1, δ.1 * (κu / κv)], ![δ.2 * (κv / κu), c₂ + δ.2]]) := by
  rfl

@[simp, grind =]
theorem cellMotilityParamFamily_apply (d₁ c₁ d₂ c₂ κu κv : ℝ) (δ : ℝ × ℝ) :
    cellMotilityParamFamily d₁ c₁ d₂ c₂ κu κv δ =
      ((d₁, d₂), Matrix.of ![![c₁ + δ.1, δ.1 * (κu / κv)], ![δ.2 * (κv / κu), c₂ + δ.2]]) := by
  rfl

private lemma cellMotility_laplacian_pos_mul {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ κ * f y) x = κ * Δ f x :=
  congrFun (InnerProductSpace.laplacian_CLE_comp_left
    (l := LinearEquiv.toContinuousLinearEquiv
      { toFun := (κ * ·), invFun := (κ⁻¹ * ·), map_add' := mul_add κ,
        map_smul' := fun _ _ ↦ by simp [mul_left_comm],
        left_inv := inv_mul_cancel_left₀ hκ.ne', right_inv := mul_inv_cancel_left₀ hκ.ne' })
    (f := f)) x

private lemma cellMotility_dirichlet_smul (ℓ : ℝ) :
    ∀ κ > 0, ∀ φ, dirichletBC (boundary1D ℓ) φ →
      dirichletBC (boundary1D ℓ) (fun x ↦ κ * φ x) := fun _ _ _ hφ ↦
  (dirichletBC_iff _ _).mpr fun x hx ↦ by rw [(dirichletBC_iff _ _).mp hφ x hx, mul_zero]

private lemma cellMotility_neumann_smul (ℓ : ℝ) :
    ∀ κ > 0, ∀ φ, neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) φ →
      neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) (fun x ↦ κ * φ x) :=
  fun κ _ φ hφ ↦ (neumannBC_iff _ _ _).mpr fun x hx ↦ by
    have hxφ := (neumannBC_iff _ _ _).mp hφ x hx
    have hg : ∇ (fun y ↦ κ * φ y) x = κ • ∇ φ x := TauCeti.gradient_const_smul (f := φ) κ
    exact ⟨hxφ.1.const_mul κ, by rw [hg, real_inner_smul_left, hxφ.2, mul_zero]⟩

private lemma cellMotility_robin_smul (ℓ σ : ℝ) :
    ∀ κ > 0, ∀ ψ, robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ ψ →
      robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ (fun x ↦ κ * ψ x) :=
  fun κ _ ψ hψ ↦ (robinBC_iff _ _ _ _).mpr fun x hx ↦ by
    have hxψ := (robinBC_iff _ _ _ _).mp hψ x hx
    have hg : ∇ (fun y ↦ κ * ψ y) x = κ • ∇ ψ x := TauCeti.gradient_const_smul (f := ψ) κ
    exact ⟨fun hσ ↦ (hxψ.1 hσ).const_mul κ,
      by rw [hg, real_inner_smul_left]; linear_combination κ * hxψ.2⟩

/-- Continuous-spectrum non-identifiability for the two-species cell motility system
(`\label{eq:cell_motility_system}`): across $\{\delta : \delta_i > \max(0, -c_i)\}$, every parameter
pair in `cellMotilityParamFamily` has strictly positive rates $a_{ij} > 0$, injective parameter
mapping, and generates the identical trajectory $(\kappa_u w, \kappa_v w)$. -/
theorem thm_cell_motility_continuous_nonidentifiable {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T d₁ c₁ d₂ c₂ κu κv : ℝ}
    {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    (hbc_smul : ∀ κ > 0, ∀ φ, bc φ → bc (fun x ↦ κ * φ x)) (hκu : 0 < κu) (hκv : 0 < κv)
    {w₀ : EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw₁ : IsLinearParabolicSol Ω T bc (d₁, 0, c₁) w₀ w)
    (hw₂ : IsLinearParabolicSol Ω T bc (d₂, 0, c₂) w₀ w) :
    let u := fun x t ↦ κu * w x t; let v := fun x t ↦ κv * w x t
    let u₀ := fun x ↦ κu * w₀ x; let v₀ := fun x ↦ κv * w₀ x
    Function.Injective (cellMotilityParamFamily d₁ c₁ d₂ c₂ κu κv) ∧
    ∀ δ : ℝ × ℝ, max 0 (-c₁) < δ.1 → max 0 (-c₂) < δ.2 →
      let P := cellMotilityParamFamily d₁ c₁ d₂ c₂ κu κv δ
      (∀ i j : Fin 2, 0 < P.2 i j) ∧ IsCellMotilitySol Ω T bc P u₀ v₀ u v := by
  dsimp only; rw [isLinearParabolicSol_iff] at hw₁ hw₂
  refine ⟨fun δ₁ δ₂ heq ↦ Prod.ext
      (by simpa [cellMotilityParamFamily] using congrArg (fun M ↦ M.2 0 0) heq)
      (by simpa [cellMotilityParamFamily] using congrArg (fun M ↦ M.2 1 1) heq),
    fun δ hδ₁ hδ₂ ↦ ?_⟩
  have hδ₁_pos : 0 < δ.1 := (le_max_left 0 (-c₁)).trans_lt hδ₁
  have hδ₂_pos : 0 < δ.2 := (le_max_left 0 (-c₂)).trans_lt hδ₂
  dsimp [cellMotilityParamFamily]
  have hcu : ContinuousOn (Function.uncurry fun x t ↦ κu * w x t) (closure Ω ×ˢ Ico 0 T) := by
    rw [show (Function.uncurry fun x t ↦ κu * w x t) = fun q ↦ κu * Function.uncurry w q from rfl]
    exact continuousOn_const.mul hw₁.1
  have hcv : ContinuousOn (Function.uncurry fun x t ↦ κv * w x t) (closure Ω ×ˢ Ico 0 T) := by
    rw [show (Function.uncurry fun x t ↦ κv * w x t) = fun q ↦ κv * Function.uncurry w q from rfl]
    exact continuousOn_const.mul hw₁.1
  refine ⟨fun i j ↦ ?_,
    (isCellMotilitySol_iff ..).mpr ⟨⟨hcu, hcv⟩, fun t ht ↦
      ⟨⟨continuousOn_const.mul (hw₁.2.1 t ht).1, contDiffOn_const.mul (hw₁.2.1 t ht).2⟩,
       ⟨continuousOn_const.mul (hw₁.2.1 t ht).1, contDiffOn_const.mul (hw₁.2.1 t ht).2⟩⟩,
      fun x hx t ht ↦ ?_,
      fun t ht ↦ ⟨hbc_smul κu hκu _ (hw₁.2.2.2.1 t ht), hbc_smul κv hκv _ (hw₁.2.2.2.1 t ht)⟩,
      fun x hx ↦ ⟨⟨by rw [(hw₁.2.2.2.2 x hx).1], continuousWithinAt_const.mul (hw₁.2.2.2.2 x hx).2⟩,
        ⟨by rw [(hw₁.2.2.2.2 x hx).1], continuousWithinAt_const.mul (hw₁.2.2.2.2 x hx).2⟩⟩⟩⟩
  · fin_cases i <;> fin_cases j
    · change 0 < c₁ + δ.1; linarith [le_max_right 0 (-c₁)]
    · change 0 < δ.1 * (κu / κv); exact mul_pos hδ₁_pos (div_pos hκu hκv)
    · change 0 < δ.2 * (κv / κu); exact mul_pos hδ₂_pos (div_pos hκv hκu)
    · change 0 < c₂ + δ.2; linarith [le_max_right 0 (-c₂)]
  · have hdu := (hw₁.2.2.1 x hx t ht).const_mul κu
    have hdv := (hw₂.2.2.1 x hx t ht).const_mul κv
    simp only [ellipticOp_apply, inner_zero_left, add_zero] at hdu hdv
    exact ⟨hdu.congr_deriv (by
        change κu * (d₁ * Δ (fun y ↦ w y t) x + c₁ * w x t) =
          d₁ * Δ (fun y ↦ κu * w y t) x + (c₁ + δ.1) * (κu * w x t) -
            δ.1 * (κu / κv) * (κv * w x t)
        rw [cellMotility_laplacian_pos_mul hκu]; field_simp [hκv.ne']; ring),
      hdv.congr_deriv (by
        change κv * (d₂ * Δ (fun y ↦ w y t) x + c₂ * w x t) =
          d₂ * Δ (fun y ↦ κv * w y t) x - δ.2 * (κv / κu) * (κu * w x t) +
            (c₂ + δ.2) * (κv * w x t)
        rw [cellMotility_laplacian_pos_mul hκv]; field_simp [hκu.ne']; ring)⟩

private lemma param1D_zero_drift (d c : ℝ) : param1D d 0 c = (d, 0, c) := by
  refine Prod.ext (param1D_fst ..) (Prod.ext ?_ (param1D_growth ..))
  ext i; fin_cases i; exact param1D_drift_zero d 0 c 0

private lemma cellMotility_parabolicSol_1D {ℓ T d c r : ℝ}
    {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hpde : ∀ s ∈ Icc 0 ℓ, d * iteratedDeriv 2 φ s + c * φ s = r * φ s)
    (hbc_smul : ∀ κ > 0, ∀ ψ, bc ψ → bc (fun x ↦ κ * ψ x)) (hbc : bc (lift1D φ)) :
    IsLinearParabolicSol (openInterval1D ℓ) T bc (d, 0, c)
      (lift1D φ) (fun x t ↦ Real.exp (r * t) * φ (x 0)) := by
  rw [isLinearParabolicSol_iff]
  have hφ_cd : ContDiff ℝ 2 (lift1D φ) := contDiff_lift1D_iff.mpr hφ
  rw [lift1D_def] at hφ_cd
  have hcont_u : Continuous (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦
      Real.exp (r * t) * φ (x 0)) := by
    rw [show (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦
        Real.exp (r * t) * φ (x 0)) =
        fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          Real.exp (r * q.2) * φ (euclideanFin1EquivReal q.1) from
        funext fun q ↦ by rw [Function.uncurry_apply_pair, euclideanFin1EquivReal_apply]]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      (hφ.continuous.comp (euclideanFin1EquivReal.continuous.comp continuous_fst))
  refine ⟨hcont_u.continuousOn, fun t _ ↦
    ⟨(continuous_const.mul hφ_cd.continuous).continuousOn,
      (hφ_cd.const_smul (Real.exp (r * t))).contDiffOn⟩,
    fun x hx t _ ↦ ?_, fun t _ ↦ ?_, fun x _ ↦ ⟨by simp [lift1D_apply], ?_⟩⟩
  · have htime : HasDerivAt (fun s : ℝ ↦ Real.exp (r * s) * φ (x 0))
        (r * Real.exp (r * t) * φ (x 0)) t :=
      ((((hasDerivAt_id' t).const_mul r).congr_deriv (mul_one r)).exp.congr_deriv
        (mul_comm _ _)).mul_const (φ (x 0))
    have hsp : ellipticOp (d, (0 : EuclideanSpace ℝ (Fin 1)), c)
        (fun y ↦ Real.exp (r * t) * φ (y 0)) x = r * Real.exp (r * t) * φ (x 0) := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (r * t) * φ (y 0)) =
          lift1D (Real.exp (r * t) • φ) from funext fun _ ↦ by simp [lift1D_apply]]
      rw [← param1D_zero_drift, ellipticOp_param1D_lift1D,
        SturmLiouville.advDiffOp1D_fun_smul d 0 c _ hφ.contDiffAt,
        SturmLiouville.advDiffOp1D_apply, zero_mul, add_zero]
      have hode := congrArg (Real.exp (r * t) * ·)
        (hpde (x 0) (Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx)))
      dsimp only at hode; linarith
    exact hsp ▸ htime
  · have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (r * t) * φ (x 0)) =
        fun x ↦ Real.exp (r * t) * lift1D φ x := funext fun _ ↦ by simp [lift1D_apply]
    rw [heq]; exact hbc_smul (Real.exp (r * t)) (Real.exp_pos _) _ hbc
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).continuousAt.continuousWithinAt

private lemma cellMotility_eigen_witness_1D {ℓ T lam : ℝ} (hlam : 0 ≤ lam)
    {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop}
    (hbc_smul : ∀ κ > 0, ∀ φ, bc φ → bc (fun x ↦ κ * φ x)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hode : ∀ s ∈ Icc 0 ℓ, iteratedDeriv 2 φ s + lam * φ s = 0) (hbc : bc (lift1D φ)) :
    let u := fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ Real.exp (-lam * t) * φ (x 0)
    let u₀ := lift1D φ
    Function.Injective (cellMotilityParamFamily 1 0 2 lam 1 1) ∧
    ∀ δ : ℝ × ℝ, 0 < δ.1 → 0 < δ.2 →
      let P := cellMotilityParamFamily 1 0 2 lam 1 1 δ
      (∀ i j : Fin 2, 0 < P.2 i j) ∧
        IsCellMotilitySol (openInterval1D ℓ) T bc P u₀ u₀ u u := by
  have hw₁ := cellMotility_parabolicSol_1D (T := T) (d := 1) (c := 0) (r := -lam) hφ
    (fun s hs ↦ by
      rw [one_mul, zero_mul, add_zero, neg_mul]; exact eq_neg_iff_add_eq_zero.mpr (hode s hs))
    hbc_smul hbc
  have hw₂ := cellMotility_parabolicSol_1D (T := T) (d := 2) (c := lam) (r := -lam) hφ
    (fun s hs ↦ by
      calc 2 * iteratedDeriv 2 φ s + lam * φ s
          = 2 * (iteratedDeriv 2 φ s + lam * φ s) - lam * φ s := by ring
        _ = (-lam) * φ s := by rw [hode s hs, mul_zero, zero_sub, neg_mul]) hbc_smul hbc
  obtain ⟨hinj, hsol⟩ :=
    thm_cell_motility_continuous_nonidentifiable hbc_smul zero_lt_one zero_lt_one hw₁ hw₂
  refine ⟨hinj, fun δ hδ₁ hδ₂ ↦ ?_⟩
  have h1 : max 0 (-0 : ℝ) < δ.1 := by rwa [neg_zero, max_self]
  have h2 : max 0 (-lam) < δ.2 := by rwa [max_eq_left (neg_nonpos.mpr hlam)]
  simpa only [one_mul] using hsol δ h1 h2

/-- Concrete 1D Dirichlet cell motility witness on `openInterval1D ℓ` at $d_1 = 1 \neq 2 = d_2$.
-/
theorem cell_motility_dirichlet_witness {ℓ T : ℝ} (hℓ : 0 < ℓ) :
    let lam₁ := (Real.pi / ℓ) ^ 2
    let u := fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦
      Real.exp (-lam₁ * t) * Real.sin (Real.pi * x 0 / ℓ)
    let u₀ := fun (x : EuclideanSpace ℝ (Fin 1)) ↦ Real.sin (Real.pi * x 0 / ℓ)
    (1 : ℝ) ≠ 2 ∧ (∀ x ∈ openInterval1D ℓ, ∀ t : ℝ, 0 < u x t) ∧
    Function.Injective (cellMotilityParamFamily 1 0 2 lam₁ 1 1) ∧
    ∀ δ : ℝ × ℝ, 0 < δ.1 → 0 < δ.2 →
      let P := cellMotilityParamFamily 1 0 2 lam₁ 1 1 δ
      (∀ i j : Fin 2, 0 < P.2 i j) ∧
        IsCellMotilitySol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)) P u₀ u₀ u u := by
  dsimp only; set lam₁ := (Real.pi / ℓ) ^ 2
  have hpair := (SturmLiouville.isDirichletEigenpair1D_iff _ _ _ _ _).mp
    (SturmLiouville.isDirichletEigenpair1D_dirichletEigenfun1D
      (ℓ := ℓ) (d := 1) (b := 0) (n := 1) zero_lt_one hℓ zero_lt_one)
  have hφ_eq : SturmLiouville.dirichletEigenfun1D ℓ 1 0 1 = fun s ↦ Real.sin (Real.pi * s / ℓ) :=
    funext fun s ↦ by simp [SturmLiouville.dirichletEigenfun1D_apply]
  have hval_eq : SturmLiouville.dirichletEigenval1D ℓ 1 0 1 = lam₁ := by
    simp [SturmLiouville.dirichletEigenval1D_apply, lam₁]
  rw [hφ_eq, hval_eq] at hpair
  obtain ⟨hinj, hsol⟩ := cellMotility_eigen_witness_1D (T := T) (sq_nonneg _)
    (cellMotility_dirichlet_smul ℓ) hpair.1
    (fun s hs ↦ by
      have hop := hpair.2.1 s hs
      simp only [SturmLiouville.advDiffOp1D_apply, zero_mul, add_zero, one_mul] at hop; exact hop)
    ((dirichletBC_lift1D_iff ℓ _).mpr ⟨hpair.2.2.1, hpair.2.2.2.1⟩)
  refine ⟨by norm_num, fun x hx t ↦ ?_, hinj, by simpa only [lift1D_def] using hsol⟩
  have hp := SturmLiouville.dirichletEigenfun1D_one_pos (d := 1) (b := 0) hℓ
    (mem_openInterval1D_iff.mp hx)
  rw [hφ_eq] at hp; exact mul_pos (Real.exp_pos _) hp

/-- Concrete 1D outward-normal Neumann cell motility witness on `openInterval1D ℓ` ($\ell > 0$)
with $(u, v) = (\mathrm{e}^t, \mathrm{e}^t)$. -/
theorem cell_motility_neumann_witness {ℓ T : ℝ} (hℓ : 0 < ℓ) :
    let u := fun (_ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ Real.exp t
    let u₀ := fun (_ : EuclideanSpace ℝ (Fin 1)) ↦ (1 : ℝ)
    (1 : ℝ) ≠ 2 ∧ (∀ x ∈ openInterval1D ℓ, ∀ t : ℝ, 0 < u x t) ∧
    Function.Injective (cellMotilityParamFamily 1 1 2 1 1 1) ∧
    ∀ δ : ℝ × ℝ, 0 < δ.1 → 0 < δ.2 →
      let P := cellMotilityParamFamily 1 1 2 1 1 1 δ
      (∀ i j : Fin 2, 0 < P.2 i j) ∧
        IsCellMotilitySol (openInterval1D ℓ) T (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ))
          P u₀ u₀ u u := by
  dsimp only
  have hbc : neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) (lift1D fun _ ↦ (1 : ℝ)) :=
    (neumannBC_lift1D_iff_of_diff hℓ (differentiable_const _ 0) (differentiable_const _ ℓ)).mpr
      ⟨by simp, by simp⟩
  have hw₁ := cellMotility_parabolicSol_1D (ℓ := ℓ) (T := T) (d := 1) (c := 1) (r := 1)
    (φ := fun _ ↦ 1) contDiff_const (fun _ _ ↦ by simp [iteratedDeriv_succ])
    (cellMotility_neumann_smul ℓ) hbc
  have hw₂ := cellMotility_parabolicSol_1D (ℓ := ℓ) (T := T) (d := 2) (c := 1) (r := 1)
    (φ := fun _ ↦ 1) contDiff_const (fun _ _ ↦ by simp [iteratedDeriv_succ])
    (cellMotility_neumann_smul ℓ) hbc
  obtain ⟨hinj, hsol⟩ := thm_cell_motility_continuous_nonidentifiable
    (cellMotility_neumann_smul ℓ) zero_lt_one zero_lt_one hw₁ hw₂
  refine ⟨by norm_num, fun _ _ t ↦ Real.exp_pos t, hinj, fun δ hδ₁ hδ₂ ↦ ?_⟩
  have h1 : max 0 (-1 : ℝ) < δ.1 := by simpa using hδ₁
  have h2 : max 0 (-1 : ℝ) < δ.2 := by simpa using hδ₂
  simpa only [one_mul, mul_one, lift1D_def] using hsol δ h1 h2

/-- Concrete 1D outward-normal Robin cell motility witness on `openInterval1D ℓ`
($\ell, \sigma > 0$). -/
theorem cell_motility_robin_witness {ℓ σ T : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) :
    ∃ (lam₀ : ℝ) (u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ),
      0 < lam₀ ∧ (1 : ℝ) ≠ 2 ∧ (∃ x ∈ Icc 0 ℓ, u₀ (euclideanFin1EquivReal.symm x) ≠ 0) ∧
      Function.Injective (cellMotilityParamFamily 1 0 2 lam₀ 1 1) ∧
      ∀ δ : ℝ × ℝ, 0 < δ.1 → 0 < δ.2 →
        let P := cellMotilityParamFamily 1 0 2 lam₀ 1 1 δ
        (∀ i j : Fin 2, 0 < P.2 i j) ∧
          IsCellMotilitySol (openInterval1D ℓ) T
            (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) P u₀ u₀ u u := by
  obtain ⟨lam, _, hlam0_pos, _, hrobin, _⟩ :=
    SturmLiouville.exists_robinEigenvalue1D_seq hℓ hσ zero_lt_one 0
  obtain ⟨φ, hpair⟩ := (SturmLiouville.isRobinEigenvalue1D_iff ℓ σ 1 0 (lam 0)).mp (hrobin 0)
  obtain ⟨hφ_cd, hφ_ode, hbc0, hbcℓ, x₀, hx₀, hφ_ne⟩ :=
    (SturmLiouville.isRobinEigenpair1D_iff _ _ _ _ _ _).mp hpair
  obtain ⟨hinj, hsol⟩ := cellMotility_eigen_witness_1D (T := T) hlam0_pos.le
    (cellMotility_robin_smul ℓ σ) hφ_cd
    (fun s hs ↦ by
      have hop := hφ_ode s hs
      simp only [SturmLiouville.advDiffOp1D_apply, zero_mul, add_zero, one_mul] at hop; exact hop)
    ((robinBC_outward_lift1D_iff_of_diff hℓ σ (hφ_cd.differentiable (by norm_num) 0)
      (hφ_cd.differentiable (by norm_num) ℓ)).mpr ⟨hbc0, hbcℓ⟩)
  exact ⟨lam 0, fun x t ↦ Real.exp (-lam 0 * t) * φ (x 0), lift1D φ,
    hlam0_pos, by norm_num, ⟨x₀, hx₀, by simpa only [lift1D_apply,
      euclideanFin1EquivReal_symm_apply] using hφ_ne⟩, hinj, hsol⟩

end Papers.arxiv_2411_17553

end
