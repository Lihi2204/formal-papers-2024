module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Eleh, Masuzyo Mwanza, Ekene
   Aguegboh, Hans-Werner van Wyk, "GeoAdaLer: Geometric Insights into Adaptive Stochastic
   Gradient Descent Algorithms", arXiv:2405.16255 (v2), https://arxiv.org/abs/2405.16255.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2405_16255.Geometry
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Deterministic Convergence Analysis of GeoAdaLer

This module formalizes the deterministic fixed-point formulation, co-coercivity analysis,
Lipschitz properties of the normalized gradient field, quadratic upper bound (descent lemma),
Baillon–Haddad co-coercivity theorem, refutations of Appendix A Lemma 3 and Section 5.1
Theorem 3 / Appendix A Theorem 5, and local closed-ball contraction and convergence from
Section 5.1 and Appendix A of Chinedu Eleh, Masuzyo Mwanza, Ekene Aguegboh, and Hans-Werner
van Wyk, *"GeoAdaLer: Geometric Insights into Adaptive Stochastic Gradient Descent Algorithms"*
(`arXiv:2405.16255v2`), under standard Lean axioms, reusing canonical carriers and theorems from
`PaperLib.Optimization.FirstOrder.{SmoothUnitNormalization,Smoothness}`.

## Main declarations

* `Papers.arxiv_2405_16255.geoGrad`, `geoFixedPointOp`,
  `geoAdaLerTrajectory_zero_beta_fst_eq_iterate`, `isFixedPt_geoFixedPointOp_iff`:
  normalized gradient field `∇f(x) / √(‖∇f(x)‖² + 1)`, fixed-point operator `T`, and its
  identification with Algorithm 1 at `β = 0`.
* `Papers.arxiv_2405_16255.IsCocoerciveFun`, `norm_normedVec_sub_le`,
  `lipschitzWith_one_normedVec`, `norm_geoGrad_sub_le_of_gradient_lipschitz`,
  `lipschitzWith_geoGrad`: global `1`-Lipschitzness of `unitNormalize` and `L`-Lipschitzness
  of `geoGrad f` (Appendix A, Definition 1 & Lemma 1).
* `Papers.arxiv_2405_16255.quadratic_upper_bound_of_hasGradientAt`, `quadratic_upper_bound`,
  `norm_gradient_sq_div_two_mul_le_sub_min`: descent lemma and gradient norm bound (Appendix A,
  Equation (13) & Lemma 2).
* `Papers.arxiv_2405_16255.isCocoercive_of_convex_potential`,
  `isCocoerciveFun_of_convex_lipschitz`, `isCocoercive_geoGrad_of_convex_potential`,
  `isCocoercive_geoGrad_real`: Baillon–Haddad co-coercivity and unconditional 1D co-coercivity of
  `geoGrad f`.
* `Papers.arxiv_2405_16255.anisotropicQuadFin2`, `refute_lemma3_anisotropicQuadFin2`,
  `nonvacuity_lemma3_fin2`: refutation of Appendix A, Lemma 3 in dimension `n = 2` together with
  a 2D non-vacuity witness on `isotropicQuadFin2`.
* `Papers.arxiv_2405_16255.norm_geoFixedPointOp_sub_sq`,
  `norm_geoFixedPointOp_sub_sq_le_of_cocoercive`, `norm_geoFixedPointOp_sub_le_of_cocoercive`,
  `geoContractionParam`: Equation (22) and global non-expansiveness of `T` under co-coercivity.
* `Papers.arxiv_2405_16255.not_global_contraction_geoFixedPointOp`,
  `refute_theorem3_deterministic_fin2`, `refute_theorem3_deterministic_real`: refutations of
  the global contraction claim in Section 5.1, Theorem 3 and Appendix A, Theorem 5.
* `Papers.arxiv_2405_16255.mapsTo_closedBall_geoFixedPointOp`,
  `norm_geoFixedPointOp_sub_le_geoContractionParam_on`,
  `contractingWith_geoFixedPointOp_closedBall`, `tendsto_iterate_geoFixedPointOp_closedBall`,
  `tendsto_geoAdaLerTrajectory_zero_beta_closedBall`,
  `mul_norm_sub_le_norm_geoGrad_sub_of_strongConvexOn`,
  `nonvacuity_theorem3_deterministic_closedBall_fin2`: repaired local closed-ball contraction and
  geometric convergence to `x*` under local strong convexity / lower growth.

## Source correspondence

* Section 3.3 (Algorithm 1, `β = 0`) & Section 5.1, Equation (8):
  `geoGrad`, `geoFixedPointOp`, `geoAdaLerTrajectory_zero_beta_fst_eq_iterate`,
  `isFixedPt_geoFixedPointOp_iff`.
* Section 5.1, Theorem 3 & Appendix A, Theorem 5 (Equations (22)–(23)):
  `geoContractionParam`, `norm_geoFixedPointOp_sub_sq_le_of_cocoercive`,
  `norm_geoFixedPointOp_sub_le_of_cocoercive`, `refute_theorem3_deterministic_fin2`,
  `refute_theorem3_deterministic_real`, `contractingWith_geoFixedPointOp_closedBall`,
  `tendsto_iterate_geoFixedPointOp_closedBall`,
  `tendsto_geoAdaLerTrajectory_zero_beta_closedBall`.
* Appendix A, Definition 1 & Lemma 1: `IsCocoerciveFun`, `norm_normedVec_sub_le`,
  `lipschitzWith_one_normedVec`, `norm_geoGrad_sub_le_of_gradient_lipschitz`,
  `lipschitzWith_geoGrad`.
* Appendix A, Lemma 2 & Equation (13):
  `quadratic_upper_bound_of_hasGradientAt`, `quadratic_upper_bound`,
  `norm_gradient_sq_div_two_mul_le_sub_min`.
* Appendix A, Lemma 3: `isCocoercive_of_convex_potential`,
  `isCocoercive_geoGrad_of_convex_potential`, `isCocoercive_geoGrad_real`,
  `refute_lemma3_anisotropicQuadFin2`, `nonvacuity_lemma3_fin2`.

## Formalization notes

See `Papers/arxiv_2405_16255/README.md` (`## Formalization Notes` and `## Refuted Key Results`) for
full details on the refutations of Appendix A Lemma 3 and Section 5.1 Theorem 3 / Appendix A
Theorem 5, together with the local closed-ball repair.
-/

public section

noncomputable section

open Filter Metric Set Real InnerProductSpace
open scoped Topology InnerProductSpace NNReal

namespace Papers.arxiv_2405_16255

variable {E : Type*}

/-! ### Section 5.1: Normalized Gradient Field and Fixed-Point Operator `T` -/

section FixedPointOperator

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The geometrically normalized gradient vector field
`∇f(x) / √(‖∇f(x)‖² + 1) = normedVec (gradient f x)`. -/
@[expose] def geoGrad (f : E → ℝ) (x : E) : E :=
  normedVec (gradient f x)

theorem geoGrad_def (f : E → ℝ) (x : E) :
    geoGrad f x = normedVec (gradient f x) :=
  rfl

/-- Explicit scalar-multiplication formula for `geoGrad f x`. -/
theorem geoGrad_eq_div_sqrt_smul (f : E → ℝ) (x : E) :
    geoGrad f x = (1 / Real.sqrt (‖gradient f x‖ ^ 2 + 1)) • gradient f x :=
  rfl

/-- The norm of `geoGrad f x` equals `geoAnnealingFactor (gradient f x)`. -/
@[simp, grind =]
theorem norm_geoGrad (f : E → ℝ) (x : E) :
    ‖geoGrad f x‖ = geoAnnealingFactor (gradient f x) :=
  norm_normedVec (gradient f x)

/-- The norm of `geoGrad f x` is strictly less than `1` at every point `x : E`. -/
theorem norm_geoGrad_lt_one (f : E → ℝ) (x : E) : ‖geoGrad f x‖ < 1 :=
  norm_normedVec_lt_one (gradient f x)

/-- The norm of `geoGrad f x` is bounded above by `‖gradient f x‖`. -/
theorem norm_geoGrad_le_norm_gradient (f : E → ℝ) (x : E) :
    ‖geoGrad f x‖ ≤ ‖gradient f x‖ :=
  norm_normedVec_le_norm (gradient f x)

/-- The normalized gradient `geoGrad f x` vanishes if and only if `gradient f x = 0`. -/
@[simp, grind =]
theorem geoGrad_eq_zero_iff (f : E → ℝ) (x : E) :
    geoGrad f x = 0 ↔ gradient f x = 0 := by
  rw [← norm_eq_zero, norm_geoGrad, geoAnnealingFactor_eq_zero_iff]

/-- The nonlinear fixed-point operator `T(x) = x - γ • geoGrad f x` governing deterministic
GeoAdaLer iterations. -/
@[expose] def geoFixedPointOp (γ : ℝ) (f : E → ℝ) (x : E) : E :=
  x - γ • geoGrad f x

theorem geoFixedPointOp_def (γ : ℝ) (f : E → ℝ) (x : E) :
    geoFixedPointOp γ f x = x - γ • geoGrad f x :=
  rfl

@[simp, grind =]
theorem geoFixedPointOp_zero_left (f : E → ℝ) (x : E) :
    geoFixedPointOp 0 f x = x := by
  simp [geoFixedPointOp]

/-- The fixed-point operator `geoFixedPointOp γ f x` coincides with `x + geoUpdate γ (∇f(x))`. -/
theorem geoFixedPointOp_eq_add_geoUpdate (γ : ℝ) (f : E → ℝ) (x : E) :
    geoFixedPointOp γ f x = x + geoUpdate γ (gradient f x) := by
  rw [geoFixedPointOp, geoGrad, geoUpdate_eq_neg_smul_normedVec, sub_eq_add_neg]

/-- The fixed-point operator `geoFixedPointOp γ f x` coincides with one deterministic parameter
update step `geoAdaLerParamStep γ x (∇f(x))`. -/
theorem geoFixedPointOp_eq_geoAdaLerParamStep (γ : ℝ) (f : E → ℝ) (x : E) :
    geoFixedPointOp γ f x = geoAdaLerParamStep γ x (gradient f x) := by
  rw [geoFixedPointOp_eq_add_geoUpdate, geoAdaLerParamStep_eq_add_geoUpdate]

/-- Setting `β = 0` on a constant objective `fun _ ↦ f` in Algorithm 1 (`geoAdaLerTrajectory`)
recovers the iterates of the deterministic fixed-point operator `geoFixedPointOp γ f`. -/
theorem geoAdaLerTrajectory_zero_beta_fst_eq_iterate (γ : ℝ) (f : E → ℝ) (x₀ : E) (k : ℕ) :
    (geoAdaLerTrajectory γ 0 (fun _ ↦ f) x₀ k).1 = (geoFixedPointOp γ f)^[k] x₀ := by
  suffices h : ∀ t : ℕ,
      geoAdaLerTrajectory γ 0 (fun _ ↦ f) x₀ t =
        ((geoFixedPointOp γ f)^[t] x₀, gradient f ((geoFixedPointOp γ f)^[t] x₀)) from
    congrArg Prod.fst (h k)
  intro t
  induction t with
  | zero => simp [geoAdaLerTrajectory_zero]
  | succ t ih =>
    ext
    · rw [geoAdaLerTrajectory_succ_fst, ih, Function.iterate_succ_apply',
        geoFixedPointOp_eq_geoAdaLerParamStep]
    · rw [geoAdaLerTrajectory_succ_snd, emaStep_zero_left, geoAdaLerTrajectory_succ_fst, ih,
        Function.iterate_succ_apply', geoFixedPointOp_eq_geoAdaLerParamStep]

/-- For any nonzero step size `γ ≠ 0`, a point `x : E` is a fixed point of `geoFixedPointOp γ f`
if and only if `x` is a stationary point of `f` (`gradient f x = 0`). -/
theorem isFixedPt_geoFixedPointOp_iff {γ : ℝ} (hγ : γ ≠ 0) (f : E → ℝ) (x : E) :
    Function.IsFixedPt (geoFixedPointOp γ f) x ↔ gradient f x = 0 := by
  rw [Function.IsFixedPt, geoFixedPointOp, sub_eq_self, smul_eq_zero,
    or_iff_right hγ, geoGrad_eq_zero_iff]

/-- Any local minimizer `x` of `f` is a fixed point of `geoFixedPointOp γ f`. -/
theorem isFixedPt_geoFixedPointOp_of_isLocalMin (γ : ℝ) {f : E → ℝ} {x : E}
    (hmin : IsLocalMin f x) :
    Function.IsFixedPt (geoFixedPointOp γ f) x := by
  have hgrad : gradient f x = 0 := by
    rw [gradient, hmin.fderiv_eq_zero, map_zero]
  simp [Function.IsFixedPt, geoFixedPointOp, geoGrad, hgrad]

end FixedPointOperator

/-! ### Appendix A, Definition 1 & Lemma 1: Co-coercivity and Global Lipschitzness -/

section CocoercivityAndLemma1

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A differentiable function `f : E → ℝ` is co-coercive with parameter `L` (Appendix A,
Definition 1) if
`(1 / L) * ‖gradient f x - gradient f y‖² ≤ ⟪gradient f x - gradient f y, x - y⟫` for all
`x, y : E`. -/
@[expose] def IsCocoerciveFun [CompleteSpace E] (L : ℝ) (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧
    ∀ x y : E, (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤
      ⟪gradient f x - gradient f y, x - y⟫_ℝ

theorem isCocoerciveFun_def [CompleteSpace E] (L : ℝ) (f : E → ℝ) :
    IsCocoerciveFun L f =
      (Differentiable ℝ f ∧
        ∀ x y : E, (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤
          ⟪gradient f x - gradient f y, x - y⟫_ℝ) :=
  rfl

@[simp, grind =]
theorem isCocoerciveFun_iff [CompleteSpace E] (L : ℝ) (f : E → ℝ) :
    IsCocoerciveFun L f ↔
      Differentiable ℝ f ∧
        ∀ x y : E, (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤
          ⟪gradient f x - gradient f y, x - y⟫_ℝ :=
  Iff.rfl

theorem IsCocoerciveFun.differentiable [CompleteSpace E] {L : ℝ} {f : E → ℝ}
    (hf : IsCocoerciveFun L f) : Differentiable ℝ f :=
  hf.1

theorem IsCocoerciveFun.isCocoercive [CompleteSpace E] {L : ℝ} {f : E → ℝ}
    (hf : IsCocoerciveFun L f) :
    ∀ x y : E, (1 / L) * ‖gradient f x - gradient f y‖ ^ 2 ≤
      ⟪gradient f x - gradient f y, x - y⟫_ℝ :=
  hf.2

/-- **Global `1`-Lipschitzness of Geometric Normalization** (delegated to
`Optimization.norm_unitNormalize_sub_le`): `‖normedVec u - normedVec v‖ ≤ ‖u - v‖`. -/
theorem norm_normedVec_sub_le (u v : E) :
    ‖normedVec u - normedVec v‖ ≤ ‖u - v‖ :=
  Optimization.norm_unitNormalize_sub_le u v

/-- The geometric normalization map `normedVec : E → E` is `LipschitzWith 1` on any real inner
product space `E`. -/
theorem lipschitzWith_one_normedVec : LipschitzWith 1 (normedVec : E → E) :=
  Optimization.lipschitzWith_one_unitNormalize

/-- **Lipschitz Continuity of the Normalized Gradient** (Appendix A, Lemma 1):
if `gradient f` is `L`-Lipschitz, then `geoGrad f` is `L`-Lipschitz. -/
theorem norm_geoGrad_sub_le_of_gradient_lipschitz [CompleteSpace E] {f : E → ℝ} {L : ℝ}
    (hLip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (x y : E) :
    ‖geoGrad f x - geoGrad f y‖ ≤ L * ‖x - y‖ :=
  (norm_normedVec_sub_le (gradient f x) (gradient f y)).trans (hLip x y)

/-- **Lipschitz Continuity of the Normalized Gradient** (`LipschitzWith` form). -/
theorem lipschitzWith_geoGrad [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L (gradient f)) :
    LipschitzWith L (geoGrad f) := by
  change LipschitzWith L (normedVec ∘ gradient f)
  simpa using lipschitzWith_one_normedVec.comp hLip

end CocoercivityAndLemma1

/-! ### Appendix A, Equation (13) & Lemma 2: Quadratic Upper Bound and Gradient Norm Bound -/

section QuadraticUpperBound

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem nonneg_of_lipschitz_grad {g : E → E} {L : ℝ}
    (hLip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) [Nontrivial E] : 0 ≤ L := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne E
  have hpos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv
  have hle := (norm_nonneg (g u - g v)).trans (hLip u v)
  exact nonneg_of_mul_nonneg_left hle hpos

/-- **Quadratic Upper Bound (Descent Lemma)** (Appendix A, Equation (13)), delegated to
`TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`. -/
theorem quadratic_upper_bound_of_hasGradientAt {f : E → ℝ} {g : E → E} {L : ℝ}
    (hf : ∀ x : E, HasGradientAt f (g x) x)
    (hLip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) (y z : E) :
    f y ≤ f z + ⟪g z, y - z⟫_ℝ + (L / 2) * ‖y - z‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · have hyz : y = z := Subsingleton.elim y z
    simp [hyz]
  · have hL0 : 0 ≤ L := nonneg_of_lipschitz_grad hLip
    have hSmooth : TauCeti.HasLipschitzGrad L f g :=
      ⟨hL0, fun x ↦ (hf x).hasFDerivAt, hLip⟩
    exact hSmooth.apply_le_add_inner_add_div_norm_sq z y

/-- **Quadratic Upper Bound (Descent Lemma)** in terms of `gradient f`. -/
theorem quadratic_upper_bound {f : E → ℝ} {L : ℝ} (hf : Differentiable ℝ f)
    (hLip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (y z : E) :
    f y ≤ f z + ⟪gradient f z, y - z⟫_ℝ + (L / 2) * ‖y - z‖ ^ 2 :=
  quadratic_upper_bound_of_hasGradientAt (fun x ↦ (hf x).hasGradientAt) hLip y z

/-- **Squared Gradient Norm Bound from Global Minimum** (Appendix A, Lemma 2, `HasGradientAt`),
delegated to `TauCeti.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub_of_isMin`. -/
theorem norm_gradient_sq_div_two_mul_le_sub_min_of_hasGradientAt {f : E → ℝ} {g : E → E} {L : ℝ}
    {x_star : E} (hL : 0 < L) (hf : ∀ x : E, HasGradientAt f (g x) x)
    (hLip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) (hmin : ∀ y : E, f x_star ≤ f y) (z : E) :
    (1 / (2 * L)) * ‖g z‖ ^ 2 ≤ f z - f x_star := by
  have hSmooth : TauCeti.HasLipschitzGrad L f g :=
    ⟨hL.le, fun x ↦ (hf x).hasFDerivAt, hLip⟩
  have hle := hSmooth.norm_grad_sq_le_two_mul_sub_of_isMin (fun y _ ↦ hmin y) z
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / (2 * L))
  have h_lhs : 1 / (2 * L) * ‖g z‖ ^ 2 ≤ 1 / (2 * L) * (2 * L * (f z - f x_star)) := hmul
  have h_rhs : 1 / (2 * L) * (2 * L * (f z - f x_star)) = f z - f x_star := by
    field_simp [hL.ne']
  linarith

/-- **Squared Gradient Norm Bound from Global Minimum** (Appendix A, Lemma 2, `gradient f`). -/
theorem norm_gradient_sq_div_two_mul_le_sub_min {f : E → ℝ} {L : ℝ} {x_star : E}
    (hL : 0 < L) (hf : Differentiable ℝ f)
    (hLip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hmin : ∀ y : E, f x_star ≤ f y) (z : E) :
    (1 / (2 * L)) * ‖gradient f z‖ ^ 2 ≤ f z - f x_star :=
  norm_gradient_sq_div_two_mul_le_sub_min_of_hasGradientAt hL
    (fun x ↦ (hf x).hasGradientAt) hLip hmin z

end QuadraticUpperBound

/-! ### Appendix A, Lemma 3: Baillon–Haddad Co-coercivity, 1D Proof, and 2D Disproof -/

section BaillonHaddadAndLemma3

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Baillon–Haddad Co-coercivity Theorem**: if `G : E → E` is `L_G`-Lipschitz (`0 < L_G`) and
admits a convex potential `F : E → ℝ`, then
`(1 / L_G) * ‖G x - G y‖² ≤ ⟪G x - G y, x - y⟫` for all `x, y : E`. -/
theorem isCocoercive_of_convex_potential {G : E → E} {F : E → ℝ} {L_G : ℝ}
    (hLG : 0 < L_G) (hF_conv : ConvexOn ℝ univ F)
    (hFG : ∀ z : E, HasGradientAt F (G z) z)
    (hLip : ∀ x y : E, ‖G x - G y‖ ≤ L_G * ‖x - y‖) :
    ∀ x y : E, (1 / L_G) * ‖G x - G y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫_ℝ := by
  intro x y
  let φ : E → E → ℝ := fun u z ↦ F z - F u - ⟪G u, z - u⟫_ℝ
  have h_breg : ∀ u v : E, ‖G v - G u‖ ^ 2 ≤ 2 * L_G * φ u v := by
    intro u v
    have hsmooth : TauCeti.HasLipschitzGrad L_G (φ u) (fun z ↦ G z - G u) := by
      refine ⟨hLG.le, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
      · have hlin : HasFDerivAt (fun w : E ↦ innerSL ℝ (G u) (w - u))
            (innerSL ℝ (G u)) z := by
          convert ((innerSL ℝ (G u)).hasFDerivAt.sub_const (innerSL ℝ (G u) u)) using 1
          ext w
          simp only [innerSL_apply_apply, inner_sub_right]
        have hsub := ((hFG z).hasFDerivAt.sub_const (F u)).sub hlin
        refine hsub.congr_fderiv ?_
        ext w
        simp only [sub_apply, InnerProductSpace.toDual_apply_apply,
          innerSL_apply_apply, inner_sub_left]
      · simpa only [sub_sub_sub_cancel_right] using hLip z₁ z₂
    have hmin : IsMinOn (φ u) univ u := fun z _ ↦ by
      have hconv := ConvexOn.add_inner_le_of_hasFDerivAt hF_conv (hFG u).hasFDerivAt z
      change φ u u ≤ φ u z
      have huu : φ u u = 0 := by simp [φ]
      rw [huu]
      dsimp only [φ]
      linarith
    have hval := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin v
    have huu : φ u u = 0 := by simp [φ]
    rw [huu, sub_zero] at hval
    exact hval
  have h1 := h_breg x y
  have h2 := h_breg y x
  rw [norm_sub_rev (G y) (G x)] at h1
  have hin : ⟪G x - G y, x - y⟫_ℝ = φ x y + φ y x := by
    dsimp only [φ]
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  have h_sum : 2 * ‖G x - G y‖ ^ 2 ≤ 2 * L_G * ⟪G x - G y, x - y⟫_ℝ := by
    calc
      2 * ‖G x - G y‖ ^ 2 ≤ 2 * L_G * φ x y + 2 * L_G * φ y x := by linarith
      _ = 2 * L_G * ⟪G x - G y, x - y⟫_ℝ := by rw [hin]; ring
  have h_mul := mul_le_mul_of_nonneg_left h_sum (by positivity : 0 ≤ 1 / (2 * L_G))
  have h_lhs : 1 / (2 * L_G) * (2 * ‖G x - G y‖ ^ 2) = (1 / L_G) * ‖G x - G y‖ ^ 2 := by
    field_simp [hLG.ne']
  have h_rhs : 1 / (2 * L_G) * (2 * L_G * ⟪G x - G y, x - y⟫_ℝ) = ⟪G x - G y, x - y⟫_ℝ := by
    field_simp [hLG.ne']
  linarith

/-- Any convex differentiable function `f : E → ℝ` with `L`-Lipschitz gradient (`0 < L`) satisfies
`IsCocoerciveFun L f`. -/
theorem isCocoerciveFun_of_convex_lipschitz {f : E → ℝ} {L : ℝ}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    (hLip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    IsCocoerciveFun L f :=
  ⟨hf_diff, isCocoercive_of_convex_potential hL hf_conv (fun z ↦ (hf_diff z).hasGradientAt) hLip⟩

/-- **Co-coercivity of the Normalized Gradient under a Convex Potential** (repaired
general-dimension form of Appendix A, Lemma 3): whenever `geoGrad f` is `L_G`-Lipschitz
(`0 < L_G`) and admits a convex scalar potential `F : E → ℝ`,
`(1 / L_G) * ‖geoGrad f x - geoGrad f y‖² ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫`
for all `x, y : E`. -/
theorem isCocoercive_geoGrad_of_convex_potential {f F : E → ℝ} {L_G : ℝ}
    (hLG : 0 < L_G) (hF_conv : ConvexOn ℝ univ F)
    (hFG : ∀ z : E, HasGradientAt F (geoGrad f z) z)
    (hLip : ∀ x y : E, ‖geoGrad f x - geoGrad f y‖ ≤ L_G * ‖x - y‖) :
    ∀ x y : E, (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤
      ⟪geoGrad f x - geoGrad f y, x - y⟫_ℝ :=
  isCocoercive_of_convex_potential hLG hF_conv hFG hLip

/-- **Unconditional 1D Co-coercivity of `geoGrad f`** (Appendix A, Lemma 3 on `ℝ`):
every convex differentiable function `f : ℝ → ℝ` whose normalized gradient `geoGrad f` is
`L_G`-Lipschitz (`0 < L_G`) satisfies
`(1 / L_G) * ‖geoGrad f x - geoGrad f y‖² ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫`
for all `x, y : ℝ`. -/
theorem isCocoercive_geoGrad_real {f : ℝ → ℝ} {L_G : ℝ} (hLG : 0 < L_G)
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    (hLip : ∀ x y : ℝ, ‖geoGrad f x - geoGrad f y‖ ≤ L_G * ‖x - y‖) :
    ∀ x y : ℝ, (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤
      ⟪geoGrad f x - geoGrad f y, x - y⟫_ℝ := by
  have h_grad_mono : Monotone (gradient f) := by
    intro x y hxy
    have h_deriv_mono := hf_conv.monotoneOn_deriv (fun z _ ↦ hf_diff z)
    rw [gradient_eq_deriv', gradient_eq_deriv']
    exact h_deriv_mono (mem_univ x) (mem_univ y) hxy
  exact Optimization.mul_norm_sq_le_inner_of_monotone_lipschitz_real hLG
    (Optimization.monotone_unitNormalize_real.comp h_grad_mono) hLip

end BaillonHaddadAndLemma3

section TwoDimensionalCounterexample

/-- The strongly convex anisotropic quadratic objective
`f(x₀, x₁) = (1 / 2) x₀² + 50 x₁²` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def anisotropicQuadFin2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 0) ^ 2 + 50 * (x 1) ^ 2

theorem anisotropicQuadFin2_def (x : EuclideanSpace ℝ (Fin 2)) :
    anisotropicQuadFin2 x = (1 / 2 : ℝ) * (x 0) ^ 2 + 50 * (x 1) ^ 2 :=
  rfl

theorem anisotropicQuadFin2_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ anisotropicQuadFin2 x := by
  rw [anisotropicQuadFin2]
  positivity

@[simp, grind =]
theorem anisotropicQuadFin2_zero : anisotropicQuadFin2 0 = 0 := by
  simp [anisotropicQuadFin2]

theorem isMinOn_anisotropicQuadFin2_zero : IsMinOn anisotropicQuadFin2 Set.univ 0 := by
  intro x _
  rw [anisotropicQuadFin2_zero]
  exact anisotropicQuadFin2_nonneg x

theorem hasGradientAt_anisotropicQuadFin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt anisotropicQuadFin2 (WithLp.toLp 2 ![x 0, 100 * x 1]) x := by
  rw [← hasGradientWithinAt_univ, hasGradientWithinAt_iff_tendsto, nhdsWithin_univ]
  have h_rem : ∀ y : EuclideanSpace ℝ (Fin 2),
      anisotropicQuadFin2 y - anisotropicQuadFin2 x -
        ⟪WithLp.toLp 2 ![x 0, 100 * x 1], y - x⟫_ℝ =
      anisotropicQuadFin2 (y - x) := fun y ↦ by
    simp only [anisotropicQuadFin2_def, PiLp.inner_apply, Fin.sum_univ_two,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.inner_apply]
    ring
  have h_bd : ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖y - x‖⁻¹ * ‖anisotropicQuadFin2 y - anisotropicQuadFin2 x -
        ⟪WithLp.toLp 2 ![x 0, 100 * x 1], y - x⟫_ℝ‖ ≤ 50 * ‖y - x‖ := fun y ↦ by
    rw [h_rem y, Real.norm_of_nonneg (anisotropicQuadFin2_nonneg (y - x))]
    have h_quad : anisotropicQuadFin2 (y - x) ≤ 50 * ‖y - x‖ ^ 2 := by
      rw [anisotropicQuadFin2_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
    by_cases hyx : y = x
    · simp [hyx]
    · have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
      calc
        ‖y - x‖⁻¹ * anisotropicQuadFin2 (y - x) ≤ ‖y - x‖⁻¹ * (50 * ‖y - x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_quad (inv_nonneg.mpr hpos.le)
        _ = 50 * ‖y - x‖ := by field_simp [hpos.ne']
  have h_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ 50 * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ 50 * ‖y - x‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    simpa using hc.tendsto x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
    (fun y ↦ by positivity) h_bd

theorem differentiable_anisotropicQuadFin2 :
    Differentiable ℝ anisotropicQuadFin2 :=
  fun x ↦ (hasGradientAt_anisotropicQuadFin2 x).differentiableAt

theorem continuous_anisotropicQuadFin2 : Continuous anisotropicQuadFin2 :=
  differentiable_anisotropicQuadFin2.continuous

@[simp, grind =]
theorem gradient_anisotropicQuadFin2 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient anisotropicQuadFin2 x = WithLp.toLp 2 ![x 0, 100 * x 1] :=
  (hasGradientAt_anisotropicQuadFin2 x).gradient

theorem convexOn_anisotropicQuadFin2 : ConvexOn ℝ Set.univ anisotropicQuadFin2 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [anisotropicQuadFin2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h_quad : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := fun u v ↦ by
    have h_diff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      calc
        a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 =
            (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (u - v) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  linarith [h_quad (x 0) (y 0), h_quad (x 1) (y 1)]

theorem norm_gradient_anisotropicQuadFin2_sub_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient anisotropicQuadFin2 x - gradient anisotropicQuadFin2 y‖ ≤ 100 * ‖x - y‖ := by
  have h_sq :
      ‖gradient anisotropicQuadFin2 x - gradient anisotropicQuadFin2 y‖ ^ 2 ≤
        (100 * ‖x - y‖) ^ 2 := by
    rw [gradient_anisotropicQuadFin2, gradient_anisotropicQuadFin2, EuclideanSpace.norm_sq_eq,
      mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  exact (abs_le_of_sq_le_sq' h_sq (by positivity)).2

theorem norm_geoGrad_anisotropicQuadFin2_sub_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖geoGrad anisotropicQuadFin2 x - geoGrad anisotropicQuadFin2 y‖ ≤ 100 * ‖x - y‖ :=
  norm_geoGrad_sub_le_of_gradient_lipschitz norm_gradient_anisotropicQuadFin2_sub_le x y

private def anisotropicPointX : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, (1 / 10 : ℝ)]

private def anisotropicPointY : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

theorem inner_geoGrad_anisotropicQuadFin2_neg :
    ⟪geoGrad anisotropicQuadFin2 (WithLp.toLp 2 ![2, (1 / 10 : ℝ)]) -
        geoGrad anisotropicQuadFin2 (WithLp.toLp 2 ![1, 0]),
      (WithLp.toLp 2 ![2, (1 / 10 : ℝ)] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![1, 0]⟫_ℝ < 0 := by
  have h_grad_x :
      gradient anisotropicQuadFin2 anisotropicPointX = WithLp.toLp 2 ![2, 10] := by
    rw [gradient_anisotropicQuadFin2, anisotropicPointX]
    ext i
    fin_cases i <;> norm_num
  have h_grad_y :
      gradient anisotropicQuadFin2 anisotropicPointY = WithLp.toLp 2 ![1, 0] := by
    rw [gradient_anisotropicQuadFin2, anisotropicPointY]
    ext i
    fin_cases i <;> norm_num
  have h_norm_x : ‖gradient anisotropicQuadFin2 anisotropicPointX‖ ^ 2 + 1 = 105 := by
    rw [h_grad_x, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]; norm_num
  have h_norm_y : ‖gradient anisotropicQuadFin2 anisotropicPointY‖ ^ 2 + 1 = 2 := by
    rw [h_grad_y, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]; norm_num
  have h_inner_val :
      ⟪geoGrad anisotropicQuadFin2 anisotropicPointX -
          geoGrad anisotropicQuadFin2 anisotropicPointY,
        anisotropicPointX - anisotropicPointY⟫_ℝ =
        3 / Real.sqrt 105 - 1 / Real.sqrt 2 := by
    rw [geoGrad_eq_div_sqrt_smul, geoGrad_eq_div_sqrt_smul, h_norm_x, h_norm_y,
      h_grad_x, h_grad_y, anisotropicPointX, anisotropicPointY]
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  change ⟪geoGrad anisotropicQuadFin2 anisotropicPointX -
      geoGrad anisotropicQuadFin2 anisotropicPointY,
    anisotropicPointX - anisotropicPointY⟫_ℝ < 0
  rw [h_inner_val, sub_lt_zero]
  have h_sqrt2_pos : 0 < Real.sqrt 2 := by positivity
  have h_sqrt105_pos : 0 < Real.sqrt 105 := by positivity
  rw [div_lt_div_iff₀ h_sqrt105_pos h_sqrt2_pos, one_mul]
  have h_lt_sq : (3 * Real.sqrt 2) ^ 2 < (Real.sqrt 105) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact (abs_lt_of_sq_lt_sq' h_lt_sq h_sqrt105_pos.le).2

theorem not_isCocoercive_geoGrad_anisotropic_fin2 {L_G : ℝ} (hLG : 0 < L_G) :
    ¬ (∀ x y : EuclideanSpace ℝ (Fin 2),
        (1 / L_G) * ‖geoGrad anisotropicQuadFin2 x - geoGrad anisotropicQuadFin2 y‖ ^ 2 ≤
          ⟪geoGrad anisotropicQuadFin2 x - geoGrad anisotropicQuadFin2 y, x - y⟫_ℝ) := by
  intro hCoco
  have h_ineq := hCoco (WithLp.toLp 2 ![2, (1 / 10 : ℝ)]) (WithLp.toLp 2 ![1, 0])
  have h_nonneg :
      0 ≤ (1 / L_G) * ‖geoGrad anisotropicQuadFin2 (WithLp.toLp 2 ![2, (1 / 10 : ℝ)]) -
        geoGrad anisotropicQuadFin2 (WithLp.toLp 2 ![1, 0])‖ ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr hLG.le) (sq_nonneg _)
  linarith [inner_geoGrad_anisotropicQuadFin2_neg]

/-- **Refutation of Appendix A, Lemma 3 (`main.tex:693–736`)**:
on `EuclideanSpace ℝ (Fin 2)`, `anisotropicQuadFin2` satisfies every hypothesis of Lemma 3
(convexity on `ℝ²`, continuity, differentiability, global minimizer at `0`, `100`-Lipschitz
gradient, and `100`-Lipschitz normalized gradient `geoGrad`), yet `geoGrad anisotropicQuadFin2`
fails `(1 / L_G)`-co-coercivity for every `L_G > 0`. -/
theorem refute_lemma3_anisotropicQuadFin2 :
    ConvexOn ℝ Set.univ anisotropicQuadFin2 ∧
      Continuous anisotropicQuadFin2 ∧
      Differentiable ℝ anisotropicQuadFin2 ∧
      IsMinOn anisotropicQuadFin2 Set.univ 0 ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        ‖gradient anisotropicQuadFin2 x - gradient anisotropicQuadFin2 y‖ ≤
          100 * ‖x - y‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        ‖geoGrad anisotropicQuadFin2 x - geoGrad anisotropicQuadFin2 y‖ ≤
          100 * ‖x - y‖) ∧
      ∀ L_G : ℝ, 0 < L_G →
        ¬ (∀ x y : EuclideanSpace ℝ (Fin 2),
            (1 / L_G) * ‖geoGrad anisotropicQuadFin2 x - geoGrad anisotropicQuadFin2 y‖ ^ 2 ≤
              ⟪geoGrad anisotropicQuadFin2 x - geoGrad anisotropicQuadFin2 y, x - y⟫_ℝ) :=
  ⟨convexOn_anisotropicQuadFin2, continuous_anisotropicQuadFin2, differentiable_anisotropicQuadFin2,
    isMinOn_anisotropicQuadFin2_zero, norm_gradient_anisotropicQuadFin2_sub_le,
    norm_geoGrad_anisotropicQuadFin2_sub_le,
    fun _ hLG ↦ not_isCocoercive_geoGrad_anisotropic_fin2 hLG⟩

end TwoDimensionalCounterexample

/-! ### Joint Non-Vacuity Witness for Lemma 3 on `EuclideanSpace ℝ (Fin 2)` -/

section IsotropicBenchmarkFin2

/-- The 2D isotropic quadratic objective `f(x) = (1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def isotropicQuadFin2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem isotropicQuadFin2_def (x : EuclideanSpace ℝ (Fin 2)) :
    isotropicQuadFin2 x = (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem isotropicQuadFin2_zero : isotropicQuadFin2 0 = 0 := by
  simp [isotropicQuadFin2]

theorem isotropicQuadFin2_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ isotropicQuadFin2 x := by
  rw [isotropicQuadFin2]; positivity

theorem isMinOn_isotropicQuadFin2_zero : IsMinOn isotropicQuadFin2 Set.univ 0 := by
  intro x _
  rw [isotropicQuadFin2_zero]
  exact isotropicQuadFin2_nonneg x

private theorem hasLipschitzGrad_isotropicQuadFin2 :
    TauCeti.HasLipschitzGrad 1 isotropicQuadFin2 id := by
  have h_eq : isotropicQuadFin2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2 := by
    ext x; rw [isotropicQuadFin2_def]; ring
  rw [h_eq]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

theorem hasGradientAt_isotropicQuadFin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt isotropicQuadFin2 x x :=
  hasGradientAt_iff_hasFDerivAt.mpr
    ((hasLipschitzGrad_isotropicQuadFin2.hasFDerivAt x).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by
        simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]))

theorem differentiable_isotropicQuadFin2 :
    Differentiable ℝ isotropicQuadFin2 :=
  fun x ↦ (hasGradientAt_isotropicQuadFin2 x).differentiableAt

theorem continuous_isotropicQuadFin2 : Continuous isotropicQuadFin2 :=
  hasLipschitzGrad_isotropicQuadFin2.continuous

@[simp, grind =]
theorem gradient_isotropicQuadFin2 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient isotropicQuadFin2 x = x :=
  (hasGradientAt_isotropicQuadFin2 x).gradient

theorem strongConvexOn_isotropicQuadFin2 :
    StrongConvexOn Set.univ (1 : ℝ) isotropicQuadFin2 := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hid : ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    calc
      ‖a • x + b • y‖ ^ 2 =
          a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := h1
      _ = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - a * b * ‖x - y‖ ^ 2 := by rw [h2]; ring
      _ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by rw [hab, one_mul]
  simp only [isotropicQuadFin2_def, smul_eq_mul]
  linarith

theorem convexOn_isotropicQuadFin2 : ConvexOn ℝ Set.univ isotropicQuadFin2 :=
  strongConvexOn_isotropicQuadFin2.convexOn (fun _ ↦ by dsimp; positivity)

theorem norm_gradient_isotropicQuadFin2_sub_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient isotropicQuadFin2 x - gradient isotropicQuadFin2 y‖ ≤ 1 * ‖x - y‖ := by
  simp

theorem norm_geoGrad_isotropicQuadFin2_sub_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖geoGrad isotropicQuadFin2 x - geoGrad isotropicQuadFin2 y‖ ≤ 1 * ‖x - y‖ :=
  norm_geoGrad_sub_le_of_gradient_lipschitz norm_gradient_isotropicQuadFin2_sub_le x y

/-- `geoGrad isotropicQuadFin2` coincides pointwise with `Optimization.unitNormalize`, hence is
globally `1`-co-coercive via `Optimization.inner_unitNormalize_sub_ge_norm_sq`. -/
theorem isCocoercive_geoGrad_isotropicQuadFin2 :
    ∀ x y : EuclideanSpace ℝ (Fin 2),
      (1 / 1 : ℝ) * ‖geoGrad isotropicQuadFin2 x - geoGrad isotropicQuadFin2 y‖ ^ 2 ≤
        ⟪geoGrad isotropicQuadFin2 x - geoGrad isotropicQuadFin2 y, x - y⟫_ℝ := by
  intro x y
  have h_eq : geoGrad isotropicQuadFin2 = Optimization.unitNormalize := by
    ext z; rw [geoGrad, gradient_isotropicQuadFin2]
  rw [h_eq, div_one, one_mul]
  exact Optimization.inner_unitNormalize_sub_ge_norm_sq x y

/-- **Non-vacuity witness for Appendix A, Lemma 3 on `EuclideanSpace ℝ (Fin 2)`**:
`isotropicQuadFin2` satisfies every standing hypothesis of Lemma 3 with `L = L_G = 1` in dimension
`n = 2` and genuinely obeys `(1 / 1)`-co-coercivity of `geoGrad isotropicQuadFin2`. -/
theorem nonvacuity_lemma3_fin2 :
    ConvexOn ℝ Set.univ isotropicQuadFin2 ∧
      Continuous isotropicQuadFin2 ∧
      Differentiable ℝ isotropicQuadFin2 ∧
      IsMinOn isotropicQuadFin2 Set.univ 0 ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        ‖gradient isotropicQuadFin2 x - gradient isotropicQuadFin2 y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        ‖geoGrad isotropicQuadFin2 x - geoGrad isotropicQuadFin2 y‖ ≤ 1 * ‖x - y‖) ∧
      ∀ x y : EuclideanSpace ℝ (Fin 2),
        (1 / 1 : ℝ) * ‖geoGrad isotropicQuadFin2 x - geoGrad isotropicQuadFin2 y‖ ^ 2 ≤
          ⟪geoGrad isotropicQuadFin2 x - geoGrad isotropicQuadFin2 y, x - y⟫_ℝ :=
  ⟨convexOn_isotropicQuadFin2, continuous_isotropicQuadFin2, differentiable_isotropicQuadFin2,
    isMinOn_isotropicQuadFin2_zero, norm_gradient_isotropicQuadFin2_sub_le,
    norm_geoGrad_isotropicQuadFin2_sub_le, isCocoercive_geoGrad_isotropicQuadFin2⟩

end IsotropicBenchmarkFin2

/-! ### Section 5.1 & Appendix A: Non-Expansiveness, Global Refutation, and Local Ball Repair -/

section DeterministicContraction

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact one-step norm-squared identity for `geoFixedPointOp γ f`:
`‖T x - T y‖² = ‖x - y‖² - 2 γ ⟪x - y, geoGrad f x - geoGrad f y⟫`
`+ γ² ‖geoGrad f x - geoGrad f y‖²`. -/
theorem norm_geoFixedPointOp_sub_sq (γ : ℝ) (f : E → ℝ) (x y : E) :
    ‖geoFixedPointOp γ f x - geoFixedPointOp γ f y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * γ * ⟪x - y, geoGrad f x - geoGrad f y⟫_ℝ +
        γ ^ 2 * ‖geoGrad f x - geoGrad f y‖ ^ 2 := by
  have h_sub :
      geoFixedPointOp γ f x - geoFixedPointOp γ f y =
        (x - y) - γ • (geoGrad f x - geoGrad f y) := by
    simp only [geoFixedPointOp, smul_sub]; abel
  rw [h_sub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- **Co-coercive One-Step Inequality** (Appendix A, Equation (22)):
if `(1 / L_G) * ‖geoGrad f x - geoGrad f y‖² ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫` for all
`x, y : E` and `0 ≤ γ`, then
`‖T x - T y‖² ≤ ‖x - y‖² + (γ² - 2 γ / L_G) * ‖geoGrad f x - geoGrad f y‖²`. -/
theorem norm_geoFixedPointOp_sub_sq_le_of_cocoercive {f : E → ℝ} {γ L_G : ℝ}
    (hγ : 0 ≤ γ)
    (hCoco : ∀ x y : E,
      (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫_ℝ)
    (x y : E) :
    ‖geoFixedPointOp γ f x - geoFixedPointOp γ f y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 + (γ ^ 2 - 2 * γ / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 := by
  rw [norm_geoFixedPointOp_sub_sq]
  have h_coco_sym :
      (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤
        ⟪x - y, geoGrad f x - geoGrad f y⟫_ℝ := by
    rw [real_inner_comm]; exact hCoco x y
  have h_mul := mul_le_mul_of_nonneg_left h_coco_sym (by positivity : 0 ≤ 2 * γ)
  have h_eq :
      2 * γ * ((1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2) =
        (2 * γ / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 := by
    ring
  linarith

/-- **Global Non-Expansiveness of `T`**: whenever `geoGrad f` satisfies
`(1 / L_G) * ‖geoGrad f x - geoGrad f y‖² ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫` for all
`x, y : E` and `0 ≤ γ ≤ 2 / L_G`, `geoFixedPointOp γ f` is non-expansive
(`‖T x - T y‖ ≤ ‖x - y‖`). -/
theorem norm_geoFixedPointOp_sub_le_of_cocoercive {f : E → ℝ} {γ L_G : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / L_G)
    (hCoco : ∀ x y : E,
      (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫_ℝ)
    (x y : E) :
    ‖geoFixedPointOp γ f x - geoFixedPointOp γ f y‖ ≤ ‖x - y‖ := by
  have h_coeff : γ ^ 2 - 2 * γ / L_G ≤ 0 := by
    rw [show γ ^ 2 - 2 * γ / L_G = γ * (γ - 2 / L_G) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos hγ0 (sub_nonpos.mpr hγ)
  have h_nonpos : (γ ^ 2 - 2 * γ / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h_coeff (sq_nonneg _)
  have h_sq : ‖geoFixedPointOp γ f x - geoFixedPointOp γ f y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    (norm_geoFixedPointOp_sub_sq_le_of_cocoercive hγ0 hCoco x y).trans (by linarith)
  exact (abs_le_of_sq_le_sq' h_sq (norm_nonneg _)).2

/-- Non-expansiveness of `geoFixedPointOp γ f` under Theorem 3's step-size range `0 ≤ γ ≤ 1 / L`
with `0 < L_G ≤ L`. -/
theorem norm_geoFixedPointOp_sub_le_of_cocoercive_of_le_inv {f : E → ℝ} (γ L L_G : ℝ)
    (hLG : 0 < L_G) (hLGL : L_G ≤ L) (hγ0 : 0 ≤ γ) (hγL : γ ≤ 1 / L)
    (hCoco : ∀ x y : E,
      (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫_ℝ)
    (x y : E) :
    ‖geoFixedPointOp γ f x - geoFixedPointOp γ f y‖ ≤ ‖x - y‖ := by
  refine norm_geoFixedPointOp_sub_le_of_cocoercive hγ0 ?_ hCoco x y
  calc
    γ ≤ 1 / L := hγL
    _ ≤ 1 / L_G := one_div_le_one_div_of_le hLG hLGL
    _ ≤ 2 / L_G := div_le_div_of_nonneg_right one_le_two hLG.le

/-- The contraction parameter `α = √(1 + γ² L_G² - 2 γ L_G² / L)` from Section 5.1, Theorem 3
and Appendix A, Theorem 5. -/
@[expose] def geoContractionParam (γ L L_G : ℝ) : ℝ :=
  Real.sqrt (1 + γ ^ 2 * L_G ^ 2 - 2 * γ * (L_G ^ 2 / L))

theorem geoContractionParam_def (γ L L_G : ℝ) :
    geoContractionParam γ L L_G = Real.sqrt (1 + γ ^ 2 * L_G ^ 2 - 2 * γ * (L_G ^ 2 / L)) :=
  rfl

theorem geoContractionParam_nonneg (γ L L_G : ℝ) :
    0 ≤ geoContractionParam γ L L_G :=
  Real.sqrt_nonneg _

/-- Whenever `0 < L`, `0 ≤ L_G ≤ L`, and `0 ≤ γ`, the radicand of `geoContractionParam γ L L_G`
is nonnegative, so `(geoContractionParam γ L L_G)² = 1 + γ² L_G² - 2 γ (L_G² / L)`. -/
theorem sq_geoContractionParam (γ L L_G : ℝ) (hL : 0 < L) (hLG0 : 0 ≤ L_G) (hLGL : L_G ≤ L)
    (hγ0 : 0 ≤ γ) :
    (geoContractionParam γ L L_G) ^ 2 = 1 + γ ^ 2 * L_G ^ 2 - 2 * γ * (L_G ^ 2 / L) := by
  rw [geoContractionParam, Real.sq_sqrt]
  have h_ident :
      1 + γ ^ 2 * L_G ^ 2 - 2 * γ * (L_G ^ 2 / L) =
        (1 - γ * L_G) ^ 2 + 2 * γ * L_G * ((L - L_G) / L) := by
    field_simp [hL.ne']; ring
  rw [h_ident]
  have h_sub : 0 ≤ L - L_G := sub_nonneg.mpr hLGL
  positivity

/-- For `0 < L`, `0 < L_G`, and `0 < γ ≤ 1 / L`, `geoContractionParam γ L L_G < 1`. -/
theorem geoContractionParam_lt_one (γ L L_G : ℝ) (hL : 0 < L) (hLG : 0 < L_G)
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / L) :
    geoContractionParam γ L L_G < 1 := by
  rw [geoContractionParam]
  have h_rad_lt : 1 + γ ^ 2 * L_G ^ 2 - 2 * γ * (L_G ^ 2 / L) < 1 := by
    have h_diff :
        1 - (1 + γ ^ 2 * L_G ^ 2 - 2 * γ * (L_G ^ 2 / L)) =
          γ * L_G ^ 2 * (2 / L - γ) := by ring
    have h_two_div : γ < 2 / L := hγL.trans_lt (div_lt_div_of_pos_right one_lt_two hL)
    have h_pos : 0 < γ * L_G ^ 2 * (2 / L - γ) :=
      mul_pos (mul_pos hγ0 (sq_pos_of_pos hLG)) (sub_pos.mpr h_two_div)
    linarith
  by_cases h_rad_nonneg : 0 ≤ 1 + γ ^ 2 * L_G ^ 2 - 2 * γ * (L_G ^ 2 / L)
  · calc
      Real.sqrt (1 + γ ^ 2 * L_G ^ 2 - 2 * γ * (L_G ^ 2 / L)) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt h_rad_nonneg h_rad_lt
      _ = 1 := Real.sqrt_one
  · push Not at h_rad_nonneg
    rw [Real.sqrt_eq_zero_of_nonpos h_rad_nonneg.le]
    exact zero_lt_one

/-- Whenever `0 ≤ γ ≤ 2 / L_G` (`0 < L_G`), `gradient f x_star = 0`, and
`(1 / L_G) * ‖geoGrad f x - geoGrad f y‖² ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫` for all
`x, y : E`, `geoFixedPointOp γ f` maps every closed ball `Metric.closedBall x_star R` into
itself. -/
theorem mapsTo_closedBall_geoFixedPointOp {f : E → ℝ} {γ L_G R : ℝ} {x_star : E}
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / L_G) (hstat : gradient f x_star = 0)
    (hCoco : ∀ x y : E,
      (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫_ℝ) :
    MapsTo (geoFixedPointOp γ f) (Metric.closedBall x_star R) (Metric.closedBall x_star R) := by
  intro x hx
  have hfix : geoFixedPointOp γ f x_star = x_star := by
    simp [geoFixedPointOp, geoGrad, hstat]
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  calc
    ‖geoFixedPointOp γ f x - x_star‖ =
        ‖geoFixedPointOp γ f x - geoFixedPointOp γ f x_star‖ := by rw [hfix]
    _ ≤ ‖x - x_star‖ := norm_geoFixedPointOp_sub_le_of_cocoercive hγ0 hγ hCoco x x_star
    _ ≤ R := hx

/-- **Local Contraction Inequality on a Set `s`** (repaired Section 5.1, Theorem 3 / Appendix A,
Theorem 5): if `(1 / L_G) * ‖geoGrad f x - geoGrad f y‖² ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫`
for all `x, y : E` (`0 < L_G ≤ L`), `0 ≤ γ ≤ 1 / L`, and
`μ_G * ‖x - y‖ ≤ ‖geoGrad f x - geoGrad f y‖` holds for all `x, y ∈ s` (`0 ≤ μ_G ≤ L`), then
`‖geoFixedPointOp γ f x - geoFixedPointOp γ f y‖ ≤ geoContractionParam γ L μ_G * ‖x - y‖`
for all `x, y ∈ s`. -/
theorem norm_geoFixedPointOp_sub_le_geoContractionParam_on {f : E → ℝ} {γ L L_G μ_G : ℝ}
    {s : Set E} (hL : 0 < L) (hLG : 0 < L_G) (hLGL : L_G ≤ L) (hμ0 : 0 ≤ μ_G) (hμL : μ_G ≤ L)
    (hγ0 : 0 ≤ γ) (hγL : γ ≤ 1 / L)
    (hCoco : ∀ x y : E,
      (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫_ℝ)
    (hLower : ∀ x ∈ s, ∀ y ∈ s, μ_G * ‖x - y‖ ≤ ‖geoGrad f x - geoGrad f y‖)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖geoFixedPointOp γ f x - geoFixedPointOp γ f y‖ ≤
      geoContractionParam γ L μ_G * ‖x - y‖ := by
  have h_inv_le : 1 / L ≤ 1 / L_G := one_div_le_one_div_of_le hLG hLGL
  have h_coeff_le : γ ^ 2 - 2 * γ / L_G ≤ γ ^ 2 - 2 * γ / L := by
    have h_div : 2 * γ / L ≤ 2 * γ / L_G := by
      rw [div_eq_mul_one_div (2 * γ) L, div_eq_mul_one_div (2 * γ) L_G]
      exact mul_le_mul_of_nonneg_left h_inv_le (by positivity)
    linarith
  have h_coeff_nonpos : γ ^ 2 - 2 * γ / L_G ≤ 0 := by
    have h_γ_le : γ ≤ 2 / L_G :=
      hγL.trans (h_inv_le.trans (div_le_div_of_nonneg_right one_le_two hLG.le))
    rw [show γ ^ 2 - 2 * γ / L_G = γ * (γ - 2 / L_G) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos hγ0 (sub_nonpos.mpr h_γ_le)
  have h_low_sq : (μ_G * ‖x - y‖) ^ 2 ≤ ‖geoGrad f x - geoGrad f y‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hLower x hx y hy) 2
  have h_step1 := norm_geoFixedPointOp_sub_sq_le_of_cocoercive hγ0 hCoco x y
  have h_step2 := mul_le_mul_of_nonpos_left h_low_sq h_coeff_nonpos
  have h_step3 := mul_le_mul_of_nonneg_right h_coeff_le (sq_nonneg (μ_G * ‖x - y‖))
  have h_sq_bound :
      ‖geoFixedPointOp γ f x - geoFixedPointOp γ f y‖ ^ 2 ≤
        (geoContractionParam γ L μ_G * ‖x - y‖) ^ 2 := by
    rw [mul_pow, sq_geoContractionParam γ L μ_G hL hμ0 hμL hγ0]
    calc
      ‖geoFixedPointOp γ f x - geoFixedPointOp γ f y‖ ^ 2 ≤
          ‖x - y‖ ^ 2 + (γ ^ 2 - 2 * γ / L) * (μ_G * ‖x - y‖) ^ 2 := by linarith
      _ = (1 + γ ^ 2 * μ_G ^ 2 - 2 * γ * (μ_G ^ 2 / L)) * ‖x - y‖ ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' h_sq_bound
    (mul_nonneg (geoContractionParam_nonneg γ L μ_G) (norm_nonneg _))).2

/-- **Repaired Local `ContractingWith` on `Metric.closedBall x_star R`**: restricting
`geoFixedPointOp γ f` to the complete metric subspace `↥(Metric.closedBall x_star R)` gives a
strict contraction with factor `Real.toNNReal (geoContractionParam γ L μ_G) < 1`. -/
theorem contractingWith_geoFixedPointOp_closedBall {f : E → ℝ} {γ L L_G μ_G R : ℝ}
    {x_star : E} (hL : 0 < L) (hLG : 0 < L_G) (hLGL : L_G ≤ L) (hμ : 0 < μ_G) (hμL : μ_G ≤ L)
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / L) (hstat : gradient f x_star = 0)
    (hCoco : ∀ x y : E,
      (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫_ℝ)
    (hLower : ∀ x ∈ Metric.closedBall x_star R, ∀ y ∈ Metric.closedBall x_star R,
      μ_G * ‖x - y‖ ≤ ‖geoGrad f x - geoGrad f y‖) :
    let hmaps := mapsTo_closedBall_geoFixedPointOp hγ0.le
      (hγL.trans ((one_div_le_one_div_of_le hLG hLGL).trans
        (div_le_div_of_nonneg_right one_le_two hLG.le)))
      hstat hCoco (R := R)
    ContractingWith (Real.toNNReal (geoContractionParam γ L μ_G))
      (hmaps.restrict (geoFixedPointOp γ f)
        (Metric.closedBall x_star R) (Metric.closedBall x_star R)) := by
  have h_nonneg : 0 ≤ geoContractionParam γ L μ_G := geoContractionParam_nonneg γ L μ_G
  have h_lt_one : geoContractionParam γ L μ_G < 1 :=
    geoContractionParam_lt_one γ L μ_G hL hμ hγ0 hγL
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h_nonneg, NNReal.coe_one]
    exact h_lt_one
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ h_nonneg, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact norm_geoFixedPointOp_sub_le_geoContractionParam_on hL hLG hLGL hμ.le hμL hγ0.le hγL
      hCoco hLower x.2 y.2

/-- **Repaired Local Geometric Convergence on `Metric.closedBall x_star R`** (Section 5.1,
line 436): for every starting point `x₀ ∈ Metric.closedBall x_star R`, all iterates remain in
the ball and converge to `x_star` at geometric rate `(geoContractionParam γ L μ_G)^k`. -/
theorem tendsto_iterate_geoFixedPointOp_closedBall {f : E → ℝ} {γ L L_G μ_G R : ℝ}
    {x_star : E} (hL : 0 < L) (hLG : 0 < L_G) (hLGL : L_G ≤ L) (hμ : 0 < μ_G) (hμL : μ_G ≤ L)
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / L) (hstat : gradient f x_star = 0)
    (hCoco : ∀ x y : E,
      (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫_ℝ)
    (hLower : ∀ x ∈ Metric.closedBall x_star R, ∀ y ∈ Metric.closedBall x_star R,
      μ_G * ‖x - y‖ ≤ ‖geoGrad f x - geoGrad f y‖)
    {x₀ : E} (hx₀ : x₀ ∈ Metric.closedBall x_star R) :
    gradient f x_star = 0 ∧
      (∀ k : ℕ, (geoFixedPointOp γ f)^[k] x₀ ∈ Metric.closedBall x_star R) ∧
      Tendsto (fun k ↦ (geoFixedPointOp γ f)^[k] x₀) atTop (𝓝 x_star) ∧
      ∀ k : ℕ, ‖(geoFixedPointOp γ f)^[k] x₀ - x_star‖ ≤
        (geoContractionParam γ L μ_G) ^ k * ‖x₀ - x_star‖ := by
  have hmaps := mapsTo_closedBall_geoFixedPointOp hγ0.le
    (hγL.trans ((one_div_le_one_div_of_le hLG hLGL).trans
      (div_le_div_of_nonneg_right one_le_two hLG.le)))
    hstat hCoco (R := R)
  have hContr := contractingWith_geoFixedPointOp_closedBall hL hLG hLGL hμ hμL hγ0 hγL hstat
    hCoco hLower (R := R)
  have hR : 0 ≤ R := (dist_nonneg (x := x₀) (y := x_star)).trans (Metric.mem_closedBall.mp hx₀)
  have hx_mem : x_star ∈ Metric.closedBall x_star R := Metric.mem_closedBall_self hR
  have : Nonempty ↑(Metric.closedBall x_star R) := ⟨⟨x_star, hx_mem⟩⟩
  have : CompleteSpace ↑(Metric.closedBall x_star R) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have hfix : Function.IsFixedPt (hmaps.restrict (geoFixedPointOp γ f)
      (Metric.closedBall x_star R) (Metric.closedBall x_star R)) ⟨x_star, hx_mem⟩ := by
    ext
    change geoFixedPointOp γ f x_star = x_star
    simp [geoFixedPointOp, geoGrad, hstat]
  have h_rate : ∀ k : ℕ, (geoFixedPointOp γ f)^[k] x₀ ∈ Metric.closedBall x_star R ∧
      ‖(geoFixedPointOp γ f)^[k] x₀ - x_star‖ ≤
        (geoContractionParam γ L μ_G) ^ k * ‖x₀ - x_star‖ := by
    intro k
    induction k with
    | zero => exact ⟨hx₀, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hmaps ih.1, ?_⟩
      have hfix_pt : geoFixedPointOp γ f x_star = x_star := by
        simp [geoFixedPointOp, geoGrad, hstat]
      calc
        ‖geoFixedPointOp γ f ((geoFixedPointOp γ f)^[k] x₀) - x_star‖ =
            ‖geoFixedPointOp γ f ((geoFixedPointOp γ f)^[k] x₀) -
              geoFixedPointOp γ f x_star‖ := by rw [hfix_pt]
        _ ≤ geoContractionParam γ L μ_G * ‖(geoFixedPointOp γ f)^[k] x₀ - x_star‖ :=
          norm_geoFixedPointOp_sub_le_geoContractionParam_on hL hLG hLGL hμ.le hμL hγ0.le hγL
            hCoco hLower ih.1 hx_mem
        _ ≤ geoContractionParam γ L μ_G * ((geoContractionParam γ L μ_G) ^ k * ‖x₀ - x_star‖) :=
          mul_le_mul_of_nonneg_left ih.2 (geoContractionParam_nonneg γ L μ_G)
        _ = (geoContractionParam γ L μ_G) ^ (k + 1) * ‖x₀ - x_star‖ := by
          rw [pow_succ', mul_assoc]
  have h_tendsto : Tendsto (fun k ↦ (geoFixedPointOp γ f)^[k] x₀) atTop (𝓝 x_star) := by
    have h_fp : hContr.fixedPoint _ = ⟨x_star, hx_mem⟩ :=
      (hContr.fixedPoint_unique hfix).symm
    have h_sub := hContr.tendsto_iterate_fixedPoint ⟨x₀, hx₀⟩
    rw [h_fp] at h_sub
    have h_coe := (continuous_subtype_val.tendsto ⟨x_star, hx_mem⟩).comp h_sub
    have h_eq : (fun k ↦ ((hmaps.restrict (geoFixedPointOp γ f)
        (Metric.closedBall x_star R) (Metric.closedBall x_star R))^[k] ⟨x₀, hx₀⟩).1) =
        fun k ↦ (geoFixedPointOp γ f)^[k] x₀ := by
      ext k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg (geoFixedPointOp γ f) ihk
    simpa only [Function.comp_def, h_eq] using h_coe
  exact ⟨hstat, fun k ↦ (h_rate k).1, h_tendsto, fun k ↦ (h_rate k).2⟩

/-- **Repaired Local Geometric Convergence of Algorithm 1 (`β = 0`) on
`Metric.closedBall x_star R`**: for a constant objective `fun _ ↦ f` and every starting point
`x₀ ∈ Metric.closedBall x_star R`, the `GeoAdaLer` parameter iterates
`(geoAdaLerTrajectory γ 0 (fun _ ↦ f) x₀ k).1` remain in the ball and converge to `x_star` at
geometric rate `(geoContractionParam γ L μ_G)^k`. -/
theorem tendsto_geoAdaLerTrajectory_zero_beta_closedBall {f : E → ℝ} {γ L L_G μ_G R : ℝ}
    {x_star : E} (hL : 0 < L) (hLG : 0 < L_G) (hLGL : L_G ≤ L) (hμ : 0 < μ_G) (hμL : μ_G ≤ L)
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / L) (hstat : gradient f x_star = 0)
    (hCoco : ∀ x y : E,
      (1 / L_G) * ‖geoGrad f x - geoGrad f y‖ ^ 2 ≤ ⟪geoGrad f x - geoGrad f y, x - y⟫_ℝ)
    (hLower : ∀ x ∈ Metric.closedBall x_star R, ∀ y ∈ Metric.closedBall x_star R,
      μ_G * ‖x - y‖ ≤ ‖geoGrad f x - geoGrad f y‖)
    {x₀ : E} (hx₀ : x₀ ∈ Metric.closedBall x_star R) :
    gradient f x_star = 0 ∧
      (∀ k : ℕ, (geoAdaLerTrajectory γ 0 (fun _ ↦ f) x₀ k).1 ∈ Metric.closedBall x_star R) ∧
      Tendsto (fun k ↦ (geoAdaLerTrajectory γ 0 (fun _ ↦ f) x₀ k).1) atTop (𝓝 x_star) ∧
      ∀ k : ℕ, ‖(geoAdaLerTrajectory γ 0 (fun _ ↦ f) x₀ k).1 - x_star‖ ≤
        (geoContractionParam γ L μ_G) ^ k * ‖x₀ - x_star‖ := by
  simp_rw [geoAdaLerTrajectory_zero_beta_fst_eq_iterate]
  exact tendsto_iterate_geoFixedPointOp_closedBall hL hLG hLGL hμ hμL hγ0 hγL hstat hCoco hLower
    hx₀

/-- **Lower Growth of `geoGrad f` on Closed Balls under Strong Convexity and `L`-Smoothness**:
if `f : E → ℝ` is differentiable, `μ`-strongly convex (`0 ≤ μ`), has `L`-Lipschitz gradient
(`0 ≤ L`), and `gradient f x_star = 0`, then on `Metric.closedBall x_star R`, `geoGrad f` satisfies
`(μ / (((L * R)² + 1) √((L * R)² + 1))) * ‖x - y‖ ≤ ‖geoGrad f x - geoGrad f y‖`. -/
theorem mul_norm_sub_le_norm_geoGrad_sub_of_strongConvexOn {f : E → ℝ} {μ L R : ℝ}
    {x_star : E} (hf_sc : StrongConvexOn Set.univ μ f) (hf_diff : Differentiable ℝ f)
    (hLip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hstat : gradient f x_star = 0) {x y : E}
    (hx : x ∈ Metric.closedBall x_star R) (hy : y ∈ Metric.closedBall x_star R) :
    (μ / (((L * R) ^ 2 + 1) * Real.sqrt ((L * R) ^ 2 + 1))) * ‖x - y‖ ≤
      ‖geoGrad f x - geoGrad f y‖ := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · have hxy : x = y := Subsingleton.elim x y
    simp [hxy]
  · have hgrad_mem :
        ∀ z ∈ Metric.closedBall x_star R, gradient f z ∈ Metric.closedBall (0 : E) (L * R) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      calc
        ‖gradient f z‖ = ‖gradient f z - gradient f x_star‖ := by rw [hstat, sub_zero]
        _ ≤ L * ‖z - x_star‖ := hLip z x_star
        _ ≤ L * R := mul_le_mul_of_nonneg_left hz (nonneg_of_lipschitz_grad hLip)
    have h_unit := Optimization.mul_norm_sub_le_norm_unitNormalize_sub_of_mem_closedBall
      (hgrad_mem x hx) (hgrad_mem y hy)
    have h_grad_low : μ * ‖x - y‖ ≤ ‖gradient f x - gradient f y‖ := by
      rcases eq_or_ne x y with rfl | hxy
      · simp
      · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
        have h1 := StrongConvexOn.add_inner_add_half_le_of_hasFDerivAt hf_sc
          (hf_diff x).hasGradientAt.hasFDerivAt y
        have h2 := StrongConvexOn.add_inner_add_half_le_of_hasFDerivAt hf_sc
          (hf_diff y).hasGradientAt.hasFDerivAt x
        rw [norm_sub_rev y x, show y - x = -(x - y) by abel, inner_neg_right] at h1
        have h_sc : μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
          rw [inner_sub_left]
          linarith
        have h_cs : ⟪gradient f x - gradient f y, x - y⟫_ℝ ≤
            ‖gradient f x - gradient f y‖ * ‖x - y‖ := real_inner_le_norm _ _
        have h_mul : (μ * ‖x - y‖) * ‖x - y‖ ≤ ‖gradient f x - gradient f y‖ * ‖x - y‖ := by
          linarith [show (μ * ‖x - y‖) * ‖x - y‖ = μ * ‖x - y‖ ^ 2 by ring]
        exact le_of_mul_le_mul_right h_mul hpos
    let c : ℝ := 1 / (((L * R) ^ 2 + 1) * Real.sqrt ((L * R) ^ 2 + 1))
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    calc
      (μ / (((L * R) ^ 2 + 1) * Real.sqrt ((L * R) ^ 2 + 1))) * ‖x - y‖ = c * (μ * ‖x - y‖) := by
        dsimp [c]; ring
      _ ≤ c * ‖gradient f x - gradient f y‖ := mul_le_mul_of_nonneg_left h_grad_low hc0
      _ ≤ ‖geoGrad f x - geoGrad f y‖ := h_unit

end DeterministicContraction

/-! ### Refutations of Theorem 3 and Local Repair Witness -/

section ContractionCounterexampleAndRepair

/-- **General Failure of Global Strict Contraction**: on any nontrivial real Hilbert space `E`,
for every function `f : E → ℝ` and every stepsize `γ : ℝ`, `geoFixedPointOp γ f` fails to be a
global strict contraction for any `α < 1`. -/
theorem not_global_contraction_geoFixedPointOp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (γ : ℝ) (f : E → ℝ) {α : ℝ} (hα : α < 1) :
    ∃ x y : E, α * ‖x - y‖ < ‖geoFixedPointOp γ f x - geoFixedPointOp γ f y‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  let t : ℝ := (2 * |γ| + 1) / ((1 - α) * ‖v‖)
  have htpos : 0 < t := by positivity
  refine ⟨t • v, 0, ?_⟩
  have h_norm_x : ‖t • v‖ = (2 * |γ| + 1) / (1 - α) := by
    rw [norm_smul, Real.norm_of_nonneg htpos.le]
    dsimp [t]
    field_simp [hvpos.ne', h1α.ne']
  have h_op_sub :
      geoFixedPointOp γ f (t • v) - geoFixedPointOp γ f 0 =
        t • v - γ • (geoGrad f (t • v) - geoGrad f 0) := by
    simp only [geoFixedPointOp, smul_sub]; abel
  have h_tri : ‖t • v‖ ≤ ‖geoFixedPointOp γ f (t • v) - geoFixedPointOp γ f 0‖ +
      ‖γ • (geoGrad f (t • v) - geoGrad f 0)‖ := by
    have h_eq : t • v = (geoFixedPointOp γ f (t • v) - geoFixedPointOp γ f 0) +
        γ • (geoGrad f (t • v) - geoGrad f 0) := by
      rw [h_op_sub]; abel
    conv_lhs => rw [h_eq]
    exact norm_add_le _ _
  have h_grad_bd : ‖γ • (geoGrad f (t • v) - geoGrad f 0)‖ ≤ 2 * |γ| := by
    rw [norm_smul, Real.norm_eq_abs]
    have h_two : ‖geoGrad f (t • v) - geoGrad f 0‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [norm_geoGrad_lt_one f (t • v), norm_geoGrad_lt_one f 0])
    exact (mul_le_mul_of_nonneg_left h_two (abs_nonneg γ)).trans_eq (mul_comm _ _)
  have h_alpha_eq : (1 - α) * ‖t • v‖ = 2 * |γ| + 1 := by
    rw [h_norm_x]; field_simp [h1α.ne']
  rw [sub_zero]
  linarith

/-- **Refutation of Section 5.1, Theorem 3 (`main.tex:426–432`)
and Appendix A, Theorem 5 (`main.tex:738–762`) in Dimension `n = 2`**:
on `EuclideanSpace ℝ (Fin 2)`, `isotropicQuadFin2` satisfies every hypothesis of Theorem 3
(plus strong convexity and `1`-co-coercivity of `geoGrad`) with `L = L_G = 1` and global minimizer
`0`, yet for every `0 < γ ≤ 1`, both the paper's constant `geoContractionParam γ 1 1 < 1` and
every global contraction constant `α < 1` fail. -/
theorem refute_theorem3_deterministic_fin2 :
    ConvexOn ℝ Set.univ isotropicQuadFin2 ∧
      StrongConvexOn Set.univ (1 : ℝ) isotropicQuadFin2 ∧
      Continuous isotropicQuadFin2 ∧
      Differentiable ℝ isotropicQuadFin2 ∧
      IsMinOn isotropicQuadFin2 Set.univ 0 ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        ‖gradient isotropicQuadFin2 x - gradient isotropicQuadFin2 y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        ‖geoGrad isotropicQuadFin2 x - geoGrad isotropicQuadFin2 y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        (1 / 1 : ℝ) * ‖geoGrad isotropicQuadFin2 x - geoGrad isotropicQuadFin2 y‖ ^ 2 ≤
          ⟪geoGrad isotropicQuadFin2 x - geoGrad isotropicQuadFin2 y, x - y⟫_ℝ) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
        geoContractionParam γ 1 1 < 1 ∧
          (∃ x y : EuclideanSpace ℝ (Fin 2),
            geoContractionParam γ 1 1 * ‖x - y‖ <
              ‖geoFixedPointOp γ isotropicQuadFin2 x -
                geoFixedPointOp γ isotropicQuadFin2 y‖) ∧
          (∀ α : ℝ, α < 1 →
            ∃ x y : EuclideanSpace ℝ (Fin 2),
              α * ‖x - y‖ <
                ‖geoFixedPointOp γ isotropicQuadFin2 x -
                  geoFixedPointOp γ isotropicQuadFin2 y‖) := by
  refine ⟨convexOn_isotropicQuadFin2, strongConvexOn_isotropicQuadFin2,
    continuous_isotropicQuadFin2, differentiable_isotropicQuadFin2, isMinOn_isotropicQuadFin2_zero,
    norm_gradient_isotropicQuadFin2_sub_le, norm_geoGrad_isotropicQuadFin2_sub_le,
    isCocoercive_geoGrad_isotropicQuadFin2, fun γ hγ0 hγ1 ↦ ?_⟩
  have hlt : geoContractionParam γ 1 1 < 1 :=
    geoContractionParam_lt_one γ 1 1 zero_lt_one zero_lt_one hγ0 (by simpa using hγ1)
  exact ⟨hlt, not_global_contraction_geoFixedPointOp γ isotropicQuadFin2 hlt,
    fun α hα ↦ not_global_contraction_geoFixedPointOp γ isotropicQuadFin2 hα⟩

/-- **Non-vacuity & Repaired Local Closed-Ball Contraction Witness on `EuclideanSpace ℝ (Fin 2)`**:
for every radius `R ≥ 0`, every stepsize `0 < γ ≤ 1`, and every starting point
`x₀ ∈ Metric.closedBall 0 R`, `isotropicQuadFin2` satisfies all hypotheses of the repaired local
Theorem 3 with `L = L_G = 1` and `μ_R = 1 / ((R² + 1) √(R² + 1)) > 0`, and
`(geoFixedPointOp γ isotropicQuadFin2)^[k] x₀ → 0` geometrically. -/
theorem nonvacuity_theorem3_deterministic_closedBall_fin2 {R γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :
    let μ_R := 1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1))
    0 < μ_R ∧ μ_R ≤ 1 ∧ geoContractionParam γ 1 μ_R < 1 ∧
      (∀ k : ℕ, (geoFixedPointOp γ isotropicQuadFin2)^[k] x₀ ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      Tendsto (fun k ↦ (geoFixedPointOp γ isotropicQuadFin2)^[k] x₀) atTop (𝓝 0) ∧
      ∀ k : ℕ, ‖(geoFixedPointOp γ isotropicQuadFin2)^[k] x₀ - 0‖ ≤
        (geoContractionParam γ 1 μ_R) ^ k * ‖x₀ - 0‖ := by
  dsimp only
  set μ_R : ℝ := 1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1))
  have hμ_pos : 0 < μ_R := by dsimp [μ_R]; positivity
  have h_denom_ge : 1 ≤ (R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1) := by
    have h1 : 1 ≤ R ^ 2 + 1 := by linarith [sq_nonneg R]
    exact one_le_mul_of_one_le_of_one_le h1 (Real.one_le_sqrt.mpr h1)
  have hμ_le : μ_R ≤ 1 := div_le_one_of_le₀ h_denom_ge (by positivity)
  have h_lower : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      μ_R * ‖x - y‖ ≤ ‖geoGrad isotropicQuadFin2 x - geoGrad isotropicQuadFin2 y‖ := by
    intro x hx y hy
    have h_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
        geoGrad isotropicQuadFin2 z = Optimization.unitNormalize z := fun z ↦ by
      rw [geoGrad, gradient_isotropicQuadFin2]
    rw [h_eq x, h_eq y]
    dsimp only [μ_R]
    exact Optimization.mul_norm_sub_le_norm_unitNormalize_sub_of_mem_closedBall hx hy
  have h_conv := tendsto_iterate_geoFixedPointOp_closedBall zero_lt_one zero_lt_one le_rfl
    hμ_pos hμ_le hγ0 (by simpa using hγ1) (by simp) isCocoercive_geoGrad_isotropicQuadFin2
    h_lower hx₀
  exact ⟨hμ_pos, hμ_le, geoContractionParam_lt_one γ 1 μ_R zero_lt_one hμ_pos hγ0
    (by simpa using hγ1), h_conv.2.1, h_conv.2.2.1, h_conv.2.2.2⟩

/-- The standard 1D quadratic objective `f(x) = (1 / 2) x²` on `ℝ`. -/
@[expose] def quadReal (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2

theorem quadReal_def (x : ℝ) : quadReal x = (1 / 2 : ℝ) * x ^ 2 :=
  rfl

theorem hasGradientAt_quadReal (x : ℝ) : HasGradientAt quadReal x x := by
  apply HasDerivAt.hasGradientAt'
  have h : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt quadReal ((1 / 2 : ℝ) * (2 * x)) x := h.const_mul (1 / 2 : ℝ)
  rwa [show (1 / 2 : ℝ) * (2 * x) = x by ring] at h2

theorem differentiable_quadReal : Differentiable ℝ quadReal :=
  fun x ↦ (hasGradientAt_quadReal x).differentiableAt

@[simp, grind =]
theorem gradient_quadReal (x : ℝ) : gradient quadReal x = x :=
  (hasGradientAt_quadReal x).gradient

theorem norm_gradient_quadReal_sub_le (x y : ℝ) :
    ‖gradient quadReal x - gradient quadReal y‖ ≤ 1 * ‖x - y‖ := by
  simp

theorem norm_geoGrad_quadReal_sub_le (x y : ℝ) :
    ‖geoGrad quadReal x - geoGrad quadReal y‖ ≤ 1 * ‖x - y‖ :=
  norm_geoGrad_sub_le_of_gradient_lipschitz norm_gradient_quadReal_sub_le x y

@[simp, grind =]
theorem geoContractionParam_one_one_one : geoContractionParam 1 1 1 = 0 := by
  rw [geoContractionParam]; norm_num

/-- **Concrete 1D Quantitative Counterexample to Theorem 3**: for `quadReal x = (1 / 2) x²` on `ℝ`
with `L = L_G = 1` and `γ = 1 ≤ 1 / L`, `geoContractionParam 1 1 1 = 0`, whereas
`‖geoFixedPointOp 1 quadReal 1 - geoFixedPointOp 1 quadReal 0‖ = 1 - 1 / √2 > 0`. -/
theorem not_contraction_geoFixedPointOp_quad_real :
    geoContractionParam 1 1 1 * ‖(1 : ℝ) - 0‖ <
      ‖geoFixedPointOp 1 quadReal 1 - geoFixedPointOp 1 quadReal 0‖ := by
  rw [geoContractionParam_one_one_one, zero_mul]
  have h0 : geoFixedPointOp 1 quadReal 0 = 0 := by simp [geoFixedPointOp, geoGrad]
  have h1 : geoFixedPointOp 1 quadReal 1 = 1 - 1 / Real.sqrt 2 := by
    rw [geoFixedPointOp, one_smul, geoGrad_eq_div_sqrt_smul, gradient_quadReal]; norm_num
  rw [h0, h1, sub_zero, Real.norm_eq_abs]
  have h_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    simpa using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)
  exact abs_pos.mpr h_pos.ne'

/-- **Refutation of Section 5.1, Theorem 3 (`main.tex:426–432`)
on `ℝ`**: `quadReal` satisfies convexity, continuity, differentiability, global minimizer `0`,
`L = 1`, `L_G = 1`, and `(1 / 1)`-co-coercivity of `geoGrad quadReal`, yet for every `0 < γ ≤ 1`
both `geoContractionParam γ 1 1` and any `α < 1` fail globally. -/
theorem refute_theorem3_deterministic_real :
    ConvexOn ℝ Set.univ quadReal ∧
      Continuous quadReal ∧
      Differentiable ℝ quadReal ∧
      IsMinOn quadReal Set.univ 0 ∧
      (∀ x y : ℝ, ‖gradient quadReal x - gradient quadReal y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x y : ℝ, ‖geoGrad quadReal x - geoGrad quadReal y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x y : ℝ,
        (1 / 1 : ℝ) * ‖geoGrad quadReal x - geoGrad quadReal y‖ ^ 2 ≤
          ⟪geoGrad quadReal x - geoGrad quadReal y, x - y⟫_ℝ) ∧
      (geoContractionParam 1 1 1 * ‖(1 : ℝ) - 0‖ <
        ‖geoFixedPointOp 1 quadReal 1 - geoFixedPointOp 1 quadReal 0‖) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ α : ℝ, α < 1 →
        ∃ x y : ℝ, α * ‖x - y‖ < ‖geoFixedPointOp γ quadReal x - geoFixedPointOp γ quadReal y‖ := by
  have hconv : ConvexOn ℝ Set.univ quadReal := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [quadReal_def, smul_eq_mul]
    have h_diff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc
        a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
            (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hmin : IsMinOn quadReal Set.univ 0 := fun x _ ↦ by
    change (1 / 2 : ℝ) * 0 ^ 2 ≤ (1 / 2 : ℝ) * x ^ 2; norm_num; positivity
  have hcoco :
      ∀ x y : ℝ,
        (1 / 1 : ℝ) * ‖geoGrad quadReal x - geoGrad quadReal y‖ ^ 2 ≤
          ⟪geoGrad quadReal x - geoGrad quadReal y, x - y⟫_ℝ :=
    isCocoercive_geoGrad_real zero_lt_one hconv differentiable_quadReal norm_geoGrad_quadReal_sub_le
  exact ⟨hconv, differentiable_quadReal.continuous, differentiable_quadReal, hmin,
    norm_gradient_quadReal_sub_le, norm_geoGrad_quadReal_sub_le, hcoco,
    not_contraction_geoFixedPointOp_quad_real,
    fun γ _ _ _ hα ↦ not_global_contraction_geoFixedPointOp γ quadReal hα⟩

end ContractionCounterexampleAndRepair

end Papers.arxiv_2405_16255
