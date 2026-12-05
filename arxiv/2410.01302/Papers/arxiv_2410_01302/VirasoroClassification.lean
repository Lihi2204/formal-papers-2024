module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Papers.arxiv_2410_01302.GaugeGravity

import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification of Virasoro Coadjoint Orbits via Hill's Equation (Standard Orbits)

Formalisation of Appendix A (§A.1–A.7a) of Blau and Youmans (`arXiv:2410.01302v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **App. A.1–A.3**: `coadjointOrbit`, `virasoroStab`, `coadjointOrbit_equiv_quotient`,
  `coadjointPullbackBasis`, `monodromyMatrix_coadjointPullbackBasis`,
  `isConj_monodromyMatrix_coadjointOrbit`, `sl2_conjugacy_classification`,
  `psl2_conjugacy_classification`.
- **App. A.4–A.6**: `hillPrepotentialProj_coadjointPullback`,
  `hillPrepotentialProj_smul_swapConj`, `hillPrepotentialProj_add_two_pi`,
  `hillBasisOfPrepotential`, `sl2_polar_winding_eq_of_periodic`, `vElliptic`, `vHyperbolic`,
  `vParabolic`, `virasoroInf_mul_of_hill`, `periodic_vElliptic_of_monodromy`,
  `periodic_vHyperbolic_of_monodromy`, `periodic_vParabolic_of_monodromy`.
- **App. A.7a**: `no_zero_winding_monodromy_one`, `no_zero_winding_monodromy_parabolic_neg`,
  `no_zero_winding_monodromy_isConj_parabolic_neg`, `degBasis`, `ellBasis`, `hypStdBasis`,
  `parStdBasis`.

## Source correspondence

Corresponds to Appendix A (§A.1–A.7a, constant standard representatives). Exotic hyperbolic and
parabolic representatives, constant-potential exhaustion, Table A.1, and Appendix A errata are
formalized in `Papers.arxiv_2410_01302.VirasoroExoticOrbits`.
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open Matrix.SpecialLinearGroup (ellipticModel hyperbolicModel parabolicLowerModel swapConj mapGL
  IsDegenerateSL2 IsEllipticSL2 IsHyperbolicSL2 IsParabolicSL2
  isDegenerateSL2_or_isEllipticSL2_or_isHyperbolicSL2_or_isParabolicSL2
  ellipticModel_apply_zero_zero ellipticModel_apply_zero_one
  ellipticModel_apply_one_zero ellipticModel_apply_one_one
  hyperbolicModel_apply_zero_zero hyperbolicModel_apply_zero_one
  hyperbolicModel_apply_one_zero hyperbolicModel_apply_one_one
  parabolicLowerModel_apply_zero_zero parabolicLowerModel_apply_zero_one
  parabolicLowerModel_apply_one_zero parabolicLowerModel_apply_one_one)
open scoped ContDiff MatrixGroups Topology

scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Private Helpers -/

private lemma mapGL_swapConj_apply (S : SL(2, ℝ)) (i j : Fin 2) :
    ((mapGL ℝ (swapConj S) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = match i, j with
      | 0, 0 => S 1 1 | 0, 1 => S 1 0 | 1, 0 => S 0 1 | 1, 1 => S 0 0 := by
  fin_cases i <;> fin_cases j <;> simp

private lemma sl2_coe_inv (S : SL(2, ℝ)) : ((S⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => S 1 1 | 0, 1 => -S 0 1 | 1, 0 => -S 1 0 | 1, 1 => S 0 0 := by
  have hdet : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact Matrix.SpecialLinearGroup.det_coe S
  have hm : (S : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.of (fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => S 1 1 | 0, 1 => -S 0 1 | 1, 0 => -S 1 0 | 1, 1 => S 0 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  have hs := congrArg (fun X ↦ ((S⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * X) hm
  rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one] at hs
  exact hs.symm


private lemma contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.1 hf).2

private lemma hasDerivAt_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (hf.differentiable (by simp)).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    hasDerivAt_infty (contDiff_deriv_infty hf) x

private lemma iter2_eq {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (x : ℝ) : iteratedDeriv 2 f x = h x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = g from funext fun t ↦ (hf t).deriv,
    (hg x).deriv]

private lemma deriv_hillPrepotentialReal_priv {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ ≠ 0) : deriv (hillPrepotentialReal Ψ) φ = 1 / Ψ.ψ₁ φ ^ 2 := by
  rw [show hillPrepotentialReal Ψ = fun x ↦ Ψ.ψ₂ x / Ψ.ψ₁ x from
      funext (hillPrepotentialReal_def Ψ),
    ((hasDerivAt_infty Ψ.contDiff_ψ₂ φ).fun_div (hasDerivAt_infty Ψ.contDiff_ψ₁ φ) hψ₁).deriv]
  linear_combination (Ψ.wronskian_eq_one φ) / Ψ.ψ₁ φ ^ 2

private lemma schwarzian_hillPrepotentialReal_priv {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ ≠ 0) : (1 / 2 : ℝ) * Dynamics.schwarzian (hillPrepotentialReal Ψ) φ = L φ := by
  have hnhds := Ψ.contDiff_ψ₁.continuous.continuousAt.eventually_ne hψ₁
  have hd1 : deriv (hillPrepotentialReal Ψ) =ᶠ[𝓝 φ] fun x ↦ 1 / Ψ.ψ₁ x ^ 2 :=
    hnhds.mono fun x hx ↦ deriv_hillPrepotentialReal_priv Ψ hx
  have hd2 : iteratedDeriv 2 (hillPrepotentialReal Ψ) =ᶠ[𝓝 φ]
      fun x ↦ -2 * deriv Ψ.ψ₁ x / Ψ.ψ₁ x ^ 3 :=
    (hnhds.and hd1.eventually_nhds).mono fun x ⟨hx, h⟩ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq h,
        ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_infty Ψ.contDiff_ψ₁ x).fun_pow 2)
          (pow_ne_zero 2 hx)).deriv]; field_simp [hx]; ring
  have hd3 : iteratedDeriv 3 (hillPrepotentialReal Ψ) φ =
      ((-2 * iteratedDeriv 2 Ψ.ψ₁ φ) * Ψ.ψ₁ φ ^ 3 -
        (-2 * deriv Ψ.ψ₁ φ) * (3 * Ψ.ψ₁ φ ^ 2 * deriv Ψ.ψ₁ φ)) / (Ψ.ψ₁ φ ^ 3) ^ 2 := by
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hd2,
      (((hasDerivAt_deriv_infty Ψ.contDiff_ψ₁ φ).const_mul (-2)).fun_div
        ((hasDerivAt_infty Ψ.contDiff_ψ₁ φ).fun_pow 3) (pow_ne_zero 3 hψ₁)).deriv]; simp
  rw [Dynamics.schwarzian_def, deriv_hillPrepotentialReal_priv Ψ hψ₁, hd2.self_of_nhds, hd3,
    show iteratedDeriv 2 Ψ.ψ₁ φ = -L φ * Ψ.ψ₁ φ by linarith [Ψ.hill_ψ₁ φ]]; field_simp; ring

private lemma sq_eq_of_polar_eq {r r0 a a0 : ℝ} (hr : 0 < r) (hr0 : 0 < r0)
    (hc : r * Real.cos a = r0 * Real.cos a0) (hs : r * Real.sin a = r0 * Real.sin a0) :
    r = r0 := by
  have hr2 : r ^ 2 = r0 ^ 2 := by
    linear_combination (r * Real.cos a + r0 * Real.cos a0) * hc +
      (r * Real.sin a + r0 * Real.sin a0) * hs -
      r ^ 2 * Real.cos_sq_add_sin_sq a + r0 ^ 2 * Real.cos_sq_add_sin_sq a0
  nlinarith

private lemma hasDerivAt_exp_mul_c (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((hasDerivAt_id' x).const_mul c).exp.congr_deriv (by ring)

private lemma hasDerivAt_exp_neg_mul_c (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(c * t))) (-c * Real.exp (-(c * x))) x :=
  ((hasDerivAt_id' x).const_mul c).fun_neg.exp.congr_deriv (by ring)

private lemma hasDerivAt_cos_mul_c (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-c * Real.sin (c * x)) x :=
  ((hasDerivAt_id' x).const_mul c).cos.congr_deriv (by ring)

private lemma hasDerivAt_sin_mul_c (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (c * Real.cos (c * x)) x :=
  ((hasDerivAt_id' x).const_mul c).sin.congr_deriv (by ring)

private lemma wronskian_div_sqrt_eq_one {A₁ A₂ D : ℝ → ℝ} (hA₁ : Differentiable ℝ A₁)
    (hA₂ : Differentiable ℝ A₂) (hD : Differentiable ℝ D) (hDpos : ∀ φ, 0 < D φ)
    (hw : ∀ φ, A₁ φ * deriv A₂ φ - deriv A₁ φ * A₂ φ = D φ) (φ : ℝ) :
    (A₁ φ / Real.sqrt (D φ)) * deriv (fun x ↦ A₂ x / Real.sqrt (D x)) φ -
      deriv (fun x ↦ A₁ x / Real.sqrt (D x)) φ * (A₂ φ / Real.sqrt (D φ)) = 1 := by
  have hs := Real.sqrt_ne_zero'.mpr (hDpos φ); have hDs := (hD φ).hasDerivAt.sqrt (hDpos φ).ne'
  have hsq2 : Real.sqrt (D φ) ^ 2 = D φ := Real.sq_sqrt (hDpos φ).le
  have hsq4 : Real.sqrt (D φ) ^ 4 = D φ ^ 2 := by
    linear_combination (Real.sqrt (D φ) ^ 2 + D φ) * hsq2
  rw [((hA₁ φ).hasDerivAt.fun_div hDs hs).deriv, ((hA₂ φ).hasDerivAt.fun_div hDs hs).deriv]
  field_simp [hs]; rw [hsq4, hsq2, ← hw φ]; ring

private lemma monodromyMatrix_eq_of_shift {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (M : SL(2, ℝ))
    (h1 : ∀ φ : ℝ, Ψ.ψ₁ (φ + 2 * Real.pi) = M 0 0 * Ψ.ψ₁ φ + M 0 1 * Ψ.ψ₂ φ)
    (h2 : ∀ φ : ℝ, Ψ.ψ₂ (φ + 2 * Real.pi) = M 1 0 * Ψ.ψ₁ φ + M 1 1 * Ψ.ψ₂ φ) :
    Ψ.monodromyMatrix (2 * Real.pi) = M := by
  refine ((Ψ.shift_eq_smul_iff hper M).mp ?_).symm
  ext φ <;> simp [ODE.HillBasis.shift_ψ₁, ODE.HillBasis.shift_ψ₂, ODE.smul_ψ₁, ODE.smul_ψ₂, h1, h2]

private noncomputable def hillBasisCast {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂) (Ψ : ODE.HillBasis L₁) :
    ODE.HillBasis L₂ where
  ψ₁ := Ψ.ψ₁; ψ₂ := Ψ.ψ₂; contDiff_ψ₁ := Ψ.contDiff_ψ₁; contDiff_ψ₂ := Ψ.contDiff_ψ₂
  hill_ψ₁ x := hL ▸ Ψ.hill_ψ₁ x; hill_ψ₂ x := hL ▸ Ψ.hill_ψ₂ x
  wronskian_eq_one := Ψ.wronskian_eq_one

/-! ### §A.1 Virasoro Coadjoint Orbits and Stabiliser Quotient -/

@[simp] theorem virasoroAct_one (L : ℝ → ℝ) :
    virasoroAct (1 : Dynamics.CircleDiffLift (2 * Real.pi)) L = L :=
  (virasoroAct_def _ L).trans (Dynamics.virasoroCoadjointAction_one (1 / 2) L)

theorem virasoroAct_mul (f g : Dynamics.CircleDiffLift (2 * Real.pi)) (L : ℝ → ℝ) :
    virasoroAct (f * g) L = virasoroAct g (virasoroAct f L) := by
  rw [virasoroAct_def, virasoroAct_def, virasoroAct_def, Dynamics.virasoroCoadjointAction_mul]

@[simp] theorem virasoroAct_inv (f : Dynamics.CircleDiffLift (2 * Real.pi)) (L : ℝ → ℝ) :
    virasoroAct f⁻¹ (virasoroAct f L) = L := by
  rw [← virasoroAct_mul, mul_inv_cancel, virasoroAct_one]

@[simp] theorem virasoroAct_inv_self (f : Dynamics.CircleDiffLift (2 * Real.pi)) (L : ℝ → ℝ) :
    virasoroAct f (virasoroAct f⁻¹ L) = L := by
  rw [← virasoroAct_mul, inv_mul_cancel, virasoroAct_one]

/-- Virasoro coadjoint orbit $\mathcal{O}_L = \{ L^f \mid f \in \mathrm{Diff}^+(S^1) \}$. -/
noncomputable def coadjointOrbit (L : ℝ → ℝ) : Set (ℝ → ℝ) :=
  Set.range fun f : Dynamics.CircleDiffLift (2 * Real.pi) ↦ virasoroAct f L

theorem coadjointOrbit_def (L : ℝ → ℝ) : coadjointOrbit L =
    Set.range fun f : Dynamics.CircleDiffLift (2 * Real.pi) ↦ virasoroAct f L := by rfl

@[simp] theorem mem_coadjointOrbit_iff {L L' : ℝ → ℝ} : L' ∈ coadjointOrbit L ↔
    ∃ f : Dynamics.CircleDiffLift (2 * Real.pi), virasoroAct f L = L' := by exact Iff.rfl

theorem mem_coadjointOrbit_self (L : ℝ → ℝ) : L ∈ coadjointOrbit L := ⟨1, virasoroAct_one L⟩

theorem coadjointOrbit_symm {L L' : ℝ → ℝ} (h : L' ∈ coadjointOrbit L) : L ∈ coadjointOrbit L' :=
  let ⟨f, hf⟩ := h; ⟨f⁻¹, hf ▸ virasoroAct_inv f L⟩

theorem coadjointOrbit_eq_of_mem {L L' : ℝ → ℝ} (h : L' ∈ coadjointOrbit L) :
    coadjointOrbit L' = coadjointOrbit L := by
  obtain ⟨f, rfl⟩ := h; dsimp; ext M
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨f * g, by dsimp at hg ⊢; rwa [virasoroAct_mul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨f⁻¹ * g, by dsimp at hg ⊢; rw [virasoroAct_mul, virasoroAct_inv, hg]⟩⟩

/-- Virasoro coadjoint stabiliser
$\mathrm{Stab}(L) = \{ f \in \mathrm{Diff}^+(S^1) \mid L^f = L \}$. -/
noncomputable def virasoroStab (L : ℝ → ℝ) :
    Subgroup (Dynamics.CircleDiffLift (2 * Real.pi)) where
  carrier := {f | virasoroAct f L = L}; one_mem' := virasoroAct_one L
  mul_mem' hf hg := by dsimp; rw [virasoroAct_mul, hf, hg]
  inv_mem' hf := by dsimp at hf ⊢; conv_lhs => rw [← hf]; exact virasoroAct_inv _ L

@[simp] theorem mem_virasoroStab_iff {L : ℝ → ℝ} (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    f ∈ virasoroStab L ↔ virasoroAct f L = L := by exact Iff.rfl

theorem virasoroPotential_mem_coadjointOrbit_iff
    (L₀ P : Dynamics.VirasoroPotential (2 * Real.pi) (1 / 2)) :
    P ∈ MulAction.orbit (Dynamics.CircleDiffLift (2 * Real.pi))ᵐᵒᵖ L₀ ↔
      (P : ℝ → ℝ) ∈ coadjointOrbit (L₀ : ℝ → ℝ) :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f.unop, funext fun x ↦ by
      dsimp only; rw [← hf, virasoroAct_def, ← Dynamics.VirasoroPotential.smul_apply]
      rfl⟩,
    fun ⟨f, hf⟩ ↦ ⟨MulOpposite.op f, Dynamics.VirasoroPotential.ext fun x ↦ by
      rw [Dynamics.VirasoroPotential.smul_apply, ← congrFun (virasoroAct_def f L₀) x]
      exact congrFun hf x⟩⟩

/-- Quotient identification $\mathcal{O}_L \simeq \mathrm{Diff}^+(S^1) / \mathrm{Stab}(L)$. -/
noncomputable def coadjointOrbit_equiv_quotient (L : ℝ → ℝ) :
    (Dynamics.CircleDiffLift (2 * Real.pi) ⧸ virasoroStab L) ≃ coadjointOrbit L := by
  let φ : Dynamics.CircleDiffLift (2 * Real.pi) → coadjointOrbit L :=
    fun f ↦ ⟨virasoroAct f⁻¹ L, f⁻¹, rfl⟩
  have hresp : ∀ a b, QuotientGroup.leftRel (virasoroStab L) a b → φ a = φ b := fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab; apply Subtype.ext; dsimp [φ]
    rw [show b⁻¹ = (a⁻¹ * b)⁻¹ * a⁻¹ by group, virasoroAct_mul,
      show virasoroAct (a⁻¹ * b)⁻¹ L = L from (virasoroStab L).inv_mem hab]
  refine Equiv.ofBijective (Quotient.lift φ hresp) ⟨fun x y hxy ↦ ?_, fun ⟨_, f, rfl⟩ ↦ ?_⟩
  · induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
    rw [show a⁻¹ * b = (b⁻¹ * a)⁻¹ by group]
    have hval : virasoroAct a⁻¹ L = virasoroAct b⁻¹ L := congrArg Subtype.val hxy
    exact (virasoroStab L).inv_mem (by
      change virasoroAct (b⁻¹ * a) L = L; rw [virasoroAct_mul, ← hval, virasoroAct_inv_self])
  · exact ⟨QuotientGroup.mk f⁻¹, Subtype.ext (by change virasoroAct (f⁻¹)⁻¹ L = _; rw [inv_inv])⟩

/-! ### §A.2–A.3 Hill Pullback, Monodromy Covariance, and Conjugacy Classification -/

/-- Pullback of an `ODE.HillBasis L` along `f : CircleDiffLift (2 * π)` to `virasoroAct f L`. -/
noncomputable def coadjointPullbackBasis {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) : ODE.HillBasis (virasoroAct f L) :=
  hillBasisCast (funext fun x ↦ by simp [virasoroAct_apply]) (Ψ.pullback f.contDiff f.deriv_pos)

@[simp] theorem coadjointPullbackBasis_ψ₁ {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    (coadjointPullbackBasis Ψ f).ψ₁ φ = Ψ.ψ₁ (f φ) / Real.sqrt (deriv f φ) :=
  ODE.HillBasis.pullback_ψ₁ Ψ f.contDiff f.deriv_pos φ

@[simp] theorem coadjointPullbackBasis_ψ₂ {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    (coadjointPullbackBasis Ψ f).ψ₂ φ = Ψ.ψ₂ (f φ) / Real.sqrt (deriv f φ) :=
  ODE.HillBasis.pullback_ψ₂ Ψ f.contDiff f.deriv_pos φ

theorem monodromyMatrix_coadjointPullbackBasis {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    (coadjointPullbackBasis Ψ f).monodromyMatrix (2 * Real.pi) =
      Ψ.monodromyMatrix (2 * Real.pi) := by
  have hper_f := virasoroAct_def f L ▸ Dynamics.periodic_virasoroCoadjointAction (1 / 2) f hper
  refine monodromyMatrix_eq_of_shift (coadjointPullbackBasis Ψ f) hper_f _ (fun φ ↦ ?_) fun φ ↦ ?_
  · rw [coadjointPullbackBasis_ψ₁, coadjointPullbackBasis_ψ₁, coadjointPullbackBasis_ψ₂,
      f.add_period φ, f.deriv_add_period φ, Ψ.ψ₁_add_period hper (f φ)]; ring
  · rw [coadjointPullbackBasis_ψ₂, coadjointPullbackBasis_ψ₁, coadjointPullbackBasis_ψ₂,
      f.add_period φ, f.deriv_add_period φ, Ψ.ψ₂_add_period hper (f φ)]; ring

theorem isConj_monodromyMatrix_coadjointOrbit {L L' : ℝ → ℝ}
    (hper : Function.Periodic L (2 * Real.pi)) (horb : L' ∈ coadjointOrbit L)
    (Ψ : ODE.HillBasis L) (Φ : ODE.HillBasis L') :
    IsConj (Φ.monodromyMatrix (2 * Real.pi)) (Ψ.monodromyMatrix (2 * Real.pi)) := by
  obtain ⟨f, rfl⟩ := horb; rw [← monodromyMatrix_coadjointPullbackBasis Ψ hper f]
  exact ODE.HillBasis.isConj_monodromyMatrix Φ (coadjointPullbackBasis Ψ f) (2 * Real.pi)

/-- Complete conjugacy classification in $\mathrm{SL}(2,\mathbb{R})$ into four classes. -/
theorem sl2_conjugacy_classification (g : SL(2, ℝ)) :
    ((g = 1 ∨ g = -1) ∨
      (∃ α ∈ Set.Ioo (0 : ℝ) 1, IsConj g (ellipticModel α) ∨ IsConj g (-ellipticModel α)) ∨
      (∃ ℓ > (0 : ℝ), IsConj g (hyperbolicModel ℓ) ∨ IsConj g (-hyperbolicModel ℓ)) ∨
      (IsConj g (parabolicLowerModel 1) ∨ IsConj g (-parabolicLowerModel 1) ∨
        IsConj g (parabolicLowerModel (-1)) ∨ IsConj g (-parabolicLowerModel (-1)))) ∧
    (IsDegenerateSL2 g ↔ g = 1 ∨ g = -1) ∧
    (IsEllipticSL2 g ↔ ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      IsConj g (ellipticModel α) ∨ IsConj g (-ellipticModel α)) ∧
    (IsHyperbolicSL2 g ↔ ∃ ℓ > (0 : ℝ),
      IsConj g (hyperbolicModel ℓ) ∨ IsConj g (-hyperbolicModel ℓ)) ∧
    (IsParabolicSL2 g ↔ IsConj g (parabolicLowerModel 1) ∨ IsConj g (-parabolicLowerModel 1) ∨
      IsConj g (parabolicLowerModel (-1)) ∨ IsConj g (-parabolicLowerModel (-1))) := by
  have hd := Matrix.SpecialLinearGroup.isDegenerateSL2_iff g
  have he := Matrix.SpecialLinearGroup.isEllipticSL2_iff_exists_isConj_ellipticModel g
  have hh := Matrix.SpecialLinearGroup.isHyperbolicSL2_iff_exists_isConj_hyperbolicModel g
  have hp := Matrix.SpecialLinearGroup.isParabolicSL2_iff_isConj_parabolicLowerModel g
  refine ⟨?_, hd, he, hh, hp⟩
  rcases isDegenerateSL2_or_isEllipticSL2_or_isHyperbolicSL2_or_isParabolicSL2 g
    with h | h | h | h
  exacts [Or.inl (hd.mp h), Or.inr (Or.inl (he.mp h)),
    Or.inr (Or.inr (Or.inl (hh.mp h))), Or.inr (Or.inr (Or.inr (hp.mp h)))]

/-- Complete conjugacy classification in $\mathrm{PSL}(2,\mathbb{R})$ with uniqueness. -/
theorem psl2_conjugacy_classification (g : PSL(2, ℝ)) :
    (g = 1) ∨
    (∃! α ∈ Set.Ioo (0 : ℝ) 1, IsConj g (ellipticModel α : PSL(2, ℝ))) ∨
    (∃! ℓ > (0 : ℝ), IsConj g (hyperbolicModel ℓ : PSL(2, ℝ))) ∨
    (IsConj g (parabolicLowerModel 1 : PSL(2, ℝ)) ∨
      IsConj g (parabolicLowerModel (-1) : PSL(2, ℝ))) := by
  induction g using QuotientGroup.induction_on with | H M =>
  have hp : ∀ {A B : SL(2, ℝ)}, IsConj A B ∨ IsConj A (-B) →
      IsConj (A : PSL(2, ℝ)) (B : PSL(2, ℝ)) := fun {_ B} h ↦
    h.elim (QuotientGroup.mk' _).map_isConj fun h ↦
      Matrix.ProjectiveSpecialLinearGroup.mk_neg B ▸ (QuotientGroup.mk' _).map_isConj h
  rcases (sl2_conjugacy_classification M).1 with (rfl | rfl) | ⟨α, hα, hc⟩ | ⟨ℓ, hℓ, hc⟩ | hc
  · exact Or.inl (by simp)
  · exact Or.inl (by rw [Matrix.ProjectiveSpecialLinearGroup.mk_neg]; simp)
  · exact Or.inr (Or.inl ⟨α, ⟨hα, hp hc⟩, fun β ⟨hβ, hcb⟩ ↦
      (Matrix.ProjectiveSpecialLinearGroup.isConj_ellipticModel_iff hβ hα).mp
        (hcb.symm.trans (hp hc))⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ℓ, ⟨hℓ, hp hc⟩, fun m ⟨hm, hcm⟩ ↦
      (Matrix.ProjectiveSpecialLinearGroup.isConj_hyperbolicModel_iff hm hℓ).mp
        (hcm.symm.trans (hp hc))⟩))
  · rcases hc with hc | hc | hc | hc
    exacts [Or.inr (Or.inr (Or.inr (Or.inl (hp (Or.inl hc))))),
      Or.inr (Or.inr (Or.inr (Or.inl (hp (Or.inr hc))))),
      Or.inr (Or.inr (Or.inr (Or.inr (hp (Or.inl hc))))),
      Or.inr (Or.inr (Or.inr (Or.inr (hp (Or.inr hc)))))]

/-! ### §A.4–A.5 Projective Prepotential, Reconstruction, and Winding Lemma -/

theorem hillPrepotentialProj_coadjointPullback {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    hillPrepotentialProj (coadjointPullbackBasis Ψ f) φ = hillPrepotentialProj Ψ (f φ) := by
  simp only [hillPrepotentialProj_def, coadjointPullbackBasis_ψ₁, coadjointPullbackBasis_ψ₂]
  have hs := Real.sqrt_ne_zero'.mpr (f.deriv_pos φ)
  by_cases h : Ψ.ψ₁ (f φ) = 0 <;> simp [h, hs]; field_simp

theorem hillPrepotentialProj_smul_swapConj {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : ODE.HillBasis L)
    (φ : ℝ) :
    hillPrepotentialProj (S • Ψ) φ = mapGL ℝ (swapConj S) • hillPrepotentialProj Ψ φ := by
  simp only [hillPrepotentialProj_def, ODE.smul_ψ₁, ODE.smul_ψ₂]
  by_cases h1 : Ψ.ψ₁ φ = 0
  · have h2 : Ψ.ψ₂ φ ≠ 0 := (Ψ.not_both_zero φ).resolve_left (not_not.mpr h1)
    simp only [h1, ite_true, mul_zero, zero_add, OnePoint.smul_infty_eq_ite, mapGL_swapConj_apply]
    by_cases hs : S 0 1 = 0 <;> simp [hs, h2]; field_simp [hs, h2]
  · simp only [h1, ite_false, OnePoint.smul_some_eq_ite, mapGL_swapConj_apply]
    have hden_iff : S 0 1 * (Ψ.ψ₂ φ / Ψ.ψ₁ φ) + S 0 0 = 0 ↔
        S 0 0 * Ψ.ψ₁ φ + S 0 1 * Ψ.ψ₂ φ = 0 := by
      rw [show S 0 1 * (Ψ.ψ₂ φ / Ψ.ψ₁ φ) + S 0 0 =
        (S 0 0 * Ψ.ψ₁ φ + S 0 1 * Ψ.ψ₂ φ) / Ψ.ψ₁ φ by field_simp; ring, div_eq_zero_iff]
      exact or_iff_left h1
    by_cases hden : S 0 0 * Ψ.ψ₁ φ + S 0 1 * Ψ.ψ₂ φ = 0
    · simp [hden, hden_iff.2 hden]
    · simp only [hden, mt hden_iff.1 hden, ite_false]; congr 1; field_simp; ring

theorem hillPrepotentialProj_add_two_pi {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (φ : ℝ) :
    hillPrepotentialProj Ψ (φ + 2 * Real.pi) =
      mapGL ℝ (swapConj (Ψ.monodromyMatrix (2 * Real.pi))) • hillPrepotentialProj Ψ φ := by
  rw [← hillPrepotentialProj_smul_swapConj (Ψ.monodromyMatrix (2 * Real.pi)) Ψ φ]
  simp only [hillPrepotentialProj_def, ← ODE.HillBasis.shift_ψ₁ Ψ hper φ,
    ← ODE.HillBasis.shift_ψ₂ Ψ hper φ, Ψ.shift_eq_monodromyMatrix_smul hper]

/-- Reconstruction of a unit-Wronskian `ODE.HillBasis` from a smooth prepotential $F$ with
$F' > 0$, solving Hill's equation with potential $\frac{1}{2}\mathrm{Sch}(F)$. -/
noncomputable def hillBasisOfPrepotential {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF' : ∀ φ : ℝ, 0 < deriv F φ) :
    ODE.HillBasis (fun φ ↦ (1 / 2 : ℝ) * Dynamics.schwarzian F φ) := by
  let s : ℝ → ℝ := fun φ ↦ Real.sqrt (deriv F φ)
  have hs_cd : ContDiff ℝ ∞ s := (contDiff_deriv_infty hF).sqrt fun φ ↦ (hF' φ).ne'
  have hs_ne (φ : ℝ) : s φ ≠ 0 := Real.sqrt_ne_zero'.mpr (hF' φ)
  let Ψ₀ := ODE.hillBasisOfWronskianOne (contDiff_const.div hs_cd hs_ne) (hF.div hs_cd hs_ne)
    fun φ ↦ wronskian_div_sqrt_eq_one (differentiable_const (1 : ℝ)) (hF.differentiable (by simp))
      ((contDiff_deriv_infty hF).differentiable (by simp)) hF' (fun _ ↦ by simp) φ
  refine hillBasisCast (funext fun φ ↦ ?_) Ψ₀
  have hF_eq : hillPrepotentialReal Ψ₀ = F := funext fun x ↦ by
    simp only [hillPrepotentialReal_def, Ψ₀, ODE.hillBasisOfWronskianOne_ψ₁,
      ODE.hillBasisOfWronskianOne_ψ₂, Pi.div_apply]; field_simp [hs_ne x]
  rw [← schwarzian_hillPrepotentialReal_priv Ψ₀ (by
    simp only [Ψ₀, ODE.hillBasisOfWronskianOne_ψ₁, Pi.div_apply]
    exact div_ne_zero one_ne_zero (hs_ne φ)), hF_eq]

@[simp] theorem hillBasisOfPrepotential_ψ₁ {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF' : ∀ φ : ℝ, 0 < deriv F φ) (φ : ℝ) :
    (hillBasisOfPrepotential hF hF').ψ₁ φ = 1 / Real.sqrt (deriv F φ) := by
  dsimp [hillBasisOfPrepotential, hillBasisCast]
  exact congrFun (ODE.hillBasisOfWronskianOne_ψ₁ _ _ _) φ

@[simp] theorem hillBasisOfPrepotential_ψ₂ {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF' : ∀ φ : ℝ, 0 < deriv F φ) (φ : ℝ) :
    (hillBasisOfPrepotential hF hF').ψ₂ φ = F φ / Real.sqrt (deriv F φ) := by
  dsimp [hillBasisOfPrepotential, hillBasisCast]
  exact congrFun (ODE.hillBasisOfWronskianOne_ψ₂ _ _ _) φ

theorem hillPrepotentialReal_hillBasisOfPrepotential {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF' : ∀ φ : ℝ, 0 < deriv F φ) (φ : ℝ) :
    hillPrepotentialReal (hillBasisOfPrepotential hF hF') φ = F φ := by
  rw [hillPrepotentialReal_def, hillBasisOfPrepotential_ψ₁, hillBasisOfPrepotential_ψ₂]
  field_simp [Real.sqrt_ne_zero'.mpr (hF' φ)]

theorem reconstructedHillPotential_hillBasisOfPrepotential {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF' : ∀ φ : ℝ, 0 < deriv F φ) (φ : ℝ) :
    ODE.reconstructedHillPotential (hillBasisOfPrepotential hF hF').ψ₁
      (hillBasisOfPrepotential hF hF').ψ₂ φ = (1 / 2 : ℝ) * Dynamics.schwarzian F φ := by
  rw [ODE.reconstructedHillPotential_apply, ← (hillBasisOfPrepotential hF hF').potential_eq φ]

theorem sl2_polar_phase_diff_cos_eq (h : ℝ → SL(2, ℝ)) (r₁ r₂ α₁ α₂ : ℝ → ℝ)
    (h00 : ∀ t, (h t) 0 0 = r₁ t * Real.cos (α₁ t))
    (h10 : ∀ t, (h t) 1 0 = r₁ t * Real.sin (α₁ t))
    (h01 : ∀ t, (h t) 0 1 = -(r₂ t * Real.sin (α₂ t)))
    (h11 : ∀ t, (h t) 1 1 = r₂ t * Real.cos (α₂ t)) (t : ℝ) :
    r₁ t * r₂ t * Real.cos (α₂ t - α₁ t) = 1 := by
  have hdet := Matrix.SpecialLinearGroup.det_coe (h t)
  rw [Matrix.det_fin_two, h00 t, h10 t, h01 t, h11 t] at hdet; rw [Real.cos_sub]
  linear_combination hdet

theorem sl2_polar_phase_diff_lt_pi_div_two (h : ℝ → SL(2, ℝ)) (r₁ r₂ α₁ α₂ : ℝ → ℝ)
    (hα₁ : Continuous α₁) (hα₂ : Continuous α₂) (hr₁ : ∀ t, 0 < r₁ t) (hr₂ : ∀ t, 0 < r₂ t)
    (h00 : ∀ t, (h t) 0 0 = r₁ t * Real.cos (α₁ t))
    (h10 : ∀ t, (h t) 1 0 = r₁ t * Real.sin (α₁ t))
    (h01 : ∀ t, (h t) 0 1 = -(r₂ t * Real.sin (α₂ t)))
    (h11 : ∀ t, (h t) 1 1 = r₂ t * Real.cos (α₂ t))
    (hinit : |α₂ 0 - α₁ 0| < Real.pi / 2) : ∀ t : ℝ, |α₂ t - α₁ t| < Real.pi / 2 := by
  have hcos (s : ℝ) : 0 < Real.cos (α₂ s - α₁ s) := pos_of_mul_pos_right
    ((sl2_polar_phase_diff_cos_eq h r₁ r₂ α₁ α₂ h00 h10 h01 h11 s).symm ▸ zero_lt_one)
    (mul_pos (hr₁ s) (hr₂ s)).le
  intro t; by_contra hge; rw [not_lt, le_abs] at hge; have ⟨_, _⟩ := abs_lt.mp hinit
  have himg := intermediate_value_uIcc (hα₂.sub hα₁).continuousOn (a := 0) (b := t)
  rcases hge with hpos | hneg
  · obtain ⟨s, -, hs⟩ := himg (mem_uIcc_of_le (a := (α₂ - α₁) 0) (b := (α₂ - α₁) t)
      (x := Real.pi / 2) (by dsimp; linarith) (by dsimp; exact hpos))
    change α₂ s - α₁ s = Real.pi / 2 at hs
    have hc := hcos s; rw [hs, Real.cos_pi_div_two] at hc; exact lt_irrefl 0 hc
  · obtain ⟨s, -, hs⟩ := himg (mem_uIcc_of_ge (a := (α₂ - α₁) 0) (b := (α₂ - α₁) t)
      (x := -(Real.pi / 2)) (by dsimp; linarith) (by dsimp; linarith))
    change α₂ s - α₁ s = -(Real.pi / 2) at hs
    have hc := hcos s; rw [hs, Real.cos_neg, Real.cos_pi_div_two] at hc; exact lt_irrefl 0 hc

theorem sl2_polar_winding_eq_of_periodic (h : ℝ → SL(2, ℝ)) (r₁ r₂ α₁ α₂ : ℝ → ℝ)
    (hα₁ : Continuous α₁) (hα₂ : Continuous α₂) (hr₁ : ∀ t, 0 < r₁ t) (hr₂ : ∀ t, 0 < r₂ t)
    (h00 : ∀ t, (h t) 0 0 = r₁ t * Real.cos (α₁ t))
    (h10 : ∀ t, (h t) 1 0 = r₁ t * Real.sin (α₁ t))
    (h01 : ∀ t, (h t) 0 1 = -(r₂ t * Real.sin (α₂ t)))
    (h11 : ∀ t, (h t) 1 1 = r₂ t * Real.cos (α₂ t))
    (hinit : |α₂ 0 - α₁ 0| < Real.pi / 2) (hper : h (2 * Real.pi) = h 0) :
    α₂ (2 * Real.pi) - α₂ 0 = α₁ (2 * Real.pi) - α₁ 0 := by
  have hb := sl2_polar_phase_diff_lt_pi_div_two h r₁ r₂ α₁ α₂ hα₁ hα₂ hr₁ hr₂ h00 h10 h01 h11
    hinit (2 * Real.pi)
  have hc (i j : Fin 2) := congrArg (fun M : SL(2, ℝ) ↦ M i j) hper
  have h1c := hc 0 0; rw [h00, h00] at h1c; have h1s := hc 1 0; rw [h10, h10] at h1s
  have h2s' := hc 0 1; rw [h01, h01] at h2s'; have h2c := hc 1 1; rw [h11, h11] at h2c
  have h2s : r₂ (2 * Real.pi) * Real.sin (α₂ (2 * Real.pi)) = r₂ 0 * Real.sin (α₂ 0) := by linarith
  have hr1 := sq_eq_of_polar_eq (hr₁ _) (hr₁ _) h1c h1s
  have hr2 := sq_eq_of_polar_eq (hr₂ _) (hr₂ _) h2c h2s
  have hcos : Real.cos ((α₂ (2 * Real.pi) - α₁ (2 * Real.pi)) - (α₂ 0 - α₁ 0)) = 1 := by
    rw [hr1] at h1c h1s; rw [hr2] at h2c h2s
    rw [Real.cos_sub, Real.cos_sub, Real.cos_sub, Real.sin_sub, Real.sin_sub,
      mul_left_cancel₀ (hr₁ 0).ne' h1c, mul_left_cancel₀ (hr₁ 0).ne' h1s,
      mul_left_cancel₀ (hr₂ 0).ne' h2c, mul_left_cancel₀ (hr₂ 0).ne' h2s]
    linear_combination (Real.cos (α₂ 0) ^ 2 + Real.sin (α₂ 0) ^ 2) *
      Real.cos_sq_add_sin_sq (α₁ 0) + Real.cos_sq_add_sin_sq (α₂ 0)
  have hsin : Real.sin (((α₂ (2 * Real.pi) - α₁ (2 * Real.pi)) - (α₂ 0 - α₁ 0)) / 2) = 0 := by
    have h2 := Real.cos_two_mul (((α₂ (2 * Real.pi) - α₁ (2 * Real.pi)) - (α₂ 0 - α₁ 0)) / 2)
    have h1 := Real.cos_sq_add_sin_sq
      (((α₂ (2 * Real.pi) - α₁ (2 * Real.pi)) - (α₂ 0 - α₁ 0)) / 2)
    rw [show 2 * (((α₂ (2 * Real.pi) - α₁ (2 * Real.pi)) - (α₂ 0 - α₁ 0)) / 2) =
      (α₂ (2 * Real.pi) - α₁ (2 * Real.pi)) - (α₂ 0 - α₁ 0) by ring, hcos] at h2
    nlinarith [sq_nonneg
      (Real.sin (((α₂ (2 * Real.pi) - α₁ (2 * Real.pi)) - (α₂ 0 - α₁ 0)) / 2))]
  obtain ⟨k, hk0⟩ := Real.sin_eq_zero_iff.mp hsin
  have hk : (k : ℝ) * (2 * Real.pi) = (α₂ (2 * Real.pi) - α₁ (2 * Real.pi)) - (α₂ 0 - α₁ 0) :=
    by linarith
  have hlt : |(α₂ (2 * Real.pi) - α₁ (2 * Real.pi)) - (α₂ 0 - α₁ 0)| < Real.pi := by
    have := abs_sub (α₂ (2 * Real.pi) - α₁ (2 * Real.pi)) (α₂ 0 - α₁ 0); linarith
  rw [← hk, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  have hk_int : |k| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1)
  have hk_bnd : -1 < k ∧ k < 1 := abs_lt.mp hk_int
  have hk0' : k = 0 := by omega
  rw [hk0', Int.cast_zero, zero_mul] at hk; linarith

/-! ### §A.6 Infinitesimal Stabilisers via Bilinears -/

theorem virasoroInf_add {v₁ v₂ : ℝ → ℝ} (hv₁ : ContDiff ℝ ∞ v₁) (hv₂ : ContDiff ℝ ∞ v₂)
    (L : ℝ → ℝ) (φ : ℝ) :
    virasoroInf (v₁ + v₂) L φ = virasoroInf v₁ L φ + virasoroInf v₂ L φ := by
  have hle : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hd3 : iteratedDeriv 3 (v₁ + v₂) φ = iteratedDeriv 3 v₁ φ + iteratedDeriv 3 v₂ φ := by
    simpa only [Pi.add_apply] using
      iteratedDeriv_add (hv₁.contDiffAt.of_le hle) (hv₂.contDiffAt.of_le hle)
  simp only [virasoroInf_apply, Pi.add_apply,
    deriv_add (hv₁.differentiable (by simp) φ) (hv₂.differentiable (by simp) φ), hd3]; ring

theorem virasoroInf_smul (c : ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (L : ℝ → ℝ) (φ : ℝ) :
    virasoroInf (fun x ↦ c * v x) L φ = c * virasoroInf v L φ := by
  have hd3 : iteratedDeriv 3 (fun x ↦ c * v x) φ = c * iteratedDeriv 3 v φ := by
    rw [show (fun x ↦ c * v x) = c • v from rfl, iteratedDeriv_const_smul_field]; rfl
  simp only [virasoroInf_apply, deriv_const_mul c (hv.differentiable (by simp) φ), hd3]; ring

theorem virasoroInf_mul_of_hill (L u w : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hL : ContDiff ℝ ∞ L) (hu_hill : ∀ φ, iteratedDeriv 2 u φ + L φ * u φ = 0)
    (hw_hill : ∀ φ, iteratedDeriv 2 w φ + L φ * w φ = 0) (φ : ℝ) :
    virasoroInf (u * w) L φ = 0 := by
  have hd1 : deriv (u * w) = fun x ↦ deriv u x * w x + u x * deriv w x := funext fun x ↦
    ((hasDerivAt_infty hu x).fun_mul (hasDerivAt_infty hw x)).deriv
  have hd2 : iteratedDeriv 2 (u * w) =
      fun x ↦ 2 * (deriv u x * deriv w x) - 2 * L x * u x * w x := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, (((hasDerivAt_deriv_infty hu x).fun_mul
      (hasDerivAt_infty hw x)).fun_add ((hasDerivAt_infty hu x).fun_mul
        (hasDerivAt_deriv_infty hw x))).deriv]
    linear_combination w x * hu_hill x + u x * hw_hill x
  have hd3 : iteratedDeriv 3 (u * w) φ =
      -2 * deriv L φ * u φ * w φ - 4 * L φ * (deriv u φ * w φ + u φ * deriv w φ) := by
    rw [iteratedDeriv_succ, hd2, ((((hasDerivAt_deriv_infty hu φ).fun_mul
      (hasDerivAt_deriv_infty hw φ)).const_mul 2).fun_sub ((((hasDerivAt_infty hL φ).const_mul
        2).fun_mul (hasDerivAt_infty hu φ)).fun_mul (hasDerivAt_infty hw φ))).deriv,
      show iteratedDeriv 2 u φ = -L φ * u φ by linarith [hu_hill φ],
      show iteratedDeriv 2 w φ = -L φ * w φ by linarith [hw_hill φ]]; ring
  rw [virasoroInf_apply, Pi.mul_apply, hd1, hd3]; ring

/-- Elliptic Kirillov bilinear $v^{\mathrm{ell}}(\varphi) = \frac{1}{2}(\psi_1^2 + \psi_2^2)$. -/
noncomputable def vElliptic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Ψ.ψ₁ φ ^ 2 + Ψ.ψ₂ φ ^ 2)

/-- Hyperbolic Kirillov bilinear $v^{\mathrm{hyp}}(\varphi) = \psi_1 \psi_2$. -/
noncomputable def vHyperbolic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) : ℝ := Ψ.ψ₁ φ * Ψ.ψ₂ φ

/-- Parabolic Kirillov bilinear $v^{\mathrm{par}}(\varphi) = \psi_1^2$. -/
noncomputable def vParabolic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) : ℝ := Ψ.ψ₁ φ ^ 2

theorem vElliptic_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    vElliptic Ψ = fun φ ↦ (1 / 2 : ℝ) * (Ψ.ψ₁ φ ^ 2 + Ψ.ψ₂ φ ^ 2) := by rfl

@[simp, grind =] theorem vElliptic_apply {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    vElliptic Ψ φ = (1 / 2 : ℝ) * (Ψ.ψ₁ φ ^ 2 + Ψ.ψ₂ φ ^ 2) := by rfl

theorem vHyperbolic_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    vHyperbolic Ψ = fun φ ↦ Ψ.ψ₁ φ * Ψ.ψ₂ φ := by rfl

@[simp, grind =] theorem vHyperbolic_apply {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    vHyperbolic Ψ φ = Ψ.ψ₁ φ * Ψ.ψ₂ φ := by rfl

theorem vParabolic_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    vParabolic Ψ = fun φ ↦ Ψ.ψ₁ φ ^ 2 := by rfl

@[simp, grind =] theorem vParabolic_apply {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    vParabolic Ψ φ = Ψ.ψ₁ φ ^ 2 := by rfl

theorem contDiff_vElliptic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) : ContDiff ℝ ∞ (vElliptic Ψ) :=
  contDiff_const.mul ((Ψ.contDiff_ψ₁.pow 2).add (Ψ.contDiff_ψ₂.pow 2))

theorem contDiff_vHyperbolic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) : ContDiff ℝ ∞ (vHyperbolic Ψ) :=
  Ψ.contDiff_ψ₁.mul Ψ.contDiff_ψ₂

theorem contDiff_vParabolic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) : ContDiff ℝ ∞ (vParabolic Ψ) :=
  Ψ.contDiff_ψ₁.pow 2

theorem virasoroInf_vElliptic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    virasoroInf (vElliptic Ψ) L φ = 0 := by
  have h1 := virasoroInf_mul_of_hill L Ψ.ψ₁ Ψ.ψ₁ Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₁
    Ψ.contDiff_potential Ψ.hill_ψ₁ Ψ.hill_ψ₁ φ
  have h2 := virasoroInf_mul_of_hill L Ψ.ψ₂ Ψ.ψ₂ Ψ.contDiff_ψ₂ Ψ.contDiff_ψ₂
    Ψ.contDiff_potential Ψ.hill_ψ₂ Ψ.hill_ψ₂ φ
  have hsq1 : ContDiff ℝ ∞ (Ψ.ψ₁ * Ψ.ψ₁) := Ψ.contDiff_ψ₁.mul Ψ.contDiff_ψ₁
  have hsq2 : ContDiff ℝ ∞ (Ψ.ψ₂ * Ψ.ψ₂) := Ψ.contDiff_ψ₂.mul Ψ.contDiff_ψ₂
  have hadd : virasoroInf (fun x ↦ (Ψ.ψ₁ * Ψ.ψ₁) x + (Ψ.ψ₂ * Ψ.ψ₂) x) L φ = 0 := by
    change virasoroInf (Ψ.ψ₁ * Ψ.ψ₁ + Ψ.ψ₂ * Ψ.ψ₂) L φ = 0
    rw [virasoroInf_add hsq1 hsq2 L φ, h1, h2, add_zero]
  have hsum : vElliptic Ψ = fun x ↦ (1 / 2 : ℝ) * ((Ψ.ψ₁ * Ψ.ψ₁) x + (Ψ.ψ₂ * Ψ.ψ₂) x) :=
    funext fun x ↦ by simp [vElliptic_apply, sq]
  rw [hsum, virasoroInf_smul (1 / 2) (hsq1.add hsq2) L φ, hadd, mul_zero]

theorem virasoroInf_vHyperbolic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    virasoroInf (vHyperbolic Ψ) L φ = 0 :=
  virasoroInf_mul_of_hill L Ψ.ψ₁ Ψ.ψ₂ Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂ Ψ.contDiff_potential
    Ψ.hill_ψ₁ Ψ.hill_ψ₂ φ

theorem virasoroInf_vParabolic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    virasoroInf (vParabolic Ψ) L φ = 0 := by
  rw [show vParabolic Ψ = Ψ.ψ₁ * Ψ.ψ₁ from funext fun x ↦ by simp [sq]]
  exact virasoroInf_mul_of_hill L Ψ.ψ₁ Ψ.ψ₁ Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₁ Ψ.contDiff_potential
    Ψ.hill_ψ₁ Ψ.hill_ψ₁ φ

theorem periodic_vElliptic_of_monodromy {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (α : ℝ)
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = ellipticModel α ∨
      Ψ.monodromyMatrix (2 * Real.pi) = -ellipticModel α) :
    Function.Periodic (vElliptic Ψ) (2 * Real.pi) := fun φ ↦ by
  have h1 := Ψ.ψ₁_add_period hper φ; have h2 := Ψ.ψ₂_add_period hper φ
  rcases hm with hm | hm <;> simp only [hm, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
    ellipticModel_apply_zero_zero, ellipticModel_apply_zero_one, ellipticModel_apply_one_zero,
    ellipticModel_apply_one_one] at h1 h2 <;> simp only [vElliptic_apply, h1, h2] <;>
    linear_combination (1 / 2 : ℝ) * (Ψ.ψ₁ φ ^ 2 + Ψ.ψ₂ φ ^ 2) *
      Real.cos_sq_add_sin_sq (Real.pi * α)

theorem periodic_vHyperbolic_of_monodromy {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (ℓ : ℝ)
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = hyperbolicModel ℓ ∨
      Ψ.monodromyMatrix (2 * Real.pi) = -hyperbolicModel ℓ) :
    Function.Periodic (vHyperbolic Ψ) (2 * Real.pi) := fun φ ↦ by
  have h1 := Ψ.ψ₁_add_period hper φ; have h2 := Ψ.ψ₂_add_period hper φ
  have hexp : Real.exp (-(Real.pi * ℓ)) * Real.exp (Real.pi * ℓ) = 1 := by
    rw [← Real.exp_add]; simp
  rcases hm with hm | hm <;> simp only [hm, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
    hyperbolicModel_apply_zero_zero, hyperbolicModel_apply_zero_one,
    hyperbolicModel_apply_one_zero, hyperbolicModel_apply_one_one, zero_mul, add_zero,
    zero_add] at h1 h2 <;> simp only [vHyperbolic_apply, h1, h2] <;>
    linear_combination (Ψ.ψ₁ φ * Ψ.ψ₂ φ) * hexp

theorem periodic_vParabolic_of_monodromy {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (t : ℝ)
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = parabolicLowerModel t ∨
      Ψ.monodromyMatrix (2 * Real.pi) = -parabolicLowerModel t) :
    Function.Periodic (vParabolic Ψ) (2 * Real.pi) := fun φ ↦ by
  have h1 := Ψ.ψ₁_add_period hper φ
  rcases hm with hm | hm <;> simp only [hm, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
    parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one, neg_zero, zero_mul,
    add_zero] at h1 <;> simp [vParabolic_apply, h1]

theorem hasDerivAt_hillPrepotentialReal_add_mul {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (v : ℝ → ℝ)
    {φ : ℝ} (hψ₁ : Ψ.ψ₁ φ ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ hillPrepotentialReal Ψ (φ + ε * v φ)) (v φ / Ψ.ψ₁ φ ^ 2) 0 := by
  have hF : HasDerivAt (hillPrepotentialReal Ψ) (1 / Ψ.ψ₁ φ ^ 2) φ := by
    rw [show hillPrepotentialReal Ψ = fun x ↦ Ψ.ψ₂ x / Ψ.ψ₁ x from
      funext (hillPrepotentialReal_def Ψ)]
    exact (((hasDerivAt_infty Ψ.contDiff_ψ₂ φ).fun_div (hasDerivAt_infty Ψ.contDiff_ψ₁ φ)
      hψ₁)).congr_deriv (by linear_combination (Ψ.wronskian_eq_one φ) / Ψ.ψ₁ φ ^ 2)
  have harg : HasDerivAt (fun ε : ℝ ↦ φ + ε * v φ) (v φ) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) φ).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (v φ))
  have hF0 : HasDerivAt (hillPrepotentialReal Ψ) (1 / Ψ.ψ₁ φ ^ 2) (φ + 0 * v φ) := by
    simpa using hF
  exact (hF0.comp 0 harg).congr_deriv (by ring)

theorem hasDerivAt_hillPrepotentialReal_add_vElliptic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    {φ : ℝ} (hψ₁ : Ψ.ψ₁ φ ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ hillPrepotentialReal Ψ (φ + ε * vElliptic Ψ φ))
      ((1 / 2 : ℝ) * (1 + hillPrepotentialReal Ψ φ ^ 2)) 0 := by
  refine (hasDerivAt_hillPrepotentialReal_add_mul Ψ (vElliptic Ψ) hψ₁).congr_deriv ?_
  rw [vElliptic_apply, hillPrepotentialReal_def]; field_simp [hψ₁]

theorem hasDerivAt_hillPrepotentialReal_add_vHyperbolic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    {φ : ℝ} (hψ₁ : Ψ.ψ₁ φ ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ hillPrepotentialReal Ψ (φ + ε * vHyperbolic Ψ φ))
      (hillPrepotentialReal Ψ φ) 0 := by
  refine (hasDerivAt_hillPrepotentialReal_add_mul Ψ (vHyperbolic Ψ) hψ₁).congr_deriv ?_
  rw [vHyperbolic_apply, hillPrepotentialReal_def]; field_simp [hψ₁]

theorem hasDerivAt_hillPrepotentialReal_add_vParabolic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    {φ : ℝ} (hψ₁ : Ψ.ψ₁ φ ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ hillPrepotentialReal Ψ (φ + ε * vParabolic Ψ φ)) 1 0 := by
  refine (hasDerivAt_hillPrepotentialReal_add_mul Ψ (vParabolic Ψ) hψ₁).congr_deriv ?_
  rw [vParabolic_apply]; field_simp [hψ₁]

/-! ### §A.7 Virasoro Coadjoint Orbit Representatives, Table A.1, and Errata -/

private lemma strictMono_hillPrepotentialReal_of_ne_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hψ₁ : ∀ φ : ℝ, Ψ.ψ₁ φ ≠ 0) : StrictMono (hillPrepotentialReal Ψ) :=
  strictMono_of_deriv_pos fun φ ↦
    (deriv_hillPrepotentialReal_priv Ψ (hψ₁ φ)).symm ▸ div_pos one_pos (sq_pos_of_ne_zero (hψ₁ φ))

private lemma exists_zero_of_shift_neg {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (h1 : Ψ.ψ₁ (2 * Real.pi) = -Ψ.ψ₁ 0) : ¬ ∀ φ : ℝ, Ψ.ψ₁ φ ≠ 0 := fun hψ₁ ↦ by
  have h0 : (0 : ℝ) ∈ Set.uIcc (Ψ.ψ₁ 0) (Ψ.ψ₁ (2 * Real.pi)) := by
    rcases lt_or_gt_of_ne (hψ₁ 0) with hx | hx
    exacts [mem_uIcc_of_le hx.le (by linarith), mem_uIcc_of_ge (by linarith) hx.le]
  exact hψ₁ _ (intermediate_value_uIcc Ψ.contDiff_ψ₁.continuous.continuousOn
    (a := 0) (b := 2 * Real.pi) h0).choose_spec.2

theorem no_zero_winding_monodromy_one {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi))
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = 1 ∨ Ψ.monodromyMatrix (2 * Real.pi) = -1) :
    ¬ ∀ φ : ℝ, Ψ.ψ₁ φ ≠ 0 := by
  rcases hm with hm | hm
  · intro hψ₁
    have h1 : Ψ.ψ₁ (2 * Real.pi) = Ψ.ψ₁ 0 := by simpa [hm] using Ψ.ψ₁_add_period hper 0
    have h2 : Ψ.ψ₂ (2 * Real.pi) = Ψ.ψ₂ 0 := by simpa [hm] using Ψ.ψ₂_add_period hper 0
    exact (strictMono_hillPrepotentialReal_of_ne_zero Ψ hψ₁ Real.two_pi_pos).ne'
      (by simp [hillPrepotentialReal_def, h1, h2])
  · exact exists_zero_of_shift_neg Ψ (by simpa [hm] using Ψ.ψ₁_add_period hper 0)

theorem no_zero_winding_monodromy_parabolic_neg {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) {t : ℝ} (ht : 0 < t)
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = parabolicLowerModel (-t) ∨
      Ψ.monodromyMatrix (2 * Real.pi) = -parabolicLowerModel (-t)) :
    ¬ ∀ φ : ℝ, Ψ.ψ₁ φ ≠ 0 := by
  rcases hm with hm | hm
  · intro hψ₁; have hsm := strictMono_hillPrepotentialReal_of_ne_zero Ψ hψ₁
    have h1 : Ψ.ψ₁ (2 * Real.pi) = Ψ.ψ₁ 0 := by simpa [hm] using Ψ.ψ₁_add_period hper 0
    have h2 : Ψ.ψ₂ (2 * Real.pi) = -t * Ψ.ψ₁ 0 + Ψ.ψ₂ 0 := by
      simpa [hm] using Ψ.ψ₂_add_period hper 0
    have hdiff : hillPrepotentialReal Ψ (2 * Real.pi) = hillPrepotentialReal Ψ 0 - t := by
      rw [hillPrepotentialReal_def, hillPrepotentialReal_def, h1, h2]; field_simp [hψ₁ 0]; ring
    linarith [hsm Real.two_pi_pos]
  · exact exists_zero_of_shift_neg Ψ (by simpa [hm] using Ψ.ψ₁_add_period hper 0)

theorem no_zero_winding_monodromy_isConj_parabolic_neg {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi))
    (hm : IsConj (Ψ.monodromyMatrix (2 * Real.pi)) (parabolicLowerModel (-1)) ∨
      IsConj (Ψ.monodromyMatrix (2 * Real.pi)) (-parabolicLowerModel (-1))) :
    ¬ ∀ φ : ℝ, Ψ.ψ₁ φ ≠ 0 := by
  intro hψ₁; let M := Ψ.monodromyMatrix (2 * Real.pi); let F := hillPrepotentialReal Ψ
  let a := M 1 1; let b := M 1 0; let c := M 0 1; let d := M 0 0
  have hdet : a * d - b * c = 1 := by
    have hd := Matrix.SpecialLinearGroup.det_coe M; rw [Matrix.det_fin_two] at hd
    linear_combination hd
  have hpos (φ : ℝ) : 0 < c * F φ + d := by
    have hsame : 0 < Ψ.ψ₁ (φ + 2 * Real.pi) * Ψ.ψ₁ φ := Classical.byContradiction fun hle ↦ by
      rw [not_lt] at hle
      have hxy : (0 : ℝ) ∈ Set.uIcc (Ψ.ψ₁ (φ + 2 * Real.pi)) (Ψ.ψ₁ φ) := by
        rcases lt_or_gt_of_ne (hψ₁ (φ + 2 * Real.pi)) with hx | hx
        exacts [mem_uIcc_of_le hx.le (by nlinarith), mem_uIcc_of_ge (by nlinarith) hx.le]
      exact hψ₁ _ (intermediate_value_uIcc Ψ.contDiff_ψ₁.continuous.continuousOn
        (a := φ + 2 * Real.pi) (b := φ) hxy).choose_spec.2
    have hq : Ψ.ψ₁ (φ + 2 * Real.pi) / Ψ.ψ₁ φ = c * F φ + d := by
      rw [Ψ.ψ₁_add_period hper φ, show F φ = Ψ.ψ₂ φ / Ψ.ψ₁ φ from hillPrepotentialReal_def Ψ φ]
      change (d * Ψ.ψ₁ φ + c * Ψ.ψ₂ φ) / Ψ.ψ₁ φ = _; field_simp [hψ₁ φ]; ring
    rw [← hq, show Ψ.ψ₁ (φ + 2 * Real.pi) / Ψ.ψ₁ φ =
      (Ψ.ψ₁ (φ + 2 * Real.pi) * Ψ.ψ₁ φ) / Ψ.ψ₁ φ ^ 2 by field_simp [hψ₁ φ]]
    exact div_pos hsame (sq_pos_of_ne_zero (hψ₁ φ))
  have hF0 : F (2 * Real.pi) = (a * F 0 + b) / (c * F 0 + d) := by
    have hp := Ψ.ψ₁_add_period hper 0; have hq := Ψ.ψ₂_add_period hper 0; rw [zero_add] at hp hq
    have hden' : d * Ψ.ψ₁ 0 + c * Ψ.ψ₂ 0 ≠ 0 := fun hz ↦ (hpos 0).ne' <| by
      rw [show F 0 = Ψ.ψ₂ 0 / Ψ.ψ₁ 0 from hillPrepotentialReal_def Ψ 0]
      field_simp [hψ₁ 0]; linear_combination hz
    dsimp [F]; rw [hillPrepotentialReal_def, hillPrepotentialReal_def, hp, hq]
    change (b * Ψ.ψ₁ 0 + a * Ψ.ψ₂ 0) / (d * Ψ.ψ₁ 0 + c * Ψ.ψ₂ 0) =
      (a * (Ψ.ψ₂ 0 / Ψ.ψ₁ 0) + b) / (c * (Ψ.ψ₂ 0 / Ψ.ψ₁ 0) + d)
    field_simp [hψ₁ 0, (hpos 0).ne', hden']; ring
  have hsm := strictMono_hillPrepotentialReal_of_ne_zero Ψ hψ₁
  rcases hm with hconj | hconj
  · obtain ⟨S, hS⟩ := isConj_iff.mp hconj.symm
    have hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = (S : Matrix (Fin 2) (Fin 2) ℝ) *
        (parabolicLowerModel (-1) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((S⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hS]
    have hdetS : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact Matrix.SpecialLinearGroup.det_coe S
    have e00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) hM
    have e01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) hM
    have e10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 1 0) hM
    have e11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 1 1) hM
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2_coe_inv, Matrix.of_apply,
      parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one,
      parabolicLowerModel_apply_one_zero, parabolicLowerModel_apply_one_one] at e00 e01 e10 e11
    have hle : F (2 * Real.pi) ≤ F 0 := by
      rw [hF0, div_le_iff₀ (hpos 0),
        show a = 1 + S 0 1 * S 1 1 by dsimp [a]; linear_combination e11 + hdetS,
        show b = -(S 1 1 ^ 2) by dsimp [b]; linear_combination e10,
        show c = S 0 1 ^ 2 by dsimp [c]; linear_combination e01,
        show d = 1 - S 0 1 * S 1 1 by dsimp [d]; linear_combination e00 + hdetS]
      have hsq : 0 ≤ (S 0 1 * F 0 - S 1 1) ^ 2 := sq_nonneg _
      linarith
    linarith [hsm Real.two_pi_pos]
  · have htr : d + a = -2 := by
      obtain ⟨S, hS⟩ := isConj_iff.mp hconj.symm
      have htrM : (M : Matrix (Fin 2) (Fin 2) ℝ).trace =
          ((-parabolicLowerModel (-1) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
        dsimp [M]; rw [← hS, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.SpecialLinearGroup.coe_neg]
      have htr2 : (M : Matrix (Fin 2) (Fin 2) ℝ).trace = d + a := by
        simp [Matrix.trace_fin_two, a, d]
      rw [← htr2, htrM]; simp [Matrix.trace_fin_two]; norm_num
    have hneg : c * F (2 * Real.pi) + d < 0 := by
      have hnum : c * (a * F 0 + b) + d * (c * F 0 + d) = -2 * (c * F 0 + d) - 1 := by
        linear_combination (c * F 0 + d) * htr - hdet
      rw [hF0, show c * ((a * F 0 + b) / (c * F 0 + d)) + d =
          (c * (a * F 0 + b) + d * (c * F 0 + d)) / (c * F 0 + d) by
          field_simp [(hpos 0).ne'], hnum]
      exact div_neg_of_neg_of_pos (by linarith [hpos 0]) (hpos 0)
    linarith [hpos (2 * Real.pi)]

private lemma monodromyMatrix_hillBasisCast {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂)
    (Ψ : ODE.HillBasis L₁) (T : ℝ) :
    (hillBasisCast hL Ψ).monodromyMatrix T = Ψ.monodromyMatrix T := by
  have hw (x : ℝ) : ODE.wronskianMatrix (hillBasisCast hL Ψ) x = ODE.wronskianMatrix Ψ x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ODE.wronskianMatrix_zero_zero,
      ODE.wronskianMatrix_zero_one, ODE.wronskianMatrix_one_zero, ODE.wronskianMatrix_one_one,
      hillBasisCast]
  simp only [ODE.HillBasis.monodromyMatrix_def, hw]

private noncomputable def trigHillBasis (c : ℝ) (hc : 0 < c) : ODE.HillBasis (fun _ ↦ c ^ 2) where
  ψ₁ φ := Real.cos (c * φ) / Real.sqrt c; ψ₂ φ := Real.sin (c * φ) / Real.sqrt c
  contDiff_ψ₁ := (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _
  contDiff_ψ₂ := (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
  hill_ψ₁ φ := by rw [iter2_eq (fun x ↦ (hasDerivAt_cos_mul_c c x).div_const _)
    (fun x ↦ ((hasDerivAt_sin_mul_c c x).const_mul (-c)).div_const _) φ]; ring
  hill_ψ₂ φ := by rw [iter2_eq (fun x ↦ (hasDerivAt_sin_mul_c c x).div_const _)
    (fun x ↦ ((hasDerivAt_cos_mul_c c x).const_mul c).div_const _) φ]; ring
  wronskian_eq_one φ := by
    rw [((hasDerivAt_cos_mul_c c φ).div_const _).deriv,
      ((hasDerivAt_sin_mul_c c φ).div_const _).deriv, div_mul_div_comm, div_mul_div_comm,
      Real.mul_self_sqrt hc.le, ← sub_div, div_eq_one_iff_eq hc.ne']
    linear_combination c * Real.cos_sq_add_sin_sq (c * φ)

private lemma monodromyMatrix_trigHillBasis (c : ℝ) (hc : 0 < c) :
    (trigHillBasis c hc).monodromyMatrix (2 * Real.pi) = ellipticModel (2 * c) := by
  refine monodromyMatrix_eq_of_shift (trigHillBasis c hc) (fun _ ↦ rfl) _
    (fun φ ↦ ?_) (fun φ ↦ ?_) <;> simp only [trigHillBasis, ellipticModel_apply_zero_zero,
      ellipticModel_apply_zero_one, ellipticModel_apply_one_zero, ellipticModel_apply_one_one]
  · rw [mul_add, Real.cos_add, show c * (2 * Real.pi) = Real.pi * (2 * c) by ring]; ring
  · rw [mul_add, Real.sin_add, show c * (2 * Real.pi) = Real.pi * (2 * c) by ring]; ring

/-- Degenerate Hill basis $(0, n)$ ($n \ge 1$) for $L_{0, n} = n^2 / 4$. -/
noncomputable def degBasis (n : ℕ) (hn : 1 ≤ n) : ODE.HillBasis (fun _ ↦ (n : ℝ) ^ 2 / 4) :=
  hillBasisCast (funext fun _ ↦ by ring) (trigHillBasis ((n : ℝ) / 2) (by positivity))

@[simp] theorem degBasis_ψ₁ (n : ℕ) (hn : 1 ≤ n) (φ : ℝ) :
    (degBasis n hn).ψ₁ φ = Real.cos ((n : ℝ) / 2 * φ) / Real.sqrt ((n : ℝ) / 2) := by rfl

@[simp] theorem degBasis_ψ₂ (n : ℕ) (hn : 1 ≤ n) (φ : ℝ) :
    (degBasis n hn).ψ₂ φ = Real.sin ((n : ℝ) / 2 * φ) / Real.sqrt ((n : ℝ) / 2) := by rfl

theorem monodromyMatrix_degBasis (n : ℕ) (hn : 1 ≤ n) :
    (degBasis n hn).monodromyMatrix (2 * Real.pi) = (-1 : SL(2, ℝ)) ^ n := by
  rw [degBasis, monodromyMatrix_hillBasisCast, monodromyMatrix_trigHillBasis,
    show 2 * ((n : ℝ) / 2) = (n : ℝ) by ring, Matrix.SpecialLinearGroup.ellipticModel_natCast]

theorem vElliptic_degBasis (n : ℕ) (hn : 1 ≤ n) (φ : ℝ) :
    vElliptic (degBasis n hn) φ = 1 / n := by
  simp only [vElliptic_apply, degBasis_ψ₁, degBasis_ψ₂, div_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)]
  linear_combination Real.cos_sq_add_sin_sq ((n : ℝ) / 2 * φ) / (n : ℝ)

theorem virasoroInf_degBasis_one (n : ℕ) (φ : ℝ) :
    virasoroInf (fun _ ↦ 1) (fun _ ↦ (n : ℝ) ^ 2 / 4) φ = 0 := by
  simp [virasoroInf_apply, iteratedDeriv_const]

theorem virasoroInf_degBasis_cos (n : ℕ) (φ : ℝ) :
    virasoroInf (fun x ↦ Real.cos ((n : ℝ) * x)) (fun _ ↦ (n : ℝ) ^ 2 / 4) φ = 0 := by
  have h2 : iteratedDeriv 2 (fun x ↦ Real.cos ((n : ℝ) * x)) =
      fun x ↦ -((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x) := funext fun x ↦ by
    rw [iter2_eq (hasDerivAt_cos_mul_c _) (fun t ↦ (hasDerivAt_sin_mul_c _ t).const_mul _) x]
    ring
  rw [virasoroInf_apply, (hasDerivAt_cos_mul_c (n : ℝ) φ).deriv, deriv_const,
    iteratedDeriv_succ, h2, ((hasDerivAt_cos_mul_c (n : ℝ) φ).const_mul (-((n : ℝ) ^ 2))).deriv]
  ring

theorem virasoroInf_degBasis_sin (n : ℕ) (φ : ℝ) :
    virasoroInf (fun x ↦ Real.sin ((n : ℝ) * x)) (fun _ ↦ (n : ℝ) ^ 2 / 4) φ = 0 := by
  have h2 : iteratedDeriv 2 (fun x ↦ Real.sin ((n : ℝ) * x)) =
      fun x ↦ -((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x) := funext fun x ↦ by
    rw [iter2_eq (hasDerivAt_sin_mul_c _) (fun t ↦ (hasDerivAt_cos_mul_c _ t).const_mul _) x]
    ring
  rw [virasoroInf_apply, (hasDerivAt_sin_mul_c (n : ℝ) φ).deriv, deriv_const,
    iteratedDeriv_succ, h2, ((hasDerivAt_sin_mul_c (n : ℝ) φ).const_mul (-((n : ℝ) ^ 2))).deriv]
  ring

/-- Elliptic Hill basis $(\alpha, n_0)$ for $L_{\alpha, n_0} = (\alpha + n_0)^2 / 4$. -/
noncomputable def ellBasis (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀) :
    ODE.HillBasis (fun _ ↦ (α + n₀) ^ 2 / 4) :=
  hillBasisCast (funext fun _ ↦ by ring) (trigHillBasis ((α + n₀) / 2) (by positivity))

@[simp] theorem ellBasis_ψ₁ (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀) (φ : ℝ) :
    (ellBasis α n₀ hc).ψ₁ φ = Real.cos ((α + n₀) / 2 * φ) / Real.sqrt ((α + n₀) / 2) := by rfl

@[simp] theorem ellBasis_ψ₂ (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀) (φ : ℝ) :
    (ellBasis α n₀ hc).ψ₂ φ = Real.sin ((α + n₀) / 2 * φ) / Real.sqrt ((α + n₀) / 2) := by rfl

theorem monodromyMatrix_ellBasis (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀) :
    (ellBasis α n₀ hc).monodromyMatrix (2 * Real.pi) =
      (-1 : SL(2, ℝ)) ^ n₀ * ellipticModel α := by
  rw [ellBasis, monodromyMatrix_hillBasisCast, monodromyMatrix_trigHillBasis,
    show 2 * ((α + n₀) / 2) = α + n₀ by ring,
    Matrix.SpecialLinearGroup.ellipticModel_add_natCast]

theorem vElliptic_ellBasis (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀) (φ : ℝ) :
    vElliptic (ellBasis α n₀ hc) φ = 1 / (α + n₀) := by
  simp only [vElliptic_apply, ellBasis_ψ₁, ellBasis_ψ₂, div_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (α + n₀) / 2)]
  rw [← add_div, Real.cos_sq_add_sin_sq]; field_simp [hc.ne']

/-- Standard hyperbolic Hill basis $(\ell, 0)$ for $L_{\ell, 0} = -\ell^2 / 4$. -/
noncomputable def hypStdBasis (ℓ : ℝ) (hℓ : 0 < ℓ) : ODE.HillBasis (fun _ ↦ -(ℓ ^ 2 / 4)) where
  ψ₁ φ := Real.exp (-(ℓ / 2 * φ)) / Real.sqrt ℓ; ψ₂ φ := Real.exp (ℓ / 2 * φ) / Real.sqrt ℓ
  contDiff_ψ₁ := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg).div_const _
  contDiff_ψ₂ := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div_const _
  hill_ψ₁ φ := by rw [iter2_eq (fun x ↦ (hasDerivAt_exp_neg_mul_c (ℓ / 2) x).div_const _)
    (fun x ↦ ((hasDerivAt_exp_neg_mul_c (ℓ / 2) x).const_mul (-(ℓ / 2))).div_const _) φ]; ring
  hill_ψ₂ φ := by rw [iter2_eq (fun x ↦ (hasDerivAt_exp_mul_c (ℓ / 2) x).div_const _)
    (fun x ↦ ((hasDerivAt_exp_mul_c (ℓ / 2) x).const_mul (ℓ / 2)).div_const _) φ]; ring
  wronskian_eq_one φ := by
    rw [((hasDerivAt_exp_neg_mul_c (ℓ / 2) φ).div_const _).deriv,
      ((hasDerivAt_exp_mul_c (ℓ / 2) φ).div_const _).deriv, div_mul_div_comm, div_mul_div_comm,
      Real.mul_self_sqrt hℓ.le, ← sub_div, div_eq_one_iff_eq hℓ.ne']
    have hexp : Real.exp (-(ℓ / 2 * φ)) * Real.exp (ℓ / 2 * φ) = 1 := by rw [← Real.exp_add]; simp
    linear_combination ℓ * hexp

@[simp] theorem hypStdBasis_ψ₁ (ℓ : ℝ) (hℓ : 0 < ℓ) (φ : ℝ) :
    (hypStdBasis ℓ hℓ).ψ₁ φ = Real.exp (-(ℓ / 2 * φ)) / Real.sqrt ℓ := by rfl

@[simp] theorem hypStdBasis_ψ₂ (ℓ : ℝ) (hℓ : 0 < ℓ) (φ : ℝ) :
    (hypStdBasis ℓ hℓ).ψ₂ φ = Real.exp (ℓ / 2 * φ) / Real.sqrt ℓ := by rfl

theorem monodromyMatrix_hypStdBasis (ℓ : ℝ) (hℓ : 0 < ℓ) :
    (hypStdBasis ℓ hℓ).monodromyMatrix (2 * Real.pi) = hyperbolicModel ℓ := by
  refine monodromyMatrix_eq_of_shift (hypStdBasis ℓ hℓ) (fun _ ↦ rfl) _
    (fun φ ↦ ?_) (fun φ ↦ ?_) <;> simp only [hypStdBasis_ψ₁, hypStdBasis_ψ₂,
      hyperbolicModel_apply_zero_zero, hyperbolicModel_apply_zero_one,
      hyperbolicModel_apply_one_zero, hyperbolicModel_apply_one_one, zero_mul, add_zero, zero_add]
  · rw [show -(ℓ / 2 * (φ + 2 * Real.pi)) = -(ℓ / 2 * φ) + -(Real.pi * ℓ) by ring, Real.exp_add]
    ring
  · rw [show ℓ / 2 * (φ + 2 * Real.pi) = ℓ / 2 * φ + Real.pi * ℓ by ring, Real.exp_add]; ring

theorem vHyperbolic_hypStdBasis (ℓ : ℝ) (hℓ : 0 < ℓ) (φ : ℝ) :
    vHyperbolic (hypStdBasis ℓ hℓ) φ = 1 / ℓ := by
  simp only [vHyperbolic_apply, hypStdBasis_ψ₁, hypStdBasis_ψ₂, div_mul_div_comm]
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← sq, Real.sq_sqrt hℓ.le]

/-- Standard parabolic Hill basis $(+, 0)$ for $L_{+, 0} = 0$. -/
noncomputable def parStdBasis : ODE.HillBasis (fun _ ↦ 0) where
  ψ₁ _ := Real.sqrt (2 * Real.pi); ψ₂ φ := φ / Real.sqrt (2 * Real.pi)
  contDiff_ψ₁ := contDiff_const; contDiff_ψ₂ := contDiff_id.div_const _
  hill_ψ₁ _ := by simp [iteratedDeriv_const]
  hill_ψ₂ φ := by
    rw [iter2_eq (fun x ↦ (hasDerivAt_id' x).div_const _)
      (fun x ↦ hasDerivAt_const x (1 / Real.sqrt (2 * Real.pi))) φ]; simp
  wronskian_eq_one φ := by
    rw [deriv_const, ((hasDerivAt_id' φ).div_const _).deriv, zero_mul, sub_zero,
      mul_one_div_cancel (Real.sqrt_ne_zero'.mpr Real.two_pi_pos)]

@[simp] theorem parStdBasis_ψ₁ (φ : ℝ) : parStdBasis.ψ₁ φ = Real.sqrt (2 * Real.pi) := by rfl

@[simp] theorem parStdBasis_ψ₂ (φ : ℝ) : parStdBasis.ψ₂ φ = φ / Real.sqrt (2 * Real.pi) := by rfl

theorem monodromyMatrix_parStdBasis :
    parStdBasis.monodromyMatrix (2 * Real.pi) = parabolicLowerModel 1 := by
  refine monodromyMatrix_eq_of_shift parStdBasis (fun _ ↦ rfl) _ (fun _ ↦ by simp) fun φ ↦ ?_
  simp only [parStdBasis_ψ₁, parStdBasis_ψ₂, parabolicLowerModel_apply_one_zero,
    parabolicLowerModel_apply_one_one, one_mul]
  field_simp [Real.sqrt_ne_zero'.mpr Real.two_pi_pos]; rw [Real.sq_sqrt Real.two_pi_pos.le]; ring

theorem hillPrepotentialReal_parStdBasis (φ : ℝ) :
    hillPrepotentialReal parStdBasis φ = φ / (2 * Real.pi) := by
  rw [hillPrepotentialReal_def, parStdBasis_ψ₁, parStdBasis_ψ₂, div_div,
    Real.mul_self_sqrt Real.two_pi_pos.le]

theorem vParabolic_parStdBasis (φ : ℝ) : vParabolic parStdBasis φ = 2 * Real.pi := by
  rw [vParabolic_apply, parStdBasis_ψ₁, Real.sq_sqrt Real.two_pi_pos.le]


end Papers.arxiv_2410_01302
