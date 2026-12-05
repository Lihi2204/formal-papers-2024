module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğul Esen, Ayten Gezici, Hasan Gümral,
   "Discrete Dynamics on Locally Conformal Framework", arXiv:2403.00312 (v1),
   https://arxiv.org/abs/2403.00312. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_00312/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Cotangent.Liouville
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Classical Discrete Lagrangian and Discrete Hamiltonian Dynamics

Classical discrete variational and symplectic mechanics on real normed spaces:
1. Discrete action sum, fixed-endpoint discrete Hamilton's principle, and discrete Euler–Lagrange
   equations.
2. Right and left discrete Legendre transformations $\mathbb{F}^\pm L^d : E \times E \to E \times
   E^*$, single-node momentum matching, and $C^\infty$ smoothness.
3. Discrete Poincaré–Cartan one-forms $\theta^\pm$, exactness identity $\theta^+ - \theta^- =
   dL^d$, coinciding exterior derivatives $\omega^d = -d\theta^+ = -d\theta^-$, pullback of the
   canonical cotangent symplectic form, mixed-Hessian formula, regularity, symplecticity, and local
   diffeomorphism criteria.
4. Right and left discrete Hamiltonians $H^{d\pm}$, Fréchet derivatives, right and left discrete
   Hamilton's equations (normed-space pairing and coordinate vector forms), and a joint
   non-vacuity witness on the free-particle discrete Lagrangian.

Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_00312

open VariationalIntegrator TauCeti
open scoped ContDiff Manifold

/-! ### 1. Discrete Euler–Lagrange Equations and Variational Principle -/

section DiscreteEulerLagrange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stationarity of the discrete action sum $S^d([q]) = \sum_{\kappa=0}^{N-1} L^d(q_\kappa,
q_{\kappa+1})$ under fixed-endpoint variations is equivalent to `IsDiscreteEulerLagrange Ld q`. -/
theorem discreteEulerLagrange_iff_stationary_action {Ld : E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    IsDiscreteEulerLagrange Ld q ↔
      ∀ δq : Fin (N + 1) → E, IsFixedEndpointVariation δq →
        HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i)) 0 0 :=
  (isStationary_discreteActionSum_iff_isDiscreteEulerLagrange hLd).symm

/-- Interior-index characterization of `IsDiscreteEulerLagrange`:
$D_2 L^d(q_{\kappa-1}, q_\kappa) + D_1 L^d(q_\kappa, q_{\kappa+1}) = 0$ for $1 \le \kappa < N$. -/
theorem isDiscreteEulerLagrange_iff_interior_index (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) :
    IsDiscreteEulerLagrange Ld q ↔
      ∀ (κ : Fin (N + 1)) (hκ₀ : 1 ≤ κ.1) (hκN : κ.1 < N),
        fderiv ℝ (fun y ↦ Ld (q ⟨κ.1 - 1, by omega⟩) y) (q κ) +
          fderiv ℝ (fun x ↦ Ld x (q ⟨κ.1 + 1, by omega⟩)) (q κ) = 0 := by
  rw [isDiscreteEulerLagrange_iff]; refine ⟨fun h κ hκ₀ hκN ↦ ?_, fun h j hj ↦ ?_⟩
  · let j : Fin N := ⟨κ.1 - 1, by omega⟩
    have h₁ : (⟨κ.1 - 1, by omega⟩ : Fin (N + 1)) = j.castSucc := by ext; dsimp [j]
    have h₂ : κ = j.succ := by ext; dsimp [j]; omega
    have hj2 : j.1 + 2 < N + 1 := by dsimp [j]; omega
    have h₃ : (⟨κ.1 + 1, by omega⟩ : Fin (N + 1)) = ⟨j.1 + 2, hj2⟩ := by
      ext; dsimp [j]; omega
    have hg := h j (by dsimp [j]; omega); rwa [← h₁, ← h₃, ← h₂] at hg
  · have hjs : j.succ.1 = j.1 + 1 := Fin.val_succ j
    have h₁ : (⟨j.succ.1 - 1, by omega⟩ : Fin (N + 1)) = j.castSucc := by ext; simp
    have h₃ : (⟨j.1 + 2, by omega⟩ : Fin (N + 1)) = ⟨j.succ.1 + 1, by omega⟩ := by ext; simp
    have hg := h j.succ (by simp) (by simpa using hj); rwa [h₁, ← h₃] at hg

/-- Stationarity of `discreteActionSum` under fixed-endpoint variations is equivalent to the
interior-index discrete Euler–Lagrange equations for $1 \le \kappa < N$. -/
theorem isStationary_discreteActionSum_iff_interior_index {Ld : E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → E, IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i)) 0 0) ↔
      ∀ (κ : Fin (N + 1)) (hκ₀ : 1 ≤ κ.1) (hκN : κ.1 < N),
        fderiv ℝ (fun y ↦ Ld (q ⟨κ.1 - 1, by omega⟩) y) (q κ) +
          fderiv ℝ (fun x ↦ Ld x (q ⟨κ.1 + 1, by omega⟩)) (q κ) = 0 :=
  (isStationary_discreteActionSum_iff_isDiscreteEulerLagrange hLd).trans
    (isDiscreteEulerLagrange_iff_interior_index Ld q)

end DiscreteEulerLagrange

/-! ### 2. Discrete Legendre Transformations and Global Momenta -/

section DiscreteLegendre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right discrete Legendre transformation $\mathbb{F}^+ L^d(q_0, q_1) = (q_1, D_2 L^d(q_0, q_1))$.
-/
noncomputable def discreteLegendrePlus (Ld : E → E → ℝ) (x : E × E) : E × StrongDual ℝ E :=
  (x.2, discreteMomentumPlus Ld x.1 x.2)
theorem discreteLegendrePlus_def (Ld : E → E → ℝ) :
    discreteLegendrePlus Ld = fun x : E × E ↦ (x.2, discreteMomentumPlus Ld x.1 x.2) := by rfl
@[simp, grind =] theorem discreteLegendrePlus_apply (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteLegendrePlus Ld (q₀, q₁) = (q₁, discreteMomentumPlus Ld q₀ q₁) := by rfl
@[simp, grind =] theorem discreteLegendrePlus_fst (Ld : E → E → ℝ) (x : E × E) :
    (discreteLegendrePlus Ld x).1 = x.2 := by rfl
@[simp, grind =] theorem discreteLegendrePlus_snd (Ld : E → E → ℝ) (x : E × E) :
    (discreteLegendrePlus Ld x).2 = discreteMomentumPlus Ld x.1 x.2 := by rfl

/-- Left discrete Legendre transformation $\mathbb{F}^- L^d(q_0, q_1) = (q_0, -D_1 L^d(q_0, q_1))$.
-/
noncomputable def discreteLegendreMinus (Ld : E → E → ℝ) (x : E × E) : E × StrongDual ℝ E :=
  (x.1, discreteMomentumMinus Ld x.1 x.2)
theorem discreteLegendreMinus_def (Ld : E → E → ℝ) :
    discreteLegendreMinus Ld = fun x : E × E ↦ (x.1, discreteMomentumMinus Ld x.1 x.2) := by rfl
@[simp, grind =] theorem discreteLegendreMinus_apply (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteLegendreMinus Ld (q₀, q₁) = (q₀, discreteMomentumMinus Ld q₀ q₁) := by rfl
@[simp, grind =] theorem discreteLegendreMinus_fst (Ld : E → E → ℝ) (x : E × E) :
    (discreteLegendreMinus Ld x).1 = x.1 := by rfl
@[simp, grind =] theorem discreteLegendreMinus_snd (Ld : E → E → ℝ) (x : E × E) :
    (discreteLegendreMinus Ld x).2 = discreteMomentumMinus Ld x.1 x.2 := by rfl

/-- Smoothness of the right discrete momentum map $(q_0, q_1) \mapsto D_2 L^d(q_0, q_1)$. -/
theorem contDiff_discreteMomentumPlus {Ld : E → E → ℝ} {n : WithTop ℕ∞}
    (hLd : ContDiff ℝ (n + 1) (Function.uncurry Ld)) :
    ContDiff ℝ n (fun x : E × E ↦ discreteMomentumPlus Ld x.1 x.2) := by
  have hcur : ContDiff ℝ (n + 1) (Function.uncurry fun x : E × E ↦ fun y : E ↦ Ld x.1 y) :=
    hLd.comp (contDiff_fst.fst.prodMk contDiff_snd)
  simpa only [discreteMomentumPlus_def] using hcur.fderiv_succ contDiff_snd

/-- Smoothness of the left discrete momentum map $(q_0, q_1) \mapsto -D_1 L^d(q_0, q_1)$. -/
theorem contDiff_discreteMomentumMinus {Ld : E → E → ℝ} {n : WithTop ℕ∞}
    (hLd : ContDiff ℝ (n + 1) (Function.uncurry Ld)) :
    ContDiff ℝ n (fun x : E × E ↦ discreteMomentumMinus Ld x.1 x.2) := by
  have hcur : ContDiff ℝ (n + 1) (Function.uncurry fun x : E × E ↦ fun y : E ↦ Ld y x.2) :=
    hLd.comp (contDiff_snd.prodMk contDiff_fst.snd)
  simpa only [discreteMomentumMinus_def] using (hcur.fderiv_succ contDiff_fst).neg

/-- Smoothness of $\mathbb{F}^+ L^d$. -/
theorem contDiff_discreteLegendrePlus {Ld : E → E → ℝ} {n : WithTop ℕ∞}
    (hLd : ContDiff ℝ (n + 1) (Function.uncurry Ld)) :
    ContDiff ℝ n (discreteLegendrePlus Ld) := by
  rw [discreteLegendrePlus_def]; exact contDiff_snd.prodMk (contDiff_discreteMomentumPlus hLd)

/-- Smoothness of $\mathbb{F}^- L^d$. -/
theorem contDiff_discreteLegendreMinus {Ld : E → E → ℝ} {n : WithTop ℕ∞}
    (hLd : ContDiff ℝ (n + 1) (Function.uncurry Ld)) :
    ContDiff ℝ n (discreteLegendreMinus Ld) := by
  rw [discreteLegendreMinus_def]; exact contDiff_fst.prodMk (contDiff_discreteMomentumMinus hLd)

/-- Manifold smoothness of $\mathbb{F}^+ L^d$ when $L^d$ is $C^\infty$. -/
theorem contMDiff_discreteLegendrePlus {Ld : E → E → ℝ}
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendrePlus Ld) :=
  (contDiff_discreteLegendrePlus (n := ∞) (by simpa using hLd)).contMDiff

/-- Manifold smoothness of $\mathbb{F}^- L^d$ when $L^d$ is $C^\infty$. -/
theorem contMDiff_discreteLegendreMinus {Ld : E → E → ℝ}
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendreMinus Ld) :=
  (contDiff_discreteLegendreMinus (n := ∞) (by simpa using hLd)).contMDiff

/-- Single-node momentum characterization of the discrete Euler–Lagrange equations:
$p_\kappa = -D_1 L^d(q_\kappa, q_{\kappa+1})$ and $p_{\kappa+1} = D_2 L^d(q_\kappa, q_{\kappa+1})$.
-/
theorem isDiscreteEulerLagrange_iff_single_node_momenta (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) :
    IsDiscreteEulerLagrange Ld q ↔
      ∃ p : Fin (N + 1) → StrongDual ℝ E, ∀ j : Fin N,
        p j.castSucc = -fderiv ℝ (fun x ↦ Ld x (q j.succ)) (q j.castSucc) ∧
        p j.succ = fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) := by
  simpa only [discreteMomentumMinus_def, discreteMomentumPlus_def] using
    isDiscreteEulerLagrange_iff_exists_momentum Ld q

end DiscreteLegendre

/-! ### 3. Discrete Poincaré–Cartan Forms, Mixed Hessian, and Regularity -/

section DiscretePoincareCartan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical tautological (Liouville) one-form $\Theta_{(q, p)}(\delta q, \delta p) = p(\delta q)$
packaged as a smooth 1-form on $E \times E^*$. -/
noncomputable def cotangentLiouvilleSmoothForm :
    SmoothForm 𝓘(ℝ, E × StrongDual ℝ E) (E × StrongDual ℝ E) ℝ 1 :=
  ⟨cotangentLiouvilleForm (V := E),
    IsSmoothForm.mem_smoothBundleForms
      (isSmoothForm_modelSpace_iff.mpr contDiff_cotangentLiouvilleForm)⟩
theorem cotangentLiouvilleSmoothForm_def :
    (cotangentLiouvilleSmoothForm (E := E)).1 = cotangentLiouvilleForm (V := E) := by
  dsimp only [cotangentLiouvilleSmoothForm]
@[simp, grind =] theorem cotangentLiouvilleSmoothForm_apply (x : E × StrongDual ℝ E)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E × StrongDual ℝ E) x) :
    (cotangentLiouvilleSmoothForm (E := E)).1 x v = x.2 (v 0).1 := by
  rw [cotangentLiouvilleSmoothForm_def]; exact cotangentLiouvilleForm_apply x v

/-- Canonical symplectic smooth two-form $\Omega_{\mathrm{can}} = -d\Theta$ on $E \times E^*$. -/
noncomputable def cotangentSymplecticSmoothForm :
    SmoothTwoForm 𝓘(ℝ, E × StrongDual ℝ E) (E × StrongDual ℝ E) :=
  -mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (cotangentLiouvilleSmoothForm (E := E))
theorem cotangentSymplecticSmoothForm_def :
    cotangentSymplecticSmoothForm (E := E) =
      -mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (cotangentLiouvilleSmoothForm (E := E)) := by rfl

/-- Pointwise evaluation of `cotangentSymplecticSmoothForm`. -/
theorem eval₂_cotangentSymplecticSmoothForm (x : E × StrongDual ℝ E)
    (v w : TangentSpace 𝓘(ℝ, E × StrongDual ℝ E) x) :
    SmoothBundleForm.eval₂ (cotangentSymplecticSmoothForm (E := E)) x v w =
      strongDualCotangentSymplecticForm (V := E) v w := by
  rw [cotangentSymplecticSmoothForm_def, SmoothBundleForm.eval₂_neg, SmoothBundleForm.eval₂_apply,
    mextDerivₗ_apply, mextDeriv_eq_extDeriv, cotangentLiouvilleSmoothForm_def]
  exact neg_extDeriv_cotangentLiouvilleForm_apply x ![v, w]

/-- On finite-dimensional $E$, `cotangentSymplecticSmoothForm` coincides with
`(strongDualCotangentSymplecticForm (V := E)).constSmooth`. -/
theorem cotangentSymplecticSmoothForm_eq_constSmooth [FiniteDimensional ℝ E] :
    cotangentSymplecticSmoothForm (E := E) =
      (strongDualCotangentSymplecticForm (V := E)).constSmooth := by
  apply SmoothBundleForm.ext_eval₂; intro x v w
  rw [eval₂_cotangentSymplecticSmoothForm, SymplecticForm.fromTangentSpace_constSmooth_apply]
  simp only [NormedSpace.fromTangentSpace_apply]

/-- Right discrete Poincaré–Cartan one-form $\theta^+ = (\mathbb{F}^+ L^d)^* \Theta$. -/
noncomputable def discretePoincareCartanOnePlus (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) : SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ 1 :=
  SmoothForm.mpullback (discreteLegendrePlus Ld) (contMDiff_discreteLegendrePlus hLd)
    (cotangentLiouvilleSmoothForm (E := E))
theorem discretePoincareCartanOnePlus_def (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discretePoincareCartanOnePlus Ld hLd =
      SmoothForm.mpullback (discreteLegendrePlus Ld) (contMDiff_discreteLegendrePlus hLd)
        (cotangentLiouvilleSmoothForm (E := E)) := by rfl

/-- Left discrete Poincaré–Cartan one-form $\theta^- = (\mathbb{F}^- L^d)^* \Theta$. -/
noncomputable def discretePoincareCartanOneMinus (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) : SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ 1 :=
  SmoothForm.mpullback (discreteLegendreMinus Ld) (contMDiff_discreteLegendreMinus hLd)
    (cotangentLiouvilleSmoothForm (E := E))
theorem discretePoincareCartanOneMinus_def (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discretePoincareCartanOneMinus Ld hLd =
      SmoothForm.mpullback (discreteLegendreMinus Ld) (contMDiff_discreteLegendreMinus hLd)
        (cotangentLiouvilleSmoothForm (E := E)) := by rfl

private lemma mfderiv_fst_eq_fderiv_fst {F : E × E → E × StrongDual ℝ E} {g : E × E → E}
    {x : E × E} (hF : DifferentiableAt ℝ F x) (hproj : ∀ z, (F z).1 = g z)
    (v : TangentSpace 𝓘(ℝ, E × E) x) :
    (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) F x v).1 =
      fderiv ℝ g x (NormedSpace.fromTangentSpace x v) := by
  let v₀ : E × E := NormedSpace.fromTangentSpace x v
  have hmf : mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) F x v =
      (NormedSpace.fromTangentSpace (F x)).symm (fderiv ℝ F x v₀) := by rw [mfderiv_eq_fderiv]; rfl
  rw [hmf, NormedSpace.fromTangentSpace_symm_apply]
  have hfst := ((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt.comp x
      hF.hasFDerivAt).fderiv
  rw [show (⇑(ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) ∘ F) = g from funext hproj] at hfst
  exact (DFunLike.congr_fun hfst v₀).symm

/-- Pointwise evaluation of $\theta^+$:
$\theta^+_{(q_0, q_1)}(v_0, v_1) = D_2 L^d(q_0, q_1)(v_1)$. -/
@[simp, grind =] theorem discretePoincareCartanOnePlus_apply (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (x : E × E)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E × E) x) :
    (discretePoincareCartanOnePlus Ld hLd).1 x v = discreteMomentumPlus Ld x.1 x.2 (v 0).2 := by
  rw [discretePoincareCartanOnePlus_def, SmoothForm.mpullback_apply,
    cotangentLiouvilleSmoothForm_apply, discreteLegendrePlus_snd]
  have hdiff := (contDiff_discreteLegendrePlus (n := ∞) (by simpa using hLd)).differentiable
    (by simp) x
  rw [mfderiv_fst_eq_fderiv_fst hdiff (discreteLegendrePlus_fst Ld) (v 0), fderiv_snd]; rfl

/-- Pointwise evaluation of $\theta^-$:
$\theta^-_{(q_0, q_1)}(v_0, v_1) = -D_1 L^d(q_0, q_1)(v_0)$. -/
@[simp, grind =] theorem discretePoincareCartanOneMinus_apply (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (x : E × E)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E × E) x) :
    (discretePoincareCartanOneMinus Ld hLd).1 x v = discreteMomentumMinus Ld x.1 x.2 (v 0).1 := by
  rw [discretePoincareCartanOneMinus_def, SmoothForm.mpullback_apply,
    cotangentLiouvilleSmoothForm_apply, discreteLegendreMinus_snd]
  have hdiff := (contDiff_discreteLegendreMinus (n := ∞) (by simpa using hLd)).differentiable
    (by simp) x
  rw [mfderiv_fst_eq_fderiv_fst hdiff (discreteLegendreMinus_fst Ld) (v 0), fderiv_fst]; rfl

private lemma fderiv_uncurry_split {Ld : E → E → ℝ} {x : E × E}
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) x) (w : E × E) :
    fderiv ℝ (Function.uncurry Ld) x w =
      fderiv ℝ (fun q₀ ↦ Ld q₀ x.2) x.1 w.1 + fderiv ℝ (fun q₁ ↦ Ld x.1 q₁) x.2 w.2 := by
  have h1 := (by simpa using hLd.hasFDerivAt : HasFDerivAt (Function.uncurry Ld) _
      ((fun q₀ : E ↦ (q₀, x.2)) x.1)).comp x.1
      ((hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2 x.1))
  have h2 := (by simpa using hLd.hasFDerivAt : HasFDerivAt (Function.uncurry Ld) _
      ((fun q₁ : E ↦ (x.1, q₁)) x.2)).comp x.2
      ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) x.2))
  rw [show fderiv ℝ (fun q₀ ↦ Ld q₀ x.2) x.1 = _ from h1.fderiv,
    show fderiv ℝ (fun q₁ ↦ Ld x.1 q₁) x.2 = _ from h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Discrete variational exactness identity on $E \times E$: $\theta^+ - \theta^- = dL^d$. -/
theorem discretePoincareCartanOnePlus_sub_minus (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discretePoincareCartanOnePlus Ld hLd - discretePoincareCartanOneMinus Ld hLd =
      mextDerivₗ 𝓘(ℝ, E × E) 0 (SmoothForm.ofFunction ⟨Function.uncurry Ld, hLd.contMDiff⟩) := by
  ext x v; let w : E × E := NormedSpace.fromTangentSpace x (v 0)
  have hv : v = ![v 0] := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  change (discretePoincareCartanOnePlus Ld hLd).1 x v -
      (discretePoincareCartanOneMinus Ld hLd).1 x v = _
  rw [discretePoincareCartanOnePlus_apply, discretePoincareCartanOneMinus_apply,
    hv, mextDerivₗ_zero_apply,
    SmoothForm.ofFunction_apply_zero ⟨Function.uncurry Ld, hLd.contMDiff⟩, mvfderiv_eq_fderiv_apply]
  change discreteMomentumPlus Ld x.1 x.2 w.2 - discreteMomentumMinus Ld x.1 x.2 w.1 =
    fderiv ℝ (Function.uncurry Ld) x w
  rw [fderiv_uncurry_split (hLd.differentiable (by simp) x) w,
    discreteMomentumPlus_apply, discreteMomentumMinus_apply]; ring

/-- Discrete Poincaré–Cartan two-form $\omega^d = -d\theta^+$ on $E \times E$. -/
noncomputable def discretePoincareCartanTwo (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) : SmoothTwoForm 𝓘(ℝ, E × E) (E × E) :=
  -mextDerivₗ 𝓘(ℝ, E × E) 1 (discretePoincareCartanOnePlus Ld hLd)
theorem discretePoincareCartanTwo_def (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discretePoincareCartanTwo Ld hLd =
      -mextDerivₗ 𝓘(ℝ, E × E) 1 (discretePoincareCartanOnePlus Ld hLd) := by rfl

/-- The exterior derivatives of $\theta^+$ and $\theta^-$ coincide: $-d\theta^- = \omega^d$. -/
theorem neg_mextDerivₗ_discretePoincareCartanOneMinus (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    -mextDerivₗ 𝓘(ℝ, E × E) 1 (discretePoincareCartanOneMinus Ld hLd) =
      discretePoincareCartanTwo Ld hLd := by
  have hsub := congrArg (mextDerivₗ 𝓘(ℝ, E × E) 1) (discretePoincareCartanOnePlus_sub_minus Ld hLd)
  have hdd := LinearMap.congr_fun
    (mextDerivₗ_comp_mextDerivₗ (I := 𝓘(ℝ, E × E)) (M := E × E) (F := ℝ) 0)
    (SmoothForm.ofFunction (⟨Function.uncurry Ld, hLd.contMDiff⟩ : C^∞⟮𝓘(ℝ, E × E), E × E; ℝ⟯))
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
  rw [map_sub, hdd, sub_eq_zero] at hsub
  rw [discretePoincareCartanTwo_def, hsub]

/-- $\omega^d$ is the pullback of `cotangentSymplecticSmoothForm` along $\mathbb{F}^+ L^d$. -/
theorem discretePoincareCartanTwo_eq_mpullback_plus (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discretePoincareCartanTwo Ld hLd =
      SmoothForm.mpullback (discreteLegendrePlus Ld) (contMDiff_discreteLegendrePlus hLd)
        (cotangentSymplecticSmoothForm (E := E)) := by
  rw [cotangentSymplecticSmoothForm_def, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    ← discretePoincareCartanOnePlus_def, ← discretePoincareCartanTwo_def]

/-- $\omega^d$ is also the pullback of `cotangentSymplecticSmoothForm` along $\mathbb{F}^- L^d$. -/
theorem discretePoincareCartanTwo_eq_mpullback_minus (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discretePoincareCartanTwo Ld hLd =
      SmoothForm.mpullback (discreteLegendreMinus Ld) (contMDiff_discreteLegendreMinus hLd)
        (cotangentSymplecticSmoothForm (E := E)) := by
  rw [cotangentSymplecticSmoothForm_def, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    ← discretePoincareCartanOneMinus_def, neg_mextDerivₗ_discretePoincareCartanOneMinus]

/-- On finite-dimensional $E$, $\omega^d = (\mathbb{F}^+ L^d)^* \Omega_{\mathrm{can}}$. -/
theorem discretePoincareCartanTwo_eq_mpullback_constSmooth_plus [FiniteDimensional ℝ E]
    (Ld : E → E → ℝ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discretePoincareCartanTwo Ld hLd =
      SmoothForm.mpullback (discreteLegendrePlus Ld) (contMDiff_discreteLegendrePlus hLd)
        (strongDualCotangentSymplecticForm (V := E)).constSmooth := by
  rw [discretePoincareCartanTwo_eq_mpullback_plus, cotangentSymplecticSmoothForm_eq_constSmooth]

/-- On finite-dimensional $E$, $\omega^d = (\mathbb{F}^- L^d)^* \Omega_{\mathrm{can}}$. -/
theorem discretePoincareCartanTwo_eq_mpullback_constSmooth_minus [FiniteDimensional ℝ E]
    (Ld : E → E → ℝ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discretePoincareCartanTwo Ld hLd =
      SmoothForm.mpullback (discreteLegendreMinus Ld) (contMDiff_discreteLegendreMinus hLd)
        (strongDualCotangentSymplecticForm (V := E)).constSmooth := by
  rw [discretePoincareCartanTwo_eq_mpullback_minus, cotangentSymplecticSmoothForm_eq_constSmooth]

/-- The discrete Poincaré–Cartan two-form $\omega^d$ is closed ($d\omega^d = 0$). -/
theorem isClosed_discretePoincareCartanTwo (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) : (discretePoincareCartanTwo Ld hLd).IsClosed := by
  rw [discretePoincareCartanTwo_def]; exact (SmoothForm.isClosed_mextDerivₗ _).neg

/-- Mixed Hessian operator $D_1 D_2 L^d(q_0, q_1) : E \to_L E^*$. -/
noncomputable def discreteMixedHessian (Ld : E → E → ℝ) (q₀ q₁ : E) : E →L[ℝ] StrongDual ℝ E :=
  fderiv ℝ (fun x ↦ discreteMomentumPlus Ld x q₁) q₀
theorem discreteMixedHessian_def (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteMixedHessian Ld q₀ q₁ = fderiv ℝ (fun x ↦ discreteMomentumPlus Ld x q₁) q₀ := by rfl
@[simp, grind =] theorem discreteMixedHessian_apply (Ld : E → E → ℝ) (q₀ q₁ u₀ v₁ : E) :
    discreteMixedHessian Ld q₀ q₁ u₀ v₁ =
      fderiv ℝ (fun x ↦ discreteMomentumPlus Ld x q₁) q₀ u₀ v₁ := by rfl

/-- Scalar directional formula for `discreteMixedHessian` when $L^d$ is $C^\infty$. -/
theorem discreteMixedHessian_apply_eq_fderiv (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (q₀ q₁ u₀ v₁ : E) :
    discreteMixedHessian Ld q₀ q₁ u₀ v₁ =
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ v₁) q₀ u₀ := by
  have hdiff : DifferentiableAt ℝ (fun x : E ↦ discreteMomentumPlus Ld x q₁) q₀ :=
    ((contDiff_discreteMomentumPlus (n := ∞) (by simpa using hLd)).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q₀
  rw [discreteMixedHessian_apply, ← fderiv_clm_apply_const_apply hdiff v₁ u₀]; rfl

/-- Explicit mixed-Hessian formula for $\omega^d = -D_1 D_2 L^d(q_0, q_1)\, dq_0 \wedge dq_1$:
$\omega^d_{(q_0, q_1)}((u_0, u_1), (v_0, v_1)) =
D_1 D_2 L^d(q_0, q_1)(v_0)(u_1) - D_1 D_2 L^d(q_0, q_1)(u_0)(v_1)$. -/
theorem eval₂_discretePoincareCartanTwo (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (q₀ q₁ : E)
    (u v : TangentSpace 𝓘(ℝ, E × E) (q₀, q₁)) :
    SmoothBundleForm.eval₂ (discretePoincareCartanTwo Ld hLd) (q₀, q₁) u v =
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ u.2) q₀ v.1 -
        fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ v.2) q₀ u.1 := by
  let θ : E × E → (E × E) [⋀^Fin 1]→L[ℝ] ℝ := (discretePoincareCartanOnePlus Ld hLd).1
  have hθ_diff : DifferentiableAt ℝ θ (q₀, q₁) :=
    (isSmoothForm_modelSpace_iff.mp (discretePoincareCartanOnePlus Ld hLd).isSmoothForm
      ).differentiable (by simp) (q₀, q₁)
  rw [discretePoincareCartanTwo_def, SmoothBundleForm.eval₂_neg, SmoothBundleForm.eval₂_apply,
    mextDerivₗ_apply, mextDeriv_eq_extDeriv]
  change -extDeriv θ (q₀, q₁) ![u, v] = _
  rw [extDeriv_apply_pair_of_differentiableAt hθ_diff u v]
  have hθ_eval : ∀ w : E × E, (fun z : E × E ↦ θ z (fun _ ↦ w)) =
      fun z : E × E ↦ discreteMomentumPlus Ld z.1 z.2 w.2 :=
    fun w ↦ funext fun z ↦ discretePoincareCartanOnePlus_apply Ld hLd z (fun _ ↦ w)
  rw [hθ_eval v, hθ_eval u]
  have hp_s : ContDiff ℝ ∞ (fun z : E × E ↦ discreteMomentumPlus Ld z.1 z.2) :=
    contDiff_discreteMomentumPlus (n := ∞) (by simpa using hLd)
  have hsplit : ∀ w₂ : E, ∀ δ : E × E,
      fderiv ℝ (fun z : E × E ↦ discreteMomentumPlus Ld z.1 z.2 w₂) (q₀, q₁) δ =
        fderiv ℝ (fun x ↦ discreteMomentumPlus Ld x q₁ w₂) q₀ δ.1 +
          fderiv ℝ (fun y ↦ discreteMomentumPlus Ld q₀ y w₂) q₁ δ.2 := fun w₂ δ ↦
    fderiv_uncurry_split (Ld := fun x y ↦ discreteMomentumPlus Ld x y w₂)
      (((ContinuousLinearMap.apply ℝ ℝ w₂).contDiff.comp hp_s).differentiable (by simp) _) δ
  have hy1 : DifferentiableAt ℝ (fun y ↦ discreteMomentumPlus Ld q₀ y) q₁ :=
    (hp_s.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q₁
  have hsymm : fderiv ℝ (fun y ↦ discreteMomentumPlus Ld q₀ y) q₁ u.2 v.2 =
      fderiv ℝ (fun y ↦ discreteMomentumPlus Ld q₀ y) q₁ v.2 u.2 := by
    have hg : ContDiff ℝ ∞ (fun y : E ↦ Ld q₀ y) := hLd.comp (contDiff_const.prodMk contDiff_id)
    simpa only [discreteMomentumPlus_def] using
      (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq u.2 v.2
  rw [hsplit v.2 u, hsplit u.2 v, fderiv_clm_apply_const_apply hy1 v.2 u.2,
    fderiv_clm_apply_const_apply hy1 u.2 v.2, hsymm]
  simp only [discreteMomentumPlus_apply]; ring

/-- Mixed-Hessian evaluation of `discretePoincareCartanTwo` in terms of `discreteMixedHessian`. -/
theorem eval₂_discretePoincareCartanTwo_eq_mixedHessian (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (q₀ q₁ : E)
    (u v : TangentSpace 𝓘(ℝ, E × E) (q₀, q₁)) :
    SmoothBundleForm.eval₂ (discretePoincareCartanTwo Ld hLd) (q₀, q₁) u v =
      discreteMixedHessian Ld q₀ q₁ v.1 u.2 - discreteMixedHessian Ld q₀ q₁ u.1 v.2 := by
  rw [eval₂_discretePoincareCartanTwo Ld hLd q₀ q₁ u v,
    discreteMixedHessian_apply_eq_fderiv Ld hLd q₀ q₁ v.1 u.2,
    discreteMixedHessian_apply_eq_fderiv Ld hLd q₀ q₁ u.1 v.2]

/-- A discrete Lagrangian $L^d : E \to E \to \mathbb{R}$ is **regular** if its mixed Hessian
$D_1 D_2 L^d(q_0, q_1) : E \to_L E^*$ is invertible everywhere. -/
def IsRegularDiscreteLagrangian (Ld : E → E → ℝ) : Prop :=
  ∀ q₀ q₁ : E, (discreteMixedHessian Ld q₀ q₁).IsInvertible
theorem isRegularDiscreteLagrangian_def (Ld : E → E → ℝ) :
    IsRegularDiscreteLagrangian Ld =
      (∀ q₀ q₁ : E, (discreteMixedHessian Ld q₀ q₁).IsInvertible) := by rfl
@[simp, grind =] theorem isRegularDiscreteLagrangian_iff (Ld : E → E → ℝ) :
    IsRegularDiscreteLagrangian Ld ↔
      ∀ q₀ q₁ : E, (discreteMixedHessian Ld q₀ q₁).IsInvertible := Iff.rfl

/-- Because $\omega^d$ is closed, $\omega^d$ is symplectic iff it is nondegenerate. -/
theorem isSymplectic_discretePoincareCartanTwo_iff_isNondegenerate (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    (discretePoincareCartanTwo Ld hLd).IsSymplectic ↔
      (discretePoincareCartanTwo Ld hLd).IsNondegenerate :=
  ⟨fun h ↦ h.isNondegenerate, fun h ↦ ⟨isClosed_discretePoincareCartanTwo Ld hLd, h⟩⟩

/-- Regularity implies nondegeneracy of $\omega^d$ on any real normed space $E$. -/
theorem IsRegularDiscreteLagrangian.isNondegenerate_discretePoincareCartanTwo
    {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (hreg : IsRegularDiscreteLagrangian Ld) :
    (discretePoincareCartanTwo Ld hLd).IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]; intro ⟨q₀, q₁⟩ u hu
  have hu1 : u.1 = 0 := by
    apply (hreg q₀ q₁).injective; rw [map_zero]; ext w₂
    have h0 := hu ((0 : E), w₂)
    rw [eval₂_discretePoincareCartanTwo_eq_mixedHessian Ld hLd q₀ q₁ u ((0 : E), w₂)] at h0
    simpa only [map_zero, zero_apply, zero_sub, neg_eq_zero] using h0
  have hu2 : u.2 = 0 := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ by
    obtain ⟨v₀, hv₀⟩ := (hreg q₀ q₁).surjective φ
    have h0 := hu (v₀, (0 : E))
    rw [eval₂_discretePoincareCartanTwo_eq_mixedHessian Ld hLd q₀ q₁ u (v₀, (0 : E))] at h0
    simpa only [map_zero, sub_zero, hv₀] using h0
  exact Prod.ext hu1 hu2

/-- Regularity implies symplecticity of $\omega^d$ on any real normed space $E$. -/
theorem IsRegularDiscreteLagrangian.isSymplectic_discretePoincareCartanTwo
    {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (hreg : IsRegularDiscreteLagrangian Ld) : (discretePoincareCartanTwo Ld hLd).IsSymplectic :=
  (isSymplectic_discretePoincareCartanTwo_iff_isNondegenerate Ld hLd).mpr
    (hreg.isNondegenerate_discretePoincareCartanTwo hLd)

/-- On finite-dimensional $E$, regularity of $L^d$ is equivalent to nondegeneracy of $\omega^d$. -/
theorem isRegularDiscreteLagrangian_iff_isNondegenerate_discretePoincareCartanTwo
    [FiniteDimensional ℝ E] {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    IsRegularDiscreteLagrangian Ld ↔ (discretePoincareCartanTwo Ld hLd).IsNondegenerate := by
  refine ⟨fun h ↦ h.isNondegenerate_discretePoincareCartanTwo hLd, fun hnd q₀ q₁ ↦ ?_⟩
  rw [ContinuousLinearMap.isInvertible_iff_separatingLeft]; intro u₀ hu₀
  refine congrArg Prod.fst ((SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hnd) (q₀, q₁)
    (u₀, (0 : E)) fun w ↦ ?_)
  rw [eval₂_discretePoincareCartanTwo_eq_mixedHessian Ld hLd q₀ q₁ (u₀, (0 : E)) w]
  have hw2 : discreteMixedHessian Ld q₀ q₁ u₀ w.2 = 0 := hu₀ w.2
  rw [hw2]; simp

/-- On finite-dimensional $E$, regularity of $L^d$ is equivalent to symplecticity of $\omega^d$. -/
theorem isRegularDiscreteLagrangian_iff_isSymplectic_discretePoincareCartanTwo
    [FiniteDimensional ℝ E] {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    IsRegularDiscreteLagrangian Ld ↔ (discretePoincareCartanTwo Ld hLd).IsSymplectic :=
  (isRegularDiscreteLagrangian_iff_isNondegenerate_discretePoincareCartanTwo hLd).trans
    (isSymplectic_discretePoincareCartanTwo_iff_isNondegenerate Ld hLd).symm

/-- On a complete normed space $E$, regularity implies $\mathbb{F}^+ L^d$ is a smooth local
diffeomorphism. -/
theorem IsRegularDiscreteLagrangian.isLocalDiffeomorph_discreteLegendrePlus
    [CompleteSpace E] {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (hreg : IsRegularDiscreteLagrangian Ld) :
    IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendrePlus Ld) := by
  let swapL : (E × E) →L[ℝ] (E × E) :=
    (ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E)
  let swapInv : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.equivOfInverse' swapL swapL
    (by apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; rfl)
    (by apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; rfl)
  refine isLocalDiffeomorph_of_mfderiv_eq (contMDiff_discreteLegendrePlus hLd) (by simp) fun x ↦ ?_
  have hdiff := (contDiff_discreteLegendrePlus (n := ∞) (by simpa using hLd)).differentiable
    (by simp) x
  let T := fderiv ℝ (discreteLegendrePlus Ld) x
  let T' := T.comp (swapInv : E × E →L[ℝ] E × E)
  have hfst : ContinuousLinearMap.fst ℝ E (StrongDual ℝ E) ∘L T' =
      ContinuousLinearMap.fst ℝ E E := by
    apply ContinuousLinearMap.ext; intro v
    have h1 := ((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt.comp x
        hdiff.hasFDerivAt).fderiv
    rw [show (⇑(ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) ∘ discreteLegendrePlus Ld) =
        Prod.snd from funext (discreteLegendrePlus_fst Ld), fderiv_snd] at h1
    simpa [T', T, swapInv, swapL] using (DFunLike.congr_fun h1 (swapInv v)).symm
  have hblock : ContinuousLinearMap.snd ℝ E (StrongDual ℝ E) ∘L T' ∘L
      ContinuousLinearMap.inr ℝ E E = discreteMixedHessian Ld x.1 x.2 := by
    apply ContinuousLinearMap.ext; intro u₀
    have hdiff' : HasFDerivAt (discreteLegendrePlus Ld) T ((fun q₀ : E ↦ (q₀, x.2)) x.1) := by
      simpa [T] using hdiff.hasFDerivAt
    have hsnd := (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).hasFDerivAt.comp x.1
      (hdiff'.comp x.1 ((hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2 x.1)))
    have hval := DFunLike.congr_fun hsnd.fderiv u₀
    change fderiv ℝ (fun q₀ ↦ (discreteLegendrePlus Ld (q₀, x.2)).2) x.1 u₀ = _ at hval
    rw [show (fun q₀ ↦ (discreteLegendrePlus Ld (q₀, x.2)).2) =
        fun q₀ ↦ discreteMomentumPlus Ld q₀ x.2 from funext fun _ ↦ discreteLegendrePlus_snd Ld _,
      ← discreteMixedHessian_def] at hval
    simpa [T', T, swapInv, swapL] using hval.symm
  have hT_inv : T.IsInvertible := by
    have hT'_inv := (ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hfst).mpr
      (hblock ▸ hreg x.1 x.2)
    rw [show T = T'.comp (swapInv.symm : E × E →L[ℝ] E × E) by
      apply ContinuousLinearMap.ext; intro v; simp [T', swapInv, swapL]]
    exact hT'_inv.comp ContinuousLinearMap.isInvertible_equiv
  obtain ⟨e, he⟩ := hT_inv
  refine ⟨(NormedSpace.fromTangentSpace x).trans
    (e.trans (NormedSpace.fromTangentSpace (discreteLegendrePlus Ld x)).symm), ?_⟩
  rw [mfderiv_eq_fderiv]; apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearMap.comp_apply, ← he, T]

/-- Mixed second partial derivative symmetry for the left discrete momentum:
$D_2(-D_1 L^d)(q_0, q_1)(u_1)(u_0) = -D_1 D_2 L^d(q_0, q_1)(u_0)(u_1)$. -/
theorem fderiv_discreteMomentumMinus_snd_apply (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (q₀ q₁ u₀ u₁ : E) :
    fderiv ℝ (fun q₁' ↦ discreteMomentumMinus Ld q₀ q₁') q₁ u₁ u₀ =
      -discreteMixedHessian Ld q₀ q₁ u₀ u₁ := by
  have hq₁_diff : DifferentiableAt ℝ (fun q₁' : E ↦ discreteMomentumMinus Ld q₀ q₁') q₁ :=
    ((contDiff_discreteMomentumMinus (n := ∞) (by simpa using hLd)).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q₁
  rw [← fderiv_clm_apply_const_apply hq₁_diff u₀ u₁]
  let f : E × E → ℝ := Function.uncurry Ld
  have hf_diff : ∀ z : E × E, DifferentiableAt ℝ f z := hLd.differentiable (by simp)
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) (q₀, q₁) :=
    (hLd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (q₀, q₁)
  have hminus_eq : (fun q₁' : E ↦ discreteMomentumMinus Ld q₀ q₁' u₀) =
      fun q₁' ↦ -(fderiv ℝ f (q₀, q₁') (u₀, (0 : E))) := by
    funext q₁'; rw [discreteMomentumMinus_apply]
    have hx := (hf_diff (q₀, q₁')).hasFDerivAt.comp q₀
      ((hasFDerivAt_id (𝕜 := ℝ) q₀).prodMk (hasFDerivAt_const q₁' q₀))
    change HasFDerivAt (fun x ↦ Ld x q₁') _ q₀ at hx
    rw [hx.fderiv]; simp
  have hplus_eq : (fun x : E ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ u₁) =
      fun x ↦ fderiv ℝ f (x, q₁) ((0 : E), u₁) := by
    funext x
    have hy := (hf_diff (x, q₁)).hasFDerivAt.comp q₁
      ((hasFDerivAt_const x q₁).prodMk (hasFDerivAt_id (𝕜 := ℝ) q₁))
    change HasFDerivAt (fun y ↦ Ld x y) _ q₁ at hy
    rw [hy.fderiv]; simp
  have hL_deriv : HasFDerivAt (fun q₁' : E ↦ -(fderiv ℝ f (q₀, q₁') (u₀, (0 : E))))
      (-(((ContinuousLinearMap.apply ℝ ℝ ((u₀, (0 : E)) : E × E)).comp
        (fderiv ℝ (fderiv ℝ f) (q₀, q₁))).comp
        ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))) q₁ := by
    have hcomp := hf'_diff.hasFDerivAt.comp q₁
      ((hasFDerivAt_const q₀ q₁).prodMk (hasFDerivAt_id (𝕜 := ℝ) q₁))
    exact ((ContinuousLinearMap.apply ℝ ℝ ((u₀, (0 : E)) : E × E)).hasFDerivAt.comp q₁
      hcomp).neg
  have hR_deriv : HasFDerivAt (fun x : E ↦ fderiv ℝ f (x, q₁) ((0 : E), u₁))
      (((ContinuousLinearMap.apply ℝ ℝ (((0 : E), u₁) : E × E)).comp
        (fderiv ℝ (fderiv ℝ f) (q₀, q₁))).comp
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))) q₀ := by
    have hcomp := hf'_diff.hasFDerivAt.comp q₀
      ((hasFDerivAt_id (𝕜 := ℝ) q₀).prodMk (hasFDerivAt_const q₁ q₀))
    exact (ContinuousLinearMap.apply ℝ ℝ (((0 : E), u₁) : E × E)).hasFDerivAt.comp q₀ hcomp
  rw [hminus_eq, hL_deriv.fderiv, discreteMixedHessian_apply_eq_fderiv Ld hLd q₀ q₁ u₀ u₁,
    hplus_eq, hR_deriv.fderiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  rw [(hLd.contDiffAt.isSymmSndFDerivAt (by simp)).eq ((0 : E), u₁) (u₀, (0 : E))]

private noncomputable def negDualAdjointEquiv
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (e : E ≃L[ℝ] StrongDual ℝ E) : E ≃L[ℝ] StrongDual ℝ E :=
  ((LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := E))
    hE).toContinuousLinearEquiv.trans
    (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans
    (ContinuousLinearEquiv.neg ℝ)

private lemma negDualAdjointEquiv_apply_apply
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (e : E ≃L[ℝ] StrongDual ℝ E) (u v : E) :
    negDualAdjointEquiv hE e u v = -(e v u) := by
  simp [negDualAdjointEquiv]; rfl

private lemma fderiv_discreteLegendreMinus_fst_comp {Ld : E → E → ℝ} {x : E × E}
    (hdiff : DifferentiableAt ℝ (discreteLegendreMinus Ld) x) :
    ContinuousLinearMap.fst ℝ E (StrongDual ℝ E) ∘L fderiv ℝ (discreteLegendreMinus Ld) x =
      ContinuousLinearMap.fst ℝ E E := by
  apply ContinuousLinearMap.ext; intro v
  have h1 := ((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt.comp x
    hdiff.hasFDerivAt).fderiv
  rw [show (⇑(ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) ∘ discreteLegendreMinus Ld) =
      Prod.fst from funext (discreteLegendreMinus_fst Ld), fderiv_fst] at h1
  exact (DFunLike.congr_fun h1 v).symm

private lemma fderiv_discreteLegendreMinus_snd_inr {Ld : E → E → ℝ} {x : E × E}
    (hdiff : DifferentiableAt ℝ (discreteLegendreMinus Ld) x) :
    ContinuousLinearMap.snd ℝ E (StrongDual ℝ E) ∘L fderiv ℝ (discreteLegendreMinus Ld) x ∘L
      ContinuousLinearMap.inr ℝ E E =
      fderiv ℝ (fun q₁' ↦ discreteMomentumMinus Ld x.1 q₁') x.2 := by
  apply ContinuousLinearMap.ext; intro u₁
  have hsnd := (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).hasFDerivAt.comp x.2
    (hdiff.hasFDerivAt.comp x.2 ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) x.2)))
  have hval := DFunLike.congr_fun hsnd.fderiv u₁
  change fderiv ℝ (fun q₁' ↦ (discreteLegendreMinus Ld (x.1, q₁')).2) x.2 u₁ = _ at hval
  rw [show (fun q₁' ↦ (discreteLegendreMinus Ld (x.1, q₁')).2) =
      fun q₁' ↦ discreteMomentumMinus Ld x.1 q₁' from funext fun _ ↦ discreteLegendreMinus_snd Ld _]
    at hval
  simpa using hval.symm

private lemma isInvertible_fderiv_of_isLocalDiffeomorph {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {g : F₁ → F₂} (hg : IsLocalDiffeomorph 𝓘(ℝ, F₁) 𝓘(ℝ, F₂) ∞ g) (x : F₁) :
    DifferentiableAt ℝ g x ∧ (fderiv ℝ g x).IsInvertible := by
  refine ⟨mdifferentiableAt_iff_differentiableAt.mp ((hg x).mdifferentiableAt (by simp)), ?_⟩
  obtain ⟨e, he⟩ := hg.isInvertible_mfderiv (by simp) x
  refine ⟨(NormedSpace.fromTangentSpace x).symm.trans
    (e.trans (NormedSpace.fromTangentSpace (g x))), ?_⟩
  apply ContinuousLinearMap.ext; intro v
  have hv := DFunLike.congr_fun he ((NormedSpace.fromTangentSpace x).symm v)
  change (NormedSpace.fromTangentSpace (g x))
      ((e : TangentSpace 𝓘(ℝ, F₁) x →L[ℝ] TangentSpace 𝓘(ℝ, F₂) (g x))
        ((NormedSpace.fromTangentSpace x).symm v)) = _
  rw [hv, mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

/-- On a reflexive real normed space $E$, regularity implies $\mathbb{F}^- L^d$ is a smooth
local diffeomorphism. -/
theorem IsRegularDiscreteLagrangian.isLocalDiffeomorph_discreteLegendreMinus_of_surjective
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (hreg : IsRegularDiscreteLagrangian Ld) :
    IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendreMinus Ld) := by
  have hcompE : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  refine isLocalDiffeomorph_of_mfderiv_eq (contMDiff_discreteLegendreMinus hLd) (by simp) fun x ↦ ?_
  have hdiff := (contDiff_discreteLegendreMinus (n := ∞) (by simpa using hLd)).differentiable
    (by simp) x
  let T := fderiv ℝ (discreteLegendreMinus Ld) x
  have hfst := fderiv_discreteLegendreMinus_fst_comp hdiff
  have hsnd := fderiv_discreteLegendreMinus_snd_inr hdiff
  obtain ⟨e, he⟩ := hreg x.1 x.2
  have hM_eq : ContinuousLinearMap.snd ℝ E (StrongDual ℝ E) ∘L T ∘L
      ContinuousLinearMap.inr ℝ E E =
      (negDualAdjointEquiv hE e : E →L[ℝ] StrongDual ℝ E) := by
    rw [hsnd]
    apply ContinuousLinearMap.ext; intro u₁; apply ContinuousLinearMap.ext; intro u₀
    have he' : e u₀ = discreteMixedHessian Ld x.1 x.2 u₀ := DFunLike.congr_fun he u₀
    rw [ContinuousLinearEquiv.coe_coe, negDualAdjointEquiv_apply_apply, he',
      fderiv_discreteMomentumMinus_snd_apply Ld hLd x.1 x.2 u₀ u₁]
  have hT_inv : T.IsInvertible :=
    (ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hfst).mpr
      (hM_eq ▸ ContinuousLinearMap.isInvertible_equiv)
  obtain ⟨eT, heT⟩ := hT_inv
  refine ⟨(NormedSpace.fromTangentSpace x).trans
    (eT.trans (NormedSpace.fromTangentSpace (discreteLegendreMinus Ld x)).symm), ?_⟩
  rw [mfderiv_eq_fderiv]; apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearMap.comp_apply, ← heT, T]

/-- On a finite-dimensional real normed space $E$, regularity implies $\mathbb{F}^- L^d$ is a
smooth local diffeomorphism. -/
theorem IsRegularDiscreteLagrangian.isLocalDiffeomorph_discreteLegendreMinus
    [FiniteDimensional ℝ E] {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (hreg : IsRegularDiscreteLagrangian Ld) :
    IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendreMinus Ld) :=
  hreg.isLocalDiffeomorph_discreteLegendreMinus_of_surjective
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional hLd

/-- If $\mathbb{F}^+ L^d$ is a smooth local diffeomorphism, then $L^d$ is regular. -/
theorem isRegularDiscreteLagrangian_of_isLocalDiffeomorph_discreteLegendrePlus
    {Ld : E → E → ℝ}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendrePlus Ld)) :
    IsRegularDiscreteLagrangian Ld := by
  intro q₀ q₁
  let x : E × E := (q₀, q₁)
  obtain ⟨hdiff, hT_inv⟩ := isInvertible_fderiv_of_isLocalDiffeomorph hf x
  let swapL : (E × E) →L[ℝ] (E × E) :=
    (ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E)
  let swapInv : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.equivOfInverse' swapL swapL
    (by apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; rfl)
    (by apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; rfl)
  let T := fderiv ℝ (discreteLegendrePlus Ld) x
  let T' := T.comp (swapInv : E × E →L[ℝ] E × E)
  have hfst : ContinuousLinearMap.fst ℝ E (StrongDual ℝ E) ∘L T' =
      ContinuousLinearMap.fst ℝ E E := by
    apply ContinuousLinearMap.ext; intro v
    have h1 := ((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt.comp x
        hdiff.hasFDerivAt).fderiv
    rw [show (⇑(ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) ∘ discreteLegendrePlus Ld) =
        Prod.snd from funext (discreteLegendrePlus_fst Ld), fderiv_snd] at h1
    simpa [T', T, swapInv, swapL] using (DFunLike.congr_fun h1 (swapInv v)).symm
  have hblock : ContinuousLinearMap.snd ℝ E (StrongDual ℝ E) ∘L T' ∘L
      ContinuousLinearMap.inr ℝ E E = discreteMixedHessian Ld q₀ q₁ := by
    apply ContinuousLinearMap.ext; intro u₀
    have hdiff' : HasFDerivAt (discreteLegendrePlus Ld) T ((fun q : E ↦ (q, x.2)) x.1) := by
      simpa [T] using hdiff.hasFDerivAt
    have hsnd := (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).hasFDerivAt.comp x.1
      (hdiff'.comp x.1 ((hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2 x.1)))
    have hval := DFunLike.congr_fun hsnd.fderiv u₀
    change fderiv ℝ (fun q ↦ (discreteLegendrePlus Ld (q, x.2)).2) x.1 u₀ = _ at hval
    rw [show (fun q ↦ (discreteLegendrePlus Ld (q, x.2)).2) =
        fun q ↦ discreteMomentumPlus Ld q x.2 from funext fun _ ↦ discreteLegendrePlus_snd Ld _,
      ← discreteMixedHessian_def] at hval
    simpa [T', T, swapInv, swapL, x] using hval.symm
  have hT'_inv : T'.IsInvertible := hT_inv.comp ContinuousLinearMap.isInvertible_equiv
  exact hblock ▸ (ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hfst).mp hT'_inv

/-- On a complete real normed space $E$, $\mathbb{F}^+ L^d$ is a smooth local diffeomorphism iff
$L^d$ is regular. -/
theorem isLocalDiffeomorph_discreteLegendrePlus_iff [CompleteSpace E] {Ld : E → E → ℝ}
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendrePlus Ld) ↔
      IsRegularDiscreteLagrangian Ld :=
  ⟨isRegularDiscreteLagrangian_of_isLocalDiffeomorph_discreteLegendrePlus,
    fun hreg ↦ hreg.isLocalDiffeomorph_discreteLegendrePlus hLd⟩

/-- On a reflexive real normed space $E$, if $\mathbb{F}^- L^d$ is a smooth local diffeomorphism,
then $L^d$ is regular. -/
theorem isRegularDiscreteLagrangian_of_isLocalDiffeomorph_discreteLegendreMinus_of_surjective
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendreMinus Ld)) :
    IsRegularDiscreteLagrangian Ld := by
  intro q₀ q₁
  let x : E × E := (q₀, q₁)
  obtain ⟨hdiff, hT_inv⟩ := isInvertible_fderiv_of_isLocalDiffeomorph hf x
  have hM_inv : (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E) ∘L
      fderiv ℝ (discreteLegendreMinus Ld) x ∘L ContinuousLinearMap.inr ℝ E E).IsInvertible :=
    (ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq
      (fderiv_discreteLegendreMinus_fst_comp hdiff)).mp hT_inv
  rw [fderiv_discreteLegendreMinus_snd_inr hdiff] at hM_inv
  obtain ⟨eM, heM⟩ := hM_inv
  refine ⟨negDualAdjointEquiv hE eM, ?_⟩
  apply ContinuousLinearMap.ext; intro u₀; apply ContinuousLinearMap.ext; intro u₁
  have heM' : eM u₁ = fderiv ℝ (fun q₁' ↦ discreteMomentumMinus Ld x.1 q₁') x.2 u₁ :=
    DFunLike.congr_fun heM u₁
  rw [ContinuousLinearEquiv.coe_coe, negDualAdjointEquiv_apply_apply, heM',
    fderiv_discreteMomentumMinus_snd_apply Ld hLd q₀ q₁ u₀ u₁, neg_neg]

/-- On a reflexive real normed space $E$, $\mathbb{F}^- L^d$ is a smooth local diffeomorphism iff
$L^d$ is regular. -/
theorem isLocalDiffeomorph_discreteLegendreMinus_iff_of_surjective
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendreMinus Ld) ↔
      IsRegularDiscreteLagrangian Ld :=
  ⟨isRegularDiscreteLagrangian_of_isLocalDiffeomorph_discreteLegendreMinus_of_surjective hE hLd,
    fun hreg ↦ hreg.isLocalDiffeomorph_discreteLegendreMinus_of_surjective hE hLd⟩

/-- On a finite-dimensional real normed space $E$, $\mathbb{F}^- L^d$ is a smooth local
diffeomorphism iff $L^d$ is regular. -/
theorem isLocalDiffeomorph_discreteLegendreMinus_iff [FiniteDimensional ℝ E] {Ld : E → E → ℝ}
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendreMinus Ld) ↔
      IsRegularDiscreteLagrangian Ld :=
  isLocalDiffeomorph_discreteLegendreMinus_iff_of_surjective
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional hLd

/-- On a finite-dimensional real normed space $E$, nondegeneracy of $\omega^d$ implies both
$\mathbb{F}^\pm L^d$ are smooth local diffeomorphisms. -/
theorem isLocalDiffeomorph_discreteLegendre_of_isNondegenerate [FiniteDimensional ℝ E]
    {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (hnd : (discretePoincareCartanTwo Ld hLd).IsNondegenerate) :
    IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendrePlus Ld) ∧
      IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞
        (discreteLegendreMinus Ld) := by
  have hreg :=
    (isRegularDiscreteLagrangian_iff_isNondegenerate_discretePoincareCartanTwo hLd).mpr hnd
  exact ⟨hreg.isLocalDiffeomorph_discreteLegendrePlus hLd,
    hreg.isLocalDiffeomorph_discreteLegendreMinus hLd⟩

/-- On a finite-dimensional real normed space $E$, symplecticity of $\omega^d$ implies both
$\mathbb{F}^\pm L^d$ are smooth local diffeomorphisms. -/
theorem isLocalDiffeomorph_discreteLegendre_of_isSymplectic [FiniteDimensional ℝ E]
    {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (hsymp : (discretePoincareCartanTwo Ld hLd).IsSymplectic) :
    IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendrePlus Ld) ∧
      IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendreMinus Ld) :=
  isLocalDiffeomorph_discreteLegendre_of_isNondegenerate hLd hsymp.isNondegenerate

/-- On a finite-dimensional real normed space $E$, $\omega^d$ is symplectic iff both
$\mathbb{F}^\pm L^d$ are smooth local diffeomorphisms. -/
theorem isSymplectic_discretePoincareCartanTwo_iff_isLocalDiffeomorph [FiniteDimensional ℝ E]
    {Ld : E → E → ℝ} (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    (discretePoincareCartanTwo Ld hLd).IsSymplectic ↔
      IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞ (discreteLegendrePlus Ld) ∧
        IsLocalDiffeomorph 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) ∞
          (discreteLegendreMinus Ld) :=
  ⟨isLocalDiffeomorph_discreteLegendre_of_isSymplectic hLd, fun ⟨hp, _⟩ ↦
    (isRegularDiscreteLagrangian_iff_isSymplectic_discretePoincareCartanTwo hLd).mp
      (isRegularDiscreteLagrangian_of_isLocalDiffeomorph_discreteLegendrePlus hp)⟩

end DiscretePoincareCartan

/-! ### 4. Right and Left Discrete Hamilton's Equations -/

section DiscreteHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right discrete Hamiltonian $H^{d+}(q_0, p_1) = p_1(q_1(q_0, p_1)) - L^d(q_0, q_1(q_0, p_1))$.
-/
def rightDiscreteHamiltonian (Ld : E → E → ℝ) (q₁_fn : E × StrongDual ℝ E → E)
    (z : E × StrongDual ℝ E) : ℝ := z.2 (q₁_fn z) - Ld z.1 (q₁_fn z)
theorem rightDiscreteHamiltonian_def (Ld : E → E → ℝ) (q₁_fn : E × StrongDual ℝ E → E) :
    rightDiscreteHamiltonian Ld q₁_fn =
      fun z : E × StrongDual ℝ E ↦ z.2 (q₁_fn z) - Ld z.1 (q₁_fn z) := by rfl
@[simp, grind =] theorem rightDiscreteHamiltonian_apply (Ld : E → E → ℝ)
    (q₁_fn : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) :
    rightDiscreteHamiltonian Ld q₁_fn z = z.2 (q₁_fn z) - Ld z.1 (q₁_fn z) := by rfl

/-- Left discrete Hamiltonian $H^{d-}(q_1, p_0) = -p_0(q_0(q_1, p_0)) - L^d(q_0(q_1, p_0), q_1)$.
-/
def leftDiscreteHamiltonian (Ld : E → E → ℝ) (q₀_fn : E × StrongDual ℝ E → E)
    (z : E × StrongDual ℝ E) : ℝ := -z.2 (q₀_fn z) - Ld (q₀_fn z) z.1
theorem leftDiscreteHamiltonian_def (Ld : E → E → ℝ) (q₀_fn : E × StrongDual ℝ E → E) :
    leftDiscreteHamiltonian Ld q₀_fn =
      fun z : E × StrongDual ℝ E ↦ -z.2 (q₀_fn z) - Ld (q₀_fn z) z.1 := by rfl
@[simp, grind =] theorem leftDiscreteHamiltonian_apply (Ld : E → E → ℝ)
    (q₀_fn : E × StrongDual ℝ E → E) (z : E × StrongDual ℝ E) :
    leftDiscreteHamiltonian Ld q₀_fn z = -z.2 (q₀_fn z) - Ld (q₀_fn z) z.1 := by rfl

/-- Joint Fréchet derivative of `rightDiscreteHamiltonian` at $(q_0, p_1)$ under the right
Legendre relation $p_1 = D_2 L^d(q_0, q_1(q_0, p_1))$. -/
theorem hasFDerivAt_rightDiscreteHamiltonian {Ld : E → E → ℝ}
    {q₁_fn : E × StrongDual ℝ E → E} {q₀ : E} {p₁ : StrongDual ℝ E}
    (hq₁ : DifferentiableAt ℝ q₁_fn (q₀, p₁))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_fn (q₀, p₁)))
    (hp₁ : discreteMomentumPlus Ld q₀ (q₁_fn (q₀, p₁)) = p₁) :
    HasFDerivAt (rightDiscreteHamiltonian Ld q₁_fn)
      ((discreteMomentumMinus Ld q₀ (q₁_fn (q₀, p₁))).comp
          (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) +
        (ContinuousLinearMap.apply ℝ ℝ (q₁_fn (q₀, p₁))).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)))
      (q₀, p₁) := by
  let z₀ : E × StrongDual ℝ E := (q₀, p₁)
  have hpair : HasFDerivAt (fun z : E × StrongDual ℝ E ↦ z.2 (q₁_fn z)) _ z₀ :=
    (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).hasFDerivAt.clm_apply hq₁.hasFDerivAt
  have hmap : HasFDerivAt (fun z : E × StrongDual ℝ E ↦ (z.1, q₁_fn z)) _ z₀ :=
    (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt.prodMk hq₁.hasFDerivAt
  have hLcomp := (by simpa [z₀] using hLd.hasFDerivAt : HasFDerivAt (Function.uncurry Ld) _
      ((fun z : E × StrongDual ℝ E ↦ (z.1, q₁_fn z)) z₀)).comp z₀ hmap
  change HasFDerivAt (fun z : E × StrongDual ℝ E ↦ Ld z.1 (q₁_fn z)) _ z₀ at hLcomp
  rw [rightDiscreteHamiltonian_def]; convert hpair.sub hLcomp using 1
  apply ContinuousLinearMap.ext; rintro ⟨δq₀, δp₁⟩
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply]
  rw [fderiv_uncurry_split hLd (δq₀, fderiv ℝ q₁_fn z₀ (δq₀, δp₁)),
    ← discreteMomentumPlus_apply, hp₁, discreteMomentumMinus_apply]; ring

/-- Right discrete Hamilton's second equation: $D_2 H^{d+}(q_0, p_1)(\delta p_1) = \delta p_1(q_1)$.
-/
theorem fderiv_rightDiscreteHamiltonian_snd {Ld : E → E → ℝ}
    {q₁_fn : E × StrongDual ℝ E → E} {q₀ : E} {p₁ : StrongDual ℝ E}
    (hq₁ : DifferentiableAt ℝ q₁_fn (q₀, p₁))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_fn (q₀, p₁)))
    (hp₁ : discreteMomentumPlus Ld q₀ (q₁_fn (q₀, p₁)) = p₁) (δp₁ : StrongDual ℝ E) :
    fderiv ℝ (fun p ↦ rightDiscreteHamiltonian Ld q₁_fn (q₀, p)) p₁ δp₁ =
      δp₁ (q₁_fn (q₀, p₁)) := by
  have h := (hasFDerivAt_rightDiscreteHamiltonian hq₁ hLd hp₁ : HasFDerivAt _ _
      ((fun p : StrongDual ℝ E ↦ (q₀, p)) p₁)).comp p₁
      ((hasFDerivAt_const q₀ p₁).prodMk (hasFDerivAt_id (𝕜 := ℝ) p₁))
  change HasFDerivAt (fun p ↦ rightDiscreteHamiltonian Ld q₁_fn (q₀, p)) _ p₁ at h
  rw [h.fderiv]; simp

/-- Right discrete Hamilton's first equation: $D_1 H^{d+}(q_0, p_1) = p_0 = -D_1 L^d(q_0, q_1)$. -/
theorem fderiv_rightDiscreteHamiltonian_fst {Ld : E → E → ℝ}
    {q₁_fn : E × StrongDual ℝ E → E} {q₀ : E} {p₁ : StrongDual ℝ E}
    (hq₁ : DifferentiableAt ℝ q₁_fn (q₀, p₁))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_fn (q₀, p₁)))
    (hp₁ : discreteMomentumPlus Ld q₀ (q₁_fn (q₀, p₁)) = p₁) :
    fderiv ℝ (fun q ↦ rightDiscreteHamiltonian Ld q₁_fn (q, p₁)) q₀ =
      discreteMomentumMinus Ld q₀ (q₁_fn (q₀, p₁)) := by
  have h := (hasFDerivAt_rightDiscreteHamiltonian hq₁ hLd hp₁ : HasFDerivAt _ _
      ((fun q : E ↦ (q, p₁)) q₀)).comp q₀
      ((hasFDerivAt_id (𝕜 := ℝ) q₀).prodMk (hasFDerivAt_const p₁ q₀))
  change HasFDerivAt (fun q ↦ rightDiscreteHamiltonian Ld q₁_fn (q, p₁)) _ q₀ at h
  apply ContinuousLinearMap.ext; intro δq₀; rw [h.fderiv]; simp

/-- Joint Fréchet derivative of `leftDiscreteHamiltonian` at $(q_1, p_0)$ under the left Legendre
relation $p_0 = -D_1 L^d(q_0(q_1, p_0), q_1)$. -/
theorem hasFDerivAt_leftDiscreteHamiltonian {Ld : E → E → ℝ}
    {q₀_fn : E × StrongDual ℝ E → E} {q₁ : E} {p₀ : StrongDual ℝ E}
    (hq₀ : DifferentiableAt ℝ q₀_fn (q₁, p₀))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_fn (q₁, p₀), q₁))
    (hp₀ : discreteMomentumMinus Ld (q₀_fn (q₁, p₀)) q₁ = p₀) :
    HasFDerivAt (leftDiscreteHamiltonian Ld q₀_fn)
      (-(discreteMomentumPlus Ld (q₀_fn (q₁, p₀)) q₁).comp
          (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)) -
        (ContinuousLinearMap.apply ℝ ℝ (q₀_fn (q₁, p₀))).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)))
      (q₁, p₀) := by
  let z₀ : E × StrongDual ℝ E := (q₁, p₀)
  have hpair : HasFDerivAt (fun z : E × StrongDual ℝ E ↦ z.2 (q₀_fn z)) _ z₀ :=
    (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).hasFDerivAt.clm_apply hq₀.hasFDerivAt
  have hmap : HasFDerivAt (fun z : E × StrongDual ℝ E ↦ (q₀_fn z, z.1)) _ z₀ :=
    hq₀.hasFDerivAt.prodMk (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt
  have hLcomp := (by simpa [z₀] using hLd.hasFDerivAt : HasFDerivAt (Function.uncurry Ld) _
      ((fun z : E × StrongDual ℝ E ↦ (q₀_fn z, z.1)) z₀)).comp z₀ hmap
  change HasFDerivAt (fun z : E × StrongDual ℝ E ↦ Ld (q₀_fn z) z.1) _ z₀ at hLcomp
  rw [leftDiscreteHamiltonian_def]; convert hpair.neg.sub hLcomp using 1
  apply ContinuousLinearMap.ext; rintro ⟨δq₁, δp₀⟩
  simp only [sub_apply, neg_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply]
  rw [fderiv_uncurry_split hLd (fderiv ℝ q₀_fn z₀ (δq₁, δp₀), δq₁)]
  have h := DFunLike.congr_fun hp₀ (fderiv ℝ q₀_fn z₀ (δq₁, δp₀))
  rw [discreteMomentumMinus_apply] at h; rw [discreteMomentumPlus_apply]; linarith

/-- Left discrete Hamilton's first equation:
$-D_2 H^{d-}(q_1, p_0)(\delta p_0) = \delta p_0(q_0)$. -/
theorem neg_fderiv_leftDiscreteHamiltonian_snd {Ld : E → E → ℝ}
    {q₀_fn : E × StrongDual ℝ E → E} {q₁ : E} {p₀ : StrongDual ℝ E}
    (hq₀ : DifferentiableAt ℝ q₀_fn (q₁, p₀))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_fn (q₁, p₀), q₁))
    (hp₀ : discreteMomentumMinus Ld (q₀_fn (q₁, p₀)) q₁ = p₀) (δp₀ : StrongDual ℝ E) :
    -fderiv ℝ (fun p ↦ leftDiscreteHamiltonian Ld q₀_fn (q₁, p)) p₀ δp₀ =
      δp₀ (q₀_fn (q₁, p₀)) := by
  have h := (hasFDerivAt_leftDiscreteHamiltonian hq₀ hLd hp₀ : HasFDerivAt _ _
      ((fun p : StrongDual ℝ E ↦ (q₁, p)) p₀)).comp p₀
      ((hasFDerivAt_const q₁ p₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) p₀))
  change HasFDerivAt (fun p ↦ leftDiscreteHamiltonian Ld q₀_fn (q₁, p)) _ p₀ at h
  rw [h.fderiv]; simp

/-- Left discrete Hamilton's second equation:
$-D_1 H^{d-}(q_1, p_0) = p_1 = D_2 L^d(q_0, q_1)$. -/
theorem neg_fderiv_leftDiscreteHamiltonian_fst {Ld : E → E → ℝ}
    {q₀_fn : E × StrongDual ℝ E → E} {q₁ : E} {p₀ : StrongDual ℝ E}
    (hq₀ : DifferentiableAt ℝ q₀_fn (q₁, p₀))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_fn (q₁, p₀), q₁))
    (hp₀ : discreteMomentumMinus Ld (q₀_fn (q₁, p₀)) q₁ = p₀) :
    -fderiv ℝ (fun q ↦ leftDiscreteHamiltonian Ld q₀_fn (q, p₀)) q₁ =
      discreteMomentumPlus Ld (q₀_fn (q₁, p₀)) q₁ := by
  have h := (hasFDerivAt_leftDiscreteHamiltonian hq₀ hLd hp₀ : HasFDerivAt _ _
      ((fun q : E ↦ (q, p₀)) q₁)).comp q₁
      ((hasFDerivAt_id (𝕜 := ℝ) q₁).prodMk (hasFDerivAt_const p₀ q₁))
  change HasFDerivAt (fun q ↦ leftDiscreteHamiltonian Ld q₀_fn (q, p₀)) _ q₁ at h
  apply ContinuousLinearMap.ext; intro δq₁; rw [neg_apply, h.fderiv]; simp

end DiscreteHamiltonian

/-! ### 5. Coordinate Vector Realization on `Fin n → ℝ` -/

section CoordinateHamiltonian

/-- Coordinate covector embedding $p \in \mathbb{R}^n \mapsto (v \mapsto \sum_i p_i v_i) \in
(\mathbb{R}^n)^*$. -/
noncomputable def coordMomentumToStrongDual (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] StrongDual ℝ (Fin n → ℝ) :=
  ∑ i : Fin n, (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) ℝ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
theorem coordMomentumToStrongDual_def (n : ℕ) :
    coordMomentumToStrongDual n = ∑ i : Fin n, (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) ℝ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) := by rfl
@[simp, grind =] theorem coordMomentumToStrongDual_apply (n : ℕ) (p v : Fin n → ℝ) :
    coordMomentumToStrongDual n p v = ∑ i : Fin n, p i * v i := by
  rw [coordMomentumToStrongDual_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight (p i)) v = _
  simp [mul_comm]

/-- Coordinate right discrete Hamiltonian $H^{d+}_{\mathrm{coord}}(q_0, p_1) =
\sum_i p_{1, i} q_{1, i}(q_0, p_1) - L^d(q_0, q_1(q_0, p_1))$ on $\mathbb{R}^n \times \mathbb{R}^n$.
-/
def coordRightDiscreteHamiltonian {n : ℕ} (Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (q₁_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ))
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∑ i : Fin n, z.2 i * q₁_coord z i) - Ld z.1 (q₁_coord z)
theorem coordRightDiscreteHamiltonian_def {n : ℕ} (Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (q₁_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)) :
    coordRightDiscreteHamiltonian Ld q₁_coord =
      fun z ↦ (∑ i : Fin n, z.2 i * q₁_coord z i) - Ld z.1 (q₁_coord z) := by rfl
@[simp, grind =] theorem coordRightDiscreteHamiltonian_apply {n : ℕ}
    (Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (q₁_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ))
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    coordRightDiscreteHamiltonian Ld q₁_coord z =
      (∑ i : Fin n, z.2 i * q₁_coord z i) - Ld z.1 (q₁_coord z) := by rfl

/-- In Darboux coordinates on $\mathbb{R}^n$, the partial-derivative vector
$D_2 H^{d+}_{\mathrm{coord}}(q_0, p_1)$ equals $q_1(q_0, p_1)$ in `Fin n → ℝ`. -/
theorem coordRightDiscreteHamiltonian_grad_snd {n : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {q₁_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} {q₀ p₁ : Fin n → ℝ}
    (hq₁ : DifferentiableAt ℝ q₁_coord (q₀, p₁))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_coord (q₀, p₁)))
    (hp₁ : discreteMomentumPlus Ld q₀ (q₁_coord (q₀, p₁)) = coordMomentumToStrongDual n p₁) :
    (fun i : Fin n ↦
      fderiv ℝ (fun p ↦ coordRightDiscreteHamiltonian Ld q₁_coord (q₀, p)) p₁ (Pi.single i 1)) =
      q₁_coord (q₀, p₁) := by
  let dualToCoord : StrongDual ℝ (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin n ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have hli : ∀ p : Fin n → ℝ, dualToCoord (coordMomentumToStrongDual n p) = p := fun p ↦ by
    ext i; simp [dualToCoord, coordMomentumToStrongDual_apply, Pi.single_apply]
  let q₁_fn : (Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ) → (Fin n → ℝ) :=
    fun z ↦ q₁_coord (z.1, dualToCoord z.2)
  have hq₁_eq : q₁_fn (q₀, coordMomentumToStrongDual n p₁) = q₁_coord (q₀, p₁) := by
    simp [q₁_fn, hli p₁]
  have hmap : DifferentiableAt ℝ
      (fun z : (Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ) ↦ (z.1, dualToCoord z.2))
      (q₀, coordMomentumToStrongDual n p₁) :=
    differentiableAt_fst.prodMk (dualToCoord.differentiableAt.comp _ differentiableAt_snd)
  have hq₁_fn : DifferentiableAt ℝ q₁_fn (q₀, coordMomentumToStrongDual n p₁) :=
    DifferentiableAt.comp (q₀, coordMomentumToStrongDual n p₁)
      (by simpa [hli p₁] using hq₁) hmap
  have hH_eq : (fun p : Fin n → ℝ ↦ coordRightDiscreteHamiltonian Ld q₁_coord (q₀, p)) =
      fun p ↦ rightDiscreteHamiltonian Ld q₁_fn (q₀, coordMomentumToStrongDual n p) :=
    funext fun p ↦ by
      rw [coordRightDiscreteHamiltonian_apply, rightDiscreteHamiltonian_apply]
      simp [q₁_fn, hli p, coordMomentumToStrongDual_apply]
  ext i; rw [hH_eq]
  have hcomp := (hasFDerivAt_rightDiscreteHamiltonian hq₁_fn (by simpa [hq₁_eq] using hLd)
    (by simpa [hq₁_eq] using hp₁) : HasFDerivAt _ _
      ((fun p : Fin n → ℝ ↦ (q₀, coordMomentumToStrongDual n p)) p₁)).comp p₁
      ((hasFDerivAt_const q₀ p₁).prodMk (coordMomentumToStrongDual n).hasFDerivAt)
  change HasFDerivAt
    (fun p : Fin n → ℝ ↦ rightDiscreteHamiltonian Ld q₁_fn (q₀, coordMomentumToStrongDual n p))
    _ p₁ at hcomp
  have hval := DFunLike.congr_fun hcomp.fderiv (Pi.single i 1)
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.apply_apply, map_zero, zero_add, hq₁_eq,
    coordMomentumToStrongDual_apply] at hval
  rw [hval, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def coordDualToVec (n : ℕ) : StrongDual ℝ (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)

private lemma coordDualToVec_coordMomentumToStrongDual (n : ℕ) (p : Fin n → ℝ) :
    coordDualToVec n (coordMomentumToStrongDual n p) = p := by
  ext i; simp [coordDualToVec, coordMomentumToStrongDual_apply, Pi.single_apply]

private lemma coordMomentumToStrongDual_single (n : ℕ) (p : Fin n → ℝ) (i : Fin n) :
    coordMomentumToStrongDual n p (Pi.single i 1) = p i := by
  rw [coordMomentumToStrongDual_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- In Darboux coordinates on $\mathbb{R}^n$, the Fréchet derivative
$D_1 H^{d+}_{\mathrm{coord}}(q_0, p_1)$ equals `discreteMomentumMinus Ld q₀ (q₁_coord (q₀, p₁))`.
-/
theorem fderiv_coordRightDiscreteHamiltonian_fst {n : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {q₁_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} {q₀ p₁ : Fin n → ℝ}
    (hq₁ : DifferentiableAt ℝ q₁_coord (q₀, p₁))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_coord (q₀, p₁)))
    (hp₁ : discreteMomentumPlus Ld q₀ (q₁_coord (q₀, p₁)) = coordMomentumToStrongDual n p₁) :
    fderiv ℝ (fun q ↦ coordRightDiscreteHamiltonian Ld q₁_coord (q, p₁)) q₀ =
      discreteMomentumMinus Ld q₀ (q₁_coord (q₀, p₁)) := by
  let q₁_fn : (Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ) → (Fin n → ℝ) :=
    fun z ↦ q₁_coord (z.1, coordDualToVec n z.2)
  have hq₁_eq : q₁_fn (q₀, coordMomentumToStrongDual n p₁) = q₁_coord (q₀, p₁) := by
    simp [q₁_fn, coordDualToVec_coordMomentumToStrongDual]
  have hmap : DifferentiableAt ℝ
      (fun z : (Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ) ↦ (z.1, coordDualToVec n z.2))
      (q₀, coordMomentumToStrongDual n p₁) :=
    differentiableAt_fst.prodMk ((coordDualToVec n).differentiableAt.comp _ differentiableAt_snd)
  have hq₁_fn : DifferentiableAt ℝ q₁_fn (q₀, coordMomentumToStrongDual n p₁) :=
    DifferentiableAt.comp (q₀, coordMomentumToStrongDual n p₁)
      (by simpa [coordDualToVec_coordMomentumToStrongDual] using hq₁) hmap
  have hH_eq : (fun q : Fin n → ℝ ↦ coordRightDiscreteHamiltonian Ld q₁_coord (q, p₁)) =
      fun q ↦ rightDiscreteHamiltonian Ld q₁_fn (q, coordMomentumToStrongDual n p₁) :=
    funext fun q ↦ by
      rw [coordRightDiscreteHamiltonian_apply, rightDiscreteHamiltonian_apply]
      simp [q₁_fn, coordDualToVec_coordMomentumToStrongDual, coordMomentumToStrongDual_apply]
  rw [hH_eq]
  simpa [hq₁_eq] using fderiv_rightDiscreteHamiltonian_fst hq₁_fn
    (by simpa [hq₁_eq] using hLd) (by simpa [hq₁_eq] using hp₁)

/-- In Darboux coordinates on $\mathbb{R}^n$, the gradient vector
$D_1 H^{d+}_{\mathrm{coord}}(q_0, p_1)$ equals the componentwise left discrete momentum
$-D_1 L^d(q_0, q_1(q_0, p_1))$ in `Fin n → ℝ`. -/
theorem coordRightDiscreteHamiltonian_grad_fst {n : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {q₁_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} {q₀ p₁ : Fin n → ℝ}
    (hq₁ : DifferentiableAt ℝ q₁_coord (q₀, p₁))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_coord (q₀, p₁)))
    (hp₁ : discreteMomentumPlus Ld q₀ (q₁_coord (q₀, p₁)) = coordMomentumToStrongDual n p₁) :
    (fun i : Fin n ↦
      fderiv ℝ (fun q ↦ coordRightDiscreteHamiltonian Ld q₁_coord (q, p₁)) q₀
        (Pi.single i 1)) =
      fun i : Fin n ↦ discreteMomentumMinus Ld q₀ (q₁_coord (q₀, p₁)) (Pi.single i 1) := by
  ext i; rw [fderiv_coordRightDiscreteHamiltonian_fst hq₁ hLd hp₁]

/-- In Darboux coordinates on $\mathbb{R}^n$, when $p_0$ represents the left discrete momentum
$-D_1 L^d(q_0, q_1(q_0, p_1))$, the gradient vector $D_1 H^{d+}_{\mathrm{coord}}(q_0, p_1)$
equals $p_0$. -/
theorem coordRightDiscreteHamiltonian_grad_fst_eq {n : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {q₁_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} {q₀ p₀ p₁ : Fin n → ℝ}
    (hq₁ : DifferentiableAt ℝ q₁_coord (q₀, p₁))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁_coord (q₀, p₁)))
    (hp₁ : discreteMomentumPlus Ld q₀ (q₁_coord (q₀, p₁)) = coordMomentumToStrongDual n p₁)
    (hp₀ : discreteMomentumMinus Ld q₀ (q₁_coord (q₀, p₁)) = coordMomentumToStrongDual n p₀) :
    (fun i : Fin n ↦
      fderiv ℝ (fun q ↦ coordRightDiscreteHamiltonian Ld q₁_coord (q, p₁)) q₀
        (Pi.single i 1)) = p₀ := by
  rw [coordRightDiscreteHamiltonian_grad_fst hq₁ hLd hp₁, hp₀]
  ext i; exact coordMomentumToStrongDual_single n p₀ i

/-- Coordinate left discrete Hamiltonian $H^{d-}_{\mathrm{coord}}(q_1, p_0) =
-\sum_i p_{0, i} q_{0, i}(q_1, p_0) - L^d(q_0(q_1, p_0), q_1)$ on $\mathbb{R}^n \times
\mathbb{R}^n$. -/
def coordLeftDiscreteHamiltonian {n : ℕ} (Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (q₀_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ))
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  -(∑ i : Fin n, z.2 i * q₀_coord z i) - Ld (q₀_coord z) z.1
theorem coordLeftDiscreteHamiltonian_def {n : ℕ} (Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (q₀_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)) :
    coordLeftDiscreteHamiltonian Ld q₀_coord =
      fun z ↦ -(∑ i : Fin n, z.2 i * q₀_coord z i) - Ld (q₀_coord z) z.1 := by rfl
@[simp, grind =] theorem coordLeftDiscreteHamiltonian_apply {n : ℕ}
    (Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (q₀_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ))
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    coordLeftDiscreteHamiltonian Ld q₀_coord z =
      -(∑ i : Fin n, z.2 i * q₀_coord z i) - Ld (q₀_coord z) z.1 := by rfl

/-- In Darboux coordinates on $\mathbb{R}^n$, the negated partial-derivative vector
$-D_2 H^{d-}_{\mathrm{coord}}(q_1, p_0)$ equals $q_0(q_1, p_0)$ in `Fin n → ℝ`. -/
theorem coordLeftDiscreteHamiltonian_grad_snd {n : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {q₀_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} {q₁ p₀ : Fin n → ℝ}
    (hq₀ : DifferentiableAt ℝ q₀_coord (q₁, p₀))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_coord (q₁, p₀), q₁))
    (hp₀ : discreteMomentumMinus Ld (q₀_coord (q₁, p₀)) q₁ = coordMomentumToStrongDual n p₀) :
    (fun i : Fin n ↦
      -fderiv ℝ (fun p ↦ coordLeftDiscreteHamiltonian Ld q₀_coord (q₁, p)) p₀
        (Pi.single i 1)) =
      q₀_coord (q₁, p₀) := by
  let q₀_fn : (Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ) → (Fin n → ℝ) :=
    fun z ↦ q₀_coord (z.1, coordDualToVec n z.2)
  have hq₀_eq : q₀_fn (q₁, coordMomentumToStrongDual n p₀) = q₀_coord (q₁, p₀) := by
    simp [q₀_fn, coordDualToVec_coordMomentumToStrongDual]
  have hmap : DifferentiableAt ℝ
      (fun z : (Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ) ↦ (z.1, coordDualToVec n z.2))
      (q₁, coordMomentumToStrongDual n p₀) :=
    differentiableAt_fst.prodMk ((coordDualToVec n).differentiableAt.comp _ differentiableAt_snd)
  have hq₀_fn : DifferentiableAt ℝ q₀_fn (q₁, coordMomentumToStrongDual n p₀) :=
    DifferentiableAt.comp (q₁, coordMomentumToStrongDual n p₀)
      (by simpa [coordDualToVec_coordMomentumToStrongDual] using hq₀) hmap
  have hH_eq : (fun p : Fin n → ℝ ↦ coordLeftDiscreteHamiltonian Ld q₀_coord (q₁, p)) =
      fun p ↦ leftDiscreteHamiltonian Ld q₀_fn (q₁, coordMomentumToStrongDual n p) :=
    funext fun p ↦ by
      rw [coordLeftDiscreteHamiltonian_apply, leftDiscreteHamiltonian_apply]
      simp [q₀_fn, coordDualToVec_coordMomentumToStrongDual, coordMomentumToStrongDual_apply]
  ext i; rw [hH_eq]
  have hcomp := (hasFDerivAt_leftDiscreteHamiltonian hq₀_fn (by simpa [hq₀_eq] using hLd)
    (by simpa [hq₀_eq] using hp₀) : HasFDerivAt _ _
      ((fun p : Fin n → ℝ ↦ (q₁, coordMomentumToStrongDual n p)) p₀)).comp p₀
      ((hasFDerivAt_const q₁ p₀).prodMk (coordMomentumToStrongDual n).hasFDerivAt)
  change HasFDerivAt
    (fun p : Fin n → ℝ ↦ leftDiscreteHamiltonian Ld q₀_fn (q₁, coordMomentumToStrongDual n p))
    _ p₀ at hcomp
  have hval := DFunLike.congr_fun hcomp.fderiv (Pi.single i 1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    sub_apply, neg_apply] at hval
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.apply_apply, map_zero, neg_zero, zero_sub, hq₀_eq,
    coordMomentumToStrongDual_apply] at hval
  rw [hval, neg_neg, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- In Darboux coordinates on $\mathbb{R}^n$, the negated Fréchet derivative
$-D_1 H^{d-}_{\mathrm{coord}}(q_1, p_0)$ equals `discreteMomentumPlus Ld (q₀_coord (q₁, p₀)) q₁`.
-/
theorem fderiv_coordLeftDiscreteHamiltonian_fst {n : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {q₀_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} {q₁ p₀ : Fin n → ℝ}
    (hq₀ : DifferentiableAt ℝ q₀_coord (q₁, p₀))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_coord (q₁, p₀), q₁))
    (hp₀ : discreteMomentumMinus Ld (q₀_coord (q₁, p₀)) q₁ = coordMomentumToStrongDual n p₀) :
    -fderiv ℝ (fun q ↦ coordLeftDiscreteHamiltonian Ld q₀_coord (q, p₀)) q₁ =
      discreteMomentumPlus Ld (q₀_coord (q₁, p₀)) q₁ := by
  let q₀_fn : (Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ) → (Fin n → ℝ) :=
    fun z ↦ q₀_coord (z.1, coordDualToVec n z.2)
  have hq₀_eq : q₀_fn (q₁, coordMomentumToStrongDual n p₀) = q₀_coord (q₁, p₀) := by
    simp [q₀_fn, coordDualToVec_coordMomentumToStrongDual]
  have hmap : DifferentiableAt ℝ
      (fun z : (Fin n → ℝ) × StrongDual ℝ (Fin n → ℝ) ↦ (z.1, coordDualToVec n z.2))
      (q₁, coordMomentumToStrongDual n p₀) :=
    differentiableAt_fst.prodMk ((coordDualToVec n).differentiableAt.comp _ differentiableAt_snd)
  have hq₀_fn : DifferentiableAt ℝ q₀_fn (q₁, coordMomentumToStrongDual n p₀) :=
    DifferentiableAt.comp (q₁, coordMomentumToStrongDual n p₀)
      (by simpa [coordDualToVec_coordMomentumToStrongDual] using hq₀) hmap
  have hH_eq : (fun q : Fin n → ℝ ↦ coordLeftDiscreteHamiltonian Ld q₀_coord (q, p₀)) =
      fun q ↦ leftDiscreteHamiltonian Ld q₀_fn (q, coordMomentumToStrongDual n p₀) :=
    funext fun q ↦ by
      rw [coordLeftDiscreteHamiltonian_apply, leftDiscreteHamiltonian_apply]
      simp [q₀_fn, coordDualToVec_coordMomentumToStrongDual, coordMomentumToStrongDual_apply]
  rw [hH_eq]
  simpa [hq₀_eq] using neg_fderiv_leftDiscreteHamiltonian_fst hq₀_fn
    (by simpa [hq₀_eq] using hLd) (by simpa [hq₀_eq] using hp₀)

/-- In Darboux coordinates on $\mathbb{R}^n$, the negated gradient vector
$-D_1 H^{d-}_{\mathrm{coord}}(q_1, p_0)$ equals the componentwise right discrete momentum
$D_2 L^d(q_0(q_1, p_0), q_1)$ in `Fin n → ℝ`. -/
theorem coordLeftDiscreteHamiltonian_grad_fst {n : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {q₀_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} {q₁ p₀ : Fin n → ℝ}
    (hq₀ : DifferentiableAt ℝ q₀_coord (q₁, p₀))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_coord (q₁, p₀), q₁))
    (hp₀ : discreteMomentumMinus Ld (q₀_coord (q₁, p₀)) q₁ = coordMomentumToStrongDual n p₀) :
    (fun i : Fin n ↦
      -fderiv ℝ (fun q ↦ coordLeftDiscreteHamiltonian Ld q₀_coord (q, p₀)) q₁
        (Pi.single i 1)) =
      fun i : Fin n ↦ discreteMomentumPlus Ld (q₀_coord (q₁, p₀)) q₁ (Pi.single i 1) := by
  ext i
  change (-fderiv ℝ (fun q ↦ coordLeftDiscreteHamiltonian Ld q₀_coord (q, p₀)) q₁)
      (Pi.single i 1) = _
  rw [fderiv_coordLeftDiscreteHamiltonian_fst hq₀ hLd hp₀]

/-- In Darboux coordinates on $\mathbb{R}^n$, when $p_1$ represents the right discrete momentum
$D_2 L^d(q_0(q_1, p_0), q_1)$, the negated gradient vector
$-D_1 H^{d-}_{\mathrm{coord}}(q_1, p_0)$ equals $p_1$. -/
theorem coordLeftDiscreteHamiltonian_grad_fst_eq {n : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {q₀_coord : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} {q₁ p₀ p₁ : Fin n → ℝ}
    (hq₀ : DifferentiableAt ℝ q₀_coord (q₁, p₀))
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀_coord (q₁, p₀), q₁))
    (hp₀ : discreteMomentumMinus Ld (q₀_coord (q₁, p₀)) q₁ = coordMomentumToStrongDual n p₀)
    (hp₁ : discreteMomentumPlus Ld (q₀_coord (q₁, p₀)) q₁ = coordMomentumToStrongDual n p₁) :
    (fun i : Fin n ↦
      -fderiv ℝ (fun q ↦ coordLeftDiscreteHamiltonian Ld q₀_coord (q, p₀)) q₁
        (Pi.single i 1)) = p₁ := by
  rw [coordLeftDiscreteHamiltonian_grad_fst hq₀ hLd hp₀, hp₁]
  ext i; exact coordMomentumToStrongDual_single n p₁ i

end CoordinateHamiltonian

/-! ### 6. Free-Particle Non-Vacuity Witness on `ℝ` -/

section FreeParticleWitness

/-- Free-particle discrete Lagrangian $L^d_{\mathrm{free}}(q_0, q_1) = \frac{1}{2}(q_1 - q_0)^2$.
-/
noncomputable def freeParticleDiscreteLagrangian (q₀ q₁ : ℝ) : ℝ := (1 / 2 : ℝ) * (q₁ - q₀) ^ 2
theorem freeParticleDiscreteLagrangian_def :
    freeParticleDiscreteLagrangian = fun q₀ q₁ : ℝ ↦ (1 / 2 : ℝ) * (q₁ - q₀) ^ 2 := by rfl
@[simp, grind =] theorem freeParticleDiscreteLagrangian_apply (q₀ q₁ : ℝ) :
    freeParticleDiscreteLagrangian q₀ q₁ = (1 / 2 : ℝ) * (q₁ - q₀) ^ 2 := by rfl

/-- Smoothness of `freeParticleDiscreteLagrangian` on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_freeParticleDiscreteLagrangian :
    ContDiff ℝ ∞ (Function.uncurry freeParticleDiscreteLagrangian) := by
  rw [show Function.uncurry freeParticleDiscreteLagrangian =
      fun x : ℝ × ℝ ↦ (1 / 2 : ℝ) * (x.2 - x.1) ^ 2 from
    funext fun ⟨q₀, q₁⟩ ↦ freeParticleDiscreteLagrangian_apply q₀ q₁]
  exact contDiff_const.mul ((contDiff_snd.sub contDiff_fst).pow 2)

/-- Right discrete momentum of `freeParticleDiscreteLagrangian`. -/
theorem discreteMomentumPlus_freeParticle (q₀ q₁ v : ℝ) :
    discreteMomentumPlus freeParticleDiscreteLagrangian q₀ q₁ v = (q₁ - q₀) * v := by
  have hd0 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - q₀) ^ 2) (q₁ - q₀) q₁ := by
    have h := (((hasDerivAt_id' q₁).sub_const q₀).fun_pow 2).const_mul (1 / 2 : ℝ)
    convert h using 1; norm_num; ring
  have hd : HasFDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - q₀) ^ 2)
      ((q₁ - q₀) • ContinuousLinearMap.id ℝ ℝ) q₁ := by
    convert hd0.hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro w; simp [mul_comm]
  rw [discreteMomentumPlus_apply,
    show (fun y ↦ freeParticleDiscreteLagrangian q₀ y) = fun y ↦ (1 / 2 : ℝ) * (y - q₀) ^ 2 from
      funext (freeParticleDiscreteLagrangian_apply q₀), hd.fderiv]; simp [mul_comm]

/-- Left discrete momentum of `freeParticleDiscreteLagrangian`. -/
theorem discreteMomentumMinus_freeParticle (q₀ q₁ v : ℝ) :
    discreteMomentumMinus freeParticleDiscreteLagrangian q₀ q₁ v = (q₁ - q₀) * v := by
  have hd0 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (q₁ - x) ^ 2) (-(q₁ - q₀)) q₀ := by
    have h := (((hasDerivAt_id' q₀).const_sub q₁).fun_pow 2).const_mul (1 / 2 : ℝ)
    convert h using 1; norm_num; ring
  have hd : HasFDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (q₁ - x) ^ 2)
      ((-(q₁ - q₀)) • ContinuousLinearMap.id ℝ ℝ) q₀ := by
    convert hd0.hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro w; simp [mul_comm]
  rw [discreteMomentumMinus_apply,
    show (fun x ↦ freeParticleDiscreteLagrangian x q₁) = fun x ↦ (1 / 2 : ℝ) * (q₁ - x) ^ 2 from
      funext fun x ↦ freeParticleDiscreteLagrangian_apply x q₁, hd.fderiv]; simp; ring

private lemma strongDual_real_apply (p : StrongDual ℝ ℝ) (v : ℝ) : p v = p 1 * v := by
  have h := p.map_smul v (1 : ℝ); simp only [smul_eq_mul, mul_one] at h; rw [h, mul_comm]

/-- Regularity of `freeParticleDiscreteLagrangian` on $\mathbb{R}$. -/
theorem isRegularDiscreteLagrangian_freeParticle :
    IsRegularDiscreteLagrangian freeParticleDiscreteLagrangian := by
  intro q₀ q₁
  let L : ℝ →L[ℝ] StrongDual ℝ ℝ :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hL : ∀ c v : ℝ, (L c) v = c * v := fun c v ↦ by
    change ((ContinuousLinearMap.id ℝ ℝ).smulRight c) v = c * v; simp [mul_comm]
  have hfun : (fun x : ℝ ↦ discreteMomentumPlus freeParticleDiscreteLagrangian x q₁) =
      fun x : ℝ ↦ L q₁ - L x := by
    funext x; apply ContinuousLinearMap.ext; intro v
    simp only [discreteMomentumPlus_freeParticle, sub_apply, hL]; ring
  have hd : HasFDerivAt (fun x : ℝ ↦ L q₁ - L x) (-L) q₀ := by
    refine ((hasFDerivAt_const (L q₁) q₀).sub L.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v; simp [hL]
  rw [discreteMixedHessian_def, hfun, hd.fderiv]
  let e : ℝ ≃L[ℝ] StrongDual ℝ ℝ :=
    { toFun := fun u ↦ -L u
      invFun := fun φ ↦ -(φ 1)
      map_add' := fun u v ↦ by apply ContinuousLinearMap.ext; intro w; simp [hL]; ring
      map_smul' := fun c u ↦ by apply ContinuousLinearMap.ext; intro w; simp [hL]; ring
      left_inv := fun u ↦ by simp [hL]
      right_inv := fun φ ↦ by
        apply ContinuousLinearMap.ext; intro w
        rw [neg_apply, hL, strongDual_real_apply φ w]; ring
      continuous_toFun := L.continuous.neg
      continuous_invFun := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.neg }
  refine ⟨e, ?_⟩
  apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v; rfl

/-- Joint non-vacuity witness: `freeParticleDiscreteLagrangian` has a symplectic discrete
Poincaré–Cartan two-form and simultaneously satisfies both right and left discrete Hamilton's
equations with global Legendre inverses $q_1(q_0, p_1) = q_0 + p_1(1)$ and
$q_0(q_1, p_0) = q_1 - p_0(1)$. -/
theorem freeParticle_symplectic_and_hamilton_witness (q₀ q₁ : ℝ) (p₀ p₁ δp : StrongDual ℝ ℝ) :
    (discretePoincareCartanTwo freeParticleDiscreteLagrangian
      contDiff_freeParticleDiscreteLagrangian).IsSymplectic ∧
    fderiv ℝ (fun p ↦ rightDiscreteHamiltonian freeParticleDiscreteLagrangian
        (fun z : ℝ × StrongDual ℝ ℝ ↦ z.1 + z.2 1) (q₀, p)) p₁ δp = δp (q₀ + p₁ 1) ∧
    fderiv ℝ (fun q ↦ rightDiscreteHamiltonian freeParticleDiscreteLagrangian
        (fun z : ℝ × StrongDual ℝ ℝ ↦ z.1 + z.2 1) (q, p₁)) q₀ = p₁ ∧
    -fderiv ℝ (fun p ↦ leftDiscreteHamiltonian freeParticleDiscreteLagrangian
        (fun z : ℝ × StrongDual ℝ ℝ ↦ z.1 - z.2 1) (q₁, p)) p₀ δp = δp (q₁ - p₀ 1) ∧
    -fderiv ℝ (fun q ↦ leftDiscreteHamiltonian freeParticleDiscreteLagrangian
        (fun z : ℝ × StrongDual ℝ ℝ ↦ z.1 - z.2 1) (q, p₀)) q₁ = p₀ := by
  let q₁_fn : ℝ × StrongDual ℝ ℝ → ℝ := fun z ↦ z.1 + z.2 1
  let q₀_fn : ℝ × StrongDual ℝ ℝ → ℝ := fun z ↦ z.1 - z.2 1
  have hq₁ := differentiableAt_fst.add
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (q₀, p₁) differentiableAt_snd)
  have hq₀ := differentiableAt_fst.sub
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (q₁, p₀) differentiableAt_snd)
  have hLd₁ := contDiff_freeParticleDiscreteLagrangian.differentiable (by simp) (q₀, q₁_fn (q₀, p₁))
  have hLd₀ := contDiff_freeParticleDiscreteLagrangian.differentiable (by simp) (q₀_fn (q₁, p₀), q₁)
  have hp₁ : discreteMomentumPlus freeParticleDiscreteLagrangian q₀ (q₁_fn (q₀, p₁)) = p₁ := by
    apply ContinuousLinearMap.ext; intro v
    rw [discreteMomentumPlus_freeParticle, strongDual_real_apply p₁ v]; simp [q₁_fn]
  have hp₀ : discreteMomentumMinus freeParticleDiscreteLagrangian (q₀_fn (q₁, p₀)) q₁ = p₀ := by
    apply ContinuousLinearMap.ext; intro v
    rw [discreteMomentumMinus_freeParticle, strongDual_real_apply p₀ v]; simp [q₀_fn]
  have hm₁ : discreteMomentumMinus freeParticleDiscreteLagrangian q₀ (q₁_fn (q₀, p₁)) = p₁ := by
    apply ContinuousLinearMap.ext; intro v
    rw [discreteMomentumMinus_freeParticle, strongDual_real_apply p₁ v]; simp [q₁_fn]
  have hm₀ : discreteMomentumPlus freeParticleDiscreteLagrangian (q₀_fn (q₁, p₀)) q₁ = p₀ := by
    apply ContinuousLinearMap.ext; intro v
    rw [discreteMomentumPlus_freeParticle, strongDual_real_apply p₀ v]; simp [q₀_fn]
  refine ⟨isRegularDiscreteLagrangian_freeParticle.isSymplectic_discretePoincareCartanTwo
      contDiff_freeParticleDiscreteLagrangian,
    by simpa [q₁_fn] using fderiv_rightDiscreteHamiltonian_snd hq₁ hLd₁ hp₁ δp,
    by simpa [q₁_fn] using (fderiv_rightDiscreteHamiltonian_fst hq₁ hLd₁ hp₁).trans hm₁,
    by simpa [q₀_fn] using neg_fderiv_leftDiscreteHamiltonian_snd hq₀ hLd₀ hp₀ δp,
    by simpa [q₀_fn] using (neg_fderiv_leftDiscreteHamiltonian_fst hq₀ hLd₀ hp₀).trans hm₀⟩

end FreeParticleWitness

end Papers.arxiv_2403_00312

end
