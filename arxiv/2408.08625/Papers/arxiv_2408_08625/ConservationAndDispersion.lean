module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Gavrilyuk, Mario Ricchiuto, "A
   geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels",
   arXiv:2408.08625 (v1), https://arxiv.org/abs/2408.08625v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08625.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Galilean Invariance, Lagrangian Energy Conservation, and Linear Dispersion

Formalizes Section 3.1 (material reformulation and Galilean invariance), Section 3.2 (depth vs.
inverse-depth Euler-Lagrange equivalence and exact Lagrangian energy conservation), and
Section 3.3 (linearization around rest, harmonic dispersion relation, phase-speed monotonicity,
and Lemoine bore-wavelength matching) of `arXiv:2408.08625v1` (*A geometrical Green-Naghdi type
system for dispersive-like waves in prismatic channels*, Sergey Gavrilyuk and Mario Ricchiuto)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08625.IsGeneralGGNConservative`,
  `Papers.arxiv_2408_08625.IsGeneralGGNMaterial`,
  `Papers.arxiv_2408_08625.isGeneralGGNConservative_iff_material`,
  `Papers.arxiv_2408_08625.galileanBoostDepth`, `Papers.arxiv_2408_08625.galileanBoostVel`,
  `Papers.arxiv_2408_08625.isGeneralGGNMaterial_galileanBoost_iff`,
  `Papers.arxiv_2408_08625.isGeneralGGNConservative_galileanBoost_iff`,
  `Papers.arxiv_2408_08625.isSimplifiedGGNSolution_galileanBoost_iff`.
* `Papers.arxiv_2408_08625.variationalDerivDepth`, `Papers.arxiv_2408_08625.potentialFromTau`,
  `Papers.arxiv_2408_08625.sq_mul_variationalDerivDepth_potentialFromTau`,
  `Papers.arxiv_2408_08625.dispersiveEnergyE`,
  `Papers.arxiv_2408_08625.IsLagrangianGGNSolution`,
  `Papers.arxiv_2408_08625.lagrangian_energy_conservation`,
  `Papers.arxiv_2408_08625.simplified_ggn_energy_conservation`.
* `Papers.arxiv_2408_08625.IsLinearizedGGNSolution`,
  `Papers.arxiv_2408_08625.linearized_ggn_from_perturbation`,
  `Papers.arxiv_2408_08625.isLinearizedGGNSolution_planeWave_iff`,
  `Papers.arxiv_2408_08625.ggnPhaseSpeedSq`, `Papers.arxiv_2408_08625.relativeFroude`,
  `Papers.arxiv_2408_08625.lemoine_unique_bore_wavenumber`.

## Source correspondence

* Section 3.1, lines 528–542: `IsGeneralGGNConservative`, `IsGeneralGGNMaterial`,
  `isGeneralGGNConservative_iff_material`, `galileanBoostDepth`, `galileanBoostVel`,
  `isGeneralGGNMaterial_galileanBoost_iff`, `isGeneralGGNConservative_galileanBoost_iff`,
  `isSimplifiedGGNSolution_galileanBoost_iff`.
* Section 3.2, lines 544–585 (`\eqref{Lagrangian_1}`, eqs. (574), (583)):
  `variationalDerivDepth`, `potentialFromTau`, `sq_mul_variationalDerivDepth_potentialFromTau`,
  `neg_variationalDerivTau_gravity_add`, `dispersiveEnergyE`, `IsLagrangianGGNSolution`,
  `lagrangian_energy_conservation`, `simplified_ggn_energy_conservation`.
* Section 3.3, lines 592–666 (`\eqref{eq:4aL}`–`\eqref{eq:4bL}`, `\eqref{disp-rel}`,
  `\eqref{eq:froude}`): `IsLinearizedGGNSolution`, `linearized_ggn_from_perturbation`,
  `planeWaveField`, `isLinearizedGGNSolution_planeWave_iff`, `ggnPhaseSpeedSq`,
  `ggnPhaseSpeedSq_tendsto_zero`, `ggnPhaseSpeedSq_strictAntiOn`, `relativeFroude`,
  `IsShallowWaterRankineHugoniot`, `lemoine_unique_bore_wavenumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08625

open Filter Set

/-! ### Internal 2D Calculus and Smoothness Helpers -/

private lemma deriv_fn_add {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun s ↦ f s + g s) x = deriv f x + deriv g x :=
  ((hf.hasDerivAt.add hg.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma deriv_fn_sub {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun s ↦ f s - g s) x = deriv f x - deriv g x :=
  ((hf.hasDerivAt.sub hg.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma deriv_fn_mul {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun s ↦ f s * g s) x = deriv f x * g x + f x * deriv g x :=
  ((hf.hasDerivAt.mul hg.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma deriv_fn_const_mul {f : ℝ → ℝ} {x : ℝ} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    deriv (fun s ↦ c * f s) x = c * deriv f x :=
  ((hf.hasDerivAt.const_mul c).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma deriv_fn_pow {f : ℝ → ℝ} {x : ℝ} (n : ℕ) (hf : DifferentiableAt ℝ f x) :
    deriv (fun s ↦ f s ^ n) x = n * f x ^ (n - 1) * deriv f x :=
  ((hf.hasDerivAt.pow n).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma deriv_fn_inv {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) :
    deriv (fun s ↦ (f s)⁻¹) x = -deriv f x / (f x) ^ 2 :=
  ((hf.hasDerivAt.inv hne).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma hasDerivAt_partialT {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    HasDerivAt (fun s ↦ f s x) (fderiv ℝ (Function.uncurry f) (t, x) (1, 0)) t :=
  (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_partialX {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    HasDerivAt (fun y ↦ f t y) (fderiv ℝ (Function.uncurry f) (t, x) (0, 1)) x :=
  (hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x)))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma diffAt_fst {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    DifferentiableAt ℝ (fun s ↦ f s x) t := (hasDerivAt_partialT hf).differentiableAt

private lemma diffAt_snd {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    DifferentiableAt ℝ (fun y ↦ f t y) x := (hasDerivAt_partialX hf).differentiableAt

private lemma partialT_eq_fderiv {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    partialT f t x = fderiv ℝ (Function.uncurry f) (t, x) (1, 0) := by
  rw [partialT_apply, (hasDerivAt_partialT hf).deriv]

private lemma partialX_eq_fderiv {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    partialX f t x = fderiv ℝ (Function.uncurry f) (t, x) (0, 1) := by
  rw [partialX_apply, (hasDerivAt_partialX hf).deriv]

private lemma hasDerivAt_comp₂ {f : ℝ → ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ} {d₁ d₂ s₀ : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (γ₁ s₀, γ₂ s₀))
    (h₁ : HasDerivAt γ₁ d₁ s₀) (h₂ : HasDerivAt γ₂ d₂ s₀) :
    HasDerivAt (fun s ↦ f (γ₁ s) (γ₂ s))
      (d₁ * partialT f (γ₁ s₀) (γ₂ s₀) + d₂ * partialX f (γ₁ s₀) (γ₂ s₀)) s₀ := by
  have hcomp : HasDerivAt (fun s ↦ f (γ₁ s) (γ₂ s))
      (fderiv ℝ (Function.uncurry f) (γ₁ s₀, γ₂ s₀) (d₁, d₂)) s₀ :=
    (hf.hasFDerivAt.comp_hasDerivAt s₀ (h₁.prodMk h₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hdecomp : ((d₁, d₂) : ℝ × ℝ) = d₁ • (1, 0) + d₂ • (0, 1) := by ext <;> simp
  rwa [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialT_eq_fderiv hf, ← partialX_eq_fderiv hf] at hcomp

private lemma partialT_add {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s x) t) (hg : DifferentiableAt ℝ (fun s ↦ g s x) t) :
    partialT (fun s y ↦ f s y + g s y) t x = partialT f t x + partialT g t x := by
  simp only [partialT_apply]; exact deriv_fn_add hf hg

private lemma partialT_mul {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s x) t) (hg : DifferentiableAt ℝ (fun s ↦ g s x) t) :
    partialT (fun s y ↦ f s y * g s y) t x = partialT f t x * g t x + f t x * partialT g t x := by
  simp only [partialT_apply]; exact deriv_fn_mul hf hg

private lemma partialT_const_mul {f : ℝ → ℝ → ℝ} {t x : ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ (fun s ↦ f s x) t) :
    partialT (fun s y ↦ c * f s y) t x = c * partialT f t x := by
  simp only [partialT_apply]; exact deriv_fn_const_mul c hf

private lemma partialX_add {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f t y) x) (hg : DifferentiableAt ℝ (fun y ↦ g t y) x) :
    partialX (fun s y ↦ f s y + g s y) t x = partialX f t x + partialX g t x := by
  simp only [partialX_apply]; exact deriv_fn_add hf hg

private lemma partialX_mul {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f t y) x) (hg : DifferentiableAt ℝ (fun y ↦ g t y) x) :
    partialX (fun s y ↦ f s y * g s y) t x = partialX f t x * g t x + f t x * partialX g t x := by
  simp only [partialX_apply]; exact deriv_fn_mul hf hg

private lemma partialX_const_mul {f : ℝ → ℝ → ℝ} {t x : ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ (fun y ↦ f t y) x) :
    partialX (fun s y ↦ c * f s y) t x = c * partialX f t x := by
  simp only [partialX_apply]; exact deriv_fn_const_mul c hf

private lemma contDiff_partialT {f : ℝ → ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry (partialT f)) := by
  have heq : Function.uncurry (partialT f) =
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) ∘ fderiv ℝ (Function.uncurry f) :=
    funext fun ⟨t, x⟩ ↦ partialT_eq_fderiv ((hf.differentiable (by simp)) (t, x))
  rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp
    (hf.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))

private lemma contDiff_partialX {f : ℝ → ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry (partialX f)) := by
  have heq : Function.uncurry (partialX f) =
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)) ∘ fderiv ℝ (Function.uncurry f) :=
    funext fun ⟨t, x⟩ ↦ partialX_eq_fderiv ((hf.differentiable (by simp)) (t, x))
  rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
    (hf.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))

private lemma contDiff_materialDeriv1D {u f : ℝ → ℝ → ℝ} {n : ℕ}
    (hu : ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry u))
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry (materialDeriv1D u f)) := by
  have heq : Function.uncurry (materialDeriv1D u f) = fun p ↦
      Function.uncurry (partialT f) p + Function.uncurry u p * Function.uncurry (partialX f) p :=
    funext fun ⟨t, x⟩ ↦ by simp [materialDeriv1D_apply]
  rw [heq]; exact (contDiff_partialT hf).add (hu.mul (contDiff_partialX hf))

private lemma contDiff_invDepth {h : ℝ → ℝ → ℝ} {n : ℕ}
    (hh : ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry h)) (hne : ∀ t x, h t x ≠ 0) :
    ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry (invDepth h)) := by
  have heq : Function.uncurry (invDepth h) = (Function.uncurry h)⁻¹ :=
    funext fun ⟨t, x⟩ ↦ by simp [invDepth_apply]
  rw [heq]; exact hh.inv fun ⟨t, x⟩ ↦ hne t x

private lemma partialT_partialX_comm {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (t x : ℝ) :
    partialT (partialX f) t x = partialX (partialT f) t x := by
  have hf' : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) := hf
  have hdf := hf.differentiable (by simp)
  have hdfderiv : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (t, x) :=
    ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by simp)) (t, x)
  have heqX : Function.uncurry (partialX f) =
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)) ∘ fderiv ℝ (Function.uncurry f) :=
    funext fun ⟨s, y⟩ ↦ partialX_eq_fderiv (hdf (s, y))
  have heqT : Function.uncurry (partialT f) =
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) ∘ fderiv ℝ (Function.uncurry f) :=
    funext fun ⟨s, y⟩ ↦ partialT_eq_fderiv (hdf (s, y))
  rw [partialT_eq_fderiv (((contDiff_partialX hf').differentiable (by simp)) (t, x)),
    partialX_eq_fderiv (((contDiff_partialT hf').differentiable (by simp)) (t, x)), heqX, heqT,
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (t, x)
      hdfderiv.hasFDerivAt).fderiv,
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (t, x)
      hdfderiv.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma materialDeriv1D_sub {u f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t, x)) :
    materialDeriv1D u (fun s y ↦ f s y - g s y) t x =
      materialDeriv1D u f t x - materialDeriv1D u g t x := by
  rw [materialDeriv1D_apply, materialDeriv1D_apply, materialDeriv1D_apply, partialT_apply,
    deriv_fn_sub (diffAt_fst hf) (diffAt_fst hg), partialX_apply,
    deriv_fn_sub (diffAt_snd hf) (diffAt_snd hg)]
  simp only [← partialT_apply, ← partialX_apply]; ring

private lemma materialDeriv1D_mul {u f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t, x)) :
    materialDeriv1D u (fun s y ↦ f s y * g s y) t x =
      materialDeriv1D u f t x * g t x + f t x * materialDeriv1D u g t x := by
  rw [materialDeriv1D_apply, materialDeriv1D_apply, materialDeriv1D_apply,
    partialT_mul (diffAt_fst hf) (diffAt_fst hg),
    partialX_mul (diffAt_snd hf) (diffAt_snd hg)]; ring

private lemma materialDeriv1D_const_mul {u f : ℝ → ℝ → ℝ} {c t x : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    materialDeriv1D u (fun s y ↦ c * f s y) t x = c * materialDeriv1D u f t x := by
  rw [materialDeriv1D_apply, materialDeriv1D_apply,
    partialT_const_mul c (diffAt_fst hf), partialX_const_mul c (diffAt_snd hf)]; ring

private lemma materialDeriv1D_invDepth {u h : ℝ → ℝ → ℝ} {t x : ℝ}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (t, x)) (hne : h t x ≠ 0) :
    materialDeriv1D u (invDepth h) t x = -materialDeriv1D u h t x / (h t x) ^ 2 := by
  have heq_t : (fun s ↦ invDepth h s x) = fun s ↦ (h s x)⁻¹ := funext fun s ↦ invDepth_apply h s x
  have heq_x : (fun y ↦ invDepth h t y) = fun y ↦ (h t y)⁻¹ := funext fun y ↦ invDepth_apply h t y
  rw [materialDeriv1D_apply, materialDeriv1D_apply, partialT_apply, heq_t,
    deriv_fn_inv (diffAt_fst hh) hne, partialX_apply, heq_x,
    deriv_fn_inv (diffAt_snd hh) hne, ← partialT_apply, ← partialX_apply]; ring

/-! ### 1. Non-Conservative Formulation and Galilean Invariance -/

/-- General 1D geometrical Green-Naghdi system in conservative form with non-hydrostatic pressure
law $P(\tau, \dot{\tau}, \ddot{\tau})$: positive depth $h > 0$, mass conservation
$h_t + (h u)_x = 0$, and momentum conservation
$(h u)_t + (h u^2 + g h^2 / 2 + P(\tau, \dot{\tau}, \ddot{\tau}))_x = 0$. -/
def IsGeneralGGNConservative (g : ℝ) (P : ℝ → ℝ → ℝ → ℝ) (h u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, 0 < h t x) ∧ (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
    (∀ t x, partialT (fun s y ↦ h s y * u s y) t x +
      partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 +
        P (invDepth h s y) (materialDeriv1D u (invDepth h) s y)
          (materialDeriv1D u (materialDeriv1D u (invDepth h)) s y)) t x = 0)

@[simp] theorem isGeneralGGNConservative_iff (g : ℝ) (P : ℝ → ℝ → ℝ → ℝ) (h u : ℝ → ℝ → ℝ) :
    IsGeneralGGNConservative g P h u ↔
      (∀ t x, 0 < h t x) ∧ (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
        (∀ t x, partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 +
            P (invDepth h s y) (materialDeriv1D u (invDepth h) s y)
              (materialDeriv1D u (materialDeriv1D u (invDepth h)) s y)) t x = 0) := by rfl

/-- General 1D geometrical Green-Naghdi system in material (non-conservative) form: positive
depth $h > 0$, $\dot{h} + h u_x = 0$, and
$h \dot{u} + g h h_x + P(\tau, \dot{\tau}, \ddot{\tau})_x = 0$. -/
def IsGeneralGGNMaterial (g : ℝ) (P : ℝ → ℝ → ℝ → ℝ) (h u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, 0 < h t x) ∧ (∀ t x, materialDeriv1D u h t x + h t x * partialX u t x = 0) ∧
    (∀ t x, h t x * materialDeriv1D u u t x + g * h t x * partialX h t x +
      partialX (fun s y ↦ P (invDepth h s y) (materialDeriv1D u (invDepth h) s y)
        (materialDeriv1D u (materialDeriv1D u (invDepth h)) s y)) t x = 0)

@[simp] theorem isGeneralGGNMaterial_iff (g : ℝ) (P : ℝ → ℝ → ℝ → ℝ) (h u : ℝ → ℝ → ℝ) :
    IsGeneralGGNMaterial g P h u ↔
      (∀ t x, 0 < h t x) ∧ (∀ t x, materialDeriv1D u h t x + h t x * partialX u t x = 0) ∧
        (∀ t x, h t x * materialDeriv1D u u t x + g * h t x * partialX h t x +
          partialX (fun s y ↦ P (invDepth h s y) (materialDeriv1D u (invDepth h) s y)
            (materialDeriv1D u (materialDeriv1D u (invDepth h)) s y)) t x = 0) := by rfl

/-- The simplified geometrical Green-Naghdi system coincides with `IsGeneralGGNConservative` for
the linear acceleration pressure law $P(\tau, \dot{\tau}, \ddot{\tau}) = -\chi \ddot{\tau}$. -/
theorem isSimplifiedGGNSolution_iff_generalConservative (g χ : ℝ) (h u : ℝ → ℝ → ℝ) :
    IsSimplifiedGGNSolution g χ h u ↔
      IsGeneralGGNConservative g (fun _ _ ddτ ↦ -χ * ddτ) h u := by
  rw [isSimplifiedGGNSolution_iff, isGeneralGGNConservative_iff]
  have hflux : (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 -
        χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y) =
      fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 +
        (-χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y) := by ext s y; ring
  rw [hflux]

/-- Equivalence between conservative and material formulations of the general 1D geometrical
Green-Naghdi system for $C^3$ positive-depth fields and differentiable pressure law $P$. -/
theorem isGeneralGGNConservative_iff_material {g : ℝ} {P : ℝ → ℝ → ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hP : Differentiable ℝ (fun q : ℝ × ℝ × ℝ ↦ P q.1 q.2.1 q.2.2))
    (hh : ContDiff ℝ 3 (Function.uncurry h)) (hu : ContDiff ℝ 3 (Function.uncurry u)) :
    IsGeneralGGNConservative g P h u ↔ IsGeneralGGNMaterial g P h u := by
  have hdh := hh.differentiable (by simp); have hdu := hu.differentiable (by simp)
  have hmass_eq : ∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x =
      materialDeriv1D u h t x + h t x * partialX u t x := fun t x ↦ by
    rw [partialX_mul (diffAt_snd (hdh (t, x))) (diffAt_snd (hdu (t, x))), materialDeriv1D_apply]
    ring
  have hmom_eq : (∀ t x, 0 < h t x) → ∀ t x,
      partialT (fun s y ↦ h s y * u s y) t x +
        partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 +
          P (invDepth h s y) (materialDeriv1D u (invDepth h) s y)
            (materialDeriv1D u (materialDeriv1D u (invDepth h)) s y)) t x =
      u t x * (materialDeriv1D u h t x + h t x * partialX u t x) +
        (h t x * materialDeriv1D u u t x + g * h t x * partialX h t x +
          partialX (fun s y ↦ P (invDepth h s y) (materialDeriv1D u (invDepth h) s y)
            (materialDeriv1D u (materialDeriv1D u (invDepth h)) s y)) t x) := by
    intro hpos t x
    have hτ : ContDiff ℝ (3 : ℕ) (Function.uncurry (invDepth h)) :=
      contDiff_invDepth hh fun s y ↦ (hpos s y).ne'
    have hdτ := contDiff_materialDeriv1D (n := 2) (hu.of_le (by norm_num)) hτ
    have hddτ := contDiff_materialDeriv1D (n := 1) (hu.of_le (by norm_num)) hdτ
    set pField : ℝ → ℝ → ℝ := fun s y ↦ P (invDepth h s y) (materialDeriv1D u (invDepth h) s y)
      (materialDeriv1D u (materialDeriv1D u (invDepth h)) s y)
    have hdp : Differentiable ℝ (Function.uncurry pField) :=
      hP.comp ((hτ.differentiable (by simp)).prodMk
        ((hdτ.differentiable (by simp)).prodMk (hddτ.differentiable (by simp))))
    have hdh_t := diffAt_fst (hdh (t, x)); have hdu_t := diffAt_fst (hdu (t, x))
    have hdh_x := diffAt_snd (hdh (t, x)); have hdu_x := diffAt_snd (hdu (t, x))
    have hdp_x := diffAt_snd (hdp (t, x))
    rw [partialT_mul hdh_t hdu_t, partialX_add (by fun_prop) hdp_x,
      partialX_add (by fun_prop) (by fun_prop), partialX_mul hdh_x (by fun_prop)]
    have hu2 : partialX (fun s y ↦ (u s y) ^ 2) t x = 2 * u t x * partialX u t x := by
      rw [partialX_apply, deriv_fn_pow 2 hdu_x, ← partialX_apply]; ring
    have hh2 : partialX (fun s y ↦ g * (h s y) ^ 2 / 2) t x = g * h t x * partialX h t x := by
      have heq : (fun y ↦ g * (h t y) ^ 2 / 2) = fun y ↦ (g / 2) * (h t y) ^ 2 := by ext y; ring
      rw [partialX_apply, heq, deriv_fn_const_mul (g / 2) (by fun_prop),
        deriv_fn_pow 2 hdh_x, ← partialX_apply]; ring
    rw [hu2, hh2, materialDeriv1D_apply, materialDeriv1D_apply]; ring
  rw [isGeneralGGNConservative_iff, isGeneralGGNMaterial_iff]
  refine ⟨fun ⟨hpos, hmass, hmom⟩ ↦ ⟨hpos, fun t x ↦ by linarith [hmass t x, hmass_eq t x],
      fun t x ↦ ?_⟩,
    fun ⟨hpos, hmass, hmom⟩ ↦ ⟨hpos, fun t x ↦ by linarith [hmass t x, hmass_eq t x],
      fun t x ↦ by rw [hmom_eq hpos t x, hmass t x, hmom t x, mul_zero, add_zero]⟩⟩
  have hm1 : materialDeriv1D u h t x + h t x * partialX u t x = 0 := by
    linarith [hmass t x, hmass_eq t x]
  linarith [hmom t x, hmom_eq hpos t x, congrArg (u t x * ·) hm1]

/-- Galilean boost of a scalar depth or field $f(t, x) \mapsto f(t, x - V t)$ into a frame moving
at constant velocity $V$. -/
def galileanBoostDepth (V : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := h t (x - V * t)

theorem galileanBoostDepth_def (V : ℝ) (h : ℝ → ℝ → ℝ) :
    galileanBoostDepth V h = fun t x ↦ h t (x - V * t) := by rfl

@[simp] theorem galileanBoostDepth_apply (V : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    galileanBoostDepth V h t x = h t (x - V * t) := by rfl

/-- Galilean boost of longitudinal velocity $u(t, x) \mapsto u(t, x - V t) + V$ into a frame
moving at constant velocity $V$. -/
def galileanBoostVel (V : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := u t (x - V * t) + V

theorem galileanBoostVel_def (V : ℝ) (u : ℝ → ℝ → ℝ) :
    galileanBoostVel V u = fun t x ↦ u t (x - V * t) + V := by rfl

@[simp] theorem galileanBoostVel_apply (V : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    galileanBoostVel V u t x = u t (x - V * t) + V := by rfl

private lemma galileanBoostDepth_neg_cancel (V : ℝ) (f : ℝ → ℝ → ℝ) :
    galileanBoostDepth (-V) (galileanBoostDepth V f) = f := by ext t x; simp

private lemma galileanBoostVel_neg_cancel (V : ℝ) (u : ℝ → ℝ → ℝ) :
    galileanBoostVel (-V) (galileanBoostVel V u) = u := by ext t x; simp

private lemma contDiff_galileanBoostDepth {V : ℝ} {f : ℝ → ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry (galileanBoostDepth V f)) :=
  hf.comp (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))

private lemma contDiff_galileanBoostVel {V : ℝ} {u : ℝ → ℝ → ℝ} {n : ℕ}
    (hu : ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry u)) :
    ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry (galileanBoostVel V u)) :=
  (contDiff_galileanBoostDepth hu).add contDiff_const

/-- Spatial derivative covariance under Galilean boost:
$\partial_x (f(t, x - V t)) = (\partial_x f)(t, x - V t)$. -/
theorem partialX_galileanBoostDepth (V : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    partialX (galileanBoostDepth V f) t x = partialX f t (x - V * t) := by
  rw [partialX_apply, partialX_apply]; exact deriv_comp_sub_const (fun y ↦ f t y) (V * t) x

/-- Velocity gradient covariance under Galilean boost:
$\partial_x (u(t, x - V t) + V) = (\partial_x u)(t, x - V t)$. -/
theorem partialX_galileanBoostVel (V : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    partialX (galileanBoostVel V u) t x = partialX u t (x - V * t) := by
  have heq : (fun y ↦ galileanBoostVel V u t y) = fun y ↦ galileanBoostDepth V u t y + V := rfl
  rw [partialX_apply, heq, deriv_add_const, ← partialX_apply, partialX_galileanBoostDepth]

/-- Material derivative covariance under Galilean boost for differentiable spacetime fields:
$(\partial_t + (u + V) \partial_x)(f(t, x - V t)) = (\dot{f})(t, x - V t)$. -/
theorem materialDeriv1D_galileanBoost (V : ℝ) {u f : ℝ → ℝ → ℝ}
    (hf : Differentiable ℝ (Function.uncurry f)) (t x : ℝ) :
    materialDeriv1D (galileanBoostVel V u) (galileanBoostDepth V f) t x =
      materialDeriv1D u f t (x - V * t) := by
  have hγ₂ : HasDerivAt (fun s ↦ x - V * s) (-V) t := by
    have hd : HasDerivAt (fun s ↦ x - V * s) (0 - V * 1) t :=
      ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul V)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    convert hd using 1; ring
  have hpt : partialT (galileanBoostDepth V f) t x =
      1 * partialT f t (x - V * t) + (-V) * partialX f t (x - V * t) := by
    rw [partialT_apply]; exact (hasDerivAt_comp₂ (hf (t, x - V * t)) (hasDerivAt_id t) hγ₂).deriv
  rw [materialDeriv1D_apply, hpt, partialX_galileanBoostDepth, galileanBoostVel_apply,
    materialDeriv1D_apply]; ring

/-- Velocity material acceleration covariance under Galilean boost:
$(\partial_t + (u + V) \partial_x)(u(t, x - V t) + V) = (\dot{u})(t, x - V t)$. -/
theorem materialDeriv1D_galileanBoostVel_self (V : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) (t x : ℝ) :
    materialDeriv1D (galileanBoostVel V u) (galileanBoostVel V u) t x =
      materialDeriv1D u u t (x - V * t) := by
  have hpt : partialT (galileanBoostVel V u) t x = partialT (galileanBoostDepth V u) t x := by
    rw [partialT_apply, partialT_apply]; exact deriv_add_const V
  rw [materialDeriv1D_apply, hpt, partialX_galileanBoostVel, ← partialX_galileanBoostDepth,
    ← materialDeriv1D_apply, materialDeriv1D_galileanBoost V hu]

/-- Galilean invariance of the material-form general geometrical Green-Naghdi system. -/
theorem isGeneralGGNMaterial_galileanBoost_iff (V g : ℝ) (P : ℝ → ℝ → ℝ → ℝ) {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    IsGeneralGGNMaterial g P (galileanBoostDepth V h) (galileanBoostVel V u) ↔
      IsGeneralGGNMaterial g P h u := by
  have forward : ∀ (W : ℝ) {h₁ u₁ : ℝ → ℝ → ℝ}, ContDiff ℝ 2 (Function.uncurry h₁) →
      ContDiff ℝ 1 (Function.uncurry u₁) → IsGeneralGGNMaterial g P h₁ u₁ →
      IsGeneralGGNMaterial g P (galileanBoostDepth W h₁) (galileanBoostVel W u₁) := by
    intro W h₁ u₁ hh₁ hu₁ ⟨hpos, hmass, hmom⟩
    have hdh₁ := hh₁.differentiable (by simp); have hdu₁ := hu₁.differentiable (by simp)
    have hτ_cd := contDiff_invDepth hh₁ fun s y ↦ (hpos s y).ne'
    have hτ_diff := hτ_cd.differentiable (by simp)
    have hdτ_diff := (contDiff_materialDeriv1D hu₁ hτ_cd).differentiable (by simp)
    have hinv_eq : invDepth (galileanBoostDepth W h₁) = galileanBoostDepth W (invDepth h₁) := by
      ext s y; simp [invDepth_apply, galileanBoostDepth_apply]
    have hdτ_eq : materialDeriv1D (galileanBoostVel W u₁) (invDepth (galileanBoostDepth W h₁)) =
        galileanBoostDepth W (materialDeriv1D u₁ (invDepth h₁)) := by
      ext s y; rw [hinv_eq, materialDeriv1D_galileanBoost W hτ_diff, galileanBoostDepth_apply]
    have hddτ_eq : materialDeriv1D (galileanBoostVel W u₁)
        (materialDeriv1D (galileanBoostVel W u₁) (invDepth (galileanBoostDepth W h₁))) =
        galileanBoostDepth W (materialDeriv1D u₁ (materialDeriv1D u₁ (invDepth h₁))) := by
      ext s y; rw [hdτ_eq, materialDeriv1D_galileanBoost W hdτ_diff, galileanBoostDepth_apply]
    refine ⟨fun t x ↦ hpos t (x - W * t), fun t x ↦ ?_, fun t x ↦ ?_⟩
    · rw [materialDeriv1D_galileanBoost W hdh₁, galileanBoostDepth_apply,
        partialX_galileanBoostVel]
      exact hmass t (x - W * t)
    · rw [galileanBoostDepth_apply, materialDeriv1D_galileanBoostVel_self W hdu₁,
        partialX_galileanBoostDepth]
      have hp_eq : (fun s y ↦ P (invDepth (galileanBoostDepth W h₁) s y)
          (materialDeriv1D (galileanBoostVel W u₁) (invDepth (galileanBoostDepth W h₁)) s y)
          (materialDeriv1D (galileanBoostVel W u₁) (materialDeriv1D (galileanBoostVel W u₁)
            (invDepth (galileanBoostDepth W h₁))) s y)) =
          galileanBoostDepth W (fun s y ↦ P (invDepth h₁ s y)
            (materialDeriv1D u₁ (invDepth h₁) s y)
            (materialDeriv1D u₁ (materialDeriv1D u₁ (invDepth h₁)) s y)) := by
        ext s y; rw [hddτ_eq, hdτ_eq, hinv_eq]; rfl
      rw [hp_eq, partialX_galileanBoostDepth]; exact hmom t (x - W * t)
  refine ⟨fun hboost ↦ ?_, forward V hh hu⟩
  have hback := forward (-V) (contDiff_galileanBoostDepth (n := 2) hh)
    (contDiff_galileanBoostVel (n := 1) hu) hboost
  rwa [galileanBoostDepth_neg_cancel, galileanBoostVel_neg_cancel] at hback

/-- Galilean invariance of the conservative-form general geometrical Green-Naghdi system. -/
theorem isGeneralGGNConservative_galileanBoost_iff (V g : ℝ) {P : ℝ → ℝ → ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hP : Differentiable ℝ (fun q : ℝ × ℝ × ℝ ↦ P q.1 q.2.1 q.2.2))
    (hh : ContDiff ℝ 3 (Function.uncurry h)) (hu : ContDiff ℝ 3 (Function.uncurry u)) :
    IsGeneralGGNConservative g P (galileanBoostDepth V h) (galileanBoostVel V u) ↔
      IsGeneralGGNConservative g P h u := by
  rw [isGeneralGGNConservative_iff_material hP
      (contDiff_galileanBoostDepth (n := 3) hh) (contDiff_galileanBoostVel (n := 3) hu),
    isGeneralGGNConservative_iff_material hP hh hu,
    isGeneralGGNMaterial_galileanBoost_iff V g P
      (hh.of_le (by norm_num)) (hu.of_le (by norm_num))]

/-- Galilean invariance of the simplified geometrical Green-Naghdi system. -/
theorem isSimplifiedGGNSolution_galileanBoost_iff (V g χ : ℝ) {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 3 (Function.uncurry h)) (hu : ContDiff ℝ 3 (Function.uncurry u)) :
    IsSimplifiedGGNSolution g χ (galileanBoostDepth V h) (galileanBoostVel V u) ↔
      IsSimplifiedGGNSolution g χ h u := by
  rw [isSimplifiedGGNSolution_iff_generalConservative,
    isSimplifiedGGNSolution_iff_generalConservative]
  exact isGeneralGGNConservative_galileanBoost_iff V g
    (differentiable_const _ |>.mul (differentiable_snd.comp differentiable_snd)) hh hu

/-! ### 2. Lagrangian Variational Equivalence and Exact Energy Conservation -/

/-- Depth-based variational derivative
$\frac{\delta w}{\delta h} = \frac{\partial w}{\partial h}
- \frac{D}{Dt}\left(\frac{\partial w}{\partial \dot{h}}\right)$ along velocity field $u$ and depth
profile $h$. -/
noncomputable def variationalDerivDepth (w : ℝ → ℝ → ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun r ↦ w r (materialDeriv1D u h t x)) (h t x) -
    materialDeriv1D u (fun s y ↦ deriv (fun r ↦ w (h s y) r) (materialDeriv1D u h s y)) t x

theorem variationalDerivDepth_def (w : ℝ → ℝ → ℝ) (u h : ℝ → ℝ → ℝ) :
    variationalDerivDepth w u h = fun t x ↦
      deriv (fun r ↦ w r (materialDeriv1D u h t x)) (h t x) -
        materialDeriv1D u
          (fun s y ↦ deriv (fun r ↦ w (h s y) r) (materialDeriv1D u h s y)) t x := by rfl

@[simp] theorem variationalDerivDepth_apply (w : ℝ → ℝ → ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) :
    variationalDerivDepth w u h t x =
      deriv (fun r ↦ w r (materialDeriv1D u h t x)) (h t x) -
        materialDeriv1D u
          (fun s y ↦ deriv (fun r ↦ w (h s y) r) (materialDeriv1D u h s y)) t x := by rfl

/-- Depth-potential representation $w(h, \dot{h}) = \tilde{w}(h^{-1}, -\dot{h} / h^2)$ induced by
an inverse-depth potential $\tilde{w}(\tau, \dot{\tau})$. -/
noncomputable def potentialFromTau (wt : ℝ → ℝ → ℝ) (h dh : ℝ) : ℝ := wt h⁻¹ (-dh / h ^ 2)

theorem potentialFromTau_def (wt : ℝ → ℝ → ℝ) :
    potentialFromTau wt = fun h dh ↦ wt h⁻¹ (-dh / h ^ 2) := by rfl

@[simp] theorem potentialFromTau_apply (wt : ℝ → ℝ → ℝ) (h dh : ℝ) :
    potentialFromTau wt h dh = wt h⁻¹ (-dh / h ^ 2) := by rfl

/-- Exact Euler-Lagrange change-of-potential identity
$h^2 \frac{\delta w}{\delta h} = -\frac{\delta \tilde{w}}{\delta \tau}$ for
$w(h, \dot{h}) = \tilde{w}(h^{-1}, -\dot{h} / h^2)$ along any $C^2$ positive-depth trajectory. -/
theorem sq_mul_variationalDerivDepth_potentialFromTau {wt h u : ℝ → ℝ → ℝ}
    (hwt : ContDiff ℝ 2 (Function.uncurry wt)) (hh : ContDiff ℝ 2 (Function.uncurry h))
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hpos : ∀ t x, 0 < h t x) (t x : ℝ) :
    (h t x) ^ 2 * variationalDerivDepth (potentialFromTau wt) u h t x =
      -variationalDerivTau wt u (invDepth h) t x := by
  have hdh : Differentiable ℝ (Function.uncurry h) := hh.differentiable (by simp)
  have hdwt : Differentiable ℝ (Function.uncurry wt) := hwt.differentiable (by simp)
  have hdwt_dot : Differentiable ℝ (Function.uncurry (lagrangianPartialDotTau wt)) := by
    have heq : lagrangianPartialDotTau wt = partialX wt :=
      funext fun τ ↦ funext fun dτ ↦ by rw [lagrangianPartialDotTau_apply, partialX_apply]
    rw [heq]; exact (contDiff_partialX (n := 1) hwt).differentiable (by simp)
  have hτ_eq : ∀ s y, invDepth h s y = (h s y)⁻¹ := fun s y ↦ invDepth_apply h s y
  have hdτ_eq : ∀ s y,
      materialDeriv1D u (invDepth h) s y = -materialDeriv1D u h s y / (h s y) ^ 2 :=
    fun s y ↦ materialDeriv1D_invDepth (hdh (s, y)) (hpos s y).ne'
  have hne : h t x ≠ 0 := (hpos t x).ne'
  have hpart_h : deriv (fun r ↦ potentialFromTau wt r (materialDeriv1D u h t x)) (h t x) =
      lagrangianPartialTau wt (invDepth h t x) (materialDeriv1D u (invDepth h) t x) *
        -(h t x ^ 2)⁻¹ + lagrangianPartialDotTau wt (invDepth h t x)
        (materialDeriv1D u (invDepth h) t x) * (2 * materialDeriv1D u h t x / (h t x) ^ 3) := by
    have hγ₂ : HasDerivAt (fun r : ℝ ↦ -materialDeriv1D u h t x / r ^ 2)
        (2 * materialDeriv1D u h t x / (h t x) ^ 3) (h t x) := by
      have hp : HasDerivAt (fun r : ℝ ↦ -materialDeriv1D u h t x / r ^ 2)
          ((0 * (h t x) ^ 2 - (-materialDeriv1D u h t x) * (2 * (h t x) ^ (2 - 1) * 1)) /
            ((h t x) ^ 2) ^ 2) (h t x) :=
        (((hasDerivAt_const (h t x) (-materialDeriv1D u h t x)).div
          ((hasDerivAt_id (h t x)).pow 2) (pow_ne_zero 2 hne)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl))
      convert hp using 1; field_simp [hne]; ring
    have hd : HasDerivAt (fun r ↦ potentialFromTau wt r (materialDeriv1D u h t x)) _ (h t x) :=
      (hasDerivAt_comp₂ (hdwt ((h t x)⁻¹, -materialDeriv1D u h t x / (h t x) ^ 2))
        (hasDerivAt_inv hne) hγ₂).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ (potentialFromTau_apply wt r _).symm)
    rw [hd.deriv, partialT_apply, partialX_apply, ← lagrangianPartialTau_apply,
      ← lagrangianPartialDotTau_apply, ← hτ_eq t x, ← hdτ_eq t x]; ring
  have hpart_dh : ∀ s y, deriv (fun r ↦ potentialFromTau wt (h s y) r) (materialDeriv1D u h s y) =
      -lagrangianPartialDotTau wt (invDepth h s y) (materialDeriv1D u (invDepth h) s y) *
        (invDepth h s y) ^ 2 := fun s y ↦ by
    have hγ₂ : HasDerivAt (fun r : ℝ ↦ -r / (h s y) ^ 2) (-1 / (h s y) ^ 2)
        (materialDeriv1D u h s y) :=
      (((hasDerivAt_id (materialDeriv1D u h s y)).neg.div_const ((h s y) ^ 2))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    have hd : HasDerivAt (fun r ↦ potentialFromTau wt (h s y) r) _ (materialDeriv1D u h s y) :=
      (hasDerivAt_comp₂ (hdwt ((h s y)⁻¹, -materialDeriv1D u h s y / (h s y) ^ 2))
        (hasDerivAt_const _ _) hγ₂).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ (potentialFromTau_apply wt (h s y) r).symm)
    rw [hd.deriv, partialT_apply, partialX_apply, ← lagrangianPartialDotTau_apply,
      ← hτ_eq s y, ← hdτ_eq s y, hτ_eq s y]; ring
  set Ψ : ℝ → ℝ → ℝ := fun s y ↦
    lagrangianPartialDotTau wt (invDepth h s y) (materialDeriv1D u (invDepth h) s y)
  have hτ_cd : ContDiff ℝ (2 : ℕ) (Function.uncurry (invDepth h)) :=
    contDiff_invDepth hh fun s y ↦ (hpos s y).ne'
  have hdτ_cd := contDiff_materialDeriv1D (n := 1) (hu.of_le (by norm_num)) hτ_cd
  have hΨ_diff : DifferentiableAt ℝ (Function.uncurry Ψ) (t, x) :=
    (hdwt_dot.comp ((hτ_cd.differentiable (by simp)).prodMk
      (hdτ_cd.differentiable (by simp)))) (t, x)
  have hτ_diff : DifferentiableAt ℝ (Function.uncurry (invDepth h)) (t, x) :=
    (hτ_cd.differentiable (by simp)) (t, x)
  have hτ2_diff : DifferentiableAt ℝ (Function.uncurry fun s y ↦ (invDepth h s y) ^ 2) (t, x) :=
    ((hτ_cd.pow 2).differentiable (by simp)) (t, x)
  have hprod_diff : DifferentiableAt ℝ
      (Function.uncurry fun s y ↦ Ψ s y * (invDepth h s y) ^ 2) (t, x) := hΨ_diff.mul hτ2_diff
  have hdt_part_dh : materialDeriv1D u
      (fun s y ↦ deriv (fun r ↦ potentialFromTau wt (h s y) r) (materialDeriv1D u h s y)) t x =
      -materialDeriv1D u Ψ t x * (invDepth h t x) ^ 2 -
        Ψ t x * (2 * invDepth h t x * materialDeriv1D u (invDepth h) t x) := by
    have hfun : (fun s y ↦ deriv (fun r ↦ potentialFromTau wt (h s y) r)
        (materialDeriv1D u h s y)) = fun s y ↦ (-1 : ℝ) * (Ψ s y * (invDepth h s y) ^ 2) := by
      ext s y; rw [hpart_dh s y]; ring
    have hsq : (fun s y ↦ (invDepth h s y) ^ 2) = fun s y ↦ invDepth h s y * invDepth h s y :=
      funext fun s ↦ funext fun y ↦ sq _
    rw [hfun, materialDeriv1D_const_mul hprod_diff, materialDeriv1D_mul hΨ_diff hτ2_diff,
      hsq, materialDeriv1D_mul hτ_diff hτ_diff]; ring
  rw [variationalDerivDepth_apply, variationalDerivTau_apply, hpart_h, hdt_part_dh]
  dsimp only [Ψ]; rw [hτ_eq t x, hdτ_eq t x]; field_simp [hne]; ring

/-- Splitting the total inverse-depth potential $\tilde{w}(\tau, \dot{\tau}) = \frac{g}{2\tau}
+ \mathcal{L}(\tau, \dot{\tau})$ separates the hydrostatic pressure $\frac{1}{2} g h^2$ from the
dispersive variational stress $-\frac{\delta \mathcal{L}}{\delta \tau}$. -/
theorem neg_variationalDerivTau_gravity_add (g : ℝ) {L u h : ℝ → ℝ → ℝ}
    (hL : Differentiable ℝ (Function.uncurry L)) (hpos : ∀ t x, 0 < h t x) (t x : ℝ) :
    -variationalDerivTau (fun τ dτ ↦ g / (2 * τ) + L τ dτ) u (invDepth h) t x =
      g * (h t x) ^ 2 / 2 - variationalDerivTau L u (invDepth h) t x := by
  have hne : h t x ≠ 0 := (hpos t x).ne'
  have hτ_ne : invDepth h t x ≠ 0 := by rw [invDepth_apply]; exact inv_ne_zero hne
  have hgrav_d : DifferentiableAt ℝ (fun r ↦ g / (2 * r)) (invDepth h t x) :=
    (differentiableAt_const g).div (differentiableAt_id.const_mul 2)
      (mul_ne_zero two_ne_zero hτ_ne)
  have hgrav_val : deriv (fun r ↦ g / (2 * r)) (invDepth h t x) = -g * (h t x) ^ 2 / 2 := by
    have hd : HasDerivAt (fun r ↦ g / (2 * r)) ((g / 2) * -(invDepth h t x ^ 2)⁻¹)
        (invDepth h t x) := ((hasDerivAt_inv hτ_ne).const_mul (g / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp; ring)
    rw [hd.deriv, invDepth_apply]; field_simp [hne]
  have hptau : lagrangianPartialTau (fun τ dτ ↦ g / (2 * τ) + L τ dτ)
      (invDepth h t x) (materialDeriv1D u (invDepth h) t x) = -g * (h t x) ^ 2 / 2 +
        lagrangianPartialTau L (invDepth h t x) (materialDeriv1D u (invDepth h) t x) := by
    rw [lagrangianPartialTau_apply, lagrangianPartialTau_apply,
      deriv_fn_add hgrav_d (diffAt_fst (hL _)), hgrav_val]
  have hpdot : (fun s y ↦ lagrangianPartialDotTau (fun τ dτ ↦ g / (2 * τ) + L τ dτ)
      (invDepth h s y) (materialDeriv1D u (invDepth h) s y)) =
      fun s y ↦ lagrangianPartialDotTau L (invDepth h s y) (materialDeriv1D u (invDepth h) s y) :=
    funext fun s ↦ funext fun y ↦ by
      rw [lagrangianPartialDotTau_apply, lagrangianPartialDotTau_apply, deriv_const_add]
  rw [variationalDerivTau_apply, variationalDerivTau_apply, hptau, hpdot]; ring

/-- Internal dispersive energy $E(\tau, \dot{\tau}) = \mathcal{L}(\tau, \dot{\tau})
- \dot{\tau} \frac{\partial \mathcal{L}}{\partial \dot{\tau}}$ associated with a Lagrangian
potential $\mathcal{L}(\tau, \dot{\tau})$. -/
noncomputable def dispersiveEnergyE (L : ℝ → ℝ → ℝ) (τ dτ : ℝ) : ℝ :=
  L τ dτ - dτ * lagrangianPartialDotTau L τ dτ

theorem dispersiveEnergyE_def (L : ℝ → ℝ → ℝ) :
    dispersiveEnergyE L = fun τ dτ ↦ L τ dτ - dτ * lagrangianPartialDotTau L τ dτ := by rfl

@[simp] theorem dispersiveEnergyE_apply (L : ℝ → ℝ → ℝ) (τ dτ : ℝ) :
    dispersiveEnergyE L τ dτ = L τ dτ - dτ * lagrangianPartialDotTau L τ dτ := by rfl

/-- General Lagrangian 1D geometrical Green-Naghdi system generated by potential
$\mathcal{L}(\tau, \dot{\tau})$: positive depth $h > 0$, mass conservation $h_t + (h u)_x = 0$,
and momentum conservation $(h u)_t + (h u^2 + g h^2 / 2 - \delta \mathcal{L} / \delta \tau)_x = 0$
with $\tau = h^{-1}$. -/
def IsLagrangianGGNSolution (g : ℝ) (L : ℝ → ℝ → ℝ) (h u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, 0 < h t x) ∧ (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
    (∀ t x, partialT (fun s y ↦ h s y * u s y) t x +
      partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 -
        variationalDerivTau L u (invDepth h) s y) t x = 0)

@[simp] theorem isLagrangianGGNSolution_iff (g : ℝ) (L : ℝ → ℝ → ℝ) (h u : ℝ → ℝ → ℝ) :
    IsLagrangianGGNSolution g L h u ↔
      (∀ t x, 0 < h t x) ∧ (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
        (∀ t x, partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 -
            variationalDerivTau L u (invDepth h) s y) t x = 0) := by rfl

/-- For the simplified wide-channel Lagrangian potential
$\mathcal{L}(\tau, \dot{\tau}) = -\frac{1}{2} \chi \dot{\tau}^2$, the dispersive variational
derivative equals $\chi \ddot{\tau}$ and the internal dispersive energy equals
$\frac{1}{2} \chi \dot{\tau}^2$. -/
theorem simplified_lagrangian_variational_and_energy (χ : ℝ) {u τ : ℝ → ℝ → ℝ}
    (hdτ : Differentiable ℝ (Function.uncurry (materialDeriv1D u τ))) (t x : ℝ) :
    variationalDerivTau (fun _ dτ ↦ -χ * dτ ^ 2 / 2) u τ t x =
        χ * materialDeriv1D u (materialDeriv1D u τ) t x ∧
      dispersiveEnergyE (fun _ dτ ↦ -χ * dτ ^ 2 / 2) (τ t x) (materialDeriv1D u τ t x) =
        χ * (materialDeriv1D u τ t x) ^ 2 / 2 := by
  have hpdot : ∀ a b : ℝ, lagrangianPartialDotTau (fun _ dτ ↦ -χ * dτ ^ 2 / 2) a b = -χ * b :=
    fun a b ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ -χ * r ^ 2 / 2) ((-χ / 2) * (2 * b ^ (2 - 1) * 1)) b :=
        (((hasDerivAt_id b).pow 2).const_mul (-χ / 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp; ring)
      rw [lagrangianPartialDotTau_apply, hd.deriv]; ring
  refine ⟨?_, by rw [dispersiveEnergyE_apply, hpdot]; ring⟩
  rw [variationalDerivTau_apply, lagrangianPartialTau_apply, deriv_const]
  have hfun : (fun s y ↦ lagrangianPartialDotTau (fun _ dτ ↦ -χ * dτ ^ 2 / 2)
      (τ s y) (materialDeriv1D u τ s y)) = fun s y ↦ -χ * materialDeriv1D u τ s y :=
    funext fun s ↦ funext fun y ↦ hpdot _ _
  rw [hfun, materialDeriv1D_const_mul (hdτ (t, x))]; ring

/-- Equivalence between `IsSimplifiedGGNSolution` and `IsLagrangianGGNSolution` with potential
$\mathcal{L}(\tau, \dot{\tau}) = -\frac{1}{2} \chi \dot{\tau}^2$ for $C^2$ trajectories. -/
theorem isLagrangianGGNSolution_simplified_iff (g χ : ℝ) {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    IsLagrangianGGNSolution g (fun _ dτ ↦ -χ * dτ ^ 2 / 2) h u ↔
      IsSimplifiedGGNSolution g χ h u := by
  rw [isLagrangianGGNSolution_iff, isSimplifiedGGNSolution_iff]
  refine and_congr_right fun hpos ↦ and_congr_right fun _ ↦ ?_
  have hdτ : Differentiable ℝ (Function.uncurry (materialDeriv1D u (invDepth h))) :=
    (contDiff_materialDeriv1D hu (contDiff_invDepth hh fun s y ↦ (hpos s y).ne')).differentiable
      (by simp)
  simp only [fun s y ↦ (simplified_lagrangian_variational_and_energy χ hdτ s y).1]

/-- Exact energy conservation law for any $C^3$ positive-depth solution of the general Lagrangian
geometrical Green-Naghdi system:
$\partial_t \left(h \left(\frac{u^2}{2} + \frac{g h}{2} + E\right)\right) +
\partial_x \left(h u \left(\frac{u^2}{2} + \frac{g h}{2} + E\right) +
\left(\frac{g h^2}{2} - \frac{\delta \mathcal{L}}{\delta \tau}\right) u\right) = 0$. -/
theorem lagrangian_energy_conservation {g : ℝ} {L h u : ℝ → ℝ → ℝ}
    (hL : ContDiff ℝ 3 (Function.uncurry L)) (hh : ContDiff ℝ 3 (Function.uncurry h))
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hsol : IsLagrangianGGNSolution g L h u) (t x : ℝ) :
    partialT (fun s y ↦ h s y * ((u s y) ^ 2 / 2 + g * h s y / 2 +
        dispersiveEnergyE L (invDepth h s y) (materialDeriv1D u (invDepth h) s y))) t x +
      partialX (fun s y ↦ h s y * u s y * ((u s y) ^ 2 / 2 + g * h s y / 2 +
          dispersiveEnergyE L (invDepth h s y) (materialDeriv1D u (invDepth h) s y)) +
        (g * (h s y) ^ 2 / 2 - variationalDerivTau L u (invDepth h) s y) * u s y) t x = 0 := by
  rcases hsol with ⟨hpos, hmass, hmom⟩
  set τ := invDepth h; set dτ := materialDeriv1D u τ
  set Ψ : ℝ → ℝ → ℝ := fun s y ↦ lagrangianPartialDotTau L (τ s y) (dτ s y)
  set EField : ℝ → ℝ → ℝ := fun s y ↦ dispersiveEnergyE L (τ s y) (dτ s y)
  set PField : ℝ → ℝ → ℝ := fun s y ↦ g * (h s y) ^ 2 / 2 - variationalDerivTau L u τ s y
  set eField : ℝ → ℝ → ℝ := fun s y ↦ (u s y) ^ 2 / 2 + g * h s y / 2 + EField s y
  have hdh := hh.differentiable (by simp); have hdu := hu.differentiable (by simp)
  have hdL := hL.differentiable (by simp)
  have hτ_cd : ContDiff ℝ (3 : ℕ) (Function.uncurry τ) :=
    contDiff_invDepth hh fun s y ↦ (hpos s y).ne'
  have hdτ_cd := contDiff_materialDeriv1D (n := 2) (hu.of_le (by norm_num)) hτ_cd
  have hτ_diff := hτ_cd.differentiable (by simp); have hdτ_diff := hdτ_cd.differentiable (by simp)
  have hLp1_cd : ContDiff ℝ (2 : ℕ) (Function.uncurry (lagrangianPartialTau L)) := by
    have heq : lagrangianPartialTau L = partialT L :=
      funext fun a ↦ funext fun b ↦ by rw [lagrangianPartialTau_apply, partialT_apply]
    rw [heq]; exact contDiff_partialT (n := 2) hL
  have hLp2_cd : ContDiff ℝ (2 : ℕ) (Function.uncurry (lagrangianPartialDotTau L)) := by
    have heq : lagrangianPartialDotTau L = partialX L :=
      funext fun a ↦ funext fun b ↦ by rw [lagrangianPartialDotTau_apply, partialX_apply]
    rw [heq]; exact contDiff_partialX (n := 2) hL
  have hΨ_cd : ContDiff ℝ (2 : ℕ) (Function.uncurry Ψ) :=
    hLp2_cd.comp ((hτ_cd.of_le (by norm_num)).prodMk hdτ_cd)
  have hΨ_diff := hΨ_cd.differentiable (by simp)
  have hvar_cd : ContDiff ℝ (1 : ℕ) (Function.uncurry (variationalDerivTau L u τ)) := by
    have heq : Function.uncurry (variationalDerivTau L u τ) = fun q ↦
        Function.uncurry (lagrangianPartialTau L) (Function.uncurry τ q, Function.uncurry dτ q) -
          Function.uncurry (materialDeriv1D u Ψ) q := by
      ext ⟨s, y⟩; simp [variationalDerivTau_apply, Ψ, dτ]
    rw [heq]
    exact ((hLp1_cd.of_le (by norm_num)).comp
      ((hτ_cd.of_le (by norm_num)).prodMk (hdτ_cd.of_le (by norm_num)))).sub
      (contDiff_materialDeriv1D (hu.of_le (by norm_num)) hΨ_cd)
  have hvar_d := hvar_cd.differentiable (by simp)
  have hLcomp_diff : Differentiable ℝ (Function.uncurry fun s y ↦ L (τ s y) (dτ s y)) :=
    hdL.comp (hτ_diff.prodMk hdτ_diff)
  have hE_diff : Differentiable ℝ (Function.uncurry EField) := by
    have heq : Function.uncurry EField = fun q ↦
        Function.uncurry (fun s y ↦ L (τ s y) (dτ s y)) q -
          Function.uncurry dτ q * Function.uncurry Ψ q := by
      ext ⟨s, y⟩; simp [EField, dispersiveEnergyE_apply, Ψ]
    rw [heq]; exact hLcomp_diff.sub (hdτ_diff.mul hΨ_diff)
  have hL_dt : materialDeriv1D u (fun s y ↦ L (τ s y) (dτ s y)) t x =
      lagrangianPartialTau L (τ t x) (dτ t x) * dτ t x + Ψ t x * materialDeriv1D u dτ t x := by
    have hpt : partialT (fun s y ↦ L (τ s y) (dτ s y)) t x =
        partialT τ t x * lagrangianPartialTau L (τ t x) (dτ t x) + partialT dτ t x * Ψ t x := by
      rw [partialT_apply, (hasDerivAt_comp₂ (γ₁ := fun s ↦ τ s x) (γ₂ := fun s ↦ dτ s x)
        (hdL (τ t x, dτ t x)) (hasDerivAt_partialT (hτ_diff (t, x)))
        (hasDerivAt_partialT (hdτ_diff (t, x)))).deriv, ← partialT_eq_fderiv (hτ_diff (t, x)),
        ← partialT_eq_fderiv (hdτ_diff (t, x)), partialT_apply L, partialX_apply L,
        ← lagrangianPartialTau_apply L, ← lagrangianPartialDotTau_apply L]
    have hpx : partialX (fun s y ↦ L (τ s y) (dτ s y)) t x =
        partialX τ t x * lagrangianPartialTau L (τ t x) (dτ t x) + partialX dτ t x * Ψ t x := by
      rw [partialX_apply, (hasDerivAt_comp₂ (γ₁ := fun y ↦ τ t y) (γ₂ := fun y ↦ dτ t y)
        (hdL (τ t x, dτ t x)) (hasDerivAt_partialX (hτ_diff (t, x)))
        (hasDerivAt_partialX (hdτ_diff (t, x)))).deriv, ← partialX_eq_fderiv (hτ_diff (t, x)),
        ← partialX_eq_fderiv (hdτ_diff (t, x)), partialT_apply L, partialX_apply L,
        ← lagrangianPartialTau_apply L, ← lagrangianPartialDotTau_apply L]
    rw [materialDeriv1D_apply, hpt, hpx, materialDeriv1D_apply]
    dsimp only [dτ, Ψ]; rw [materialDeriv1D_apply]; ring
  have hdτΨ_d : DifferentiableAt ℝ (Function.uncurry fun s y ↦ dτ s y * Ψ s y) (t, x) := by
    change DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦ Function.uncurry dτ q * Function.uncurry Ψ q) (t, x)
    exact (hdτ_diff (t, x)).mul (hΨ_diff (t, x))
  have hE_mat : partialT EField t x + u t x * partialX EField t x =
      dτ t x * variationalDerivTau L u τ t x := by
    rw [← materialDeriv1D_apply]
    have heq : EField = fun s y ↦ L (τ s y) (dτ s y) - dτ s y * Ψ s y := by
      ext s y; simp [EField, dispersiveEnergyE_apply, Ψ]
    rw [heq, materialDeriv1D_sub (hLcomp_diff (t, x)) hdτΨ_d,
      hL_dt, materialDeriv1D_mul (hdτ_diff (t, x)) (hΨ_diff (t, x)), variationalDerivTau_apply]
    dsimp only [dτ, Ψ]; ring
  have hdh_t := diffAt_fst (hdh (t, x)); have hdh_x := diffAt_snd (hdh (t, x))
  have hdu_t := diffAt_fst (hdu (t, x)); have hdu_x := diffAt_snd (hdu (t, x))
  have hE_t := diffAt_fst (hE_diff (t, x)); have hE_x := diffAt_snd (hE_diff (t, x))
  have hvar_x := diffAt_snd (hvar_d (t, x))
  have hP_x : DifferentiableAt ℝ (fun y ↦ PField t y) x := by dsimp only [PField]; fun_prop
  have he_t : DifferentiableAt ℝ (fun s ↦ eField s x) t := by dsimp only [eField]; fun_prop
  have he_x : DifferentiableAt ℝ (fun y ↦ eField t y) x := by dsimp only [eField]; fun_prop
  have hmass_exp : partialT h t x + partialX h t x * u t x + h t x * partialX u t x = 0 := by
    linarith [hmass t x, partialX_mul hdh_x hdu_x]
  have hhdτ : h t x * dτ t x = partialX u t x := by
    have hne : h t x ≠ 0 := (hpos t x).ne'
    rw [show dτ t x = _ from materialDeriv1D_invDepth (hdh (t, x)) hne, materialDeriv1D_apply]
    apply mul_left_cancel₀ hne; field_simp [hne]; linarith [hmass_exp]
  have hu2_x : partialX (fun s y ↦ (u s y) ^ 2) t x = 2 * u t x * partialX u t x := by
    rw [partialX_apply, deriv_fn_pow 2 hdu_x, ← partialX_apply]; ring
  have hu2_t : partialT (fun s y ↦ (u s y) ^ 2) t x = 2 * u t x * partialT u t x := by
    rw [partialT_apply, deriv_fn_pow 2 hdu_t, ← partialT_apply]; ring
  have hmom_exp :
      h t x * (partialT u t x + u t x * partialX u t x) + partialX PField t x = 0 := by
    have hflux_eq : (fun s y ↦ h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 -
        variationalDerivTau L u τ s y) = fun s y ↦ h s y * (u s y) ^ 2 + PField s y := by
      ext s y; dsimp only [PField]; ring
    have hm := hmom t x
    rw [hflux_eq, partialT_mul hdh_t hdu_t, partialX_add (by fun_prop) hP_x,
      partialX_mul hdh_x (by fun_prop), hu2_x] at hm
    linear_combination hm - u t x * hmass_exp
  have he_def : eField = fun s y ↦ (1 / 2 : ℝ) * (u s y) ^ 2 + (g / 2) * h s y + EField s y := by
    ext s y; dsimp only [eField]; ring
  have he_pt : partialT eField t x =
      u t x * partialT u t x + g * partialT h t x / 2 + partialT EField t x := by
    rw [he_def, partialT_add (by fun_prop) hE_t, partialT_add (by fun_prop) (by fun_prop),
      partialT_const_mul (1 / 2) (by fun_prop), partialT_const_mul (g / 2) hdh_t, hu2_t]; ring
  have he_px : partialX eField t x =
      u t x * partialX u t x + g * partialX h t x / 2 + partialX EField t x := by
    rw [he_def, partialX_add (by fun_prop) hE_x, partialX_add (by fun_prop) (by fun_prop),
      partialX_const_mul (1 / 2) (by fun_prop), partialX_const_mul (g / 2) hdh_x, hu2_x]; ring
  change partialT (fun s y ↦ h s y * eField s y) t x +
    partialX (fun s y ↦ (h s y * u s y) * eField s y + PField s y * u s y) t x = 0
  rw [partialT_mul hdh_t he_t, partialX_add (by fun_prop) (by fun_prop),
    partialX_mul (by fun_prop) he_x, partialX_mul hdh_x hdu_x, partialX_mul hP_x hdu_x,
    he_pt, he_px]
  have hP_def : PField t x = g * (h t x) ^ 2 / 2 - variationalDerivTau L u τ t x := rfl
  linear_combination (eField t x + g * h t x / 2) * hmass_exp + u t x * hmom_exp +
    h t x * hE_mat + variationalDerivTau L u τ t x * hhdτ + partialX u t x * hP_def

/-- Exact energy conservation law for any $C^3$ solution of the simplified geometrical
Green-Naghdi system:
$\partial_t \left(h \left(\frac{u^2}{2} + \frac{g h}{2} +
\frac{\chi \dot{\tau}^2}{2}\right)\right) +
\partial_x \left(h u \left(\frac{u^2}{2} + \frac{g h}{2} +
\frac{\chi \dot{\tau}^2}{2}\right) + \left(\frac{g h^2}{2} - \chi \ddot{\tau}\right) u\right)
= 0$. -/
theorem simplified_ggn_energy_conservation {g χ : ℝ} {h u : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 3 (Function.uncurry h)) (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hsol : IsSimplifiedGGNSolution g χ h u) (t x : ℝ) :
    partialT (fun s y ↦ h s y * ((u s y) ^ 2 / 2 + g * h s y / 2 +
        χ * (materialDeriv1D u (invDepth h) s y) ^ 2 / 2)) t x +
      partialX (fun s y ↦ h s y * u s y * ((u s y) ^ 2 / 2 + g * h s y / 2 +
          χ * (materialDeriv1D u (invDepth h) s y) ^ 2 / 2) +
        (g * (h s y) ^ 2 / 2 -
          χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y) * u s y) t x = 0 := by
  set L : ℝ → ℝ → ℝ := fun _ dτ ↦ -χ * dτ ^ 2 / 2
  have hL : ContDiff ℝ 3 (Function.uncurry L) :=
    (contDiff_const.mul (contDiff_snd.pow 2)).div_const (2 : ℝ)
  have hsolL : IsLagrangianGGNSolution g L h u :=
    (isLagrangianGGNSolution_simplified_iff g χ
      (hh.of_le (by norm_num)) (hu.of_le (by norm_num))).mpr hsol
  have hpos := ((isSimplifiedGGNSolution_iff g χ h u).mp hsol).1
  have hdτ : Differentiable ℝ (Function.uncurry (materialDeriv1D u (invDepth h))) :=
    (contDiff_materialDeriv1D (n := 2) (hu.of_le (by norm_num))
      (contDiff_invDepth hh fun s y ↦ (hpos s y).ne')).differentiable (by simp)
  have hv : ∀ s y, variationalDerivTau L u (invDepth h) s y =
      χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y :=
    fun s y ↦ (simplified_lagrangian_variational_and_energy χ hdτ s y).1
  have he : ∀ s y, dispersiveEnergyE L (invDepth h s y) (materialDeriv1D u (invDepth h) s y) =
      χ * (materialDeriv1D u (invDepth h) s y) ^ 2 / 2 :=
    fun s y ↦ (simplified_lagrangian_variational_and_energy χ hdτ s y).2
  simpa only [hv, he] using lagrangian_energy_conservation hL hh hu hsolL t x

/-- Non-vacuity witness: any positive uniform depth $h_0 > 0$ moving at uniform velocity
$u_0 \neq 0$ forms a smooth solution of `IsSimplifiedGGNSolution` with strictly positive energy
density and non-vanishing energy flux. -/
theorem uniform_flow_isSimplifiedGGNSolution {g χ h₀ u₀ : ℝ}
    (hg : 0 < g) (hh₀ : 0 < h₀) (hu₀ : u₀ ≠ 0) :
    ContDiff ℝ 3 (Function.uncurry fun _ _ : ℝ ↦ h₀) ∧
      ContDiff ℝ 3 (Function.uncurry fun _ _ : ℝ ↦ u₀) ∧
      IsSimplifiedGGNSolution g χ (fun _ _ ↦ h₀) (fun _ _ ↦ u₀) ∧
      0 < h₀ * (u₀ ^ 2 / 2 + g * h₀ / 2) ∧ h₀ * u₀ * (u₀ ^ 2 / 2 + g * h₀) ≠ 0 := by
  refine ⟨contDiff_const, contDiff_const, ?_, by positivity,
    mul_ne_zero (mul_ne_zero hh₀.ne' hu₀) (by positivity)⟩
  rw [isSimplifiedGGNSolution_iff]
  refine ⟨fun _ _ ↦ hh₀, fun _ _ ↦ by simp [partialT_apply, partialX_apply], fun _ _ ↦ ?_⟩
  have h0 : materialDeriv1D (fun _ _ ↦ u₀)
      (materialDeriv1D (fun _ _ ↦ u₀) (invDepth fun _ _ ↦ h₀)) = fun _ _ ↦ 0 := by
    ext s y; simp [materialDeriv1D_apply, partialT_apply, partialX_apply, invDepth_apply]
  rw [h0]; simp [partialT_apply, partialX_apply]

/-! ### 3. Linearized System, Dispersion Relation, and Lemoine Bore Wavelength -/

/-- Linearized 1D geometrical Green-Naghdi system around a rest state of uniform average depth
$h_0$: mass perturbation $\eta_t + h_0 u_x = 0$ and linearized momentum
$u_t + g \eta_x = \frac{\chi}{h_0^2} u_{xxt}$. -/
def IsLinearizedGGNSolution (g χ h₀ : ℝ) (η u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, partialT η t x + h₀ * partialX u t x = 0) ∧
    (∀ t x, partialT u t x + g * partialX η t x =
      (χ / h₀ ^ 2) * partialT (partialX (partialX u)) t x)

@[simp] theorem isLinearizedGGNSolution_iff (g χ h₀ : ℝ) (η u : ℝ → ℝ → ℝ) :
    IsLinearizedGGNSolution g χ h₀ η u ↔
      (∀ t x, partialT η t x + h₀ * partialX u t x = 0) ∧
        (∀ t x, partialT u t x + g * partialX η t x =
          (χ / h₀ ^ 2) * partialT (partialX (partialX u)) t x) := by rfl

/-- For $C^3$ velocity fields, the mixed third derivative $u_{xxt}$ coincides with $u_{txx}$. -/
theorem partialT_partialX_partialX_eq {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (t x : ℝ) :
    partialT (partialX (partialX u)) t x = partialX (partialX (partialT u)) t x := by
  rw [partialT_partialX_comm (contDiff_partialX (n := 2) hu) t x]
  have hcomm : partialT (partialX u) = partialX (partialT u) :=
    funext fun s ↦ funext fun y ↦ partialT_partialX_comm (hu.of_le (by norm_num)) s y
  rw [hcomm]

private lemma deriv_mul_at_zero {K : ℝ → ℝ} (hK : ContinuousAt K 0) :
    deriv (fun ε ↦ ε * K ε) 0 = K 0 := by
  refine HasDerivAt.deriv (hasDerivAt_iff_tendsto_slope_zero.mpr ?_)
  refine (hK.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
  exact (inv_mul_cancel_left₀ hε (K ε)).symm

private lemma contDiffAt_partialT₃ {F : ℝ → ℝ → ℝ → ℝ} {n : ℕ} {q₀ : ℝ × (ℝ × ℝ)}
    (hF : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) q₀) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun q : ℝ × (ℝ × ℝ) ↦ partialT (F q.1) q.2.1 q.2.2) q₀ := by
  refine (((ContinuousLinearMap.apply ℝ ℝ ((0, (1, 0)) : ℝ × (ℝ × ℝ))).contDiff.contDiffAt).comp
    q₀ (hF.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))).congr_of_eventuallyEq ?_
  filter_upwards [hF.eventually (by simp)] with ⟨ε, s, y⟩ hq
  have hd : HasDerivAt (fun r ↦ F ε r y) _ s :=
    ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s ε).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]; rw [partialT_apply, hd.deriv]

private lemma contDiffAt_partialX₃ {F : ℝ → ℝ → ℝ → ℝ} {n : ℕ} {q₀ : ℝ × (ℝ × ℝ)}
    (hF : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) q₀) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun q : ℝ × (ℝ × ℝ) ↦ partialX (F q.1) q.2.1 q.2.2) q₀ := by
  refine (((ContinuousLinearMap.apply ℝ ℝ ((0, (0, 1)) : ℝ × (ℝ × ℝ))).contDiff.contDiffAt).comp
    q₀ (hF.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))).congr_of_eventuallyEq ?_
  filter_upwards [hF.eventually (by simp)] with ⟨ε, s, y⟩ hq
  have hd : HasDerivAt (fun z ↦ F ε s z) _ y :=
    ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y ε).prodMk ((hasDerivAt_const y s).prodMk (hasDerivAt_id y))))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]; rw [partialX_apply, hd.deriv]

/-- Formal perturbation derivation of the linearized geometrical Green-Naghdi equations: for $C^3$
perturbations $h_\varepsilon = h_0 + \varepsilon \eta$ and $u_\varepsilon = \varepsilon v$ around
rest state $(h_0, 0)$ ($h_0 > 0$), vanishing first-order $\varepsilon$-derivatives at
$\varepsilon = 0$ of the nonlinear mass and momentum residuals are equivalent to
`IsLinearizedGGNSolution g χ h₀ η v`. -/
theorem linearized_ggn_from_perturbation {g χ h₀ : ℝ} {η v : ℝ → ℝ → ℝ}
    (hh₀ : 0 < h₀) (hη : ContDiff ℝ 3 (Function.uncurry η))
    (hv : ContDiff ℝ 3 (Function.uncurry v)) :
    ((∀ t x, deriv (fun ε ↦ partialT (fun s y ↦ h₀ + ε * η s y) t x +
          partialX (fun s y ↦ (h₀ + ε * η s y) * (ε * v s y)) t x) 0 = 0) ∧
      (∀ t x, deriv (fun ε ↦ partialT (fun s y ↦ (h₀ + ε * η s y) * (ε * v s y)) t x +
          partialX (fun s y ↦ (h₀ + ε * η s y) * (ε * v s y) ^ 2 + g * (h₀ + ε * η s y) ^ 2 / 2 -
            χ * materialDeriv1D (fun r z ↦ ε * v r z)
              (materialDeriv1D (fun r z ↦ ε * v r z)
                (invDepth fun r z ↦ h₀ + ε * η r z)) s y) t x) 0 = 0)) ↔
      IsLinearizedGGNSolution g χ h₀ η v := by
  have hdη : Differentiable ℝ (Function.uncurry η) := hη.differentiable (by simp)
  have hdv : Differentiable ℝ (Function.uncurry v) := hv.differentiable (by simp)
  have hH_pt : ∀ ε s y, partialT (fun r z ↦ h₀ + ε * η r z) s y = ε * partialT η s y :=
    fun ε s y ↦ by
      rw [partialT_apply, deriv_const_add, deriv_fn_const_mul ε (diffAt_fst (hdη (s, y))),
        ← partialT_apply]
  have hH_px : ∀ ε s y, partialX (fun r z ↦ h₀ + ε * η r z) s y = ε * partialX η s y :=
    fun ε s y ↦ by
      rw [partialX_apply, deriv_const_add, deriv_fn_const_mul ε (diffAt_snd (hdη (s, y))),
        ← partialX_apply]
  have hmass_deriv : ∀ t x, deriv (fun ε ↦ partialT (fun s y ↦ h₀ + ε * η s y) t x +
      partialX (fun s y ↦ (h₀ + ε * η s y) * (ε * v s y)) t x) 0 =
      partialT η t x + h₀ * partialX v t x := by
    intro t x
    have hdηx := diffAt_snd (hdη (t, x)); have hdvx := diffAt_snd (hdv (t, x))
    have hfun : (fun ε ↦ partialT (fun s y ↦ h₀ + ε * η s y) t x +
        partialX (fun s y ↦ (h₀ + ε * η s y) * (ε * v s y)) t x) =
        fun ε ↦ ε * ((partialT η t x + h₀ * partialX v t x) +
          ε * (partialX η t x * v t x + η t x * partialX v t x)) := by
      ext ε
      rw [hH_pt, partialX_mul (by fun_prop) (by fun_prop), hH_px, partialX_const_mul ε hdvx]; ring
    rw [hfun, deriv_mul_at_zero (by fun_prop)]; ring
  have hmom_deriv : ∀ t x, deriv (fun ε ↦
      partialT (fun s y ↦ (h₀ + ε * η s y) * (ε * v s y)) t x +
        partialX (fun s y ↦ (h₀ + ε * η s y) * (ε * v s y) ^ 2 + g * (h₀ + ε * η s y) ^ 2 / 2 -
          χ * materialDeriv1D (fun r z ↦ ε * v r z)
            (materialDeriv1D (fun r z ↦ ε * v r z)
              (invDepth fun r z ↦ h₀ + ε * η r z)) s y) t x) 0 =
      h₀ * partialT v t x + g * h₀ * partialX η t x +
        (χ / h₀ ^ 2) * partialX (partialT (partialT η)) t x := by
    intro t x
    set g₁ : ℝ → ℝ → ℝ → ℝ := fun ε s y ↦
      -(partialT η s y + ε * v s y * partialX η s y) * (h₀ + ε * η s y)⁻¹ ^ 2
    set g₂ : ℝ → ℝ → ℝ → ℝ := fun ε s y ↦ partialT (g₁ ε) s y + ε * v s y * partialX (g₁ ε) s y
    have hη_t := contDiff_partialT (n := 2) hη; have hη_x := contDiff_partialX (n := 2) hη
    have hdη_t := hη_t.differentiable (by simp); have hdη_x := hη_x.differentiable (by simp)
    have hdη_tt := (contDiff_partialT (n := 1) hη_t).differentiable (by simp)
    have hden_cd : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ h₀ + q.1 * Function.uncurry η q.2) :=
      contDiff_const.add (contDiff_fst.mul ((hη.of_le (by norm_num)).comp contDiff_snd))
    have hg₁_cd : ContDiffAt ℝ (2 : ℕ)
        (fun q : ℝ × (ℝ × ℝ) ↦ g₁ q.1 q.2.1 q.2.2) (0, (t, x)) := by
      have hnum : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ -(Function.uncurry (partialT η) q.2 +
          q.1 * Function.uncurry v q.2 * Function.uncurry (partialX η) q.2)) :=
        (hη_t.comp contDiff_snd).add ((contDiff_fst.mul
          ((hv.of_le (by norm_num)).comp contDiff_snd)).mul (hη_x.comp contDiff_snd)) |>.neg
      exact hnum.contDiffAt.mul ((hden_cd.contDiffAt.inv (by simp [hh₀.ne'])).pow 2)
    have hg₂_cd : ContDiffAt ℝ (1 : ℕ) (fun q : ℝ × (ℝ × ℝ) ↦ g₂ q.1 q.2.1 q.2.2) (0, (t, x)) :=
      (contDiffAt_partialT₃ (n := 1) hg₁_cd).add
        ((contDiff_fst.mul ((hv.of_le (by norm_num)).comp contDiff_snd)).contDiffAt.mul
          (contDiffAt_partialX₃ (n := 1) hg₁_cd))
    have hg₂x_cont : ContinuousAt (fun ε ↦ partialX (g₂ ε) t x) 0 :=
      ContinuousAt.comp (f := fun ε : ℝ ↦ (ε, (t, x)))
        (contDiffAt_partialX₃ (n := 0) hg₂_cd).continuousAt (by fun_prop)
    have hpos_ev : ∀ᶠ q : ℝ × (ℝ × ℝ) in nhds (0, (t, x)),
        0 < h₀ + q.1 * Function.uncurry η q.2 :=
      (isOpen_lt continuous_const hden_cd.continuous).mem_nhds (by simp [hh₀])
    have hnhds : {q : ℝ × (ℝ × ℝ) | 0 < h₀ + q.1 * Function.uncurry η q.2 ∧
        ContDiffAt ℝ (1 : ℕ) (fun p : ℝ × (ℝ × ℝ) ↦ g₂ p.1 p.2.1 p.2.2) q} ∈ nhds (0, (t, x)) :=
      Filter.eventually_iff.mp (hpos_ev.and (hg₂_cd.eventually (by simp)))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨U₁, hU₁, U₂, hU₂, hsub⟩
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
    set K : ℝ → ℝ := fun ε ↦
      h₀ * partialT v t x + g * h₀ * partialX η t x - χ * partialX (g₂ ε) t x +
      ε * (partialT η t x * v t x + η t x * partialT v t x +
        g * η t x * partialX η t x + 2 * h₀ * v t x * partialX v t x) +
      ε ^ 2 * (partialX η t x * (v t x) ^ 2 + 2 * η t x * v t x * partialX v t x)
    have hev : (fun ε ↦ partialT (fun s y ↦ (h₀ + ε * η s y) * (ε * v s y)) t x +
        partialX (fun s y ↦ (h₀ + ε * η s y) * (ε * v s y) ^ 2 + g * (h₀ + ε * η s y) ^ 2 / 2 -
          χ * materialDeriv1D (fun r z ↦ ε * v r z)
            (materialDeriv1D (fun r z ↦ ε * v r z)
              (invDepth fun r z ↦ h₀ + ε * η r z)) s y) t x) =ᶠ[nhds 0] fun ε ↦ ε * K ε := by
      filter_upwards [Metric.ball_mem_nhds 0 hδ₁] with ε hε
      have hmem_b : ∀ s y, (s, y) ∈ Metric.ball (t, x) δ₂ → 0 < h₀ + ε * η s y ∧
          ContDiffAt ℝ (1 : ℕ) (fun q : ℝ × (ℝ × ℝ) ↦ g₂ q.1 q.2.1 q.2.2) (ε, (s, y)) :=
        fun s y hsy ↦ hsub (mk_mem_prod (hball₁ hε) (hball₂ hsy))
      set H : ℝ → ℝ → ℝ := fun s y ↦ h₀ + ε * η s y
      set uε : ℝ → ℝ → ℝ := fun s y ↦ ε * v s y
      have hdH : Differentiable ℝ (Function.uncurry H) :=
        (differentiable_const h₀).add (hdη.const_mul ε)
      have hduε : Differentiable ℝ (Function.uncurry uε) := hdv.const_mul ε
      have hdτ_b : ∀ s y, (s, y) ∈ Metric.ball (t, x) δ₂ →
          materialDeriv1D uε (invDepth H) s y = ε * g₁ ε s y := by
        intro s y hsy; have hne : H s y ≠ 0 := (hmem_b s y hsy).1.ne'
        rw [materialDeriv1D_invDepth (hdH (s, y)) hne, materialDeriv1D_apply, hH_pt, hH_px]
        dsimp only [uε, g₁, H]; field_simp [hne]
      have hddτ_b : ∀ s y, (s, y) ∈ Metric.ball (t, x) δ₂ →
          materialDeriv1D uε (materialDeriv1D uε (invDepth H)) s y = ε * g₂ ε s y := by
        intro s y hsy; have hne : H s y ≠ 0 := (hmem_b s y hsy).1.ne'
        have hdg₁ : DifferentiableAt ℝ (Function.uncurry (g₁ ε)) (s, y) := by
          have hn : DifferentiableAt ℝ (Function.uncurry fun r z ↦
              -(partialT η r z + ε * v r z * partialX η r z)) (s, y) := by
            change DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ -(Function.uncurry (partialT η) q +
              ε * Function.uncurry v q * Function.uncurry (partialX η) q)) (s, y); fun_prop
          exact hn.mul (((hdH (s, y)).inv hne).pow 2)
        have hct : ContinuousAt (fun r : ℝ ↦ (r, y)) s := by fun_prop
        have hcx : ContinuousAt (fun z : ℝ ↦ (s, z)) y := by fun_prop
        have heqt : (fun r ↦ materialDeriv1D uε (invDepth H) r y) =ᶠ[nhds s]
            fun r ↦ ε * g₁ ε r y := by
          filter_upwards [hct.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hsy)]
            with r hr using hdτ_b r y hr
        have heqx : (fun z ↦ materialDeriv1D uε (invDepth H) s z) =ᶠ[nhds y]
            fun z ↦ ε * g₁ ε s z := by
          filter_upwards [hcx.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hsy)]
            with z hz using hdτ_b s z hz
        rw [materialDeriv1D_apply, partialT_apply, heqt.deriv_eq,
          deriv_fn_const_mul ε (diffAt_fst hdg₁), partialX_apply, heqx.deriv_eq,
          deriv_fn_const_mul ε (diffAt_snd hdg₁), ← partialT_apply, ← partialX_apply]
        dsimp only [uε, g₂]; ring
      have hdHt := diffAt_fst (hdH (t, x)); have hdvt := diffAt_fst (hdv (t, x))
      have hpt_mom : partialT (fun s y ↦ H s y * uε s y) t x =
          ε * h₀ * partialT v t x +
            ε ^ 2 * (partialT η t x * v t x + η t x * partialT v t x) := by
        rw [partialT_mul hdHt (diffAt_fst (hduε (t, x))), hH_pt, partialT_const_mul ε hdvt]
        dsimp only [H, uε]; ring
      have hcx0 : ContinuousAt (fun y : ℝ ↦ (t, y)) x := by fun_prop
      have heq_flux : (fun y ↦ H t y * (uε t y) ^ 2 + g * (H t y) ^ 2 / 2 -
          χ * materialDeriv1D uε (materialDeriv1D uε (invDepth H)) t y) =ᶠ[nhds x]
          fun y ↦ (H t y * (uε t y) ^ 2 + (g / 2) * (H t y) ^ 2) - (χ * ε) * g₂ ε t y := by
        filter_upwards [hcx0.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₂))] with y hy
        rw [hddτ_b t y hy]; ring
      have hg₂_dy : DifferentiableAt ℝ (fun y ↦ g₂ ε t y) x := by
        have hd : HasDerivAt (fun y ↦ g₂ ε t y) _ x :=
          (((hmem_b t x (Metric.mem_ball_self hδ₂)).2.differentiableAt (by simp)).hasFDerivAt
            |>.comp_hasDerivAt x ((hasDerivAt_const x ε).prodMk
              ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))))
            |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        exact hd.differentiableAt
      have hdHy := diffAt_snd (hdH (t, x)); have hduy := diffAt_snd (hduε (t, x))
      have hpx_mom : partialX (fun s y ↦ H s y * (uε s y) ^ 2 + g * (H s y) ^ 2 / 2 -
          χ * materialDeriv1D uε (materialDeriv1D uε (invDepth H)) s y) t x =
          ((ε * partialX η t x) * (ε * v t x) ^ 2 +
            H t x * (2 * (ε * v t x) * (ε * partialX v t x)) +
            g * H t x * (ε * partialX η t x)) - χ * ε * partialX (g₂ ε) t x := by
        rw [partialX_apply, heq_flux.deriv_eq, deriv_fn_sub (by fun_prop) (by fun_prop),
          deriv_fn_add (by fun_prop) (by fun_prop), deriv_fn_mul hdHy (by fun_prop),
          deriv_fn_pow 2 hduy, deriv_fn_const_mul (g / 2) (by fun_prop), deriv_fn_pow 2 hdHy,
          deriv_fn_const_mul (χ * ε) hg₂_dy, ← partialX_apply H, ← partialX_apply uε,
          ← partialX_apply (g₂ ε), hH_px, partialX_const_mul ε (diffAt_snd (hdv (t, x)))]
        dsimp only [uε]; ring
      change partialT (fun s y ↦ H s y * uε s y) t x +
        partialX (fun s y ↦ H s y * (uε s y) ^ 2 + g * (H s y) ^ 2 / 2 -
          χ * materialDeriv1D uε (materialDeriv1D uε (invDepth H)) s y) t x = ε * K ε
      rw [hpt_mom, hpx_mom]; dsimp only [K, H]; ring
    have hK_cont : ContinuousAt K 0 :=
      (((continuousAt_const.sub (continuousAt_const.mul hg₂x_cont)).add
        (continuousAt_id.mul continuousAt_const)).add
        ((continuousAt_id.pow 2).mul continuousAt_const))
    rw [hev.deriv_eq, deriv_mul_at_zero hK_cont]
    have hg₁0 : g₁ 0 = fun s y ↦ (-h₀⁻¹ ^ 2) * partialT η s y := by ext s y; dsimp only [g₁]; ring
    have hg₂0 : g₂ 0 = fun s y ↦ (-h₀⁻¹ ^ 2) * partialT (partialT η) s y := by
      ext s y; dsimp only [g₂]
      rw [hg₁0, partialT_const_mul (-h₀⁻¹ ^ 2) (diffAt_fst (hdη_t (s, y)))]; ring
    have hg₂0_x : partialX (g₂ 0) t x = (-h₀⁻¹ ^ 2) * partialX (partialT (partialT η)) t x := by
      rw [hg₂0, partialX_const_mul (-h₀⁻¹ ^ 2) (diffAt_snd (hdη_tt (t, x)))]
    dsimp only [K]; rw [hg₂0_x]; have hne0 : h₀ ≠ 0 := hh₀.ne'; field_simp [hne0]; ring
  have hη_ttx_of_mass : (∀ s y, partialT η s y + h₀ * partialX v s y = 0) →
      ∀ t x, partialX (partialT (partialT η)) t x =
        -h₀ * partialT (partialX (partialX v)) t x := by
    intro hm1 t x
    have hη_t_eq : partialT η = fun s y ↦ -h₀ * partialX v s y := funext fun s ↦ funext fun y ↦
      by linarith [hm1 s y]
    have hv_x := contDiff_partialX (n := 2) hv
    have hdv_x := hv_x.differentiable (by simp)
    have hdv_xt := (contDiff_partialT (n := 1) hv_x).differentiable (by simp)
    have hη_tt : partialT (partialT η) = fun s y ↦ -h₀ * partialT (partialX v) s y := by
      ext s y; rw [hη_t_eq, partialT_const_mul (-h₀) (diffAt_fst (hdv_x (s, y)))]
    rw [hη_tt, partialX_const_mul (-h₀) (diffAt_snd (hdv_xt (t, x))),
      partialT_partialX_comm hv_x t x]
  rw [isLinearizedGGNSolution_iff]
  refine ⟨fun ⟨hmass0, hmom0⟩ ↦ ?_, fun ⟨hm1, hm2⟩ ↦
    ⟨fun t x ↦ by rw [hmass_deriv t x]; exact hm1 t x, fun t x ↦ by
      rw [hmom_deriv t x, hη_ttx_of_mass hm1 t x]; linear_combination h₀ * hm2 t x⟩⟩
  have hm1 : ∀ t x, partialT η t x + h₀ * partialX v t x = 0 := fun t x ↦
    by rw [← hmass_deriv t x]; exact hmass0 t x
  refine ⟨hm1, fun t x ↦ mul_left_cancel₀ hh₀.ne' ?_⟩
  have hm2 := hmom0 t x; rw [hmom_deriv t x, hη_ttx_of_mass hm1 t x] at hm2
  linear_combination hm2

/-- Harmonic plane-wave profile $A \cos(k x - \omega t)$. -/
noncomputable def planeWaveField (A k ω : ℝ) (t x : ℝ) : ℝ := A * Real.cos (k * x - ω * t)

theorem planeWaveField_def (A k ω : ℝ) :
    planeWaveField A k ω = fun t x ↦ A * Real.cos (k * x - ω * t) := by rfl

@[simp] theorem planeWaveField_apply (A k ω : ℝ) (t x : ℝ) :
    planeWaveField A k ω t x = A * Real.cos (k * x - ω * t) := by rfl

private lemma partialT_planeWaveField (A k ω t x : ℝ) :
    partialT (planeWaveField A k ω) t x = A * ω * Real.sin (k * x - ω * t) := by
  have heq : (fun s ↦ planeWaveField A k ω s x) = fun s ↦ A * Real.cos (k * x - ω * s) := rfl
  rw [partialT_apply, heq, deriv_fn_const_mul A (by fun_prop), deriv_cos (by fun_prop),
    deriv_fn_sub (by fun_prop) (by fun_prop), deriv_const, deriv_fn_const_mul ω (by fun_prop),
    deriv_id'']; ring

private lemma partialX_planeWaveField (A k ω t x : ℝ) :
    partialX (planeWaveField A k ω) t x = -A * k * Real.sin (k * x - ω * t) := by
  have heq : (fun y ↦ planeWaveField A k ω t y) = fun y ↦ A * Real.cos (k * y - ω * t) := rfl
  rw [partialX_apply, heq, deriv_fn_const_mul A (by fun_prop), deriv_cos (by fun_prop),
    deriv_fn_sub (by fun_prop) (by fun_prop), deriv_const, deriv_fn_const_mul k (by fun_prop),
    deriv_id'']; ring

private lemma partialT_partialX_partialX_planeWaveField (A k ω t x : ℝ) :
    partialT (partialX (partialX (planeWaveField A k ω))) t x =
      -A * k ^ 2 * ω * Real.sin (k * x - ω * t) := by
  have hxx : partialX (partialX (planeWaveField A k ω)) = planeWaveField (-A * k ^ 2) k ω := by
    ext s y
    have hpx1 : (fun z ↦ partialX (planeWaveField A k ω) s z) =
        fun z ↦ (-A * k) * Real.sin (k * z - ω * s) :=
      funext fun z ↦ partialX_planeWaveField A k ω s z
    rw [partialX_apply, hpx1, planeWaveField_apply, deriv_fn_const_mul (-A * k) (by fun_prop),
      deriv_sin (by fun_prop), deriv_fn_sub (by fun_prop) (by fun_prop), deriv_const,
      deriv_fn_const_mul k (by fun_prop), deriv_id'']; ring
  rw [hxx, partialT_planeWaveField]

/-- Harmonic dispersion relation of the linearized geometrical Green-Naghdi system: for
non-trivial plane waves $(\eta, u) = (A \cos(k x - \omega t), B \cos(k x - \omega t))$ with
$k \neq 0$, `IsLinearizedGGNSolution` holds if and only if $\omega A = h_0 k B$ and
$\omega^2 = \frac{k^2 (g h_0)}{1 + (\chi / h_0^2) k^2}$. -/
theorem isLinearizedGGNSolution_planeWave_iff {g χ h₀ k ω A B : ℝ}
    (hh₀ : 0 < h₀) (hχ : 0 ≤ χ) (hk : k ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0) :
    IsLinearizedGGNSolution g χ h₀ (planeWaveField A k ω) (planeWaveField B k ω) ↔
      ω * A = h₀ * k * B ∧ ω ^ 2 = k ^ 2 * (g * h₀) / (1 + (χ / h₀ ^ 2) * k ^ 2) := by
  have hD_pos : 0 < 1 + (χ / h₀ ^ 2) * k ^ 2 := by
    have : 0 ≤ (χ / h₀ ^ 2) * k ^ 2 := by positivity
    linarith
  have hD_ne : 1 + (χ / h₀ ^ 2) * k ^ 2 ≠ 0 := hD_pos.ne'
  rw [isLinearizedGGNSolution_iff]
  constructor
  · rintro ⟨hmass, hmom⟩
    have hm1 := hmass 0 (Real.pi / (2 * k)); have hm2 := hmom 0 (Real.pi / (2 * k))
    rw [partialT_planeWaveField, partialX_planeWaveField] at hm1
    rw [partialT_planeWaveField, partialX_planeWaveField,
      partialT_partialX_partialX_planeWaveField] at hm2
    have harg : k * (Real.pi / (2 * k)) - ω * 0 = Real.pi / 2 := by field_simp [hk]; ring
    rw [harg, Real.sin_pi_div_two] at hm1 hm2
    have heq1 : ω * A = h₀ * k * B := by linarith
    have heq2 : B * ω * (1 + (χ / h₀ ^ 2) * k ^ 2) = g * k * A := by linear_combination hm2
    have hA_ne : A ≠ 0 := fun hA0 ↦ by
      rw [hA0, mul_zero] at heq1
      exact hAB.elim (fun h ↦ h hA0)
        (fun h ↦ h ((mul_eq_zero.mp heq1.symm).resolve_left (mul_ne_zero hh₀.ne' hk)))
    refine ⟨heq1, (eq_div_iff hD_ne).mpr (mul_left_cancel₀ hA_ne ?_)⟩
    linear_combination (ω * (1 + (χ / h₀ ^ 2) * k ^ 2)) * heq1 + h₀ * k * heq2
  · rintro ⟨heq1, hdisp⟩
    have hdisp' : ω ^ 2 * (1 + (χ / h₀ ^ 2) * k ^ 2) = k ^ 2 * (g * h₀) :=
      (eq_div_iff hD_ne).mp hdisp
    have heq2 : B * ω * (1 + (χ / h₀ ^ 2) * k ^ 2) = g * k * A :=
      mul_left_cancel₀ (mul_ne_zero hh₀.ne' hk)
        (by linear_combination -ω * (1 + (χ / h₀ ^ 2) * k ^ 2) * heq1 + A * hdisp')
    refine ⟨fun t x ↦ ?_, fun t x ↦ ?_⟩
    · rw [partialT_planeWaveField, partialX_planeWaveField]
      linear_combination Real.sin (k * x - ω * t) * heq1
    · rw [partialT_planeWaveField, partialX_planeWaveField,
        partialT_partialX_partialX_planeWaveField]
      linear_combination Real.sin (k * x - ω * t) * heq2

/-- Squared linear phase speed $c_p^2(k) = \frac{g h_0}{1 + (\chi / h_0^2) k^2}$ of the simplified
geometrical Green-Naghdi model. -/
noncomputable def ggnPhaseSpeedSq (g χ h₀ k : ℝ) : ℝ := g * h₀ / (1 + (χ / h₀ ^ 2) * k ^ 2)

theorem ggnPhaseSpeedSq_def (g χ h₀ : ℝ) :
    ggnPhaseSpeedSq g χ h₀ = fun k ↦ g * h₀ / (1 + (χ / h₀ ^ 2) * k ^ 2) := by rfl

@[simp] theorem ggnPhaseSpeedSq_apply (g χ h₀ k : ℝ) :
    ggnPhaseSpeedSq g χ h₀ k = g * h₀ / (1 + (χ / h₀ ^ 2) * k ^ 2) := by rfl

/-- Long-wave hydrostatic limit $c_p^2(k) \to c_0^2 = g h_0$ as $k \to 0$, with
$c_0 = \sqrt{g h_0}$. -/
theorem ggnPhaseSpeedSq_tendsto_zero (g χ h₀ : ℝ) (hgh : 0 ≤ g * h₀) :
    ggnPhaseSpeedSq g χ h₀ 0 = (Real.sqrt (g * h₀)) ^ 2 ∧
      Tendsto (ggnPhaseSpeedSq g χ h₀) (nhds 0) (nhds (g * h₀)) := by
  refine ⟨by simp [ggnPhaseSpeedSq_apply, Real.sq_sqrt hgh], ?_⟩
  have hcont : ContinuousAt (fun k : ℝ ↦ g * h₀ / (1 + (χ / h₀ ^ 2) * k ^ 2)) 0 :=
    ContinuousAt.div continuousAt_const
      (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))) (by simp)
  simpa [ggnPhaseSpeedSq_def] using hcont.tendsto

/-- Sub-hydrostatic phase-speed bound $0 < c_p^2(k) < g h_0$ ($k \neq 0$) and strict antitone
decrease of $c_p^2(k)$ on $[0, \infty)$ for dispersive channels ($\chi > 0$). -/
theorem ggnPhaseSpeedSq_strictAntiOn {g χ h₀ : ℝ} (hg : 0 < g) (hχ : 0 < χ) (hh₀ : 0 < h₀) :
    (∀ k : ℝ, k ≠ 0 → 0 < ggnPhaseSpeedSq g χ h₀ k ∧ ggnPhaseSpeedSq g χ h₀ k < g * h₀) ∧
      StrictAntiOn (ggnPhaseSpeedSq g χ h₀) (Ici 0) := by
  refine ⟨fun k hk ↦ ?_, fun k₁ hk₁ k₂ _ hlt ↦ ?_⟩
  · have hterm : 0 < (χ / h₀ ^ 2) * k ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hk)
    rw [ggnPhaseSpeedSq_apply]; exact ⟨by positivity, div_lt_self (mul_pos hg hh₀) (by linarith)⟩
  · rw [ggnPhaseSpeedSq_apply, ggnPhaseSpeedSq_apply]
    have hsq : k₁ ^ 2 < k₂ ^ 2 := by nlinarith [mem_Ici.mp hk₁]
    have hcpos : 0 < χ / h₀ ^ 2 := by positivity
    have hden₁ : 0 < 1 + (χ / h₀ ^ 2) * k₁ ^ 2 := add_pos_of_pos_of_nonneg one_pos (by positivity)
    exact div_lt_div_of_pos_left (mul_pos hg hh₀) hden₁ (by nlinarith)

/-- Relative Froude number $\mathrm{Fr} := \frac{|u_2 - c_b|}{\sqrt{g h_1}}$ across a bore front
propagating at speed $c_b$ between upstream depth $h_1$ and downstream velocity $u_2$. -/
noncomputable def relativeFroude (g h₁ u₂ c_b : ℝ) : ℝ := |u₂ - c_b| / Real.sqrt (g * h₁)

theorem relativeFroude_def (g h₁ u₂ c_b : ℝ) :
    relativeFroude g h₁ u₂ c_b = |u₂ - c_b| / Real.sqrt (g * h₁) := by rfl

@[simp] theorem relativeFroude_apply (g h₁ u₂ c_b : ℝ) :
    relativeFroude g h₁ u₂ c_b = |u₂ - c_b| / Real.sqrt (g * h₁) := by rfl

/-- Non-dispersive shallow-water Rankine-Hugoniot jump relations across a bore moving at speed
$c_b$ between upstream state $(h_1, u_1)$ and downstream state $(h_2, u_2)$. -/
def IsShallowWaterRankineHugoniot (g h₁ u₁ h₂ u₂ c_b : ℝ) : Prop :=
  -c_b * (h₂ - h₁) + (h₂ * u₂ - h₁ * u₁) = 0 ∧
    -c_b * (h₂ * u₂ - h₁ * u₁) +
      (h₂ * u₂ ^ 2 + g * h₂ ^ 2 / 2 - (h₁ * u₁ ^ 2 + g * h₁ ^ 2 / 2)) = 0

@[simp] theorem isShallowWaterRankineHugoniot_iff (g h₁ u₁ h₂ u₂ c_b : ℝ) :
    IsShallowWaterRankineHugoniot g h₁ u₁ h₂ u₂ c_b ↔
      -c_b * (h₂ - h₁) + (h₂ * u₂ - h₁ * u₁) = 0 ∧
        -c_b * (h₂ * u₂ - h₁ * u₁) +
          (h₂ * u₂ ^ 2 + g * h₂ ^ 2 / 2 - (h₁ * u₁ ^ 2 + g * h₁ ^ 2 / 2)) = 0 := by rfl

/-- Across any shallow-water Rankine-Hugoniot bore with $0 < h_1 < h_2$ and $g > 0$, the squared
relative downstream speed satisfies $(u_2 - c_b)^2 = \frac{g h_1 (h_1 + h_2)}{2 h_2}
= \mathrm{Fr}^2 g h_1$ and is strictly subcritical with respect to downstream depth $h_2$:
$0 < (u_2 - c_b)^2 < g h_2$. -/
theorem rankineHugoniot_downstream_subcritical {g h₁ u₁ h₂ u₂ c_b : ℝ}
    (hg : 0 < g) (hh₁ : 0 < h₁) (hh₁₂ : h₁ < h₂)
    (hrh : IsShallowWaterRankineHugoniot g h₁ u₁ h₂ u₂ c_b) :
    (u₂ - c_b) ^ 2 = g * h₁ * (h₁ + h₂) / (2 * h₂) ∧
      (u₂ - c_b) ^ 2 = (relativeFroude g h₁ u₂ c_b) ^ 2 * (g * h₁) ∧
      0 < (u₂ - c_b) ^ 2 ∧ (u₂ - c_b) ^ 2 < g * h₂ := by
  rcases hrh with ⟨hmass, hmom⟩
  have hh₂ : 0 < h₂ := hh₁.trans hh₁₂; have hh₁_ne : h₁ ≠ 0 := hh₁.ne'
  have hu₁_rel : u₁ - c_b = (h₂ / h₁) * (u₂ - c_b) := mul_left_cancel₀ hh₁_ne
    (by calc h₁ * (u₁ - c_b) = h₂ * (u₂ - c_b) := by linarith
      _ = h₁ * ((h₂ / h₁) * (u₂ - c_b)) := by field_simp [hh₁_ne])
  have hmom_rel : h₂ * (u₂ - c_b) ^ 2 - h₁ * (u₁ - c_b) ^ 2 +
      g * (h₂ - h₁) * (h₁ + h₂) / 2 = 0 := by linear_combination hmom - c_b * hmass
  have hsq : (u₂ - c_b) ^ 2 = g * h₁ * (h₁ + h₂) / (2 * h₂) := by
    rw [hu₁_rel] at hmom_rel
    have hid : -(2 * h₁ * (h₂ * (u₂ - c_b) ^ 2 - h₁ * (h₂ / h₁ * (u₂ - c_b)) ^ 2 +
        g * (h₂ - h₁) * (h₁ + h₂) / 2)) =
        (h₂ - h₁) * (2 * h₂ * (u₂ - c_b) ^ 2 - g * h₁ * (h₁ + h₂)) := by field_simp [hh₁_ne]; ring
    rw [hmom_rel, mul_zero, neg_zero] at hid
    rw [eq_div_iff (mul_ne_zero two_ne_zero hh₂.ne')]
    linarith [(mul_eq_zero.mp hid.symm).resolve_left (sub_ne_zero.mpr hh₁₂.ne')]
  refine ⟨hsq, ?_, by rw [hsq]; positivity, ?_⟩
  · rw [relativeFroude_apply, div_pow, sq_abs, Real.sq_sqrt (mul_pos hg hh₁).le,
      div_mul_cancel₀ _ (mul_pos hg hh₁).ne']
  · rw [hsq, div_lt_iff₀ (by positivity)]
    have : h₁ * (h₁ + h₂) < 2 * h₂ ^ 2 := by nlinarith
    nlinarith

/-- Lemoine bore-wavelength matching theorem: across any shallow-water Rankine-Hugoniot bore with
$0 < h_1 < h_2$, $g > 0$, and $\chi > 0$, there exists a unique positive wavenumber $k > 0$
equating the simplified gGN phase speed on the downstream state $h_2$ to the relative bore speed
$|u_2 - c_b|$. -/
theorem lemoine_unique_bore_wavenumber {g χ h₁ u₁ h₂ u₂ c_b : ℝ}
    (hg : 0 < g) (hχ : 0 < χ) (hh₁ : 0 < h₁) (hh₁₂ : h₁ < h₂)
    (hrh : IsShallowWaterRankineHugoniot g h₁ u₁ h₂ u₂ c_b) :
    ∃! k : ℝ, 0 < k ∧ ggnPhaseSpeedSq g χ h₂ k = (u₂ - c_b) ^ 2 := by
  obtain ⟨_, _, hrel_pos, hrel_sub⟩ := rankineHugoniot_downstream_subcritical hg hh₁ hh₁₂ hrh
  have hh₂ : 0 < h₂ := hh₁.trans hh₁₂
  generalize (u₂ - c_b) ^ 2 = s at hrel_pos hrel_sub ⊢
  set R : ℝ := (h₂ ^ 2 / χ) * (g * h₂ / s - 1)
  have hR_pos : 0 < R :=
    mul_pos (by positivity) (sub_pos.mpr ((one_lt_div hrel_pos).mpr hrel_sub))
  have hχ_ne := hχ.ne'; have hh₂_ne := hh₂.ne'; have hs_ne := hrel_pos.ne'
  refine ⟨Real.sqrt R, ⟨Real.sqrt_pos.mpr hR_pos, ?_⟩, fun k ⟨hk_pos, hk_eq⟩ ↦ ?_⟩
  · rw [ggnPhaseSpeedSq_apply, Real.sq_sqrt hR_pos.le]
    dsimp only [R]; field_simp [hχ_ne, hh₂_ne, hs_ne]; ring
  · rw [ggnPhaseSpeedSq_apply] at hk_eq
    have hden_pos : 0 < 1 + (χ / h₂ ^ 2) * k ^ 2 :=
      add_pos_of_pos_of_nonneg one_pos (by positivity)
    have h1 : g * h₂ = s * (1 + (χ / h₂ ^ 2) * k ^ 2) := (div_eq_iff hden_pos.ne').mp hk_eq
    have hterm : (χ / h₂ ^ 2) * k ^ 2 = g * h₂ / s - 1 := by
      rw [eq_sub_iff_add_eq, eq_div_iff hs_ne]; linear_combination h1.symm
    have hk_sq : k ^ 2 = R := by
      dsimp only [R]; rw [← hterm]; field_simp [hχ_ne, hh₂_ne]
    rw [← Real.sqrt_sq hk_pos.le, hk_sq]

end Papers.arxiv_2408_08625
