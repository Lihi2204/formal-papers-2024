module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghafouri, George Biros, "Inverse
   Problem Regularization for 3D Multi-Species Tumor Growth Models", arXiv:2408.13903 (v1),
   https://arxiv.org/abs/2408.13903v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# Periodic Spatial Box Calculus and Spacetime Integration by Parts

Formalizes the `[0, 2π]^d` periodic spatial domain `omegaBox d` (`d = 1` for 1D and `d = 3`
for 3D), the `2π`-periodicity predicate `IsPeriodicBox`, the inhomogeneous isotropic diffusion
operator `diffOp k u = div(k ∇ u)` (`eq:diff`), periodic spatial divergence cancellation and
integration by parts, symmetry of `diffOp`, time integration by parts on `[0, 1]`, and spacetime
Fubini commutation.

## Main declarations

* `omegaBox`, `IsPeriodicBox`, `diffOp`: the periodic spatial box `[0, 2π]^d`, coordinate-wise
  `2π`-periodicity, and the diffusion operator `div(k ∇ u)`.
* `integral_spatialDiv_periodic`, `integral_spatialDiv_smul_periodic`: periodic divergence
  theorem and spatial integration by parts on `[0, 2π]^d`.
* `integral_mul_diffOp_eq`, `integral_mul_diffOp_symm`, `integral_diffOp_eq_zero`,
  `integral_mul_diffOp_variation`: self-adjointness, zero spatial mean, and `w`-variation IBP
  for `diffOp`.
* `intervalIntegral_mul_deriv_unit`, `integral_interval_set_swap`: time integration by parts on
  `[0, 1]` and spacetime Fubini commutation.

## Source correspondence

* `methods.tex` (Eq. (4) `eq:diff`, Table 1 `tab:notation`, Eq. (1) `eq:forward_problem`,
  Eq. (16) `eq:forward_problem_1D`, Eq. (21) `eq:adjoint_equations_1D`).

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_13903

open Filter InnerProductSpace MeasureTheory Set PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

/-! ### Periodic Spatial Box `[0, 2π]^d` -/

/-- Upper corner `(2π, …, 2π)` of the periodic spatial box `[0, 2π]^d`. -/
def omegaUpper (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 2 * Real.pi

@[simp]
lemma omegaUpper_apply (d : ℕ) (i : Fin d) : omegaUpper d i = 2 * Real.pi := rfl

/-- Periodic spatial domain `Ω = [0, 2π]^d` (`d = 1` or `d = 3`, `tab:notation`). -/
def omegaBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  euclideanBox 0 (omegaUpper d)

theorem omegaBox_def (d : ℕ) : omegaBox d = euclideanBox 0 (omegaUpper d) := rfl

@[simp, grind =]
lemma mem_omegaBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ omegaBox d ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 2 * Real.pi := Iff.rfl

lemma isClosed_omegaBox (d : ℕ) : IsClosed (omegaBox d) :=
  isClosed_euclideanBox 0 (omegaUpper d)

lemma isCompact_omegaBox (d : ℕ) : IsCompact (omegaBox d) :=
  isCompact_euclideanBox 0 (omegaUpper d)

lemma measurableSet_omegaBox (d : ℕ) : MeasurableSet (omegaBox d) :=
  (isClosed_omegaBox d).measurableSet

lemma omegaBox_zero_le (d : ℕ) (i : Fin d) : (0 : EuclideanSpace ℝ (Fin d)) i ≤ omegaUpper d i := by
  simp [Real.pi_pos.le]

lemma omegaBox_zero_lt (d : ℕ) (i : Fin d) : (0 : EuclideanSpace ℝ (Fin d)) i < omegaUpper d i := by
  simp [Real.pi_pos]

lemma volume_real_omegaBox_pos (d : ℕ) : 0 < volume.real (omegaBox d) :=
  volume_real_euclideanBox_pos (omegaBox_zero_lt d)

lemma volume_omegaBox_ne_top (d : ℕ) : volume (omegaBox d) ≠ ⊤ :=
  (isCompact_omegaBox d).measure_lt_top.ne

/-! ### `2π`-Periodicity and Inhomogeneous Diffusion Operator -/

/-- Coordinate-wise `2π`-periodicity on `EuclideanSpace ℝ (Fin d)`. -/
def IsPeriodicBox {F : Type*} (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
    u (x + (2 * Real.pi) • EuclideanSpace.single i 1) = u x

theorem isPeriodicBox_def {F : Type*} (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → F) :
    IsPeriodicBox d u ↔
      ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        u (x + (2 * Real.pi) • EuclideanSpace.single i 1) = u x := Iff.rfl

namespace IsPeriodicBox

variable {d : ℕ}

lemma const {F : Type*} (c : F) : IsPeriodicBox d (fun _ ↦ c) := fun _ _ ↦ rfl

lemma add {F : Type*} [Add F] {u v : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsPeriodicBox d u) (hv : IsPeriodicBox d v) :
    IsPeriodicBox d (fun x ↦ u x + v x) := fun i x ↦ by
  dsimp only; rw [hu i x, hv i x]

lemma sub {F : Type*} [Sub F] {u v : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsPeriodicBox d u) (hv : IsPeriodicBox d v) :
    IsPeriodicBox d (fun x ↦ u x - v x) := fun i x ↦ by
  dsimp only; rw [hu i x, hv i x]

lemma neg {F : Type*} [Neg F] {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsPeriodicBox d u) : IsPeriodicBox d (fun x ↦ -u x) := fun i x ↦ by
  dsimp only; rw [hu i x]

lemma mul {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPeriodicBox d u) (hv : IsPeriodicBox d v) :
    IsPeriodicBox d (fun x ↦ u x * v x) := fun i x ↦ by
  dsimp only; rw [hu i x, hv i x]

lemma smul {F : Type*} [SMul ℝ F] {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → F}
    (hφ : IsPeriodicBox d φ) (hu : IsPeriodicBox d u) :
    IsPeriodicBox d (fun x ↦ φ x • u x) := fun i x ↦ by
  dsimp only; rw [hφ i x, hu i x]

lemma comp {F G : Type*} {u : EuclideanSpace ℝ (Fin d) → F}
    (g : F → G) (hu : IsPeriodicBox d u) :
    IsPeriodicBox d (fun x ↦ g (u x)) := fun i x ↦ by
  dsimp only; rw [hu i x]

lemma partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsPeriodicBox d u) (j : Fin d) :
    IsPeriodicBox d (PaperLib.Analysis.PDE.partialDeriv j u) := by
  intro i x
  let c : EuclideanSpace ℝ (Fin d) := (2 * Real.pi) • EuclideanSpace.single i 1
  have htrans : (fun y ↦ u (y + c)) = u := funext fun y ↦ hu i y
  have hf : fderiv ℝ (fun y ↦ u (y + c)) x = fderiv ℝ u (x + c) :=
    fderiv_comp_add_right c
  rw [partialDeriv_apply, partialDeriv_apply, ← hf, htrans]

lemma spatialGrad {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsPeriodicBox d u) :
    IsPeriodicBox d (PaperLib.Analysis.PDE.spatialGrad u) := fun i x ↦ by
  ext j
  simp only [spatialGrad_apply]
  exact hu.partialDeriv j i x

lemma spatialDiv {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsPeriodicBox d u) :
    IsPeriodicBox d (PaperLib.Analysis.PDE.spatialDiv u) := fun i x ↦ by
  simp only [spatialDiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : IsPeriodicBox d (fun y ↦ u y j) := hu.comp (fun v ↦ v j)
  exact hj.partialDeriv j i x

end IsPeriodicBox

/-- Inhomogeneous isotropic diffusion operator `D u = div(k ∇ u)` (`eq:diff`). -/
def diffOp {d : ℕ} (k u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  spatialDiv (fun y ↦ k y • spatialGrad u y) x

theorem diffOp_def {d : ℕ} (k u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diffOp k u x = spatialDiv (fun y ↦ k y • spatialGrad u y) x := rfl

lemma isPeriodicBox_diffOp {d : ℕ} {k u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : IsPeriodicBox d k) (hu : IsPeriodicBox d u) :
    IsPeriodicBox d (diffOp k u) :=
  (hk.smul hu.spatialGrad).spatialDiv

lemma contDiff_spatialGrad {d : ℕ} {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (spatialGrad f) := by
  have hEq : spatialGrad f =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
        fderiv ℝ f := funext fun y ↦ spatialGrad_eq_gradient f y
  rw [hEq]
  exact ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.contDiff).comp (hf.fderiv_right hm)

lemma contDiff_spatialDiv {d : ℕ} {n m : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ n u) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (spatialDiv u) := by
  have hEq : spatialDiv u = fun x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x := rfl
  rw [hEq]
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu).partialDeriv hm i

lemma continuous_diffOp {d : ℕ} {k u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : ContDiff ℝ 1 k) (hu : ContDiff ℝ 2 u) :
    Continuous (diffOp k u) := by
  have hgrad : ContDiff ℝ 1 (spatialGrad u) := contDiff_spatialGrad hu (by norm_num)
  have hflux : ContDiff ℝ 1 (fun y ↦ k y • spatialGrad u y) := hk.smul hgrad
  exact (contDiff_spatialDiv hflux (m := 0) (by norm_num)).continuous

/-! ### Periodic Divergence Theorem and Spatial Integration by Parts -/

/-- On a `2π`-periodic box `Ω = [0, 2π]^d`, the integral of `spatialDiv u` vanishes for any
`C¹` `2π`-periodic vector field `u`. -/
theorem integral_spatialDiv_periodic {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_cd : ContDiff ℝ 1 u) (hu_per : IsPeriodicBox d u) :
    ∫ x in omegaBox d, spatialDiv u x = 0 := by
  cases d with
  | zero => simp [spatialDiv_apply]
  | succ n =>
    let a : EuclideanSpace ℝ (Fin (n + 1)) := 0
    let b : EuclideanSpace ℝ (Fin (n + 1)) := omegaUpper (n + 1)
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    have hab : ∀ i, eL a i ≤ eL b i := omegaBox_zero_le (n + 1)
    have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    have hbox_eq : eL ⁻¹' Set.Icc (eL a) (eL b) = omegaBox (n + 1) := by
      ext x
      simp only [mem_preimage, mem_Icc, Pi.le_def, mem_omegaBox_iff, forall_and]
      rfl
    let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i y ↦ u (eL.symm y) i
    let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun i y ↦ fderiv ℝ (fun z ↦ u z i) (eL.symm y) ∘L eL.symm.toContinuousLinearMap
    have hvol_eq : ∫ x in omegaBox (n + 1), spatialDiv u x =
        ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) := by
      rw [← he_vol.setIntegral_preimage_emb he_emb, hbox_eq]
      refine setIntegral_congr_fun (measurableSet_omegaBox (n + 1)) fun x _ ↦ ?_
      rw [spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    rw [hvol_eq]
    have hdiv_cd : ContDiff ℝ 0 (spatialDiv u) := contDiff_spatialDiv hu_cd (m := 0) (by norm_num)
    have hdiv_int : IntegrableOn (spatialDiv u) (omegaBox (n + 1)) volume :=
      hdiv_cd.continuous.continuousOn.integrableOn_compact (isCompact_omegaBox (n + 1))
    have hdiv_eq : ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) =
        ∑ i : Fin (n + 1),
          ((∫ y in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
              f i (i.insertNth (eL b i) y)) -
            ∫ y in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
              f i (i.insertNth (eL a i) y)) := by
      refine integral_divergence_of_hasFDerivAt_off_countable' (eL a) (eL b) hab f f' ∅
        countable_empty ?_ ?_ ?_
      · exact fun i ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            (hu_cd.continuous.comp eL.symm.continuous)).continuousOn
      · intro y _ i
        have hdi : DifferentiableAt ℝ (fun z ↦ u z i) (eL.symm y) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (eL.symm y)
            ((hu_cd.differentiable one_ne_zero) (eL.symm y)))
        exact hdi.hasFDerivAt.comp y eL.symm.hasFDerivAt
      · rw [← he_vol.integrableOn_comp_preimage he_emb, hbox_eq]
        refine hdiv_int.congr_fun (fun x _ ↦ ?_) (measurableSet_omegaBox (n + 1))
        rw [spatialDiv_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    rw [hdiv_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hface : ∀ y : Fin n → ℝ,
        f i (i.insertNth (eL b i) y) = f i (i.insertNth (eL a i) y) := fun y ↦ by
      have hshift : eL.symm (i.insertNth (eL b i) y) =
          eL.symm (i.insertNth (eL a i) y) + (2 * Real.pi) • EuclideanSpace.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji
          change j.insertNth (α := fun _ ↦ ℝ) (eL b j) y j =
            j.insertNth (α := fun _ ↦ ℝ) (eL a j) y j +
              (2 * Real.pi) * Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) j
          rw [Fin.insertNth_apply_same (α := fun _ ↦ ℝ),
            Fin.insertNth_apply_same (α := fun _ ↦ ℝ), Pi.single_eq_same]
          change 2 * Real.pi = 0 + 2 * Real.pi * 1
          ring
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          change i.insertNth (α := fun _ ↦ ℝ) (eL b i) y (i.succAbove k) =
            i.insertNth (α := fun _ ↦ ℝ) (eL a i) y (i.succAbove k) +
              (2 * Real.pi) * Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) (i.succAbove k)
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
            Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ), Pi.single_eq_of_ne hji]
          ring
      simp only [f, hshift, hu_per i]
    simp_rw [hface]
    exact sub_self _

/-- Spatial integration by parts on the periodic box `Ω = [0, 2π]^d`:
`∫_Ω φ div(u) = - ∫_Ω ⟪∇ φ, u⟫`. -/
theorem integral_spatialDiv_smul_periodic {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_cd : ContDiff ℝ 1 φ) (hu_cd : ContDiff ℝ 1 u)
    (hφ_per : IsPeriodicBox d φ) (hu_per : IsPeriodicBox d u) :
    ∫ x in omegaBox d, φ x * spatialDiv u x =
      -∫ x in omegaBox d, ⟪spatialGrad φ x, u x⟫_ℝ := by
  have hprod_div := integral_spatialDiv_periodic (hφ_cd.smul hu_cd) (hφ_per.smul hu_per)
  change ∫ x in omegaBox d, spatialDiv (fun y ↦ φ y • u y) x = 0 at hprod_div
  have hcongr : ∫ x in omegaBox d, spatialDiv (fun y ↦ φ y • u y) x =
      ∫ x in omegaBox d, (⟪spatialGrad φ x, u x⟫_ℝ + φ x * spatialDiv u x) := by
    refine setIntegral_congr_fun (measurableSet_omegaBox d) fun x _ ↦ ?_
    exact spatialDiv_smul ((hφ_cd.differentiable one_ne_zero) x)
      ((hu_cd.differentiable one_ne_zero) x)
  have hgrad_cd : ContDiff ℝ 0 (spatialGrad φ) := contDiff_spatialGrad hφ_cd (by norm_num)
  have hint1 : IntegrableOn (fun x ↦ ⟪spatialGrad φ x, u x⟫_ℝ) (omegaBox d) volume :=
    (hgrad_cd.continuous.inner hu_cd.continuous).continuousOn.integrableOn_compact
      (isCompact_omegaBox d)
  have hdiv_cd : ContDiff ℝ 0 (spatialDiv u) := contDiff_spatialDiv hu_cd (m := 0) (by norm_num)
  have hint2 : IntegrableOn (fun x ↦ φ x * spatialDiv u x) (omegaBox d) volume :=
    (hφ_cd.continuous.mul hdiv_cd.continuous).continuousOn.integrableOn_compact
      (isCompact_omegaBox d)
  rw [hcongr, integral_add hint1 hint2] at hprod_div
  linarith

/-- Variational form of the periodic diffusion operator `D u = div(k ∇ u)`:
`∫_Ω φ (D u) = - ∫_Ω k ⟪∇ φ, ∇ u⟫`. -/
theorem integral_mul_diffOp_eq {d : ℕ}
    {φ k u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cd : ContDiff ℝ 1 φ) (hk_cd : ContDiff ℝ 1 k) (hu_cd : ContDiff ℝ 2 u)
    (hφ_per : IsPeriodicBox d φ) (hk_per : IsPeriodicBox d k) (hu_per : IsPeriodicBox d u) :
    ∫ x in omegaBox d, φ x * diffOp k u x =
      -∫ x in omegaBox d, k x * ⟪spatialGrad φ x, spatialGrad u x⟫_ℝ := by
  have hgrad_u : ContDiff ℝ 1 (spatialGrad u) := contDiff_spatialGrad hu_cd (by norm_num)
  have hflux_cd : ContDiff ℝ 1 (fun y ↦ k y • spatialGrad u y) := hk_cd.smul hgrad_u
  have hflux_per : IsPeriodicBox d (fun y ↦ k y • spatialGrad u y) := hk_per.smul hu_per.spatialGrad
  rw [show (fun x ↦ φ x * diffOp k u x) =
      fun x ↦ φ x * spatialDiv (fun y ↦ k y • spatialGrad u y) x from rfl,
    integral_spatialDiv_smul_periodic hφ_cd hflux_cd hφ_per hflux_per]
  congr 1
  refine setIntegral_congr_fun (measurableSet_omegaBox d) fun x _ ↦ ?_
  rw [real_inner_smul_right]

/-- Self-adjointness of `D u = div(k ∇ u)` on the periodic box `Ω = [0, 2π]^d`:
`∫_Ω φ (D u) = ∫_Ω u (D φ)`. -/
theorem integral_mul_diffOp_symm {d : ℕ}
    {φ k u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cd : ContDiff ℝ 2 φ) (hk_cd : ContDiff ℝ 1 k) (hu_cd : ContDiff ℝ 2 u)
    (hφ_per : IsPeriodicBox d φ) (hk_per : IsPeriodicBox d k) (hu_per : IsPeriodicBox d u) :
    ∫ x in omegaBox d, φ x * diffOp k u x =
      ∫ x in omegaBox d, u x * diffOp k φ x := by
  rw [integral_mul_diffOp_eq (hφ_cd.of_le (by norm_num)) hk_cd hu_cd hφ_per hk_per hu_per,
    integral_mul_diffOp_eq (hu_cd.of_le (by norm_num)) hk_cd hφ_cd hu_per hk_per hφ_per]
  congr 1
  refine setIntegral_congr_fun (measurableSet_omegaBox d) fun x _ ↦ ?_
  rw [real_inner_comm]

/-- Conservation of integral for the periodic diffusion operator: `∫_Ω D u = 0`. -/
theorem integral_diffOp_eq_zero {d : ℕ}
    {k u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_cd : ContDiff ℝ 1 k) (hu_cd : ContDiff ℝ 2 u)
    (hk_per : IsPeriodicBox d k) (hu_per : IsPeriodicBox d u) :
    ∫ x in omegaBox d, diffOp k u x = 0 := by
  have h1 : (fun x ↦ diffOp k u x) = fun x ↦ (1 : ℝ) * diffOp k u x := by
    ext x; simp
  rw [h1, integral_mul_diffOp_eq contDiff_const hk_cd hu_cd (IsPeriodicBox.const 1) hk_per hu_per]
  have hgrad0 : ∀ x, spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x = 0 := by
    intro x; ext j; simp [spatialGrad_apply]
  simp [hgrad0]

/-- Integration by parts for the `w`-variation of `div(κ w ∇ i)`:
`∫_Ω ψ div(κ δw ∇ i) = - ∫_Ω δw (κ ⟪∇ ψ, ∇ i⟫)`. -/
theorem integral_mul_diffOp_variation {d : ℕ} (κ : ℝ)
    {ψ δw i : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hδw_cd : ContDiff ℝ 1 δw) (hi_cd : ContDiff ℝ 2 i)
    (hψ_per : IsPeriodicBox d ψ) (hδw_per : IsPeriodicBox d δw) (hi_per : IsPeriodicBox d i) :
    ∫ x in omegaBox d, ψ x * diffOp (fun y ↦ κ * δw y) i x =
      -∫ x in omegaBox d, δw x * (κ * ⟪spatialGrad ψ x, spatialGrad i x⟫_ℝ) := by
  have hk_cd : ContDiff ℝ 1 (fun y ↦ κ * δw y) := contDiff_const.mul hδw_cd
  have hk_per : IsPeriodicBox d (fun y ↦ κ * δw y) := hδw_per.comp (κ * ·)
  rw [integral_mul_diffOp_eq hψ_cd hk_cd hi_cd hψ_per hk_per hi_per]
  congr 1
  refine setIntegral_congr_fun (measurableSet_omegaBox d) fun x _ ↦ ?_
  ring

/-! ### Time Integration by Parts on `[0, 1]` and Spacetime Fubini -/

/-- Time integration by parts on `[0, 1]`:
`∫_0^1 a(t) u'(t) dt = a(1) u(1) - a(0) u(0) - ∫_0^1 a'(t) u(t) dt`. -/
theorem intervalIntegral_mul_deriv_unit {a a' u u' : ℝ → ℝ}
    (ha : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt a (a' t) t)
    (hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t)
    (ha' : IntervalIntegrable a' volume 0 1)
    (hu' : IntervalIntegrable u' volume 0 1) :
    ∫ t in (0 : ℝ)..1, a t * u' t =
      a 1 * u 1 - a 0 * u 0 - ∫ t in (0 : ℝ)..1, a' t * u t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul ha hu ha' hu'
  linarith

/-- Spacetime Fubini commutation between `t ∈ [0, 1]` and `x ∈ [0, 2π]^d`. -/
theorem integral_interval_set_swap {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox d)) :
    ∫ t in (0 : ℝ)..1, ∫ x in omegaBox d, F t x =
      ∫ x in omegaBox d, ∫ t in (0 : ℝ)..1, F t x := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hIoc_eq : ∀ g : ℝ → ℝ, ∫ t in (0 : ℝ)..1, g t = ∫ t in Set.Ioc (0 : ℝ) 1, g t := fun g ↦
    intervalIntegral.integral_of_le h01
  simp_rw [hIoc_eq]
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox d) :=
    isCompact_Icc.prod (isCompact_omegaBox d)
  have hint_Icc : IntegrableOn (Function.uncurry F)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox d) (volume.prod volume) :=
    hF.integrableOn_compact hcomp
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (omegaBox d))) := by
    rw [Measure.prod_restrict]
    exact (hint_Icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self subset_rfl)).integrable
  exact MeasureTheory.integral_integral_swap hint

end

end Papers.arxiv_2408_13903
