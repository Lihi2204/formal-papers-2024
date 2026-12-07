module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Wiegmann, "Multivalued
   Wess-Zumino-Novikov Functional and Chiral Anomaly in Hydrodynamics", arXiv:2403.19909 (v4),
   https://arxiv.org/abs/2403.19909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19909.Defs
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Manifold.Volume
public import TauCeti.Geometry.Symplectic.Darboux.Basic
public import TauCeti.Geometry.Contact.Basic
public import TauCeti.Geometry.Contact.Volume
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare

import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.Geometry.Symplectic.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fluid Phase Space, Contact Structure, and WZN Action (`arXiv:2403.19909v4`)

Under standard Lean axioms, this module formalizes Sections 7–10 of `arXiv:2403.19909v4`:
- **Symplectic vorticity & Darboux–Clebsch**: `Ω ∧ Ω ≠ 0`, local Darboux canonical
  form `Ω = dα ∧ dβ + dη ∧ dS`, Clebsch potential `π = dΘ + α dβ + η dS`, and `curl4_clebsch`.
- **Contact 5-manifold & Hopf–Novikov invariant (`[Footnote3]`, `\la{33}`, `\la{331}`)**:
  `π.IsContactForm ↔ ∀ x, (hopfNovikovForm π).1 x ≠ 0`, closedness in dimension `≤ 5`,
  coordinate equivalence `\la{33} = \la{331}`, gauge-shift invariance, and homotopy invariance.
- **Multivalued WZN 4-form `Φ`, action `Λ`, and Erratum 7**:
  repaired primitive `wznFourForm Θ Ω = Θ ∧ Ω ∧ Ω`, 5D cylinder reduction, `wznActionDensity`,
  counterexamples refuting `1/2` in `\label{38}` (`L659`) and `k/8` in `\label{37}` (`L669`),
  global gauge shift `L682`, `Θ`-variation `L689`, and `π`-variation `flowFieldWZN` (`L692`).
-/

public section

namespace Papers.arxiv_2403_19909

open PaperLib PaperLib.Dynamics MeasureTheory TauCeti
open scoped ContDiff Manifold

/-! ### Section 7: Symplectic Vorticity 2-Form and Darboux–Clebsch Theorem -/

section SymplecticDarbouxClebsch

private theorem wedgePow_two_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (φ : SmoothForm I M ℝ 2) :
    SmoothForm.wedgePow φ 2 = SmoothForm.wedge φ φ := by
  rw [SmoothForm.wedgePow_succ]; refine congrArg (SmoothForm.wedge · φ) (Subtype.ext ?_)
  ext x v; rw [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_succ]
  exact (ContinuousAlternatingMap.pairedWedge_apply_zero_left (ContinuousLinearMap.mul ℝ ℝ) _
    ((φ.1 x).wedgePow 0) (φ.1 x) v).trans (by
    rw [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply, one_mul]
    exact congrArg _ (funext fun _ ↦ congrArg v (Fin.ext rfl)))

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- On a 4-dimensional smooth manifold, `Ω` is fiberwise nondegenerate iff `Ω ∧ Ω ≠ 0`
(`main.tex:593`). -/
theorem isNondegenerate_iff_wedge_self_ne_zero (hdim : Module.finrank ℝ E = 4)
    (Ω : SmoothTwoForm I M) :
    Ω.IsNondegenerate ↔ ∀ x : M, (SmoothForm.wedge Ω Ω).1 x ≠ 0 := by
  rw [SmoothTwoForm.isNondegenerate_iff_volumeForm_apply_ne_zero (n := 2) (by omega)]
  refine forall_congr' fun x ↦ ?_
  rw [SmoothTwoForm.volumeForm_apply, ← SmoothForm.wedgePow_apply, wedgePow_two_eq,
    smul_ne_zero_iff]; norm_num

/-- **Symplectic vorticity top form**: on a 4-manifold, symplectic `Ω` satisfies `Ω ∧ Ω ≠ 0`
(`main.tex:593`). -/
theorem symplectic_vorticity_topForm_ne_zero (hdim : Module.finrank ℝ E = 4)
    {Ω : SmoothTwoForm I M} (hΩ : Ω.IsSymplectic) (x : M) :
    (SmoothForm.wedge Ω Ω).1 x ≠ 0 :=
  (isNondegenerate_iff_wedge_self_ne_zero hdim Ω).1 hΩ.isNondegenerate x

end

/-- Local Darboux canonical form (`main.tex:595-596`): on an open neighborhood `U` of `x₀` in a
4D space `E`, closed `C^∞` 2-form `Ω` nondegenerate at `x₀` satisfies `Ω = dα ∧ dβ + dη ∧ dS`. -/
theorem darboux_canonical_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4) {Ω : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    {W : Set E} {x₀ : E} (hW : IsOpen W) (hx₀ : x₀ ∈ W) (hΩ : ContDiffOn ℝ (⊤ : ℕ∞) Ω W)
    (hdΩ : ∀ x ∈ W, extDeriv Ω x = 0) (hnd : ∀ v, (∀ w, Ω x₀ ![v, w] = 0) → v = 0) :
    ∃ (U : Set E) (Φ : E ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (α β η S : E → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ W ∧ StarConvex ℝ x₀ U ∧ Φ x₀ = 0 ∧
        ContDiff ℝ (⊤ : ℕ∞) α ∧ ContDiff ℝ (⊤ : ℕ∞) β ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ ContDiff ℝ (⊤ : ℕ∞) S ∧
        ∀ y ∈ U, ∀ v w : E, Ω y ![v, w] =
          (fderiv ℝ α y v * fderiv ℝ β y w - fderiv ℝ α y w * fderiv ℝ β y v) +
            (fderiv ℝ η y v * fderiv ℝ S y w - fderiv ℝ η y w * fderiv ℝ S y v) := by
  obtain ⟨Φ, V₀, hΦ0, hV₀, hx₀V₀, hV₀W, hΦΩ⟩ :=
    exists_diffeomorph_centered_forall_mem_eq_compContinuousLinearMap_fderiv
      (r := (⊤ : ℕ∞)) le_top hW hx₀ hΩ hdΩ hnd
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hV₀ x₀ hx₀V₀
  obtain ⟨b, hb⟩ := (SymplecticForm.ofContinuousAlternatingMap (Ω x₀) hnd)
    |>.exists_isDarbouxBasis_of_finrank_eq (n := 2) (by omega)
  let Φc (p : Fin 2 × Fin 2) : E → ℝ := (b.coord p).toContinuousLinearMap ∘ Φ
  have hΦsm : ContDiff ℝ (⊤ : ℕ∞) Φ := contMDiff_iff_contDiff.mp Φ.contMDiff
  have hcsm (p) := (b.coord p).toContinuousLinearMap.contDiff.comp hΦsm
  refine ⟨Metric.ball x₀ δ, Φ, Φc (0, 0), Φc (0, 1), Φc (1, 0), Φc (1, 1), Metric.isOpen_ball,
    Metric.mem_ball_self hδpos, hball.trans hV₀W,
    (convex_ball x₀ δ).starConvex (Metric.mem_ball_self hδpos),
    hΦ0, hcsm _, hcsm _, hcsm _, hcsm _, fun y hy v w ↦ ?_⟩
  have hf (p) (z : E) : fderiv ℝ (Φc p) y z = b.coord p (fderiv ℝ Φ y z) := by
    rw [fderiv_comp y (b.coord p).toContinuousLinearMap.differentiableAt
      (hΦsm.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.fderiv]; rfl
  rw [hΦΩ y (hball hy), ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp only [hf, show ⇑(fderiv ℝ Φ y) ∘ ![v, w] = ![fderiv ℝ Φ y v, fderiv ℝ Φ y w] from
    funext fun i ↦ by fin_cases i <;> rfl,
    ← SymplecticForm.ofContinuousAlternatingMap_apply (Ω x₀) hnd]
  conv_lhs =>
    rw [← b.sum_repr (fderiv ℝ Φ y v), map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [hb.apply_fst 0, hb.apply_snd 0, hb.apply_fst 1, hb.apply_snd 1,
    Module.Basis.coord_apply]; ring

/-- **Darboux–Clebsch theorem** (`main.tex:598-600`): on an open star-convex
neighborhood `U` of `x₀` in a 4D space, any `C^∞` 1-form `π` with nondegenerate `Ω = dπ` at `x₀`
admits smooth `(Θ, α, β, η, S)` with `Ω = dα ∧ dβ + dη ∧ dS` and `π = dΘ + α dβ + η dS`. -/
theorem darboux_clebsch_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4) {π : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {W : Set E} {x₀ : E} (hW : IsOpen W) (hx₀ : x₀ ∈ W) (hπ : ContDiffOn ℝ (⊤ : ℕ∞) π W)
    (hnd : ∀ v, (∀ w, extDeriv π x₀ ![v, w] = 0) → v = 0) :
    ∃ (U : Set E) (Θ α β η S : E → ℝ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ W ∧ StarConvex ℝ x₀ U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Θ U ∧ Θ x₀ = 0 ∧ ContDiff ℝ (⊤ : ℕ∞) α ∧
        ContDiff ℝ (⊤ : ℕ∞) β ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧ ContDiff ℝ (⊤ : ℕ∞) S ∧
        (∀ y ∈ U, ∀ v w : E, extDeriv π y ![v, w] =
          (fderiv ℝ α y v * fderiv ℝ β y w - fderiv ℝ α y w * fderiv ℝ β y v) +
            (fderiv ℝ η y v * fderiv ℝ S y w - fderiv ℝ η y w * fderiv ℝ S y v)) ∧
        ∀ y ∈ U, ∀ v : E,
          π y ![v] = fderiv ℝ Θ y v + α y * fderiv ℝ β y v + η y * fderiv ℝ S y v := by
  obtain ⟨U, _, α, β, η, S, hUo, hx₀U, hUW, hUstar, _, hα, hβ, hη, hS, hdarb⟩ :=
    darboux_canonical_local hdim hW hx₀ (contDiffOn_extDeriv hπ hW (by simp))
      (fun x hx ↦ extDeriv_extDeriv_apply (hπ.contDiffAt (hW.mem_nhds hx)) (by simp)) hnd
  let c0 : E [⋀^Fin 0]→L[ℝ] ℝ := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)
  let mk0 (f : E → ℝ) (z : E) : E [⋀^Fin 0]→L[ℝ] ℝ := f z • c0
  have mk0_sm {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (mk0 f) :=
    hf.smul (contDiff_const (c := c0))
  have dmk0 {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
      ContDiff ℝ (⊤ : ℕ∞) (extDeriv (mk0 f)) :=
    contDiff_extDeriv (r := (⊤ : ℕ∞)) (mk0_sm hf) (by simp)
  have hd0 {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z v) :
      extDeriv (mk0 f) z ![v] = fderiv ℝ f z v := by
    rw [extDeriv_apply_fin_one]; change fderiv ℝ (fun y ↦ f y • c0) z v ![] = _
    rw [fderiv_smul_const (hf.differentiable (by simp) z) c0]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, show c0 ![] = 1 from rfl, mul_one]
  let clebsch1 : E → E [⋀^Fin 1]→L[ℝ] ℝ :=
    fun z ↦ α z • extDeriv (mk0 β) z + η z • extDeriv (mk0 S) z
  have hcleb_sm : ContDiff ℝ (⊤ : ℕ∞) clebsch1 := (hα.smul (dmk0 hβ)).add (hη.smul (dmk0 hS))
  have hterm {f g : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (y v w) :
      extDeriv (f • extDeriv (mk0 g)) y ![v, w] =
        fderiv ℝ f y v * fderiv ℝ g y w - fderiv ℝ f y w * fderiv ℝ g y v := by
    rw [extDeriv_function_smul (hf.differentiable (by simp) y)
        ((dmk0 hg).differentiable (by simp) y), ContinuousAlternatingMap.add_apply,
      extDeriv_extDeriv_apply (mk0_sm hg).contDiffAt (by simp)]
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, smul_zero, zero_add, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair,
      show (fun _ : Fin 1 ↦ w) = ![w] from funext fun i ↦ by fin_cases i; rfl,
      show (fun _ : Fin 1 ↦ v) = ![v] from funext fun i ↦ by fin_cases i; rfl, hd0 hg]
  have hclosed (y : E) (hy : y ∈ U) : extDeriv (π - clebsch1) y = 0 := by
    rw [extDeriv_sub ((hπ.contDiffAt (hW.mem_nhds (hUW hy))).differentiableAt (by simp))
      (hcleb_sm.differentiable (by simp) y), sub_eq_zero]
    ext v; rw [show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl]
    change _ = extDeriv ((α • extDeriv (mk0 β)) + (η • extDeriv (mk0 S))) y ![v 0, v 1]
    rw [extDeriv_add ((hα.differentiable (by simp) y).smul ((dmk0 hβ).differentiable (by simp) y))
        ((hη.differentiable (by simp) y).smul ((dmk0 hS).differentiable (by simp) y)),
      ContinuousAlternatingMap.add_apply, hterm hα hβ, hterm hη hS, hdarb y hy (v 0) (v 1)]
  obtain ⟨Θ0, hΘ0sm, hΘ0z, hΘ0eq⟩ := hUstar.exists_contDiffOn_forall_extDeriv_eq hUo (r := (⊤ : ℕ∞))
    le_top ((hπ.mono hUW).sub hcleb_sm.contDiffOn) hclosed
  let eval0 : (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.toContinuousLinearEquiv
  refine ⟨U, fun z ↦ eval0 (Θ0 z), α, β, η, S, hUo, hx₀U, hUW, hUstar,
    eval0.contDiff.comp_contDiffOn hΘ0sm, by simp only [hΘ0z, map_zero], hα, hβ, hη, hS, hdarb,
    fun y hy v ↦ ?_⟩
  have h1 := congrArg (fun A ↦ A ![v]) (hΘ0eq y hy); rw [extDeriv_apply_fin_one] at h1
  have hcomp : fderiv ℝ (fun z ↦ eval0 (Θ0 z)) y v = (fderiv ℝ Θ0 y v) ![] := by
    change fderiv ℝ (eval0 ∘ Θ0) y v = _
    rw [fderiv_comp y eval0.differentiableAt ((hΘ0sm.contDiffAt (hUo.mem_nhds hy)).differentiableAt
      (by simp)), ContinuousLinearMap.comp_apply, eval0.fderiv,
      show (![] : Fin 0 → E) = 0 from Subsingleton.elim _ _]; rfl
  rw [hcomp, h1]; simp only [ContinuousAlternatingMap.sub_apply, clebsch1,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    hd0 hβ, hd0 hS]; ring

/-- **Coordinate 4D Darboux–Clebsch curl identity**: `π_μ = ∂_μ Θ + α ∂_μ β + η ∂_μ S` yields
`curl4 π x μ ν = (∂_μ α ∂_ν β - ∂_ν α ∂_μ β) + (∂_μ η ∂_ν S - ∂_ν η ∂_μ S)`
(`main.tex:596-600`). -/
theorem curl4_clebsch {π : (Fin 4 → ℝ) → Fin 4 → ℝ} {Θ α β η S : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hΘ : ContDiffAt ℝ 2 Θ x) (hα : DifferentiableAt ℝ α x)
    (hβ : ContDiffAt ℝ 2 β x) (hη : DifferentiableAt ℝ η x) (hS : ContDiffAt ℝ 2 S x)
    (hπ : ∀ᶠ y in nhds x, ∀ μ : Fin 4,
      π y μ = partialDeriv μ Θ y + α y * partialDeriv μ β y + η y * partialDeriv μ S y)
    (μ ν : Fin 4) : curl4 π x μ ν =
      (partialDeriv μ α x * partialDeriv ν β x - partialDeriv ν α x * partialDeriv μ β x) +
        (partialDeriv μ η x * partialDeriv ν S x - partialDeriv ν η x * partialDeriv μ S x) := by
  have hpd (a b : Fin 4) : partialDeriv a (fun y ↦ π y b) x = partialDeriv a (partialDeriv b Θ) x
      + (partialDeriv a α x * partialDeriv b β x + α x * partialDeriv a (partialDeriv b β) x)
      + (partialDeriv a η x * partialDeriv b S x + η x * partialDeriv a (partialDeriv b S) x) := by
    have dβ := differentiableAt_partialDeriv hβ b; have dS := differentiableAt_partialDeriv hS b
    rw [partialDeriv_congr_eventuallyEq a (hπ.mono fun y hy ↦ hy b),
      partialDeriv_add a ((differentiableAt_partialDeriv hΘ b).fun_add (hα.fun_mul dβ))
        (hη.fun_mul dS), partialDeriv_add a (differentiableAt_partialDeriv hΘ b) (hα.fun_mul dβ),
      partialDeriv_mul a hα dβ, partialDeriv_mul a hη dS]
  rw [curl4_apply, hpd μ ν, hpd ν μ,
    partialDeriv_comm hΘ μ ν, partialDeriv_comm hβ μ ν, partialDeriv_comm hS μ ν]; ring

end SymplecticDarbouxClebsch

/-! ### Section 7–8: 5D Contact Phase Space and Hopf–Novikov Invariant -/

section ContactHopfNovikov

section
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 2 N]

/-- The Hopf–Novikov 5-form `π ∧ dπ ∧ dπ` associated to `π` (`main.tex:623`, Eq. `\la{33}`). -/
noncomputable def hopfNovikovForm (π : SmoothForm I N ℝ 1) : SmoothForm I N ℝ 5 :=
  SmoothForm.wedge π (SmoothForm.wedge (mextDerivₗ I 1 π) (mextDerivₗ I 1 π))

theorem hopfNovikovForm_def (π : SmoothForm I N ℝ 1) : hopfNovikovForm π =
    SmoothForm.wedge π (SmoothForm.wedge (mextDerivₗ I 1 π) (mextDerivₗ I 1 π)) := by rfl

/-- Pointwise agreement of `hopfNovikovForm π` with `π ∧ (dπ) ^ 2` via `wedgePow 2`. -/
theorem hopfNovikovForm_eq_wedge_wedgePow (π : SmoothForm I N ℝ 1) :
    hopfNovikovForm π = SmoothForm.wedge π ((mextDerivₗ I 1 π).wedgePow 2) := by
  rw [hopfNovikovForm_def, wedgePow_two_eq]

private theorem mextDerivₗ_wedge_sq {k : ℕ} (α : SmoothForm I N ℝ k) {Ω : SmoothForm I N ℝ 2}
    (hΩ : mextDeriv Ω.1 = 0) (x : N) (v : Fin (k + 5) → TangentSpace I x) :
    (mextDerivₗ I (k + 4) (SmoothForm.wedge α (SmoothForm.wedge Ω Ω))).1 x v =
      (SmoothForm.wedge (mextDerivₗ I k α) (SmoothForm.wedge Ω Ω)).1 x
        (v ∘ Fin.cast (by omega)) := by
  have hsq : mextDeriv (SmoothForm.wedge Ω Ω).1 = 0 := by
    ext y w; rw [SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply, hΩ,
      RoughForm.wedge_zero_left, RoughForm.wedge_zero_right]
    simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, smul_zero, add_zero]
  rw [mextDerivₗ_apply, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply, hsq,
    RoughForm.wedge_zero_right, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    smul_zero, add_zero]; simp_rw [SmoothForm.coe_wedge, mextDerivₗ_apply]

/-- Exterior derivative of `hopfNovikovForm π`: `d(π ∧ dπ ∧ dπ) = dπ ∧ dπ ∧ dπ`. -/
theorem mextDerivₗ_hopfNovikovForm (π : SmoothForm I N ℝ 1) : mextDerivₗ I 5 (hopfNovikovForm π) =
    SmoothForm.wedge (mextDerivₗ I 1 π)
      (SmoothForm.wedge (mextDerivₗ I 1 π) (mextDerivₗ I 1 π)) := by
  apply Subtype.ext; ext x v; rw [hopfNovikovForm_def]
  exact mextDerivₗ_wedge_sq π (by rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]) x v

/-- If `(dπ)^3 = 0` (e.g. pullback from 4D), `hopfNovikovForm π` is closed (`main.tex:644-645`). -/
theorem hopfNovikovForm_isClosed_of_wedge_cubed_eq_zero {π : SmoothForm I N ℝ 1}
    (h3 : SmoothForm.wedge (mextDerivₗ I 1 π)
      (SmoothForm.wedge (mextDerivₗ I 1 π) (mextDerivₗ I 1 π)) = 0) :
    (hopfNovikovForm π).IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, mextDerivₗ_hopfNovikovForm, h3]

/-- Exactness of gauge shifts on `hopfNovikovForm`: `π ↦ π + dΘ` adds `d(Θ ∧ dπ ∧ dπ)`. -/
theorem hopfNovikovForm_gauge_shift_exact (π : SmoothForm I N ℝ 1) (Θ : SmoothForm I N ℝ 0) :
    hopfNovikovForm (π + mextDerivₗ I 0 Θ) - hopfNovikovForm π = mextDerivₗ I 4
      (SmoothForm.wedge Θ (SmoothForm.wedge (mextDerivₗ I 1 π) (mextDerivₗ I 1 π))) := by
  have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 Θ) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I (M := N) (F := ℝ) 0) Θ
  apply Subtype.ext; ext x v
  rw [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hopfNovikovForm_def,
    hopfNovikovForm_def, show mextDerivₗ I 1 (π + mextDerivₗ I 0 Θ) = mextDerivₗ I 1 π by
      rw [map_add, hd2, add_zero], map_add, LinearMap.add_apply, SmoothForm.add_toRoughForm,
    Pi.add_apply, ContinuousAlternatingMap.add_apply, add_sub_cancel_left]
  exact (mextDerivₗ_wedge_sq Θ (by rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]) x v).symm

end

section
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I 2 N]

/-- **Contact 5-manifold criterion** (`[Footnote3]`, `main.tex:1138-1140`): on a 5-manifold,
`π` is a contact form iff `π ∧ (dπ)^2 ≠ 0` everywhere. -/
theorem phaseSpace_contact_iff_topForm_ne_zero (hdim : Module.finrank ℝ E = 5)
    (π : SmoothForm I N ℝ 1) :
    π.IsContactForm ↔ ∀ x : N, (SmoothForm.wedge π ((mextDerivₗ I 1 π).wedgePow 2)).1 x ≠ 0 :=
  SmoothForm.isContactForm_iff_wedge_wedgePow_apply_ne_zero (n := 2) (by omega) π

/-- Equivalent contact criterion in terms of `hopfNovikovForm π`. -/
theorem phaseSpace_contact_iff_hopfNovikovForm_ne_zero (hdim : Module.finrank ℝ E = 5)
    (π : SmoothForm I N ℝ 1) :
    π.IsContactForm ↔ ∀ x : N, (hopfNovikovForm π).1 x ≠ 0 := by
  rw [phaseSpace_contact_iff_topForm_ne_zero hdim π, hopfNovikovForm_eq_wedge_wedgePow]

/-- On any manifold of dimension `≤ 5`, `hopfNovikovForm π` is closed (`main.tex:644`). -/
theorem hopfNovikovForm_isClosed_dim5 (hdim : Module.finrank ℝ E ≤ 5) (π : SmoothForm I N ℝ 1) :
    (hopfNovikovForm π).IsClosed :=
  SmoothForm.isClosed_of_finrank_le hdim (hopfNovikovForm π)

end

section
variable {n : ℕ}

/-- Canonical smooth 0-form on `Fin n → ℝ` associated to a `C^∞` scalar function `f`. -/
noncomputable def coordZeroForm (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    SmoothForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ 0 := SmoothForm.ofFunction ⟨f, hf.contMDiff⟩

theorem coordZeroForm_def (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    coordZeroForm f hf = SmoothForm.ofFunction ⟨f, hf.contMDiff⟩ := by rfl

@[simp] theorem coordZeroForm_apply (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (x : Fin n → ℝ)
    (v : Fin 0 → TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    (coordZeroForm f hf).1 x v = f x := by
  rw [Subsingleton.elim v 0]
  exact congrFun (SmoothForm.ofFunction_apply_zero ⟨f, hf.contMDiff⟩) x

private theorem mextDerivₗ_coordZeroForm_apply (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : Fin n → ℝ) (u : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    (mextDerivₗ 𝓘(ℝ, Fin n → ℝ) 0 (coordZeroForm f hf)).1 x ![u] =
      fderiv ℝ f x (NormedSpace.fromTangentSpace x u) := by
  rw [coordZeroForm_def, mextDerivₗ_apply, SmoothForm.coe_ofFunction ⟨f, hf.contMDiff⟩,
    mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, TauCeti.mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_apply]
  rfl

/-- Canonical smooth 1-form on `Fin n → ℝ` associated to a `C^∞` covector field `π`. -/
noncomputable def coordOneForm (π : (Fin n → ℝ) → Fin n → ℝ) (hπ : ContDiff ℝ ∞ π) :
    SmoothForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ 1 :=
  ∑ μ : Fin n, SmoothForm.wedge (SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton
    ℝ (Fin n → ℝ) ℝ 0 (ContinuousLinearMap.proj (R := ℝ) μ)))
    (coordZeroForm (fun x ↦ π x μ) ((contDiff_pi.mp hπ) μ))

theorem coordOneForm_def (π : (Fin n → ℝ) → Fin n → ℝ) (hπ : ContDiff ℝ ∞ π) :
    coordOneForm π hπ = ∑ μ : Fin n, SmoothForm.wedge (SmoothForm.const
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ 0
        (ContinuousLinearMap.proj (R := ℝ) μ)))
      (coordZeroForm (fun x ↦ π x μ) ((contDiff_pi.mp hπ) μ)) := by rfl

@[simp] theorem coordOneForm_apply (π : (Fin n → ℝ) → Fin n → ℝ) (hπ : ContDiff ℝ ∞ π)
    (x : Fin n → ℝ) (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin n → ℝ) x) : (coordOneForm π hπ).1 x v =
    ∑ μ : Fin n, π x μ * (NormedSpace.fromTangentSpace x (v 0)) μ := by
  rw [coordOneForm_def, Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  simp only [SmoothForm.wedge_apply_zero_right, SmoothForm.const_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.proj_apply,
    coordZeroForm_apply, mul_comm]

private theorem coordOneForm_basis (π : (Fin n → ℝ) → Fin n → ℝ) (hπ : ContDiff ℝ ∞ π)
    (x : Fin n → ℝ) (a : Fin n) :
    (coordOneForm π hπ).1 x ![(NormedSpace.fromTangentSpace x).symm (Pi.single a 1)] = π x a := by
  rw [coordOneForm_apply, Matrix.cons_val_zero, NormedSpace.fromTangentSpace_apply,
    NormedSpace.fromTangentSpace_symm_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private theorem mextDeriv_coordOneForm_basis (π : (Fin n → ℝ) → Fin n → ℝ) (hπ : ContDiff ℝ ∞ π)
    (x : Fin n → ℝ) (a b : Fin n) : (mextDerivₗ 𝓘(ℝ, Fin n → ℝ) 1 (coordOneForm π hπ)).1 x
      ![(NormedSpace.fromTangentSpace x).symm (Pi.single a 1),
        (NormedSpace.fromTangentSpace x).symm (Pi.single b 1)] =
      partialDeriv a (fun y ↦ π y b) x - partialDeriv b (fun y ↦ π y a) x := by
  let e : Fin n → TangentSpace 𝓘(ℝ, Fin n → ℝ) x :=
    fun i ↦ (NormedSpace.fromTangentSpace x).symm (Pi.single i 1)
  change (mextDerivₗ 𝓘(ℝ, Fin n → ℝ) 1 (coordOneForm π hπ)).1 x ![e a, e b] = _
  rw [coordOneForm_def, map_sum, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  have hterm (μ : Fin n) :
      (mextDerivₗ 𝓘(ℝ, Fin n → ℝ) 1 (SmoothForm.wedge (SmoothForm.const
        (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ 0
          (ContinuousLinearMap.proj (R := ℝ) μ)))
        (coordZeroForm (fun y ↦ π y μ) ((contDiff_pi.mp hπ) μ)))).1 x ![e a, e b] =
        partialDeriv a (fun y ↦ π y μ) x * (Pi.single b (1 : ℝ) : Fin n → ℝ) μ -
          partialDeriv b (fun y ↦ π y μ) x * (Pi.single a (1 : ℝ) : Fin n → ℝ) μ := by
    let A := ContinuousAlternatingMap.ofSubsingleton
      ℝ (Fin n → ℝ) ℝ (0 : Fin 1) (ContinuousLinearMap.proj (R := ℝ) μ)
    let fμ := coordZeroForm (fun y ↦ π y μ) ((contDiff_pi.mp hπ) μ)
    have hm := congrArg (fun φ ↦ φ.1 x ![e a, e b])
      (SmoothForm.mextDerivₗ_wedge (SmoothForm.const A) fμ)
    rw [hm, (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp (SmoothForm.isClosed_const A),
      map_zero, LinearMap.zero_apply, LinearEquiv.map_zero, zero_add, Submodule.coe_smul,
      Pi.smul_apply, ContinuousAlternatingMap.smul_apply, SmoothForm.cast_apply, pow_one,
      smul_eq_mul, show (![e a, e b] ∘ Fin.cast _) = ![e a, e b] from
        funext fun i ↦ by fin_cases i <;> rfl,
      SmoothForm.wedge_apply_one_one, SmoothForm.const_apply, SmoothForm.const_apply,
      mextDerivₗ_coordZeroForm_apply, mextDerivₗ_coordZeroForm_apply]
    simp only [A, e, ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
      ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.apply_symm_apply, partialDeriv_apply]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end

private theorem sum_fun_leviCivita {n : ℕ} (F : (Fin n → Fin n) → ℝ) :
    (∑ g : Fin n → Fin n, leviCivita g * F g) = ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) * F σ := by
  rw [show (∑ g : Fin n → Fin n, leviCivita g * F g) = ∑ g ∈ Finset.univ.filter
      (Function.Injective : (Fin n → Fin n) → Prop), leviCivita g * F g by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun g _ ↦ ?_; split_ifs with hg
    · rfl
    · rw [leviCivita_def, dite_eq_right_iff.mpr fun h ↦ absurd h hg, zero_mul]]
  exact (Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ ↦ (⇑σ : Fin n → Fin n))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
    (fun _ _ _ _ h ↦ Equiv.ext (congrFun h)) (fun g hg ↦ ⟨Equiv.ofBijective g
      (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hg).2), Finset.mem_univ _, rfl⟩)
    fun σ _ ↦ by rw [leviCivita_def, dite_eq_left σ.injective, show (Equiv.ofBijective (⇑σ)
      (Finite.injective_iff_bijective.mp σ.injective) : Equiv.Perm (Fin n)) = σ from
      Equiv.ext fun _ ↦ rfl]).symm

private theorem sum_fin5_leviCivita5 (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) :
    (∑ μ, ∑ ν, ∑ l, ∑ s, ∑ r, leviCivita5 μ ν l s r * f μ ν l s r) =
      ∑ τ : Equiv.Perm (Fin 5), (τ.sign : ℤ) * f (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) := by
  let e : (Fin 5 → Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
    ⟨fun g ↦ (g 0, g 1, g 2, g 3, g 4), fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
      fun g ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩
  rw [← sum_fun_leviCivita (n := 5) (fun g ↦ f (g 0) (g 1) (g 2) (g 3) (g 4)),
    Fintype.sum_equiv e _ fun t ↦ leviCivita ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2] *
      f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2]
  · simp only [Fintype.sum_prod_type, leviCivita5_def]
  · exact fun g ↦ congrArg (leviCivita · * _) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem sum_fin4_leviCivita4 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ μ, ∑ ν, ∑ l, ∑ s, leviCivita4 μ ν l s * f μ ν l s) =
      ∑ τ : Equiv.Perm (Fin 4), (τ.sign : ℤ) * f (τ 0) (τ 1) (τ 2) (τ 3) := by
  let e : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    ⟨fun g ↦ (g 0, g 1, g 2, g 3), fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2],
      fun g ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  rw [← sum_fun_leviCivita (n := 4) (fun g ↦ f (g 0) (g 1) (g 2) (g 3)), Fintype.sum_equiv e _
    fun t ↦ leviCivita ![t.1, t.2.1, t.2.2.1, t.2.2.2] * f t.1 t.2.1 t.2.2.1 t.2.2.2]
  · simp only [Fintype.sum_prod_type, leviCivita4_def]
  · exact fun g ↦ congrArg (leviCivita · * _) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem sum_perm_swap_factor {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (G H : Equiv.Perm (Fin n) → ℝ) (hG : ∀ τ, G (τ * Equiv.swap a b) = G τ) :
    (∑ τ : Equiv.Perm (Fin n), (τ.sign : ℝ) * (G τ * (H τ - H (τ * Equiv.swap a b)))) =
      2 * ∑ τ : Equiv.Perm (Fin n), (τ.sign : ℝ) * (G τ * H τ) := by
  have h : (∑ τ : Equiv.Perm (Fin n), (τ.sign : ℝ) * (G τ * H (τ * Equiv.swap a b))) =
      -∑ τ : Equiv.Perm (Fin n), (τ.sign : ℝ) * (G τ * H τ) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ fun τ ↦ ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Units.val_mul,
      Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one, hG]; ring
  simp only [mul_sub, Finset.sum_sub_distrib, h]; ring

private theorem sum_perm_antisymm_pairs {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (C : Equiv.Perm (Fin n) → ℝ)
    (hCab : ∀ τ, C (τ * Equiv.swap a b) = C τ) (hCcd : ∀ τ, C (τ * Equiv.swap c d) = C τ)
    (D : Fin n → Fin n → ℝ) :
    (∑ τ : Equiv.Perm (Fin n), (τ.sign : ℝ) * (C τ *
      ((D (τ a) (τ b) - D (τ b) (τ a)) * (D (τ c) (τ d) - D (τ d) (τ c))))) =
      4 * ∑ τ : Equiv.Perm (Fin n), (τ.sign : ℝ) * (C τ * (D (τ a) (τ b) * D (τ c) (τ d))) := by
  have h1 := sum_perm_swap_factor hab (fun τ ↦ C τ * (D (τ c) (τ d) - D (τ d) (τ c)))
    (fun τ ↦ D (τ a) (τ b)) fun τ ↦ by simp only [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, hCab]
  have h2 := sum_perm_swap_factor hcd (fun τ ↦ C τ * D (τ a) (τ b)) (fun τ ↦ D (τ c) (τ d))
    fun τ ↦ by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had,
      Equiv.swap_apply_of_ne_of_ne hbc hbd, hCcd]
  simp_rw [show ∀ τ : Equiv.Perm (Fin n), C τ * ((D (τ a) (τ b) - D (τ b) (τ a)) *
      (D (τ c) (τ d) - D (τ d) (τ c))) = C τ * (D (τ c) (τ d) - D (τ d) (τ c)) *
      (D (τ a) (τ b) - D ((τ * Equiv.swap a b) a) ((τ * Equiv.swap a b) b)) from fun τ ↦ by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring, h1]
  simp_rw [show ∀ τ : Equiv.Perm (Fin n), C τ * (D (τ c) (τ d) - D (τ d) (τ c)) * D (τ a) (τ b) =
      C τ * D (τ a) (τ b) * (D (τ c) (τ d) - D ((τ * Equiv.swap c d) c)
        ((τ * Equiv.swap c d) d)) from fun τ ↦ by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring, h2]
  simp only [mul_assoc]; ring

private def f4_nonzero : Fin 4 ≃ {i : Fin 5 // i ≠ 0} :=
  ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, fun ⟨i, hi⟩ ↦ i.pred hi,
    fun _ ↦ by simp only [Fin.pred_succ], fun ⟨_, _⟩ ↦ by ext; simp only [Fin.succ_pred]⟩

private theorem extendDomain_f4_zero (σ : Equiv.Perm (Fin 4)) :
    σ.extendDomain f4_nonzero 0 = 0 :=
  Equiv.Perm.extendDomain_apply_not_subtype σ f4_nonzero (by simp)

private theorem extendDomain_f4_succ (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    σ.extendDomain f4_nonzero j.succ = (σ j).succ :=
  Equiv.Perm.extendDomain_apply_image σ f4_nonzero j

private theorem hopfNovikovForm_coord_curl_eq (π : (Fin 5 → ℝ) → Fin 5 → ℝ) (hπ : ContDiff ℝ ∞ π)
    (x : Fin 5 → ℝ) :
    (hopfNovikovForm (coordOneForm π hπ)).1 x (fun i ↦ Pi.single i 1) =
      (1 / 4 : ℝ) * ∑ τ : Equiv.Perm (Fin 5), (τ.sign : ℝ) * (π x (τ 0) *
        ((partialDeriv (τ 1) (fun y ↦ π y (τ 2)) x - partialDeriv (τ 2) (fun y ↦ π y (τ 1)) x) *
         (partialDeriv (τ 3) (fun y ↦ π y (τ 4)) x -
           partialDeriv (τ 4) (fun y ↦ π y (τ 3)) x))) := by
  let dπ := mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 1 (coordOneForm π hπ)
  let e : Fin 5 → TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x :=
    fun i ↦ (NormedSpace.fromTangentSpace x).symm (Pi.single i 1)
  change (hopfNovikovForm (coordOneForm π hπ)).1 x e = _
  have hcol (σ : Equiv.Perm (Fin 4)) :
      (∑ τ : Equiv.Perm (Fin 5), (τ.sign : ℝ) * (σ.sign : ℝ) * (π x (τ 0) *
        (dπ.1 x ![e (τ (σ 0).succ), e (τ (σ 1).succ)] *
          dπ.1 x ![e (τ (σ 2).succ), e (τ (σ 3).succ)]))) =
        ∑ τ : Equiv.Perm (Fin 5), (τ.sign : ℝ) * (π x (τ 0) *
          (dπ.1 x ![e (τ 1), e (τ 2)] * dπ.1 x ![e (τ 3), e (τ 4)])) := by
    refine Fintype.sum_equiv (Equiv.mulRight (σ.extendDomain f4_nonzero)) _ _ fun τ ↦ ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_extendDomain,
      Units.val_mul, Int.cast_mul, Equiv.Perm.mul_apply, extendDomain_f4_zero,
      show (1 : Fin 5) = (0 : Fin 4).succ from rfl, show (2 : Fin 5) = (1 : Fin 4).succ from rfl,
      show (3 : Fin 5) = (2 : Fin 4).succ from rfl, show (4 : Fin 5) = (3 : Fin 4).succ from rfl,
      extendDomain_f4_succ]
  rw [hopfNovikovForm_def, SmoothForm.wedge_apply]; simp only [Units.smul_def, zsmul_eq_mul,
    smul_eq_mul]
  rw [show (∑ τ : Equiv.Perm (Fin 5), ((τ.sign : ℤ) : ℝ) * _) = (1 / 4 : ℝ) *
      ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5), (τ.sign : ℝ) * (σ.sign : ℝ) *
        (π x (τ 0) * (dπ.1 x ![e (τ (σ 0).succ), e (τ (σ 1).succ)] *
          dπ.1 x ![e (τ (σ 2).succ), e (τ (σ 3).succ)])) by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [show (fun i : Fin 1 ↦ e (τ (Fin.castAdd 4 i))) = ![e (τ 0)] from
        funext fun i ↦ by fin_cases i; rfl, coordOneForm_basis, SmoothForm.wedge_apply]
    simp only [Units.smul_def, zsmul_eq_mul, smul_eq_mul, Finset.mul_sum,
      show (((2 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ))⁻¹ = 1 / 4 by
        norm_num [Nat.factorial]]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [show (fun i : Fin 2 ↦ e (τ (Fin.natAdd 1 (σ (Fin.castAdd 2 i))))) =
          ![e (τ (σ 0).succ), e (τ (σ 1).succ)] from funext fun i ↦ by
        fin_cases i <;> exact congrArg (e ∘ τ) (Fin.ext (by dsimp; omega)),
      show (fun j : Fin 2 ↦ e (τ (Fin.natAdd 1 (σ (Fin.natAdd 2 j))))) =
          ![e (τ (σ 2).succ), e (τ (σ 3).succ)] from funext fun j ↦ by
        fin_cases j <;> exact congrArg (e ∘ τ) (Fin.ext (by dsimp; omega))]; ring]
  simp_rw [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
    Fintype.card_fin, dπ, e, mextDeriv_coordOneForm_basis]
  rw [← mul_assoc, ← mul_assoc]; congr 1; norm_num [Nat.factorial]

/-- **Coordinate Hopf–Novikov equivalence (`\la{33}` = `\la{331}`, `main.tex:623, 640`)**:
on `Fin 5 → ℝ`, `(hopfNovikovForm π)(e₀,...,e₄)` equals `∑ ε^{μνλσρ} π_μ ∂_ν π_λ ∂_σ π_ρ`. -/
theorem hopfNovikovForm_coord_eq (π : (Fin 5 → ℝ) → Fin 5 → ℝ) (hπ : ContDiff ℝ ∞ π)
    (x : Fin 5 → ℝ) :
    (hopfNovikovForm (coordOneForm π hπ)).1 x (fun i ↦ Pi.single i 1) =
      ∑ μ : Fin 5, ∑ ν : Fin 5, ∑ lam : Fin 5, ∑ σ : Fin 5, ∑ ρ : Fin 5,
        leviCivita5 μ ν lam σ ρ * π x μ *
          partialDeriv ν (fun y ↦ π y lam) x * partialDeriv σ (fun y ↦ π y ρ) x := by
  let D (a b : Fin 5) : ℝ := partialDeriv a (fun y ↦ π y b) x
  have hlhs := sum_fin5_leviCivita5 fun μ ν l s r ↦ π x μ * D ν l * D s r
  change _ = _ at hlhs; simp only [mul_assoc] at hlhs ⊢
  rw [hopfNovikovForm_coord_curl_eq, hlhs, sum_perm_antisymm_pairs 1 2 3 4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun τ ↦ π x (τ 0))
    (fun τ ↦ by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2)])
    (fun τ ↦ by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)]) D]; ring

/-- Pullback commutes with `hopfNovikovForm` (`main.tex:621, 637`). -/
theorem hopfNovikovForm_mpullback {E H M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (φ : M → N) (hφ : ContMDiff I I' ∞ φ) (π : SmoothForm I' N ℝ 1) :
    SmoothForm.mpullback φ hφ (hopfNovikovForm π) =
      hopfNovikovForm (SmoothForm.mpullback φ hφ π) := by
  rw [hopfNovikovForm_def, hopfNovikovForm_def]
  exact (SmoothForm.mpullback_wedge φ hφ π _).trans (congrArg _
    ((SmoothForm.mpullback_wedge φ hφ _ _).trans
      (by rw [← SmoothForm.mextDerivₗ_mpullback φ hφ 1 π])))

/-- **Gauge-shift invariance of the Hopf–Novikov integral**: shifting `π ↦ π + dΘ` (compactly
supported `π, Θ`) preserves `∫ hopfNovikovForm` on an oriented boundaryless 5-manifold
(`main.tex:623`). -/
theorem integralTopForm_hopfNovikovForm_gauge_invariant {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
    (o : Manifold.Orientation I N (Fin 5)) (π : SmoothForm I N ℝ 1) (Θ : SmoothForm I N ℝ 0)
    (hcπ : IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) π.1))
    (hcΘ : IsCompact (_root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) Θ.1)) :
    integralTopForm o (hopfNovikovForm (π + mextDerivₗ I 0 Θ)).1 =
      integralTopForm o (hopfNovikovForm π).1 := by
  let dπ2 := SmoothForm.wedge (mextDerivₗ I 1 π) (mextDerivₗ I 1 π)
  let ψ : SmoothForm I N ℝ 4 := SmoothForm.wedge Θ dπ2
  have hcψ : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) ψ.1) :=
    hcΘ.of_isClosed_subset (_root_.isClosed_tsupport _) <| by
      dsimp only [ψ]; rw [SmoothForm.coe_wedge, RoughForm.wedge_def]
      exact RoughForm.tsupport_wedgeWith_subset_left (ContinuousLinearMap.mul ℝ ℝ) Θ.1 dπ2.1
  have hcπ5 : IsCompact (_root_.tsupport (α := E [⋀^Fin 5]→L[ℝ] ℝ) (hopfNovikovForm π).1) :=
    hcπ.of_isClosed_subset (_root_.isClosed_tsupport _) <| by
      rw [hopfNovikovForm_def, SmoothForm.coe_wedge, RoughForm.wedge_def]
      exact RoughForm.tsupport_wedgeWith_subset_left (ContinuousLinearMap.mul ℝ ℝ) π.1 dπ2.1
  rw [show (hopfNovikovForm (π + mextDerivₗ I 0 Θ)).1 = (mextDerivₗ I 4 ψ).1 +
        (hopfNovikovForm π).1 by
      rw [← hopfNovikovForm_gauge_shift_exact π Θ, Submodule.coe_sub, sub_add_cancel],
    integralTopForm_add o ((mextDerivₗ I 4 ψ).isSmoothForm.of_le (by simp))
      ((hopfNovikovForm π).isSmoothForm.of_le (by simp))
      (by rw [mextDerivₗ_apply]; exact RoughForm.isCompact_tsupport_mextDeriv hcψ) hcπ5,
    show integralTopForm o (mextDerivₗ I 4 ψ).1 = 0 by
      rw [mextDerivₗ_apply]
      exact integralTopForm_mextDeriv_eq_zero o (ψ.isSmoothForm.of_le (by simp)) hcψ, zero_add]

/-- **Homotopy invariance of the Hopf–Novikov invariant** (`main.tex:621-624`, `\la{33}`):
on a compact oriented boundaryless 5-manifold `M`, `∫ hopfNovikovForm (φ^* π₀)` is homotopy
invariant. -/
theorem hopfNovikovForm_homotopy_invariant {E H M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    (o : Manifold.Orientation I M (Fin 5))
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (hdimN : Module.finrank ℝ E' ≤ 5) (π₀ : SmoothForm I' N ℝ 1)
    {φ₀ φ₁ : M → N} (hφ₀ : ContMDiff I I' ∞ φ₀) (hφ₁ : ContMDiff I I' ∞ φ₁)
    {F : M × Set.Icc (0 : ℝ) 1 → N} (hF : ContMDiff (I.prod (𝓡∂ 1)) I' ∞ F)
    (h0 : ∀ x, F (x, 0) = φ₀ x) (h1 : ∀ x, F (x, 1) = φ₁ x) :
    integralTopForm o (hopfNovikovForm (SmoothForm.mpullback φ₀ hφ₀ π₀)).1 =
      integralTopForm o (hopfNovikovForm (SmoothForm.mpullback φ₁ hφ₁ π₀)).1 := by
  let ω₀ : closedForms I' N 5 := ⟨hopfNovikovForm π₀, (mem_closedForms _ _).mpr
    ((SmoothForm.isClosed_def _).mp (hopfNovikovForm_isClosed_dim5 hdimN π₀))⟩
  have hhom := congrArg (fun f ↦ f (deRhamCohomology.mk I' 5 ω₀))
    (deRhamCohomology.map_eq_of_homotopy hφ₀ hφ₁ hF h0 h1 5)
  rw [deRhamCohomology.map_mk, deRhamCohomology.map_mk, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff, exactForms_succ, LinearMap.mem_range] at hhom
  obtain ⟨ψ, hψ⟩ := hhom
  have hstokes := integralTopForm_mextDeriv_eq_zero o (ψ.isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact
  rw [← mextDerivₗ_apply, hψ, Submodule.coe_sub, closedForms.coe_mpullback,
    closedForms.coe_mpullback, show ω₀.1 = hopfNovikovForm π₀ from rfl, Submodule.coe_sub,
    sub_eq_add_neg, ← neg_one_smul ℝ, integralTopForm_add_of_compactSpace o
      ((SmoothForm.mpullback φ₀ hφ₀ _).isSmoothForm.of_le (by simp))
      (((SmoothForm.mpullback φ₁ hφ₁ _).isSmoothForm.of_le (by simp)).smul (-1 : ℝ)),
    integralTopForm_smul] at hstokes
  rw [← hopfNovikovForm_mpullback φ₀ hφ₀ π₀, ← hopfNovikovForm_mpullback φ₁ hφ₁ π₀]; linarith

end ContactHopfNovikov

/-! ### Section 8–10: Multivalued WZN 4-Form, Action Functional, and Erratum 7 -/

section WZNFunctional

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Repaired WZN 4-form `Φ = Θ ∧ Ω ∧ Ω` (`main.tex:659`, without spurious `1/2`). -/
noncomputable def wznFourForm [IsManifold I 1 M] (Θ : SmoothForm I M ℝ 0)
    (Ω : SmoothForm I M ℝ 2) : SmoothForm I M ℝ 4 :=
  SmoothForm.wedge Θ (SmoothForm.wedge Ω Ω)

theorem wznFourForm_def [IsManifold I 1 M] (Θ : SmoothForm I M ℝ 0) (Ω : SmoothForm I M ℝ 2) :
    wznFourForm Θ Ω = SmoothForm.wedge Θ (SmoothForm.wedge Ω Ω) := by rfl

/-- Literal paper WZN 4-form `(1/2) Θ (Ω ∧ Ω)` (`main.tex:659`). -/
noncomputable def wznFourFormPaper [IsManifold I 1 M] (Θ : SmoothForm I M ℝ 0)
    (Ω : SmoothForm I M ℝ 2) : SmoothForm I M ℝ 4 :=
  (1 / 2 : ℝ) • wznFourForm Θ Ω

theorem wznFourFormPaper_def [IsManifold I 1 M] (Θ : SmoothForm I M ℝ 0)
    (Ω : SmoothForm I M ℝ 2) : wznFourFormPaper Θ Ω = (1 / 2 : ℝ) • wznFourForm Θ Ω := by rfl

/-- Exterior derivative of `wznFourForm` when `Ω` is closed: `d(Θ ∧ Ω ∧ Ω) = dΘ ∧ Ω ∧ Ω`. -/
theorem mextDerivₗ_wznFourForm [IsManifold I 2 M] (Θ : SmoothForm I M ℝ 0)
    {Ω : SmoothForm I M ℝ 2} (hΩ : Ω.IsClosed) :
    mextDerivₗ I 4 (wznFourForm Θ Ω) =
      SmoothForm.wedge (mextDerivₗ I 0 Θ) (SmoothForm.wedge Ω Ω) := by
  apply Subtype.ext; ext x v; rw [wznFourForm_def]
  exact mextDerivₗ_wedge_sq Θ ((SmoothForm.isClosed_def Ω).mp hΩ) x v

end

/-- Gauge-shift identity in terms of `wznFourForm`:
`hopfNovikovForm (π + dΘ) = hopfNovikovForm π + d(wznFourForm Θ (dπ))`. -/
theorem hopfNovikovForm_add_exact_eq_mextDerivₗ_wznFourForm {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 2 N]
    (π : SmoothForm I N ℝ 1) (Θ : SmoothForm I N ℝ 0) :
    hopfNovikovForm (π + mextDerivₗ I 0 Θ) =
      hopfNovikovForm π + mextDerivₗ I 4 (wznFourForm Θ (mextDerivₗ I 1 π)) := by
  have h := hopfNovikovForm_gauge_shift_exact π Θ; rw [← wznFourForm_def] at h
  exact sub_eq_iff_eq_add'.mp h

/-- **5D cylinder / phase-space trivialization (`main.tex:645, 659`)**: on `M` fibering via
`proj` over a `< 5`-dimensional base `B`, `hopfNovikovForm (proj^* p + dΘ)` equals
`d(wznFourForm Θ (proj^* dp))` with exact coefficient `1`. -/
theorem hopfNovikovForm_cylinder_eq_mextDerivₗ_wznFourForm {E H M E' H' B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold I' ∞ B]
    (hdimB : Module.finrank ℝ E' < 5) (proj : M → B) (hproj : ContMDiff I I' ∞ proj)
    (p : SmoothForm I' B ℝ 1) (Θ : SmoothForm I M ℝ 0) :
    hopfNovikovForm (SmoothForm.mpullback proj hproj p + mextDerivₗ I 0 Θ) =
      mextDerivₗ I 4 (wznFourForm Θ (SmoothForm.mpullback proj hproj (mextDerivₗ I' 1 p))) := by
  rw [hopfNovikovForm_add_exact_eq_mextDerivₗ_wznFourForm, ← hopfNovikovForm_mpullback,
    SmoothForm.eq_zero_of_finrank_lt hdimB (hopfNovikovForm p), map_zero, zero_add,
    SmoothForm.mextDerivₗ_mpullback]

private theorem dualContract_eq_half_sum_perm4 (A B : Fin 4 → Fin 4 → ℝ) :
    dualContract A B = (1 / 2 : ℝ) * ∑ τ : Equiv.Perm (Fin 4),
      (τ.sign : ℝ) * (A (τ 0) (τ 1) * B (τ 2) (τ 3)) := by
  rw [dualContract_apply, ← sum_fin4_leviCivita4 fun μ ν l s ↦ A μ ν * B l s]
  simp only [dualTensor_apply, Finset.mul_sum, mul_left_comm]

/-- Symmetry `A_{μν} {}^*B^{μν} = B_{μν} {}^*A^{μν}`. -/
theorem dualContract_symm (A B : Fin 4 → Fin 4 → ℝ) : dualContract A B = dualContract B A := by
  rw [dualContract_eq_half_sum_perm4, dualContract_eq_half_sum_perm4]; congr 1
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun τ ↦ ?_
  simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, show s.sign = 1 by decide, mul_one,
    Equiv.Perm.mul_apply, show s 0 = 2 by decide, show s 1 = 3 by decide,
    show s 2 = 0 by decide, show s 3 = 1 by decide]; ring

/-- Coordinate top-form wedge identity on `Fin 4 → ℝ`:
`(A ∧ B)(e₀, e₁, e₂, e₃) = (1/2) A_{μν} {}^*B^{μν}`. -/
theorem wedge_twoForm4_eq (A B : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 2) (x : Fin 4 → ℝ) :
    (SmoothForm.wedge A B).1 x (fun i ↦ Pi.single i 1) = (1 / 2 : ℝ) * dualContract
      (fun μ ν ↦ A.1 x ![(NormedSpace.fromTangentSpace x).symm (Pi.single μ 1),
        (NormedSpace.fromTangentSpace x).symm (Pi.single ν 1)])
      (fun μ ν ↦ B.1 x ![(NormedSpace.fromTangentSpace x).symm (Pi.single μ 1),
        (NormedSpace.fromTangentSpace x).symm (Pi.single ν 1)]) := by
  let e : Fin 4 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
    fun i ↦ (NormedSpace.fromTangentSpace x).symm (Pi.single i 1)
  change (SmoothForm.wedge A B).1 x e = (1 / 2 : ℝ) * dualContract
    (fun μ ν ↦ A.1 x ![e μ, e ν]) (fun μ ν ↦ B.1 x ![e μ, e ν])
  rw [SmoothForm.wedge_apply, dualContract_eq_half_sum_perm4]
  simp only [Units.smul_def, zsmul_eq_mul, smul_eq_mul,
    show (((2 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ))⁻¹ = 1 / 4 by
      norm_num [Nat.factorial], ← mul_assoc]; norm_num
  refine Finset.sum_congr rfl fun σ _ ↦ by
    rw [show (fun i : Fin 2 ↦ e (σ (Fin.castAdd 2 i))) = ![e (σ 0), e (σ 1)] from
        funext fun i ↦ by fin_cases i <;> rfl,
      show (fun j : Fin 2 ↦ e (σ (j.addNat 2))) = ![e (σ 2), e (σ 3)] from
        funext fun j ↦ by fin_cases j <;> rfl]

/-- Coordinate top-form wedge of curls `(dp ∧ dq)_{0123} = (1/2) (curl4 p) ⋅ {}^*(curl4 q)`. -/
theorem wedge_dcoordOneForm4_eq (p q : (Fin 4 → ℝ) → Fin 4 → ℝ) (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (x : Fin 4 → ℝ) :
    (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (coordOneForm p hp))
        (mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (coordOneForm q hq))).1 x (fun i ↦ Pi.single i 1) =
      (1 / 2 : ℝ) * dualContract (curl4 p x) (curl4 q x) := by
  rw [wedge_twoForm4_eq]; congr 1; congr 2 <;> ext μ ν <;>
    exact (mextDeriv_coordOneForm_basis _ _ x μ ν).trans (curl4_apply _ x μ ν).symm

private def cyc4Last : Equiv.Perm (Fin 5) :=
  ⟨Fin.cases 4 Fin.castSucc, Fin.lastCases 0 Fin.succ,
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private def liftPerm4 (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) :=
  cyc4Last * σ.extendDomain f4_nonzero

private theorem liftPerm4_zero (σ : Equiv.Perm (Fin 4)) : liftPerm4 σ 0 = 4 := by
  rw [liftPerm4, Equiv.Perm.mul_apply, extendDomain_f4_zero]; rfl

private theorem liftPerm4_succ (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    liftPerm4 σ j.succ = (σ j).castSucc := by
  rw [liftPerm4, Equiv.Perm.mul_apply, extendDomain_f4_succ]; rfl

private theorem sum_perm5_zero_eq_four (f : Equiv.Perm (Fin 5) → ℝ) :
    (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦ τ 0 = 4), (τ.sign : ℝ) * f τ) =
      ∑ σ : Equiv.Perm (Fin 4), (σ.sign : ℝ) * f (liftPerm4 σ) := by
  refine (Finset.sum_bij (fun σ _ ↦ liftPerm4 σ)
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, liftPerm4_zero σ⟩)
    (fun σ₁ _ σ₂ _ h ↦ Equiv.ext fun j ↦ Fin.castSucc_inj.mp <| by
      rw [← liftPerm4_succ σ₁ j, ← liftPerm4_succ σ₂ j, h]) (fun τ hτ ↦ ?_)
    (fun σ _ ↦ by rw [liftPerm4, Equiv.Perm.sign_mul, show cyc4Last.sign = 1 by decide,
      one_mul, Equiv.Perm.sign_extendDomain])).symm
  have hτ0 : τ 0 = 4 := (Finset.mem_filter.mp hτ).2
  have hne (j : Fin 4) : (cyc4Last⁻¹ * τ) j.succ ≠ 0 := fun hj ↦ Fin.succ_ne_zero j <|
    τ.injective <| by rw [hτ0, show (4 : Fin 5) = cyc4Last 0 from rfl, ← hj,
      Equiv.Perm.inv_def]; exact (cyc4Last.apply_symm_apply _).symm
  let g (j : Fin 4) : Fin 4 := ((cyc4Last⁻¹ * τ) j.succ).pred (hne j)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun a b hab ↦
    Fin.succ_inj.mp <| (cyc4Last⁻¹ * τ).injective <| by
      simpa only [g, Fin.succ_pred] using congrArg Fin.succ hab), Finset.mem_univ _,
    Equiv.ext fun k ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · exact (liftPerm4_zero _).trans hτ0.symm
  · rw [liftPerm4_succ]; change cyc4Last (g j).succ = τ j.succ
    rw [Fin.succ_pred, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, cyc4Last.apply_symm_apply]

/-- **Coordinate 5D cylinder reduction (`main.tex:645, 659`)**: for `π = ∂Θ + proj^* p` on
`Fin 5 → ℝ`, `(hopfNovikovForm π)(e₀,...,e₄)` equals `(∂_4 Θ) * (1/2) Ω_{μν} {}^*Ω^{μν}`
with exact unit factor `1` on `∂_4 Θ (Ω ∧ Ω)_{0123}`. -/
theorem hopfNovikov5_cylinder_eq (Θ : (Fin 5 → ℝ) → ℝ) (hΘ : ContDiff ℝ ∞ Θ)
    (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (hp : ContDiff ℝ ∞ p)
    (π : (Fin 5 → ℝ) → Fin 5 → ℝ) (hπ : ContDiff ℝ ∞ π)
    (hπ_cast : ∀ y (j : Fin 4),
      π y j.castSucc = partialDeriv j.castSucc Θ y + p (fun i ↦ y i.castSucc) j)
    (hπ_last : ∀ y, π y 4 = partialDeriv 4 Θ y) (y : Fin 5 → ℝ) :
    (hopfNovikovForm (coordOneForm π hπ)).1 y (fun i ↦ Pi.single i 1) =
      partialDeriv 4 Θ y * ((1 / 2 : ℝ) *
        dualContract (curl4 p (fun i ↦ y i.castSucc)) (curl4 p (fun i ↦ y i.castSucc))) := by
  let proj : (Fin 5 → ℝ) → Fin 4 → ℝ := fun z i ↦ z i.castSucc
  have hpdiff : Differentiable ℝ proj := differentiable_pi.mpr fun _ ↦ differentiable_apply _
  have hΘ2 : ContDiffAt ℝ 2 Θ y := (hΘ.contDiffAt (x := y)).of_le (by simp)
  have hp_pd (a : Fin 5) (j : Fin 4) : partialDeriv a (fun z ↦ p (proj z) j) y =
      ∑ k : Fin 4, partialDeriv k (fun u ↦ p u j) (proj y) *
        partialDeriv a (fun z ↦ z k.castSucc) y :=
    partialDeriv_comp_vec (((contDiff_pi.mp hp) j).contDiffAt.differentiableAt (by simp))
      (hpdiff y) a
  have hpc4 (j : Fin 4) : partialDeriv 4 (fun z ↦ p (proj z) j) y = 0 := by
    rw [hp_pd]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [partialDeriv_coord_of_ne (show (4 : Fin 5) ≠ k.castSucc from
        (Fin.castSucc_ne_last k).symm), mul_zero]
  have hpci (i j : Fin 4) : partialDeriv i.castSucc (fun z ↦ p (proj z) j) y =
      partialDeriv i (fun u ↦ p u j) (proj y) := by
    rw [hp_pd, Finset.sum_eq_single i (fun k _ hki ↦ by
        rw [partialDeriv_coord_of_ne ((Fin.castSucc_injective 4).ne hki.symm), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), partialDeriv_coord_self, mul_one]
  have hp4 (a : Fin 5) : partialDeriv a (fun z ↦ π z 4) y = partialDeriv a (partialDeriv 4 Θ) y :=
    partialDeriv_congr_eventuallyEq a (Filter.Eventually.of_forall hπ_last)
  have hpi (a : Fin 5) (j : Fin 4) : partialDeriv a (fun z ↦ π z j.castSucc) y =
      partialDeriv a (partialDeriv j.castSucc Θ) y + partialDeriv a (fun z ↦ p (proj z) j) y := by
    rw [partialDeriv_congr_eventuallyEq a (Filter.Eventually.of_forall fun z ↦ hπ_cast z j)]
    exact partialDeriv_add a (differentiableAt_partialDeriv hΘ2 j.castSucc)
      ((((contDiff_pi.mp hp) j).contDiffAt.differentiableAt (by simp)).comp y (hpdiff y))
  let D (a b : Fin 5) : ℝ := partialDeriv a (fun z ↦ π z b) y - partialDeriv b (fun z ↦ π z a) y
  have hD4l (b : Fin 5) : D 4 b = 0 := by
    dsimp only [D]; by_cases hb : b = 4
    · subst hb; exact sub_self _
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 4, j.castSucc = b := ⟨b.castPred hb, Fin.castSucc_castPred b hb⟩
      rw [hpi 4 j, hp4 j.castSucc, hpc4 j, add_zero, partialDeriv_comm hΘ2 4 j.castSucc, sub_self]
  have hD4r (a : Fin 5) : D a 4 = 0 := by have h := hD4l a; dsimp only [D] at h ⊢; linarith
  have hDij (i j : Fin 4) : D i.castSucc j.castSucc = curl4 p (proj y) i j := by
    dsimp only [D]; rw [hpi i.castSucc j, hpi j.castSucc i, hpci i j, hpci j i,
      partialDeriv_comm hΘ2 i.castSucc j.castSucc, curl4_apply]; ring
  rw [hopfNovikovForm_coord_curl_eq]
  change (1 / 4 : ℝ) * ∑ τ : Equiv.Perm (Fin 5),
      (τ.sign : ℝ) * (π y (τ 0) * (D (τ 1) (τ 2) * D (τ 3) (τ 4))) = _
  have hz : (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦ ¬τ 0 = 4),
      (τ.sign : ℝ) * (π y (τ 0) * (D (τ 1) (τ 2) * D (τ 3) (τ 4)))) = 0 :=
    Finset.sum_eq_zero fun τ hτ ↦ by
      obtain ⟨m, hm⟩ := τ.surjective 4; fin_cases m
      · dsimp at hm; exact absurd hm (Finset.mem_filter.mp hτ).2
      all_goals dsimp at hm; simp only [hm, hD4l, hD4r, zero_mul, mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : Equiv.Perm (Fin 5) ↦ τ 0 = 4),
    hz, add_zero, sum_perm5_zero_eq_four, dualContract_eq_half_sum_perm4]
  have hterm (σ : Equiv.Perm (Fin 4)) : π y (liftPerm4 σ 0) * (D (liftPerm4 σ 1) (liftPerm4 σ 2) *
      D (liftPerm4 σ 3) (liftPerm4 σ 4)) = partialDeriv 4 Θ y *
        (curl4 p (proj y) (σ 0) (σ 1) * curl4 p (proj y) (σ 2) (σ 3)) := by
    rw [liftPerm4_zero, hπ_last, show (1 : Fin 5) = (0 : Fin 4).succ from rfl,
      show (2 : Fin 5) = (1 : Fin 4).succ from rfl, show (3 : Fin 5) = (2 : Fin 4).succ from rfl,
      show (4 : Fin 5) = (3 : Fin 4).succ from rfl,
      liftPerm4_succ, liftPerm4_succ, liftPerm4_succ, liftPerm4_succ, hDij, hDij]
  simp_rw [hterm, mul_left_comm _ (partialDeriv 4 Θ y), ← Finset.mul_sum]; ring

section
variable (P Θ : (Fin 4 → ℝ) → ℝ) (Ω : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (k : ℝ)

/-- Repaired WZN action density `-P + (k/4) Θ Ω_{μν} {}^*Ω^{μν} = -P + (k/2) Θ (Ω ∧ Ω)_{0123}`
(`main.tex:669`, repaired from `k/8` to `k/2` on `Θ (Ω ∧ Ω)`). -/
noncomputable def wznActionDensity (x : Fin 4 → ℝ) : ℝ :=
  -P x + (k / 4 : ℝ) * Θ x * dualContract (Ω x) (Ω x)

theorem wznActionDensity_def : wznActionDensity P Θ Ω k =
    fun x ↦ -P x + (k / 4 : ℝ) * Θ x * dualContract (Ω x) (Ω x) := by rfl

@[simp] theorem wznActionDensity_apply (x : Fin 4 → ℝ) :
    wznActionDensity P Θ Ω k x = -P x + (k / 4 : ℝ) * Θ x * dualContract (Ω x) (Ω x) := by rfl

/-- Literal paper WZN action density `-P + (k/16) Θ Ω_{μν} {}^*Ω^{μν} = -P + (k/8) Θ (Ω ∧ Ω)`
(`main.tex:669`). -/
noncomputable def wznActionDensityPaper (x : Fin 4 → ℝ) : ℝ :=
  -P x + (k / 16 : ℝ) * Θ x * dualContract (Ω x) (Ω x)

theorem wznActionDensityPaper_def : wznActionDensityPaper P Θ Ω k =
    fun x ↦ -P x + (k / 16 : ℝ) * Θ x * dualContract (Ω x) (Ω x) := by rfl

@[simp] theorem wznActionDensityPaper_apply (x : Fin 4 → ℝ) : wznActionDensityPaper P Θ Ω k x =
    -P x + (k / 16 : ℝ) * Θ x * dualContract (Ω x) (Ω x) := by rfl

end

/-- Equivalence of `wznActionDensity` with `-P + (k/2) Θ (dp ∧ dp)_{0123}`. -/
theorem wznActionDensity_eq_wedge (P Θ : (Fin 4 → ℝ) → ℝ) (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hp : ContDiff ℝ ∞ p) (k : ℝ) (x : Fin 4 → ℝ) :
    wznActionDensity P Θ (curl4 p) k x = -P x + (k / 2 : ℝ) * Θ x *
      (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (coordOneForm p hp))
        (mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (coordOneForm p hp))).1 x (fun i ↦ Pi.single i 1) := by
  rw [wznActionDensity_apply, wedge_dcoordOneForm4_eq]; ring

/-- Equivalence of `wznActionDensityPaper` with `-P + (k/8) Θ (dp ∧ dp)_{0123}`. -/
theorem wznActionDensityPaper_eq_wedge (P Θ : (Fin 4 → ℝ) → ℝ) (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hp : ContDiff ℝ ∞ p) (k : ℝ) (x : Fin 4 → ℝ) :
    wznActionDensityPaper P Θ (curl4 p) k x = -P x + (k / 8 : ℝ) * Θ x *
      (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (coordOneForm p hp))
        (mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (coordOneForm p hp))).1 x (fun i ↦ Pi.single i 1) := by
  rw [wznActionDensityPaper_apply, wedge_dcoordOneForm4_eq]; ring

private theorem sum_neg_eq_zero {α : Type*} [Fintype α] (s : Equiv.Perm α) (f : α → ℝ)
    (hf : ∀ a, f (s a) = -f a) : ∑ a : α, f a = 0 := by
  have h : ∑ a : α, f a = -∑ a : α, f a := by
    rw [← Finset.sum_neg_distrib]; exact Fintype.sum_equiv s _ _ fun a ↦ by rw [hf a, neg_neg]
  linarith

private theorem sum3_leviCivita4_sym01 (ν : Fin 4) {H : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hH : ∀ a b c, H b a c = H a b c) :
    (∑ μ : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ * H μ lam σ) = 0 := by
  rw [show (∑ μ, ∑ l, ∑ s, leviCivita4 μ ν l s * H μ l s) =
      ∑ t : Fin 4 × Fin 4 × Fin 4, leviCivita4 t.1 ν t.2.1 t.2.2 * H t.1 t.2.1 t.2.2 by
      simp only [Fintype.sum_prod_type]]
  exact sum_neg_eq_zero ⟨fun t ↦ (t.2.1, t.1, t.2.2), fun t ↦ (t.2.1, t.1, t.2.2),
    fun _ ↦ rfl, fun _ ↦ rfl⟩ _ fun t ↦ by rw [Equiv.coe_fn_mk, leviCivita4_swap02, hH]; ring

private theorem sum3_leviCivita4_sym02 (ν : Fin 4) {H : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hH : ∀ a b c, H c b a = H a b c) :
    (∑ μ : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ * H μ lam σ) = 0 := by
  rw [show (∑ μ, ∑ l, ∑ s, leviCivita4 μ ν l s * H μ l s) =
      ∑ t : Fin 4 × Fin 4 × Fin 4, leviCivita4 t.1 ν t.2.1 t.2.2 * H t.1 t.2.1 t.2.2 by
      simp only [Fintype.sum_prod_type]]
  exact sum_neg_eq_zero ⟨fun t ↦ (t.2.2, t.2.1, t.1), fun t ↦ (t.2.2, t.2.1, t.1),
    fun _ ↦ rfl, fun _ ↦ rfl⟩ _ fun t ↦ by rw [Equiv.coe_fn_mk, leviCivita4_swap03, hH]; ring

private theorem sum_dualTensor_swap (T : Fin 4 → Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, dualTensor T μ ν * f ν μ) =
      -∑ μ : Fin 4, ∑ ν : Fin 4, dualTensor T μ ν * f μ ν := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [dualTensor_antisymm]; ring

/-- **Helicity divergence identity (`main.tex:346, 682`)**:
`curl4 p ⋅ {}^*(curl4 p) = 2 ∂_μ h^μ` for `C^2` `p` (so `∂_μ h^μ = (1/2) Ω_{μν} {}^*Ω^{μν}`,
correcting `1/4` in `main.tex:346` while matching `-(k/4) Ω⋅{}^*Ω` in `\eq{C}` and `L689`). -/
theorem dualContract_curl4_eq_two_mul_div4_helicityCurrent {p : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hp : ContDiffAt ℝ 2 p x) :
    dualContract (curl4 p x) (curl4 p x) = 2 * div4 (helicityCurrent p) x := by
  have hpi := contDiffAt_pi.mp hp; have hdiff (i : Fin 4) := (hpi i).differentiableAt (by simp)
  have hdp (l s : Fin 4) := differentiableAt_partialDeriv (hpi s) l
  let D (a b : Fin 4) : ℝ := partialDeriv a (fun y ↦ p y b) x
  have hμ (μ : Fin 4) : partialDeriv μ (fun y ↦ helicityCurrent p y μ) x =
      ∑ ν, ∑ l, ∑ s, leviCivita4 μ ν l s *
        (D μ ν * D l s + p x ν * partialDeriv μ (partialDeriv l (fun y ↦ p y s)) x) := by
    simp_rw [helicityCurrent_apply]
    rw [show (fun y ↦ ∑ ν, ∑ l, ∑ s, leviCivita4 μ ν l s *
        (p y ν * partialDeriv l (fun z ↦ p z s) y)) = fun y ↦ ∑ t : Fin 4 × Fin 4 × Fin 4,
        leviCivita4 μ t.1 t.2.1 t.2.2 * (p y t.1 * partialDeriv t.2.1 (fun z ↦ p z t.2.2) y) from
        funext fun _ ↦ by simp only [Fintype.sum_prod_type],
      partialDeriv_finset_sum Finset.univ μ fun t _ ↦
        ((hdiff t.1).fun_mul (hdp t.2.1 t.2.2)).const_mul _]
    simp only [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [partialDeriv_const_mul, partialDeriv_mul μ (hdiff ν) (hdp l s)]
  have hdiv : div4 (helicityCurrent p) x =
      ∑ μ, ∑ ν, ∑ l, ∑ s, leviCivita4 μ ν l s * (D μ ν * D l s) := by
    rw [div4_apply]; simp_rw [hμ, mul_add, Finset.sum_add_distrib]
    rw [show (∑ μ, ∑ ν, ∑ l, ∑ s, leviCivita4 μ ν l s * (p x ν *
        partialDeriv μ (partialDeriv l (fun y ↦ p y s)) x)) = 0 by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun ν _ ↦
        sum3_leviCivita4_sym01 ν fun a b c ↦ by rw [partialDeriv_comm (hpi c) a b], add_zero]
  have hs := sum_perm_antisymm_pairs 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl) (fun _ ↦ rfl) D
  simp only [one_mul] at hs; dsimp only [D] at hs
  rw [hdiv, sum_fin4_leviCivita4, dualContract_eq_half_sum_perm4]; simp_rw [curl4_apply]
  rw [hs]; ring

/-- Pointwise global gauge shift `Θ ↦ Θ + 1` in `wznActionDensity` adds `(k/2) ∂_μ h^μ`
(`main.tex:682`). -/
theorem global_gauge_shift_helicity (P Θ : (Fin 4 → ℝ) → ℝ) {p : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (k : ℝ) {x : Fin 4 → ℝ} (hp : ContDiffAt ℝ 2 p x) :
    wznActionDensity P (fun y ↦ Θ y + 1) (curl4 p) k x - wznActionDensity P Θ (curl4 p) k x =
      (k / 2 : ℝ) * div4 (helicityCurrent p) x := by
  simp only [wznActionDensity_apply]
  rw [dualContract_curl4_eq_two_mul_div4_helicityCurrent hp]; ring

/-- Integrated global gauge shift `Θ ↦ Θ + 1` adds `(k/2) ∫ ∂_μ h^μ` (`main.tex:682`:
`Λ ↦ Λ + (k/2) H`). -/
theorem global_gauge_shift_helicity_integral {μ : Measure (Fin 4 → ℝ)}
    (P Θ : (Fin 4 → ℝ) → ℝ) (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (k : ℝ) (hp : ContDiff ℝ 2 p)
    (h1 : Integrable (wznActionDensity P (fun y ↦ Θ y + 1) (curl4 p) k) μ)
    (h0 : Integrable (wznActionDensity P Θ (curl4 p) k) μ) :
    (∫ x, wznActionDensity P (fun y ↦ Θ y + 1) (curl4 p) k x ∂μ) -
        (∫ x, wznActionDensity P Θ (curl4 p) k x ∂μ) =
      (k / 2 : ℝ) * ∫ x, div4 (helicityCurrent p) x ∂μ := by
  rw [← integral_sub h1 h0, integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    global_gauge_shift_helicity P Θ k (hp.contDiffAt (x := x))), integral_const_mul]

private noncomputable def pEx (u : Fin 4 → ℝ) : Fin 4 → ℝ := ![-u 1, 0, -u 3, 0]

private theorem pEx_contDiff : ContDiff ℝ ∞ pEx :=
  contDiff_pi.mpr fun i ↦ by fin_cases i <;>
    first | exact contDiff_const | exact ((contDiff_pi.mp contDiff_id) _).neg

private theorem partialDeriv_neg_coord {n : ℕ} (k i : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun u ↦ -u k) x = if i = k then -1 else 0 := by
  rw [partialDeriv_neg]; split_ifs with h
  · subst h; rw [partialDeriv_coord_self]
  · rw [partialDeriv_coord_of_ne h, neg_zero]

private theorem pEx_dualContract_curl4 : dualContract (curl4 pEx 0) (curl4 pEx 0) = 4 := by
  have h0 (i : Fin 4) : partialDeriv i (fun u ↦ pEx u 0) 0 = if i = 1 then -1 else 0 :=
    partialDeriv_neg_coord 1 i 0
  have h2 (i : Fin 4) : partialDeriv i (fun u ↦ pEx u 2) 0 = if i = 3 then -1 else 0 :=
    partialDeriv_neg_coord 3 i 0
  have h1 (i : Fin 4) : partialDeriv i (fun u ↦ pEx u 1) 0 = 0 := partialDeriv_const i 0 0
  have h3 (i : Fin 4) : partialDeriv i (fun u ↦ pEx u 3) 0 = 0 := partialDeriv_const i 0 0
  have h0132 : leviCivita4 0 1 3 2 = -1 := by rw [leviCivita4_swap23, leviCivita4_0123]
  have h1023 : leviCivita4 1 0 2 3 = -1 := by rw [leviCivita4_swap01, leviCivita4_0123]
  have h1032 : leviCivita4 1 0 3 2 = 1 := by rw [leviCivita4_swap01, h0132, neg_neg]
  have h2301 : leviCivita4 2 3 0 1 = 1 := by rw [leviCivita4_swap_pairs, leviCivita4_0123]
  have h2310 : leviCivita4 2 3 1 0 = -1 := by rw [leviCivita4_swap_pairs, h1023]
  have h3201 : leviCivita4 3 2 0 1 = -1 := by rw [leviCivita4_swap_pairs, h0132]
  have h3210 : leviCivita4 3 2 1 0 = 1 := by rw [leviCivita4_swap_pairs, h1032]
  rw [dualContract_apply, Fin.sum_univ_four]
  simp_rw [dualTensor_apply, Fin.sum_univ_four, curl4_apply, h0, h1, h2, h3]; norm_num
  rw [h0132, h1023, h1032, h2301, h2310, h3201, h3210]; norm_num

private noncomputable def p5Ex (c : ℝ) (y : Fin 5 → ℝ) : Fin 5 → ℝ := ![-y 1, 0, -y 3, 0, c]

private theorem p5Ex_contDiff (c : ℝ) : ContDiff ℝ ∞ (p5Ex c) :=
  contDiff_pi.mpr fun i ↦ by fin_cases i <;>
    first | exact contDiff_const | exact ((contDiff_pi.mp contDiff_id) _).neg

/-- **Erratum 7 witness 1 (`main.tex:659`)**: `d(wznFourForm Θ dp) = hopfNovikov`
for `π5 = p5 + ∂Θ` with unit coefficient (`2 = 2`), refuting the `1/2` factor in
`wznFourFormPaper` (`1 ≠ 2`). -/
theorem erratum_wzn_fourForm_factor :
    ∃ (Θ5 : (Fin 5 → ℝ) → ℝ) (hΘ5 : ContDiff ℝ ∞ Θ5)
      (p5 π5 : (Fin 5 → ℝ) → Fin 5 → ℝ) (hp5 : ContDiff ℝ ∞ p5) (hπ5 : ContDiff ℝ ∞ π5),
      (∀ y μ, π5 y μ = p5 y μ + partialDeriv μ Θ5 y) ∧
      (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 4 (wznFourForm (coordZeroForm Θ5 hΘ5)
        (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 1 (coordOneForm p5 hp5)))).1 0 (fun i ↦ Pi.single i 1) =
        (hopfNovikovForm (coordOneForm π5 hπ5)).1 0 (fun i ↦ Pi.single i 1) ∧
      (hopfNovikovForm (coordOneForm π5 hπ5)).1 0 (fun i ↦ Pi.single i 1) = 2 ∧
      (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 4 (wznFourFormPaper (coordZeroForm Θ5 hΘ5)
        (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 1 (coordOneForm p5 hp5)))).1 0 (fun i ↦ Pi.single i 1) = 1 ∧
      (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 4 (wznFourFormPaper (coordZeroForm Θ5 hΘ5)
        (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 1 (coordOneForm p5 hp5)))).1 0 (fun i ↦ Pi.single i 1) ≠
        (hopfNovikovForm (coordOneForm π5 hπ5)).1 0 (fun i ↦ Pi.single i 1) := by
  let Θ5 : (Fin 5 → ℝ) → ℝ := fun y ↦ y 4
  have hΘ5 : ContDiff ℝ ∞ Θ5 := (contDiff_pi.mp contDiff_id) (4 : Fin 5)
  have hp5 := p5Ex_contDiff 0; have hπ5 := p5Ex_contDiff 1
  have hpdΘ (a : Fin 5) (y : Fin 5 → ℝ) : partialDeriv a Θ5 y = if a = 4 then 1 else 0 := by
    dsimp only [Θ5]; split_ifs with h
    · subst h; exact partialDeriv_coord_self _ _
    · exact partialDeriv_coord_of_ne h y
  have hsplit : coordOneForm (p5Ex 1) hπ5 =
      coordOneForm (p5Ex 0) hp5 + mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 0 (coordZeroForm Θ5 hΘ5) := by
    apply Subtype.ext; ext y v
    have hd : (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 0 (coordZeroForm Θ5 hΘ5)).1 y v =
        (NormedSpace.fromTangentSpace y (v 0)) 4 := by
      rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl, mextDerivₗ_coordZeroForm_apply]
      exact congrArg (· (NormedSpace.fromTangentSpace y (v 0)))
        (ContinuousLinearMap.proj (R := ℝ) (4 : Fin 5)).fderiv
    rw [coordOneForm_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, coordOneForm_apply, hd, Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    rw [show p5Ex 1 y (Fin.last 4) = 1 from rfl, show p5Ex 0 y (Fin.last 4) = 0 from rfl]
    simp only [zero_mul, add_zero, one_mul]; congr 1
  have h0 : (hopfNovikovForm (coordOneForm (p5Ex 0) hp5)).1 0 (fun i ↦ Pi.single i 1) = 0 := by
    rw [hopfNovikov5_cylinder_eq (fun _ ↦ 0) contDiff_const pEx pEx_contDiff (p5Ex 0) hp5
      (fun y j ↦ by rw [partialDeriv_const, zero_add]; fin_cases j <;> rfl)
      (fun y ↦ by rw [partialDeriv_const]; rfl) 0, partialDeriv_const, zero_mul]
  have hadd : (hopfNovikovForm (coordOneForm (p5Ex 1) hπ5)).1 0 (fun i ↦ Pi.single i 1) =
      (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 4 (wznFourForm (coordZeroForm Θ5 hΘ5)
        (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 1 (coordOneForm (p5Ex 0) hp5)))).1 0
          (fun i ↦ Pi.single i 1) := by
    have h := congrArg (fun φ ↦ φ.1 0 (fun i ↦ Pi.single i 1))
      (hopfNovikovForm_add_exact_eq_mextDerivₗ_wznFourForm
        (coordOneForm (p5Ex 0) hp5) (coordZeroForm Θ5 hΘ5))
    rw [← hsplit] at h
    change _ = (hopfNovikovForm (coordOneForm (p5Ex 0) hp5)).1 0 (fun i ↦ Pi.single i 1) +
      (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 4 (wznFourForm (coordZeroForm Θ5 hΘ5)
        (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 1 (coordOneForm (p5Ex 0) hp5)))).1 0
          (fun i ↦ Pi.single i 1) at h
    linarith
  have hhopf2 : (hopfNovikovForm (coordOneForm (p5Ex 1) hπ5)).1 0 (fun i ↦ Pi.single i 1) = 2 := by
    rw [hopfNovikov5_cylinder_eq Θ5 hΘ5 pEx pEx_contDiff (p5Ex 1) hπ5
      (fun y j ↦ by
        rw [hpdΘ j.castSucc y, ite_eq_right_iff.mpr fun h ↦
          absurd (by exact h : j.castSucc = Fin.last 4) (Fin.castSucc_ne_last j), zero_add]
        fin_cases j <;> rfl)
      (fun y ↦ by rw [hpdΘ 4 y, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; rfl) 0,
      hpdΘ 4 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      show (fun i : Fin 4 ↦ (0 : Fin 5 → ℝ) i.castSucc) = 0 from rfl, pEx_dualContract_curl4]
    norm_num
  have hpaper1 : (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 4 (wznFourFormPaper (coordZeroForm Θ5 hΘ5)
      (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 1 (coordOneForm (p5Ex 0) hp5)))).1 0
      (fun i ↦ Pi.single i 1) = 1 := by
    rw [wznFourFormPaper_def, map_smul]; change (1 / 2 : ℝ) * (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 4
      (wznFourForm (coordZeroForm Θ5 hΘ5) (mextDerivₗ 𝓘(ℝ, Fin 5 → ℝ) 1
        (coordOneForm (p5Ex 0) hp5)))).1 0 (fun i ↦ Pi.single i 1) = 1
    rw [← hadd, hhopf2]; norm_num
  refine ⟨Θ5, hΘ5, p5Ex 0, p5Ex 1, hp5, hπ5, fun y μ ↦ by
    rw [hpdΘ μ y]; fin_cases μ <;> dsimp only [p5Ex] <;> norm_num, hadd.symm, hhopf2, hpaper1, ?_⟩
  rw [hhopf2, hpaper1]; norm_num

/-- **Erratum 7 witness 2 (`main.tex:669`)**: shifting `Θ ↦ Θ + 1` in
`wznActionDensityPaper` (`k/8` on `Θ (Ω ∧ Ω)`) gives `1/4 ≠ 1 = (1/2) div4 (helicityCurrent p)`,
whereas `wznActionDensity` (`k/2` on `Θ (Ω ∧ Ω)`) matches `1`. -/
theorem erratum_wzn_action_factor :
    ∃ (P Θ : (Fin 4 → ℝ) → ℝ) (p : (Fin 4 → ℝ) → Fin 4 → ℝ),
      ContDiff ℝ ∞ p ∧
      wznActionDensity P (fun y ↦ Θ y + 1) (curl4 p) 1 0 -
          wznActionDensity P Θ (curl4 p) 1 0 = (1 / 2 : ℝ) * div4 (helicityCurrent p) 0 ∧
      (1 / 2 : ℝ) * div4 (helicityCurrent p) 0 = 1 ∧
      wznActionDensityPaper P (fun y ↦ Θ y + 1) (curl4 p) 1 0 -
          wznActionDensityPaper P Θ (curl4 p) 1 0 = 1 / 4 ∧
      wznActionDensityPaper P (fun y ↦ Θ y + 1) (curl4 p) 1 0 -
          wznActionDensityPaper P Θ (curl4 p) 1 0 ≠
        (1 / 2 : ℝ) * div4 (helicityCurrent p) 0 := by
  have hdiv1 : (1 / 2 : ℝ) * div4 (helicityCurrent pEx) 0 = 1 := by
    have h2 := dualContract_curl4_eq_two_mul_div4_helicityCurrent
      (pEx_contDiff.contDiffAt (x := 0) |>.of_le (by simp))
    rw [pEx_dualContract_curl4] at h2; linarith
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, pEx, pEx_contDiff,
    global_gauge_shift_helicity _ _ 1 (pEx_contDiff.contDiffAt (x := 0) |>.of_le (by simp)),
    hdiv1, ?_, ?_⟩
  · simp only [wznActionDensityPaper_apply, pEx_dualContract_curl4]; norm_num
  · rw [hdiv1]; simp only [wznActionDensityPaper_apply, pEx_dualContract_curl4]; norm_num

/-- **Noether divergence & `Θ`-variation (`main.tex:688-689`)**: varying `wznActionDensity`
with respect to `Θ ↦ Θ + s • δΘ` gives coefficient `(k/4) Ω_{μν} {}^*Ω^{μν}`. -/
theorem wznActionDensity_theta_variation_coeff (P Θ δΘ : (Fin 4 → ℝ) → ℝ)
    (Ω : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (k : ℝ) (x : Fin 4 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ wznActionDensity P (fun y ↦ Θ y + s * δΘ y) Ω k x)
      ((k / 4 : ℝ) * dualContract (Ω x) (Ω x) * δΘ x) 0 := by
  convert ((hasDerivAt_id (0 : ℝ)).const_mul
    ((k / 4 : ℝ) * dualContract (Ω x) (Ω x) * δΘ x)).const_add
    (-P x + (k / 4 : ℝ) * Θ x * dualContract (Ω x) (Ω x)) using 1
  · ext s; simp only [wznActionDensity_apply, id_eq]; ring
  · ring

/-- Divergence of `noetherCurrent` for `π = p`: `∂_μ I^μ = ∂_μ n^μ + (k/4) Ω_{μν} {}^*Ω^{μν}`
(`main.tex:688-689`). -/
theorem div4_noetherCurrent_eq {n p : (Fin 4 → ℝ) → Fin 4 → ℝ} (k : ℝ) {x : Fin 4 → ℝ}
    (hn : DifferentiableAt ℝ n x) (hp : ContDiffAt ℝ 2 p x) :
    div4 (noetherCurrent n p k) x =
      div4 n x + (k / 4 : ℝ) * dualContract (curl4 p x) (curl4 p x) := by
  have hpi := contDiffAt_pi.mp hp
  have hhi (μ : Fin 4) : DifferentiableAt ℝ (fun y ↦ helicityCurrent p y μ) x := by
    simp_rw [helicityCurrent_apply]
    exact DifferentiableAt.fun_sum fun ν _ ↦ DifferentiableAt.fun_sum fun l _ ↦
      DifferentiableAt.fun_sum fun s _ ↦ (((hpi ν).differentiableAt (by simp)).fun_mul
        (differentiableAt_partialDeriv (hpi s) l)).const_mul _
  rw [div4_apply, div4_apply, Finset.sum_congr rfl fun μ _ ↦ by
    rw [show (fun y ↦ noetherCurrent n p k y μ) = fun y ↦ n y μ + (k / 2) * helicityCurrent p y μ
        from funext fun y ↦ noetherCurrent_apply n p k y μ,
      partialDeriv_add μ ((differentiableAt_pi.mp hn) μ) ((hhi μ).const_mul _),
      partialDeriv_const_mul],
    Finset.sum_add_distrib, ← Finset.mul_sum, ← div4_apply (helicityCurrent p) x,
    dualContract_curl4_eq_two_mul_div4_helicityCurrent hp]; ring

private theorem differentiableAt_dualTensor_curl4 {p : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p x) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ dualTensor (curl4 p y) μ ν) x := by
  have hpi := contDiffAt_pi.mp hp; simp_rw [dualTensor_apply, curl4_apply]
  exact (DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_sum fun s _ ↦
    ((differentiableAt_partialDeriv (hpi s) l).sub
      (differentiableAt_partialDeriv (hpi l) s)).const_mul _).const_mul _

/-- **Bianchi identity for `dualTensor (curl4 p)`**: `∑ μ, ∂_μ {}^*Ω^{μν} = 0` for `C^2` `p`. -/
theorem div_dualTensor_curl4_eq_zero {p : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p x) (ν : Fin 4) :
    ∑ μ : Fin 4, partialDeriv μ (fun y ↦ dualTensor (curl4 p y) μ ν) x = 0 := by
  have hpi := contDiffAt_pi.mp hp; have hdp (a b : Fin 4) := differentiableAt_partialDeriv (hpi b) a
  have hμ (μ : Fin 4) : partialDeriv μ (fun y ↦ dualTensor (curl4 p y) μ ν) x = (1 / 2 : ℝ) *
      ((∑ l, ∑ s, leviCivita4 μ ν l s * partialDeriv μ (partialDeriv l (fun y ↦ p y s)) x) -
        ∑ l, ∑ s, leviCivita4 μ ν l s * partialDeriv μ (partialDeriv s (fun y ↦ p y l)) x) := by
    simp_rw [dualTensor_apply, curl4_apply]
    rw [partialDeriv_const_mul, show (fun y ↦ ∑ l, ∑ s, leviCivita4 μ ν l s *
        (partialDeriv l (fun z ↦ p z s) y - partialDeriv s (fun z ↦ p z l) y)) = fun y ↦
        ∑ t : Fin 4 × Fin 4, leviCivita4 μ ν t.1 t.2 * (partialDeriv t.1 (fun z ↦ p z t.2) y -
          partialDeriv t.2 (fun z ↦ p z t.1) y) from funext fun _ ↦ by
        simp only [Fintype.sum_prod_type],
      partialDeriv_finset_sum Finset.univ μ fun t _ ↦
        ((hdp t.1 t.2).fun_sub (hdp t.2 t.1)).const_mul _]
    simp only [Fintype.sum_prod_type]; simp_rw [partialDeriv_const_mul,
      partialDeriv_sub μ (hdp _ _) (hdp _ _), mul_sub, Finset.sum_sub_distrib]; ring
  simp_rw [hμ, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [sum3_leviCivita4_sym01 ν fun a b c ↦ by rw [partialDeriv_comm (hpi c) a b],
    sum3_leviCivita4_sym02 ν fun a b c ↦ by rw [partialDeriv_comm (hpi b) a c], sub_zero, mul_zero]

private theorem sum_div_dualTensor_curl4_mul {p : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p x) (f : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      partialDeriv μ (fun y ↦ dualTensor (curl4 p y) μ ν) x * f ν) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun ν _ ↦ by
    rw [← Finset.sum_mul, div_dualTensor_curl4_eq_zero hp ν, zero_mul]

/-- **Divergence-free WZN flow deformation (`main.tex:692`)**:
`∂_μ 𝒥^μ = ∂_μ n^μ` where `𝒥^μ = n^μ + k {}^*Ω^{μν} ∂_ν Θ`. -/
theorem div4_flowFieldWZN_eq_div4 {n p : (Fin 4 → ℝ) → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ}
    (k : ℝ) {x : Fin 4 → ℝ} (hn : DifferentiableAt ℝ n x) (hp : ContDiffAt ℝ 2 p x)
    (hΘ : ContDiffAt ℝ 2 Θ x) :
    div4 (flowFieldWZN n (curl4 p) Θ k) x = div4 n x := by
  have hdt := differentiableAt_dualTensor_curl4 hp; have hdΘ := differentiableAt_partialDeriv hΘ
  rw [div4_apply, div4_apply]
  have hμ (μ : Fin 4) : partialDeriv μ (fun y ↦ flowFieldWZN n (curl4 p) Θ k y μ) x =
      partialDeriv μ (fun y ↦ n y μ) x + k * ∑ ν,
        (partialDeriv μ (fun y ↦ dualTensor (curl4 p y) μ ν) x * partialDeriv ν Θ x +
          dualTensor (curl4 p x) μ ν * partialDeriv μ (partialDeriv ν Θ) x) := by
    simp_rw [flowFieldWZN_apply]
    rw [partialDeriv_add μ ((differentiableAt_pi.mp hn) μ) ((DifferentiableAt.fun_sum fun ν _ ↦
      (hdt μ ν).fun_mul (hdΘ ν)).const_mul _), partialDeriv_const_mul,
      partialDeriv_finset_sum Finset.univ μ fun ν _ ↦ (hdt μ ν).fun_mul (hdΘ ν)]
    congr 2; exact Finset.sum_congr rfl fun ν _ ↦ partialDeriv_mul μ (hdt μ ν) (hdΘ ν)
  have hs := sum_dualTensor_swap (curl4 p x) fun μ ν ↦ partialDeriv μ (partialDeriv ν Θ) x
  rw [Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
    by rw [partialDeriv_comm hΘ ν μ]] at hs
  simp_rw [hμ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_div_dualTensor_curl4_mul hp, zero_add]
  rw [show (∑ μ, ∑ ν, dualTensor (curl4 p x) μ ν * partialDeriv μ (partialDeriv ν Θ) x) = 0
    by linarith, mul_zero, add_zero]

/-- Derivative of `wznActionDensity` under `p ↦ p + s • δp` at `s = 0`. -/
theorem hasDerivAt_wznActionDensity_pi (P Θ : (Fin 4 → ℝ) → ℝ)
    (p δp : (Fin 4 → ℝ) → Fin 4 → ℝ) (k : ℝ) (x : Fin 4 → ℝ)
    (hp : DifferentiableAt ℝ p x) (hδp : DifferentiableAt ℝ δp x) :
    HasDerivAt (fun s : ℝ ↦ wznActionDensity P Θ (curl4 (fun y μ ↦ p y μ + s * δp y μ)) k x)
      ((k / 2 : ℝ) * Θ x * dualContract (curl4 p x) (curl4 δp x)) 0 := by
  have hcurl (s : ℝ) :
      curl4 (fun y μ ↦ p y μ + s * δp y μ) x = fun a b ↦ curl4 p x a b + s * curl4 δp x a b := by
    ext a b; simp only [curl4_apply]
    rw [partialDeriv_add a ((differentiableAt_pi.mp hp) b)
        (((differentiableAt_pi.mp hδp) b).const_mul s),
      partialDeriv_add b ((differentiableAt_pi.mp hp) a)
        (((differentiableAt_pi.mp hδp) a).const_mul s),
      partialDeriv_const_mul, partialDeriv_const_mul]; ring
  have hdc (s : ℝ) : dualContract (curl4 (fun y μ ↦ p y μ + s * δp y μ) x)
      (curl4 (fun y μ ↦ p y μ + s * δp y μ) x) = dualContract (curl4 p x) (curl4 p x) +
        (2 * dualContract (curl4 p x) (curl4 δp x)) * s +
        dualContract (curl4 δp x) (curl4 δp x) * (s * s) := by
    have hsplit (A₁ A₂ B₁ B₂ : Fin 4 → Fin 4 → ℝ) :
        dualContract (fun a b ↦ A₁ a b + s * A₂ a b) (fun a b ↦ B₁ a b + s * B₂ a b) =
          dualContract A₁ B₁ + s * dualContract A₁ B₂ + s * dualContract A₂ B₁ +
            s * s * dualContract A₂ B₂ := by
      simp only [dualContract_apply, dualTensor_apply, Finset.mul_sum, Finset.sum_add_distrib,
        mul_add, add_mul, mul_left_comm, mul_assoc]; ring
    rw [hcurl, hsplit, dualContract_symm (curl4 δp x) (curl4 p x)]; ring
  have hid := hasDerivAt_id (0 : ℝ)
  convert (((hid.const_mul ((k / 2 : ℝ) * Θ x * dualContract (curl4 p x) (curl4 δp x))).const_add
    (-P x + (k / 4 : ℝ) * Θ x * dualContract (curl4 p x) (curl4 p x))).add
    ((hid.mul hid).const_mul ((k / 4 : ℝ) * Θ x * dualContract (curl4 δp x) (curl4 δp x))))
    using 1
  · ext s; simp only [wznActionDensity_apply, hdc, Pi.add_apply, Pi.mul_apply, id_eq]; ring
  · simp only [id_eq, mul_one, mul_zero, add_zero]

/-- **Euler–Lagrange `π`-variation (`main.tex:691-692`)**: adding `n^μ δp_μ` from `-P` and
`(k/2) Θ Ω ⋅ {}^*(curl4 δp)` from `wznActionDensity` equals
`pair4 (flowFieldWZN n (curl4 p) Θ k) δp` plus an exact 4-divergence `div4`. -/
theorem wznActionDensity_pi_variation_flowFieldWZN (n p δp : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (Θ : (Fin 4 → ℝ) → ℝ) (k : ℝ) (x : Fin 4 → ℝ)
    (hp : ContDiffAt ℝ 2 p x) (hδp : DifferentiableAt ℝ δp x) (hΘ : DifferentiableAt ℝ Θ x) :
    pair4 (n x) (δp x) + (k / 2 : ℝ) * Θ x * dualContract (curl4 p x) (curl4 δp x) =
      pair4 (flowFieldWZN n (curl4 p) Θ k x) (δp x) +
        div4 (fun y μ ↦ k * ∑ ν : Fin 4, Θ y * dualTensor (curl4 p y) μ ν * δp y ν) x := by
  have hdt := differentiableAt_dualTensor_curl4 hp; have hδpi := differentiableAt_pi.mp hδp
  have hdiv : div4 (fun y μ ↦ k * ∑ ν : Fin 4, Θ y * dualTensor (curl4 p y) μ ν * δp y ν) x =
      k * ∑ μ, ∑ ν, (partialDeriv μ Θ x * dualTensor (curl4 p x) μ ν * δp x ν +
        Θ x * partialDeriv μ (fun y ↦ dualTensor (curl4 p y) μ ν) x * δp x ν +
        Θ x * dualTensor (curl4 p x) μ ν * partialDeriv μ (fun y ↦ δp y ν) x) := by
    rw [div4_apply]; simp_rw [partialDeriv_const_mul, ← Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [partialDeriv_finset_sum Finset.univ μ fun ν _ ↦ (hΘ.fun_mul (hdt μ ν)).fun_mul (hδpi ν)]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [partialDeriv_mul μ (hΘ.fun_mul (hdt μ ν)) (hδpi ν), partialDeriv_mul μ hΘ (hdt μ ν)]
      ring
  have hbianchi : (∑ μ, ∑ ν, Θ x * partialDeriv μ (fun y ↦ dualTensor (curl4 p y) μ ν) x *
      δp x ν) = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_div_dualTensor_curl4_mul hp, mul_zero]
  have hdc_ibp : dualContract (curl4 p x) (curl4 δp x) = 2 * ∑ μ, ∑ ν,
      dualTensor (curl4 p x) μ ν * partialDeriv μ (fun y ↦ δp y ν) x := by
    rw [dualContract_symm, dualContract_apply]
    simp_rw [curl4_apply, sub_mul, Finset.sum_sub_distrib]
    have hs := sum_dualTensor_swap (curl4 p x) fun μ ν ↦ partialDeriv μ (fun y ↦ δp y ν) x
    simp_rw [mul_comm (dualTensor (curl4 p x) _ _)] at hs; rw [hs, sub_neg_eq_add, ← two_mul]
    congr 1; exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _
  have hflow_ibp : (∑ μ, ∑ ν, partialDeriv μ Θ x * dualTensor (curl4 p x) μ ν * δp x ν) =
      -∑ μ, ∑ ν, dualTensor (curl4 p x) μ ν * partialDeriv ν Θ x * δp x μ := by
    have hs := sum_dualTensor_swap (curl4 p x) fun μ ν ↦ δp x μ * partialDeriv ν Θ x
    refine (Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_).trans
      (hs.trans (congrArg Neg.neg (Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun ν _ ↦ ?_))) <;> ring
  rw [hdiv]; simp_rw [Finset.sum_add_distrib, hbianchi, add_zero, hflow_ibp,
    show (∑ μ, ∑ ν, Θ x * dualTensor (curl4 p x) μ ν * partialDeriv μ (fun y ↦ δp y ν) x) =
      Θ x * ∑ μ, ∑ ν, dualTensor (curl4 p x) μ ν * partialDeriv μ (fun y ↦ δp y ν) x by
      simp_rw [mul_assoc, ← Finset.mul_sum], hdc_ibp]
  simp only [pair4_def, flowFieldWZN_apply, add_mul, Finset.sum_add_distrib,
    show (∑ μ, (k * ∑ ν, dualTensor (curl4 p x) μ ν * partialDeriv ν Θ x) * δp x μ) =
      k * ∑ μ, ∑ ν, dualTensor (curl4 p x) μ ν * partialDeriv ν Θ x * δp x μ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]]
  ring

end WZNFunctional

end Papers.arxiv_2403_19909
