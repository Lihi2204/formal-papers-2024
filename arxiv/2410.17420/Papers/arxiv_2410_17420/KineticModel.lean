module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Conte, Romina Travaglini, "A
   kinetic derivation of spatial distributed models for tumor-immune system interactions",
   arXiv:2410.17420 (v1), https://arxiv.org/abs/2410.17420, DOI:
   https://doi.org/10.1016/j.chaos.2025.116969. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Kinetic Transport Equations for Tumor--Immune System Interactions

Section 2 (`Manuscript.tex:148-302`, `arXiv:2410.17420v1`) of Conte--Travaglini (2024).

- **Main declarations:** activity intervals (`activitySet`, `activeSet`, `passiveSet`),
  velocity/activity moments, turning operators (`turnOp`, `noMemoryTurnOp`, `pearsonWalkKernel`),
  Boltzmann collision/interaction operators (`collOp`, `interOp`), `IsConservativeKineticSol`,
  `IsProliferativeKineticSol`, and immune mass conservation (`conservative_immune_local_balance`,
  `conservative_immune_total_mass_constant`).
- **Source correspondence:** `\eqref{macro_dens}`--`\eqref{case2_Boltz}` and `\eqref{I_const}`.
- **Formalization notes:** All definitions, theorems, and `UnitSphere 2` / `UnitSphere 3`
  non-vacuity witnesses depend solely on standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_17420

open MeasureTheory Metric Set Filter Topology
open scoped InnerProductSpace Topology

/-! ### 1. Activity Domains, Velocity Space, and Macroscopic Moments -/
section DomainsAndMoments
/-- Biological activity interval `[-1, 1]`. -/
def activitySet : Set ℝ := Set.Icc (-1) 1
theorem activitySet_def : activitySet = Set.Icc (-1 : ℝ) 1 := by rw [activitySet]
@[simp] theorem mem_activitySet_iff {u} : u ∈ activitySet ↔ -1 ≤ u ∧ u ≤ 1 :=
  activitySet_def ▸ Iff.rfl
@[simp] theorem measurableSet_activitySet : MeasurableSet activitySet :=
  activitySet_def ▸ measurableSet_Icc
/-- Active immune activity subinterval `[0, 1]`. -/
def activeSet : Set ℝ := Set.Icc 0 1
theorem activeSet_def : activeSet = Set.Icc (0 : ℝ) 1 := by rw [activeSet]
@[simp] theorem mem_activeSet_iff {u} : u ∈ activeSet ↔ 0 ≤ u ∧ u ≤ 1 := activeSet_def ▸ Iff.rfl
@[simp] theorem measurableSet_activeSet : MeasurableSet activeSet :=
  activeSet_def ▸ measurableSet_Icc
/-- Passive immune activity subinterval `[-1, 0]`. -/
def passiveSet : Set ℝ := Set.Icc (-1) 0
theorem passiveSet_def : passiveSet = Set.Icc (-1 : ℝ) 0 := by rw [passiveSet]
@[simp] theorem mem_passiveSet_iff {u} : u ∈ passiveSet ↔ -1 ≤ u ∧ u ≤ 0 :=
  passiveSet_def ▸ Iff.rfl
@[simp] theorem measurableSet_passiveSet : MeasurableSet passiveSet :=
  passiveSet_def ▸ measurableSet_Icc
theorem activeSet_subset_activitySet : activeSet ⊆ activitySet :=
  activeSet_def ▸ activitySet_def ▸ Set.Icc_subset_Icc (by norm_num) le_rfl
theorem passiveSet_subset_activitySet : passiveSet ⊆ activitySet :=
  passiveSet_def ▸ activitySet_def ▸ Set.Icc_subset_Icc le_rfl (by norm_num)
theorem setIntegral_activitySet_eq_passive_add_active {g : ℝ → ℝ}
    (hg : IntegrableOn g activitySet volume) :
    ∫ u in activitySet, g u = (∫ u in passiveSet, g u) + ∫ u in activeSet, g u := by
  have hu : Ico (-1 : ℝ) 0 ∪ activeSet = activitySet := by
    ext u; simp only [mem_union, mem_Ico, mem_activeSet_iff, mem_activitySet_iff]
    exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> exact ⟨by linarith, by linarith⟩,
      fun ⟨a, b⟩ ↦ (lt_or_ge u 0).imp (⟨a, ·⟩) (⟨·, b⟩)⟩
  rw [← hu] at hg ⊢
  rw [setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2,
    (mem_activeSet_iff.mp h2).1]) measurableSet_activeSet (hg.mono_set subset_union_left)
    (hg.mono_set subset_union_right), passiveSet_def, ← setIntegral_congr_set Ico_ae_eq_Icc]

section ActivityDist
variable {V X : Type*}
/-- Active immune distribution predicate (`f = 0` on `[-1, 0)`). -/
def IsActiveActivityDist (f : X → V → ℝ → ℝ) : Prop := ∀ x v u, u ∈ Ico (-1 : ℝ) 0 → f x v u = 0
theorem isActiveActivityDist_def (f : X → V → ℝ → ℝ) : IsActiveActivityDist f =
    (∀ x v u, u ∈ Ico (-1 : ℝ) 0 → f x v u = 0) := by rw [IsActiveActivityDist]
@[simp] theorem isActiveActivityDist_iff {f : X → V → ℝ → ℝ} : IsActiveActivityDist f ↔
    ∀ x v u, u ∈ Ico (-1 : ℝ) 0 → f x v u = 0 := (isActiveActivityDist_def f).to_iff
/-- Passive immune distribution predicate (`f = 0` on `(0, 1]`). -/
def IsPassiveActivityDist (f : X → V → ℝ → ℝ) : Prop := ∀ x v u, u ∈ Ioc (0 : ℝ) 1 → f x v u = 0
theorem isPassiveActivityDist_def (f : X → V → ℝ → ℝ) : IsPassiveActivityDist f =
    (∀ x v u, u ∈ Ioc (0 : ℝ) 1 → f x v u = 0) := by rw [IsPassiveActivityDist]
@[simp] theorem isPassiveActivityDist_iff {f : X → V → ℝ → ℝ} : IsPassiveActivityDist f ↔
    ∀ x v u, u ∈ Ioc (0 : ℝ) 1 → f x v u = 0 := (isPassiveActivityDist_def f).to_iff
/-- Piecewise active immune distribution vanishing on `[-1, 0]`. -/
def mkActiveDist (f : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) : ℝ := if 0 < u then f x v u else 0
theorem mkActiveDist_def (f : X → V → ℝ → ℝ) :
    mkActiveDist f = fun x v u ↦ if 0 < u then f x v u else 0 := by funext x v u; rw [mkActiveDist]
@[simp] theorem mkActiveDist_apply (f : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) :
    mkActiveDist f x v u = if 0 < u then f x v u else 0 := by rw [mkActiveDist_def]
/-- Piecewise passive immune distribution vanishing on `[0, 1]`. -/
def mkPassiveDist (f : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) : ℝ := if u < 0 then f x v u else 0
theorem mkPassiveDist_def (f : X → V → ℝ → ℝ) :
    mkPassiveDist f = fun x v u ↦ if u < 0 then f x v u else 0 := by
  funext x v u; rw [mkPassiveDist]
@[simp] theorem mkPassiveDist_apply (f : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) :
    mkPassiveDist f x v u = if u < 0 then f x v u else 0 := by rw [mkPassiveDist_def]
theorem isActiveActivityDist_mkActiveDist (f : X → V → ℝ → ℝ) :
    IsActiveActivityDist (mkActiveDist f) := fun _ _ _ hu ↦ by
  simp only [mkActiveDist_apply]; exact ite_eq_right_iff.mpr fun _ ↦ by linarith [hu.2]
theorem isPassiveActivityDist_mkPassiveDist (f : X → V → ℝ → ℝ) :
    IsPassiveActivityDist (mkPassiveDist f) := fun _ _ _ hu ↦ by
  simp only [mkPassiveDist_apply]; exact ite_eq_right_iff.mpr fun _ ↦ by linarith [hu.1]
theorem setIntegral_activitySet_of_isActive {f : X → V → ℝ → ℝ} (hf : IsActiveActivityDist f)
    {x : X} {v : V} (h : IntegrableOn (f x v) activitySet) :
    ∫ u in activitySet, f x v u = ∫ u in activeSet, f x v u := by
  rw [setIntegral_activitySet_eq_passive_add_active h, passiveSet_def, ← setIntegral_congr_set
    Ico_ae_eq_Icc, setIntegral_eq_zero_of_forall_eq_zero (isActiveActivityDist_iff.mp hf x v),
    zero_add]
theorem setIntegral_activitySet_of_isPassive {f : X → V → ℝ → ℝ} (hf : IsPassiveActivityDist f)
    {x : X} {v : V} (h : IntegrableOn (f x v) activitySet) :
    ∫ u in activitySet, f x v u = ∫ u in passiveSet, f x v u := by
  rw [setIntegral_activitySet_eq_passive_add_active h, activeSet_def, ← setIntegral_congr_set
    Ioc_ae_eq_Icc, setIntegral_eq_zero_of_forall_eq_zero (isPassiveActivityDist_iff.mp hf x v),
    add_zero]
end ActivityDist

variable {V X : Type*} [MeasurableSpace V]
/-- Product measure `μV × (volume ⌊ [-1, 1])` on velocity-activity space. -/
def velActMeasure (μV : Measure V) : Measure (V × ℝ) := μV.prod (volume.restrict activitySet)
theorem velActMeasure_def (μV : Measure V) :
    velActMeasure μV = μV.prod (volume.restrict activitySet) := by rw [velActMeasure]
instance instIsFiniteMeasureVelActMeasure (μV : Measure V) [IsFiniteMeasure μV] :
    IsFiniteMeasure (velActMeasure μV) := by
  have : IsFiniteMeasure (volume.restrict activitySet) :=
    activitySet_def ▸ isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  rw [velActMeasure_def]; infer_instance

variable (μV : Measure V)
/-- Activity-level density `p(x, u) = ∫_V f(x, v, u) dμV(v)`. -/
def activityDensity (f : X → V → ℝ → ℝ) (x : X) (u : ℝ) : ℝ := ∫ v, f x v u ∂μV
theorem activityDensity_def (f : X → V → ℝ → ℝ) :
    activityDensity μV f = fun x u ↦ ∫ v, f x v u ∂μV := by funext x u; rw [activityDensity]
@[simp] theorem activityDensity_apply (f : X → V → ℝ → ℝ) (x : X) (u : ℝ) :
    activityDensity μV f x u = ∫ v, f x v u ∂μV := by rw [activityDensity_def]
/-- Macroscopic cellular density `n(x) = ∫_V ∫_{-1}^1 f(x, v, u) du dμV(v)`. -/
def macroDensity (f : X → V → ℝ → ℝ) (x : X) : ℝ := ∫ v, (∫ u in activitySet, f x v u) ∂μV
theorem macroDensity_def (f : X → V → ℝ → ℝ) : macroDensity μV f =
    fun x ↦ ∫ v, (∫ u in activitySet, f x v u) ∂μV := by funext x; rw [macroDensity]
@[simp] theorem macroDensity_apply (f : X → V → ℝ → ℝ) (x : X) :
    macroDensity μV f x = ∫ v, (∫ u in activitySet, f x v u) ∂μV := by rw [macroDensity_def]
theorem macroDensity_eq_integral_activityDensity [SFinite μV] (f : X → V → ℝ → ℝ) (x : X)
    (hf : Integrable (Function.uncurry (f x)) (velActMeasure μV)) :
    macroDensity μV f x = ∫ u in activitySet, activityDensity μV f x u := by
  rw [velActMeasure_def] at hf; rw [macroDensity_apply, integral_integral_swap hf]; rfl
theorem macroDensity_eq_prod_integral [SFinite μV] (f : X → V → ℝ → ℝ) (x : X)
    (hf : Integrable (Function.uncurry (f x)) (velActMeasure μV)) :
    macroDensity μV f x = ∫ p : V × ℝ, f x p.1 p.2 ∂velActMeasure μV := by
  rw [velActMeasure_def] at hf ⊢
  rw [macroDensity_apply]; exact (integral_prod (Function.uncurry (f x)) hf).symm
/-- Macroscopic velocity flux `∫_V (∫_{-1}^1 f(x, v, u) du) v dμV(v) ∈ ℝⁿ`. -/
def macroFlux {n : ℕ} (vel : V → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := ∫ v, (∫ u in activitySet, f x v u) • vel v ∂μV
theorem macroFlux_def {n : ℕ} (vel : V → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) : macroFlux μV vel f =
    fun x ↦ ∫ v, (∫ u in activitySet, f x v u) • vel v ∂μV := by funext x; rw [macroFlux]
@[simp] theorem macroFlux_apply {n : ℕ} (vel : V → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    macroFlux μV vel f x = ∫ v, (∫ u in activitySet, f x v u) • vel v ∂μV := by rw [macroFlux_def]
theorem macroFlux_eq_prod_integral {n : ℕ} [SFinite μV] (vel : V → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hf : Integrable (fun p : V × ℝ ↦ f x p.1 p.2 • vel p.1) (velActMeasure μV)) :
    macroFlux μV vel f x = ∫ p : V × ℝ, f x p.1 p.2 • vel p.1 ∂velActMeasure μV := by
  rw [velActMeasure_def] at hf ⊢; simp_rw [macroFlux_apply, ← integral_smul_const]
  exact (integral_prod (fun p : V × ℝ ↦ f x p.1 p.2 • vel p.1) hf).symm
end DomainsAndMoments

/-! ### 2. Turning Operator and Symmetric Kernel First Moments -/
section TurningOperator
variable {V X : Type*} [MeasurableSpace V] (μV : Measure V)
/-- General velocity-jump turning operator `L[f](x, v, u)`. -/
def turnOp (lam : X → V → ℝ) (T : X → V → V → ℝ) (f : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) :
    ℝ := (∫ v', lam x v' * T x v v' * f x v' u ∂μV) - (∫ v'', lam x v * T x v'' v * f x v u ∂μV)
theorem turnOp_def (lam : X → V → ℝ) (T : X → V → V → ℝ) (f : X → V → ℝ → ℝ) :
    turnOp μV lam T f = fun x v u ↦ (∫ v', lam x v' * T x v v' * f x v' u ∂μV) -
      (∫ v'', lam x v * T x v'' v * f x v u ∂μV) := by funext x v u; rw [turnOp]
@[simp] theorem turnOp_apply (lam : X → V → ℝ) (T : X → V → V → ℝ) (f : X → V → ℝ → ℝ) (x : X)
    (v : V) (u : ℝ) : turnOp μV lam T f x v u = (∫ v', lam x v' * T x v v' * f x v' u ∂μV) -
      (∫ v'', lam x v * T x v'' v * f x v u ∂μV) := by rw [turnOp_def]
/-- No-memory turning operator `λ(x) [T₀(x, v) p(x, u) - f(x, v, u)]`. -/
def noMemoryTurnOp (lam : X → ℝ) (T0 : X → V → ℝ) (f : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) :
    ℝ := lam x * (T0 x v * activityDensity μV f x u - f x v u)
theorem noMemoryTurnOp_def (lam : X → ℝ) (T0 : X → V → ℝ) (f : X → V → ℝ → ℝ) : noMemoryTurnOp μV
    lam T0 f = fun x v u ↦ lam x * (T0 x v * activityDensity μV f x u - f x v u) := by
  funext x v u; rw [noMemoryTurnOp]
@[simp] theorem noMemoryTurnOp_apply (lam : X → ℝ) (T0 : X → V → ℝ) (f : X → V → ℝ → ℝ) (x : X)
    (v : V) (u : ℝ) : noMemoryTurnOp μV lam T0 f x v u =
      lam x * (T0 x v * activityDensity μV f x u - f x v u) := by rw [noMemoryTurnOp_def]
theorem turnOp_eq_noMemoryTurnOp {lam : X → V → ℝ} {lam₀ : X → ℝ} {T : X → V → V → ℝ}
    {T0 : X → V → ℝ} (f : X → V → ℝ → ℝ) {x : X} (v : V) (u : ℝ) (hT : ∀ v', T x v v' = T0 x v)
    (hT' : ∀ v'', T x v'' v = T0 x v'') (hlam : ∀ v', lam x v' = lam₀ x)
    (hnorm : ∫ v'', T0 x v'' ∂μV = 1) :
    turnOp μV lam T f x v u = noMemoryTurnOp μV lam₀ T0 f x v u := by
  rw [turnOp_apply, noMemoryTurnOp_apply, show (fun v' ↦ lam x v' * T x v v' * f x v' u) =
    fun v' ↦ (lam₀ x * T0 x v) * f x v' u from funext fun _ ↦ by rw [hlam, hT, mul_assoc],
    show (fun v'' ↦ lam x v * T x v'' v * f x v u) = fun v'' ↦ T0 x v'' * (lam₀ x * f x v u) from
    funext fun _ ↦ by rw [hlam, hT']; ring, integral_const_mul, integral_mul_const, hnorm, one_mul,
    activityDensity_apply]; ring
theorem noMemoryTurnOp_eq_zero_iff {lam : X → ℝ} {T0 : X → V → ℝ} {f : X → V → ℝ → ℝ}
    {x : X} {v : V} {u : ℝ} (hlam : lam x ≠ 0) :
    noMemoryTurnOp μV lam T0 f x v u = 0 ↔ f x v u = T0 x v * activityDensity μV f x u := by
  rw [noMemoryTurnOp_apply, mul_eq_zero, or_iff_right hlam, sub_eq_zero, eq_comm]
theorem integral_noMemoryTurnOp_eq_zero {lam : X → ℝ} {T0 : X → V → ℝ} {f : X → V → ℝ → ℝ}
    {x : X} {u : ℝ} (hnorm : ∫ v, T0 x v ∂μV = 1) (hf : Integrable (fun v ↦ f x v u) μV) :
    ∫ v, noMemoryTurnOp μV lam T0 f x v u ∂μV = 0 := by
  simp_rw [noMemoryTurnOp_apply]; rw [integral_const_mul, integral_sub
    ((integrable_of_integral_eq_one hnorm).mul_const _) hf, integral_mul_const, hnorm, one_mul,
    activityDensity_apply, sub_self, mul_zero]
/-- Isotropic Pearson-walk turning kernel `|S^{n-1}|⁻¹` on `KineticTransport.UnitSphere n`. -/
def pearsonWalkKernel (n : ℕ) (_ : KineticTransport.UnitSphere n) : ℝ :=
  (KineticTransport.sphereArea n)⁻¹
theorem pearsonWalkKernel_def (n : ℕ) :
    pearsonWalkKernel n = fun _ ↦ (KineticTransport.sphereArea n)⁻¹ := by
  funext _; rw [pearsonWalkKernel]
@[simp] theorem pearsonWalkKernel_apply (n : ℕ) (v : KineticTransport.UnitSphere n) :
    pearsonWalkKernel n v = (KineticTransport.sphereArea n)⁻¹ := by rw [pearsonWalkKernel_def]
theorem pearsonWalkKernel_nonneg {n : ℕ} (hn : 1 ≤ n) (v : KineticTransport.UnitSphere n) :
    0 ≤ pearsonWalkKernel n v :=
  pearsonWalkKernel_apply n v ▸ inv_nonneg.mpr (KineticTransport.sphereArea_pos hn).le
theorem integral_pearsonWalkKernel {n : ℕ} (hn : 1 ≤ n) :
    ∫ v, pearsonWalkKernel n v ∂KineticTransport.sphereMeasure n = 1 := by
  simp_rw [pearsonWalkKernel_apply]; rw [integral_const, smul_eq_mul,
    ← KineticTransport.sphereArea_def, mul_inv_cancel₀ (KineticTransport.sphereArea_pos hn).ne']
/-- Vanishing first moment `∫_{S^{n-1}} q(v) v dσ(v) = 0` for symmetric `q(-v) = q(v)`. -/
theorem integral_symmetric_smul_eq_zero {n : ℕ} {q : KineticTransport.UnitSphere n → ℝ}
    (hq : ∀ v : KineticTransport.UnitSphere n, q ⟨-v.1, mem_sphere_zero_iff_norm.mpr
      ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp v.2))⟩ = q v) :
    ∫ v, q v • v.1 ∂KineticTransport.sphereMeasure n = 0 := by
  let negE := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))
  let me := negE.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hcomp := ((funext fun _ ↦ Subtype.ext (by simp [me]) : (me : KineticTransport.UnitSphere n
    → KineticTransport.UnitSphere n) = negE.unitSphereEquiv) ▸
    KineticTransport.measurePreserving_unitSphereEquiv negE).integral_comp'
    (fun v : KineticTransport.UnitSphere n ↦ q v • v.1)
  have hneg : (fun v ↦ q (me v) • (me v).1) = fun v ↦ -(q v • v.1) := funext fun v ↦ by
    have hm : (me v).1 = -v.1 := by simp [me, negE]
    rw [show q (me v) = q v from (congrArg q (Subtype.ext hm)).trans (hq v), hm, smul_neg]
  rw [hneg, integral_neg] at hcomp
  exact (smul_eq_zero.mp (show (2 : ℝ) • ∫ v, q v • v.1 ∂KineticTransport.sphereMeasure n = 0 by
    rw [two_smul ℝ]; nth_rw 2 [← hcomp]; exact add_neg_cancel _)).resolve_left two_ne_zero
theorem integral_pearsonWalkKernel_smul_eq_zero (n : ℕ) :
    ∫ v, pearsonWalkKernel n v • v.1 ∂KineticTransport.sphereMeasure n = 0 :=
  integral_symmetric_smul_eq_zero fun _ ↦ by simp only [pearsonWalkKernel_apply]
end TurningOperator

/-! ### 3. Collision and Interaction Operators -/
section CollisionAndInteraction
variable {V X : Type*} [MeasurableSpace V] (μV : Measure V)
/-- Average number of newly created cells from a post-collision kernel `ε(v, u)`. -/
def avgCreatedColl (eps : V → ℝ → ℝ) : ℝ := ∫ v, (∫ u in activitySet, eps v u) ∂μV
theorem avgCreatedColl_def :
    avgCreatedColl μV = fun eps ↦ ∫ v, (∫ u in activitySet, eps v u) ∂μV := by
  funext eps; rw [avgCreatedColl]
@[simp] theorem avgCreatedColl_apply (eps : V → ℝ → ℝ) :
    avgCreatedColl μV eps = ∫ v, (∫ u in activitySet, eps v u) ∂μV := by rw [avgCreatedColl_def]
/-- Collisional Boltzmann operator `Q_{ij}[f_i, f_j](x, v, u)`. -/
def collOp (mu d : V → V → ℝ → ℝ → ℝ) (eps : V → V → ℝ → ℝ → V → ℝ → ℝ)
    (fᵢ fⱼ : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) : ℝ :=
  (∫ vStar, (∫ v', (∫ uStar in activitySet, ∫ u' in activitySet, mu vStar v' uStar u' *
    eps vStar v' uStar u' v u * fᵢ x vStar uStar * fⱼ x v' u') ∂μV) ∂μV) -
    fᵢ x v u * (∫ v', (∫ u' in activitySet, d v v' u u' * fⱼ x v' u') ∂μV)
theorem collOp_def (mu d : V → V → ℝ → ℝ → ℝ) (eps : V → V → ℝ → ℝ → V → ℝ → ℝ)
    (fᵢ fⱼ : X → V → ℝ → ℝ) : collOp μV mu d eps fᵢ fⱼ = fun x v u ↦ (∫ vStar, (∫ v',
    (∫ uStar in activitySet, ∫ u' in activitySet, mu vStar v' uStar u' * eps vStar v' uStar u' v u
      * fᵢ x vStar uStar * fⱼ x v' u') ∂μV) ∂μV) -
    fᵢ x v u * (∫ v', (∫ u' in activitySet, d v v' u u' * fⱼ x v' u') ∂μV) := by
  funext x v u; rw [collOp]
@[simp] theorem collOp_apply (mu d : V → V → ℝ → ℝ → ℝ) (eps : V → V → ℝ → ℝ → V → ℝ → ℝ)
    (fᵢ fⱼ : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) : collOp μV mu d eps fᵢ fⱼ x v u =
    (∫ vStar, (∫ v', (∫ uStar in activitySet, ∫ u' in activitySet, mu vStar v' uStar u' *
      eps vStar v' uStar u' v u * fᵢ x vStar uStar * fⱼ x v' u') ∂μV) ∂μV) -
      fᵢ x v u * (∫ v', (∫ u' in activitySet, d v v' u u' * fⱼ x v' u') ∂μV) := by rw [collOp_def]
theorem collOp_const_eq (μ₀ d₀ : ℝ) (ε₀ : V → ℝ → ℝ) (fᵢ fⱼ : X → V → ℝ → ℝ) (x : X) (v : V)
    (u : ℝ) : collOp μV (fun _ _ _ _ ↦ μ₀) (fun _ _ _ _ ↦ d₀) (fun _ _ _ _ ↦ ε₀) fᵢ fⱼ x v u =
      (μ₀ * macroDensity μV fᵢ x * macroDensity μV fⱼ x) * ε₀ v u -
        (d₀ * macroDensity μV fⱼ x) * fᵢ x v u := by
  rw [collOp_apply]; simp_rw [show ∀ vStar v', (∫ uStar in activitySet, ∫ u' in activitySet,
    μ₀ * ε₀ v u * fᵢ x vStar uStar * fⱼ x v' u') = (μ₀ * ε₀ v u) * (∫ uStar in activitySet,
    fᵢ x vStar uStar) * (∫ u' in activitySet, fⱼ x v' u') from fun _ _ ↦ by
    simp_rw [mul_assoc, integral_const_mul, integral_mul_const], mul_assoc, integral_const_mul,
    integral_mul_const, ← macroDensity_apply]; ring
theorem integral_collOp_eq [SFinite μV] (μ₀ d₀ : ℝ) (ε₀ : V → ℝ → ℝ) (fᵢ fⱼ : X → V → ℝ → ℝ)
    (x : X) (hε : Integrable (Function.uncurry ε₀) (velActMeasure μV))
    (hfᵢ : Integrable (Function.uncurry (fᵢ x)) (velActMeasure μV)) :
    ∫ v, (∫ u in activitySet, collOp μV (fun _ _ _ _ ↦ μ₀) (fun _ _ _ _ ↦ d₀)
        (fun _ _ _ _ ↦ ε₀) fᵢ fⱼ x v u) ∂μV =
      (μ₀ * avgCreatedColl μV ε₀ - d₀) * macroDensity μV fᵢ x * macroDensity μV fⱼ x := by
  rw [velActMeasure_def] at hε hfᵢ
  set c₁ := μ₀ * macroDensity μV fᵢ x * macroDensity μV fⱼ x; set c₂ := d₀ * macroDensity μV fⱼ x
  have hpt : (fun v ↦ ∫ u in activitySet, collOp μV (fun _ _ _ _ ↦ μ₀) (fun _ _ _ _ ↦ d₀)
        (fun _ _ _ _ ↦ ε₀) fᵢ fⱼ x v u) =ᵐ[μV]
      fun v ↦ c₁ * (∫ u in activitySet, ε₀ v u) - c₂ * (∫ u in activitySet, fᵢ x v u) := by
    filter_upwards [hε.prod_right_ae, hfᵢ.prod_right_ae] with v hvε hvf
    dsimp only [Function.uncurry] at hvε hvf; simp_rw [collOp_const_eq]
    rw [integral_sub (hvε.const_mul c₁) (hvf.const_mul c₂), integral_const_mul, integral_const_mul]
  have hε_v : Integrable (fun v ↦ ∫ u in activitySet, ε₀ v u) μV := hε.integral_prod_left
  have hf_v : Integrable (fun v ↦ ∫ u in activitySet, fᵢ x v u) μV := hfᵢ.integral_prod_left
  rw [integral_congr_ae hpt, integral_sub (hε_v.const_mul c₁) (hf_v.const_mul c₂),
    integral_const_mul, integral_const_mul, ← avgCreatedColl_apply, ← macroDensity_apply]
  dsimp only [c₁, c₂]; ring
/-- Average number of newly created cells from an interaction kernel `ν(v, u)`. -/
def avgCreatedInter (nu : V → ℝ → ℝ) : ℝ := ∫ v, (∫ u in activitySet, nu v u) ∂μV
theorem avgCreatedInter_def :
    avgCreatedInter μV = fun nu ↦ ∫ v, (∫ u in activitySet, nu v u) ∂μV := by
  funext nu; rw [avgCreatedInter]
@[simp] theorem avgCreatedInter_apply (nu : V → ℝ → ℝ) :
    avgCreatedInter μV nu = ∫ v, (∫ u in activitySet, nu v u) ∂μV := by rw [avgCreatedInter_def]
/-- Interactive Boltzmann operator `J^i_{jk}[f_j, f_k](x, v, u)`. -/
def interOp (alpha : V → V → ℝ → ℝ → ℝ) (nu : V → V → ℝ → ℝ → V → ℝ → ℝ)
    (fⱼ fₖ : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) : ℝ :=
  ∫ vStar, (∫ v', (∫ uStar in activitySet, ∫ u' in activitySet, alpha vStar v' uStar u' *
    nu vStar v' uStar u' v u * fⱼ x vStar uStar * fₖ x v' u') ∂μV) ∂μV
theorem interOp_def (alpha : V → V → ℝ → ℝ → ℝ) (nu : V → V → ℝ → ℝ → V → ℝ → ℝ)
    (fⱼ fₖ : X → V → ℝ → ℝ) : interOp μV alpha nu fⱼ fₖ = fun x v u ↦ ∫ vStar, (∫ v',
    (∫ uStar in activitySet, ∫ u' in activitySet, alpha vStar v' uStar u' * nu vStar v' uStar u' v u
      * fⱼ x vStar uStar * fₖ x v' u') ∂μV) ∂μV := by funext x v u; rw [interOp]
@[simp] theorem interOp_apply (alpha : V → V → ℝ → ℝ → ℝ) (nu : V → V → ℝ → ℝ → V → ℝ → ℝ)
    (fⱼ fₖ : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) : interOp μV alpha nu fⱼ fₖ x v u =
    ∫ vStar, (∫ v', (∫ uStar in activitySet, ∫ u' in activitySet, alpha vStar v' uStar u' *
      nu vStar v' uStar u' v u * fⱼ x vStar uStar * fₖ x v' u') ∂μV) ∂μV := by rw [interOp_def]
theorem interOp_const_eq (α₀ : ℝ) (ν₀ : V → ℝ → ℝ) (fⱼ fₖ : X → V → ℝ → ℝ) (x : X) (v : V)
    (u : ℝ) : interOp μV (fun _ _ _ _ ↦ α₀) (fun _ _ _ _ ↦ ν₀) fⱼ fₖ x v u =
      (α₀ * macroDensity μV fⱼ x * macroDensity μV fₖ x) * ν₀ v u := by
  simpa only [collOp_apply, interOp_apply, zero_mul, integral_zero, mul_zero, sub_zero] using
    collOp_const_eq μV α₀ 0 ν₀ fⱼ fₖ x v u
theorem integral_interOp_eq [SFinite μV] (α₀ : ℝ) (ν₀ : V → ℝ → ℝ) (fⱼ fₖ : X → V → ℝ → ℝ)
    (x : X) (hν : Integrable (Function.uncurry ν₀) (velActMeasure μV)) :
    ∫ v, (∫ u in activitySet, interOp μV (fun _ _ _ _ ↦ α₀) (fun _ _ _ _ ↦ ν₀) fⱼ fₖ x v u) ∂μV =
      α₀ * avgCreatedInter μV ν₀ * macroDensity μV fⱼ x * macroDensity μV fₖ x := by
  rw [velActMeasure_def] at hν
  have hpt : (fun v ↦ ∫ u in activitySet, interOp μV (fun _ _ _ _ ↦ α₀) (fun _ _ _ _ ↦ ν₀) fⱼ fₖ
      x v u) =ᵐ[μV] fun v ↦ (α₀ * macroDensity μV fⱼ x * macroDensity μV fₖ x) *
      (∫ u in activitySet, ν₀ v u) := by
    filter_upwards [hν.prod_right_ae] with v _; simp_rw [interOp_const_eq, integral_const_mul]
  rw [integral_congr_ae hpt, integral_const_mul, ← avgCreatedInter_apply]; ring
end CollisionAndInteraction

/-! ### 4. Conservative and Proliferative Kinetic Models (`case1_Boltz`, `case2_Boltz`) -/
section KineticModels
/-- Self-regulatory immune operator `K[f₂] = -κ₂ (f₂ - f₂*)`. -/
def selfRegOp {V X : Type*} (kappa2 : ℝ) (f2Star f2 : X → V → ℝ → ℝ) (x : X) (v : V) (u : ℝ) :
    ℝ := -kappa2 * (f2 x v u - f2Star x v u)
theorem selfRegOp_def {V X : Type*} (kappa2 : ℝ) (f2Star f2 : X → V → ℝ → ℝ) :
    selfRegOp kappa2 f2Star f2 = fun x v u ↦ -kappa2 * (f2 x v u - f2Star x v u) := by
  funext x v u; rw [selfRegOp]
@[simp] theorem selfRegOp_apply {V X : Type*} (kappa2 : ℝ) (f2Star f2 : X → V → ℝ → ℝ) (x : X)
    (v : V) (u : ℝ) : selfRegOp kappa2 f2Star f2 x v u = -kappa2 * (f2 x v u - f2Star x v u) := by
  rw [selfRegOp_def]
/-- Spatial transport directional derivative `v · ∇_x f(x, v, u)`. -/
def transportDeriv {V : Type*} {n : ℕ} (vel : V → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (v : V) (u : ℝ) :
    ℝ := fderiv ℝ (fun y ↦ f y v u) x (vel v)
theorem transportDeriv_def {V : Type*} {n : ℕ} (vel : V → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) :
    transportDeriv vel f = fun x v u ↦ fderiv ℝ (fun y ↦ f y v u) x (vel v) := by
  funext x v u; rw [transportDeriv]
@[simp] theorem transportDeriv_apply {V : Type*} {n : ℕ} (vel : V → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (v : V) (u : ℝ) :
    transportDeriv vel f x v u = fderiv ℝ (fun y ↦ f y v u) x (vel v) := by rw [transportDeriv_def]
variable {V : Type*} [MeasurableSpace V]
theorem integral_selfRegOp_eq {X : Type*} (μV : Measure V) [SFinite μV] (kappa2 : ℝ)
    (f2Star f2 : X → V → ℝ → ℝ) (x : X)
    (hf2 : Integrable (Function.uncurry (f2 x)) (velActMeasure μV))
    (hf2Star : Integrable (Function.uncurry (f2Star x)) (velActMeasure μV)) :
    ∫ v, (∫ u in activitySet, selfRegOp kappa2 f2Star f2 x v u) ∂μV =
      -kappa2 * (macroDensity μV f2 x - macroDensity μV f2Star x) := by
  rw [velActMeasure_def] at hf2 hf2Star
  have hpt : (fun v ↦ ∫ u in activitySet, selfRegOp kappa2 f2Star f2 x v u) =ᵐ[μV] fun v ↦
      -kappa2 * ((∫ u in activitySet, f2 x v u) - (∫ u in activitySet, f2Star x v u)) := by
    filter_upwards [hf2.prod_right_ae, hf2Star.prod_right_ae] with v hv2 hv2s
    dsimp only [Function.uncurry] at hv2 hv2s
    simp_rw [selfRegOp_apply]; rw [integral_const_mul, integral_sub hv2 hv2s]
  have h2_v : Integrable (fun v ↦ ∫ u in activitySet, f2 x v u) μV := hf2.integral_prod_left
  have h2s_v : Integrable (fun v ↦ ∫ u in activitySet, f2Star x v u) μV :=
    hf2Star.integral_prod_left
  rw [integral_congr_ae hpt, integral_const_mul, integral_sub h2_v h2s_v]; rfl

/-- Parameter structure for the conservative immune system scenario (`case1_Boltz`). -/
structure ConservativeKineticParams (μV : Measure V) where
  /-- Microscopic tumor destruction rate `d̄₁₂` by active immune cells. -/
  d12 : ℝ
  /-- Microscopic active immune inactivation rate `d̄₂₁` by tumor cells. -/
  d21 : ℝ
  /-- Microscopic passive immune activation rate `d̄₃₅` by interleukins. -/
  d35 : ℝ
  /-- Tumor proliferation encounter rate `μ̄₁₃` with passive immune cells. -/
  mu13 : ℝ
  /-- Tumor proliferation encounter rate `μ̄₁₄` with host cells. -/
  mu14 : ℝ
  /-- Transition frequency `ᾱ₂₃₅` creating active immune cells from passive ones. -/
  alpha235 : ℝ
  /-- Transition frequency `ᾱ₃₁₂` creating passive immune cells from active ones. -/
  alpha312 : ℝ
  /-- Proliferative distribution kernel `ε₁₃(v, u)` for tumor-passive immune interactions. -/
  eps13 : V → ℝ → ℝ
  /-- Proliferative distribution kernel `ε₁₄(v, u)` for tumor-host interactions. -/
  eps14 : V → ℝ → ℝ
  /-- Creation kernel `ν₂₃₅(v, u)` for active immune cells activated by interleukins. -/
  nu235 : V → ℝ → ℝ
  /-- Creation kernel `ν₃₁₂(v, u)` for passive immune cells inactivated by tumor cells. -/
  nu312 : V → ℝ → ℝ
  rates_nonneg : 0 ≤ d12 ∧ 0 ≤ d21 ∧ 0 ≤ d35 ∧ 0 ≤ mu13 ∧ 0 ≤ mu14 ∧
    0 ≤ alpha235 ∧ 0 ≤ alpha312
  kernels_nonneg : ∀ v u, 0 ≤ eps13 v u ∧ 0 ≤ eps14 v u ∧ 0 ≤ nu235 v u ∧ 0 ≤ nu312 v u
  kernels_integrable : Integrable (Function.uncurry eps13) (velActMeasure μV) ∧
    Integrable (Function.uncurry eps14) (velActMeasure μV) ∧ Integrable (Function.uncurry nu235)
    (velActMeasure μV) ∧ Integrable (Function.uncurry nu312) (velActMeasure μV)
  nu235_support : ∀ v u, u ∉ activeSet → nu235 v u = 0
  nu312_support : ∀ v u, u ∉ passiveSet → nu312 v u = 0
  cons_235 : alpha235 * avgCreatedInter μV nu235 = d35
  cons_312 : alpha312 * avgCreatedInter μV nu312 = d21

/-- Parameter structure for the proliferative immune system scenario (`case2_Boltz`). -/
structure ProliferativeKineticParams (μV : Measure V) (X : Type*) where
  /-- Microscopic tumor destruction rate `d̄₁₂` by active immune cells. -/
  d12 : ℝ
  /-- Microscopic active immune inactivation rate `d̄₂₁` by tumor cells. -/
  d21 : ℝ
  /-- Microscopic passive immune depletion rate `d̄₃₅` by interleukins. -/
  d35 : ℝ
  /-- Tumor proliferation encounter rate `μ̄₁₃` with passive immune cells. -/
  mu13 : ℝ
  /-- Tumor proliferation encounter rate `μ̄₁₄` with host cells. -/
  mu14 : ℝ
  /-- Passive immune proliferation encounter rate `μ̄₃₂` with active immune cells. -/
  mu32 : ℝ
  /-- Interleukin-stimulated active immune creation rate `ᾱ₂₃₅`. -/
  alpha235 : ℝ
  /-- Passive immune creation rate `ᾱ₃₂₂` from active immune interactions. -/
  alpha322 : ℝ
  /-- Self-regulation rate `κ₂` for active immune cells. -/
  kappa2 : ℝ
  /-- Proliferative kernel `ε₁₃(v, u)` for tumor-passive immune interactions. -/
  eps13 : V → ℝ → ℝ
  /-- Proliferative kernel `ε₁₄(v, u)` for tumor-host interactions. -/
  eps14 : V → ℝ → ℝ
  /-- Proliferative kernel `ε₃₂(v, u)` for passive-active immune interactions. -/
  eps32 : V → ℝ → ℝ
  /-- Creation kernel `ν₂₃₅(v, u)` for active immune cells. -/
  nu235 : V → ℝ → ℝ
  /-- Creation kernel `ν₃₂₂(v, u)` for passive immune cells. -/
  nu322 : V → ℝ → ℝ
  /-- Target equilibrium distribution `f₂^*(t, x, v, u)` for active immune self-regulation. -/
  f2Star : ℝ → X → V → ℝ → ℝ
  rates_nonneg : 0 ≤ d12 ∧ 0 ≤ d21 ∧ 0 ≤ d35 ∧ 0 ≤ mu13 ∧ 0 ≤ mu14 ∧ 0 ≤ mu32 ∧
    0 ≤ alpha235 ∧ 0 ≤ alpha322 ∧ 0 ≤ kappa2
  kernels_nonneg : ∀ v u, 0 ≤ eps13 v u ∧ 0 ≤ eps14 v u ∧ 0 ≤ eps32 v u ∧
    0 ≤ nu235 v u ∧ 0 ≤ nu322 v u
  f2Star_nonneg : ∀ t x v u, 0 ≤ f2Star t x v u
  kernels_integrable : Integrable (Function.uncurry eps13) (velActMeasure μV) ∧
    Integrable (Function.uncurry eps14) (velActMeasure μV) ∧ Integrable (Function.uncurry eps32)
    (velActMeasure μV) ∧ Integrable (Function.uncurry nu235) (velActMeasure μV) ∧
    Integrable (Function.uncurry nu322) (velActMeasure μV)
  nu235_support : ∀ v u, u ∉ activeSet → nu235 v u = 0
  nu322_support : ∀ v u, u ∉ passiveSet → nu322 v u = 0

/-- Pointwise solution bundle on `Ioi 0 ×ˢ Ω` for the conservative system (`case1_Boltz`). -/
structure IsConservativeKineticSol {n : ℕ} (μV : Measure V) (vel : V → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ) (P : ConservativeKineticParams μV)
    (f4 f5 : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ)
    (f1 f2 f3 : ℝ → EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) : Prop where
  norm_T0 : ∀ x ∈ Ω, ∫ v, T0 x v ∂μV = 1
  eq1 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, ∀ v, ∀ u ∈ activitySet,
    deriv (fun s ↦ f1 s x v u) t + transportDeriv vel (f1 t) x v u = noMemoryTurnOp μV lam T0
      (f1 t) x v u + (collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d12) (fun _ _ _ _ ↦ 0) (f1 t)
      (f2 t) x v u + collOp μV (fun _ _ _ _ ↦ P.mu13) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.eps13)
      (f1 t) (f3 t) x v u + collOp μV (fun _ _ _ _ ↦ P.mu14) (fun _ _ _ _ ↦ 0)
      (fun _ _ _ _ ↦ P.eps14) (f1 t) f4 x v u)
  eq2 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, ∀ v, ∀ u ∈ activitySet,
    deriv (fun s ↦ f2 s x v u) t + transportDeriv vel (f2 t) x v u = noMemoryTurnOp μV lam T0
      (f2 t) x v u + (collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d21) (fun _ _ _ _ ↦ 0) (f2 t)
      (f1 t) x v u + interOp μV (fun _ _ _ _ ↦ P.alpha235) (fun _ _ _ _ ↦ P.nu235)
      (f3 t) f5 x v u)
  eq3 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, ∀ v, ∀ u ∈ activitySet,
    deriv (fun s ↦ f3 s x v u) t + transportDeriv vel (f3 t) x v u = noMemoryTurnOp μV lam T0
      (f3 t) x v u + (collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d35) (fun _ _ _ _ ↦ 0) (f3 t)
      f5 x v u + interOp μV (fun _ _ _ _ ↦ P.alpha312) (fun _ _ _ _ ↦ P.nu312) (f1 t) (f2 t) x v u)

/-- Pointwise solution bundle on `Ioi 0 ×ˢ Ω` for the proliferative system (`case2_Boltz`). -/
structure IsProliferativeKineticSol {n : ℕ} (μV : Measure V)
    (vel : V → EuclideanSpace ℝ (Fin n)) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin n) → ℝ) (T0 : EuclideanSpace ℝ (Fin n) → V → ℝ)
    (P : ProliferativeKineticParams μV (EuclideanSpace ℝ (Fin n)))
    (f4 f5 : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ)
    (f1 f2 f3 : ℝ → EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) : Prop where
  norm_T0 : ∀ x ∈ Ω, ∫ v, T0 x v ∂μV = 1
  eq1 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, ∀ v, ∀ u ∈ activitySet,
    deriv (fun s ↦ f1 s x v u) t + transportDeriv vel (f1 t) x v u = noMemoryTurnOp μV lam T0
      (f1 t) x v u + (collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d12) (fun _ _ _ _ ↦ 0) (f1 t)
      (f2 t) x v u + collOp μV (fun _ _ _ _ ↦ P.mu13) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.eps13)
      (f1 t) (f3 t) x v u + collOp μV (fun _ _ _ _ ↦ P.mu14) (fun _ _ _ _ ↦ 0)
      (fun _ _ _ _ ↦ P.eps14) (f1 t) f4 x v u)
  eq2 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, ∀ v, ∀ u ∈ activitySet,
    deriv (fun s ↦ f2 s x v u) t + transportDeriv vel (f2 t) x v u = noMemoryTurnOp μV lam T0
      (f2 t) x v u + (collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d21) (fun _ _ _ _ ↦ 0) (f2 t)
      (f1 t) x v u + interOp μV (fun _ _ _ _ ↦ P.alpha235) (fun _ _ _ _ ↦ P.nu235) (f3 t) f5 x v u
      + selfRegOp P.kappa2 (P.f2Star t) (f2 t) x v u)
  eq3 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, ∀ v, ∀ u ∈ activitySet,
    deriv (fun s ↦ f3 s x v u) t + transportDeriv vel (f3 t) x v u = noMemoryTurnOp μV lam T0
      (f3 t) x v u + (collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.d35) (fun _ _ _ _ ↦ 0) (f3 t)
      f5 x v u + collOp μV (fun _ _ _ _ ↦ P.mu32) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ P.eps32) (f3 t)
      (f2 t) x v u + interOp μV (fun _ _ _ _ ↦ P.alpha322) (fun _ _ _ _ ↦ P.nu322)
      (f2 t) (f2 t) x v u)
end KineticModels

/-! ### 5. Immune Cell Mass Conservation Law -/
section ConservationLaw
variable {V : Type*} [MeasurableSpace V]
/-- Dominated spatial-velocity smoothness bundle for differentiating macroscopic integrals. -/
structure SmoothKineticDensity {n : ℕ} (μV : Measure V) (vel : V → EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ) : Prop where
  int_f : ∀ t x, Integrable (Function.uncurry (f t x)) (velActMeasure μV)
  int_f_vel : ∀ t x, Integrable (fun p : V × ℝ ↦ f t x p.1 p.2 • vel p.1) (velActMeasure μV)
  aestr_smulRight : ∀ t x, AEStronglyMeasurable (fun p : V × ℝ ↦
    (fderiv ℝ (fun y ↦ f t y p.1 p.2) x).smulRight (vel p.1)) (velActMeasure μV)
  bound_x : ∀ t x, ∃ r > 0, ∃ B : V × ℝ → ℝ, Integrable B (velActMeasure μV) ∧
    ∀ᵐ p ∂velActMeasure μV, ∀ y ∈ ball x r, DifferentiableAt ℝ (fun z ↦ f t z p.1 p.2) y ∧
      ‖fderiv ℝ (fun z ↦ f t z p.1 p.2) y‖ * ‖vel p.1‖ ≤ B p ∧
      ContinuousAt (fun z ↦ fderiv ℝ (fun w ↦ f t w p.1 p.2) z) x
  aestr_dt : ∀ t ∈ Ioi (0 : ℝ), ∀ x, AEStronglyMeasurable
    (fun p : V × ℝ ↦ deriv (fun s ↦ f s x p.1 p.2) t) (velActMeasure μV)
  bound_t : ∀ t ∈ Ioi (0 : ℝ), ∀ x, ∃ r > 0, ∃ B : V × ℝ → ℝ, Integrable B (velActMeasure μV) ∧
    ∀ᵐ p ∂velActMeasure μV, ∀ s ∈ ball t r, DifferentiableAt ℝ (fun r' ↦ f r' x p.1 p.2) s ∧
      ‖deriv (fun r' ↦ f r' x p.1 p.2) s‖ ≤ B p

section Helpers
variable {n : ℕ} (μV : Measure V) [SFinite μV]
private lemma norm_smulRight_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] ℝ) (v : F) :
    ‖L.smulRight v‖ ≤ ‖L‖ * ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
  simpa [ContinuousLinearMap.smulRight_apply, norm_smul] using
    (mul_le_mul_of_nonneg_right (L.le_opNorm w) (norm_nonneg v)).trans_eq (by ring)
private lemma fderivDivergence_add {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y + G y) x = fderivDivergence F x + fderivDivergence G x := by
  simp only [fderivDivergence_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; let pj := EuclideanSpace.proj (𝕜 := ℝ) j
  have hFp := pj.hasFDerivAt.comp x hF.hasFDerivAt; have hGp := pj.hasFDerivAt.comp x hG.hasFDerivAt
  change fderiv ℝ (⇑pj ∘ F + ⇑pj ∘ G) x _ = fderiv ℝ (⇑pj ∘ F) x _ + fderiv ℝ (⇑pj ∘ G) x _
  rw [(hFp.add hGp).fderiv, hFp.fderiv, hGp.fderiv, add_apply]
private lemma hasDerivAt_macroDensity {vel : V → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ} (hf : SmoothKineticDensity μV vel f)
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun p : V × ℝ ↦ deriv (fun s ↦ f s x p.1 p.2) t) (velActMeasure μV) ∧
    HasDerivAt (fun s ↦ macroDensity μV (f s) x)
      (∫ p : V × ℝ, deriv (fun s ↦ f s x p.1 p.2) t ∂velActMeasure μV) t := by
  obtain ⟨r, hr, B, hB_int, hB⟩ := hf.bound_t t ht x
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := velActMeasure μV) (F := fun s
    (p : V × ℝ) ↦ f s x p.1 p.2) (F' := fun s (p : V × ℝ) ↦ deriv (fun r' ↦ f r' x p.1 p.2) s)
    (ball_mem_nhds t hr) (Eventually.of_forall fun s ↦ (hf.int_f s x).1) (hf.int_f t x)
    (hf.aestr_dt t ht x) (hB.mono fun _ hp s hs ↦ (hp s hs).2) hB_int
    (hB.mono fun _ hp s hs ↦ (hp s hs).1.hasDerivAt)
  exact ⟨h.1, (funext fun s ↦ macroDensity_eq_prod_integral μV (f s) x (hf.int_f s x)) ▸ h.2⟩
private lemma hasFDerivAt_and_contDiff_macroFlux {vel : V → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ} (hf : SmoothKineticDensity μV vel f) (t : ℝ) :
    ContDiff ℝ 1 (macroFlux μV vel (f t)) ∧
    ∀ x, Integrable (fun p : V × ℝ ↦ transportDeriv vel (f t) x p.1 p.2) (velActMeasure μV) ∧
      fderivDivergence (macroFlux μV vel (f t)) x =
        ∫ p : V × ℝ, transportDeriv vel (f t) x p.1 p.2 ∂velActMeasure μV := by
  let DF x (p : V × ℝ) := (fderiv ℝ (fun y ↦ f t y p.1 p.2) x).smulRight (vel p.1)
  let L x := ∫ p : V × ℝ, DF x p ∂velActMeasure μV
  have hflux : macroFlux μV vel (f t) = fun x ↦
      ∫ p, f t x p.1 p.2 • vel p.1 ∂velActMeasure μV :=
    funext fun x ↦ macroFlux_eq_prod_integral μV vel (f t) x (hf.int_f_vel t x)
  have hx x : HasFDerivAt (macroFlux μV vel (f t)) (L x) x ∧
      Integrable (DF x) (velActMeasure μV) ∧ ContinuousAt L x := by
    obtain ⟨r, hr, B, hB_int, hB⟩ := hf.bound_x t x
    have hres := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (H := EuclideanSpace ℝ
      (Fin n)) (μ := velActMeasure μV) (F := fun y (p : V × ℝ) ↦ f t y p.1 p.2 • vel p.1)
      (F' := DF x) (ball_mem_nhds x hr) (Eventually.of_forall fun y ↦ (hf.int_f_vel t y).1)
      (hf.int_f_vel t x) (hf.aestr_smulRight t x) (hB.mono fun p hp ↦ (convex_ball x
        r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (fun y hy ↦ ((hp y hy).1.hasFDerivAt
          |>.smul_const (vel p.1)).hasFDerivWithinAt) (C := Real.nnabs (B p)) fun y hy ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs]
            exact (norm_smulRight_le _ _).trans ((hp y hy).2.1.trans (le_abs_self _)))
      hB_int (hB.mono fun p hp ↦ (hp x (mem_ball_self hr)).1.hasFDerivAt.smul_const (vel p.1))
    exact ⟨by simpa only [← hflux] using hres.2, hres.1, continuousAt_of_dominated (μ :=
      velActMeasure μV) (bound := B) (Eventually.of_forall fun z ↦ hf.aestr_smulRight t z)
      (eventually_of_mem (ball_mem_nhds x hr) fun z hz ↦ hB.mono fun p hp ↦ (norm_smulRight_le _
        _).trans (hp z hz).2.1) hB_int (hB.mono fun p hp ↦ (((ContinuousLinearMap.smulRightL ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).flip (vel p.1)
        ).continuous.continuousAt.comp (hp x (mem_ball_self hr)).2.2))⟩
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hx x).1.differentiableAt, by
    rw [show fderiv ℝ (macroFlux μV vel (f t)) = L from funext fun x ↦ (hx x).1.fderiv]
    exact continuous_iff_continuousAt.mpr fun x ↦ (hx x).2.2⟩, fun x ↦ ?_⟩
  let pj (j : Fin n) := EuclideanSpace.proj (𝕜 := ℝ) j
  let e (j : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  let g (j : Fin n) (p : V × ℝ) := fderiv ℝ (fun y ↦ f t y p.1 p.2) x (e j) * vel p.1 j
  have hc (j : Fin n) : Integrable (g j) (velActMeasure μV) ∧
      fderiv ℝ (fun y ↦ macroFlux μV vel (f t) y j) x (e j) = ∫ p, g j p ∂velActMeasure μV := by
    refine ⟨((pj j).integrable_comp ((hx x).2.1.apply_continuousLinearMap (e j))).congr
      (ae_of_all _ fun p ↦ by simp [pj, DF, g, e]), ?_⟩
    change fderiv ℝ (⇑(pj j) ∘ macroFlux μV vel (f t)) x (e j) = _
    rw [((pj j).hasFDerivAt.comp x (hx x).1).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.integral_apply (hx x).2.1 _, ← (pj j).integral_comp_comm
      ((hx x).2.1.apply_continuousLinearMap _)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [pj, DF, g, e])
  have htd (p : V × ℝ) : (∑ j, g j p) = transportDeriv vel (f t) x p.1 p.2 := by
    have hv : (∑ j : Fin n, vel p.1 j • e j) = vel p.1 := by
      ext k; simp [e, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [transportDeriv_apply, ← hv, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨(Finset.sum_induction _ (fun h ↦ Integrable h _) (fun _ _ ha hb ↦ ha.add hb)
    (integrable_zero _ _ _) fun j _ ↦ (hc j).1).congr (ae_of_all _ fun p ↦ by
      rw [Finset.sum_apply, htd]), ?_⟩
  rw [fderivDivergence_apply, Finset.sum_congr rfl fun j _ ↦ (hc j).2,
    ← integral_finsetSum _ fun j _ ↦ (hc j).1]; exact integral_congr_ae (ae_of_all _ htd)
private lemma int_turn {X : Type*} {lam : X → ℝ} {T0 : X → V → ℝ} {f : X → V → ℝ → ℝ} {x : X}
    (hT0 : ∫ v, T0 x v ∂μV = 1) (hf : Integrable (Function.uncurry (f x)) (velActMeasure μV)) :
    Integrable (fun p : V × ℝ ↦ noMemoryTurnOp μV lam T0 f x p.1 p.2) (velActMeasure μV) ∧
    ∫ p : V × ℝ, noMemoryTurnOp μV lam T0 f x p.1 p.2 ∂velActMeasure μV = 0 := by
  rw [velActMeasure_def] at hf
  have had : IntegrableOn (activityDensity μV f x) activitySet volume := by
    have hsw := hf.swap.integral_prod_left
    rwa [show (fun u ↦ ∫ v, (Function.uncurry (f x) ∘ Prod.swap) (u, v) ∂μV) =
      activityDensity μV f x from funext fun u ↦ (activityDensity_apply μV f x u).symm] at hsw
  have hi : Integrable (fun p : V × ℝ ↦ noMemoryTurnOp μV lam T0 f x p.1 p.2)
      (velActMeasure μV) := velActMeasure_def μV ▸ ((((integrable_of_integral_eq_one hT0).mul_prod
        had).sub hf).const_mul (lam x)).congr (ae_of_all _ fun p ↦ by
          dsimp only [Pi.sub_apply, Function.uncurry]; rw [noMemoryTurnOp_apply])
  exact ⟨hi, by rw [velActMeasure_def, integral_prod _ (velActMeasure_def μV ▸ hi),
    integral_integral_swap (velActMeasure_def μV ▸ hi), integral_congr_ae
      (hf.swap.prod_right_ae.mono fun _ hu ↦ integral_noMemoryTurnOp_eq_zero μV hT0 hu),
    integral_zero]⟩
private lemma int_prod_mul (hfn : V × ℝ → ℝ) {g : V → ℝ → ℝ} (c : ℝ)
    (heq : ∀ p, hfn p = c * g p.1 p.2) (hg : Integrable (Function.uncurry g) (velActMeasure μV)) :
    Integrable hfn (velActMeasure μV) ∧
    ∫ p, hfn p ∂velActMeasure μV = c * ∫ v, (∫ u in activitySet, g v u) ∂μV := by
  have hi : Integrable hfn (velActMeasure μV) := (funext heq) ▸ (hg.const_mul c)
  exact ⟨hi, by rw [velActMeasure_def, integral_prod _ (velActMeasure_def μV ▸ hi)]; simp_rw [heq,
    integral_const_mul]⟩
private lemma int_coll0 {X : Type*} (d : ℝ) (f g : X → V → ℝ → ℝ) (x : X)
    (hf : Integrable (Function.uncurry (f x)) (velActMeasure μV)) :
    Integrable (fun p : V × ℝ ↦ collOp μV (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ d)
      (fun _ _ _ _ ↦ 0) f g x p.1 p.2) (velActMeasure μV) ∧ ∫ p, collOp μV (fun _ _ _ _ ↦ 0)
      (fun _ _ _ _ ↦ d) (fun _ _ _ _ ↦ 0) f g x p.1 p.2 ∂velActMeasure μV =
      -(d * macroDensity μV g x) * macroDensity μV f x := by
  simpa only [← macroDensity_apply] using int_prod_mul μV _ (-(d * macroDensity μV g x))
    (fun _ ↦ by simp only [collOp_const_eq, Pi.zero_apply]; ring) hf
private lemma int_inter {X : Type*} (α : ℝ) (ν : V → ℝ → ℝ) (f g : X → V → ℝ → ℝ) (x : X)
    (hν : Integrable (Function.uncurry ν) (velActMeasure μV)) :
    Integrable (fun p : V × ℝ ↦ interOp μV (fun _ _ _ _ ↦ α) (fun _ _ _ _ ↦ ν) f g x p.1 p.2)
      (velActMeasure μV) ∧ ∫ p, interOp μV (fun _ _ _ _ ↦ α) (fun _ _ _ _ ↦ ν) f g x p.1 p.2
      ∂velActMeasure μV = α * macroDensity μV f x * macroDensity μV g x * avgCreatedInter μV ν := by
  simpa only [← avgCreatedInter_apply] using int_prod_mul μV _
    (α * macroDensity μV f x * macroDensity μV g x) (fun _ ↦ by simp only [interOp_const_eq]) hν
private lemma int_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun a ↦ f a + g a) μ := hf.add hg
private lemma aesm_contOn {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    {S : Set ℝ} {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hh : ContinuousOn h (closure Ω ×ˢ S))
    {s : ℝ} (hs : s ∈ S) : AEStronglyMeasurable (fun x ↦ h (x, s)) (volume.restrict Ω) :=
  ((hh.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, hs⟩).mono subset_closure).aestronglyMeasurable hopen.measurableSet
private lemma hasDerivAt_setIntegral_Ioi {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {g g' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ g q.1 q.2) (closure Ω ×ˢ Ici 0))
    (hg' : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ g' q.1 q.2) (closure Ω ×ˢ Ioi 0))
    (hderiv : ∀ x ∈ Ω, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (g x) (g' x t) t) {t : ℝ}
    (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt (fun s ↦ ∫ x in Ω, g x s) (∫ x in Ω, g' x t) t := by
  have hIcc : Icc (t / 2) (t + 1) ⊆ Ioi (0 : ℝ) := fun _ hs ↦ lt_of_lt_of_le (half_pos ht) hs.1
  obtain ⟨M, hM⟩ := (hbdd.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg'.mono (prod_mono Subset.rfl hIcc))
  have hs_nhds : Ioo (t / 2) (t + 1) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨half_lt_self ht, lt_add_one t⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω) (F := fun s x ↦
    g x s) (F' := fun s x ↦ g' x s) (bound := fun _ ↦ M) hs_nhds (eventually_of_mem hs_nhds
    fun s hs ↦ aesm_contOn hopen hg (hIcc (Ioo_subset_Icc_self hs)).le) ((((hg.comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht.le⟩
    ).integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure).integrable)
    (aesm_contOn hopen hg' ht) ((ae_restrict_iff' hopen.measurableSet).mpr <| Eventually.of_forall
      fun x hx s hs ↦ hM (x, s) ⟨subset_closure hx, Ioo_subset_Icc_self hs⟩)
    (((continuousOn_const.integrableOn_compact hbdd.isCompact_closure).mono_set
      subset_closure).integrable) ((ae_restrict_iff' hopen.measurableSet).mpr <|
      Eventually.of_forall fun x hx s hs ↦ hderiv x hx s (hIcc (Ioo_subset_Icc_self hs)))).2
end Helpers

section ConsTheorems
variable {n : ℕ} (μV : Measure V) [IsFiniteMeasure μV] {vel : V → EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {P : ConservativeKineticParams μV}
  {lam : EuclideanSpace ℝ (Fin n) → ℝ} {T0 : EuclideanSpace ℝ (Fin n) → V → ℝ}
  {f4 f5 : EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ}
  {f1 f2 f3 : ℝ → EuclideanSpace ℝ (Fin n) → V → ℝ → ℝ}
  (hsol : IsConservativeKineticSol μV vel Ω lam T0 P f4 f5 f1 f2 f3)
  (hf2 : SmoothKineticDensity μV vel f2) (hf3 : SmoothKineticDensity μV vel f3)
include hsol hf2 hf3
/-- **Local immune cell balance law** (`case1_Boltz`): summing `(v, u)`-integrals of `f₂`, `f₃`
cancels all turning, collisional, and interactive terms via `cons_235` and `cons_312`. -/
theorem conservative_immune_local_balance {t : ℝ} (ht : t ∈ Ioi (0 : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    HasDerivAt (fun s ↦ macroDensity μV (f2 s) x + macroDensity μV (f3 s) x)
      (-(fderivDivergence (fun y ↦ macroFlux μV vel (f2 t) y +
        macroFlux μV vel (f3 t) y) x)) t := by
  obtain ⟨hdt2, hd2⟩ := hasDerivAt_macroDensity μV hf2 ht x
  obtain ⟨hdt3, hd3⟩ := hasDerivAt_macroDensity μV hf3 ht x
  obtain ⟨hc2, ha2⟩ := hasFDerivAt_and_contDiff_macroFlux μV hf2 t
  obtain ⟨hc3, ha3⟩ := hasFDerivAt_and_contDiff_macroFlux μV hf3 t
  obtain ⟨htd2, hdiv2⟩ := ha2 x; obtain ⟨htd3, hdiv3⟩ := ha3 x
  obtain ⟨ht2, ht2_0⟩ := int_turn (lam := lam) μV (hsol.norm_T0 x hx) (hf2.int_f t x)
  obtain ⟨ht3, ht3_0⟩ := int_turn (lam := lam) μV (hsol.norm_T0 x hx) (hf3.int_f t x)
  obtain ⟨hq21, hq21_v⟩ := int_coll0 μV P.d21 (f2 t) (f1 t) x (hf2.int_f t x)
  obtain ⟨hj235, hj235_v⟩ := int_inter μV P.alpha235 P.nu235 (f3 t) f5 x P.kernels_integrable.2.2.1
  obtain ⟨hq35, hq35_v⟩ := int_coll0 μV P.d35 (f3 t) f5 x (hf3.int_f t x)
  obtain ⟨hj312, hj312_v⟩ :=
    int_inter μV P.alpha312 P.nu312 (f1 t) (f2 t) x P.kernels_integrable.2.2.2
  have hae : ∀ᵐ p : V × ℝ ∂velActMeasure μV, p.2 ∈ activitySet := by
    rw [velActMeasure_def]; exact Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_activitySet)
  have hint := integral_congr_ae <| hae.mono fun p hp ↦ congrArg₂ (· + ·)
    (hsol.eq2 t ht x hx p.1 p.2 hp) (hsol.eq3 t ht x hx p.1 p.2 hp)
  rw [integral_add (int_add hdt2 htd2) (int_add hdt3 htd3), integral_add hdt2 htd2,
    integral_add hdt3 htd3, ← hdiv2, ← hdiv3, integral_add (int_add ht2 (int_add hq21 hj235))
      (int_add ht3 (int_add hq35 hj312)), integral_add ht2 (int_add hq21 hj235),
    integral_add hq21 hj235, integral_add ht3 (int_add hq35 hj312), integral_add hq35 hj312,
    ht2_0, ht3_0, hq21_v, hj235_v, hq35_v, hj312_v] at hint
  rw [← show (∫ p, deriv (fun s ↦ f2 s x p.1 p.2) t ∂velActMeasure μV) + (∫ p, deriv (fun s ↦
      f3 s x p.1 p.2) t ∂velActMeasure μV) = -(fderivDivergence (fun y ↦ macroFlux μV vel (f2 t) y
      + macroFlux μV vel (f3 t) y) x) by
    rw [fderivDivergence_add (hc2.differentiable one_ne_zero x) (hc3.differentiable one_ne_zero x)]
    linear_combination hint + macroDensity μV (f3 t) x * macroDensity μV f5 x * P.cons_235 +
      macroDensity μV (f1 t) x * macroDensity μV (f2 t) x * P.cons_312]
  exact hd2.add hd3

/-- **Global immune cell mass conservation** (`I_const`): under zero normal total immune flux
on `frontier Ω`, `d/dt ∫_Ω (n₂ + n₃) dx = 0` for `t > 0`, and `I(t) = I(0)` for all `t ≥ 0`. -/
theorem conservative_immune_total_mass_constant {D : GaussGreenBundle n}
    (hGG : IsGaussGreenBoundaryDomain Ω D) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hn_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      macroDensity μV (f2 q.2) q.1 + macroDensity μV (f3 q.2) q.1) (closure Ω ×ˢ Ici 0))
    (hdiv_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderivDivergence (fun y ↦ macroFlux μV vel (f2 q.2) y +
        macroFlux μV vel (f3 q.2) y) q.1) (closure Ω ×ˢ Ioi 0))
    (hbc : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ frontier Ω,
      ⟪macroFlux μV vel (f2 t) x + macroFlux μV vel (f3 t) x, D.outwardNormal x⟫_ℝ = 0) :
    (∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦
      ∫ x in Ω, (macroDensity μV (f2 s) x + macroDensity μV (f3 s) x)) 0 t) ∧
    (∀ t ∈ Ici (0 : ℝ), ∫ x in Ω, (macroDensity μV (f2 t) x + macroDensity μV (f3 t) x) =
        ∫ x in Ω, (macroDensity μV (f2 0) x + macroDensity μV (f3 0) x)) := by
  let g x s := macroDensity μV (f2 s) x + macroDensity μV (f3 s) x
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ ∫ x in Ω, g x s) 0 t := fun t ht ↦ by
    have hd_int := hasDerivAt_setIntegral_Ioi hopen hbdd hn_cont hdiv_cont.neg
      (fun x hx s hs ↦ conservative_immune_local_balance μV hsol hf2 hf3 hs hx) ht
    have hgg := (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.2.2 _
      ((hasFDerivAt_and_contDiff_macroFlux μV hf2 t).1.add
        (hasFDerivAt_and_contDiff_macroFlux μV hf3 t).1)
    have hbnd : ∫ x in frontier Ω, ⟪macroFlux μV vel (f2 t) x + macroFlux μV vel (f3 t) x,
        D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hbc t ht x hx
    rwa [show ∫ x in Ω, -(fderivDivergence (fun y ↦ macroFlux μV vel (f2 t) y +
      macroFlux μV vel (f3 t) y) x) = 0 by rw [integral_neg, hgg.2.2, hbnd, neg_zero]] at hd_int
  refine ⟨hd, fun t ht ↦ ?_⟩
  let M s := ∫ x in Ω, g x s
  have hsub : closure Ω ×ˢ Icc 0 t ⊆ closure Ω ×ˢ Ici 0 := prod_mono Subset.rfl Icc_subset_Ici_self
  have hcont_M : ContinuousOn M (Icc 0 t) := fun s hs ↦ by
    obtain ⟨B, hB⟩ := (hbdd.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
      (hn_cont.mono hsub)
    exact continuousWithinAt_of_dominated (μ := volume.restrict Ω) (bound := fun _ ↦ B)
      (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ aesm_contOn hopen hn_cont hy.1)
      (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (ae_restrict_iff' hopen.measurableSet).mpr
        <| Eventually.of_forall fun x hx ↦ hB (x, y) ⟨subset_closure hx, hy⟩)
      (((continuousOn_const.integrableOn_compact hbdd.isCompact_closure).mono_set
        subset_closure).integrable) ((ae_restrict_iff' hopen.measurableSet).mpr <|
        Eventually.of_forall fun x hx ↦ ((hn_cont.mono hsub).comp (continuous_const.prodMk
          continuous_id).continuousOn fun _ hy ↦ ⟨subset_closure hx, hy⟩).continuousWithinAt hs)
  have hderiv_M : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt M 0 (interior (Icc 0 t)) s :=
    fun s hs ↦ by rw [interior_Icc] at hs; exact (hd s hs.1).hasDerivWithinAt
  exact le_antisymm (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont_M hderiv_M
    (fun _ _ ↦ le_rfl) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont_M hderiv_M (fun _ _ ↦ le_rfl)
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)
end ConsTheorems
end ConservationLaw

/-! ### 6. Concrete Non-Vacuity Witnesses on `UnitSphere 2` -/
section Witnesses
private def iuk (s : Set ℝ) (_ : KineticTransport.UnitSphere 2) (u : ℝ) : ℝ :=
  Set.indicator s (fun _ ↦ (KineticTransport.sphereArea 2)⁻¹) u
private lemma iuk_nn (s : Set ℝ) (v : KineticTransport.UnitSphere 2) (u : ℝ) : 0 ≤ iuk s v u :=
  Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (KineticTransport.sphereArea_pos (n := 2) (by
    norm_num)).le) u
private lemma iuk_int {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (Function.uncurry (iuk s)) (velActMeasure (KineticTransport.sphereMeasure 2)) := by
  have hfn : Function.uncurry (iuk s) = (Set.univ ×ˢ s).indicator
      (fun _ ↦ (KineticTransport.sphereArea 2)⁻¹) := funext fun ⟨_, u⟩ ↦ by
    by_cases hu : u ∈ s <;> simp [iuk, hu]
  rw [hfn]; exact (integrable_const _).indicator (MeasurableSet.univ.prod hs)
private lemma avg_iuk {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ activitySet)
    (hlen : b - a = 1) :
    avgCreatedInter (KineticTransport.sphereMeasure 2) (iuk (Set.Icc a b)) = 1 := by
  rw [avgCreatedInter_apply]
  have hvol : ∀ v, ∫ u in activitySet, iuk (Set.Icc a b) v u =
      (KineticTransport.sphereArea 2)⁻¹ := fun _ ↦ by
    dsimp only [iuk]; rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
      setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hlen, one_smul]
  simp_rw [hvol]; rw [integral_const, smul_eq_mul, ← KineticTransport.sphereArea_def,
    mul_inv_cancel₀ (KineticTransport.sphereArea_pos (n := 2) (by norm_num)).ne']
/-- Concrete conservative parameter witness on `KineticTransport.UnitSphere 2`. -/
def pearsonConservativeParams : ConservativeKineticParams (KineticTransport.sphereMeasure 2) where
  d12 := 1; d21 := 1; d35 := 1; mu13 := 1; mu14 := 1; alpha235 := 1; alpha312 := 1
  eps13 := iuk activeSet; eps14 := iuk activeSet; nu235 := iuk activeSet; nu312 := iuk passiveSet
  rates_nonneg := by norm_num
  kernels_nonneg := fun v u ↦ ⟨iuk_nn _ v u, iuk_nn _ v u, iuk_nn _ v u, iuk_nn _ v u⟩
  kernels_integrable := ⟨iuk_int measurableSet_activeSet, iuk_int measurableSet_activeSet,
    iuk_int measurableSet_activeSet, iuk_int measurableSet_passiveSet⟩
  nu235_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _
  nu312_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _
  cons_235 := by
    rw [one_mul, activeSet_def]
    exact avg_iuk zero_le_one activeSet_subset_activitySet (by norm_num)
  cons_312 := by
    rw [one_mul, passiveSet_def]
    exact avg_iuk (by norm_num) passiveSet_subset_activitySet (by norm_num)
/-- Concrete proliferative parameter witness on `KineticTransport.UnitSphere 2`. -/
def pearsonProliferativeParams :
    ProliferativeKineticParams (KineticTransport.sphereMeasure 2) (EuclideanSpace ℝ (Fin 2)) where
  d12 := 1; d21 := 1; d35 := 1; mu13 := 1; mu14 := 1; mu32 := 1; alpha235 := 1; alpha322 := 1
  kappa2 := 1; eps13 := iuk activeSet; eps14 := iuk activeSet; eps32 := iuk passiveSet
  nu235 := iuk activeSet; nu322 := iuk passiveSet; f2Star := fun _ _ _ _ ↦ 0
  rates_nonneg := by norm_num
  kernels_nonneg := fun v u ↦
    ⟨iuk_nn _ v u, iuk_nn _ v u, iuk_nn _ v u, iuk_nn _ v u, iuk_nn _ v u⟩
  f2Star_nonneg := fun _ _ _ _ ↦ le_rfl
  kernels_integrable := ⟨iuk_int measurableSet_activeSet, iuk_int measurableSet_activeSet,
    iuk_int measurableSet_passiveSet, iuk_int measurableSet_activeSet,
    iuk_int measurableSet_passiveSet⟩
  nu235_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _
  nu322_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _
/-- Non-vacuity of `ConservativeKineticParams` with strictly positive rates. -/
theorem exists_positive_conservativeKineticParams :
    ∃ P : ConservativeKineticParams (KineticTransport.sphereMeasure 2), 0 < P.d12 ∧ 0 < P.d21 ∧
      0 < P.d35 ∧ 0 < P.mu13 ∧ 0 < P.mu14 ∧ 0 < P.alpha235 ∧ 0 < P.alpha312 :=
  ⟨pearsonConservativeParams, by rw [pearsonConservativeParams]; norm_num⟩
/-- Non-vacuity of `ProliferativeKineticParams` with strictly positive rates. -/
theorem exists_positive_proliferativeKineticParams :
    ∃ P : ProliferativeKineticParams (KineticTransport.sphereMeasure 2) (EuclideanSpace ℝ (Fin 2)),
      0 < P.d12 ∧ 0 < P.d21 ∧ 0 < P.d35 ∧ 0 < P.mu13 ∧ 0 < P.mu14 ∧ 0 < P.mu32 ∧
      0 < P.alpha235 ∧ 0 < P.alpha322 ∧ 0 < P.kappa2 :=
  ⟨pearsonProliferativeParams, by rw [pearsonProliferativeParams]; norm_num⟩

private def iuk3 (s : Set ℝ) (_ : KineticTransport.UnitSphere 3) (u : ℝ) : ℝ :=
  Set.indicator s (fun _ ↦ (KineticTransport.sphereArea 3)⁻¹) u

private lemma iuk3_nn (s : Set ℝ) (v : KineticTransport.UnitSphere 3) (u : ℝ) :
    0 ≤ iuk3 s v u :=
  Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (KineticTransport.sphereArea_pos (n := 3)
    (by norm_num)).le) u

private lemma iuk3_int {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (Function.uncurry (iuk3 s)) (velActMeasure (KineticTransport.sphereMeasure 3)) := by
  have hfn : Function.uncurry (iuk3 s) = (Set.univ ×ˢ s).indicator
      (fun _ ↦ (KineticTransport.sphereArea 3)⁻¹) := funext fun ⟨_, u⟩ ↦ by
    by_cases hu : u ∈ s <;> simp [iuk3, hu]
  rw [hfn]; exact (integrable_const _).indicator (MeasurableSet.univ.prod hs)

private lemma avg_iuk3 {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ activitySet)
    (hlen : b - a = 1) :
    avgCreatedInter (KineticTransport.sphereMeasure 3) (iuk3 (Set.Icc a b)) = 1 := by
  rw [avgCreatedInter_apply]
  have hvol : ∀ v, ∫ u in activitySet, iuk3 (Set.Icc a b) v u =
      (KineticTransport.sphereArea 3)⁻¹ := fun _ ↦ by
    dsimp only [iuk3]; rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
      setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hlen, one_smul]
  simp_rw [hvol]; rw [integral_const, smul_eq_mul, ← KineticTransport.sphereArea_def,
    mul_inv_cancel₀ (KineticTransport.sphereArea_pos (n := 3) (by norm_num)).ne']

private lemma macroDensity_const_iuk3 {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ activitySet)
    (hlen : b - a = 1) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    macroDensity (KineticTransport.sphereMeasure 3)
      (fun (_ : EuclideanSpace ℝ (Fin 3)) v u ↦ c * iuk3 (Set.Icc a b) v u) x = c := by
  rw [macroDensity_apply]
  simp_rw [integral_const_mul]
  rw [← avgCreatedInter_apply, avg_iuk3 hab hsub hlen, mul_one]

private lemma macroFlux_const_iuk3 (s : Set ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    macroFlux (KineticTransport.sphereMeasure 3) (fun v ↦ v.1)
      (fun (_ : EuclideanSpace ℝ (Fin 3)) v u ↦ c * iuk3 s v u) x = 0 := by
  rw [macroFlux_apply]
  exact integral_symmetric_smul_eq_zero fun _ ↦ rfl

private lemma noMemoryTurnOp_const_iuk3 (s : Set ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (v : KineticTransport.UnitSphere 3) (u : ℝ) :
    noMemoryTurnOp (KineticTransport.sphereMeasure 3) (fun _ ↦ 1)
      (fun _ ↦ pearsonWalkKernel 3) (fun _ v' u' ↦ c * iuk3 s v' u') x v u = 0 := by
  rw [noMemoryTurnOp_apply, activityDensity_apply, pearsonWalkKernel_apply, one_mul]
  have hint : ∫ _ : KineticTransport.UnitSphere 3,
    c * iuk3 s v u ∂KineticTransport.sphereMeasure 3 =
      KineticTransport.sphereArea 3 * (c * iuk3 s v u) := by
    rw [integral_const, smul_eq_mul, ← KineticTransport.sphereArea_def]
  have hconst : (fun v' : KineticTransport.UnitSphere 3 ↦ c * iuk3 s v' u) =
      fun _ ↦ c * iuk3 s v u := funext fun _ ↦ rfl
  rw [hconst, hint, ← mul_assoc, inv_mul_cancel₀ (KineticTransport.sphereArea_pos (n := 3)
    (by norm_num)).ne', one_mul, sub_self]

private lemma smoothKineticDensity_const_iuk3 {s : Set ℝ} (hs : MeasurableSet s) (c : ℝ) :
    SmoothKineticDensity (KineticTransport.sphereMeasure 3) (fun v ↦ v.1)
      (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 3)) v u ↦ c * iuk3 s v u) where
  int_f := fun _ _ ↦ (iuk3_int hs).const_mul c
  int_f_vel := by
    intro _ _
    have hsm : AEStronglyMeasurable
        (fun p : KineticTransport.UnitSphere 3 × ℝ ↦ (c * iuk3 s p.1 p.2) • p.1.1)
        (velActMeasure (KineticTransport.sphereMeasure 3)) :=
      ((iuk3_int hs).const_mul c).aestronglyMeasurable.smul
        (continuous_subtype_val.comp continuous_fst).aestronglyMeasurable
    refine Integrable.mono' (g := fun p : KineticTransport.UnitSphere 3 × ℝ ↦ |c * iuk3 s p.1 p.2|)
      ((iuk3_int hs).const_mul c).norm hsm (ae_of_all _ fun p ↦ ?_)
    have hn : ‖p.1.1‖ = 1 := by simp
    rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
  aestr_smulRight := fun _ x ↦ by
    have h0 : (fun p : KineticTransport.UnitSphere 3 × ℝ ↦
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c * iuk3 s p.1 p.2) x).smulRight p.1.1) =
        fun _ ↦ 0 := funext fun _ ↦ by simp [fderiv_const_apply]
    rw [h0]; exact aestronglyMeasurable_const
  bound_x := fun _ x ↦ ⟨1, zero_lt_one, fun _ ↦ 0, integrable_zero _ _ _,
    ae_of_all _ fun p y _ ↦ ⟨differentiableAt_const _, by
      rw [fderiv_const_apply, norm_zero, zero_mul], by
      have h0 : (fun z : EuclideanSpace ℝ (Fin 3) ↦
          fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c * iuk3 s p.1 p.2) z) = fun _ ↦ 0 :=
        funext fun _ ↦ fderiv_const_apply _
      rw [h0]; exact continuousAt_const⟩⟩
  aestr_dt := fun t _ _ ↦ by
    have h0 : (fun p : KineticTransport.UnitSphere 3 × ℝ ↦
        deriv (fun _ : ℝ ↦ c * iuk3 s p.1 p.2) t) = fun _ ↦ 0 :=
      funext fun _ ↦ deriv_const t _
    rw [h0]; exact aestronglyMeasurable_const
  bound_t := fun _ _ _ ↦ ⟨1, zero_lt_one, fun _ ↦ 0, integrable_zero _ _ _,
    ae_of_all _ fun p s _ ↦ ⟨differentiableAt_const _, by rw [deriv_const, norm_zero]⟩⟩

private def pearsonConservativeParams3 :
    ConservativeKineticParams (KineticTransport.sphereMeasure 3) where
  d12 := 1; d21 := 1; d35 := 1; mu13 := 1; mu14 := 1; alpha235 := 1; alpha312 := 1
  eps13 := iuk3 activeSet; eps14 := iuk3 activeSet
  nu235 := iuk3 activeSet; nu312 := iuk3 passiveSet
  rates_nonneg := by norm_num
  kernels_nonneg := fun v u ↦ ⟨iuk3_nn _ v u, iuk3_nn _ v u, iuk3_nn _ v u, iuk3_nn _ v u⟩
  kernels_integrable := ⟨iuk3_int measurableSet_activeSet, iuk3_int measurableSet_activeSet,
    iuk3_int measurableSet_activeSet, iuk3_int measurableSet_passiveSet⟩
  nu235_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _
  nu312_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _
  cons_235 := by
    rw [one_mul, activeSet_def]
    exact avg_iuk3 zero_le_one activeSet_subset_activitySet (by norm_num)
  cons_312 := by
    rw [one_mul, passiveSet_def]
    exact avg_iuk3 (by norm_num) passiveSet_subset_activitySet (by norm_num)

private def pearsonProliferativeParams3 :
    ProliferativeKineticParams (KineticTransport.sphereMeasure 3) (EuclideanSpace ℝ (Fin 3)) where
  d12 := 1; d21 := 1; d35 := 1; mu13 := 1; mu14 := 1; mu32 := 1; alpha235 := 1; alpha322 := 1
  kappa2 := 1; eps13 := iuk3 activeSet; eps14 := iuk3 activeSet; eps32 := iuk3 passiveSet
  nu235 := iuk3 activeSet; nu322 := iuk3 passiveSet
  f2Star := fun _ _ v u ↦ 1 * iuk3 activeSet v u
  rates_nonneg := by norm_num
  kernels_nonneg := fun v u ↦
    ⟨iuk3_nn _ v u, iuk3_nn _ v u, iuk3_nn _ v u, iuk3_nn _ v u, iuk3_nn _ v u⟩
  f2Star_nonneg := fun _ _ v u ↦ by rw [one_mul]; exact iuk3_nn _ v u
  kernels_integrable := ⟨iuk3_int measurableSet_activeSet, iuk3_int measurableSet_activeSet,
    iuk3_int measurableSet_passiveSet, iuk3_int measurableSet_activeSet,
    iuk3_int measurableSet_passiveSet⟩
  nu235_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _
  nu322_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _

/-- Joint non-vacuity witness for `IsConservativeKineticSol`, `SmoothKineticDensity`, and all
hypotheses of `conservative_immune_local_balance` and `conservative_immune_total_mass_constant`
on `Ω = ball 0 1 ⊆ ℝ³`, `D = ballGaussGreenBundle3 0 1`, and `UnitSphere 3`, with strictly
positive parameters, macroscopic densities, and conserved total immune mass. -/
theorem exists_positive_conservativeKineticSol_and_conservation_hyps :
    let μV := KineticTransport.sphereMeasure 3
    let vel : KineticTransport.UnitSphere 3 → EuclideanSpace ℝ (Fin 3) := fun v ↦ v.1
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let D : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
    ∃ (lam : EuclideanSpace ℝ (Fin 3) → ℝ)
      (T0 : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
      (P : ConservativeKineticParams μV)
      (f4 f5 : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
      (f1 f2 f3 : ℝ → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ),
      IsConservativeKineticSol μV vel Ω lam T0 P f4 f5 f1 f2 f3 ∧
      SmoothKineticDensity μV vel f1 ∧
      SmoothKineticDensity μV vel f2 ∧
      SmoothKineticDensity μV vel f3 ∧
      IsGaussGreenBoundaryDomain Ω D ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        macroDensity μV (f2 q.2) q.1 + macroDensity μV (f3 q.2) q.1) (closure Ω ×ˢ Ici 0) ∧
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        fderivDivergence (fun y ↦ macroFlux μV vel (f2 q.2) y +
          macroFlux μV vel (f3 q.2) y) q.1) (closure Ω ×ˢ Ioi 0) ∧
      (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ frontier Ω,
        ⟪macroFlux μV vel (f2 t) x + macroFlux μV vel (f3 t) x, D.outwardNormal x⟫_ℝ = 0) ∧
      (0 < P.d12 ∧ 0 < P.d21 ∧ 0 < P.d35 ∧ 0 < P.mu13 ∧ 0 < P.mu14 ∧
        0 < P.alpha235 ∧ 0 < P.alpha312) ∧
      (∀ x, 0 < macroDensity μV f4 x ∧ 0 < macroDensity μV f5 x) ∧
      (∀ t x, 0 < macroDensity μV (f1 t) x ∧ 0 < macroDensity μV (f2 t) x ∧
        0 < macroDensity μV (f3 t) x) ∧
      0 < ∫ x in Ω, (macroDensity μV (f2 0) x + macroDensity μV (f3 0) x) := by
  intro μV vel Ω D
  let f4 : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun _ v u ↦ 1 * iuk3 activeSet v u
  let f5 : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun _ v u ↦ 2 * iuk3 activeSet v u
  let f1 : ℝ → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun _ _ v u ↦ 1 * iuk3 activeSet v u
  let f2 : ℝ → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun _ _ v u ↦ 2 * iuk3 activeSet v u
  let f3 : ℝ → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun _ _ v u ↦ 1 * iuk3 passiveSet v u
  have hn4 : ∀ x, macroDensity μV f4 x = 1 := fun x ↦ by
    dsimp only [μV, f4]; rw [activeSet_def]
    exact macroDensity_const_iuk3 zero_le_one activeSet_subset_activitySet (by norm_num) 1 x
  have hn5 : ∀ x, macroDensity μV f5 x = 2 := fun x ↦ by
    dsimp only [μV, f5]; rw [activeSet_def]
    exact macroDensity_const_iuk3 zero_le_one activeSet_subset_activitySet (by norm_num) 2 x
  have hn1 : ∀ t x, macroDensity μV (f1 t) x = 1 := fun _ x ↦ by
    dsimp only [μV, f1]; rw [activeSet_def]
    exact macroDensity_const_iuk3 zero_le_one activeSet_subset_activitySet (by norm_num) 1 x
  have hn2 : ∀ t x, macroDensity μV (f2 t) x = 2 := fun _ x ↦ by
    dsimp only [μV, f2]; rw [activeSet_def]
    exact macroDensity_const_iuk3 zero_le_one activeSet_subset_activitySet (by norm_num) 2 x
  have hn3 : ∀ t x, macroDensity μV (f3 t) x = 1 := fun _ x ↦ by
    dsimp only [μV, f3]; rw [passiveSet_def]
    exact macroDensity_const_iuk3 (by norm_num) passiveSet_subset_activitySet (by norm_num) 1 x
  have hflux2 : ∀ t x, macroFlux μV vel (f2 t) x = 0 := fun _ x ↦ macroFlux_const_iuk3 _ 2 x
  have hflux3 : ∀ t x, macroFlux μV vel (f3 t) x = 0 := fun _ x ↦ macroFlux_const_iuk3 _ 1 x
  refine ⟨fun _ ↦ 1, fun _ ↦ pearsonWalkKernel 3, pearsonConservativeParams3, f4, f5, f1, f2, f3,
    ⟨fun _ _ ↦ integral_pearsonWalkKernel (by norm_num), fun t _ x _ v u _ ↦ ?_,
      fun t _ x _ v u _ ↦ ?_, fun t _ x _ v u _ ↦ ?_⟩,
    smoothKineticDensity_const_iuk3 measurableSet_activeSet 1,
    smoothKineticDensity_const_iuk3 measurableSet_activeSet 2,
    smoothKineticDensity_const_iuk3 measurableSet_passiveSet 1,
    isGaussGreenBoundaryDomain_ball3 0 zero_lt_one, isOpen_ball, isBounded_ball, ?_, ?_, ?_,
    by rw [pearsonConservativeParams3]; norm_num,
    fun x ↦ by rw [hn4 x, hn5 x]; norm_num,
    fun t x ↦ by rw [hn1 t x, hn2 t x, hn3 t x]; norm_num, ?_⟩
  · simp only [collOp_const_eq, hn1 t x, hn2 t x, hn3 t x, hn4 x]
    dsimp only [f1]
    rw [deriv_const, transportDeriv_apply, fderiv_const_apply, zero_apply,
      add_zero, noMemoryTurnOp_const_iuk3, zero_add]
    dsimp [pearsonConservativeParams3]; ring
  · simp only [collOp_const_eq, interOp_const_eq, hn1 t x, hn2 t x, hn3 t x, hn5 x]
    dsimp only [f2]
    rw [deriv_const, transportDeriv_apply, fderiv_const_apply, zero_apply,
      add_zero, noMemoryTurnOp_const_iuk3, zero_add]
    dsimp [pearsonConservativeParams3]; ring
  · simp only [collOp_const_eq, interOp_const_eq, hn1 t x, hn2 t x, hn3 t x, hn5 x]
    dsimp only [f3]
    rw [deriv_const, transportDeriv_apply, fderiv_const_apply, zero_apply,
      add_zero, noMemoryTurnOp_const_iuk3, zero_add]
    dsimp [pearsonConservativeParams3]; ring
  · simp_rw [hn2, hn3]; exact continuousOn_const
  · have hdiv0 : (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderivDivergence (fun y ↦
        macroFlux μV vel (f2 q.2) y + macroFlux μV vel (f3 q.2) y) q.1) = fun _ ↦ 0 :=
      funext fun q ↦ by
        simp_rw [hflux2, hflux3, add_zero, fderivDivergence_apply]
        simp [fderiv_const_apply]
    rw [hdiv0]; exact continuousOn_const
  · intro t _ x _; rw [hflux2 t x, hflux3 t x, add_zero, inner_zero_left]
  · simp_rw [hn2, hn3]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne'
      (measure_ball_lt_top.ne)
    linarith

/-- Joint non-vacuity witness for `IsProliferativeKineticSol` and `SmoothKineticDensity` on
`Ω = ball 0 1 ⊆ ℝ³` and `UnitSphere 3`, with strictly positive parameters and macroscopic densities
(including positive equilibrium target `n₂* > 0`). -/
theorem exists_positive_proliferativeKineticSol :
    let μV := KineticTransport.sphereMeasure 3
    let vel : KineticTransport.UnitSphere 3 → EuclideanSpace ℝ (Fin 3) := fun v ↦ v.1
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    ∃ (lam : EuclideanSpace ℝ (Fin 3) → ℝ)
      (T0 : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
      (P : ProliferativeKineticParams μV (EuclideanSpace ℝ (Fin 3)))
      (f4 f5 : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
      (f1 f2 f3 : ℝ → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ),
      IsProliferativeKineticSol μV vel Ω lam T0 P f4 f5 f1 f2 f3 ∧
      SmoothKineticDensity μV vel f1 ∧
      SmoothKineticDensity μV vel f2 ∧
      SmoothKineticDensity μV vel f3 ∧
      (0 < P.d12 ∧ 0 < P.d21 ∧ 0 < P.d35 ∧ 0 < P.mu13 ∧ 0 < P.mu14 ∧ 0 < P.mu32 ∧
        0 < P.alpha235 ∧ 0 < P.alpha322 ∧ 0 < P.kappa2) ∧
      (∀ x, 0 < macroDensity μV f4 x ∧ 0 < macroDensity μV f5 x) ∧
      (∀ t x, 0 < macroDensity μV (P.f2Star t) x ∧ 0 < macroDensity μV (f1 t) x ∧
        0 < macroDensity μV (f2 t) x ∧ 0 < macroDensity μV (f3 t) x) := by
  intro μV vel Ω
  let f4 : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun _ v u ↦ 1 * iuk3 activeSet v u
  let f5 : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun _ v u ↦ 6 * iuk3 activeSet v u
  let f1 : ℝ → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun _ _ v u ↦ (5 / 2) * iuk3 activeSet v u
  let f2 : ℝ → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun _ _ v u ↦ 2 * iuk3 activeSet v u
  let f3 : ℝ → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun _ _ v u ↦ 1 * iuk3 passiveSet v u
  have hn4 : ∀ x, macroDensity μV f4 x = 1 := fun x ↦ by
    dsimp only [μV, f4]; rw [activeSet_def]
    exact macroDensity_const_iuk3 zero_le_one activeSet_subset_activitySet (by norm_num) 1 x
  have hn5 : ∀ x, macroDensity μV f5 x = 6 := fun x ↦ by
    dsimp only [μV, f5]; rw [activeSet_def]
    exact macroDensity_const_iuk3 zero_le_one activeSet_subset_activitySet (by norm_num) 6 x
  have hn1 : ∀ t x, macroDensity μV (f1 t) x = 5 / 2 := fun _ x ↦ by
    dsimp only [μV, f1]; rw [activeSet_def]
    exact macroDensity_const_iuk3 zero_le_one activeSet_subset_activitySet (by norm_num) (5 / 2) x
  have hn2 : ∀ t x, macroDensity μV (f2 t) x = 2 := fun _ x ↦ by
    dsimp only [μV, f2]; rw [activeSet_def]
    exact macroDensity_const_iuk3 zero_le_one activeSet_subset_activitySet (by norm_num) 2 x
  have hn3 : ∀ t x, macroDensity μV (f3 t) x = 1 := fun _ x ↦ by
    dsimp only [μV, f3]; rw [passiveSet_def]
    exact macroDensity_const_iuk3 (by norm_num) passiveSet_subset_activitySet (by norm_num) 1 x
  have hn2s : ∀ t x, macroDensity μV (pearsonProliferativeParams3.f2Star t) x = 1 := fun _ x ↦ by
    dsimp only [μV, pearsonProliferativeParams3]; rw [activeSet_def]
    exact macroDensity_const_iuk3 zero_le_one activeSet_subset_activitySet (by norm_num) 1 x
  refine ⟨fun _ ↦ 1, fun _ ↦ pearsonWalkKernel 3, pearsonProliferativeParams3, f4, f5, f1, f2, f3,
    ⟨fun _ _ ↦ integral_pearsonWalkKernel (by norm_num), fun t _ x _ v u _ ↦ ?_,
      fun t _ x _ v u _ ↦ ?_, fun t _ x _ v u _ ↦ ?_⟩,
    smoothKineticDensity_const_iuk3 measurableSet_activeSet (5 / 2),
    smoothKineticDensity_const_iuk3 measurableSet_activeSet 2,
    smoothKineticDensity_const_iuk3 measurableSet_passiveSet 1,
    by rw [pearsonProliferativeParams3]; norm_num,
    fun x ↦ by rw [hn4 x, hn5 x]; norm_num,
    fun t x ↦ by rw [hn2s t x, hn1 t x, hn2 t x, hn3 t x]; norm_num⟩
  · simp only [collOp_const_eq, hn1 t x, hn2 t x, hn3 t x, hn4 x]
    dsimp only [f1]
    rw [deriv_const, transportDeriv_apply, fderiv_const_apply, zero_apply,
      add_zero, noMemoryTurnOp_const_iuk3, zero_add]
    dsimp [pearsonProliferativeParams3]; ring
  · simp only [collOp_const_eq, interOp_const_eq, selfRegOp_apply, hn1 t x, hn2 t x, hn3 t x,
      hn5 x]
    dsimp only [f2]
    rw [deriv_const, transportDeriv_apply, fderiv_const_apply, zero_apply,
      add_zero, noMemoryTurnOp_const_iuk3, zero_add]
    dsimp [pearsonProliferativeParams3]; ring
  · simp only [collOp_const_eq, interOp_const_eq, hn2 t x, hn3 t x, hn5 x]
    dsimp only [f3]
    rw [deriv_const, transportDeriv_apply, fderiv_const_apply, zero_apply,
      add_zero, noMemoryTurnOp_const_iuk3, zero_add]
    dsimp [pearsonProliferativeParams3]; ring
end Witnesses
end Papers.arxiv_2410_17420
