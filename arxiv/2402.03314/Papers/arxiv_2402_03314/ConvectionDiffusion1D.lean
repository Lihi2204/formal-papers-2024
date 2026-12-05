module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Results on a Mixed Finite Element Approach for a Model Convection-Diffusion
   Problem", arXiv:2402.03314 (v1), https://arxiv.org/abs/2402.03314. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import Papers.arxiv_2402_03314.AbstractSPLS
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
public import TauCeti.Analysis.Sobolev.Wkp.Basic

/-!
# 1D Model Convection–Diffusion Problem and Uniform-Mesh Spaces

Formalization of the 1D model convection–diffusion problem (`eq:1d-model`, `VF1d`) and uniform-mesh
finite element spaces (`M_h`, `V_h^{PG}`, `V_h^{P2}`, and the nodal interpolant `u_I`) from
Sections 1, 2, 4, and 5 of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».H10Unit` and `Papers.«arxiv-2402.03314».L2Unit`: canonical `H¹₀(0, 1)`
  and `L²(0, 1)` carriers via `TauCeti.W1p0` and `MeasureTheory.UnitIntervalL2`.
* `Papers.«arxiv-2402.03314».dirichletInner`, `Papers.«arxiv-2402.03314».convectionInner`, and
  `Papers.«arxiv-2402.03314».cdBilin`: the Dirichlet inner product `a₀(u, v) = (u', v')`,
  antisymmetric convection form `(u', v)`, and model bilinear form `b(v, u) = ε a₀(u, v) + (u', v)`.
* `Papers.«arxiv-2402.03314».existsUnique_vf1d`: continuous well-posedness of `VF1d` for `ε > 0`.
* `Papers.«arxiv-2402.03314».hatH10`, `Papers.«arxiv-2402.03314».p1TrialSpace`,
  `Papers.«arxiv-2402.03314».bubbleH10`, `Papers.«arxiv-2402.03314».pgTestSpace`,
  `Papers.«arxiv-2402.03314».p2TestSpace`, and `Papers.«arxiv-2402.03314».p1InterpH10`:
  uniform-mesh finite element spaces and nodal interpolant on `[0, 1]`.

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Model BVP and variational form (`\label{eq:1d-model}`, `\label{VF1d}`, L442–460):
  `dirichletInner`, `convectionInner`, `cdBilin`, `existsUnique_vf1d`.
* Uniform mesh, `C^0-P^1` trial space `\M_h`, quadratic bubbles `B_i`, upwinding Petrov–Galerkin
  space `V_h`, `C^0-P^2` space, and nodal interpolant `u_I` (L621–626, L868–876, L1154, L1187):
  `meshStep`, `meshNode`, `hatH10`, `p1TrialSpace`, `bubbleH10`, `pgTestSpace`, `p2TestSpace`,
  `p1InterpH10`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2402_03314

/-! ### Canonical 1D Sobolev and `L²` Spaces -/

/-- The open unit interval `(0, 1)` as a topological open set in `ℝ`. -/
abbrev unitIntervalOpen : TopologicalSpace.Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- The canonical Sobolev space `H¹(0, 1) = W^{1,2}((0, 1))`. -/
abbrev H1Unit : Type := TauCeti.W1p volume unitIntervalOpen 2

/-- The canonical homogeneous Sobolev space `H¹₀(0, 1) = W^{1,2}_0((0, 1))`. -/
abbrev H10Unit : Type := TauCeti.W1p0 volume unitIntervalOpen 2

/-- The canonical second-order Sobolev space `H²(0, 1) = W^{2,2}((0, 1))`. -/
abbrev H2Unit : Type := TauCeti.Wkp volume unitIntervalOpen 2 2

/-- The canonical Lebesgue space `L²(0, 1)`. -/
abbrev L2Unit : Type := MeasureTheory.UnitIntervalL2

/-- Canonical continuous representative of `u ∈ H¹₀(0, 1)` on `[0, 1]`. -/
def contRep (u : H10Unit) : C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one (u : H1Unit)

theorem contRep_def (u : H10Unit) :
    contRep u = TauCeti.W1p.intervalRepresentativeL zero_lt_one (u : H1Unit) := by
  rfl

@[simp]
theorem contRep_zero_apply (x : Icc (0 : ℝ) 1) : contRep 0 x = 0 := by
  simp [contRep_def]

@[simp]
theorem contRep_add_apply (u v : H10Unit) (x : Icc (0 : ℝ) 1) :
    contRep (u + v) x = contRep u x + contRep v x := by
  simp [contRep_def]

@[simp]
theorem contRep_sub_apply (u v : H10Unit) (x : Icc (0 : ℝ) 1) :
    contRep (u - v) x = contRep u x - contRep v x := by
  simp [contRep_def]

@[simp]
theorem contRep_smul_apply (c : ℝ) (u : H10Unit) (x : Icc (0 : ℝ) 1) :
    contRep (c • u) x = c * contRep u x := by
  simp [contRep_def]

theorem contRep_eq_of_value_ae {u : H10Unit} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hae : TauCeti.W1p.value (u : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f)
    (x : Icc (0 : ℝ) 1) :
    contRep u x = f x.1 := by
  let wC : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.1, hf.domRestrict⟩
  have hwC : TauCeti.W1p.intervalRepresentativeL zero_lt_one (u : H1Unit) = wC := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with t ht hvt
    rw [hvt]
    dsimp [wC]
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    rfl
  rw [contRep_def, hwC]
  rfl

@[simp]
theorem contRep_zero (u : H10Unit) : contRep u 0 = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.fst htr

@[simp]
theorem contRep_one (u : H10Unit) : contRep u 1 = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.snd htr

/-- Almost-everywhere agreement between `W1p.value u` and `contRep u` on `(0, 1)`. -/
theorem value_ae_eq_contRep (u : H10Unit) :
    TauCeti.W1p.value (u : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ contRep u (projIcc 0 1 zero_le_one t) :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (u : H1Unit)

/-- Fundamental theorem of calculus for `contRep u` on `[0, 1]`. -/
theorem integral_gradient_eq_contRep_sub (u : H10Unit) (s t : Icc (0 : ℝ) 1) :
    ∫ r in s.1..t.1, TauCeti.W1p.gradient (u : H1Unit) r = contRep u t - contRep u s :=
  TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one (u : H1Unit) s t

/-- Zero total integral of `u'` over `[0, 1]` for `u ∈ H¹₀(0, 1)`. -/
@[simp]
theorem integral_gradient_eq_zero (u : H10Unit) :
    ∫ r in (0 : ℝ)..1, TauCeti.W1p.gradient (u : H1Unit) r = 0 :=
  TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule zero_le_one u.2

/-- Integral representation `contRep u t = ∫₀ᵗ u'(r) dr` for `u ∈ H¹₀(0, 1)`. -/
theorem contRep_eq_integral_gradient (u : H10Unit) (t : Icc (0 : ℝ) 1) :
    contRep u t = ∫ r in (0 : ℝ)..t.1, TauCeti.W1p.gradient (u : H1Unit) r := by
  simpa [contRep_zero] using (integral_gradient_eq_contRep_sub u 0 t).symm

/-! ### Dirichlet Inner Product, Friedrichs–Poincaré, and `VF1d` Bilinear Forms -/

/-- The `H¹₀(0, 1)` Dirichlet inner product `a₀(u, v) = (u', v')`. -/
def dirichletInner (u v : H10Unit) : ℝ :=
  ⟪TauCeti.W1p.gradient (u : H1Unit), TauCeti.W1p.gradient (v : H1Unit)⟫_ℝ

theorem dirichletInner_def (u v : H10Unit) :
    dirichletInner u v =
      ⟪TauCeti.W1p.gradient (u : H1Unit), TauCeti.W1p.gradient (v : H1Unit)⟫_ℝ := by
  rfl

/-- The `H¹₀(0, 1)` seminorm/norm `|u| = ‖u'‖_{L²(0, 1)}`. -/
def dirichletSeminorm (u : H10Unit) : ℝ :=
  ‖TauCeti.W1p.gradient (u : H1Unit)‖

theorem dirichletSeminorm_def (u : H10Unit) :
    dirichletSeminorm u = ‖TauCeti.W1p.gradient (u : H1Unit)‖ := by
  rfl

@[simp]
theorem dirichletSeminorm_nonneg (u : H10Unit) : 0 ≤ dirichletSeminorm u :=
  norm_nonneg _

theorem dirichletInner_self_eq_sq (u : H10Unit) :
    dirichletInner u u = dirichletSeminorm u ^ 2 :=
  real_inner_self_eq_norm_sq _

theorem dirichletInner_symm (u v : H10Unit) : dirichletInner u v = dirichletInner v u :=
  real_inner_comm _ _

theorem dirichletInner_eq_integral (u v : H10Unit) :
    dirichletInner u v =
      ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient (u : H1Unit) x * TauCeti.W1p.gradient (v : H1Unit) x := by
  rw [dirichletInner, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  congr 1 with x
  simp [RCLike.inner_apply, mul_comm]

theorem dirichletSeminorm_sq_eq_integral (u : H10Unit) :
    dirichletSeminorm u ^ 2 = ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient (u : H1Unit) x) ^ 2 := by
  rw [← dirichletInner_self_eq_sq, dirichletInner_eq_integral]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

theorem abs_dirichletInner_le (u v : H10Unit) :
    |dirichletInner u v| ≤ dirichletSeminorm u * dirichletSeminorm v :=
  abs_real_inner_le_norm _ _

/-- **1D Friedrichs–Poincaré inequality on `H¹₀(0, 1)`**: `‖u‖_{L²(0, 1)} ≤ |u|`. -/
theorem friedrichs_poincare_unit (u : H10Unit) :
    ‖TauCeti.W1p.value (u : H1Unit)‖ ≤ dirichletSeminorm u := by
  have : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    ⟨by simp⟩
  set g : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) := TauCeti.W1p.gradient (u : H1Unit)
  have hint_g : IntegrableOn (fun x ↦ g x) (Ioo 0 1) :=
    (Lp.memLp g).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hint_abs : IntegrableOn (fun x ↦ |g x|) (Ioo 0 1) := hint_g.norm
  have hint_sq : IntegrableOn (fun x ↦ (g x) ^ 2) (Ioo 0 1) := by
    have h1 := (Lp.memLp g).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have h2 : Integrable (fun x ↦ (g x) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simpa [g, Real.norm_eq_abs, sq_abs] using h1
    exact h2
  have hival_g : IntervalIntegrable (fun x ↦ g x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint_g
  have hival_abs : IntervalIntegrable (fun x ↦ |g x|) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint_abs
  have hival_sq : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint_sq
  set C : ℝ := ∫ x in (0 : ℝ)..1, |g x|
  have hC_sq : C ^ 2 ≤ dirichletSeminorm u ^ 2 := by
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (|g x| - C) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
    have hexp : ∫ x in (0 : ℝ)..1, (|g x| - C) ^ 2 =
        (∫ x in (0 : ℝ)..1, (g x) ^ 2) - C ^ 2 := by
      have hid : ∀ x : ℝ, (|g x| - C) ^ 2 = (g x) ^ 2 - 2 * C * |g x| + C ^ 2 := fun x ↦ by
        rw [sub_sq, sq_abs]
        ring
      simp_rw [hid]
      rw [intervalIntegral.integral_add
            (hival_sq.sub (hival_abs.const_mul (2 * C)))
            intervalIntegrable_const,
          intervalIntegral.integral_sub hival_sq (hival_abs.const_mul (2 * C)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, C]
      ring
    rw [hexp] at hnonneg
    have hdsq : dirichletSeminorm u ^ 2 = ∫ x in (0 : ℝ)..1, (g x) ^ 2 :=
      dirichletSeminorm_sq_eq_integral u
    linarith
  have hpt : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), (contRep u ⟨t, Ioo_subset_Icc_self ht⟩) ^ 2 ≤
      dirichletSeminorm u ^ 2 := by
    intro t ht
    have hrep := contRep_eq_integral_gradient u ⟨t, Ioo_subset_Icc_self ht⟩
    have habs : |contRep u ⟨t, Ioo_subset_Icc_self ht⟩| ≤ C := by
      rw [hrep]
      calc |∫ r in (0 : ℝ)..t, g r|
          ≤ ∫ r in (0 : ℝ)..t, |g r| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1.le
        _ ≤ ∫ r in (0 : ℝ)..1, |g r| :=
            intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2.le
              (Filter.Eventually.of_forall fun x ↦ abs_nonneg (g x)) hival_abs
    calc (contRep u ⟨t, Ioo_subset_Icc_self ht⟩) ^ 2
        = |contRep u ⟨t, Ioo_subset_Icc_self ht⟩| ^ 2 := (sq_abs _).symm
      _ ≤ C ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg (abs_nonneg _),
          abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one
            fun _ _ ↦ abs_nonneg _)])
      _ ≤ dirichletSeminorm u ^ 2 := hC_sq
  have hae_pt : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (TauCeti.W1p.value (u : H1Unit) t) ^ 2 ≤ dirichletSeminorm u ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, value_ae_eq_contRep u] with t ht hval
    rw [hval, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    exact hpt t ht
  have hv_sq_int : IntegrableOn (fun t ↦ (TauCeti.W1p.value (u : H1Unit) t) ^ 2) (Ioo 0 1) := by
    have h1 := ((Lp.memLp (TauCeti.W1p.value (u : H1Unit))).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top)
    have h2 : Integrable (fun t ↦ (TauCeti.W1p.value (u : H1Unit) t) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simpa [Real.norm_eq_abs, sq_abs] using h1
    exact h2
  have hnorm_sq : ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 ≤ dirichletSeminorm u ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq (u : H1Unit)]
    calc ∫ t in Ioo (0 : ℝ) 1, (TauCeti.W1p.value (u : H1Unit) t) ^ 2
        ≤ ∫ _ in Ioo (0 : ℝ) 1, dirichletSeminorm u ^ 2 :=
          integral_mono_ae hv_sq_int (integrableOn_const measure_Ioo_lt_top.ne) hae_pt
      _ = dirichletSeminorm u ^ 2 := by
          simp [Measure.real]
  nlinarith [norm_nonneg (TauCeti.W1p.value (u : H1Unit)), dirichletSeminorm_nonneg u]

theorem norm_sq_le_two_mul_dirichletSeminorm_sq (u : H10Unit) :
    ‖u‖ ^ 2 ≤ 2 * dirichletSeminorm u ^ 2 := by
  change ‖(u : H1Unit)‖ ^ 2 ≤ 2 * dirichletSeminorm u ^ 2
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hfp := friedrichs_poincare_unit u
  have hfp2 : ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 ≤ dirichletSeminorm u ^ 2 :=
    sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (dirichletSeminorm_nonneg u)])
  change ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 + dirichletSeminorm u ^ 2 ≤
    2 * dirichletSeminorm u ^ 2
  linarith

/-- Continuous bilinear form for `a₀(u, v) = (u', v')` on `H¹₀(0, 1)`. -/
def dirichletBilin : H10Unit →L[ℝ] H10Unit →L[ℝ] ℝ :=
  let gL : H10Unit →L[ℝ] Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    TauCeti.W1p.gradientL.comp
      (TauCeti.w1p0Submodule volume unitIntervalOpen 2).toSubmodule.subtypeL
  (innerSL ℝ).bilinearComp gL gL

@[simp]
theorem dirichletBilin_apply (u v : H10Unit) : dirichletBilin u v = dirichletInner u v := by
  simp only [dirichletBilin, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply,
    TauCeti.W1p.gradientL_apply, dirichletInner]

@[simp]
theorem dirichletInner_zero_left (v : H10Unit) : dirichletInner 0 v = 0 := by
  rw [← dirichletBilin_apply, map_zero, zero_apply]

@[simp]
theorem dirichletInner_zero_right (u : H10Unit) : dirichletInner u 0 = 0 := by
  rw [← dirichletBilin_apply, map_zero]

theorem dirichletInner_add_left (u₁ u₂ v : H10Unit) :
    dirichletInner (u₁ + u₂) v = dirichletInner u₁ v + dirichletInner u₂ v := by
  simp [← dirichletBilin_apply]

theorem dirichletInner_add_right (u v₁ v₂ : H10Unit) :
    dirichletInner u (v₁ + v₂) = dirichletInner u v₁ + dirichletInner u v₂ := by
  simp [← dirichletBilin_apply]

theorem dirichletInner_sub_left (u₁ u₂ v : H10Unit) :
    dirichletInner (u₁ - u₂) v = dirichletInner u₁ v - dirichletInner u₂ v := by
  simp [← dirichletBilin_apply]

theorem dirichletInner_sub_right (u v₁ v₂ : H10Unit) :
    dirichletInner u (v₁ - v₂) = dirichletInner u v₁ - dirichletInner u v₂ := by
  simp [← dirichletBilin_apply]

theorem dirichletInner_smul_left (c : ℝ) (u v : H10Unit) :
    dirichletInner (c • u) v = c * dirichletInner u v := by
  simp [← dirichletBilin_apply]

theorem dirichletInner_smul_right (c : ℝ) (u v : H10Unit) :
    dirichletInner u (c • v) = c * dirichletInner u v := by
  simp [← dirichletBilin_apply]

theorem dirichletInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → H10Unit) (v : H10Unit) :
    dirichletInner (∑ i ∈ s, f i) v = ∑ i ∈ s, dirichletInner (f i) v := by
  simp [← dirichletBilin_apply, map_sum]

theorem dirichletInner_sum_right {ι : Type*} (s : Finset ι) (u : H10Unit) (g : ι → H10Unit) :
    dirichletInner u (∑ i ∈ s, g i) = ∑ i ∈ s, dirichletInner u (g i) := by
  simp [← dirichletBilin_apply, map_sum]

/-- The 1D convection bilinear form `(u', v) = ∫₀¹ u'(x) v(x) dx` on `H¹₀(0, 1)`. -/
def convectionInner (u v : H10Unit) : ℝ :=
  ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient (u : H1Unit) x * TauCeti.W1p.value (v : H1Unit) x

theorem convectionInner_eq_integral (u v : H10Unit) :
    convectionInner u v =
      ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient (u : H1Unit) x * TauCeti.W1p.value (v : H1Unit) x := by
  rfl

/-- **Skew-symmetry of convection on `H¹₀(0, 1)`**: `(u', v) = -(v', u)`. -/
theorem convectionInner_skew (u v : H10Unit) :
    convectionInner u v = -convectionInner v u := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one
    (v : H1Unit) (u : H1Unit)
  have htru := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.2
  have htrv := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one v.2
  rw [htru, htrv] at hibp
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, zero_sub] at hibp
  have h1 : convectionInner u v =
      ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (v : H1Unit) (projIcc 0 1 zero_le_one t) *
          TauCeti.W1p.gradient (u : H1Unit) t := by
    rw [convectionInner, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_contRep v] with t hv
    rw [hv, mul_comm]
    rfl
  have h2 : convectionInner v u =
      ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.gradient (v : H1Unit) t *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (u : H1Unit)
            (projIcc 0 1 zero_le_one t) := by
    rw [convectionInner, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_contRep u] with t hu
    rw [hu]
    rfl
  rw [h1, h2, hibp]

@[simp]
theorem convectionInner_self (u : H10Unit) : convectionInner u u = 0 := by
  have h := convectionInner_skew u u
  linarith

theorem abs_convectionInner_le (u v : H10Unit) :
    |convectionInner u v| ≤ dirichletSeminorm u * dirichletSeminorm v := by
  have hinner : convectionInner u v =
      ⟪TauCeti.W1p.gradient (u : H1Unit), TauCeti.W1p.value (v : H1Unit)⟫_ℝ := by
    rw [convectionInner, MeasureTheory.L2.inner_def,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    congr 1 with x
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner]
  calc |⟪TauCeti.W1p.gradient (u : H1Unit), TauCeti.W1p.value (v : H1Unit)⟫_ℝ|
      ≤ ‖TauCeti.W1p.gradient (u : H1Unit)‖ * ‖TauCeti.W1p.value (v : H1Unit)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ dirichletSeminorm u * dirichletSeminorm v :=
        mul_le_mul_of_nonneg_left (friedrichs_poincare_unit v) (dirichletSeminorm_nonneg u)

/-- Continuous bilinear form for `convectionInner` on `H¹₀(0, 1)`. -/
def convectionBilin : H10Unit →L[ℝ] H10Unit →L[ℝ] ℝ :=
  let gL : H10Unit →L[ℝ] Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    TauCeti.W1p.gradientL.comp
      (TauCeti.w1p0Submodule volume unitIntervalOpen 2).toSubmodule.subtypeL
  let vL : H10Unit →L[ℝ] Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    TauCeti.W1p0.valueL
  (innerSL ℝ).bilinearComp gL vL

@[simp]
theorem convectionBilin_apply (u v : H10Unit) : convectionBilin u v = convectionInner u v := by
  simp only [convectionBilin, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p0.valueL_apply, innerSL_apply_apply]
  rw [convectionInner, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  congr 1 with x
  simp [RCLike.inner_apply, mul_comm]

@[simp]
theorem convectionInner_zero_left (v : H10Unit) : convectionInner 0 v = 0 := by
  rw [← convectionBilin_apply, map_zero, zero_apply]

@[simp]
theorem convectionInner_zero_right (u : H10Unit) : convectionInner u 0 = 0 := by
  rw [← convectionBilin_apply, map_zero]

theorem convectionInner_add_left (u₁ u₂ v : H10Unit) :
    convectionInner (u₁ + u₂) v = convectionInner u₁ v + convectionInner u₂ v := by
  simp [← convectionBilin_apply]

theorem convectionInner_add_right (u v₁ v₂ : H10Unit) :
    convectionInner u (v₁ + v₂) = convectionInner u v₁ + convectionInner u v₂ := by
  simp [← convectionBilin_apply]

theorem convectionInner_sub_left (u₁ u₂ v : H10Unit) :
    convectionInner (u₁ - u₂) v = convectionInner u₁ v - convectionInner u₂ v := by
  simp [← convectionBilin_apply]

theorem convectionInner_sub_right (u v₁ v₂ : H10Unit) :
    convectionInner u (v₁ - v₂) = convectionInner u v₁ - convectionInner u v₂ := by
  simp [← convectionBilin_apply]

theorem convectionInner_smul_left (c : ℝ) (u v : H10Unit) :
    convectionInner (c • u) v = c * convectionInner u v := by
  simp [← convectionBilin_apply]

theorem convectionInner_smul_right (c : ℝ) (u v : H10Unit) :
    convectionInner u (c • v) = c * convectionInner u v := by
  simp [← convectionBilin_apply]

theorem convectionInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → H10Unit) (v : H10Unit) :
    convectionInner (∑ i ∈ s, f i) v = ∑ i ∈ s, convectionInner (f i) v := by
  simp [← convectionBilin_apply, map_sum]

theorem convectionInner_sum_right {ι : Type*} (s : Finset ι) (u : H10Unit) (g : ι → H10Unit) :
    convectionInner u (∑ i ∈ s, g i) = ∑ i ∈ s, convectionInner u (g i) := by
  simp [← convectionBilin_apply, map_sum]

/-- The 1D convection–diffusion bilinear form `b(v, u) = ε a₀(u, v) + (u', v)` (`VF1d`, L456). -/
def cdBilin (ε : ℝ) : H10Unit →L[ℝ] H10Unit →L[ℝ] ℝ :=
  ε • dirichletBilin.flip + convectionBilin.flip

@[simp]
theorem cdBilin_apply (ε : ℝ) (v u : H10Unit) :
    cdBilin ε v u = ε * dirichletInner u v + convectionInner u v := by
  simp [cdBilin]

/-- Coercivity identity `b(u, u) = ε |u|²` on `H¹₀(0, 1)`. -/
theorem cdBilin_self (ε : ℝ) (u : H10Unit) :
    cdBilin ε u u = ε * dirichletSeminorm u ^ 2 := by
  simp [cdBilin, dirichletInner_self_eq_sq]

/-- The right-hand side functional `v ↦ (f, v)_{L²(0, 1)}` for `f ∈ L²(0, 1)`. -/
def rhsFunctional (f : L2Unit) : StrongDual ℝ H10Unit :=
  (InnerProductSpace.toDual ℝ L2Unit f).comp
    (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))

theorem rhsFunctional_apply (f : L2Unit) (v : H10Unit) :
    rhsFunctional f v = ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value (v : H1Unit) x := by
  change ⟪f, TauCeti.W1p0.valueL v⟫_ℝ = _
  rw [TauCeti.W1p0.valueL_apply, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [RCLike.inner_apply, mul_comm]

/-- **Continuous well-posedness of `VF1d` (`L456–460`)**: for `ε > 0` and `f ∈ L²(0, 1)`, there
exists a unique `u ∈ H¹₀(0, 1)` such that `b(v, u) = (f, v)` for all `v ∈ H¹₀(0, 1)`. -/
theorem existsUnique_vf1d {ε : ℝ} (hε : 0 < ε) (f : L2Unit) :
    ∃! u : H10Unit, ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v := by
  have hcoer : IsCoercive (cdBilin ε).flip := by
    refine ⟨ε / 2, half_pos hε, fun u ↦ ?_⟩
    rw [ContinuousLinearMap.flip_apply, cdBilin_self]
    have hnorm := norm_sq_le_two_mul_dirichletSeminorm_sq u
    nlinarith
  exact hcoer.existsUnique_forall_eq (rhsFunctional f)

/-! ### Lipschitz Constructor for `H¹₀(0, 1)` -/

/-- Lift a Lipschitz function `f : ℝ → ℝ` vanishing at `0` and `1` with bounded measurable a.e.
derivative `f'` on `(0, 1)` into `H¹₀(0, 1)`. -/
def ofLipschitzBoundaryZero {K : NNReal} {f f' : ℝ → ℝ} (hf_lip : LipschitzWith K f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf'_meas : AEStronglyMeasurable f' (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf'_bound : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖f' x‖ ≤ (K : ℝ))
    (hderiv : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt f (f' x) x) : H10Unit := by
  have hf_mem : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MeasureTheory.memLp_unitInterval_of_continuousOn hf_lip.continuous.continuousOn
  have hf'_mem : MemLp f' 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound hf'_meas (K : ℝ) hf'_bound
  have hw_line : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen f f' 1 := by
    refine hf_lip.locallyLipschitz.locallyLipschitzOn.hasWeakLineDerivOn ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hderiv] with x hx hxΩ
    simpa using (hx hxΩ).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hw_fderiv : TauCeti.HasWeakFDerivOn volume unitIntervalOpen f
      (fun x ↦ innerSL ℝ ((hf'_mem.toLp f') x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hsmul := hw_line.smul_direction v
    have hv1 : v • (1 : ℝ) = v := (smul_eq_mul v 1).trans (mul_one v)
    rw [hv1] at hsmul
    refine hsmul.congr_ae_deriv ?_
    filter_upwards [hf'_mem.coeFn_toLp] with x hx
    simp [hx, smul_eq_mul]
  have hw_lp : TauCeti.HasWeakFDerivOn volume unitIntervalOpen
      (hf_mem.toLp f) (fun x ↦ innerSL ℝ ((hf'_mem.toLp f') x)) :=
    hw_fderiv.congr_ae hf_mem.coeFn_toLp.symm
  let u1 : H1Unit := TauCeti.W1p.mk (hf_mem.toLp f) (hf'_mem.toLp f') hw_lp
  have hmem0 : u1 ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero
      (by norm_num : (2 : ENNReal) ≠ ⊤) zero_lt_one,
      TauCeti.W1p.intervalTraceL_apply]
    let wC : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.1, hf_lip.continuous.comp continuous_subtype_val⟩
    have hwC : TauCeti.W1p.intervalRepresentativeL zero_lt_one u1 = wC := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
      have hval : TauCeti.W1p.value u1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
        rw [TauCeti.W1p.value_mk]
        exact hf_mem.coeFn_toLp
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hval] with t ht hvt
      rw [hvt]
      simp [wC, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    rw [hwC]
    ext <;> simp [wC, Icc.coe_zero, Icc.coe_one, hf0, hf1]
  exact ⟨u1, hmem0⟩

theorem value_ofLipschitzBoundaryZero_ae {K : NNReal} {f f' : ℝ → ℝ} (hf_lip : LipschitzWith K f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf'_meas : AEStronglyMeasurable f' (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf'_bound : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖f' x‖ ≤ (K : ℝ))
    (hderiv : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt f (f' x) x) :
    TauCeti.W1p.value (ofLipschitzBoundaryZero hf_lip hf0 hf1 hf'_meas hf'_bound hderiv : H1Unit)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
  unfold ofLipschitzBoundaryZero
  rw [TauCeti.W1p.value_mk]
  exact (MeasureTheory.memLp_unitInterval_of_continuousOn hf_lip.continuous.continuousOn).coeFn_toLp

theorem gradient_ofLipschitzBoundaryZero_ae {K : NNReal} {f f' : ℝ → ℝ}
    (hf_lip : LipschitzWith K f) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf'_meas : AEStronglyMeasurable f' (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf'_bound : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖f' x‖ ≤ (K : ℝ))
    (hderiv : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt f (f' x) x) :
    TauCeti.W1p.gradient
      (ofLipschitzBoundaryZero hf_lip hf0 hf1 hf'_meas hf'_bound hderiv : H1Unit)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f' := by
  unfold ofLipschitzBoundaryZero
  rw [TauCeti.W1p.gradient_mk]
  exact (MemLp.of_bound hf'_meas (K : ℝ) hf'_bound).coeFn_toLp

/-! ### Uniform Mesh Spaces (`M_h`, `V_h^{PG}`, `V_h^{P2}`, and Nodal Interpolant `u_I`) -/

/-- Uniform mesh size `h = 1 / n` on `[0, 1]`. -/
def meshStep (n : ℕ) : ℝ := 1 / (n : ℝ)

theorem meshStep_def (n : ℕ) : meshStep n = 1 / (n : ℝ) := by
  rfl

/-- Uniform mesh node `x_j = j / n` on `[0, 1]`. -/
def meshNode (n j : ℕ) : ℝ := (j : ℝ) / (n : ℝ)

theorem meshNode_def (n j : ℕ) : meshNode n j = (j : ℝ) / (n : ℝ) := by
  rfl

theorem meshStep_eq_uniformMeshStep (n : ℕ) :
    meshStep n = Real.uniformMeshStep 0 1 n := by
  simp [meshStep, Real.uniformMeshStep_def]

theorem meshNode_eq_uniformMeshNode (n j : ℕ) :
    meshNode n j = Real.uniformMeshNode 0 1 n j := by
  simp [meshNode, Real.uniformMeshNode_def, Real.uniformMeshStep_def, div_eq_mul_inv, mul_comm]

theorem meshStep_pos {n : ℕ} (hn : 1 ≤ n) : 0 < meshStep n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  exact one_div_pos.2 hn'

/-- Piecewise-linear hat basis function `φ_j` (`0 < j < n`) on the uniform mesh of `[0, 1]`. -/
def hatFun (n j : ℕ) (x : ℝ) : ℝ :=
  Real.hatBasisFun 0 1 n j x

theorem hatFun_apply (n j : ℕ) (x : ℝ) : hatFun n j x = Real.hatBasisFun 0 1 n j x := by
  rfl

/-- Weak derivative of `hatFun n j` on `(0, 1)`. -/
def hatDerivFun (n j : ℕ) (x : ℝ) : ℝ :=
  if meshNode n (j - 1) < x ∧ x < meshNode n j then (n : ℝ)
  else if meshNode n j < x ∧ x < meshNode n (j + 1) then -(n : ℝ)
  else 0

theorem hatDerivFun_apply (n j : ℕ) (x : ℝ) :
    hatDerivFun n j x =
      if meshNode n (j - 1) < x ∧ x < meshNode n j then (n : ℝ)
      else if meshNode n j < x ∧ x < meshNode n (j + 1) then -(n : ℝ)
      else 0 := by
  rfl

theorem lipschitzWith_hatFun {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    LipschitzWith (n : NNReal) (hatFun n j) := by
  have hh : 0 < Real.uniformMeshStep 0 1 n := Real.uniformMeshStep_pos zero_lt_one hn
  have hh_inv : (Real.uniformMeshStep 0 1 n)⁻¹ = (n : ℝ) := by
    simp [Real.uniformMeshStep_def]
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [hatFun, Real.hatBasisFun_def, Real.dist_eq, NNReal.coe_natCast]
  have h1 : |max 0 (1 - |x - Real.uniformMeshNode 0 1 n j| / Real.uniformMeshStep 0 1 n) -
      max 0 (1 - |y - Real.uniformMeshNode 0 1 n j| / Real.uniformMeshStep 0 1 n)| ≤
      |(1 - |x - Real.uniformMeshNode 0 1 n j| / Real.uniformMeshStep 0 1 n) -
        (1 - |y - Real.uniformMeshNode 0 1 n j| / Real.uniformMeshStep 0 1 n)| := by
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |(1 - |x - Real.uniformMeshNode 0 1 n j| / Real.uniformMeshStep 0 1 n) -
      (1 - |y - Real.uniformMeshNode 0 1 n j| / Real.uniformMeshStep 0 1 n)| =
      abs (|y - Real.uniformMeshNode 0 1 n j| - |x - Real.uniformMeshNode 0 1 n j|) /
        Real.uniformMeshStep 0 1 n := by
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hh]
  have h3 : abs (|y - Real.uniformMeshNode 0 1 n j| - |x - Real.uniformMeshNode 0 1 n j|) ≤
      |x - y| := by
    calc abs (|y - Real.uniformMeshNode 0 1 n j| - |x - Real.uniformMeshNode 0 1 n j|)
        ≤ |(y - Real.uniformMeshNode 0 1 n j) - (x - Real.uniformMeshNode 0 1 n j)| := by
          rw [abs_le]
          refine ⟨?_, abs_sub_abs_le_abs_sub _ _⟩
          have hsub := abs_sub_abs_le_abs_sub
            (x - Real.uniformMeshNode 0 1 n j) (y - Real.uniformMeshNode 0 1 n j)
          rw [abs_sub_comm (x - Real.uniformMeshNode 0 1 n j)] at hsub
          linarith
      _ = |x - y| := by rw [sub_sub_sub_cancel_right, abs_sub_comm]
  calc |max 0 (1 - |x - Real.uniformMeshNode 0 1 n j| / Real.uniformMeshStep 0 1 n) -
      max 0 (1 - |y - Real.uniformMeshNode 0 1 n j| / Real.uniformMeshStep 0 1 n)|
      ≤ abs (|y - Real.uniformMeshNode 0 1 n j| - |x - Real.uniformMeshNode 0 1 n j|) /
          Real.uniformMeshStep 0 1 n := h2 ▸ h1
    _ ≤ |x - y| / Real.uniformMeshStep 0 1 n := div_le_div_of_nonneg_right h3 hh.le
    _ = (n : ℝ) * |x - y| := by rw [div_eq_mul_inv, hh_inv, mul_comm]

theorem hasDerivAt_hatFun_ae {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt (hatFun n j) (hatDerivFun n j x) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hnodes : ({meshNode n (j - 1), meshNode n j, meshNode n (j + 1)} : Set ℝ)ᶜ ∈
      ae (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [mem_ae_iff]
    simp only [compl_compl]
    exact (Set.toFinite _).measure_zero _
  filter_upwards [hnodes] with x hx
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
  rcases hx with ⟨hx_prev, hx_cur, hx_next⟩
  by_cases h1 : x < meshNode n (j - 1)
  · have hev : hatFun n j =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h1] with y hy
      simp only [hatFun, Real.hatBasisFun_def, meshNode, Real.uniformMeshNode_def,
        Real.uniformMeshStep_def, mem_Iio, zero_add, sub_zero, one_div] at hy ⊢
      have hj_eq : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        have := Nat.cast_sub (R := ℝ) hj1
        simpa using this
      rw [hj_eq] at hy
      have hneg : y - (j : ℝ) * (n : ℝ)⁻¹ < 0 := by
        have hlt : ((j : ℝ) - 1) / (n : ℝ) < (j : ℝ) * (n : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 hn_pos)
        linarith
      rw [abs_of_neg hneg, max_eq_left]
      field_simp at hy ⊢
      linarith
    have h0 : hatDerivFun n j x = 0 := by
      have hlt_jn : meshNode n (j - 1) < meshNode n j := by
        simp only [meshNode]
        exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : j - 1 < j)) hn_pos
      simp [hatDerivFun, not_lt.2 h1.le, not_lt.2 (lt_trans h1 hlt_jn).le]
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · push Not at h1
    have h1' : meshNode n (j - 1) < x := lt_of_le_of_ne h1 (Ne.symm hx_prev)
    by_cases h2 : x < meshNode n j
    · have hev : hatFun n j =ᶠ[nhds x] fun y ↦ (n : ℝ) * (y - meshNode n (j - 1)) := by
        filter_upwards [Ioo_mem_nhds h1' h2] with y hy
        simp only [hatFun, Real.hatBasisFun_def, meshNode, Real.uniformMeshNode_def,
          Real.uniformMeshStep_def, mem_Ioo, zero_add, sub_zero, one_div] at hy ⊢
        have hy_lt : y - (j : ℝ) * (n : ℝ)⁻¹ < 0 := by
          simp only [div_eq_mul_inv] at hy
          linarith [hy.2]
        rw [abs_of_neg hy_lt]
        have hj_eq : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          have := Nat.cast_sub (R := ℝ) hj1
          simpa using this
        rw [hj_eq] at hy ⊢
        have hpos_val : 0 ≤ 1 - -(y - (j : ℝ) * (n : ℝ)⁻¹) / (n : ℝ)⁻¹ := by
          field_simp at hy ⊢
          linarith [hy.1]
        rw [max_eq_right hpos_val]
        field_simp
        ring
      have hd : hatDerivFun n j x = (n : ℝ) := by simp [hatDerivFun, h1', h2]
      rw [hd]
      have hlin : HasDerivAt (fun y ↦ (n : ℝ) * (y - meshNode n (j - 1))) (n : ℝ) x := by
        simpa using ((hasDerivAt_id x).sub_const (meshNode n (j - 1))).const_mul (n : ℝ)
      exact hlin.congr_of_eventuallyEq hev
    · push Not at h2
      have h2' : meshNode n j < x := lt_of_le_of_ne h2 (Ne.symm hx_cur)
      by_cases h3 : x < meshNode n (j + 1)
      · have hev : hatFun n j =ᶠ[nhds x] fun y ↦ (n : ℝ) * (meshNode n (j + 1) - y) := by
          filter_upwards [Ioo_mem_nhds h2' h3] with y hy
          simp only [hatFun, Real.hatBasisFun_def, meshNode, Real.uniformMeshNode_def,
            Real.uniformMeshStep_def, mem_Ioo, zero_add, sub_zero, one_div] at hy ⊢
          have hy_pos : 0 < y - (j : ℝ) * (n : ℝ)⁻¹ := by
            simp only [div_eq_mul_inv] at hy
            linarith [hy.1]
          rw [abs_of_pos hy_pos]
          have hpos_val : 0 ≤ 1 - (y - (j : ℝ) * (n : ℝ)⁻¹) / (n : ℝ)⁻¹ := by
            push_cast at hy
            field_simp at hy ⊢
            linarith [hy.2]
          rw [max_eq_right hpos_val]
          push_cast
          field_simp
          ring
        have hd : hatDerivFun n j x = -(n : ℝ) := by
          simp [hatDerivFun, not_lt.2 h2'.le, h2', h3]
        rw [hd]
        have hlin : HasDerivAt (fun y ↦ (n : ℝ) * (meshNode n (j + 1) - y)) (-(n : ℝ)) x := by
          simpa using ((hasDerivAt_id x).const_sub (meshNode n (j + 1))).const_mul (n : ℝ)
        exact hlin.congr_of_eventuallyEq hev
      · push Not at h3
        have h3' : meshNode n (j + 1) < x := lt_of_le_of_ne h3 (Ne.symm hx_next)
        have hev : hatFun n j =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h3'] with y hy
          simp only [hatFun, Real.hatBasisFun_def, meshNode, Real.uniformMeshNode_def,
            Real.uniformMeshStep_def, mem_Ioi, zero_add, sub_zero, one_div] at hy ⊢
          push_cast at hy
          have hpos : 0 < y - (j : ℝ) * (n : ℝ)⁻¹ := by
            have hlt : (j : ℝ) * (n : ℝ)⁻¹ < ((j : ℝ) + 1) / (n : ℝ) := by
              rw [div_eq_mul_inv]
              exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 hn_pos)
            linarith
          rw [abs_of_pos hpos, max_eq_left]
          field_simp at hy ⊢
          linarith
        have hd : hatDerivFun n j x = 0 := by
          simp [hatDerivFun, not_lt.2 h2'.le, not_lt.2 h3'.le]
        rw [hd]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- The `j`-th `C^0-P^1` hat basis element (`j : Fin (n - 1)`, node `x_{j+1}`) in `H¹₀(0, 1)`. -/
def hatH10 (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) : H10Unit :=
  ofLipschitzBoundaryZero
    (lipschitzWith_hatFun hn (j.1 + 1))
    (by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      simp only [hatFun, Real.hatBasisFun_def, Real.uniformMeshNode_def,
        Real.uniformMeshStep_def, zero_add, sub_zero, one_div]
      rw [max_eq_left]
      push_cast
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      field_simp
      have : (1 : ℝ) ≤ (j.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]
      linarith)
    (by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      simp only [hatFun, Real.hatBasisFun_def, Real.uniformMeshNode_def,
        Real.uniformMeshStep_def, zero_add, sub_zero, one_div]
      rw [max_eq_left]
      push_cast
      have hj_le : (j.1 : ℝ) + 1 ≤ (n : ℝ) - 1 := by
        have : j.1 + 1 ≤ n - 1 := by omega
        exact_mod_cast this
      have hnonneg : 0 ≤ 1 - ((j.1 : ℝ) + 1) * (n : ℝ)⁻¹ := by
        field_simp; linarith
      rw [abs_of_nonneg hnonneg]
      field_simp
      linarith)
    (by
      refine Measurable.aestronglyMeasurable ?_
      unfold hatDerivFun
      exact Measurable.ite
        (measurableSet_Ioo (a := meshNode n (j.1 + 1 - 1)) (b := meshNode n (j.1 + 1)))
        measurable_const
        (Measurable.ite
          (measurableSet_Ioo (a := meshNode n (j.1 + 1)) (b := meshNode n (j.1 + 1 + 1)))
          measurable_const measurable_const))
    (Filter.Eventually.of_forall fun x ↦ by
      unfold hatDerivFun
      split_ifs <;> simp)
    (hasDerivAt_hatFun_ae hn (by omega))

theorem value_hatH10_ae (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    TauCeti.W1p.value (hatH10 n hn j : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      hatFun n (j.1 + 1) :=
  value_ofLipschitzBoundaryZero_ae _ _ _ _ _ _

theorem gradient_hatH10_ae (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    TauCeti.W1p.gradient (hatH10 n hn j : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      hatDerivFun n (j.1 + 1) :=
  gradient_ofLipschitzBoundaryZero_ae _ _ _ _ _ _

theorem contRep_hatH10 (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) (x : Icc (0 : ℝ) 1) :
    contRep (hatH10 n hn j) x = hatFun n (j.1 + 1) x.1 :=
  contRep_eq_of_value_ae (lipschitzWith_hatFun hn (j.1 + 1)).continuous.continuousOn
    (value_hatH10_ae n hn j) x

/-- The `C^0-P^1` trial subspace `M_h = span {φ_1, ..., φ_{n-1}} ⊂ H¹₀(0, 1)`. -/
def p1TrialSpace (n : ℕ) (hn : 1 ≤ n) : Submodule ℝ H10Unit :=
  Submodule.span ℝ (Set.range (hatH10 n hn))

theorem p1TrialSpace_def (n : ℕ) (hn : 1 ≤ n) :
    p1TrialSpace n hn = Submodule.span ℝ (Set.range (hatH10 n hn)) := by
  rfl

/-- Quadratic bubble `B_i` (`0 ≤ i < n`) supported on `[x_i, x_{i+1}]` (`L870`). -/
def bubbleFun (n i : ℕ) (x : ℝ) : ℝ :=
  if meshNode n i ≤ x ∧ x ≤ meshNode n (i + 1) then
    4 * (n : ℝ) ^ 2 * (x - meshNode n i) * (meshNode n (i + 1) - x)
  else 0

theorem bubbleFun_apply (n i : ℕ) (x : ℝ) :
    bubbleFun n i x =
      if meshNode n i ≤ x ∧ x ≤ meshNode n (i + 1) then
        4 * (n : ℝ) ^ 2 * (x - meshNode n i) * (meshNode n (i + 1) - x)
      else 0 := by
  rfl

/-- Derivative of `bubbleFun n i` on `(0, 1)`. -/
def bubbleDerivFun (n i : ℕ) (x : ℝ) : ℝ :=
  if meshNode n i < x ∧ x < meshNode n (i + 1) then
    4 * (n : ℝ) ^ 2 * (meshNode n i + meshNode n (i + 1) - 2 * x)
  else 0

theorem bubbleDerivFun_apply (n i : ℕ) (x : ℝ) :
    bubbleDerivFun n i x =
      if meshNode n i < x ∧ x < meshNode n (i + 1) then
        4 * (n : ℝ) ^ 2 * (meshNode n i + meshNode n (i + 1) - 2 * x)
      else 0 := by
  rfl

theorem lipschitzWith_bubbleFun {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    LipschitzWith (4 * (n : NNReal)) (bubbleFun n i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let K : NNReal := 4 * (n : NNReal)
  have hK : (K : ℝ) = 4 * (n : ℝ) := by simp [K]
  let q : ℝ → ℝ := fun x ↦ 4 * (n : ℝ) ^ 2 * (x - meshNode n i) * (meshNode n (i + 1) - x)
  have hq_lip : LipschitzOnWith K q (Icc (meshNode n i) (meshNode n (i + 1))) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (by
        have hd : HasDerivAt q
            (4 * (n : ℝ) ^ 2 * (meshNode n i + meshNode n (i + 1) - 2 * x)) x := by
          have hd1 : HasDerivAt (fun y ↦ y - meshNode n i) 1 x := (hasDerivAt_id x).sub_const _
          have hd2 : HasDerivAt (fun y ↦ meshNode n (i + 1) - y) (-1) x :=
            (hasDerivAt_id x).const_sub _
          convert ((hd1.const_mul (4 * (n : ℝ) ^ 2)).mul hd2) using 1
          ring
        exact hd.differentiableAt))
      (fun x hx ↦ ?_) (convex_Icc _ _)
    have hd : HasDerivAt q
        (4 * (n : ℝ) ^ 2 * (meshNode n i + meshNode n (i + 1) - 2 * x)) x := by
      have hd1 : HasDerivAt (fun y ↦ y - meshNode n i) 1 x := (hasDerivAt_id x).sub_const _
      have hd2 : HasDerivAt (fun y ↦ meshNode n (i + 1) - y) (-1) x :=
        (hasDerivAt_id x).const_sub _
      convert ((hd1.const_mul (4 * (n : ℝ) ^ 2)).mul hd2) using 1
      ring
    have hfderiv : fderiv ℝ q x = ContinuousLinearMap.toSpanSingleton ℝ (deriv q x) := by
      ext; simp [fderiv_eq_smul_deriv]
    rw [← NNReal.coe_le_coe, coe_nnNorm, hfderiv, ContinuousLinearMap.norm_toSpanSingleton,
      Real.norm_eq_abs, hd.deriv, hK]
    have hdiff : meshNode n (i + 1) - meshNode n i = 1 / (n : ℝ) := by
      simp [meshNode]; ring
    have hmid : |meshNode n i + meshNode n (i + 1) - 2 * x| ≤ 1 / (n : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hdiff]
    calc |4 * (n : ℝ) ^ 2 * (meshNode n i + meshNode n (i + 1) - 2 * x)|
        = 4 * (n : ℝ) ^ 2 * |meshNode n i + meshNode n (i + 1) - 2 * x| := by
          rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ 4 * (n : ℝ) ^ 2 * (1 / (n : ℝ)) := by gcongr
      _ = 4 * (n : ℝ) := by field_simp
  have hq_left : q (meshNode n i) = 0 := by simp [q]
  have hq_right : q (meshNode n (i + 1)) = 0 := by simp [q]
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y x (not_le.1 hxy).le
  change |bubbleFun n i x - bubbleFun n i y| ≤ (K : ℝ) * |x - y|
  rw [hK]
  by_cases hx : meshNode n i ≤ x ∧ x ≤ meshNode n (i + 1)
  · by_cases hy : meshNode n i ≤ y ∧ y ≤ meshNode n (i + 1)
    · have h1 : bubbleFun n i x = q x := ite_eq_left_iff.2 fun h ↦ absurd hx h
      have h2 : bubbleFun n i y = q y := ite_eq_left_iff.2 fun h ↦ absurd hy h
      rw [h1, h2]
      have hstep := hq_lip.dist_le_mul x hx y hy
      rwa [Real.dist_eq, Real.dist_eq, hK] at hstep
    · have hy_gt : meshNode n (i + 1) < y := by
        by_contra hle; exact hy ⟨hx.1.trans hxy, not_lt.1 hle⟩
      have h1 : bubbleFun n i x = q x := ite_eq_left_iff.2 fun h ↦ absurd hx h
      have h2 : bubbleFun n i y = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hy
      rw [h1, h2, ← hq_right]
      have hstep := hq_lip.dist_le_mul x hx (meshNode n (i + 1))
        ⟨by simp only [meshNode]; gcongr; exact Nat.le_succ i, le_rfl⟩
      rw [Real.dist_eq, Real.dist_eq, hK] at hstep
      calc |q x - q (meshNode n (i + 1))|
          ≤ 4 * (n : ℝ) * |x - meshNode n (i + 1)| := hstep
        _ ≤ 4 * (n : ℝ) * |x - y| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [abs_of_nonpos (sub_nonpos.2 hx.2), abs_of_nonpos (sub_nonpos.2 hxy)]
          linarith
  · by_cases hy : meshNode n i ≤ y ∧ y ≤ meshNode n (i + 1)
    · have hx_lt : x < meshNode n i := by
        by_contra hge; exact hx ⟨not_lt.1 hge, hxy.trans hy.2⟩
      have h1 : bubbleFun n i x = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hx
      have h2 : bubbleFun n i y = q y := ite_eq_left_iff.2 fun h ↦ absurd hy h
      rw [h1, h2]
      have hstep := hq_lip.dist_le_mul y hy (meshNode n i)
        ⟨le_rfl, by simp only [meshNode]; gcongr; exact Nat.le_succ i⟩
      rw [Real.dist_eq, Real.dist_eq, hK] at hstep
      calc |0 - q y| = |q y - q (meshNode n i)| := by rw [hq_left, abs_sub_comm]
        _ ≤ 4 * (n : ℝ) * |y - meshNode n i| := hstep
        _ ≤ 4 * (n : ℝ) * |x - y| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [abs_of_nonneg (sub_nonneg.2 hy.1), abs_of_nonpos (sub_nonpos.2 hxy)]
          linarith
    · have h1 : bubbleFun n i x = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hx
      have h2 : bubbleFun n i y = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hy
      rw [h1, h2, sub_self, abs_zero]
      positivity

theorem hasDerivAt_bubbleFun_ae {n : ℕ} (_hn : 1 ≤ n) (i : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      HasDerivAt (bubbleFun n i) (bubbleDerivFun n i x) x := by
  have hnodes : ({meshNode n i, meshNode n (i + 1)} : Set ℝ)ᶜ ∈
      ae (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [mem_ae_iff]
    simp only [compl_compl]
    exact (Set.toFinite _).measure_zero _
  filter_upwards [hnodes] with x hx
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
  rcases hx with ⟨hxi, hxip⟩
  by_cases h1 : meshNode n i < x ∧ x < meshNode n (i + 1)
  · have hev : bubbleFun n i =ᶠ[nhds x]
        fun y ↦ 4 * (n : ℝ) ^ 2 * (y - meshNode n i) * (meshNode n (i + 1) - y) := by
      filter_upwards [Ioo_mem_nhds h1.1 h1.2] with y hy
      exact ite_eq_left_iff.2 fun h ↦ absurd ⟨hy.1.le, hy.2.le⟩ h
    rw [bubbleDerivFun, ite_eq_left_iff.2 fun h ↦ absurd h1 h]
    have hd : HasDerivAt
        (fun y ↦ 4 * (n : ℝ) ^ 2 * (y - meshNode n i) * (meshNode n (i + 1) - y))
        (4 * (n : ℝ) ^ 2 * (meshNode n i + meshNode n (i + 1) - 2 * x)) x := by
      have hd1 : HasDerivAt (fun y ↦ y - meshNode n i) 1 x := (hasDerivAt_id x).sub_const _
      have hd2 : HasDerivAt (fun y ↦ meshNode n (i + 1) - y) (-1) x :=
        (hasDerivAt_id x).const_sub _
      convert ((hd1.const_mul (4 * (n : ℝ) ^ 2)).mul hd2) using 1
      ring
    exact hd.congr_of_eventuallyEq hev
  · have hout : x < meshNode n i ∨ meshNode n (i + 1) < x := by
      by_contra hno
      push Not at hno
      exact h1 ⟨lt_of_le_of_ne hno.1 (Ne.symm hxi), lt_of_le_of_ne hno.2 hxip⟩
    rw [bubbleDerivFun, ite_eq_right_iff.2 fun h ↦ absurd h h1]
    have hev : bubbleFun n i =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      rcases hout with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt] with y hy
        exact ite_eq_right_iff.2 fun h ↦ False.elim (not_lt.2 h.1 hy)
      · filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact ite_eq_right_iff.2 fun h ↦ False.elim (not_lt.2 h.2 hy)
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- Quadratic bubble element `B_i` (`i : Fin n`, supported on `[x_i, x_{i+1}]`) in `H¹₀(0, 1)`. -/
def bubbleH10 (n : ℕ) (hn : 1 ≤ n) (i : Fin n) : H10Unit :=
  ofLipschitzBoundaryZero
    (lipschitzWith_bubbleFun hn i.1)
    (by
      unfold bubbleFun
      split_ifs with h
      · have h0 : meshNode n i.1 = 0 := le_antisymm h.1 (by simp only [meshNode]; positivity)
        simp [h0]
      · rfl)
    (by
      unfold bubbleFun
      split_ifs with h
      · have h1 : meshNode n (i.1 + 1) = 1 :=
          le_antisymm
            (by simp only [meshNode]; rw [div_le_one (by positivity)]; exact_mod_cast i.2) h.2
        simp [h1]
      · rfl)
    (by
      refine Measurable.aestronglyMeasurable ?_
      unfold bubbleDerivFun
      exact Measurable.ite
        (measurableSet_Ioo (a := meshNode n i.1) (b := meshNode n (i.1 + 1)))
        (measurable_const.mul (measurable_const.sub (measurable_const.mul measurable_id)))
        measurable_const)
    (Filter.Eventually.of_forall fun x ↦ by
      unfold bubbleDerivFun
      split_ifs with hx
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        have hdiff : meshNode n (i.1 + 1) - meshNode n i.1 = 1 / (n : ℝ) := by
          simp [meshNode]; ring
        have hmid : |meshNode n i.1 + meshNode n (i.1 + 1) - 2 * x| ≤ 1 / (n : ℝ) := by
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2, hdiff]
        calc 4 * (n : ℝ) ^ 2 * |meshNode n i.1 + meshNode n (i.1 + 1) - 2 * x|
            ≤ 4 * (n : ℝ) ^ 2 * (1 / (n : ℝ)) := by gcongr
          _ = ((4 * (n : NNReal) : NNReal) : ℝ) := by
              simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
              field_simp
      · simp)
    (hasDerivAt_bubbleFun_ae hn i.1)

theorem value_bubbleH10_ae (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    TauCeti.W1p.value (bubbleH10 n hn i : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      bubbleFun n i.1 :=
  value_ofLipschitzBoundaryZero_ae _ _ _ _ _ _

theorem gradient_bubbleH10_ae (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    TauCeti.W1p.gradient (bubbleH10 n hn i : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      bubbleDerivFun n i.1 :=
  gradient_ofLipschitzBoundaryZero_ae _ _ _ _ _ _

theorem contRep_bubbleH10 (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (x : Icc (0 : ℝ) 1) :
    contRep (bubbleH10 n hn i) x = bubbleFun n i.1 x.1 :=
  contRep_eq_of_value_ae (lipschitzWith_bubbleFun hn i.1).continuous.continuousOn
    (value_bubbleH10_ae n hn i) x

/-- Upwinding Petrov–Galerkin test basis element `φ_j + B_j - B_{j+1}` (`L874`). -/
def pgTestBasisVec (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) : H10Unit :=
  hatH10 n hn j + bubbleH10 n hn ⟨j.1, by omega⟩ - bubbleH10 n hn ⟨j.1 + 1, by omega⟩

theorem pgTestBasisVec_def (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    pgTestBasisVec n hn j =
      hatH10 n hn j + bubbleH10 n hn ⟨j.1, by omega⟩ - bubbleH10 n hn ⟨j.1 + 1, by omega⟩ := by
  rfl

/-- Upwinding Petrov–Galerkin discrete test space `V_h = span {φ_j + B_j - B_{j+1}}` (`L874`). -/
def pgTestSpace (n : ℕ) (hn : 1 ≤ n) : Submodule ℝ H10Unit :=
  Submodule.span ℝ (Set.range (pgTestBasisVec n hn))

theorem pgTestSpace_def (n : ℕ) (hn : 1 ≤ n) :
    pgTestSpace n hn = Submodule.span ℝ (Set.range (pgTestBasisVec n hn)) := by
  rfl

/-- `C^0-P^2` discrete test space `V_h = span {φ_j} + span {B_i}` (`L1187`). -/
def p2TestSpace (n : ℕ) (hn : 1 ≤ n) : Submodule ℝ H10Unit :=
  p1TrialSpace n hn ⊔ Submodule.span ℝ (Set.range (bubbleH10 n hn))

theorem p2TestSpace_def (n : ℕ) (hn : 1 ≤ n) :
    p2TestSpace n hn = p1TrialSpace n hn ⊔ Submodule.span ℝ (Set.range (bubbleH10 n hn)) := by
  rfl

/-- Piecewise-linear nodal interpolant `u_I = ∑_{j=1}^{n-1} u(x_j) φ_j ∈ M_h` (`L1154`). -/
def p1InterpH10 (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) : H10Unit :=
  ∑ j : Fin (n - 1),
    contRep u ⟨meshNode n (j.1 + 1), by
      simp only [meshNode, mem_Icc]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : j.1 + 1 ≤ n)⟩ • hatH10 n hn j

theorem p1InterpH10_def (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1InterpH10 n hn u =
      ∑ j : Fin (n - 1),
        contRep u ⟨meshNode n (j.1 + 1), by
          simp only [meshNode, mem_Icc]
          refine ⟨by positivity, ?_⟩
          rw [div_le_one (by positivity)]
          exact_mod_cast (by omega : j.1 + 1 ≤ n)⟩ • hatH10 n hn j := by
  rfl

theorem p1InterpH10_mem (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1InterpH10 n hn u ∈ p1TrialSpace n hn :=
  sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Papers.arxiv_2402_03314

end
