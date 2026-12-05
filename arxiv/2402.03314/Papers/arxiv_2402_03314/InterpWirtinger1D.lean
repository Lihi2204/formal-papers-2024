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

public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Papers.arxiv_2402_03314.MeshBasis1D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Sharp Cell Wirtinger Inequality, `H²` Strong–Weak Form, and `P¹` Interpolation Error Bounds

Sharp 1D zero-mean and Dirichlet Poincaré–Wirtinger inequalities on mesh cells (`c_p = 1 / π`,
`\label{eq:P}`), strong-to-weak equivalence for `u ∈ H²(0, 1) ∩ H¹₀(0, 1)` solving
`-ε u'' + u' = f`, and sharp `O(h)` / `O(h²)` `P¹` interpolation error bounds used in Sections 4
and 5 of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».cell_wirtinger_sub_mean_sq_le` and
  `Papers.«arxiv-2402.03314».cell_wirtinger_sq_le_of_endpoints_zero`: sharp `c_p = 1 / π` cell
  Poincaré–Wirtinger inequalities.
* `Papers.«arxiv-2402.03314».h2SecondDeriv` and
  `Papers.«arxiv-2402.03314».cdBilin_eq_rhsFunctional_iff`: strong-to-weak equivalence for
  `-ε u'' + u' = f` on `H²(0, 1) ∩ H¹₀(0, 1)`.
* `Papers.«arxiv-2402.03314».dirichletSeminorm_sub_p1InterpH10_le` and
  `Papers.«arxiv-2402.03314».norm_value_sub_p1InterpH10_le`: sharp `|u - u_I| ≤ (h / π) ‖u''‖`
  and `‖u - u_I‖ ≤ (h / π)² ‖u''‖` bounds.

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Strong-to-weak equivalence (`\label{eq:1d-model}`, `\label{VF1d}`, L418–431):
  `h2SecondDeriv`, `cdBilin_eq_rhsFunctional_iff`.
* Sharp Poincaré constant `c_p = 1 / π` (`\label{eq:P}`, L1112–1115) and `H²` interpolation rates
  (`L1293`): `cell_wirtinger_sub_mean_sq_le`, `dirichletSeminorm_sub_p1InterpH10_le`,
  `norm_value_sub_p1InterpH10_le`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2402_03314

/-! ### Sharp Cell Wirtinger Inequalities (`c_p = 1 / π`) -/

/-- **Sharp 1D zero-mean Poincaré–Wirtinger inequality on a mesh cell** (`\label{eq:P}`,
`L1112–1115`, `L1128–1129`) with optimal constant `c_p = 1 / π`. -/
theorem cell_wirtinger_sub_mean_sq_le {n : ℕ} (hn : 1 ≤ n) (u : H1Unit) (i : Fin n) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      (TauCeti.W1p.value u x -
        (1 / meshStep n) * ∫ s in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value u s) ^ 2 ≤
      (meshStep n / Real.pi) ^ 2 *
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (TauCeti.W1p.gradient u x) ^ 2 := by
  set a := meshNode n i.1
  set b := meshNode n (i.1 + 1)
  have hab : a < b := meshNode_strictMono hn (Nat.lt_succ_self i.1)
  have hba : b - a = meshStep n := meshNode_succ_sub n i.1
  have hsub : (⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ unitIntervalOpen := by
    intro x hx
    exact ⟨lt_of_le_of_lt (meshNode_mem_Icc hn (k := i.1) (by omega)).1 hx.1,
      lt_of_lt_of_le hx.2 (meshNode_mem_Icc hn (k := i.1 + 1) (by omega)).2⟩
  let u_i := TauCeti.W1p.restrictL hsub u
  have hval_ae := TauCeti.W1p.value_restrictL_ae hsub u
  have hgrad_ae := TauCeti.W1p.gradient_restrictL_ae hsub u
  set c : ℝ := (1 / meshStep n) * ∫ s in a..b, TauCeti.W1p.value u s
  have hint_eq : ∫ x in a..b, (TauCeti.W1p.value u_i : ℝ → ℝ) x = (b - a) * c := by
    have hcongr : ∫ x in a..b, (TauCeti.W1p.value u_i : ℝ → ℝ) x =
        ∫ x in a..b, TauCeti.W1p.value u x := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hval_ae
    rw [hcongr, hba]
    dsimp [c]
    have hh : meshStep n ≠ 0 := (meshStep_pos hn).ne'
    field_simp
  have hw := TauCeti.W1p.integral_sub_const_sq_le_wirtinger_of_integral_eq hab u_i hint_eq
  have hlhs : ∫ x in a..b, (TauCeti.W1p.value u_i x - c) ^ 2 =
      ∫ x in a..b, (TauCeti.W1p.value u x - c) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hval_ae] with x hx
    rw [hx]
  have hrhs : ∫ x in a..b, (TauCeti.W1p.gradient u_i x) ^ 2 =
      ∫ x in a..b, (TauCeti.W1p.gradient u x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae] with x hx
    rw [hx]
  rw [← hlhs, ← hrhs, ← hba]
  exact hw

/-- Sharp 1D Dirichlet Wirtinger inequality on a mesh cell `(x_i, x_{i+1})` for `w ∈ H¹₀(0, 1)`
vanishing at both cell endpoints `x_i` and `x_{i+1}`. -/
theorem cell_wirtinger_sq_le_of_endpoints_zero {n : ℕ} (hn : 1 ≤ n) (w : H10Unit) (i : Fin n)
    (hleft : contRep w (meshNodeIcc n hn i.1 (by omega)) = 0)
    (hright : contRep w (meshNodeIcc n hn (i.1 + 1) (by omega)) = 0) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (TauCeti.W1p.value (w : H1Unit) x) ^ 2 ≤
      (meshStep n / Real.pi) ^ 2 *
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (TauCeti.W1p.gradient (w : H1Unit) x) ^ 2 := by
  set a := meshNode n i.1
  set b := meshNode n (i.1 + 1)
  have hab : a < b := meshNode_strictMono hn (Nat.lt_succ_self i.1)
  have hba : b - a = meshStep n := meshNode_succ_sub n i.1
  have hsub : (⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ unitIntervalOpen := by
    intro x hx
    exact ⟨lt_of_le_of_lt (meshNode_mem_Icc hn (k := i.1) (by omega)).1 hx.1,
      lt_of_lt_of_le hx.2 (meshNode_mem_Icc hn (k := i.1 + 1) (by omega)).2⟩
  let w_i := TauCeti.W1p.restrictL hsub (w : H1Unit)
  have hval_ae := TauCeti.W1p.value_restrictL_ae hsub (w : H1Unit)
  have hgrad_ae := TauCeti.W1p.gradient_restrictL_ae hsub (w : H1Unit)
  let hfun : ℝ → ℝ := fun x ↦ contRep w (projIcc 0 1 zero_le_one x)
  have hfun_cont : ContinuousOn hfun (Icc a b) :=
    ((contRep w).continuous.comp continuous_projIcc).continuousOn
  have hw_sub : (TauCeti.W1p.value (w : H1Unit) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] hfun := by
    have hw_ae := ae_imp_of_ae_restrict (value_ae_eq_contRep w)
    change ∀ᵐ x ∂volume.restrict (Ioo a b), TauCeti.W1p.value (w : H1Unit) x = hfun x
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hw_ae] with x hx hxi
    exact hx (hsub hxi)
  have hval_hfun : (TauCeti.W1p.value w_i : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] hfun :=
    hval_ae.trans hw_sub
  have htr : TauCeti.W1p.intervalTraceL hab w_i = (0, 0) := by
    rw [TauCeti.W1p.intervalTraceL_apply]
    have ha_val := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hab w_i hfun_cont
      hval_hfun (left_mem_Icc.2 hab.le)
    have hb_val := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hab w_i hfun_cont
      hval_hfun (right_mem_Icc.2 hab.le)
    have ha0 : hfun a = 0 := by
      dsimp [hfun]
      have hp : projIcc 0 1 zero_le_one a = meshNodeIcc n hn i.1 (by omega) := by
        apply Subtype.ext
        rw [meshNodeIcc_coe]
        exact congrArg Subtype.val
          (projIcc_of_mem zero_le_one (meshNode_mem_Icc hn (k := i.1) (by omega)))
      rw [hp, hleft]
    have hb0 : hfun b = 0 := by
      dsimp [hfun]
      have hp : projIcc 0 1 zero_le_one b = meshNodeIcc n hn (i.1 + 1) (by omega) := by
        apply Subtype.ext
        rw [meshNodeIcc_coe]
        exact congrArg Subtype.val
          (projIcc_of_mem zero_le_one (meshNode_mem_Icc hn (k := i.1 + 1) (by omega)))
      rw [hp, hright]
    ext <;> simp [ha_val, hb_val, ha0, hb0]
  have hw := TauCeti.W1p.integral_value_sq_le_wirtinger hab w_i htr
  have hlhs : ∫ x in a..b, (TauCeti.W1p.value w_i x) ^ 2 =
      ∫ x in a..b, (TauCeti.W1p.value (w : H1Unit) x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hval_ae] with x hx
    rw [hx]
  have hrhs : ∫ x in a..b, (TauCeti.W1p.gradient w_i x) ^ 2 =
      ∫ x in a..b, (TauCeti.W1p.gradient (w : H1Unit) x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae] with x hx
    rw [hx]
  rw [← hlhs, ← hrhs, ← hba]
  exact hw

/-! ### `L²` Inner-Product Representation of `rhsFunctional`, `H²` Weak Form, and `P¹` Rates -/

/-- `L²(0, 1)` norm squared as an interval integral `∫₀¹ (g x)² dx`. -/
theorem norm_l2Unit_sq_eq_integral (g : L2Unit) :
    ‖g‖ ^ 2 = ∫ x in (0 : ℝ)..1, (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [sq]

/-- `rhsFunctional f v` equals the `L²(0, 1)` inner product `⟪f, W1p.value v⟫_ℝ`. -/
theorem rhsFunctional_eq_inner (f : L2Unit) (v : H10Unit) :
    rhsFunctional f v = ⟪f, TauCeti.W1p.value (v : H1Unit)⟫_ℝ := by
  rw [rhsFunctional_apply, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [RCLike.inner_apply, mul_comm]

@[simp]
theorem rhsFunctional_zero_left (v : H10Unit) : rhsFunctional 0 v = 0 := by
  simp [rhsFunctional_eq_inner]

/-- Additivity of `rhsFunctional` in `f ∈ L²(0, 1)`. -/
theorem rhsFunctional_add_left (f₁ f₂ : L2Unit) (v : H10Unit) :
    rhsFunctional (f₁ + f₂) v = rhsFunctional f₁ v + rhsFunctional f₂ v := by
  simp [rhsFunctional_eq_inner, inner_add_left]

/-- Subtraction linearity of `rhsFunctional` in `f ∈ L²(0, 1)`. -/
theorem rhsFunctional_sub_left (f₁ f₂ : L2Unit) (v : H10Unit) :
    rhsFunctional (f₁ - f₂) v = rhsFunctional f₁ v - rhsFunctional f₂ v := by
  simp [rhsFunctional_eq_inner, inner_sub_left]

/-- Negation linearity of `rhsFunctional` in `f ∈ L²(0, 1)`. -/
theorem rhsFunctional_neg_left (f : L2Unit) (v : H10Unit) :
    rhsFunctional (-f) v = -rhsFunctional f v := by
  simp [rhsFunctional_eq_inner]

/-- Scalar linearity of `rhsFunctional` in `f ∈ L²(0, 1)`. -/
theorem rhsFunctional_smul_left (c : ℝ) (f : L2Unit) (v : H10Unit) :
    rhsFunctional (c • f) v = c * rhsFunctional f v := by
  simp [rhsFunctional_eq_inner, inner_smul_left]

/-- Scalar second weak derivative `u'' ∈ L²(0, 1)` of `u ∈ H²(0, 1)`. -/
def h2SecondDeriv (u : H2Unit) : L2Unit :=
  TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u)

theorem h2SecondDeriv_def (u : H2Unit) :
    h2SecondDeriv u = TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u) := by
  rfl

/-- Almost-everywhere evaluation of `h2SecondDeriv u` as `iteratedGradient 1 u x 1`. -/
theorem h2SecondDeriv_ae (u : H2Unit) :
    (h2SecondDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1 :=
  TauCeti.Wkp.gradient_derivW1pL_ae u

/-- Density/testing injectivity of `rhsFunctional`: `(g, v) = 0` for all `v ∈ H¹₀(0, 1)` iff `g = 0`
in `L²(0, 1)`. -/
theorem rhsFunctional_eq_zero_iff (g : L2Unit) :
    (∀ v : H10Unit, rhsFunctional g v = 0) ↔ g = 0 := by
  constructor
  · intro hg
    have hsin : ∀ k : ℕ, 0 < k →
        ∫ x in (0 : ℝ)..1,
          (g : ℝ → ℝ) x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (1 - 0)) = 0 := by
      intro k hk
      have hk_pos : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.2 hk) Real.pi_pos
      let K : NNReal := ⟨(k : ℝ) * Real.pi, hk_pos.le⟩
      have hK_coe : (K : ℝ) = (k : ℝ) * Real.pi := rfl
      let g' : ℝ → ℝ := fun x ↦ (k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * x)
      have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * y))
          (g' x) x := by
        intro x
        have hd1 : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * Real.pi * y) ((k : ℝ) * Real.pi) x := by
          simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
        simpa [g', mul_comm] using hd1.sin
      have hbound : ∀ x : ℝ, |g' x| ≤ K := by
        intro x
        dsimp [g']
        rw [hK_coe, abs_mul, abs_of_pos hk_pos]
        exact mul_le_of_le_one_right hk_pos.le (Real.abs_cos_le_one _)
      have hlip : LipschitzWith K (fun x : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * x)) := by
        refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hderiv x).deriv]
        exact hbound x
      let vk : H10Unit := ofLipschitzBoundaryZero (f' := g') hlip (by simp) (by simp)
        (((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).measurable.aestronglyMeasurable)
        (Filter.Eventually.of_forall hbound)
        (Filter.Eventually.of_forall hderiv)
      have hvk := hg vk
      rw [rhsFunctional_apply] at hvk
      have hcongr : ∫ x in (0 : ℝ)..1, (g : ℝ → ℝ) x * TauCeti.W1p.value (vk : H1Unit) x =
          ∫ x in (0 : ℝ)..1, (g : ℝ → ℝ) x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (1 - 0)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [value_ofLipschitzBoundaryZero_ae (f' := g') hlip (by simp) (by simp)
          (((continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)))).measurable.aestronglyMeasurable)
          (Filter.Eventually.of_forall hbound)
          (Filter.Eventually.of_forall hderiv)] with x hx
        dsimp [vk]
        rw [hx]
        simp
      exact hcongr.symm.trans hvk
    have hres_eq : volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have hmem_ioc : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [hres_eq]
      exact Lp.memLp g
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    have hint_ioc : IntegrableOn (g : ℝ → ℝ) (Ioc (0 : ℝ) 1) volume :=
      hmem_ioc.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hint_ioc hsin
    rw [hres_eq] at hae
    exact Lp.ext_iff.2 (hae.trans (Lp.coeFn_zero _ _ _).symm)
  · rintro rfl v
    exact rhsFunctional_zero_left v

/-- Integration by parts `(u'', v)_{L²(0, 1)} = -a₀(u₀, v)` for `u ∈ H²(0, 1) ∩ H¹₀(0, 1)` and
`v ∈ H¹₀(0, 1)`. -/
theorem rhsFunctional_h2SecondDeriv_eq_neg_dirichletInner (u : H2Unit)
    (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2)
    (v : H10Unit) :
    rhsFunctional (h2SecondDeriv u) v =
      -dirichletInner ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ v := by
  let u1 := TauCeti.Wkp.derivW1pL 0 1 2 u
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one
    (v : H1Unit) u1
  have htrv := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one v.2
  rw [htrv] at hibp
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero, zero_sub] at hibp
  have hlhs : rhsFunctional (h2SecondDeriv u) v =
      ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (v : H1Unit) (projIcc 0 1 zero_le_one t) *
          TauCeti.W1p.gradient u1 t := by
    rw [rhsFunctional_apply, h2SecondDeriv_def,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_contRep v] with t hvt
    rw [hvt, contRep_def, mul_comm]
  have hrhs : dirichletInner ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ v =
      ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.gradient (v : H1Unit) t *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one u1 (projIcc 0 1 zero_le_one t) := by
    rw [dirichletInner_eq_integral,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hu1_val := TauCeti.Wkp.value_derivW1pL (a := 0) (b := 1) (p := 2) u
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u1] with t ht
    have ht' : TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) t =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one u1 (projIcc 0 1 zero_le_one t) := by
      simpa [u1, hu1_val] using ht
    rw [ht', mul_comm]
  rw [hlhs, hrhs, hibp]

/-- **Strong-to-weak equivalence for `eq:1d-model` and `VF1d` (`L418–431`)**: for
`u ∈ H²(0, 1) ∩ H¹₀(0, 1)`, `u₀` solves `b(v, u₀) = (f, v)` for all `v ∈ H¹₀(0, 1)` iff
`-ε u'' + u' = f` in `L²(0, 1)`. -/
theorem cdBilin_eq_rhsFunctional_iff (ε : ℝ) (u : H2Unit)
    (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2)
    (f : L2Unit) :
    (∀ v : H10Unit, cdBilin ε v ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ = rhsFunctional f v) ↔
      -(ε • h2SecondDeriv u) + TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) = f := by
  let u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
  have hid : ∀ v : H10Unit,
      cdBilin ε v u₀ =
        rhsFunctional (-(ε • h2SecondDeriv u) + TauCeti.W1p.gradient (u₀ : H1Unit)) v := by
    intro v
    have h1 : rhsFunctional (-(ε • h2SecondDeriv u)) v = ε * dirichletInner u₀ v := by
      rw [rhsFunctional_neg_left, rhsFunctional_smul_left,
        rhsFunctional_h2SecondDeriv_eq_neg_dirichletInner u hu0 v]
      ring
    have h2 : rhsFunctional (TauCeti.W1p.gradient (u₀ : H1Unit)) v = convectionInner u₀ v := by
      rw [rhsFunctional_apply, convectionInner_eq_integral]
    rw [cdBilin_apply, rhsFunctional_add_left, h1, h2]
  constructor
  · intro h
    rw [← sub_eq_zero, ← rhsFunctional_eq_zero_iff]
    intro v
    rw [rhsFunctional_sub_left, ← hid v, h v, sub_self]
  · intro h v
    rw [hid v, h]

/-- **Sharp `H¹`-seminorm `P¹` interpolation bound on `H²(0, 1) ∩ H¹₀(0, 1)`** (`L1293`):
`|u - u_I| ≤ (h / π) ‖u''‖_{L²(0, 1)}`. -/
theorem dirichletSeminorm_sub_p1InterpH10_le {n : ℕ} (hn : 1 ≤ n) (u : H2Unit)
    (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2) :
    dirichletSeminorm
        (⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ - p1InterpH10 n hn ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩) ≤
      (meshStep n / Real.pi) * ‖h2SecondDeriv u‖ := by
  let u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
  let e : H10Unit := u₀ - p1InterpH10 n hn u₀
  let c : Fin (n - 1) → ℝ := fun j ↦ contRep u₀ (meshNodeIcc n hn (j.1 + 1) (by omega))
  let u1 : H1Unit := TauCeti.Wkp.derivW1pL 0 1 2 u
  have he_sq_int : IntervalIntegrable
      (fun x ↦ (TauCeti.W1p.gradient (e : H1Unit) x) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h : Integrable (fun x ↦ (TauCeti.W1p.gradient (e : H1Unit) x) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.gradient (e : H1Unit))).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top
    exact h
  have hu2_sq_int : IntervalIntegrable
      (fun x ↦ (TauCeti.W1p.gradient u1 x) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h : Integrable (fun x ↦ (TauCeti.W1p.gradient u1 x) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.gradient u1)).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top
    exact h
  have hsq : dirichletSeminorm e ^ 2 ≤ (meshStep n / Real.pi) ^ 2 * ‖h2SecondDeriv u‖ ^ 2 := by
    rw [dirichletSeminorm_sq_eq_integral, intervalIntegral_zero_one_eq_sum_cells he_sq_int n hn]
    have hnorm_u2 : ‖h2SecondDeriv u‖ ^ 2 =
        ∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          (TauCeti.W1p.gradient u1 x) ^ 2 := by
      rw [norm_l2Unit_sq_eq_integral, h2SecondDeriv_def]
      exact intervalIntegral_zero_one_eq_sum_cells hu2_sq_int n hn
    rw [hnorm_u2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hab : meshNode n i.1 < meshNode n (i.1 + 1) := meshNode_strictMono hn (Nat.lt_succ_self _)
    have hsub_ioo : Ioo (meshNode n i.1) (meshNode n (i.1 + 1)) ⊆ Ioo (0 : ℝ) 1 := by
      intro x hx
      exact ⟨lt_of_le_of_lt (meshNode_mem_Icc hn (k := i.1) (by omega)).1 hx.1,
        lt_of_lt_of_le hx.2 (meshNode_mem_Icc hn (k := i.1 + 1) (by omega)).2⟩
    have hslope_eq : p1CellSlope n c i =
        (1 / meshStep n) * ∫ s in meshNode n i.1..meshNode n (i.1 + 1),
          TauCeti.W1p.value u1 s := by
      have hu1_val := TauCeti.Wkp.value_derivW1pL (a := 0) (b := 1) (p := 2) u
      have hint_eq : ∫ s in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value u1 s =
          contRep u₀ (meshNodeIcc n hn (i.1 + 1) (by omega)) -
            contRep u₀ (meshNodeIcc n hn i.1 (by omega)) := by
        have hftc := integral_gradient_eq_contRep_sub u₀ (meshNodeIcc n hn i.1 (by omega))
          (meshNodeIcc n hn (i.1 + 1) (by omega))
        simp only [meshNodeIcc_coe] at hftc
        simpa [u1, hu1_val, u₀] using hftc
      have hpad_r : nodalPad n c (i.1 + 1) =
          contRep u₀ (meshNodeIcc n hn (i.1 + 1) (by omega)) := by
        have h1 := contRep_p1Expand_meshNode n hn c (k := i.1 + 1) (by omega)
        have h2 := contRep_p1InterpH10_meshNode n hn u₀ (k := i.1 + 1) (by omega)
        rw [p1InterpH10_eq_p1Expand] at h2
        exact h1.symm.trans h2
      have hpad_l : nodalPad n c i.1 = contRep u₀ (meshNodeIcc n hn i.1 (by omega)) := by
        have h1 := contRep_p1Expand_meshNode n hn c (k := i.1) (by omega)
        have h2 := contRep_p1InterpH10_meshNode n hn u₀ (k := i.1) (by omega)
        rw [p1InterpH10_eq_p1Expand] at h2
        exact h1.symm.trans h2
      rw [hint_eq, p1CellSlope_def, hpad_r, hpad_l, meshStep_def, one_div_one_div]
    have hcell_eq : ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        (TauCeti.W1p.gradient (e : H1Unit) x) ^ 2 =
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          (TauCeti.W1p.value u1 x -
            (1 / meshStep n) * ∫ s in meshNode n i.1..meshNode n (i.1 + 1),
              TauCeti.W1p.value u1 s) ^ 2 := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      have hu1_val := TauCeti.Wkp.value_derivW1pL (a := 0) (b := 1) (p := 2) u
      have hgrad_sub : TauCeti.W1p.gradient (e : H1Unit) =
          TauCeti.W1p.gradient (u₀ : H1Unit) -
            TauCeti.W1p.gradient (p1Expand n hn c : H1Unit) := by
        have he_eq : (e : H1Unit) = (u₀ : H1Unit) - (p1Expand n hn c : H1Unit) := by
          dsimp [e, c]
          rw [p1InterpH10_eq_p1Expand]
        rw [he_eq, ← TauCeti.W1p.gradientL_apply, map_sub,
          TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
      have hsub_grad : (TauCeti.W1p.gradient (e : H1Unit) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ TauCeti.W1p.gradient (u₀ : H1Unit) x -
            TauCeti.W1p.gradient (p1Expand n hn c : H1Unit) x := by
        rw [hgrad_sub]
        exact Lp.coeFn_sub _ _
      have hae1 := ae_imp_of_ae_restrict hsub_grad
      have hae2 := ae_imp_of_ae_restrict (gradient_p1Expand_ae n hn c)
      refine integral_congr_ae ?_
      change ∀ᵐ x ∂volume.restrict (Ioo (meshNode n i.1) (meshNode n (i.1 + 1))), _
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hae1, hae2] with x hx1 hx2 hxi
      rw [hx1 (hsub_ioo hxi), hx2 (hsub_ioo hxi) i hxi, hslope_eq]
      have hv : TauCeti.W1p.value u1 x = TauCeti.W1p.gradient (u₀ : H1Unit) x := by
        dsimp [u1, u₀]
        rw [hu1_val]
      rw [hv]
    rw [hcell_eq]
    exact cell_wirtinger_sub_mean_sq_le hn u1 i
  have hnonneg_rhs : 0 ≤ (meshStep n / Real.pi) * ‖h2SecondDeriv u‖ :=
    mul_nonneg (div_nonneg (meshStep_pos hn).le Real.pi_pos.le) (norm_nonneg _)
  nlinarith [dirichletSeminorm_nonneg e, sq_nonneg (dirichletSeminorm e -
    (meshStep n / Real.pi) * ‖h2SecondDeriv u‖)]

/-- **Sharp `L²` `P¹` interpolation bound on `H²(0, 1) ∩ H¹₀(0, 1)`** (`L1293`):
`‖u - u_I‖_{L²(0, 1)} ≤ (h / π)² ‖u''‖_{L²(0, 1)}`. -/
theorem norm_value_sub_p1InterpH10_le {n : ℕ} (hn : 1 ≤ n) (u : H2Unit)
    (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2) :
    ‖TauCeti.W1p.value
      ((⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ -
        p1InterpH10 n hn ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ : H10Unit) : H1Unit)‖ ≤
      (meshStep n / Real.pi) ^ 2 * ‖h2SecondDeriv u‖ := by
  let u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
  let e : H10Unit := u₀ - p1InterpH10 n hn u₀
  have hv_int : IntervalIntegrable
      (fun x ↦ (TauCeti.W1p.value (e : H1Unit) x) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h1 := (Lp.memLp (TauCeti.W1p.value (e : H1Unit))).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top
    have h2 : Integrable (fun x ↦ (TauCeti.W1p.value (e : H1Unit) x) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simpa [Real.norm_eq_abs, sq_abs] using h1
    exact h2
  have hg_int : IntervalIntegrable
      (fun x ↦ (TauCeti.W1p.gradient (e : H1Unit) x) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h2 : Integrable (fun x ↦ (TauCeti.W1p.gradient (e : H1Unit) x) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.gradient (e : H1Unit))).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top
    exact h2
  have hval_le_grad : ‖TauCeti.W1p.value (e : H1Unit)‖ ^ 2 ≤
      (meshStep n / Real.pi) ^ 2 * dirichletSeminorm e ^ 2 := by
    have hlhs : ‖TauCeti.W1p.value (e : H1Unit)‖ ^ 2 =
        ∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          (TauCeti.W1p.value (e : H1Unit) x) ^ 2 := by
      rw [norm_l2Unit_sq_eq_integral]
      exact intervalIntegral_zero_one_eq_sum_cells hv_int n hn
    have hrhs : dirichletSeminorm e ^ 2 =
        ∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          (TauCeti.W1p.gradient (e : H1Unit) x) ^ 2 := by
      rw [dirichletSeminorm_sq_eq_integral, intervalIntegral_zero_one_eq_sum_cells hg_int n hn]
    rw [hlhs, hrhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine cell_wirtinger_sq_le_of_endpoints_zero hn e i ?_ ?_
    · simp [e, contRep_p1InterpH10_meshNode]
    · simp [e, contRep_p1InterpH10_meshNode]
  have h1 : ‖TauCeti.W1p.value (e : H1Unit)‖ ≤ (meshStep n / Real.pi) * dirichletSeminorm e := by
    have hnonneg : 0 ≤ (meshStep n / Real.pi) * dirichletSeminorm e :=
      mul_nonneg (div_nonneg (meshStep_pos hn).le Real.pi_pos.le) (dirichletSeminorm_nonneg e)
    nlinarith [norm_nonneg (TauCeti.W1p.value (e : H1Unit))]
  calc ‖TauCeti.W1p.value (e : H1Unit)‖
      ≤ (meshStep n / Real.pi) * dirichletSeminorm e := h1
    _ ≤ (meshStep n / Real.pi) * ((meshStep n / Real.pi) * ‖h2SecondDeriv u‖) :=
        mul_le_mul_of_nonneg_left (dirichletSeminorm_sub_p1InterpH10_le hn u hu0)
          (div_nonneg (meshStep_pos hn).le Real.pi_pos.le)
    _ = (meshStep n / Real.pi) ^ 2 * ‖h2SecondDeriv u‖ := by ring

end Papers.arxiv_2402_03314

end
