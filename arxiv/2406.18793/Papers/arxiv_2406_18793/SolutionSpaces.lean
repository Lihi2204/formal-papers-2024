module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import Papers.arxiv_2406_18793.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Solution Spaces, Sobolev Regularity, and Multiplier Identities (`arXiv:2406.18793`)

Cylindrical and moving-boundary classical solution spaces (`\label{101}`, `\label{208}`,
`\label{209}`, `\label{eq47}`–`\label{eq50}`) with pullback/pushforward equivalences, `H⁴(0, 1)`
regularity, weighted `L²` norms (`\label{eq58}`), and multiplier identities (`\label{603}`),
verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral
variable {α β : ℝ → ℝ} {γ χ T : ℝ} {u w v : ℝ → ℝ → ℂ} {u₀ v₀ : ℝ → ℂ}
/-- Classical regularity on `[0, 1] × [0, T]` with joint continuity and `HasDerivAt` partials. -/
def IsClassicalReg (u : ℝ → ℝ → ℂ) (T : ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dx u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dxx u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dxxx u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dt u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, HasDerivAt (fun y ↦ u y t) (dx u x t) x ∧
      HasDerivAt (fun y ↦ dx u y t) (dxx u x t) x ∧ HasDerivAt (fun y ↦ dxx u y t) (dxxx u x t) x) ∧
    (∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ u x s) (dt u x t) t)
theorem isClassicalReg_def (u : ℝ → ℝ → ℂ) (T : ℝ) : IsClassicalReg u T =
    (ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dx u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dxx u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dxxx u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dt u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, HasDerivAt (fun y ↦ u y t) (dx u x t) x ∧
      HasDerivAt (fun y ↦ dx u y t) (dxx u x t) x ∧ HasDerivAt (fun y ↦ dxx u y t) (dxxx u x t) x) ∧
    (∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ u x s) (dt u x t) t)) := by rfl
@[simp, grind =] theorem isClassicalReg_iff : IsClassicalReg u T ↔
    ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dx u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dxx u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dxxx u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dt u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, HasDerivAt (fun y ↦ u y t) (dx u x t) x ∧
      HasDerivAt (fun y ↦ dx u y t) (dxx u x t) x ∧ HasDerivAt (fun y ↦ dxx u y t) (dxxx u x t) x) ∧
    (∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ u x s) (dt u x t) t) := by rfl
private lemma continuousOn_slice {f : ℝ → ℝ → ℂ} {T t : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun x ↦ f x t) (Icc 0 1) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩
private lemma isInH1_of_cont_deriv {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hd : ∀ x ∈ Icc 0 1, HasDerivAt f (g x) x) :
    TauCeti.IsInH1Interval 0 1 f := TauCeti.isInH1Interval_of_hasDerivAt_off_countable hf
  countable_empty (fun x hx ↦ hd x (Ioo_subset_Icc_self hx.1))
  (TauCeti.isInL2Interval_iff.1 (TauCeti.isInL2Interval_of_continuousOn hg))
theorem IsClassicalReg.continuousOn_u_x (hu : IsClassicalReg u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun x ↦ u x t) (Icc 0 1) := continuousOn_slice hu.1 ht
theorem IsClassicalReg.continuousOn_dx_x (hu : IsClassicalReg u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun x ↦ dx u x t) (Icc 0 1) := continuousOn_slice hu.2.1 ht
theorem IsClassicalReg.continuousOn_dxx_x (hu : IsClassicalReg u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun x ↦ dxx u x t) (Icc 0 1) := continuousOn_slice hu.2.2.1 ht
theorem IsClassicalReg.continuousOn_dxxx_x (hu : IsClassicalReg u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun x ↦ dxxx u x t) (Icc 0 1) := continuousOn_slice hu.2.2.2.1 ht
theorem IsClassicalReg.continuousOn_dt_x (hu : IsClassicalReg u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun x ↦ dt u x t) (Icc 0 1) := continuousOn_slice hu.2.2.2.2.1 ht
theorem IsClassicalReg.isInH1Interval_u (hu : IsClassicalReg u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    TauCeti.IsInH1Interval 0 1 (fun x ↦ u x t) := isInH1_of_cont_deriv
  (hu.continuousOn_u_x ht) (hu.continuousOn_dx_x ht) fun x _ ↦ (hu.2.2.2.2.2.1 t ht x).1
theorem IsClassicalReg.isInH1Interval_dx (hu : IsClassicalReg u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    TauCeti.IsInH1Interval 0 1 (fun x ↦ dx u x t) := isInH1_of_cont_deriv
  (hu.continuousOn_dx_x ht) (hu.continuousOn_dxx_x ht) fun x _ ↦ (hu.2.2.2.2.2.1 t ht x).2.1
theorem IsClassicalReg.isInH1Interval_dxx (hu : IsClassicalReg u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    TauCeti.IsInH1Interval 0 1 (fun x ↦ dxx u x t) := isInH1_of_cont_deriv
  (hu.continuousOn_dxx_x ht) (hu.continuousOn_dxxx_x ht) fun x _ ↦ (hu.2.2.2.2.2.1 t ht x).2.2
theorem IsClassicalReg.differentiableAt_uncurry (hu : IsClassicalReg u T) {x t : ℝ}
    (hx : x ∈ Ioo 0 1) (ht : t ∈ Ioo 0 T) : DifferentiableAt ℝ (Function.uncurry u) (x, t) := by
  have hm : Ioo (0 : ℝ) 1 ×ˢ Ioo 0 T ∈ 𝓝 (x, t) := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩
  have hnhd := Filter.mem_of_superset hm (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  let s := ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)
  exact (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (x, t)) (f := u)
    (f₁ := fun y τ ↦ s (dx u y τ)) (f₂ := fun y τ ↦ s (dt u y τ))
    (Filter.mem_of_superset hm fun p hp ↦
      (hu.2.2.2.2.2.1 p.2 (Ioo_subset_Icc_self hp.2) p.1).1.hasFDerivAt)
    (Filter.mem_of_superset hm fun p hp ↦
      (hu.2.2.2.2.2.2 p.1 (Ioo_subset_Icc_self hp.1) p.2 (Ioo_subset_Icc_self hp.2)).hasFDerivAt)
    (s.continuous.continuousAt.comp (hu.2.1.continuousAt hnhd))
    (s.continuous.continuousAt.comp (hu.2.2.2.2.1.continuousAt hnhd))).hasFDerivAt.differentiableAt
theorem isClassicalReg_zero (T : ℝ) : IsClassicalReg (fun _ _ ↦ 0) T := by
  have hdx : dx (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by ext; simp
  have hdxx : dxx (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by ext; rw [dxx_eq_deriv_dx, hdx]; simp
  have hdxxx : dxxx (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by ext; rw [dxxx_eq_deriv_dxx, hdxx]; simp
  have hdt : dt (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by ext; simp
  exact ⟨continuousOn_const, by rw [hdx]; exact continuousOn_const,
    by rw [hdxx]; exact continuousOn_const, by rw [hdxxx]; exact continuousOn_const,
    by rw [hdt]; exact continuousOn_const, fun _ _ x ↦ ⟨by simpa [hdx] using hasDerivAt_const x 0,
      by simpa [hdx, hdxx] using hasDerivAt_const x 0,
      by simpa [hdxx, hdxxx] using hasDerivAt_const x 0⟩,
    fun _ _ t _ ↦ by simpa [hdt] using hasDerivAt_const t 0⟩
theorem IsClassicalReg.dx_sub (hu : IsClassicalReg u T) (hw : IsClassicalReg w T) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : ℝ) : dx (fun y s ↦ u y s - w y s) x t = dx u x t - dx w x t := by
  rw [dx_apply]; exact ((hu.2.2.2.2.2.1 t ht x).1.sub (hw.2.2.2.2.2.1 t ht x).1).deriv
theorem IsClassicalReg.dxx_sub (hu : IsClassicalReg u T) (hw : IsClassicalReg w T) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : ℝ) : dxx (fun y s ↦ u y s - w y s) x t = dxx u x t - dxx w x t := by
  rw [dxx_eq_deriv_dx, funext (hu.dx_sub hw ht)]
  exact ((hu.2.2.2.2.2.1 t ht x).2.1.sub (hw.2.2.2.2.2.1 t ht x).2.1).deriv
theorem IsClassicalReg.dxxx_sub (hu : IsClassicalReg u T) (hw : IsClassicalReg w T) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : ℝ) : dxxx (fun y s ↦ u y s - w y s) x t = dxxx u x t - dxxx w x t := by
  rw [dxxx_eq_deriv_dxx, funext (hu.dxx_sub hw ht)]
  exact ((hu.2.2.2.2.2.1 t ht x).2.2.sub (hw.2.2.2.2.2.1 t ht x).2.2).deriv
theorem IsClassicalReg.dt_sub (hu : IsClassicalReg u T) (hw : IsClassicalReg w T) {x t : ℝ}
    (hx : x ∈ Icc 0 1) (ht : t ∈ Icc 0 T) :
    dt (fun y s ↦ u y s - w y s) x t = dt u x t - dt w x t := by
  rw [dt_apply]; exact ((hu.2.2.2.2.2.2 x hx t ht).sub (hw.2.2.2.2.2.2 x hx t ht)).deriv
theorem IsClassicalReg.sub (hu : IsClassicalReg u T) (hw : IsClassicalReg w T) :
    IsClassicalReg (fun x t ↦ u x t - w x t) T :=
  ⟨hu.1.sub hw.1, (hu.2.1.sub hw.2.1).congr fun p hp ↦ hu.dx_sub hw hp.2 p.1,
    (hu.2.2.1.sub hw.2.2.1).congr fun p hp ↦ hu.dxx_sub hw hp.2 p.1,
    (hu.2.2.2.1.sub hw.2.2.2.1).congr fun p hp ↦ hu.dxxx_sub hw hp.2 p.1,
    (hu.2.2.2.2.1.sub hw.2.2.2.2.1).congr fun p hp ↦ hu.dt_sub hw hp.1 hp.2,
    fun t ht x ↦ let hu' := hu.2.2.2.2.2.1 t ht x; let hw' := hw.2.2.2.2.2.1 t ht x
      ⟨hu.dx_sub hw ht x ▸ hu'.1.sub hw'.1,
        by rw [hu.dxx_sub hw ht x, funext (hu.dx_sub hw ht)]; exact hu'.2.1.sub hw'.2.1,
        by rw [hu.dxxx_sub hw ht x, funext (hu.dxx_sub hw ht)]; exact hu'.2.2.sub hw'.2.2⟩,
    fun x hx t ht ↦ hu.dt_sub hw hx ht ▸ (hu.2.2.2.2.2.2 x hx t ht).sub (hw.2.2.2.2.2.2 x hx t ht)⟩
theorem IsClassicalReg.hnlsOp_eq_zero_on_Icc (hu : IsClassicalReg u T) (hT : 0 < T)
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hα' : ContinuousOn (deriv α) (Icc 0 T)) (hβ' : ContinuousOn (deriv β) (Icc 0 T))
    (hne : ∀ t ∈ Icc 0 T, β t - α t ≠ 0)
    (hpde : ∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T, hnlsOp α β γ χ u x t = 0)
    {x t : ℝ} (hx : x ∈ Icc 0 1) (ht : t ∈ Icc 0 T) : hnlsOp α β γ χ u x t = 0 := by
  set rect : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc 0 T; let cR := Complex.continuous_ofReal
  have hsnd : MapsTo (Prod.snd : ℝ × ℝ → ℝ) rect (Icc 0 T) := fun _ hp ↦ hp.2
  have hB := cR.comp_continuousOn ((continuousOn_coeffB hα hβ hne).comp continuousOn_snd hsnd)
  have hC := cR.comp_continuousOn ((continuousOn_coeffC hα hβ hne).comp continuousOn_snd hsnd)
  have hI : ContinuousOn (Function.uncurry (coeffI α β)) rect := ((continuousOn_const
    (c := Complex.I)).mul (cR.comp_continuousOn ((continuousOn_coeffL hα hβ hα' hβ' hne).mono
      (prod_mono (subset_univ _) Subset.rfl)))).congr fun ⟨x', t'⟩ _ ↦ coeffI_apply α β x' t'
  have hcont : ContinuousOn (Function.uncurry (hnlsOp α β γ χ u)) rect :=
    ((((((continuousOn_const (c := Complex.I)).mul hu.2.2.2.2.1).add
      (((continuousOn_const (c := Complex.I * (χ : ℂ))).mul hB).mul hu.2.2.2.1)).add
      (((continuousOn_const (c := (γ : ℂ))).mul hC).mul hu.2.2.1)).add (hI.mul hu.2.1)).sub
      ((cR.comp_continuousOn (hu.1.norm.pow 2)).mul hu.1)).congr
      fun ⟨x', t'⟩ _ ↦ hnlsOp_apply α β γ χ u x' t'
  exact EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ Ioo 0 T) (t := rect) (g := fun _ ↦ (0 : ℂ))
    (fun p hp ↦ hpde p.1 hp.1 p.2 hp.2) hcont continuousOn_const (prod_mono Ioo_subset_Icc_self
      Ioo_subset_Icc_self) (by rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioo hT.ne])
    (⟨hx, ht⟩ : (x, t) ∈ rect)
theorem IsClassicalReg.dt_zero_and_one_eq_zero (hu : IsClassicalReg u T) (hbc : HasThreeBC u T)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) : dt u 0 t = 0 ∧ dt u 1 t = 0 := by
  have hb := hasThreeBC_iff.1 hbc
  have hedge : ∀ x₀ ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc 0 T, u x₀ s = 0) → dt u x₀ t = 0 := fun x₀ hx₀ hz ↦
    EqOn.of_subset_closure (fun s hs ↦ by
      have h0 : (fun τ ↦ u x₀ τ) =ᶠ[𝓝 s] 0 :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦ hz τ (Ioo_subset_Icc_self hτ)
      change dt u x₀ s = 0; rw [dt_apply, h0.deriv_eq]; simp)
      (hu.2.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hx₀, hs⟩)
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht
  exact ⟨hedge 0 (left_mem_Icc.2 zero_le_one) fun s hs ↦ (hb s hs).1,
    hedge 1 (right_mem_Icc.2 zero_le_one) fun s hs ↦ (hb s hs).2.1⟩
/-- Classical solution of the cylindrical HNLS problem with `HasEightBC`. -/
def IsClassicalCylEightBCSol (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (u : ℝ → ℝ → ℂ) : Prop :=
  IsClassicalReg u T ∧ (∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T, hnlsOp α β γ χ u x t = 0) ∧
    (∀ x ∈ Icc 0 1, u x 0 = u₀ x) ∧ HasEightBC u T
theorem isClassicalCylEightBCSol_def (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (u : ℝ → ℝ → ℂ) :
    IsClassicalCylEightBCSol α β γ χ T u₀ u = (IsClassicalReg u T ∧
      (∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T, hnlsOp α β γ χ u x t = 0) ∧
      (∀ x ∈ Icc 0 1, u x 0 = u₀ x) ∧ HasEightBC u T) := by rfl
@[simp, grind =] theorem isClassicalCylEightBCSol_iff :
    IsClassicalCylEightBCSol α β γ χ T u₀ u ↔ IsClassicalReg u T ∧
      (∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T, hnlsOp α β γ χ u x t = 0) ∧
      (∀ x ∈ Icc 0 1, u x 0 = u₀ x) ∧ HasEightBC u T := by rfl
/-- Classical solution of the cylindrical HNLS problem with `HasThreeBC`. -/
def IsClassicalCylThreeBCSol (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (u : ℝ → ℝ → ℂ) : Prop :=
  IsClassicalReg u T ∧ (∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T, hnlsOp α β γ χ u x t = 0) ∧
    (∀ x ∈ Icc 0 1, u x 0 = u₀ x) ∧ HasThreeBC u T
theorem isClassicalCylThreeBCSol_def (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (u : ℝ → ℝ → ℂ) :
    IsClassicalCylThreeBCSol α β γ χ T u₀ u = (IsClassicalReg u T ∧
      (∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T, hnlsOp α β γ χ u x t = 0) ∧
      (∀ x ∈ Icc 0 1, u x 0 = u₀ x) ∧ HasThreeBC u T) := by rfl
@[simp, grind =] theorem isClassicalCylThreeBCSol_iff :
    IsClassicalCylThreeBCSol α β γ χ T u₀ u ↔ IsClassicalReg u T ∧
      (∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T, hnlsOp α β γ χ u x t = 0) ∧
      (∀ x ∈ Icc 0 1, u x 0 = u₀ x) ∧ HasThreeBC u T := by rfl
theorem IsClassicalCylEightBCSol.isClassicalCylThreeBCSol
    (h : IsClassicalCylEightBCSol α β γ χ T u₀ u) :
    IsClassicalCylThreeBCSol α β γ χ T u₀ u := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.hasThreeBC⟩
theorem isClassicalCylEightBCSol_zero (α β : ℝ → ℝ) (γ χ T : ℝ) :
    IsClassicalCylEightBCSol α β γ χ T 0 (fun _ _ ↦ 0) :=
  ⟨isClassicalReg_zero T, fun _ _ _ _ ↦ by simp, fun _ _ ↦ rfl, hasEightBC_iff.2 fun _ _ ↦ by simp⟩
theorem IsClassicalCylThreeBCSol.movingHnlsOp_pushforwardCyl
    (hsol : IsClassicalCylThreeBCSol α β γ χ T u₀ u) (hlt : ∀ τ ∈ Ioo 0 T, α τ < β τ)
    (hα : ∀ τ ∈ Ioo 0 T, DifferentiableAt ℝ α τ) (hβ : ∀ τ ∈ Ioo 0 T, DifferentiableAt ℝ β τ)
    {ξ τ : ℝ} (hp : (ξ, τ) ∈ movingDomain α β T) :
    movingHnlsOp γ χ (pushforwardCyl α β u) ξ τ = 0 := by
  obtain ⟨_, hτ⟩ := mem_movingDomain_iff.1 hp
  have hx' : (ξ - α τ) * widthInv α β τ ∈ Ioo (0 : ℝ) 1 := by
    simpa [movingToCyl_apply] using (mem_cylindricalDomain_iff.1 (mapsTo_movingToCyl hlt hp)).1
  rw [Papers.arxiv_2406_18793.movingHnlsOp_pushforwardCyl
    (hsol.1.differentiableAt_uncurry hx' hτ) (hα τ hτ) (hβ τ hτ) (sub_pos.2 (hlt τ hτ)).ne']
  exact hsol.2.1 _ hx' τ hτ
/-- Classical regularity on the moving domain `Q_T` and its closure `movingClosure α β T`. -/
def IsClassicalMovingReg (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (T : ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dx v)) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dxx v)) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dxxx v)) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dt v)) (movingDomain α β T) ∧
    (∀ τ ∈ Icc 0 T, ∀ ξ : ℝ, HasDerivAt (fun ζ ↦ v ζ τ) (dx v ξ τ) ξ ∧
      HasDerivAt (fun ζ ↦ dx v ζ τ) (dxx v ξ τ) ξ ∧ HasDerivAt (fun ζ ↦ dxx v ζ τ) (dxxx v ξ τ) ξ) ∧
    (∀ p ∈ movingDomain α β T, HasDerivAt (fun s ↦ v p.1 s) (dt v p.1 p.2) p.2) ∧
    ContinuousOn (Function.uncurry (dt (pullbackMoving α β v))) (Icc 0 1 ×ˢ Icc 0 T) ∧
    (∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ pullbackMoving α β v x s) (dt (pullbackMoving α β v) x t) t)
theorem isClassicalMovingReg_def (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (T : ℝ) :
    IsClassicalMovingReg α β v T = (ContinuousOn (Function.uncurry v) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dx v)) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dxx v)) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dxxx v)) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dt v)) (movingDomain α β T) ∧
    (∀ τ ∈ Icc 0 T, ∀ ξ : ℝ, HasDerivAt (fun ζ ↦ v ζ τ) (dx v ξ τ) ξ ∧
      HasDerivAt (fun ζ ↦ dx v ζ τ) (dxx v ξ τ) ξ ∧ HasDerivAt (fun ζ ↦ dxx v ζ τ) (dxxx v ξ τ) ξ) ∧
    (∀ p ∈ movingDomain α β T, HasDerivAt (fun s ↦ v p.1 s) (dt v p.1 p.2) p.2) ∧
    ContinuousOn (Function.uncurry (dt (pullbackMoving α β v))) (Icc 0 1 ×ˢ Icc 0 T) ∧
    (∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ pullbackMoving α β v x s) (dt (pullbackMoving α β v) x t) t)) := by rfl
@[simp, grind =] theorem isClassicalMovingReg_iff :
    IsClassicalMovingReg α β v T ↔ ContinuousOn (Function.uncurry v) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dx v)) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dxx v)) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dxxx v)) (movingClosure α β T) ∧
    ContinuousOn (Function.uncurry (dt v)) (movingDomain α β T) ∧
    (∀ τ ∈ Icc 0 T, ∀ ξ : ℝ, HasDerivAt (fun ζ ↦ v ζ τ) (dx v ξ τ) ξ ∧
      HasDerivAt (fun ζ ↦ dx v ζ τ) (dxx v ξ τ) ξ ∧ HasDerivAt (fun ζ ↦ dxx v ζ τ) (dxxx v ξ τ) ξ) ∧
    (∀ p ∈ movingDomain α β T, HasDerivAt (fun s ↦ v p.1 s) (dt v p.1 p.2) p.2) ∧
    ContinuousOn (Function.uncurry (dt (pullbackMoving α β v))) (Icc 0 1 ×ˢ Icc 0 T) ∧
    (∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ pullbackMoving α β v x s) (dt (pullbackMoving α β v) x t) t) := by rfl
/-- Classical solution of the moving-boundary HNLS problem with `HasMovingEightBC`. -/
def IsClassicalMovingEightBCSol (α β : ℝ → ℝ) (γ χ T : ℝ) (v₀ : ℝ → ℂ) (v : ℝ → ℝ → ℂ) : Prop :=
  IsClassicalMovingReg α β v T ∧ (∀ p ∈ movingDomain α β T, movingHnlsOp γ χ v p.1 p.2 = 0) ∧
    (∀ ξ ∈ Icc (α 0) (β 0), v ξ 0 = v₀ ξ) ∧ HasMovingEightBC α β v T
theorem isClassicalMovingEightBCSol_def (α β : ℝ → ℝ) (γ χ T : ℝ) (v₀ : ℝ → ℂ) (v : ℝ → ℝ → ℂ) :
    IsClassicalMovingEightBCSol α β γ χ T v₀ v = (IsClassicalMovingReg α β v T ∧
      (∀ p ∈ movingDomain α β T, movingHnlsOp γ χ v p.1 p.2 = 0) ∧
      (∀ ξ ∈ Icc (α 0) (β 0), v ξ 0 = v₀ ξ) ∧ HasMovingEightBC α β v T) := by rfl
@[simp, grind =] theorem isClassicalMovingEightBCSol_iff :
    IsClassicalMovingEightBCSol α β γ χ T v₀ v ↔ IsClassicalMovingReg α β v T ∧
      (∀ p ∈ movingDomain α β T, movingHnlsOp γ χ v p.1 p.2 = 0) ∧
      (∀ ξ ∈ Icc (α 0) (β 0), v ξ 0 = v₀ ξ) ∧ HasMovingEightBC α β v T := by rfl
/-- Classical solution of the moving-boundary HNLS problem with `HasMovingThreeBC`. -/
def IsClassicalMovingThreeBCSol (α β : ℝ → ℝ) (γ χ T : ℝ) (v₀ : ℝ → ℂ) (v : ℝ → ℝ → ℂ) : Prop :=
  IsClassicalMovingReg α β v T ∧ (∀ p ∈ movingDomain α β T, movingHnlsOp γ χ v p.1 p.2 = 0) ∧
    (∀ ξ ∈ Icc (α 0) (β 0), v ξ 0 = v₀ ξ) ∧ HasMovingThreeBC α β v T
theorem isClassicalMovingThreeBCSol_def (α β : ℝ → ℝ) (γ χ T : ℝ) (v₀ : ℝ → ℂ) (v : ℝ → ℝ → ℂ) :
    IsClassicalMovingThreeBCSol α β γ χ T v₀ v = (IsClassicalMovingReg α β v T ∧
      (∀ p ∈ movingDomain α β T, movingHnlsOp γ χ v p.1 p.2 = 0) ∧
      (∀ ξ ∈ Icc (α 0) (β 0), v ξ 0 = v₀ ξ) ∧ HasMovingThreeBC α β v T) := by rfl
@[simp, grind =] theorem isClassicalMovingThreeBCSol_iff :
    IsClassicalMovingThreeBCSol α β γ χ T v₀ v ↔ IsClassicalMovingReg α β v T ∧
      (∀ p ∈ movingDomain α β T, movingHnlsOp γ χ v p.1 p.2 = 0) ∧
      (∀ ξ ∈ Icc (α 0) (β 0), v ξ 0 = v₀ ξ) ∧ HasMovingThreeBC α β v T := by rfl
theorem IsClassicalMovingEightBCSol.isClassicalMovingThreeBCSol
    (h : IsClassicalMovingEightBCSol α β γ χ T v₀ v) :
    IsClassicalMovingThreeBCSol α β γ χ T v₀ v := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.hasMovingThreeBC⟩
private lemma mapsTo_m2c_cl (hlt : ∀ τ ∈ Icc 0 T, α τ < β τ) :
    MapsTo (fun p : ℝ × ℝ ↦ ((p.1 - α p.2) * widthInv α β p.2, p.2))
      (movingClosure α β T) (Icc 0 1 ×ˢ Icc 0 T) := fun p hp ↦ by
  obtain ⟨hτ, hξ⟩ := mem_movingClosure_iff.1 hp; have hinv := widthInv_pos_of_lt (hlt p.2 hτ)
  refine ⟨⟨mul_nonneg (sub_nonneg.2 hξ.1) hinv.le, ?_⟩, hτ⟩
  calc (p.1 - α p.2) * widthInv α β p.2 ≤ (β p.2 - α p.2) * widthInv α β p.2 :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right hξ.2 (α p.2)) hinv.le
    _ = 1 := mul_widthInv_self (sub_pos.2 (hlt p.2 hτ)).ne'
private lemma mapsTo_c2m_cl (hlt : ∀ τ ∈ Icc 0 T, α τ < β τ) :
    MapsTo (fun p : ℝ × ℝ ↦ (α p.2 + (β p.2 - α p.2) * p.1, p.2))
      (Icc 0 1 ×ˢ Icc 0 T) (movingClosure α β T) := fun p hp ↦
  let hpos := sub_pos.2 (hlt p.2 hp.2)
  mem_movingClosure_iff.2 ⟨hp.2, ⟨by linarith [mul_nonneg hpos.le hp.1.1],
    by linarith [mul_le_mul_of_nonneg_left hp.1.2 hpos.le]⟩⟩
private lemma contOn_four_scale {S U : Set (ℝ × ℝ)} {γ : ℝ × ℝ → ℝ × ℝ} {w : ℝ × ℝ → ℂ}
    {G₀ G₁ G₂ G₃ : ℝ → ℝ → ℂ} (F₀ F₁ F₂ F₃ : ℝ → ℝ → ℂ) (hγ : ContinuousOn γ S) (hm : MapsTo γ S U)
    (hw : ContinuousOn w S) (h0 : ContinuousOn (Function.uncurry G₀) U)
    (h1 : ContinuousOn (Function.uncurry G₁) U) (h2 : ContinuousOn (Function.uncurry G₂) U)
    (h3 : ContinuousOn (Function.uncurry G₃) U) (e0 : ∀ p ∈ S, F₀ p.1 p.2 = G₀ (γ p).1 (γ p).2)
    (e1 : ∀ p ∈ S, F₁ p.1 p.2 = G₁ (γ p).1 (γ p).2 * w p)
    (e2 : ∀ p ∈ S, F₂ p.1 p.2 = G₂ (γ p).1 (γ p).2 * w p ^ 2)
    (e3 : ∀ p ∈ S, F₃ p.1 p.2 = G₃ (γ p).1 (γ p).2 * w p ^ 3) :
    ContinuousOn (Function.uncurry F₀) S ∧ ContinuousOn (Function.uncurry F₁) S ∧
      ContinuousOn (Function.uncurry F₂) S ∧ ContinuousOn (Function.uncurry F₃) S :=
  ⟨(h0.comp hγ hm).congr fun ⟨_, _⟩ ↦ e0 _, ((h1.comp hγ hm).mul hw).congr fun ⟨_, _⟩ ↦ e1 _,
    ((h2.comp hγ hm).mul (hw.pow 2)).congr fun ⟨_, _⟩ ↦ e2 _,
    ((h3.comp hγ hm).mul (hw.pow 3)).congr fun ⟨_, _⟩ ↦ e3 _⟩
private lemma hasDerivAt_three_chain {g : ℝ → ℝ} (c : ℝ) {G₀ G₁ G₂ G₃ : ℝ → ℂ}
    (F₀ F₁ F₂ F₃ : ℝ → ℂ) (hg : ∀ z, HasDerivAt g c z)
    (hG : ∀ y, HasDerivAt G₀ (G₁ y) y ∧ HasDerivAt G₁ (G₂ y) y ∧ HasDerivAt G₂ (G₃ y) y)
    (e0 : ∀ z, F₀ z = G₀ (g z)) (e1 : ∀ z, F₁ z = G₁ (g z) * (c : ℂ))
    (e2 : ∀ z, F₂ z = G₂ (g z) * (c : ℂ) ^ 2) (e3 : ∀ z, F₃ z = G₃ (g z) * (c : ℂ) ^ 3) (z : ℝ) :
    HasDerivAt F₀ (F₁ z) z ∧ HasDerivAt F₁ (F₂ z) z ∧ HasDerivAt F₂ (F₃ z) z :=
  ⟨by rw [funext e0, e1 z]; exact (HasDerivAt.scomp z (hG (g z)).1 (hg z)).congr_deriv
        (by simp [Complex.real_smul]; ring),
    by rw [funext e1, e2 z]; exact ((HasDerivAt.scomp z (hG (g z)).2.1 (hg z)).mul_const
        (c : ℂ)).congr_deriv (by simp [Complex.real_smul]; ring),
    by rw [funext e2, e3 z]; exact ((HasDerivAt.scomp z (hG (g z)).2.2 (hg z)).mul_const
        ((c : ℂ) ^ 2)).congr_deriv (by simp [Complex.real_smul]; ring)⟩
private lemma pushforward_eq_on_Ioo (hu : IsClassicalReg (pullbackMoving α β v) T)
    (hα : ContDiffOn ℝ 2 α (Icc 0 T)) (hβ : ContDiffOn ℝ 2 β (Icc 0 T))
    (hlt : ∀ τ ∈ Icc 0 T, α τ < β τ) {p : ℝ × ℝ} (hp : p ∈ movingDomain α β T) :
    let x := (p.1 - α p.2) * widthInv α β p.2; let u := pullbackMoving α β v
    HasDerivAt (fun s ↦ v p.1 s) (dt u x p.2 + (coeffL α β x p.2 : ℂ) * dx u x p.2) p.2 ∧
      movingHnlsOp γ χ v p.1 p.2 = hnlsOp α β γ χ u x p.2 := by
  dsimp only; set u := pullbackMoving α β v; obtain ⟨_, hτ⟩ := mem_movingDomain_iff.1 hp
  have hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0 := fun τ hτ ↦ (sub_pos.2 (hlt τ hτ)).ne'
  have hx : (p.1 - α p.2) * widthInv α β p.2 ∈ Ioo (0 : ℝ) 1 := by
    simpa [movingToCyl_apply] using (mem_cylindricalDomain_iff.1
      (mapsTo_movingToCyl (fun τ hτ' ↦ hlt τ (Ioo_subset_Icc_self hτ')) hp)).1
  have hnhd := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ) Ioo_subset_Icc_self
  have hαd := (hα.contDiffAt hnhd).differentiableAt (by norm_num)
  have hβd := (hβ.contDiffAt hnhd).differentiableAt (by norm_num)
  have hne_p := hne p.2 (Ioo_subset_Icc_self hτ); have htu := hu.differentiableAt_uncurry hx hτ
  have hpush : ∀ τ ∈ Icc 0 T, ∀ ζ, pushforwardCyl α β u ζ τ = v ζ τ :=
    fun τ hτ' _ ↦ pushforwardCyl_pullbackMoving (hne τ hτ')
  let γs : ℝ → ℝ × ℝ := fun s ↦ ((p.1 - α s) * widthInv α β s, s)
  have hcurve : DifferentiableAt ℝ γs p.2 :=
    (hasDerivAt_movingToCyl_fst hαd hβd hne_p).differentiableAt.prodMk differentiableAt_id
  have hd_push : HasDerivAt (fun s ↦ pushforwardCyl α β u p.1 s)
      (dt (pushforwardCyl α β u) p.1 p.2) p.2 := by
    rw [dt_apply]; exact ((DifferentiableAt.comp (g := Function.uncurry u) (f := γs) p.2 htu
      hcurve).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun s ↦ pushforwardCyl_apply α β u p.1 s)).hasDerivAt
  have hev : (fun s ↦ v p.1 s) =ᶠ[𝓝 p.2] fun s ↦ pushforwardCyl α β u p.1 s :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ) fun s hs ↦
      (hpush s (Ioo_subset_Icc_self hs) p.1).symm
  have hsl : (fun ζ ↦ v ζ p.2) = fun ζ ↦ pushforwardCyl α β u ζ p.2 :=
    funext fun ζ ↦ (hpush p.2 (Ioo_subset_Icc_self hτ) ζ).symm
  refine ⟨by rw [dt_pushforwardCyl htu hαd hβd hne_p] at hd_push
             exact hd_push.congr_of_eventuallyEq hev, ?_⟩
  rw [← movingHnlsOp_pushforwardCyl htu hαd hβd hne_p, movingHnlsOp_apply, movingHnlsOp_apply,
    dt_apply, dt_apply, hev.deriv_eq, dxx_apply, dxx_apply, dxxx_apply, dxxx_apply, hsl,
    congrFun hsl p.1]
theorem isClassicalReg_pullbackMoving_iff (hα : ContDiffOn ℝ 2 α (Icc 0 T))
    (hβ : ContDiffOn ℝ 2 β (Icc 0 T)) (hlt : ∀ τ ∈ Icc 0 T, α τ < β τ) :
    IsClassicalReg (pullbackMoving α β v) T ↔ IsClassicalMovingReg α β v T := by
  set u := pullbackMoving α β v; let w := widthInv α β
  have hαc := hα.continuousOn; have hβc := hβ.continuousOn
  let m2c : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((p.1 - α p.2) * w p.2, p.2)
  let c2m : ℝ × ℝ → ℝ × ℝ := fun p ↦ (α p.2 + (β p.2 - α p.2) * p.1, p.2)
  have hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0 := fun τ hτ ↦ (sub_pos.2 (hlt τ hτ)).ne'
  have hsnd_m : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (movingClosure α β T) (Icc 0 T) :=
    fun _ hp ↦ (mem_movingClosure_iff.1 hp).1
  have hsnd_c : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) (Icc 0 T) := fun _ hp ↦ hp.2
  have hmc : ContinuousOn m2c (movingClosure α β T) := ((continuousOn_fst.sub
    (hαc.comp continuousOn_snd hsnd_m)).mul ((continuousOn_widthInv hαc hβc hne).comp
      continuousOn_snd hsnd_m)).prodMk continuousOn_snd
  have hcm : ContinuousOn c2m (Icc 0 1 ×ˢ Icc 0 T) := ((hαc.comp continuousOn_snd hsnd_c).add
    (((hβc.sub hαc).comp continuousOn_snd hsnd_c).mul continuousOn_fst)).prodMk continuousOn_snd
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · have hw := Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_widthInv hαc hβc hne).comp continuousOn_snd hsnd_m)
    have hpush : ∀ τ ∈ Icc 0 T, ∀ ζ, pushforwardCyl α β u ζ τ = v ζ τ :=
      fun τ hτ _ ↦ pushforwardCyl_pullbackMoving (hne τ hτ)
    have hdx_eq (τ) (hτ : τ ∈ Icc 0 T) (ξ) : dx v ξ τ = dx u ((ξ - α τ) * w τ) τ * (w τ : ℂ) := by
      rw [← dx_pushforwardCyl (hne τ hτ), dx_apply, dx_apply, funext (hpush τ hτ)]
    have hdxx_eq (τ) (hτ : τ ∈ Icc 0 T) (ξ) :
        dxx v ξ τ = dxx u ((ξ - α τ) * w τ) τ * (w τ : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← coeffC_apply, ← dxx_pushforwardCyl (hne τ hτ),
        dxx_apply, dxx_apply, funext (hpush τ hτ)]
    have hdxxx_eq (τ) (hτ : τ ∈ Icc 0 T) (ξ) :
        dxxx v ξ τ = dxxx u ((ξ - α τ) * w τ) τ * (w τ : ℂ) ^ 3 := by
      rw [← Complex.ofReal_pow, ← coeffB_apply, ← dxxx_pushforwardCyl (hne τ hτ),
        dxxx_apply, dxxx_apply, funext (hpush τ hτ)]
    have hLc := continuousOn_coeffL (hαc.mono Ioo_subset_Icc_self) (hβc.mono Ioo_subset_Icc_self)
      ((hα.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num))
      ((hβ.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num))
      fun t ht ↦ hne t (Ioo_subset_Icc_self ht)
    have hdom_sub : movingDomain α β T ⊆ movingClosure α β T := fun p hp ↦
      let ⟨hξ, hτ⟩ := mem_movingDomain_iff.1 hp
      mem_movingClosure_iff.2 ⟨Ioo_subset_Icc_self hτ,
        Ioo_subset_Icc_self (mem_movingInterval_iff.1 hξ)⟩
    have hm_dom := hmc.mono hdom_sub; have hm_maps := (mapsTo_m2c_cl hlt).mono_left hdom_sub
    obtain ⟨hc0, hc1, hc2, hc3⟩ := contOn_four_scale v (dx v) (dxx v) (dxxx v) hmc
      (mapsTo_m2c_cl hlt) hw hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1
      (fun p hp ↦ (hpush p.2 (hsnd_m hp) p.1).symm.trans (pushforwardCyl_apply α β u p.1 p.2))
      (fun p hp ↦ hdx_eq p.2 (hsnd_m hp) p.1) (fun p hp ↦ hdxx_eq p.2 (hsnd_m hp) p.1)
      (fun p hp ↦ hdxxx_eq p.2 (hsnd_m hp) p.1)
    exact ⟨hc0, hc1, hc2, hc3,
      ((hu.2.2.2.2.1.comp hm_dom hm_maps).add ((Complex.continuous_ofReal.comp_continuousOn
        (hLc.comp hm_dom fun _ hp ↦ ⟨trivial, (mem_movingDomain_iff.1 hp).2⟩)).mul
          (hu.2.1.comp hm_dom hm_maps))).congr (fun ⟨ξ, τ⟩ hp ↦ by
            dsimp [Function.comp]; rw [dt_apply,
              ((pushforward_eq_on_Ioo (γ := 0) (χ := 0) hu hα hβ hlt hp).1).deriv]; rfl),
      fun τ hτ ξ ↦ hasDerivAt_three_chain (w τ) (fun ζ ↦ v ζ τ) (fun ζ ↦ dx v ζ τ)
        (fun ζ ↦ dxx v ζ τ) (fun ζ ↦ dxxx v ζ τ)
        (fun ζ ↦ (((hasDerivAt_id' ζ).sub (hasDerivAt_const ζ (α τ))).mul_const
          (w τ)).congr_deriv (by ring)) (hu.2.2.2.2.2.1 τ hτ)
        (fun ζ ↦ (hpush τ hτ ζ).symm.trans (pushforwardCyl_apply α β u ζ τ))
        (hdx_eq τ hτ) (hdxx_eq τ hτ) (hdxxx_eq τ hτ) ξ,
      fun p hp ↦ by
        have hd := (pushforward_eq_on_Ioo (γ := 0) (χ := 0) hu hα hβ hlt hp).1
        rwa [dt_apply, hd.deriv], hu.2.2.2.2.1, hu.2.2.2.2.2.2⟩
  · have hd := Complex.continuous_ofReal.comp_continuousOn
      ((hβc.sub hαc).comp continuousOn_snd hsnd_c)
    obtain ⟨hc0, hc1, hc2, hc3⟩ := contOn_four_scale u (dx u) (dxx u) (dxxx u) hcm
      (mapsTo_c2m_cl hlt) hd hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
      (fun p _ ↦ pullbackMoving_apply α β v p.1 p.2)
      (fun p hp ↦ by dsimp [u, c2m]; rw [dx_pullbackMoving (hne p.2 hp.2), mul_comm])
      (fun p hp ↦ by dsimp [u, c2m]; rw [dxx_pullbackMoving (hne p.2 hp.2), mul_comm])
      (fun p hp ↦ by dsimp [u, c2m]; rw [dxxx_pullbackMoving (hne p.2 hp.2), mul_comm])
    exact ⟨hc0, hc1, hc2, hc3, hv.2.2.2.2.2.2.2.1,
      fun t ht x ↦ hasDerivAt_three_chain (β t - α t) (fun y ↦ u y t) (fun y ↦ dx u y t)
        (fun y ↦ dxx u y t) (fun y ↦ dxxx u y t)
        (fun y ↦ ((hasDerivAt_const y (α t)).add
          ((hasDerivAt_id' y).const_mul (β t - α t))).congr_deriv (by ring))
        (hv.2.2.2.2.2.1 t ht) (fun y ↦ pullbackMoving_apply α β v y t)
        (fun y ↦ by dsimp [u]; rw [dx_pullbackMoving (hne t ht), mul_comm])
        (fun y ↦ by dsimp [u]; rw [dxx_pullbackMoving (hne t ht), mul_comm])
        (fun y ↦ by dsimp [u]; rw [dxxx_pullbackMoving (hne t ht), mul_comm]) x,
      hv.2.2.2.2.2.2.2.2⟩
private lemma pde_and_ic_pullbackMoving_iff (hT : 0 < T) (hα : ContDiffOn ℝ 2 α (Icc 0 T))
    (hβ : ContDiffOn ℝ 2 β (Icc 0 T)) (hlt : ∀ τ ∈ Icc 0 T, α τ < β τ) :
    ((∀ x ∈ Icc 0 1, pullbackMoving α β v x 0 = v₀ (α 0 + (β 0 - α 0) * x)) ↔
      (∀ ξ ∈ Icc (α 0) (β 0), v ξ 0 = v₀ ξ)) ∧ (IsClassicalReg (pullbackMoving α β v) T →
      ((∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T, hnlsOp α β γ χ (pullbackMoving α β v) x t = 0) ↔
        (∀ p ∈ movingDomain α β T, movingHnlsOp γ χ v p.1 p.2 = 0))) := by
  have hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0 := fun τ hτ ↦ (sub_pos.2 (hlt τ hτ)).ne'
  refine ⟨⟨fun h ξ hξ ↦ ?_, fun h x hx ↦ ?_⟩, fun hr ↦ ⟨fun hp p hm ↦ ?_, fun hp x hx τ hτ ↦ ?_⟩⟩
  · have hm : (ξ, (0 : ℝ)) ∈ movingClosure α β T :=
      mem_movingClosure_iff.2 ⟨left_mem_Icc.2 hT.le, hξ⟩
    have harg : α 0 + (β 0 - α 0) * ((ξ - α 0) * widthInv α β 0) = ξ := by
      rw [← mul_assoc, mul_comm (β 0 - α 0), mul_assoc,
        mul_widthInv_self (hne 0 (left_mem_Icc.2 hT.le)), mul_one, add_sub_cancel]
    simpa only [pullbackMoving_apply, harg] using h _ (mapsTo_m2c_cl hlt hm).1
  · have hm : (x, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 T := ⟨hx, left_mem_Icc.2 hT.le⟩
    simpa only [pullbackMoving_apply] using h _ (mem_movingClosure_iff.1 (mapsTo_c2m_cl hlt hm)).2
  · obtain ⟨_, hτ⟩ := mem_movingDomain_iff.1 hm
    have hx : (p.1 - α p.2) * widthInv α β p.2 ∈ Ioo (0 : ℝ) 1 := by simpa [movingToCyl_apply]
      using (mem_cylindricalDomain_iff.1
        (mapsTo_movingToCyl (fun τ hτ' ↦ hlt τ (Ioo_subset_Icc_self hτ')) hm)).1
    rw [(pushforward_eq_on_Ioo hr hα hβ hlt hm).2]; exact hp _ hx p.2 hτ
  · have hm := mapsTo_cylToMoving (fun s hs ↦ hlt s (Ioo_subset_Icc_self hs))
      ((mem_cylindricalDomain_iff (T := T) (p := (x, τ))).2 ⟨hx, hτ⟩)
    have hpeq := (pushforward_eq_on_Ioo (γ := γ) (χ := χ) hr hα hβ hlt hm).2
    have hx_eq : ((cylToMoving α β (x, τ)).1 - α τ) * widthInv α β τ = x := by
      simp only [cylToMoving_apply, add_sub_cancel_left]; rw [mul_comm (β τ - α τ) x, mul_assoc,
        mul_widthInv_self (hne τ (Ioo_subset_Icc_self hτ)), mul_one]
    simp only [cylToMoving_apply] at hpeq hx_eq
    rw [← hx_eq, ← hpeq]; simpa only [cylToMoving_apply] using hp _ hm
theorem isClassicalCylEightBCSol_pullbackMoving_iff (hT : 0 < T)
    (hα : ContDiffOn ℝ 2 α (Icc 0 T)) (hβ : ContDiffOn ℝ 2 β (Icc 0 T))
    (hlt : ∀ τ ∈ Icc 0 T, α τ < β τ) :
    IsClassicalCylEightBCSol α β γ χ T (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x))
      (pullbackMoving α β v) ↔ IsClassicalMovingEightBCSol α β γ χ T v₀ v := by
  have hreg := isClassicalReg_pullbackMoving_iff (v := v) hα hβ hlt
  obtain ⟨hic, hpde⟩ :=
    pde_and_ic_pullbackMoving_iff (v := v) (v₀ := v₀) (γ := γ) (χ := χ) hT hα hβ hlt
  have hbc := hasEightBC_pullbackMoving_iff (v := v) fun τ hτ ↦ (sub_pos.2 (hlt τ hτ)).ne'
  exact ⟨fun h ↦ ⟨hreg.1 h.1, (hpde h.1).1 h.2.1, hic.1 h.2.2.1, hbc.1 h.2.2.2⟩,
    fun h ↦ ⟨hreg.2 h.1, (hpde (hreg.2 h.1)).2 h.2.1, hic.2 h.2.2.1, hbc.2 h.2.2.2⟩⟩
theorem isClassicalCylThreeBCSol_pullbackMoving_iff (hT : 0 < T)
    (hα : ContDiffOn ℝ 2 α (Icc 0 T)) (hβ : ContDiffOn ℝ 2 β (Icc 0 T))
    (hlt : ∀ τ ∈ Icc 0 T, α τ < β τ) :
    IsClassicalCylThreeBCSol α β γ χ T (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x))
      (pullbackMoving α β v) ↔ IsClassicalMovingThreeBCSol α β γ χ T v₀ v := by
  have hreg := isClassicalReg_pullbackMoving_iff (v := v) hα hβ hlt
  obtain ⟨hic, hpde⟩ :=
    pde_and_ic_pullbackMoving_iff (v := v) (v₀ := v₀) (γ := γ) (χ := χ) hT hα hβ hlt
  have hbc := hasThreeBC_pullbackMoving_iff (v := v) fun τ hτ ↦ (sub_pos.2 (hlt τ hτ)).ne'
  exact ⟨fun h ↦ ⟨hreg.1 h.1, (hpde h.1).1 h.2.1, hic.1 h.2.2.1, hbc.1 h.2.2.2⟩,
    fun h ↦ ⟨hreg.2 h.1, (hpde (hreg.2 h.1)).2 h.2.1, hic.2 h.2.2.1, hbc.2 h.2.2.2⟩⟩
/-- Fourth-order complex Sobolev space `H⁴(0, 1; ℂ)` via iterated `TauCeti.IsInH1Interval`. -/
def IsH4Interval (u₀ : ℝ → ℂ) : Prop :=
  TauCeti.IsInH1Interval 0 1 u₀ ∧ TauCeti.IsInH1Interval 0 1 (deriv u₀) ∧
    TauCeti.IsInH1Interval 0 1 (iteratedDeriv 2 u₀) ∧
    TauCeti.IsInH1Interval 0 1 (iteratedDeriv 3 u₀)
theorem isH4Interval_def (u₀ : ℝ → ℂ) : IsH4Interval u₀ =
    (TauCeti.IsInH1Interval 0 1 u₀ ∧ TauCeti.IsInH1Interval 0 1 (deriv u₀) ∧
      TauCeti.IsInH1Interval 0 1 (iteratedDeriv 2 u₀) ∧
      TauCeti.IsInH1Interval 0 1 (iteratedDeriv 3 u₀)) := by rfl
@[simp, grind =] theorem isH4Interval_iff : IsH4Interval u₀ ↔
    TauCeti.IsInH1Interval 0 1 u₀ ∧ TauCeti.IsInH1Interval 0 1 (deriv u₀) ∧
      TauCeti.IsInH1Interval 0 1 (iteratedDeriv 2 u₀) ∧
      TauCeti.IsInH1Interval 0 1 (iteratedDeriv 3 u₀) := by rfl
theorem isH4Interval_of_contDiff (h : ContDiff ℝ 4 u₀) : IsH4Interval u₀ := by
  have h1 : ContDiff ℝ 3 (deriv u₀) := (h : ContDiff ℝ (3 + 1) u₀).deriv'
  have h2 : ContDiff ℝ 2 (iteratedDeriv 2 u₀) :=
    (show iteratedDeriv 2 u₀ = deriv (deriv u₀) by simp [iteratedDeriv_succ]) ▸
      (h1 : ContDiff ℝ (2 + 1) (deriv u₀)).deriv'
  have h3 : ContDiff ℝ 1 (iteratedDeriv 3 u₀) :=
    (show iteratedDeriv 3 u₀ = deriv (iteratedDeriv 2 u₀) by simp [iteratedDeriv_succ]) ▸
      (h2 : ContDiff ℝ (1 + 1) (iteratedDeriv 2 u₀)).deriv'
  let i := @TauCeti.isInH1Interval_of_contDiff 0 1
  exact ⟨i (h.of_le (by norm_num)), i (h1.of_le (by norm_num)), i (h2.of_le (by norm_num)), i h3⟩
theorem isH4Interval_zero : IsH4Interval 0 := isH4Interval_of_contDiff contDiff_const
theorem isH4Interval_quarticBubble : IsH4Interval quarticBubble :=
  isH4Interval_of_contDiff (contDiff_quarticBubble.of_le le_top)
theorem isH4Interval_quinticBubble : IsH4Interval quinticBubble :=
  isH4Interval_of_contDiff (contDiff_quinticBubble.of_le le_top)
/-- Squared `L²(0, 1)` norm `∫ x in 0..1, ‖u x‖ ^ 2`. -/
noncomputable def l2SqNorm (u : ℝ → ℂ) : ℝ := ∫ x in (0 : ℝ)..1, ‖u x‖ ^ 2
theorem l2SqNorm_def (u : ℝ → ℂ) : l2SqNorm u = ∫ x in (0 : ℝ)..1, ‖u x‖ ^ 2 := by rfl
@[simp, grind =] theorem l2SqNorm_apply (u : ℝ → ℂ) :
    l2SqNorm u = ∫ x in (0 : ℝ)..1, ‖u x‖ ^ 2 := by rfl
/-- Weighted squared `L²(0, 1)` norm `∫ x in 0..1, w x * ‖u x‖ ^ 2`. -/
noncomputable def weightedL2SqNorm (w : ℝ → ℝ) (u : ℝ → ℂ) : ℝ := ∫ x in (0 : ℝ)..1, w x * ‖u x‖ ^ 2
theorem weightedL2SqNorm_def (w : ℝ → ℝ) (u : ℝ → ℂ) :
    weightedL2SqNorm w u = ∫ x in (0 : ℝ)..1, w x * ‖u x‖ ^ 2 := by rfl
@[simp, grind =] theorem weightedL2SqNorm_apply (w : ℝ → ℝ) (u : ℝ → ℂ) :
    weightedL2SqNorm w u = ∫ x in (0 : ℝ)..1, w x * ‖u x‖ ^ 2 := by rfl
theorem l2SqNorm_nonneg (u : ℝ → ℂ) : 0 ≤ l2SqNorm u :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
theorem weightedL2SqNorm_nonneg {w : ℝ → ℝ} (hw : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) (u : ℝ → ℂ) :
    0 ≤ weightedL2SqNorm w u :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ mul_nonneg (hw x hx) (sq_nonneg _)
theorem l2SqNorm_le_weightedL2SqNorm {w : ℝ → ℝ} {u : ℝ → ℂ}
    (hu : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume 0 1)
    (hwu : IntervalIntegrable (fun x ↦ w x * ‖u x‖ ^ 2) volume 0 1)
    (hw : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ w x) : l2SqNorm u ≤ weightedL2SqNorm w u :=
  intervalIntegral.integral_mono_on zero_le_one hu hwu fun x hx ↦ by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw x hx) (sq_nonneg ‖u x‖)
theorem weightedL2SqNorm_le_const_mul_l2SqNorm {w : ℝ → ℝ} {u : ℝ → ℂ} {C : ℝ}
    (hu : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume 0 1)
    (hwu : IntervalIntegrable (fun x ↦ w x * ‖u x‖ ^ 2) volume 0 1)
    (hw : ∀ x ∈ Icc (0 : ℝ) 1, w x ≤ C) : weightedL2SqNorm w u ≤ C * l2SqNorm u := by
  rw [weightedL2SqNorm_apply, l2SqNorm_apply, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one hwu (hu.const_mul C) fun x hx ↦
    mul_le_mul_of_nonneg_right (hw x hx) (sq_nonneg ‖u x‖)
theorem eq_zero_on_Icc_of_l2SqNorm_eq_zero {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1))
    (h0 : l2SqNorm u = 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : u x = 0 := by
  by_contra hne; have hpos : 0 < l2SqNorm u := intervalIntegral.integral_pos zero_lt_one
    (hu.norm.pow 2) (fun _ _ ↦ sq_nonneg _) ⟨x, hx, by positivity⟩; linarith
theorem l2SqNorm_quarticBubble_pos : 0 < l2SqNorm quarticBubble :=
  intervalIntegral.integral_pos zero_lt_one
    (contDiff_quarticBubble.continuous.norm.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by have := quarticBubble_half_ne_zero; positivity⟩
theorem l2SqNorm_quinticBubble_pos : 0 < l2SqNorm quinticBubble :=
  intervalIntegral.integral_pos zero_lt_one
    (contDiff_quinticBubble.continuous.norm.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by have := quinticBubble_half_ne_zero; positivity⟩
private lemma hasDerivAt_star_complex {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ star (g y)) (star g') x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hg
private lemma hasDerivAt_re_mul_star {g h : ℝ → ℂ} {g' h' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun y ↦ (g y * star (h y)).re) (g' * star (h x) + g x * star h').re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hg.mul (hasDerivAt_star_complex hh))
private lemma hasDerivAt_im_mul_star {g h : ℝ → ℂ} {g' h' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun y ↦ (g y * star (h y)).im) (g' * star (h x) + g x * star h').im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hg.mul (hasDerivAt_star_complex hh))
private lemma hasDerivAt_norm_sq_complex {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) : HasDerivAt (fun y ↦ ‖g y‖ ^ 2) (2 * (g' * star (g x)).re) x := by
  rw [show (fun y ↦ ‖g y‖ ^ 2) = fun y ↦ (g y * star (g y)).re from funext fun y ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]
  refine (hasDerivAt_re_mul_star hg hg).congr_deriv ?_
  have hre : (g x * star g').re = (g' * star (g x)).re := by
    rw [← Complex.conj_re (g' * star (g x)), ← Complex.star_def]; simp [mul_comm]
  rw [Complex.add_re, hre]; ring
theorem integral_two_mul_weight_re_iteratedDeriv_three {f : ℝ → ℂ} {q : ℝ → ℝ}
    (hf0 : ContinuousOn f (Icc 0 1)) (hf1 : ContinuousOn (deriv f) (Icc 0 1))
    (hf3 : ContinuousOn (iteratedDeriv 3 f) (Icc 0 1))
    (hfd : ∀ x ∈ Icc 0 1, HasDerivAt f (deriv f x) x ∧
      HasDerivAt (deriv f) (iteratedDeriv 2 f x) x ∧
      HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x)
    (hbc0 : f 0 = 0) (hbc1 : f 1 = 0) (hbc1' : deriv f 1 = 0) (hq : ContDiff ℝ 3 q) :
    (∫ x in (0 : ℝ)..1, 2 * q x * (iteratedDeriv 3 f x * star (f x)).re) =
      q 0 * ‖deriv f 0‖ ^ 2 - (∫ x in (0 : ℝ)..1, iteratedDeriv 3 q x * ‖f x‖ ^ 2) +
        3 * (∫ x in (0 : ℝ)..1, deriv q x * ‖deriv f x‖ ^ 2) := by
  have hq1 : ContDiff ℝ 2 (deriv q) := (hq : ContDiff ℝ (2 + 1) q).deriv'
  have hq2 : ContDiff ℝ 1 (iteratedDeriv 2 q) := by
    simpa [iteratedDeriv_succ] using (hq1 : ContDiff ℝ (1 + 1) (deriv q)).deriv'
  have hq3 : Continuous (iteratedDeriv 3 q) := by
    simpa [iteratedDeriv_succ] using hq2.continuous_deriv le_rfl
  set F : ℝ → ℝ := fun x ↦ 2 * q x * (iteratedDeriv 2 f x * star (f x)).re -
    2 * deriv q x * (deriv f x * star (f x)).re + iteratedDeriv 2 q x * ‖f x‖ ^ 2 -
    q x * ‖deriv f x‖ ^ 2
  set F' : ℝ → ℝ := fun x ↦ 2 * q x * (iteratedDeriv 3 f x * star (f x)).re +
    iteratedDeriv 3 q x * ‖f x‖ ^ 2 - 3 * (deriv q x * ‖deriv f x‖ ^ 2)
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (F' x) x := by
    rw [uIcc_of_le zero_le_one]; intro x hx; obtain ⟨hd0, hd1, hd2⟩ := hfd x hx
    have hqd0 := (hq.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := x)
    have hqd1 : HasDerivAt (deriv q) (iteratedDeriv 2 q x) x := by
      simpa [iteratedDeriv_succ] using (hq1.differentiable two_ne_zero).differentiableAt.hasDerivAt
    have hqd2 : HasDerivAt (iteratedDeriv 2 q) (iteratedDeriv 3 q x) x := by
      simpa [iteratedDeriv_succ] using (hq2.differentiable one_ne_zero).differentiableAt.hasDerivAt
    refine (((((hqd0.const_mul 2).mul (hasDerivAt_re_mul_star hd2 hd0)).sub
      ((hqd1.const_mul 2).mul (hasDerivAt_re_mul_star hd1 hd0))).add
      (hqd2.mul (hasDerivAt_norm_sq_complex hd0))).sub
      (hqd0.mul (hasDerivAt_norm_sq_complex hd1))).congr_deriv ?_
    have hself : (deriv f x * star (deriv f x)).re = ‖deriv f x‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [F', Complex.add_re, hself]; ring
  have hi1 : IntervalIntegrable (fun x ↦ 2 * q x * (iteratedDeriv 3 f x * star (f x)).re)
      volume 0 1 := ((continuousOn_const.mul hq.continuous.continuousOn).mul
        (Complex.reCLM.continuous.comp_continuousOn
          (hf3.mul hf0.star))).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ iteratedDeriv 3 q x * ‖f x‖ ^ 2) volume 0 1 :=
    (hq3.continuousOn.mul (hf0.norm.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hi3 : IntervalIntegrable (fun x ↦ deriv q x * ‖deriv f x‖ ^ 2) volume 0 1 :=
    (hq1.continuous.continuousOn.mul (hf1.norm.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have h12 := hi1.add hi2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (h12.sub (hi3.const_mul 3))
  rw [intervalIntegral.integral_sub h12 (hi3.const_mul 3), intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, show F 1 = 0 by simp [F, hbc1, hbc1'],
    show F 0 = -q 0 * ‖deriv f 0‖ ^ 2 by simp [F, hbc0]] at hftc; linarith
theorem integral_two_mul_weight_im_iteratedDeriv_two {f : ℝ → ℂ} {q : ℝ → ℝ}
    (hf0 : ContinuousOn f (Icc 0 1)) (hf1 : ContinuousOn (deriv f) (Icc 0 1))
    (hf2 : ContinuousOn (iteratedDeriv 2 f) (Icc 0 1))
    (hfd : ∀ x ∈ Icc 0 1, HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (iteratedDeriv 2 f x) x)
    (hbc0 : f 0 = 0) (hbc1 : f 1 = 0) (hq : ContDiff ℝ 1 q) :
    (∫ x in (0 : ℝ)..1, 2 * q x * (iteratedDeriv 2 f x * star (f x)).im) =
      -2 * ∫ x in (0 : ℝ)..1, deriv q x * (star (f x) * deriv f x).im := by
  set G : ℝ → ℝ := fun x ↦ 2 * q x * (deriv f x * star (f x)).im
  set G' : ℝ → ℝ := fun x ↦ 2 * q x * (iteratedDeriv 2 f x * star (f x)).im +
    2 * (deriv q x * (star (f x) * deriv f x).im)
  have hG : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt G (G' x) x := by
    rw [uIcc_of_le zero_le_one]; intro x hx; obtain ⟨hd0, hd1⟩ := hfd x hx
    refine ((((hq.differentiable one_ne_zero).differentiableAt.hasDerivAt.const_mul 2).mul
      (hasDerivAt_im_mul_star hd1 hd0))).congr_deriv ?_
    have him0 : (deriv f x * star (deriv f x)).im = 0 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    simp only [G', Complex.add_im, him0, mul_comm (star (f x)) (deriv f x)]; ring
  let ci := Complex.imCLM.continuous
  have hi1 : IntervalIntegrable (fun x ↦ 2 * q x * (iteratedDeriv 2 f x * star (f x)).im)
      volume 0 1 := ((continuousOn_const.mul hq.continuous.continuousOn).mul
        (ci.comp_continuousOn (hf2.mul hf0.star))).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ deriv q x * (star (f x) * deriv f x).im) volume 0 1 :=
    ((hq.continuous_deriv le_rfl).continuousOn.mul
      (ci.comp_continuousOn (hf0.star.mul hf1))).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hi1.add (hi2.const_mul 2))
  rw [intervalIntegral.integral_add hi1 (hi2.const_mul 2), intervalIntegral.integral_const_mul,
    show G 1 = 0 by simp [G, hbc1], show G 0 = 0 by simp [G, hbc0], sub_zero] at hftc; linarith
theorem hasDerivAt_weightedL2SqNorm {z : ℝ → ℝ → ℂ} {q : ℝ → ℝ} {T t : ℝ}
    (hz : IsClassicalReg z T) (hq : ContinuousOn q (Icc 0 1)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ weightedL2SqNorm q (fun x ↦ z x τ))
      (∫ x in (0 : ℝ)..1, 2 * q x * (dt z x t * star (z x t)).re) t := by
  have hab : Icc (t / 2) ((t + T) / 2) ⊆ Icc 0 T := fun s hs ↦
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hs := Icc_mem_nhds (show t / 2 < t by linarith [ht.1])
    (show t < (t + T) / 2 by linarith [ht.2])
  set μ := volume.restrict (Ioc (0 : ℝ) 1)
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (t / 2) ((t + T) / 2)
  set F : ℝ → ℝ → ℝ := fun τ x ↦ q x * ‖z x τ‖ ^ 2
  set F' : ℝ → ℝ → ℝ := fun τ x ↦ 2 * q x * (dt z x τ * star (z x τ)).re
  have hfst : MapsTo (Prod.fst : ℝ × ℝ → ℝ) K (Icc 0 1) := fun _ hp ↦ hp.1
  have hsub := prod_mono (Subset.rfl : Icc (0 : ℝ) 1 ⊆ Icc 0 1) hab
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.2 p.1) K :=
    (((continuousOn_const (c := (2 : ℝ))).mul (hq.comp continuousOn_fst hfst)).mul
      (Complex.reCLM.continuous.comp_continuousOn ((hz.2.2.2.2.1.mono hsub).mul
        (hz.1.mono hsub).star)))
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hG_cont.norm).bddAbove
  have hF_cont : ∀ τ ∈ Icc 0 T, ContinuousOn (F τ) (Icc 0 1) :=
    fun τ hτ ↦ hq.mul ((hz.continuousOn_u_x hτ).norm.pow 2)
  have hF'_cont : ContinuousOn (F' t) (Icc 0 1) :=
    ((continuousOn_const (c := (2 : ℝ))).mul hq).mul (Complex.reCLM.continuous.comp_continuousOn
      ((hz.continuousOn_dt_x (Ioo_subset_Icc_self ht)).mul
        (hz.continuousOn_u_x (Ioo_subset_Icc_self ht)).star))
  simpa only [weightedL2SqNorm_apply, intervalIntegral.integral_of_le zero_le_one, μ, F, F'] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Filter.mem_of_superset hs fun τ hτ ↦ ((hF_cont τ (hab hτ)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        ((hF_cont t (Ioo_subset_Icc_self ht)).intervalIntegrable_of_Icc zero_le_one))
      ((hF'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx τ hτ ↦
        hM (mem_image_of_mem _ (show (x, τ) ∈ K from ⟨Ioc_subset_Icc_self hx, hτ⟩)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 intervalIntegrable_const)
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx τ hτ ↦
        ((hasDerivAt_norm_sq_complex (hz.2.2.2.2.2.2 x (Ioc_subset_Icc_self hx) τ
          (hab hτ))).const_mul (q x)).congr_deriv (by simp only [F']; ring))).2
theorem hasDerivAt_weightedL2SqNorm_of_pde_eq {z : ℝ → ℝ → ℂ} {q : ℝ → ℝ} {T t χ γ B C : ℝ}
    {Icoeff R : ℝ → ℂ} (hz : IsClassicalReg z T) (hbc : HasThreeBC z T) (hq : ContDiff ℝ 3 q)
    (hI : ContinuousOn Icoeff (Icc 0 1)) (hR : ContinuousOn R (Icc 0 1)) (ht : t ∈ Ioo 0 T)
    (hpde : ∀ x ∈ Ioo 0 1, Complex.I * dt z x t + Complex.I * (χ : ℂ) * (B : ℂ) * dxxx z x t +
      (γ : ℂ) * (C : ℂ) * dxx z x t + Icoeff x * dx z x t = R x) :
    HasDerivAt (fun τ ↦ weightedL2SqNorm q (fun x ↦ z x τ)) (-χ * B * q 0 * ‖dx z 0 t‖ ^ 2 +
      χ * B * weightedL2SqNorm (iteratedDeriv 3 q) (fun x ↦ z x t) -
      3 * χ * B * weightedL2SqNorm (deriv q) (fun x ↦ dx z x t) +
      2 * γ * C * (∫ x in (0 : ℝ)..1, deriv q x * (star (z x t) * dx z x t).im) -
      2 * (∫ x in (0 : ℝ)..1, q x * (Icoeff x * star (z x t) * dx z x t).im) +
      2 * (∫ x in (0 : ℝ)..1, q x * (R x * star (z x t)).im)) t := by
  have ht' := Ioo_subset_Icc_self ht
  have hqc : ContinuousOn q (Icc 0 1) := hq.continuous.continuousOn
  have hf0 := hz.continuousOn_u_x ht'; have hf1 := hz.continuousOn_dx_x ht'
  have hf2 := hz.continuousOn_dxx_x ht'; have hf3 := hz.continuousOn_dxxx_x ht'
  have hpde_Icc : ∀ x ∈ Icc (0 : ℝ) 1, Complex.I * dt z x t +
      Complex.I * (χ : ℂ) * (B : ℂ) * dxxx z x t + (γ : ℂ) * (C : ℂ) * dxx z x t +
      Icoeff x * dx z x t = R x := EqOn.of_subset_closure hpde
    ((((continuousOn_const.mul (hz.continuousOn_dt_x ht')).add (continuousOn_const.mul hf3)).add
      (continuousOn_const.mul hf2)).add (hI.mul hf1)) hR Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, 2 * q x * (dt z x t * star (z x t)).re =
      -χ * B * (2 * q x * (dxxx z x t * star (z x t)).re) -
        γ * C * (2 * q x * (dxx z x t * star (z x t)).im) -
        2 * (q x * (Icoeff x * star (z x t) * dx z x t).im) +
        2 * (q x * (R x * star (z x t)).im) := fun x hx ↦ by
    have him := congrArg (fun w : ℂ ↦ (w * star (z x t)).im) (hpde_Icc x hx)
    simp only [add_mul, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at him ⊢
    linear_combination 2 * q x * him
  set f : ℝ → ℂ := fun x ↦ z x t; obtain ⟨hb0, hb1, hb1'⟩ := hasThreeBC_iff.1 hbc t ht'
  have hdf : deriv f = fun x ↦ dx z x t := funext fun x ↦ (dx_apply z x t).symm
  have hd2f : iteratedDeriv 2 f = fun x ↦ dxx z x t := funext fun x ↦ (dxx_apply z x t).symm
  have hd3f : iteratedDeriv 3 f = fun x ↦ dxxx z x t := funext fun x ↦ (dxxx_apply z x t).symm
  have hibp3 := integral_two_mul_weight_re_iteratedDeriv_three (f := f) hf0 (hdf.symm ▸ hf1)
    (hd3f.symm ▸ hf3) (fun x _ ↦ by rw [hdf, hd2f, hd3f]; exact hz.2.2.2.2.2.1 t ht' x)
    hb0 hb1 (by rw [hdf]; exact hb1') hq
  have hibp2 := integral_two_mul_weight_im_iteratedDeriv_two (f := f) hf0 (hdf.symm ▸ hf1)
    (hd2f.symm ▸ hf2) (fun x _ ↦ by
      rw [hdf, hd2f]; exact ⟨(hz.2.2.2.2.2.1 t ht' x).1, (hz.2.2.2.2.2.1 t ht' x).2.1⟩)
    hb0 hb1 (hq.of_le (by norm_num))
  have hi3 : IntervalIntegrable (fun x ↦ 2 * q x * (dxxx z x t * star (z x t)).re) volume 0 1 :=
    ((continuousOn_const.mul hqc).mul (Complex.reCLM.continuous.comp_continuousOn
      (hf3.mul hf0.star))).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ 2 * q x * (dxx z x t * star (z x t)).im) volume 0 1 :=
    ((continuousOn_const.mul hqc).mul (Complex.imCLM.continuous.comp_continuousOn
      (hf2.mul hf0.star))).intervalIntegrable_of_Icc zero_le_one
  have hiI : IntervalIntegrable (fun x ↦ q x * (Icoeff x * star (z x t) * dx z x t).im)
      volume 0 1 := (hqc.mul (Complex.imCLM.continuous.comp_continuousOn
        ((hI.mul hf0.star).mul hf1))).intervalIntegrable_of_Icc zero_le_one
  have hiR : IntervalIntegrable (fun x ↦ q x * (R x * star (z x t)).im) volume 0 1 :=
    (hqc.mul (Complex.imCLM.continuous.comp_continuousOn
      (hR.mul hf0.star))).intervalIntegrable_of_Icc zero_le_one
  have h12 := (hi3.const_mul (-χ * B)).sub (hi2.const_mul (γ * C))
  refine (hasDerivAt_weightedL2SqNorm hz hqc ht).congr_deriv ?_
  rw [intervalIntegral.integral_congr (fun x hx ↦ hpt x (by rwa [uIcc_of_le zero_le_one] at hx)),
    intervalIntegral.integral_add (h12.sub (hiI.const_mul 2)) (hiR.const_mul 2),
    intervalIntegral.integral_sub h12 (hiI.const_mul 2),
    intervalIntegral.integral_sub (hi3.const_mul (-χ * B)) (hi2.const_mul (γ * C)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [f, hdf, hd2f, hd3f] at hibp3 hibp2
  rw [hibp3, hibp2, weightedL2SqNorm_apply, weightedL2SqNorm_apply]; ring
end Papers.arxiv_2406_18793
