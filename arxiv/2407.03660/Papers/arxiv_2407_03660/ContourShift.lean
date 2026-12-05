module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "A
   number field analogue of Ramanujan's identity for ζ(2m + 1)", arXiv:2407.03660,
   https://arxiv.org/abs/2407.03660, DOI: https://doi.org/10.1016/j.jmaa.2025.129538. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Contour.Residue.SimplePole

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Contour.PolarPart.Decomposition
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables

/-!
# Mellin–Barnes Rectangular Contour Shift and Residue Calculus

Complex-analytic contour-integration and residue infrastructure for Sections 3 and 4 of
Bansal–Maji (`arXiv:2407.03660`), proved under standard Lean axioms:

1. **Vertical integrability and rectangular Cauchy residue contour shift**:
   `integrable_vertical_of_exp_decay`, `vertical_contour_shift_finset_poles`, and
   `vertical_contour_shift_open_strip`.
2. **Simple-pole and higher-order iterated-derivative punctured-limit residue formulas**:
   `residue_eq_of_tendsto_mul_sub`, `residue_eq_of_pow_mul_eventuallyEq_analyticAt`,
   `residue_eq_of_pow_succ_mul_eventuallyEq_analyticAt`, `tendsto_iteratedDeriv_pow_mul_residue`,
   `tendsto_iteratedDeriv_pow_mul_residue_of_meromorphicAt`,
   `residue_eq_of_tendsto_iteratedDeriv_pow_mul`, and `residue_eq_limUnder_iteratedDeriv_pow_mul`.
3. **Affine reflection symmetries (`s ↦ -s - b`) for residues and vertical integrals**:
   `residue_comp_neg_sub`, `residue_comp_neg`, `residue_eq_of_eventuallyEq_const_mul_comp_neg_sub`,
   `integral_vertical_neg_sub`, `integral_vertical_neg`, and `integral_vertical_of_eq_on_re`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_03660

open Complex Filter MeasureTheory Set Topology

/-! ### Vertical integrability and rectangular boundary helpers -/

/-- A continuous vertical-line integrand `t ↦ g (σ + t * I)` with exponential tail decay
`‖g (σ + t * I)‖ ≤ M * exp (-η * |t|)` for `|t| ≥ T₀` (`η > 0`) is Bochner integrable on `ℝ`. -/
theorem integrable_vertical_of_exp_decay {g : ℂ → ℂ} {σ M η T₀ : ℝ} (hη : 0 < η)
    (hcont : Continuous fun t : ℝ ↦ g ((σ : ℂ) + (t : ℂ) * Complex.I))
    (hbd : ∀ t : ℝ, T₀ ≤ |t| →
      ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-η * |t|)) :
    Integrable fun t : ℝ ↦ g ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  have hexp : Integrable fun t : ℝ ↦ Real.exp (-η * |t|) := by
    have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
        (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
    have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
      (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
        (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi
  set R : ℝ := max T₀ 0
  have hmeas : MeasurableSet {t : ℝ | R ≤ |t|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have htail : IntegrableOn (fun t : ℝ ↦ g ((σ : ℂ) + (t : ℂ) * Complex.I)) {t : ℝ | R ≤ |t|} :=
    (hexp.const_mul M).integrableOn.mono' hcont.aestronglyMeasurable.restrict
      ((ae_restrict_mem hmeas).mono fun t ht ↦ hbd t ((le_max_left T₀ 0).trans ht))
  rw [← integrableOn_univ]
  exact (hcont.integrableOn_Icc.union htail).mono_set fun t _ ↦
    (le_or_gt R |t|).elim Or.inr fun h ↦ Or.inl (abs_le.mp h.le)

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {E : Set ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) E) : ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun T : ℝ ↦ ∑ i ∈ s, f i T) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def rectEdges (α c T : ℝ) : Set ℂ :=
  {z : ℂ | (z.re ∈ uIcc α c ∧ (z.im = -T ∨ z.im = T)) ∨
    ((z.re = c ∨ z.re = α) ∧ z.im ∈ uIcc (-T) T)}

private def rectBoundary (f : ℂ → ℂ) (α c T : ℝ) : ℂ :=
  (∫ x : ℝ in α..c, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in α..c, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
    Complex.I * (∫ y : ℝ in (-T)..T, f ((c : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I * (∫ y : ℝ in (-T)..T, f ((α : ℂ) + (y : ℂ) * Complex.I))

private lemma notMem_rectEdges_of_strict {α c T : ℝ} {p : ℂ}
    (hlo : α < p.re) (hhi : p.re < c) (him : |p.im| < T) : p ∉ rectEdges α c T := by
  have him' := abs_lt.mp him; rintro (⟨_, h | h⟩ | ⟨h | h, _⟩) <;> linarith

private lemma continuousOn_div_sub_pow (a p : ℂ) {α c T : ℝ}
    (hp : p ∉ rectEdges α c T) (m : ℕ) :
    ContinuousOn (fun z : ℂ ↦ a / (z - p) ^ m) (rectEdges α c T) :=
  continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow m) fun z hz ↦
    pow_ne_zero m (sub_ne_zero.mpr fun h : z = p ↦ hp (h ▸ hz))

private lemma horiz_mem {α c T y x : ℝ} (hy : y = -T ∨ y = T) (hx : x ∈ uIcc α c) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ rectEdges α c T :=
  Or.inl ⟨by simpa using hx, by simpa using hy⟩

private lemma vert_mem {α c T x y : ℝ} (hx : x = c ∨ x = α) (hy : y ∈ uIcc (-T) T) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ rectEdges α c T :=
  Or.inr ⟨by simpa using hx, by simpa using hy⟩

private lemma horiz_int {f : ℂ → ℂ} {α c T y : ℝ} (hf : ContinuousOn f (rectEdges α c T))
    (hy : y = -T ∨ y = T) :
    IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I)) volume α c :=
  (hf.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
    fun _ ↦ horiz_mem hy).intervalIntegrable

private lemma vert_int {f : ℂ → ℂ} {α c T x : ℝ} (hf : ContinuousOn f (rectEdges α c T))
    (hx : x = c ∨ x = α) :
    IntervalIntegrable (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I)) volume (-T) T :=
  (hf.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    fun _ ↦ vert_mem hx).intervalIntegrable

private lemma rectBoundary_congr {f₁ f₂ : ℂ → ℂ} {α c T : ℝ}
    (heq : EqOn f₁ f₂ (rectEdges α c T)) : rectBoundary f₁ α c T = rectBoundary f₂ α c T := by
  simp only [rectBoundary,
    intervalIntegral.integral_congr fun _ hx ↦ heq (horiz_mem (Or.inl rfl) hx),
    intervalIntegral.integral_congr fun _ hx ↦ heq (horiz_mem (Or.inr rfl) hx),
    intervalIntegral.integral_congr fun _ hy ↦ heq (vert_mem (Or.inl rfl) hy),
    intervalIntegral.integral_congr fun _ hy ↦ heq (vert_mem (Or.inr rfl) hy)]

private lemma rectBoundary_const_mul (a : ℂ) (f : ℂ → ℂ) (α c T : ℝ) :
    rectBoundary (fun z ↦ a * f z) α c T = a * rectBoundary f α c T := by
  simp only [rectBoundary, intervalIntegral.integral_const_mul]; ring

private lemma rectBoundary_add {f₁ f₂ : ℂ → ℂ} {α c T : ℝ}
    (hc₁ : ContinuousOn f₁ (rectEdges α c T)) (hc₂ : ContinuousOn f₂ (rectEdges α c T)) :
    rectBoundary (fun z ↦ f₁ z + f₂ z) α c T =
      rectBoundary f₁ α c T + rectBoundary f₂ α c T := by
  simp only [rectBoundary,
    intervalIntegral.integral_add (horiz_int hc₁ (Or.inl rfl)) (horiz_int hc₂ (Or.inl rfl)),
    intervalIntegral.integral_add (horiz_int hc₁ (Or.inr rfl)) (horiz_int hc₂ (Or.inr rfl)),
    intervalIntegral.integral_add (vert_int hc₁ (Or.inl rfl)) (vert_int hc₂ (Or.inl rfl)),
    intervalIntegral.integral_add (vert_int hc₁ (Or.inr rfl)) (vert_int hc₂ (Or.inr rfl))]
  ring

private lemma rectBoundary_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {α c T : ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (rectEdges α c T)) :
    rectBoundary (fun z ↦ ∑ i ∈ s, f i z) α c T = ∑ i ∈ s, rectBoundary (f i) α c T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectBoundary]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [rectBoundary_add (hf a (Finset.mem_insert_self a s))
      (continuousOn_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma rectBoundary_eq_zero_of_hasDerivAt {F f : ℂ → ℂ} {α c T : ℝ}
    (hf : ContinuousOn f (rectEdges α c T)) (hF : ∀ z ∈ rectEdges α c T, HasDerivAt F (f z) z) :
    rectBoundary f α c T = 0 := by
  have hhoriz (y : ℝ) (hy : y = -T ∨ y = T) :
      ∫ x : ℝ in α..c, f ((x : ℂ) + (y : ℂ) * Complex.I) =
        F ((c : ℂ) + (y : ℂ) * Complex.I) - F ((α : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I))
      (fun x hx ↦ by
        have hx' := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
        simpa [Function.comp_def] using (hF _ (horiz_mem hy hx)).scomp x hx')
      (horiz_int hf hy)
  have hvert (x : ℝ) (hx : x = c ∨ x = α) :
      Complex.I * ∫ y : ℝ in (-T)..T, f ((x : ℂ) + (y : ℂ) * Complex.I) =
        F ((x : ℂ) + (T : ℂ) * Complex.I) - F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) (fun y hy ↦ ?_)
      ((vert_int hf hx).const_mul Complex.I)
    have hy' := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
    simpa [Function.comp_def, smul_eq_mul] using (hF _ (vert_mem hx hy)).scomp y hy'
  rw [rectBoundary, hhoriz (-T) (Or.inl rfl), hhoriz T (Or.inr rfl),
    hvert c (Or.inl rfl), hvert α (Or.inr rfl)]
  ring

private lemma rectBoundary_inv_sub_pow_eq_zero {p : ℂ} {α c T : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hlo : α < p.re) (hhi : p.re < c) (him : |p.im| < T) :
    rectBoundary (fun z ↦ 1 / (z - p) ^ (k + 1)) α c T = 0 := by
  have hp_not := notMem_rectEdges_of_strict hlo hhi him
  refine rectBoundary_eq_zero_of_hasDerivAt (F := fun z ↦ -((k : ℂ)⁻¹ * ((z - p) ^ k)⁻¹))
    (continuousOn_div_sub_pow 1 p hp_not (k + 1)) fun z hz ↦ ?_
  have hzp : z - p ≠ 0 := sub_ne_zero.mpr fun h : z = p ↦ hp_not (h ▸ hz)
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : HasDerivAt (fun w : ℂ ↦ (w - p) ^ k) ((k : ℂ) * (z - p) ^ (k - 1)) z := by
    simpa using ((hasDerivAt_id z).sub_const p).fun_pow k
  refine (((hpow.inv (pow_ne_zero k hzp)).const_mul (k : ℂ)⁻¹).neg).congr_deriv ?_
  have hpow_eq : ((z - p) ^ k) ^ 2 = (z - p) ^ (k - 1) * (z - p) ^ (k + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have h1 : (z - p) ^ (k - 1) ≠ 0 := pow_ne_zero _ hzp
  have h2 : (z - p) ^ (k + 1) ≠ 0 := pow_ne_zero _ hzp
  rw [hpow_eq]; field_simp [hk0, h1, h2]

private lemma tendsto_I_mul_integral_sub_inv_pos {d : ℝ} (hd : 0 < d) (y : ℝ) :
    Tendsto (fun T : ℝ ↦
      Complex.I * ∫ t in (-T)..T, ((d : ℂ) + ((t - y : ℝ) : ℂ) * Complex.I)⁻¹)
      atTop (𝓝 ((Real.pi : ℂ) * Complex.I)) := by
  let γ : ℝ → ℂ := fun t ↦ (d : ℂ) + ((t - y : ℝ) : ℂ) * Complex.I
  have hγ_slit (t : ℝ) : γ t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa [γ] using hd))
  have hftc (T : ℝ) : Complex.I * ∫ t in (-T)..T, (γ t)⁻¹ =
      Complex.log (γ T) - Complex.log (γ (-T)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcont : Continuous fun t : ℝ ↦ Complex.I * (γ t)⁻¹ :=
      continuous_const.mul ((continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul
          continuous_const)).inv₀ fun t ↦ Complex.slitPlane_ne_zero (hγ_slit t))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ Complex.log (γ t))
      (fun t _ ↦ ?_) (hcont.intervalIntegrable _ _)
    have h1 : HasDerivAt (fun x : ℝ ↦ ((x - y : ℝ) : ℂ)) 1 t := by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.hasDerivAt (x := t - y)).scomp t ((hasDerivAt_id t).sub_const y)
    simpa [Function.comp_def, smul_eq_mul] using
      (Complex.hasDerivAt_log (hγ_slit t)).scomp t
        (by simpa [γ] using (h1.mul_const Complex.I).const_add (d : ℂ))
  have hinv0 : Tendsto (fun T : ℝ ↦ ((T⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hray (sgn : ℝ) : Tendsto (fun T : ℝ ↦ γ (sgn * T) * ((T⁻¹ : ℝ) : ℂ))
      atTop (𝓝 ((sgn : ℂ) * Complex.I)) := by
    have h := (hinv0.const_mul ((d : ℂ) - (y : ℂ) * Complex.I)).add
      (tendsto_const_nhds (x := (sgn : ℂ) * Complex.I))
    rw [mul_zero, zero_add] at h
    refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    dsimp only [γ]; push_cast; field_simp [hT0]; ring
  have hI_slit : Complex.I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp))
  have hnI_slit : -Complex.I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp))
  have hlim_pos : Tendsto (fun T : ℝ ↦ γ T * ((T⁻¹ : ℝ) : ℂ)) atTop (𝓝 Complex.I) := by
    simpa only [one_mul, Complex.ofReal_one] using hray 1
  have hlim_neg : Tendsto (fun T : ℝ ↦ γ (-T) * ((T⁻¹ : ℝ) : ℂ)) atTop (𝓝 (-Complex.I)) := by
    simpa only [neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one] using hray (-1)
  have hlog_sub := (((Complex.hasDerivAt_log hI_slit).continuousAt.tendsto.comp hlim_pos).sub
    ((Complex.hasDerivAt_log hnI_slit).continuousAt.tendsto.comp hlim_neg))
  rw [Complex.log_I, Complex.log_neg_I,
    show (Real.pi : ℂ) / 2 * Complex.I - -((Real.pi : ℂ) / 2) * Complex.I =
      (Real.pi : ℂ) * Complex.I by ring] at hlog_sub
  refine hlog_sub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.log_mul_ofReal T⁻¹ (inv_pos.mpr hT) _ (Complex.slitPlane_ne_zero (hγ_slit T)),
    Complex.log_mul_ofReal T⁻¹ (inv_pos.mpr hT) _ (Complex.slitPlane_ne_zero (hγ_slit (-T))),
    add_sub_add_left_eq_sub, ← hftc T]

private lemma tendsto_I_mul_integral_sub_inv_vertical (d y : ℝ) (hd : d ≠ 0) :
    Tendsto (fun T : ℝ ↦
      Complex.I * ∫ t in (-T)..T, ((d : ℂ) + ((t - y : ℝ) : ℂ) * Complex.I)⁻¹)
      atTop (𝓝 (if 0 < d then (Real.pi : ℂ) * Complex.I else -((Real.pi : ℂ) * Complex.I))) := by
  by_cases hdp : 0 < d
  · rw [ite_eq_left hdp]; exact tendsto_I_mul_integral_sub_inv_pos hdp y
  · rw [ite_eq_right hdp]
    have hdn : 0 < -d := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hdp) hd)
    refine (tendsto_I_mul_integral_sub_inv_pos hdn (-y)).neg.congr fun T ↦ ?_
    have hcomp : ∫ t in (-T)..T, (((-d : ℝ) : ℂ) + ((t - -y : ℝ) : ℂ) * Complex.I)⁻¹ =
        ∫ t in (-T)..T, (((-d : ℝ) : ℂ) + ((-t - -y : ℝ) : ℂ) * Complex.I)⁻¹ := by
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun t : ℝ ↦ (((-d : ℝ) : ℂ) + ((t - -y : ℝ) : ℂ) * Complex.I)⁻¹) (a := -T) (b := T)
      simpa only [neg_neg] using h1.symm
    rw [← mul_neg, hcomp, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← inv_neg]; congr 1
    apply Complex.ext
    · simp
    · simp; ring

private lemma tendsto_rectBoundary_polarTerm {a p : ℂ} {α c : ℝ} (hαc : α < c)
    (hlo : α < p.re) (hhi : p.re < c) (k : ℕ) :
    Tendsto (fun T : ℝ ↦ rectBoundary (fun z ↦ a / (z - p) ^ (k + 1)) α c T) atTop
      (𝓝 (if k = 0 then a * (2 * (Real.pi : ℂ) * Complex.I) else 0)) := by
  have hmul (T : ℝ) : rectBoundary (fun z ↦ a / (z - p) ^ (k + 1)) α c T =
      a * rectBoundary (fun z ↦ 1 / (z - p) ^ (k + 1)) α c T := by
    have hfn : (fun z : ℂ ↦ a / (z - p) ^ (k + 1)) =
        fun z : ℂ ↦ a * (1 / (z - p) ^ (k + 1)) := by ext z; rw [mul_one_div]
    rw [hfn, rectBoundary_const_mul]
  simp_rw [hmul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [ite_eq_left rfl]
    refine Tendsto.const_mul a ?_
    have hhoriz (sgn : ℝ) (hsgn : |sgn| = 1) : Tendsto (fun T : ℝ ↦
        ∫ x : ℝ in α..c, 1 / ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - p) ^ 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := -|p.im|)))).const_mul (c - α))
      filter_upwards [eventually_gt_atTop |p.im|] with T hT
      have habs : |sgn * T| = T := by
        rw [abs_mul, hsgn, one_mul, abs_of_pos ((abs_nonneg p.im).trans_lt hT)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (T - |p.im|)⁻¹)
        fun x _ ↦ ?_).trans (by rw [abs_of_pos (sub_pos.mpr hαc), mul_comm]; rfl)
      rw [pow_one, one_div, norm_inv]
      refine inv_anti₀ (sub_pos.mpr hT) ?_
      have htri := abs_sub_abs_le_abs_sub (sgn * T) p.im
      rw [habs] at htri
      have him_eq : |sgn * T - p.im| =
          |((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - p).im| := by simp
      exact htri.trans (him_eq ▸ Complex.abs_im_le_norm _)
    have hvert (σ : ℝ) (hσ : σ ≠ p.re) : Tendsto (fun T : ℝ ↦
        Complex.I * ∫ y : ℝ in (-T)..T, 1 / ((σ : ℂ) + (y : ℂ) * Complex.I - p) ^ 1) atTop
        (𝓝 (if 0 < σ - p.re then (Real.pi : ℂ) * Complex.I
          else -((Real.pi : ℂ) * Complex.I))) := by
      refine (tendsto_I_mul_integral_sub_inv_vertical (σ - p.re) p.im
        (sub_ne_zero.mpr hσ)).congr fun T ↦ ?_
      congr 1; refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [pow_one, one_div]; congr 1; apply Complex.ext <;> simp
    have hcomb := (((hhoriz (-1) (by norm_num)).sub (hhoriz 1 (by norm_num))).add
      (hvert c hhi.ne')).sub (hvert α hlo.ne)
    rw [ite_eq_left (sub_pos.mpr hhi), ite_eq_right (not_lt.mpr (sub_neg.mpr hlo).le),
      show (0 : ℂ) - 0 + (Real.pi : ℂ) * Complex.I - -((Real.pi : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * Complex.I by ring] at hcomb
    exact hcomb.congr fun T ↦ by simp [rectBoundary]
  · rw [ite_eq_right hk.ne', ← mul_zero a]
    exact Tendsto.const_mul a (tendsto_const_nhds.congr'
      ((eventually_gt_atTop |p.im|).mono fun T hT ↦
        (rectBoundary_inv_sub_pow_eq_zero hk hlo hhi hT).symm))

/-! ### Rectangular Mellin–Barnes Cauchy residue contour shift -/

/-- **Rectangular Mellin–Barnes vertical contour shift across arbitrary-order poles**: let `U` be an
open neighborhood of `{s : ℂ | s.re ∈ [α, c]}` (`α < c`), let `S : Finset ℂ` satisfy
`α < p.re < c` for every `p ∈ S`, and let `g : ℂ → ℂ` be holomorphic on `U \ S` and meromorphic at
every `p ∈ S`. Under uniform strip exponential decay `‖g(σ + t I)‖ ≤ M * exp (-η * |t|)` (`η > 0`),
both vertical-line integrands are integrable on `ℝ` and
`(2π)⁻¹ ∫ g(c + t I) dt = (2π)⁻¹ ∫ g(α + t I) dt + ∑ p ∈ S, residue g p`. -/
theorem vertical_contour_shift_finset_poles {g : ℂ → ℂ} {α c : ℝ} {S : Finset ℂ} {U : Set ℂ}
    (hαc : α < c) (hU : IsOpen U) (hStrip : {s : ℂ | s.re ∈ Set.Icc α c} ⊆ U)
    (hS : ∀ p ∈ S, α < p.re ∧ p.re < c)
    (hDiff : DifferentiableOn ℂ g (U \ (S : Set ℂ)))
    (hMero : ∀ p ∈ S, MeromorphicAt g p)
    (hDecay : ∃ M > (0 : ℝ), ∃ η > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ),
      ∀ σ ∈ Set.Icc α c, ∀ t : ℝ, T₀ ≤ |t| →
        ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-η * |t|)) :
    Integrable (fun t : ℝ ↦ g ((c : ℂ) + (t : ℂ) * Complex.I)) ∧
    Integrable (fun t : ℝ ↦ g ((α : ℂ) + (t : ℂ) * Complex.I)) ∧
    (2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ, g ((c : ℂ) + (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ, g ((α : ℂ) + (t : ℂ) * Complex.I)) +
        ∑ p ∈ S, TauCeti.Contour.residue g p := by
  have _ := hU
  obtain ⟨M, _, η, hη, T₀, _, hbd⟩ := hDecay
  have hcont_line (σ : ℝ) (hσ : σ ∈ Icc α c) (hσS : ∀ p ∈ S, p.re ≠ σ) :
      Continuous fun t : ℝ ↦ g ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    hDiff.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ ↦
        ⟨hStrip (by simpa using hσ), fun hp ↦ hσS _ (Finset.mem_coe.mp hp) (by simp)⟩
  have hint_c : Integrable fun t : ℝ ↦ g ((c : ℂ) + (t : ℂ) * Complex.I) :=
    integrable_vertical_of_exp_decay hη
      (hcont_line c ⟨hαc.le, le_rfl⟩ fun p hp ↦ (hS p hp).2.ne) (hbd c ⟨hαc.le, le_rfl⟩)
  have hint_α : Integrable fun t : ℝ ↦ g ((α : ℂ) + (t : ℂ) * Complex.I) :=
    integrable_vertical_of_exp_decay hη
      (hcont_line α ⟨le_rfl, hαc.le⟩ fun p hp ↦ (hS p hp).1.ne') (hbd α ⟨le_rfl, hαc.le⟩)
  refine ⟨hint_c, hint_α, ?_⟩
  set decomp := TauCeti.Contour.PolarPartDecomposition.ofMeromorphic hDiff hMero
  have hhoriz_g (sgn : ℝ) (hsgn : |sgn| = 1) : Tendsto (fun T : ℝ ↦
      ∫ x : ℝ in α..c, g ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun T : ℝ ↦ (c - α) * (M * Real.exp (-η * T))) atTop (𝓝 0) by
        simpa using ((Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul M).const_mul (c - α))
    filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
    have habs : |sgn * T| = T := by
      rw [abs_mul, hsgn, one_mul, abs_of_pos (zero_lt_one.trans_le ((le_max_right T₀ 1).trans hT))]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Real.exp (-η * T))
      fun x hx ↦ ?_).trans (by rw [abs_of_pos (sub_pos.mpr hαc), mul_comm])
    rw [uIoc_of_le hαc.le] at hx
    simpa [habs] using hbd x ⟨hx.1.le, hx.2⟩ (sgn * T) (habs.symm ▸ (le_max_left T₀ 1).trans hT)
  have hlhs : Tendsto (fun T : ℝ ↦ rectBoundary g α c T) atTop
      (𝓝 (Complex.I * (∫ t : ℝ, g ((c : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t : ℝ, g ((α : ℂ) + (t : ℂ) * Complex.I)))) := by
    have hr := (intervalIntegral_tendsto_integral hint_c tendsto_neg_atTop_atBot
      tendsto_id).const_mul Complex.I
    have hl := (intervalIntegral_tendsto_integral hint_α tendsto_neg_atTop_atBot
      tendsto_id).const_mul Complex.I
    simpa [rectBoundary] using (((hhoriz_g (-1) (by norm_num)).sub
      (hhoriz_g 1 (by norm_num))).add hr).sub hl
  have hpolar_each (p : S) : Tendsto (fun T : ℝ ↦ rectBoundary (decomp.polarPart p) α c T) atTop
      (𝓝 (TauCeti.Contour.residue g p * (2 * (Real.pi : ℂ) * Complex.I))) := by
    have hsum_lim := tendsto_sum Finset.univ
      fun k : Fin (TauCeti.Contour.PolarPartDecomposition.order decomp p) ↦ fun _ ↦
        tendsto_rectBoundary_polarTerm
          (a := TauCeti.Contour.PolarPartDecomposition.coeff decomp p k)
          hαc (hS p.1 p.2).1 (hS p.1 p.2).2 k.val
    rw [TauCeti.Contour.PolarPartDecomposition.sum_ite_coeff_eq_residue_mul decomp p
      (2 * (Real.pi : ℂ) * Complex.I)] at hsum_lim
    refine hsum_lim.congr' ((eventually_gt_atTop |p.1.im|).mono fun T hT ↦ ?_)
    have hp_not := notMem_rectEdges_of_strict (hS p.1 p.2).1 (hS p.1 p.2).2 hT
    rw [← rectBoundary_sum Finset.univ fun k _ ↦
      continuousOn_div_sub_pow (TauCeti.Contour.PolarPartDecomposition.coeff decomp p k)
        p.1 hp_not (k.val + 1)]
    exact rectBoundary_congr fun z _ ↦ (decomp.polarPart_eq p z).symm
  have hrhs : Tendsto (fun T : ℝ ↦ rectBoundary g α c T) atTop
      (𝓝 ((∑ p ∈ S, TauCeti.Contour.residue g p) * (2 * (Real.pi : ℂ) * Complex.I))) := by
    have htot := tendsto_sum S.attach fun p _ ↦ hpolar_each p
    rw [S.sum_attach fun x ↦ TauCeti.Contour.residue g x * (2 * (Real.pi : ℂ) * Complex.I),
      ← Finset.sum_mul] at htot
    refine htot.congr' ((eventually_ge_atTop (1 + ∑ q ∈ S, |q.im|)).mono fun T hT ↦ ?_)
    have hp_im (q : ℂ) (hq : q ∈ S) : |q.im| < T := by
      linarith [Finset.single_le_sum (fun r _ ↦ abs_nonneg r.im) hq]
    have hed_sub : rectEdges α c T ⊆ U \ (S : Set ℂ) := fun z hz ↦ by
      refine ⟨hStrip ?_, fun hzS ↦ notMem_rectEdges_of_strict (hS z (Finset.mem_coe.mp hzS)).1
        (hS z (Finset.mem_coe.mp hzS)).2 (hp_im z (Finset.mem_coe.mp hzS)) hz⟩
      rcases hz with ⟨hre, _⟩ | ⟨hre | hre, _⟩
      · change z.re ∈ Icc α c; rwa [uIcc_of_le hαc.le] at hre
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hc_rem :=
      decomp.analyticRemainder_differentiableOn.continuousOn.mono
        fun _ hz ↦ (hed_sub hz).1
    have hc_pol (p : S) : ContinuousOn (decomp.polarPart p) (rectEdges α c T) :=
      (continuousOn_sum Finset.univ fun k _ ↦ continuousOn_div_sub_pow
        (TauCeti.Contour.PolarPartDecomposition.coeff decomp p k) p.1
        (notMem_rectEdges_of_strict (hS p.1 p.2).1 (hS p.1 p.2).2 (hp_im p.1 p.2))
        (k.val + 1)).congr fun z _ ↦ decomp.polarPart_eq p z
    have hrem_zero : rectBoundary decomp.analyticRemainder α c T = 0 := by
      have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        decomp.analyticRemainder ⟨α, -T⟩ ⟨c, T⟩
        ((TauCeti.Contour.PolarPartDecomposition.analyticRemainder_differentiableOn decomp).mono
          fun z hz ↦ hStrip (by have h1 := hz.1; rwa [uIcc_of_le hαc.le] at h1))
      simpa only [rectBoundary, smul_eq_mul] using h
    dsimp only
    rw [rectBoundary_congr (f₂ := fun z ↦ decomp.analyticRemainder z +
          ∑ p ∈ S.attach, decomp.polarPart p z) (fun z hz ↦ decomp.f_eq z (hed_sub hz)),
      rectBoundary_add hc_rem (continuousOn_sum S.attach fun p _ ↦ hc_pol p),
      hrem_zero, zero_add, rectBoundary_sum S.attach fun p _ ↦ hc_pol p]
  have heq := tendsto_nhds_unique hlhs hrhs
  have hI_eq : Complex.I * ((∫ t : ℝ, g ((c : ℂ) + (t : ℂ) * Complex.I)) -
      ((∫ t : ℝ, g ((α : ℂ) + (t : ℂ) * Complex.I)) +
        (2 * Real.pi : ℂ) * ∑ p ∈ S, TauCeti.Contour.residue g p)) = 0 := by
    linear_combination heq
  have hJc : ∫ t : ℝ, g ((c : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t : ℝ, g ((α : ℂ) + (t : ℂ) * Complex.I)) +
        (2 * Real.pi : ℂ) * ∑ p ∈ S, TauCeti.Contour.residue g p :=
    sub_eq_zero.mp ((mul_eq_zero.mp hI_eq).resolve_left Complex.I_ne_zero)
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hJc, mul_add, inv_mul_cancel_left₀ h2pi]

/-- Open-strip specialization of `vertical_contour_shift_finset_poles`: if `g` is holomorphic on
`{s : ℂ | α₁ < s.re ∧ s.re < c₁} \ S` with `α₁ < α < c < c₁` and meromorphic at each `p ∈ S`
inside `(α, c)`, then shifting the Mellin–Barnes vertical line from `c` to `α` picks up
`∑ p ∈ S, residue g p`. -/
theorem vertical_contour_shift_open_strip {g : ℂ → ℂ} {α₁ α c c₁ : ℝ} {S : Finset ℂ}
    (hα₁ : α₁ < α) (hαc : α < c) (hc₁ : c < c₁)
    (hS : ∀ p ∈ S, α < p.re ∧ p.re < c)
    (hDiff : DifferentiableOn ℂ g ({s : ℂ | α₁ < s.re ∧ s.re < c₁} \ (S : Set ℂ)))
    (hMero : ∀ p ∈ S, MeromorphicAt g p)
    (hDecay : ∃ M > (0 : ℝ), ∃ η > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ),
      ∀ σ ∈ Set.Icc α c, ∀ t : ℝ, T₀ ≤ |t| →
        ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-η * |t|)) :
    Integrable (fun t : ℝ ↦ g ((c : ℂ) + (t : ℂ) * Complex.I)) ∧
    Integrable (fun t : ℝ ↦ g ((α : ℂ) + (t : ℂ) * Complex.I)) ∧
    (2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ, g ((c : ℂ) + (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ, g ((α : ℂ) + (t : ℂ) * Complex.I)) +
        ∑ p ∈ S, TauCeti.Contour.residue g p :=
  vertical_contour_shift_finset_poles hαc
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))
    (fun _ hs ↦ ⟨hα₁.trans_le hs.1, hs.2.trans_lt hc₁⟩) hS hDiff hMero hDecay

/-! ### Simple-pole and higher-order pole punctured-limit residue formulas -/

/-- **Simple-pole punctured-limit residue formula**: if `g` is analytic on a punctured neighborhood
of `s₀` and `(s - s₀) * g s → L` as `s → s₀` (`s ≠ s₀`), then `residue g s₀ = L`. -/
theorem residue_eq_of_tendsto_mul_sub {g : ℂ → ℂ} {s₀ L : ℂ}
    (hAn : ∀ᶠ s in 𝓝[≠] s₀, AnalyticAt ℂ g s)
    (hlim : Tendsto (fun s ↦ (s - s₀) * g s) (𝓝[≠] s₀) (𝓝 L)) :
    TauCeti.Contour.residue g s₀ = L :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul
      (hAn.mono fun _ hs ↦ hs.differentiableAt) hlim) hlim

private lemma analyticAt_iteratedDeriv {φ : ℂ → ℂ} {s₀ : ℂ} (hφ : AnalyticAt ℂ φ s₀) :
    ∀ k : ℕ, AnalyticAt ℂ (iteratedDeriv k φ) s₀
  | 0 => by simpa using hφ
  | k + 1 => by rw [iteratedDeriv_succ]; exact (analyticAt_iteratedDeriv hφ k).deriv

private lemma eventuallyEq_nhdsNE_iteratedDeriv {h φ : ℂ → ℂ} {s₀ : ℂ}
    (heq : h =ᶠ[𝓝[≠] s₀] φ) (k : ℕ) :
    iteratedDeriv k h =ᶠ[𝓝[≠] s₀] iteratedDeriv k φ := by
  have h1 : ∀ᶠ z in 𝓝 s₀, z ∈ ({s₀} : Set ℂ)ᶜ → h z = φ z := eventually_nhdsWithin_iff.mp heq
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1.eventually_nhds,
    self_mem_nhdsWithin] with z hz hne
  have hloc : h =ᶠ[𝓝 z] φ := by
    filter_upwards [hz, isOpen_ne.mem_nhds hne] with w hw hw_ne using hw hw_ne
  exact hloc.iteratedDeriv_eq k

/-- **Higher-order pole residue from an analytic local presentation**: if `1 ≤ m`, `φ` is analytic
at `s₀`, and `(s - s₀) ^ m * g s = φ s` on a punctured neighborhood of `s₀`, then
`residue g s₀ = ((m - 1)! : ℂ)⁻¹ * iteratedDeriv (m - 1) φ s₀`. -/
theorem residue_eq_of_pow_mul_eventuallyEq_analyticAt {g φ : ℂ → ℂ} {s₀ : ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hφ : AnalyticAt ℂ φ s₀)
    (heq : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) ^ m * g s = φ s) :
    TauCeti.Contour.residue g s₀ =
      ((m - 1).factorial : ℂ)⁻¹ * iteratedDeriv (m - 1) φ s₀ := by
  have hfg : g =ᶠ[𝓝[≠] s₀] fun s ↦ (s - s₀) ^ (-(m : ℤ)) • φ s := by
    filter_upwards [heq, self_mem_nhdsWithin] with s hs hne
    rw [smul_eq_mul, zpow_neg, zpow_natCast, ← hs,
      inv_mul_cancel_left₀ (pow_ne_zero m (sub_ne_zero.mpr hne))]
  have hres := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -(m : ℤ))
    (by omega) hφ hfg
  have hidx : (-1 - -(m : ℤ)).toNat = m - 1 := by omega
  simpa only [hidx, smul_eq_mul] using hres

/-- Successor-exponent specialization of `residue_eq_of_pow_mul_eventuallyEq_analyticAt`: if `φ` is
analytic at `s₀` and `(s - s₀) ^ (n + 1) * g s = φ s` near `s₀` (`s ≠ s₀`), then
`residue g s₀ = (n! : ℂ)⁻¹ * iteratedDeriv n φ s₀`. -/
theorem residue_eq_of_pow_succ_mul_eventuallyEq_analyticAt {g φ : ℂ → ℂ} {s₀ : ℂ} (n : ℕ)
    (hφ : AnalyticAt ℂ φ s₀)
    (heq : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) ^ (n + 1) * g s = φ s) :
    TauCeti.Contour.residue g s₀ = (n.factorial : ℂ)⁻¹ * iteratedDeriv n φ s₀ := by
  simpa using residue_eq_of_pow_mul_eventuallyEq_analyticAt (Nat.succ_le_succ (Nat.zero_le n))
    hφ heq

/-- **Higher-order pole iterated-derivative punctured limit**: if `1 ≤ m`, `φ` is analytic at `s₀`,
and `(s - s₀) ^ m * g s = φ s` on a punctured neighborhood of `s₀`, then
`((m - 1)! : ℂ)⁻¹ * d^{m-1}/ds^{m-1} ((s - s₀) ^ m * g s)` converges as `s → s₀` (`s ≠ s₀`) to
`residue g s₀`. -/
theorem tendsto_iteratedDeriv_pow_mul_residue {g φ : ℂ → ℂ} {s₀ : ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hφ : AnalyticAt ℂ φ s₀)
    (heq : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) ^ m * g s = φ s) :
    Tendsto
      (fun s ↦ ((m - 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (m - 1) (fun w ↦ (w - s₀) ^ m * g w) s)
      (𝓝[≠] s₀) (𝓝 (TauCeti.Contour.residue g s₀)) := by
  rw [residue_eq_of_pow_mul_eventuallyEq_analyticAt hm hφ heq]
  exact (((analyticAt_iteratedDeriv hφ (m - 1)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).const_mul (((m - 1).factorial : ℂ)⁻¹)).congr'
    ((eventuallyEq_nhdsNE_iteratedDeriv heq (m - 1)).symm.mono fun _ hs ↦ by rw [hs])

/-- **Higher-order pole iterated-derivative punctured limit from `MeromorphicAt`**: if `1 ≤ m`, `g`
is meromorphic at `s₀`, and `-(m : ℤ) ≤ meromorphicOrderAt g s₀`, then
`((m - 1)! : ℂ)⁻¹ * d^{m-1}/ds^{m-1} ((s - s₀) ^ m * g s)` converges as `s → s₀` (`s ≠ s₀`) to
`residue g s₀`. -/
theorem tendsto_iteratedDeriv_pow_mul_residue_of_meromorphicAt {g : ℂ → ℂ} {s₀ : ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hg : MeromorphicAt g s₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g s₀) :
    Tendsto
      (fun s ↦ ((m - 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (m - 1) (fun w ↦ (w - s₀) ^ m * g w) s)
      (𝓝[≠] s₀) (𝓝 (TauCeti.Contour.residue g s₀)) := by
  obtain ⟨φ, hφ, hfg⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hg hord
  refine tendsto_iteratedDeriv_pow_mul_residue hm hφ ?_
  filter_upwards [hfg, self_mem_nhdsWithin] with s hs hne
  rw [hs, smul_eq_mul, zpow_neg, zpow_natCast,
    mul_inv_cancel_left₀ (pow_ne_zero m (sub_ne_zero.mpr hne))]

/-- **Converse higher-order pole punctured-limit residue formula**: if `1 ≤ m`, `g` is meromorphic
at `s₀` with `-(m : ℤ) ≤ meromorphicOrderAt g s₀`, and
`((m - 1)! : ℂ)⁻¹ * d^{m-1}/ds^{m-1} ((s - s₀) ^ m * g s) → L` on `𝓝[≠] s₀`, then
`residue g s₀ = L`. -/
theorem residue_eq_of_tendsto_iteratedDeriv_pow_mul {g : ℂ → ℂ} {s₀ L : ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hg : MeromorphicAt g s₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g s₀)
    (hlim : Tendsto
      (fun s ↦ ((m - 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (m - 1) (fun w ↦ (w - s₀) ^ m * g w) s)
      (𝓝[≠] s₀) (𝓝 L)) :
    TauCeti.Contour.residue g s₀ = L :=
  tendsto_nhds_unique (tendsto_iteratedDeriv_pow_mul_residue_of_meromorphicAt hm hg hord) hlim

/-- Explicit `limUnder` form of the higher-order pole residue formula matching
`\frac{1}{(m-1)!} \lim_{s \to s₀} \frac{\mathrm{d}^{m-1}}{\mathrm{d}s^{m-1}} ((s - s₀)^m g(s))` in
`main.tex` (lines 303–306, 662, 963–996, 1288). -/
theorem residue_eq_limUnder_iteratedDeriv_pow_mul {g : ℂ → ℂ} {s₀ : ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hg : MeromorphicAt g s₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g s₀) :
    TauCeti.Contour.residue g s₀ =
      ((m - 1).factorial : ℂ)⁻¹ *
        limUnder (𝓝[≠] s₀) (fun s ↦ iteratedDeriv (m - 1) (fun w ↦ (w - s₀) ^ m * g w) s) := by
  obtain ⟨φ, hφ, hfg⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hg hord
  have heq : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) ^ m * g s = φ s := by
    filter_upwards [hfg, self_mem_nhdsWithin] with s hs hne
    rw [hs, smul_eq_mul, zpow_neg, zpow_natCast,
      mul_inv_cancel_left₀ (pow_ne_zero m (sub_ne_zero.mpr hne))]
  have hlim : Tendsto (fun s ↦ iteratedDeriv (m - 1) (fun w ↦ (w - s₀) ^ m * g w) s)
      (𝓝[≠] s₀) (𝓝 (iteratedDeriv (m - 1) φ s₀)) :=
    ((analyticAt_iteratedDeriv hφ (m - 1)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' (eventuallyEq_nhdsNE_iteratedDeriv heq (m - 1)).symm
  rw [residue_eq_of_pow_mul_eventuallyEq_analyticAt hm hφ heq, hlim.limUnder_eq]

/-! ### Affine reflection symmetries for residues and vertical integrals -/

/-- **Affine reflection residue identity**: under the holomorphic involution `s ↦ -s - b` (whose
derivative is `-1`), `residue (fun s ↦ g (-s - b)) s₀ = -residue g (-s₀ - b)` unconditionally. -/
theorem residue_comp_neg_sub (g : ℂ → ℂ) (b s₀ : ℂ) :
    TauCeti.Contour.residue (fun s ↦ g (-s - b)) s₀ = -TauCeti.Contour.residue g (-s₀ - b) := by
  have hφ : AnalyticAt ℂ (fun s : ℂ ↦ -s - b) s₀ := (analyticAt_id.neg).sub analyticAt_const
  have hderiv : ∀ s : ℂ, deriv (fun w : ℂ ↦ -w - b) s = -1 := fun s ↦
    ((hasDerivAt_id s).neg.sub_const b).deriv
  have h := TauCeti.Contour.residue_comp_mul_deriv (f := g) hφ
    (by rw [hderiv s₀]; exact neg_ne_zero.mpr one_ne_zero)
  have hmul : (fun z : ℂ ↦ g (-z - b) * deriv (fun w : ℂ ↦ -w - b) z) =
      fun z : ℂ ↦ (-1 : ℂ) * g (-z - b) := by ext z; rw [hderiv z]; ring
  rw [hmul, TauCeti.Contour.residue_const_mul] at h
  linear_combination -h

/-- Negation specialization (`b = 0`) of `residue_comp_neg_sub`:
`residue (fun s ↦ g (-s)) s₀ = -residue g (-s₀)`. -/
theorem residue_comp_neg (g : ℂ → ℂ) (s₀ : ℂ) :
    TauCeti.Contour.residue (fun s ↦ g (-s)) s₀ = -TauCeti.Contour.residue g (-s₀) := by
  simpa using residue_comp_neg_sub g 0 s₀

/-- Functional-equation residue pairing identity: if `f s = a * g (-s - b)` on a punctured
neighborhood of `s₀`, then `residue f s₀ = -a * residue g (-s₀ - b)`. -/
theorem residue_eq_of_eventuallyEq_const_mul_comp_neg_sub {f g : ℂ → ℂ} {a b s₀ : ℂ}
    (heq : ∀ᶠ s in 𝓝[≠] s₀, f s = a * g (-s - b)) :
    TauCeti.Contour.residue f s₀ = -a * TauCeti.Contour.residue g (-s₀ - b) := by
  rw [TauCeti.Contour.residue_congr_nhdsNE heq, TauCeti.Contour.residue_const_mul,
    residue_comp_neg_sub]
  ring

/-- **Vertical integral reflection identity**: substituting `t = -u` along the vertical line
`Re s = α` rewrites `∫ t : ℝ, g (α + t I)` as `∫ u : ℝ, g (-((-α - b) + u I) - b)` (matching
`s = -t - 2k` in `main.tex`, lines 941–944). -/
theorem integral_vertical_neg_sub {g : ℂ → ℂ} (α : ℝ) (b : ℝ) :
    ∫ t : ℝ, g ((α : ℂ) + (t : ℂ) * Complex.I) =
      ∫ u : ℝ, g (-(((-α - b : ℝ) : ℂ) + (u : ℂ) * Complex.I) - (b : ℂ)) := by
  rw [← MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦ g ((α : ℂ) + (t : ℂ) * Complex.I))]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; congr 1; simp only [Complex.ofReal_neg, Complex.ofReal_sub]; ring

/-- Negation specialization (`b = 0`) of `integral_vertical_neg_sub`. -/
theorem integral_vertical_neg {g : ℂ → ℂ} (α : ℝ) :
    ∫ t : ℝ, g ((α : ℂ) + (t : ℂ) * Complex.I) =
      ∫ u : ℝ, g (-(((-α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
  simpa using integral_vertical_neg_sub (g := g) α 0

/-- Vertical functional-equation reflection formula (`\eqref{left vertical}`, lines 945–947): if
`f s = a * h (-s - b)` along the vertical line `Re s = α`, then
`∫ t : ℝ, f (α + t I) = a * ∫ u : ℝ, h ((-α - b) + u I)`. -/
theorem integral_vertical_of_eq_on_re {f h : ℂ → ℂ} {α b : ℝ} {a : ℂ}
    (heq : ∀ s : ℂ, s.re = α → f s = a * h (-s - (b : ℂ))) :
    ∫ t : ℝ, f ((α : ℂ) + (t : ℂ) * Complex.I) =
      a * ∫ u : ℝ, h (((-α - b : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
  rw [integral_vertical_neg_sub α b, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hre : (-(((-α - b : ℝ) : ℂ) + (u : ℂ) * Complex.I) - (b : ℂ)).re = α := by simp
  rw [heq _ hre]; congr 2; simp only [Complex.ofReal_neg, Complex.ofReal_sub]; ring

end Papers.arxiv_2407_03660

end
