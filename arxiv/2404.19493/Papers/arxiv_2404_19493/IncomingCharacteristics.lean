module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.MetricEstimates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Incoming Null Characteristics and Regularity

Constructs the global incoming radial null characteristic flow `incomingChar h u₁ r₁ u` solving
`dχ/du = -(1/2) metricQ h u χ` with `χ(u₁) = r₁`, together with lower bounds, flow identity,
joint continuity, and exact `r₁`- and `u₁`-partial derivatives, in `Papers.«arxiv-2404.19493»`.

## Main declarations

- `charVecField`, `charVecFieldDeriv`, `extIciC1`, `charSensitivity`
- `incomingChar`, `incomingChar_self`, `hasDerivAt_incomingChar`, `incomingChar_nonneg`,
  `incomingChar_lower_bound`, `one_add_add_incomingChar_ge`, `incomingChar_flow`,
  `continuous_incomingChar`, `hasDerivAt_incomingChar_r1`, `hasDerivAt_incomingChar_u1`.

## Source correspondence

Formalizes the incoming characteristic construction and estimates in Section 2 (lines 432–445)
of Chuxiao Liu and Xiao Zhang, *Spherically symmetric Einstein-scalar-field equations for slowly
particle-like decaying null infinity*, `sesf-lz241221-final.tex`
(`arXiv:2404.19493v1`, `CC0 1.0`), under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Incoming null characteristics -/

/-- Joint continuity of `metricQ h` on `[0, ∞) × [0, ∞)` for `h ∈ X`. -/
theorem continuousOn_metricQ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) :
    ContinuousOn (uncurry (metricQ h)) (Ici 0 ×ˢ Ici 0) := by
  refine (continuousOn_unit_param_integral (fun p t ↦ metricG h p.1 (t * p.2))
    ((continuousOn_metricG hε₀ hε₁ hh).comp continuousOn_scale_prod
      fun _ hq ↦ ⟨hq.1.1, mul_nonneg hq.2.1 hq.1.2⟩)).congr fun p hp ↦ ?_
  dsimp only [uncurry]; rw [metricQ_def]; rcases eq_or_lt_of_le hp.2 with h0 | hr_pos
  · simp [← h0]
  · exact radialAvg_eq_integral_unit hr_pos
      ((contDiffOn_metricG_Ici hε₀ hε₁ hh hp.1).continuousOn.mono Icc_subset_Ici_self)

/-- Clamped incoming characteristic vector field `-(metricQ h (max u 0) (max y 0) / 2)`. -/
noncomputable def charVecField (h : ℝ → ℝ → ℝ) (u y : ℝ) : ℝ :=
  -(metricQ h (max u 0) (max y 0) / 2)

/-- Defining equation for `charVecField`. -/
theorem charVecField_def (h : ℝ → ℝ → ℝ) (u y : ℝ) :
    charVecField h u y = -(metricQ h (max u 0) (max y 0) / 2) := by rw [charVecField]

/-- Spatial derivative of `charVecField h` on `[0, ∞) × [0, ∞)` clamped to `ℝ × ℝ`. -/
noncomputable def charVecFieldDeriv (h : ℝ → ℝ → ℝ) (u y : ℝ) : ℝ :=
  -(derivWithin (metricQ h (max u 0)) (Ici 0) (max y 0) / 2)

/-- Defining equation for `charVecFieldDeriv`. -/
theorem charVecFieldDeriv_def (h : ℝ → ℝ → ℝ) (u y : ℝ) :
    charVecFieldDeriv h u y = -(derivWithin (metricQ h (max u 0)) (Ici 0) (max y 0) / 2) := by
  rw [charVecFieldDeriv]

private noncomputable def charLipNNReal (ε : ℝ) (h : ℝ → ℝ → ℝ) : ℝ≥0 :=
  ⟨|estC1 ε| * xNorm ε h ^ 2 / 2 + 1, by positivity⟩

/-- Continuity of the quadrant clamping map `(u, r) ↦ (max u 0, max r 0)`. -/
theorem continuous_clamp : Continuous (fun p : ℝ × ℝ ↦ (max p.1 0, max p.2 0)) :=
  (continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const)

/-- Joint continuity of `charVecField h` on `ℝ × ℝ` for `h ∈ X`. -/
theorem continuous_charVecField {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) : Continuous (uncurry (charVecField h)) :=
  ((ContinuousOn.comp_continuous (continuousOn_metricQ hε₀ hε₁ hh) continuous_clamp
    fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩).div_const 2).neg

/-- Joint continuity of `charVecField h` on `ℝ × ℝ` for `h ∈ X`. -/
theorem continuous_charVecFieldDeriv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) : Continuous (uncurry (charVecFieldDeriv h)) :=
  ((ContinuousOn.comp_continuous (continuousOn_derivWithin_metricQ hε₀ hε₁ hh) continuous_clamp
    fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩).div_const 2).neg

private lemma norm_charVecField_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u y : ℝ) : ‖charVecField h u y‖ ≤ (1 / 2 : ℝ≥0) := by
  have hv := le_max_right u 0; have hz := le_max_right y 0
  have hq0 := (estK_pos ε (xNorm ε h)).le.trans (metricQ_ge_estK hε₀ hε₁ hh hv hz)
  have hq1 := (metricQ_le_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hv)
    hz).trans (metricG_le_one h (max u 0) hz)
  rw [charVecField, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  change metricQ h (max u 0) (max y 0) / 2 ≤ 1 / 2; linarith

/-- Global `C¹` affine extension of a function on `[0, ∞)` across `0`. -/
noncomputable def extIciC1 (f : ℝ → ℝ) (d0 y : ℝ) : ℝ :=
  if 0 ≤ y then f y else f 0 + y * d0

/-- Defining equation for `extIciC1`. -/
theorem extIciC1_def (f : ℝ → ℝ) (d0 y : ℝ) :
    extIciC1 f d0 y = if 0 ≤ y then f y else f 0 + y * d0 := by rw [extIciC1]

/-- Two-sided differentiability of the `C¹` boundary extension `extIciC1`. -/
theorem hasDerivAt_extIciC1 {f f' : ℝ → ℝ}
    (hf : ∀ r ≥ 0, HasDerivWithinAt f (f' r) (Ici 0) r) (y : ℝ) :
    HasDerivAt (extIciC1 f (f' 0)) (f' (max y 0)) y := by
  have hIci : ∀ z ∈ Ici (0 : ℝ), HasDerivWithinAt (extIciC1 f (f' 0)) (f' (max z 0)) (Ici 0) z :=
    fun z hz ↦ (max_eq_left hz).symm ▸ (hf z hz).congr_of_mem
      (fun w (hw : 0 ≤ w) ↦ by simp [extIciC1, hw]) hz
  have hIic : ∀ z ∈ Iic (0 : ℝ), HasDerivWithinAt (extIciC1 f (f' 0)) (f' (max z 0)) (Iic 0) z :=
    fun z hz ↦ (max_eq_right hz).symm ▸
      ((hasDerivAt_id z |>.mul_const (f' 0) |>.const_add (f 0)).congr_deriv
        (by simp)).hasDerivWithinAt.congr_of_mem (fun w (hw : w ≤ 0) ↦ by
          rcases eq_or_lt_of_le hw with rfl | h
          · simp [extIciC1]
          · simp [extIciC1, h.not_ge]) hz
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · exact (hIic y hy.le).hasDerivAt (Iic_mem_nhds hy)
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact (hIic 0 le_rfl).union (hIci 0 le_rfl)
  · exact (hIci y hy.le).hasDerivAt (Ici_mem_nhds hy)

private lemma hasDerivAt_charVecField {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u y : ℝ) :
    HasDerivAt (charVecField h u) (charVecFieldDeriv h u y) y := by
  have hv := le_max_right u 0
  have hq_c1 : ContDiffOn ℝ 1 (metricQ h (max u 0)) (Ici 0) :=
    metricQ_eq_radialAvg h (max u 0) ▸
      contDiffOn_radialAvg_Ici (contDiffOn_metricG_Ici hε₀ hε₁ hh hv)
  have hd0 : -(derivWithin (metricQ h (max u 0)) (Ici 0) 0 / 2) = 0 := by
    rw [derivWithin_metricQ_eq_divRadius hε₀ hε₁ hh hv le_rfl, divRadius_zero]; ring
  refine (hasDerivAt_extIciC1 (f := fun r ↦ -(metricQ h (max u 0) r / 2))
    (f' := fun r ↦ -(derivWithin (metricQ h (max u 0)) (Ici 0) r / 2))
    (fun r hr ↦ ((hq_c1.differentiableOn one_ne_zero r hr).hasDerivWithinAt.div_const 2).neg) y
    ).congr_of_eventuallyEq <| Eventually.of_forall fun w ↦ by
    by_cases hw : 0 ≤ w
    · simp [charVecField, extIciC1, hw]
    · simp [charVecField, extIciC1, hw, hd0, max_eq_right (le_of_not_ge hw)]

private lemma abs_charVecFieldDeriv_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u y : ℝ) :
    |charVecFieldDeriv h u y| ≤ estC1 ε * xNorm ε h ^ 2 / 2 := by
  have hv := le_max_right u 0; have hz := le_max_right y 0
  rw [charVecFieldDeriv, abs_neg, derivWithin_metricQ_eq_divRadius hε₀ hε₁ hh hv hz]
  rcases eq_or_lt_of_le hz with h0 | hz_pos
  · rw [← h0, divRadius_zero, zero_div, abs_zero]; have := (estC1_pos hε₀ hε₁).le; positivity
  · rw [divRadius_of_ne_zero hz_pos.ne']
    have hnn := sub_nonneg.mpr (metricQ_le_metricG
      (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hv) hz)
    rw [abs_of_nonneg (by positivity)]
    have hle' : metricG h (max u 0) (max y 0) - metricQ h (max u 0) (max y 0) ≤
        estC1 ε * xNorm ε h ^ 2 * max y 0 := (metricG_sub_metricQ_le hε₀ hε₁ hh hv hz).trans
      (div_le_self (by have := (estC1_pos hε₀ hε₁).le; positivity)
        (Real.one_le_rpow (by linarith) (by positivity)))
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle' hz_pos.le)
      zero_le_two).trans_eq (by field_simp [hz_pos.ne'])

private lemma lipschitzWith_charVecField {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u : ℝ) :
    LipschitzWith (charLipNNReal ε h) (charVecField h u) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun y ↦ (hasDerivAt_charVecField hε₀ hε₁ hh u y).differentiableAt) fun y ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    (hasDerivAt_charVecField hε₀ hε₁ hh u y).deriv]
  change |charVecFieldDeriv h u y| ≤ |estC1 ε| * xNorm ε h ^ 2 / 2 + 1
  nlinarith [abs_charVecFieldDeriv_le hε₀ hε₁ hh u y, le_abs_self (estC1 ε),
    sq_nonneg (xNorm ε h)]

/-- Incoming null characteristic `χ(u; u₁, r₁)` solving `dχ/du = -(1/2) metricQ h u χ`
with terminal condition `χ(u₁) = r₁`. -/
noncomputable def incomingChar (h : ℝ → ℝ → ℝ) (u₁ r₁ u : ℝ) : ℝ :=
  @dite _ (∃ α : ℝ → ℝ, α u₁ = r₁ ∧
      ∀ s : ℝ, HasDerivAt α (-(metricQ h (max s 0) (max (α s) 0) / 2)) s)
    (Classical.propDecidable _) (fun hex ↦ Classical.choose hex u) (fun _ ↦ r₁)

/-- Defining equation for `incomingChar`. -/
theorem incomingChar_def (h : ℝ → ℝ → ℝ) (u₁ r₁ u : ℝ) :
    incomingChar h u₁ r₁ u =
      @dite _ (∃ α : ℝ → ℝ, α u₁ = r₁ ∧
          ∀ s : ℝ, HasDerivAt α (-(metricQ h (max s 0) (max (α s) 0) / 2)) s)
        (Classical.propDecidable _) (fun hex ↦ Classical.choose hex u) (fun _ ↦ r₁) := by
  rw [incomingChar]

/-- Terminal condition `incomingChar h u₁ r₁ u₁ = r₁`. -/
@[simp] theorem incomingChar_self (h : ℝ → ℝ → ℝ) (u₁ r₁ : ℝ) :
    incomingChar h u₁ r₁ u₁ = r₁ := by
  rw [incomingChar_def]; split_ifs with hex
  · exact (Classical.choose_spec hex).1
  · rfl

private lemma exists_global_char_ode {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u₁ r₁ : ℝ) :
    ∃ α : ℝ → ℝ, α u₁ = r₁ ∧ ∀ s : ℝ, HasDerivAt α (charVecField h s (α s)) s := by
  let R : ℕ → ℝ := fun n ↦ |u₁| + n + 1
  have hu₁_mem (n : ℕ) : u₁ ∈ Ioo (-(R n)) (R n) := by
    dsimp [R]; constructor <;>
      linarith [neg_abs_le u₁, le_abs_self u₁, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hloc : ∀ n : ℕ, ∃ α : ℝ → ℝ, α u₁ = r₁ ∧ ∀ t ∈ Icc (-(R n)) (R n),
      HasDerivWithinAt α (charVecField h t (α t)) (Icc (-(R n)) (R n)) t := fun n ↦
    (IsPicardLindelof.mk
      (t₀ := (⟨u₁, Ioo_subset_Icc_self (hu₁_mem n)⟩ : Icc (-(R n)) (R n)))
      (a := ⟨R n, by dsimp [R]; positivity⟩) (r := 0) (L := 1 / 2) (K := charLipNNReal ε h)
      (fun t _ ↦ (lipschitzWith_charVecField hε₀ hε₁ hh t).lipschitzOnWith)
      (fun x _ ↦ ((continuous_charVecField hε₀ hε₁ hh).comp
        (continuous_id.prodMk (continuous_const (y := x)))).continuousOn)
      (fun t _ x _ ↦ norm_charVecField_le hε₀ hε₁ hh t x)
      (by simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
          have hm := mem_Ioo.mp (hu₁_mem n)
          have := max_le (by linarith [hm.1] : R n - u₁ ≤ 2 * R n)
            (by linarith [hm.2] : u₁ - -R n ≤ 2 * R n)
          change (1 / 2 : ℝ) * max (R n - u₁) (u₁ - -R n) ≤ R n - 0; linarith)
      ).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα_init hα_deriv using hloc
  have hα_at (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-(R n)) (R n)) :
      HasDerivAt (α n) (charVecField h t (α n t)) t :=
    (hα_deriv n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hagree {n m : ℕ} (hnm : n ≤ m) : EqOn (α n) (α m) (Ioo (-(R n)) (R n)) :=
    ODE_solution_unique_of_mem_Ioo (s := fun _ ↦ univ)
      (fun t _ ↦ (lipschitzWith_charVecField hε₀ hε₁ hh t).lipschitzOnWith) (hu₁_mem n)
      (fun t ht ↦ ⟨hα_at n ht, trivial⟩) (fun t ht ↦ ⟨hα_at m (by
        have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
        dsimp [R] at ht ⊢; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩), trivial⟩)
      ((hα_init n).trans (hα_init m).symm)
  refine ⟨fun s ↦ α (Nat.ceil |s|) s,
    by rw [← hα_init 0]; exact (hagree (Nat.zero_le _) (hu₁_mem 0)).symm, fun s ↦ ?_⟩
  let M : ℕ := Nat.ceil (|s| + 1)
  have hsM : s ∈ Ioo (-(R M)) (R M) := by
    have := Nat.le_ceil (|s| + 1); dsimp [R]
    constructor <;> linarith [neg_abs_le s, le_abs_self s, abs_nonneg u₁]
  have hev : (fun t ↦ α (Nat.ceil |t|) t) =ᶠ[𝓝 s] α M :=
    eventually_of_mem (Ioo_mem_nhds (by linarith : s - 1 / 2 < s) (by linarith : s < s + 1 / 2))
      fun t ht ↦ hagree (Nat.ceil_mono (abs_lt.mpr
        ⟨by linarith [ht.1, neg_abs_le s], by linarith [ht.2, le_abs_self s]⟩).le) (by
          have := Nat.le_ceil |t|; dsimp [R]
          constructor <;> linarith [neg_abs_le t, le_abs_self t, abs_nonneg u₁])
  rw [hev.self_of_nhds]; exact (hα_at M hsM).congr_of_eventuallyEq hev

/-- Global characteristic ODE satisfied by `incomingChar h u₁ r₁` on `ℝ`. -/
theorem hasDerivAt_incomingChar_global {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u₁ r₁ s : ℝ) :
    HasDerivAt (incomingChar h u₁ r₁) (charVecField h s (incomingChar h u₁ r₁ s)) s := by
  have hex : ∃ α : ℝ → ℝ, α u₁ = r₁ ∧
      ∀ s : ℝ, HasDerivAt α (-(metricQ h (max s 0) (max (α s) 0) / 2)) s :=
    exists_global_char_ode hε₀ hε₁ hh u₁ r₁
  have hfn : incomingChar h u₁ r₁ = Classical.choose hex := by
    ext t; rw [incomingChar_def]; exact dite_eq_left hex
  rw [hfn]; exact (Classical.choose_spec hex).2 s

private lemma incomingChar_unique_global {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u₁ r₁ : ℝ} {α : ℝ → ℝ}
    (hinit : α u₁ = r₁) (hderiv : ∀ s : ℝ, HasDerivAt α (charVecField h s (α s)) s) :
    α = incomingChar h u₁ r₁ :=
  ODE_solution_unique_univ (s := fun _ ↦ univ)
    (fun t ↦ (lipschitzWith_charVecField hε₀ hε₁ hh t).lipschitzOnWith)
    (fun t ↦ ⟨hderiv t, trivial⟩) (fun t ↦ ⟨hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₁ t,
      trivial⟩) (hinit.trans (incomingChar_self h u₁ r₁).symm)

/-- Semigroup flow property of incoming characteristics `incomingChar`. -/
theorem incomingChar_flow {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u₁ r₁ s u : ℝ) :
    incomingChar h s (incomingChar h u₁ r₁ s) u = incomingChar h u₁ r₁ u :=
  (congrFun (incomingChar_unique_global hε₀ hε₁ hh rfl
    (hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₁)) u).symm

/-- Lower bound `r₁ + (k / 2) * (u₁ - u) ≤ incomingChar h u₁ r₁ u` for `0 ≤ u ≤ u₁`, `0 ≤ r₁`. -/
theorem incomingChar_lower_bound {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hx : xNorm ε h ≤ x)
    {u₁ r₁ u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) :
    r₁ + (estK ε x / 2) * (u₁ - u) ≤ incomingChar h u₁ r₁ u := by
  have _ := hu; have _ := hr₁
  let f : ℝ → ℝ := fun s ↦ incomingChar h u₁ r₁ s + (estK ε x / 2) * s
  have hdf (s : ℝ) : HasDerivAt f (charVecField h s (incomingChar h u₁ r₁ s) + estK ε x / 2) s :=
    (hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₁ s).add
      ((hasDerivAt_id s).const_mul (estK ε x / 2) |>.congr_deriv (mul_one _))
  have hanti : Antitone f :=
    antitone_of_deriv_nonpos (fun s ↦ (hdf s).differentiableAt) fun s ↦ by
      rw [(hdf s).deriv, charVecField]
      have hq := (estK_le_estK hε₀ (xNorm_nonneg ε h) hx).trans
        (metricQ_ge_estK hε₀ hε₁ hh (le_max_right s 0) (le_max_right (incomingChar h u₁ r₁ s) 0))
      linarith
  have hle := hanti hu₁; dsimp [f] at hle; rw [incomingChar_self] at hle; linarith

/-- Nonnegativity `0 ≤ incomingChar h u₁ r₁ u` for `0 ≤ u ≤ u₁` and `0 ≤ r₁`. -/
theorem incomingChar_nonneg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h)
    {u₁ r₁ u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) :
    0 ≤ incomingChar h u₁ r₁ u := by
  have hlb := incomingChar_lower_bound hε₀ hε₁ hh le_rfl hu hu₁ hr₁
  have hk : 0 ≤ (estK ε (xNorm ε h) / 2) * (u₁ - u) :=
    mul_nonneg (by have := (estK_pos ε (xNorm ε h)).le; positivity) (sub_nonneg.mpr hu₁)
  linarith

/-- ODE satisfied by `incomingChar` on `[0, u₁]` when `r₁ ≥ 0`. -/
theorem hasDerivAt_incomingChar {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h)
    {u₁ r₁ u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) :
    HasDerivAt (incomingChar h u₁ r₁) (-(metricQ h u (incomingChar h u₁ r₁ u) / 2)) u := by
  have hd := hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₁ u
  rwa [charVecField, max_eq_left hu,
    max_eq_left (incomingChar_nonneg hε₀ hε₁ hh hu hu₁ hr₁)] at hd

/-- Weight comparison `(k / 2) * (1 + u₁ + r₁) ≤ 1 + u + incomingChar h u₁ r₁ u`
for `0 ≤ u ≤ u₁` and `0 ≤ r₁`. -/
theorem one_add_add_incomingChar_ge {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hx : xNorm ε h ≤ x)
    {u₁ r₁ u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) :
    (estK ε x / 2) * (1 + u₁ + r₁) ≤ 1 + u + incomingChar h u₁ r₁ u := by
  nlinarith [incomingChar_lower_bound hε₀ hε₁ hh hx hu hu₁ hr₁, (estK_pos ε x).le,
    estK_le_one hε₀ x]

/-- Lipschitz bound `|χ(u) - χ(v)| ≤ |u - v| / 2` along incoming characteristics. -/
theorem abs_incomingChar_sub_u_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u₁ r₁ u v : ℝ) :
    |incomingChar h u₁ r₁ u - incomingChar h u₁ r₁ v| ≤ (1 / 2) * |u - v| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := incomingChar h u₁ r₁) (f' := fun s ↦ charVecField h s (incomingChar h u₁ r₁ s))
    (C := (1 / 2 : ℝ))
    (fun s _ ↦ (hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₁ s).hasDerivWithinAt)
    (fun s _ ↦ norm_charVecField_le hε₀ hε₁ hh s (incomingChar h u₁ r₁ s))
    (mem_univ v) (mem_univ u)

/-- Exponential separation bound for incoming characteristics in `r₁`. -/
theorem abs_incomingChar_sub_r_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u₁ r₁ r₂ u : ℝ) :
    |incomingChar h u₁ r₁ u - incomingChar h u₁ r₂ u| ≤
      |r₁ - r₂| * Real.exp ((|estC1 ε| * xNorm ε h ^ 2 / 2 + 1) * |u - u₁|) := by
  rcases le_total u₁ u with hle | hge
  · have hd := dist_le_of_trajectories_ODE (fun t ↦ lipschitzWith_charVecField hε₀ hε₁ hh t)
      (fun t _ ↦ (hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₁
        t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₁ t).hasDerivWithinAt)
      (fun t _ ↦ (hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₂
        t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₂ t).hasDerivWithinAt)
      (by simp [Real.dist_eq] : dist (incomingChar h u₁ r₁ u₁) (incomingChar h u₁ r₂ u₁) ≤
        |r₁ - r₂|) u ⟨hle, le_rfl⟩
    have hcoe : (charLipNNReal ε h : ℝ) = |estC1 ε| * xNorm ε h ^ 2 / 2 + 1 := rfl
    rw [Real.dist_eq, hcoe, ← abs_of_nonneg (sub_nonneg.mpr hle)] at hd
    exact hd
  · let α : ℝ → ℝ := fun τ ↦ incomingChar h u₁ r₁ (u₁ - τ)
    let β : ℝ → ℝ := fun τ ↦ incomingChar h u₁ r₂ (u₁ - τ)
    have hα (τ : ℝ) : HasDerivAt α (-charVecField h (u₁ - τ) (α τ)) τ :=
      ((hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₁ (u₁ - τ)).comp τ
        ((hasDerivAt_const τ u₁).sub (hasDerivAt_id τ))).congr_deriv (by ring)
    have hβ (τ : ℝ) : HasDerivAt β (-charVecField h (u₁ - τ) (β τ)) τ :=
      ((hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r₂ (u₁ - τ)).comp τ
        ((hasDerivAt_const τ u₁).sub (hasDerivAt_id τ))).congr_deriv (by ring)
    have hT := sub_nonneg.mpr hge
    have hd := dist_le_of_trajectories_ODE
      (fun τ ↦ (lipschitzWith_charVecField hε₀ hε₁ hh (u₁ - τ)).neg)
      (fun τ _ ↦ (hα τ).continuousAt.continuousWithinAt) (fun τ _ ↦ (hα τ).hasDerivWithinAt)
      (fun τ _ ↦ (hβ τ).continuousAt.continuousWithinAt) (fun τ _ ↦ (hβ τ).hasDerivWithinAt)
      (by simp [α, β, Real.dist_eq] : dist (α 0) (β 0) ≤ |r₁ - r₂|) (u₁ - u) ⟨hT, le_rfl⟩
    have heq1 : α (u₁ - u) = incomingChar h u₁ r₁ u := by dsimp [α]; ring_nf
    have heq2 : β (u₁ - u) = incomingChar h u₁ r₂ u := by dsimp [β]; ring_nf
    rwa [heq1, heq2, Real.dist_eq, sub_zero, ← abs_of_nonneg hT, abs_sub_comm u₁ u] at hd

/-- Joint continuity of `(u₁, r₁, u) ↦ incomingChar h u₁ r₁ u` on `ℝ³`. -/
theorem continuous_incomingChar {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ incomingChar h p.1 p.2.1 p.2.2) := by
  rw [Metric.continuous_iff]; intro ⟨u₁, r₁, u⟩ η hη
  let E := Real.exp ((charLipNNReal ε h : ℝ) * |u - u₁|)
  have hE := Real.exp_pos ((charLipNNReal ε h : ℝ) * |u - u₁|)
  refine ⟨min (η / 3) (η / (3 * E)), lt_min (by positivity) (by positivity), ?_⟩
  rintro ⟨u₁', r₁', u'⟩ hdist
  have hdist' : max |u₁' - u₁| (max |r₁' - r₁| |u' - u|) < min (η / 3) (η / (3 * E)) := by
    simpa [Prod.dist_eq, Real.dist_eq] using hdist
  have hd_u1 : |u₁' - u₁| < η / (3 * E) :=
    (le_max_left _ _).trans_lt (hdist'.trans_le (min_le_right _ _))
  have hd_r1 : |r₁' - r₁| < η / (3 * E) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hdist'.trans_le (min_le_right _ _))
  have hd_u : |u' - u| < η / 3 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hdist'.trans_le (min_le_left _ _))
  have hs1 := abs_incomingChar_sub_u_le hε₀ hε₁ hh u₁' r₁' u' u
  have hs3 : |incomingChar h u₁' r₁' u₁ - r₁'| ≤ (1 / 2) * |u₁' - u₁| := by
    rw [abs_sub_comm u₁' u₁]; simpa using abs_incomingChar_sub_u_le hε₀ hε₁ hh u₁' r₁' u₁ u₁'
  have hs2 : |incomingChar h u₁' r₁' u - incomingChar h u₁ r₁ u| ≤
      (|incomingChar h u₁' r₁' u₁ - r₁'| + |r₁' - r₁|) * E := by
    rw [← incomingChar_flow hε₀ hε₁ hh u₁' r₁' u₁ u]
    exact (abs_incomingChar_sub_r_le hε₀ hε₁ hh u₁ _ r₁ u).trans
      (mul_le_mul_of_nonneg_right (abs_sub_le _ r₁' r₁) hE.le)
  have hsum : (|incomingChar h u₁' r₁' u₁ - r₁'| + |r₁' - r₁|) * E < 2 * η / 3 := by
    have : 0 ≤ |u₁' - u₁| := abs_nonneg _
    exact (mul_lt_mul_of_pos_right (by linarith : _ < 2 * (η / (3 * E))) hE).trans_eq
      (by dsimp [E]; field_simp [hE.ne'])
  dsimp only; rw [Real.dist_eq]; have : 0 ≤ |u' - u| := abs_nonneg _
  linarith [abs_sub_le (incomingChar h u₁' r₁' u') (incomingChar h u₁' r₁' u)
    (incomingChar h u₁ r₁ u)]

/-- Characteristic sensitivity factor `∂_{r₁} incomingChar h u₁ r₁ u`. -/
noncomputable def charSensitivity (h : ℝ → ℝ → ℝ) (u₁ r₁ u : ℝ) : ℝ :=
  Real.exp (∫ s in u..u₁, -charVecFieldDeriv h s (incomingChar h u₁ r₁ s))

/-- Defining equation for `charSensitivity`. -/
theorem charSensitivity_def (h : ℝ → ℝ → ℝ) (u₁ r₁ u : ℝ) :
    charSensitivity h u₁ r₁ u =
      Real.exp (∫ s in u..u₁, -charVecFieldDeriv h s (incomingChar h u₁ r₁ s)) := by
  rw [charSensitivity]

/-- Partial derivative of `incomingChar` with respect to terminal radius `r₁`. -/
theorem hasDerivAt_incomingChar_r1_aux {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u₁ r₁ sgn T : ℝ) (hsgn : |sgn| = 1) (hT : 0 ≤ T) :
    HasDerivAt (fun r' ↦ incomingChar h u₁ r' (u₁ + sgn * T))
      (Real.exp (∫ τ in (0 : ℝ)..T,
        sgn * charVecFieldDeriv h (u₁ + sgn * τ) (incomingChar h u₁ r₁ (u₁ + sgn * τ)))) r₁ := by
  let z : ℝ → ℝ → ℝ := fun r' τ ↦ incomingChar h u₁ r' (u₁ + sgn * τ)
  let a : ℝ → ℝ := fun τ ↦ sgn * charVecFieldDeriv h (u₁ + sgn * τ) (z r₁ τ)
  let ψ : ℝ → ℝ := fun τ ↦ Real.exp (∫ θ in (0 : ℝ)..τ, a θ)
  have hz_cont : Continuous (z r₁) := (continuous_incomingChar hε₀ hε₁ hh).comp
    (by fun_prop : Continuous fun τ ↦ (u₁, r₁, u₁ + sgn * τ))
  have ha_cont : Continuous a := (continuous_const (y := sgn)).mul
    (Continuous.comp (f := fun τ ↦ (u₁ + sgn * τ, z r₁ τ)) (g := uncurry (charVecFieldDeriv h))
      (continuous_charVecFieldDeriv hε₀ hε₁ hh)
      ((by fun_prop : Continuous fun τ ↦ u₁ + sgn * τ).prodMk hz_cont))
  have hψ_deriv (τ : ℝ) : HasDerivAt ψ (a τ * ψ τ) τ := by
    simpa [ψ, mul_comm] using (intervalIntegral.integral_hasDerivAt_right
      (ha_cont.intervalIntegrable 0 τ) (ha_cont.stronglyMeasurableAtFilter volume (𝓝 τ))
      ha_cont.continuousAt).exp
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  let K : ℝ := charLipNNReal ε h
  have hK_pos : 0 < K := by change 0 < |estC1 ε| * xNorm ε h ^ 2 / 2 + 1; positivity
  let E : ℝ := Real.exp (K * T); have hE_pos := Real.exp_pos (K * T)
  have huc := ((isCompact_closedBall u₁ T).prod
    (isCompact_closedBall r₁ (T / 2 + E))).uniformContinuousOn_of_continuous
      (continuous_charVecFieldDeriv hε₀ hε₁ hh).continuousOn
  let η : ℝ := c * K / (E * (E + 1)); have hη_pos : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  refine eventually_of_mem (Metric.ball_mem_nhds 0 (lt_min one_pos (div_pos hδ₀ hE_pos)))
    fun δ hδ ↦ ?_
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδ
  have hδ1 : |δ| < 1 := hδ.trans_le (min_le_left _ _)
  have hδE : |δ| * E < δ₀ := (lt_div_iff₀ hE_pos).mp (hδ.trans_le (min_le_right _ _))
  let w : ℝ → ℝ := fun τ ↦ z (r₁ + δ) τ - z r₁ τ - δ * ψ τ
  have hw_deriv (τ : ℝ) : HasDerivAt w (sgn * (charVecField h (u₁ + sgn * τ) (z (r₁ + δ) τ) -
      charVecField h (u₁ + sgn * τ) (z r₁ τ)) - δ * (a τ * ψ τ)) τ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ u₁ + sgn * t) sgn τ :=
      (((hasDerivAt_id τ).const_mul sgn).congr_deriv (mul_one sgn)).const_add u₁
    have hz_d (r' : ℝ) : HasDerivAt (z r') (charVecField h (u₁ + sgn * τ) (z r' τ) * sgn) τ :=
      HasDerivAt.comp (h := fun t : ℝ ↦ u₁ + sgn * t) τ
        (hasDerivAt_incomingChar_global hε₀ hε₁ hh u₁ r' (u₁ + sgn * τ)) hlin
    exact (((hz_d (r₁ + δ)).sub (hz_d r₁)).sub ((hψ_deriv τ).const_mul δ)).congr_deriv (by ring)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := w) (δ := 0) (K := K)
    (ε := η * E * |δ|) (a := 0) (b := T) (fun τ _ ↦ (hw_deriv τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hw_deriv τ).hasDerivWithinAt) (by simp [w, z, ψ]) (fun τ hτ ↦ ?_) T ⟨hT, le_rfl⟩
  · rw [sub_zero] at hgron
    have hgb : gronwallBound 0 K (η * E * |δ|) T ≤ c * |δ| := by
      rw [gronwallBound_of_K_ne_0 hK_pos.ne']; simp only [zero_mul, zero_add]
      refine (mul_le_mul_of_nonneg_left (by dsimp [E]; linarith : Real.exp (K * T) - 1 ≤ E + 1)
        (by positivity)).trans_eq ?_
      dsimp [η, K]; field_simp [hc.ne', hK_pos.ne', hE_pos.ne', (by positivity : E + 1 ≠ 0)]
      exact mul_div_cancel_left₀ |δ| (mul_ne_zero hK_pos.ne' hE_pos.ne')
    have hwT : ‖w T‖ = ‖incomingChar h u₁ (r₁ + δ) (u₁ + sgn * T) -
        incomingChar h u₁ r₁ (u₁ + sgn * T) - δ • ψ T‖ := by simp [w, z, smul_eq_mul]
    rw [← hwT]; exact hgron.trans (by simpa [Real.norm_eq_abs] using hgb)
  · have hτ0 := hτ.1; have hτT := hτ.2.le
    have hsep : |z (r₁ + δ) τ - z r₁ τ| ≤ |δ| * E := by
      have hd := abs_incomingChar_sub_r_le hε₀ hε₁ hh u₁ (r₁ + δ) r₁ (u₁ + sgn * τ)
      rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, hsgn, one_mul,
        abs_of_nonneg hτ0] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτT hK_pos.le)) (abs_nonneg δ))
    have hu_cb : u₁ + sgn * τ ∈ closedBall u₁ T := by
      rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul, hsgn, one_mul,
        abs_of_nonneg hτ0]; exact hτT
    have hz_dist : |z r₁ τ - r₁| ≤ T / 2 := by
      have h1 := abs_incomingChar_sub_u_le hε₀ hε₁ hh u₁ r₁ (u₁ + sgn * τ) u₁
      rw [incomingChar_self, add_sub_cancel_left, abs_mul, hsgn, one_mul,
        abs_of_nonneg hτ0] at h1; linarith
    let rem : ℝ := charVecField h (u₁ + sgn * τ) (z (r₁ + δ) τ) -
      charVecField h (u₁ + sgn * τ) (z r₁ τ) -
      charVecFieldDeriv h (u₁ + sgn * τ) (z r₁ τ) * (z (r₁ + δ) τ - z r₁ τ)
    have hmvt : |rem| ≤ η * |z (r₁ + δ) τ - z r₁ τ| := by
      let φ : ℝ → ℝ := fun y ↦
        charVecField h (u₁ + sgn * τ) y - charVecFieldDeriv h (u₁ + sgn * τ) (z r₁ τ) * y
      have hφ_b : ∀ y ∈ uIcc (z r₁ τ) (z (r₁ + δ) τ),
          ‖charVecFieldDeriv h (u₁ + sgn * τ) y -
            charVecFieldDeriv h (u₁ + sgn * τ) (z r₁ τ)‖ ≤ η := fun y hy ↦ by
        have hy_z : |y - z r₁ τ| ≤ |z (r₁ + δ) τ - z r₁ τ| := by
          rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hy_cb : y ∈ closedBall r₁ (T / 2 + E) := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          have : |y - z r₁ τ| ≤ E := hy_z.trans (hsep.trans (by nlinarith))
          linarith [abs_sub_le y (z r₁ τ) r₁]
        have hz_cb : z r₁ τ ∈ closedBall r₁ (T / 2 + E) := by
          rw [Metric.mem_closedBall, Real.dist_eq]; linarith
        have hd_lt : dist (u₁ + sgn * τ, y) (u₁ + sgn * τ, z r₁ τ) < δ₀ := by
          simp only [Prod.dist_eq, dist_self, Real.dist_eq]
          exact max_lt hδ₀ ((hy_z.trans hsep).trans_lt hδE)
        simpa only [uncurry, Real.dist_eq, Real.norm_eq_abs] using
          (huc_δ _ ⟨hu_cb, hy_cb⟩ _ ⟨hu_cb, hz_cb⟩ hd_lt).le
      have hm := (convex_uIcc (z r₁ τ) (z (r₁ + δ) τ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ ↦ ((hasDerivAt_charVecField hε₀ hε₁ hh _ y).sub
          (((hasDerivAt_id y).const_mul (charVecFieldDeriv h (u₁ + sgn * τ) (z r₁ τ))
            ).congr_deriv (mul_one _))).hasDerivWithinAt) hφ_b left_mem_uIcc right_mem_uIcc
      have heq : ‖φ (z (r₁ + δ) τ) - φ (z r₁ τ)‖ = |rem| := by
        rw [Real.norm_eq_abs]; dsimp only [φ, rem]; ring_nf
      rwa [← heq, Real.norm_eq_abs]
    rw [show sgn * (charVecField h (u₁ + sgn * τ) (z (r₁ + δ) τ) -
      charVecField h (u₁ + sgn * τ) (z r₁ τ)) - δ * (a τ * ψ τ) =
      a τ * w τ + sgn * rem from by dsimp [a, w, rem]; ring, Real.norm_eq_abs, Real.norm_eq_abs]
    have ha_le : |a τ| ≤ K := by
      dsimp [a, K]; rw [abs_mul, hsgn, one_mul]
      change |charVecFieldDeriv h (u₁ + sgn * τ) (z r₁ τ)| ≤ |estC1 ε| * xNorm ε h ^ 2 / 2 + 1
      nlinarith [abs_charVecFieldDeriv_le hε₀ hε₁ hh (u₁ + sgn * τ) (z r₁ τ),
        le_abs_self (estC1 ε), sq_nonneg (xNorm ε h)]
    calc |a τ * w τ + sgn * rem|
        ≤ |a τ| * |w τ| + |rem| := (abs_add_le _ _).trans
          (add_le_add (by rw [abs_mul]) (by rw [abs_mul, hsgn, one_mul]))
      _ ≤ K * |w τ| + η * E * |δ| := add_le_add (mul_le_mul_of_nonneg_right ha_le (abs_nonneg _))
          ((hmvt.trans (mul_le_mul_of_nonneg_left hsep hη_pos.le)).trans_eq (by ring))

/-- Partial derivative of `incomingChar` with respect to terminal radius `r₁`. -/
theorem hasDerivAt_incomingChar_r1 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u₁ r₁ u : ℝ) :
    HasDerivAt (fun r' ↦ incomingChar h u₁ r' u) (charSensitivity h u₁ r₁ u) r₁ := by
  rcases le_total u₁ u with hle | hge
  · have hd := hasDerivAt_incomingChar_r1_aux hε₀ hε₁ hh u₁ r₁ 1 (u - u₁)
      (by norm_num) (sub_nonneg.mpr hle)
    have hint_eq : (∫ τ in (0 : ℝ)..(u - u₁),
        1 * charVecFieldDeriv h (u₁ + 1 * τ) (incomingChar h u₁ r₁ (u₁ + 1 * τ))) =
        ∫ s in u..u₁, -charVecFieldDeriv h s (incomingChar h u₁ r₁ s) := by
      simp only [one_mul]
      have hc := intervalIntegral.integral_comp_add_left
        (fun s ↦ charVecFieldDeriv h s (incomingChar h u₁ r₁ s)) u₁ (a := 0) (b := u - u₁)
      rw [add_zero, show u₁ + (u - u₁) = u from by ring] at hc
      rw [hc, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    rw [charSensitivity]; rwa [show u₁ + 1 * (u - u₁) = u from by ring, hint_eq] at hd
  · have hd := hasDerivAt_incomingChar_r1_aux hε₀ hε₁ hh u₁ r₁ (-1) (u₁ - u)
      (by norm_num) (sub_nonneg.mpr hge)
    have hint_eq : (∫ τ in (0 : ℝ)..(u₁ - u),
        -1 * charVecFieldDeriv h (u₁ + -1 * τ) (incomingChar h u₁ r₁ (u₁ + -1 * τ))) =
        ∫ s in u..u₁, -charVecFieldDeriv h s (incomingChar h u₁ r₁ s) := by
      rw [show (fun τ : ℝ ↦ -1 * charVecFieldDeriv h (u₁ + -1 * τ)
          (incomingChar h u₁ r₁ (u₁ + -1 * τ))) =
          fun τ ↦ -charVecFieldDeriv h (u₁ - τ) (incomingChar h u₁ r₁ (u₁ - τ)) from by
            ext τ; ring_nf,
        intervalIntegral.integral_comp_sub_left
          (fun s ↦ -charVecFieldDeriv h s (incomingChar h u₁ r₁ s)) u₁, sub_sub_cancel, sub_zero]
    rw [charSensitivity]; rwa [show u₁ + -1 * (u₁ - u) = u from by ring, hint_eq] at hd

/-- Partial derivative of `incomingChar` with respect to terminal time `u₁`. -/
theorem hasDerivAt_incomingChar_u1 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (u₁ r₁ u : ℝ) :
    HasDerivAt (fun u₁' ↦ incomingChar h u₁' r₁ u)
      (charSensitivity h u₁ r₁ u * (-charVecField h u₁ r₁)) u₁ := by
  let g : ℝ → ℝ := fun u₁' ↦ incomingChar h u₁' r₁ u₁
  have hdiag : HasDerivAt g (-charVecField h u₁ r₁) u₁ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    let fχ : ℝ × ℝ → ℝ := fun p ↦ incomingChar h p.1 r₁ p.2
    have hχ_c : Continuous fχ := (continuous_incomingChar hε₀ hε₁ hh).comp
      (Continuous.prodMk continuous_fst (Continuous.prodMk continuous_const continuous_snd))
    let q : ℝ × ℝ → ℝ := uncurry (charVecField h)
    have hcont : Continuous (fun p : ℝ × ℝ ↦ q (p.2, fχ p)) :=
      (continuous_charVecField hε₀ hε₁ hh).comp (Continuous.prodMk continuous_snd hχ_c)
    obtain ⟨δ₀, hδ₀, hball⟩ :=
      Metric.continuousAt_iff.mp (hcont.continuousAt (x := (u₁, u₁))) c hc
    refine eventually_of_mem (Metric.ball_mem_nhds 0 hδ₀) fun δ hδ ↦ ?_
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδ
    have hint_slice : IntervalIntegrable
        (fun s : ℝ ↦ charVecField h s (incomingChar h (u₁ + δ) r₁ s)) volume (u₁ + δ) u₁ :=
      (hcont.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
    have hftc : incomingChar h (u₁ + δ) r₁ u₁ - r₁ =
        ∫ s in (u₁ + δ)..u₁, charVecField h s (incomingChar h (u₁ + δ) r₁ s) := by
      have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := incomingChar h (u₁ + δ) r₁) (a := u₁ + δ) (b := u₁)
        (fun s _ ↦ hasDerivAt_incomingChar_global hε₀ hε₁ hh (u₁ + δ) r₁ s) hint_slice).symm
      rwa [incomingChar_self] at h
    have hconst : δ • (-charVecField h u₁ r₁) = ∫ _ in (u₁ + δ)..u₁, charVecField h u₁ r₁ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]; ring
    dsimp only [g]
    rw [incomingChar_self, hftc, hconst,
      ← intervalIntegral.integral_sub hint_slice intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) fun s hs ↦ ?_).trans
      (by simp [Real.norm_eq_abs])
    have hs_dist : |s - u₁| < δ₀ := by
      rcases mem_uIcc.mp (uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (by linarith)]; linarith [neg_abs_le δ]
      · rw [abs_of_nonneg (by linarith)]; linarith [le_abs_self δ]
    have hlt := hball (show dist (u₁ + δ, s) (u₁, u₁) < δ₀ by
      simp [Prod.dist_eq, Real.dist_eq, hδ, hs_dist])
    have heq : q (s, fχ (u₁ + δ, s)) - q (u₁, fχ (u₁, u₁)) =
        charVecField h s (incomingChar h (u₁ + δ) r₁ s) - charVecField h u₁ r₁ := by
      simp [q, fχ, incomingChar_self]
    rw [← heq, ← dist_eq_norm]; exact hlt.le
  have hr1_d :
      HasDerivAt (fun r' ↦ incomingChar h u₁ r' u) (charSensitivity h u₁ r₁ u) (g u₁) := by
    change HasDerivAt _ _ (incomingChar h u₁ r₁ u₁)
    rw [incomingChar_self]; exact hasDerivAt_incomingChar_r1 hε₀ hε₁ hh u₁ r₁ u
  exact (hr1_d.comp u₁ hdiag).congr_of_eventuallyEq
    (Eventually.of_forall fun u₁' ↦ (incomingChar_flow hε₀ hε₁ hh u₁' r₁ u₁ u).symm)

end Papers.arxiv_2404_19493
