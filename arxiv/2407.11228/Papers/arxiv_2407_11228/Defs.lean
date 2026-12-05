module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v2, https://arxiv.org/abs/2407.11228v2,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Admissible Box, Entropy Functional, and Sigmoid Transform

Admissible volume-filling density box constraints, entropy density and functional, logistic sigmoid
recovery map `a_w`, and entropy-variable identities for the cross-diffusion PDE-ODE model of cell
invasion into extracellular matrix (ECM) studied by Crossley, Pietschmann, and Schmidtchen
(`arXiv:2407.11228`).

## Main declarations

* Admissible box constraint sets:
  `Papers.«arxiv-2407.11228».InAdmissibleBox`, `Papers.«arxiv-2407.11228».inAdmissibleBox_def`,
  `Papers.«arxiv-2407.11228».admissibleSet`, `Papers.«arxiv-2407.11228».mem_admissibleSet_iff`,
  `Papers.«arxiv-2407.11228».inAdmissibleBox_zero`,
  `Papers.«arxiv-2407.11228».nonempty_admissibleSet`,
  `Papers.«arxiv-2407.11228».convex_admissibleSet`,
  `Papers.«arxiv-2407.11228».isClosed_admissibleSet`,
  `Papers.«arxiv-2407.11228».norm_le_of_inAdmissibleBox`,
  `Papers.«arxiv-2407.11228».InStrictAdmissibleBox`,
  `Papers.«arxiv-2407.11228».inStrictAdmissibleBox_def`,
  `Papers.«arxiv-2407.11228».InStrictAdmissibleBox.inAdmissibleBox`.
* Entropy density, functional, and entropy-variable transformation:
  `Papers.«arxiv-2407.11228».entropyTerm`, `Papers.«arxiv-2407.11228».entropyTerm_def`,
  `Papers.«arxiv-2407.11228».entropyTerm_zero`, `Papers.«arxiv-2407.11228».entropyTerm_one`,
  `Papers.«arxiv-2407.11228».neg_one_le_entropyTerm`,
  `Papers.«arxiv-2407.11228».entropyTerm_nonpos`,
  `Papers.«arxiv-2407.11228».abs_entropyTerm_le_one`,
  `Papers.«arxiv-2407.11228».continuous_entropyTerm`,
  `Papers.«arxiv-2407.11228».continuousOn_entropyTerm`,
  `Papers.«arxiv-2407.11228».entropyTerm_sub_le`,
  `Papers.«arxiv-2407.11228».entropyDensity_sub_le`,
  `Papers.«arxiv-2407.11228».entropyFunctional`, `Papers.«arxiv-2407.11228».entropyFunctional_def`,
  `Papers.«arxiv-2407.11228».integrable_entropyDensity_of_inAdmissibleBox`,
  `Papers.«arxiv-2407.11228».entropyFunctional_nonpos`,
  `Papers.«arxiv-2407.11228».abs_entropyFunctional_le`,
  `Papers.«arxiv-2407.11228».sigmoid`, `Papers.«arxiv-2407.11228».sigmoid_def`,
  `Papers.«arxiv-2407.11228».sigmoid_pos`, `Papers.«arxiv-2407.11228».sigmoid_lt_one`,
  `Papers.«arxiv-2407.11228».one_sub_sigmoid`, `Papers.«arxiv-2407.11228».sigmoid_eq_one_div`,
  `Papers.«arxiv-2407.11228».hasDerivAt_sigmoid`,
  `Papers.«arxiv-2407.11228».differentiable_sigmoid`,
  `Papers.«arxiv-2407.11228».deriv_sigmoid`, `Papers.«arxiv-2407.11228».abs_deriv_sigmoid_le`,
  `Papers.«arxiv-2407.11228».lipschitzWith_sigmoid`, `Papers.«arxiv-2407.11228».contDiff_sigmoid`,
  `Papers.«arxiv-2407.11228».sigmoid_bounds_of_abs_le`,
  `Papers.«arxiv-2407.11228».entropyVar`, `Papers.«arxiv-2407.11228».entropyVar_def`,
  `Papers.«arxiv-2407.11228».sigmoid_entropyVar_mul`,
  `Papers.«arxiv-2407.11228».entropyVar_sigmoid_mul`,
  `Papers.«arxiv-2407.11228».entropyVar_mul_reaction_le`.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`):
  * Eq. `\label{eq:entropy-cts}`: `Papers.«arxiv-2407.11228».entropyTerm`,
    `Papers.«arxiv-2407.11228».entropyFunctional`.
  * Entropy variable `\label{eq:defn-entr-var-w}` and `a_w` transform `\label{eq:u_from_m}`:
    `Papers.«arxiv-2407.11228».entropyVar`, `Papers.«arxiv-2407.11228».sigmoid`.
  * Admissible box set `\A`: `Papers.«arxiv-2407.11228».InAdmissibleBox`,
    `Papers.«arxiv-2407.11228».admissibleSet`, `Papers.«arxiv-2407.11228».InStrictAdmissibleBox`.

## Formalization notes

`admissibleSet` equips the admissible density box with the `L²(Ω) × L²(Ω)` topology needed for
continuity of `S₂` in `NonlinearStep.lean`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

/-! ### 1. Admissible Box Constraint Set -/

section AdmissibleBox

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Predicate expressing that a pair `(u, m) ∈ L²(Ω) × L²(Ω)` satisfies the volume-filling box
constraints `0 ≤ u`, `0 ≤ m`, and `u + m ≤ 1` almost everywhere on `Ω`. -/
def InAdmissibleBox (Ω : Opens E) (u m : Lp ℝ 2 (volume.restrict (Ω : Set E))) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ u x ∧ 0 ≤ m x ∧ u x + m x ≤ 1

/-- Unfolding lemma for `InAdmissibleBox`. -/
theorem inAdmissibleBox_def (Ω : Opens E) (u m : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    InAdmissibleBox Ω u m ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ u x ∧ 0 ≤ m x ∧ u x + m x ≤ 1 :=
  Iff.rfl

/-- The closed convex admissible box set in `L²(Ω) × L²(Ω)`. -/
def admissibleSet (Ω : Opens E) :
    Set (Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :=
  {p | InAdmissibleBox Ω p.1 p.2}

/-- Membership characterization for `admissibleSet`. -/
@[simp]
theorem mem_admissibleSet_iff (Ω : Opens E)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    p ∈ admissibleSet Ω ↔ InAdmissibleBox Ω p.1 p.2 :=
  Iff.rfl

/-- The zero pair `(0, 0)` belongs to the admissible box on any open domain `Ω`. -/
theorem inAdmissibleBox_zero (Ω : Opens E) : InAdmissibleBox Ω 0 0 := by
  rw [inAdmissibleBox_def]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))] with x hx
  rw [hx, Pi.zero_apply]
  exact ⟨le_rfl, le_rfl, by norm_num⟩

/-- The admissible box `admissibleSet Ω` is nonempty (it contains `(0, 0)`). -/
theorem nonempty_admissibleSet (Ω : Opens E) : (admissibleSet Ω).Nonempty :=
  ⟨(0, 0), inAdmissibleBox_zero Ω⟩

/-- The admissible box `admissibleSet Ω` is convex in `L²(Ω) × L²(Ω)`. -/
theorem convex_admissibleSet (Ω : Opens E) : Convex ℝ (admissibleSet Ω) := by
  intro p hp q hq a b ha hb hab
  rw [mem_admissibleSet_iff, inAdmissibleBox_def] at hp hq ⊢
  filter_upwards [hp, hq,
    Lp.coeFn_add (a • p.1) (b • q.1), Lp.coeFn_smul a p.1, Lp.coeFn_smul b q.1,
    Lp.coeFn_add (a • p.2) (b • q.2), Lp.coeFn_smul a p.2, Lp.coeFn_smul b q.2]
    with x hpx hqx hadd1 hsmul1a hsmul1b hadd2 hsmul2a hsmul2b
  change 0 ≤ (a • p.1 + b • q.1) x ∧ 0 ≤ (a • p.2 + b • q.2) x ∧
    (a • p.1 + b • q.1) x + (a • p.2 + b • q.2) x ≤ 1
  rw [hadd1, Pi.add_apply, hsmul1a, hsmul1b, Pi.smul_apply, Pi.smul_apply,
    hadd2, Pi.add_apply, hsmul2a, hsmul2b, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact ⟨by nlinarith [hpx.1, hqx.1], by nlinarith [hpx.2.1, hqx.2.1],
    by nlinarith [hpx.1, hpx.2.1, hpx.2.2, hqx.1, hqx.2.1, hqx.2.2]⟩

/-- The admissible box `admissibleSet Ω` is closed in `L²(Ω) × L²(Ω)`. -/
theorem isClosed_admissibleSet (Ω : Opens E) : IsClosed (admissibleSet Ω) := by
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hlim
  rw [mem_admissibleSet_iff, inAdmissibleBox_def]
  have hlim1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
  have hlim2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
  obtain ⟨φ₁, hφ₁_mono, hφ₁_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim1).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hlim2.comp hφ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hp_ae : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ (p (φ₁ (φ₂ k))).1 x ∧ 0 ≤ (p (φ₁ (φ₂ k))).2 x ∧
        (p (φ₁ (φ₂ k))).1 x + (p (φ₁ (φ₂ k))).2 x ≤ 1 :=
    fun k ↦ (mem_admissibleSet_iff Ω _).1 (hp _)
  filter_upwards [hφ₁_ae, hφ₂_ae, ae_all_iff.2 hp_ae] with x hx1 hx2 hxk
  have hx1' := hx1.comp hφ₂_mono.tendsto_atTop
  exact ⟨ge_of_tendsto hx1' (Eventually.of_forall fun k ↦ (hxk k).1),
    ge_of_tendsto hx2 (Eventually.of_forall fun k ↦ (hxk k).2.1),
    le_of_tendsto (hx1'.add hx2) (Eventually.of_forall fun k ↦ (hxk k).2.2)⟩

/-- On a domain of finite measure, every admissible pair `(u, m)` satisfies
`‖u‖ ≤ √(volume.real Ω)` and `‖m‖ ≤ √(volume.real Ω)`. -/
theorem norm_le_of_inAdmissibleBox (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {u m : Lp ℝ 2 (volume.restrict (Ω : Set E))} (h : InAdmissibleBox Ω u m) :
    ‖u‖ ≤ √(volume.real (Ω : Set E)) ∧ ‖m‖ ≤ √(volume.real (Ω : Set E)) := by
  have hbound : ∀ {f : Lp ℝ 2 (volume.restrict (Ω : Set E))},
      (∀ᵐ x ∂volume.restrict (Ω : Set E), ‖f x‖ ≤ 1) →
        ‖f‖ ≤ √(volume.real (Ω : Set E)) := fun {f} hf ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq f]
    have hsq : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖f x‖ ^ 2 ≤ (1 : ℝ) :=
      hf.mono fun x hx ↦ by nlinarith [norm_nonneg (f x)]
    exact (integral_mono_ae (Lp.memLp f).norm.integrable_sq (integrable_const 1) hsq).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one])
  refine ⟨hbound (h.mono fun _ hx ↦ ?_), hbound (h.mono fun _ hx ↦ ?_)⟩
  · rw [Real.norm_of_nonneg hx.1]; linarith [hx.2.1, hx.2.2]
  · rw [Real.norm_of_nonneg hx.2.1]; linarith [hx.1, hx.2.2]

/-- Strict box constraint predicate: `0 < u`, `0 < m`, and `u + m < 1` almost everywhere on `Ω`. -/
def InStrictAdmissibleBox (Ω : Opens E) (u m : Lp ℝ 2 (volume.restrict (Ω : Set E))) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 < u x ∧ 0 < m x ∧ u x + m x < 1

/-- Unfolding lemma for `InStrictAdmissibleBox`. -/
theorem inStrictAdmissibleBox_def (Ω : Opens E) (u m : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    InStrictAdmissibleBox Ω u m ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 < u x ∧ 0 < m x ∧ u x + m x < 1 :=
  Iff.rfl

/-- Strict box membership implies weak box membership. -/
theorem InStrictAdmissibleBox.inAdmissibleBox {Ω : Opens E}
    {u m : Lp ℝ 2 (volume.restrict (Ω : Set E))} (h : InStrictAdmissibleBox Ω u m) :
    InAdmissibleBox Ω u m :=
  h.mono fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

end AdmissibleBox

/-! ### 2. Scalar Entropy Density, Entropy Functional, and Sigmoid Transformation -/

section Entropy

/-- Scalar entropy density term `s ↦ s * (log s - 1)`, vanishing at `s = 0`. -/
def entropyTerm (s : ℝ) : ℝ := s * (Real.log s - 1)

/-- Unfolding identity for `entropyTerm`. -/
theorem entropyTerm_def (s : ℝ) : entropyTerm s = s * (Real.log s - 1) := by rfl

@[simp]
theorem entropyTerm_zero : entropyTerm 0 = 0 := by simp [entropyTerm]

@[simp]
theorem entropyTerm_one : entropyTerm 1 = -1 := by simp [entropyTerm]

/-- Lower bound `-1 ≤ entropyTerm s` for every `s ≥ 0`. -/
theorem neg_one_le_entropyTerm {s : ℝ} (hs : 0 ≤ s) : -1 ≤ entropyTerm s := by
  rcases hs.eq_or_lt with rfl | hpos
  · simp
  · have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
    rw [one_div, Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
    rw [entropyTerm_def]
    linarith

/-- Nonpositivity `entropyTerm s ≤ 0` on `[0, 1]`. -/
theorem entropyTerm_nonpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : entropyTerm s ≤ 0 := by
  rcases hs0.eq_or_lt with rfl | hpos
  · simp
  · rw [entropyTerm_def]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le
      (sub_nonpos.mpr ((Real.log_nonpos hpos.le hs1).trans zero_le_one))

/-- Uniform bound `|entropyTerm s| ≤ 1` on `[0, 1]`. -/
theorem abs_entropyTerm_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : |entropyTerm s| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_entropyTerm hs0, (entropyTerm_nonpos hs0 hs1).trans zero_le_one⟩

/-- `entropyTerm` is continuous on `ℝ`. -/
theorem continuous_entropyTerm : Continuous entropyTerm := by
  have heq : entropyTerm = fun s ↦ s * Real.log s - s := by
    ext s; rw [entropyTerm_def]; ring
  exact heq ▸ Real.continuous_mul_log.sub continuous_id

/-- `entropyTerm` is continuous on `[0, 1]`. -/
theorem continuousOn_entropyTerm : ContinuousOn entropyTerm (Set.Icc 0 1) :=
  continuous_entropyTerm.continuousOn

/-- Key convexity inequality for `entropyTerm`: for `a > 0` and `b ≥ 0`,
`entropyTerm a - entropyTerm b ≤ Real.log a * (a - b)`. -/
theorem entropyTerm_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    entropyTerm a - entropyTerm b ≤ Real.log a * (a - b) := by
  rcases hb.eq_or_lt with rfl | hbpos
  · rw [entropyTerm_zero, sub_zero, entropyTerm_def]
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos ha hbpos)
    rw [Real.log_div ha.ne' hbpos.ne'] at hlog
    have hmul : b * (Real.log a - Real.log b) ≤ a - b :=
      (mul_le_mul_of_nonneg_left hlog hbpos.le).trans_eq
        (by rw [mul_sub, mul_div_cancel₀ _ hbpos.ne', mul_one])
    rw [entropyTerm_def, entropyTerm_def]
    linarith

/-- Two-variable entropy convexity inequality: for `0 < u`, `u + m < 1`, `0 ≤ u'`, and
`u' + m' ≤ 1`,
`(entropyTerm u + entropyTerm (1 - (u + m))) - (entropyTerm u' + entropyTerm (1 - (u' + m'))) ≤
  (Real.log u - Real.log (1 - (u + m))) * (u - u') - Real.log (1 - (u + m)) * (m - m')`. -/
theorem entropyDensity_sub_le {u m u' m' : ℝ} (hu : 0 < u) (hρ : u + m < 1)
    (hu' : 0 ≤ u') (hρ' : u' + m' ≤ 1) :
    (entropyTerm u + entropyTerm (1 - (u + m))) -
        (entropyTerm u' + entropyTerm (1 - (u' + m'))) ≤
      (Real.log u - Real.log (1 - (u + m))) * (u - u') -
        Real.log (1 - (u + m)) * (m - m') := by
  have h1 := entropyTerm_sub_le hu hu'
  have h2 := entropyTerm_sub_le (sub_pos.mpr hρ) (sub_nonneg.mpr hρ')
  linarith

section Functional

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The volume-filling entropy functional
`E(u, m) = ∫_Ω (u (log u - 1) + (1 - (u + m)) (log(1 - (u + m)) - 1)) dx`. -/
def entropyFunctional (Ω : Opens E) (u m : Lp ℝ 2 (volume.restrict (Ω : Set E))) : ℝ :=
  ∫ x in (Ω : Set E), (entropyTerm (u x) + entropyTerm (1 - (u x + m x)))

/-- Unfolding identity for `entropyFunctional`. -/
theorem entropyFunctional_def (Ω : Opens E) (u m : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    entropyFunctional Ω u m =
      ∫ x in (Ω : Set E), (entropyTerm (u x) + entropyTerm (1 - (u x + m x))) := by
  rfl

private lemma norm_entropyDensity_ae_le {Ω : Opens E}
    {u m : Lp ℝ 2 (volume.restrict (Ω : Set E))} (h : InAdmissibleBox Ω u m) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖entropyTerm (u x) + entropyTerm (1 - (u x + m x))‖ ≤ (2 : ℝ) := by
  filter_upwards [h] with x hx
  have hu1 : u x ≤ 1 := by linarith [hx.2.1, hx.2.2]
  have hρ0 : 0 ≤ 1 - (u x + m x) := sub_nonneg.mpr hx.2.2
  have hρ1 : 1 - (u x + m x) ≤ 1 := by linarith [hx.1, hx.2.1]
  have hnorm : ‖entropyTerm (u x) + entropyTerm (1 - (u x + m x))‖ ≤
      |entropyTerm (u x)| + |entropyTerm (1 - (u x + m x))| := by
    simpa only [Real.norm_eq_abs] using norm_add_le (entropyTerm (u x))
      (entropyTerm (1 - (u x + m x)))
  linarith [abs_entropyTerm_le_one hx.1 hu1, abs_entropyTerm_le_one hρ0 hρ1]

/-- On a finite-measure open domain, the entropy integrand of any admissible pair `(u, m)` is
integrable on `Ω`. -/
theorem integrable_entropyDensity_of_inAdmissibleBox (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {u m : Lp ℝ 2 (volume.restrict (Ω : Set E))} (h : InAdmissibleBox Ω u m) :
    IntegrableOn (fun x ↦ entropyTerm (u x) + entropyTerm (1 - (u x + m x))) (Ω : Set E) := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ entropyTerm (u x) + entropyTerm (1 - (u x + m x)))
      (volume.restrict (Ω : Set E)) :=
    (continuous_entropyTerm.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).add
      (continuous_entropyTerm.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.sub
          ((Lp.aestronglyMeasurable u).add (Lp.aestronglyMeasurable m))))
  exact memLp_one_iff_integrable.mp (MemLp.of_bound hmeas 2 (norm_entropyDensity_ae_le h))

/-- Nonpositivity of `entropyFunctional Ω u m` for admissible pairs `(u, m)`. -/
theorem entropyFunctional_nonpos (Ω : Opens E)
    {u m : Lp ℝ 2 (volume.restrict (Ω : Set E))} (h : InAdmissibleBox Ω u m) :
    entropyFunctional Ω u m ≤ 0 := by
  rw [entropyFunctional_def]
  refine integral_nonpos_of_ae (h.mono fun x hx ↦ ?_)
  exact add_nonpos (entropyTerm_nonpos hx.1 (by linarith [hx.2.1, hx.2.2]))
    (entropyTerm_nonpos (sub_nonneg.mpr hx.2.2) (by linarith [hx.1, hx.2.1]))

/-- Uniform bound `|entropyFunctional Ω u m| ≤ 2 * volume.real Ω` for admissible pairs on a
finite-measure domain `Ω`. -/
theorem abs_entropyFunctional_le (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {u m : Lp ℝ 2 (volume.restrict (Ω : Set E))} (h : InAdmissibleBox Ω u m) :
    |entropyFunctional Ω u m| ≤ 2 * volume.real (Ω : Set E) := by
  rw [entropyFunctional_def, ← Real.norm_eq_abs]
  have hint := integrable_entropyDensity_of_inAdmissibleBox Ω h
  calc ‖∫ x in (Ω : Set E), (entropyTerm (u x) + entropyTerm (1 - (u x + m x)))‖
      ≤ ∫ x in (Ω : Set E), ‖entropyTerm (u x) + entropyTerm (1 - (u x + m x))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in (Ω : Set E), (2 : ℝ) :=
        integral_mono_ae hint.norm (integrable_const 2) (norm_entropyDensity_ae_le h)
    _ = 2 * volume.real (Ω : Set E) := by rw [setIntegral_const, smul_eq_mul, mul_comm]

end Functional

/-- Logistic sigmoid function `w ↦ exp w / (1 + exp w)` (`a_w` in the paper). -/
def sigmoid (w : ℝ) : ℝ := Real.exp w / (1 + Real.exp w)

/-- Unfolding identity for `sigmoid`. -/
theorem sigmoid_def (w : ℝ) : sigmoid w = Real.exp w / (1 + Real.exp w) := by rfl

/-- Positivity of `sigmoid`. -/
theorem sigmoid_pos (w : ℝ) : 0 < sigmoid w := by rw [sigmoid_def]; positivity

/-- Strict upper bound `sigmoid w < 1`. -/
theorem sigmoid_lt_one (w : ℝ) : sigmoid w < 1 := by
  rw [sigmoid_def, div_lt_one (by positivity)]; linarith

/-- Complement identity `1 - sigmoid w = 1 / (1 + exp w)`. -/
theorem one_sub_sigmoid (w : ℝ) : 1 - sigmoid w = 1 / (1 + Real.exp w) := by
  rw [sigmoid_def]
  have hpos : 1 + Real.exp w ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- Alternative representation `sigmoid w = 1 / (1 + exp (-w))`. -/
theorem sigmoid_eq_one_div (w : ℝ) : sigmoid w = 1 / (1 + Real.exp (-w)) := by
  rw [sigmoid_def, Real.exp_neg]
  have hexp : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
  have hden : 1 + Real.exp w ≠ 0 := by positivity
  field_simp [hexp, hden]; ring

/-- Derivative of `sigmoid` at `w` is `sigmoid w * (1 - sigmoid w)`. -/
theorem hasDerivAt_sigmoid (w : ℝ) :
    HasDerivAt sigmoid (sigmoid w * (1 - sigmoid w)) w := by
  have hden : 1 + Real.exp w ≠ 0 := by positivity
  have h := (Real.hasDerivAt_exp w).div ((hasDerivAt_const w (1 : ℝ)).add (Real.hasDerivAt_exp w))
    hden
  refine h.congr_deriv ?_
  rw [one_sub_sigmoid, sigmoid_def]
  change (Real.exp w * (1 + Real.exp w) - Real.exp w * (0 + Real.exp w)) / (1 + Real.exp w) ^ 2 = _
  field_simp [hden]; ring

/-- `sigmoid` is everywhere differentiable on `ℝ`. -/
theorem differentiable_sigmoid : Differentiable ℝ sigmoid :=
  fun w ↦ (hasDerivAt_sigmoid w).differentiableAt

/-- Derivative formula `deriv sigmoid w = sigmoid w * (1 - sigmoid w)`. -/
theorem deriv_sigmoid (w : ℝ) : deriv sigmoid w = sigmoid w * (1 - sigmoid w) :=
  (hasDerivAt_sigmoid w).deriv

/-- Derivative bound `|deriv sigmoid w| ≤ 1 / 4`. -/
theorem abs_deriv_sigmoid_le (w : ℝ) : |deriv sigmoid w| ≤ 1 / 4 := by
  rw [deriv_sigmoid, abs_of_nonneg (mul_nonneg (sigmoid_pos w).le (sub_nonneg.mpr
    (sigmoid_lt_one w).le))]
  nlinarith [sq_nonneg (2 * sigmoid w - 1)]

/-- `sigmoid` is `(1 / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sigmoid : LipschitzWith (1 / 4 : ℝ≥0) sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun w ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  simpa using abs_deriv_sigmoid_le w

/-- `sigmoid` is `C^n` for every smoothness order `n : WithTop ℕ∞`. -/
theorem contDiff_sigmoid {n : WithTop ℕ∞} : ContDiff ℝ n sigmoid :=
  Real.contDiff_exp.div (contDiff_const.add Real.contDiff_exp) fun _ ↦ by positivity

/-- Explicit lower and upper bounds on `sigmoid w` from `|w| ≤ C`. -/
theorem sigmoid_bounds_of_abs_le {w C : ℝ} (hw : |w| ≤ C) :
    1 / (1 + Real.exp C) ≤ sigmoid w ∧ sigmoid w ≤ 1 / (1 + Real.exp (-C)) := by
  have hw' := abs_le.mp hw
  rw [sigmoid_eq_one_div]
  have hlo : 1 + Real.exp (-C) ≤ 1 + Real.exp (-w) := by gcongr; linarith [hw'.2]
  have hhi : 1 + Real.exp (-w) ≤ 1 + Real.exp C := by gcongr; linarith [hw'.1]
  exact ⟨one_div_le_one_div_of_le (by positivity) hhi,
    one_div_le_one_div_of_le (by positivity) hlo⟩

/-- Entropy variable `w(u, m) = log u - log (1 - (u + m))`. -/
def entropyVar (u m : ℝ) : ℝ := Real.log u - Real.log (1 - (u + m))

/-- Unfolding identity for `entropyVar`. -/
theorem entropyVar_def (u m : ℝ) : entropyVar u m = Real.log u - Real.log (1 - (u + m)) := by rfl

/-- Inversion formula `sigmoid (entropyVar u m) * (1 - m) = u` when `0 < u` and `u + m < 1`. -/
theorem sigmoid_entropyVar_mul {u m : ℝ} (hu : 0 < u) (hρ : u + m < 1) :
    sigmoid (entropyVar u m) * (1 - m) = u := by
  have h1ρ : 0 < 1 - (u + m) := sub_pos.mpr hρ
  have h1m : 0 < 1 - m := by linarith
  rw [sigmoid_def, entropyVar_def, Real.exp_sub, Real.exp_log hu, Real.exp_log h1ρ]
  have hsum : 1 + u / (1 - (u + m)) = (1 - m) / (1 - (u + m)) := by field_simp [h1ρ.ne']; ring
  rw [hsum]; field_simp [h1ρ.ne', h1m.ne']

/-- Forward-inverse identity `entropyVar (sigmoid w * (1 - m)) m = w` whenever `m < 1`. -/
theorem entropyVar_sigmoid_mul {m : ℝ} (hm : m < 1) (w : ℝ) :
    entropyVar (sigmoid w * (1 - m)) m = w := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have h1s : 0 < 1 - sigmoid w := sub_pos.mpr (sigmoid_lt_one w)
  have hden : 0 < 1 + Real.exp w := by positivity
  rw [entropyVar_def,
    show 1 - (sigmoid w * (1 - m) + m) = (1 - sigmoid w) * (1 - m) by ring,
    Real.log_mul (sigmoid_pos w).ne' h1m.ne', Real.log_mul h1s.ne' h1m.ne',
    show Real.log (sigmoid w) + Real.log (1 - m) - (Real.log (1 - sigmoid w) + Real.log (1 - m)) =
      Real.log (sigmoid w) - Real.log (1 - sigmoid w) by ring,
    one_sub_sigmoid, sigmoid_def, Real.log_div (Real.exp_pos w).ne' hden.ne',
    Real.log_div one_ne_zero hden.ne', Real.log_one, Real.log_exp]
  ring

/-- Reaction-entropy product bound `entropyVar u m * (u * (1 - (u + m))) ≤ 1` for `0 < u`,
`0 ≤ m`, and `u + m < 1`. -/
theorem entropyVar_mul_reaction_le {u m : ℝ} (hu : 0 < u) (hm : 0 ≤ m) (hρ : u + m < 1) :
    entropyVar u m * (u * (1 - (u + m))) ≤ 1 := by
  have h1ρ : 0 < 1 - (u + m) := sub_pos.mpr hρ
  have hu1 : u ≤ 1 := by linarith
  have h1ρ1 : 1 - (u + m) ≤ 1 := by linarith
  have hterm1 : Real.log u * (u * (1 - (u + m))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hu.le hu1) (mul_pos hu h1ρ).le
  have hlog : -Real.log (1 - (u + m)) ≤ 1 / (1 - (u + m)) - 1 := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1ρ)
    rwa [one_div, Real.log_inv, ← one_div] at h
  have hx : (1 - (u + m)) * (-Real.log (1 - (u + m))) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlog h1ρ.le
    rw [mul_sub, mul_one_div_cancel h1ρ.ne', mul_one] at hmul
    linarith
  have hnn : 0 ≤ (1 - (u + m)) * (-Real.log (1 - (u + m))) :=
    mul_nonneg h1ρ.le (neg_nonneg.mpr (Real.log_nonpos h1ρ.le h1ρ1))
  have hterm2 : -Real.log (1 - (u + m)) * (u * (1 - (u + m))) ≤ 1 := by
    calc -Real.log (1 - (u + m)) * (u * (1 - (u + m)))
        = u * ((1 - (u + m)) * (-Real.log (1 - (u + m)))) := by ring
      _ ≤ 1 * 1 := mul_le_mul hu1 hx hnn zero_le_one
      _ = 1 := one_mul 1
  rw [entropyVar_def]
  linarith

end Entropy

end Papers.arxiv_2407_11228

end
