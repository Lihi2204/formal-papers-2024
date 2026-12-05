module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2408_04984.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Steady-State Functions and Simple-Root Oddness Lemma

Defines the auxiliary hyperbolas `g_1, g_2` and transformed kinetics `f_1, f_2, f_3` with their
inhibited peak thresholds `x_1^m, x_2^m`, provides their continuity, monotonicity, and derivative
APIs, and proves the general finiteness and odd-cardinality theorem `odd_ncard_zeros_of_simple`
for continuous functions changing sign with simple interior zeros.

## Main declarations

* `g1Fun`, `g2Fun`, `f1Fun`, `f2Fun`, `f3Fun`, `x1m`, `x2m`: auxiliary steady-state root
  functions and peak locations `x_1^m`, `x_2^m`.
* `continuousOn_gHyp`, `hasDerivAt_gHyp`, `gHyp_lt_D2`, `gHyp_strictMonoOn`, `gHyp_monotoneOn`,
  `continuousOn_affine_comp`, `hasDerivAt_affine_comp`: shared hyperbola and affine-composition
  calculus helpers, with specializations to `g1Fun`, `g2Fun`, `f1Fun`, `f2Fun`, and `f3Fun`.
* `odd_ncard_zeros_of_simple`: finiteness, odd cardinality, and negative-derivative root
  existence for simple interior zeros of `F ∈ C^0([a, b])` satisfying `F(a) > 0 > F(b)`.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2408_04984`:

* Section `\label{SecExisMulti}` (`HFH-24-08-09.tex`):
  * `\label{TabFunc2}`: `g1Fun`, `g2Fun`, `f1Fun`, `f2Fun`, `f3Fun`.
* Appendix `\label{AppProof}`:
  * `\label{lemH2}`, `\label{lemH3}` (peak thresholds and simple-zero counting tool): `x1m`, `x2m`,
    `odd_ncard_zeros_of_simple`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Filter Set Topology

/-! ## 1. Auxiliary Functions and Peak Thresholds -/

/-- Auxiliary hyperbola `g_1(x) := D_2 (x - X_1^{1*}) / x`. -/
noncomputable def g1Fun (op : SerialOpParams) (x11Star x : ℝ) : ℝ :=
  op.D₂ * ((x - x11Star) / x)

/-- Auxiliary hyperbola `g_2(x) := D_2 (x - X_2^{1*}) / x`. -/
noncomputable def g2Fun (op : SerialOpParams) (x21Star x : ℝ) : ℝ :=
  op.D₂ * ((x - x21Star) / x)

/-- Auxiliary function `f_1(x) := \mu_1(S_1^{in} - k_1 x)`. -/
noncomputable def f1Fun (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  μ₁ (op.s1In - sc.k₁ * x)

/-- Auxiliary function `f_2(x) := \mu_2(S_2^{in} - k_3 x)`. -/
noncomputable def f2Fun (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  μ₂ (op.s2In - sc.k₃ * x)

/-- Auxiliary function `f_3(x) := \mu_2(S_2^{in} + k_2 X_1^{2*} - k_3 x)`. -/
noncomputable def f3Fun (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ)
    (x12Star x : ℝ) : ℝ :=
  μ₂ (op.s2In + sc.k₂ * x12Star - sc.k₃ * x)

/-- Peak location `x_1^m := (S_2^{in} - S_2^m) / k_3` of `f_2`. -/
noncomputable def x1m (sc : StoichCoeffs) (op : SerialOpParams) (s₂m : ℝ) : ℝ :=
  (op.s2In - s₂m) / sc.k₃

/-- Peak location `x_2^m := (S_2^{in} + k_2 X_1^{2*} - S_2^m) / k_3` of `f_3`. -/
noncomputable def x2m (sc : StoichCoeffs) (op : SerialOpParams) (s₂m x12Star : ℝ) : ℝ :=
  (op.s2In + sc.k₂ * x12Star - s₂m) / sc.k₃

theorem g1Fun_def (op : SerialOpParams) (x11Star x : ℝ) :
    g1Fun op x11Star x = op.D₂ * ((x - x11Star) / x) := rfl
theorem g2Fun_def (op : SerialOpParams) (x21Star x : ℝ) :
    g2Fun op x21Star x = op.D₂ * ((x - x21Star) / x) := rfl
theorem f1Fun_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ : ℝ → ℝ) (x : ℝ) :
    f1Fun sc op μ₁ x = μ₁ (op.s1In - sc.k₁ * x) := rfl
theorem f2Fun_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (x : ℝ) :
    f2Fun sc op μ₂ x = μ₂ (op.s2In - sc.k₃ * x) := rfl
theorem f3Fun_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₂ : ℝ → ℝ) (x12Star x : ℝ) :
    f3Fun sc op μ₂ x12Star x = μ₂ (op.s2In + sc.k₂ * x12Star - sc.k₃ * x) := rfl
theorem x1m_def (sc : StoichCoeffs) (op : SerialOpParams) (s₂m : ℝ) :
    x1m sc op s₂m = (op.s2In - s₂m) / sc.k₃ := rfl
theorem x2m_def (sc : StoichCoeffs) (op : SerialOpParams) (s₂m x12Star : ℝ) :
    x2m sc op s₂m x12Star = (op.s2In + sc.k₂ * x12Star - s₂m) / sc.k₃ := rfl

/-! ## 2. Calculus Helpers for Hyperbolas and Affine Compositions -/

/-- Continuity of the hyperbola `x ↦ D₂ (x - x*) / x` on `(0, ∞)`. -/
theorem continuousOn_gHyp (op : SerialOpParams) (xStar : ℝ) :
    ContinuousOn (fun x ↦ op.D₂ * ((x - xStar) / x)) (Ioi 0) :=
  continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div continuousOn_id
    fun _ hx ↦ (mem_Ioi.mp hx).ne')

/-- Derivative `D₂ x* / x²` of `x ↦ D₂ (x - x*) / x` at `x > 0`. -/
theorem hasDerivAt_gHyp (op : SerialOpParams) (xStar : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ op.D₂ * ((t - xStar) / t)) (op.D₂ * xStar / x ^ 2) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t - xStar) / t) (xStar / x ^ 2) x := by
    have h1 := ((hasDerivAt_id' x).sub_const xStar).div (hasDerivAt_id' x) hx.ne'
    refine h1.congr_deriv ?_
    field_simp [hx.ne']; ring
  exact (hd.const_mul op.D₂).congr_deriv (by ring)

/-- Strict upper bound `D₂ (x - x*) / x < D₂` for `x* > 0` and `x > 0`. -/
theorem gHyp_lt_D2 (op : SerialOpParams) {xStar x : ℝ} (hxStar : 0 < xStar) (hx : 0 < x) :
    op.D₂ * ((x - xStar) / x) < op.D₂ := by
  rw [mul_lt_iff_lt_one_right op.D₂_pos, div_lt_one hx]
  linarith

/-- Strict monotonicity of `x ↦ D₂ (x - x*) / x` on `(0, ∞)` for `x* > 0`. -/
theorem gHyp_strictMonoOn (op : SerialOpParams) {xStar : ℝ} (hxStar : 0 < xStar) :
    StrictMonoOn (fun x ↦ op.D₂ * ((x - xStar) / x)) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := mem_Ioi.mp hx
  have hy' : 0 < y := mem_Ioi.mp hy
  rw [mul_lt_mul_iff_right₀ op.D₂_pos, div_lt_div_iff₀ hx' hy']
  nlinarith

/-- Non-strict monotonicity of `x ↦ D₂ (x - x*) / x` on `(0, ∞)` for `x* ≥ 0`. -/
theorem gHyp_monotoneOn (op : SerialOpParams) {xStar : ℝ} (hxStar : 0 ≤ xStar) :
    MonotoneOn (fun x ↦ op.D₂ * ((x - xStar) / x)) (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxStar.eq_or_lt with rfl | hpos
  · have hx' : (0 : ℝ) < x := mem_Ioi.mp hx
    have hy' : (0 : ℝ) < y := mem_Ioi.mp hy
    simp [hx'.ne', hy'.ne']
  · exact (gHyp_strictMonoOn op hpos).monotoneOn hx hy hxy

/-- Continuity of `x ↦ μ (c - k x)` on `[u, v]` when `μ` is continuous on `[0, ∞)` and
`0 ≤ c - k v` with `0 < k`. -/
theorem continuousOn_affine_comp {μ : ℝ → ℝ} (hcont : ContinuousOn μ (Ici 0))
    {c k u v : ℝ} (hu : 0 ≤ c - k * v) (hk : 0 < k) :
    ContinuousOn (fun x ↦ μ (c - k * x)) (Icc u v) := by
  refine hcont.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
  intro x hx
  exact mem_Ici.mpr (by nlinarith [hx.2])

/-- Derivative `-k μ'(c - k x)` of `x ↦ μ (c - k x)` when `0 < c - k x`. -/
theorem hasDerivAt_affine_comp {μ : ℝ → ℝ} (hderiv : ∀ s > 0, HasDerivAt μ (deriv μ s) s)
    {c k x : ℝ} (hs : 0 < c - k * x) :
    HasDerivAt (fun t ↦ μ (c - k * t)) (-k * deriv μ (c - k * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c - k * t) (-k) x := by
    simpa using ((hasDerivAt_id' x).const_mul k).const_sub c
  exact ((hderiv (c - k * x) hs).comp x h1).congr_deriv (by ring)

theorem hasDerivAt_g1Fun (op : SerialOpParams) (x11Star : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (g1Fun op x11Star) (op.D₂ * x11Star / x ^ 2) x :=
  hasDerivAt_gHyp op x11Star hx

theorem hasDerivAt_g2Fun (op : SerialOpParams) (x21Star : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (g2Fun op x21Star) (op.D₂ * x21Star / x ^ 2) x :=
  hasDerivAt_gHyp op x21Star hx

theorem hasDerivAt_f1Fun (sc : StoichCoeffs) (op : SerialOpParams) {μ₁ : ℝ → ℝ} {m₁ : ℝ}
    (h₁ : IsMonoGrowth μ₁ m₁) {x : ℝ} (hs : 0 < op.s1In - sc.k₁ * x) :
    HasDerivAt (f1Fun sc op μ₁) (-sc.k₁ * deriv μ₁ (op.s1In - sc.k₁ * x)) x :=
  hasDerivAt_affine_comp (fun _ hp ↦ h₁.hasDerivAt_of_pos hp) hs

theorem hasDerivAt_f2Fun (sc : StoichCoeffs) (op : SerialOpParams) {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : ℝ} (hs : 0 < op.s2In - sc.k₃ * x) :
    HasDerivAt (f2Fun sc op μ₂) (-sc.k₃ * deriv μ₂ (op.s2In - sc.k₃ * x)) x :=
  hasDerivAt_affine_comp (fun _ hp ↦ h₂.hasDerivAt_of_pos hp) hs

theorem hasDerivAt_f3Fun (sc : StoichCoeffs) (op : SerialOpParams) {μ₂ : ℝ → ℝ} {s₂m : ℝ}
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (x12Star : ℝ) {x : ℝ}
    (hs : 0 < op.s2In + sc.k₂ * x12Star - sc.k₃ * x) :
    HasDerivAt (f3Fun sc op μ₂ x12Star)
      (-sc.k₃ * deriv μ₂ (op.s2In + sc.k₂ * x12Star - sc.k₃ * x)) x :=
  hasDerivAt_affine_comp (fun _ hp ↦ h₂.hasDerivAt_of_pos hp) hs

/-! ## 3. Finiteness and Odd Zero Count for Simple Interior Zeros -/

private lemma eventually_sign_of_hasDerivAt_zero {F : ℝ → ℝ} {c d : ℝ}
    (hc : F c = 0) (hd : HasDerivAt F d c) (hdpos : 0 < d) :
    (∃ l < c, ∀ x ∈ Ico l c, F x < 0) ∧ (∃ u > c, ∀ x ∈ Ioc c u, 0 < F x) := by
  have hsl := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  have hl_mem : {x | 0 < slope F c x} ∈ 𝓝[<] c := hsl.1 (Ioi_mem_nhds hdpos)
  have hr_mem : {x | 0 < slope F c x} ∈ 𝓝[>] c := hsl.2 (Ioi_mem_nhds hdpos)
  obtain ⟨l, hlc, hl_sub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hl_mem
  obtain ⟨u, hcu, hr_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hr_mem
  refine ⟨⟨l, hlc, fun x hx ↦ ?_⟩, ⟨u, hcu, fun x hx ↦ ?_⟩⟩
  · have hpos : 0 < (F x - F c) / (x - c) := by
      simpa only [mem_ofPred_eq, slope_def_field] using hl_sub hx
    rw [hc, sub_zero] at hpos
    have hxc : x - c < 0 := sub_neg.mpr hx.2
    rcases div_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact False.elim (hxc.asymm h2)
    · exact h1
  · have hpos : 0 < (F x - F c) / (x - c) := by
      simpa only [mem_ofPred_eq, slope_def_field] using hr_sub hx
    rw [hc, sub_zero] at hpos
    have hxc : 0 < x - c := sub_pos.mpr hx.1
    rcases div_pos_iff.mp hpos with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact False.elim (hxc.asymm h2)

private lemma eventually_sign_of_hasDerivAt_zero_neg {F : ℝ → ℝ} {c d : ℝ}
    (hc : F c = 0) (hd : HasDerivAt F d c) (hdneg : d < 0) :
    (∃ l < c, ∀ x ∈ Ico l c, 0 < F x) ∧ (∃ u > c, ∀ x ∈ Ioc c u, F x < 0) := by
  have hc' : (-F) c = 0 := by simp [hc]
  have hd' : HasDerivAt (-F) (-d) c := hd.neg
  obtain ⟨⟨l, hlc, hl⟩, ⟨u, hcu, hu⟩⟩ :=
    eventually_sign_of_hasDerivAt_zero hc' hd' (neg_pos.mpr hdneg)
  exact ⟨⟨l, hlc, fun x hx ↦ neg_lt_zero.mp (hl x hx)⟩,
    ⟨u, hcu, fun x hx ↦ neg_pos.mp (hu x hx)⟩⟩

private lemma zeros_finite_of_simple {a b : ℝ} {F F' : ℝ → ℝ} (hab : a < b)
    (hcont : ContinuousOn F (Icc a b)) (ha : 0 < F a) (hb : F b < 0)
    (hderiv : ∀ x ∈ Ioo a b, F x = 0 → HasDerivAt F (F' x) x)
    (hne : ∀ x ∈ Ioo a b, F x = 0 → F' x ≠ 0) :
    {x ∈ Ioo a b | F x = 0}.Finite := by
  let Z : Set ℝ := {x ∈ Ioo a b | F x = 0}
  have hZ_eq : Z = Icc a b ∩ F ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨hx, hFx⟩; exact ⟨Ioo_subset_Icc_self hx, hFx⟩
    · rintro ⟨⟨hax, hxb⟩, hFx⟩
      have hx_eq0 : F x = 0 := hFx
      refine ⟨⟨lt_of_le_of_ne hax ?_, lt_of_le_of_ne hxb ?_⟩, hFx⟩
      · rintro rfl; exact ha.ne' hx_eq0
      · rintro rfl; exact hb.ne hx_eq0
  have hZ_comp : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset
      (hZ_eq ▸ hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      (fun _ hx ↦ Ioo_subset_Icc_self hx.1)
  have hnhds : ∀ c ∈ Z, ∃ U ∈ 𝓝 c, U ∩ Z ⊆ {c} := by
    intro c ⟨hc_mem, hc0⟩
    have hc_ne := hne c hc_mem hc0
    have hc_der := hderiv c hc_mem hc0
    rcases lt_or_gt_of_ne hc_ne with hdneg | hdpos
    · obtain ⟨⟨l, hlc, hl⟩, ⟨u, hcu, hu⟩⟩ :=
        eventually_sign_of_hasDerivAt_zero_neg hc0 hc_der hdneg
      refine ⟨Ioo l u, Ioo_mem_nhds hlc hcu, fun x ⟨hxU, hxZ⟩ ↦ ?_⟩
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · exact False.elim ((hl x ⟨hxU.1.le, hlt⟩).ne' hxZ.2)
      · rfl
      · exact False.elim ((hu x ⟨hgt, hxU.2.le⟩).ne hxZ.2)
    · obtain ⟨⟨l, hlc, hl⟩, ⟨u, hcu, hu⟩⟩ :=
        eventually_sign_of_hasDerivAt_zero hc0 hc_der hdpos
      refine ⟨Ioo l u, Ioo_mem_nhds hlc hcu, fun x ⟨hxU, hxZ⟩ ↦ ?_⟩
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · exact False.elim ((hl x ⟨hxU.1.le, hlt⟩).ne hxZ.2)
      · rfl
      · exact False.elim ((hu x ⟨hgt, hxU.2.le⟩).ne' hxZ.2)
  choose U hU_nhds hU_sub using hnhds
  obtain ⟨t, ht_sub, ht_cov⟩ :=
    hZ_comp.elim_nhds_subcover (fun c ↦ if hc : c ∈ Z then U c hc else univ)
      fun c hc ↦ by simp only [dite_eq_left hc]; exact hU_nhds c hc
  refine t.finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨c, hc_t, hxU⟩ := mem_iUnion₂.mp (ht_cov hx)
  have hcZ := ht_sub c hc_t
  rw [dite_eq_left hcZ] at hxU
  have heq : x = c := mem_singleton_iff.mp (hU_sub c hcZ ⟨hxU, hx⟩)
  exact heq ▸ hc_t

private lemma pos_of_continuousOn_no_zeros {u v : ℝ} {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc u v)) (hu : 0 < F u)
    (hno : ∀ x ∈ Ioc u v, F x ≠ 0) : ∀ x ∈ Icc u v, 0 < F x := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hux
  · exact hu
  · by_contra hle
    have hneg : F x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hno x ⟨hux, hx.2⟩)
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx.1
      (hcont.mono (Icc_subset_Icc le_rfl hx.2)) ⟨hneg.le, hu.le⟩
    have hzu : z ≠ u := fun h ↦ by rw [h] at hz0; exact hu.ne' hz0
    exact hno z ⟨lt_of_le_of_ne hz.1 hzu.symm, hz.2.trans hx.2⟩ hz0

private lemma neg_of_continuousOn_no_zeros {u v : ℝ} {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc u v)) (hu : F u < 0)
    (hno : ∀ x ∈ Ioc u v, F x ≠ 0) : ∀ x ∈ Icc u v, F x < 0 := by
  intro x hx
  have := pos_of_continuousOn_no_zeros hcont.neg (neg_pos.mpr hu)
    (fun z hz ↦ neg_ne_zero.mpr (hno z hz)) x hx
  exact neg_pos.mp this

private lemma odd_ncard_zeros_of_simple_aux {F F' : ℝ → ℝ} :
    ∀ n : ℕ, ∀ a b : ℝ, a < b → ContinuousOn F (Icc a b) → 0 < F a → F b < 0 →
      (∀ x ∈ Ioo a b, F x = 0 → HasDerivAt F (F' x) x) →
      (∀ x ∈ Ioo a b, F x = 0 → F' x ≠ 0) →
      {x ∈ Ioo a b | F x = 0}.ncard = n → Odd n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab hcont ha hb hderiv hne hcard
    let Z : Set ℝ := {x ∈ Ioo a b | F x = 0}
    have hfin : Z.Finite := zeros_finite_of_simple hab hcont ha hb hderiv hne
    have hZ_ne : Z.Nonempty := by
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
      refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hz0⟩
      · rintro rfl; exact ha.ne' hz0
      · rintro rfl; exact hb.ne hz0
    let S := hfin.toFinset
    have hS_ne : S.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
    let c₁ : ℝ := S.min' hS_ne
    have hc₁_mem : c₁ ∈ Z := (Set.Finite.mem_toFinset hfin).mp (S.min'_mem hS_ne)
    have hc₁_min : ∀ x ∈ Z, c₁ ≤ x := fun x hx ↦
      S.min'_le x ((Set.Finite.mem_toFinset hfin).mpr hx)
    have hno₁ : ∀ x ∈ Ioc a c₁, x < c₁ → F x ≠ 0 := fun x hx hxc hFx ↦
      not_le_of_gt hxc (hc₁_min x ⟨⟨hx.1, hxc.trans hc₁_mem.1.2⟩, hFx⟩)
    have hc₁_neg : F' c₁ < 0 := by
      rcases lt_or_gt_of_ne (hne c₁ hc₁_mem.1 hc₁_mem.2) with hlt | hgt
      · exact hlt
      · obtain ⟨⟨l, hlc, hl⟩, -⟩ :=
          eventually_sign_of_hasDerivAt_zero hc₁_mem.2 (hderiv c₁ hc₁_mem.1 hc₁_mem.2) hgt
        let y : ℝ := max a ((l + c₁) / 2)
        have hay : a ≤ y := le_max_left a _
        have hyc : y < c₁ := max_lt hc₁_mem.1.1 (by linarith)
        have hpos : 0 < F y := pos_of_continuousOn_no_zeros
          (hcont.mono (Icc_subset_Icc le_rfl (hyc.le.trans hc₁_mem.1.2.le))) ha
          (fun x hx ↦ hno₁ x ⟨hx.1, hx.2.trans hyc.le⟩ (hx.2.trans_lt hyc))
          y ⟨hay, le_rfl⟩
        have hneg : F y < 0 := hl y ⟨(le_max_right a _).trans' (by linarith), hyc⟩
        exact False.elim (hpos.asymm hneg)
    change Z.ncard = n at hcard
    by_cases hZ' : (Z \ {c₁}).Nonempty
    · have hfin' : (Z \ {c₁}).Finite := hfin.subset sdiff_subset
      let S' := hfin'.toFinset
      have hS'_ne : S'.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
      let c₂ : ℝ := S'.min' hS'_ne
      have hc₂_diff : c₂ ∈ Z \ {c₁} := (Set.Finite.mem_toFinset hfin').mp (S'.min'_mem hS'_ne)
      have hc₂_mem : c₂ ∈ Z := hc₂_diff.1
      have hc₁₂ : c₁ < c₂ := lt_of_le_of_ne (hc₁_min c₂ hc₂_mem) (Ne.symm hc₂_diff.2)
      have hno₂ : ∀ x ∈ Ioo c₁ c₂, F x ≠ 0 := fun x hx hFx ↦ by
        have hxZ' : x ∈ Z \ {c₁} :=
          ⟨⟨⟨hc₁_mem.1.1.trans hx.1, hx.2.trans hc₂_mem.1.2⟩, hFx⟩, hx.1.ne'⟩
        have hle : c₂ ≤ x := S'.min'_le x ((Set.Finite.mem_toFinset hfin').mpr hxZ')
        exact not_le_of_gt hx.2 hle
      obtain ⟨-, ⟨u₁, hc₁u, hu₁⟩⟩ :=
        eventually_sign_of_hasDerivAt_zero_neg hc₁_mem.2 (hderiv c₁ hc₁_mem.1 hc₁_mem.2) hc₁_neg
      let y₁ : ℝ := min ((c₁ + c₂) / 2) u₁
      have hc₁y₁ : c₁ < y₁ := lt_min (by linarith) hc₁u
      have hy₁c₂ : y₁ < c₂ := (min_le_left _ _).trans_lt (by linarith)
      have hFy₁ : F y₁ < 0 := hu₁ y₁ ⟨hc₁y₁, min_le_right _ _⟩
      have hc₂_pos : 0 < F' c₂ := by
        rcases lt_or_gt_of_ne (hne c₂ hc₂_mem.1 hc₂_mem.2) with hlt | hgt
        · obtain ⟨⟨l, hlc, hl⟩, -⟩ :=
            eventually_sign_of_hasDerivAt_zero_neg hc₂_mem.2 (hderiv c₂ hc₂_mem.1 hc₂_mem.2) hlt
          let y₂ : ℝ := max y₁ ((l + c₂) / 2)
          have hy₁y₂ : y₁ ≤ y₂ := le_max_left _ _
          have hy₂c₂ : y₂ < c₂ := max_lt hy₁c₂ (by linarith)
          have hneg : F y₂ < 0 := neg_of_continuousOn_no_zeros
            (hcont.mono (Icc_subset_Icc (hc₁_mem.1.1.le.trans hc₁y₁.le)
              (hy₂c₂.le.trans hc₂_mem.1.2.le)))
            hFy₁ (fun x hx ↦ hno₂ x ⟨hc₁y₁.trans hx.1, hx.2.trans_lt hy₂c₂⟩) y₂ ⟨hy₁y₂, le_rfl⟩
          have hpos : 0 < F y₂ := hl y₂ ⟨(le_max_right _ _).trans' (by linarith), hy₂c₂⟩
          exact False.elim (hneg.asymm hpos)
        · exact hgt
      obtain ⟨-, ⟨u₂, hc₂u, hu₂⟩⟩ :=
        eventually_sign_of_hasDerivAt_zero hc₂_mem.2 (hderiv c₂ hc₂_mem.1 hc₂_mem.2) hc₂_pos
      let a' : ℝ := min ((c₂ + b) / 2) u₂
      have hc₂a' : c₂ < a' := lt_min (by linarith [hc₂_mem.1.2]) hc₂u
      have ha'b : a' < b := (min_le_left _ _).trans_lt (by linarith [hc₂_mem.1.2])
      have hFa' : 0 < F a' := hu₂ a' ⟨hc₂a', min_le_right _ _⟩
      let Z' : Set ℝ := {x ∈ Ioo a' b | F x = 0}
      have hZ'_eq : Z' = (Z \ {c₁}) \ {c₂} := by
        ext x
        constructor
        · rintro ⟨hx, hFx⟩
          have ha'x : a < x := hc₁_mem.1.1.trans (hc₁₂.trans (hc₂a'.trans hx.1))
          have hxc₁ : x ≠ c₁ := (hc₁₂.trans (hc₂a'.trans hx.1)).ne'
          have hxc₂ : x ≠ c₂ := (hc₂a'.trans hx.1).ne'
          exact ⟨⟨⟨⟨ha'x, hx.2⟩, hFx⟩, hxc₁⟩, hxc₂⟩
        · rintro ⟨⟨⟨hxZ, hFx⟩, hxc₁⟩, hxc₂⟩
          have hx_mem : x ∈ Z \ {c₁} := ⟨⟨hxZ, hFx⟩, hxc₁⟩
          have hc₂x : c₂ < x := lt_of_le_of_ne
            (S'.min'_le x ((Set.Finite.mem_toFinset hfin').mpr hx_mem)) (Ne.symm hxc₂)
          have ha'x : a' < x := by
            by_contra hle
            have hFx0 : 0 < F x := hu₂ x ⟨hc₂x, (not_lt.mp hle).trans (min_le_right _ _)⟩
            exact hFx0.ne' hFx
          exact ⟨⟨ha'x, hxZ.2⟩, hFx⟩
      have hc12_card : (Z \ {c₁}).ncard + 1 = Z.ncard :=
        Set.ncard_sdiff_singleton_add_one hc₁_mem hfin
      have hc2_card : ((Z \ {c₁}) \ {c₂}).ncard + 1 = (Z \ {c₁}).ncard :=
        Set.ncard_sdiff_singleton_add_one hc₂_diff hfin'
      have hm_lt : Z'.ncard < n := by rw [hZ'_eq]; omega
      have hodd' : Odd Z'.ncard := ih Z'.ncard hm_lt a' b ha'b
        (hcont.mono (Icc_subset_Icc (hc₁_mem.1.1.le.trans (hc₁₂.le.trans hc₂a'.le)) le_rfl))
        hFa' hb
        (fun x hx ↦ hderiv x ⟨hc₁_mem.1.1.trans (hc₁₂.trans (hc₂a'.trans hx.1)), hx.2⟩)
        (fun x hx ↦ hne x ⟨hc₁_mem.1.1.trans (hc₁₂.trans (hc₂a'.trans hx.1)), hx.2⟩) rfl
      have hneq : n = Z'.ncard + 2 := by rw [hZ'_eq]; omega
      rw [hneq]
      exact hodd'.add_even (by decide)
    · rw [Set.not_nonempty_iff_eq_empty] at hZ'
      have hZ_sing : Z = {c₁} := by
        ext x
        constructor
        · intro hx
          by_contra hne'
          have hmem : x ∈ Z \ {c₁} := ⟨hx, hne'⟩
          rw [hZ'] at hmem; exact hmem
        · intro hx; rw [mem_singleton_iff.mp hx]; exact hc₁_mem
      have hn1 : n = 1 := by rw [← hcard, hZ_sing, Set.ncard_singleton]
      rw [hn1]; exact odd_one

/-- On `[a, b]` with `F a > 0 > F b`, if `F` is continuous on `[a, b]` and every interior root is
simple (`F'(x) ≠ 0`), then the set of interior roots is finite of odd cardinality, and at least
one root satisfies `F'(x) < 0`. -/
theorem odd_ncard_zeros_of_simple {a b : ℝ} {F F' : ℝ → ℝ} (hab : a < b)
    (hcont : ContinuousOn F (Icc a b)) (ha : 0 < F a) (hb : F b < 0)
    (hderiv : ∀ x ∈ Ioo a b, F x = 0 → HasDerivAt F (F' x) x)
    (hne : ∀ x ∈ Ioo a b, F x = 0 → F' x ≠ 0) :
    {x ∈ Ioo a b | F x = 0}.Finite ∧ Odd {x ∈ Ioo a b | F x = 0}.ncard ∧
      ∃ x ∈ Ioo a b, F x = 0 ∧ F' x < 0 := by
  have hfin := zeros_finite_of_simple hab hcont ha hb hderiv hne
  have hodd := odd_ncard_zeros_of_simple_aux _ a b hab hcont ha hb hderiv hne rfl
  let Z : Set ℝ := {x ∈ Ioo a b | F x = 0}
  have hZ_ne : Z.Nonempty := by
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
    refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hz0⟩
    · rintro rfl; exact ha.ne' hz0
    · rintro rfl; exact hb.ne hz0
  let S := hfin.toFinset
  have hS_ne : S.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
  let c₁ : ℝ := S.min' hS_ne
  have hc₁_mem : c₁ ∈ Z := (Set.Finite.mem_toFinset hfin).mp (S.min'_mem hS_ne)
  have hc₁_min : ∀ x ∈ Z, c₁ ≤ x := fun x hx ↦
    S.min'_le x ((Set.Finite.mem_toFinset hfin).mpr hx)
  have hno₁ : ∀ x ∈ Ioc a c₁, x < c₁ → F x ≠ 0 := fun x hx hxc hFx ↦
    not_le_of_gt hxc (hc₁_min x ⟨⟨hx.1, hxc.trans hc₁_mem.1.2⟩, hFx⟩)
  have hc₁_neg : F' c₁ < 0 := by
    rcases lt_or_gt_of_ne (hne c₁ hc₁_mem.1 hc₁_mem.2) with hlt | hgt
    · exact hlt
    · obtain ⟨⟨l, hlc, hl⟩, -⟩ :=
        eventually_sign_of_hasDerivAt_zero hc₁_mem.2 (hderiv c₁ hc₁_mem.1 hc₁_mem.2) hgt
      let y : ℝ := max a ((l + c₁) / 2)
      have hay : a ≤ y := le_max_left a _
      have hyc : y < c₁ := max_lt hc₁_mem.1.1 (by linarith)
      have hpos : 0 < F y := pos_of_continuousOn_no_zeros
        (hcont.mono (Icc_subset_Icc le_rfl (hyc.le.trans hc₁_mem.1.2.le))) ha
        (fun x hx ↦ hno₁ x ⟨hx.1, hx.2.trans hyc.le⟩ (hx.2.trans_lt hyc)) y ⟨hay, le_rfl⟩
      have hneg : F y < 0 := hl y ⟨(le_max_right a _).trans' (by linarith), hyc⟩
      exact False.elim (hpos.asymm hneg)
  exact ⟨hfin, hodd, c₁, hc₁_mem.1, hc₁_mem.2, hc₁_neg⟩

end Papers.arxiv_2408_04984
