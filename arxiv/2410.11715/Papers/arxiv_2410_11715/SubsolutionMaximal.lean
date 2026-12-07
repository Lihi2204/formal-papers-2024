module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2410_11715.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximal and Caccioppoli Energy Inequalities for Heat Subsolutions on Graphs

This module formalizes Subsection 3.1 and the smooth positive-part ramp approximations of
Subsection 3.2 of Christian Rose, *Gaussian upper heat kernel bounds and Faber-Krahn inequalities
on graphs* (`arXiv:2410.11715v2`), deriving convex compositions, Keller-Rose maximal differential
inequalities, and integrated Caccioppoli energy estimates for regularized positive parts of heat
subsolutions on locally finite weighted graphs, together with integer-lattice counterexamples
documenting three minor source adjustments, under standard Lean axioms.

## Main declarations

- **Convex composition of subsolutions**:
  `Papers.arxiv_2410_11715.comp_posPart_sub_eq`,
  `Papers.arxiv_2410_11715.isHeatSubsolutionOn_comp_sub`,
  `Papers.arxiv_2410_11715.isHeatSubsolutionOn_comp_posPart_sub`.
- **Maximal and Caccioppoli differential/energy inequalities**:
  `Papers.arxiv_2410_11715.caccioppoli_deriv_subsolution`,
  `Papers.arxiv_2410_11715.prop_KRa_subsolution`,
  `Papers.arxiv_2410_11715.maximal_ineq_comp_sub`,
  `Papers.arxiv_2410_11715.timeCutoff`,
  `Papers.arxiv_2410_11715.continuous_timeCutoff`,
  `Papers.arxiv_2410_11715.caccioppoli_energy_estimate`,
  `Papers.arxiv_2410_11715.energy_estimate_comp_sub`.
- **Smooth convex positive-part approximations**:
  `Papers.arxiv_2410_11715.posPartApprox`,
  `Papers.arxiv_2410_11715.posPartApprox_spec`,
  `Papers.arxiv_2410_11715.sq_posPart_sub_posPartApprox_le`.
- **Source-errata counterexamples on $\mathbb{Z}$**:
  `Papers.arxiv_2410_11715.exists_counterexample_lem_ffunctions_int`,
  `Papers.arxiv_2410_11715.exists_counterexample_prop_KRa_neg_int`,
  `Papers.arxiv_2410_11715.exists_counterexample_lem_energyestimate_linear_sup_int`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.11715v2`), Subsection 3.1
(`main.tex:837–1027`) and the smooth ramp approximation
$(F_k)_{k \in \mathbb{N}}$ used in Subsection 3.2 (`main.tex:1049–1051`, `1102–1104`).

## Formalization Notes

In `arXiv:2410.11715v2`, three hypotheses or exponents in Subsection 3.1 require minor
adjustments, none of which alter the constants of Subsection 3.2 or Subsection 3.3 (where the
test functions $F_k$ are convex and satisfy $\sup_{\mathbb{R}} F_k' \le 1$, and $F_k \ge 0$):
1. Lemma 3.1 (`main.tex:840–887`) states $F' \ge 0$ and infers in its proof (`main.tex:865`)
   that $F_\varepsilon$ is convex; adding convexity of $F$ (`ConvexOn ℝ Set.univ F`) restores the
   discrete Jensen/subgradient step, whereas a non-convex monotone $C^1$ ramp on $\mathbb{Z}$
   provides a counterexample (`exists_counterexample_lem_ffunctions_int`).
2. Proposition 3.2 (`main.tex:894–905`) omits $v \ge 0$ on the heat subsolution $v$ and writes
   $2 \eta_t \partial_t \eta_t$ on the right-hand side for its spatial supremum over $B$; a
   spatially constant negative subsolution on $\mathbb{Z}$ violates the inequality without
   $v \ge 0$ (`exists_counterexample_prop_KRa_neg_int`).
3. Lemmas 3.3 and 3.4 (`main.tex:909–995`) write $\sup_{\mathbb{R}} F'$ rather than
   $(\sup_{\mathbb{R}} F')^2$ when squaring the pointwise bound $F((u_t - \varepsilon)_+) \le
   (\sup_{\mathbb{R}} F') (u_t - \varepsilon)_+$; scaling $F$ on $\mathbb{Z}$ refutes the linear
   factor (`exists_counterexample_lem_energyestimate_linear_sup_int`).
-/

public section

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Smooth Spline, Convexity, and Integer-Lattice Helpers -/

private lemma hasDerivAt_threePiece {c L m₀ : ℝ} (hc : 0 < c) {g g' : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg0 : g 0 = 0) (hg'0 : g' 0 = 0)
    (hgc : g c = L) (hg'c : g' c = m₀) (x : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ 0 then 0 else if s ≤ c then g s else L + m₀ * (s - c))
      (if x ≤ 0 then 0 else if x ≤ c then g' x else m₀) x := by
  have hlin : ∀ s, HasDerivAt (fun t ↦ L + m₀ * (t - c)) m₀ s := fun s ↦ by
    simpa using (((hasDerivAt_id s).sub_const c).const_mul m₀).const_add L
  rcases lt_trichotomy x 0 with hx0 | rfl | hxpos
  · simp only [hx0.le, ↓reduceIte]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx0] with s hs
    simp [hs.le]
  · simp only [le_rfl, ↓reduceIte, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr (fun s hs ↦ ?_) (by simp)
      simp [Set.mem_Iic.mp hs]
    · have h0 : HasDerivWithinAt g 0 (Set.Ici 0) 0 := by simpa [hg'0] using (hg 0).hasDerivWithinAt
      refine h0.congr_of_eventuallyEq ?_ (by simp [hg0])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hc)] with s hs0 hsc
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hs0) with rfl | hspos
      · simp [hg0]
      · simp [not_le.mpr hspos, (Set.mem_Iio.mp hsc).le]
  · rcases lt_trichotomy x c with hxc | hxeq | hcx
    · simp only [not_le.mpr hxpos, hxc.le, ↓reduceIte]
      refine (hg x).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hxpos, gt_mem_nhds hxc] with s hs0 hsc
      simp [not_le.mpr hs0, hsc.le]
    · subst hxeq
      simp only [not_le.mpr hc, le_rfl, ↓reduceIte, hg'c, ← hasDerivWithinAt_univ,
        ← Set.Iic_union_Ici (a := x)]
      have hl : HasDerivWithinAt
          (fun s ↦ if s ≤ 0 then 0 else if s ≤ x then g s else L + m₀ * (s - x))
          m₀ (Set.Iic x) x := by
        have hc_left : HasDerivWithinAt g m₀ (Set.Iic x) x := by
          simpa [hg'c] using (hg x).hasDerivWithinAt
        refine hc_left.congr_of_eventuallyEq ?_ (by simp [not_le.mpr hc])
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hc)] with s hsc hs0
        simp [not_le.mpr hs0, Set.mem_Iic.mp hsc]
      have hr : HasDerivWithinAt
          (fun s ↦ if s ≤ 0 then 0 else if s ≤ x then g s else L + m₀ * (s - x))
          m₀ (Set.Ici x) x := by
        refine (hlin x).hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [not_le.mpr hc, hgc])
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hgt
        · simp [not_le.mpr hc, hgc]
        · simp [not_le.mpr (hc.trans hgt), not_le.mpr hgt]
      exact hl.union hr
    · simp only [not_le.mpr hxpos, not_le.mpr hcx, ↓reduceIte]
      refine (hlin x).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hcx] with s hsc
      simp [not_le.mpr (hc.trans hsc), not_le.mpr hsc]

private lemma contDiff_threePiece {c L m₀ : ℝ} (hc : 0 < c) {g g' : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg'_cont : Continuous g') (hg0 : g 0 = 0)
    (hg'0 : g' 0 = 0) (hgc : g c = L) (hg'c : g' c = m₀) :
    let f := fun s ↦ if s ≤ 0 then 0 else if s ≤ c then g s else L + m₀ * (s - c)
    let f' := fun s ↦ if s ≤ 0 then 0 else if s ≤ c then g' s else m₀
    ContDiff ℝ 1 f ∧ deriv f = f' := by
  intro f f'
  have hd : ∀ x, HasDerivAt f (f' x) x := hasDerivAt_threePiece hc hg hg0 hg'0 hgc hg'c
  have hderiv : deriv f = f' := funext fun x ↦ (hd x).deriv
  have hinner : Continuous (fun s ↦ if s ≤ c then g' s else m₀) :=
    hg'_cont.if_le continuous_const continuous_id continuous_const fun s hs ↦ hs ▸ hg'c
  have hf'_cont : Continuous f' :=
    continuous_const.if_le hinner continuous_id continuous_const fun s hs ↦ by
      simp [hs, hc.le, hg'0]
  exact ⟨contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, hderiv ▸ hf'_cont⟩, hderiv⟩

private lemma convex_sub_le_deriv_mul {F : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ F)
    (hdiff : Differentiable ℝ F) (a₀ b₀ : ℝ) :
    F b₀ - F a₀ ≤ deriv F b₀ * (b₀ - a₀) := by
  rcases lt_trichotomy a₀ b₀ with hab | rfl | hba
  · have hsl := hconv.slope_le_deriv trivial trivial hab (hdiff b₀)
    rwa [slope_def_field, div_le_iff₀ (sub_pos.mpr hab)] at hsl
  · simp
  · have hsl := hconv.deriv_le_slope trivial trivial hba (hdiff b₀)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hba)] at hsl
    linarith

private lemma convex_nonneg_and_le_mul_posPart {F : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ F)
    (hdiff : Differentiable ℝ F) (hF0 : ∀ s ≤ 0, F s = 0) (hF'_nonneg : ∀ s, 0 ≤ deriv F s)
    {M : ℝ} (hM : ∀ s, deriv F s ≤ M) (s : ℝ) :
    0 ≤ F s ∧ F s ≤ M * max s 0 := by
  rcases le_or_gt s 0 with hs | hs
  · simp [hF0 s hs, max_eq_right hs]
  · have h0 : F 0 = 0 := hF0 0 le_rfl
    have hlow := convex_sub_le_deriv_mul hconv hdiff s 0
    have hup := convex_sub_le_deriv_mul hconv hdiff 0 s
    rw [h0] at hlow hup
    have hnonpos : deriv F 0 * (0 - s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hF'_nonneg 0) (by linarith)
    have hmul : deriv F s * (s - 0) ≤ M * max s 0 := by
      rw [sub_zero, max_eq_left hs.le]
      exact mul_le_mul_of_nonneg_right (hM s) hs.le
    exact ⟨by linarith, by linarith⟩

private lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivWithinAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {A : Set ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) A t) :
    HasDerivWithinAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) A t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t A (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) t := by
  simp only [← hasDerivWithinAt_univ] at hf ⊢
  exact hasDerivWithinAt_finset_sum s hf

private lemma int_origin_cutoff_spec :
    let B : Finset ℤ := {-1, 0, 1}
    let φ : ℤ → ℝ := Set.indicator ({0} : Set ℤ) 1
    (∀ x, 0 ≤ φ x) ∧
    (∀ x, φ x ≤ Set.indicator (combInterior intGraphWeight (B : Set ℤ)) 1 x) ∧
    setSup (pointwiseGradSq intGraphWeight (fun _ ↦ 1) φ) Set.univ ≤ 1 := by
  intro B φ
  have h0int : (0 : ℤ) ∈ combInterior intGraphWeight (B : Set ℤ) := by
    refine ⟨by simp [B], fun y hy ↦ ?_⟩
    simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hy
    have hne : |0 - y| ≠ 1 := by
      intro habs; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at habs; omega
    rw [intGraphWeight_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ by dsimp only [φ]; by_cases hx : x = 0 <;> simp [hx]
  have hφB : ∀ x, φ x ≤ Set.indicator (combInterior intGraphWeight (B : Set ℤ)) 1 x :=
    fun x ↦ Set.indicator_le_indicator_of_subset (Set.singleton_subset_iff.mpr h0int)
      (fun _ ↦ zero_le_one) x
  refine ⟨hφ0, hφB, ?_⟩
  rw [setSup_def]
  refine csSup_le ⟨|pointwiseGradSq intGraphWeight (fun _ ↦ 1) φ 0|, ⟨0, trivial, rfl⟩⟩ ?_
  rintro _ ⟨z, _, rfl⟩
  dsimp only
  have hnn := pointwiseGradSq_nonneg isGraphWeight_intGraphWeight (fun _ ↦ zero_le_one) φ z
  have hφ1 : ∀ w, φ w ≤ 1 := fun w ↦ by dsimp only [φ]; by_cases hw : w = 0 <;> simp [hw]
  rw [abs_of_nonneg hnn, pointwiseGradSq_apply, inv_one, one_mul]
  have hterm : ∀ y, intGraphWeight z y * (φ z - φ y) ^ 2 ≤ intGraphWeight z y * 1 := fun y ↦
    mul_le_mul_of_nonneg_left (by nlinarith [hφ0 z, hφ1 z, hφ0 y, hφ1 y])
      (isGraphWeight_intGraphWeight.nonneg z y)
  have hsum_lhs : Summable fun y ↦ intGraphWeight z y * (φ z - φ y) ^ 2 :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (isGraphWeight_intGraphWeight.nonneg z y) (sq_nonneg _))
      hterm ((isGraphWeight_intGraphWeight.summable z).mul_right 1)
  calc (∑' y, intGraphWeight z y * (φ z - φ y) ^ 2)
      ≤ ∑' y, intGraphWeight z y * 1 :=
        hsum_lhs.tsum_le_tsum hterm ((isGraphWeight_intGraphWeight.summable z).mul_right 1)
    _ = weightedDegree intGraphWeight z := by simp [weightedDegree_def]
    _ = 1 := weightedDegree_intGraphWeight z

/-! ### Subsection 3.1: Maximal and Energy Inequalities + Counterexamples on $\mathbb{Z}$ -/

section MaximalAndEnergy

variable {X : Type*}

/-- Vanishing of $F$ on $(-\infty, 0]$ identifies $F((s - \varepsilon)_+)$ with
$F(s - \varepsilon)$ for all $s, \varepsilon \in \mathbb{R}$. -/
theorem comp_posPart_sub_eq {F : ℝ → ℝ} (hF0 : ∀ s ≤ 0, F s = 0)
    (s ε : ℝ) : F (max (s - ε) 0) = F (s - ε) := by
  rcases le_or_gt (s - ε) 0 with h | h
  · rw [max_eq_right h, hF0 0 le_rfl, hF0 (s - ε) h]
  · rw [max_eq_left h.le]

/-- **Convex Composition of Heat Subsolutions**: if $F \in C^1(\mathbb{R})$ is convex on
$\mathbb{R}$ with $F'|_\mathbb{R} \ge 0$ and $u$ is a heat subsolution on $[T_1, T_2] \times B$,
then $(t, x) \mapsto F(u_t(x) - \varepsilon)$ is a heat subsolution on $[T_1, T_2] \times B$. -/
theorem isHeatSubsolutionOn_comp_sub {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : IsVertexMeasure m)
    {T₁ T₂ : ℝ} {B : Set X} {u : ℝ → X → ℝ} (hu : IsHeatSubsolutionOn b m T₁ T₂ B u)
    {F : ℝ → ℝ} (hF_reg : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hF'_nonneg : ∀ s, 0 ≤ deriv F s) (ε : ℝ) :
    IsHeatSubsolutionOn b m T₁ T₂ B (fun t x ↦ F (u t x - ε)) := by
  obtain ⟨hF_diff, hF'_cont⟩ := contDiff_one_iff_deriv.mp hF_reg
  refine ⟨fun x ↦ hF_diff.continuous.comp_continuousOn ((hu.1 x).sub continuousOn_const),
    fun x hx ↦ ?_⟩
  obtain ⟨u', hc, hd, hsub⟩ := hu.2 x hx
  refine ⟨fun t ↦ deriv F (u t x - ε) * u' t,
    (hF'_cont.comp_continuousOn ((hu.1 x).sub continuousOn_const)).mul hc,
    fun t ht ↦ ((hF_diff (u t x - ε)).hasDerivAt).comp t ((hd t ht).sub_const ε),
    fun t ht ↦ ?_⟩
  have hlap : weightedFormalLaplacian b m (fun y ↦ F (u t y - ε)) x ≤
      deriv F (u t x - ε) * weightedFormalLaplacian b m (u t) x := by
    rw [weightedFormalLaplacian_eq_sum_toFinset hfin,
      weightedFormalLaplacian_eq_sum_toFinset hfin,
      ← mul_assoc, mul_comm (deriv F (u t x - ε)) (m x)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hm.nonneg x))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hcvx := convex_sub_le_deriv_mul hF_conv hF_diff (u t y - ε) (u t x - ε)
    have hmul := mul_le_mul_of_nonneg_left hcvx (hb.nonneg x y)
    linarith [show b x y * (deriv F (u t x - ε) * (u t x - ε - (u t y - ε))) =
      deriv F (u t x - ε) * (b x y * (u t x - u t y)) by ring]
  have hprod : deriv F (u t x - ε) * (u' t + weightedFormalLaplacian b m (u t) x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hF'_nonneg (u t x - ε)) (hsub t ht)
  linarith

/-- Positive-part reformulation of `isHeatSubsolutionOn_comp_sub` when $F|_{(-\infty, 0]} = 0$. -/
theorem isHeatSubsolutionOn_comp_posPart_sub {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : IsVertexMeasure m)
    {T₁ T₂ : ℝ} {B : Set X} {u : ℝ → X → ℝ} (hu : IsHeatSubsolutionOn b m T₁ T₂ B u)
    {F : ℝ → ℝ} (hF_reg : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hF0 : ∀ s ≤ 0, F s = 0) (hF'_nonneg : ∀ s, 0 ≤ deriv F s) (ε : ℝ) :
    IsHeatSubsolutionOn b m T₁ T₂ B (fun t x ↦ F (max (u t x - ε) 0)) := by
  simpa only [comp_posPart_sub_eq hF0] using
    isHeatSubsolutionOn_comp_sub hb hfin hm hu hF_reg hF_conv hF'_nonneg ε

/-- **Counterexample on $\mathbb{Z}$ without convexity of $F$**: on the integer lattice
$(\mathbb{Z}, \mathrm{intGraphWeight}, 1)$ (`isIntrinsicPathMetric_int_counting`), there exist a
finite nonempty $B \subseteq \mathbb{Z}$, $T_1 < T_2$, a non-negative heat subsolution $u$ on
$[T_1, T_2] \times B$, and a monotone $F \in C^1(\mathbb{R})$ with $F|_{(-\infty, 0]} = 0$ and
$0 \le F' \le M$ such that $F \circ (u - \varepsilon)_+$ is **not** a heat subsolution. -/
theorem exists_counterexample_lem_ffunctions_int :
    ∃ (B : Finset ℤ) (T₁ T₂ : ℝ) (u : ℝ → ℤ → ℝ) (F : ℝ → ℝ) (M ε : ℝ),
      T₁ < T₂ ∧ B.Nonempty ∧
      (∀ t ∈ Set.Icc T₁ T₂, ∀ x : ℤ, 0 ≤ u t x) ∧
      IsHeatSubsolutionOn intGraphWeight (fun _ ↦ 1) T₁ T₂ (B : Set ℤ) u ∧
      ContDiff ℝ 1 F ∧ (∀ s ≤ 0, F s = 0) ∧ (∀ s, 0 ≤ deriv F s) ∧
      0 ≤ M ∧ (∀ s, deriv F s ≤ M) ∧ 0 ≤ ε ∧
      ¬ IsHeatSubsolutionOn intGraphWeight (fun _ ↦ 1) T₁ T₂ (B : Set ℤ)
          (fun t x ↦ F (max (u t x - ε) 0)) := by
  let g : ℝ → ℝ := fun s ↦ 3 * s ^ 2 - 2 * s ^ 3
  let g' : ℝ → ℝ := fun s ↦ 6 * s - 6 * s ^ 2
  have hg : ∀ s, HasDerivAt g (g' s) s := fun s ↦
    (((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2)).congr_deriv
      (by dsimp [g']; ring)
  obtain ⟨hF_reg, hF_deriv⟩ := contDiff_threePiece zero_lt_one hg (by fun_prop)
    (by simp [g]) (by simp [g']) (show g 1 = 1 by norm_num [g]) (show g' 1 = 0 by norm_num [g'])
  let F : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else if s ≤ 1 then g s else 1 + 0 * (s - 1)
  let u : ℝ → ℤ → ℝ := fun t k ↦ if k = 0 then 2 - 3 * t else 0
  have hlap_int : ∀ f : ℤ → ℝ,
      weightedFormalLaplacian intGraphWeight (fun _ ↦ 1) f 0 =
        (1 / 2) * (f 0 - f (-1)) + (1 / 2) * (f 0 - f 1) := fun f ↦ by
    rw [weightedFormalLaplacian_apply, inv_one, one_mul, formalLaplacian_def,
      tsum_eq_sum (s := ({-1, 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
      simp [intGraphWeight_def]
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hne : |0 - k| ≠ 1 := by
        intro habs; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at habs; omega
      rw [intGraphWeight_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul]
  refine ⟨{0}, 0, 1 / 10, u, F, 3 / 2, 0, by norm_num, Finset.singleton_nonempty 0,
    fun t ht k ↦ by dsimp only [u]; split_ifs <;> linarith [ht.2], ?_, hF_reg,
    fun s hs ↦ by simp [F, hs], fun s ↦ ?_, by norm_num, fun s ↦ ?_, le_rfl, ?_⟩
  · refine ⟨fun k ↦ by
      dsimp only [u]; split_ifs
      · exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
      · exact continuousOn_const, fun x hx ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_singleton] at hx; subst hx
    refine ⟨fun _ ↦ -3, continuousOn_const, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · simpa [u] using ((hasDerivAt_id t).const_mul (3 : ℝ)).const_sub 2
    · rw [hlap_int (u t)]; dsimp only [u]; norm_num; linarith [ht.1]
  · rw [hF_deriv]; dsimp only
    split_ifs with h1 h2
    · norm_num
    · have hs0 : 0 < s := not_le.mp h1; dsimp only [g']; nlinarith
    · norm_num
  · rw [hF_deriv]; dsimp only
    split_ifs with h1 h2
    · norm_num
    · dsimp only [g']; nlinarith [sq_nonneg (s - 1 / 2)]
    · norm_num
  · intro hbad
    obtain ⟨v', _, hvd, hvsub⟩ := hbad.2 0 (by simp)
    have ht : (1 / 20 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 10) := by norm_num
    have hconst : HasDerivAt (fun s ↦ F (max (u s 0 - 0) 0)) 0 (1 / 20) := by
      refine (hasDerivAt_const (1 / 20 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20)
        (by norm_num : (1 / 20 : ℝ) < 1 / 10)] with s hs
      have hu1 : 1 < u s 0 := by dsimp [u]; linarith [hs.2]
      simp [F, max_eq_left (zero_le_one.trans hu1.le), not_le.mpr (zero_lt_one.trans hu1),
        not_le.mpr hu1]
    have hv'0 : v' (1 / 20) = 0 := (hvd (1 / 20) ht).unique hconst
    have hlap1 : weightedFormalLaplacian intGraphWeight (fun _ ↦ 1)
        (fun k ↦ F (max (u (1 / 20) k - 0) 0)) 0 = 1 := by
      rw [hlap_int]
      have h0 : F (max (u (1 / 20) 0 - 0) 0) = 1 := by dsimp [u, F]; norm_num
      have hm1 : F (max (u (1 / 20) (-1) - 0) 0) = 0 := by dsimp [u, F]; norm_num
      have hp1 : F (max (u (1 / 20) 1 - 0) 0) = 0 := by dsimp [u, F]; norm_num
      rw [h0, hm1, hp1]; norm_num
    linarith [hvsub (1 / 20) ⟨ht.1.le, ht.2.le⟩]

/-! #### Combinatorial-Interior Support Helpers and Sharp Discrete Caccioppoli Inequality -/

private lemma cutoff_eq_zero_of_notMem_combInterior {B : Finset X} {b : X → X → ℝ} {φ : X → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x)
    {x : X} (hx : x ∉ combInterior b (B : Set X)) : φ x = 0 :=
  le_antisymm (by simpa [Set.indicator_of_notMem hx] using hφB x) (hφ0 x)

private lemma cutoff_le_one {B : Finset X} {b : X → X → ℝ} {φ : X → ℝ}
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x) (x : X) : φ x ≤ 1 := by
  refine (hφB x).trans ?_
  by_cases hx : x ∈ combInterior b (B : Set X) <;> simp [hx]

private lemma edge_zero_or_cutoff_zero {B : Finset X} {b : X → X → ℝ} (hb : IsGraphWeight b)
    {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x)
    {x y : X} (hxy : (x, y) ∉ B ×ˢ B) : b x y = 0 ∨ (φ x = 0 ∧ φ y = 0) := by
  by_cases hbx : b x y = 0
  · exact Or.inl hbx
  · refine Or.inr ⟨cutoff_eq_zero_of_notMem_combInterior hφ0 hφB fun hx ↦ hbx ?_,
      cutoff_eq_zero_of_notMem_combInterior hφ0 hφB fun hy ↦ ?_⟩
    · exact hx.2 y fun hyB ↦ hxy (Finset.mem_product.mpr ⟨hx.1, hyB⟩)
    · rw [hb.symm x y] at hbx
      exact hbx (hy.2 x fun hxB ↦ hxy (Finset.mem_product.mpr ⟨hxB, hy.1⟩))

private lemma pointwiseGradSq_cutoff_eq_zero_of_notMem {B : Finset X} {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x) (c : ℝ)
    {x : X} (hx : x ∉ B) : pointwiseGradSq b m (fun z ↦ c * φ z) x = 0 := by
  have hzero : ∀ y : X, b x y * (c * φ x - c * φ y) ^ 2 = 0 := fun y ↦ by
    rcases edge_zero_or_cutoff_zero hb hφ0 hφB (x := x) (y := y)
        (fun h ↦ hx (Finset.mem_product.mp h).1) with hb0 | ⟨h0x, h0y⟩
    · simp [hb0]
    · simp [h0x, h0y]
  rw [pointwiseGradSq_apply, tsum_congr hzero, tsum_zero, mul_zero]

private lemma bddAbove_pointwiseGradSq_cutoff {B : Finset X} {b : X → X → ℝ}
    (hb : IsGraphWeight b) (m : X → ℝ) {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x) (c : ℝ) :
    BddAbove ((fun z ↦ |pointwiseGradSq b m (fun x ↦ c * φ x) z|) '' Set.univ) := by
  refine ((B.finite_toSet.image (fun z ↦ |pointwiseGradSq b m (fun x ↦ c * φ x) z|)).insert
    0).bddAbove.mono ?_
  rintro _ ⟨z, _, rfl⟩
  by_cases hz : z ∈ B
  · exact Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩
  · dsimp only
    rw [pointwiseGradSq_cutoff_eq_zero_of_notMem hb hφ0 hφB c hz, abs_zero]
    exact Set.mem_insert 0 _

private lemma setSup_pointwiseGradSq_smul_le {B : Finset X} {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : IsVertexMeasure m) {φ : X → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x)
    (c : ℝ) :
    setSup (pointwiseGradSq b m (fun x ↦ c * φ x)) Set.univ ≤
      c ^ 2 * setSup (pointwiseGradSq b m φ) Set.univ := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · simp [setSup_def, Set.univ_eq_empty_iff.mpr hEmpty]
  · obtain ⟨x₀⟩ := hNe
    rw [setSup_def]
    have hbdd1 := bddAbove_pointwiseGradSq_cutoff hb m hφ0 hφB 1
    refine csSup_le ⟨|pointwiseGradSq b m (fun x ↦ c * φ x) x₀|, ⟨x₀, trivial, rfl⟩⟩ ?_
    rintro _ ⟨z, _, rfl⟩
    dsimp only
    have hnn1 := pointwiseGradSq_nonneg hb hm.nonneg φ z
    have hsmul : pointwiseGradSq b m (fun x ↦ c * φ x) z = c ^ 2 * pointwiseGradSq b m φ z :=
      pointwiseGradSq_smul b m c φ z
    rw [hsmul, abs_of_nonneg (mul_nonneg (sq_nonneg c) hnn1)]
    have hle : pointwiseGradSq b m φ z ≤ setSup (pointwiseGradSq b m φ) Set.univ := by
      simpa [one_mul, abs_of_nonneg hnn1] using abs_le_setSup hbdd1 (Set.mem_univ z)
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg c)

private lemma caccioppoli_double_sum_eq {B : Finset X} {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x) (c : ℝ) (f : X → ℝ) :
    -2 * (∑ x ∈ B, (c * φ x) ^ 2 * f x * (m x * weightedFormalLaplacian b m f x)) =
      ∑ x ∈ B, ∑ y ∈ B, b x y *
        (-(((c * φ x) ^ 2 * f x - (c * φ y) ^ 2 * f y) * (f x - f y))) := by
  let η : X → ℝ := fun x ↦ c * φ x
  have hrow : ∀ x ∈ B, (η x) ^ 2 * f x * (m x * weightedFormalLaplacian b m f x) =
      ∑ y ∈ B, b x y * ((η x) ^ 2 * f x * (f x - f y)) := fun x _ ↦ by
    rw [mul_weightedFormalLaplacian hm]
    by_cases hφx : φ x = 0
    · simp [η, hφx]
    · have hxint : x ∈ combInterior b (B : Set X) := by
        by_contra hni; exact hφx (cutoff_eq_zero_of_notMem_combInterior hφ0 hφB hni)
      rw [formalLaplacian_def, tsum_eq_sum (s := B), Finset.mul_sum]
      · exact Finset.sum_congr rfl fun y _ ↦ by ring
      · intro y hy; rw [hxint.2 y hy, zero_mul]
  have hswap : ∑ x ∈ B, ∑ y ∈ B, b x y * ((η x) ^ 2 * f x * (f x - f y)) =
      ∑ x ∈ B, ∑ y ∈ B, b x y * ((η y) ^ 2 * f y * (f y - f x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hb.symm y x]
  rw [Finset.sum_congr rfl hrow,
    show -2 * ∑ x ∈ B, ∑ y ∈ B, b x y * ((η x) ^ 2 * f x * (f x - f y)) =
      -((∑ x ∈ B, ∑ y ∈ B, b x y * ((η x) ^ 2 * f x * (f x - f y))) +
        ∑ x ∈ B, ∑ y ∈ B, b x y * ((η y) ^ 2 * f y * (f y - f x))) by rw [← hswap]; ring,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma tsum_cutoff_prod_grad_eq_sum {B : Finset X} {b : X → X → ℝ} (hb : IsGraphWeight b)
    {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x) (c : ℝ) (f : X → ℝ) :
    (∑' p : X × X, b p.1 p.2 * (c * φ p.1 * f p.1 - c * φ p.2 * f p.2) ^ 2) =
      ∑ x ∈ B, ∑ y ∈ B, b x y * (c * φ x * f x - c * φ y * f y) ^ 2 := by
  rw [tsum_eq_sum (s := B ×ˢ B), Finset.sum_product]
  intro p hp
  rcases edge_zero_or_cutoff_zero hb hφ0 hφB hp with hb0 | ⟨h01, h02⟩
  · simp [hb0]
  · simp [h01, h02]

private lemma sum_cutoff_grad_mul_sq_eq {B : Finset X} {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x) (c : ℝ) (f : X → ℝ) :
    ∑ x ∈ B, ∑ y ∈ B, b x y * (c * φ x - c * φ y) ^ 2 * ((f x) ^ 2 + (f y) ^ 2) =
      2 * ∑ x ∈ B, m x * (f x) ^ 2 * pointwiseGradSq b m (fun z ↦ c * φ z) x := by
  have hsplit : ∑ x ∈ B, ∑ y ∈ B, b x y * (c * φ x - c * φ y) ^ 2 * ((f x) ^ 2 + (f y) ^ 2) =
      (∑ x ∈ B, ∑ y ∈ B, b x y * (c * φ x - c * φ y) ^ 2 * (f x) ^ 2) +
        ∑ x ∈ B, ∑ y ∈ B, b x y * (c * φ x - c * φ y) ^ 2 * (f y) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hsymm : ∑ x ∈ B, ∑ y ∈ B, b x y * (c * φ x - c * φ y) ^ 2 * (f y) ^ 2 =
      ∑ x ∈ B, ∑ y ∈ B, b x y * (c * φ x - c * φ y) ^ 2 * (f x) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hb.symm y x]; ring
  rw [hsplit, hsymm, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have htsum : (∑' y, b x y * (c * φ x - c * φ y) ^ 2) =
      ∑ y ∈ B, b x y * (c * φ x - c * φ y) ^ 2 := by
    rw [tsum_eq_sum (s := B)]
    intro y hy
    rcases edge_zero_or_cutoff_zero hb hφ0 hφB (x := x) (y := y)
        (fun h ↦ hy (Finset.mem_product.mp h).2) with hb0 | ⟨h0x, h0y⟩
    · simp [hb0]
    · simp [h0x, h0y]
  rw [pointwiseGradSq_apply, htsum, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    calc b x y * (c * φ x - c * φ y) ^ 2 * (f x) ^ 2
        = (m x * (m x)⁻¹) * (b x y * (c * φ x - c * φ y) ^ 2 * (f x) ^ 2) := by
            rw [mul_inv_cancel₀ (hm.ne_zero x), one_mul]
      _ = m x * (f x) ^ 2 * (m x)⁻¹ * (b x y * (c * φ x - c * φ y) ^ 2) := by ring

/-- **Sharp Discrete Caccioppoli Differential Inequality**: for a non-negative heat subsolution
$v$ on $[T_1, T_2] \times B$, spatial cutoff $0 \le \varphi \le \mathbf{1}_{B^\circ}$, and
temporal weight $\chi$ differentiable within $[T_1, T_2]$ at $t$ with derivative $\chi'$, the
localized norm $s \mapsto \sum_{x \in B} m(x)(\chi(s)\varphi(x)v_s(x))^2$ has derivative $D$
within $[T_1, T_2]$ at $t$ satisfying both the sharp Caccioppoli energy bound and the
Keller-Rose gradient bound. -/
theorem caccioppoli_deriv_subsolution {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : IsVertexMeasure m) (B : Finset X) {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x)
    {T₁ T₂ t : ℝ} (ht : t ∈ Set.Icc T₁ T₂) {χ : ℝ → ℝ} {χ' : ℝ}
    (hχ : HasDerivWithinAt χ χ' (Set.Icc T₁ T₂) t) {v : ℝ → X → ℝ}
    (hv0 : ∀ x ∈ B, 0 ≤ v t x) (hv : IsHeatSubsolutionOn b m T₁ T₂ (B : Set X) v) :
    ∃ D : ℝ,
      HasDerivWithinAt (fun s ↦ ∑ x ∈ B, m x * (χ s * φ x * v s x) ^ 2) D
        (Set.Icc T₁ T₂) t ∧
      D + (∑' p : X × X, b p.1 p.2 * (χ t * φ p.1 * v t p.1 - χ t * φ p.2 * v t p.2) ^ 2) ≤
        (∑ x ∈ B, m x * (v t x) ^ 2) *
          (setSup (fun x ↦ 2 * (χ t * φ x) * (χ' * φ x)) (B : Set X) +
            setSup (pointwiseGradSq b m (fun x ↦ χ t * φ x)) Set.univ) ∧
      D + (1 / 2) * (∑ x ∈ B, m x * (χ t * φ x) ^ 2 * pointwiseGradSq b m (v t) x) ≤
        (∑ x ∈ B, m x * (v t x) ^ 2) *
          (setSup (fun x ↦ 2 * (χ t * φ x) * (χ' * φ x)) (B : Set X) +
            2 * setSup (pointwiseGradSq b m (fun x ↦ χ t * φ x)) Set.univ) := by
  classical
  let v' : X → ℝ := fun x ↦
    if hx : x ∈ (B : Set X) then Classical.choose (hv.hasDerivWithinAt_Icc hx) t else 0
  let η : X → ℝ := fun x ↦ χ t * φ x
  let dTerm : X → ℝ := fun x ↦
    m x * (2 * (η x * v t x) * (χ' * φ x * v t x + η x * v' x))
  have htime : ∑ x ∈ B, m x * (v t x) ^ 2 * (2 * η x * (χ' * φ x)) ≤
      (∑ x ∈ B, m x * (v t x) ^ 2) *
        setSup (fun x ↦ 2 * η x * (χ' * φ x)) (B : Set X) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (hm.nonneg x) (sq_nonneg _))
    exact (le_abs_self _).trans
      (abs_le_setSup_of_finite (f := fun z ↦ 2 * η z * (χ' * φ z)) B.finite_toSet hx)
  have hsub_sum : ∑ x ∈ B, dTerm x ≤
      (∑ x ∈ B, m x * (v t x) ^ 2 * (2 * η x * (χ' * φ x))) +
        ∑ x ∈ B, ∑ y ∈ B,
          b x y * (-(((η x) ^ 2 * v t x - (η y) ^ 2 * v t y) * (v t x - v t y))) := by
    rw [← caccioppoli_double_sum_eq hb hm hφ0 hφB (χ t) (v t), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hxB : x ∈ (B : Set X) := hx
    obtain ⟨_, _, hvsub⟩ := Classical.choose_spec (hv.hasDerivWithinAt_Icc hxB)
    have hv'le : v' x ≤ -weightedFormalLaplacian b m (v t) x := by
      dsimp only [v']; split_ifs; linarith [hvsub t ht]
    have hfac : 0 ≤ 2 * m x * (η x) ^ 2 * v t x :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hm.nonneg x)) (sq_nonneg _)) (hv0 x hx)
    have hmul := mul_le_mul_of_nonneg_left hv'le hfac
    dsimp only [dTerm]; linarith
  have hgrad : ∑ x ∈ B, m x * (v t x) ^ 2 * pointwiseGradSq b m η x ≤
      (∑ x ∈ B, m x * (v t x) ^ 2) * setSup (pointwiseGradSq b m η) Set.univ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (hm.nonneg x) (sq_nonneg _))
    exact (le_abs_self _).trans
      (abs_le_setSup (bddAbove_pointwiseGradSq_cutoff hb m hφ0 hφB (χ t)) trivial)
  refine ⟨∑ x ∈ B, dTerm x, ?_, ?_, ?_⟩
  · refine hasDerivWithinAt_finset_sum B fun x hx ↦ ?_
    have hxB : x ∈ (B : Set X) := hx
    obtain ⟨_, hvd, _⟩ := Classical.choose_spec (hv.hasDerivWithinAt_Icc hxB)
    have hprod : HasDerivWithinAt (fun s ↦ χ s * φ x * v s x)
        (χ' * φ x * v t x + η x * v' x) (Set.Icc T₁ T₂) t := by
      have hv'x : v' x = Classical.choose (hv.hasDerivWithinAt_Icc hxB) t := by
        dsimp only [v']; split_ifs; rfl
      rw [hv'x]
      exact (hχ.mul_const (φ x)).mul (hvd t ht)
    exact ((hprod.pow 2).const_mul (m x)).congr_deriv (by dsimp [dTerm, η]; ring)
  · have hpt : ∑ x ∈ B, ∑ y ∈ B, b x y *
          (-(((η x) ^ 2 * v t x - (η y) ^ 2 * v t y) * (v t x - v t y))) ≤
        -(∑ x ∈ B, ∑ y ∈ B, b x y * (η x * v t x - η y * v t y) ^ 2) +
          (1 / 2) * ∑ x ∈ B, ∑ y ∈ B, b x y * (η x - η y) ^ 2 *
            ((v t x) ^ 2 + (v t y) ^ 2) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have halg : -(((η x) ^ 2 * v t x - (η y) ^ 2 * v t y) * (v t x - v t y)) ≤
          -(η x * v t x - η y * v t y) ^ 2 +
            (1 / 2) * (η x - η y) ^ 2 * ((v t x) ^ 2 + (v t y) ^ 2) := by
        nlinarith [sq_nonneg (v t x - v t y), sq_nonneg (η x - η y)]
      have hmul := mul_le_mul_of_nonneg_left halg (hb.nonneg x y)
      linarith
    rw [tsum_cutoff_prod_grad_eq_sum hb hφ0 hφB (χ t) (v t)]
    rw [sum_cutoff_grad_mul_sq_eq hb hm hφ0 hφB (χ t) (v t)] at hpt
    linarith
  · have hvgrad : ∑ x ∈ B, m x * (η x) ^ 2 * pointwiseGradSq b m (v t) x =
        (1 / 2) * ∑ x ∈ B, ∑ y ∈ B, b x y * ((η x) ^ 2 + (η y) ^ 2) * (v t x - v t y) ^ 2 := by
      have h1 : ∑ x ∈ B, m x * (η x) ^ 2 * pointwiseGradSq b m (v t) x =
          ∑ x ∈ B, ∑ y ∈ B, b x y * (η x) ^ 2 * (v t x - v t y) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hφx : φ x = 0
        · simp [η, hφx]
        · have hxint : x ∈ combInterior b (B : Set X) := by
            by_contra hni; exact hφx (cutoff_eq_zero_of_notMem_combInterior hφ0 hφB hni)
          rw [pointwiseGradSq_apply, tsum_eq_sum (s := B), ← mul_assoc, Finset.mul_sum]
          · exact Finset.sum_congr rfl fun y _ ↦ by
              calc m x * (η x) ^ 2 * (m x)⁻¹ * (b x y * (v t x - v t y) ^ 2)
                  = (m x * (m x)⁻¹) * (b x y * (η x) ^ 2 * (v t x - v t y) ^ 2) := by ring
                _ = b x y * (η x) ^ 2 * (v t x - v t y) ^ 2 := by
                    rw [mul_inv_cancel₀ (hm.ne_zero x), one_mul]
          · intro y hy; rw [hxint.2 y hy, zero_mul]
      have h2 : ∑ x ∈ B, ∑ y ∈ B, b x y * (η y) ^ 2 * (v t x - v t y) ^ 2 =
          ∑ x ∈ B, ∑ y ∈ B, b x y * (η x) ^ 2 * (v t x - v t y) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun y _ ↦ by rw [hb.symm y x]; ring
      have hsplit : ∑ x ∈ B, ∑ y ∈ B, b x y * ((η x) ^ 2 + (η y) ^ 2) * (v t x - v t y) ^ 2 =
          (∑ x ∈ B, ∑ y ∈ B, b x y * (η x) ^ 2 * (v t x - v t y) ^ 2) +
            ∑ x ∈ B, ∑ y ∈ B, b x y * (η y) ^ 2 * (v t x - v t y) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [h1, hsplit, h2]; ring
    have hpt : ∑ x ∈ B, ∑ y ∈ B, b x y *
          (-(((η x) ^ 2 * v t x - (η y) ^ 2 * v t y) * (v t x - v t y))) +
        (1 / 4) * ∑ x ∈ B, ∑ y ∈ B, b x y * ((η x) ^ 2 + (η y) ^ 2) * (v t x - v t y) ^ 2 ≤
        ∑ x ∈ B, ∑ y ∈ B, b x y * (η x - η y) ^ 2 * ((v t x) ^ 2 + (v t y) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have halg : -(((η x) ^ 2 * v t x - (η y) ^ 2 * v t y) * (v t x - v t y)) +
            (1 / 4) * ((η x) ^ 2 + (η y) ^ 2) * (v t x - v t y) ^ 2 ≤
          (η x - η y) ^ 2 * ((v t x) ^ 2 + (v t y) ^ 2) := by
        linarith [sq_nonneg ((1 / 2) * (η x + η y) * (v t x - v t y) +
          (η x - η y) * (v t x + v t y)), sq_nonneg ((η x - η y) * (v t x - v t y))]
      have hmul := mul_le_mul_of_nonneg_left halg (hb.nonneg x y)
      linarith
    rw [sum_cutoff_grad_mul_sq_eq hb hm hφ0 hφB (χ t) (v t)] at hpt
    rw [hvgrad]; linarith

/-- **Keller-Rose Maximal Differential Inequality for Non-Negative Subsolutions**: for a
non-negative heat subsolution $v$ on $[T_1, T_2] \times B$ with $0 \le \varphi \le
\mathbf{1}_{B^\circ}$ and $\eta_t(x) = \chi(t)\varphi(x)$,
$\frac{d}{dt}\|\eta_t v_t\|^2 + \frac{1}{2}\|\eta_t |\nabla v_t|\|^2 \le \|\mathbf{1}_B v_t\|^2
\bigl(\|2 \eta_t \partial_t \eta_t\|_B + 166 \||\nabla \eta_t|\|_X^2\bigr)$. -/
theorem prop_KRa_subsolution {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : IsVertexMeasure m) (B : Finset X) {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x)
    {T₁ T₂ t : ℝ} (ht : t ∈ Set.Icc T₁ T₂) {χ : ℝ → ℝ} {χ' : ℝ}
    (hχ : HasDerivWithinAt χ χ' (Set.Icc T₁ T₂) t) {v : ℝ → X → ℝ}
    (hv0 : ∀ x ∈ B, 0 ≤ v t x) (hv : IsHeatSubsolutionOn b m T₁ T₂ (B : Set X) v) :
    ∃ D : ℝ,
      HasDerivWithinAt (fun s ↦ ∑ x ∈ B, m x * (χ s * φ x * v s x) ^ 2) D
        (Set.Icc T₁ T₂) t ∧
      D + (1 / 2) * (∑ x ∈ B, m x * (χ t * φ x) ^ 2 * pointwiseGradSq b m (v t) x) ≤
        (∑ x ∈ B, m x * (v t x) ^ 2) *
          (setSup (fun x ↦ 2 * (χ t * φ x) * (χ' * φ x)) (B : Set X) +
            166 * setSup (pointwiseGradSq b m (fun x ↦ χ t * φ x)) Set.univ) := by
  obtain ⟨D, hD, _, hKRa⟩ := caccioppoli_deriv_subsolution hb hm B hφ0 hφB ht hχ hv0 hv
  refine ⟨D, hD, hKRa.trans (mul_le_mul_of_nonneg_left ?_
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hm.nonneg x) (sq_nonneg _)))⟩
  linarith [setSup_nonneg (pointwiseGradSq b m (fun x ↦ χ t * φ x)) Set.univ]

/-- **Counterexample on $\mathbb{Z}$ without non-negativity of $v$**: on
$(\mathbb{Z}, \mathrm{intGraphWeight}, 1)$, there exist a finite nonempty $B \subseteq
\mathbb{Z}$, $0 \le \varphi \le \mathbf{1}_{B^\circ}$, smooth $\chi \equiv 1$, and a negative
heat subsolution $v$ on $[0, 1] \times B$ for which the differential inequality of
`prop_KRa_subsolution` fails at $t = 0$. -/
theorem exists_counterexample_prop_KRa_neg_int :
    ∃ (B : Finset ℤ) (φ : ℤ → ℝ) (T₁ T₂ t : ℝ) (χ : ℝ → ℝ) (χ' : ℝ) (v : ℝ → ℤ → ℝ),
      T₁ < T₂ ∧ t ∈ Set.Icc T₁ T₂ ∧ B.Nonempty ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ Set.indicator (combInterior intGraphWeight (B : Set ℤ)) 1 x) ∧
      HasDerivWithinAt χ χ' (Set.Icc T₁ T₂) t ∧
      IsHeatSubsolutionOn intGraphWeight (fun _ ↦ 1) T₁ T₂ (B : Set ℤ) v ∧
      ¬ ∃ D : ℝ,
          HasDerivWithinAt (fun s ↦ ∑ x ∈ B, (1 : ℝ) * (χ s * φ x * v s x) ^ 2) D
            (Set.Icc T₁ T₂) t ∧
          D + (1 / 2) * (∑ x ∈ B, (1 : ℝ) * (χ t * φ x) ^ 2 *
              pointwiseGradSq intGraphWeight (fun _ ↦ 1) (v t) x) ≤
            (∑ x ∈ B, (1 : ℝ) * (v t x) ^ 2) *
              (setSup (fun x ↦ 2 * (χ t * φ x) * (χ' * φ x)) (B : Set ℤ) +
                166 * setSup (pointwiseGradSq intGraphWeight (fun _ ↦ 1)
                  (fun x ↦ χ t * φ x)) Set.univ) := by
  obtain ⟨hφ0, hφB, hgrad_le⟩ := int_origin_cutoff_spec
  let B : Finset ℤ := {-1, 0, 1}
  let φ : ℤ → ℝ := Set.indicator ({0} : Set ℤ) 1
  let v : ℝ → ℤ → ℝ := fun s _ ↦ -Real.exp (1000 * s)
  refine ⟨B, φ, 0, 1, 0, fun _ ↦ 1, 0, v, zero_lt_one, ⟨le_rfl, zero_le_one⟩, ⟨0, by simp [B]⟩,
    hφ0, hφB, hasDerivWithinAt_const 0 _ 1, ?_, ?_⟩
  · refine ⟨fun _ ↦
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn,
      fun x _ ↦ ⟨fun s ↦ -1000 * Real.exp (1000 * s),
        continuousOn_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
        fun s _ ↦ (((hasDerivAt_id s).const_mul (1000 : ℝ)).exp).neg.congr_deriv
          (by simp only [id_eq]; ring),
        fun s _ ↦ by
          have hlap0 : weightedFormalLaplacian intGraphWeight (fun _ ↦ 1) (v s) x = 0 := by
            simp [weightedFormalLaplacian_apply, formalLaplacian_def, v]
          rw [hlap0, add_zero]; linarith [Real.exp_pos (1000 * s)]⟩⟩
  · rintro ⟨D, hD, hineq⟩
    have hnorm_eq : (fun s ↦ ∑ x ∈ B, (1 : ℝ) * (1 * φ x * v s x) ^ 2) =
        fun s ↦ Real.exp (2000 * s) := by
      ext s
      have hsum : ∑ x ∈ B, (1 : ℝ) * (1 * φ x * v s x) ^ 2 = (v s 0) ^ 2 := by
        have hB : B = insert (-1) (insert 0 {1}) := rfl
        rw [hB, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp [φ]
      rw [hsum]; dsimp only [v]; rw [neg_sq, ← Real.exp_nat_mul]; congr 1; ring
    have hd_exp : HasDerivWithinAt (fun s ↦ Real.exp (2000 * s)) 2000 (Set.Icc 0 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (2000 : ℝ)).exp.congr_deriv (by simp)).hasDerivWithinAt
    rw [hnorm_eq] at hD
    have hDeq : D = 2000 :=
      UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
        hD hd_exp
    have hvgrad0 : ∑ x ∈ B, (1 : ℝ) * (1 * φ x) ^ 2 *
        pointwiseGradSq intGraphWeight (fun _ ↦ 1) (v 0) x = 0 := by
      simp [v, pointwiseGradSq_const]
    have hvsum3 : ∑ x ∈ B, (1 : ℝ) * (v 0 x) ^ 2 = 3 := by
      have hB : B = insert (-1) (insert 0 {1}) := rfl
      rw [hB, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [v]; norm_num
    have htime0 : setSup (fun x ↦ 2 * (1 * φ x) * (0 * φ x)) (B : Set ℤ) = 0 := by
      rw [setSup_def]
      have himg : ((fun z ↦ |2 * (1 * φ z) * (0 * φ z)|) '' (B : Set ℤ)) = {0} := by
        ext r; simp only [zero_mul, mul_zero, abs_zero, Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, by simp [B], hr.symm⟩⟩
      rw [himg, csSup_singleton]
    have hgrad_one : setSup (pointwiseGradSq intGraphWeight (fun _ ↦ 1)
        (fun x ↦ 1 * φ x)) Set.univ ≤ 1 := by
      simpa only [one_mul] using hgrad_le
    dsimp only at hineq
    rw [hDeq, hvgrad0, hvsum3, htime0] at hineq
    linarith

/-- **Maximal Differential Inequality for Regularized Positive Parts**: for $v = F \circ
(u - \varepsilon)$ with convex $F \in C^1(\mathbb{R})$ satisfying $F|_{(-\infty, 0]} = 0$ and
$0 \le F' \le M$, $\frac{d}{dt}\|\eta_t v_t\|^2 + \frac{1}{4}\||\nabla(\eta_t v_t)|\|^2 \le
M^2 \|\mathbf{1}_B (u_t - \varepsilon)_+\|^2 \bigl(\|2 \eta_t \partial_t \eta_t\|_B +
167 \||\nabla \eta_t|\|_X^2\bigr)$. -/
theorem maximal_ineq_comp_sub {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : IsVertexMeasure m) (B : Finset X)
    {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x)
    {T₁ T₂ t : ℝ} (ht : t ∈ Set.Icc T₁ T₂) {χ : ℝ → ℝ} {χ' : ℝ}
    (hχ : HasDerivWithinAt χ χ' (Set.Icc T₁ T₂) t) {u : ℝ → X → ℝ}
    (hu : IsHeatSubsolutionOn b m T₁ T₂ (B : Set X) u) {F : ℝ → ℝ}
    (hF_reg : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hF0 : ∀ s ≤ 0, F s = 0) (hF'_nonneg : ∀ s, 0 ≤ deriv F s)
    {M : ℝ} (hM : ∀ s, deriv F s ≤ M) (ε : ℝ) :
    let v : ℝ → X → ℝ := fun s x ↦ F (u s x - ε)
    ∃ D : ℝ,
      HasDerivWithinAt (fun s ↦ ∑ x ∈ B, m x * (χ s * φ x * v s x) ^ 2) D
        (Set.Icc T₁ T₂) t ∧
      D + (1 / 4) * (∑' p : X × X, b p.1 p.2 *
          (χ t * φ p.1 * v t p.1 - χ t * φ p.2 * v t p.2) ^ 2) ≤
        M ^ 2 * (∑ x ∈ B, m x * (max (u t x - ε) 0) ^ 2) *
          (setSup (fun x ↦ 2 * (χ t * φ x) * (χ' * φ x)) (B : Set X) +
            167 * setSup (pointwiseGradSq b m (fun x ↦ χ t * φ x)) Set.univ) := by
  intro v
  have hF_diff := (contDiff_one_iff_deriv.mp hF_reg).1
  have hv_sub : IsHeatSubsolutionOn b m T₁ T₂ (B : Set X) v :=
    isHeatSubsolutionOn_comp_sub hb hfin hm hu hF_reg hF_conv hF'_nonneg ε
  have hv0 : ∀ x ∈ B, 0 ≤ v t x := fun x _ ↦
    (convex_nonneg_and_le_mul_posPart hF_conv hF_diff hF0 hF'_nonneg hM (u t x - ε)).1
  obtain ⟨D, hD, hcac, _⟩ := caccioppoli_deriv_subsolution hb hm B hφ0 hφB ht hχ hv0 hv_sub
  refine ⟨D, hD, ?_⟩
  have hE_nonneg : 0 ≤ ∑' p : X × X, b p.1 p.2 *
      (χ t * φ p.1 * v t p.1 - χ t * φ p.2 * v t p.2) ^ 2 :=
    tsum_nonneg fun p ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _)
  have hv_le : ∑ x ∈ B, m x * (v t x) ^ 2 ≤
      M ^ 2 * ∑ x ∈ B, m x * (max (u t x - ε) 0) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    obtain ⟨h0, hle⟩ := convex_nonneg_and_le_mul_posPart hF_conv hF_diff hF0 hF'_nonneg hM
      (u t x - ε)
    have hsq : (v t x) ^ 2 ≤ (M * max (u t x - ε) 0) ^ 2 := pow_le_pow_left₀ h0 hle 2
    exact (mul_le_mul_of_nonneg_left hsq (hm.nonneg x)).trans_eq (by ring)
  have hsup1 := setSup_nonneg (fun x ↦ 2 * (χ t * φ x) * (χ' * φ x)) (B : Set X)
  have hsup2 := setSup_nonneg (pointwiseGradSq b m (fun x ↦ χ t * φ x)) Set.univ
  have hsum_nn : 0 ≤ ∑ x ∈ B, m x * (v t x) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hm.nonneg x) (sq_nonneg _)
  nlinarith

/-! #### Piecewise-Linear Temporal Cutoff and Integrated Energy Estimates -/

/-- Piecewise-linear temporal cutoff $\chi_{t_1, t_2}(t) = \min\bigl(1, \max(0,
(t - t_1)/(t_2 - t_1))\bigr)$ vanishing on $(-\infty, t_1]$ and equal to $1$ on
$[t_2, \infty)$ for $t_1 < t_2$. -/
@[expose] noncomputable def timeCutoff (t₁ t₂ t : ℝ) : ℝ :=
  min 1 (max 0 ((t - t₁) / (t₂ - t₁)))

theorem timeCutoff_def (t₁ t₂ t : ℝ) :
    timeCutoff t₁ t₂ t = min 1 (max 0 ((t - t₁) / (t₂ - t₁))) := rfl

/-- Non-negativity and unit upper bound $0 \le \chi_{t_1, t_2}(t) \le 1$. -/
theorem timeCutoff_bounds (t₁ t₂ t : ℝ) :
    0 ≤ timeCutoff t₁ t₂ t ∧ timeCutoff t₁ t₂ t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Vanishing $\chi_{t_1, t_2}(t) = 0$ for $t \le t_1 < t_2$. -/
theorem timeCutoff_of_le {t₁ t₂ t : ℝ} (ht₁₂ : t₁ < t₂) (ht : t ≤ t₁) :
    timeCutoff t₁ t₂ t = 0 := by
  rw [timeCutoff_def, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    min_eq_right zero_le_one]

/-- Unit plateau $\chi_{t_1, t_2}(t) = 1$ for $t_1 < t_2 \le t$. -/
theorem timeCutoff_of_ge {t₁ t₂ t : ℝ} (ht₁₂ : t₁ < t₂) (ht : t₂ ≤ t) :
    timeCutoff t₁ t₂ t = 1 := by
  have hge1 : 1 ≤ (t - t₁) / (t₂ - t₁) := (le_div_iff₀ (sub_pos.mpr ht₁₂)).mpr (by linarith)
  rw [timeCutoff_def, max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]

/-- Linear ramp $\chi_{t_1, t_2}(t) = (t - t_1)/(t_2 - t_1)$ on $[t_1, t_2]$ for $t_1 < t_2$. -/
theorem timeCutoff_of_mem_Icc {t₁ t₂ t : ℝ} (ht₁₂ : t₁ < t₂) (ht : t ∈ Set.Icc t₁ t₂) :
    timeCutoff t₁ t₂ t = (t - t₁) / (t₂ - t₁) := by
  have h0 : 0 ≤ (t - t₁) / (t₂ - t₁) := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr ht₁₂).le
  have h1 : (t - t₁) / (t₂ - t₁) ≤ 1 := (div_le_iff₀ (sub_pos.mpr ht₁₂)).mpr (by linarith [ht.2])
  rw [timeCutoff_def, max_eq_right h0, min_eq_right h1]

/-- Continuity of `timeCutoff t₁ t₂` on $\mathbb{R}$. -/
theorem continuous_timeCutoff (t₁ t₂ : ℝ) : Continuous (timeCutoff t₁ t₂) :=
  continuous_const.min (continuous_const.max
    ((continuous_id.sub continuous_const).div_const (t₂ - t₁)))

private lemma caccioppoli_interval_step {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : IsVertexMeasure m) (B : Finset X) {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x)
    {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {χ : ℝ → ℝ} (hχ_cont : ContinuousOn χ (Set.Icc a₀ b₀))
    {χ' : ℝ} (hχ_deriv : ∀ s ∈ Set.Ioo a₀ b₀, HasDerivAt χ χ' s)
    (hχ_bd : ∀ s ∈ Set.Icc a₀ b₀, |χ s| ≤ 1)
    {K_t : ℝ} (hKt : 0 ≤ K_t) (hKt_bd : ∀ s ∈ Set.Icc a₀ b₀, |2 * χ s * χ'| ≤ K_t)
    {v : ℝ → X → ℝ} (hv0 : ∀ s ∈ Set.Icc a₀ b₀, ∀ x ∈ B, 0 ≤ v s x)
    (hv : IsHeatSubsolutionOn b m a₀ b₀ (B : Set X) v) :
    let N : ℝ → ℝ := fun s ↦ ∑ x ∈ B, m x * (χ s * φ x * v s x) ^ 2
    let E : ℝ → ℝ := fun s ↦
      ∑' p : X × X, b p.1 p.2 * (χ s * φ p.1 * v s p.1 - χ s * φ p.2 * v s p.2) ^ 2
    (N b₀ - N a₀) + ∫ s in a₀..b₀, E s ≤
      (K_t + setSup (pointwiseGradSq b m φ) Set.univ) *
        ∫ s in a₀..b₀, ∑ x ∈ B, m x * (v s x) ^ 2 := by
  classical
  intro N E
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [N]
  · let v' : X → ℝ → ℝ := fun x ↦
      if hx : x ∈ (B : Set X) then Classical.choose (hv.2 x hx) else fun _ ↦ 0
    let N' : ℝ → ℝ := fun s ↦ ∑ x ∈ B,
      m x * (2 * (χ s * φ x * v s x) * (χ' * φ x * v s x + χ s * φ x * v' x s))
    have hN_cont : ContinuousOn N (Set.Icc a₀ b₀) :=
      continuousOn_finset_sum B fun x _ ↦ continuousOn_const.mul
        (((hχ_cont.mul continuousOn_const).mul (hv.1 x)).pow 2)
    have hN'_cont : ContinuousOn N' (Set.Icc a₀ b₀) :=
      continuousOn_finset_sum B fun x hx ↦ by
        have hxB : x ∈ (B : Set X) := hx
        obtain ⟨hc, _, _⟩ := Classical.choose_spec (hv.2 x hxB)
        have hv'c : ContinuousOn (v' x) (Set.Icc a₀ b₀) := by dsimp only [v']; split_ifs; exact hc
        exact continuousOn_const.mul ((continuousOn_const.mul
          ((hχ_cont.mul continuousOn_const).mul (hv.1 x))).mul
          ((continuousOn_const.mul (hv.1 x)).add
            ((hχ_cont.mul continuousOn_const).mul hv'c)))
    have hN_deriv : ∀ s ∈ Set.Ioo a₀ b₀, HasDerivAt N (N' s) s := fun s hs ↦ by
      refine hasDerivAt_finset_sum B fun x hx ↦ ?_
      have hxB : x ∈ (B : Set X) := hx
      obtain ⟨_, hd, _⟩ := Classical.choose_spec (hv.2 x hxB)
      have hv'xs : v' x s = Classical.choose (hv.2 x hxB) s := by dsimp only [v']; split_ifs; rfl
      have hprod : HasDerivAt (fun r ↦ χ r * φ x * v r x)
          (χ' * φ x * v s x + χ s * φ x * v' x s) s := by
        rw [hv'xs]; exact ((hχ_deriv s hs).mul_const (φ x)).mul (hd s hs)
      exact ((hprod.pow 2).const_mul (m x)).congr_deriv (by ring)
    have hN'_int : IntervalIntegrable N' MeasureTheory.volume a₀ b₀ :=
      hN'_cont.intervalIntegrable_of_Icc hab
    have hftc : ∫ s in a₀..b₀, N' s = N b₀ - N a₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hN_cont hN_deriv hN'_int
    have hE_eq : E = fun s ↦
        ∑ x ∈ B, ∑ y ∈ B, b x y * (χ s * φ x * v s x - χ s * φ y * v s y) ^ 2 :=
      funext fun s ↦ tsum_cutoff_prod_grad_eq_sum hb hφ0 hφB (χ s) (v s)
    have hE_int : IntervalIntegrable E MeasureTheory.volume a₀ b₀ := by
      rw [hE_eq]
      exact (continuousOn_finset_sum B fun x _ ↦ continuousOn_finset_sum B fun y _ ↦
        continuousOn_const.mul ((((hχ_cont.mul continuousOn_const).mul (hv.1 x)).sub
          ((hχ_cont.mul continuousOn_const).mul (hv.1 y))).pow 2)).intervalIntegrable_of_Icc hab
    have hV_int : IntervalIntegrable (fun s ↦ ∑ x ∈ B, m x * (v s x) ^ 2)
        MeasureTheory.volume a₀ b₀ :=
      (continuousOn_finset_sum B fun x _ ↦
        continuousOn_const.mul ((hv.1 x).pow 2)).intervalIntegrable_of_Icc hab
    have hpt : ∀ s ∈ Set.Ioo a₀ b₀, N' s + E s ≤
        (K_t + setSup (pointwiseGradSq b m φ) Set.univ) *
          ∑ x ∈ B, m x * (v s x) ^ 2 := fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc a₀ b₀ := ⟨hs.1.le, hs.2.le⟩
      obtain ⟨D, hD, hcac, _⟩ := caccioppoli_deriv_subsolution hb hm B hφ0 hφB hsIcc
        (hχ_deriv s hs).hasDerivWithinAt (hv0 s hsIcc) hv
      have hDN' : D = N' s :=
        UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hlt s hsIcc)
          hD (hN_deriv s hs).hasDerivWithinAt
      have htsup : setSup (fun x ↦ 2 * (χ s * φ x) * (χ' * φ x)) (B : Set X) ≤ K_t := by
        rw [setSup_def]
        rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
        · simpa using hKt
        · refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
          rintro _ ⟨z, _, rfl⟩
          dsimp only
          have hφ1 := cutoff_le_one hφB z
          have hφ_sq : 0 ≤ (φ z) ^ 2 ∧ (φ z) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hφ0 z]⟩
          rw [show 2 * (χ s * φ z) * (χ' * φ z) = (2 * χ s * χ') * (φ z) ^ 2 by ring,
            abs_mul, abs_of_nonneg hφ_sq.1]
          calc |2 * χ s * χ'| * (φ z) ^ 2 ≤ K_t * 1 :=
                mul_le_mul (hKt_bd s hsIcc) hφ_sq.2 hφ_sq.1 hKt
            _ = K_t := mul_one K_t
      have hgsup : setSup (pointwiseGradSq b m (fun x ↦ χ s * φ x)) Set.univ ≤
          setSup (pointwiseGradSq b m φ) Set.univ := by
        have hsq1 : (χ s) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hχ_bd s hsIcc) 2).trans_eq (one_pow 2)
        exact (setSup_pointwiseGradSq_smul_le hb hm hφ0 hφB (χ s)).trans
          (mul_le_of_le_one_left (setSup_nonneg _ _) hsq1)
      have hsum_nn : 0 ≤ ∑ x ∈ B, m x * (v s x) ^ 2 :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (hm.nonneg x) (sq_nonneg _)
      rw [← hDN']
      exact hcac.trans ((mul_le_mul_of_nonneg_left (add_le_add htsup hgsup) hsum_nn).trans_eq
        (mul_comm _ _))
    have hint_le := intervalIntegral.integral_mono_on_of_le_Ioo hab (hN'_int.add hE_int)
      (hV_int.const_mul _) hpt
    rw [intervalIntegral.integral_add hN'_int hE_int, hftc, intervalIntegral.integral_const_mul]
      at hint_le
    exact hint_le

/-- **Sharp Integrated Caccioppoli Energy Estimate**: for $t_1 < t_2 \le T$, $t \in [t_2, T]$,
spatial cutoff $0 \le \varphi \le \mathbf{1}_{B^\circ}$, $\eta_s(x) = \chi_{t_1, t_2}(s)
\varphi(x)$, and convex $F \in C^1(\mathbb{R})$ with $F|_{(-\infty, 0]} = 0$ and $0 \le F' \le M$,
$\|\eta_t F(u_t - \varepsilon)\|^2 + \int_{t_1}^t \||\nabla(\eta_s F(u_s - \varepsilon))|\|^2
\,\mathrm{d}s \le M^2 \bigl(\frac{2}{t_2 - t_1} + \||\nabla \varphi|\|_X^2\bigr)
\int_{t_1}^t \|\mathbf{1}_B (u_s - \varepsilon)_+\|^2\,\mathrm{d}s$. -/
theorem caccioppoli_energy_estimate {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : IsVertexMeasure m) (B : Finset X)
    {t₁ t₂ T t : ℝ} (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ t) (htT : t ≤ T)
    {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x)
    {u : ℝ → X → ℝ} (hu : IsHeatSubsolutionOn b m t₁ T (B : Set X) u) {F : ℝ → ℝ}
    (hF_reg : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hF0 : ∀ s ≤ 0, F s = 0) (hF'_nonneg : ∀ s, 0 ≤ deriv F s)
    {M : ℝ} (hM : ∀ s, deriv F s ≤ M) (ε : ℝ) :
    let η : ℝ → X → ℝ := fun s x ↦ timeCutoff t₁ t₂ s * φ x
    (∑ x ∈ B, m x * (η t x * F (u t x - ε)) ^ 2) +
      (∫ s in t₁..t, ∑' p : X × X, b p.1 p.2 *
        (η s p.1 * F (u s p.1 - ε) - η s p.2 * F (u s p.2 - ε)) ^ 2) ≤
      M ^ 2 * (2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ) *
        ∫ s in t₁..t, ∑ x ∈ B, m x * (max (u s x - ε) 0) ^ 2 := by
  intro η
  let v : ℝ → X → ℝ := fun s x ↦ F (u s x - ε)
  have hF_diff := (contDiff_one_iff_deriv.mp hF_reg).1
  have hv_sub : IsHeatSubsolutionOn b m t₁ T (B : Set X) v :=
    isHeatSubsolutionOn_comp_sub hb hfin hm hu hF_reg hF_conv hF'_nonneg ε
  have hv0 : ∀ s, ∀ x ∈ B, 0 ≤ v s x := fun s x _ ↦
    (convex_nonneg_and_le_mul_posPart hF_conv hF_diff hF0 hF'_nonneg hM (u s x - ε)).1
  have hKt : 0 ≤ 2 / (t₂ - t₁) := div_nonneg zero_le_two (sub_pos.mpr ht₁₂).le
  have hχ_bd : ∀ s, |timeCutoff t₁ t₂ s| ≤ 1 := fun s ↦ by
    obtain ⟨h0, h1⟩ := timeCutoff_bounds t₁ t₂ s; rwa [abs_of_nonneg h0]
  have hstep1 := caccioppoli_interval_step hb hm B hφ0 hφB ht₁₂.le
    (continuous_timeCutoff t₁ t₂).continuousOn
    (fun s hs ↦ by
      have hd : HasDerivAt (fun r ↦ (r - t₁) / (t₂ - t₁)) (1 / (t₂ - t₁)) s := by
        simpa using ((hasDerivAt_id s).sub_const t₁).div_const (t₂ - t₁)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact timeCutoff_of_mem_Icc ht₁₂ ⟨hr.1.le, hr.2.le⟩)
    (fun s _ ↦ hχ_bd s) hKt
    (fun s _ ↦ by
      obtain ⟨h0, h1⟩ := timeCutoff_bounds t₁ t₂ s
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two h0) (by positivity))]
      calc 2 * timeCutoff t₁ t₂ s * (1 / (t₂ - t₁))
          ≤ 2 * 1 * (1 / (t₂ - t₁)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) (by positivity)
        _ = 2 / (t₂ - t₁) := by ring)
    (fun s _ ↦ hv0 s) (hv_sub.mono le_rfl (ht₂.trans htT) Set.Subset.rfl)
  have hstep2 := caccioppoli_interval_step hb hm B hφ0 hφB ht₂
    (continuous_timeCutoff t₁ t₂).continuousOn
    (fun s hs ↦ by
      refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs.1] with r hr
      exact timeCutoff_of_ge ht₁₂ hr.le)
    (fun s _ ↦ hχ_bd s) hKt (fun s _ ↦ by simpa using hKt)
    (fun s _ ↦ hv0 s) (hv_sub.mono ht₁₂.le htT Set.Subset.rfl)
  dsimp only at hstep1 hstep2
  have hNt₁ : (∑ x ∈ B, m x * (timeCutoff t₁ t₂ t₁ * φ x * v t₁ x) ^ 2) = 0 := by
    simp [timeCutoff_of_le ht₁₂ le_rfl]
  let E : ℝ → ℝ := fun s ↦
    ∑' p : X × X, b p.1 p.2 * (η s p.1 * v s p.1 - η s p.2 * v s p.2) ^ 2
  have hE_eq : E = fun s ↦
      ∑ x ∈ B, ∑ y ∈ B, b x y * (η s x * v s x - η s y * v s y) ^ 2 :=
    funext fun s ↦ tsum_cutoff_prod_grad_eq_sum hb hφ0 hφB (timeCutoff t₁ t₂ s) (v s)
  have hE_cont : ContinuousOn E (Set.Icc t₁ t) := by
    rw [hE_eq]
    have hηc : ∀ x, ContinuousOn (fun s ↦ η s x) (Set.Icc t₁ t) := fun _ ↦
      (continuous_timeCutoff t₁ t₂).continuousOn.mul continuousOn_const
    have hvc : ∀ x, ContinuousOn (fun s ↦ v s x) (Set.Icc t₁ t) := fun x ↦
      (hv_sub.1 x).mono (Set.Icc_subset_Icc le_rfl htT)
    exact continuousOn_finset_sum B fun x _ ↦ continuousOn_finset_sum B fun y _ ↦
      continuousOn_const.mul ((((hηc x).mul (hvc x)).sub ((hηc y).mul (hvc y))).pow 2)
  have hV_cont : ContinuousOn (fun s ↦ ∑ x ∈ B, m x * (v s x) ^ 2) (Set.Icc t₁ t) :=
    continuousOn_finset_sum B fun x _ ↦
      continuousOn_const.mul (((hv_sub.1 x).mono (Set.Icc_subset_Icc le_rfl htT)).pow 2)
  have hU_cont : ContinuousOn (fun s ↦ ∑ x ∈ B, m x * (max (u s x - ε) 0) ^ 2) (Set.Icc t₁ t) :=
    continuousOn_finset_sum B fun x _ ↦ continuousOn_const.mul
      ((((hu.1 x).mono (Set.Icc_subset_Icc le_rfl htT)).sub continuousOn_const).sup
        continuousOn_const |>.pow 2)
  have hE_adj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hE_cont.mono (Set.Icc_subset_Icc le_rfl ht₂)).intervalIntegrable_of_Icc ht₁₂.le)
    ((hE_cont.mono (Set.Icc_subset_Icc ht₁₂.le le_rfl)).intervalIntegrable_of_Icc ht₂)
  have hV_adj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hV_cont.mono (Set.Icc_subset_Icc le_rfl ht₂)).intervalIntegrable_of_Icc ht₁₂.le)
    ((hV_cont.mono (Set.Icc_subset_Icc ht₁₂.le le_rfl)).intervalIntegrable_of_Icc ht₂)
  have hcomb : (∑ x ∈ B, m x * (η t x * v t x) ^ 2) + ∫ s in t₁..t, E s ≤
      (2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ) *
        ∫ s in t₁..t, ∑ x ∈ B, m x * (v s x) ^ 2 := by
    dsimp only [η, E] at hE_adj ⊢
    rw [hNt₁] at hstep1
    rw [← hE_adj, ← hV_adj, mul_add]
    linarith
  have hVU : ∫ s in t₁..t, ∑ x ∈ B, m x * (v s x) ^ 2 ≤
      M ^ 2 * ∫ s in t₁..t, ∑ x ∈ B, m x * (max (u s x - ε) 0) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (ht₁₂.le.trans ht₂)
      (hV_cont.intervalIntegrable_of_Icc (ht₁₂.le.trans ht₂))
      ((hU_cont.intervalIntegrable_of_Icc (ht₁₂.le.trans ht₂)).const_mul (M ^ 2)) fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    obtain ⟨h0, hle⟩ := convex_nonneg_and_le_mul_posPart hF_conv hF_diff hF0 hF'_nonneg hM
      (u s x - ε)
    have hsq : (v s x) ^ 2 ≤ (M * max (u s x - ε) 0) ^ 2 := pow_le_pow_left₀ h0 hle 2
    exact (mul_le_mul_of_nonneg_left hsq (hm.nonneg x)).trans_eq (by ring)
  have hfac_nn : 0 ≤ 2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ :=
    add_nonneg hKt (setSup_nonneg _ _)
  calc (∑ x ∈ B, m x * (η t x * v t x) ^ 2) + ∫ s in t₁..t, E s
      ≤ (2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ) *
          ∫ s in t₁..t, ∑ x ∈ B, m x * (v s x) ^ 2 := hcomb
    _ ≤ (2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ) *
          (M ^ 2 * ∫ s in t₁..t, ∑ x ∈ B, m x * (max (u s x - ε) 0) ^ 2) :=
        mul_le_mul_of_nonneg_left hVU hfac_nn
    _ = M ^ 2 * (2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ) *
          ∫ s in t₁..t, ∑ x ∈ B, m x * (max (u s x - ε) 0) ^ 2 := by ring

/-- **Integrated Energy Estimate for Regularized Positive Parts**: for $t_1 < t_2 \le T$,
$t \in [t_2, T]$, $0 \le \varphi \le \mathbf{1}_{B^\circ}$, $\eta_s(x) = \chi_{t_1, t_2}(s)
\varphi(x)$, and convex $F \in C^1(\mathbb{R})$ with $F|_{(-\infty, 0]} = 0$ and $0 \le F' \le M$,
$4 \|\eta_t F(u_t - \varepsilon)\|^2 + \int_{t_1}^t \||\nabla(\eta_s F(u_s - \varepsilon))|\|^2
\,\mathrm{d}s \le 668 M^2 \bigl(\frac{1}{t_2 - t_1} + \||\nabla \varphi|\|_X^2\bigr)
\int_{t_1}^t \|\mathbf{1}_B (u_s - \varepsilon)_+\|^2\,\mathrm{d}s$. -/
theorem energy_estimate_comp_sub {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : IsVertexMeasure m) (B : Finset X)
    {t₁ t₂ T t : ℝ} (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ t) (htT : t ≤ T)
    {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφB : ∀ x, φ x ≤ Set.indicator (combInterior b (B : Set X)) 1 x)
    {u : ℝ → X → ℝ} (hu : IsHeatSubsolutionOn b m t₁ T (B : Set X) u) {F : ℝ → ℝ}
    (hF_reg : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hF0 : ∀ s ≤ 0, F s = 0) (hF'_nonneg : ∀ s, 0 ≤ deriv F s)
    {M : ℝ} (hM : ∀ s, deriv F s ≤ M) (ε : ℝ) :
    let η : ℝ → X → ℝ := fun s x ↦ timeCutoff t₁ t₂ s * φ x
    4 * (∑ x ∈ B, m x * (η t x * F (u t x - ε)) ^ 2) +
      (∫ s in t₁..t, ∑' p : X × X, b p.1 p.2 *
        (η s p.1 * F (u s p.1 - ε) - η s p.2 * F (u s p.2 - ε)) ^ 2) ≤
      668 * M ^ 2 * (1 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ) *
        ∫ s in t₁..t, ∑ x ∈ B, m x * (max (u s x - ε) 0) ^ 2 := by
  intro η
  have hcac := caccioppoli_energy_estimate hb hfin hm B ht₁₂ ht₂ htT hφ0 hφB hu hF_reg hF_conv
    hF0 hF'_nonneg hM ε
  dsimp only at hcac
  have hE_int_nn : 0 ≤ ∫ s in t₁..t, ∑' p : X × X, b p.1 p.2 *
      (η s p.1 * F (u s p.1 - ε) - η s p.2 * F (u s p.2 - ε)) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (ht₁₂.le.trans ht₂) fun _ ↦
      tsum_nonneg fun p ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _)
  have hU_int_nn : 0 ≤ ∫ s in t₁..t, ∑ x ∈ B, m x * (max (u s x - ε) 0) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (ht₁₂.le.trans ht₂) fun _ ↦
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hm.nonneg x) (sq_nonneg _)
  have ht_pos : 0 < 1 / (t₂ - t₁) := div_pos zero_lt_one (sub_pos.mpr ht₁₂)
  have hg_nn := setSup_nonneg (pointwiseGradSq b m φ) Set.univ
  have hM2_nn : 0 ≤ M ^ 2 := sq_nonneg M
  calc 4 * (∑ x ∈ B, m x * (η t x * F (u t x - ε)) ^ 2) +
        (∫ s in t₁..t, ∑' p : X × X, b p.1 p.2 *
          (η s p.1 * F (u s p.1 - ε) - η s p.2 * F (u s p.2 - ε)) ^ 2)
      ≤ 4 * ((∑ x ∈ B, m x * (η t x * F (u t x - ε)) ^ 2) +
          (∫ s in t₁..t, ∑' p : X × X, b p.1 p.2 *
            (η s p.1 * F (u s p.1 - ε) - η s p.2 * F (u s p.2 - ε)) ^ 2)) := by
          dsimp only [η]; linarith
    _ ≤ 4 * (M ^ 2 * (2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ) *
          ∫ s in t₁..t, ∑ x ∈ B, m x * (max (u s x - ε) 0) ^ 2) :=
          mul_le_mul_of_nonneg_left hcac (by norm_num)
    _ = (4 * M ^ 2 * (2 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ)) *
          ∫ s in t₁..t, ∑ x ∈ B, m x * (max (u s x - ε) 0) ^ 2 := by ring
    _ ≤ 668 * M ^ 2 * (1 / (t₂ - t₁) + setSup (pointwiseGradSq b m φ) Set.univ) *
          ∫ s in t₁..t, ∑ x ∈ B, m x * (max (u s x - ε) 0) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hU_int_nn
          have h2 : 2 / (t₂ - t₁) = 2 * (1 / (t₂ - t₁)) := by ring
          rw [h2]; nlinarith

/-! ### Smooth Convex Positive-Part Ramp Approximations -/

/-- Smooth convex positive-part approximation $F_k \in C^1(\mathbb{R})$ (`k : ℕ`) equal to $0$ on
$(-\infty, 0]$, $\frac{k + 1}{2} s^2$ on $[0, \frac{1}{k + 1}]$, and $s - \frac{1}{2(k + 1)}$ on
$[\frac{1}{k + 1}, \infty)$. -/
@[expose] noncomputable def posPartApprox (k : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if s ≤ 1 / ((k : ℝ) + 1) then (((k : ℝ) + 1) / 2) * s ^ 2
  else 1 / (2 * ((k : ℝ) + 1)) + 1 * (s - 1 / ((k : ℝ) + 1))

theorem posPartApprox_def (k : ℕ) (s : ℝ) :
    posPartApprox k s =
      if s ≤ 0 then 0
      else if s ≤ 1 / ((k : ℝ) + 1) then (((k : ℝ) + 1) / 2) * s ^ 2
      else 1 / (2 * ((k : ℝ) + 1)) + 1 * (s - 1 / ((k : ℝ) + 1)) := rfl

/-- Regularity, convexity, derivative bounds, and uniform $O((k + 1)^{-1})$ convergence of
`posPartApprox k` to $s \mapsto \max(s, 0)$. -/
theorem posPartApprox_spec (k : ℕ) :
    ContDiff ℝ 1 (posPartApprox k) ∧
    ConvexOn ℝ Set.univ (posPartApprox k) ∧
    (∀ s ≤ 0, posPartApprox k s = 0) ∧
    (∀ s, 0 ≤ deriv (posPartApprox k) s) ∧
    (∀ s, deriv (posPartApprox k) s ≤ 1) ∧
    ∀ s, 0 ≤ posPartApprox k s ∧ posPartApprox k s ≤ max s 0 ∧
      max s 0 - posPartApprox k s ≤ 1 / (2 * ((k : ℝ) + 1)) := by
  let K : ℝ := (k : ℝ) + 1
  have hK : 0 < K := by positivity
  have hc : 0 < 1 / K := div_pos zero_lt_one hK
  let g : ℝ → ℝ := fun s ↦ (K / 2) * s ^ 2
  let g' : ℝ → ℝ := fun s ↦ K * s
  have hg : ∀ s, HasDerivAt g (g' s) s := fun s ↦
    ((s |> hasDerivAt_id |>.pow 2).const_mul (K / 2)).congr_deriv (by dsimp [g']; ring)
  obtain ⟨hreg, hderiv⟩ := contDiff_threePiece hc hg (by fun_prop) (by simp [g]) (by simp [g'])
    (show g (1 / K) = 1 / (2 * K) by dsimp [g]; field_simp [hK.ne'])
    (show g' (1 / K) = 1 by dsimp [g']; field_simp [hK.ne'])
  have hf_eq : posPartApprox k = fun s ↦
      if s ≤ 0 then 0 else if s ≤ 1 / K then g s else 1 / (2 * K) + 1 * (s - 1 / K) := rfl
  rw [hf_eq]
  have hclamp : (fun s ↦ if s ≤ 0 then 0 else if s ≤ 1 / K then g' s else 1) =
      fun s ↦ min 1 (max 0 (K * s)) := by
    ext s; dsimp only [g']
    split_ifs with hs0 hsc
    · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hK.le hs0), min_eq_right zero_le_one]
    · have hKs_pos : 0 < K * s := mul_pos hK (not_le.mp hs0)
      have hle1 : K * s ≤ 1 := by
        have h := (le_div_iff₀ hK).mp hsc; linarith
      rw [max_eq_right hKs_pos.le, min_eq_right hle1]
    · have hKs_pos : 0 < K * s := mul_pos hK (not_le.mp hs0)
      have hgt1 : 1 < K * s := by
        have h := (div_lt_iff₀ hK).mp (not_le.mp hsc); linarith
      rw [max_eq_right hKs_pos.le, min_eq_left hgt1.le]
  have hmono : Monotone (deriv (fun s ↦
      if s ≤ 0 then 0 else if s ≤ 1 / K then g s else 1 / (2 * K) + 1 * (s - 1 / K))) := by
    rw [hderiv, hclamp]
    exact monotone_const.min (monotone_const.max (monotone_id.const_mul hK.le))
  refine ⟨hreg, hmono.convexOn_univ_of_deriv (contDiff_one_iff_deriv.mp hreg).1,
    fun s hs ↦ by simp [hs], fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [hderiv, hclamp]; exact le_min zero_le_one (le_max_left _ _)
  · rw [hderiv, hclamp]; exact min_le_left _ _
  · dsimp only
    split_ifs with h1 h2
    · rw [max_eq_right h1, sub_self]; exact ⟨le_rfl, le_rfl, by positivity⟩
    · have hs0 : 0 < s := not_le.mp h1
      rw [max_eq_left hs0.le]
      have hKs : K * s ≤ 1 := ((le_div_iff₀ hK).mp h2).trans_eq' (mul_comm _ _)
      have hsq : 0 ≤ (1 - K * s) ^ 2 := sq_nonneg _
      have hle1 : g s ≤ s := by dsimp [g]; nlinarith
      have hdiff : s - g s ≤ 1 / (2 * K) := by
        dsimp [g]; rw [le_div_iff₀ (by positivity : 0 < 2 * K)]; nlinarith
      exact ⟨by dsimp [g]; positivity, hle1, hdiff⟩
    · have hs_gt : 1 / K < s := not_le.mp h2
      have hs0 : 0 < s := hc.trans hs_gt
      rw [max_eq_left hs0.le]
      have hlin : 1 / (2 * K) + 1 * (s - 1 / K) = s - 1 / (2 * K) := by field_simp [hK.ne']; ring
      rw [hlin]
      have h12 : 1 / (2 * K) ≤ 1 / K := div_le_div_of_nonneg_left zero_le_one hK (by linarith)
      have hpos_half : 0 ≤ 1 / (2 * K) := by positivity
      exact ⟨by linarith, by linarith, by linarith⟩

/-- Pointwise quadratic approximation error
$(\max(r, 0))^2 - (\mathrm{posPartApprox}\,k\,r)^2 \le \max(r, 0) / (k + 1)$. -/
theorem sq_posPart_sub_posPartApprox_le (k : ℕ) (r : ℝ) :
    (max r 0) ^ 2 - (posPartApprox k r) ^ 2 ≤ max r 0 / ((k : ℝ) + 1) := by
  obtain ⟨h0r, _, hgapr⟩ := (posPartApprox_spec k).2.2.2.2.2 r
  calc (max r 0) ^ 2 - (posPartApprox k r) ^ 2
      = (max r 0 - posPartApprox k r) * (max r 0 + posPartApprox k r) := by ring
    _ ≤ (1 / (2 * ((k : ℝ) + 1))) * (2 * max r 0) :=
        mul_le_mul hgapr (by linarith [le_max_right r 0])
          (add_nonneg (le_max_right r 0) h0r) (by positivity)
    _ = max r 0 / ((k : ℝ) + 1) := by field_simp

/-- **Counterexample on $\mathbb{Z}$ for linear vs. squared $\sup_{\mathbb{R}} F'$**: on
$(\mathbb{Z}, \mathrm{intGraphWeight}, 1)$, there exist a finite nonempty $B \subseteq
\mathbb{Z}$, $0 < t_1 < t_2 \le T$, $0 \le \varphi \le \mathbf{1}_{B^\circ}$, a constant positive
heat solution $u$, and a convex $F \in C^1(\mathbb{R})$ with $F|_{(-\infty, 0]} = 0$, $F' \ge 0$,
and bounded derivative such that the un-squared linear factor $668 (\sup_{\mathbb{R}} F')$ in
`energy_estimate_comp_sub` fails at $t = T$. -/
theorem exists_counterexample_lem_energyestimate_linear_sup_int :
    ∃ (B : Finset ℤ) (t₁ t₂ T t : ℝ) (φ : ℤ → ℝ) (u : ℝ → ℤ → ℝ) (F : ℝ → ℝ) (ε : ℝ),
      0 < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ t ∧ t ≤ T ∧ B.Nonempty ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ Set.indicator (combInterior intGraphWeight (B : Set ℤ)) 1 x) ∧
      (∀ s ∈ Set.Icc t₁ T, ∀ x : ℤ, 0 ≤ u s x) ∧
      IsHeatSolutionOn intGraphWeight (fun _ ↦ 1) t₁ T (B : Set ℤ) u ∧
      ContDiff ℝ 1 F ∧ ConvexOn ℝ Set.univ F ∧ (∀ s ≤ 0, F s = 0) ∧
      (∀ s, 0 ≤ deriv F s) ∧ BddAbove (Set.range (deriv F)) ∧ 0 ≤ ε ∧
      (let η : ℝ → ℤ → ℝ := fun s x ↦ timeCutoff t₁ t₂ s * φ x
       ¬ (4 * (∑ x ∈ B, (1 : ℝ) * (η t x * F (u t x - ε)) ^ 2) +
            (∫ s in t₁..t, ∑' p : ℤ × ℤ, intGraphWeight p.1 p.2 *
              (η s p.1 * F (u s p.1 - ε) - η s p.2 * F (u s p.2 - ε)) ^ 2) ≤
          668 * sSup (Set.range (deriv F)) *
            (1 / (t₂ - t₁) + setSup (pointwiseGradSq intGraphWeight (fun _ ↦ 1) φ) Set.univ) *
            ∫ s in t₁..t, ∑ x ∈ B, (1 : ℝ) * (max (u s x - ε) 0) ^ 2)) := by
  obtain ⟨h0_reg, h0_conv, h0_zero, h0_nn, h0_le1, _⟩ := posPartApprox_spec 0
  obtain ⟨hφ0, hφB, hgrad_le⟩ := int_origin_cutoff_spec
  let F : ℝ → ℝ := fun s ↦ 2000 * posPartApprox 0 s
  let B : Finset ℤ := {-1, 0, 1}
  let φ : ℤ → ℝ := Set.indicator ({0} : Set ℤ) 1
  let u : ℝ → ℤ → ℝ := fun _ _ ↦ 2
  have hF_deriv : ∀ s, deriv F s = 2000 * deriv (posPartApprox 0) s := fun s ↦
    deriv_const_mul 2000 ((contDiff_one_iff_deriv.mp h0_reg).1 s)
  have hF_bdd : BddAbove (Set.range (deriv F)) :=
    ⟨2000, by rintro _ ⟨s, rfl⟩; rw [hF_deriv]; linarith [h0_le1 s]⟩
  refine ⟨B, 1, 2, 2, 2, φ, u, F, 0, zero_lt_one, by norm_num, le_rfl, le_rfl,
    ⟨0, by simp [B]⟩, hφ0, hφB, fun _ _ _ ↦ by norm_num [u],
    ⟨fun _ ↦ continuousOn_const, fun x _ ↦ ⟨fun _ ↦ 0, continuousOn_const,
      fun s _ ↦ hasDerivAt_const s (2 : ℝ), fun s _ ↦ by
        simp [weightedFormalLaplacian_apply, formalLaplacian_def, u]⟩⟩,
    contDiff_const.mul h0_reg, h0_conv.smul (by norm_num : (0 : ℝ) ≤ 2000),
    fun s hs ↦ by simp [F, h0_zero s hs],
    fun s ↦ by rw [hF_deriv]; exact mul_nonneg (by norm_num) (h0_nn s),
    hF_bdd, le_rfl, ?_⟩
  dsimp only
  intro hbad
  have hF2 : F 2 = 3000 := by norm_num [F, posPartApprox_def]
  have hχ2 : timeCutoff 1 2 2 = 1 := timeCutoff_of_ge (by norm_num) le_rfl
  have hlhs_term :
      ∑ x ∈ B, (1 : ℝ) * (timeCutoff 1 2 2 * φ x * F (u 2 x - 0)) ^ 2 = 9000000 := by
    have hB : B = insert (-1) (insert 0 {1}) := rfl
    rw [hB, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [φ, hχ2, u, hF2]; norm_num
  have hint_nn : 0 ≤ ∫ s in (1 : ℝ)..2, ∑' p : ℤ × ℤ, intGraphWeight p.1 p.2 *
      (timeCutoff 1 2 s * φ p.1 * F (u s p.1 - 0) -
        timeCutoff 1 2 s * φ p.2 * F (u s p.2 - 0)) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) fun _ ↦
      tsum_nonneg fun p ↦ mul_nonneg (isGraphWeight_intGraphWeight.nonneg p.1 p.2) (sq_nonneg _)
  have hsupF' : sSup (Set.range (deriv F)) ≤ 2000 :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨s, rfl⟩; rw [hF_deriv]; linarith [h0_le1 s])
  have hsupF'_nn : 0 ≤ sSup (Set.range (deriv F)) :=
    (by rw [hF_deriv]; exact mul_nonneg (by norm_num) (h0_nn 0) : 0 ≤ deriv F 0).trans
      (le_csSup hF_bdd ⟨0, rfl⟩)
  have hgrad_nn := setSup_nonneg (pointwiseGradSq intGraphWeight (fun _ ↦ 1) φ) Set.univ
  have hrhs_int : (∫ s in (1 : ℝ)..2, ∑ x ∈ B, (1 : ℝ) * (max (u s x - 0) 0) ^ 2) = 12 := by
    have hsum12 : ∀ s : ℝ, ∑ x ∈ B, (1 : ℝ) * (max (u s x - 0) 0) ^ 2 = 12 := fun _ ↦ by
      have hB : B = insert (-1) (insert 0 {1}) := rfl
      rw [hB, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [u]
    simp_rw [hsum12]; norm_num
  rw [hlhs_term, hrhs_int] at hbad
  have hlhs_ge : (36000000 : ℝ) ≤ 4 * 9000000 +
      ∫ s in (1 : ℝ)..2, ∑' p : ℤ × ℤ, intGraphWeight p.1 p.2 *
        (timeCutoff 1 2 s * φ p.1 * F (u s p.1 - 0) -
          timeCutoff 1 2 s * φ p.2 * F (u s p.2 - 0)) ^ 2 := by
    linarith [show (4 : ℝ) * 9000000 = 36000000 by norm_num]
  have hrhs_bound :
      668 * sSup (Set.range (deriv F)) *
        (1 / (2 - 1) + setSup (pointwiseGradSq intGraphWeight (fun _ ↦ 1) φ) Set.univ) * 12 ≤
      32064000 := by
    have hfac1 : 0 ≤ 1 / (2 - (1 : ℝ)) +
        setSup (pointwiseGradSq intGraphWeight (fun _ ↦ 1) φ) Set.univ := by linarith
    have hfac2 : 1 / (2 - (1 : ℝ)) +
        setSup (pointwiseGradSq intGraphWeight (fun _ ↦ 1) φ) Set.univ ≤ 2 := by linarith [hgrad_le]
    nlinarith
  have hcontr : (36000000 : ℝ) ≤ 32064000 := hlhs_ge.trans (hbad.trans hrhs_bound)
  norm_num at hcontr

end MaximalAndEnergy

end Papers.arxiv_2410_11715

end
