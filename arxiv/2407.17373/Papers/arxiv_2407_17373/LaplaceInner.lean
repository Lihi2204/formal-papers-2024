module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17373.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Oscillation Moduli, Maximal Continuity Radii, and Inner Quantitative Laplace Principle

Formalizes the inner and outer oscillation moduli, maximal continuity radii, regularity and
denominator lower bounds for the inner consensus map, the abstract weighted-barycenter Laplace
inequality, and the quantitative Laplace principle for the inner consensus point (Proposition 3.1).

## Main declarations

- **Moduli and maximal radii**:
  - `Papers.«arxiv-2407.17373».innerModulus`, `innerModulus_def`, `innerModulus_nonneg`,
    `abs_sub_le_innerModulus`, `innerModulus_le_iff`.
  - `Papers.«arxiv-2407.17373».outerModulus`, `outerModulus_def`, `outerModulus_nonneg`,
    `abs_sub_le_outerModulus`, `outerModulus_le_iff`.
  - `Papers.«arxiv-2407.17373».innerRadius`, `innerRadius_def`, `isGreatest_innerRadius`,
    `innerRadius_pos`, `innerRadius_le_R0`, `innerModulus_innerRadius_le`.
  - `Papers.«arxiv-2407.17373».outerRadius`, `outerRadius_def`, `isGreatest_outerRadius`,
    `outerRadius_pos`, `outerRadius_le_R0`, `outerModulus_outerRadius_le`.
- **Inner consensus regularity and denominator lower bounds**:
  - `integral_cboWeight_inner_ge`, `integral_cboWeight_inner_pos`,
    `continuous_innerConsensus`, `measurable_innerConsensus`.
- **Weighted barycenter estimate and inner quantitative Laplace principle**:
  - `norm_sub_weightedBarycenter_le`
  - `norm_yBar_sub_innerConsensus_le_of_radius`, `norm_yBar_sub_innerConsensus_le`.

## Source correspondence

- `propY` (`CBO_for_MinMax_Problems.tex`, lines 561--618, Proposition 3.1 under inner
  clauses `IsInnerMinMaxLandscape` of Assumption 1 (i)--(v)): `innerModulus`, `innerRadius`,
  `isGreatest_innerRadius`, `norm_yBar_sub_innerConsensus_le_of_radius`,
  `norm_yBar_sub_innerConsensus_le`.
- `propX` setup (`CBO_for_MinMax_Problems.tex`, lines 622--650, Proposition 3.2):
  `outerModulus`, `outerRadius`, `isGreatest_outerRadius`, `outerRadius_pos`,
  `outerRadius_le_R0`, `outerModulus_outerRadius_le`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2407_17373

/-! ### Oscillation Moduli and Maximal Radii -/

section ModuliAndRadii

section ModulusDefs

variable {d : ℕ}
  (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Inner oscillation modulus `E_r(x) = sup_{y ∈ B_r(yBar(x))} |E(x, y) - E(x, yBar(x))|`. -/
@[expose] noncomputable def innerModulus (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun y ↦ |E x y - E x (yBar x)|) '' linfClosedBall (yBar x) r)

lemma innerModulus_def (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    innerModulus E yBar r x =
      sSup ((fun y ↦ |E x y - E x (yBar x)|) '' linfClosedBall (yBar x) r) := rfl

/-- Outer oscillation modulus
`E_r = sup_{x ∈ B_r(xStar)} |E(x, yBar(x)) - E(xStar, yBar(xStar))|`. -/
@[expose] noncomputable def outerModulus (xStar : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  sSup ((fun x ↦ |E x (yBar x) - E xStar (yBar xStar)|) '' linfClosedBall xStar r)

lemma outerModulus_def (xStar : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    outerModulus E yBar xStar r =
      sSup ((fun x ↦ |E x (yBar x) - E xStar (yBar xStar)|) '' linfClosedBall xStar r) := rfl

/-- Maximal inner continuity radius `sup {s ∈ (0, R0] | ∀ x, innerModulus E yBar s x ≤ q}`. -/
@[expose] noncomputable def innerRadius (R0 q : ℝ) : ℝ :=
  sSup {s : ℝ | s ∈ Set.Ioc 0 R0 ∧ ∀ x, innerModulus E yBar s x ≤ q}

lemma innerRadius_def (R0 q : ℝ) :
    innerRadius E yBar R0 q =
      sSup {s : ℝ | s ∈ Set.Ioc 0 R0 ∧ ∀ x, innerModulus E yBar s x ≤ q} := rfl

/-- Maximal outer continuity radius `sup {s ∈ (0, R0] | outerModulus E yBar xStar s ≤ qStar}`. -/
@[expose] noncomputable def outerRadius (xStar : EuclideanSpace ℝ (Fin d)) (R0 qStar : ℝ) : ℝ :=
  sSup {s : ℝ | s ∈ Set.Ioc 0 R0 ∧ outerModulus E yBar xStar s ≤ qStar}

lemma outerRadius_def (xStar : EuclideanSpace ℝ (Fin d)) (R0 qStar : ℝ) :
    outerRadius E yBar xStar R0 qStar =
      sSup {s : ℝ | s ∈ Set.Ioc 0 R0 ∧ outerModulus E yBar xStar s ≤ qStar} := rfl

end ModulusDefs

/-- The inner oscillation modulus is always nonnegative. -/
theorem innerModulus_nonneg {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ innerModulus E yBar r x := by
  rw [innerModulus_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ abs_nonneg _

/-- The outer oscillation modulus is always nonnegative. -/
theorem outerModulus_nonneg {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (r : ℝ) :
    0 ≤ outerModulus E yBar xStar r := by
  rw [outerModulus_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ abs_nonneg _

private lemma exists_seq_tendsto_sSup {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ S) ∧ Tendsto u atTop (nhds (sSup S)) := by
  have hEx : ∀ n : ℕ, ∃ s ∈ S, sSup S - 1 / ((n : ℝ) + 1) < s := fun n ↦
    exists_lt_of_lt_csSup hne (sub_lt_self _ (by positivity))
  choose u hu_mem hu_gt using hEx
  refine ⟨u, hu_mem, tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
    (Eventually.of_forall fun n ↦ le_of_lt (hu_gt n))
    (Eventually.of_forall fun n ↦ le_csSup hbdd (hu_mem n))⟩
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub h0

private lemma radial_scale_mem_linfClosedBall {d : ℕ} {c v : EuclideanSpace ℝ (Fin d)} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hv : v ∈ linfClosedBall c r) :
    c + (s / r) • (v - c) ∈ linfClosedBall c s := by
  intro k
  have h1 : (c + (s / r) • (v - c)) k - c k = (s / r) * (v k - c k) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [h1, abs_mul, abs_of_nonneg (div_nonneg hs hr.le)]
  calc (s / r) * |v k - c k| ≤ (s / r) * r :=
        mul_le_mul_of_nonneg_left (hv k) (div_nonneg hs hr.le)
    _ = s := div_mul_cancel₀ s hr.ne'

private lemma tendsto_radial_scale {d : ℕ} {c v : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : r ≠ 0)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds r)) :
    Tendsto (fun n ↦ c + (u n / r) • (v - c)) atTop (nhds v) := by
  have hdiv : Tendsto (fun n ↦ u n / r) atTop (nhds 1) := by
    simpa [div_self hr] using hu.div_const r
  have hsmul : Tendsto (fun n ↦ (u n / r) • (v - c)) atTop (nhds ((1 : ℝ) • (v - c))) :=
    hdiv.smul_const (v - c)
  simpa [one_smul, add_sub_cancel] using (tendsto_const_nhds (x := c)).add hsmul

section InnerLandscapeModuli

variable {d : ℕ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {cLow cHigh EInf eta nu R0 : ℝ}

private lemma bddAbove_innerModulus_image
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun y ↦ |E x y - E x (yBar x)|) '' linfClosedBall (yBar x) r) := by
  refine ⟨cHigh - cLow, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  rw [abs_le]
  constructor <;> linarith [hLow x y, hHigh x y, hLow x (yBar x), hHigh x (yBar x)]

/-- Any point in `linfClosedBall (yBar x) r` has oscillation bounded by
`innerModulus E yBar r x`. -/
theorem abs_sub_le_innerModulus
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    {r : ℝ} {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ linfClosedBall (yBar x) r) :
    |E x y - E x (yBar x)| ≤ innerModulus E yBar r x := by
  rw [innerModulus_def]
  exact le_csSup (bddAbove_innerModulus_image hLow hHigh r x) ⟨y, hy, rfl⟩

/-- Characterization of `innerModulus E yBar r x ≤ q` for `0 ≤ r`. -/
theorem innerModulus_le_iff
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    {r q : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    innerModulus E yBar r x ≤ q ↔
      ∀ y ∈ linfClosedBall (yBar x) r, |E x y - E x (yBar x)| ≤ q := by
  rw [innerModulus_def, csSup_le_iff (bddAbove_innerModulus_image hLow hHigh r x)
    ⟨0, yBar x, center_mem_linfClosedBall hr, by simp⟩]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Under `IsInnerMinMaxLandscape`, for every `q > 0`, `innerRadius E yBar R0 q` attains the
maximum of `{s ∈ (0, R0] | ∀ x, innerModulus E yBar s x ≤ q}`. -/
theorem isGreatest_innerRadius
    (h : IsInnerMinMaxLandscape E yBar cLow cHigh EInf eta nu R0) {q : ℝ} (hq : 0 < q) :
    IsGreatest {s : ℝ | s ∈ Set.Ioc 0 R0 ∧ ∀ x, innerModulus E yBar s x ≤ q}
      (innerRadius E yBar R0 q) := by
  set S : Set ℝ := {s : ℝ | s ∈ Set.Ioc 0 R0 ∧ ∀ x, innerModulus E yBar s x ≤ q}
  obtain ⟨s₀, hs₀_Ioc, hs₀_mod⟩ := h.unifMod_y q hq
  have hs₀_mem : s₀ ∈ S :=
    ⟨hs₀_Ioc, fun x ↦ (innerModulus_le_iff h.cLow_le h.le_cHigh hs₀_Ioc.1.le x).mpr (hs₀_mod x)⟩
  have hne : S.Nonempty := ⟨s₀, hs₀_mem⟩
  have hbdd : BddAbove S := ⟨R0, fun _ hs ↦ hs.1.2⟩
  set r := innerRadius E yBar R0 q
  have hr_eq : r = sSup S := innerRadius_def E yBar R0 q
  have hr_pos : 0 < r := lt_of_lt_of_le hs₀_Ioc.1 (hr_eq ▸ le_csSup hbdd hs₀_mem)
  have hr_le : r ≤ R0 := hr_eq ▸ csSup_le hne fun _ hs ↦ hs.1.2
  refine ⟨⟨⟨hr_pos, hr_le⟩, fun x ↦ ?_⟩, fun s hs ↦ hr_eq ▸ le_csSup hbdd hs⟩
  rw [innerModulus_le_iff h.cLow_le h.le_cHigh hr_pos.le x]
  intro y hy
  obtain ⟨u, hu_mem, hu_lim⟩ := exists_seq_tendsto_sSup hne hbdd
  rw [← hr_eq] at hu_lim
  have hyn_le : ∀ n, |E x (yBar x + (u n / r) • (y - yBar x)) - E x (yBar x)| ≤ q := fun n ↦
    (abs_sub_le_innerModulus h.cLow_le h.le_cHigh
      (radial_scale_mem_linfClosedBall hr_pos (hu_mem n).1.1.le hy)).trans ((hu_mem n).2 x)
  have hcont : Continuous (fun z ↦ |E x z - E x (yBar x)|) :=
    ((h.continuous_E.comp (continuous_const.prodMk continuous_id)).sub continuous_const).abs
  exact le_of_tendsto ((hcont.tendsto y).comp (tendsto_radial_scale hr_pos.ne' hu_lim))
    (Eventually.of_forall hyn_le)

/-- `innerRadius E yBar R0 q` is strictly positive for `0 < q`. -/
theorem innerRadius_pos
    (h : IsInnerMinMaxLandscape E yBar cLow cHigh EInf eta nu R0) {q : ℝ} (hq : 0 < q) :
    0 < innerRadius E yBar R0 q :=
  (isGreatest_innerRadius h hq).1.1.1

/-- `innerRadius E yBar R0 q` is at most `R0` for `0 < q`. -/
theorem innerRadius_le_R0
    (h : IsInnerMinMaxLandscape E yBar cLow cHigh EInf eta nu R0) {q : ℝ} (hq : 0 < q) :
    innerRadius E yBar R0 q ≤ R0 :=
  (isGreatest_innerRadius h hq).1.1.2

/-- The inner modulus at `innerRadius E yBar R0 q` is uniformly at most `q`. -/
theorem innerModulus_innerRadius_le
    (h : IsInnerMinMaxLandscape E yBar cLow cHigh EInf eta nu R0) {q : ℝ} (hq : 0 < q)
    (x : EuclideanSpace ℝ (Fin d)) :
    innerModulus E yBar (innerRadius E yBar R0 q) x ≤ q :=
  (isGreatest_innerRadius h hq).1.2 x

end InnerLandscapeModuli

section LandscapeModuli

variable {d : ℕ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {xStar yStar : EuclideanSpace ℝ (Fin d)}
  {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar : ℝ}
  (h : IsMinMaxLandscape E xStar yStar yBar cLow cHigh L cBar1 cBar2 EInf eta nu R0
    EInfStar etaStar)
include h

private lemma continuous_yBar_of_landscape : Continuous yBar := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / cBar1, div_pos hε h.cBar1_pos, fun x' hx' ↦ ?_⟩
  rw [dist_eq_norm] at hx' ⊢
  calc ‖yBar x' - yBar x‖ ≤ cBar1 * ‖x' - x‖ := h.lip_yBar x' x
    _ < cBar1 * (ε / cBar1) := mul_lt_mul_of_pos_left hx' h.cBar1_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt h.cBar1_pos)

private lemma continuous_upperObj_of_landscape : Continuous (fun x ↦ E x (yBar x)) :=
  h.continuous_E.comp (continuous_id.prodMk (continuous_yBar_of_landscape h))

private lemma bddAbove_outerModulus_image (r : ℝ) :
    BddAbove ((fun x ↦ |E x (yBar x) - E xStar (yBar xStar)|) '' linfClosedBall xStar r) := by
  refine ⟨cHigh - cLow, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  rw [abs_le]
  constructor <;> linarith [h.cLow_le x (yBar x), h.le_cHigh x (yBar x),
    h.cLow_le xStar (yBar xStar), h.le_cHigh xStar (yBar xStar)]

/-- Any point in `linfClosedBall xStar r` has upper-envelope oscillation bounded by
`outerModulus E yBar xStar r`. -/
theorem abs_sub_le_outerModulus
    {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ linfClosedBall xStar r) :
    |E x (yBar x) - E xStar (yBar xStar)| ≤ outerModulus E yBar xStar r := by
  rw [outerModulus_def]
  exact le_csSup (bddAbove_outerModulus_image h r) ⟨x, hx, rfl⟩

/-- Characterization of `outerModulus E yBar xStar r ≤ q` for `0 ≤ r`. -/
theorem outerModulus_le_iff {r q : ℝ} (hr : 0 ≤ r) :
    outerModulus E yBar xStar r ≤ q ↔
      ∀ x ∈ linfClosedBall xStar r, |E x (yBar x) - E xStar (yBar xStar)| ≤ q := by
  rw [outerModulus_def, csSup_le_iff (bddAbove_outerModulus_image h r)
    ⟨0, xStar, center_mem_linfClosedBall hr, by simp⟩]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Under `IsMinMaxLandscape`, for every `qStar > 0`, `outerRadius E yBar xStar R0 qStar` attains
the maximum of `{s ∈ (0, R0] | outerModulus E yBar xStar s ≤ qStar}`. -/
theorem isGreatest_outerRadius {qStar : ℝ} (hqStar : 0 < qStar) :
    IsGreatest {s : ℝ | s ∈ Set.Ioc 0 R0 ∧ outerModulus E yBar xStar s ≤ qStar}
      (outerRadius E yBar xStar R0 qStar) := by
  set S : Set ℝ := {s : ℝ | s ∈ Set.Ioc 0 R0 ∧ outerModulus E yBar xStar s ≤ qStar}
  obtain ⟨s₀, hs₀_Ioc, hs₀_mod⟩ := h.unifMod_x qStar hqStar
  have hs₀_mem : s₀ ∈ S := ⟨hs₀_Ioc, (outerModulus_le_iff h hs₀_Ioc.1.le).mpr hs₀_mod⟩
  have hne : S.Nonempty := ⟨s₀, hs₀_mem⟩
  have hbdd : BddAbove S := ⟨R0, fun _ hs ↦ hs.1.2⟩
  set r := outerRadius E yBar xStar R0 qStar
  have hr_eq : r = sSup S := outerRadius_def E yBar xStar R0 qStar
  have hr_pos : 0 < r := lt_of_lt_of_le hs₀_Ioc.1 (hr_eq ▸ le_csSup hbdd hs₀_mem)
  have hr_le : r ≤ R0 := hr_eq ▸ csSup_le hne fun _ hs ↦ hs.1.2
  refine ⟨⟨⟨hr_pos, hr_le⟩, ?_⟩, fun s hs ↦ hr_eq ▸ le_csSup hbdd hs⟩
  rw [outerModulus_le_iff h hr_pos.le]
  intro x hx
  obtain ⟨u, hu_mem, hu_lim⟩ := exists_seq_tendsto_sSup hne hbdd
  rw [← hr_eq] at hu_lim
  have hxn_le : ∀ n, |E (xStar + (u n / r) • (x - xStar))
      (yBar (xStar + (u n / r) • (x - xStar))) - E xStar (yBar xStar)| ≤ qStar := fun n ↦
    (abs_sub_le_outerModulus h
      (radial_scale_mem_linfClosedBall hr_pos (hu_mem n).1.1.le hx)).trans (hu_mem n).2
  have hcont : Continuous (fun z ↦ |E z (yBar z) - E xStar (yBar xStar)|) :=
    ((continuous_upperObj_of_landscape h).sub continuous_const).abs
  exact le_of_tendsto ((hcont.tendsto x).comp (tendsto_radial_scale hr_pos.ne' hu_lim))
    (Eventually.of_forall hxn_le)

/-- `outerRadius E yBar xStar R0 qStar` is strictly positive for `0 < qStar`. -/
theorem outerRadius_pos {qStar : ℝ} (hqStar : 0 < qStar) :
    0 < outerRadius E yBar xStar R0 qStar :=
  (isGreatest_outerRadius h hqStar).1.1.1

/-- `outerRadius E yBar xStar R0 qStar` is at most `R0` for `0 < qStar`. -/
theorem outerRadius_le_R0 {qStar : ℝ} (hqStar : 0 < qStar) :
    outerRadius E yBar xStar R0 qStar ≤ R0 :=
  (isGreatest_outerRadius h hqStar).1.1.2

/-- The outer modulus at `outerRadius E yBar xStar R0 qStar` is at most `qStar`. -/
theorem outerModulus_outerRadius_le {qStar : ℝ} (hqStar : 0 < qStar) :
    outerModulus E yBar xStar (outerRadius E yBar xStar R0 qStar) ≤ qStar :=
  (isGreatest_outerRadius h hqStar).1.2

end LandscapeModuli

end ModuliAndRadii

/-! ### Continuity and Weight Lower Bounds for Inner Consensus Maps -/

section InnerRegularity

private lemma continuous_cboWeight_comp {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hE : Continuous (Function.uncurry E)) (α : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ cboWeight E α (f z) (g z)) := by
  simp only [cboWeight_apply]
  exact Real.continuous_exp.comp (continuous_const.mul (hE.comp (hf.prodMk hg)))

private lemma integrable_of_continuous_nonneg_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hf : Continuous f) (hnn : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ C) :
    Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn z)]; exact hle z)

private lemma integrable_smul_of_continuous_nonneg_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hInt : Integrable (fun z ↦ ‖z‖) μ)
    (hw : Continuous w) (hnn : ∀ z, 0 ≤ w z) (hle : ∀ z, w z ≤ C) :
    Integrable (fun z ↦ w z • z) μ :=
  Integrable.mono' (hInt.const_mul C) (hw.smul continuous_id).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn z)]
      exact mul_le_mul_of_nonneg_right (hle z) (norm_nonneg z))

variable {d : ℕ} {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma cboWeight_inner_le {cHigh : ℝ} (hHigh : ∀ x y, E x y ≤ cHigh)
    {β : ℝ} (hβ : 0 ≤ β) (x y : EuclideanSpace ℝ (Fin d)) :
    cboWeight E (-β) x y ≤ Real.exp (β * cHigh) := by
  rw [cboWeight_apply, neg_neg]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hHigh x y) hβ)

private lemma le_cboWeight_inner {cLow : ℝ} (hLow : ∀ x y, cLow ≤ E x y)
    {β : ℝ} (hβ : 0 ≤ β) (x y : EuclideanSpace ℝ (Fin d)) :
    Real.exp (β * cLow) ≤ cboWeight E (-β) x y := by
  rw [cboWeight_apply, neg_neg]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hLow x y) hβ)

private lemma integrable_cboWeight_inner
    {cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E)) (hHigh : ∀ x y, E x y ≤ cHigh)
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ cboWeight E (-β) x y) ρY :=
  integrable_of_continuous_nonneg_le
    (continuous_cboWeight_comp hE_cont (-β) continuous_const continuous_id)
    (fun y ↦ (cboWeight_pos E (-β) x y).le) (cboWeight_inner_le hHigh hβ x)

private lemma integrable_cboWeight_inner_smul
    {cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E)) (hHigh : ∀ x y, E x y ≤ cHigh)
    {ρY : Measure (EuclideanSpace ℝ (Fin d))}
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY)
    {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ cboWeight E (-β) x y • y) ρY :=
  integrable_smul_of_continuous_nonneg_le hIntY
    (continuous_cboWeight_comp hE_cont (-β) continuous_const continuous_id)
    (fun y ↦ (cboWeight_pos E (-β) x y).le) (cboWeight_inner_le hHigh hβ x)

/-- Uniform positive lower bound `exp (β * cLow) ≤ ∫ y, cboWeight E (-β) x y ∂ρY`. -/
theorem integral_cboWeight_inner_ge
    {cLow : ℝ} (hE_cont : Continuous (Function.uncurry E)) (hLow : ∀ x y, cLow ≤ E x y)
    {cHigh : ℝ} (hHigh : ∀ x y, E x y ≤ cHigh)
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (β * cLow) ≤ ∫ y, cboWeight E (-β) x y ∂ρY := by
  have hconst : ∫ _y, Real.exp (β * cLow) ∂ρY = Real.exp (β * cLow) := by simp
  rw [← hconst]
  exact integral_mono (integrable_const _) (integrable_cboWeight_inner hE_cont hHigh hβ x)
    (le_cboWeight_inner hLow hβ x)

/-- Strict positivity of the inner CBO normalizing denominator `∫ y, cboWeight E (-β) x y ∂ρY`. -/
theorem integral_cboWeight_inner_pos
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∫ y, cboWeight E (-β) x y ∂ρY :=
  lt_of_lt_of_le (Real.exp_pos _) (integral_cboWeight_inner_ge hE_cont hLow hHigh hβ x)

/-- Continuity of the inner consensus map `x ↦ innerConsensus E β ρY x` via dominated
convergence. -/
theorem continuous_innerConsensus
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY) {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (innerConsensus E β ρY) := by
  have hden_cont : Continuous (fun x ↦ ∫ y, cboWeight E (-β) x y ∂ρY) :=
    continuous_of_dominated (bound := fun _ ↦ Real.exp (β * cHigh))
      (fun x ↦ (continuous_cboWeight_comp hE_cont (-β)
        continuous_const continuous_id).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (cboWeight_pos E (-β) x y)]
        exact cboWeight_inner_le hHigh hβ x y)
      (integrable_const _)
      (Eventually.of_forall fun y ↦
        continuous_cboWeight_comp hE_cont (-β) continuous_id continuous_const)
  have hnum_cont : Continuous (fun x ↦ ∫ y, cboWeight E (-β) x y • y ∂ρY) :=
    continuous_of_dominated (bound := fun y ↦ Real.exp (β * cHigh) * ‖y‖)
      (fun x ↦ ((continuous_cboWeight_comp hE_cont (-β)
        continuous_const continuous_id).smul continuous_id).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (cboWeight_pos E (-β) x y)]
        exact mul_le_mul_of_nonneg_right (cboWeight_inner_le hHigh hβ x y) (norm_nonneg y))
      (hIntY.const_mul _)
      (Eventually.of_forall fun y ↦
        (continuous_cboWeight_comp hE_cont (-β) continuous_id continuous_const).smul
          continuous_const)
  have hEq : innerConsensus E β ρY = fun x ↦
      (∫ y, cboWeight E (-β) x y ∂ρY)⁻¹ • ∫ y, cboWeight E (-β) x y • y ∂ρY :=
    funext fun x ↦ innerConsensus_apply E β ρY x
  rw [hEq]
  exact (hden_cont.inv₀ fun x ↦
    ne_of_gt (integral_cboWeight_inner_pos hE_cont hLow hHigh hβ x)).smul hnum_cont

/-- Measurability of the inner consensus map `x ↦ innerConsensus E β ρY x`. -/
theorem measurable_innerConsensus
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY) {β : ℝ} (hβ : 0 ≤ β) :
    Measurable (innerConsensus E β ρY) :=
  (continuous_innerConsensus hE_cont hLow hHigh hIntY hβ).measurable

end InnerRegularity

/-! ### Abstract Weighted Barycenter and Inner Quantitative Laplace Principle -/

section InnerQuantitativeLaplace

private lemma integrable_norm_sub {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hInt : Integrable (fun z ↦ ‖z‖) μ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ ‖z - z₀‖) μ := by
  refine Integrable.mono' (hInt.add (integrable_const ‖z₀‖))
    ((continuous_id.sub continuous_const).norm.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact norm_sub_le z z₀

/-- Abstract quantitative Laplace principle for a normalized positive-weight barycenter
`(∫ z, w z ∂μ)⁻¹ • ∫ z, w z • z ∂μ`: if `w ≥ cB > 0` on a measurable set `B` and
`w ≤ gap * cB` outside `{z | ‖z - z₀‖ ≤ rTilde}`, then
`‖z₀ - barycenter‖ ≤ rTilde + gap / (μ B).toReal * ∫ z, ‖z - z₀‖ ∂μ`. -/
theorem norm_sub_weightedBarycenter_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {Wmax rTilde cB gap : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin d)} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hInt : Integrable (fun z ↦ ‖z‖) μ)
    (hw_int : Integrable w μ)
    (hw_smul_int : Integrable (fun z ↦ w z • z) μ)
    (hw_pos : ∀ z, 0 < w z)
    (hw_le : ∀ z, w z ≤ Wmax)
    (hrTilde : 0 ≤ rTilde) (hcB : 0 < cB) (hgap : 0 ≤ gap)
    (hB_meas : MeasurableSet B) (hB_pos : 0 < (μ B).toReal)
    (hB_ge : ∀ z ∈ B, cB ≤ w z)
    (hDc_le : ∀ z, rTilde < ‖z - z₀‖ → w z ≤ gap * cB) :
    ‖z₀ - (∫ z, w z ∂μ)⁻¹ • ∫ z, w z • z ∂μ‖ ≤
      rTilde + gap / (μ B).toReal * ∫ z, ‖z - z₀‖ ∂μ := by
  set Z := ∫ z, w z ∂μ
  have hZ_ge : (μ B).toReal * cB ≤ Z := by
    have h1 : (μ B).toReal * cB = ∫ _z in B, cB ∂μ := by simp [Measure.real, smul_eq_mul]
    rw [h1]
    exact (setIntegral_mono_on (integrableOn_const (by simp)) hw_int.integrableOn hB_meas
      hB_ge).trans (setIntegral_le_integral hw_int (Eventually.of_forall fun z ↦ (hw_pos z).le))
  have hZ_pos : 0 < Z := lt_of_lt_of_le (mul_pos hB_pos hcB) hZ_ge
  have hdiff : z₀ - Z⁻¹ • ∫ z, w z • z ∂μ = Z⁻¹ • ∫ z, w z • (z₀ - z) ∂μ := by
    have hsub : ∫ z, w z • (z₀ - z) ∂μ = Z • z₀ - ∫ z, w z • z ∂μ := by
      have h1 : (fun z ↦ w z • (z₀ - z)) = fun z ↦ w z • z₀ - w z • z :=
        funext fun z ↦ smul_sub (w z) z₀ z
      rw [h1, integral_sub (hw_int.smul_const z₀) hw_smul_int, integral_smul_const]
    rw [hsub, smul_sub, smul_smul, inv_mul_cancel₀ hZ_pos.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ_pos)]
  have hnorm_le : ‖∫ z, w z • (z₀ - z) ∂μ‖ ≤ ∫ z, w z * ‖z - z₀‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall ?_))
    intro z; dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw_pos z), norm_sub_rev]
  have hInt_sub : Integrable (fun z ↦ ‖z - z₀‖) μ := integrable_norm_sub hInt z₀
  have hwg_int : Integrable (fun z ↦ w z * ‖z - z₀‖) μ :=
    Integrable.mono' (hInt_sub.const_mul Wmax)
      (hw_int.aestronglyMeasurable.mul hInt_sub.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_pos z).le (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hw_le z) (norm_nonneg _))
  set D : Set (EuclideanSpace ℝ (Fin d)) := {z | ‖z - z₀‖ ≤ rTilde}
  have hD_meas : MeasurableSet D :=
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hD_le : ∫ z in D, w z * ‖z - z₀‖ ∂μ ≤ Z * rTilde := by
    have h1 := setIntegral_mono_on hwg_int.integrableOn (hw_int.mul_const rTilde).integrableOn
      hD_meas fun z hz ↦ mul_le_mul_of_nonneg_left hz (hw_pos z).le
    rw [integral_mul_const] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (setIntegral_le_integral hw_int (Eventually.of_forall fun z ↦ (hw_pos z).le)) hrTilde)
  have hDc_int_le : ∫ z in Dᶜ, w z * ‖z - z₀‖ ∂μ ≤ gap * cB * ∫ z, ‖z - z₀‖ ∂μ := by
    have h1 := setIntegral_mono_on hwg_int.integrableOn (hInt_sub.const_mul _).integrableOn
      hD_meas.compl fun z hz ↦ mul_le_mul_of_nonneg_right (hDc_le z (not_le.mp hz)) (norm_nonneg _)
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hInt_sub (Eventually.of_forall fun _ ↦ norm_nonneg _))
      (mul_nonneg hgap hcB.le))
  have hInt_sub_nn : 0 ≤ ∫ z, ‖z - z₀‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hterm1 : Z⁻¹ * ∫ z in D, w z * ‖z - z₀‖ ∂μ ≤ rTilde := by
    calc Z⁻¹ * ∫ z in D, w z * ‖z - z₀‖ ∂μ ≤ Z⁻¹ * (Z * rTilde) :=
          mul_le_mul_of_nonneg_left hD_le (inv_nonneg.mpr hZ_pos.le)
      _ = rTilde := by rw [← mul_assoc, inv_mul_cancel₀ hZ_pos.ne', one_mul]
  have hterm2 : Z⁻¹ * ∫ z in Dᶜ, w z * ‖z - z₀‖ ∂μ ≤
      gap / (μ B).toReal * ∫ z, ‖z - z₀‖ ∂μ := by
    calc Z⁻¹ * ∫ z in Dᶜ, w z * ‖z - z₀‖ ∂μ
        ≤ Z⁻¹ * (gap * cB * ∫ z, ‖z - z₀‖ ∂μ) :=
          mul_le_mul_of_nonneg_left hDc_int_le (inv_nonneg.mpr hZ_pos.le)
      _ ≤ ((μ B).toReal * cB)⁻¹ * (gap * cB * ∫ z, ‖z - z₀‖ ∂μ) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hB_pos hcB) hZ_ge) (by positivity)
      _ = gap / (μ B).toReal * ∫ z, ‖z - z₀‖ ∂μ := by field_simp [hB_pos.ne', hcB.ne']
  calc Z⁻¹ * ‖∫ z, w z • (z₀ - z) ∂μ‖
      ≤ Z⁻¹ * ∫ z, w z * ‖z - z₀‖ ∂μ :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hZ_pos.le)
    _ = Z⁻¹ * ∫ z in D, w z * ‖z - z₀‖ ∂μ + Z⁻¹ * ∫ z in Dᶜ, w z * ‖z - z₀‖ ∂μ := by
          rw [← integral_add_compl hD_meas hwg_int, mul_add]
    _ ≤ rTilde + gap / (μ B).toReal * ∫ z, ‖z - z₀‖ ∂μ := add_le_add hterm1 hterm2

section InnerLandscapeLaplace

variable {d : ℕ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {cLow cHigh EInf eta nu R0 : ℝ}
  (h : IsInnerMinMaxLandscape E yBar cLow cHigh EInf eta nu R0)
include h

/-- Quantitative Laplace principle for the inner consensus point at any radius `r` whose inner
modulus at `x` is bounded by `q`. -/
theorem norm_yBar_sub_innerConsensus_le_of_radius
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY)
    {r q β : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hr_mod : innerModulus E yBar r x ≤ q)
    (hq : 0 < q) (hq_le : q ≤ EInf / 2) (hβ : 0 < β)
    (hρY_pos : 0 < (ρY (linfClosedBall (yBar x) r)).toReal) :
    ‖yBar x - innerConsensus E β ρY x‖ ≤
      (2 * q) ^ nu / eta +
        Real.exp (-β * q) / (ρY (linfClosedBall (yBar x) r)).toReal *
          ∫ y, ‖y - yBar x‖ ∂ρY := by
  set modx := innerModulus E yBar r x
  have hmod_nn : 0 ≤ modx := innerModulus_nonneg r x
  set rTilde := (q + modx) ^ nu / eta
  set cB := Real.exp (β * (E x (yBar x) - modx))
  have hB_ge : ∀ y ∈ linfClosedBall (yBar x) r, cB ≤ cboWeight E (-β) x y := fun y hy ↦ by
    rw [cboWeight_apply, neg_neg]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (abs_sub_le_innerModulus h.cLow_le h.le_cHigh hy)).1]) hβ.le)
  have hDc_le : ∀ y, rTilde < ‖y - yBar x‖ →
      cboWeight E (-β) x y ≤ Real.exp (-β * q) * cB := fun y hy ↦ by
    have hgap_y : q + modx ≤ E x (yBar x) - E x y := by
      by_cases hyR : y ∈ linfClosedBall (yBar x) R0
      · have hinv := h.invCont_y x y hyR
        have hdiff_nn : 0 ≤ E x (yBar x) - E x y := sub_nonneg.mpr (h.isMax_yBar x y)
        rw [abs_sub_comm, abs_of_nonneg hdiff_nn] at hinv
        have hlt : (q + modx) ^ nu < (E x (yBar x) - E x y) ^ nu := by
          calc (q + modx) ^ nu = eta * rTilde := by
                dsimp [rTilde]; rw [mul_div_cancel₀ _ h.eta_pos.ne']
            _ < eta * ‖y - yBar x‖ := mul_lt_mul_of_pos_left hy h.eta_pos
            _ ≤ (E x (yBar x) - E x y) ^ nu := hinv
        exact le_of_lt ((Real.rpow_lt_rpow_iff (by linarith) hdiff_nn h.nu_pos).mp hlt)
      · linarith [h.farField_y x y hyR]
    rw [cboWeight_apply, neg_neg, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmain := norm_sub_weightedBarycenter_le
    (μ := ρY) (w := fun y ↦ cboWeight E (-β) x y) (Wmax := Real.exp (β * cHigh))
    (rTilde := rTilde) (cB := cB) (gap := Real.exp (-β * q))
    (z₀ := yBar x) (B := linfClosedBall (yBar x) r)
    hIntY (integrable_cboWeight_inner h.continuous_E h.le_cHigh hβ.le x)
    (integrable_cboWeight_inner_smul h.continuous_E h.le_cHigh hIntY hβ.le x)
    (fun y ↦ cboWeight_pos E (-β) x y) (cboWeight_inner_le h.le_cHigh hβ.le x)
    (div_nonneg (Real.rpow_nonneg (by linarith) nu) h.eta_pos.le)
    (Real.exp_pos _) (Real.exp_pos _).le
    (measurableSet_linfClosedBall (yBar x) r) hρY_pos hB_ge hDc_le
  rw [← innerConsensus_apply] at hmain
  exact hmain.trans (add_le_add (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (by linarith) (by linarith) h.nu_pos.le) h.eta_pos.le) le_rfl)

/-- Quantitative Laplace principle for the inner consensus point at the maximal inner continuity
radius `r = innerRadius E yBar R0 q`. -/
theorem norm_yBar_sub_innerConsensus_le
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY)
    {q β : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : 0 < q) (hq_le : q ≤ EInf / 2) (hβ : 0 < β)
    (hρY_pos : 0 < (ρY (linfClosedBall (yBar x) (innerRadius E yBar R0 q))).toReal) :
    ‖yBar x - innerConsensus E β ρY x‖ ≤
      (2 * q) ^ nu / eta +
        Real.exp (-β * q) / (ρY (linfClosedBall (yBar x) (innerRadius E yBar R0 q))).toReal *
          ∫ y, ‖y - yBar x‖ ∂ρY :=
  norm_yBar_sub_innerConsensus_le_of_radius h hIntY (innerModulus_innerRadius_le h hq x)
    hq hq_le hβ hρY_pos

end InnerLandscapeLaplace

end InnerQuantitativeLaplace

end Papers.arxiv_2407_17373
