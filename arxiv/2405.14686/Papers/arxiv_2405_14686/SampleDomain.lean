module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Harary, "Efficient algorithms for the
   sensitivities of the Pearson correlation coefficient and its statistical significance to
   online data", arXiv:2405.14686 (v3), https://arxiv.org/abs/2405.14686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.SimpleOLS

import Mathlib.Topology.Order.DenselyOrdered

/-!
# Sample Domain, Welford Recurrences, and OLS Geometry for PCC Sensitivity

Foundational geometric and statistical objects for online sensitivity of the Pearson correlation
coefficient (PCC) over a rectangular feasible box $\mathcal{F} = [\ell_x, u_x] \times [\ell_y,
u_y]$:

1. **Feasible box geometry**: `feasibleRegion`, its compactness, convexity, interior, boundary
   characterization, and the four boundary edges `upperYEdge`, `lowerYEdge`, `upperXEdge`,
   `lowerXEdge`.
2. **Sample augmentation & PCC**: `appendOne` (`Option ι → ℝ`), `appendMany` (`ι ⊕ Fin k → ℝ`),
   `rNext`, `rNextK`, the raw centered sum-of-products bridge for
   `ProbabilityTheory.empiricalCorrelation`, and unit-interval bounds.
3. **Welford's online recurrences and updated PCC**: `welford_mean`, `welford_variance`,
   `welford_covariance`, and `rNext_eq_welford_formula`.
4. **OLS / BLUE regression lines and 8-point candidates**: `blueLineX`, `blueLineY`,
   `sampleMean_mem_blueLineX_inter_blueLineY`, `blueLineX_eq_blueLineY_iff`,
   `blueLineX_inter_blueLineY_eq_singleton`, `cornerPoints`, and `intersectionPoints`.

## Main declarations

* `Papers.«arxiv-2405.14686».feasibleRegion`: rectangular box `Set.Icc lx ux ×ˢ Set.Icc ly uy`.
* `Papers.«arxiv-2405.14686».appendOne`, `Papers.«arxiv-2405.14686».appendMany`: sample
  extensions by one point (`Option ι`) or `k` points (`ι ⊕ Fin k`).
* `Papers.«arxiv-2405.14686».rNext`, `Papers.«arxiv-2405.14686».rNextK`: updated PCC functions.
* `Papers.«arxiv-2405.14686».welford_mean`, `Papers.«arxiv-2405.14686».welford_variance`,
  `Papers.«arxiv-2405.14686».welford_covariance`,
  `Papers.«arxiv-2405.14686».rNext_eq_welford_formula`: Welford update identities.
* `Papers.«arxiv-2405.14686».blueLineX`, `Papers.«arxiv-2405.14686».blueLineY`: BLUE regression
  segments inside the feasible region.
* `Papers.«arxiv-2405.14686».cornerPoints`, `Papers.«arxiv-2405.14686».intersectionPoints`: the
  four corner points and four boundary-intersection candidates.

## Source correspondence

From `main.tex` (`arXiv:2405.14686v3`):

* `\label{def:pcc}`: `empiricalCorrelation_eq_raw_sum_div`.
* `\label{thm:welford}`: `welford_mean`, `welford_variance`, `welford_covariance`.
* `\label{thm:gauss}`: `gaussMarkov_ols_optimal`, `gaussMarkov_ols_unique`.
* `\label{prop:blueinter}`: `sampleMean_mem_blueLineX_inter_blueLineY`.
* `\label{prop:bluesame}`: `blueLineX_eq_blueLineY_iff`.
* `\label{def:corner}`: `cornerPoints`.
* `\label{def:inter}`: `interXLower`, `interXUpper`, `interYLower`, `interYUpper`,
  `intersectionPoints`.
* Eq. (18) (`\label{sec:res}`): `rNext_eq_welford_formula`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_14686

/-! ### 1. Feasible Region and Boundary Edges -/

section FeasibleRegion

/-- Rectangular feasible region `[\ell_x, u_x] × [\ell_y, u_y]` in `ℝ × ℝ`. -/
def feasibleRegion (lx ux ly uy : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc lx ux ×ˢ Set.Icc ly uy

lemma feasibleRegion_def (lx ux ly uy : ℝ) :
    feasibleRegion lx ux ly uy = Set.Icc lx ux ×ˢ Set.Icc ly uy := by
  rfl

@[simp, grind =]
lemma mem_feasibleRegion {lx ux ly uy : ℝ} {q : ℝ × ℝ} :
    q ∈ feasibleRegion lx ux ly uy ↔ (lx ≤ q.1 ∧ q.1 ≤ ux) ∧ (ly ≤ q.2 ∧ q.2 ≤ uy) := by
  rfl

/-- The feasible rectangle `[\ell_x, u_x] × [\ell_y, u_y]` is compact. -/
theorem isCompact_feasibleRegion (lx ux ly uy : ℝ) :
    IsCompact (feasibleRegion lx ux ly uy) := by
  rw [feasibleRegion_def]
  exact isCompact_Icc.prod isCompact_Icc

/-- The feasible rectangle `[\ell_x, u_x] × [\ell_y, u_y]` is closed. -/
theorem isClosed_feasibleRegion (lx ux ly uy : ℝ) :
    IsClosed (feasibleRegion lx ux ly uy) :=
  (isCompact_feasibleRegion lx ux ly uy).isClosed

/-- The feasible rectangle `[\ell_x, u_x] × [\ell_y, u_y]` is convex over `ℝ`. -/
theorem convex_feasibleRegion (lx ux ly uy : ℝ) :
    Convex ℝ (feasibleRegion lx ux ly uy) := by
  rw [feasibleRegion_def]
  exact (convex_Icc lx ux).prod (convex_Icc ly uy)

/-- The feasible rectangle is nonempty iff `lx ≤ ux` and `ly ≤ uy`. -/
theorem nonempty_feasibleRegion_iff (lx ux ly uy : ℝ) :
    (feasibleRegion lx ux ly uy).Nonempty ↔ lx ≤ ux ∧ ly ≤ uy := by
  rw [feasibleRegion_def, prod_nonempty_iff, nonempty_Icc, nonempty_Icc]

/-- Interior of `feasibleRegion lx ux ly uy`: `(lx, ux) × (ly, uy)`. -/
theorem interior_feasibleRegion (lx ux ly uy : ℝ) :
    interior (feasibleRegion lx ux ly uy) = Set.Ioo lx ux ×ˢ Set.Ioo ly uy := by
  rw [feasibleRegion_def, interior_prod_eq, interior_Icc, interior_Icc]

@[simp, grind =]
lemma mem_interior_feasibleRegion {lx ux ly uy : ℝ} {q : ℝ × ℝ} :
    q ∈ interior (feasibleRegion lx ux ly uy) ↔
      (lx < q.1 ∧ q.1 < ux) ∧ (ly < q.2 ∧ q.2 < uy) := by
  rw [interior_feasibleRegion]
  rfl

/-- Upper horizontal edge `[\ell_x, u_x] × {u_y}` of the feasible box. -/
def upperYEdge (lx ux uy : ℝ) : Set (ℝ × ℝ) := Set.Icc lx ux ×ˢ {uy}

/-- Lower horizontal edge `[\ell_x, u_x] × {\ell_y}` of the feasible box. -/
def lowerYEdge (lx ux ly : ℝ) : Set (ℝ × ℝ) := Set.Icc lx ux ×ˢ {ly}

/-- Right vertical edge `{u_x} × [\ell_y, u_y]` of the feasible box. -/
def upperXEdge (ux ly uy : ℝ) : Set (ℝ × ℝ) := {ux} ×ˢ Set.Icc ly uy

/-- Left vertical edge `{\ell_x} × [\ell_y, u_y]` of the feasible box. -/
def lowerXEdge (lx ly uy : ℝ) : Set (ℝ × ℝ) := {lx} ×ˢ Set.Icc ly uy

lemma upperYEdge_def (lx ux uy : ℝ) : upperYEdge lx ux uy = Set.Icc lx ux ×ˢ {uy} := by rfl
lemma lowerYEdge_def (lx ux ly : ℝ) : lowerYEdge lx ux ly = Set.Icc lx ux ×ˢ {ly} := by rfl
lemma upperXEdge_def (ux ly uy : ℝ) : upperXEdge ux ly uy = {ux} ×ˢ Set.Icc ly uy := by rfl
lemma lowerXEdge_def (lx ly uy : ℝ) : lowerXEdge lx ly uy = {lx} ×ˢ Set.Icc ly uy := by rfl

/-- Topological frontier of a nonempty feasible rectangle equals the union of its four edges. -/
theorem frontier_feasibleRegion_eq_union_edges {lx ux ly uy : ℝ}
    (hx : lx ≤ ux) (hy : ly ≤ uy) :
    frontier (feasibleRegion lx ux ly uy) =
      upperYEdge lx ux uy ∪ lowerYEdge lx ux ly ∪
        upperXEdge ux ly uy ∪ lowerXEdge lx ly uy := by
  rw [feasibleRegion_def, frontier_prod_eq, isClosed_Icc.closure_eq, isClosed_Icc.closure_eq,
    frontier_Icc hx, frontier_Icc hy]
  ext ⟨a, b⟩
  simp only [upperYEdge_def, lowerYEdge_def, upperXEdge_def, lowerXEdge_def, mem_union, mem_prod,
    mem_insert_iff, mem_singleton_iff]
  tauto

/-- Membership characterization for the boundary `∂F` of a nonempty feasible box. -/
theorem mem_frontier_feasibleRegion_iff {lx ux ly uy : ℝ} (hx : lx ≤ ux) (hy : ly ≤ uy)
    {q : ℝ × ℝ} :
    q ∈ frontier (feasibleRegion lx ux ly uy) ↔
      q ∈ feasibleRegion lx ux ly uy ∧ (q.1 = lx ∨ q.1 = ux ∨ q.2 = ly ∨ q.2 = uy) := by
  rw [frontier_feasibleRegion_eq_union_edges hx hy]
  rcases q with ⟨a, b⟩
  simp only [upperYEdge_def, lowerYEdge_def, upperXEdge_def, lowerXEdge_def, mem_union, mem_prod,
    mem_Icc, mem_singleton_iff, mem_feasibleRegion]
  constructor
  · rintro (((⟨ha, rfl⟩ | ⟨ha, rfl⟩) | ⟨rfl, hb⟩) | ⟨rfl, hb⟩)
    · exact ⟨⟨ha, hy, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨⟨ha, le_rfl, hy⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨⟨⟨hx, le_rfl⟩, hb⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨⟨⟨le_rfl, hx⟩, hb⟩, Or.inl rfl⟩
  · rintro ⟨⟨⟨hal, hau⟩, ⟨hbl, hbu⟩⟩, h | h | h | h⟩
    · exact Or.inr ⟨h, hbl, hbu⟩
    · exact Or.inl (Or.inr ⟨h, hbl, hbu⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hal, hau⟩, h⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hal, hau⟩, h⟩))

lemma frontier_feasibleRegion_subset {lx ux ly uy : ℝ} :
    frontier (feasibleRegion lx ux ly uy) ⊆ feasibleRegion lx ux ly uy :=
  (isClosed_feasibleRegion lx ux ly uy).frontier_subset

end FeasibleRegion

/-! ### 2. Sample Extension and Pearson Correlation Coefficient -/

section SampleCorrelation

/-- Append a single new scalar observation `xNew` to a finite sample `x : ι → ℝ`. -/
def appendOne {ι : Type*} (x : ι → ℝ) (xNew : ℝ) : Option ι → ℝ :=
  fun o ↦ Option.elim o xNew x

lemma appendOne_def {ι : Type*} (x : ι → ℝ) (xNew : ℝ) :
    appendOne x xNew = fun o ↦ Option.elim o xNew x := by
  rfl

@[simp, grind =]
lemma appendOne_none {ι : Type*} (x : ι → ℝ) (xNew : ℝ) :
    appendOne x xNew none = xNew := by
  rfl

@[simp, grind =]
lemma appendOne_some {ι : Type*} (x : ι → ℝ) (xNew : ℝ) (i : ι) :
    appendOne x xNew (some i) = x i := by
  rfl

/-- Append `k` new observations `xNew : Fin k → ℝ` to a finite sample `x : ι → ℝ`. -/
def appendMany {ι : Type*} (x : ι → ℝ) {k : ℕ} (xNew : Fin k → ℝ) : ι ⊕ Fin k → ℝ :=
  Sum.elim x xNew

lemma appendMany_def {ι : Type*} (x : ι → ℝ) {k : ℕ} (xNew : Fin k → ℝ) :
    appendMany x xNew = Sum.elim x xNew := by
  rfl

@[simp, grind =]
lemma appendMany_inl {ι : Type*} (x : ι → ℝ) {k : ℕ} (xNew : Fin k → ℝ) (i : ι) :
    appendMany x xNew (Sum.inl i) = x i := by
  rfl

@[simp, grind =]
lemma appendMany_inr {ι : Type*} (x : ι → ℝ) {k : ℕ} (xNew : Fin k → ℝ) (j : Fin k) :
    appendMany x xNew (Sum.inr j) = xNew j := by
  rfl

/-- Updated Pearson correlation coefficient `r_n(x_n, y_n)` after appending `q = (x_n, y_n)` to
`(x, y)`. -/
def rNext {ι : Type*} [Fintype ι] (x y : ι → ℝ) (q : ℝ × ℝ) : ℝ :=
  ProbabilityTheory.empiricalCorrelation (appendOne x q.1) (appendOne y q.2)

lemma rNext_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNext x y q = ProbabilityTheory.empiricalCorrelation (appendOne x q.1) (appendOne y q.2) := by
  rfl

/-- Updated Pearson correlation coefficient after appending a `k`-tuple of points `D'`. -/
def rNextK {ι : Type*} [Fintype ι] (k : ℕ) (x y : ι → ℝ) (D' : Fin k → ℝ × ℝ) : ℝ :=
  ProbabilityTheory.empiricalCorrelation
    (appendMany x (fun j ↦ (D' j).1)) (appendMany y (fun j ↦ (D' j).2))

lemma rNextK_def {ι : Type*} [Fintype ι] (k : ℕ) (x y : ι → ℝ) (D' : Fin k → ℝ × ℝ) :
    rNextK k x y D' = ProbabilityTheory.empiricalCorrelation
      (appendMany x (fun j ↦ (D' j).1)) (appendMany y (fun j ↦ (D' j).2)) := by
  rfl

/-- Appending a 1-tuple `fun _ ↦ q` via `appendMany` yields the same correlation as `rNext`. -/
theorem rNextK_one_eq_rNext {ι : Type*} [Fintype ι] (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNextK 1 x y (fun _ ↦ q) = rNext x y q := by
  let e : Option ι ≃ ι ⊕ Fin 1 :=
    { toFun := fun o ↦ match o with | none => Sum.inr 0 | some i => Sum.inl i
      invFun := fun s ↦ match s with | Sum.inl i => some i | Sum.inr _ => none
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun s ↦ by
        rcases s with i | j
        · rfl
        · exact congrArg Sum.inr (Subsingleton.elim _ _) }
  have hx : appendMany x (fun _ : Fin 1 ↦ q.1) ∘ e = appendOne x q.1 := by
    ext o; cases o <;> rfl
  have hy : appendMany y (fun _ : Fin 1 ↦ q.2) ∘ e = appendOne y q.2 := by
    ext o; cases o <;> rfl
  rw [rNextK_def, rNext_def, ← ProbabilityTheory.empiricalCorrelation_comp_equiv e, hx, hy]

/-- Absolute value of `rNext` is always at most `1`. -/
theorem abs_rNext_le_one {ι : Type*} [Fintype ι] (x y : ι → ℝ) (q : ℝ × ℝ) :
    |rNext x y q| ≤ 1 :=
  ProbabilityTheory.abs_empiricalCorrelation_le_one _ _

/-- `rNext` always lies in `[-1, 1]`. -/
theorem rNext_mem_Icc {ι : Type*} [Fintype ι] (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNext x y q ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_rNext_le_one x y q)

/-- Exact correspondence between `ProbabilityTheory.empiricalCorrelation` and the raw centered
sum-of-products formula for the Pearson correlation coefficient. -/
theorem empiricalCorrelation_eq_raw_sum_div {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ) :
    ProbabilityTheory.empiricalCorrelation x y =
      (∑ i : ι, (x i - sampleMean x) * (y i - sampleMean y)) /
        Real.sqrt ((∑ i : ι, (x i - sampleMean x) ^ 2) *
          (∑ i : ι, (y i - sampleMean y) ^ 2)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  rw [empiricalCorrelation_def, sampleCovariance_def, sampleStdDev_def, sampleStdDev_def,
    sampleVariance_def, sampleVariance_def, sampleCentralMoment_def, sampleCentralMoment_def]
  have hvarX : 0 ≤ (∑ i : ι, (x i - sampleMean x) ^ 2) / n :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
  rw [← Real.sqrt_mul hvarX, div_mul_div_comm, ← sq, Real.sqrt_div (by positivity),
    Real.sqrt_sq hn_pos.le, div_div_div_cancel_right₀ hn_ne]

/-- Reindexing `(x, y)` by a bijection leaves `rNext` unchanged (multiset invariance). -/
theorem rNext_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNext (x ∘ e) (y ∘ e) q = rNext x y q := by
  have hx : appendOne (x ∘ e) q.1 = appendOne x q.1 ∘ e.optionCongr := by
    ext o; cases o <;> rfl
  have hy : appendOne (y ∘ e) q.2 = appendOne y q.2 ∘ e.optionCongr := by
    ext o; cases o <;> rfl
  rw [rNext_def, rNext_def, hx, hy, ProbabilityTheory.empiricalCorrelation_comp_equiv]

end SampleCorrelation

/-! ### 3. Welford's Recurrence Relations and Updated PCC Formula -/

section WelfordRecurrences

variable {ι : Type*} [Fintype ι]

private lemma sum_appendOne (f : ι → ℝ) (a : ℝ) :
    ∑ o : Option ι, appendOne f a o = (∑ i : ι, f i) + a := by
  rw [Fintype.sum_option, appendOne_none]
  simp [add_comm]

/-- Welford mean recurrence: adding `xNew` updates the sample mean via
`\bar{x}_n = ((n - 1) \bar{x}_{n-1} + x_n) / n`. -/
theorem welford_mean [Nonempty ι] (x : ι → ℝ) (xNew : ℝ) :
    sampleMean (appendOne x xNew) =
      ((Fintype.card ι : ℝ) * sampleMean x + xNew) / ((Fintype.card ι : ℝ) + 1) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sampleMean_apply, sum_appendOne, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    sampleMean_apply, mul_div_cancel₀ _ hm]

/-- Incremental change in the sample mean:
`\bar{x}_n - \bar{x}_{n-1} = (x_n - \bar{x}_{n-1}) / n`. -/
theorem sampleMean_appendOne_sub [Nonempty ι] (x : ι → ℝ) (xNew : ℝ) :
    sampleMean (appendOne x xNew) - sampleMean x =
      (xNew - sampleMean x) / ((Fintype.card ι : ℝ) + 1) := by
  have hm1 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
  rw [welford_mean]
  field_simp [hm1]
  ring

/-- Difference between the new point and the updated mean:
`x_n - \bar{x}_n = ((n - 1) / n) (x_n - \bar{x}_{n-1})`. -/
theorem sub_sampleMean_appendOne [Nonempty ι] (x : ι → ℝ) (xNew : ℝ) :
    xNew - sampleMean (appendOne x xNew) =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) * (xNew - sampleMean x) := by
  have h := sampleMean_appendOne_sub x xNew
  have hm1 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1] at h ⊢
  linarith

private lemma sum_center_prod_appendOne [Nonempty ι] (x y : ι → ℝ) (xNew yNew : ℝ) :
    ∑ o : Option ι,
        (appendOne x xNew o - sampleMean (appendOne x xNew)) *
          (appendOne y yNew o - sampleMean (appendOne y yNew)) =
      ∑ i : ι, (x i - sampleMean x) * (y i - sampleMean y) +
        (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) *
          (xNew - sampleMean x) * (yNew - sampleMean y) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  set mx := sampleMean x
  set my := sampleMean y
  set mx' := sampleMean (appendOne x xNew)
  set my' := sampleMean (appendOne y yNew)
  have hm_eq : (Fintype.card ι : ℝ) = m := rfl
  have hm1 : m + 1 ≠ 0 := by positivity
  have hdx : mx - mx' = -(xNew - mx) / (m + 1) := by
    have h := sampleMean_appendOne_sub x xNew
    change mx' - mx = (xNew - mx) / (m + 1) at h
    rw [neg_div]
    linarith
  have hdy : my - my' = -(yNew - my) / (m + 1) := by
    have h := sampleMean_appendOne_sub y yNew
    change my' - my = (yNew - my) / (m + 1) at h
    rw [neg_div]
    linarith
  have hsumX : ∑ i : ι, (x i - mx) = 0 := sum_centerVec x
  have hsumY : ∑ i : ι, (y i - my) = 0 := sum_centerVec y
  have hbody :
      ∑ i : ι, (x i - mx') * (y i - my') =
        ∑ i : ι, (x i - mx) * (y i - my) + m * (mx - mx') * (my - my') := by
    have hexpand : ∀ i : ι, (x i - mx') * (y i - my') =
        (x i - mx) * (y i - my) + (my - my') * (x i - mx) +
          (mx - mx') * (y i - my) + (mx - mx') * (my - my') := fun i ↦ by ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, hsumX, hsumY, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Fintype.sum_option]
  simp only [appendOne_none, appendOne_some]
  rw [hbody, sub_sampleMean_appendOne x xNew, sub_sampleMean_appendOne y yNew, hdx, hdy, hm_eq]
  change m / (m + 1) * (xNew - mx) * (m / (m + 1) * (yNew - my)) +
      (∑ i : ι, (x i - mx) * (y i - my) +
        m * (-(xNew - mx) / (m + 1)) * (-(yNew - my) / (m + 1))) =
    ∑ i : ι, (x i - mx) * (y i - my) + m / (m + 1) * (xNew - mx) * (yNew - my)
  field_simp [hm1]
  ring

/-- Welford biased sample variance recurrence:
`s_{x,n}^2 = ((n - 1) s_{x,n-1}^2 + (x_n - \bar{x}_{n-1})(x_n - \bar{x}_n)) / n`. -/
theorem welford_variance [Nonempty ι] (x : ι → ℝ) (xNew : ℝ) :
    sampleVariance (appendOne x xNew) =
      ((Fintype.card ι : ℝ) * sampleVariance x +
        (xNew - sampleMean x) * (xNew - sampleMean (appendOne x xNew))) /
        ((Fintype.card ι : ℝ) + 1) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm1 : m + 1 ≠ 0 := by positivity
  rw [sampleVariance_def, sampleCentralMoment_def, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  have hsum := sum_center_prod_appendOne x x xNew xNew
  simp_rw [← sq] at hsum
  rw [hsum, sub_sampleMean_appendOne x xNew, sampleVariance_def, sampleCentralMoment_def]
  rw [mul_div_cancel₀ _ hm]
  field_simp [hm1]
  ring

/-- Welford biased sample covariance recurrence:
`s_{xy,n} = ((n - 1) / n) (s_{xy,n-1} + (x_n - \bar{x}_{n-1})(y_n - \bar{y}_{n-1}) / n)`. -/
theorem welford_covariance [Nonempty ι] (x y : ι → ℝ) (xNew yNew : ℝ) :
    sampleCovariance (appendOne x xNew) (appendOne y yNew) =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) *
        (sampleCovariance x y +
          (xNew - sampleMean x) * (yNew - sampleMean y) / ((Fintype.card ι : ℝ) + 1)) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm_eq : (Fintype.card ι : ℝ) = m := rfl
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm1 : m + 1 ≠ 0 := by positivity
  rw [sampleCovariance_def, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    sum_center_prod_appendOne x y xNew yNew, sampleCovariance_def, hm_eq]
  field_simp [hm, hm1]

/-- Closed-form updated variance identity `(m + 1) s_{x,n}^2` in terms of `s_{x,n-1}^2` and
`(x_n - \bar{x}_{n-1})^2`. -/
theorem welford_variance_closed [Nonempty ι] (x : ι → ℝ) (xNew : ℝ) :
    sampleVariance (appendOne x xNew) =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) *
        (sampleVariance x + (xNew - sampleMean x) ^ 2 / ((Fintype.card ι : ℝ) + 1)) := by
  rw [← sampleCovariance_self, welford_covariance, sampleCovariance_self, sq]

/-- Updated PCC `r_n(x_n, y_n)` in terms of `s_{xy,n-1}`, `s_{x,n-1}^2`, `s_{y,n-1}^2`, and
the deviations `x_n - \bar{x}_{n-1}`, `y_n - \bar{y}_{n-1}`. -/
theorem rNext_eq_welford_cov [Nonempty ι] (x y : ι → ℝ) (q : ℝ × ℝ) :
    let n : ℝ := (Fintype.card ι : ℝ) + 1
    let dx : ℝ := q.1 - sampleMean x
    let dy : ℝ := q.2 - sampleMean y
    rNext x y q =
      (n * sampleCovariance x y + dx * dy) /
        Real.sqrt ((n * sampleVariance x + dx ^ 2) * (n * sampleVariance y + dy ^ 2)) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  set n : ℝ := m + 1
  set dx : ℝ := q.1 - sampleMean x
  set dy : ℝ := q.2 - sampleMean y
  have hm_eq : (Fintype.card ι : ℝ) = m := rfl
  have hn_eq : m + 1 = n := rfl
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : 0 < n := by positivity
  have hm_div_n_pos : 0 < m / n := div_pos hm_pos hn_pos
  have hcov : sampleCovariance (appendOne x q.1) (appendOne y q.2) =
      (m / n) / n * (n * sampleCovariance x y + dx * dy) := by
    rw [welford_covariance, hm_eq, hn_eq]
    dsimp only [dx, dy]
    field_simp [hn_pos.ne']
  have hvarX : sampleVariance (appendOne x q.1) =
      (m / n) / n * (n * sampleVariance x + dx ^ 2) := by
    rw [welford_variance_closed, hm_eq, hn_eq]
    dsimp only [dx]
    field_simp [hn_pos.ne']
  have hvarY : sampleVariance (appendOne y q.2) =
      (m / n) / n * (n * sampleVariance y + dy ^ 2) := by
    rw [welford_variance_closed, hm_eq, hn_eq]
    dsimp only [dy]
    field_simp [hn_pos.ne']
  have hnnX : 0 ≤ n * sampleVariance x + dx ^ 2 := by
    have := sampleVariance_nonneg x; positivity
  have hnnY : 0 ≤ n * sampleVariance y + dy ^ 2 := by
    have := sampleVariance_nonneg y; positivity
  have hc_pos : 0 < (m / n) / n := div_pos hm_div_n_pos hn_pos
  rw [rNext_def, empiricalCorrelation_def, sampleStdDev_def, sampleStdDev_def, hcov, hvarX, hvarY,
    ← Real.sqrt_mul (mul_nonneg hc_pos.le hnnX)]
  have hprod :
      ((m / n) / n * (n * sampleVariance x + dx ^ 2)) *
        ((m / n) / n * (n * sampleVariance y + dy ^ 2)) =
      ((m / n) / n) ^ 2 * ((n * sampleVariance x + dx ^ 2) * (n * sampleVariance y + dy ^ 2)) := by
    ring
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le,
    mul_div_mul_left _ _ hc_pos.ne']

/-- Exact formula for `r_n(x_n, y_n)` in terms of `r_{n-1}`, `s_{x,n-1}`, `s_{y,n-1}`,
`\bar{x}_{n-1}`, and `\bar{y}_{n-1}`. -/
theorem rNext_eq_welford_formula {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    let n : ℝ := (Fintype.card ι : ℝ) + 1
    let dx : ℝ := q.1 - sampleMean x
    let dy : ℝ := q.2 - sampleMean y
    rNext x y q =
      (n * empiricalCorrelation x y * sampleStdDev x * sampleStdDev y + dx * dy) /
        Real.sqrt ((n * sampleVariance x + dx ^ 2) * (n * sampleVariance y + dy ^ 2)) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hsdx : sampleStdDev x ≠ 0 := ((sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx).ne'
  have hsdy : sampleStdDev y ≠ 0 := ((sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy).ne'
  have hcov : empiricalCorrelation x y * sampleStdDev x * sampleStdDev y =
      sampleCovariance x y := by
    rw [empiricalCorrelation_def, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hsdx hsdy)]
  rw [rNext_eq_welford_cov]
  dsimp only
  have hcov' : ((Fintype.card ι : ℝ) + 1) * empiricalCorrelation x y * sampleStdDev x *
      sampleStdDev y = ((Fintype.card ι : ℝ) + 1) * sampleCovariance x y := by
    rw [← hcov]; ring
  rw [hcov']

end WelfordRecurrences

/-! ### 4. OLS / BLUE Lines, Coincidence, Corner Points, and Intersection Candidates -/

section RegressionAndCandidates

variable {ι : Type*} [Fintype ι]

/-- Global least-squares optimality of the OLS slope and intercept
`(olsIntercept x y, olsSlope x y)` for regressing `y` onto `x`. -/
theorem gaussMarkov_ols_optimal {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) (a b : ℝ) :
    ∑ i : ι, (y i - (olsIntercept x y + olsSlope x y * x i)) ^ 2 ≤
      ∑ i : ι, (y i - (a + b * x i)) ^ 2 :=
  olsRSS_le_sum_sq_affine hx y a b

/-- Uniqueness of the OLS regression line when `0 < sampleVariance x`. -/
theorem gaussMarkov_ols_unique {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) (a b : ℝ) :
    ∑ i : ι, (y i - (olsIntercept x y + olsSlope x y * x i)) ^ 2 =
        ∑ i : ι, (y i - (a + b * x i)) ^ 2 ↔
      a = olsIntercept x y ∧ b = olsSlope x y :=
  olsRSS_eq_sum_sq_affine_iff hx y a b

/-- Set `\mathcal{G}_{x,n-1} ⊂ \mathcal{F}` lying on the regression line of `y` onto `x`. -/
def blueLineX (x y : ι → ℝ) (F : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q ∈ F | q.2 = olsIntercept x y + olsSlope x y * q.1}

/-- Set `\mathcal{G}_{y,n-1} ⊂ \mathcal{F}` lying on the regression line of `x` onto `y`. -/
def blueLineY (x y : ι → ℝ) (F : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q ∈ F | q.1 = olsIntercept y x + olsSlope y x * q.2}

lemma blueLineX_def (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    blueLineX x y F = {q ∈ F | q.2 = olsIntercept x y + olsSlope x y * q.1} := by rfl

lemma blueLineY_def (x y : ι → ℝ) (F : Set (ℝ × ℝ)) :
    blueLineY x y F = {q ∈ F | q.1 = olsIntercept y x + olsSlope y x * q.2} := by rfl

@[simp, grind =]
lemma mem_blueLineX {x y : ι → ℝ} {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ blueLineX x y F ↔ q ∈ F ∧ q.2 = olsIntercept x y + olsSlope x y * q.1 := by rfl

@[simp, grind =]
lemma mem_blueLineY {x y : ι → ℝ} {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ blueLineY x y F ↔ q ∈ F ∧ q.1 = olsIntercept y x + olsSlope y x * q.2 := by rfl

/-- If all coordinates `x i` lie in `[lx, ux]` and `0 < sampleVariance x`, then the sample mean
lies strictly in `(lx, ux)`. -/
theorem sampleMean_mem_Ioo_of_sampleVariance_pos {x : ι → ℝ} {lx ux : ℝ}
    (hx_mem : ∀ i : ι, x i ∈ Set.Icc lx ux) (hx_var : 0 < sampleVariance x) :
    sampleMean x ∈ Set.Ioo lx ux := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx_var
  classical
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨i₀, j₀, hij⟩ := (sampleVariance_pos_iff x).mp hx_var
  have hlt_or : x i₀ < x j₀ ∨ x j₀ < x i₀ := lt_or_gt_of_ne hij
  have hlow : lx < sampleMean x := by
    rcases hlt_or with hlt | hlt
    · have hsum_gt : m * lx < ∑ i : ι, x i := by
        have hsum_ge : ∑ _ ∈ Finset.univ.erase j₀, lx + x j₀ ≤ ∑ i : ι, x i := by
          have h1 : ∑ _ ∈ Finset.univ.erase j₀, lx ≤ ∑ i ∈ Finset.univ.erase j₀, x i :=
            Finset.sum_le_sum fun i _ ↦ (hx_mem i).1
          rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)]
          linarith
        have hj_lt : lx < x j₀ := (hx_mem i₀).1.trans_lt hlt
        have hconst : ∑ _ ∈ Finset.univ.erase j₀, lx + lx = m * lx := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ]
          have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
          simp only [nsmul_eq_mul, m]
          rw [Nat.cast_sub hcard, Nat.cast_one]
          ring
        linarith
      rw [sampleMean_apply, lt_div_iff₀ hm_pos]; linarith
    · have hsum_gt : m * lx < ∑ i : ι, x i := by
        have hsum_ge : ∑ _ ∈ Finset.univ.erase i₀, lx + x i₀ ≤ ∑ i : ι, x i := by
          have h1 : ∑ _ ∈ Finset.univ.erase i₀, lx ≤ ∑ i ∈ Finset.univ.erase i₀, x i :=
            Finset.sum_le_sum fun i _ ↦ (hx_mem i).1
          rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)]
          linarith
        have hi_lt : lx < x i₀ := (hx_mem j₀).1.trans_lt hlt
        have hconst : ∑ _ ∈ Finset.univ.erase i₀, lx + lx = m * lx := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
          have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
          simp only [nsmul_eq_mul, m]
          rw [Nat.cast_sub hcard, Nat.cast_one]
          ring
        linarith
      rw [sampleMean_apply, lt_div_iff₀ hm_pos]; linarith
  have hhigh : sampleMean x < ux := by
    rcases hlt_or with hlt | hlt
    · have hsum_lt : ∑ i : ι, x i < m * ux := by
        have h1 : ∑ i ∈ Finset.univ.erase i₀, x i ≤ ∑ i ∈ Finset.univ.erase i₀, ux :=
          Finset.sum_le_sum fun i _ ↦ (hx_mem i).2
        have hi_lt : x i₀ < ux := hlt.trans_le (hx_mem j₀).2
        have hconst : ∑ _ ∈ Finset.univ.erase i₀, ux + ux = m * ux := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
          have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
          simp only [nsmul_eq_mul, m]
          rw [Nat.cast_sub hcard, Nat.cast_one]
          ring
        rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)]
        linarith
      rw [sampleMean_apply, div_lt_iff₀ hm_pos]; linarith
    · have hsum_lt : ∑ i : ι, x i < m * ux := by
        have h1 : ∑ i ∈ Finset.univ.erase j₀, x i ≤ ∑ i ∈ Finset.univ.erase j₀, ux :=
          Finset.sum_le_sum fun i _ ↦ (hx_mem i).2
        have hj_lt : x j₀ < ux := hlt.trans_le (hx_mem i₀).2
        have hconst : ∑ _ ∈ Finset.univ.erase j₀, ux + ux = m * ux := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ]
          have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
          simp only [nsmul_eq_mul, m]
          rw [Nat.cast_sub hcard, Nat.cast_one]
          ring
        rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)]
        linarith
      rw [sampleMean_apply, div_lt_iff₀ hm_pos]; linarith
  exact ⟨hlow, hhigh⟩

/-- Under nondegenerate sample variances inside the feasible box, `(sampleMean x, sampleMean y)`
lies in the interior of `feasibleRegion lx ux ly uy`. -/
theorem sampleMean_mem_interior_feasibleRegion {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    (sampleMean x, sampleMean y) ∈ interior (feasibleRegion lx ux ly uy) := by
  rw [interior_feasibleRegion]
  exact ⟨sampleMean_mem_Ioo_of_sampleVariance_pos (fun i ↦ (hD i).1) hx,
    sampleMean_mem_Ioo_of_sampleVariance_pos (fun i ↦ (hD i).2) hy⟩

/-- The sample mean `(sampleMean x, sampleMean y)` always lies in `feasibleRegion` when the
dataset does. -/
theorem sampleMean_mem_feasibleRegion [Nonempty ι] {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy) :
    (sampleMean x, sampleMean y) ∈ feasibleRegion lx ux ly uy := by
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hbox : ∀ (z : ι → ℝ) {a b : ℝ}, (∀ i, a ≤ z i ∧ z i ≤ b) →
      a ≤ sampleMean z ∧ sampleMean z ≤ b := by
    intro z a b hz
    rw [sampleMean_apply, le_div_iff₀ hm_pos, div_le_iff₀ hm_pos]
    have hconst_a : a * m = ∑ _ : ι, a := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hconst_b : b * m = ∑ _ : ι, b := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    exact ⟨hconst_a ▸ Finset.sum_le_sum fun i _ ↦ (hz i).1,
      hconst_b ▸ Finset.sum_le_sum fun i _ ↦ (hz i).2⟩
  exact ⟨hbox x fun i ↦ (hD i).1, hbox y fun i ↦ (hD i).2⟩

/-- Both BLUE regression sets `\mathcal{G}_{x,n-1}` and `\mathcal{G}_{y,n-1}` intersect at the
sample mean `(\bar{x}_{n-1}, \bar{y}_{n-1})`. -/
theorem sampleMean_mem_blueLineX_inter_blueLineY [Nonempty ι] {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy) :
    (sampleMean x, sampleMean y) ∈
      blueLineX x y (feasibleRegion lx ux ly uy) ∩
        blueLineY x y (feasibleRegion lx ux ly uy) := by
  refine ⟨⟨sampleMean_mem_feasibleRegion hD, ?_⟩, ⟨sampleMean_mem_feasibleRegion hD, ?_⟩⟩
  · rw [olsIntercept_def]; ring
  · rw [olsIntercept_def]; ring

/-- Product of the two OLS slopes equals the squared Pearson correlation:
`\hat{\beta}_{x,n-1} \hat{\beta}_{y,n-1} = r(D)^2`. -/
theorem olsSlope_mul_olsSlope_swap (x y : ι → ℝ) :
    olsSlope x y * olsSlope y x = empiricalCorrelation x y ^ 2 := by
  rw [olsSlope_def, olsSlope_def, empiricalCorrelation_def, sampleCovariance_comm y x, div_pow,
    mul_pow, sampleStdDev_sq, sampleStdDev_sq, div_mul_div_comm, sq]

/-- The two BLUE regression lines coincide in `\mathcal{F}` iff `r(D) = ±1`. -/
theorem blueLineX_eq_blueLineY_iff {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    blueLineX x y (feasibleRegion lx ux ly uy) = blueLineY x y (feasibleRegion lx ux ly uy) ↔
      empiricalCorrelation x y = 1 ∨ empiricalCorrelation x y = -1 := by
  set F := feasibleRegion lx ux ly uy
  have hmean := sampleMean_mem_interior_feasibleRegion hD hx hy
  rw [mem_interior_feasibleRegion] at hmean
  constructor
  · intro heq
    have hsub : ∀ q ∈ blueLineX x y F, q ∈ blueLineY x y F := fun q hq ↦ heq ▸ hq
    set δ : ℝ := min (min (sampleMean x - lx) (ux - sampleMean x))
      (min (sampleMean y - ly) (uy - sampleMean y)) / (1 + |olsSlope x y|)
    have hδ_pos : 0 < δ := by
      refine div_pos (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (by positivity) <;> linarith
    set q : ℝ × ℝ := (sampleMean x + δ, sampleMean y + olsSlope x y * δ)
    have hqF : q ∈ F := by
      have h1 : δ ≤ sampleMean x - lx := by
        calc δ ≤ min (min (sampleMean x - lx) (ux - sampleMean x))
              (min (sampleMean y - ly) (uy - sampleMean y)) :=
            div_le_self (le_min (le_min (by linarith) (by linarith))
              (le_min (by linarith) (by linarith))) (by linarith [abs_nonneg (olsSlope x y)])
          _ ≤ min (sampleMean x - lx) (ux - sampleMean x) := min_le_left _ _
          _ ≤ sampleMean x - lx := min_le_left _ _
      have h2 : δ ≤ ux - sampleMean x := by
        calc δ ≤ min (min (sampleMean x - lx) (ux - sampleMean x))
              (min (sampleMean y - ly) (uy - sampleMean y)) :=
            div_le_self (le_min (le_min (by linarith) (by linarith))
              (le_min (by linarith) (by linarith))) (by linarith [abs_nonneg (olsSlope x y)])
          _ ≤ min (sampleMean x - lx) (ux - sampleMean x) := min_le_left _ _
          _ ≤ ux - sampleMean x := min_le_right _ _
      have habs : |olsSlope x y * δ| ≤ min (sampleMean y - ly) (uy - sampleMean y) := by
        rw [abs_mul, abs_of_pos hδ_pos]
        calc |olsSlope x y| * δ
            ≤ (1 + |olsSlope x y|) * δ := by
              nlinarith [hδ_pos]
          _ = min (min (sampleMean x - lx) (ux - sampleMean x))
                (min (sampleMean y - ly) (uy - sampleMean y)) := by
              dsimp only [δ]; field_simp
          _ ≤ min (sampleMean y - ly) (uy - sampleMean y) := min_le_right _ _
      have hy_lo : ly ≤ sampleMean y + olsSlope x y * δ := by
        linarith [(abs_le.mp (habs.trans (min_le_left _ _))).1]
      have hy_hi : sampleMean y + olsSlope x y * δ ≤ uy := by
        linarith [(abs_le.mp (habs.trans (min_le_right _ _))).2]
      exact ⟨⟨by linarith, by linarith⟩, ⟨hy_lo, hy_hi⟩⟩
    have hqX : q ∈ blueLineX x y F := by
      refine ⟨hqF, ?_⟩
      rw [olsIntercept_def]; ring
    have hqY := (hsub q hqX).2
    rw [olsIntercept_def] at hqY
    have hprod_eq : (1 - olsSlope y x * olsSlope x y) * δ = 0 := by
      dsimp only [q] at hqY; linarith
    have hprod1 : olsSlope x y * olsSlope y x = 1 := by
      rcases mul_eq_zero.mp hprod_eq with h1 | h0
      · linarith
      · exact absurd h0 hδ_pos.ne'
    rw [olsSlope_mul_olsSlope_swap] at hprod1
    exact sq_eq_one_iff.mp hprod1
  · intro hr
    have hprod : olsSlope x y * olsSlope y x = 1 := by
      rw [olsSlope_mul_olsSlope_swap]
      rcases hr with h | h <;> simp [h]
    ext q
    simp only [mem_blueLineX, mem_blueLineY, olsIntercept_def]
    constructor
    · rintro ⟨hqF, hq2⟩
      refine ⟨hqF, ?_⟩
      have hdiff : q.2 - sampleMean y = olsSlope x y * (q.1 - sampleMean x) := by linarith
      have hmul := congrArg (fun z ↦ olsSlope y x * z) hdiff
      rw [← mul_assoc, mul_comm (olsSlope y x) (olsSlope x y), hprod, one_mul] at hmul
      linarith
    · rintro ⟨hqF, hq1⟩
      refine ⟨hqF, ?_⟩
      have hdiff : q.1 - sampleMean x = olsSlope y x * (q.2 - sampleMean y) := by linarith
      have hmul := congrArg (fun z ↦ olsSlope x y * z) hdiff
      rw [← mul_assoc, hprod, one_mul] at hmul
      linarith

/-- When `|r(D)| < 1`, the BLUE regression lines intersect solely at `(\bar{x}_{n-1},
\bar{y}_{n-1})`. -/
theorem blueLineX_inter_blueLineY_eq_singleton [Nonempty ι] {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hr : |empiricalCorrelation x y| < 1) :
    blueLineX x y (feasibleRegion lx ux ly uy) ∩ blueLineY x y (feasibleRegion lx ux ly uy) =
      {(sampleMean x, sampleMean y)} := by
  ext q
  simp only [mem_inter_iff, mem_blueLineX, mem_blueLineY, mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hq2⟩, ⟨_, hq1⟩⟩
    rw [olsIntercept_def] at hq2 hq1
    have hdx : q.1 - sampleMean x = olsSlope y x * (q.2 - sampleMean y) := by linarith
    have hdy : q.2 - sampleMean y = olsSlope x y * (q.1 - sampleMean x) := by linarith
    have hprod_sq : olsSlope x y * olsSlope y x < 1 := by
      rw [olsSlope_mul_olsSlope_swap]
      have hlt : -1 < empiricalCorrelation x y ∧ empiricalCorrelation x y < 1 := abs_lt.mp hr
      nlinarith
    have heq0 : (1 - olsSlope x y * olsSlope y x) * (q.1 - sampleMean x) = 0 := by
      rw [hdy] at hdx; linarith
    have hx_eq : q.1 = sampleMean x := by
      rcases mul_eq_zero.mp heq0 with h1 | h2
      · linarith [hprod_sq]
      · linarith
    have hy_eq : q.2 = sampleMean y := by rw [hx_eq] at hdy; linarith
    exact Prod.ext hx_eq hy_eq
  · rintro rfl
    have h := sampleMean_mem_blueLineX_inter_blueLineY hD
    simpa [mem_inter_iff, mem_blueLineX, mem_blueLineY] using h

/-- When `r(D) = 1` or `r(D) = -1`, the updated PCC `r_n` takes the constant value `r(D)` along
the coinciding BLUE line `\mathcal{G}_{x,n-1}`. -/
theorem rNext_eq_of_mem_blueLineX_of_abs_eq_one {x y : ι → ℝ} {F : Set (ℝ × ℝ)}
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hr : empiricalCorrelation x y = 1 ∨ empiricalCorrelation x y = -1)
    {q : ℝ × ℝ} (hq : q ∈ blueLineX x y F) :
    rNext x y q = empiricalCorrelation x y := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  have hn_pos : 0 < n := by positivity
  have hsx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hsy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy
  have hline : q.2 - sampleMean y = olsSlope x y * (q.1 - sampleMean x) := by
    have hq2 := hq.2; rw [olsIntercept_def] at hq2; linarith
  have hslope : olsSlope x y = empiricalCorrelation x y * (sampleStdDev y / sampleStdDev x) := by
    rw [olsSlope_def, empiricalCorrelation_def]
    have hvarX : sampleVariance x = sampleStdDev x ^ 2 := (sampleStdDev_sq x).symm
    rw [hvarX]
    field_simp [hsx.ne', hsy.ne']
  set dx : ℝ := q.1 - sampleMean x
  have hdy : q.2 - sampleMean y =
      empiricalCorrelation x y * (sampleStdDev y / sampleStdDev x) * dx := by
    rw [hline, hslope]
  have hr2 : empiricalCorrelation x y ^ 2 = 1 := by rcases hr with h | h <;> simp [h]
  rw [rNext_eq_welford_formula hx hy q]
  change (n * empiricalCorrelation x y * sampleStdDev x * sampleStdDev y +
        dx * (q.2 - sampleMean y)) /
      Real.sqrt ((n * sampleVariance x + dx ^ 2) *
        (n * sampleVariance y + (q.2 - sampleMean y) ^ 2)) =
    empiricalCorrelation x y
  rw [hdy]
  have hA : 0 < n * sampleStdDev x ^ 2 + dx ^ 2 := by positivity
  have hvarX : sampleVariance x = sampleStdDev x ^ 2 := (sampleStdDev_sq x).symm
  have hvarY : sampleVariance y = sampleStdDev y ^ 2 := (sampleStdDev_sq y).symm
  have hnum : n * empiricalCorrelation x y * sampleStdDev x * sampleStdDev y +
      dx * (empiricalCorrelation x y * (sampleStdDev y / sampleStdDev x) * dx) =
      empiricalCorrelation x y * (sampleStdDev y / sampleStdDev x) *
        (n * sampleStdDev x ^ 2 + dx ^ 2) := by
    field_simp [hsx.ne']
  have hden_sq : (n * sampleVariance x + dx ^ 2) *
      (n * sampleVariance y +
        (empiricalCorrelation x y * (sampleStdDev y / sampleStdDev x) * dx) ^ 2) =
      ((sampleStdDev y / sampleStdDev x) * (n * sampleStdDev x ^ 2 + dx ^ 2)) ^ 2 := by
    rw [hvarX, hvarY]
    have hpow : (empiricalCorrelation x y * (sampleStdDev y / sampleStdDev x) * dx) ^ 2 =
        (sampleStdDev y / sampleStdDev x) ^ 2 * dx ^ 2 := by
      rw [mul_pow, mul_pow, hr2, one_mul]
    rw [hpow]
    field_simp [hsx.ne']
  rw [hnum, hden_sq, Real.sqrt_sq (by positivity)]
  field_simp [hsx.ne', hsy.ne', hA.ne']

/-- The four corner points `\mathcal{C}` of the rectangular feasible region. -/
def cornerPoints (lx ux ly uy : ℝ) : Finset (ℝ × ℝ) :=
  {(lx, ly), (lx, uy), (ux, ly), (ux, uy)}

lemma cornerPoints_def (lx ux ly uy : ℝ) :
    cornerPoints lx ux ly uy = {(lx, ly), (lx, uy), (ux, ly), (ux, uy)} := by rfl

lemma cornerPoints_subset_feasibleRegion {lx ux ly uy : ℝ} (hx : lx ≤ ux) (hy : ly ≤ uy) :
    (cornerPoints lx ux ly uy : Set (ℝ × ℝ)) ⊆ feasibleRegion lx ux ly uy := by
  intro q hq
  simp only [Finset.mem_coe, cornerPoints_def, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [mem_feasibleRegion, hx, hy]

/-- Intersection point `I_{x,\ell,n-1}` of `\mathcal{G}_{x,n-1}` with `y = \ell_y`. -/
def interXLower (x y : ι → ℝ) (ly : ℝ) : ℝ × ℝ :=
  ((olsSlope x y)⁻¹ * (ly - olsIntercept x y), ly)

/-- Intersection point `I_{x,u,n-1}` of `\mathcal{G}_{x,n-1}` with `y = u_y`. -/
def interXUpper (x y : ι → ℝ) (uy : ℝ) : ℝ × ℝ :=
  ((olsSlope x y)⁻¹ * (uy - olsIntercept x y), uy)

/-- Intersection point `I_{y,\ell,n-1}` of `\mathcal{G}_{y,n-1}` with `x = \ell_x` (with
`\ell_x` corrected from `\ell_y` in the source formula). -/
def interYLower (x y : ι → ℝ) (lx : ℝ) : ℝ × ℝ :=
  (lx, (olsSlope y x)⁻¹ * (lx - olsIntercept y x))

/-- Intersection point `I_{y,u,n-1}` of `\mathcal{G}_{y,n-1}` with `x = u_x`. -/
def interYUpper (x y : ι → ℝ) (ux : ℝ) : ℝ × ℝ :=
  (ux, (olsSlope y x)⁻¹ * (ux - olsIntercept y x))

lemma interXLower_def (x y : ι → ℝ) (ly : ℝ) :
    interXLower x y ly = ((olsSlope x y)⁻¹ * (ly - olsIntercept x y), ly) := by rfl

lemma interXUpper_def (x y : ι → ℝ) (uy : ℝ) :
    interXUpper x y uy = ((olsSlope x y)⁻¹ * (uy - olsIntercept x y), uy) := by rfl

lemma interYLower_def (x y : ι → ℝ) (lx : ℝ) :
    interYLower x y lx = (lx, (olsSlope y x)⁻¹ * (lx - olsIntercept y x)) := by rfl

lemma interYUpper_def (x y : ι → ℝ) (ux : ℝ) :
    interYUpper x y ux = (ux, (olsSlope y x)⁻¹ * (ux - olsIntercept y x)) := by rfl

/-- The intersection candidate set `\mathcal{I}_{n-1}` where the BLUE lines meet the extended
boundary lines of `\mathcal{F}`, omitting degenerate zero-slope lines that are parallel to the
corresponding boundary edges. -/
def intersectionPoints (x y : ι → ℝ) (lx ux ly uy : ℝ) : Finset (ℝ × ℝ) :=
  (if olsSlope x y = 0 then ∅ else {interXLower x y ly, interXUpper x y uy}) ∪
    (if olsSlope y x = 0 then ∅ else {interYLower x y lx, interYUpper x y ux})

lemma intersectionPoints_def (x y : ι → ℝ) (lx ux ly uy : ℝ) :
    intersectionPoints x y lx ux ly uy =
      (if olsSlope x y = 0 then ∅ else {interXLower x y ly, interXUpper x y uy}) ∪
        (if olsSlope y x = 0 then ∅ else {interYLower x y lx, interYUpper x y ux}) := by
  rfl

lemma intersectionPoints_eq_of_slopes_ne_zero {x y : ι → ℝ} (hbx : olsSlope x y ≠ 0)
    (hby : olsSlope y x ≠ 0) (lx ux ly uy : ℝ) :
    intersectionPoints x y lx ux ly uy =
      {interXLower x y ly, interXUpper x y uy, interYLower x y lx, interYUpper x y ux} := by
  rw [intersectionPoints_def, ite_eq_right hbx, ite_eq_right hby]
  ext p
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma eq_interXLower_of_line {x y : ι → ℝ} (hbx : olsSlope x y ≠ 0) {q : ℝ × ℝ} {ly : ℝ}
    (hq2 : q.2 = ly) (hline : q.2 = olsIntercept x y + olsSlope x y * q.1) :
    q = interXLower x y ly := by
  rw [interXLower_def]
  apply Prod.ext _ hq2
  rw [hq2] at hline
  have : olsSlope x y * q.1 = ly - olsIntercept x y := by linarith
  calc q.1 = (olsSlope x y)⁻¹ * (olsSlope x y * q.1) := by field_simp [hbx]
    _ = (olsSlope x y)⁻¹ * (ly - olsIntercept x y) := by rw [this]

lemma eq_interXUpper_of_line {x y : ι → ℝ} (hbx : olsSlope x y ≠ 0) {q : ℝ × ℝ} {uy : ℝ}
    (hq2 : q.2 = uy) (hline : q.2 = olsIntercept x y + olsSlope x y * q.1) :
    q = interXUpper x y uy := by
  rw [interXUpper_def]
  apply Prod.ext _ hq2
  rw [hq2] at hline
  have : olsSlope x y * q.1 = uy - olsIntercept x y := by linarith
  calc q.1 = (olsSlope x y)⁻¹ * (olsSlope x y * q.1) := by field_simp [hbx]
    _ = (olsSlope x y)⁻¹ * (uy - olsIntercept x y) := by rw [this]

lemma eq_interYLower_of_line {x y : ι → ℝ} (hby : olsSlope y x ≠ 0) {q : ℝ × ℝ} {lx : ℝ}
    (hq1 : q.1 = lx) (hline : q.1 = olsIntercept y x + olsSlope y x * q.2) :
    q = interYLower x y lx := by
  rw [interYLower_def]
  apply Prod.ext hq1 _
  rw [hq1] at hline
  have : olsSlope y x * q.2 = lx - olsIntercept y x := by linarith
  calc q.2 = (olsSlope y x)⁻¹ * (olsSlope y x * q.2) := by field_simp [hby]
    _ = (olsSlope y x)⁻¹ * (lx - olsIntercept y x) := by rw [this]

lemma eq_interYUpper_of_line {x y : ι → ℝ} (hby : olsSlope y x ≠ 0) {q : ℝ × ℝ} {ux : ℝ}
    (hq1 : q.1 = ux) (hline : q.1 = olsIntercept y x + olsSlope y x * q.2) :
    q = interYUpper x y ux := by
  rw [interYUpper_def]
  apply Prod.ext hq1 _
  rw [hq1] at hline
  have : olsSlope y x * q.2 = ux - olsIntercept y x := by linarith
  calc q.2 = (olsSlope y x)⁻¹ * (olsSlope y x * q.2) := by field_simp [hby]
    _ = (olsSlope y x)⁻¹ * (ux - olsIntercept y x) := by rw [this]

lemma interXLower_mem_intersectionPoints {x y : ι → ℝ} (hbx : olsSlope x y ≠ 0)
    (lx ux ly uy : ℝ) :
    interXLower x y ly ∈ intersectionPoints x y lx ux ly uy := by
  rw [intersectionPoints_def, ite_eq_right hbx]
  simp

lemma interXUpper_mem_intersectionPoints {x y : ι → ℝ} (hbx : olsSlope x y ≠ 0)
    (lx ux ly uy : ℝ) :
    interXUpper x y uy ∈ intersectionPoints x y lx ux ly uy := by
  rw [intersectionPoints_def, ite_eq_right hbx]
  simp

lemma interYLower_mem_intersectionPoints {x y : ι → ℝ} (hby : olsSlope y x ≠ 0)
    (lx ux ly uy : ℝ) :
    interYLower x y lx ∈ intersectionPoints x y lx ux ly uy := by
  rw [intersectionPoints_def, ite_eq_right hby]
  simp

lemma interYUpper_mem_intersectionPoints {x y : ι → ℝ} (hby : olsSlope y x ≠ 0)
    (lx ux ly uy : ℝ) :
    interYUpper x y ux ∈ intersectionPoints x y lx ux ly uy := by
  rw [intersectionPoints_def, ite_eq_right hby]
  simp

lemma card_cornerPoints_le (lx ux ly uy : ℝ) : (cornerPoints lx ux ly uy).card ≤ 4 := by
  rw [cornerPoints_def]
  exact Finset.card_le_four

lemma card_intersectionPoints_le (x y : ι → ℝ) (lx ux ly uy : ℝ) :
    (intersectionPoints x y lx ux ly uy).card ≤ 4 := by
  rw [intersectionPoints_def]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (if olsSlope x y = 0 then (∅ : Finset (ℝ × ℝ))
      else {interXLower x y ly, interXUpper x y uy}).card ≤ 2 := by
    split_ifs <;> simp [Finset.card_le_two]
  have h2 : (if olsSlope y x = 0 then (∅ : Finset (ℝ × ℝ))
      else {interYLower x y lx, interYUpper x y ux}).card ≤ 2 := by
    split_ifs <;> simp [Finset.card_le_two]
  omega

/-- The combined corner and intersection candidate set has at most 8 points. -/
theorem card_corner_union_intersection_le (x y : ι → ℝ) (lx ux ly uy : ℝ) :
    (cornerPoints lx ux ly uy ∪ intersectionPoints x y lx ux ly uy).card ≤ 8 := by
  calc (cornerPoints lx ux ly uy ∪ intersectionPoints x y lx ux ly uy).card
      ≤ (cornerPoints lx ux ly uy).card + (intersectionPoints x y lx ux ly uy).card :=
        Finset.card_union_le _ _
    _ ≤ 4 + 4 :=
      Nat.add_le_add (card_cornerPoints_le _ _ _ _) (card_intersectionPoints_le _ _ _ _ _ _)
    _ = 8 := rfl

end RegressionAndCandidates

end Papers.arxiv_2405_14686
