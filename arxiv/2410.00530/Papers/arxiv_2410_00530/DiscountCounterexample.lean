module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_00530.Determination
public import Papers.arxiv_2410_00530.DiscountConvergence

/-!
# Incomplete-Space Counterexample for Proposition 5.7(a) at `α = 0`

Constructs the incomplete metric space `twoEndSpace = (0, 1] ∪ {-(n^2 + 2) : n ∈ ℕ} ⊆ ℝ` with
continuous bounded data `twoEndData` (`0 < ℓ ≤ 3 / 2`, `IsGLB (range ℓ) 0`, violating `(H₀)`).
Here `(𝒢_0)` admits a continuous Perron solution `twoEndU0` (`3 / 2 * x` on `(0, 1]` and
`(-x) / (√(-x - 2) + 1)` on the negative branch), yet the Perron solution `u₁` at discount `1`
satisfies `u₁ (1 / 2) ≥ 1 > 3 / 4 = twoEndU0 (1 / 2)`, proving `(H₀)` cannot be dropped from
`perronSolution_antitone` at `α = 0` on incomplete metric spaces even when `u₀` exists.

## Main declarations

- `Papers.«arxiv-2410.00530».twoEndSpace`: incomplete union `(0, 1] ∪ {-(n^2 + 2) : n ∈ ℕ} ⊆ ℝ`.
- `Papers.«arxiv-2410.00530».twoEndData`: continuous bounded data on `twoEndSpace` violating
  `HasCriticalDecaySeq`.
- `Papers.«arxiv-2410.00530».twoEndU0`: continuous undiscounted Perron solution on `twoEndSpace`.
- `Papers.«arxiv-2410.00530».isRealSolution_zero_twoEndU0`,
  `Papers.«arxiv-2410.00530».not_hasCriticalDecaySeq_twoEndData`,
  `Papers.«arxiv-2410.00530».isPerronSolution_zero_twoEndU0`,
  `Papers.«arxiv-2410.00530».twoEnd_not_antitone_at_zero`.

## Source correspondence

Companion counterexample to `main.tex` (`arXiv:2410.00530v1`),
Section 5.2, Proposition 5.7 `(a)` (`\label{prop: facts}`, lines 1451–1459).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

/-- Incomplete subset `(0, 1] ∪ {-(n ^ 2 + 2) : n ∈ ℕ} ⊆ ℝ` witnessing non-monotonicity of
Perron solutions at `α = 0` without `(H₀)`. -/
def twoEndSpace : Set ℝ :=
  Ioc (0 : ℝ) 1 ∪ {x : ℝ | ∃ n : ℕ, x = -((n : ℝ) ^ 2 + 2)}

theorem twoEndSpace_def :
    twoEndSpace = Ioc (0 : ℝ) 1 ∪ {x : ℝ | ∃ n : ℕ, x = -((n : ℝ) ^ 2 + 2)} := by rfl

@[simp, grind =]
theorem mem_twoEndSpace_iff {x : ℝ} :
    x ∈ twoEndSpace ↔ x ∈ Ioc (0 : ℝ) 1 ∨ ∃ n : ℕ, x = -((n : ℝ) ^ 2 + 2) := Iff.rfl

/-- `twoEndSpace` is nonempty (contains `1`). -/
instance instNonemptyTwoEndSpace : Nonempty twoEndSpace :=
  ⟨⟨1, Or.inl ⟨zero_lt_one, le_rfl⟩⟩⟩

private lemma neg_branch_lt_neg_one {x : twoEndSpace} (hx : ¬ 0 < x.1) :
    ∃ n : ℕ, x.1 = -((n : ℝ) ^ 2 + 2) := by
  rcases x.2 with hx1 | hx2
  · exact absurd hx1.1 hx
  · exact hx2

private lemma neg_branch_mem_neg_end (n : ℕ) :
    (-((n : ℝ) ^ 2 + 2) : ℝ) ∈ twoEndSpace := Or.inr ⟨n, rfl⟩

/-- Continuous bounded weight on `twoEndSpace`: constant `3 / 2` on `(0, 1]` and `1 / (n + 1)` at
`-(n ^ 2 + 2)`. -/
noncomputable def twoEndData (x : twoEndSpace) : ℝ :=
  if 0 < x.1 then 3 / 2 else 1 / (Real.sqrt (-x.1 - 2) + 1)

theorem twoEndData_def (x : twoEndSpace) :
    twoEndData x = if 0 < x.1 then 3 / 2 else 1 / (Real.sqrt (-x.1 - 2) + 1) := by rfl

private lemma twoEndData_pos_branch {x : twoEndSpace} (hx : 0 < x.1) : twoEndData x = 3 / 2 := by
  simp [twoEndData, hx]

private lemma twoEndData_neg_branch (n : ℕ) :
    twoEndData ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ = 1 / ((n : ℝ) + 1) := by
  have hneg : ¬ (0 : ℝ) < -((n : ℝ) ^ 2 + 2) := by nlinarith
  rw [twoEndData_def, ite_eq_right (fun h ↦ absurd h hneg)]
  have hsqrt : Real.sqrt (-(-((n : ℝ) ^ 2 + 2)) - 2) = (n : ℝ) := by
    rw [show -(-((n : ℝ) ^ 2 + 2)) - 2 = (n : ℝ) ^ 2 by ring, Real.sqrt_sq (Nat.cast_nonneg n)]
  rw [hsqrt]

/-- `twoEndData` satisfies `0 < twoEndData x ≤ 3 / 2` everywhere on `twoEndSpace`. -/
theorem twoEndData_bounds (x : twoEndSpace) : 0 < twoEndData x ∧ twoEndData x ≤ 3 / 2 := by
  by_cases hx : 0 < x.1
  · rw [twoEndData_pos_branch hx]; norm_num
  · obtain ⟨n, hn⟩ := neg_branch_lt_neg_one hx
    rw [show x = ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ from Subtype.ext hn,
      twoEndData_neg_branch]
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by positivity, (div_le_one (by positivity)).2 hden |>.trans (by norm_num)⟩

/-- `twoEndData` is continuous on `twoEndSpace`. -/
theorem continuous_twoEndData : Continuous twoEndData := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : 0 < x.1
  · refine (continuousAt_const (y := (3 / 2 : ℝ))).congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hx] with y hy
    exact (twoEndData_pos_branch hy).symm
  · have hneg : ∀ y : twoEndSpace, y.1 < 0 → twoEndData y = 1 / (Real.sqrt (-y.1 - 2) + 1) := by
      intro y hy; simp [twoEndData, not_lt.2 hy.le]
    have hx_lt : x.1 < 0 := by
      obtain ⟨n, hn⟩ := neg_branch_lt_neg_one hx; rw [hn]; nlinarith
    have hcont : ContinuousAt (fun y : twoEndSpace ↦ 1 / (Real.sqrt (-y.1 - 2) + 1)) x := by
      refine continuousAt_const.div ?_ (by have := Real.sqrt_nonneg (-x.1 - 2); positivity)
      exact ((Real.continuous_sqrt.comp (continuous_subtype_val.neg.sub continuous_const)).add
        continuous_const).continuousAt
    refine hcont.congr ?_
    filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds hx_lt] with y hy
    exact (hneg y hy).symm

/-- `IsGLB (range twoEndData) 0`. -/
theorem isGLB_twoEndData : IsGLB (range twoEndData) 0 := by
  refine ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ (twoEndData_bounds x).1.le, fun b hb ↦ ?_⟩
  by_contra! hb0
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / b)
  let xn : twoEndSpace := ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩
  have hlt : twoEndData xn < b := by
    rw [twoEndData_neg_branch, div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hb0).1 (hn.trans (lt_add_one (n : ℝ)))
  linarith [hb (mem_range_self xn)]

/-- Explicit undiscounted solution on `twoEndSpace`: `3 / 2 * x` on `(0, 1]` and
`(-x) / (√(-x - 2) + 1)` on the negative discrete branch. -/
noncomputable def twoEndU0 (x : twoEndSpace) : ℝ :=
  if 0 < x.1 then 3 / 2 * x.1 else (-x.1) / (Real.sqrt (-x.1 - 2) + 1)

theorem twoEndU0_def (x : twoEndSpace) :
    twoEndU0 x = if 0 < x.1 then 3 / 2 * x.1 else (-x.1) / (Real.sqrt (-x.1 - 2) + 1) := by rfl

private lemma twoEndU0_pos_branch {x : twoEndSpace} (hx : 0 < x.1) :
    twoEndU0 x = 3 / 2 * x.1 := by simp [twoEndU0, hx]

private lemma twoEndU0_neg_branch (n : ℕ) :
    twoEndU0 ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ =
      ((n : ℝ) ^ 2 + 2) / ((n : ℝ) + 1) := by
  have hneg : ¬ (0 : ℝ) < -((n : ℝ) ^ 2 + 2) := by nlinarith
  rw [twoEndU0_def, ite_eq_right (fun h ↦ absurd h hneg)]
  have hsqrt : Real.sqrt (-(-((n : ℝ) ^ 2 + 2)) - 2) = (n : ℝ) := by
    rw [show -(-((n : ℝ) ^ 2 + 2)) - 2 = (n : ℝ) ^ 2 by ring, Real.sqrt_sq (Nat.cast_nonneg n)]
  rw [hsqrt, neg_neg]

private lemma twoEndU0_nonneg (x : twoEndSpace) : 0 ≤ twoEndU0 x := by
  by_cases hx : 0 < x.1
  · rw [twoEndU0_pos_branch hx]; positivity
  · obtain ⟨n, hn⟩ := neg_branch_lt_neg_one hx
    rw [show x = ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ from Subtype.ext hn,
      twoEndU0_neg_branch]
    positivity

private lemma isGLB_twoEndU0 : IsGLB (range twoEndU0) 0 := by
  refine ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ twoEndU0_nonneg x, fun b hb ↦ ?_⟩
  by_contra! hb0
  let t : ℝ := min 1 (b / 3)
  let xt : twoEndSpace := ⟨t, Or.inl ⟨lt_min one_pos (by linarith), min_le_left _ _⟩⟩
  have hlt : twoEndU0 xt < b := by
    rw [twoEndU0_pos_branch (lt_min one_pos (by linarith))]
    have : t ≤ b / 3 := min_le_right _ _; linarith
  linarith [hb (mem_range_self xt)]

private lemma twoEndU0_slope_le (x : twoEndSpace) :
    globalSlope (fun y ↦ (twoEndU0 y : EReal)) x ≤ ENNReal.ofReal (twoEndData x) := by
  rw [globalSlope_coe_le_iff (twoEndData_bounds x).1.le]; intro y
  by_cases hx : 0 < x.1
  · rw [twoEndU0_pos_branch hx, twoEndData_pos_branch hx]
    have hxy : x.1 - y.1 ≤ dist x y :=
      (le_abs_self _).trans_eq (by rw [Subtype.dist_eq, Real.dist_eq])
    by_cases hy : 0 < y.1
    · rw [twoEndU0_pos_branch hy]; nlinarith
    · obtain ⟨m, hm⟩ := neg_branch_lt_neg_one hy
      have hy_val : twoEndU0 y = ((m : ℝ) ^ 2 + 2) / ((m : ℝ) + 1) := by
        rw [show y = ⟨-((m : ℝ) ^ 2 + 2), neg_branch_mem_neg_end m⟩ from Subtype.ext hm]
        exact twoEndU0_neg_branch m
      have h0 : (0 : ℝ) ≤ twoEndU0 y := twoEndU0_nonneg y
      have hdm : dist x y = x.1 + ((m : ℝ) ^ 2 + 2) := by
        rw [Subtype.dist_eq, Real.dist_eq, hm, abs_of_pos (by nlinarith)]; ring
      have hm2 : (2 : ℝ) ≤ ((m : ℝ) ^ 2 + 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [hy_val]
  · obtain ⟨n, hn⟩ := neg_branch_lt_neg_one hx
    rw [show x = ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ from Subtype.ext hn,
      twoEndU0_neg_branch, twoEndData_neg_branch]
    have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    by_cases hy : 0 < y.1
    · rw [twoEndU0_pos_branch hy]
      have hdx : dist (⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ : twoEndSpace) y =
          ((n : ℝ) ^ 2 + 2) + y.1 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (by dsimp; linarith)]; dsimp; ring
      have h1 : ((n : ℝ) ^ 2 + 2) / ((n : ℝ) + 1) ≤
          (((n : ℝ) ^ 2 + 2) + y.1) / ((n : ℝ) + 1) + 3 / 2 * y.1 := by
        have hle1 : ((n : ℝ) ^ 2 + 2) / ((n : ℝ) + 1) ≤ (((n : ℝ) ^ 2 + 2) + y.1) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith [hy.le]) hden_pos.le
        linarith
      rw [hdx, one_div_mul_eq_div]
      linarith
    · obtain ⟨m, hm⟩ := neg_branch_lt_neg_one hy
      rw [show y = ⟨-((m : ℝ) ^ 2 + 2), neg_branch_mem_neg_end m⟩ from Subtype.ext hm,
        twoEndU0_neg_branch]
      by_cases hnm : n = m
      · subst hnm; simp
      · have hd : dist (⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ : twoEndSpace)
            ⟨-((m : ℝ) ^ 2 + 2), neg_branch_mem_neg_end m⟩ = |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| := by
          rw [Subtype.dist_eq, Real.dist_eq]; dsimp
          rw [show -((n : ℝ) ^ 2 + 2) - -((m : ℝ) ^ 2 + 2) = (m : ℝ) ^ 2 - (n : ℝ) ^ 2 by ring]
        rw [hd]
        have hdm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hdiff_id : ((n : ℝ) ^ 2 + 2) / ((n : ℝ) + 1) - ((m : ℝ) ^ 2 + 2) / ((m : ℝ) + 1) =
            (((n : ℝ) - (m : ℝ)) * ((n : ℝ) * (m : ℝ) + (n : ℝ) + (m : ℝ) - 2)) /
              (((n : ℝ) + 1) * ((m : ℝ) + 1)) := by
          field_simp [hden_pos.ne', hdm_pos.ne']; ring
        rcases lt_or_gt_of_ne hnm with hlt | hgt
        · have hmn : (n : ℝ) < (m : ℝ) := Nat.cast_lt.2 hlt
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have habs : |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| = ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ)) := by
            rw [abs_of_nonneg (by nlinarith), sq_sub_sq, mul_comm]
          rw [habs, hdiff_id, div_le_iff₀ (mul_pos hden_pos hdm_pos)]
          have hrhs : (1 / ((n : ℝ) + 1)) * (((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ))) *
              (((n : ℝ) + 1) * ((m : ℝ) + 1)) =
              ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ)) * ((m : ℝ) + 1) := by
            field_simp [hden_pos.ne']
          rw [hrhs]
          have hsub_nonneg : 0 ≤ (m : ℝ) - (n : ℝ) := sub_nonneg.2 hmn.le
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          nlinarith [mul_nonneg hsub_nonneg hn0,
            mul_nonneg hsub_nonneg (by linarith : 0 ≤ (m : ℝ) - 1)]
        · have hnm' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.2 hgt
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have habs : |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| = ((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ)) := by
            rw [abs_sub_comm, abs_of_nonneg (by nlinarith), sq_sub_sq]; ring
          rw [habs, hdiff_id, div_le_iff₀ (mul_pos hden_pos hdm_pos)]
          have hrhs : (1 / ((n : ℝ) + 1)) * (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ))) *
              (((n : ℝ) + 1) * ((m : ℝ) + 1)) =
              ((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ)) * ((m : ℝ) + 1) := by
            field_simp [hden_pos.ne']
          rw [hrhs]; nlinarith [mul_nonneg (sub_nonneg.2 hnm'.le) hm0]

/-- `twoEndU0` is continuous on `twoEndSpace`. -/
theorem continuous_twoEndU0 : Continuous twoEndU0 := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : 0 < x.1
  · refine ((continuous_const (y := (3 / 2 : ℝ))).mul continuous_subtype_val).continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hx] with y hy
    exact (twoEndU0_pos_branch hy).symm
  · have hneg : ∀ y : twoEndSpace, y.1 < 0 → twoEndU0 y = (-y.1) / (Real.sqrt (-y.1 - 2) + 1) := by
      intro y hy; simp [twoEndU0, not_lt.2 hy.le]
    have hx_lt : x.1 < 0 := by
      obtain ⟨n, hn⟩ := neg_branch_lt_neg_one hx; rw [hn]; nlinarith
    have hcont : ContinuousAt (fun y : twoEndSpace ↦ (-y.1) / (Real.sqrt (-y.1 - 2) + 1)) x := by
      refine continuous_subtype_val.neg.continuousAt.div ?_
        (by have := Real.sqrt_nonneg (-x.1 - 2); positivity)
      exact ((Real.continuous_sqrt.comp (continuous_subtype_val.neg.sub continuous_const)).add
        continuous_const).continuousAt
    refine hcont.congr ?_
    filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds hx_lt] with y hy
    exact (hneg y hy).symm

private lemma twoEndData_le_slope (x : twoEndSpace) :
    ENNReal.ofReal (twoEndData x) ≤ globalSlope (fun y ↦ (twoEndU0 y : EReal)) x := by
  by_cases hx : 0 < x.1
  · rw [twoEndData_pos_branch hx, globalSlope_coe]
    have hx_mem : x.1 ∈ Ioc (0 : ℝ) 1 := by
      rcases x.2 with hx1 | ⟨n, hn⟩; · exact hx1
      · exfalso; rw [hn] at hx; nlinarith
    let y : twoEndSpace := ⟨x.1 / 2, Or.inl ⟨half_pos hx, (half_lt_self hx).le.trans hx_mem.2⟩⟩
    have hyx : y ≠ x := by
      intro heq; have h1 : (y.1 : ℝ) = x.1 := congrArg Subtype.val heq; dsimp [y] at h1; linarith
    have hdiv := div_edist_le_globalSlope (fun z ↦ (twoEndU0 z : EReal)) hyx
    have hval : (twoEndU0 x - twoEndU0 y : ℝ) = 3 / 2 * (x.1 - y.1) := by
      rw [twoEndU0_pos_branch hx, twoEndU0_pos_branch (half_pos hx)]; ring
    have heq_quot : ((twoEndU0 x : EReal) - (twoEndU0 y : EReal)).toENNReal / edist x y =
        ENNReal.ofReal (3 / 2) := by
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal, hval, edist_dist, Subtype.dist_eq,
        Real.dist_eq, abs_of_pos (by dsimp [y]; linarith), ENNReal.ofReal_mul (by norm_num),
        ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 (by dsimp [y]; linarith)).ne'
          ENNReal.ofReal_ne_top]
    rw [globalSlope_coe] at hdiv; exact heq_quot ▸ hdiv
  · obtain ⟨n, hn⟩ := neg_branch_lt_neg_one hx
    rw [show x = ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ from Subtype.ext hn,
      twoEndData_neg_branch]
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 + 2 := by positivity
    have hlim : Tendsto (fun t : ℝ ↦
        ENNReal.ofReal (twoEndU0 ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ -
            3 / 2 * t) /
          ENNReal.ofReal (((n : ℝ) ^ 2 + 2) + t)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (1 / ((n : ℝ) + 1)))) := by
      have hc : ContinuousAt (fun t : ℝ ↦
          ENNReal.ofReal (twoEndU0 ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ -
              3 / 2 * t) /
            ENNReal.ofReal (((n : ℝ) ^ 2 + 2) + t)) 0 :=
        ENNReal.Tendsto.div (ENNReal.continuous_ofReal.continuousAt.comp
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
          (Or.inl (by
            rw [mul_zero, sub_zero, twoEndU0_neg_branch]
            exact (ENNReal.ofReal_pos.2 (by positivity)).ne'))
          (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id))
          (Or.inl ENNReal.ofReal_ne_top)
      have h0 : ENNReal.ofReal (twoEndU0 ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ -
            3 / 2 * 0) /
          ENNReal.ofReal (((n : ℝ) ^ 2 + 2) + 0) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [mul_zero, sub_zero, add_zero, twoEndU0_neg_branch,
          ← ENNReal.ofReal_div_of_pos hden_pos, div_div, mul_comm ((n : ℝ) + 1), ← div_div,
          div_self hden_pos.ne']
      exact h0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [globalSlope_coe]
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    let yt : twoEndSpace := ⟨t, Or.inl ⟨ht.1, ht.2.le⟩⟩
    have hyt_ne : yt ≠ ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ := by
      intro heq; have h1 : (yt.1 : ℝ) = -((n : ℝ) ^ 2 + 2) := congrArg Subtype.val heq
      dsimp [yt] at h1; linarith [ht.1]
    have hdiv := div_edist_le_globalSlope (fun z ↦ (twoEndU0 z : EReal)) hyt_ne
    rw [globalSlope_coe] at hdiv
    refine hdiv.trans' ?_
    have hyt_pos : (0 : ℝ) < yt.1 := ht.1
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, twoEndU0_pos_branch hyt_pos, edist_dist,
      Subtype.dist_eq, Real.dist_eq, abs_of_neg (by dsimp [yt]; linarith [ht.1])]
    dsimp [yt]; rw [show -(-((n : ℝ) ^ 2 + 2) - t) = ((n : ℝ) ^ 2 + 2) + t by ring]

/-- `twoEndU0` is a continuous real-valued solution of `IsRealSolution 0 twoEndData`. -/
theorem isRealSolution_zero_twoEndU0 : IsRealSolution 0 twoEndData twoEndU0 :=
  isRealSolution_iff_eq.2 ⟨continuous_twoEndU0.lowerSemicontinuous, isGLB_twoEndU0, fun x ↦ by
    simp only [zero_mul, ENNReal.ofReal_zero, zero_add]
    exact le_antisymm (twoEndU0_slope_le x) (twoEndData_le_slope x)⟩

/-- `twoEndData` violates `HasCriticalDecaySeq` on `twoEndSpace`. -/
theorem not_hasCriticalDecaySeq_twoEndData : ¬ HasCriticalDecaySeq twoEndData := by
  intro hH; obtain ⟨z, hz_enn, hz_lim⟩ := hasCriticalDecaySeq_iff.1 hH
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hz_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2)))
  have hz_neg (k : ℕ) : ¬ 0 < (z (K + k)).1 := fun hpos ↦ by
    have hk : twoEndData (z (K + k)) < 3 / 2 := hK (K + k) (Nat.le_add_right K k)
    rw [twoEndData_pos_branch hpos] at hk; exact lt_irrefl _ hk
  let w : ℕ → SqNatSet := fun k ↦ ⟨-(z (K + k)).1 - 2, by
    obtain ⟨n, hn⟩ := neg_branch_lt_neg_one (hz_neg k)
    exact mem_sqNatSet_iff.2 ⟨n, by rw [hn]; ring⟩⟩
  have hdata (k : ℕ) : sqNatData (w k) = twoEndData (z (K + k)) := by
    obtain ⟨n, hn⟩ := neg_branch_lt_neg_one (hz_neg k)
    have hx' : z (K + k) = ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ := Subtype.ext hn
    have hw' : w k = ⟨(n : ℝ) ^ 2, mem_sqNatSet_iff.2 ⟨n, rfl⟩⟩ :=
      Subtype.ext (by dsimp [w]; rw [hn]; ring)
    rw [hx', hw', twoEndData_neg_branch, sqNatData_def, Real.sqrt_sq (Nat.cast_nonneg n)]
  have hw_lim : Tendsto (sqNatData ∘ w) atTop (𝓝 0) := by
    rw [show sqNatData ∘ w = fun k ↦ twoEndData (z (K + k)) from funext hdata]
    exact hz_lim.comp (tendsto_add_atTop_nat K |>.congr fun k ↦ add_comm k K)
  have hw_dist (k : ℕ) : edist (w k) (w (k + 1)) = edist (z (K + k)) (z (K + k + 1)) := by
    rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    rw [show (w k).1 - (w (k + 1)).1 = -((z (K + k)).1 - (z (K + k + 1)).1) by
      dsimp [w]; rw [add_assoc K k 1]; ring, abs_neg]
  have hw_sum : (∑' k, ENNReal.ofReal (sqNatData (w k)) * edist (w k) (w (k + 1))) < ⊤ := by
    let f : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (twoEndData (z n)) * edist (z n) (z (n + 1))
    have hshift : (∑' k, f (K + k)) ≤ ∑' n, f n := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N ↦ le_iSup_of_le (K + N) ?_
      have hsub : (∑ k ∈ Finset.range N, f (K + k)) = ∑ j ∈ Finset.Ico K (K + N), f j := by
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih, Nat.add_succ,
            Finset.sum_Ico_succ_top (Nat.le_add_right K m)]
      rw [hsub]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_range.2
        (Finset.mem_Ico.1 hj).2) fun _ _ _ ↦ zero_le
    refine (hshift.trans_lt hz_enn).trans_eq' ?_
    congr 1 with k; dsimp only [f]; rw [hdata k, hw_dist k]
  exact not_exists_isRealSolution_zero_sqNat.2.2.2.2.2.2.2.1
    (hasCriticalDecaySeq_iff.2 ⟨w, hw_sum, hw_lim⟩)

private lemma twoEnd_sol_neg_ge_quarter {v : twoEndSpace → ℝ} (hv : IsRealSolution 0 twoEndData v) :
    ∀ n : ℕ, 1 / 4 ≤ v ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ := by
  have heq := (isRealSolution_iff_eq.1 hv).2.2; intro n
  let x : twoEndSpace := ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩
  have hx := heq x; simp only [zero_mul, ENNReal.ofReal_zero, zero_add] at hx
  rw [twoEndData_neg_branch] at hx
  have hbound : ∀ y : twoEndSpace, y ≠ x → (n : ℝ) + 1 ≤ 2 * dist x y := by
    intro y hy
    by_cases hy0 : 0 < y.1
    · have hxval : x.1 = -((n : ℝ) ^ 2 + 2) := rfl
      rw [Subtype.dist_eq, Real.dist_eq, hxval, abs_of_neg (by linarith [sq_nonneg (n : ℝ)])]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    · obtain ⟨m, hm⟩ := neg_branch_lt_neg_one hy0
      have hmn : m ≠ n := by intro heq'; subst heq'; exact hy (Subtype.ext (by dsimp [x]; rw [hm]))
      have hxval : x.1 = -((n : ℝ) ^ 2 + 2) := rfl
      rw [Subtype.dist_eq, Real.dist_eq, hxval, hm,
        show -((n : ℝ) ^ 2 + 2) - -((m : ℝ) ^ 2 + 2) = (m : ℝ) ^ 2 - (n : ℝ) ^ 2 by ring]
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        rw [abs_of_neg (by nlinarith)]
        have hgap : (n : ℝ) ^ 2 - (m : ℝ) ^ 2 = ((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ)) := by ring
        nlinarith
      · have hn_le : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith
  have hgt : ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) <
      globalSlope (fun y ↦ (v y : EReal)) x := by
    rw [hx]; refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div_lt_one_div (by positivity) hpos]; linarith
  rw [globalSlope_coe, lt_iSup_iff] at hgt
  obtain ⟨y, hy_gt⟩ := hgt; rw [lt_iSup_iff] at hy_gt; obtain ⟨hyx, hy_gt⟩ := hy_gt
  have hmul : ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) * edist x y <
      ENNReal.ofReal (v x - v y) := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl (edist_pos.2 hyx.symm).ne')
      (Or.inl (edist_ne_top x y))] at hy_gt
  have hreal : (1 / (2 * ((n : ℝ) + 1))) * dist x y < v x - v y := by
    rw [edist_dist, ← ENNReal.ofReal_mul (by positivity)] at hmul
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg (by positivity) dist_nonneg)).1 hmul
  have hdist_ge : ((n : ℝ) + 1) / 2 ≤ dist x y := by linarith [hbound y hyx]
  have hquarter : 1 / 4 ≤ (1 / (2 * ((n : ℝ) + 1))) * (((n : ℝ) + 1) / 2) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine le_of_eq ?_; field_simp [hpos.ne']; norm_num
  have hstep_le : (1 / (2 * ((n : ℝ) + 1))) * (((n : ℝ) + 1) / 2) ≤
      (1 / (2 * ((n : ℝ) + 1))) * dist x y :=
    mul_le_mul_of_nonneg_left hdist_ge (by positivity)
  linarith [(isRealSolution_iff.1 hv).1.nonneg y]

private lemma exists_seq_pos_tendsto_zero {v : twoEndSpace → ℝ}
    (hv : IsRealSolution 0 twoEndData v) :
    ∃ s : ℕ → twoEndSpace,
      Tendsto (fun k ↦ (s k).1) atTop (𝓝 0) ∧ Tendsto (fun k ↦ v (s k)) atTop (𝓝 0) := by
  have hsub := (isRealSolution_iff.1 hv).1
  have h0 : (⨅ z, (v z : EReal)) = 0 := by
    refine le_antisymm ?_ (le_iInf fun z ↦ EReal.coe_nonneg.2 (hsub.nonneg z))
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    induction b using EReal.rec with
    | bot => exact bot_le
    | top =>
      obtain ⟨x₀⟩ := instNonemptyTwoEndSpace
      exact absurd (hb.trans_le (iInf_le _ x₀)) (not_lt_of_ge le_top)
    | coe r =>
      have hlb : r ∈ lowerBounds (range v) := fun _ ⟨z, hz⟩ ↦ hz ▸
        EReal.coe_le_coe_iff.1 (hb.le.trans (iInf_le _ z))
      exact EReal.coe_le_coe_iff.2 ((isRealSubsolution_iff.1 hsub).1.2 hlb)
  have hlt_k (k : ℕ) : ∃ z : twoEndSpace, v z < 1 / ((k : ℝ) + 8) := by
    have hinf : (⨅ z, (v z : EReal)) < ((1 / ((k : ℝ) + 8) : ℝ) : EReal) :=
      h0 ▸ EReal.coe_pos.2 (by positivity)
    obtain ⟨z, hz⟩ := iInf_lt_iff.1 hinf
    exact ⟨z, EReal.coe_lt_coe_iff.1 hz⟩
  choose z hz using hlt_k
  have hz_pos (k : ℕ) : 0 < (z k).1 := by
    by_contra! hz0
    obtain ⟨n, hn⟩ := neg_branch_lt_neg_one (not_lt.2 hz0)
    have h14 : 1 / 4 ≤ v (z k) := by
      have hzk : z k = ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ := Subtype.ext hn
      rw [hzk]; exact twoEnd_sol_neg_ge_quarter hv n
    have hk : (1 : ℝ) / ((k : ℝ) + 8) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith [hz k]
  have hz_mem (k : ℕ) : (z k).1 ∈ Icc (0 : ℝ) 1 := by
    rcases (z k).2 with hx1 | ⟨n, hn⟩
    · exact ⟨hx1.1.le, hx1.2⟩
    · exfalso; have := hz_pos k; rw [hn] at this; nlinarith
  obtain ⟨p, hp, φ, hφ, hp_lim⟩ := isCompact_Icc.tendsto_subseq hz_mem
  have hvz_lim : Tendsto (fun k ↦ v (z (φ k))) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ hsub.nonneg _) (fun k ↦ (hz (φ k)).le)
      ((tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ.tendsto_atTop)
  have hp0 : p = 0 := by
    by_contra hp_ne
    have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp_ne)
    let pSub : twoEndSpace := ⟨p, Or.inl ⟨hp_pos, hp.2⟩⟩
    have hpSub_pos : (0 : ℝ) < pSub.1 := hp_pos
    have hsub_lim : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 pSub) := tendsto_subtype_rng.2 hp_lim
    have hvp0 : v pSub = 0 := by
      refine le_antisymm ?_ (hsub.nonneg pSub)
      by_contra! hpos
      have hlsc := (lowerSemicontinuousAt_iff.1
        (lowerSemicontinuous_iff.1 (isRealSolution_iff_eq.1 hv).1 pSub)) (v pSub / 2)
        (half_lt_self hpos)
      obtain ⟨k, hk1, hk2⟩ := ((hsub_lim.eventually hlsc).and
        (hvz_lim.eventually (gt_mem_nhds (half_pos hpos)))).exists
      linarith
    have hslope0 : globalSlope (fun y ↦ (v y : EReal)) pSub = 0 := by
      rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
      refine (globalSlope_coe_le_iff le_rfl).2 fun y ↦ ?_
      rw [hvp0, zero_sub, zero_mul]
      linarith [hsub.nonneg y]
    have heq := (isRealSolution_iff_eq.1 hv).2.2 pSub
    simp only [zero_mul, ENNReal.ofReal_zero, zero_add, hslope0] at heq
    rw [twoEndData_pos_branch hpSub_pos] at heq
    have h32 : (0 : ℝ≥0∞) < ENNReal.ofReal (3 / 2) := ENNReal.ofReal_pos.2 (by norm_num)
    rw [← heq] at h32; exact lt_irrefl _ h32
  exact ⟨fun k ↦ z (φ k), hp0 ▸ hp_lim, hvz_lim⟩

/-- Under `(twoEndSpace, twoEndData)`, `twoEndU0` is the Perron solution of `(𝒢_0)`. -/
theorem isPerronSolution_zero_twoEndU0 : IsPerronSolution 0 twoEndData twoEndU0 :=
  isPerronSolution_iff.2 ⟨isRealSolution_zero_twoEndU0, fun v hv x ↦ by
    obtain ⟨s, hs_val, hs_v⟩ := exists_seq_pos_tendsto_zero hv
    have hsub := (isRealSolution_iff.1 hv).1
    have hslope := (isRealSubsolution_iff.1 hsub).2 x
    simp only [zero_mul, ENNReal.ofReal_zero, zero_add] at hslope
    have hle_k (k : ℕ) : v x - twoEndData x * |x.1 - (s k).1| ≤ v (s k) := by
      have hs_slope := ((globalSlope_coe_le_iff (twoEndData_bounds x).1.le).1 hslope) (s k)
      rw [Subtype.dist_eq, Real.dist_eq] at hs_slope; linarith
    have hlim : Tendsto (fun k ↦ v x - twoEndData x * |x.1 - (s k).1|) atTop
        (𝓝 (v x - twoEndData x * |x.1 - 0|)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hs_val).abs))
    have hle_lim : v x - twoEndData x * |x.1| ≤ 0 := by
      have := le_of_tendsto_of_tendsto hlim hs_v (Eventually.of_forall hle_k)
      simpa only [sub_zero] using this
    have hle_rhs : v x ≤ twoEndData x * |x.1| := sub_nonpos.1 hle_lim
    refine hle_rhs.trans_eq ?_
    by_cases hx : 0 < x.1
    · rw [twoEndData_pos_branch hx, twoEndU0_pos_branch hx, abs_of_pos hx]
    · obtain ⟨n, hn⟩ := neg_branch_lt_neg_one hx
      rw [show x = ⟨-((n : ℝ) ^ 2 + 2), neg_branch_mem_neg_end n⟩ from Subtype.ext hn,
        twoEndData_neg_branch, twoEndU0_neg_branch, abs_of_neg (by dsimp; nlinarith)]
      dsimp; ring⟩

/-- Counterexample on the incomplete metric space `twoEndSpace` showing that Proposition 5.7 `(a)`
(`perronSolution β ℓ ≤ perronSolution α ℓ`) fails at `α = 0` without `(H₀)`, even when continuous
bounded data `ℓ` satisfies `0 < ℓ ≤ 3 / 2`, `IsGLB (range ℓ) 0`, and `IsPerronSolution 0 ℓ u₀`
exists. -/
theorem twoEnd_not_antitone_at_zero :
    ∃ (Y : Type) (_ : MetricSpace Y) (ℓ u₀ u₁ : Y → ℝ),
      Continuous ℓ ∧ LowerSemicontinuous ℓ ∧ (∀ y, 0 < ℓ y ∧ ℓ y ≤ 3 / 2) ∧
      IsGLB (range ℓ) 0 ∧ BddAbove (range ℓ) ∧ ¬ HasCriticalDecaySeq ℓ ∧
      Continuous u₀ ∧ IsPerronSolution 0 ℓ u₀ ∧ IsPerronSolution 1 ℓ u₁ ∧ ¬ u₁ ≤ u₀ := by
  let w : twoEndSpace → ℝ := fun x ↦ if 0 < x.1 then 1 else 0
  have hw_glb : IsGLB (range w) 0 := by
    refine ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ (by dsimp [w]; split_ifs <;> norm_num), fun b hb ↦ ?_⟩
    have hx0 : w ⟨-2, Or.inr ⟨0, by norm_num⟩⟩ = 0 := by simp [w]
    exact hx0 ▸ hb (mem_range_self _)
  have hw_sub : IsRealSubsolution 1 twoEndData w := by
    refine isRealSubsolution_iff.2 ⟨hw_glb, fun x ↦ ?_⟩
    by_cases hx : 0 < x.1
    · have hslope : globalSlope (fun y ↦ (w y : EReal)) x ≤ ENNReal.ofReal (1 / 2) := by
        rw [globalSlope_coe_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)]; intro y
        by_cases hy : 0 < y.1
        · simp [w, hx, hy]
        · obtain ⟨m, hm⟩ := neg_branch_lt_neg_one hy
          have hdist : 2 ≤ dist x y := by
            rw [Subtype.dist_eq, Real.dist_eq, hm, abs_of_pos (by nlinarith)]
            nlinarith [sq_nonneg (m : ℝ)]
          simp only [w, hx, ↓reduceIte, hy]
          linarith
      have hwx : w x = 1 := by simp [w, hx]
      rw [twoEndData_pos_branch hx, hwx, mul_one]
      calc ENNReal.ofReal 1 + globalSlope (fun y ↦ (w y : EReal)) x
          ≤ ENNReal.ofReal 1 + ENNReal.ofReal (1 / 2) := add_le_add le_rfl hslope
        _ = ENNReal.ofReal (3 / 2) := by
          rw [← ENNReal.ofReal_add zero_le_one (by norm_num)]; norm_num
    · have hwx : w x = 0 := by simp [w, hx]
      have hslope0 : globalSlope (fun y ↦ (w y : EReal)) x = 0 := by
        rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
        refine (globalSlope_coe_le_iff le_rfl).2 fun y ↦ ?_
        rw [hwx, zero_sub, zero_mul]
        have hy0 : 0 ≤ w y := by dsimp [w]; split_ifs <;> norm_num
        linarith
      rw [hwx, mul_zero, ENNReal.ofReal_zero, hslope0, zero_add]
      exact bot_le
  have hu1_P := isPerronSolution_perronSolution_of_pos one_pos
    continuous_twoEndData.lowerSemicontinuous isGLB_twoEndData
  have hle_u1 := le_perronSolution_of_isRealSubsolution_of_pos one_pos
    (fun x ↦ (twoEndData_bounds x).1.le) hw_sub
  refine ⟨twoEndSpace, inferInstance, twoEndData, twoEndU0, perronSolution 1 twoEndData,
    continuous_twoEndData, continuous_twoEndData.lowerSemicontinuous, twoEndData_bounds,
    isGLB_twoEndData, ⟨3 / 2, fun _ ⟨y, hy⟩ ↦ hy ▸ (twoEndData_bounds y).2⟩,
    not_hasCriticalDecaySeq_twoEndData, continuous_twoEndU0, isRealSolution_zero_twoEndU0 |>
      fun _ ↦ isPerronSolution_zero_twoEndU0,
    hu1_P, fun hle ↦ ?_⟩
  let xhalf : twoEndSpace := ⟨1 / 2, Or.inl ⟨by norm_num, by norm_num⟩⟩
  have hx_pos : (0 : ℝ) < xhalf.1 := by dsimp [xhalf]; norm_num
  have hw1 : w xhalf = 1 := by simp [w, hx_pos]
  have hu0_val : twoEndU0 xhalf = 3 / 4 := by
    rw [twoEndU0_pos_branch hx_pos]; dsimp [xhalf]; norm_num
  linarith [hw1 ▸ hle_u1 xhalf, hle xhalf]

end Papers.arxiv_2410_00530
