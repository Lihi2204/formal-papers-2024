module

public import PaperLib.Topology.Coarse.MetricNet
public import PaperLib.Topology.MetricSpace.ExtendedGH

/-!
# Infinite-Dimensional Counterexample in $\ell^2$

This module formalizes the infinite-dimensional counterexample in $\ell^2(\mathbb{N}, \mathbb{R})$
showing that finiteness of the extended Gromov–Hausdorff distance between an inner-product space and
a subset does not imply the metric net property when the ambient dimension is infinite.

Working on the genuine sequence space `lp (fun _ : ℕ ↦ ℝ) 2`, we define the closed hyperplane
`ellTwoZeroFirst` of sequences with vanishing initial coordinate, construct the right-shift
surjective isometry `ellTwoIsometryEquivZeroFirst` onto `ellTwoZeroFirst` to conclude
`Metric.realizationEGHDist (lp (fun _ : ℕ ↦ ℝ) 2) ellTwoZeroFirst = 0 < ⊤`, and evaluate distances
from the first-axis vectors `ellTwoFirstAxis ε = (ε, 0, 0, …)` to prove that `ellTwoZeroFirst` is
not a metric net and admits arbitrarily large closed balls disjoint from it.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2411_13539`:

- `ellTwoZeroFirst`, `ellTwoZeroFirst_def`, `mem_ellTwoZeroFirst_iff`, `zero_mem_ellTwoZeroFirst`,
  `isClosed_ellTwoZeroFirst`: the closed hyperplane
  $A = \{(x_0, x_1, \dots) \in \ell^2(\mathbb{N}, \mathbb{R}) : x_0 = 0\}$.
- `ellTwoIsometryEquivZeroFirst`, `ellTwoIsometryEquivZeroFirst_apply_zero`,
  `ellTwoIsometryEquivZeroFirst_apply_succ`, `ellTwoIsometryEquivZeroFirst_symm_apply`: surjective
  right-shift isometry `lp (fun _ : ℕ ↦ ℝ) 2 ≃ᵢ ellTwoZeroFirst`.
- `ghEDist_ellTwo_ellTwoZeroFirst`, `ghEDist_ellTwo_ellTwoZeroFirst_lt_top`: vanishing and
  finiteness of `Metric.realizationEGHDist (lp (fun _ : ℕ ↦ ℝ) 2) ellTwoZeroFirst`.
- `ellTwoFirstAxis`, `ellTwoFirstAxis_def`, `ellTwoFirstAxis_apply_zero`,
  `ellTwoFirstAxis_apply_succ`, `ellTwoFirstAxis_apply_of_ne_zero`, `ellTwoFirstAxis_zero`,
  `norm_ellTwoFirstAxis`, `dist_ellTwoFirstAxis_zero`: first-coordinate vector
  $(\varepsilon, 0, 0, \dots) \in \ell^2(\mathbb{N}, \mathbb{R})$.
- `abs_le_dist_ellTwoFirstAxis_of_mem_ellTwoZeroFirst`,
  `dist_ellTwoFirstAxis_ge_of_mem_ellTwoZeroFirst`, `infEDist_ellTwoFirstAxis_ellTwoZeroFirst`,
  `ofReal_le_infEDist_ellTwoFirstAxis_ellTwoZeroFirst`,
  `ofReal_le_hausdorffEDist_singleton_ellTwoFirstAxis`,
  `ofReal_le_hausdorffEDist_singleton_ellTwoFirstAxis_of_pos`: point-to-set and singleton Hausdorff
  distance lower bounds from `ellTwoFirstAxis ε` to `ellTwoZeroFirst`.
- `not_isNet_ellTwoZeroFirst`, `closedBall_ellTwoFirstAxis_subset_compl`,
  `sSup_emptyBallRadius_ellTwoZeroFirst_eq_top`, `ellTwo_ghEDist_lt_top_and_not_isNet`: failure of
  `Metric.IsNet ellTwoZeroFirst` and unboundedness of radii of closed balls contained in
  `ellTwoZeroFirstᶜ`.

## Source correspondence

- Source file: `main.tex`
  (inside `namespace Papers.arxiv_2411_13539`)
- `\label{examplel2}`:
  `ellTwoZeroFirst`,
  `ellTwoZeroFirst_def`,
  `mem_ellTwoZeroFirst_iff`,
  `zero_mem_ellTwoZeroFirst`,
  `isClosed_ellTwoZeroFirst`,
  `ellTwoIsometryEquivZeroFirst`,
  `ellTwoIsometryEquivZeroFirst_apply_zero`,
  `ellTwoIsometryEquivZeroFirst_apply_succ`,
  `ellTwoIsometryEquivZeroFirst_symm_apply`,
  `ghEDist_ellTwo_ellTwoZeroFirst`,
  `ghEDist_ellTwo_ellTwoZeroFirst_lt_top`,
  `ellTwoFirstAxis`,
  `ellTwoFirstAxis_def`,
  `ellTwoFirstAxis_apply_zero`,
  `ellTwoFirstAxis_apply_succ`,
  `ellTwoFirstAxis_apply_of_ne_zero`,
  `ellTwoFirstAxis_zero`,
  `norm_ellTwoFirstAxis`,
  `dist_ellTwoFirstAxis_zero`,
  `abs_le_dist_ellTwoFirstAxis_of_mem_ellTwoZeroFirst`,
  `dist_ellTwoFirstAxis_ge_of_mem_ellTwoZeroFirst`,
  `infEDist_ellTwoFirstAxis_ellTwoZeroFirst`,
  `ofReal_le_infEDist_ellTwoFirstAxis_ellTwoZeroFirst`,
  `ofReal_le_hausdorffEDist_singleton_ellTwoFirstAxis`,
  `ofReal_le_hausdorffEDist_singleton_ellTwoFirstAxis_of_pos`,
  `not_isNet_ellTwoZeroFirst`,
  `closedBall_ellTwoFirstAxis_subset_compl`,
  `sSup_emptyBallRadius_ellTwoZeroFirst_eq_top`,
  `ellTwo_ghEDist_lt_top_and_not_isNet`

## Implementation notes

In `\label{examplel2}`, sequences in $\ell_2$ are 1-indexed as $(x_1, x_2, \dots)$ and the display
writes $\mathrm{d}_H((\varepsilon, 0, \dots), A) \ge \varepsilon$ with a point in the first
argument. Here $\ell^2$ is modeled on `ℕ` starting at `0`, and we formalize both the exact
point-to-set extended distance `infEDist (ellTwoFirstAxis ε) ellTwoZeroFirst = ENNReal.ofReal ε`
(for `0 ≤ ε`) and the singleton Hausdorff lower bound
`ENNReal.ofReal ε ≤ hausdorffEDist {ellTwoFirstAxis ε} ellTwoZeroFirst`, then apply the
point-to-set bound at `ε = r + 1` to exclude `ellTwoFirstAxis (r + 1)` from the closed
`r`-thickening of `A`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_13539

open Set Metric
open scoped ENNReal

section ZeroFirstHyperplane

/-- The closed hyperplane $A = \{(x_0, x_1, \dots) \in \ell^2(\mathbb{N}, \mathbb{R}) : x_0 = 0\}$
of real square-summable sequences whose initial coordinate vanishes. -/
def ellTwoZeroFirst : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | x 0 = 0}

/-- Equational unfolding of `ellTwoZeroFirst`. -/
theorem ellTwoZeroFirst_def :
    ellTwoZeroFirst = {x : lp (fun _ : ℕ ↦ ℝ) 2 | x 0 = 0} :=
  rfl

/-- Membership characterization for `ellTwoZeroFirst`. -/
@[simp, grind =]
theorem mem_ellTwoZeroFirst_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ ellTwoZeroFirst ↔ x 0 = 0 :=
  Iff.rfl

/-- The zero sequence in $\ell^2(\mathbb{N}, \mathbb{R})$ belongs to `ellTwoZeroFirst`. -/
theorem zero_mem_ellTwoZeroFirst : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ ellTwoZeroFirst :=
  rfl

/-- `ellTwoZeroFirst` is a closed subset of $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem isClosed_ellTwoZeroFirst : IsClosed ellTwoZeroFirst :=
  isClosed_eq (lp.lipschitzWith_one_eval 2 0).continuous continuous_const

end ZeroFirstHyperplane

section RightShiftIsometry

private lemma two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by
  norm_num

private def rightShiftSeq (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

private lemma memℓp_rightShiftSeq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (rightShiftSeq x) 2 :=
  (memℓp_gen_iff two_toReal_pos).mpr
    ((summable_nat_add_iff 1).mp ((lp.memℓp x).summable two_toReal_pos))

private def rightShiftLp (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨rightShiftSeq x, memℓp_rightShiftSeq x⟩

private lemma rightShiftLp_sub (x₁ x₂ : lp (fun _ : ℕ ↦ ℝ) 2) :
    rightShiftLp x₁ - rightShiftLp x₂ = rightShiftLp (x₁ - x₂) := by
  ext n
  cases n with
  | zero => exact sub_zero 0
  | succ k => rfl

private lemma norm_rightShiftLp (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖rightShiftLp x‖ = ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := two_toReal_pos
  refine Real.rpow_left_injOn hp.ne' (lp.norm_nonneg' _) (lp.norm_nonneg' _) ?_
  dsimp only
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp,
    ((lp.memℓp (rightShiftLp x)).summable hp).tsum_eq_zero_add]
  have h0 : ‖(rightShiftLp x) 0‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
    change ‖(0 : ℝ)‖ ^ (2 : ℝ≥0∞).toReal = 0
    rw [norm_zero, Real.zero_rpow hp.ne']
  rw [h0, zero_add]
  rfl

/-- Surjective right-shift isometry from $\ell^2(\mathbb{N}, \mathbb{R})$ onto its closed hyperplane
`ellTwoZeroFirst`, mapping $(x_0, x_1, \dots)$ to $(0, x_0, x_1, \dots)$. -/
def ellTwoIsometryEquivZeroFirst : lp (fun _ : ℕ ↦ ℝ) 2 ≃ᵢ ellTwoZeroFirst where
  toFun x :=
    ⟨⟨fun
        | 0 => 0
        | n + 1 => x n,
      (memℓp_gen_iff (by norm_num)).mpr
        ((summable_nat_add_iff 1).mp ((lp.memℓp x).summable (by norm_num)))⟩,
      rfl⟩
  invFun y :=
    ⟨fun n ↦ (y : lp (fun _ : ℕ ↦ ℝ) 2) (n + 1),
      (memℓp_gen_iff (by norm_num)).mpr
        ((summable_nat_add_iff 1).mpr ((lp.memℓp y.1).summable (by norm_num)))⟩
  left_inv x := by
    ext n
    rfl
  right_inv y := by
    apply Subtype.ext
    ext n
    cases n with
    | zero => exact y.2.symm
    | succ k => rfl
  isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖rightShiftLp x₁ - rightShiftLp x₂‖ = ‖x₁ - x₂‖
    rw [rightShiftLp_sub, norm_rightShiftLp]

/-- The initial coordinate of `ellTwoIsometryEquivZeroFirst x` vanishes. -/
@[simp, grind =]
theorem ellTwoIsometryEquivZeroFirst_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (ellTwoIsometryEquivZeroFirst x : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 :=
  rfl

/-- Coordinate shift formula `(ellTwoIsometryEquivZeroFirst x) (n + 1) = x n`. -/
@[simp, grind =]
theorem ellTwoIsometryEquivZeroFirst_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (ellTwoIsometryEquivZeroFirst x : lp (fun _ : ℕ ↦ ℝ) 2) (n + 1) = x n :=
  rfl

/-- Left-shift evaluation formula for `ellTwoIsometryEquivZeroFirst.symm`. -/
@[simp, grind =]
theorem ellTwoIsometryEquivZeroFirst_symm_apply (y : ellTwoZeroFirst) (n : ℕ) :
    ellTwoIsometryEquivZeroFirst.symm y n = (y : lp (fun _ : ℕ ↦ ℝ) 2) (n + 1) :=
  rfl

/-- The extended Gromov–Hausdorff distance between $\ell^2(\mathbb{N}, \mathbb{R})$ and
`ellTwoZeroFirst` vanishes because they are isometric. -/
@[simp]
theorem ghEDist_ellTwo_ellTwoZeroFirst :
    realizationEGHDist (lp (fun _ : ℕ ↦ ℝ) 2) ellTwoZeroFirst = 0 := by
  rw [realizationEGHDist_congr ellTwoIsometryEquivZeroFirst
      (IsometryEquiv.refl ellTwoZeroFirst),
    realizationEGHDist_self]

/-- The extended Gromov–Hausdorff distance between $\ell^2(\mathbb{N}, \mathbb{R})$ and
`ellTwoZeroFirst` is strictly finite. -/
theorem ghEDist_ellTwo_ellTwoZeroFirst_lt_top :
    realizationEGHDist (lp (fun _ : ℕ ↦ ℝ) 2) ellTwoZeroFirst < ⊤ := by
  rw [ghEDist_ellTwo_ellTwoZeroFirst]
  exact ENNReal.zero_lt_top

end RightShiftIsometry

section FirstAxisSeparation

/-- The first-coordinate sequence $(\varepsilon, 0, 0, \dots) \in \ell^2(\mathbb{N}, \mathbb{R})$
with value `ε` at index `0` and `0` at all positive indices. -/
noncomputable def ellTwoFirstAxis (ε : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 0 ε

/-- Equational unfolding of `ellTwoFirstAxis`. -/
theorem ellTwoFirstAxis_def (ε : ℝ) :
    ellTwoFirstAxis ε = lp.single 2 0 ε :=
  rfl

/-- Evaluation of `ellTwoFirstAxis` at index `0`. -/
@[simp, grind =]
theorem ellTwoFirstAxis_apply_zero (ε : ℝ) :
    ellTwoFirstAxis ε 0 = ε :=
  Pi.single_eq_same (M := fun _ : ℕ ↦ ℝ) 0 ε

/-- Evaluation of `ellTwoFirstAxis` at successor indices `n + 1`. -/
@[simp, grind =]
theorem ellTwoFirstAxis_apply_succ (ε : ℝ) (n : ℕ) :
    ellTwoFirstAxis ε (n + 1) = 0 :=
  Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) (Nat.succ_ne_zero n) ε

/-- Evaluation of `ellTwoFirstAxis` at any nonzero index `n ≠ 0`. -/
theorem ellTwoFirstAxis_apply_of_ne_zero (ε : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ellTwoFirstAxis ε n = 0 :=
  Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hn ε

/-- At `ε = 0`, `ellTwoFirstAxis 0` is the zero vector in
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
@[simp]
theorem ellTwoFirstAxis_zero :
    ellTwoFirstAxis 0 = 0 :=
  lp.single_zero 2 0

/-- The $\ell^2$-norm of `ellTwoFirstAxis ε` equals `|ε|`. -/
@[simp]
theorem norm_ellTwoFirstAxis (ε : ℝ) :
    ‖ellTwoFirstAxis ε‖ = |ε| := by
  rw [ellTwoFirstAxis_def, lp.norm_single zero_lt_two, Real.norm_eq_abs]

/-- The distance from `ellTwoFirstAxis ε` to `0` equals `|ε|`. -/
theorem dist_ellTwoFirstAxis_zero (ε : ℝ) :
    dist (ellTwoFirstAxis ε) 0 = |ε| := by
  rw [dist_zero_right, norm_ellTwoFirstAxis]

/-- Every element `a ∈ ellTwoZeroFirst` lies at distance at least `|ε|` from
`ellTwoFirstAxis ε`. -/
theorem abs_le_dist_ellTwoFirstAxis_of_mem_ellTwoZeroFirst {ε : ℝ}
    {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : a ∈ ellTwoZeroFirst) :
    |ε| ≤ dist (ellTwoFirstAxis ε) a := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := two_toReal_pos
  rw [dist_eq_norm, ← Real.rpow_le_rpow_iff (abs_nonneg ε) (lp.norm_nonneg' _) hp]
  have hsum := lp.sum_rpow_le_norm_rpow hp (ellTwoFirstAxis ε - a) {0}
  simpa only [Finset.sum_singleton, lp.coeFn_sub, Pi.sub_apply, ellTwoFirstAxis_apply_zero,
    mem_ellTwoZeroFirst_iff.mp ha, sub_zero, Real.norm_eq_abs] using hsum

/-- For `0 ≤ ε`, every element `a ∈ ellTwoZeroFirst` lies at distance at least `ε` from
`ellTwoFirstAxis ε`. -/
theorem dist_ellTwoFirstAxis_ge_of_mem_ellTwoZeroFirst {ε : ℝ} (hε : 0 ≤ ε)
    {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : a ∈ ellTwoZeroFirst) :
    ε ≤ dist (ellTwoFirstAxis ε) a :=
  (abs_of_nonneg hε).symm.le.trans (abs_le_dist_ellTwoFirstAxis_of_mem_ellTwoZeroFirst ha)

/-- For `0 ≤ ε`, the extended point-to-set distance from `ellTwoFirstAxis ε` to
`ellTwoZeroFirst` equals `ENNReal.ofReal ε`. -/
theorem infEDist_ellTwoFirstAxis_ellTwoZeroFirst {ε : ℝ} (hε : 0 ≤ ε) :
    infEDist (ellTwoFirstAxis ε) ellTwoZeroFirst = ENNReal.ofReal ε := by
  refine le_antisymm ?_ ?_
  · calc
      infEDist (ellTwoFirstAxis ε) ellTwoZeroFirst
        ≤ edist (ellTwoFirstAxis ε) 0 := infEDist_le_edist_of_mem zero_mem_ellTwoZeroFirst
      _ = ENNReal.ofReal (dist (ellTwoFirstAxis ε) 0) := edist_dist _ _
      _ = ENNReal.ofReal ε := by rw [dist_ellTwoFirstAxis_zero, abs_of_nonneg hε]
  · rw [le_infEDist]
    intro a ha
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_ellTwoFirstAxis_ge_of_mem_ellTwoZeroFirst hε ha)

/-- For `0 ≤ ε`, the extended point-to-set distance from `ellTwoFirstAxis ε` to
`ellTwoZeroFirst` is bounded below by `ENNReal.ofReal ε`. -/
theorem ofReal_le_infEDist_ellTwoFirstAxis_ellTwoZeroFirst {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal ε ≤ infEDist (ellTwoFirstAxis ε) ellTwoZeroFirst :=
  (infEDist_ellTwoFirstAxis_ellTwoZeroFirst hε).ge

/-- For `0 ≤ ε`, the Hausdorff extended distance between `{ellTwoFirstAxis ε}` and
`ellTwoZeroFirst` is at least `ENNReal.ofReal ε`. -/
theorem ofReal_le_hausdorffEDist_singleton_ellTwoFirstAxis {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal ε ≤ hausdorffEDist {ellTwoFirstAxis ε} ellTwoZeroFirst :=
  (ofReal_le_infEDist_ellTwoFirstAxis_ellTwoZeroFirst hε).trans
    (infEDist_le_hausdorffEDist_of_mem (mem_singleton (ellTwoFirstAxis ε)))

/-- For `0 < ε`, the Hausdorff extended distance between `{ellTwoFirstAxis ε}` and
`ellTwoZeroFirst` is at least `ENNReal.ofReal ε`. -/
theorem ofReal_le_hausdorffEDist_singleton_ellTwoFirstAxis_of_pos {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ε ≤ hausdorffEDist {ellTwoFirstAxis ε} ellTwoZeroFirst :=
  ofReal_le_hausdorffEDist_singleton_ellTwoFirstAxis hε.le

end FirstAxisSeparation

section FailureOfNetProperty

/-- The hyperplane `ellTwoZeroFirst` is not a metric net in
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem not_isNet_ellTwoZeroFirst : ¬ IsNet ellTwoZeroFirst := by
  intro hnet
  rcases isNet_iff.mp hnet with ⟨r, hr, hcov⟩
  have hmem : ellTwoFirstAxis (r + 1) ∈ thicken r ellTwoZeroFirst :=
    hcov.symm.subset (mem_univ (ellTwoFirstAxis (r + 1)))
  rcases mem_thicken.mp hmem with ⟨a, ha, hdist⟩
  have hge : r + 1 ≤ dist (ellTwoFirstAxis (r + 1)) a :=
    dist_ellTwoFirstAxis_ge_of_mem_ellTwoZeroFirst (by linarith) ha
  linarith

/-- For every `0 ≤ r`, the closed ball of radius `r` centered at `ellTwoFirstAxis (r + 1)` is
disjoint from `ellTwoZeroFirst`. -/
theorem closedBall_ellTwoFirstAxis_subset_compl {r : ℝ} (hr : 0 ≤ r) :
    closedBall (ellTwoFirstAxis (r + 1)) r ⊆ ellTwoZeroFirstᶜ := by
  intro y hy hyA
  have hle : dist (ellTwoFirstAxis (r + 1)) y ≤ r := by
    rw [dist_comm]
    exact mem_closedBall.mp hy
  have hge : r + 1 ≤ dist (ellTwoFirstAxis (r + 1)) y :=
    dist_ellTwoFirstAxis_ge_of_mem_ellTwoZeroFirst (add_nonneg hr zero_le_one) hyA
  linarith

/-- The supremum in `EReal` of radii `r : ℝ` for which some closed `r`-ball in
$\ell^2(\mathbb{N}, \mathbb{R})$ lies inside `ellTwoZeroFirstᶜ` is `⊤`. -/
theorem sSup_emptyBallRadius_ellTwoZeroFirst_eq_top :
    sSup ((fun r : ℝ ↦ (r : EReal)) ''
      {r : ℝ | ∃ x : lp (fun _ : ℕ ↦ ℝ) 2, closedBall x r ⊆ ellTwoZeroFirstᶜ}) = ⊤ := by
  set S : Set EReal := (fun r : ℝ ↦ (r : EReal)) ''
    {r : ℝ | ∃ x : lp (fun _ : ℕ ↦ ℝ) 2, closedBall x r ⊆ ellTwoZeroFirstᶜ}
  have hmem : ∀ r : ℝ, 0 ≤ r → (r : EReal) ≤ sSup S := fun r hr ↦
    le_sSup ⟨r, ⟨ellTwoFirstAxis (r + 1), closedBall_ellTwoFirstAxis_subset_compl hr⟩, rfl⟩
  rcases eq_bot_or_bot_lt (sSup S) with hbot | hbot
  · exact ((EReal.bot_lt_coe 0).not_ge (hbot ▸ hmem 0 le_rfl)).elim
  · rcases eq_top_or_lt_top (sSup S) with htop | htop
    · exact htop
    · lift sSup S to ℝ using ⟨htop.ne, hbot.ne'⟩ with c hc
      let r : ℝ := max c 0 + 1
      have hr : 0 ≤ r := by positivity
      have hle : (r : EReal) ≤ (c : EReal) := hc ▸ hmem r hr
      rw [EReal.coe_le_coe_iff] at hle
      linarith [le_max_left c 0]

/-- Infinite-dimensional counterexample in $\ell^2(\mathbb{N}, \mathbb{R})$: the closed hyperplane
`ellTwoZeroFirst` lies at finite (in fact zero) extended Gromov–Hausdorff distance from
$\ell^2(\mathbb{N}, \mathbb{R})$, yet fails to be a metric net and admits arbitrarily large closed
balls in its complement. -/
theorem ellTwo_ghEDist_lt_top_and_not_isNet :
    realizationEGHDist (lp (fun _ : ℕ ↦ ℝ) 2) ellTwoZeroFirst < ⊤ ∧
      ¬ IsNet ellTwoZeroFirst ∧
      sSup ((fun r : ℝ ↦ (r : EReal)) ''
        {r : ℝ | ∃ x : lp (fun _ : ℕ ↦ ℝ) 2, closedBall x r ⊆ ellTwoZeroFirstᶜ}) = ⊤ :=
  ⟨ghEDist_ellTwo_ellTwoZeroFirst_lt_top,
    not_isNet_ellTwoZeroFirst,
    sSup_emptyBallRadius_ellTwoZeroFirst_eq_top⟩

end FailureOfNetProperty

end Papers.arxiv_2411_13539
