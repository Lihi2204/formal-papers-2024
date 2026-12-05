module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Isaev, "A Constructive Approach to
   Complete Spaces", arXiv:2412.20835 (v1), https://arxiv.org/abs/2412.20835. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Papers.arxiv_2412_20835.DirectedLimits
public import Papers.arxiv_2412_20835.OpenSubspaces
public import Papers.arxiv_2412_20835.RealOperations
public import Papers.arxiv_2412_20835.StronglyRegular

/-!
# Reciprocal Cover Map on Nonzero Reals, Completion-Extension Limits, and Power Series

This module completes the cover-space theory of the nonzero real numbers `RealNonzero`
($\mathbb{R}_*$) and develops the completion-lifting theory of sequential limits, directed net
limits, uniformly convergent function families, everywhere-convergent real power series, and
limits at `0` for cover maps `RealNonzero → ℝ` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.20835».instIsCompleteCoverRealNonzero`: unconditional completeness of the
  open-subspace cover structure on `RealNonzero`.
- `Papers.«arxiv-2412.20835».coverRatherBelow_setOf_ne_zero_tfae`: equivalence between
  `CoverStronglyRatherBelow V {x : ℝ | x ≠ 0}`, `CoverRatherBelow V {x : ℝ | x ≠ 0}`, and
  disjointness of `V` from an open ball around `0` of positive rational (or real) radius.
- `Papers.«arxiv-2412.20835».realNonzeroSubbase`,
  `Papers.«arxiv-2412.20835».RealNonzero.cauchyCovers_eq_precoverClosure_realNonzeroSubbase`:
  explicit subbase generating the Cauchy covers of `RealNonzero`.
- `Papers.«arxiv-2412.20835».precoverSpace_induced_awayFromZero_eq`: coincidence of the subspace
  precover structures transferred from `RealNonzero` and from `ℝ` on `{x : ℝ | δ < |x|}` for
  `δ > 0`.
- `Papers.«arxiv-2412.20835».isCoverMap_realNonzero_inv`,
  `Papers.«arxiv-2412.20835».CoverEquiv.realNonzeroInv`: the reciprocal map on `RealNonzero` is
  an involutive cover equivalence.
- `Papers.«arxiv-2412.20835».natCompletionCoverEquivExtendedNat`,
  `Papers.«arxiv-2412.20835».extendedNatOfNat`,
  `Papers.«arxiv-2412.20835».isCoverCauchySeq_iff_exists_coverMap_extendedNat`: complete cover
  space structure on `ExtendedNat` ($\mathbb{N}_\infty$) and characterization of cover Cauchy
  sequences in complete cover spaces by cover-map extensions to `ExtendedNat`.
- `Papers.«arxiv-2412.20835».directedCompletionInfinity`,
  `Papers.«arxiv-2412.20835».convergesInCover_iff_exists_coverMap_completion`,
  `Papers.«arxiv-2412.20835».directedUniformLimit`,
  `Papers.«arxiv-2412.20835».isCoverMap_directedUniformLimit`: completion point at infinity for
  directed sets, net limit extensions, and uniform limit cover maps via
  `CoverCompletion (DirectedCover I) × X`.
- `Papers.«arxiv-2412.20835».isCoverMap_tsum_pow`,
  `Papers.«arxiv-2412.20835».isCoverMap_real_exp`,
  `Papers.«arxiv-2412.20835».isCoverMap_real_sin`,
  `Papers.«arxiv-2412.20835».isCoverMap_real_cos`: everywhere-convergent real power series define
  cover maps `ℝ → ℝ`, yielding cover-map proofs for `Real.exp`, `Real.sin`, and `Real.cos`.
- `Papers.«arxiv-2412.20835».IsRealNonzeroLimitAtZero`,
  `Papers.«arxiv-2412.20835».exists_isRealNonzeroLimitAtZero_iff_exists_coverMap_extension`:
  a cover map `f : RealNonzero → ℝ` has a limit at `0` if and only if it extends uniquely to a
  cover map `f̃ : ℝ → ℝ`, in which case the limit equals `f̃ 0`.

## Source correspondence

Corresponds to `cover-spaces.tex` in `arXiv:2412.20835v1`:
- Nonzero reals rather-below lemma (`\label{it:inv-srb}`, `\label{it:inv-rb}`,
  `\label{it:inv-char}`), subbase $\mathcal{B}_{\mathbb{R}_*}$, and reciprocal cover map
  $(-)^{-1} : \mathbb{R}_* \to \mathbb{R}_*$: lines 2153–2215.
- Sequential limits via $\mathbb{N}_\infty$, directed net limits via $I_\infty$, and uniformly
  convergent function families $I \times X \to Y$ via $I_\infty \times X \to Y$: lines 2496–2499,
  2512–2517, and 2560–2564.
- Power series cover maps, `exp`, `sin`, `cos`, and limits at `0` for cover maps
  $\mathbb{R}_* \to \mathbb{R}$: lines 2732–2778.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_20835

open Filter Set Topology

universe u v w

/-! ### Completeness and rather-below characterization on nonzero reals -/

/-- Unconditional completeness of the open-subspace cover space `RealNonzero` ($\mathbb{R}_*$). -/
instance instIsCompleteCoverRealNonzero : IsCompleteCover RealNonzero :=
  isCompleteCover_realNonzero inferInstance

private theorem isCauchyCover_real_ball (ε : ℝ) (hε : 0 < ε) :
    IsCauchyCover (Set.range fun x : ℝ ↦ Metric.ball x ε) :=
  PrecoverClosure.of_mem ⟨ε, hε, Refines.refl _⟩

private theorem isCauchyCover_real_rat_ball (ε : ℝ) (hε : 0 < ε) :
    IsCauchyCover (Set.range fun q : ℚ ↦ Metric.ball (q : ℝ) ε) := by
  refine (isCauchyCover_real_ball (ε / 2) (half_pos hε)).of_refines ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨q, hxq, hqx⟩ := exists_rat_btwn (by linarith : x < x + ε / 2)
  refine ⟨Metric.ball (q : ℝ) ε, mem_range_self q, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy ⊢
  constructor <;> linarith

/-- If `V` is rather below `{x : ℝ | x ≠ 0}` in `ℝ`, then `V` is disjoint from an open ball around
`0` of positive real radius. -/
theorem coverRatherBelow_setOf_ne_zero_exists_real_ball {V : Set ℝ}
    (h : CoverRatherBelow V {x : ℝ | x ≠ 0}) :
    ∃ ε : ℝ, 0 < ε ∧ V ∩ Metric.ball (0 : ℝ) ε = ∅ := by
  obtain ⟨W, hWC, hW0⟩ := (coverRatherBelow_iff.mp h).exists_isCoverNhds (0 : ℝ)
  have hdisj : ¬ SetsOverlap W V := fun hover ↦ hWC hover hW0.mem rfl
  rw [isCoverNhds_real_iff_mem_nhds, Metric.mem_nhds_iff] at hW0
  obtain ⟨ε, hε, hball⟩ := hW0
  exact ⟨ε, hε, eq_empty_iff_forall_notMem.mpr fun x ⟨hxV, hxB⟩ ↦ hdisj ⟨x, hball hxB, hxV⟩⟩

/-- If `V` is rather below `{x : ℝ | x ≠ 0}` in `ℝ`, then `V` is disjoint from an open ball around
`0` of positive rational radius. -/
theorem coverRatherBelow_setOf_ne_zero_exists_rat_ball {V : Set ℝ}
    (h : CoverRatherBelow V {x : ℝ | x ≠ 0}) :
    ∃ ε : ℚ, 0 < ε ∧ V ∩ Metric.ball (0 : ℝ) (ε : ℝ) = ∅ := by
  obtain ⟨δ, hδ, hdisj⟩ := coverRatherBelow_setOf_ne_zero_exists_real_ball h
  obtain ⟨ε, hε0, hεδ⟩ := exists_rat_btwn hδ
  exact ⟨ε, Rat.cast_pos.mp hε0,
    eq_empty_of_subset (inter_subset_inter_right V (Metric.ball_subset_ball hεδ.le)) hdisj⟩

/-- If `V` is disjoint from `Metric.ball 0 ε` for some real `ε > 0`, then `V` is strongly rather
below `{x : ℝ | x ≠ 0}` in `ℝ`, proved via refinement by open balls of radius `ε / 4`. -/
theorem coverStronglyRatherBelow_setOf_ne_zero_of_ball_disjoint {V : Set ℝ} {ε : ℝ}
    (hε : 0 < ε) (hdisj : V ∩ Metric.ball (0 : ℝ) ε = ∅) :
    CoverStronglyRatherBelow V {x : ℝ | x ≠ 0} := by
  rw [coverStronglyRatherBelow_iff]
  refine (isCauchyCover_real_ball (ε / 4) (by linarith)).of_refines ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : -ε / 2 < x ∧ x < ε / 2
  · refine ⟨Vᶜ, Or.inl rfl, fun y hy hyV ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hyB : y ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hmem : y ∈ V ∩ Metric.ball (0 : ℝ) ε := ⟨hyV, hyB⟩
    rw [hdisj] at hmem
    exact hmem
  · refine ⟨{z : ℝ | z ≠ 0}, Or.inr rfl, fun y hy hy0 ↦ ?_⟩
    rw [Metric.mem_ball, hy0, dist_zero_left, Real.norm_eq_abs, abs_lt] at hy
    exact hx ⟨by linarith, by linarith⟩

/-- On `ℝ`, `CoverStronglyRatherBelow V {x : ℝ | x ≠ 0}` is equivalent to
`CoverRatherBelow V {x : ℝ | x ≠ 0}`. -/
theorem coverStronglyRatherBelow_setOf_ne_zero_iff_coverRatherBelow {V : Set ℝ} :
    CoverStronglyRatherBelow V {x : ℝ | x ≠ 0} ↔ CoverRatherBelow V {x : ℝ | x ≠ 0} := by
  refine ⟨CoverStronglyRatherBelow.coverRatherBelow, fun h ↦ ?_⟩
  obtain ⟨ε, hε, hdisj⟩ := coverRatherBelow_setOf_ne_zero_exists_rat_ball h
  exact coverStronglyRatherBelow_setOf_ne_zero_of_ball_disjoint (Rat.cast_pos.mpr hε) hdisj

/-- On `ℝ`, `CoverRatherBelow V {x : ℝ | x ≠ 0}` holds if and only if `V` is disjoint from an open
ball around `0` of positive rational radius. -/
theorem coverRatherBelow_setOf_ne_zero_iff_exists_rat_ball {V : Set ℝ} :
    CoverRatherBelow V {x : ℝ | x ≠ 0} ↔
      ∃ ε : ℚ, 0 < ε ∧ V ∩ Metric.ball (0 : ℝ) (ε : ℝ) = ∅ :=
  ⟨coverRatherBelow_setOf_ne_zero_exists_rat_ball, fun ⟨_, hε, hdisj⟩ ↦
    (coverStronglyRatherBelow_setOf_ne_zero_of_ball_disjoint
      (Rat.cast_pos.mpr hε) hdisj).coverRatherBelow⟩

/-- On `ℝ`, `CoverRatherBelow V {x : ℝ | x ≠ 0}` holds if and only if `V` is disjoint from an open
ball around `0` of positive real radius. -/
theorem coverRatherBelow_setOf_ne_zero_iff_exists_real_ball {V : Set ℝ} :
    CoverRatherBelow V {x : ℝ | x ≠ 0} ↔
      ∃ ε : ℝ, 0 < ε ∧ V ∩ Metric.ball (0 : ℝ) ε = ∅ :=
  ⟨coverRatherBelow_setOf_ne_zero_exists_real_ball, fun ⟨_, hε, hdisj⟩ ↦
    (coverStronglyRatherBelow_setOf_ne_zero_of_ball_disjoint hε hdisj).coverRatherBelow⟩

/-- On `ℝ`, `CoverStronglyRatherBelow V {x : ℝ | x ≠ 0}` holds if and only if `V` is disjoint from
an open ball around `0` of positive rational radius. -/
theorem coverStronglyRatherBelow_setOf_ne_zero_iff_exists_rat_ball {V : Set ℝ} :
    CoverStronglyRatherBelow V {x : ℝ | x ≠ 0} ↔
      ∃ ε : ℚ, 0 < ε ∧ V ∩ Metric.ball (0 : ℝ) (ε : ℝ) = ∅ :=
  coverStronglyRatherBelow_setOf_ne_zero_iff_coverRatherBelow.trans
    coverRatherBelow_setOf_ne_zero_iff_exists_rat_ball

/-- On `ℝ`, `CoverStronglyRatherBelow V {x : ℝ | x ≠ 0}` holds if and only if `V` is disjoint from
an open ball around `0` of positive real radius. -/
theorem coverStronglyRatherBelow_setOf_ne_zero_iff_exists_real_ball {V : Set ℝ} :
    CoverStronglyRatherBelow V {x : ℝ | x ≠ 0} ↔
      ∃ ε : ℝ, 0 < ε ∧ V ∩ Metric.ball (0 : ℝ) ε = ∅ :=
  coverStronglyRatherBelow_setOf_ne_zero_iff_coverRatherBelow.trans
    coverRatherBelow_setOf_ne_zero_iff_exists_real_ball

/-- Four-way `List.TFAE` equivalence characterizing subsets `V : Set ℝ` rather below (or strongly
rather below) `{x : ℝ | x ≠ 0}` by positive rational or real isolation from `0`. -/
theorem coverRatherBelow_setOf_ne_zero_tfae (V : Set ℝ) :
    List.TFAE
      [CoverStronglyRatherBelow V {x : ℝ | x ≠ 0},
       CoverRatherBelow V {x : ℝ | x ≠ 0},
       ∃ ε : ℚ, 0 < ε ∧ V ∩ Metric.ball (0 : ℝ) (ε : ℝ) = ∅,
       ∃ ε : ℝ, 0 < ε ∧ V ∩ Metric.ball (0 : ℝ) ε = ∅] := by
  tfae_have 1 → 2 := CoverStronglyRatherBelow.coverRatherBelow
  tfae_have 2 → 3 := coverRatherBelow_setOf_ne_zero_exists_rat_ball
  tfae_have 3 → 4 := fun ⟨ε, hε, hdisj⟩ ↦ ⟨(ε : ℝ), Rat.cast_pos.mpr hε, hdisj⟩
  tfae_have 4 → 1 := fun ⟨_, hε, hdisj⟩ ↦
    coverStronglyRatherBelow_setOf_ne_zero_of_ball_disjoint hε hdisj
  tfae_finish

private theorem coverRatherBelow_compl_ball_of_disjoint {V : Set ℝ} {ε : ℝ}
    (hε : 0 < ε) (hdisj : V ∩ Metric.ball (0 : ℝ) ε = ∅) :
    CoverRatherBelow V (Metric.ball (0 : ℝ) (ε / 2))ᶜ := by
  refine CoverStronglyRatherBelow.coverRatherBelow (coverStronglyRatherBelow_iff.mpr ?_)
  refine (isCauchyCover_real_ball (ε / 8) (by linarith)).of_refines ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : |x| < 3 * ε / 4
  · refine ⟨Vᶜ, Or.inl rfl, fun y hy hyV ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hyB : y ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      calc |y| = |(y - x) + x| := by ring_nf
        _ ≤ |y - x| + |x| := abs_add_le _ _
        _ < ε / 8 + 3 * ε / 4 := add_lt_add hy hx
        _ < ε := by linarith
    have hmem : y ∈ V ∩ Metric.ball (0 : ℝ) ε := ⟨hyV, hyB⟩
    rw [hdisj] at hmem
    exact hmem
  · refine ⟨(Metric.ball (0 : ℝ) (ε / 2))ᶜ, Or.inr rfl, fun y hy hyB ↦ ?_⟩
    rw [not_lt] at hx
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hyB
    have htri : |x| ≤ |y| + |y - x| := by
      calc |x| = |y - (y - x)| := by ring_nf
        _ ≤ |y| + |y - x| := abs_sub _ _
    linarith

/-- For every `n : ℕ` and `V : Set ℝ`, `IteratedCoverRatherBelow n V {x : ℝ | x ≠ 0}` is
equivalent to `CoverRatherBelow V {x : ℝ | x ≠ 0}`. -/
theorem iteratedCoverRatherBelow_setOf_ne_zero_iff (n : ℕ) (V : Set ℝ) :
    IteratedCoverRatherBelow n V {x : ℝ | x ≠ 0} ↔ CoverRatherBelow V {x : ℝ | x ≠ 0} := by
  refine ⟨IteratedCoverRatherBelow.coverRatherBelow, ?_⟩
  rw [coverRatherBelow_setOf_ne_zero_iff_exists_real_ball]
  induction n generalizing V with
  | zero =>
    rintro ⟨ε, hε, hdisj⟩
    exact (iteratedCoverRatherBelow_zero V _).mpr
      (coverRatherBelow_setOf_ne_zero_iff_exists_real_ball.mpr ⟨ε, hε, hdisj⟩)
  | succ n ih =>
    rintro ⟨ε, hε, hdisj⟩
    exact (iteratedCoverRatherBelow_succ n V _).mpr
      ⟨(Metric.ball (0 : ℝ) (ε / 2))ᶜ, coverRatherBelow_compl_ball_of_disjoint hε hdisj,
        ih _ ⟨ε / 2, half_pos hε, compl_inter_self _⟩⟩

/-! ### Subbase generation of `RealNonzero` and away-from-zero subspaces -/

/-- Cover of `RealNonzero` by open balls of radius `ε` centered at nonzero rationals. -/
def realNonzeroRatBallCover (ε : ℝ) : Set (Set RealNonzero) :=
  {U : Set RealNonzero | ∃ x : ℚ, x ≠ 0 ∧ U = {z : RealNonzero | z.val ∈ Metric.ball (x : ℝ) ε}}

theorem realNonzeroRatBallCover_def (ε : ℝ) :
    realNonzeroRatBallCover ε = {U : Set RealNonzero |
      ∃ x : ℚ, x ≠ 0 ∧ U = {z : RealNonzero | z.val ∈ Metric.ball (x : ℝ) ε}} := by rfl

/-- Membership characterization for `realNonzeroRatBallCover`. -/
@[simp]
theorem mem_realNonzeroRatBallCover_iff {ε : ℝ} {U : Set RealNonzero} :
    U ∈ realNonzeroRatBallCover ε ↔
      ∃ x : ℚ, x ≠ 0 ∧ U = {z : RealNonzero | z.val ∈ Metric.ball (x : ℝ) ε} := by rfl

/-- Cover of `RealNonzero` by punctured-origin complements `{z : RealNonzero | |z.val| > ε}` for
all `ε > 0`. -/
def realNonzeroAwayFromZeroCover : Set (Set RealNonzero) :=
  {U : Set RealNonzero | ∃ ε : ℝ, 0 < ε ∧ U = {z : RealNonzero | |z.val| > ε}}

theorem realNonzeroAwayFromZeroCover_def :
    realNonzeroAwayFromZeroCover =
      {U : Set RealNonzero | ∃ ε : ℝ, 0 < ε ∧ U = {z : RealNonzero | |z.val| > ε}} := by rfl

/-- Membership characterization for `realNonzeroAwayFromZeroCover`. -/
@[simp]
theorem mem_realNonzeroAwayFromZeroCover_iff {U : Set RealNonzero} :
    U ∈ realNonzeroAwayFromZeroCover ↔
      ∃ ε : ℝ, 0 < ε ∧ U = {z : RealNonzero | |z.val| > ε} := by rfl

/-- Explicit subbase $\mathcal{B}_{\mathbb{R}_*}$ generating the cover space structure on
`RealNonzero`, consisting of the rational nonzero `ε`-ball covers for `ε > 0` together with the
single away-from-zero cover `{{z : RealNonzero | |z.val| > ε} | ε > 0}`. -/
def realNonzeroSubbase : Set (Set (Set RealNonzero)) :=
  {C : Set (Set RealNonzero) | ∃ ε : ℝ, 0 < ε ∧ C = realNonzeroRatBallCover ε} ∪
    {realNonzeroAwayFromZeroCover}

theorem realNonzeroSubbase_def :
    realNonzeroSubbase =
      {C : Set (Set RealNonzero) | ∃ ε : ℝ, 0 < ε ∧ C = realNonzeroRatBallCover ε} ∪
        {realNonzeroAwayFromZeroCover} := by rfl

/-- Membership characterization for `realNonzeroSubbase`. -/
@[simp]
theorem mem_realNonzeroSubbase_iff {C : Set (Set RealNonzero)} :
    C ∈ realNonzeroSubbase ↔ (∃ ε : ℝ, 0 < ε ∧ C = realNonzeroRatBallCover ε) ∨
      C = realNonzeroAwayFromZeroCover := by rfl

private theorem exists_rat_ne_zero_mem_ball (y : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℚ, q ≠ 0 ∧ |(q : ℝ) - y| < r := by
  by_cases hy : 0 ≤ y
  · obtain ⟨q, hyq, hqr⟩ := exists_rat_btwn (by linarith : y < y + r)
    exact ⟨q, ne_of_gt (Rat.cast_pos.mp (lt_of_le_of_lt hy hyq)),
      abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · push Not at hy
    obtain ⟨q, hqr, hqy⟩ := exists_rat_btwn (by linarith : y - r < y)
    exact ⟨q, ne_of_lt (Rat.cast_lt_zero.mp (lt_trans hqy hy)),
      abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Every family in `realNonzeroSubbase` is a set cover of `RealNonzero`. -/
theorem isPrecoverSubbase_realNonzeroSubbase : IsPrecoverSubbase realNonzeroSubbase := by
  rintro C (⟨ε, hε, rfl⟩ | rfl) <;> rw [isSetCover_iff] <;> intro z
  · obtain ⟨q, hq0, hqz⟩ := exists_rat_ne_zero_mem_ball z.val hε
    refine ⟨{w : RealNonzero | w.val ∈ Metric.ball (q : ℝ) ε}, ⟨q, hq0, rfl⟩, ?_⟩
    rw [mem_ofPred, Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact hqz
  · have hz : 0 < |z.val| := abs_pos.mpr z.ne_zero
    exact ⟨{w : RealNonzero | |w.val| > |z.val| / 2}, ⟨|z.val| / 2, half_pos hz, rfl⟩,
      half_lt_self hz⟩

/-- Every cover in `realNonzeroSubbase` is a Cauchy cover of `RealNonzero`. -/
theorem isCauchyCover_of_mem_realNonzeroSubbase {C : Set (Set RealNonzero)}
    (hC : C ∈ realNonzeroSubbase) : IsCauchyCover C := by
  rcases hC with ⟨ε, hε, rfl⟩ | rfl
  · have hpull : IsCauchyCover
        ((fun V : Set ℝ ↦ RealNonzero.val ⁻¹' V) ''
          Set.range fun y : ℝ ↦ Metric.ball y (ε / 2)) :=
      isCoverMap_realNonzeroVal (isCauchyCover_real_ball (ε / 2) (half_pos hε))
    refine hpull.of_refines ?_
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    obtain ⟨q, hq0, hqy⟩ := exists_rat_ne_zero_mem_ball y (half_pos hε)
    refine ⟨{z : RealNonzero | z.val ∈ Metric.ball (q : ℝ) ε}, ⟨q, hq0, rfl⟩, fun z hz ↦ ?_⟩
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hz
    rw [mem_ofPred, Metric.mem_ball, Real.dist_eq]
    calc |z.val - (q : ℝ)| = |(z.val - y) - ((q : ℝ) - y)| := by ring_nf
      _ ≤ |z.val - y| + |(q : ℝ) - y| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add hz hqy
      _ = ε := add_halves ε
  · have hiter : IsCauchyCover {V : Set RealNonzero |
        IteratedCoverRatherBelow 0 (Subtype.val '' V) {x : ℝ | x ≠ 0}} := by
      rw [← mem_cauchyCovers_iff, RealNonzero.cauchyCovers_eq]
      exact PrecoverClosure.of_mem (mem_openSubspaceSubbase_iterated {x : ℝ | x ≠ 0} 0)
    refine hiter.of_refines fun V hV ↦ ?_
    rw [mem_ofPred, iteratedCoverRatherBelow_zero,
      coverRatherBelow_setOf_ne_zero_iff_exists_real_ball] at hV
    obtain ⟨δ, hδ, hdisj⟩ := hV
    refine ⟨{z : RealNonzero | |z.val| > δ / 2}, ⟨δ / 2, half_pos hδ, rfl⟩, fun z hzV ↦ ?_⟩
    have hzB : z.val ∉ Metric.ball (0 : ℝ) δ := fun hmem ↦ by
      have hne : z.val ∈ (Subtype.val '' V) ∩ Metric.ball (0 : ℝ) δ := ⟨⟨z, hzV, rfl⟩, hmem⟩
      rw [hdisj] at hne; exact hne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt] at hzB
    change |z.val| > δ / 2; linarith

/-- The Cauchy covers of `RealNonzero` coincide with `precoverClosure realNonzeroSubbase`. -/
theorem RealNonzero.cauchyCovers_eq_precoverClosure_realNonzeroSubbase :
    PrecoverSpace.cauchyCovers (X := RealNonzero) = precoverClosure realNonzeroSubbase := by
  apply Subset.antisymm
  · rw [RealNonzero.cauchyCovers_eq]
    let pSub : PrecoverSpace RealNonzero :=
      PrecoverSpace.ofSubbase realNonzeroSubbase isPrecoverSubbase_realNonzeroSubbase
    have hval : @IsCoverMap RealNonzero ℝ pSub inferInstance Subtype.val := by
      refine @isCoverMap_of_subbase RealNonzero ℝ pSub inferInstance
        (UniformCoverStructure.ofPseudoMetricSpace ℝ).uniformCovers rfl Subtype.val ?_
      rintro D ⟨ε, hε, href⟩
      refine PrecoverClosure.of_refines
        (PrecoverClosure.of_mem (Or.inl ⟨ε / 2, half_pos hε, rfl⟩)) ?_
      rintro _ ⟨q, _, rfl⟩
      obtain ⟨V, hVD, hVsub⟩ := href (mem_range_self (q : ℝ))
      exact ⟨Subtype.val ⁻¹' V, mem_image_of_mem _ hVD,
        fun _ hz ↦ hVsub (Metric.ball_subset_ball (by linarith) hz)⟩
    refine precoverClosure_subset_cauchyCovers pSub ?_
    rintro C (⟨D, hD, rfl⟩ | ⟨n, rfl⟩)
    · exact hval hD
    · refine PrecoverClosure.of_refines (PrecoverClosure.of_mem (Or.inr rfl)) ?_
      rintro _ ⟨ε, hε, rfl⟩
      refine ⟨{z : RealNonzero | |z.val| > ε}, ?_, Subset.rfl⟩
      change IteratedCoverRatherBelow n
        (Subtype.val '' ({z : RealNonzero | |z.val| > ε} : Set {x : ℝ | x ≠ 0})) {x : ℝ | x ≠ 0}
      rw [iteratedCoverRatherBelow_setOf_ne_zero_iff,
        coverRatherBelow_setOf_ne_zero_iff_exists_real_ball]
      refine ⟨ε, hε, eq_empty_iff_forall_notMem.mpr ?_⟩
      rintro y ⟨⟨z, hz, rfl⟩, hyB⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hyB
      exact lt_asymm hz hyB
  · exact precoverClosure_subset_cauchyCovers inferInstance fun _ hC ↦
      isCauchyCover_of_mem_realNonzeroSubbase hC

/-- Canonical inclusion of the away-from-zero subset `{x : ℝ | δ < |x|}` (`δ > 0`) into
`RealNonzero`. -/
def awayFromZeroToRealNonzero {δ : ℝ} (hδ : 0 < δ) (x : {x : ℝ | δ < |x|}) : RealNonzero :=
  ⟨x.1, abs_pos.mp (lt_trans hδ x.2)⟩

theorem awayFromZeroToRealNonzero_def {δ : ℝ} (hδ : 0 < δ) :
    awayFromZeroToRealNonzero hδ =
      fun x : {x : ℝ | δ < |x|} ↦ ⟨x.1, abs_pos.mp (lt_trans hδ x.2)⟩ := by rfl

/-- Underlying real value of `awayFromZeroToRealNonzero hδ x`. -/
@[simp]
theorem val_awayFromZeroToRealNonzero {δ : ℝ} (hδ : 0 < δ) (x : {x : ℝ | δ < |x|}) :
    (awayFromZeroToRealNonzero hδ x).val = x.1 := by rfl

/-- For `δ > 0`, the inclusion `{x : ℝ | δ < |x|} → RealNonzero` is a cover map when the domain
carries the subspace cover structure transferred from `ℝ`. -/
theorem isCoverMap_awayFromZeroToRealNonzero {δ : ℝ} (hδ : 0 < δ) :
    IsCoverMap (awayFromZeroToRealNonzero hδ) := by
  refine (isCoverMap_into_openSubspace_iff isCoverOpen_setOf_ne_zero).mpr
    ⟨isCoverMap_subtypeVal, fun n ↦ ?_⟩
  refine isCauchyCover_of_univ_mem ⟨{z : RealNonzero | δ < |z.val|}, ?_, ?_⟩
  · change IteratedCoverRatherBelow n
      (Subtype.val '' ({z : RealNonzero | δ < |z.val|} : Set {x : ℝ | x ≠ 0})) {x : ℝ | x ≠ 0}
    rw [iteratedCoverRatherBelow_setOf_ne_zero_iff,
      coverRatherBelow_setOf_ne_zero_iff_exists_real_ball]
    refine ⟨δ, hδ, eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro y ⟨⟨z, hz, rfl⟩, hyB⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hyB
    exact lt_asymm hz hyB
  · ext x
    simp only [mem_univ, iff_true]
    change δ < |(awayFromZeroToRealNonzero hδ x).val|
    rw [val_awayFromZeroToRealNonzero]; exact x.2

/-- On `{x : ℝ | δ < |x|}` (`δ > 0`), the induced subspace `PrecoverSpace` transferred from
`RealNonzero` coincides with the induced subspace `PrecoverSpace` transferred from `ℝ`. -/
theorem precoverSpace_induced_awayFromZero_eq {δ : ℝ} (hδ : 0 < δ) :
    PrecoverSpace.induced (awayFromZeroToRealNonzero hδ)
        (inferInstance : PrecoverSpace RealNonzero) =
      (inferInstance : PrecoverSpace {x : ℝ | δ < |x|}) := by
  apply le_antisymm
  · exact (isCoverMap_iff_induced_le _ _).mp (isCoverMap_awayFromZeroToRealNonzero hδ)
  · change PrecoverSpace.induced (Subtype.val : {x : ℝ | δ < |x|} → ℝ) inferInstance ≤ _
    rw [← isCoverMap_iff_induced_le]
    have hcomp : (Subtype.val : {x : ℝ | δ < |x|} → ℝ) =
        RealNonzero.val ∘ awayFromZeroToRealNonzero hδ :=
      funext fun x ↦ (val_awayFromZeroToRealNonzero hδ x).symm
    rw [hcomp]
    exact @IsCoverMap.comp _ _ _
      (PrecoverSpace.induced (awayFromZeroToRealNonzero hδ) inferInstance) _ _
      RealNonzero.val (awayFromZeroToRealNonzero hδ)
      isCoverMap_realNonzeroVal (isCoverMap_induced _ _)

/-- On `{x : ℝ | δ < |x|}` (`δ > 0`), the induced subspace `CoverSpace` transferred from
`RealNonzero` coincides with the induced subspace `CoverSpace` transferred from `ℝ`. -/
theorem coverSpace_induced_awayFromZero_eq {δ : ℝ} (hδ : 0 < δ) :
    CoverSpace.induced (awayFromZeroToRealNonzero hδ) (inferInstance : CoverSpace RealNonzero) =
      (inferInstance : CoverSpace {x : ℝ | δ < |x|}) := by
  ext C
  have h := congrArg (fun p : PrecoverSpace {x : ℝ | δ < |x|} ↦ p.cauchyCovers)
    (precoverSpace_induced_awayFromZero_eq hδ)
  rw [← CoverSpace.induced_toPrecoverSpace] at h
  exact Set.ext_iff.mp h C

/-- For `δ > 0`, `awayFromZeroToRealNonzero hδ` is a cover embedding from `{x : ℝ | δ < |x|}`
into `RealNonzero`. -/
theorem isCoverEmbedding_awayFromZeroToRealNonzero {δ : ℝ} (hδ : 0 < δ) :
    IsCoverEmbedding (awayFromZeroToRealNonzero hδ) :=
  isCoverEmbedding_iff_eq_induced.mpr (precoverSpace_induced_awayFromZero_eq hδ).symm

/-! ### The reciprocal function on `RealNonzero` is a cover map -/

/-- The reciprocal function `Inv.inv : RealNonzero → RealNonzero` is a cover map. -/
theorem isCoverMap_realNonzero_inv : IsCoverMap (Inv.inv : RealNonzero → RealNonzero) := by
  refine isCoverMap_of_subbase
    RealNonzero.cauchyCovers_eq_precoverClosure_realNonzeroSubbase ?_
  rintro D (⟨ε, hε, rfl⟩ | rfl)
  · have hC₁ : IsCauchyCover realNonzeroAwayFromZeroCover :=
      isCauchyCover_of_mem_realNonzeroSubbase (Or.inr rfl)
    let E : Set RealNonzero → Set (Set RealNonzero) := fun U ↦
      {W : Set RealNonzero | ∃ δ : ℝ, 0 < δ ∧ U = {z : RealNonzero | |z.val| > δ} ∧
        W ∈ realNonzeroRatBallCover (ε * δ ^ 2 / (1 + ε * δ))}
    have hE : ∀ U ∈ realNonzeroAwayFromZeroCover, IsCauchyCover (E U) := by
      rintro _ ⟨δ, hδ, rfl⟩
      have hr : 0 < ε * δ ^ 2 / (1 + ε * δ) := by positivity
      exact (isCauchyCover_of_mem_realNonzeroSubbase (Or.inl ⟨_, hr, rfl⟩)).mono
        fun W hW ↦ ⟨δ, hδ, rfl, hW⟩
    refine (hC₁.inter_dep hE).of_refines ?_
    rintro _ ⟨U, _, W, ⟨δ, hδ, rfl, x, hx0, rfl⟩, rfl⟩
    refine ⟨Inv.inv ⁻¹' {z : RealNonzero | z.val ∈ Metric.ball ((x⁻¹ : ℚ) : ℝ) ε},
      mem_image_of_mem _ ⟨x⁻¹, inv_ne_zero hx0, rfl⟩, ?_⟩
    rintro z ⟨hzδ, hzx⟩
    change |z.val| > δ at hzδ
    rw [mem_ofPred, Metric.mem_ball, Real.dist_eq] at hzx
    rw [mem_preimage, mem_ofPred, RealNonzero.val_inv, Rat.cast_inv, Metric.mem_ball,
      Real.dist_eq]
    have hx_ne : (x : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hx0
    have hden_pos : 0 < 1 + ε * δ := by positivity
    have hx_lb : δ / (1 + ε * δ) < |(x : ℝ)| := by
      have h := abs_sub_abs_le_abs_sub z.val (x : ℝ)
      have hcalc : δ - ε * δ ^ 2 / (1 + ε * δ) = δ / (1 + ε * δ) := by field_simp; ring
      linarith
    have hx_pos : 0 < |(x : ℝ)| := lt_trans (by positivity) hx_lb
    have hz_pos : 0 < |z.val| := lt_trans hδ hzδ
    have hprod_lb : δ ^ 2 / (1 + ε * δ) < |z.val| * |(x : ℝ)| := by
      calc δ ^ 2 / (1 + ε * δ) = δ * (δ / (1 + ε * δ)) := by ring
        _ < |z.val| * |(x : ℝ)| := mul_lt_mul'' hzδ hx_lb hδ.le (by positivity)
    rw [inv_sub_inv z.ne_zero hx_ne, abs_div, abs_sub_comm, abs_mul,
      div_lt_iff₀ (mul_pos hz_pos hx_pos)]
    calc |z.val - (x : ℝ)| < ε * δ ^ 2 / (1 + ε * δ) := hzx
      _ = ε * (δ ^ 2 / (1 + ε * δ)) := by ring
      _ < ε * (|z.val| * |(x : ℝ)|) := mul_lt_mul_of_pos_left hprod_lb hε
  · have hpull : IsCauchyCover
        ((fun V : Set ℝ ↦ RealNonzero.val ⁻¹' V) '' Set.range fun y : ℝ ↦ Metric.ball y 1) :=
      isCoverMap_realNonzeroVal (isCauchyCover_real_ball 1 zero_lt_one)
    refine hpull.of_refines ?_
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    have hy_pos : 0 < |y| + 1 := by positivity
    refine ⟨Inv.inv ⁻¹' {z : RealNonzero | |z.val| > (|y| + 1)⁻¹},
      mem_image_of_mem _ ⟨(|y| + 1)⁻¹, inv_pos.mpr hy_pos, rfl⟩, fun z hz ↦ ?_⟩
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hz
    rw [mem_preimage, mem_ofPred, RealNonzero.val_inv, abs_inv]
    have hz_ub : |z.val| < |y| + 1 := by
      calc |z.val| = |(z.val - y) + y| := by ring_nf
        _ ≤ |z.val - y| + |y| := abs_add_le _ _
        _ < |y| + 1 := by linarith
    exact inv_strictAnti₀ (abs_pos.mpr z.ne_zero) hz_ub

/-- The real-valued reciprocal map `x ↦ (x.val)⁻¹ : RealNonzero → ℝ` is a cover map. -/
theorem isCoverMap_realNonzero_inv_val : IsCoverMap (fun x : RealNonzero ↦ (x.val)⁻¹) :=
  isCoverMap_realNonzeroVal.comp isCoverMap_realNonzero_inv

/-- Involutive cover-space equivalence `RealNonzero ≃ RealNonzero` given by reciprocal. -/
noncomputable def CoverEquiv.realNonzeroInv : CoverEquiv RealNonzero RealNonzero where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  isCoverMap_toFun := isCoverMap_realNonzero_inv
  isCoverMap_invFun := isCoverMap_realNonzero_inv

/-- Evaluation of `CoverEquiv.realNonzeroInv`. -/
@[simp]
theorem CoverEquiv.realNonzeroInv_apply (x : RealNonzero) :
    CoverEquiv.realNonzeroInv x = x⁻¹ := by rfl

/-- Symmetry of `CoverEquiv.realNonzeroInv`. -/
@[simp]
theorem CoverEquiv.realNonzeroInv_symm :
    CoverEquiv.realNonzeroInv.symm = CoverEquiv.realNonzeroInv := by rfl

/-! ### Sequential limits via the extended naturals $\mathbb{N}_\infty$ -/

private theorem isCompleteCover_of_coverEquiv {X : Type u} {Y : Type v}
    [CoverSpace X] [IsCompleteCover X] [CoverSpace Y] [IsSeparatedCover Y]
    (e : CoverEquiv X Y) : IsCompleteCover Y where
  exists_cauchyFilterEquiv_coverNhdsFilter F hF := by
    have hmap : IsCauchyFilter (Filter.map e.symm F) := e.isCoverMap_invFun.isCauchyMap hF
    refine ⟨e (cauchyFilterLim hmap), ?_⟩
    have heq := e.isCoverMap_toFun.isCauchyMap.cauchyFilterEquiv hmap
      (cauchyFilterEquiv_cauchyFilterLim hmap)
    have hcomp : Filter.map e.toFun (Filter.map e.symm F) = F := by
      rw [Filter.map_map, show e.toFun ∘ (e.symm : Y → X) = id from funext e.apply_symm_apply,
        Filter.map_id]
    rw [hcomp] at heq
    refine CauchyFilterEquiv.trans heq
      (e.isCoverMap_toFun.isCauchyMap (isCauchyFilter_coverNhdsFilter _)).isProperFilter ?_
    refine cauchyFilterEquiv_of_sets_subset_right
      (isCauchyFilter_coverNhdsFilter (e (cauchyFilterLim hmap))) fun U hU ↦ ?_
    exact Filter.mem_map.mpr
      (mem_coverNhdsFilter_iff.mpr (e.isCoverMap_toFun.isCoverNhds_preimage hU))

/-- Canonical map identifying `ExtendedNat` with `CoverCompletion NatCofinalCover` via
`regularCauchyFilterNatEquivExtendedNat`. -/
noncomputable def ExtendedNat.toCoverCompletion (x : ExtendedNat) :
    CoverCompletion NatCofinalCover :=
  CoverCompletion.ofRegularCauchyFilter NatCofinalCover
    (regularCauchyFilterNatEquivExtendedNat.symm x)

theorem ExtendedNat.toCoverCompletion_def :
    ExtendedNat.toCoverCompletion = fun x : ExtendedNat ↦
      CoverCompletion.ofRegularCauchyFilter NatCofinalCover
        (regularCauchyFilterNatEquivExtendedNat.symm x) := by rfl

/-- Underlying filter of `ExtendedNat.toCoverCompletion x` equals `x.toNatFilter`. -/
@[simp]
theorem ExtendedNat.toFilter_toCoverCompletion (x : ExtendedNat) :
    (ExtendedNat.toCoverCompletion x).toFilter = x.toNatFilter := by
  rw [ExtendedNat.toCoverCompletion_def]
  exact toFilter_regularCauchyFilterNatEquivExtendedNat_symm x

/-- Canonical cover space structure on `ExtendedNat` ($\mathbb{N}_\infty$), induced from
`CoverCompletion NatCofinalCover` along `ExtendedNat.toCoverCompletion`. -/
noncomputable instance instCoverSpaceExtendedNat : CoverSpace ExtendedNat :=
  CoverSpace.induced ExtendedNat.toCoverCompletion inferInstance

/-- Canonical cover-space equivalence `CoverCompletion NatCofinalCover ≃ ExtendedNat`. -/
noncomputable def natCompletionCoverEquivExtendedNat :
    CoverEquiv (CoverCompletion NatCofinalCover) ExtendedNat where
  toEquiv := (CoverCompletion.ofRegularCauchyFilter NatCofinalCover).symm.trans
    regularCauchyFilterNatEquivExtendedNat
  isCoverMap_toFun := by
    rw [CoverSpace.induced_toPrecoverSpace, isCoverMap_into_induced_iff]
    have hcomp : ExtendedNat.toCoverCompletion ∘
        ((CoverCompletion.ofRegularCauchyFilter NatCofinalCover).symm.trans
          regularCauchyFilterNatEquivExtendedNat).toFun = id := by
      funext F
      change CoverCompletion.ofRegularCauchyFilter NatCofinalCover
          (regularCauchyFilterNatEquivExtendedNat.symm
            (regularCauchyFilterNatEquivExtendedNat
              ((CoverCompletion.ofRegularCauchyFilter NatCofinalCover).symm F))) = F
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [hcomp]; exact isCoverMap_id _
  isCoverMap_invFun := by
    rw [CoverSpace.induced_toPrecoverSpace]; exact isCoverMap_induced _ _

/-- Inverse of `natCompletionCoverEquivExtendedNat` is `ExtendedNat.toCoverCompletion`. -/
@[simp]
theorem natCompletionCoverEquivExtendedNat_symm_apply (x : ExtendedNat) :
    natCompletionCoverEquivExtendedNat.symm x = ExtendedNat.toCoverCompletion x := by rfl

/-- `ExtendedNat` is a separated cover space. -/
instance instIsSeparatedCoverExtendedNat : IsSeparatedCover ExtendedNat :=
  isSeparatedCover_of_injective_isCauchyMap
    natCompletionCoverEquivExtendedNat.symm.injective
    natCompletionCoverEquivExtendedNat.isCoverMap_invFun.isCauchyMap

/-- `ExtendedNat` is a complete cover space. -/
instance instIsCompleteCoverExtendedNat : IsCompleteCover ExtendedNat :=
  isCompleteCover_of_coverEquiv natCompletionCoverEquivExtendedNat

/-- Canonical inclusion `NatCofinalCover → ExtendedNat` sending `n` to `ExtendedNat.ofNat`. -/
def extendedNatOfNat (n : NatCofinalCover) : ExtendedNat :=
  ExtendedNat.ofNat (NatCofinalCover.of.symm n)

theorem extendedNatOfNat_def :
    extendedNatOfNat =
      fun n : NatCofinalCover ↦ ExtendedNat.ofNat (NatCofinalCover.of.symm n) := by rfl

/-- Pointwise evaluation of `extendedNatOfNat`. -/
@[simp]
theorem extendedNatOfNat_apply (n : NatCofinalCover) :
    extendedNatOfNat n = ExtendedNat.ofNat (NatCofinalCover.of.symm n) := by rfl

/-- `extendedNatOfNat` maps `NatCofinalCover.of k` to `ExtendedNat.ofNat k`. -/
theorem extendedNatOfNat_of (k : ℕ) :
    extendedNatOfNat (NatCofinalCover.of k) = ExtendedNat.ofNat k := by
  simp [extendedNatOfNat_def]

/-- Point at infinity in `ExtendedNat` (the all-zero binary sequence). -/
abbrev ExtendedNat.infinity : ExtendedNat := ExtendedNat.infty

/-- `natCompletionCoverEquivExtendedNat` maps `completionUnit n` to `extendedNatOfNat n`. -/
@[simp]
theorem natCompletionCoverEquivExtendedNat_completionUnit (n : NatCofinalCover) :
    natCompletionCoverEquivExtendedNat (completionUnit n) = extendedNatOfNat n := by
  obtain ⟨k, rfl⟩ := NatCofinalCover.of.surjective n
  change regularCauchyFilterNatEquivExtendedNat
      ((CoverCompletion.ofRegularCauchyFilter NatCofinalCover).symm
        (completionUnit (NatCofinalCover.of k))) = extendedNatOfNat (NatCofinalCover.of k)
  rw [extendedNatOfNat_of, completionUnit_def]
  exact regularCauchyFilterNatEquivExtendedNat_ofPoint k

/-- `ExtendedNat.toCoverCompletion` maps `extendedNatOfNat n` to `completionUnit n`. -/
theorem ExtendedNat.toCoverCompletion_extendedNatOfNat (n : NatCofinalCover) :
    ExtendedNat.toCoverCompletion (extendedNatOfNat n) = completionUnit n := by
  rw [← natCompletionCoverEquivExtendedNat_completionUnit,
     ← natCompletionCoverEquivExtendedNat_symm_apply, CoverEquiv.symm_apply_apply]

/-- `extendedNatOfNat : NatCofinalCover → ExtendedNat` is a cover map. -/
theorem isCoverMap_extendedNatOfNat : IsCoverMap extendedNatOfNat := by
  have hcomp : extendedNatOfNat = natCompletionCoverEquivExtendedNat ∘ completionUnit :=
    funext fun n ↦ (natCompletionCoverEquivExtendedNat_completionUnit n).symm
  rw [hcomp]
  exact natCompletionCoverEquivExtendedNat.isCoverMap_toFun.comp isCoverMap_completionUnit

/-- `extendedNatOfNat : NatCofinalCover → ExtendedNat` is a cover embedding. -/
theorem isCoverEmbedding_extendedNatOfNat : IsCoverEmbedding extendedNatOfNat := by
  have hcomp : extendedNatOfNat = natCompletionCoverEquivExtendedNat ∘ completionUnit :=
    funext fun n ↦ (natCompletionCoverEquivExtendedNat_completionUnit n).symm
  rw [hcomp]
  refine ⟨natCompletionCoverEquivExtendedNat.isCoverMap_toFun.comp isCoverMap_completionUnit,
    fun C hC ↦ ?_⟩
  refine (natCompletionCoverEquivExtendedNat.isCoverMap_invFun
    (isCoverEmbedding_completionUnit.isCauchyCover_induced hC)).of_refines ?_
  rintro _ ⟨V, ⟨U, hUC, hVU⟩, rfl⟩
  refine ⟨natCompletionCoverEquivExtendedNat.symm ⁻¹' V, ⟨U, hUC, fun n hn ↦ ?_⟩, Subset.rfl⟩
  rw [mem_preimage, Function.comp_apply, mem_preimage, CoverEquiv.symm_apply_apply] at hn
  exact hVU hn

/-- `extendedNatOfNat : NatCofinalCover → ExtendedNat` has cover-dense range. -/
theorem isCoverDenseRange_extendedNatOfNat : IsCoverDenseRange extendedNatOfNat := by
  intro x V hV
  have hV₀ : IsCoverNhds (natCompletionCoverEquivExtendedNat (ExtendedNat.toCoverCompletion x))
      V := by
    rwa [← natCompletionCoverEquivExtendedNat_symm_apply,
      natCompletionCoverEquivExtendedNat.apply_symm_apply]
  have hV' := natCompletionCoverEquivExtendedNat.isCoverMap_toFun.isCoverNhds_preimage hV₀
  obtain ⟨y, hyV, n, rfl⟩ := isCoverDenseRange_completionUnit (ExtendedNat.toCoverCompletion x)
    (natCompletionCoverEquivExtendedNat ⁻¹' V) hV'
  exact ⟨extendedNatOfNat n,
    by simpa [natCompletionCoverEquivExtendedNat_completionUnit] using hyV, n, rfl⟩

/-- `extendedNatOfNat : NatCofinalCover → ExtendedNat` is a dense cover embedding. -/
theorem isDenseCoverEmbedding_extendedNatOfNat : IsDenseCoverEmbedding extendedNatOfNat :=
  ⟨isCoverEmbedding_extendedNatOfNat, isCoverDenseRange_extendedNatOfNat⟩

/-- Limits of nets over a directed set into a separated cover space are unique. -/
theorem IsCoverNetLimit.unique {I : Type u} [Preorder I] [IsDirectedOrder I]
    {X : Type v} [CoverSpace X] [IsSeparatedCover X] {f : I → X} {x y : X}
    (hx : IsCoverNetLimit f x) (hy : IsCoverNetLimit f y) : x = y := by
  refine isSeparatedCover_iff_forall_isCoverNhds_setsOverlap.mp inferInstance x y
    fun U V hU hV ↦ ?_
  obtain ⟨N₁, hN₁⟩ := isCoverNetLimit_iff.mp hx U hU
  obtain ⟨N₂, hN₂⟩ := isCoverNetLimit_iff.mp hy V hV
  obtain ⟨N, h₁, h₂⟩ := directed_of (· ≤ ·) N₁ N₂
  exact ⟨f N, hN₁ h₁, hN₂ h₂⟩

/-- Any cover map `g : ExtendedNat → X` restricts along `ExtendedNat.ofNat` to a cover Cauchy
sequence whose sequential limit in `X` is `g ExtendedNat.infinity`. -/
theorem isCoverNetLimit_of_coverMap_extendedNat {X : Type u} [CoverSpace X]
    {f : ℕ → X} {g : ExtendedNat → X} (hg : IsCoverMap g)
    (hext : ∀ n : ℕ, g (ExtendedNat.ofNat n) = f n) :
    IsCoverNetLimit f (g ExtendedNat.infinity) := by
  rw [isCoverNetLimit_iff]
  intro U hU
  have hU₀ : IsCoverNhds (g (natCompletionCoverEquivExtendedNat
      (ExtendedNat.toCoverCompletion ExtendedNat.infinity))) U := by
    rwa [← natCompletionCoverEquivExtendedNat_symm_apply,
      natCompletionCoverEquivExtendedNat.apply_symm_apply]
  have hnhds : IsCoverNhds (ExtendedNat.toCoverCompletion ExtendedNat.infinity)
      (natCompletionCoverEquivExtendedNat ⁻¹' (g ⁻¹' U)) :=
    natCompletionCoverEquivExtendedNat.isCoverMap_toFun.isCoverNhds_preimage
      (hg.isCoverNhds_preimage hU₀)
  have hmem := preimage_completionUnit_mem_of_isCoverNhds hnhds
  rw [← CoverCompletion.mem_toFilter_iff, ExtendedNat.toFilter_toCoverCompletion,
    ExtendedNat.toNatFilter_infty, Filter.mem_map, Filter.mem_atTop_sets] at hmem
  obtain ⟨N, hN⟩ := hmem
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmemN := hN n hn
  simp only [mem_preimage, natCompletionCoverEquivExtendedNat_completionUnit,
    extendedNatOfNat_of, hext] at hmemN
  exact hmemN

/-- If `f : ℕ → X` extends to a cover map `ExtendedNat → X`, then `f` is a cover Cauchy
sequence. -/
theorem isCoverCauchySeq_of_extends_extendedNat {X : Type u} [PrecoverSpace X]
    {f : ℕ → X} {g : ExtendedNat → X} (hg : IsCoverMap g)
    (hext : ∀ n : ℕ, g (ExtendedNat.ofNat n) = f n) : IsCoverCauchySeq f := by
  rw [isCoverCauchySeq_iff_isCoverMap]
  have hcomp : f ∘ NatCofinalCover.of.symm = g ∘ extendedNatOfNat := by
    ext n; simp [extendedNatOfNat_def, hext]
  rw [hcomp]; exact hg.comp isCoverMap_extendedNatOfNat

section CompleteSequentialLimits

variable {X : Type u} [CoverSpace X] [IsCompleteCover X] {f : ℕ → X}

/-- In a complete cover space `X`, every cover Cauchy sequence `f : ℕ → X` extends uniquely to a
cover map `ExtendedNat → X` along `ExtendedNat.ofNat`. -/
theorem existsUnique_coverMap_extendedNat_of_isCoverCauchySeq (hf : IsCoverCauchySeq f) :
    ∃! g : ExtendedNat → X, IsCoverMap g ∧ ∀ n : ℕ, g (ExtendedNat.ofNat n) = f n := by
  obtain ⟨g, ⟨hg, hgf⟩, huniq⟩ :=
    existsUnique_coverMap_comp_eq isDenseCoverEmbedding_extendedNatOfNat
      (isCoverCauchySeq_iff_isCoverMap.mp hf)
  refine ⟨g, ⟨hg, fun n ↦ ?_⟩, fun g' ⟨hg', hg'f⟩ ↦ huniq g' ⟨hg', ?_⟩⟩
  · simpa [extendedNatOfNat_of] using congrFun hgf (NatCofinalCover.of n)
  · ext n; obtain ⟨k, rfl⟩ := NatCofinalCover.of.surjective n
    simpa [extendedNatOfNat_of] using hg'f k

/-- In a complete cover space `X`, a sequence `f : ℕ → X` is a cover Cauchy sequence iff `f`
extends to a cover map `ExtendedNat → X` along `extendedNatOfNat`. -/
theorem isCoverCauchySeq_iff_exists_coverMap_extendedNat :
    IsCoverCauchySeq f ↔
      ∃ g : ExtendedNat → X, IsCoverMap g ∧
        ∀ n : NatCofinalCover, g (extendedNatOfNat n) = f (NatCofinalCover.of.symm n) := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg, hgf⟩ ↦ ?_⟩
  · obtain ⟨g, ⟨hg, hgf⟩, -⟩ := existsUnique_coverMap_extendedNat_of_isCoverCauchySeq hf
    exact ⟨g, hg, fun n ↦ by simp [extendedNatOfNat_def, hgf]⟩
  · exact isCoverCauchySeq_of_extends_extendedNat hg fun k ↦ by
      simpa [extendedNatOfNat_of] using hgf (NatCofinalCover.of k)

/-- Indexed form of `isCoverCauchySeq_iff_exists_coverMap_extendedNat` via `ExtendedNat.ofNat`. -/
theorem isCoverCauchySeq_iff_exists_coverMap_ofNat :
    IsCoverCauchySeq f ↔
      ∃ g : ExtendedNat → X, IsCoverMap g ∧ ∀ n : ℕ, g (ExtendedNat.ofNat n) = f n := by
  rw [isCoverCauchySeq_iff_exists_coverMap_extendedNat]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦
    ⟨fun h k ↦ by simpa [extendedNatOfNat_of] using h (NatCofinalCover.of k),
     fun h n ↦ by simp [extendedNatOfNat_def, h]⟩

/-- Unique cover-map extension `ExtendedNat → X` of a cover Cauchy sequence `f : ℕ → X` in a
complete cover space `X`. -/
noncomputable def IsCoverCauchySeq.extendExtendedNat (hf : IsCoverCauchySeq f) :
    ExtendedNat → X :=
  denseLift isDenseCoverEmbedding_extendedNatOfNat
    (isCoverCauchySeq_iff_isCoverMap.mp hf).isCauchyMap

/-- `hf.extendExtendedNat` is a cover map. -/
theorem IsCoverCauchySeq.isCoverMap_extendExtendedNat (hf : IsCoverCauchySeq f) :
    IsCoverMap hf.extendExtendedNat :=
  (isCoverCauchySeq_iff_isCoverMap.mp hf).denseLift isDenseCoverEmbedding_extendedNatOfNat

/-- `hf.extendExtendedNat` agrees with `f` on `ExtendedNat.ofNat n`. -/
@[simp]
theorem IsCoverCauchySeq.extendExtendedNat_ofNat (hf : IsCoverCauchySeq f) (n : ℕ) :
    hf.extendExtendedNat (ExtendedNat.ofNat n) = f n := by
  have h := denseLift_comp_apply isDenseCoverEmbedding_extendedNatOfNat
    (isCoverCauchySeq_iff_isCoverMap.mp hf).isCauchyMap (NatCofinalCover.of n)
  simpa [IsCoverCauchySeq.extendExtendedNat, extendedNatOfNat_of] using h

/-- `hf.extendExtendedNat` agrees with `f ∘ NatCofinalCover.of.symm` on `extendedNatOfNat n`. -/
theorem IsCoverCauchySeq.extendExtendedNat_extendedNatOfNat (hf : IsCoverCauchySeq f)
    (n : NatCofinalCover) :
    hf.extendExtendedNat (extendedNatOfNat n) = f (NatCofinalCover.of.symm n) :=
  denseLift_comp_apply isDenseCoverEmbedding_extendedNatOfNat
    (isCoverCauchySeq_iff_isCoverMap.mp hf).isCauchyMap n

/-- For a cover Cauchy sequence `f : ℕ → X` in a complete cover space `X`, the value
`hf.extendExtendedNat ExtendedNat.infinity` is the sequential limit of `f`. -/
theorem IsCoverCauchySeq.isCoverNetLimit_extendExtendedNat_infinity (hf : IsCoverCauchySeq f) :
    IsCoverNetLimit f (hf.extendExtendedNat ExtendedNat.infinity) :=
  isCoverNetLimit_of_coverMap_extendedNat hf.isCoverMap_extendExtendedNat
    hf.extendExtendedNat_ofNat

/-- Every cover Cauchy sequence in a complete cover space has a unique sequential limit. -/
theorem IsCoverCauchySeq.existsUnique_isCoverNetLimit (hf : IsCoverCauchySeq f) :
    ∃! x : X, IsCoverNetLimit f x :=
  ⟨hf.extendExtendedNat ExtendedNat.infinity, hf.isCoverNetLimit_extendExtendedNat_infinity,
    fun _ hy ↦ hy.unique hf.isCoverNetLimit_extendExtendedNat_infinity⟩

end CompleteSequentialLimits

/-! ### Directed net limits via `CoverCompletion (DirectedCover I)` -/

/-- Bundled cofinal Cauchy filter `{U | ∃ N : I, DirectedCover.of '' Set.Ici N ⊆ U}` on
`DirectedCover I`. -/
def directedAtTopCauchyFilter (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I] :
    CauchyFilter (DirectedCover I) :=
  ⟨Filter.map DirectedCover.of Filter.atTop, by
    have hmap : Filter.map DirectedCover.of (Filter.atTop : Filter I) =
        (Filter.atTop : Filter (DirectedCover I)) := by
      ext U; simp only [Filter.mem_map, Filter.mem_atTop_sets]
      exact ⟨fun ⟨N, hN⟩ ↦ ⟨DirectedCover.of N, fun n hn ↦ hN (DirectedCover.of.symm n) hn⟩,
        fun ⟨N, hN⟩ ↦ ⟨DirectedCover.of.symm N, fun n hn ↦ hN (DirectedCover.of n) hn⟩⟩
    rw [hmap]; exact DirectedCover.isCauchyFilter_atTop I⟩

/-- Canonical cofinal point at infinity $\infty \in I_\infty$ in
`CoverCompletion (DirectedCover I)`, obtained by regularizing `directedAtTopCauchyFilter I`. -/
noncomputable def directedCompletionInfinity (I : Type u) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] : CoverCompletion (DirectedCover I) :=
  CoverCompletion.ofRegularCauchyFilter (DirectedCover I)
    (directedAtTopCauchyFilter I).regularize

theorem directedCompletionInfinity_def (I : Type u) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] :
    directedCompletionInfinity I =
      CoverCompletion.ofRegularCauchyFilter (DirectedCover I)
        (directedAtTopCauchyFilter I).regularize := by rfl

/-- Underlying filter of `directedCompletionInfinity I`. -/
theorem toFilter_directedCompletionInfinity (I : Type u) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] :
    (directedCompletionInfinity I).toFilter =
      regularizeCauchyFilter (directedAtTopCauchyFilter I).toFilter :=
  CauchyFilter.toFilter_regularize (directedAtTopCauchyFilter I)

section DirectedNetLimits

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]

/-- Membership characterization for `directedAtTopCauchyFilter I`. -/
@[simp]
theorem mem_directedAtTopCauchyFilter_iff {U : Set (DirectedCover I)} :
    U ∈ directedAtTopCauchyFilter I ↔ ∃ N : I, DirectedCover.of '' Set.Ici N ⊆ U := by
  change U ∈ Filter.map DirectedCover.of Filter.atTop ↔ _
  rw [Filter.mem_map, Filter.mem_atTop_sets]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, by rintro _ ⟨i, hi, rfl⟩; exact hN i hi⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun i hi ↦ hN ⟨i, hi, rfl⟩⟩⟩

/-- Every set in `directedCompletionInfinity I` contains `DirectedCover.of '' Set.Ici N` for some
`N : I`. -/
theorem exists_Ici_subset_of_mem_directedCompletionInfinity {U : Set (DirectedCover I)}
    (hU : U ∈ directedCompletionInfinity I) :
    ∃ N : I, DirectedCover.of '' Set.Ici N ⊆ U := by
  rw [← CoverCompletion.mem_toFilter_iff, toFilter_directedCompletionInfinity] at hU
  exact mem_directedAtTopCauchyFilter_iff.mp
    (regularizeCauchyFilter_sets_subset (directedAtTopCauchyFilter I).isCauchyFilter hU)

/-- If `g : CoverCompletion (DirectedCover I) → X` is a cover map extending `f : I → X` along
`completionUnit ∘ DirectedCover.of`, then `g (directedCompletionInfinity I)` is a cover net limit
of `f`. -/
theorem isCoverNetLimit_of_coverMap_directedCompletion {X : Type v} [CoverSpace X] {f : I → X}
    {g : CoverCompletion (DirectedCover I) → X} (hg : IsCoverMap g)
    (hext : ∀ i : I, g (completionUnit (DirectedCover.of i)) = f i) :
    IsCoverNetLimit f (g (directedCompletionInfinity I)) := by
  rw [isCoverNetLimit_iff]
  intro U hU
  obtain ⟨N, hN⟩ := exists_Ici_subset_of_mem_directedCompletionInfinity
    (preimage_completionUnit_mem_of_isCoverNhds (hg.isCoverNhds_preimage hU))
  exact ⟨N, fun i hi ↦ by
    simpa [mem_preimage, hext] using hN (mem_image_of_mem DirectedCover.of hi)⟩

/-- If `f : I → X` extends to a cover map `CoverCompletion (DirectedCover I) → X`, then `f`
converges in the cover-space sense. -/
theorem convergesInCover_of_extends_completion {X : Type v} [CoverSpace X] {f : I → X}
    {g : CoverCompletion (DirectedCover I) → X} (hg : IsCoverMap g)
    (hext : ∀ i : I, g (completionUnit (DirectedCover.of i)) = f i) :
    ConvergesInCover f :=
  (isCoverNetLimit_of_coverMap_directedCompletion hg hext).convergesInCover

section CompleteDirectedNetLimits

variable {X : Type v} [CoverSpace X] [IsCompleteCover X] {f : I → X}

/-- In a complete cover space `X`, every convergent net `f : I → X` extends uniquely to a cover
map `CoverCompletion (DirectedCover I) → X` along `completionUnit ∘ DirectedCover.of`. -/
theorem existsUnique_coverMap_completion_of_convergesInCover (hf : ConvergesInCover f) :
    ∃! g : CoverCompletion (DirectedCover I) → X,
      IsCoverMap g ∧ ∀ i : I, g (completionUnit (DirectedCover.of i)) = f i := by
  have hmap : IsCoverMap (f ∘ DirectedCover.of.symm) := by
    rw [convergesInCover_def] at hf; exact hf
  obtain ⟨g, ⟨hg, hgf⟩, huniq⟩ :=
    existsUnique_coverMap_comp_eq isDenseCoverEmbedding_completionUnit hmap
  refine ⟨g, ⟨hg, fun i ↦ by simpa using congrFun hgf (DirectedCover.of i)⟩,
    fun g' ⟨hg', hg'f⟩ ↦ huniq g' ⟨hg', ?_⟩⟩
  ext j; obtain ⟨i, rfl⟩ := DirectedCover.of.surjective j; simpa using hg'f i

/-- In a complete cover space `X`, a net `f : I → X` satisfies `ConvergesInCover f` iff `f`
extends to a cover map `CoverCompletion (DirectedCover I) → X` along
`completionUnit ∘ DirectedCover.of`. -/
theorem convergesInCover_iff_exists_coverMap_completion :
    ConvergesInCover f ↔
      ∃ g : CoverCompletion (DirectedCover I) → X,
        IsCoverMap g ∧ ∀ i : I, g (completionUnit (DirectedCover.of i)) = f i :=
  ⟨fun hf ↦ let ⟨g, hg, _⟩ := existsUnique_coverMap_completion_of_convergesInCover hf; ⟨g, hg⟩,
   fun ⟨_, hg, hext⟩ ↦ convergesInCover_of_extends_completion hg hext⟩

/-- Unique cover-map extension `CoverCompletion (DirectedCover I) → X` of a convergent net
`f : I → X` in a complete cover space `X`. -/
noncomputable def ConvergesInCover.extendCompletion (hf : ConvergesInCover f) :
    CoverCompletion (DirectedCover I) → X :=
  denseLift isDenseCoverEmbedding_completionUnit
    (f := (completionUnit : DirectedCover I → CoverCompletion (DirectedCover I)))
    (g := f ∘ DirectedCover.of.symm)
    (by rw [convergesInCover_def] at hf; exact hf.isCauchyMap)

/-- `hf.extendCompletion` is a cover map. -/
theorem ConvergesInCover.isCoverMap_extendCompletion (hf : ConvergesInCover f) :
    IsCoverMap hf.extendCompletion := by
  have hmap : IsCoverMap (f ∘ DirectedCover.of.symm) := by
    rw [convergesInCover_def] at hf; exact hf
  exact hmap.denseLift isDenseCoverEmbedding_completionUnit

/-- `hf.extendCompletion` agrees with `f` along `completionUnit ∘ DirectedCover.of`. -/
@[simp]
theorem ConvergesInCover.extendCompletion_completionUnit (hf : ConvergesInCover f) (i : I) :
    hf.extendCompletion (completionUnit (DirectedCover.of i)) = f i := by
  have hmap : IsCoverMap (f ∘ DirectedCover.of.symm) := by
    rw [convergesInCover_def] at hf; exact hf
  have h := denseLift_comp_apply isDenseCoverEmbedding_completionUnit hmap.isCauchyMap
    (DirectedCover.of i)
  simp only [ConvergesInCover.extendCompletion, Function.comp_apply, Equiv.symm_apply_apply]
    at h ⊢
  exact h

/-- For a convergent net `f : I → X` in a complete cover space `X`, the value of
`hf.extendCompletion` at `directedCompletionInfinity I` is the cover net limit of `f`. -/
theorem ConvergesInCover.isCoverNetLimit_extendCompletion_infinity (hf : ConvergesInCover f) :
    IsCoverNetLimit f (hf.extendCompletion (directedCompletionInfinity I)) :=
  isCoverNetLimit_of_coverMap_directedCompletion hf.isCoverMap_extendCompletion
    hf.extendCompletion_completionUnit

/-- Every convergent net in a complete cover space has a unique cover net limit. -/
theorem ConvergesInCover.existsUnique_isCoverNetLimit (hf : ConvergesInCover f) :
    ∃! x : X, IsCoverNetLimit f x :=
  ⟨hf.extendCompletion (directedCompletionInfinity I),
    hf.isCoverNetLimit_extendCompletion_infinity,
    fun _ hy ↦ hy.unique hf.isCoverNetLimit_extendCompletion_infinity⟩

/-- In a complete cover space `X`, a net `f : I → X` converges in the cover-space sense iff `f`
admits a cover net limit in `X`. -/
theorem convergesInCover_iff_exists_isCoverNetLimit :
    ConvergesInCover f ↔ ∃ x : X, IsCoverNetLimit f x :=
  ⟨fun hf ↦ ⟨_, hf.isCoverNetLimit_extendCompletion_infinity⟩,
   fun ⟨_, hx⟩ ↦ hx.convergesInCover⟩

end CompleteDirectedNetLimits

end DirectedNetLimits

/-! ### Uniformly convergent function families via `CoverCompletion (DirectedCover I) × X` -/

/-- The product map `Prod.map completionUnit id : DirectedCover I × X →
CoverCompletion (DirectedCover I) × X` is a dense cover embedding. -/
theorem isDenseCoverEmbedding_completionUnit_prod_id (I : Type u) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] (X : Type v) [CoverSpace X] :
    IsDenseCoverEmbedding
      (Prod.map (completionUnit : DirectedCover I → CoverCompletion (DirectedCover I))
        (id : X → X)) :=
  isDenseCoverEmbedding_completionUnit.prodMap (isDenseCoverEmbedding_id X)

section UniformFunctionFamilies

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  {X : Type v} {Y : Type w} [CoverSpace X] [CoverSpace Y] [IsCompleteCover Y]
  {f : DirectedCover I × X → Y}

/-- For a complete cover space `Y`, every cover map `f : DirectedCover I × X → Y` extends uniquely
to a cover map `CoverCompletion (DirectedCover I) × X → Y` along `Prod.map completionUnit id`. -/
theorem existsUnique_coverMap_directedCompletion_prod (hf : IsCoverMap f) :
    ∃! g : CoverCompletion (DirectedCover I) × X → Y,
      IsCoverMap g ∧ ∀ (i : DirectedCover I) (x : X), g (completionUnit i, x) = f (i, x) := by
  obtain ⟨g, ⟨hg, hgf⟩, huniq⟩ :=
    existsUnique_coverMap_comp_eq (isDenseCoverEmbedding_completionUnit_prod_id I X) hf
  exact ⟨g, ⟨hg, fun i x ↦ congrFun hgf (i, x)⟩,
    fun g' ⟨hg', hg'f⟩ ↦ huniq g' ⟨hg', funext fun ⟨i, x⟩ ↦ hg'f i x⟩⟩

/-- For a complete cover space `Y`, a function `f : DirectedCover I × X → Y` is a cover map if and
only if it extends to a cover map `CoverCompletion (DirectedCover I) × X → Y`. -/
theorem isCoverMap_directedCover_prod_iff_exists_extension :
    IsCoverMap f ↔
      ∃ g : CoverCompletion (DirectedCover I) × X → Y,
        IsCoverMap g ∧ ∀ (i : DirectedCover I) (x : X), g (completionUnit i, x) = f (i, x) := by
  refine ⟨fun hf ↦ let ⟨g, hg, _⟩ := existsUnique_coverMap_directedCompletion_prod hf;
    ⟨g, hg⟩, ?_⟩
  rintro ⟨g, hg, hgf⟩
  have hcomp : f = g ∘ Prod.map completionUnit id := funext fun ⟨i, x⟩ ↦ (hgf i x).symm
  rw [hcomp]
  exact hg.comp (isCoverMap_completionUnit.prodMap (isCoverMap_id X))

/-- Unique cover-map extension `CoverCompletion (DirectedCover I) × X → Y` of a cover map
`f : DirectedCover I × X → Y` into a complete cover space `Y`. -/
noncomputable def IsCoverMap.extendDirectedCompletionProd (hf : IsCoverMap f) :
    CoverCompletion (DirectedCover I) × X → Y :=
  Papers.arxiv_2412_20835.denseLift
    (isDenseCoverEmbedding_completionUnit_prod_id I X) hf.isCauchyMap

/-- `hf.extendDirectedCompletionProd` is a cover map. -/
theorem IsCoverMap.isCoverMap_extendDirectedCompletionProd (hf : IsCoverMap f) :
    IsCoverMap hf.extendDirectedCompletionProd :=
  hf.denseLift (isDenseCoverEmbedding_completionUnit_prod_id I X)

/-- `hf.extendDirectedCompletionProd` agrees with `f` on `(completionUnit i, x)`. -/
@[simp]
theorem IsCoverMap.extendDirectedCompletionProd_completionUnit (hf : IsCoverMap f)
    (i : DirectedCover I) (x : X) :
    hf.extendDirectedCompletionProd (completionUnit i, x) = f (i, x) :=
  denseLift_comp_apply (isDenseCoverEmbedding_completionUnit_prod_id I X) hf.isCauchyMap (i, x)

/-- Uniform limit map `X → Y` of a cover map `f : DirectedCover I × X → Y` into a complete cover
space `Y`, evaluating its completion extension at `(directedCompletionInfinity I, x)`. -/
noncomputable def directedUniformLimit (hf : IsCoverMap f) (x : X) : Y :=
  hf.extendDirectedCompletionProd (directedCompletionInfinity I, x)

theorem directedUniformLimit_def (hf : IsCoverMap f) :
    directedUniformLimit hf =
      fun x : X ↦ hf.extendDirectedCompletionProd (directedCompletionInfinity I, x) := by rfl

/-- Pointwise evaluation of `directedUniformLimit`. -/
@[simp]
theorem directedUniformLimit_apply (hf : IsCoverMap f) (x : X) :
    directedUniformLimit hf x =
      hf.extendDirectedCompletionProd (directedCompletionInfinity I, x) := by rfl

/-- The uniform limit `directedUniformLimit hf : X → Y` of a cover map
`f : DirectedCover I × X → Y` into a complete cover space `Y` is a cover map. -/
theorem isCoverMap_directedUniformLimit (hf : IsCoverMap f) :
    IsCoverMap (directedUniformLimit hf) := by
  rw [directedUniformLimit_def]
  exact hf.isCoverMap_extendDirectedCompletionProd.comp
    ((isCoverMap_const (directedCompletionInfinity I)).prodMk (isCoverMap_id X))

/-- At every point `x : X`, `directedUniformLimit hf x` is the cover net limit of
`i ↦ f (DirectedCover.of i, x)`. -/
theorem isCoverNetLimit_directedUniformLimit (hf : IsCoverMap f) (x : X) :
    IsCoverNetLimit (fun i : I ↦ f (DirectedCover.of i, x)) (directedUniformLimit hf x) := by
  rw [directedUniformLimit_apply]
  have hg : IsCoverMap (fun p : CoverCompletion (DirectedCover I) ↦
      hf.extendDirectedCompletionProd (p, x)) :=
    hf.isCoverMap_extendDirectedCompletionProd.comp
      ((isCoverMap_id _).prodMk (isCoverMap_const x))
  exact isCoverNetLimit_of_coverMap_directedCompletion hg fun i ↦
    hf.extendDirectedCompletionProd_completionUnit (DirectedCover.of i) x

end UniformFunctionFamilies

/-! ### Power series as cover maps and elementary transcendental functions -/

/-- Every summable real series converges in the cover-space sense. -/
theorem seriesConvergesInCover_of_summable {b : ℕ → ℝ} (hb : Summable b) :
    SeriesConvergesInCover b := by
  rw [seriesConvergesInCover_iff_cauchySeq]
  exact (hb.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).cauchySeq

/-- For any summable real series `b : ℕ → ℝ`, `∑' n, b n` is the cover net limit of the sequence
of partial sums `k ↦ ∑ n ∈ Finset.range (k + 1), b n`. -/
theorem isCoverNetLimit_partialSums_of_summable {b : ℕ → ℝ} (hb : Summable b) :
    IsCoverNetLimit (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 1), b n) (∑' n : ℕ, b n) := by
  rw [isCoverNetLimit_iff_tendsto, coverToTopologicalSpace_real]
  exact hb.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private theorem exists_bound_of_seriesConvergesInCover {b : ℕ → ℝ}
    (hb : SeriesConvergesInCover b) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |b n| ≤ M := by
  obtain ⟨N, hN⟩ := seriesConvergesInCover_iff_dist.mp hb 1 zero_lt_one
  let B : ℝ := ∑ k ∈ Finset.range (N + 2), |b k|
  refine ⟨max B 2, le_max_of_le_right (by norm_num), fun n ↦ ?_⟩
  by_cases hn : n < N + 2
  · exact le_trans (Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_range.mpr hn))
      (le_max_left B 2)
  · rw [not_lt] at hn
    refine le_trans ?_ (le_max_right B 2)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := hN (m + 1) (by omega)
    have h2 := hN m (by omega)
    rw [Real.dist_eq] at h1 h2
    have hdiff : b (m + 1) =
        (∑ k ∈ Finset.range (m + 2), b k) - (∑ k ∈ Finset.range (m + 1), b k) := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [hdiff]
    calc |(∑ k ∈ Finset.range (m + 2), b k) - (∑ k ∈ Finset.range (m + 1), b k)|
        = |((∑ k ∈ Finset.range (m + 2), b k) - (∑ k ∈ Finset.range (N + 1), b k)) -
            ((∑ k ∈ Finset.range (m + 1), b k) - (∑ k ∈ Finset.range (N + 1), b k))| := by ring_nf
      _ ≤ |(∑ k ∈ Finset.range (m + 2), b k) - (∑ k ∈ Finset.range (N + 1), b k)| +
            |(∑ k ∈ Finset.range (m + 1), b k) - (∑ k ∈ Finset.range (N + 1), b k)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1.le h2.le
      _ = 2 := by norm_num

private theorem summable_and_uniform_bound_pow_of_seriesConvergesInCover {a : ℕ → ℝ}
    (ha : ∀ x : ℝ, SeriesConvergesInCover (fun n ↦ a n * x ^ n)) (R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (x : ℝ), x ∈ Metric.ball (0 : ℝ) R → ∀ n : ℕ, |a n * x ^ n| ≤ M * (2⁻¹ : ℝ) ^ n := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_seriesConvergesInCover (ha (2 * R))
  refine ⟨M, hM0, fun x hx n ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
  calc |a n * x ^ n| = |a n| * |x| ^ n := by rw [abs_mul, abs_pow]
    _ ≤ |a n| * R ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx.le n) (abs_nonneg _)
    _ = |a n| * R ^ n * ((2 : ℝ) * 2⁻¹) ^ n := by norm_num
    _ = |a n| * (2 ^ n * R ^ n) * (2⁻¹ : ℝ) ^ n := by rw [mul_pow]; ring
    _ = |a n * (2 * R) ^ n| * (2⁻¹ : ℝ) ^ n := by
        rw [abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 2 * R), mul_pow]
    _ ≤ M * (2⁻¹ : ℝ) ^ n := mul_le_mul_of_nonneg_right (hM n) (by positivity)

/-- A real power series $\sum_{n=0}^\infty a_n x^n$ converges in the cover-space sense for every
`x : ℝ` if and only if `fun n ↦ a n * x ^ n` is summable for every `x : ℝ`. -/
theorem forall_seriesConvergesInCover_pow_iff_forall_summable {a : ℕ → ℝ} :
    (∀ x : ℝ, SeriesConvergesInCover (fun n ↦ a n * x ^ n)) ↔
      ∀ x : ℝ, Summable (fun n ↦ a n * x ^ n) := by
  refine ⟨fun ha x ↦ ?_, fun ha x ↦ seriesConvergesInCover_of_summable (ha x)⟩
  obtain ⟨M, _, hM⟩ := summable_and_uniform_bound_pow_of_seriesConvergesInCover ha
    (|x| + 1) (by positivity)
  have hxB : x ∈ Metric.ball (0 : ℝ) (|x| + 1) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  exact Summable.of_norm_bounded (summable_geometric_two.mul_left M) fun n ↦ by
    rw [Real.norm_eq_abs]; simpa [one_div] using hM x hxB n

/-- Natural powers of a real-valued cover map are cover maps. -/
theorem IsCoverMap.pow {X : Type u} [PrecoverSpace X] {f : X → ℝ}
    (hf : IsCoverMap f) (n : ℕ) : IsCoverMap (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih.mul hf

/-- Finite sums of real-valued cover maps are cover maps. -/
theorem IsCoverMap.finset_sum {X : Type u} [PrecoverSpace X] {ι : Type v}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, IsCoverMap (f i)) :
    IsCoverMap (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isCauchyCover_real_balls_at_zero :
    IsCauchyCover {U : Set ℝ | ∃ R : ℝ, 0 < R ∧ U = Metric.ball (0 : ℝ) R} := by
  refine (isCauchyCover_real_ball 1 zero_lt_one).of_refines ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨Metric.ball (0 : ℝ) (|y| + 1), ⟨|y| + 1, by positivity, rfl⟩, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hz
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  calc |z| = |(z - y) + y| := by ring_nf
    _ ≤ |z - y| + |y| := abs_add_le _ _
    _ < |y| + 1 := by linarith

/-- If `a : ℕ → ℝ` defines a power series converging everywhere on `ℝ`, then its family of partial
sums `DirectedCover ℕ × ℝ → ℝ` is a cover map. -/
theorem isCoverMap_powerSeriesPartialSums {a : ℕ → ℝ}
    (ha : ∀ x : ℝ, SeriesConvergesInCover (fun n ↦ a n * x ^ n)) :
    IsCoverMap (fun p : DirectedCover ℕ × ℝ ↦
      ∑ n ∈ Finset.range (DirectedCover.of.symm p.1 + 1), a n * p.2 ^ n) := by
  refine isCoverMap_directedCover_prod_ofPseudoMetric_iff.mpr ⟨fun k ↦ ?_, fun ε hε ↦ ?_⟩
  · simp only [Equiv.symm_apply_apply]
    exact IsCoverMap.finset_sum (Finset.range (k + 1)) fun n _ ↦
      (isCoverMap_const (a n)).mul ((isCoverMap_id' ℝ).pow n)
  · refine isCauchyCover_real_balls_at_zero.mono ?_
    rintro _ ⟨R, hR, rfl⟩
    obtain ⟨M, _, hM⟩ := summable_and_uniform_bound_pow_of_seriesConvergesInCover ha R hR
    have hgeom : Summable (fun n : ℕ ↦ M * (2⁻¹ : ℝ) ^ n) := by
      simpa [one_div] using summable_geometric_two.mul_left M
    obtain ⟨N, hN⟩ := seriesConvergesInCover_iff_dist.mp
      (seriesConvergesInCover_of_summable hgeom) ε hε
    refine ⟨N, fun x hx k hk ↦ ?_⟩
    simp only [Equiv.symm_apply_apply]
    have htail :
        dist (∑ n ∈ Finset.range (k + 1), a n * x ^ n)
            (∑ n ∈ Finset.range (N + 1), a n * x ^ n) ≤
          dist (∑ n ∈ Finset.range (k + 1), M * (2⁻¹ : ℝ) ^ n)
            (∑ n ∈ Finset.range (N + 1), M * (2⁻¹ : ℝ) ^ n) := by
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = N + d := Nat.exists_eq_add_of_le hk
      have hidx : N + d + 1 = N + 1 + d := by omega
      have hsub₁ :
          (∑ n ∈ Finset.range (N + d + 1), a n * x ^ n) -
              (∑ n ∈ Finset.range (N + 1), a n * x ^ n) =
            ∑ j ∈ Finset.range d, a (N + 1 + j) * x ^ (N + 1 + j) := by
        rw [hidx, Finset.sum_range_add, add_sub_cancel_left]
      have hsub₂ :
          (∑ n ∈ Finset.range (N + d + 1), M * (2⁻¹ : ℝ) ^ n) -
              (∑ n ∈ Finset.range (N + 1), M * (2⁻¹ : ℝ) ^ n) =
            ∑ j ∈ Finset.range d, M * (2⁻¹ : ℝ) ^ (N + 1 + j) := by
        rw [hidx, Finset.sum_range_add, add_sub_cancel_left]
      rw [Real.dist_eq, Real.dist_eq, hsub₁, hsub₂,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_trans (abs_nonneg _) (hM x hx _))]
      exact le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun j _ ↦ hM x hx (N + 1 + j))
    exact lt_of_le_of_lt htail (hN k hk)

/-- `Summable` form of `isCoverMap_powerSeriesPartialSums`. -/
theorem isCoverMap_powerSeriesPartialSums_of_summable {a : ℕ → ℝ}
    (ha : ∀ x : ℝ, Summable (fun n ↦ a n * x ^ n)) :
    IsCoverMap (fun p : DirectedCover ℕ × ℝ ↦
      ∑ n ∈ Finset.range (DirectedCover.of.symm p.1 + 1), a n * p.2 ^ n) :=
  isCoverMap_powerSeriesPartialSums (forall_seriesConvergesInCover_pow_iff_forall_summable.mpr ha)

/-- If `(a : ℕ → ℝ)` defines a power series converging everywhere on `ℝ`
(`∀ x : ℝ, SeriesConvergesInCover (fun n ↦ a n * x ^ n)`), then `x ↦ ∑' n : ℕ, a n * x ^ n` is a
cover map `ℝ → ℝ`. -/
theorem isCoverMap_tsum_pow {a : ℕ → ℝ}
    (ha : ∀ x : ℝ, SeriesConvergesInCover (fun n ↦ a n * x ^ n)) :
    IsCoverMap (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) := by
  have hpart := isCoverMap_powerSeriesPartialSums ha
  have hsum := forall_seriesConvergesInCover_pow_iff_forall_summable.mp ha
  have heq : (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) = directedUniformLimit hpart := by
    ext x
    have hlim₁ := isCoverNetLimit_directedUniformLimit hpart x
    simp only [Equiv.symm_apply_apply] at hlim₁
    exact (isCoverNetLimit_partialSums_of_summable (hsum x)).unique hlim₁
  rw [heq]
  exact isCoverMap_directedUniformLimit hpart

/-- `Summable` form of `isCoverMap_tsum_pow`: if `fun n ↦ a n * x ^ n` is summable for every
`x : ℝ`, then `x ↦ ∑' n : ℕ, a n * x ^ n` is a cover map `ℝ → ℝ`. -/
theorem isCoverMap_tsum_pow_of_summable {a : ℕ → ℝ}
    (ha : ∀ x : ℝ, Summable (fun n ↦ a n * x ^ n)) :
    IsCoverMap (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) :=
  isCoverMap_tsum_pow (forall_seriesConvergesInCover_pow_iff_forall_summable.mpr ha)

/-- The real exponential function `Real.exp : ℝ → ℝ` is a cover map. -/
theorem isCoverMap_real_exp : IsCoverMap Real.exp := by
  have hexp : Real.exp = fun x : ℝ ↦ ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * x ^ n := by
    ext x; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; exact tsum_congr fun _ ↦ by ring
  rw [hexp]
  exact isCoverMap_tsum_pow_of_summable fun x ↦
    (Real.summable_pow_div_factorial x).congr fun _ ↦ by ring

private theorem summable_alt_div_factorial_pow (m b : ℕ) (hm : 1 ≤ m) (y : ℝ) :
    Summable (fun k : ℕ ↦ ((-1 : ℝ) ^ k / ((m * k + b).factorial : ℝ)) * y ^ k) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |y|) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hpos_k : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpos_mk : (0 : ℝ) < ((m * k + b).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hck : |(-1 : ℝ) ^ k / ((m * k + b).factorial : ℝ)| ≤ (k.factorial : ℝ)⁻¹ := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hpos_mk, one_div]
    exact inv_anti₀ hpos_k (Nat.cast_le.mpr (Nat.factorial_le (by nlinarith)))
  calc |(-1 : ℝ) ^ k / ((m * k + b).factorial : ℝ)| * |y| ^ k
      ≤ (k.factorial : ℝ)⁻¹ * |y| ^ k := mul_le_mul_of_nonneg_right hck (by positivity)
    _ = |y| ^ k / (k.factorial : ℝ) := by ring

/-- The real sine function `Real.sin : ℝ → ℝ` is a cover map. -/
theorem isCoverMap_real_sin : IsCoverMap Real.sin := by
  let c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)
  have hg : IsCoverMap (fun y : ℝ ↦ ∑' k : ℕ, c k * y ^ k) :=
    isCoverMap_tsum_pow_of_summable (summable_alt_div_factorial_pow 2 1 (by omega))
  have hsin : Real.sin = fun x : ℝ ↦ x * ∑' k : ℕ, c k * (x ^ 2) ^ k := by
    ext x; rw [← (Real.hasSum_sin x).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by simp only [c, ← pow_mul]; ring
  rw [hsin]; exact (isCoverMap_id' ℝ).mul (hg.comp ((isCoverMap_id' ℝ).pow 2))

/-- The real cosine function `Real.cos : ℝ → ℝ` is a cover map. -/
theorem isCoverMap_real_cos : IsCoverMap Real.cos := by
  let c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)
  have hg : IsCoverMap (fun y : ℝ ↦ ∑' k : ℕ, c k * y ^ k) :=
    isCoverMap_tsum_pow_of_summable (summable_alt_div_factorial_pow 2 0 (by omega))
  have hcos : Real.cos = fun x : ℝ ↦ ∑' k : ℕ, c k * (x ^ 2) ^ k := by
    ext x; rw [← (Real.hasSum_cos x).tsum_eq]
    exact tsum_congr fun k ↦ by simp only [c, ← pow_mul]; ring
  rw [hcos]
  exact hg.comp ((isCoverMap_id' ℝ).pow 2)

/-! ### Limits at `0` for cover maps `RealNonzero → ℝ` -/

/-- A real number `y` is a limit of `f : RealNonzero → ℝ` at `0` if for every `ε > 0` there exists
`δ > 0` such that `|f x - y| < ε` for all `x : RealNonzero` with `|x.val| < δ`. -/
def IsRealNonzeroLimitAtZero (f : RealNonzero → ℝ) (y : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : RealNonzero, |x.val| < δ → |f x - y| < ε

theorem isRealNonzeroLimitAtZero_def (f : RealNonzero → ℝ) (y : ℝ) :
    IsRealNonzeroLimitAtZero f y =
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : RealNonzero, |x.val| < δ → |f x - y| < ε) := by rfl

/-- Unfolding characterization of `IsRealNonzeroLimitAtZero`. -/
@[simp]
theorem isRealNonzeroLimitAtZero_iff {f : RealNonzero → ℝ} {y : ℝ} :
    IsRealNonzeroLimitAtZero f y ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : RealNonzero, |x.val| < δ → |f x - y| < ε := by rfl

/-- Limits of `f : RealNonzero → ℝ` at `0` are unique. -/
theorem IsRealNonzeroLimitAtZero.unique {f : RealNonzero → ℝ} {y₁ y₂ : ℝ}
    (h₁ : IsRealNonzeroLimitAtZero f y₁) (h₂ : IsRealNonzeroLimitAtZero f y₂) : y₁ = y₂ := by
  by_contra hne
  have hpos : 0 < |y₁ - y₂| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ₁, hδ₁, hf₁⟩ := h₁ _ hpos
  obtain ⟨δ₂, hδ₂, hf₂⟩ := h₂ _ hpos
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let x : RealNonzero := ⟨δ / 2, ne_of_gt (half_pos hδ)⟩
  have hx₁ : |x.val| < δ₁ := by
    rw [RealNonzero.val_mk, abs_of_pos (half_pos hδ)]
    exact lt_of_lt_of_le (half_lt_self hδ) (min_le_left _ _)
  have hx₂ : |x.val| < δ₂ := by
    rw [RealNonzero.val_mk, abs_of_pos (half_pos hδ)]
    exact lt_of_lt_of_le (half_lt_self hδ) (min_le_right _ _)
  have hlt₁ := hf₁ x hx₁; have hlt₂ := hf₂ x hx₂
  have htri : |y₁ - y₂| ≤ |f x - y₂| + |f x - y₁| := by
    calc |y₁ - y₂| = |(f x - y₂) - (f x - y₁)| := by ring_nf
      _ ≤ |f x - y₂| + |f x - y₁| := abs_sub _ _
  linarith

/-- Equivalence between `IsRealNonzeroLimitAtZero f y` and
`Filter.Tendsto f (Filter.comap RealNonzero.val (𝓝 0)) (𝓝 y)`. -/
theorem isRealNonzeroLimitAtZero_iff_tendsto_comap {f : RealNonzero → ℝ} {y : ℝ} :
    IsRealNonzeroLimitAtZero f y ↔
      Filter.Tendsto f (Filter.comap RealNonzero.val (𝓝 (0 : ℝ))) (𝓝 y) := by
  rw [Metric.tendsto_nhds, isRealNonzeroLimitAtZero_iff]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ?_
  rw [Filter.eventually_comap, Metric.eventually_nhds_iff]
  refine ⟨fun ⟨δ, hδ, hf⟩ ↦ ⟨δ, hδ, fun r hr x hxr ↦ ?_⟩,
    fun ⟨δ, hδ, hf⟩ ↦ ⟨δ, hδ, fun x hx ↦ ?_⟩⟩
  · subst hxr; rw [dist_zero_right, Real.norm_eq_abs] at hr; rw [Real.dist_eq]; exact hf x hr
  · have hr : dist x.val (0 : ℝ) < δ := by rwa [dist_zero_right, Real.norm_eq_abs]
    simpa [Real.dist_eq] using hf hr x rfl

/-- For a real function `g : ℝ → ℝ`, `IsRealNonzeroLimitAtZero (fun x ↦ g x.val) y` is equivalent
to punctured-neighborhood convergence `Filter.Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 y)`. -/
theorem isRealNonzeroLimitAtZero_comp_iff_tendsto_nhdsWithin {g : ℝ → ℝ} {y : ℝ} :
    IsRealNonzeroLimitAtZero (fun x : RealNonzero ↦ g x.val) y ↔
      Filter.Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 y) := by
  rw [Metric.tendsto_nhdsWithin_nhds, isRealNonzeroLimitAtZero_iff]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ ⟨fun hf r hr0 hrδ ↦ ?_, fun hg x hx ↦ ?_⟩
  · rw [dist_zero_right, Real.norm_eq_abs] at hrδ; rw [Real.dist_eq]; exact hf ⟨r, hr0⟩ hrδ
  · have hx' : dist x.val (0 : ℝ) < δ := by rwa [dist_zero_right, Real.norm_eq_abs]
    simpa [Real.dist_eq] using hg x.ne_zero hx'

/-- If a cover map `g : ℝ → ℝ` extends `f : RealNonzero → ℝ`, then `g 0` is the limit of `f` at
`0`. -/
theorem isRealNonzeroLimitAtZero_of_coverMap_extension {f : RealNonzero → ℝ} {g : ℝ → ℝ}
    (hg : IsCoverMap g) (hext : ∀ x : RealNonzero, g x.val = f x) :
    IsRealNonzeroLimitAtZero f (g 0) := by
  rw [isRealNonzeroLimitAtZero_iff]
  intro ε hε
  have hnhds0 : IsCoverNhds (0 : ℝ) (g ⁻¹' Metric.ball (g 0) ε) :=
    hg.isCoverNhds_preimage (isCoverNhds_real_iff_mem_nhds.mpr (Metric.ball_mem_nhds (g 0) hε))
  rw [isCoverNhds_real_iff_mem_nhds, Metric.mem_nhds_iff] at hnhds0
  obtain ⟨δ, hδ, hball⟩ := hnhds0
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hxB : x.val ∈ Metric.ball (0 : ℝ) δ := by
    rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  have hgx := hball hxB
  rw [mem_preimage, hext x, Metric.mem_ball, Real.dist_eq] at hgx
  exact hgx

/-- Cover-map extensions `ℝ → ℝ` of a function `f : RealNonzero → ℝ` are unique. -/
theorem eq_of_isCoverMap_realNonzero_extension {f : RealNonzero → ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsCoverMap g₁) (hext₁ : ∀ x : RealNonzero, g₁ x.val = f x)
    (hg₂ : IsCoverMap g₂) (hext₂ : ∀ x : RealNonzero, g₂ x.val = f x) :
    g₁ = g₂ := by
  have hsub₁ : g₁ ∘ (Subtype.val : {x : ℝ | x ≠ 0} → ℝ) = fun x ↦ f ⟨x.1, x.2⟩ :=
    funext fun x ↦ hext₁ ⟨x.1, x.2⟩
  have hsub₂ : g₂ ∘ (Subtype.val : {x : ℝ | x ≠ 0} → ℝ) = fun x ↦ f ⟨x.1, x.2⟩ :=
    funext fun x ↦ hext₂ ⟨x.1, x.2⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_coverMap_comp_eq isDenseCoverEmbedding_subtypeVal_ne_zero
    (hg₁.comp isCoverMap_subtypeVal)
  exact (huniq g₁ ⟨hg₁, rfl⟩).trans (huniq g₂ ⟨hg₂, hsub₂.trans hsub₁.symm⟩).symm

/-- If a cover map `f : RealNonzero → ℝ` has a limit `y` at `0`, then `f` restricts to a cover map
`{x : ℝ | x ≠ 0} → ℝ` with respect to the induced subtype cover structure from `ℝ`. -/
theorem isCoverMap_subtype_ne_zero_of_isRealNonzeroLimitAtZero {f : RealNonzero → ℝ}
    (hf : IsCoverMap f) {y : ℝ} (hy : IsRealNonzeroLimitAtZero f y) :
    IsCoverMap (fun x : {x : ℝ | x ≠ 0} ↦ f ⟨x.1, x.2⟩) := by
  let f' : {x : ℝ | x ≠ 0} → ℝ := fun x ↦ f ⟨x.1, x.2⟩
  refine isCoverMap_of_subbase (B := (UniformCoverStructure.ofPseudoMetricSpace ℝ).uniformCovers)
    rfl ?_
  rintro E ⟨ε, hε, hrefE⟩
  have hrat_ref : Refines ((fun W ↦ f' ⁻¹' W) '' Set.range fun q : ℚ ↦ Metric.ball (q : ℝ) ε)
      ((fun W ↦ f' ⁻¹' W) '' E) := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    obtain ⟨W, hWE, hWsub⟩ := hrefE (mem_range_self (q : ℝ))
    exact ⟨f' ⁻¹' W, mem_image_of_mem _ hWE, preimage_mono hWsub⟩
  refine IsCauchyCover.of_refines ?_ hrat_ref
  obtain ⟨δ, hδ, hδf⟩ := isRealNonzeroLimitAtZero_iff.mp hy (ε / 2) (half_pos hε)
  obtain ⟨qL, hqLy, hyqL⟩ := exists_rat_btwn (by linarith : y - ε / 2 < y + ε / 2)
  have hqL_sub : ∀ z : RealNonzero, |z.val| < δ → f z ∈ Metric.ball (qL : ℝ) ε := by
    intro z hz
    have hfz := hδf z hz
    have hqL_dist : |y - (qL : ℝ)| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq]
    calc |f z - (qL : ℝ)| = |(f z - y) + (y - (qL : ℝ))| := by ring_nf
      _ ≤ |f z - y| + |y - (qL : ℝ)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hfz hqL_dist
      _ = ε := add_halves ε
  have hδ3 : 0 < δ / 3 := by linarith
  let inc := awayFromZeroToRealNonzero hδ3
  have hDV : IsCauchyCover
      ((fun W : Set ℝ ↦ (f ∘ inc) ⁻¹' W) '' Set.range fun q : ℚ ↦ Metric.ball (q : ℝ) ε) :=
    (hf.comp (isCoverMap_awayFromZeroToRealNonzero hδ3)) (isCauchyCover_real_rat_ball ε hε)
  have hC : IsCauchyCover {U : Set ℝ |
      ∃ W ∈ (fun W : Set ℝ ↦ (f ∘ inc) ⁻¹' W) '' Set.range fun q : ℚ ↦ Metric.ball (q : ℝ) ε,
        (Subtype.val : {x : ℝ | δ / 3 < |x|} → ℝ) ⁻¹' U ⊆ W} :=
    isCauchyCover_subtype_iff.mp hDV
  have hK := isCoverMap_subtypeVal (s := {x : ℝ | x ≠ 0})
    (hC.inter (isCauchyCover_real_rat_ball (δ / 3) hδ3))
  refine hK.of_refines ?_
  rintro _ ⟨_, ⟨U, ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, hUV⟩, _, ⟨x, rfl⟩, rfl⟩, rfl⟩
  by_cases hx : 2 * δ / 3 ≤ |(x : ℝ)|
  · refine ⟨f' ⁻¹' Metric.ball (q : ℝ) ε, mem_image_of_mem _ (mem_range_self q), ?_⟩
    rintro z ⟨hzU, hzB⟩
    rw [Metric.mem_ball, Real.dist_eq] at hzB
    have hzV : δ / 3 < |z.1| := by
      have h := abs_sub_abs_le_abs_sub (x : ℝ) z.1
      rw [abs_sub_comm] at h
      linarith
    have hz_mem : (⟨z.1, hzV⟩ : {x : ℝ | δ / 3 < |x|}) ∈ Subtype.val ⁻¹' U := hzU
    have hfz : f (inc ⟨z.1, hzV⟩) ∈ Metric.ball (q : ℝ) ε := hUV hz_mem
    have hinc_eq : inc ⟨z.1, hzV⟩ = (⟨z.1, z.2⟩ : RealNonzero) :=
      RealNonzero.ext (val_awayFromZeroToRealNonzero hδ3 ⟨z.1, hzV⟩)
    rwa [hinc_eq] at hfz
  · rw [not_le] at hx
    refine ⟨f' ⁻¹' Metric.ball (qL : ℝ) ε, mem_image_of_mem _ (mem_range_self qL), ?_⟩
    rintro z ⟨_, hzB⟩
    rw [Metric.mem_ball, Real.dist_eq] at hzB
    have hzδ : |z.1| < δ := by
      calc |z.1| = |(z.1 - (x : ℝ)) + (x : ℝ)| := by ring_nf
        _ ≤ |z.1 - (x : ℝ)| + |(x : ℝ)| := abs_add_le _ _
        _ < δ / 3 + 2 * δ / 3 := add_lt_add hzB hx
        _ = δ := by ring
    exact hqL_sub ⟨z.1, z.2⟩ hzδ

/-- If a cover map `f : RealNonzero → ℝ` has limit `y` at `0`, then `f` extends uniquely to a
cover map `g : ℝ → ℝ` with `∀ x : RealNonzero, g x.val = f x`, and `g 0 = y`. -/
theorem existsUnique_coverMap_extension_of_isRealNonzeroLimitAtZero {f : RealNonzero → ℝ}
    (hf : IsCoverMap f) {y : ℝ} (hy : IsRealNonzeroLimitAtZero f y) :
    ∃! g : ℝ → ℝ, IsCoverMap g ∧ ∀ x : RealNonzero, g x.val = f x := by
  have hf' := isCoverMap_subtype_ne_zero_of_isRealNonzeroLimitAtZero hf hy
  obtain ⟨g, ⟨hg, hgf⟩, huniq⟩ :=
    existsUnique_coverMap_comp_eq isDenseCoverEmbedding_subtypeVal_ne_zero hf'
  refine ⟨g, ⟨hg, fun x ↦ congrFun hgf ⟨x.val, x.ne_zero⟩⟩, fun g' ⟨hg', hg'f⟩ ↦
    huniq g' ⟨hg', funext fun x ↦ hg'f ⟨x.1, x.2⟩⟩⟩

/-- A cover map `f : RealNonzero → ℝ` has a limit at `0` if and only if `f` extends to a cover map
`g : ℝ → ℝ` satisfying `∀ x : RealNonzero, g x.val = f x`. -/
theorem exists_isRealNonzeroLimitAtZero_iff_exists_coverMap_extension {f : RealNonzero → ℝ}
    (hf : IsCoverMap f) :
    (∃ y : ℝ, IsRealNonzeroLimitAtZero f y) ↔
      ∃ g : ℝ → ℝ, IsCoverMap g ∧ ∀ x : RealNonzero, g x.val = f x := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨g, hg, -⟩ := existsUnique_coverMap_extension_of_isRealNonzeroLimitAtZero hf hy
    exact ⟨g, hg⟩
  · rintro ⟨g, hg, hext⟩
    exact ⟨g 0, isRealNonzeroLimitAtZero_of_coverMap_extension hg hext⟩

/-- If `f : RealNonzero → ℝ` has limit `y` at `0` and `g : ℝ → ℝ` is a cover map extending `f`,
then `g 0 = y`. -/
theorem coverMap_extension_zero_eq_of_isRealNonzeroLimitAtZero {f : RealNonzero → ℝ}
    {y : ℝ} (hy : IsRealNonzeroLimitAtZero f y) {g : ℝ → ℝ} (hg : IsCoverMap g)
    (hext : ∀ x : RealNonzero, g x.val = f x) : g 0 = y :=
  (isRealNonzeroLimitAtZero_of_coverMap_extension hg hext).unique hy

end Papers.arxiv_2412_20835
