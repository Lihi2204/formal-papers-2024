module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Rawat, Haripada Roy, "Fractional
   Hardy's inequality for half-spaces in the Heisenberg group", arXiv:2412.07439v2,
   https://arxiv.org/abs/2412.07439v2, DOI: https://doi.org/10.1016/j.jmaa.2025.129674. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07439.Geometry

/-!
# Half-Spaces, Korányi Boundary Distance, Zero Extension, and Tent Functions in $\mathbb{H}^n$

Formalizes the Korányi boundary distance $\delta_\Omega(\xi)$ (`boundaryDist`, vanishing outside
`Ω`), the horizontal half-space $\mathbb{H}^n_+$ (`halfSpaceX`) where $\delta_{\mathbb{H}^n_+}(\xi)
= x_1$, the vertical half-space $\mathbb{H}^n_{+,t}$ (`halfSpaceT`) where
$\delta_{\mathbb{H}^n_{+,t}}(\xi) \le \sqrt{t}$ with equality along the vertical axis and strict
inequality $\delta_{\mathbb{H}^n_{+,t}}(\xi) < \sqrt{t}$ on the Appendix domain `appendixOmega`
(Equation (4.2)), together with zero-extension `extendZero` / `extendZeroCc` of
`C_c(↥Ω, ℝ)` and the compactly supported $1$-Lipschitz Korányi tent test function `koranyiTent`.

## Main declarations

- `Papers.arxiv_2412_07439.boundaryDist`, `Papers.arxiv_2412_07439.continuous_boundaryDist`
- `Papers.arxiv_2412_07439.halfSpaceX`,
  `Papers.arxiv_2412_07439.infDist_frontier_halfSpaceX_eq_abs`,
  `Papers.arxiv_2412_07439.boundaryDist_halfSpaceX`,
  `Papers.arxiv_2412_07439.boundaryDist_halfSpaceX_eq_max`
- `Papers.arxiv_2412_07439.halfSpaceT`,
  `Papers.arxiv_2412_07439.boundaryDist_halfSpaceT_le_sqrt`,
  `Papers.arxiv_2412_07439.boundaryDist_halfSpaceT_verticalAxis`,
  `Papers.arxiv_2412_07439.boundaryDist_halfSpaceT_le_sum_inv_sq`,
  `Papers.arxiv_2412_07439.appendixOmega`, `Papers.arxiv_2412_07439.appendixOmega_nonempty`,
  `Papers.arxiv_2412_07439.boundaryDist_halfSpaceT_lt_sqrt`
- `Papers.arxiv_2412_07439.extendZero`, `Papers.arxiv_2412_07439.extendZeroCc`,
  `Papers.arxiv_2412_07439.koranyiTent`

## Source correspondence

- `main.tex` (`arXiv:2412.07439v2`):
  - Section 1 (lines 209–219):
    `Papers.arxiv_2412_07439.boundaryDist`, `Papers.arxiv_2412_07439.halfSpaceX`,
    `Papers.arxiv_2412_07439.boundaryDist_halfSpaceX`, `Papers.arxiv_2412_07439.halfSpaceT`,
    `Papers.arxiv_2412_07439.boundaryDist_halfSpaceT_le_sqrt`,
    `Papers.arxiv_2412_07439.boundaryDist_halfSpaceT_verticalAxis`.
  - Section 4, Appendix (Equation (4.2), lines 664–681):
    `Papers.arxiv_2412_07439.boundaryDist_halfSpaceT_le_sum_inv_sq`,
    `Papers.arxiv_2412_07439.appendixOmega`, `Papers.arxiv_2412_07439.appendixOmega_nonempty`,
    `Papers.arxiv_2412_07439.boundaryDist_halfSpaceT_lt_sqrt`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

/-! ### 1. Half-Spaces and Korányi Boundary Distance -/

section HalfSpaces
variable {n : ℕ}

/-- Korányi boundary distance $\delta_\Omega(\xi)$, equal to `Metric.infDist ξ (frontier Ω)` for
`ξ ∈ Ω` and `0` for `ξ ∉ Ω` (vanishing when `frontier Ω = ∅`). -/
noncomputable def boundaryDist (Ω : Set (HeisenbergGroupN n)) (ξ : HeisenbergGroupN n) : ℝ :=
  Ω.indicator (fun η ↦ Metric.infDist η (frontier Ω)) ξ

/-- Definitional unfolding of `boundaryDist`. -/
theorem boundaryDist_def (Ω : Set (HeisenbergGroupN n)) (ξ : HeisenbergGroupN n) :
    boundaryDist Ω ξ = Ω.indicator (fun η ↦ Metric.infDist η (frontier Ω)) ξ := by rfl

@[simp, grind =] theorem boundaryDist_of_mem {Ω : Set (HeisenbergGroupN n)}
    {ξ : HeisenbergGroupN n} (hξ : ξ ∈ Ω) :
    boundaryDist Ω ξ = Metric.infDist ξ (frontier Ω) := Set.indicator_of_mem hξ _

@[simp, grind =] theorem boundaryDist_of_notMem {Ω : Set (HeisenbergGroupN n)}
    {ξ : HeisenbergGroupN n} (hξ : ξ ∉ Ω) :
    boundaryDist Ω ξ = 0 := Set.indicator_of_notMem hξ _

/-- Nonnegativity of `boundaryDist Ω ξ`. -/
theorem boundaryDist_nonneg (Ω : Set (HeisenbergGroupN n)) (ξ : HeisenbergGroupN n) :
    0 ≤ boundaryDist Ω ξ := Set.indicator_nonneg (fun _ _ ↦ Metric.infDist_nonneg) ξ

/-- Continuity of `boundaryDist Ω` on `HeisenbergGroupN n` for any open set `Ω`. -/
theorem continuous_boundaryDist {Ω : Set (HeisenbergGroupN n)} (hΩ : IsOpen Ω) :
    Continuous (boundaryDist Ω) := by
  rw [continuous_iff_continuousAt]; intro ξ
  by_cases hξ : ξ ∈ Ω
  · exact (Metric.continuous_infDist_pt (frontier Ω)).continuousAt.congr
      (Eventually.mono (hΩ.mem_nhds hξ) fun η hη ↦ (boundaryDist_of_mem hη).symm)
  · by_cases hcl : ξ ∈ closure Ω
    · have hfr : ξ ∈ frontier Ω := ⟨hcl, fun hint ↦ hξ (interior_subset hint)⟩
      rw [ContinuousAt, boundaryDist_of_notMem hξ]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [Metric.infDist_zero_of_mem hfr] using
          ((Metric.continuous_infDist_pt (frontier Ω)).continuousAt (x := ξ)).tendsto)
        (boundaryDist_nonneg Ω) fun η ↦ ?_
      by_cases hη : η ∈ Ω
      · rw [boundaryDist_of_mem hη]
      · rw [boundaryDist_of_notMem hη]; exact Metric.infDist_nonneg
    · exact continuousAt_const.congr
        (Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hcl) fun η hη ↦
          (boundaryDist_of_notMem fun hηΩ ↦ hη (subset_closure hηΩ)).symm)

/-- Upper horizontal half-space $\mathbb{H}^n_+ = \{\xi \in \mathbb{H}^n : \xi.x_0 > 0\}$. -/
def halfSpaceX (n : ℕ) [NeZero n] : Set (HeisenbergGroupN n) := {ξ | 0 < ξ.x 0}

/-- Definitional unfolding of `halfSpaceX`. -/
theorem halfSpaceX_def (n : ℕ) [NeZero n] : halfSpaceX n = {ξ | 0 < ξ.x 0} := by rfl

@[simp, grind =] theorem mem_halfSpaceX_iff [NeZero n] {ξ : HeisenbergGroupN n} :
    ξ ∈ halfSpaceX n ↔ 0 < ξ.x 0 := by rfl

/-- `halfSpaceX n` is an open subset of `HeisenbergGroupN n`. -/
theorem isOpen_halfSpaceX [NeZero n] : IsOpen (halfSpaceX n) :=
  isOpen_Ioi.preimage ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp continuous_x)

/-- `halfSpaceX n` is Borel measurable. -/
theorem measurableSet_halfSpaceX [NeZero n] : MeasurableSet (halfSpaceX n) :=
  isOpen_halfSpaceX.measurableSet

/-- `halfSpaceX n` is invariant under positive anisotropic dilations. -/
theorem dilation_mem_halfSpaceX_iff [NeZero n] {r : ℝ} (hr : 0 < r) {ξ : HeisenbergGroupN n} :
    dilation r ξ ∈ halfSpaceX n ↔ ξ ∈ halfSpaceX n := by simp [mul_pos_iff_of_pos_left hr]

/-- Positive anisotropic dilation maps `halfSpaceX n` onto itself. -/
theorem image_dilation_halfSpaceX [NeZero n] {r : ℝ} (hr : 0 < r) :
    dilation r '' halfSpaceX n = halfSpaceX n := by
  ext η; exact ⟨by rintro ⟨ξ, hξ, rfl⟩; exact (dilation_mem_halfSpaceX_iff hr).mpr hξ,
    fun hη ↦ ⟨dilation r⁻¹ η, (dilation_mem_halfSpaceX_iff (inv_pos.mpr hr)).mpr hη,
      by rw [dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one]⟩⟩

/-- Topological boundary of `halfSpaceX n`: `frontier (halfSpaceX n) = {ξ | ξ.x 0 = 0}`. -/
theorem frontier_halfSpaceX [NeZero n] :
    frontier (halfSpaceX n) = {ξ : HeisenbergGroupN n | ξ.x 0 = 0} := by
  have hcont0 : Continuous (fun ξ : HeisenbergGroupN n ↦ ξ.x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp continuous_x
  have hcl : closure (halfSpaceX n) = {ξ : HeisenbergGroupN n | 0 ≤ ξ.x 0} := by
    refine Subset.antisymm
      (closure_minimal (fun _ (hξ : 0 < _) ↦ hξ.le) (isClosed_Ici.preimage hcont0)) fun ξ hξ ↦ ?_
    let γ : ℝ → HeisenbergGroupN n :=
      fun ε ↦ homeomorphProd.symm (ξ.x + ε • EuclideanSpace.single 0 1, ξ.y, ξ.τ)
    have hγ_cont : Continuous γ := homeomorphProd.symm.continuous.comp <|
      (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
    have hγ0 : γ 0 = ξ := by simp [γ]
    refine mem_closure_of_tendsto (hγ0 ▸ hγ_cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [γ, mem_halfSpaceX_iff, homeomorphProd_symm_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
    have : 0 ≤ ξ.x 0 := hξ; linarith
  rw [frontier, hcl, isOpen_halfSpaceX.interior_eq]
  ext ξ; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_halfSpaceX_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.symm.le, h.le⟩⟩

/-- Exact ambient Korányi distance to `frontier (halfSpaceX n)`:
`Metric.infDist ξ (frontier (halfSpaceX n)) = |ξ.x 0|` for every `ξ ∈ HeisenbergGroupN n`. -/
theorem infDist_frontier_halfSpaceX_eq_abs [NeZero n] (ξ : HeisenbergGroupN n) :
    Metric.infDist ξ (frontier (halfSpaceX n)) = |ξ.x 0| := by
  have hne : (frontier (halfSpaceX n)).Nonempty := ⟨1, by simp [frontier_halfSpaceX]⟩
  refine le_antisymm ?_ ?_
  · classical
    let ξ' : HeisenbergGroupN n :=
      ⟨WithLp.toLp 2 (Function.update ξ.x 0 0), ξ.y, ξ.τ + 2 * ξ.x 0 * ξ.y 0⟩
    have hmem : ξ' ∈ frontier (halfSpaceX n) := by simp [frontier_halfSpaceX, ξ']
    have hx_diff : -ξ'.x + ξ.x = EuclideanSpace.single 0 (ξ.x 0) := by
      ext j; rcases eq_or_ne j 0 with rfl | hj <;> simp [ξ', *]
    have hτ_diff : (ξ'⁻¹ * ξ).τ = 0 := by
      have hinner : inner ℝ (ξ.x - ξ'.x) ξ.y = ξ.x 0 * ξ.y 0 := by
        rw [show ξ.x - ξ'.x = -ξ'.x + ξ.x by abel, hx_diff, EuclideanSpace.inner_single_left,
          RCLike.conj_to_real]
      rw [mul_τ, inv_x, inv_y, inv_τ, show ξ'.y = ξ.y from rfl,
        show inner ℝ (-ξ'.x) ξ.y - inner ℝ ξ.x (-ξ.y) = inner ℝ (ξ.x - ξ'.x) ξ.y by
          rw [inner_neg_left, inner_neg_right, inner_sub_left]; ring, hinner]
      dsimp only [ξ']; ring
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    have h4 : dist ξ ξ' ^ 4 = |ξ.x 0| ^ 4 := by
      rw [dist_eq, koranyiNorm_pow_four, mul_x, inv_x, hx_diff, mul_y, inv_y,
        show -ξ'.y + ξ.y = 0 from neg_add_cancel ξ.y, hτ_diff, PiLp.norm_single, norm_zero]
      simp only [Real.norm_eq_abs]; ring
    have hsq : dist ξ ξ' ^ 2 = |ξ.x 0| ^ 2 := by
      nlinarith [sq_nonneg (dist ξ ξ' ^ 2), sq_nonneg (|ξ.x 0| ^ 2)]
    nlinarith [@dist_nonneg _ _ ξ ξ', abs_nonneg (ξ.x 0)]
  · rw [Metric.le_infDist hne]; intro ξ' hξ'
    have hξ'0 : ξ'.x 0 = 0 := by simpa [frontier_halfSpaceX] using hξ'
    have hval : (ξ'⁻¹ * ξ).x 0 = ξ.x 0 := by simp [hξ'0]
    exact (by rw [← hval, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (ξ'⁻¹ * ξ).x 0 :
      |ξ.x 0| ≤ ‖(ξ'⁻¹ * ξ).x‖).trans (norm_x_le_koranyiNorm (ξ'⁻¹ * ξ))

/-- On `halfSpaceX n`, the Korányi boundary distance equals `ξ.x 0`. -/
theorem boundaryDist_halfSpaceX [NeZero n] {ξ : HeisenbergGroupN n} (hξ : ξ ∈ halfSpaceX n) :
    boundaryDist (halfSpaceX n) ξ = ξ.x 0 := by
  rw [boundaryDist_of_mem hξ, infDist_frontier_halfSpaceX_eq_abs, abs_of_pos hξ]

/-- Global formula `boundaryDist (halfSpaceX n) ξ = max 0 (ξ.x 0)` on `HeisenbergGroupN n`. -/
theorem boundaryDist_halfSpaceX_eq_max [NeZero n] (ξ : HeisenbergGroupN n) :
    boundaryDist (halfSpaceX n) ξ = max 0 (ξ.x 0) := by
  by_cases hξ : ξ ∈ halfSpaceX n
  · rw [boundaryDist_halfSpaceX hξ, max_eq_right (mem_halfSpaceX_iff.mp hξ).le]
  · rw [boundaryDist_of_notMem hξ, max_eq_left (not_lt.mp hξ)]

/-- Upper vertical half-space $\mathbb{H}^n_{+,t} = \{\xi \in \mathbb{H}^n : \xi.\tau > 0\}$. -/
def halfSpaceT (n : ℕ) : Set (HeisenbergGroupN n) := {ξ | 0 < ξ.τ}

/-- Definitional unfolding of `halfSpaceT`. -/
theorem halfSpaceT_def (n : ℕ) : halfSpaceT n = {ξ | 0 < ξ.τ} := by rfl

@[simp, grind =] theorem mem_halfSpaceT_iff {ξ : HeisenbergGroupN n} :
    ξ ∈ halfSpaceT n ↔ 0 < ξ.τ := by rfl

/-- `halfSpaceT n` is an open subset of `HeisenbergGroupN n`. -/
theorem isOpen_halfSpaceT : IsOpen (halfSpaceT n) := isOpen_Ioi.preimage continuous_τ

/-- `halfSpaceT n` is Borel measurable. -/
theorem measurableSet_halfSpaceT : MeasurableSet (halfSpaceT n) := isOpen_halfSpaceT.measurableSet

/-- Topological boundary of `halfSpaceT n`: `frontier (halfSpaceT n) = {ξ | ξ.τ = 0}`. -/
theorem frontier_halfSpaceT :
    frontier (halfSpaceT n) = {ξ : HeisenbergGroupN n | ξ.τ = 0} := by
  rw [show halfSpaceT n = homeomorphProd ⁻¹' (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ)) by
    ext; simp [halfSpaceT_def], ← homeomorphProd.preimage_frontier, frontier_univ_prod_eq,
    frontier_univ_prod_eq, frontier_Ioi]
  ext; simp

/-- Global upper bound `boundaryDist (halfSpaceT n) ξ ≤ √ξ.τ` for `0 ≤ ξ.τ`. -/
theorem boundaryDist_halfSpaceT_le_sqrt {ξ : HeisenbergGroupN n} (hξ : 0 ≤ ξ.τ) :
    boundaryDist (halfSpaceT n) ξ ≤ Real.sqrt ξ.τ := by
  rcases hξ.eq_or_lt with h0 | hpos
  · rw [boundaryDist_of_notMem (by simp [← h0]), ← h0, Real.sqrt_zero]
  · rw [boundaryDist_of_mem hpos]
    let ξ' : HeisenbergGroupN n := ⟨ξ.x, ξ.y, 0⟩
    have hmem : ξ' ∈ frontier (halfSpaceT n) := by simp [frontier_halfSpaceT, ξ']
    have hprod : ξ'⁻¹ * ξ = ⟨0, 0, ξ.τ⟩ := by
      ext <;> [simp [ξ']; simp [ξ'];
        (simp only [ξ', mul_τ, inv_x, inv_y, inv_τ, inner_neg_left, inner_neg_right]; ring)]
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    rw [dist_eq, hprod, koranyiNorm_def]; simp [Real.sqrt_sq hpos.le]

/-- Along the nonnegative vertical axis `(0, 0, t)` ($t \ge 0$), the Korányi boundary distance to
`halfSpaceT n` equals `√t`. -/
theorem boundaryDist_halfSpaceT_verticalAxis {t : ℝ} (ht : 0 ≤ t) :
    boundaryDist (halfSpaceT n) ⟨0, 0, t⟩ = Real.sqrt t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · refine le_antisymm (boundaryDist_halfSpaceT_le_sqrt hpos.le) ?_
    rw [boundaryDist_of_mem (show (⟨0, 0, t⟩ : HeisenbergGroupN n) ∈ halfSpaceT n from hpos),
      Metric.le_infDist ⟨1, by simp [frontier_halfSpaceT]⟩]
    intro ξ' hξ'
    have hξ'τ : ξ'.τ = 0 := by simpa [frontier_halfSpaceT] using hξ'
    rw [dist_comm, dist_eq]
    have h1 := abs_τ_le_koranyiNorm_sq ((⟨0, 0, t⟩ : HeisenbergGroupN n)⁻¹ * ξ')
    rw [show ((⟨0, 0, t⟩ : HeisenbergGroupN n)⁻¹ * ξ').τ = -t by simp [hξ'τ],
      abs_neg, abs_of_nonneg hpos.le] at h1
    exact Real.sqrt_le_iff.mpr ⟨koranyiNorm_nonneg _, h1⟩

/-- Off coordinate hyperplanes, `boundaryDist (halfSpaceT n)` is bounded via `∑ (xᵢ⁻² + yᵢ⁻²)`. -/
theorem boundaryDist_halfSpaceT_le_sum_inv_sq [NeZero n] {ξ : HeisenbergGroupN n}
    (hτ : 0 ≤ ξ.τ) (hx : ∀ i, ξ.x i ≠ 0) (hy : ∀ i, ξ.y i ≠ 0) :
    boundaryDist (halfSpaceT n) ξ ≤
      ξ.τ / (4 * n) * Real.sqrt (∑ i : Fin n, (1 / ξ.x i ^ 2 + 1 / ξ.y i ^ 2)) := by
  rcases hτ.eq_or_lt with h0 | hpos
  · rw [boundaryDist_of_notMem (by simp [← h0]), ← h0, zero_div, zero_mul]
  · rw [boundaryDist_of_mem hpos]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    let c : ℝ := ξ.τ / (4 * n)
    let ξ₀ : HeisenbergGroupN n :=
      ⟨WithLp.toLp 2 (fun i ↦ ξ.x i + c / ξ.y i), WithLp.toLp 2 (fun i ↦ ξ.y i - c / ξ.x i), 0⟩
    have hmem : ξ₀ ∈ frontier (halfSpaceT n) := by simp [frontier_halfSpaceT, ξ₀]
    have hprod_τ : (ξ⁻¹ * ξ₀).τ = 0 := by
      rw [mul_τ, inv_x, inv_y, inv_τ, inner_neg_left, inner_neg_right,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      simp only [ξ₀, Pi.star_apply, RCLike.star_def, RCLike.conj_to_real, add_zero]
      rw [← Finset.sum_neg_distrib, sub_neg_eq_add, ← Finset.sum_add_distrib,
        show (∑ i : Fin n, (-((ξ.y i - c / ξ.x i) * ξ.x i) + ξ.y i * (ξ.x i + c / ξ.y i))) =
          ∑ _i : Fin n, 2 * c from Finset.sum_congr rfl fun i _ ↦ by
            have := hx i; have := hy i; field_simp; ring,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [c]; field_simp; ring
    have hnorm_sq : ‖(ξ⁻¹ * ξ₀).x‖ ^ 2 + ‖(ξ⁻¹ * ξ₀).y‖ ^ 2 =
        c ^ 2 * ∑ i : Fin n, (1 / ξ.x i ^ 2 + 1 / ξ.y i ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib,
        Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ξ₀, mul_x, mul_y, inv_x, inv_y, PiLp.add_apply, PiLp.neg_apply,
        Real.norm_eq_abs, sq_abs]; ring
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    rw [dist_comm, dist_eq, koranyiNorm_def, hnorm_sq, hprod_τ]
    have hc_nn : 0 ≤ c := by dsimp [c]; positivity
    have hnn : 0 ≤ c ^ 2 * ∑ i : Fin n, (1 / ξ.x i ^ 2 + 1 / ξ.y i ^ 2) :=
      mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun i _ ↦ by positivity)
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hnn, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc_nn]

/-- The open subset
$\Omega = \{\xi \in \mathbb{H}^n : 0 < \tau < 1,\ |x_i|, |y_i| > 1 / (2\sqrt{2n})\}$
on which $\delta_{\mathbb{H}^n_{+,t}}(\xi) < \sqrt{\tau}$ strictly. -/
def appendixOmega (n : ℕ) : Set (HeisenbergGroupN n) :=
  {ξ | 0 < ξ.τ ∧ ξ.τ < 1 ∧ (∀ i, 1 / (2 * Real.sqrt (2 * n)) < |ξ.x i|) ∧
    (∀ i, 1 / (2 * Real.sqrt (2 * n)) < |ξ.y i|)}

/-- Definitional unfolding of `appendixOmega`. -/
theorem appendixOmega_def (n : ℕ) :
    appendixOmega n = {ξ | 0 < ξ.τ ∧ ξ.τ < 1 ∧
      (∀ i, 1 / (2 * Real.sqrt (2 * n)) < |ξ.x i|) ∧
      (∀ i, 1 / (2 * Real.sqrt (2 * n)) < |ξ.y i|)} := by rfl

@[simp, grind =] theorem mem_appendixOmega_iff {ξ : HeisenbergGroupN n} :
    ξ ∈ appendixOmega n ↔ 0 < ξ.τ ∧ ξ.τ < 1 ∧
      (∀ i, 1 / (2 * Real.sqrt (2 * n)) < |ξ.x i|) ∧
      (∀ i, 1 / (2 * Real.sqrt (2 * n)) < |ξ.y i|) := by rfl

/-- `appendixOmega n` is contained in the upper vertical half-space `halfSpaceT n`. -/
theorem appendixOmega_subset_halfSpaceT : appendixOmega n ⊆ halfSpaceT n :=
  fun _ hξ ↦ hξ.1

/-- For $n \ge 1$, `appendixOmega n` is nonempty. -/
theorem appendixOmega_nonempty [NeZero n] : (appendixOmega n).Nonempty := by
  refine ⟨⟨WithLp.toLp 2 (fun _ ↦ 1), WithLp.toLp 2 (fun _ ↦ 1), 1 / 2⟩, ?_⟩
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * n) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 2 * n)
  have hlt : 1 / (2 * Real.sqrt (2 * n)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact ⟨by norm_num, by norm_num, fun _ ↦ by simpa using hlt, fun _ ↦ by simpa using hlt⟩

/-- On `appendixOmega n`, `boundaryDist (halfSpaceT n) ξ < √ξ.τ` holds strictly. -/
theorem boundaryDist_halfSpaceT_lt_sqrt [NeZero n] {ξ : HeisenbergGroupN n}
    (hξ : ξ ∈ appendixOmega n) :
    boundaryDist (halfSpaceT n) ξ < Real.sqrt ξ.τ := by
  obtain ⟨hτ₀, hτ₁, hx, hy⟩ := hξ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hbd : (0 : ℝ) < 1 / (2 * Real.sqrt (2 * n)) := by positivity
  have hx_ne : ∀ i, ξ.x i ≠ 0 := fun i h0 ↦ by have := hx i; rw [h0, abs_zero] at this; linarith
  have hy_ne : ∀ i, ξ.y i ≠ 0 := fun i h0 ↦ by have := hy i; rw [h0, abs_zero] at this; linarith
  have hterm : ∀ {u : ℝ}, 1 / (2 * Real.sqrt (2 * n)) < |u| → 1 / u ^ 2 < 8 * n := fun {u} hu ↦ by
    have hu_pos : 0 < |u| := hbd.trans hu
    refine (one_div_lt (by positivity) (by rw [← sq_abs]; positivity)).mp ?_
    calc 1 / (8 * (n : ℝ)) = (1 / (2 * Real.sqrt (2 * n))) ^ 2 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ < u ^ 2 := (pow_lt_pow_left₀ hu hbd.le two_ne_zero).trans_eq (sq_abs u)
  have hsum_lt : ∑ i : Fin n, (1 / ξ.x i ^ 2 + 1 / ξ.y i ^ 2) < (4 * (n : ℝ)) ^ 2 :=
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      add_lt_add (hterm (hx i)) (hterm (hy i))).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc boundaryDist (halfSpaceT n) ξ
      ≤ ξ.τ / (4 * n) * Real.sqrt (∑ i : Fin n, (1 / ξ.x i ^ 2 + 1 / ξ.y i ^ 2)) :=
        boundaryDist_halfSpaceT_le_sum_inv_sq hτ₀.le hx_ne hy_ne
    _ < ξ.τ / (4 * n) * (4 * n) :=
        mul_lt_mul_of_pos_left ((Real.sqrt_lt' (by positivity)).mpr hsum_lt) (by positivity)
    _ = ξ.τ := div_mul_cancel₀ ξ.τ (by positivity)
    _ < Real.sqrt ξ.τ := (Real.lt_sqrt hτ₀.le).mpr (by nlinarith)

end HalfSpaces

/-! ### 2. Zero Extension of `C_c(↥Ω, ℝ)` and Korányi Tent Test Function -/

section TestFunctions
variable {n : ℕ}

/-- Zero-extension of `f : C_c(↥Ω, ℝ)` from `Ω` to all of `HeisenbergGroupN n`. -/
noncomputable def extendZero {Ω : Set (HeisenbergGroupN n)} (f : C_c(↥Ω, ℝ)) :
    HeisenbergGroupN n → ℝ := Function.extend Subtype.val f 0

/-- Definitional unfolding of `extendZero`. -/
theorem extendZero_def {Ω : Set (HeisenbergGroupN n)} (f : C_c(↥Ω, ℝ)) :
    extendZero f = Function.extend Subtype.val f 0 := by rfl

@[simp, grind =] theorem extendZero_coe {Ω : Set (HeisenbergGroupN n)} (f : C_c(↥Ω, ℝ)) (x : ↥Ω) :
    extendZero f x = f x := Subtype.val_injective.extend_apply f 0 x

/-- `extendZero f` vanishes at every point outside `Ω`. -/
theorem extendZero_of_notMem {Ω : Set (HeisenbergGroupN n)} (f : C_c(↥Ω, ℝ))
    {ξ : HeisenbergGroupN n} (hξ : ξ ∉ Ω) : extendZero f ξ = 0 :=
  Function.extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ hξ (hx ▸ x.2)

/-- On an open set `Ω`, `extendZero f` is continuous on all of `HeisenbergGroupN n`. -/
theorem continuous_extendZero {Ω : Set (HeisenbergGroupN n)} (hΩ : IsOpen Ω) (f : C_c(↥Ω, ℝ)) :
    Continuous (extendZero f) := f.hasCompactSupport.continuous_extend_zero hΩ f.continuous

/-- `extendZero f` has compact topological support in `HeisenbergGroupN n`. -/
theorem hasCompactSupport_extendZero {Ω : Set (HeisenbergGroupN n)} (f : C_c(↥Ω, ℝ)) :
    HasCompactSupport (extendZero f) := f.hasCompactSupport.extend_zero continuous_subtype_val

/-- The topological support of `extendZero f` is contained in `Ω`. -/
theorem tsupport_extendZero_subset {Ω : Set (HeisenbergGroupN n)} (f : C_c(↥Ω, ℝ)) :
    tsupport (extendZero f) ⊆ Ω :=
  (f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
    (Subtype.coe_image_subset Ω (tsupport f))

/-- Bundled zero-extension `C_c(↥Ω, ℝ) → C_c(HeisenbergGroupN n, ℝ)` for an open subset `Ω`. -/
noncomputable def extendZeroCc {Ω : Set (HeisenbergGroupN n)} (hΩ : IsOpen Ω) (f : C_c(↥Ω, ℝ)) :
    C_c(HeisenbergGroupN n, ℝ) :=
  ⟨⟨extendZero f, continuous_extendZero hΩ f⟩, hasCompactSupport_extendZero f⟩

@[simp, grind =] theorem coe_extendZeroCc {Ω : Set (HeisenbergGroupN n)} (hΩ : IsOpen Ω)
    (f : C_c(↥Ω, ℝ)) : ⇑(extendZeroCc hΩ f) = extendZero f := by rfl

/-- Compactly supported $1$-Lipschitz Korányi tent `ξ ↦ max 0 (R - dist ξ ξ₀)`. -/
noncomputable def koranyiTent (ξ₀ : HeisenbergGroupN n) (R : ℝ) (ξ : HeisenbergGroupN n) : ℝ :=
  max 0 (R - dist ξ ξ₀)

/-- Definitional unfolding of `koranyiTent`. -/
theorem koranyiTent_def (ξ₀ : HeisenbergGroupN n) (R : ℝ) (ξ : HeisenbergGroupN n) :
    koranyiTent ξ₀ R ξ = max 0 (R - dist ξ ξ₀) := by rfl

/-- Nonnegativity of `koranyiTent ξ₀ R`. -/
theorem koranyiTent_nonneg (ξ₀ : HeisenbergGroupN n) (R : ℝ) (ξ : HeisenbergGroupN n) :
    0 ≤ koranyiTent ξ₀ R ξ := le_max_left _ _

/-- Upper bound `koranyiTent ξ₀ R ξ ≤ R` when `0 ≤ R`. -/
theorem koranyiTent_le (ξ₀ : HeisenbergGroupN n) {R : ℝ} (hR : 0 ≤ R) (ξ : HeisenbergGroupN n) :
    koranyiTent ξ₀ R ξ ≤ R := max_le hR (sub_le_self R dist_nonneg)

/-- Value at the center: `koranyiTent ξ₀ R ξ₀ = R` for `0 ≤ R`. -/
theorem koranyiTent_self (ξ₀ : HeisenbergGroupN n) {R : ℝ} (hR : 0 ≤ R) :
    koranyiTent ξ₀ R ξ₀ = R := by simp [koranyiTent_def, hR]

/-- `koranyiTent ξ₀ R` is $1$-Lipschitz with respect to the Korányi metric. -/
theorem lipschitzWith_koranyiTent (ξ₀ : HeisenbergGroupN n) (R : ℝ) :
    LipschitzWith 1 (koranyiTent ξ₀ R) :=
  LipschitzWith.of_dist_le_mul fun ξ η ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, koranyiTent_def, koranyiTent_def]
    refine (abs_max_sub_max_le_max 0 (R - dist ξ ξ₀) 0 (R - dist η ξ₀)).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
      show R - dist ξ ξ₀ - (R - dist η ξ₀) = -(dist ξ ξ₀ - dist η ξ₀) by ring, abs_neg]
    exact abs_dist_sub_le ξ η ξ₀

/-- Continuity of `koranyiTent ξ₀ R` on `HeisenbergGroupN n`. -/
theorem continuous_koranyiTent (ξ₀ : HeisenbergGroupN n) (R : ℝ) :
    Continuous (koranyiTent ξ₀ R) := (lipschitzWith_koranyiTent ξ₀ R).continuous

/-- The topological support of `koranyiTent ξ₀ R` is contained in `Metric.closedBall ξ₀ R`. -/
theorem tsupport_koranyiTent_subset_closedBall (ξ₀ : HeisenbergGroupN n) (R : ℝ) :
    tsupport (koranyiTent ξ₀ R) ⊆ Metric.closedBall ξ₀ R :=
  closure_minimal (fun _ hξ ↦ by
    by_contra hnot; exact hξ (max_eq_left (sub_nonpos.mpr (not_le.mp hnot).le)))
    Metric.isClosed_closedBall

/-- `koranyiTent ξ₀ R` has compact topological support in `HeisenbergGroupN n`. -/
theorem hasCompactSupport_koranyiTent (ξ₀ : HeisenbergGroupN n) (R : ℝ) :
    HasCompactSupport (koranyiTent ξ₀ R) :=
  (isCompact_closedBall ξ₀ R).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_koranyiTent_subset_closedBall ξ₀ R)

/-- Level-comparable subset
$E^*(\xi) = \{\xi' \in E : \frac{1}{2}|f(\xi)| \le |f(\xi')| \le \frac{3}{2}|f(\xi)|\}$
used in the localized Chebyshev estimates on $\mathbb{H}^n_+$ and $\mathbb{H}^n$. -/
def nearLevelSet (f : HeisenbergGroupN n → ℝ) (E : Set (HeisenbergGroupN n))
    (ξ : HeisenbergGroupN n) : Set (HeisenbergGroupN n) :=
  {ξ' ∈ E | |f ξ| / 2 ≤ |f ξ'| ∧ |f ξ'| ≤ 3 / 2 * |f ξ|}

/-- Definitional unfolding of `nearLevelSet`. -/
theorem nearLevelSet_def (f : HeisenbergGroupN n → ℝ) (E : Set (HeisenbergGroupN n))
    (ξ : HeisenbergGroupN n) :
    nearLevelSet f E ξ = {ξ' ∈ E | |f ξ| / 2 ≤ |f ξ'| ∧ |f ξ'| ≤ 3 / 2 * |f ξ|} := by rfl

@[simp, grind =] theorem mem_nearLevelSet_iff {f : HeisenbergGroupN n → ℝ}
    {E : Set (HeisenbergGroupN n)} {ξ ξ' : HeisenbergGroupN n} :
    ξ' ∈ nearLevelSet f E ξ ↔ ξ' ∈ E ∧ |f ξ| / 2 ≤ |f ξ'| ∧ |f ξ'| ≤ 3 / 2 * |f ξ| := by rfl

/-- `nearLevelSet f E ξ` is a subset of `E`. -/
theorem nearLevelSet_subset (f : HeisenbergGroupN n → ℝ) (E : Set (HeisenbergGroupN n))
    (ξ : HeisenbergGroupN n) : nearLevelSet f E ξ ⊆ E := fun _ h ↦ h.1

/-- Borel measurability of `nearLevelSet f E ξ` when `E` and `f` are measurable. -/
theorem measurableSet_nearLevelSet {f : HeisenbergGroupN n → ℝ} {E : Set (HeisenbergGroupN n)}
    (hf : Measurable f) (hE : MeasurableSet E) (ξ : HeisenbergGroupN n) :
    MeasurableSet (nearLevelSet f E ξ) := by
  rw [nearLevelSet_def]
  have habs : Measurable fun η ↦ |f η| := continuous_abs.measurable.comp hf
  exact hE.inter ((measurableSet_le measurable_const habs).inter
    (measurableSet_le habs measurable_const))

end TestFunctions

end Papers.arxiv_2412_07439
