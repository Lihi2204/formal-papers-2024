module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16441.TwoTurnScaling

/-!
# Spatial Two-Turn Reachable Sets, Witnesses, and Euclidean Palm Law (Section 5)

This module defines the genuine two-sided spatial reachable sets on `EuclideanSpace ℝ (Fin 2)`
and proves the exact Euclidean nearest-neighbor law (`eq:FE`) in **Theorem 5.1** of
`arXiv:2411.16441v3`:

1. **Two-Sided Reachable Sets and Inclusions**:
   - `twoTurnPairRelN`, `twoTurnPairReachableSet`, `twoTurnBranchReachableSet`,
     `nearestGatewaySecondStepSet`, `nearestGatewayBranchReachableSet`, and exact inclusions
     $R_{\mathrm{P}} \subseteq R_{\mathrm{G}} \subseteq R_2 \subseteq B(0, t)$.
2. **Joint Measurability Witnesses**:
   - `exists_twoTurnBranchWitness`, `exists_nearestGatewayWitness`, and
     `reachEvent_prob_eq_one_sub_voidEvent`.
3. **Exact Spatial Euclidean Palm Law (`eq:FE`)**:
   - `planarChordLengthENN_closedBall_any`, `theorem5_1_euclideanPalm_survival`, and
     `theorem5_1_euclideanPalm_CDF`.
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Two-Sided Spatial Two-Turn and Nearest-Gateway Reachable Sets -/

private theorem continuous_toLp2 {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ (!₂[f x, g x] : EuclideanSpace ℝ (Fin 2)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- Division-free closed two-sided two-turn geometric relation at non-degeneracy level `n : ℕ`,
permitting both sides of $L_0$ and all non-parallel second lines (including horizontal lines). -/
noncomputable def twoTurnPairRelN (t : ℝ) (n : ℕ) :
    Set (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) :=
  {p |
    let θ₁ := p.1.1.1
    let r₁ := p.1.1.2
    let θ₂ := p.1.2.1
    let r₂ := p.1.2.2
    let z := p.2
    let c₁ := cos θ₁
    let s₁₂ := sin (θ₂ - θ₁)
    let P₀ : EuclideanSpace ℝ (Fin 2) := !₂[r₁ * s₁₂, 0]
    let P₁₂ : EuclideanSpace ℝ (Fin 2) :=
      !₂[c₁ * (r₁ * sin θ₂ - r₂ * sin θ₁), c₁ * (r₂ * cos θ₁ - r₁ * cos θ₂)]
    let P_z : EuclideanSpace ℝ (Fin 2) := (c₁ * s₁₂) • z
    z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t ∧
      z 0 * cos θ₂ + z 1 * sin θ₂ = r₂ ∧
      1 / ((n : ℝ) + 1) ≤ |c₁| ∧
      1 / ((n : ℝ) + 1) ≤ |s₁₂| ∧
      ‖P₀‖ + dist P₀ P₁₂ + dist P₁₂ P_z ≤ t * |c₁ * s₁₂|}

theorem twoTurnPairRelN_mem_closedBall {t : ℝ} {n : ℕ} {q₁ q₂ : ℝ × ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (h : ((q₁, q₂), z) ∈ twoTurnPairRelN t n) :
    z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t := by
  unfold twoTurnPairRelN at h; exact h.1

theorem twoTurnPairRelN_mem_line {t : ℝ} {n : ℕ} {q₁ q₂ : ℝ × ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (h : ((q₁, q₂), z) ∈ twoTurnPairRelN t n) :
    z ∈ Geometry.planarLineCarrier q₂.1 q₂.2 := by
  unfold twoTurnPairRelN at h; exact Geometry.mem_planarLineCarrier_iff.mpr h.2.1

theorem twoTurnPairRelN_cos_ge {t : ℝ} {n : ℕ} {q₁ q₂ : ℝ × ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (h : ((q₁, q₂), z) ∈ twoTurnPairRelN t n) :
    1 / ((n : ℝ) + 1) ≤ |cos q₁.1| := by
  unfold twoTurnPairRelN at h; exact h.2.2.1

theorem twoTurnPairRelN_sin_ge {t : ℝ} {n : ℕ} {q₁ q₂ : ℝ × ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (h : ((q₁, q₂), z) ∈ twoTurnPairRelN t n) :
    1 / ((n : ℝ) + 1) ≤ |sin (q₂.1 - q₁.1)| := by
  unfold twoTurnPairRelN at h; exact h.2.2.2.1

theorem isClosed_twoTurnPairRelN (t : ℝ) (n : ℕ) : IsClosed (twoTurnPairRelN t n) := by
  unfold twoTurnPairRelN
  let P₀ : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ !₂[p.1.1.2 * sin (p.1.2.1 - p.1.1.1), 0]
  let P₁₂ : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ !₂[cos p.1.1.1 * (p.1.1.2 * sin p.1.2.1 - p.1.2.2 * sin p.1.1.1),
      cos p.1.1.1 * (p.1.2.2 * cos p.1.1.1 - p.1.1.2 * cos p.1.2.1)]
  let P_z : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (cos p.1.1.1 * sin (p.1.2.1 - p.1.1.1)) • p.2
  have hP₀ : Continuous P₀ := continuous_toLp2 (by fun_prop) continuous_const
  have hP₁₂ : Continuous P₁₂ := continuous_toLp2 (by fun_prop) (by fun_prop)
  have hP_z : Continuous P_z :=
    (by fun_prop : Continuous fun p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) ↦
      cos p.1.1.1 * sin (p.1.2.1 - p.1.1.1)).smul continuous_snd
  have h1 : IsClosed {p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) |
      p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t} :=
    Metric.isClosed_closedBall.preimage continuous_snd
  have h2 : IsClosed {p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) |
      p.2 0 * cos p.1.2.1 + p.2 1 * sin p.1.2.1 = p.1.2.2} :=
    isClosed_eq
      (by fun_prop : Continuous fun p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) ↦
        p.2 0 * cos p.1.2.1 + p.2 1 * sin p.1.2.1)
      (by fun_prop : Continuous fun p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) ↦ p.1.2.2)
  have h3 : IsClosed {p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) |
      1 / ((n : ℝ) + 1) ≤ |cos p.1.1.1|} :=
    isClosed_le continuous_const
      (by fun_prop : Continuous fun p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) ↦
        |cos p.1.1.1|)
  have h4 : IsClosed {p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) |
      1 / ((n : ℝ) + 1) ≤ |sin (p.1.2.1 - p.1.1.1)|} :=
    isClosed_le continuous_const
      (by fun_prop : Continuous fun p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) ↦
        |sin (p.1.2.1 - p.1.1.1)|)
  have h5 : IsClosed {p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) |
      ‖P₀ p‖ + dist (P₀ p) (P₁₂ p) + dist (P₁₂ p) (P_z p) ≤
        t * |cos p.1.1.1 * sin (p.1.2.1 - p.1.1.1)|} :=
    isClosed_le
      ((continuous_norm.comp hP₀).add (hP₀.dist hP₁₂) |>.add (hP₁₂.dist hP_z))
      (by fun_prop : Continuous fun p : (((ℝ × ℝ) × (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) ↦
        t * |cos p.1.1.1 * sin (p.1.2.1 - p.1.1.1)|)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- Exact two-sided two-turn path-length characterization of `twoTurnPairRelN t n`. -/
theorem mem_twoTurnPairRelN_iff {t : ℝ} {n : ℕ} {q₁ q₂ : ℝ × ℝ}
    {z : EuclideanSpace ℝ (Fin 2)}
    (hc₁ : 1 / ((n : ℝ) + 1) ≤ |cos q₁.1|)
    (hs₁₂ : 1 / ((n : ℝ) + 1) ≤ |sin (q₂.1 - q₁.1)|)
    (hmem : z ∈ Geometry.planarLineCarrier q₂.1 q₂.2) :
    ((q₁, q₂), z) ∈ twoTurnPairRelN t n ↔
      |xAxisIntersectionCoord q₁.1 q₁.2| +
        dist (xAxisEmbed (xAxisIntersectionCoord q₁.1 q₁.2))
          (lineIntersection q₁.1 q₁.2 q₂.1 q₂.2) +
        dist (lineIntersection q₁.1 q₁.2 q₂.1 q₂.2) z ≤ t := by
  have hcos1_ne : cos q₁.1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hc₁)
  have hsin_ne : sin (q₂.1 - q₁.1) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hs₁₂)
  let k : ℝ := cos q₁.1 * sin (q₂.1 - q₁.1)
  have hk_pos : 0 < |k| := abs_pos.mpr (mul_ne_zero hcos1_ne hsin_ne)
  let s₁ := xAxisIntersectionCoord q₁.1 q₁.2
  let I₁ := xAxisEmbed s₁
  let I₁₂ := lineIntersection q₁.1 q₁.2 q₂.1 q₂.2
  let P₀ : EuclideanSpace ℝ (Fin 2) := !₂[q₁.2 * sin (q₂.1 - q₁.1), 0]
  let P₁₂ : EuclideanSpace ℝ (Fin 2) :=
    !₂[cos q₁.1 * (q₁.2 * sin q₂.1 - q₂.2 * sin q₁.1),
      cos q₁.1 * (q₂.2 * cos q₁.1 - q₁.2 * cos q₂.1)]
  have hP₀ : P₀ = k • I₁ := by
    ext i; fin_cases i <;> dsimp [P₀, I₁, s₁, k]
    · rw [xAxisEmbed_apply_zero, xAxisIntersectionCoord_def]; field_simp [hcos1_ne]
    · rw [xAxisEmbed_apply_one, mul_zero]
  have hP₁₂ : P₁₂ = k • I₁₂ := by
    ext i; fin_cases i <;> dsimp [P₁₂, I₁₂, k]
    · rw [lineIntersection_apply_zero]; field_simp [hsin_ne]
    · rw [lineIntersection_apply_one]; field_simp [hsin_ne]
  have hI₁_norm : dist (0 : EuclideanSpace ℝ (Fin 2)) I₁ = |s₁| := by
    dsimp [I₁]
    rw [← xAxisEmbed_zero, isometry_xAxisEmbed.dist_eq, Real.dist_eq, zero_sub, abs_neg]
  have hnorm_P₀ : ‖P₀‖ = |k| * |s₁| := by
    rw [hP₀, norm_smul, Real.norm_eq_abs, ← dist_zero_left, hI₁_norm]
  have hdist01 : dist P₀ P₁₂ = |k| * dist I₁ I₁₂ := by
    rw [hP₀, hP₁₂, dist_smul₀, Real.norm_eq_abs]
  have hdist12 : dist P₁₂ (k • z) = |k| * dist I₁₂ z := by
    rw [hP₁₂, dist_smul₀, Real.norm_eq_abs]
  unfold twoTurnPairRelN; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨_, _, _, _, hlen⟩
    change ‖P₀‖ + dist P₀ P₁₂ + dist P₁₂ (k • z) ≤ t * |k| at hlen
    rw [hnorm_P₀, hdist01, hdist12, ← mul_add, ← mul_add, mul_comm t |k|] at hlen
    exact le_of_mul_le_mul_left hlen hk_pos
  · intro hlen
    have hball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖z‖ = dist (0 : EuclideanSpace ℝ (Fin 2)) z := (dist_zero_left z).symm
        _ ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) I₁ + dist I₁ z := dist_triangle _ _ _
        _ ≤ |s₁| + (dist I₁ I₁₂ + dist I₁₂ z) := by rw [hI₁_norm]; linarith [dist_triangle I₁ I₁₂ z]
        _ ≤ t := by dsimp [s₁, I₁, I₁₂]; linarith
    refine ⟨hball, Geometry.mem_planarLineCarrier_iff.mp hmem, hc₁, hs₁₂, ?_⟩
    change ‖P₀‖ + dist P₀ P₁₂ + dist P₁₂ (k • z) ≤ t * |k|
    rw [hnorm_P₀, hdist01, hdist12, ← mul_add, ← mul_add, mul_comm t |k|]
    exact mul_le_mul_of_nonneg_left hlen hk_pos.le

/-- Genuine two-sided spatial two-turn pair reachable set along pairs `(q₁, q₂)` of branch lines
of `μ_L` within budget `t` from the origin. -/
def twoTurnPairReachableSet (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ n : ℕ, ∃ q₁ ∈ singleTurnBox t, ∃ q₂ ∈ singleTurnBox t,
    1 ≤ μ_L {q₁} ∧ 1 ≤ μ_L {q₂} ∧ ((q₁, q₂), z) ∈ twoTurnPairRelN t n}

/-- Full two-sided spatial at-most-two-turn branch reachable set corresponding to $D_2$
(`arXiv:2411.16441v3`, eq. `eq:Dtwo`). -/
def twoTurnBranchReachableSet (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  singleTurnBranchReachableSet t μ_L ∪ twoTurnPairReachableSet t μ_L

/-- Second-step nearest-gateway reachable set: points reachable in two turns via a first-turn
gateway line `q₁` of `μ_L` with `μ_L (strictCloserSet q₁) = 0`. -/
def nearestGatewaySecondStepSet (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ n : ℕ, ∃ q₁ ∈ singleTurnBox t, ∃ q₂ ∈ singleTurnBox t,
    1 ≤ μ_L {q₁} ∧ 1 ≤ μ_L {q₂} ∧ μ_L (strictCloserSet q₁) = 0 ∧
      ((q₁, q₂), z) ∈ twoTurnPairRelN t n}

theorem mem_nearestGatewaySecondStepSet_iff {t : ℝ} {μ_L : Measure (ℝ × ℝ)}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ nearestGatewaySecondStepSet t μ_L ↔
      ∃ n : ℕ, ∃ q₁ ∈ singleTurnBox t, ∃ q₂ ∈ singleTurnBox t,
        1 ≤ μ_L {q₁} ∧ 1 ≤ μ_L {q₂} ∧ μ_L (strictCloserSet q₁) = 0 ∧
          ((q₁, q₂), z) ∈ twoTurnPairRelN t n := by
  unfold nearestGatewaySecondStepSet; rfl

/-- Genuine spatial nearest-gateway reachable set corresponding to $D_{\mathrm{G}}$
(`arXiv:2411.16441v3`, Section 5.1). -/
def nearestGatewayBranchReachableSet (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  singleTurnBranchReachableSet t μ_L ∪ nearestGatewaySecondStepSet t μ_L

theorem nearestGatewayBranchReachableSet_eq_union (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    nearestGatewayBranchReachableSet t μ_L =
      singleTurnBranchReachableSet t μ_L ∪ nearestGatewaySecondStepSet t μ_L := by
  unfold nearestGatewayBranchReachableSet; rfl

theorem singleTurnBranchReachableSet_subset_nearestGateway (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    singleTurnBranchReachableSet t μ_L ⊆ nearestGatewayBranchReachableSet t μ_L := by
  rw [nearestGatewayBranchReachableSet_eq_union]; exact subset_union_left

theorem nearestGatewayBranchReachableSet_subset_twoTurn (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    nearestGatewayBranchReachableSet t μ_L ⊆ twoTurnBranchReachableSet t μ_L := by
  unfold nearestGatewayBranchReachableSet twoTurnBranchReachableSet
    nearestGatewaySecondStepSet twoTurnPairReachableSet
  refine union_subset_union_right _ ?_
  rintro z ⟨n, q₁, hq₁, q₂, hq₂, hm₁, hm₂, _, hrel⟩
  exact ⟨n, q₁, hq₁, q₂, hq₂, hm₁, hm₂, hrel⟩

theorem twoTurnBranchReachableSet_subset_closedBall (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    twoTurnBranchReachableSet t μ_L ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t := by
  unfold twoTurnBranchReachableSet twoTurnPairReachableSet
  refine union_subset (singleTurnBranchReachableSet_subset_closedBall t μ_L) ?_
  rintro z ⟨_, _, _, _, _, _, _, hrel⟩; exact twoTurnPairRelN_mem_closedBall hrel

/-- Spatial two-turn void event $\{D_2 > t\}$ on a typical-point PLCP. -/
def twoTurnVoidEvent {Ω : Type*} (t : ℝ) (Φ_L : Ω → Measure (ℝ × ℝ))
    (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (Φ_x : Ω → Measure ℝ) : Set Ω :=
  {ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_branches ω (twoTurnBranchReachableSet t (Φ_L ω)) = 0}

/-- Spatial two-turn reach event $\{D_2 \le t\}$ on a typical-point PLCP. -/
def twoTurnReachEvent {Ω : Type*} (t : ℝ) (Φ_L : Ω → Measure (ℝ × ℝ))
    (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (Φ_x : Ω → Measure ℝ) : Set Ω :=
  {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_branches ω (twoTurnBranchReachableSet t (Φ_L ω)) ≠ 0}

theorem twoTurnReachEvent_eq {Ω : Type*} (t : ℝ) (Φ_L : Ω → Measure (ℝ × ℝ))
    (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (Φ_x : Ω → Measure ℝ) :
    twoTurnReachEvent t Φ_L Φ_branches Φ_x =
      {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_branches ω (twoTurnBranchReachableSet t (Φ_L ω)) ≠ 0} := by
  unfold twoTurnReachEvent; rfl

/-- Spatial nearest-gateway void event $\{D_{\mathrm{G}} > t\}$ on a typical-point PLCP. -/
def nearestGatewayVoidEvent {Ω : Type*} (t : ℝ) (Φ_L : Ω → Measure (ℝ × ℝ))
    (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (Φ_x : Ω → Measure ℝ) : Set Ω :=
  {ω | Φ_x ω (Icc (-t) t) = 0} ∩
    {ω | Φ_branches ω (nearestGatewayBranchReachableSet t (Φ_L ω)) = 0}

theorem nearestGatewayVoidEvent_eq {Ω : Type*} (t : ℝ) (Φ_L : Ω → Measure (ℝ × ℝ))
    (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (Φ_x : Ω → Measure ℝ) :
    nearestGatewayVoidEvent t Φ_L Φ_branches Φ_x =
      {ω | Φ_x ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (nearestGatewayBranchReachableSet t (Φ_L ω)) = 0} := by
  unfold nearestGatewayVoidEvent; rfl

/-- Spatial nearest-gateway reach event $\{D_{\mathrm{G}} \le t\}$ on a typical-point PLCP. -/
def nearestGatewayReachEvent {Ω : Type*} (t : ℝ) (Φ_L : Ω → Measure (ℝ × ℝ))
    (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (Φ_x : Ω → Measure ℝ) : Set Ω :=
  {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨
    Φ_branches ω (nearestGatewayBranchReachableSet t (Φ_L ω)) ≠ 0}

theorem nearestGatewayReachEvent_eq {Ω : Type*} (t : ℝ) (Φ_L : Ω → Measure (ℝ × ℝ))
    (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (Φ_x : Ω → Measure ℝ) :
    nearestGatewayReachEvent t Φ_L Φ_branches Φ_x =
      {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (nearestGatewayBranchReachableSet t (Φ_L ω)) ≠ 0} := by
  unfold nearestGatewayReachEvent; rfl

theorem ae_singleTurnBox_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    (hPLP : IsPlanarPoissonLineProcess P Φ_L lam) (t : ℝ) :
    ∀ᵐ ω ∂P, Φ_L ω (singleTurnBox t) < ∞ := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  filter_upwards [hPLP.ae_isSimple_full] with ω hω
  exact (measure_mono (by
    rw [singleTurnBox_def]; exact prod_mono le_rfl (Icc_subset_Icc (by linarith) hn))).trans_lt
      (hω.2.2.2.2.2 n)

/-- Joint measurability witness for `twoTurnBranchReachableSet t μ` inside `closedBall 0 t`. -/
theorem exists_twoTurnBranchWitness (t : ℝ) :
    ∃ E : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E ∧
      E ⊆ univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t ∧
      ∀ (μ : Measure (ℝ × ℝ)), μ (singleTurnBox t) < ∞ →
        twoTurnBranchReachableSet t μ = {z | (μ, z) ∈ E} := by
  obtain ⟨E₁, hE₁, hE₁_iff⟩ :=
    exists_measurableSet_compactClosedWitness (isCompact_singleTurnBox t)
      (isClosed_singleTurnBranchRel t)
  have hex : ∀ n : ℕ, ∃ Eₙ : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)),
      MeasurableSet Eₙ ∧
      ∀ (μ : Measure (ℝ × ℝ)) (z : EuclideanSpace ℝ (Fin 2)),
        μ (singleTurnBox t) < ∞ → μ (singleTurnBox t) < ∞ →
        ((μ, z) ∈ Eₙ ↔ ∃ q₁ ∈ singleTurnBox t, ∃ q₂ ∈ singleTurnBox t,
          1 ≤ μ {q₁} ∧ 1 ≤ μ {q₂} ∧ ((q₁, q₂), z) ∈ twoTurnPairRelN t n) :=
    fun n ↦ exists_measurableSet_compactClosedWitnessPair (isCompact_singleTurnBox t)
      (isCompact_singleTurnBox t) (isClosed_twoTurnPairRelN t n)
  choose E₂ hE₂ hE₂_iff using hex
  let E := (E₁ ∪ ⋃ n : ℕ, E₂ n) ∩ (univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t)
  refine ⟨E, (hE₁.union (MeasurableSet.iUnion hE₂)).inter
    (MeasurableSet.univ.prod measurableSet_closedBall), inter_subset_right, fun μ hμ ↦ ?_⟩
  ext z; constructor
  · intro hz
    refine ⟨?_, mem_univ _, twoTurnBranchReachableSet_subset_closedBall t μ hz⟩
    unfold twoTurnBranchReachableSet twoTurnPairReachableSet at hz
    rcases hz with hz1 | ⟨n, q₁, hq₁, q₂, hq₂, hm₁, hm₂, hrel⟩
    · rw [singleTurnBranchReachableSet_def] at hz1
      exact Or.inl ((hE₁_iff μ z hμ).mpr hz1)
    · exact Or.inr (mem_iUnion.mpr ⟨n, (hE₂_iff n μ z hμ hμ).mpr ⟨q₁, hq₁, q₂, hq₂, hm₁, hm₂,
      hrel⟩⟩)
  · rintro ⟨hz1 | hz2, _⟩
    · unfold twoTurnBranchReachableSet
      exact Or.inl (by rw [singleTurnBranchReachableSet_def]; exact (hE₁_iff μ z hμ).mp hz1)
    · unfold twoTurnBranchReachableSet twoTurnPairReachableSet
      obtain ⟨n, hzn⟩ := mem_iUnion.mp hz2
      exact Or.inr ⟨n, (hE₂_iff n μ z hμ hμ).mp hzn⟩

/-- Joint measurability witness for `nearestGatewayBranchReachableSet t μ` inside `closedBall 0 t`,
valid for EVERY integer-valued measure `μ` finite on `singleTurnBox t`. -/
theorem exists_nearestGatewayWitness (t : ℝ) :
    ∃ E : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E ∧
      E ⊆ univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t ∧
      ∀ (μ : Measure (ℝ × ℝ)), μ.IsIntegerValued → μ (singleTurnBox t) < ∞ →
        nearestGatewayBranchReachableSet t μ = {z | (μ, z) ∈ E} := by
  obtain ⟨E₁, hE₁, hE₁_iff⟩ :=
    exists_measurableSet_compactClosedWitness (isCompact_singleTurnBox t)
      (isClosed_singleTurnBranchRel t)
  have hexBase : ∀ n : ℕ, ∃ Eₙ : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)),
      MeasurableSet Eₙ ∧
      ∀ (μ : Measure (ℝ × ℝ)) (z : EuclideanSpace ℝ (Fin 2)),
        μ (singleTurnBox t) < ∞ → μ (singleTurnBox t) < ∞ →
        ((μ, z) ∈ Eₙ ↔ ∃ q₁ ∈ singleTurnBox t, ∃ q₂ ∈ singleTurnBox t,
          1 ≤ μ {q₁} ∧ 1 ≤ μ {q₂} ∧ ((q₁, q₂), z) ∈ twoTurnPairRelN t n) :=
    fun n ↦ exists_measurableSet_compactClosedWitnessPair (isCompact_singleTurnBox t)
      (isCompact_singleTurnBox t) (isClosed_twoTurnPairRelN t n)
  choose Ebase hEbase hEbase_iff using hexBase
  have hexRat : ∀ (n : ℕ) (r : ℚ), ∃ Eₙᵣ : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)),
      MeasurableSet Eₙᵣ ∧
      ∀ (μ : Measure (ℝ × ℝ)) (z : EuclideanSpace ℝ (Fin 2)),
        μ (singleTurnBox t) < ∞ → μ (singleTurnBox t) < ∞ →
        ((μ, z) ∈ Eₙᵣ ↔ ∃ q₁ ∈ singleTurnBox t, ∃ q₂ ∈ singleTurnBox t,
          1 ≤ μ {q₁} ∧ 1 ≤ μ {q₂} ∧
          ((q₁, q₂), z) ∈ twoTurnPairRelN t n ∩ {p | |p.1.1.2| ≤ (r : ℝ) * |cos p.1.1.1|}) :=
    fun n r ↦ exists_measurableSet_compactClosedWitnessPair (isCompact_singleTurnBox t)
      (isCompact_singleTurnBox t)
      ((isClosed_twoTurnPairRelN t n).inter (isClosed_le (by fun_prop) (by fun_prop)))
  choose Erat hErat hErat_iff using hexRat
  let E_G2 (n : ℕ) : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :=
    Ebase n ∩ ⋂ r : ℚ, ({μ : Measure (ℝ × ℝ) | μ (hitOpenBall (r : ℝ)) = 0} ×ˢ univ ∪ Erat n r)
  have hE_G2 : ∀ n, MeasurableSet (E_G2 n) := fun n ↦
    (hEbase n).inter (MeasurableSet.iInter fun r ↦
      (((Measure.measurable_coe (measurableSet_hitOpenBall (r : ℝ)))
          (measurableSet_singleton 0)).prod MeasurableSet.univ).union (hErat n r))
  let E := (E₁ ∪ ⋃ n : ℕ, E_G2 n) ∩ (univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t)
  refine ⟨E, (hE₁.union (MeasurableSet.iUnion hE_G2)).inter
    (MeasurableSet.univ.prod measurableSet_closedBall), inter_subset_right, fun μ hint hμ ↦ ?_⟩
  ext z; constructor
  · intro hz
    refine ⟨?_, mem_univ _,
      (nearestGatewayBranchReachableSet_subset_twoTurn t μ |>.trans
        (twoTurnBranchReachableSet_subset_closedBall t μ)) hz⟩
    rw [nearestGatewayBranchReachableSet_eq_union] at hz
    rcases hz with hz1 | hz2
    · rw [singleTurnBranchReachableSet_def] at hz1
      exact Or.inl ((hE₁_iff μ z hμ).mpr hz1)
    · rw [mem_nearestGatewaySecondStepSet_iff] at hz2
      obtain ⟨n, q₁, hq₁, q₂, hq₂, hm₁, hm₂, hclose, hrel⟩ := hz2
      right
      refine mem_iUnion.mpr ⟨n, (hEbase_iff n μ z hμ hμ).mpr ⟨q₁, hq₁, q₂, hq₂, hm₁, hm₂, hrel⟩,
        mem_iInter.mpr fun r ↦ ?_⟩
      by_cases hr0 : μ (hitOpenBall (r : ℝ)) = 0
      · exact Or.inl ⟨hr0, mem_univ _⟩
      · right
        refine (hErat_iff n r μ z hμ hμ).mpr ⟨q₁, hq₁, q₂, hq₂, hm₁, hm₂, hrel, ?_⟩
        have hc₁ : cos q₁.1 ≠ 0 :=
          abs_pos.mp (lt_of_lt_of_le (by positivity) (twoTurnPairRelN_cos_ge hrel))
        have hle : |xAxisIntersectionCoord q₁.1 q₁.2| ≤ (r : ℝ) := by
          by_contra hlt; push Not at hlt
          exact hr0 (measure_mono_null (fun x hx ↦ by
            rw [strictCloserSet_eq_iUnion_rat hc₁]; exact mem_iUnion₂.mpr ⟨r, hlt, hx⟩) hclose)
        rwa [xAxisIntersectionCoord_def, abs_div, div_le_iff₀ (abs_pos.mpr hc₁)] at hle
  · rintro ⟨hz1 | hz2, _⟩
    · rw [nearestGatewayBranchReachableSet_eq_union]
      exact Or.inl (by rw [singleTurnBranchReachableSet_def]; exact (hE₁_iff μ z hμ).mp hz1)
    · rw [nearestGatewayBranchReachableSet_eq_union]
      right; rw [mem_nearestGatewaySecondStepSet_iff]
      obtain ⟨n, hbase, hrat⟩ := mem_iUnion.mp hz2
      obtain ⟨q₁₀, hq₁₀, q₂₀, hq₂₀, hm₁₀, hm₂₀, hrel₀⟩ := (hEbase_iff n μ z hμ hμ).mp hbase
      have hfin_A := positiveSingletons_inter_finite_of_lt_top hint hμ
      let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
        {p | p.1 ∈ μ.positiveSingletons ∩ singleTurnBox t ∧
          p.2 ∈ μ.positiveSingletons ∩ singleTurnBox t ∧ (p, z) ∈ twoTurnPairRelN t n}
      have hS_fin : S.Finite := (hfin_A.prod hfin_A).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
      have hpos_of_le (q : ℝ × ℝ) (h1 : 1 ≤ μ {q}) : q ∈ μ.positiveSingletons := by
        rw [Measure.mem_positiveSingletons_iff]
        intro h0; rw [h0] at h1; exact absurd h1 (by norm_num)
      have hS_ne : S.Nonempty := ⟨(q₁₀, q₂₀), ⟨hpos_of_le q₁₀ hm₁₀, hq₁₀⟩,
        ⟨hpos_of_le q₂₀ hm₂₀, hq₂₀⟩, hrel₀⟩
      obtain ⟨⟨q₁, q₂⟩, hmem_fin, hmin_fin⟩ :=
        Finset.exists_min_image hS_fin.toFinset
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |xAxisIntersectionCoord p.1.1 p.1.2|)
          (hS_fin.toFinset_nonempty.mpr hS_ne)
      have hmem_min : (q₁, q₂) ∈ S := hS_fin.mem_toFinset.mp hmem_fin
      have hmin : ∀ p ∈ S,
          |xAxisIntersectionCoord q₁.1 q₁.2| ≤ |xAxisIntersectionCoord p.1.1 p.1.2| :=
        fun p hp ↦ hmin_fin p (hS_fin.mem_toFinset.mpr hp)
      have hm₁ := hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hmem_min.1.1)
      have hm₂ := hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hmem_min.2.1.1)
      have hc₁ : cos q₁.1 ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le (by positivity) (twoTurnPairRelN_cos_ge hmem_min.2.2))
      have hclose : μ (strictCloserSet q₁) = 0 := by
        rw [strictCloserSet_eq_iUnion_rat hc₁, measure_iUnion_null_iff]
        intro r; rw [measure_iUnion_null_iff]; intro hr; by_contra hrne
        rcases mem_iInter.mp hrat r with ⟨hr0, _⟩ | hEr
        · exact hrne hr0
        · obtain ⟨p₁, hp₁, p₂, hp₂, hmp₁, hmp₂, hprel, hpbound⟩ :=
            (hErat_iff n r μ z hμ hμ).mp hEr
          have hcp₁ : cos p₁.1 ≠ 0 :=
            abs_pos.mp (lt_of_lt_of_le (by positivity) (twoTurnPairRelN_cos_ge hprel))
          have hple : |xAxisIntersectionCoord p₁.1 p₁.2| ≤ (r : ℝ) := by
            rwa [xAxisIntersectionCoord_def, abs_div, div_le_iff₀ (abs_pos.mpr hcp₁)]
          linarith [hmin (p₁, p₂) ⟨⟨hpos_of_le p₁ hmp₁, hp₁⟩, ⟨hpos_of_le p₂ hmp₂, hp₂⟩, hprel⟩]
      exact ⟨n, q₁, hmem_min.1.2, q₂, hmem_min.2.1.2, hm₁, hm₂, hclose, hmem_min.2.2⟩

theorem reachEvent_prob_eq_one_sub_voidEvent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x)
    (R : Measure (ℝ × ℝ) → Set (EuclideanSpace ℝ (Fin 2)))
    {E : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E)
    (hEB : E ⊆ univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t)
    (hfin_B : ∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t) < ∞)
    (hae_set : ∀ᵐ ω ∂P, R (Φ_L ω) = {z | (Φ_L ω, z) ∈ E}) :
    P.real {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_branches ω (R (Φ_L ω)) ≠ 0} =
      1 - P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_branches ω (R (Φ_L ω)) = 0}) := by
  have := h.isProbabilityMeasure
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  let S_x : Set (Measure ℝ) := {η | η (Icc (-t) t) = 0}
  have hSx_meas : MeasurableSet S_x :=
    (Measure.measurable_coe measurableSet_Icc) (measurableSet_singleton 0)
  let evalB (p : Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
    if p.2.restrict B univ < ∞ then (p.2.restrict B) {z | (p.1, z) ∈ E} else 0
  have hm_eval : Measurable evalB :=
    (measurable_finEval_set E hE).comp
      (measurable_fst.prodMk ((Measure.measurable_restrict_const hB).comp measurable_snd))
  let S_b : Set (Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2))) := {p | evalB p = 0}
  let A_void : Set Ω := Φ_x ⁻¹' S_x ∩ (fun ω ↦ (Φ_L ω, Φ_branches ω)) ⁻¹' S_b
  have hA_meas : MeasurableSet A_void :=
    (h.isLinePointProcess.measurable hSx_meas).inter
      ((h.isPlanarPoissonLineProcess.measurable.prodMk h.isDirectedPoisson.measurable_left)
        (hm_eval (measurableSet_singleton 0)))
  have hNB_lt : ∀ᵐ ω ∂P, Φ_branches ω B < ∞ := by
    have hlt := (h.isDirectedPoisson.isCoxProcess.restrict hB).ae_lt_top .univ
      (hfin_B.mono fun ω hω ↦ by simpa [Measure.restrict_apply_univ] using hω)
    exact hlt.mono fun ω hω ↦ by simpa [Measure.restrict_apply_univ] using hω
  have hae_A :
      ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_branches ω (R (Φ_L ω)) = 0} : Set Ω) =ᵐ[P]
        A_void := by
    filter_upwards [hae_set, hNB_lt] with ω hω_set hω_B
    have hω' : (Φ_branches ω).restrict B univ < ∞ := by
      simpa [Measure.restrict_apply_univ] using hω_B
    have hsub_B : {z | (Φ_L ω, z) ∈ E} ⊆ B := fun z hz ↦ (hEB hz).2
    have hmeas_Eω : MeasurableSet {z | (Φ_L ω, z) ∈ E} := measurable_prodMk_left hE
    have hev_b : (Φ_branches ω (R (Φ_L ω)) = 0) ↔ (evalB (Φ_L ω, Φ_branches ω) = 0) := by
      rw [hω_set]
      dsimp only [evalB]
      simp only [hω', ↓reduceIte]
      rw [Measure.restrict_apply hmeas_Eω, inter_eq_left.mpr hsub_B]
    simp [A_void, S_x, S_b, hev_b]
  have hae_compl :
      ({ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_branches ω (R (Φ_L ω)) ≠ 0} : Set Ω) =ᵐ[P] A_voidᶜ := by
    filter_upwards [hae_A] with ω hω
    change (Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_branches ω (R (Φ_L ω)) ≠ 0) ↔ ω ∉ A_void
    rw [← not_and_or]; exact not_congr hω
  rw [measureReal_congr hae_compl, measureReal_compl hA_meas,
    show P.real univ = 1 by simp [Measure.real], ← measureReal_congr hae_A]

/-! ## Exact Spatial Euclidean Nearest-Neighbor Law (`eq:FE`) -/

/-- Exact 1D chord length of `Metric.closedBall 0 t` along any line `Geometry.planarLineCarrier θ r`
for $t \ge 0$: $2\sqrt{t^2 - r^2}$ when $|r| \le t$ and $0$ otherwise. -/
theorem planarChordLengthENN_closedBall_any {t : ℝ} (ht : 0 ≤ t) (θ r : ℝ) :
    Geometry.planarChordLengthENN (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t) θ r =
      if |r| ≤ t then ENNReal.ofReal (2 * Real.sqrt (t ^ 2 - r ^ 2)) else 0 := by
  rw [Geometry.planarChordLengthENN_def]
  have hpre :
      (Geometry.planarLineParam θ r) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t =
        {v : ℝ | r ^ 2 + v ^ 2 ≤ t ^ 2} := by
    ext v; simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq]
    rw [← sq_le_sq₀ (norm_nonneg _) ht, Geometry.norm_sq_planarLineParam]
  rw [hpre]
  split_ifs with hrt
  · have hsub_nn : 0 ≤ t ^ 2 - r ^ 2 := by
      have : r ^ 2 ≤ t ^ 2 := by
        simpa [sq_abs, abs_of_nonneg ht] using sq_le_sq.mpr (by simpa [abs_of_nonneg ht] using hrt)
      linarith
    have hset : {v : ℝ | r ^ 2 + v ^ 2 ≤ t ^ 2} =
        Icc (-Real.sqrt (t ^ 2 - r ^ 2)) (Real.sqrt (t ^ 2 - r ^ 2)) := by
      ext v; simp only [mem_ofPred_eq, mem_Icc, ← abs_le]
      rw [← sq_le_sq₀ (abs_nonneg v) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hsub_nn]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset, Real.volume_Icc]; congr 1; ring
  · have hlt : t ^ 2 < r ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg ht]; exact lt_of_not_ge hrt)
    have hempty : {v : ℝ | r ^ 2 + v ^ 2 ≤ t ^ 2} = ∅ := by
      ext v; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg v]
    rw [hempty, measure_empty]

/-- **Theorem 5.1 (Exact Euclidean Palm Survival Law)** (`arXiv:2411.16441v3`, Section 5,
eq. `eq:FE`): On any `IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x` with $t \ge 0$,
$\mathbb{P}(R > t) = 1 - F_{\mathrm{E}}(t)$. -/
theorem theorem5_1_euclideanPalm_survival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (ht : 0 ≤ t) :
    P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t) = 0}) =
      euclideanPalmSurvival lam mu t := by
  have := h.isProbabilityMeasure
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  have hfin_B : ∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω) B < ∞ :=
    plcpDirectedMeasure_closedBall_lt_top mu h.isPlanarPoissonLineProcess t
  have hE : MeasurableSet ((univ : Set (Measure (ℝ × ℝ))) ×ˢ B) := MeasurableSet.univ.prod hB
  have hslice : ∀ μ_L : Measure (ℝ × ℝ),
      {z | (μ_L, z) ∈ (univ : Set (Measure (ℝ × ℝ))) ×ˢ B} = B := fun _ ↦ by ext z; simp
  have hind := indepFun_void_randomSet_xAxis h.isDirectedPoisson h.indepFun hB hfin_B hE le_rfl
    (-t) t
  simp_rw [hslice] at hind
  rw [hind, h.isLinePointProcess.void_prob_symmetric ht]
  have hvoid_B :
      P {ω | Φ_branches ω B = 0} =
        ∫⁻ ω, (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω) B) : ℝ≥0∞) ∂P := by
    simpa only [hslice] using h.isDirectedPoisson.voidProb_randomSet_eq hB hfin_B hE le_rfl
  let g : ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal mu * Geometry.planarChordLengthENN B q.1 q.2
  have hg_meas : Measurable g :=
    measurable_const.mul (Geometry.measurable_planarChordLengthENN hB)
  have hlap := h.isPlanarPoissonLineProcess.isPoissonRandomMeasure.laplaceFunctional_eq_expNeg
    hg_meas
  rw [Measure.laplaceFunctional_def] at hlap
  have hplcp_eq : ∀ ω, plcpDirectedMeasure mu (Φ_L ω) B = ∫⁻ q, g q ∂Φ_L ω := fun ω ↦ by
    rw [plcpDirectedMeasure_apply mu (Φ_L ω) hB,
      lintegral_const_mul _ (Geometry.measurable_planarChordLengthENN hB)]
  have hint_nn : 0 ≤ ∫ p in (0 : ℝ)..t, (1 - exp (-2 * mu * Real.sqrt (t ^ 2 - p ^ 2))) :=
    intervalIntegral.integral_nonneg ht fun p _ ↦ by
      linarith [exp_le_one_iff.mpr (show -2 * mu * Real.sqrt (t ^ 2 - p ^ 2) ≤ 0 by
        nlinarith [h.mu_nonneg, Real.sqrt_nonneg (t ^ 2 - p ^ 2)])]
  have hint_eval :
      (∫⁻ q : ℝ × ℝ, 1 - (ENNReal.expNeg (g q) : ℝ≥0∞) ∂(def1PlpIntensity lam)) =
        ENNReal.ofReal (2 * π * lam *
          ∫ p in (0 : ℝ)..t, (1 - exp (-2 * mu * Real.sqrt (t ^ 2 - p ^ 2)))) := by
    rw [def1PlpIntensity_def, lintegral_smul_measure, smul_eq_mul,
      lintegral_prod _ (by fun_prop : Measurable fun q : ℝ × ℝ ↦
        1 - (ENNReal.expNeg (g q) : ℝ≥0∞)).aemeasurable]
    have hinner : ∀ θ : ℝ,
        (∫⁻ r : ℝ, 1 - (ENNReal.expNeg (g (θ, r)) : ℝ≥0∞)) =
          ENNReal.ofReal (2 * ∫ p in (0 : ℝ)..t,
            (1 - exp (-2 * mu * Real.sqrt (t ^ 2 - p ^ 2)))) := by
      intro θ
      have hcut : (∫⁻ r : ℝ, 1 - (ENNReal.expNeg (g (θ, r)) : ℝ≥0∞)) =
          ∫⁻ r in Icc (-t) t, 1 - (ENNReal.expNeg (g (θ, r)) : ℝ≥0∞) := by
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun r ↦ ?_
        by_cases hr : r ∈ Icc (-t) t
        · simp [hr]
        · simp [hr, g, B, planarChordLengthENN_closedBall_any ht θ r,
            show ¬(|r| ≤ t) from fun hle ↦ hr (abs_le.mp hle)]
      rw [hcut]
      let φ : ℝ → ℝ := fun r ↦ 1 - exp (-2 * mu * Real.sqrt (t ^ 2 - r ^ 2))
      have hcongr : EqOn (fun r ↦ 1 - (ENNReal.expNeg (g (θ, r)) : ℝ≥0∞))
          (fun r ↦ ENNReal.ofReal (φ r)) (Icc (-t) t) := fun r hr ↦ by
        dsimp only [g, B, φ]
        rw [planarChordLengthENN_closedBall_any ht θ r]
        simp only [abs_le.mpr hr, ↓reduceIte]
        rw [← ENNReal.ofReal_mul h.mu_nonneg]
        have hcoe : ENNReal.ofReal (mu * (2 * Real.sqrt (t ^ 2 - r ^ 2))) =
            (((mu * (2 * Real.sqrt (t ^ 2 - r ^ 2))).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
        rw [hcoe, ENNReal.expNeg_coe,
          Real.coe_toNNReal _ (mul_nonneg h.mu_nonneg (by positivity)),
          show -(mu * (2 * Real.sqrt (t ^ 2 - r ^ 2))) = -2 * mu * Real.sqrt (t ^ 2 - r ^ 2) by
            ring, ← ENNReal.ofReal_one,
          show (((exp (-2 * mu * Real.sqrt (t ^ 2 - r ^ 2))).toNNReal : ℝ≥0) : ℝ≥0∞) =
            ENNReal.ofReal (exp (-2 * mu * Real.sqrt (t ^ 2 - r ^ 2))) from rfl,
          ← ENNReal.ofReal_sub _ (exp_pos _).le]
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr]
      have hφ_cont : Continuous φ := by unfold φ; fun_prop
      rw [← ofReal_integral_eq_lintegral_ofReal hφ_cont.integrableOn_Icc (ae_of_all _ fun r ↦ by
          dsimp [φ]; linarith [exp_le_one_iff.mpr (show -2 * mu * Real.sqrt (t ^ 2 - r ^ 2) ≤ 0 by
            nlinarith [h.mu_nonneg, Real.sqrt_nonneg (t ^ 2 - r ^ 2)])]),
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable (-t) 0) (hφ_cont.intervalIntegrable 0 t)]
      have hcomp := intervalIntegral.integral_comp_neg (a := -t) (b := 0) φ
      simp only [neg_zero, neg_neg] at hcomp
      have hcongr' : (∫ r in (-t)..0, φ (-r)) = ∫ r in (-t)..0, φ r :=
        intervalIntegral.integral_congr fun r _ ↦ by simp [φ]
      rw [← hcongr', hcomp, two_mul]
    simp_rw [hinner]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hint_nn), ← ENNReal.ofReal_mul h.lam_nonneg]
    congr 1; ring
  have hreal_B : P.real {ω | Φ_branches ω B = 0} =
      exp (-2 * π * lam * ∫ p in (0 : ℝ)..t, (1 - exp (-2 * mu * Real.sqrt (t ^ 2 - p ^ 2)))) := by
    rw [Measure.real, hvoid_B]; simp_rw [hplcp_eq]; rw [hlap, hint_eval]
    let X := 2 * π * lam * ∫ p in (0 : ℝ)..t, (1 - exp (-2 * mu * Real.sqrt (t ^ 2 - p ^ 2)))
    have hcoe : ENNReal.ofReal X = ((X.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hcoe, ENNReal.expNeg_coe, ENNReal.coe_toReal, Real.coe_toNNReal _ (exp_pos _).le,
      Real.coe_toNNReal _ (mul_nonneg (by positivity [h.lam_nonneg]) hint_nn)]
    congr 1; ring
  rw [hreal_B, euclideanPalmSurvival_def, ← Real.exp_add]; congr 1; ring

/-- **Theorem 5.1 (Exact Euclidean Palm CDF)** (`arXiv:2411.16441v3`, Section 5, eq. `eq:FE`). -/
theorem theorem5_1_euclideanPalm_CDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (ht : 0 ≤ t) :
    P.real {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t) ≠ 0} =
      euclideanPalmCDF lam mu t := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  rw [reachEvent_prob_eq_one_sub_voidEvent h (fun _ ↦ B)
      (MeasurableSet.univ.prod measurableSet_closedBall) le_rfl
      (plcpDirectedMeasure_closedBall_lt_top mu h.isPlanarPoissonLineProcess t)
      (ae_of_all _ fun _ ↦ by ext z; exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩),
    theorem5_1_euclideanPalm_survival h ht, euclideanPalmCDF_eq_one_sub]

end Papers.arxiv_2411_16441
