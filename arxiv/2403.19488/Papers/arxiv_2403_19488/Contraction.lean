module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu and Cristina Maria Păcurar,
   "Mappings contracting triangles", arXiv:2403.19488 (v1), https://arxiv.org/abs/2403.19488.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_19488.Gauge
public import PaperLib.Topology.FixedPoint.TrianglePerimeter

/-!
# Mappings Contracting Triangles: Continuity and Orbit Convergence

This module formalizes Definition 2.1 and Eq. (1), Proposition 2.1, and the Picard iteration
Cauchy and subsequence-limit estimates from Theorem 2.1 of Popescu and Păcurar
(`arXiv:2403.19488v1`).

## Main declarations

- `Papers.arxiv_2403_19488.IsTriangleContractionWith`,
  `Papers.arxiv_2403_19488.isTriangleContractionWith_def`,
  `Papers.arxiv_2403_19488.isTriangleContractionWith_iff`:
  contraction of triangle gauges $\varphi(d(Tx, Ty), d(Ty, Tz), d(Tz, Tx)) \le \alpha \,
  \varphi(d(x, y), d(y, z), d(x, z))$ on pairwise distinct triples with $\varphi \in \Phi$ and
  $\alpha \in [0, 1)$.
- `Papers.arxiv_2403_19488.IsTriangleContraction`,
  `Papers.arxiv_2403_19488.isTriangleContraction_def`,
  `Papers.arxiv_2403_19488.isTriangleContraction_iff`:
  existential predicate asserting that $T$ contracts triangles for some gauge $\varphi \in \Phi$
  and factor $\alpha \in [0, 1)$.
- `Papers.arxiv_2403_19488.IsTriangleContractionWith.continuousAt`,
  `Papers.arxiv_2403_19488.IsTriangleContractionWith.continuous`,
  `Papers.arxiv_2403_19488.IsTriangleContraction.continuous`:
  continuity of mappings contracting triangles on metric spaces (Proposition 2.1).
- `Papers.arxiv_2403_19488.IsTriangleContractionWith.gauge_iterate_succ_le`,
  `Papers.arxiv_2403_19488.IsTriangleContractionWith.strictAnti_gauge_iterate`,
  `Papers.arxiv_2403_19488.IsTriangleContractionWith.gauge_iterate_le_pow_mul`,
  `Papers.arxiv_2403_19488.IsTriangleContractionWith.cauchySeq_iterate_of_not_isFixedPt`:
  geometric decay of consecutive orbit triangle gauges and Cauchyness of fixed-point-free Picard
  orbits when $T$ has no periodic points of prime period $2$.
- `exists_subseq_iterate_ne_and_succ_ne_of_tendsto_of_not_isFixedPt`,
  `IsTriangleContractionWith.isFixedPt_of_tendsto_iterate_of_not_isFixedPt`:
  subsequence extraction $x_{n(k)} \ne x^*$, $x_{n(k)+1} \ne x^*$ and continuity-of-$\varphi$
  limit proof that the limit $x^*$ of a Picard orbit is a fixed point of $T$.

## Source correspondence

- Source file: `Mappings_contracting_triangles.tex`
  (`arXiv:2403.19488v1`)
- Section 2, Definition 2.1 & Eq. (1) (lines 145–152):
  `IsTriangleContractionWith`, `isTriangleContractionWith_def`, `isTriangleContractionWith_iff`,
  `IsTriangleContraction`, `isTriangleContraction_def`, `isTriangleContraction_iff`
- Section 2, Proposition 2.1 (lines 154–181): `IsTriangleContractionWith.continuousAt`,
  `IsTriangleContractionWith.continuous`, `IsTriangleContraction.continuous`
- Section 2, Theorem 2.1 proof (lines 195–278):
  `IsTriangleContractionWith.gauge_iterate_succ_le`,
  `IsTriangleContractionWith.strictAnti_gauge_iterate`,
  `IsTriangleContractionWith.gauge_iterate_le_pow_mul`,
  `IsTriangleContractionWith.cauchySeq_iterate_of_not_isFixedPt`,
  `exists_subseq_iterate_ne_and_succ_ne_of_tendsto_of_not_isFixedPt`,
  `IsTriangleContractionWith.isFixedPt_of_tendsto_iterate_of_not_isFixedPt`
-/

@[expose] public section

open Filter Function
open scoped Topology NNReal

namespace Papers.arxiv_2403_19488

/-- A self-mapping $T : X \to X$ on a pseudometric space *contracts triangles* with gauge
$\varphi \in \Phi$ and factor $\alpha \in [0, 1)$ (`IsTriangleContractionWith φ α T`) if
$\varphi$ is a triangle gauge, $0 \le \alpha < 1$, and
$\varphi(d(Tx, Ty), d(Ty, Tz), d(Tz, Tx)) \le \alpha \, \varphi(d(x, y), d(y, z), d(x, z))$
for all pairwise distinct points $x, y, z \in X$. -/
def IsTriangleContractionWith {X : Type*} [PseudoMetricSpace X]
    (φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0) (α : ℝ) (T : X → X) : Prop :=
  IsTriangleGauge φ ∧ 0 ≤ α ∧ α < 1 ∧
    ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      (φ (nndist (T x) (T y), nndist (T y) (T z), nndist (T z) (T x)) : ℝ) ≤
        α * (φ (nndist x y, nndist y z, nndist x z) : ℝ)

/-- Definitional unfolding of `IsTriangleContractionWith`. -/
lemma isTriangleContractionWith_def {X : Type*} [PseudoMetricSpace X]
    (φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0) (α : ℝ) (T : X → X) :
    IsTriangleContractionWith φ α T =
      (IsTriangleGauge φ ∧ 0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          (φ (nndist (T x) (T y), nndist (T y) (T z), nndist (T z) (T x)) : ℝ) ≤
            α * (φ (nndist x y, nndist y z, nndist x z) : ℝ)) :=
  rfl

/-- Logical characterization of `IsTriangleContractionWith`. -/
@[grind =]
lemma isTriangleContractionWith_iff {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0} {α : ℝ} {T : X → X} :
    IsTriangleContractionWith φ α T ↔
      IsTriangleGauge φ ∧ 0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          (φ (nndist (T x) (T y), nndist (T y) (T z), nndist (T z) (T x)) : ℝ) ≤
            α * (φ (nndist x y, nndist y z, nndist x z) : ℝ) :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *mapping contracting triangles*
(`IsTriangleContraction T`) if there exist a triangle gauge $\varphi \in \Phi$ and a constant
$\alpha \in [0, 1)$ such that `IsTriangleContractionWith φ α T` holds. -/
def IsTriangleContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ (φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0) (α : ℝ), IsTriangleContractionWith φ α T

/-- Definitional unfolding of `IsTriangleContraction`. -/
lemma isTriangleContraction_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsTriangleContraction T =
      ∃ (φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0) (α : ℝ), IsTriangleContractionWith φ α T :=
  rfl

/-- Logical characterization of `IsTriangleContraction`. -/
@[grind =]
lemma isTriangleContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsTriangleContraction T ↔
      ∃ (φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0) (α : ℝ), IsTriangleContractionWith φ α T :=
  Iff.rfl

/-- Geometric decay helper: if $s_{n+1} \le \alpha s_n$ for all $n$ and $\alpha \ge 0$, then
$s_n \le \alpha^n s_0$ for all $n \in \mathbb{N}$. -/
private lemma geom_decay_le {α : ℝ} (hα : 0 ≤ α) {s : ℕ → ℝ}
    (hstep : ∀ n, s (n + 1) ≤ α * s n) (n : ℕ) :
    s n ≤ α ^ n * s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc s (n + 1) ≤ α * s n := hstep n
      _ ≤ α * (α ^ n * s 0) := mul_le_mul_of_nonneg_left ih hα
      _ = α ^ (n + 1) * s 0 := by rw [pow_succ', mul_assoc]

/-- Geometric step-decay Cauchy criterion (lines 233–249 of `Mappings_contracting_triangles.tex`):
if $d(u_n, u_{n+1}) \le \alpha^n C$ with $\alpha < 1$, then $u$ is a Cauchy sequence. -/
private lemma cauchySeq_of_dist_succ_le_pow_mul {X : Type*} [MetricSpace X]
    {α C : ℝ} (hα₁ : α < 1) {u : ℕ → X}
    (hstep : ∀ n, dist (u n) (u (n + 1)) ≤ α ^ n * C) :
    CauchySeq u := by
  have hC : 0 ≤ C := by
    have h0 := hstep 0
    simp only [pow_zero, one_mul] at h0
    exact dist_nonneg.trans h0
  exact cauchySeq_of_le_geometric α C hα₁ fun n ↦ by simpa [mul_comm] using hstep n

namespace IsTriangleContractionWith

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]
  {φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0} {α : ℝ} {T : X → X}

/-- Extraction of the triangle gauge hypothesis `IsTriangleGauge φ`. -/
theorem isTriangleGauge (hT : IsTriangleContractionWith φ α T) : IsTriangleGauge φ :=
  hT.1

/-- Nonnegativity of the contraction factor $\alpha \ge 0$. -/
theorem alpha_nonneg (hT : IsTriangleContractionWith φ α T) : 0 ≤ α :=
  hT.2.1

/-- Strict upper bound on the contraction factor $\alpha < 1$. -/
theorem alpha_lt_one (hT : IsTriangleContractionWith φ α T) : α < 1 :=
  hT.2.2.1

/-- The triangle-contraction inequality for pairwise distinct points $x, y, z$. -/
theorem bound (hT : IsTriangleContractionWith φ α T) {x y z : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (φ (nndist (T x) (T y), nndist (T y) (T z), nndist (T z) (T x)) : ℝ) ≤
      α * (φ (nndist x y, nndist y z, nndist x z) : ℝ) :=
  hT.2.2.2 hxy hyz hxz

/-- Symmetric variant of `bound` with third side ordered as $d(Tx, Tz)$ and $d(x, z)$. -/
theorem bound_symm (hT : IsTriangleContractionWith φ α T) {x y z : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (φ (nndist (T x) (T y), nndist (T y) (T z), nndist (T x) (T z)) : ℝ) ≤
      α * (φ (nndist x y, nndist y z, nndist x z) : ℝ) := by
  rw [nndist_comm (T x) (T z)]
  exact hT.bound hxy hyz hxz

/-- Forget the explicit gauge $\varphi$ and factor $\alpha$ to obtain `IsTriangleContraction T`. -/
theorem isTriangleContraction (hT : IsTriangleContractionWith φ α T) :
    IsTriangleContraction T :=
  ⟨φ, α, hT⟩

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]
  {φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0} {α : ℝ} {T : X → X}

/-- **Proposition 2.1 (pointwise)**: Every mapping contracting triangles on a metric space is
continuous at every point $x_0 \in X$. Isolated points are trivial, while at an accumulation
point $x_0$ any $x \ne x_0$ with $d(x_0, x) < \delta$ pairs with a third point $y \notin
\{x_0, x\}$ satisfying $d(x_0, y) < \delta$ to yield $k \, d(Tx_0, Tx) \le \alpha \,
\varphi(2\delta, 2\delta, 2\delta) < \varepsilon k$. -/
theorem continuousAt (hT : IsTriangleContractionWith φ α T) (x₀ : X) :
    ContinuousAt T x₀ := by
  by_cases hx₀ : AccPt x₀ (⊤ : Filter X)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨k, hk, hle_k⟩ := hT.isTriangleGauge.exists_mul_le
    let α' : ℝ≥0 := max (Real.toNNReal α) (1 / 2)
    have hα'_pos : 0 < α' := lt_of_lt_of_le (by norm_num : (0 : ℝ≥0) < 1 / 2) (le_max_right _ _)
    have hα_le_α' : α ≤ (α' : ℝ) :=
      (Real.le_coe_toNNReal α).trans (NNReal.coe_le_coe.mpr (le_max_left _ _))
    let ε' : ℝ≥0 := Real.toNNReal ε * k / α'
    have hε'_pos : 0 < ε' := div_pos (mul_pos (Real.toNNReal_pos.mpr hε) hk) hα'_pos
    obtain ⟨δ₀, hδ₀, hφ_diag⟩ := hT.isTriangleGauge.exists_pos_diag_lt hε'_pos
    refine ⟨(δ₀ : ℝ) / 2, half_pos (NNReal.coe_pos.mpr hδ₀), fun {x} hx ↦ ?_⟩
    by_cases hxeq : x = x₀
    · subst hxeq; simpa using hε
    · obtain ⟨y, hyx₀, hyx, hxy_dist⟩ :=
        hx₀.exists_ne_ne_dist_lt x (half_pos (NNReal.coe_pos.mpr hδ₀))
      have hδ₀_nonneg : (0 : ℝ) ≤ (δ₀ : ℝ) := NNReal.coe_nonneg δ₀
      have h0x_real : dist x₀ x ≤ (δ₀ : ℝ) := by
        rw [dist_comm]
        linarith
      have h0y_real : dist x₀ y ≤ (δ₀ : ℝ) := by linarith
      have hxy_real : dist x y ≤ (δ₀ : ℝ) := by
        have htri : dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
        linarith
      have h0x : nndist x₀ x ≤ δ₀ := NNReal.coe_le_coe.mp (by simpa [coe_nndist] using h0x_real)
      have h0y : nndist x₀ y ≤ δ₀ := NNReal.coe_le_coe.mp (by simpa [coe_nndist] using h0y_real)
      have hxy : nndist x y ≤ δ₀ := NNReal.coe_le_coe.mp (by simpa [coe_nndist] using hxy_real)
      have hmono :
          (φ (nndist x₀ x, nndist x₀ y, nndist x y) : ℝ) ≤ (φ (δ₀, δ₀, δ₀) : ℝ) :=
        NNReal.coe_le_coe.mpr (hT.isTriangleGauge.mono h0x h0y hxy)
      have hbound :
          (φ (nndist (T x₀) (T x), nndist (T x₀) (T y), nndist (T x) (T y)) : ℝ) ≤
            α * (φ (nndist x₀ x, nndist x₀ y, nndist x y) : ℝ) := by
        have hb := hT.bound_symm (Ne.symm hxeq) (Ne.symm hyx) (Ne.symm hyx₀)
        rw [hT.isTriangleGauge.comm_right (nndist (T x₀) (T x)),
          hT.isTriangleGauge.comm_right (nndist x₀ x)] at hb
        exact hb
      have hk_dist : (k : ℝ) * dist (T x₀) (T x) ≤
          (φ (nndist (T x₀) (T x), nndist (T x₀) (T y), nndist (T x) (T y)) : ℝ) := by
        simpa [coe_nndist] using NNReal.coe_le_coe.mpr
          (hle_k (nndist (T x₀) (T x)) (nndist (T x₀) (T y)) (nndist (T x) (T y)))
      have hφ_nonneg : 0 ≤ (φ (nndist x₀ x, nndist x₀ y, nndist x y) : ℝ) :=
        NNReal.coe_nonneg _
      have hφ_diag_real : (φ (δ₀, δ₀, δ₀) : ℝ) < (ε' : ℝ) :=
        NNReal.coe_lt_coe.mpr hφ_diag
      have hk_pos_real : (0 : ℝ) < (k : ℝ) := NNReal.coe_pos.mpr hk
      have hα'_pos_real : (0 : ℝ) < (α' : ℝ) := NNReal.coe_pos.mpr hα'_pos
      have hmul_lt : (k : ℝ) * dist (T x₀) (T x) < (k : ℝ) * ε := by
        calc (k : ℝ) * dist (T x₀) (T x)
            ≤ (φ (nndist (T x₀) (T x), nndist (T x₀) (T y), nndist (T x) (T y)) : ℝ) := hk_dist
          _ ≤ α * (φ (nndist x₀ x, nndist x₀ y, nndist x y) : ℝ) := hbound
          _ ≤ (α' : ℝ) * (φ (nndist x₀ x, nndist x₀ y, nndist x y) : ℝ) :=
            mul_le_mul_of_nonneg_right hα_le_α' hφ_nonneg
          _ ≤ (α' : ℝ) * (φ (δ₀, δ₀, δ₀) : ℝ) :=
            mul_le_mul_of_nonneg_left hmono hα'_pos_real.le
          _ < (α' : ℝ) * (ε' : ℝ) :=
            mul_lt_mul_of_pos_left hφ_diag_real hα'_pos_real
          _ = (k : ℝ) * ε := by
            dsimp [ε']
            rw [max_eq_left hε.le]
            field_simp [hα'_pos_real.ne']
      rw [dist_comm]
      exact lt_of_mul_lt_mul_left hmul_lt hk_pos_real.le
  · exact Metric.continuousAt_of_not_accPt_top hx₀

/-- **Proposition 2.1**: Every mapping contracting triangles on a metric space is continuous. -/
theorem continuous (hT : IsTriangleContractionWith φ α T) : Continuous T :=
  continuous_iff_continuousAt.mpr hT.continuousAt

/-- One-step contraction $d_{n+1} \le \alpha d_n$ of consecutive orbit triangle gauges
$d_n = \varphi(d(x_n, x_{n+1}), d(x_{n+1}, x_{n+2}), d(x_n, x_{n+2}))$ along a fixed-point-free
Picard orbit when $T$ has no periodic points of prime period $2$. -/
theorem gauge_iterate_succ_le (hT : IsTriangleContractionWith φ α T) {x : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) (n : ℕ) :
    (φ (nndist (T^[n + 1] x) (T^[n + 2] x),
        nndist (T^[n + 2] x) (T^[n + 3] x),
        nndist (T^[n + 1] x) (T^[n + 3] x)) : ℝ) ≤
      α * (φ (nndist (T^[n] x) (T^[n + 1] x),
              nndist (T^[n + 1] x) (T^[n + 2] x),
              nndist (T^[n] x) (T^[n + 2] x)) : ℝ) := by
  have h01 : T^[n] x ≠ T^[n + 1] x := iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
  have h12 : T^[n + 1] x ≠ T^[n + 2] x := iterate_ne_iterate_succ_of_not_isFixedPt (hfix (n + 1))
  have h02 : T^[n] x ≠ T^[n + 2] x :=
    iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two (hfix n) (hper (T^[n] x))
  simpa only [iterate_succ_apply'] using hT.bound_symm h01 h12 h02

/-- Strict antitonicity $d_0 > d_1 > d_2 > \dots$ of consecutive orbit triangle gauges along a
fixed-point-free Picard orbit when $T$ has no periodic points of prime period $2$. -/
theorem strictAnti_gauge_iterate (hT : IsTriangleContractionWith φ α T) {x : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) :
    StrictAnti (fun n ↦
      φ (nndist (T^[n] x) (T^[n + 1] x),
         nndist (T^[n + 1] x) (T^[n + 2] x),
         nndist (T^[n] x) (T^[n + 2] x))) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have h01 : T^[n] x ≠ T^[n + 1] x := iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
  have hnn_ne : nndist (T^[n] x) (T^[n + 1] x) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, coe_nndist]
    exact dist_ne_zero.mpr h01
  have hpos_nn : 0 < φ (nndist (T^[n] x) (T^[n + 1] x),
      nndist (T^[n + 1] x) (T^[n + 2] x),
      nndist (T^[n] x) (T^[n + 2] x)) :=
    hT.isTriangleGauge.pos_left hnn_ne
  have hpos : (0 : ℝ) < (φ (nndist (T^[n] x) (T^[n + 1] x),
      nndist (T^[n + 1] x) (T^[n + 2] x),
      nndist (T^[n] x) (T^[n + 2] x)) : ℝ) :=
    NNReal.coe_pos.mpr hpos_nn
  rw [← NNReal.coe_lt_coe]
  exact (hT.gauge_iterate_succ_le hfix hper n).trans_lt (by nlinarith [hT.alpha_lt_one])

/-- Geometric bound $d_n \le \alpha^n d_0$ for consecutive orbit triangle gauges along a
fixed-point-free Picard orbit when $T$ has no periodic points of prime period $2$. -/
theorem gauge_iterate_le_pow_mul (hT : IsTriangleContractionWith φ α T) {x : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) (n : ℕ) :
    (φ (nndist (T^[n] x) (T^[n + 1] x),
        nndist (T^[n + 1] x) (T^[n + 2] x),
        nndist (T^[n] x) (T^[n + 2] x)) : ℝ) ≤
      α ^ n * (φ (nndist x (T x), nndist (T x) (T^[2] x), nndist x (T^[2] x)) : ℝ) := by
  simpa using geom_decay_le
    (s := fun m ↦ (φ (nndist (T^[m] x) (T^[m + 1] x),
        nndist (T^[m + 1] x) (T^[m + 2] x),
        nndist (T^[m] x) (T^[m + 2] x)) : ℝ))
    hT.alpha_nonneg (hT.gauge_iterate_succ_le hfix hper) n

/-- Every fixed-point-free Picard orbit of a mapping contracting triangles without periodic points
of prime period $2$ is a Cauchy sequence. -/
theorem cauchySeq_iterate_of_not_isFixedPt (hT : IsTriangleContractionWith φ α T) {x : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2) :
    CauchySeq (fun n ↦ T^[n] x) := by
  obtain ⟨k, hk, hle_k⟩ := hT.isTriangleGauge.exists_mul_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := NNReal.coe_pos.mpr hk
  let d0 : ℝ := (φ (nndist x (T x), nndist (T x) (T^[2] x), nndist x (T^[2] x)) : ℝ)
  refine cauchySeq_of_dist_succ_le_pow_mul hT.alpha_lt_one (C := d0 / (k : ℝ)) fun n ↦ ?_
  have hkd : (k : ℝ) * dist (T^[n] x) (T^[n + 1] x) ≤
      (φ (nndist (T^[n] x) (T^[n + 1] x),
          nndist (T^[n + 1] x) (T^[n + 2] x),
          nndist (T^[n] x) (T^[n + 2] x)) : ℝ) := by
    simpa [coe_nndist] using NNReal.coe_le_coe.mpr
      (hle_k (nndist (T^[n] x) (T^[n + 1] x))
        (nndist (T^[n + 1] x) (T^[n + 2] x))
        (nndist (T^[n] x) (T^[n + 2] x)))
  have hpow := hT.gauge_iterate_le_pow_mul hfix hper n
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hk_pos).mpr (by linarith)

end Metric

end IsTriangleContractionWith

section SubsequenceLimit

/-- If an orbit $(T^{[n]} x)$ contains no fixed point and $T$ has no periodic points of prime
period $2$, then for every candidate limit $x^*$ and every index $m \in \mathbb{N}$ there is an
index $n \ge m$ such that $T^{[n]} x \ne x^*$ and $T^{[n+1]} x \ne x^*$. -/
private lemma exists_ge_iterate_ne_and_succ_ne {X : Type*} {T : X → X} {x : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2)
    (xstar : X) (m : ℕ) :
    ∃ n ≥ m, T^[n] x ≠ xstar ∧ T^[n + 1] x ≠ xstar := by
  by_cases hm0 : T^[m] x = xstar
  · refine ⟨m + 1, Nat.le_succ m, ?_, ?_⟩
    · intro hm1
      exact iterate_ne_iterate_succ_of_not_isFixedPt (hfix m) (hm0.trans hm1.symm)
    · intro hm2
      exact iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two
        (hfix m) (hper (T^[m] x)) (hm0.trans hm2.symm)
  · by_cases hm1 : T^[m + 1] x = xstar
    · refine ⟨m + 2, by omega, ?_, ?_⟩
      · intro hm2
        exact iterate_ne_iterate_succ_of_not_isFixedPt (hfix (m + 1)) (hm1.trans hm2.symm)
      · intro hm3
        exact iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two
          (hfix (m + 1)) (hper (T^[m + 1] x)) (hm1.trans hm3.symm)
    · exact ⟨m, le_rfl, hm0, hm1⟩

/-- **Subsequence extraction from Theorem 2.1 (line 251)**: along a fixed-point-free Picard
orbit $(T^{[n]} x)$ when $T$ has no periodic points of prime period $2$, there exists a strictly
increasing sequence of indices $n : \mathbb{N} \to \mathbb{N}$ such that $T^{[n(k)]} x \ne x^*$
and $T^{[n(k)+1]} x \ne x^*$ for every $k \in \mathbb{N}$. -/
theorem exists_subseq_iterate_ne_and_succ_ne_of_tendsto_of_not_isFixedPt {X : Type*} {T : X → X}
    {x : X} (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2)
    (xstar : X) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ k : ℕ, T^[n k] x ≠ xstar ∧ T^[n k + 1] x ≠ xstar := by
  choose f hf_ge hf_ne using exists_ge_iterate_ne_and_succ_ne hfix hper xstar
  let n : ℕ → ℕ := Nat.rec (f 0) (fun _ prev ↦ f (prev + 1))
  refine ⟨n, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (hf_ge (n k + 1)), fun k ↦ ?_⟩
  cases k with
  | zero => exact hf_ne 0
  | succ k => exact hf_ne (n k + 1)

variable {X : Type*} [MetricSpace X]

/-- **Limit fixed-point step from Theorem 2.1 (lines 253–278)**: if $(T^{[n]} x)$ is a
fixed-point-free Picard orbit converging to $x^*$ and $T$ contracts triangles without periodic
points of prime period $2$, passing to the limit along the subsequence $x_{n(k)} \ne x^*$,
$x_{n(k)+1} \ne x^*$ via continuity of $\varphi$ yields $\varphi(0, d(x^*, Tx^*), d(x^*, Tx^*))
= 0$, hence $T x^* = x^*$. -/
theorem IsTriangleContractionWith.isFixedPt_of_tendsto_iterate_of_not_isFixedPt
    {φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0} {α : ℝ} {T : X → X}
    (hT : IsTriangleContractionWith φ α T) {x xstar : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x)) (hper : ∀ z, minimalPeriod T z ≠ 2)
    (hlim : Tendsto (fun n ↦ T^[n] x) atTop (𝓝 xstar)) :
    IsFixedPt T xstar := by
  obtain ⟨nk, hnk_mono, hnk_ne⟩ :=
    exists_subseq_iterate_ne_and_succ_ne_of_tendsto_of_not_isFixedPt hfix hper xstar
  have hsub0 : Tendsto (fun k ↦ T^[nk k] x) atTop (𝓝 xstar) :=
    hlim.comp hnk_mono.tendsto_atTop
  have hsub1 : Tendsto (fun k ↦ T^[nk k + 1] x) atTop (𝓝 xstar) :=
    hlim.comp ((tendsto_add_atTop_nat 1).comp hnk_mono.tendsto_atTop)
  have hsub2 : Tendsto (fun k ↦ T^[nk k + 2] x) atTop (𝓝 xstar) :=
    hlim.comp ((tendsto_add_atTop_nat 2).comp hnk_mono.tendsto_atTop)
  have hlhs_tendsto :
      Tendsto (fun k ↦
        (φ (nndist (T^[nk k + 1] x) (T^[nk k + 2] x),
            nndist (T^[nk k + 2] x) (T xstar),
            nndist (T^[nk k + 1] x) (T xstar)) : ℝ))
        atTop
        (𝓝 (φ (0, nndist xstar (T xstar), nndist xstar (T xstar)) : ℝ)) := by
    have htriple :
        Tendsto (fun k ↦
          (nndist (T^[nk k + 1] x) (T^[nk k + 2] x),
           nndist (T^[nk k + 2] x) (T xstar),
           nndist (T^[nk k + 1] x) (T xstar)))
          atTop
          (𝓝 (0, nndist xstar (T xstar), nndist xstar (T xstar))) := by
      refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
      · simpa only [nndist_self] using hsub1.nndist hsub2
      · exact hsub2.nndist (tendsto_const_nhds (x := T xstar))
      · exact hsub1.nndist (tendsto_const_nhds (x := T xstar))
    exact (hT.isTriangleGauge.continuous_coe.tendsto _).comp htriple
  have hrhs_tendsto :
      Tendsto (fun k ↦
        α * (φ (nndist (T^[nk k] x) (T^[nk k + 1] x),
                nndist (T^[nk k + 1] x) xstar,
                nndist (T^[nk k] x) xstar) : ℝ))
        atTop
        (𝓝 0) := by
    have htriple :
        Tendsto (fun k ↦
          (nndist (T^[nk k] x) (T^[nk k + 1] x),
           nndist (T^[nk k + 1] x) xstar,
           nndist (T^[nk k] x) xstar))
          atTop
          (𝓝 (0, 0, 0)) := by
      refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
      · simpa only [nndist_self] using hsub0.nndist hsub1
      · simpa only [nndist_self] using hsub1.nndist (tendsto_const_nhds (x := xstar))
      · simpa only [nndist_self] using hsub0.nndist (tendsto_const_nhds (x := xstar))
    have h0 : Tendsto (fun k ↦
        (φ (nndist (T^[nk k] x) (T^[nk k + 1] x),
            nndist (T^[nk k + 1] x) xstar,
            nndist (T^[nk k] x) xstar) : ℝ))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, hT.isTriangleGauge.coe_map_zero] using
        (hT.isTriangleGauge.continuous_coe.tendsto (0, 0, 0)).comp htriple
    simpa only [mul_zero] using h0.const_mul α
  have hle_ev : ∀ k : ℕ,
      (φ (nndist (T^[nk k + 1] x) (T^[nk k + 2] x),
          nndist (T^[nk k + 2] x) (T xstar),
          nndist (T^[nk k + 1] x) (T xstar)) : ℝ) ≤
        α * (φ (nndist (T^[nk k] x) (T^[nk k + 1] x),
                nndist (T^[nk k + 1] x) xstar,
                nndist (T^[nk k] x) xstar) : ℝ) := fun k ↦ by
    have h01 : T^[nk k] x ≠ T^[nk k + 1] x :=
      iterate_ne_iterate_succ_of_not_isFixedPt (hfix (nk k))
    simpa only [iterate_succ_apply'] using
      hT.bound_symm h01 (hnk_ne k).2 (hnk_ne k).1
  have hlim_le : (φ (0, nndist xstar (T xstar), nndist xstar (T xstar)) : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hle_ev)
  have hφ0 : φ (0, nndist xstar (T xstar), nndist xstar (T xstar)) = 0 :=
    le_zero_iff.mp (NNReal.coe_le_coe.mp hlim_le)
  have hd0 : nndist xstar (T xstar) = 0 := (hT.isTriangleGauge.eq_zero_iff.mp hφ0).2.1
  exact (nndist_eq_zero.mp hd0).symm

/-- **Proposition 2.1 (existential form)**: Every mapping contracting triangles on a metric space
is continuous. -/
theorem IsTriangleContraction.continuous {T : X → X} (hT : IsTriangleContraction T) :
    Continuous T := by
  obtain ⟨_, _, hφ⟩ := hT
  exact hφ.continuous

end SubsequenceLimit

end Papers.arxiv_2403_19488
