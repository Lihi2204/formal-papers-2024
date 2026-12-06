module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Alan P Jose,
   "Uniformization of intrinsic Gromov hyperbolic spaces", arXiv:2411.00906,
   https://arxiv.org/abs/2411.00906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric
public import TauCeti.Topology.MetricSpace.Length

/-!
# Gromov Compactification Metametric and Boundary Visual Metric

This module formalizes Väisälä's metametric construction on the sequential Gromov compactification
$X \sqcup \delta_\infty X$ (`Metric.GromovCompactification o`) of a Gromov hyperbolic metric or
pseudometric space $(X, d)$ under standard Lean axioms, together with its restriction to a
genuine visual metric on the Gromov boundary $\delta_\infty X$ (`Metric.GromovBoundary o`) and
nonemptiness of $\delta_\infty X$ for proper geodesic unbounded Gromov hyperbolic spaces.

Unlike a metric, a metametric $d : \alpha \to \alpha \to \mathbb{R}$ satisfies nonnegativity,
symmetry, the triangle inequality, and the implication $d(x, y) = 0 \implies x = y$, while
allowing $d(x, x) > 0$ at interior points. On $X \sqcup \delta_\infty X$, Väisälä defines the
extended Gromov product via the infimum `extGromovProductInf` over representing sequences, which
enjoys the single-$\delta$ defect inequality
$$\min\bigl((z \mid w)_o, (w \mid t)_o\bigr) \le (z \mid t)_o + \delta.$$
Exponentiating yields the premetric $\tau_{\epsilon, o}(z, w) = e^{-\epsilon (z \mid w)_o}$
(`tauPremetric`), which satisfies the single-$\delta$ quasi-ultrametric inequality with factor
$e^{\epsilon \delta}$. Taking the infimum over nonempty finite chains (`posChainInf`) produces the
function $\theta_{\epsilon, o}$ (`thetaMetametric`). Whenever $0 < \epsilon$ and
$\epsilon \delta < 1 / 5$, we have $(e^{\epsilon \delta})^2 \le e^{2 / 5} \le 2$, and a general
$K^2 \le 2$ chain-bisection induction yields the comparison
$$\frac{1}{2} \tau_{\epsilon, o}(z, w) \le \theta_{\epsilon, o}(z, w) \le
  \tau_{\epsilon, o}(z, w),$$
making $\theta_{\epsilon, o}$ a metametric on $X \sqcup \delta_\infty X$ whose restriction
`thetaBoundaryDist` to $\delta_\infty X$ is an $\epsilon$-visual metric inducing the canonical
Gromov boundary topology.

## Main declarations

- `Papers.arxiv_2411_00906.IsMetametric`,
  `Papers.arxiv_2411_00906.isMetametric_iff`,
  `Papers.arxiv_2411_00906.IsMetametric.toMetricSpaceOfSelfZero`:
  Väisälä metametric axioms and metric restriction to zero-diagonal subsets or injections.
- `Papers.arxiv_2411_00906.extGromovProductInf`,
  `Papers.arxiv_2411_00906.min_extGromovProductInf_le`,
  `Papers.arxiv_2411_00906.compactificationChangeBasepoint`:
  infimum extended Gromov product on `Metric.GromovCompactification o`, single-$\delta$ defect
  bound, representative sandwiches, and basepoint-change shift bounds.
- `Papers.arxiv_2411_00906.tauPremetric`,
  `Papers.arxiv_2411_00906.tauPremetric_quasi_ultrametric`:
  exponential premetric $\tau_{\epsilon, o}$ on $X \sqcup \delta_\infty X$ and its
  $e^{\epsilon \delta}$-quasi-ultrametric inequality.
- `Papers.arxiv_2411_00906.posChainSet`,
  `Papers.arxiv_2411_00906.posChainInf`,
  `Papers.arxiv_2411_00906.le_two_mul_chainLength_of_sq_le_two`,
  `Papers.arxiv_2411_00906.half_le_posChainInf_of_sq_le_two`:
  nonempty chain-infimum construction and abstract $K^2 \le 2$ bisection lower bound.
- `Papers.arxiv_2411_00906.thetaMetametric`,
  `Papers.arxiv_2411_00906.half_tauPremetric_le_thetaMetametric`,
  `Papers.arxiv_2411_00906.thetaMetametric_le_tauPremetric`,
  `Papers.arxiv_2411_00906.isMetametric_thetaMetametric`:
  metametric $\theta_{\epsilon, o}$ on $X \sqcup \delta_\infty X$ for $0 < \epsilon$ and
  $\epsilon \delta < 1 / 5$.
- `Papers.arxiv_2411_00906.thetaBoundaryDist`,
  `Papers.arxiv_2411_00906.isVisualMetricWith_thetaBoundaryDist`,
  `Papers.arxiv_2411_00906.thetaBoundaryDist_changeBasepoint_le`,
  `Papers.arxiv_2411_00906.GromovBoundaryTheta`,
  `Papers.arxiv_2411_00906.metricSpaceGromovBoundaryTheta`:
  boundary metric restriction, visual-metric and `Metric.visualDist` bi-Lipschitz comparisons,
  basepoint-change bi-Lipschitz estimates, and zero-diamond metric wrapper $(\delta_\infty X,
  \theta_{\epsilon, o})$.
- `Papers.arxiv_2411_00906.isRoughlyGeodesicFromWith_zero_of_isGeodesicSpace`,
  `Papers.arxiv_2411_00906.nonempty_gromovBoundary_of_proper_geodesic_unbounded`:
  $0$-rough star-geodesicity of geodesic spaces and nonemptiness of $\delta_\infty X$ for proper
  geodesic unbounded Gromov hyperbolic spaces.

## Source correspondence

- §2.5, eq. (2.5) (`main.tex` lines 252–255, Gromov boundary $\delta_\infty X$):
  reuses `Metric.IsGromovSeq`, `Metric.GromovSeqEquiv`, `Metric.GromovBoundary`, and
  `Metric.GromovCompactification`, and adds `extGromovProductInf`,
  `GromovBoundaryTheta`, `isRoughlyGeodesicFromWith_zero_of_isGeodesicSpace`, and
  `nonempty_gromovBoundary_of_proper_geodesic_unbounded` (supporting Theorem 1.1 and Theorem 1.3).
- §2.5, eq. (2.6) (`main.tex` lines 256–259, premetric
  $\tau_{\epsilon, o}(x, y) = e^{-\epsilon (x \mid y)_o}$):
  `tauPremetric`, `tauPremetric_def`, `tauPremetric_inl_inl`, `tauPremetric_inr_self`,
  `tauPremetric_eq_zero_iff`, `tauPremetric_quasi_ultrametric`.
- §2.5, eq. (2.7) (`main.tex` lines 260–264, Väisälä Proposition 5.16 metametric
  $\theta_{\epsilon, o}$):
  `IsMetametric`, `posChainSet`, `posChainInf`, `le_two_mul_chainLength_of_sq_le_two`,
  `half_le_posChainInf_of_sq_le_two`, `thetaMetametric`,
  `half_tauPremetric_le_thetaMetametric`, `thetaMetametric_le_tauPremetric`,
  `thetaMetametric_bounds`, `isMetametric_thetaMetametric`, `thetaBoundaryDist`,
  `isVisualMetricWith_thetaBoundaryDist`, `thetaBoundaryDist_changeBasepoint_le`,
  `metricSpaceOfThetaBoundaryDist`, `metricSpaceGromovBoundaryTheta`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2411_00906

/-! ### Väisälä metametrics -/

section Metametrics

/-- A *metametric* in the sense of Väisälä is a nonnegative, symmetric function satisfying the
triangle inequality and $d(x, y) = 0 \implies x = y$, without requiring $d(x, x) = 0$. -/
structure IsMetametric {α : Type*} (d : α → α → ℝ) : Prop where
  /-- Every metametric distance is nonnegative. -/
  nonneg : ∀ x y, 0 ≤ d x y
  /-- A metametric is symmetric. -/
  symm : ∀ x y, d x y = d y x
  /-- A metametric satisfies the triangle inequality. -/
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  /-- Vanishing of a metametric implies equality of points. -/
  eq_of_eq_zero : ∀ ⦃x y⦄, d x y = 0 → x = y

/-- Logical characterization of `IsMetametric` in terms of its four axioms. -/
@[simp, grind =]
theorem isMetametric_iff {α : Type*} {d : α → α → ℝ} :
    IsMetametric d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧ (∀ ⦃x y⦄, d x y = 0 → x = y) :=
  ⟨fun h ↦ ⟨h.nonneg, h.symm, h.triangle, h.eq_of_eq_zero⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsMetametric

variable {α β : Type*} {d : α → α → ℝ}

/-- Distinct points have strictly positive metametric distance. -/
theorem pos_of_ne (hd : IsMetametric d) {x y : α} (hne : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) fun h0 ↦ hne (hd.eq_of_eq_zero h0.symm)

/-- In a metametric, every self-distance $d(x, x)$ is bounded by $2 d(x, y)$. -/
theorem self_le_two_mul (hd : IsMetametric d) (x y : α) : d x x ≤ 2 * d x y := by
  have htri := hd.triangle x y x; rw [hd.symm y x] at htri; linarith

/-- Pulling back a metametric along an injective map yields a metametric. -/
theorem comp_injective (hd : IsMetametric d) {f : β → α} (hf : Function.Injective f) :
    IsMetametric (fun b₁ b₂ ↦ d (f b₁) (f b₂)) where
  nonneg b₁ b₂ := hd.nonneg (f b₁) (f b₂)
  symm b₁ b₂ := hd.symm (f b₁) (f b₂)
  triangle b₁ b₂ b₃ := hd.triangle (f b₁) (f b₂) (f b₃)
  eq_of_eq_zero {_ _} h0 := hf (hd.eq_of_eq_zero h0)

/-- Every metric space distance is a metametric. -/
theorem of_metricSpace (α : Type*) [MetricSpace α] : IsMetametric (dist : α → α → ℝ) where
  nonneg _ _ := dist_nonneg
  symm := dist_comm
  triangle := dist_triangle
  eq_of_eq_zero {_ _} h0 := eq_of_dist_eq_zero h0

/-- Restricting a metametric $d$ along an injection $f : \beta \to \alpha$ on which
$d(f(b), f(b)) = 0$ produces a genuine `MetricSpace β`. -/
@[expose, instance_reducible]
noncomputable def toMetricSpaceOfSelfZero (hd : IsMetametric d) {f : β → α}
    (hf : Function.Injective f) (hzero : ∀ b : β, d (f b) (f b) = 0) : MetricSpace β where
  dist b₁ b₂ := d (f b₁) (f b₂)
  dist_self := by exact hzero
  dist_comm b₁ b₂ := by exact hd.symm (f b₁) (f b₂)
  dist_triangle b₁ b₂ b₃ := by exact hd.triangle (f b₁) (f b₂) (f b₃)
  eq_of_dist_eq_zero h0 := by exact hf (hd.eq_of_eq_zero h0)

/-- The distance of `IsMetametric.toMetricSpaceOfSelfZero` evaluates to $d(f(b_1), f(b_2))$. -/
theorem dist_toMetricSpaceOfSelfZero (hd : IsMetametric d) {f : β → α}
    (hf : Function.Injective f) (hzero : ∀ b : β, d (f b) (f b) = 0) (b₁ b₂ : β) :
    @dist β (hd.toMetricSpaceOfSelfZero hf hzero).toDist b₁ b₂ = d (f b₁) (f b₂) := rfl

/-- A metametric with vanishing diagonal is a genuine `MetricSpace`. -/
@[expose, instance_reducible]
noncomputable def toMetricSpace (hd : IsMetametric d) (hzero : ∀ x : α, d x x = 0) :
    MetricSpace α :=
  hd.toMetricSpaceOfSelfZero Function.injective_id hzero

/-- The distance of `IsMetametric.toMetricSpace` evaluates to $d(x, y)$. -/
theorem dist_toMetricSpace (hd : IsMetametric d) (hzero : ∀ x : α, d x x = 0) (x y : α) :
    @dist α (hd.toMetricSpace hzero).toDist x y = d x y := rfl

end IsMetametric

end Metametrics

/-! ### Väisälä's infimum extended Gromov product on $X \sqcup \delta_\infty X$ -/

section ExtGromovProductInf

variable {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]

/-- Every point of `Metric.GromovCompactification o` admits at least one representing sequence. -/
theorem exists_isRep (o : X) (z : Metric.GromovCompactification o) :
    ∃ u : ℕ → X, Metric.GromovCompactification.IsRep o z u := by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · exact ⟨fun _ ↦ x, (Metric.GromovCompactification.isRep_inl_iff x _).mpr rfl⟩
  · obtain ⟨u, hu, hmk⟩ := ξ.exists_rep
    exact ⟨u, (Metric.GromovCompactification.isRep_inr_iff ξ u).mpr ⟨hu, hmk⟩⟩

/-- Any two representing sequences of the same compactification point have `seqPairLiminf`
differing by at most $\delta$ in any slot. -/
private lemma seqPairLiminf_le_of_isRep_left {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    {o : X} {z : Metric.GromovCompactification o} {u u' : ℕ → X}
    (hu : Metric.GromovCompactification.IsRep o z u)
    (hu' : Metric.GromovCompactification.IsRep o z u') (v : ℕ → X) :
    Metric.seqPairLiminf o u v ≤ Metric.seqPairLiminf o u' v + ENNReal.ofReal δ := by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · rw [Metric.GromovCompactification.isRep_inl_iff] at hu hu'
    subst hu; subst hu'
    exact le_self_add
  · rw [Metric.GromovCompactification.isRep_inr_iff] at hu hu'
    obtain ⟨hu₁, hξ₁⟩ := hu
    obtain ⟨hu₂, hξ₂⟩ := hu'
    exact Metric.seqPairLiminf_le_of_gromovSeqEquiv_left hδ
      ((Metric.GromovBoundary.mk_eq_mk_iff hu₁ hu₂).mp (hξ₁.trans hξ₂.symm))

/-- Väisälä's infimum extended Gromov product $(z \mid w)_o \in [0, \infty]$ on
`Metric.GromovCompactification o`, defined as the infimum of `Metric.seqPairLiminf o u v` over all
representing sequences $u$ of $z$ and $v$ of $w$. -/
@[expose]
noncomputable def extGromovProductInf (o : X) (z w : Metric.GromovCompactification o) : ℝ≥0∞ :=
  ⨅ (u : ℕ → X) (_ : Metric.GromovCompactification.IsRep o z u)
    (v : ℕ → X) (_ : Metric.GromovCompactification.IsRep o w v),
    Metric.seqPairLiminf o u v

/-- Equational unfolding of `extGromovProductInf`. -/
theorem extGromovProductInf_def (o : X) (z w : Metric.GromovCompactification o) :
    extGromovProductInf o z w =
      ⨅ (u : ℕ → X) (_ : Metric.GromovCompactification.IsRep o z u)
        (v : ℕ → X) (_ : Metric.GromovCompactification.IsRep o w v),
        Metric.seqPairLiminf o u v :=
  rfl

/-- Symmetry of `extGromovProductInf`. -/
theorem extGromovProductInf_comm (o : X) (z w : Metric.GromovCompactification o) :
    extGromovProductInf o z w = extGromovProductInf o w z := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun u ↦ le_iInf fun hu ↦ ?_
    rw [Metric.seqPairLiminf_comm]
    exact iInf_le_of_le u <| iInf_le_of_le hu <| iInf_le_of_le v <| iInf_le_of_le hv le_rfl

/-- `extGromovProductInf` is bounded above by `Metric.seqPairLiminf` on any pair of representing
sequences. -/
theorem extGromovProductInf_le_seqPairLiminf {o : X} {z w : Metric.GromovCompactification o}
    {u v : ℕ → X} (hu : Metric.GromovCompactification.IsRep o z u)
    (hv : Metric.GromovCompactification.IsRep o w v) :
    extGromovProductInf o z w ≤ Metric.seqPairLiminf o u v :=
  iInf_le_of_le u <| iInf_le_of_le hu <| iInf_le_of_le v <| iInf_le_of_le hv le_rfl

/-- Universal lower-bound characterization of `extGromovProductInf`. -/
theorem le_extGromovProductInf_iff {o : X} {z w : Metric.GromovCompactification o} {r : ℝ≥0∞} :
    r ≤ extGromovProductInf o z w ↔
      ∀ u, Metric.GromovCompactification.IsRep o z u →
        ∀ v, Metric.GromovCompactification.IsRep o w v → r ≤ Metric.seqPairLiminf o u v := by
  simp only [extGromovProductInf_def, le_iInf_iff]

/-- The infimum extended Gromov product is bounded above by the supremum extended Gromov product
`Metric.extGromovProduct`. -/
theorem extGromovProductInf_le_extGromovProduct (o : X) (z w : Metric.GromovCompactification o) :
    extGromovProductInf o z w ≤ Metric.extGromovProduct o z w := by
  obtain ⟨u, hu⟩ := exists_isRep o z
  obtain ⟨v, hv⟩ := exists_isRep o w
  exact (extGromovProductInf_le_seqPairLiminf hu hv).trans
    (Metric.seqPairLiminf_le_extGromovProduct hu hv)

/-- Upper representative sandwich: `Metric.seqPairLiminf o u v` exceeds
`extGromovProductInf o z w` by at most $2\delta$. -/
theorem seqPairLiminf_le_extGromovProductInf_add {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    {o : X} {z w : Metric.GromovCompactification o} {u v : ℕ → X}
    (hu : Metric.GromovCompactification.IsRep o z u)
    (hv : Metric.GromovCompactification.IsRep o w v) :
    Metric.seqPairLiminf o u v ≤ extGromovProductInf o z w + ENNReal.ofReal (2 * δ) := by
  refine tsub_le_iff_right.mp (le_extGromovProductInf_iff.mpr fun u' hu' v' hv' ↦
    tsub_le_iff_right.mpr ?_)
  have h1 := seqPairLiminf_le_of_isRep_left hδ hu hu' v
  have h2 : Metric.seqPairLiminf o u' v ≤ Metric.seqPairLiminf o u' v' + ENNReal.ofReal δ := by
    rw [Metric.seqPairLiminf_comm o u' v, Metric.seqPairLiminf_comm o u' v']
    exact seqPairLiminf_le_of_isRep_left hδ hv hv' u'
  exact h1.trans ((add_le_add h2 le_rfl).trans_eq
    (by rw [add_assoc, ← ENNReal.ofReal_add hδ.nonneg hδ.nonneg, two_mul]))

/-- The supremum extended Gromov product exceeds `extGromovProductInf` by at most $2\delta$. -/
theorem extGromovProduct_le_extGromovProductInf_add {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (o : X) (z w : Metric.GromovCompactification o) :
    Metric.extGromovProduct o z w ≤ extGromovProductInf o z w + ENNReal.ofReal (2 * δ) := by
  rw [Metric.extGromovProduct_def]
  exact iSup_le fun _ ↦ iSup_le fun hu ↦ iSup_le fun _ ↦ iSup_le fun hv ↦
    seqPairLiminf_le_extGromovProductInf_add hδ hu hv

/-- On interior points `inl o x` and `inl o y`, `extGromovProductInf` equals the classical Gromov
product `(x ∣ y)_o`. -/
@[simp, grind =]
theorem extGromovProductInf_inl_inl (o x y : X) :
    extGromovProductInf o (.inl o x) (.inl o y) = ENNReal.ofReal (Metric.gromovProduct o x y) := by
  refine le_antisymm ?_ (le_extGromovProductInf_iff.mpr fun u hu v hv ↦ ?_)
  · simpa only [Metric.extGromovProduct_inl_inl] using
      extGromovProductInf_le_extGromovProduct o (.inl o x) (.inl o y)
  · rw [Metric.GromovCompactification.isRep_inl_iff] at hu hv
    subst hu; subst hv
    exact (Metric.seqPairLiminf_const_const o x y).ge

/-- Upper bound `(inl o x ∣ z)_o ≤ dist o x` for `extGromovProductInf`. -/
theorem extGromovProductInf_inl_le_dist (o x : X) (z : Metric.GromovCompactification o) :
    extGromovProductInf o (.inl o x) z ≤ ENNReal.ofReal (dist o x) :=
  (extGromovProductInf_le_extGromovProduct o (.inl o x) z).trans
    (Metric.extGromovProduct_inl_le_dist o x z)

/-- At the basepoint `inl o o`, `extGromovProductInf` vanishes identically. -/
@[simp, grind =]
theorem extGromovProductInf_inl_basepoint_left (o : X) (z : Metric.GromovCompactification o) :
    extGromovProductInf o (.inl o o) z = 0 :=
  le_antisymm (by simpa using extGromovProductInf_inl_le_dist o o z) bot_le

/-- Symmetry variant of `extGromovProductInf_inl_basepoint_left`. -/
@[simp, grind =]
theorem extGromovProductInf_inl_basepoint_right (o : X) (z : Metric.GromovCompactification o) :
    extGromovProductInf o z (.inl o o) = 0 := by
  rw [extGromovProductInf_comm, extGromovProductInf_inl_basepoint_left]

/-- $1$-Lipschitz variation of `extGromovProductInf` in an interior argument. -/
theorem extGromovProductInf_inl_le_add_dist (o x y : X) (z : Metric.GromovCompactification o) :
    extGromovProductInf o (.inl o x) z ≤
      extGromovProductInf o (.inl o y) z + ENNReal.ofReal (dist x y) :=
  tsub_le_iff_right.mp <| le_extGromovProductInf_iff.mpr fun u hu v hv ↦ tsub_le_iff_right.mpr <| by
    rw [Metric.GromovCompactification.isRep_inl_iff] at hu
    subst hu
    have hx : Metric.GromovCompactification.IsRep o (.inl o x) (fun _ ↦ x) :=
      (Metric.GromovCompactification.isRep_inl_iff x _).mpr rfl
    exact (extGromovProductInf_le_seqPairLiminf hx hv).trans
      (Metric.seqPairLiminf_const_le_add_dist o x y v)

/-- On boundary points, `extGromovProductInf` is bounded above by `Metric.boundaryGromovProduct`.
-/
theorem extGromovProductInf_inr_inr_le_boundaryGromovProduct (o : X)
    (ξ η : Metric.GromovBoundary o) :
    extGromovProductInf o (.inr o ξ) (.inr o η) ≤ Metric.boundaryGromovProduct o ξ η := by
  simpa only [Metric.extGromovProduct_inr_inr] using
    extGromovProductInf_le_extGromovProduct o (.inr o ξ) (.inr o η)

/-- On boundary points, `Metric.boundaryGromovProduct` exceeds `extGromovProductInf` by at most
$2\delta$. -/
theorem boundaryGromovProduct_le_extGromovProductInf_inr_inr_add {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (o : X) (ξ η : Metric.GromovBoundary o) :
    Metric.boundaryGromovProduct o ξ η ≤
      extGromovProductInf o (.inr o ξ) (.inr o η) + ENNReal.ofReal (2 * δ) :=
  tsub_le_iff_right.mp <| le_extGromovProductInf_iff.mpr fun u hu v hv ↦ tsub_le_iff_right.mpr <| by
    obtain ⟨hu', rfl⟩ := (Metric.GromovCompactification.isRep_inr_iff ξ u).mp hu
    obtain ⟨hv', rfl⟩ := (Metric.GromovCompactification.isRep_inr_iff η v).mp hv
    exact Metric.boundaryGromovProduct_le_seqPairLiminf_add hδ hu' hv'

/-- Direct upper bound on `extGromovProductInf` for explicit Gromov-sequence representatives. -/
theorem extGromovProductInf_inr_mk_le {o : X} {u v : ℕ → X}
    (hu : Metric.IsGromovSeq o u) (hv : Metric.IsGromovSeq o v) :
    extGromovProductInf o (.inr o (.mk u hu)) (.inr o (.mk v hv)) ≤
      Metric.seqPairLiminf o u v :=
  extGromovProductInf_le_seqPairLiminf
    ((Metric.GromovCompactification.isRep_inr_iff _ u).mpr ⟨hu, rfl⟩)
    ((Metric.GromovCompactification.isRep_inr_iff _ v).mpr ⟨hv, rfl⟩)

/-- Direct lower-sandwich bound on `extGromovProductInf` for explicit Gromov-sequence
representatives. -/
theorem seqPairLiminf_le_extGromovProductInf_inr_mk_add {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) {o : X} {u v : ℕ → X}
    (hu : Metric.IsGromovSeq o u) (hv : Metric.IsGromovSeq o v) :
    Metric.seqPairLiminf o u v ≤
      extGromovProductInf o (.inr o (.mk u hu)) (.inr o (.mk v hv)) + ENNReal.ofReal (2 * δ) :=
  seqPairLiminf_le_extGromovProductInf_add hδ
    ((Metric.GromovCompactification.isRep_inr_iff _ u).mpr ⟨hu, rfl⟩)
    ((Metric.GromovCompactification.isRep_inr_iff _ v).mpr ⟨hv, rfl⟩)

/-- At a boundary point `inr o ξ`, the self-product `extGromovProductInf` is `⊤`. -/
@[simp, grind =]
theorem extGromovProductInf_inr_self (o : X) (ξ : Metric.GromovBoundary o) :
    extGromovProductInf o (.inr o ξ) (.inr o ξ) = ⊤ :=
  eq_top_iff.mpr <| le_extGromovProductInf_iff.mpr fun u hu v hv ↦ by
    obtain ⟨hu', hξ₁⟩ := (Metric.GromovCompactification.isRep_inr_iff ξ u).mp hu
    obtain ⟨hv', hξ₂⟩ := (Metric.GromovCompactification.isRep_inr_iff ξ v).mp hv
    have heqv := (Metric.GromovBoundary.mk_eq_mk_iff hu' hv').mp (hξ₁.trans hξ₂.symm)
    exact (Metric.seqPairLiminf_eq_top_iff.mpr heqv).ge

/-- `extGromovProductInf o z w = ⊤` if and only if $z$ and $w$ are the same boundary point. -/
theorem extGromovProductInf_eq_top_iff (o : X) (z w : Metric.GromovCompactification o) :
    extGromovProductInf o z w = ⊤ ↔
      ∃ ξ : Metric.GromovBoundary o, z = .inr o ξ ∧ w = .inr o ξ := by
  refine ⟨fun htop ↦ ?_, ?_⟩
  · rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
    · exact absurd (top_le_iff.mp (htop ▸ extGromovProductInf_inl_le_dist o x w))
        ENNReal.ofReal_ne_top
    · rcases w.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨η, rfl⟩
      · rw [extGromovProductInf_comm] at htop
        exact absurd (top_le_iff.mp (htop ▸ extGromovProductInf_inl_le_dist o y (.inr o ξ)))
          ENNReal.ofReal_ne_top
      · have hbd : Metric.boundaryGromovProduct o ξ η = ⊤ :=
          top_le_iff.mp (htop ▸ extGromovProductInf_inr_inr_le_boundaryGromovProduct o ξ η)
        exact ⟨ξ, rfl, congrArg _ ((Metric.boundaryGromovProduct_eq_top_iff o ξ η).mp hbd).symm⟩
  · rintro ⟨ξ, rfl, rfl⟩
    exact extGromovProductInf_inr_self o ξ

/-- `extGromovProductInf o z (.inr o ξ) = ⊤` if and only if `z = .inr o ξ`. -/
@[simp, grind =]
theorem extGromovProductInf_inr_eq_top_iff (o : X) (z : Metric.GromovCompactification o)
    (ξ : Metric.GromovBoundary o) :
    extGromovProductInf o z (.inr o ξ) = ⊤ ↔ z = .inr o ξ := by
  rw [extGromovProductInf_eq_top_iff]
  exact ⟨fun ⟨η, hz, hη⟩ ↦
      hz.trans (congrArg _ (Metric.GromovCompactification.inr_inj.mp hη).symm),
    fun hz ↦ ⟨ξ, hz, rfl⟩⟩

/-- **Single-$\delta$ defect inequality** for `extGromovProductInf` on
`Metric.GromovCompactification o`: choosing a single representative sequence for the middle point
$w$ avoids the second $\delta$ loss. -/
theorem min_extGromovProductInf_le {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) (z w t : Metric.GromovCompactification o) :
    min (extGromovProductInf o z w) (extGromovProductInf o w t) ≤
      extGromovProductInf o z t + ENNReal.ofReal δ := by
  obtain ⟨q, hq⟩ := exists_isRep o w
  refine tsub_le_iff_right.mp (le_extGromovProductInf_iff.mpr fun u hu v hv ↦
    tsub_le_iff_right.mpr ?_)
  exact (min_le_min (extGromovProductInf_le_seqPairLiminf hu hq)
    (extGromovProductInf_le_seqPairLiminf hq hv)).trans
    (Metric.min_seqPairLiminf_le hδ o u q v)

/-- Filter convergence to `inr o ξ` in `Metric.GromovCompactification o` is equivalent to
`extGromovProductInf` tending to `⊤`. -/
theorem tendsto_inr_iff_extGromovProductInf {ι : Type*} {l : Filter ι} {o : X}
    {z : ι → Metric.GromovCompactification o} {ξ : Metric.GromovBoundary o} :
    Tendsto z l (𝓝 (.inr o ξ)) ↔
      Tendsto (fun i ↦ extGromovProductInf o (z i) (.inr o ξ)) l (𝓝 ⊤) := by
  rw [Metric.tendsto_inr_iff, ENNReal.tendsto_nhds_top_iff_nnreal,
    ENNReal.tendsto_nhds_top_iff_nnreal]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
    let r' : ℝ≥0 := ⟨(r : ℝ) + 2 * δ, by linarith [NNReal.coe_nonneg r, hδ.nonneg]⟩
    filter_upwards [h r'] with i hi
    refine (ENNReal.add_lt_add_iff_right (a := ENNReal.ofReal (2 * δ))
      ENNReal.ofReal_ne_top).mp ?_
    have hr' : (r : ℝ≥0∞) + ENNReal.ofReal (2 * δ) = (r' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := r), ← ENNReal.ofReal_coe_nnreal (p := r'),
        ← ENNReal.ofReal_add (NNReal.coe_nonneg r) (by linarith [hδ.nonneg])]
      rfl
    rw [hr']
    exact hi.trans_le (extGromovProduct_le_extGromovProductInf_add hδ o (z i) (.inr o ξ))
  · filter_upwards [h r] with i hi
    exact hi.trans_le (extGromovProductInf_le_extGromovProduct o (z i) (.inr o ξ))

/-- Composing `Metric.gromovBoundaryChangeBasepoint` from $p$ to $o$ and back to $p$ is the
identity. -/
@[simp, grind =]
theorem gromovBoundaryChangeBasepoint_apply_apply (p o : X) (ξ : Metric.GromovBoundary p) :
    Metric.gromovBoundaryChangeBasepoint o p
        (Metric.gromovBoundaryChangeBasepoint p o ξ) = ξ := by
  rw [← Metric.gromovBoundaryChangeBasepoint_symm p o]
  exact (Metric.gromovBoundaryChangeBasepoint p o).symm_apply_apply ξ

/-- Basepoint-change equivalence on `Metric.GromovCompactification`, acting as the identity on
interior points `X` and as `Metric.gromovBoundaryChangeBasepoint` on boundary points. -/
@[expose] def compactificationChangeBasepoint (p o : X) :
    Metric.GromovCompactification p ≃ Metric.GromovCompactification o where
  toFun z := Sum.elim (.inl o) (fun ξ ↦ .inr o (Metric.gromovBoundaryChangeBasepoint p o ξ)) z
  invFun z := Sum.elim (.inl p) (fun ξ ↦ .inr p (Metric.gromovBoundaryChangeBasepoint o p ξ)) z
  left_inv z := by
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
    · rfl
    · change Metric.GromovCompactification.inr p
        (Metric.gromovBoundaryChangeBasepoint o p
          (Metric.gromovBoundaryChangeBasepoint p o ξ)) = _
      rw [gromovBoundaryChangeBasepoint_apply_apply]
  right_inv z := by
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
    · rfl
    · change Metric.GromovCompactification.inr o
        (Metric.gromovBoundaryChangeBasepoint p o
          (Metric.gromovBoundaryChangeBasepoint o p ξ)) = _
      rw [gromovBoundaryChangeBasepoint_apply_apply]

/-- Action of `compactificationChangeBasepoint` on interior points. -/
@[simp, grind =]
theorem compactificationChangeBasepoint_inl (p o x : X) :
    compactificationChangeBasepoint p o (.inl p x) = .inl o x := rfl

/-- Action of `compactificationChangeBasepoint` on boundary points. -/
@[simp, grind =]
theorem compactificationChangeBasepoint_inr (p o : X) (ξ : Metric.GromovBoundary p) :
    compactificationChangeBasepoint p o (.inr p ξ) =
      .inr o (Metric.gromovBoundaryChangeBasepoint p o ξ) := rfl

/-- Inverse of `compactificationChangeBasepoint`. -/
@[simp, grind =]
theorem compactificationChangeBasepoint_symm (p o : X) :
    (compactificationChangeBasepoint p o).symm = compactificationChangeBasepoint o p := rfl

/-- A sequence $u : \mathbb{N} \to X$ represents $z$ at basepoint $p$ if and only if it represents
`compactificationChangeBasepoint p o z` at basepoint $o$. -/
theorem isRep_compactificationChangeBasepoint_iff (p o : X)
    (z : Metric.GromovCompactification p) (u : ℕ → X) :
    Metric.GromovCompactification.IsRep o (compactificationChangeBasepoint p o z) u ↔
      Metric.GromovCompactification.IsRep p z u := by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · simp
  · simp only [compactificationChangeBasepoint_inr, Metric.GromovCompactification.isRep_inr_iff]
    refine ⟨fun ⟨hu, hmk⟩ ↦ ⟨hu.changeBasepoint p, ?_⟩,
      fun ⟨hu, hmk⟩ ↦ ⟨hu.changeBasepoint o, ?_⟩⟩
    · have h := congrArg (Metric.gromovBoundaryChangeBasepoint o p) hmk
      simpa only [Metric.gromovBoundaryChangeBasepoint_mk,
        gromovBoundaryChangeBasepoint_apply_apply] using h
    · rw [← hmk, Metric.gromovBoundaryChangeBasepoint_mk]

omit [Metric.IsGromovHyperbolic X] in
private lemma seqPairLiminf_le_changeBasepoint_add (p o : X) (u v : ℕ → X) :
    Metric.seqPairLiminf p u v ≤ Metric.seqPairLiminf o u v + ENNReal.ofReal (dist o p) :=
  le_of_forall_lt_imp_le_of_dense fun _ hs ↦ by
    obtain ⟨N, hN⟩ := Metric.exists_nat_of_lt_seqPairLiminf hs
    refine tsub_le_iff_right.mp (Metric.le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦
      tsub_le_iff_right.mpr ((hN m hm n hn).le.trans ?_)⟩)
    rw [← ENNReal.ofReal_add (Metric.gromovProduct_nonneg o (u m) (v n)) dist_nonneg]
    have habs := (abs_le.mp (Metric.abs_gromovProduct_sub_le_dist o p (u m) (v n))).1
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Changing the basepoint from $p$ to $o$ shifts `extGromovProductInf` by at most `dist o p`. -/
theorem extGromovProductInf_le_compactificationChangeBasepoint_add (p o : X)
    (z w : Metric.GromovCompactification p) :
    extGromovProductInf p z w ≤
      extGromovProductInf o (compactificationChangeBasepoint p o z)
        (compactificationChangeBasepoint p o w) + ENNReal.ofReal (dist o p) :=
  tsub_le_iff_right.mp <| le_extGromovProductInf_iff.mpr fun u hu v hv ↦ tsub_le_iff_right.mpr <| by
    have hu' := (isRep_compactificationChangeBasepoint_iff p o z u).mp hu
    have hv' := (isRep_compactificationChangeBasepoint_iff p o w v).mp hv
    exact (extGromovProductInf_le_seqPairLiminf hu' hv').trans
      (seqPairLiminf_le_changeBasepoint_add p o u v)

end ExtGromovProductInf

/-! ### Premetric $\tau_{\epsilon, o}$ on $X \sqcup \delta_\infty X$ -/

section TauPremetric

variable {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]

/-- Väisälä's exponential premetric $\tau_{\epsilon, o}(z, w) := e^{-\epsilon (z \mid w)_o}$ on
`Metric.GromovCompactification o`, vanishing when $(z \mid w)_o = \infty$. -/
@[expose]
noncomputable def tauPremetric (o : X) (ε : ℝ) (z w : Metric.GromovCompactification o) : ℝ :=
  Metric.expNegMulENNReal ε (extGromovProductInf o z w)

/-- Equational unfolding of `tauPremetric`. -/
theorem tauPremetric_def (o : X) (ε : ℝ) (z w : Metric.GromovCompactification o) :
    tauPremetric o ε z w = Metric.expNegMulENNReal ε (extGromovProductInf o z w) := rfl
/-- `tauPremetric` is everywhere nonnegative. -/
theorem tauPremetric_nonneg (o : X) (ε : ℝ) (z w : Metric.GromovCompactification o) :
    0 ≤ tauPremetric o ε z w := Metric.expNegMulENNReal_nonneg ε _
/-- For $\epsilon \ge 0$, `tauPremetric o ε z w ≤ 1`. -/
theorem tauPremetric_le_one (o : X) {ε : ℝ} (hε : 0 ≤ ε)
    (z w : Metric.GromovCompactification o) : tauPremetric o ε z w ≤ 1 :=
  Metric.expNegMulENNReal_le_one hε _
/-- `tauPremetric` is symmetric. -/
theorem tauPremetric_comm (o : X) (ε : ℝ) (z w : Metric.GromovCompactification o) :
    tauPremetric o ε z w = tauPremetric o ε w z := by
  rw [tauPremetric_def, tauPremetric_def, extGromovProductInf_comm]

/-- On interior points `inl o x` and `inl o y`, `tauPremetric` equals
$e^{-\epsilon (x \mid y)_o}$. -/
@[simp, grind =] theorem tauPremetric_inl_inl (o : X) (ε : ℝ) (x y : X) :
    tauPremetric o ε (.inl o x) (.inl o y) = Real.exp (-ε * Metric.gromovProduct o x y) := by
  rw [tauPremetric_def, extGromovProductInf_inl_inl,
    Metric.expNegMulENNReal_ofReal ε (Metric.gromovProduct_nonneg o x y)]

/-- At the basepoint `inl o o`, `tauPremetric` equals $1$. -/
@[simp, grind =] theorem tauPremetric_inl_basepoint_left (o : X) (ε : ℝ)
    (z : Metric.GromovCompactification o) : tauPremetric o ε (.inl o o) z = 1 := by
  simp [tauPremetric_def]

/-- Lower bound $e^{-\epsilon\,\mathrm{dist}(o, x)} \le \tau_{\epsilon, o}(\mathrm{inl}\,x, z)$ for
$\epsilon \ge 0$. -/
theorem exp_neg_mul_dist_le_tauPremetric_inl (o : X) {ε : ℝ} (hε : 0 ≤ ε) (x : X)
    (z : Metric.GromovCompactification o) :
    Real.exp (-ε * dist o x) ≤ tauPremetric o ε (.inl o x) z := by
  simpa only [tauPremetric_def, Metric.expNegMulENNReal_ofReal ε dist_nonneg] using
    Metric.expNegMulENNReal_anti hε (extGromovProductInf_inl_le_dist o x z)

/-- At any boundary point `inr o ξ`, `tauPremetric` vanishes on the diagonal. -/
@[simp, grind =] theorem tauPremetric_inr_self (o : X) (ε : ℝ) (ξ : Metric.GromovBoundary o) :
    tauPremetric o ε (.inr o ξ) (.inr o ξ) = 0 := by simp [tauPremetric_def]

/-- `tauPremetric o ε z w = 0` if and only if $z$ and $w$ coincide with the same boundary point. -/
theorem tauPremetric_eq_zero_iff (o : X) (ε : ℝ) (z w : Metric.GromovCompactification o) :
    tauPremetric o ε z w = 0 ↔
      ∃ ξ : Metric.GromovBoundary o, z = .inr o ξ ∧ w = .inr o ξ := by
  rw [tauPremetric_def, Metric.expNegMulENNReal_eq_zero_iff, extGromovProductInf_eq_top_iff]

/-- Distinct points of `Metric.GromovCompactification o` have strictly positive `tauPremetric`. -/
theorem tauPremetric_pos_of_ne (o : X) (ε : ℝ) {z w : Metric.GromovCompactification o}
    (hne : z ≠ w) : 0 < tauPremetric o ε z w :=
  lt_of_le_of_ne (tauPremetric_nonneg o ε z w) fun h0 ↦
    let ⟨_, hz, hw⟩ := (tauPremetric_eq_zero_iff o ε z w).mp h0.symm
    hne (hz.trans hw.symm)

/-- On boundary points, `Metric.visualPremetric` is bounded above by `tauPremetric` for
$\epsilon \ge 0$. -/
theorem visualPremetric_le_tauPremetric_inr (o : X) {ε : ℝ} (hε : 0 ≤ ε)
    (ξ η : Metric.GromovBoundary o) :
    Metric.visualPremetric o ε ξ η ≤ tauPremetric o ε (.inr o ξ) (.inr o η) :=
  Metric.expNegMulENNReal_anti hε (extGromovProductInf_inr_inr_le_boundaryGromovProduct o ξ η)

/-- On boundary points, `tauPremetric` is bounded above by $e^{2 \epsilon \delta}$ times
`Metric.visualPremetric`. -/
theorem tauPremetric_inr_le_exp_mul_visualPremetric {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (o : X) {ε : ℝ} (hε : 0 ≤ ε)
    (ξ η : Metric.GromovBoundary o) :
    tauPremetric o ε (.inr o ξ) (.inr o η) ≤
      Real.exp (2 * ε * δ) * Metric.visualPremetric o ε ξ η := by
  have hanti := Metric.expNegMulENNReal_anti hε
    (boundaryGromovProduct_le_extGromovProductInf_inr_inr_add hδ o ξ η)
  rw [Metric.expNegMulENNReal_add_ofReal ε _ (by linarith [hδ.nonneg])] at hanti
  have hexp : Real.exp (2 * ε * δ) * Real.exp (-ε * (2 * δ)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  calc tauPremetric o ε (.inr o ξ) (.inr o η)
      = Real.exp (2 * ε * δ) *
          (Real.exp (-ε * (2 * δ)) * tauPremetric o ε (.inr o ξ) (.inr o η)) := by
            rw [← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (2 * ε * δ) * Metric.visualPremetric o ε ξ η :=
          mul_le_mul_of_nonneg_left hanti (Real.exp_pos _).le

/-- **Single-$\delta$ quasi-ultrametric inequality** for `tauPremetric`: in a $\delta$-hyperbolic
space, $\tau_{\epsilon, o}(z, t) \le e^{\epsilon \delta} \max(\tau_{\epsilon, o}(z, w),
\tau_{\epsilon, o}(w, t))$ for all $\epsilon \ge 0$. -/
theorem tauPremetric_quasi_ultrametric {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 ≤ ε) (z w t : Metric.GromovCompactification o) :
    tauPremetric o ε z t ≤
      Real.exp (ε * δ) * max (tauPremetric o ε z w) (tauPremetric o ε w t) := by
  have hanti := Metric.expNegMulENNReal_anti hε (min_extGromovProductInf_le hδ o z w t)
  rw [Metric.expNegMulENNReal_add_ofReal ε _ hδ.nonneg, Metric.expNegMulENNReal_min hε] at hanti
  have hexp : Real.exp (ε * δ) * Real.exp (-ε * δ) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  calc tauPremetric o ε z t
      = Real.exp (ε * δ) * (Real.exp (-ε * δ) * tauPremetric o ε z t) := by
          rw [← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (ε * δ) * max (tauPremetric o ε z w) (tauPremetric o ε w t) :=
          mul_le_mul_of_nonneg_left hanti (Real.exp_pos _).le

/-- In a $0$-hyperbolic space, `tauPremetric` satisfies the exact ultrametric inequality for all
$\epsilon \ge 0$. -/
theorem tauPremetric_ultrametric_of_zero (h0 : Metric.IsGromovHyperbolicWith 0 X)
    (o : X) {ε : ℝ} (hε : 0 ≤ ε) (z w t : Metric.GromovCompactification o) :
    tauPremetric o ε z t ≤ max (tauPremetric o ε z w) (tauPremetric o ε w t) := by
  simpa using tauPremetric_quasi_ultrametric h0 o hε z w t

/-- Changing the basepoint from $p$ to $o$ scales `tauPremetric` by at most $e^{\epsilon |o - p|}$
for $\epsilon \ge 0$. -/
theorem tauPremetric_compactificationChangeBasepoint_le (p o : X) {ε : ℝ} (hε : 0 ≤ ε)
    (z w : Metric.GromovCompactification p) :
    tauPremetric o ε (compactificationChangeBasepoint p o z)
        (compactificationChangeBasepoint p o w) ≤
      Real.exp (ε * dist o p) * tauPremetric p ε z w := by
  have hanti := Metric.expNegMulENNReal_anti hε
    (extGromovProductInf_le_compactificationChangeBasepoint_add p o z w)
  rw [Metric.expNegMulENNReal_add_ofReal ε _ dist_nonneg] at hanti
  have hexp : Real.exp (ε * dist o p) * Real.exp (-ε * dist o p) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  calc tauPremetric o ε (compactificationChangeBasepoint p o z)
          (compactificationChangeBasepoint p o w)
      = Real.exp (ε * dist o p) * (Real.exp (-ε * dist o p) *
          tauPremetric o ε (compactificationChangeBasepoint p o z)
            (compactificationChangeBasepoint p o w)) := by rw [← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (ε * dist o p) * tauPremetric p ε z w :=
          mul_le_mul_of_nonneg_left hanti (Real.exp_pos _).le

end TauPremetric

/-! ### Nonempty chain-infimum construction and $K^2 \le 2$ bisection theorem -/

section PosChainInf

variable {α : Type*}

/-- Set of `Metric.chainLength` values over all nonempty finite chains ($k \ge 1$) from $x$ to $y$.
Requiring $k \ge 1$ preserves positive self-distances $d(x, x) > 0$ for metametrics. -/
@[expose] def posChainSet (ρ : α → α → ℝ) (x y : α) : Set ℝ :=
  {r : ℝ | ∃ (k : ℕ) (c : ℕ → α), 1 ≤ k ∧ c 0 = x ∧ c k = y ∧ r = Metric.chainLength ρ k c}

/-- Equational unfolding of `posChainSet`. -/
theorem posChainSet_def (ρ : α → α → ℝ) (x y : α) :
    posChainSet ρ x y =
      {r : ℝ | ∃ (k : ℕ) (c : ℕ → α),
        1 ≤ k ∧ c 0 = x ∧ c k = y ∧ r = Metric.chainLength ρ k c} := rfl
/-- Membership characterization for `posChainSet`. -/
@[simp, grind =] theorem mem_posChainSet_iff (ρ : α → α → ℝ) (x y : α) (r : ℝ) :
    r ∈ posChainSet ρ x y ↔
      ∃ (k : ℕ) (c : ℕ → α), 1 ≤ k ∧ c 0 = x ∧ c k = y ∧ r = Metric.chainLength ρ k c := Iff.rfl
/-- `posChainSet ρ x y` is nonempty, witnessed by the single-step chain $k = 1$. -/
theorem nonempty_posChainSet (ρ : α → α → ℝ) (x y : α) : (posChainSet ρ x y).Nonempty :=
  ⟨ρ x y, 1, fun i ↦ if i = 0 then x else y, le_rfl, by simp, by simp, by simp⟩
/-- `posChainSet ρ x y` is bounded below by $0$ when $\rho$ is nonnegative. -/
theorem bddBelow_posChainSet {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v) (x y : α) :
    BddBelow (posChainSet ρ x y) :=
  ⟨0, fun _ ⟨k, c, _, _, _, hr⟩ ↦ hr ▸ Metric.chainLength_nonneg hρ k c⟩

/-- Infimum of `Metric.chainLength` over all nonempty finite chains ($k \ge 1$) from $x$ to $y$. -/
@[expose] noncomputable def posChainInf (ρ : α → α → ℝ) (x y : α) : ℝ := sInf (posChainSet ρ x y)

/-- Equational unfolding of `posChainInf`. -/
theorem posChainInf_def (ρ : α → α → ℝ) (x y : α) :
    posChainInf ρ x y = sInf (posChainSet ρ x y) := rfl
/-- `posChainInf` is bounded above by the length of any nonempty chain connecting $x$ to $y$. -/
theorem posChainInf_le_chainLength {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    {x y : α} {k : ℕ} {c : ℕ → α} (hk1 : 1 ≤ k) (h0 : c 0 = x) (hk : c k = y) :
    posChainInf ρ x y ≤ Metric.chainLength ρ k c :=
  csInf_le (bddBelow_posChainSet hρ x y) ⟨k, c, hk1, h0, hk, rfl⟩
/-- `posChainInf ρ x y` is bounded above by the single-step weight $\rho(x, y)$. -/
theorem posChainInf_le {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v) (x y : α) :
    posChainInf ρ x y ≤ ρ x y :=
  csInf_le (bddBelow_posChainSet hρ x y)
    ⟨1, fun i ↦ if i = 0 then x else y, le_rfl, by simp, by simp, by simp⟩
/-- `posChainInf` is nonnegative whenever $\rho$ is nonnegative. -/
theorem posChainInf_nonneg {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v) (x y : α) :
    0 ≤ posChainInf ρ x y :=
  Real.sInf_nonneg fun _ ⟨k, c, _, _, _, hr⟩ ↦ hr ▸ Metric.chainLength_nonneg hρ k c
/-- If $\rho$ is nonnegative and $\rho(x, x) = 0$, then `posChainInf ρ x x = 0`. -/
theorem posChainInf_eq_zero_of_self_eq_zero {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    {x : α} (hx : ρ x x = 0) : posChainInf ρ x x = 0 :=
  le_antisymm ((posChainInf_le hρ x x).trans_eq hx) (posChainInf_nonneg hρ x x)
/-- `posChainInf` is symmetric whenever $\rho$ is symmetric. -/
theorem posChainInf_comm {ρ : α → α → ℝ} (hcomm : ∀ u v, ρ u v = ρ v u) (x y : α) :
    posChainInf ρ x y = posChainInf ρ y x := by
  have hsub : ∀ u v : α, posChainSet ρ u v ⊆ posChainSet ρ v u :=
    fun u v _ ⟨k, c, hk1, h0, hk, hr⟩ ↦
      ⟨k, fun i ↦ c (k - i), hk1, by simpa using hk, by simpa using h0,
        hr.trans (Metric.chainLength_reverse hcomm k c).symm⟩
  rw [posChainInf_def, posChainInf_def, Set.Subset.antisymm (hsub x y) (hsub y x)]

/-- `posChainInf` satisfies the triangle inequality for every nonnegative $\rho$. -/
theorem posChainInf_triangle {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v) (x y z : α) :
    posChainInf ρ x z ≤ posChainInf ρ x y + posChainInf ρ y z := by
  have hstep : ∀ r₁ ∈ posChainSet ρ x y, ∀ r₂ ∈ posChainSet ρ y z,
      posChainInf ρ x z ≤ r₁ + r₂ := by
    rintro _ ⟨k₁, c₁, hk1_pos, h01, hk1, rfl⟩ _ ⟨k₂, c₂, hk2_pos, h02, hk2, rfl⟩
    let c : ℕ → α := fun i ↦ if i ≤ k₁ then c₁ i else c₂ (i - k₁)
    have hc0 : c 0 = x := by dsimp only [c]; split_ifs <;> [exact h01; omega]
    have hck : c (k₁ + k₂) = z := by
      dsimp only [c]; split_ifs
      · omega
      · simpa only [Nat.add_sub_cancel_left] using hk2
    rw [← Metric.chainLength_append ρ (hk1.trans h02.symm)]
    exact posChainInf_le_chainLength hρ (by omega) hc0 hck
  have h1 : ∀ r₁ ∈ posChainSet ρ x y, posChainInf ρ x z - r₁ ≤ posChainInf ρ y z :=
    fun r₁ hr₁ ↦ le_csInf (nonempty_posChainSet ρ y z) fun r₂ hr₂ ↦ by
      linarith [hstep r₁ hr₁ r₂ hr₂]
  have h2 : posChainInf ρ x z - posChainInf ρ y z ≤ posChainInf ρ x y :=
    le_csInf (nonempty_posChainSet ρ x y) fun r₁ hr₁ ↦ by linarith [h1 r₁ hr₁]
  linarith

/-- Functorial scaling of `posChainInf`: if $\rho_2(f(u), f(v)) \le C \rho_1(u, v)$ with $C \ge 0$,
then `posChainInf ρ₂ (f x) (f y) ≤ C * posChainInf ρ₁ x y`. -/
theorem posChainInf_map_le_mul {β : Type*} {ρ₁ : α → α → ℝ} {ρ₂ : β → β → ℝ}
    (hρ₂ : ∀ u v, 0 ≤ ρ₂ u v) (f : α → β) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ u v, ρ₂ (f u) (f v) ≤ C * ρ₁ u v) (x y : α) :
    posChainInf ρ₂ (f x) (f y) ≤ C * posChainInf ρ₁ x y := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · rw [zero_mul]
    exact (posChainInf_le hρ₂ (f x) (f y)).trans (by simpa using hle x y)
  · rw [← div_le_iff₀' hC_pos]
    refine le_csInf (nonempty_posChainSet ρ₁ x y) fun r ⟨k, c, hk1, h0, hk, hr⟩ ↦ ?_
    rw [div_le_iff₀' hC_pos, hr]
    refine (posChainInf_le_chainLength hρ₂ (c := f ∘ c) hk1 (by simp [h0]) (by simp [hk])).trans ?_
    rw [Metric.chainLength_def, Metric.chainLength_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hle (c i) (c (i + 1))

private lemma chainLength_split (ρ : α → α → ℝ) {m k : ℕ} (hmk : m ≤ k) (c : ℕ → α) :
    Metric.chainLength ρ k c =
      Metric.chainLength ρ m c + Metric.chainLength ρ (k - m) (fun i ↦ c (m + i)) := by
  have hk : k = m + (k - m) := (Nat.add_sub_of_le hmk).symm
  conv_lhs => rw [hk, Metric.chainLength_def, Finset.sum_range_add]
  simp only [Metric.chainLength_def, Nat.add_assoc]

/-- For an ultrametric premetric (without assuming $\rho(u, u) = 0$), every nonempty chain
($k \ge 1$) satisfies $\rho(c_0, c_k) \le \mathrm{chainLength}\,\rho\,k\,c$. -/
theorem le_posChainLength_of_ultrametric {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    (hultra : ∀ u v w, ρ u w ≤ max (ρ u v) (ρ v w)) {k : ℕ} (hk1 : 1 ≤ k) (c : ℕ → α) :
    ρ (c 0) (c k) ≤ Metric.chainLength ρ k c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, Metric.chainLength_succ]
    exact (hultra (c 0) (c (1 + m)) (c (1 + m + 1))).trans (max_le
      ((ih (Nat.le_add_right 1 m)).trans (le_add_of_nonneg_right (hρ _ _)))
      (le_add_of_nonneg_left (Metric.chainLength_nonneg hρ (1 + m) c)))

/-- For an ultrametric premetric (without assuming $\rho(u, u) = 0$), `posChainInf ρ` equals $\rho$
identically. -/
theorem posChainInf_eq_of_ultrametric {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    (hultra : ∀ u v w, ρ u w ≤ max (ρ u v) (ρ v w)) (x y : α) :
    posChainInf ρ x y = ρ x y :=
  le_antisymm (posChainInf_le hρ x y)
    (le_csInf (nonempty_posChainSet ρ x y) fun _ ⟨k, c, hk1, h0, hk, hr⟩ ↦ by
      rw [hr, ← h0, ← hk]; exact le_posChainLength_of_ultrametric hρ hultra hk1 c)

/-- **$K^2 \le 2$ chain-bisection inequality**: if $\rho \ge 0$, $1 \le K$, $K^2 \le 2$, and
$\rho(u, w) \le K \max(\rho(u, v), \rho(v, w))$, then every nonempty chain ($k \ge 1$) satisfies
$\rho(c_0, c_k) \le 2\,\mathrm{chainLength}\,\rho\,k\,c$ (with no diagonal assumption on $\rho$). -/
theorem le_two_mul_chainLength_of_sq_le_two {ρ : α → α → ℝ} {K : ℝ}
    (hρ : ∀ u v, 0 ≤ ρ u v) (hK1 : 1 ≤ K) (hK2 : K ^ 2 ≤ 2)
    (hquasi : ∀ u v w, ρ u w ≤ K * max (ρ u v) (ρ v w))
    {k : ℕ} (hk1 : 1 ≤ k) (c : ℕ → α) :
    ρ (c 0) (c k) ≤ 2 * Metric.chainLength ρ k c := by
  induction k using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    by_cases hk_eq : k = 1
    · subst hk_eq; rw [Metric.chainLength_one]; linarith [hρ (c 0) (c 1)]
    · classical
      have hk2 : 2 ≤ k := by omega
      let S : ℝ := Metric.chainLength ρ k c
      have hS0 : 0 ≤ S := Metric.chainLength_nonneg hρ k c
      have hK0 : 0 ≤ K := by linarith
      have hKS : K * S ≤ 2 * S := by nlinarith
      let P : ℕ → ℝ := fun j ↦ Metric.chainLength ρ j c
      let F : Finset ℕ := (Finset.range k).filter (fun j ↦ P j ≤ S / 2)
      have h0F : 0 ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simp [P, div_nonneg hS0 zero_le_two]⟩
      let m : ℕ := F.max' ⟨0, h0F⟩
      have hmF : m ∈ F := Finset.max'_mem F ⟨0, h0F⟩
      have hm_lt : m < k := Finset.mem_range.mp (Finset.mem_filter.mp hmF).1
      have hm_le : P m ≤ S / 2 := (Finset.mem_filter.mp hmF).2
      by_cases hmk : m + 1 = k
      · have hleft : ρ (c 0) (c m) ≤ S :=
          (ih m hm_lt (by omega) c).trans (by linarith)
        have hstep : ρ (c m) (c k) ≤ S := by
          have hsum : S = P m + ρ (c m) (c k) := by
            dsimp only [S, P]
            rw [← hmk, Metric.chainLength_succ]
          linarith [Metric.chainLength_nonneg hρ m c]
        exact (hquasi (c 0) (c m) (c k)).trans
          ((mul_le_mul_of_nonneg_left (max_le hleft hstep) hK0).trans hKS)
      · have hm1_lt : m + 1 < k := by omega
        have hm1_le : m + 1 ≤ k := hm1_lt.le
        have hm1_gt : S / 2 < P (m + 1) := by_contra fun hle ↦
          (Nat.lt_succ_self m).not_ge (Finset.le_max' F (m + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt, le_of_not_gt hle⟩))
        let c' : ℕ → α := fun i ↦ c (m + 1 + i)
        have hsplit : S = P (m + 1) + Metric.chainLength ρ (k - (m + 1)) c' :=
          chainLength_split ρ hm1_le c
        have hright_sum : Metric.chainLength ρ (k - (m + 1)) c' ≤ S / 2 := by linarith
        have hright : ρ (c (m + 1)) (c k) ≤ S := by
          have hc' := (ih (k - (m + 1)) (by omega) (by omega) c').trans
            (by linarith [hright_sum] : 2 * Metric.chainLength ρ (k - (m + 1)) c' ≤ S)
          have hidx : m + 1 + (k - (m + 1)) = k := Nat.add_sub_of_le hm1_le
          dsimp only [c'] at hc'
          rwa [Nat.add_zero, hidx] at hc'
        have hmid : ρ (c m) (c (m + 1)) ≤ S := by
          have hP_succ : P (m + 1) = P m + ρ (c m) (c (m + 1)) := Metric.chainLength_succ ρ m c
          have hrem0 : 0 ≤ Metric.chainLength ρ (k - (m + 1)) c' :=
            Metric.chainLength_nonneg hρ _ c'
          linarith [Metric.chainLength_nonneg hρ m c]
        by_cases hm0 : m = 0
        · rw [hm0, zero_add] at hmid hright
          exact (hquasi (c 0) (c 1) (c k)).trans
            ((mul_le_mul_of_nonneg_left (max_le hmid hright) hK0).trans hKS)
        · have hleft : ρ (c 0) (c m) ≤ S :=
            (ih m hm_lt (by omega) c).trans (by linarith)
          have h01 : ρ (c 0) (c (m + 1)) ≤ K * S :=
            (hquasi (c 0) (c m) (c (m + 1))).trans
              (mul_le_mul_of_nonneg_left (max_le hleft hmid) hK0)
          have hrightK : ρ (c (m + 1)) (c k) ≤ K * S := hright.trans (by nlinarith)
          refine (hquasi (c 0) (c (m + 1)) (c k)).trans ?_
          exact (mul_le_mul_of_nonneg_left (max_le h01 hrightK) hK0).trans (by nlinarith)

/-- **$K^2 \le 2$ chain-infimum theorem**: under $\rho \ge 0$, $1 \le K$, $K^2 \le 2$, and
$K$-quasi-ultrametricity, $\frac{1}{2} \rho(x, y) \le \mathrm{posChainInf}\,\rho\,x\,y$ for all
$x, y$. -/
theorem half_le_posChainInf_of_sq_le_two {ρ : α → α → ℝ} {K : ℝ}
    (hρ : ∀ u v, 0 ≤ ρ u v) (hK1 : 1 ≤ K) (hK2 : K ^ 2 ≤ 2)
    (hquasi : ∀ u v w, ρ u w ≤ K * max (ρ u v) (ρ v w)) (x y : α) :
    ρ x y / 2 ≤ posChainInf ρ x y :=
  le_csInf (nonempty_posChainSet ρ x y) fun _ ⟨k, c, hk1, h0, hk, hr⟩ ↦ by
    rw [hr, ← h0, ← hk]
    linarith [le_two_mul_chainLength_of_sq_le_two hρ hK1 hK2 hquasi hk1 c]

end PosChainInf

/-! ### Metametric $\theta_{\epsilon, o}$ on $X \sqcup \delta_\infty X$ and boundary metric -/

section ThetaMetametric

private lemma exp_two_fifths_lt_two : Real.exp (2 / 5 : ℝ) < 2 := by
  have h1 : (3 / 5 : ℝ) ≤ Real.exp (-2 / 5 : ℝ) := by
    linarith [Real.add_one_le_exp (-2 / 5 : ℝ)]
  have hprod : Real.exp (2 / 5 : ℝ) * Real.exp (-2 / 5 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hmul : Real.exp (2 / 5 : ℝ) * (3 / 5) ≤ 1 := by
    nlinarith [Real.exp_pos (2 / 5 : ℝ)]
  linarith

private lemma two_fifths_lt_log_two : (2 / 5 : ℝ) < Real.log 2 :=
  (Real.lt_log_iff_exp_lt zero_lt_two).mpr exp_two_fifths_lt_two

private lemma exp_sq_le_two_of_lt_one_fifth {x : ℝ} (hx : x < 1 / 5) :
    (Real.exp x) ^ 2 ≤ 2 := by
  have hsq : (Real.exp x) ^ 2 = Real.exp (2 * x) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hsq]
  exact (Real.exp_le_exp.mpr (by linarith)).trans exp_two_fifths_lt_two.le

variable {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]

/-- Väisälä's function $\theta_{\epsilon, o}$ on `Metric.GromovCompactification o`, defined as the
nonempty chain infimum `posChainInf (tauPremetric o ε)`. -/
@[expose]
noncomputable def thetaMetametric (o : X) (ε : ℝ) (z w : Metric.GromovCompactification o) : ℝ :=
  posChainInf (tauPremetric o ε) z w

/-- Equational unfolding of `thetaMetametric`. -/
theorem thetaMetametric_def (o : X) (ε : ℝ) (z w : Metric.GromovCompactification o) :
    thetaMetametric o ε z w = posChainInf (tauPremetric o ε) z w := rfl
/-- `thetaMetametric` is everywhere nonnegative. -/
theorem thetaMetametric_nonneg (o : X) (ε : ℝ) (z w : Metric.GromovCompactification o) :
    0 ≤ thetaMetametric o ε z w := posChainInf_nonneg (tauPremetric_nonneg o ε) z w
/-- `thetaMetametric` is symmetric. -/
theorem thetaMetametric_comm (o : X) (ε : ℝ) (z w : Metric.GromovCompactification o) :
    thetaMetametric o ε z w = thetaMetametric o ε w z :=
  posChainInf_comm (tauPremetric_comm o ε) z w
/-- `thetaMetametric` satisfies the triangle inequality. -/
theorem thetaMetametric_triangle (o : X) (ε : ℝ) (z w t : Metric.GromovCompactification o) :
    thetaMetametric o ε z t ≤ thetaMetametric o ε z w + thetaMetametric o ε w t :=
  posChainInf_triangle (tauPremetric_nonneg o ε) z w t
/-- Upper bound $\theta_{\epsilon, o}(z, w) \le \tau_{\epsilon, o}(z, w)$ on
`Metric.GromovCompactification o`. -/
theorem thetaMetametric_le_tauPremetric (o : X) (ε : ℝ) (z w : Metric.GromovCompactification o) :
    thetaMetametric o ε z w ≤ tauPremetric o ε z w := posChainInf_le (tauPremetric_nonneg o ε) z w
/-- For $\epsilon \ge 0$, `thetaMetametric o ε z w ≤ 1`. -/
theorem thetaMetametric_le_one (o : X) {ε : ℝ} (hε : 0 ≤ ε)
    (z w : Metric.GromovCompactification o) : thetaMetametric o ε z w ≤ 1 :=
  (thetaMetametric_le_tauPremetric o ε z w).trans (tauPremetric_le_one o hε z w)
/-- At any boundary point `inr o ξ`, `thetaMetametric` vanishes on the diagonal. -/
@[simp, grind =] theorem thetaMetametric_inr_self (o : X) (ε : ℝ) (ξ : Metric.GromovBoundary o) :
    thetaMetametric o ε (.inr o ξ) (.inr o ξ) = 0 :=
  posChainInf_eq_zero_of_self_eq_zero (tauPremetric_nonneg o ε) (tauPremetric_inr_self o ε ξ)

/-- In a $0$-hyperbolic space, `thetaMetametric` equals `tauPremetric` identically for all
$\epsilon \ge 0$. -/
theorem thetaMetametric_eq_tauPremetric_of_zero (h0 : Metric.IsGromovHyperbolicWith 0 X)
    (o : X) {ε : ℝ} (hε : 0 ≤ ε) (z w : Metric.GromovCompactification o) :
    thetaMetametric o ε z w = tauPremetric o ε z w :=
  posChainInf_eq_of_ultrametric (tauPremetric_nonneg o ε)
    (tauPremetric_ultrametric_of_zero h0 o hε) z w

/-- Lower bound $\frac{1}{2} \tau_{\epsilon, o}(z, w) \le \theta_{\epsilon, o}(z, w)$ on
`Metric.GromovCompactification o` when $X$ is $\delta$-hyperbolic, $0 < \epsilon$, and
$\epsilon \delta < 1 / 5$. -/
theorem half_tauPremetric_le_thetaMetametric {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5)
    (z w : Metric.GromovCompactification o) :
    tauPremetric o ε z w / 2 ≤ thetaMetametric o ε z w :=
  half_le_posChainInf_of_sq_le_two (tauPremetric_nonneg o ε)
    (Real.one_le_exp (mul_nonneg hε.le hδ.nonneg))
    (exp_sq_le_two_of_lt_one_fifth hεδ)
    (tauPremetric_quasi_ultrametric hδ o hε.le) z w

/-- Two-sided Väisälä metametric bounds $\tau_{\epsilon, o}(z, w) / 2 \le \theta_{\epsilon, o}(z, w)
\le \tau_{\epsilon, o}(z, w)$ on `Metric.GromovCompactification o` for $0 < \epsilon$ and
$\epsilon \delta < 1 / 5$. -/
theorem thetaMetametric_bounds {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5)
    (z w : Metric.GromovCompactification o) :
    tauPremetric o ε z w / 2 ≤ thetaMetametric o ε z w ∧
      thetaMetametric o ε z w ≤ tauPremetric o ε z w :=
  ⟨half_tauPremetric_le_thetaMetametric hδ o hε hεδ z w, thetaMetametric_le_tauPremetric o ε z w⟩

/-- Under $0 < \epsilon$ and $\epsilon \delta < 1 / 5$, `thetaMetametric o ε z w = 0` if and only
if $z$ and $w$ coincide with the same boundary point. -/
theorem thetaMetametric_eq_zero_iff {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5)
    (z w : Metric.GromovCompactification o) :
    thetaMetametric o ε z w = 0 ↔
      ∃ ξ : Metric.GromovBoundary o, z = .inr o ξ ∧ w = .inr o ξ := by
  rw [← tauPremetric_eq_zero_iff o ε z w]
  refine ⟨fun h0 ↦ le_antisymm ?_ (tauPremetric_nonneg o ε z w),
    fun h0 ↦ le_antisymm ((thetaMetametric_le_tauPremetric o ε z w).trans_eq h0)
      (thetaMetametric_nonneg o ε z w)⟩
  linarith [half_tauPremetric_le_thetaMetametric hδ o hε hεδ z w]

/-- At any interior point `inl o x`, the self-distance `thetaMetametric o ε (inl o x) (inl o x)` is
strictly positive ($\ge \frac{1}{2} e^{-\epsilon\,\mathrm{dist}(o, x)}$) under $0 < \epsilon$ and
$\epsilon \delta < 1 / 5$. -/
theorem half_exp_le_thetaMetametric_inl_self {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) (x : X) :
    Real.exp (-ε * dist o x) / 2 ≤ thetaMetametric o ε (.inl o x) (.inl o x) := by
  have h1 := exp_neg_mul_dist_le_tauPremetric_inl o hε.le x (.inl o x)
  have h2 := half_tauPremetric_le_thetaMetametric hδ o hε hεδ (.inl o x) (.inl o x)
  linarith

/-- Väisälä's metametric theorem: if $X$ is $\delta$-hyperbolic, $0 < \epsilon$, and
$\epsilon \delta < 1 / 5$, then `thetaMetametric o ε` is a metametric on
`Metric.GromovCompactification o`. -/
theorem isMetametric_thetaMetametric {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) :
    IsMetametric (thetaMetametric o ε) where
  nonneg := thetaMetametric_nonneg o ε
  symm := thetaMetametric_comm o ε
  triangle := thetaMetametric_triangle o ε
  eq_of_eq_zero {z w} h0 := by
    obtain ⟨ξ, rfl, rfl⟩ := (thetaMetametric_eq_zero_iff hδ o hε hεδ z w).mp h0
    rfl

/-- Basepoint-change scaling for `thetaMetametric` across `compactificationChangeBasepoint`. -/
theorem thetaMetametric_compactificationChangeBasepoint_le (p o : X) {ε : ℝ} (hε : 0 ≤ ε)
    (z w : Metric.GromovCompactification p) :
    thetaMetametric o ε (compactificationChangeBasepoint p o z)
        (compactificationChangeBasepoint p o w) ≤
      Real.exp (ε * dist o p) * thetaMetametric p ε z w :=
  posChainInf_map_le_mul (tauPremetric_nonneg o ε) (compactificationChangeBasepoint p o)
    (Real.exp_pos _).le (tauPremetric_compactificationChangeBasepoint_le p o hε) z w

/-! ### Restriction of $\theta_{\epsilon, o}$ to $\delta_\infty X$ -/

/-- Restriction of the metametric $\theta_{\epsilon, o}$ to the Gromov boundary
`Metric.GromovBoundary o`. -/
@[expose] noncomputable def thetaBoundaryDist (o : X) (ε : ℝ) (ξ η : Metric.GromovBoundary o) : ℝ :=
  thetaMetametric o ε (.inr o ξ) (.inr o η)

/-- Equational unfolding of `thetaBoundaryDist`. -/
theorem thetaBoundaryDist_def (o : X) (ε : ℝ) (ξ η : Metric.GromovBoundary o) :
    thetaBoundaryDist o ε ξ η = thetaMetametric o ε (.inr o ξ) (.inr o η) := rfl
/-- `thetaBoundaryDist` is nonnegative. -/
theorem thetaBoundaryDist_nonneg (o : X) (ε : ℝ) (ξ η : Metric.GromovBoundary o) :
    0 ≤ thetaBoundaryDist o ε ξ η := thetaMetametric_nonneg o ε (.inr o ξ) (.inr o η)
/-- `thetaBoundaryDist` vanishes on the diagonal. -/
@[simp, grind =] theorem thetaBoundaryDist_self (o : X) (ε : ℝ) (ξ : Metric.GromovBoundary o) :
    thetaBoundaryDist o ε ξ ξ = 0 := thetaMetametric_inr_self o ε ξ
/-- `thetaBoundaryDist` is symmetric. -/
theorem thetaBoundaryDist_comm (o : X) (ε : ℝ) (ξ η : Metric.GromovBoundary o) :
    thetaBoundaryDist o ε ξ η = thetaBoundaryDist o ε η ξ :=
  thetaMetametric_comm o ε (.inr o ξ) (.inr o η)
/-- `thetaBoundaryDist` satisfies the triangle inequality. -/
theorem thetaBoundaryDist_triangle (o : X) (ε : ℝ) (ξ η ζ : Metric.GromovBoundary o) :
    thetaBoundaryDist o ε ξ ζ ≤ thetaBoundaryDist o ε ξ η + thetaBoundaryDist o ε η ζ :=
  thetaMetametric_triangle o ε (.inr o ξ) (.inr o η) (.inr o ζ)
/-- Upper bound $\theta_{\epsilon, o}(\xi, \eta) \le \tau_{\epsilon, o}(\mathrm{inr}\,\xi,
\mathrm{inr}\,\eta)$. -/
theorem thetaBoundaryDist_le_tauPremetric_inr (o : X) (ε : ℝ) (ξ η : Metric.GromovBoundary o) :
    thetaBoundaryDist o ε ξ η ≤ tauPremetric o ε (.inr o ξ) (.inr o η) :=
  thetaMetametric_le_tauPremetric o ε (.inr o ξ) (.inr o η)
/-- Lower bound $\frac{1}{2} \tau_{\epsilon, o}(\mathrm{inr}\,\xi, \mathrm{inr}\,\eta) \le
\theta_{\epsilon, o}(\xi, \eta)$ under $0 < \epsilon$ and $\epsilon \delta < 1 / 5$. -/
theorem half_tauPremetric_inr_le_thetaBoundaryDist {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (o : X) {ε : ℝ} (hε : 0 < ε)
    (hεδ : ε * δ < 1 / 5) (ξ η : Metric.GromovBoundary o) :
    tauPremetric o ε (.inr o ξ) (.inr o η) / 2 ≤ thetaBoundaryDist o ε ξ η :=
  half_tauPremetric_le_thetaMetametric hδ o hε hεδ (.inr o ξ) (.inr o η)
/-- For $\epsilon \ge 0$, `thetaBoundaryDist o ε ξ η ≤ 1`. -/
theorem thetaBoundaryDist_le_one (o : X) {ε : ℝ} (hε : 0 ≤ ε) (ξ η : Metric.GromovBoundary o) :
    thetaBoundaryDist o ε ξ η ≤ 1 :=
  thetaMetametric_le_one o hε (.inr o ξ) (.inr o η)

/-- Under $0 < \epsilon$ and $\epsilon \delta < 1 / 5$, `thetaBoundaryDist o ε` is an
$\epsilon$-visual metric on `Metric.GromovBoundary o` with explicit constants
$(1 / 2, e^{2 \epsilon \delta})$. -/
theorem isVisualMetricWith_thetaBoundaryDist {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) :
    Metric.IsVisualMetricWith o ε (1 / 2) (Real.exp (2 * ε * δ)) (thetaBoundaryDist o ε) := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (2 * ε * δ) :=
    Real.one_le_exp (by nlinarith [hε.le, hδ.nonneg])
  refine ⟨hε, by norm_num, by linarith, thetaBoundaryDist_comm o ε, thetaBoundaryDist_triangle o ε,
    fun ξ η ↦ ⟨?_, ?_⟩⟩
  · have h1 := visualPremetric_le_tauPremetric_inr o hε.le ξ η
    have h2 := half_tauPremetric_inr_le_thetaBoundaryDist hδ o hε hεδ ξ η
    linarith
  · exact (thetaBoundaryDist_le_tauPremetric_inr o ε ξ η).trans
      (tauPremetric_inr_le_exp_mul_visualPremetric hδ o hε.le ξ η)

/-- Qualitative $\epsilon$-visual metric witness for `thetaBoundaryDist o ε` under $0 < \epsilon$
and $\epsilon \delta < 1 / 5$. -/
theorem isVisualMetric_thetaBoundaryDist {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) :
    Metric.IsVisualMetric o ε (thetaBoundaryDist o ε) :=
  (isVisualMetricWith_thetaBoundaryDist hδ o hε hεδ).isVisualMetric

/-- Point separation for `thetaBoundaryDist o ε` under $0 < \epsilon$ and $\epsilon \delta < 1 / 5$.
-/
theorem thetaBoundaryDist_eq_zero_iff {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) (ξ η : Metric.GromovBoundary o) :
    thetaBoundaryDist o ε ξ η = 0 ↔ ξ = η :=
  (isVisualMetricWith_thetaBoundaryDist hδ o hε hεδ).dist_eq_zero_iff ξ η

/-- Explicit bi-Lipschitz comparison between `thetaBoundaryDist o ε` and `Metric.visualDist o ε`
under $0 < \epsilon$ and $\epsilon \delta < 1 / 5$. -/
theorem thetaBoundaryDist_biLipschitz_visualDist {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) (ξ η : Metric.GromovBoundary o) :
    (1 / 2 : ℝ) * Metric.visualDist o ε ξ η ≤ thetaBoundaryDist o ε ξ η ∧
      thetaBoundaryDist o ε ξ η ≤ 4 * Real.exp (2 * ε * δ) * Metric.visualDist o ε ξ η := by
  have haδ : 2 * ε * δ ≤ Real.log 2 := by linarith [two_fifths_lt_log_two]
  obtain ⟨hlo, hhi⟩ := (Metric.isVisualMetricWith_visualDist hδ o hε haδ).biLipschitz_le
    (isVisualMetricWith_thetaBoundaryDist hδ o hε hεδ) ξ η
  refine ⟨by simpa using hlo, ?_⟩
  have heq : Real.exp (2 * ε * δ) / (1 / 4 : ℝ) = 4 * Real.exp (2 * ε * δ) := by ring
  rwa [heq] at hhi

/-- Uniform constant-$8$ upper bound comparing `thetaBoundaryDist o ε` to `Metric.visualDist o ε`
under $0 < \epsilon$ and $\epsilon \delta < 1 / 5$. -/
theorem thetaBoundaryDist_le_eight_mul_visualDist {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) (ξ η : Metric.GromovBoundary o) :
    thetaBoundaryDist o ε ξ η ≤ 8 * Metric.visualDist o ε ξ η := by
  have hhi := (thetaBoundaryDist_biLipschitz_visualDist hδ o hε hεδ ξ η).2
  have hexp : Real.exp (2 * ε * δ) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith : 2 * ε * δ ≤ 2 / 5)).trans exp_two_fifths_lt_two.le
  exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith) (Metric.visualDist_nonneg o ε ξ η))

/-- Two-sided basepoint-change bi-Lipschitz inequality for `thetaBoundaryDist` between arbitrary
basepoints $p, o \in X$ and $\epsilon \ge 0$. -/
theorem thetaBoundaryDist_changeBasepoint_le (p o : X) {ε : ℝ} (hε : 0 ≤ ε)
    (ξ η : Metric.GromovBoundary p) :
    Real.exp (-ε * dist o p) * thetaBoundaryDist p ε ξ η ≤
        thetaBoundaryDist o ε (Metric.gromovBoundaryChangeBasepoint p o ξ)
          (Metric.gromovBoundaryChangeBasepoint p o η) ∧
      thetaBoundaryDist o ε (Metric.gromovBoundaryChangeBasepoint p o ξ)
          (Metric.gromovBoundaryChangeBasepoint p o η) ≤
        Real.exp (ε * dist o p) * thetaBoundaryDist p ε ξ η := by
  have hup := thetaMetametric_compactificationChangeBasepoint_le p o hε (.inr p ξ) (.inr p η)
  have hdn := thetaMetametric_compactificationChangeBasepoint_le o p hε
    (.inr o (Metric.gromovBoundaryChangeBasepoint p o ξ))
    (.inr o (Metric.gromovBoundaryChangeBasepoint p o η))
  simp only [compactificationChangeBasepoint_inr, gromovBoundaryChangeBasepoint_apply_apply,
    dist_comm p o] at hup hdn
  have hexp : Real.exp (-ε * dist o p) * Real.exp (ε * dist o p) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  refine ⟨?_, hup⟩
  calc Real.exp (-ε * dist o p) * thetaBoundaryDist p ε ξ η
      ≤ Real.exp (-ε * dist o p) * (Real.exp (ε * dist o p) *
          thetaBoundaryDist o ε (Metric.gromovBoundaryChangeBasepoint p o ξ)
            (Metric.gromovBoundaryChangeBasepoint p o η)) :=
        mul_le_mul_of_nonneg_left hdn (Real.exp_pos _).le
    _ = thetaBoundaryDist o ε (Metric.gromovBoundaryChangeBasepoint p o ξ)
          (Metric.gromovBoundaryChangeBasepoint p o η) := by
        rw [← mul_assoc, hexp, one_mul]

/-- Canonical `MetricSpace` structure on `Metric.GromovBoundary o` with distance
`thetaBoundaryDist o ε`, sharing `Metric.instTopologicalSpaceGromovBoundary o` definitionally. -/
@[expose, instance_reducible]
noncomputable def metricSpaceOfThetaBoundaryDist {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) :
    MetricSpace (Metric.GromovBoundary o) :=
  (isVisualMetricWith_thetaBoundaryDist hδ o hε hεδ).toMetricSpace

/-- The distance function of `metricSpaceOfThetaBoundaryDist` evaluates to
`thetaBoundaryDist o ε`. -/
theorem dist_metricSpaceOfThetaBoundaryDist {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) (ξ η : Metric.GromovBoundary o) :
    @dist (Metric.GromovBoundary o) (metricSpaceOfThetaBoundaryDist hδ o hε hεδ).toDist ξ η =
      thetaBoundaryDist o ε ξ η := rfl

/-- Type wrapper representing $(\delta_\infty X, \theta_{\epsilon, o})$ with a dedicated topological
and metric structure free of instance diamonds. -/
@[ext]
structure GromovBoundaryTheta (o : X) (ε : ℝ) where
  /-- Construct a point of $(\delta_\infty X, \theta_{\epsilon, o})$ from `Metric.GromovBoundary o`.
  -/
  ofBoundary ::
  /-- Underlying point of `Metric.GromovBoundary o`. -/
  toBoundary : Metric.GromovBoundary o

namespace GromovBoundaryTheta

/-- Simp projection for `GromovBoundaryTheta.ofBoundary`. -/
@[simp]
theorem toBoundary_ofBoundary (o : X) (ε : ℝ) (ξ : Metric.GromovBoundary o) :
    (ofBoundary (ε := ε) ξ).toBoundary = ξ := rfl

/-- Eta identity for `GromovBoundaryTheta`. -/
@[simp]
theorem ofBoundary_toBoundary {o : X} {ε : ℝ} (x : GromovBoundaryTheta o ε) :
    ofBoundary x.toBoundary = x := rfl

/-- Injectivity of `GromovBoundaryTheta.toBoundary`. -/
theorem toBoundary_injective (o : X) (ε : ℝ) :
    Function.Injective (toBoundary (o := o) (ε := ε)) :=
  fun _ _ h ↦ GromovBoundaryTheta.ext h

/-- Injectivity of `GromovBoundaryTheta.ofBoundary`. -/
theorem ofBoundary_injective (o : X) (ε : ℝ) :
    Function.Injective (ofBoundary (o := o) (ε := ε)) :=
  fun _ _ h ↦ congrArg toBoundary h

/-- Underlying bijection between `GromovBoundaryTheta o ε` and `Metric.GromovBoundary o`. -/
@[expose]
def equivBoundary (o : X) (ε : ℝ) : GromovBoundaryTheta o ε ≃ Metric.GromovBoundary o where
  toFun := toBoundary
  invFun := ofBoundary
  left_inv := by intro _; rfl
  right_inv := by intro _; rfl

/-- Forward application of `GromovBoundaryTheta.equivBoundary`. -/
@[simp, grind =]
theorem equivBoundary_apply {o : X} {ε : ℝ} (x : GromovBoundaryTheta o ε) :
    equivBoundary o ε x = x.toBoundary := rfl

/-- Inverse application of `GromovBoundaryTheta.equivBoundary`. -/
@[simp, grind =]
theorem equivBoundary_symm_apply {o : X} {ε : ℝ} (ξ : Metric.GromovBoundary o) :
    (equivBoundary o ε).symm ξ = ofBoundary ξ := rfl

/-- Canonical topology on `GromovBoundaryTheta o ε` induced from `Metric.GromovBoundary o`. -/
instance instTopologicalSpace (o : X) (ε : ℝ) : TopologicalSpace (GromovBoundaryTheta o ε) :=
  TopologicalSpace.induced toBoundary inferInstance

/-- Canonical homeomorphism between `GromovBoundaryTheta o ε` and `Metric.GromovBoundary o`. -/
@[expose]
def homeomorphBoundary (o : X) (ε : ℝ) : GromovBoundaryTheta o ε ≃ₜ Metric.GromovBoundary o where
  toEquiv := equivBoundary o ε
  continuous_toFun := by exact continuous_induced_dom
  continuous_invFun := by exact continuous_induced_rng.mpr continuous_id

/-- Forward application of `GromovBoundaryTheta.homeomorphBoundary`. -/
@[simp, grind =]
theorem homeomorphBoundary_apply {o : X} {ε : ℝ} (x : GromovBoundaryTheta o ε) :
    homeomorphBoundary o ε x = x.toBoundary := rfl

/-- Inverse application of `GromovBoundaryTheta.homeomorphBoundary`. -/
@[simp, grind =]
theorem homeomorphBoundary_symm_apply {o : X} {ε : ℝ} (ξ : Metric.GromovBoundary o) :
    (homeomorphBoundary o ε).symm ξ = ofBoundary ξ := rfl

/-- Nonemptiness transfers from `Metric.GromovBoundary o` to `GromovBoundaryTheta o ε`. -/
instance instNonempty (o : X) (ε : ℝ) [h : Nonempty (Metric.GromovBoundary o)] :
    Nonempty (GromovBoundaryTheta o ε) :=
  let ⟨ξ⟩ := h; ⟨ofBoundary ξ⟩

/-- Logical equivalence of `Nonempty` between `GromovBoundaryTheta o ε` and
`Metric.GromovBoundary o`. -/
theorem nonempty_iff (o : X) (ε : ℝ) :
    Nonempty (GromovBoundaryTheta o ε) ↔ Nonempty (Metric.GromovBoundary o) :=
  (equivBoundary o ε).nonempty_congr

end GromovBoundaryTheta

/-- Canonical `MetricSpace` structure on `GromovBoundaryTheta o ε` with distance
`thetaBoundaryDist o ε`, sharing `GromovBoundaryTheta.instTopologicalSpace o ε` definitionally. -/
@[expose, instance_reducible]
noncomputable def metricSpaceGromovBoundaryTheta {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) :
    MetricSpace (GromovBoundaryTheta o ε) :=
  Metric.IsVisualMetricWith.toMetricSpaceOfHomeomorph
    (GromovBoundaryTheta.homeomorphBoundary o ε).symm
    (dY := fun x y ↦ thetaBoundaryDist o ε x.toBoundary y.toBoundary)
    (isVisualMetricWith_thetaBoundaryDist hδ o hε hεδ)

/-- The distance function of `metricSpaceGromovBoundaryTheta` evaluates to
`thetaBoundaryDist o ε x.toBoundary y.toBoundary`. -/
theorem dist_gromovBoundaryTheta {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5)
    (x y : GromovBoundaryTheta o ε) :
    @dist (GromovBoundaryTheta o ε) (metricSpaceGromovBoundaryTheta hδ o hε hεδ).toDist x y =
      thetaBoundaryDist o ε x.toBoundary y.toBoundary := rfl

/-- Completeness of $(\delta_\infty X, \theta_{\epsilon, o})$ under $0 < \epsilon$ and
$\epsilon \delta < 1 / 5$, requiring no properness or completeness hypothesis on $X$. -/
theorem completeSpace_gromovBoundaryTheta {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) :
    @CompleteSpace (GromovBoundaryTheta o ε)
      (metricSpaceGromovBoundaryTheta hδ o hε hεδ).toUniformSpace := by
  let _ : MetricSpace (Metric.GromovBoundary o) := metricSpaceOfThetaBoundaryDist hδ o hε hεδ
  let _ : MetricSpace (GromovBoundaryTheta o ε) := metricSpaceGromovBoundaryTheta hδ o hε hεδ
  have : CompleteSpace (Metric.GromovBoundary o) :=
    (isVisualMetricWith_thetaBoundaryDist hδ o hε hεδ).completeSpace
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toBoundary) :=
    Metric.cauchySeq_iff.mpr fun r hr ↦ Metric.cauchySeq_iff.mp hu r hr
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hu'
  exact ⟨.ofBoundary ξ,
    ((GromovBoundaryTheta.homeomorphBoundary o ε).symm.continuous.tendsto ξ).comp hξ⟩

/-- Boundedness of $(\delta_\infty X, \theta_{\epsilon, o})$ (diameter $\le 1$) under
$0 < \epsilon$ and $\epsilon \delta < 1 / 5$. -/
theorem boundedSpace_gromovBoundaryTheta {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {ε : ℝ} (hε : 0 < ε) (hεδ : ε * δ < 1 / 5) :
    @BoundedSpace (GromovBoundaryTheta o ε)
      (metricSpaceGromovBoundaryTheta hδ o hε hεδ).toPseudoMetricSpace.toBornology := by
  let _ : MetricSpace (GromovBoundaryTheta o ε) := metricSpaceGromovBoundaryTheta hδ o hε hεδ
  exact Metric.boundedSpace_iff.mpr
    ⟨1, fun x y ↦ thetaBoundaryDist_le_one o hε.le x.toBoundary y.toBoundary⟩

end ThetaMetametric

/-! ### Nonemptiness of $\delta_\infty X$ for proper geodesic unbounded hyperbolic spaces -/

section ProperGeodesicNonempty

/-- Every geodesic pseudometric space is $0$-roughly star-geodesic from any basepoint $o \in X$. -/
theorem isRoughlyGeodesicFromWith_zero_of_isGeodesicSpace {X : Type*}
    [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] (o : X) :
    Metric.IsRoughlyGeodesicFromWith o 0 :=
  Metric.IsRoughlyGeodesicFromWith.of_between le_rfl fun x r hr0 hrx ↦ by
    by_cases h0 : dist o x = 0
    · have hr_eq : r = 0 := le_antisymm (hrx.trans_eq h0) hr0
      exact ⟨o, by simp [hr_eq], by simp [hr_eq], by simp⟩
    · have hd_pos : 0 < dist o x := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment o x
      let t : ℝ := r / dist o x
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr0 hd_pos.le, (div_le_one hd_pos).mpr hrx⟩
      have hsrc : dist o (γ t) = r := by
        rw [hγ.dist_source_apply ht, div_mul_cancel₀ r hd_pos.ne']
      have hdst : dist (γ t) x = dist o x - r := by
        rw [hγ.dist_apply_target ht, sub_mul, one_mul, div_mul_cancel₀ r hd_pos.ne']
      exact ⟨γ t, by linarith, by linarith, by linarith⟩

/-- Witness of `Metric.IsRoughlyGeodesicFrom o` for any geodesic pseudometric space. -/
theorem isRoughlyGeodesicFrom_of_isGeodesicSpace {X : Type*}
    [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] (o : X) :
    Metric.IsRoughlyGeodesicFrom o :=
  ⟨0, isRoughlyGeodesicFromWith_zero_of_isGeodesicSpace o⟩

/-- In a proper, roughly star-geodesic, unbounded Gromov hyperbolic space, the Gromov boundary is
nonempty. -/
theorem nonempty_gromovBoundary_of_proper_roughlyGeodesic_unbounded {X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [Metric.IsGromovHyperbolic X]
    {o : X} {c : ℝ} (hc : Metric.IsRoughlyGeodesicFromWith o c) (hunb : ¬ BoundedSpace X) :
    Nonempty (Metric.GromovBoundary o) := by
  classical
  have hex : ∀ n : ℕ, ∃ x : X, (n : ℝ) ≤ dist o x := fun n ↦ by_contra fun h ↦ by
    push Not at h
    refine hunb (Metric.boundedSpace_iff.mpr ⟨2 * (n : ℝ), fun x y ↦ ?_⟩)
    have hx := h x
    have hy := h y
    have htri : dist x y ≤ dist o x + dist o y := by
      simpa only [dist_comm x o] using dist_triangle x o y
    linarith
  let u : ℕ → X := fun n ↦ Classical.choose (hex n)
  have hu : ∀ n : ℕ, (n : ℝ) ≤ dist o (u n) := fun n ↦ Classical.choose_spec (hex n)
  have hdist : Tendsto (fun n ↦ dist o (u n)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦
      let ⟨N, hN⟩ := exists_nat_ge M
      ⟨N, fun n hn ↦ (hN.trans (Nat.cast_le.mpr hn)).trans (hu n)⟩
  obtain ⟨φ, _, hseq⟩ := Metric.exists_isGromovSeq_subseq_of_tendsto_dist hc hdist
  exact ⟨Metric.GromovBoundary.mk (u ∘ φ) hseq⟩

/-- In a proper, geodesic, unbounded Gromov hyperbolic space, the Gromov boundary
`Metric.GromovBoundary o` is nonempty. -/
theorem nonempty_gromovBoundary_of_proper_geodesic_unbounded {X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X]
    [Metric.IsGromovHyperbolic X] (hunb : ¬ BoundedSpace X) (o : X) :
    Nonempty (Metric.GromovBoundary o) :=
  nonempty_gromovBoundary_of_proper_roughlyGeodesic_unbounded
    (isRoughlyGeodesicFromWith_zero_of_isGeodesicSpace o) hunb

/-- For a proper geodesic Gromov hyperbolic space, `Metric.GromovBoundary o` is nonempty if and
only if $X$ is unbounded. -/
theorem nonempty_gromovBoundary_iff_not_boundedSpace {X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X]
    [Metric.IsGromovHyperbolic X] (o : X) :
    Nonempty (Metric.GromovBoundary o) ↔ ¬ BoundedSpace X :=
  ⟨fun ⟨ξ⟩ hbdd ↦
      @IsEmpty.false _ (@Metric.isEmpty_gromovBoundary_of_boundedSpace X _ hbdd _ o) ξ,
    fun hunb ↦ nonempty_gromovBoundary_of_proper_geodesic_unbounded hunb o⟩

/-- Compactness of `Metric.GromovBoundary o` for any proper geodesic Gromov hyperbolic space. -/
theorem compactSpace_gromovBoundary_of_proper_geodesic {X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X]
    [Metric.IsGromovHyperbolic X] (o : X) :
    CompactSpace (Metric.GromovBoundary o) :=
  Metric.compactSpace_gromovBoundary (isRoughlyGeodesicFromWith_zero_of_isGeodesicSpace o)

end ProperGeodesicNonempty

/-! ### Benchmark instantiation on the real line $\mathbb{R}$ -/

section RealBenchmark

/-- On $\mathbb{R}$ with basepoint $0$, `thetaMetametric 0 ε` is a genuine metametric for every
$\epsilon > 0$, with interior self-distance $\theta_{\epsilon, 0}(0, 0) = 1 > 0$ and boundary
distance $\theta_{\epsilon, 0}(+\infty, -\infty) = 1$. -/
theorem thetaMetametric_real_benchmark {ε : ℝ} (hε : 0 < ε) :
    IsMetametric (thetaMetametric (0 : ℝ) ε) ∧
      thetaMetametric (0 : ℝ) ε (.inl 0 0) (.inl 0 0) = 1 ∧
      thetaBoundaryDist (0 : ℝ) ε Metric.posInfReal Metric.negInfReal = 1 := by
  have h0 : Metric.IsGromovHyperbolicWith 0 ℝ := Metric.isGromovHyperbolicWith_zero_real
  have hεδ : ε * 0 < 1 / 5 := by norm_num
  refine ⟨isMetametric_thetaMetametric h0 0 hε hεδ, ?_, ?_⟩
  · rw [thetaMetametric_eq_tauPremetric_of_zero h0 0 hε.le, tauPremetric_inl_basepoint_left]
  · rw [thetaBoundaryDist_def, thetaMetametric_eq_tauPremetric_of_zero h0 0 hε.le,
      tauPremetric_def, show extGromovProductInf (0 : ℝ) (.inr 0 Metric.posInfReal)
        (.inr 0 Metric.negInfReal) = 0 from le_antisymm
          ((extGromovProductInf_inr_inr_le_boundaryGromovProduct 0 _ _).trans_eq
            Metric.boundaryGromovProduct_posInfReal_negInfReal) bot_le,
      Metric.expNegMulENNReal_zero]

/-- Nonemptiness of `Metric.GromovBoundary (0 : ℝ)` via
`nonempty_gromovBoundary_of_proper_geodesic_unbounded`. -/
theorem nonempty_gromovBoundary_real : Nonempty (Metric.GromovBoundary (0 : ℝ)) := by
  refine nonempty_gromovBoundary_of_proper_geodesic_unbounded (fun hbdd ↦ ?_) 0
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp hbdd
  have h1 := hC 0 (max C 0 + 1)
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h1
  linarith [le_max_left C 0]

end RealBenchmark

end Papers.arxiv_2411_00906
