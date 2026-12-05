module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel Q. L. Chang, "Reformulating
   $\epsilon$-$\delta$ Limits in a Pedagogically Cleaner Way", arXiv:2403.09641 (v1),
   https://arxiv.org/abs/2403.09641v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_09641.Reformulation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Limits at Infinity, Derivatives, Normed Spaces, and Topological Vector Spaces

This module formalizes the reciprocal-shift reformulation of limits at infinity for real-valued
functions $f : A \to \mathbb{R}$ on subsets $A \subseteq \mathbb{R}$, together with the
centered-at-zero reformulations of one-dimensional derivatives, Fréchet derivatives between normed
spaces, and neighborhood limits in topological vector spaces, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_09641.HasLimitAtTop`: classical limit-at-infinity predicate
  $\lim_{x \to \infty} f(x) = L$ for $f : A \to \mathbb{R}$, together with
  `hasLimitAtTop_iff_tendsto` and `hasLimitAtTop_univ_iff_tendsto`.
* `Papers.arxiv_2403_09641.HasRightZeroLimit`, `Papers.arxiv_2403_09641.invPosDom`,
  `Papers.arxiv_2403_09641.invShiftedError`: right-hand zero limit $\lim_{t \to 0^+} g(t) = 0$,
  reciprocal positive domain $\{t > 0 \mid 1 / t \in A\}$, and reciprocal shifted error
  $t \mapsto f(1 / t) - L$, giving `hasLimitAtTop_iff_hasRightZeroLimit`,
  `hasLimitAtTop_iff_isFizzle`, `tendsto_atTop_iff_tendsto_nhdsWithin_Ioi_zero`, and the algebraic
  limit laws `HasLimitAtTop.add`, `HasLimitAtTop.const_smul`, `HasLimitAtTop.sub`, and
  `HasLimitAtTop.mul`.
* `Papers.arxiv_2403_09641.exampleAtTopFun`: rational benchmark $x \mapsto (2x + 1) / (3x - 4)$
  at $+\infty$, with `exampleAtTopFun_inv_sub`, `abs_exampleAtTopFun_inv_sub`,
  `exampleAtTopFun_inv_bound`, `hasLimitAtTop_exampleAtTopFun_univ`, and
  `hasLimitAtTop_exampleAtTopFun`.
* `Papers.arxiv_2403_09641.hasEpsDeltaLimit_slope_iff_isFizzle`,
  `Papers.arxiv_2403_09641.hasEpsDeltaLimit_slope_ne_iff_isFizzle_ne`,
  `Papers.arxiv_2403_09641.hasDerivAt_iff_isFizzle_quotient`: centered-at-zero reformulation of
  one-dimensional derivatives and equivalence with `HasDerivAt`.
* `Papers.arxiv_2403_09641.normedSpace_axioms`, `Papers.arxiv_2403_09641.real_norm_eq_abs`,
  `Papers.arxiv_2403_09641.HasFrechetQuotientLimit`,
  `Papers.arxiv_2403_09641.hasFDerivAt_iff_hasFrechetQuotientLimit`,
  `Papers.arxiv_2403_09641.hasFrechetQuotientLimit_unique_continuousLinearMap`,
  `Papers.arxiv_2403_09641.hasFrechetQuotientLimit_euclidean_norm_sq`: normed-space Fréchet
  quotient limit predicate, equivalence and uniqueness for continuous linear maps
  $V \to_{L[\mathbb{R}]} W$, counterexample `exists_ne_maps_hasFrechetQuotientLimit` for arbitrary
  nonlinear maps, and multivariable instantiation on $\mathbb{R}^2$.
* `Papers.arxiv_2403_09641.tvs_continuous_ops`,
  `Papers.arxiv_2403_09641.isTopologicalAddGroup_of_tvs`,
  `Papers.arxiv_2403_09641.regularSpace_of_tvs`,
  `Papers.arxiv_2403_09641.t2Space_of_tvs_t0Space`,
  `Papers.arxiv_2403_09641.HasOriginNhdsLimit`,
  `Papers.arxiv_2403_09641.HasShiftedNhdsLimit`,
  `Papers.arxiv_2403_09641.hasShiftedNhdsLimit_iff_nhds`,
  `Papers.arxiv_2403_09641.HasPuncturedOriginNhdsLimit`,
  `Papers.arxiv_2403_09641.HasPuncturedShiftedNhdsLimit`: topological vector space structure
  bridges, Hausdorffness under $T_0$ vs indiscrete counterexample
  `exists_tvs_not_t2Space_and_nonunique_limit`, and unpunctured/punctured origin-shift neighborhood
  limit equivalences.

## Source correspondence

Formalizes Sections 6 and 7 of Joel Q. L. Chang, *Reformulating $\epsilon$-$\delta$ Limits in a
Pedagogically Cleaner Way*, `arXiv:2403.09641v1` (`outline_raw.tex:374-465`):
* `def: limits_at_infinity` (`outline_raw.tex:376-379`) -> `HasLimitAtTop`, `hasLimitAtTop_def`,
  `hasLimitAtTop_iff_tendsto`, `hasLimitAtTop_univ_iff_tendsto`
* `thm: equiv_limits_at_infinity` and limit-at-infinity laws (`outline_raw.tex:381-389`) ->
  `HasRightZeroLimit`, `invPosDom`, `invShiftedError`, `hasLimitAtTop_iff_hasRightZeroLimit`,
  `hasLimitAtTop_iff_isFizzle`, `tendsto_atTop_iff_tendsto_nhdsWithin_Ioi_zero`,
  `HasLimitAtTop.add`, `HasLimitAtTop.const_smul`, `HasLimitAtTop.sub`, `HasLimitAtTop.mul`
* `eg: limits_at_infinity` (`outline_raw.tex:391-414`) -> `exampleAtTopFun`,
  `exampleAtTopFun_inv_sub`, `abs_exampleAtTopFun_inv_sub`, `exampleAtTopFun_delta_pos`,
  `exampleAtTopFun_inv_bound`, `not_exampleAtTopFun_inv_bound_unadjusted`,
  `hasLimitAtTop_exampleAtTopFun_univ`, `hasLimitAtTop_exampleAtTopFun`
* Section 7, 1D derivative equivalence (`outline_raw.tex:418-419`) ->
  `hasEpsDeltaLimit_slope_iff_isFizzle`, `hasEpsDeltaLimit_slope_ne_iff_isFizzle_ne`,
  `hasDerivAt_iff_isFizzle_quotient`, `hasDerivAt_iff_isFizzle_quotient_ne`
* Section 7, norm definition (`outline_raw.tex:421-430`) -> `normedSpace_axioms`,
  `real_norm_eq_abs`
* Section 7, Fréchet derivative definition (`outline_raw.tex:431-434`) ->
  `HasFrechetQuotientLimit`, `hasFrechetQuotientLimit_iff_tendsto`,
  `exists_ne_maps_hasFrechetQuotientLimit`, `hasFDerivAt_iff_hasFrechetQuotientLimit`,
  `hasFDerivWithinAt_iff_hasFrechetQuotientLimit_of_isOpen`,
  `hasFrechetQuotientLimit_unique_continuousLinearMap`,
  `hasFrechetQuotientLimit_euclidean_norm_sq`, `hasFDerivAt_euclidean_norm_sq`,
  `exists_nonzero_euclidean_norm_sq_frechet`
* Section 7, topological vector spaces and neighborhood limits (`outline_raw.tex:436-465`) ->
  `tvs_continuous_ops`, `isTopologicalAddGroup_of_tvs`, `regularSpace_of_tvs`,
  `t3Space_of_tvs_t0Space`, `t2Space_of_tvs_t0Space`,
  `exists_tvs_not_t2Space_and_nonunique_limit`, `HasOriginNhdsLimit`, `HasShiftedNhdsLimit`,
  `hasShiftedNhdsLimit_iff_nhds`, `hasShiftedNhdsLimit_iff_tendsto_nhds`,
  `HasShiftedNhdsLimit.unique`, `HasPuncturedOriginNhdsLimit`, `HasPuncturedShiftedNhdsLimit`,
  `hasPuncturedShiftedNhdsLimit_iff_nhds`, `hasPuncturedShiftedNhdsLimit_iff_tendsto_nhdsWithin`,
  `hasPuncturedShiftedNhdsLimit_iff_hasEpsDeltaLimit`,
  `hasShiftedNhdsLimit_iff_continuousAt_and_eq`, `hasShiftedNhdsLimit_real_iff`,
  `hasPuncturedShiftedNhdsLimit_removable_ite`, `not_hasShiftedNhdsLimit_removable_ite`

## Formalization Notes

Three minor statement/calculation discrepancies in `arXiv:2403.09641v1` (`outline_raw.tex`) are
recorded with explicit counterexamples and repaired statements:
1. In `eg: limits_at_infinity` (`outline_raw.tex:398-413`), simplifying
   $\frac{2(1/t) + 1}{3(1/t) - 4} - \frac{2}{3}$ yields $\frac{11t}{3(3 - 4t)}$ rather than
   $\frac{7t}{3(3 - 4t)}$, so the unadjusted threshold $\delta = \min\{3/8, 9\varepsilon/14\}$
   fails at $\varepsilon = 1/2$, $t = 8/25$ (`not_exampleAtTopFun_inv_bound_unadjusted`); replacing
   $9\varepsilon/14$ by $9\varepsilon/22$ establishes the stated limit $2/3$
   (`exampleAtTopFun_inv_bound`, `hasLimitAtTop_exampleAtTopFun`).
2. In the Fréchet derivative definition (`outline_raw.tex:431-434`), uniqueness of
   $f'(v) : V \to W$ requires continuous linearity $f'(v) \in V \to_{L[\mathbb{R}]} W$; over
   arbitrary maps $V \to W$, both $u \mapsto 0$ and $u \mapsto u^2$ satisfy the Fréchet quotient
   limit for $f = 0$ at $v = 0$ on $\mathbb{R}$ (`exists_ne_maps_hasFrechetQuotientLimit`), while
   uniqueness holds among continuous linear maps
   (`hasFrechetQuotientLimit_unique_continuousLinearMap`).
3. In Section 7 (`outline_raw.tex:441`), a topological vector space defined solely by continuity of
   addition and scalar multiplication (`outline_raw.tex:436-439`) is `RegularSpace` without $T_0$
   (`regularSpace_of_tvs`) and need not be Hausdorff unless $T_0$ is assumed: $(\mathbb{R}, \top)$
   is a nontrivial topological vector space over $\mathbb{R}$ failing `T2Space` with non-unique
   neighborhood limits (`exists_tvs_not_t2Space_and_nonunique_limit`), whereas every $T_0$
   topological vector space is Hausdorff (`t2Space_of_tvs_t0Space`). In addition, the unpunctured
   condition $f(U) \subseteq V$ in `outline_raw.tex:443-453` corresponds to `Filter.Tendsto f (𝓝 c)
   (𝓝 L)` (requiring $f(c) = L$ in $T_1$ codomains; see `not_hasShiftedNhdsLimit_removable_ite`),
   whereas puncturing at the origin recovers `HasEpsDeltaLimit`
   (`hasPuncturedShiftedNhdsLimit_iff_hasEpsDeltaLimit`).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2403_09641

/-! ### Section 6: Limits at infinity and reciprocal zero-limit reformulation -/

/-- Classical limit-at-infinity predicate on $A \subseteq \mathbb{R}$: $f : A \to \mathbb{R}$ has
limit $L$ as $x \to \infty$ when for every $\varepsilon > 0$ there exists $M > 0$ such that every
$x \in A$ with $x > M$ satisfies $|f(x) - L| < \varepsilon$. -/
def HasLimitAtTop {A : Set ℝ} (f : A → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M > 0, ∀ x : A, M < (x : ℝ) → |f x - L| < ε

/-- Unfolding characterization of `HasLimitAtTop`. -/
theorem hasLimitAtTop_def {A : Set ℝ} (f : A → ℝ) (L : ℝ) :
    HasLimitAtTop f L ↔ ∀ ε > 0, ∃ M > 0, ∀ x : A, M < (x : ℝ) → |f x - L| < ε :=
  Iff.rfl

/-- Equivalence between `HasLimitAtTop f L` on $A \subseteq \mathbb{R}$ and `Filter.Tendsto` along
the subspace filter `Filter.comap Subtype.val Filter.atTop`. -/
theorem hasLimitAtTop_iff_tendsto {A : Set ℝ} (f : A → ℝ) (L : ℝ) :
    HasLimitAtTop f L ↔ Filter.Tendsto f (Filter.comap Subtype.val Filter.atTop) (𝓝 L) := by
  rw [hasLimitAtTop_def,
    (Filter.atTop_basis_Ioi.comap Subtype.val).tendsto_iff Metric.nhds_basis_ball]
  refine forall₂_congr fun ε _ ↦ ?_
  constructor
  · rintro ⟨M, _, hM⟩
    refine ⟨M, trivial, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact hM x hx
  · rintro ⟨M, _, hM⟩
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x hx ↦ ?_⟩
    have hx' : (x : ℝ) ∈ Set.Ioi M := lt_of_le_of_lt (le_max_left M 1) hx
    have hball : f x ∈ Metric.ball L ε := hM x hx'
    rwa [Metric.mem_ball, Real.dist_eq] at hball

/-- Equivalence between `HasLimitAtTop` on `Set.univ` and `Filter.Tendsto f Filter.atTop (𝓝 L)` for
total functions $f : \mathbb{R} \to \mathbb{R}$. -/
theorem hasLimitAtTop_univ_iff_tendsto (f : ℝ → ℝ) (L : ℝ) :
    HasLimitAtTop (Set.univ.domRestrict f) L ↔ Filter.Tendsto f Filter.atTop (𝓝 L) := by
  rw [hasLimitAtTop_def, Filter.atTop_basis_Ioi.tendsto_iff Metric.nhds_basis_ball]
  refine forall₂_congr fun ε _ ↦ ?_
  constructor
  · rintro ⟨M, _, hM⟩
    refine ⟨M, trivial, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact hM ⟨x, trivial⟩ hx
  · rintro ⟨M, _, hM⟩
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x hx ↦ ?_⟩
    rw [Set.domRestrict_apply]
    have hx' : (x : ℝ) ∈ Set.Ioi M := lt_of_le_of_lt (le_max_left M 1) hx
    have hball : f x ∈ Metric.ball L ε := hM x hx'
    rwa [Metric.mem_ball, Real.dist_eq] at hball

/-- A constant function on $A \subseteq \mathbb{R}$ has limit at $+\infty$ equal to its constant
value. -/
theorem hasLimitAtTop_const (A : Set ℝ) (L : ℝ) : HasLimitAtTop (fun _ : A ↦ L) L := by
  intro ε hε
  exact ⟨1, zero_lt_one, fun _ _ ↦ by simpa using hε⟩

/-- Restricting $f : A \to \mathbb{R}$ to a subset $B \subseteq A$ preserves `HasLimitAtTop`. -/
theorem HasLimitAtTop.mono_dom {A B : Set ℝ} (hBA : B ⊆ A) {f : A → ℝ} {L : ℝ}
    (hf : HasLimitAtTop f L) :
    HasLimitAtTop (fun x : B ↦ f ⟨x.1, hBA x.2⟩) L := by
  intro ε hε
  obtain ⟨M, hM, h⟩ := hf ε hε
  exact ⟨M, hM, fun x hx ↦ h ⟨x.1, hBA x.2⟩ hx⟩

/-- Pointwise equal functions on $A$ have identical limits at $+\infty$. -/
theorem HasLimitAtTop.congr {A : Set ℝ} {f g : A → ℝ} {L : ℝ}
    (hf : HasLimitAtTop f L) (hfg : ∀ x : A, f x = g x) :
    HasLimitAtTop g L := by
  intro ε hε
  obtain ⟨M, hM, h⟩ := hf ε hε
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  rw [← hfg x]
  exact h x hx

/-- Right-hand zero-limit predicate $\lim_{t \to 0^+} g(t) = 0$ on $B \subseteq \mathbb{R}$: for
every $\varepsilon > 0$ there exists $\delta > 0$ such that every $t \in B$ with $0 < t < \delta$
satisfies $|g(t)| < \varepsilon$. -/
def HasRightZeroLimit {B : Set ℝ} (g : B → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t : B, 0 < (t : ℝ) ∧ (t : ℝ) < δ → |g t| < ε

/-- Unfolding characterization of `HasRightZeroLimit`. -/
theorem hasRightZeroLimit_def {B : Set ℝ} (g : B → ℝ) :
    HasRightZeroLimit g ↔ ∀ ε > 0, ∃ δ > 0, ∀ t : B, 0 < (t : ℝ) ∧ (t : ℝ) < δ → |g t| < ε :=
  Iff.rfl

private lemma nhdsWithin_Ioi_zero_hasBasis :
    (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)).HasBasis (fun δ : ℝ ↦ 0 < δ)
      (fun δ ↦ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0) := by
  rw [nhdsWithin]
  exact Metric.nhds_basis_ball.inf_principal (Set.Ioi (0 : ℝ))

private lemma mem_ball_zero_inter_Ioi_iff {t δ : ℝ} :
    t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 ↔ 0 < t ∧ t < δ := by
  simp only [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq, sub_zero, Set.mem_Ioi]
  constructor
  · rintro ⟨hlt, hpos⟩
    exact ⟨hpos, by rwa [abs_of_pos hpos] at hlt⟩
  · rintro ⟨hpos, hlt⟩
    exact ⟨by rwa [abs_of_pos hpos], hpos⟩

/-- Equivalence between `HasRightZeroLimit g` on $B \subseteq \mathbb{R}$ and `Filter.Tendsto`
along `Filter.comap Subtype.val (𝓝[Set.Ioi 0] 0)`. -/
theorem hasRightZeroLimit_iff_tendsto {B : Set ℝ} (g : B → ℝ) :
    HasRightZeroLimit g ↔
      Filter.Tendsto g (Filter.comap Subtype.val (𝓝[Set.Ioi 0] 0)) (𝓝 0) := by
  rw [hasRightZeroLimit_def,
    (nhdsWithin_Ioi_zero_hasBasis.comap Subtype.val).tendsto_iff Metric.nhds_basis_ball]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ ?_
  constructor
  · rintro ⟨hδ, h⟩
    refine ⟨hδ, fun t ht ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact h t (mem_ball_zero_inter_Ioi_iff.mp ht)
  · rintro ⟨hδ, h⟩
    refine ⟨hδ, fun t ht ↦ ?_⟩
    have ht_mem : t ∈ Subtype.val ⁻¹' (Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0) :=
      mem_ball_zero_inter_Ioi_iff.mpr ht
    have hball : g t ∈ Metric.ball (0 : ℝ) ε := h t ht_mem
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hball

/-- Equivalence between `HasRightZeroLimit` on `Set.univ` and
`Filter.Tendsto g (𝓝[Set.Ioi 0] 0) (𝓝 0)` for total functions $g : \mathbb{R} \to \mathbb{R}$. -/
theorem hasRightZeroLimit_univ_iff_tendsto (g : ℝ → ℝ) :
    HasRightZeroLimit (Set.univ.domRestrict g) ↔ Filter.Tendsto g (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  rw [hasRightZeroLimit_def, nhdsWithin_Ioi_zero_hasBasis.tendsto_iff Metric.nhds_basis_ball]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ ?_
  constructor
  · rintro ⟨hδ, h⟩
    refine ⟨hδ, fun t ht ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact h ⟨t, trivial⟩ (mem_ball_zero_inter_Ioi_iff.mp ht)
  · rintro ⟨hδ, h⟩
    refine ⟨hδ, fun t ht ↦ ?_⟩
    rw [Set.domRestrict_apply]
    have hball : g t ∈ Metric.ball (0 : ℝ) ε := h t (mem_ball_zero_inter_Ioi_iff.mpr ht)
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hball

/-- On any positive domain $B \subseteq (0, \infty)$, the right-hand zero limit `HasRightZeroLimit`
coincides with the two-sided fizzle predicate `IsFizzle`. -/
theorem hasRightZeroLimit_iff_isFizzle_of_subset_Ioi {B : Set ℝ} (hB : B ⊆ Set.Ioi 0)
    (g : B → ℝ) :
    HasRightZeroLimit g ↔ IsFizzle g := by
  rw [hasRightZeroLimit_def, isFizzle_def]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun t ↦ ?_
  have ht_pos : 0 < (t : ℝ) := hB t.2
  rw [abs_of_pos ht_pos]

/-- Positive reciprocal domain $\{t \in \mathbb{R} \mid 0 < t \text{ and } 1 / t \in A\}$ associated
with $A \subseteq \mathbb{R}$. -/
def invPosDom (A : Set ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ 1 / t ∈ A}

/-- Unfolding equation for `invPosDom`. -/
theorem invPosDom_def (A : Set ℝ) :
    invPosDom A = {t : ℝ | 0 < t ∧ 1 / t ∈ A} :=
  rfl

@[simp, grind =]
theorem mem_invPosDom {A : Set ℝ} {t : ℝ} :
    t ∈ invPosDom A ↔ 0 < t ∧ 1 / t ∈ A :=
  Iff.rfl

/-- Every element of `invPosDom A` is strictly positive. -/
theorem invPosDom_subset_Ioi (A : Set ℝ) : invPosDom A ⊆ Set.Ioi 0 :=
  fun _ ht ↦ ht.1

/-- Reciprocal shifted output-error function $t \mapsto f(1 / t) - L$ on `invPosDom A`. -/
noncomputable def invShiftedError {A : Set ℝ} (f : A → ℝ) (L : ℝ) : invPosDom A → ℝ :=
  fun t ↦ f ⟨1 / t.1, t.2.2⟩ - L

/-- Unfolding equation for `invShiftedError`. -/
theorem invShiftedError_def {A : Set ℝ} (f : A → ℝ) (L : ℝ) :
    invShiftedError f L = fun t ↦ f ⟨1 / t.1, t.2.2⟩ - L :=
  rfl

@[simp, grind =]
theorem invShiftedError_apply {A : Set ℝ} (f : A → ℝ) (L : ℝ) (t : invPosDom A) :
    invShiftedError f L t = f ⟨1 / t.1, t.2.2⟩ - L :=
  rfl

private lemma lt_one_div_iff_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a < 1 / b ↔ b < 1 / a := by
  rw [lt_div_iff₀ hb, lt_div_iff₀ ha, mul_comm]

private lemma one_div_lt_iff_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / a < b ↔ 1 / b < a := by
  rw [div_lt_iff₀ ha, div_lt_iff₀ hb, mul_comm]

/-- Reciprocal reformulation of limits at infinity: $\lim_{x \to \infty} f(x) = L$ holds if and only
if $\lim_{t \to 0^+} (f(1 / t) - L) = 0$ on `invPosDom A`. -/
theorem hasLimitAtTop_iff_hasRightZeroLimit {A : Set ℝ} (f : A → ℝ) (L : ℝ) :
    HasLimitAtTop f L ↔ HasRightZeroLimit (invShiftedError f L) := by
  rw [hasLimitAtTop_def, hasRightZeroLimit_def]
  constructor
  · intro hf ε hε
    obtain ⟨M, hM, h⟩ := hf ε hε
    refine ⟨1 / M, one_div_pos.mpr hM, fun t ⟨ht0, htlt⟩ ↦ ?_⟩
    have hx_gt : M < 1 / (t : ℝ) := (lt_one_div_iff_of_pos ht0 hM).mp htlt
    simpa only [invShiftedError_apply] using h ⟨1 / t.1, t.2.2⟩ hx_gt
  · intro hg ε hε
    obtain ⟨δ, hδ, h⟩ := hg ε hε
    refine ⟨1 / δ, one_div_pos.mpr hδ, fun x hx ↦ ?_⟩
    have hx_pos : 0 < (x : ℝ) := lt_trans (one_div_pos.mpr hδ) hx
    have ht_pos : 0 < 1 / (x : ℝ) := one_div_pos.mpr hx_pos
    have ht_mem : 1 / (1 / (x : ℝ)) ∈ A := by
      rw [one_div_one_div]
      exact x.2
    let t : invPosDom A := ⟨1 / (x : ℝ), ⟨ht_pos, ht_mem⟩⟩
    have ht_lt : (t : ℝ) < δ := (one_div_lt_iff_of_pos hδ hx_pos).mp hx
    have hpt : (⟨1 / t.1, t.2.2⟩ : A) = x := by
      ext
      exact one_div_one_div (x : ℝ)
    simpa only [invShiftedError_apply, hpt] using h t ⟨ht_pos, ht_lt⟩

/-- Fizzle-function characterization of limits at infinity via `invShiftedError`. -/
theorem hasLimitAtTop_iff_isFizzle {A : Set ℝ} (f : A → ℝ) (L : ℝ) :
    HasLimitAtTop f L ↔ IsFizzle (invShiftedError f L) := by
  rw [hasLimitAtTop_iff_hasRightZeroLimit,
    hasRightZeroLimit_iff_isFizzle_of_subset_Ioi (invPosDom_subset_Ioi A)]

/-- Filter formulation of the reciprocal equivalence for total functions
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_atTop_iff_tendsto_nhdsWithin_Ioi_zero (f : ℝ → ℝ) (L : ℝ) :
    Filter.Tendsto f Filter.atTop (𝓝 L) ↔
      Filter.Tendsto (fun t ↦ f (1 / t) - L) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  rw [← hasLimitAtTop_univ_iff_tendsto, ← hasRightZeroLimit_univ_iff_tendsto,
    hasLimitAtTop_iff_hasRightZeroLimit, hasRightZeroLimit_def, hasRightZeroLimit_def]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h t ⟨ht0, htlt⟩
    simpa only [invShiftedError_apply, Set.domRestrict_apply] using
      h ⟨(t : ℝ), ⟨ht0, trivial⟩⟩ ⟨ht0, htlt⟩
  · intro h t ⟨ht0, htlt⟩
    simpa only [invShiftedError_apply, Set.domRestrict_apply] using
      h ⟨(t : ℝ), trivial⟩ ⟨ht0, htlt⟩

/-! ### Limit-at-infinity algebraic laws via the centered-at-zero reformulation -/

/-- Sum law for limits at $+\infty$, derived from `IsFizzle.add` via the reciprocal shift: if
$\lim_{x \to \infty} f(x) = L$ and $\lim_{x \to \infty} g(x) = M$, then
$\lim_{x \to \infty} (f + g)(x) = L + M$. -/
theorem HasLimitAtTop.add {A : Set ℝ} {f g : A → ℝ} {L M : ℝ}
    (hf : HasLimitAtTop f L) (hg : HasLimitAtTop g M) :
    HasLimitAtTop (f + g) (L + M) := by
  rw [hasLimitAtTop_iff_isFizzle] at hf hg ⊢
  refine (hf.add hg).congr fun t ↦ ?_
  change (f ⟨1 / t.1, t.2.2⟩ - L) + (g ⟨1 / t.1, t.2.2⟩ - M) =
    (f ⟨1 / t.1, t.2.2⟩ + g ⟨1 / t.1, t.2.2⟩) - (L + M)
  ring

/-- Scalar-multiplication law for limits at $+\infty$, derived from `IsFizzle.const_smul`: if
$\lim_{x \to \infty} f(x) = L$, then $\lim_{x \to \infty} (k \cdot f)(x) = k L$. -/
theorem HasLimitAtTop.const_smul {A : Set ℝ} (k : ℝ) {f : A → ℝ} {L : ℝ}
    (hf : HasLimitAtTop f L) :
    HasLimitAtTop (k • f) (k * L) := by
  rw [hasLimitAtTop_iff_isFizzle] at hf ⊢
  refine (hf.const_smul k).congr fun t ↦ ?_
  change k * (f ⟨1 / t.1, t.2.2⟩ - L) = k * f ⟨1 / t.1, t.2.2⟩ - k * L
  ring

/-- Negation law for limits at $+\infty$. -/
theorem HasLimitAtTop.neg {A : Set ℝ} {f : A → ℝ} {L : ℝ} (hf : HasLimitAtTop f L) :
    HasLimitAtTop (-f) (-L) := by
  have h := hf.const_smul (-1 : ℝ)
  rw [neg_one_mul] at h
  exact h.congr fun x ↦ by simp

/-- Difference law for limits at $+\infty$. -/
theorem HasLimitAtTop.sub {A : Set ℝ} {f g : A → ℝ} {L M : ℝ}
    (hf : HasLimitAtTop f L) (hg : HasLimitAtTop g M) :
    HasLimitAtTop (f - g) (L - M) := by
  have h := hf.add hg.neg
  rw [← sub_eq_add_neg] at h
  exact h.congr fun x ↦ (sub_eq_add_neg (f x) (g x)).symm

/-- Product law for limits at $+\infty$, derived from `IsFizzle.mul`, `IsFizzle.const_smul`, and
`IsFizzle.add`: if $\lim_{x \to \infty} f(x) = L$ and $\lim_{x \to \infty} g(x) = M$, then
$\lim_{x \to \infty} (f \cdot g)(x) = L M$. -/
theorem HasLimitAtTop.mul {A : Set ℝ} {f g : A → ℝ} {L M : ℝ}
    (hf : HasLimitAtTop f L) (hg : HasLimitAtTop g M) :
    HasLimitAtTop (f * g) (L * M) := by
  rw [hasLimitAtTop_iff_isFizzle] at hf hg ⊢
  have hcomb : IsFizzle
      (invShiftedError f L * invShiftedError g M +
        M • invShiftedError f L + L • invShiftedError g M) :=
    ((hf.mul hg).add (hf.const_smul M)).add (hg.const_smul L)
  refine hcomb.congr fun t ↦ ?_
  change (f ⟨1 / t.1, t.2.2⟩ - L) * (g ⟨1 / t.1, t.2.2⟩ - M) +
      M * (f ⟨1 / t.1, t.2.2⟩ - L) + L * (g ⟨1 / t.1, t.2.2⟩ - M) =
    f ⟨1 / t.1, t.2.2⟩ * g ⟨1 / t.1, t.2.2⟩ - L * M
  ring

/-! ### Rational benchmark example at infinity -/

/-- The rational function $x \mapsto \frac{2x + 1}{3x - 4}$ analyzed at $+\infty$. -/
noncomputable def exampleAtTopFun (x : ℝ) : ℝ :=
  (2 * x + 1) / (3 * x - 4)

/-- Unfolding equation for `exampleAtTopFun`. -/
theorem exampleAtTopFun_def :
    exampleAtTopFun = fun x ↦ (2 * x + 1) / (3 * x - 4) :=
  rfl

@[simp, grind =]
theorem exampleAtTopFun_apply (x : ℝ) :
    exampleAtTopFun x = (2 * x + 1) / (3 * x - 4) :=
  rfl

/-- Exact reciprocal-error algebraic identity: for $t \neq 0$ and $3 - 4t \neq 0$,
$\frac{2(1/t) + 1}{3(1/t) - 4} - \frac{2}{3} = \frac{11t}{3(3 - 4t)}$. -/
theorem exampleAtTopFun_inv_sub {t : ℝ} (ht : t ≠ 0) (hden : 3 - 4 * t ≠ 0) :
    exampleAtTopFun (1 / t) - 2 / 3 = (11 * t) / (3 * (3 - 4 * t)) := by
  have hnum : 2 * (1 / t) + 1 = (2 + t) / t := by
    field_simp [ht]
  have hden_eq : 3 * (1 / t) - 4 = (3 - 4 * t) / t := by
    field_simp [ht]
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  rw [exampleAtTopFun_apply, hnum, hden_eq, div_div_div_cancel_right₀ ht,
    div_sub_div _ _ hden h3]
  congr 1 <;> ring

/-- Absolute-value factorization of the reciprocal error for `exampleAtTopFun`: for $t \neq 0$ and
$3 - 4t \neq 0$,
$\left|\frac{2(1/t) + 1}{3(1/t) - 4} - \frac{2}{3}\right| = \frac{11}{3} \cdot \frac{1}{|3 - 4t|}
\cdot |t|$. -/
theorem abs_exampleAtTopFun_inv_sub {t : ℝ} (ht : t ≠ 0) (hden : 3 - 4 * t ≠ 0) :
    |exampleAtTopFun (1 / t) - 2 / 3| = (11 / 3) * (1 / |3 - 4 * t|) * |t| := by
  rw [exampleAtTopFun_inv_sub ht hden, abs_div, abs_mul, abs_mul]
  have h11 : |(11 : ℝ)| = 11 := by norm_num
  have h3 : |(3 : ℝ)| = 3 := by norm_num
  rw [h11, h3]
  ring

/-- Counterexample to the unadjusted threshold $\min\{3/8, 9\varepsilon/14\}$: at
$\varepsilon = 1/2$ and $t = 8/25$, one has $0 < t < \min\{3/8, 9\varepsilon/14\}$ yet
$\left|\frac{2(1/t) + 1}{3(1/t) - 4} - \frac{2}{3}\right| = \frac{88}{129} > \frac{1}{2}$. -/
theorem not_exampleAtTopFun_inv_bound_unadjusted :
    ∃ ε > 0, ∃ t > 0,
      t < min (3 / 8) (9 * ε / 14) ∧ ¬ |exampleAtTopFun (1 / t) - 2 / 3| < ε := by
  refine ⟨1 / 2, by norm_num, 8 / 25, by norm_num, ?_, ?_⟩
  · norm_num
  · rw [exampleAtTopFun_apply]
    norm_num

/-- Positivity of the repaired explicit input threshold $\delta = \min\{3/8, 9\varepsilon/22\}$ for
every $\varepsilon > 0$. -/
theorem exampleAtTopFun_delta_pos {ε : ℝ} (hε : 0 < ε) :
    0 < min (3 / 8) (9 * ε / 22) := by
  refine lt_min (by norm_num) ?_
  linarith

/-- Explicit upper bound for the reciprocal error of `exampleAtTopFun`: whenever
$0 < t < \min\{3/8, 9\varepsilon/22\}$, one has
$\left|\frac{2(1/t) + 1}{3(1/t) - 4} - \frac{2}{3}\right| < \varepsilon$. -/
theorem exampleAtTopFun_inv_bound {ε t : ℝ} (ht0 : 0 < t)
    (ht : t < min (3 / 8) (9 * ε / 22)) :
    |exampleAtTopFun (1 / t) - 2 / 3| < ε := by
  have ht1 : t < 3 / 8 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : t < 9 * ε / 22 := lt_of_lt_of_le ht (min_le_right _ _)
  have hden_gt : 3 / 2 < 3 - 4 * t := by linarith
  have hden_pos : 0 < 3 - 4 * t := by linarith
  have hinv_lt : 1 / |3 - 4 * t| < 2 / 3 := by
    rw [abs_of_pos hden_pos, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  rw [abs_exampleAtTopFun_inv_sub ht0.ne' hden_pos.ne', abs_of_pos ht0]
  have hstep1 : (11 / 3) * (1 / |3 - 4 * t|) < (11 / 3) * (2 / 3) :=
    mul_lt_mul_of_pos_left hinv_lt (by norm_num)
  have hpos_left : 0 ≤ (11 / 3 : ℝ) * (1 / |3 - 4 * t|) := by positivity
  calc (11 / 3) * (1 / |3 - 4 * t|) * t
      < ((11 / 3) * (2 / 3)) * (9 * ε / 22) :=
        mul_lt_mul'' hstep1 ht2 hpos_left ht0.le
    _ = ε := by ring

/-- Limit at $+\infty$ of $x \mapsto \frac{2x + 1}{3x - 4}$ on $\mathbb{R}$, proved via the
reciprocal reformulation `hasLimitAtTop_iff_hasRightZeroLimit`. -/
theorem hasLimitAtTop_exampleAtTopFun_univ :
    HasLimitAtTop (Set.univ.domRestrict exampleAtTopFun) (2 / 3) := by
  rw [hasLimitAtTop_iff_hasRightZeroLimit, hasRightZeroLimit_def]
  intro ε hε
  refine ⟨min (3 / 8) (9 * ε / 22), exampleAtTopFun_delta_pos hε, fun t ⟨ht0, htlt⟩ ↦ ?_⟩
  rw [invShiftedError_apply, Set.domRestrict_apply]
  exact exampleAtTopFun_inv_bound ht0 htlt

/-- Limit at $+\infty$ of $x \mapsto \frac{2x + 1}{3x - 4}$ on its natural domain
$\{x \in \mathbb{R} \mid 3x - 4 \neq 0\}$ where the denominator never vanishes. -/
theorem hasLimitAtTop_exampleAtTopFun :
    HasLimitAtTop (fun x : {x : ℝ | 3 * x - 4 ≠ 0} ↦ exampleAtTopFun x.1) (2 / 3) := by
  exact (hasLimitAtTop_exampleAtTopFun_univ.mono_dom (Set.subset_univ _)).congr fun _ ↦ rfl

/-! ### Section 7.1: Centered-at-zero reformulation of one-dimensional derivatives -/

/-- Centered-at-zero equivalence for the difference quotient of $f : \mathbb{R} \to \mathbb{R}$ at
$c$: $\lim_{x \to c} \frac{f(x) - f(c)}{x - c} = f'$ holds if and only if
$t \mapsto \frac{f(c + t) - f(c) - f' t}{t}$ is a fizzle function. -/
theorem hasEpsDeltaLimit_slope_iff_isFizzle (f : ℝ → ℝ) (c f' : ℝ) :
    HasEpsDeltaLimit (Set.univ.domRestrict fun x ↦ (f x - f c) / (x - c)) c f' ↔
      IsFizzle (Set.univ.domRestrict fun t ↦ (f (c + t) - f c - f' * t) / t) := by
  rw [hasEpsDeltaLimit_iff_isFizzle]
  have hnear : EventuallyNear 0
      (fun t : (Set.univ : Set ℝ) ↦
        shiftedError (Set.univ.domRestrict fun x ↦ (f x - f c) / (x - c)) c f' ⟨t.1, trivial⟩ =
          (Set.univ.domRestrict fun s ↦ (f (c + s) - f c - f' * s) / s) t) := by
    rw [eventuallyNear_def]
    refine ⟨1, zero_lt_one, fun t ⟨hne, _⟩ ↦ ?_⟩
    have ht0 : (t : ℝ) ≠ 0 := abs_pos.mp (by simpa only [sub_zero] using hne)
    simp only [shiftedError_apply, Set.domRestrict_apply, add_sub_cancel_left]
    field_simp [ht0]
  constructor
  · intro hf
    have hf' : IsFizzle (fun t : (Set.univ : Set ℝ) ↦
        shiftedError (Set.univ.domRestrict fun x ↦ (f x - f c) / (x - c)) c f' ⟨t.1, trivial⟩) :=
      hf.mono_dom fun _ _ ↦ trivial
    exact (IsFizzle.congr_eventuallyNear hnear).mp hf'
  · intro hf
    have hf' : IsFizzle (fun t : (Set.univ : Set ℝ) ↦
        shiftedError (Set.univ.domRestrict fun x ↦ (f x - f c) / (x - c)) c f' ⟨t.1, trivial⟩) :=
      (IsFizzle.congr_eventuallyNear hnear).mpr hf
    exact (hf'.mono_dom (Set.subset_univ _)).congr fun _ ↦ rfl

/-- Punctured-domain centered-at-zero equivalence for the difference quotient on
$\{x \in \mathbb{R} \mid x \neq c\}$ and $\{t \in \mathbb{R} \mid t \neq 0\}$, avoiding zero
denominators at every domain point. -/
theorem hasEpsDeltaLimit_slope_ne_iff_isFizzle_ne (f : ℝ → ℝ) (c f' : ℝ) :
    HasEpsDeltaLimit (fun x : {x : ℝ | x ≠ c} ↦ (f x.1 - f c) / (x.1 - c)) c f' ↔
      IsFizzle (fun t : {t : ℝ | t ≠ 0} ↦ (f (c + t.1) - f c - f' * t.1) / t.1) := by
  rw [hasEpsDeltaLimit_iff_isFizzle]
  have hsub₁ : {t : ℝ | t ≠ 0} ⊆ shiftedDom {x : ℝ | x ≠ c} c := by
    intro t ht
    rw [mem_shiftedDom, Set.mem_ofPred_eq]
    intro hct
    exact ht (by linarith)
  have hsub₂ : shiftedDom {x : ℝ | x ≠ c} c ⊆ {t : ℝ | t ≠ 0} := by
    intro t ht
    rw [mem_shiftedDom, Set.mem_ofPred_eq] at ht
    rw [Set.mem_ofPred_eq]
    intro ht0
    exact ht (by linarith)
  constructor
  · intro hf
    refine (hf.mono_dom hsub₁).congr fun t ↦ ?_
    have ht0 : t.1 ≠ 0 := t.2
    simp only [shiftedError_apply, add_sub_cancel_left]
    field_simp [ht0]
  · intro hf
    refine (hf.mono_dom hsub₂).congr fun t ↦ ?_
    have ht0 : t.1 ≠ 0 := hsub₂ t.2
    simp only [shiftedError_apply, add_sub_cancel_left]
    field_simp [ht0]

/-- Equivalence between `HasDerivAt f f' c` and the centered-at-zero `IsFizzle` condition on the
linearized difference quotient $t \mapsto \frac{f(c + t) - f(c) - f' t}{t}$. -/
theorem hasDerivAt_iff_isFizzle_quotient (f : ℝ → ℝ) (c f' : ℝ) :
    HasDerivAt f f' c ↔
      IsFizzle (Set.univ.domRestrict fun t ↦ (f (c + t) - f c - f' * t) / t) := by
  rw [hasDerivAt_iff_tendsto, ← map_add_left_nhds_zero c, Filter.tendsto_map'_iff,
    isFizzle_univ_iff_tendsto, Metric.tendsto_nhds_nhds, Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h t _ hdist
    have hstep := h hdist
    simp only [Function.comp_apply, add_sub_cancel_left, Real.dist_eq, sub_zero, Real.norm_eq_abs,
      smul_eq_mul] at hstep ⊢
    have hrew : |(|t|⁻¹ * |f (c + t) - f c - t * f'|)| = |(f (c + t) - f c - f' * t) / t| := by
      rw [abs_of_nonneg (by positivity), abs_div, div_eq_inv_mul, mul_comm t f']
    rwa [← hrew]
  · intro h t hdist
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [hε]
    · have ht_mem : t ∈ ({0}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr ht0
      have hstep := h ht_mem hdist
      simp only [Function.comp_apply, add_sub_cancel_left, Real.dist_eq, sub_zero, Real.norm_eq_abs,
        smul_eq_mul] at hstep ⊢
      have hrew : |(|t|⁻¹ * |f (c + t) - f c - t * f'|)| = |(f (c + t) - f c - f' * t) / t| := by
        rw [abs_of_nonneg (by positivity), abs_div, div_eq_inv_mul, mul_comm t f']
      rwa [hrew]

/-- Equivalence between `HasDerivAt f f' c` and the `IsFizzle` condition on the punctured domain
$\{t \in \mathbb{R} \mid t \neq 0\}$. -/
theorem hasDerivAt_iff_isFizzle_quotient_ne (f : ℝ → ℝ) (c f' : ℝ) :
    HasDerivAt f f' c ↔
      IsFizzle (fun t : {t : ℝ | t ≠ 0} ↦ (f (c + t.1) - f c - f' * t.1) / t.1) := by
  rw [hasDerivAt_iff_isFizzle_quotient, ← hasEpsDeltaLimit_slope_iff_isFizzle,
    ← hasEpsDeltaLimit_slope_ne_iff_isFizzle_ne, hasEpsDeltaLimit_def, hasEpsDeltaLimit_def]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx
    exact h ⟨x.1, trivial⟩ hx
  · intro h x ⟨hne, hlt⟩
    have hx_ne : x.1 ≠ c := sub_ne_zero.mp (abs_pos.mp hne)
    simpa only [Set.domRestrict_apply] using h ⟨x.1, hx_ne⟩ ⟨hne, hlt⟩

/-! ### Section 7.2: Normed spaces and Fréchet derivatives -/

/-- The four norm axioms (non-negativity, non-degeneracy, real scalar homogeneity, and triangle
inequality) satisfied by every real normed space `V`. -/
theorem normedSpace_axioms (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (∀ v : V, 0 ≤ ‖v‖) ∧
      (∀ v : V, ‖v‖ = 0 ↔ v = 0) ∧
      (∀ (c : ℝ) (v : V), ‖c • v‖ = |c| * ‖v‖) ∧
      (∀ u v : V, ‖u + v‖ ≤ ‖u‖ + ‖v‖) :=
  ⟨norm_nonneg, fun _ ↦ norm_eq_zero, fun c v ↦ by rw [norm_smul, Real.norm_eq_abs], norm_add_le⟩

/-- On $\mathbb{R}$, the canonical norm coincides with the absolute value $|\cdot|$. -/
theorem real_norm_eq_abs (x : ℝ) : ‖x‖ = |x| :=
  Real.norm_eq_abs x

/-- Fréchet quotient limit predicate at $v \in V$ for a candidate approximation map $L : V \to W$
between normed additive groups:
$\lim_{\|u\|_V \to 0} \frac{\|f(v + u) - f(v) - L(u)\|_W}{\|u\|_V} = 0$. -/
def HasFrechetQuotientLimit {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (f : V → W) (v : V) (L : V → W) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ u : V, 0 < ‖u‖ ∧ ‖u‖ < δ → ‖f (v + u) - f v - L u‖ / ‖u‖ < ε

/-- Unfolding characterization of `HasFrechetQuotientLimit`. -/
theorem hasFrechetQuotientLimit_def {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (f : V → W) (v : V) (L : V → W) :
    HasFrechetQuotientLimit f v L ↔
      ∀ ε > 0, ∃ δ > 0, ∀ u : V, 0 < ‖u‖ ∧ ‖u‖ < δ → ‖f (v + u) - f v - L u‖ / ‖u‖ < ε :=
  Iff.rfl

/-- Equivalence between `HasFrechetQuotientLimit f v L` and convergence of the Fréchet quotient to
$0$ along the punctured neighborhood filter `𝓝[≠] (0 : V)`. -/
theorem hasFrechetQuotientLimit_iff_tendsto {V W : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup W] (f : V → W) (v : V) (L : V → W) :
    HasFrechetQuotientLimit f v L ↔
      Filter.Tendsto (fun u : V ↦ ‖f (v + u) - f v - L u‖ / ‖u‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasFrechetQuotientLimit_def, Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h u hu hdist
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hu)
    rw [dist_zero_right] at hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact h u ⟨hu_pos, hdist⟩
  · intro h u ⟨hu_pos, hlt⟩
    have hu_mem : u ∈ ({0}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr (norm_pos_iff.mp hu_pos)
    have hdist : dist u 0 < δ := by rwa [dist_zero_right]
    have hres := h hu_mem hdist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hres

/-- Counterexample to uniqueness of `HasFrechetQuotientLimit` over arbitrary (non-linear) maps
$L : V \to W$: for $V = W = \mathbb{R}$, $f = 0$, and $v = 0$, the distinct maps $L_1(u) = 0$ and
$L_2(u) = u^2$ both satisfy `HasFrechetQuotientLimit`. -/
theorem exists_ne_maps_hasFrechetQuotientLimit :
    ∃ (L₁ L₂ : ℝ → ℝ), L₁ ≠ L₂ ∧
      HasFrechetQuotientLimit (fun _ : ℝ ↦ (0 : ℝ)) 0 L₁ ∧
      HasFrechetQuotientLimit (fun _ : ℝ ↦ (0 : ℝ)) 0 L₂ := by
  refine ⟨fun _ ↦ 0, fun u ↦ u ^ 2, ?_, ?_, ?_⟩
  · intro h
    have h1 := congr_fun h 1
    norm_num at h1
  · intro ε hε
    refine ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩
    simpa using hε
  · intro ε hε
    refine ⟨ε, hε, fun u ⟨hu0, hult⟩ ↦ ?_⟩
    dsimp only
    simp only [Real.norm_eq_abs] at hu0 hult ⊢
    have hcalc : |0 - 0 - u ^ 2| / |u| = |u| := by
      rw [sub_zero, zero_sub, abs_neg, abs_pow, sq, mul_div_cancel_right₀ |u| hu0.ne']
    rwa [hcalc]

/-- Sharp Fréchet derivative equivalence for continuous linear maps $f' : V \to_{L[\mathbb{R}]} W$:
`HasFDerivAt f f' v` holds if and only if `HasFrechetQuotientLimit f v f'` holds. -/
theorem hasFDerivAt_iff_hasFrechetQuotientLimit {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V → W) (v : V) (f' : V →L[ℝ] W) :
    HasFDerivAt f f' v ↔ HasFrechetQuotientLimit f v f' := by
  rw [hasFDerivAt_iff_tendsto, ← map_add_left_nhds_zero v, Filter.tendsto_map'_iff,
    Metric.tendsto_nhds_nhds, hasFrechetQuotientLimit_def]
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h u ⟨_, hlt⟩
    have hdist : dist u 0 < δ := by rwa [dist_zero_right]
    have hstep := h hdist
    simp only [Function.comp_apply, add_sub_cancel_left, Real.dist_eq, sub_zero] at hstep
    rw [abs_of_nonneg (by positivity), ← div_eq_inv_mul] at hstep
    exact hstep
  · intro h u hdist
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [hε]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      rw [dist_zero_right] at hdist
      have hstep := h u ⟨hu_pos, hdist⟩
      simp only [Function.comp_apply, add_sub_cancel_left, Real.dist_eq, sub_zero]
      rwa [abs_of_nonneg (by positivity), ← div_eq_inv_mul]

/-- Open-set Fréchet derivative equivalence: for any open subset $U \subseteq V$ and $v \in U$,
`HasFDerivWithinAt f f' U v` holds if and only if `HasFrechetQuotientLimit f v f'` holds. -/
theorem hasFDerivWithinAt_iff_hasFrechetQuotientLimit_of_isOpen {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set V} (hU : IsOpen U) {v : V} (hv : v ∈ U) (f : V → W) (f' : V →L[ℝ] W) :
    HasFDerivWithinAt f f' U v ↔ HasFrechetQuotientLimit f v f' := by
  rw [hasFDerivWithinAt_of_isOpen hU hv, hasFDerivAt_iff_hasFrechetQuotientLimit]

/-- Uniqueness of the Fréchet derivative among continuous linear maps $V \to_{L[\mathbb{R}]} W$: if
both $f_1'$ and $f_2'$ satisfy `HasFrechetQuotientLimit f v`, then $f_1' = f_2'$. -/
theorem hasFrechetQuotientLimit_unique_continuousLinearMap {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {v : V} {f₁' f₂' : V →L[ℝ] W}
    (h₁ : HasFrechetQuotientLimit f v f₁') (h₂ : HasFrechetQuotientLimit f v f₂') :
    f₁' = f₂' :=
  ((hasFDerivAt_iff_hasFrechetQuotientLimit f v f₁').mpr h₁).unique
    ((hasFDerivAt_iff_hasFrechetQuotientLimit f v f₂').mpr h₂)

/-- Multivariable nonlinear benchmark on $\mathbb{R}^2 = \mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\,2)$: the squared Euclidean norm $x \mapsto \|x\|^2$ satisfies
`HasFrechetQuotientLimit` at every $v \in \mathbb{R}^2$ with continuous linear derivative
$u \mapsto 2 \langle v, u \rangle$. -/
theorem hasFrechetQuotientLimit_euclidean_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    HasFrechetQuotientLimit (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) v
      (((2 : ℝ) • innerSL ℝ v : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) := by
  intro ε hε
  refine ⟨ε, hε, fun u ⟨hu_pos, hlt⟩ ↦ ?_⟩
  dsimp only
  have hexp :
      ‖v + u‖ ^ 2 - ‖v‖ ^ 2 - (((2 : ℝ) • innerSL ℝ v : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u) =
        ‖u‖ ^ 2 := by
    have hpol := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two v u
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    linarith [sq ‖v + u‖, sq ‖v‖, sq ‖u‖]
  rw [hexp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖u‖), sq,
    mul_div_cancel_right₀ ‖u‖ hu_pos.ne']
  exact hlt

/-- Multivariable `HasFDerivAt` witness for $x \mapsto \|x\|^2$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$, deduced from
`hasFrechetQuotientLimit_euclidean_norm_sq`. -/
theorem hasFDerivAt_euclidean_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v :=
  (hasFDerivAt_iff_hasFrechetQuotientLimit _ v _).mpr (hasFrechetQuotientLimit_euclidean_norm_sq v)

/-- Non-degenerate multivariable Fréchet witness: there exists a nonzero vector
$v \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ with nonzero derivative
$2 \langle v, \cdot \rangle \neq 0$ satisfying `HasFrechetQuotientLimit` for $x \mapsto \|x\|^2$. -/
theorem exists_nonzero_euclidean_norm_sq_frechet :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
      ((2 : ℝ) • innerSL ℝ v : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ≠ 0 ∧
      HasFrechetQuotientLimit (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) v
        (((2 : ℝ) • innerSL ℝ v : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  refine ⟨v₀, ?_, ?_, hasFrechetQuotientLimit_euclidean_norm_sq v₀⟩
  · intro h0
    rw [h0, norm_zero] at hv₀_norm
    exact zero_ne_one hv₀_norm
  · intro h0
    have heval : ((2 : ℝ) • innerSL ℝ v₀) v₀ = 0 := by rw [h0, zero_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_mul_norm, hv₀_norm, smul_eq_mul] at heval
    norm_num at heval

/-! ### Section 7.3: Topological vector spaces and origin-shift neighborhood limits -/

/-- In any topological vector space `X` over a field `𝕜` (modeled via `ContinuousAdd X` and
`ContinuousSMul 𝕜 X`), addition $X \times X \to X$ and scalar multiplication $\mathbb{K} \times X
\to X$ are continuous. -/
theorem tvs_continuous_ops (𝕜 X : Type*) [Field 𝕜] [TopologicalSpace 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] :
    Continuous (fun p : X × X ↦ p.1 + p.2) ∧ Continuous (fun p : 𝕜 × X ↦ p.1 • p.2) :=
  ⟨continuous_add, continuous_smul⟩

/-- Every topological module over a topological ring has continuous negation (multiplication by
$-1$) and is therefore a topological additive group (`IsTopologicalAddGroup X`), without requiring
a separate `ContinuousNeg X` assumption. -/
theorem isTopologicalAddGroup_of_tvs (𝕜 X : Type*) [Ring 𝕜] [TopologicalSpace 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] :
    IsTopologicalAddGroup X := by
  have : ContinuousNeg X := ContinuousNeg.of_continuousConstSMul 𝕜 X
  exact {}

/-- Every topological module over a topological ring is a `RegularSpace` (via its right canonical
uniformity), without assuming any $T_0$ separation axiom. -/
theorem regularSpace_of_tvs (𝕜 X : Type*) [Ring 𝕜] [TopologicalSpace 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] :
    RegularSpace X := by
  have : IsTopologicalAddGroup X := isTopologicalAddGroup_of_tvs 𝕜 X
  let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  infer_instance

/-- Every $T_0$ topological module over a topological ring is $T_3$ (`T3Space`). -/
theorem t3Space_of_tvs_t0Space (𝕜 X : Type*) [Ring 𝕜] [TopologicalSpace 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] [T0Space X] :
    T3Space X := by
  have : RegularSpace X := regularSpace_of_tvs 𝕜 X
  infer_instance

/-- Every $T_0$ topological module over a topological ring is Hausdorff (`T2Space`). -/
theorem t2Space_of_tvs_t0Space (𝕜 X : Type*) [Ring 𝕜] [TopologicalSpace 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] [T0Space X] :
    T2Space X := by
  have : T3Space X := t3Space_of_tvs_t0Space 𝕜 X
  infer_instance

/-- Unpunctured origin-neighborhood limit predicate between pointed topological spaces: for every
neighborhood $V$ of $0 \in Y$, there exists a neighborhood $U$ of $0 \in X$ with $f(U) \subseteq V$.
-/
def HasOriginNhdsLimit {X Y : Type*} [Zero X] [Zero Y] [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), f '' U ⊆ V

/-- Unfolding characterization of `HasOriginNhdsLimit`. -/
theorem hasOriginNhdsLimit_def {X Y : Type*} [Zero X] [Zero Y] [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) :
    HasOriginNhdsLimit f ↔ ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), f '' U ⊆ V :=
  Iff.rfl

/-- Equivalence between `HasOriginNhdsLimit f` and `Filter.Tendsto f (𝓝 0) (𝓝 0)`. -/
theorem hasOriginNhdsLimit_iff_tendsto {X Y : Type*} [Zero X] [Zero Y] [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) :
    HasOriginNhdsLimit f ↔ Filter.Tendsto f (𝓝 0) (𝓝 0) := by
  rw [hasOriginNhdsLimit_def, Filter.tendsto_def]
  refine forall₂_congr fun V _ ↦ ?_
  constructor
  · rintro ⟨U, hU, hsub⟩
    exact Filter.mem_of_superset hU (Set.image_subset_iff.mp hsub)
  · intro hpre
    exact ⟨f ⁻¹' V, hpre, Set.image_preimage_subset f V⟩

/-- Origin-shifted neighborhood limit predicate $\lim_{t \to 0} (f(c + t) - L) = 0$ between
additive groups equipped with topologies. -/
def HasShiftedNhdsLimit {X Y : Type*} [AddGroup X] [AddGroup Y] [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (c : X) (L : Y) : Prop :=
  HasOriginNhdsLimit (fun t ↦ f (c + t) - L)

/-- Unfolding characterization of `HasShiftedNhdsLimit`. -/
theorem hasShiftedNhdsLimit_def {X Y : Type*} [AddGroup X] [AddGroup Y] [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (c : X) (L : Y) :
    HasShiftedNhdsLimit f c L ↔ HasOriginNhdsLimit (fun t ↦ f (c + t) - L) :=
  Iff.rfl

private lemma continuous_to_top {α β : Type*} [TopologicalSpace α] (f : α → β) :
    @Continuous α β ‹_› ⊤ f :=
  (@continuous_def α β ‹_› ⊤ f).mpr fun s hs ↦ by
    rcases (TopologicalSpace.isOpen_top_iff s).mp hs with rfl | rfl
    · exact isOpen_empty
    · exact isOpen_univ

/-- Indiscrete topological vector space counterexample: $\mathbb{R}$ equipped with the indiscrete
topology $\top$ is a nontrivial topological vector space over $\mathbb{R}$ that fails `T2Space` and
admits distinct neighborhood limits $0 \neq 1$ for the identity map at $0$. -/
theorem exists_tvs_not_t2Space_and_nonunique_limit :
    @ContinuousAdd ℝ ⊤ _ ∧
      @ContinuousSMul ℝ ℝ _ _ ⊤ ∧
      Nontrivial ℝ ∧
      ¬ @T2Space ℝ ⊤ ∧
      ∃ (L₁ L₂ : ℝ), L₁ ≠ L₂ ∧
        @HasShiftedNhdsLimit ℝ ℝ _ _ ⊤ ⊤ id 0 L₁ ∧
        @HasShiftedNhdsLimit ℝ ℝ _ _ ⊤ ⊤ id 0 L₂ := by
  have hadd : @ContinuousAdd ℝ ⊤ _ :=
    @ContinuousAdd.mk ℝ ⊤ _
      (@continuous_to_top (ℝ × ℝ) ℝ (@instTopologicalSpaceProd ℝ ℝ ⊤ ⊤) fun p ↦ p.1 + p.2)
  have hsmul : @ContinuousSMul ℝ ℝ _ _ ⊤ :=
    @ContinuousSMul.mk ℝ ℝ _ _ ⊤
      (@continuous_to_top (ℝ × ℝ) ℝ (@instTopologicalSpaceProd ℝ ℝ inferInstance ⊤)
        fun p ↦ p.1 • p.2)
  have hnot_t2 : ¬ @T2Space ℝ ⊤ := by
    intro ht2
    obtain ⟨U, V, hU, hV, h0U, h1V, hdisj⟩ := @t2_separation ℝ ⊤ ht2 0 1 zero_ne_one
    rcases (TopologicalSpace.isOpen_top_iff U).mp hU with rfl | rfl
    · exact h0U
    · rcases (TopologicalSpace.isOpen_top_iff V).mp hV with rfl | rfl
      · exact h1V
      · have h0mem : (0 : ℝ) ∈ (Set.univ : Set ℝ) := trivial
        exact (Set.disjoint_left.mp hdisj) h0mem h0mem
  have hlim : ∀ L : ℝ, @HasShiftedNhdsLimit ℝ ℝ _ _ ⊤ ⊤ id 0 L := by
    intro L V hV
    obtain ⟨W, hWV, hWopen, h0W⟩ := @mem_nhds_iff ℝ ⊤ 0 V |>.mp hV
    rcases (TopologicalSpace.isOpen_top_iff W).mp hWopen with rfl | rfl
    · exact False.elim h0W
    · have hVuniv : V = Set.univ := Set.eq_univ_of_univ_subset hWV
      refine ⟨Set.univ, @Filter.univ_mem ℝ (@nhds ℝ ⊤ 0), ?_⟩
      rw [hVuniv]
      exact Set.subset_univ _
  exact ⟨hadd, hsmul, inferInstance, hnot_t2, ⟨0, 1, zero_ne_one, hlim 0, hlim 1⟩⟩

/-- Translation equivalence for neighborhood limits: when addition is continuous on `X` and `Y`
(in particular, for any topological vector spaces `X` and `Y`), `HasShiftedNhdsLimit f c L` holds if
and only if for every neighborhood $V$ of $L$ there exists a neighborhood $U$ of $c$ with
$f(U) \subseteq V$. -/
theorem hasShiftedNhdsLimit_iff_nhds {X Y : Type*} [AddGroup X] [TopologicalSpace X]
    [ContinuousAdd X] [AddGroup Y] [TopologicalSpace Y] [ContinuousAdd Y]
    (f : X → Y) (c : X) (L : Y) :
    HasShiftedNhdsLimit f c L ↔ ∀ V ∈ 𝓝 L, ∃ U ∈ 𝓝 c, f '' U ⊆ V := by
  rw [hasShiftedNhdsLimit_def, hasOriginNhdsLimit_def]
  constructor
  · intro hf V hV
    have hV₀ : (fun z : Y ↦ z + L) ⁻¹' V ∈ 𝓝 (0 : Y) := by
      refine (continuous_add_const L).continuousAt.preimage_mem_nhds ?_
      simpa only [zero_add] using hV
    obtain ⟨U₀, hU₀, hsub⟩ := hf ((fun z : Y ↦ z + L) ⁻¹' V) hV₀
    have hU : (fun x : X ↦ -c + x) ⁻¹' U₀ ∈ 𝓝 c := by
      refine (continuous_const_add (-c)).continuousAt.preimage_mem_nhds ?_
      simpa only [neg_add_cancel] using hU₀
    refine ⟨(fun x : X ↦ -c + x) ⁻¹' U₀, hU, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hmem : f (c + (-c + x)) - L ∈ (fun z : Y ↦ z + L) ⁻¹' V :=
      hsub ⟨-c + x, hx, rfl⟩
    rw [Set.mem_preimage, add_neg_cancel_left, sub_add_cancel] at hmem
    exact hmem
  · intro h V₀ hV₀
    have hV : (fun y : Y ↦ y - L) ⁻¹' V₀ ∈ 𝓝 L := by
      have hcont : Continuous (fun y : Y ↦ y - L) := by
        simpa only [sub_eq_add_neg] using continuous_add_const (-L)
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa only [sub_self] using hV₀
    obtain ⟨U, hU, hsub⟩ := h ((fun y : Y ↦ y - L) ⁻¹' V₀) hV
    have hU₀ : (fun t : X ↦ c + t) ⁻¹' U ∈ 𝓝 (0 : X) := by
      refine (continuous_const_add c).continuousAt.preimage_mem_nhds ?_
      simpa only [add_zero] using hU
    refine ⟨(fun t : X ↦ c + t) ⁻¹' U, hU₀, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hsub ⟨c + t, ht, rfl⟩

/-- Equivalence between `HasShiftedNhdsLimit f c L` and `Filter.Tendsto f (𝓝 c) (𝓝 L)`. -/
theorem hasShiftedNhdsLimit_iff_tendsto_nhds {X Y : Type*} [AddGroup X] [TopologicalSpace X]
    [ContinuousAdd X] [AddGroup Y] [TopologicalSpace Y] [ContinuousAdd Y]
    (f : X → Y) (c : X) (L : Y) :
    HasShiftedNhdsLimit f c L ↔ Filter.Tendsto f (𝓝 c) (𝓝 L) := by
  rw [hasShiftedNhdsLimit_iff_nhds, Filter.tendsto_def]
  refine forall₂_congr fun V _ ↦ ?_
  constructor
  · rintro ⟨U, hU, hsub⟩
    exact Filter.mem_of_superset hU (Set.image_subset_iff.mp hsub)
  · intro hpre
    exact ⟨f ⁻¹' V, hpre, Set.image_preimage_subset f V⟩

/-- Uniqueness of `HasShiftedNhdsLimit` when the codomain `Y` is Hausdorff (`T2Space`), including
every $T_0$ topological vector space via `t2Space_of_tvs_t0Space`. -/
theorem HasShiftedNhdsLimit.unique {X Y : Type*} [AddGroup X] [TopologicalSpace X]
    [ContinuousAdd X] [AddGroup Y] [TopologicalSpace Y] [ContinuousAdd Y] [T2Space Y]
    {f : X → Y} {c : X} {L₁ L₂ : Y}
    (h₁ : HasShiftedNhdsLimit f c L₁) (h₂ : HasShiftedNhdsLimit f c L₂) :
    L₁ = L₂ :=
  tendsto_nhds_unique ((hasShiftedNhdsLimit_iff_tendsto_nhds f c L₁).mp h₁)
    ((hasShiftedNhdsLimit_iff_tendsto_nhds f c L₂).mp h₂)

/-! ### Punctured origin-shift neighborhood limits and comparison with $\varepsilon$-$\delta$ -/

/-- Punctured origin-neighborhood limit predicate between pointed topological spaces: for every
neighborhood $V$ of $0 \in Y$, there exists a neighborhood $U$ of $0 \in X$ with
$f(U \setminus \{0\}) \subseteq V$. -/
def HasPuncturedOriginNhdsLimit {X Y : Type*} [Zero X] [Zero Y] [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), f '' (U \ {0}) ⊆ V

/-- Unfolding characterization of `HasPuncturedOriginNhdsLimit`. -/
theorem hasPuncturedOriginNhdsLimit_def {X Y : Type*} [Zero X] [Zero Y] [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) :
    HasPuncturedOriginNhdsLimit f ↔ ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), f '' (U \ {0}) ⊆ V :=
  Iff.rfl

/-- Equivalence between `HasPuncturedOriginNhdsLimit f` and
`Filter.Tendsto f (𝓝[≠] 0) (𝓝 0)`. -/
theorem hasPuncturedOriginNhdsLimit_iff_tendsto {X Y : Type*} [Zero X] [Zero Y]
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    HasPuncturedOriginNhdsLimit f ↔ Filter.Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  rw [hasPuncturedOriginNhdsLimit_def, Filter.tendsto_def]
  refine forall₂_congr fun V _ ↦ ?_
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  rw [Set.image_subset_iff, Set.sdiff_eq]

/-- Punctured origin-shifted neighborhood limit predicate
$\lim_{t \to 0,\, t \neq 0} (f(c + t) - L) = 0$. -/
def HasPuncturedShiftedNhdsLimit {X Y : Type*} [AddGroup X] [AddGroup Y] [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (c : X) (L : Y) : Prop :=
  HasPuncturedOriginNhdsLimit (fun t ↦ f (c + t) - L)

/-- Unfolding characterization of `HasPuncturedShiftedNhdsLimit`. -/
theorem hasPuncturedShiftedNhdsLimit_def {X Y : Type*} [AddGroup X] [AddGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (c : X) (L : Y) :
    HasPuncturedShiftedNhdsLimit f c L ↔
      HasPuncturedOriginNhdsLimit (fun t ↦ f (c + t) - L) :=
  Iff.rfl

/-- Punctured translation equivalence: when addition is continuous on `X` and `Y`,
`HasPuncturedShiftedNhdsLimit f c L` holds if and only if for every neighborhood $V$ of $L$ there
exists a neighborhood $U$ of $c$ with $f(U \setminus \{c\}) \subseteq V$. -/
theorem hasPuncturedShiftedNhdsLimit_iff_nhds {X Y : Type*} [AddGroup X] [TopologicalSpace X]
    [ContinuousAdd X] [AddGroup Y] [TopologicalSpace Y] [ContinuousAdd Y]
    (f : X → Y) (c : X) (L : Y) :
    HasPuncturedShiftedNhdsLimit f c L ↔ ∀ V ∈ 𝓝 L, ∃ U ∈ 𝓝 c, f '' (U \ {c}) ⊆ V := by
  rw [hasPuncturedShiftedNhdsLimit_def, hasPuncturedOriginNhdsLimit_def]
  constructor
  · intro hf V hV
    have hV₀ : (fun z : Y ↦ z + L) ⁻¹' V ∈ 𝓝 (0 : Y) := by
      refine (continuous_add_const L).continuousAt.preimage_mem_nhds ?_
      simpa only [zero_add] using hV
    obtain ⟨U₀, hU₀, hsub⟩ := hf ((fun z : Y ↦ z + L) ⁻¹' V) hV₀
    have hU : (fun x : X ↦ -c + x) ⁻¹' U₀ ∈ 𝓝 c := by
      refine (continuous_const_add (-c)).continuousAt.preimage_mem_nhds ?_
      simpa only [neg_add_cancel] using hU₀
    refine ⟨(fun x : X ↦ -c + x) ⁻¹' U₀, hU, ?_⟩
    rintro _ ⟨x, ⟨hxU, hxc⟩, rfl⟩
    have hx0 : -c + x ≠ 0 := by
      intro h0
      have hxeq : x = c := by
        rw [← add_neg_cancel_left c x, h0, add_zero]
      exact hxc (Set.mem_singleton_iff.mpr hxeq)
    have hmem : f (c + (-c + x)) - L ∈ (fun z : Y ↦ z + L) ⁻¹' V :=
      hsub ⟨-c + x, ⟨hxU, hx0⟩, rfl⟩
    rw [Set.mem_preimage, add_neg_cancel_left, sub_add_cancel] at hmem
    exact hmem
  · intro h V₀ hV₀
    have hV : (fun y : Y ↦ y - L) ⁻¹' V₀ ∈ 𝓝 L := by
      have hcont : Continuous (fun y : Y ↦ y - L) := by
        simpa only [sub_eq_add_neg] using continuous_add_const (-L)
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa only [sub_self] using hV₀
    obtain ⟨U, hU, hsub⟩ := h ((fun y : Y ↦ y - L) ⁻¹' V₀) hV
    have hU₀ : (fun t : X ↦ c + t) ⁻¹' U ∈ 𝓝 (0 : X) := by
      refine (continuous_const_add c).continuousAt.preimage_mem_nhds ?_
      simpa only [add_zero] using hU
    refine ⟨(fun t : X ↦ c + t) ⁻¹' U, hU₀, ?_⟩
    rintro _ ⟨t, ⟨htU, ht0⟩, rfl⟩
    have hct : c + t ≠ c := by
      intro hEq
      have ht_eq : t = 0 := add_left_cancel (a := c) (by rw [hEq, add_zero])
      exact ht0 (Set.mem_singleton_iff.mpr ht_eq)
    exact hsub ⟨c + t, ⟨htU, hct⟩, rfl⟩

/-- Equivalence between `HasPuncturedShiftedNhdsLimit f c L` and
`Filter.Tendsto f (𝓝[≠] c) (𝓝 L)`. -/
theorem hasPuncturedShiftedNhdsLimit_iff_tendsto_nhdsWithin {X Y : Type*} [AddGroup X]
    [TopologicalSpace X] [ContinuousAdd X] [AddGroup Y] [TopologicalSpace Y] [ContinuousAdd Y]
    (f : X → Y) (c : X) (L : Y) :
    HasPuncturedShiftedNhdsLimit f c L ↔ Filter.Tendsto f (𝓝[≠] c) (𝓝 L) := by
  rw [hasPuncturedShiftedNhdsLimit_iff_nhds, Filter.tendsto_def]
  refine forall₂_congr fun V _ ↦ ?_
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  rw [Set.image_subset_iff, Set.sdiff_eq]

/-- On $\mathbb{R}$, the punctured neighborhood limit `HasPuncturedShiftedNhdsLimit f c L` agrees
with the classical $\varepsilon$-$\delta$ limit `HasEpsDeltaLimit (Set.univ.domRestrict f) c L`. -/
theorem hasPuncturedShiftedNhdsLimit_iff_hasEpsDeltaLimit (f : ℝ → ℝ) (c L : ℝ) :
    HasPuncturedShiftedNhdsLimit f c L ↔ HasEpsDeltaLimit (Set.univ.domRestrict f) c L := by
  rw [hasPuncturedShiftedNhdsLimit_iff_tendsto_nhdsWithin, hasEpsDeltaLimit_univ_iff_tendsto]

/-- When the codomain `Y` is $T_1$, the unpunctured neighborhood limit
`HasShiftedNhdsLimit f c L` holds if and only if $f$ is continuous at $c$ and $f(c) = L$. -/
theorem hasShiftedNhdsLimit_iff_continuousAt_and_eq {X Y : Type*} [AddGroup X]
    [TopologicalSpace X] [ContinuousAdd X] [AddGroup Y] [TopologicalSpace Y] [ContinuousAdd Y]
    [T1Space Y] (f : X → Y) (c : X) (L : Y) :
    HasShiftedNhdsLimit f c L ↔ ContinuousAt f c ∧ f c = L := by
  rw [hasShiftedNhdsLimit_iff_nhds]
  constructor
  · intro h
    have hfc : f c = L := by
      by_contra hne
      have hopen : IsOpen ({f c}ᶜ : Set Y) := isOpen_compl_singleton
      have hmem : ({f c}ᶜ : Set Y) ∈ 𝓝 L :=
        hopen.mem_nhds (Set.mem_compl_singleton_iff.mpr (Ne.symm hne))
      obtain ⟨U, hU, hsub⟩ := h ({f c}ᶜ) hmem
      have hfc_mem : f c ∈ ({f c}ᶜ : Set Y) := hsub ⟨c, mem_of_mem_nhds hU, rfl⟩
      exact Set.mem_compl_singleton_iff.mp hfc_mem rfl
    refine ⟨?_, hfc⟩
    rw [ContinuousAt, hfc, Filter.tendsto_def]
    intro V hV
    obtain ⟨U, hU, hsub⟩ := h V hV
    exact Filter.mem_of_superset hU (Set.image_subset_iff.mp hsub)
  · rintro ⟨hcont, rfl⟩ V hV
    exact ⟨f ⁻¹' V, hcont.preimage_mem_nhds hV, Set.image_preimage_subset f V⟩

/-- On $\mathbb{R}$, the unpunctured neighborhood limit `HasShiftedNhdsLimit f c L` is equivalent to
the conjunction of the punctured $\varepsilon$-$\delta$ limit and the point-value condition
$f(c) = L$. -/
theorem hasShiftedNhdsLimit_real_iff (f : ℝ → ℝ) (c L : ℝ) :
    HasShiftedNhdsLimit f c L ↔
      HasEpsDeltaLimit (Set.univ.domRestrict f) c L ∧ f c = L := by
  rw [hasShiftedNhdsLimit_iff_continuousAt_and_eq, Metric.continuousAt_iff, hasEpsDeltaLimit_def]
  constructor
  · rintro ⟨hcont, rfl⟩
    refine ⟨fun ε hε ↦ ?_, rfl⟩
    obtain ⟨δ, hδ, h⟩ := hcont ε hε
    refine ⟨δ, hδ, fun x ⟨_, hlt⟩ ↦ ?_⟩
    rw [Set.domRestrict_apply]
    have hdist : dist (x : ℝ) c < δ := by rwa [Real.dist_eq]
    have hres := h hdist
    rwa [Real.dist_eq] at hres
  · rintro ⟨heps, rfl⟩
    refine ⟨fun ε hε ↦ ?_, rfl⟩
    obtain ⟨δ, hδ, h⟩ := heps ε hε
    refine ⟨δ, hδ, fun {x} hdist ↦ ?_⟩
    rcases eq_or_ne x c with rfl | hne
    · simpa using hε
    · rw [Real.dist_eq] at hdist ⊢
      exact h ⟨x, trivial⟩ ⟨abs_sub_pos.mpr hne, hdist⟩

/-- Removable-discontinuity witness at $0$: the indicator function
$x \mapsto \begin{cases} 1 & x = 0 \\ 0 & x \neq 0 \end{cases}$ has punctured neighborhood (and
$\varepsilon$-$\delta$) limit $0$ at $0$. -/
theorem hasPuncturedShiftedNhdsLimit_removable_ite :
    HasPuncturedShiftedNhdsLimit (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) 0 0 := by
  rw [hasPuncturedShiftedNhdsLimit_iff_hasEpsDeltaLimit, hasEpsDeltaLimit_def]
  intro ε hε
  refine ⟨1, zero_lt_one, fun x ⟨hne, _⟩ ↦ ?_⟩
  have hx0 : (x : ℝ) ≠ 0 := abs_pos.mp (by simpa only [sub_zero] using hne)
  simp [hx0, hε]

/-- Removable-discontinuity witness at $0$: the indicator function
$x \mapsto \begin{cases} 1 & x = 0 \\ 0 & x \neq 0 \end{cases}$ admits no unpunctured
`HasShiftedNhdsLimit` at $0$ for any candidate limit $L \in \mathbb{R}$. -/
theorem not_hasShiftedNhdsLimit_removable_ite (L : ℝ) :
    ¬ HasShiftedNhdsLimit (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) 0 L := by
  rw [hasShiftedNhdsLimit_real_iff]
  rintro ⟨heps, hval⟩
  simp only [↓reduceIte] at hval
  subst hval
  rw [hasEpsDeltaLimit_def] at heps
  obtain ⟨δ, hδ, h⟩ := heps (1 / 2) (by norm_num)
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hne : 0 < |δ / 2 - 0| := by
    rw [sub_zero, abs_of_pos hhalf_pos]
    exact hhalf_pos
  have hlt : |δ / 2 - 0| < δ := by
    rw [sub_zero, abs_of_pos hhalf_pos]
    exact half_lt_self hδ
  have hres := h ⟨δ / 2, trivial⟩ ⟨hne, hlt⟩
  simp only [Set.domRestrict_apply, hhalf_pos.ne', ↓reduceIte, zero_sub, abs_neg, abs_one] at hres
  linarith

end Papers.arxiv_2403_09641
