module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krame Kadurha, "Topological
   Foundations of Reinforcement Learning", arXiv:2410.03706 (v1),
   https://arxiv.org/abs/2410.03706. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Complete Metric Spaces, Normed Spaces, and Banach Spaces

This module formalizes Chapter 2, Section 2.1 ("Complete metric spaces") of David Krame Kadurha,
*Topological Foundations of Reinforcement Learning*, `arXiv:2410.03706v1`, on canonical `Mathlib`
metric, normed, and function-space carriers.

## Main declarations

* `IsMetricFn`, `isMetricFn_dist`, `IsMetricFn.toMetricSpace`: metric axioms and two-way bridge
  with `MetricSpace`.
* `piLp_real_dist_eq_sum`, `piLp_ofReal_dist_eq_sum`, `minkowski_sum_rpow_le`,
  `piLp_one_dist_eq_manhattan`, `euclideanSpace_dist_eq`, `piLp_infty_dist_eq_max`,
  `pi_dist_eq_max`, `tendsto_lp_dist_infty`: $\ell_p$ metrics on $\mathbb{R}^n$, Minkowski's
  inequality, specializations at $p = 1, 2, \infty$, and convergence $d_p \to d_\infty$.
* `BoundedRealFn`, `memℓp_infty_real_iff`, `boundedRealFn_dist_eq_iSup`,
  `isLUB_boundedRealFn_dist`, `boundedRealFn_dist_le_iff`: bounded real-valued functions
  `lp (fun _ : S ↦ ℝ) ⊤` and the supremum (uniform) metric.
* `IsConvergentSeq`, `tendsto_atTop_iff_strict`, `tendsto_atTop_iff_pos_nat`, `seq_limit_unique`:
  $\varepsilon$-$N_0$ convergence and uniqueness of limits via Hausdorffness.
* `cauchySeq_iff_lt_min`, `cauchySeq_of_isConvergentSeq`, `completeSpace_iff_cauchySeq_tendsto`,
  `exists_cauchySeq_not_convergent_Ioo`, `not_completeSpace_Ioo`: Cauchy sequences, completeness,
  and an explicit non-completeness witness on $(0, 1) \subset \mathbb{R}$.
* `IsUniformlyCauchy`, `IsNormFn`, `boundedRealFn_cauchySeq_iff_isUniformlyCauchy`,
  `pointwiseLimit`, `uniformlyCauchy_bounded_converges_in_lp`,
  `boundedRealFn_complete_via_uniformlyCauchy`: uniformly Cauchy sequences, normed spaces, and the
  Banach-space completeness proof for $B(X)$.
* `IsMetricCompletion`, `isMetricCompletion_uniformSpaceCompletion`, `exists_isMetricCompletion`:
  metric completions via `UniformSpace.Completion`.

## Source correspondence

Compiled numbering follows `main.tex` (`introduction.tex` is
Chapter 1; `chapter1.tex` compiles as Chapter 2, Section 2.1 with `[subsection]` numbering):

* Definition 2.1.1 (`chapter1.tex:14–23`): `IsMetricFn`, `isMetricFn_def`, `isMetricFn_iff`,
  `isMetricFn_dist`, `IsMetricFn.toMetricSpace`, `IsMetricFn.toMetricSpace_dist`.
* Example 2.1.2(1) (`chapter1.tex:27–36`): `piLp_real_dist_eq_sum`,
  `piLp_ofReal_dist_eq_sum`, `minkowski_sum_rpow_le`, `piLp_one_dist_eq_manhattan`,
  `euclideanSpace_dist_eq`, `isometry_ofLp_infty_real`, `pi_dist_eq_max`, `piLp_infty_dist_eq_max`,
  `tendsto_lp_dist_infty`.
* Example 2.1.2(2) (`chapter1.tex:37–42`): `BoundedRealFn`,
  `memℓp_infty_real_iff`, `bddAbove_range_abs_sub`, `boundedRealFn_dist_eq_iSup`,
  `isLUB_boundedRealFn_dist`, `boundedRealFn_dist_le_iff`.
* Definitions 2.1.3–2.1.4 & Proposition 2.1.5 (`chapter1.tex:46–60`): `IsConvergentSeq`,
  `isConvergentSeq_def`, `isConvergentSeq_iff`, `tendsto_atTop_iff_strict`,
  `tendsto_atTop_iff_pos_nat`, `metricSpace_t2Space`, `seq_limit_unique`.
* Definitions 2.1.6–2.1.7 & Example 2.1.8 (`chapter1.tex:63–78, 136`): `cauchySeq_iff_lt_min`,
  `cauchySeq_of_isConvergentSeq`, `completeSpace_iff_cauchySeq_tendsto`,
  `exists_cauchySeq_not_convergent_Ioo`, `not_completeSpace_Ioo`, `real_completeSpace`,
  `pi_real_completeSpace`, `euclideanSpace_completeSpace`, `piLp_real_completeSpace`.
* Definitions 2.1.9–2.1.10, Remark 2.1.11, Example 2.1.12, Definition 2.1.13
  & Example 2.1.14 (`chapter1.tex:80–135`): `IsUniformlyCauchy`,
  `isUniformlyCauchy_def`, `isUniformlyCauchy_iff`, `isUniformlyCauchy_iff_uniformCauchySeqOn`,
  `IsNormFn`, `isNormFn_def`, `isNormFn_iff`, `IsNormFn.map_zero`, `IsNormFn.nonneg`,
  `IsNormFn.map_neg`, `isNormFn_norm`, `IsNormFn.isMetricFn_sub`, `normed_dist_eq_sub`,
  `boundedRealFn_norm_eq_iSup`, `boundedRealFn_cauchySeq_iff_isUniformlyCauchy`, `pointwiseLimit`,
  `pointwiseLimit_def`, `IsUniformlyCauchy.cauchySeq_eval`,
  `IsUniformlyCauchy.tendsto_pointwiseLimit`, `IsUniformlyCauchy.tendstoUniformly_of_tendsto`,
  `memℓp_infty_of_isUniformlyCauchy`, `boundedRealFn_tendsto_iff_tendstoUniformly`,
  `uniformlyCauchy_bounded_converges_in_lp`, `boundedRealFn_completeSpace`,
  `boundedRealFn_complete_via_uniformlyCauchy`.
* Subsection 2.1.15, Definition 2.1.16 & Theorem 2.1.17 (`chapter1.tex:137–157`):
  `IsMetricCompletion`, `isMetricCompletion_def`, `isMetricCompletion_iff`,
  `seq_dense_iff_denseRange`, `isMetricCompletion_iff_denseRange`,
  `IsMetricCompletion.cauchySeq_converges`, `isMetricCompletion_uniformSpaceCompletion`,
  `exists_isMetricCompletion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_03706

open Filter Set
open scoped ENNReal NNReal Topology Uniformity

universe u

/-! ### Metric axioms and `MetricSpace` bridge -/

section MetricAxioms

/-- Predicate stating that `d : M → M → ℝ` satisfies the four metric axioms: non-negativity,
vanishing on the diagonal, identity of indiscernibles, symmetry, and the triangle inequality. -/
def IsMetricFn {M : Type*} (d : M → M → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ d x z + d z y

theorem isMetricFn_def {M : Type*} (d : M → M → ℝ) :
    IsMetricFn d = ((∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y) ∧
      (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ d x z + d z y) :=
  (rfl)

@[simp, grind =]
theorem isMetricFn_iff {M : Type*} {d : M → M → ℝ} :
    IsMetricFn d ↔ (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y) ∧
      (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ d x z + d z y :=
  Iff.rfl

/-- The distance function `dist` of any `MetricSpace` satisfies `IsMetricFn`. -/
theorem isMetricFn_dist (M : Type*) [MetricSpace M] : IsMetricFn (dist : M → M → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, dist_self, fun _ _ ↦ eq_of_dist_eq_zero, dist_comm,
    fun x y z ↦ dist_triangle x z y⟩

/-- Canonical `MetricSpace` structure constructed from any `d : M → M → ℝ` satisfying
`IsMetricFn`. -/
@[instance_reducible]
noncomputable def IsMetricFn.toMetricSpace {M : Type*} {d : M → M → ℝ} (hd : IsMetricFn d) :
    MetricSpace M where
  dist := d
  dist_self := hd.2.1
  dist_comm := hd.2.2.2.1
  dist_triangle x z y := hd.2.2.2.2 x y z
  edist x y := ENNReal.ofReal (d x y)
  edist_dist _ _ := rfl
  toUniformSpace := .ofDist d hd.2.1 hd.2.2.2.1 (fun x z y ↦ hd.2.2.2.2 x y z)
  uniformity_dist := rfl
  toBornology := .ofDist d hd.2.2.2.1 (fun x z y ↦ hd.2.2.2.2 x y z)
  cobounded_sets := rfl
  eq_of_dist_eq_zero h := hd.2.2.1 _ _ h

/-- Distance evaluation for `IsMetricFn.toMetricSpace`. -/
theorem IsMetricFn.toMetricSpace_dist {M : Type*} {d : M → M → ℝ} (hd : IsMetricFn d)
    (x y : M) : @dist M hd.toMetricSpace.toDist x y = d x y :=
  (rfl)

end MetricAxioms

/-! ### Examples of metric spaces: $\ell_p$ metrics on $\mathbb{R}^n$ and bounded functions -/

section ExamplesMetricSpaces

/-- Explicit $\ell_p$ distance formula on $\mathbb{R}^n$ (`PiLp p (fun _ : Fin n ↦ ℝ)`) for
$1 \le p < \infty$. -/
theorem piLp_real_dist_eq_sum {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (x y : PiLp p (fun _ : Fin n ↦ ℝ)) :
    dist x y = (∑ i : Fin n, |x i - y i| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  simp_rw [PiLp.dist_eq_sum hp_pos, Real.dist_eq]

/-- Explicit $\ell_p$ distance formula on `PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)` for a real
exponent `1 ≤ p`. -/
theorem piLp_ofReal_dist_eq_sum {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (x y : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) :
    dist x y = (∑ i : Fin n, |x i - y i| ^ p) ^ (1 / p) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [piLp_real_dist_eq_sum ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (zero_le_one.trans hp)]

/-- Minkowski's inequality for finite real tuples and real exponent `1 ≤ p`:
$\left(\sum_{i} |a_i + b_i|^p\right)^{1/p} \le \left(\sum_{i} |a_i|^p\right)^{1/p} +
\left(\sum_{i} |b_i|^p\right)^{1/p}$. -/
theorem minkowski_sum_rpow_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (a b : Fin n → ℝ) :
    (∑ i : Fin n, |a i + b i| ^ p) ^ (1 / p) ≤
      (∑ i : Fin n, |a i| ^ p) ^ (1 / p) + (∑ i : Fin n, |b i| ^ p) ^ (1 / p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let x : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) := WithLp.toLp (ENNReal.ofReal p) a
  let y : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) := WithLp.toLp (ENNReal.ofReal p) (-b)
  simpa [x, y, piLp_ofReal_dist_eq_sum hp, sub_neg_eq_add] using dist_triangle x 0 y

/-- Specialization of the $\ell_p$ distance on $\mathbb{R}^n$ at $p = 1$ (Manhattan distance). -/
theorem piLp_one_dist_eq_manhattan {n : ℕ} (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    dist x y = ∑ i : Fin n, |x i - y i| := by
  simp_rw [PiLp.dist_eq_of_L1, Real.dist_eq]

/-- Specialization of the $\ell_p$ distance on $\mathbb{R}^n$ at $p = 2$ (Euclidean distance on
`EuclideanSpace ℝ (Fin n)`). -/
theorem euclideanSpace_dist_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y = √(∑ i : Fin n, |x i - y i| ^ 2) := by
  simp_rw [EuclideanSpace.dist_eq, Real.dist_eq]

/-- Canonical isometry between `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` and `Fin n → ℝ` with the supremum
metric. -/
theorem isometry_ofLp_infty_real (n : ℕ) : Isometry (@WithLp.ofLp ⊤ (Fin n → ℝ)) :=
  PiLp.isometry_ofLp_infty (fun _ : Fin n ↦ ℝ)

/-- Maximum formula for the standard infinity metric on `Fin n → ℝ` for positive dimension `n`. -/
theorem pi_dist_eq_max {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    dist x y = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - y i|) := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i - y i|)
  have hM : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - y i|) := by
    rw [hi₀]; exact abs_nonneg _
  refine le_antisymm ?_ ?_
  · refine (dist_pi_le_iff hM).mpr fun i ↦ ?_
    rw [Real.dist_eq]
    exact Finset.le_sup' (fun j ↦ |x j - y j|) (Finset.mem_univ i)
  · rw [hi₀, ← Real.dist_eq]
    exact dist_le_pi_dist x y i₀

/-- Specialization of the $\ell_p$ distance on $\mathbb{R}^n$ at $p = \infty$ (`PiLp ⊤`) for
positive dimension `n`: $d_\infty(x, y) = \max_{1 \le i \le n} |x_i - y_i|$. -/
theorem piLp_infty_dist_eq_max {n : ℕ} [NeZero n] (x y : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    dist x y = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - y i|) := by
  rw [← (isometry_ofLp_infty_real n).dist_eq, pi_dist_eq_max]

/-- Convergence of the $\ell_p$ distance to the infinity distance $\max_{i} |x_i - y_i|$ on
$\mathbb{R}^n$ (`[NeZero n]`) as $p \to \infty$. -/
theorem tendsto_lp_dist_infty {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    Tendsto (fun p : ℝ ↦ (∑ i : Fin n, |x i - y i| ^ p) ^ (1 / p)) atTop
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - y i|))) := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i - y i|)
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - y i|)
  have hi₀M : M = |x i₀ - y i₀| := hi₀
  have hM_nonneg : 0 ≤ M := by rw [hi₀M]; exact abs_nonneg _
  have hlow : ∀ᶠ p : ℝ in atTop, M ≤ (∑ i : Fin n, |x i - y i| ^ p) ^ (1 / p) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    calc
      M = (|x i₀ - y i₀| ^ p) ^ (1 / p) := by
        rw [← hi₀M, ← Real.rpow_mul hM_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (∑ i : Fin n, |x i - y i| ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) ?_ (by positivity)
        exact Finset.single_le_sum (f := fun i : Fin n ↦ |x i - y i| ^ p)
          (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀)
  have hhigh : ∀ᶠ p : ℝ in atTop,
      (∑ i : Fin n, |x i - y i| ^ p) ^ (1 / p) ≤ (n : ℝ) ^ (1 / p) * M := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    calc
      (∑ i : Fin n, |x i - y i| ^ p) ^ (1 / p) ≤ (∑ _i : Fin n, M ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_ (by positivity)
        exact Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _)
          (Finset.le_sup' (fun j ↦ |x j - y j|) (Finset.mem_univ i)) hp_pos.le
      _ = ((n : ℝ) * M ^ p) ^ (1 / p) := by simp
      _ = (n : ℝ) ^ (1 / p) * M := by
        rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hM_nonneg p),
          ← Real.rpow_mul hM_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have htend_inv : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have htend_upper : Tendsto (fun p : ℝ ↦ (n : ℝ) ^ (1 / p) * M) atTop (𝓝 M) := by
    simpa [Real.rpow_zero] using (tendsto_const_nhds.rpow htend_inv (Or.inl hn_pos.ne')).mul_const M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper hlow hhigh

/-- Canonical space of bounded real-valued functions on `S`, modeled by `lp (fun _ : S ↦ ℝ) ⊤`. -/
abbrev BoundedRealFn (S : Type*) : Type _ :=
  lp (fun _ : S ↦ ℝ) ⊤

/-- A function `f : S → ℝ` belongs to `lp (fun _ : S ↦ ℝ) ⊤` if and only if it is uniformly
bounded in absolute value on `S`. -/
theorem memℓp_infty_real_iff {S : Type*} {f : S → ℝ} :
    Memℓp f ⊤ ↔ ∃ C : ℝ, ∀ x : S, |f x| ≤ C := by
  rw [memℓp_infty_iff]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun x ↦ by simpa [Real.norm_eq_abs] using hC ⟨x, rfl⟩⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [Real.norm_eq_abs] using hC x

/-- Pointwise differences `|f x - g x|` of bounded real-valued functions are bounded above. -/
theorem bddAbove_range_abs_sub {S : Type*} (f g : BoundedRealFn S) :
    BddAbove (Set.range fun x : S ↦ |f x - g x|) := by
  simpa [Real.norm_eq_abs] using (lp.memℓp (f - g)).bddAbove

/-- Supremum (uniform) metric formula on `BoundedRealFn S`:
$d(f, g) = \sup_{x \in S} |f(x) - g(x)|$. -/
theorem boundedRealFn_dist_eq_iSup {S : Type*} (f g : BoundedRealFn S) :
    dist f g = ⨆ x : S, |f x - g x| := by
  simp_rw [dist_eq_norm, lp.norm_eq_ciSup, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

/-- On a nonempty domain `S`, `dist f g` is the genuine least upper bound of
`{|f x - g x| : x ∈ S}` in `ℝ`. -/
theorem isLUB_boundedRealFn_dist {S : Type*} [Nonempty S] (f g : BoundedRealFn S) :
    IsLUB (Set.range fun x : S ↦ |f x - g x|) (dist f g) := by
  rw [boundedRealFn_dist_eq_iSup]
  exact isLUB_ciSup (bddAbove_range_abs_sub f g)

/-- On a nonempty domain `S`, `dist f g ≤ C` holds if and only if `|f x - g x| ≤ C` for every
`x : S` (without an auxiliary `0 ≤ C` side condition). -/
theorem boundedRealFn_dist_le_iff {S : Type*} [Nonempty S] (f g : BoundedRealFn S) (C : ℝ) :
    dist f g ≤ C ↔ ∀ x : S, |f x - g x| ≤ C := by
  constructor
  · exact fun hC x ↦ ((isLUB_boundedRealFn_dist f g).1 ⟨x, rfl⟩).trans hC
  · intro hC
    refine (isLUB_boundedRealFn_dist f g).2 ?_
    rintro _ ⟨x, rfl⟩
    exact hC x

end ExamplesMetricSpaces

/-! ### Sequential convergence and uniqueness of limits -/

section SequentialConvergence

/-- Predicate stating that a sequence `u : ℕ → X` converges to some limit in `X`. -/
def IsConvergentSeq {X : Type*} [TopologicalSpace X] (u : ℕ → X) : Prop :=
  ∃ xStar : X, Tendsto u atTop (𝓝 xStar)

theorem isConvergentSeq_def {X : Type*} [TopologicalSpace X] (u : ℕ → X) :
    IsConvergentSeq u = ∃ xStar : X, Tendsto u atTop (𝓝 xStar) :=
  (rfl)

@[simp, grind =]
theorem isConvergentSeq_iff {X : Type*} [TopologicalSpace X] {u : ℕ → X} :
    IsConvergentSeq u ↔ ∃ xStar : X, Tendsto u atTop (𝓝 xStar) :=
  Iff.rfl

/-- Strict-index $\varepsilon$-$N_0$ characterization of sequential convergence in a pseudometric
space: `u` converges to `xStar` iff for every `ε > 0` there exists `N₀ : ℕ` with
`dist (u n) xStar < ε` for all `n > N₀`. -/
theorem tendsto_atTop_iff_strict {X : Type*} [PseudoMetricSpace X] {u : ℕ → X} {xStar : X} :
    Tendsto u atTop (𝓝 xStar) ↔ ∀ ε > 0, ∃ N₀ : ℕ, ∀ n > N₀, dist (u n) xStar < ε := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦ hN n hn.le⟩
  · obtain ⟨N₀, hN₀⟩ := h ε hε
    exact ⟨N₀ + 1, fun n hn ↦ hN₀ n (Nat.lt_of_succ_le hn)⟩

/-- Positive-threshold $\varepsilon$-$N_0$ characterization of sequential convergence in a
pseudometric space: `u` converges to `xStar` iff for every `ε > 0` there exists `N₀ > 0` such that
`dist (u n) xStar < ε` whenever `n > N₀`. -/
theorem tendsto_atTop_iff_pos_nat {X : Type*} [PseudoMetricSpace X] {u : ℕ → X} {xStar : X} :
    Tendsto u atTop (𝓝 xStar) ↔ ∀ ε > 0, ∃ N₀ > 0, ∀ n > N₀, dist (u n) xStar < ε := by
  rw [tendsto_atTop_iff_strict]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N₀, hN₀⟩ := h ε hε
    exact ⟨N₀ + 1, Nat.succ_pos N₀, fun n hn ↦ hN₀ n (Nat.lt_of_succ_lt hn)⟩
  · obtain ⟨N₀, _, hN₀⟩ := h ε hε
    exact ⟨N₀, hN₀⟩

/-- Every metric space is a Hausdorff ($T_2$) topological space. -/
theorem metricSpace_t2Space (X : Type*) [MetricSpace X] : T2Space X :=
  inferInstance

/-- Uniqueness of the limit of a convergent sequence in a metric space, deduced via the Hausdorff
($T_2$) property of metric spaces. -/
theorem seq_limit_unique {X : Type*} [MetricSpace X] {u : ℕ → X} {x₁ x₂ : X}
    (h₁ : Tendsto u atTop (𝓝 x₁)) (h₂ : Tendsto u atTop (𝓝 x₂)) : x₁ = x₂ :=
  let _ : T2Space X := metricSpace_t2Space X
  tendsto_nhds_unique h₁ h₂

end SequentialConvergence

/-! ### Cauchy sequences and complete metric spaces -/

section CauchyAndCompleteness

/-- $\varepsilon$-$N_0$ characterization of Cauchy sequences in a pseudometric space via
$\min\{m, n\} > N_0$. -/
theorem cauchySeq_iff_lt_min {X : Type*} [PseudoMetricSpace X] (u : ℕ → X) :
    CauchySeq u ↔ ∀ ε > 0, ∃ N₀ : ℕ, ∀ m n : ℕ, N₀ < min m n → dist (u m) (u n) < ε := by
  rw [Metric.cauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m n hmn ↦ hN m (lt_min_iff.mp hmn).1.le n (lt_min_iff.mp hmn).2.le⟩
  · obtain ⟨N₀, hN₀⟩ := h ε hε
    exact ⟨N₀ + 1, fun m hm n hn ↦
      hN₀ m n (lt_min_iff.mpr ⟨Nat.lt_of_succ_le hm, Nat.lt_of_succ_le hn⟩)⟩

/-- Every convergent sequence in a metric space is a Cauchy sequence. -/
theorem cauchySeq_of_isConvergentSeq {X : Type*} [MetricSpace X] {u : ℕ → X}
    (hu : IsConvergentSeq u) : CauchySeq u :=
  let ⟨_, hx⟩ := hu
  hx.cauchySeq

/-- Sequential characterization of completeness in a metric space: `X` is complete if and only if
every Cauchy sequence in `X` converges in `X`. -/
theorem completeSpace_iff_cauchySeq_tendsto (X : Type*) [MetricSpace X] :
    CompleteSpace X ↔ ∀ u : ℕ → X, CauchySeq u → ∃ xStar : X, Tendsto u atTop (𝓝 xStar) :=
  ⟨fun _ _ hu ↦ cauchySeq_tendsto_of_complete hu, Metric.complete_of_cauchySeq_tendsto⟩

/-- Explicit witness on the incomplete metric space $(0, 1) \subset \mathbb{R}$: the sequence
$u_n = 1 / (n + 2)$ is Cauchy in `Set.Ioo (0 : ℝ) 1` yet has no limit in `Set.Ioo (0 : ℝ) 1`. -/
theorem exists_cauchySeq_not_convergent_Ioo :
    ∃ u : ℕ → Set.Ioo (0 : ℝ) 1, CauchySeq u ∧ ¬IsConvergentSeq u := by
  let u : ℕ → Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr hn⟩⟩
  have hlim_real : Tendsto (fun n : ℕ ↦ (u n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim_real.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  refine ⟨u, hcauchy, fun ⟨xStar, hx⟩ ↦ ?_⟩
  have hx_real : Tendsto (fun n : ℕ ↦ (u n : ℝ)) atTop (𝓝 (xStar : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hx
  exact xStar.2.1.ne' (seq_limit_unique hx_real hlim_real)

/-- The open unit interval `Set.Ioo (0 : ℝ) 1` is not a complete metric space. -/
theorem not_completeSpace_Ioo : ¬CompleteSpace (Set.Ioo (0 : ℝ) 1) := by
  rw [completeSpace_iff_cauchySeq_tendsto]
  push Not
  obtain ⟨u, hu, hnot⟩ := exists_cauchySeq_not_convergent_Ioo
  exact ⟨u, hu, fun xStar hx ↦ hnot ⟨xStar, hx⟩⟩

/-- Completeness of $\mathbb{R}$ under its standard absolute-value metric. -/
theorem real_completeSpace : CompleteSpace ℝ := inferInstance

/-- Completeness of $\mathbb{R}^n$ (`Fin n → ℝ`) under its standard product/infinity metric. -/
theorem pi_real_completeSpace (n : ℕ) : CompleteSpace (Fin n → ℝ) := inferInstance

/-- Completeness of Euclidean space $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem euclideanSpace_completeSpace (n : ℕ) : CompleteSpace (EuclideanSpace ℝ (Fin n)) :=
  inferInstance

/-- Completeness of `PiLp p (fun _ : Fin n ↦ ℝ)` for any exponent `p : ℝ≥0∞` (in particular for
the $\ell_p$ metric when `1 ≤ p`). -/
theorem piLp_real_completeSpace (n : ℕ) (p : ℝ≥0∞) :
    CompleteSpace (PiLp p (fun _ : Fin n ↦ ℝ)) :=
  inferInstance

end CauchyAndCompleteness

/-! ### Uniformly Cauchy sequences, normed spaces, and the Banach space $B(X)$ -/

section UniformlyCauchyAndBanach

/-- Predicate stating that a sequence of real-valued functions `f : ℕ → X → ℝ` is uniformly Cauchy
on `X`. -/
def IsUniformlyCauchy {X : Type*} (f : ℕ → X → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : X, |f n x - f m x| < ε

theorem isUniformlyCauchy_def {X : Type*} (f : ℕ → X → ℝ) :
    IsUniformlyCauchy f = ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : X, |f n x - f m x| < ε :=
  (rfl)

@[simp, grind =]
theorem isUniformlyCauchy_iff {X : Type*} {f : ℕ → X → ℝ} :
    IsUniformlyCauchy f ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : X, |f n x - f m x| < ε :=
  Iff.rfl

/-- Equivalence between `IsUniformlyCauchy f` and Mathlib's `UniformCauchySeqOn f atTop Set.univ`.
-/
theorem isUniformlyCauchy_iff_uniformCauchySeqOn {X : Type*} (f : ℕ → X → ℝ) :
    IsUniformlyCauchy f ↔ UniformCauchySeqOn f atTop Set.univ := by
  rw [isUniformlyCauchy_iff, Metric.uniformCauchySeqOn_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m hm n hn x _ ↦ by simpa [Real.dist_eq, abs_sub_comm] using hN m hm n hn x⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m hm n hn x ↦ by simpa [Real.dist_eq] using hN n hn m hm x (Set.mem_univ x)⟩

/-- Predicate stating that `N : V → ℝ` satisfies the vector-space norm axioms over a normed field
`𝕜`: strict positivity away from zero, absolute homogeneity, and the triangle inequality. -/
def IsNormFn {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] (N : V → ℝ) : Prop :=
  (∀ x : V, x ≠ 0 → 0 < N x) ∧ (∀ (a : 𝕜) (x : V), N (a • x) = ‖a‖ * N x) ∧
    ∀ x y : V, N (x + y) ≤ N x + N y

theorem isNormFn_def {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] (N : V → ℝ) :
    IsNormFn (𝕜 := 𝕜) N = ((∀ x : V, x ≠ 0 → 0 < N x) ∧
      (∀ (a : 𝕜) (x : V), N (a • x) = ‖a‖ * N x) ∧ ∀ x y : V, N (x + y) ≤ N x + N y) :=
  (rfl)

@[simp, grind =]
theorem isNormFn_iff {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] {N : V → ℝ} :
    IsNormFn (𝕜 := 𝕜) N ↔ (∀ x : V, x ≠ 0 → 0 < N x) ∧
      (∀ (a : 𝕜) (x : V), N (a • x) = ‖a‖ * N x) ∧ ∀ x y : V, N (x + y) ≤ N x + N y :=
  Iff.rfl

/-- Any function satisfying `IsNormFn` vanishes at `0`. -/
theorem IsNormFn.map_zero {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {N : V → ℝ} (hN : IsNormFn (𝕜 := 𝕜) N) : N 0 = 0 := by
  simpa using hN.2.1 (0 : 𝕜) (0 : V)

/-- Any function satisfying `IsNormFn` is non-negative everywhere. -/
theorem IsNormFn.nonneg {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {N : V → ℝ} (hN : IsNormFn (𝕜 := 𝕜) N) (x : V) : 0 ≤ N x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact hN.map_zero.symm.le
  · exact (hN.1 x hx).le

/-- Any function satisfying `IsNormFn` is symmetric under negation. -/
theorem IsNormFn.map_neg {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {N : V → ℝ} (hN : IsNormFn (𝕜 := 𝕜) N) (x : V) : N (-x) = N x := by
  simpa [neg_one_smul] using hN.2.1 (-1 : 𝕜) x

/-- The norm on any `NormedSpace 𝕜 V` satisfies `IsNormFn`. -/
theorem isNormFn_norm (𝕜 V : Type*) [NormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] :
    IsNormFn (𝕜 := 𝕜) (norm : V → ℝ) :=
  ⟨fun _ hx ↦ norm_pos_iff.mpr hx, norm_smul, norm_add_le⟩

/-- Induced metric construction: if `N` is a norm on `V`, then `d(x, y) = N(x - y)` satisfies the
metric axioms `IsMetricFn`. -/
theorem IsNormFn.isMetricFn_sub {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {N : V → ℝ} (hN : IsNormFn (𝕜 := 𝕜) N) : IsMetricFn (fun x y : V ↦ N (x - y)) := by
  refine ⟨fun x y ↦ hN.nonneg (x - y), fun x ↦ by simp only [sub_self, hN.map_zero], ?_, ?_, ?_⟩
  · intro x y h0
    by_contra hxy
    exact (hN.1 (x - y) (sub_ne_zero.mpr hxy)).ne' h0
  · intro x y
    dsimp only
    rw [← neg_sub y x, hN.map_neg]
  · intro x y z
    simpa [sub_add_sub_cancel] using hN.2.2 (x - z) (z - y)

/-- In any normed additive commutative group, the metric is induced by the norm via
`dist x y = ‖x - y‖`. -/
theorem normed_dist_eq_sub {V : Type*} [NormedAddCommGroup V] (x y : V) : dist x y = ‖x - y‖ :=
  dist_eq_norm x y

/-- Supremum norm formula on `BoundedRealFn X`: `‖f‖ = ⨆ x : X, |f x|`. -/
theorem boundedRealFn_norm_eq_iSup {X : Type*} (f : BoundedRealFn X) : ‖f‖ = ⨆ x : X, |f x| := by
  simp_rw [lp.norm_eq_ciSup, Real.norm_eq_abs]

/-- In `BoundedRealFn X` under the supremum norm, a sequence `f` is Cauchy if and only if the
underlying sequence of functions `fun n x ↦ f n x` is uniformly Cauchy. -/
theorem boundedRealFn_cauchySeq_iff_isUniformlyCauchy {X : Type*} (f : ℕ → BoundedRealFn X) :
    CauchySeq f ↔ IsUniformlyCauchy (fun n x ↦ f n x) := by
  rw [Metric.cauchySeq_iff, isUniformlyCauchy_iff]
  refine ⟨fun hf ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m hm n hn x ↦ ?_⟩
    have hle : |f n x - f m x| ≤ dist (f n) (f m) := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (f n - f m) x
    exact hle.trans_lt (hN n hn m hm)
  · obtain ⟨N, hN⟩ := hf (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound : dist (f m) (f n) ≤ ε / 2 := by
      rw [dist_eq_norm]
      refine lp.norm_le_of_forall_le (half_pos hε).le fun x ↦ ?_
      simpa [Real.norm_eq_abs, abs_sub_comm] using (hN n hn m hm x).le
    exact hbound.trans_lt (half_lt_self hε)

/-- Pointwise limit function `x ↦ lim_{n → ∞} f n x` in `ℝ` of a sequence of functions
`f : ℕ → X → ℝ`. -/
noncomputable def pointwiseLimit {X : Type*} (f : ℕ → X → ℝ) (x : X) : ℝ :=
  limUnder atTop (fun n ↦ f n x)

theorem pointwiseLimit_def {X : Type*} (f : ℕ → X → ℝ) (x : X) :
    pointwiseLimit f x = limUnder atTop (fun n ↦ f n x) :=
  (rfl)

/-- Every uniformly Cauchy sequence of real-valued functions is pointwise Cauchy at each `x : X`. -/
theorem IsUniformlyCauchy.cauchySeq_eval {X : Type*} {f : ℕ → X → ℝ}
    (hf : IsUniformlyCauchy f) (x : X) : CauchySeq (fun n ↦ f n x) :=
  ((isUniformlyCauchy_iff_uniformCauchySeqOn f).mp hf).cauchySeq (Set.mem_univ x)

/-- By completeness of `ℝ`, every uniformly Cauchy sequence `f : ℕ → X → ℝ` converges pointwise at
each `x : X` to `pointwiseLimit f x`. -/
theorem IsUniformlyCauchy.tendsto_pointwiseLimit {X : Type*} {f : ℕ → X → ℝ}
    (hf : IsUniformlyCauchy f) (x : X) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (pointwiseLimit f x)) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hf.cauchySeq_eval x)
  rwa [pointwiseLimit_def, hy.limUnder_eq]

/-- If `f` is uniformly Cauchy and converges pointwise to `fLim`, then `f` converges uniformly to
`fLim` on `X`. -/
theorem IsUniformlyCauchy.tendstoUniformly_of_tendsto {X : Type*} {f : ℕ → X → ℝ} {fLim : X → ℝ}
    (hf : IsUniformlyCauchy f) (hlim : ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (fLim x))) :
    TendstoUniformly f fLim atTop := by
  rw [← tendstoUniformlyOn_univ]
  exact ((isUniformlyCauchy_iff_uniformCauchySeqOn f).mp hf).tendstoUniformlyOn_of_tendsto
    fun x _ ↦ hlim x

/-- If `f` is a uniformly Cauchy sequence of individually bounded functions converging pointwise to
`fLim`, then `fLim` is bounded (`Memℓp fLim ⊤`). -/
theorem memℓp_infty_of_isUniformlyCauchy {X : Type*} {f : ℕ → X → ℝ} {fLim : X → ℝ}
    (hf : IsUniformlyCauchy f)
    (hbdd : ∀ n : ℕ, BddAbove (Set.range fun x : X ↦ |f n x|))
    (hlim : ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (fLim x))) :
    Memℓp fLim ⊤ := by
  have hunif : TendstoUniformly f fLim atTop := hf.tendstoUniformly_of_tendsto hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif 1 zero_lt_one)
  obtain ⟨C, hC⟩ := hbdd N
  rw [memℓp_infty_real_iff]
  refine ⟨C + 1, fun x ↦ ?_⟩
  have hdist : |fLim x - f N x| < 1 := by simpa [Real.dist_eq] using hN N le_rfl x
  calc
    |fLim x| = |(fLim x - f N x) + f N x| := by ring_nf
    _ ≤ |fLim x - f N x| + |f N x| := abs_add_le _ _
    _ ≤ 1 + C := add_le_add hdist.le (hC ⟨x, rfl⟩)
    _ = C + 1 := add_comm 1 C

/-- Convergence in `BoundedRealFn X` under the supremum norm is equivalent to uniform convergence
on `X`. -/
theorem boundedRealFn_tendsto_iff_tendstoUniformly {X : Type*}
    (F : ℕ → BoundedRealFn X) (g : BoundedRealFn X) :
    Tendsto F atTop (𝓝 g) ↔ TendstoUniformly (fun n x ↦ F n x) (fun x ↦ g x) atTop := by
  rw [Metric.tendsto_atTop, Metric.tendstoUniformly_iff]
  refine ⟨fun h ε hε ↦ eventually_atTop.mpr ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn x ↦ ?_⟩
    have hle : dist (g x) (F n x) ≤ dist (F n) g := by
      rw [Real.dist_eq, abs_sub_comm, dist_eq_norm]
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (F n - g) x
    exact hle.trans_lt (hN n hn)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbound : dist (F n) g ≤ ε / 2 := by
      rw [dist_eq_norm]
      refine lp.norm_le_of_forall_le (half_pos hε).le fun x ↦ ?_
      simpa [Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using (hN n hn x).le
    exact hbound.trans_lt (half_lt_self hε)

/-- Full step-by-step Banach convergence theorem for bounded functions: any uniformly Cauchy
sequence `f : ℕ → X → ℝ` of bounded functions converges pointwise to `pointwiseLimit f`, the
limit belongs to `BoundedRealFn X`, and `f n` converges to that limit in `BoundedRealFn X`. -/
theorem uniformlyCauchy_bounded_converges_in_lp {X : Type*} {f : ℕ → X → ℝ}
    (hf : IsUniformlyCauchy f)
    (hbdd : ∀ n : ℕ, BddAbove (Set.range fun x : X ↦ |f n x|)) :
    (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (pointwiseLimit f x))) ∧
      ∃ g : BoundedRealFn X, (∀ x : X, g x = pointwiseLimit f x) ∧
        Tendsto (fun n ↦ (⟨f n, memℓp_infty (by simpa [Real.norm_eq_abs] using hbdd n)⟩ :
          BoundedRealFn X)) atTop (𝓝 g) := by
  have hpt : ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (pointwiseLimit f x)) :=
    hf.tendsto_pointwiseLimit
  refine ⟨hpt, ⟨pointwiseLimit f, memℓp_infty_of_isUniformlyCauchy hf hbdd hpt⟩, fun _ ↦ rfl, ?_⟩
  rw [boundedRealFn_tendsto_iff_tendstoUniformly]
  exact hf.tendstoUniformly_of_tendsto hpt

/-- `BoundedRealFn X` (`lp (fun _ : X ↦ ℝ) ⊤`) is a complete normed space (Banach space). -/
theorem boundedRealFn_completeSpace (X : Type*) : CompleteSpace (BoundedRealFn X) :=
  inferInstance

/-- Direct proof that every Cauchy sequence in `BoundedRealFn X` converges to its pointwise limit
in `BoundedRealFn X` via the uniformly-Cauchy, boundedness, and uniform-convergence steps. -/
theorem boundedRealFn_complete_via_uniformlyCauchy {X : Type*} (F : ℕ → BoundedRealFn X)
    (hF : CauchySeq F) :
    ∃ g : BoundedRealFn X, (∀ x : X, g x = pointwiseLimit (fun n y ↦ F n y) x) ∧
      Tendsto F atTop (𝓝 g) := by
  have hunif : IsUniformlyCauchy (fun n x ↦ F n x) :=
    (boundedRealFn_cauchySeq_iff_isUniformlyCauchy F).mp hF
  have hbdd : ∀ n : ℕ, BddAbove (Set.range fun x : X ↦ |F n x|) := fun n ↦ by
    simpa [Real.norm_eq_abs] using (lp.memℓp (F n)).bddAbove
  obtain ⟨_, g, hg_eq, hg_tendsto⟩ := uniformlyCauchy_bounded_converges_in_lp hunif hbdd
  exact ⟨g, hg_eq, hg_tendsto⟩

end UniformlyCauchyAndBanach

/-! ### Completion of metric spaces -/

section MetricCompletion

/-- Predicate stating that a metric space `XStar` equipped with an embedding `ι : X → XStar` is a
metric completion of `X`: `XStar` is complete, `ι` is an isometry (realizing `X` as a metric
subspace of `XStar`), and every point of `XStar` is the limit of a sequence in `X`. -/
def IsMetricCompletion {X XStar : Type*} [MetricSpace X] [MetricSpace XStar]
    (ι : X → XStar) : Prop :=
  CompleteSpace XStar ∧ Isometry ι ∧
    ∀ y : XStar, ∃ u : ℕ → X, Tendsto (fun n ↦ ι (u n)) atTop (𝓝 y)

theorem isMetricCompletion_def {X XStar : Type*} [MetricSpace X] [MetricSpace XStar]
    (ι : X → XStar) :
    IsMetricCompletion ι = (CompleteSpace XStar ∧ Isometry ι ∧
      ∀ y : XStar, ∃ u : ℕ → X, Tendsto (fun n ↦ ι (u n)) atTop (𝓝 y)) :=
  (rfl)

@[simp, grind =]
theorem isMetricCompletion_iff {X XStar : Type*} [MetricSpace X] [MetricSpace XStar]
    {ι : X → XStar} :
    IsMetricCompletion ι ↔ CompleteSpace XStar ∧ Isometry ι ∧
      ∀ y : XStar, ∃ u : ℕ → X, Tendsto (fun n ↦ ι (u n)) atTop (𝓝 y) :=
  Iff.rfl

/-- Equivalence between sequential density and topological `DenseRange` for a map into a metric
space. -/
theorem seq_dense_iff_denseRange {X XStar : Type*} [MetricSpace XStar] (ι : X → XStar) :
    (∀ y : XStar, ∃ u : ℕ → X, Tendsto (fun n ↦ ι (u n)) atTop (𝓝 y)) ↔ DenseRange ι := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h y
    exact mem_closure_of_tendsto hu (Eventually.of_forall fun n ↦ Set.mem_range_self (u n))
  · have hex : ∀ n : ℕ, ∃ x : X, dist (ι x) y < 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨z, ⟨x, rfl⟩, hzy⟩ := Metric.mem_closure_iff.mp (h y) (1 / ((n : ℝ) + 1)) hpos
      exact ⟨x, by simpa [dist_comm] using hzy⟩
    choose u hu using hex
    refine ⟨u, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    have htend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    exact ⟨N, fun n hn ↦ (hu n).trans (hN n hn)⟩

/-- Topological characterization of `IsMetricCompletion`: `XStar` is complete, `ι` is an isometry,
and `ι` has dense range. -/
theorem isMetricCompletion_iff_denseRange {X XStar : Type*} [MetricSpace X] [MetricSpace XStar]
    (ι : X → XStar) :
    IsMetricCompletion ι ↔ CompleteSpace XStar ∧ Isometry ι ∧ DenseRange ι := by
  rw [isMetricCompletion_iff, seq_dense_iff_denseRange]

/-- Every Cauchy sequence in `X` has a convergent image in any metric completion of `X`. -/
theorem IsMetricCompletion.cauchySeq_converges {X XStar : Type*} [MetricSpace X]
    [MetricSpace XStar] {ι : X → XStar} (h : IsMetricCompletion ι) {u : ℕ → X}
    (hu : CauchySeq u) : ∃ y : XStar, Tendsto (fun n ↦ ι (u n)) atTop (𝓝 y) := by
  have : CompleteSpace XStar := h.1
  exact cauchySeq_tendsto_of_complete (h.2.1.uniformContinuous.comp_cauchySeq hu)

/-- Mathlib's canonical Hausdorff completion `UniformSpace.Completion X` with the coercion
`(↑) : X → UniformSpace.Completion X` is a metric completion of `X`. -/
theorem isMetricCompletion_uniformSpaceCompletion (X : Type*) [MetricSpace X] :
    IsMetricCompletion ((↑) : X → UniformSpace.Completion X) :=
  (isMetricCompletion_iff_denseRange _).mpr
    ⟨inferInstance, UniformSpace.Completion.coe_isometry, UniformSpace.Completion.denseRange_coe⟩

/-- Existence of a metric completion for every metric space `X`. -/
theorem exists_isMetricCompletion (X : Type u) [MetricSpace X] :
    ∃ (XStar : Type u) (_ : MetricSpace XStar) (ι : X → XStar), IsMetricCompletion ι :=
  ⟨UniformSpace.Completion X, inferInstance, (↑), isMetricCompletion_uniformSpaceCompletion X⟩

end MetricCompletion

end Papers.arxiv_2410_03706
