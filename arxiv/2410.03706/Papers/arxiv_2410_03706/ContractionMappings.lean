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

public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contraction Mappings and the Banach Contraction Principle

Formalization of compiled Chapter 2, Section 2.2 (`chapter1.tex`
lines 175–244) of *Topological Foundations of Reinforcement Learning* (`arXiv:2410.03706v1`) under
standard Lean axioms (`introduction.tex` compiles as Chapter 1 in `main.tex`, so `chapter1.tex`
compiles as Chapter 2 with `[subsection]` numbering).

## Main declarations

- `fixedPoints_eq_singleton_of_iterate`, `fixedPoints_iterate_eq_singleton_iff`,
  `not_fixedPoints_neg_iterate_two_iff`: iterate fixed points and $f(t) = -t$ counterexample.
- `IsContractive`, `IsContractive.eq_of_isFixedPt`, `banach_contraction_principle`,
  `apriori_dist_iterate_le`, `aposteriori_dist_iterate_succ_le`: contractions, Banach fixed-point
  theorem, and explicit step error estimates.

## Source correspondence

Compiled Chapter 2, Section 2.2 (`chapter1.tex:175–244`, `arXiv:2410.03706v1`):
- Def. 2.2.1 & Prop. 2.2.2: `fixedPoints_eq_singleton_of_iterate`,
  `existsUnique_isFixedPt_of_iterate`, `fixedPoints_iterate_eq_singleton_iff`,
  `fixedPoints_neg_real`, `one_mem_fixedPoints_neg_iterate_two`,
  `fixedPoints_neg_iterate_two_ne_singleton_zero`, `not_fixedPoints_neg_iterate_two_iff`.
- Def. 2.2.3 & Prop. 2.2.4: `IsContractive`, `isContractive_def`, `isContractive_iff`,
  `exists_pos_dist_le_mul_iff_exists_lipschitzWith`, `lipschitzWith_one_iff_dist_le`,
  `IsContractive.of_contractingWith`, `IsContractive.lipschitzWith_one`,
  `IsContractive.continuous`, `lipschitzWith_one_of_contractingWith`,
  `IsContractive.eq_of_isFixedPt`, `eq_of_isFixedPt_of_dist_le_mul`,
  `IsContractive.isFixedPt_of_iterate`, `IsContractive.fixedPoints_iterate_eq_singleton_iff`,
  `fixedPoints_iterate_eq_singleton_iff_of_contractingWith`.
- Thm. 2.2.5:
  `dist_iterate_succ_le_pow_mul`, `dist_iterate_le_div_mul_of_le`,
  `cauchySeq_iterate_of_dist_le_mul`, `banach_contraction_principle`, `apriori_dist_iterate_le`,
  `aposteriori_dist_iterate_succ_le`.

## Formalization Notes

1. Prop. 2.2.2: $\mathrm{Fix}(f^2) \neq \{0\}$ while $\mathrm{Fix}(f) =
   \{0\}$ for $f(t) = -t$ on $\mathbb{R}$; the converse holds when $f$ has no nontrivial
   $n$-cycles. See `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2410_03706

open Filter Function Metric Set
open scoped NNReal Topology

/-! ### Section 2.2: Fixed Points, Iterates, Contractions, and Banach Contraction Principle -/

/-- If $x$ is the unique fixed point of $f^{[n]}$, then $x$ is the unique fixed point of $f$. -/
theorem fixedPoints_eq_singleton_of_iterate {X : Type*} {f : X → X} {x : X} {n : ℕ}
    (h : fixedPoints (f^[n]) = {x}) : fixedPoints f = {x} := by
  have hx_iter : IsFixedPt (f^[n]) x := (h.symm ▸ mem_singleton x : x ∈ fixedPoints (f^[n]))
  have hx_fix : IsFixedPt f x := by
    have hfx_iter : f x ∈ fixedPoints (f^[n]) := by
      change f^[n] (f x) = f x; rw [← iterate_succ_apply, iterate_succ_apply', hx_iter.eq]
    rwa [h, mem_singleton_iff] at hfx_iter
  ext y; simp only [mem_fixedPoints, mem_singleton_iff]
  exact ⟨fun hy ↦ by have hy_i : y ∈ fixedPoints (f^[n]) := hy.iterate n; rwa [h] at hy_i,
    fun hy ↦ hy ▸ hx_fix⟩

/-- If $f^{[n]}$ admits a unique fixed point, then $f$ admits a unique fixed point. -/
theorem existsUnique_isFixedPt_of_iterate {X : Type*} {f : X → X} {n : ℕ}
    (h : ∃! x : X, IsFixedPt (f^[n]) x) : ∃! x : X, IsFixedPt f x := by
  obtain ⟨x, hx, huniq⟩ := h
  have hset : fixedPoints f = {x} := fixedPoints_eq_singleton_of_iterate <|
    Set.ext fun y ↦ ⟨fun hy ↦ huniq y hy, fun hy ↦ hy.symm ▸ hx⟩
  exact ⟨x, (by simp [hset] : x ∈ fixedPoints f),
    fun y hy ↦ by have hy_m : y ∈ fixedPoints f := hy; rwa [hset] at hy_m⟩

/-- Exact set-theoretic characterization of $\mathrm{Fix}(f^{[n]}) = \{x\}$. -/
theorem fixedPoints_iterate_eq_singleton_iff {X : Type*} (f : X → X) (x : X) (n : ℕ) :
    fixedPoints (f^[n]) = {x} ↔ fixedPoints f = {x} ∧ ∀ y : X, f^[n] y = y → f y = y := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hper⟩ ↦ ?_⟩
  · have hf : fixedPoints f = {x} := fixedPoints_eq_singleton_of_iterate h
    refine ⟨hf, fun y hy ↦ ?_⟩
    have hy_mem : y ∈ fixedPoints (f^[n]) := hy
    rw [h, mem_singleton_iff] at hy_mem; rcases hy_mem with rfl
    exact (by simp [hf] : y ∈ fixedPoints f)
  · have hx_fix : IsFixedPt f x := (by simp [hf] : x ∈ fixedPoints f)
    ext y; simp only [mem_fixedPoints, mem_singleton_iff]
    exact ⟨fun hy ↦ by have hy_f : y ∈ fixedPoints f := hper y hy; rwa [hf] at hy_f,
      fun hy ↦ hy ▸ hx_fix.iterate n⟩

/-- The reflection $t \mapsto -t$ on $\mathbb{R}$ has unique fixed point $0$. -/
theorem fixedPoints_neg_real : fixedPoints (fun t : ℝ ↦ -t) = {0} := by
  ext t; simp only [mem_fixedPoints, IsFixedPt, mem_singleton_iff]
  constructor <;> intro h <;> linarith

/-- Under $t \mapsto -t$ on $\mathbb{R}$, $1 \neq 0$ belongs to $\mathrm{Fix}(f^{[2]})$. -/
theorem one_mem_fixedPoints_neg_iterate_two : (1 : ℝ) ∈ fixedPoints ((fun t : ℝ ↦ -t)^[2]) := by
  change ((fun t : ℝ ↦ -t)^[2]) 1 = 1; norm_num [Function.iterate_succ_apply']

/-- The fixed-point set of the second iterate of $t \mapsto -t$ on $\mathbb{R}$ is not $\{0\}$. -/
theorem fixedPoints_neg_iterate_two_ne_singleton_zero :
    fixedPoints ((fun t : ℝ ↦ -t)^[2]) ≠ {(0 : ℝ)} := fun h ↦ by
  have h1 := one_mem_fixedPoints_neg_iterate_two; rw [h, mem_singleton_iff] at h1; norm_num at h1

/-- Counterexample to the unrestricted converse of iterated fixed-point uniqueness ($n = 2$). -/
theorem not_fixedPoints_neg_iterate_two_iff :
    ¬ (fixedPoints ((fun t : ℝ ↦ -t)^[2]) = {(0 : ℝ)} ↔
        fixedPoints (fun t : ℝ ↦ -t) = {(0 : ℝ)}) :=
  fun hiff ↦ fixedPoints_neg_iterate_two_ne_singleton_zero (hiff.mpr fixedPoints_neg_real)

/-- A self-map $f : X \to X$ on a metric space is *contractive* if $d(f(x), f(y)) < d(x, y)$ for
all $x \neq y$. -/
def IsContractive {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y

lemma isContractive_def {X : Type*} [MetricSpace X] (f : X → X) :
    IsContractive f = (∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y) := (rfl)

@[simp, grind =]
lemma isContractive_iff {X : Type*} [MetricSpace X] {f : X → X} :
    IsContractive f ↔ ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y := Iff.rfl

/-- Equivalence between the positive-constant metric Lipschitz condition and `LipschitzWith`. -/
theorem exists_pos_dist_le_mul_iff_exists_lipschitzWith {X : Type*} [MetricSpace X] (f : X → X) :
    (∃ α : ℝ, 0 < α ∧ ∀ x y : X, dist (f x) (f y) ≤ α * dist x y) ↔
      ∃ K : ℝ≥0, LipschitzWith K f :=
  ⟨fun ⟨α, hα, h⟩ ↦ ⟨⟨α, hα.le⟩, LipschitzWith.of_dist_le_mul h⟩, fun ⟨K, hK⟩ ↦
    ⟨(K : ℝ) + 1, by positivity, fun x y ↦ (hK.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)⟩⟩

/-- Metric characterization of non-expansive self-maps (`LipschitzWith 1`). -/
theorem lipschitzWith_one_iff_dist_le {X : Type*} [MetricSpace X] (f : X → X) :
    LipschitzWith 1 f ↔ ∀ x y : X, dist (f x) (f y) ≤ dist x y :=
  ⟨fun hf x y ↦ by simpa using hf.dist_le_mul x y,
    fun hf ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using hf x y⟩

/-- Every Banach contraction (`ContractingWith K f`, $K \in [0, 1)$) is contractive. -/
theorem IsContractive.of_contractingWith {X : Type*} [MetricSpace X] {K : ℝ≥0} {f : X → X}
    (hf : ContractingWith K f) : IsContractive f := fun x y hxy ↦
  (hf.dist_le_mul x y).trans_lt <|
    (mul_lt_mul_of_pos_right (NNReal.coe_lt_one.mpr hf.1) (dist_pos.mpr hxy)).trans_eq (one_mul _)

/-- Every contractive self-map on a metric space is non-expansive (`LipschitzWith 1`). -/
theorem IsContractive.lipschitzWith_one {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsContractive f) : LipschitzWith 1 f := by
  rw [lipschitzWith_one_iff_dist_le]; intro x y
  by_cases hxy : x = y; · simp [hxy]
  exact (hf x y hxy).le

/-- Every contractive self-map on a metric space is continuous. -/
theorem IsContractive.continuous {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsContractive f) : Continuous f := hf.lipschitzWith_one.continuous

/-- Every Banach contraction (`ContractingWith K f`) is non-expansive (`LipschitzWith 1`). -/
theorem lipschitzWith_one_of_contractingWith {X : Type*} [MetricSpace X] {K : ℝ≥0} {f : X → X}
    (hf : ContractingWith K f) : LipschitzWith 1 f :=
  (IsContractive.of_contractingWith hf).lipschitzWith_one

/-- Uniqueness of fixed points for contractive mappings on a metric space. -/
theorem IsContractive.eq_of_isFixedPt {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsContractive f) {x y : X} (hx : IsFixedPt f x) (hy : IsFixedPt f y) : x = y := by
  by_contra hxy; have hlt := hf x y hxy; rw [hx.eq, hy.eq] at hlt; exact lt_irrefl _ hlt

/-- Uniqueness of fixed points for $\alpha$-contractions with $\alpha < 1$. -/
theorem eq_of_isFixedPt_of_dist_le_mul {X : Type*} [MetricSpace X] {f : X → X} {α : ℝ}
    (hα : α < 1) (hf : ∀ x y : X, dist (f x) (f y) ≤ α * dist x y) {x y : X}
    (hx : IsFixedPt f x) (hy : IsFixedPt f y) : x = y := by
  by_contra hxy
  have hle : dist x y ≤ α * dist x y := by simpa [hx.eq, hy.eq] using hf x y
  linarith [mul_lt_mul_of_pos_right hα (dist_pos.mpr hxy)]

/-- A contractive map has no nontrivial periodic points ($n \ge 1$). -/
theorem IsContractive.isFixedPt_of_iterate {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsContractive f) {n : ℕ} (hn : 1 ≤ n) {y : X} (hy : IsFixedPt (f^[n]) y) :
    IsFixedPt f y := by
  by_contra hfy; change f y ≠ y at hfy
  have hstep : ∀ k : ℕ, dist (f^[k + 2] y) (f^[k + 1] y) < dist (f y) y := by
    intro k; induction k with
    | zero => exact hf (f y) y hfy
    | succ k ih =>
      have heq_lhs : dist (f^[k + 1 + 2] y) (f^[k + 1 + 1] y) =
          dist (f (f^[k + 2] y)) (f (f^[k + 1] y)) := by
        congr 1; exacts [iterate_succ_apply' f (k + 2) y, iterate_succ_apply' f (k + 1) y]
      rw [heq_lhs]
      by_cases heq : f^[k + 2] y = f^[k + 1] y
      · rw [heq, dist_self]; exact dist_pos.mpr hfy
      · exact (hf _ _ heq).trans ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlt := hstep k; have hk1 : f^[k + 1] y = y := hy.eq
  have hk2 : f^[k + 2] y = f y := by rw [iterate_succ_apply' f (k + 1) y, hk1]
  rw [hk1, hk2] at hlt; exact lt_irrefl _ hlt

/-- Repaired iterated fixed-point equivalence for contractive mappings ($n \ge 1$). -/
theorem IsContractive.fixedPoints_iterate_eq_singleton_iff {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsContractive f) (x : X) {n : ℕ} (hn : 1 ≤ n) :
    fixedPoints (f^[n]) = {x} ↔ fixedPoints f = {x} := by
  rw [Papers.arxiv_2410_03706.fixedPoints_iterate_eq_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun y hy ↦ hf.isFixedPt_of_iterate hn hy⟩⟩

/-- Specialization of the iterated fixed-point equivalence to Banach contractions ($n \ge 1$). -/
theorem fixedPoints_iterate_eq_singleton_iff_of_contractingWith {X : Type*} [MetricSpace X]
    {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) (x : X) {n : ℕ} (hn : 1 ≤ n) :
    fixedPoints (f^[n]) = {x} ↔ fixedPoints f = {x} :=
  (IsContractive.of_contractingWith hf).fixedPoints_iterate_eq_singleton_iff x hn

/-- Recursive step bound $d(f^{[m+1]}(x_0), f^{[m]}(x_0)) \le \alpha^m d(f(x_0), x_0)$
($\alpha \ge 0$). -/
theorem dist_iterate_succ_le_pow_mul {X : Type*} [MetricSpace X] {f : X → X} {α : ℝ}
    (hα₀ : 0 ≤ α) (hf : ∀ x y : X, dist (f x) (f y) ≤ α * dist x y) (x₀ : X) (m : ℕ) :
    dist (f^[m + 1] x₀) (f^[m] x₀) ≤ α ^ m * dist (f x₀) x₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc dist (f^[m + 2] x₀) (f^[m + 1] x₀) = dist (f (f^[m + 1] x₀)) (f (f^[m] x₀)) := by
          congr 1; exacts [iterate_succ_apply' f (m + 1) x₀, iterate_succ_apply' f m x₀]
      _ ≤ α * dist (f^[m + 1] x₀) (f^[m] x₀) := hf _ _
      _ ≤ α * (α ^ m * dist (f x₀) x₀) := mul_le_mul_of_nonneg_left ih hα₀
      _ = α ^ (m + 1) * dist (f x₀) x₀ := by ring

private lemma geom_sum_le_inv_one_sub {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, α ^ i ≤ 1 / (1 - α) := by
  rw [le_div_iff₀ (sub_pos.mpr hα₁)]
  have hident : (∑ i ∈ Finset.range k, α ^ i) * (1 - α) = 1 - α ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  linarith [pow_nonneg hα₀ k]

/-- Telescoping geometric tail estimate
$d(f^{[m]}(x_0), f^{[n]}(x_0)) \le \frac{\alpha^n}{1 - \alpha} d(f(x_0), x_0)$
for $\alpha \in [0, 1)$ and $n \le m$. -/
theorem dist_iterate_le_div_mul_of_le {X : Type*} [MetricSpace X] {f : X → X} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hf : ∀ x y : X, dist (f x) (f y) ≤ α * dist x y)
    (x₀ : X) {n m : ℕ} (hnm : n ≤ m) :
    dist (f^[m] x₀) (f^[n] x₀) ≤ α ^ n / (1 - α) * dist (f x₀) x₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm; clear hnm
  have hsum : dist (f^[n + k] x₀) (f^[n] x₀) ≤
      α ^ n * (∑ i ∈ Finset.range k, α ^ i) * dist (f x₀) x₀ := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (dist_triangle _ (f^[n + k] x₀) _).trans ?_
      refine (add_le_add (dist_iterate_succ_le_pow_mul hα₀ hf x₀ (n + k)) ih).trans_eq ?_
      rw [Finset.sum_range_succ, pow_add]; ring
  refine hsum.trans ((?_ : _ ≤ α ^ n * (1 / (1 - α)) * dist (f x₀) x₀).trans_eq (by ring))
  gcongr; exact geom_sum_le_inv_one_sub hα₀ hα₁ k

/-- Every Picard orbit of an $\alpha$-contraction ($\alpha \in [0, 1)$) is a Cauchy sequence. -/
theorem cauchySeq_iterate_of_dist_le_mul {X : Type*} [MetricSpace X] {f : X → X} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hf : ∀ x y : X, dist (f x) (f y) ≤ α * dist x y) (x₀ : X) :
    CauchySeq (fun n ↦ f^[n] x₀) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ α ^ n / (1 - α) * dist (f x₀) x₀) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).div_const (1 - α)).mul_const
      (dist (f x₀) x₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total n m with hnm | hmn
  · exact (dist_iterate_le_div_mul_of_le hα₀ hα₁ hf x₀ hnm).trans_lt (hN n hn)
  · rw [dist_comm]; exact (dist_iterate_le_div_mul_of_le hα₀ hα₁ hf x₀ hmn).trans_lt (hN m hm)

/-- Banach Contraction Principle on a nonempty complete metric space. -/
theorem banach_contraction_principle {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ α * dist x y) :
    ∃ xStar : X, IsFixedPt f xStar ∧ (∀ y : X, IsFixedPt f y → y = xStar) ∧
      (∀ x : X, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 xStar)) ∧
      (∀ x : X, ∀ n : ℕ, dist (f^[n] x) xStar ≤ α ^ n / (1 - α) * dist x (f x)) := by
  have hcont : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨α, hα₀⟩) hf).continuous
  have horbit : ∀ x : X, ∃ y : X, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 y) ∧ IsFixedPt f y :=
    fun x ↦ by
      obtain ⟨y, hy⟩ :=
        cauchySeq_tendsto_of_complete (cauchySeq_iterate_of_dist_le_mul hα₀ hα₁ hf x)
      have hsucc : Tendsto (fun n ↦ f (f^[n] x)) atTop (𝓝 y) := by
        simpa only [← iterate_succ_apply' f] using (tendsto_add_atTop_iff_nat 1).mpr hy
      exact ⟨y, hy, tendsto_nhds_unique ((hcont.tendsto y).comp hy) hsucc⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨xStar, _, hxStar⟩ := horbit x₀
  have huniq : ∀ y : X, IsFixedPt f y → y = xStar :=
    fun y hy ↦ eq_of_isFixedPt_of_dist_le_mul hα₁ hf hy hxStar
  have htend : ∀ x : X, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 xStar) := fun x ↦ by
    obtain ⟨y, hy, hfy⟩ := horbit x; rwa [huniq y hfy] at hy
  refine ⟨xStar, hxStar, huniq, htend, fun x n ↦ ?_⟩
  have hlim : Tendsto (fun m ↦ dist (f^[n] x) (f^[m] x)) atTop (𝓝 (dist (f^[n] x) xStar)) :=
    tendsto_const_nhds.dist (htend x)
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
  rw [dist_comm, dist_comm x (f x)]
  exact dist_iterate_le_div_mul_of_le hα₀ hα₁ hf x hm

/-- Normalized a priori error estimate
$d(f^{[n]}(x), x^\ast) \le \frac{K^n}{1 - K} d(x, f(x))$. -/
theorem apriori_dist_iterate_le {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) (x : X) (n : ℕ) :
    dist (f^[n] x) (ContractingWith.fixedPoint f hf) ≤ (K : ℝ) ^ n / (1 - K) * dist x (f x) :=
  (hf.apriori_dist_iterate_fixedPoint_le x n).trans_eq (by ring)

/-- A posteriori error estimate
$d(f^{[n+1]}(x), x^\ast) \le \frac{K}{1 - K} d(f^{[n+1]}(x), f^{[n]}(x))$. -/
theorem aposteriori_dist_iterate_succ_le {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) (x : X) (n : ℕ) :
    dist (f^[n + 1] x) (ContractingWith.fixedPoint f hf) ≤
      (K : ℝ) / (1 - K) * dist (f^[n + 1] x) (f^[n] x) := by
  have h := apriori_dist_iterate_le hf (f^[n] x) 1
  rwa [iterate_one, pow_one, ← iterate_succ_apply' f n x, dist_comm (f^[n] x)] at h

end Papers.arxiv_2410_03706
