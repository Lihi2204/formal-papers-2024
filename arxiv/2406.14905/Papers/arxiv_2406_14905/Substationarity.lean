module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "An effective subgradient algorithm via Mifflin's line search for nonsmooth nonconvex
   multiobjective optimization", arXiv:2406.14905, https://arxiv.org/abs/2406.14905. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Papers.arxiv_2406_14905.Defs

/-!
# Pareto Optimality, Clarke Substationarity, and Working-Set Subproblems

Pareto efficiency bridges, Clarke substationarity, finite $\varepsilon$-subgradient working sets,
unique minimum-norm subproblem solutions, and $(\delta, \mathcal{S}_\varepsilon(x))$-substationarity
for unconstrained nonsmooth nonconvex multiobjective optimization on $\mathbb{R}^n$.

## Main declarations

- `isEfficient_univ_iff_no_dominating`, `IsClarkeSubstationary`,
  `mem_convexHull_iUnion_of_convex`, `isClarkeSubstationary_iff_exists_weights`,
  `isClarkeSubstationary_iff_isParetoCritical_of_contDiffAt`: Pareto optimality and Clarke
  substationarity $0 \in \mathrm{conv}(\bigcup_{i=1}^p \partial f_i(x))$.
- `approxHull`, `minNormSubgrad`, `neg_minNormSubgrad_mem_convexNormalCone`,
  `norm_sq_le_inner_minNormSubgrad`, `isLeast_norm_approxHull`, `eq_minNormSubgrad_iff`: working
  $\varepsilon$-subgradient convex hulls and unique minimum-norm quadratic subproblem solutions.
- `IsDeltaSubstationary`, `isDeltaSubstationary_iff_norm_minNormSubgrad_le`:
  $(\delta, \mathcal{S}_\varepsilon(x))$-substationarity.

## Source correspondence

Anchored to `Paper4.tex` (`arXiv:2406.14905`):
- Problem `\eqref{Main-Problem}` (lines 85–88) and Pareto/substationarity preliminaries
  (lines 130–133).
- Working sets and subproblem `\eqref{Main-subproblem}` (lines 187–201).
- Definition 4.1 (`\label{Def1}`, lines 419–422).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_14905

open Filter Set VariationalAnalysis
open scoped Topology InnerProductSpace

/-! ### Pareto Optimality and Clarke Substationarity -/

/-- Unconstrained Pareto optimality (`Multiobjective.IsEfficient Set.univ`) is equivalent to
the nonexistence of $y \in \mathbb{R}^n$ with $f_i(y) \le f_i(x)$ for all $i$ and
$f_j(y) < f_j(x)$ for some $j$. -/
theorem isEfficient_univ_iff_no_dominating {n p : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Multiobjective.IsEfficient Set.univ (fun y i ↦ f i y) x ↔
      ¬ ∃ y : EuclideanSpace ℝ (Fin n), (∀ i, f i y ≤ f i x) ∧ ∃ j, f j y < f j x := by
  rw [Multiobjective.isEfficient_univ_iff, not_exists]
  refine forall_congr' fun y ↦ not_congr ?_
  simp [Pi.lt_def, Pi.le_def]

/-- A point $x \in \mathbb{R}^n$ is *Clarke substationary* for $\{f_i\}_{i=1}^p$ if
$0 \in \mathrm{conv}(\bigcup_{i=1}^p \partial f_i(x))$. -/
def IsClarkeSubstationary {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (⋃ i : Fin p, clarkeGradSubdiff (f i) x)

/-- Definitional unfolding of `IsClarkeSubstationary`. -/
theorem isClarkeSubstationary_def {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClarkeSubstationary f x =
      ((0 : EuclideanSpace ℝ (Fin n)) ∈
        convexHull ℝ (⋃ i : Fin p, clarkeGradSubdiff (f i) x)) := by rfl

/-- Logical characterization of `IsClarkeSubstationary`. -/
@[simp, grind =] theorem isClarkeSubstationary_iff {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsClarkeSubstationary f x ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        convexHull ℝ (⋃ i : Fin p, clarkeGradSubdiff (f i) x) := Iff.rfl

/-- The convex hull of a nonempty finite union of nonempty convex sets consists precisely of
convex combinations picking one element from each set. -/
theorem mem_convexHull_iUnion_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ℕ} (hp : 0 < p) {C : Fin p → Set E} (hconv : ∀ i, Convex ℝ (C i))
    (hne : ∀ i, (C i).Nonempty) {v : E} :
    v ∈ convexHull ℝ (⋃ i : Fin p, C i) ↔
      ∃ (w : Fin p → ℝ) (ξ : Fin p → E),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, ξ i ∈ C i) ∧ ∑ i, w i • ξ i = v := by
  let S : Set E := {z | ∃ (w : Fin p → ℝ) (ξ : Fin p → E),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, ξ i ∈ C i) ∧ ∑ i, w i • ξ i = z}
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨w₁, ξ₁, hw₁, hsum₁, hξ₁, rfl⟩ _ ⟨w₂, ξ₂, hw₂, hsum₂, hξ₂, rfl⟩ a b ha hb hab
    classical
    choose ξ₀ hξ₀ using hne
    let w : Fin p → ℝ := fun i ↦ a * w₁ i + b * w₂ i
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦
      add_nonneg (mul_nonneg ha (hw₁ i)) (mul_nonneg hb (hw₂ i))
    let ξ : Fin p → E := fun i ↦
      if w i = 0 then ξ₀ i else (w₁ i * a / w i) • ξ₁ i + (w₂ i * b / w i) • ξ₂ i
    refine ⟨w, ξ, hw_nonneg, ?_, fun i ↦ ?_, ?_⟩
    · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hsum₁, hsum₂, mul_one, hab]
    · simp only [ξ]
      split_ifs with hwi
      · exact hξ₀ i
      · have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nonneg i) (Ne.symm hwi)
        have hc1 : 0 ≤ w₁ i * a / w i := div_nonneg (mul_nonneg (hw₁ i) ha) hwi_pos.le
        have hc2 : 0 ≤ w₂ i * b / w i := div_nonneg (mul_nonneg (hw₂ i) hb) hwi_pos.le
        refine hconv i (hξ₁ i) (hξ₂ i) hc1 hc2 ?_
        have hsum_i : w₁ i * a + w₂ i * b = w i := by simp only [w]; ring
        rw [← add_div, hsum_i, div_self hwi]
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ξ]
      split_ifs with hwi
      · have hw1 : a * w₁ i = 0 := by
          have := mul_nonneg ha (hw₁ i)
          have := mul_nonneg hb (hw₂ i)
          linarith [show a * w₁ i + b * w₂ i = 0 from hwi]
        have hw2 : b * w₂ i = 0 := by
          have := mul_nonneg ha (hw₁ i)
          have := mul_nonneg hb (hw₂ i)
          linarith [show a * w₁ i + b * w₂ i = 0 from hwi]
        rw [hwi, zero_smul, ← mul_smul, ← mul_smul, hw1, hw2, zero_smul, zero_smul, add_zero]
      · rw [smul_add, ← mul_smul, ← mul_smul, mul_div_cancel₀ _ hwi, mul_div_cancel₀ _ hwi,
          mul_comm (w₁ i) a, mul_comm (w₂ i) b, mul_smul, mul_smul]
  have hsub : (⋃ i : Fin p, C i) ⊆ S := by
    intro z hz
    classical
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hz
    choose ξ₀ hξ₀ using hne
    refine ⟨fun i ↦ if i = i₀ then 1 else 0,
      Function.update ξ₀ i₀ z,
      fun i ↦ by dsimp only; split_ifs <;> norm_num,
      by simp,
      fun i ↦ by
        by_cases h : i = i₀
        · subst h; simpa using hi₀
        · simpa [Function.update_of_ne h] using hξ₀ i,
      by simp⟩
  refine ⟨fun hv ↦ convexHull_min hsub hS_conv hv, ?_⟩
  rintro ⟨w, ξ, hw, hsum, hξ, rfl⟩
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.1 hp
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw i) hsum
    fun i _ ↦ subset_convexHull ℝ _ (mem_iUnion.2 ⟨i, hξ i⟩)

/-- Simplex-weight characterization of `IsClarkeSubstationary` for locally Lipschitz objectives. -/
theorem isClarkeSubstationary_iff_exists_weights {n p : ℕ} (hp : 0 < p)
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, LocallyLipschitz (f i))
    {x : EuclideanSpace ℝ (Fin n)} :
    IsClarkeSubstationary f x ↔
      ∃ (w : Fin p → ℝ) (ξ : Fin p → EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        (∀ i, ξ i ∈ clarkeGradSubdiff (f i) x) ∧ ∑ i, w i • ξ i = 0 :=
  mem_convexHull_iUnion_of_convex hp (fun i ↦ convex_clarkeGradSubdiff (f i) x) fun i ↦
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hf i) x).nonempty_clarkeGradSubdiff

/-- When all objectives are $C^1$ at `x` and $p \ge 1$, `IsClarkeSubstationary f x` coincides with
smooth Pareto criticality `Multiobjective.IsParetoCritical`. -/
theorem isClarkeSubstationary_iff_isParetoCritical_of_contDiffAt {n p : ℕ} (hp : 0 < p)
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) x) :
    IsClarkeSubstationary f x ↔ Multiobjective.IsParetoCritical (fun y i ↦ f i y) x := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.1 hp
  have hset : (⋃ i : Fin p, clarkeGradSubdiff (f i) x) =
      Set.range (fun i : Fin p ↦ gradient (f i) x) := by
    ext g
    simp only [mem_iUnion, mem_range]
    refine exists_congr fun i ↦ ?_
    rw [clarkeGradSubdiff_eq_singleton_gradient_of_contDiffAt (hf i), mem_singleton_iff, eq_comm]
  rw [isClarkeSubstationary_iff, Multiobjective.isParetoCritical_iff_mem_convexHull_gradient, hset]

/-! ### Working Subgradient Sets and $(\delta, \mathcal{S}_\varepsilon)$-Substationarity -/

/-- The convex hull $\mathrm{conv}(\bigcup_{i=1}^p \mathcal{S}_i)$ of a finite $p$-tuple of
working subgradient sets $\mathcal{S}_i \subset \mathbb{R}^n$. -/
def approxHull {n p : ℕ} (S : Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (⋃ i : Fin p, (S i : Set (EuclideanSpace ℝ (Fin n))))

/-- Definitional unfolding of `approxHull`. -/
theorem approxHull_def {n p : ℕ} (S : Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    approxHull S = convexHull ℝ (⋃ i : Fin p, (S i : Set (EuclideanSpace ℝ (Fin n)))) := by rfl

/-- `approxHull S` is convex. -/
theorem convex_approxHull {n p : ℕ} (S : Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ (approxHull S) := by
  rw [approxHull_def]
  exact convex_convexHull ℝ _

/-- `approxHull S` is compact. -/
theorem isCompact_approxHull {n p : ℕ} (S : Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    IsCompact (approxHull S) := by
  rw [approxHull_def]
  have hfin : (⋃ i : Fin p, (S i : Set (EuclideanSpace ℝ (Fin n)))).Finite :=
    Set.finite_iUnion fun i ↦ (S i).finite_toSet
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hfin

/-- `approxHull S` is closed. -/
theorem isClosed_approxHull {n p : ℕ} (S : Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    IsClosed (approxHull S) :=
  (isCompact_approxHull S).isClosed

/-- If $p > 0$ and each $\mathcal{S}_i$ is nonempty, then `approxHull S` is nonempty. -/
theorem nonempty_approxHull {n p : ℕ} (hp : 0 < p)
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} (hne : ∀ i, (S i).Nonempty) :
    (approxHull S).Nonempty := by
  rw [approxHull_def]
  let i₀ : Fin p := ⟨0, hp⟩
  obtain ⟨ξ, hξ⟩ := hne i₀
  exact ⟨ξ, subset_convexHull ℝ _ (mem_iUnion.2 ⟨i₀, hξ⟩)⟩

/-- For every objective index $i$, $\mathrm{conv}(\mathcal{S}_i) \subseteq \mathrm{approxHull}(S)$.
-/
theorem convexHull_subset_approxHull {n p : ℕ}
    (S : Fin p → Finset (EuclideanSpace ℝ (Fin n))) (i : Fin p) :
    convexHull ℝ (S i : Set (EuclideanSpace ℝ (Fin n))) ⊆ approxHull S := by
  rw [approxHull_def]
  exact convexHull_mono (subset_iUnion (fun j ↦ (S j : Set (EuclideanSpace ℝ (Fin n)))) i)

/-- Every element of $\mathcal{S}_i$ lies in `approxHull S`. -/
theorem mem_approxHull_of_mem {n p : ℕ} {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))}
    {i : Fin p} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ S i) :
    ξ ∈ approxHull S :=
  convexHull_subset_approxHull S i (subset_convexHull ℝ _ hξ)

/-- If each working set $\mathcal{S}_i$ is contained in $\partial_\varepsilon f_i(x)$, then
`approxHull S` is contained in $\mathrm{conv}(\bigcup_{i=1}^p \partial_\varepsilon f_i(x))$. -/
theorem approxHull_subset_convexHull_goldsteinOpenSubdiff {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ i, (S i : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff (f i) ε x) :
    approxHull S ⊆ convexHull ℝ (⋃ i : Fin p, goldsteinOpenSubdiff (f i) ε x) := by
  rw [approxHull_def]
  exact convexHull_mono (iUnion_mono hS)

/-- The unique minimum-norm element $\xi^* = \arg\min\{\|\xi\| : \xi \in \mathrm{approxHull}(S)\}$,
realized as the Hilbert projection of $0$ onto `approxHull S`. -/
noncomputable def minNormSubgrad {n p : ℕ}
    (S : Fin p → Finset (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (approxHull S) 0

/-- Definitional unfolding of `minNormSubgrad`. -/
theorem minNormSubgrad_def {n p : ℕ} (S : Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    minNormSubgrad S = Optimization.metricProj (approxHull S) 0 := by rfl

/-- When $p > 0$ and each $\mathcal{S}_i$ is nonempty, `minNormSubgrad S` belongs to
`approxHull S`. -/
theorem minNormSubgrad_mem {n p : ℕ} (hp : 0 < p)
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} (hne : ∀ i, (S i).Nonempty) :
    minNormSubgrad S ∈ approxHull S := by
  rw [minNormSubgrad_def]
  exact Optimization.metricProj_mem (nonempty_approxHull hp hne) (isClosed_approxHull S)
    (convex_approxHull S) 0

/-- Normal-cone optimality condition $-\xi^* \in \mathcal{N}(\mathrm{approxHull}(S), \xi^*)$ for
`minNormSubgrad S`. -/
theorem neg_minNormSubgrad_mem_convexNormalCone {n p : ℕ} (hp : 0 < p)
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} (hne : ∀ i, (S i).Nonempty) :
    -minNormSubgrad S ∈ convexNormalCone (approxHull S) (minNormSubgrad S) := by
  rw [mem_convexNormalCone_iff]
  refine ⟨minNormSubgrad_mem hp hne, fun y hy ↦ ?_⟩
  have h := Optimization.inner_sub_metricProj_le_zero (nonempty_approxHull hp hne)
    (isClosed_approxHull S) (convex_approxHull S) 0 hy
  simpa [minNormSubgrad_def] using h

/-- Variational inequality $\langle \xi, \xi^* \rangle \ge \|\xi^*\|^2$ for every
$\xi \in \mathrm{approxHull}(S)$ when $\xi^* = \mathrm{minNormSubgrad}(S)$. -/
theorem norm_sq_le_inner_minNormSubgrad {n p : ℕ} (hp : 0 < p)
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} (hne : ∀ i, (S i).Nonempty)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ approxHull S) :
    ‖minNormSubgrad S‖ ^ 2 ≤ ⟪ξ, minNormSubgrad S⟫_ℝ := by
  have h := (mem_convexNormalCone_iff.1 (neg_minNormSubgrad_mem_convexNormalCone hp hne)).2 ξ hξ
  rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at h
  linarith

/-- Minimum-norm optimality: `‖minNormSubgrad S‖ ≤ ‖ξ‖` for every `ξ ∈ approxHull S`. -/
theorem norm_minNormSubgrad_le {n p : ℕ} (hp : 0 < p)
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} (hne : ∀ i, (S i).Nonempty)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ approxHull S) :
    ‖minNormSubgrad S‖ ≤ ‖ξ‖ := by
  rcases eq_or_ne (minNormSubgrad S) 0 with h0 | h0
  · simp [h0]
  · have hpos : 0 < ‖minNormSubgrad S‖ := norm_pos_iff.2 h0
    have h1 := norm_sq_le_inner_minNormSubgrad hp hne hξ
    have h2 := real_inner_le_norm ξ (minNormSubgrad S)
    nlinarith

/-- `‖minNormSubgrad S‖` is the least norm over `approxHull S`. -/
theorem isLeast_norm_approxHull {n p : ℕ} (hp : 0 < p)
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} (hne : ∀ i, (S i).Nonempty) :
    IsLeast ((fun ξ ↦ ‖ξ‖) '' approxHull S) ‖minNormSubgrad S‖ :=
  ⟨⟨minNormSubgrad S, minNormSubgrad_mem hp hne, rfl⟩,
    by rintro _ ⟨ξ, hξ, rfl⟩; exact norm_minNormSubgrad_le hp hne hξ⟩

/-- Uniqueness characterization of `minNormSubgrad S` as the unique norm minimizer in
`approxHull S`. -/
theorem eq_minNormSubgrad_iff {n p : ℕ} (hp : 0 < p)
    {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} (hne : ∀ i, (S i).Nonempty)
    {ξStar : EuclideanSpace ℝ (Fin n)} :
    ξStar = minNormSubgrad S ↔
      ξStar ∈ approxHull S ∧ ∀ ξ ∈ approxHull S, ‖ξStar‖ ≤ ‖ξ‖ := by
  rw [minNormSubgrad_def, Optimization.eq_metricProj_iff (nonempty_approxHull hp hne)
    (isClosed_approxHull S) (convex_approxHull S)]
  refine and_congr_right fun hmem ↦ ⟨fun h ξ hξ ↦ ?_, fun h y hy ↦ ?_⟩
  · rcases eq_or_ne ξStar 0 with rfl | hne0
    · simp
    · have hpos : 0 < ‖ξStar‖ := norm_pos_iff.2 hne0
      have h1 := h ξ hξ
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
      have h2 := real_inner_le_norm ξStar ξ
      nlinarith
  · by_contra hgt
    push Not at hgt
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hgt
    have hdiff_pos : 0 < ‖y - ξStar‖ ^ 2 := by
      have hyne : y ≠ ξStar := by
        rintro rfl
        rw [real_inner_self_eq_norm_sq] at hgt
        linarith
      exact sq_pos_of_pos (norm_sub_pos_iff.2 hyne)
    let t : ℝ := min (1 / 2) ((‖ξStar‖ ^ 2 - ⟪ξStar, y⟫_ℝ) / ‖y - ξStar‖ ^ 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) hdiff_pos)
    have hcomb_mem : ξStar + t • (y - ξStar) ∈ approxHull S := by
      have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have heq : ξStar + t • (y - ξStar) = (1 - t) • ξStar + t • y := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq]
      exact (convex_approxHull S) hmem hy (by linarith) ht_pos.le (by ring)
    have hnorm_le : ‖ξStar‖ ^ 2 ≤ ‖ξStar + t • (y - ξStar)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h _ hcomb_mem) 2
    have hexpand : ‖ξStar + t • (y - ξStar)‖ ^ 2 =
        ‖ξStar‖ ^ 2 + 2 * t * (⟪ξStar, y⟫_ℝ - ‖ξStar‖ ^ 2) + t ^ 2 * ‖y - ξStar‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right,
        inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have ht_bound : t * ‖y - ξStar‖ ^ 2 ≤ ‖ξStar‖ ^ 2 - ⟪ξStar, y⟫_ℝ := by
      have := min_le_right (1 / 2) ((‖ξStar‖ ^ 2 - ⟪ξStar, y⟫_ℝ) / ‖y - ξStar‖ ^ 2)
      exact (le_div_iff₀ hdiff_pos).1 this
    nlinarith

/-- A point $x \in \mathbb{R}^n$ is a $(\delta, \mathcal{S}_\varepsilon(x))$-*substationary point*
if $\varepsilon > 0$, $\delta > 0$, each $\mathcal{S}_i$ is a nonempty finite subset of
$\partial_\varepsilon f_i(x)$, and $\min\{\|\xi\| : \xi \in \mathrm{conv}(\bigcup_{i=1}^p
\mathcal{S}_i)\} \le \delta$. -/
def IsDeltaSubstationary {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (S : Fin p → Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < ε ∧ 0 < δ ∧ (∀ i, (S i).Nonempty) ∧
    (∀ i, (S i : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff (f i) ε x) ∧
    ∃ ξ ∈ approxHull S, ‖ξ‖ ≤ δ

/-- Definitional unfolding of `IsDeltaSubstationary`. -/
theorem isDeltaSubstationary_def {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (S : Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    IsDeltaSubstationary f ε δ x S =
      (0 < ε ∧ 0 < δ ∧ (∀ i, (S i).Nonempty) ∧
        (∀ i, (S i : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff (f i) ε x) ∧
        ∃ ξ ∈ approxHull S, ‖ξ‖ ≤ δ) := by rfl

/-- Logical characterization of `IsDeltaSubstationary`. -/
@[simp, grind =] theorem isDeltaSubstationary_iff {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {ε δ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} :
    IsDeltaSubstationary f ε δ x S ↔
      0 < ε ∧ 0 < δ ∧ (∀ i, (S i).Nonempty) ∧
        (∀ i, (S i : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff (f i) ε x) ∧
        ∃ ξ ∈ approxHull S, ‖ξ‖ ≤ δ := Iff.rfl

/-- Characterization of `IsDeltaSubstationary` via `‖minNormSubgrad S‖ ≤ δ` when $p > 0$. -/
theorem isDeltaSubstationary_iff_norm_minNormSubgrad_le {n p : ℕ} (hp : 0 < p)
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {ε δ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {S : Fin p → Finset (EuclideanSpace ℝ (Fin n))} :
    IsDeltaSubstationary f ε δ x S ↔
      0 < ε ∧ 0 < δ ∧ (∀ i, (S i).Nonempty) ∧
        (∀ i, (S i : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff (f i) ε x) ∧
        ‖minNormSubgrad S‖ ≤ δ := by
  rw [isDeltaSubstationary_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hne ↦
    and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨ξ, hξ, hle⟩ ↦ (norm_minNormSubgrad_le hp hne hξ).trans hle,
    fun hle ↦ ⟨minNormSubgrad S, minNormSubgrad_mem hp hne, hle⟩⟩

end Papers.arxiv_2406_14905
