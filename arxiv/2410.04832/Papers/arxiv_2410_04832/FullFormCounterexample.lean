module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Strong Law of
   Large Numbers for Random Sets in Banach spaces", arXiv:2410.04832,
   https://arxiv.org/abs/2410.04832v1, DOI: https://doi.org/10.1007/s13398-025-01776-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04832.RandomSetDefs
import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Failure of the Full Form of SLLN in Infinite-Dimensional Spaces

This module formalizes Section 3 of V. Kadets and O. Zavarzina, *"Strong Law of
Large Numbers for Random Sets in Banach spaces"*, `arXiv:2410.04832v1` (`arXiv:2410.04832`):
the combinatorial shattering lemma, Auerbach's lemma (stated via `Module.rank` so it applies to
infinite-dimensional spaces), the Rådström $\ell^1$ lower-bound construction for compact convex
sets in the closed unit ball, and the pointwise and in-probability failure of the full form of the
random-set SLLN in every infinite-dimensional normed/Banach space (illustrated concretely on
$\ell^2(\mathbb{N}, \mathbb{R})$).

## Main declarations

- `Papers.arxiv_2410_04832.exists_shattering_finset`,
  `Papers.arxiv_2410_04832.exists_shattering_set`: combinatorial shattering of a $2^n$-element
  set by $n$ subsets.
- `Papers.arxiv_2410_04832.exists_auerbach_vectors_of_le_rank`,
  `Papers.arxiv_2410_04832.exists_auerbach_vectors_sup'_of_le_rank`,
  `Papers.arxiv_2410_04832.exists_auerbach_vectors_of_le_finrank`: Auerbach's lemma in normed
  spaces of rank at least $n$.
- `Papers.arxiv_2410_04832.exists_radstrom_l1_lower_bound_sets`: Rådström $\ell^1$ lower-bound
  construction of compact finite-dimensional convex sets in the closed unit ball.
- `Papers.arxiv_2410_04832.exists_compact_convex_seq_not_tendsto_explicit`,
  `Papers.arxiv_2410_04832.exists_compact_convex_seq_not_tendsto_of_bernoulli`,
  `Papers.arxiv_2410_04832.exists_compact_convex_seq_not_tendsto_of_bernoulli_prob`,
  `Papers.arxiv_2410_04832.exists_indep_bernoulli_not_tendsto_in_probability`,
  `Papers.arxiv_2410_04832.not_enjoysSetFullSLLN_of_infiniteDimensional`,
  `Papers.arxiv_2410_04832.not_enjoysSetFullSLLN_lp_two`: failure of the full form of SLLN for
  random sets (pointwise, in probability, and in `EnjoysSetFullSLLN`) in every
  infinite-dimensional space and on $\ell^2(\mathbb{N}, \mathbb{R})$.

## Source correspondence

- `main.tex` (`\label{form1}`, `main.tex:241-337`):
  - `\label{combin}` (`main.tex:254-256`): `exists_shattering_finset`, `exists_shattering_set`.
  - `\label{thm-Auer}` (`main.tex:260-266`): `exists_auerbach_vectors_of_le_rank`,
    `exists_auerbach_vectors_sup'_of_le_rank`, `exists_auerbach_vectors_of_le_finrank`.
  - `\label{constr-old}`, `\eqref{0eqq111}`, `\eqref{0eqq112}` (`main.tex:270-306`):
    `exists_radstrom_l1_lower_bound_sets`.
  - `\label{thm-absSLLN}`, `\eqref{kein-SLLN}`, `main.tex:250`, `main.tex:308-336`:
    `integral_eq_half_of_measure_eq_one_eq_half`, `exists_compact_convex_seq_not_tendsto_explicit`,
    `exists_compact_convex_seq_not_tendsto_of_bernoulli`,
    `exists_compact_convex_seq_not_tendsto_of_bernoulli_prob`, `exists_fair_bernoulli_space`,
    `exists_indep_bernoulli_not_tendsto_in_probability`,
    `not_enjoysSetFullSLLN_of_infiniteDimensional`, `not_enjoysSetFullSLLN_lp_two_univ`,
    `not_enjoysSetFullSLLN_lp_two`.

## Formalization Notes

None. Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_04832

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology ENNReal NNReal Pointwise
local notation "NormedSpace.IsBConvex" => PaperLib.Infratype.IsBConvex ℝ

/-! ### 1. Combinatorial Shattering Lemma -/

section CombinatorialShattering

/-- Combinatorial shattering lemma (`Finset` form): any finite set $M$ of cardinality $2^n$ admits
$n$ subsets $T_0, \ldots, T_{n-1} \subseteq M$ realizing every signature $W \subseteq \mathrm{Fin}\,
n$. -/
theorem exists_shattering_finset {α : Type*} (n : ℕ) {M : Finset α} (hM : M.card = 2 ^ n) :
    ∃ T : Fin n → Finset α, (∀ j, T j ⊆ M) ∧
      ∀ W : Finset (Fin n), ∃ m ∈ M, ∀ j : Fin n, m ∈ T j ↔ j ∈ W := by
  classical
  have hcard : Fintype.card M = Fintype.card (Fin n → Bool) := by
    rw [Fintype.card_coe, hM, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let e : M ≃ (Fin n → Bool) := Fintype.equivOfCardEq hcard
  let T : Fin n → Finset α := fun j ↦
    ((Finset.univ : Finset (Fin n → Bool)).filter fun f ↦ f j = true).image fun f ↦ (e.symm f).1
  refine ⟨T, fun j m hm ↦ ?_, fun W ↦ ?_⟩
  · rcases Finset.mem_image.mp hm with ⟨f, _, rfl⟩
    exact (e.symm f).2
  · let fW : Fin n → Bool := fun j ↦ decide (j ∈ W)
    refine ⟨(e.symm fW).1, (e.symm fW).2, fun j ↦ ?_⟩
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, heq⟩
      have hff : f = fW := e.symm.injective (Subtype.ext heq)
      simpa [fW, hff] using hf
    · intro hjW
      exact ⟨fW, by simp [fW, hjW], rfl⟩

/-- Combinatorial shattering lemma (`Set` form): any finite set $M$ with `M.ncard = 2 ^ n` admits
$n$ subsets $T_0, \ldots, T_{n-1} \subseteq M$ realizing every subset
$W \subseteq \mathrm{Fin}\, n$. -/
theorem exists_shattering_set {α : Type*} (n : ℕ) {M : Set α} (hM_fin : M.Finite)
    (hM_card : M.ncard = 2 ^ n) :
    ∃ T : Fin n → Set α, (∀ j, T j ⊆ M) ∧
      ∀ W : Set (Fin n), ∃ m ∈ M, ∀ j : Fin n, m ∈ T j ↔ j ∈ W := by
  classical
  have hcard : hM_fin.toFinset.card = 2 ^ n := by
    simpa [Set.ncard_eq_toFinset_card M hM_fin] using hM_card
  obtain ⟨T, hT_sub, hT_shat⟩ := exists_shattering_finset n hcard
  refine ⟨fun j ↦ (T j : Set α), fun j m hm ↦ ?_, fun W ↦ ?_⟩
  · exact hM_fin.mem_toFinset.mp (hT_sub j hm)
  · obtain ⟨m, hm, hiff⟩ := hT_shat W.toFinite.toFinset
    exact ⟨m, hM_fin.mem_toFinset.mp hm, fun j ↦ by simpa using hiff j⟩

end CombinatorialShattering

/-! ### 2. Auerbach's Lemma -/

section AuerbachLemma

/-- In every infinite-dimensional real vector space, every natural number $n$ satisfies
`(n : Cardinal) ≤ Module.rank ℝ X`. -/
theorem natCast_le_rank_of_not_finiteDimensional {X : Type*} [AddCommGroup X] [Module ℝ X]
    (hX : ¬ FiniteDimensional ℝ X) (n : ℕ) : (n : Cardinal) ≤ Module.rank ℝ X :=
  Cardinal.natCast_lt_aleph0.le.trans <| by
    by_contra! hlt
    exact hX (Module.rank_lt_aleph0_iff.1 hlt)

/-- **Auerbach's lemma** (rank form): every real normed space $X$ with
`(n : Cardinal) ≤ Module.rank ℝ X` admits unit vectors $e_0, \ldots, e_{n-1}$ satisfying
$|b_k| \le \|\sum_{i=0}^{n-1} b_i e_i\|$ for all real coefficients $b$ and all $k$. -/
theorem exists_auerbach_vectors_of_le_rank {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (hn : (n : Cardinal) ≤ Module.rank ℝ X) :
    ∃ e : Fin n → X, (∀ k, ‖e k‖ = 1) ∧
      ∀ (b : Fin n → ℝ) (k : Fin n), |b k| ≤ ‖∑ i : Fin n, b i • e i‖ := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hn
  let E : Submodule ℝ X := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  have hfin : Module.finrank ℝ E = n := by rw [finrank_span_eq_card hf, Fintype.card_fin]
  obtain ⟨b, φ, _, _, hsys⟩ := E.exists_isAuerbachSystem
  let eqv : Fin n ≃ Fin (Module.finrank ℝ E) := finCongr hfin.symm
  let e : Fin n → X := fun k ↦ (b (eqv k) : X)
  let ψ : Fin n → StrongDual ℝ X := fun k ↦ φ (eqv k)
  refine ⟨e, fun k ↦ hsys.norm_left (eqv k), fun c k ↦ ?_⟩
  have hpair : ψ k (∑ i : Fin n, c i • e i) = c k := by
    rw [map_sum]
    calc ∑ i : Fin n, ψ k (c i • e i)
        = ∑ i : Fin n, c i * (if eqv k = eqv i then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul]
          exact congrArg (c i * ·) (hsys.apply (eqv k) (eqv i))
      _ = ∑ i : Fin n, (if k = i then c i else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hki : k = i
          · subst hki; simp
          · have heqv : eqv k ≠ eqv i := fun h ↦ hki (eqv.injective h)
            simp [hki, heqv]
      _ = c k := by simp
  calc |c k| = ‖ψ k (∑ i : Fin n, c i • e i)‖ := by rw [hpair, Real.norm_eq_abs]
    _ ≤ ‖ψ k‖ * ‖∑ i : Fin n, c i • e i‖ := (ψ k).le_opNorm _
    _ = ‖∑ i : Fin n, c i • e i‖ := by rw [hsys.norm_right (eqv k), one_mul]

/-- **Auerbach's lemma** (maximum-norm form for $0 < n$). -/
theorem exists_auerbach_vectors_sup'_of_le_rank {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} (hn0 : 0 < n) (hn : (n : Cardinal) ≤ Module.rank ℝ X) :
    ∃ e : Fin n → X, (∀ k, ‖e k‖ = 1) ∧
      ∀ b : Fin n → ℝ,
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn0))
          (fun k ↦ |b k|) ≤ ‖∑ i : Fin n, b i • e i‖ := by
  obtain ⟨e, he_norm, he_lb⟩ := exists_auerbach_vectors_of_le_rank hn
  exact ⟨e, he_norm, fun b ↦ Finset.sup'_le _ _ fun k _ ↦ he_lb b k⟩

/-- **Auerbach's lemma** in a finite-dimensional real normed space $X$ with
$n \le \mathrm{finrank}_{\mathbb{R}}(X)$. -/
theorem exists_auerbach_vectors_of_le_finrank {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n : ℕ} (hn : n ≤ Module.finrank ℝ X) :
    ∃ e : Fin n → X, (∀ k, ‖e k‖ = 1) ∧
      ∀ (b : Fin n → ℝ) (k : Fin n), |b k| ≤ ‖∑ i : Fin n, b i • e i‖ :=
  exists_auerbach_vectors_of_le_rank
    ((Nat.cast_le.mpr hn).trans_eq (Module.finrank_eq_rank ℝ X))

end AuerbachLemma

/-! ### 3. Rådström `ℓ¹` Lower-Bound Construction -/

section RadstromL1LowerBound

private lemma sum_mem_closedBoundedConvex_sum {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (s : Finset ι) (A : ι → ClosedBoundedConvex X) {x : ι → X}
    (hx : ∀ i ∈ s, x i ∈ (A i : Set X)) :
    (∑ i ∈ s, x i) ∈ ((∑ i ∈ s, A i : ClosedBoundedConvex X) : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Set.mem_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ClosedBoundedConvex.coe_add]
    exact subset_closure (Set.add_mem_add (hx a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)))

private lemma closedBoundedConvex_sum_subset_submodule {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (E : Submodule ℝ X) (hE : IsClosed (E : Set X)) (s : Finset ι)
    (c : ι → ℝ) (A : ι → ClosedBoundedConvex X) (hA : ∀ i ∈ s, (A i : Set X) ⊆ E) :
    ((∑ i ∈ s, c i • A i : ClosedBoundedConvex X) : Set X) ⊆ E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    rw [Finset.sum_empty, ClosedBoundedConvex.coe_zero, Set.mem_zero] at hx
    simp [hx]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ClosedBoundedConvex.coe_add]
    refine closure_minimal ?_ hE
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [ClosedBoundedConvex.coe_smul] at hx
    rcases Set.mem_smul_set.mp hx with ⟨x₀, hx₀, rfl⟩
    exact E.add_mem (E.smul_mem (c a) (hA a (Finset.mem_insert_self a s) hx₀))
      (ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)) hy)

private lemma radstrom_l1_split_lower_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {e : Fin (2 ^ n) → X}
    (he_lb : ∀ (b : Fin (2 ^ n) → ℝ) (m : Fin (2 ^ n)), |b m| ≤ ‖∑ i : Fin (2 ^ n), b i • e i‖)
    {T : Fin n → Finset (Fin (2 ^ n))}
    (hT_shat : ∀ W : Finset (Fin n), ∃ m : Fin (2 ^ n), ∀ j : Fin n, m ∈ T j ↔ j ∈ W)
    (V : Fin n → ClosedBoundedConvex X)
    (hV_eq : ∀ k : Fin n, (V k : Set X) = convexHull ℝ (e '' (T k : Set (Fin (2 ^ n)))))
    (U : Finset (Fin n)) {c : Fin n → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ∑ k ∈ U, c k ≤
      ‖radstromEmb (∑ k ∈ U, c k • V k) - radstromEmb (∑ k ∈ Uᶜ, c k • V k)‖ := by
  classical
  obtain ⟨m, hm⟩ := hT_shat U
  let s : ℝ := ∑ k ∈ U, c k
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ hc k
  have hmem_left : s • e m ∈ ((∑ k ∈ U, c k • V k : ClosedBoundedConvex X) : Set X) := by
    have hsmul : s • e m = ∑ k ∈ U, c k • e m := Finset.sum_smul
    rw [hsmul]
    refine sum_mem_closedBoundedConvex_sum U (fun k ↦ c k • V k) fun k hk ↦ ?_
    rw [ClosedBoundedConvex.coe_smul]
    refine Set.smul_mem_smul_set ?_
    rw [hV_eq k]
    exact subset_convexHull ℝ _ ⟨m, (hm k).mpr hk, rfl⟩
  let E : Submodule ℝ X := Submodule.span ℝ (e '' (Finset.univ.erase m : Set (Fin (2 ^ n))))
  have : FiniteDimensional ℝ E :=
    FiniteDimensional.span_of_finite ℝ (((Finset.univ.erase m).finite_toSet).image e)
  have hE_closed : IsClosed (E : Set X) := Submodule.isClosed_of_finiteDimensional E
  have hV_sub_E : ∀ k ∈ Uᶜ, (V k : Set X) ⊆ E := fun k hk ↦ by
    rw [hV_eq k]
    refine convexHull_min ?_ E.convex
    rintro _ ⟨i, hi, rfl⟩
    refine Submodule.subset_span ⟨i, ?_, rfl⟩
    have him : i ≠ m := fun h ↦ by
      subst h
      exact (Finset.mem_compl.mp hk) ((hm k).mp hi)
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩)
  have hright_sub_E : ((∑ k ∈ Uᶜ, c k • V k : ClosedBoundedConvex X) : Set X) ⊆ E :=
    closedBoundedConvex_sum_subset_submodule E hE_closed Uᶜ c V hV_sub_E
  have hdist_le : ∀ z ∈ ((∑ k ∈ Uᶜ, c k • V k : ClosedBoundedConvex X) : Set X),
      s ≤ dist (s • e m) z := fun z hz ↦ by
    obtain ⟨t, ht_sub, d, hd⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).mp (hright_sub_E hz)
    have hm_not_t : m ∉ t := fun hmt ↦ (Finset.mem_erase.mp (ht_sub hmt)).1 rfl
    let b : Fin (2 ^ n) → ℝ :=
      fun i ↦ if i = m then s else if hi : i ∈ t then -d ⟨i, hi⟩ else 0
    have hsum_b : ∑ i : Fin (2 ^ n), b i • e i = s • e m - z := by
      have hsplit : ∑ i : Fin (2 ^ n), b i • e i =
          b m • e m + ∑ i ∈ Finset.univ.erase m, b i • e i :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ b i • e i) (Finset.mem_univ m)).symm
      rw [hsplit, show b m = s by simp [b]]
      have h_rest : ∑ i ∈ Finset.univ.erase m, b i • e i = -z := by
        have ht_sub_erase : t ⊆ Finset.univ.erase m := fun i hi ↦
          Finset.mem_erase.mpr ⟨fun him ↦ hm_not_t (him ▸ hi), Finset.mem_univ i⟩
        rw [← Finset.sum_subset ht_sub_erase]
        · rw [← hd, ← Finset.sum_neg_distrib]
          calc ∑ i ∈ t, b i • e i
              = ∑ i : t, b i.1 • e i.1 := (Finset.sum_coe_sort t fun i ↦ b i • e i).symm
            _ = ∑ i : t, -(d i • e i.1) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hne : i.1 ≠ m := fun h ↦ hm_not_t (h ▸ i.2)
                simp [b, hne, i.2, neg_smul]
        · intro i hi hni
          have hne : i ≠ m := (Finset.mem_erase.mp hi).1
          simp [b, hne, hni]
      rw [h_rest, sub_eq_add_neg]
    calc s = |b m| := by simp [b, abs_of_nonneg hs_nonneg]
      _ ≤ ‖∑ i : Fin (2 ^ n), b i • e i‖ := he_lb b m
      _ = dist (s • e m) z := by rw [hsum_b, dist_eq_norm]
  have hinf : s ≤ Metric.infDist (s • e m)
      ((∑ k ∈ Uᶜ, c k • V k : ClosedBoundedConvex X) : Set X) :=
    (Metric.le_infDist (∑ k ∈ Uᶜ, c k • V k).nonempty).mpr hdist_le
  exact hinf.trans ((Metric.infDist_le_hausdorffDist_of_mem hmem_left
    ((∑ k ∈ U, c k • V k).hausdorffEDist_ne_top _)).trans_eq
    (norm_radstromEmb_sub _ _).symm)

/-- **Rådström $\ell^1$ lower-bound construction**: in any real normed space $X$ with
`((2 ^ n : ℕ) : Cardinal) ≤ Module.rank ℝ X`, there exist $n$ compact finite-dimensional convex
sets $V_0, \ldots, V_{n-1} \subseteq \overline{B}_X(0, 1)$ of unit norm such that
$\frac{1}{2} \sum_{k} |a_k| \le \|\sum_k a_k R(V_k)\|$ for all $a \in \mathbb{R}^n$, and hence
$\frac{n}{2} \le \|\sum_k \theta_k R(V_k)\|$ for all $\theta_k \in \{-1, 1\}$. -/
theorem exists_radstrom_l1_lower_bound_sets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (hn : ((2 ^ n : ℕ) : Cardinal) ≤ Module.rank ℝ X) :
    ∃ V : Fin n → ClosedBoundedConvex X,
      (∀ k, IsCompact (V k : Set X)) ∧
      (∀ k, FiniteDimensional ℝ (Submodule.span ℝ (V k : Set X))) ∧
      (∀ k, (V k : Set X) ⊆ Metric.closedBall 0 1) ∧
      (∀ k, ClosedBoundedConvex.normSet (V k : Set X) = 1) ∧
      (∀ a : Fin n → ℝ,
        (1 / 2 : ℝ) * ∑ k : Fin n, |a k| ≤ ‖∑ k : Fin n, a k • radstromEmb (V k)‖) ∧
      (∀ θ : Fin n → ℝ, (∀ k, θ k = 1 ∨ θ k = -1) →
        (n : ℝ) / 2 ≤ ‖∑ k : Fin n, θ k • radstromEmb (V k)‖) := by
  classical
  obtain ⟨e, he_norm, he_lb⟩ := exists_auerbach_vectors_of_le_rank hn
  obtain ⟨T, _, hT_shat⟩ := exists_shattering_finset n (Finset.card_fin (2 ^ n))
  have hT_ne : ∀ k : Fin n, (T k).Nonempty := fun k ↦ by
    obtain ⟨m, _, hm⟩ := hT_shat {k}
    exact ⟨m, (hm k).mpr (Finset.mem_singleton_self k)⟩
  let S : Fin n → Set X := fun k ↦ convexHull ℝ (e '' (T k : Set (Fin (2 ^ n))))
  have hS_comp : ∀ k, IsCompact (S k) := fun k ↦
    ((T k).finite_toSet.image e).isCompact_convexHull ℝ
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ by
    obtain ⟨m, hm⟩ := hT_ne k
    exact ⟨e m, subset_convexHull ℝ _ ⟨m, hm, rfl⟩⟩
  let V : Fin n → ClosedBoundedConvex X := fun k ↦
    ClosedBoundedConvex.ofBoundedConvex (S k) (convex_convexHull ℝ _) (hS_comp k).isBounded
      (hS_ne k)
  have hV_eq : ∀ k, (V k : Set X) = S k := fun k ↦ by
    rw [ClosedBoundedConvex.coe_ofBoundedConvex, (hS_comp k).isClosed.closure_eq]
  have hV_sub_ball : ∀ k, (V k : Set X) ⊆ Metric.closedBall 0 1 := fun k ↦ by
    rw [hV_eq k]
    refine convexHull_min ?_ (convex_closedBall (0 : X) 1)
    rintro _ ⟨i, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, he_norm i]
  have hV_fd : ∀ k, FiniteDimensional ℝ (Submodule.span ℝ (V k : Set X)) := fun k ↦ by
    let E₀ : Submodule ℝ X := Submodule.span ℝ (Set.range e)
    have : FiniteDimensional ℝ E₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    have hle : Submodule.span ℝ (V k : Set X) ≤ E₀ := by
      refine Submodule.span_le.mpr ?_
      rw [hV_eq k]
      refine convexHull_min ?_ E₀.convex
      rintro _ ⟨i, _, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)
  have hV_norm : ∀ k, ClosedBoundedConvex.normSet (V k : Set X) = 1 := fun k ↦ by
    refine le_antisymm ((ClosedBoundedConvex.normSet_le_iff (V k).nonempty (V k).isBounded).mpr
      fun x hx ↦ ?_) ?_
    · simpa [Metric.mem_closedBall, dist_zero_right] using hV_sub_ball k hx
    · obtain ⟨m, hm⟩ := hT_ne k
      have hem : e m ∈ (V k : Set X) := by
        rw [hV_eq k]; exact subset_convexHull ℝ _ ⟨m, hm, rfl⟩
      simpa [he_norm m] using ClosedBoundedConvex.norm_le_normSet (V k).isBounded hem
  have h_l1 : ∀ a : Fin n → ℝ,
      (1 / 2 : ℝ) * ∑ k : Fin n, |a k| ≤ ‖∑ k : Fin n, a k • radstromEmb (V k)‖ := fun a ↦ by
    let W : Finset (Fin n) := Finset.univ.filter fun k ↦ 0 ≤ a k
    have hsum_split : ∑ k : Fin n, a k • radstromEmb (V k) =
        radstromEmb (∑ k ∈ W, |a k| • V k) - radstromEmb (∑ k ∈ Wᶜ, |a k| • V k) := by
      rw [radstromEmb_finset_sum, radstromEmb_finset_sum]
      simp_rw [radstromEmb_smul_of_nonneg (abs_nonneg _)]
      rw [← Finset.sum_add_sum_compl W (fun k ↦ a k • radstromEmb (V k)), sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [abs_of_nonneg (Finset.mem_filter.mp hk).2]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : a k < 0 := by simpa [W] using hk
        rw [abs_of_neg hlt, neg_smul, neg_neg]
    rw [hsum_split]
    have htot : ∑ k ∈ W, |a k| + ∑ k ∈ Wᶜ, |a k| = ∑ k : Fin n, |a k| :=
      Finset.sum_add_sum_compl W fun k ↦ |a k|
    rcases le_total (∑ k ∈ Wᶜ, |a k|) (∑ k ∈ W, |a k|) with hle | hle
    · refine (by linarith : (1 / 2 : ℝ) * ∑ k : Fin n, |a k| ≤ ∑ k ∈ W, |a k|).trans ?_
      exact radstrom_l1_split_lower_bound he_lb (fun W ↦ let ⟨m, _, hm⟩ := hT_shat W; ⟨m, hm⟩)
        V hV_eq W fun _ ↦ abs_nonneg _
    · refine (by linarith : (1 / 2 : ℝ) * ∑ k : Fin n, |a k| ≤ ∑ k ∈ Wᶜ, |a k|).trans ?_
      rw [norm_sub_rev]
      simpa only [compl_compl] using
        radstrom_l1_split_lower_bound he_lb (fun W ↦ let ⟨m, _, hm⟩ := hT_shat W; ⟨m, hm⟩)
          V hV_eq Wᶜ fun _ ↦ abs_nonneg _
  refine ⟨V, fun k ↦ hV_eq k ▸ hS_comp k, hV_fd, hV_sub_ball, hV_norm, h_l1, fun θ hθ ↦ ?_⟩
  have hsum_abs : ∑ k : Fin n, |θ k| = (n : ℝ) := by
    calc ∑ k : Fin n, |θ k| = ∑ _k : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by rcases hθ k with h | h <;> simp [h]
      _ = (n : ℝ) := by simp
  simpa [hsum_abs, div_eq_inv_mul] using h_l1 θ

end RadstromL1LowerBound

/-! ### 4. Failure of the Full Form of SLLN in Infinite-Dimensional Spaces -/

section FullSLLNCounterexample

/-- For a `{0, 1}`-valued measurable random variable `ψ` with `P {ω | ψ ω = 1} = 1 / 2`, its
expectation is `1 / 2`. -/
theorem integral_eq_half_of_measure_eq_one_eq_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → ℝ} (hmeas : Measurable ψ)
    (h01 : ∀ ω, ψ ω = 0 ∨ ψ ω = 1) (hp : P {ω | ψ ω = 1} = 1 / 2) :
    ∫ ω, ψ ω ∂P = 1 / 2 := by
  let S : Set Ω := {ω | ψ ω = 1}
  have hS : MeasurableSet S := hmeas (measurableSet_singleton 1)
  have hind : ψ = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    rcases h01 ω with h | h <;> simp [S, h]
  rw [hind, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, Measure.real, hp]
  norm_num

private def blockStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => 4 ^ (m + 1)

private def blockLen : ℕ → ℕ
  | 0 => 4
  | m + 1 => 4 ^ (m + 2) - 4 ^ (m + 1)

private lemma blockStart_add_blockLen (m : ℕ) : blockStart m + blockLen m = 4 ^ (m + 1) := by
  cases m with
  | zero => simp [blockStart, blockLen]
  | succ m =>
    simp only [blockStart, blockLen]
    have hle : 4 ^ (m + 1) ≤ 4 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    exact Nat.add_sub_cancel' hle

private lemma blockLen_pos (m : ℕ) : 0 < blockLen m := by
  cases m with
  | zero => norm_num [blockLen]
  | succ m =>
    simp only [blockLen]
    have hlt : 4 ^ (m + 1) < 4 ^ (m + 2) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    omega

private lemma log_blockStart_add {m : ℕ} (k : Fin (blockLen m)) :
    Nat.log 4 (blockStart m + k.1) = m := by
  have hupper : blockStart m + k.1 < 4 ^ (m + 1) := by
    rw [← blockStart_add_blockLen m]; exact Nat.add_lt_add_left k.2 _
  cases m with
  | zero =>
    rw [blockStart, zero_add] at hupper ⊢
    exact Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
  | succ m =>
    rw [Nat.log_eq_iff (by norm_num)]
    exact ⟨Nat.le_add_right (blockStart (m + 1)) k.1, hupper⟩

private lemma exists_block_sequence_of_not_finiteDimensional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) :
    ∃ V : ℕ → ClosedBoundedConvex X,
      (∀ i, IsCompact (V i : Set X)) ∧
      (∀ i, FiniteDimensional ℝ (Submodule.span ℝ (V i : Set X))) ∧
      (∀ i, (V i : Set X) ⊆ Metric.closedBall 0 1) ∧
      (∀ i, ClosedBoundedConvex.normSet (V i : Set X) = 1) ∧
      ∀ (m : ℕ) (θ : ℕ → ℝ), (∀ i, θ i = 1 ∨ θ i = -1) →
        (blockLen m : ℝ) / 2 ≤
          ‖∑ i ∈ Finset.Ico (blockStart m) (4 ^ (m + 1)), θ i • radstromEmb (V i)‖ := by
  classical
  have hex : ∀ m : ℕ, ∃ W : Fin (blockLen m) → ClosedBoundedConvex X,
      (∀ k, IsCompact (W k : Set X)) ∧
      (∀ k, FiniteDimensional ℝ (Submodule.span ℝ (W k : Set X))) ∧
      (∀ k, (W k : Set X) ⊆ Metric.closedBall 0 1) ∧
      (∀ k, ClosedBoundedConvex.normSet (W k : Set X) = 1) ∧
      (∀ θ : Fin (blockLen m) → ℝ, (∀ k, θ k = 1 ∨ θ k = -1) →
        (blockLen m : ℝ) / 2 ≤ ‖∑ k : Fin (blockLen m), θ k • radstromEmb (W k)‖) := fun m ↦ by
    obtain ⟨W, hcomp, hfd, hball, hnorm, _, hsign⟩ := exists_radstrom_l1_lower_bound_sets
      (blockLen m) (natCast_le_rank_of_not_finiteDimensional hX (2 ^ blockLen m))
    exact ⟨W, hcomp, hfd, hball, hnorm, hsign⟩
  choose W hW_comp hW_fd hW_ball hW_norm hW_sign using hex
  have hoff_lt : ∀ i : ℕ, i - blockStart (Nat.log 4 i) < blockLen (Nat.log 4 i) := fun i ↦ by
    have hhi : i < 4 ^ (Nat.log 4 i + 1) := Nat.lt_pow_succ_log_self (by norm_num) i
    rw [← blockStart_add_blockLen (Nat.log 4 i)] at hhi
    cases hm : Nat.log 4 i with
    | zero =>
      rw [hm] at hhi
      simp only [blockStart, Nat.sub_zero, Nat.zero_add] at hhi ⊢
      exact hhi
    | succ m =>
      have hlo : 4 ^ (m + 1) ≤ i :=
        hm ▸ Nat.pow_log_le_self 4 (by rintro rfl; norm_num at hm)
      rw [hm] at hhi
      simp only [blockStart] at hhi ⊢
      omega
  let V : ℕ → ClosedBoundedConvex X := fun i ↦ W (Nat.log 4 i) ⟨i - blockStart (Nat.log 4 i),
    hoff_lt i⟩
  refine ⟨V, fun i ↦ hW_comp _ _, fun i ↦ hW_fd _ _, fun i ↦ hW_ball _ _, fun i ↦ hW_norm _ _,
    fun m θ hθ ↦ ?_⟩
  have hsum_eq : ∑ i ∈ Finset.Ico (blockStart m) (4 ^ (m + 1)), θ i • radstromEmb (V i) =
      ∑ k : Fin (blockLen m), θ (blockStart m + k.1) • radstromEmb (W m k) := by
    rw [← blockStart_add_blockLen m, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ θ (blockStart m + k) • radstromEmb (V (blockStart m + k)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hV_mk : V (blockStart m + k.1) = W m k := by
      dsimp only [V]
      have hlog : Nat.log 4 (blockStart m + k.1) = m := log_blockStart_add k
      have haux : ∀ (a : ℕ) (ha : blockStart m + k.1 - blockStart a < blockLen a),
          a = m → blockStart m + k.1 - blockStart a = k.1 →
          W a ⟨blockStart m + k.1 - blockStart a, ha⟩ = W m k := by
        rintro _ ha rfl heq
        exact congrArg (W _) (Fin.ext heq)
      exact haux _ _ hlog (by rw [hlog]; exact Nat.add_sub_cancel_left _ _)
    rw [hV_mk]
  rw [hsum_eq]
  exact hW_sign m (fun k ↦ θ (blockStart m + k.1)) fun k ↦ hθ (blockStart m + k.1)

private lemma dist_avg_ge_one_sixteenth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : ℕ → ClosedBoundedConvex X} (hV_norm : ∀ i, ClosedBoundedConvex.normSet (V i : Set X) = 1)
    (hV_blk : ∀ (m : ℕ) (θ : ℕ → ℝ), (∀ i, θ i = 1 ∨ θ i = -1) →
      (blockLen m : ℝ) / 2 ≤
        ‖∑ i ∈ Finset.Ico (blockStart m) (4 ^ (m + 1)), θ i • radstromEmb (V i)‖)
    {ψ : ℕ → ℝ} (h01 : ∀ i, ψ i = 0 ∨ ψ i = 1) (n : ℕ) :
    (1 / 16 : ℝ) ≤ dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), ψ i • V i)
      (((4 ^ n : ℝ) * 2)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), V i) := by
  have hnonneg : ∀ i, 0 ≤ ψ i := fun i ↦ by rcases h01 i with h | h <;> linarith
  have hpow_pos : (0 : ℝ) < (4 ^ n : ℝ) := by positivity
  have hdist_eq :
      dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), ψ i • V i)
        (((4 ^ n : ℝ) * 2)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), V i) =
      (4 ^ n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range (4 ^ n), (ψ i - 1 / 2) • radstromEmb (V i)‖ := by
    rw [← norm_radstromEmb_sub, radstromEmb_smul_of_nonneg (inv_nonneg.mpr hpow_pos.le),
      radstromEmb_smul_of_nonneg (inv_nonneg.mpr (by positivity)), radstromEmb_finset_sum,
      radstromEmb_finset_sum]
    have hsmul_half : ((4 ^ n : ℝ) * 2)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), radstromEmb (V i) =
        (4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), (1 / 2 : ℝ) • radstromEmb (V i) := by
      rw [← Finset.smul_sum, smul_smul, mul_inv, one_div]
    rw [hsmul_half, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpow_pos.le)]
    congr 2
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [radstromEmb_smul_of_nonneg (hnonneg i), sub_smul]
  rw [hdist_eq]
  let θ : ℕ → ℝ := fun i ↦ 2 * ψ i - 1
  have hθ : ∀ i, θ i = 1 ∨ θ i = -1 := fun i ↦ by
    rcases h01 i with h | h <;> [right; left] <;> norm_num [θ, h]
  have hterm_eq : ∀ i, (ψ i - 1 / 2) • radstromEmb (V i) =
      (1 / 2 : ℝ) • (θ i • radstromEmb (V i)) := fun i ↦ by
    rw [smul_smul]; congr 1; simp only [θ]; ring
  cases n with
  | zero =>
    have hθ0 : |θ 0| = 1 := by rcases hθ 0 with h | h <;> simp [h]
    simp only [pow_zero, inv_one, one_mul, Finset.range_one, Finset.sum_singleton, hterm_eq,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.norm_eq_abs, hθ0,
      mul_one, norm_radstromEmb, hV_norm 0]
    norm_num
  | succ m =>
    have hle_pow : blockStart m ≤ 4 ^ (m + 1) := by
      cases m with
      | zero => simp [blockStart]
      | succ m => exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    have hsplit : ∑ i ∈ Finset.range (4 ^ (m + 1)), (ψ i - 1 / 2) • radstromEmb (V i) =
        ∑ i ∈ Finset.range (blockStart m), (ψ i - 1 / 2) • radstromEmb (V i) +
          ∑ i ∈ Finset.Ico (blockStart m) (4 ^ (m + 1)), (ψ i - 1 / 2) • radstromEmb (V i) :=
      (Finset.sum_range_add_sum_Ico _ hle_pow).symm
    have hpref_le :
        ‖∑ i ∈ Finset.range (blockStart m), (ψ i - 1 / 2) • radstromEmb (V i)‖ ≤
          (1 / 2 : ℝ) * (blockStart m : ℝ) := by
      calc ‖∑ i ∈ Finset.range (blockStart m), (ψ i - 1 / 2) • radstromEmb (V i)‖
          ≤ ∑ i ∈ Finset.range (blockStart m), ‖(ψ i - 1 / 2) • radstromEmb (V i)‖ :=
            norm_sum_le _ _
        _ = ∑ _i ∈ Finset.range (blockStart m), (1 / 2 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hθi : |θ i| = 1 := by rcases hθ i with h | h <;> simp [h]
            rw [hterm_eq, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
              Real.norm_eq_abs, hθi, norm_radstromEmb, hV_norm i]
            norm_num
        _ = (1 / 2 : ℝ) * (blockStart m : ℝ) := by simp [mul_comm]
    have hblk_ge : (blockLen m : ℝ) / 4 ≤
        ‖∑ i ∈ Finset.Ico (blockStart m) (4 ^ (m + 1)), (ψ i - 1 / 2) • radstromEmb (V i)‖ := by
      have hfactor : ∑ i ∈ Finset.Ico (blockStart m) (4 ^ (m + 1)),
            (ψ i - 1 / 2) • radstromEmb (V i) =
          (1 / 2 : ℝ) • ∑ i ∈ Finset.Ico (blockStart m) (4 ^ (m + 1)), θ i • radstromEmb (V i) := by
        simp_rw [hterm_eq, Finset.smul_sum]
      rw [hfactor, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hV_blk m θ hθ]
    have htri : ‖∑ i ∈ Finset.Ico (blockStart m) (4 ^ (m + 1)), (ψ i - 1 / 2) • radstromEmb (V i)‖ ≤
        ‖∑ i ∈ Finset.range (4 ^ (m + 1)), (ψ i - 1 / 2) • radstromEmb (V i)‖ +
          ‖∑ i ∈ Finset.range (blockStart m), (ψ i - 1 / 2) • radstromEmb (V i)‖ := by
      have hico :
          ∑ i ∈ Finset.Ico (blockStart m) (4 ^ (m + 1)), (ψ i - 1 / 2) • radstromEmb (V i) =
            ∑ i ∈ Finset.range (4 ^ (m + 1)), (ψ i - 1 / 2) • radstromEmb (V i) +
              (-∑ i ∈ Finset.range (blockStart m), (ψ i - 1 / 2) • radstromEmb (V i)) := by
        rw [← sub_eq_add_neg]
        exact eq_sub_of_add_eq' hsplit.symm
      rw [hico]
      exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    have hnum_ge : (4 ^ (m + 1) : ℝ) / 16 ≤
        ‖∑ i ∈ Finset.range (4 ^ (m + 1)), (ψ i - 1 / 2) • radstromEmb (V i)‖ := by
      cases m with
      | zero =>
        simp only [blockStart, blockLen, Finset.range_zero, Finset.sum_empty, norm_zero,
          add_zero, Nat.cast_ofNat] at hblk_ge htri ⊢
        linarith
      | succ m =>
        have hlen_real : (blockLen (m + 1) : ℝ) = (4 ^ (m + 2) : ℝ) - (4 ^ (m + 1) : ℝ) := by
          simp only [blockLen]
          rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))]
          push_cast; rfl
        have hpow_step : (4 : ℝ) ^ (m + 2) = 4 * (4 : ℝ) ^ (m + 1) := by rw [pow_succ']
        simp only [blockStart] at hpref_le htri hblk_ge
        rw [hlen_real] at hblk_ge
        change ((4 : ℝ) ^ (m + 2)) / 16 ≤ _
        push_cast at hpref_le htri hblk_ge ⊢
        rw [hpow_step] at hblk_ge ⊢
        linarith
    rw [le_inv_mul_iff₀ hpow_pos]
    simpa [div_eq_mul_inv, mul_comm] using hnum_ge

/-- Failure of the full form of SLLN in every infinite-dimensional real normed space (explicit
$\varepsilon = 1 / 16$ pointwise non-convergence theorem for any fair Bernoulli sequence). -/
theorem exists_compact_convex_seq_not_tendsto_explicit {X Ω : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ψ : ℕ → Ω → ℝ) (hind : iIndepFun ψ P)
    (hmeas : ∀ i, Measurable (ψ i)) (h01 : ∀ i ω, ψ i ω = 0 ∨ ψ i ω = 1)
    (hmean : ∀ i, ∫ ω, ψ i ω ∂P = 1 / 2) :
    ∃ V : ℕ → ClosedBoundedConvex X,
      (∀ i, IsCompact (V i : Set X)) ∧
      (∀ i, FiniteDimensional ℝ (Submodule.span ℝ (V i : Set X))) ∧
      (∀ i, (V i : Set X) ⊆ Metric.closedBall 0 1) ∧
      (∀ i, ClosedBoundedConvex.normSet (V i : Set X) = 1) ∧
      let Ψ : ℕ → Ω → ClosedBoundedConvex X := fun i ω ↦ ψ i ω • V i
      IndepRandomSets Ψ P ∧ (∀ i, IsRandomSet (Ψ i)) ∧
      (∀ i, HasBochnerIntegral (Ψ i) ((1 / 2 : ℝ) • V i) P) ∧
      (∀ i, bochnerIntegral (Ψ i) P = (1 / 2 : ℝ) • V i) ∧
      (∀ ω n, dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
          ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P) =
        dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), ψ i ω • V i)
          (((4 ^ n : ℝ) * 2)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), V i) ∧
        (1 / 16 : ℝ) ≤ dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
          ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P)) ∧
      ∀ ω, ¬ Tendsto (fun N : ℕ ↦ dist ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Ψ i ω)
        ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, bochnerIntegral (Ψ i) P)) atTop (𝓝 0) := by
  obtain ⟨V, hV_comp, hV_fd, hV_ball, hV_norm, hV_blk⟩ :=
    exists_block_sequence_of_not_finiteDimensional hX
  let Ψ : ℕ → Ω → ClosedBoundedConvex X := fun i ω ↦ ψ i ω • V i
  have h_int_ψ : ∀ i, Integrable (ψ i) P := fun i ↦
    (MemLp.of_bound (hmeas i).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rcases h01 i ω with h | h <;> simp [h])).integrable one_le_two
  have h_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ ψ i ω := fun i ↦
    Eventually.of_forall fun ω ↦ by rcases h01 i ω with h | h <;> linarith
  have h_hasInt : ∀ i, HasBochnerIntegral (Ψ i) ((1 / 2 : ℝ) • V i) P := fun i ↦ by
    simpa only [hmean i] using
      hasBochnerIntegral_smul_const_of_nonneg (h_int_ψ i) (h_nonneg i) (V i)
  have h_bochner : ∀ i, bochnerIntegral (Ψ i) P = (1 / 2 : ℝ) • V i := fun i ↦
    (h_hasInt i).bochnerIntegral_eq
  have h_dist_eq : ∀ ω n, dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
      ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P) =
      dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), ψ i ω • V i)
        (((4 ^ n : ℝ) * 2)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), V i) := fun ω n ↦ by
    have hrhs :
        ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P) =
          (((4 ^ n : ℝ) * 2)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), V i) := by
      apply radstromEmb_injective
      have hpow_nonneg : (0 : ℝ) ≤ (4 ^ n : ℝ)⁻¹ := by positivity
      have hhalf_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
      have hpow2_nonneg : (0 : ℝ) ≤ ((4 ^ n : ℝ) * 2)⁻¹ := by positivity
      simp_rw [h_bochner, radstromEmb_smul_of_nonneg hpow_nonneg,
        radstromEmb_smul_of_nonneg hpow2_nonneg, radstromEmb_finset_sum,
        radstromEmb_smul_of_nonneg hhalf_nonneg, ← Finset.smul_sum, smul_smul, mul_inv, one_div]
    rw [hrhs]
  have h_lb : ∀ ω n, (1 / 16 : ℝ) ≤ dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
      ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P) := fun ω n ↦ by
    rw [h_dist_eq ω n]
    exact dist_avg_ge_one_sixteenth hV_norm hV_blk (fun i ↦ h01 i ω) n
  have h_not_tend : ∀ ω, ¬ Tendsto (fun N : ℕ ↦ dist ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Ψ i ω)
      ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, bochnerIntegral (Ψ i) P)) atTop (𝓝 0) := fun ω hT ↦ by
    have hsub : Tendsto (fun n : ℕ ↦
        dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
          ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P))
        atTop (𝓝 0) := by
      have hcompT := hT.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 4))
      simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using hcompT
    have hle : (1 / 16 : ℝ) ≤ 0 := ge_of_tendsto hsub (Eventually.of_forall (h_lb ω))
    norm_num at hle
  exact ⟨V, hV_comp, hV_fd, hV_ball, hV_norm, IndepRandomSets.of_smul_const hind V,
    fun i ↦ IsRandomSet.smul_const (hmeas i) (V i), h_hasInt, h_bochner,
    fun ω n ↦ ⟨h_dist_eq ω n, h_lb ω n⟩, h_not_tend⟩

/-- Failure of the full form of SLLN in every infinite-dimensional real normed space (existential
`ε > 0` form). -/
theorem exists_compact_convex_seq_not_tendsto_of_bernoulli {X Ω : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ψ : ℕ → Ω → ℝ) (hind : iIndepFun ψ P)
    (hmeas : ∀ i, Measurable (ψ i)) (h01 : ∀ i ω, ψ i ω = 0 ∨ ψ i ω = 1)
    (hmean : ∀ i, ∫ ω, ψ i ω ∂P = 1 / 2) :
    ∃ (V : ℕ → ClosedBoundedConvex X) (ε : ℝ), 0 < ε ∧
      (∀ i, IsCompact (V i : Set X)) ∧
      (∀ i, FiniteDimensional ℝ (Submodule.span ℝ (V i : Set X))) ∧
      (∀ i, (V i : Set X) ⊆ Metric.closedBall 0 1) ∧
      let Ψ : ℕ → Ω → ClosedBoundedConvex X := fun i ω ↦ ψ i ω • V i
      IndepRandomSets Ψ P ∧ (∀ i, IsRandomSet (Ψ i)) ∧
      (∀ i, HasBochnerIntegral (Ψ i) ((1 / 2 : ℝ) • V i) P) ∧
      (∀ ω n, dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
          ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P) =
        dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), ψ i ω • V i)
          (((4 ^ n : ℝ) * 2)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), V i) ∧
        ε ≤ dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
          ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P)) ∧
      ∀ ω, ¬ Tendsto (fun N : ℕ ↦ dist ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Ψ i ω)
        ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, bochnerIntegral (Ψ i) P)) atTop (𝓝 0) := by
  obtain ⟨V, hcomp, hfd, hball, _, hindR, hrand, hhasInt, _, hdist, hnot⟩ :=
    exists_compact_convex_seq_not_tendsto_explicit hX P ψ hind hmeas h01 hmean
  exact ⟨V, 1 / 16, by norm_num, hcomp, hfd, hball, hindR, hrand, hhasInt, hdist, hnot⟩

/-- Failure of the full form of SLLN under `P {ω | ψ i ω = 1} = 1 / 2`. -/
theorem exists_compact_convex_seq_not_tendsto_of_bernoulli_prob {X Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ψ : ℕ → Ω → ℝ) (hind : iIndepFun ψ P)
    (hmeas : ∀ i, Measurable (ψ i)) (h01 : ∀ i ω, ψ i ω = 0 ∨ ψ i ω = 1)
    (hprob : ∀ i, P {ω | ψ i ω = 1} = 1 / 2) :
    ∃ (V : ℕ → ClosedBoundedConvex X) (ε : ℝ), 0 < ε ∧
      (∀ i, IsCompact (V i : Set X)) ∧
      (∀ i, FiniteDimensional ℝ (Submodule.span ℝ (V i : Set X))) ∧
      (∀ i, (V i : Set X) ⊆ Metric.closedBall 0 1) ∧
      let Ψ : ℕ → Ω → ClosedBoundedConvex X := fun i ω ↦ ψ i ω • V i
      IndepRandomSets Ψ P ∧ (∀ i, IsRandomSet (Ψ i)) ∧
      (∀ i, HasBochnerIntegral (Ψ i) ((1 / 2 : ℝ) • V i) P) ∧
      (∀ ω n, ε ≤ dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
        ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P)) ∧
      ∀ ω, ¬ Tendsto (fun N : ℕ ↦ dist ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Ψ i ω)
        ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, bochnerIntegral (Ψ i) P)) atTop (𝓝 0) := by
  obtain ⟨V, ε, hε, hcomp, hfd, hball, hindR, hrand, hhasInt, hdist, hnot⟩ :=
    exists_compact_convex_seq_not_tendsto_of_bernoulli hX P ψ hind hmeas h01
      fun i ↦ integral_eq_half_of_measure_eq_one_eq_half (hmeas i) (h01 i) (hprob i)
  exact ⟨V, ε, hε, hcomp, hfd, hball, hindR, hrand, hhasInt, fun ω n ↦ (hdist ω n).2, hnot⟩

universe w u

/-- Construction of a concrete probability space in any universe `w` carrying an independent fair
`{0, 1}`-valued Bernoulli sequence. -/
theorem exists_fair_bernoulli_space :
    ∃ (Ω : Type w) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ψ : ℕ → Ω → ℝ), iIndepFun ψ P ∧ (∀ i, Measurable (ψ i)) ∧
      (∀ i ω, ψ i ω = 0 ∨ ψ i ω = 1) ∧ (∀ i, ∫ ω, ψ i ω ∂P = 1 / 2) ∧
      ∀ i, P {ω | ψ i ω = 1} = 1 / 2 := by
  let b : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let P₀ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ b
  let e : (ℕ → Bool) ≃ᵐ ULift.{w} (ℕ → Bool) := (MeasurableEquiv.ulift (α := ℕ → Bool)).symm
  let P : Measure (ULift.{w} (ℕ → Bool)) := P₀.map e
  have hP : IsProbabilityMeasure P := ⟨by rw [e.map_apply, Set.preimage_univ, measure_univ]⟩
  have hmap_symm : P.map e.symm = P₀ := e.map_symm_map
  let fBool : Bool → ℝ := fun x ↦ if x then 1 else 0
  let ψ₀ : ℕ → (ℕ → Bool) → ℝ := fun i f ↦ fBool (f i)
  let ψ : ℕ → ULift.{w} (ℕ → Bool) → ℝ := fun i ω ↦ ψ₀ i (e.symm ω)
  have hfBool : Measurable fBool := Measurable.of_discrete
  have hψ₀_meas : ∀ i, Measurable (ψ₀ i) := fun i ↦ hfBool.comp (measurable_pi_apply i)
  have hψ_meas : ∀ i, Measurable (ψ i) := fun i ↦ (hψ₀_meas i).comp e.symm.measurable
  have hind₀ : iIndepFun ψ₀ P₀ := iIndepFun_infinitePi (X := fun _ ↦ fBool) fun _ ↦ hfBool
  have hind : iIndepFun ψ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpre : e ⁻¹' (⋂ i ∈ S, ψ i ⁻¹' sets i) = ⋂ i ∈ S, ψ₀ i ⁻¹' sets i := by
      ext f; simp [ψ]
    rw [e.map_apply, hpre, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind₀ S hsets]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [e.map_apply]; rfl
  have h01 : ∀ i ω, ψ i ω = 0 ∨ ψ i ω = 1 := fun i ω ↦ by
    cases (e.symm ω) i <;> simp [ψ, ψ₀, fBool]
  have hprob : ∀ i, P {ω | ψ i ω = 1} = 1 / 2 := fun i ↦ by
    have hpre : {ω | ψ i ω = 1} = e.symm ⁻¹' (ψ₀ i ⁻¹' {1}) := rfl
    have hpre₀ : ψ₀ i ⁻¹' {1} = (fun f : ℕ → Bool ↦ f i) ⁻¹' {true} := by
      ext f; simp [ψ₀, fBool]
    rw [hpre, ← Measure.map_apply e.symm.measurable ((hψ₀_meas i) (measurableSet_singleton 1)),
      hmap_symm, hpre₀, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true),
      Measure.infinitePi_map_eval]
    have hm := bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false)
      (⟨1 / 2, by norm_num⟩ : unitInterval) (measurableSet_singleton true) rfl (by decide)
    rw [show b = bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ from rfl, hm]
    rw [show (unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) from
      congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext (by simp))]
    push_cast; rfl
  have hmean : ∀ i, ∫ ω, ψ i ω ∂P = 1 / 2 := fun i ↦
    integral_eq_half_of_measure_eq_one_eq_half (hψ_meas i) (h01 i) (hprob i)
  exact ⟨ULift.{w} (ℕ → Bool), inferInstance, P, hP, ψ, hind, hψ_meas, h01, hmean, hprob⟩

/-- In every infinite-dimensional real normed space, the full form of SLLN for compact
finite-dimensional unit-ball random sets fails even for convergence in probability (`main.tex:250`).
-/
theorem exists_indep_bernoulli_not_tendsto_in_probability {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) :
    ∃ (Ω : Type w) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ψ : ℕ → Ω → ClosedBoundedConvex X) (ε : ℝ), 0 < ε ∧
      IndepRandomSets Ψ P ∧ (∀ i, IsRandomSet (Ψ i)) ∧ (∀ i, IsBochnerIntegrable (Ψ i) P) ∧
      (∀ i ω, (Ψ i ω : Set X) ⊆ Metric.closedBall 0 1) ∧
      (∀ i ω, IsCompact (Ψ i ω : Set X)) ∧
      (∀ i ω, FiniteDimensional ℝ (Submodule.span ℝ (Ψ i ω : Set X))) ∧
      (∀ n : ℕ, P {ω | ε ≤ dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
        ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P)} = 1) ∧
      ¬ Tendsto (fun N : ℕ ↦ P {ω | ε ≤ dist ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Ψ i ω)
        ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, bochnerIntegral (Ψ i) P)}) atTop (𝓝 0) := by
  obtain ⟨Ω, _, P, hP, ψ, hind, hmeas, h01, hmean, _⟩ := exists_fair_bernoulli_space.{w}
  obtain ⟨V, hcomp, hfd, hball, _, hindR, hrand, hhasInt, _, hdist, _⟩ :=
    exists_compact_convex_seq_not_tendsto_explicit hX P ψ hind hmeas h01 hmean
  let Ψ : ℕ → Ω → ClosedBoundedConvex X := fun i ω ↦ ψ i ω • V i
  have hΨ_sub : ∀ i ω, (Ψ i ω : Set X) ⊆ Metric.closedBall 0 1 := fun i ω ↦ by
    rcases h01 i ω with h | h
    · simp [Ψ, h, zero_smul_closedBoundedConvex, ClosedBoundedConvex.coe_zero]
    · simpa [Ψ, h] using hball i
  have hΨ_comp : ∀ i ω, IsCompact (Ψ i ω : Set X) := fun i ω ↦ by
    rcases h01 i ω with h | h
    · simp [Ψ, h, zero_smul_closedBoundedConvex, ClosedBoundedConvex.coe_zero]
    · simpa [Ψ, h] using hcomp i
  have hΨ_fd : ∀ i ω, FiniteDimensional ℝ (Submodule.span ℝ (Ψ i ω : Set X)) := fun i ω ↦ by
    have hS_eq : ∀ {A B : Set X}, A = B → FiniteDimensional ℝ (Submodule.span ℝ A) →
        FiniteDimensional ℝ (Submodule.span ℝ B) := by
      rintro A B rfl h; exact h
    rcases h01 i ω with h | h
    · exact hS_eq
        (by simp [Ψ, h, zero_smul_closedBoundedConvex, ClosedBoundedConvex.coe_zero]; rfl)
        (FiniteDimensional.span_of_finite ℝ (Set.finite_singleton 0))
    · exact hS_eq (by simp [Ψ, h]) (hfd i)
  have hmeas_one : ∀ n : ℕ, P {ω | (1 / 16 : ℝ) ≤
      dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
        ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P)} = 1 := fun n ↦ by
    have huniv : {ω | (1 / 16 : ℝ) ≤
        dist ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), Ψ i ω)
          ((4 ^ n : ℝ)⁻¹ • ∑ i ∈ Finset.range (4 ^ n), bochnerIntegral (Ψ i) P)} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ (hdist ω n).2
    rw [huniv, measure_univ]
  have hnot_prob : ¬ Tendsto (fun N : ℕ ↦ P {ω | (1 / 16 : ℝ) ≤
      dist ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Ψ i ω)
        ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, bochnerIntegral (Ψ i) P)}) atTop (𝓝 0) := fun hT ↦ by
    have hsub : Tendsto (fun _n : ℕ ↦ (1 : ℝ≥0∞)) atTop (𝓝 0) := by
      have hcompT := hT.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 4))
      simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat, hmeas_one] using hcompT
    exact one_ne_zero (tendsto_const_nhds_iff.mp hsub)
  exact ⟨Ω, inferInstance, P, hP, Ψ, 1 / 16, by norm_num, hindR, hrand,
    fun i ↦ isBochnerIntegrable_iff.mpr ⟨_, hhasInt i⟩,
    hΨ_sub, hΨ_comp, hΨ_fd, hmeas_one, hnot_prob⟩

/-- Every infinite-dimensional real normed (in particular Banach) space fails `EnjoysSetFullSLLN`.
-/
theorem not_enjoysSetFullSLLN_of_infiniteDimensional {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) : ¬ EnjoysSetFullSLLN.{w, u} X := by
  intro hSLLN
  rw [enjoysSetFullSLLN_def] at hSLLN
  obtain ⟨Ω, _, P, hP, ψ, hind, hmeas, h01, hmean, _⟩ := exists_fair_bernoulli_space.{w}
  obtain ⟨V, _, _, _, hnorm, hindR, hrand, hhasInt, _, _, hnot⟩ :=
    exists_compact_convex_seq_not_tendsto_explicit hX P ψ hind hmeas h01 hmean
  let Ψ : ℕ → Ω → ClosedBoundedConvex X := fun i ω ↦ ψ i ω • V i
  have hbdd : ∀ i, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ i ω : Set X) ≤ 1 := fun i ↦
    Eventually.of_forall fun ω ↦ by
      rcases h01 i ω with h | h
      · simp [Ψ, h, zero_smul_closedBoundedConvex, ClosedBoundedConvex.coe_zero]
      · simp [Ψ, h, hnorm i]
  have hae := hSLLN Ω P Ψ 1 hindR hrand (fun i ↦ isBochnerIntegrable_iff.mpr ⟨_, hhasInt i⟩) hbdd
  obtain ⟨ω, hω⟩ := hae.exists
  exact hnot ω hω

/-- The Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_two : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  have : ProperSpace (lp (fun _ : ℕ ↦ ℝ) 2) := FiniteDimensional.proper_rclike ℝ _
  exact ClosedBoundedConvex.not_isCompact_coe_closedBall_lpTwo
    (by simpa [ClosedBoundedConvex.coe_closedBall] using
      isCompact_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)

/-- `lp (fun _ : ℕ ↦ ℝ) 2` fails `EnjoysSetFullSLLN.{w, 0}` at every probability-space universe `w`.
-/
theorem not_enjoysSetFullSLLN_lp_two_univ :
    ¬ EnjoysSetFullSLLN.{w, 0} (lp (fun _ : ℕ ↦ ℝ) 2) :=
  not_enjoysSetFullSLLN_of_infiniteDimensional.{w, 0} not_finiteDimensional_lp_two

/-- Concrete infinite-dimensional witness: `lp (fun _ : ℕ ↦ ℝ) 2` is $B$-convex (so it satisfies
the vector full SLLN), yet fails the random-set full SLLN `EnjoysSetFullSLLN.{0, 0}`. -/
theorem not_enjoysSetFullSLLN_lp_two :
    NormedSpace.IsBConvex (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ EnjoysSetFullSLLN.{0, 0} (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨PaperLib.Infratype.isBConvex_lp_two, not_enjoysSetFullSLLN_lp_two_univ.{0}⟩

end FullSLLNCounterexample

end Papers.arxiv_2410_04832
