module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando W. Gutiérrez, Olavi Nevanlinna,
   "Subinvariant metric functionals for nonexpansive mappings", arXiv:2407.04234 (v1),
   https://arxiv.org/abs/2407.04234, DOI: https://doi.org/10.1080/01630563.2025.2528908.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Horofunction.Pointwise
public import PaperLib.Analysis.NormedSpace.LpMetricFunctionals
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Metric Functionals on `ℓᵖ` Spaces and Direct Sums

This module formalizes Section 4.0 and the first half of Section 4.1 of Armando W. Gutiérrez and
Olavi Nevanlinna, *"Subinvariant metric functionals for nonexpansive mappings"*
(`arXiv:2407.04234v1`):

1. **Classification of metric functionals on `ℓᵖ(ℕ)`** (Section 4.0):
   - `lpMetricFunctional_classification` and `lpSubsetMetricFunctional_of_isBounded`
     (Theorem 4.1, `\label{AG1}`): classification of $\ell^p(\mathbb{N})^\diamondsuit$ and
     bounded-subset metric functionals for $1 < p < \infty$.
   - `l1MetricFunctional_classification` and `l1SubsetMetricFunctional_of_isBounded`
     (Theorem 4.2): classification of $\ell^1(\mathbb{N})^\diamondsuit$ and bounded-subset
     metric functionals.
   - `shiftOneLp`, `shiftOneL2_subinvariant_eq_zero`, `ex43L1Functional`, and
     `shiftOneL1_infinitely_many_nontrivial_subinvariant` (Proposition 4.3,
     `\label{prop:l1-l2claims}`): on $\ell^2(\mathbb{N})$, the zero functional is the unique
     subinvariant metric functional for the affine right shift
     $T(x_0, x_1, \dots) = (1, x_0, x_1, \dots)$, whereas on $\ell^1(\mathbb{N})$ there are
     infinitely many pairwise distinct nontrivial subinvariant metric functionals.
   - `forwardShiftL2`, `existsUnique_fixedPt_forwardShiftL2`,
     `lpRadialMetricFunctional_two_zero_invariant`, and
     `lpRadialMetricFunctional_two_zero_mem_metricFunctionalSpace`: the unilateral forward shift
     $S(x_0, x_1, \dots) = (0, x_0, x_1, \dots)$ on $\ell^2(\mathbb{N})$ has unique fixed point
     $0$, yet every radial metric functional $(\|x\|_2^2 + c^2)^{1/2} - c$ ($c \ge 0$) belongs
     to $\ell^2(\mathbb{N})^\diamondsuit$ and is invariant under $S$.

2. **Zero-free property, unique minimizer property, and `ℓᵖ` direct sums** (Section 4.1):
   - `HasZeroFreeProperty` (Definition 4.4) and `HasUniqueMinimizerProperty` (Definition 4.5).
   - `ump_implies_zfp` and `unit_ump_and_not_zfp` (Proposition 4.6): $\mathrm{UMP}$ implies
     $\mathrm{ZFP}$ on nontrivial pseudometric spaces, while `Unit` satisfies $\mathrm{UMP}$
     without $\mathrm{ZFP}$.
   - `LpSum`: the $\ell^p$ direct sum $A \oplus_p B$ for $1 \le p \le \infty$.
   - `mem_metricFunctionalSpace_lpSum_one_iff`, `hasZeroFreeProperty_lpSum_one_iff`, and
     `hasUniqueMinimizerProperty_lpSum_one_iff` (Proposition 4.7): characterization of metric
     functionals, $\mathrm{ZFP}$, and $\mathrm{UMP}$ on $A \oplus_1 B$.
   - `lpSum_proj_snd_mem_metricFunctionalSpace` (Proposition 4.8): for $1 < p \le \infty$, a
     pointwise limit of internal metric functionals along an unbounded sequence in $B$ lifts to
     $(a, b) \mapsto \mathbf{h}^B(b)$ in $(A \oplus_p B)^\diamondsuit$.
   - `hasZeroFreeProperty_l1_lpSum_l2_iff` (Example 4.9): $\ell^1(\mathbb{N}) \oplus_p
     \ell^2(\mathbb{N})$ has $\mathrm{ZFP}$ if and only if $p = 1$.

## Main declarations

- `lpMetricFunctional_classification`, `lpSubsetMetricFunctional_of_isBounded`,
  `l1MetricFunctional_classification`, `l1SubsetMetricFunctional_of_isBounded`.
- `shiftOneLp`, `shiftOneL2_subinvariant_eq_zero`, `ex43L1Functional`,
  `ex43L1Functional_mem_metricFunctionalSpace`, `ex43L1Functional_shiftOneLp_le`,
  `injective_ex43L1Functional`, `shiftOneL1_infinitely_many_nontrivial_subinvariant`.
- `forwardShiftL2`, `existsUnique_fixedPt_forwardShiftL2`,
  `lpRadialMetricFunctional_two_zero_invariant`,
  `lpRadialMetricFunctional_two_zero_mem_metricFunctionalSpace`.
- `HasZeroFreeProperty`, `HasUniqueMinimizerProperty`, `ump_implies_zfp`,
  `unit_ump_and_not_zfp`.
- `LpSum`, `lpSum_dist_eq_of_ne_top`, `lpSum_dist_eq_top`,
  `mem_metricFunctionalSpace_lpSum_one_iff`, `hasZeroFreeProperty_lpSum_one_iff`,
  `hasUniqueMinimizerProperty_lpSum_one_iff`, `lpSum_proj_snd_mem_metricFunctionalSpace`,
  `hasZeroFreeProperty_l1_lpSum_l2_iff`.

## Source correspondence

- Section 4, Theorem 4.1 (`\label{AG1}`): `lpMetricFunctional_classification`,
  `lpSubsetMetricFunctional_of_isBounded`.
- Section 4, Theorem 4.2: `l1MetricFunctional_classification`,
  `l1SubsetMetricFunctional_of_isBounded`.
- Section 4, Proposition 4.3 (`\label{prop:l1-l2claims}`): `shiftOneLp`,
  `shiftOneL2_subinvariant_eq_zero`, `ex43L1Functional`,
  `shiftOneL1_infinitely_many_nontrivial_subinvariant`.
- Section 4, Remark after Proposition 4.3: `forwardShiftL2`,
  `existsUnique_fixedPt_forwardShiftL2`, `lpRadialMetricFunctional_two_zero_invariant`,
  `lpRadialMetricFunctional_two_zero_mem_metricFunctionalSpace`.
- Section 4.1, Definition 4.4: `HasZeroFreeProperty`.
- Section 4.1, Definition 4.5: `HasUniqueMinimizerProperty`.
- Section 4.1, Proposition 4.6: `ump_implies_zfp`, `unit_ump_and_not_zfp`.
- Section 4.1, Direct sums and Proposition 4.7: `LpSum`,
  `mem_metricFunctionalSpace_lpSum_one_iff`, `hasZeroFreeProperty_lpSum_one_iff`,
  `hasUniqueMinimizerProperty_lpSum_one_iff`.
- Section 4.1, Proposition 4.8: `lpSum_proj_snd_mem_metricFunctionalSpace`.
- Section 4.1, Example 4.9: `hasZeroFreeProperty_l1_lpSum_l2_iff`.
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2407_04234

/-! ### Section 4.0: Classification on `ℓᵖ` and shift examples -/

section SectionFourZero

/-- **Classification of metric functionals on `ℓᵖ(ℕ)` ($1 < p < \infty$)**: every element of
`Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) p)` is either a continuous linear
functional of norm at most $1$ or a radial metric functional
`lp.lpRadialMetricFunctional p z c` with $\|z\|_p \le c$. -/
theorem lpMetricFunctional_classification {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {h : lp (fun _ : ℕ ↦ ℝ) p → ℝ}
    (hh : h ∈ Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) p)) :
    (∃ u : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p), ‖u‖ ≤ 1 ∧ h = u) ∨
      (∃ (z : lp (fun _ : ℕ ↦ ℝ) p) (c : ℝ),
        ‖z‖ ≤ c ∧ h = lp.lpRadialMetricFunctional p z c) :=
  lp.mem_metricFunctionalSpace_of_one_lt hp1 hp_top hh

/-- **Bounded-subset metric functionals on `ℓᵖ(ℕ)` ($1 < p < \infty$)**: for any bounded
subset $X \subseteq \ell^p(\mathbb{N})$, every element of `Metric.subsetMetricFunctionalSpace 0 X`
is a radial metric functional `lp.lpRadialMetricFunctional p z c` with $\|z\|_p \le c$. -/
theorem lpSubsetMetricFunctional_of_isBounded {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {X : Set (lp (fun _ : ℕ ↦ ℝ) p)}
    (hX : Bornology.IsBounded X) {h : lp (fun _ : ℕ ↦ ℝ) p → ℝ}
    (hh : h ∈ Metric.subsetMetricFunctionalSpace 0 X) :
    ∃ (z : lp (fun _ : ℕ ↦ ℝ) p) (c : ℝ),
      ‖z‖ ≤ c ∧ h = lp.lpRadialMetricFunctional p z c :=
  lp.mem_subsetMetricFunctionalSpace_of_isBounded hp1 hp_top hX hh

/-- **Classification of metric functionals on `ℓ¹(ℕ)`**: a functional belongs to
`Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1)` if and only if it is of the form
`lp.l1MetricFunctional I ε z` for some $I \subseteq \mathbb{N}$, $\varepsilon : I \to \{-1, 1\}$,
and $z : I^c \to \mathbb{R}$. -/
theorem l1MetricFunctional_classification {h : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ} :
    h ∈ Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1) ↔
      ∃ (I : Set ℕ) (ε : I → ℝ) (z : ↥Iᶜ → ℝ),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧ h = lp.l1MetricFunctional I ε z :=
  lp.mem_metricFunctionalSpace_one_iff

/-- **Bounded-subset metric functionals on `ℓ¹(ℕ)`**: for any bounded subset
$X \subseteq \ell^1(\mathbb{N})$, every element of `Metric.subsetMetricFunctionalSpace 0 X` is an
internal metric functional `Metric.metricFunctional 0 w` for some $w \in \ell^1(\mathbb{N})$. -/
theorem l1SubsetMetricFunctional_of_isBounded {X : Set (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hX : Bornology.IsBounded X) {h : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ}
    (hh : h ∈ Metric.subsetMetricFunctionalSpace 0 X) :
    ∃ w : lp (fun _ : ℕ ↦ ℝ) 1, h = Metric.metricFunctional 0 w :=
  lp.exists_eq_metricFunctional_of_mem_subsetMetricFunctionalSpace_one hX hh

/-- Raw sequence transformation $(x_0, x_1, \dots) \mapsto (1, x_0, x_1, \dots)$. -/
def shiftOneRaw (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => x n

/-- Membership of `shiftOneRaw x` in $\ell^p(\mathbb{N})$ for $1 \le p \le \infty$. -/
lemma memℓp_shiftOneRaw {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ ℝ) p) :
    Memℓp (shiftOneRaw x) p := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine memℓp_infty ⟨max 1 ‖x‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero =>
      simp only [shiftOneRaw, norm_one]
      exact le_max_left 1 ‖x‖
    | succ k =>
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x k).trans (le_max_right 1 ‖x‖)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine memℓp_gen' (C := 1 + ‖x‖ ^ p.toReal) fun s ↦ ?_
    let s' : Finset ℕ := (s.erase 0).image (fun n ↦ n - 1)
    have hsum : ∑ n ∈ s, ‖shiftOneRaw x n‖ ^ p.toReal ≤ 1 + ∑ k ∈ s', ‖x k‖ ^ p.toReal := by
      have hsub : s ⊆ insert 0 (s.erase 0) := fun n hn ↦ by
        by_cases hn0 : n = 0
        · subst hn0; exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn0, hn⟩)
      have h1 : ∑ n ∈ s, ‖shiftOneRaw x n‖ ^ p.toReal ≤
          ∑ n ∈ insert 0 (s.erase 0), ‖shiftOneRaw x n‖ ^ p.toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have h2 : ∑ n ∈ insert 0 (s.erase 0), ‖shiftOneRaw x n‖ ^ p.toReal =
          1 + ∑ n ∈ s.erase 0, ‖shiftOneRaw x n‖ ^ p.toReal := by
        rw [Finset.sum_insert (Finset.notMem_erase 0 s)]
        simp [shiftOneRaw]
      have h3 : ∑ n ∈ s.erase 0, ‖shiftOneRaw x n‖ ^ p.toReal =
          ∑ k ∈ s', ‖x k‖ ^ p.toReal := by
        refine Finset.sum_nbij' (fun n ↦ n - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
        · intro n hn
          exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
          have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
        · intro n hn
          have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
          exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
        · intro k _
          exact Nat.add_sub_cancel k 1
        · intro n hn
          have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
          rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨k, rfl⟩
          rfl
      linarith
    exact hsum.trans (add_le_add le_rfl (lp.sum_rpow_le_norm_rpow hq x s'))

/-- The affine right-shift mapping $(x_0, x_1, \dots) \mapsto (1, x_0, x_1, \dots)$ on
`lp (fun _ : ℕ ↦ ℝ) p` for $1 \le p \le \infty$. -/
def shiftOneLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ ℝ) p) :
    lp (fun _ : ℕ ↦ ℝ) p :=
  ⟨shiftOneRaw x, memℓp_shiftOneRaw x⟩

/-- Definitional unfolding of `shiftOneLp`. -/
theorem shiftOneLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ ℝ) p) :
    (shiftOneLp p x : ℕ → ℝ) = shiftOneRaw x := rfl

/-- Coordinate evaluation of `shiftOneLp`. -/
@[simp, grind =] theorem shiftOneLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    shiftOneLp p x n = shiftOneRaw x n := rfl

/-- Evaluation of `shiftOneLp` at index $0$. -/
theorem shiftOneLp_apply_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : lp (fun _ : ℕ ↦ ℝ) p) :
    shiftOneLp p x 0 = 1 := rfl

/-- Evaluation of `shiftOneLp` at successor index $n + 1$. -/
theorem shiftOneLp_apply_succ (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    shiftOneLp p x (n + 1) = x n := rfl

private lemma shiftOneLp_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (c : ℝ) :
    shiftOneLp p (lp.single p k c) = lp.single p 0 1 + lp.single p (k + 1) c := by
  ext n
  cases n with
  | zero =>
    rw [shiftOneLp_apply_zero, lp.coeFn_add, Pi.add_apply, lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) p (k + 1) c (Nat.succ_ne_zero k).symm, add_zero]
  | succ j =>
    rw [shiftOneLp_apply_succ, lp.coeFn_add, Pi.add_apply,
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) p 0 1 (Nat.succ_ne_zero j), zero_add]
    by_cases hjk : j = k
    · subst hjk
      rw [lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) p k c hjk,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) p (k + 1) c (Nat.succ_ne_succ_iff.mpr hjk)]

private lemma lp_single_eq_smul (p : ℝ≥0∞) (k : ℕ) (c : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) p k c = c • lp.single (E := fun _ : ℕ ↦ ℝ) p k 1 := by
  rw [← lp.single_smul, smul_eq_mul, mul_one]

private lemma not_exists_fixedPt_shiftOneLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    ¬ ∃ z : lp (fun _ : ℕ ↦ ℝ) p, shiftOneLp p z = z := by
  rintro ⟨z, hz⟩
  have hz1 : ∀ n : ℕ, z n = 1 := by
    intro n
    induction n with
    | zero =>
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) p ↦ f 0) hz
      simpa only [shiftOneLp_apply_zero] using h0.symm
    | succ k ih =>
      have hk := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) p ↦ f (k + 1)) hz
      simpa only [shiftOneLp_apply_succ, ih] using hk.symm
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hlim : Tendsto (fun n : ℕ ↦ ‖z n‖ ^ p.toReal) atTop (𝓝 0) :=
    (lp.hasSum_norm hq z).summable.tendsto_atTop_zero
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    refine hlim.congr fun n ↦ ?_
    rw [hz1 n, norm_one, Real.one_rpow]
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim1
  norm_num at h10

/-- On $\ell^2(\mathbb{N})$, the only metric functional in
`Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 2)` that is subinvariant for
`shiftOneLp 2` is the zero functional. -/
theorem shiftOneL2_subinvariant_eq_zero {h : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ}
    (hh : h ∈ Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 2))
    (hsub : Metric.IsSubinvariant (shiftOneLp 2) h) :
    h = 0 := by
  classical
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rcases lpMetricFunctional_classification hp1 hp_top hh with
    ⟨u, _, rfl⟩ | ⟨z, c, hzc, rfl⟩
  · let z : ℕ → ℝ := fun k ↦ u (lp.single 2 k 1)
    have hz_sum : Summable (fun k : ℕ ↦ z k ^ 2) := by
      refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ‖u‖ ^ 2) fun n ↦ ?_
      let w : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ k ∈ Finset.range n, lp.single 2 k (z k)
      have huw : u w = ∑ k ∈ Finset.range n, z k ^ 2 := by
        simp only [w, map_sum, lp_single_eq_smul 2 _ (z _), map_smul, smul_eq_mul, sq, z]
      have hnw : ‖w‖ ^ 2 = ∑ k ∈ Finset.range n, z k ^ 2 := by
        simpa only [w, Real.norm_eq_abs, sq_abs] using
          lp.norm_sum_single_sq (E := fun _ : ℕ ↦ ℝ) z (Finset.range n)
      have hle : ∑ k ∈ Finset.range n, z k ^ 2 ≤ ‖u‖ * √(∑ k ∈ Finset.range n, z k ^ 2) := by
        calc ∑ k ∈ Finset.range n, z k ^ 2
            = u w := huw.symm
          _ ≤ |u w| := le_abs_self _
          _ ≤ ‖u‖ * ‖w‖ := u.le_opNorm w
          _ = ‖u‖ * √(∑ k ∈ Finset.range n, z k ^ 2) := by
              rw [← hnw, Real.sqrt_sq (norm_nonneg w)]
      have hsq_eq : √(∑ k ∈ Finset.range n, z k ^ 2) ^ 2 = ∑ k ∈ Finset.range n, z k ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      nlinarith [sq_nonneg (√(∑ k ∈ Finset.range n, z k ^ 2) - ‖u‖), hsq_eq, hle]
    have hz_lim : Tendsto z atTop (𝓝 0) := by
      have hsq : Tendsto (fun k : ℕ ↦ z k ^ 2) atTop (𝓝 0) := hz_sum.tendsto_atTop_zero
      rw [Metric.tendsto_atTop] at hsq ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hkk := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hkk
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have hz0 : z 0 = 0 := by
      by_contra h0
      let t : ℝ := (z 0 - 1) / z 0
      have ht_eq : (t - 1) * z 0 = -1 := by
        dsimp only [t]
        field_simp [h0]
        ring
      have hlim_prod : Tendsto (fun m : ℕ ↦ |z (m + 1)| * |t|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ z (m + 1)) atTop (𝓝 0) :=
          (tendsto_add_atTop_iff_nat 1).mpr hz_lim
        simpa only [abs_zero, zero_mul] using h1.abs.mul_const |t|
      rw [Metric.tendsto_atTop] at hlim_prod
      obtain ⟨m, hm⟩ := hlim_prod (1 / 2) (by norm_num)
      have hmm : |z (m + 1)| * |t| < 1 / 2 := by
        have hdist := hm m le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
          at hdist
        exact hdist
      let x : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ j ∈ Finset.range (m + 1), lp.single 2 j t
      have hdiff : x - shiftOneLp 2 x =
          lp.single 2 0 (t - 1) + lp.single 2 (m + 1) (-t) := by
        ext k
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply]
        cases k with
        | zero =>
          have hx0 : x 0 = t := by
            simp only [x, lp.coeFn_sum, Finset.sum_apply]
            rw [Finset.sum_eq_single 0]
            · rw [lp.single_apply_self]
            · intro j _ hj0
              exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 j t hj0.symm
            · intro hmem
              exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) hmem
          rw [hx0, shiftOneLp_apply_zero, lp.single_apply_self,
            lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 (m + 1) (-t) (Nat.succ_ne_zero m).symm,
            add_zero]
        | succ i =>
          rw [shiftOneLp_apply_succ,
            lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 0 (t - 1) (Nat.succ_ne_zero i),
            zero_add]
          have hx_eval : ∀ r : ℕ, x r = if r < m + 1 then t else 0 := by
            intro r
            simp only [x, lp.coeFn_sum, Finset.sum_apply]
            by_cases hr : r < m + 1
            · rw [ite_eq_left hr, Finset.sum_eq_single r]
              · rw [lp.single_apply_self]
              · intro j _ hjr
                exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 j t hjr.symm
              · intro hmem
                exact absurd (Finset.mem_range.mpr hr) hmem
            · rw [ite_eq_right hr]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hj_lt : j < m + 1 := Finset.mem_range.mp hj
              exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 j t (by omega)
          rw [hx_eval (i + 1), hx_eval i]
          rcases lt_trichotomy i m with him | him | him
          · have h1 : i + 1 < m + 1 := by omega
            have h2 : i < m + 1 := by omega
            rw [ite_eq_left h1, ite_eq_left h2, sub_self,
              lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 (m + 1) (-t) (by omega)]
          · subst him
            have h1 : ¬(i + 1 < i + 1) := lt_irrefl _
            have h2 : i < i + 1 := Nat.lt_succ_self i
            rw [ite_eq_right h1, ite_eq_left h2, zero_sub, lp.single_apply_self]
          · have h1 : ¬(i + 1 < m + 1) := by omega
            have h2 : ¬(i < m + 1) := by omega
            rw [ite_eq_right h1, ite_eq_right h2, sub_self,
              lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 (m + 1) (-t) (by omega)]
      have hsub_x : 0 ≤ u (x - shiftOneLp 2 x) := by
        rw [map_sub]
        linarith [hsub x]
      have hu_diff : u (x - shiftOneLp 2 x) = -1 - t * z (m + 1) := by
        rw [hdiff, map_add, lp_single_eq_smul 2 0 (t - 1), lp_single_eq_smul 2 (m + 1) (-t),
          map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        change (t - 1) * z 0 + (-t) * z (m + 1) = -1 - t * z (m + 1)
        rw [ht_eq]
        ring
      have hbound : -t * z (m + 1) ≤ |z (m + 1)| * |t| := by
        calc -t * z (m + 1)
            ≤ |-t * z (m + 1)| := le_abs_self _
          _ = |z (m + 1)| * |t| := by rw [abs_mul, abs_neg, mul_comm]
      linarith
    have hz_all : ∀ k : ℕ, z k = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨k, hk_ne, hk_min⟩ : ∃ k, z k ≠ 0 ∧ ∀ j < k, ¬(z j ≠ 0) :=
        ⟨Nat.find hne, Nat.find_spec hne, fun j hj ↦ Nat.find_min hne hj⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hk_ne hz0
      rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨m, rfl⟩
      have hm0 : z m = 0 := by
        by_contra hm_ne
        exact hk_min m (Nat.lt_succ_self m) hm_ne
      let x : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 m (1 / z (m + 1))
      have hux : u x = 0 := by
        dsimp only [x]
        rw [lp_single_eq_smul 2 m (1 / z (m + 1)), map_smul, smul_eq_mul]
        change (1 / z (m + 1)) * z m = 0
        rw [hm0, mul_zero]
      have husx : u (shiftOneLp 2 x) = 1 := by
        dsimp only [x]
        rw [shiftOneLp_single, map_add, lp_single_eq_smul 2 (m + 1) (1 / z (m + 1)),
          map_smul, smul_eq_mul]
        change z 0 + (1 / z (m + 1)) * z (m + 1) = 1
        rw [hz0, zero_add, one_div_mul_cancel hk_ne]
      linarith [hsub x]
    ext x
    have hx_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, lp.single 2 k (x k))
        atTop (𝓝 x) :=
      (lp.hasSum_single hp_top x).tendsto_sum_nat
    have hu_tend : Tendsto (fun N : ℕ ↦ u (∑ k ∈ Finset.range N, lp.single 2 k (x k)))
        atTop (𝓝 (u x)) :=
      u.continuous.continuousAt.tendsto.comp hx_tend
    have hu_zero : ∀ N : ℕ, u (∑ k ∈ Finset.range N, lp.single 2 k (x k)) = 0 := by
      intro N
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [lp_single_eq_smul 2 k (x k), map_smul, smul_eq_mul]
      change x k * z k = 0
      rw [hz_all k, mul_zero]
    simp_rw [hu_zero] at hu_tend
    exact tendsto_nhds_unique hu_tend tendsto_const_nhds
  · rw [lp.isSubinvariant_lpRadialMetricFunctional_iff hp1 hp_top hzc] at hsub
    have hfix : shiftOneLp 2 z = z := by
      have hz_le : ‖shiftOneLp 2 z - z‖ ≤ ‖z - z‖ := hsub z
      rw [sub_self, lp.norm_zero] at hz_le
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hz_le)
    exact absurd ⟨z, hfix⟩ (not_exists_fixedPt_shiftOneLp hp_top)

/-- The sequence of non-internal subinvariant metric functionals on $\ell^1(\mathbb{N})$ given by
$\mathbf{h}^{(N)}(x) = \sum_{j = N}^{\infty} (-x_j) + \sum_{j = 0}^{N - 1} (|x_j - 1| - 1)$. -/
noncomputable def ex43L1Functional (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) : ℝ :=
  (∑' j : {j : ℕ // N ≤ j}, (-x j.1)) + ∑ j ∈ Finset.range N, (|x j - 1| - 1)

/-- Definitional unfolding of `ex43L1Functional`. -/
theorem ex43L1Functional_def (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ex43L1Functional N x =
      (∑' j : {j : ℕ // N ≤ j}, (-x j.1)) + ∑ j ∈ Finset.range N, (|x j - 1| - 1) := rfl

/-- Evaluation formula for `ex43L1Functional`. -/
@[simp, grind =] theorem ex43L1Functional_apply (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ex43L1Functional N x =
      (∑' j : {j : ℕ // N ≤ j}, (-x j.1)) + ∑ j ∈ Finset.range N, (|x j - 1| - 1) := rfl

private lemma ex43L1Functional_eq_l1MetricFunctional (N : ℕ) :
    ex43L1Functional N =
      lp.l1MetricFunctional {j : ℕ | N ≤ j} (fun _ ↦ -1) (fun _ ↦ 1) := by
  ext x
  rw [ex43L1Functional_apply, lp.l1MetricFunctional_apply]
  congr 1
  · refine tsum_congr fun j ↦ ?_
    ring
  · let I : Set ℕ := {j : ℕ | N ≤ j}
    let e : Finset.range N ≃ ↥Iᶜ :=
      { toFun := fun j ↦ ⟨j.1, not_le.mpr (Finset.mem_range.mp j.2)⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_range.mpr (not_le.mp j.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have h1 : ∑' j : ↥Iᶜ, (|x j.1 - 1| - |(1 : ℝ)|) =
        ∑' j : Finset.range N, (|x j.1 - 1| - 1) := by
      rw [← e.tsum_eq]
      refine tsum_congr fun j ↦ ?_
      rw [abs_one]
      rfl
    rw [h1, tsum_fintype, Finset.sum_coe_sort (Finset.range N) (fun j ↦ |x j - 1| - 1)]

/-- For every $N \in \mathbb{N}$, `ex43L1Functional N` belongs to
`Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1)`. -/
theorem ex43L1Functional_mem_metricFunctionalSpace (N : ℕ) :
    ex43L1Functional N ∈ Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1) := by
  rw [ex43L1Functional_eq_l1MetricFunctional N, l1MetricFunctional_classification]
  exact ⟨{j : ℕ | N ≤ j}, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ Or.inr rfl, rfl⟩

/-- For every $N \in \mathbb{N}$ and $x \in \ell^1(\mathbb{N})$,
`ex43L1Functional N (shiftOneLp 1 x) ≤ ex43L1Functional N x - 1`. -/
theorem ex43L1Functional_shiftOneLp_le (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ex43L1Functional N (shiftOneLp 1 x) ≤ ex43L1Functional N x - 1 := by
  have hx_abs : Summable (fun j : ℕ ↦ |x j|) := by
    simpa only [Real.norm_eq_abs] using (lp.hasSum_norm_one x).summable
  have hx_sum : Summable (fun j : ℕ ↦ -x j) := (Summable.of_abs hx_abs).neg
  cases N with
  | zero =>
    let e : ℕ ≃ {j : ℕ // 0 ≤ j} :=
      { toFun := fun j ↦ ⟨j, Nat.zero_le j⟩
        invFun := fun j ↦ j.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hs_abs : Summable (fun j : ℕ ↦ |shiftOneLp 1 x j|) := by
      simpa only [Real.norm_eq_abs] using (lp.hasSum_norm_one (shiftOneLp 1 x)).summable
    have hs_sum : Summable (fun j : ℕ ↦ -(shiftOneLp 1 x j)) := (Summable.of_abs hs_abs).neg
    have hL : ex43L1Functional 0 (shiftOneLp 1 x) = ∑' j : ℕ, -(shiftOneLp 1 x j) := by
      rw [ex43L1Functional_apply, Finset.range_zero, Finset.sum_empty, add_zero]
      exact (e.tsum_eq (fun j : {j : ℕ // 0 ≤ j} ↦ -(shiftOneLp 1 x j.1))).symm
    have hR : ex43L1Functional 0 x = ∑' j : ℕ, -x j := by
      rw [ex43L1Functional_apply, Finset.range_zero, Finset.sum_empty, add_zero]
      exact (e.tsum_eq (fun j : {j : ℕ // 0 ≤ j} ↦ -x j.1)).symm
    rw [hL, hR, hs_sum.tsum_eq_zero_add]
    simp only [shiftOneLp_apply_zero, shiftOneLp_apply_succ]
    linarith
  | succ k =>
    rw [ex43L1Functional_apply, ex43L1Functional_apply]
    let e₁ : {m : ℕ // k ≤ m} ≃ {j : ℕ // k + 1 ≤ j} :=
      { toFun := fun m ↦ ⟨m.1 + 1, Nat.succ_le_succ m.2⟩
        invFun := fun j ↦ ⟨j.1 - 1, Nat.le_sub_of_add_le j.2⟩
        left_inv := fun m ↦ Subtype.ext (Nat.add_sub_cancel m.1 1)
        right_inv := fun j ↦ Subtype.ext (Nat.sub_add_cancel (Nat.one_le_of_lt j.2)) }
    have htail_shift : ∑' j : {j : ℕ // k + 1 ≤ j}, -(shiftOneLp 1 x j.1) =
        ∑' m : {m : ℕ // k ≤ m}, -x m.1 := by
      rw [← e₁.tsum_eq]
      rfl
    let eK : ℕ ≃ {m : ℕ // k ≤ m} :=
      { toFun := fun n ↦ ⟨k + n, Nat.le_add_right k n⟩
        invFun := fun m ↦ m.1 - k
        left_inv := fun n ↦ Nat.add_sub_cancel_left k n
        right_inv := fun m ↦ Subtype.ext (Nat.add_sub_cancel' m.2) }
    let eK' : ℕ ≃ {m : ℕ // k + 1 ≤ m} :=
      { toFun := fun n ↦ ⟨(k + 1) + n, Nat.le_add_right (k + 1) n⟩
        invFun := fun m ↦ m.1 - (k + 1)
        left_inv := fun n ↦ Nat.add_sub_cancel_left (k + 1) n
        right_inv := fun m ↦ Subtype.ext (Nat.add_sub_cancel' m.2) }
    have hm_sum : Summable (fun n : ℕ ↦ -x (k + n)) :=
      hx_sum.comp_injective (fun a b h ↦ Nat.add_left_cancel h)
    have htail_split : ∑' m : {m : ℕ // k ≤ m}, -x m.1 =
        -x k + ∑' m : {m : ℕ // k + 1 ≤ m}, -x m.1 := by
      rw [← eK.tsum_eq, ← eK'.tsum_eq]
      dsimp only [eK, eK', Equiv.coe_fn_mk]
      rw [hm_sum.tsum_eq_zero_add, add_zero]
      congr 1
      refine tsum_congr fun n ↦ ?_
      exact congrArg (fun m ↦ -x m) (by omega)
    have hfin_shift : ∑ j ∈ Finset.range (k + 1), (|shiftOneLp 1 x j - 1| - 1) =
        (∑ j ∈ Finset.range k, (|x j - 1| - 1)) - 1 := by
      rw [Finset.sum_range_succ']
      simp only [shiftOneLp_apply_succ, shiftOneLp_apply_zero, sub_self, abs_zero, zero_sub]
      ring
    have hfin_x : ∑ j ∈ Finset.range (k + 1), (|x j - 1| - 1) =
        (∑ j ∈ Finset.range k, (|x j - 1| - 1)) + (|x k - 1| - 1) :=
      Finset.sum_range_succ (fun j ↦ |x j - 1| - 1) k
    have hcoord : -x k ≤ |x k - 1| - 1 := by
      have h1 : 1 - x k ≤ |x k - 1| := by
        rw [abs_sub_comm]
        exact le_abs_self (1 - x k)
      linarith
    linarith

/-- The family `ex43L1Functional` is injective in $N \in \mathbb{N}$. -/
theorem injective_ex43L1Functional : Function.Injective ex43L1Functional := by
  intro N₁ N₂ h
  by_contra hne
  wlog hlt : N₁ < N₂ generalizing N₁ N₂
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  let x : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 N₁ 2
  have h1 : ex43L1Functional N₁ x = -2 := by
    rw [ex43L1Functional_apply]
    have hfst : ∑' j : {j : ℕ // N₁ ≤ j}, (-x j.1) = -2 := by
      rw [tsum_eq_single (⟨N₁, le_rfl⟩ : {j : ℕ // N₁ ≤ j})]
      · simp [x]
      · intro j hj
        have hjN : j.1 ≠ N₁ := fun heq ↦ hj (Subtype.ext heq)
        simp [x, lp.single_apply, hjN]
    have hsnd : ∑ j ∈ Finset.range N₁, (|x j - 1| - 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjN : j ≠ N₁ := (Finset.mem_range.mp hj).ne
      simp [x, lp.single_apply, hjN]
    rw [hfst, hsnd, add_zero]
  have h2 : ex43L1Functional N₂ x = 0 := by
    rw [ex43L1Functional_apply]
    have hfst : ∑' j : {j : ℕ // N₂ ≤ j}, (-x j.1) = 0 := by
      have hzero : ∀ j : {j : ℕ // N₂ ≤ j}, -x j.1 = 0 := fun j ↦ by
        have hjN : j.1 ≠ N₁ := by omega
        simp [x, lp.single_apply, hjN]
      simp_rw [hzero]
      exact tsum_zero
    have hsnd : ∑ j ∈ Finset.range N₂, (|x j - 1| - 1) = 0 := by
      rw [Finset.sum_eq_single N₁]
      · simp [x, lp.single_apply]
        norm_num
      · intro j _ hjN
        simp [x, lp.single_apply, hjN]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hlt) hmem
    rw [hfst, hsnd, add_zero]
  have hval := congrFun h x
  rw [h1, h2] at hval
  norm_num at hval

/-- On $\ell^1(\mathbb{N})$, there are infinitely many pairwise distinct nontrivial subinvariant
metric functionals for `shiftOneLp 1`. -/
theorem shiftOneL1_infinitely_many_nontrivial_subinvariant :
    (∀ N : ℕ, ex43L1Functional N ∈ Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      (∀ N : ℕ, Metric.IsSubinvariant (shiftOneLp 1) (ex43L1Functional N)) ∧
      (∀ N : ℕ, ex43L1Functional N ≠ 0) ∧
      Function.Injective ex43L1Functional := by
  refine ⟨ex43L1Functional_mem_metricFunctionalSpace, ?_, ?_, injective_ex43L1Functional⟩
  · intro N x
    linarith [ex43L1Functional_shiftOneLp_le N x]
  · intro N h0
    have hle := ex43L1Functional_shiftOneLp_le N 0
    rw [h0] at hle
    norm_num at hle

/-- Raw sequence transformation $(x_0, x_1, \dots) \mapsto (0, x_0, x_1, \dots)$. -/
def forwardShiftRaw (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

/-- Membership of `forwardShiftRaw x` in $\ell^2(\mathbb{N})$. -/
lemma memℓp_forwardShiftRaw (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (forwardShiftRaw x) 2 := by
  have hq : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsub : HasSum (fun n : ℕ ↦ ‖forwardShiftRaw x (n + 1)‖ ^ (2 : ℝ≥0∞).toReal)
      (‖x‖ ^ (2 : ℝ≥0∞).toReal -
        ∑ i ∈ Finset.range 1, ‖forwardShiftRaw x i‖ ^ (2 : ℝ≥0∞).toReal) := by
    have h0 : ∑ i ∈ Finset.range 1, ‖forwardShiftRaw x i‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      simp [forwardShiftRaw]
    rw [h0, sub_zero]
    exact lp.hasSum_norm hq x
  have hsum : HasSum (fun n : ℕ ↦ ‖forwardShiftRaw x n‖ ^ (2 : ℝ≥0∞).toReal)
      (‖x‖ ^ (2 : ℝ≥0∞).toReal) :=
    (hasSum_nat_add_iff' 1).mp hsub
  exact (_root_.memℓp_gen_iff hq).2 hsum.summable

/-- The unilateral forward shift $(x_0, x_1, \dots) \mapsto (0, x_0, x_1, \dots)$ on
$\ell^2(\mathbb{N})$. -/
def forwardShiftL2 (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨forwardShiftRaw x, memℓp_forwardShiftRaw x⟩

/-- Definitional unfolding of `forwardShiftL2`. -/
theorem forwardShiftL2_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (forwardShiftL2 x : ℕ → ℝ) = forwardShiftRaw x := rfl

/-- Coordinate evaluation of `forwardShiftL2`. -/
@[simp, grind =] theorem forwardShiftL2_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    forwardShiftL2 x n = forwardShiftRaw x n := rfl

/-- Evaluation of `forwardShiftL2` at index $0$. -/
theorem forwardShiftL2_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    forwardShiftL2 x 0 = 0 := rfl

/-- Evaluation of `forwardShiftL2` at successor index $n + 1$. -/
theorem forwardShiftL2_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    forwardShiftL2 x (n + 1) = x n := rfl

/-- `forwardShiftL2` preserves the $\ell^2$ norm. -/
theorem norm_forwardShiftL2 (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖forwardShiftL2 x‖ = ‖x‖ := by
  have hq : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 : HasSum (fun n : ℕ ↦ ‖forwardShiftL2 x n‖ ^ (2 : ℝ≥0∞).toReal)
      (‖forwardShiftL2 x‖ ^ (2 : ℝ≥0∞).toReal) :=
    lp.hasSum_norm hq (forwardShiftL2 x)
  have hsub : HasSum (fun n : ℕ ↦ ‖forwardShiftL2 x (n + 1)‖ ^ (2 : ℝ≥0∞).toReal)
      (‖x‖ ^ (2 : ℝ≥0∞).toReal -
        ∑ i ∈ Finset.range 1, ‖forwardShiftL2 x i‖ ^ (2 : ℝ≥0∞).toReal) := by
    have h0 : ∑ i ∈ Finset.range 1, ‖forwardShiftL2 x i‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      simp [forwardShiftRaw]
    rw [h0, sub_zero]
    exact lp.hasSum_norm hq x
  have h2 : HasSum (fun n : ℕ ↦ ‖forwardShiftL2 x n‖ ^ (2 : ℝ≥0∞).toReal)
      (‖x‖ ^ (2 : ℝ≥0∞).toReal) :=
    (hasSum_nat_add_iff' 1).mp hsub
  exact (Real.rpow_left_inj (lp.norm_nonneg' _) (lp.norm_nonneg' _) hq.ne').mp (h1.unique h2)

/-- $0$ is the unique fixed point of `forwardShiftL2` in $\ell^2(\mathbb{N})$. -/
theorem existsUnique_fixedPt_forwardShiftL2 :
    ∃! z : lp (fun _ : ℕ ↦ ℝ) 2, forwardShiftL2 z = z := by
  refine ⟨0, ?_, ?_⟩
  · ext n
    cases n <;> simp [forwardShiftRaw]
  · intro z hz
    ext n
    induction n with
    | zero =>
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) hz
      simpa only [forwardShiftL2_apply_zero, lp.coeFn_zero, Pi.zero_apply] using h0.symm
    | succ k ih =>
      have hk := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f (k + 1)) hz
      simpa only [forwardShiftL2_apply_succ, ih, lp.coeFn_zero, Pi.zero_apply] using hk.symm

/-- Every radial metric functional `lp.lpRadialMetricFunctional 2 0 c` is invariant under
`forwardShiftL2`. -/
theorem lpRadialMetricFunctional_two_zero_invariant (c : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp.lpRadialMetricFunctional 2 0 c (forwardShiftL2 x) =
      lp.lpRadialMetricFunctional 2 0 c x := by
  rw [lp.lpRadialMetricFunctional_apply, lp.lpRadialMetricFunctional_apply, sub_zero, sub_zero,
    norm_forwardShiftL2]

private lemma norm_sub_single_lp_two_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) (c : ℝ) :
    ‖x - lp.single (E := fun _ : ℕ ↦ ℝ) 2 n c‖ ^ 2 = ‖x‖ ^ 2 + |x n - c| ^ 2 - |x n| ^ 2 := by
  have hq : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 : HasSum (fun k : ℕ ↦ |x k - lp.single (E := fun _ : ℕ ↦ ℝ) 2 n c k| ^ 2)
      (‖x - lp.single (E := fun _ : ℕ ↦ ℝ) 2 n c‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, lp.coeFn_sub,
      Pi.sub_apply] using lp.hasSum_norm hq (x - lp.single (E := fun _ : ℕ ↦ ℝ) 2 n c)
  have h2 : HasSum (fun k : ℕ ↦ |x k| ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] using
      lp.hasSum_norm hq x
  have hsub := h1.sub h2
  have htsum : ∑' k : ℕ, (|x k - lp.single (E := fun _ : ℕ ↦ ℝ) 2 n c k| ^ 2 - |x k| ^ 2) =
      |x n - c| ^ 2 - |x n| ^ 2 := by
    rw [tsum_eq_single n]
    · simp
    · intro k hk
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 n c hk, sub_zero, sub_self]
  linarith [hsub.tsum_eq]

/-- For every $c \ge 0$, `lp.lpRadialMetricFunctional 2 0 c` belongs to
`Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 2)`. -/
theorem lpRadialMetricFunctional_two_zero_mem_metricFunctionalSpace {c : ℝ} (hc : 0 ≤ c) :
    lp.lpRadialMetricFunctional 2 0 c ∈
      Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 2) := by
  let w : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n c
  have hlim : Tendsto (fun n ↦ Metric.metricFunctional 0 (w n)) atTop
      (𝓝 (lp.lpRadialMetricFunctional 2 0 c)) := by
    rw [tendsto_pi_nhds]
    intro x
    have hq : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hx_sum : Summable (fun n : ℕ ↦ |x n| ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] using
        (lp.hasSum_norm hq x).summable
    have hx_lim : Tendsto (fun n : ℕ ↦ |x n|) atTop (𝓝 0) := by
      have hsq := hx_sum.tendsto_atTop_zero
      rw [Metric.tendsto_atTop] at hsq ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hnn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hnn
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have hx0 : Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hx_lim
    have hsq_lim : Tendsto (fun n : ℕ ↦ ‖x - w n‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2 + c ^ 2)) := by
      have hsub_sq : Tendsto (fun n : ℕ ↦ |x n - c| ^ 2) atTop (𝓝 (c ^ 2)) := by
        have h1 := (hx0.sub_const c).abs.pow 2
        rwa [zero_sub, abs_neg, abs_of_nonneg hc] at h1
      have h1 : Tendsto (fun n : ℕ ↦ ‖x‖ ^ 2 + |x n - c| ^ 2 - |x n| ^ 2) atTop
          (𝓝 (‖x‖ ^ 2 + c ^ 2 - 0)) :=
        (tendsto_const_nhds.add hsub_sq).sub (hx_sum.tendsto_atTop_zero)
      rw [sub_zero] at h1
      exact h1.congr fun n ↦ (norm_sub_single_lp_two_sq x n c).symm
    have hnorm_lim : Tendsto (fun n ↦ ‖x - w n‖ - c) atTop
        (𝓝 (lp.lpRadialMetricFunctional 2 0 c x)) := by
      have h1 := (hsq_lim.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).sub_const c
      have heq : (‖x‖ ^ 2 + c ^ 2) ^ (1 / (2 : ℝ)) - c =
          lp.lpRadialMetricFunctional 2 0 c x := by
        rw [lp.lpRadialMetricFunctional_apply, sub_zero, lp.norm_zero, ENNReal.toReal_ofNat,
          Real.zero_rpow two_ne_zero, sub_zero, ← Real.rpow_natCast]
        norm_num
      rw [heq] at h1
      refine h1.congr fun n ↦ ?_
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (lp.norm_nonneg' _)]
      norm_num
    have hwn : ∀ n : ℕ, ‖w n‖ = c := fun n ↦ by
      dsimp only [w]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs, abs_of_nonneg hc]
    refine hnorm_lim.congr fun n ↦ ?_
    rw [Metric.metricFunctional_apply, dist_eq_norm x _, dist_zero_left, hwn n]
  exact Metric.mem_metricFunctionalSpace_iff.mpr
    (mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ⟨w n, rfl⟩))

end SectionFourZero

/-! ### Section 4.1: Zero-free property, unique minimizer property, and `ℓᵖ` direct sums -/

section SectionFourOne

/-- A pseudometric space $X$ has the *zero-free property* ($\mathrm{ZFP}$) if no metric functional
in `Metric.MetricFunctionalSpace o` vanishes identically on $X$. -/
abbrev HasZeroFreeProperty (X : Type*) [PseudoMetricSpace X] : Prop :=
  Metric.HasZeroFreeProperty X

/-- Definitional unfolding of `HasZeroFreeProperty`. -/
theorem hasZeroFreeProperty_def (X : Type*) [PseudoMetricSpace X] :
    HasZeroFreeProperty X =
      (∀ o : X, ∀ h ∈ Metric.MetricFunctionalSpace o, ∃ x : X, h x ≠ 0) := rfl

/-- Logical characterization of `HasZeroFreeProperty`. -/
@[grind =] theorem hasZeroFreeProperty_iff (X : Type*) [PseudoMetricSpace X] :
    HasZeroFreeProperty X ↔
      ∀ o : X, ∀ h ∈ Metric.MetricFunctionalSpace o, ∃ x : X, h x ≠ 0 := Iff.rfl

/-- A pseudometric space $X$ has the *unique minimizer property* ($\mathrm{UMP}$) if every metric
functional in `Metric.MetricFunctionalSpace o` attains a strict global minimum on $X$. -/
abbrev HasUniqueMinimizerProperty (X : Type*) [PseudoMetricSpace X] : Prop :=
  Metric.HasUniqueMinimizerProperty X

/-- Definitional unfolding of `HasUniqueMinimizerProperty`. -/
theorem hasUniqueMinimizerProperty_def (X : Type*) [PseudoMetricSpace X] :
    HasUniqueMinimizerProperty X =
      (∀ o : X, ∀ h ∈ Metric.MetricFunctionalSpace o,
        ∃ a : X, ∀ x : X, x ≠ a → h a < h x) := rfl

/-- Logical characterization of `HasUniqueMinimizerProperty`. -/
@[grind =] theorem hasUniqueMinimizerProperty_iff (X : Type*) [PseudoMetricSpace X] :
    HasUniqueMinimizerProperty X ↔
      ∀ o : X, ∀ h ∈ Metric.MetricFunctionalSpace o,
        ∃ a : X, ∀ x : X, x ≠ a → h a < h x := Iff.rfl

/-- On any nontrivial pseudometric space, $\mathrm{UMP}$ implies $\mathrm{ZFP}$. -/
theorem ump_implies_zfp {X : Type*} [PseudoMetricSpace X] [Nontrivial X]
    (hump : HasUniqueMinimizerProperty X) : HasZeroFreeProperty X :=
  Metric.HasUniqueMinimizerProperty.hasZeroFreeProperty hump

/-- A one-point space satisfies $\mathrm{UMP}$ vacuously while failing $\mathrm{ZFP}$. -/
theorem unit_ump_and_not_zfp :
    HasUniqueMinimizerProperty Unit ∧ ¬ Metric.HasZeroFreeProperty Unit := by
  refine ⟨?_, ?_⟩
  · intro o _ _
    exact ⟨(), fun x hx ↦ absurd (Subsingleton.elim x ()) hx⟩
  · intro hzfp
    obtain ⟨x, hx⟩ := hzfp () (Metric.metricFunctional () ())
      (Metric.metricFunctional_mem_metricFunctionalSpace () ())
    rw [Subsingleton.elim x (), Metric.metricFunctional_apply, sub_self] at hx
    exact hx rfl

/-- The $\ell^p$ direct sum $A \oplus_p B$ of two spaces $A$ and $B$ for $p \in [1, \infty]$. -/
@[ext]
structure LpSum (p : ℝ≥0∞) (A B : Type*) where
  /-- First coordinate in `A`. -/
  fst : A
  /-- Second coordinate in `B`. -/
  snd : B

private noncomputable def pairVec (p : ℝ≥0∞) (a b : ℝ) : PiLp p (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp p ![a, b]

@[simp] private lemma pairVec_zero (p : ℝ≥0∞) (a b : ℝ) : pairVec p a b 0 = a := rfl

@[simp] private lemma pairVec_one (p : ℝ≥0∞) (a b : ℝ) : pairVec p a b 1 = b := rfl

private lemma norm_pairVec_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖pairVec p a b‖ =
      if p = ∞ then max a b else (a ^ p.toReal + b ^ p.toReal) ^ (1 / p.toReal) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [ite_eq_left rfl, PiLp.norm_eq_ciSup]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun i ↦ ?_
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Real.norm_eq_abs, pairVec_zero, abs_of_nonneg ha]
        exact le_max_left a b
      · simp only [Fin.mk_one, Fin.isValue, Real.norm_eq_abs, pairVec_one, abs_of_nonneg hb]
        exact le_max_right a b
    · have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ ‖pairVec ⊤ a b i‖) :=
        (Set.finite_range _).bddAbove
      refine max_le ?_ ?_
      · have h0 := le_ciSup hbdd 0
        simpa only [Fin.isValue, Real.norm_eq_abs, pairVec_zero, abs_of_nonneg ha] using h0
      · have h1 := le_ciSup hbdd 1
        simpa only [Fin.isValue, Real.norm_eq_abs, pairVec_one, abs_of_nonneg hb] using h1
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [ite_eq_right hp_top, PiLp.norm_eq_sum hq, Fin.sum_univ_two]
    simp only [Fin.isValue, Real.norm_eq_abs, pairVec_zero, abs_of_nonneg ha, pairVec_one,
      abs_of_nonneg hb]

private lemma norm_pairVec_mono {p : ℝ≥0∞} [Fact (1 ≤ p)] {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    ‖pairVec p a₁ b₁‖ ≤ ‖pairVec p a₂ b₂‖ := by
  have ha₂ : 0 ≤ a₂ := ha₁.trans ha
  have hb₂ : 0 ≤ b₂ := hb₁.trans hb
  rw [norm_pairVec_eq ha₁ hb₁, norm_pairVec_eq ha₂ hb₂]
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp only [↓reduceIte]
    exact max_le_max ha hb
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    simp only [hp_top, ↓reduceIte]
    gcongr

private lemma pairVec_add (p : ℝ≥0∞) (a₁ a₂ b₁ b₂ : ℝ) :
    pairVec p a₁ b₁ + pairVec p a₂ b₂ = pairVec p (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i <;> rfl

noncomputable instance instPseudoMetricSpaceLpSum (p : ℝ≥0∞) (A B : Type*)
    [PseudoMetricSpace A] [PseudoMetricSpace B] [Fact (1 ≤ p)] :
    PseudoMetricSpace (LpSum p A B) where
  dist x y :=
    if p = ∞ then max (dist x.fst y.fst) (dist x.snd y.snd)
    else (dist x.fst y.fst ^ p.toReal + dist x.snd y.snd ^ p.toReal) ^ (1 / p.toReal)
  dist_self x := by
    rw [← norm_pairVec_eq dist_nonneg dist_nonneg, dist_self, dist_self]
    have h0 : pairVec p 0 0 = 0 := by
      ext i
      fin_cases i <;> rfl
    rw [h0, norm_zero]
  dist_comm x y := by
    rw [dist_comm x.fst y.fst, dist_comm x.snd y.snd]
  dist_triangle x y z := by
    rw [← norm_pairVec_eq dist_nonneg dist_nonneg,
      ← norm_pairVec_eq dist_nonneg dist_nonneg,
      ← norm_pairVec_eq dist_nonneg dist_nonneg]
    calc ‖pairVec p (dist x.fst z.fst) (dist x.snd z.snd)‖
        ≤ ‖pairVec p (dist x.fst y.fst + dist y.fst z.fst)
            (dist x.snd y.snd + dist y.snd z.snd)‖ :=
          norm_pairVec_mono dist_nonneg (dist_triangle x.fst y.fst z.fst)
            dist_nonneg (dist_triangle x.snd y.snd z.snd)
      _ = ‖pairVec p (dist x.fst y.fst) (dist x.snd y.snd) +
            pairVec p (dist y.fst z.fst) (dist y.snd z.snd)‖ := by
          rw [pairVec_add]
      _ ≤ ‖pairVec p (dist x.fst y.fst) (dist x.snd y.snd)‖ +
            ‖pairVec p (dist y.fst z.fst) (dist y.snd z.snd)‖ :=
          norm_add_le _ _

private lemma lpSum_dist_def {p : ℝ≥0∞} {A B : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] [Fact (1 ≤ p)] (x y : LpSum p A B) :
    dist x y =
      if p = ∞ then max (dist x.fst y.fst) (dist x.snd y.snd)
      else (dist x.fst y.fst ^ p.toReal + dist x.snd y.snd ^ p.toReal) ^ (1 / p.toReal) :=
  rfl

noncomputable instance instMetricSpaceLpSum (p : ℝ≥0∞) (A B : Type*)
    [MetricSpace A] [MetricSpace B] [Fact (1 ≤ p)] :
    MetricSpace (LpSum p A B) :=
  { instPseudoMetricSpaceLpSum p A B with
    eq_of_dist_eq_zero := by
      intro x y h
      rw [lpSum_dist_def, ← norm_pairVec_eq dist_nonneg dist_nonneg, norm_eq_zero] at h
      have h1 : dist x.fst y.fst = 0 := congrArg (fun v : PiLp p (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h
      have h2 : dist x.snd y.snd = 0 := congrArg (fun v : PiLp p (fun _ : Fin 2 ↦ ℝ) ↦ v 1) h
      exact LpSum.ext (eq_of_dist_eq_zero h1) (eq_of_dist_eq_zero h2) }

/-- Distance formula on `LpSum p A B` for $1 \le p < \infty$. -/
theorem lpSum_dist_eq_of_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {A B : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] (x y : LpSum p A B) :
    dist x y = (dist x.fst y.fst ^ p.toReal + dist x.snd y.snd ^ p.toReal) ^ (1 / p.toReal) := by
  rw [lpSum_dist_def, ite_eq_right hp_top]

/-- Distance formula on `LpSum ⊤ A B`. -/
theorem lpSum_dist_eq_top {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (x y : LpSum ⊤ A B) :
    dist x y = max (dist x.fst y.fst) (dist x.snd y.snd) :=
  rfl

private lemma lpSum_one_dist_eq {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (x y : LpSum 1 A B) :
    dist x y = dist x.fst y.fst + dist x.snd y.snd := by
  rw [lpSum_dist_eq_of_ne_top ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]

private lemma metricFunctional_lpSum_one_apply {A B : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] (a₀ w : A) (b₀ z : B) (x : LpSum 1 A B) :
    Metric.metricFunctional (⟨a₀, b₀⟩ : LpSum 1 A B) ⟨w, z⟩ x =
      Metric.metricFunctional a₀ w x.fst + Metric.metricFunctional b₀ z x.snd := by
  rw [Metric.metricFunctional_apply, Metric.metricFunctional_apply, Metric.metricFunctional_apply,
    lpSum_one_dist_eq, lpSum_one_dist_eq]
  ring

/-- **Metric functionals on $A \oplus_1 B$**: a functional $h : A \oplus_1 B \to \mathbb{R}$
belongs to `Metric.MetricFunctionalSpace ⟨a₀, b₀⟩` if and only if there exist
$h_A \in \mathrm{MetricFunctionalSpace}\ a_0$ and $h_B \in \mathrm{MetricFunctionalSpace}\ b_0$
such that $h(a, b) = h_A(a) + h_B(b)$ for all $(a, b) \in A \oplus_1 B$. -/
theorem mem_metricFunctionalSpace_lpSum_one_iff {A B : Type*}
    [MetricSpace A] [MetricSpace B] (a₀ : A) (b₀ : B) {h : LpSum 1 A B → ℝ} :
    h ∈ Metric.MetricFunctionalSpace (⟨a₀, b₀⟩ : LpSum 1 A B) ↔
      ∃ hA ∈ Metric.MetricFunctionalSpace a₀, ∃ hB ∈ Metric.MetricFunctionalSpace b₀,
        ∀ x : LpSum 1 A B, h x = hA x.fst + hB x.snd := by
  constructor
  · intro hh
    let hA : A → ℝ := fun a ↦ h ⟨a, b₀⟩
    let hB : B → ℝ := fun b ↦ h ⟨a₀, b⟩
    have hhA : hA ∈ Metric.MetricFunctionalSpace a₀ := by
      let πA : (LpSum 1 A B → ℝ) → (A → ℝ) := fun f a ↦ f ⟨a, b₀⟩
      have hcont : Continuous πA :=
        continuous_pi fun a ↦ continuous_apply (⟨a, b₀⟩ : LpSum 1 A B)
      have himg : πA '' Set.range (Metric.metricFunctional (⟨a₀, b₀⟩ : LpSum 1 A B)) ⊆
          Set.range (Metric.metricFunctional a₀) := by
        rintro _ ⟨_, ⟨⟨w, z⟩, rfl⟩, rfl⟩
        refine ⟨w, funext fun a ↦ ?_⟩
        simp only [πA, metricFunctional_lpSum_one_apply, Metric.metricFunctional_apply_base,
          add_zero]
      exact Metric.mem_metricFunctionalSpace_iff.mpr
        ((closure_mono himg) (image_closure_subset_closure_image hcont
          ⟨h, Metric.mem_metricFunctionalSpace_iff.mp hh, rfl⟩))
    have hhB : hB ∈ Metric.MetricFunctionalSpace b₀ := by
      let πB : (LpSum 1 A B → ℝ) → (B → ℝ) := fun f b ↦ f ⟨a₀, b⟩
      have hcont : Continuous πB :=
        continuous_pi fun b ↦ continuous_apply (⟨a₀, b⟩ : LpSum 1 A B)
      have himg : πB '' Set.range (Metric.metricFunctional (⟨a₀, b₀⟩ : LpSum 1 A B)) ⊆
          Set.range (Metric.metricFunctional b₀) := by
        rintro _ ⟨_, ⟨⟨w, z⟩, rfl⟩, rfl⟩
        refine ⟨z, funext fun b ↦ ?_⟩
        simp only [πB, metricFunctional_lpSum_one_apply, Metric.metricFunctional_apply_base,
          zero_add]
      exact Metric.mem_metricFunctionalSpace_iff.mpr
        ((closure_mono himg) (image_closure_subset_closure_image hcont
          ⟨h, Metric.mem_metricFunctionalSpace_iff.mp hh, rfl⟩))
    refine ⟨hA, hhA, hB, hhB, fun ⟨a, b⟩ ↦ ?_⟩
    have hcl : IsClosed
        {f : LpSum 1 A B → ℝ |
          f (⟨a, b⟩ : LpSum 1 A B) =
            f (⟨a, b₀⟩ : LpSum 1 A B) + f (⟨a₀, b⟩ : LpSum 1 A B)} :=
      isClosed_eq (continuous_apply (⟨a, b⟩ : LpSum 1 A B))
        ((continuous_apply (⟨a, b₀⟩ : LpSum 1 A B)).add
          (continuous_apply (⟨a₀, b⟩ : LpSum 1 A B)))
    have hsub : Set.range (Metric.metricFunctional (⟨a₀, b₀⟩ : LpSum 1 A B)) ⊆
        {f : LpSum 1 A B → ℝ |
          f (⟨a, b⟩ : LpSum 1 A B) =
            f (⟨a, b₀⟩ : LpSum 1 A B) + f (⟨a₀, b⟩ : LpSum 1 A B)} := by
      rintro _ ⟨⟨w, z⟩, rfl⟩
      simp only [Set.mem_ofPred_eq, metricFunctional_lpSum_one_apply,
        Metric.metricFunctional_apply_base, add_zero, zero_add]
    exact closure_minimal hsub hcl (Metric.mem_metricFunctionalSpace_iff.mp hh)
  · rintro ⟨hA, hhA, hB, hhB, heq⟩
    have hfn : h = fun x : LpSum 1 A B ↦ hA x.fst + hB x.snd := funext heq
    rw [hfn]
    let Φ : (A → ℝ) × (B → ℝ) → (LpSum 1 A B → ℝ) := fun fg x ↦ fg.1 x.fst + fg.2 x.snd
    have hcont : Continuous Φ :=
      continuous_pi fun x ↦
        ((continuous_apply x.fst).comp continuous_fst).add
          ((continuous_apply x.snd).comp continuous_snd)
    have hmem : (hA, hB) ∈
        closure (Set.range (Metric.metricFunctional a₀) ×ˢ
          Set.range (Metric.metricFunctional b₀)) := by
      rw [closure_prod_eq]
      exact ⟨Metric.mem_metricFunctionalSpace_iff.mp hhA,
        Metric.mem_metricFunctionalSpace_iff.mp hhB⟩
    have himg : Φ '' (Set.range (Metric.metricFunctional a₀) ×ˢ
        Set.range (Metric.metricFunctional b₀)) ⊆
        Set.range (Metric.metricFunctional (⟨a₀, b₀⟩ : LpSum 1 A B)) := by
      rintro _ ⟨⟨_, _⟩, ⟨⟨w, rfl⟩, ⟨z, rfl⟩⟩, rfl⟩
      exact ⟨⟨w, z⟩, funext fun x ↦ metricFunctional_lpSum_one_apply a₀ w b₀ z x⟩
    exact Metric.mem_metricFunctionalSpace_iff.mpr
      ((closure_mono himg) (image_closure_subset_closure_image hcont ⟨(hA, hB), hmem, rfl⟩))

/-- **Zero-free property on $A \oplus_1 B$**: $A \oplus_1 B$ has $\mathrm{ZFP}$ if and only if
at least one of $A$ or $B$ has $\mathrm{ZFP}$. -/
theorem hasZeroFreeProperty_lpSum_one_iff {A B : Type*} [MetricSpace A] [MetricSpace B] :
    Metric.HasZeroFreeProperty (LpSum 1 A B) ↔
      Metric.HasZeroFreeProperty A ∨ Metric.HasZeroFreeProperty B := by
  by_cases hA : Nonempty A
  · by_cases hB : Nonempty B
    · obtain ⟨a₀⟩ := hA
      obtain ⟨b₀⟩ := hB
      have : Nonempty (LpSum 1 A B) := ⟨⟨a₀, b₀⟩⟩
      rw [Metric.hasZeroFreeProperty_iff_exists_basepoint]
      constructor
      · intro ⟨⟨a₁, b₁⟩, h1⟩
        by_contra hnone
        push Not at hnone
        obtain ⟨hA_not, hB_not⟩ := hnone
        rw [Metric.hasZeroFreeProperty_iff] at hA_not hB_not
        push Not at hA_not hB_not
        obtain ⟨a₂, hA_fn, hhA, ha_zero⟩ := hA_not
        obtain ⟨b₂, hB_fn, hhB, hb_zero⟩ := hB_not
        have hhA' : (fun a ↦ hA_fn a - hA_fn a₁) ∈ Metric.MetricFunctionalSpace a₁ :=
          Metric.shift_mem_metricFunctionalSpace hhA
        have hhB' : (fun b ↦ hB_fn b - hB_fn b₁) ∈ Metric.MetricFunctionalSpace b₁ :=
          Metric.shift_mem_metricFunctionalSpace hhB
        have hmem : (fun x : LpSum 1 A B ↦
            (hA_fn x.fst - hA_fn a₁) + (hB_fn x.snd - hB_fn b₁)) ∈
            Metric.MetricFunctionalSpace (⟨a₁, b₁⟩ : LpSum 1 A B) :=
          (mem_metricFunctionalSpace_lpSum_one_iff a₁ b₁).mpr
            ⟨_, hhA', _, hhB', fun _ ↦ rfl⟩
        obtain ⟨x, hx⟩ := h1 _ hmem
        rw [ha_zero x.fst, ha_zero a₁, hb_zero x.snd, hb_zero b₁, sub_self, add_zero] at hx
        exact hx rfl
      · rintro (hzA | hzB)
        · refine ⟨⟨a₀, b₀⟩, fun h hh ↦ ?_⟩
          obtain ⟨hA_fn, hhA, hB_fn, hhB, heq⟩ :=
            (mem_metricFunctionalSpace_lpSum_one_iff a₀ b₀).mp hh
          obtain ⟨a, ha⟩ := hzA a₀ hA_fn hhA
          refine ⟨⟨a, b₀⟩, ?_⟩
          rw [heq ⟨a, b₀⟩, Metric.apply_base_of_mem_metricFunctionalSpace hhB, add_zero]
          exact ha
        · refine ⟨⟨a₀, b₀⟩, fun h hh ↦ ?_⟩
          obtain ⟨hA_fn, hhA, hB_fn, hhB, heq⟩ :=
            (mem_metricFunctionalSpace_lpSum_one_iff a₀ b₀).mp hh
          obtain ⟨b, hb⟩ := hzB b₀ hB_fn hhB
          refine ⟨⟨a₀, b⟩, ?_⟩
          rw [heq ⟨a₀, b⟩, Metric.apply_base_of_mem_metricFunctionalSpace hhA, zero_add]
          exact hb
    · rw [not_nonempty_iff] at hB
      have hAB : IsEmpty (LpSum 1 A B) := ⟨fun x ↦ hB.false x.snd⟩
      simp [Metric.hasZeroFreeProperty_iff]
  · rw [not_nonempty_iff] at hA
    have hAB : IsEmpty (LpSum 1 A B) := ⟨fun x ↦ hA.false x.fst⟩
    simp [Metric.hasZeroFreeProperty_iff]

/-- **Unique minimizer property on $A \oplus_1 B$**: for nonempty metric spaces $A$ and $B$,
$A \oplus_1 B$ has $\mathrm{UMP}$ if and only if both $A$ and $B$ have $\mathrm{UMP}$. -/
theorem hasUniqueMinimizerProperty_lpSum_one_iff {A B : Type*}
    [MetricSpace A] [MetricSpace B] [Nonempty A] [Nonempty B] :
    Metric.HasUniqueMinimizerProperty (LpSum 1 A B) ↔
      Metric.HasUniqueMinimizerProperty A ∧ Metric.HasUniqueMinimizerProperty B := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  constructor
  · intro hump
    refine ⟨?_, ?_⟩
    · intro a₁ hA hhA
      let hB : B → ℝ := Metric.metricFunctional b₀ b₀
      have hhB : hB ∈ Metric.MetricFunctionalSpace b₀ :=
        Metric.metricFunctional_mem_metricFunctionalSpace b₀ b₀
      have hmem : (fun x : LpSum 1 A B ↦ hA x.fst + hB x.snd) ∈
          Metric.MetricFunctionalSpace (⟨a₁, b₀⟩ : LpSum 1 A B) :=
        (mem_metricFunctionalSpace_lpSum_one_iff a₁ b₀).mpr ⟨hA, hhA, hB, hhB, fun _ ↦ rfl⟩
      obtain ⟨⟨a₂, b₂⟩, hmin⟩ := hump ⟨a₁, b₀⟩ _ hmem
      refine ⟨a₂, fun a ha ↦ ?_⟩
      have hne : (⟨a, b₂⟩ : LpSum 1 A B) ≠ ⟨a₂, b₂⟩ := fun heq ↦ ha (congrArg LpSum.fst heq)
      have hlt := hmin ⟨a, b₂⟩ hne
      dsimp only at hlt
      linarith
    · intro b₁ hB hhB
      let hA : A → ℝ := Metric.metricFunctional a₀ a₀
      have hhA : hA ∈ Metric.MetricFunctionalSpace a₀ :=
        Metric.metricFunctional_mem_metricFunctionalSpace a₀ a₀
      have hmem : (fun x : LpSum 1 A B ↦ hA x.fst + hB x.snd) ∈
          Metric.MetricFunctionalSpace (⟨a₀, b₁⟩ : LpSum 1 A B) :=
        (mem_metricFunctionalSpace_lpSum_one_iff a₀ b₁).mpr ⟨hA, hhA, hB, hhB, fun _ ↦ rfl⟩
      obtain ⟨⟨a₂, b₂⟩, hmin⟩ := hump ⟨a₀, b₁⟩ _ hmem
      refine ⟨b₂, fun b hb ↦ ?_⟩
      have hne : (⟨a₂, b⟩ : LpSum 1 A B) ≠ ⟨a₂, b₂⟩ := fun heq ↦ hb (congrArg LpSum.snd heq)
      have hlt := hmin ⟨a₂, b⟩ hne
      dsimp only at hlt
      linarith
  · rintro ⟨humpA, humpB⟩ ⟨a₁, b₁⟩ h hh
    obtain ⟨hA, hhA, hB, hhB, heq⟩ :=
      (mem_metricFunctionalSpace_lpSum_one_iff a₁ b₁).mp hh
    obtain ⟨a₂, ha₂⟩ := humpA a₁ hA hhA
    obtain ⟨b₂, hb₂⟩ := humpB b₁ hB hhB
    refine ⟨⟨a₂, b₂⟩, fun ⟨a, b⟩ hne ↦ ?_⟩
    rw [heq ⟨a₂, b₂⟩, heq ⟨a, b⟩]
    have ha_le : hA a₂ ≤ hA a := by
      by_cases ha : a = a₂
      · rw [ha]
      · exact (ha₂ a ha).le
    have hb_le : hB b₂ ≤ hB b := by
      by_cases hb : b = b₂
      · rw [hb]
      · exact (hb₂ b hb).le
    by_cases ha : a = a₂
    · have hb : b ≠ b₂ := fun hb_eq ↦ hne (LpSum.ext ha hb_eq)
      linarith [hb₂ b hb]
    · linarith [ha₂ a ha]

private lemma tendsto_rpow_add_rpow_sub_self {q : ℝ} (hq : 1 < q) (α : ℝ) (hα : 0 ≤ α)
    {β : ℕ → ℝ} (hβ_nonneg : ∀ n, 0 ≤ β n) (hβ_lim : Tendsto β atTop atTop) :
    Tendsto (fun n ↦ (β n ^ q + α ^ q) ^ (1 / q) - β n) atTop (𝓝 0) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hβ_lim.eventually_ge_atTop (max 1 ((α ^ q / (q * (ε / 2))) ^ (1 / (q - 1)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hβ1 : 1 ≤ β n := (le_max_left _ _).trans (hN n hn)
  have hβ_pos : 0 < β n := zero_lt_one.trans_le hβ1
  have hβ_pow : (α ^ q / (q * (ε / 2))) ^ (1 / (q - 1)) ≤ β n :=
    (le_max_right _ _).trans (hN n hn)
  have hα_le : α ^ q ≤ q * (ε / 2) * β n ^ (q - 1) := by
    have hq_pos : 0 < q * (ε / 2) := by positivity
    have hnonneg : 0 ≤ α ^ q / (q * (ε / 2)) :=
      div_nonneg (Real.rpow_nonneg hα q) hq_pos.le
    have h1 : α ^ q / (q * (ε / 2)) ≤ β n ^ (q - 1) := by
      calc α ^ q / (q * (ε / 2))
          = ((α ^ q / (q * (ε / 2))) ^ (1 / (q - 1))) ^ (q - 1) := by
            rw [one_div, Real.rpow_inv_rpow hnonneg hq1.ne']
        _ ≤ β n ^ (q - 1) := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hβ_pow hq1.le
    rw [div_le_iff₀ hq_pos] at h1
    linarith
  have hbern : 1 + q * ((ε / 2) / β n) ≤ (1 + (ε / 2) / β n) ^ q :=
    one_add_mul_self_le_rpow_one_add (by linarith [div_nonneg (half_pos hε).le hβ_pos.le]) hq.le
  have hmul : β n ^ q * (1 + q * ((ε / 2) / β n)) ≤ (β n + ε / 2) ^ q := by
    have h1 : β n ^ q * (1 + q * ((ε / 2) / β n)) ≤ β n ^ q * (1 + (ε / 2) / β n) ^ q :=
      mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg (hβ_nonneg n) q)
    have h2 : β n ^ q * (1 + (ε / 2) / β n) ^ q = (β n + ε / 2) ^ q := by
      have hpos1 : 0 ≤ 1 + (ε / 2) / β n :=
        add_nonneg zero_le_one (div_nonneg (half_pos hε).le hβ_pos.le)
      rw [← Real.mul_rpow (hβ_nonneg n) hpos1]
      congr 1
      field_simp [hβ_pos.ne']
    exact h1.trans_eq h2
  have hpow_eq : β n ^ q * (1 + q * ((ε / 2) / β n)) = β n ^ q + q * (ε / 2) * β n ^ (q - 1) := by
    have hsplit : β n ^ q = β n ^ (q - 1) * β n := by
      rw [← Real.rpow_add_one hβ_pos.ne', sub_add_cancel]
    calc β n ^ q * (1 + q * ((ε / 2) / β n))
        = β n ^ q + β n ^ q * (q * ((ε / 2) / β n)) := by rw [mul_add, mul_one]
      _ = β n ^ q + (β n ^ (q - 1) * β n) * (q * ((ε / 2) / β n)) := by
            conv_lhs => rhs; lhs; rw [hsplit]
      _ = β n ^ q + q * (ε / 2) * β n ^ (q - 1) := by
            field_simp [hβ_pos.ne']
  have hupper_pow : β n ^ q + α ^ q ≤ (β n + ε / 2) ^ q := by linarith
  have hlower_pow : β n ^ q ≤ β n ^ q + α ^ q :=
    le_add_of_nonneg_right (Real.rpow_nonneg hα q)
  have hlower : β n ≤ (β n ^ q + α ^ q) ^ (1 / q) := by
    calc β n = (β n ^ q) ^ (1 / q) := by
          rw [one_div, Real.rpow_rpow_inv (hβ_nonneg n) hq0.ne']
      _ ≤ (β n ^ q + α ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hβ_nonneg n) q) hlower_pow
            (one_div_nonneg.mpr hq0.le)
  have hupper : (β n ^ q + α ^ q) ^ (1 / q) ≤ β n + ε / 2 := by
    calc (β n ^ q + α ^ q) ^ (1 / q)
        ≤ ((β n + ε / 2) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow
            (add_nonneg (Real.rpow_nonneg (hβ_nonneg n) q) (Real.rpow_nonneg hα q))
            hupper_pow (one_div_nonneg.mpr hq0.le)
      _ = β n + ε / 2 := by
          rw [one_div, Real.rpow_rpow_inv (add_nonneg (hβ_nonneg n) (half_pos hε).le) hq0.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

/-- **Coordinate lift of unbounded limits in $A \oplus_p B$ ($1 < p \le \infty$)**: if $1 < p$ and
a sequence $(b_n)$ in $B$ satisfies $d_B(b_0, b_n) \to \infty$ with
$\mathbf{h}_{b_n}^B \to \mathbf{h}^B$ pointwise, then $(a, b) \mapsto \mathbf{h}^B(b)$ belongs to
`Metric.MetricFunctionalSpace (⟨a₀, b₀⟩ : LpSum p A B)`. -/
theorem lpSum_proj_snd_mem_metricFunctionalSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    {A B : Type*} [MetricSpace A] [MetricSpace B] (a₀ : A) (b₀ : B)
    {b : ℕ → B} {hB : B → ℝ}
    (hb_dist : Tendsto (fun n ↦ dist b₀ (b n)) atTop atTop)
    (hb_lim : Tendsto (fun n ↦ Metric.metricFunctional b₀ (b n)) atTop (𝓝 hB)) :
    (fun x : LpSum p A B ↦ hB x.snd) ∈
      Metric.MetricFunctionalSpace (⟨a₀, b₀⟩ : LpSum p A B) := by
  have hlim : Tendsto (fun n ↦ Metric.metricFunctional (⟨a₀, b₀⟩ : LpSum p A B) ⟨a₀, b n⟩)
      atTop (𝓝 (fun x : LpSum p A B ↦ hB x.snd)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨u, v⟩
    have hv_lim : Tendsto (fun n ↦ Metric.metricFunctional b₀ (b n) v) atTop (𝓝 (hB v)) :=
      (tendsto_pi_nhds.mp hb_lim) v
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · have hev : ∀ᶠ n : ℕ in atTop,
          Metric.metricFunctional (⟨a₀, b₀⟩ : LpSum ⊤ A B) ⟨a₀, b n⟩ ⟨u, v⟩ =
            Metric.metricFunctional b₀ (b n) v := by
        obtain ⟨N, hN⟩ :=
          eventually_atTop.mp (hb_dist.eventually_ge_atTop (dist u a₀ + dist v b₀))
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hγ : dist u a₀ + dist v b₀ ≤ dist b₀ (b n) := hN n hn
        have huv : dist u a₀ ≤ dist v (b n) := by
          linarith [dist_triangle b₀ v (b n), dist_comm b₀ v]
        rw [Metric.metricFunctional_apply, Metric.metricFunctional_apply, lpSum_dist_eq_top,
          lpSum_dist_eq_top, dist_self, max_eq_right dist_nonneg, max_eq_right huv]
      exact hv_lim.congr' (hev.mono fun _ h ↦ h.symm)
    · have hq : 1 < p.toReal := by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
      have hq0 : 0 < p.toReal := zero_lt_one.trans hq
      have hv_dist : Tendsto (fun n ↦ dist v (b n)) atTop atTop := by
        refine tendsto_atTop_mono (fun n ↦ ?_)
          (hb_dist.atTop_add (tendsto_const_nhds (x := -dist b₀ v)))
        linarith [dist_triangle b₀ v (b n), dist_comm b₀ v]
      have hdiff_lim : Tendsto
          (fun n ↦ (dist v (b n) ^ p.toReal + dist u a₀ ^ p.toReal) ^ (1 / p.toReal) -
            dist v (b n)) atTop (𝓝 0) :=
        tendsto_rpow_add_rpow_sub_self hq (dist u a₀) dist_nonneg (fun _ ↦ dist_nonneg) hv_dist
      have hsum_lim := hdiff_lim.add hv_lim
      rw [zero_add] at hsum_lim
      refine hsum_lim.congr fun n ↦ ?_
      rw [Metric.metricFunctional_apply, Metric.metricFunctional_apply,
        lpSum_dist_eq_of_ne_top hp_top, lpSum_dist_eq_of_ne_top hp_top, dist_self,
        Real.zero_rpow hq0.ne', zero_add, one_div, Real.rpow_rpow_inv dist_nonneg hq0.ne',
        ← one_div, add_comm (dist u a₀ ^ p.toReal)]
      ring
  exact Metric.mem_metricFunctionalSpace_iff.mpr
    (mem_closure_of_tendsto hlim
      (Eventually.of_forall fun n ↦ ⟨(⟨a₀, b n⟩ : LpSum p A B), rfl⟩))

/-- For $1 \le p \le \infty$, the $\ell^p$ direct sum
`LpSum p (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 2)` has the zero-free property if and only
if $p = 1$. -/
theorem hasZeroFreeProperty_l1_lpSum_l2_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Metric.HasZeroFreeProperty (LpSum p (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 2)) ↔
      p = 1 := by
  constructor
  · intro hzfp
    by_contra hp1
    have hlt : 1 < p := lt_of_le_of_ne (Fact.out : 1 ≤ p) (Ne.symm hp1)
    let b : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (n : ℝ)
    have hb_dist : Tendsto (fun n ↦ dist (0 : lp (fun _ : ℕ ↦ ℝ) 2) (b n)) atTop atTop := by
      have heq : (fun n : ℕ ↦ dist (0 : lp (fun _ : ℕ ↦ ℝ) 2) (b n)) = fun n : ℕ ↦ (n : ℝ) := by
        ext n
        simp [b, dist_eq_norm, lp.norm_single]
      rw [heq]
      exact tendsto_natCast_atTop_atTop
    have hb_lim : Tendsto (fun n ↦ Metric.metricFunctional (0 : lp (fun _ : ℕ ↦ ℝ) 2) (b n))
        atTop (𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro v
      simp only [Pi.zero_apply]
      have hq2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hv_sum : Summable (fun n : ℕ ↦ |v n| ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] using
          (lp.hasSum_norm hq2 v).summable
      have hv_lim : Tendsto (fun n : ℕ ↦ |v n|) atTop (𝓝 0) := by
        have hsq := hv_sum.tendsto_atTop_zero
        rw [Metric.tendsto_atTop] at hsq ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hnn := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hnn
        rw [Real.dist_eq, sub_zero]
        exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      have hbound_lim : Tendsto (fun n : ℕ ↦ ‖v‖ ^ 2 / (n : ℝ) + 2 * |v n|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ ‖v‖ ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun n : ℕ ↦ 2 * |v n|) atTop (𝓝 0) := by
          simpa only [mul_zero] using hv_lim.const_mul 2
        simpa only [add_zero] using h1.add h2
      rw [Metric.tendsto_atTop] at hbound_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hbound_lim ε hε
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hnn := hN n hnN
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hn_pos.le)
          (mul_nonneg zero_le_two (abs_nonneg _)))] at hnn
      have hbn : ‖b n‖ = (n : ℝ) := by
        dsimp only [b]
        rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs,
          abs_of_nonneg hn_pos.le]
      have hsq_diff : ‖v - b n‖ ^ 2 - (n : ℝ) ^ 2 = ‖v‖ ^ 2 - 2 * (n : ℝ) * v n := by
        rw [norm_sub_single_lp_two_sq]
        have habs1 : |v n - (n : ℝ)| ^ 2 = (v n - (n : ℝ)) ^ 2 := sq_abs _
        have habs2 : |v n| ^ 2 = v n ^ 2 := sq_abs _
        rw [habs1, habs2]
        ring
      have hle_abs : |‖v - b n‖ - (n : ℝ)| ≤ ‖v‖ ^ 2 / (n : ℝ) + 2 * |v n| := by
        have h1 : |‖v - b n‖ - (n : ℝ)| * (n : ℝ) ≤
            |‖v - b n‖ - (n : ℝ)| * (‖v - b n‖ + (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (lp.norm_nonneg' _)) (abs_nonneg _)
        have h2 : |‖v - b n‖ - (n : ℝ)| * (‖v - b n‖ + (n : ℝ)) =
            |‖v - b n‖ ^ 2 - (n : ℝ) ^ 2| := by
          rw [← abs_of_nonneg (add_nonneg (lp.norm_nonneg' _) hn_pos.le), ← abs_mul]
          congr 1
          ring
        have h3 : |‖v‖ ^ 2 - 2 * (n : ℝ) * v n| ≤ ‖v‖ ^ 2 + 2 * (n : ℝ) * |v n| := by
          calc |‖v‖ ^ 2 - 2 * (n : ℝ) * v n|
              ≤ |‖v‖ ^ 2| + |-(2 * (n : ℝ) * v n)| := abs_add_le _ _
            _ = ‖v‖ ^ 2 + 2 * (n : ℝ) * |v n| := by
                rw [abs_of_nonneg (sq_nonneg _), abs_neg, abs_mul, abs_mul,
                  abs_of_nonneg zero_le_two, abs_of_nonneg hn_pos.le]
        have h4 : |‖v - b n‖ - (n : ℝ)| * (n : ℝ) ≤ ‖v‖ ^ 2 + 2 * (n : ℝ) * |v n| :=
          calc |‖v - b n‖ - (n : ℝ)| * (n : ℝ)
              ≤ |‖v - b n‖ - (n : ℝ)| * (‖v - b n‖ + (n : ℝ)) := h1
            _ = |‖v - b n‖ ^ 2 - (n : ℝ) ^ 2| := h2
            _ = |‖v‖ ^ 2 - 2 * (n : ℝ) * v n| := by rw [hsq_diff]
            _ ≤ ‖v‖ ^ 2 + 2 * (n : ℝ) * |v n| := h3
        rw [← mul_le_mul_iff_left₀ hn_pos]
        calc |‖v - b n‖ - (n : ℝ)| * (n : ℝ)
            ≤ ‖v‖ ^ 2 + 2 * (n : ℝ) * |v n| := h4
          _ = (‖v‖ ^ 2 / (n : ℝ) + 2 * |v n|) * (n : ℝ) := by
              field_simp [hn_pos.ne']
      rw [Metric.metricFunctional_apply, dist_eq_norm v _, dist_zero_left, hbn, Real.dist_eq,
        sub_zero]
      exact hle_abs.trans_lt hnn
    have hmem : (fun _ : LpSum p (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 2) ↦ (0 : ℝ)) ∈
        Metric.MetricFunctionalSpace
          (⟨0, 0⟩ : LpSum p (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 2)) :=
      lpSum_proj_snd_mem_metricFunctionalSpace hlt 0 0 hb_dist hb_lim
    obtain ⟨x, hx⟩ := hzfp ⟨0, 0⟩ _ hmem
    exact hx rfl
  · rintro rfl
    rw [hasZeroFreeProperty_lpSum_one_iff]
    exact Or.inl lp.hasZeroFreeProperty_one

end SectionFourOne

end Papers.arxiv_2407_04234
