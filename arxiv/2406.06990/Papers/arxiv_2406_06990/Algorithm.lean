module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Amin Zarrabian, Parastoo Sadeghi,
   "Privacy-Utility Tradeoff Based on $\alpha$-lift", arXiv:2406.06990 (v2),
   https://arxiv.org/abs/2406.06990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06990.Optimization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Heuristic Multi-Grid Algorithm 1 for $(\varepsilon, \alpha)$-Lift Privacy-Utility Tradeoff

Formalizes Algorithm 1 (Section 3.1, lines 332–389) of Zarrabian and
Sadeghi (*Privacy-Utility Tradeoff Based on $\alpha$-lift*, `arXiv:2406.06990v2`):

1. **Grid discretization and extreme-point pool (`V2.tex`, lines 339–354)**: interpolated budget
   grids $\mathcal{B}'_k$ (`alg1EpsGrid`), max-lift extreme-point finsets `maxLiftExtremeFinset`,
   tolerance-band filtering $(1 - \delta) e^{\varepsilon_j} \le \ell_{\alpha_i}(P_{S|X}\mathbf{V}
   \Vert P_S) \le e^{\varepsilon_j}$ (`alg1GridCols`), and the exact DP recursion for
   $\mathcal{F}_{\alpha_i}^{\varepsilon_j}$ (`alg1Pool`) and active column sets
   $\mathcal{U}_{\alpha_i}^{\varepsilon_j}$ (`alg1UsedCols`) initialized by the $\alpha = \infty$
   optimal columns (`alg1MaxLiftInitCols`) and empty boundaries
   $\mathcal{U}_{\alpha_0}^{\varepsilon_j} = \mathcal{U}_{\alpha_i}^{\varepsilon_0} = \emptyset$.
2. **Synthesized mechanism, privacy, dominance, and monotonicity (`V2.tex`, lines 355–388)**:
   - Feasibility and exact convex-hull invariants across every $(i, j)$ (`alg1_invariants`).
   - Output alphabet cardinality `0 < alg1OutputCard`, mechanism `alg1Mechanism`, and utility
     `alg1MutualInfo`.
   - $(\varepsilon_j, \alpha_i)$-lift privacy (`isAlphaLiftPrivate_alg1Mechanism`).
   - Band guarantee on grid-added columns (`mem_alg1GridCols_band`).
   - Utility dominance over the global $\alpha = \infty$ PUT optimum at $\varepsilon_j$
     (`channelMutualInfoNat_maxLift_opt_le_alg1Mechanism`) and monotonicity as $\alpha_i$
     decreases ($i$ increases) and $\varepsilon_j$ increases ($j$ increases)
     (`channelMutualInfoNat_alg1Mechanism_mono_alpha`,
     `channelMutualInfoNat_alg1Mechanism_mono_eps`, `channelMutualInfoNat_alg1Mechanism_mono`).

## Main declarations

- `Papers.arxiv_2406_06990.alg1EpsGrid`, `maxLiftExtremeFinset`, `alg1GridCols`: budget grid
  and max-lift vertex filtering.
- `Papers.arxiv_2406_06990.solvePoolLP`, `alg1ActiveCols`, `alg1MaxLiftInitCols`,
  `alg1UsedCols`, `alg1Pool`: LP column selection and recursive pool construction.
- `Papers.arxiv_2406_06990.alg1OutputCard`, `alg1Mechanism`, `alg1MutualInfo`: synthesized
  output alphabet, privacy mechanism, and natural-log mutual information $I_{i,j}(X; Y)$.
- `Papers.arxiv_2406_06990.isAlphaLiftPrivate_alg1Mechanism`,
  `channelMutualInfoNat_maxLift_opt_le_alg1Mechanism`,
  `channelMutualInfoNat_alg1Mechanism_mono`: privacy, $\alpha = \infty$ dominance, and tradeoff
  monotonicity of Algorithm 1.

## Source correspondence

- `V2.tex`, lines 334–360 (Algorithm 1): `alg1EpsGrid`, `alg1MaxLiftInitCols`,
  `alg1GridCols`, `alg1UsedCols`, `alg1Pool`, `alg1Mechanism`, `alg1MutualInfo`.
- `V2.tex`, lines 375–388: `isAlphaLiftPrivate_alg1Mechanism`, `mem_alg1GridCols_band`,
  `channelMutualInfoNat_maxLift_opt_le_alg1Mechanism`,
  `channelMutualInfoNat_alg1Mechanism_mono_alpha`,
  `channelMutualInfoNat_alg1Mechanism_mono_eps`, `channelMutualInfoNat_alg1Mechanism_mono`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2406_06990

/-! ### Budget grid $\mathcal{B}'_k$ and max-lift extreme-point pool -/

section GridAndVertices

variable {S X : Type*}

/-- Sub-grid $\mathcal{B}'_k = \{\varepsilon_k + t(\varepsilon_{k+1} - \varepsilon_k)/n_k :
0 \le t < n_k\}$ (`V2.tex`, line 339). -/
def alg1EpsGrid (ε : ℕ → ℝ) (n : ℕ → ℕ) (k : ℕ) : Finset ℝ :=
  (Finset.range (n k)).image fun t : ℕ ↦ ε k + (t : ℝ) * (ε (k + 1) - ε k) / (n k : ℝ)

/-- Definitional unfolding of `alg1EpsGrid`. -/
lemma alg1EpsGrid_def (ε : ℕ → ℝ) (n : ℕ → ℕ) (k : ℕ) :
    alg1EpsGrid ε n k =
      (Finset.range (n k)).image fun t : ℕ ↦ ε k + (t : ℝ) * (ε (k + 1) - ε k) / (n k : ℝ) :=
  rfl

/-- Membership characterization for `alg1EpsGrid`. -/
@[simp, grind =]
lemma mem_alg1EpsGrid_iff {ε : ℕ → ℝ} {n : ℕ → ℕ} {k : ℕ} {r : ℝ} :
    r ∈ alg1EpsGrid ε n k ↔
      ∃ t < n k, ε k + (t : ℝ) * (ε (k + 1) - ε k) / (n k : ℝ) = r := by
  simp [alg1EpsGrid_def]

/-- Every element of `alg1EpsGrid ε n k` lies in $[\varepsilon_k, \varepsilon_{k+1}]$ whenever
$\varepsilon_k \le \varepsilon_{k+1}$. -/
theorem mem_alg1EpsGrid_bounds {ε : ℕ → ℝ} {n : ℕ → ℕ} {k : ℕ} (hε : ε k ≤ ε (k + 1))
    {r : ℝ} (hr : r ∈ alg1EpsGrid ε n k) :
    ε k ≤ r ∧ r ≤ ε (k + 1) := by
  obtain ⟨t, ht, rfl⟩ := mem_alg1EpsGrid_iff.mp hr
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le t) ht)
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have ht_le : (t : ℝ) ≤ (n k : ℝ) := Nat.cast_le.mpr ht.le
  have hdiff : 0 ≤ ε (k + 1) - ε k := sub_nonneg.mpr hε
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg ht_nonneg hdiff) hn_pos.le)
  · have hmul : (t : ℝ) * (ε (k + 1) - ε k) / (n k : ℝ) ≤
        (n k : ℝ) * (ε (k + 1) - ε k) / (n k : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le hdiff) hn_pos.le
    rw [mul_div_cancel_left₀ _ hn_pos.ne'] at hmul
    linarith

private lemma maxLiftPolytope_eq_empty_of_neg [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {ε : ℝ} (hε : ε < 0) :
    maxLiftPolytope P_SX hX ε = ∅ := by
  let _ := Fintype.ofFinite S
  apply Set.eq_empty_of_forall_notMem
  intro V hV
  rw [mem_maxLiftPolytope_iff] at hV
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset S)) ↦ hV.2 s
  have hlhs : (∑ s : S, ∑ x : X, V x * (condSGivenX P_SX hX x s).toReal) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (condSGivenX P_SX hX _).sum_toReal_eq_one, mul_one]
    exact hV.1.sum_eq_one
  have hrhs : (∑ s : S, Real.exp ε * (marginalS P_SX s).toReal) = Real.exp ε := by
    rw [← Finset.mul_sum, (marginalS P_SX).sum_toReal_eq_one, mul_one]
  rw [hlhs, hrhs, Real.one_le_exp_iff] at hsum
  linarith

/-- For any `ε' : ℝ`, `(maxLiftPolytope P_SX hX ε').extremePoints ℝ` is finite. -/
theorem extremePoints_maxLiftPolytope_finite_all [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (ε' : ℝ) :
    ((maxLiftPolytope P_SX hX ε').extremePoints ℝ).Finite := by
  by_cases hε' : 0 ≤ ε'
  · exact extremePoints_maxLiftPolytope_finite P_SX hX hε'
  · have hemp := maxLiftPolytope_eq_empty_of_neg P_SX hX (not_le.mp hε')
    exact Set.finite_empty.subset fun _ hv ↦ hemp ▸ extremePoints_subset hv

/-- Finset of extreme points $\mathcal{E}_\infty^{\varepsilon'}$ of $\Pi_{\varepsilon'}$. -/
def maxLiftExtremeFinset [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (ε' : ℝ) : Finset (X → ℝ) :=
  (extremePoints_maxLiftPolytope_finite_all P_SX hX ε').toFinset

/-- Membership characterization for `maxLiftExtremeFinset`. -/
@[simp, grind =]
lemma mem_maxLiftExtremeFinset_iff [Finite S] [Fintype X] {P_SX : PMF (S × X)}
    {hX : ∀ x : X, marginalX P_SX x ≠ 0} {ε' : ℝ} {v : X → ℝ} :
    v ∈ maxLiftExtremeFinset P_SX hX ε' ↔
      v ∈ (maxLiftPolytope P_SX hX ε').extremePoints ℝ :=
  Set.Finite.mem_toFinset _

/-- Every vertex in `maxLiftExtremeFinset` is a probability distribution on `X`. -/
theorem isProbDist_of_mem_maxLiftExtremeFinset [Finite S] [Fintype X] {P_SX : PMF (S × X)}
    {hX : ∀ x : X, marginalX P_SX x ≠ 0} {ε' : ℝ} {v : X → ℝ}
    (hv : v ∈ maxLiftExtremeFinset P_SX hX ε') : IsProbDist v :=
  (extremePoints_subset (mem_maxLiftExtremeFinset_iff.mp hv)).1

/-- Grid-added columns (`V2.tex`, lines 347–354): all vertices $\mathbf{V} \in
\mathcal{E}_\infty^{\varepsilon'}$ for $\varepsilon' \in \mathcal{B}'_k$ ($j \le k \le r$)
lying in the $\alpha$-lift band $(1 - \delta) e^{\varepsilon_j} \le
\ell_{\alpha_i}(P_{S|X}\mathbf{V} \Vert P_S) \le e^{\varepsilon_j}$. -/
def alg1GridCols [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (αᵢ : ℝ≥0∞) (εⱼ : ℝ)
    (ε : ℕ → ℝ) (n : ℕ → ℕ) (δ : ℝ) (r j : ℕ) : Finset (X → ℝ) :=
  by classical exact (Finset.Icc j r).biUnion fun k ↦
    (alg1EpsGrid ε n k).biUnion fun ε' ↦
      (maxLiftExtremeFinset P_SX hX ε').filter fun v ↦
        (1 - δ) * Real.exp εⱼ ≤ alphaLiftOfVec P_SX hX αᵢ v ∧
          alphaLiftOfVec P_SX hX αᵢ v ≤ Real.exp εⱼ

/-- Membership characterization for `alg1GridCols`. -/
lemma mem_alg1GridCols_iff [Finite S] [Fintype X] {P_SX : PMF (S × X)}
    {hX : ∀ x : X, marginalX P_SX x ≠ 0} {αᵢ : ℝ≥0∞} {εⱼ : ℝ}
    {ε : ℕ → ℝ} {n : ℕ → ℕ} {δ : ℝ} {r j : ℕ} {v : X → ℝ} :
    v ∈ alg1GridCols P_SX hX αᵢ εⱼ ε n δ r j ↔
      ∃ k ∈ Finset.Icc j r, ∃ ε' ∈ alg1EpsGrid ε n k,
        v ∈ (maxLiftPolytope P_SX hX ε').extremePoints ℝ ∧
          (1 - δ) * Real.exp εⱼ ≤ alphaLiftOfVec P_SX hX αᵢ v ∧
          alphaLiftOfVec P_SX hX αᵢ v ≤ Real.exp εⱼ := by
  classical
  simp only [alg1GridCols, Finset.mem_biUnion, Finset.mem_filter, mem_maxLiftExtremeFinset_iff]

/-- Every vector in `alg1GridCols` satisfies the tolerance band
$(1 - \delta) e^{\varepsilon_j} \le \ell_{\alpha_i}(P_{S|X}\mathbf{V} \Vert P_S) \le
e^{\varepsilon_j}$ and lies in $\mathcal{F}_{\alpha_i}^{\varepsilon_j}$ (`V2.tex`, line 352). -/
theorem mem_alg1GridCols_band [Finite S] [Fintype X] {P_SX : PMF (S × X)}
    {hX : ∀ x : X, marginalX P_SX x ≠ 0} {αᵢ : ℝ≥0∞} {εⱼ : ℝ}
    {ε : ℕ → ℝ} {n : ℕ → ℕ} {δ : ℝ} {r j : ℕ} {v : X → ℝ}
    (hv : v ∈ alg1GridCols P_SX hX αᵢ εⱼ ε n δ r j) :
    v ∈ alphaLiftFeasibleSet P_SX hX αᵢ εⱼ ∧
      (1 - δ) * Real.exp εⱼ ≤ alphaLiftOfVec P_SX hX αᵢ v ∧
      alphaLiftOfVec P_SX hX αᵢ v ≤ Real.exp εⱼ := by
  obtain ⟨_, _, _, _, hv_ext, hlo, hhi⟩ := mem_alg1GridCols_iff.mp hv
  exact ⟨⟨(extremePoints_subset hv_ext).1, hhi⟩, hlo, hhi⟩

end GridAndVertices

/-! ### Pool LP selector, DP column recursion, and synthesized mechanism -/

section PoolSelectionAndDP

variable {S X : Type*}

/-- Canonical optimal Pool LP weight vector `q : pool → ℝ` (`V2.tex`, Equation (15)), choosing
an optimal weight whenever `(marginalX P_SX).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ))`. -/
def solvePoolLP [Fintype X] (P_SX : PMF (S × X)) (pool : Finset (X → ℝ)) : pool → ℝ := by
  classical
  exact if h : (marginalX P_SX).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ)) then
    Classical.choose (exists_poolLPOptimal_of_mem_convexHull (P_SX := P_SX)
      (V := fun v : pool ↦ v.1)
      ((Subtype.range_coe (s := (pool : Set (X → ℝ)))).symm ▸ h))
  else 0

/-- Definitional unfolding of `solvePoolLP`. -/
lemma solvePoolLP_def [Fintype X] (P_SX : PMF (S × X)) (pool : Finset (X → ℝ)) :
    solvePoolLP P_SX pool = by
      classical
      exact if h : (marginalX P_SX).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ)) then
        Classical.choose (exists_poolLPOptimal_of_mem_convexHull (P_SX := P_SX)
          (V := fun v : pool ↦ v.1)
          ((Subtype.range_coe (s := (pool : Set (X → ℝ)))).symm ▸ h))
      else 0 := rfl

/-- Optimality specification of `solvePoolLP` whenever `P_X ∈ conv(pool)`. -/
theorem solvePoolLP_spec [Fintype X] (P_SX : PMF (S × X)) (pool : Finset (X → ℝ))
    (hconv : (marginalX P_SX).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ))) :
    PoolLPOptimal P_SX (fun v : pool ↦ v.1) (solvePoolLP P_SX pool) := by
  classical
  rw [solvePoolLP_def, dite_eq_left hconv]
  exact Classical.choose_spec _

/-- Active posterior column finset $\{ \mathbf{V} \in \mathrm{pool} : q_{\mathbf{V}} > 0 \}$
corresponding to `solvePoolLP P_SX pool` (`V2.tex`, Equations (16), (18), line 356). -/
def alg1ActiveCols [Fintype X] (P_SX : PMF (S × X)) (pool : Finset (X → ℝ)) : Finset (X → ℝ) :=
  by classical exact pool.filter fun v ↦ ∃ hv : v ∈ pool, 0 < solvePoolLP P_SX pool ⟨v, hv⟩

/-- Membership characterization for `alg1ActiveCols`. -/
lemma mem_alg1ActiveCols_iff [Fintype X] {P_SX : PMF (S × X)} {pool : Finset (X → ℝ)}
    {v : X → ℝ} :
    v ∈ alg1ActiveCols P_SX pool ↔ ∃ hv : v ∈ pool, 0 < solvePoolLP P_SX pool ⟨v, hv⟩ := by
  classical
  simp only [alg1ActiveCols, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hv, hpos⟩ ↦ ⟨hv, hv, hpos⟩⟩

/-- Every active column belongs to its source pool. -/
theorem alg1ActiveCols_subset [Fintype X] (P_SX : PMF (S × X)) (pool : Finset (X → ℝ)) :
    alg1ActiveCols P_SX pool ⊆ pool := by
  classical
  exact Finset.filter_subset _ _

/-- Active columns span `P_X` in their convex hull whenever `P_X ∈ conv(pool)`. -/
theorem marginalX_mem_convexHull_alg1ActiveCols [Fintype X] (P_SX : PMF (S × X))
    (pool : Finset (X → ℝ))
    (hconv : (marginalX P_SX).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ))) :
    (marginalX P_SX).toProbDist ∈ convexHull ℝ (alg1ActiveCols P_SX pool : Set (X → ℝ)) := by
  classical
  have hfeas := (solvePoolLP_spec P_SX pool hconv).1
  let q := solvePoolLP P_SX pool
  let w : (X → ℝ) → ℝ := fun v ↦ if hv : v ∈ pool then q ⟨v, hv⟩ else 0
  have hzero : ∀ v ∈ pool, v ∉ alg1ActiveCols P_SX pool → w v = 0 := fun v hv hnot ↦ by
    have hle : ¬ 0 < q ⟨v, hv⟩ := fun hpos ↦ hnot (mem_alg1ActiveCols_iff.mpr ⟨hv, hpos⟩)
    dsimp only [w]
    rw [dite_eq_left hv]
    exact le_antisymm (not_lt.mp hle) (hfeas.1.nonneg ⟨v, hv⟩)
  rw [Finset.mem_convexHull']
  refine ⟨w, fun v hv ↦ ?_, ?_, ?_⟩
  · obtain ⟨hvp, hpos⟩ := mem_alg1ActiveCols_iff.mp hv
    dsimp only [w]
    rw [dite_eq_left hvp]
    exact hpos.le
  · have hsub : ∑ v ∈ alg1ActiveCols P_SX pool, w v = ∑ v ∈ pool, w v :=
      Finset.sum_subset (alg1ActiveCols_subset P_SX pool) hzero
    rw [hsub]
    have hcoe : ∑ v ∈ pool, w v = ∑ v : pool, q v := by
      rw [← Finset.sum_coe_sort pool w]
      exact Finset.sum_congr rfl fun v _ ↦ dite_eq_left v.2
    exact hcoe.trans hfeas.1.sum_eq_one
  · have hsub : ∑ v ∈ alg1ActiveCols P_SX pool, w v • v = ∑ v ∈ pool, w v • v :=
      Finset.sum_subset (alg1ActiveCols_subset P_SX pool) fun v hv hnot ↦ by
        rw [hzero v hv hnot, zero_smul]
    rw [hsub]
    ext x
    rw [Finset.sum_apply, PMF.toProbDist_apply, ← hfeas.2 x,
      ← Finset.sum_coe_sort pool (fun v ↦ (w v • v) x)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [w, v.2, smul_eq_mul, q]

/-- Output alphabet cardinality `|I|` (`V2.tex`, Equation (16)) for `alg1MechanismOfPool`. -/
def alg1PoolCard [Fintype X] (P_SX : PMF (S × X)) (pool : Finset (X → ℝ)) : ℕ :=
  by classical exact Fintype.card { v : pool // 0 < solvePoolLP P_SX pool v }

/-- Forward mechanism $M : \mathcal{X} \to \mathrm{PMF}(\mathrm{Fin}\,k)$ synthesized via Steps 2–3
from a feasible column finset `pool` (`V2.tex`, Equations (15)–(18), line 356). -/
def alg1MechanismOfPool [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (pool : Finset (X → ℝ))
    (hprob : ∀ v ∈ pool, IsProbDist v)
    (hconv : (marginalX P_SX).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ))) :
    DiscreteChannel X (Fin (alg1PoolCard P_SX pool)) := by
  classical
  let q := solvePoolLP P_SX pool
  let hfeas := (solvePoolLP_spec P_SX pool hconv).1
  let M_raw := mechanismOfPoolLP P_SX hX (fun v : pool ↦ v.1) (fun v ↦ hprob v.1 v.2) q hfeas
  let e := Fintype.equivFin { v : pool // 0 < q v }
  exact fun x ↦ (M_raw x).map e

/-- Strict positivity of `alg1PoolCard` whenever `P_X ∈ conv(pool)`. -/
theorem alg1PoolCard_pos [Fintype X] (P_SX : PMF (S × X)) (pool : Finset (X → ℝ))
    (hconv : (marginalX P_SX).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ))) :
    0 < alg1PoolCard P_SX pool := by
  classical
  have hfeas := (solvePoolLP_spec P_SX pool hconv).1
  have _ : Nonempty { v : pool // 0 < solvePoolLP P_SX pool v } :=
    (outputPMFOfPoolLP (solvePoolLP P_SX pool) hfeas).support_nonempty.nonempty
  exact Fintype.card_pos

/-- Active posteriors of `alg1MechanismOfPool` lie in `alg1ActiveCols P_SX pool`. -/
theorem condXGivenY_mem_alg1ActiveCols [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (pool : Finset (X → ℝ))
    (hprob : ∀ v ∈ pool, IsProbDist v)
    (hconv : (marginalX P_SX).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ)))
    (y : Fin (alg1PoolCard P_SX pool))
    (hy : marginalY P_SX (alg1MechanismOfPool P_SX hX pool hprob hconv) y ≠ 0) :
    (condXGivenY P_SX (alg1MechanismOfPool P_SX hX pool hprob hconv) y hy).toProbDist ∈
      alg1ActiveCols P_SX pool := by
  classical
  let q := solvePoolLP P_SX pool
  let hfeas := (solvePoolLP_spec P_SX pool hconv).1
  let M_raw := mechanismOfPoolLP P_SX hX (fun v : pool ↦ v.1) (fun v ↦ hprob v.1 v.2) q hfeas
  let e := Fintype.equivFin { v : pool // 0 < q v }
  obtain ⟨hy_raw, hcond_eq⟩ := condXGivenY_map_equiv P_SX M_raw e y hy
  change (condXGivenY P_SX (fun x ↦ (M_raw x).map e) y hy).toProbDist ∈
    alg1ActiveCols P_SX pool
  rw [hcond_eq]
  have hc : condXGivenY P_SX M_raw (e.symm y) hy_raw =
      (hprob (e.symm y).1.1 (e.symm y).1.2).toPMF :=
    condXGivenY_mechanismOfPoolLP P_SX hX (fun v : pool ↦ v.1) (fun v ↦ hprob v.1 v.2) q hfeas
      (e.symm y) hy_raw
  rw [hc, (hprob (e.symm y).1.1 (e.symm y).1.2).toProbDist_toPMF]
  exact mem_alg1ActiveCols_iff.mpr ⟨(e.symm y).1.2, (e.symm y).2⟩

/-- Privacy of `alg1MechanismOfPool` when every vector in `pool` satisfies the $\alpha$-lift
constraint. -/
theorem isAlphaLiftPrivate_alg1MechanismOfPool [Fintype S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) (hα : 0 < α) (ε : ℝ)
    (pool : Finset (X → ℝ)) (hfeas_set : ∀ v ∈ pool, v ∈ alphaLiftFeasibleSet P_SX hX α ε)
    (hconv : (marginalX P_SX).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ))) :
    IsAlphaLiftPrivate P_SX α ε
      (alg1MechanismOfPool P_SX hX pool (fun v hv ↦ (hfeas_set v hv).1) hconv) := by
  classical
  let q := solvePoolLP P_SX pool
  let hfeas := (solvePoolLP_spec P_SX pool hconv).1
  let hprob : ∀ v ∈ pool, IsProbDist v := fun v hv ↦ (hfeas_set v hv).1
  let M_raw := mechanismOfPoolLP P_SX hX (fun v : pool ↦ v.1) (fun v ↦ hprob v.1 v.2) q hfeas
  let e := Fintype.equivFin { v : pool // 0 < q v }
  have hpriv_raw : IsAlphaLiftPrivate P_SX α ε M_raw :=
    isAlphaLiftPrivate_mechanismOfPoolLP P_SX hX hα (fun v : pool ↦ v.1)
      (fun v ↦ hprob v.1 v.2) (fun v ↦ (hfeas_set v.1 v.2).2) q hfeas
  exact isAlphaLiftPrivate_map_equiv P_SX α ε M_raw e hpriv_raw

/-- Any finite mechanism whose active posteriors lie in `convexHull ℝ (pool : Set (X → ℝ))`
has mutual information at most
`channelMutualInfoNat (marginalX P_SX) (alg1MechanismOfPool ...)`. -/
theorem channelMutualInfoNat_le_alg1MechanismOfPool [Fintype X] {Y' : Type*} [Fintype Y']
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (pool : Finset (X → ℝ)) (hprob : ∀ v ∈ pool, IsProbDist v)
    (hconv : (marginalX P_SX).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ)))
    (M' : DiscreteChannel X Y')
    (hpost : ∀ (y : Y') (hy : marginalY P_SX M' y ≠ 0),
      (condXGivenY P_SX M' y hy).toProbDist ∈ convexHull ℝ (pool : Set (X → ℝ))) :
    channelMutualInfoNat (marginalX P_SX) M' ≤
      channelMutualInfoNat (marginalX P_SX) (alg1MechanismOfPool P_SX hX pool hprob hconv) := by
  classical
  let q := solvePoolLP P_SX pool
  let hopt := solvePoolLP_spec P_SX pool hconv
  let M_raw := mechanismOfPoolLP P_SX hX (fun v : pool ↦ v.1) (fun v ↦ hprob v.1 v.2) q hopt.1
  let e := Fintype.equivFin { v : pool // 0 < q v }
  have hpost' : ∀ (y : Y') (hy : marginalY P_SX M' y ≠ 0),
      (condXGivenY P_SX M' y hy).toProbDist ∈ convexHull ℝ (Set.range (fun v : pool ↦ v.1)) := by
    intro y hy
    have hr : Set.range (fun v : pool ↦ v.1) = (pool : Set (X → ℝ)) := Subtype.range_coe
    rw [hr]
    exact hpost y hy
  have hle_raw := channelMutualInfoNat_le_of_poolLP_optimal P_SX hX
    (fun v : pool ↦ hprob v.1 v.2) hopt M' hpost'
  change channelMutualInfoNat (marginalX P_SX) M' ≤
    channelMutualInfoNat (marginalX P_SX) (fun x ↦ (M_raw x).map e)
  rwa [channelMutualInfoNat_map_equiv (marginalX P_SX) M_raw e]

/-- Initial max-lift active columns (`V2.tex`, lines 339, 380): active posteriors from the
$\alpha = \infty$ LP over $\mathcal{E}_\infty^{\varepsilon_j}$. -/
def alg1MaxLiftInitCols [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (εⱼ : ℝ) : Finset (X → ℝ) :=
  alg1ActiveCols P_SX (maxLiftExtremeFinset P_SX hX εⱼ)

/-- Definitional unfolding of `alg1MaxLiftInitCols`. -/
lemma alg1MaxLiftInitCols_def [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (εⱼ : ℝ) :
    alg1MaxLiftInitCols P_SX hX εⱼ = alg1ActiveCols P_SX (maxLiftExtremeFinset P_SX hX εⱼ) := rfl

/-- Single-step candidate pool assembly for cell `(i, j)` (`V2.tex`, lines 343–354). -/
def alg1StepPool [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (αᵢ : ℝ≥0∞) (εⱼ : ℝ)
    (ε : ℕ → ℝ) (n : ℕ → ℕ) (δ : ℝ) (r j : ℕ)
    (uUp uLeft : Finset (X → ℝ)) : Finset (X → ℝ) :=
  alg1MaxLiftInitCols P_SX hX εⱼ ∪ uUp ∪ uLeft ∪
    alg1GridCols P_SX hX αᵢ εⱼ ε n δ r j

/-- Recursive Algorithm 1 active posterior sets $\mathcal{U}_{\alpha_i}^{\varepsilon_j}$
(`V2.tex`, lines 335, 343–356), with empty base rows/columns
$\mathcal{U}_{\alpha_0}^{\varepsilon_j} = \mathcal{U}_{\alpha_i}^{\varepsilon_0} = \emptyset$. -/
def alg1UsedCols [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (r : ℕ) : ℕ → ℕ → Finset (X → ℝ)
  | 0, _ => ∅
  | _, 0 => ∅
  | i + 1, j + 1 =>
    alg1ActiveCols P_SX
      (alg1StepPool P_SX hX (α (i + 1)) (ε (j + 1)) ε n δ r (j + 1)
        (alg1UsedCols P_SX hX α ε n δ r i (j + 1))
        (alg1UsedCols P_SX hX α ε n δ r (i + 1) j))
termination_by i j => i + j

/-- Algorithm 1 candidate column pool $\mathcal{F}_{\alpha_i}^{\varepsilon_j}$ (`V2.tex`, lines
339, 343–354) at cell `(i, j)`. -/
def alg1Pool [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (r : ℕ) : ℕ → ℕ → Finset (X → ℝ)
  | 0, _ => ∅
  | _, 0 => ∅
  | i + 1, j + 1 =>
    alg1StepPool P_SX hX (α (i + 1)) (ε (j + 1)) ε n δ r (j + 1)
      (alg1UsedCols P_SX hX α ε n δ r i (j + 1))
      (alg1UsedCols P_SX hX α ε n δ r (i + 1) j)

/-- On positive indices `(i + 1, j + 1)`, `alg1UsedCols` equals `alg1ActiveCols` of `alg1Pool`. -/
lemma alg1UsedCols_succ_succ [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (r i j : ℕ) :
    alg1UsedCols P_SX hX α ε n δ r (i + 1) (j + 1) =
      alg1ActiveCols P_SX (alg1Pool P_SX hX α ε n δ r (i + 1) (j + 1)) := by
  rw [alg1UsedCols, alg1Pool]

/-- For positive indices `1 ≤ i, 1 ≤ j`, `alg1UsedCols` equals `alg1ActiveCols` of `alg1Pool`. -/
lemma alg1UsedCols_eq_activeCols [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (r : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    alg1UsedCols P_SX hX α ε n δ r i j =
      alg1ActiveCols P_SX (alg1Pool P_SX hX α ε n δ r i j) := by
  cases i with
  | zero => omega
  | succ i' =>
    cases j with
    | zero => omega
    | succ j' => exact alg1UsedCols_succ_succ P_SX hX α ε n δ r i' j'

/-- Base case of `alg1UsedCols` at row `0`. -/
@[simp]
lemma alg1UsedCols_zero_left [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (r j : ℕ) :
    alg1UsedCols P_SX hX α ε n δ r 0 j = ∅ := by
  rw [alg1UsedCols]

/-- Base case of `alg1UsedCols` at column `0`. -/
@[simp]
lemma alg1UsedCols_zero_right [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (r i : ℕ) :
    alg1UsedCols P_SX hX α ε n δ r i 0 = ∅ := by
  cases i <;> simp [alg1UsedCols]

private lemma alg1MaxLiftInitCols_invariant [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {εⱼ : ℝ} (hε : 0 ≤ εⱼ) :
    (∀ v ∈ alg1MaxLiftInitCols P_SX hX εⱼ, v ∈ maxLiftPolytope P_SX hX εⱼ) ∧
      (marginalX P_SX).toProbDist ∈
        convexHull ℝ (alg1MaxLiftInitCols P_SX hX εⱼ : Set (X → ℝ)) := by
  have hconv_ext : (marginalX P_SX).toProbDist ∈
      convexHull ℝ (maxLiftExtremeFinset P_SX hX εⱼ : Set (X → ℝ)) := by
    have heq : (maxLiftExtremeFinset P_SX hX εⱼ : Set (X → ℝ)) =
        (maxLiftPolytope P_SX hX εⱼ).extremePoints ℝ := by
      ext v; simp
    rw [heq, ← convexHull_extremePoints_maxLiftPolytope P_SX hX hε]
    exact marginalX_mem_maxLiftPolytope P_SX hX hε
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · exact extremePoints_subset
      (mem_maxLiftExtremeFinset_iff.mp (alg1ActiveCols_subset _ _ hv))
  · exact marginalX_mem_convexHull_alg1ActiveCols P_SX _ hconv_ext

/-- Simultaneous feasibility and convex-hull spanning invariants for `alg1Pool` and `alg1UsedCols`
for all `1 ≤ i ≤ m` and `1 ≤ j ≤ r`. -/
theorem alg1_invariants [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1)) :
    ∀ k i j, i + j = k → 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ r →
      (∀ v ∈ alg1Pool P_SX hX α ε n δ r i j,
        v ∈ alphaLiftFeasibleSet P_SX hX (α i) (ε j)) ∧
      (marginalX P_SX).toProbDist ∈
        convexHull ℝ (alg1Pool P_SX hX α ε n δ r i j : Set (X → ℝ)) ∧
      (∀ v ∈ alg1UsedCols P_SX hX α ε n δ r i j,
        v ∈ alphaLiftFeasibleSet P_SX hX (α i) (ε j)) ∧
      (marginalX P_SX).toProbDist ∈
        convexHull ℝ (alg1UsedCols P_SX hX α ε n δ r i j : Set (X → ℝ)) := by
  have hε_ge : ∀ j, 1 ≤ j → j ≤ r → 0 ≤ ε j := fun j hj1 hjr ↦ by
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases hj' : j' = 0
      · subst hj'; exact hε_nn
      · exact (ih (by omega) (by omega)).trans (hε_mono j' (by omega) (by omega))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i j hk hi1 him hj1 hjr
    cases i with
    | zero => omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hinit := alg1MaxLiftInitCols_invariant P_SX hX (hε_ge (j' + 1) hj1 hjr)
        have hpool_sub : ∀ v ∈ alg1Pool P_SX hX α ε n δ r (i' + 1) (j' + 1),
            v ∈ alphaLiftFeasibleSet P_SX hX (α (i' + 1)) (ε (j' + 1)) := by
          intro v hv
          rw [alg1Pool, alg1StepPool] at hv
          simp only [Finset.mem_union] at hv
          rcases hv with ((hv_init | hv_up) | hv_left) | hv_grid
          · have hv_top := (mem_maxLiftPolytope_iff_alphaLiftOfVec P_SX hX (ε (j' + 1)) v).mp
              (hinit.1 v hv_init)
            have hle := (alphaLift_le_alphaLift_le_top P_SX hX (hα_gt1 (i' + 1) hi1 him)
              le_top hv_top.1).1
            exact ⟨hv_top.1, hle.trans hv_top.2⟩
          · by_cases hi' : i' = 0
            · subst hi'; simp at hv_up
            · have hprev := (ih (i' + (j' + 1)) (by omega) i' (j' + 1) rfl
                (by omega) (by omega) hj1 hjr).2.2.1 v hv_up
              exact alphaLiftFeasibleSet_antitone_alpha P_SX hX (hα_gt1 (i' + 1) hi1 him)
                (hα_anti i' (by omega) (by omega)) (ε (j' + 1)) hprev
          · by_cases hj' : j' = 0
            · subst hj'; simp at hv_left
            · have hprev := (ih (i' + 1 + j') (by omega) (i' + 1) j' rfl
                hi1 him (by omega) (by omega)).2.2.1 v hv_left
              exact alphaLiftFeasibleSet_mono_eps P_SX hX (α (i' + 1))
                (hε_mono j' (by omega) (by omega)) hprev
          · exact (mem_alg1GridCols_band hv_grid).1
        have hpool_conv : (marginalX P_SX).toProbDist ∈
            convexHull ℝ (alg1Pool P_SX hX α ε n δ r (i' + 1) (j' + 1) : Set (X → ℝ)) := by
          have hsub_init : (alg1MaxLiftInitCols P_SX hX (ε (j' + 1)) : Set (X → ℝ)) ⊆
              (alg1Pool P_SX hX α ε n δ r (i' + 1) (j' + 1) : Set (X → ℝ)) := by
            intro v hv
            rw [Finset.mem_coe, alg1Pool, alg1StepPool]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
          exact convexHull_mono hsub_init hinit.2
        have hused_eq := alg1UsedCols_succ_succ P_SX hX α ε n δ r i' j'
        have hused_sub : ∀ v ∈ alg1UsedCols P_SX hX α ε n δ r (i' + 1) (j' + 1),
            v ∈ alphaLiftFeasibleSet P_SX hX (α (i' + 1)) (ε (j' + 1)) := fun v hv ↦ by
          rw [hused_eq] at hv
          exact hpool_sub v (alg1ActiveCols_subset _ _ hv)
        have hused_conv : (marginalX P_SX).toProbDist ∈
            convexHull ℝ (alg1UsedCols P_SX hX α ε n δ r (i' + 1) (j' + 1) : Set (X → ℝ)) := by
          rw [hused_eq]
          exact marginalX_mem_convexHull_alg1ActiveCols P_SX _ hpool_conv
        exact ⟨hpool_sub, hpool_conv, hused_sub, hused_conv⟩

/-- Feasibility of every column in `alg1Pool` for `1 ≤ i ≤ m`, `1 ≤ j ≤ r`. -/
theorem alg1Pool_subset_feasible [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    ∀ v ∈ alg1Pool P_SX hX α ε n δ r i j, v ∈ alphaLiftFeasibleSet P_SX hX (α i) (ε j) :=
  (alg1_invariants P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono (i + j) i j rfl
    hi1 him hj1 hjr).1

/-- Convex-hull containment `(marginalX P_SX).toProbDist ∈ conv(alg1Pool ... i j)` for
`1 ≤ i ≤ m`, `1 ≤ j ≤ r`. -/
theorem marginalX_mem_convexHull_alg1Pool [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    (marginalX P_SX).toProbDist ∈
      convexHull ℝ (alg1Pool P_SX hX α ε n δ r i j : Set (X → ℝ)) :=
  (alg1_invariants P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono (i + j) i j rfl
    hi1 him hj1 hjr).2.1

/-- Output alphabet cardinality `|Y_{i,j}|` of Algorithm 1 at cell `(i, j)`. -/
def alg1OutputCard [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (r i j : ℕ) : ℕ :=
  alg1PoolCard P_SX (alg1Pool P_SX hX α ε n δ r i j)

/-- Privacy mechanism $M_{i,j} : \mathcal{X} \to \mathrm{PMF}(\mathrm{Fin}\,|\mathcal{Y}_{i,j}|)$
produced by Algorithm 1 at cell `(i, j)` (`V2.tex`, line 356). -/
def alg1Mechanism [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    DiscreteChannel X (Fin (alg1OutputCard P_SX hX α ε n δ r i j)) :=
  alg1MechanismOfPool P_SX hX (alg1Pool P_SX hX α ε n δ r i j)
    (fun v hv ↦ (alg1Pool_subset_feasible P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono
      hi1 him hj1 hjr v hv).1)
    (marginalX_mem_convexHull_alg1Pool P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono
      hi1 him hj1 hjr)

/-- Natural-log mutual information $I_{i,j}(X; Y)$ achieved by `alg1Mechanism` at cell `(i, j)`
(`V2.tex`, lines 337, 356). -/
def alg1MutualInfo [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r) : ℝ :=
  channelMutualInfoNat (marginalX P_SX)
    (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1 him hj1 hjr)

/-- Definitional unfolding of `alg1MutualInfo`. -/
lemma alg1MutualInfo_def [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    alg1MutualInfo P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1 him hj1 hjr =
      channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1 him hj1 hjr) :=
  rfl

/-- Strict positivity of `alg1OutputCard` for every valid cell `(i, j)`. -/
theorem alg1OutputCard_pos [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    0 < alg1OutputCard P_SX hX α ε n δ r i j :=
  alg1PoolCard_pos P_SX _ (marginalX_mem_convexHull_alg1Pool P_SX hX α ε n δ m r
    hα_gt1 hα_anti hε_nn hε_mono hi1 him hj1 hjr)

/-- Every mechanism `alg1Mechanism` produced by Algorithm 1 at cell `(i, j)` satisfies
$(\varepsilon_j, \alpha_i)$-lift privacy (`V2.tex`, lines 376, 382). -/
theorem isAlphaLiftPrivate_alg1Mechanism [Fintype S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ)
    (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    IsAlphaLiftPrivate P_SX (α i) (ε j)
      (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1 him hj1 hjr) :=
  isAlphaLiftPrivate_alg1MechanismOfPool P_SX hX (α i) (zero_lt_one.trans (hα_gt1 i hi1 him))
    (ε j) (alg1Pool P_SX hX α ε n δ r i j)
    (alg1Pool_subset_feasible P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1 him hj1 hjr)
    (marginalX_mem_convexHull_alg1Pool P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono
      hi1 him hj1 hjr)

/-- **Dominance over $\alpha = \infty$ (`V2.tex`, line 380)**: for any $(\varepsilon_j,
\infty)$-lift private finite mechanism `M'`, the utility of `alg1Mechanism` at `(i, j)` is at least
that of `M'`. -/
theorem channelMutualInfoNat_maxLift_opt_le_alg1Mechanism [Fintype S] [Fintype X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ) (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r)
    {Y' : Type*} [Fintype Y'] (M' : DiscreteChannel X Y')
    (hM' : IsAlphaLiftPrivate P_SX ⊤ (ε j) M') :
    channelMutualInfoNat (marginalX P_SX) M' ≤
      channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1 him hj1 hjr) := by
  have hε_j : 0 ≤ ε j := hM'.nonneg_eps ENNReal.one_lt_top
  let M_inf := alg1MechanismOfPool P_SX hX (maxLiftExtremeFinset P_SX hX (ε j))
    (fun v hv ↦ isProbDist_of_mem_maxLiftExtremeFinset hv)
    (by
      have heq : (maxLiftExtremeFinset P_SX hX (ε j) : Set (X → ℝ)) =
          (maxLiftPolytope P_SX hX (ε j)).extremePoints ℝ := by ext v; simp
      rw [heq, ← convexHull_extremePoints_maxLiftPolytope P_SX hX hε_j]
      exact marginalX_mem_maxLiftPolytope P_SX hX hε_j)
  have hpost_inf : ∀ (y : Y') (hy : marginalY P_SX M' y ≠ 0),
      (condXGivenY P_SX M' y hy).toProbDist ∈
        convexHull ℝ (maxLiftExtremeFinset P_SX hX (ε j) : Set (X → ℝ)) := fun y hy ↦ by
    have heq : (maxLiftExtremeFinset P_SX hX (ε j) : Set (X → ℝ)) =
        (maxLiftPolytope P_SX hX (ε j)).extremePoints ℝ := by ext v; simp
    rw [heq, ← convexHull_extremePoints_maxLiftPolytope P_SX hX hε_j,
      mem_maxLiftPolytope_iff_alphaLiftOfVec]
    refine ⟨(condXGivenY P_SX M' y hy).isProbDist_toProbDist, ?_⟩
    rw [alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX ENNReal.zero_lt_top
        (condXGivenY P_SX M' y hy).isProbDist_toProbDist,
      PMF.toPMF_toProbDist, ← condSGivenY_eq_channelOutputPMF P_SX hX M' y hy]
    exact hM' y hy
  have h1 : channelMutualInfoNat (marginalX P_SX) M' ≤
      channelMutualInfoNat (marginalX P_SX) M_inf :=
    channelMutualInfoNat_le_alg1MechanismOfPool P_SX hX _ _ _ M' hpost_inf
  have hpost_alg : ∀ (y : Fin (alg1PoolCard P_SX (maxLiftExtremeFinset P_SX hX (ε j))))
      (hy : marginalY P_SX M_inf y ≠ 0),
      (condXGivenY P_SX M_inf y hy).toProbDist ∈
        convexHull ℝ (alg1Pool P_SX hX α ε n δ r i j : Set (X → ℝ)) := fun y hy ↦ by
    have hact := condXGivenY_mem_alg1ActiveCols P_SX hX _ _ _ y hy
    change (condXGivenY P_SX M_inf y hy).toProbDist ∈ alg1MaxLiftInitCols P_SX hX (ε j) at hact
    refine subset_convexHull ℝ _ ?_
    cases i with
    | zero => omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [Finset.mem_coe, alg1Pool, alg1StepPool]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hact))
  have h2 := channelMutualInfoNat_le_alg1MechanismOfPool P_SX hX
    (alg1Pool P_SX hX α ε n δ r i j)
    (fun v hv ↦ (alg1Pool_subset_feasible P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono
      hi1 him hj1 hjr v hv).1)
    (marginalX_mem_convexHull_alg1Pool P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono
      hi1 him hj1 hjr)
    M_inf hpost_alg
  exact h1.trans h2

/-- **Single-step $\alpha$-monotonicity (`V2.tex`, line 382)**: incrementing `i`
(decreasing $\alpha_i$) cannot decrease the Algorithm 1 utility. -/
theorem channelMutualInfoNat_alg1Mechanism_succ_alpha [Finite S] [Fintype X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ) (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i + 1 ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1
          (Nat.le_of_succ_le him) hj1 hjr) ≤
      channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono
          (Nat.le_succ_of_le hi1) him hj1 hjr) := by
  refine channelMutualInfoNat_le_alg1MechanismOfPool P_SX hX _ _ _ _ fun y hy ↦ ?_
  have hact := condXGivenY_mem_alg1ActiveCols P_SX hX _ _ _ y hy
  rw [← alg1UsedCols_eq_activeCols P_SX hX α ε n δ r hi1 hj1] at hact
  refine subset_convexHull ℝ _ ?_
  cases j with
  | zero => omega
  | succ j' =>
    rw [Finset.mem_coe, alg1Pool, alg1StepPool]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hact))

/-- **Single-step $\varepsilon$-monotonicity (`V2.tex`, line 382)**: incrementing `j` (increasing
$\varepsilon_j$) cannot decrease the Algorithm 1 utility. -/
theorem channelMutualInfoNat_alg1Mechanism_succ_eps [Finite S] [Fintype X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ) (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjr : j + 1 ≤ r) :
    channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1 him hj1
          (Nat.le_of_succ_le hjr)) ≤
      channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1 him
          (Nat.le_succ_of_le hj1) hjr) := by
  refine channelMutualInfoNat_le_alg1MechanismOfPool P_SX hX _ _ _ _ fun y hy ↦ ?_
  have hact := condXGivenY_mem_alg1ActiveCols P_SX hX _ _ _ y hy
  rw [← alg1UsedCols_eq_activeCols P_SX hX α ε n δ r hi1 hj1] at hact
  refine subset_convexHull ℝ _ ?_
  cases i with
  | zero => omega
  | succ i' =>
    rw [Finset.mem_coe, alg1Pool, alg1StepPool]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hact)

/-- **Monotonicity in $\alpha$ decreasing (`V2.tex`, line 382)**: for $1 \le i_1 \le i_2 \le m$,
$I_{i_1, j}(X; Y) \le I_{i_2, j}(X; Y)$. -/
theorem channelMutualInfoNat_alg1Mechanism_mono_alpha [Finite S] [Fintype X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ) (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i₁ i₂ j : ℕ} (hi₁ : 1 ≤ i₁) (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi₁ (hi.trans hi₂)
          hj1 hjr) ≤
      channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono (hi₁.trans hi) hi₂
          hj1 hjr) := by
  induction i₂, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (Nat.le_of_succ_le hi₂)).trans
      (channelMutualInfoNat_alg1Mechanism_succ_alpha P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn
        hε_mono (hi₁.trans hk) hi₂ hj1 hjr)

/-- **Monotonicity in $\varepsilon$ increasing (`V2.tex`, line 382)**:
for $1 \le j_1 \le j_2 \le r$, $I_{i, j_1}(X; Y) \le I_{i, j_2}(X; Y)$. -/
theorem channelMutualInfoNat_alg1Mechanism_mono_eps [Finite S] [Fintype X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ) (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i j₁ j₂ : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hj₁ : 1 ≤ j₁) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ r) :
    channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1 him hj₁
          (hj.trans hj₂)) ≤
      channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi1 him (hj₁.trans hj)
          hj₂) := by
  induction j₂, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (Nat.le_of_succ_le hj₂)).trans
      (channelMutualInfoNat_alg1Mechanism_succ_eps P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn
        hε_mono hi1 him (hj₁.trans hk) hj₂)

/-- **Joint monotonicity of Algorithm 1 utility (`V2.tex`, lines 378–383)**: for
$1 \le i_1 \le i_2 \le m$ (decreasing $\alpha$) and $1 \le j_1 \le j_2 \le r$ (increasing
$\varepsilon$), $I_{i_1, j_1}(X; Y) \le I_{i_2, j_2}(X; Y)$. -/
theorem channelMutualInfoNat_alg1Mechanism_mono [Finite S] [Fintype X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (α : ℕ → ℝ≥0∞) (ε : ℕ → ℝ) (n : ℕ → ℕ) (δ : ℝ) (m r : ℕ)
    (hα_gt1 : ∀ i, 1 ≤ i → i ≤ m → 1 < α i)
    (hα_anti : ∀ i, 1 ≤ i → i < m → α (i + 1) ≤ α i)
    (hε_nn : 0 ≤ ε 1)
    (hε_mono : ∀ j, 1 ≤ j → j < r → ε j ≤ ε (j + 1))
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : 1 ≤ i₁) (hi : i₁ ≤ i₂) (hi₂ : i₂ ≤ m)
    (hj₁ : 1 ≤ j₁) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ r) :
    channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono hi₁ (hi.trans hi₂)
          hj₁ (hj.trans hj₂)) ≤
      channelMutualInfoNat (marginalX P_SX)
        (alg1Mechanism P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn hε_mono (hi₁.trans hi) hi₂
          (hj₁.trans hj) hj₂) :=
  (channelMutualInfoNat_alg1Mechanism_mono_alpha P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn
    hε_mono hi₁ hi hi₂ hj₁ (hj.trans hj₂)).trans
    (channelMutualInfoNat_alg1Mechanism_mono_eps P_SX hX α ε n δ m r hα_gt1 hα_anti hε_nn
      hε_mono (hi₁.trans hi) hi₂ hj₁ hj hj₂)

end PoolSelectionAndDP

end Papers.arxiv_2406_06990

end
