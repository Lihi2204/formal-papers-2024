module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Oguchi, Mao Shinoda, "Hausdorff
   dimension of the parameters for $(\alpha,\beta)$-transformations with the specification
   property", arXiv:2403.14230 (v1), https://arxiv.org/abs/2403.14230. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14230.SpecificationCriterion
public import Papers.arxiv_2403_14230.ParameterGapAndIFS

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Hausdorff Dimension of Specification Parameters for $(\alpha,\beta)$-Transformations

This module completes the formalization of the main theorem of Oguchi and Shinoda under
standard Lean axioms: for every bounded non-negative integer sequence $\underline{u}$ with
$u_0 = 0$, $\underline{u} \preceq \sigma^n \underline{u}$ for all $n \ge 0$, and
$K = \max_{i \ge 0} u_i < \infty$, the set of parameters $\beta > K + 2$ for which the
$(\alpha(\beta), \beta)$-shift $\Sigma_{\alpha(\beta), \beta}$ has Bowen's specification property
has full Hausdorff dimension $1$.

## Main declarations

* `Papers.arxiv_2403_14230.exists_beta_realizing_expansions` and
  `Papers.arxiv_2403_14230.exists_alpha_beta_realizing_expansions`: realization of admissible
  lower and upper endpoint digit sequences $(\underline{u}, \underline{v})$ by parameters
  $(\alpha(\beta), \beta)$ with exact alphabet size $N$.
* `Papers.arxiv_2403_14230.paramSliceSet`,
  `Papers.arxiv_2403_14230.paramSliceSet_subset_Ioo`,
  `Papers.arxiv_2403_14230.lowerExpansion_eq_of_mem_paramSliceSet`, and
  `Papers.arxiv_2403_14230.hasSubshiftSpecification_of_mem_paramSliceSet`: the parameter slice
  $E_N$, its localization inside $(N - 1 - \alpha_N, N)$, recovery of $\underline{u}$, emptiness
  of both endpoint match-length sets, and the resulting specification property of
  $\Sigma_{\alpha(\beta), \beta}$.
* `Papers.arxiv_2403_14230.digitMap`,
  `Papers.arxiv_2403_14230.image_digitMap_paramSliceSet_eq_ifsAttractorSet`,
  `Papers.arxiv_2403_14230.dimH_image_digitMap_paramSliceSet`,
  `Papers.arxiv_2403_14230.erratumSeq`, and
  `Papers.arxiv_2403_14230.dimH_image_digitMap_paramSliceSet_four_ne`: the base-$N$ digit coding
  map $\varphi : E_N \to [0, 1]$, identification of $\varphi(E_N)$ with the homogeneous IFS
  attractor $\Lambda_N$ of Hausdorff dimension $\frac{\log(N - 2)}{\log N}$, and the explicit
  $N = 4$ witness distinguishing $\frac{\log(N - 2)}{\log N}$ from $\frac{\log(N - 3)}{\log N}$.
* `Papers.arxiv_2403_14230.exists_lipschitz_digitMap_paramSliceSet` and
  `Papers.arxiv_2403_14230.le_dimH_paramSliceSet`: Lipschitz continuity of $\varphi$ on $E_N$
  and the lower bound $\frac{\log(N - 2)}{\log N} \le \dim_H E_N$.
* `Papers.arxiv_2403_14230.dimH_specification_params_eq_one`,
  `Papers.arxiv_2403_14230.dimH_specification_params_sSup_eq_one`, and
  `Papers.arxiv_2403_14230.nonvacuous_dimH_specification_params_erratumSeq`: full Hausdorff
  dimension $\dim_H \{\beta > K + 2 : \Sigma_{\alpha(\beta), \beta}\text{ has specification}\} = 1$
  and an explicit intended-domain witness with $\alpha(\beta) = 1 / \beta \in (0, 1)$.

## Source correspondence

* `240321alpha_beta_Hausdorff.tex` (`arXiv:2403.14230v1`):
  - Section 1, Theorem 1 (`\label{maintheorem}`, lines 159–169):
    `dimH_specification_params_eq_one`, `dimH_specification_params_sSup_eq_one`, and
    `nonvacuous_dimH_specification_params_erratumSeq`.
  - Section 3, Lemma 3.1 (`\label{onetoone}`, lines 345–384):
    `exists_beta_realizing_expansions` and `exists_alpha_beta_realizing_expansions`.
  - Section 3, parameter slice $E_N$ and specification deduction (lines 387–405):
    `paramSliceSet`, `paramSliceSet_subset_Ioo`, `paramSliceSet_subset_Ioc`,
    `alphaParam_le_alphaBound_of_mem_paramSliceSet`, `lowerExpansion_eq_of_mem_paramSliceSet`,
    `upperMatchLengths_eq_empty_of_mem_paramSliceSet`,
    `lowerMatchLengths_eq_empty_of_mem_paramSliceSet`, and
    `hasSubshiftSpecification_of_mem_paramSliceSet`.
  - Section 3, coding map $\varphi$ and IFS attractor dimension (lines 406–420):
    `digitMap`, `mapsTo_digitMap_paramSliceSet_Icc`,
    `image_digitMap_paramSliceSet_eq_ifsAttractorSet`,
    `image_digitMap_paramSliceSet_self_similar`, `dimH_image_digitMap_paramSliceSet`,
    `erratumSeq`, and `dimH_image_digitMap_paramSliceSet_four_ne`.
  - Section 3, Lemma 3.2 (`\label{Lip}`, lines 422–435 and 437–518):
    `exists_lipschitz_digitMap_paramSliceSet`,
    `exists_lipschitz_digitMap_paramSliceSet_of_isGreatest`, and `le_dimH_paramSliceSet`.

## Formalization Notes

In Section 3 (lines 416–420 and 433), the similarity-dimension equation
$\sum_{i=1}^{N-2} (1 / N)^s = 1$ has $N - 2$ summands and therefore yields
$\dim_H \varphi(E_N) = \frac{\log(N - 2)}{\log N}$ rather than $\frac{\log(N - 3)}{\log N}$, as
verified by `dimH_image_digitMap_paramSliceSet` and `dimH_image_digitMap_paramSliceSet_four_ne`
(for $N = 4$, $\dim_H \varphi(E_4) = 1 / 2 \ne 0$). Because both expressions converge to $1$ as
$N \to \infty$, the conclusion of the main theorem is unaffected; see
`README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_14230

/-! ### Endpoint realization along the parameter curve -/

section EndpointRealization

/-- General parameter-curve realization: for bounded non-negative integer sequences `u` (`u 0 = 0`,
`u ≤ shift n u`, `u i ≤ K`) and `v` (`v 0 = N - 1`, `1 ≤ v i ≤ N - 2` for `i ≥ 1`) with
`K + 3 ≤ N`, there exists `β ∈ (N - 1 - alphaBound K N, N)` such that `(alphaParam u β, β)`
simultaneously realizes `u` as `lowerExpansion` and `v` as `upperExpansion` on an alphabet of
cardinality `N`. -/
theorem exists_beta_realizing_expansions {u v : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N)
    (hv0 : v 0 = N - 1) (hv : ∀ i : ℕ, 1 ≤ i → 1 ≤ v i ∧ v i ≤ N - 2) :
    ∃ β : ℝ, (N : ℝ) - 2 < β ∧
      (N : ℝ) - 1 - alphaBound K N < β ∧ β < (N : ℝ) ∧
      0 ≤ alphaParam u β ∧ alphaParam u β < 1 ∧
      0 = ∑' i : ℕ, ((u i : ℝ) - alphaParam u β) / β ^ (i + 1) ∧
      1 = ∑' i : ℕ, ((v i : ℝ) - alphaParam u β) / β ^ (i + 1) ∧
      alphaBetaAlphabetSize (alphaParam u β) β = N ∧
      (∀ i : ℕ, (lowerExpansion (alphaParam u β) β i : ℕ) = u i) ∧
      (∀ i : ℕ, (upperExpansion (alphaParam u β) β i : ℕ) = v i) := by
  obtain ⟨β, ⟨hβ_gt_N2, hhasSum, ⟨hβ_lo, hβ_hi, hβ2, hβK1⟩,
    ⟨hlow0, hlow_mem, hlow_rec⟩, ⟨hup0, hup_mem, hup_rec, hceil⟩⟩, -⟩ :=
    existsUnique_beta_realizing_series hu0 hu_lex huK hN hv0 hv
  have hβ1 : 1 < β := by linarith
  have hα0 : 0 ≤ alphaParam u β := alphaParam_nonneg u hβ1
  have hα1 : alphaParam u β < 1 := alphaParam_lt_one hu0 huK hβ1 (by linarith)
  have hA : alphaBetaAlphabetSize (alphaParam u β) β = N := by
    rw [alphaBetaAlphabetSize_eq_ceil hα0 hβ1, hceil]
  have hup_Ioc : ∀ n : ℕ, upperOrbitSeq u v β n ∈ Set.Ioc (0 : ℝ) 1 := fun n ↦ by
    rcases n with _ | m
    · rw [hup0]; exact ⟨zero_lt_one, le_rfl⟩
    · exact Set.Ioo_subset_Ioc_self (hup_mem (m + 1) (Nat.succ_pos m))
  refine ⟨β, hβ_gt_N2, hβ_lo, hβ_hi, hα0, hα1, tsum_u_sub_alphaParam huK hβ1,
    hhasSum.tsum_eq.symm, hA,
    fun i ↦ (lowerExpansion_eq_of_orbit hα0 hβ1 hlow0 hlow_mem hlow_rec i).2,
    fun i ↦ (upperExpansion_eq_of_orbit hα0 hβ1 hup0 hup_Ioc hup_rec i).2⟩

/-- Realization of endpoint expansions $(\underline{u}, \underline{v})$ by parameters
$(\alpha, \beta) \in (0, 1) \times (1, \infty)$: when $u_0 = 0$,
$\underline{u} \prec \sigma^n \underline{u}$ for all $n \ge 1$, $K = \max_{i \ge 0} u_i$,
$K + 3 \le N$, $v_0 = N - 1$, and $1 \le v_i \le N - 2$ for all $i \ge 1$, there exist
$\alpha \in (0, 1)$ and $\beta > 1$ satisfying the series identities for $0$ and $1$, alphabet
size $\lceil \alpha + \beta \rceil = N$, $\underline{u}^{\alpha,\beta} = \underline{u}$, and
$\underline{v}^{\alpha,\beta} = \underline{v}$. -/
theorem exists_alpha_beta_realizing_expansions {u : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, 1 ≤ n → toLex u < toLex (SymbolicDynamics.FullShift.shift n u))
    (hK : IsGreatest (Set.range u) K) (hN : K + 3 ≤ N)
    (v : ℕ → Fin N) (hv0 : (v 0 : ℕ) = N - 1)
    (hv : ∀ i : ℕ, 1 ≤ i → 1 ≤ (v i : ℕ) ∧ (v i : ℕ) ≤ N - 2) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ β ∈ Set.Ioi (1 : ℝ),
      0 = ∑' i : ℕ, ((u i : ℝ) - α) / β ^ (i + 1) ∧
      1 = ∑' i : ℕ, (((v i : ℕ) : ℝ) - α) / β ^ (i + 1) ∧
      ∃ hA : alphaBetaAlphabetSize α β = N,
        (∀ i : ℕ, (lowerExpansion α β i : ℕ) = u i) ∧
        (∀ i : ℕ, Fin.cast hA (upperExpansion α β i) = v i) := by
  have hu_lex_le : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u) := fun n ↦ by
    rcases n with _ | m
    · simp
    · exact (hu_lex (m + 1) (Nat.succ_pos m)).le
  have huK : ∀ i : ℕ, u i ≤ K := fun i ↦ hK.2 ⟨i, rfl⟩
  have hne : ∃ i : ℕ, u i ≠ 0 := by
    by_contra! hall
    have hsh : SymbolicDynamics.FullShift.shift 1 u = u := by
      ext i; simp [hall]
    exact (hu_lex 1 le_rfl).ne (congrArg toLex hsh.symm)
  obtain ⟨β, hβ_gt_N2, -, -, -, hα1, hsum_u, hsum_v, hA, hlow, hup⟩ :=
    exists_beta_realizing_expansions hu0 hu_lex_le huK hN hv0 hv
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hβ1 : 1 < β := by linarith
  have hα_pos : 0 < alphaParam u β := alphaParam_pos_of_exists_ne_zero huK hβ1 hne
  refine ⟨alphaParam u β, ⟨hα_pos, hα1⟩, β, hβ1, hsum_u, hsum_v, hA, hlow, fun i ↦ ?_⟩
  cases hA
  exact Fin.ext (hup i)

end EndpointRealization

/-! ### The parameter slice $E_N$ and its specification property -/

section ParameterSlice

/-- The parameter slice $E_N$ consisting of parameters $\beta > N - 2$ whose upper endpoint
expansion $\underline{v}^{\alpha(\beta), \beta}$ starts with $N - 1$ and has all subsequent digits
in $\{1, \dots, N - 2\}$. -/
def paramSliceSet (u : ℕ → ℕ) (N : ℕ) : Set ℝ :=
  {β : ℝ | (N : ℝ) - 2 < β ∧
    (upperExpansion (alphaParam u β) β 0 : ℕ) = N - 1 ∧
    ∀ i : ℕ, 1 ≤ i →
      1 ≤ (upperExpansion (alphaParam u β) β i : ℕ) ∧
      (upperExpansion (alphaParam u β) β i : ℕ) ≤ N - 2}

/-- Explicit unfolding equation for `paramSliceSet`. -/
theorem paramSliceSet_def (u : ℕ → ℕ) (N : ℕ) :
    paramSliceSet u N =
      {β : ℝ | (N : ℝ) - 2 < β ∧
        (upperExpansion (alphaParam u β) β 0 : ℕ) = N - 1 ∧
        ∀ i : ℕ, 1 ≤ i →
          1 ≤ (upperExpansion (alphaParam u β) β i : ℕ) ∧
          (upperExpansion (alphaParam u β) β i : ℕ) ≤ N - 2} := by rfl

/-- Membership characterization for `paramSliceSet u N`. -/
@[simp, grind =]
theorem mem_paramSliceSet_iff {u : ℕ → ℕ} {N : ℕ} {β : ℝ} :
    β ∈ paramSliceSet u N ↔
      (N : ℝ) - 2 < β ∧
      (upperExpansion (alphaParam u β) β 0 : ℕ) = N - 1 ∧
      ∀ i : ℕ, 1 ≤ i →
        1 ≤ (upperExpansion (alphaParam u β) β i : ℕ) ∧
        (upperExpansion (alphaParam u β) β i : ℕ) ≤ N - 2 := by rfl

/-- Every `β ∈ paramSliceSet u N` coincides with the unique analytic realization parameter for its
own upper digit sequence `i ↦ (upperExpansion (alphaParam u β) β i : ℕ)`. -/
private lemma mem_paramSliceSet_realization {u : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N) {β : ℝ} (hβ : β ∈ paramSliceSet u N) :
    let v : ℕ → ℕ := fun i ↦ (upperExpansion (alphaParam u β) β i : ℕ)
    ((N : ℝ) - 1 - alphaBound K N < β ∧ β < (N : ℝ) ∧ 2 < β ∧ (K : ℝ) + 1 < β) ∧
      0 ≤ alphaParam u β ∧ alphaParam u β < 1 ∧
      (∀ i : ℕ, (lowerExpansion (alphaParam u β) β i : ℕ) = u i) ∧
      upperOrbitSeq u v β 0 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → upperOrbitSeq u v β n ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ n : ℕ, β * upperOrbitSeq u v β n + alphaParam u β =
        (v n : ℝ) + upperOrbitSeq u v β (n + 1)) := by
  rcases mem_paramSliceSet_iff.mp hβ with ⟨hβ_gt, hv0, hv⟩
  let v : ℕ → ℕ := fun i ↦ (upperExpansion (alphaParam u β) β i : ℕ)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hβ1 : 1 < β := by linarith
  have hα0 : 0 ≤ alphaParam u β := alphaParam_nonneg u hβ1
  have hs_β : HasSum (fun i : ℕ ↦ ((v i : ℝ) - alphaParam u β) / β ^ (i + 1)) 1 :=
    hasSum_upperExpansion hα0 hβ1
  obtain ⟨β₀, ⟨hβ₀_gt, hs_β₀, hbounds₀, ⟨hlow0, hlow_mem, hlow_rec⟩,
    ⟨hup0, hup_mem, hup_rec, -⟩⟩, -⟩ :=
    existsUnique_beta_realizing_series hu0 hu_lex huK hN hv0 hv
  have h_eq : β = β₀ :=
    eq_of_hasSum_realizing_series hu0 huK hN hv0 hv hβ_gt hβ₀_gt hs_β hs_β₀
  subst h_eq
  have hα1 : alphaParam u β < 1 := alphaParam_lt_one hu0 huK hβ1 (by linarith [hbounds₀.2.2.2])
  have hlow : ∀ i : ℕ, (lowerExpansion (alphaParam u β) β i : ℕ) = u i :=
    fun i ↦ (lowerExpansion_eq_of_orbit hα0 hβ1 hlow0 hlow_mem hlow_rec i).2
  exact ⟨hbounds₀, hα0, hα1, hlow, hup0, hup_mem, hup_rec⟩

/-- The parameter slice $E_N$ is contained in the open interval $(N - 1 - \alpha_N, N)$. -/
theorem paramSliceSet_subset_Ioo {u : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N) :
    paramSliceSet u N ⊆ Set.Ioo ((N : ℝ) - 1 - alphaBound K N) (N : ℝ) := by
  intro _ hβ
  obtain ⟨hbounds, -⟩ := mem_paramSliceSet_realization hu0 hu_lex huK hN hβ
  exact ⟨hbounds.1, hbounds.2.1⟩

/-- The parameter slice $E_N$ is contained in the half-open interval $(N - 1 - \alpha_N, N]$. -/
theorem paramSliceSet_subset_Ioc {u : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N) :
    paramSliceSet u N ⊆ Set.Ioc ((N : ℝ) - 1 - alphaBound K N) (N : ℝ) :=
  (paramSliceSet_subset_Ioo hu0 hu_lex huK hN).trans Set.Ioo_subset_Ioc_self

/-- On $E_N$, the parameter curve satisfies $\alpha(\beta) \le \alpha_N = K / (N - 2)$. -/
theorem alphaParam_le_alphaBound_of_mem_paramSliceSet {u : ℕ → ℕ} {K N : ℕ}
    (hu0 : u 0 = 0) (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N)
    {β : ℝ} (hβ : β ∈ paramSliceSet u N) :
    alphaParam u β ≤ alphaBound K N := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hβ_gt : (N : ℝ) - 2 < β := (mem_paramSliceSet_iff.mp hβ).1
  have hβ1 : 1 < β := by linarith
  rw [alphaBound_apply]
  exact (alphaParam_le_div hu0 huK hβ1).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg K) (by linarith) hβ_gt.le)

/-- Every parameter $\beta \in E_N$ recovers $\underline{u}$ as its lower endpoint expansion
$\underline{u}^{\alpha(\beta), \beta}$. -/
theorem lowerExpansion_eq_of_mem_paramSliceSet {u : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N)
    {β : ℝ} (hβ : β ∈ paramSliceSet u N) (i : ℕ) :
    (lowerExpansion (alphaParam u β) β i : ℕ) = u i :=
  (mem_paramSliceSet_realization hu0 hu_lex huK hN hβ).2.2.2.1 i

/-- For every $\beta \in E_N$, the upper match-length set $D(\underline{u}^{\alpha(\beta), \beta})$
is empty because $v_0^{\alpha(\beta), \beta} = N - 1 > K \ge u_j$. -/
theorem upperMatchLengths_eq_empty_of_mem_paramSliceSet {u : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N)
    {β : ℝ} (hβ : β ∈ paramSliceSet u N) :
    upperMatchLengths (alphaParam u β) β = ∅ := by
  refine upperMatchLengths_eq_empty_of_forall_ne fun j _ heq ↦ ?_
  have hval : (upperExpansion (alphaParam u β) β 0 : ℕ) =
      (lowerExpansion (alphaParam u β) β j : ℕ) := congrArg Fin.val heq
  rw [(mem_paramSliceSet_iff.mp hβ).2.1,
    lowerExpansion_eq_of_mem_paramSliceSet hu0 hu_lex huK hN hβ j] at hval
  have := huK j
  omega

/-- For every $\beta \in E_N$, the lower match-length set $D(\underline{v}^{\alpha(\beta), \beta})$
is empty because $u_0^{\alpha(\beta), \beta} = 0 < 1 \le v_j^{\alpha(\beta), \beta}$ for
$j \ge 1$. -/
theorem lowerMatchLengths_eq_empty_of_mem_paramSliceSet {u : ℕ → ℕ} {K N : ℕ}
    (hu0 : u 0 = 0) (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N)
    {β : ℝ} (hβ : β ∈ paramSliceSet u N) :
    lowerMatchLengths (alphaParam u β) β = ∅ := by
  have hK3 : (K : ℝ) + 3 ≤ N := by exact_mod_cast hN
  have hβ_gt : (N : ℝ) - 2 < β := (mem_paramSliceSet_iff.mp hβ).1
  have hβ1 : 1 < β := by linarith
  have hα0 : 0 ≤ alphaParam u β := alphaParam_nonneg u hβ1
  have hα1 : alphaParam u β < 1 := alphaParam_lt_one hu0 huK hβ1 (by linarith)
  refine lowerMatchLengths_eq_empty_of_forall_ne fun j hj heq ↦ ?_
  have hval : (lowerExpansion (alphaParam u β) β 0 : ℕ) =
      (upperExpansion (alphaParam u β) β j : ℕ) := congrArg Fin.val heq
  rw [lowerExpansion_zero hα0 hα1 hβ1, Fin.val_zero] at hval
  have hj1 := ((mem_paramSliceSet_iff.mp hβ).2.2 j hj).1
  omega

/-- Every parameter $\beta \in E_N$ yields an $(\alpha(\beta), \beta)$-shift
$\Sigma_{\alpha(\beta), \beta}$ satisfying Bowen's specification property. -/
theorem hasSubshiftSpecification_of_mem_paramSliceSet {u : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N)
    {β : ℝ} (hβ : β ∈ paramSliceSet u N) :
    HasSubshiftSpecification (alphaBetaShift (alphaParam u β) β) := by
  obtain ⟨⟨-, -, hβ2, -⟩, hα0, hα1, -⟩ := mem_paramSliceSet_realization hu0 hu_lex huK hN hβ
  exact hasSubshiftSpecification_alphaBetaShift_of_eq_empty hα0 hα1 hβ2
    (upperMatchLengths_eq_empty_of_mem_paramSliceSet hu0 hu_lex huK hN hβ)
    (lowerMatchLengths_eq_empty_of_mem_paramSliceSet hu0 huK hN hβ)

end ParameterSlice

/-! ### Base-$N$ digit coding map, IFS attractor, and dimension formula -/

section DigitCodingAndDimension

/-- The base-$N$ digit coding map $\varphi(\beta) = \sum_{k=1}^\infty v_k^{\alpha(\beta), \beta}
/ N^k$ associated with the upper endpoint expansion along $\alpha(\beta)$. -/
noncomputable def digitMap (u : ℕ → ℕ) (N : ℕ) (β : ℝ) : ℝ :=
  ∑' k : ℕ, ((upperExpansion (alphaParam u β) β (k + 1) : ℕ) : ℝ) / (N : ℝ) ^ (k + 1)

/-- Explicit unfolding equation for `digitMap`. -/
theorem digitMap_def (u : ℕ → ℕ) (N : ℕ) (β : ℝ) :
    digitMap u N β =
      ∑' k : ℕ, ((upperExpansion (alphaParam u β) β (k + 1) : ℕ) : ℝ) / (N : ℝ) ^ (k + 1) := by rfl

/-- Pointwise evaluation formula for `digitMap`. -/
@[simp, grind =]
theorem digitMap_apply (u : ℕ → ℕ) (N : ℕ) (β : ℝ) :
    digitMap u N β =
      ∑' k : ℕ, ((upperExpansion (alphaParam u β) β (k + 1) : ℕ) : ℝ) / (N : ℝ) ^ (k + 1) := by rfl

/-- Every point of `paramSliceSet u N` forces `3 ≤ N` via the digit constraint
`1 ≤ v_1 ≤ N - 2`. -/
private lemma three_le_of_mem_paramSliceSet {u : ℕ → ℕ} {N : ℕ} {β : ℝ}
    (hβ : β ∈ paramSliceSet u N) : 3 ≤ N := by
  have h1 := (mem_paramSliceSet_iff.mp hβ).2.2 1 le_rfl
  omega

/-- `digitMap u N` maps `paramSliceSet u N` into the unit interval `[0, 1]`. -/
theorem mapsTo_digitMap_paramSliceSet_Icc (u : ℕ → ℕ) (N : ℕ) :
    Set.MapsTo (digitMap u N) (paramSliceSet u N) (Set.Icc (0 : ℝ) 1) := by
  intro β hβ
  have hN3 : 3 ≤ N := three_le_of_mem_paramSliceSet hβ
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hv := (mem_paramSliceSet_iff.mp hβ).2.2
  have hs := summable_u_div_pow
    (u := fun k ↦ (upperExpansion (alphaParam u β) β (k + 1) : ℕ)) (K := N - 2)
    (fun k ↦ (hv (k + 1) (Nat.succ_pos k)).2) hN1
  rw [Set.mem_Icc, digitMap_apply]
  refine ⟨tsum_nonneg fun k ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hN0.le _), ?_⟩
  have hone : (((N : ℝ) - 1) / ((N : ℝ) - 1)) = 1 := div_self (sub_pos.mpr hN1).ne'
  have hconst : Summable fun k : ℕ ↦ ((N : ℝ) - 1) / (N : ℝ) ^ (k + 1) := by
    refine (summable_u_div_pow (u := fun _ ↦ N - 1) (K := N - 1) (fun _ ↦ le_rfl) hN1).congr
      fun k ↦ ?_
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [← hone, ← tsum_const_div_pow_succ ((N : ℝ) - 1) hN1]
  refine hs.tsum_le_tsum (fun k ↦ ?_) hconst
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hN0.le _)
  have hle : ((upperExpansion (alphaParam u β) β (k + 1) : ℕ) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
    exact_mod_cast (hv (k + 1) (Nat.succ_pos k)).2
  rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_two] at hle
  linarith

/-- The image $\varphi(E_N)$ coincides with the homogeneous IFS attractor $\Lambda_N$. -/
theorem image_digitMap_paramSliceSet_eq_ifsAttractorSet {u : ℕ → ℕ} {K N : ℕ}
    (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N) :
    digitMap u N '' paramSliceSet u N = ifsAttractorSet N := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨β, hβ, rfl⟩
    have hv := (mem_paramSliceSet_iff.mp hβ).2.2
    let α : ℕ → Fin (N - 2) := fun k ↦
      ⟨(upperExpansion (alphaParam u β) β (k + 1) : ℕ) - 1, by
        have hk := hv (k + 1) (Nat.succ_pos k)
        omega⟩
    rw [mem_ifsAttractorSet_iff]
    refine ⟨α, ?_⟩
    rw [ifsCodingMap_apply, digitMap_apply]
    refine tsum_congr fun k ↦ ?_
    have hk1 : 1 ≤ (upperExpansion (alphaParam u β) β (k + 1) : ℕ) :=
      (hv (k + 1) (Nat.succ_pos k)).1
    have hval : (α k).1 + 1 = (upperExpansion (alphaParam u β) β (k + 1) : ℕ) :=
      Nat.sub_add_cancel hk1
    rw [hval]
  · intro x hx
    rw [mem_ifsAttractorSet_iff] at hx
    obtain ⟨α, rfl⟩ := hx
    let v : ℕ → ℕ := fun i ↦ match i with
      | 0 => N - 1
      | k + 1 => (α k).1 + 1
    have hv : ∀ i : ℕ, 1 ≤ i → 1 ≤ v i ∧ v i ≤ N - 2 := fun i hi ↦ by
      rcases i with _ | k
      · omega
      · dsimp only [v]
        exact ⟨Nat.succ_pos _, by have := (α k).isLt; omega⟩
    obtain ⟨β, hβ_gt, -, -, -, -, -, -, -, -, hup⟩ :=
      exists_beta_realizing_expansions hu0 hu_lex huK hN rfl hv
    have hβ_mem : β ∈ paramSliceSet u N :=
      mem_paramSliceSet_iff.mpr ⟨hβ_gt, hup 0, fun i hi ↦ by rw [hup i]; exact hv i hi⟩
    refine ⟨β, hβ_mem, ?_⟩
    rw [digitMap_apply, ifsCodingMap_apply]
    exact tsum_congr fun k ↦ by rw [hup (k + 1)]

/-- Self-similarity identity $\varphi(E_N) = \bigcup_{i=0}^{N-3} \psi_i(\varphi(E_N))$ for the
digit-coded parameter slice. -/
theorem image_digitMap_paramSliceSet_self_similar {u : ℕ → ℕ} {K N : ℕ}
    (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N) :
    digitMap u N '' paramSliceSet u N =
      ⋃ i : Fin (N - 2), ifsMap N i '' (digitMap u N '' paramSliceSet u N) := by
  rw [image_digitMap_paramSliceSet_eq_ifsAttractorSet hu0 hu_lex huK hN]
  exact ifsAttractorSet_eq_iUnion (by omega)

/-- Exact Hausdorff dimension $\dim_H \varphi(E_N) = \frac{\log(N - 2)}{\log N}$ for all
$N \ge K + 3$. -/
theorem dimH_image_digitMap_paramSliceSet {u : ℕ → ℕ} {K N : ℕ}
    (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N) :
    dimH (digitMap u N '' paramSliceSet u N) =
      ENNReal.ofReal (Real.log ((N - 2 : ℕ) : ℝ) / Real.log (N : ℝ)) := by
  rw [image_digitMap_paramSliceSet_eq_ifsAttractorSet hu0 hu_lex huK hN]
  by_cases hN4 : 4 ≤ N
  · exact dimH_ifsAttractorSet hN4
  · have hN3 : N = 3 := by omega
    subst hN3
    have hsub : (ifsAttractorSet 3).Subsingleton := by
      rw [ifsAttractorSet_def]
      rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
      have hfn : α = β :=
        funext fun k ↦ Fin.ext (by have := (α k).isLt; have := (β k).isLt; omega)
      rw [hfn]
    rw [dimH_subsingleton hsub]
    norm_num

/-- Benchmark sequence $0 1^\infty$ (`erratumSeq 0 = 0` and `erratumSeq i = 1` for `i ≥ 1`),
satisfying $u_0 = 0$, $\underline{u} \prec \sigma^n \underline{u}$ for all $n \ge 1$, and
$\max_{i \ge 0} u_i = 1$. -/
def erratumSeq (i : ℕ) : ℕ := if i = 0 then 0 else 1

/-- Explicit unfolding equation for `erratumSeq`. -/
theorem erratumSeq_def (i : ℕ) : erratumSeq i = if i = 0 then 0 else 1 := by rfl

/-- Initial value `erratumSeq 0 = 0`. -/
@[simp]
theorem erratumSeq_zero : erratumSeq 0 = 0 := by rfl

/-- Value `erratumSeq i = 1` at every positive index `i ≠ 0`. -/
theorem erratumSeq_of_ne_zero {i : ℕ} (hi : i ≠ 0) : erratumSeq i = 1 := by
  simp [erratumSeq_def, hi]

/-- Explicit $K = 1, N = 4$ witness satisfying all standing lower-sequence hypotheses and showing
that $\dim_H \varphi(E_4) = 1 / 2 \ne \frac{\log(4 - 3)}{\log 4} = 0$. -/
theorem dimH_image_digitMap_paramSliceSet_four_ne :
    erratumSeq 0 = 0 ∧
    (∀ n : ℕ, 1 ≤ n →
      toLex erratumSeq < toLex (SymbolicDynamics.FullShift.shift n erratumSeq)) ∧
    IsGreatest (Set.range erratumSeq) 1 ∧
    (∃ i : ℕ, erratumSeq i ≠ 0) ∧
    1 + 3 ≤ 4 ∧
    dimH (digitMap erratumSeq 4 '' paramSliceSet erratumSeq 4) = (1 / 2 : ℝ≥0∞) ∧
    dimH (digitMap erratumSeq 4 '' paramSliceSet erratumSeq 4) ≠
      ENNReal.ofReal (Real.log ((4 - 3 : ℕ) : ℝ) / Real.log (4 : ℝ)) := by
  have hlex_lt : ∀ n : ℕ, 1 ≤ n →
      toLex erratumSeq < toLex (SymbolicDynamics.FullShift.shift n erratumSeq) := fun n hn ↦ by
    refine ⟨0, fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_⟩
    change erratumSeq 0 < SymbolicDynamics.FullShift.shift n erratumSeq 0
    rw [SymbolicDynamics.FullShift.shift_apply, erratumSeq_zero,
      erratumSeq_of_ne_zero (by omega)]
    exact Nat.zero_lt_one
  have hlex_le : ∀ n : ℕ,
      toLex erratumSeq ≤ toLex (SymbolicDynamics.FullShift.shift n erratumSeq) := fun n ↦ by
    rcases n with _ | m
    · simp
    · exact (hlex_lt (m + 1) (Nat.succ_pos m)).le
  have huK : ∀ i : ℕ, erratumSeq i ≤ 1 := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [erratumSeq_of_ne_zero hi]
  have hK : IsGreatest (Set.range erratumSeq) 1 :=
    ⟨⟨1, erratumSeq_of_ne_zero one_ne_zero⟩, by rintro _ ⟨i, rfl⟩; exact huK i⟩
  have hdim : dimH (digitMap erratumSeq 4 '' paramSliceSet erratumSeq 4) = (1 / 2 : ℝ≥0∞) := by
    rw [dimH_image_digitMap_paramSliceSet erratumSeq_zero hlex_le huK (K := 1) (by decide)]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hratio : Real.log ((4 - 2 : ℕ) : ℝ) / Real.log ((4 : ℕ) : ℝ) = (1 / 2 : ℝ) := by
      have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have h2 : ((4 - 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2, h4, Real.log_pow, Nat.cast_ofNat]
      field_simp [hlog2]
    rw [hratio, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
  refine ⟨erratumSeq_zero, hlex_lt, hK, ⟨1, by rw [erratumSeq_of_ne_zero one_ne_zero]; decide⟩,
    by decide, hdim, ?_⟩
  rw [hdim]
  have hrhs : ENNReal.ofReal (Real.log ((4 - 3 : ℕ) : ℝ) / Real.log (4 : ℝ)) = 0 := by norm_num
  rw [hrhs, one_div]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.ofNat_ne_top)

end DigitCodingAndDimension

/-! ### Lipschitz property of $\varphi$ on $E_N$ and Hausdorff dimension lower bound -/

section LipschitzBound

/-- Prefix-agreement upper bound: if `β, β' ∈ paramSliceSet u N` share their first `n + 1` upper
digits (`0 ≤ i ≤ n`), then `|digitMap u N β - digitMap u N β'| ≤ 1 / N ^ n`. -/
private lemma abs_digitMap_sub_le_inv_pow {u : ℕ → ℕ} {N n : ℕ} {β β' : ℝ}
    (hβ : β ∈ paramSliceSet u N) (hβ' : β' ∈ paramSliceSet u N)
    (hagree : ∀ i : ℕ, i ≤ n →
      (upperExpansion (alphaParam u β) β i : ℕ) =
        (upperExpansion (alphaParam u β') β' i : ℕ)) :
    |digitMap u N β - digitMap u N β'| ≤ 1 / (N : ℝ) ^ n := by
  have hN3 : 3 ≤ N := three_le_of_mem_paramSliceSet hβ
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hv := (mem_paramSliceSet_iff.mp hβ).2.2
  have hv' := (mem_paramSliceSet_iff.mp hβ').2.2
  let a : ℕ → ℕ := fun k ↦ (upperExpansion (alphaParam u β) β (k + 1) : ℕ)
  let b : ℕ → ℕ := fun k ↦ (upperExpansion (alphaParam u β') β' (k + 1) : ℕ)
  have hsa : Summable fun k : ℕ ↦ (a k : ℝ) / (N : ℝ) ^ (k + 1) :=
    summable_u_div_pow (K := N - 2) (fun k ↦ (hv (k + 1) (Nat.succ_pos k)).2) hN1
  have hsb : Summable fun k : ℕ ↦ (b k : ℝ) / (N : ℝ) ^ (k + 1) :=
    summable_u_div_pow (K := N - 2) (fun k ↦ (hv' (k + 1) (Nat.succ_pos k)).2) hN1
  have hsdiff : Summable fun k : ℕ ↦ ((a k : ℝ) - (b k : ℝ)) / (N : ℝ) ^ (k + 1) :=
    (hsa.sub hsb).congr fun k ↦ by rw [sub_div]
  have hsub_eq : digitMap u N β - digitMap u N β' =
      ∑' j : ℕ, ((a (j + n) : ℝ) - (b (j + n) : ℝ)) / (N : ℝ) ^ (j + n + 1) := by
    rw [digitMap_apply, digitMap_apply, ← hsa.tsum_sub hsb]
    have hcongr : ∑' k : ℕ, ((a k : ℝ) / (N : ℝ) ^ (k + 1) - (b k : ℝ) / (N : ℝ) ^ (k + 1)) =
        ∑' k : ℕ, ((a k : ℝ) - (b k : ℝ)) / (N : ℝ) ^ (k + 1) :=
      tsum_congr fun k ↦ (sub_div _ _ _).symm
    rw [hcongr, ← hsdiff.sum_add_tsum_nat_add n]
    have hhead : ∑ k ∈ Finset.range n, ((a k : ℝ) - (b k : ℝ)) / (N : ℝ) ^ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk_le : k + 1 ≤ n := Finset.mem_range.mp hk
        have heq : a k = b k := hagree (k + 1) hk_le
        rw [heq, sub_self, zero_div]
    rw [hhead, zero_add]
  have hmaj_sum : Summable fun j : ℕ ↦
      (1 / (N : ℝ) ^ n) * (((N : ℝ) - 1) / (N : ℝ) ^ (j + 1)) := by
    refine ((summable_u_div_pow (u := fun _ ↦ N - 1) (K := N - 1) (fun _ ↦ le_rfl) hN1).mul_left
      (1 / (N : ℝ) ^ n)).congr fun j ↦ ?_
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hterm_le : ∀ j : ℕ,
      ‖((a (j + n) : ℝ) - (b (j + n) : ℝ)) / (N : ℝ) ^ (j + n + 1)‖ ≤
        (1 / (N : ℝ) ^ n) * (((N : ℝ) - 1) / (N : ℝ) ^ (j + 1)) := fun j ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hN0 _),
      show j + n + 1 = (j + 1) + n by omega, pow_add, one_div_mul_eq_div, div_div]
    refine div_le_div_of_nonneg_right ?_
      (mul_nonneg (pow_nonneg hN0.le (j + 1)) (pow_nonneg hN0.le n))
    have ha_le : (a (j + n) : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : (a (j + n) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
        exact_mod_cast (hv (j + n + 1) (Nat.succ_pos _)).2
      rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_two] at h1
      linarith
    have hb_le : (b (j + n) : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : (b (j + n) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
        exact_mod_cast (hv' (j + n + 1) (Nat.succ_pos _)).2
      rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_two] at h1
      linarith
    have ha0 : 0 ≤ (a (j + n) : ℝ) := Nat.cast_nonneg _
    have hb0 : 0 ≤ (b (j + n) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsnorm : Summable fun j : ℕ ↦
      ‖((a (j + n) : ℝ) - (b (j + n) : ℝ)) / (N : ℝ) ^ (j + n + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum
  rw [hsub_eq, ← Real.norm_eq_abs]
  calc
    ‖∑' j : ℕ, ((a (j + n) : ℝ) - (b (j + n) : ℝ)) / (N : ℝ) ^ (j + n + 1)‖
        ≤ ∑' j : ℕ, ‖((a (j + n) : ℝ) - (b (j + n) : ℝ)) / (N : ℝ) ^ (j + n + 1)‖ :=
      norm_tsum_le_tsum_norm hsnorm
    _ ≤ ∑' j : ℕ, (1 / (N : ℝ) ^ n) * (((N : ℝ) - 1) / (N : ℝ) ^ (j + 1)) :=
      hsnorm.tsum_le_tsum hterm_le hmaj_sum
    _ = (1 / (N : ℝ) ^ n) * ((((N : ℝ) - 1)) / ((N : ℝ) - 1)) := by
      rw [tsum_mul_left, tsum_const_div_pow_succ ((N : ℝ) - 1) hN1]
    _ = 1 / (N : ℝ) ^ n := by rw [div_self (sub_pos.mpr hN1).ne', mul_one]

/-- Ordered nearby Lipschitz estimate: for `β < β'` in `paramSliceSet u N` with `|β - β'| ≤ δ`,
`|digitMap u N β - digitMap u N β'| ≤ (5 / gapConst K N) * |β - β'|`. -/
private lemma abs_digitMap_sub_le_of_lt_of_le_delta {u : ℕ → ℕ} {K N : ℕ}
    (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N)
    {β β' : ℝ} (hβ : β ∈ paramSliceSet u N) (hβ' : β' ∈ paramSliceSet u N)
    (hββ' : β < β') (hgap : gapConst K N / 2 ≤ deltaGap u N β β') :
    |digitMap u N β - digitMap u N β'| ≤ (5 / gapConst K N) * |β - β'| := by
  let v : ℕ → ℕ := fun i ↦ (upperExpansion (alphaParam u β) β i : ℕ)
  let v' : ℕ → ℕ := fun i ↦ (upperExpansion (alphaParam u β') β' i : ℕ)
  obtain ⟨⟨-, -, hβ2, hβK1⟩, hα0, -, -, hup0, hup_mem, hup_rec⟩ :=
    mem_paramSliceSet_realization hu0 hu_lex huK hN hβ
  obtain ⟨⟨-, hβ'N, hβ'2, -⟩, hα'0, -, -, hup'0, hup'_mem, hup'_rec⟩ :=
    mem_paramSliceSet_realization hu0 hu_lex huK hN hβ'
  rcases mem_paramSliceSet_iff.mp hβ with ⟨hβ_gt, hv0, hv⟩
  rcases mem_paramSliceSet_iff.mp hβ' with ⟨hβ'_gt, hv'0, hv'⟩
  have hβ1 : 1 < β := by linarith
  have hβ'1 : 1 < β' := by linarith
  have hex : ∃ m : ℕ, v m ≠ v' m := by
    by_contra! hall
    have heq_fn : v = v' := funext hall
    have hs1 : HasSum (fun i : ℕ ↦ ((v i : ℝ) - alphaParam u β) / β ^ (i + 1)) 1 :=
      hasSum_upperExpansion hα0 hβ1
    have hs2 : HasSum (fun i : ℕ ↦ ((v i : ℝ) - alphaParam u β') / β' ^ (i + 1)) 1 := by
      rw [heq_fn]
      exact hasSum_upperExpansion hα'0 hβ'1
    exact hββ'.ne (eq_of_hasSum_realizing_series hu0 huK hN hv0 hv hβ_gt hβ'_gt hs1 hs2)
  classical
  let m : ℕ := Nat.find hex
  have hm_ne : v m ≠ v' m := Nat.find_spec hex
  have hm_eq : ∀ i < m, v i = v' i := fun i hi ↦ Decidable.not_not.mp (Nat.find_min hex hi)
  have hm0 : m ≠ 0 := by
    intro h0
    exact hm_ne (by rw [h0]; exact hv0.trans hv'0.symm)
  obtain ⟨n, hm_succ⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hagree : ∀ i ≤ n, v i = v' i := fun i hi ↦ hm_eq i (by omega)
  have hne_succ : v (n + 1) ≠ v' (n + 1) := by
    rw [hm_succ] at hm_ne
    exact hm_ne
  have hdig_le : |digitMap u N β - digitMap u N β'| ≤ 1 / (N : ℝ) ^ n :=
    abs_digitMap_sub_le_inv_pow hβ hβ' hagree
  have hdelta_le : deltaGap u N β β' ≤
      |upperOrbitSeq u v β (n + 1) - upperOrbitSeq u v' β' (n + 1)| :=
    deltaGap_le_abs_sub_upperOrbitSeq hβ1 hββ'.le
      (fun k hk ↦ hv k (by omega)) (fun k hk ↦ hv' k (by omega)) hne_succ
  have hpoly_β : ∀ k : ℕ, iterPoly u v β k = upperOrbitSeq u v β (k + 1) :=
    iterPoly_eq_upperOrbitSeq_succ hup0 hup_rec
  have hpoly_β' : ∀ k : ℕ, iterPoly u v' β' k = upperOrbitSeq u v' β' (k + 1) :=
    iterPoly_eq_upperOrbitSeq_succ hup'0 hup'_rec
  have hx_mem : ∀ k ≤ n, iterPoly u v β k ∈ Set.Icc (0 : ℝ) 1 := fun k _ ↦ by
    rw [hpoly_β k]
    exact Set.Ioo_subset_Ioc_self (hup_mem (k + 1) (Nat.succ_pos k)) |>.1 |> fun h0 ↦
      ⟨h0.le, (hup_mem (k + 1) (Nat.succ_pos k)).2.le⟩
  have hy_mem : ∀ k ≤ n, iterPoly u v β' k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦ by
    rw [iterPoly_congr u (fun i hi ↦ hagree i (hi.trans hk)), hpoly_β' k]
    exact ⟨(hup'_mem (k + 1) (Nat.succ_pos k)).1.le, (hup'_mem (k + 1) (Nat.succ_pos k)).2.le⟩
  have hmvt := abs_iterPoly_sub_le hu0 huK hβ2.le hβK1.le hββ' hβ'N.le n hx_mem hy_mem
  have horb_eq : |upperOrbitSeq u v β (n + 1) - upperOrbitSeq u v' β' (n + 1)| =
      |iterPoly u v β n - iterPoly u v β' n| := by
    rw [← hpoly_β n, ← hpoly_β' n, ← iterPoly_congr u (x := β') hagree]
  have hcomb : gapConst K N / 2 ≤ (5 / 2 : ℝ) * (N : ℝ) ^ n * |β - β'| :=
    hgap.trans (hdelta_le.trans (horb_eq ▸ hmvt))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNpow : 0 < (N : ℝ) ^ n := pow_pos hN0 n
  have hgap_pos : 0 < gapConst K N := gapConst_pos hN
  have hinv_le : 1 / (N : ℝ) ^ n ≤ (5 / gapConst K N) * |β - β'| := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hNpow hgap_pos]
    have hmul_comm : 5 * |β - β'| * (N : ℝ) ^ n = 5 * ((N : ℝ) ^ n * |β - β'|) := by ring
    linarith
  exact hdig_le.trans hinv_le

/-- Lipschitz continuity of the base-$N$ digit coding map $\varphi$ on the parameter slice $E_N$:
there exists $C_N > 0$ such that $|\varphi(\beta) - \varphi(\beta')| \le C_N |\beta - \beta'|$ for
all $\beta, \beta' \in E_N$. -/
theorem exists_lipschitz_digitMap_paramSliceSet {u : ℕ → ℕ} {K N : ℕ}
    (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N) :
    ∃ C_N : ℝ, 0 < C_N ∧
      ∀ β ∈ paramSliceSet u N, ∀ β' ∈ paramSliceSet u N,
        |digitMap u N β - digitMap u N β'| ≤ C_N * |β - β'| := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_deltaGap_ge_half hu0 huK hN
  let C_N : ℝ := max (1 / δ) (5 / gapConst K N)
  have hC_pos : 0 < C_N := (one_div_pos.mpr hδ_pos).trans_le (le_max_left _ _)
  refine ⟨C_N, hC_pos, fun β hβ β' hβ' ↦ ?_⟩
  rcases lt_or_ge δ |β - β'| with hfar | hnear
  · have hm1 := mapsTo_digitMap_paramSliceSet_Icc u N hβ
    have hm2 := mapsTo_digitMap_paramSliceSet_Icc u N hβ'
    have h1 : |digitMap u N β - digitMap u N β'| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hm1.1, hm2.2], by linarith [hm1.2, hm2.1]⟩
    have h2 : 1 ≤ (1 / δ) * |β - β'| := by
      rw [one_div_mul_eq_div, one_le_div hδ_pos]
      exact hfar.le
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
  · have hsub_Icc : paramSliceSet u N ⊆ Set.Icc ((N : ℝ) - 1 - alphaBound K N) (N : ℝ) :=
      (paramSliceSet_subset_Ioo hu0 hu_lex huK hN).trans Set.Ioo_subset_Icc_self
    rcases lt_trichotomy β β' with hlt | rfl | hgt
    · have hgap := hδ β (hsub_Icc hβ) β' (hsub_Icc hβ') hnear
      exact (abs_digitMap_sub_le_of_lt_of_le_delta hu0 hu_lex huK hN hβ hβ' hlt hgap).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    · simp
    · rw [abs_sub_comm (digitMap u N β), abs_sub_comm β]
      rw [abs_sub_comm] at hnear
      have hgap := hδ β' (hsub_Icc hβ') β (hsub_Icc hβ) hnear
      exact (abs_digitMap_sub_le_of_lt_of_le_delta hu0 hu_lex huK hN hβ' hβ hgt hgap).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- Lipschitz continuity of $\varphi$ on $E_N$ stated under strict shift-lexicographic dominance
$\underline{u} \prec \sigma^n \underline{u}$ ($n \ge 1$) and $K = \max_{i \ge 0} u_i$. -/
theorem exists_lipschitz_digitMap_paramSliceSet_of_isGreatest {u : ℕ → ℕ} {K N : ℕ}
    (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, 1 ≤ n → toLex u < toLex (SymbolicDynamics.FullShift.shift n u))
    (hK : IsGreatest (Set.range u) K) (hN : K + 3 ≤ N) :
    ∃ C_N : ℝ, 0 < C_N ∧
      ∀ β ∈ paramSliceSet u N, ∀ β' ∈ paramSliceSet u N,
        |digitMap u N β - digitMap u N β'| ≤ C_N * |β - β'| := by
  have hu_lex_le : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u) := fun n ↦ by
    rcases n with _ | m
    · simp
    · exact (hu_lex (m + 1) (Nat.succ_pos m)).le
  exact exists_lipschitz_digitMap_paramSliceSet hu0 hu_lex_le (fun i ↦ hK.2 ⟨i, rfl⟩) hN

/-- Hausdorff dimension lower bound $\frac{\log(N - 2)}{\log N} \le \dim_H E_N$ for all
$N \ge K + 3$. -/
theorem le_dimH_paramSliceSet {u : ℕ → ℕ} {K N : ℕ}
    (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N) :
    ENNReal.ofReal (Real.log ((N - 2 : ℕ) : ℝ) / Real.log (N : ℝ)) ≤
      dimH (paramSliceSet u N) := by
  obtain ⟨C_N, hC_pos, hLip⟩ := exists_lipschitz_digitMap_paramSliceSet hu0 hu_lex huK hN
  let C : ℝ≥0 := Real.toNNReal C_N
  have hLipOn : LipschitzOnWith C (digitMap u N) (paramSliceSet u N) :=
    LipschitzOnWith.of_dist_le_mul fun β hβ β' hβ' ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C_N hC_pos.le]
      exact hLip β hβ β' hβ'
  rw [← dimH_image_digitMap_paramSliceSet hu0 hu_lex huK hN]
  exact hLipOn.dimH_image_le

end LipschitzBound

/-! ### Full Hausdorff dimension of specification parameters -/

section MainTheorem

/-- **Full Hausdorff dimension of specification parameters for $(\alpha,\beta)$-transformations**:
for any sequence $\underline{u} : \mathbb{N} \to \mathbb{N}$ satisfying $u_0 = 0$,
$\underline{u} \preceq \sigma^n \underline{u}$ for all $n \ge 0$, and
$K = \max_{i \ge 0} u_i$, the set of parameters $\beta > K + 2$ for which
$\Sigma_{\alpha(\beta), \beta}$ has the specification property has Hausdorff dimension $1$. -/
theorem dimH_specification_params_eq_one {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (hK : IsGreatest (Set.range u) K) :
    dimH {β : ℝ | (K : ℝ) + 2 < β ∧
      HasSubshiftSpecification (alphaBetaShift (alphaParam u β) β)} = 1 := by
  let S : Set ℝ :=
    {β : ℝ | (K : ℝ) + 2 < β ∧ HasSubshiftSpecification (alphaBetaShift (alphaParam u β) β)}
  have huK : ∀ i : ℕ, u i ≤ K := fun i ↦ hK.2 ⟨i, rfl⟩
  refine le_antisymm (Dynamics.dimH_le_one S) ?_
  by_contra! hlt
  have htop : dimH S ≠ ⊤ := ne_top_of_lt hlt
  let r : ℝ := (dimH S).toReal
  have hr_eq : ENNReal.ofReal r = dimH S := ENNReal.ofReal_toReal htop
  have hr_lt : r < 1 := by
    by_contra! hr_ge
    have h1 : (1 : ℝ≥0∞) ≤ dimH S := by
      rw [← hr_eq, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hr_ge
    exact hlt.not_ge h1
  have hsub_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (1 - r))
  let m : ℕ := max (K + 4) m₀
  have hm_ge : K + 4 ≤ m := le_max_left _ _
  have hm_gt : 1 / (1 - r) < (m : ℝ) :=
    hm₀.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : 1 < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hr_lt_m : r < 1 - 1 / (m : ℝ) := by
    have h1 : 1 < (m : ℝ) * (1 - r) := (div_lt_iff₀ hsub_pos).mp hm_gt
    have h2 : 1 / (m : ℝ) < 1 - r := (div_lt_iff₀ hm_pos).mpr (by linarith)
    linarith
  let N : ℕ := 2 ^ m
  have hm_lt_N : m < N := Nat.lt_two_pow_self
  have hKN : K + 4 ≤ N := hm_ge.trans hm_lt_N.le
  have hN : K + 3 ≤ N := by omega
  have hslice_sub : paramSliceSet u N ⊆ S := fun β hβ ↦ by
    have hIoo := paramSliceSet_subset_Ioo hu0 hu_lex huK hN hβ
    have hN2 := sub_two_lt_sub_one_sub_alphaBound hN
    have hKN_real : (K : ℝ) + 4 ≤ (N : ℝ) := by exact_mod_cast hKN
    exact ⟨by linarith [hIoo.1], hasSubshiftSpecification_of_mem_paramSliceSet hu0 hu_lex huK hN hβ⟩
  have hdim_le : ENNReal.ofReal (Real.log ((N - 2 : ℕ) : ℝ) / Real.log (N : ℝ)) ≤ dimH S :=
    (le_dimH_paramSliceSet hu0 hu_lex huK hN).trans (dimH_mono hslice_sub)
  let k : ℕ := m - 1
  have hk_succ : k + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
  have h2_le_pow : 2 ≤ 2 ^ k := by
    have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k)
    simpa using h1
  have hpow_le_N2 : 2 ^ k ≤ N - 2 := by
    have hN_eq : N = 2 ^ k + 2 ^ k := by
      change 2 ^ m = 2 ^ k + 2 ^ k
      rw [← hk_succ, pow_succ]
      omega
    omega
  have hcast_le : (2 : ℝ) ^ k ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hpow_le_N2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_num : ((m : ℝ) - 1) * Real.log 2 ≤ Real.log ((N - 2 : ℕ) : ℝ) := by
    have hlog_pow : Real.log ((2 : ℝ) ^ k) ≤ Real.log ((N - 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hcast_le
    have hkm : (k : ℝ) = (m : ℝ) - 1 := by
      have : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hk_succ
      linarith
    rwa [Real.log_pow, hkm] at hlog_pow
  have hlog_den : Real.log (N : ℝ) = (m : ℝ) * Real.log 2 := by
    change Real.log (((2 ^ m : ℕ) : ℝ)) = (m : ℝ) * Real.log 2
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hratio_ge : 1 - 1 / (m : ℝ) ≤ Real.log ((N - 2 : ℕ) : ℝ) / Real.log (N : ℝ) := by
    rw [hlog_den]
    have hden_pos : 0 < (m : ℝ) * Real.log 2 := mul_pos hm_pos hlog2_pos
    have hsimp : 1 - 1 / (m : ℝ) = (((m : ℝ) - 1) * Real.log 2) / ((m : ℝ) * Real.log 2) := by
      field_simp [hm_pos.ne', hlog2_pos.ne']
    rw [hsimp]
    exact div_le_div_of_nonneg_right hlog_num hden_pos.le
  have hofReal_lt : dimH S < ENNReal.ofReal (Real.log ((N - 2 : ℕ) : ℝ) / Real.log (N : ℝ)) := by
    rw [← hr_eq]
    refine ENNReal.ofReal_lt_ofReal_iff ?_ |>.mpr (hr_lt_m.trans_le hratio_ge)
    have : 0 < 1 - 1 / (m : ℝ) := by
      rw [sub_pos, div_lt_one hm_pos]
      exact hm1
    linarith
  exact hofReal_lt.not_ge hdim_le

/-- Supremum formulation of `dimH_specification_params_eq_one` for any bounded sequence
$\underline{u} : \mathbb{N} \to \mathbb{N}$ with $u_0 = 0$ and
$\underline{u} \preceq \sigma^n \underline{u}$ for all $n \ge 0$. -/
theorem dimH_specification_params_sSup_eq_one {u : ℕ → ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (hu_bdd : BddAbove (Set.range u)) :
    dimH {β : ℝ | ((sSup (Set.range u) : ℕ) : ℝ) + 2 < β ∧
      HasSubshiftSpecification (alphaBetaShift (alphaParam u β) β)} = 1 :=
  dimH_specification_params_eq_one hu0 hu_lex
    ⟨Nat.sSup_mem ⟨u 0, ⟨0, rfl⟩⟩ hu_bdd, fun _ hx ↦ le_csSup hu_bdd hx⟩

/-- Intended-domain non-vacuity witness on $\underline{u} = 0 1^\infty$ (`K = 1`): all hypotheses
of `dimH_specification_params_eq_one` hold, $\alpha(\beta) = 1 / \beta \in (0, 1)$ for every
$\beta > 3$, and $\{\beta > 3 : \Sigma_{1/\beta, \beta}\text{ has specification}\}$ has Hausdorff
dimension $1$. -/
theorem nonvacuous_dimH_specification_params_erratumSeq :
    erratumSeq 0 = 0 ∧
    (∀ n : ℕ, toLex erratumSeq ≤ toLex (SymbolicDynamics.FullShift.shift n erratumSeq)) ∧
    IsGreatest (Set.range erratumSeq) 1 ∧
    (∀ β : ℝ, 3 < β →
      alphaParam erratumSeq β = 1 / β ∧
      0 < alphaParam erratumSeq β ∧
      alphaParam erratumSeq β < 1) ∧
    dimH {β : ℝ | 3 < β ∧
      HasSubshiftSpecification (alphaBetaShift (alphaParam erratumSeq β) β)} = 1 := by
  obtain ⟨h0, hlex_lt, hK, -, -, -, -⟩ := dimH_image_digitMap_paramSliceSet_four_ne
  have hlex_le : ∀ n : ℕ,
      toLex erratumSeq ≤ toLex (SymbolicDynamics.FullShift.shift n erratumSeq) := fun n ↦ by
    rcases n with _ | m
    · simp
    · exact (hlex_lt (m + 1) (Nat.succ_pos m)).le
  have hα_val : ∀ β : ℝ, 3 < β →
      alphaParam erratumSeq β = 1 / β ∧
      0 < alphaParam erratumSeq β ∧
      alphaParam erratumSeq β < 1 := fun β hβ3 ↦ by
    have hβ1 : 1 < β := by linarith
    have hβ0 : 0 < β := by linarith
    have hsub : β - 1 ≠ 0 := by linarith
    have hs : Summable fun j : ℕ ↦ (erratumSeq j : ℝ) / β ^ (j + 1) :=
      summable_u_div_pow (K := 1) (fun i ↦ hK.2 ⟨i, rfl⟩) hβ1
    have heq : alphaParam erratumSeq β = 1 / β := by
      rw [alphaParam_apply, hs.tsum_eq_zero_add, erratumSeq_zero, Nat.cast_zero, zero_div,
        zero_add]
      have htail : ∑' j : ℕ, (erratumSeq (j + 1) : ℝ) / β ^ (j + 1 + 1) =
          ∑' j : ℕ, (1 : ℝ) / β ^ (j + 2) :=
        tsum_congr fun j ↦ by rw [erratumSeq_of_ne_zero (Nat.succ_ne_zero j), Nat.cast_one]
      rw [htail, tsum_const_div_pow_add_two 1 hβ1]
      field_simp [hβ0.ne', hsub]
    exact ⟨heq, heq ▸ one_div_pos.mpr hβ0, heq ▸ (div_lt_one hβ0).mpr (by linarith)⟩
  refine ⟨h0, hlex_le, hK, hα_val, ?_⟩
  simpa only [Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num] using
    dimH_specification_params_eq_one h0 hlex_le hK

end MainTheorem

end Papers.arxiv_2403_14230
