module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05512.GroundedPath
public import Papers.arxiv_2406_05512.PathInterlacing
public import Papers.arxiv_2406_05512.PathPerturbation
public import Papers.arxiv_2406_05512.SuperStochastic

/-!
# Unified Path-Graph k-Center Equivalence and Joint Intended-Domain Benchmarks

This module synthesizes the unified `1`-port and `2`-port path-graph centrality theorems across all
four optimality criteria (`IsMPLSEOptimal`, `IsMPLSENegOptimal`, `IsMSubLEOptimal`,
`IsMSupLEOptimal`), combining exact second-order trigonometric and rational `O(ε^3)` expansions,
the nodal zero-locus characterizations of the Fiedler and third Laplacian eigenvectors, and
sign-adjusted super-stochastic equivalence on `SimpleGraph.pathGraph n`, together with joint
intended-domain non-vacuity checks on `P_5`, `P_6`, `P_{10}`, and `figOneGraph`
(`arXiv:2406.05512v1`), proved under standard Lean axioms.

## Main declarations

- **Unified `1`-port path-graph theorem**: `isMSubLEOptimal_pathGraph_one`,
  `isMPLSENegOptimal_pathGraph_one`, `isMSupLEOptimal_neg_pathGraph_one`,
  `isMSupLEOptimal_unscaled_pathGraph_one`, `pathSingleTrigShift_strictMax_odd`,
  `pathGraph_one_port_second_order_and_all_criteria`.
- **Unified `2`-port path-graph theorem**: `isMSubLEOptimal_pathGraph_two`,
  `isMPLSENegOptimal_pathGraph_two`, `isMSupLEOptimal_neg_pathGraph_two`,
  `isMSupLEOptimal_unscaled_pathGraph_two`, `pathDoubleTrigShift_strictMax_even`,
  `pathGraph_two_ports_second_order_and_all_criteria`.
- **Joint intended-domain non-vacuity benchmarks**:
  `intendedDomain_pathGraph_five_joint_witness`,
  `intendedDomain_pathGraph_six_joint_witness`,
  `intendedDomain_pathGraph_ten_joint_witness`,
  `intendedDomain_figOneGraph_joint_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.05512v1`):
- `\label{thm:1port_path_Eigenshift}` -> `isMSubLEOptimal_pathGraph_one`,
  `isMPLSENegOptimal_pathGraph_one`, `isMSupLEOptimal_neg_pathGraph_one`,
  `isMSupLEOptimal_unscaled_pathGraph_one`, `pathSingleTrigShift_strictMax_odd`,
  `pathGraph_one_port_second_order_and_all_criteria`.
- `\label{thm:2ports_path_Eigenshift}` -> `isMSubLEOptimal_pathGraph_two`,
  `isMPLSENegOptimal_pathGraph_two`, `isMSupLEOptimal_neg_pathGraph_two`,
  `isMSupLEOptimal_unscaled_pathGraph_two`, `pathDoubleTrigShift_strictMax_even`,
  `pathGraph_two_ports_second_order_and_all_criteria`.
- `\label{fig:ChoosingInGraph}` -> `intendedDomain_figOneGraph_joint_witness`.

## Formalization notes

- For `IsMSupLEOptimal`, the equivalence with `IsMPLSENegOptimal` requires the `τ`-scaled
  super-stochastic perturbation `τ * (-ε)` (`superStochasticMatrix_def`) for negative `L - |ε| E_S`
  (see `SuperStochastic.lean` for star-graph counterexamples when `+ε` or unscaled `ε` is used).
- On `P_5` and `P_{10}`, the step-size condition `0 < τ < 1 / Δ(P_n) = 1 / 2` from
  `\label{eq:tau:inequality}` is verified jointly with all optimality, trigonometric, algebraic,
  and nodal conclusions.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2406_05512

open Asymptotics Filter Matrix SimpleGraph

private lemma isMPLSENegOptimal_iff_isMPLSEOptimal_neg {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (k : ℕ) (S : Finset V) :
    IsMPLSENegOptimal G ε k S ↔ IsMPLSEOptimal G (-ε) k S := by
  simp only [isMPLSENegOptimal_def, isMPLSEOptimal_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun S' _ ↦ ?_
  rw [Matrix.IsHermitian.minEigenvalue_congr
      (perturbedLaplacianNeg_eq_perturbedLaplacian G ε S')
      (isHermitian_perturbedLaplacianNeg G ε S')
      (isHermitian_perturbedLaplacian G (-ε) S'),
    Matrix.IsHermitian.minEigenvalue_congr
      (perturbedLaplacianNeg_eq_perturbedLaplacian G ε S)
      (isHermitian_perturbedLaplacianNeg G ε S)
      (isHermitian_perturbedLaplacian G (-ε) S)]

private lemma tendsto_neg_nhdsWithin_ne :
    Tendsto (fun ε : ℝ ↦ -ε) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  have h0 : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using (continuous_neg : Continuous fun ε : ℝ ↦ -ε).tendsto 0
  exact tendsto_nhdsWithin_iff.mpr
    ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun ε hε ↦ neg_ne_zero.mpr hε⟩

private lemma tendsto_neg_div_nhdsWithin_ne {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun ε : ℝ ↦ -(ε / τ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  have h0 : Tendsto (fun ε : ℝ ↦ -(ε / τ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : Continuous fun ε : ℝ ↦ -(ε / τ) := continuous_neg.comp (continuous_id.div_const τ)
    simpa only [zero_div, neg_zero] using hc.tendsto 0
  exact tendsto_nhdsWithin_iff.mpr
    ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr <|
        Eventually.of_forall fun ε hε ↦ neg_ne_zero.mpr (div_ne_zero hε hτ)⟩

private lemma isMPLSEOptimal_singleton_iff_of_strict {n : ℕ} [Nonempty (Fin n)] {ε : ℝ}
    {pstar : Fin n}
    (hstrict : ∀ j : Fin n, j ≠ pstar →
      (isHermitian_perturbedLaplacian (pathGraph n) ε {j}).minEigenvalue <
        (isHermitian_perturbedLaplacian (pathGraph n) ε {pstar}).minEigenvalue)
    (S : Finset (Fin n)) :
    IsMPLSEOptimal (pathGraph n) ε 1 S ↔ S = {pstar} := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · rw [isMPLSEOptimal_def] at hS
    obtain ⟨hcard, hmax⟩ := hS
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
    by_contra hj
    have hj' : j ≠ pstar := fun h ↦ hj (by subst h; rfl)
    linarith [hmax {pstar} (Finset.card_singleton pstar), hstrict j hj']
  · subst hS
    rw [isMPLSEOptimal_def]
    refine ⟨Finset.card_singleton pstar, fun S' hS' ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS'
    by_cases hj : j = pstar
    · subst hj; exact le_rfl
    · exact (hstrict j hj).le

private lemma isMPLSEOptimal_pair_iff_of_strict {n : ℕ} [Nonempty (Fin n)] {ε : ℝ}
    {p₁star p₂star : Fin n} (hopt : IsMPLSEOptimal (pathGraph n) ε 2 {p₁star, p₂star})
    (hstrict : ∀ S : Finset (Fin n), S.card = 2 → S ≠ {p₁star, p₂star} →
      (isHermitian_perturbedLaplacian (pathGraph n) ε S).minEigenvalue <
        (isHermitian_perturbedLaplacian (pathGraph n) ε {p₁star, p₂star}).minEigenvalue)
    (S : Finset (Fin n)) :
    IsMPLSEOptimal (pathGraph n) ε 2 S ↔ S = {p₁star, p₂star} := by
  have hcard : ({p₁star, p₂star} : Finset (Fin n)).card = 2 :=
    (isMPLSEOptimal_def _ _ _ _).mp hopt |>.1
  refine ⟨fun hS ↦ ?_, fun hS ↦ hS ▸ hopt⟩
  obtain ⟨hS_card, hmax⟩ := (isMPLSEOptimal_def _ _ _ _).mp hS
  by_contra hSne
  linarith [hmax {p₁star, p₂star} hcard, hstrict S hS_card hSne]

/-! ### 1. Unified 1-Port Path-Graph Centrality Theorem -/

section OnePortSynthesis

/-- For odd `n ≥ 3` and any `τ > 0`, `{pathSingleOptCenter n _}` is the unique
`IsMSubLEOptimal (pathGraph n) τ 1` center and attains grounded eigenvalue
`1 - 2 τ (1 - cos(π / n))`. -/
theorem isMSubLEOptimal_pathGraph_one {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) :
    let pstar : Fin n := pathSingleOptCenter n (by omega)
    let _ : Nonempty {v : Fin n // v ∉ ({pstar} : Finset (Fin n))} :=
      complNonempty_of_card_lt (by rw [Finset.card_singleton, Fintype.card_fin]; omega)
    (∀ S : Finset (Fin n), IsMSubLEOptimal (pathGraph n) τ 1 S ↔ S = {pstar}) ∧
      (isHermitian_groundedSubmatrix (pathGraph n) τ {pstar}).maxEigenvalue =
        1 - 2 * τ * (1 - Real.cos (Real.pi / (n : ℝ))) := by
  intro pstar _
  have hopt : pathOptimalCenters n 1 = {pstar} := by
    rw [pathOptimalCenters_one (by omega)]
    ext x; simp [Fin.ext_iff, pstar]
  obtain ⟨hiff, hval, _⟩ :=
    pathGraph_kports_msub_and_nodal_iff (n := n) (k := 1) le_rfl (by omega) (one_dvd n)
      (by simpa using hn_odd) hτ
  rw [hopt] at hiff
  refine ⟨hiff, ?_⟩
  have hval' : ∀ (S : Finset (Fin n)) (_ : Nonempty {v : Fin n // v ∉ S}),
      S = pathOptimalCenters n 1 →
      (isHermitian_groundedSubmatrix (pathGraph n) τ S).maxEigenvalue =
        1 - 2 * τ * (1 - Real.cos (Real.pi / (n : ℝ))) := by
    rintro S hS rfl
    simpa using hval
  exact hval' {pstar} inferInstance hopt.symm

/-- For odd `n ≥ 3` and all nonzero `ε` sufficiently close to `0`, `{pathSingleOptCenter n _}`
satisfies `IsMPLSENegOptimal (pathGraph n) ε 1` and is the unique
`IsMPLSENegOptimal (pathGraph n) ε 1` center. -/
theorem isMPLSENegOptimal_pathGraph_one {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) :
    let pstar : Fin n := pathSingleOptCenter n (by omega)
    let _ : Nonempty (Fin n) := ⟨pstar⟩
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsMPLSENegOptimal (pathGraph n) ε 1 {pstar} ∧
        (∀ S : Finset (Fin n), IsMPLSENegOptimal (pathGraph n) ε 1 S ↔ S = {pstar}) := by
  intro pstar _
  have hev_neg := tendsto_neg_nhdsWithin_ne.eventually
    (eventually_minEigenvalue_pathGraph_singleton_max hn_odd hn)
  filter_upwards [hev_neg] with ε ⟨hstrict, _⟩
  have heq : ∀ S : Finset (Fin n),
      IsMPLSENegOptimal (pathGraph n) ε 1 S ↔ S = {pstar} := fun S ↦
    (isMPLSENegOptimal_iff_isMPLSEOptimal_neg (pathGraph n) ε 1 S).trans
      (isMPLSEOptimal_singleton_iff_of_strict hstrict S)
  exact ⟨(heq {pstar}).mpr rfl, heq⟩

/-- For odd `n ≥ 3`, `τ > 0`, and all nonzero `ε` sufficiently close to `0`,
`{pathSingleOptCenter n _}` satisfies `IsMSupLEOptimal (pathGraph n) τ (τ * ε) 1` and is the
unique `IsMSupLEOptimal (pathGraph n) τ (τ * ε) 1` center. For negative perturbation
`L - |ε| E_S`, this corresponds to positive super-stochastic weight `τ * |ε|`. -/
theorem isMSupLEOptimal_neg_pathGraph_one {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) :
    let pstar : Fin n := pathSingleOptCenter n (by omega)
    let _ : Nonempty (Fin n) := ⟨pstar⟩
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsMSupLEOptimal (pathGraph n) τ (τ * ε) 1 {pstar} ∧
        (∀ S : Finset (Fin n), IsMSupLEOptimal (pathGraph n) τ (τ * ε) 1 S ↔ S = {pstar}) := by
  intro pstar _
  have hev_neg := tendsto_neg_nhdsWithin_ne.eventually
    (eventually_minEigenvalue_pathGraph_singleton_max hn_odd hn)
  filter_upwards [hev_neg] with ε ⟨hstrict, _⟩
  have heq : ∀ S : Finset (Fin n),
      IsMSupLEOptimal (pathGraph n) τ (τ * ε) 1 S ↔ S = {pstar} := fun S ↦
    (isMPLSEOptimal_neg_iff_isMSupLEOptimal (pathGraph n) hτ ε 1 S).symm.trans
      (isMPLSEOptimal_singleton_iff_of_strict hstrict S)
  exact ⟨(heq {pstar}).mpr rfl, heq⟩

/-- For odd `n ≥ 3`, `τ > 0`, and all nonzero `ε` sufficiently close to `0`,
`{pathSingleOptCenter n _}` satisfies `IsMSupLEOptimal (pathGraph n) τ ε 1` and is the unique
unscaled `IsMSupLEOptimal (pathGraph n) τ ε 1` center. -/
theorem isMSupLEOptimal_unscaled_pathGraph_one {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) :
    let pstar : Fin n := pathSingleOptCenter n (by omega)
    let _ : Nonempty (Fin n) := ⟨pstar⟩
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsMSupLEOptimal (pathGraph n) τ ε 1 {pstar} ∧
        (∀ S : Finset (Fin n), IsMSupLEOptimal (pathGraph n) τ ε 1 S ↔ S = {pstar}) := by
  intro pstar _
  have hev_neg := (tendsto_neg_div_nhdsWithin_ne hτ.ne').eventually
    (eventually_minEigenvalue_pathGraph_singleton_max hn_odd hn)
  filter_upwards [hev_neg] with ε ⟨hstrict, _⟩
  have heq : ∀ S : Finset (Fin n),
      IsMSupLEOptimal (pathGraph n) τ ε 1 S ↔ S = {pstar} := fun S ↦ by
    have hiff := isMPLSEOptimal_neg_iff_isMSupLEOptimal (pathGraph n) hτ (ε / τ) 1 S
    rw [mul_div_cancel₀ _ hτ.ne'] at hiff
    exact hiff.symm.trans (isMPLSEOptimal_singleton_iff_of_strict hstrict S)
  exact ⟨(heq {pstar}).mpr rfl, heq⟩

/-- Strict global maximization of the trigonometric second-order `1`-port shift
`(1 / n) ε + pathTrigBeta2 n {p} ε^2` at `pathSingleOptCenter n _` for odd `n ≥ 3` and
`ε ≠ 0`. -/
theorem pathSingleTrigShift_strictMax_odd {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) {ε : ℝ}
    (hε : ε ≠ 0) :
    let pstar : Fin n := pathSingleOptCenter n (by omega)
    let shift : Fin n → ℝ := fun p ↦ (1 / (n : ℝ)) * ε + pathTrigBeta2 n {p} * ε ^ 2
    ((pstar.1 : ℝ) + 1 = ((n : ℝ) + 1) / 2 ∧
      shift pstar = (1 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) * ε ^ 2 ∧
      shift pstar = (1 / (n : ℝ)) * ε - (1 / (4 * (n : ℝ))) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
          Real.cos (Real.pi * (j.1 : ℝ) / 2) ^ 2 /
            (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
              ∑ i : Fin n,
                Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2)) *
          ε ^ 2) ∧
      ∀ p : Fin n, p ≠ pstar → shift p < shift pstar := by
  intro pstar shift
  obtain ⟨hp_real, _, hmax⟩ := pathSingleShift_quadratic_strictMax_odd hn_odd hn hε
  obtain ⟨htrig_alg, htrig_sum⟩ := pathTrigBeta2_singleton_opt_odd hn_odd hn
  refine ⟨⟨hp_real, ?_, ?_⟩, fun p hp ↦ ?_⟩
  · dsimp only [shift]; rw [htrig_alg]; ring
  · dsimp only [shift]; rw [htrig_sum]; ring
  · dsimp only [shift]
    rw [pathTrigBeta2_singleton_eq (by omega) p, pathTrigBeta2_singleton_eq (by omega) pstar,
      ← pathSingleBeta1_def]
    exact hmax p hp

/-- Unified `1`-port path-graph optimality theorem for odd `n ≥ 3` and `τ > 0`:
1. Both the trigonometric and rational second-order `O(ε^3)` expansions hold at the physical
   center `p^* = ⟨(n - 1) / 2, _⟩` (`1`-indexed `(n + 1) / 2`), agreeing with
   `pathTrigBeta2 n {p^*}`, and for nonzero `ε` sufficiently close to `0`, `{p^*}` strictly
   maximizes `(isHermitian_perturbedLaplacian (pathGraph n) ε S).minEigenvalue` over all
   `1`-subsets.
2. `{p^*}` is the unique optimal `1`-port center for `IsMPLSEOptimal (pathGraph n) ε 1`,
   `IsMPLSENegOptimal (pathGraph n) ε 1`, `IsMSupLEOptimal (pathGraph n) τ (τ * ε) 1`, and
   `IsMSupLEOptimal (pathGraph n) τ ε 1` (for nonzero `ε` near `0`), as well as
   `IsMSubLEOptimal (pathGraph n) τ 1` (globally for all `τ > 0`).
3. Any nonzero Fiedler eigenvector `v` of `(pathGraph n).lapMatrix ℝ` satisfies
   `v j = 0 ↔ j = p^*`. -/
theorem pathGraph_one_port_second_order_and_all_criteria {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    {τ : ℝ} (hτ : 0 < τ) :
    let pstar : Fin n := pathSingleOptCenter n (by omega)
    let _ : Nonempty (Fin n) := ⟨pstar⟩
    let _ : Nonempty {v : Fin n // v ∉ ({pstar} : Finset (Fin n))} :=
      complNonempty_of_card_lt (by rw [Finset.card_singleton, Fintype.card_fin]; omega)
    ((pstar.1 : ℝ) + 1 = ((n : ℝ) + 1) / 2 ∧
      pathTrigBeta2 n {pstar} = -(((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) ∧
      pathTrigBeta2 n {pstar} =
        -(1 / (4 * (n : ℝ))) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
          Real.cos (Real.pi * (j.1 : ℝ) / 2) ^ 2 /
            (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
              ∑ i : Fin n,
                Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2) ∧
      (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {pstar}).minEigenvalue -
        ((1 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) * ε ^ 2))
        =O[𝓝 0] (fun ε ↦ ε ^ 3)) ∧
    (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      (∀ S : Finset (Fin n), IsMPLSEOptimal (pathGraph n) ε 1 S ↔ S = {pstar}) ∧
      (∀ S : Finset (Fin n), IsMPLSENegOptimal (pathGraph n) ε 1 S ↔ S = {pstar}) ∧
      (∀ S : Finset (Fin n), IsMSupLEOptimal (pathGraph n) τ (τ * ε) 1 S ↔ S = {pstar}) ∧
      (∀ S : Finset (Fin n), IsMSupLEOptimal (pathGraph n) τ ε 1 S ↔ S = {pstar})) ∧
    (∀ S : Finset (Fin n), IsMSubLEOptimal (pathGraph n) τ 1 S ↔ S = {pstar}) ∧
    (isHermitian_groundedSubmatrix (pathGraph n) τ {pstar}).maxEigenvalue =
      1 - 2 * τ * (1 - Real.cos (Real.pi / (n : ℝ))) ∧
    (∀ v : Fin n → ℝ, v ≠ 0 →
      (pathGraph n).lapMatrix ℝ *ᵥ v = SimpleGraph.pathLaplacianEigenvalue n 1 • v →
      ∀ j : Fin n, v j = 0 ↔ j = pstar) := by
  intro pstar _ _
  obtain ⟨hp_real, _, _⟩ := pathSingleShift_quadratic_strictMax_odd hn_odd hn one_ne_zero
  obtain ⟨htrig_alg, htrig_sum⟩ := pathTrigBeta2_singleton_opt_odd hn_odd hn
  have hbigO : (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {pstar}).minEigenvalue -
      ((1 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) * ε ^ 2))
      =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
    refine (isBigO_minEigenvalue_perturbedLaplacian_pathGraph_singleton (by omega) pstar).congr'
      (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hp_real]; ring
  obtain ⟨hmsub_iff, hmsub_val⟩ := isMSubLEOptimal_pathGraph_one hn_odd hn hτ
  have h1_ev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ∀ S : Finset (Fin n), IsMPLSEOptimal (pathGraph n) ε 1 S ↔ S = {pstar} := by
    filter_upwards [eventually_minEigenvalue_pathGraph_singleton_max hn_odd hn]
      with ε ⟨hstrict, hopt⟩ S
    refine ⟨fun hS ↦ ?_, fun hS ↦ hS ▸ hopt⟩
    obtain ⟨hcard, hmax⟩ := (isMPLSEOptimal_def _ _ _ _).mp hS
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
    by_contra hj
    have hj' : j ≠ pstar := fun h ↦ hj (by subst h; rfl)
    linarith [hmax {pstar} (Finset.card_singleton pstar), hstrict j hj']
  have hneg_ev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ∀ S : Finset (Fin n), IsMPLSENegOptimal (pathGraph n) ε 1 S ↔ S = {pstar} :=
    (isMPLSENegOptimal_pathGraph_one hn_odd hn).mono fun _ h ↦ h.2
  have hsup_ev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ∀ S : Finset (Fin n), IsMSupLEOptimal (pathGraph n) τ (τ * ε) 1 S ↔ S = {pstar} :=
    (isMSupLEOptimal_neg_pathGraph_one hn_odd hn hτ).mono fun _ h ↦ h.2
  have hsup_unscaled_ev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ∀ S : Finset (Fin n), IsMSupLEOptimal (pathGraph n) τ ε 1 S ↔ S = {pstar} :=
    (isMSupLEOptimal_unscaled_pathGraph_one hn_odd hn hτ).mono fun _ h ↦ h.2
  refine ⟨⟨hp_real, htrig_alg, htrig_sum, hbigO⟩,
    h1_ev.and (hneg_ev.and (hsup_ev.and hsup_unscaled_ev)), hmsub_iff, hmsub_val, ?_⟩
  intro v hv0 heig j
  have hp : pstar = ⟨(n - 1) / 2, by omega⟩ := by ext; simp [pstar]
  rw [hp]
  exact fiedler_eigenvector_eq_zero_iff (by omega) hn_odd hv0 heig j

end OnePortSynthesis

/-! ### 2. Unified 2-Port Path-Graph Centrality Theorem -/

section TwoPortSynthesis

/-- For even `n ≥ 6` with `Odd (n / 2)` and any `τ > 0`,
`{pathDoubleOptCenterLeft n _, pathDoubleOptCenterRight n _}` is the unique
`IsMSubLEOptimal (pathGraph n) τ 2` center and attains grounded eigenvalue
`1 - 2 τ (1 - cos(2 π / n))`. -/
theorem isMSubLEOptimal_pathGraph_two {n : ℕ} (hn_even : Even n) (hn_half : Odd (n / 2))
    (hn : 6 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    let hn2 : 2 ≤ n := by omega
    let p₁star : Fin n := pathDoubleOptCenterLeft n hn2
    let p₂star : Fin n := pathDoubleOptCenterRight n hn2
    let _ : Nonempty {v : Fin n // v ∉ ({p₁star, p₂star} : Finset (Fin n))} :=
      complNonempty_of_card_lt (Finset.card_le_two.trans_lt (by rw [Fintype.card_fin]; omega))
    (∀ S : Finset (Fin n), IsMSubLEOptimal (pathGraph n) τ 2 S ↔ S = {p₁star, p₂star}) ∧
      (isHermitian_groundedSubmatrix (pathGraph n) τ {p₁star, p₂star}).maxEigenvalue =
        1 - 2 * τ * (1 - Real.cos (2 * Real.pi / (n : ℝ))) := by
  intro hn2 p₁star p₂star _
  have hopt : pathOptimalCenters n 2 = {p₁star, p₂star} := by
    rw [pathOptimalCenters_two hn2 hn_even hn_half]
    have hp₁ : (⟨(n - 2) / 4, by omega⟩ : Fin n) = p₁star := by ext; simp [p₁star]
    have hp₂ : (⟨(3 * n - 2) / 4, by omega⟩ : Fin n) = p₂star := by ext; simp [p₂star]
    rw [hp₁, hp₂]
  obtain ⟨hiff, hval, _⟩ :=
    pathGraph_kports_msub_and_nodal_iff (n := n) (k := 2) (by omega) (by omega)
      (even_iff_two_dvd.mp hn_even) hn_half hτ
  rw [hopt] at hiff
  refine ⟨hiff, ?_⟩
  have hval' : ∀ (S : Finset (Fin n)) (_ : Nonempty {v : Fin n // v ∉ S}),
      S = pathOptimalCenters n 2 →
      (isHermitian_groundedSubmatrix (pathGraph n) τ S).maxEigenvalue =
        1 - 2 * τ * (1 - Real.cos (2 * Real.pi / (n : ℝ))) := by
    rintro S hS rfl
    simpa using hval
  exact hval' {p₁star, p₂star} inferInstance hopt.symm

/-- For even `n ≥ 6` with `Odd (n / 2)` and all nonzero `ε` sufficiently close to `0`,
`{pathDoubleOptCenterLeft n _, pathDoubleOptCenterRight n _}` satisfies
`IsMPLSENegOptimal (pathGraph n) ε 2` and is the unique
`IsMPLSENegOptimal (pathGraph n) ε 2` center. -/
theorem isMPLSENegOptimal_pathGraph_two {n : ℕ} (hn_even : Even n) (hn_half : Odd (n / 2))
    (hn : 6 ≤ n) :
    let hn2 : 2 ≤ n := by omega
    let p₁star : Fin n := pathDoubleOptCenterLeft n hn2
    let p₂star : Fin n := pathDoubleOptCenterRight n hn2
    let _ : Nonempty (Fin n) := ⟨p₁star⟩
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsMPLSENegOptimal (pathGraph n) ε 2 {p₁star, p₂star} ∧
        (∀ S : Finset (Fin n),
          IsMPLSENegOptimal (pathGraph n) ε 2 S ↔ S = {p₁star, p₂star}) := by
  intro hn2 p₁star p₂star _
  have hev_neg := tendsto_neg_nhdsWithin_ne.eventually
    (eventually_minEigenvalue_pathGraph_pair_max hn_even hn_half hn)
  filter_upwards [hev_neg] with ε ⟨hstrict, hopt⟩
  have heq : ∀ S : Finset (Fin n),
      IsMPLSENegOptimal (pathGraph n) ε 2 S ↔ S = {p₁star, p₂star} := fun S ↦
    (isMPLSENegOptimal_iff_isMPLSEOptimal_neg (pathGraph n) ε 2 S).trans
      (isMPLSEOptimal_pair_iff_of_strict hopt hstrict S)
  exact ⟨(heq {p₁star, p₂star}).mpr rfl, heq⟩

/-- For even `n ≥ 6` with `Odd (n / 2)`, `τ > 0`, and all nonzero `ε` sufficiently close to `0`,
`{pathDoubleOptCenterLeft n _, pathDoubleOptCenterRight n _}` is the unique
`IsMSupLEOptimal (pathGraph n) τ (τ * ε) 2` center. -/
theorem isMSupLEOptimal_neg_pathGraph_two {n : ℕ} (hn_even : Even n) (hn_half : Odd (n / 2))
    (hn : 6 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    let hn2 : 2 ≤ n := by omega
    let p₁star : Fin n := pathDoubleOptCenterLeft n hn2
    let p₂star : Fin n := pathDoubleOptCenterRight n hn2
    let _ : Nonempty (Fin n) := ⟨p₁star⟩
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsMSupLEOptimal (pathGraph n) τ (τ * ε) 2 {p₁star, p₂star} ∧
        (∀ S : Finset (Fin n),
          IsMSupLEOptimal (pathGraph n) τ (τ * ε) 2 S ↔ S = {p₁star, p₂star}) := by
  intro hn2 p₁star p₂star _
  have hev_neg := tendsto_neg_nhdsWithin_ne.eventually
    (eventually_minEigenvalue_pathGraph_pair_max hn_even hn_half hn)
  filter_upwards [hev_neg] with ε ⟨hstrict, hopt⟩
  have heq : ∀ S : Finset (Fin n),
      IsMSupLEOptimal (pathGraph n) τ (τ * ε) 2 S ↔ S = {p₁star, p₂star} := fun S ↦
    (isMPLSEOptimal_neg_iff_isMSupLEOptimal (pathGraph n) hτ ε 2 S).symm.trans
      (isMPLSEOptimal_pair_iff_of_strict hopt hstrict S)
  exact ⟨(heq {p₁star, p₂star}).mpr rfl, heq⟩

/-- For even `n ≥ 6` with `Odd (n / 2)`, `τ > 0`, and all nonzero `ε` sufficiently close to `0`,
`{pathDoubleOptCenterLeft n _, pathDoubleOptCenterRight n _}` is the unique unscaled
`IsMSupLEOptimal (pathGraph n) τ ε 2` center. -/
theorem isMSupLEOptimal_unscaled_pathGraph_two {n : ℕ} (hn_even : Even n) (hn_half : Odd (n / 2))
    (hn : 6 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    let hn2 : 2 ≤ n := by omega
    let p₁star : Fin n := pathDoubleOptCenterLeft n hn2
    let p₂star : Fin n := pathDoubleOptCenterRight n hn2
    let _ : Nonempty (Fin n) := ⟨p₁star⟩
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsMSupLEOptimal (pathGraph n) τ ε 2 {p₁star, p₂star} ∧
        (∀ S : Finset (Fin n),
          IsMSupLEOptimal (pathGraph n) τ ε 2 S ↔ S = {p₁star, p₂star}) := by
  intro hn2 p₁star p₂star _
  have hev_neg := (tendsto_neg_div_nhdsWithin_ne hτ.ne').eventually
    (eventually_minEigenvalue_pathGraph_pair_max hn_even hn_half hn)
  filter_upwards [hev_neg] with ε ⟨hstrict, hopt⟩
  have heq : ∀ S : Finset (Fin n),
      IsMSupLEOptimal (pathGraph n) τ ε 2 S ↔ S = {p₁star, p₂star} := fun S ↦ by
    have hiff := isMPLSEOptimal_neg_iff_isMSupLEOptimal (pathGraph n) hτ (ε / τ) 2 S
    rw [mul_div_cancel₀ _ hτ.ne'] at hiff
    exact hiff.symm.trans (isMPLSEOptimal_pair_iff_of_strict hopt hstrict S)
  exact ⟨(heq {p₁star, p₂star}).mpr rfl, heq⟩

/-- Strict global maximization of the trigonometric second-order `2`-port shift
`(2 / n) ε + pathTrigBeta2 n {p₁, p₂} ε^2` at `pathDoubleOptCenterLeft` and
`pathDoubleOptCenterRight` for even `n ≥ 6` with `Odd (n / 2)` and `ε ≠ 0`. -/
theorem pathDoubleTrigShift_strictMax_even {n : ℕ}
    (hn_even : Even n) (hn_half : Odd (n / 2)) (hn : 6 ≤ n) {ε : ℝ} (hε : ε ≠ 0) :
    let hn2 : 2 ≤ n := by omega
    let p₁star : Fin n := pathDoubleOptCenterLeft n hn2
    let p₂star : Fin n := pathDoubleOptCenterRight n hn2
    let shift : Fin n → Fin n → ℝ :=
      fun p₁ p₂ ↦ (2 / (n : ℝ)) * ε + pathTrigBeta2 n {p₁, p₂} * ε ^ 2
    (((p₁star.1 : ℝ) + 1 = ((n : ℝ) + 2) / 4 ∧
        (p₂star.1 : ℝ) + 1 = (3 * (n : ℝ) + 2) / 4) ∧
      shift p₁star p₂star = (2 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2)) * ε ^ 2 ∧
      shift p₁star p₂star = (2 / (n : ℝ)) * ε - (1 / (4 * (n : ℝ))) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
          (Real.cos (Real.pi * (j.1 : ℝ) / 4) + Real.cos (3 * Real.pi * (j.1 : ℝ) / 4)) ^ 2 /
            (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
              ∑ i : Fin n,
                Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2)) *
          ε ^ 2) ∧
      ∀ p₁ p₂ : Fin n, p₁.1 < p₂.1 → (p₁, p₂) ≠ (p₁star, p₂star) →
        shift p₁ p₂ < shift p₁star p₂star := by
  intro hn2 p₁star p₂star shift
  have hn_mod : ∃ k : ℕ, n = 4 * k + 2 := by
    rcases hn_even with ⟨m, hm⟩; rw [show n / 2 = m by omega] at hn_half
    rcases hn_half with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  rcases hn_mod with ⟨k, hk⟩
  have hp₁_val : p₁star.1 = k := by simp only [p₁star, pathDoubleOptCenterLeft_val, hk]; omega
  have hp₂_val : p₂star.1 = 3 * k + 1 := by
    simp only [p₂star, pathDoubleOptCenterRight_val, hk]; omega
  have hp₁_real : (p₁star.1 : ℝ) + 1 = ((n : ℝ) + 2) / 4 := by rw [hp₁_val, hk]; push_cast; ring
  have hp₂_real : (p₂star.1 : ℝ) + 1 = (3 * (n : ℝ) + 2) / 4 := by
    rw [hp₂_val, hk]; push_cast; ring
  obtain ⟨_, _, hmax⟩ := pathDoubleShift_quadratic_strictMax_even hn_even hn_half hn hε
  have hp_lt : p₁star.1 < p₂star.1 := by omega
  obtain ⟨htrig_alg, htrig_sum⟩ := pathTrigBeta2_pair_opt_even hn_even hn_half hn
  refine ⟨⟨⟨hp₁_real, hp₂_real⟩, ?_, ?_⟩, fun p₁ p₂ hp12 hne ↦ ?_⟩
  · dsimp only [shift]; rw [htrig_alg]; ring
  · dsimp only [shift]; rw [htrig_sum]; ring
  · dsimp only [shift]
    rw [pathTrigBeta2_pair_eq hn2 hp12, pathTrigBeta2_pair_eq hn2 hp_lt, ← pathDoubleBeta1_def]
    exact hmax p₁ p₂ hp12 hne

/-- Unified `2`-port path-graph optimality theorem for even `n ≥ 6` with `Odd (n / 2)` and `τ > 0`:
1. Both the trigonometric and rational second-order `O(ε^3)` expansions hold at the half-path
   centers `p₁^* = ⟨(n - 2) / 4, _⟩` and `p₂^* = ⟨(3 n - 2) / 4, _⟩` (`1`-indexed `(n + 2) / 4`
   and `(3 n + 2) / 4`), agreeing with `pathTrigBeta2 n {p₁^*, p₂^*}`.
2. `{p₁^*, p₂^*}` is the unique optimal `2`-port center for `IsMPLSEOptimal (pathGraph n) ε 2`,
   `IsMPLSENegOptimal (pathGraph n) ε 2`, `IsMSupLEOptimal (pathGraph n) τ (τ * ε) 2`, and
   `IsMSupLEOptimal (pathGraph n) τ ε 2` (for nonzero `ε` near `0`), as well as
   `IsMSubLEOptimal (pathGraph n) τ 2` (globally for all `τ > 0`).
3. Any nonzero third eigenvector `v` of `(pathGraph n).lapMatrix ℝ` satisfies
   `v j = 0 ↔ j = p₁^* ∨ j = p₂^*`. -/
theorem pathGraph_two_ports_second_order_and_all_criteria {n : ℕ}
    (hn_even : Even n) (hn_half : Odd (n / 2)) (hn : 6 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    let hn2 : 2 ≤ n := by omega
    let p₁star : Fin n := pathDoubleOptCenterLeft n hn2
    let p₂star : Fin n := pathDoubleOptCenterRight n hn2
    let _ : Nonempty (Fin n) := ⟨p₁star⟩
    let _ : Nonempty {v : Fin n // v ∉ ({p₁star, p₂star} : Finset (Fin n))} :=
      complNonempty_of_card_lt (Finset.card_le_two.trans_lt (by rw [Fintype.card_fin]; omega))
    (((p₁star.1 : ℝ) + 1 = ((n : ℝ) + 2) / 4 ∧
        (p₂star.1 : ℝ) + 1 = (3 * (n : ℝ) + 2) / 4) ∧
      pathTrigBeta2 n {p₁star, p₂star} = -(((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2)) ∧
      pathTrigBeta2 n {p₁star, p₂star} =
        -(1 / (4 * (n : ℝ))) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
          (Real.cos (Real.pi * (j.1 : ℝ) / 4) + Real.cos (3 * Real.pi * (j.1 : ℝ) / 4)) ^ 2 /
            (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
              ∑ i : Fin n,
                Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2) ∧
      (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {p₁star, p₂star}).minEigenvalue -
        ((2 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2)) * ε ^ 2))
        =O[𝓝 0] (fun ε ↦ ε ^ 3)) ∧
    (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      (∀ S : Finset (Fin n), IsMPLSEOptimal (pathGraph n) ε 2 S ↔ S = {p₁star, p₂star}) ∧
      (∀ S : Finset (Fin n), IsMPLSENegOptimal (pathGraph n) ε 2 S ↔ S = {p₁star, p₂star}) ∧
      (∀ S : Finset (Fin n),
        IsMSupLEOptimal (pathGraph n) τ (τ * ε) 2 S ↔ S = {p₁star, p₂star}) ∧
      (∀ S : Finset (Fin n),
        IsMSupLEOptimal (pathGraph n) τ ε 2 S ↔ S = {p₁star, p₂star})) ∧
    (∀ S : Finset (Fin n), IsMSubLEOptimal (pathGraph n) τ 2 S ↔ S = {p₁star, p₂star}) ∧
    (isHermitian_groundedSubmatrix (pathGraph n) τ {p₁star, p₂star}).maxEigenvalue =
      1 - 2 * τ * (1 - Real.cos (2 * Real.pi / (n : ℝ))) ∧
    (∀ v : Fin n → ℝ, v ≠ 0 →
      (pathGraph n).lapMatrix ℝ *ᵥ v = SimpleGraph.pathLaplacianEigenvalue n 2 • v →
      ∀ j : Fin n, v j = 0 ↔ j = p₁star ∨ j = p₂star) := by
  intro hn2 p₁star p₂star _ _
  have hn_mod : ∃ k : ℕ, n = 4 * k + 2 := by
    rcases hn_even with ⟨m, hm⟩; rw [show n / 2 = m by omega] at hn_half
    rcases hn_half with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  rcases hn_mod with ⟨k, hk⟩
  have hp₁_val : p₁star.1 = k := by simp only [p₁star, pathDoubleOptCenterLeft_val, hk]; omega
  have hp₂_val : p₂star.1 = 3 * k + 1 := by
    simp only [p₂star, pathDoubleOptCenterRight_val, hk]; omega
  have hp₁_real : (p₁star.1 : ℝ) + 1 = ((n : ℝ) + 2) / 4 := by rw [hp₁_val, hk]; push_cast; ring
  have hp₂_real : (p₂star.1 : ℝ) + 1 = (3 * (n : ℝ) + 2) / 4 := by
    rw [hp₂_val, hk]; push_cast; ring
  have hp_lt : p₁star.1 < p₂star.1 := by omega
  obtain ⟨htrig_alg, htrig_sum⟩ := pathTrigBeta2_pair_opt_even hn_even hn_half hn
  have hbigO : (fun ε ↦
      (isHermitian_perturbedLaplacian (pathGraph n) ε {p₁star, p₂star}).minEigenvalue -
        ((2 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2)) * ε ^ 2))
      =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
    refine (isBigO_minEigenvalue_perturbedLaplacian_pathGraph_pair hn2 hp_lt).congr'
      (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hp₁_real, hp₂_real]; ring
  obtain ⟨hmsub_iff, hmsub_val⟩ := isMSubLEOptimal_pathGraph_two hn_even hn_half hn hτ
  have h2_ev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ∀ S : Finset (Fin n), IsMPLSEOptimal (pathGraph n) ε 2 S ↔ S = {p₁star, p₂star} := by
    filter_upwards [eventually_minEigenvalue_pathGraph_pair_max hn_even hn_half hn]
      with ε ⟨hstrict, hopt⟩ S
    have hcard : ({p₁star, p₂star} : Finset (Fin n)).card = 2 :=
      (isMPLSEOptimal_def _ _ _ _).mp hopt |>.1
    refine ⟨fun hS ↦ ?_, fun hS ↦ hS ▸ hopt⟩
    obtain ⟨hS_card, hmax⟩ := (isMPLSEOptimal_def _ _ _ _).mp hS
    by_contra hSne
    linarith [hmax {p₁star, p₂star} hcard, hstrict S hS_card hSne]
  have hneg_ev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ∀ S : Finset (Fin n), IsMPLSENegOptimal (pathGraph n) ε 2 S ↔ S = {p₁star, p₂star} :=
    (isMPLSENegOptimal_pathGraph_two hn_even hn_half hn).mono fun _ h ↦ h.2
  have hsup_ev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ∀ S : Finset (Fin n), IsMSupLEOptimal (pathGraph n) τ (τ * ε) 2 S ↔ S = {p₁star, p₂star} :=
    (isMSupLEOptimal_neg_pathGraph_two hn_even hn_half hn hτ).mono fun _ h ↦ h.2
  have hsup_unscaled_ev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ∀ S : Finset (Fin n), IsMSupLEOptimal (pathGraph n) τ ε 2 S ↔ S = {p₁star, p₂star} :=
    (isMSupLEOptimal_unscaled_pathGraph_two hn_even hn_half hn hτ).mono fun _ h ↦ h.2
  refine ⟨⟨⟨hp₁_real, hp₂_real⟩, htrig_alg, htrig_sum, hbigO⟩,
    h2_ev.and (hneg_ev.and (hsup_ev.and hsup_unscaled_ev)), hmsub_iff, hmsub_val, ?_⟩
  intro v hv0 heig j
  have hp₁ : p₁star = ⟨(n - 2) / 4, by omega⟩ := by ext; simp [p₁star]
  have hp₂ : p₂star = ⟨(3 * n - 2) / 4, by omega⟩ := by ext; simp [p₂star]
  rw [hp₁, hp₂]
  exact third_eigenvector_eq_zero_iff (by omega) hn_even hn_half hv0 heig j

end TwoPortSynthesis

/-! ### 3. Joint Intended-Domain Non-Vacuity Benchmarks -/

section NonVacuityBenchmarks

private lemma degree_pathGraph_mul_lt {n : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτhalf : τ < 1 / 2)
    (v : Fin n) : τ * ((pathGraph n).degree v : ℝ) < 1 := by
  have hle : ((pathGraph n).degree v : ℝ) ≤ 2 := by
    rcases lt_or_ge n 2 with hn2 | hn2
    · have hlt : (pathGraph n).degree v < n :=
        ((pathGraph n).degree_lt_card_verts v).trans_eq (Fintype.card_fin n)
      have hnat : (pathGraph n).degree v ≤ 2 := by omega
      exact_mod_cast hnat
    · rw [pathGraph_degree_eq hn2 v]
      split_ifs <;> norm_num
  nlinarith

/-- Intended-domain joint witness on `pathGraph 5` with `τ = 1 / 4 < 1 / Δ(P_5) = 1 / 2`:
`stochasticLaplacian (pathGraph 5) (1 / 4)` is doubly stochastic, all hypotheses of the `1`-port
synthesis hold jointly at center `⟨2, _⟩` (`1`-indexed node `3`), `pathGraph 5` matches
`pathGraph 10` under optimal `1`-port vs `2`-port perturbation for every `ε : ℝ`, and the
`2`-port shift strictly exceeds twice the `1`-port shift near `ε = 0`. -/
theorem intendedDomain_pathGraph_five_joint_witness :
    let _ : Nonempty {v : Fin 5 // v ∉ ({⟨2, by omega⟩} : Finset (Fin 5))} := ⟨⟨0, by decide⟩⟩
    (pathGraph 5).Connected ∧
      (∀ v : Fin 5, (1 / 4 : ℝ) * ((pathGraph 5).degree v : ℝ) < 1) ∧
      stochasticLaplacian (pathGraph 5) (1 / 4) ∈ doublyStochastic ℝ (Fin 5) ∧
      (groundedLaplacian (pathGraph 5) {⟨2, by omega⟩}).PosSemidef ∧
      (∀ S : Finset (Fin 5), IsMSubLEOptimal (pathGraph 5) (1 / 4) 1 S ↔ S = {⟨2, by omega⟩}) ∧
      (isHermitian_groundedSubmatrix (pathGraph 5) (1 / 4) {⟨2, by omega⟩}).maxEigenvalue =
        1 - (1 / 2 : ℝ) * (1 - Real.cos (Real.pi / 5)) ∧
      (∀ ε : ℝ,
        (isHermitian_perturbedLaplacian (pathGraph 5) ε {⟨2, by omega⟩}).minEigenvalue =
          (isHermitian_perturbedLaplacian
            (pathGraph 10) ε {⟨2, by omega⟩, ⟨7, by omega⟩}).minEigenvalue) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        (∀ S : Finset (Fin 5), IsMPLSEOptimal (pathGraph 5) ε 1 S ↔ S = {⟨2, by omega⟩}) ∧
        (∀ S : Finset (Fin 5), IsMPLSENegOptimal (pathGraph 5) ε 1 S ↔ S = {⟨2, by omega⟩}) ∧
        (∀ S : Finset (Fin 5),
          IsMSupLEOptimal (pathGraph 5) (1 / 4) ((1 / 4) * ε) 1 S ↔ S = {⟨2, by omega⟩}) ∧
        (∀ S : Finset (Fin 5),
          IsMSupLEOptimal (pathGraph 5) (1 / 4) ε 1 S ↔ S = {⟨2, by omega⟩}) ∧
        (∃ S₂ : Finset (Fin 5), S₂.card = 2 ∧ IsMPLSEOptimal (pathGraph 5) ε 2 S₂ ∧
          ∀ S₁ : Finset (Fin 5), S₁.card = 1 →
            2 * (isHermitian_perturbedLaplacian (pathGraph 5) ε S₁).minEigenvalue <
              (isHermitian_perturbedLaplacian (pathGraph 5) ε S₂).minEigenvalue)) := by
  intro _
  have hconn : (pathGraph 5).Connected := SimpleGraph.connected_pathGraph_add_one 4
  have hdeg : ∀ v : Fin 5, (1 / 4 : ℝ) * ((pathGraph 5).degree v : ℝ) < 1 :=
    degree_pathGraph_mul_lt (by norm_num) (by norm_num)
  have hds := stochasticLaplacian_mem_doublyStochastic (pathGraph 5) (by norm_num)
    fun v ↦ (hdeg v).le
  have hpos := posSemidef_groundedLaplacian (pathGraph 5) {⟨2, by omega⟩}
  have hp : pathSingleOptCenter 5 (by omega) = ⟨2, by omega⟩ := by ext; simp
  obtain ⟨_, hcrit, hmsub, hval, _⟩ :=
    pathGraph_one_port_second_order_and_all_criteria (n := 5) (by decide) (by omega)
      (by norm_num : (0 : ℝ) < 1 / 4)
  rw [hp] at hcrit hmsub hval
  have heq10 : ∀ ε : ℝ,
      (isHermitian_perturbedLaplacian (pathGraph 5) ε {⟨2, by omega⟩}).minEigenvalue =
        (isHermitian_perturbedLaplacian
          (pathGraph 10) ε {⟨2, by omega⟩, ⟨7, by omega⟩}).minEigenvalue :=
    fun ε ↦ by
      have h1 : pathOptimalCenters 5 1 = {⟨2, by omega⟩} := by
        rw [pathOptimalCenters_one (by omega)]
      have h2 : pathOptimalCenters 10 2 = {⟨2, by omega⟩, ⟨7, by omega⟩} := by
        rw [pathOptimalCenters_two_mul_odd (n := 5) (by decide)]
      simpa [h1, h2] using
        minEigenvalue_perturbedLaplacian_pathGraph_two_mul_eq (n := 5) (by decide) ε
  refine ⟨hconn, hdeg, hds, hpos, hmsub, ?_, heq10, ?_⟩
  · convert hval using 2; norm_num
  · filter_upwards [hcrit, eventually_pathGraph_two_ports_gt_two_mul_one_port (n := 5) (by omega)]
      with ε ⟨hmplse, hmplseneg, hmsup, hmsup_unscaled⟩ hconv
    exact ⟨hmplse, hmplseneg, hmsup, hmsup_unscaled, hconv⟩

/-- Intended-domain joint witness on `pathGraph 6` with `τ = 1 / 4 < 1 / 2`:
`stochasticLaplacian (pathGraph 6) (1 / 4)` is doubly stochastic, `{1, 4}` (`1`-indexed `{2, 5}`)
is the unique `2`-center across `IsMPLSEOptimal`, `IsMPLSENegOptimal`, `IsMSubLEOptimal`, and
both scaled and unscaled `IsMSupLEOptimal`, and any nonzero third eigenvector of `L_6` vanishes
solely at `{1, 4}`. -/
theorem intendedDomain_pathGraph_six_joint_witness :
    (pathGraph 6).Connected ∧
      (∀ v : Fin 6, (1 / 4 : ℝ) * ((pathGraph 6).degree v : ℝ) < 1) ∧
      stochasticLaplacian (pathGraph 6) (1 / 4) ∈ doublyStochastic ℝ (Fin 6) ∧
      (∀ S : Finset (Fin 6),
        IsMSubLEOptimal (pathGraph 6) (1 / 4) 2 S ↔ S = {⟨1, by omega⟩, ⟨4, by omega⟩}) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        (∀ S : Finset (Fin 6),
          IsMPLSEOptimal (pathGraph 6) ε 2 S ↔ S = {⟨1, by omega⟩, ⟨4, by omega⟩}) ∧
        (∀ S : Finset (Fin 6),
          IsMPLSENegOptimal (pathGraph 6) ε 2 S ↔ S = {⟨1, by omega⟩, ⟨4, by omega⟩}) ∧
        (∀ S : Finset (Fin 6),
          IsMSupLEOptimal (pathGraph 6) (1 / 4) ((1 / 4) * ε) 2 S ↔
            S = {⟨1, by omega⟩, ⟨4, by omega⟩}) ∧
        (∀ S : Finset (Fin 6),
          IsMSupLEOptimal (pathGraph 6) (1 / 4) ε 2 S ↔
            S = {⟨1, by omega⟩, ⟨4, by omega⟩})) ∧
      (∀ v : Fin 6 → ℝ, v ≠ 0 →
        (pathGraph 6).lapMatrix ℝ *ᵥ v = SimpleGraph.pathLaplacianEigenvalue 6 2 • v →
        ∀ j : Fin 6, v j = 0 ↔ j = ⟨1, by omega⟩ ∨ j = ⟨4, by omega⟩) := by
  have hconn : (pathGraph 6).Connected := SimpleGraph.connected_pathGraph_add_one 5
  have hdeg : ∀ v : Fin 6, (1 / 4 : ℝ) * ((pathGraph 6).degree v : ℝ) < 1 :=
    degree_pathGraph_mul_lt (by norm_num) (by norm_num)
  have hds := stochasticLaplacian_mem_doublyStochastic (pathGraph 6) (by norm_num)
    fun v ↦ (hdeg v).le
  have hp1 : pathDoubleOptCenterLeft 6 (by omega) = ⟨1, by omega⟩ := by ext; simp
  have hp2 : pathDoubleOptCenterRight 6 (by omega) = ⟨4, by omega⟩ := by ext; simp
  obtain ⟨_, hcrit, hmsub, _, hnodal⟩ :=
    pathGraph_two_ports_second_order_and_all_criteria (n := 6) (by decide) (by decide) (by omega)
      (by norm_num : (0 : ℝ) < 1 / 4)
  rw [hp1, hp2] at hcrit hmsub hnodal
  exact ⟨hconn, hdeg, hds, hmsub, hcrit, hnodal⟩

/-- Intended-domain joint witness on `pathGraph 10` (`n = 10` even, `n / 2 = 5` odd) with
`τ = 1 / 4 < 1 / 2`: `{2, 7}` (`1`-indexed `{3, 8}`) is the unique `2`-center across
`IsMPLSEOptimal`, `IsMPLSENegOptimal`, `IsMSubLEOptimal`, and both scaled and unscaled
`IsMSupLEOptimal`. -/
theorem intendedDomain_pathGraph_ten_joint_witness :
    (pathGraph 10).Connected ∧
      (∀ v : Fin 10, (1 / 4 : ℝ) * ((pathGraph 10).degree v : ℝ) < 1) ∧
      stochasticLaplacian (pathGraph 10) (1 / 4) ∈ doublyStochastic ℝ (Fin 10) ∧
      (∀ S : Finset (Fin 10),
        IsMSubLEOptimal (pathGraph 10) (1 / 4) 2 S ↔ S = {⟨2, by omega⟩, ⟨7, by omega⟩}) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        (∀ S : Finset (Fin 10),
          IsMPLSEOptimal (pathGraph 10) ε 2 S ↔ S = {⟨2, by omega⟩, ⟨7, by omega⟩}) ∧
        (∀ S : Finset (Fin 10),
          IsMPLSENegOptimal (pathGraph 10) ε 2 S ↔ S = {⟨2, by omega⟩, ⟨7, by omega⟩}) ∧
        (∀ S : Finset (Fin 10),
          IsMSupLEOptimal (pathGraph 10) (1 / 4) ((1 / 4) * ε) 2 S ↔
            S = {⟨2, by omega⟩, ⟨7, by omega⟩}) ∧
        (∀ S : Finset (Fin 10),
          IsMSupLEOptimal (pathGraph 10) (1 / 4) ε 2 S ↔
            S = {⟨2, by omega⟩, ⟨7, by omega⟩})) := by
  have hconn : (pathGraph 10).Connected := SimpleGraph.connected_pathGraph_add_one 9
  have hdeg : ∀ v : Fin 10, (1 / 4 : ℝ) * ((pathGraph 10).degree v : ℝ) < 1 :=
    degree_pathGraph_mul_lt (by norm_num) (by norm_num)
  have hds := stochasticLaplacian_mem_doublyStochastic (pathGraph 10) (by norm_num)
    fun v ↦ (hdeg v).le
  have hp1 : pathDoubleOptCenterLeft 10 (by omega) = ⟨2, by omega⟩ := by ext; simp
  have hp2 : pathDoubleOptCenterRight 10 (by omega) = ⟨7, by omega⟩ := by ext; simp
  obtain ⟨_, hcrit, hmsub, _, _⟩ :=
    pathGraph_two_ports_second_order_and_all_criteria (n := 10) (by decide) (by decide) (by omega)
      (by norm_num : (0 : ℝ) < 1 / 4)
  rw [hp1, hp2] at hcrit hmsub
  exact ⟨hconn, hdeg, hds, hmsub, hcrit⟩

/-- Intended-domain joint witness on the `11`-vertex benchmark graph `figOneGraph` (`Δ = 3`) with
`τ = 1 / 4 < 1 / Δ = 1 / 3`: `stochasticLaplacian figOneGraph (1 / 4)` is doubly stochastic, and
the unique optimal `1`-center `{4}` is not contained in the unique optimal `2`-center `{2, 7}`. -/
theorem intendedDomain_figOneGraph_joint_witness :
    figOneGraph.Connected ∧
      (∀ v : Fin 11, (1 / 4 : ℝ) * (figOneGraph.degree v : ℝ) < 1) ∧
      stochasticLaplacian figOneGraph (1 / 4) ∈ doublyStochastic ℝ (Fin 11) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        IsMPLSEOptimal figOneGraph ε 1 {4} ∧
        IsMPLSEOptimal figOneGraph ε 2 {2, 7} ∧
        ¬ (({4} : Finset (Fin 11)) ⊆ {2, 7})) := by
  have hdeg : ∀ v : Fin 11, (1 / 4 : ℝ) * (figOneGraph.degree v : ℝ) < 1 := fun v ↦ by
    have hle : (figOneGraph.degree v : ℝ) ≤ 3 := by exact_mod_cast figOneGraph_degree_le_three v
    linarith
  have hds := stochasticLaplacian_mem_doublyStochastic figOneGraph (by norm_num)
    fun v ↦ (hdeg v).le
  refine ⟨figOneGraph_connected, hdeg, hds, ?_⟩
  exact eventually_figOneGraph_mplse_nonmonotonic.mono fun _ ⟨h1, _, h2, _, hsub⟩ ↦ ⟨h1, h2, hsub⟩

end NonVacuityBenchmarks

end Papers.arxiv_2406_05512
