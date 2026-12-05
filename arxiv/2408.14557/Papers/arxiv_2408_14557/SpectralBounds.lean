module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Jajcay, Jorik Jooken, István
   Porupsánszki, "On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration",
   arXiv:2408.14557 (v1), https://arxiv.org/abs/2408.14557, DOI: https://doi.org/10.37236/13333.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RegularTreeWalks
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import Papers.arxiv_2408_14557.Prop1

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Spectral Lower Bounds for Vertex-Girth-Regular Graphs

Formalization of the spectral lower bounds in Section 4 (lines 565–593) of `arXiv:2408.14557v1`:
double counting of girth-cycles (`mul_cycleCount_eq_of_isVGRWith`), spectral power-sum identities
at `g / 2` and `g` (plus polynomial specializations at `g = 4, 6, 8`), positivity of the four
spectral bound expressions, Theorem 9 on arbitrary (possibly
disconnected) and bipartite `vgr(n, k, g, λ)`-graphs as well as `vgrMinOrder` /
`vgrBipartiteMinOrder`, and sharpness witnesses on `K_{3,3}` and `C_6`.

## Main declarations

- **Double counting & spectral moments**:
  `Papers.arxiv_2408_14557.mul_cycleCount_eq_of_isVGRWith`,
  `Papers.arxiv_2408_14557.sum_adjEigenvalues_pow_half_of_isRegularOfDegree`,
  `Papers.arxiv_2408_14557.sum_adjEigenvalues_pow_half_of_isVGRWith`,
  `Papers.arxiv_2408_14557.sum_adjEigenvalues_pow_div_two_of_isVGRWith`,
  `Papers.arxiv_2408_14557.sum_adjEigenvalues_pow_girth_of_isVGRWith`,
  `Papers.arxiv_2408_14557.sum_adjEigenvalues_pow_four_of_isVGRWith`,
  `Papers.arxiv_2408_14557.sum_adjEigenvalues_pow_six_of_isVGRWith`,
  `Papers.arxiv_2408_14557.sum_adjEigenvalues_pow_eight_of_isVGRWith`.
- **Spectral bound functions & positivity**:
  `Papers.arxiv_2408_14557.spectralBoundModZero`,
  `Papers.arxiv_2408_14557.spectralBoundModZeroBipartite`,
  `Papers.arxiv_2408_14557.spectralBoundModTwo`,
  `Papers.arxiv_2408_14557.spectralBoundModTwoBipartite`,
  `Papers.arxiv_2408_14557.spectralBoundModZero_denom_pos`,
  `Papers.arxiv_2408_14557.spectralBoundModTwo_denom_pos`.
- **Spectral lower bounds & sharpness**:
  `Papers.arxiv_2408_14557.thm9_mod_zero_of_isVGRWith`,
  `Papers.arxiv_2408_14557.thm9_mod_zero_bipartite_of_isVGRWith`,
  `Papers.arxiv_2408_14557.thm9_mod_two_of_isVGRWith`,
  `Papers.arxiv_2408_14557.thm9_mod_two_bipartite_of_isVGRWith`,
  `Papers.arxiv_2408_14557.thm9_mod_zero_vgrMinOrder`,
  `Papers.arxiv_2408_14557.thm9_mod_zero_vgrBipartiteMinOrder`,
  `Papers.arxiv_2408_14557.thm9_mod_two_vgrMinOrder`,
  `Papers.arxiv_2408_14557.thm9_mod_two_vgrBipartiteMinOrder`,
  `Papers.arxiv_2408_14557.vgrBipartiteMinOrder_three_four_six`,
  `Papers.arxiv_2408_14557.vgrBipartiteMinOrder_two_six_one`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2408.14557v1`), Section 4,
lines 565–593. Source discrepancies: None.
-/

public section

open scoped ENNReal Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

/-! ### 1. Vertex-Cycle Double Counting and Spectral Power-Sum Identities -/

section SpectralMoments

private lemma card_incident_vertices_eq_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (γ : SimpleCycle G) :
    (Finset.univ.filter fun u : V ↦ ∃ e ∈ γ.edges, u ∈ e).card = γ.length := by
  let U := Finset.univ.filter fun u : V ↦ ∃ e ∈ γ.edges, u ∈ e
  have hrow : ∑ u : V, ∑ e ∈ γ.edges, (if u ∈ e then (1 : ℕ) else 0) = 2 * U.card := by
    have hsplit : ∀ u : V, ∑ e ∈ γ.edges, (if u ∈ e then (1 : ℕ) else 0) =
        if u ∈ U then 2 else 0 := fun u ↦ by
      rw [← Finset.card_filter]
      by_cases hu : ∃ e ∈ γ.edges, u ∈ e
      · have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        simp only [huU, ↓reduceIte]; exact γ.card_edges_incident_of_mem hu
      · have huU : u ∉ U := fun hm ↦ hu (Finset.mem_filter.mp hm).2
        simp only [huU, ↓reduceIte]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        exact fun e he ↦ hu ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
    simp_rw [hsplit]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hcol : ∑ e ∈ γ.edges, ∑ u : V, (if u ∈ e then (1 : ℕ) else 0) = 2 * γ.length := by
    have hedge : ∀ e ∈ γ.edges, ∑ u : V, (if u ∈ e then (1 : ℕ) else 0) = 2 := fun e he ↦ by
      have hnd : ¬ e.IsDiag := γ.not_isDiag_of_mem_edges he
      induction e using Sym2.ind with | _ a b =>
      rw [← Finset.card_filter, show (Finset.univ.filter fun u : V ↦ u ∈ s(a, b)) = {a, b} by
        ext u; simp [Sym2.mem_iff], Finset.card_pair (Sym2.mk_isDiag_iff.not.mp hnd)]
    rw [Finset.sum_congr rfl hedge, Finset.sum_const, smul_eq_mul, mul_comm, ← γ.length_def]
  have hcomm : ∑ u : V, ∑ e ∈ γ.edges, (if u ∈ e then (1 : ℕ) else 0) =
      ∑ e ∈ γ.edges, ∑ u : V, (if u ∈ e then (1 : ℕ) else 0) := Finset.sum_comm
  rw [hrow, hcol] at hcomm
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcomm

/-- Double-counting identity for vertex-girth-regular graphs: in any `vgr(n, k, g, lam)`-graph `G`,
`g * G.cycleCount g = n * lam`. -/
theorem mul_cycleCount_eq_of_isVGRWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hG : IsVGRWith G n k g lam) :
    g * G.cycleCount g = n * lam := by
  classical
  have hrow : ∑ u : V, ∑ γ ∈ G.cyclesOfLength g,
      (if ∃ e ∈ γ.edges, u ∈ e then (1 : ℕ) else 0) = n * lam := by
    have hu_eq : ∀ u : V, ∑ γ ∈ G.cyclesOfLength g,
        (if ∃ e ∈ γ.edges, u ∈ e then (1 : ℕ) else 0) = lam := fun u ↦ by
      rw [← Finset.card_filter, ← vertexCyclesOfLength_def G g u, ← vertexCycleCount_def G g u,
        hG.vertexCycleCount_eq u]
    simp_rw [hu_eq]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hG.card_eq]
  have hcol : ∑ γ ∈ G.cyclesOfLength g, ∑ u : V,
      (if ∃ e ∈ γ.edges, u ∈ e then (1 : ℕ) else 0) = g * G.cycleCount g := by
    have hγ_eq : ∀ γ ∈ G.cyclesOfLength g, ∑ u : V,
        (if ∃ e ∈ γ.edges, u ∈ e then (1 : ℕ) else 0) = g := fun γ hγ ↦ by
      rw [← Finset.card_filter, card_incident_vertices_eq_length γ,
        (G.mem_cyclesOfLength g γ).mp hγ]
    rw [Finset.sum_congr rfl hγ_eq, Finset.sum_const, smul_eq_mul, mul_comm, ← G.cycleCount_def g]
  have hcomm : ∑ u : V, ∑ γ ∈ G.cyclesOfLength g,
      (if ∃ e ∈ γ.edges, u ∈ e then (1 : ℕ) else 0) =
      ∑ γ ∈ G.cyclesOfLength g, ∑ u : V, (if ∃ e ∈ γ.edges, u ∈ e then (1 : ℕ) else 0) :=
    Finset.sum_comm
  exact (hcol.symm.trans hcomm.symm).trans hrow

/-- In any finite `k`-regular graph `G` of even extended girth `2 * h`, the `h`-th spectral moment
`∑ i, (G.adjEigenvalues i) ^ h` equals `|V| * cycleFreeClosedWalkCount h k`. -/
theorem sum_adjEigenvalues_pow_half_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k h : ℕ}
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = ((2 * h : ℕ) : ℕ∞)) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ h =
      (Fintype.card V : ℝ) * (cycleFreeClosedWalkCount h k : ℝ) := by
  have hg3 : 3 ≤ 2 * h := (obs_mooreBound hreg hg).1
  have hlt : (h : ℕ∞) < G.egirth := by rw [hg]; exact Nat.cast_lt.mpr (by omega)
  rw [← G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow h,
    trace_adjMatrix_pow_eq_of_lt_egirth hreg hlt]

/-- In any `vgr(n, k, 2 * h, lam)`-graph `G`, the `h`-th spectral moment of the adjacency matrix
equals `n * cycleFreeClosedWalkCount h k`. -/
theorem sum_adjEigenvalues_pow_half_of_isVGRWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k h lam : ℕ}
    (hG : IsVGRWith G n k (2 * h) lam) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ h =
      (n : ℝ) * (cycleFreeClosedWalkCount h k : ℝ) := by
  rw [sum_adjEigenvalues_pow_half_of_isRegularOfDegree hG.isRegularOfDegree hG.egirth_eq,
    hG.card_eq]

/-- In any `vgr(n, k, g, lam)`-graph `G` of even girth `g`, the `(g / 2)`-th spectral moment of the
adjacency matrix equals `n * cycleFreeClosedWalkCount (g / 2) k`. -/
theorem sum_adjEigenvalues_pow_div_two_of_isVGRWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ}
    (hG : IsVGRWith G n k g lam) (hg : Even g) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ (g / 2) =
      (n : ℝ) * (cycleFreeClosedWalkCount (g / 2) k : ℝ) := by
  have hg_eq : 2 * (g / 2) = g := Nat.mul_div_cancel' hg.two_dvd
  exact sum_adjEigenvalues_pow_half_of_isVGRWith (hg_eq.symm ▸ hG)

/-- In any `vgr(n, k, g, lam)`-graph `G`, the `g`-th spectral moment of the adjacency matrix equals
`n * (cycleFreeClosedWalkCount g k + 2 * lam)`. -/
theorem sum_adjEigenvalues_pow_girth_of_isVGRWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ}
    (hG : IsVGRWith G n k g lam) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ g =
      (n : ℝ) * ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ)) := by
  have hcyc : (g : ℝ) * (G.cycleCount g : ℝ) = (n : ℝ) * (lam : ℝ) := by
    exact_mod_cast mul_cycleCount_eq_of_isVGRWith hG
  rw [← G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow g,
    trace_adjMatrix_pow_egirth_eq hG.isRegularOfDegree hG.egirth_eq, hG.card_eq]
  linear_combination 2 * hcyc

/-- Polynomial fourth-moment identity `∑ i, λᵢ^4 = n * (2 k^2 - k + 2 lam)` for any
`vgr(n, k, 4, lam)`-graph. -/
theorem sum_adjEigenvalues_pow_four_of_isVGRWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k lam : ℕ}
    (hG : IsVGRWith G n k 4 lam) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ 4 =
      (n : ℝ) * (2 * (k : ℝ) ^ 2 - (k : ℝ) + 2 * (lam : ℝ)) := by
  rw [sum_adjEigenvalues_pow_girth_of_isVGRWith hG, cycleFreeClosedWalkCount_four_real]

/-- Polynomial sixth-moment identity `∑ i, λᵢ^6 = n * (5 k^3 - 6 k^2 + 2 k + 2 lam)` for any
`vgr(n, k, 6, lam)`-graph. -/
theorem sum_adjEigenvalues_pow_six_of_isVGRWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k lam : ℕ}
    (hG : IsVGRWith G n k 6 lam) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ 6 =
      (n : ℝ) * (5 * (k : ℝ) ^ 3 - 6 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 2 * (lam : ℝ)) := by
  rw [sum_adjEigenvalues_pow_girth_of_isVGRWith hG, cycleFreeClosedWalkCount_six_real]

/-- Polynomial eighth-moment identity
`∑ i, λᵢ^8 = n * (14 k^4 - 28 k^3 + 20 k^2 - 5 k + 2 lam)` for any `vgr(n, k, 8, lam)`-graph. -/
theorem sum_adjEigenvalues_pow_eight_of_isVGRWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k lam : ℕ}
    (hG : IsVGRWith G n k 8 lam) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ 8 =
      (n : ℝ) * (14 * (k : ℝ) ^ 4 - 28 * (k : ℝ) ^ 3 + 20 * (k : ℝ) ^ 2 -
        5 * (k : ℝ) + 2 * (lam : ℝ)) := by
  rw [sum_adjEigenvalues_pow_girth_of_isVGRWith hG, cycleFreeClosedWalkCount_eight_real]

end SpectralMoments

/-! ### 2. Spectral Lower-Bound Expressions and Positivity -/

section SpectralBoundDefs

/-- Non-bipartite spectral lower bound on the order of a `vgr(n, k, g, lam)`-graph with
`g ≡ 0 (mod 4)`:
`(c(g, k) + 2 lam + k^g - 2 c(g / 2, k) k^(g / 2)) / (c(g, k) - c(g / 2, k)^2 + 2 lam)`. -/
noncomputable def spectralBoundModZero (k g lam : ℕ) : ℝ :=
  ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ) + (k : ℝ) ^ g -
      2 * (cycleFreeClosedWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
    ((cycleFreeClosedWalkCount g k : ℝ) - (cycleFreeClosedWalkCount (g / 2) k : ℝ) ^ 2 +
      2 * (lam : ℝ))

/-- Definitional unfolding of `spectralBoundModZero`. -/
theorem spectralBoundModZero_def (k g lam : ℕ) :
    spectralBoundModZero k g lam =
      ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ) + (k : ℝ) ^ g -
          2 * (cycleFreeClosedWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
        ((cycleFreeClosedWalkCount g k : ℝ) - (cycleFreeClosedWalkCount (g / 2) k : ℝ) ^ 2 +
          2 * (lam : ℝ)) := by rfl

/-- Bipartite spectral lower bound on the order of a bipartite `vgr(n, k, g, lam)`-graph with
`g ≡ 0 (mod 4)`:
`2 * (c(g, k) + 2 lam + k^g - 2 c(g / 2, k) k^(g / 2)) / (c(g, k) - c(g / 2, k)^2 + 2 lam)`. -/
noncomputable def spectralBoundModZeroBipartite (k g lam : ℕ) : ℝ :=
  2 * (((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ) + (k : ℝ) ^ g -
      2 * (cycleFreeClosedWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
    ((cycleFreeClosedWalkCount g k : ℝ) - (cycleFreeClosedWalkCount (g / 2) k : ℝ) ^ 2 +
      2 * (lam : ℝ)))

/-- Definitional unfolding of `spectralBoundModZeroBipartite`. -/
theorem spectralBoundModZeroBipartite_def (k g lam : ℕ) :
    spectralBoundModZeroBipartite k g lam =
      2 * (((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ) + (k : ℝ) ^ g -
          2 * (cycleFreeClosedWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2)) /
        ((cycleFreeClosedWalkCount g k : ℝ) - (cycleFreeClosedWalkCount (g / 2) k : ℝ) ^ 2 +
          2 * (lam : ℝ))) := by rfl

/-- `spectralBoundModZeroBipartite` equals twice `spectralBoundModZero`. -/
@[simp, grind =]
theorem spectralBoundModZeroBipartite_eq_two_mul (k g lam : ℕ) :
    spectralBoundModZeroBipartite k g lam = 2 * spectralBoundModZero k g lam := by rfl

/-- Non-bipartite spectral lower bound on the order of a `vgr(n, k, g, lam)`-graph with
`g ≡ 2 (mod 4)`: `(c(g, k) + 2 lam + k^g) / (c(g, k) + 2 lam)`. -/
noncomputable def spectralBoundModTwo (k g lam : ℕ) : ℝ :=
  ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ) + (k : ℝ) ^ g) /
    ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ))

/-- Definitional unfolding of `spectralBoundModTwo`. -/
theorem spectralBoundModTwo_def (k g lam : ℕ) :
    spectralBoundModTwo k g lam =
      ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ) + (k : ℝ) ^ g) /
        ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ)) := by rfl

/-- Bipartite spectral lower bound on the order of a bipartite `vgr(n, k, g, lam)`-graph with
`g ≡ 2 (mod 4)`: `2 k^g / (c(g, k) + 2 lam)`. -/
noncomputable def spectralBoundModTwoBipartite (k g lam : ℕ) : ℝ :=
  (2 * (k : ℝ) ^ g) / ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ))

/-- Definitional unfolding of `spectralBoundModTwoBipartite`. -/
theorem spectralBoundModTwoBipartite_def (k g lam : ℕ) :
    spectralBoundModTwoBipartite k g lam =
      (2 * (k : ℝ) ^ g) / ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ)) := by rfl

/-- Strict positivity of the denominator `c(g, k) - c(g / 2, k)^2 + 2 lam` whenever `2 ≤ k`,
`4 ≤ g`, and `4 ∣ g`. -/
theorem spectralBoundModZero_denom_pos {k g : ℕ} (lam : ℕ) (hk : 2 ≤ k) (hg4 : 4 ≤ g)
    (hdvd : 4 ∣ g) :
    0 < (cycleFreeClosedWalkCount g k : ℝ) - (cycleFreeClosedWalkCount (g / 2) k : ℝ) ^ 2 +
      2 * (lam : ℝ) := by
  obtain ⟨m, rfl⟩ := hdvd
  rw [show 4 * m / 2 = 2 * m by omega]
  have hlt : ((cycleFreeClosedWalkCount (2 * m) k : ℝ) ^ 2) <
      (cycleFreeClosedWalkCount (4 * m) k : ℝ) := by
    exact_mod_cast sq_cycleFreeClosedWalkCount_lt hk (by omega : 1 ≤ m)
  have hlam : (0 : ℝ) ≤ 2 * (lam : ℝ) := by positivity
  linarith

/-- Strict positivity of the denominator `c(g, k) + 2 lam` whenever `2 ≤ k`, `2 ≤ g`, and `g` is
even. -/
theorem spectralBoundModTwo_denom_pos {k g : ℕ} (lam : ℕ) (hk : 2 ≤ k) (hg2 : 2 ≤ g)
    (heven : Even g) :
    0 < (cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ) := by
  obtain ⟨m, hm_eq⟩ := heven
  rw [show g = 2 * m by omega]
  have hle : (k : ℝ) ≤ (cycleFreeClosedWalkCount (2 * m) k : ℝ) := by
    exact_mod_cast le_cycleFreeClosedWalkCount_two_mul hk (by omega : 1 ≤ m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlam : (0 : ℝ) ≤ 2 * (lam : ℝ) := by positivity
  linarith

/-- For `2 ≤ k`, `4 ≤ g`, and `g % 4 = 0`, `1 ≤ spectralBoundModZero k g lam`. -/
theorem one_le_spectralBoundModZero {k g : ℕ} (lam : ℕ) (hk : 2 ≤ k) (hg4 : 4 ≤ g)
    (hg : g % 4 = 0) :
    1 ≤ spectralBoundModZero k g lam := by
  have hden := spectralBoundModZero_denom_pos lam hk hg4 (Nat.dvd_of_mod_eq_zero hg)
  have hkh : ((k : ℝ) ^ (g / 2)) ^ 2 = (k : ℝ) ^ g := by rw [← pow_mul]; congr 1; omega
  rw [spectralBoundModZero_def, one_le_div hden]
  nlinarith [sq_nonneg ((k : ℝ) ^ (g / 2) - (cycleFreeClosedWalkCount (g / 2) k : ℝ))]

/-- Strict positivity of `spectralBoundModZero k g lam` for `2 ≤ k`, `4 ≤ g`, and `g % 4 = 0`. -/
theorem spectralBoundModZero_pos {k g : ℕ} (lam : ℕ) (hk : 2 ≤ k) (hg4 : 4 ≤ g)
    (hg : g % 4 = 0) :
    0 < spectralBoundModZero k g lam :=
  lt_of_lt_of_le zero_lt_one (one_le_spectralBoundModZero lam hk hg4 hg)

/-- For `2 ≤ k`, `4 ≤ g`, and `g % 4 = 0`, `2 ≤ spectralBoundModZeroBipartite k g lam`. -/
theorem two_le_spectralBoundModZeroBipartite {k g : ℕ} (lam : ℕ) (hk : 2 ≤ k) (hg4 : 4 ≤ g)
    (hg : g % 4 = 0) :
    2 ≤ spectralBoundModZeroBipartite k g lam := by
  rw [spectralBoundModZeroBipartite_eq_two_mul]
  linarith [one_le_spectralBoundModZero lam hk hg4 hg]

/-- Strict positivity of `spectralBoundModZeroBipartite k g lam` for `2 ≤ k`, `4 ≤ g`, and
`g % 4 = 0`. -/
theorem spectralBoundModZeroBipartite_pos {k g : ℕ} (lam : ℕ) (hk : 2 ≤ k) (hg4 : 4 ≤ g)
    (hg : g % 4 = 0) :
    0 < spectralBoundModZeroBipartite k g lam :=
  lt_of_lt_of_le zero_lt_two (two_le_spectralBoundModZeroBipartite lam hk hg4 hg)

/-- For `2 ≤ k` and `g % 4 = 2`, `1 < spectralBoundModTwo k g lam`. -/
theorem one_lt_spectralBoundModTwo {k g : ℕ} (lam : ℕ) (hk : 2 ≤ k) (hg : g % 4 = 2) :
    1 < spectralBoundModTwo k g lam := by
  have hden := spectralBoundModTwo_denom_pos lam hk (by omega : 2 ≤ g) ⟨g / 2, by omega⟩
  have hk_pow : (0 : ℝ) < (k : ℝ) ^ g := pow_pos (by exact_mod_cast (by omega : 0 < k)) g
  rw [spectralBoundModTwo_def, lt_div_iff₀ hden]; linarith

/-- Strict positivity of `spectralBoundModTwo k g lam` for `2 ≤ k` and `g % 4 = 2`. -/
theorem spectralBoundModTwo_pos {k g : ℕ} (lam : ℕ) (hk : 2 ≤ k) (hg : g % 4 = 2) :
    0 < spectralBoundModTwo k g lam :=
  zero_lt_one.trans (one_lt_spectralBoundModTwo lam hk hg)

/-- Strict positivity of `spectralBoundModTwoBipartite k g lam` for `2 ≤ k` and `g % 4 = 2`. -/
theorem spectralBoundModTwoBipartite_pos {k g : ℕ} (lam : ℕ) (hk : 2 ≤ k) (hg : g % 4 = 2) :
    0 < spectralBoundModTwoBipartite k g lam := by
  have hden := spectralBoundModTwo_denom_pos lam hk (by omega : 2 ≤ g) ⟨g / 2, by omega⟩
  have hk_pow : (0 : ℝ) < 2 * (k : ℝ) ^ g := by
    positivity [pow_pos (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k) g]
  rw [spectralBoundModTwoBipartite_def]; exact div_pos hk_pow hden

end SpectralBoundDefs

/-! ### 3. Spectral Lower Bounds on Graph Order and Extremal Order Functions -/

section SpectralOrderBounds

private lemma four_le_order_of_isVGRWith_of_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hG : IsVGRWith G n k g lam) (heven : Even g) :
    4 ≤ n := by
  have hg3 : 3 ≤ g := hG.three_le_girth
  have hh2 : 2 ≤ g / 2 := by obtain ⟨m, hm⟩ := heven; omega
  have hmoore : 4 ≤ mooreBound k g := by
    rw [mooreBound_of_even k heven]
    exact (by decide : 4 ≤ mooreBoundEven 2 2).trans (mooreBoundEven_mono hG.two_le_degree hh2)
  exact hmoore.trans hG.mooreBound_le_order

private lemma nonbipartite_quadratic_moment_ineq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hG : IsVGRWith G n k g lam) (heven : Even g) :
    (cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ) + (k : ℝ) ^ g -
        2 * (cycleFreeClosedWalkCount (g / 2) k : ℝ) * (k : ℝ) ^ (g / 2) ≤
      (n : ℝ) * ((cycleFreeClosedWalkCount g k : ℝ) -
        (cycleFreeClosedWalkCount (g / 2) k : ℝ) ^ 2 + 2 * (lam : ℝ)) := by
  classical
  have hn4 : 4 ≤ n := four_le_order_of_isVGRWith_of_even hG heven
  have hcard : Fintype.card V = n := hG.card_eq
  have : Nonempty V := hG.nonempty
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let S₁ : Finset (Fin (Fintype.card V)) := Finset.univ.erase i₀
  let h : ℕ := g / 2
  have hh2 : h * 2 = g := by have := Nat.mul_div_cancel' heven.two_dvd; omega
  let f : Fin (Fintype.card V) → ℝ := fun i ↦ (G.adjEigenvalues i) ^ h
  have hi₀ : G.adjEigenvalues i₀ = (k : ℝ) := hG.isRegularOfDegree.adjEigenvalues_zero
  have hcard_S₁ : (#S₁ : ℝ) = (n : ℝ) - 1 := by
    have hc : #S₁ = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, hcard]
    rw [hc, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsum_f : ∑ i ∈ S₁, f i =
      (n : ℝ) * (cycleFreeClosedWalkCount h k : ℝ) - (k : ℝ) ^ h := by
    have htot := sum_adjEigenvalues_pow_div_two_of_isVGRWith hG heven
    have hsplit := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i₀)
    dsimp only [S₁, f, h] at hsplit ⊢; rw [hi₀, htot] at hsplit; linarith
  have hsum_sq : ∑ i ∈ S₁, f i ^ 2 =
      (n : ℝ) * ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ)) - (k : ℝ) ^ g := by
    have htot := sum_adjEigenvalues_pow_girth_of_isVGRWith hG
    have hpow : ∀ i : Fin (Fintype.card V), f i ^ 2 = (G.adjEigenvalues i) ^ g := fun i ↦ by
      dsimp only [f]; rw [← pow_mul, hh2]
    have hsplit := Finset.sum_erase_add Finset.univ (fun i ↦ f i ^ 2) (Finset.mem_univ i₀)
    simp_rw [hpow] at hsplit ⊢; rw [hi₀, htot] at hsplit; dsimp only [S₁]; linarith
  have hcs : (∑ i ∈ S₁, f i) ^ 2 ≤ (#S₁ : ℝ) * ∑ i ∈ S₁, f i ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [hsum_f, hcard_S₁, hsum_sq] at hcs
  have hkh_sq : ((k : ℝ) ^ h) ^ 2 = (k : ℝ) ^ g := by rw [← pow_mul, hh2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  nlinarith

private lemma bipartite_sums_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ}
    (hG : IsVGRWith G n k g lam) (hbip : G.IsBipartite) (heven : Even g) :
    let h := g / 2
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩
    let S₂ : Finset (Fin (Fintype.card V)) := Finset.univ \ {i₀, Fin.rev i₀}
    let f : Fin (Fintype.card V) → ℝ := fun i ↦ (G.adjEigenvalues i) ^ h
    (#S₂ : ℝ) = (n : ℝ) - 2 ∧
      ∑ i ∈ S₂, f i =
        (n : ℝ) * (cycleFreeClosedWalkCount h k : ℝ) - ((k : ℝ) ^ h + (-(k : ℝ)) ^ h) ∧
      ∑ i ∈ S₂, f i ^ 2 =
        (n : ℝ) * ((cycleFreeClosedWalkCount g k : ℝ) + 2 * (lam : ℝ)) - 2 * (k : ℝ) ^ g := by
  intro h i₀ S₂ f
  have hn4 : 4 ≤ n := four_le_order_of_isVGRWith_of_even hG heven
  have hcard : Fintype.card V = n := hG.card_eq
  have : Nonempty V := hG.nonempty
  have hne_idx : Fin.rev i₀ ≠ i₀ := Fin.ne_of_val_ne (by simp only [i₀, Fin.val_rev]; omega)
  have hS₂_eq : S₂ = (Finset.univ.erase i₀).erase (Fin.rev i₀) := by
    ext x; simp only [S₂, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or, Finset.mem_erase]; tauto
  have hmem_rev : Fin.rev i₀ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨hne_idx, Finset.mem_univ _⟩
  have hcard_S₂ : (#S₂ : ℝ) = (n : ℝ) - 2 := by
    have hc : #S₂ = n - 2 := by
      rw [hS₂_eq, Finset.card_erase_of_mem hmem_rev,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, hcard]
      omega
    rw [hc, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  have hi₀ : G.adjEigenvalues i₀ = (k : ℝ) := hG.isRegularOfDegree.adjEigenvalues_zero
  have hirev : G.adjEigenvalues (Fin.rev i₀) = -(k : ℝ) := by
    rw [hbip.adjEigenvalues_rev i₀, hi₀]
  have hsum_two : ∀ gFn : Fin (Fintype.card V) → ℝ,
      ∑ i ∈ S₂, gFn i = (∑ i : Fin (Fintype.card V), gFn i) - gFn i₀ - gFn (Fin.rev i₀) :=
    fun gFn ↦ by
      have h1 := Finset.sum_erase_add (Finset.univ.erase i₀) gFn hmem_rev
      have h2 := Finset.sum_erase_add Finset.univ gFn (Finset.mem_univ i₀)
      rw [hS₂_eq]; linarith
  have hh2 : h * 2 = g := by have := Nat.mul_div_cancel' heven.two_dvd; omega
  refine ⟨hcard_S₂, ?_, ?_⟩
  · rw [hsum_two f, sum_adjEigenvalues_pow_div_two_of_isVGRWith hG heven]
    dsimp only [f, h]; rw [hi₀, hirev]; ring
  · have hpow : ∀ i : Fin (Fintype.card V), f i ^ 2 = (G.adjEigenvalues i) ^ g := fun i ↦ by
      dsimp only [f]; rw [← pow_mul, hh2]
    rw [hsum_two (fun i ↦ f i ^ 2)]; simp_rw [hpow]
    rw [sum_adjEigenvalues_pow_girth_of_isVGRWith hG, hi₀, hirev, heven.neg_pow]; ring

private lemma mod_zero_of_isVGRWith_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hk : 2 ≤ k) (hg4 : 4 ≤ g) (hg : g % 4 = 0)
    (hG : IsVGRWith G n k g lam) :
    spectralBoundModZero k g lam ≤ (n : ℝ) := by
  have hden := spectralBoundModZero_denom_pos lam hk hg4 (Nat.dvd_of_mod_eq_zero hg)
  have hineq := nonbipartite_quadratic_moment_ineq hG ⟨g / 2, by omega⟩
  rw [spectralBoundModZero_def, div_le_iff₀ hden]; linarith

private lemma mod_zero_bipartite_of_isVGRWith_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hk : 2 ≤ k) (hg4 : 4 ≤ g) (hg : g % 4 = 0)
    (hG : IsVGRWith G n k g lam) (hbip : G.IsBipartite) :
    spectralBoundModZeroBipartite k g lam ≤ (n : ℝ) := by
  classical
  have heven : Even g := ⟨g / 2, by omega⟩
  have heven_h : Even (g / 2) := ⟨g / 4, by omega⟩
  obtain ⟨hcard_S₂, hsum_f, hsum_sq⟩ := bipartite_sums_sdiff hG hbip heven
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.univ \ {⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩,
      Fin.rev ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩})
    (f := fun i ↦ (G.adjEigenvalues i) ^ (g / 2))
  rw [hsum_f, heven_h.neg_pow, hcard_S₂, hsum_sq] at hcs
  have hkh_sq : ((k : ℝ) ^ (g / 2)) ^ 2 = (k : ℝ) ^ g := by rw [← pow_mul]; congr 1; omega
  have hn4 : 4 ≤ n := four_le_order_of_isVGRWith_of_even hG heven
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden := spectralBoundModZero_denom_pos lam hk hg4 (Nat.dvd_of_mod_eq_zero hg)
  rw [spectralBoundModZeroBipartite_def, ← mul_div_assoc, div_le_iff₀ hden]; nlinarith

private lemma mod_two_of_isVGRWith_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hk : 2 ≤ k) (hg : g % 4 = 2)
    (hG : IsVGRWith G n k g lam) :
    spectralBoundModTwo k g lam ≤ (n : ℝ) := by
  have heven : Even g := ⟨g / 2, by omega⟩
  have hineq := nonbipartite_quadratic_moment_ineq hG heven
  rw [cycleFreeClosedWalkCount_odd (ℓ := g / 2) ⟨g / 4, by omega⟩, Nat.cast_zero] at hineq
  rw [spectralBoundModTwo_def,
    div_le_iff₀ (spectralBoundModTwo_denom_pos lam hk (by omega) heven)]
  linarith

private lemma mod_two_bipartite_of_isVGRWith_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hk : 2 ≤ k) (hg : g % 4 = 2)
    (hG : IsVGRWith G n k g lam) (hbip : G.IsBipartite) :
    spectralBoundModTwoBipartite k g lam ≤ (n : ℝ) := by
  classical
  have heven : Even g := ⟨g / 2, by omega⟩
  have hodd_h : Odd (g / 2) := ⟨g / 4, by omega⟩
  obtain ⟨hcard_S₂, hsum_f, hsum_sq⟩ := bipartite_sums_sdiff hG hbip heven
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.univ \ {⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩,
      Fin.rev ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩})
    (f := fun i ↦ (G.adjEigenvalues i) ^ (g / 2))
  rw [hsum_f, cycleFreeClosedWalkCount_odd hodd_h, Nat.cast_zero, mul_zero, hodd_h.neg_pow,
    add_neg_cancel, sub_self, hcard_S₂, hsum_sq] at hcs
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast four_le_order_of_isVGRWith_of_even hG heven
  rw [spectralBoundModTwoBipartite_def,
    div_le_iff₀ (spectralBoundModTwo_denom_pos lam hk (by omega) heven)]
  nlinarith

/-- Spectral lower bound on the order `n` of any (possibly disconnected) `vgr(n, k, g, lam)`-graph
when `g % 4 = 0`: `spectralBoundModZero k g lam ≤ n`. -/
theorem thm9_mod_zero_of_isVGRWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hG : IsVGRWith G n k g lam) (hg : g % 4 = 0) :
    spectralBoundModZero k g lam ≤ (n : ℝ) := by
  have hg3 : 3 ≤ g := hG.three_le_girth
  exact mod_zero_of_isVGRWith_aux hG.two_le_degree (by omega) hg hG

/-- Spectral lower bound on the order `n` of any (possibly disconnected) bipartite
`vgr(n, k, g, lam)`-graph when `g % 4 = 0`: `spectralBoundModZeroBipartite k g lam ≤ n`. -/
theorem thm9_mod_zero_bipartite_of_isVGRWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hG : IsVGRWith G n k g lam) (hbip : G.IsBipartite) (hg : g % 4 = 0) :
    spectralBoundModZeroBipartite k g lam ≤ (n : ℝ) := by
  have hg3 : 3 ≤ g := hG.three_le_girth
  exact mod_zero_bipartite_of_isVGRWith_aux hG.two_le_degree (by omega) hg hG hbip

/-- Spectral lower bound on the order `n` of any (possibly disconnected) `vgr(n, k, g, lam)`-graph
when `g % 4 = 2`: `spectralBoundModTwo k g lam ≤ n`. -/
theorem thm9_mod_two_of_isVGRWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hG : IsVGRWith G n k g lam) (hg : g % 4 = 2) :
    spectralBoundModTwo k g lam ≤ (n : ℝ) :=
  mod_two_of_isVGRWith_aux hG.two_le_degree hg hG

/-- Spectral lower bound on the order `n` of any (possibly disconnected) bipartite
`vgr(n, k, g, lam)`-graph when `g % 4 = 2`: `spectralBoundModTwoBipartite k g lam ≤ n`. -/
theorem thm9_mod_two_bipartite_of_isVGRWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k g lam : ℕ} (hG : IsVGRWith G n k g lam) (hbip : G.IsBipartite) (hg : g % 4 = 2) :
    spectralBoundModTwoBipartite k g lam ≤ (n : ℝ) :=
  mod_two_bipartite_of_isVGRWith_aux hG.two_le_degree hg hG hbip

/-- Extended-nonnegative-real spectral lower bound on `vgrMinOrder k g lam` (`n(k, g, λ)`) for all
`k, lam : ℕ` and `g` with `g % 4 = 0`. -/
theorem thm9_mod_zero_vgrMinOrder {k g : ℕ} (lam : ℕ) (hg : g % 4 = 0) :
    ENNReal.ofReal (spectralBoundModZero k g lam) ≤ ((vgrMinOrder k g lam : ℕ∞) : ℝ≥0∞) := by
  rcases eq_or_ne (vgrMinOrder k g lam) ⊤ with htop | hne
  · rw [htop, ENat.toENNReal_top]; exact le_top
  · obtain ⟨v, hv_eq, ⟨G, hG⟩⟩ := exists_existsVGR_eq_vgrMinOrder hne
    rw [← hv_eq, ENat.toENNReal_coe]
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using thm9_mod_zero_of_isVGRWith hG hg)

/-- Extended-nonnegative-real spectral lower bound on `vgrBipartiteMinOrder k g lam`
(`n_2(k, g, λ)`) for all `k, lam : ℕ` and `g` with `g % 4 = 0`. -/
theorem thm9_mod_zero_vgrBipartiteMinOrder {k g : ℕ} (lam : ℕ) (hg : g % 4 = 0) :
    ENNReal.ofReal (spectralBoundModZeroBipartite k g lam) ≤
      ((vgrBipartiteMinOrder k g lam : ℕ∞) : ℝ≥0∞) := by
  rcases eq_or_ne (vgrBipartiteMinOrder k g lam) ⊤ with htop | hne
  · rw [htop, ENat.toENNReal_top]; exact le_top
  · obtain ⟨v, hv_eq, ⟨G, hG, hbip⟩⟩ := exists_existsBipartiteVGR_eq_vgrBipartiteMinOrder hne
    rw [← hv_eq, ENat.toENNReal_coe]
    exact ENNReal.ofReal_le_of_le_toReal
      (by simpa using thm9_mod_zero_bipartite_of_isVGRWith hG hbip hg)

/-- Extended-nonnegative-real spectral lower bound on `vgrMinOrder k g lam` (`n(k, g, λ)`) for all
`k, lam : ℕ` and `g` with `g % 4 = 2`. -/
theorem thm9_mod_two_vgrMinOrder {k g : ℕ} (lam : ℕ) (hg : g % 4 = 2) :
    ENNReal.ofReal (spectralBoundModTwo k g lam) ≤ ((vgrMinOrder k g lam : ℕ∞) : ℝ≥0∞) := by
  rcases eq_or_ne (vgrMinOrder k g lam) ⊤ with htop | hne
  · rw [htop, ENat.toENNReal_top]; exact le_top
  · obtain ⟨v, hv_eq, ⟨G, hG⟩⟩ := exists_existsVGR_eq_vgrMinOrder hne
    rw [← hv_eq, ENat.toENNReal_coe]
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using thm9_mod_two_of_isVGRWith hG hg)

/-- Extended-nonnegative-real spectral lower bound on `vgrBipartiteMinOrder k g lam`
(`n_2(k, g, λ)`) for all `k, lam : ℕ` and `g` with `g % 4 = 2`. -/
theorem thm9_mod_two_vgrBipartiteMinOrder {k g : ℕ} (lam : ℕ) (hg : g % 4 = 2) :
    ENNReal.ofReal (spectralBoundModTwoBipartite k g lam) ≤
      ((vgrBipartiteMinOrder k g lam : ℕ∞) : ℝ≥0∞) := by
  rcases eq_or_ne (vgrBipartiteMinOrder k g lam) ⊤ with htop | hne
  · rw [htop, ENat.toENNReal_top]; exact le_top
  · obtain ⟨v, hv_eq, ⟨G, hG, hbip⟩⟩ := exists_existsBipartiteVGR_eq_vgrBipartiteMinOrder hne
    rw [← hv_eq, ENat.toENNReal_coe]
    exact ENNReal.ofReal_le_of_le_toReal
      (by simpa using thm9_mod_two_bipartite_of_isVGRWith hG hbip hg)

/-- Real-valued spectral lower bound on `vgrMinOrder k g lam` when `g % 4 = 0` and a
`vgr(v, k, g, lam)`-graph exists (`vgrMinOrder k g lam ≠ ⊤`). -/
theorem thm9_mod_zero_vgrMinOrder_real {k g lam : ℕ} (hg : g % 4 = 0)
    (h : vgrMinOrder k g lam ≠ ⊤) :
    spectralBoundModZero k g lam ≤ ((vgrMinOrder k g lam : ℕ∞) : ℝ≥0∞).toReal := by
  obtain ⟨v, hv_eq, ⟨G, hG⟩⟩ := exists_existsVGR_eq_vgrMinOrder h
  rw [← hv_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  exact thm9_mod_zero_of_isVGRWith hG hg

/-- Real-valued spectral lower bound on `vgrBipartiteMinOrder k g lam` when `g % 4 = 0` and a
bipartite `vgr(v, k, g, lam)`-graph exists (`vgrBipartiteMinOrder k g lam ≠ ⊤`). -/
theorem thm9_mod_zero_vgrBipartiteMinOrder_real {k g lam : ℕ} (hg : g % 4 = 0)
    (h : vgrBipartiteMinOrder k g lam ≠ ⊤) :
    spectralBoundModZeroBipartite k g lam ≤
      ((vgrBipartiteMinOrder k g lam : ℕ∞) : ℝ≥0∞).toReal := by
  obtain ⟨v, hv_eq, ⟨G, hG, hbip⟩⟩ := exists_existsBipartiteVGR_eq_vgrBipartiteMinOrder h
  rw [← hv_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  exact thm9_mod_zero_bipartite_of_isVGRWith hG hbip hg

/-- Real-valued spectral lower bound on `vgrMinOrder k g lam` when `g % 4 = 2` and a
`vgr(v, k, g, lam)`-graph exists (`vgrMinOrder k g lam ≠ ⊤`). -/
theorem thm9_mod_two_vgrMinOrder_real {k g lam : ℕ} (hg : g % 4 = 2)
    (h : vgrMinOrder k g lam ≠ ⊤) :
    spectralBoundModTwo k g lam ≤ ((vgrMinOrder k g lam : ℕ∞) : ℝ≥0∞).toReal := by
  obtain ⟨v, hv_eq, ⟨G, hG⟩⟩ := exists_existsVGR_eq_vgrMinOrder h
  rw [← hv_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  exact thm9_mod_two_of_isVGRWith hG hg

/-- Real-valued spectral lower bound on `vgrBipartiteMinOrder k g lam` when `g % 4 = 2` and a
bipartite `vgr(v, k, g, lam)`-graph exists (`vgrBipartiteMinOrder k g lam ≠ ⊤`). -/
theorem thm9_mod_two_vgrBipartiteMinOrder_real {k g lam : ℕ} (hg : g % 4 = 2)
    (h : vgrBipartiteMinOrder k g lam ≠ ⊤) :
    spectralBoundModTwoBipartite k g lam ≤
      ((vgrBipartiteMinOrder k g lam : ℕ∞) : ℝ≥0∞).toReal := by
  obtain ⟨v, hv_eq, ⟨G, hG, hbip⟩⟩ := exists_existsBipartiteVGR_eq_vgrBipartiteMinOrder h
  rw [← hv_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  exact thm9_mod_two_bipartite_of_isVGRWith hG hbip hg

end SpectralOrderBounds

/-! ### 4. Concrete Intended-Domain Evaluations and Sharpness Witnesses -/

section Witnesses

/-- Evaluation `spectralBoundModZero 3 4 6 = 3` at the `(3, 4)`-Moore parameter triple
`(k, g, lam) = (3, 4, 6)`. -/
theorem spectralBoundModZero_three_four_six : spectralBoundModZero 3 4 6 = 3 := by
  rw [spectralBoundModZero_def, show (4 : ℕ) / 2 = 2 from rfl, cycleFreeClosedWalkCount_four_real,
    cycleFreeClosedWalkCount_two]
  norm_num

/-- Sharpness evaluation `spectralBoundModZeroBipartite 3 4 6 = 6`, matching the order of
`K_{3,3}`. -/
theorem spectralBoundModZeroBipartite_three_four_six :
    spectralBoundModZeroBipartite 3 4 6 = 6 := by
  rw [spectralBoundModZeroBipartite_eq_two_mul, spectralBoundModZero_three_four_six]; norm_num

/-- Exact extremal bipartite order `vgrBipartiteMinOrder 3 4 6 = 6`, proved via the `g % 4 = 0`
spectral lower bound and the `K_{3,3}` witness. -/
theorem vgrBipartiteMinOrder_three_four_six : vgrBipartiteMinOrder 3 4 6 = 6 := by
  refine le_antisymm
    (vgrBipartiteMinOrder_le existsBipartiteVGR_completeBipartiteGraph_fin_three_three) ?_
  have hspec := thm9_mod_zero_vgrBipartiteMinOrder (k := 3) (g := 4) 6 rfl
  rw [spectralBoundModZeroBipartite_three_four_six, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
    ENNReal.ofReal_natCast] at hspec
  exact ENat.natCast_le_toENNReal.mp hspec

/-- Evaluation `spectralBoundModTwo 2 6 1 = 43 / 11` at `(k, g, lam) = (2, 6, 1)`. -/
theorem spectralBoundModTwo_two_six_one : spectralBoundModTwo 2 6 1 = 43 / 11 := by
  rw [spectralBoundModTwo_def, cycleFreeClosedWalkCount_six_real]; norm_num

/-- Evaluation `spectralBoundModTwoBipartite 2 6 1 = 64 / 11` at `(k, g, lam) = (2, 6, 1)`. -/
theorem spectralBoundModTwoBipartite_two_six_one :
    spectralBoundModTwoBipartite 2 6 1 = 64 / 11 := by
  rw [spectralBoundModTwoBipartite_def, cycleFreeClosedWalkCount_six_real]; norm_num

/-- Exact extremal bipartite order `vgrBipartiteMinOrder 2 6 1 = 6`, proved solely from the
`g % 4 = 2` spectral lower bound `64 / 11 ≤ v` (`5 < 64 / 11`) and the `cycleGraph 6` witness. -/
theorem vgrBipartiteMinOrder_two_six_one : vgrBipartiteMinOrder 2 6 1 = 6 := by
  have hbip6 : ExistsBipartiteVGR 6 2 6 1 :=
    (isVGRWith_cycleGraph (by decide : 3 ≤ 6)).existsBipartiteVGR
      (IsBipartite.cycleGraph_of_even (by decide))
  refine le_antisymm (vgrBipartiteMinOrder_le hbip6)
    (le_vgrBipartiteMinOrder_iff.mpr fun v hv ↦ ?_)
  obtain ⟨G, hG, hGbip⟩ := hv
  have hle := thm9_mod_two_bipartite_of_isVGRWith hG hGbip rfl
  rw [spectralBoundModTwoBipartite_two_six_one] at hle
  have hgt : (5 : ℝ) < (v : ℝ) := by linarith
  have hv5 : 5 < v := by exact_mod_cast hgt
  exact_mod_cast (by omega : 6 ≤ v)

end Witnesses

end Papers.arxiv_2408_14557
