module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, B. R. Rakshith, Sayinath
   Udupa N. V., "On the $\mathcal{ABS}$ spectrum and energy of graphs", arXiv:2409.03287v1,
   https://arxiv.org/abs/2409.03287v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2409_03287.Defs

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2409_03287.EnergyBounds
import Papers.arxiv_2409_03287.SpectralMatrixTools
import Papers.arxiv_2409_03287.SpectralRadiusBounds
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Sum-Connectivity, Randić, and Unicyclic Bounds on the $\mathcal{ABS}$ Spectral Radius

Formalization (under standard Lean axioms) of the sum-connectivity / Randić index bounds
(Theorem 3.5, together with Zhou–Trinajstić 2010 Corollary 1) and the girth $\ge 5$ unicyclic
spectral radius bound (Theorem 3.6) from Section 3 (`\label{sec4}`) of Shetty, Rakshith, and
Sayinath Udupa, "On the $\mathcal{ABS}$ spectrum and energy of graphs" (`arXiv:2409.03287`).
The Randić index $R(G)$ is expressed via the canonical carrier
`G.degreeTopologicalIndex randicWeight` (from `WeightedSpectrum.DegreeWeighted` and `Weights`,
equal to `SimpleGraph.randicIndex`, whose module collides with `TopologicalIndex.Ratio` on
`SimpleGraph.degree_completeBipartiteGraph_inl`).

## Main declarations and source correspondence

- **Theorem 3.5 (with Zhou–Trinajstić 2010, Corollary 1)**:
  `two_mul_sumConnectivityIndex_div_card_le_sumConnectivitySpectralRadius`,
  `isRegular_of_two_mul_sumConnectivityIndex_div_card_eq_sumConnectivitySpectralRadius`,
  `sumConnectivitySpectralRadius_le_sqrt_randicIndex`,
  `nonempty_iso_top_of_sumConnectivitySpectralRadius_eq_sqrt_randicIndex`,
  `sumConnectivityIndex_bound_le_absSpectralRadius`,
  `isRegular_of_sumConnectivityIndex_bound_eq_absSpectralRadius`,
  `absSpectralRadius_le_randicIndex_bound`,
  `nonempty_iso_top_of_absSpectralRadius_eq_randicIndex_bound`.
- **Theorem 3.6**: `absSpectralRadius_le_of_isUnicyclic_of_five_le_egirth`.
-/

@[expose] public section

open scoped Matrix Finset

namespace Papers.arxiv_2409_03287

open SimpleGraph Matrix

/-! ### 1. Sum-Connectivity and Randić Index Bounds (Theorem 3.5 & Zhou–Trinajstić) -/

section IndexBounds

/-- **Zhou–Trinajstić (2010), Corollary 1 (lower bound)**: for any nonempty finite simple graph `G`,
$2\chi(G) / |V| \le \rho(\mathcal{S}(G))$. -/
theorem two_mul_sumConnectivityIndex_div_card_le_sumConnectivitySpectralRadius
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * sumConnectivityIndex G / (Fintype.card V : ℝ) ≤ sumConnectivitySpectralRadius G :=
  two_mul_index_div_card_le_weightedSpectralRadius G
    sumConnectivityWeight sumConnectivityWeight_comm

/-- **Zhou–Trinajstić (2010), Corollary 1 (lower equality)**: if `G` is connected and
$\rho(\mathcal{S}(G)) = 2\chi(G) / |V|$, then `G` is regular. -/
theorem isRegular_of_two_mul_sumConnectivityIndex_div_card_eq_sumConnectivitySpectralRadius
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (heq : sumConnectivitySpectralRadius G =
      2 * sumConnectivityIndex G / (Fintype.card V : ℝ)) : G.IsRegular := by
  rcases lt_or_ge (Fintype.card V) 2 with hlt1 | hcard2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact isRegular_of_subsingleton G
  · have hrow := rowSums_const_of_weightedSpectralRadius_eq G
      sumConnectivityWeight sumConnectivityWeight_comm heq
    simp_rw [← sumConnectivityMatrix_def] at hrow
    rw [G.isRegular_iff_minDegree_eq_maxDegree]; by_contra hne
    have hlt_nat : G.minDegree < G.maxDegree := lt_of_le_of_ne G.minDegree_le_maxDegree hne
    have hδ_real : (1 : ℝ) ≤ G.minDegree := by
      exact_mod_cast one_le_minDegree_of_connected hconn hcard2
    obtain ⟨u, hu⟩ := exists_vertex_degree_eq_minDegree G
    obtain ⟨v, hv⟩ := srb_exists_vertex_degree_eq_maxDegree G
    have hsum_u : ∑ w : V, sumConnectivityMatrix G u w ≤
        (G.minDegree : ℝ) * sumConnectivityWeight (G.minDegree : ℝ) (G.minDegree : ℝ) := by
      rw [sumConnectivityMatrix_def, rowSum_weightedAdjMatrix_eq_sum_neighborFinset]
      refine (Finset.sum_le_sum
        (g := fun _ ↦ sumConnectivityWeight (G.minDegree : ℝ) (G.minDegree : ℝ))
        fun w _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hu, nsmul_eq_mul])
      rw [sumConnectivityWeight_def, sumConnectivityWeight_def, hu]
      refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt ?_)
      linarith [Nat.cast_le (α := ℝ).mpr (G.minDegree_le_degree w)]
    have hsum_v : (G.maxDegree : ℝ) * sumConnectivityWeight (G.maxDegree : ℝ) (G.maxDegree : ℝ) ≤
        ∑ w : V, sumConnectivityMatrix G v w := by
      rw [sumConnectivityMatrix_def, rowSum_weightedAdjMatrix_eq_sum_neighborFinset]
      have hconst_v :
          (G.maxDegree : ℝ) * sumConnectivityWeight (G.maxDegree : ℝ) (G.maxDegree : ℝ) =
            ∑ _w ∈ G.neighborFinset v,
              sumConnectivityWeight (G.maxDegree : ℝ) (G.maxDegree : ℝ) := by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hv, nsmul_eq_mul]
      rw [hconst_v]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [sumConnectivityWeight_def, sumConnectivityWeight_def, hv]
      have hmax_pos : (0 : ℝ) < G.maxDegree := by linarith [Nat.cast_lt (α := ℝ).mpr hlt_nat]
      refine one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (G.degree w)]))
        (Real.sqrt_le_sqrt ?_)
      linarith [Nat.cast_le (α := ℝ).mpr (G.degree_le_maxDegree w)]
    have hstrict : (G.minDegree : ℝ) * sumConnectivityWeight (G.minDegree : ℝ) (G.minDegree : ℝ) <
        (G.maxDegree : ℝ) * sumConnectivityWeight (G.maxDegree : ℝ) (G.maxDegree : ℝ) := by
      have hlt_r : (G.minDegree : ℝ) < G.maxDegree := Nat.cast_lt.mpr hlt_nat
      have hd1 : 0 < Real.sqrt ((G.minDegree : ℝ) + (G.minDegree : ℝ)) :=
        Real.sqrt_pos.mpr (by linarith)
      have hd2 : 0 < Real.sqrt ((G.maxDegree : ℝ) + (G.maxDegree : ℝ)) :=
        Real.sqrt_pos.mpr (by linarith)
      rw [sumConnectivityWeight_def, sumConnectivityWeight_def, mul_one_div, mul_one_div,
        div_lt_div_iff₀ hd1 hd2, ← Real.sqrt_sq (mul_nonneg (by linarith) hd2.le),
        ← Real.sqrt_sq (mul_nonneg (by linarith) hd1.le)]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      have hid : (G.maxDegree : ℝ) ^ 2 * ((G.minDegree : ℝ) + (G.minDegree : ℝ)) -
          (G.minDegree : ℝ) ^ 2 * ((G.maxDegree : ℝ) + (G.maxDegree : ℝ)) =
          2 * (G.minDegree : ℝ) * (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - G.minDegree) := by
        ring
      have hpos : 0 < 2 * (G.minDegree : ℝ) * (G.maxDegree : ℝ) *
          ((G.maxDegree : ℝ) - G.minDegree) :=
        mul_pos (mul_pos (mul_pos zero_lt_two (by linarith)) (by linarith)) (by linarith)
      linarith
    linarith [hsum_u, hsum_v, hrow u v, hstrict]

private lemma sum_sq_sumConnectivityEigenvalues_eq_harmonicIndex {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V),
        G.weightedAdjEigenvalues sumConnectivityWeight sumConnectivityWeight_comm i ^ 2 =
      harmonicIndex G := by
  have hH : (sumConnectivityMatrix G).IsHermitian := isHermitian_sumConnectivityMatrix G
  have hsum : ∑ i : Fin (Fintype.card V),
      G.weightedAdjEigenvalues sumConnectivityWeight sumConnectivityWeight_comm i ^ 2 =
      ∑ v : V, hH.eigenvalues v ^ 2 :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
      _ _ fun _ ↦ rfl).symm
  have htr : ((sumConnectivityMatrix G) ^ 2).trace = ∑ v : V, hH.eigenvalues v ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 2
  rw [hsum, ← htr, sq, Matrix.trace, harmonicIndex_def, degreeTopologicalIndex_def]
  simp only [Matrix.diag_apply, Matrix.mul_apply, sumConnectivityMatrix_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : G.Adj u v
  · have hsum_nn : 0 ≤ (G.degree u : ℝ) + (G.degree v : ℝ) := by positivity
    simp only [huv, huv.symm, ↓reduceIte, sumConnectivityWeight_def, harmonicWeight_def, add_comm]
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hsum_nn]; ring
  · simp [huv, G.adj_comm]

private lemma harmonicWeight_le_randicWeight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmonicWeight x y ≤ randicWeight x y := by
  rw [harmonicWeight_def, randicWeight_def,
    div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (mul_pos hx hy)), one_mul,
    Real.sqrt_mul hx.le y]
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

private lemma harmonicWeight_eq_randicWeight_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmonicWeight x y = randicWeight x y ↔ x = y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rw [harmonicWeight_self, randicWeight_self hx.le]⟩
  rw [harmonicWeight_def, randicWeight_def,
    div_eq_div_iff (by linarith) (Real.sqrt_pos.mpr (mul_pos hx hy)).ne', one_mul,
    Real.sqrt_mul hx.le y] at heq
  have hzero : (Real.sqrt x - Real.sqrt y) ^ 2 = 0 := by
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  exact (Real.sqrt_inj hx.le hy.le).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hzero))

private lemma harmonicIndex_le_randicIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    harmonicIndex G ≤ G.degreeTopologicalIndex randicWeight := by
  rw [harmonicIndex_def, degreeTopologicalIndex_def, degreeTopologicalIndex_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_)
    (by norm_num)
  split_ifs with huv
  · exact harmonicWeight_le_randicWeight (Nat.cast_pos.mpr (one_le_degree_of_adj huv))
      (Nat.cast_pos.mpr (one_le_degree_of_adj huv.symm))
  · exact le_rfl

private lemma sumConnectivitySpectralRadius_sq_le_harmonicIndex {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sumConnectivitySpectralRadius G ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) * harmonicIndex G := by
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let μ := G.weightedAdjEigenvalues sumConnectivityWeight sumConnectivityWeight_comm
  let i0 : Fin n := ⟨0, Fintype.card_pos⟩
  let S : Finset (Fin n) := Finset.univ.erase i0
  have hsum0 :=
    G.sum_weightedAdjEigenvalues_eq_zero sumConnectivityWeight sumConnectivityWeight_comm
  have hsum2 := sum_sq_sumConnectivityEigenvalues_eq_harmonicIndex G
  have hS_sum : ∑ i ∈ S, μ i = -μ i0 := by
    have := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i0); linarith
  have hS_sum2 : ∑ i ∈ S, μ i ^ 2 = harmonicIndex G - μ i0 ^ 2 := by
    have := Finset.add_sum_erase Finset.univ (fun i ↦ μ i ^ 2) (Finset.mem_univ i0); linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) μ
  have hS_card : (∑ _i ∈ S, (1 : ℝ) ^ 2) = (n : ℝ) - 1 := by
    simp [n, S, Finset.card_erase_of_mem (Finset.mem_univ i0), Nat.cast_sub Fintype.card_pos]
  simp only [one_mul, hS_sum, neg_sq, hS_card, hS_sum2] at hcs
  change μ i0 ^ 2 ≤ ((n : ℝ) - 1) / (n : ℝ) * harmonicIndex G
  rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; nlinarith

/-- **Zhou–Trinajstić (2010), Corollary 1 (upper bound)**: for any nonempty finite simple graph `G`,
$\rho(\mathcal{S}(G)) \le \sqrt{\frac{|V| - 1}{|V|} R(G)}$. -/
theorem sumConnectivitySpectralRadius_le_sqrt_randicIndex
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sumConnectivitySpectralRadius G ≤
      Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
        G.degreeTopologicalIndex randicWeight) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Real.sqrt_sq (sumConnectivitySpectralRadius_nonneg G)]
  exact Real.sqrt_le_sqrt ((sumConnectivitySpectralRadius_sq_le_harmonicIndex G).trans
    (mul_le_mul_of_nonneg_left (harmonicIndex_le_randicIndex G)
      (div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)) hn_pos.le)))

private lemma nonempty_iso_top_of_card_lt_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hlt : Fintype.card V < 2) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have : Subsingleton (Fin (Fintype.card V)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_fin]; omega)
  exact ⟨⟨Fintype.equivFin V, fun {a b} ↦ by rw [Subsingleton.elim a b]; simp⟩⟩

/-- **Zhou–Trinajstić (2010), Corollary 1 (upper equality)**: if `G` is connected and
$\rho(\mathcal{S}(G)) = \sqrt{\frac{|V| - 1}{|V|} R(G)}$, then `G` is isomorphic to the complete
graph on `|V|` vertices. -/
theorem nonempty_iso_top_of_sumConnectivitySpectralRadius_eq_sqrt_randicIndex
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (heq : sumConnectivitySpectralRadius G =
      Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
        G.degreeTopologicalIndex randicWeight)) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  rcases lt_or_ge (Fintype.card V) 2 with hlt1 | hcard2
  · exact nonempty_iso_top_of_card_lt_two G hlt1
  · let n : ℕ := Fintype.card V
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by dsimp [n]; exact_mod_cast hcard2
      linarith
    have hR_nn : 0 ≤ G.degreeTopologicalIndex randicWeight :=
      (harmonicIndex_nonneg G).trans (harmonicIndex_le_randicIndex G)
    have hsq_eq : sumConnectivitySpectralRadius G ^ 2 =
        ((n : ℝ) - 1) / (n : ℝ) * G.degreeTopologicalIndex randicWeight := by
      rw [heq, Real.sq_sqrt (mul_nonneg (div_nonneg hn1_pos.le hn_pos.le) hR_nn)]
    have hle1 := sumConnectivitySpectralRadius_sq_le_harmonicIndex G
    have hle2 : ((n : ℝ) - 1) / (n : ℝ) * harmonicIndex G ≤
        ((n : ℝ) - 1) / (n : ℝ) * G.degreeTopologicalIndex randicWeight :=
      mul_le_mul_of_nonneg_left (harmonicIndex_le_randicIndex G) (div_nonneg hn1_pos.le hn_pos.le)
    have hHR_eq : harmonicIndex G = G.degreeTopologicalIndex randicWeight :=
      mul_left_cancel₀ (div_pos hn1_pos hn_pos).ne' (le_antisymm hle2 (by linarith))
    have hadj_deg : ∀ u v : V, G.Adj u v → G.degree u = G.degree v := by
      intro u v huv
      let f : V → V → ℝ := fun a b ↦
        (if G.Adj a b then randicWeight (G.degree a) (G.degree b) else 0) -
          (if G.Adj a b then harmonicWeight (G.degree a) (G.degree b) else 0)
      have hdiff0 : ∑ a : V, ∑ b : V, f a b = 0 := by
        dsimp only [f]; simp_rw [Finset.sum_sub_distrib]
        have h1 : ∑ a : V, ∑ b : V,
            (if G.Adj a b then randicWeight (G.degree a) (G.degree b) else 0) =
            2 * G.degreeTopologicalIndex randicWeight := by rw [degreeTopologicalIndex_def]; ring
        have h2 : ∑ a : V, ∑ b : V,
            (if G.Adj a b then harmonicWeight (G.degree a) (G.degree b) else 0) =
            2 * harmonicIndex G := by rw [harmonicIndex_def, degreeTopologicalIndex_def]; ring
        rw [h1, h2, hHR_eq, sub_self]
      have hf_nn : ∀ a b : V, 0 ≤ f a b := fun a b ↦ by
        dsimp only [f]; split_ifs with hab
        · exact sub_nonneg.mpr (harmonicWeight_le_randicWeight
            (Nat.cast_pos (α := ℝ).mpr (one_le_degree_of_adj hab))
            (Nat.cast_pos (α := ℝ).mpr (one_le_degree_of_adj hab.symm)))
        · norm_num
      have hinner0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hf_nn a b).mp hdiff0 u (Finset.mem_univ u)
      have hent0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hf_nn u b).mp
        hinner0 v (Finset.mem_univ v)
      simp only [f, huv, ↓reduceIte, sub_eq_zero] at hent0
      exact Nat.cast_injective ((harmonicWeight_eq_randicWeight_iff
        (Nat.cast_pos (α := ℝ).mpr (one_le_degree_of_adj huv))
        (Nat.cast_pos (α := ℝ).mpr (one_le_degree_of_adj huv.symm))).mp hent0.symm)
    obtain ⟨d, hd⟩ := isRegular_of_forall_adj_degree_eq hconn hadj_deg
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hd_pos : (0 : ℝ) < d :=
      Nat.cast_pos.mpr (hd v₀ ▸ one_le_degree_of_connected hconn hcard2 v₀)
    have hH_val : harmonicIndex G = (n : ℝ) / 2 := by
      rw [harmonicIndex_def, G.degreeTopologicalIndex_eq_card_edgeFinset_mul_of_isRegularOfDegree
        harmonicWeight hd, harmonicWeight_self, one_div]
      have hedge : 2 * (G.edgeFinset.card : ℝ) = (n : ℝ) * (d : ℝ) := by
        have h1 : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hd _]
        exact_mod_cast (h1.symm.trans G.sum_degrees_eq_twice_card_edges).symm
      field_simp [hd_pos.ne']; linarith
    have hρ_sq : sumConnectivitySpectralRadius G ^ 2 = (d : ℝ) / 2 := by
      let ones : V → ℝ := Function.const V 1
      have hmul : sumConnectivityMatrix G *ᵥ ones =
          ((d : ℝ) * sumConnectivityWeight d d) • ones := by
        ext u; rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        simp only [ones, Function.const_apply, mul_one, sumConnectivityMatrix_def,
          rowSum_weightedAdjMatrix_eq_sum_neighborFinset]
        have hsum : ∑ w ∈ G.neighborFinset u, sumConnectivityWeight (G.degree u) (G.degree w) =
            ∑ _w ∈ G.neighborFinset u, sumConnectivityWeight d d :=
          Finset.sum_congr rfl fun w _ ↦ by rw [hd u, hd w]
        rw [hsum, Finset.sum_const, G.card_neighborFinset_eq_degree, hd u, nsmul_eq_mul]
      have hnn : ∀ u v : V, 0 ≤ sumConnectivityMatrix G u v := fun u v ↦ by
        simp only [sumConnectivityMatrix_apply]
        split_ifs <;> [exact sumConnectivityWeight_nonneg _ _; exact le_rfl]
      have hρ_eq : sumConnectivitySpectralRadius G = (d : ℝ) * sumConnectivityWeight d d := by
        rw [sumConnectivitySpectralRadius_def,
          weightedSpectralRadius_eq_realSpectralRadius_of_nonneg sumConnectivityWeight_comm hnn]
        exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hmul
      rw [hρ_eq, sumConnectivityWeight_def, mul_pow, one_div, inv_pow, Real.sq_sqrt (by linarith)]
      field_simp [hd_pos.ne']; ring
    have hsq_H : sumConnectivitySpectralRadius G ^ 2 = ((n : ℝ) - 1) / (n : ℝ) * harmonicIndex G :=
      le_antisymm (sumConnectivitySpectralRadius_sq_le_harmonicIndex G) (by linarith)
    rw [hρ_sq, hH_val] at hsq_H
    have hd_real : (d : ℝ) = (n : ℝ) - 1 := by
      have : (d : ℝ) / 2 = ((n : ℝ) - 1) / 2 := by convert hsq_H using 1; field_simp [hn_pos.ne']
      linarith
    have hd_nat : d = Fintype.card V - 1 := @Nat.cast_injective ℝ _ _ _ _ (by
      rw [Nat.cast_sub (Fintype.card_pos (α := V)), Nat.cast_one]; exact hd_real)
    have htop := eq_top_of_forall_degree_eq_card_sub_one fun v ↦ (hd v).trans hd_nat
    subst htop; exact ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFin V)⟩

/-- **Theorem 3.5 (lower bound)**: for any nonempty finite simple graph `G`,
$\frac{2\chi(G)}{|V|} \sqrt{2\delta - 2} \le \eta_1(G)$. -/
theorem sumConnectivityIndex_bound_le_absSpectralRadius
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * sumConnectivityIndex G / (Fintype.card V : ℝ) *
      Real.sqrt (2 * (G.minDegree : ℝ) - 2) ≤ absSpectralRadius G := by
  rcases le_or_gt G.minDegree 1 with hδ1 | hδ2
  · have hnonpos : 2 * (G.minDegree : ℝ) - 2 ≤ 0 := by
      have : (G.minDegree : ℝ) ≤ 1 := by exact_mod_cast hδ1
      linarith
    rw [Real.sqrt_eq_zero_of_nonpos hnonpos, mul_zero]
    exact absSpectralRadius_nonneg G
  · have hδ_real : (2 : ℝ) ≤ G.minDegree := by exact_mod_cast hδ2
    have hrt_nn : 0 ≤ Real.sqrt (2 * (G.minDegree : ℝ) - 2) :=
      (Real.sqrt_pos.mpr (by linarith)).le
    exact (mul_le_mul_of_nonneg_right
      (two_mul_sumConnectivityIndex_div_card_le_sumConnectivitySpectralRadius G)
      hrt_nn).trans
      (mul_sumConnectivitySpectralRadius_le_absSpectralRadius hrt_nn
        fun u v _ ↦ Real.sqrt_le_sqrt (by
          have hu : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) :=
            Nat.cast_le.mpr (G.minDegree_le_degree u)
          have hv : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) :=
            Nat.cast_le.mpr (G.minDegree_le_degree v)
          linarith))

/-- **Theorem 3.5 (lower equality)**: if `G` is connected and
$\eta_1(G) = \frac{2\chi(G)}{|V|} \sqrt{2\delta - 2}$, then `G` is regular. -/
theorem isRegular_of_sumConnectivityIndex_bound_eq_absSpectralRadius
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (heq : absSpectralRadius G =
      2 * sumConnectivityIndex G / (Fintype.card V : ℝ) *
        Real.sqrt (2 * (G.minDegree : ℝ) - 2)) : G.IsRegular := by
  rcases lt_or_ge (Fintype.card V) 2 with hlt1 | hcard2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact isRegular_of_subsingleton G
  · have hδ1 := one_le_minDegree_of_connected hconn hcard2
    rcases eq_or_lt_of_le hδ1 with hδ_eq1 | hδ2
    · rw [← hδ_eq1, Nat.cast_one] at heq
      norm_num at heq
      exact isRegular_of_absSpectralRadius_eq_zero_of_one_le_minDegree G hδ1 heq
    · have hδ_real : (2 : ℝ) ≤ G.minDegree := by exact_mod_cast hδ2
      have hrt_pos : 0 < Real.sqrt (2 * (G.minDegree : ℝ) - 2) := Real.sqrt_pos.mpr (by linarith)
      have hinf_ge : Real.sqrt (2 * (G.minDegree : ℝ) - 2) ≤
          Finset.inf' G.edgeFinset (edgeFinset_nonempty_of_connected hconn hcard2)
            (edgeSubTwoSqrt G) :=
        Finset.le_inf' (edgeFinset_nonempty_of_connected hconn hcard2) _ fun e _ ↦ by
          induction e using Sym2.ind with | _ u v =>
            rw [edgeSubTwoSqrt_mk]; refine Real.sqrt_le_sqrt ?_
            have hu : (G.minDegree : ℝ) ≤ G.degree u := Nat.cast_le.mpr (G.minDegree_le_degree u)
            have hv : (G.minDegree : ℝ) ≤ G.degree v := Nat.cast_le.mpr (G.minDegree_le_degree v)
            linarith
      have h1 := mul_le_mul_of_nonneg_right
        (two_mul_sumConnectivityIndex_div_card_le_sumConnectivitySpectralRadius G) hrt_pos.le
      have h2 := mul_le_mul_of_nonneg_left hinf_ge (sumConnectivitySpectralRadius_nonneg G)
      have h3 : sumConnectivitySpectralRadius G *
          Finset.inf' G.edgeFinset (edgeFinset_nonempty_of_connected hconn hcard2)
            (edgeSubTwoSqrt G) ≤ absSpectralRadius G :=
        sumConnectivitySpectralRadius_mul_inf_le_absSpectralRadius G hconn hcard2
      have hsc_eq : sumConnectivitySpectralRadius G =
          2 * sumConnectivityIndex G / (Fintype.card V : ℝ) :=
        mul_right_cancel₀ hrt_pos.ne' (le_antisymm (by linarith) (by linarith)).symm
      exact isRegular_of_two_mul_sumConnectivityIndex_div_card_eq_sumConnectivitySpectralRadius
        G hconn hsc_eq

private lemma sqrt_randic_mul_sqrt_maxDegree_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
        G.degreeTopologicalIndex randicWeight) *
      Real.sqrt (2 * ((G.maxDegree : ℝ) - 1)) =
      Real.sqrt (2 * ((G.maxDegree : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) /
        (Fintype.card V : ℝ) * G.degreeTopologicalIndex randicWeight) := by
  rw [← Real.sqrt_mul (mul_nonneg
    (div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)) (Nat.cast_nonneg _))
    ((harmonicIndex_nonneg G).trans (harmonicIndex_le_randicIndex G)))]
  congr 1; ring

/-- **Theorem 3.5 (upper bound)**: for any nonempty finite simple graph `G`,
$\eta_1(G) \le \sqrt{\frac{2(\Delta - 1)(|V| - 1)}{|V|} R(G)}$. -/
theorem absSpectralRadius_le_randicIndex_bound
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    absSpectralRadius G ≤
      Real.sqrt (2 * ((G.maxDegree : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) /
        (Fintype.card V : ℝ) * G.degreeTopologicalIndex randicWeight) := by
  rcases Nat.eq_zero_or_pos G.maxDegree with hΔ0 | hΔ1
  · have hle := absSpectralRadius_le_sqrt_maxDegree G
    rw [hΔ0] at hle; simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero] at hle
    exact hle.trans (Real.sqrt_nonneg _)
  · rw [← sqrt_randic_mul_sqrt_maxDegree_eq G]
    exact (absSpectralRadius_le_mul_sumConnectivitySpectralRadius (Real.sqrt_nonneg _)
      fun u v _ ↦ Real.sqrt_le_sqrt (by
        have hu : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree u)
        have hv : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree v)
        linarith)).trans (mul_le_mul_of_nonneg_right
      (sumConnectivitySpectralRadius_le_sqrt_randicIndex G) (Real.sqrt_nonneg _))

/-- **Theorem 3.5 (upper equality)**: if `G` is connected and
$\eta_1(G) = \sqrt{\frac{2(\Delta - 1)(|V| - 1)}{|V|} R(G)}$, then `G` is isomorphic to the complete
graph on `|V|` vertices. -/
theorem nonempty_iso_top_of_absSpectralRadius_eq_randicIndex_bound
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (heq : absSpectralRadius G =
      Real.sqrt (2 * ((G.maxDegree : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) /
        (Fintype.card V : ℝ) * G.degreeTopologicalIndex randicWeight)) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  rcases lt_or_ge (Fintype.card V) 2 with hlt1 | hcard2
  · exact nonempty_iso_top_of_card_lt_two G hlt1
  · rcases lt_or_ge G.maxDegree 2 with hΔ2 | hΔ2
    · have hδ1 := one_le_minDegree_of_connected hconn hcard2
      have hreg : G.IsRegularOfDegree 1 := fun v ↦
        le_antisymm (by have := G.degree_le_maxDegree v; omega)
          (hδ1.trans (G.minDegree_le_degree v))
      obtain ⟨e, he⟩ := edgeFinset_nonempty_of_connected hconn hcard2
      have hcard_le2 : Fintype.card V ≤ 2 := by
        induction e using Sym2.ind with | _ u v =>
          have huv : G.Adj u v := (G.mem_edgeFinset.trans G.mem_edgeSet).mp he
          exact card_le_two_of_connected_of_adj_degree_eq_one hconn huv (hreg u) (hreg v)
      have hn2 : Fintype.card V = 2 := by omega
      have htop := eq_top_of_forall_degree_eq_card_sub_one fun v ↦ by rw [hreg v, hn2]
      subst htop; exact ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFin V)⟩
    · have hΔ_real : (2 : ℝ) ≤ G.maxDegree := by exact_mod_cast hΔ2
      have hrt_pos : 0 < Real.sqrt (2 * ((G.maxDegree : ℝ) - 1)) := Real.sqrt_pos.mpr (by linarith)
      have hprod_sqrt := sqrt_randic_mul_sqrt_maxDegree_eq G
      have hsup_le : Finset.sup' G.edgeFinset (edgeFinset_nonempty_of_connected hconn hcard2)
          (edgeSubTwoSqrt G) ≤ Real.sqrt (2 * ((G.maxDegree : ℝ) - 1)) :=
        Finset.sup'_le (edgeFinset_nonempty_of_connected hconn hcard2) _ fun e _ ↦ by
          induction e using Sym2.ind with | _ u v =>
            rw [edgeSubTwoSqrt_mk]; refine Real.sqrt_le_sqrt ?_
            have hu : (G.degree u : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree u)
            have hv : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
            linarith
      have h1 : absSpectralRadius G ≤ sumConnectivitySpectralRadius G *
          Finset.sup' G.edgeFinset (edgeFinset_nonempty_of_connected hconn hcard2)
            (edgeSubTwoSqrt G) :=
        absSpectralRadius_le_sumConnectivitySpectralRadius_mul_sup G hconn hcard2
      have h2 := mul_le_mul_of_nonneg_left hsup_le (sumConnectivitySpectralRadius_nonneg G)
      have h3 := mul_le_mul_of_nonneg_right
        (sumConnectivitySpectralRadius_le_sqrt_randicIndex G) hrt_pos.le
      have hsc_eq : sumConnectivitySpectralRadius G =
          Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
            G.degreeTopologicalIndex randicWeight) :=
        mul_right_cancel₀ hrt_pos.ne' (le_antisymm (by linarith) (by linarith)).symm
      exact nonempty_iso_top_of_sumConnectivitySpectralRadius_eq_sqrt_randicIndex G hconn hsc_eq

end IndexBounds

/-! ### 2. Unicyclic Graphs of Girth at Least 5 (Theorem 3.6) -/

section UnicyclicGirthFive

private lemma isIrreducible_absMatrix_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) :
    (absMatrix G).IsIrreducible := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine isIrreducible_weightedAdjMatrix_of_connected hconn absWeight_nonneg
    fun u v hadj ↦ absWeight_pos ?_
  by_contra hle2; push Not at hle2
  have h1 : (1 : ℝ) ≤ G.degree u := by exact_mod_cast one_le_degree_of_adj hadj
  have h2 : (1 : ℝ) ≤ G.degree v := by exact_mod_cast one_le_degree_of_adj hadj.symm
  have := card_le_two_of_connected_of_adj_degree_eq_one hconn hadj
    (by exact_mod_cast (by linarith : (G.degree u : ℝ) = 1))
    (by exact_mod_cast (by linarith : (G.degree v : ℝ) = 1))
  omega

/-- **Theorem 3.6**: for a unicyclic finite simple graph `G` with girth at least `5`,
$\eta_1(G) \le \sqrt{\frac{(|V| - 3)(|V| + 1)}{|V| - 1}}$. -/
theorem absSpectralRadius_le_of_isUnicyclic_of_five_le_egirth
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (huni : G.IsUnicyclic) (hgirth : 5 ≤ G.egirth) :
    absSpectralRadius G ≤
      Real.sqrt (((Fintype.card V : ℝ) - 3) * ((Fintype.card V : ℝ) + 1) /
        ((Fintype.card V : ℝ) - 1)) := by
  obtain ⟨a, c, hc, hlen_eq⟩ := SimpleGraph.exists_egirth_eq_length.mpr
    (G.not_isAcyclic_of_card_le_card_edgeFinset huni.1 huni.2.ge)
  have hlen5 : 5 ≤ c.length := by exact_mod_cast (hlen_eq ▸ hgirth : (5 : ℕ∞) ≤ c.length)
  let C : Finset V := c.support.tail.toFinset
  have hC_card : 5 ≤ C.card := by
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]; omega
  have hC_deg : ∀ z ∈ C, 2 ≤ G.degree z := fun z hz ↦
    SimpleGraph.two_le_degree_of_mem_cycle_support hc
      (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
  have hn5 : 5 ≤ Fintype.card V := hC_card.trans (Finset.card_le_univ C)
  have hdeg1 : ∀ v : V, 1 ≤ G.degree v := fun v ↦ one_le_degree_of_connected huni.1 (by omega) v
  have hsum_deg : ∑ v : V, G.degree v = 2 * Fintype.card V :=
    G.sum_degrees_eq_twice_card_edges.trans (congrArg (2 * ·) huni.2)
  have hnbr_sum : ∀ u : V, ∑ v ∈ G.neighborFinset u, G.degree v ≤ Fintype.card V + 1 := fun u ↦ by
    let R : Finset V := (Finset.univ.erase u) \ G.neighborFinset u
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u v).mp hv).ne', Finset.mem_univ v⟩
    have hR_card : R.card = (Fintype.card V - 1) - G.degree u := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, G.card_neighborFinset_eq_degree]
    have hR_le : R.card ≤ ∑ w ∈ R, G.degree w := by
      simpa using Finset.sum_le_sum fun w (_ : w ∈ R) ↦ hdeg1 w
    have hpart : ∑ v : V, G.degree v =
        G.degree u + (∑ v ∈ G.neighborFinset u, G.degree v) + ∑ w ∈ R, G.degree w := by
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ u),
        ← Finset.sum_sdiff hsub]; ring
    have := degree_lt_card G u; omega
  have hadj_sum : ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ Fintype.card V - 1 := by
    intro u v huv
    have h3 : 3 ≤ (C \ {u, v}).card := by
      have := Finset.le_card_sdiff ({u, v} : Finset V) C
      have := Finset.card_le_two (a := u) (b := v); omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq h3
    let P : Finset V := {u, v} ∪ T; let S : Finset V := Finset.univ \ P
    have hdisj : Disjoint ({u, v} : Finset V) T :=
      Finset.disjoint_left.mpr fun x hxuv hxT ↦ (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxuv
    have hP_card : P.card = 5 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv.ne, hT_card]
    have hS_card : S.card = Fintype.card V - 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, hP_card]
    have hT_le : 6 ≤ ∑ z ∈ T, G.degree z := by
      simpa [hT_card] using
        Finset.sum_le_sum fun z hz ↦ hC_deg z (Finset.mem_sdiff.mp (hT_sub hz)).1
    have hS_le : Fintype.card V - 5 ≤ ∑ w ∈ S, G.degree w := by
      simpa [hS_card] using Finset.sum_le_sum fun w (_ : w ∈ S) ↦ hdeg1 w
    have hpart : ∑ w : V, G.degree w =
        (G.degree u + G.degree v) + (∑ z ∈ T, G.degree z) + ∑ w ∈ S, G.degree w := by
      rw [← Finset.sum_sdiff (Finset.subset_univ P),
        Finset.sum_union hdisj, Finset.sum_pair huv.ne]; ring
    omega
  have hirr := isIrreducible_absMatrix_of_connected huni.1 (by omega)
  let Y : V → ℝ := fun v ↦ Real.sqrt (G.degree v)
  let t : ℝ := Real.sqrt (((Fintype.card V : ℝ) - 3) * ((Fintype.card V : ℝ) + 1) /
    ((Fintype.card V : ℝ) - 1))
  have hn_real : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn5
  have hsubinv : ∀ u : V, (absMatrix G *ᵥ Y) u ≤ t * Y u := fun u ↦ by
    rw [Matrix.mulVec, dotProduct]; simp only [absMatrix_apply, ite_mul, zero_mul]
    rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter]
    have hw_le : ∀ v ∈ G.neighborFinset u, absWeight (G.degree u) (G.degree v) ≤
        Real.sqrt (((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1)) := fun v hv ↦ by
      have hsum_le : (G.degree u : ℝ) + (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        have h1 : ((G.degree u + G.degree v : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (hadj_sum u v ((G.mem_neighborFinset u v).mp hv))
        rwa [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at h1
      rw [absWeight_def]; refine Real.sqrt_le_sqrt ?_
      have hpos1 : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) := by have := hdeg1 u; positivity
      rw [div_le_div_iff₀ hpos1 (by linarith)]; nlinarith
    have hcs_nbr : ∑ v ∈ G.neighborFinset u, Y v ≤ Real.sqrt ((Fintype.card V : ℝ) + 1) * Y u := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G.neighborFinset u) (fun _ ↦ (1 : ℝ)) Y
      have hYsq : ∑ v ∈ G.neighborFinset u, Y v ^ 2 ≤ (Fintype.card V : ℝ) + 1 := by
        have h1 : ((∑ v ∈ G.neighborFinset u, G.degree v : ℕ) : ℝ) ≤
            ((Fintype.card V + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hnbr_sum u)
        push_cast at h1; simpa [Y, Real.sq_sqrt (Nat.cast_nonneg _)] using h1
      simp only [one_mul, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
        one_pow] at hcs
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun v _ ↦ Real.sqrt_nonneg _),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree u)]
    refine ((Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right (hw_le v hv)
      (Real.sqrt_nonneg _)).trans_eq (Finset.mul_sum ..).symm).trans
        ((mul_le_mul_of_nonneg_left hcs_nbr (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg (by linarith) (by linarith))]; congr 2; ring
  have hY_ne : Y ≠ 0 := fun h0 ↦
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg1 ‹Nonempty V›.some))).ne' (congrFun h0 _)
  have hMs : (absMatrix G).IsSymm := isHermitian_iff_isSymm.mp (isHermitian_absMatrix G)
  obtain ⟨v₀, hv₀_dot, hv₀_eig⟩ := hMs.exists_unit_eigenvector_maxEigenvalue
  rw [hMs.maxEigenvalue_eq_eigenvalues₀_zero] at hv₀_eig
  exact eigenvalue_le_of_mulVec_le_of_isIrreducible hirr (fun _ ↦ Real.sqrt_nonneg _)
    hY_ne hsubinv ⟨v₀, fun h0 ↦ by simp [h0] at hv₀_dot, hv₀_eig⟩

end UnicyclicGirthFive

end Papers.arxiv_2409_03287
