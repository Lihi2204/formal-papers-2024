module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu, Xiongtao Zhang,
   "Exponential synchronization of the Kuramoto model with inertia and frustration under
   locally coupled network", arXiv:2404.18487 (v1), https://arxiv.org/abs/2404.18487.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18487.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Inertial Frustrated Kuramoto Model: Preparatory Estimates and Energy Coercivity

Graph connectivity comparison inequalities, symmetric-network triple-sum reductions, monotonicity
of $\sin x / x$ on $(0, \pi]$, differentiation of the second-order Kuramoto system to the
frequency-acceleration system, and coercivity bounds for the phase and frequency energy
functionals, formalized from Tingting Zhu and Xiongtao Zhang, *Exponential synchronization of the
Kuramoto model with inertia and frustration under locally coupled network* (`arXiv:2404.18487v1`).

## Main declarations

- **Connected-network pairwise comparison inequalities**:
  `Papers.arxiv_2404_18487.sum_edge_sq_le_sum_sq`,
  `Papers.arxiv_2404_18487.sum_edge_sq_le_sum_sq'`,
  `Papers.arxiv_2404_18487.sum_sq_le_of_connected`,
  `Papers.arxiv_2404_18487.graphLambda_mul_sum_sq_le_and_le`.
- **Symmetric index-exchange identity**: `Papers.arxiv_2404_18487.triple_sum_antisymm_eq`.
- **Sinc monotonicity and chord lower bound**: `Papers.arxiv_2404_18487.sin_div_antitoneOn_Ioc_pi`,
  `Papers.arxiv_2404_18487.sin_mul_ge_of_abs_le`.
- **Differentiated frequency-acceleration dynamics**:
  `Papers.arxiv_2404_18487.isFreqDynamicsSol_of_isInertialKuramotoSol`,
  `Papers.arxiv_2404_18487.freq_dynamics_expanded_eq`.
- **Coercivity of phase and frequency energy functionals**:
  `Papers.arxiv_2404_18487.phaseEnergy_ge`,
  `Papers.arxiv_2404_18487.pairDiam_le_sqrt_eight_phaseEnergy`,
  `Papers.arxiv_2404_18487.freqEnergy_ge`,
  `Papers.arxiv_2404_18487.pairDiam_le_sqrt_eight_freqEnergy`.

## Source correspondence

- Section 2.2, Lemma 2.1: `Papers.arxiv_2404_18487.sum_edge_sq_le_sum_sq`,
  `Papers.arxiv_2404_18487.sum_edge_sq_le_sum_sq'`,
  `Papers.arxiv_2404_18487.sum_sq_le_of_connected`,
  `Papers.arxiv_2404_18487.graphLambda_mul_sum_sq_le_and_le`.
- Section 3.2 (Eqs. (3.7)–(3.8), Eq. (3.12)) and Section 4.1–4.2 symmetric index-exchange
  reductions: `Papers.arxiv_2404_18487.triple_sum_antisymm_eq`.
- Monotonicity of $\sin x / x$ on $(0, \pi]$ used in Section 3.2, Eq. (3.6) (Lemma 3.2):
  `Papers.arxiv_2404_18487.sin_div_antitoneOn_Ioc_pi`,
  `Papers.arxiv_2404_18487.sin_mul_ge_of_abs_le`.
- Section 4, Eq. (4.1): `Papers.arxiv_2404_18487.isFreqDynamicsSol_of_isInertialKuramotoSol`.
- Section 4, Eq. (4.2): `Papers.arxiv_2404_18487.freq_dynamics_expanded_eq`.
- Section 3.1, Lemma 3.1: `Papers.arxiv_2404_18487.phaseEnergy_ge`,
  `Papers.arxiv_2404_18487.pairDiam_le_sqrt_eight_phaseEnergy`.
- Section 4.1, Lemma 4.1: `Papers.arxiv_2404_18487.freqEnergy_ge`,
  `Papers.arxiv_2404_18487.pairDiam_le_sqrt_eight_freqEnergy`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18487

/-! ### Connected-Network Pairwise Comparison Inequalities -/

private lemma abs_sub_le_walk_darts_sum {V : Type*} {G : SimpleGraph V} (x : V → ℝ) :
    ∀ {u v : V} (p : G.Walk u v),
      |x u - x v| ≤ (p.darts.map fun d ↦ |x d.fst - x d.snd|).sum
  | _, _, .nil => by simp
  | a, c, @SimpleGraph.Walk.cons _ _ _ b _ hadj p' => by
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
    calc |x a - x c|
        = |(x a - x b) + (x b - x c)| := by ring_nf
      _ ≤ |x a - x b| + |x b - x c| := abs_add_le _ _
      _ ≤ |x a - x b| + (p'.darts.map fun d ↦ |x d.fst - x d.snd|).sum :=
        add_le_add_right (abs_sub_le_walk_darts_sum x p') _

private lemma sq_sub_le_graphDiam_mul_sum_edgeFinset {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    (x : Fin N → ℝ) (u v : Fin N) :
    (x u - x v) ^ 2 ≤ (graphDiam A hA : ℝ) * ∑ q ∈ edgeFinset A, (x q.1 - x q.2) ^ 2 := by
  classical
  let G := WeightedGraph.loopFreeSupportGraph A hA
  have hne : Nonempty (Fin N) := hconn.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
  let p : G.Walk u v := w.bypass
  have hp_path : p.IsPath := w.bypass_isPath
  have hp_len : p.length ≤ graphDiam A hA := by
    rw [graphDiam_def]
    exact (w.length_bypass_le_length.trans_eq hw).trans (G.dist_le_diam hediam)
  have hnodup_darts : p.darts.Nodup :=
    p.darts_nodup_of_support_nodup hp_path.support_nodup
  have hinj_toProd : Function.Injective (SimpleGraph.Dart.toProd : G.Dart → Fin N × Fin N) :=
    fun d₁ d₂ h ↦ SimpleGraph.Dart.ext d₁ d₂ h
  let L : List (Fin N × Fin N) := p.darts.map SimpleGraph.Dart.toProd
  have hnodup_L : L.Nodup := hnodup_darts.map hinj_toProd
  let S : Finset (Fin N × Fin N) := L.toFinset
  have hS_card : S.card = p.length := by
    rw [List.toFinset_card_of_nodup hnodup_L, List.length_map, SimpleGraph.Walk.length_darts]
  have hS_sub : S ⊆ edgeFinset A := by
    intro q hq
    rw [List.mem_toFinset, List.mem_map] at hq
    obtain ⟨d, _, rfl⟩ := hq
    rw [mem_edgeFinset]
    exact ((WeightedGraph.loopFreeSupportGraph_adj A hA d.fst d.snd).mp d.adj).2
  have habs_le : |x u - x v| ≤ ∑ q ∈ S, |x q.1 - x q.2| := by
    have hsum_eq : ∑ q ∈ S, |x q.1 - x q.2| =
        (p.darts.map fun d ↦ |x d.fst - x d.snd|).sum := by
      rw [List.sum_toFinset _ hnodup_L, List.map_map]
      rfl
    rw [hsum_eq]
    exact abs_sub_le_walk_darts_sum x p
  have hcs : (∑ q ∈ S, |x q.1 - x q.2|) ^ 2 ≤
      (S.card : ℝ) * ∑ q ∈ S, (x q.1 - x q.2) ^ 2 := by
    have hmul := Finset.sum_mul_sq_le_sq_mul_sq S (fun q ↦ |x q.1 - x q.2|) (fun _ ↦ (1 : ℝ))
    simpa only [mul_one, one_mul, sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_comm (S.card : ℝ)] using hmul
  calc (x u - x v) ^ 2
      = |x u - x v| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ q ∈ S, |x q.1 - x q.2|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    _ ≤ (S.card : ℝ) * ∑ q ∈ S, (x q.1 - x q.2) ^ 2 := hcs
    _ = (p.length : ℝ) * ∑ q ∈ S, (x q.1 - x q.2) ^ 2 := by rw [hS_card]
    _ ≤ (graphDiam A hA : ℝ) * ∑ q ∈ edgeFinset A, (x q.1 - x q.2) ^ 2 := by
      refine mul_le_mul (Nat.cast_le.mpr hp_len) ?_
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _

/-- The sum of squared differences $(x_i - x_j)^2$ over the directed positive-weight edge set
`edgeFinset A` is at most the sum over all pairs in $\mathrm{Fin}\,N \times \mathrm{Fin}\,N$. -/
theorem sum_edge_sq_le_sum_sq' {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    ∑ p ∈ edgeFinset A, (x p.1 - x p.2) ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 := by
  rw [← Fintype.sum_prod_type']
  exact Finset.sum_le_univ_sum_of_nonneg fun p ↦ sq_nonneg (x p.1 - x p.2)

/-- The sum of squared absolute differences $|x_i - x_j|^2$ over `edgeFinset A` is at most the
double sum over all vertex pairs. -/
theorem sum_edge_sq_le_sum_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    ∑ p ∈ edgeFinset A, |x p.1 - x p.2| ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, |x i - x j| ^ 2 := by
  simpa only [sq_abs] using sum_edge_sq_le_sum_sq' A x

/-- On a connected symmetric weighted network, the full pairwise sum of squared differences is
controlled by the positive-edge sum via the graph constant $\Lambda_1 = (1 + r |E^c|)^{-1}$. -/
theorem sum_sq_le_of_connected {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected) (x : Fin N → ℝ) :
    graphLambda A hA * ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 ≤
      ∑ p ∈ edgeFinset A, (x p.1 - x p.2) ^ 2 := by
  classical
  have hcompl : ∑ p ∈ complEdgeFinset A, (x p.1 - x p.2) ^ 2 ≤
      (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ) *
        ∑ q ∈ edgeFinset A, (x q.1 - x q.2) ^ 2 := by
    calc ∑ p ∈ complEdgeFinset A, (x p.1 - x p.2) ^ 2
        ≤ ∑ _p ∈ complEdgeFinset A,
            ((graphDiam A hA : ℝ) * ∑ q ∈ edgeFinset A, (x q.1 - x q.2) ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ sq_sub_le_graphDiam_mul_sum_edgeFinset hA hconn x p.1 p.2
      _ = ((complEdgeFinset A).card : ℝ) *
            ((graphDiam A hA : ℝ) * ∑ q ∈ edgeFinset A, (x q.1 - x q.2) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ) *
            ∑ q ∈ edgeFinset A, (x q.1 - x q.2) ^ 2 := by
          rw [← complEdgeCard_def]
          ring
  have hfull : ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 ≤
      (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) *
        ∑ p ∈ edgeFinset A, (x p.1 - x p.2) ^ 2 := by
    calc ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2
        = ∑ p : Fin N × Fin N, (x p.1 - x p.2) ^ 2 := (Fintype.sum_prod_type' _).symm
      _ = ∑ p ∈ edgeFinset A ∪ complEdgeFinset A, (x p.1 - x p.2) ^ 2 := by
          rw [union_edgeFinset_complEdgeFinset]
      _ = ∑ p ∈ edgeFinset A, (x p.1 - x p.2) ^ 2 +
            ∑ p ∈ complEdgeFinset A, (x p.1 - x p.2) ^ 2 :=
          Finset.sum_union (disjoint_edgeFinset_complEdgeFinset A)
      _ ≤ ∑ p ∈ edgeFinset A, (x p.1 - x p.2) ^ 2 +
            (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ) *
              ∑ p ∈ edgeFinset A, (x p.1 - x p.2) ^ 2 :=
          add_le_add_right hcompl _
      _ = (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) *
            ∑ p ∈ edgeFinset A, (x p.1 - x p.2) ^ 2 := by ring
  rw [graphLambda_def]
  exact (inv_mul_le_iff₀ (one_add_graphDiam_mul_complEdgeCard_pos A hA)).mpr hfull

/-- Two-sided equivalence of full and edge-restricted pairwise squared differences for both
oscillator phases $\theta(t)$ and frequencies $\omega(t)$ on a connected symmetric network. -/
theorem graphLambda_mul_sum_sq_le_and_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    (θ ω : ℝ → Fin N → ℝ) (t : ℝ) :
    (graphLambda A hA * ∑ i : Fin N, ∑ j : Fin N, |θ t i - θ t j| ^ 2 ≤
        ∑ p ∈ edgeFinset A, |θ t p.1 - θ t p.2| ^ 2 ∧
      ∑ p ∈ edgeFinset A, |θ t p.1 - θ t p.2| ^ 2 ≤
        ∑ i : Fin N, ∑ j : Fin N, |θ t i - θ t j| ^ 2) ∧
    (graphLambda A hA * ∑ i : Fin N, ∑ j : Fin N, |ω t i - ω t j| ^ 2 ≤
        ∑ p ∈ edgeFinset A, |ω t p.1 - ω t p.2| ^ 2 ∧
      ∑ p ∈ edgeFinset A, |ω t p.1 - ω t p.2| ^ 2 ≤
        ∑ i : Fin N, ∑ j : Fin N, |ω t i - ω t j| ^ 2) := by
  refine ⟨⟨?_, sum_edge_sq_le_sum_sq A (θ t)⟩, ⟨?_, sum_edge_sq_le_sum_sq A (ω t)⟩⟩
  · simpa only [sq_abs] using sum_sq_le_of_connected hA hconn (θ t)
  · simpa only [sq_abs] using sum_sq_le_of_connected hA hconn (ω t)

/-! ### Symmetric Index-Exchange Reduction -/

/-- For a symmetric matrix $A$, an antisymmetric kernel $F_{ji} = -F_{ij}$, and $N > 0$,
exchanging summation indices reduces the normalized triple sum
$\frac{1}{N} \sum_{i,j,l} (A_{il} F_{li} - A_{jl} F_{lj}) \cdot 2(v_i - v_j)$ to
$-2 \sum_{i,j} A_{ji} F_{ij} (v_i - v_j)$. -/
theorem triple_sum_antisymm_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) (hN : 0 < N)
    (F : Fin N → Fin N → ℝ) (hF : ∀ i j, F j i = -F i j) (v : Fin N → ℝ) :
    (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * F l i - A j l * F l j) * (2 * (v i - v j)) =
      -2 * ∑ i : Fin N, ∑ j : Fin N, A j i * F i j * (v i - v j) := by
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * F l i - A j l * F l j) * (2 * (v i - v j)) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, A i l * F l i * (2 * (v i - v j))) -
      (∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, A j l * F l j * (2 * (v i - v j))) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hT1 : (∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, A i l * F l i * (2 * (v i - v j))) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, A i j * F j i * (2 * (v i - v l)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hT2 : (∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, A j l * F l j * (2 * (v i - v j))) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, A j i * F i j * (2 * (v l - v j)) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]
  have hcomb : ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * F l i - A j l * F l j) * (2 * (v i - v j)) =
      (N : ℝ) * (-2 * ∑ i : Fin N, ∑ j : Fin N, A j i * F i j * (v i - v j)) := by
    rw [hsplit, hT1, hT2, ← Finset.sum_sub_distrib]
    have hinner : ∀ i j : Fin N,
        ∑ l : Fin N, (A i j * F j i * (2 * (v i - v l)) - A j i * F i j * (2 * (v l - v j))) =
          (N : ℝ) * (-2 * (A j i * F i j * (v i - v j))) := by
      intro i j
      have hterm : ∀ l : Fin N,
          A i j * F j i * (2 * (v i - v l)) - A j i * F i j * (2 * (v l - v j)) =
            -2 * (A j i * F i j * (v i - v j)) := by
        intro l
        rw [hA.symm i j, hF i j]
        ring
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [← Finset.sum_sub_distrib, hinner, ← Finset.mul_sum]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [hcomb]
  field_simp [hN_ne]

/-! ### Sinc Monotonicity and Chord Lower Bound -/

/-- The function $x \mapsto \sin x / x$ is antitone on $(0, \pi]$. -/
theorem sin_div_antitoneOn_Ioc_pi :
    AntitoneOn (fun x : ℝ ↦ Real.sin x / x) (Set.Ioc 0 Real.pi) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.sin x / x) (Set.Ioc 0 Real.pi) :=
    Real.continuous_sin.continuousOn.div continuousOn_id fun _ hx ↦ hx.1.ne'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 Real.pi) hcont
    (f' := fun x ↦ (Real.cos x * x - Real.sin x * 1) / x ^ 2) ?_ ?_
  · intro x hx
    rw [interior_Ioc] at hx
    exact ((Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx.1.ne').hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
    rw [mul_one, sub_nonpos]
    by_cases hlt : x < Real.pi / 2
    · have habs : |x| < Real.pi / 2 := by
        rw [abs_of_pos hx.1]
        exact hlt
      have hsinc : Real.cos x ≤ Real.sin x / x := by
        have h := Real.cos_le_sinc habs
        rwa [Real.sinc_of_ne_zero hx.1.ne'] at h
      exact (le_div_iff₀ hx.1).mp hsinc
    · push Not at hlt
      have hcos : Real.cos x ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hlt (by linarith [Real.pi_pos, hx.2])
      have hprod : Real.cos x * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcos hx.1.le
      have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      linarith

/-- For $0 < D_0 < \pi$ and $|x| \le D_0$, the chord lower bound
$\frac{\sin D_0}{D_0} x^2 \le x \sin x$ holds. -/
theorem sin_mul_ge_of_abs_le {D₀ x : ℝ} (hD₀_pos : 0 < D₀) (hD₀_lt : D₀ < Real.pi)
    (hx : |x| ≤ D₀) : (Real.sin D₀ / D₀) * x ^ 2 ≤ x * Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx_ne
  · norm_num
  · have habs_pos : 0 < |x| := abs_pos.mpr hx_ne
    have hanti : Real.sin D₀ / D₀ ≤ Real.sin |x| / |x| :=
      sin_div_antitoneOn_Ioc_pi ⟨habs_pos, hx.trans hD₀_lt.le⟩ ⟨hD₀_pos, hD₀_lt.le⟩ hx
    have hmul : (Real.sin D₀ / D₀) * x ^ 2 ≤ (Real.sin |x| / |x|) * x ^ 2 :=
      mul_le_mul_of_nonneg_right hanti (sq_nonneg x)
    have hident : (Real.sin |x| / |x|) * x ^ 2 = x * Real.sin x := by
      rcases lt_or_gt_of_ne hx_ne with hneg | hpos
      · rw [abs_of_neg hneg, Real.sin_neg]
        have hneg_ne : -x ≠ 0 := neg_ne_zero.mpr hx_ne
        field_simp [hneg_ne]
      · rw [abs_of_pos hpos]
        field_simp [hx_ne]
    rwa [hident] at hmul

/-! ### Differentiation to Frequency-Acceleration Dynamics -/

/-- Any solution $(\theta, \omega)$ of the second-order inertial Kuramoto system on $[0, \infty)$
satisfies the differentiated frequency-acceleration dynamics `IsFreqDynamicsSol` on
$[t_*, \infty)$ for every $t_* \ge 0$. -/
theorem isFreqDynamicsSol_of_isInertialKuramotoSol {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {m K α : ℝ} {Ω : Fin N → ℝ} {θ ω : ℝ → Fin N → ℝ}
    (hsol : IsInertialKuramotoSol A m K α Ω θ ω) {t_star : ℝ} (ht_star : 0 ≤ t_star) :
    IsFreqDynamicsSol A m K α t_star θ ω
      (fun t i ↦ (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) -
        ω t i) / m) := by
  rw [isInertialKuramotoSol_iff] at hsol
  rw [isFreqDynamicsSol_iff]
  intro t ht i
  have ht0 : 0 ≤ t := ht_star.trans ht
  have hsub : Set.Ici t_star ⊆ Set.Ici 0 := Set.Ici_subset_Ici.mpr ht_star
  have hθ : ∀ j : Fin N, HasDerivWithinAt (fun s ↦ θ s j) (ω t j) (Set.Ici t_star) t :=
    fun j ↦ (hsol t ht0 j).1.mono hsub
  have hω : ∀ j : Fin N, HasDerivWithinAt (fun s ↦ ω s j)
      ((Ω j + (K / (N : ℝ)) * ∑ l : Fin N, A j l * Real.sin (θ t l - θ t j + α) -
        ω t j) / m) (Set.Ici t_star) t :=
    fun j ↦ (hsol t ht0 j).2.mono hsub
  refine ⟨hθ i, hω i, ?_⟩
  have hsum : HasDerivWithinAt
      (fun s ↦ ∑ l : Fin N, A i l * Real.sin (θ s l - θ s i + α))
      (∑ l : Fin N, A i l * Real.cos (θ t l - θ t i + α) * (ω t l - ω t i))
      (Set.Ici t_star) t := by
    refine HasDerivWithinAt.fun_sum fun l _ ↦ ?_
    have harg : HasDerivWithinAt (fun s ↦ θ s l - θ s i + α) (ω t l - ω t i)
        (Set.Ici t_star) t :=
      ((hθ l).fun_sub (hθ i)).add_const α
    exact (harg.sin.const_mul (A i l)).congr_deriv (by ring)
  have hnum : HasDerivWithinAt
      (fun s ↦ Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ s l - θ s i + α) -
        ω s i)
      ((K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.cos (θ t l - θ t i + α) * (ω t l - ω t i) -
        (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) - ω t i) / m)
      (Set.Ici t_star) t :=
    ((hsum.const_mul (K / (N : ℝ))).const_add (Ω i)).fun_sub (hω i)
  exact hnum.div_const m

/-- Angle-addition expansion of the coupling term in the differentiated frequency-acceleration
equation. -/
theorem freq_dynamics_expanded_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (K α : ℝ)
    (θ ω : Fin N → ℝ) (i : Fin N) :
    (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.cos (θ l - θ i + α) * (ω l - ω i) =
      (K / (N : ℝ)) * Real.cos α * ∑ l : Fin N, A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
      (K / (N : ℝ)) * Real.sin α * ∑ l : Fin N, A i l * Real.sin (θ l - θ i) * (ω l - ω i) := by
  have hterm : ∀ l : Fin N,
      A i l * Real.cos (θ l - θ i + α) * (ω l - ω i) =
        Real.cos α * (A i l * Real.cos (θ l - θ i) * (ω l - ω i)) -
        Real.sin α * (A i l * Real.sin (θ l - θ i) * (ω l - ω i)) := by
    intro l
    rw [Real.cos_add]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ### Coercivity of Phase and Frequency Energy Functionals -/

/-- Under the small-inertia condition $m \sqrt{K} < 1 / 8$, the phase energy functional
$\mathcal{E}_1(\theta, \omega)$ dominates $\frac{1}{8} \sum_{i,j} (\theta_i - \theta_j)^2 +
\frac{2}{3} m^2 \sum_{i,j} (\omega_i - \omega_j)^2$. -/
theorem phaseEnergy_ge {N : ℕ} {m K : ℝ} (hmK : m * Real.sqrt K < 1 / 8) (θ ω : Fin N → ℝ) :
    (1 / 8 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 +
      (2 / 3 : ℝ) * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 ≤
    phaseEnergy m K θ ω := by
  rw [phaseEnergy_def]
  have hcross_pt : ∀ i j : Fin N,
      -((3 / 4 : ℝ) * (θ i - θ j) ^ 2 + (4 / 3 : ℝ) * m ^ 2 * (ω i - ω j) ^ 2) ≤
        2 * m * ((θ i - θ j) * (ω i - ω j)) := by
    intro i j
    have hsq : 0 ≤ (3 * (θ i - θ j) + 4 * m * (ω i - ω j)) ^ 2 := sq_nonneg _
    nlinarith
  have hcross :
      -((3 / 4 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 +
          (4 / 3 : ℝ) * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2) ≤
        2 * m * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) * (ω i - ω j) := by
    calc -((3 / 4 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 +
            (4 / 3 : ℝ) * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2)
        = ∑ i : Fin N, ∑ j : Fin N,
            (-((3 / 4 : ℝ) * (θ i - θ j) ^ 2 + (4 / 3 : ℝ) * m ^ 2 * (ω i - ω j) ^ 2)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, 2 * m * ((θ i - θ j) * (ω i - ω j)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcross_pt i j
      _ = 2 * m * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) * (ω i - ω j) := by
          simp only [← Finset.mul_sum]
  have hθ_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- Under $m \sqrt{K} < 1 / 8$, the phase diameter satisfies
$D(\theta) \le \sqrt{8 \mathcal{E}_1(\theta, \omega)}$. -/
theorem pairDiam_le_sqrt_eight_phaseEnergy {N : ℕ} {m K : ℝ} (hmK : m * Real.sqrt K < 1 / 8)
    (θ ω : Fin N → ℝ) : pairDiam θ ≤ Real.sqrt (8 * phaseEnergy m K θ ω) := by
  rw [pairDiam_le_iff (Real.sqrt_nonneg _)]
  intro i j
  have hsingle_inner : (θ i - θ j) ^ 2 ≤ ∑ b : Fin N, (θ i - θ b) ^ 2 :=
    Finset.single_le_sum (fun b _ ↦ sq_nonneg (θ i - θ b)) (Finset.mem_univ j)
  have hsingle : (θ i - θ j) ^ 2 ≤ ∑ a : Fin N, ∑ b : Fin N, (θ a - θ b) ^ 2 :=
    hsingle_inner.trans (Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (θ a - θ b)) (Finset.mem_univ i))
  have hω_nonneg : 0 ≤ (2 / 3 : ℝ) * m ^ 2 * ∑ a : Fin N, ∑ b : Fin N, (ω a - ω b) ^ 2 := by
    positivity
  have hE := phaseEnergy_ge hmK θ ω
  have hsq : |θ i - θ j| ^ 2 ≤ 8 * phaseEnergy m K θ ω := by
    rw [sq_abs]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Under $m \sqrt{K} < 1 / 8$, the frequency energy functional $\mathcal{E}_2(\omega, \omega')$
dominates $\frac{1}{8} \sum_{i,j} (\omega_i - \omega_j)^2 +
\frac{2}{3} m^2 \sum_{i,j} (\omega'_i - \omega'_j)^2$. -/
theorem freqEnergy_ge {N : ℕ} {m K : ℝ} (hmK : m * Real.sqrt K < 1 / 8) (ω ω' : Fin N → ℝ) :
    (1 / 8 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
      (2 / 3 : ℝ) * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ω' i - ω' j) ^ 2 ≤
    freqEnergy m K ω ω' := by
  rw [freqEnergy_eq_phaseEnergy]
  exact phaseEnergy_ge hmK ω ω'

/-- Under $m \sqrt{K} < 1 / 8$, the frequency diameter satisfies
$D(\omega) \le \sqrt{8 \mathcal{E}_2(\omega, \omega')}$. -/
theorem pairDiam_le_sqrt_eight_freqEnergy {N : ℕ} {m K : ℝ} (hmK : m * Real.sqrt K < 1 / 8)
    (ω ω' : Fin N → ℝ) : pairDiam ω ≤ Real.sqrt (8 * freqEnergy m K ω ω') := by
  rw [freqEnergy_eq_phaseEnergy]
  exact pairDiam_le_sqrt_eight_phaseEnergy hmK ω ω'

end Papers.arxiv_2404_18487
