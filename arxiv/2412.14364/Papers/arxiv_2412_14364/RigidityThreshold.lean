module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, Alan Lew, Peleg
   Michaeli, "Minimum degree conditions for graph rigidity", arXiv:2412.14364,
   https://arxiv.org/abs/2412.14364, DOI: https://doi.org/10.1112/blms.70279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14364.CloseToBipartite
public import Papers.arxiv_2412_14364.LargeDimension
public import Papers.arxiv_2412_14364.SmallDimension

/-!
# Large-Dimension Rigidity Threshold, Figure 1 Geometry, and Non-Vacuity Witnesses

This module completes the formalization of Krivelevich, Lew, and Michaeli, *Minimum degree
conditions for graph rigidity* (`arXiv:2412.14364`) under standard Lean axioms:

1. **Theorem 1.3 (`\label{thm:approx}`, `exists_isRigidGraph_of_minDegree_ge`)**: there exist
   constants $c > 0$ and $n_0 \ge 2$ such that for every $n \ge n_0$ and
   $1 \le d \le c n / \log^2 n$, every $n$-vertex graph $G$ with
   $\delta(G) \ge (n + 2d) / 2 - 1$ is $d$-rigid, proved by combining Proposition 4.1
   (`admitsStrongRigidPartition_of_isBetaCloseBipartite`), Theorem 2.3
   (`isRigidGraph_of_admitsStrongRigidPartition`), and Proposition 4.2
   (`isRigidGraph_of_isBetaFarBipartite`).
2. **Necessary edge bound and Figure 1 (`\label{fig:conj}`)**:
   - `card_edgeFinset_add_choose_ge_of_isRigidGraph`: every $d$-rigid graph on $n \ge d$ vertices
     satisfies $|E(G)| + \binom{d + 1}{2} \ge d n$, achieved whenever
     $\delta(G) \ge 2d - d(d + 1)/n$ (`card_edgeFinset_ge_of_minDegree_ge_edgeCountBound`).
   - `connectivityMinDegBound`, `edgeCountMinDegBound`, and `minDegBounds_eq_iff_and_intersection`:
     exact factorization and intersection of the two lower-bound curves at $d = (n - 2)/2$ and
     $\delta = (3n - 6)/4$.
   - `graphRigidity`: maximal $d < |V|$ for which $G$ is $d$-rigid (`dirac.tex:464, 534`), agreeing
     with the unrestricted supremum on every non-complete graph $G \ne \top$ and evaluated sharply
     on $\top$ (`n - 1`) and $\mathrm{OK}_{m, m, d}$ (`d` for $d < m$).
3. **Intended-domain joint non-vacuity witnesses**: explicit non-complete ($G \ne \top$) graphs
   jointly satisfying all hypotheses of Theorem 1.2 (`\label{thm:exact}`), Theorem 1.3
   (`\label{thm:approx}`), Theorem 1.4 (`\label{thm:pseudo}`), Proposition 4.1
   (`\label{prop:approx:close}`), and Proposition 4.2 (`\label{prop:approx:far}`).
-/

public section

open Finset

namespace Papers.arxiv_2412_14364

/-! ### 1. Main large-dimension rigidity theorem (`\label{thm:approx}`) -/

section LargeDimMainTheorem

private lemma log_ge_one_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  have hexp1 : Real.exp 1 ≤ (n : ℝ) := by
    have hpow : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 2
    have h2 : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp1

/-- **Theorem 1.3 (`\label{thm:approx}`):** there exist constants $c > 0$ and $n_0 \ge 2$ such that
for every $n \ge n_0$ and $1 \le d \le c n / \log^2 n$, every $n$-vertex graph $G$ with
$\delta(G) \ge (n + 2d)/2 - 1$ is $d$-rigid. -/
theorem exists_isRigidGraph_of_minDegree_ge :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        n₀ ≤ Fintype.card V →
        1 ≤ d →
        (d : ℝ) ≤ c * (Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 2 →
        ((Fintype.card V : ℝ) + 2 * (d : ℝ)) / 2 - 1 ≤ (G.minDegree : ℝ) →
        G.IsRigidGraph d := by
  obtain ⟨β, hβ, c₁, hc₁, n₁, _, hclose⟩ := admitsStrongRigidPartition_of_isBetaCloseBipartite
  obtain ⟨c₂, hc₂, n₂, _, hfar⟩ := isRigidGraph_of_isBetaFarBipartite hβ
  let c : ℝ := min (min c₁ c₂) (1 / 2)
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (by norm_num)
  let n₀ : ℕ := max (max n₁ n₂) 4
  have hn₀2 : 2 ≤ n₀ := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨c, hc, n₀, hn₀2, fun {V} _ _ G _ {d} hn₀ hd1 hdc hmin ↦ ?_⟩
  set n := Fintype.card V
  have hn₁ : n₁ ≤ n := ((le_max_left n₁ n₂).trans (le_max_left _ _)).trans hn₀
  have hn₂ : n₂ ≤ n := ((le_max_right n₁ n₂).trans (le_max_left _ _)).trans hn₀
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn₀
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := log_ge_one_of_ge_four hn4
  have hdc₁ : (d : ℝ) ≤ c₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    refine hdc.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (Nat.cast_nonneg n)
  have hdc₂ : (d : ℝ) ≤ c₂ * (n : ℝ) / Real.log (n : ℝ) := by
    have hc_le : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hlog_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    calc (d : ℝ)
        ≤ c * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := hdc
      _ ≤ c₂ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n))
            (sq_nonneg _)
      _ ≤ c₂ * (n : ℝ) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_sq
  have hcard_ge : d + 1 ≤ n := by
    have hc_half : c ≤ 1 / 2 := min_le_right _ _
    have hsq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hd_half : (d : ℝ) ≤ (n : ℝ) / 2 := by
      calc (d : ℝ)
          ≤ c * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := hdc
        _ ≤ (1 / 2) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_half (Nat.cast_nonneg n))
              (sq_nonneg _)
        _ ≤ (1 / 2) * (n : ℝ) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hsq1
        _ = (n : ℝ) / 2 := by ring
    have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hd1_r : (d : ℝ) + 1 ≤ (n : ℝ) := by linarith
    exact_mod_cast hd1_r
  by_cases hG : IsBetaCloseBipartite G β
  · exact isRigidGraph_of_admitsStrongRigidPartition hcard_ge (hclose G hn₁ hd1 hdc₁ hmin hG)
  · exact hfar G hn₂ hd1 hdc₂ hmin (not_isBetaCloseBipartite_iff.mp hG)

end LargeDimMainTheorem

/-! ### 2. Necessary edge bound, Figure 1 (`\label{fig:conj}`), and `graphRigidity` -/

section FigureOneAndGraphRigidity

/-- Necessary edge-count condition (`dirac.tex:493`): every $d$-rigid graph $G$ on $|V| \ge d$
vertices satisfies $d |V| \le |E(G)| + \binom{d + 1}{2}$, i.e.
$|E(G)| \ge d |V| - \binom{d + 1}{2}$. -/
theorem card_edgeFinset_add_choose_ge_of_isRigidGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : d ≤ Fintype.card V)
    (hrig : G.IsRigidGraph d) :
    d * Fintype.card V ≤ G.edgeFinset.card + (d + 1).choose 2 := by
  have hrk := (G.isRigidGraph_iff_rigidityRank hd).mp hrig
  have hle : G.rigidityRank d ≤ G.edgeFinset.card := by
    refine (G.rigidityRank_le_card_edgeSet d).trans_eq ?_
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe G.edgeFinset]
    exact Fintype.card_congr
      { toFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mpr e.2⟩
        invFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mp e.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  omega

/-- Subtracted form $|E(G)| \ge d |V| - \binom{d + 1}{2}$ of the necessary edge condition for
$d$-rigidity (`dirac.tex:493`). -/
theorem sub_choose_le_card_edgeFinset_of_isRigidGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : d ≤ Fintype.card V)
    (hrig : G.IsRigidGraph d) :
    d * Fintype.card V - (d + 1).choose 2 ≤ G.edgeFinset.card := by
  have h := card_edgeFinset_add_choose_ge_of_isRigidGraph G hd hrig
  omega

/-- Connectivity minimum-degree curve $\delta_{\mathrm{conn}}(n, d) = (n + d)/2 - 1$ (blue dashed
curve in Figure 1, `\label{fig:conj}`). -/
noncomputable def connectivityMinDegBound (n d : ℝ) : ℝ :=
  (n + d) / 2 - 1

theorem connectivityMinDegBound_def (n d : ℝ) :
    connectivityMinDegBound n d = (n + d) / 2 - 1 := by rfl

/-- Edge-count minimum-degree curve $\delta_{\mathrm{edge}}(n, d) = 2d - d(d + 1)/n$ (red solid
curve in Figure 1, `\label{fig:conj}`). -/
noncomputable def edgeCountMinDegBound (n d : ℝ) : ℝ :=
  2 * d - d * (d + 1) / n

theorem edgeCountMinDegBound_def (n d : ℝ) :
    edgeCountMinDegBound n d = 2 * d - d * (d + 1) / n := by rfl

/-- Minimum-degree sufficiency for the necessary edge count (`dirac.tex:493-494`): if $|V| \ge 1$
and $\delta(G) \ge 2d - d(d + 1) / |V|$, then $|E(G)| + \binom{d + 1}{2} \ge d |V|$. -/
theorem card_edgeFinset_ge_of_minDegree_ge_edgeCountBound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hV : 1 ≤ Fintype.card V)
    (hmin : edgeCountMinDegBound (Fintype.card V : ℝ) (d : ℝ) ≤ (G.minDegree : ℝ)) :
    d * Fintype.card V ≤ G.edgeFinset.card + (d + 1).choose 2 := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hV
  have hsum_deg : (n : ℝ) * (G.minDegree : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have h2e : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [← h2e]
    calc (n : ℝ) * (G.minDegree : ℝ)
        = ∑ _v : V, (G.minDegree : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
      _ ≤ ∑ v : V, (G.degree v : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.minDegree_le_degree v)
  have hmul : 2 * (d : ℝ) * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1) ≤ (n : ℝ) * (G.minDegree : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hmin hn_pos.le
    rw [edgeCountMinDegBound_def] at h1
    have h2 : (n : ℝ) * (2 * (d : ℝ) - (d : ℝ) * ((d : ℝ) + 1) / (n : ℝ)) =
        2 * (d : ℝ) * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1) := by
      field_simp [hn_pos.ne']
    linarith
  have hchoose2 : 2 * (((d + 1).choose 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by
    have hnat : 2 * (d + 1).choose 2 = (d + 1) * d := by
      simpa [Nat.add_sub_cancel] using Nat.choose_two_right (d + 1) |>.symm ▸
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (d + 1)).two_dvd
    have hr : (2 : ℝ) * (((d + 1).choose 2 : ℕ) : ℝ) = (((d + 1) * d : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr
    linarith
  have hineq_r : 2 * ((d * n : ℕ) : ℝ) ≤ 2 * ((G.edgeFinset.card + (d + 1).choose 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have hineq_nat : 2 * (d * n) ≤ 2 * (G.edgeFinset.card + (d + 1).choose 2) := by
    exact_mod_cast hineq_r
  omega

/-- Exact algebraic difference between the connectivity and edge-count minimum-degree bounds:
for $n \ne 0$, $\delta_{\mathrm{conn}}(n, d) - \delta_{\mathrm{edge}}(n, d) =
\frac{(n - d)(n - 2 - 2d)}{2n}$. -/
theorem connectivityMinDegBound_sub_edgeCountMinDegBound {n d : ℝ} (hn : n ≠ 0) :
    connectivityMinDegBound n d - edgeCountMinDegBound n d =
      (n - d) * (n - 2 - 2 * d) / (2 * n) := by
  rw [connectivityMinDegBound_def, edgeCountMinDegBound_def]
  field_simp [hn]
  ring

/-- **Figure 1 (`\label{fig:conj}`) curve intersection and regime comparison**: for $0 < n$ and
$d < n$, the curves $\delta_{\mathrm{conn}}(n, d) = (n + d)/2 - 1$ and
$\delta_{\mathrm{edge}}(n, d) = 2d - d(d + 1)/n$ intersect uniquely at $d = (n - 2)/2$ with common
value $(3n - 6)/4$; below $(n - 2)/2$ the connectivity bound dominates, and above $(n - 2)/2$ the
edge-count bound dominates. -/
theorem minDegBounds_eq_iff_and_intersection {n d : ℝ} (hn : 0 < n) (hdn : d < n) :
    (connectivityMinDegBound n d = edgeCountMinDegBound n d ↔ d = (n - 2) / 2) ∧
      (connectivityMinDegBound n ((n - 2) / 2) = (3 * n - 6) / 4 ∧
        edgeCountMinDegBound n ((n - 2) / 2) = (3 * n - 6) / 4) ∧
      (d ≤ (n - 2) / 2 →
        max (connectivityMinDegBound n d) (edgeCountMinDegBound n d) =
          connectivityMinDegBound n d) ∧
      ((n - 2) / 2 ≤ d →
        max (connectivityMinDegBound n d) (edgeCountMinDegBound n d) =
          edgeCountMinDegBound n d) := by
  have hdiff := connectivityMinDegBound_sub_edgeCountMinDegBound (d := d) hn.ne'
  have hnd_pos : 0 < n - d := sub_pos.mpr hdn
  refine ⟨?_, ⟨?_, ?_⟩, fun hle ↦ max_eq_left ?_, fun hge ↦ max_eq_right ?_⟩
  · constructor
    · intro heq
      have h0 : (n - d) * (n - 2 - 2 * d) / (2 * n) = 0 := by linarith
      have hnum : (n - d) * (n - 2 - 2 * d) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (by positivity)
      have hlin : n - 2 - 2 * d = 0 := (mul_eq_zero.mp hnum).resolve_left hnd_pos.ne'
      linarith
    · intro hd_eq
      have h0 : (n - d) * (n - 2 - 2 * d) / (2 * n) = 0 := by
        rw [show n - 2 - 2 * d = 0 by linarith, mul_zero, zero_div]
      linarith
  · rw [connectivityMinDegBound_def]; ring
  · rw [edgeCountMinDegBound_def]; field_simp [hn.ne']; ring
  · have hnn : 0 ≤ (n - d) * (n - 2 - 2 * d) / (2 * n) :=
      div_nonneg (mul_nonneg hnd_pos.le (by linarith)) (by positivity)
    linarith
  · have hnp : (n - d) * (n - 2 - 2 * d) / (2 * n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hnd_pos.le (by linarith)) (by positivity)
    linarith

/-- The **rigidity** of a finite graph $G = (V, E)$ (`dirac.tex:464, 534`, Figure 1): the maximal
dimension $d < |V|$ (under the standing assumption $|V| \ge d + 1$ of `dirac.tex:464`) for which
$G$ is $d$-rigid. -/
noncomputable def graphRigidity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | d < Fintype.card V ∧ G.IsRigidGraph d}

theorem graphRigidity_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphRigidity G = sSup {d : ℕ | d < Fintype.card V ∧ G.IsRigidGraph d} := by rfl

private lemma zero_isRigidGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsRigidGraph 0 := by
  cases nonempty_fintype V
  rw [G.isRigidGraph_iff_rigidityRank (Nat.zero_le _)]
  have hle := G.rigidityRank_add_choose_le_of_le (d := 0) (Nat.zero_le _)
  omega

private lemma bddAbove_rigidDimSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {d : ℕ | d < Fintype.card V ∧ G.IsRigidGraph d} :=
  ⟨Fintype.card V, fun _ hd ↦ hd.1.le⟩

/-- Every $d < |V|$ for which $G$ is $d$-rigid satisfies $d \le \mathrm{graphRigidity}(G)$. -/
theorem le_graphRigidity {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : d < Fintype.card V) (hrig : G.IsRigidGraph d) :
    d ≤ graphRigidity G :=
  le_csSup (bddAbove_rigidDimSet G) ⟨hd, hrig⟩

/-- For $|V| \ge 1$, `graphRigidity G < |V|` and `G` is `(graphRigidity G)`-rigid. -/
theorem isRigidGraph_graphRigidity_and_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : 1 ≤ Fintype.card V) :
    graphRigidity G < Fintype.card V ∧ G.IsRigidGraph (graphRigidity G) :=
  Nat.sSup_mem (s := {d : ℕ | d < Fintype.card V ∧ G.IsRigidGraph d})
    ⟨0, hV, zero_isRigidGraph G⟩ (bddAbove_rigidDimSet G)

/-- On any non-complete graph $G \ne \top$ with $|V| \ge 1$, no dimension $d \ge |V|$ can be
$d$-rigid, so `graphRigidity G` coincides with the unrestricted supremum
`sSup {d : ℕ | G.IsRigidGraph d}`. -/
theorem graphRigidity_eq_sSup_of_ne_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G ≠ ⊤) :
    graphRigidity G = sSup {d : ℕ | G.IsRigidGraph d} := by
  rw [graphRigidity_def]
  congr 1
  ext d
  refine ⟨fun h ↦ h.2, fun hrig ↦ ⟨?_, hrig⟩⟩
  by_contra hge
  push Not at hge
  exact hG ((G.isRigidGraph_iff_eq_top_of_card_le hge).mp hrig)

/-- Top-right corner of Figure 1 (`\label{fig:conj}`): on $|V| \ge 1$ vertices, the complete graph
$\top$ has `graphRigidity ⊤ = |V| - 1`. -/
theorem graphRigidity_top {V : Type*} [Fintype V] (hV : 1 ≤ Fintype.card V) :
    graphRigidity (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
  refine le_antisymm ?_ (le_graphRigidity (by omega) (SimpleGraph.isRigidGraph_top _))
  have hlt := (isRigidGraph_graphRigidity_and_lt (⊤ : SimpleGraph V) hV).1
  omega

/-- Exact rigidity of the balanced overlapping-cliques family $\mathrm{OK}_{m, m, d}$: whenever
$d < m$, `graphRigidity (overlappingCliques m m d) = d`. -/
theorem graphRigidity_overlappingCliques {m d : ℕ} (hdm : d < m) :
    graphRigidity (overlappingCliques m m d) = d := by
  have hcard : Fintype.card (Fin (m + m - d)) = m + m - d := Fintype.card_fin _
  have h1 : 1 ≤ Fintype.card (Fin (m + m - d)) := by omega
  refine le_antisymm ?_
    (le_graphRigidity (by omega) (isRigidGraph_overlappingCliques hdm.le hdm.le))
  obtain ⟨hlt, hrig⟩ := isRigidGraph_graphRigidity_and_lt (overlappingCliques m m d) h1
  have hconn := isVertexConnected_of_isRigidGraph hlt hrig
  by_contra hgt
  push Not at hgt
  have hconn_succ : (overlappingCliques m m d).IsVertexConnected ((d + 1 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.isVertexConnected_iff] at hconn ⊢
    refine ⟨?_, fun s hs ↦ hconn.2 (hs.trans_le (by exact_mod_cast hgt))⟩
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (show d + 1 + 1 ≤ Fintype.card (Fin (m + m - d)) by omega)
  exact not_isVertexConnected_succ_overlappingCliques hdm hconn_succ

end FigureOneAndGraphRigidity

/-! ### 3. Intended-domain non-complete joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- **Intended-domain witness for Theorem 1.2 (`\label{thm:exact}`) and Conjecture 1.1**:
$\mathrm{OK}_{10, 10, 2}$ on $18$ vertices is non-complete ($\ne \top$), satisfies all hypotheses
of `isRigidGraph_of_minDegree_ge_small_dim` at $d = 2$ ($2 \le (\sqrt{8 \cdot 18 - 15} - 1)/4$ and
$\delta = 9 = (18 + 2)/2 - 1$), and has exact `graphRigidity = 2`. -/
theorem witness_small_dim_overlappingCliques :
    overlappingCliques 10 10 2 ≠ ⊤ ∧
      2 ≤ Fintype.card (Fin (10 + 10 - 2)) ∧
      ((2 : ℕ) : ℝ) ≤ (Real.sqrt (8 * (Fintype.card (Fin (10 + 10 - 2)) : ℝ) - 15) - 1) / 4 ∧
      ((Fintype.card (Fin (10 + 10 - 2)) : ℝ) + (2 : ℕ)) / 2 - 1 ≤
        ((overlappingCliques 10 10 2).minDegree : ℝ) ∧
      (overlappingCliques 10 10 2).IsRigidGraph 2 ∧
      graphRigidity (overlappingCliques 10 10 2) = 2 := by
  have hne_top : overlappingCliques 10 10 2 ≠ ⊤ := by
    intro htop
    have hadj : (overlappingCliques 10 10 2).Adj ⟨0, by decide⟩ ⟨10, by decide⟩ := by
      rw [htop]
      exact (SimpleGraph.top_adj _ _).mpr (by decide)
    rw [overlappingCliques_adj] at hadj
    rcases hadj with ⟨-, ⟨_, hlt⟩ | ⟨hge, _⟩⟩
    · simp at hlt
    · simp at hge
  have hcard_nat : 2 ≤ Fintype.card (Fin (10 + 10 - 2)) := by
    rw [Fintype.card_fin]; decide
  have hcard_r : (Fintype.card (Fin (10 + 10 - 2)) : ℝ) = 18 := by
    rw [Fintype.card_fin]; norm_num
  have hsqrt : ((2 : ℕ) : ℝ) ≤
      (Real.sqrt (8 * (Fintype.card (Fin (10 + 10 - 2)) : ℝ) - 15) - 1) / 4 := by
    rw [hcard_r]
    have h81 : (9 : ℝ) ≤ Real.sqrt 129 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
      exact Real.sqrt_le_sqrt (by norm_num)
    norm_num
    linarith
  have hmin_eq : (overlappingCliques 10 10 2).minDegree = 9 :=
    overlappingCliques_minDegree (by decide) (by decide)
  have hmin_le : ((Fintype.card (Fin (10 + 10 - 2)) : ℝ) + (2 : ℕ)) / 2 - 1 ≤
      ((overlappingCliques 10 10 2).minDegree : ℝ) := by
    rw [hcard_r, hmin_eq]; norm_num
  exact ⟨hne_top, hcard_nat, hsqrt, hmin_le,
    isRigidGraph_of_minDegree_ge_small_dim _ hcard_nat hsqrt hmin_le,
    graphRigidity_overlappingCliques (by decide)⟩

/-- Close-to-bipartite witness graph on `Fin (4 * k)`: complete bipartite cross-edges between
`{0, ..., 2k - 1}` and `{2k, ..., 4k - 1}` together with the perfect matching pairing `2r` and
`2r + 1` inside each half, giving every vertex degree `2k + 1 = (4k + 2 * 2) / 2 - 1` (`d = 2`)
while having at most `2k` internal edges. -/
def almostBipartiteWitness (k : ℕ) : SimpleGraph (Fin (4 * k)) where
  Adj i j :=
    i ≠ j ∧
      ((i.val < 2 * k ∧ 2 * k ≤ j.val) ∨
        (2 * k ≤ i.val ∧ j.val < 2 * k) ∨
        i.val / 2 = j.val / 2)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | heq
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr heq.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelAlmostBipartiteWitness (k : ℕ) :
    DecidableRel (almostBipartiteWitness k).Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable (i ≠ j ∧ ((i.val < 2 * k ∧ 2 * k ≤ j.val) ∨
      (2 * k ≤ i.val ∧ j.val < 2 * k) ∨ i.val / 2 = j.val / 2)))

private lemma almostBipartiteWitness_ne_top {k : ℕ} (hk : 2 ≤ k) :
    almostBipartiteWitness k ≠ ⊤ := by
  intro htop
  have hadj : (almostBipartiteWitness k).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    rw [htop]
    exact (SimpleGraph.top_adj _ _).mpr fun h ↦ by
      have := congrArg Fin.val h; simp at this
  rcases hadj with ⟨-, ⟨_, hge⟩ | ⟨hge, _⟩ | hdiv⟩
  · simp at hge; omega
  · simp at hge; omega
  · simp at hdiv

private lemma card_filter_val_lt_two_mul (k : ℕ) :
    (Finset.univ.filter fun j : Fin (4 * k) ↦ j.val < 2 * k).card = 2 * k := by
  conv_rhs => rw [← Finset.card_range (2 * k)]
  refine Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)

private lemma almostBipartiteWitness_minDegree_ge {k : ℕ} (hk : 2 ≤ k) :
    2 * k + 1 ≤ (almostBipartiteWitness k).minDegree := by
  let G := almostBipartiteWitness k
  have _ : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
  refine G.le_minDegree_of_forall_le_degree (2 * k + 1) fun i ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  let partnerVal : ℕ := if i.val % 2 = 0 then i.val + 1 else i.val - 1
  have hp_lt : partnerVal < 4 * k := by
    dsimp [partnerVal]; split_ifs <;> omega
  let p : Fin (4 * k) := ⟨partnerVal, hp_lt⟩
  have hp_ne : p ≠ i := by
    intro h; have hv := congrArg Fin.val h; dsimp [p, partnerVal] at hv; split_ifs at hv <;> omega
  have hp_div : i.val / 2 = p.val / 2 := by
    dsimp [p, partnerVal]; split_ifs <;> omega
  by_cases hi : i.val < 2 * k
  · have hp_same : p.val < 2 * k := by dsimp [p, partnerVal]; split_ifs <;> omega
    let cross : Finset (Fin (4 * k)) := Finset.univ.filter fun j : Fin (4 * k) ↦ 2 * k ≤ j.val
    have hp_not : p ∉ cross := fun hc ↦ by
      have := (Finset.mem_filter.mp hc).2; omega
    have hsub : insert p cross ⊆ G.neighborFinset i := fun j hj ↦ by
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp hj with rfl | hjc
      · exact ⟨hp_ne.symm, Or.inr (Or.inr hp_div)⟩
      · have hjge : 2 * k ≤ j.val := (Finset.mem_filter.mp hjc).2
        exact ⟨fun h ↦ by subst h; omega, Or.inl ⟨hi, hjge⟩⟩
    have hcross_card : cross.card = 2 * k := by
      have hpart : (Finset.univ.filter fun j : Fin (4 * k) ↦ j.val < 2 * k).card +
          cross.card = 4 * k := by
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin (4 * k) ↦ j.val < 2 * k) cross :=
          Finset.disjoint_left.mpr fun j h1 h2 ↦ by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hun : (Finset.univ.filter fun j : Fin (4 * k) ↦ j.val < 2 * k) ∪ cross =
            Finset.univ := by
          ext j
          simp only [cross, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact lt_or_ge j.val (2 * k)
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
      have hleft := card_filter_val_lt_two_mul k
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hp_not, hcross_card] at hcard
    exact hcard
  · have hige : 2 * k ≤ i.val := by omega
    have hp_same : 2 * k ≤ p.val := by dsimp [p, partnerVal]; split_ifs <;> omega
    let cross : Finset (Fin (4 * k)) := Finset.univ.filter fun j : Fin (4 * k) ↦ j.val < 2 * k
    have hp_not : p ∉ cross := fun hc ↦ by
      have := (Finset.mem_filter.mp hc).2; omega
    have hsub : insert p cross ⊆ G.neighborFinset i := fun j hj ↦ by
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp hj with rfl | hjc
      · exact ⟨hp_ne.symm, Or.inr (Or.inr hp_div)⟩
      · have hjlt : j.val < 2 * k := (Finset.mem_filter.mp hjc).2
        exact ⟨fun h ↦ by subst h; omega, Or.inr (Or.inl ⟨hige, hjlt⟩)⟩
    have hcross_card : cross.card = 2 * k := card_filter_val_lt_two_mul k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hp_not, hcross_card] at hcard
    exact hcard

private lemma almostBipartiteWitness_bipartiteDist_le (k : ℕ) :
    (almostBipartiteWitness k).bipartiteDist ≤ 2 * k := by
  let G := almostBipartiteWitness k
  let F : Finset (Sym2 (Fin (4 * k))) :=
    (Finset.univ : Finset (Fin (2 * k))).image fun r ↦
      s((⟨2 * r.val, by omega⟩ : Fin (4 * k)), ⟨2 * r.val + 1, by omega⟩)
  have hF_card : F.card ≤ 2 * k :=
    Finset.card_image_le.trans_eq (by simp)
  have hbip : (G.deleteEdges (F : Set (Sym2 (Fin (4 * k))))).IsBipartite := by
    refine ⟨fun v ↦ if v.val < 2 * k then 0 else 1, fun {i j} hadj ↦ ?_⟩
    rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe] at hadj
    rcases hadj with ⟨⟨hne, hcases⟩, hnotF⟩
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ | hdiv
    · have : ¬ j.val < 2 * k := by omega
      simp [hi, this]
    · have : ¬ i.val < 2 * k := by omega
      simp [this, hj]
    · exfalso; apply hnotF
      have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      let q := i.val / 2
      have hq : q < 2 * k := by dsimp [q]; omega
      refine Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, ?_⟩
      by_cases hlt : i.val < j.val
      · have hi_eq : (⟨2 * q, by omega⟩ : Fin (4 * k)) = i := Fin.ext (by dsimp [q]; omega)
        have hj_eq : (⟨2 * q + 1, by omega⟩ : Fin (4 * k)) = j := Fin.ext (by dsimp [q]; omega)
        dsimp; rw [hi_eq, hj_eq]
      · have hj_eq : (⟨2 * q, by omega⟩ : Fin (4 * k)) = j := Fin.ext (by dsimp [q]; omega)
        have hi_eq : (⟨2 * q + 1, by omega⟩ : Fin (4 * k)) = i := Fin.ext (by dsimp [q]; omega)
        dsimp; rw [hi_eq, hj_eq, Sym2.eq_swap]
  exact ((G.isCloseToBipartite_iff_bipartiteDist_le F.card).mp ⟨F, le_rfl, hbip⟩).trans hF_card

/-- **Intended-domain non-complete witness for Proposition 4.1 (`\label{prop:approx:close}`),
Theorem 1.3 (`\label{thm:approx}`), and Theorem 1.4 (`\label{thm:pseudo}`) at $d = 2$**: for any
constants $\beta > 0$, $c > 0$, and $n_0 \ge 2$, there exists a non-complete graph
$G = \mathrm{almostBipartiteWitness}\,k$ ($G \ne \top$) on $n = 4k \ge n_0$ vertices that jointly
satisfies $2 \le c n / \log^2 n$, $\delta(G) \ge (n + 2 \cdot 2)/2 - 1$, and
`IsBetaCloseBipartite G β` (hence admits a strong $2$-rigid partition, is $2$-rigid, and has
$\psi_s(G) \ge 3$). -/
theorem witness_close_bipartite_and_approx {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (n₀ : ℕ) :
    ∃ (k : ℕ), 2 ≤ k ∧
      almostBipartiteWitness k ≠ ⊤ ∧
      n₀ ≤ Fintype.card (Fin (4 * k)) ∧
      ((2 : ℕ) : ℝ) ≤
        c * (Fintype.card (Fin (4 * k)) : ℝ) /
          (Real.log (Fintype.card (Fin (4 * k)) : ℝ)) ^ 2 ∧
      ((Fintype.card (Fin (4 * k)) : ℝ) + 2 * ((2 : ℕ) : ℝ)) / 2 - 1 ≤
        ((almostBipartiteWitness k).minDegree : ℝ) ∧
      IsBetaCloseBipartite (almostBipartiteWitness k) β := by
  have hgrow : Filter.Tendsto (fun x : ℝ ↦ 2 * (Real.log x) ^ 2 / x)
      Filter.atTop (nhds 0) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have ht : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) Filter.atTop (nhds 0) :=
      Filter.Tendsto.congr'
        ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by
          rw [Real.rpow_one, Real.rpow_ofNat])
        hlo
    simpa [mul_div_assoc] using ht.const_mul (2 : ℝ)
  rcases Filter.eventually_atTop.mp (hgrow.eventually (gt_mem_nhds hc)) with ⟨M, hM⟩
  let k : ℕ := max (max 2 n₀) (max ⌈M⌉₊ (⌈1 / β⌉₊ + 1))
  have hk2 : 2 ≤ k := (le_max_left 2 n₀).trans (le_max_left _ _)
  refine ⟨k, hk2, almostBipartiteWitness_ne_top hk2, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]
    have : n₀ ≤ k := (le_max_right 2 n₀).trans (le_max_left _ _)
    omega
  · rw [Fintype.card_fin]
    have hk_M : M ≤ ((4 * k : ℕ) : ℝ) := by
      have h1 : (⌈M⌉₊ : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
      have h2 := (Nat.le_ceil M).trans h1
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; linarith
    have h4k_pos : (0 : ℝ) < ((4 * k : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log ((4 * k : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 4 * k))
    have hlt : 2 * (Real.log ((4 * k : ℕ) : ℝ)) ^ 2 / ((4 * k : ℕ) : ℝ) < c := hM _ hk_M
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    have hmul := (div_lt_iff₀ h4k_pos).mp hlt
    push_cast at hmul ⊢
    linarith
  · rw [Fintype.card_fin]
    have hdeg_r : ((2 * k + 1 : ℕ) : ℝ) ≤ ((almostBipartiteWitness k).minDegree : ℝ) :=
      Nat.cast_le.mpr (almostBipartiteWitness_minDegree_ge hk2)
    push_cast at hdeg_r ⊢
    linarith
  · rw [isBetaCloseBipartite_iff, Fintype.card_fin]
    have hdist_r : ((almostBipartiteWitness k).bipartiteDist : ℝ) ≤ ((2 * k : ℕ) : ℝ) :=
      Nat.cast_le.mpr (almostBipartiteWitness_bipartiteDist_le k)
    have hk_beta : 1 / β < (k : ℝ) := by
      have h1 : (⌈1 / β⌉₊ + 1 : ℕ) ≤ k := (le_max_right _ _).trans (le_max_right _ _)
      have hc1 := Nat.le_ceil (1 / β)
      have hc2 : ((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h1
      push_cast at hc2
      linarith
    have hmul : ((2 * k : ℕ) : ℝ) < β * ((4 * k : ℕ) : ℝ) ^ 2 := by
      have hp := (div_lt_iff₀ hβ).mp hk_beta
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      push_cast
      nlinarith
    exact hdist_r.trans_lt hmul

/-- **Intended-domain non-complete witness for Proposition 4.2 (`\label{prop:approx:far}`) at
$d = 2$**: for any $c > 0$ and $n_0 \ge 2$, removing a single edge from $K_n$ on sufficiently large
$n \ge n_0$ produces a non-complete graph $G \ne \top$ satisfying $2 \le c n / \log n$,
$\delta(G) \ge (n + 2 \cdot 2)/2 - 1$, and `IsBetaFarBipartite G (1 / 8)`. -/
theorem witness_far_bipartite {c : ℝ} (hc : 0 < c) (n₀ : ℕ) :
    ∃ (n : ℕ) (hn : 8 ≤ n),
      let G := (⊤ : SimpleGraph (Fin n)).deleteEdges
        {s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩)}
      G ≠ ⊤ ∧
        n₀ ≤ Fintype.card (Fin n) ∧
        ((2 : ℕ) : ℝ) ≤ c * (Fintype.card (Fin n) : ℝ) / Real.log (Fintype.card (Fin n) : ℝ) ∧
        ((Fintype.card (Fin n) : ℝ) + 2 * ((2 : ℕ) : ℝ)) / 2 - 1 ≤ (G.minDegree : ℝ) ∧
        IsBetaFarBipartite G (1 / 8) := by
  have hgrow : Filter.Tendsto (fun x : ℝ ↦ 2 * Real.log x / x) Filter.atTop (nhds 0) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have ht : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) :=
      Filter.Tendsto.congr'
        ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by simp [Real.rpow_one])
        hlo
    simpa [mul_div_assoc] using ht.const_mul (2 : ℝ)
  rcases Filter.eventually_atTop.mp (hgrow.eventually (gt_mem_nhds hc)) with ⟨M, hM⟩
  let n : ℕ := max (max 8 n₀) ⌈M⌉₊
  have hn8 : 8 ≤ n := (le_max_left 8 n₀).trans (le_max_left _ _)
  refine ⟨n, hn8, ?_⟩
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  intro G
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro htop
    have hadj : G.Adj u₀ u₁ := by
      rw [htop]
      exact (SimpleGraph.top_adj _ _).mpr fun h ↦ by
        have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
    rw [SimpleGraph.deleteEdges_adj] at hadj
    exact hadj.2 rfl
  · rw [Fintype.card_fin]
    exact (le_max_right 8 n₀).trans (le_max_left _ _)
  · rw [Fintype.card_fin]
    have hn_M : M ≤ (n : ℝ) :=
      (Nat.le_ceil M).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlt := hM (n : ℝ) hn_M
    rw [le_div_iff₀ hlog_pos]
    have hmul := (div_lt_iff₀ hn_pos).mp hlt
    push_cast at hmul ⊢
    linarith
  · rw [Fintype.card_fin]
    have _ : Nonempty (Fin n) := ⟨u₀⟩
    have hmin_ge : n - 2 ≤ G.minDegree := by
      refine G.le_minDegree_of_forall_le_degree (n - 2) fun v ↦ ?_
      rw [← G.card_neighborFinset_eq_degree]
      let other : Fin n := if v = u₀ then u₁ else u₀
      have hsub : (Finset.univ.erase v).erase other ⊆ G.neighborFinset v := fun w hw ↦ by
        rcases Finset.mem_erase.mp hw with ⟨hw_ot, hw_v⟩
        have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hw_v).1
        rw [G.mem_neighborFinset, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj]
        refine ⟨hw_ne_v.symm, fun hmem ↦ ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        rcases hmem with ⟨hv0, hw1⟩ | ⟨hv1, hw0⟩
        · simp only [other, hv0] at hw_ot; exact hw_ot hw1
        · by_cases hv0 : v = u₀
          · have : u₀ = u₁ := hv0.symm.trans hv1
            have hc := congrArg Fin.val this; dsimp [u₀, u₁] at hc; omega
          · simp only [other, hv0] at hw_ot; exact hw_ot hw0
      have hc1 : (Finset.univ.erase v).card = n - 1 := by simp [Finset.card_erase_of_mem]
      have hc2 := Finset.pred_card_le_card_erase (s := Finset.univ.erase v) (a := other)
      have hcard := Finset.card_le_card hsub
      omega
    have hmin_r : ((n - 2 : ℕ) : ℝ) ≤ (G.minDegree : ℝ) := Nat.cast_le.mpr hmin_ge
    have hn8_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
    rw [Nat.cast_sub (by omega)] at hmin_r
    push_cast at hmin_r ⊢
    linarith
  · rw [isBetaFarBipartite_iff_forall_deleteEdges, Fintype.card_fin]
    intro F hbip
    let H := G.deleteEdges (F : Set (Sym2 (Fin n)))
    obtain ⟨f, hf⟩ := hbip
    let A : Finset (Fin n) := Finset.univ.filter fun v ↦ f v = 0
    let B : Finset (Fin n) := Finset.univ.filter fun v ↦ f v ≠ 0
    have hAB_card : A.card + B.card = n := by
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦
        (Finset.mem_filter.mp hvB).2 (Finset.mem_filter.mp hvA).2
      have hunion : A ∪ B = Finset.univ := by
        ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hH_edges : H.edgeFinset.card ≤ A.card * B.card := by
      have hsub : H.edgeFinset ⊆ (A ×ˢ B).image (fun p ↦ s(p.1, p.2)) := fun e he ↦ by
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : H.Adj x y := H.mem_edgeFinset.mp he
          have hne_col : f x ≠ f y := hf hadj
          by_cases hx0 : f x = 0
          · have hy0 : f y ≠ 0 := hx0 ▸ hne_col.symm
            exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩⟩, rfl⟩
          · by_cases hy0 : f y = 0
            · exact Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩, Sym2.eq_swap⟩
            · have hfx1 : f x = 1 := by have := (f x).isLt; omega
              have hfy1 : f y = 1 := by have := (f y).isLt; omega
              exact (hne_col (hfx1.trans hfy1.symm)).elim
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (Finset.card_product A B).le)
    have hAB_mul : 4 * (A.card * B.card) ≤ n * n := by
      have hsq : (A.card + B.card) * (A.card + B.card) = n * n := by rw [hAB_card]
      nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
    have htop_sub : (⊤ : SimpleGraph (Fin n)).edgeFinset ⊆
        insert (s(u₀, u₁)) (F ∪ H.edgeFinset) := fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y :=
          (SimpleGraph.top_adj x y).mp ((⊤ : SimpleGraph (Fin n)).mem_edgeFinset.mp he)
        by_cases he01 : s(x, y) = s(u₀, u₁)
        · exact Finset.mem_insert.mpr (Or.inl he01)
        · by_cases heF : s(x, y) ∈ F
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ heF))
          · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ ?_))
            rw [H.mem_edgeFinset, H.mem_edgeSet, SimpleGraph.deleteEdges_adj,
              SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj]
            exact ⟨⟨hxy, he01⟩, heF⟩
    have h2top : 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) := by
      rw [← (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges]
      have hdeg_top : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by
        simp
      simp [hdeg_top]
    have hcard_top_le :
        (⊤ : SimpleGraph (Fin n)).edgeFinset.card ≤ 1 + F.card + H.edgeFinset.card := by
      have h1 := (Finset.card_le_card htop_sub).trans (Finset.card_insert_le _ _)
      have h2 := Finset.card_union_le F H.edgeFinset
      omega
    have h8F : n * n ≤ 8 * F.card := by
      have hH4 : 4 * H.edgeFinset.card ≤ n * n :=
        (Nat.mul_le_mul_left 4 hH_edges).trans hAB_mul
      have hquad : 3 * (n * n) + 8 ≤ 4 * (n * (n - 1)) := by
        obtain ⟨d₀, hd₀⟩ : ∃ d₀, n = d₀ + 8 := ⟨n - 8, by omega⟩
        rw [hd₀, Nat.add_sub_assoc (by decide : 1 ≤ 8)]
        nlinarith
      omega
    have h8F_r : (n : ℝ) ^ 2 ≤ 8 * (F.card : ℝ) := by
      have hr : ((n * n : ℕ) : ℝ) ≤ ((8 * F.card : ℕ) : ℝ) := Nat.cast_le.mpr h8F
      push_cast at hr
      linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
    linarith

end NonVacuityWitnesses

end Papers.arxiv_2412_14364
