module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2411_02898.ProgenyLimit
public import Papers.arxiv_2411_02898.SupercriticalCluster

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Small-Cluster Covariance Bound and Supercritical Giant-Component Asymptotics (§3.2 Step 5)

Formalizes Step 5 of `MultiGraph.tex` Section 3.2 under standard Lean axioms:

1. **Cluster-exclusion coupling & covariance bound**: `freeGraph`,
   `prob_smallCluster_disjoint_sub_mul_le`, `variance_smallClusterSum_le`, bounding the variance of
   the number of vertices of any type `k` (or arbitrary subset `S`) belonging to components of size
   at most `r = ⌊β * log n⌋₊`.
2. **Supercritical giant-component asymptotics (`supercritical_giant_asymp`)**: when
   `P.IsConnectedCollapsed`, `0 < lam`, and `1 < P.perronRoot * lam`, proves:
   - `∀ k, q k < 1` and `0 < ∑ k, P.a k * (1 - q k)`, where `q` is the Poisson extinction vector;
   - `AsympSimInProb ... largestComponentSize (fun n ↦ (∑ k, P.a k * (1 - q k)) * n)`;
   - `∀ k, AsympSimInProb ... (fun G ↦ largestComponentCardType G k)` on
     `(fun n ↦ P.a k * (1 - q k) * n)`;
   - `∃ β > 0, Whp ... {G | (secondLargestComponentSize G : ℝ) ≤ β * Real.log n}`.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`):
* Section 3.2, Step 5: `prob_smallCluster_disjoint_sub_mul_le`, `variance_smallClusterSum_le`,
  `supercritical_giant_asymp`.

## Formalization Notes

* In `\label{main thm: component}` (ii) and `\label{bollobas thm}` (ii), the paper writes `q_k` for
  the survival fraction `1 - q_k` in the giant component; we prove the sharp formulas with
  `1 - poissonExtinctionProb ... k`.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Cluster-Excluded Graph and Small-Cluster Covariance Bound -/

section SmallClusterCovariance

/-- Subgraph of `G` obtained by deleting all edges incident to vertices in `K`. -/
def freeGraph {V : Type*} (K : Finset V) (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ K ∧ v ∉ K
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional adjacency characterization of `freeGraph`. -/
@[simp] theorem freeGraph_adj {V : Type*} (K : Finset V) (G : SimpleGraph V) (u v : V) :
    (freeGraph K G).Adj u v ↔ G.Adj u v ∧ u ∉ K ∧ v ∉ K := Iff.rfl

theorem freeGraph_le {V : Type*} (K : Finset V) (G : SimpleGraph V) :
    freeGraph K G ≤ G := fun _ _ h ↦ h.1

private lemma walk_freeGraph_notMem {V : Type*} {K : Finset V} {G : SimpleGraph V}
    {a b : V} (w : (freeGraph K G).Walk a b) (ha : a ∉ K) : b ∉ K := by
  induction w with
  | nil => exact ha
  | @cons _ m _ h _ ih => exact ih h.2.2

private lemma freeGraph_eq_of_agree_freePairs {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) {G₁ G₂ : SimpleGraph V}
    (h : ∀ e ∈ freePairs V K, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) :
    freeGraph K G₁ = freeGraph K G₂ := by
  ext u v; simp only [freeGraph_adj]; refine and_congr_left fun huv ↦ ?_
  by_cases heq : u = v
  · subst heq; simp
  · have hmem : s(u, v) ∈ freePairs V K := mem_freePairs_iff.mpr
      ⟨Sym2.mk_isDiag_iff.not.mpr heq, fun w hw hwe ↦
        (Sym2.mem_iff.mp hwe).elim (fun h1 ↦ huv.1 (h1 ▸ hw)) (fun h2 ↦ huv.2 (h2 ▸ hw))⟩
    simpa [SimpleGraph.mem_edgeSet] using h s(u, v) hmem

private lemma exists_boundary_edge_of_componentSize_lt {V : Type*}
    {K : Finset V} {G : SimpleGraph V} {y : V} (hy : y ∉ K)
    (hlt : componentSize (freeGraph K G) y < componentSize G y) :
    ∃ u, (freeGraph K G).Reachable y u ∧ ∃ v ∈ K, G.Adj u v := by
  let suppF := ((freeGraph K G).connectedComponentMk y).supp
  have hsub : suppF ⊆ (G.connectedComponentMk y).supp := fun u hu ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hu ⊢
    exact hu.symm.mono (freeGraph_le K G) |>.symm
  have hex : ∃ z ∈ (G.connectedComponentMk y).supp, z ∉ suppF := by
    by_contra hnone; push Not at hnone
    have heq : ((freeGraph K G).connectedComponentMk y).supp = (G.connectedComponentMk y).supp :=
      Set.Subset.antisymm hsub hnone
    rw [componentSize_def, componentSize_def, heq] at hlt; exact lt_irrefl _ hlt
  obtain ⟨z, hzG, hzF⟩ := hex
  have hyz : G.Reachable y z := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hzG; exact hzG.symm
  obtain ⟨w⟩ := hyz
  have walk_step : ∀ {a b : V} (p : G.Walk a b), (freeGraph K G).Reachable y a →
      ¬ (freeGraph K G).Reachable y b →
      ∃ u, (freeGraph K G).Reachable y u ∧ ∃ v ∈ K, G.Adj u v := by
    intro a b p ha hb; induction p with
    | nil => exact False.elim (hb ha)
    | @cons a m _ ham p' ih =>
      by_cases hm : (freeGraph K G).Reachable y m
      · exact ih hm hb
      · have haK : a ∉ K := by
          obtain ⟨wF⟩ := ha; exact walk_freeGraph_notMem wF hy
        by_cases hmK : m ∈ K
        · exact ⟨a, ha, m, hmK, ham⟩
        · exact False.elim (hm (ha.trans ((freeGraph_adj K G a m).mpr ⟨ham, haK, hmK⟩).reachable))
  exact walk_step w (.refl y) fun hmem ↦ hzF <|
    (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hmem.symm)

private lemma upperExplore_small_diff_freeGraph_le (P : GraphModelParams) {n : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hn : 1 ≤ n) (y : P.Vertex n) {K : Finset (P.Vertex n)}
    (hyK : y ∉ K) {r : ℕ} (hKr : K.card ≤ r) :
    (P.measure (fun m ↦ lam / m) n).real
        {G | componentSize (freeGraph K G) y ≤ r ∧ r < componentSize G y} ≤
      (r : ℝ) ^ 2 * maxC P * (lam / n) := by
  classical
  let μ := P.measure (fun m ↦ lam / m) n
  let proj : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun G ↦
    Finset.univ.filter fun u ↦ (freeGraph K G).Reachable y u
  let cells := (Finset.univ.image proj).filter fun C₀ ↦ Disjoint C₀ K ∧ C₀.card ≤ r
  have hsub : {G : SimpleGraph (P.Vertex n) |
        componentSize (freeGraph K G) y ≤ r ∧ r < componentSize G y} ⊆
      ⋃ C₀ ∈ cells, ({G | ∃ u ∈ C₀, ∃ v ∈ K, G.Adj u v} ∩ {G | proj G = C₀}) := by
    intro G ⟨hcr, hgt⟩
    have hdisj : Disjoint (proj G) K := Finset.disjoint_left.mpr fun u hu huK ↦ by
      obtain ⟨w⟩ := (Finset.mem_filter.mp hu).2
      exact walk_freeGraph_notMem w hyK huK
    have hcard_eq : (proj G).card = componentSize (freeGraph K G) y := by
      rw [componentSize_def, ← Set.ncard_coe_finset]; congr 1; ext u
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, proj]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    have hcard : (proj G).card ≤ r := hcard_eq ▸ hcr
    obtain ⟨u, huR, v, hvK, hadj⟩ := exists_boundary_edge_of_componentSize_lt hyK (hcr.trans_lt hgt)
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      hdisj, hcard⟩) ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huR⟩, v, hvK, hadj⟩, rfl⟩
  have hdisj_cells : (cells : Set (Finset (P.Vertex n))).PairwiseDisjoint
      fun C₀ ↦ {G : SimpleGraph (P.Vertex n) | proj G = C₀} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsum1 : ∑ C₀ ∈ cells, μ.real {G | proj G = C₀} ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj_cells (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    exact measureReal_le_one
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm_le : ∀ C₀ ∈ cells,
      μ.real ({G | ∃ u ∈ C₀, ∃ v ∈ K, G.Adj u v} ∩ {G | proj G = C₀}) ≤
        μ.real {G | proj G = C₀} * ((r : ℝ) ^ 2 * maxC P * (lam / n)) := by
    intro C₀ hC₀
    obtain ⟨_, hdisjC, hcardC⟩ := Finset.mem_filter.mp hC₀
    have hsplit : μ.real ({G | ∃ u ∈ C₀, ∃ v ∈ K, G.Adj u v} ∩ {G | proj G = C₀}) =
        μ.real {G | ∃ u ∈ C₀, ∃ v ∈ K, G.Adj u v} * μ.real {G | proj G = C₀} := by
      have hμeq : μ =
          SimpleGraph.inhomogeneousRandomMeasure (P.Vertex n) (P.edgeProb (lam / n) n) := by
        simp [μ, P.measure_def]
      rw [hμeq]
      refine measureReal_inter_eq_mul_of_disjoint_edges (P.edgeProb (lam / n) n)
        (freePairs (P.Vertex n) K) (freePairs_nonDiag K) ?_ ?_
      · intro G₁ G₂ hext
        refine exists_congr fun u ↦ and_congr_right fun hu ↦
          exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
        have hnot : s(u, v) ∉ freePairs (P.Vertex n) K :=
          fun hm ↦ (mem_freePairs_iff.mp hm).2 v hv (Sym2.mem_mk_right u v)
        simpa only [SimpleGraph.mem_edgeSet] using hext s(u, v) hnot
      · intro G₁ G₂ hext
        have hfg := freeGraph_eq_of_agree_freePairs K hext
        have hp : proj G₁ = proj G₂ := by dsimp only [proj]; simp_rw [hfg]
        simp [hp]
    have hbound : μ.real {G | ∃ u ∈ C₀, ∃ v ∈ K, G.Adj u v} ≤
        (r : ℝ) ^ 2 * maxC P * (lam / n) := by
      have hcov : {G : SimpleGraph (P.Vertex n) | ∃ u ∈ C₀, ∃ v ∈ K, G.Adj u v} ⊆
          ⋃ p ∈ C₀ ×ˢ K, {G : SimpleGraph (P.Vertex n) | s(p.1, p.2) ∈ G.edgeSet} := by
        rintro G ⟨u, hu, v, hv, hadj⟩
        exact Set.mem_biUnion (x := (u, v)) (Finset.mem_product.mpr ⟨hu, hv⟩)
          ((SimpleGraph.mem_edgeSet G).mpr hadj)
      refine (measureReal_mono hcov (measure_ne_top _ _)).trans
        ((measureReal_biUnion_finset_le (C₀ ×ˢ K) _).trans ?_)
      have hpair : ∀ p ∈ C₀ ×ˢ K,
          μ.real {G : SimpleGraph (P.Vertex n) | s(p.1, p.2) ∈ G.edgeSet} ≤
            maxC P * (lam / n) := fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hne : p.1 ≠ p.2 := fun heq ↦ Finset.disjoint_left.mp hdisjC hp1 (heq ▸ hp2)
        have hp_eq : μ.real {G : SimpleGraph (P.Vertex n) | s(p.1, p.2) ∈ G.edgeSet} =
            (P.edgeProb (lam / n) n s(p.1, p.2) : ℝ) := by
          dsimp only [μ]; rw [P.measure_def]; exact P.measure_edge_mem (fun _ ↦ lam / n) n hne
        rw [hp_eq]
        exact (P.edgeProb_coe_le (div_nonneg hlam hnr.le) n p.1 p.2).trans
          (mul_le_mul_of_nonneg_right (le_maxC P _ _) (div_nonneg hlam hnr.le))
      refine (Finset.sum_le_sum hpair).trans ?_
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
      have hC_r : (C₀.card : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hcardC
      have hK_r : (K.card : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hKr
      calc ((C₀.card : ℝ) * (K.card : ℝ)) * (maxC P * (lam / n))
          ≤ ((r : ℝ) * (r : ℝ)) * (maxC P * (lam / n)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hC_r hK_r (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (mul_nonneg (maxC_nonneg P) (div_nonneg hlam hnr.le))
        _ = (r : ℝ) ^ 2 * maxC P * (lam / n) := by ring
    rw [hsplit, mul_comm]
    exact mul_le_mul_of_nonneg_left hbound measureReal_nonneg
  calc μ.real {G | componentSize (freeGraph K G) y ≤ r ∧ r < componentSize G y}
      ≤ μ.real (⋃ C₀ ∈ cells, ({G | ∃ u ∈ C₀, ∃ v ∈ K, G.Adj u v} ∩ {G | proj G = C₀})) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ C₀ ∈ cells, μ.real ({G | ∃ u ∈ C₀, ∃ v ∈ K, G.Adj u v} ∩ {G | proj G = C₀}) :=
        measureReal_biUnion_finset_le cells _
    _ ≤ ∑ C₀ ∈ cells, μ.real {G | proj G = C₀} * ((r : ℝ) ^ 2 * maxC P * (lam / n)) :=
        Finset.sum_le_sum hterm_le
    _ = (∑ C₀ ∈ cells, μ.real {G | proj G = C₀}) * ((r : ℝ) ^ 2 * maxC P * (lam / n)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (r : ℝ) ^ 2 * maxC P * (lam / n) := by
        have hnn : 0 ≤ (r : ℝ) ^ 2 * maxC P * (lam / n) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (maxC_nonneg P)) (div_nonneg hlam hnr.le)
        simpa using mul_le_mul_of_nonneg_right hsum1 hnn

/-- Quantitative small-cluster disjoint-pair covariance upper bound: for `x ≠ y`,
`ℙ(|C_x| ≤ r, |C_y| ≤ r, ¬ G.Reachable x y) - ℙ(|C_x| ≤ r) ℙ(|C_y| ≤ r) ≤ r^2 * maxC * (lam / n)`.
-/
theorem prob_smallCluster_disjoint_sub_mul_le (P : GraphModelParams) {n : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hn : 1 ≤ n) (x y : P.Vertex n) (r : ℕ) :
    let μ := P.measure (fun m ↦ lam / m) n
    μ.real {G | componentSize G x ≤ r ∧ componentSize G y ≤ r ∧ ¬ G.Reachable x y} -
        μ.real {G | componentSize G x ≤ r} * μ.real {G | componentSize G y ≤ r} ≤
      (r : ℝ) ^ 2 * maxC P * (lam / n) := by
  classical
  intro μ
  let traj₁ : SimpleGraph (P.Vertex n) → Fin (r + 1) → UpperState P n :=
    fun G s ↦ upperExplore G {x} s.1
  let K_of : (Fin (r + 1) → UpperState P n) → Finset (P.Vertex n) := fun t ↦ (t (Fin.last r)).R
  let P_cell : (Fin (r + 1) → UpperState P n) → Prop :=
    fun t ↦ (t (Fin.last r)).A = ∅ ∧ y ∉ K_of t
  have hP_iff : ∀ G : SimpleGraph (P.Vertex n),
      P_cell (traj₁ G) ↔ componentSize G x ≤ r ∧ ¬ G.Reachable x y := fun G ↦ by
    have hA_iff : (traj₁ G (Fin.last r)).A = ∅ ↔ componentSize G x ≤ r := by
      change upperActive G {x} r = ∅ ↔ componentSize G x ≤ r
      exact (componentSize_le_iff_upperActive_eq_empty G x r).symm
    refine ⟨fun ⟨hA, hyK⟩ ↦ ?_, fun ⟨hc, hnr⟩ ↦ ?_⟩
    · have hcx := hA_iff.mp hA
      have hst : upperStopTime G {x} ≤ r := (componentSize_le_iff_upperStopTime_le G x r).mp hcx
      have hR : K_of (traj₁ G) = upperRemoved G {x} (upperStopTime G {x}) :=
        congrArg UpperState.R (upperExplore_eq_of_le G {x} hst)
      rw [hR, mem_upperRemoved_stopTime_iff] at hyK
      exact ⟨hcx, fun hreach ↦ hyK ⟨x, Finset.mem_singleton_self x, hreach⟩⟩
    · have hst : upperStopTime G {x} ≤ r := (componentSize_le_iff_upperStopTime_le G x r).mp hc
      have hR : K_of (traj₁ G) = upperRemoved G {x} (upperStopTime G {x}) :=
        congrArg UpperState.R (upperExplore_eq_of_le G {x} hst)
      refine ⟨hA_iff.mpr hc, fun hyK ↦ ?_⟩
      rw [hR, mem_upperRemoved_stopTime_iff] at hyK
      obtain ⟨z, hz, hzx⟩ := hyK
      exact hnr ((Finset.mem_singleton.mp hz) ▸ hzx)
  let cells := (Finset.univ.image traj₁).filter P_cell
  let A_x : Set (SimpleGraph (P.Vertex n)) := {G | componentSize G x ≤ r}
  let A_y : Set (SimpleGraph (P.Vertex n)) := {G | componentSize G y ≤ r}
  have hev_eq : {G : SimpleGraph (P.Vertex n) |
        componentSize G x ≤ r ∧ componentSize G y ≤ r ∧ ¬ G.Reachable x y} =
      ⋃ t₀ ∈ cells, ({G | traj₁ G = t₀} ∩ A_y) := by
    ext G; constructor
    · rintro ⟨hcx, hcy, hnr⟩
      refine Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          (hP_iff G).mpr ⟨hcx, hnr⟩⟩) ⟨rfl, hcy⟩
    · intro hG
      obtain ⟨t₀, ht₀, rfl, hcy⟩ := Set.mem_iUnion₂.mp hG
      obtain ⟨hcx, hnr⟩ := (hP_iff G).mp (Finset.mem_filter.mp ht₀).2
      exact ⟨hcx, hcy, hnr⟩
  have hdisj_cells : (cells : Set (Fin (r + 1) → UpperState P n)).PairwiseDisjoint
      fun t₀ ↦ {G : SimpleGraph (P.Vertex n) | traj₁ G = t₀} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hdisj_inter : (cells : Set (Fin (r + 1) → UpperState P n)).PairwiseDisjoint
      fun t₀ ↦ {G : SimpleGraph (P.Vertex n) | traj₁ G = t₀} ∩ A_y :=
    hdisj_cells.mono fun _ ↦ Set.inter_subset_left
  have hsum_cells_le : ∑ t₀ ∈ cells, μ.real {G | traj₁ G = t₀} ≤ μ.real A_x := by
    rw [← measureReal_biUnion_finset hdisj_cells (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
    obtain ⟨t₀, ht₀, rfl⟩ := Set.mem_iUnion₂.mp hG
    exact ((hP_iff G).mp (Finset.mem_filter.mp ht₀).2).1
  have hterm_le : ∀ t₀ ∈ cells, μ.real ({G | traj₁ G = t₀} ∩ A_y) ≤
      μ.real {G | traj₁ G = t₀} * μ.real A_y +
        μ.real {G | traj₁ G = t₀} * ((r : ℝ) ^ 2 * maxC P * (lam / n)) := by
    intro t₀ ht₀
    obtain ⟨him, hP⟩ := Finset.mem_filter.mp ht₀
    obtain ⟨G₀, -, rfl⟩ := Finset.mem_image.mp him
    let K := K_of (traj₁ G₀)
    let B_K : Set (SimpleGraph (P.Vertex n)) := {G | componentSize (freeGraph K G) y ≤ r}
    have hAB : A_y ⊆ B_K := fun G hG ↦ by
      have hcmp : componentSize (freeGraph K G) y ≤ componentSize G y := by
        rw [componentSize_def, componentSize_def]
        exact Set.ncard_le_ncard (fun z hz ↦ by
          rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hz ⊢
          exact hz.symm.mono (freeGraph_le K G) |>.symm) (Set.toFinite _)
      exact hcmp.trans hG
    have hK_card : K.card ≤ r := by
      change (upperRemoved G₀ {x} r).card ≤ r
      rw [card_upperRemoved]; exact min_le_left _ _
    have hsplit : μ.real ({G | traj₁ G = traj₁ G₀} ∩ B_K) =
        μ.real {G | traj₁ G = traj₁ G₀} * μ.real B_K := by
      have hμeq : μ =
          SimpleGraph.inhomogeneousRandomMeasure (P.Vertex n) (P.edgeProb (lam / n) n) := by
        simp [μ, P.measure_def]
      rw [hμeq]
      refine measureReal_inter_eq_mul_of_disjoint_edges (P.edgeProb (lam / n) n)
        (freePairs (P.Vertex n) K) (freePairs_nonDiag K) ?_ ?_
      · intro G₁ G₂ hext
        have hiff : ∀ H : SimpleGraph (P.Vertex n), traj₁ H = traj₁ G₀ ↔
            ∀ e ∈ revealedPairsAd (upperAdapter {x}) G₀ r, e ∈ H.edgeSet ↔ e ∈ G₀.edgeSet :=
          fun H ↦ by rw [funext_iff]; exact trajPrefixAd_eq_iff (upperAdapter {x}) G₀ H r
        dsimp only [Set.mem_ofPred_eq]
        rw [hiff G₁, hiff G₂]
        refine forall₂_congr fun e he ↦ iff_congr (hext e fun heF ↦ ?_) Iff.rfl
        obtain ⟨u, huR, hue⟩ := exists_mem_removed_of_mem_revealedPairsAd (upperAdapter {x}) G₀ r he
        exact (mem_freePairs_iff.mp heF).2 u huR hue
      · intro G₁ G₂ hext
        have hfg := freeGraph_eq_of_agree_freePairs K hext
        change componentSize (freeGraph K G₁) y ≤ r ↔ componentSize (freeGraph K G₂) y ≤ r
        rw [hfg]
    have hBK_eq : μ.real B_K = μ.real A_y + μ.real (B_K \ A_y) := by
      have hU : B_K = A_y ∪ (B_K \ A_y) := (Set.union_sdiff_cancel hAB).symm
      nth_rw 1 [hU]
      exact measureReal_union disjoint_sdiff_self_right (Set.toFinite _).measurableSet
    have hdiff_sub : B_K \ A_y ⊆
        {G | componentSize (freeGraph K G) y ≤ r ∧ r < componentSize G y} :=
      fun G ⟨h1, h2⟩ ↦ ⟨h1, not_le.mp h2⟩
    have hdiff_le : μ.real (B_K \ A_y) ≤ (r : ℝ) ^ 2 * maxC P * (lam / n) :=
      (measureReal_mono hdiff_sub (measure_ne_top _ _)).trans
        (upperExplore_small_diff_freeGraph_le P hlam hn y hP.2 hK_card)
    have hmono : μ.real ({G | traj₁ G = traj₁ G₀} ∩ A_y) ≤
        μ.real ({G | traj₁ G = traj₁ G₀} ∩ B_K) :=
      measureReal_mono (Set.inter_subset_inter_right _ hAB) (measure_ne_top _ _)
    rw [hsplit, hBK_eq, mul_add] at hmono
    exact hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff_le measureReal_nonneg))
  have hLHS : μ.real {G | componentSize G x ≤ r ∧ componentSize G y ≤ r ∧ ¬ G.Reachable x y} ≤
      (∑ t₀ ∈ cells, μ.real {G | traj₁ G = t₀}) * μ.real A_y +
        (∑ t₀ ∈ cells, μ.real {G | traj₁ G = t₀}) * ((r : ℝ) ^ 2 * maxC P * (lam / n)) := by
    rw [hev_eq, measureReal_biUnion_finset hdisj_inter (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hsum1 : ∑ t₀ ∈ cells, μ.real {G | traj₁ G = t₀} ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj_cells (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    exact measureReal_le_one
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have herr_nn : 0 ≤ (r : ℝ) ^ 2 * maxC P * (lam / n) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (maxC_nonneg P)) (div_nonneg hlam hnr.le)
  have h1 : (∑ t₀ ∈ cells, μ.real {G | traj₁ G = t₀}) * μ.real A_y ≤ μ.real A_x * μ.real A_y :=
    mul_le_mul_of_nonneg_right hsum_cells_le measureReal_nonneg
  have h2 : (∑ t₀ ∈ cells, μ.real {G | traj₁ G = t₀}) * ((r : ℝ) ^ 2 * maxC P * (lam / n)) ≤
      (r : ℝ) ^ 2 * maxC P * (lam / n) := by
    simpa using mul_le_mul_of_nonneg_right hsum1 herr_nn
  linarith

/-- Variance upper bound on the number of vertices in `S : Finset (P.Vertex n)` with
`componentSize G x ≤ r`. -/
theorem variance_smallClusterSum_le (P : GraphModelParams) {n : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hn : 1 ≤ n) (S : Finset (P.Vertex n)) (r : ℕ) :
    let μ := P.measure (fun m ↦ lam / m) n
    let A : P.Vertex n → Set (SimpleGraph (P.Vertex n)) := fun x ↦ {G | componentSize G x ≤ r}
    Var[fun G ↦ ∑ x ∈ S, (A x).indicator (1 : SimpleGraph (P.Vertex n) → ℝ) G; μ] ≤
      ((r : ℝ) + 1) * (S.card : ℝ) +
        (S.card : ℝ) ^ 2 * (r : ℝ) ^ 2 * maxC P * (lam / n) := by
  classical
  intro μ A
  have hmeas : ∀ x ∈ S, MeasurableSet (A x) := fun x _ ↦ (Set.toFinite _).measurableSet
  have hvar := ProbabilityTheory.variance_sum_indicator_one_le (P := μ) S hmeas
  have hmean_le : ∑ x ∈ S, μ.real (A x) ≤ (S.card : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ measureReal_le_one (μ := μ)).trans_eq (by simp)
  let D : P.Vertex n → P.Vertex n → Set (SimpleGraph (P.Vertex n)) :=
    fun x y ↦ {G | componentSize G x ≤ r ∧ componentSize G y ≤ r ∧ ¬ G.Reachable x y}
  let R : P.Vertex n → P.Vertex n → Set (SimpleGraph (P.Vertex n)) :=
    fun x y ↦ {G | componentSize G x ≤ r ∧ G.Reachable x y}
  have hcov : ∀ x y : P.Vertex n, μ.real (A x ∩ A y) - μ.real (A x) * μ.real (A y) ≤
      μ.real (R x y) + (r : ℝ) ^ 2 * maxC P * (lam / n) := fun x y ↦ by
    have hsub : A x ∩ A y ⊆ R x y ∪ D x y := fun G ⟨hx, hy⟩ ↦
      (em (G.Reachable x y)).elim (fun hr ↦ Or.inl ⟨hx, hr⟩) fun hnr ↦ Or.inr ⟨hx, hy, hnr⟩
    have hsplit := (measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_union_le (R x y) (D x y))
    have hdisj := prob_smallCluster_disjoint_sub_mul_le P hlam hn x y r
    dsimp only [μ, A, D, R] at *; linarith
  have hR_sum : ∑ x ∈ S, ∑ y ∈ S with y ≠ x, μ.real (R x y) ≤ (r : ℝ) * (S.card : ℝ) := by
    have hrow : ∀ x ∈ S, ∑ y ∈ S with y ≠ x, μ.real (R x y) ≤ (r : ℝ) := fun x _ ↦ by
      have hint_eq : ∑ y ∈ S with y ≠ x, μ.real (R x y) =
          ∫ G, (∑ y ∈ S with y ≠ x, (R x y).indicator (fun _ ↦ (1 : ℝ)) G) ∂μ := by
        rw [integral_finsetSum _ fun _ _ ↦ (integrable_const (1 : ℝ)).indicator
          (Set.toFinite _).measurableSet]
        exact Finset.sum_congr rfl fun y _ ↦
          (integral_indicator_one (μ := μ) (Set.toFinite (R x y)).measurableSet).symm
      have hpw : ∀ G : SimpleGraph (P.Vertex n),
          (∑ y ∈ S with y ≠ x, (R x y).indicator (fun _ ↦ (1 : ℝ)) G) ≤
            (r : ℝ) := fun G ↦ by
        by_cases hcx : componentSize G x ≤ r
        · have hflt : (S.filter fun y ↦ y ≠ x ∧ G.Reachable x y).card ≤ r := by
            have hsub : ((S.filter fun y ↦ y ≠ x ∧ G.Reachable x y : Finset (P.Vertex n)) :
                Set (P.Vertex n)) ⊆ (G.connectedComponentMk x).supp := fun y hy ↦ by
              rw [Finset.mem_coe, Finset.mem_filter] at hy
              rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
              exact hy.2.2.symm
            calc (S.filter fun y ↦ y ≠ x ∧ G.Reachable x y).card
                = ((S.filter fun y ↦ y ≠ x ∧ G.Reachable x y : Finset (P.Vertex n)) :
                    Set (P.Vertex n)).ncard := (Set.ncard_coe_finset _).symm
              _ ≤ (G.connectedComponentMk x).supp.ncard :=
                  Set.ncard_le_ncard hsub (Set.toFinite _)
              _ = componentSize G x := (componentSize_def G x).symm
              _ ≤ r := hcx
          have hsum_eq : (∑ y ∈ S with y ≠ x,
                (R x y).indicator (fun _ ↦ (1 : ℝ)) G) =
              ((S.filter fun y ↦ y ≠ x ∧ G.Reachable x y).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun y _ ↦ by
              by_cases hne : y ≠ x <;> by_cases hr : G.Reachable x y <;>
                simp [R, hcx, hne, hr]
          rw [hsum_eq]; exact Nat.cast_le.mpr hflt
        · rw [Finset.sum_eq_zero fun y _ ↦ by simp [R, hcx]]
          exact Nat.cast_nonneg r
      rw [hint_eq]
      exact (integral_mono (Integrable.of_finite) (integrable_const (r : ℝ)) hpw).trans_eq
        (by simp)
    exact (Finset.sum_le_sum hrow).trans_eq (by simp [nsmul_eq_mul, mul_comm])
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have herr_nn : 0 ≤ (r : ℝ) ^ 2 * maxC P * (lam / n) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (maxC_nonneg P)) (div_nonneg hlam hnr.le)
  have hoff_le : (∑ x ∈ S, ∑ y ∈ S with y ≠ x, (μ.real (A x ∩ A y) - μ.real (A x) * μ.real (A y))) ≤
      (r : ℝ) * (S.card : ℝ) + (S.card : ℝ) ^ 2 * (r : ℝ) ^ 2 * maxC P * (lam / n) := by
    calc (∑ x ∈ S, ∑ y ∈ S with y ≠ x, (μ.real (A x ∩ A y) - μ.real (A x) * μ.real (A y)))
        ≤ ∑ x ∈ S, ∑ y ∈ S with y ≠ x, (μ.real (R x y) + (r : ℝ) ^ 2 * maxC P * (lam / n)) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hcov x y
      _ = (∑ x ∈ S, ∑ y ∈ S with y ≠ x, μ.real (R x y)) +
            ∑ x ∈ S, ∑ _y ∈ S with _y ≠ x, ((r : ℝ) ^ 2 * maxC P * (lam / n)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ (r : ℝ) * (S.card : ℝ) + (S.card : ℝ) ^ 2 * (r : ℝ) ^ 2 * maxC P * (lam / n) := by
          refine add_le_add hR_sum ?_
          have hcnt : ∑ x ∈ S, ∑ _y ∈ S with _y ≠ x, ((r : ℝ) ^ 2 * maxC P * (lam / n)) ≤
              ∑ _x ∈ S, ∑ _y ∈ S, ((r : ℝ) ^ 2 * maxC P * (lam / n)) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ ↦ herr_nn
          refine hcnt.trans_eq ?_
          simp [nsmul_eq_mul]; ring
  have hvar' : Var[fun G ↦ ∑ x ∈ S, (A x).indicator (1 : SimpleGraph (P.Vertex n) → ℝ) G; μ] ≤
      ∑ x ∈ S, μ.real (A x) +
        ∑ x ∈ S, ∑ y ∈ S with y ≠ x, (μ.real (A x ∩ A y) - μ.real (A x) * μ.real (A y)) := by
    refine hvar.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext y; simp
  exact hvar'.trans ((add_le_add hmean_le hoff_le).trans_eq (by ring))

end SmallClusterCovariance

/-! ### 2. Supercritical Giant-Component Asymptotics (§3.2 Step 5) -/

section SupercriticalGiantAsymp

/-- Number of type-`k` vertices in `G` whose connected component has size at most `β * log n`. -/
@[expose] noncomputable def smallClusterCountType (P : GraphModelParams) (β : ℝ) (k : Fin P.m)
    (n : ℕ) (G : SimpleGraph (P.Vertex n)) : ℕ :=
  (@Finset.filter _ (fun x ↦ (componentSize G x : ℝ) ≤ β * Real.log n)
    (Classical.decPred _) (P.typeSet n k)).card

theorem smallClusterCountType_def (P : GraphModelParams) (β : ℝ) (k : Fin P.m) (n : ℕ)
    (G : SimpleGraph (P.Vertex n)) :
    smallClusterCountType P β k n G =
      (@Finset.filter _ (fun x ↦ (componentSize G x : ℝ) ≤ β * Real.log n)
        (Classical.decPred _) (P.typeSet n k)).card := rfl

private lemma smallClusterCountType_eq_sum_indicator (P : GraphModelParams) (β : ℝ) (k : Fin P.m)
    (n : ℕ) (G : SimpleGraph (P.Vertex n)) :
    (smallClusterCountType P β k n G : ℝ) =
      ∑ x ∈ P.typeSet n k, ({G' : SimpleGraph (P.Vertex n) |
        (componentSize G' x : ℝ) ≤ β * Real.log n}).indicator (fun _ ↦ (1 : ℝ)) G := by
  classical
  rw [smallClusterCountType_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases h : (componentSize G x : ℝ) ≤ β * Real.log n <;> simp [h]

private lemma smallClusterCountType_le_typeCard (P : GraphModelParams) (β : ℝ) (k : Fin P.m)
    (n : ℕ) (G : SimpleGraph (P.Vertex n)) :
    smallClusterCountType P β k n G ≤ P.typeCard n k := by
  rw [smallClusterCountType_def, ← P.card_typeSet n k]
  exact @Finset.card_filter_le _ _ _ (Classical.decPred _)

private lemma tendstoInProb_smallClusterCountType_div_nat (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (k : Fin P.m) :
    TendstoInProb (P.measure fun m ↦ lam / m)
      (fun n G ↦ (smallClusterCountType P β k n G : ℝ) / n)
      (P.a k * poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam k) := by
  let μ : ∀ n, Measure (SimpleGraph (P.Vertex n)) := fun n ↦ P.measure (fun m ↦ lam / m) n
  let Z : ∀ n, SimpleGraph (P.Vertex n) → ℝ := fun n G ↦ (smallClusterCountType P β k n G : ℝ)
  let qk : ℝ := poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam k
  have hmean_lim : Tendsto (fun n ↦ (∫ G, Z n G ∂(μ n)) / n) atTop (𝓝 (P.a k * qk)) := by
    have hmean_eq : ∀ n, (∫ G, Z n G ∂(μ n)) / n =
        ((P.typeCard n k : ℝ) / n) * qk +
          ((∑ x ∈ P.typeSet n k, ((μ n).real {G | (componentSize G x : ℝ) ≤ β * Real.log n} -
            qk)) / n) := fun n ↦ by
      have hint : ∫ G, Z n G ∂(μ n) =
          ∑ x ∈ P.typeSet n k, (μ n).real {G | (componentSize G x : ℝ) ≤ β * Real.log n} := by
        simp_rw [Z, smallClusterCountType_eq_sum_indicator]
        rw [integral_finsetSum _ fun _ _ ↦
          (integrable_const (1 : ℝ)).indicator (Set.toFinite _).measurableSet]
        exact Finset.sum_congr rfl fun x _ ↦ integral_indicator_one (Set.toFinite _).measurableSet
      rw [hint, Finset.sum_sub_distrib, Finset.sum_const, P.card_typeSet, nsmul_eq_mul]; ring
    have herr0 : Tendsto (fun n ↦ (∑ x ∈ P.typeSet n k,
        ((μ n).real {G | (componentSize G x : ℝ) ≤ β * Real.log n} - qk)) / n)
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      filter_upwards [step4_small_cluster_prob_tendsto_uniform P hconn hlam hβ
          (δ / (2 * (P.a k + 1))) (by have := P.ha k; positivity),
        (P.tendsto_typeCard_div_nat k).eventually
          (Iio_mem_nhds (lt_add_one (P.a k))),
        eventually_gt_atTop 0] with n hunif hcard hn
      have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnr]
      have hsum_abs : |∑ x ∈ P.typeSet n k,
            ((μ n).real {G | (componentSize G x : ℝ) ≤ β * Real.log n} - qk)| ≤
          (P.typeCard n k : ℝ) * (δ / (2 * (P.a k + 1))) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ by
          have hx := hunif x
          simpa [μ, qk, (P.mem_typeSet_iff n k x).mp (Finset.mem_coe.mpr ‹_›)] using hx.le).trans_eq
          (by rw [Finset.sum_const, P.card_typeSet, nsmul_eq_mul]))
      refine (div_le_div_of_nonneg_right hsum_abs hnr.le).trans_lt ?_
      have hratio : (P.typeCard n k : ℝ) / n < P.a k + 1 := Set.mem_Iio.mp hcard
      calc (P.typeCard n k : ℝ) * (δ / (2 * (P.a k + 1))) / n
          = ((P.typeCard n k : ℝ) / n) * (δ / (2 * (P.a k + 1))) := by ring
        _ ≤ (P.a k + 1) * (δ / (2 * (P.a k + 1))) :=
            mul_le_mul_of_nonneg_right hratio.le (by have := P.ha k; positivity)
        _ = δ / 2 := by have := P.ha k; field_simp
        _ < δ := half_lt_self hδ
    rw [show (fun n ↦ (∫ G, Z n G ∂(μ n)) / n) = fun n ↦ ((P.typeCard n k : ℝ) / n) * qk +
        ((∑ x ∈ P.typeSet n k, ((μ n).real {G | (componentSize G x : ℝ) ≤ β * Real.log n} - qk)) /
          n) from funext hmean_eq]
    simpa using ((P.tendsto_typeCard_div_nat k).mul_const qk).add herr0
  have hvar_lim : Tendsto (fun n ↦ Var[Z n; μ n] / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.rpow_one] using
          (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
            tendsto_natCast_atTop_atTop
      simpa [add_div] using h1.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlog2_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) 2 one_pos).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
    have hbd_lim : Tendsto (fun n : ℕ ↦
        max β 1 * (P.a k + 1) * ((Real.log (n : ℝ) + 1) / (n : ℝ)) +
          (P.a k + 1) ^ 2 * β ^ 2 * maxC P * lam * (Real.log (n : ℝ) ^ 2 / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hlog_div).add (tendsto_const_nhds.mul hlog2_div)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_lim
      (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1,
      (P.tendsto_typeCard_div_nat k).eventually (Iic_mem_nhds (lt_add_one (P.a k)))]
      with n hn hcard
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    let r : ℕ := ⌊β * Real.log n⌋₊
    have hZ_eq : ∀ G, Z n G = ∑ x ∈ P.typeSet n k, ({G' : SimpleGraph (P.Vertex n) |
          componentSize G' x ≤ r}).indicator (1 : SimpleGraph (P.Vertex n) → ℝ) G := fun G ↦ by
      dsimp only [Z]; rw [smallClusterCountType_eq_sum_indicator]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hev : (componentSize G x : ℝ) ≤ β * Real.log n ↔ componentSize G x ≤ r :=
        (Nat.le_floor_iff (mul_nonneg hβ.le hlog0)).symm
      by_cases h : (componentSize G x : ℝ) ≤ β * Real.log n
      · simp [h, hev.mp h]
      · have h' : ¬ componentSize G x ≤ r := fun hc ↦ h (hev.mpr hc)
        simp [h, h']
    have hvar_r := variance_smallClusterSum_le P hlam.le hn (P.typeSet n k) r
    simp_rw [P.card_typeSet] at hvar_r
    rw [show Z n = fun G ↦ ∑ x ∈ P.typeSet n k, ({G' : SimpleGraph (P.Vertex n) |
        componentSize G' x ≤ r}).indicator (1 : SimpleGraph (P.Vertex n) → ℝ) G from funext hZ_eq]
    have hr_le : (r : ℝ) ≤ β * Real.log n := Nat.floor_le (mul_nonneg hβ.le hlog0)
    have hcard_le : (P.typeCard n k : ℝ) ≤ (P.a k + 1) * n := by
      have := Set.mem_Iic.mp hcard; exact (div_le_iff₀ hnr).mp this
    have hr1 : (r : ℝ) + 1 ≤ max β 1 * (Real.log n + 1) := by
      have : β * Real.log n + 1 ≤ max β 1 * Real.log n + max β 1 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0) (le_max_right _ _)
      linarith
    have h1 : ((r : ℝ) + 1) * (P.typeCard n k : ℝ) ≤
        max β 1 * (P.a k + 1) * (Real.log n + 1) * n := by
      calc ((r : ℝ) + 1) * (P.typeCard n k : ℝ)
          ≤ (max β 1 * (Real.log n + 1)) * ((P.a k + 1) * n) :=
            mul_le_mul hr1 hcard_le (Nat.cast_nonneg _) (by positivity)
        _ = max β 1 * (P.a k + 1) * (Real.log n + 1) * n := by ring
    have h2 : (P.typeCard n k : ℝ) ^ 2 * (r : ℝ) ^ 2 * maxC P * (lam / n) ≤
        (P.a k + 1) ^ 2 * β ^ 2 * maxC P * lam * Real.log n ^ 2 * n := by
      have hsq1 : (P.typeCard n k : ℝ) ^ 2 ≤ ((P.a k + 1) * n) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
      have hsq2 : (r : ℝ) ^ 2 ≤ (β * Real.log n) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le 2
      have hprod := mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
      calc (P.typeCard n k : ℝ) ^ 2 * (r : ℝ) ^ 2 * maxC P * (lam / n)
          ≤ ((P.a k + 1) * n) ^ 2 * (β * Real.log n) ^ 2 * maxC P * (lam / n) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (maxC_nonneg P))
              (div_nonneg hlam.le hnr.le)
        _ = (P.a k + 1) ^ 2 * β ^ 2 * maxC P * lam * Real.log n ^ 2 * n := by
            field_simp [hnr.ne']
    rw [div_le_iff₀ (sq_pos_of_pos hnr)]
    calc Var[fun G ↦ ∑ x ∈ P.typeSet n k, ({G' : SimpleGraph (P.Vertex n) |
            componentSize G' x ≤ r}).indicator (1 : SimpleGraph (P.Vertex n) → ℝ) G; μ n]
        ≤ ((r : ℝ) + 1) * (P.typeCard n k : ℝ) +
            (P.typeCard n k : ℝ) ^ 2 * (r : ℝ) ^ 2 * maxC P * (lam / n) := hvar_r
      _ ≤ max β 1 * (P.a k + 1) * (Real.log n + 1) * n +
            (P.a k + 1) ^ 2 * β ^ 2 * maxC P * lam * Real.log n ^ 2 * n := add_le_add h1 h2
      _ = _ := by field_simp [hnr.ne']
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hvar_lim.div_const ((ε / 2) ^ 2))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0,
    hmean_lim.eventually (Metric.ball_mem_nhds (P.a k * qk) (half_pos hε))] with n hn hmean
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcheb := meas_ge_le_variance_div_sq
    (MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable :
      AEStronglyMeasurable (Z n) (μ n)) (P.typeCard n k : ℝ)
      (Eventually.of_forall fun G ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (smallClusterCountType_le_typeCard P β k n G)))
    (mul_pos (half_pos hε) hnr)
  have hsub : {G : SimpleGraph (P.Vertex n) | ε ≤ |Z n G / n - P.a k * qk|} ⊆
      {G | ε / 2 * n ≤ |Z n G - ∫ G', Z n G' ∂(μ n)|} := fun G hG ↦ by
    have hmean' : |(∫ G', Z n G' ∂(μ n)) / n - P.a k * qk| < ε / 2 :=
      Real.dist_eq _ _ ▸ hmean
    have h1 : ε ≤ |Z n G / n - P.a k * qk| := hG
    have h2 : ε / 2 ≤ |Z n G / n - (∫ G', Z n G' ∂(μ n)) / n| := by
      have htri := abs_sub_le (Z n G / n) ((∫ G', Z n G' ∂(μ n)) / n) (P.a k * qk)
      linarith
    change ε / 2 * n ≤ |Z n G - ∫ G', Z n G' ∂(μ n)|
    rwa [← le_div_iff₀ hnr, ← abs_of_pos hnr, ← abs_div, sub_div]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
  exact le_of_eq (by field_simp [hnr.ne', hε.ne'])

private lemma largestCardType_add_smallClusterCountType (P : GraphModelParams) {β : ℝ}
    (k₀ k : Fin P.m) {n : ℕ} {G : SimpleGraph (P.Vertex n)}
    (hsec : (secondLargestComponentSize G : ℝ) ≤ β * Real.log n)
    (hlt : smallClusterCountType P β k₀ n G < P.typeCard n k₀) :
    largestComponentCardType G k + smallClusterCountType P β k n G = P.typeCard n k := by
  have : Nonempty (P.Vertex n) := ⟨⟨k₀, ⟨0, Nat.zero_lt_of_lt hlt⟩⟩⟩
  have hex : ∃ x₀ ∈ P.typeSet n k₀, ¬ (componentSize G x₀ : ℝ) ≤ β * Real.log n := by
    by_contra hnone; push Not at hnone
    have hfull : (@Finset.filter _ (fun x ↦ (componentSize G x : ℝ) ≤ β * Real.log n)
        (Classical.decPred _) (P.typeSet n k₀)).card = P.typeCard n k₀ := by
      have heq : @Finset.filter _ (fun x ↦ (componentSize G x : ℝ) ≤ β * Real.log n)
          (Classical.decPred _) (P.typeSet n k₀) = P.typeSet n k₀ :=
        Finset.ext fun x ↦ by
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact hnone x
      rw [heq, P.card_typeSet]
    exact hlt.ne hfull
  obtain ⟨x₀, _, hx₀⟩ := hex
  have hL_gt : β * Real.log n < (largestComponentSize G : ℝ) :=
    (not_le.mp hx₀).trans_le (Nat.cast_le.mpr (componentSize_le_largestComponentSize G x₀))
  have hmem_iff : ∀ x : P.Vertex n,
      x ∈ largestComponentSet G ↔ ¬ (componentSize G x : ℝ) ≤ β * Real.log n := fun x ↦ by
    rw [not_le, largestComponentSet_eq_supp]
    constructor
    · intro hx
      have hsz : componentSize G x = largestComponentSize G := by
        rw [componentSize_def, (ConnectedComponent.mem_supp_iff _ _).mp hx]
        exact largestComponent_spec G
      exact hsz ▸ hL_gt
    · intro hx
      have hcomp : G.connectedComponentMk x = largestComponent G :=
        eq_largestComponent_of_secondLargest_lt_ncard (Nat.cast_lt.mp (by
          rw [← componentSize_def]; exact hsec.trans_lt hx))
      rw [← hcomp]; exact ConnectedComponent.connectedComponentMk_mem
  have hL_fin := Set.toFinite (largestComponentSet G ∩ (P.typeSet n k : Set (P.Vertex n)))
  let L := hL_fin.toFinset
  let S := @Finset.filter _ (fun x ↦ (componentSize G x : ℝ) ≤ β * Real.log n)
    (Classical.decPred _) (P.typeSet n k)
  have hL_card : largestComponentCardType G k = L.card := by
    rw [largestComponentCardType_def, ← Set.ncard_coe_finset]; simp [L]
  have hdisj : Disjoint L S := Finset.disjoint_left.mpr fun x hxL hxS ↦
    (hmem_iff x).mp (hL_fin.mem_toFinset.mp hxL).1 (Finset.mem_filter.mp hxS).2
  have hunion : L ∪ S = P.typeSet n k := by
    ext x; simp only [Finset.mem_union, hL_fin.mem_toFinset, Set.mem_inter_iff,
      Finset.mem_coe, Finset.mem_filter, L, S]
    exact ⟨fun h ↦ h.elim (·.2) (·.1), fun hx ↦ (em ((componentSize G x : ℝ) ≤ β * Real.log n)).elim
      (fun hle ↦ Or.inr ⟨hx, hle⟩) fun hgt ↦ Or.inl ⟨(hmem_iff x).mpr hgt, hx⟩⟩
  rw [hL_card, smallClusterCountType_def, ← Finset.card_union_of_disjoint hdisj, hunion,
    P.card_typeSet]

private lemma whp_smallClusterCountType_lt_typeCard (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam β : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam)
    (hβ : 0 < β) (k₀ : Fin P.m) :
    Whp (P.measure fun m ↦ lam / m) fun n ↦
      {G | smallClusterCountType P β k₀ n G < P.typeCard n k₀} := by
  let μ := P.measure fun m ↦ lam / m
  let q := poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam
  have hq_lt := poissonExtinctionProb_lt_one_of_isConnectedCollapsed P hconn hlam hsup k₀
  let δ : ℝ := P.a k₀ * (1 - q k₀) / 3
  have hδ : 0 < δ := mul_pos (mul_pos (P.ha k₀) (sub_pos.mpr hq_lt)) (by positivity)
  have hZ := tendstoInProb_smallClusterCountType_div_nat P hconn hlam hβ k₀
  refine (((tendstoInProb_iff_whp μ _ (fun _ ↦ Measurable.of_discrete.div_const _)
      (P.a k₀ * q k₀)).mp hZ δ hδ).mono ?_)
  filter_upwards [eventually_gt_atTop 0, (P.tendsto_typeCard_div_nat k₀).eventually
      (Ioi_mem_nhds (by linarith [P.ha k₀] : P.a k₀ - δ < P.a k₀))]
    with n hn hcard G hG
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := (abs_lt.mp (show |(smallClusterCountType P β k₀ n G : ℝ) / n - P.a k₀ * q k₀| < δ from
    hG)).2
  have h2 : P.a k₀ - δ < (P.typeCard n k₀ : ℝ) / n := Set.mem_Ioi.mp hcard
  have hgap : P.a k₀ * q k₀ + δ ≤ P.a k₀ - δ := by
    have heq : P.a k₀ - δ - (P.a k₀ * q k₀ + δ) = δ := by dsimp only [δ]; ring
    linarith [heq, hδ]
  have hltR : (smallClusterCountType P β k₀ n G : ℝ) / n < (P.typeCard n k₀ : ℝ) / n := by
    linarith [h1, h2, hgap]
  exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hnr).mp hltR)

private lemma tendstoInProb_largestComponentCardType (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam β : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam)
    (hβ : 0 < β)
    (hsec_whp : Whp (P.measure fun m ↦ lam / m) fun n ↦
      {G : SimpleGraph (P.Vertex n) | (secondLargestComponentSize G : ℝ) ≤ β * Real.log n})
    (k : Fin P.m) :
    TendstoInProb (P.measure fun m ↦ lam / m)
      (fun n G ↦ (largestComponentCardType G k : ℝ) / n)
      (P.a k * (1 - poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam k)) := by
  let μ := P.measure fun m ↦ lam / m
  let qk := poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam k
  let k₀ : Fin P.m := ⟨0, P.hm⟩
  let E_good : ∀ n, Set (SimpleGraph (P.Vertex n)) := fun n ↦
    {G | (secondLargestComponentSize G : ℝ) ≤ β * Real.log n} ∩
      {G | smallClusterCountType P β k₀ n G < P.typeCard n k₀}
  have hgood_whp : Whp (P.measure fun m ↦ lam / m) E_good :=
    Whp.and (fun _ ↦ (Set.toFinite _).measurableSet)
      (fun _ ↦ (Set.toFinite _).measurableSet) hsec_whp
      (whp_smallClusterCountType_lt_typeCard P hconn hlam hsup hβ k₀)
  have hZ_tend := tendstoInProb_smallClusterCountType_div_nat P hconn hlam hβ k
  have hdiff_tend := tendstoInProb_sub (tendstoInProb_const μ (P.a k)) hZ_tend
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using
      ((whp_iff_compl_tendsto_zero μ E_good fun _ ↦ (Set.toFinite _).measurableSet).mp
        hgood_whp).add (hdiff_tend (ε / 2) (half_pos hε)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, (P.tendsto_typeCard_div_nat k).eventually
    (Metric.ball_mem_nhds (P.a k) (half_pos hε))] with n hn hcard
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard_abs : |(P.typeCard n k : ℝ) / n - P.a k| < ε / 2 := Real.dist_eq _ _ ▸ hcard
  let E_Z : Set (SimpleGraph (P.Vertex n)) :=
    {G | ε / 2 ≤ |(P.a k - (smallClusterCountType P β k n G : ℝ) / n) - (P.a k - P.a k * qk)|}
  have hsub : {G : SimpleGraph (P.Vertex n) |
        ε ≤ |(largestComponentCardType G k : ℝ) / n - P.a k * (1 - qk)|} ⊆
      (E_good n)ᶜ ∪ E_Z := fun G hG ↦ by
    by_cases hg : G ∈ E_good n; swap; · exact Or.inl hg
    refine Or.inr ?_; change ε / 2 ≤ _
    have heqN := largestCardType_add_smallClusterCountType P k₀ k hg.1 hg.2
    have heqR : (largestComponentCardType G k : ℝ) / n =
        (P.typeCard n k : ℝ) / n - (smallClusterCountType P β k n G : ℝ) / n := by
      have : (largestComponentCardType G k : ℝ) + (smallClusterCountType P β k n G : ℝ) =
          (P.typeCard n k : ℝ) := by exact_mod_cast heqN
      field_simp [hnr.ne']; linarith
    have hG' : ε ≤ |(largestComponentCardType G k : ℝ) / n - P.a k * (1 - qk)| := hG
    rw [heqR] at hG'
    have htri : |(P.typeCard n k : ℝ) / n - (smallClusterCountType P β k n G : ℝ) / n -
          P.a k * (1 - qk)| ≤
        |(P.typeCard n k : ℝ) / n - P.a k| +
          |(P.a k - (smallClusterCountType P β k n G : ℝ) / n) - (P.a k - P.a k * qk)| := by
      calc |(P.typeCard n k : ℝ) / n - (smallClusterCountType P β k n G : ℝ) / n -
            P.a k * (1 - qk)|
          = |((P.typeCard n k : ℝ) / n - P.a k) +
              ((P.a k - (smallClusterCountType P β k n G : ℝ) / n) - (P.a k - P.a k * qk))| :=
            by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_union_le (E_good n)ᶜ E_Z)

private lemma asympSimInProb_of_tendstoInProb_div_nat {V : ℕ → Type*}
    {μ : ∀ n, Measure (SimpleGraph (V n))} {f : ∀ n, SimpleGraph (V n) → ℝ}
    {c : ℝ} (hc : 0 < c) (htend : TendstoInProb μ (fun n G ↦ f n G / n) c) :
    AsympSimInProb μ f (fun n ↦ c * n) := fun ε hε ↦ by
  refine (htend (ε * c) (mul_pos hε hc)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine congrArg ((μ n).real ·) ?_
  ext G; simp only [Set.mem_ofPred_eq]
  rw [show f n G / (c * n) - 1 = (f n G / n - c) / c by field_simp [hc.ne', hnr],
    abs_div, abs_of_pos hc, le_div_iff₀ hc]

/-- **Step 5 of `MultiGraph.tex` Section 3.2**: in the supercritical regime
`P.IsConnectedCollapsed`, `0 < lam`, and `1 < P.perronRoot * lam`:
- `q k < 1` for every vertex type `k`, and `0 < ∑ k, P.a k * (1 - q k)`;
- `largestComponentSize G ~ (∑ k, P.a k * (1 - q k)) * n` in probability;
- for every `k`, `largestComponentCardType G k ~ P.a k * (1 - q k) * n` in probability;
- there exists `β > 0` such that `secondLargestComponentSize G ≤ β * Real.log n` w.h.p. -/
theorem supercritical_giant_asymp (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam) :
    let q := poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam
    (∀ k : Fin P.m, q k < 1) ∧
      0 < (∑ k : Fin P.m, P.a k * (1 - q k)) ∧
      AsympSimInProb (P.measure fun m ↦ lam / m)
        (fun _ G ↦ (largestComponentSize G : ℝ))
        (fun n ↦ (∑ k : Fin P.m, P.a k * (1 - q k)) * n) ∧
      (∀ k : Fin P.m, AsympSimInProb (P.measure fun m ↦ lam / m)
        (fun _ G ↦ (largestComponentCardType G k : ℝ))
        (fun n ↦ P.a k * (1 - q k) * n)) ∧
      ∃ β > 0, Whp (P.measure fun m ↦ lam / m) fun n ↦
        {G : SimpleGraph (P.Vertex n) | (secondLargestComponentSize G : ℝ) ≤ β * Real.log n} := by
  intro q
  have hq_lt : ∀ k : Fin P.m, q k < 1 := fun k ↦
    poissonExtinctionProb_lt_one_of_isConnectedCollapsed P hconn hlam hsup k
  have hS_pos : 0 < ∑ k : Fin P.m, P.a k * (1 - q k) :=
    Finset.sum_pos (fun k _ ↦ mul_pos (P.ha k) (sub_pos.mpr (hq_lt k))) P.univ_nonempty
  obtain ⟨β, hβ, hsec_whp⟩ := step3_secondLargestComponentSize_le P hconn hlam hsup
  let μ : ∀ n, Measure (SimpleGraph (P.Vertex n)) := fun n ↦ P.measure (fun m ↦ lam / m) n
  have hL_tend : ∀ k : Fin P.m, TendstoInProb μ
      (fun n G ↦ (largestComponentCardType G k : ℝ) / n) (P.a k * (1 - q k)) := fun k ↦
    tendstoInProb_largestComponentCardType P hconn hlam hsup hβ hsec_whp k
  have hL_asymp : ∀ k : Fin P.m, AsympSimInProb μ (fun _ G ↦ (largestComponentCardType G k : ℝ))
      (fun n ↦ P.a k * (1 - q k) * n) := fun k ↦
    asympSimInProb_of_tendstoInProb_div_nat
      (mul_pos (P.ha k) (sub_pos.mpr (hq_lt k))) (hL_tend k)
  have hTot_tend : TendstoInProb μ (fun n G ↦ (largestComponentSize G : ℝ) / n)
      (∑ k : Fin P.m, P.a k * (1 - q k)) := by
    have hsum_tend : ∀ s : Finset (Fin P.m), TendstoInProb μ
        (fun n G ↦ ∑ k ∈ s, (largestComponentCardType G k : ℝ) / n)
        (∑ k ∈ s, P.a k * (1 - q k)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using tendstoInProb_const μ 0
      | insert a s ha ih =>
        simpa [Finset.sum_insert ha] using tendstoInProb_add (hL_tend a) ih
    have heq : (fun (n : ℕ) (G : SimpleGraph (P.Vertex n)) ↦ (largestComponentSize G : ℝ) / n) =
        fun (n : ℕ) (G : SimpleGraph (P.Vertex n)) ↦
          ∑ k ∈ Finset.univ, (largestComponentCardType G k : ℝ) / (n : ℝ) := by
      ext n G; rw [← Finset.sum_div, ← Nat.cast_sum, sum_largestComponentCardType]
    rw [heq]; exact hsum_tend Finset.univ
  have hTot_asymp : AsympSimInProb μ (fun _ G ↦ (largestComponentSize G : ℝ))
      (fun n ↦ (∑ k : Fin P.m, P.a k * (1 - q k)) * n) :=
    asympSimInProb_of_tendstoInProb_div_nat hS_pos hTot_tend
  exact ⟨hq_lt, hS_pos, hTot_asymp, hL_asymp, β, hβ, hsec_whp⟩

end SupercriticalGiantAsymp

/-! ### 3. Non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness for `supercritical_giant_asymp` on `sampleTwoTypeParams` at
`lam = 2 / sampleTwoTypeParams.perronRoot`. -/
theorem witness_supercritical_giant_asymp_sampleTwoTypeParams :
    let lam := 2 / sampleTwoTypeParams.perronRoot
    let q := poissonExtinctionProb sampleTwoTypeParams.lambdaMatrix
      sampleTwoTypeParams.lambdaMatrix_nonneg lam
    (∀ k : Fin sampleTwoTypeParams.m, q k < 1) ∧
      0 < (∑ k : Fin sampleTwoTypeParams.m, sampleTwoTypeParams.a k * (1 - q k)) ∧
      AsympSimInProb (sampleTwoTypeParams.measure fun m ↦ lam / m)
        (fun _ G ↦ (largestComponentSize G : ℝ))
        (fun n ↦ (∑ k : Fin sampleTwoTypeParams.m, sampleTwoTypeParams.a k * (1 - q k)) * n) := by
  have hpos := perronRoot_pos_sampleTwoTypeParams
  have hsup : 1 < sampleTwoTypeParams.perronRoot * (2 / sampleTwoTypeParams.perronRoot) := by
    rw [mul_div_cancel₀ _ hpos.ne']; norm_num
  have h := supercritical_giant_asymp sampleTwoTypeParams isConnectedCollapsed_sampleTwoTypeParams
    (div_pos zero_lt_two hpos) hsup
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end Witnesses

end Papers.arxiv_2411_02898
