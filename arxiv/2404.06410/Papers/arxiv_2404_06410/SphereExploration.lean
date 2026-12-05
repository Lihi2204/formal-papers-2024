module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "The maximum
   degree of the $r$th power of a sparse random graph", arXiv:2404.06410,
   https://arxiv.org/abs/2404.06410. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum

/-!
# BFS Sphere-Profile Laws, Exponential Degree Bounds, and Ball Exploration in Sparse `G(V, p)`

This module formalizes under standard Lean axioms the breadth-first metric-sphere probability
calculus, finite-`n` exponential upper and lower profile bounds, and second-moment ball-disjointness
inequalities for the `r`-th distance power `G.graphPower r` of a sparse Erdős–Rényi random graph
`G(V, p)`.

## Main declarations

- **Sparse edge-probability schedule**: `Papers.«arxiv-2404.06410».sparseProb`,
  `Papers.«arxiv-2404.06410».sparseProb_def`, `Papers.«arxiv-2404.06410».coe_sparseProb_le`,
  `Papers.«arxiv-2404.06410».coe_sparseProb_of_le`,
  `Papers.«arxiv-2404.06410».eventually_coe_sparseProb`.
- **Graph-power maximum degree and sphere decomposition**:
  `Papers.«arxiv-2404.06410».powerMaxDegree`, `Papers.«arxiv-2404.06410».powerMaxDegree_def`,
  `Papers.«arxiv-2404.06410».powerMaxDegree_eq_maxDegree`,
  `Papers.«arxiv-2404.06410».ncard_neighborSet_graphPower_le_powerMaxDegree`,
  `Papers.«arxiv-2404.06410».powerMaxDegree_le_iff`,
  `Papers.«arxiv-2404.06410».exists_ncard_neighborSet_graphPower_eq_powerMaxDegree`,
  `Papers.«arxiv-2404.06410».powerMaxDegree_lt_card`,
  `Papers.«arxiv-2404.06410».sphereSize`, `Papers.«arxiv-2404.06410».sphereSize_def`,
  `Papers.«arxiv-2404.06410».sphereSize_zero`,
  `Papers.«arxiv-2404.06410».ncard_neighborSet_graphPower_eq_sum_sphereSize`,
  `Papers.«arxiv-2404.06410».ncard_metricBall_eq_one_add_sum_sphereSize`.
- **Disjoint-edge-set independence and exact BFS sphere-profile law**:
  `Papers.«arxiv-2404.06410».binomialRandom_real_inter_eq_mul_of_edgeSet_indep`,
  `Papers.«arxiv-2404.06410».binomialRandom_real_forall_sphereSize_eq`,
  `Papers.«arxiv-2404.06410».binomialRandom_real_forall_sphereSize_eq_zero_of_lt`,
  `Papers.«arxiv-2404.06410».binomialRandom_real_forall_sphereSize_eq_zero_of_zero_succ`.
- **Exponential upper and lower profile/degree bounds**:
  `Papers.«arxiv-2404.06410».binomialRandom_real_forall_sphereSize_le_exp`,
  `Papers.«arxiv-2404.06410».binomialRandom_real_ncard_neighborSet_graphPower_eq_le`,
  `Papers.«arxiv-2404.06410».binomialRandom_real_forall_sphereSize_ge_exp`.
- **Second-moment exploration disjointness and benchmark witness**:
  `Papers.«arxiv-2404.06410».binomialRandom_real_highPowerDeg_inter_edist_gt_le`,
  `Papers.«arxiv-2404.06410».exists_sparse_sphere_profile_bounds_witness`.

## Source correspondence

- `main.tex` (arXiv:2404.06410, Section 2, lines 241–284 and
  Section 2.1–2.2, lines 355–395):
  - Sparse schedule `p = c / n` (`min (c / n) 1` on `[0, 1]`): `sparseProb`,
    `coe_sparseProb_of_le`, `eventually_coe_sparseProb`.
  - Distance-sphere decomposition `deg_{G^r}(v) = ∑_{t=1}^r |N_t(v)|`: `powerMaxDegree`,
    `sphereSize`, `ncard_neighborSet_graphPower_eq_sum_sphereSize`,
    `ncard_metricBall_eq_one_add_sum_sphereSize`.
  - Exact finite-`n` BFS sphere-profile distribution (refining the paper's Poisson/multinomial
    asymptotic display on lines 244–265 to an exact finite-`n` identity):
    `binomialRandom_real_forall_sphereSize_eq`.
  - Finite-`n` Stirling/Bernoulli exponential upper and lower bounds corresponding to equations
    `\eqref{ul}` and `\eqref{bound}` (lines 276–283, 356–369, 374–378):
    `binomialRandom_real_forall_sphereSize_le_exp`,
    `binomialRandom_real_ncard_neighborSet_graphPower_eq_le`,
    `binomialRandom_real_forall_sphereSize_ge_exp`.
  - Second-moment joint tail factorization for vertices at distance `> 2r` (lines 384–391):
    `binomialRandom_real_highPowerDeg_inter_edist_gt_le` (stated at its sharp radius threshold
    `2r < G.edist u v`, where the closed `r`-balls around `u` and `v` are disjoint).
-/

@[expose] public section

namespace Papers.arxiv_2404_06410

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Sparse edge-probability schedule `sparseProb` -/

/-- Sparse Erdős–Rényi edge probability `min (c / n) 1 ∈ [0, 1]` for `0 ≤ c`. -/
noncomputable def sparseProb (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : unitInterval :=
  ⟨min (c / (n : ℝ)) 1,
    by exact ⟨le_min (div_nonneg hc (Nat.cast_nonneg n)) zero_le_one, min_le_right _ _⟩⟩

/-- Definitional unfolding of `sparseProb` in `ℝ`. -/
theorem sparseProb_def (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (sparseProb c hc n : ℝ) = min (c / (n : ℝ)) 1 := rfl

/-- For every `n : ℕ`, `(sparseProb c hc n : ℝ) ≤ c / n`. -/
theorem coe_sparseProb_le (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (sparseProb c hc n : ℝ) ≤ c / (n : ℝ) := min_le_left _ _

/-- Whenever `c ≤ n`, `(sparseProb c hc n : ℝ)` equals `c / n`. -/
@[simp]
theorem coe_sparseProb_of_le {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : c ≤ (n : ℝ)) :
    (sparseProb c hc n : ℝ) = c / (n : ℝ) := by
  rw [sparseProb_def, min_eq_left]
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) n) with hn0 | hnpos
  · rw [← hn0, div_zero]; exact zero_le_one
  · exact (div_le_one hnpos).mpr hn

/-- Eventually along `Filter.atTop`, `(sparseProb c hc n : ℝ) = c / n`. -/
theorem eventually_coe_sparseProb {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in Filter.atTop, (sparseProb c hc n : ℝ) = c / (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge c
  exact Filter.eventually_atTop.mpr
    ⟨N, fun n hn ↦ coe_sparseProb_of_le hc (hN.trans (Nat.cast_le.mpr hn))⟩

/-! ### 2. Graph-power maximum degree and distance-sphere decomposition -/

/-- Maximum vertex degree `Δ(G^r)` of the `r`-th distance power `G.graphPower r` on a finite vertex
type `V`, defined without requiring a `[DecidableRel]` binder. -/
noncomputable def powerMaxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  @SimpleGraph.maxDegree V (G.graphPower r) _ (Classical.decRel _)

/-- Definitional unfolding of `powerMaxDegree`. -/
theorem powerMaxDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    powerMaxDegree G r = @SimpleGraph.maxDegree V (G.graphPower r) _ (Classical.decRel _) := rfl

/-- `powerMaxDegree G r` agrees with `(G.graphPower r).maxDegree` for any `DecidableRel`
instance. -/
@[simp]
theorem powerMaxDegree_eq_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    [DecidableRel (G.graphPower r).Adj] :
    powerMaxDegree G r = (G.graphPower r).maxDegree := by
  rw [powerMaxDegree_def]; congr 1

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v : V) : (H.neighborSet v).ncard = H.degree v :=
  (congrArg Set.ncard (H.coe_neighborFinset v).symm).trans
    ((Set.ncard_coe_finset _).trans (H.card_neighborFinset_eq_degree v))

/-- Every vertex degree in `G.graphPower r` is at most `powerMaxDegree G r`. -/
theorem ncard_neighborSet_graphPower_le_powerMaxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : ℕ) (v : V) :
    ((G.graphPower r).neighborSet v).ncard ≤ powerMaxDegree G r := by
  classical
  rw [ncard_neighborSet_eq_degree, powerMaxDegree_eq_maxDegree]
  exact (G.graphPower r).degree_le_maxDegree v

/-- Upper-bound characterization of `powerMaxDegree G r` via `neighborSet` cardinalities. -/
theorem powerMaxDegree_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {r k : ℕ} :
    powerMaxDegree G r ≤ k ↔ ∀ v : V, ((G.graphPower r).neighborSet v).ncard ≤ k := by
  classical
  rw [powerMaxDegree_eq_maxDegree]; simp_rw [ncard_neighborSet_eq_degree]
  exact ⟨fun h v ↦ ((G.graphPower r).degree_le_maxDegree v).trans h,
    (G.graphPower r).maxDegree_le_of_forall_degree_le k⟩

/-- On a nonempty finite vertex type, some vertex attains `powerMaxDegree G r`. -/
theorem exists_ncard_neighborSet_graphPower_eq_powerMaxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (r : ℕ) :
    ∃ v : V, powerMaxDegree G r = ((G.graphPower r).neighborSet v).ncard := by
  classical
  rw [powerMaxDegree_eq_maxDegree]
  obtain ⟨v, hv⟩ := (G.graphPower r).exists_maximal_degree_vertex
  exact ⟨v, hv.trans (ncard_neighborSet_eq_degree _ v).symm⟩

/-- On a nonempty finite vertex type, `powerMaxDegree G r < Fintype.card V`. -/
theorem powerMaxDegree_lt_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (r : ℕ) : powerMaxDegree G r < Fintype.card V := by
  obtain ⟨v, hv⟩ := exists_ncard_neighborSet_graphPower_eq_powerMaxDegree G r
  have hle : (insert v ((G.graphPower r).neighborSet v)).ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_univ,
    Nat.card_eq_fintype_card] at hle
  omega

/-- Cardinality `|N_t(v)|` of the combinatorial metric sphere of radius `t` around `v` in `G`. -/
noncomputable def sphereSize {V : Type*} (G : SimpleGraph V) (v : V) (t : ℕ) : ℕ :=
  (G.metricSphere v t).ncard

/-- Definitional unfolding of `sphereSize`. -/
theorem sphereSize_def {V : Type*} (G : SimpleGraph V) (v : V) (t : ℕ) :
    sphereSize G v t = (G.metricSphere v t).ncard := rfl

/-- The radius-`0` metric sphere around `v` has cardinality `1`. -/
@[simp]
theorem sphereSize_zero {V : Type*} (G : SimpleGraph V) (v : V) :
    sphereSize G v 0 = 1 := by
  rw [sphereSize_def, G.metricSphere_zero v, Set.ncard_singleton]

/-- Neighbor-set cardinality in `G.graphPower r` decomposes as the sum of sphere sizes over
`1 ≤ t ≤ r`. -/
theorem ncard_neighborSet_graphPower_eq_sum_sphereSize {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (r : ℕ) :
    ((G.graphPower r).neighborSet v).ncard = ∑ t ∈ Finset.Icc 1 r, sphereSize G v t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hpart : ((G.graphPower r).neighborSet v).toFinset =
      (Finset.Icc 1 r).biUnion (fun t ↦ (G.metricSphere v t).toFinset) := by
    ext w
    simp only [Set.mem_toFinset, mem_neighborSet, graphPower_adj, Finset.mem_biUnion,
      Finset.mem_Icc, mem_metricSphere_iff]
    refine ⟨fun ⟨hne, hle⟩ ↦ ?_, fun ⟨t, ⟨ht1, htr⟩, htw⟩ ↦ ?_⟩
    · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hle)
      have ht0 : t ≠ 0 := fun h ↦ hne (edist_eq_zero_iff.mp (h ▸ ht.symm))
      exact ⟨t, ⟨Nat.one_le_iff_ne_zero.mpr ht0, Nat.cast_le.mp (ht ▸ hle)⟩, ht.symm⟩
    · refine ⟨fun h ↦ ?_, htw.le.trans (Nat.cast_le.mpr htr)⟩
      subst h; rw [edist_self] at htw
      exact absurd (Nat.cast_injective htw.symm) (by omega)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 r) : Set ℕ)
      (fun t ↦ (G.metricSphere v t).toFinset) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne <| Nat.cast_injective <|
      ((mem_metricSphere_iff.mp (Set.mem_toFinset.mp hw₁)).symm.trans
        (mem_metricSphere_iff.mp (Set.mem_toFinset.mp hw₂)))
  have hcard : ((G.graphPower r).neighborSet v).ncard =
      ((G.graphPower r).neighborSet v).toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [hcard, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sphereSize_def, ← Set.ncard_coe_finset ((G.metricSphere v t).toFinset), Set.coe_toFinset]

private lemma metricBall_eq_insert_neighborSet_graphPower {V : Type*}
    (G : SimpleGraph V) (v : V) (r : ℕ) :
    G.metricBall v r = insert v ((G.graphPower r).neighborSet v) := by
  ext w
  simp only [mem_metricBall_iff, Set.mem_insert_iff, mem_neighborSet, graphPower_adj]
  by_cases hvw : w = v
  · subst hvw; simp
  · simp [Ne.symm hvw, hvw]

/-- Closed-ball cardinality in `G` equals `1` plus the sum of sphere sizes over `1 ≤ t ≤ r`. -/
theorem ncard_metricBall_eq_one_add_sum_sphereSize {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (r : ℕ) :
    (G.metricBall v r).ncard = 1 + ∑ t ∈ Finset.Icc 1 r, sphereSize G v t := by
  rw [metricBall_eq_insert_neighborSet_graphPower,
    Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    ncard_neighborSet_graphPower_eq_sum_sphereSize, add_comm]

/-! ### 3. Disjoint-edge-set independence on finite `G(V, p)` -/

private def edgeBlockWeight {α : Type*} (p : unitInterval) (D S : Finset α) : ℝ :=
  (p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ (D.card - S.card)

private lemma sum_edgeBlockWeight {α : Type*} (p : unitInterval) (D : Finset α) :
    ∑ S ∈ D.powerset, edgeBlockWeight p D S = 1 := by
  classical
  induction D using Finset.induction with
  | empty => simp [edgeBlockWeight]
  | @insert a D ha ih =>
    have hdisj : Disjoint D.powerset (D.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun s hs himg ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp himg
        exact ha (Finset.mem_powerset.mp hs (Finset.mem_insert_self a t))
    have hinj : Set.InjOn (insert a) (D.powerset : Set (Finset α)) := fun s hs t ht heq ↦ by
      have has : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
      have hat : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
      simpa [Finset.erase_insert has, Finset.erase_insert hat] using
        congrArg (fun u : Finset α ↦ u.erase a) heq
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hleft : ∑ s ∈ D.powerset, edgeBlockWeight p (insert a D) s =
        (1 - (p : ℝ)) * ∑ s ∈ D.powerset, edgeBlockWeight p D s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hle := Finset.card_le_card (Finset.mem_powerset.mp hs)
      simp only [edgeBlockWeight, Finset.card_insert_of_notMem ha]
      rw [show D.card + 1 - s.card = (D.card - s.card) + 1 by omega, pow_succ]; ring
    have hright : ∑ s ∈ D.powerset, edgeBlockWeight p (insert a D) (insert a s) =
        (p : ℝ) * ∑ s ∈ D.powerset, edgeBlockWeight p D s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have has : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
      simp only [edgeBlockWeight, Finset.card_insert_of_notMem ha,
        Finset.card_insert_of_notMem has, Nat.add_sub_add_right, pow_succ]; ring
    rw [hleft, hright, ih]; ring

/-- **Disjoint-edge-set independence on finite `G(V, p)`**: if `A` depends only on `G.edgeSet ∩ E`
and `B` depends only on `G.edgeSet \ E`, then `A` and `B` are independent under `G(V, p)`. -/
theorem binomialRandom_real_inter_eq_mul_of_edgeSet_indep {V : Type*} [Finite V]
    (p : unitInterval) (E : Set (Sym2 V)) {A B : Set (SimpleGraph V)}
    (hA : ∀ G₁ G₂ : SimpleGraph V, G₁.edgeSet ∩ E = G₂.edgeSet ∩ E → (G₁ ∈ A ↔ G₂ ∈ A))
    (hB : ∀ G₁ G₂ : SimpleGraph V, G₁.edgeSet \ E = G₂.edgeSet \ E → (G₁ ∈ B ↔ G₂ ∈ B)) :
    (G(V, p)).real (A ∩ B) = (G(V, p)).real A * (G(V, p)).real B := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let U : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset
  have hU_mem : ∀ e : Sym2 V, e ∈ U ↔ ¬ e.IsDiag := fun e ↦ by
    induction e using Sym2.ind with | _ u v => simp [U]
  have hU_card : U.card = (Fintype.card V).choose 2 :=
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two
  let E₁ : Finset (Sym2 V) := U.filter (· ∈ E); let E₂ : Finset (Sym2 V) := U \ E₁
  have hdisjE : Disjoint E₁ E₂ := Finset.disjoint_sdiff
  have hunionE : E₁ ∪ E₂ = U := Finset.union_sdiff_of_subset (Finset.filter_subset _ U)
  have hcardE : U.card = E₁.card + E₂.card := by
    rw [← hunionE, Finset.card_union_of_disjoint hdisjE]
  let mkG : Finset (Sym2 V) → Finset (Sym2 V) → SimpleGraph V :=
    fun S₁ S₂ ↦ SimpleGraph.fromEdgeSet (((S₁ ∪ S₂ : Finset (Sym2 V)) : Set (Sym2 V)))
  have hedge_mkG : ∀ {S₁ S₂ : Finset (Sym2 V)}, S₁ ⊆ E₁ → S₂ ⊆ E₂ →
      (mkG S₁ S₂).edgeSet = ((S₁ ∪ S₂ : Finset (Sym2 V)) : Set (Sym2 V)) := fun hS₁ hS₂ ↦ by
    have hnd : Disjoint (((_ ∪ _ : Finset (Sym2 V)) : Set (Sym2 V))) Sym2.diagSet :=
      Set.disjoint_left.mpr fun e he ↦ (hU_mem e).mp <| by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with h1 | h2
        · exact Finset.filter_subset _ U (hS₁ h1)
        · exact (Finset.mem_sdiff.mp (hS₂ h2)).1
    rw [SimpleGraph.edgeSet_fromEdgeSet, hnd.sdiff_eq_left]
  let φ : SimpleGraph V ≃ ↥(E₁.powerset ×ˢ E₂.powerset) :=
    { toFun := fun G ↦ ⟨(G.edgeFinset ∩ E₁, G.edgeFinset ∩ E₂),
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩⟩
      invFun := fun P ↦ mkG P.1.1 P.1.2
      left_inv := fun G ↦ by
        have hsubU : G.edgeFinset ⊆ U := fun e he ↦
          (hU_mem e).mpr (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
        have hu : (G.edgeFinset ∩ E₁) ∪ (G.edgeFinset ∩ E₂) = G.edgeFinset := by
          rw [← Finset.inter_union_distrib_left, hunionE, Finset.inter_eq_left.mpr hsubU]
        simp only [mkG, hu, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      right_inv := fun ⟨⟨S₁, S₂⟩, hP⟩ ↦ by
        obtain ⟨hS₁, hS₂⟩ := Finset.mem_product.mp hP
        have hS₁' := Finset.mem_powerset.mp hS₁; have hS₂' := Finset.mem_powerset.mp hS₂
        have hd₂₁ : Disjoint S₂ E₁ := Disjoint.mono_left hS₂' hdisjE.symm
        have hd₁₂ : Disjoint S₁ E₂ := Disjoint.mono_left hS₁' hdisjE
        apply Subtype.ext; dsimp only; rw [Prod.mk.injEq]
        refine ⟨?_, ?_⟩ <;> ext e <;>
          simp only [Finset.mem_inter, SimpleGraph.mem_edgeFinset, hedge_mkG hS₁' hS₂',
            Finset.mem_coe, Finset.mem_union]
        · exact ⟨fun ⟨h12, h1⟩ ↦
            h12.elim id fun h2 ↦ False.elim (Finset.disjoint_left.mp hd₂₁ h2 h1),
            fun h1 ↦ ⟨Or.inl h1, hS₁' h1⟩⟩
        · exact ⟨fun ⟨h12, h2⟩ ↦
            h12.elim (fun h1 ↦ False.elim (Finset.disjoint_left.mp hd₁₂ h1 h2)) id,
            fun h2 ↦ ⟨Or.inr h2, hS₂' h2⟩⟩ }
  have hprob_mkG : ∀ {S₁ S₂ : Finset (Sym2 V)}, S₁ ∈ E₁.powerset → S₂ ∈ E₂.powerset →
      (G(V, p)).real {mkG S₁ S₂} = edgeBlockWeight p E₁ S₁ * edgeBlockWeight p E₂ S₂ := by
    intro S₁ S₂ hS₁ hS₂
    have hS₁' := Finset.mem_powerset.mp hS₁; have hS₂' := Finset.mem_powerset.mp hS₂
    have hnc : (mkG S₁ S₂).edgeSet.ncard = S₁.card + S₂.card := by
      rw [hedge_mkG hS₁' hS₂', Set.ncard_coe_finset,
        Finset.card_union_of_disjoint (Disjoint.mono hS₁' hS₂' hdisjE)]
    have hc1 := Finset.card_le_card hS₁'; have hc2 := Finset.card_le_card hS₂'
    rw [SimpleGraph.binomialRandom_real_singleton, hnc, ← hU_card, hcardE,
      show E₁.card + E₂.card - (S₁.card + S₂.card) = (E₁.card - S₁.card) + (E₂.card - S₂.card)
        by omega, pow_add, pow_add, edgeBlockWeight, edgeBlockWeight]; ring
  have hsum_prod : ∀ C : Set (SimpleGraph V),
      (G(V, p)).real C = ∑ S₁ ∈ E₁.powerset, ∑ S₂ ∈ E₂.powerset,
        edgeBlockWeight p E₁ S₁ * edgeBlockWeight p E₂ S₂ * (if mkG S₁ S₂ ∈ C then 1 else 0) := by
    intro C
    rw [← integral_indicator_one (Set.toFinite C).measurableSet,
      SimpleGraph.integral_binomialRandom_eq_sum]
    have hite : ∑ G : SimpleGraph V, (G(V, p)).real {G} * C.indicator 1 G =
        ∑ G : SimpleGraph V, (G(V, p)).real {G} * (if G ∈ C then 1 else 0) :=
      Finset.sum_congr rfl fun G _ ↦ by by_cases hG : G ∈ C <;> simp [hG]
    let g : Finset (Sym2 V) × Finset (Sym2 V) → ℝ := fun P ↦
      edgeBlockWeight p E₁ P.1 * edgeBlockWeight p E₂ P.2 * (if mkG P.1 P.2 ∈ C then 1 else 0)
    have heq := Fintype.sum_equiv φ
      (fun G ↦ (G(V, p)).real {G} * (if G ∈ C then 1 else 0)) (fun P ↦ g P.1) fun G ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp (φ G).2
      have hleft : mkG (φ G).1.1 (φ G).1.2 = G := φ.left_inv G
      dsimp only [g]; rw [← hprob_mkG h1 h2, hleft]
    rw [hite, heq, Finset.sum_coe_sort (E₁.powerset ×ˢ E₂.powerset) g, Finset.sum_product]
  have hmemA : ∀ {S₁ S₂ : Finset (Sym2 V)}, S₁ ∈ E₁.powerset → S₂ ∈ E₂.powerset →
      (mkG S₁ S₂ ∈ A ↔ mkG S₁ ∅ ∈ A) := fun hS₁ hS₂ ↦ by
    have hS₁' := Finset.mem_powerset.mp hS₁; have hS₂' := Finset.mem_powerset.mp hS₂
    apply hA; rw [hedge_mkG hS₁' hS₂', hedge_mkG hS₁' (Finset.empty_subset E₂)]; ext e
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_union, Finset.notMem_empty, or_false]
    refine ⟨?_, fun ⟨he1, heE⟩ ↦ ⟨Or.inl he1, heE⟩⟩
    rintro ⟨he1 | he2, heE⟩
    · exact ⟨he1, heE⟩
    · obtain ⟨heU, hne1⟩ := Finset.mem_sdiff.mp (hS₂' he2)
      exact False.elim (hne1 (Finset.mem_filter.mpr ⟨heU, heE⟩))
  have hmemB : ∀ {S₁ S₂ : Finset (Sym2 V)}, S₁ ∈ E₁.powerset → S₂ ∈ E₂.powerset →
      (mkG S₁ S₂ ∈ B ↔ mkG ∅ S₂ ∈ B) := fun hS₁ hS₂ ↦ by
    have hS₁' := Finset.mem_powerset.mp hS₁; have hS₂' := Finset.mem_powerset.mp hS₂
    apply hB; rw [hedge_mkG hS₁' hS₂', hedge_mkG (Finset.empty_subset E₁) hS₂']; ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_union, Finset.notMem_empty, false_or]
    refine ⟨?_, fun ⟨he2, hneE⟩ ↦ ⟨Or.inr he2, hneE⟩⟩
    rintro ⟨he1 | he2, hneE⟩
    · exact False.elim (hneE (Finset.mem_filter.mp (hS₁' he1)).2)
    · exact ⟨he2, hneE⟩
  let fA : Finset (Sym2 V) → ℝ := fun S₁ ↦ edgeBlockWeight p E₁ S₁ * (if mkG S₁ ∅ ∈ A then 1 else 0)
  let fB : Finset (Sym2 V) → ℝ := fun S₂ ↦ edgeBlockWeight p E₂ S₂ * (if mkG ∅ S₂ ∈ B then 1 else 0)
  have hAB : (G(V, p)).real (A ∩ B) =
      (∑ S₁ ∈ E₁.powerset, fA S₁) * (∑ S₂ ∈ E₂.powerset, fB S₂) := by
    rw [hsum_prod (A ∩ B), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
    have hiff : (mkG S₁ S₂ ∈ A ∩ B) ↔ (mkG S₁ ∅ ∈ A ∧ mkG ∅ S₂ ∈ B) := by
      rw [Set.mem_inter_iff, hmemA hS₁ hS₂, hmemB hS₁ hS₂]
    by_cases ha : mkG S₁ ∅ ∈ A <;> by_cases hb : mkG ∅ S₂ ∈ B <;> simp [fA, fB, hiff, ha, hb]
  have hPA : (G(V, p)).real A = ∑ S₁ ∈ E₁.powerset, fA S₁ := by
    rw [hsum_prod A]; refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
    have hinner : ∀ S₂ ∈ E₂.powerset,
        edgeBlockWeight p E₁ S₁ * edgeBlockWeight p E₂ S₂ * (if mkG S₁ S₂ ∈ A then 1 else 0) =
        fA S₁ * edgeBlockWeight p E₂ S₂ := fun S₂ hS₂ ↦ by
      rw [if_congr (hmemA hS₁ hS₂) rfl rfl]; dsimp only [fA]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_edgeBlockWeight, mul_one]
  have hPB : (G(V, p)).real B = ∑ S₂ ∈ E₂.powerset, fB S₂ := by
    rw [hsum_prod B, Finset.sum_comm]; refine Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
    have hinner : ∀ S₁ ∈ E₁.powerset,
        edgeBlockWeight p E₁ S₁ * edgeBlockWeight p E₂ S₂ * (if mkG S₁ S₂ ∈ B then 1 else 0) =
        fB S₂ * edgeBlockWeight p E₁ S₁ := fun S₁ hS₁ ↦ by
      rw [if_congr (hmemB hS₁ hS₂) rfl rfl]; dsimp only [fB]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_edgeBlockWeight, mul_one]
  rw [hAB, hPA, hPB]

/-! ### 4. Exact BFS sphere-profile probability formula in `G(V, p)` -/

private lemma mem_metricSphere_succ_iff {V : Type*} (G : SimpleGraph V) (v w : V) (k : ℕ) :
    w ∈ G.metricSphere v (k + 1) ↔
      w ∉ G.metricBall v k ∧ ∃ u ∈ G.metricSphere v k, G.Adj u w := by
  rw [mem_metricSphere_iff, mem_metricBall_iff]
  constructor
  · intro hvw
    have hnot : ¬ G.edist v w ≤ (k : ℕ∞) := by
      rw [hvw]; exact_mod_cast Nat.not_succ_le_self k
    have hnt : G.edist v w ≠ ⊤ := by rw [hvw]; exact ENat.natCast_ne_top (k + 1)
    obtain ⟨q, hq⟩ := G.exists_walk_of_edist_ne_top hnt
    have hqlen : q.length = k + 1 := Nat.cast_injective (hq.trans hvw)
    have hnp : ¬ q.Nil := fun hnil ↦ by
      rw [Walk.length_eq_zero_iff.mpr hnil] at hqlen; omega
    let u := q.penultimate
    have hadj : G.Adj u w := q.adj_penultimate hnp
    have hdl_len : q.dropLast.length = k := by have h := Walk.length_dropLast q; omega
    have hle_u : G.edist v u ≤ (k : ℕ∞) := hdl_len ▸ q.dropLast.edist_le
    refine ⟨hnot, u, mem_metricSphere_iff.mpr (le_antisymm hle_u ?_), hadj⟩
    by_contra hlt; push Not at hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle_u)
    have hmk : m < k := Nat.cast_lt.mp (hm ▸ hlt)
    refine hnot ((G.edist_triangle (v := u)).trans ?_)
    rw [← hm, edist_eq_one_iff_adj.mpr hadj]; exact_mod_cast hmk
  · rintro ⟨hnot, u, hu, hadj⟩
    rw [mem_metricSphere_iff] at hu
    have hgt : (k : ℕ∞) < G.edist v w := lt_of_not_ge hnot
    have hle : G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞) := by
      calc G.edist v w ≤ G.edist v u + G.edist u w := G.edist_triangle
        _ = (k : ℕ∞) + 1 := by rw [hu, edist_eq_one_iff_adj.mpr hadj]
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    obtain ⟨m, hm⟩ :=
      ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) hle)
    have h1 : k < m := Nat.cast_lt.mp (hm ▸ hgt)
    have h2 : m ≤ k + 1 := Nat.cast_le.mp (hm ▸ hle)
    exact hm.symm.trans (by exact_mod_cast (show m = k + 1 by omega))

private def incidentEdges {V : Type*} (X : Finset V) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ x ∈ X, x ∈ e}

private def bipartiteStepEvent {V : Type*} (X R Y : Finset V) : Set (SimpleGraph V) :=
  {G : SimpleGraph V | ∀ w ∈ R, (w ∈ Y ↔ ∃ u ∈ X, G.Adj u w)}

private lemma binomialRandom_real_bipartiteStepEvent {V : Type*} [Finite V] [DecidableEq V]
    (p : unitInterval) (X R : Finset V) (hXR : Disjoint X R) :
    ∀ {Y : Finset V}, Y ⊆ R →
      (G(V, p)).real (bipartiteStepEvent X R Y) =
        (1 - (1 - (p : ℝ)) ^ X.card) ^ Y.card * (1 - (p : ℝ)) ^ (X.card * (R \ Y).card) := by
  induction R using Finset.induction with
  | empty =>
    intro Y hY; rcases Finset.subset_empty.mp hY with rfl
    have huniv : bipartiteStepEvent X ∅ ∅ = Set.univ := by ext G; simp [bipartiteStepEvent]
    rw [huniv, probReal_univ]; simp
  | @insert w₀ R hw₀ ih =>
    intro Y hY
    have hw₀X : w₀ ∉ X := Finset.disjoint_right.mp hXR (Finset.mem_insert_self w₀ R)
    have hXR' : Disjoint X R := Disjoint.mono_right (Finset.subset_insert w₀ R) hXR
    let Y' : Finset V := Y.erase w₀
    have hY'R : Y' ⊆ R := fun x hx ↦
      (Finset.mem_insert.mp (hY (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
    let A₀ : Set (SimpleGraph V) := {G : SimpleGraph V | w₀ ∈ Y ↔ ∃ u ∈ X, G.Adj u w₀}
    have hsplit : bipartiteStepEvent X (insert w₀ R) Y = A₀ ∩ bipartiteStepEvent X R Y' := by
      ext G
      simp only [bipartiteStepEvent, A₀, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert,
        forall_eq_or_imp]
      exact and_congr_right fun _ ↦ forall₂_congr fun w hwR ↦ by
        simp [Y', show w ≠ w₀ from fun h ↦ hw₀ (h ▸ hwR)]
    let E₀ : Set (Sym2 V) := ((X.image (fun u ↦ s(u, w₀)) : Finset (Sym2 V)) : Set (Sym2 V))
    have hA₀_dep : ∀ G₁ G₂ : SimpleGraph V,
        G₁.edgeSet ∩ E₀ = G₂.edgeSet ∩ E₀ → (G₁ ∈ A₀ ↔ G₂ ∈ A₀) := fun G₁ G₂ hE ↦ by
      have hadj : ∀ u ∈ X, (G₁.Adj u w₀ ↔ G₂.Adj u w₀) := fun u hu ↦ by
        have he₀ : s(u, w₀) ∈ E₀ := Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
        simpa [he₀, SimpleGraph.mem_edgeSet] using Set.ext_iff.mp hE s(u, w₀)
      simp only [A₀, Set.mem_ofPred_eq]
      exact iff_congr Iff.rfl ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (hadj u hu).mp h⟩,
        fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (hadj u hu).mpr h⟩⟩
    have hB_dep : ∀ G₁ G₂ : SimpleGraph V, G₁.edgeSet \ E₀ = G₂.edgeSet \ E₀ →
        (G₁ ∈ bipartiteStepEvent X R Y' ↔ G₂ ∈ bipartiteStepEvent X R Y') := fun G₁ G₂ hE ↦ by
      have hadj : ∀ u ∈ X, ∀ w ∈ R, (G₁.Adj u w ↔ G₂.Adj u w) := fun u hu w hw ↦ by
        have hnotE₀ : s(u, w) ∉ E₀ := fun hmem ↦ by
          obtain ⟨u', _, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
          rcases Sym2.eq_iff.mp heq with ⟨_, hw'⟩ | ⟨_, hw₀u⟩
          · exact hw₀ (hw' ▸ hw)
          · exact hw₀X (hw₀u.symm ▸ hu)
        simpa [hnotE₀, SimpleGraph.mem_edgeSet] using Set.ext_iff.mp hE s(u, w)
      simp only [bipartiteStepEvent, Set.mem_ofPred_eq]
      exact forall₂_congr fun w hw ↦ iff_congr Iff.rfl
        ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (hadj u hu w hw).mp h⟩,
          fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (hadj u hu w hw).mpr h⟩⟩
    rw [hsplit, binomialRandom_real_inter_eq_mul_of_edgeSet_indep p E₀ hA₀_dep hB_dep,
      ih hXR' hY'R]
    let H₀ : SimpleGraph V := SimpleGraph.fromEdgeSet E₀
    have hnd : Disjoint E₀ Sym2.diagSet := Set.disjoint_left.mpr fun e he hdiag ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      exact hw₀X ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hu)
    have hH₀_edge : H₀.edgeSet = E₀ := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, hnd.sdiff_eq_left]
    have hH₀_ncard : H₀.edgeSet.ncard = X.card := by
      rw [hH₀_edge, Set.ncard_coe_finset]
      exact Finset.card_image_of_injOn fun _ _ _ _ h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hnone_eq : {G : SimpleGraph V | ¬ ∃ u ∈ X, G.Adj u w₀} =
        {G : SimpleGraph V | Disjoint H₀ G} := by
      ext G; simp only [Set.mem_ofPred_eq, ← SimpleGraph.disjoint_edgeSet, Set.disjoint_left,
        hH₀_edge]
      exact ⟨fun h e he hGe ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        exact h ⟨u, hu, hGe⟩,
        fun h ⟨u, hu, hadj⟩ ↦ h (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, rfl⟩)) hadj⟩
    have hprob_none : (G(V, p)).real {G : SimpleGraph V | ¬ ∃ u ∈ X, G.Adj u w₀} =
        (1 - (p : ℝ)) ^ X.card := by
      rw [hnone_eq, SimpleGraph.binomialRandom_real_disjoint p (Set.toFinite _), hH₀_ncard]
    by_cases hwY : w₀ ∈ Y
    · have hA₀_eq : A₀ = {G : SimpleGraph V | ¬ ∃ u ∈ X, G.Adj u w₀}ᶜ := by ext G; simp [A₀, hwY]
      have hprob_A₀ : (G(V, p)).real A₀ = 1 - (1 - (p : ℝ)) ^ X.card := by
        rw [hA₀_eq, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ, hprob_none]
      have hsdiff : insert w₀ R \ Y = R \ Y' := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Y', Finset.mem_erase]
        by_cases hxw : x = w₀
        · subst hxw; simp [hwY, hw₀]
        · simp [hxw]
      rw [hprob_A₀, (Finset.card_erase_add_one hwY).symm, hsdiff, pow_succ]; ring
    · have hA₀_eq : A₀ = {G : SimpleGraph V | ¬ ∃ u ∈ X, G.Adj u w₀} := by ext G; simp [A₀, hwY]
      have hYY' : Y' = Y := Finset.erase_eq_of_notMem hwY
      have hins : insert w₀ R \ Y = insert w₀ (R \ Y) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hxw : x = w₀
        · subst hxw; simp [hwY]
        · simp [hxw]
      rw [hA₀_eq, hprob_none, hYY', hins,
        Finset.card_insert_of_notMem (by simp [hw₀]), Nat.mul_add, Nat.mul_one, pow_add]; ring

private def isValidSphereTuple {V : Type*} (v : V) (ℓ : ℕ → ℕ) (r : ℕ)
    (S : Fin (r + 1) → Finset V) : Prop :=
  S 0 = {v} ∧ (∀ i : Fin (r + 1), (S i).card = ℓ i.val) ∧
    Pairwise (fun i j : Fin (r + 1) ↦ Disjoint (S i) (S j))

private def sphereTupleEvent {V : Type*} (v : V) (r : ℕ)
    (S : Fin (r + 1) → Finset V) : Set (SimpleGraph V) :=
  {G : SimpleGraph V | ∀ i : Fin (r + 1), G.metricSphere v i.val = (S i : Set V)}

private def sphereTuplePrevBall {V : Type*} [DecidableEq V] :
    (r : ℕ) → (Fin (r + 1) → Finset V) → Finset V
  | 0, _ => ∅
  | r + 1, S => (Finset.univ : Finset (Fin (r + 1))).biUnion (fun i ↦ S i.castSucc)

private lemma sphereTuplePrevBall_castSucc_subset {V : Type*} [DecidableEq V]
    (r : ℕ) (S' : Fin (r + 1) → Finset V) :
    sphereTuplePrevBall r S' ⊆ (Finset.univ : Finset (Fin (r + 1))).biUnion S' := by
  cases r with
  | zero => exact Finset.empty_subset _
  | succ r =>
    intro x hx; obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨i.castSucc, Finset.mem_univ _, hxi⟩

private lemma disjoint_last_biUnion_castSucc {V : Type*} [DecidableEq V]
    {r : ℕ} {S : Fin (r + 2) → Finset V}
    (hpw : Pairwise (fun i j : Fin (r + 2) ↦ Disjoint (S i) (S j))) :
    Disjoint (S (Fin.last (r + 1)))
      ((Finset.univ : Finset (Fin (r + 1))).biUnion (fun i ↦ S i.castSucc)) :=
  Finset.disjoint_left.mpr fun _ hx hb ↦ by
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (hpw (Fin.castSucc_lt_last i).ne') hx hxi

private lemma eq_snoc_castSucc_last {α : Type*} {n : ℕ} (S : Fin (n + 1) → α) :
    S = Fin.snoc (fun i : Fin n ↦ S i.castSucc) (S (Fin.last n)) := by
  funext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i

private lemma metricBall_eq_biUnion_of_forall_metricSphere {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} {r : ℕ} {S' : Fin (r + 1) → Finset V}
    (hprev : ∀ i : Fin (r + 1), G.metricSphere v i.val = (S' i : Set V)) :
    G.metricBall v r = (((Finset.univ : Finset (Fin (r + 1))).biUnion S' : Finset V) : Set V) := by
  ext w; rw [mem_metricBall_iff, Finset.mem_coe, Finset.mem_biUnion]; constructor
  · intro hle
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hle)
    let i : Fin (r + 1) := ⟨t, Nat.lt_succ_of_le (Nat.cast_le.mp (ht ▸ hle))⟩
    have hw : w ∈ G.metricSphere v i.val := mem_metricSphere_iff.mpr ht.symm
    rw [hprev i] at hw; exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hw⟩
  · rintro ⟨i, _, hwi⟩
    have hw : w ∈ G.metricSphere v i.val := by rw [hprev i]; exact Finset.mem_coe.mpr hwi
    exact (mem_metricSphere_iff.mp hw).le.trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt))

private lemma sphereTupleEvent_snoc {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (r : ℕ) (S' : Fin (r + 1) → Finset V) (Y : Finset V)
    (hdisjY : Disjoint Y ((Finset.univ : Finset (Fin (r + 1))).biUnion S')) :
    sphereTupleEvent v (r + 1) (Fin.snoc S' Y) =
      sphereTupleEvent v r S' ∩
        bipartiteStepEvent (S' (Fin.last r))
          (Finset.univ \ (Finset.univ : Finset (Fin (r + 1))).biUnion S') Y := by
  let B := (Finset.univ : Finset (Fin (r + 1))).biUnion S'
  ext G; simp only [sphereTupleEvent, bipartiteStepEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro hG
    have hprev : ∀ i : Fin (r + 1), G.metricSphere v i.val = (S' i : Set V) := fun i ↦ by
      simpa [Fin.val_castSucc, Fin.snoc_castSucc] using hG i.castSucc
    have hlast : G.metricSphere v (r + 1) = (Y : Set V) := by
      simpa [Fin.snoc_last] using hG (Fin.last (r + 1))
    have hball : G.metricBall v r = (B : Set V) :=
      metricBall_eq_biUnion_of_forall_metricSphere hprev
    have hlast_r : G.metricSphere v r = (S' (Fin.last r) : Set V) := by
      simpa [Fin.val_last] using hprev (Fin.last r)
    refine ⟨hprev, fun w hw ↦ ?_⟩
    have hw_not_ball : w ∉ G.metricBall v r := by
      rw [hball, Finset.mem_coe]; exact (Finset.mem_sdiff.mp hw).2
    rw [show (w ∈ Y) ↔ w ∈ G.metricSphere v (r + 1) by rw [← Finset.mem_coe, hlast],
      mem_metricSphere_succ_iff, hlast_r]
    simp [hw_not_ball]
  · rintro ⟨hprev, hstep⟩
    have hball : G.metricBall v r = (B : Set V) :=
      metricBall_eq_biUnion_of_forall_metricSphere hprev
    have hlast_r : G.metricSphere v r = (S' (Fin.last r) : Set V) := by
      simpa [Fin.val_last] using hprev (Fin.last r)
    intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_last, Fin.snoc_last]; ext w
      rw [mem_metricSphere_succ_iff, hball, hlast_r]
      by_cases hwB : w ∈ B
      · simp [hwB, Finset.disjoint_right.mp hdisjY hwB]
      · simpa [hwB] using (hstep w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwB⟩)).symm
    · simpa [Fin.val_castSucc, Fin.snoc_castSucc] using hprev j

private lemma sphereTupleEvent_edgeSet_dep {V : Type*} [Finite V] [DecidableEq V] (v : V) :
    ∀ (r : ℕ) (S : Fin (r + 1) → Finset V),
      Pairwise (fun i j : Fin (r + 1) ↦ Disjoint (S i) (S j)) →
      ∀ G₁ G₂ : SimpleGraph V,
        G₁.edgeSet ∩ incidentEdges (sphereTuplePrevBall r S) =
          G₂.edgeSet ∩ incidentEdges (sphereTuplePrevBall r S) →
        (G₁ ∈ sphereTupleEvent v r S ↔ G₂ ∈ sphereTupleEvent v r S)
  | 0, S, _, G₁, G₂, _ => by
    simp only [sphereTupleEvent, Set.mem_ofPred_eq]
    exact forall_congr' fun (i : Fin 1) ↦ by rw [Fin.eq_zero i]; simp
  | r + 1, S, hpw, G₁, G₂, hE => by
    have : Fintype V := Fintype.ofFinite V
    let S' : Fin (r + 1) → Finset V := fun i ↦ S i.castSucc
    let Y : Finset V := S (Fin.last (r + 1))
    have hpw' : Pairwise (fun i j : Fin (r + 1) ↦ Disjoint (S' i) (S' j)) :=
      fun _ _ hne ↦ hpw (Fin.castSucc_injective (r + 1) |>.ne hne)
    have hdisjY : Disjoint Y ((Finset.univ : Finset (Fin (r + 1))).biUnion S') :=
      disjoint_last_biUnion_castSucc hpw
    have hprev_sub : sphereTuplePrevBall r S' ⊆ sphereTuplePrevBall (r + 1) S :=
      sphereTuplePrevBall_castSucc_subset r S'
    have hE' : G₁.edgeSet ∩ incidentEdges (sphereTuplePrevBall r S') =
        G₂.edgeSet ∩ incidentEdges (sphereTuplePrevBall r S') := by
      ext e; have hex := Set.ext_iff.mp hE e
      simp only [Set.mem_inter_iff, incidentEdges, Set.mem_ofPred_eq] at hex ⊢
      exact ⟨fun ⟨he₁, x, hx, hxe⟩ ↦ ⟨(hex.mp ⟨he₁, x, hprev_sub hx, hxe⟩).1, x, hx, hxe⟩,
        fun ⟨he₂, x, hx, hxe⟩ ↦ ⟨(hex.mpr ⟨he₂, x, hprev_sub hx, hxe⟩).1, x, hx, hxe⟩⟩
    have hstep_iff : (G₁ ∈ bipartiteStepEvent (S' (Fin.last r))
          (Finset.univ \ (Finset.univ : Finset (Fin (r + 1))).biUnion S') Y ↔
        G₂ ∈ bipartiteStepEvent (S' (Fin.last r))
          (Finset.univ \ (Finset.univ : Finset (Fin (r + 1))).biUnion S') Y) := by
      have hadj : ∀ u ∈ S' (Fin.last r),
          ∀ w ∈ Finset.univ \ (Finset.univ : Finset (Fin (r + 1))).biUnion S',
          (G₁.Adj u w ↔ G₂.Adj u w) := fun u hu w _ ↦ by
        have he_inc : s(u, w) ∈ incidentEdges (sphereTuplePrevBall (r + 1) S) :=
          ⟨u, Finset.mem_biUnion.mpr ⟨Fin.last r, Finset.mem_univ _, hu⟩, Sym2.mem_mk_left u w⟩
        simpa [he_inc, SimpleGraph.mem_edgeSet] using Set.ext_iff.mp hE s(u, w)
      simp only [bipartiteStepEvent, Set.mem_ofPred_eq]
      exact forall₂_congr fun w hw ↦ iff_congr Iff.rfl
        ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (hadj u hu w hw).mp h⟩,
          fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (hadj u hu w hw).mpr h⟩⟩
    conv_lhs => rw [eq_snoc_castSucc_last S, sphereTupleEvent_snoc v r S' Y hdisjY]
    conv_rhs => rw [eq_snoc_castSucc_last S, sphereTupleEvent_snoc v r S' Y hdisjY]
    exact and_congr (sphereTupleEvent_edgeSet_dep v r S' hpw' G₁ G₂ hE') hstep_iff

private lemma card_biUnion_of_validSphereTuple {V : Type*} [DecidableEq V]
    {v : V} {ℓ : ℕ → ℕ} {r : ℕ} {S : Fin (r + 1) → Finset V}
    (hS : isValidSphereTuple v ℓ r S) :
    ((Finset.univ : Finset (Fin (r + 1))).biUnion S).card = ∑ j ∈ Finset.range (r + 1), ℓ j := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1)))
      S := fun _ _ _ _ hne ↦ hS.2.2 hne
  rw [Finset.card_biUnion hdisj]; simp_rw [hS.2.1]; exact Fin.sum_univ_eq_sum_range ℓ (r + 1)

private lemma binomialRandom_real_sphereTupleEvent {V : Type*} [Fintype V]
    (v : V) (p : unitInterval) {ℓ : ℕ → ℕ} :
    ∀ (r : ℕ) {S : Fin (r + 1) → Finset V}, isValidSphereTuple v ℓ r S →
      (G(V, p)).real (sphereTupleEvent v r S) =
        ∏ t ∈ Finset.Icc 1 r,
          ((1 - (1 - (p : ℝ)) ^ (ℓ (t - 1))) ^ (ℓ t) *
            (1 - (p : ℝ)) ^ (ℓ (t - 1) * (Fintype.card V - ∑ j ∈ Finset.range (t + 1), ℓ j)))
  | 0, S, hS => by
    have huniv : sphereTupleEvent v 0 S = Set.univ := by
      ext G; simp only [sphereTupleEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro (i : Fin 1); rw [Fin.eq_zero i, Fin.val_zero, G.metricSphere_zero v, hS.1]; simp
    rw [huniv, probReal_univ]; simp
  | r + 1, S, hS => by
    classical
    let S' : Fin (r + 1) → Finset V := fun i ↦ S i.castSucc
    let Y : Finset V := S (Fin.last (r + 1))
    have hS' : isValidSphereTuple v ℓ r S' :=
      ⟨hS.1, fun i ↦ by simpa [S', Fin.val_castSucc] using hS.2.1 i.castSucc,
        fun _ _ hne ↦ hS.2.2 (Fin.castSucc_injective (r + 1) |>.ne hne)⟩
    let B := (Finset.univ : Finset (Fin (r + 1))).biUnion S'
    have hdisjY : Disjoint Y B := disjoint_last_biUnion_castSucc hS.2.2
    have hB_dep : ∀ G₁ G₂ : SimpleGraph V,
        G₁.edgeSet \ incidentEdges (sphereTuplePrevBall r S') =
          G₂.edgeSet \ incidentEdges (sphereTuplePrevBall r S') →
        (G₁ ∈ bipartiteStepEvent (S' (Fin.last r)) (Finset.univ \ B) Y ↔
          G₂ ∈ bipartiteStepEvent (S' (Fin.last r)) (Finset.univ \ B) Y) := by
      have hdisj_lp : Disjoint (S' (Fin.last r)) (sphereTuplePrevBall r S') := by
        cases r with
        | zero => simp [sphereTuplePrevBall]
        | succ r => exact disjoint_last_biUnion_castSucc hS'.2.2
      have hprev_sub : sphereTuplePrevBall r S' ⊆ B := sphereTuplePrevBall_castSucc_subset r S'
      intro G₁ G₂ hE
      have hadj : ∀ u ∈ S' (Fin.last r), ∀ w ∈ Finset.univ \ B, (G₁.Adj u w ↔ G₂.Adj u w) :=
        fun u hu w hw ↦ by
          have hnot : s(u, w) ∉ incidentEdges (sphereTuplePrevBall r S') := fun ⟨x, hx, hxe⟩ ↦ by
            rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · exact Finset.disjoint_left.mp hdisj_lp hu hx
            · exact (Finset.mem_sdiff.mp hw).2 (hprev_sub hx)
          simpa [hnot, SimpleGraph.mem_edgeSet] using Set.ext_iff.mp hE s(u, w)
      simp only [bipartiteStepEvent, Set.mem_ofPred_eq]
      exact forall₂_congr fun w hw ↦ iff_congr Iff.rfl
        ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (hadj u hu w hw).mp h⟩,
          fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (hadj u hu w hw).mpr h⟩⟩
    have hXR : Disjoint (S' (Fin.last r)) (Finset.univ \ B) :=
      Finset.disjoint_left.mpr fun x hx hd ↦
        (Finset.mem_sdiff.mp hd).2 (Finset.mem_biUnion.mpr ⟨Fin.last r, Finset.mem_univ _, hx⟩)
    have hY_sub : Y ⊆ Finset.univ \ B := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisjY hx⟩
    have hcard_last : (S' (Fin.last r)).card = ℓ r := by
      simpa [S', Fin.val_last] using hS'.2.1 (Fin.last r)
    have hcard_Y : Y.card = ℓ (r + 1) := by
      simpa [Y, Fin.val_last] using hS.2.1 (Fin.last (r + 1))
    have hcard_sdiff : ((Finset.univ \ B) \ Y).card =
        Fintype.card V - ∑ j ∈ Finset.range (r + 2), ℓ j := by
      have hsum_step := (Finset.sum_range_succ ℓ (r + 1)).symm
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hY_sub, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ B), Finset.card_univ,
        card_biUnion_of_validSphereTuple hS', hcard_Y, Nat.sub_sub, hsum_step]
    conv_lhs => rw [eq_snoc_castSucc_last S]
    rw [sphereTupleEvent_snoc v r S' Y hdisjY,
      binomialRandom_real_inter_eq_mul_of_edgeSet_indep p
        (incidentEdges (sphereTuplePrevBall r S'))
        (sphereTupleEvent_edgeSet_dep v r S' hS'.2.2) hB_dep,
      binomialRandom_real_sphereTupleEvent v p r hS',
      binomialRandom_real_bipartiteStepEvent p _ _ hXR hY_sub,
      hcard_last, hcard_Y, hcard_sdiff]
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), Nat.add_sub_cancel]; ring

private lemma sum_Icc_one_eq_sum_range_sub_one {ℓ : ℕ → ℕ} (hℓ0 : ℓ 0 = 1) (t : ℕ) :
    1 + ∑ j ∈ Finset.Icc 1 t, ℓ j = ∑ j ∈ Finset.range (t + 1), ℓ j := by
  have hr : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr, Finset.sum_insert (by simp), hℓ0]

private lemma card_validSphereTuples {V : Type*} [Fintype V]
    (v : V) {ℓ : ℕ → ℕ} (hℓ0 : ℓ 0 = 1) :
    ∀ (r : ℕ) (_ : 1 + ∑ t ∈ Finset.Icc 1 r, ℓ t ≤ Fintype.card V)
      [DecidablePred (isValidSphereTuple (V := V) v ℓ r)],
      (Finset.univ.filter (isValidSphereTuple (V := V) v ℓ r)).card =
        ∏ t ∈ Finset.Icc 1 r, (Fintype.card V - ∑ j ∈ Finset.range t, ℓ j).choose (ℓ t)
  | 0, _, _ => by
    classical
    have heq : Finset.univ.filter (isValidSphereTuple (V := V) v ℓ 0) = {fun _ ↦ {v}} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        isValidSphereTuple]
      refine ⟨fun h ↦ funext fun (i : Fin 1) ↦ by rw [Fin.eq_zero i]; exact h.1, fun h ↦ ?_⟩
      subst h
      exact ⟨rfl, fun (i : Fin 1) ↦ by rw [Fin.eq_zero i]; simp [hℓ0],
        fun (i : Fin 1) (j : Fin 1) hne ↦
          False.elim (hne ((Fin.eq_zero i).trans (Fin.eq_zero j).symm))⟩
    rw [heq, Finset.card_singleton]; simp
  | r + 1, hcard, _ => by
    classical
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcard' : 1 + ∑ t ∈ Finset.Icc 1 r, ℓ t ≤ Fintype.card V := by
      rw [hIcc, Finset.sum_insert (by simp)] at hcard; omega
    let T_prev := Finset.univ.filter (isValidSphereTuple (V := V) v ℓ r)
    let nextChoices : (Fin (r + 1) → Finset V) → Finset (Finset V) := fun S' ↦
      (Finset.univ \ (Finset.univ : Finset (Fin (r + 1))).biUnion S').powersetCard (ℓ (r + 1))
    let T_pairs : Finset ((Fin (r + 1) → Finset V) × Finset V) :=
      T_prev.biUnion (fun S' ↦ (nextChoices S').image (fun Y ↦ (S', Y)))
    let T_curr := Finset.univ.filter (isValidSphereTuple (V := V) v ℓ (r + 1))
    have hbij : T_curr.card = T_pairs.card := by
      refine Finset.card_bij (fun S _ ↦ (fun i ↦ S i.castSucc, S (Fin.last (r + 1))))
        (fun S hS ↦ ?_) (fun S₁ _ S₂ _ heq ↦ ?_) (fun ⟨S', Y⟩ hSY ↦ ?_)
      · have hS' := (Finset.mem_filter.mp hS).2
        have hprev : (fun i : Fin (r + 1) ↦ S i.castSucc) ∈ T_prev :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'.1,
            fun i ↦ by simpa [Fin.val_castSucc] using hS'.2.1 i.castSucc,
            fun _ _ hne ↦ hS'.2.2 (Fin.castSucc_injective (r + 1) |>.ne hne)⟩
        refine Finset.mem_biUnion.mpr ⟨_, hprev, Finset.mem_image.mpr ⟨S (Fin.last (r + 1)),
          Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, rfl⟩⟩
        · intro x hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hmem ↦ ?_⟩
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hmem
          exact Finset.disjoint_left.mp (hS'.2.2 (Fin.castSucc_lt_last i).ne') hx hxi
        · simpa [Fin.val_last] using hS'.2.1 (Fin.last (r + 1))
      · obtain ⟨hprev_eq, hlast_eq⟩ := Prod.mk.inj heq
        funext i; exact Fin.lastCases hlast_eq (fun j ↦ congrFun hprev_eq j) i
      · obtain ⟨S₀, hS₀, himg⟩ := Finset.mem_biUnion.mp hSY
        obtain ⟨Y₀, hY₀, hpair⟩ := Finset.mem_image.mp himg
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hS'_val := (Finset.mem_filter.mp hS₀).2
        obtain ⟨hY_sub, hY_card⟩ := Finset.mem_powersetCard.mp hY₀
        let S : Fin (r + 2) → Finset V := Fin.snoc (α := fun _ ↦ Finset V) S₀ Y₀
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · change Fin.snoc (α := fun _ ↦ Finset V) S₀ Y₀ (0 : Fin (r + 1)).castSucc = {v}
          rw [Fin.snoc_castSucc]; exact hS'_val.1
        · intro i
          exact Fin.lastCases (by simpa [S, Fin.snoc_last, Fin.val_last] using hY_card)
            (fun j ↦ by simpa [S, Fin.snoc_castSucc, Fin.val_castSucc] using hS'_val.2.1 j) i
        · intro i j
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
            intro hne
          · exact False.elim (hne rfl)
          · simp only [S, Fin.snoc_last, Fin.snoc_castSucc]
            exact Finset.disjoint_left.mpr fun x hxY hxj ↦
              (Finset.mem_sdiff.mp (hY_sub hxY)).2
                (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hxj⟩)
          · simp only [S, Fin.snoc_last, Fin.snoc_castSucc]
            exact Finset.disjoint_right.mpr fun x hxY hxi ↦
              (Finset.mem_sdiff.mp (hY_sub hxY)).2
                (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hxi⟩)
          · simp only [S, Fin.snoc_castSucc]
            exact hS'_val.2.2 fun h ↦ hne (congrArg Fin.castSucc h)
        · exact Prod.ext (funext fun i ↦ by simp [S, Fin.snoc_castSucc])
            (by simp [S, Fin.snoc_last])
    have hdisj_pairs : Set.PairwiseDisjoint (↑T_prev : Set (Fin (r + 1) → Finset V))
        (fun S' ↦ (nextChoices S').image (fun Y ↦ (S', Y))) := fun _ _ _ _ hne ↦
      Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
        exact hne (Prod.mk.inj heq).1.symm
    have hnext_card : ∀ S' ∈ T_prev, ((nextChoices S').image (fun Y ↦ (S', Y))).card =
        (Fintype.card V - ∑ j ∈ Finset.range (r + 1), ℓ j).choose (ℓ (r + 1)) := fun S' hS' ↦ by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
        Finset.card_powersetCard, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
        card_biUnion_of_validSphereTuple (Finset.mem_filter.mp hS').2]
    change T_curr.card = _
    rw [hbij, Finset.card_biUnion hdisj_pairs, Finset.sum_congr rfl hnext_card, Finset.sum_const,
      smul_eq_mul, card_validSphereTuples v hℓ0 r hcard', hIcc, Finset.prod_insert (by simp),
      mul_comm]

/-- **Exact BFS sphere-profile probability formula in `G(V, p)`**: for any vertex `v`, edge
probability `p`, radius `r`, and profile `ℓ` with `ℓ 0 = 1` and `1 + ∑_{t=1}^r ℓ_t ≤ |V|`, the
probability that `sphereSize G v t = ℓ t` for all `1 ≤ t ≤ r` factors into exact conditional
binomial sphere-exploration transitions. -/
theorem binomialRandom_real_forall_sphereSize_eq {V : Type*} [Fintype V] (v : V)
    (p : unitInterval) (r : ℕ) {ℓ : ℕ → ℕ} (hℓ0 : ℓ 0 = 1)
    (hcard : 1 + ∑ t ∈ Finset.Icc 1 r, ℓ t ≤ Fintype.card V) :
    (G(V, p)).real {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r, sphereSize G v t = ℓ t} =
      ∏ t ∈ Finset.Icc 1 r,
        (((Fintype.card V - ∑ j ∈ Finset.range t, ℓ j).choose (ℓ t) : ℝ) *
          (1 - (1 - (p : ℝ)) ^ (ℓ (t - 1))) ^ (ℓ t) *
          (1 - (p : ℝ)) ^ (ℓ (t - 1) * (Fintype.card V - ∑ j ∈ Finset.range (t + 1), ℓ j))) := by
  classical
  let T := Finset.univ.filter (isValidSphereTuple (V := V) v ℓ r)
  have hpart : {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r, sphereSize G v t = ℓ t} =
      ⋃ S ∈ T, sphereTupleEvent v r S := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, sphereTupleEvent]
    constructor
    · intro hG
      let S_G : Fin (r + 1) → Finset V := fun i ↦ (G.metricSphere v i.val).toFinset
      refine ⟨S_G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, fun i ↦ by simp [S_G]⟩
      · change (G.metricSphere v 0).toFinset = {v}
        ext x; simp
      · intro i
        by_cases hi0 : i.val = 0
        · simp [S_G, hi0, hℓ0]
        · have hmem : i.val ∈ Finset.Icc 1 r :=
            Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hi0, Nat.lt_succ_iff.mp i.isLt⟩
          rw [← hG i.val hmem, sphereSize_def, ← Set.ncard_coe_finset (S_G i), Set.coe_toFinset]
      · intro i j hne
        refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
        rw [Set.mem_toFinset, mem_metricSphere_iff] at hxi hxj
        exact hne (Fin.ext (Nat.cast_injective (hxi.symm.trans hxj)))
    · rintro ⟨S, hS, hGS⟩ t ht
      obtain ⟨_, htr⟩ := Finset.mem_Icc.mp ht
      let i : Fin (r + 1) := ⟨t, Nat.lt_succ_of_le htr⟩
      rw [sphereSize_def, hGS i, Set.ncard_coe_finset]
      exact (Finset.mem_filter.mp hS).2.2.1 i
  have hdisj : Set.PairwiseDisjoint (↑T : Set (Fin (r + 1) → Finset V))
      (sphereTupleEvent v r) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (funext fun i ↦ Finset.coe_injective ((h₁ i).symm.trans (h₂ i)))
  rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ S ∈ T, (G(V, p)).real (sphereTupleEvent v r S) =
      ∏ t ∈ Finset.Icc 1 r,
        ((1 - (1 - (p : ℝ)) ^ (ℓ (t - 1))) ^ (ℓ t) *
          (1 - (p : ℝ)) ^ (ℓ (t - 1) * (Fintype.card V - ∑ j ∈ Finset.range (t + 1), ℓ j))) :=
    fun S hS ↦ binomialRandom_real_sphereTupleEvent v p r (Finset.mem_filter.mp hS).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_validSphereTuples v hℓ0 r hcard, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- If `1 + ∑_{t=1}^r ℓ_t > |V|`, the sphere-profile event is empty and has probability `0`. -/
theorem binomialRandom_real_forall_sphereSize_eq_zero_of_lt {V : Type*} [Fintype V] (v : V)
    (p : unitInterval) (r : ℕ) {ℓ : ℕ → ℕ}
    (hlt : Fintype.card V < 1 + ∑ t ∈ Finset.Icc 1 r, ℓ t) :
    (G(V, p)).real {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r, sphereSize G v t = ℓ t} = 0 := by
  have hempty : {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r, sphereSize G v t = ℓ t} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro G hG
    have hball : (G.metricBall v r).ncard = 1 + ∑ t ∈ Finset.Icc 1 r, ℓ t :=
      (ncard_metricBall_eq_one_add_sum_sphereSize G v r).trans
        (congrArg (1 + ·) (Finset.sum_congr rfl hG))
    have hle : (G.metricBall v r).ncard ≤ Fintype.card V := by
      calc (G.metricBall v r).ncard ≤ (Set.univ : Set V).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  rw [hempty, measureReal_empty]

/-- If `ℓ_t = 0` while `0 < ℓ_{t+1}` for some `1 ≤ t ≤ r - 1`, the sphere-profile event is empty
and has probability `0`. -/
theorem binomialRandom_real_forall_sphereSize_eq_zero_of_zero_succ {V : Type*} [Finite V]
    (v : V) (p : unitInterval) (r : ℕ) {ℓ : ℕ → ℕ}
    (h : ∃ t ∈ Finset.Icc 1 (r - 1), ℓ t = 0 ∧ 0 < ℓ (t + 1)) :
    (G(V, p)).real {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r, sphereSize G v t = ℓ t} = 0 := by
  obtain ⟨t, ht, ht0, ht1⟩ := h
  obtain ⟨ht_ge, ht_le⟩ := Finset.mem_Icc.mp ht
  have hempty : {G : SimpleGraph V | ∀ s ∈ Finset.Icc 1 r, sphereSize G v s = ℓ s} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro G hG
    have ht_mem : t ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨ht_ge, by omega⟩
    have ht1_mem : t + 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨w, hw⟩ : (G.metricSphere v (t + 1)).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [← sphereSize_def, hG (t + 1) ht1_mem]; omega)
    obtain ⟨_, u, hu, _⟩ := (mem_metricSphere_succ_iff G v w t).mp hw
    have hpos : 0 < sphereSize G v t :=
      sphereSize_def G v t ▸ (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu⟩
    rw [hG t ht_mem] at hpos; omega
  rw [hempty, measureReal_empty]

/-! ### 5. Exponential upper and lower bounds on sphere-profile and degree probabilities -/

private lemma choose_le_pow_div_factorial {R N : ℕ} (hRN : R ≤ N) (m : ℕ) :
    (R.choose m : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) := by
  have hnat : R.choose m * m.factorial ≤ N ^ m := by
    calc R.choose m * m.factorial = R.descFactorial m :=
          (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose R m).symm
      _ ≤ R ^ m := Nat.descFactorial_le_pow R m
      _ ≤ N ^ m := Nat.pow_le_pow_left hRN m
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mpr (by exact_mod_cast hnat)

private lemma one_sub_pow_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (1 - x) ^ k ≤ (k : ℝ) * x
  | 0 => by simp
  | k + 1 => by
    have hpow : (1 - x) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have ih := one_sub_pow_one_sub_le hx0 hx1 k
    have hstep : 1 - (1 - x) ^ (k + 1) = (1 - (1 - x) ^ k) + x * (1 - x) ^ k := by
      rw [pow_succ]; ring
    rw [hstep, Nat.cast_add, Nat.cast_one]; nlinarith

private lemma inv_factorial_le_exp_div_pow {m : ℕ} (hm : 1 ≤ m) :
    ((m.factorial : ℝ))⁻¹ ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hexp : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
    have he1 : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by simp
    exact he1 ▸ Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  rw [div_pow, inv_eq_one_div, div_le_div_iff₀ hfac_pos (pow_pos hm_pos m), one_mul]
  exact (div_le_iff₀ hfac_pos).mp hexp

/-- **Finite-`n` exponential upper bound on a valid BFS sphere profile**: for `1 ≤ |V|`, `0 < c`,
`p ≤ c / |V|`, and any profile `ℓ` with `ℓ 0 = 1`, `∑_{t=1}^r ℓ_t = d`, and no positive sphere
size following a zero sphere size, the sphere-profile probability is bounded above by
`exp (d * log (e * c) - ∑_{t=1}^r ℓ_t * log (ℓ_t / ℓ_{t-1}))`. -/
theorem binomialRandom_real_forall_sphereSize_le_exp {V : Type*} [Fintype V]
    (hV : 1 ≤ Fintype.card V) (v : V) (p : unitInterval) {c : ℝ} (hc : 0 < c)
    (hp : (p : ℝ) ≤ c / (Fintype.card V : ℝ)) {r d : ℕ} {ℓ : ℕ → ℕ}
    (hℓ0 : ℓ 0 = 1) (hsum : ∑ t ∈ Finset.Icc 1 r, ℓ t = d)
    (hvalid : ∀ t ∈ Finset.Icc 1 (r - 1), ℓ t = 0 → ℓ (t + 1) = 0) :
    (G(V, p)).real {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r, sphereSize G v t = ℓ t} ≤
      Real.exp ((d : ℝ) * Real.log (Real.exp 1 * c) -
        ∑ t ∈ Finset.Icc 1 r, (ℓ t : ℝ) * Real.log ((ℓ t : ℝ) / (ℓ (t - 1) : ℝ))) := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  by_cases hcard : 1 + ∑ t ∈ Finset.Icc 1 r, ℓ t ≤ Fintype.card V
  · rw [binomialRandom_real_forall_sphereSize_eq v p r hℓ0 hcard]
    have hexp_eq : Real.exp ((d : ℝ) * Real.log (Real.exp 1 * c) -
        ∑ t ∈ Finset.Icc 1 r, (ℓ t : ℝ) * Real.log ((ℓ t : ℝ) / (ℓ (t - 1) : ℝ))) =
        ∏ t ∈ Finset.Icc 1 r, Real.exp ((ℓ t : ℝ) * Real.log (Real.exp 1 * c) -
          (ℓ t : ℝ) * Real.log ((ℓ t : ℝ) / (ℓ (t - 1) : ℝ))) := by
      rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, hsum]
    rw [hexp_eq]; refine Finset.prod_le_prod₀ (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have h1mp : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
      have h1mp_pow : (1 - (p : ℝ)) ^ (ℓ (t - 1)) ≤ 1 := pow_le_one₀ h1mp (by linarith [p.2.1])
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
        (pow_nonneg h1mp _)
    · rcases Nat.eq_zero_or_pos (ℓ t) with hlt0 | hlt_pos
      · rw [hlt0]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero,
          zero_mul, sub_zero, Real.exp_zero]
        exact pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])
      · have hprev_pos : 1 ≤ ℓ (t - 1) := by
          obtain ⟨ht1, htr⟩ := Finset.mem_Icc.mp ht
          by_cases ht_eq1 : t = 1
          · subst ht_eq1; simp [hℓ0]
          · by_contra hnot
            have hsucc0 := hvalid (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
            rw [show t - 1 + 1 = t by omega] at hsucc0; omega
        set m := ℓ t; set k := ℓ (t - 1)
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hlt_pos
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hprev_pos
        have hchoose := choose_le_pow_div_factorial
          (Nat.sub_le (Fintype.card V) (∑ j ∈ Finset.range t, ℓ j)) m
        have hbern : 1 - (1 - (p : ℝ)) ^ k ≤ (k : ℝ) * c / (Fintype.card V : ℝ) :=
          (one_sub_pow_one_sub_le p.2.1 p.2.2 k).trans
            ((mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg k)).trans_eq (mul_div_assoc _ _ _).symm)
        have hbern_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ k :=
          sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))
        have hrem : (1 - (p : ℝ)) ^ (k * (Fintype.card V - ∑ j ∈ Finset.range (t + 1), ℓ j)) ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])
        have hprod1 := (mul_le_mul_of_nonneg_left hrem
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbern_nn m))).trans
          ((mul_one _).le.trans (mul_le_mul hchoose (pow_le_pow_left₀ hbern_nn hbern m)
            (pow_nonneg hbern_nn m) (div_nonneg (pow_nonneg hN_pos.le m) (Nat.cast_nonneg _))))
        have hcancel : ((Fintype.card V : ℝ) ^ m / (m.factorial : ℝ)) *
            ((k : ℝ) * c / (Fintype.card V : ℝ)) ^ m =
            ((m.factorial : ℝ))⁻¹ * ((k : ℝ) * c) ^ m := by
          have hNpow : (Fintype.card V : ℝ) ^ m ≠ 0 := pow_ne_zero m hN_pos.ne'
          rw [div_pow]; field_simp [hNpow]
        have hstirling : ((m.factorial : ℝ))⁻¹ * ((k : ℝ) * c) ^ m ≤
            ((Real.exp 1 * c) / ((m : ℝ) / (k : ℝ))) ^ m :=
          (mul_le_mul_of_nonneg_right (inv_factorial_le_exp_div_pow hlt_pos)
            (pow_nonneg (mul_nonneg hk_pos.le hc.le) m)).trans_eq <|
            (mul_pow _ _ m).symm.trans (by congr 1; field_simp [hm_pos.ne', hk_pos.ne'])
        have hpos_ec : 0 < Real.exp 1 * c := mul_pos (Real.exp_pos 1) hc
        have hpos_mk : 0 < (m : ℝ) / (k : ℝ) := div_pos hm_pos hk_pos
        have hrhs_eq : ((Real.exp 1 * c) / ((m : ℝ) / (k : ℝ))) ^ m = Real.exp
            ((m : ℝ) * Real.log (Real.exp 1 * c) - (m : ℝ) * Real.log ((m : ℝ) / (k : ℝ))) := by
          rw [← Real.exp_log (div_pos hpos_ec hpos_mk), ← Real.exp_nat_mul,
            Real.log_div hpos_ec.ne' hpos_mk.ne', mul_sub]
        exact hprod1.trans (hcancel.le.trans (hstirling.trans hrhs_eq.le))
  · rw [binomialRandom_real_forall_sphereSize_eq_zero_of_lt v p r (lt_of_not_ge hcard)]
    exact (Real.exp_pos _).le

private def extendFinProfile {r d : ℕ} (f : Fin r → Fin (d + 1)) : ℕ → ℕ
  | 0 => 1
  | t + 1 => if ht : t < r then (f ⟨t, ht⟩).val else 0

private lemma sum_extendFinProfile {r d : ℕ} (f : Fin r → Fin (d + 1)) :
    ∑ t ∈ Finset.Icc 1 r, extendFinProfile f t = ∑ i : Fin r, (f i).val := by
  refine Finset.sum_bij (fun t ht ↦ ⟨t - 1, by obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun t₁ ht₁ t₂ ht₂ heq ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht₂
      have hv := congrArg Fin.val heq; dsimp only at hv; omega)
    (fun i _ ↦ ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
    (fun t ht ↦ ?_)
  obtain ⟨ht1, htr⟩ := Finset.mem_Icc.mp ht
  cases t with
  | zero => omega
  | succ s => simp [extendFinProfile, show s < r by omega]

/-- **Degree-`d` upper bound in `G.graphPower r`**: if every valid BFS sphere profile summing to
`d` has entropy sum `∑_{t=1}^r ℓ_t log (ℓ_t / ℓ_{t-1}) ≥ B`, then for `1 ≤ |V|`, `0 < c`, and
`p ≤ c / |V|`, `P(|N_{G^r}(v)| = d) ≤ (d + 1)^r * exp (d * log (e * c) - B)`. -/
theorem binomialRandom_real_ncard_neighborSet_graphPower_eq_le {V : Type*} [Fintype V]
    (hV : 1 ≤ Fintype.card V) (v : V) (p : unitInterval) {c : ℝ} (hc : 0 < c)
    (hp : (p : ℝ) ≤ c / (Fintype.card V : ℝ)) {r d : ℕ} {B : ℝ}
    (hB : ∀ ℓ : ℕ → ℕ, ℓ 0 = 1 → ∑ t ∈ Finset.Icc 1 r, ℓ t = d →
      (∀ t ∈ Finset.Icc 1 (r - 1), ℓ t = 0 → ℓ (t + 1) = 0) →
      B ≤ ∑ t ∈ Finset.Icc 1 r, (ℓ t : ℝ) * Real.log ((ℓ t : ℝ) / (ℓ (t - 1) : ℝ))) :
    (G(V, p)).real {G : SimpleGraph V | ((G.graphPower r).neighborSet v).ncard = d} ≤
      ((d + 1 : ℕ) : ℝ) ^ r * Real.exp ((d : ℝ) * Real.log (Real.exp 1 * c) - B) := by
  let F : Finset (Fin r → Fin (d + 1)) :=
    Finset.univ.filter (fun f ↦ ∑ i : Fin r, (f i).val = d)
  have hsub : {G : SimpleGraph V | ((G.graphPower r).neighborSet v).ncard = d} ⊆
      ⋃ f ∈ F, {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r,
        sphereSize G v t = extendFinProfile f t} := by
    intro G hG
    rw [Set.mem_ofPred_eq, ncard_neighborSet_graphPower_eq_sum_sphereSize] at hG
    have hle_d : ∀ i : Fin r, sphereSize G v (i.val + 1) < d + 1 := fun i ↦ by
      have hle := Finset.single_le_sum (f := fun t ↦ sphereSize G v t) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : i.val + 1 ∈ Finset.Icc 1 r)
      omega
    let fG : Fin r → Fin (d + 1) := fun i ↦ ⟨sphereSize G v (i.val + 1), hle_d i⟩
    have hpt : ∀ t ∈ Finset.Icc 1 r, sphereSize G v t = extendFinProfile fG t := fun t ht ↦ by
      obtain ⟨ht1, htr⟩ := Finset.mem_Icc.mp ht
      cases t with
      | zero => omega
      | succ s => simp [extendFinProfile, show s < r by omega, fG]
    have hfG_sum : ∑ i : Fin r, (fG i).val = d := (sum_extendFinProfile fG).symm.trans
      ((Finset.sum_congr rfl fun t ht ↦ (hpt t ht).symm).trans hG)
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ fG, hfG_sum⟩) hpt
  have hterm : ∀ f ∈ F,
      (G(V, p)).real {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r,
        sphereSize G v t = extendFinProfile f t} ≤
      Real.exp ((d : ℝ) * Real.log (Real.exp 1 * c) - B) := fun f hf ↦ by
    let ℓ := extendFinProfile f
    have hsum : ∑ t ∈ Finset.Icc 1 r, ℓ t = d :=
      (sum_extendFinProfile f).trans (Finset.mem_filter.mp hf).2
    by_cases hval : ∀ t ∈ Finset.Icc 1 (r - 1), ℓ t = 0 → ℓ (t + 1) = 0
    · exact (binomialRandom_real_forall_sphereSize_le_exp hV v p hc hp rfl hsum hval).trans
        (Real.exp_le_exp.mpr (sub_le_sub_left (hB ℓ rfl hsum hval) _))
    · push Not at hval; obtain ⟨t, ht, ht0, hne⟩ := hval
      rw [binomialRandom_real_forall_sphereSize_eq_zero_of_zero_succ v p r
        ⟨t, ht, ht0, Nat.pos_of_ne_zero hne⟩]
      exact (Real.exp_pos _).le
  have hcardF : (F.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ r := by
    exact_mod_cast (Finset.card_le_card (Finset.subset_univ F)).trans_eq (by simp)
  calc (G(V, p)).real {G : SimpleGraph V | ((G.graphPower r).neighborSet v).ncard = d}
      ≤ (G(V, p)).real (⋃ f ∈ F, {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r,
          sphereSize G v t = extendFinProfile f t}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ f ∈ F, (G(V, p)).real {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r,
          sphereSize G v t = extendFinProfile f t} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _f ∈ F, Real.exp ((d : ℝ) * Real.log (Real.exp 1 * c) - B) := Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * Real.exp ((d : ℝ) * Real.log (Real.exp 1 * c) - B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d + 1 : ℕ) : ℝ) ^ r * Real.exp ((d : ℝ) * Real.log (Real.exp 1 * c) - B) :=
        mul_le_mul_of_nonneg_right hcardF (Real.exp_pos _).le

private lemma half_mul_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hpos : 0 < 1 + x := by linarith
  have hexp_neg : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp x])
  have hmul : (x / 2) * (1 + x) ≤ (1 - (1 + x)⁻¹) * (1 + x) := by
    rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']; nlinarith
  linarith [le_of_mul_le_mul_right hmul hpos]

private lemma exp_neg_two_mul_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy_half : y ≤ 1 / 2) :
    Real.exp (-2 * y) ≤ 1 - y := by
  have hpos : 0 < 1 + 2 * y := by linarith
  have hexp_neg : Real.exp (-2 * y) ≤ (1 + 2 * y)⁻¹ := by
    rw [show -2 * y = -(2 * y) by ring, Real.exp_neg]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (2 * y)])
  have hmul : (1 + 2 * y)⁻¹ * (1 + 2 * y) ≤ (1 - y) * (1 + 2 * y) := by
    rw [inv_mul_cancel₀ hpos.ne']; nlinarith
  exact hexp_neg.trans (le_of_mul_le_mul_right hmul hpos)

private lemma choose_ge_half_pow_div_self_pow {R m N : ℕ} (hm : 1 ≤ m)
    (hRm : N ≤ 2 * (R - m)) : ((N : ℝ) / (2 * (m : ℝ))) ^ m ≤ (R.choose m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hdesc : ((N : ℝ) / 2) ^ m ≤ (R.descFactorial m : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show ((N : ℝ) / 2) ^ m = ∏ _i ∈ Finset.range m, ((N : ℝ) / 2) by
        rw [Finset.prod_const, Finset.card_range]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    have hreal : (N : ℝ) ≤ 2 * ((R - i : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ 2 * (R - i) by omega)
    linarith
  have hfac_le : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hchoose_eq : (R.descFactorial m : ℝ) = (m.factorial : ℝ) * (R.choose m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose R m
  calc ((N : ℝ) / (2 * (m : ℝ))) ^ m
      = ((N : ℝ) / 2) ^ m / (m : ℝ) ^ m := by rw [div_pow, div_pow, mul_pow, div_div]
    _ ≤ ((N : ℝ) / 2) ^ m / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_le
    _ ≤ ((m.factorial : ℝ) * (R.choose m : ℝ)) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right (hchoose_eq ▸ hdesc) hfac_pos.le
    _ = (R.choose m : ℝ) := mul_div_cancel_left₀ _ hfac_pos.ne'

/-- **Finite-`n` exponential lower bound on a strictly positive BFS sphere profile**: for `0 < c`,
`p = c / |V| ≤ 1 / 2`, `1 ≤ r`, `2 * (1 + d) ≤ |V|`, `c * (1 + d) ≤ |V|`, and any profile `ℓ`
with `ℓ 0 = 1`, `∑_{t=1}^r ℓ_t = d`, and `1 ≤ ℓ_t` for all `1 ≤ t ≤ r`,
`exp (d * log (c / 4) - 2 * c * (1 + d - ℓ_r) - ∑_{t=1}^r ℓ_t * log (ℓ_t / ℓ_{t-1})) ≤
  P(∀ t ∈ [1, r], sphereSize G v t = ℓ_t)`. -/
theorem binomialRandom_real_forall_sphereSize_ge_exp {V : Type*} [Fintype V] (v : V)
    (p : unitInterval) {c : ℝ} (hc : 0 < c)
    (hp : (p : ℝ) = c / (Fintype.card V : ℝ)) (hp_half : (p : ℝ) ≤ 1 / 2)
    {r d : ℕ} (hr : 1 ≤ r) {ℓ : ℕ → ℕ} (hℓ0 : ℓ 0 = 1)
    (hsum : ∑ t ∈ Finset.Icc 1 r, ℓ t = d) (hpos : ∀ t ∈ Finset.Icc 1 r, 1 ≤ ℓ t)
    (hcard : 2 * (1 + d) ≤ Fintype.card V)
    (hcd : c * (1 + (d : ℝ)) ≤ (Fintype.card V : ℝ)) :
    Real.exp ((d : ℝ) * Real.log (c / 4) - 2 * c * (1 + (d : ℝ) - (ℓ r : ℝ)) -
      ∑ t ∈ Finset.Icc 1 r, (ℓ t : ℝ) * Real.log ((ℓ t : ℝ) / (ℓ (t - 1) : ℝ))) ≤
      (G(V, p)).real {G : SimpleGraph V | ∀ t ∈ Finset.Icc 1 r, sphereSize G v t = ℓ t} := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [binomialRandom_real_forall_sphereSize_eq v p r hℓ0 (by omega)]
  have hr_le_d : ℓ r ≤ d :=
    hsum ▸ Finset.single_le_sum (f := ℓ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
  have hsum_prev : ∑ t ∈ Finset.Icc 1 r, (ℓ (t - 1) : ℝ) = 1 + (d : ℝ) - (ℓ r : ℝ) := by
    have hbij : ∑ t ∈ Finset.Icc 1 r, ℓ (t - 1) = ∑ j ∈ Finset.range r, ℓ j :=
      Finset.sum_bij (fun t _ ↦ t - 1)
        (fun t ht ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht; rw [Finset.mem_range]; omega)
        (fun t₁ ht₁ t₂ ht₂ (heq : t₁ - 1 = t₂ - 1) ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
          Nat.add_sub_cancel j 1⟩)
        (fun _ _ ↦ rfl)
    have hnat : ∑ t ∈ Finset.Icc 1 r, ℓ (t - 1) = 1 + d - ℓ r := by
      have hr_full := (sum_Icc_one_eq_sum_range_sub_one hℓ0 r).symm.trans (by rw [hsum])
      rw [Finset.sum_range_succ] at hr_full; omega
    rw [← Nat.cast_sum, hnat, Nat.cast_sub (hr_le_d.trans (Nat.le_add_left d 1)), Nat.cast_add,
      Nat.cast_one]
  have hexp_eq :
      Real.exp ((d : ℝ) * Real.log (c / 4) - 2 * c * (1 + (d : ℝ) - (ℓ r : ℝ)) -
          ∑ t ∈ Finset.Icc 1 r, (ℓ t : ℝ) * Real.log ((ℓ t : ℝ) / (ℓ (t - 1) : ℝ))) =
        ∏ t ∈ Finset.Icc 1 r,
          Real.exp ((ℓ t : ℝ) * Real.log (c / 4) - 2 * c * (ℓ (t - 1) : ℝ) -
            (ℓ t : ℝ) * Real.log ((ℓ t : ℝ) / (ℓ (t - 1) : ℝ))) := by
    rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Nat.cast_sum, hsum, hsum_prev]
  rw [hexp_eq]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun t ht ↦ ?_
  obtain ⟨ht1, htr⟩ := Finset.mem_Icc.mp ht
  set m := ℓ t; set k := ℓ (t - 1)
  have hm1 : 1 ≤ m := hpos t ht
  have hk1 : 1 ≤ k := by
    by_cases ht_eq1 : t = 1
    · subst ht_eq1; simp [k, hℓ0]
    · exact hpos (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hpart_sum : ∑ j ∈ Finset.range (t + 1), ℓ j ≤ 1 + d := by
    rw [← sum_Icc_one_eq_sum_range_sub_one hℓ0 t, ← hsum]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right htr)) 1
  have hA := choose_ge_half_pow_div_self_pow (R := n - ∑ j ∈ Finset.range t, ℓ j) (N := n) hm1
    (by have hsplit := Finset.sum_range_succ ℓ t; omega)
  have hk_le : k ≤ 1 + d := by
    by_cases ht_eq1 : t = 1
    · subst ht_eq1; simp [k, hℓ0]
    · have hle := Finset.single_le_sum (f := ℓ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : t - 1 ∈ Finset.Icc 1 r)
      omega
  have hkp_le_one : (k : ℝ) * (p : ℝ) ≤ 1 := by
    rw [hp]
    have hkr : (k : ℝ) ≤ 1 + (d : ℝ) := by exact_mod_cast hk_le
    calc (k : ℝ) * (c / (n : ℝ)) = c * (k : ℝ) / (n : ℝ) := by ring
      _ ≤ c * (1 + (d : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkr hc.le) hn_pos.le
      _ ≤ 1 := (div_le_one hn_pos).mpr hcd
  have hB_single : (k : ℝ) * c / (2 * (n : ℝ)) ≤ 1 - (1 - (p : ℝ)) ^ k := by
    have h1mp_exp : (1 - (p : ℝ)) ^ k ≤ Real.exp (-((k : ℝ) * (p : ℝ))) := by
      calc (1 - (p : ℝ)) ^ k ≤ (Real.exp (-(p : ℝ))) ^ k :=
            pow_le_pow_left₀ (sub_nonneg.mpr p.2.2)
              (by linarith [Real.add_one_le_exp (-(p : ℝ))]) k
        _ = Real.exp (-((k : ℝ) * (p : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
    have hhalf := half_mul_le_one_sub_exp_neg (mul_nonneg hk_pos.le p.2.1) hkp_le_one
    have hrew : ((k : ℝ) * (p : ℝ)) / 2 = (k : ℝ) * c / (2 * (n : ℝ)) := by rw [hp]; ring
    linarith
  have hB : ((k : ℝ) * c / (2 * (n : ℝ))) ^ m ≤ (1 - (1 - (p : ℝ)) ^ k) ^ m :=
    pow_le_pow_left₀ (div_nonneg (mul_nonneg hk_pos.le hc.le) (by positivity)) hB_single m
  have hC : Real.exp (-2 * c * (k : ℝ)) ≤
      (1 - (p : ℝ)) ^ (k * (n - ∑ j ∈ Finset.range (t + 1), ℓ j)) := by
    have hexp_le := exp_neg_two_mul_le_one_sub p.2.1 hp_half
    have hpow_mono := pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])
      (Nat.mul_le_mul_left k (Nat.sub_le n (∑ j ∈ Finset.range (t + 1), ℓ j)))
    have heq : Real.exp (-2 * c * (k : ℝ)) = (Real.exp (-2 * (p : ℝ))) ^ (k * n) := by
      rw [← Real.exp_nat_mul, Nat.cast_mul, hp]; congr 1; field_simp [hn_pos.ne']
    exact (heq ▸ pow_le_pow_left₀ (Real.exp_pos _).le hexp_le (k * n)).trans hpow_mono
  have hAB : ((c / 4) / ((m : ℝ) / (k : ℝ))) ^ m ≤
      ((n - ∑ j ∈ Finset.range t, ℓ j).choose m : ℝ) * (1 - (1 - (p : ℝ)) ^ k) ^ m := by
    have halg : ((c / 4) / ((m : ℝ) / (k : ℝ))) ^ m =
        ((n : ℝ) / (2 * (m : ℝ))) ^ m * ((k : ℝ) * c / (2 * (n : ℝ))) ^ m := by
      rw [← mul_pow]; congr 1; field_simp [hn_pos.ne', hm_pos.ne', hk_pos.ne']; ring
    exact halg ▸ mul_le_mul hA hB
      (pow_nonneg (div_nonneg (mul_nonneg hk_pos.le hc.le) (by positivity)) m) (Nat.cast_nonneg _)
  have hc4 : 0 < c / 4 := by linarith
  have hmk : 0 < (m : ℝ) / (k : ℝ) := div_pos hm_pos hk_pos
  have hexp_AB :
      Real.exp ((m : ℝ) * Real.log (c / 4) - (m : ℝ) * Real.log ((m : ℝ) / (k : ℝ))) =
        ((c / 4) / ((m : ℝ) / (k : ℝ))) ^ m := by
    rw [← mul_sub, ← Real.log_div hc4.ne' hmk.ne', Real.exp_nat_mul,
      Real.exp_log (div_pos hc4 hmk)]
  calc Real.exp ((m : ℝ) * Real.log (c / 4) - 2 * c * (k : ℝ) -
          (m : ℝ) * Real.log ((m : ℝ) / (k : ℝ)))
      = ((c / 4) / ((m : ℝ) / (k : ℝ))) ^ m * Real.exp (-2 * c * (k : ℝ)) := by
        rw [← hexp_AB, ← Real.exp_add]; ring_nf
    _ ≤ (((n - ∑ j ∈ Finset.range t, ℓ j).choose m : ℝ) * (1 - (1 - (p : ℝ)) ^ k) ^ m) *
          (1 - (p : ℝ)) ^ (k * (n - ∑ j ∈ Finset.range (t + 1), ℓ j)) :=
        mul_le_mul hAB hC (Real.exp_pos _).le
          (mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (sub_nonneg.mpr
              (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))) m))

/-! ### 6. Second-moment exploration disjointness inequality -/

private lemma edist_add_length_le_of_adj {V : Type*} {H : SimpleGraph V} {a x z : V} {m r : ℕ}
    (hxz : H.Adj x z) (hd : H.edist a x + ((m + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞)) :
    H.edist a z + (m : ℕ∞) ≤ (r : ℕ∞) := by
  calc H.edist a z + (m : ℕ∞)
      ≤ (H.edist a x + H.edist x z) + (m : ℕ∞) := add_le_add (H.edist_triangle (v := x)) le_rfl
    _ = H.edist a x + 1 + (m : ℕ∞) := by rw [edist_eq_one_iff_adj.mpr hxz]
    _ = H.edist a x + ((m + 1 : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ (r : ℕ∞) := hd

private lemma walk_transfer_of_incidentEdges_eq {V : Type*} {G₁ G₂ : SimpleGraph V}
    {S : Finset V} {u : V} {r : ℕ} (hball : G₁.metricBall u r = (S : Set V))
    (hE : G₁.edgeSet ∩ incidentEdges S = G₂.edgeSet ∩ incidentEdges S)
    {x y : V} (w : G₁.Walk x y) :
    G₁.edist u x + (w.length : ℕ∞) ≤ (r : ℕ∞) → ∃ w' : G₂.Walk x y, w'.length = w.length := by
  induction w with
  | nil => exact fun _ ↦ ⟨Walk.nil, rfl⟩
  | @cons x z y hxz q ih =>
    intro hd
    have hxS : x ∈ S := Finset.mem_coe.mp (hball ▸ mem_metricBall_iff.mpr (le_self_add.trans hd))
    have hinc : s(x, z) ∈ incidentEdges S := ⟨x, hxS, Sym2.mem_mk_left x z⟩
    have hex := Set.ext_iff.mp hE s(x, z)
    simp only [Set.mem_inter_iff, hinc, and_true, SimpleGraph.mem_edgeSet] at hex
    obtain ⟨q', hq'⟩ := ih (edist_add_length_le_of_adj hxz (by simpa [Walk.length_cons] using hd))
    exact ⟨Walk.cons (hex.mp hxz) q', by simp [hq']⟩

private lemma walk_stays_in_ball_of_incidentEdges_eq {V : Type*} {G₁ G₂ : SimpleGraph V}
    {S : Finset V} {u : V} {r : ℕ} (hball : G₁.metricBall u r = (S : Set V))
    (hE : G₁.edgeSet ∩ incidentEdges S = G₂.edgeSet ∩ incidentEdges S)
    {x y : V} (w : G₂.Walk x y) :
    x ∈ S → G₁.edist u x + (w.length : ℕ∞) ≤ (r : ℕ∞) → y ∈ S := by
  induction w with
  | nil => exact fun hxS _ ↦ hxS
  | @cons x z y hxz₂ q ih =>
    intro hxS hd
    have hinc : s(x, z) ∈ incidentEdges S := ⟨x, hxS, Sym2.mem_mk_left x z⟩
    have hex := Set.ext_iff.mp hE s(x, z)
    simp only [Set.mem_inter_iff, hinc, and_true, SimpleGraph.mem_edgeSet] at hex
    have hd' := edist_add_length_le_of_adj (hex.mpr hxz₂) (by simpa [Walk.length_cons] using hd)
    exact ih (Finset.mem_coe.mp (hball ▸ mem_metricBall_iff.mpr (le_self_add.trans hd'))) hd'

private lemma metricBall_eq_edgeSet_dep {V : Type*} (u : V) (r : ℕ) (S : Finset V)
    (G₁ G₂ : SimpleGraph V)
    (hE : G₁.edgeSet ∩ incidentEdges S = G₂.edgeSet ∩ incidentEdges S) :
    G₁.metricBall u r = (S : Set V) ↔ G₂.metricBall u r = (S : Set V) := by
  have haux : ∀ {H₁ H₂ : SimpleGraph V},
      H₁.edgeSet ∩ incidentEdges S = H₂.edgeSet ∩ incidentEdges S →
      H₁.metricBall u r = (S : Set V) → H₂.metricBall u r = (S : Set V) := by
    intro H₁ H₂ hEq hball
    have huS : u ∈ S := Finset.mem_coe.mp (hball ▸ H₁.self_mem_metricBall u r)
    ext y; constructor
    · intro hy
      obtain ⟨w, hw⟩ := mem_metricBall_iff_exists_walk.mp hy
      have hd : H₁.edist u u + (w.length : ℕ∞) ≤ (r : ℕ∞) := by
        rw [edist_self, zero_add]; exact Nat.cast_le.mpr hw
      exact Finset.mem_coe.mpr (walk_stays_in_ball_of_incidentEdges_eq hball hEq w huS hd)
    · intro hy
      obtain ⟨w, hw⟩ := mem_metricBall_iff_exists_walk.mp (hball.symm ▸ hy)
      have hd : H₁.edist u u + (w.length : ℕ∞) ≤ (r : ℕ∞) := by
        rw [edist_self, zero_add]; exact Nat.cast_le.mpr hw
      obtain ⟨w', hw'⟩ := walk_transfer_of_incidentEdges_eq hball hEq w hd
      exact mem_metricBall_iff_exists_walk.mpr ⟨w', hw' ▸ hw⟩
  exact ⟨haux hE, haux hE.symm⟩

private lemma walk_lift_sdiff_incidentEdges {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {u v : V} {r : ℕ} (hball : G.metricBall u r = (S : Set V))
    (hdist : ((2 * r : ℕ) : ℕ∞) < G.edist u v) {x y : V} (w : G.Walk x y) :
    G.edist v x + (w.length : ℕ∞) ≤ (r : ℕ∞) →
      ∃ w' : (SimpleGraph.fromEdgeSet (G.edgeSet \ incidentEdges S)).Walk x y,
        w'.length = w.length := by
  have hnotS : ∀ a : V, G.edist v a ≤ (r : ℕ∞) → a ∉ S := fun a ha haS ↦ by
    have hua : G.edist u a ≤ (r : ℕ∞) :=
      mem_metricBall_iff.mp (hball.symm ▸ Finset.mem_coe.mpr haS)
    refine hdist.not_ge ?_
    calc G.edist u v ≤ G.edist u a + G.edist a v := G.edist_triangle
      _ = G.edist u a + G.edist v a := by rw [@SimpleGraph.edist_comm V G a v]
      _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add hua ha
      _ = ((2 * r : ℕ) : ℕ∞) := by push_cast; ring
  induction w with
  | nil => exact fun _ ↦ ⟨Walk.nil, rfl⟩
  | @cons x z y hxz q ih =>
    intro hd
    have hd' := edist_add_length_le_of_adj hxz (by simpa [Walk.length_cons] using hd)
    have hnot_inc : s(x, z) ∉ incidentEdges S := fun ⟨w₀, hw₀S, hw₀e⟩ ↦ by
      rcases Sym2.mem_iff.mp hw₀e with hwx | hwz
      · exact hnotS x (le_self_add.trans hd) (hwx ▸ hw₀S)
      · exact hnotS z (le_self_add.trans hd') (hwz ▸ hw₀S)
    have hadj_out : (SimpleGraph.fromEdgeSet (G.edgeSet \ incidentEdges S)).Adj x z := by
      simp [hxz, hnot_inc, G.ne_of_adj hxz]
    obtain ⟨q', hq'⟩ := ih hd'
    exact ⟨Walk.cons hadj_out q', by simp [hq']⟩

/-- **Second-moment exploration disjointness inequality**: for any vertices `u, v : V`, edge
probability `p`, radius `r`, and degree threshold `L`, the joint probability that both `u` and `v`
have `r`-th power degree `> L` while `2 * r < G.edist u v` is at most the product of their
marginal probabilities. -/
theorem binomialRandom_real_highPowerDeg_inter_edist_gt_le {V : Type*} [Finite V]
    (u v : V) (p : unitInterval) (r L : ℕ) :
    (G(V, p)).real {G : SimpleGraph V |
        L < ((G.graphPower r).neighborSet u).ncard ∧
        L < ((G.graphPower r).neighborSet v).ncard ∧
        ((2 * r : ℕ) : ℕ∞) < G.edist u v} ≤
      (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet u).ncard} *
      (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet v).ncard} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let goodBalls : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∉ S ∧ L < (S.erase u).card)
  let A : Finset V → Set (SimpleGraph V) := fun S ↦ {G | G.metricBall u r = (S : Set V)}
  let B : Finset V → Set (SimpleGraph V) := fun S ↦
    {G | L < (((SimpleGraph.fromEdgeSet (G.edgeSet \ incidentEdges S)).graphPower r).neighborSet
      v).ncard}
  have herase_eq : ∀ {G : SimpleGraph V} {S : Finset V}, G.metricBall u r = (S : Set V) →
      ((S.erase u : Finset V) : Set V) = (G.graphPower r).neighborSet u := fun hGS ↦ by
    ext w; rw [Finset.coe_erase, ← hGS, Set.mem_sdiff, Set.mem_singleton_iff, mem_metricBall_iff,
      mem_neighborSet, graphPower_adj]
    exact ⟨fun ⟨hle, hne⟩ ↦ ⟨Ne.symm hne, hle⟩, fun ⟨hne, hle⟩ ↦ ⟨hle, Ne.symm hne⟩⟩
  have hsub_joint : {G : SimpleGraph V |
      L < ((G.graphPower r).neighborSet u).ncard ∧ L < ((G.graphPower r).neighborSet v).ncard ∧
      ((2 * r : ℕ) : ℕ∞) < G.edist u v} ⊆ ⋃ S ∈ goodBalls, A S ∩ B S := by
    rintro G ⟨hu, hv, hdist⟩
    let S : Finset V := (G.metricBall u r).toFinset
    have hGS : G.metricBall u r = (S : Set V) := (Set.coe_toFinset _).symm
    have huS : u ∈ S := Set.mem_toFinset.mpr (G.self_mem_metricBall u r)
    have hvS : v ∉ S := fun hv_mem ↦ hdist.not_ge <|
      (mem_metricBall_iff.mp (Set.mem_toFinset.mp hv_mem)).trans
        (by exact_mod_cast Nat.le_mul_of_pos_left r (by decide))
    have hcard_erase : L < (S.erase u).card := by
      rw [← Set.ncard_coe_finset (S.erase u), herase_eq hGS]; exact hu
    have hGB : G ∈ B S := by
      have hsub_nb : (G.graphPower r).neighborSet v ⊆
          ((SimpleGraph.fromEdgeSet (G.edgeSet \ incidentEdges S)).graphPower r).neighborSet v := by
        intro y hy
        obtain ⟨hne, hvy⟩ := graphPower_adj.mp hy
        obtain ⟨w, hw⟩ := mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr hvy)
        have hd : G.edist v v + (w.length : ℕ∞) ≤ (r : ℕ∞) := by
          rw [edist_self, zero_add]; exact Nat.cast_le.mpr hw
        obtain ⟨w', hw'⟩ := walk_lift_sdiff_incidentEdges hGS hdist w hd
        exact graphPower_adj.mpr ⟨hne, w'.edist_le.trans (Nat.cast_le.mpr (hw' ▸ hw))⟩
      exact lt_of_lt_of_le hv (Set.ncard_le_ncard hsub_nb (Set.toFinite _))
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ S, huS, hvS, hcard_erase⟩)
      ⟨hGS, hGB⟩
  have hB_le : ∀ S : Finset V, (G(V, p)).real (B S) ≤
      (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet v).ncard} :=
    fun S ↦ measureReal_mono (fun G hG ↦ by
      have hle_graph : SimpleGraph.fromEdgeSet (G.edgeSet \ incidentEdges S) ≤ G :=
        (SimpleGraph.fromEdgeSet_mono Set.sdiff_subset).trans_eq (SimpleGraph.fromEdgeSet_edgeSet G)
      have hmono_pow := SimpleGraph.graphPower_mono hle_graph (le_rfl : r ≤ r)
      exact lt_of_lt_of_le hG
        (Set.ncard_le_ncard (fun _ hy ↦ hmono_pow hy) (Set.toFinite _))) (measure_ne_top _ _)
  have hAB_le : ∀ S ∈ goodBalls, (G(V, p)).real (A S ∩ B S) ≤ (G(V, p)).real (A S) *
      (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet v).ncard} :=
    fun S _ ↦ by
      rw [binomialRandom_real_inter_eq_mul_of_edgeSet_indep p (incidentEdges S)
        (metricBall_eq_edgeSet_dep u r S) (fun _ _ hE ↦ by simp only [B, Set.mem_ofPred_eq, hE])]
      exact mul_le_mul_of_nonneg_left (hB_le S) measureReal_nonneg
  have hdisjA : Set.PairwiseDisjoint (↑goodBalls : Set (Finset V)) A := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Finset.coe_injective (h₁.symm.trans h₂))
  have hunionA_sub : (⋃ S ∈ goodBalls, A S) ⊆
      {G : SimpleGraph V | L < ((G.graphPower r).neighborSet u).ncard} := fun G hG ↦ by
    obtain ⟨S, hS, hGA⟩ := Set.mem_iUnion₂.mp hG
    rw [Set.mem_ofPred_eq, ← herase_eq hGA, Set.ncard_coe_finset]
    exact (Finset.mem_filter.mp hS).2.2.2
  calc (G(V, p)).real {G : SimpleGraph V |
          L < ((G.graphPower r).neighborSet u).ncard ∧
          L < ((G.graphPower r).neighborSet v).ncard ∧ ((2 * r : ℕ) : ℕ∞) < G.edist u v}
      ≤ (G(V, p)).real (⋃ S ∈ goodBalls, A S ∩ B S) :=
        measureReal_mono hsub_joint (measure_ne_top _ _)
    _ ≤ ∑ S ∈ goodBalls, (G(V, p)).real (A S ∩ B S) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ goodBalls, (G(V, p)).real (A S) *
          (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet v).ncard} :=
        Finset.sum_le_sum hAB_le
    _ = (∑ S ∈ goodBalls, (G(V, p)).real (A S)) *
          (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet v).ncard} :=
        (Finset.sum_mul _ _ _).symm
    _ = (G(V, p)).real (⋃ S ∈ goodBalls, A S) *
          (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet v).ncard} := by
        rw [measureReal_biUnion_finset hdisjA fun _ _ ↦ (Set.toFinite _).measurableSet]
    _ ≤ (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet u).ncard} *
          (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet v).ncard} :=
        mul_le_mul_of_nonneg_right (measureReal_mono hunionA_sub (measure_ne_top _ _))
          measureReal_nonneg

/-! ### 7. Joint hypothesis non-vacuity witness on `Fin 8` -/

/-- Non-degenerate joint consistency witness on `Fin 8` (`r = 2`, `d = 2`, `c = 1`, `p = 1 / 8`)
simultaneously instantiating `sparseProb`, `binomialRandom_real_forall_sphereSize_ge_exp`, and
`binomialRandom_real_forall_sphereSize_le_exp` with strictly positive probability. -/
theorem exists_sparse_sphere_profile_bounds_witness :
    let p := sparseProb 1 zero_le_one 8
    let ℓ : ℕ → ℕ := fun t ↦ if t ≤ 2 then 1 else 0
    0 < (G(Fin 8, p)).real
          {G : SimpleGraph (Fin 8) | ∀ t ∈ Finset.Icc 1 2, sphereSize G (0 : Fin 8) t = ℓ t} ∧
      (G(Fin 8, p)).real
          {G : SimpleGraph (Fin 8) | ∀ t ∈ Finset.Icc 1 2, sphereSize G (0 : Fin 8) t = ℓ t} ≤
        Real.exp (2 * Real.log (Real.exp 1)) := by
  intro p ℓ
  have hp_eq : (p : ℝ) = 1 / (Fintype.card (Fin 8) : ℝ) := by
    change (sparseProb 1 zero_le_one 8 : ℝ) = _
    rw [Fintype.card_fin, coe_sparseProb_of_le zero_le_one (by norm_num)]
  have hp_half : (p : ℝ) ≤ 1 / 2 := by rw [hp_eq, Fintype.card_fin]; norm_num
  have hℓ0 : ℓ 0 = 1 := by simp [ℓ]
  have hsum : ∑ t ∈ Finset.Icc 1 2, ℓ t = 2 := by decide
  have hpos : ∀ t ∈ Finset.Icc 1 2, 1 ≤ ℓ t := by decide
  have hvalid : ∀ t ∈ Finset.Icc 1 (2 - 1), ℓ t = 0 → ℓ (t + 1) = 0 := by decide
  have hlo := binomialRandom_real_forall_sphereSize_ge_exp (V := Fin 8) (0 : Fin 8) p
    zero_lt_one hp_eq hp_half (by decide : 1 ≤ 2) hℓ0 hsum hpos
    (by decide : 2 * (1 + 2) ≤ Fintype.card (Fin 8)) (by rw [Fintype.card_fin]; norm_num)
  have hhi := binomialRandom_real_forall_sphereSize_le_exp (V := Fin 8)
    (by decide : 1 ≤ Fintype.card (Fin 8)) (0 : Fin 8) p zero_lt_one hp_eq.le hℓ0 hsum hvalid
  have hlog_zero :
      ∑ t ∈ Finset.Icc 1 2, (ℓ t : ℝ) * Real.log ((ℓ t : ℝ) / (ℓ (t - 1) : ℝ)) = 0 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]; simp [ℓ]
  exact ⟨lt_of_lt_of_le (Real.exp_pos _) hlo, by simpa [hlog_zero] using hhi⟩

end Papers.arxiv_2404_06410
