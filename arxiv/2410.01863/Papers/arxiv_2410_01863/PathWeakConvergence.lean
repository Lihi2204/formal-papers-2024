module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.PathTopology
public import TauCeti.Probability.Process.MarkovChain

/-!
# Weak Convergence on Path Spaces, Boltzmann/Uniform Laws, and Cocycle Markov Chains

Formalizes the weak convergence criterion (Lemma 2.5), cylinder formulas for Boltzmann and
uniform path distributions (equations (22), (23), (26)), and the one-to-one correspondence
between cocycle measures and Markov chain laws with stochastic cocycle kernels (equation (11)),
building on `Papers.arxiv_2410_01863.PathTopology`.

## Source correspondence

Corresponds to `2024-FCT-arxiv.tex` (`arXiv:2410.01863`):
* Section `\label{sec:preliminaries}`: `\label{lem:1}`,
  equation `\label{eq:11}` and the cocycle-measure / Markov-chain correspondence.
* Section `\label{sec:conv-distr}`: equations `\label{eq:22}`, `\label{eq:26}`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_01863

/-! ### Part 2 (cont.): Lemma 2.5 — Weak convergence criterion on `PathSpace W x` -/

section WeakConvergenceCriterion
variable {V : Type*}

private abbrev validInfSet (W : WeightedDigraph V) (x : V) : Set (ℕ → V) :=
  {ω : ℕ → V | ω 0 = x ∧ ∀ n : ℕ, W.Edge (ω n) (ω (n + 1))}

private lemma measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S E : Set α} (hS : μ Sᶜ = 0) : μ (S ∩ E) = μ E := by
  classical
  exact le_antisymm (measure_mono Set.inter_subset_right) <|
    (measure_mono (t := (S ∩ E) ∪ Sᶜ) fun x hx ↦
      if h : x ∈ S then Or.inl ⟨h, hx⟩ else Or.inr h).trans
    ((measure_union_le _ _).trans (by rw [hS, add_zero]))
private lemma finset_sum_smul_dirac_apply [Fintype V] [MeasurableSpace V] (f : V → ℝ≥0∞)
    {s : Set V} (hs : MeasurableSet s) :
    (∑ y : V, f y • Measure.dirac y) s = ∑ y : V, f y * s.indicator 1 y := by
  rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
private lemma finset_sum_smul_dirac_singleton [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (f : V → ℝ≥0∞) (y : V) :
    (∑ z : V, f z • Measure.dirac z) {y} = f y := by
  classical
  rw [finset_sum_smul_dirac_apply f (measurableSet_singleton y), Finset.sum_eq_single y
    (fun z _ hzy ↦ by simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hzy)])
    fun hy ↦ absurd (Finset.mem_univ y) hy]; simp

private def extendFinPath {W : WeightedDigraph V} {x y : V} (u : FinPathFrom W x)
    (h : W.Edge u.1.final y) : FinPathFrom W x :=
  ⟨u.1.append (FinPath.ofEdge h) (FinPath.ofEdge_initial h).symm, by simp [u.2]⟩

private lemma measureReal_upCylinder_eq_singleton_add_tsum [TopologicalSpace V] [DiscreteTopology V]
    [MeasurableSpace V] [BorelSpace V] [Finite V] {W : WeightedDigraph V} {x : V}
    (μ : Measure (PathSpace W x)) [IsFiniteMeasure μ] (u : FinPathFrom W x) :
    μ.real (UpCylinder u) =
      μ.real {ofFinPath u} +
        ∑' y : {y : V // W.Edge u.1.final y}, μ.real (UpCylinder (extendFinPath u y.2)) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hm (v : FinPathFrom W x) : MeasurableSet (UpCylinder v) :=
    (isClopen_upCylinder v).isClosed.measurableSet
  let S : Finset {y : V // W.Edge u.1.final y} := Finset.univ
  have hunion : UpCylinder u = {ofFinPath u} ∪ ⋃ y ∈ S, UpCylinder (extendFinPath u y.2) := by
    rw [upCylinder_eq_singleton_union_biUnion_succ u]; congr 1; ext ξ
    simp only [S, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Subtype.exists]; rfl
  have hdisj : Disjoint ({ofFinPath u} : Set (PathSpace W x))
      (⋃ y ∈ S, UpCylinder (extendFinPath u y.2)) :=
    Set.disjoint_iUnion₂_right.mpr fun y _ ↦ disjoint_singleton_ofFinPath_upCylinder_succ u y.2
  have hpair : Set.Pairwise (↑S) (Function.onFun Disjoint fun y : {y : V // W.Edge u.1.final y} ↦
      UpCylinder (extendFinPath u y.2)) :=
    fun y₁ _ y₂ _ hne ↦ disjoint_upCylinder_succ_of_ne u y₁.2 y₂.2 (fun h ↦ hne (Subtype.ext h))
  rw [hunion, measureReal_union hdisj (Finset.measurableSet_biUnion _ fun y _ ↦ hm _)
      (measure_ne_top μ _) (measure_ne_top μ _),
    measureReal_biUnion_finset hpair (fun y _ ↦ hm _), tsum_fintype]

private noncomputable def comapInfPathFrom {W : WeightedDigraph V} {x : V}
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] [Countable V]
    (P : Measure (ℕ → V)) [IsProbabilityMeasure P] (hP : P (validInfSet W x)ᶜ = 0) :
    ProbabilityMeasure (InfPathFrom W x) :=
  ⟨P.comap Subtype.val, ⟨by
    have hmeas : MeasurableSet (validInfSet W x) := by
      simpa [Subtype.range_coe_subtype] using
        (measurableEmbedding_infPathFrom_val W x).measurableSet_image.mpr MeasurableSet.univ
    rw [(measurableEmbedding_infPathFrom_val W x).comap_apply, Set.image_univ,
      Subtype.range_coe_subtype]
    have hadd := measure_add_measure_compl hmeas (μ := P)
    rw [hP, add_zero, measure_univ] at hadd; exact hadd⟩⟩
private lemma comapInfPathFrom_apply_upInfCylinder {W : WeightedDigraph V} {x : V}
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] [Countable V]
    (P : Measure (ℕ → V)) [IsProbabilityMeasure P] (hP : P (validInfSet W x)ᶜ = 0)
    (u : FinPathFrom W x) :
    (comapInfPathFrom P hP : Measure (InfPathFrom W x)) (upInfCylinder u) =
      P.map (fun ω : ℕ → V ↦ (fun i : Fin (u.1.length + 1) ↦ ω i.1)) {u.1.vertex} := by
  have himg : Subtype.val '' upInfCylinder u = validInfSet W x ∩
      ((fun ω : ℕ → V ↦ (fun i : Fin (u.1.length + 1) ↦ ω i.1)) ⁻¹' {u.1.vertex}) := by
    ext ω; simp only [Set.mem_image, mem_upInfCylinder_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, validInfSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hω'⟩, hu, hEq⟩ ↦ hEq ▸ ⟨hω', funext hu⟩,
      fun ⟨hω, hpre⟩ ↦ ⟨⟨ω, hω⟩, fun i ↦ congrFun hpre i, rfl⟩⟩
  change P.comap Subtype.val (upInfCylinder u) = _
  rw [(measurableEmbedding_infPathFrom_val W x).comap_apply, himg,
    measure_inter_eq_of_compl_null hP, ← Measure.map_apply
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.1) (measurableSet_singleton _)]
private lemma preimage_ofInfPath_singleton_ofFinPath {W : WeightedDigraph V} {x : V}
    (u : FinPathFrom W x) : ofInfPath ⁻¹' ({ofFinPath u} : Set (PathSpace W x)) = ∅ := by
  ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  intro h; have hval := congrFun (congrArg Subtype.val h) (u.1.length + 1)
  simp only [ofInfPath_apply, ofFinPath_apply, show ¬ (u.1.length + 1 ≤ u.1.length) by omega,
    ↓reduceDIte] at hval; exact absurd hval (by simp)

section WeakConvTheorems
variable [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] [Finite V]

/-- Lemma 2.5(2) (`lem:1`, `item:6`) for an arbitrary nontrivial filter `l`: if upper-cylinder
masses converge to `t u` and finite-path singleton masses vanish, then `μ_s` converges weakly to
the unique probability measure `μ` on `InfPathFrom W x` with `μ(↑ u) = t u`. -/
theorem weakConv_of_tendsto_upCylinder {ι : Type*} {W : WeightedDigraph V} {x : V} {l : Filter ι}
    [l.NeBot] (μ_s : ι → ProbabilityMeasure (PathSpace W x)) (t : FinPathFrom W x → ℝ)
    (hup : ∀ u : FinPathFrom W x,
      Tendsto (fun i ↦ (μ_s i : Measure (PathSpace W x)).real (UpCylinder u)) l (𝓝 (t u)))
    (hsing : ∀ u : FinPathFrom W x,
      Tendsto (fun i ↦ (μ_s i : Measure (PathSpace W x)).real {ofFinPath u}) l (𝓝 0)) :
    ∃! μ : ProbabilityMeasure (InfPathFrom W x),
      (∀ u : FinPathFrom W x, (μ : Measure (InfPathFrom W x)).real (upInfCylinder u) = t u) ∧
      Tendsto μ_s l (𝓝 (μ.map (ofInfPath (W := W) (x := x)))) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have ht_nonneg : ∀ u, 0 ≤ t u := fun u ↦
    ge_of_tendsto (hup u) (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have ht_single : t ⟨FinPath.single W x, FinPath.single_initial W x⟩ = 1 := by
    have huniv : UpCylinder (⟨FinPath.single W x, FinPath.single_initial W x⟩ : FinPathFrom W x) =
        Set.univ := by
      ext ξ; simp only [mem_upCylinder_iff, Set.mem_univ, iff_true]; intro i
      have hi0 : i.1 = 0 := by simpa [FinPath.single_length] using i.2
      rw [hi0, ξ.2.1, show i = 0 from Fin.ext hi0, ← FinPath.initial_def, FinPath.single_initial]
    exact tendsto_nhds_unique (hup _)
      (by simp only [huniv, probReal_univ]; exact tendsto_const_nhds)
  have ht_add : ∀ u : FinPathFrom W x,
      (∑' y : {y : V // W.Edge u.1.final y},
        t ⟨u.1.append (FinPath.ofEdge y.2) (FinPath.ofEdge_initial y.2).symm, by simp [u.2]⟩) =
      t u := fun u ↦ by
    have hrhs := (hsing u).add (tendsto_finsetSum
      (Finset.univ : Finset {y : V // W.Edge u.1.final y}) fun y _ ↦ hup (extendFinPath u y.2))
    rw [show (fun i ↦ (μ_s i : Measure (PathSpace W x)).real {ofFinPath u} +
          ∑ y : {y : V // W.Edge u.1.final y},
            (μ_s i : Measure (PathSpace W x)).real (UpCylinder (extendFinPath u y.2))) =
        (fun i ↦ (μ_s i : Measure (PathSpace W x)).real (UpCylinder u)) from funext fun i ↦
      by rw [measureReal_upCylinder_eq_singleton_add_tsum, tsum_fintype], zero_add] at hrhs
    rw [tsum_fintype]; exact tendsto_nhds_unique hrhs (hup u)
  obtain ⟨μ, hμ_cyl, hμ_uniq⟩ :=
    existsUnique_probabilityMeasure_infPathFrom_of_consistent t ht_nonneg ht_single ht_add
  refine ⟨μ, ⟨hμ_cyl, ?_⟩, fun ν ⟨hν_cyl, _⟩ ↦ hμ_uniq ν hν_cyl⟩
  rw [tendsto_probabilityMeasure_pathSpace_iff]; refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply measurable_ofInfPath
      (measurableSet_upCylinder u), preimage_ofInfPath_upCylinder u, hμ_cyl u]; exact hup u
  · rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply measurable_ofInfPath
        (isClopen_singleton_ofFinPath u).isClosed.measurableSet,
      preimage_ofInfPath_singleton_ofFinPath u, measureReal_empty]; exact hsing u

/-- Lemma 2.5(2) (`lem:1`, `item:6`) specialized to `s → r` within `(0, r)` for `0 < r`. -/
theorem weakConv_of_tendsto_upCylinder_nhdsWithin {W : WeightedDigraph V} {x : V} {r : ℝ}
    (hr : 0 < r) (μ_s : ℝ → ProbabilityMeasure (PathSpace W x)) (t : FinPathFrom W x → ℝ)
    (hup : ∀ u : FinPathFrom W x,
      Tendsto (fun s ↦ (μ_s s : Measure (PathSpace W x)).real (UpCylinder u))
        (nhdsWithin r (Set.Ioo 0 r)) (𝓝 (t u)))
    (hsing : ∀ u : FinPathFrom W x,
      Tendsto (fun s ↦ (μ_s s : Measure (PathSpace W x)).real {ofFinPath u})
        (nhdsWithin r (Set.Ioo 0 r)) (𝓝 0)) :
    ∃! μ : ProbabilityMeasure (InfPathFrom W x),
      (∀ u : FinPathFrom W x, (μ : Measure (InfPathFrom W x)).real (upInfCylinder u) = t u) ∧
      Tendsto μ_s (nhdsWithin r (Set.Ioo 0 r)) (𝓝 (μ.map (ofInfPath (W := W) (x := x)))) := by
  have _ : (nhdsWithin r (Set.Ioo 0 r)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hr.ne]; exact Set.right_mem_Icc.mpr hr.le)
  exact weakConv_of_tendsto_upCylinder μ_s t hup hsing

/-- Lemma 2.5(1) (`lem:1`, `item:5`): weak convergence of a sequence of probability measures
`(μ_k)` supported on length-`k` paths whose cylinder masses converge to `t u`. -/
theorem weakConv_of_tendsto_upFinCylinder {W : WeightedDigraph V} {x : V}
    (μ_k : ℕ → ProbabilityMeasure (PathSpace W x)) (t : FinPathFrom W x → ℝ)
    (hsupp : ∀ (k : ℕ) (u : FinPathFrom W x), u.1.length < k →
      (μ_k k : Measure (PathSpace W x)).real {ofFinPath u} = 0)
    (hup : ∀ u : FinPathFrom W x,
      Tendsto (fun k ↦ (μ_k k : Measure (PathSpace W x)).real (UpCylinder u)) atTop (𝓝 (t u))) :
    ∃! μ : ProbabilityMeasure (InfPathFrom W x),
      (∀ u : FinPathFrom W x, (μ : Measure (InfPathFrom W x)).real (upInfCylinder u) = t u) ∧
      Tendsto μ_k atTop (𝓝 (μ.map (ofInfPath (W := W) (x := x)))) := by
  refine weakConv_of_tendsto_upCylinder μ_k t hup fun u ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop u.1.length] with k hk; exact (hsupp k u hk).symm

end WeakConvTheorems
end WeakConvergenceCriterion

/-! ### Part 3: Boltzmann and uniform measure formulas (eqs. (22), (23), (26)) -/

section BoltzmannAndUniform
variable {V : Type*}

private lemma subdigraph_edge_iff {W : WeightedDigraph V} {S : Set V} (a b : S) :
    (W.subdigraph S).Edge a b ↔ W.Edge a.1 b.1 := by
  rw [(W.subdigraph S).edge_iff, W.subdigraph_weight, W.edge_iff]
private lemma finPath_vertex_mem_accessible {W : WeightedDigraph V} {x : V}
    (u : FinPathFrom W x) (i : Fin (u.1.length + 1)) : u.1.vertex i ∈ W.accessibleVertices x := by
  rw [W.mem_accessibleVertices_iff]; rcases i with ⟨k, hk⟩; induction k with
  | zero => rw [show u.1.vertex ⟨0, hk⟩ = x from (FinPath.initial_def u.1).symm.trans u.2]
            exact W.hasAccess_refl x
  | succ m ih =>
    have hm : m < u.1.length := Nat.lt_of_succ_lt_succ hk
    exact (ih (Nat.lt_trans hm (Nat.lt_succ_self _))).trans
      (W.hasAccess_of_edge (u.1.isEdge ⟨m, hm⟩))
private def finPathFromLenAccessibleEquiv (W : WeightedDigraph V) (x : V) (k : ℕ) :
    FinPathFromLen W x k ≃
      FinPathFromLen (W.subdigraph (W.accessibleVertices x))
        ⟨x, W.self_mem_accessibleVertices x⟩ k where
  toFun u := ⟨⟨u.1.length, fun i ↦ ⟨u.1.vertex i, finPath_vertex_mem_accessible ⟨u.1, u.2.1⟩ i⟩,
      fun i ↦ (subdigraph_edge_iff _ _).mpr (u.1.isEdge i)⟩,
    (FinPath.initial_def _).trans (Subtype.ext ((FinPath.initial_def u.1).symm.trans u.2.1)), u.2.2⟩
  invFun u := ⟨⟨u.1.length, fun i ↦ (u.1.vertex i).1, fun i ↦ (subdigraph_edge_iff _ _).mp
      (u.1.isEdge i)⟩, (FinPath.initial_def _).trans
      (congrArg Subtype.val ((FinPath.initial_def u.1).symm.trans u.2.1)), u.2.2⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
private lemma pathWeightSumFrom_eq_subdigraph (W : WeightedDigraph V) (x : V) (k : ℕ) :
    pathWeightSumFrom W x k =
      pathWeightSumFrom (W.subdigraph (W.accessibleVertices x))
        ⟨x, W.self_mem_accessibleVertices x⟩ k := by
  rw [pathWeightSumFrom_def, pathWeightSumFrom_def, ← (finPathFromLenAccessibleEquiv W x k).tsum_eq]
  refine tsum_congr fun u ↦ ?_; rw [FinPath.pathWeight_def, FinPath.pathWeight_def]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [finPathFromLenAccessibleEquiv]
private lemma pathWeightSumFrom_nonneg (W : WeightedDigraph V) (x : V) (k : ℕ) :
    0 ≤ pathWeightSumFrom W x k := by
  rw [pathWeightSumFrom_def]; exact tsum_nonneg fun u ↦ u.1.pathWeight_nonneg
private def finPathFromEquivSigma (W : WeightedDigraph V) (x : V) :
    FinPathFrom W x ≃ Σ k : ℕ, FinPathFromLen W x k where
  toFun u := ⟨u.1.length, ⟨u.1, u.2, rfl⟩⟩; invFun p := ⟨p.2.1, p.2.2.1⟩
  left_inv _ := rfl; right_inv := fun ⟨_, ⟨_, _, hk⟩⟩ ↦ by cases hk; rfl
private lemma summable_of_ofReal_tsum_ne_top {α : Type*} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (htop : (∑' a, ENNReal.ofReal (f a)) ≠ ⊤) : Summable f :=
  (ENNReal.summable_toReal htop).congr fun a ↦ ENNReal.toReal_ofReal (hf a)
private lemma tsum_ofReal_boltzmann_eq_tsum_k [Finite V] (W : WeightedDigraph V) (x : V)
    {s : ℝ} (hs0 : 0 ≤ s) :
    (∑' u : FinPathFrom W x, ENNReal.ofReal (u.1.pathWeight * s ^ u.1.length)) =
      ∑' k : ℕ, ENNReal.ofReal (pathWeightSumFrom W x k * s ^ k) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [← (finPathFromEquivSigma W x).symm.tsum_eq
      (fun u ↦ ENNReal.ofReal (u.1.pathWeight * s ^ u.1.length)), tsum_sigma']
  refine tsum_congr fun k ↦ ?_
  let _ : Fintype (FinPathFromLen W x k) := Fintype.ofEquiv _ (finPathFromLenEquiv W x k).symm
  simp_rw [show ∀ u : FinPathFromLen W x k,
      ENNReal.ofReal (((finPathFromEquivSigma W x).symm ⟨k, u⟩).1.pathWeight *
        s ^ ((finPathFromEquivSigma W x).symm ⟨k, u⟩).1.length) =
      ENNReal.ofReal (u.1.pathWeight * s ^ k) from fun u ↦ by simp [finPathFromEquivSigma, u.2.2]]
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ mul_nonneg u.1.pathWeight_nonneg
      (pow_nonneg hs0 k)), ← Finset.sum_mul, pathWeightSumFrom_def, tsum_fintype]

private def catPath {W : WeightedDigraph V} (u v : FinPath W) (h : u.final = v.initial) :
    FinPath W where
  length := u.length + v.length
  vertex i := if hi : i.1 < u.length then u.vertex ⟨i.1, by omega⟩
    else v.vertex ⟨i.1 - u.length, by omega⟩
  isEdge i := by
    by_cases hi : i.1 < u.length
    · by_cases hi1 : i.1 + 1 < u.length
      · simp only [Fin.val_castSucc, Fin.val_succ, hi, hi1, ↓reduceDIte]; exact u.isEdge ⟨i.1, hi⟩
      · simp only [Fin.val_castSucc, Fin.val_succ, hi, hi1, ↓reduceDIte]
        rw [show (⟨i.1 + 1 - u.length, by omega⟩ : Fin (v.length + 1)) = 0 by ext; dsimp; omega,
          ← FinPath.initial_def, ← h, FinPath.final_def, show (Fin.last u.length) =
            (⟨i.1, hi⟩ : Fin u.length).succ by ext; dsimp; omega]; exact u.isEdge ⟨i.1, hi⟩
    · have hlt : i.1 - u.length < v.length := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, hi, show ¬ (i.1 + 1 < u.length) by omega,
        ↓reduceDIte]
      rw [show (⟨i.1 - u.length, by omega⟩ : Fin (v.length + 1)) =
          (⟨i.1 - u.length, hlt⟩ : Fin v.length).castSucc by ext; rfl,
        show (⟨i.1 + 1 - u.length, by omega⟩ : Fin (v.length + 1)) =
          (⟨i.1 - u.length, hlt⟩ : Fin v.length).succ by ext; dsimp; omega]
      exact v.isEdge ⟨i.1 - u.length, hlt⟩
private lemma catPath_vertex_le {W : WeightedDigraph V} (u v : FinPath W) (h : u.final = v.initial)
    (i : Fin (u.length + 1)) :
    (catPath u v h).vertex ⟨i.1, by simp [catPath]; omega⟩ = u.vertex i := by
  by_cases hi : i.1 < u.length
  · simp [catPath, hi]
  · simp only [catPath, hi, ↓reduceDIte]
    rw [show (⟨i.1 - u.length, by omega⟩ : Fin (v.length + 1)) = 0 by ext; dsimp; omega,
      ← FinPath.initial_def, ← h, FinPath.final_def]; exact congrArg u.vertex (by ext; dsimp; omega)
private lemma catPath_vertex_add {W : WeightedDigraph V} (u v : FinPath W) (h : u.final = v.initial)
    (j : Fin (v.length + 1)) :
    (catPath u v h).vertex ⟨u.length + j.1, by simp [catPath]; omega⟩ = v.vertex j := by
  simp [catPath]
private lemma catPath_pathWeight {W : WeightedDigraph V} (u v : FinPath W)
    (h : u.final = v.initial) : (catPath u v h).pathWeight = u.pathWeight * v.pathWeight := by
  simp only [FinPath.pathWeight_def]; change (∏ i : Fin (u.length + v.length),
    W.weight ((catPath u v h).vertex i.castSucc) ((catPath u v h).vertex i.succ)) = _
  rw [Fin.prod_univ_add]; congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← catPath_vertex_le u v h i.castSucc, ← catPath_vertex_le u v h i.succ]; rfl
  · exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← catPath_vertex_add u v h j.castSucc, ← catPath_vertex_add u v h j.succ,
        show (⟨u.length + j.castSucc.1, by simp [catPath]⟩ : Fin ((catPath u v h).length + 1)) =
          (Fin.natAdd u.length j).castSucc by ext; simp,
        show (⟨u.length + j.succ.1, by simp [catPath]⟩ : Fin ((catPath u v h).length + 1)) =
          (Fin.natAdd u.length j).succ by ext; simp; omega]
private def stripPrefix {W : WeightedDigraph V} {x : V} (u v : FinPathFrom W x)
    (hv : u.1.IsPrefix v.1) : FinPathFrom W u.1.final :=
  let hv' := (FinPath.isPrefix_def u.1 v.1).mp hv; have hlen := hv'.1
  ⟨{ length := v.1.length - u.1.length, vertex i := v.1.vertex ⟨u.1.length + i.1, by omega⟩
     isEdge i := by
       have hlt : u.1.length + i.1 < v.1.length := by omega
       rw [show (⟨u.1.length + i.castSucc.1, by omega⟩ : Fin (v.1.length + 1)) =
           (⟨u.1.length + i.1, hlt⟩ : Fin v.1.length).castSucc by ext; rfl,
         show (⟨u.1.length + i.succ.1, by omega⟩ : Fin (v.1.length + 1)) =
           (⟨u.1.length + i.1, hlt⟩ : Fin v.1.length).succ by ext; simp; omega]
       exact v.1.isEdge ⟨u.1.length + i.1, hlt⟩ },
   (FinPath.initial_def _).trans (by simpa [FinPath.final_def] using hv'.2 (Fin.last u.1.length))⟩
private def prefixExtEquiv {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    {v : FinPathFrom W x // u.1.IsPrefix v.1} ≃ FinPathFrom W u.1.final where
  toFun p := stripPrefix u p.1 p.2
  invFun v' :=
    ⟨⟨catPath u.1 v'.1 v'.2.symm, (FinPath.initial_def _).trans <|
        (catPath_vertex_le u.1 v'.1 v'.2.symm 0).trans ((FinPath.initial_def u.1).symm.trans u.2)⟩,
      (FinPath.isPrefix_def _ _).mpr ⟨Nat.le_add_right _ _,
        fun i ↦ catPath_vertex_le u.1 v'.1 v'.2.symm i⟩⟩
  left_inv := fun ⟨v, hv⟩ ↦ by
    have hv' := (FinPath.isPrefix_def u.1 v.1).mp hv; have hlen := hv'.1
    refine Subtype.ext <| Subtype.ext <| FinPath.ext (by dsimp [catPath, stripPrefix]; omega) <|
      Function.hfunext (by dsimp [catPath, stripPrefix]; congr 1; omega) fun i j hij ↦ ?_
    have hij' := (Fin.heq_ext_iff (by dsimp [catPath, stripPrefix]; omega)).mp hij
    by_cases hi : i.1 < u.1.length
    · simp only [catPath, hi, ↓reduceDIte]; rw [← hv'.2 ⟨i.1, by omega⟩]
      exact heq_of_eq (congrArg v.1.vertex (by ext; exact hij'))
    · simp only [catPath, stripPrefix, hi, ↓reduceDIte]
      exact heq_of_eq (congrArg v.1.vertex (by ext; dsimp; omega))
  right_inv v' := by
    refine Subtype.ext <| FinPath.ext (by dsimp [catPath, stripPrefix]; omega) <|
      Function.hfunext (by dsimp [catPath, stripPrefix]; congr 1; omega) fun i j hij ↦ ?_
    have hij' := (Fin.heq_ext_iff (by dsimp [catPath, stripPrefix]; omega)).mp hij
    simp only [stripPrefix]; rw [show (⟨u.1.length + i.1, by simp [catPath]; omega⟩ : Fin
        ((catPath u.1 v'.1 v'.2.symm).length + 1)) =
        ⟨u.1.length + j.1, by simp [catPath]; omega⟩ by ext; dsimp; omega, catPath_vertex_add]
private def prefixExtLenEquiv {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) {k : ℕ}
    (hk : u.1.length ≤ k) :
    {v : FinPathFromLen W x k // u.1.IsPrefix v.1} ≃
      FinPathFromLen W u.1.final (k - u.1.length) where
  toFun := fun ⟨v, hv⟩ ↦ let v' := prefixExtEquiv u ⟨⟨v.1, v.2.1⟩, hv⟩
    ⟨v'.1, v'.2, by simp [v', prefixExtEquiv, stripPrefix, v.2.2]⟩
  invFun v' := ⟨⟨catPath u.1 v'.1 v'.2.1.symm, (FinPath.initial_def _).trans <|
      (catPath_vertex_le u.1 v'.1 v'.2.1.symm 0).trans ((FinPath.initial_def u.1).symm.trans u.2),
    by simp [catPath, v'.2.2]; omega⟩, (FinPath.isPrefix_def _ _).mpr ⟨Nat.le_add_right _ _,
      fun i ↦ catPath_vertex_le u.1 v'.1 v'.2.1.symm i⟩⟩
  left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| Subtype.ext <| congrArg
    (fun p : {v : FinPathFrom W x // u.1.IsPrefix v.1} ↦ p.1.1)
    ((prefixExtEquiv u).left_inv ⟨⟨v.1, v.2.1⟩, hv⟩)
  right_inv v' := Subtype.ext <| congrArg (fun p : FinPathFrom W u.1.final ↦ p.1)
    ((prefixExtEquiv u).right_inv ⟨v'.1, v'.2.1⟩)

private lemma ofFinPath_mem_upCylinder_iff {W : WeightedDigraph V} {x : V}
    (u v : FinPathFrom W x) : ofFinPath v ∈ UpCylinder u ↔ u.1.IsPrefix v.1 := by
  rw [mem_upCylinder_iff, FinPath.isPrefix_def]
  refine ⟨fun h ↦ ?_, fun ⟨hlen, hv⟩ i ↦ by
    simp only [ofFinPath_apply, show i.1 ≤ v.1.length by omega, ↓reduceDIte, Sum.inl.injEq]
    exact hv i⟩
  have hlen : u.1.length ≤ v.1.length := by
    by_contra hgt; have h1 := h (Fin.last u.1.length)
    simp only [Fin.val_last, ofFinPath_apply, hgt, ↓reduceDIte] at h1; exact absurd h1 (by simp)
  exact ⟨hlen, fun i ↦ by simpa [ofFinPath_apply, show i.1 ≤ v.1.length by omega] using h i⟩
private lemma tsum_mul_indicator_upCylinder {α : Type*} {W : WeightedDigraph V} {x : V}
    (u : FinPathFrom W x) (toPath : α → FinPathFrom W x) (w : α → ℝ≥0∞) :
    (∑' v : α, w v * (UpCylinder u).indicator 1 (ofFinPath (toPath v))) =
      ∑' v : {v : α // u.1.IsPrefix (toPath v).1}, w v.1 := by
  classical
  change _ = ∑' v : ({v : α | u.1.IsPrefix (toPath v).1} : Set α), w v.1
  rw [tsum_subtype {v : α | u.1.IsPrefix (toPath v).1} w]; refine tsum_congr fun v ↦ ?_
  rw [Set.indicator_apply, Set.indicator_apply, ofFinPath_mem_upCylinder_iff]
  simp only [Pi.one_apply, Set.mem_ofPred_eq]; split_ifs <;> simp

private lemma exists_finPathBetween_of_hasAccess {W : WeightedDigraph V} {x y : V}
    (h : W.HasAccess x y) : Nonempty (FinPathBetween W x y) := by
  rw [W.hasAccess_def] at h; induction h with
  | refl => exact ⟨⟨FinPath.single W x, FinPath.single_initial W x, FinPath.single_final W x⟩⟩
  | @tail _ _ _ hbc ih => rcases ih with ⟨⟨u, hu0, huf⟩⟩; exact ⟨⟨u.append (FinPath.ofEdge hbc)
      (huf.trans (FinPath.ofEdge_initial hbc).symm), by simp [hu0], by simp⟩⟩
private def truncateFinPath {W : WeightedDigraph V} (u : FinPath W) {k : ℕ}
    (hk : k ≤ u.length) : FinPath W where
  length := k; vertex i := u.vertex ⟨i.1, by omega⟩; isEdge i := u.isEdge ⟨i.1, by omega⟩

/-- Every finite path of length strictly less than `k` has `uniformMeasure x k`-mass `0`. -/
theorem uniformMeasure_singleton_eq_zero_of_lt [TopologicalSpace V] [DiscreteTopology V]
    [Countable V] [MeasurableSpace V] [BorelSpace V] (W : WeightedDigraph V) (x : V)
    {k : ℕ} {u : FinPathFrom W x} (hu : u.1.length < k) :
    (W.uniformMeasure x k).real {ofFinPath u} = 0 := by
  have hmeas := (isClopen_singleton_ofFinPath u).isClosed.measurableSet
  have hzero : W.uniformMeasure x k {ofFinPath u} = 0 := by
    rw [W.uniformMeasure_def, Measure.sum_apply _ hmeas, tsum_eq_zero_iff]; intro v
    have hne : ofFinPath ⟨v.1, v.2.1⟩ ≠ ofFinPath u := fun h ↦ by
      have hlen : v.1.length = u.1.length :=
        congrArg (fun p : FinPathFrom W x ↦ p.1.length) (ofFinPath_injective h)
      have := v.2.2; omega
    simp [smul_apply, Measure.dirac_apply' _ hmeas,
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne)]
  rw [Measure.real, hzero, ENNReal.toReal_zero]

section FintypeBoltzmannUniform
variable [Fintype V]

/-- Monotonicity of the local spectral radius `γ(y) ≤ γ(x)` whenever `x ⇒ y`. -/
theorem gamma_le_of_hasAccess {W : WeightedDigraph V} {x y : V} (hxy : W.HasAccess x y) :
    W.gamma y ≤ W.gamma x := by
  classical
  rw [W.gamma_def y, W.gamma_def x, WeightedDigraph.spectralRadius_def,
    WeightedDigraph.spectralRadius_def]
  let Sx := W.accessibleVertices x; let Sy := W.accessibleVertices y
  let sub : Set Sx := {z : Sx | z.1 ∈ Sy}
  let e : Sy ≃ sub :=
    { toFun := fun a ↦ ⟨⟨a.1, (W.mem_accessibleVertices_iff x a.1).mpr
        (hxy.trans ((W.mem_accessibleVertices_iff y a.1).mp a.2))⟩, a.2⟩
      invFun := fun a ↦ ⟨a.1.1, a.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hmat : (W.subdigraph Sy).adjMatrix =
      (Matrix.submatrixClass (W.subdigraph Sx).adjMatrix sub).submatrix e e := by
    ext a b; simp [WeightedDigraph.adjMatrix_apply, Matrix.submatrixClass_apply, e]
  have hpr_eq : Matrix.perronRoot (W.subdigraph Sy).adjMatrix =
      Matrix.perronRoot (Matrix.submatrixClass (W.subdigraph Sx).adjMatrix sub) := by
    rw [hmat, Matrix.perronRoot_def, Matrix.perronRoot_def]
    let f : Matrix sub sub ℂ ≃ₐ[ℂ] Matrix Sy Sy ℂ := Matrix.reindexAlgEquiv ℂ ℂ e.symm
    rw [← show f ((Matrix.submatrixClass (W.subdigraph Sx).adjMatrix sub).map Complex.ofReal) =
          ((Matrix.submatrixClass (W.subdigraph Sx).adjMatrix sub).submatrix e e).map
            Complex.ofReal by ext a b; simp [f, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply],
      spectralRadius, spectralRadius, quasispectrum_eq_spectrum_union_zero ℂ,
      quasispectrum_eq_spectrum_union_zero ℂ, AlgEquiv.spectrum_eq]
  rw [hpr_eq]; convert Matrix.perronRoot_submatrixClass_le (W.subdigraph Sx).adjMatrix_nonneg sub

/-- Summability of the Boltzmann series `∑_{u ∈ O_x} w(u) s^{ℓ(u)}` for `0 ≤ s` with
`s * γ(x) < 1`. -/
theorem summable_boltzmannGenFun (W : WeightedDigraph V) (x : V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s * W.gamma x < 1) :
    Summable (fun u : FinPathFrom W x ↦ u.1.pathWeight * s ^ u.1.length) := by
  classical
  let Wx := W.subdigraph (W.accessibleVertices x)
  have hsum_mat := Wx.summable_growthMatrix hs0 ((W.gamma_def x) ▸ hs)
  have hsum_k : Summable fun k : ℕ ↦ pathWeightSumFrom W x k * s ^ k :=
    (summable_sum (s := Finset.univ) (f := fun (y : W.accessibleVertices x) (k : ℕ) ↦
        (Wx.adjMatrix ^ k) ⟨x, W.self_mem_accessibleVertices x⟩ y * s ^ k) fun y _ ↦
      ((Pi.summable.mp ((Pi.summable.mp hsum_mat)
        ⟨x, W.self_mem_accessibleVertices x⟩)) y).congr fun k ↦ by simp [mul_comm]).congr
      fun k ↦ by rw [pathWeightSumFrom_eq_subdigraph, pathWeightSumFrom_eq_sum_pow, Finset.sum_mul]
  refine summable_of_ofReal_tsum_ne_top (fun u ↦ mul_nonneg u.1.pathWeight_nonneg
    (pow_nonneg hs0 u.1.length)) ?_
  rw [tsum_ofReal_boltzmann_eq_tsum_k W x hs0, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (pathWeightSumFrom_nonneg W x k) (pow_nonneg hs0 k)) hsum_k]
  exact ENNReal.ofReal_ne_top

/-- Series representation `G_x(s) = ∑_{k ≥ 0} Z_x(k) s^k` for `0 ≤ s` with `s * γ(x) < 1`. -/
theorem boltzmannGenFun_eq_tsum_pathWeightSumFrom (W : WeightedDigraph V) (x : V)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s * W.gamma x < 1) :
    W.boltzmannGenFun x s = ∑' k : ℕ, pathWeightSumFrom W x k * s ^ k := by
  have hnn : ∀ u : FinPathFrom W x, 0 ≤ u.1.pathWeight * s ^ u.1.length :=
    fun u ↦ mul_nonneg u.1.pathWeight_nonneg (pow_nonneg hs0 u.1.length)
  have hnnk : ∀ k : ℕ, 0 ≤ pathWeightSumFrom W x k * s ^ k :=
    fun k ↦ mul_nonneg (pathWeightSumFrom_nonneg W x k) (pow_nonneg hs0 k)
  have henn : ENNReal.ofReal (W.boltzmannGenFun x s) =
      ∑' k : ℕ, ENNReal.ofReal (pathWeightSumFrom W x k * s ^ k) := by
    rw [W.boltzmannGenFun_def, ENNReal.ofReal_tsum_of_nonneg hnn
      (summable_boltzmannGenFun W x hs0 hs), tsum_ofReal_boltzmann_eq_tsum_k W x hs0]
  have hsum_k := summable_of_ofReal_tsum_ne_top hnnk (henn ▸ ENNReal.ofReal_ne_top)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnnk hsum_k, W.boltzmannGenFun_def] at henn
  rw [W.boltzmannGenFun_def]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) (tsum_nonneg hnnk)).mp henn

/-- Positivity `G_x(s) > 0` for `0 ≤ s` with `s * γ(x) < 1` (the trivial path contributes `1`). -/
theorem boltzmannGenFun_pos (W : WeightedDigraph V) (x : V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s * W.gamma x < 1) : 0 < W.boltzmannGenFun x s := by
  rw [W.boltzmannGenFun_def]
  have hle : (1 : ℝ) ≤ ∑' u : FinPathFrom W x, u.1.pathWeight * s ^ u.1.length := by
    simpa using (summable_boltzmannGenFun W x hs0 hs).le_tsum
      ⟨FinPath.single W x, FinPath.single_initial W x⟩
      fun u _ ↦ mul_nonneg u.1.pathWeight_nonneg (pow_nonneg hs0 u.1.length)
  linarith

/-- Equation (22): `G_x(s) = ∑_y H(s)_{x,y}` for `0 ≤ s` with `s * ρ(W) < 1`. -/
theorem boltzmannGenFun_eq_sum_growthMatrix [DecidableEq V] (W : WeightedDigraph V) (x : V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1) :
    W.boltzmannGenFun x s = ∑ y : V, W.growthMatrix s x y := by
  have hsγ := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (W.gamma_le_spectralRadius x) hs0) hs
  have hsum_mat := W.summable_growthMatrix hs0 hs
  rw [boltzmannGenFun_eq_tsum_pathWeightSumFrom W x hs0 hsγ]
  simp_rw [pathWeightSumFrom_eq_sum_pow, Finset.sum_mul, W.growthMatrix_apply_eq_tsum s hsum_mat x]
  exact Summable.tsum_finsetSum fun y _ ↦
    ((Pi.summable.mp ((Pi.summable.mp hsum_mat) x)) y).congr fun k ↦ by simp [mul_comm]

/-- For `0 ≤ s` with `s * γ(x) < 1`, `W.boltzmannMeasure x s` is a probability measure. -/
theorem isProbabilityMeasure_boltzmannMeasure [MeasurableSpace V] (W : WeightedDigraph V) (x : V)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s * W.gamma x < 1) :
    IsProbabilityMeasure (W.boltzmannMeasure x s) := ⟨by
  rw [W.boltzmannMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  have hpos := boltzmannGenFun_pos W x hs0 hs
  have hnn : ∀ u : FinPathFrom W x,
      0 ≤ (W.boltzmannGenFun x s)⁻¹ * (u.1.pathWeight * s ^ u.1.length) := fun u ↦
    mul_nonneg (inv_nonneg.mpr hpos.le)
      (mul_nonneg u.1.pathWeight_nonneg (pow_nonneg hs0 u.1.length))
  have hsum := (summable_boltzmannGenFun W x hs0 hs).mul_left (W.boltzmannGenFun x s)⁻¹
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_mul_left, ← W.boltzmannGenFun_def,
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]⟩

/-- If `γ(x) > 0`, then `Z_x(k) > 0` for every length `k : ℕ`. -/
theorem pathWeightSumFrom_pos_of_gamma_pos (W : WeightedDigraph V) (x : V) (hγ : 0 < W.gamma x)
    (k : ℕ) : 0 < pathWeightSumFrom W x k := by
  classical
  let _ : Fintype (FinPathFromLen W x k) := Fintype.ofEquiv _ (finPathFromLenEquiv W x k).symm
  rw [pathWeightSumFrom_def, tsum_fintype]; by_contra hle
  have hemp : IsEmpty (FinPathFromLen W x k) := ⟨fun u ↦ by
    have := Finset.single_le_sum (fun v : FinPathFromLen W x k ↦ fun _ ↦ v.1.pathWeight_nonneg)
      (Finset.mem_univ u)
    linarith [u.1.pathWeight_pos]⟩
  have hk_pos : 0 < k := by
    by_contra hk0; rw [Nat.eq_zero_of_not_pos hk0] at hemp
    exact hemp.false ⟨FinPath.single W x, FinPath.single_initial W x, FinPath.single_length W x⟩
  let Wx := W.subdigraph (W.accessibleVertices x)
  have _ : Nonempty (W.accessibleVertices x) := ⟨⟨x, W.self_mem_accessibleVertices x⟩⟩
  have hpow_zero : ∀ a b : W.accessibleVertices x, (Wx.adjMatrix ^ k) a b = 0 := fun a b ↦ by
    rw [← pathWeightSumBetween_eq_pow_adjMatrix]
    let _ : Fintype (FinPathBetweenLen Wx a b k) :=
      Fintype.ofEquiv _ (finPathBetweenLenEquiv Wx a b k).symm
    rw [pathWeightSumBetween_def, tsum_fintype]
    have _ : IsEmpty (FinPathBetweenLen Wx a b k) := ⟨fun q ↦ by
      obtain ⟨p⟩ := exists_finPathBetween_of_hasAccess ((W.mem_accessibleVertices_iff x a.1).mp a.2)
      let qW : FinPath W := ⟨q.1.length, fun i ↦ (q.1.vertex i).1,
        fun i ↦ (subdigraph_edge_iff _ _).mp (q.1.isEdge i)⟩
      let pq := p.1.append qW (p.2.2.trans ((FinPath.initial_def _).trans
        (congrArg Subtype.val ((FinPath.initial_def q.1).symm.trans q.2.1))).symm)
      refine hemp.false ⟨truncateFinPath pq (by
        simp only [pq, FinPath.append_length, qW, q.2.2.2]; omega), ?_, rfl⟩
      rw [FinPath.initial_def]; change pq.vertex ⟨0, by omega⟩ = x
      rw [show pq.vertex ⟨0, by omega⟩ = pq.initial from (FinPath.initial_def pq).symm]
      simp [pq, p.2.1]⟩
    simp
  have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt Wx.adjMatrix_nonneg hk_pos
    (M := (W.gamma x) ^ k) fun a ↦ by
      simp only [hpow_zero, Finset.sum_const_zero]; exact pow_pos hγ k
  rw [show Matrix.perronRoot Wx.adjMatrix = W.gamma x by
    rw [W.gamma_def x, WeightedDigraph.spectralRadius_def]] at hlt; exact lt_irrefl _ hlt

/-- If `γ(x) > 0`, then `W.uniformMeasure x k` is a probability measure for every `k : ℕ`. -/
theorem isProbabilityMeasure_uniformMeasure [MeasurableSpace V] (W : WeightedDigraph V) (x : V)
    (hγ : 0 < W.gamma x) (k : ℕ) : IsProbabilityMeasure (W.uniformMeasure x k) := ⟨by
  classical
  let _ : Fintype (FinPathFromLen W x k) := Fintype.ofEquiv _ (finPathFromLenEquiv W x k).symm
  have hZpos := pathWeightSumFrom_pos_of_gamma_pos W x hγ k
  rw [W.uniformMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦
      mul_nonneg (inv_nonneg.mpr hZpos.le) u.1.pathWeight_nonneg), ← Finset.mul_sum,
    show (∑ u : FinPathFromLen W x k, u.1.pathWeight) = pathWeightSumFrom W x k by
      rw [pathWeightSumFrom_def, tsum_fintype], inv_mul_cancel₀ hZpos.ne', ENNReal.ofReal_one]⟩

section BorelBoltzmannUniform
variable [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]

/-- Equation (23): Boltzmann probability of an upper cylinder `UpCylinder u`. -/
theorem boltzmannMeasure_upCylinder (W : WeightedDigraph V) (x : V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s * W.gamma x < 1) (u : FinPathFrom W x) :
    (W.boltzmannMeasure x s).real (UpCylinder u) =
      u.1.pathWeight * s ^ u.1.length *
        (W.boltzmannGenFun u.1.final s / W.boltzmannGenFun x s) := by
  have hGpos := boltzmannGenFun_pos W x hs0 hs
  have hacc : W.HasAccess x u.1.final := by have := u.1.hasAccess_initial_final; rwa [u.2] at this
  have hs_fin := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (gamma_le_of_hasAccess hacc) hs0) hs
  have hval : W.boltzmannMeasure x s (UpCylinder u) = ENNReal.ofReal (u.1.pathWeight *
      s ^ u.1.length * (W.boltzmannGenFun u.1.final s / W.boltzmannGenFun x s)) := by
    rw [W.boltzmannMeasure_def, Measure.sum_apply _ (measurableSet_upCylinder u)]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_upCylinder u)]
    rw [tsum_mul_indicator_upCylinder u (fun v ↦ v)
        (fun v ↦ ENNReal.ofReal ((W.boltzmannGenFun x s)⁻¹ * (v.1.pathWeight * s ^ v.1.length))),
      ← (prefixExtEquiv u).symm.tsum_eq]
    have hterm : ∀ v' : FinPathFrom W u.1.final, ENNReal.ofReal ((W.boltzmannGenFun x s)⁻¹ *
          (((prefixExtEquiv u).symm v').1.1.pathWeight *
            s ^ ((prefixExtEquiv u).symm v').1.1.length)) =
        ENNReal.ofReal ((W.boltzmannGenFun x s)⁻¹ * (u.1.pathWeight * s ^ u.1.length) *
          (v'.1.pathWeight * s ^ v'.1.length)) := fun v' ↦ by
      congr 1; change (W.boltzmannGenFun x s)⁻¹ *
        ((catPath u.1 v'.1 v'.2.symm).pathWeight * s ^ (u.1.length + v'.1.length)) = _
      rw [catPath_pathWeight, pow_add]; ring
    simp_rw [hterm]
    have hnn : ∀ v' : FinPathFrom W u.1.final,
        0 ≤ (W.boltzmannGenFun x s)⁻¹ * (u.1.pathWeight * s ^ u.1.length) *
          (v'.1.pathWeight * s ^ v'.1.length) := fun v' ↦ mul_nonneg (mul_nonneg
      (inv_nonneg.mpr hGpos.le) (mul_nonneg u.1.pathWeight_nonneg (pow_nonneg hs0 u.1.length)))
      (mul_nonneg v'.1.pathWeight_nonneg (pow_nonneg hs0 v'.1.length))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn ((summable_boltzmannGenFun W u.1.final hs0
      hs_fin).mul_left ((W.boltzmannGenFun x s)⁻¹ * (u.1.pathWeight * s ^ u.1.length))),
      tsum_mul_left, ← W.boltzmannGenFun_def]; congr 1; ring
  rw [Measure.real, hval, ENNReal.toReal_ofReal (mul_nonneg
    (mul_nonneg u.1.pathWeight_nonneg (pow_nonneg hs0 u.1.length))
    (div_nonneg (boltzmannGenFun_pos W u.1.final hs0 hs_fin).le hGpos.le))]

/-- Boltzmann probability of a finite-path singleton `{ofFinPath u}`. -/
theorem boltzmannMeasure_singleton (W : WeightedDigraph V) (x : V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s * W.gamma x < 1) (u : FinPathFrom W x) :
    (W.boltzmannMeasure x s).real {ofFinPath u} =
      (W.boltzmannGenFun x s)⁻¹ * (u.1.pathWeight * s ^ u.1.length) := by
  have hGpos := boltzmannGenFun_pos W x hs0 hs
  have hmeas := (isClopen_singleton_ofFinPath u).isClosed.measurableSet
  have hval : W.boltzmannMeasure x s {ofFinPath u} =
      ENNReal.ofReal ((W.boltzmannGenFun x s)⁻¹ * (u.1.pathWeight * s ^ u.1.length)) := by
    rw [W.boltzmannMeasure_def, Measure.sum_apply _ hmeas]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas]
    rw [tsum_eq_single u (fun v hv ↦ by simp [Set.indicator_of_notMem
      (Set.notMem_singleton_iff.mpr fun h ↦ hv (ofFinPath_injective h))]),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
  rw [Measure.real, hval, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hGpos.le)
    (mul_nonneg u.1.pathWeight_nonneg (pow_nonneg hs0 u.1.length)))]

/-- Equation (26): uniform distribution probability of an upper cylinder `UpCylinder u`
for `u.1.length ≤ k`. -/
theorem uniformMeasure_upCylinder (W : WeightedDigraph V) (x : V) (hγ : 0 < W.gamma x) {k : ℕ}
    (u : FinPathFrom W x) (hk : u.1.length ≤ k) :
    (W.uniformMeasure x k).real (UpCylinder u) =
      u.1.pathWeight *
        (pathWeightSumFrom W u.1.final (k - u.1.length) / pathWeightSumFrom W x k) := by
  classical
  have hZpos := pathWeightSumFrom_pos_of_gamma_pos W x hγ k
  let _ : Fintype (FinPathFromLen W u.1.final (k - u.1.length)) :=
    Fintype.ofEquiv _ (finPathFromLenEquiv W u.1.final (k - u.1.length)).symm
  have hval : W.uniformMeasure x k (UpCylinder u) = ENNReal.ofReal (u.1.pathWeight *
      (pathWeightSumFrom W u.1.final (k - u.1.length) / pathWeightSumFrom W x k)) := by
    rw [W.uniformMeasure_def, Measure.sum_apply _ (measurableSet_upCylinder u)]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_upCylinder u)]
    rw [tsum_mul_indicator_upCylinder u (fun v : FinPathFromLen W x k ↦ ⟨v.1, v.2.1⟩)
        (fun v ↦ ENNReal.ofReal ((pathWeightSumFrom W x k)⁻¹ * v.1.pathWeight)),
      ← (prefixExtLenEquiv u hk).symm.tsum_eq, tsum_fintype]
    have hterm : ∀ v' : FinPathFromLen W u.1.final (k - u.1.length),
        ENNReal.ofReal ((pathWeightSumFrom W x k)⁻¹ *
          ((prefixExtLenEquiv u hk).symm v').1.1.pathWeight) =
        ENNReal.ofReal (((pathWeightSumFrom W x k)⁻¹ * u.1.pathWeight) * v'.1.pathWeight) :=
      fun v' ↦ by
        congr 1; simp only [prefixExtLenEquiv, Equiv.coe_fn_symm_mk]
        rw [catPath_pathWeight]; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v' _ ↦
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hZpos.le) u.1.pathWeight_nonneg)
          v'.1.pathWeight_nonneg), ← Finset.mul_sum,
      show (∑ v' : FinPathFromLen W u.1.final (k - u.1.length), v'.1.pathWeight) =
        pathWeightSumFrom W u.1.final (k - u.1.length) by rw [pathWeightSumFrom_def, tsum_fintype]]
    congr 1; ring
  rw [Measure.real, hval, ENNReal.toReal_ofReal (mul_nonneg u.1.pathWeight_nonneg
    (div_nonneg (pathWeightSumFrom_nonneg W u.1.final (k - u.1.length)) hZpos.le))]

end BorelBoltzmannUniform
end FintypeBoltzmannUniform
end BoltzmannAndUniform

/-! ### Part 4: Cocycle measures and Markov chain laws (eq. (11)) -/

section CocycleMarkovChains
variable {V : Type*}

private lemma weight_eq_zero_of_not_edge {W : WeightedDigraph V} {a b : V} (h : ¬ W.Edge a b) :
    W.weight a b = 0 := le_antisymm (not_lt.mp ((W.edge_iff a b).not.mp h)) (W.weight_nonneg a b)
private lemma cocycleKernel_nonneg {W : WeightedDigraph V} {ρ : ℝ} {Γ : V → V → ℝ}
    (hρ : 0 < ρ) (hΓ : W.IsCocycle Γ) (x y : V) : 0 ≤ W.cocycleKernel ρ Γ x y := by
  rw [W.cocycleKernel_def]; by_cases he : W.Edge x y
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hρ.le) (W.weight_nonneg x y))
      (((W.isCocycle_def Γ).mp hΓ).1 x y (W.hasAccess_of_edge he))
  · simp [weight_eq_zero_of_not_edge he]
private lemma cocycle_diag_eq_one_of_stochastic [Fintype V] {W : WeightedDigraph V} {ρ : ℝ}
    {Γ : V → V → ℝ} (hΓ : W.IsCocycle Γ)
    (hstoch : ∀ x : V, ∑ y : V, W.cocycleKernel ρ Γ x y = 1) (x : V) : Γ x x = 1 := by
  have hmul := ((W.isCocycle_def Γ).mp hΓ).2 x x x (W.hasAccess_refl x) (W.hasAccess_refl x)
  rcases mul_eq_zero.mp (show Γ x x * (Γ x x - 1) = 0 by linarith) with h0 | h1
  · exfalso; have hsum0 : ∑ y : V, W.cocycleKernel ρ Γ x y = 0 := Finset.sum_eq_zero fun y _ ↦ by
      rw [W.cocycleKernel_def]; by_cases he : W.Edge x y
      · rw [((W.isCocycle_def Γ).mp hΓ).2 x x y (W.hasAccess_refl x) (W.hasAccess_of_edge he),
          h0, zero_mul, mul_zero]
      · simp [weight_eq_zero_of_not_edge he]
    linarith [hstoch x]
  · exact sub_eq_zero.mp h1
private lemma prod_cocycle_along_path {W : WeightedDigraph V} {Γ : V → V → ℝ}
    (hΓ : W.IsCocycle Γ) (hdiag : ∀ z : V, Γ z z = 1) (u : FinPath W) :
    (∏ i : Fin u.length, Γ (u.vertex i.castSucc) (u.vertex i.succ)) = Γ u.initial u.final := by
  rcases u with ⟨k, v, he⟩; induction k with
  | zero => simp [FinPath.initial_def, FinPath.final_def, hdiag]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, FinPath.initial_def, FinPath.final_def]
    let u' : FinPath W := ⟨m, fun i ↦ v i.castSucc, fun i ↦ he i.castSucc⟩
    have hprod : (∏ i : Fin m, Γ (v i.castSucc.castSucc) (v i.castSucc.succ)) =
        Γ (v 0) (v (Fin.last m).castSucc) := by
      simpa [FinPath.initial_def, FinPath.final_def] using
        ih (fun i ↦ v i.castSucc) (fun i ↦ he i.castSucc)
    have hacc1 : W.HasAccess (v 0) (v (Fin.last m).castSucc) := by
      simpa [u', FinPath.initial_def, FinPath.final_def] using u'.hasAccess_initial_final
    simpa [hprod] using (((W.isCocycle_def Γ).mp hΓ).2 _ _ _ hacc1
      (W.hasAccess_of_edge (he (Fin.last m)))).symm
private lemma prod_cocycleKernel_eq_path {W : WeightedDigraph V} {ρ : ℝ} {Γ : V → V → ℝ}
    (hΓ : W.IsCocycle Γ) (hdiag : ∀ z : V, Γ z z = 1) (u : FinPath W) :
    (∏ i : Fin u.length, W.cocycleKernel ρ Γ (u.vertex i.castSucc) (u.vertex i.succ)) =
      ρ ^ (-(u.length : ℤ)) * u.pathWeight * Γ u.initial u.final := by
  simp_rw [W.cocycleKernel_def]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← FinPath.pathWeight_def, prod_cocycle_along_path hΓ hdiag u,
    _root_.zpow_neg, zpow_natCast, _root_.inv_pow]

section CocycleKernelDefs
variable [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The Markov transition kernel `V → Kernel V V` associated to a cocycle kernel
`q(x, y) = ρ⁻¹ w(x, y) Γ(x, y)`. -/
noncomputable def cocycleMarkovKernel (W : WeightedDigraph V) (ρ : ℝ) (Γ : V → V → ℝ) :
    ProbabilityTheory.Kernel V V :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun x ↦
    ∑ y : V, ENNReal.ofReal (W.cocycleKernel ρ Γ x y) • Measure.dirac y

theorem cocycleMarkovKernel_def (W : WeightedDigraph V) (ρ : ℝ) (Γ : V → V → ℝ) :
    cocycleMarkovKernel W ρ Γ = ProbabilityTheory.Kernel.ofFunOfCountable fun x ↦
      ∑ y : V, ENNReal.ofReal (W.cocycleKernel ρ Γ x y) • Measure.dirac y := by rfl

@[simp]
theorem cocycleMarkovKernel_apply_singleton (W : WeightedDigraph V) (ρ : ℝ) (Γ : V → V → ℝ)
    (x y : V) : cocycleMarkovKernel W ρ Γ x {y} = ENNReal.ofReal (W.cocycleKernel ρ Γ x y) :=
  finset_sum_smul_dirac_singleton _ y

/-- Stochasticity makes `cocycleMarkovKernel W ρ Γ` a Markov kernel. -/
theorem isMarkovKernel_cocycleMarkovKernel {W : WeightedDigraph V} {ρ : ℝ} {Γ : V → V → ℝ}
    (hρ : 0 < ρ) (hΓ : W.IsCocycle Γ)
    (hstoch : ∀ x : V, ∑ y : V, W.cocycleKernel ρ Γ x y = 1) :
    ProbabilityTheory.IsMarkovKernel (cocycleMarkovKernel W ρ Γ) := ⟨fun x ↦ ⟨by
  change (∑ y : V, ENNReal.ofReal (W.cocycleKernel ρ Γ x y) • Measure.dirac y) Set.univ = 1
  rw [finset_sum_smul_dirac_apply _ MeasurableSet.univ]; simp only [Set.indicator_univ,
    Pi.one_apply, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
      cocycleKernel_nonneg hρ hΓ x y), hstoch x, ENNReal.ofReal_one]⟩⟩

end CocycleKernelDefs

section CocycleMeasures
variable [Fintype V] [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]

private lemma markovChainLaw_cocycle_compl_eq_zero {W : WeightedDigraph V} {ρ : ℝ} {Γ : V → V → ℝ}
    [IsMarkovKernel (cocycleMarkovKernel W ρ Γ)] (x : V) :
    TauCeti.Probability.markovChainLaw (Measure.dirac x) (cocycleMarkovKernel W ρ Γ)
      (validInfSet W x)ᶜ = 0 := by
  refine measure_mono_null (t := ⋃ n : ℕ, (fun ω : ℕ → V ↦ (fun i : Fin (n + 1) ↦ ω i.1)) ⁻¹'
      {w : Fin (n + 1) → V | ¬ (w 0 = x ∧ ∀ i : Fin n, W.Edge (w i.castSucc) (w i.succ))})
    (fun ω hω ↦ ?_) (measure_iUnion_null fun n ↦ ?_)
  · simp only [validInfSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall,
      Set.mem_iUnion, Set.mem_preimage] at hω ⊢
    rcases hω with h0 | ⟨n, hn⟩
    · exact ⟨0, Or.inl (by simpa using h0)⟩
    · exact ⟨n + 1, Or.inr ⟨⟨n, Nat.lt_succ_self n⟩, hn⟩⟩
  · let B : Set (Fin (n + 1) → V) :=
      {w | ¬ (w 0 = x ∧ ∀ i : Fin n, W.Edge (w i.castSucc) (w i.succ))}
    rw [← Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
        (MeasurableSet.of_discrete : MeasurableSet B),
      ← Measure.tsum_indicator_apply_singleton _ B MeasurableSet.of_discrete, tsum_eq_zero_iff]
    intro w; by_cases hw : w ∈ B
    · rw [Set.indicator_of_mem hw, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
      simp only [B, Set.mem_ofPred_eq, not_and_or, not_forall] at hw
      rcases hw with h0 | ⟨i, hi⟩
      · simp [Measure.dirac_apply' _ (measurableSet_singleton _), Ne.symm h0]
      · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [cocycleMarkovKernel_apply_singleton,
          W.cocycleKernel_def, weight_eq_zero_of_not_edge hi]; simp), mul_zero]
    · simp [Set.indicator_of_notMem hw]

/-- The infinite-path probability measure family `μ = (μ_x)_{x ∈ V}` induced by a stochastic
cocycle kernel via `TauCeti.Probability.markovChainLaw`. -/
noncomputable def cocycleMeasureOfKernel (W : WeightedDigraph V) (ρ : ℝ) (Γ : V → V → ℝ)
    (hρ : 0 < ρ) (hΓ : W.IsCocycle Γ)
    (hstoch : ∀ x : V, ∑ y : V, W.cocycleKernel ρ Γ x y = 1) (x : V) :
    ProbabilityMeasure (InfPathFrom W x) :=
  let _ := isMarkovKernel_cocycleMarkovKernel hρ hΓ hstoch
  comapInfPathFrom (TauCeti.Probability.markovChainLaw (Measure.dirac x)
    (cocycleMarkovKernel W ρ Γ)) (markovChainLaw_cocycle_compl_eq_zero x)

/-- Exact cylinder formula for `cocycleMeasureOfKernel`:
`μ_x(↑ u) = ρ^{-ℓ(u)} w(u) Γ(x, κ(u))`. -/
theorem cocycleMeasureOfKernel_upInfCylinder {W : WeightedDigraph V} {ρ : ℝ} {Γ : V → V → ℝ}
    (hρ : 0 < ρ) (hΓ : W.IsCocycle Γ) (hstoch : ∀ x : V, ∑ y : V, W.cocycleKernel ρ Γ x y = 1)
    (x : V) (u : FinPathFrom W x) :
    (cocycleMeasureOfKernel W ρ Γ hρ hΓ hstoch x : Measure (InfPathFrom W x)).real
        (upInfCylinder u) =
      ρ ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final := by
  have _ := isMarkovKernel_cocycleMarkovKernel hρ hΓ hstoch
  have hacc : W.HasAccess x u.1.final := by have := u.1.hasAccess_initial_final; rwa [u.2] at this
  rw [Measure.real, cocycleMeasureOfKernel, comapInfPathFrom_apply_upInfCylinder,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    show (Measure.dirac x : Measure V) {u.1.vertex 0} = 1 by
      rw [(FinPath.initial_def u.1).symm.trans u.2]; simp, one_mul]
  simp_rw [cocycleMarkovKernel_apply_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ cocycleKernel_nonneg hρ hΓ _ _),
    prod_cocycleKernel_eq_path hΓ (cocycle_diag_eq_one_of_stochastic hΓ hstoch) u.1, u.2,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (zpow_nonneg hρ.le _) u.1.pathWeight_nonneg)
      (((W.isCocycle_def Γ).mp hΓ).1 x u.1.final hacc))]

/-- Every stochastic cocycle kernel induces a cocycle measure on `W`. -/
theorem isCocycleMeasure_of_cocycleKernel {W : WeightedDigraph V} {ρ : ℝ} {Γ : V → V → ℝ}
    (hρ : 0 < ρ) (hΓ : W.IsCocycle Γ) (hstoch : ∀ x : V, ∑ y : V, W.cocycleKernel ρ Γ x y = 1) :
    W.IsCocycleMeasure (cocycleMeasureOfKernel W ρ Γ hρ hΓ hstoch) :=
  (W.isCocycleMeasure_def _).mpr
    ⟨ρ, Γ, hρ, hΓ, fun x u ↦ cocycleMeasureOfKernel_upInfCylinder hρ hΓ hstoch x u⟩

/-- Every stochastic positive cocycle kernel induces a complete cocycle measure on `W`. -/
theorem isCompleteCocycleMeasure_of_cocycleKernel {W : WeightedDigraph V} {ρ : ℝ} {Γ : V → V → ℝ}
    (hρ : 0 < ρ) (hΓ : W.IsPositiveCocycle Γ)
    (hstoch : ∀ x : V, ∑ y : V, W.cocycleKernel ρ Γ x y = 1) :
    W.IsCompleteCocycleMeasure
      (cocycleMeasureOfKernel W ρ Γ hρ ((W.isPositiveCocycle_def Γ).mp hΓ).1 hstoch) :=
  (W.isCompleteCocycleMeasure_def _).mpr ⟨ρ, Γ, hρ, hΓ, fun x u ↦
    cocycleMeasureOfKernel_upInfCylinder hρ ((W.isPositiveCocycle_def Γ).mp hΓ).1 hstoch x u⟩

/-- The pushforward of `cocycleMeasureOfKernel` to `ℕ → V` equals the Markov chain law
`TauCeti.Probability.markovChainLaw (Measure.dirac x) (cocycleMarkovKernel W ρ Γ)`. -/
theorem hasLaw_cocycleMeasure_markovChainLaw {W : WeightedDigraph V} {ρ : ℝ} {Γ : V → V → ℝ}
    (hρ : 0 < ρ) (hΓ : W.IsCocycle Γ) (hstoch : ∀ x : V, ∑ y : V, W.cocycleKernel ρ Γ x y = 1)
    [IsMarkovKernel (cocycleMarkovKernel W ρ Γ)] (x : V) :
    (cocycleMeasureOfKernel W ρ Γ hρ hΓ hstoch x : Measure (InfPathFrom W x)).map Subtype.val =
      TauCeti.Probability.markovChainLaw (Measure.dirac x) (cocycleMarkovKernel W ρ Γ) := by
  have hval := measurableEmbedding_infPathFrom_val W x; ext A hA
  change (Measure.comap Subtype.val (TauCeti.Probability.markovChainLaw (Measure.dirac x)
    (cocycleMarkovKernel W ρ Γ))).map Subtype.val A = _
  rw [Measure.map_apply hval.measurable hA, hval.comap_apply, Set.image_preimage_eq_inter_range,
    Subtype.range_coe_subtype, Set.inter_comm]
  exact measure_inter_eq_of_compl_null (markovChainLaw_cocycle_compl_eq_zero x)

/-- Converse: the cocycle kernel of any cocycle measure is stochastic (`∑_y q(x, y) = 1`). -/
theorem cocycleKernel_stochastic_of_isCocycleMeasure {W : WeightedDigraph V}
    {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)} {ρ : ℝ} {Γ : V → V → ℝ}
    (hμ : ∀ (x : V) (u : FinPathFrom W x),
      (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
        ρ ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final) (x : V) :
    ∑ y : V, W.cocycleKernel ρ Γ x y = 1 := by
  classical
  let E (y : {y : V // W.Edge x y}) : Set (InfPathFrom W x) :=
    upInfCylinder ⟨FinPath.ofEdge y.2, FinPath.ofEdge_initial y.2⟩
  have hpair : Set.Pairwise (↑(Finset.univ : Finset {y : V // W.Edge x y}))
      (Function.onFun Disjoint E) := fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
    have p1 := (mem_upInfCylinder_iff _ _).mp h₁ (Fin.last _)
    have p2 := (mem_upInfCylinder_iff _ _).mp h₂ (Fin.last _)
    rw [← FinPath.final_def, FinPath.ofEdge_final, Fin.val_last, FinPath.ofEdge_length] at p1 p2
    exact hne (Subtype.ext (p1.symm.trans p2))
  have huniv : (Set.univ : Set (InfPathFrom W x)) =
      ⋃ y ∈ (Finset.univ : Finset {y : V // W.Edge x y}), E y := by
    ext ω; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, exists_true_left, true_iff]
    have h01 : W.Edge x (ω.1 1) := by have := ω.2.2 0; rwa [ω.2.1] at this
    refine ⟨⟨ω.1 1, h01⟩, (mem_upInfCylinder_iff _ _).mpr fun i ↦ ?_⟩
    have hlen := FinPath.ofEdge_length h01; have hi : i.1 = 0 ∨ i.1 = 1 := by
      have hi2 : i.1 < 1 + 1 := Nat.lt_of_lt_of_eq i.2 (congrArg (· + 1) hlen); omega
    rcases hi with hi0 | hi1
    · rw [hi0, ω.2.1, show i = 0 from Fin.ext hi0, ← FinPath.initial_def, FinPath.ofEdge_initial]
    · rw [show i = Fin.last (FinPath.ofEdge h01).length from
          Fin.ext (by rw [Fin.val_last]; exact hi1.trans hlen.symm),
        ← FinPath.final_def, FinPath.ofEdge_final h01, Fin.val_last, hlen]
  rw [← probReal_univ (μ := (μ x : Measure (InfPathFrom W x))), huniv,
    measureReal_biUnion_finset hpair (fun y _ ↦ measurableSet_upInfCylinder _),
    ← Finset.sum_subset (Finset.filter_subset (W.Edge x) Finset.univ) (fun y _ hy ↦ by
      rw [W.cocycleKernel_def, weight_eq_zero_of_not_edge fun h ↦
        hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)]; simp)]
  exact Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) fun y _ ↦ by
      simp only [E, hμ x, FinPath.ofEdge_length, FinPath.ofEdge_pathWeight, FinPath.ofEdge_final,
        W.cocycleKernel_def, show -((1 : ℕ) : ℤ) = (-1 : ℤ) from rfl, _root_.zpow_neg_one]

/-- Converse: the pushforward of any cocycle measure `μ x` to `ℕ → V` equals the Markov chain law
with transition kernel `cocycleMarkovKernel W ρ Γ` started at `x`. -/
theorem eq_markovChainLaw_of_isCocycleMeasure {W : WeightedDigraph V}
    {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)} {ρ : ℝ} {Γ : V → V → ℝ}
    (hρ : 0 < ρ) (hΓ : W.IsCocycle Γ)
    (hμ : ∀ (x : V) (u : FinPathFrom W x),
      (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
        ρ ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final)
    [IsMarkovKernel (cocycleMarkovKernel W ρ Γ)] (x : V) :
    (μ x : Measure (InfPathFrom W x)).map Subtype.val =
      TauCeti.Probability.markovChainLaw (Measure.dirac x) (cocycleMarkovKernel W ρ Γ) := by
  have hstoch := cocycleKernel_stochastic_of_isCocycleMeasure hμ
  rw [ext_probabilityMeasure_infPathFrom (μ₁ := μ x) (μ₂ := cocycleMeasureOfKernel W ρ Γ hρ hΓ
    hstoch x) fun u ↦ (hμ x u).trans (cocycleMeasureOfKernel_upInfCylinder hρ hΓ hstoch x u).symm]
  exact hasLaw_cocycleMeasure_markovChainLaw hρ hΓ hstoch x
end CocycleMeasures
end CocycleMarkovChains
end Papers.arxiv_2410_01863
