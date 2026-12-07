module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ery Arias-Castro, Elizabeth Coda, "An
   Axiomatic Definition of Hierarchical Clustering", arXiv:2407.03574 (v1),
   https://arxiv.org/abs/2407.03574v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03574.Basic
public import Papers.arxiv_2407_03574.PiecewiseConstant
public import Papers.arxiv_2407_03574.Euclidean
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Extension to Continuous Functions and Disconnected Supports

Formalization of Section 4 of Ery Arias-Castro and Elizabeth Coda,
*An Axiomatic Definition of Hierarchical Clustering* (`arXiv:2407.03574v1`):

- Definition 10 (`IsContinuousAxiomClusterTree`): axiom
  cluster trees for continuous non-negative densities $f$ with connected support obtained as
  merge-distortion limits of finest axiom cluster trees $\mathcal{C}_{f_n}^*$ along uniform
  piecewise constant approximations $f_n \in \mathcal{F}_{\mathrm{int}}$;
- Theorem 2: whenever $f$ admits an axiom cluster tree
  $\mathcal{C}$, Hartigan's cluster tree $\mathcal{H}_f$ is itself an axiom cluster tree and
  $d_M((\mathcal{C}, h_f), (\mathcal{H}_f, h_f)) = 0$
  (`mergeDistortion_eq_zero_of_isContinuousAxiomClusterTree`,
  `hartiganTree_isContinuousAxiomClusterTree`);
- Proposition 2 (`exists_uniformApprox_piecewiseConstant`,
  `exists_tendsto_uniformApprox_piecewiseConstant`): sufficient Heine--Borel and partition
  conditions guaranteeing uniform approximation of $f$ by functions in $\mathcal{F}_{\mathrm{int}}$;
- Section 4.2: decomposition of finest axiom cluster trees, Hartigan cluster
  trees, heights, and merge distortion across functions $f = \sum_{j \in \kappa} f_j$ with
  disjoint support interiors (`combinedPiecewiseConstantDecomposition`,
  `finestAxiomClusterTree_sum_eq_iUnion`, `hartiganTree_sum_eq_iUnion`,
  `hartiganHeight_sum_eq_of_subset`, `mergeDistortion_sum_eq_ciSup`).

## Main declarations

- `Papers.arxiv_2407_03574.continuousDendrogram`
- `Papers.arxiv_2407_03574.IsContinuousAxiomClusterTree`
- `Papers.arxiv_2407_03574.mergeDistortion_eq_zero_of_isContinuousAxiomClusterTree`
- `Papers.arxiv_2407_03574.hartiganTree_isContinuousAxiomClusterTree`
- `Papers.arxiv_2407_03574.exists_uniformApprox_piecewiseConstant`
- `Papers.arxiv_2407_03574.exists_tendsto_uniformApprox_piecewiseConstant`
- `Papers.arxiv_2407_03574.combinedPiecewiseConstantDecomposition`
- `Papers.arxiv_2407_03574.finestAxiomClusterTree_sum_eq_iUnion`
- `Papers.arxiv_2407_03574.hartiganTree_sum_eq_iUnion`
- `Papers.arxiv_2407_03574.hartiganHeight_sum_eq_of_subset`
- `Papers.arxiv_2407_03574.mergeDistortion_sum_eq_ciSup`

## Source correspondence (`main.tex`, `arXiv:2407.03574v1`)

- Definition 10: `continuousDendrogram`,
  `IsContinuousAxiomClusterTree`
- Theorem 2: `mergeDistortion_eq_zero_of_isContinuousAxiomClusterTree`,
  `hartiganTree_isContinuousAxiomClusterTree`
- Proposition 2: `exists_uniformApprox_piecewiseConstant`,
  `exists_tendsto_uniformApprox_piecewiseConstant`
- Section 4.2: `PiecewiseConstantDecomposition`,
  `combinedPiecewiseConstantDecomposition`, `finestAxiomClusterTree_sum_eq_iUnion`,
  `hartiganTree_sum_eq_iUnion`, `hartiganHeight_sum_eq_of_subset`, `mergeDistortion_sum_eq_ciSup`
-/

public section

namespace Papers.arxiv_2407_03574

/-! ### Continuous Axiom Cluster Trees and Equivalence with Hartigan's Tree -/

section ContinuousEquivalence

variable {α : Type*} [TopologicalSpace α]

/-- Equip a cluster tree $\mathcal{C}$ of $\mathrm{supp}(f)$ with the canonical Hartigan
height function $h_f(C) = \inf_{x \in C} f(x)$. -/
noncomputable def continuousDendrogram (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    {𝒞 : Set (Set α)} (h𝒞 : IsClusterTreeOf f 𝒞) : Dendrogram (tsupport f) where
  clusters := 𝒞
  height := hartiganHeight f
  isClusterTree := isClusterTreeOf_iff.mp h𝒞
  antitoneOn := fun _ h₁ _ _ hsub => hartiganHeight_anti hf (h𝒞.isConnected h₁).nonempty hsub

@[simp]
lemma continuousDendrogram_clusters (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    {𝒞 : Set (Set α)} (h𝒞 : IsClusterTreeOf f 𝒞) :
    (continuousDendrogram f hf h𝒞).clusters = 𝒞 := by rfl

@[simp]
lemma continuousDendrogram_height (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    {𝒞 : Set (Set α)} (h𝒞 : IsClusterTreeOf f 𝒞) :
    (continuousDendrogram f hf h𝒞).height = hartiganHeight f := by rfl

/-- On Hartigan's cluster tree $\mathcal{H}_f$, `continuousDendrogram` coincides with
`hartiganDendrogram`. -/
lemma continuousDendrogram_hartiganTree_eq (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    continuousDendrogram f hf (isClusterTree_hartiganTree f) = hartiganDendrogram f hf := by
  ext : 1
  · rw [continuousDendrogram_clusters, hartiganDendrogram_clusters]
  · rw [continuousDendrogram_height, hartiganDendrogram_height]

/-- Merge heights in `continuousDendrogram` are non-negative when $f \ge 0$. -/
lemma mergeHeight_continuousDendrogram_nonneg {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    {𝒞 : Set (Set α)} (h𝒞 : IsClusterTreeOf f 𝒞) (x y : α) :
    0 ≤ mergeHeight (continuousDendrogram f hf h𝒞) x y := by
  rw [mergeHeight_def, continuousDendrogram_clusters, continuousDendrogram_height]
  set S := {r : ℝ | ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C ∧ r = hartiganHeight f C}
  by_cases hS : S.Nonempty
  · rcases hS with ⟨r, C, hC, hx, hy, rfl⟩
    have hbdd : BddAbove S := ⟨f x, by
      rintro _ ⟨C', _, hx', _, rfl⟩
      rw [hartiganHeight_def]
      exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hf z⟩ (Set.mem_image_of_mem f hx')⟩
    exact (hartiganHeight_nonneg hf C).trans (le_csSup hbdd ⟨C, hC, hx, hy, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    simp [S, hS]

/-- Merge heights in `continuousDendrogram` are bounded above by $\sup f$ when $f$ is bounded
above. -/
lemma mergeHeight_continuousDendrogram_le_sSup {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hbdd : BddAbove (Set.range f)) {𝒞 : Set (Set α)} (h𝒞 : IsClusterTreeOf f 𝒞) (x y : α) :
    mergeHeight (continuousDendrogram f hf h𝒞) x y ≤ sSup (Set.range f) := by
  rw [mergeHeight_def, continuousDendrogram_clusters, continuousDendrogram_height]
  set S := {r : ℝ | ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C ∧ r = hartiganHeight f C}
  by_cases hS : S.Nonempty
  · refine csSup_le hS ?_
    rintro _ ⟨C, _, hx, _, rfl⟩
    have hle_fx : hartiganHeight f C ≤ f x := by
      rw [hartiganHeight_def]
      exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hf z⟩ (Set.mem_image_of_mem f hx)
    exact hle_fx.trans (le_csSup hbdd ⟨x, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    simp only [S, hS, Real.sSup_empty]
    by_cases hα : Nonempty α
    · rcases hα with ⟨x₀⟩
      exact (hf x₀).trans (le_csSup hbdd ⟨x₀, rfl⟩)
    · rw [not_nonempty_iff] at hα
      simp [Set.range_eq_empty]

variable [Bornology α]

/-- When $P \in \mathcal{F}_{\mathrm{int}}$, `finestAxiomDendrogram P` equals
`hartiganDendrogram f P.nonneg`. -/
lemma finestAxiomDendrogram_eq_hartiganDendrogram {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantRep (ι := ι) f) (hint : HasInternallyConnectedRep P)
    (hunion : HasConnectedNeighborUnions P) :
    finestAxiomDendrogram P = hartiganDendrogram f P.nonneg := by
  ext : 1
  · rw [finestAxiomDendrogram_clusters, hartiganDendrogram_clusters]
    exact hartiganTree_eq_finestAxiomClusterTree P hint hunion
  · rw [finestAxiomDendrogram_height, hartiganDendrogram_height]

/-- Definition 10: for a continuous non-negative function
$f$ with connected support, $\mathcal{C}$ is an axiom cluster tree for $f$ if $\mathcal{C}$ is a
cluster tree of $\mathrm{supp}(f)$ and there exists $f_n \in \mathcal{F}_{\mathrm{int}}$
converging uniformly to $f$ such that
$\lim_{n \to \infty} d_M((\mathcal{C}^*_{f_n}, h_{f_n}), (\mathcal{C}, h_f)) = 0$. -/
def IsContinuousAxiomClusterTree (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (𝒞 : Set (Set α)) : Prop :=
  Continuous f ∧ IsConnected (tsupport f) ∧
    ∃ (h𝒞 : IsClusterTreeOf f 𝒞) (m : ℕ → ℕ) (f_seq : ℕ → α → ℝ)
      (P : ∀ n, PiecewiseConstantRep (ι := Fin (m n)) (f_seq n)),
      (∀ n, HasInternallyConnectedRep (P n)) ∧
      (∀ n, HasConnectedNeighborUnions (P n)) ∧
      (∀ n, BddAbove (Set.range fun x => |f_seq n x - f x|)) ∧
      Filter.Tendsto (fun n => supNormDiff (f_seq n) f) Filter.atTop (nhds 0) ∧
      (∀ n, BddAbove (Set.range fun p : α × α =>
        |mergeHeight (finestAxiomDendrogram (P n)) p.1 p.2 -
          mergeHeight (continuousDendrogram f hf h𝒞) p.1 p.2|)) ∧
      Filter.Tendsto
        (fun n => mergeDistortion (finestAxiomDendrogram (P n)) (continuousDendrogram f hf h𝒞))
        Filter.atTop (nhds 0)

lemma isContinuousAxiomClusterTree_def (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (𝒞 : Set (Set α)) :
    IsContinuousAxiomClusterTree f hf 𝒞 =
      (Continuous f ∧ IsConnected (tsupport f) ∧
        ∃ (h𝒞 : IsClusterTreeOf f 𝒞) (m : ℕ → ℕ) (f_seq : ℕ → α → ℝ)
          (P : ∀ n, PiecewiseConstantRep (ι := Fin (m n)) (f_seq n)),
          (∀ n, HasInternallyConnectedRep (P n)) ∧
          (∀ n, HasConnectedNeighborUnions (P n)) ∧
          (∀ n, BddAbove (Set.range fun x => |f_seq n x - f x|)) ∧
          Filter.Tendsto (fun n => supNormDiff (f_seq n) f) Filter.atTop (nhds 0) ∧
          (∀ n, BddAbove (Set.range fun p : α × α =>
            |mergeHeight (finestAxiomDendrogram (P n)) p.1 p.2 -
              mergeHeight (continuousDendrogram f hf h𝒞) p.1 p.2|)) ∧
          Filter.Tendsto
            (fun n =>
              mergeDistortion (finestAxiomDendrogram (P n)) (continuousDendrogram f hf h𝒞))
            Filter.atTop (nhds 0)) := by rfl

lemma isContinuousAxiomClusterTree_iff {f : α → ℝ} {hf : ∀ x, 0 ≤ f x} {𝒞 : Set (Set α)} :
    IsContinuousAxiomClusterTree f hf 𝒞 ↔
      Continuous f ∧ IsConnected (tsupport f) ∧
        ∃ (h𝒞 : IsClusterTreeOf f 𝒞) (m : ℕ → ℕ) (f_seq : ℕ → α → ℝ)
          (P : ∀ n, PiecewiseConstantRep (ι := Fin (m n)) (f_seq n)),
          (∀ n, HasInternallyConnectedRep (P n)) ∧
          (∀ n, HasConnectedNeighborUnions (P n)) ∧
          (∀ n, BddAbove (Set.range fun x => |f_seq n x - f x|)) ∧
          Filter.Tendsto (fun n => supNormDiff (f_seq n) f) Filter.atTop (nhds 0) ∧
          (∀ n, BddAbove (Set.range fun p : α × α =>
            |mergeHeight (finestAxiomDendrogram (P n)) p.1 p.2 -
              mergeHeight (continuousDendrogram f hf h𝒞) p.1 p.2|)) ∧
          Filter.Tendsto
            (fun n =>
              mergeDistortion (finestAxiomDendrogram (P n)) (continuousDendrogram f hf h𝒞))
            Filter.atTop (nhds 0) := Iff.rfl

private lemma tendsto_mergeDistortion_finestAxiom_hartigan
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) {m : ℕ → ℕ} {f_seq : ℕ → α → ℝ}
    {P : ∀ n, PiecewiseConstantRep (ι := Fin (m n)) (f_seq n)}
    (hint : ∀ n, HasInternallyConnectedRep (P n))
    (hunion : ∀ n, HasConnectedNeighborUnions (P n))
    (hbdd_diff : ∀ n, BddAbove (Set.range fun x => |f_seq n x - f x|))
    (htend_diff : Filter.Tendsto (fun n => supNormDiff (f_seq n) f) Filter.atTop (nhds 0)) :
    (∀ n, BddAbove (Set.range fun p : α × α =>
      |mergeHeight (finestAxiomDendrogram (P n)) p.1 p.2 -
        mergeHeight (hartiganDendrogram f hf) p.1 p.2|)) ∧
    Filter.Tendsto
      (fun n => mergeDistortion (finestAxiomDendrogram (P n)) (hartiganDendrogram f hf))
      Filter.atTop (nhds 0) := by
  have hbdd_md : ∀ n, BddAbove (Set.range fun p : α × α =>
      |mergeHeight (finestAxiomDendrogram (P n)) p.1 p.2 -
        mergeHeight (hartiganDendrogram f hf) p.1 p.2|) := fun n =>
    ⟨supNormDiff (f_seq n) f, by
      rintro _ ⟨p, rfl⟩
      rw [finestAxiomDendrogram_eq_hartiganDendrogram (P n) (hint n) (hunion n)]
      exact abs_mergeHeight_hartigan_sub_le (P n).nonneg hf (hbdd_diff n) p.1 p.2⟩
  refine ⟨hbdd_md, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_diff
    (fun n => mergeDistortion_nonneg _ _ (hbdd_md n)) (fun n => ?_)⟩
  rw [finestAxiomDendrogram_eq_hartiganDendrogram (P n) (hint n) (hunion n)]
  exact mergeDistortion_hartigan_le (P n).nonneg hf (hbdd_diff n)

/-- Theorem 2 (part b): if $f$ admits an axiom cluster tree
$\mathcal{C}$, then Hartigan's cluster tree $\mathcal{H}_f$ is itself an axiom cluster tree
for $f$. -/
theorem hartiganTree_isContinuousAxiomClusterTree {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    {𝒞 : Set (Set α)} (h : IsContinuousAxiomClusterTree f hf 𝒞) :
    IsContinuousAxiomClusterTree f hf (hartiganTree f) := by
  rcases h with ⟨hcont, hsupp, _, m, f_seq, P, hint, hunion, hbdd_diff, htend_diff, _, _⟩
  obtain ⟨hbdd_md, htend_md⟩ :=
    tendsto_mergeDistortion_finestAxiom_hartigan hf hint hunion hbdd_diff htend_diff
  rw [← continuousDendrogram_hartiganTree_eq f hf] at hbdd_md htend_md
  exact ⟨hcont, hsupp, isClusterTree_hartiganTree f, m, f_seq, P, hint, hunion,
    hbdd_diff, htend_diff, hbdd_md, htend_md⟩

/-- Theorem 2 (part a): if $f$ is non-negative, bounded above,
and admits an axiom cluster tree $\mathcal{C}$, then
$d_M((\mathcal{C}, h_f), (\mathcal{H}_f, h_f)) = 0$. -/
theorem mergeDistortion_eq_zero_of_isContinuousAxiomClusterTree
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hbdd_f : BddAbove (Set.range f))
    {𝒞 : Set (Set α)} (h𝒞 : IsClusterTreeOf f 𝒞)
    (h : IsContinuousAxiomClusterTree f hf 𝒞) :
    mergeDistortion (continuousDendrogram f hf h𝒞) (hartiganDendrogram f hf) = 0 := by
  rcases h with ⟨_, _, h𝒞', m, f_seq, P, hint, hunion, hbdd_diff, htend_diff, hbdd_md, htend_md⟩
  have hdend_eq : continuousDendrogram f hf h𝒞 = continuousDendrogram f hf h𝒞' := rfl
  rw [hdend_eq]
  obtain ⟨hbdd_h, htend_h⟩ :=
    tendsto_mergeDistortion_finestAxiom_hartigan hf hint hunion hbdd_diff htend_diff
  have hbdd_ch : BddAbove (Set.range fun p : α × α =>
      |mergeHeight (continuousDendrogram f hf h𝒞') p.1 p.2 -
        mergeHeight (hartiganDendrogram f hf) p.1 p.2|) := by
    refine ⟨sSup (Set.range f), ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 := mergeHeight_continuousDendrogram_nonneg hf h𝒞' p.1 p.2
    have h2 := mergeHeight_continuousDendrogram_le_sSup hf hbdd_f h𝒞' p.1 p.2
    have h3 := mergeHeight_hartiganDendrogram_nonneg hf p.1 p.2
    have h4 := mergeHeight_continuousDendrogram_le_sSup hf hbdd_f
      (isClusterTree_hartiganTree f) p.1 p.2
    rw [continuousDendrogram_hartiganTree_eq] at h4
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  apply le_antisymm _ (mergeDistortion_nonneg _ _ hbdd_ch)
  have hle_seq : ∀ n,
      mergeDistortion (continuousDendrogram f hf h𝒞') (hartiganDendrogram f hf) ≤
        mergeDistortion (finestAxiomDendrogram (P n)) (continuousDendrogram f hf h𝒞') +
          mergeDistortion (finestAxiomDendrogram (P n)) (hartiganDendrogram f hf) := by
    intro n
    have hbdd_symm : BddAbove (Set.range fun p : α × α =>
        |mergeHeight (continuousDendrogram f hf h𝒞') p.1 p.2 -
          mergeHeight (finestAxiomDendrogram (P n)) p.1 p.2|) := by
      simpa only [abs_sub_comm] using hbdd_md n
    calc mergeDistortion (continuousDendrogram f hf h𝒞') (hartiganDendrogram f hf)
        ≤ mergeDistortion (continuousDendrogram f hf h𝒞') (finestAxiomDendrogram (P n)) +
            mergeDistortion (finestAxiomDendrogram (P n)) (hartiganDendrogram f hf) :=
          mergeDistortion_triangle _ _ _ hbdd_symm (hbdd_h n)
      _ = mergeDistortion (finestAxiomDendrogram (P n)) (continuousDendrogram f hf h𝒞') +
            mergeDistortion (finestAxiomDendrogram (P n)) (hartiganDendrogram f hf) := by
          rw [mergeDistortion_symm]
  have hlim : Filter.Tendsto (fun n =>
      mergeDistortion (finestAxiomDendrogram (P n)) (continuousDendrogram f hf h𝒞') +
        mergeDistortion (finestAxiomDendrogram (P n)) (hartiganDendrogram f hf))
      Filter.atTop (nhds 0) := by
    simpa using htend_md.add htend_h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hle_seq)

end ContinuousEquivalence

/-! ### Uniform Approximation Conditions (Proposition 2) -/

section UniformApprox

private lemma hasConnectedNeighborUnions_of_partition {Ω : Type*} [TopologicalSpace Ω]
    {ι : Type*} {A : ι → Set Ω}
    (hdisj : Pairwise (Function.onFun Disjoint A)) (huniv : (⋃ i, A i) = Set.univ)
    (hconn : ∀ i, IsConnected (A i)) (hiconn : ∀ i, IsConnected (interior (A i)))
    (hreg : ∀ i, A i ⊆ closure (interior (A i))) {i j : ι}
    (hnb : AreNeighbors (A i) (A j)) :
    IsConnected (A i ∪ A j) := by
  set V := interior (closure (A i) ∪ closure (A j))
  have hV_sub : V ⊆ A i ∪ A j := by
    intro x hxV
    rcases Set.mem_iUnion.mp (huniv ▸ Set.mem_univ x) with ⟨k, hxk⟩
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hxk)
    · by_cases hkj : k = j
      · exact Or.inr (hkj ▸ hxk)
      · exfalso
        rcases mem_closure_iff.mp (hreg k hxk) V isOpen_interior hxV with ⟨y, hyV, hy_int⟩
        have hy_cl : y ∈ closure (A i ∪ A j) :=
          (closure_union (s := A i) (t := A j)) ▸ interior_subset hyV
        rcases mem_closure_iff.mp hy_cl (interior (A k)) isOpen_interior hy_int with
          ⟨w, hw_int, hw_ij⟩
        rcases hw_ij with hwi | hwj
        · exact Set.disjoint_left.mp (hdisj hki) (interior_subset hw_int) hwi
        · exact Set.disjoint_left.mp (hdisj hkj) (interior_subset hw_int) hwj
  have hVAi : (V ∩ A i).Nonempty := by
    rcases (hiconn i).nonempty with ⟨x, hx⟩
    exact ⟨x, interior_mono (subset_closure.trans Set.subset_union_left) hx, interior_subset hx⟩
  have hVAj : ((V ∪ A i) ∩ A j).Nonempty := by
    rcases (hiconn j).nonempty with ⟨x, hx⟩
    exact ⟨x, Or.inl (interior_mono (subset_closure.trans Set.subset_union_right) hx),
      interior_subset hx⟩
  have hunion_eq : (V ∪ A i) ∪ A j = A i ∪ A j := by
    ext x
    exact ⟨by rintro ((hxV | hxi) | hxj); exacts [hV_sub hxV, Or.inl hxi, Or.inr hxj],
      by rintro (hxi | hxj); exacts [Or.inl (Or.inr hxi), Or.inr hxj]⟩
  rw [← hunion_eq]
  exact ((areNeighbors_iff.mp hnb).union hVAi (hconn i)).union hVAj (hconn j)

private lemma isConnected_interior_biUnion_closure_of_connected_subset
    {Ω : Type*} [TopologicalSpace Ω] {ι : Type*} {A : ι → Set Ω}
    (hint : HasInternallyConnectedProperty (Set.range A))
    (hconn : ∀ i, IsConnected (A i)) (hiconn : ∀ i, IsConnected (interior (A i)))
    (hreg : ∀ i, A i ⊆ closure (interior (A i)))
    {I : Set ι} (hIfin : I.Finite) {K : Set Ω} (hK : IsConnected K)
    (hKI : K ⊆ ⋃ i ∈ I, A i) (hIK : ∀ i ∈ I, (A i ∩ K).Nonempty) :
    IsConnected (interior (⋃ i ∈ I, closure (A i))) := by
  set W := ⋃ i ∈ I, closure (A i)
  have hcl_sub_W : ∀ {i : ι}, i ∈ I → closure (A i) ⊆ W := fun hi =>
    Set.subset_biUnion_of_mem (u := fun j => closure (A j)) hi
  have hI_ne : I.Nonempty := by
    rcases hK.nonempty with ⟨x, hx⟩
    rcases Set.mem_iUnion₂.mp (hKI hx) with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  have hW_ne : (interior W).Nonempty := by
    rcases hI_ne with ⟨i, hi⟩
    rcases (hiconn i).nonempty with ⟨x, hx⟩
    exact ⟨x, interior_mono (subset_closure.trans (hcl_sub_W hi)) hx⟩
  refine ⟨hW_ne, fun O₁ O₂ hO₁ hO₂ hcov hne₁ hne₂ => ?_⟩
  by_contra hdisj_int
  rw [Set.not_nonempty_iff_eq_empty] at hdisj_int
  have hsplit : ∀ i ∈ I, interior (A i) ⊆ O₁ ∨ interior (A i) ⊆ O₂ := by
    intro i hi
    have hsub : interior (A i) ⊆ O₁ ∪ O₂ :=
      (interior_mono (subset_closure.trans (hcl_sub_W hi))).trans hcov
    by_cases h1 : (interior (A i) ∩ O₁).Nonempty
    · by_cases h2 : (interior (A i) ∩ O₂).Nonempty
      · exfalso
        rcases (hiconn i).isPreconnected O₁ O₂ hO₁ hO₂ hsub h1 h2 with ⟨x, hxi, hx1, hx2⟩
        have hmem : x ∈ interior W ∩ (O₁ ∩ O₂) :=
          ⟨interior_mono (subset_closure.trans (hcl_sub_W hi)) hxi, hx1, hx2⟩
        rw [hdisj_int] at hmem
        exact hmem
      · rw [Set.not_nonempty_iff_eq_empty] at h2
        left
        refine fun x hx => (hsub hx).resolve_right fun hx2 => ?_
        have hmem : x ∈ interior (A i) ∩ O₂ := ⟨hx, hx2⟩
        rw [h2] at hmem
        exact hmem
    · rw [Set.not_nonempty_iff_eq_empty] at h1
      right
      refine fun x hx => (hsub hx).resolve_left fun hx1 => ?_
      have hmem : x ∈ interior (A i) ∩ O₁ := ⟨hx, hx1⟩
      rw [h1] at hmem
      exact hmem
  let I₁ : Set ι := {i ∈ I | interior (A i) ⊆ O₁}
  let I₂ : Set ι := {i ∈ I | interior (A i) ⊆ O₂}
  have hI₁_ne : I₁.Nonempty := by
    rcases hne₁ with ⟨x, hxW, hxO₁⟩
    rcases Set.mem_iUnion₂.mp (interior_subset hxW) with ⟨i, hi, hxi⟩
    have hxi' : x ∈ closure (interior (A i)) := closure_minimal (hreg i) isClosed_closure hxi
    rcases mem_closure_iff.mp hxi' O₁ hO₁ hxO₁ with ⟨y, hyO₁, hy_int⟩
    refine ⟨i, hi, (hsplit i hi).resolve_right fun h2 => ?_⟩
    have hmem : y ∈ interior W ∩ (O₁ ∩ O₂) :=
      ⟨interior_mono (subset_closure.trans (hcl_sub_W hi)) hy_int, hyO₁, h2 hy_int⟩
    rw [hdisj_int] at hmem
    exact hmem
  have hI₂_ne : I₂.Nonempty := by
    rcases hne₂ with ⟨x, hxW, hxO₂⟩
    rcases Set.mem_iUnion₂.mp (interior_subset hxW) with ⟨i, hi, hxi⟩
    have hxi' : x ∈ closure (interior (A i)) := closure_minimal (hreg i) isClosed_closure hxi
    rcases mem_closure_iff.mp hxi' O₂ hO₂ hxO₂ with ⟨y, hyO₂, hy_int⟩
    refine ⟨i, hi, (hsplit i hi).resolve_left fun h1 => ?_⟩
    have hmem : y ∈ interior W ∩ (O₁ ∩ O₂) :=
      ⟨interior_mono (subset_closure.trans (hcl_sub_W hi)) hy_int, h1 hy_int, hyO₂⟩
    rw [hdisj_int] at hmem
    exact hmem
  let C₁ : Set Ω := ⋃ i ∈ I₁, closure (A i)
  let C₂ : Set Ω := ⋃ j ∈ I₂, closure (A j)
  have hC₁_closed : IsClosed C₁ :=
    (hIfin.subset fun _ hi => (Set.mem_sep_iff.mp hi).1).isClosed_biUnion
      fun _ _ => isClosed_closure
  have hC₂_closed : IsClosed C₂ :=
    (hIfin.subset fun _ hj => (Set.mem_sep_iff.mp hj).1).isClosed_biUnion
      fun _ _ => isClosed_closure
  have hex_inter : (K ∩ (C₁ ∩ C₂)).Nonempty := by
    by_contra h12
    rw [Set.not_nonempty_iff_eq_empty] at h12
    have hKsub : K ⊆ C₁ᶜ ∪ C₂ᶜ := by
      intro x hxK
      by_cases hx1 : x ∈ C₁
      · exact Or.inr fun hx2 => by
          have hmem : x ∈ K ∩ (C₁ ∩ C₂) := ⟨hxK, hx1, hx2⟩
          rw [h12] at hmem
          exact hmem
      · exact Or.inl hx1
    have hKC₁' : (K ∩ C₁ᶜ).Nonempty := by
      rcases hI₂_ne with ⟨j, hj₂⟩
      rcases hIK j hj₂.1 with ⟨x, hxj, hxK⟩
      refine ⟨x, hxK, fun hx1 => ?_⟩
      have hmem : x ∈ K ∩ (C₁ ∩ C₂) :=
        ⟨hxK, hx1, Set.mem_biUnion hj₂ (subset_closure hxj)⟩
      rw [h12] at hmem
      exact hmem
    have hKC₂' : (K ∩ C₂ᶜ).Nonempty := by
      rcases hI₁_ne with ⟨i, hi₁⟩
      rcases hIK i hi₁.1 with ⟨x, hxi, hxK⟩
      refine ⟨x, hxK, fun hx2 => ?_⟩
      have hmem : x ∈ K ∩ (C₁ ∩ C₂) :=
        ⟨hxK, Set.mem_biUnion hi₁ (subset_closure hxi), hx2⟩
      rw [h12] at hmem
      exact hmem
    rcases hK.isPreconnected C₁ᶜ C₂ᶜ hC₁_closed.isOpen_compl hC₂_closed.isOpen_compl
        hKsub hKC₁' hKC₂' with ⟨z, hzK, hz1, hz2⟩
    rcases Set.mem_iUnion₂.mp (hKI hzK) with ⟨i, hi, hzi⟩
    rcases hsplit i hi with h1 | h2
    · exact hz1 (Set.mem_biUnion ⟨hi, h1⟩ (subset_closure hzi))
    · exact hz2 (Set.mem_biUnion ⟨hi, h2⟩ (subset_closure hzi))
  rcases hex_inter with ⟨z, _, hz1, hz2⟩
  rcases Set.mem_iUnion₂.mp hz1 with ⟨i, hi₁, hzi⟩
  rcases Set.mem_iUnion₂.mp hz2 with ⟨j, hj₂, hzj⟩
  have hnb : AreNeighbors (A i) (A j) :=
    (hasInternallyConnectedProperty_iff.mp hint) (A i) ⟨i, rfl⟩ (A j) ⟨j, rfl⟩
      ((hconn i).closure.union ⟨z, hzi, hzj⟩ (hconn j).closure)
  have hnb_sub : interior (closure (A i) ∪ closure (A j)) ⊆ O₁ ∪ O₂ :=
    (interior_mono (Set.union_subset (hcl_sub_W hi₁.1) (hcl_sub_W hj₂.1))).trans hcov
  have hnb₁ : (interior (closure (A i) ∪ closure (A j)) ∩ O₁).Nonempty := by
    rcases (hiconn i).nonempty with ⟨x, hx⟩
    exact ⟨x, interior_mono (subset_closure.trans Set.subset_union_left) hx, hi₁.2 hx⟩
  have hnb₂ : (interior (closure (A i) ∪ closure (A j)) ∩ O₂).Nonempty := by
    rcases (hiconn j).nonempty with ⟨x, hx⟩
    exact ⟨x, interior_mono (subset_closure.trans Set.subset_union_right) hx, hj₂.2 hx⟩
  rcases (areNeighbors_iff.mp hnb).isPreconnected O₁ O₂ hO₁ hO₂ hnb_sub hnb₁ hnb₂ with
    ⟨x, hx_nb, hx1, hx2⟩
  have hmem : x ∈ interior W ∩ (O₁ ∩ O₂) :=
    ⟨interior_mono (Set.union_subset (hcl_sub_W hi₁.1) (hcl_sub_W hj₂.1)) hx_nb, hx1, hx2⟩
  rw [hdisj_int] at hmem
  exact hmem

/-- Proposition 2 (single tolerance $\eta > 0$): on a proper
metric space with the internally connected partition property, any continuous non-negative
function $f$ with bounded upper level sets and connected upper $\lambda$-level sets for small
$\lambda > 0$ can be uniformly approximated within $\eta$ by a piecewise constant function
$g \in \mathcal{F}_{\mathrm{int}}$ with connected neighbor unions. -/
theorem exists_uniformApprox_piecewiseConstant {Ω : Type*} [MetricSpace Ω] [ProperSpace Ω]
    (hpart : HasInternallyConnectedPartitionProperty Ω)
    {f : Ω → ℝ} (hcont : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hbdd : ∀ lam > 0, Bornology.IsBounded (upperLevelSet f lam))
    (hconn : ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo 0 lam₀, IsConnected (upperLevelSet f lam))
    {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (g : Ω → ℝ) (P : PiecewiseConstantRep (ι := Fin m) g),
      HasInternallyConnectedRep P ∧
      HasConnectedNeighborUnions P ∧
      BddAbove (Set.range fun x => |g x - f x|) ∧
      supNormDiff g f ≤ η := by
  classical
  rcases hconn with ⟨lam₀, hlam₀, hconn_small⟩
  set η' := min η (lam₀ / 2)
  have hη' : 0 < η' := lt_min hη (half_pos hlam₀)
  have hη'_lt : η' < lam₀ := (min_le_right _ _).trans_lt (half_lt_self hlam₀)
  have hη'_le : η' ≤ η := min_le_left _ _
  set K := upperLevelSet f η'
  have hK_conn : IsConnected K := hconn_small η' ⟨hη', hη'_lt⟩
  have hΩ_ne : Nonempty Ω := hK_conn.nonempty.to_type
  have hK_compact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded
      (by dsimp [K]; rw [upperLevelSet_def]; exact isClosed_Ici.preimage hcont)
      (hbdd η' hη')
  set K₁ := Metric.cthickening 1 K
  have hK₁_compact : IsCompact K₁ := hK_compact.cthickening
  have hK₁_eq : K₁ = ⋃ x ∈ K, Metric.closedBall x 1 :=
    hK_compact.cthickening_eq_biUnion_closedBall zero_le_one
  rcases Metric.uniformContinuousOn_iff.mp
      (hK₁_compact.uniformContinuousOn_of_continuous hcont.continuousOn) η' hη' with
    ⟨δ, hδ, hδ_unif⟩
  set ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hε_le_one : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  rcases (hasInternallyConnectedPartitionProperty_iff.mp hpart).2 ε hε with
    ⟨ι, A, hA_disj, hA_univ, hA_lf, hA_int, hA_conn, hA_iconn, hA_reg, hA_bdd⟩
  set I : Set ι := {i | (A i ∩ K).Nonempty}
  have hI_fin : I.Finite := hA_lf.finite_nonempty_inter_compact hK_compact
  have hKI : K ⊆ ⋃ i ∈ I, A i := by
    intro x hxK
    rcases Set.mem_iUnion.mp (hA_univ ▸ Set.mem_univ x) with ⟨i, hxi⟩
    exact Set.mem_biUnion ⟨x, hxi, hxK⟩ hxi
  have hIK₁ : (⋃ i ∈ I, A i) ⊆ K₁ := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, ⟨x, hxi, hxK⟩, hyi⟩
    rw [hK₁_eq]
    refine Set.mem_biUnion hxK (Metric.mem_closedBall.mpr ?_)
    calc dist y x ≤ Metric.diam (A i) := Metric.dist_le_diam_of_mem (hA_bdd i).1 hyi hxi
      _ ≤ ε := (hA_bdd i).2
      _ ≤ 1 := hε_le_one
  have hcl_sub_K₁ : ∀ i ∈ I, closure (A i) ⊆ K₁ := fun i hi =>
    closure_minimal ((Set.subset_biUnion_of_mem hi).trans hIK₁) Metric.isClosed_cthickening
  have hf_bdd_on_Ai : ∀ i ∈ I, BddAbove (f '' A i) := by
    intro i hi
    obtain ⟨M, hM⟩ := (hK₁_compact.image hcont).bddAbove
    exact ⟨M, by rintro _ ⟨x, hxi, rfl⟩; exact hM (Set.mem_image_of_mem f
      (hIK₁ (Set.mem_biUnion hi hxi)))⟩
  have hval_ge_η' : ∀ i ∈ I, η' ≤ sSup (f '' A i) := by
    rintro i ⟨x, hxi, hxK⟩
    exact (mem_upperLevelSet.mp hxK).trans
      (le_csSup (hf_bdd_on_Ai i ⟨x, hxi, hxK⟩) (Set.mem_image_of_mem f hxi))
  have hval_sub_le : ∀ i ∈ I, ∀ x ∈ A i, |sSup (f '' A i) - f x| ≤ η' := by
    intro i hi x hxi
    have hcl_comp : IsCompact (closure (A i)) :=
      hK₁_compact.of_isClosed_subset isClosed_closure (hcl_sub_K₁ i hi)
    rcases hcl_comp.exists_isMaxOn (hA_conn i).nonempty.closure hcont.continuousOn with
      ⟨z, hz_cl, hz_max⟩
    have hsup_le_fz : sSup (f '' A i) ≤ f z := by
      refine csSup_le ((hA_conn i).nonempty.image f) ?_
      rintro _ ⟨w, hwi, rfl⟩
      exact hz_max (subset_closure hwi)
    have hfx_le_sup : f x ≤ sSup (f '' A i) :=
      le_csSup (hf_bdd_on_Ai i hi) (Set.mem_image_of_mem f hxi)
    have hzx_dist : dist z x < δ := by
      calc dist z x ≤ Metric.diam (closure (A i)) :=
            Metric.dist_le_diam_of_mem (hA_bdd i).1.closure hz_cl (subset_closure hxi)
        _ = Metric.diam (A i) := Metric.diam_closure (A i)
        _ ≤ ε := (hA_bdd i).2
        _ < δ := hε_lt_δ
    have hfz_fx : dist (f z) (f x) < η' :=
      hδ_unif z (hcl_sub_K₁ i hi hz_cl) x (hcl_sub_K₁ i hi (subset_closure hxi)) hzx_dist
    rw [Real.dist_eq] at hfz_fx
    rw [abs_le]
    exact ⟨by linarith, by linarith [(abs_le.mp hfz_fx.le).2]⟩
  let _ : Fintype I := hI_fin.fintype
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let reg : Fin m → Set Ω := fun k => A (e k).1
  let val : Fin m → ℝ := fun k => sSup (f '' A (e k).1)
  let g : Ω → ℝ := fun x => ∑ k : Fin m, if x ∈ reg k then val k else 0
  have hreg_inj : Function.Injective fun k : Fin m => (e k).1 :=
    Subtype.val_injective.comp e.injective
  have hunion_reg : (⋃ k : Fin m, reg k) = ⋃ i ∈ I, A i := by
    ext x
    simp only [reg, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨k, hxk⟩ => ⟨(e k).1, (e k).2, hxk⟩,
      fun ⟨i, hi, hxi⟩ => ⟨e.symm ⟨i, hi⟩, by simpa using hxi⟩⟩
  have hunion_cl : (⋃ k : Fin m, closure (reg k)) = ⋃ i ∈ I, closure (A i) := by
    ext x
    simp only [reg, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨k, hxk⟩ => ⟨(e k).1, (e k).2, hxk⟩,
      fun ⟨i, hi, hxi⟩ => ⟨e.symm ⟨i, hi⟩, by simpa using hxi⟩⟩
  let P : PiecewiseConstantRep (ι := Fin m) g :=
    { regions := reg
      values := val
      values_pos := fun k => hη'.trans_le (hval_ge_η' (e k).1 (e k).2)
      regions_connected := fun k => hA_conn (e k).1
      regions_bounded := fun k => (hA_bdd (e k).1).1
      regions_interior_connected := fun k => hA_iconn (e k).1
      regions_disjoint := fun k₁ k₂ hne => hA_disj (hreg_inj.ne hne)
      support_interior_connected := by
        rw [hunion_cl]
        exact isConnected_interior_biUnion_closure_of_connected_subset
          hA_int hA_conn hA_iconn hA_reg hI_fin hK_conn hKI (fun i hi => hi)
      eq_sum := fun _ => rfl }
  have hP_int : HasInternallyConnectedRep P := by
    rw [hasInternallyConnectedRep_iff, hasInternallyConnectedProperty_iff]
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hconn12
    exact (hasInternallyConnectedProperty_iff.mp hA_int)
      (A (e k₁).1) ⟨(e k₁).1, rfl⟩ (A (e k₂).1) ⟨(e k₂).1, rfl⟩ hconn12
  have hP_union : HasConnectedNeighborUnions P := by
    rw [hasConnectedNeighborUnions_iff]
    intro k₁ k₂ hnb
    exact hasConnectedNeighborUnions_of_partition hA_disj hA_univ hA_conn hA_iconn hA_reg hnb
  have hpt_le : ∀ x : Ω, |g x - f x| ≤ η' := by
    intro x
    by_cases hxU : x ∈ ⋃ k : Fin m, reg k
    · rcases Set.mem_iUnion.mp hxU with ⟨k, hxk⟩
      rw [P.apply_of_mem hxk]
      exact hval_sub_le (e k).1 (e k).2 x hxk
    · have hx_not : ∀ k : Fin m, x ∉ reg k := fun k hxk => hxU (Set.mem_iUnion.mpr ⟨k, hxk⟩)
      rw [P.apply_of_not_mem hx_not, zero_sub, abs_neg, abs_of_nonneg (hf x)]
      have hx_not_K : x ∉ K := fun hxK => hxU (hunion_reg ▸ hKI hxK)
      rw [mem_upperLevelSet, not_le] at hx_not_K
      exact hx_not_K.le
  have hbdd_diff : BddAbove (Set.range fun x => |g x - f x|) :=
    ⟨η', by rintro _ ⟨x, rfl⟩; exact hpt_le x⟩
  have hsup_le : supNormDiff g f ≤ η := by
    rw [supNormDiff_def]
    exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hpt_le x)).trans hη'_le
  exact ⟨m, g, P, hP_int, hP_union, hbdd_diff, hsup_le⟩

/-- Proposition 2 (sequential form): under the hypotheses of
`exists_uniformApprox_piecewiseConstant`, there exists a sequence $(f_n) \subseteq
\mathcal{F}_{\mathrm{int}}$ with connected neighbor unions converging uniformly to $f$. -/
theorem exists_tendsto_uniformApprox_piecewiseConstant
    {Ω : Type*} [MetricSpace Ω] [ProperSpace Ω]
    (hpart : HasInternallyConnectedPartitionProperty Ω)
    {f : Ω → ℝ} (hcont : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hbdd : ∀ lam > 0, Bornology.IsBounded (upperLevelSet f lam))
    (hconn : ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo 0 lam₀, IsConnected (upperLevelSet f lam)) :
    ∃ (m : ℕ → ℕ) (f_seq : ℕ → Ω → ℝ)
      (P : ∀ n, PiecewiseConstantRep (ι := Fin (m n)) (f_seq n)),
      (∀ n, HasInternallyConnectedRep (P n)) ∧
      (∀ n, HasConnectedNeighborUnions (P n)) ∧
      (∀ n, BddAbove (Set.range fun x => |f_seq n x - f x|)) ∧
      Filter.Tendsto (fun n => supNormDiff (f_seq n) f) Filter.atTop (nhds 0) := by
  have hex : ∀ n : ℕ, ∃ (m : ℕ) (g : Ω → ℝ) (P : PiecewiseConstantRep (ι := Fin m) g),
      HasInternallyConnectedRep P ∧
      HasConnectedNeighborUnions P ∧
      BddAbove (Set.range fun x => |g x - f x|) ∧
      supNormDiff g f ≤ 1 / ((n : ℝ) + 1) :=
    fun n => exists_uniformApprox_piecewiseConstant hpart hcont hf hbdd hconn
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose m f_seq P hint hunion hbdd_diff hsup_le using hex
  have htend_bound :
      Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 0) using 2 with n
    simp
  exact ⟨m, f_seq, P, hint, hunion, hbdd_diff,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_bound
      (fun n => supNormDiff_nonneg (hbdd_diff n)) hsup_le⟩

/-- Proposition 2 + Theorem 2:
under the uniform-approximation hypotheses on a proper metric space with the internally connected
partition property and connected support $\mathrm{supp}(f)$, Hartigan's cluster tree
$\mathcal{H}_f$ is a continuous axiom cluster tree (`IsContinuousAxiomClusterTree`). -/
theorem isContinuousAxiomClusterTree_hartiganTree_of_uniformApprox
    {Ω : Type*} [MetricSpace Ω] [ProperSpace Ω]
    (hpart : HasInternallyConnectedPartitionProperty Ω)
    {f : Ω → ℝ} (hcont : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hbdd : ∀ lam > 0, Bornology.IsBounded (upperLevelSet f lam))
    (hconn : ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo 0 lam₀, IsConnected (upperLevelSet f lam))
    (hsupp : IsConnected (tsupport f)) :
    IsContinuousAxiomClusterTree f hf (hartiganTree f) := by
  obtain ⟨m, f_seq, P, hint, hunion, hbdd_diff, htend_diff⟩ :=
    exists_tendsto_uniformApprox_piecewiseConstant hpart hcont hf hbdd hconn
  obtain ⟨hbdd_md, htend_md⟩ :=
    tendsto_mergeDistortion_finestAxiom_hartigan hf hint hunion hbdd_diff htend_diff
  rw [← continuousDendrogram_hartiganTree_eq f hf] at hbdd_md htend_md
  exact ⟨hcont, hsupp, isClusterTree_hartiganTree f, m, f_seq, P, hint, hunion,
    hbdd_diff, htend_diff, hbdd_md, htend_md⟩

end UniformApprox

/-! ### Functions with Disconnected Support (Section 4.2) -/

section DisconnectedSupport

section PiecewiseSum

variable {α : Type*} [TopologicalSpace α] {κ : Type*}

private lemma apply_sum_eq_component_of_mem_tsupport [Fintype κ] {f_j : κ → α → ℝ}
    (hdisj_supp : ∀ j k, j ≠ k → Disjoint (tsupport (f_j j)) (tsupport (f_j k)))
    {j : κ} {x : α} (hx : x ∈ tsupport (f_j j)) :
    (∑ k, f_j k x) = f_j j x := by
  refine Finset.sum_eq_single j (fun _ _ hkj => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
  by_contra hne
  exact Set.disjoint_left.mp (hdisj_supp j _ hkj.symm) hx (subset_tsupport (f_j _) hne)

variable [Bornology α] {ι : κ → Type*} [∀ j, Fintype (ι j)]

private lemma not_areNeighbors_of_disjoint_tsupport {f_j : κ → α → ℝ}
    (P_j : ∀ j, PiecewiseConstantRep (ι := ι j) (f_j j))
    (hdisj_supp : ∀ j k, j ≠ k → Disjoint (tsupport (f_j j)) (tsupport (f_j k)))
    {j k : κ} (hjk : j ≠ k) (i₁ : ι j) (i₂ : ι k) :
    ¬AreNeighbors ((P_j j).regions i₁) ((P_j k).regions i₂) := by
  intro hnb
  rcases nonempty_closure_inter_of_areNeighbors
      ((P_j j).regions_interior_connected i₁).nonempty
      ((P_j k).regions_interior_connected i₂).nonempty hnb with ⟨x, hx₁, hx₂⟩
  have hx_supp₁ : x ∈ tsupport (f_j j) :=
    (P_j j).tsupport_eq ▸ Set.mem_iUnion.mpr ⟨i₁, hx₁⟩
  have hx_supp₂ : x ∈ tsupport (f_j k) :=
    (P_j k).tsupport_eq ▸ Set.mem_iUnion.mpr ⟨i₂, hx₂⟩
  exact Set.disjoint_left.mp (hdisj_supp j k hjk) hx_supp₁ hx_supp₂

variable [Fintype κ]

/-- A finite piecewise-constant decomposition $f = \sum_{i \in \iota} \lambda_i \mathbf{1}_{A_i}$
into pairwise disjoint bounded connected regions $A_i$ with connected interiors, without
requiring $\mathrm{int}(\mathrm{supp}(f))$ to be connected (used for finite sums of disjointly
supported piecewise-constant densities in Section 4.2). -/
structure PiecewiseConstantDecomposition {ι : Type*} [Fintype ι] (f : α → ℝ) where
  /-- The constant-density regions $A_i$. -/
  regions : ι → Set α
  /-- The positive density values $\lambda_i > 0$. -/
  values : ι → ℝ
  /-- Positivity $\lambda_i > 0$. -/
  values_pos : ∀ i, 0 < values i
  /-- Connectedness of each region $A_i$. -/
  regions_connected : ∀ i, IsConnected (regions i)
  /-- Boundedness of each region $A_i$. -/
  regions_bounded : ∀ i, Bornology.IsBounded (regions i)
  /-- Connectedness of $\mathrm{int}(A_i)$. -/
  regions_interior_connected : ∀ i, IsConnected (interior (regions i))
  /-- Pairwise disjointness of the regions $A_i$. -/
  regions_disjoint : Pairwise (Function.onFun Disjoint regions)
  /-- Representation $f(x) = \sum_{i \in \iota} \lambda_i \mathbf{1}_{A_i}(x)$. -/
  eq_sum : ∀ x, f x = by classical exact ∑ i, if x ∈ regions i then values i else 0

/-- Forget the connected-support hypothesis of a `PiecewiseConstantRep` to obtain a
`PiecewiseConstantDecomposition`. -/
def PiecewiseConstantRep.toDecomposition {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantRep (ι := ι) f) : PiecewiseConstantDecomposition (ι := ι) f where
  regions := P.regions
  values := P.values
  values_pos := P.values_pos
  regions_connected := P.regions_connected
  regions_bounded := P.regions_bounded
  regions_interior_connected := P.regions_interior_connected
  regions_disjoint := P.regions_disjoint
  eq_sum := P.eq_sum

/-- Axiom (A1) for a piecewise-constant decomposition `P`. -/
def SatisfiesDecompAxiom1 {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantDecomposition (ι := ι) f) (C : Set α) : Prop :=
  ∀ i j, P.regions i ⊆ C → P.regions j ⊆ C →
    Relation.ReflTransGen
      (fun a b => P.regions a ⊆ C ∧ P.regions b ⊆ C ∧ AreNeighbors (P.regions a) (P.regions b))
      i j

/-- Axiom (A2) for a piecewise-constant decomposition `P`. -/
def SatisfiesDecompAxiom2 {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantDecomposition (ι := ι) f) (C : Set α) : Prop :=
  ∃ I : Set ι, I.Nonempty ∧ C = ⋃ i ∈ I, P.regions i

/-- Region neighborhood $\mathcal{N}(C) = \bigcup_{A_i \subseteq C} \mathcal{N}(A_i)$ for a
piecewise-constant decomposition `P`. -/
def decompClusterNeighborhood {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantDecomposition (ι := ι) f) (C : Set α) : Set α :=
  ⋃₀ {N | ∃ i, P.regions i ⊆ C ∧ N = regionNeighborhood (Set.range P.regions) (P.regions i)}

lemma mem_decompClusterNeighborhood {f : α → ℝ} {ι : Type*} [Fintype ι]
    {P : PiecewiseConstantDecomposition (ι := ι) f} {C : Set α} {y : α} :
    y ∈ decompClusterNeighborhood P C ↔
      ∃ i j, P.regions i ⊆ C ∧ AreNeighbors (P.regions i) (P.regions j) ∧ y ∈ P.regions j := by
  simp only [decompClusterNeighborhood, Set.mem_sUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨i, hiC, rfl⟩, hyN⟩
    rcases mem_regionNeighborhood.mp hyN with ⟨B, ⟨j, rfl⟩, hnb, hyB⟩
    exact ⟨i, j, hiC, hnb, hyB⟩
  · rintro ⟨i, j, hiC, hnb, hyj⟩
    exact ⟨regionNeighborhood (Set.range P.regions) (P.regions i), ⟨i, hiC, rfl⟩,
      mem_regionNeighborhood.mpr ⟨P.regions j, ⟨j, rfl⟩, hnb, hyj⟩⟩

/-- Axiom (A3) for a piecewise-constant decomposition `P`. -/
def SatisfiesDecompAxiom3 {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantDecomposition (ι := ι) f) (C : Set α) : Prop :=
  ∀ y ∈ decompClusterNeighborhood P C \ C, f y < hartiganHeight f C

/-- A connected set $C \subseteq \alpha$ is an axiom cluster of a piecewise-constant
decomposition `P` if it satisfies Axioms (A1), (A2), and (A3). -/
def IsDecompAxiomCluster {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantDecomposition (ι := ι) f) (C : Set α) : Prop :=
  IsConnected C ∧ SatisfiesDecompAxiom1 P C ∧ SatisfiesDecompAxiom2 P C ∧ SatisfiesDecompAxiom3 P C

/-- The finest axiom cluster tree $\mathcal{C}_f^*$ of a piecewise-constant decomposition `P`. -/
def finestDecompAxiomClusterTree {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantDecomposition (ι := ι) f) : Set (Set α) :=
  {C | IsDecompAxiomCluster P C}

@[simp, grind =]
lemma mem_finestDecompAxiomClusterTree {f : α → ℝ} {ι : Type*} [Fintype ι]
    {P : PiecewiseConstantDecomposition (ι := ι) f} {C : Set α} :
    C ∈ finestDecompAxiomClusterTree P ↔ IsDecompAxiomCluster P C := Iff.rfl

lemma decompClusterNeighborhood_toDecomposition {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) :
    decompClusterNeighborhood P.toDecomposition C = clusterNeighborhood P C := by
  ext y
  simp [mem_decompClusterNeighborhood, mem_clusterNeighborhood,
    PiecewiseConstantRep.toDecomposition]

/-- On a connected-support representation `P : PiecewiseConstantRep f`,
`finestDecompAxiomClusterTree P.toDecomposition` coincides with `finestAxiomClusterTree P`. -/
lemma finestDecompAxiomClusterTree_toDecomposition {f : α → ℝ} {ι : Type*} [Fintype ι]
    (P : PiecewiseConstantRep (ι := ι) f) :
    finestDecompAxiomClusterTree P.toDecomposition = finestAxiomClusterTree P := by
  ext C
  simp only [mem_finestDecompAxiomClusterTree, IsDecompAxiomCluster, SatisfiesDecompAxiom1,
    SatisfiesDecompAxiom2, SatisfiesDecompAxiom3, decompClusterNeighborhood_toDecomposition,
    mem_finestAxiomClusterTree, isAxiomCluster_def, satisfiesAxiom1_def, satisfiesAxiom2_def,
    satisfiesAxiom3_def]
  simp only [PiecewiseConstantRep.toDecomposition]

/-- Combine finitely many pairwise-disjoint piecewise constant representations $P_j$ into a single
piecewise-constant decomposition of $\sum_j f_j$ on $\Sigma j, \iota_j$. -/
def combinedPiecewiseConstantDecomposition {f_j : κ → α → ℝ}
    (P_j : ∀ j, PiecewiseConstantRep (ι := ι j) (f_j j))
    (hdisj_reg : ∀ j k, j ≠ k → ∀ (i₁ : ι j) (i₂ : ι k),
      Disjoint ((P_j j).regions i₁) ((P_j k).regions i₂)) :
    PiecewiseConstantDecomposition (ι := Σ j, ι j) (fun x => ∑ j, f_j j x) where
  regions p := (P_j p.1).regions p.2
  values p := (P_j p.1).values p.2
  values_pos p := (P_j p.1).values_pos p.2
  regions_connected p := (P_j p.1).regions_connected p.2
  regions_bounded p := (P_j p.1).regions_bounded p.2
  regions_interior_connected p := (P_j p.1).regions_interior_connected p.2
  regions_disjoint p q hpq := by
    by_cases hjk : p.1 = q.1
    · rcases p with ⟨j, i₁⟩
      rcases q with ⟨k, i₂⟩
      dsimp at hjk
      subst hjk
      exact (P_j j).regions_disjoint (fun h => hpq (congrArg _ h))
    · exact hdisj_reg p.1 q.1 hjk p.2 q.2
  eq_sum x := by
    classical
    simp only [(P_j _).eq_sum]
    exact (Fintype.sum_sigma (fun p : Σ j, ι j =>
      if x ∈ (P_j p.1).regions p.2 then (P_j p.1).values p.2 else 0)).symm

/-- Section 4.2 (piecewise constant decomposition): when $f = \sum_j f_j$
has pairwise disjoint component supports, the finest axiom cluster tree of $f$ is the union of
the finest axiom cluster trees of the components $f_j$:
$$\mathcal{C}^*_f = \bigcup_{j} \mathcal{C}^*_{f_j}.$$ -/
theorem finestAxiomClusterTree_sum_eq_iUnion {f_j : κ → α → ℝ}
    (P_j : ∀ j, PiecewiseConstantRep (ι := ι j) (f_j j))
    (hdisj_supp : ∀ j k, j ≠ k → Disjoint (tsupport (f_j j)) (tsupport (f_j k))) :
    finestDecompAxiomClusterTree
        (combinedPiecewiseConstantDecomposition P_j
          (fun j k hjk i₁ i₂ =>
            (hdisj_supp j k hjk).mono
              (subset_closure.trans ((P_j j).tsupport_eq ▸
                Set.subset_iUnion (fun i => closure ((P_j j).regions i)) i₁))
              (subset_closure.trans ((P_j k).tsupport_eq ▸
                Set.subset_iUnion (fun i => closure ((P_j k).regions i)) i₂)))) =
      ⋃ j, finestAxiomClusterTree (P_j j) := by
  let hdisj_reg : ∀ j k, j ≠ k → ∀ (i₁ : ι j) (i₂ : ι k),
      Disjoint ((P_j j).regions i₁) ((P_j k).regions i₂) :=
    fun j k hjk i₁ i₂ => (hdisj_supp j k hjk).mono
      (subset_closure.trans ((P_j j).tsupport_eq ▸
        Set.subset_iUnion (fun i => closure ((P_j j).regions i)) i₁))
      (subset_closure.trans ((P_j k).tsupport_eq ▸
        Set.subset_iUnion (fun i => closure ((P_j k).regions i)) i₂))
  let P_tot := combinedPiecewiseConstantDecomposition P_j hdisj_reg
  ext C
  simp only [mem_finestDecompAxiomClusterTree, mem_finestAxiomClusterTree,
    isAxiomCluster_def, satisfiesAxiom1_def, satisfiesAxiom2_def, satisfiesAxiom3_def,
    Set.mem_iUnion]
  constructor
  · rintro ⟨hconn, ha1, ⟨S, ⟨p₀, hp₀S⟩, hC_eq⟩, ha3⟩
    rcases p₀ with ⟨j, i₀⟩
    have hp_fst : ∀ p, P_tot.regions p ⊆ C → p.1 = j := by
      intro p hp_sub
      have hp₀_sub : P_tot.regions ⟨j, i₀⟩ ⊆ C := hC_eq ▸ Set.subset_biUnion_of_mem hp₀S
      have hchain := ha1 ⟨j, i₀⟩ p hp₀_sub hp_sub
      induction hchain with
      | refl => rfl
      | @tail b c _ hbc ih =>
        rcases hbc with ⟨hb_sub, _, hbc_nb⟩
        have hb : b.1 = j := ih hb_sub
        change AreNeighbors ((P_j b.1).regions b.2) ((P_j c.1).regions c.2) at hbc_nb
        by_contra hne
        exact not_areNeighbors_of_disjoint_tsupport P_j hdisj_supp (hb ▸ Ne.symm hne) b.2 c.2
          hbc_nb
    let I : Set (ι j) := {i | (⟨j, i⟩ : Σ k, ι k) ∈ S}
    have hC_eq_j : C = ⋃ i ∈ I, (P_j j).regions i := by
      rw [hC_eq]
      ext x
      simp only [Set.mem_iUnion, exists_prop, I, combinedPiecewiseConstantDecomposition]
      constructor
      · rintro ⟨p, hpS, hxp⟩
        have hpj : p.1 = j := hp_fst p (hC_eq ▸ Set.subset_biUnion_of_mem hpS)
        rcases p with ⟨k, i⟩
        dsimp at hpj
        cases hpj
        exact ⟨i, hpS, hxp⟩
      · rintro ⟨i, hiI, hxi⟩
        exact ⟨⟨j, i⟩, hiI, hxi⟩
    have hC_sub_supp : C ⊆ tsupport (f_j j) := by
      rw [hC_eq_j, (P_j j).tsupport_eq]
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨i, _, hxi⟩
      exact Set.mem_iUnion.mpr ⟨i, subset_closure hxi⟩
    refine ⟨j, hconn, ?_, ⟨I, ⟨i₀, hp₀S⟩, hC_eq_j⟩, ?_⟩
    · intro i₁ i₂ hi₁ hi₂
      have hlift : ∀ (a b : Σ k, ι k),
          Relation.ReflTransGen
            (fun u v => P_tot.regions u ⊆ C ∧ P_tot.regions v ⊆ C ∧
              AreNeighbors (P_tot.regions u) (P_tot.regions v)) a b →
          ∀ (ha : a.1 = j) (hb : b.1 = j),
          Relation.ReflTransGen
            (fun u v => (P_j j).regions u ⊆ C ∧ (P_j j).regions v ⊆ C ∧
              AreNeighbors ((P_j j).regions u) ((P_j j).regions v))
            (ha ▸ a.2) (hb ▸ b.2) := by
        intro a b hc
        induction hc with
        | refl =>
          intro ha hb
          have heq : (ha ▸ a.2 : ι j) = (hb ▸ a.2 : ι j) := by cases ha; rfl
          rw [heq]
        | @tail u v _ huv ih =>
          intro ha hv
          rcases huv with ⟨hu_sub, hv_sub, huv_nb⟩
          change AreNeighbors ((P_j u.1).regions u.2) ((P_j v.1).regions v.2) at huv_nb
          have hu : u.1 = j := by
            by_contra hne
            exact not_areNeighbors_of_disjoint_tsupport P_j hdisj_supp
              (hv ▸ hne) u.2 v.2 huv_nb
          refine (ih ha hu).tail ?_
          rcases u with ⟨ku, iu⟩
          rcases v with ⟨kv, iv⟩
          dsimp at hu hv
          cases hu
          cases hv
          exact ⟨hu_sub, hv_sub, huv_nb⟩
      exact hlift ⟨j, i₁⟩ ⟨j, i₂⟩ (ha1 ⟨j, i₁⟩ ⟨j, i₂⟩ hi₁ hi₂) rfl rfl
    · intro y ⟨hy_nb, hy_not_C⟩
      rcases mem_clusterNeighborhood.mp hy_nb with ⟨i₁, i₂, hi₁, hnb, hyi₂⟩
      have hy_nb_tot : y ∈ decompClusterNeighborhood P_tot C :=
        mem_decompClusterNeighborhood.mpr ⟨⟨j, i₁⟩, ⟨j, i₂⟩, hi₁, hnb, hyi₂⟩
      have hy_supp : y ∈ tsupport (f_j j) :=
        (P_j j).tsupport_eq ▸ Set.mem_iUnion.mpr ⟨i₂, subset_closure hyi₂⟩
      have hlt := ha3 y ⟨hy_nb_tot, hy_not_C⟩
      change (∑ k, f_j k y) < hartiganHeight (fun x => ∑ k, f_j k x) C at hlt
      rw [apply_sum_eq_component_of_mem_tsupport hdisj_supp hy_supp] at hlt
      have hht : hartiganHeight (fun x => ∑ k, f_j k x) C = hartiganHeight (f_j j) C := by
        simp only [hartiganHeight_def]
        congr 1
        exact Set.image_congr fun z hz =>
          apply_sum_eq_component_of_mem_tsupport hdisj_supp (hC_sub_supp hz)
      rwa [hht] at hlt
  · rintro ⟨j, hconn, ha1, ⟨I, hI_ne, hC_eq_j⟩, ha3⟩
    have hC_sub_supp : C ⊆ tsupport (f_j j) := by
      rw [hC_eq_j, (P_j j).tsupport_eq]
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨i, _, hxi⟩
      exact Set.mem_iUnion.mpr ⟨i, subset_closure hxi⟩
    let S : Set (Σ k, ι k) := Sigma.mk j '' I
    have hC_eq_tot : C = ⋃ p ∈ S, P_tot.regions p := by
      rw [hC_eq_j]
      ext x
      simp only [Set.mem_iUnion, exists_prop, S, Set.mem_image]
      exact ⟨fun ⟨i, hiI, hxi⟩ => ⟨⟨j, i⟩, ⟨i, hiI, rfl⟩, hxi⟩,
        fun ⟨_, ⟨i, hiI, rfl⟩, hxi⟩ => ⟨i, hiI, hxi⟩⟩
    have hfst_of_sub : ∀ p : Σ k, ι k, P_tot.regions p ⊆ C → p.1 = j := by
      intro p hpC
      rcases ((P_j p.1).regions_connected p.2).nonempty with ⟨x, hxp⟩
      have hx_supp_p : x ∈ tsupport (f_j p.1) :=
        (P_j p.1).tsupport_eq ▸ Set.mem_iUnion.mpr ⟨p.2, subset_closure hxp⟩
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_supp p.1 j hne) hx_supp_p (hC_sub_supp (hpC hxp))
    refine ⟨hconn, ?_, ⟨S, hI_ne.image _, hC_eq_tot⟩, ?_⟩
    · intro p q hpC hqC
      have hp_fst := hfst_of_sub p hpC
      have hq_fst := hfst_of_sub q hqC
      rcases p with ⟨kp, ip⟩
      rcases q with ⟨kq, iq⟩
      dsimp at hp_fst hq_fst
      cases hp_fst
      cases hq_fst
      have hchain := ha1 ip iq hpC hqC
      induction hchain with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih => exact (ih hbc.1).tail hbc
    · intro y ⟨hy_nb, hy_not_C⟩
      rcases mem_decompClusterNeighborhood.mp hy_nb with ⟨p, q, hpC, hnb, hyq⟩
      have hp_fst := hfst_of_sub p hpC
      have hq_fst : q.1 = j := by
        by_contra hne
        exact not_areNeighbors_of_disjoint_tsupport P_j hdisj_supp
          (hp_fst ▸ Ne.symm hne) p.2 q.2 hnb
      rcases p with ⟨kp, ip⟩
      rcases q with ⟨kq, iq⟩
      dsimp at hp_fst hq_fst
      cases hp_fst
      cases hq_fst
      have hy_supp : y ∈ tsupport (f_j j) :=
        (P_j j).tsupport_eq ▸ Set.mem_iUnion.mpr ⟨iq, subset_closure hyq⟩
      have hlt := ha3 y ⟨mem_clusterNeighborhood.mpr ⟨ip, iq, hpC, hnb, hyq⟩, hy_not_C⟩
      have hht : hartiganHeight (fun x => ∑ k, f_j k x) C = hartiganHeight (f_j j) C := by
        simp only [hartiganHeight_def]
        congr 1
        exact Set.image_congr fun z hz =>
          apply_sum_eq_component_of_mem_tsupport hdisj_supp (hC_sub_supp hz)
      change (∑ k, f_j k y) < hartiganHeight (fun x => ∑ k, f_j k x) C
      rw [apply_sum_eq_component_of_mem_tsupport hdisj_supp hy_supp, hht]
      exact hlt

end PiecewiseSum

section ContinuousSum

variable {α : Type*} [TopologicalSpace α] {κ : Type*}

/-- If $f_j, f_k$ are continuous non-negative functions with disjoint support interiors
($j \neq k$), then $f_k$ vanishes identically on $\mathrm{supp}(f_j)$. -/
lemma eq_zero_of_mem_tsupport_of_ne {f_j : κ → α → ℝ}
    (hf_cont : ∀ j, Continuous (f_j j)) (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    (hdisj_int : ∀ j k, j ≠ k →
      Disjoint (interior (tsupport (f_j j))) (interior (tsupport (f_j k))))
    {j k : κ} (hjk : j ≠ k) {x : α} (hx : x ∈ tsupport (f_j j)) :
    f_j k x = 0 := by
  by_contra hne
  have hpos : 0 < f_j k x := lt_of_le_of_ne (hf_nonneg k x) (Ne.symm hne)
  have hU_open : IsOpen {y | 0 < f_j k y} := isOpen_lt continuous_const (hf_cont k)
  have hU_sub : {y | 0 < f_j k y} ⊆ interior (tsupport (f_j k)) :=
    interior_maximal (fun y hy => subset_tsupport (f_j k) (ne_of_gt hy)) hU_open
  rcases mem_closure_iff.mp hx {y | 0 < f_j k y} hU_open hpos with ⟨y, hyU, hy_supp⟩
  have hV_sub : {z | f_j j z ≠ 0} ⊆ interior (tsupport (f_j j)) :=
    interior_maximal (subset_tsupport (f_j j)) (isOpen_ne_fun (hf_cont j) continuous_const)
  exact Set.disjoint_left.mp (hdisj_int j k hjk) (hV_sub hy_supp) (hU_sub hyU)

private lemma mergeHeight_component_eq_zero_of_not_mem {f_j : κ → α → ℝ}
    (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    {𝒞_j : κ → Set (Set α)} (h𝒞_j : ∀ j, IsClusterTreeOf (f_j j) (𝒞_j j))
    {j : κ} {x y : α} (hnot : ¬(x ∈ tsupport (f_j j) ∧ y ∈ tsupport (f_j j))) :
    mergeHeight (continuousDendrogram (f_j j) (hf_nonneg j) (h𝒞_j j)) x y = 0 := by
  simp only [mergeHeight_def, continuousDendrogram]
  have hempty : {r : ℝ | ∃ C ∈ 𝒞_j j, x ∈ C ∧ y ∈ C ∧ r = hartiganHeight (f_j j) C} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨C, hCj, hxC, hyC, _⟩
    exact hnot ⟨(h𝒞_j j).subset hCj hxC, (h𝒞_j j).subset hCj hyC⟩
  rw [hempty, Real.sSup_empty]

variable [Fintype κ]

/-- On $\mathrm{supp}(f_j)$, the sum $f = \sum_k f_k$ agrees with $f_j$. -/
lemma apply_sum_eq_of_mem_tsupport {f_j : κ → α → ℝ}
    (hf_cont : ∀ j, Continuous (f_j j)) (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    (hdisj_int : ∀ j k, j ≠ k →
      Disjoint (interior (tsupport (f_j j))) (interior (tsupport (f_j k))))
    {j : κ} {x : α} (hx : x ∈ tsupport (f_j j)) :
    (∑ k, f_j k x) = f_j j x :=
  Finset.sum_eq_single j
    (fun _ _ hkj => eq_zero_of_mem_tsupport_of_ne hf_cont hf_nonneg hdisj_int hkj.symm hx)
    (fun hj => absurd (Finset.mem_univ j) hj)

/-- Section 4.2: for $C \subseteq \mathrm{supp}(f_j)$, the Hartigan
height $h_f(C)$ equals $h_{f_j}(C)$. -/
theorem hartiganHeight_sum_eq_of_subset {f_j : κ → α → ℝ}
    (hf_cont : ∀ j, Continuous (f_j j)) (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    (hdisj_int : ∀ j k, j ≠ k →
      Disjoint (interior (tsupport (f_j j))) (interior (tsupport (f_j k))))
    {j : κ} {C : Set α} (hC : C ⊆ tsupport (f_j j)) :
    hartiganHeight (fun x => ∑ k, f_j k x) C = hartiganHeight (f_j j) C := by
  simp only [hartiganHeight_def]
  congr 1
  exact Set.image_congr fun x hx => apply_sum_eq_of_mem_tsupport hf_cont hf_nonneg hdisj_int (hC hx)

private lemma upperLevelSet_sum_eq_iUnion {f_j : κ → α → ℝ}
    (hf_cont : ∀ j, Continuous (f_j j)) (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    (hdisj_int : ∀ j k, j ≠ k →
      Disjoint (interior (tsupport (f_j j))) (interior (tsupport (f_j k))))
    {lam : ℝ} (hlam : 0 < lam) :
    upperLevelSet (fun x => ∑ k, f_j k x) lam = ⋃ j, upperLevelSet (f_j j) lam := by
  ext x
  simp only [mem_upperLevelSet, Set.mem_iUnion]
  constructor
  · intro hle
    have hsum_pos : 0 < ∑ k, f_j k x := hlam.trans_le hle
    have hex : ∃ j ∈ Finset.univ, 0 < f_j j x := by
      by_contra hnot
      push Not at hnot
      have hzero : (∑ k, f_j k x) = 0 :=
        Finset.sum_eq_zero fun k hk => le_antisymm (hnot k hk) (hf_nonneg k x)
      linarith
    rcases hex with ⟨j, _, hj_pos⟩
    refine ⟨j, ?_⟩
    rwa [apply_sum_eq_of_mem_tsupport hf_cont hf_nonneg hdisj_int
      (subset_tsupport (f_j j) (ne_of_gt hj_pos))] at hle
  · rintro ⟨j, hle⟩
    exact hle.trans (Finset.single_le_sum (fun k _ => hf_nonneg k x) (Finset.mem_univ j))

private lemma connectedComponentIn_upperLevelSet_sum_eq {f_j : κ → α → ℝ}
    (hf_cont : ∀ j, Continuous (f_j j)) (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    (hdisj_int : ∀ j k, j ≠ k →
      Disjoint (interior (tsupport (f_j j))) (interior (tsupport (f_j k))))
    {lam : ℝ} (hlam : 0 < lam) {j : κ} {x : α} (hx : x ∈ upperLevelSet (f_j j) lam) :
    connectedComponentIn (upperLevelSet (fun y => ∑ k, f_j k y) lam) x =
      connectedComponentIn (upperLevelSet (f_j j) lam) x := by
  apply Set.Subset.antisymm
  · set M := connectedComponentIn (upperLevelSet (fun y => ∑ k, f_j k y) lam) x
    have hx_sum : x ∈ upperLevelSet (fun y => ∑ k, f_j k y) lam := by
      rw [upperLevelSet_sum_eq_iUnion hf_cont hf_nonneg hdisj_int hlam]
      exact Set.mem_iUnion.mpr ⟨j, hx⟩
    have hM_conn : IsConnected M := isConnected_connectedComponentIn_iff.mpr hx_sum
    let O : κ → Set α := fun k => {y | 0 < f_j k y}
    have hO_open : ∀ k, IsOpen (O k) := fun k => isOpen_lt continuous_const (hf_cont k)
    have hM_sub : M ⊆ O j ∪ ⋃ k ∈ {k | k ≠ j}, O k := by
      intro y hyM
      have hyU := connectedComponentIn_subset (upperLevelSet (fun z => ∑ k, f_j k z) lam) x hyM
      rw [upperLevelSet_sum_eq_iUnion hf_cont hf_nonneg hdisj_int hlam] at hyU
      rcases Set.mem_iUnion.mp hyU with ⟨k, hyk⟩
      have hyOk : y ∈ O k := hlam.trans_le (mem_upperLevelSet.mp hyk)
      by_cases hkj : k = j
      · exact Or.inl (hkj ▸ hyOk)
      · exact Or.inr (Set.mem_biUnion hkj hyOk)
    have hdisj_O : Disjoint (O j) (⋃ k ∈ {k | k ≠ j}, O k) := by
      rw [Set.disjoint_left]
      intro y hyj hy_rest
      rcases Set.mem_iUnion₂.mp hy_rest with ⟨k, hkj, hyk⟩
      have hzero := eq_zero_of_mem_tsupport_of_ne hf_cont hf_nonneg hdisj_int (Ne.symm hkj)
        (subset_tsupport (f_j j) (ne_of_gt hyj))
      linarith [show 0 < f_j k y from hyk]
    have hM_sub_Oj : M ⊆ O j := by
      intro y hyM
      rcases hM_sub hyM with hyj | hy_rest
      · exact hyj
      · exfalso
        rcases hM_conn.isPreconnected (O j) (⋃ k ∈ {k | k ≠ j}, O k)
            (hO_open j) (isOpen_biUnion fun k _ => hO_open k) hM_sub
            ⟨x, mem_connectedComponentIn hx_sum, hlam.trans_le (mem_upperLevelSet.mp hx)⟩
            ⟨y, hyM, hy_rest⟩ with ⟨z, _, hzj, hz_rest⟩
        exact Set.disjoint_left.mp hdisj_O hzj hz_rest
    have hM_sub_Uj : M ⊆ upperLevelSet (f_j j) lam := by
      intro y hyM
      have hyU := connectedComponentIn_subset (upperLevelSet (fun z => ∑ k, f_j k z) lam) x hyM
      have hy_supp : y ∈ tsupport (f_j j) := subset_tsupport (f_j j) (ne_of_gt (hM_sub_Oj hyM))
      rw [mem_upperLevelSet] at hyU ⊢
      rwa [apply_sum_eq_of_mem_tsupport hf_cont hf_nonneg hdisj_int hy_supp] at hyU
    exact hM_conn.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hx_sum)
      hM_sub_Uj
  · refine connectedComponentIn_mono x fun y hy => ?_
    rw [upperLevelSet_sum_eq_iUnion hf_cont hf_nonneg hdisj_int hlam]
    exact Set.mem_iUnion.mpr ⟨j, hy⟩

/-- Section 4.2 (continuous decomposition): for $f = \sum_{j \in \kappa} f_j$
with continuous non-negative $f_j$ having pairwise disjoint support interiors,
$$\mathcal{H}_f = \bigcup_{j \in \kappa} \mathcal{H}_{f_j}.$$ -/
theorem hartiganTree_sum_eq_iUnion {f_j : κ → α → ℝ}
    (hf_cont : ∀ j, Continuous (f_j j)) (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    (hdisj_int : ∀ j k, j ≠ k →
      Disjoint (interior (tsupport (f_j j))) (interior (tsupport (f_j k)))) :
    hartiganTree (fun x => ∑ j, f_j j x) = ⋃ j, hartiganTree (f_j j) := by
  ext C
  simp only [mem_hartiganTree, Set.mem_iUnion]
  constructor
  · rintro ⟨lam, hlam, x, hx, rfl⟩
    rw [upperLevelSet_sum_eq_iUnion hf_cont hf_nonneg hdisj_int hlam] at hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
    exact ⟨j, lam, hlam, x, hxj,
      connectedComponentIn_upperLevelSet_sum_eq hf_cont hf_nonneg hdisj_int hlam hxj⟩
  · rintro ⟨j, lam, hlam, x, hxj, rfl⟩
    have hx : x ∈ upperLevelSet (fun y => ∑ k, f_j k y) lam := by
      rw [upperLevelSet_sum_eq_iUnion hf_cont hf_nonneg hdisj_int hlam]
      exact Set.mem_iUnion.mpr ⟨j, hxj⟩
    exact ⟨lam, hlam, x, hx,
      (connectedComponentIn_upperLevelSet_sum_eq hf_cont hf_nonneg hdisj_int hlam hxj).symm⟩

/-- A union $\bigcup_{j \in \kappa} \mathcal{C}_j$ of cluster trees for components with pairwise
disjoint supports forms a cluster tree for $f = \sum_j f_j$. -/
lemma isClusterTreeOf_sum_iUnion {f_j : κ → α → ℝ} (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    {𝒞_j : κ → Set (Set α)} (h𝒞_j : ∀ j, IsClusterTreeOf (f_j j) (𝒞_j j))
    (hdisj_supp : ∀ j k, j ≠ k → Disjoint (tsupport (f_j j)) (tsupport (f_j k))) :
    IsClusterTreeOf (fun x => ∑ j, f_j j x) (⋃ j, 𝒞_j j) := by
  rw [isClusterTreeOf_iff, isClusterTree_iff]
  refine ⟨?_, ?_⟩
  · intro C hC
    rcases Set.mem_iUnion.mp hC with ⟨j, hCj⟩
    refine ⟨((h𝒞_j j).subset hCj).trans ?_, (h𝒞_j j).isConnected hCj⟩
    refine closure_mono fun x hx => ?_
    have hpos : 0 < ∑ k, f_j k x :=
      (lt_of_le_of_ne (hf_nonneg j x) (Ne.symm hx)).trans_le
        (Finset.single_le_sum (fun k _ => hf_nonneg k x) (Finset.mem_univ j))
    exact hpos.ne'
  · intro C₁ h₁ C₂ h₂
    rcases Set.mem_iUnion.mp h₁ with ⟨j, h₁j⟩
    rcases Set.mem_iUnion.mp h₂ with ⟨k, h₂k⟩
    by_cases hjk : j = k
    · subst hjk
      exact (isClusterTree_iff.mp (isClusterTreeOf_iff.mp (h𝒞_j j))).2 C₁ h₁j C₂ h₂k
    · exact Or.inl ((hdisj_supp j k hjk).mono ((h𝒞_j j).subset h₁j) ((h𝒞_j k).subset h₂k))

private lemma mergeHeight_sum_eq_component {f_j : κ → α → ℝ}
    (hf_cont : ∀ j, Continuous (f_j j)) (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    (hdisj_supp : ∀ j k, j ≠ k → Disjoint (tsupport (f_j j)) (tsupport (f_j k)))
    {𝒞_j : κ → Set (Set α)} (h𝒞_j : ∀ j, IsClusterTreeOf (f_j j) (𝒞_j j))
    (hf_sum : ∀ x, 0 ≤ ∑ k, f_j k x)
    (h𝒞_sum : IsClusterTreeOf (fun x => ∑ k, f_j k x) (⋃ k, 𝒞_j k))
    {j : κ} {x y : α} (hx : x ∈ tsupport (f_j j)) :
    mergeHeight (continuousDendrogram (fun z => ∑ k, f_j k z) hf_sum h𝒞_sum) x y =
      mergeHeight (continuousDendrogram (f_j j) (hf_nonneg j) (h𝒞_j j)) x y := by
  have hdisj_int : ∀ a b, a ≠ b →
      Disjoint (interior (tsupport (f_j a))) (interior (tsupport (f_j b))) :=
    fun a b hab => (hdisj_supp a b hab).mono interior_subset interior_subset
  simp only [mergeHeight_def, continuousDendrogram_clusters, continuousDendrogram_height]
  congr 1 with r
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨C, ⟨k, hCk⟩, hxC, hyC, rfl⟩
    have hkj : k = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_supp k j hne) ((h𝒞_j k).subset hCk hxC) hx
    subst hkj
    exact ⟨C, hCk, hxC, hyC,
      hartiganHeight_sum_eq_of_subset hf_cont hf_nonneg hdisj_int ((h𝒞_j k).subset hCk)⟩
  · rintro ⟨C, hCk, hxC, hyC, rfl⟩
    exact ⟨C, ⟨j, hCk⟩, hxC, hyC,
      (hartiganHeight_sum_eq_of_subset hf_cont hf_nonneg hdisj_int ((h𝒞_j j).subset hCk)).symm⟩

private lemma mergeHeight_sum_eq_zero_of_forall_not_mem {f_j : κ → α → ℝ}
    {𝒞_j : κ → Set (Set α)} (h𝒞_j : ∀ j, IsClusterTreeOf (f_j j) (𝒞_j j))
    (hf_sum : ∀ x, 0 ≤ ∑ k, f_j k x)
    (h𝒞_sum : IsClusterTreeOf (fun x => ∑ k, f_j k x) (⋃ k, 𝒞_j k))
    {x y : α} (hnot : ∀ j, ¬(x ∈ tsupport (f_j j) ∧ y ∈ tsupport (f_j j))) :
    mergeHeight (continuousDendrogram (fun z => ∑ k, f_j k z) hf_sum h𝒞_sum) x y = 0 := by
  simp only [mergeHeight_def, continuousDendrogram_clusters, continuousDendrogram_height]
  have hempty : {r : ℝ | ∃ C ∈ ⋃ j, 𝒞_j j, x ∈ C ∧ y ∈ C ∧
      r = hartiganHeight (fun z => ∑ k, f_j k z) C} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
    rintro ⟨C, ⟨j, hCj⟩, hxC, hyC, _⟩
    exact hnot j ⟨(h𝒞_j j).subset hCj hxC, (h𝒞_j j).subset hCj hyC⟩
  rw [hempty, Real.sSup_empty]

/-- Section 4.2 (merge distortion decomposition): for
$f = \sum_{j \in \kappa} f_j$ with continuous non-negative $f_j$ having pairwise disjoint supports
and cluster trees $\mathcal{C} = \bigcup_j \mathcal{C}_j$,
$\mathcal{C}' = \bigcup_j \mathcal{C}'_j$,
$$d_M((\mathcal{C}, h_f), (\mathcal{C}', h_f)) =
\max_{j \in \kappa} d_M((\mathcal{C}_j, h_{f_j}), (\mathcal{C}'_j, h_{f_j})).$$ -/
theorem mergeDistortion_sum_eq_ciSup [Nonempty κ] {f_j : κ → α → ℝ}
    (hf_cont : ∀ j, Continuous (f_j j)) (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    (hdisj_supp : ∀ j k, j ≠ k → Disjoint (tsupport (f_j j)) (tsupport (f_j k)))
    {𝒞_j 𝒞'_j : κ → Set (Set α)}
    (h𝒞_j : ∀ j, IsClusterTreeOf (f_j j) (𝒞_j j))
    (h𝒞'_j : ∀ j, IsClusterTreeOf (f_j j) (𝒞'_j j))
    (hbdd_j : ∀ j, BddAbove (Set.range fun p : α × α =>
      |mergeHeight (continuousDendrogram (f_j j) (hf_nonneg j) (h𝒞_j j)) p.1 p.2 -
        mergeHeight (continuousDendrogram (f_j j) (hf_nonneg j) (h𝒞'_j j)) p.1 p.2|)) :
    mergeDistortion
        (continuousDendrogram (fun x => ∑ j, f_j j x)
          (fun x => Finset.sum_nonneg fun j _ => hf_nonneg j x)
          (isClusterTreeOf_sum_iUnion hf_nonneg h𝒞_j hdisj_supp))
        (continuousDendrogram (fun x => ∑ j, f_j j x)
          (fun x => Finset.sum_nonneg fun j _ => hf_nonneg j x)
          (isClusterTreeOf_sum_iUnion hf_nonneg h𝒞'_j hdisj_supp)) =
      ⨆ j, mergeDistortion
        (continuousDendrogram (f_j j) (hf_nonneg j) (h𝒞_j j))
        (continuousDendrogram (f_j j) (hf_nonneg j) (h𝒞'_j j)) := by
  let hf_sum : ∀ x, 0 ≤ ∑ j, f_j j x := fun x => Finset.sum_nonneg fun j _ => hf_nonneg j x
  let D := continuousDendrogram (fun x => ∑ j, f_j j x) hf_sum
    (isClusterTreeOf_sum_iUnion hf_nonneg h𝒞_j hdisj_supp)
  let D' := continuousDendrogram (fun x => ∑ j, f_j j x) hf_sum
    (isClusterTreeOf_sum_iUnion hf_nonneg h𝒞'_j hdisj_supp)
  let D_j : (j : κ) → Dendrogram (tsupport (f_j j)) := fun j =>
    continuousDendrogram (f_j j) (hf_nonneg j) (h𝒞_j j)
  let D'_j : (j : κ) → Dendrogram (tsupport (f_j j)) := fun j =>
    continuousDendrogram (f_j j) (hf_nonneg j) (h𝒞'_j j)
  have hbdd_sup : BddAbove (Set.range fun j => mergeDistortion (D_j j) (D'_j j)) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hsup_nonneg : 0 ≤ ⨆ j, mergeDistortion (D_j j) (D'_j j) := by
    rcases ‹Nonempty κ› with ⟨j₀⟩
    exact (mergeDistortion_nonneg (D_j j₀) (D'_j j₀) (hbdd_j j₀)).trans (le_ciSup hbdd_sup j₀)
  have hpt_le_sup : ∀ p : α × α,
      |mergeHeight D p.1 p.2 - mergeHeight D' p.1 p.2| ≤
        ⨆ j, mergeDistortion (D_j j) (D'_j j) := by
    intro p
    by_cases hex : ∃ j, p.1 ∈ tsupport (f_j j) ∧ p.2 ∈ tsupport (f_j j)
    · rcases hex with ⟨j, hp1, _⟩
      rw [mergeHeight_sum_eq_component hf_cont hf_nonneg hdisj_supp h𝒞_j hf_sum _ hp1,
        mergeHeight_sum_eq_component hf_cont hf_nonneg hdisj_supp h𝒞'_j hf_sum _ hp1]
      have hle_j : |mergeHeight (D_j j) p.1 p.2 - mergeHeight (D'_j j) p.1 p.2| ≤
          mergeDistortion (D_j j) (D'_j j) := by
        rw [mergeDistortion_def]
        exact le_csSup (hbdd_j j) ⟨p, rfl⟩
      exact hle_j.trans (le_ciSup hbdd_sup j)
    · have hnot : ∀ j, ¬(p.1 ∈ tsupport (f_j j) ∧ p.2 ∈ tsupport (f_j j)) :=
        fun j hj => hex ⟨j, hj⟩
      rw [mergeHeight_sum_eq_zero_of_forall_not_mem h𝒞_j hf_sum _ hnot,
        mergeHeight_sum_eq_zero_of_forall_not_mem h𝒞'_j hf_sum _ hnot, sub_self, abs_zero]
      exact hsup_nonneg
  have hbdd_total : BddAbove (Set.range fun p : α × α =>
      |mergeHeight D p.1 p.2 - mergeHeight D' p.1 p.2|) :=
    ⟨⨆ j, mergeDistortion (D_j j) (D'_j j), by rintro _ ⟨p, rfl⟩; exact hpt_le_sup p⟩
  by_cases hα : Nonempty α
  · rcases hα with ⟨x₀⟩
    apply le_antisymm
    · rw [mergeDistortion_def]
      refine csSup_le ⟨|mergeHeight D x₀ x₀ - mergeHeight D' x₀ x₀|, ⟨(x₀, x₀), rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      exact hpt_le_sup p
    · refine ciSup_le fun j => ?_
      rw [mergeDistortion_def]
      refine csSup_le ⟨|mergeHeight (D_j j) x₀ x₀ - mergeHeight (D'_j j) x₀ x₀|, ⟨(x₀, x₀), rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      have hle_pt : |mergeHeight (D_j j) p.1 p.2 - mergeHeight (D'_j j) p.1 p.2| ≤
          |mergeHeight D p.1 p.2 - mergeHeight D' p.1 p.2| := by
        by_cases hpj : p.1 ∈ tsupport (f_j j) ∧ p.2 ∈ tsupport (f_j j)
        · rw [mergeHeight_sum_eq_component hf_cont hf_nonneg hdisj_supp h𝒞_j hf_sum _ hpj.1,
            mergeHeight_sum_eq_component hf_cont hf_nonneg hdisj_supp h𝒞'_j hf_sum _ hpj.1]
        · rw [mergeHeight_component_eq_zero_of_not_mem hf_nonneg h𝒞_j hpj,
            mergeHeight_component_eq_zero_of_not_mem hf_nonneg h𝒞'_j hpj, sub_self, abs_zero]
          exact abs_nonneg _
      have hle_D : |mergeHeight D p.1 p.2 - mergeHeight D' p.1 p.2| ≤ mergeDistortion D D' := by
        rw [mergeDistortion_def]
        exact le_csSup hbdd_total ⟨p, rfl⟩
      exact hle_pt.trans hle_D
  · rw [not_nonempty_iff] at hα
    have hD0 : mergeDistortion D D' = 0 := by
      simp [D, D', mergeDistortion_def, Set.range_eq_empty]
    have hDj0 : ∀ j, mergeDistortion (D_j j) (D'_j j) = 0 := fun j => by
      simp [D_j, D'_j, mergeDistortion_def, Set.range_eq_empty]
    rw [hD0]
    refine le_antisymm ?_ (ciSup_le fun j => (hDj0 j).le)
    rcases ‹Nonempty κ› with ⟨j₀⟩
    exact (hDj0 j₀).symm.le.trans (le_ciSup hbdd_sup j₀)

end ContinuousSum

end DisconnectedSupport

end Papers.arxiv_2407_03574
