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
public import Papers.arxiv_2407_03574.Continuous
public import Papers.arxiv_2407_03574.MergeDistortion
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Remarks, Examples, and Source-Errata Counterexamples

Formalization of Remark 2, the disconnected-support continuous equivalence
corollary of Section 4.2, Example 1 and following in
Appendix A, and compiling counterexamples for the source discrepancies in
Ery Arias-Castro and Elizabeth Coda, *An Axiomatic Definition of Hierarchical Clustering*
(`arXiv:2407.03574v1`).

## Main declarations

- `Papers.arxiv_2407_03574.AreClosureNeighbors`,
  `Papers.arxiv_2407_03574.finestRelaxedAxiomClusterTree`,
  `Papers.arxiv_2407_03574.finestRelaxedAxiomClusterTree_subset_hartiganTree`,
  `Papers.arxiv_2407_03574.finestRelaxedAxiomClusterTree_eq_hartiganTree` (Remark 2)
- `Papers.arxiv_2407_03574.mergeDistortion_eq_zero_of_isContinuousAxiomClusterTree_sum`
  (Section 4.2)
- `Papers.arxiv_2407_03574.mergeExample1_mergeDistortion_eq_zero`,
  `Papers.arxiv_2407_03574.mergeExample1_not_orderIso`,
  `Papers.arxiv_2407_03574.constIndicator_mergeDistortion_eq_zero` (Example 1)
- `Papers.arxiv_2407_03574.cantorCombFn`,
  `Papers.arxiv_2407_03574.connectedComponentIn_cantorCombFn_one`,
  `Papers.arxiv_2407_03574.not_isMode_cantorCombFn_zero` (counterexample to Lemma 4)
- `Papers.arxiv_2407_03574.unscaledHalfShiftCell`,
  `Papers.arxiv_2407_03574.isConnected_closure_union_unscaledHalfShiftCell`,
  `Papers.arxiv_2407_03574.not_areNeighbors_unscaledHalfShiftCell`
  (counterexample to the unscaled half-shift construction in the proof of Proposition 5)
-/

public section

namespace Papers.arxiv_2407_03574

/-! ### Remark 2: Closure-Neighbor Relaxation -/

section RelaxedAxioms

variable {α : Type*} [TopologicalSpace α] [Bornology α] {f : α → ℝ}
variable {ι : Type*} [Fintype ι]

/-- Relaxed neighboring relation (Remark 2): two sets $A, B \subseteq \alpha$ are closure
neighbors if $\overline{A} \cup \overline{B}$ is connected. -/
def AreClosureNeighbors (A B : Set α) : Prop :=
  IsConnected (closure A ∪ closure B)

omit [Bornology α] in
lemma areClosureNeighbors_def (A B : Set α) :
    AreClosureNeighbors A B = IsConnected (closure A ∪ closure B) := by rfl

/-- Relaxed Axiom (A1) (Remark 2): regions inside $C$ are connected by chains of
closure neighbors inside $C$. -/
def SatisfiesRelaxedAxiom1 (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) : Prop :=
  ∀ i j, P.regions i ⊆ C → P.regions j ⊆ C →
    Relation.ReflTransGen
      (fun a b => P.regions a ⊆ C ∧ P.regions b ⊆ C ∧
        AreClosureNeighbors (P.regions a) (P.regions b)) i j

/-- Closure neighborhood $\mathcal{N}_{\mathrm{cl}}(C)$ using `AreClosureNeighbors`. -/
def closureClusterNeighborhood (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) : Set α :=
  ⋃ i ∈ {i | P.regions i ⊆ C}, ⋃ j ∈ {j | AreClosureNeighbors (P.regions i) (P.regions j)},
    P.regions j

/-- Relaxed Axiom (A3) (Remark 2): $f(y) < h_f(C)$ on
$\mathcal{N}_{\mathrm{cl}}(C) \setminus C$. -/
def SatisfiesRelaxedAxiom3 (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) : Prop :=
  ∀ y ∈ closureClusterNeighborhood P C \ C, f y < hartiganHeight f C

/-- A relaxed axiom cluster (Remark 2): connected, satisfying relaxed Axiom (A1),
original Axiom (A2), and relaxed Axiom (A3). -/
def IsRelaxedAxiomCluster (P : PiecewiseConstantRep (ι := ι) f) (C : Set α) : Prop :=
  IsConnected C ∧ SatisfiesRelaxedAxiom1 P C ∧ SatisfiesAxiom2 P C ∧ SatisfiesRelaxedAxiom3 P C

/-- The finest relaxed axiom cluster tree (Remark 2). -/
def finestRelaxedAxiomClusterTree (P : PiecewiseConstantRep (ι := ι) f) : Set (Set α) :=
  {C | IsRelaxedAxiomCluster P C}

private lemma connectedComponentIn_upperLevelSet_eq_biUnion_relax
    {P : PiecewiseConstantRep (ι := ι) f} {lam : ℝ} (hlam : 0 < lam) {x : α} :
    connectedComponentIn (upperLevelSet f lam) x =
      ⋃ i ∈ {i | P.regions i ⊆ connectedComponentIn (upperLevelSet f lam) x}, P.regions i := by
  apply Set.Subset.antisymm
  · intro y hy
    have hyU : y ∈ upperLevelSet f lam := connectedComponentIn_subset (upperLevelSet f lam) x hy
    rw [P.upperLevelSet_eq hlam] at hyU
    rcases Set.mem_iUnion₂.mp hyU with ⟨i, hi_lam, hyi⟩
    refine Set.mem_biUnion ?_ hyi
    have hreg_sub_U : P.regions i ⊆ upperLevelSet f lam := fun w hw => by
      rw [mem_upperLevelSet, P.apply_of_mem hw]; exact hi_lam
    rw [Set.mem_ofPred_eq, connectedComponentIn_eq hy]
    exact (P.regions_connected i).isPreconnected.subset_connectedComponentIn hyi hreg_sub_U
  · exact Set.iUnion₂_subset fun _ hi => hi

private lemma exists_closureNeighbor_between_parts
    {P : PiecewiseConstantRep (ι := ι) f}
    {I J : Set ι} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hconn : IsConnected ((⋃ i ∈ I, P.regions i) ∪ (⋃ j ∈ J, P.regions j))) :
    ∃ i ∈ I, ∃ j ∈ J, AreClosureNeighbors (P.regions i) (P.regions j) := by
  set U := ⋃ i ∈ I, P.regions i
  set V := ⋃ j ∈ J, P.regions j
  have hU_ne : U.Nonempty := by
    rcases hI with ⟨i, hi⟩
    rcases (P.regions_connected i).nonempty with ⟨x, hxi⟩
    exact ⟨x, Set.mem_biUnion hi hxi⟩
  have hV_ne : V.Nonempty := by
    rcases hJ with ⟨j, hj⟩
    rcases (P.regions_connected j).nonempty with ⟨x, hxj⟩
    exact ⟨x, Set.mem_biUnion hj hxj⟩
  have hnot_disj : ¬Disjoint (closure U) (closure V) := by
    intro hdisj
    have hsub : U ∪ V ⊆ (closure V)ᶜ ∪ (closure U)ᶜ := fun z hz => hz.elim
      (fun hzU => Or.inl (Set.disjoint_left.mp hdisj (subset_closure hzU)))
      (fun hzV => Or.inr (Set.disjoint_right.mp hdisj (subset_closure hzV)))
    have hne₁ : ((U ∪ V) ∩ (closure V)ᶜ).Nonempty := by
      rcases hU_ne with ⟨z, hzU⟩
      exact ⟨z, Or.inl hzU, Set.disjoint_left.mp hdisj (subset_closure hzU)⟩
    have hne₂ : ((U ∪ V) ∩ (closure U)ᶜ).Nonempty := by
      rcases hV_ne with ⟨z, hzV⟩
      exact ⟨z, Or.inr hzV, Set.disjoint_right.mp hdisj (subset_closure hzV)⟩
    rcases hconn.isPreconnected (closure V)ᶜ (closure U)ᶜ
        isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hsub hne₁ hne₂ with
      ⟨z, hzUV, hzV', hzU'⟩
    exact hzUV.elim (fun hzU => hzU' (subset_closure hzU)) (fun hzV => hzV' (subset_closure hzV))
  rw [Set.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hzU, hzV⟩
  have hclU : closure U = ⋃ i ∈ I, closure (P.regions i) := by
    simp only [U, Set.biUnion_eq_iUnion]; exact closure_iUnion_of_finite _
  have hclV : closure V = ⋃ j ∈ J, closure (P.regions j) := by
    simp only [V, Set.biUnion_eq_iUnion]; exact closure_iUnion_of_finite _
  rw [hclU] at hzU; rw [hclV] at hzV
  rcases Set.mem_iUnion₂.mp hzU with ⟨i, hi, hzi⟩
  rcases Set.mem_iUnion₂.mp hzV with ⟨j, hj, hzj⟩
  exact ⟨i, hi, j, hj, (P.regions_connected i).closure.union ⟨z, hzi, hzj⟩
    (P.regions_connected j).closure⟩

/-- Every relaxed axiom cluster belongs to Hartigan's cluster tree $\mathcal{H}_f$ for every
$P \in \mathcal{F}$ (without requiring `HasInternallyConnectedRep`). -/
theorem finestRelaxedAxiomClusterTree_subset_hartiganTree
    (P : PiecewiseConstantRep (ι := ι) f) :
    finestRelaxedAxiomClusterTree P ⊆ hartiganTree f := by
  classical
  intro C ⟨hconn, _, ha2, ha3⟩
  rw [satisfiesAxiom2_def] at ha2
  rcases ha2 with ⟨I, hI, hCeq⟩
  set lam := hartiganHeight f C
  have hsI : I.toFinset.Nonempty := Set.toFinset_nonempty.mpr hI
  have hmin_pos : 0 < I.toFinset.inf' hsI P.values :=
    (Finset.lt_inf'_iff hsI).mpr fun i _ => P.values_pos i
  have hmin_le : I.toFinset.inf' hsI P.values ≤ lam := by
    change I.toFinset.inf' hsI P.values ≤ hartiganHeight f C
    rw [hartiganHeight_def, hCeq, P.image_iUnion_eq]
    refine le_csInf (hI.image P.values) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Finset.inf'_le P.values (Set.mem_toFinset.mpr hi)
  have hlam_pos : 0 < lam := hmin_pos.trans_le hmin_le
  have hC_sub_U : C ⊆ upperLevelSet f lam := fun z hz => mem_upperLevelSet.mpr (by
    dsimp only [lam]; rw [hartiganHeight_def]
    exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact P.nonneg w⟩ (Set.mem_image_of_mem f hz))
  rcases hconn.nonempty with ⟨x, hxC⟩
  set M := connectedComponentIn (upperLevelSet f lam) x
  have hCM : C ⊆ M := hconn.isPreconnected.subset_connectedComponentIn hxC hC_sub_U
  suffices hMC : M ⊆ C by
    rw [Set.Subset.antisymm hCM hMC]
    exact connectedComponentIn_mem_hartiganTree hlam_pos (hC_sub_U hxC)
  set J := {j | P.regions j ⊆ M}
  have hM_eq_J : M = ⋃ j ∈ J, P.regions j :=
    connectedComponentIn_upperLevelSet_eq_biUnion_relax hlam_pos
  have hIJ : I ⊆ J := fun i hi => (hCeq ▸ Set.subset_biUnion_of_mem hi).trans hCM
  by_contra hnot_sub
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨y, hyM, hyC⟩
  rw [hM_eq_J] at hyM
  rcases Set.mem_iUnion₂.mp hyM with ⟨j₀, hj₀J, hyj₀⟩
  have hj₀_not_I : j₀ ∉ I := fun hj₀I => hyC (hCeq ▸ Set.mem_biUnion hj₀I hyj₀)
  have hJI_ne : (J \ I).Nonempty := ⟨j₀, hj₀J, hj₀_not_I⟩
  have hM_split : M = (⋃ i ∈ I, P.regions i) ∪ (⋃ j ∈ J \ I, P.regions j) := by
    rw [hM_eq_J]; ext z
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, exists_prop]
    exact ⟨fun ⟨j, hjJ, hzj⟩ => by_cases (fun hjI : j ∈ I => Or.inl ⟨j, hjI, hzj⟩)
      (fun hjI => Or.inr ⟨j, ⟨hjJ, hjI⟩, hzj⟩),
      fun h => h.elim (fun ⟨i, hiI, hzi⟩ => ⟨i, hIJ hiI, hzi⟩)
        (fun ⟨j, ⟨hjJ, _⟩, hzj⟩ => ⟨j, hjJ, hzj⟩)⟩
  have hM_conn : IsConnected M := isConnected_connectedComponentIn_iff.mpr (hC_sub_U hxC)
  rcases exists_closureNeighbor_between_parts hI hJI_ne (hM_split ▸ hM_conn) with
    ⟨i, hiI, j, ⟨hjJ, hj_not_I⟩, hij⟩
  rcases (P.regions_connected j).nonempty with ⟨z, hzj⟩
  have hz_nb : z ∈ closureClusterNeighborhood P C :=
    Set.mem_biUnion (hCeq ▸ Set.subset_biUnion_of_mem hiI) (Set.mem_biUnion hij hzj)
  have hz_not_C : z ∉ C := by
    rw [hCeq]
    intro hzI
    rcases Set.mem_iUnion₂.mp hzI with ⟨k, hkI, hzk⟩
    by_cases hkj : k = j
    · exact hj_not_I (hkj ▸ hkI)
    · exact Set.disjoint_left.mp (P.regions_disjoint hkj) hzk hzj
  have hlt : f z < lam := ha3 z ⟨hz_nb, hz_not_C⟩
  have hge : lam ≤ f z :=
    mem_upperLevelSet.mp (connectedComponentIn_subset (upperLevelSet f lam) x (hjJ hzj))
  linarith

/-- Remark 2: when closure neighbors have connected union, the finest relaxed
axiom cluster tree coincides with Hartigan's cluster tree $\mathcal{H}_f$ without needing
`HasInternallyConnectedRep`. -/
theorem finestRelaxedAxiomClusterTree_eq_hartiganTree
    (P : PiecewiseConstantRep (ι := ι) f)
    (hcl_union : ∀ i j, AreClosureNeighbors (P.regions i) (P.regions j) →
      IsConnected (P.regions i ∪ P.regions j)) :
    finestRelaxedAxiomClusterTree P = hartiganTree f := by
  apply Set.Subset.antisymm (finestRelaxedAxiomClusterTree_subset_hartiganTree P)
  rintro C hC
  rw [mem_hartiganTree] at hC
  rcases hC with ⟨lam, hlam, x, hx, rfl⟩
  set C := connectedComponentIn (upperLevelSet f lam) x
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  set I := {i | P.regions i ⊆ C}
  have hC_eq_I : C = ⋃ i ∈ I, P.regions i :=
    connectedComponentIn_upperLevelSet_eq_biUnion_relax hlam
  have hI : I.Nonempty := by
    rcases hconn.nonempty with ⟨y, hy⟩
    rw [hC_eq_I] at hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  refine ⟨hconn, ?_, by rw [satisfiesAxiom2_def]; exact ⟨I, hI, hC_eq_I⟩, ?_⟩
  · intro i j hi hj
    let R : ι → ι → Prop := fun a b =>
      P.regions a ⊆ C ∧ P.regions b ⊆ C ∧ AreClosureNeighbors (P.regions a) (P.regions b)
    set I₀ := {k ∈ I | Relation.ReflTransGen R i k}
    by_contra hnot_reach
    set I₁ := I \ I₀
    have hI₀ : I₀.Nonempty := ⟨i, hi, Relation.ReflTransGen.refl⟩
    have hI₁ : I₁.Nonempty := ⟨j, hj, fun hj₀ => hnot_reach hj₀.2⟩
    have hC_split : C = (⋃ a ∈ I₀, P.regions a) ∪ (⋃ b ∈ I₁, P.regions b) := by
      rw [hC_eq_I]; ext z
      simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
      exact ⟨fun ⟨k, hkI, hzk⟩ => by_cases (fun hk₀ : k ∈ I₀ => Or.inl ⟨k, hk₀, hzk⟩)
        (fun hk₀ => Or.inr ⟨k, ⟨hkI, hk₀⟩, hzk⟩),
        fun h => h.elim (fun ⟨a, ha₀, hza⟩ => ⟨a, ha₀.1, hza⟩)
          (fun ⟨b, ⟨hbI, _⟩, hzb⟩ => ⟨b, hbI, hzb⟩)⟩
    rcases exists_closureNeighbor_between_parts hI₀ hI₁ (hC_split ▸ hconn) with
      ⟨a, ha₀, b, ⟨hbI, hb_not_I₀⟩, hab⟩
    exact hb_not_I₀ ⟨hbI, ha₀.2.tail ⟨ha₀.1, hbI, hab⟩⟩
  · intro y ⟨hy_nb, hy_not_C⟩
    rcases Set.mem_iUnion₂.mp hy_nb with ⟨i, hi, hy_j⟩
    rcases Set.mem_iUnion₂.mp hy_j with ⟨j, hij, hyj⟩
    have hlam_le : lam ≤ hartiganHeight f C :=
      le_hartiganHeight_of_subset_upperLevelSet hconn.nonempty
        (connectedComponentIn_subset (upperLevelSet f lam) x)
    suffices hfy_lt : f y < lam from hfy_lt.trans_le hlam_le
    by_contra hnot_lt
    push Not at hnot_lt
    rw [P.apply_of_mem hyj] at hnot_lt
    have hj_sub_U : P.regions j ⊆ upperLevelSet f lam := fun w hw => by
      rw [mem_upperLevelSet, P.apply_of_mem hw]; exact hnot_lt
    rcases (P.regions_connected i).nonempty with ⟨w, hwi⟩
    have hCw_eq : C = connectedComponentIn (upperLevelSet f lam) w :=
      connectedComponentIn_eq (hi hwi)
    have hC_union_conn : IsConnected (C ∪ (P.regions i ∪ P.regions j)) :=
      hconn.union ⟨w, hi hwi, Or.inl hwi⟩ (hcl_union i j hij)
    have hC_union_sub : C ∪ (P.regions i ∪ P.regions j) ⊆ upperLevelSet f lam :=
      Set.union_subset (connectedComponentIn_subset (upperLevelSet f lam) x)
        (Set.union_subset (hi.trans (connectedComponentIn_subset (upperLevelSet f lam) x))
          hj_sub_U)
    have hsub_C :
        C ∪ (P.regions i ∪ P.regions j) ⊆ connectedComponentIn (upperLevelSet f lam) w :=
      hC_union_conn.isPreconnected.subset_connectedComponentIn (Or.inl (hi hwi)) hC_union_sub
    exact hy_not_C (hCw_eq ▸ hsub_C (Or.inr (Or.inr hyj)))

end RelaxedAxioms

/-! ### Section 4.2: Disconnected-Support Continuous Equivalence -/

section ContinuousDisconnectedCorollary

/-- Section 4.2 (continuous equivalence for disconnected supports): if
$f = \sum_{j \in \kappa} f_j$ is a finite sum of continuous non-negative functions with pairwise
disjoint supports and $\mathcal{C} = \bigcup_{j \in \kappa} \mathcal{C}_j$ where each
$\mathcal{C}_j$ is an axiom cluster tree for $f_j$, then
$d_M((\mathcal{C}, h_f), (\mathcal{H}_f, h_f)) = 0$. -/
theorem mergeDistortion_eq_zero_of_isContinuousAxiomClusterTree_sum
    {α : Type*} [TopologicalSpace α] [Bornology α] {κ : Type*} [Fintype κ] [Nonempty κ]
    {f_j : κ → α → ℝ} (hf_cont : ∀ j, Continuous (f_j j)) (hf_nonneg : ∀ j x, 0 ≤ f_j j x)
    (hbdd_j : ∀ j, BddAbove (Set.range (f_j j)))
    (hdisj_supp : ∀ j k, j ≠ k → Disjoint (tsupport (f_j j)) (tsupport (f_j k)))
    {𝒞_j : κ → Set (Set α)} (h𝒞_j : ∀ j, IsClusterTreeOf (f_j j) (𝒞_j j))
    (hax_j : ∀ j, IsContinuousAxiomClusterTree (f_j j) (hf_nonneg j) (𝒞_j j)) :
    mergeDistortion
      (continuousDendrogram (fun x => ∑ j, f_j j x)
        (fun x => Finset.sum_nonneg fun j _ => hf_nonneg j x)
        (isClusterTreeOf_sum_iUnion hf_nonneg h𝒞_j hdisj_supp))
      (hartiganDendrogram (fun x => ∑ j, f_j j x)
        (fun x => Finset.sum_nonneg fun j _ => hf_nonneg j x)) = 0 := by
  have hdisj_int : ∀ j k, j ≠ k →
      Disjoint (interior (tsupport (f_j j))) (interior (tsupport (f_j k))) :=
    fun j k hjk => (hdisj_supp j k hjk).mono interior_subset interior_subset
  let hf_sum : ∀ x, 0 ≤ ∑ j, f_j j x := fun x => Finset.sum_nonneg fun j _ => hf_nonneg j x
  have hH_eq : hartiganDendrogram (fun x => ∑ j, f_j j x) hf_sum =
      continuousDendrogram (fun x => ∑ j, f_j j x) hf_sum
        (isClusterTreeOf_sum_iUnion hf_nonneg
          (fun _ => isClusterTree_hartiganTree _) hdisj_supp) := by
    ext : 1
    · rw [hartiganDendrogram_clusters, continuousDendrogram_clusters]
      exact hartiganTree_sum_eq_iUnion hf_cont hf_nonneg hdisj_int
    · rw [hartiganDendrogram_height, continuousDendrogram_height]
  rw [hH_eq, mergeDistortion_sum_eq_ciSup hf_cont hf_nonneg hdisj_supp h𝒞_j
    (fun _ => isClusterTree_hartiganTree _) (fun j => ?_)]
  · have hzero : ∀ j, mergeDistortion
        (continuousDendrogram (f_j j) (hf_nonneg j) (h𝒞_j j))
        (continuousDendrogram (f_j j) (hf_nonneg j) (isClusterTree_hartiganTree (f_j j))) = 0 := by
      intro j
      rw [continuousDendrogram_hartiganTree_eq]
      exact mergeDistortion_eq_zero_of_isContinuousAxiomClusterTree
        (hf_nonneg j) (hbdd_j j) (h𝒞_j j) (hax_j j)
    simp [hzero]
  · refine ⟨sSup (Set.range (f_j j)), ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 := mergeHeight_continuousDendrogram_nonneg (hf_nonneg j) (h𝒞_j j) p.1 p.2
    have h2 := mergeHeight_continuousDendrogram_le_sSup (hf_nonneg j) (hbdd_j j) (h𝒞_j j) p.1 p.2
    have h3 := mergeHeight_continuousDendrogram_nonneg (hf_nonneg j)
      (isClusterTree_hartiganTree (f_j j)) p.1 p.2
    have h4 := mergeHeight_continuousDendrogram_le_sSup (hf_nonneg j) (hbdd_j j)
      (isClusterTree_hartiganTree (f_j j)) p.1 p.2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

end ContinuousDisconnectedCorollary

/-! ### Appendix A Examples (Example 1 and Constant Density Example) -/

section AppendixAExamples

/-- Piecewise constant density $f = \frac{1}{2}\mathbf{1}_{[0, 1)} + \frac{1}{3}\mathbf{1}_{[1, 2)}
+ \frac{1}{6}\mathbf{1}_{[2, 3)}$ on $\mathbb{R}$ (Example 1). -/
noncomputable def mergeExample1Fn (x : ℝ) : ℝ :=
  (if x ∈ Set.Ico (0 : ℝ) 1 then (1 / 2 : ℝ) else 0) +
  (if x ∈ Set.Ico (1 : ℝ) 2 then (1 / 3 : ℝ) else 0) +
  (if x ∈ Set.Ico (2 : ℝ) 3 then (1 / 6 : ℝ) else 0)

/-- First cluster $A_1 = [0, 1)$ in Example 1. -/
def mergeExample1A1 : Set ℝ := Set.Ico 0 1

/-- Second cluster $A_2 = [1, 2)$ in Example 1. -/
def mergeExample1A2 : Set ℝ := Set.Ico 1 2

/-- Third cluster $A_3 = [2, 3)$ in Example 1. -/
def mergeExample1A3 : Set ℝ := Set.Ico 2 3

/-- The 3-cluster tree $\mathcal{C} = \{A_1, A_1 \cup A_2, A_1 \cup A_2 \cup A_3\}$ in
Example 1. -/
def mergeExample1Tree1 : Set (Set ℝ) :=
  {mergeExample1A1, mergeExample1A1 ∪ mergeExample1A2,
    mergeExample1A1 ∪ mergeExample1A2 ∪ mergeExample1A3}

/-- The 4-cluster tree $\mathcal{C}' = \{A_1, A_2, A_1 \cup A_2, A_1 \cup A_2 \cup A_3\}$ in
Example 1. -/
def mergeExample1Tree2 : Set (Set ℝ) :=
  {mergeExample1A1, mergeExample1A2, mergeExample1A1 ∪ mergeExample1A2,
    mergeExample1A1 ∪ mergeExample1A2 ∪ mergeExample1A3}

lemma mergeExample1Fn_nonneg (x : ℝ) : 0 ≤ mergeExample1Fn x := by
  unfold mergeExample1Fn
  positivity

private lemma mergeExample1A1_union_A2 : mergeExample1A1 ∪ mergeExample1A2 = Set.Ico 0 2 := by
  ext x
  simp only [mergeExample1A1, mergeExample1A2, Set.mem_union, Set.mem_Ico]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h2⟩
    rcases lt_or_ge x 1 with h1 | h1
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h2⟩

private lemma mergeExample1A1_union_A2_union_A3 :
    mergeExample1A1 ∪ mergeExample1A2 ∪ mergeExample1A3 = Set.Ico 0 3 := by
  rw [mergeExample1A1_union_A2]
  ext x
  simp only [mergeExample1A3, Set.mem_union, Set.mem_Ico]
  constructor
  · rintro (⟨h0, h2⟩ | ⟨h2, h3⟩) <;> exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h3⟩
    rcases lt_or_ge x 2 with h2 | h2
    · exact Or.inl ⟨h0, h2⟩
    · exact Or.inr ⟨h2, h3⟩

lemma tsupport_mergeExample1Fn : tsupport mergeExample1Fn = Set.Icc 0 3 := by
  have hsupp : Function.support mergeExample1Fn = Set.Ico 0 3 := by
    ext x
    simp only [Function.mem_support, ne_eq, mergeExample1Fn, Set.mem_Ico]
    constructor
    · intro hne
      by_contra hnot
      apply hne
      simp only [not_and_or, not_le, not_lt] at hnot
      have h1 : ¬(0 ≤ x ∧ x < 1) := fun h => by rcases hnot with hlt | hge <;> linarith [h.1, h.2]
      have h2 : ¬(1 ≤ x ∧ x < 2) := fun h => by rcases hnot with hlt | hge <;> linarith [h.1, h.2]
      have h3 : ¬(2 ≤ x ∧ x < 3) := fun h => by rcases hnot with hlt | hge <;> linarith [h.1, h.2]
      simp [h1, h2, h3]
    · rintro ⟨h0, h3⟩
      rcases lt_or_ge x 1 with hx1 | hx1
      · have h1 : 0 ≤ x ∧ x < 1 := ⟨h0, hx1⟩
        have h2 : ¬(1 ≤ x ∧ x < 2) := fun h => by linarith [hx1, h.1]
        have h3' : ¬(2 ≤ x ∧ x < 3) := fun h => by linarith [hx1, h.1]
        simp [h1, h2, h3']
      · rcases lt_or_ge x 2 with hx2 | hx2
        · have h1 : ¬(0 ≤ x ∧ x < 1) := fun h => by linarith [hx1, h.2]
          have h2 : 1 ≤ x ∧ x < 2 := ⟨hx1, hx2⟩
          have h3' : ¬(2 ≤ x ∧ x < 3) := fun h => by linarith [hx2, h.1]
          simp [h1, h2, h3']
        · have h1 : ¬(0 ≤ x ∧ x < 1) := fun h => by linarith [hx1, h.2]
          have h2 : ¬(1 ≤ x ∧ x < 2) := fun h => by linarith [hx2, h.2]
          have h3' : 2 ≤ x ∧ x < 3 := ⟨hx2, h3⟩
          simp [h1, h2, h3']
  rw [tsupport, hsupp, closure_Ico (by norm_num)]

/-- $\mathcal{C} = \{A_1, A_1 \cup A_2, A_1 \cup A_2 \cup A_3\}$ is a cluster tree of
`mergeExample1Fn` (Example 1). -/
theorem isClusterTreeOf_mergeExample1Tree1 :
    IsClusterTreeOf mergeExample1Fn mergeExample1Tree1 := by
  rw [isClusterTreeOf_iff, isClusterTree_iff]
  refine ⟨?_, ?_⟩
  · intro C hC
    rw [tsupport_mergeExample1Fn]
    simp only [mergeExample1Tree1, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
    rcases hC with rfl | rfl | rfl
    · exact ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, isConnected_Ico (by norm_num)⟩
    · rw [mergeExample1A1_union_A2]
      exact ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, isConnected_Ico (by norm_num)⟩
    · rw [mergeExample1A1_union_A2_union_A3]
      exact ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, isConnected_Ico (by norm_num)⟩
  · intro C₁ hC₁ C₂ hC₂
    simp only [mergeExample1Tree1, Set.mem_insert_iff, Set.mem_singleton_iff] at hC₁ hC₂
    rcases hC₁ with rfl | rfl | rfl <;> rcases hC₂ with rfl | rfl | rfl
    · exact Or.inr (Or.inl Set.Subset.rfl)
    · exact Or.inr (Or.inl Set.subset_union_left)
    · exact Or.inr (Or.inl (Set.subset_union_left.trans Set.subset_union_left))
    · exact Or.inr (Or.inr Set.subset_union_left)
    · exact Or.inr (Or.inl Set.Subset.rfl)
    · exact Or.inr (Or.inl Set.subset_union_left)
    · exact Or.inr (Or.inr (Set.subset_union_left.trans Set.subset_union_left))
    · exact Or.inr (Or.inr Set.subset_union_left)
    · exact Or.inr (Or.inl Set.Subset.rfl)

/-- $\mathcal{C}' = \{A_1, A_2, A_1 \cup A_2, A_1 \cup A_2 \cup A_3\}$ is a cluster tree of
`mergeExample1Fn` (Example 1). -/
theorem isClusterTreeOf_mergeExample1Tree2 :
    IsClusterTreeOf mergeExample1Fn mergeExample1Tree2 := by
  rw [isClusterTreeOf_iff, isClusterTree_iff]
  refine ⟨?_, ?_⟩
  · intro C hC
    rw [tsupport_mergeExample1Fn]
    simp only [mergeExample1Tree2, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, isConnected_Ico (by norm_num)⟩
    · exact ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, isConnected_Ico (by norm_num)⟩
    · rw [mergeExample1A1_union_A2]
      exact ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, isConnected_Ico (by norm_num)⟩
    · rw [mergeExample1A1_union_A2_union_A3]
      exact ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, isConnected_Ico (by norm_num)⟩
  · have hdisj : Disjoint mergeExample1A1 mergeExample1A2 :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mergeExample1A1, mergeExample1A2, Set.mem_Ico] at hx1 hx2
        linarith [hx1.2, hx2.1]
    intro C₁ hC₁ C₂ hC₂
    simp only [mergeExample1Tree2, Set.mem_insert_iff, Set.mem_singleton_iff] at hC₁ hC₂
    rcases hC₁ with rfl | rfl | rfl | rfl <;> rcases hC₂ with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl Set.Subset.rfl)
    · exact Or.inl hdisj
    · exact Or.inr (Or.inl Set.subset_union_left)
    · exact Or.inr (Or.inl (Set.subset_union_left.trans Set.subset_union_left))
    · exact Or.inl hdisj.symm
    · exact Or.inr (Or.inl Set.Subset.rfl)
    · exact Or.inr (Or.inl Set.subset_union_right)
    · exact Or.inr (Or.inl (Set.subset_union_right.trans Set.subset_union_left))
    · exact Or.inr (Or.inr Set.subset_union_left)
    · exact Or.inr (Or.inr Set.subset_union_right)
    · exact Or.inr (Or.inl Set.Subset.rfl)
    · exact Or.inr (Or.inl Set.subset_union_left)
    · exact Or.inr (Or.inr (Set.subset_union_left.trans Set.subset_union_left))
    · exact Or.inr (Or.inr (Set.subset_union_right.trans Set.subset_union_left))
    · exact Or.inr (Or.inr Set.subset_union_left)
    · exact Or.inr (Or.inl Set.Subset.rfl)

/-- Dendrogram $(\mathcal{C}, h_f)$ induced by `mergeExample1Tree1` (Example 1). -/
noncomputable def mergeExample1Dendrogram1 : Dendrogram (tsupport mergeExample1Fn) :=
  continuousDendrogram mergeExample1Fn mergeExample1Fn_nonneg isClusterTreeOf_mergeExample1Tree1

/-- Dendrogram $(\mathcal{C}', h_f)$ induced by `mergeExample1Tree2` (Example 1). -/
noncomputable def mergeExample1Dendrogram2 : Dendrogram (tsupport mergeExample1Fn) :=
  continuousDendrogram mergeExample1Fn mergeExample1Fn_nonneg isClusterTreeOf_mergeExample1Tree2

private lemma hartiganHeight_mergeExample1A2_eq :
    hartiganHeight mergeExample1Fn (mergeExample1A1 ∪ mergeExample1A2) =
      hartiganHeight mergeExample1Fn mergeExample1A2 := by
  apply le_antisymm
  · exact hartiganHeight_anti mergeExample1Fn_nonneg ⟨1, by simp [mergeExample1A2]⟩
      Set.subset_union_right
  · have hle_one : hartiganHeight mergeExample1Fn mergeExample1A2 ≤ 1 / 3 := by
      have h1 : mergeExample1Fn 1 = 1 / 3 := by
        simp [mergeExample1Fn]
      rw [hartiganHeight_def]
      calc sInf (mergeExample1Fn '' mergeExample1A2) ≤ mergeExample1Fn 1 :=
            csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact mergeExample1Fn_nonneg w⟩
              (Set.mem_image_of_mem _ ⟨le_rfl, by norm_num⟩)
        _ = 1 / 3 := h1
    have h0 : (0 : ℝ) ∈ mergeExample1A1 := by simp [mergeExample1A1]
    conv_rhs => rw [hartiganHeight_def]
    refine le_csInf ((Set.Nonempty.inl ⟨0, h0⟩).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz1 | hz2
    · have hfz : mergeExample1Fn z = 1 / 2 := by
        simp only [mergeExample1Fn]
        have h1 : z ∈ Set.Ico (0 : ℝ) 1 := hz1
        have h2 : z ∉ Set.Ico (1 : ℝ) 2 := fun h => by linarith [h1.2, h.1]
        have h3 : z ∉ Set.Ico (2 : ℝ) 3 := fun h => by linarith [h1.2, h.1]
        simp [h1, h2, h3]
      linarith
    · rw [hartiganHeight_def]
      exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact mergeExample1Fn_nonneg w⟩
        (Set.mem_image_of_mem _ hz2)

private lemma hartiganHeight_mergeExample1Fn_le_one (C : Set ℝ) :
    hartiganHeight mergeExample1Fn C ≤ 1 := by
  by_cases hC : C.Nonempty
  · rcases hC with ⟨z, hz⟩
    have hfz : mergeExample1Fn z ≤ 1 := by
      simp only [mergeExample1Fn]
      split_ifs <;> norm_num
    rw [hartiganHeight_def]
    exact (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact mergeExample1Fn_nonneg w⟩
      (Set.mem_image_of_mem _ hz)).trans hfz
  · rw [Set.not_nonempty_iff_eq_empty.mp hC, hartiganHeight_def, Set.image_empty, Real.sInf_empty]
    norm_num

/-- Example 1: $(\mathcal{C}, h_f)$ and $(\mathcal{C}', h_f)$ have zero merge
distortion $d_M((\mathcal{C}, h_f), (\mathcal{C}', h_f)) = 0$. -/
theorem mergeExample1_mergeDistortion_eq_zero :
    mergeDistortion mergeExample1Dendrogram1 mergeExample1Dendrogram2 = 0 := by
  have hpt : ∀ x y : ℝ,
      mergeHeight mergeExample1Dendrogram1 x y = mergeHeight mergeExample1Dendrogram2 x y := by
    intro x y
    simp only [mergeHeight_def, mergeExample1Dendrogram1, mergeExample1Dendrogram2,
      continuousDendrogram_clusters, continuousDendrogram_height]
    apply le_antisymm
    · by_cases hempty :
          {r | ∃ C ∈ mergeExample1Tree1, x ∈ C ∧ y ∈ C ∧
            r = hartiganHeight mergeExample1Fn C} = ∅
      · rw [hempty, Real.sSup_empty]
        refine Real.sSup_nonneg ?_
        rintro _ ⟨C, _, _, _, rfl⟩
        exact hartiganHeight_nonneg mergeExample1Fn_nonneg C
      · refine csSup_le_csSup ?_ (Set.nonempty_iff_ne_empty.mpr hempty) ?_
        · refine ⟨1, ?_⟩
          rintro _ ⟨C, _, _, _, rfl⟩
          exact hartiganHeight_mergeExample1Fn_le_one C
        · rintro r ⟨C, hC, hxC, hyC, rfl⟩
          have hC2 : C ∈ mergeExample1Tree2 := by
            simp only [mergeExample1Tree1, mergeExample1Tree2,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hC ⊢
            tauto
          exact ⟨C, hC2, hxC, hyC, rfl⟩
    · by_cases hempty :
          {r | ∃ C ∈ mergeExample1Tree2, x ∈ C ∧ y ∈ C ∧
            r = hartiganHeight mergeExample1Fn C} = ∅
      · rw [hempty, Real.sSup_empty]
        refine Real.sSup_nonneg ?_
        rintro _ ⟨C, _, _, _, rfl⟩
        exact hartiganHeight_nonneg mergeExample1Fn_nonneg C
      · refine csSup_le_csSup ?_ (Set.nonempty_iff_ne_empty.mpr hempty) ?_
        · refine ⟨1, ?_⟩
          rintro _ ⟨C, _, _, _, rfl⟩
          exact hartiganHeight_mergeExample1Fn_le_one C
        · rintro r ⟨C, hC, hxC, hyC, rfl⟩
          have hcases : C = mergeExample1A2 ∨ C ∈ mergeExample1Tree1 := by
            simp only [mergeExample1Tree1, mergeExample1Tree2,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hC ⊢
            tauto
          rcases hcases with rfl | hC'
          · exact ⟨mergeExample1A1 ∪ mergeExample1A2,
              by simp [mergeExample1Tree1], Or.inr hxC, Or.inr hyC,
              hartiganHeight_mergeExample1A2_eq.symm⟩
          · exact ⟨C, hC', hxC, hyC, rfl⟩
  simp only [mergeDistortion_def, hpt, sub_self, abs_zero]
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨_, rfl⟩; exact le_rfl)
  · exact le_csSup ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ ⟨(0, 0), rfl⟩

/-- Example 1: $\mathcal{C}$ and $\mathcal{C}'$ are not order-isomorphic because
$\mathcal{C}$ has cardinality $3$ while $\mathcal{C}'$ has cardinality $4$. -/
theorem mergeExample1_not_orderIso :
    ¬Nonempty (mergeExample1Tree1 ≃o mergeExample1Tree2) := by
  rintro ⟨e⟩
  have h1 : (1 / 2 : ℝ) ∈ mergeExample1A1 := by simp [mergeExample1A1]; norm_num
  have h2 : (3 / 2 : ℝ) ∈ mergeExample1A2 := by simp [mergeExample1A2]; norm_num
  have h3 : (5 / 2 : ℝ) ∈ mergeExample1A3 := by simp [mergeExample1A3]; norm_num
  have h12 : (3 / 2 : ℝ) ∉ mergeExample1A1 := by simp [mergeExample1A1]; norm_num
  have h21 : (1 / 2 : ℝ) ∉ mergeExample1A2 := by simp [mergeExample1A2]; norm_num
  have h312 : (5 / 2 : ℝ) ∉ mergeExample1A1 ∪ mergeExample1A2 := by
    simp [mergeExample1A1, mergeExample1A2]; norm_num
  let g : Fin 4 → mergeExample1Tree2 := fun i => match i with
    | 0 => ⟨mergeExample1A1, by simp [mergeExample1Tree2]⟩
    | 1 => ⟨mergeExample1A2, by simp [mergeExample1Tree2]⟩
    | 2 => ⟨mergeExample1A1 ∪ mergeExample1A2, by simp [mergeExample1Tree2]⟩
    | 3 => ⟨mergeExample1A1 ∪ mergeExample1A2 ∪ mergeExample1A3, by simp [mergeExample1Tree2]⟩
  have hinj_g : Function.Injective g := by
    intro i j hij
    have hset : (g i : Set ℝ) = (g j : Set ℝ) := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp only [g] at hset <;> try rfl
    · exact absurd (hset ▸ h1) h21
    · exact absurd (hset.symm ▸ Or.inr h2) h12
    · exact absurd (hset.symm ▸ Or.inr h3) (fun h => h312 (Or.inl h))
    · exact absurd (hset.symm ▸ h1) h21
    · exact absurd (hset.symm ▸ Or.inl h1) h21
    · exact absurd (hset.symm ▸ Or.inr h3) (fun h => h312 (Or.inr h))
    · exact absurd (hset ▸ Or.inr h2) h12
    · exact absurd (hset ▸ Or.inl h1) h21
    · exact absurd (hset.symm ▸ Or.inr h3) h312
    · exact absurd (hset ▸ Or.inr h3) (fun h => h312 (Or.inl h))
    · exact absurd (hset ▸ Or.inr h3) (fun h => h312 (Or.inr h))
    · exact absurd (hset ▸ Or.inr h3) h312
  have hex_idx : ∀ x : mergeExample1Tree1, ∃ k : Fin 3,
      (k = 0 ∧ (x : Set ℝ) = mergeExample1A1) ∨
      (k = 1 ∧ (x : Set ℝ) = mergeExample1A1 ∪ mergeExample1A2) ∨
      (k = 2 ∧ (x : Set ℝ) = mergeExample1A1 ∪ mergeExample1A2 ∪ mergeExample1A3) := by
    rintro ⟨S, hS⟩
    simp only [mergeExample1Tree1, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  choose idx hidx using hex_idx
  have hinj_idx : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rcases hidx x with ⟨hx0, hxS⟩ | ⟨hx1, hxS⟩ | ⟨hx2, hxS⟩ <;>
      rcases hidx y with ⟨hy0, hyS⟩ | ⟨hy1, hyS⟩ | ⟨hy2, hyS⟩ <;>
      simp_all
  have hle := Fintype.card_le_of_injective (fun j : Fin 4 => idx (e.symm (g j)))
    (hinj_idx.comp (e.symm.injective.comp hinj_g))
  simp at hle

/-- Second Appendix A example (`main.tex`, Appendix A): for $f = \mathbf{1}_A$
(with $A = (0, 1) \subseteq \mathbb{R}$), any two cluster trees $\mathcal{C}, \mathcal{C}'$ of
nonempty subsets of $A$ with the same point-pair coverage have zero merge distortion
$d_M((\mathcal{C}, h_f), (\mathcal{C}', h_f)) = 0$. -/
theorem constIndicator_mergeDistortion_eq_zero
    {X Y : Set ℝ} (D₁ : Dendrogram X) (D₂ : Dendrogram Y)
    (h1 : D₁.height = hartiganHeight (Set.indicator (Set.Ioo (0 : ℝ) 1) 1))
    (h2 : D₂.height = hartiganHeight (Set.indicator (Set.Ioo (0 : ℝ) 1) 1))
    (hsub1 : ∀ C ∈ D₁.clusters, C ⊆ Set.Ioo (0 : ℝ) 1)
    (hsub2 : ∀ C ∈ D₂.clusters, C ⊆ Set.Ioo (0 : ℝ) 1)
    (hpair : ∀ x y : ℝ,
      (∃ C ∈ D₁.clusters, x ∈ C ∧ y ∈ C) ↔ (∃ C ∈ D₂.clusters, x ∈ C ∧ y ∈ C)) :
    mergeDistortion D₁ D₂ = 0 := by
  have hht : ∀ {C : Set ℝ}, C.Nonempty → C ⊆ Set.Ioo (0 : ℝ) 1 →
      hartiganHeight (Set.indicator (Set.Ioo (0 : ℝ) 1) 1) C = 1 := by
    intro C hC hCsub
    have himg : Set.indicator (Set.Ioo (0 : ℝ) 1) (1 : ℝ → ℝ) '' C = {1} := by
      ext z
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact Set.indicator_of_mem (hCsub hw) 1
      · rintro rfl
        rcases hC with ⟨w, hw⟩
        exact ⟨w, hw, Set.indicator_of_mem (hCsub hw) 1⟩
    rw [hartiganHeight_def, himg, csInf_singleton]
  have hm_eq : ∀ x y : ℝ, mergeHeight D₁ x y = mergeHeight D₂ x y := by
    intro x y
    by_cases hex : ∃ C ∈ D₁.clusters, x ∈ C ∧ y ∈ C
    · have hex2 := (hpair x y).mp hex
      have hm1 : mergeHeight D₁ x y = 1 := by
        simp only [mergeHeight_def, h1]
        have hS1 : {r : ℝ | ∃ C ∈ D₁.clusters, x ∈ C ∧ y ∈ C ∧
            r = hartiganHeight (Set.indicator (Set.Ioo (0 : ℝ) 1) 1) C} = {1} := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨C, hC, hx, _, rfl⟩; exact hht ⟨x, hx⟩ (hsub1 C hC),
            fun hr => by rcases hex with ⟨C, hC, hx, hy⟩
                         exact ⟨C, hC, hx, hy, hr.trans (hht ⟨x, hx⟩ (hsub1 C hC)).symm⟩⟩
        rw [hS1, csSup_singleton]
      have hm2 : mergeHeight D₂ x y = 1 := by
        simp only [mergeHeight_def, h2]
        have hS2 : {r : ℝ | ∃ C ∈ D₂.clusters, x ∈ C ∧ y ∈ C ∧
            r = hartiganHeight (Set.indicator (Set.Ioo (0 : ℝ) 1) 1) C} = {1} := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨C, hC, hx, _, rfl⟩; exact hht ⟨x, hx⟩ (hsub2 C hC),
            fun hr => by rcases hex2 with ⟨C, hC, hx, hy⟩
                         exact ⟨C, hC, hx, hy, hr.trans (hht ⟨x, hx⟩ (hsub2 C hC)).symm⟩⟩
        rw [hS2, csSup_singleton]
      rw [hm1, hm2]
    · have hex2 : ¬∃ C ∈ D₂.clusters, x ∈ C ∧ y ∈ C := fun h => hex ((hpair x y).mpr h)
      have hm1 : mergeHeight D₁ x y = 0 := by
        simp only [mergeHeight_def]
        have hS1 : {r : ℝ | ∃ C ∈ D₁.clusters, x ∈ C ∧ y ∈ C ∧ r = D₁.height C} = ∅ := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨C, hC, hx, hy, _⟩; exact hex ⟨C, hC, hx, hy⟩
        rw [hS1, Real.sSup_empty]
      have hm2 : mergeHeight D₂ x y = 0 := by
        simp only [mergeHeight_def]
        have hS2 : {r : ℝ | ∃ C ∈ D₂.clusters, x ∈ C ∧ y ∈ C ∧ r = D₂.height C} = ∅ := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨C, hC, hx, hy, _⟩; exact hex2 ⟨C, hC, hx, hy⟩
        rw [hS2, Real.sSup_empty]
      rw [hm1, hm2]
  rw [mergeDistortion_def]
  apply le_antisymm
  · refine csSup_le ⟨0, ⟨(0, 0), by simp [hm_eq]⟩⟩ ?_
    rintro _ ⟨p, rfl⟩; simp [hm_eq]
  · exact (abs_nonneg _).trans
      (le_csSup ⟨0, by rintro _ ⟨p, rfl⟩; simp [hm_eq]⟩ ⟨(0, 0), rfl⟩)

end AppendixAExamples

/-! ### Source-Errata Counterexamples -/

section ErrataCounterexamples

/-! #### Counterexample to Lemma 4 (`main.tex`, lines 648–656) -/

/-- The compact subset $K = \{0\} \cup \{4^{-(n+1)} \mid n \in \mathbb{N}\} \subseteq [0, 1/4]$
whose connected component $\{0\}$ is not isolated in $K$. -/
noncomputable def cantorCombSet : Set ℝ :=
  {0} ∪ Set.range fun n : ℕ => (1 : ℝ) / 4 ^ (n + 1)

/-- The continuous function $f(x) = \max(0, 1 + x - 4\,\mathrm{dist}(x, K))$ on $\mathbb{R}$. -/
noncomputable def cantorCombFn (x : ℝ) : ℝ :=
  max 0 (1 + x - 4 * Metric.infDist x cantorCombSet)

lemma cantorCombSet_nonempty : cantorCombSet.Nonempty := ⟨0, Or.inl rfl⟩

lemma cantorCombSet_subset_Icc : cantorCombSet ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro y (rfl | ⟨n, rfl⟩)
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)

/-- `cantorCombFn` is continuous on $\mathbb{R}$. -/
theorem continuous_cantorCombFn : Continuous cantorCombFn :=
  continuous_const.max
    ((continuous_const.add continuous_id).sub
      (continuous_const.mul (Metric.continuous_infDist_pt cantorCombSet)))

/-- `cantorCombFn` is everywhere non-negative. -/
theorem cantorCombFn_nonneg (x : ℝ) : 0 ≤ cantorCombFn x := le_max_left _ _

/-- Every positive upper level set of `cantorCombFn` is bounded. -/
theorem isBounded_upperLevelSet_cantorCombFn {lam : ℝ} (hlam : 0 < lam) :
    Bornology.IsBounded (upperLevelSet cantorCombFn lam) := by
  refine (Metric.isBounded_Icc (-1 : ℝ) 2).subset fun x hx => ?_
  have hpos : 0 < 1 + x - 4 * Metric.infDist x cantorCombSet := by
    have hle : lam ≤ cantorCombFn x := mem_upperLevelSet.mp hx
    unfold cantorCombFn at hle
    rcases le_max_iff.mp hle with h0 | h1
    · linarith
    · exact hlam.trans_le h1
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hdist : -x ≤ Metric.infDist x cantorCombSet := by
      refine (Metric.le_infDist cantorCombSet_nonempty).mpr fun y hy => ?_
      have hy0 := (cantorCombSet_subset_Icc hy).1
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    linarith
  · by_contra hgt
    push Not at hgt
    have hdist : x - 1 ≤ Metric.infDist x cantorCombSet := by
      refine (Metric.le_infDist cantorCombSet_nonempty).mpr fun y hy => ?_
      have hy1 := (cantorCombSet_subset_Icc hy).2
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    linarith

lemma cantorCombFn_zero : cantorCombFn 0 = 1 := by
  have hd : Metric.infDist 0 cantorCombSet = 0 := Metric.infDist_zero_of_mem (Or.inl rfl)
  unfold cantorCombFn; rw [hd]; norm_num

lemma cantorCombFn_pow (n : ℕ) :
    cantorCombFn ((1 : ℝ) / 4 ^ (n + 1)) = 1 + (1 : ℝ) / 4 ^ (n + 1) := by
  have hmem : (1 : ℝ) / 4 ^ (n + 1) ∈ cantorCombSet := Or.inr ⟨n, rfl⟩
  have hd : Metric.infDist ((1 : ℝ) / 4 ^ (n + 1)) cantorCombSet = 0 :=
    Metric.infDist_zero_of_mem hmem
  unfold cantorCombFn; rw [hd]; simp only [one_div, mul_zero, sub_zero, sup_eq_right]; positivity

lemma cantorCombFn_neg_lt_one {x : ℝ} (hx : x < 0) : cantorCombFn x < 1 := by
  have hdist : -x ≤ Metric.infDist x cantorCombSet := by
    refine (Metric.le_infDist cantorCombSet_nonempty).mpr fun y hy => ?_
    have hy0 := (cantorCombSet_subset_Icc hy).1
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  unfold cantorCombFn
  exact max_lt zero_lt_one (by linarith)

lemma cantorCombFn_midpoint_lt_one (n : ℕ) :
    cantorCombFn ((5 / 2 : ℝ) * ((1 : ℝ) / 4 ^ (n + 2))) < 1 := by
  set u : ℝ := (1 : ℝ) / 4 ^ (n + 2)
  have hu : 0 < u := by positivity
  set m : ℝ := (5 / 2 : ℝ) * u
  have hdist : (3 / 2 : ℝ) * u ≤ Metric.infDist m cantorCombSet := by
    refine (Metric.le_infDist cantorCombSet_nonempty).mpr fun y hy => ?_
    rcases hy with rfl | ⟨k, rfl⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      dsimp [m]; linarith
    · rcases le_or_gt k n with hkn | hnk
      · have hpow : (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hkn)
        have h4u : 4 * u ≤ (1 : ℝ) / 4 ^ (k + 1) := by
          dsimp [u]
          have h4eq : (4 : ℝ) ^ (n + 2) = 4 * (4 : ℝ) ^ (n + 1) := by ring
          rw [h4eq]
          have h1 : 4 * (1 / (4 * (4 : ℝ) ^ (n + 1))) = 1 / (4 : ℝ) ^ (n + 1) := by field_simp
          rw [h1]
          exact one_div_le_one_div_of_le (by positivity) hpow
        rw [Real.dist_eq, abs_of_nonpos (by dsimp [m]; linarith)]
        dsimp [m]; linarith
      · have hpow : (4 : ℝ) ^ (n + 2) ≤ (4 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hnk)
        have hle_u : (1 : ℝ) / 4 ^ (k + 1) ≤ u :=
          one_div_le_one_div_of_le (by positivity) hpow
        rw [Real.dist_eq, abs_of_nonneg (by dsimp [m]; linarith)]
        dsimp [m]; linarith
  unfold cantorCombFn
  exact max_lt zero_lt_one (by dsimp [m]; linarith)

/-- In $U_1 = \{f \ge 1\}$ for `cantorCombFn`, the connected component of $0$ is the singleton
$\{0\}$. -/
theorem connectedComponentIn_cantorCombFn_one :
    connectedComponentIn (upperLevelSet cantorCombFn 1) 0 = {0} := by
  have h0_mem : (0 : ℝ) ∈ upperLevelSet cantorCombFn 1 := by
    rw [mem_upperLevelSet, cantorCombFn_zero]
  apply Set.Subset.antisymm
  · intro z hz
    rw [Set.mem_singleton_iff]
    by_contra hzne
    rcases lt_or_gt_of_ne hzne with hz_neg | hz_pos
    · have hz_up : 1 ≤ cantorCombFn z :=
        mem_upperLevelSet.mp (connectedComponentIn_subset _ 0 hz)
      linarith [cantorCombFn_neg_lt_one hz_neg]
    · obtain ⟨n, hn⟩ := exists_nat_gt (3 / z)
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn
      have hpow_gt : (n : ℝ) < (4 : ℝ) ^ (n + 2) := by
        have hnat : n < 4 ^ (n + 2) :=
          lt_of_lt_of_le (Nat.lt_succ_self n)
            ((Nat.succ_le_succ (Nat.le_add_right n 1)).trans (Nat.lt_two_pow_self.le.trans
              (Nat.pow_le_pow_left (by norm_num) (n + 2))))
        exact_mod_cast hnat
      set m : ℝ := (5 / 2 : ℝ) * ((1 : ℝ) / 4 ^ (n + 2))
      have hm_pos : 0 < m := by positivity
      have hm_lt_z : m < z := by
        dsimp [m]
        have h1 : 3 < (n : ℝ) * z := (div_lt_iff₀ hz_pos).mp hn
        have h2 : (5 / 2 : ℝ) < z * (4 : ℝ) ^ (n + 2) := by nlinarith
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        linarith
      have hm_not_up : m ∉ upperLevelSet cantorCombFn 1 := by
        rw [mem_upperLevelSet, not_le]
        exact cantorCombFn_midpoint_lt_one n
      have hconn := isConnected_connectedComponentIn_iff.mpr h0_mem
      have hsub : connectedComponentIn (upperLevelSet cantorCombFn 1) 0 ⊆
          Set.Iio m ∪ Set.Ioi m := by
        intro w hw
        rcases lt_trichotomy w m with hlt | rfl | hgt
        · exact Or.inl hlt
        · exact absurd (connectedComponentIn_subset _ 0 hw) hm_not_up
        · exact Or.inr hgt
      rcases hconn.isPreconnected (Set.Iio m) (Set.Ioi m) isOpen_Iio isOpen_Ioi hsub
          ⟨0, mem_connectedComponentIn h0_mem, hm_pos⟩ ⟨z, hz, hm_lt_z⟩ with ⟨w, _, hw1, hw2⟩
      linarith [Set.mem_Iio.mp hw1, Set.mem_Ioi.mp hw2]
  · exact Set.singleton_subset_iff.mpr (mem_connectedComponentIn h0_mem)

/-- $0$ is not a mode of `cantorCombFn`, refuting Lemma 4 without an isolation
assumption on the connected component. -/
theorem not_isMode_cantorCombFn_zero : ¬IsMode cantorCombFn 0 := by
  rw [isMode_iff]
  rintro ⟨_, r, hr, hmax⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  have hpow_gt : (n : ℝ) < (4 : ℝ) ^ (n + 1) := by
    have hnat : n < 4 ^ (n + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self n)
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by norm_num) (n + 1)))
    exact_mod_cast hnat
  set y : ℝ := (1 : ℝ) / 4 ^ (n + 1)
  have hy_pos : 0 < y := by positivity
  have hy_le_r : y ≤ r := by
    dsimp [y]
    have h1 : 1 < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hy_ball : y ∈ Metric.closedBall (0 : ℝ) r := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
    exact hy_le_r
  have hle := hmax y hy_ball
  rw [cantorCombFn_zero, cantorCombFn_pow] at hle
  linarith

/-! #### Counterexample to the Unscaled Shift in Proposition 5 (`d = 3`) -/

/-- The unscaled half-integer shift origin used in the proof of Proposition 5
(`main.tex`, lines 753–756), shifting previous coordinates by $-1/2$ at every odd coordinate. -/
noncomputable def unscaledHalfShiftOrigin : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℝ)
  | 0, _ => fun _ => 0
  | d + 1, k =>
      let kd := k (Fin.last d)
      let k' := Fin.init k
      Fin.lastCases (kd : ℝ) fun j =>
        if Even kd then unscaledHalfShiftOrigin d k' j else unscaledHalfShiftOrigin d k' j - 1 / 2

@[simp] lemma unscaledHalfShiftOrigin_zero (k : Fin 0 → ℤ) (i : Fin 0) :
    unscaledHalfShiftOrigin 0 k i = 0 := by rfl

@[simp] lemma unscaledHalfShiftOrigin_succ_last (d : ℕ) (k : Fin (d + 1) → ℤ) :
    unscaledHalfShiftOrigin (d + 1) k (Fin.last d) = (k (Fin.last d) : ℝ) := by
  simp [unscaledHalfShiftOrigin]

@[simp] lemma unscaledHalfShiftOrigin_succ_castSucc (d : ℕ) (k : Fin (d + 1) → ℤ) (j : Fin d) :
    unscaledHalfShiftOrigin (d + 1) k (Fin.castSucc j) =
      if Even (k (Fin.last d)) then unscaledHalfShiftOrigin d (Fin.init k) j
      else unscaledHalfShiftOrigin d (Fin.init k) j - 1 / 2 := by
  simp [unscaledHalfShiftOrigin]

private lemma shiftGridOrigin_three_zero (k : Fin 3 → ℤ) :
    shiftGridOrigin 3 k 0 = shiftGridOrigin 3 k (Fin.castSucc (Fin.castSucc 0)) := rfl

private lemma shiftGridOrigin_three_one (k : Fin 3 → ℤ) :
    shiftGridOrigin 3 k 1 = shiftGridOrigin 3 k (Fin.castSucc (Fin.last 1)) := rfl

private lemma shiftGridOrigin_three_two (k : Fin 3 → ℤ) :
    shiftGridOrigin 3 k 2 = shiftGridOrigin 3 k (Fin.last 2) := rfl

private lemma unscaledHalfShiftOrigin_three_zero (k : Fin 3 → ℤ) :
    unscaledHalfShiftOrigin 3 k 0 =
      unscaledHalfShiftOrigin 3 k (Fin.castSucc (Fin.castSucc 0)) := rfl

private lemma unscaledHalfShiftOrigin_three_one (k : Fin 3 → ℤ) :
    unscaledHalfShiftOrigin 3 k 1 =
      unscaledHalfShiftOrigin 3 k (Fin.castSucc (Fin.last 1)) := rfl

private lemma unscaledHalfShiftOrigin_three_two (k : Fin 3 → ℤ) :
    unscaledHalfShiftOrigin 3 k 2 = unscaledHalfShiftOrigin 3 k (Fin.last 2) := rfl

private lemma shiftGridOrigin_zero_vec (i : Fin 3) : shiftGridOrigin 3 ![0, 0, 0] i = 0 := by
  fin_cases i
  · change shiftGridOrigin 3 ![0, 0, 0] 0 = 0
    rw [shiftGridOrigin_three_zero, shiftGridOrigin_succ_castSucc, shiftGridOrigin_succ_castSucc,
      show (0 : Fin 1) = Fin.last 0 from rfl, shiftGridOrigin_succ_last]
    simp [Fin.init]
  · change shiftGridOrigin 3 ![0, 0, 0] 1 = 0
    rw [shiftGridOrigin_three_one, shiftGridOrigin_succ_castSucc, shiftGridOrigin_succ_last]
    simp [Fin.init]
  · change shiftGridOrigin 3 ![0, 0, 0] 2 = 0
    rw [shiftGridOrigin_three_two, shiftGridOrigin_succ_last]
    norm_num

private lemma unscaledHalfShiftOrigin_zero_vec (i : Fin 3) :
    unscaledHalfShiftOrigin 3 ![0, 0, 0] i = 0 := by
  fin_cases i
  · change unscaledHalfShiftOrigin 3 ![0, 0, 0] 0 = 0
    rw [unscaledHalfShiftOrigin_three_zero, unscaledHalfShiftOrigin_succ_castSucc,
      unscaledHalfShiftOrigin_succ_castSucc, show (0 : Fin 1) = Fin.last 0 from rfl,
      unscaledHalfShiftOrigin_succ_last]
    simp [Fin.init]
  · change unscaledHalfShiftOrigin 3 ![0, 0, 0] 1 = 0
    rw [unscaledHalfShiftOrigin_three_one, unscaledHalfShiftOrigin_succ_castSucc,
      unscaledHalfShiftOrigin_succ_last]
    simp [Fin.init]
  · change unscaledHalfShiftOrigin 3 ![0, 0, 0] 2 = 0
    rw [unscaledHalfShiftOrigin_three_two, unscaledHalfShiftOrigin_succ_last]
    norm_num

private lemma unscaledHalfShiftOrigin_counter_vec :
    unscaledHalfShiftOrigin 3 ![2, 1, 1] 0 = 1 ∧
      unscaledHalfShiftOrigin 3 ![2, 1, 1] 1 = 1 / 2 ∧
      unscaledHalfShiftOrigin 3 ![2, 1, 1] 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [unscaledHalfShiftOrigin_three_zero, unscaledHalfShiftOrigin_succ_castSucc,
      unscaledHalfShiftOrigin_succ_castSucc, show (0 : Fin 1) = Fin.last 0 from rfl,
      unscaledHalfShiftOrigin_succ_last]
    simp only [Fin.init]
    norm_num
  · rw [unscaledHalfShiftOrigin_three_one, unscaledHalfShiftOrigin_succ_castSucc,
      unscaledHalfShiftOrigin_succ_last]
    simp only [Fin.init]
    norm_num
  · rw [unscaledHalfShiftOrigin_three_two, unscaledHalfShiftOrigin_succ_last]
    norm_num

/-- Half-open unit hypercube anchored at `unscaledHalfShiftOrigin d k`. -/
def unscaledHalfShiftCell (d : ℕ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, unscaledHalfShiftOrigin d k i ≤ x i ∧ x i < unscaledHalfShiftOrigin d k i + 1}

/-- In dimension $d = 3$, the two cells $A_{(0, 0, 0)} = [0, 1)^3$ and
$A_{(2, 1, 1)} = [1, 2) \times [1/2, 3/2) \times [1, 2)$ have connected closure union
$\overline{A_{(0, 0, 0)}} \cup \overline{A_{(2, 1, 1)}}$ (intersecting along the segment
$\{1\} \times [1/2, 1] \times \{1\}$). -/
theorem isConnected_closure_union_unscaledHalfShiftCell :
    IsConnected
      (closure (unscaledHalfShiftCell 3 ![0, 0, 0]) ∪
        closure (unscaledHalfShiftCell 3 ![2, 1, 1])) := by
  have h0 : unscaledHalfShiftCell 3 ![0, 0, 0] = shiftGridCell 3 ![0, 0, 0] := by
    ext x
    simp only [unscaledHalfShiftCell, mem_shiftGridCell, Set.mem_ofPred_eq,
      shiftGridOrigin_zero_vec, unscaledHalfShiftOrigin_zero_vec]
  have h1 : unscaledHalfShiftCell 3 ![2, 1, 1] =
      {x : EuclideanSpace ℝ (Fin 3) |
        (1 ≤ x 0 ∧ x 0 < 2) ∧ (1 / 2 ≤ x 1 ∧ x 1 < 3 / 2) ∧ (1 ≤ x 2 ∧ x 2 < 2)} := by
    ext x
    simp only [unscaledHalfShiftCell, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue,
      IsEmpty.forall_iff, and_true]
    rw [show (Fin.succ 0 : Fin 3) = 1 from rfl,
      show ((Fin.succ 0).succ : Fin 3) = 2 from rfl,
      unscaledHalfShiftOrigin_counter_vec.1, unscaledHalfShiftOrigin_counter_vec.2.1,
      unscaledHalfShiftOrigin_counter_vec.2.2]
    norm_num
  have hcl0 : closure (unscaledHalfShiftCell 3 ![0, 0, 0]) =
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ 1} := by
    rw [h0, closure_shiftGridCell]
    ext x
    simp only [Set.mem_ofPred_eq, shiftGridOrigin_zero_vec, zero_add]
  have hcl1 : closure (unscaledHalfShiftCell 3 ![2, 1, 1]) =
      {x : EuclideanSpace ℝ (Fin 3) |
        (1 ≤ x 0 ∧ x 0 ≤ 2) ∧ (1 / 2 ≤ x 1 ∧ x 1 ≤ 3 / 2) ∧ (1 ≤ x 2 ∧ x 2 ≤ 2)} := by
    let φ := Homeomorph.addRight (WithLp.toLp 2 (![-1, -(1 / 2), -1] : Fin 3 → ℝ))
    have hshift : unscaledHalfShiftCell 3 ![2, 1, 1] = φ ⁻¹' shiftGridCell 3 ![0, 0, 0] := by
      rw [h1]; ext x
      simp only [Set.mem_preimage, mem_shiftGridCell, shiftGridOrigin_zero_vec, zero_add,
        Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, φ]
      norm_num
    rw [hshift, ← φ.preimage_closure, closure_shiftGridCell]
    ext x
    simp only [Set.mem_preimage, shiftGridOrigin_zero_vec, zero_add, Set.mem_ofPred_eq,
      Fin.forall_fin_succ, Fin.isValue, φ]
    norm_num
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 1 / 2, 1] : Fin 3 → ℝ)
  have hc0 : IsConnected (closure (unscaledHalfShiftCell 3 ![0, 0, 0])) := by
    rw [h0]; exact (isConnected_shiftGridCell 3 ![0, 0, 0]).closure
  have hc1 : IsConnected (closure (unscaledHalfShiftCell 3 ![2, 1, 1])) := by
    rw [hcl1]
    have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 3) |
        (1 ≤ x 0 ∧ x 0 ≤ 2) ∧ (1 / 2 ≤ x 1 ∧ x 1 ≤ 3 / 2) ∧ (1 ≤ x 2 ∧ x 2 ≤ 2)} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
        ⟨by nlinarith, by nlinarith⟩⟩
    exact hconv.isConnected ⟨p, by simp [p]; norm_num⟩
  refine hc0.union ⟨p, ?_, ?_⟩ hc1
  · rw [hcl0]; intro i; fin_cases i <;> simp [p]; norm_num
  · rw [hcl1]; simp [p]; norm_num

/-- Yet $\mathrm{int}(\overline{A_{(0, 0, 0)}} \cup \overline{A_{(2, 1, 1)}})$ is disconnected
because the closures meet only along a $1$-dimensional edge, so `AreNeighbors` fails in $d = 3$. -/
theorem not_areNeighbors_unscaledHalfShiftCell :
    ¬AreNeighbors (unscaledHalfShiftCell 3 ![0, 0, 0]) (unscaledHalfShiftCell 3 ![2, 1, 1]) := by
  have h0 : unscaledHalfShiftCell 3 ![0, 0, 0] = shiftGridCell 3 ![0, 0, 0] := by
    ext x
    simp only [unscaledHalfShiftCell, mem_shiftGridCell, Set.mem_ofPred_eq,
      shiftGridOrigin_zero_vec, unscaledHalfShiftOrigin_zero_vec]
  have h1 : unscaledHalfShiftCell 3 ![2, 1, 1] =
      {x : EuclideanSpace ℝ (Fin 3) |
        (1 ≤ x 0 ∧ x 0 < 2) ∧ (1 / 2 ≤ x 1 ∧ x 1 < 3 / 2) ∧ (1 ≤ x 2 ∧ x 2 < 2)} := by
    ext x
    simp only [unscaledHalfShiftCell, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue,
      IsEmpty.forall_iff, and_true]
    rw [show (Fin.succ 0 : Fin 3) = 1 from rfl,
      show ((Fin.succ 0).succ : Fin 3) = 2 from rfl,
      unscaledHalfShiftOrigin_counter_vec.1, unscaledHalfShiftOrigin_counter_vec.2.1,
      unscaledHalfShiftOrigin_counter_vec.2.2]
    norm_num
  have hcl0 : closure (unscaledHalfShiftCell 3 ![0, 0, 0]) =
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ 1} := by
    rw [h0, closure_shiftGridCell]
    ext x
    simp only [Set.mem_ofPred_eq, shiftGridOrigin_zero_vec, zero_add]
  have hcl1 : closure (unscaledHalfShiftCell 3 ![2, 1, 1]) =
      {x : EuclideanSpace ℝ (Fin 3) |
        (1 ≤ x 0 ∧ x 0 ≤ 2) ∧ (1 / 2 ≤ x 1 ∧ x 1 ≤ 3 / 2) ∧ (1 ≤ x 2 ∧ x 2 ≤ 2)} := by
    let φ := Homeomorph.addRight (WithLp.toLp 2 (![-1, -(1 / 2), -1] : Fin 3 → ℝ))
    have hshift : unscaledHalfShiftCell 3 ![2, 1, 1] = φ ⁻¹' shiftGridCell 3 ![0, 0, 0] := by
      rw [h1]; ext x
      simp only [Set.mem_preimage, mem_shiftGridCell, shiftGridOrigin_zero_vec, zero_add,
        Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, φ]
      norm_num
    rw [hshift, ← φ.preimage_closure, closure_shiftGridCell]
    ext x
    simp only [Set.mem_preimage, shiftGridOrigin_zero_vec, zero_add, Set.mem_ofPred_eq,
      Fin.forall_fin_succ, Fin.isValue, φ]
    norm_num
  intro hnb
  rw [areNeighbors_def] at hnb
  have hsub : interior (closure (unscaledHalfShiftCell 3 ![0, 0, 0]) ∪
      closure (unscaledHalfShiftCell 3 ![2, 1, 1])) ⊆
      {x : EuclideanSpace ℝ (Fin 3) | x 0 < 1} ∪ {x : EuclideanSpace ℝ (Fin 3) | 1 < x 0} := by
    intro x hx
    rcases lt_trichotomy (x 0) 1 with hlt | heq | hgt
    · exact Or.inl hlt
    · exfalso
      rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨r, hr, hball⟩
      set δ := min (r / 4) (1 / 4)
      have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
      have hδ_le : δ ≤ r / 4 := min_le_left _ _
      rcases le_or_gt (x 2) 1 with hx2_le | hx2_gt
      · let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![x 0 + δ, x 1, x 2 - δ] : Fin 3 → ℝ)
        have hy0 : y 0 = x 0 + δ := rfl
        have hy1 : y 1 = x 1 := rfl
        have hy2 : y 2 = x 2 - δ := rfl
        have hy_ball : y ∈ Metric.ball x r := by
          rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq,
            Real.dist_eq, Real.dist_eq, hy0, hy1, hy2]
          simp only [add_sub_cancel_left, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero, sub_sub_cancel_left, abs_neg, sq_abs]
          rw [Real.sqrt_lt' hr]
          nlinarith [sq_nonneg δ]
        have hy_cl := interior_subset (hball hy_ball)
        rw [hcl0, hcl1] at hy_cl
        rcases hy_cl with hyA | hyB
        · have := (hyA 0).2; rw [hy0] at this; linarith
        · have := hyB.2.2.1; rw [hy2] at this; linarith
      · let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![x 0 - δ, x 1, x 2] : Fin 3 → ℝ)
        have hy0 : y 0 = x 0 - δ := rfl
        have hy1 : y 1 = x 1 := rfl
        have hy2 : y 2 = x 2 := rfl
        have hy_ball : y ∈ Metric.ball x r := by
          rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq,
            Real.dist_eq, Real.dist_eq, hy0, hy1, hy2]
          simp only [sub_sub_cancel_left, abs_neg, sq_abs, sub_self, abs_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          rw [Real.sqrt_sq hδ.le]
          linarith
        have hy_cl := interior_subset (hball hy_ball)
        rw [hcl0, hcl1] at hy_cl
        rcases hy_cl with hyA | hyB
        · have := (hyA 2).2; rw [hy2] at this; linarith
        · have := hyB.1.1; rw [hy0] at this; linarith
    · exact Or.inr hgt
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ)
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![3 / 2, 1, 3 / 2] : Fin 3 → ℝ)
  have hp₀ : p₀ ∈ interior (closure (unscaledHalfShiftCell 3 ![0, 0, 0]) ∪
      closure (unscaledHalfShiftCell 3 ![2, 1, 1])) := by
    rw [h0]
    refine interior_mono (subset_closure.trans Set.subset_union_left) ?_
    rw [interior_shiftGridCell]
    simp only [Set.mem_ofPred_eq, shiftGridOrigin_zero_vec, zero_add]
    intro i; fin_cases i <;> simp [p₀] <;> norm_num
  have hp₁_open : IsOpen {x : EuclideanSpace ℝ (Fin 3) |
      (1 < x 0 ∧ x 0 < 2) ∧ (1 / 2 < x 1 ∧ x 1 < 3 / 2) ∧ (1 < x 2 ∧ x 2 < 2)} := by
    have heq : {x : EuclideanSpace ℝ (Fin 3) |
        (1 < x 0 ∧ x 0 < 2) ∧ (1 / 2 < x 1 ∧ x 1 < 3 / 2) ∧ (1 < x 2 ∧ x 2 < 2)} =
        ((fun x : EuclideanSpace ℝ (Fin 3) => x 0) ⁻¹' Set.Ioo 1 2) ∩
        (((fun x : EuclideanSpace ℝ (Fin 3) => x 1) ⁻¹' Set.Ioo (1 / 2) (3 / 2)) ∩
         ((fun x : EuclideanSpace ℝ (Fin 3) => x 2) ⁻¹' Set.Ioo 1 2)) := by ext x; simp
    rw [heq]
    exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
      ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
       (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))
  have hp₁ : p₁ ∈ interior (closure (unscaledHalfShiftCell 3 ![0, 0, 0]) ∪
      closure (unscaledHalfShiftCell 3 ![2, 1, 1])) := by
    refine interior_mono (subset_closure.trans Set.subset_union_right) ?_
    rw [h1]
    exact mem_interior.mpr
      ⟨{x : EuclideanSpace ℝ (Fin 3) |
          (1 < x 0 ∧ x 0 < 2) ∧ (1 / 2 < x 1 ∧ x 1 < 3 / 2) ∧ (1 < x 2 ∧ x 2 < 2)},
        fun x hx => ⟨⟨hx.1.1.le, hx.1.2⟩, ⟨hx.2.1.1.le, hx.2.1.2⟩, ⟨hx.2.2.1.le, hx.2.2.2⟩⟩,
        hp₁_open, by simp [p₁]; norm_num⟩
  rcases hnb.isPreconnected {x : EuclideanSpace ℝ (Fin 3) | x 0 < 1}
      {x : EuclideanSpace ℝ (Fin 3) | 1 < x 0}
      (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const)
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))
      hsub ⟨p₀, hp₀, by simp [p₀]; norm_num⟩ ⟨p₁, hp₁, by simp [p₁]; norm_num⟩ with
    ⟨z, _, hz1, hz2⟩
  linarith [show z 0 < 1 from hz1, show 1 < z 0 from hz2]

end ErrataCounterexamples

end Papers.arxiv_2407_03574
