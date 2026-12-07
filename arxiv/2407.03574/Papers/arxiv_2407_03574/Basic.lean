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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Cluster Trees, Hartigan Cluster Trees, Dendrograms, and Merge Distortion

Core definitions and foundational results from Section 2 of Ery
Arias-Castro and Elizabeth Coda, *An Axiomatic Definition of Hierarchical Clustering*
(`arXiv:2407.03574v1`):

- Hierarchical clusterings (cluster trees) of a subset $\mathcal{X} \subseteq \Omega$ and of a
  function's support $\mathrm{supp}(f) = \mathrm{clo}\{f \neq 0\}$;
- The Hartigan cluster tree $\mathcal{H}_f$ consisting of the connected components of upper
  $\lambda$-level sets $\{f \ge \lambda\}$ for $\lambda > 0$, together with its canonical height
  function $h_f(C) = \inf_{x \in C} f(x)$;
- Dendrograms $(\mathcal{C}, h)$, merge height $m_{(\mathcal{C}, h)}(x, y)$, the Hartigan merge
  height characterization, the merge distortion pseudometric $d_M$, and stability under uniform
  perturbations $d_M((\mathcal{H}_f, h_f), (\mathcal{H}_g, h_g)) \le \|f - g\|_\infty$;
- Neighboring sets $A \sim B$ ($\mathrm{int}(\overline{A} \cup \overline{B})$ connected),
  region neighborhoods $\mathcal{N}(A)$, and the internally connected property.

## Main declarations

- `Papers.arxiv_2407_03574.IsClusterTree`, `Papers.arxiv_2407_03574.IsClusterTreeOf`
- `Papers.arxiv_2407_03574.upperLevelSet`, `Papers.arxiv_2407_03574.strictUpperLevelSet`,
  `Papers.arxiv_2407_03574.levelSet`
- `Papers.arxiv_2407_03574.hartiganTree`, `Papers.arxiv_2407_03574.isClusterTree_hartiganTree`
- `Papers.arxiv_2407_03574.Dendrogram`, `Papers.arxiv_2407_03574.hartiganHeight`,
  `Papers.arxiv_2407_03574.hartiganDendrogram`
- `Papers.arxiv_2407_03574.mergeHeight`, `Papers.arxiv_2407_03574.mergeHeight_hartigan`
- `Papers.arxiv_2407_03574.mergeDistortion`, `Papers.arxiv_2407_03574.supNormDiff`,
  `Papers.arxiv_2407_03574.mergeDistortion_hartigan_le`
- `Papers.arxiv_2407_03574.AreNeighbors`, `Papers.arxiv_2407_03574.regionNeighborhood`,
  `Papers.arxiv_2407_03574.HasInternallyConnectedProperty`

## Source correspondence (`main.tex`, `arXiv:2407.03574v1`)

- Definition 1: `IsClusterTree`, `IsClusterTreeOf`
- Definition 2: `hartiganTree`, `isClusterTree_hartiganTree`
- Eq. (1): `Dendrogram`, `hartiganHeight`, `hartiganDendrogram`
- Eqs. (2)–(3): `mergeHeight`, `mergeHeight_hartigan`
- Definition 5: `mergeDistortion`, `mergeDistortion_nonneg`,
  `mergeDistortion_self`, `mergeDistortion_symm`, `mergeDistortion_triangle`
- Lemma 1: `supNormDiff`, `mergeDistortion_hartigan_le`
- Definition 6: `AreNeighbors`, `regionNeighborhood`
- Definition 7: `HasInternallyConnectedProperty`

## Formalization Notes
None in Section 2.
-/

public section

namespace Papers.arxiv_2407_03574

/-! ### Level Sets and Cluster Trees -/

section LevelSets

variable {α : Type*}

/-- The upper $\lambda$-level set $U_\lambda = \{x \mid f(x) \ge \lambda\}$. -/
def upperLevelSet (f : α → ℝ) (lam : ℝ) : Set α := {x | lam ≤ f x}

lemma upperLevelSet_def (f : α → ℝ) (lam : ℝ) :
    upperLevelSet f lam = {x | lam ≤ f x} := by rfl

@[simp, grind =]
lemma mem_upperLevelSet {f : α → ℝ} {lam : ℝ} {x : α} :
    x ∈ upperLevelSet f lam ↔ lam ≤ f x := Iff.rfl

/-- Antitonicity of upper level sets in the threshold $\lambda$. -/
lemma upperLevelSet_anti {f : α → ℝ} {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    upperLevelSet f lam₂ ⊆ upperLevelSet f lam₁ :=
  fun _ hx => h.trans hx

/-- The strict upper $\lambda$-level set $\{x \mid f(x) > \lambda\}$. -/
def strictUpperLevelSet (f : α → ℝ) (lam : ℝ) : Set α := {x | lam < f x}

lemma strictUpperLevelSet_def (f : α → ℝ) (lam : ℝ) :
    strictUpperLevelSet f lam = {x | lam < f x} := by rfl

@[simp, grind =]
lemma mem_strictUpperLevelSet {f : α → ℝ} {lam : ℝ} {x : α} :
    x ∈ strictUpperLevelSet f lam ↔ lam < f x := Iff.rfl

/-- The exact $\lambda$-level set $L_\lambda = \{x \mid f(x) = \lambda\}$. -/
def levelSet (f : α → ℝ) (lam : ℝ) : Set α := {x | f x = lam}

lemma levelSet_def (f : α → ℝ) (lam : ℝ) :
    levelSet f lam = {x | f x = lam} := by rfl

@[simp, grind =]
lemma mem_levelSet {f : α → ℝ} {lam : ℝ} {x : α} :
    x ∈ levelSet f lam ↔ f x = lam := Iff.rfl

/-- Every strict upper level set is contained in the corresponding upper level set. -/
lemma strictUpperLevelSet_subset_upperLevelSet (f : α → ℝ) (lam : ℝ) :
    strictUpperLevelSet f lam ⊆ upperLevelSet f lam :=
  fun _ hx => mem_upperLevelSet.mpr (le_of_lt (mem_strictUpperLevelSet.mp hx))

/-- Every level set is contained in the corresponding upper level set. -/
lemma levelSet_subset_upperLevelSet (f : α → ℝ) (lam : ℝ) :
    levelSet f lam ⊆ upperLevelSet f lam :=
  fun _ hx => mem_upperLevelSet.mpr (ge_of_eq (mem_levelSet.mp hx))

end LevelSets

section ClusterTree

variable {α : Type*} [TopologicalSpace α]

/-- A hierarchical clustering (cluster tree) of $\mathcal{X} \subseteq \alpha$: a collection of
connected subsets of $\mathcal{X}$ any two of which are either disjoint or nested. -/
def IsClusterTree (X : Set α) (𝒞 : Set (Set α)) : Prop :=
  (∀ C ∈ 𝒞, C ⊆ X ∧ IsConnected C) ∧
    (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁)

lemma isClusterTree_def (X : Set α) (𝒞 : Set (Set α)) :
    IsClusterTree X 𝒞 =
      ((∀ C ∈ 𝒞, C ⊆ X ∧ IsConnected C) ∧
        (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁)) := by rfl

lemma isClusterTree_iff {X : Set α} {𝒞 : Set (Set α)} :
    IsClusterTree X 𝒞 ↔
      (∀ C ∈ 𝒞, C ⊆ X ∧ IsConnected C) ∧
        (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) := Iff.rfl

/-- A hierarchical clustering of a function $f : \alpha \to \mathbb{R}$ is a cluster tree of its
topological support $\mathrm{supp}(f) = \mathrm{clo}\{f \neq 0\}$. -/
def IsClusterTreeOf (f : α → ℝ) (𝒞 : Set (Set α)) : Prop :=
  IsClusterTree (tsupport f) 𝒞

lemma isClusterTreeOf_def (f : α → ℝ) (𝒞 : Set (Set α)) :
    IsClusterTreeOf f 𝒞 = IsClusterTree (tsupport f) 𝒞 := by rfl

@[simp, grind =]
lemma isClusterTreeOf_iff {f : α → ℝ} {𝒞 : Set (Set α)} :
    IsClusterTreeOf f 𝒞 ↔ IsClusterTree (tsupport f) 𝒞 := Iff.rfl

/-- Every cluster in a cluster tree of $f$ is connected (and in particular nonempty). -/
lemma IsClusterTreeOf.isConnected {f : α → ℝ} {𝒞 : Set (Set α)}
    (h𝒞 : IsClusterTreeOf f 𝒞) {C : Set α} (hC : C ∈ 𝒞) : IsConnected C :=
  (h𝒞.1 C hC).2

/-- Every cluster in a cluster tree of $f$ is contained in $\mathrm{supp}(f)$. -/
lemma IsClusterTreeOf.subset {f : α → ℝ} {𝒞 : Set (Set α)}
    (h𝒞 : IsClusterTreeOf f 𝒞) {C : Set α} (hC : C ∈ 𝒞) : C ⊆ tsupport f :=
  (h𝒞.1 C hC).1

/-- Any two intersecting clusters in a cluster tree of $f$ are nested. -/
lemma IsClusterTreeOf.nested_of_not_disjoint {f : α → ℝ} {𝒞 : Set (Set α)}
    (h𝒞 : IsClusterTreeOf f 𝒞) {C₁ C₂ : Set α} (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞)
    (hnd : ¬Disjoint C₁ C₂) : C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ :=
  (h𝒞.2 C₁ h₁ C₂ h₂).resolve_left hnd

/-- Every cluster in a cluster tree is connected (and in particular nonempty). -/
lemma IsClusterTree.isConnected {X : Set α} {𝒞 : Set (Set α)}
    (h𝒞 : IsClusterTree X 𝒞) {C : Set α} (hC : C ∈ 𝒞) : IsConnected C :=
  (h𝒞.1 C hC).2

/-- Every cluster in a cluster tree is a subset of the ambient domain $\mathcal{X}$. -/
lemma IsClusterTree.subset {X : Set α} {𝒞 : Set (Set α)}
    (h𝒞 : IsClusterTree X 𝒞) {C : Set α} (hC : C ∈ 𝒞) : C ⊆ X :=
  (h𝒞.1 C hC).1

/-- Any two intersecting clusters in a cluster tree are nested. -/
lemma IsClusterTree.nested_of_not_disjoint {X : Set α} {𝒞 : Set (Set α)}
    (h𝒞 : IsClusterTree X 𝒞) {C₁ C₂ : Set α} (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞)
    (hnd : ¬Disjoint C₁ C₂) : C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ :=
  (h𝒞.2 C₁ h₁ C₂ h₂).resolve_left hnd

/-- Monotonicity of `IsClusterTree` with respect to enlarging the ambient domain. -/
lemma IsClusterTree.mono_domain {X Y : Set α} {𝒞 : Set (Set α)}
    (h𝒞 : IsClusterTree X 𝒞) (hXY : X ⊆ Y) : IsClusterTree Y 𝒞 :=
  ⟨fun C hC => ⟨(h𝒞.1 C hC).1.trans hXY, (h𝒞.1 C hC).2⟩, h𝒞.2⟩

/-- Removing clusters preserves the cluster tree property. -/
lemma IsClusterTree.subset_clusters {X : Set α} {𝒞₁ 𝒞₂ : Set (Set α)}
    (h₂ : IsClusterTree X 𝒞₂) (hsub : 𝒞₁ ⊆ 𝒞₂) : IsClusterTree X 𝒞₁ :=
  ⟨fun C hC => h₂.1 C (hsub hC), fun C₁ h₁ C₂ h₂' => h₂.2 C₁ (hsub h₁) C₂ (hsub h₂')⟩

/-- The Hartigan cluster tree $\mathcal{H}_f$, consisting of all connected components of upper
$\lambda$-level sets $\{f \ge \lambda\}$ for $\lambda > 0$. -/
def hartiganTree (f : α → ℝ) : Set (Set α) :=
  {C | ∃ lam > (0 : ℝ), ∃ x ∈ upperLevelSet f lam,
    C = connectedComponentIn (upperLevelSet f lam) x}

lemma hartiganTree_def (f : α → ℝ) :
    hartiganTree f =
      {C | ∃ lam > (0 : ℝ), ∃ x ∈ upperLevelSet f lam,
        C = connectedComponentIn (upperLevelSet f lam) x} := by rfl

@[simp, grind =]
lemma mem_hartiganTree {f : α → ℝ} {C : Set α} :
    C ∈ hartiganTree f ↔
      ∃ lam > (0 : ℝ), ∃ x ∈ upperLevelSet f lam,
        C = connectedComponentIn (upperLevelSet f lam) x := Iff.rfl

/-- Any connected component of $\{f \ge \lambda\}$ for $\lambda > 0$ belongs to $\mathcal{H}_f$. -/
lemma connectedComponentIn_mem_hartiganTree {f : α → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {x : α} (hx : x ∈ upperLevelSet f lam) :
    connectedComponentIn (upperLevelSet f lam) x ∈ hartiganTree f :=
  ⟨lam, hlam, x, hx, rfl⟩

/-- The Hartigan cluster tree $\mathcal{H}_f$ is a hierarchical clustering of
$\mathrm{supp}(f)$. -/
theorem isClusterTree_hartiganTree (f : α → ℝ) : IsClusterTreeOf f (hartiganTree f) := by
  refine ⟨?_, ?_⟩
  · rintro C ⟨lam, hlam, x, hx, rfl⟩
    refine ⟨?_, isConnected_connectedComponentIn_iff.mpr hx⟩
    intro y hy
    have hy' : lam ≤ f y := connectedComponentIn_subset (upperLevelSet f lam) x hy
    exact subset_tsupport f (ne_of_gt (hlam.trans_le hy'))
  · rintro C₁ ⟨lam₁, _, x₁, hx₁, rfl⟩ C₂ ⟨lam₂, _, x₂, hx₂, rfl⟩
    by_cases hdisj : Disjoint (connectedComponentIn (upperLevelSet f lam₁) x₁)
        (connectedComponentIn (upperLevelSet f lam₂) x₂)
    · exact Or.inl hdisj
    · right
      rw [Set.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨z, hz₁, hz₂⟩
      rcases le_total lam₁ lam₂ with hle | hle
      · right
        calc
          connectedComponentIn (upperLevelSet f lam₂) x₂
              = connectedComponentIn (upperLevelSet f lam₂) z := connectedComponentIn_eq hz₂
          _ ⊆ connectedComponentIn (upperLevelSet f lam₁) z :=
              connectedComponentIn_mono z (upperLevelSet_anti hle)
          _ = connectedComponentIn (upperLevelSet f lam₁) x₁ := (connectedComponentIn_eq hz₁).symm
      · left
        calc
          connectedComponentIn (upperLevelSet f lam₁) x₁
              = connectedComponentIn (upperLevelSet f lam₁) z := connectedComponentIn_eq hz₁
          _ ⊆ connectedComponentIn (upperLevelSet f lam₂) z :=
              connectedComponentIn_mono z (upperLevelSet_anti hle)
          _ = connectedComponentIn (upperLevelSet f lam₂) x₂ := (connectedComponentIn_eq hz₂).symm

end ClusterTree

/-! ### Dendrograms, Merge Height, and Merge Distortion -/

section Height

variable {α : Type*}

/-- The canonical Hartigan height function $h_f(C) = \inf_{x \in C} f(x)$. -/
noncomputable def hartiganHeight (f : α → ℝ) (C : Set α) : ℝ :=
  sInf (f '' C)

lemma hartiganHeight_def (f : α → ℝ) (C : Set α) :
    hartiganHeight f C = sInf (f '' C) := by rfl

/-- For a non-negative function $f$, `hartiganHeight f C` is non-negative for every set $C$. -/
lemma hartiganHeight_nonneg {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (C : Set α) :
    0 ≤ hartiganHeight f C := by
  by_cases hC : C.Nonempty
  · exact le_csInf (hC.image f) (by rintro _ ⟨x, _, rfl⟩; exact hf x)
  · rw [Set.not_nonempty_iff_eq_empty] at hC
    simp [hartiganHeight_def, hC]

/-- On nonempty subsets, `hartiganHeight f` is antitone when $f \ge 0$. -/
lemma hartiganHeight_anti {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) {C₁ C₂ : Set α}
    (h₁ : C₁.Nonempty) (hsub : C₁ ⊆ C₂) :
    hartiganHeight f C₂ ≤ hartiganHeight f C₁ := by
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact hf x
  · exact h₁.image f
  · exact Set.image_mono hsub

/-- Every cluster $C \in \mathcal{H}_f$ at threshold $\lambda$ satisfies $h_f(C) \ge \lambda$. -/
lemma le_hartiganHeight_of_subset_upperLevelSet {f : α → ℝ} {lam : ℝ} {C : Set α}
    (hC : C.Nonempty) (hsub : C ⊆ upperLevelSet f lam) :
    lam ≤ hartiganHeight f C := by
  apply le_csInf (hC.image f)
  rintro _ ⟨x, hx, rfl⟩
  exact hsub hx

/-- Supremum norm $\|f - g\|_\infty = \sup_{x \in \alpha} |f(x) - g(x)|$. -/
noncomputable def supNormDiff (f g : α → ℝ) : ℝ :=
  sSup (Set.range fun x : α => |f x - g x|)

lemma supNormDiff_def (f g : α → ℝ) :
    supNormDiff f g = sSup (Set.range fun x : α => |f x - g x|) := by rfl

/-- Non-negativity of `supNormDiff f g` when $f - g$ is bounded. -/
lemma supNormDiff_nonneg {f g : α → ℝ} (hbdd : BddAbove (Set.range fun x => |f x - g x|)) :
    0 ≤ supNormDiff f g := by
  by_cases hα : Nonempty α
  · rcases hα with ⟨x₀⟩
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨x₀, rfl⟩)
  · rw [not_nonempty_iff] at hα
    simp [supNormDiff_def, Set.range_eq_empty]

/-- Pointwise bound $|f(x) - g(x)| \le \|f - g\|_\infty$ when $f - g$ is bounded. -/
lemma abs_sub_le_supNormDiff {f g : α → ℝ} (hbdd : BddAbove (Set.range fun x => |f x - g x|))
    (x : α) : |f x - g x| ≤ supNormDiff f g :=
  le_csSup hbdd ⟨x, rfl⟩

end Height

section Dendrogram

variable {α : Type*} [TopologicalSpace α]

/-- A dendrogram $(\mathcal{C}, h)$ on $\mathcal{X} \subseteq \alpha$: a cluster tree $\mathcal{C}$
equipped with an antitone height function $h : \mathrm{Set}\,\alpha \to \mathbb{R}$ satisfying
$h(C') \ge h(C)$ whenever $C' \subseteq C$ in $\mathcal{C}$. -/
@[ext]
structure Dendrogram (X : Set α) where
  /-- The underlying collection of clusters. -/
  clusters : Set (Set α)
  /-- The height function assigning a real height to each cluster. -/
  height : Set α → ℝ
  /-- Proof that `clusters` is a hierarchical clustering of `X`. -/
  isClusterTree : IsClusterTree X clusters
  /-- Antitonicity: smaller clusters have greater or equal height. -/
  antitoneOn :
    ∀ ⦃C₁⦄, C₁ ∈ clusters → ∀ ⦃C₂⦄, C₂ ∈ clusters → C₁ ⊆ C₂ → height C₂ ≤ height C₁

/-- The canonical Hartigan dendrogram $(\mathcal{H}_f, h_f)$ for a non-negative function $f$. -/
noncomputable def hartiganDendrogram (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    Dendrogram (tsupport f) where
  clusters := hartiganTree f
  height := hartiganHeight f
  isClusterTree := isClusterTree_hartiganTree f
  antitoneOn := fun _ h₁ _ _ hsub =>
    hartiganHeight_anti hf ((isClusterTree_hartiganTree f).isConnected h₁).nonempty hsub

@[simp]
lemma hartiganDendrogram_clusters (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (hartiganDendrogram f hf).clusters = hartiganTree f := by rfl

@[simp]
lemma hartiganDendrogram_height (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (hartiganDendrogram f hf).height = hartiganHeight f := by rfl

/-- The merge height
$m_{(\mathcal{C}, h)}(x, y) = \sup \{h(C) \mid C \in \mathcal{C},\ x, y \in C\}$
of two points $x, y$ in a dendrogram. -/
noncomputable def mergeHeight {X : Set α} (D : Dendrogram X) (x y : α) : ℝ :=
  sSup {r : ℝ | ∃ C ∈ D.clusters, x ∈ C ∧ y ∈ C ∧ r = D.height C}

lemma mergeHeight_def {X : Set α} (D : Dendrogram X) (x y : α) :
    mergeHeight D x y = sSup {r : ℝ | ∃ C ∈ D.clusters, x ∈ C ∧ y ∈ C ∧ r = D.height C} := by rfl

/-- Merge height is symmetric in $x$ and $y$. -/
lemma mergeHeight_symm {X : Set α} (D : Dendrogram X) (x y : α) :
    mergeHeight D x y = mergeHeight D y x := by
  simp only [mergeHeight_def]
  congr 1 with r
  constructor <;> rintro ⟨C, hC, hx, hy, rfl⟩ <;> exact ⟨C, hC, hy, hx, rfl⟩

/-- If $C \in \mathcal{C}$ contains both $x$ and $y$ and the height set is bounded above, then
$h(C) \le m_{(\mathcal{C}, h)}(x, y)$. -/
lemma le_mergeHeight {X : Set α} (D : Dendrogram X) {x y : α} {C : Set α}
    (hbdd : BddAbove {r : ℝ | ∃ C' ∈ D.clusters, x ∈ C' ∧ y ∈ C' ∧ r = D.height C'})
    (hC : C ∈ D.clusters) (hx : x ∈ C) (hy : y ∈ C) :
    D.height C ≤ mergeHeight D x y :=
  le_csSup hbdd ⟨C, hC, hx, hy, rfl⟩

/-- For a non-negative function $f$, the merge heights in `hartiganDendrogram f hf` are non-negative
and bounded above by $f(x)$ (and $f(y)$). -/
lemma hartigan_height_set_bddAbove {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (x y : α) :
    BddAbove {r : ℝ | ∃ C ∈ (hartiganDendrogram f hf).clusters,
      x ∈ C ∧ y ∈ C ∧ r = (hartiganDendrogram f hf).height C} := by
  refine ⟨f x, ?_⟩
  rintro _ ⟨C, _, hx, _, rfl⟩
  exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hf z⟩ (Set.mem_image_of_mem f hx)

/-- Merge height in the Hartigan dendrogram is always non-negative when $f \ge 0$. -/
lemma mergeHeight_hartiganDendrogram_nonneg {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (x y : α) :
    0 ≤ mergeHeight (hartiganDendrogram f hf) x y := by
  set S := {r : ℝ | ∃ C ∈ (hartiganDendrogram f hf).clusters,
    x ∈ C ∧ y ∈ C ∧ r = (hartiganDendrogram f hf).height C}
  by_cases hS : S.Nonempty
  · rcases hS with ⟨r, C, hC, hx, hy, rfl⟩
    exact (hartiganHeight_nonneg hf C).trans
      (le_csSup (hartigan_height_set_bddAbove hf x y) ⟨C, hC, hx, hy, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [mergeHeight_def]
    change 0 ≤ sSup S
    rw [hS, Real.sSup_empty]

/-- Characterization (Eq. (3)): for any non-negative function $f$,
$$m_{(\mathcal{H}_f, h_f)}(x, y) =
\sup_{\substack{C \text{ connected} \\ x, y \in C}} \inf_{z \in C} f(z).$$ -/
theorem mergeHeight_hartigan {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (x y : α) :
    mergeHeight (hartiganDendrogram f hf) x y =
      sSup {r : ℝ | ∃ C : Set α, IsConnected C ∧ x ∈ C ∧ y ∈ C ∧ r = hartiganHeight f C} := by
  set S₁ := {r : ℝ | ∃ C ∈ (hartiganDendrogram f hf).clusters,
    x ∈ C ∧ y ∈ C ∧ r = (hartiganDendrogram f hf).height C}
  set S₂ := {r : ℝ | ∃ C : Set α, IsConnected C ∧ x ∈ C ∧ y ∈ C ∧ r = hartiganHeight f C}
  have hbdd₂ : BddAbove S₂ := by
    refine ⟨f x, ?_⟩
    rintro _ ⟨C, _, hx, _, rfl⟩
    exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hf z⟩ (Set.mem_image_of_mem f hx)
  apply le_antisymm
  · by_cases hS₁ : S₁.Nonempty
    · refine csSup_le hS₁ ?_
      rintro _ ⟨C, hC, hx, hy, rfl⟩
      exact le_csSup hbdd₂ ⟨C, (isClusterTree_hartiganTree f).isConnected hC, hx, hy, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hS₁
      simp only [mergeHeight_def, S₁, hS₁, Real.sSup_empty]
      by_cases hS₂ : S₂.Nonempty
      · rcases hS₂ with ⟨r, C, hconn, hx, hy, rfl⟩
        exact (hartiganHeight_nonneg hf C).trans (le_csSup hbdd₂ ⟨C, hconn, hx, hy, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty] at hS₂
        simp [S₂, hS₂]
  · by_cases hS₂ : S₂.Nonempty
    · refine csSup_le hS₂ ?_
      rintro _ ⟨C, hconn, hx, hy, rfl⟩
      set r := hartiganHeight f C
      have hr : 0 ≤ r := hartiganHeight_nonneg hf C
      rcases eq_or_lt_of_le hr with hr0 | hrpos
      · rw [← hr0]
        exact mergeHeight_hartiganDendrogram_nonneg hf x y
      · have hsub : C ⊆ upperLevelSet f r := by
          intro z hz
          exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hf w⟩ (Set.mem_image_of_mem f hz)
        let C' := connectedComponentIn (upperLevelSet f r) x
        have hC' : C' ∈ (hartiganDendrogram f hf).clusters :=
          connectedComponentIn_mem_hartiganTree hrpos (hsub hx)
        have hCC' : C ⊆ C' := hconn.isPreconnected.subset_connectedComponentIn hx hsub
        have hr_le : r ≤ hartiganHeight f C' :=
          le_hartiganHeight_of_subset_upperLevelSet
            (isConnected_connectedComponentIn_iff.mpr (hsub hx)).nonempty
            (connectedComponentIn_subset (upperLevelSet f r) x)
        exact hr_le.trans (le_mergeHeight (hartiganDendrogram f hf)
          (hartigan_height_set_bddAbove hf x y) hC' (hCC' hx) (hCC' hy))
    · rw [Set.not_nonempty_iff_eq_empty] at hS₂
      simp only [S₂, hS₂, Real.sSup_empty]
      exact mergeHeight_hartiganDendrogram_nonneg hf x y

/-- The merge distortion distance $d_M((\mathcal{C}, h), (\mathcal{C}', h')) =
\sup_{x, y \in \alpha} |m_{(\mathcal{C}, h)}(x, y) - m_{(\mathcal{C}', h')}(x, y)|$. -/
noncomputable def mergeDistortion {X Y : Set α} (D₁ : Dendrogram X) (D₂ : Dendrogram Y) : ℝ :=
  sSup (Set.range fun p : α × α => |mergeHeight D₁ p.1 p.2 - mergeHeight D₂ p.1 p.2|)

lemma mergeDistortion_def {X Y : Set α} (D₁ : Dendrogram X) (D₂ : Dendrogram Y) :
    mergeDistortion D₁ D₂ =
      sSup (Set.range fun p : α × α => |mergeHeight D₁ p.1 p.2 - mergeHeight D₂ p.1 p.2|) := by rfl

/-- Merge distortion is non-negative whenever the pointwise differences are bounded above
(or when $\alpha$ is empty). -/
lemma mergeDistortion_nonneg {X Y : Set α} (D₁ : Dendrogram X) (D₂ : Dendrogram Y)
    (hbdd : BddAbove (Set.range fun p : α × α =>
      |mergeHeight D₁ p.1 p.2 - mergeHeight D₂ p.1 p.2|)) :
    0 ≤ mergeDistortion D₁ D₂ := by
  by_cases hα : Nonempty α
  · rcases hα with ⟨x₀⟩
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨(x₀, x₀), rfl⟩)
  · rw [not_nonempty_iff] at hα
    simp [mergeDistortion_def, Set.range_eq_empty]

/-- Merge distortion of a dendrogram with itself is zero. -/
@[simp]
lemma mergeDistortion_self {X : Set α} (D : Dendrogram X) :
    mergeDistortion D D = 0 := by
  by_cases hα : Nonempty α
  · rcases hα with ⟨x₀⟩
    apply le_antisymm
    · refine csSup_le ⟨0, ⟨(x₀, x₀), by simp⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      simp
    · exact (abs_nonneg _).trans (le_csSup ⟨0, by rintro _ ⟨p, rfl⟩; simp⟩ ⟨(x₀, x₀), rfl⟩)
  · rw [not_nonempty_iff] at hα
    simp [mergeDistortion_def, Set.range_eq_empty]

/-- Symmetry of the merge distortion pseudometric. -/
lemma mergeDistortion_symm {X Y : Set α} (D₁ : Dendrogram X) (D₂ : Dendrogram Y) :
    mergeDistortion D₁ D₂ = mergeDistortion D₂ D₁ := by
  simp only [mergeDistortion_def, abs_sub_comm]

/-- Triangle inequality for the merge distortion pseudometric. -/
theorem mergeDistortion_triangle {X Y Z : Set α}
    (D₁ : Dendrogram X) (D₂ : Dendrogram Y) (D₃ : Dendrogram Z)
    (hbdd₁₂ : BddAbove (Set.range fun p : α × α =>
      |mergeHeight D₁ p.1 p.2 - mergeHeight D₂ p.1 p.2|))
    (hbdd₂₃ : BddAbove (Set.range fun p : α × α =>
      |mergeHeight D₂ p.1 p.2 - mergeHeight D₃ p.1 p.2|)) :
    mergeDistortion D₁ D₃ ≤ mergeDistortion D₁ D₂ + mergeDistortion D₂ D₃ := by
  by_cases hα : Nonempty α
  · rcases hα with ⟨x₀⟩
    refine csSup_le ⟨|mergeHeight D₁ x₀ x₀ - mergeHeight D₃ x₀ x₀|, ⟨(x₀, x₀), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    calc
      |mergeHeight D₁ p.1 p.2 - mergeHeight D₃ p.1 p.2|
          ≤ |mergeHeight D₁ p.1 p.2 - mergeHeight D₂ p.1 p.2| +
              |mergeHeight D₂ p.1 p.2 - mergeHeight D₃ p.1 p.2| :=
            abs_sub_le _ _ _
      _ ≤ mergeDistortion D₁ D₂ + mergeDistortion D₂ D₃ :=
            add_le_add (le_csSup hbdd₁₂ ⟨p, rfl⟩) (le_csSup hbdd₂₃ ⟨p, rfl⟩)
  · rw [not_nonempty_iff] at hα
    simp [mergeDistortion_def, Set.range_eq_empty]

/-- Stability of Hartigan merge heights under uniform perturbations (Lemma 1):
for non-negative $f, g$ with bounded difference,
$|m_f(x, y) - m_g(x, y)| \le \|f - g\|_\infty$. -/
lemma abs_mergeHeight_hartigan_sub_le {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hbdd : BddAbove (Set.range fun x => |f x - g x|)) (x y : α) :
    |mergeHeight (hartiganDendrogram f hf) x y - mergeHeight (hartiganDendrogram g hg) x y| ≤
      supNormDiff f g := by
  have hstep : ∀ {u v : α → ℝ} (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z),
      BddAbove (Set.range fun z => |u z - v z|) →
      mergeHeight (hartiganDendrogram u hu) x y ≤
        mergeHeight (hartiganDendrogram v hv) x y + supNormDiff u v := by
    intro u v hu hv hbdd'
    set s := mergeHeight (hartiganDendrogram u hu) x y
    set t := mergeHeight (hartiganDendrogram v hv) x y
    set η := supNormDiff u v
    have hη : 0 ≤ η := supNormDiff_nonneg hbdd'
    have ht : 0 ≤ t := mergeHeight_hartiganDendrogram_nonneg hv x y
    have hs : 0 ≤ s := mergeHeight_hartiganDendrogram_nonneg hu x y
    rcases eq_or_lt_of_le hs with hs0 | hspos
    · rw [← hs0]; linarith
    · refine le_of_forall_pos_le_add fun eps heps => ?_
      set eps' := min eps (s / 2)
      have heps' : 0 < eps' := lt_min heps (half_pos hspos)
      set S₂ := {r : ℝ | ∃ C : Set α, IsConnected C ∧ x ∈ C ∧ y ∈ C ∧ r = hartiganHeight u C}
      have hs_eq : s = sSup S₂ := mergeHeight_hartigan hu x y
      have hs_lt : s - eps' < sSup S₂ := hs_eq ▸ sub_lt_self s heps'
      have hS₂ : S₂.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have hs_zero : s = 0 := by simp [hs_eq, hne]
        linarith
      rcases exists_lt_of_lt_csSup hS₂ hs_lt with ⟨r, ⟨C, hconn, hx, hy, rfl⟩, hr⟩
      have hv_ge : s - eps' - η ≤ hartiganHeight v C := by
        apply le_csInf (hconn.nonempty.image v)
        rintro _ ⟨z, hz, rfl⟩
        have hb : BddBelow (u '' C) := ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hu w⟩
        have huz : s - eps' ≤ u z :=
          hr.le.trans (csInf_le hb (Set.mem_image_of_mem u hz))
        have huv : u z - v z ≤ η := (le_abs_self _).trans (abs_sub_le_supNormDiff hbdd' z)
        linarith
      have hrv_mem : hartiganHeight v C ∈
          {r : ℝ | ∃ C' : Set α, IsConnected C' ∧ x ∈ C' ∧ y ∈ C' ∧ r = hartiganHeight v C'} :=
        ⟨C, hconn, hx, hy, rfl⟩
      have hbddv : BddAbove
          {r : ℝ | ∃ C' : Set α, IsConnected C' ∧ x ∈ C' ∧ y ∈ C' ∧ r = hartiganHeight v C'} := by
        refine ⟨v x, ?_⟩
        rintro _ ⟨C', _, hx', _, rfl⟩
        exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hv w⟩ (Set.mem_image_of_mem v hx')
      have hle_t : s - eps' - η ≤ t := by
        change s - eps' - η ≤ mergeHeight (hartiganDendrogram v hv) x y
        rw [mergeHeight_hartigan hv x y]
        exact hv_ge.trans (le_csSup hbddv hrv_mem)
      have heps'_le : eps' ≤ eps := min_le_left _ _
      linarith
  have h₁ := hstep hf hg hbdd
  have hbdd_symm : BddAbove (Set.range fun x => |g x - f x|) := by
    simpa only [abs_sub_comm] using hbdd
  have h₂ := hstep hg hf hbdd_symm
  have hη_symm : supNormDiff g f = supNormDiff f g := by
    simp only [supNormDiff_def, abs_sub_comm]
  rw [hη_symm] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Lemma 1: for any two non-negative functions $f, g$ with bounded difference,
$$d_M((\mathcal{H}_f, h_f), (\mathcal{H}_g, h_g)) \le \|f - g\|_\infty.$$ -/
theorem mergeDistortion_hartigan_le {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hbdd : BddAbove (Set.range fun x => |f x - g x|)) :
    mergeDistortion (hartiganDendrogram f hf) (hartiganDendrogram g hg) ≤ supNormDiff f g := by
  by_cases hα : Nonempty α
  · rcases hα with ⟨x₀⟩
    refine csSup_le ⟨|mergeHeight (hartiganDendrogram f hf) x₀ x₀ -
      mergeHeight (hartiganDendrogram g hg) x₀ x₀|, ⟨(x₀, x₀), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact abs_mergeHeight_hartigan_sub_le hf hg hbdd p.1 p.2
  · rw [not_nonempty_iff] at hα
    simp [mergeDistortion_def, supNormDiff_def, Set.range_eq_empty]

end Dendrogram

/-! ### Neighboring Regions and Internally Connected Property -/

section Neighbors

variable {α : Type*} [TopologicalSpace α]

/-- Two sets $A, B \subseteq \alpha$ are neighbors ($A \sim B$, Definition 6) if
$\mathrm{int}(\overline{A} \cup \overline{B})$ is connected. -/
def AreNeighbors (A B : Set α) : Prop :=
  IsConnected (interior (closure A ∪ closure B))

lemma areNeighbors_def (A B : Set α) :
    AreNeighbors A B = IsConnected (interior (closure A ∪ closure B)) := by rfl

@[simp, grind =]
lemma areNeighbors_iff {A B : Set α} :
    AreNeighbors A B ↔ IsConnected (interior (closure A ∪ closure B)) := Iff.rfl

/-- Symmetry of the neighboring relation $A \sim B$. -/
lemma AreNeighbors.symm {A B : Set α} (h : AreNeighbors A B) : AreNeighbors B A := by
  simpa only [AreNeighbors, Set.union_comm] using h

/-- Symmetry equivalence for `AreNeighbors`. -/
lemma areNeighbors_comm (A B : Set α) : AreNeighbors A B ↔ AreNeighbors B A :=
  ⟨AreNeighbors.symm, AreNeighbors.symm⟩

/-- Every regular set ($A \subseteq \overline{\mathrm{int}(A)}$) with connected interior is a
neighbor of itself. -/
lemma areNeighbors_self_of_isConnected_interior {A : Set α} (hA : IsConnected (interior A))
    (hreg : A ⊆ closure (interior A)) : AreNeighbors A A := by
  rw [areNeighbors_def, Set.union_self]
  refine ⟨hA.nonempty.mono (interior_mono subset_closure), ?_⟩
  exact hA.isPreconnected.subset_closure
    (interior_mono subset_closure)
    (interior_subset.trans (closure_minimal hreg isClosed_closure))

/-- If $A$ and $B$ have nonempty interiors and $A \sim B$, then $\overline{A} \cap \overline{B}$ is
nonempty. -/
lemma nonempty_closure_inter_of_areNeighbors {A B : Set α}
    (hA : (interior A).Nonempty) (hB : (interior B).Nonempty) (hab : AreNeighbors A B) :
    (closure A ∩ closure B).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hdisj : Disjoint (closure A) (closure B) := Set.disjoint_iff_inter_eq_empty.mpr hempty
  have hint_eq :
      interior (closure A ∪ closure B) = interior (closure A) ∪ interior (closure B) := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [mem_interior] at hx
      rcases hx with ⟨U, hUsub, hUopen, hxU⟩
      rcases hUsub hxU with hxA | hxB
      · left
        rw [mem_interior]
        refine ⟨U \ closure B, ?_, hUopen.sdiff isClosed_closure, ⟨hxU, ?_⟩⟩
        · intro y hy
          exact (hUsub hy.1).resolve_right hy.2
        · intro hxB
          exact Set.disjoint_left.mp hdisj hxA hxB
      · right
        rw [mem_interior]
        refine ⟨U \ closure A, ?_, hUopen.sdiff isClosed_closure, ⟨hxU, ?_⟩⟩
        · intro y hy
          exact (hUsub hy.1).resolve_left hy.2
        · intro hxA
          exact Set.disjoint_right.mp hdisj hxB hxA
    · exact Set.union_subset (interior_mono Set.subset_union_left)
        (interior_mono Set.subset_union_right)
  have hpre := hab.isPreconnected
  rw [hint_eq] at hpre
  have hne₁ : ((interior (closure A) ∪ interior (closure B)) ∩ interior (closure A)).Nonempty := by
    rcases hA.mono (interior_mono subset_closure) with ⟨x, hx⟩
    exact ⟨x, Or.inl hx, hx⟩
  have hne₂ : ((interior (closure A) ∪ interior (closure B)) ∩ interior (closure B)).Nonempty := by
    rcases hB.mono (interior_mono subset_closure) with ⟨x, hx⟩
    exact ⟨x, Or.inr hx, hx⟩
  rcases hpre (interior (closure A)) (interior (closure B))
      isOpen_interior isOpen_interior (fun _ hx => hx) hne₁ hne₂ with ⟨x, _, hxA, hxB⟩
  exact Set.disjoint_left.mp hdisj (interior_subset hxA) (interior_subset hxB)

/-- The neighborhood $\mathcal{N}_{\mathcal{A}}(A) = \bigcup \{B \in \mathcal{A} \mid A \sim B\}$
of a set $A$ relative to a collection $\mathcal{A}$ (Definition 6). -/
def regionNeighborhood (𝒜 : Set (Set α)) (A : Set α) : Set α :=
  ⋃₀ {B ∈ 𝒜 | AreNeighbors A B}

lemma regionNeighborhood_def (𝒜 : Set (Set α)) (A : Set α) :
    regionNeighborhood 𝒜 A = ⋃₀ {B ∈ 𝒜 | AreNeighbors A B} := by rfl

@[simp, grind =]
lemma mem_regionNeighborhood {𝒜 : Set (Set α)} {A : Set α} {x : α} :
    x ∈ regionNeighborhood 𝒜 A ↔ ∃ B ∈ 𝒜, AreNeighbors A B ∧ x ∈ B := by
  simp [regionNeighborhood_def, and_assoc]

/-- A collection $\mathcal{A}$ has the internally connected property (Definition 7)
if whenever $\overline{A} \cup \overline{B}$ is connected for $A, B \in \mathcal{A}$,
$\mathrm{int}(\overline{A} \cup \overline{B})$ is also connected. -/
def HasInternallyConnectedProperty (𝒜 : Set (Set α)) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, IsConnected (closure A ∪ closure B) → AreNeighbors A B

lemma hasInternallyConnectedProperty_def (𝒜 : Set (Set α)) :
    HasInternallyConnectedProperty 𝒜 =
      (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, IsConnected (closure A ∪ closure B) → AreNeighbors A B) := by rfl

lemma hasInternallyConnectedProperty_iff {𝒜 : Set (Set α)} :
    HasInternallyConnectedProperty 𝒜 ↔
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, IsConnected (closure A ∪ closure B) → AreNeighbors A B := Iff.rfl

/-- Any subcollection of a collection with the internally connected property inherits it. -/
lemma HasInternallyConnectedProperty.mono {𝒜 ℬ : Set (Set α)}
    (hℬ : HasInternallyConnectedProperty ℬ) (hsub : 𝒜 ⊆ ℬ) :
    HasInternallyConnectedProperty 𝒜 :=
  fun A hA B hB hconn => hℬ A (hsub hA) B (hsub hB) hconn

end Neighbors

end Papers.arxiv_2407_03574
