module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Szegedy, "A higher-order
   generalization of group theory", arXiv:2407.07815, https://arxiv.org/abs/2407.07815v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07815.CubeMorphisms

import Mathlib.Tactic.FinCases

/-!
# Simplicial Gluing, the Three-Cube Construction, and Cube Composition

This module formalizes Sections 11 and 12 of Balázs Szegedy,
*A higher-order generalization of group theory* (`arXiv:2407.07815v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2407_07815.IsSimplicialCubeSet`, `IsMaximalInCubeSet`, `IsCubePreserving`,
  `IsGroupspace.exists_mem_cubes_extend_of_isCubePreserving`: downward-closed (simplicial) subsets
  of $\{0,1\}^n$, maximal vertices, cube-preserving partial maps into a cube structure, the
  maximal-element criterion, and the simplicial gluing extension lemma in groupspaces.
* `Papers.arxiv_2407_07815.threeCubeSet`, `threeCubeMaxSet`, `threeCubeFold`, `threeCubeFlat`,
  `threeCubeDiag`, `IsGroupspace.isCubePreserving_comp_threeCubeFold`,
  `IsGroupspace.isCubePreserving_comp_threeCubeFlat`,
  `IsGroupspace.comp_threeCubeDiag_mem_cubes_of_isCubePreserving`: the three-cube simplicial set
  $T_n \subseteq \{0,1\}^{2n}$, its maximal locus $T'_n$, the folding and flattening maps
  $\mathrm{fold}_n, \mathrm{flat}_n : T_n \to \{0,1\}^n$, the diagonal cube morphism
  $\alpha_n : \{0,1\}^n \to \{0,1\}^{2n}$, and the three-cube completion lemma.
* `Papers.arxiv_2407_07815.AreComposable`, `cubeCompose`, `IsGroupspace.cubeCompose_mem_cubes`,
  `cubeCompose_assoc`: $i$-composability and $i$-composition $c_1 \boxplus_i c_2$ of cubes along
  matching opposite faces, closure of $C^n(X)$ under $i$-composition, and associativity.
* `Papers.arxiv_2407_07815.FaceEquiv`, `FaceEquivSub`, `IsGroupspace.equivalence_faceEquivSub`,
  `faceEquivSetoid`, `FaceQuotient`, `IsGroupspace.faceEquiv_cubeCompose`, `AreClassComposable`,
  `classCompose`, `classCompose_mk_eq`: the $i$-th face equivalence relation $\thickapprox_i$ on
  $C^n(X)$, its quotient $C^n(X) / \thickapprox_i$, compatibility of cube composition with
  $\thickapprox_i$, and induced class composition $A \boxplus_j B$.

## Source correspondence

* Section 11, Definition 11.1 and remarks (lines 723–726): `IsSimplicialCubeSet`,
  `isSimplicialCubeSet_iff_le`, `isSimplicialCubeSet_iff_range_simplicialEmbed`,
  `IsMaximalInCubeSet`, `IsSimplicialCubeSet.diff_singleton_of_maximal`.
* Section 11, Definition 11.2 and remark (lines 728–731): `IsCubePreserving`,
  `IsGroupspace.isCubePreserving_iff_forall_isMaximalInCubeSet`.
* Section 11, Lemma 11.3 (`\label{simpglue}`, lines 733–739):
  `IsGroupspace.exists_mem_cubes_extend_of_isCubePreserving`.
* Section 11, three-cube definitions and Lemma 11.4 (`\label{foldlem}`, lines 741–752):
  `threeCubeSet`, `isSimplicialCubeSet_threeCubeSet`, `threeCubeMaxSet`,
  `mem_threeCubeMaxSet_iff_isMaximalInCubeSet`, `threeCubeFold`, `threeCubeFlat`,
  `IsGroupspace.isCubePreserving_comp_threeCubeFold`,
  `IsGroupspace.isCubePreserving_comp_threeCubeFlat`.
* Section 11, $\alpha_n$ and Lemma 11.5 (`\label{threelem}`, lines 755–761): `threeCubeDiag`,
  `isGroupspaceCubeMorphism_threeCubeDiag`, `range_threeCubeDiag`, `injective_threeCubeDiag`,
  `threeCubeFold_threeCubeDiag`, `threeCubeFlat_threeCubeDiag`,
  `IsGroupspace.comp_threeCubeDiag_mem_cubes_of_isCubePreserving`.
* Section 12, Lemma 12.1, Definition 12.2, and Equation `\label{comp-assoc}`
  (lines 768–782): `AreComposable`, `areComposable_succ_iff_faceEmbed`, `cubeCompose`,
  `cubeCompose_comp_faceEmbed_zero`, `cubeCompose_comp_faceEmbed_one`,
  `eq_cubeCompose_iff_comp_faceEmbed`, `IsGroupspace.cubeCompose_mem_cubes`,
  `AreComposable.cubeCompose_left`, `AreComposable.cubeCompose_right`, `cubeCompose_assoc`.
* Section 12, Definition 12.3 and Lemma 12.4 (lines 784–794): `FaceEquiv`, `FaceEquivSub`,
  `IsGroupspace.equivalence_faceEquivSub`, `faceEquivSetoid`, `FaceQuotient`.
* Section 12, Lemma 12.5 and Definition 12.6 (lines 798–805):
  `IsGroupspace.faceEquiv_cubeCompose`, `AreClassComposable`, `classCompose`,
  `classCompose_mk_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2407_07815

/-! ### Support projections and order characterizations on hypercubes -/

private lemma finTwo_le_one (x : Fin 2) : x ≤ 1 := by fin_cases x <;> decide

private lemma succAbove_ne_self {n : ℕ} (p : Fin (n + 1)) (k : Fin n) : p.succAbove k ≠ p :=
  Fin.succAbove_ne p k

private lemma removeNth_faceEmbed {m : ℕ} (p : Fin (m + 1)) (b : Fin 2) (x : Cube m) :
    p.removeNth (faceEmbed p b x) = x :=
  funext fun k ↦ faceEmbed_apply_succAbove p b x k

/-- Height of a face embedding: $h(e^{n+1}_{i,j}(v)) = j + h(v)$. -/
@[simp, grind =]
theorem cubeHeight_faceEmbed {n : ℕ} (i : Fin (n + 1)) (j : Fin 2) (v : Cube n) :
    cubeHeight (faceEmbed i j v) = (j : ℕ) + cubeHeight v :=
  cubeHeight_insertNth i j v

/-- Support inclusion $\mathrm{sp}(w) \subseteq \mathrm{sp}(v)$ is equivalent to coordinatewise
dominance $w_i \le v_i$ for all $i$. -/
theorem cubeSupport_subset_iff_le {n : ℕ} {w v : Cube n} :
    cubeSupport w ⊆ cubeSupport v ↔ ∀ i : Fin n, w i ≤ v i := by
  refine ⟨fun hsub i ↦ ?_, fun hle i hi ↦ ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨w i, rfl⟩ with hw | hw
    · rw [hw]; exact Fin.zero_le _
    · rw [hw, mem_cubeSupport.mp (hsub (mem_cubeSupport.mpr hw))]
  · have h1 : (1 : Fin 2) ≤ v i := (mem_cubeSupport.mp hi) ▸ hle i
    rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with hv | hv
    · rw [hv] at h1; exact absurd h1 (by decide)
    · exact mem_cubeSupport.mpr hv

/-- Projection $p_{\mathrm{sp}(v)} : \{0,1\}^n \to \{0,1\}^{h(v)}$ restricting a vertex of
$\{0,1\}^n$ to the ordered support of $v$. -/
def supportProj {n : ℕ} (v : Cube n) (x : Cube n) : Cube (cubeHeight v) :=
  fun j ↦ x ((cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm j)
theorem supportProj_def {n : ℕ} (v : Cube n) (x : Cube n) :
    supportProj v x =
      fun j ↦ x ((cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm j) := rfl
@[simp, grind =] theorem supportProj_apply {n : ℕ} (v x : Cube n) (j : Fin (cubeHeight v)) :
    supportProj v x j =
      x ((cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm j) := rfl

/-- Every support projection $p_{\mathrm{sp}(v)}$ is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_supportProj {n : ℕ} (v : Cube n) :
    IsGroupspaceCubeMorphism (supportProj v) := by
  let emb := (cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm
  have hproj : ∀ j : Fin (cubeHeight v),
      cubeCoordProj (cubeHeight v) j ∘ supportProj v = cubeCoordProj n (emb j) := fun _ ↦ rfl
  refine ⟨fun j ↦ Or.inr ⟨emb j, Or.inl (hproj j)⟩, fun j₁ j₂ hlt ↦ ?_⟩
  rw [cubeMorphismDep_of_eq_proj (hproj j₁), cubeMorphismDep_of_eq_proj (hproj j₂)]
  have hlt' : emb j₁ < emb j₂ := emb.strictMono hlt
  exact Or.inr (by omega)

@[simp, grind =] theorem supportProj_simplicialEmbed {n : ℕ} (v : Cube n)
    (w : Cube (cubeHeight v)) : supportProj v (simplicialEmbed v w) = w :=
  funext fun j ↦ simplicialEmbed_apply_orderEmbOfFin v w j

/-- If $\mathrm{sp}(x) \subseteq \mathrm{sp}(v)$, then `simplicialEmbed v (supportProj v x) = x`. -/
theorem simplicialEmbed_supportProj_of_subset {n : ℕ} {v x : Cube n}
    (hsub : cubeSupport x ⊆ cubeSupport v) :
    simplicialEmbed v (supportProj v x) = x := by
  let iso := (cubeSupport v).orderIsoOfFin (cubeHeight_eq_card_cubeSupport v).symm
  funext i
  by_cases hi : i ∈ cubeSupport v
  · simp only [simplicialEmbed_def, hi, ↓reduceDIte, supportProj_apply]
    have heq : (cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm
        (iso.symm ⟨i, hi⟩) = i := by change (iso (iso.symm ⟨i, hi⟩) : Fin n) = i; simp
    rw [heq]
  · rw [simplicialEmbed_apply_of_notMem _ hi]
    exact (notMem_cubeSupport.mp fun hx ↦ hi (hsub hx)).symm

/-- A vertex $x \in \{0,1\}^n$ belongs to the image of $s_v$ if and only if
$\mathrm{sp}(x) \subseteq \mathrm{sp}(v)$. -/
theorem mem_range_simplicialEmbed_iff {n : ℕ} {v x : Cube n} :
    x ∈ Set.range (simplicialEmbed v) ↔ cubeSupport x ⊆ cubeSupport v :=
  ⟨fun ⟨w, hw⟩ ↦ hw ▸ cubeSupport_simplicialEmbed_subset v w,
    fun hsub ↦ ⟨supportProj v x, simplicialEmbed_supportProj_of_subset hsub⟩⟩

/-- Coordinatewise monotonicity of `simplicialEmbed v`. -/
theorem simplicialEmbed_mono {n : ℕ} (v : Cube n) {w₁ w₂ : Cube (cubeHeight v)}
    (hle : ∀ j, w₁ j ≤ w₂ j) (i : Fin n) :
    simplicialEmbed v w₁ i ≤ simplicialEmbed v w₂ i := by
  by_cases hi : i ∈ cubeSupport v
  · simp only [simplicialEmbed_def, hi, ↓reduceDIte]; exact hle _
  · simp [hi]

/-- Reindexing a cube along an equality of dimensions is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_comp_cast {n m : ℕ} (h : m = n) :
    IsGroupspaceCubeMorphism (fun z : Cube n ↦ z ∘ Fin.cast h) := by
  subst h; exact isGroupspaceCubeMorphism_id m

/-- Deleting the $i$-th coordinate of a $(n+1)$-cube vertex is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_removeNth {n : ℕ} (i : Fin (n + 1)) :
    IsGroupspaceCubeMorphism (Fin.removeNth i : Cube (n + 1) → Cube n) := by
  have hproj : ∀ k : Fin n,
      cubeCoordProj n k ∘ (Fin.removeNth i : Cube (n + 1) → Cube n) =
        cubeCoordProj (n + 1) (i.succAbove k) := fun _ ↦ rfl
  refine ⟨fun k ↦ Or.inr ⟨i.succAbove k, Or.inl (hproj k)⟩, fun k₁ k₂ hk ↦ ?_⟩
  rw [cubeMorphismDep_of_eq_proj (hproj k₁), cubeMorphismDep_of_eq_proj (hproj k₂)]
  have hlt : i.succAbove k₁ < i.succAbove k₂ := (Fin.strictMono_succAbove i) hk
  exact Or.inr (by omega)

/-! ### Section 11: Simplicial sets and simplicial gluing -/

/-- A subset $S \subseteq \{0,1\}^n$ is simplicial if for every $v \in S$ and every subset
$A \subseteq \mathrm{sp}(v)$, the indicator vector $1_A$ belongs to $S$. -/
def IsSimplicialCubeSet {n : ℕ} (S : Set (Cube n)) : Prop :=
  ∀ ⦃v : Cube n⦄, v ∈ S → ∀ A ⊆ cubeSupport v, (fun i ↦ if i ∈ A then (1 : Fin 2) else 0) ∈ S
theorem isSimplicialCubeSet_def {n : ℕ} (S : Set (Cube n)) :
    IsSimplicialCubeSet S ↔
      ∀ ⦃v : Cube n⦄, v ∈ S → ∀ A ⊆ cubeSupport v,
        (fun i ↦ if i ∈ A then (1 : Fin 2) else 0) ∈ S := Iff.rfl

private lemma indicator_cubeSupport_eq {n : ℕ} (w : Cube n) :
    (fun i : Fin n ↦ if i ∈ cubeSupport w then (1 : Fin 2) else 0) = w :=
  funext fun i ↦ by rcases Fin.exists_fin_two.mp ⟨w i, rfl⟩ with hw | hw <;> simp [hw]

/-- Order-theoretic characterization: $S \subseteq \{0,1\}^n$ is simplicial if and only if it is
downward-closed under coordinatewise order. -/
theorem isSimplicialCubeSet_iff_le {n : ℕ} {S : Set (Cube n)} :
    IsSimplicialCubeSet S ↔ ∀ ⦃v w : Cube n⦄, v ∈ S → (∀ i, w i ≤ v i) → w ∈ S := by
  refine ⟨fun hS v w hv hle ↦ ?_, fun hle v hv A hA ↦ hle hv fun i ↦ ?_⟩
  · rw [← indicator_cubeSupport_eq w]
    exact hS hv (cubeSupport w) (cubeSupport_subset_iff_le.mpr hle)
  · by_cases hi : i ∈ A
    · simp [hi, mem_cubeSupport.mp (hA hi)]
    · simp [hi]

/-- Support characterization: $S \subseteq \{0,1\}^n$ is simplicial if and only if
$v \in S$ and $\mathrm{sp}(w) \subseteq \mathrm{sp}(v)$ imply $w \in S$. -/
theorem isSimplicialCubeSet_iff_cubeSupport_subset {n : ℕ} {S : Set (Cube n)} :
    IsSimplicialCubeSet S ↔
      ∀ ⦃v w : Cube n⦄, v ∈ S → cubeSupport w ⊆ cubeSupport v → w ∈ S := by
  rw [isSimplicialCubeSet_iff_le]
  exact ⟨fun h v w hv hsub ↦ h hv (cubeSupport_subset_iff_le.mp hsub),
    fun h v w hv hle ↦ h hv (cubeSupport_subset_iff_le.mpr hle)⟩

/-- Simplicial-embedding characterization: $S \subseteq \{0,1\}^n$ is simplicial if and only if for
every $v \in S$, the image of $s_v$ is contained in $S$. -/
theorem isSimplicialCubeSet_iff_range_simplicialEmbed {n : ℕ} {S : Set (Cube n)} :
    IsSimplicialCubeSet S ↔ ∀ ⦃v : Cube n⦄, v ∈ S → Set.range (simplicialEmbed v) ⊆ S := by
  rw [isSimplicialCubeSet_iff_cubeSupport_subset]
  exact ⟨fun h v hv _ hx ↦ h hv (mem_range_simplicialEmbed_iff.mp hx),
    fun h v _ hv hsub ↦ h hv (mem_range_simplicialEmbed_iff.mpr hsub)⟩

@[simp] theorem isSimplicialCubeSet_empty (n : ℕ) : IsSimplicialCubeSet (∅ : Set (Cube n)) :=
  fun _ hv _ _ ↦ False.elim hv

@[simp] theorem isSimplicialCubeSet_univ (n : ℕ) : IsSimplicialCubeSet (Set.univ : Set (Cube n)) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Every nonempty simplicial set contains the all-zero vertex $0^n$. -/
theorem IsSimplicialCubeSet.cubeZero_mem {n : ℕ} {S : Set (Cube n)}
    (hS : IsSimplicialCubeSet S) (hne : S.Nonempty) : cubeZero n ∈ S :=
  let ⟨_, hv⟩ := hne; isSimplicialCubeSet_iff_le.mp hS hv fun _ ↦ Fin.zero_le _

/-- A vertex $v \in S$ is maximal in $S \subseteq \{0,1\}^n$ if no $w \in S \setminus \{v\}$
strictly contains $\mathrm{sp}(v)$ in its support. -/
def IsMaximalInCubeSet {n : ℕ} (S : Set (Cube n)) (v : Cube n) : Prop :=
  v ∈ S ∧ ∀ ⦃w : Cube n⦄, w ∈ S → cubeSupport v ⊆ cubeSupport w → w = v
theorem isMaximalInCubeSet_def {n : ℕ} (S : Set (Cube n)) (v : Cube n) :
    IsMaximalInCubeSet S v ↔
      v ∈ S ∧ ∀ ⦃w : Cube n⦄, w ∈ S → cubeSupport v ⊆ cubeSupport w → w = v := Iff.rfl

/-- Removing a maximal element from a simplicial set preserves the simplicial property. -/
theorem IsSimplicialCubeSet.diff_singleton_of_maximal {n : ℕ} {S : Set (Cube n)} {v : Cube n}
    (hS : IsSimplicialCubeSet S) (hv : IsMaximalInCubeSet S v) :
    IsSimplicialCubeSet (S \ {v}) := by
  rw [isSimplicialCubeSet_iff_cubeSupport_subset] at hS ⊢
  intro w u hw hsub
  refine ⟨hS hw.1 hsub, ?_⟩
  rintro (rfl : u = v)
  exact hw.2 (hv.2 hw.1 hsub)

/-- Every vertex $u \in S$ is dominated in support by some maximal element of $S$. -/
theorem exists_isMaximalInCubeSet_cubeSupport_subset {n : ℕ} {S : Set (Cube n)} {u : Cube n}
    (hu : u ∈ S) :
    ∃ v : Cube n, IsMaximalInCubeSet S v ∧ cubeSupport u ⊆ cubeSupport v := by
  classical
  let F : Finset (Cube n) := Finset.univ.filter fun w ↦ w ∈ S ∧ cubeSupport u ⊆ cubeSupport w
  have hF : F.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, Finset.Subset.refl _⟩⟩
  obtain ⟨v, hvF, hvmax⟩ := F.exists_max_image cubeHeight hF
  obtain ⟨_, hvS, huv⟩ := Finset.mem_filter.mp hvF
  refine ⟨v, ⟨hvS, fun w hwS hvw ↦ ?_⟩, huv⟩
  have hwF : w ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS, huv.trans hvw⟩
  have hle : #(cubeSupport w) ≤ #(cubeSupport v) := by
    simpa [cubeHeight_eq_card_cubeSupport] using hvmax w hwF
  exact (cubeSupport_inj.mp (Finset.eq_of_subset_of_card_le hvw hle)).symm

/-- Every nonempty subset $S \subseteq \{0,1\}^n$ possesses a maximal element. -/
theorem exists_isMaximalInCubeSet_of_nonempty {n : ℕ} {S : Set (Cube n)} (hne : S.Nonempty) :
    ∃ v : Cube n, IsMaximalInCubeSet S v :=
  let ⟨_, hu⟩ := hne; let ⟨v, hv, _⟩ := exists_isMaximalInCubeSet_cubeSupport_subset hu; ⟨v, hv⟩

/-- A map $f : S \to X$ on a simplicial set $S \subseteq \{0,1\}^n$ is cube preserving into a cube
structure `C` if $f \circ s_v \in C^{h(v)}(X)$ holds for every $v \in S$. -/
def IsCubePreserving {X : Type*} (C : CubeStructure X) {n : ℕ} {S : Set (Cube n)}
    (hS : IsSimplicialCubeSet S) (f : S → X) : Prop :=
  ∀ (v : Cube n) (hv : v ∈ S),
    (fun w : Cube (cubeHeight v) ↦
      f ⟨simplicialEmbed v w, isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS hv ⟨w, rfl⟩⟩) ∈
      C.cubes (cubeHeight v)
theorem isCubePreserving_def {X : Type*} (C : CubeStructure X) {n : ℕ} {S : Set (Cube n)}
    (hS : IsSimplicialCubeSet S) (f : S → X) :
    IsCubePreserving C hS f ↔
      ∀ (v : Cube n) (hv : v ∈ S),
        (fun w : Cube (cubeHeight v) ↦
          f ⟨simplicialEmbed v w,
            isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS hv ⟨w, rfl⟩⟩) ∈
          C.cubes (cubeHeight v) := Iff.rfl

/-- Restricting a cube $c \in C^n(X)$ in a groupspace to any simplicial set $S \subseteq \{0,1\}^n$
yields a cube-preserving map. -/
theorem IsGroupspace.isCubePreserving_restrict {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {n : ℕ} {S : Set (Cube n)} (hS : IsSimplicialCubeSet S)
    {c : Cube n → X} (hc : c ∈ C.cubes n) :
    IsCubePreserving C hS (fun v : S ↦ c v.1) :=
  fun v _ ↦ hC.presheaf (isGroupspaceCubeMorphism_simplicialEmbed v) hc

/-- Maximal-element criterion: in a groupspace, $f : S \to X$ is cube preserving if and only if
$f \circ s_v \in C^{h(v)}(X)$ holds for every maximal vector $v \in S$. -/
theorem IsGroupspace.isCubePreserving_iff_forall_isMaximalInCubeSet {X : Type*}
    {C : CubeStructure X} (hC : IsGroupspace C) {n : ℕ} {S : Set (Cube n)}
    (hS : IsSimplicialCubeSet S) (f : S → X) :
    IsCubePreserving C hS f ↔
      ∀ (v : Cube n) (hv : IsMaximalInCubeSet S v),
        (fun w : Cube (cubeHeight v) ↦
          f ⟨simplicialEmbed v w,
            isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS hv.1 ⟨w, rfl⟩⟩) ∈
          C.cubes (cubeHeight v) := by
  refine ⟨fun hf v hv ↦ hf v hv.1, fun hmax u hu ↦ ?_⟩
  obtain ⟨v, hvmax, huv⟩ := exists_isMaximalInCubeSet_cubeSupport_subset hu
  let ψ : Cube (cubeHeight u) → Cube (cubeHeight v) := supportProj v ∘ simplicialEmbed u
  have hψ :=
    (isGroupspaceCubeMorphism_supportProj v).comp (isGroupspaceCubeMorphism_simplicialEmbed u)
  have hcomp := hC.presheaf hψ (hmax v hvmax)
  have heq :
      (fun w : Cube (cubeHeight u) ↦
        f ⟨simplicialEmbed u w,
          isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS hu ⟨w, rfl⟩⟩) =
      (fun z : Cube (cubeHeight v) ↦
        f ⟨simplicialEmbed v z,
          isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS hvmax.1 ⟨z, rfl⟩⟩) ∘ ψ :=
    funext fun w ↦ congrArg f <| Subtype.ext
      (simplicialEmbed_supportProj_of_subset
        ((cubeSupport_simplicialEmbed_subset u w).trans huv)).symm
  rwa [heq]

private lemma isCorner_of_comp_faceEmbed {X : Type*} {C : CubeStructure X}
    {m : ℕ} {g : CornerDomain m → X}
    (h : ∀ (d : ℕ) (hm : m = d + 1) (i : Fin (d + 1)),
      (fun z : Cube d ↦
        g ⟨faceEmbed i 0 z ∘ Fin.cast hm, by
          intro h1; have hi := congrFun h1 (Fin.cast hm.symm i); simp at hi⟩) ∈ C.cubes d) :
    IsCorner C m g := by
  cases m with
  | zero => exact trivial
  | succ d => exact fun i ↦ h d rfl i

private lemma extend_cubePreserving_step {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {n : ℕ} {S : Set (Cube n)} (hS : IsSimplicialCubeSet S)
    (f : S → X) (hf : IsCubePreserving C hS f) :
    ∀ (k : ℕ) (F : Finset (Cube n)), #F = k →
      ∀ (hS' : IsSimplicialCubeSet (F : Set (Cube n))) (hSS' : S ⊆ (F : Set (Cube n))),
        ∃ (f' : ↥(F : Set (Cube n)) → X),
          IsCubePreserving C hS' f' ∧ ∀ x : S, f' ⟨x.1, hSS' x.2⟩ = f x := by
  intro k
  induction k with
  | zero =>
    intro F hcard hS' hSS'
    have hF : F = ∅ := Finset.card_eq_zero.mp hcard
    subst hF
    refine ⟨fun x ↦ False.elim (by have h := x.2; simp at h),
      fun v hv ↦ False.elim (by simp at hv), fun x ↦ False.elim ?_⟩
    have hx := hSS' x.2; simp at hx
  | succ k ih =>
    intro F hcard hS' hSS'
    let S' : Set (Cube n) := (F : Set (Cube n))
    by_cases heq : S' = S
    · exact ⟨fun x ↦ f ⟨x.1, heq ▸ x.2⟩, fun v hv ↦ hf v (heq ▸ hv), fun _ ↦ rfl⟩
    · have hdiff : (S' \ S).Nonempty := by
        by_contra hne; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
        exact heq (Set.Subset.antisymm hne hSS')
      obtain ⟨u₀, hu₀S', hu₀nS⟩ := hdiff
      obtain ⟨v, hvmax, hu₀v⟩ := exists_isMaximalInCubeSet_cubeSupport_subset hu₀S'
      have hvnS : v ∉ S := fun hvS ↦
        hu₀nS (isSimplicialCubeSet_iff_cubeSupport_subset.mp hS hvS hu₀v)
      let F'' : Finset (Cube n) := F.erase v
      have hcoe'' : (F'' : Set (Cube n)) = S' \ {v} := Finset.coe_erase v F
      have hS'' : IsSimplicialCubeSet (F'' : Set (Cube n)) :=
        hcoe'' ▸ hS'.diff_singleton_of_maximal hvmax
      have hSS'' : S ⊆ (F'' : Set (Cube n)) := by
        rw [hcoe'']; exact fun x hx ↦ ⟨hSS' hx, fun hxv ↦ hvnS (hxv ▸ hx)⟩
      have hcard'' : #F'' = k := by
        change #(F.erase v) = k; rw [Finset.card_erase_of_mem hvmax.1, hcard]; rfl
      obtain ⟨f'', hf'', hf''_ext⟩ := ih F'' hcard'' hS'' hSS''
      have hsv_mem_S'' :
          ∀ w : CornerDomain (cubeHeight v), simplicialEmbed v w.1 ∈ (F'' : Set (Cube n)) := by
        intro w; rw [hcoe'']
        exact ⟨isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS' hvmax.1 ⟨w.1, rfl⟩,
          fun heqv ↦ w.2 (injective_simplicialEmbed v
            (heqv.trans (simplicialEmbed_cubeOne v).symm))⟩
      let g : CornerDomain (cubeHeight v) → X := fun w ↦ f'' ⟨simplicialEmbed v w.1, hsv_mem_S'' w⟩
      have hg : IsCorner C (cubeHeight v) g := by
        refine isCorner_of_comp_faceEmbed fun d hm i ↦ ?_
        let w_i : Cube (cubeHeight v) := faceEmbed i 0 (cubeOne d) ∘ Fin.cast hm
        have hw_i_ne : w_i ≠ cubeOne (cubeHeight v) := fun h1 ↦ by
          have hi := congrFun h1 (Fin.cast hm.symm i); simp [w_i] at hi
        let u_i : Cube n := simplicialEmbed v w_i
        have hu_i_S'' : u_i ∈ (F'' : Set (Cube n)) := hsv_mem_S'' ⟨w_i, hw_i_ne⟩
        let ψ_i : Cube d → Cube (cubeHeight u_i) :=
          supportProj u_i ∘ simplicialEmbed v ∘ (fun z : Cube d ↦ faceEmbed i 0 z ∘ Fin.cast hm)
        have hψ_i : IsGroupspaceCubeMorphism ψ_i :=
          (isGroupspaceCubeMorphism_supportProj u_i).comp
            ((isGroupspaceCubeMorphism_simplicialEmbed v).comp
              ((isGroupspaceCubeMorphism_comp_cast hm).comp
                (isGroupspaceCubeMorphism_faceEmbed i 0)))
        have hcomp_i := hC.presheaf hψ_i (hf'' u_i hu_i_S'')
        have hface_eq :
            (fun z : Cube d ↦ g ⟨faceEmbed i 0 z ∘ Fin.cast hm, by
                intro h1; have hi := congrFun h1 (Fin.cast hm.symm i); simp at hi⟩) =
            (fun y : Cube (cubeHeight u_i) ↦ f'' ⟨simplicialEmbed u_i y,
                isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS'' hu_i_S'' ⟨y, rfl⟩⟩) ∘
              ψ_i := by
          funext z; simp only [Function.comp_apply, g, ψ_i]; congr 1; apply Subtype.ext
          have hsub_z : cubeSupport (simplicialEmbed v (faceEmbed i 0 z ∘ Fin.cast hm)) ⊆
              cubeSupport u_i := by
            rw [cubeSupport_subset_iff_le]; refine simplicialEmbed_mono v fun j ↦ ?_
            simp only [Function.comp_apply, w_i]
            let j' : Fin (d + 1) := Fin.cast hm j
            change faceEmbed i 0 z j' ≤ faceEmbed i 0 (cubeOne d) j'
            by_cases hj' : j' = i
            · rw [hj']; simp
            · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj'
              rw [← hr, faceEmbed_apply_succAbove, faceEmbed_apply_succAbove, cubeOne_apply]
              exact finTwo_le_one (z r)
          exact (simplicialEmbed_supportProj_of_subset hsub_z).symm
        rwa [hface_eq]
      obtain ⟨q, hq, hq_eq⟩ := hC.completion (cubeHeight v) g hg
      have hmem_erase : ∀ {u : Cube n}, u ∈ S' → u ≠ v → u ∈ (F'' : Set (Cube n)) :=
        fun hu hne ↦ hcoe'' ▸ ⟨hu, hne⟩
      let f' : ↥(F : Set (Cube n)) → X :=
        fun u ↦ if h : u.1 = v then q (cubeOne (cubeHeight v)) else f'' ⟨u.1, hmem_erase u.2 h⟩
      refine ⟨f', ?_, ?_⟩
      · intro u hu
        by_cases huv : u = v
        · subst u
          have hq_fun : (fun w : Cube (cubeHeight v) ↦ f' ⟨simplicialEmbed v w,
              isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS' hu ⟨w, rfl⟩⟩) = q := by
            funext w
            by_cases hw : w = cubeOne (cubeHeight v)
            · subst hw; dsimp only [f']; split_ifs with h_eq
              · rfl
              · exact absurd (simplicialEmbed_cubeOne v) h_eq
            · have hsw : simplicialEmbed v w ≠ v := fun heqv ↦
                hw (injective_simplicialEmbed v (heqv.trans (simplicialEmbed_cubeOne v).symm))
              dsimp only [f']; split_ifs with h_eq
              · exact absurd h_eq hsw
              · exact (hq_eq ⟨w, hw⟩).symm
          rwa [hq_fun]
        · have hu'' : u ∈ (F'' : Set (Cube n)) := hmem_erase hu huv
          have hf'_eq : (fun w : Cube (cubeHeight u) ↦ f' ⟨simplicialEmbed u w,
              isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS' hu ⟨w, rfl⟩⟩) =
              fun w : Cube (cubeHeight u) ↦ f'' ⟨simplicialEmbed u w,
                isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS'' hu'' ⟨w, rfl⟩⟩ := by
            funext w
            have hsw : simplicialEmbed u w ≠ v := fun heqv ↦
              huv (hvmax.2 hu (heqv ▸ cubeSupport_simplicialEmbed_subset u w))
            dsimp only [f']; split_ifs with h_eq
            · exact absurd h_eq hsw
            · rfl
          rw [hf'_eq]; exact hf'' u hu''
      · intro x; have hxv : x.1 ≠ v := fun h ↦ hvnS (h ▸ x.2)
        dsimp only [f']; split_ifs with h_eq
        · exact absurd h_eq hxv
        · exact hf''_ext x

/-- Simplicial gluing in groupspaces: every cube-preserving map $f : S \to X$ defined on a
simplicial subset $S \subseteq \{0,1\}^n$ extends to a global cube $c \in C^n(X)$. -/
theorem IsGroupspace.exists_mem_cubes_extend_of_isCubePreserving {X : Type*}
    {C : CubeStructure X} (hC : IsGroupspace C) {n : ℕ} {S : Set (Cube n)}
    (hS : IsSimplicialCubeSet S) (f : S → X) (hf : IsCubePreserving C hS f) :
    ∃ c ∈ C.cubes n, ∀ v : S, c v.1 = f v := by
  have huniv_sim : IsSimplicialCubeSet ((Finset.univ : Finset (Cube n)) : Set (Cube n)) := by
    rw [Finset.coe_univ]; exact isSimplicialCubeSet_univ n
  have huniv_sub : S ⊆ ((Finset.univ : Finset (Cube n)) : Set (Cube n)) := by
    rw [Finset.coe_univ]; exact Set.subset_univ S
  obtain ⟨f', hf', hf'_ext⟩ :=
    extend_cubePreserving_step hC hS f hf #(Finset.univ : Finset (Cube n))
      Finset.univ rfl huniv_sim huniv_sub
  let c : Cube n → X := fun u ↦ f' ⟨u, Finset.mem_coe.mpr (Finset.mem_univ u)⟩
  have hc_one := hf' (cubeOne n) (Finset.mem_coe.mpr (Finset.mem_univ _))
  have hc_proj := hC.presheaf (isGroupspaceCubeMorphism_supportProj (cubeOne n)) hc_one
  have hc_eq :
      ((fun w : Cube (cubeHeight (cubeOne n)) ↦
        f' ⟨simplicialEmbed (cubeOne n) w, Finset.mem_coe.mpr (Finset.mem_univ _)⟩) ∘
          supportProj (cubeOne n)) = c :=
    funext fun u ↦ congrArg f' <| Subtype.ext <|
      simplicialEmbed_supportProj_of_subset (v := cubeOne n) (x := u)
        (by rw [cubeSupport_cubeOne]; exact Finset.subset_univ _)
  rw [hc_eq] at hc_proj
  exact ⟨c, hc_proj, fun v ↦ hf'_ext v⟩

/-! ### Section 11: The three-cube construction -/

/-- The three-cube simplicial subset $T_n \subseteq \{0,1\}^{2n}$ consisting of vectors $v$ such
that $v_{2i} + v_{2i+1} \le 1$ for every $i \in \{0, \dots, n-1\}$. -/
def threeCubeSet (n : ℕ) : Set (Cube (2 * n)) :=
  {v | ∀ i : Fin n, (v ⟨2 * i.val, by omega⟩ : ℕ) + (v ⟨2 * i.val + 1, by omega⟩ : ℕ) ≤ 1}
theorem threeCubeSet_def (n : ℕ) :
    threeCubeSet n =
      {v | ∀ i : Fin n, (v ⟨2 * i.val, by omega⟩ : ℕ) + (v ⟨2 * i.val + 1, by omega⟩ : ℕ) ≤ 1} :=
  rfl
@[simp, grind =] theorem mem_threeCubeSet {n : ℕ} {v : Cube (2 * n)} :
    v ∈ threeCubeSet n ↔
      ∀ i : Fin n, (v ⟨2 * i.val, by omega⟩ : ℕ) + (v ⟨2 * i.val + 1, by omega⟩ : ℕ) ≤ 1 := Iff.rfl

/-- The three-cube set $T_n \subseteq \{0,1\}^{2n}$ is simplicial. -/
theorem isSimplicialCubeSet_threeCubeSet (n : ℕ) : IsSimplicialCubeSet (threeCubeSet n) := by
  rw [isSimplicialCubeSet_iff_le]
  intro v w hv hle i
  have h0 : (w ⟨2 * i.val, by omega⟩ : ℕ) ≤ (v ⟨2 * i.val, by omega⟩ : ℕ) :=
    hle ⟨2 * i.val, by omega⟩
  have h1 : (w ⟨2 * i.val + 1, by omega⟩ : ℕ) ≤ (v ⟨2 * i.val + 1, by omega⟩ : ℕ) :=
    hle ⟨2 * i.val + 1, by omega⟩
  have hvi := hv i; omega

/-- The subset $T'_n \subseteq \{0,1\}^{2n}$ of vectors $v$ satisfying $v_{2i} + v_{2i+1} = 1$ for
every $i \in \{0, \dots, n-1\}$. -/
def threeCubeMaxSet (n : ℕ) : Set (Cube (2 * n)) :=
  {v | ∀ i : Fin n, (v ⟨2 * i.val, by omega⟩ : ℕ) + (v ⟨2 * i.val + 1, by omega⟩ : ℕ) = 1}
theorem threeCubeMaxSet_def (n : ℕ) :
    threeCubeMaxSet n =
      {v | ∀ i : Fin n, (v ⟨2 * i.val, by omega⟩ : ℕ) + (v ⟨2 * i.val + 1, by omega⟩ : ℕ) = 1} :=
  rfl
@[simp, grind =] theorem mem_threeCubeMaxSet {n : ℕ} {v : Cube (2 * n)} :
    v ∈ threeCubeMaxSet n ↔
      ∀ i : Fin n, (v ⟨2 * i.val, by omega⟩ : ℕ) + (v ⟨2 * i.val + 1, by omega⟩ : ℕ) = 1 := Iff.rfl

/-- Every element of $T'_n$ belongs to $T_n$. -/
theorem threeCubeMaxSet_subset_threeCubeSet (n : ℕ) : threeCubeMaxSet n ⊆ threeCubeSet n :=
  fun _ hv i ↦ Nat.le_of_eq (hv i)

/-- A vector $v \in \{0,1\}^{2n}$ belongs to $T'_n$ if and only if it is a maximal element of
$T_n$. -/
theorem mem_threeCubeMaxSet_iff_isMaximalInCubeSet {n : ℕ} {v : Cube (2 * n)} :
    v ∈ threeCubeMaxSet n ↔ IsMaximalInCubeSet (threeCubeSet n) v := by
  constructor
  · intro hv
    refine ⟨threeCubeMaxSet_subset_threeCubeSet n hv, fun w hw hsub ↦ ?_⟩
    have hle := cubeSupport_subset_iff_le.mp hsub
    funext k
    let i : Fin n := ⟨k.val / 2, by omega⟩
    have hvi := hv i; have hwi := hw i
    have h0 : (v ⟨2 * i.val, by omega⟩ : ℕ) ≤ (w ⟨2 * i.val, by omega⟩ : ℕ) :=
      hle ⟨2 * i.val, by omega⟩
    have h1 : (v ⟨2 * i.val + 1, by omega⟩ : ℕ) ≤ (w ⟨2 * i.val + 1, by omega⟩ : ℕ) :=
      hle ⟨2 * i.val + 1, by omega⟩
    by_cases hk : k.val % 2 = 0
    · have hk_eq : k = ⟨2 * i.val, by omega⟩ := by ext; dsimp [i]; omega
      rw [hk_eq]; exact Fin.ext (by omega)
    · have hk_eq : k = ⟨2 * i.val + 1, by omega⟩ := by ext; dsimp [i]; omega
      rw [hk_eq]; exact Fin.ext (by omega)
  · rintro ⟨hv, hmax⟩ i₀
    have hvi₀ := hv i₀
    by_contra hne
    let k₀ : Fin (2 * n) := ⟨2 * i₀.val, by omega⟩
    let w : Cube (2 * n) := Function.update v k₀ 1
    have hw : w ∈ threeCubeSet n := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hk1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ≠ k₀ := by
          intro h; have := congrArg Fin.val h; dsimp [k₀] at this; omega
        simp only [w, k₀, Function.update_self, Function.update_of_ne hk1, Fin.val_one]; omega
      · have hk0 : (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ≠ k₀ := by
          intro h; apply hi; ext; have := congrArg Fin.val h; dsimp [k₀] at this; omega
        have hk1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ≠ k₀ := by
          intro h; have := congrArg Fin.val h; dsimp [k₀] at this; omega
        simp only [w, Function.update_of_ne hk0, Function.update_of_ne hk1]; exact hv i
    have hsub : cubeSupport v ⊆ cubeSupport w := cubeSupport_subset_iff_le.mpr fun k ↦ by
      by_cases hk : k = k₀
      · rw [hk]; simp [w, finTwo_le_one]
      · simp [w, hk]
    have h10 : (w k₀ : ℕ) = (v k₀ : ℕ) := by rw [hmax hw hsub]
    simp only [w, Function.update_self, Fin.val_one, k₀] at h10; omega

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (g : Fin (2 * n) → M) :
    (∑ k : Fin (2 * n), g k) =
      ∑ i : Fin n, (g ⟨2 * i.val, by omega⟩ + g ⟨2 * i.val + 1, by omega⟩) := by
  induction n with
  | zero => exact Fin.sum_univ_zero g
  | succ n ih =>
    let e : Fin (2 * (n + 1)) ≃ Fin ((2 * n + 1) + 1) := finCongr (by omega)
    rw [Fintype.sum_equiv e g (fun k ↦ g (e.symm k)) (fun _ ↦ rfl),
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := n),
      ih (fun k : Fin (2 * n) ↦ g (e.symm k.castSucc.castSucc)), add_assoc]
    rfl

/-- Every maximal three-cube vector $v \in T'_n$ has height $h(v) = n$. -/
theorem cubeHeight_eq_of_mem_threeCubeMaxSet {n : ℕ} {v : Cube (2 * n)}
    (hv : v ∈ threeCubeMaxSet n) : cubeHeight v = n := by
  rw [cubeHeight_def, sum_fin_two_mul]
  exact (Finset.sum_congr rfl fun i _ ↦ hv i).trans (by simp)

/-- The folding map $\mathrm{fold}_n : T_n \to \{0,1\}^n$ whose $i$-th coordinate equals
$v_{2i} + v_{2i+1}$. -/
def threeCubeFold (n : ℕ) (v : threeCubeSet n) : Cube n :=
  fun i ↦ ⟨(v.1 ⟨2 * i.val, by omega⟩ : ℕ) + (v.1 ⟨2 * i.val + 1, by omega⟩ : ℕ),
    Nat.lt_succ_of_le (v.2 i)⟩
theorem threeCubeFold_def (n : ℕ) (v : threeCubeSet n) :
    threeCubeFold n v =
      fun i ↦ ⟨(v.1 ⟨2 * i.val, by omega⟩ : ℕ) + (v.1 ⟨2 * i.val + 1, by omega⟩ : ℕ),
        Nat.lt_succ_of_le (v.2 i)⟩ := rfl
@[simp, grind =] theorem val_threeCubeFold_apply (n : ℕ) (v : threeCubeSet n) (i : Fin n) :
    (threeCubeFold n v i : ℕ) =
      (v.1 ⟨2 * i.val, by omega⟩ : ℕ) + (v.1 ⟨2 * i.val + 1, by omega⟩ : ℕ) := rfl

/-- The flattening map $\mathrm{flat}_n : T_n \to \{0,1\}^n$ selecting the odd-indexed coordinates
$v_{2i+1}$. -/
def threeCubeFlat (n : ℕ) (v : threeCubeSet n) : Cube n :=
  fun i ↦ v.1 ⟨2 * i.val + 1, by omega⟩
theorem threeCubeFlat_def (n : ℕ) (v : threeCubeSet n) :
    threeCubeFlat n v = fun i ↦ v.1 ⟨2 * i.val + 1, by omega⟩ := rfl
@[simp, grind =] theorem threeCubeFlat_apply (n : ℕ) (v : threeCubeSet n) (i : Fin n) :
    threeCubeFlat n v i = v.1 ⟨2 * i.val + 1, by omega⟩ := rfl

private def maxSupportIdx {n : ℕ} (v : Cube (2 * n)) (i : Fin n) : Fin (2 * n) :=
  if v ⟨2 * i.val, by omega⟩ = 1 then ⟨2 * i.val, by omega⟩ else ⟨2 * i.val + 1, by omega⟩

private lemma strictMono_maxSupportIdx {n : ℕ} (v : Cube (2 * n)) :
    StrictMono (maxSupportIdx v) := fun i j hij ↦ by
  have hij_val : i.val < j.val := hij
  unfold maxSupportIdx; split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega)

private lemma maxSupportIdx_mem_cubeSupport {n : ℕ} {v : Cube (2 * n)}
    (hv : v ∈ threeCubeMaxSet n) (i : Fin n) : maxSupportIdx v i ∈ cubeSupport v := by
  have hvi := hv i; unfold maxSupportIdx
  split_ifs with h0
  · exact mem_cubeSupport.mpr h0
  · have hv0 : (v ⟨2 * i.val, by omega⟩ : ℕ) = 0 := by
      rcases Fin.exists_fin_two.mp ⟨v ⟨2 * i.val, by omega⟩, rfl⟩ with hz | ho
      · simp [hz]
      · exact absurd ho h0
    exact mem_cubeSupport.mpr (Fin.ext (by omega))

private lemma orderEmbOfFin_threeCubeMaxSet {n : ℕ} {v : Cube (2 * n)}
    (hv : v ∈ threeCubeMaxSet n) (i : Fin n) :
    (cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm
      (Fin.cast (cubeHeight_eq_of_mem_threeCubeMaxSet hv).symm i) = maxSupportIdx v i := by
  let hm := cubeHeight_eq_of_mem_threeCubeMaxSet hv
  have heq : maxSupportIdx v ∘ Fin.cast hm =
      (cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm :=
    Finset.orderEmbOfFin_unique (cubeHeight_eq_card_cubeSupport v).symm
      (fun j ↦ maxSupportIdx_mem_cubeSupport hv (Fin.cast hm j))
      ((strictMono_maxSupportIdx v).comp (Fin.cast_strictMono hm))
  simpa using (congrFun heq (Fin.cast hm.symm i)).symm

private lemma simplicialEmbed_even_of_mem_threeCubeMaxSet {n : ℕ} {v : Cube (2 * n)}
    (hv : v ∈ threeCubeMaxSet n) (z : Cube (cubeHeight v)) (i : Fin n) :
    simplicialEmbed v z ⟨2 * i.val, by omega⟩ =
      if v ⟨2 * i.val, by omega⟩ = 1 then
        z (Fin.cast (cubeHeight_eq_of_mem_threeCubeMaxSet hv).symm i)
      else 0 := by
  split_ifs with h0
  · have hidx : maxSupportIdx v i = ⟨2 * i.val, by omega⟩ := by simp [maxSupportIdx, h0]
    rw [← hidx, ← orderEmbOfFin_threeCubeMaxSet hv i, simplicialEmbed_apply_orderEmbOfFin]
  · exact simplicialEmbed_apply_of_notMem z (mt mem_cubeSupport.mp h0)

private lemma simplicialEmbed_odd_of_mem_threeCubeMaxSet {n : ℕ} {v : Cube (2 * n)}
    (hv : v ∈ threeCubeMaxSet n) (z : Cube (cubeHeight v)) (i : Fin n) :
    simplicialEmbed v z ⟨2 * i.val + 1, by omega⟩ =
      if v ⟨2 * i.val + 1, by omega⟩ = 1 then
        z (Fin.cast (cubeHeight_eq_of_mem_threeCubeMaxSet hv).symm i)
      else 0 := by
  have hvi := hv i
  split_ifs with h1
  · have h0 : v ⟨2 * i.val, by omega⟩ ≠ 1 := fun h0 ↦ by rw [h0, h1] at hvi; omega
    have hidx : maxSupportIdx v i = ⟨2 * i.val + 1, by omega⟩ := by simp [maxSupportIdx, h0]
    rw [← hidx, ← orderEmbOfFin_threeCubeMaxSet hv i, simplicialEmbed_apply_orderEmbOfFin]
  · exact simplicialEmbed_apply_of_notMem z (mt mem_cubeSupport.mp h1)

/-- Along any maximal three-cube vector $v \in T'_n$, $\mathrm{fold}_n \circ s_v$ is the identity on
$\{0,1\}^n$ (up to the canonical height cast $h(v) = n$). -/
theorem threeCubeFold_simplicialEmbed_of_mem_threeCubeMaxSet {n : ℕ} {v : Cube (2 * n)}
    (hv : v ∈ threeCubeMaxSet n) (z : Cube (cubeHeight v)) :
    threeCubeFold n ⟨simplicialEmbed v z,
      isSimplicialCubeSet_iff_range_simplicialEmbed.mp (isSimplicialCubeSet_threeCubeSet n)
        (threeCubeMaxSet_subset_threeCubeSet n hv) ⟨z, rfl⟩⟩ =
      z ∘ Fin.cast (cubeHeight_eq_of_mem_threeCubeMaxSet hv).symm := by
  funext i; apply Fin.ext
  rw [val_threeCubeFold_apply]; dsimp only [Function.comp_apply]
  rw [simplicialEmbed_even_of_mem_threeCubeMaxSet hv z i,
    simplicialEmbed_odd_of_mem_threeCubeMaxSet hv z i]
  have hvi := hv i
  rcases Fin.exists_fin_two.mp ⟨v ⟨2 * i.val, by omega⟩, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨v ⟨2 * i.val + 1, by omega⟩, rfl⟩ with h1 | h1
  · rw [h0, h1] at hvi; omega
  · simp [h0, h1]
  · simp [h0, h1]
  · rw [h0, h1] at hvi; omega

/-- Coordinate-masking morphism $x \mapsto (m_0 x_0, \dots, m_{n-1} x_{n-1})$ on $\{0,1\}^n$. -/
def cubeCoordMask {n : ℕ} (m : Cube n) (x : Cube n) : Cube n :=
  fun i ↦ if m i = 1 then x i else 0

/-- Every coordinate-masking map `cubeCoordMask m` is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_cubeCoordMask {n : ℕ} (m : Cube n) :
    IsGroupspaceCubeMorphism (cubeCoordMask m) := by
  have h1 : ∀ ⦃i : Fin n⦄, m i = 1 →
      cubeCoordProj n i ∘ cubeCoordMask m = cubeCoordProj n i :=
    fun _ hm ↦ funext fun _ ↦ by simp [cubeCoordMask, hm]
  have h0 : ∀ ⦃i : Fin n⦄, m i ≠ 1 →
      cubeCoordProj n i ∘ cubeCoordMask m = Function.const (Cube n) 0 :=
    fun _ hm ↦ funext fun _ ↦ by simp [cubeCoordMask, hm]
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hlt ↦ ?_⟩
  · by_cases hm : m i = 1
    · exact Or.inr ⟨i, Or.inl (h1 hm)⟩
    · exact Or.inl ⟨0, h0 hm⟩
  · by_cases hm₂ : m i₂ = 1
    · by_cases hm₁ : m i₁ = 1
      · rw [cubeMorphismDep_of_eq_proj (h1 hm₁), cubeMorphismDep_of_eq_proj (h1 hm₂)]
        exact Or.inr (by omega)
      · rw [cubeMorphismDep_of_const (h0 hm₁)]; exact Or.inr (Nat.zero_le _)
    · exact Or.inl (cubeMorphismDep_of_const (h0 hm₂))

/-- Along any maximal three-cube vector $v \in T'_n$, $\mathrm{flat}_n \circ s_v$ masks coordinates
by $(v_1, v_3, \dots, v_{2n-1})$. -/
theorem threeCubeFlat_simplicialEmbed_of_mem_threeCubeMaxSet {n : ℕ} {v : Cube (2 * n)}
    (hv : v ∈ threeCubeMaxSet n) (z : Cube (cubeHeight v)) :
    threeCubeFlat n ⟨simplicialEmbed v z,
      isSimplicialCubeSet_iff_range_simplicialEmbed.mp (isSimplicialCubeSet_threeCubeSet n)
        (threeCubeMaxSet_subset_threeCubeSet n hv) ⟨z, rfl⟩⟩ =
      cubeCoordMask (fun i ↦ v ⟨2 * i.val + 1, by omega⟩)
        (z ∘ Fin.cast (cubeHeight_eq_of_mem_threeCubeMaxSet hv).symm) :=
  funext fun i ↦ simplicialEmbed_odd_of_mem_threeCubeMaxSet hv z i

/-- For $v \in T'_n$, $s_v(z) \in T'_n$ holds if and only if $z = 1^{h(v)}$. -/
theorem simplicialEmbed_mem_threeCubeMaxSet_iff {n : ℕ} {v : Cube (2 * n)}
    (hv : v ∈ threeCubeMaxSet n) (z : Cube (cubeHeight v)) :
    simplicialEmbed v z ∈ threeCubeMaxSet n ↔ z = cubeOne (cubeHeight v) := by
  refine ⟨fun hsz ↦ ?_, ?_⟩
  · have hh : cubeHeight (simplicialEmbed v z) = n := cubeHeight_eq_of_mem_threeCubeMaxSet hsz
    rw [cubeHeight_simplicialEmbed] at hh
    exact eq_cubeOne_iff_cubeHeight_eq.mpr (hh.trans (cubeHeight_eq_of_mem_threeCubeMaxSet hv).symm)
  · rintro rfl; simpa using hv

/-- For any cube $c \in C^n(X)$ in a groupspace, $c \circ \mathrm{fold}_n : T_n \to X$ is cube
preserving. -/
theorem IsGroupspace.isCubePreserving_comp_threeCubeFold {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {n : ℕ} {c : Cube n → X} (hc : c ∈ C.cubes n) :
    IsCubePreserving C (isSimplicialCubeSet_threeCubeSet n) (c ∘ threeCubeFold n) := by
  rw [hC.isCubePreserving_iff_forall_isMaximalInCubeSet]
  intro v hvmax
  have hv : v ∈ threeCubeMaxSet n := mem_threeCubeMaxSet_iff_isMaximalInCubeSet.mpr hvmax
  let hm := cubeHeight_eq_of_mem_threeCubeMaxSet hv
  have heq :
      (fun w : Cube (cubeHeight v) ↦
        (c ∘ threeCubeFold n) ⟨simplicialEmbed v w,
          isSimplicialCubeSet_iff_range_simplicialEmbed.mp (isSimplicialCubeSet_threeCubeSet n)
            hvmax.1 ⟨w, rfl⟩⟩) =
      c ∘ (fun w : Cube (cubeHeight v) ↦ w ∘ Fin.cast hm.symm) :=
    funext fun w ↦ congrArg c (threeCubeFold_simplicialEmbed_of_mem_threeCubeMaxSet hv w)
  rw [heq]; exact hC.presheaf (isGroupspaceCubeMorphism_comp_cast hm.symm) hc

/-- For any cube $c \in C^n(X)$ in a groupspace, $c \circ \mathrm{flat}_n : T_n \to X$ is cube
preserving. -/
theorem IsGroupspace.isCubePreserving_comp_threeCubeFlat {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {n : ℕ} {c : Cube n → X} (hc : c ∈ C.cubes n) :
    IsCubePreserving C (isSimplicialCubeSet_threeCubeSet n) (c ∘ threeCubeFlat n) := by
  rw [hC.isCubePreserving_iff_forall_isMaximalInCubeSet]
  intro v hvmax
  have hv : v ∈ threeCubeMaxSet n := mem_threeCubeMaxSet_iff_isMaximalInCubeSet.mpr hvmax
  let hm := cubeHeight_eq_of_mem_threeCubeMaxSet hv
  let mask : Cube n := fun i ↦ v ⟨2 * i.val + 1, by omega⟩
  have heq :
      (fun w : Cube (cubeHeight v) ↦
        (c ∘ threeCubeFlat n) ⟨simplicialEmbed v w,
          isSimplicialCubeSet_iff_range_simplicialEmbed.mp (isSimplicialCubeSet_threeCubeSet n)
            hvmax.1 ⟨w, rfl⟩⟩) =
      c ∘ (cubeCoordMask mask ∘ (fun w : Cube (cubeHeight v) ↦ w ∘ Fin.cast hm.symm)) :=
    funext fun w ↦ congrArg c (threeCubeFlat_simplicialEmbed_of_mem_threeCubeMaxSet hv w)
  rw [heq]
  exact hC.presheaf
    ((isGroupspaceCubeMorphism_cubeCoordMask mask).comp
      (isGroupspaceCubeMorphism_comp_cast hm.symm)) hc

/-- The diagonal three-cube morphism $\alpha_n : \{0,1\}^n \to \{0,1\}^{2n}$ mapping
$(x_0, \dots, x_{n-1}) \mapsto (1 - x_0, x_0, \dots, 1 - x_{n-1}, x_{n-1})$. -/
def threeCubeDiag (n : ℕ) (x : Cube n) : Cube (2 * n) :=
  fun k ↦ if k.val % 2 = 0 then bitFlip (x ⟨k.val / 2, by omega⟩) else x ⟨k.val / 2, by omega⟩
theorem threeCubeDiag_def (n : ℕ) (x : Cube n) :
    threeCubeDiag n x =
      fun k ↦
        if k.val % 2 = 0 then bitFlip (x ⟨k.val / 2, by omega⟩) else x ⟨k.val / 2, by omega⟩ :=
  rfl

/-- Even-coordinate evaluation of `threeCubeDiag`: $\alpha_n(x)_{2i} = 1 - x_i$. -/
theorem threeCubeDiag_apply_even {n : ℕ} (x : Cube n) (i : Fin n) :
    threeCubeDiag n x ⟨2 * i.val, by omega⟩ = bitFlip (x i) := by
  have hmod : (2 * i.val) % 2 = 0 := by omega
  simp only [threeCubeDiag_def, hmod, ↓reduceIte]
  congr 1; congr 1; ext; dsimp; omega

/-- Odd-coordinate evaluation of `threeCubeDiag`: $\alpha_n(x)_{2i+1} = x_i$. -/
theorem threeCubeDiag_apply_odd {n : ℕ} (x : Cube n) (i : Fin n) :
    threeCubeDiag n x ⟨2 * i.val + 1, by omega⟩ = x i := by
  have hmod : ((2 * i.val + 1) % 2 = 0) = False := eq_false (by omega)
  simp only [threeCubeDiag_def, hmod, ↓reduceIte]
  congr 1; ext; dsimp; omega

/-- The diagonal map $\alpha_n : \{0,1\}^n \to \{0,1\}^{2n}$ is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_threeCubeDiag (n : ℕ) :
    IsGroupspaceCubeMorphism (threeCubeDiag n) := by
  have heven : ∀ ⦃k : Fin (2 * n)⦄, k.val % 2 = 0 →
      cubeCoordProj (2 * n) k ∘ threeCubeDiag n =
        bitFlip ∘ cubeCoordProj n ⟨k.val / 2, by omega⟩ :=
    fun k hk ↦ funext fun _ ↦ by simp [threeCubeDiag_def, hk]
  have hodd : ∀ ⦃k : Fin (2 * n)⦄, k.val % 2 ≠ 0 →
      cubeCoordProj (2 * n) k ∘ threeCubeDiag n =
        cubeCoordProj n ⟨k.val / 2, by omega⟩ :=
    fun k hk ↦ funext fun _ ↦ by simp [threeCubeDiag_def, hk]
  have hdep : ∀ k : Fin (2 * n), cubeMorphismDep (threeCubeDiag n) k = k.val / 2 + 1 := fun k ↦ by
    by_cases hk : k.val % 2 = 0
    · exact cubeMorphismDep_of_eq_bitFlip_proj (heven hk)
    · exact cubeMorphismDep_of_eq_proj (hodd hk)
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hlt ↦ ?_⟩
  · by_cases hk : k.val % 2 = 0
    · exact Or.inr ⟨⟨k.val / 2, by omega⟩, Or.inr (heven hk)⟩
    · exact Or.inr ⟨⟨k.val / 2, by omega⟩, Or.inl (hodd hk)⟩
  · rw [hdep k₁, hdep k₂]; have : k₁.val < k₂.val := hlt; exact Or.inr (by omega)

/-- Every value $\alpha_n(x)$ belongs to the maximal locus $T'_n$. -/
theorem threeCubeDiag_mem_threeCubeMaxSet (n : ℕ) (x : Cube n) :
    threeCubeDiag n x ∈ threeCubeMaxSet n := fun i ↦ by
  rw [threeCubeDiag_apply_even, threeCubeDiag_apply_odd, val_bitFlip]
  have := (x i).is_lt; omega

/-- Every value $\alpha_n(x)$ belongs to $T_n$. -/
theorem threeCubeDiag_mem_threeCubeSet (n : ℕ) (x : Cube n) :
    threeCubeDiag n x ∈ threeCubeSet n :=
  threeCubeMaxSet_subset_threeCubeSet n (threeCubeDiag_mem_threeCubeMaxSet n x)

/-- The diagonal map $\alpha_n : \{0,1\}^n \to \{0,1\}^{2n}$ is injective. -/
theorem injective_threeCubeDiag (n : ℕ) : Function.Injective (threeCubeDiag n) :=
  fun _ _ hxy ↦ funext fun i ↦ by
    simpa [threeCubeDiag_apply_odd] using congrFun hxy ⟨2 * i.val + 1, by omega⟩

/-- The image of $\alpha_n : \{0,1\}^n \to \{0,1\}^{2n}$ is precisely $T'_n$. -/
@[simp]
theorem range_threeCubeDiag (n : ℕ) : Set.range (threeCubeDiag n) = threeCubeMaxSet n := by
  ext v; refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ threeCubeDiag_mem_threeCubeMaxSet n x, fun hv ↦ ?_⟩
  refine ⟨fun i ↦ v ⟨2 * i.val + 1, by omega⟩, funext fun k ↦ ?_⟩
  let i : Fin n := ⟨k.val / 2, by omega⟩
  have hvi := hv i
  by_cases hk : k.val % 2 = 0
  · have hk_eq : k = ⟨2 * i.val, by omega⟩ := by ext; dsimp [i]; omega
    rw [hk_eq, threeCubeDiag_apply_even]; apply Fin.ext; rw [val_bitFlip]; omega
  · have hk_eq : k = ⟨2 * i.val + 1, by omega⟩ := by ext; dsimp [i]; omega
    rw [hk_eq, threeCubeDiag_apply_odd]

/-- Equivalence $\{0,1\}^n \simeq T'_n$ induced by $\alpha_n$. -/
noncomputable def threeCubeDiagEquiv (n : ℕ) : Cube n ≃ threeCubeMaxSet n :=
  Equiv.ofBijective (fun x ↦ ⟨threeCubeDiag n x, threeCubeDiag_mem_threeCubeMaxSet n x⟩)
    ⟨fun _ _ h ↦ injective_threeCubeDiag n (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
      rw [← range_threeCubeDiag n] at hv; obtain ⟨x, rfl⟩ := hv; exact ⟨x, rfl⟩⟩

/-- Evaluating $\mathrm{fold}_n$ along $\alpha_n(x)$ yields the all-one vertex $1^n$. -/
@[simp, grind =]
theorem threeCubeFold_threeCubeDiag (n : ℕ) (x : Cube n)
    (hx : threeCubeDiag n x ∈ threeCubeSet n := threeCubeDiag_mem_threeCubeSet n x) :
    threeCubeFold n ⟨threeCubeDiag n x, hx⟩ = cubeOne n :=
  funext fun i ↦ Fin.ext (threeCubeDiag_mem_threeCubeMaxSet n x i)

/-- Evaluating $\mathrm{flat}_n$ along $\alpha_n(x)$ recovers $x$. -/
@[simp, grind =]
theorem threeCubeFlat_threeCubeDiag (n : ℕ) (x : Cube n)
    (hx : threeCubeDiag n x ∈ threeCubeSet n := threeCubeDiag_mem_threeCubeSet n x) :
    threeCubeFlat n ⟨threeCubeDiag n x, hx⟩ = x :=
  funext fun i ↦ threeCubeDiag_apply_odd x i

/-- Three-cube lemma: for any cube-preserving map $f : T_n \to X$ into a groupspace, the diagonal
pullback $x \mapsto f(\alpha_n(x))$ belongs to $C^n(X)$. -/
theorem IsGroupspace.comp_threeCubeDiag_mem_cubes_of_isCubePreserving {X : Type*}
    {C : CubeStructure X} (hC : IsGroupspace C) {n : ℕ} {f : threeCubeSet n → X}
    (hf : IsCubePreserving C (isSimplicialCubeSet_threeCubeSet n) f) :
    (fun x : Cube n ↦ f ⟨threeCubeDiag n x, threeCubeDiag_mem_threeCubeSet n x⟩) ∈ C.cubes n := by
  obtain ⟨c, hc, hcext⟩ :=
    hC.exists_mem_cubes_extend_of_isCubePreserving (isSimplicialCubeSet_threeCubeSet n) f hf
  have heq :
      (fun x : Cube n ↦ f ⟨threeCubeDiag n x, threeCubeDiag_mem_threeCubeSet n x⟩) =
      c ∘ threeCubeDiag n :=
    funext fun x ↦ (hcext ⟨threeCubeDiag n x, threeCubeDiag_mem_threeCubeSet n x⟩).symm
  rw [heq]; exact hC.presheaf (isGroupspaceCubeMorphism_threeCubeDiag n) hc

/-! ### Section 12: Composition of cubes in groupspaces -/

/-- Two $n$-cubes $c_1, c_2 : \{0,1\}^n \to X$ are $i$-composable if the upper $i$-th face of $c_1$
coincides with the lower $i$-th face of $c_2$. -/
def AreComposable {X : Type*} {n : ℕ} (i : Fin n) (c₁ c₂ : Cube n → X) : Prop :=
  ∀ v : Cube n, c₁ (Function.update v i 1) = c₂ (Function.update v i 0)
theorem areComposable_def {X : Type*} {n : ℕ} (i : Fin n) (c₁ c₂ : Cube n → X) :
    AreComposable i c₁ c₂ ↔
      ∀ v : Cube n, c₁ (Function.update v i 1) = c₂ (Function.update v i 0) := Iff.rfl

private lemma update_faceEmbed_self {m : ℕ} (i : Fin (m + 1)) (b₁ b₂ : Fin 2) (w : Cube m) :
    Function.update (faceEmbed i b₁ w) i b₂ = faceEmbed i b₂ w := by
  funext r
  by_cases hri : r = i
  · rw [hri]; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; simp [hri]

private lemma update_eq_faceEmbed_removeNth {m : ℕ} (i : Fin (m + 1)) (b : Fin 2)
    (v : Cube (m + 1)) :
    Function.update v i b = faceEmbed i b (i.removeNth v) := by
  funext r
  by_cases hri : r = i
  · rw [hri]; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; simp [Fin.removeNth, hri]

/-- Face-embedding characterization of $i$-composability in dimension $m + 1$:
`AreComposable i c₁ c₂` holds if and only if $c_1 \circ e^{m+1}_{i,1} = c_2 \circ e^{m+1}_{i,0}$. -/
@[simp]
theorem areComposable_succ_iff_faceEmbed {X : Type*} {m : ℕ} (i : Fin (m + 1))
    (c₁ c₂ : Cube (m + 1) → X) :
    AreComposable i c₁ c₂ ↔ c₁ ∘ faceEmbed i 1 = c₂ ∘ faceEmbed i 0 := by
  refine ⟨fun h ↦ funext fun w ↦ ?_, fun h v ↦ ?_⟩
  · have hw := h (faceEmbed i 0 w)
    rwa [update_faceEmbed_self, update_faceEmbed_self] at hw
  · rw [update_eq_faceEmbed_removeNth i 1 v, update_eq_faceEmbed_removeNth i 0 v]
    exact congrFun h (i.removeNth v)

/-- Any cube $c$ is $i$-composable with its $i$-th reflection $c \circ r_i$. -/
theorem areComposable_cubeReflect {X : Type*} {n : ℕ} (i : Fin n) (c : Cube n → X) :
    AreComposable i c (c ∘ cubeReflect i) := fun v ↦ by
  simp only [Function.comp_apply]; congr 1; funext k
  by_cases hki : k = i
  · rw [hki]; simp
  · simp [hki]

/-- The $i$-composition $c_1 \boxplus_i c_2 : \{0,1\}^n \to X$, taking values from $c_1$ where
$v_i = 0$ and from $c_2$ where $v_i = 1$. -/
def cubeCompose {X : Type*} {n : ℕ} (i : Fin n) (c₁ c₂ : Cube n → X) : Cube n → X :=
  fun v ↦ if v i = 0 then c₁ v else c₂ v
theorem cubeCompose_def {X : Type*} {n : ℕ} (i : Fin n) (c₁ c₂ : Cube n → X) :
    cubeCompose i c₁ c₂ = fun v ↦ if v i = 0 then c₁ v else c₂ v := rfl
@[simp, grind =] theorem cubeCompose_apply {X : Type*} {n : ℕ} (i : Fin n)
    (c₁ c₂ : Cube n → X) (v : Cube n) :
    cubeCompose i c₁ c₂ v = if v i = 0 then c₁ v else c₂ v := rfl
@[simp] theorem cubeCompose_self {X : Type*} {n : ℕ} (i : Fin n) (c : Cube n → X) :
    cubeCompose i c c = c := funext fun _ ↦ by simp [cubeCompose]

/-- Lower $i$-th face of $c_1 \boxplus_i c_2$:
$(c_1 \boxplus_i c_2) \circ e^{m+1}_{i,0} = c_1 \circ e^{m+1}_{i,0}$. -/
@[simp, grind =]
theorem cubeCompose_comp_faceEmbed_zero {X : Type*} {m : ℕ} (i : Fin (m + 1))
    (c₁ c₂ : Cube (m + 1) → X) :
    cubeCompose i c₁ c₂ ∘ faceEmbed i 0 = c₁ ∘ faceEmbed i 0 :=
  funext fun _ ↦ by simp [cubeCompose]

/-- Upper $i$-th face of $c_1 \boxplus_i c_2$:
$(c_1 \boxplus_i c_2) \circ e^{m+1}_{i,1} = c_2 \circ e^{m+1}_{i,1}$. -/
@[simp, grind =]
theorem cubeCompose_comp_faceEmbed_one {X : Type*} {m : ℕ} (i : Fin (m + 1))
    (c₁ c₂ : Cube (m + 1) → X) :
    cubeCompose i c₁ c₂ ∘ faceEmbed i 1 = c₂ ∘ faceEmbed i 1 :=
  funext fun _ ↦ by simp [cubeCompose]

/-- Uniqueness characterization of $c_1 \boxplus_i c_2$ via its two opposite $i$-faces. -/
theorem eq_cubeCompose_iff_comp_faceEmbed {X : Type*} {m : ℕ} (i : Fin (m + 1))
    (c₁ c₂ c₃ : Cube (m + 1) → X) :
    c₃ = cubeCompose i c₁ c₂ ↔
      c₃ ∘ faceEmbed i 0 = c₁ ∘ faceEmbed i 0 ∧ c₃ ∘ faceEmbed i 1 = c₂ ∘ faceEmbed i 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ funext fun v ↦ ?_⟩
  · subst h
    exact ⟨cubeCompose_comp_faceEmbed_zero i c₁ c₂, cubeCompose_comp_faceEmbed_one i c₁ c₂⟩
  · have hv : faceEmbed i (v i) (i.removeNth v) = v := i.insertNth_self_removeNth v
    rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with hv0 | hv1
    · rw [← hv, hv0]; simpa using congrFun h0 (i.removeNth v)
    · rw [← hv, hv1]; simpa using congrFun h1 (i.removeNth v)

/-- For any cube $c$, the composition $c \boxplus_i (c \circ r_i)$ is $r_i$-reflection invariant. -/
theorem cubeCompose_cubeReflect_comp_cubeReflect {X : Type*} {n : ℕ} (i : Fin n)
    (c : Cube n → X) :
    cubeCompose i c (c ∘ cubeReflect i) ∘ cubeReflect i = cubeCompose i c (c ∘ cubeReflect i) := by
  funext v
  simp only [Function.comp_apply, cubeCompose_apply, cubeReflect_apply_self,
    cubeReflect_cubeReflect]
  rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with hvi | hvi <;> simp [hvi]

private lemma simplicialEmbed_faceEmbed_zero_cubeOne {n : ℕ} (p : Fin (n + 1))
    (z : Cube (cubeHeight (faceEmbed p 0 (cubeOne n)))) :
    simplicialEmbed (faceEmbed p 0 (cubeOne n)) z =
      faceEmbed p 0 (z ∘ Fin.cast (by simp : n = cubeHeight (faceEmbed p 0 (cubeOne n)))) := by
  let vp : Cube (n + 1) := faceEmbed p 0 (cubeOne n)
  have hm : cubeHeight vp = n := by simp [vp]
  have hemb : p.succAbove ∘ Fin.cast hm =
      (cubeSupport vp).orderEmbOfFin (cubeHeight_eq_card_cubeSupport vp).symm :=
    Finset.orderEmbOfFin_unique (cubeHeight_eq_card_cubeSupport vp).symm
      (fun j ↦ by simp [vp]) ((Fin.strictMono_succAbove p).comp (Fin.cast_strictMono hm))
  funext r
  by_cases hrp : r = p
  · rw [hrp]; have hnot : p ∉ cubeSupport vp := by simp [vp]
    rw [simplicialEmbed_apply_of_notMem z hnot, faceEmbed_apply_self]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hrp
    have hk : p.succAbove k = (cubeSupport vp).orderEmbOfFin
        (cubeHeight_eq_card_cubeSupport vp).symm (Fin.cast hm.symm k) := by
      simpa using congrFun hemb (Fin.cast hm.symm k)
    conv_lhs => rw [hk]
    rw [simplicialEmbed_apply_orderEmbOfFin, faceEmbed_apply_succAbove]; rfl

private def faceGluingKappa {n : ℕ} (i : Fin n) (v : Cube n) : Cube (n + 1) := fun r ↦
  if hr₁ : r.val < i.val then v ⟨r.val, by omega⟩
  else if r.val = i.val then bitFlip (v i)
  else if r.val = i.val + 1 then v i
  else v ⟨r.val - 1, by have := r.isLt; have := i.isLt; omega⟩

private lemma faceGluingKappa_apply_lt {n : ℕ} (i : Fin n) (v : Cube n) {r : Fin (n + 1)}
    (hr : r.val < i.val) : faceGluingKappa i v r = v ⟨r.val, by omega⟩ := by
  simp [faceGluingKappa, hr]

private lemma faceGluingKappa_apply_castSucc {n : ℕ} (i : Fin n) (v : Cube n) :
    faceGluingKappa i v i.castSucc = bitFlip (v i) := by simp [faceGluingKappa]

private lemma faceGluingKappa_apply_succ {n : ℕ} (i : Fin n) (v : Cube n) :
    faceGluingKappa i v i.succ = v i := by
  dsimp only [faceGluingKappa]; split_ifs with h1 h2 h3
  · exfalso; simp at h1
  · exfalso; simp at h2
  · rfl
  · exfalso; exact h3 (by simp)

private lemma faceGluingKappa_apply_gt {n : ℕ} (i : Fin n) (v : Cube n) {r : Fin (n + 1)}
    (hr : i.val + 1 < r.val) :
    faceGluingKappa i v r = v ⟨r.val - 1, by have := r.isLt; have := i.isLt; omega⟩ := by
  dsimp only [faceGluingKappa]; split_ifs with h1 h2 h3 <;> [omega; omega; omega; rfl]

private lemma isGroupspaceCubeMorphism_faceGluingKappa {n : ℕ} (i : Fin n) :
    IsGroupspaceCubeMorphism (faceGluingKappa i) := by
  have hlt : ∀ ⦃r : Fin (n + 1)⦄ (hr : r.val < i.val),
      cubeCoordProj (n + 1) r ∘ faceGluingKappa i = cubeCoordProj n ⟨r.val, by omega⟩ :=
    fun _ hr ↦ funext fun v ↦ faceGluingKappa_apply_lt i v hr
  have heq0 : cubeCoordProj (n + 1) i.castSucc ∘ faceGluingKappa i =
      bitFlip ∘ cubeCoordProj n i := funext fun v ↦ faceGluingKappa_apply_castSucc i v
  have heq1 : cubeCoordProj (n + 1) i.succ ∘ faceGluingKappa i = cubeCoordProj n i :=
    funext fun v ↦ faceGluingKappa_apply_succ i v
  have hgt : ∀ ⦃r : Fin (n + 1)⦄, i.val + 1 < r.val →
      cubeCoordProj (n + 1) r ∘ faceGluingKappa i =
        cubeCoordProj n ⟨r.val - 1, by have := r.isLt; have := i.isLt; omega⟩ :=
    fun _ hr ↦ funext fun v ↦ faceGluingKappa_apply_gt i v hr
  have hdep : ∀ r : Fin (n + 1), cubeMorphismDep (faceGluingKappa i) r =
      if r.val ≤ i.val then r.val + 1 else r.val := fun r ↦ by
    by_cases hr₁ : r.val < i.val
    · rw [cubeMorphismDep_of_eq_proj (hlt hr₁)]; dsimp only; split_ifs <;> omega
    · by_cases hr₂ : r.val = i.val
      · have hr_eq : r = i.castSucc := Fin.ext hr₂
        rw [hr_eq, cubeMorphismDep_of_eq_bitFlip_proj heq0]; simp
      · by_cases hr₃ : r.val = i.val + 1
        · have hr_eq : r = i.succ := Fin.ext hr₃
          rw [hr_eq, cubeMorphismDep_of_eq_proj heq1]; split_ifs with hle
          · exfalso; simp at hle
          · simp
        · rw [cubeMorphismDep_of_eq_proj (hgt (by omega))]; dsimp only; split_ifs <;> omega
  refine ⟨fun r ↦ ?_, fun r₁ r₂ hlt_r ↦ ?_⟩
  · by_cases hr₁ : r.val < i.val
    · exact Or.inr ⟨⟨r.val, by omega⟩, Or.inl (hlt hr₁)⟩
    · by_cases hr₂ : r.val = i.val
      · exact (Fin.ext hr₂ : r = i.castSucc) ▸ Or.inr ⟨i, Or.inr heq0⟩
      · by_cases hr₃ : r.val = i.val + 1
        · exact (Fin.ext hr₃ : r = i.succ) ▸ Or.inr ⟨i, Or.inl heq1⟩
        · exact Or.inr ⟨⟨r.val - 1, by have := r.isLt; have := i.isLt; omega⟩,
            Or.inl (hgt (by omega))⟩
  · rw [hdep r₁, hdep r₂]; have : r₁.val < r₂.val := hlt_r; split_ifs <;> exact Or.inr (by omega)

private lemma faceGluingKappa_of_eq_zero {n : ℕ} (i : Fin n) {v : Cube n} (hvi : v i = 0) :
    faceGluingKappa i v = faceEmbed i.succ 0 (cubeReflect i v) := by
  funext r; by_cases hr : r = i.succ
  · rw [hr, faceGluingKappa_apply_succ, faceEmbed_apply_self, hvi]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr; rw [faceEmbed_apply_succAbove]
    by_cases hki : k.val < i.val
    · have hsa := Fin.succAbove_of_castSucc_lt i.succ k (Fin.lt_def.mpr (by simp; omega))
      have hne : k ≠ i := fun h ↦ by subst h; omega
      rw [hsa, cubeReflect_apply_of_ne i v hne, faceGluingKappa_apply_lt i v (by simp; omega)]; rfl
    · by_cases hki_eq : k = i
      · rw [hki_eq, Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ,
          cubeReflect_apply_self, faceGluingKappa_apply_castSucc]
      · have hgt : i.val < k.val := by
          have : k.val ≠ i.val := fun h ↦ hki_eq (Fin.ext h); omega
        rw [Fin.succAbove_of_le_castSucc i.succ k (Fin.le_def.mpr (by simp; omega)),
          cubeReflect_apply_of_ne i v hki_eq, faceGluingKappa_apply_gt i v (by simp; omega)]; rfl

private lemma faceGluingKappa_of_eq_one {n : ℕ} (i : Fin n) {v : Cube n} (hvi : v i = 1) :
    faceGluingKappa i v = faceEmbed i.castSucc 0 v := by
  funext r; by_cases hr : r = i.castSucc
  · rw [hr, faceGluingKappa_apply_castSucc, faceEmbed_apply_self, hvi, bitFlip_one]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr; rw [faceEmbed_apply_succAbove]
    by_cases hki : k.val < i.val
    · rw [Fin.succAbove_of_castSucc_lt i.castSucc k (Fin.lt_def.mpr hki),
        faceGluingKappa_apply_lt i v (by simp; omega)]; rfl
    · by_cases hki_eq : k = i
      · rw [hki_eq, Fin.succAbove_of_le_castSucc i.castSucc i le_rfl, faceGluingKappa_apply_succ]
      · have hgt : i.val < k.val := by
          have : k.val ≠ i.val := fun h ↦ hki_eq (Fin.ext h); omega
        rw [Fin.succAbove_of_le_castSucc i.castSucc k (Fin.le_def.mpr (by simp; omega)),
          faceGluingKappa_apply_gt i v (by simp; omega)]; rfl

/-- Face-gluing lemma: if $c_1, c_2 \in C^n(X)$ are $i$-composable cubes in a groupspace, then
their $i$-composition $c_1 \boxplus_i c_2$ belongs to $C^n(X)$. -/
theorem IsGroupspace.cubeCompose_mem_cubes {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {n : ℕ} (i : Fin n) {c₁ c₂ : Cube n → X}
    (hc₁ : c₁ ∈ C.cubes n) (hc₂ : c₂ ∈ C.cubes n) (hcomp : AreComposable i c₁ c₂) :
    cubeCompose i c₁ c₂ ∈ C.cubes n := by
  let S : Set (Cube (n + 1)) := {u | u i.castSucc = 0 ∨ u i.succ = 0}
  have hS : IsSimplicialCubeSet S := isSimplicialCubeSet_iff_le.mpr fun v w hv hle ↦ by
    rcases hv with hv0 | hv1
    · left; have h0 : w i.castSucc ≤ 0 := hv0 ▸ hle i.castSucc
      rcases Fin.exists_fin_two.mp ⟨w i.castSucc, rfl⟩ with hw | hw
      · exact hw
      · rw [hw] at h0; exact absurd h0 (by decide)
    · right; have h0 : w i.succ ≤ 0 := hv1 ▸ hle i.succ
      rcases Fin.exists_fin_two.mp ⟨w i.succ, rfl⟩ with hw | hw
      · exact hw
      · rw [hw] at h0; exact absurd h0 (by decide)
  let f : S → X := fun u ↦
    if u.1 i.succ = 0 then c₁ (cubeReflect i (i.succ.removeNth u.1))
    else c₂ (i.castSucc.removeNth u.1)
  have hf_succ : ∀ x : Cube n,
      f ⟨faceEmbed i.succ 0 x, Or.inr (faceEmbed_apply_self _ _ _)⟩ = c₁ (cubeReflect i x) :=
    fun _ ↦ by simp [f, removeNth_faceEmbed]
  have hf_castSucc : ∀ x : Cube n,
      f ⟨faceEmbed i.castSucc 0 x, Or.inl (faceEmbed_apply_self _ _ _)⟩ = c₂ x := by
    intro x
    by_cases hx0 : (faceEmbed i.castSucc 0 x) i.succ = 0
    · have hsa_i := Fin.succAbove_of_le_castSucc i.castSucc i le_rfl
      have hxi : x i = 0 := by rw [← faceEmbed_apply_succAbove i.castSucc 0 x i, hsa_i]; exact hx0
      have hrefl : cubeReflect i (i.succ.removeNth (faceEmbed i.castSucc 0 x)) =
          Function.update x i 1 := by
        funext k; by_cases hki : k = i
        · rw [hki]; simp [Fin.removeNth, Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ]
        · rw [cubeReflect_apply_of_ne i _ hki, Function.update_of_ne hki]
          by_cases hlt : k.val < i.val
          · have hsa1 := Fin.succAbove_of_castSucc_lt i.succ k (Fin.lt_def.mpr (by simp; omega))
            have hsa2 := Fin.succAbove_of_castSucc_lt i.castSucc k (Fin.lt_def.mpr hlt)
            simp [Fin.removeNth, hsa1, ← hsa2]
          · have hgt : i.val < k.val := by
              have : k.val ≠ i.val := fun h ↦ hki (Fin.ext h); omega
            have hsa1 := Fin.succAbove_of_le_castSucc i.succ k (Fin.le_def.mpr (by simp; omega))
            have hsa2 := Fin.succAbove_of_le_castSucc i.castSucc k (Fin.le_def.mpr (by simp; omega))
            simp [Fin.removeNth, hsa1, ← hsa2]
      have hupd0 : Function.update x i 0 = x := funext fun k ↦ by
        by_cases hki : k = i <;> [rw [hki]; skip] <;> simp [hki, hxi]
      simp only [f, hx0, ↓reduceIte, hrefl]; rw [hcomp x, hupd0]
    · simp [f, hx0, removeNth_faceEmbed]
  have hf_pres : IsCubePreserving C hS f := by
    rw [hC.isCubePreserving_iff_forall_isMaximalInCubeSet]; intro v hvmax
    let v_left : Cube (n + 1) := faceEmbed i.succ 0 (cubeOne n)
    let v_right : Cube (n + 1) := faceEmbed i.castSucc 0 (cubeOne n)
    rcases hvmax.1 with hv0 | hv1
    · have hsub : cubeSupport v ⊆ cubeSupport v_right := cubeSupport_subset_iff_le.mpr fun r ↦ by
        by_cases hr : r = i.castSucc
        · rw [hr]; simp [hv0, v_right]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr; simp [v_right, finTwo_le_one]
      have hv_eq := (hvmax.2 (Or.inl (faceEmbed_apply_self i.castSucc 0 (cubeOne n))) hsub).symm
      subst v; have hm : n = cubeHeight v_right := by simp [v_right]
      have heq : (fun w : Cube (cubeHeight v_right) ↦ f ⟨simplicialEmbed v_right w,
          isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS hvmax.1 ⟨w, rfl⟩⟩) =
          c₂ ∘ (fun w : Cube (cubeHeight v_right) ↦ w ∘ Fin.cast hm) := funext fun w ↦ by
        simp only [Function.comp_apply, v_right, simplicialEmbed_faceEmbed_zero_cubeOne]
        exact hf_castSucc _
      rw [heq]; exact hC.presheaf (isGroupspaceCubeMorphism_comp_cast hm) hc₂
    · have hsub : cubeSupport v ⊆ cubeSupport v_left := cubeSupport_subset_iff_le.mpr fun r ↦ by
        by_cases hr : r = i.succ
        · rw [hr]; simp [hv1, v_left]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr; simp [v_left, finTwo_le_one]
      have hv_eq := (hvmax.2 (Or.inr (faceEmbed_apply_self i.succ 0 (cubeOne n))) hsub).symm
      subst v; have hm : n = cubeHeight v_left := by simp [v_left]
      have heq : (fun w : Cube (cubeHeight v_left) ↦ f ⟨simplicialEmbed v_left w,
          isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS hvmax.1 ⟨w, rfl⟩⟩) =
          c₁ ∘ (cubeReflect i ∘ (fun w : Cube (cubeHeight v_left) ↦ w ∘ Fin.cast hm)) :=
        funext fun w ↦ by
          simp only [Function.comp_apply, v_left, simplicialEmbed_faceEmbed_zero_cubeOne]
          exact hf_succ _
      rw [heq]
      exact hC.presheaf
        ((isGroupspaceCubeMorphism_cubeReflect i).comp (isGroupspaceCubeMorphism_comp_cast hm)) hc₁
  obtain ⟨f', hf', hf'_ext⟩ := hC.exists_mem_cubes_extend_of_isCubePreserving hS f hf_pres
  have hκ_eq : f' ∘ faceGluingKappa i = cubeCompose i c₁ c₂ := funext fun v ↦ by
    simp only [Function.comp_apply, cubeCompose_apply]
    rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with hv0 | hv1
    · simp only [hv0, ↓reduceIte, faceGluingKappa_of_eq_zero i hv0]
      rw [hf'_ext ⟨faceEmbed i.succ 0 (cubeReflect i v), Or.inr (faceEmbed_apply_self _ _ _)⟩,
        hf_succ, cubeReflect_cubeReflect]
    · have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [hv1, h10, ↓reduceIte, faceGluingKappa_of_eq_one i hv1]
      rw [hf'_ext ⟨faceEmbed i.castSucc 0 v, Or.inl (faceEmbed_apply_self _ _ _)⟩, hf_castSucc]
  rw [← hκ_eq]; exact hC.presheaf (isGroupspaceCubeMorphism_faceGluingKappa i) hf'

/-- Left composability of $i$-compositions: if $c_2$ and $c_3$ are $i$-composable, then
$c_1 \boxplus_i c_2$ and $c_3$ are $i$-composable. -/
theorem AreComposable.cubeCompose_left {X : Type*} {n : ℕ} {i : Fin n} {c₁ c₂ c₃ : Cube n → X}
    (h₂₃ : AreComposable i c₂ c₃) :
    AreComposable i (cubeCompose i c₁ c₂) c₃ := fun v ↦ by
  simp only [cubeCompose_apply, Function.update_self]; exact h₂₃ v

/-- Right composability of $i$-compositions: if $c_1$ and $c_2$ are $i$-composable, then
$c_1$ and $c_2 \boxplus_i c_3$ are $i$-composable. -/
theorem AreComposable.cubeCompose_right {X : Type*} {n : ℕ} {i : Fin n} {c₁ c₂ c₃ : Cube n → X}
    (h₁₂ : AreComposable i c₁ c₂) :
    AreComposable i c₁ (cubeCompose i c₂ c₃) := fun v ↦ by
  simp only [cubeCompose_apply, Function.update_self, ↓reduceIte]; exact h₁₂ v

/-- Associativity of cube composition:
$(c_1 \boxplus_i c_2) \boxplus_i c_3 = c_1 \boxplus_i (c_2 \boxplus_i c_3)$. -/
theorem cubeCompose_assoc {X : Type*} {n : ℕ} (i : Fin n) (c₁ c₂ c₃ : Cube n → X) :
    cubeCompose i (cubeCompose i c₁ c₂) c₃ = cubeCompose i c₁ (cubeCompose i c₂ c₃) :=
  funext fun v ↦ by by_cases h : v i = 0 <;> simp [cubeCompose, h]

/-! ### Section 12: Face equivalence $\thickapprox_i$ and quotient class composition -/

/-- Two $n$-cubes $c_1, c_2 : \{0,1\}^n \to X$ are $i$-face equivalent ($c_1 \thickapprox_i c_2$)
in `C` if they appear as the lower and upper $i$-th faces of a cube $d \in C^{n+1}(X)$. -/
def FaceEquiv {X : Type*} (C : CubeStructure X) {n : ℕ} (i : Fin (n + 1))
    (c₁ c₂ : Cube n → X) : Prop :=
  ∃ d ∈ C.cubes (n + 1), c₁ = d ∘ faceEmbed i 0 ∧ c₂ = d ∘ faceEmbed i 1
theorem faceEquiv_def {X : Type*} (C : CubeStructure X) {n : ℕ} (i : Fin (n + 1))
    (c₁ c₂ : Cube n → X) :
    FaceEquiv C i c₁ c₂ ↔
      ∃ d ∈ C.cubes (n + 1), c₁ = d ∘ faceEmbed i 0 ∧ c₂ = d ∘ faceEmbed i 1 := Iff.rfl

/-- In a groupspace, $c_1 \thickapprox_i c_2$ implies $c_1 \in C^n(X)$. -/
theorem FaceEquiv.mem_cubes_left {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} {i : Fin (n + 1)} {c₁ c₂ : Cube n → X} (h : FaceEquiv C i c₁ c₂) :
    c₁ ∈ C.cubes n := by
  obtain ⟨d, hd, rfl, _⟩ := h; exact hC.presheaf (isGroupspaceCubeMorphism_faceEmbed i 0) hd

/-- In a groupspace, $c_1 \thickapprox_i c_2$ implies $c_2 \in C^n(X)$. -/
theorem FaceEquiv.mem_cubes_right {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} {i : Fin (n + 1)} {c₁ c₂ : Cube n → X} (h : FaceEquiv C i c₁ c₂) :
    c₂ ∈ C.cubes n := by
  obtain ⟨d, hd, _, rfl⟩ := h; exact hC.presheaf (isGroupspaceCubeMorphism_faceEmbed i 1) hd

private lemma cubeReflect_comp_faceEmbed {n : ℕ} (i : Fin (n + 1)) (b : Fin 2) :
    cubeReflect i ∘ faceEmbed i b = faceEmbed i (bitFlip b) := by
  funext x r
  by_cases hri : r = i
  · rw [hri]; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; simp [hri]

/-- Reflexivity of $\thickapprox_i$ on cubes $c \in C^n(X)$ in a groupspace. -/
theorem IsGroupspace.faceEquiv_refl {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} (i : Fin (n + 1)) {c : Cube n → X} (hc : c ∈ C.cubes n) :
    FaceEquiv C i c c :=
  ⟨c ∘ Fin.removeNth i, hC.presheaf (isGroupspaceCubeMorphism_removeNth i) hc,
    funext fun x ↦ by simp [removeNth_faceEmbed],
    funext fun x ↦ by simp [removeNth_faceEmbed]⟩

/-- Symmetry of $\thickapprox_i$ in a groupspace. -/
theorem IsGroupspace.faceEquiv_symm {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} {i : Fin (n + 1)} {c₁ c₂ : Cube n → X} (h : FaceEquiv C i c₁ c₂) :
    FaceEquiv C i c₂ c₁ := by
  obtain ⟨d, hd, rfl, rfl⟩ := h
  exact ⟨d ∘ cubeReflect i, hC.presheaf (isGroupspaceCubeMorphism_cubeReflect i) hd,
    by rw [Function.comp_assoc, cubeReflect_comp_faceEmbed, bitFlip_zero],
    by rw [Function.comp_assoc, cubeReflect_comp_faceEmbed, bitFlip_one]⟩

/-- Transitivity of $\thickapprox_i$ in a groupspace via face gluing. -/
theorem IsGroupspace.faceEquiv_trans {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} {i : Fin (n + 1)} {c₁ c₂ c₃ : Cube n → X}
    (h₁₂ : FaceEquiv C i c₁ c₂) (h₂₃ : FaceEquiv C i c₂ c₃) :
    FaceEquiv C i c₁ c₃ := by
  obtain ⟨d₁, hd₁, rfl, hc₂⟩ := h₁₂; obtain ⟨d₂, hd₂, hc₂', rfl⟩ := h₂₃
  have hcomp : AreComposable i d₁ d₂ :=
    (areComposable_succ_iff_faceEmbed i d₁ d₂).mpr (hc₂.symm.trans hc₂')
  exact ⟨cubeCompose i d₁ d₂, hC.cubeCompose_mem_cubes i hd₁ hd₂ hcomp,
    (cubeCompose_comp_faceEmbed_zero i d₁ d₂).symm,
    (cubeCompose_comp_faceEmbed_one i d₁ d₂).symm⟩

/-- Restriction of the $i$-th face equivalence relation $\thickapprox_i$ to the cube subtype
$C^n(X)$. -/
def FaceEquivSub {X : Type*} (C : CubeStructure X) {n : ℕ} (i : Fin (n + 1))
    (c₁ c₂ : C.cubes n) : Prop :=
  FaceEquiv C i c₁.1 c₂.1
theorem faceEquivSub_def {X : Type*} (C : CubeStructure X) {n : ℕ} (i : Fin (n + 1))
    (c₁ c₂ : C.cubes n) :
    FaceEquivSub C i c₁ c₂ ↔ FaceEquiv C i c₁.1 c₂.1 := Iff.rfl

/-- In a groupspace, $\thickapprox_i$ is an equivalence relation on $C^n(X)$. -/
theorem IsGroupspace.equivalence_faceEquivSub {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {n : ℕ} (i : Fin (n + 1)) :
    Equivalence (FaceEquivSub C i) where
  refl c := hC.faceEquiv_refl i c.2
  symm h := hC.faceEquiv_symm h
  trans h₁₂ h₂₃ := hC.faceEquiv_trans h₁₂ h₂₃

/-- The setoid on $C^n(X)$ induced by the $i$-th face equivalence relation $\thickapprox_i$. -/
def faceEquivSetoid {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) (n : ℕ)
    (i : Fin (n + 1)) : Setoid (C.cubes n) :=
  ⟨FaceEquivSub C i, hC.equivalence_faceEquivSub i⟩

/-- The quotient set $C^n(X) / \thickapprox_i$ of $n$-cubes modulo $i$-th face equivalence. -/
def FaceQuotient {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) (n : ℕ)
    (i : Fin (n + 1)) : Type _ :=
  Quotient (faceEquivSetoid hC n i)

/-- Two cubes in $C^n(X)$ represent the same class in `FaceQuotient` if and only if they satisfy
`FaceEquiv C i`. -/
@[simp]
theorem faceQuotient_mk_eq_iff {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} (i : Fin (n + 1)) (c₁ c₂ : C.cubes n) :
    (Quotient.mk (faceEquivSetoid hC n i) c₁ : FaceQuotient hC n i) =
      Quotient.mk (faceEquivSetoid hC n i) c₂ ↔ FaceEquiv C i c₁.1 c₂.1 :=
  Quotient.eq

private lemma faceEmbed_update {n : ℕ} (i : Fin (n + 1)) (j : Fin n) (b c : Fin 2) (x : Cube n) :
    faceEmbed i b (Function.update x j c) =
      Function.update (faceEmbed i b x) (i.succAbove j) c := by
  funext r
  by_cases hri : r = i
  · rw [hri, faceEmbed_apply_self, Function.update_of_ne (succAbove_ne_self i j).symm,
      faceEmbed_apply_self]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
    rw [faceEmbed_apply_succAbove]
    by_cases hkj : k = j
    · rw [hkj]; simp
    · have hsa_ne : i.succAbove k ≠ i.succAbove j := fun h ↦ hkj (Fin.succAbove_right_injective h)
      rw [Function.update_of_ne hkj, Function.update_of_ne hsa_ne, faceEmbed_apply_succAbove]

/-- Compatibility of cube composition with $\thickapprox_i$: if $c_1, c_2$ and $c_1', c_2'$ are
$j$-composable pairs in $C^n(X)$ with $c_1 \thickapprox_i c_1'$ and $c_2 \thickapprox_i c_2'$, then
$c_1 \boxplus_j c_2 \thickapprox_i c_1' \boxplus_j c_2'$. -/
theorem IsGroupspace.faceEquiv_cubeCompose {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {n : ℕ} (i : Fin (n + 1)) (j : Fin n)
    {c₁ c₂ c₁' c₂' : Cube n → X}
    (h₁₂ : AreComposable j c₁ c₂) (h₁₂' : AreComposable j c₁' c₂')
    (heq₁ : FaceEquiv C i c₁ c₁') (heq₂ : FaceEquiv C i c₂ c₂') :
    FaceEquiv C i (cubeCompose j c₁ c₂) (cubeCompose j c₁' c₂') := by
  obtain ⟨d₁, hd₁, hc₁, hc₁'⟩ := heq₁; obtain ⟨d₂, hd₂, hc₂, hc₂'⟩ := heq₂
  let j' : Fin (n + 1) := i.succAbove j
  have hd_comp : AreComposable j' d₁ d₂ := by
    intro v
    have hv : v = faceEmbed i (v i) (i.removeNth v) := (i.insertNth_self_removeNth v).symm
    let x : Cube n := i.removeNth v
    have hupd1 : Function.update v j' 1 = faceEmbed i (v i) (Function.update x j 1) := by
      conv_lhs => rw [hv]
      exact (faceEmbed_update i j (v i) 1 x).symm
    have hupd0 : Function.update v j' 0 = faceEmbed i (v i) (Function.update x j 0) := by
      conv_lhs => rw [hv]
      exact (faceEmbed_update i j (v i) 0 x).symm
    rw [hupd1, hupd0]
    rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with hvi0 | hvi1
    · rw [hvi0]
      exact (congrFun hc₁ _).symm.trans ((h₁₂ x).trans (congrFun hc₂ _))
    · rw [hvi1]
      exact (congrFun hc₁' _).symm.trans ((h₁₂' x).trans (congrFun hc₂' _))
  refine ⟨cubeCompose j' d₁ d₂, hC.cubeCompose_mem_cubes j' hd₁ hd₂ hd_comp, ?_, ?_⟩
  · exact funext fun x ↦ by
      simp only [Function.comp_apply, cubeCompose_apply, j', faceEmbed_apply_succAbove, hc₁, hc₂]
  · exact funext fun x ↦ by
      simp only [Function.comp_apply, cubeCompose_apply, j', faceEmbed_apply_succAbove, hc₁', hc₂']

/-- Subtype version of `IsGroupspace.faceEquiv_cubeCompose` on $C^n(X)$. -/
theorem IsGroupspace.faceEquivSub_cubeCompose {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {n : ℕ} (i : Fin (n + 1)) (j : Fin n)
    {c₁ c₂ c₁' c₂' : C.cubes n}
    (h₁₂ : AreComposable j c₁.1 c₂.1) (h₁₂' : AreComposable j c₁'.1 c₂'.1)
    (heq₁ : FaceEquivSub C i c₁ c₁') (heq₂ : FaceEquivSub C i c₂ c₂') :
    FaceEquivSub C i
      ⟨cubeCompose j c₁.1 c₂.1, hC.cubeCompose_mem_cubes j c₁.2 c₂.2 h₁₂⟩
      ⟨cubeCompose j c₁'.1 c₂'.1, hC.cubeCompose_mem_cubes j c₁'.2 c₂'.2 h₁₂'⟩ :=
  hC.faceEquiv_cubeCompose i j h₁₂ h₁₂' heq₁ heq₂

/-- Two equivalence classes $A, B \in C^n(X) / \thickapprox_i$ are $j$-composable if they admit
$j$-composable cube representatives $c_1 \in A$ and $c_2 \in B$. -/
def AreClassComposable {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} (i : Fin (n + 1)) (j : Fin n) (A B : FaceQuotient hC n i) : Prop :=
  ∃ c₁ c₂ : C.cubes n,
    (Quotient.mk (faceEquivSetoid hC n i) c₁ : FaceQuotient hC n i) = A ∧
    (Quotient.mk (faceEquivSetoid hC n i) c₂ : FaceQuotient hC n i) = B ∧
    AreComposable j c₁.1 c₂.1
theorem areClassComposable_def {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} (i : Fin (n + 1)) (j : Fin n) (A B : FaceQuotient hC n i) :
    AreClassComposable hC i j A B ↔
      ∃ c₁ c₂ : C.cubes n,
        (Quotient.mk (faceEquivSetoid hC n i) c₁ : FaceQuotient hC n i) = A ∧
        (Quotient.mk (faceEquivSetoid hC n i) c₂ : FaceQuotient hC n i) = B ∧
        AreComposable j c₁.1 c₂.1 := Iff.rfl

/-- Composable cube representatives witness `AreClassComposable` for their
$\thickapprox_i$-classes. -/
theorem AreComposable.areClassComposable {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} (i : Fin (n + 1)) {j : Fin n} {c₁ c₂ : C.cubes n}
    (h : AreComposable j c₁.1 c₂.1) :
    AreClassComposable hC i j
      (Quotient.mk (faceEquivSetoid hC n i) c₁)
      (Quotient.mk (faceEquivSetoid hC n i) c₂) :=
  ⟨c₁, c₂, rfl, rfl, h⟩

/-- Induced $j$-composition $A \boxplus_j B \in C^n(X) / \thickapprox_i$ of $j$-composable
equivalence classes $A$ and $B$. -/
noncomputable def classCompose {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} {i : Fin (n + 1)} (j : Fin n) (A B : FaceQuotient hC n i)
    (h : AreClassComposable hC i j A B) : FaceQuotient hC n i :=
  let c₁ := h.choose
  let c₂ := h.choose_spec.choose
  Quotient.mk (faceEquivSetoid hC n i)
    ⟨cubeCompose j c₁.1 c₂.1,
      hC.cubeCompose_mem_cubes j c₁.2 c₂.2 h.choose_spec.choose_spec.2.2⟩

/-- Well-definedness of `classCompose` on arbitrary $j$-composable representatives $c_1 \in A$ and
$c_2 \in B$. -/
theorem classCompose_eq_of_rep {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} {i : Fin (n + 1)} (j : Fin n) {A B : FaceQuotient hC n i}
    (h : AreClassComposable hC i j A B) {c₁ c₂ : C.cubes n}
    (hA : (Quotient.mk (faceEquivSetoid hC n i) c₁ : FaceQuotient hC n i) = A)
    (hB : (Quotient.mk (faceEquivSetoid hC n i) c₂ : FaceQuotient hC n i) = B)
    (hc₁₂ : AreComposable j c₁.1 c₂.1) :
    classCompose hC j A B h =
      Quotient.mk (faceEquivSetoid hC n i)
        ⟨cubeCompose j c₁.1 c₂.1, hC.cubeCompose_mem_cubes j c₁.2 c₂.2 hc₁₂⟩ := by
  let c₁' := h.choose; let c₂' := h.choose_spec.choose
  obtain ⟨hA', hB', hc₁₂'⟩ := h.choose_spec.choose_spec
  have heq₁ : FaceEquiv C i c₁'.1 c₁.1 :=
    (faceQuotient_mk_eq_iff hC i c₁' c₁).mp (hA'.trans hA.symm)
  have heq₂ : FaceEquiv C i c₂'.1 c₂.1 :=
    (faceQuotient_mk_eq_iff hC i c₂' c₂).mp (hB'.trans hB.symm)
  exact Quotient.sound (hC.faceEquivSub_cubeCompose i j hc₁₂' hc₁₂ heq₁ heq₂)

/-- Well-definedness of `classCompose` on quotient classes $\llbracket c_1 \rrbracket$ and
$\llbracket c_2 \rrbracket$: the result equals $\llbracket c_1 \boxplus_j c_2 \rrbracket$
independently of the chosen composable representatives. -/
theorem classCompose_mk_eq {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} {i : Fin (n + 1)} (j : Fin n) (c₁ c₂ : C.cubes n)
    (hc₁₂ : AreComposable j c₁.1 c₂.1)
    (h : AreClassComposable hC i j
      (Quotient.mk (faceEquivSetoid hC n i) c₁)
      (Quotient.mk (faceEquivSetoid hC n i) c₂)) :
    classCompose hC j
      (Quotient.mk (faceEquivSetoid hC n i) c₁)
      (Quotient.mk (faceEquivSetoid hC n i) c₂) h =
    Quotient.mk (faceEquivSetoid hC n i)
      ⟨cubeCompose j c₁.1 c₂.1, hC.cubeCompose_mem_cubes j c₁.2 c₂.2 hc₁₂⟩ :=
  classCompose_eq_of_rep hC j h rfl rfl hc₁₂

/-- Associativity of `classCompose` witnessed by composable representatives $c_1 \in A$,
$c_2 \in B$, and $c_3 \in D$. -/
theorem classCompose_assoc_of_rep {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} {i : Fin (n + 1)} (j : Fin n) {A B D : FaceQuotient hC n i}
    {c₁ c₂ c₃ : C.cubes n}
    (hA : (Quotient.mk (faceEquivSetoid hC n i) c₁ : FaceQuotient hC n i) = A)
    (hB : (Quotient.mk (faceEquivSetoid hC n i) c₂ : FaceQuotient hC n i) = B)
    (hD : (Quotient.mk (faceEquivSetoid hC n i) c₃ : FaceQuotient hC n i) = D)
    (h₁₂ : AreComposable j c₁.1 c₂.1) (h₂₃ : AreComposable j c₂.1 c₃.1)
    (hAB : AreClassComposable hC i j A B)
    (hBC : AreClassComposable hC i j B D)
    (hAB_D : AreClassComposable hC i j (classCompose hC j A B hAB) D)
    (hA_BC : AreClassComposable hC i j A (classCompose hC j B D hBC)) :
    classCompose hC j (classCompose hC j A B hAB) D hAB_D =
      classCompose hC j A (classCompose hC j B D hBC) hA_BC := by
  have hAB_eq := classCompose_eq_of_rep hC j hAB hA hB h₁₂
  have hBC_eq := classCompose_eq_of_rep hC j hBC hB hD h₂₃
  have h_lhs := classCompose_eq_of_rep hC j hAB_D hAB_eq.symm hD h₂₃.cubeCompose_left
  have h_rhs := classCompose_eq_of_rep hC j hA_BC hA hBC_eq.symm h₁₂.cubeCompose_right
  rw [h_lhs, h_rhs]
  exact congrArg (Quotient.mk (faceEquivSetoid hC n i))
    (Subtype.ext (cubeCompose_assoc j c₁.1 c₂.1 c₃.1))

end Papers.arxiv_2407_07815
