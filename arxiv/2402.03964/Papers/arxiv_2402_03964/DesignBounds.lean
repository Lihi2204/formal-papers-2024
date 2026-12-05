module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Subhamoy Maitra, Somjit Roy,
   "Almost Perfect Mutually Unbiased Bases that are Sparse", arXiv:2402.03964 (v1),
   https://arxiv.org/abs/2402.03964v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.BlockDesign.ResolvableTriple
public import PaperLib.Combinatorics.BlockDesign.TDesign

/-!
# Combinatorial Block Designs, Resolvable Block Designs, and $\mathcal{T}(d, k, \mu)$ Bounds

Formalizes the combinatorial design definitions from Section 2 and the extremal set-family and
resolvable block design (RBD) parameter bounds (Lemmas 1 and 2) from Section 3 of
`arXiv:2402.03964v1` under standard Lean axioms, stated on canonical `BlockDesign.IsParallelClass`,
`BlockDesign.IsResolution`, `BlockDesign.IsResolvable`, and `Finset.IsTDesign` carriers.

## Main declarations

- **Simple block designs & RBDs**:
  `Papers.arxiv_2402_03964.IsSimpleBlockDesign`,
  `Papers.arxiv_2402_03964.IsGeneralRBD`,
  `Papers.arxiv_2402_03964.IsUniformRBD`,
  `Papers.arxiv_2402_03964.IsExactInterRBD`,
  `Papers.arxiv_2402_03964.IsUniformRBD.isResolution_biUnion`,
  `Papers.arxiv_2402_03964.IsUniformRBD.isResolvable_biUnion`.
- **Bounded-intersection families & $\mathcal{T}(d, k, \mu)$**:
  `Papers.arxiv_2402_03964.IsBoundedInterFamily`,
  `Papers.arxiv_2402_03964.maxBoundedInterFamilySize`,
  `Papers.arxiv_2402_03964.maxBoundedInterFamilySize_zero`,
  `Papers.arxiv_2402_03964.maxBoundedInterFamilySize_sub_one`,
  `Papers.arxiv_2402_03964.maxBoundedInterFamilySize_le_choose_div`,
  `Papers.arxiv_2402_03964.choose_div_eq_factorial_div`,
  `Papers.arxiv_2402_03964.maxBoundedInterFamilySize_eq_of_isTDesign`.
- **Uniform RBD parameter bounds**:
  `Papers.arxiv_2402_03964.IsUniformRBD.card_block_le_mul`,
  `Papers.arxiv_2402_03964.IsUniformRBD.card_classes_le_maxBoundedInterFamilySize`,
  `Papers.arxiv_2402_03964.IsUniformRBD.card_classes_le_of_mu_eq_one`,
  `Papers.arxiv_2402_03964.resolutionMaxInter`,
  `Papers.arxiv_2402_03964.resolution_maxInter_bounds`.

## Source correspondence

- `main.tex` (`arXiv:2402.03964v1`):
  - Section 2, Definitions 3–5 (, lines 154–173):
    `IsSimpleBlockDesign`, `Finset.IsTDesign`, `BlockDesign.IsParallelClass`,
    `BlockDesign.IsResolution`, `IsGeneralRBD`, `IsUniformRBD`, `IsExactInterRBD`.
  - Section 3, Definition 6 (lines 185–190):
    `IsBoundedInterFamily`, `maxBoundedInterFamilySize`, `maxBoundedInterFamilySize_zero`,
    `maxBoundedInterFamilySize_sub_one`.
  - Section 3, Lemma 1 (, lines 192–202):
    `IsBoundedInterFamily.card_mul_choose_le`, `maxBoundedInterFamilySize_le_choose_div`,
    `choose_div_eq_factorial_div`, `maxBoundedInterFamilySize_eq_of_isTDesign`.
  - Section 3, Lemma 2 (, lines 207–217):
    `IsUniformRBD.card_block_le_mul`, `IsUniformRBD.card_classes_le_maxBoundedInterFamilySize`,
    `IsUniformRBD.card_classes_le_of_mu_eq_one`, `resolution_maxInter_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_03964

open Finset BlockDesign

/-! ### 1. Simple Combinatorial Block Designs and Resolvable Block Designs -/

section RBDDefs

variable {ι X : Type*}

/-- A finite set `A : Finset (Finset X)` of subsets of `X` is a *simple combinatorial block design*
if every block `b ∈ A` is non-empty (with no repeated blocks since `A` is a `Finset`). -/
def IsSimpleBlockDesign (A : Finset (Finset X)) : Prop :=
  ∀ b ∈ A, b.Nonempty

lemma isSimpleBlockDesign_def (A : Finset (Finset X)) :
    IsSimpleBlockDesign A ↔ ∀ b ∈ A, b.Nonempty := Iff.rfl

@[simp, grind =]
lemma isSimpleBlockDesign_iff {A : Finset (Finset X)} :
    IsSimpleBlockDesign A ↔ ∀ b ∈ A, b.Nonempty := Iff.rfl

/-- Every `t-(d, k, λ)` design with `0 < k` is a simple combinatorial block design. -/
lemma isSimpleBlockDesign_of_isTDesign [Fintype X] {t d k l : ℕ} {B : Finset (Finset X)}
    (hB : B.IsTDesign t d k l) (hk : 0 < k) : IsSimpleBlockDesign B := by
  rw [isSimpleBlockDesign_iff]
  intro b hb
  exact Finset.card_pos.mp (hB.card_block hb ▸ hk)

/-- An indexed family `P : ι → Finset (Finset X)` of block families on `X` is a *general resolvable
block design* with cross-class intersection bound `μ : ℕ` if every `P l` is a parallel class on `X`
and any two blocks `b₁ ∈ P l` and `b₂ ∈ P m` from distinct parallel classes `l ≠ m` intersect in at
most `μ` points. -/
def IsGeneralRBD (μ : ℕ) (P : ι → Finset (Finset X)) : Prop :=
  (∀ l : ι, IsParallelClass (P l)) ∧
    ∀ l m : ι, l ≠ m → ∀ b₁ ∈ P l, ∀ b₂ ∈ P m, (by classical exact #(b₁ ∩ b₂)) ≤ μ

lemma isGeneralRBD_def (μ : ℕ) (P : ι → Finset (Finset X)) :
    IsGeneralRBD μ P ↔
      (∀ l : ι, IsParallelClass (P l)) ∧
        ∀ l m : ι, l ≠ m → ∀ b₁ ∈ P l, ∀ b₂ ∈ P m,
          (by classical exact #(b₁ ∩ b₂)) ≤ μ := Iff.rfl

@[simp, grind =]
lemma isGeneralRBD_iff [DecidableEq X] {μ : ℕ} {P : ι → Finset (Finset X)} :
    IsGeneralRBD μ P ↔
      (∀ l : ι, IsParallelClass (P l)) ∧
        ∀ l m : ι, l ≠ m → ∀ b₁ ∈ P l, ∀ b₂ ∈ P m, #(b₁ ∩ b₂) ≤ μ := by
  rw [isGeneralRBD_def]; congr!

/-- Every class `P l` of a general RBD is a parallel class. -/
lemma IsGeneralRBD.isParallelClass {μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsGeneralRBD μ P) (l : ι) : IsParallelClass (P l) := by
  rw [isGeneralRBD_def] at h; exact h.1 l

/-- Blocks from distinct parallel classes of a general RBD intersect in at most `μ` points. -/
lemma IsGeneralRBD.card_inter_le [DecidableEq X] {μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsGeneralRBD μ P) {l m : ι} (hlm : l ≠ m) {b₁ b₂ : Finset X}
    (hb₁ : b₁ ∈ P l) (hb₂ : b₂ ∈ P m) : #(b₁ ∩ b₂) ≤ μ :=
  (isGeneralRBD_iff.mp h).2 l m hlm b₁ hb₁ b₂ hb₂

/-- The union of all parallel classes of a general RBD on a finite index set is a simple block
design. -/
lemma IsGeneralRBD.isSimpleBlockDesign_biUnion [Fintype ι] [DecidableEq X] {μ : ℕ}
    {P : ι → Finset (Finset X)} (h : IsGeneralRBD μ P) :
    IsSimpleBlockDesign (Finset.univ.biUnion P) := by
  rw [isSimpleBlockDesign_iff]
  intro b hb
  rcases Finset.mem_biUnion.mp hb with ⟨l, -, hbl⟩
  exact ((isParallelClass_iff.mp (h.isParallelClass l)).1 b hbl)

/-- An indexed family `P : ι → Finset (Finset X)` is a *uniform resolvable block design* with block
size `k`, class size `s`, and cross-class intersection bound `μ` if `P` is a general RBD with bound
`μ`, every parallel class `P l` has `s` blocks, and every block `b ∈ P l` has size `k`. -/
def IsUniformRBD (k s μ : ℕ) (P : ι → Finset (Finset X)) : Prop :=
  IsGeneralRBD μ P ∧ (∀ l : ι, #(P l) = s) ∧ ∀ l : ι, ∀ b ∈ P l, #b = k

lemma isUniformRBD_def (k s μ : ℕ) (P : ι → Finset (Finset X)) :
    IsUniformRBD k s μ P ↔
      IsGeneralRBD μ P ∧ (∀ l : ι, #(P l) = s) ∧ ∀ l : ι, ∀ b ∈ P l, #b = k := Iff.rfl

@[simp, grind =]
lemma isUniformRBD_iff {k s μ : ℕ} {P : ι → Finset (Finset X)} :
    IsUniformRBD k s μ P ↔
      IsGeneralRBD μ P ∧ (∀ l : ι, #(P l) = s) ∧ ∀ l : ι, ∀ b ∈ P l, #b = k := Iff.rfl

/-- Underlying `IsGeneralRBD` of a uniform RBD. -/
lemma IsUniformRBD.isGeneralRBD {k s μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsUniformRBD k s μ P) : IsGeneralRBD μ P :=
  (isUniformRBD_iff.mp h).1

/-- Every class `P l` of a uniform RBD is a parallel class. -/
lemma IsUniformRBD.isParallelClass {k s μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsUniformRBD k s μ P) (l : ι) : IsParallelClass (P l) :=
  h.isGeneralRBD.isParallelClass l

/-- Every parallel class `P l` of a uniform RBD has `s` blocks. -/
lemma IsUniformRBD.card_class {k s μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsUniformRBD k s μ P) (l : ι) : #(P l) = s :=
  (isUniformRBD_iff.mp h).2.1 l

/-- Every block `b ∈ P l` of a uniform RBD has size `k`. -/
lemma IsUniformRBD.card_block {k s μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsUniformRBD k s μ P) {l : ι} {b : Finset X} (hb : b ∈ P l) : #b = k :=
  (isUniformRBD_iff.mp h).2.2 l b hb

/-- Blocks from distinct parallel classes of a uniform RBD intersect in at most `μ` points. -/
lemma IsUniformRBD.card_inter_le [DecidableEq X] {k s μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsUniformRBD k s μ P) {l m : ι} (hlm : l ≠ m) {b₁ b₂ : Finset X}
    (hb₁ : b₁ ∈ P l) (hb₂ : b₂ ∈ P m) : #(b₁ ∩ b₂) ≤ μ :=
  h.isGeneralRBD.card_inter_le hlm hb₁ hb₂

/-- Transporting a uniform RBD along an equivalence `e : X ≃ Y` preserves its parameters. -/
lemma IsUniformRBD.map {Y : Type*} (e : X ≃ Y) {k s μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsUniformRBD k s μ P) :
    IsUniformRBD k s μ (fun l ↦ (P l).map e.finsetCongr.toEmbedding) := by
  classical
  rw [isUniformRBD_iff]
  refine ⟨?_, fun l ↦ (Finset.card_map _).trans (h.card_class l), fun l b' hb' ↦ ?_⟩
  · rw [isGeneralRBD_iff]
    refine ⟨fun l ↦ (h.isParallelClass l).map e, fun l m hlm b₁' hb₁' b₂' hb₂' ↦ ?_⟩
    rcases Finset.mem_map.mp hb₁' with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_map.mp hb₂' with ⟨b₂, hb₂, rfl⟩
    rw [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply,
      ← Finset.map_inter, Finset.card_map]
    exact h.card_inter_le hlm hb₁ hb₂
  · rcases Finset.mem_map.mp hb' with ⟨b, hb, rfl⟩
    simpa [Equiv.finsetCongr_apply] using h.card_block hb

/-- In a uniform RBD on a finite ground type `X` having at least one parallel class `l : ι`, the
ground cardinality satisfies `Fintype.card X = k * s`. -/
theorem IsUniformRBD.card_ground_eq [Fintype X] {k s μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsUniformRBD k s μ P) (l : ι) : Fintype.card X = k * s := by
  rw [(h.isParallelClass l).card_ground_eq_mul (fun b hb ↦ h.card_block hb), h.card_class l]

/-- In a uniform RBD with `μ < k`, distinct parallel classes `P l` and `P m` (`l ≠ m`) share no
blocks. -/
theorem IsUniformRBD.disjoint_classes_of_lt {k s μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsUniformRBD k s μ P) (hμk : μ < k) {l m : ι} (hlm : l ≠ m) :
    Disjoint (P l) (P m) := by
  classical
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  have hinter := h.card_inter_le hlm hb₁ hb₂
  rw [Finset.inter_self, h.card_block hb₁] at hinter
  omega

/-- In a uniform RBD with `μ < k` and `0 < s`, the parallel-class assignment `P` is injective. -/
theorem IsUniformRBD.injective_of_lt {k s μ : ℕ} {P : ι → Finset (Finset X)}
    (h : IsUniformRBD k s μ P) (hμk : μ < k) (hs : 0 < s) :
    Function.Injective P := by
  intro l m hlm_eq
  by_contra hlm
  have hdisj := h.disjoint_classes_of_lt hμk hlm
  rw [hlm_eq, disjoint_self, Finset.bot_eq_empty] at hdisj
  have hcard := h.card_class m
  rw [hdisj, Finset.card_empty] at hcard
  omega

/-- When `μ < k`, `0 < s`, and `ι` is non-empty and finite, a uniform RBD `P` induces a canonical
`BlockDesign.IsResolution` of the simple block set `Finset.univ.biUnion P` into `Fintype.card ι`
parallel classes. -/
theorem IsUniformRBD.isResolution_biUnion [Fintype ι] [Nonempty ι] [DecidableEq X] {k s μ : ℕ}
    {P : ι → Finset (Finset X)} (h : IsUniformRBD k s μ P) (hμk : μ < k) (hs : 0 < s) :
    IsResolution (Finset.univ.biUnion P) (Finset.univ.image P) ∧
      #(Finset.univ.image P) = Fintype.card ι := by
  have hinj := h.injective_of_lt hμk hs
  refine ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩
  rw [isResolution_iff_forall]
  refine ⟨Finset.univ_nonempty.image P, ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨l, -, rfl⟩
    exact h.isParallelClass l
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨l, -, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨m, -, rfl⟩
    exact h.disjoint_classes_of_lt hμk (fun hEq ↦ hne (congr_arg P hEq))
  · intro C hC b hb
    rcases Finset.mem_image.mp hC with ⟨l, -, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hb⟩
  · intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨l, hl, hbl⟩
    exact ⟨P l, Finset.mem_image_of_mem P hl, hbl⟩

/-- Under `μ < k`, `0 < s`, and `[Nonempty ι]`, the union of classes of a uniform RBD satisfies
`BlockDesign.IsResolvable`. -/
theorem IsUniformRBD.isResolvable_biUnion [Fintype ι] [Nonempty ι] [DecidableEq X] {k s μ : ℕ}
    {P : ι → Finset (Finset X)} (h : IsUniformRBD k s μ P) (hμk : μ < k) (hs : 0 < s) :
    IsResolvable (Finset.univ.biUnion P) :=
  isResolvable_iff.mpr ⟨Finset.univ.image P, (h.isResolution_biUnion hμk hs).1⟩

/-- An indexed family `P : ι → Finset (Finset X)` is an *exact-intersection resolvable block design*
with block size `k` and class size `s` if every `P l` is a parallel class of `s` blocks of size `k`
and any two blocks from distinct parallel classes intersect in `1` point. -/
def IsExactInterRBD (k s : ℕ) (P : ι → Finset (Finset X)) : Prop :=
  (∀ l : ι, IsParallelClass (P l)) ∧ (∀ l : ι, #(P l) = s) ∧ (∀ l : ι, ∀ b ∈ P l, #b = k) ∧
    ∀ l m : ι, l ≠ m → ∀ b₁ ∈ P l, ∀ b₂ ∈ P m, (by classical exact #(b₁ ∩ b₂)) = 1

lemma isExactInterRBD_def (k s : ℕ) (P : ι → Finset (Finset X)) :
    IsExactInterRBD k s P ↔
      (∀ l : ι, IsParallelClass (P l)) ∧ (∀ l : ι, #(P l) = s) ∧
        (∀ l : ι, ∀ b ∈ P l, #b = k) ∧
          ∀ l m : ι, l ≠ m → ∀ b₁ ∈ P l, ∀ b₂ ∈ P m,
            (by classical exact #(b₁ ∩ b₂)) = 1 := Iff.rfl

@[simp, grind =]
lemma isExactInterRBD_iff [DecidableEq X] {k s : ℕ} {P : ι → Finset (Finset X)} :
    IsExactInterRBD k s P ↔
      (∀ l : ι, IsParallelClass (P l)) ∧ (∀ l : ι, #(P l) = s) ∧
        (∀ l : ι, ∀ b ∈ P l, #b = k) ∧
          ∀ l m : ι, l ≠ m → ∀ b₁ ∈ P l, ∀ b₂ ∈ P m, #(b₁ ∩ b₂) = 1 := by
  rw [isExactInterRBD_def]; congr!

/-- Every exact-intersection RBD is a uniform RBD with intersection bound `μ = 1`. -/
lemma IsExactInterRBD.isUniformRBD {k s : ℕ} {P : ι → Finset (Finset X)}
    (h : IsExactInterRBD k s P) : IsUniformRBD k s 1 P := by
  rw [isExactInterRBD_def] at h
  rw [isUniformRBD_def, isGeneralRBD_def]
  exact ⟨⟨h.1, fun l m hlm b₁ hb₁ b₂ hb₂ ↦ (h.2.2.2 l m hlm b₁ hb₁ b₂ hb₂).le⟩, h.2.1, h.2.2.1⟩

/-- Any two blocks from distinct parallel classes of an exact-intersection RBD meet in `1` point. -/
lemma IsExactInterRBD.card_inter_eq_one [DecidableEq X] {k s : ℕ} {P : ι → Finset (Finset X)}
    (h : IsExactInterRBD k s P) {l m : ι} (hlm : l ≠ m) {b₁ b₂ : Finset X}
    (hb₁ : b₁ ∈ P l) (hb₂ : b₂ ∈ P m) : #(b₁ ∩ b₂) = 1 :=
  (isExactInterRBD_iff.mp h).2.2.2 l m hlm b₁ hb₁ b₂ hb₂

/-- Transporting an exact-intersection RBD along `e : X ≃ Y` preserves its parameters. -/
lemma IsExactInterRBD.map {Y : Type*} (e : X ≃ Y) {k s : ℕ} {P : ι → Finset (Finset X)}
    (h : IsExactInterRBD k s P) :
    IsExactInterRBD k s (fun l ↦ (P l).map e.finsetCongr.toEmbedding) := by
  classical
  have hu := h.isUniformRBD.map e
  rw [isExactInterRBD_iff]
  refine ⟨fun l ↦ hu.isParallelClass l, fun l ↦ hu.card_class l,
    fun l b hb ↦ hu.card_block hb, fun l m hlm b₁' hb₁' b₂' hb₂' ↦ ?_⟩
  rcases Finset.mem_map.mp hb₁' with ⟨b₁, hb₁, rfl⟩
  rcases Finset.mem_map.mp hb₂' with ⟨b₂, hb₂, rfl⟩
  rw [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply,
    ← Finset.map_inter, Finset.card_map]
  exact h.card_inter_eq_one hlm hb₁ hb₂

end RBDDefs

/-! ### 2. Bounded-Intersection Set Families and $\mathcal{T}(d, k, \mu)$ -/

section BoundedInterFamily

variable {X Y : Type*}

/-- A finite family `B : Finset (Finset X)` of subsets of `X` is a *bounded-intersection uniform
family* with block size `k` and pairwise intersection bound `μ` if every block `b ∈ B` has size `k`
and any two distinct blocks `b₁, b₂ ∈ B` intersect in at most `μ` points. -/
def IsBoundedInterFamily (k μ : ℕ) (B : Finset (Finset X)) : Prop :=
  (∀ b ∈ B, #b = k) ∧
    ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → (by classical exact #(b₁ ∩ b₂)) ≤ μ

lemma isBoundedInterFamily_def (k μ : ℕ) (B : Finset (Finset X)) :
    IsBoundedInterFamily k μ B ↔
      (∀ b ∈ B, #b = k) ∧
        ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → (by classical exact #(b₁ ∩ b₂)) ≤ μ := Iff.rfl

@[simp, grind =]
lemma isBoundedInterFamily_iff [DecidableEq X] {k μ : ℕ} {B : Finset (Finset X)} :
    IsBoundedInterFamily k μ B ↔
      (∀ b ∈ B, #b = k) ∧ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → #(b₁ ∩ b₂) ≤ μ := by
  rw [isBoundedInterFamily_def]; congr!

/-- Every block `b ∈ B` in a bounded-intersection family has cardinality `k`. -/
lemma IsBoundedInterFamily.card_block {k μ : ℕ} {B : Finset (Finset X)}
    (h : IsBoundedInterFamily k μ B) {b : Finset X} (hb : b ∈ B) : #b = k :=
  (isBoundedInterFamily_def k μ B |>.mp h).1 b hb

/-- Any two distinct blocks `b₁, b₂ ∈ B` in a bounded-intersection family intersect in at most `μ`
points. -/
lemma IsBoundedInterFamily.card_inter_le [DecidableEq X] {k μ : ℕ} {B : Finset (Finset X)}
    (h : IsBoundedInterFamily k μ B) {b₁ b₂ : Finset X} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hne : b₁ ≠ b₂) : #(b₁ ∩ b₂) ≤ μ :=
  (isBoundedInterFamily_iff.mp h).2 b₁ hb₁ b₂ hb₂ hne

/-- The empty family satisfies `IsBoundedInterFamily k μ ∅`. -/
lemma isBoundedInterFamily_empty (k μ : ℕ) :
    IsBoundedInterFamily k μ (∅ : Finset (Finset X)) := by
  rw [isBoundedInterFamily_def]
  exact ⟨fun _ hb ↦ False.elim (Finset.notMem_empty _ hb),
    fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)⟩

/-- Transporting a bounded-intersection family along `e : X ≃ Y` yields a bounded-intersection
family with the same parameters. -/
lemma IsBoundedInterFamily.map (e : X ≃ Y) {k μ : ℕ} {B : Finset (Finset X)}
    (h : IsBoundedInterFamily k μ B) :
    IsBoundedInterFamily k μ (B.map e.finsetCongr.toEmbedding) := by
  classical
  rw [isBoundedInterFamily_iff]
  refine ⟨fun b' hb' ↦ ?_, fun b₁' hb₁' b₂' hb₂' hne ↦ ?_⟩
  · rcases Finset.mem_map.mp hb' with ⟨b, hb, rfl⟩
    simpa [Equiv.finsetCongr_apply] using h.card_block hb
  · rcases Finset.mem_map.mp hb₁' with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_map.mp hb₂' with ⟨b₂, hb₂, rfl⟩
    have hne' : b₁ ≠ b₂ := fun hEq ↦ hne (congr_arg _ hEq)
    rw [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply,
      ← Finset.map_inter, Finset.card_map]
    exact h.card_inter_le hb₁ hb₂ hne'

/-- Any bounded-intersection uniform family `B` of `k`-subsets of a finite type `X` has cardinality
at most `(Fintype.card X).choose k`. -/
lemma IsBoundedInterFamily.card_le_choose [Fintype X] {k μ : ℕ} {B : Finset (Finset X)}
    (h : IsBoundedInterFamily k μ B) : #B ≤ (Fintype.card X).choose k := by
  have hsub : B ⊆ (Finset.univ : Finset X).powersetCard k :=
    fun b hb ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ b, h.card_block hb⟩
  exact (Finset.card_le_card hsub).trans (by simp)

/-- The maximum cardinality $\mathcal{T}(d, k, \mu)$ of a family of `k`-element subsets of a
`d`-element ground set such that any two distinct subsets share at most `μ` elements. -/
noncomputable def maxBoundedInterFamilySize (d k μ : ℕ) : ℕ :=
  sSup {#B | (B : Finset (Finset (Fin d))) (_ : IsBoundedInterFamily k μ B)}

lemma maxBoundedInterFamilySize_def (d k μ : ℕ) :
    maxBoundedInterFamilySize d k μ =
      sSup {#B | (B : Finset (Finset (Fin d))) (_ : IsBoundedInterFamily k μ B)} := by
  rfl

private lemma bddAbove_boundedInterFamilySizes (d k μ : ℕ) :
    BddAbove {#B | (B : Finset (Finset (Fin d))) (_ : IsBoundedInterFamily k μ B)} := by
  refine ⟨d.choose k, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  simpa using hB.card_le_choose

private lemma nonempty_boundedInterFamilySizes (d k μ : ℕ) :
    {#B | (B : Finset (Finset (Fin d))) (_ : IsBoundedInterFamily k μ B)}.Nonempty :=
  ⟨0, ∅, isBoundedInterFamily_empty k μ, Finset.card_empty⟩

/-- Any bounded-intersection uniform family `B : Finset (Finset X)` with parameters `(k, μ)` on a
finite ground type `X` of cardinality `Fintype.card X = d` has cardinality at most
`maxBoundedInterFamilySize d k μ`. -/
theorem IsBoundedInterFamily.card_le_maxBoundedInterFamilySize [Fintype X] {d k μ : ℕ}
    {B : Finset (Finset X)} (hB : IsBoundedInterFamily k μ B) (hd : Fintype.card X = d) :
    #B ≤ maxBoundedInterFamilySize d k μ := by
  rw [maxBoundedInterFamilySize_def]
  let e : X ≃ Fin d := Fintype.equivOfCardEq (by simp [hd])
  refine le_csSup (bddAbove_boundedInterFamilySizes d k μ) ?_
  exact ⟨B.map e.finsetCongr.toEmbedding, hB.map e, Finset.card_map _⟩

/-- For `0 < k`, the maximum number of pairwise disjoint `k`-element subsets of a `d`-element set
is $\mathcal{T}(d, k, 0) = \lfloor d / k \rfloor$. -/
theorem maxBoundedInterFamilySize_zero {d k : ℕ} (hk : 0 < k) :
    maxBoundedInterFamilySize d k 0 = d / k := by
  apply le_antisymm
  · rw [maxBoundedInterFamilySize_def]
    refine csSup_le (nonempty_boundedInterFamilySizes d k 0) ?_
    rintro _ ⟨B, hB, rfl⟩
    have hdisj : (B : Set (Finset (Fin d))).PairwiseDisjoint id := by
      intro b₁ hb₁ b₂ hb₂ hne
      rw [Function.onFun, id_eq, Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      exact Nat.eq_zero_of_le_zero (hB.card_inter_le hb₁ hb₂ hne)
    have hsum : #(B.biUnion id) = #B * k := by
      rw [Finset.card_biUnion hdisj]
      exact Finset.sum_const_nat (fun b hb ↦ hB.card_block hb)
    have hle : #B * k ≤ d := by
      rw [← hsum]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    exact (Nat.le_div_iff_mul_le hk).mpr hle
  · let block : Fin (d / k) → Finset (Fin d) := fun i ↦
      Finset.univ.map
        ⟨fun j : Fin k ↦ ⟨i.1 * k + j.1, by
          calc
            i.1 * k + j.1 < i.1 * k + k := Nat.add_lt_add_left j.2 _
            _ = (i.1 + 1) * k := by ring
            _ ≤ (d / k) * k := Nat.mul_le_mul_right k i.2
            _ ≤ d := Nat.div_mul_le_self d k⟩,
         fun j₁ j₂ hEq ↦ Fin.ext (by
          have hval := congr_arg Fin.val hEq
          dsimp at hval
          omega)⟩
    have hblock_card : ∀ i : Fin (d / k), #(block i) = k := fun i ↦ by simp [block]
    have hblock_disj : ∀ i₁ i₂ : Fin (d / k), i₁ ≠ i₂ → Disjoint (block i₁) (block i₂) := by
      intro i₁ i₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨j₁, -, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨j₂, -, hEq⟩
      have hval : i₁.1 * k + j₁.1 = i₂.1 * k + j₂.1 := congr_arg Fin.val hEq.symm
      have hdiv₁ : (i₁.1 * k + j₁.1) / k = i₁.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_zero_iff.mpr (Or.inr j₁.2), add_zero]
      have hdiv₂ : (i₂.1 * k + j₂.1) / k = i₂.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_zero_iff.mpr (Or.inr j₂.2), add_zero]
      exact hne (Fin.ext (by rw [← hdiv₁, hval, hdiv₂]))
    have hblock_inj : Function.Injective block := by
      intro i₁ i₂ hEq
      by_contra hne
      have hd := hblock_disj i₁ i₂ hne
      rw [hEq, disjoint_self, Finset.bot_eq_empty] at hd
      have hcard := hblock_card i₂
      rw [hd, Finset.card_empty] at hcard
      omega
    let B : Finset (Finset (Fin d)) := Finset.univ.map ⟨block, hblock_inj⟩
    have hB : IsBoundedInterFamily k 0 B := by
      rw [isBoundedInterFamily_iff]
      refine ⟨fun b hb ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_⟩
      · rcases Finset.mem_map.mp hb with ⟨i, -, rfl⟩
        exact hblock_card i
      · rcases Finset.mem_map.mp hb₁ with ⟨i₁, -, rfl⟩
        rcases Finset.mem_map.mp hb₂ with ⟨i₂, -, rfl⟩
        have hd := hblock_disj i₁ i₂ (fun hEq ↦ hne (congr_arg _ hEq))
        dsimp
        rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty]
    have hcardB : #B = d / k := by simp [B]
    rw [← hcardB]
    exact hB.card_le_maxBoundedInterFamilySize (Fintype.card_fin d)

/-- For `0 < k`, the maximum number of `k`-element subsets of a `d`-element set with pairwise
intersections at most `k - 1` is $\mathcal{T}(d, k, k - 1) = \binom{d}{k}$. -/
theorem maxBoundedInterFamilySize_sub_one {d k : ℕ} (hk : 0 < k) :
    maxBoundedInterFamilySize d k (k - 1) = d.choose k := by
  apply le_antisymm
  · rw [maxBoundedInterFamilySize_def]
    refine csSup_le (nonempty_boundedInterFamilySizes d k (k - 1)) ?_
    rintro _ ⟨B, hB, rfl⟩
    simpa using hB.card_le_choose
  · let B : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard k
    have hB : IsBoundedInterFamily k (k - 1) B := by
      rw [isBoundedInterFamily_iff]
      refine ⟨fun b hb ↦ (Finset.mem_powersetCard.mp hb).2, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_⟩
      have hb₁_card : #b₁ = k := (Finset.mem_powersetCard.mp hb₁).2
      have hle : #(b₁ ∩ b₂) ≤ k :=
        hb₁_card ▸ Finset.card_le_card Finset.inter_subset_left
      have hne_card : #(b₁ ∩ b₂) ≠ k := by
        intro hEq
        have hEq_b₁ : b₁ ∩ b₂ = b₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub : b₁ ⊆ b₂ := Finset.inter_eq_left.mp hEq_b₁
        have hb₂_card : #b₂ = k := (Finset.mem_powersetCard.mp hb₂).2
        exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
      omega
    have hcardB : #B = d.choose k := by simp [B]
    rw [← hcardB]
    exact hB.card_le_maxBoundedInterFamilySize (Fintype.card_fin d)

/-! ### 3. Double-Counting Bound for $\mathcal{T}(d, k, \mu)$ and RBD Parameter Bounds -/

/-- Double-counting $(\mu + 1)$-element subsets inside blocks of a bounded-intersection family `B`
on a `d`-element ground type `X` gives `#B * k.choose (μ + 1) ≤ d.choose (μ + 1)`. -/
theorem IsBoundedInterFamily.card_mul_choose_le [Fintype X] {d k μ : ℕ} {B : Finset (Finset X)}
    (hB : IsBoundedInterFamily k μ B) (hd : Fintype.card X = d) :
    #B * k.choose (μ + 1) ≤ d.choose (μ + 1) := by
  classical
  have hdisj : (B : Set (Finset X)).PairwiseDisjoint (fun b ↦ b.powersetCard (μ + 1)) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT₁ hT₂
    rw [Finset.mem_powersetCard] at hT₁ hT₂
    have hcard_le : #T ≤ #(b₁ ∩ b₂) :=
      Finset.card_le_card (Finset.subset_inter hT₁.1 hT₂.1)
    have hinter_le : #(b₁ ∩ b₂) ≤ μ := hB.card_inter_le hb₁ hb₂ hne
    omega
  have hsum : #B * k.choose (μ + 1) = #(B.biUnion (fun b ↦ b.powersetCard (μ + 1))) := by
    rw [Finset.card_biUnion hdisj]
    refine (Finset.sum_const_nat fun b hb ↦ ?_).symm
    rw [Finset.card_powersetCard, hB.card_block hb]
  have hsub : B.biUnion (fun b ↦ b.powersetCard (μ + 1)) ⊆
      (Finset.univ : Finset X).powersetCard (μ + 1) := by
    intro T hT
    rcases Finset.mem_biUnion.mp hT with ⟨b, -, hTb⟩
    rw [Finset.mem_powersetCard] at hTb ⊢
    exact ⟨Finset.subset_univ T, hTb.2⟩
  rw [hsum]
  exact (Finset.card_le_card hsub).trans (by simp [hd])

/-- Upper bound $\mathcal{T}(d, k, \mu) \le \lfloor \binom{d}{\mu + 1} / \binom{k}{\mu + 1} \rfloor$
for `μ < k`. -/
theorem maxBoundedInterFamilySize_le_choose_div {d k μ : ℕ} (hμk : μ < k) :
    maxBoundedInterFamilySize d k μ ≤ d.choose (μ + 1) / k.choose (μ + 1) := by
  rw [maxBoundedInterFamilySize_def]
  refine csSup_le (nonempty_boundedInterFamilySizes d k μ) ?_
  rintro _ ⟨B, hB, rfl⟩
  exact (Nat.le_div_iff_mul_le (Nat.choose_pos hμk)).mpr
    (hB.card_mul_choose_le (Fintype.card_fin d))

/-- Factorial reformulation of the binomial quotient for `μ < k` and `k ≤ d`:
`d.choose (μ + 1) / k.choose (μ + 1) =
  (d.factorial * (k - μ - 1).factorial) / (k.factorial * (d - μ - 1).factorial)`. -/
theorem choose_div_eq_factorial_div {d k μ : ℕ} (hμk : μ < k) (hkd : k ≤ d) :
    d.choose (μ + 1) / k.choose (μ + 1) =
      (d.factorial * (k - μ - 1).factorial) / (k.factorial * (d - μ - 1).factorial) := by
  have hμd : μ + 1 ≤ d := hμk.trans_le hkd
  have hd_fac : d.choose (μ + 1) * (μ + 1).factorial * (d - (μ + 1)).factorial = d.factorial :=
    Nat.choose_mul_factorial_mul_factorial hμd
  have hk_fac : k.choose (μ + 1) * (μ + 1).factorial * (k - (μ + 1)).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hμk
  have hd_sub : d - (μ + 1) = d - μ - 1 := by omega
  have hk_sub : k - (μ + 1) = k - μ - 1 := by omega
  rw [hd_sub] at hd_fac
  rw [hk_sub] at hk_fac
  let c : ℕ := (μ + 1).factorial * (k - μ - 1).factorial * (d - μ - 1).factorial
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hnum : d.factorial * (k - μ - 1).factorial = d.choose (μ + 1) * c := by
    dsimp [c]; rw [← hd_fac]; ring
  have hden : k.factorial * (d - μ - 1).factorial = k.choose (μ + 1) * c := by
    dsimp [c]; rw [← hk_fac]; ring
  rw [hnum, hden, Nat.mul_div_mul_right _ _ hc_pos]

/-- Whenever a $(\mu + 1)$-$(d, k, 1)$ design `B : Finset (Finset X)` exists with `μ < k`, `B` is
a bounded-intersection family achieving the upper bound
$\mathcal{T}(d, k, \mu) = |B| = \binom{d}{\mu + 1} / \binom{k}{\mu + 1}$. -/
theorem maxBoundedInterFamilySize_eq_of_isTDesign [Fintype X] {d k μ : ℕ}
    {B : Finset (Finset X)} (hB : B.IsTDesign (μ + 1) d k 1) (hμk : μ < k) :
    IsBoundedInterFamily k μ B ∧
      maxBoundedInterFamilySize d k μ = #B ∧
      #B = d.choose (μ + 1) / k.choose (μ + 1) := by
  classical
  have hfam : IsBoundedInterFamily k μ B := by
    rw [isBoundedInterFamily_iff]
    refine ⟨fun b hb ↦ hB.card_block hb, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (s := b₁ ∩ b₂) hlt
    have hT₁ : b₁ ∈ B.filter (T ⊆ ·) :=
      Finset.mem_filter.mpr ⟨hb₁, hT_sub.trans Finset.inter_subset_left⟩
    have hT₂ : b₂ ∈ B.filter (T ⊆ ·) :=
      Finset.mem_filter.mpr ⟨hb₂, hT_sub.trans Finset.inter_subset_right⟩
    have hcard_one : #(B.filter (T ⊆ ·)) = 1 := hB.card_filter_subset_eq hT_card
    have hcard_two : 1 < #(B.filter (T ⊆ ·)) :=
      Finset.one_lt_card.mpr ⟨b₁, hT₁, b₂, hT₂, hne⟩
    omega
  have hcard : #B = d.choose (μ + 1) / k.choose (μ + 1) := by
    simpa using hB.card_blocks_eq hμk
  have hmax : maxBoundedInterFamilySize d k μ = #B := by
    apply le_antisymm
    · rw [hcard]
      exact maxBoundedInterFamilySize_le_choose_div hμk
    · exact hfam.card_le_maxBoundedInterFamilySize hB.card_ground
  exact ⟨hfam, hmax, hcard⟩

/-- In any uniform RBD with `1 < Fintype.card ι` parallel classes of `0 < s` blocks of size `k`,
the cross-class intersection bound `μ` satisfies `k ≤ μ * s` and
`⌈k / s⌉ = (k + s - 1) / s ≤ μ`. -/
theorem IsUniformRBD.card_block_le_mul {ι : Type*} [Fintype ι] {k s μ : ℕ}
    {P : ι → Finset (Finset X)} (h : IsUniformRBD k s μ P) (hι : 1 < Fintype.card ι)
    (hs : 0 < s) :
    k ≤ μ * s ∧ (k + s - 1) / s ≤ μ := by
  classical
  obtain ⟨l, m, hlm⟩ := Fintype.one_lt_card_iff.mp hι
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (h.card_class l ▸ hs)
  have hPm := isParallelClass_iff.mp (h.isParallelClass m)
  have hunion : (P m).biUnion (fun b₂ ↦ b₁ ∩ b₂) = b₁ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    refine ⟨fun ⟨_, _, hx₁, _⟩ ↦ hx₁, fun hx₁ ↦ ?_⟩
    obtain ⟨b₂, hb₂, hx₂⟩ := hPm.2.2 x
    exact ⟨b₂, hb₂, hx₁, hx₂⟩
  have hdisj : (P m : Set (Finset X)).PairwiseDisjoint (fun b₂ ↦ b₁ ∩ b₂) :=
    fun b₂ hb₂ b₃ hb₃ hne ↦
      (hPm.2.1 hb₂ hb₃ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hk_le : k ≤ μ * s := by
    calc
      k = #b₁ := (h.card_block hb₁).symm
      _ = #((P m).biUnion (fun b₂ ↦ b₁ ∩ b₂)) := by rw [hunion]
      _ = ∑ b₂ ∈ P m, #(b₁ ∩ b₂) := Finset.card_biUnion hdisj
      _ ≤ ∑ _b₂ ∈ P m, μ := Finset.sum_le_sum fun b₂ hb₂ ↦ h.card_inter_le hlm hb₁ hb₂
      _ = #(P m) * μ := by simp
      _ = μ * s := by rw [h.card_class m, Nat.mul_comm]
  refine ⟨hk_le, ?_⟩
  have hk_pos : 0 < k := by
    rw [← h.card_block hb₁]
    exact Finset.Nonempty.card_pos ((isParallelClass_iff.mp (h.isParallelClass l)).1 b₁ hb₁)
  have hlt : k + s - 1 < (μ + 1) * s := by
    calc
      k + s - 1 ≤ μ * s + s - 1 := Nat.sub_le_sub_right (Nat.add_le_add_right hk_le s) 1
      _ < μ * s + s := Nat.sub_lt (by omega) Nat.one_pos
      _ = (μ + 1) * s := by ring
  have hdiv_lt : (k + s - 1) / s < μ + 1 := (Nat.div_lt_iff_lt_mul hs).mpr hlt
  omega

/-- In any uniform RBD on a finite ground type `X` of cardinality `Fintype.card X = d` with `0 < d`
and `1 ≤ μ < k`, the number of parallel classes satisfies
`Fintype.card ι ≤ maxBoundedInterFamilySize (d - 1) (k - 1) (μ - 1)`. -/
theorem IsUniformRBD.card_classes_le_maxBoundedInterFamilySize {ι : Type*} [Fintype X] [Fintype ι]
    {d k s μ : ℕ} {P : ι → Finset (Finset X)} (h : IsUniformRBD k s μ P)
    (hd : Fintype.card X = d) (hd_pos : 0 < d) (hμ : 1 ≤ μ) (hμk : μ < k) :
    Fintype.card ι ≤ maxBoundedInterFamilySize (d - 1) (k - 1) (μ - 1) := by
  classical
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hd ▸ hd_pos)
  let bOf : ι → Finset X := fun l ↦ ((h.isParallelClass l).existsUnique_mem x₀).choose
  have hbOf_mem : ∀ l : ι, bOf l ∈ P l :=
    fun l ↦ ((h.isParallelClass l).existsUnique_mem x₀).choose_spec.1.1
  have hx₀_mem : ∀ l : ι, x₀ ∈ bOf l :=
    fun l ↦ ((h.isParallelClass l).existsUnique_mem x₀).choose_spec.1.2
  let emb : {x : X // x ≠ x₀} ↪ X := Function.Embedding.subtype _
  let f : ι → Finset {x : X // x ≠ x₀} := fun l ↦
    (Finset.univ : Finset {x : X // x ≠ x₀}).filter (fun y ↦ y.1 ∈ bOf l)
  have hf_map : ∀ l : ι, (f l).map emb = (bOf l).erase x₀ := by
    intro l; ext x
    simp only [f, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_erase]
    exact ⟨fun ⟨_, hne, hy, rfl⟩ ↦ ⟨hne, hy⟩, fun ⟨hne, hx⟩ ↦ ⟨x, hne, hx, rfl⟩⟩
  have hf_card : ∀ l : ι, #(f l) = k - 1 := fun l ↦ by
    rw [← Finset.card_map emb, hf_map l, Finset.card_erase_of_mem (hx₀_mem l),
      h.card_block (hbOf_mem l)]
  have hf_inj : Function.Injective f := by
    intro l m hEq
    have hmap_eq : (bOf l).erase x₀ = (bOf m).erase x₀ := by
      rw [← hf_map l, ← hf_map m, hEq]
    have hb_eq : bOf l = bOf m := by
      rw [← Finset.insert_erase (hx₀_mem l), ← Finset.insert_erase (hx₀_mem m), hmap_eq]
    by_contra hlm
    exact Finset.disjoint_left.mp (h.disjoint_classes_of_lt hμk hlm)
      (hbOf_mem l) (hb_eq ▸ hbOf_mem m)
  have hf_inter : ∀ l m : ι, l ≠ m → #(f l ∩ f m) ≤ μ - 1 := by
    intro l m hlm
    have hinter_map : (f l ∩ f m).map emb = (bOf l ∩ bOf m).erase x₀ := by
      ext x
      simp only [f, emb, Finset.mem_map, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_erase]
      exact ⟨fun ⟨_, hne, ⟨hy₁, hy₂⟩, rfl⟩ ↦ ⟨hne, hy₁, hy₂⟩,
        fun ⟨hne, hx₁, hx₂⟩ ↦ ⟨x, hne, ⟨hx₁, hx₂⟩, rfl⟩⟩
    rw [← Finset.card_map emb, hinter_map,
      Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx₀_mem l, hx₀_mem m⟩)]
    have hle := h.card_inter_le hlm (hbOf_mem l) (hbOf_mem m)
    omega
  let B : Finset (Finset {x : X // x ≠ x₀}) := Finset.univ.map ⟨f, hf_inj⟩
  have hB : IsBoundedInterFamily (k - 1) (μ - 1) B := by
    rw [isBoundedInterFamily_iff]
    refine ⟨fun b hb ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_⟩
    · rcases Finset.mem_map.mp hb with ⟨l, -, rfl⟩
      exact hf_card l
    · rcases Finset.mem_map.mp hb₁ with ⟨l, -, rfl⟩
      rcases Finset.mem_map.mp hb₂ with ⟨m, -, rfl⟩
      exact hf_inter l m (fun hEq ↦ hne (congr_arg _ hEq))
  have hcard_sub : Fintype.card {x : X // x ≠ x₀} = d - 1 := by
    rw [Fintype.card_subtype]
    have herase : Finset.univ.filter (fun x : X ↦ x ≠ x₀) =
        (Finset.univ : Finset X).erase x₀ := by ext x; simp
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hd]
  have hcardB : #B = Fintype.card ι := by simp [B]
  rw [← hcardB]
  exact hB.card_le_maxBoundedInterFamilySize hcard_sub

/-- In any uniform RBD with intersection bound `μ = 1`, `d = k * s`, `1 < k`, and `0 < s`, the
number of parallel classes satisfies
`Fintype.card ι ≤ (d - 1) / (k - 1)` and `(d - 1) / (k - 1) = s + (s - 1) / (k - 1)`. -/
theorem IsUniformRBD.card_classes_le_of_mu_eq_one {ι : Type*} [Fintype X] [Fintype ι]
    {d k s : ℕ} {P : ι → Finset (Finset X)} (h : IsUniformRBD k s 1 P)
    (hd : Fintype.card X = d) (hks : d = k * s) (hk : 1 < k) (hs : 0 < s) :
    Fintype.card ι ≤ (d - 1) / (k - 1) ∧
      (d - 1) / (k - 1) = s + (s - 1) / (k - 1) := by
  have hd_pos : 0 < d := hks ▸ Nat.mul_pos (by omega) hs
  have hle := h.card_classes_le_maxBoundedInterFamilySize hd hd_pos le_rfl hk
  rw [Nat.sub_self, maxBoundedInterFamilySize_zero (by omega)] at hle
  refine ⟨hle, ?_⟩
  have hd_eq : d - 1 = s - 1 + s * (k - 1) := by
    have hk_sub : s * (k - 1) = k * s - s := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm]
    have hks_ge : s ≤ k * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  rw [hd_eq, Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]

/-- The exact maximum number of common elements $\mu = \max_{P_1 \ne P_2} \max_{b_1 \in P_1,
b_2 \in P_2} |b_1 \cap b_2|$ between blocks from distinct parallel classes of `classes`. -/
noncomputable def resolutionMaxInter (classes : Finset (Finset (Finset X))) : ℕ := by
  classical
  exact classes.offDiag.sup fun pq ↦ (pq.1 ×ˢ pq.2).sup fun bb ↦ #(bb.1 ∩ bb.2)

lemma resolutionMaxInter_def [DecidableEq X] (classes : Finset (Finset (Finset X))) :
    resolutionMaxInter classes =
      classes.offDiag.sup fun pq ↦ (pq.1 ×ˢ pq.2).sup fun bb ↦ #(bb.1 ∩ bb.2) := by
  unfold resolutionMaxInter; congr!

/-- For any simple block design `blocks` resolved into `#classes > 1` parallel classes, each
consisting of `s > 0` blocks of constant size `k > 0` on `d = k * s` elements, the exact maximum
cross-class intersection `μ = resolutionMaxInter classes` satisfies `1 ≤ μ`, `μ < k`,
`(k + s - 1) / s ≤ μ`, and `#classes ≤ maxBoundedInterFamilySize (d - 1) (k - 1) (μ - 1)`. -/
theorem resolution_maxInter_bounds [Fintype X] {d k s : ℕ} {blocks : Finset (Finset X)}
    {classes : Finset (Finset (Finset X))} (hres : IsResolution blocks classes)
    (hd : Fintype.card X = d) (hks : d = k * s) (hk_pos : 0 < k) (hs_pos : 0 < s)
    (hr : 1 < #classes) (hcard_cls : ∀ C ∈ classes, #C = s)
    (hcard_blk : ∀ b ∈ blocks, #b = k) :
    let μ := resolutionMaxInter classes
    1 < k ∧ 1 ≤ μ ∧ μ < k ∧ (k + s - 1) / s ≤ μ ∧
      #classes ≤ maxBoundedInterFamilySize (d - 1) (k - 1) (μ - 1) := by
  classical
  dsimp only
  have hres' := isResolution_iff_forall.mp hres
  have hmem_blocks : ∀ C ∈ classes, ∀ b ∈ C, b ∈ blocks :=
    fun C hC b hb ↦ hres'.2.2.2.1 C hC hb
  let P : classes → Finset (Finset X) := Subtype.val
  have hP : IsUniformRBD k s (resolutionMaxInter classes) P := by
    rw [isUniformRBD_iff, isGeneralRBD_iff]
    refine ⟨⟨fun l ↦ hres'.2.1 l.1 l.2, fun l m hlm b₁ hb₁ b₂ hb₂ ↦ ?_⟩,
      fun l ↦ hcard_cls l.1 l.2, fun l b hb ↦ hcard_blk b (hmem_blocks l.1 l.2 b hb)⟩
    rw [resolutionMaxInter_def]
    have hpq : (l.1, m.1) ∈ classes.offDiag :=
      Finset.mem_offDiag.mpr ⟨l.2, m.2, Subtype.coe_ne_coe.mpr hlm⟩
    have hbb : (b₁, b₂) ∈ l.1 ×ˢ m.1 := Finset.mem_product.mpr ⟨hb₁, hb₂⟩
    exact (Finset.le_sup (f := fun bb : Finset X × Finset X ↦ #(bb.1 ∩ bb.2)) hbb).trans
      (Finset.le_sup (f := fun pq : Finset (Finset X) × Finset (Finset X) ↦
        (pq.1 ×ˢ pq.2).sup fun bb ↦ #(bb.1 ∩ bb.2)) hpq)
  have hcard_iota : 1 < Fintype.card classes := by simpa using hr
  have hmul := hP.card_block_le_mul hcard_iota hs_pos
  have hμ_ge_one : 1 ≤ resolutionMaxInter classes := by
    by_contra h0
    have hμ0 : resolutionMaxInter classes = 0 := by omega
    rw [hμ0, zero_mul] at hmul
    omega
  have hμ_lt_k : resolutionMaxInter classes < k := by
    rw [resolutionMaxInter_def]
    refine (Finset.sup_lt_iff hk_pos).mpr fun pq hpq ↦ ?_
    rcases Finset.mem_offDiag.mp hpq with ⟨hC₁, hC₂, hneC⟩
    refine (Finset.sup_lt_iff hk_pos).mpr fun bb hbb ↦ ?_
    rcases Finset.mem_product.mp hbb with ⟨hb₁, hb₂⟩
    have hdisjC := hres'.2.2.1 hC₁ hC₂ hneC
    have hneb : bb.1 ≠ bb.2 := fun hEq ↦
      Finset.disjoint_left.mp hdisjC hb₁ (hEq ▸ hb₂)
    have hb₁_card : #bb.1 = k := hcard_blk bb.1 (hmem_blocks pq.1 hC₁ bb.1 hb₁)
    have hb₂_card : #bb.2 = k := hcard_blk bb.2 (hmem_blocks pq.2 hC₂ bb.2 hb₂)
    have hle : #(bb.1 ∩ bb.2) ≤ k :=
      hb₁_card ▸ Finset.card_le_card Finset.inter_subset_left
    have hne_k : #(bb.1 ∩ bb.2) ≠ k := by
      intro hEq
      have hEq₁ : bb.1 ∩ bb.2 = bb.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact hneb (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp hEq₁) (by omega))
    omega
  have hk_gt_one : 1 < k := by omega
  have hd_pos : 0 < d := hks ▸ Nat.mul_pos hk_pos hs_pos
  have hr_le := hP.card_classes_le_maxBoundedInterFamilySize hd hd_pos hμ_ge_one hμ_lt_k
  rw [Fintype.card_coe] at hr_le
  exact ⟨hk_gt_one, hμ_ge_one, hμ_lt_k, hmul.2, hr_le⟩

end BoundedInterFamily

end Papers.arxiv_2402_03964
