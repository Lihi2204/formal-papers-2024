module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter,
   "Diagonal poset Ramsey numbers", arXiv:2402.13423v1, https://arxiv.org/abs/2402.13423, DOI:
   https://doi.org/10.1016/j.disc.2025.114858. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.WeakPosetRamsey
public import Mathlib.Data.Finset.Interval

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Central

/-!
# Truncated Blobs, Good Embeddings, Volume, Fork Parameters, and Conjecture Implications

Foundational paper-specific definitions and structural APIs for *Diagonal poset Ramsey numbers*
(`arXiv:2402.13423v1`) by Maria Axenovich and Christian Winter under standard Lean axioms:

1. **Blobs, truncated blobs, truncated Boolean lattices, $\mathbf{X}$-good embeddings, and volume**
   (Section 2.1): `truncatedCube`, `sliceTruncatedCube`, `blob`, `blobOrderIso`,
   `blobOrderIsoFin`, `truncatedBlob`, `literalTruncatedBlob`,
   `sliceTruncatedCubeZeroTopOrderIso`, `IsGoodEmbedding`, `truncatedBlobGoodEmbedding`, and
   `setFamilyVolume`.
2. **Sperner numbers and fork extremal parameters** (Sections 1 and 4.2): `spernerNumber`
   ($\alpha(n)$ with Sperner's central-binomial characterization and doubling bound
   $\alpha(2n - 1) \le \alpha(n) + 2$), `forkBeta` ($\beta(N, n)$), `forkThreshold` ($N^*(n)$), and
   `forkUpperThreshold` ($N_+(n)$).
3. **Section 6 open-conjecture implications**: paper-scoped theorems recording that the strong
   off-diagonal conjecture implies the Lu–Thompson conjecture and that the weak-versus-induced gap
   conjecture is equivalent to $R_2(Q_n) - \mathrm{R}^{\mathrm{w}}_2(Q_n) = O(n)$.

## Main declarations

* `Papers.«arxiv-2402.13423».truncatedCube`, `Papers.«arxiv-2402.13423».sliceTruncatedCube`,
  `Papers.«arxiv-2402.13423».blob`, `Papers.«arxiv-2402.13423».blobOrderIso`,
  `Papers.«arxiv-2402.13423».blobOrderIsoFin`, `Papers.«arxiv-2402.13423».truncatedBlob`,
  `Papers.«arxiv-2402.13423».literalTruncatedBlob`,
  `Papers.«arxiv-2402.13423».sliceTruncatedCubeZeroTopOrderIso`,
  `Papers.«arxiv-2402.13423».IsGoodEmbedding`,
  `Papers.«arxiv-2402.13423».truncatedBlobGoodEmbedding`,
  `Papers.«arxiv-2402.13423».setFamilyVolume`,
  `Papers.«arxiv-2402.13423».subset_sup_of_isGoodEmbedding`,
  `Papers.«arxiv-2402.13423».setFamilyVolume_truncatedBlob`.
* `Papers.«arxiv-2402.13423».spernerNumber`,
  `Papers.«arxiv-2402.13423».exists_antichain_finset_fin_iff_le_choose`,
  `Papers.«arxiv-2402.13423».spernerNumber_le_iff`,
  `Papers.«arxiv-2402.13423».spernerNumber_two_mul_sub_one_le`,
  `Papers.«arxiv-2402.13423».forkBeta`, `Papers.«arxiv-2402.13423».forkThreshold`,
  `Papers.«arxiv-2402.13423».forkUpperThreshold`.
* `Papers.«arxiv-2402.13423».luThompson_of_strongOffDiag`,
  `Papers.«arxiv-2402.13423».weakInducedGap_iff_isBigO`.

## Source correspondence

Corresponds to `Ramsey_Qn_Qn-preprint.tex` (`arXiv:2402.13423v1`):
* Section 1 (lines 228–253) and Section 4.2 (lines 641–668): `spernerNumber`,
  `exists_antichain_finset_fin_iff_le_choose`, `spernerNumber_two_mul_sub_one_le`, `forkBeta`,
  `forkThreshold`, `forkUpperThreshold` (reusing `Order.CoFanPoset`, `Order.posetRamsey2`, and
  `Order.weakPosetRamsey2` from `PaperLib.Combinatorics.Ramsey.WeakPosetRamsey`).
* Section 2.1 (lines 313–332): `blob`, `blobOrderIso`, `blobOrderIsoFin`,
  `truncatedBlob`, `literalTruncatedBlob`, `truncatedCube`, `sliceTruncatedCube`,
  `IsGoodEmbedding`, `truncatedBlobGoodEmbedding`, `setFamilyVolume`,
  `subset_sup_of_isGoodEmbedding`, `setFamilyVolume_truncatedBlob`.
* Section 6 (lines 857–877): `luThompson_of_strongOffDiag` (Conjecture 9 / Conjecture 10,
  lines 857–864) and `weakInducedGap_iff_isBigO` (lines 874–877).

## Formalization notes

* **Section 2.1, line 318 ($t$-truncated blob definition)**: line 318 writes
  $\mathcal{B}(S; T; t) = \{Z \in \mathcal{B}(S; T) : |Z| \le t\}$, whereas lines 317, 320, 326,
  413 (characterizing $\mathcal{B}(S; \mathbf{X}; t)$ as the image of $\phi(X) = S \cup X$ on
  $\mathcal{Q}(\mathbf{X})^t$), lines 560–561 ($|Y_X \setminus S_X| \le t_\eta$), and Figure 1 use
  relative truncation $|Z \setminus S| \le t$ in the variable set $T$. `truncatedBlob` formalizes
  `(Z \ S).card ≤ t`, while `literalTruncatedBlob` records the literal `Z.card ≤ t` formula for
  the disproof of Lemma 7(iii) under `Z.card ≤ t` in `BlobLemmas.lean`.
* **Section 1, lines 248–252 (fork parameters at $n = 1$)**: the strict inequality
  $n > \binom{N}{0} = 1$ used on line 251 to deduce $1 \le \beta(N, n)$ and nonemptiness of
  $\{N \ge \alpha(n) : N - \beta(N, n) < \alpha(n)\}$ requires $n \ge 2$. Positivity and attainment
  lemmas for `forkBeta` and `forkThreshold` carry the sharp hypothesis `2 ≤ n`.
-/

public section

namespace Papers.arxiv_2402_13423

open Order

/-! ### 1. Truncated Cubes, Blobs, Good Embeddings, and Set-Family Volume -/

section TruncatedCubes

/-- The $t$-truncated Boolean lattice $\mathcal{Q}(\mathbf{X})^t = \{Z \subseteq \mathbf{X} :
|Z| \le t\}$. -/
def truncatedCube {α : Type*} (X : Finset α) (t : ℕ) : Finset (Finset α) :=
  X.powerset.filter fun Z ↦ Z.card ≤ t

lemma truncatedCube_def {α : Type*} (X : Finset α) (t : ℕ) :
    truncatedCube X t = X.powerset.filter (fun Z ↦ Z.card ≤ t) := by rfl

@[simp, grind =] lemma mem_truncatedCube_iff {α : Type*} {X Z : Finset α} {t : ℕ} :
    Z ∈ truncatedCube X t ↔ Z ⊆ X ∧ Z.card ≤ t := by
  rw [truncatedCube_def, Finset.mem_filter, Finset.mem_powerset]

lemma empty_mem_truncatedCube {α : Type*} (X : Finset α) (t : ℕ) :
    ∅ ∈ truncatedCube X t := by simp

/-- Every singleton `{x}` with `x ∈ X` lies in `truncatedCube X t` when `1 ≤ t`. -/
theorem singleton_mem_truncatedCube {α : Type*} {X : Finset α} {x : α} {t : ℕ}
    (hx : x ∈ X) (ht : 1 ≤ t) : {x} ∈ truncatedCube X t :=
  mem_truncatedCube_iff.mpr ⟨Finset.singleton_subset_iff.mpr hx, by simpa using ht⟩

/-- The $(s, t)$-truncated Boolean lattice $\mathcal{Q}(\mathbf{X})_s^t = \{Z \subseteq \mathbf{X} :
s \le |Z| \le t\}$. -/
def sliceTruncatedCube {α : Type*} (X : Finset α) (s t : ℕ) : Finset (Finset α) :=
  X.powerset.filter fun Z ↦ s ≤ Z.card ∧ Z.card ≤ t

lemma sliceTruncatedCube_def {α : Type*} (X : Finset α) (s t : ℕ) :
    sliceTruncatedCube X s t = X.powerset.filter (fun Z ↦ s ≤ Z.card ∧ Z.card ≤ t) := by rfl

@[simp, grind =] lemma mem_sliceTruncatedCube_iff {α : Type*} {X Z : Finset α} {s t : ℕ} :
    Z ∈ sliceTruncatedCube X s t ↔ Z ⊆ X ∧ s ≤ Z.card ∧ Z.card ≤ t := by
  rw [sliceTruncatedCube_def, Finset.mem_filter, Finset.mem_powerset]

/-- Identity $\mathcal{Q}(\mathbf{X})_0^t = \mathcal{Q}(\mathbf{X})^t$. -/
@[simp] theorem sliceTruncatedCube_zero_eq_truncatedCube {α : Type*} (X : Finset α) (t : ℕ) :
    sliceTruncatedCube X 0 t = truncatedCube X t := by ext Z; simp

end TruncatedCubes

section BlobsAndVolume

variable {α : Type*} [DecidableEq α]

/-- The blob $\mathcal{B}(S; T) = \{Z : S \subseteq Z \subseteq S \cup T\}$ in the Boolean lattice
over `α`, realized as the closed `Finset` interval `Finset.Icc S (S ∪ T)`. -/
def blob (S T : Finset α) : Finset (Finset α) := Finset.Icc S (S ∪ T)

lemma blob_def (S T : Finset α) : blob S T = Finset.Icc S (S ∪ T) := by rfl

@[simp, grind =] lemma mem_blob_iff {S T Z : Finset α} : Z ∈ blob S T ↔ S ⊆ Z ∧ Z ⊆ S ∪ T := by
  exact Finset.mem_Icc

lemma self_mem_blob (S T : Finset α) : S ∈ blob S T :=
  mem_blob_iff.mpr ⟨Finset.Subset.refl S, Finset.subset_union_left⟩

lemma union_mem_blob (S T : Finset α) : S ∪ T ∈ blob S T :=
  mem_blob_iff.mpr ⟨Finset.subset_union_left, Finset.Subset.refl _⟩

/-- Subset decomposition of elements of `blob S T` as `S ∪ W` with `W ⊆ T`. -/
theorem mem_blob_iff_exists_subset {S T Z : Finset α} : Z ∈ blob S T ↔ ∃ W ⊆ T, Z = S ∪ W := by
  rw [mem_blob_iff]
  refine ⟨fun ⟨hSZ, hZST⟩ ↦ ⟨Z \ S, fun x hx ↦ ?_, (Finset.union_sdiff_of_subset hSZ).symm⟩, ?_⟩
  · obtain ⟨hxZ, hxS⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hZST hxZ)).resolve_left hxS
  · rintro ⟨W, hWT, rfl⟩
    exact ⟨Finset.subset_union_left, Finset.union_subset_union_right hWT⟩

/-- Canonical order isomorphism `{Z // Z ∈ blob S T} ≃o Finset {x // x ∈ T}` for disjoint `S, T`. -/
def blobOrderIso {S T : Finset α} (hST : Disjoint S T) :
    {Z // Z ∈ blob S T} ≃o Finset {x // x ∈ T} where
  toFun Z := T.attach.filter fun x ↦ x.1 ∈ Z.1
  invFun W := ⟨S ∪ W.image Subtype.val, mem_blob_iff.mpr ⟨Finset.subset_union_left,
    Finset.union_subset Finset.subset_union_left fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_union_right S x.2⟩⟩
  left_inv Z := by
    apply Subtype.ext; ext y
    obtain ⟨hSZ, hZST⟩ := mem_blob_iff.mp Z.2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    refine ⟨fun h ↦ h.elim (fun hy ↦ hSZ hy) (fun ⟨_, hxZ, hxy⟩ ↦ hxy ▸ hxZ), fun hyZ ↦ ?_⟩
    rcases Finset.mem_union.mp (hZST hyZ) with hyS | hyT
    · exact Or.inl hyS
    · exact Or.inr ⟨⟨y, hyT⟩, hyZ, rfl⟩
  right_inv W := by
    ext x
    have hxS : x.1 ∉ S := Finset.disjoint_right.mp hST x.2
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_union, Finset.mem_image]
    exact ⟨fun h ↦ h.elim (fun hx ↦ (hxS hx).elim) (fun ⟨_, hyW, hyx⟩ ↦ Subtype.ext hyx ▸ hyW),
      fun hxW ↦ Or.inr ⟨x, hxW, rfl⟩⟩
  map_rel_iff' := by
    intro Z₁ Z₂
    change T.attach.filter (fun x ↦ x.1 ∈ Z₁.1) ⊆ T.attach.filter (fun x ↦ x.1 ∈ Z₂.1) ↔
      Z₁.1 ⊆ Z₂.1
    obtain ⟨_, hZ₁ST⟩ := mem_blob_iff.mp Z₁.2
    obtain ⟨hSZ₂, _⟩ := mem_blob_iff.mp Z₂.2
    refine ⟨fun h y hy₁ ↦ ?_, fun h x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩⟩
    rcases Finset.mem_union.mp (hZ₁ST hy₁) with hyS | hyT
    · exact hSZ₂ hyS
    · exact (Finset.mem_filter.mp
        (h (Finset.mem_filter.mpr ⟨Finset.mem_attach T ⟨y, hyT⟩, hy₁⟩))).2

@[simp, grind =] lemma mem_blobOrderIso_iff {S T : Finset α} (hST : Disjoint S T)
    (Z : {Z // Z ∈ blob S T}) (x : {x // x ∈ T}) : x ∈ blobOrderIso hST Z ↔ x.1 ∈ Z.1 := by
  simp [blobOrderIso]

@[simp, grind =] lemma blobOrderIso_symm_apply_coe {S T : Finset α} (hST : Disjoint S T)
    (W : Finset {x // x ∈ T}) :
    ((blobOrderIso hST).symm W : Finset α) = S ∪ W.image Subtype.val := by rfl

/-- Order isomorphism identifying `{Z // Z ∈ blob S T}` (for disjoint `S, T`) with the canonical
Boolean lattice `Finset (Fin T.card)`. -/
noncomputable def blobOrderIsoFin {S T : Finset α} (hST : Disjoint S T) :
    {Z // Z ∈ blob S T} ≃o Finset (Fin T.card) :=
  (blobOrderIso hST).trans
    (finsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq (Fintype.card_coe T)))

lemma blobOrderIsoFin_def {S T : Finset α} (hST : Disjoint S T) :
    blobOrderIsoFin hST = (blobOrderIso hST).trans
      (finsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq (Fintype.card_coe T))) := by rfl

/-- The $t$-truncated blob $\mathcal{B}(S; T; t)$ truncated in the variable set $T$ via
`(Z \ S).card ≤ t` (see Formalization Notes in `README.md` regarding the literal `Z.card ≤ t`
formula). -/
def truncatedBlob (S T : Finset α) (t : ℕ) : Finset (Finset α) :=
  (blob S T).filter fun Z ↦ (Z \ S).card ≤ t

lemma truncatedBlob_def (S T : Finset α) (t : ℕ) :
    truncatedBlob S T t = (blob S T).filter (fun Z ↦ (Z \ S).card ≤ t) := by rfl

@[simp, grind =] lemma mem_truncatedBlob_iff {S T Z : Finset α} {t : ℕ} :
    Z ∈ truncatedBlob S T t ↔ S ⊆ Z ∧ Z ⊆ S ∪ T ∧ (Z \ S).card ≤ t := by
  rw [truncatedBlob_def, Finset.mem_filter, mem_blob_iff, and_assoc]

/-- Every $t$-truncated blob is contained in the full blob `blob S T`. -/
theorem truncatedBlob_subset_blob (S T : Finset α) (t : ℕ) : truncatedBlob S T t ⊆ blob S T :=
  Finset.filter_subset _ _

lemma self_mem_truncatedBlob (S T : Finset α) (t : ℕ) : S ∈ truncatedBlob S T t := by simp

/-- Subset decomposition of elements of `truncatedBlob S T t` as `S ∪ W` with `W ⊆ T` and
`W.card ≤ t`. -/
theorem mem_truncatedBlob_iff_exists_subset {S T Z : Finset α} {t : ℕ} :
    Z ∈ truncatedBlob S T t ↔ ∃ W ⊆ T, W.card ≤ t ∧ Z = S ∪ W := by
  rw [mem_truncatedBlob_iff]
  constructor
  · rintro ⟨hSZ, hZST, hcard⟩
    refine ⟨Z \ S, fun x hx ↦ ?_, hcard, (Finset.union_sdiff_of_subset hSZ).symm⟩
    obtain ⟨hxZ, hxS⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hZST hxZ)).resolve_left hxS
  · rintro ⟨W, hWT, hWcard, rfl⟩
    refine ⟨Finset.subset_union_left, Finset.union_subset_union_right hWT, ?_⟩
    exact (Finset.card_le_card (by
      intro x hx; obtain ⟨hxSW, hxS⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp hxSW).resolve_left hxS : (S ∪ W) \ S ⊆ W)).trans hWcard

/-- When `T.card ≤ t`, the $t$-truncated blob coincides with the full blob `blob S T`. -/
theorem truncatedBlob_of_card_le {S T : Finset α} {t : ℕ} (hT : T.card ≤ t) :
    truncatedBlob S T t = blob S T := by
  ext Z; rw [mem_truncatedBlob_iff, mem_blob_iff]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
  refine (Finset.card_le_card (fun x hx ↦ ?_ : Z \ S ⊆ T)).trans hT
  obtain ⟨hxZ, hxS⟩ := Finset.mem_sdiff.mp hx
  exact (Finset.mem_union.mp (h2 hxZ)).resolve_left hxS

/-- The literal $|Z| \le t$ truncated-blob formula, recorded alongside `truncatedBlob` to
witness the failure of full completion when `S` is nonempty. -/
def literalTruncatedBlob (S T : Finset α) (t : ℕ) : Finset (Finset α) :=
  (blob S T).filter fun Z ↦ Z.card ≤ t

lemma literalTruncatedBlob_def (S T : Finset α) (t : ℕ) :
    literalTruncatedBlob S T t = (blob S T).filter (fun Z ↦ Z.card ≤ t) := by rfl

@[simp, grind =] lemma mem_literalTruncatedBlob_iff {S T Z : Finset α} {t : ℕ} :
    Z ∈ literalTruncatedBlob S T t ↔ S ⊆ Z ∧ Z ⊆ S ∪ T ∧ Z.card ≤ t := by
  rw [literalTruncatedBlob_def, Finset.mem_filter, mem_blob_iff, and_assoc]

/-- Identity $\mathcal{Q}(\mathbf{X})^t = \mathcal{B}(\varnothing; \mathbf{X}; t)$. -/
theorem truncatedCube_eq_truncatedBlob_empty (X : Finset α) (t : ℕ) :
    truncatedCube X t = truncatedBlob ∅ X t := by ext Z; simp

/-- Order isomorphism identifying the full `(0, X.card)`-truncated cube on `X` with the powerset
lattice `Finset {x // x ∈ X}`. -/
def sliceTruncatedCubeZeroTopOrderIso (X : Finset α) :
    {Z // Z ∈ sliceTruncatedCube X 0 X.card} ≃o Finset {x // x ∈ X} where
  toFun Z := X.attach.filter fun x ↦ x.1 ∈ Z.1
  invFun W := ⟨W.image Subtype.val, by
    have hsub : W.image Subtype.val ⊆ X := fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy; exact x.2
    exact mem_sliceTruncatedCube_iff.mpr ⟨hsub, Nat.zero_le _, Finset.card_le_card hsub⟩⟩
  left_inv Z := by
    apply Subtype.ext; ext y
    have hZX := (mem_sliceTruncatedCube_iff.mp Z.2).1
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun ⟨_, hxZ, hxy⟩ ↦ hxy ▸ hxZ, fun hyZ ↦ ⟨⟨y, hZX hyZ⟩, hyZ, rfl⟩⟩
  right_inv W := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_image]
    exact ⟨fun ⟨_, hyW, hyx⟩ ↦ Subtype.ext hyx ▸ hyW, fun hxW ↦ ⟨x, hxW, rfl⟩⟩
  map_rel_iff' := by
    intro Z₁ Z₂
    change X.attach.filter (fun x ↦ x.1 ∈ Z₁.1) ⊆ X.attach.filter (fun x ↦ x.1 ∈ Z₂.1) ↔
      Z₁.1 ⊆ Z₂.1
    have hZ₁X := (mem_sliceTruncatedCube_iff.mp Z₁.2).1
    refine ⟨fun h y hy₁ ↦ (Finset.mem_filter.mp
        (h (Finset.mem_filter.mpr ⟨Finset.mem_attach X ⟨y, hZ₁X hy₁⟩, hy₁⟩))).2,
      fun h x hx ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩⟩

@[simp, grind =] lemma mem_sliceTruncatedCubeZeroTopOrderIso_iff (X : Finset α)
    (Z : {Z // Z ∈ sliceTruncatedCube X 0 X.card}) (x : {x // x ∈ X}) :
    x ∈ sliceTruncatedCubeZeroTopOrderIso X Z ↔ x.1 ∈ Z.1 := by
  simp [sliceTruncatedCubeZeroTopOrderIso]

@[simp, grind =] lemma sliceTruncatedCubeZeroTopOrderIso_symm_apply_coe (X : Finset α)
    (W : Finset {x // x ∈ X}) :
    ((sliceTruncatedCubeZeroTopOrderIso X).symm W : Finset α) = W.image Subtype.val := by rfl

/-- An order embedding `φ : {Z // Z ∈ truncatedCube X t} ↪o Finset α` is $\mathbf{X}$-good if
`φ Z ∩ X = Z.1` for every `Z` in `truncatedCube X t`. -/
def IsGoodEmbedding (X : Finset α) {t : ℕ} (φ : {Z // Z ∈ truncatedCube X t} ↪o Finset α) : Prop :=
  ∀ Z, φ Z ∩ X = Z.1

lemma isGoodEmbedding_def (X : Finset α) {t : ℕ}
    (φ : {Z // Z ∈ truncatedCube X t} ↪o Finset α) :
    IsGoodEmbedding X φ = (∀ Z, φ Z ∩ X = Z.1) := by rfl

@[simp, grind =] lemma isGoodEmbedding_iff {X : Finset α} {t : ℕ}
    {φ : {Z // Z ∈ truncatedCube X t} ↪o Finset α} :
    IsGoodEmbedding X φ ↔ ∀ Z, φ Z ∩ X = Z.1 := by rfl

/-- Canonical $T$-good order embedding `Z ↦ S ∪ Z.1` of `truncatedCube T t` whose image is
`truncatedBlob S T t` for disjoint `S, T`. -/
def truncatedBlobGoodEmbedding {S T : Finset α} (hST : Disjoint S T) (t : ℕ) :
    {Z // Z ∈ truncatedCube T t} ↪o Finset α :=
  OrderEmbedding.ofMapLEIff (fun Z ↦ S ∪ Z.1) fun Z₁ Z₂ ↦ by
    refine ⟨fun h x hx₁ ↦ ?_, fun h ↦ Finset.union_subset_union_right h⟩
    have hxS : x ∉ S := Finset.disjoint_right.mp hST ((mem_truncatedCube_iff.mp Z₁.2).1 hx₁)
    exact (Finset.mem_union.mp (h (Finset.mem_union_right S hx₁))).resolve_left hxS

@[simp, grind =] lemma truncatedBlobGoodEmbedding_apply {S T : Finset α} (hST : Disjoint S T)
    (t : ℕ) (Z : {Z // Z ∈ truncatedCube T t}) :
    truncatedBlobGoodEmbedding hST t Z = S ∪ Z.1 := by rfl

/-- The embedding `truncatedBlobGoodEmbedding hST t` is $T$-good. -/
theorem isGoodEmbedding_truncatedBlobGoodEmbedding {S T : Finset α} (hST : Disjoint S T) (t : ℕ) :
    IsGoodEmbedding T (truncatedBlobGoodEmbedding hST t) := by
  rw [isGoodEmbedding_iff]
  intro Z
  rw [truncatedBlobGoodEmbedding_apply, Finset.union_inter_distrib_right,
    Finset.disjoint_iff_inter_eq_empty.mp hST, Finset.empty_union,
    Finset.inter_eq_left.mpr (mem_truncatedCube_iff.mp Z.2).1]

/-- The image of `truncatedBlobGoodEmbedding hST t` is `truncatedBlob S T t`. -/
theorem image_truncatedBlobGoodEmbedding {S T : Finset α} (hST : Disjoint S T) (t : ℕ) :
    Finset.univ.image (truncatedBlobGoodEmbedding hST t) = truncatedBlob S T t := by
  ext W
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, mem_truncatedCube_iff,
    truncatedBlobGoodEmbedding_apply, mem_truncatedBlob_iff_exists_subset]
  exact ⟨fun ⟨Z, ⟨hZT, hZcard⟩, hZW⟩ ↦ ⟨Z, hZT, hZcard, hZW.symm⟩,
    fun ⟨Z, hZT, hZcard, hWZ⟩ ↦ ⟨Z, ⟨hZT, hZcard⟩, hWZ.symm⟩⟩

/-- The volume $\mathrm{Vol}(\mathcal{A}) = |\bigcup_{Z \in \mathcal{A}} Z|$ of a finite family of
finite sets. -/
def setFamilyVolume (A : Finset (Finset α)) : ℕ := (A.sup id).card

lemma setFamilyVolume_def (A : Finset (Finset α)) : setFamilyVolume A = (A.sup id).card := by rfl

/-- Characterization of upper bounds on the support union `A.sup id` of a finite set family. -/
@[grind =] lemma sup_id_subset_iff {A : Finset (Finset α)} {U : Finset α} :
    A.sup id ⊆ U ↔ ∀ Z ∈ A, Z ⊆ U := Finset.sup_le_iff

/-- Monotonicity bound on `setFamilyVolume A` when every member of `A` lies in `U`. -/
theorem setFamilyVolume_le_of_subset_sup {A : Finset (Finset α)} {U : Finset α}
    (h : ∀ Z ∈ A, Z ⊆ U) : setFamilyVolume A ≤ U.card := by
  rw [setFamilyVolume_def]
  exact Finset.card_le_card (sup_id_subset_iff.mpr h)

/-- For `1 ≤ t`, the ground set `X` is contained in the union of the image of any `X`-good
embedding of `truncatedCube X t`. -/
theorem subset_sup_of_isGoodEmbedding {X : Finset α} {t : ℕ}
    {φ : {Z // Z ∈ truncatedCube X t} ↪o Finset α} (ht : 1 ≤ t) (hφ : IsGoodEmbedding X φ) :
    X ⊆ (Finset.univ.image φ).sup id := by
  intro x hx
  let Zx : {Z // Z ∈ truncatedCube X t} := ⟨{x}, singleton_mem_truncatedCube hx ht⟩
  have hmem : x ∈ φ Zx ∩ X := (isGoodEmbedding_iff.mp hφ Zx).symm ▸ Finset.mem_singleton_self x
  exact Finset.le_sup (f := id) (Finset.mem_image_of_mem φ (Finset.mem_univ Zx))
    (Finset.mem_inter.mp hmem).1

/-- For `1 ≤ t`, any `X`-good embedding of `truncatedCube X t` has image volume at least
`X.card`. -/
theorem card_le_setFamilyVolume_of_isGoodEmbedding {X : Finset α} {t : ℕ}
    {φ : {Z // Z ∈ truncatedCube X t} ↪o Finset α} (ht : 1 ≤ t) (hφ : IsGoodEmbedding X φ) :
    X.card ≤ setFamilyVolume (Finset.univ.image φ) := by
  rw [setFamilyVolume_def]
  exact Finset.card_le_card (subset_sup_of_isGoodEmbedding ht hφ)

/-- For disjoint `S, T` and `1 ≤ t`, the volume of `truncatedBlob S T t` equals `(S ∪ T).card`. -/
theorem setFamilyVolume_truncatedBlob {S T : Finset α} (hST : Disjoint S T) {t : ℕ} (ht : 1 ≤ t) :
    setFamilyVolume (truncatedBlob S T t) = (S ∪ T).card := by
  rw [← image_truncatedBlobGoodEmbedding hST t, setFamilyVolume_def]
  apply congrArg Finset.card; apply Finset.Subset.antisymm
  · rw [sup_id_subset_iff]; intro W hW
    rw [image_truncatedBlobGoodEmbedding hST t] at hW
    exact (mem_truncatedBlob_iff.mp hW).2.1
  · refine Finset.union_subset ?_
      (subset_sup_of_isGoodEmbedding ht (isGoodEmbedding_truncatedBlobGoodEmbedding hST t))
    let Z₀ : {Z // Z ∈ truncatedCube T t} := ⟨∅, empty_mem_truncatedCube T t⟩
    simpa [Z₀] using Finset.le_sup (f := id)
      (Finset.mem_image_of_mem (truncatedBlobGoodEmbedding hST t) (Finset.mem_univ Z₀))

end BlobsAndVolume

/-! ### 2. Extremal Parameters $\alpha(n)$, $\beta(N, n)$, $N^*(n)$, and $N_+(n)$ -/

section ExtremalParameters

/-- The Sperner number $\alpha(n)$: the least dimension `N : ℕ` such that the Boolean lattice
`Finset (Fin N)` contains an antichain of cardinality `n`. -/
noncomputable def spernerNumber (n : ℕ) : ℕ :=
  sInf {N : ℕ | ∃ A : Finset (Finset (Fin N)),
    A.card = n ∧ IsAntichain (· ≤ ·) (A : Set (Finset (Fin N)))}

lemma spernerNumber_def (n : ℕ) :
    spernerNumber n = sInf {N : ℕ | ∃ A : Finset (Finset (Fin N)),
      A.card = n ∧ IsAntichain (· ≤ ·) (A : Set (Finset (Fin N)))} := by rfl

/-- Sperner's characterization: `Finset (Fin N)` contains an antichain of size `n` if and only if
`n ≤ N.choose (N / 2)`. -/
theorem exists_antichain_finset_fin_iff_le_choose {N n : ℕ} :
    (∃ A : Finset (Finset (Fin N)),
      A.card = n ∧ IsAntichain (· ≤ ·) (A : Set (Finset (Fin N)))) ↔ n ≤ N.choose (N / 2) := by
  constructor
  · rintro ⟨A, rfl, hanti⟩; have h := hanti.sperner; rwa [Fintype.card_fin] at h
  · intro hn
    have hcard : ((Finset.univ : Finset (Fin N)).powersetCard (N / 2)).card =
        N.choose (N / 2) := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hn)
    refine ⟨A, hAcard, fun X hX Y hY hne hXY ↦ hne ?_⟩
    have hXcard : X.card = N / 2 := (Finset.mem_powersetCard.mp (hAsub hX)).2
    have hYcard : Y.card = N / 2 := (Finset.mem_powersetCard.mp (hAsub hY)).2
    exact Finset.eq_of_subset_of_card_le hXY (hYcard.trans_le hXcard.ge)

/-- Formula for `spernerNumber` as `sInf {N : ℕ | n ≤ N.choose (N / 2)}`. -/
theorem spernerNumber_eq_sInf_choose (n : ℕ) :
    spernerNumber n = sInf {N : ℕ | n ≤ N.choose (N / 2)} := by
  simp only [spernerNumber_def, exists_antichain_finset_fin_iff_le_choose]

private lemma choose_half_mono : Monotone (fun N : ℕ ↦ N.choose (N / 2)) :=
  monotone_nat_of_le_succ fun N ↦
    (Nat.choose_le_succ N (N / 2)).trans (Nat.choose_le_middle (N / 2) (N + 1))

private lemma exists_le_choose_half (n : ℕ) : ∃ N : ℕ, n ≤ N.choose (N / 2) := by
  rcases n with _ | n
  · exact ⟨0, Nat.zero_le _⟩
  · refine ⟨2 * (n + 1), ?_⟩
    calc n + 1 ≤ 2 * (n + 1) := by omega
      _ = (2 * (n + 1)).choose 1 := (Nat.choose_one_right _).symm
      _ ≤ (2 * (n + 1)).choose (2 * (n + 1) / 2) := Nat.choose_le_middle 1 _

/-- Attainment of Sperner's bound: `n ≤ (spernerNumber n).choose (spernerNumber n / 2)`. -/
theorem le_choose_spernerNumber (n : ℕ) : n ≤ (spernerNumber n).choose (spernerNumber n / 2) := by
  rw [spernerNumber_eq_sInf_choose]
  exact Nat.sInf_mem (s := {N : ℕ | n ≤ N.choose (N / 2)}) (exists_le_choose_half n)

/-- Threshold characterization: `spernerNumber n ≤ N ↔ n ≤ N.choose (N / 2)`. -/
theorem spernerNumber_le_iff {n N : ℕ} : spernerNumber n ≤ N ↔ n ≤ N.choose (N / 2) :=
  ⟨fun h ↦ (le_choose_spernerNumber n).trans (choose_half_mono h),
   fun h ↦ by rw [spernerNumber_eq_sInf_choose]; exact Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `spernerNumber`. -/
theorem lt_spernerNumber_iff {n N : ℕ} : N < spernerNumber n ↔ N.choose (N / 2) < n := by
  rw [← not_le, spernerNumber_le_iff, not_le]

/-- Monotonicity of `spernerNumber`. -/
theorem spernerNumber_mono : Monotone spernerNumber := fun _ _ hmn ↦
  spernerNumber_le_iff.mpr (hmn.trans (le_choose_spernerNumber _))

@[simp] theorem spernerNumber_zero : spernerNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero (spernerNumber_le_iff.mpr (Nat.zero_le _))

@[simp] theorem spernerNumber_one : spernerNumber 1 = 0 :=
  Nat.eq_zero_of_le_zero (spernerNumber_le_iff.mpr (by decide))

@[simp] theorem spernerNumber_two : spernerNumber 2 = 2 :=
  le_antisymm (spernerNumber_le_iff.mpr (by decide))
    (Nat.succ_le_iff.mpr (lt_spernerNumber_iff.mpr (by decide)))

/-- Doubling bound $\alpha(2n) \le \alpha(n) + 2$ via Pascal's identity. -/
theorem spernerNumber_two_mul_le (n : ℕ) : spernerNumber (2 * n) ≤ spernerNumber n + 2 := by
  rw [spernerNumber_le_iff]
  set a := spernerNumber n
  have ha : n ≤ a.choose (a / 2) := le_choose_spernerNumber n
  have hdiv : (a + 2) / 2 = (a / 2).succ := by omega
  rw [hdiv, show a + 2 = (a + 1).succ from rfl, Nat.choose_succ_succ (a + 1) (a / 2)]
  have h1 : a.choose (a / 2) ≤ (a + 1).choose (a / 2) := Nat.choose_le_succ a (a / 2)
  have h2 : a.choose (a / 2) ≤ (a + 1).choose (a / 2).succ := by
    rw [show a + 1 = a.succ from rfl, Nat.choose_succ_succ a (a / 2)]
    exact Nat.le_add_right _ _
  omega

/-- Basic observation: $\alpha(2n - 1) \le \alpha(n) + 2$. -/
theorem spernerNumber_two_mul_sub_one_le (n : ℕ) :
    spernerNumber (2 * n - 1) ≤ spernerNumber n + 2 :=
  (spernerNumber_mono (Nat.sub_le (2 * n) 1)).trans (spernerNumber_two_mul_le n)

/-- Lower bound $\alpha(n) \le \alpha(2n - 1)$ for `1 ≤ n`. -/
theorem spernerNumber_le_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    spernerNumber n ≤ spernerNumber (2 * n - 1) :=
  spernerNumber_mono (by omega)

/-- The parameter $\beta(N, n) = \min\{b \in \mathbb{N} : \binom{N}{b} \ge n\}$. -/
noncomputable def forkBeta (N n : ℕ) : ℕ := sInf {b : ℕ | n ≤ N.choose b}

lemma forkBeta_def (N n : ℕ) : forkBeta N n = sInf {b : ℕ | n ≤ N.choose b} := by rfl

/-- Attainment of `forkBeta` when `spernerNumber n ≤ N`: `n ≤ N.choose (forkBeta N n)`. -/
theorem le_choose_forkBeta {N n : ℕ} (hN : spernerNumber n ≤ N) :
    n ≤ N.choose (forkBeta N n) := by
  rw [forkBeta_def]
  exact Nat.sInf_mem (s := {b : ℕ | n ≤ N.choose b}) ⟨N / 2, spernerNumber_le_iff.mp hN⟩

/-- Upper-bound characterization of `forkBeta` when `spernerNumber n ≤ N`. -/
theorem forkBeta_le_iff {N n b : ℕ} (hN : spernerNumber n ≤ N) :
    forkBeta N n ≤ b ↔ ∃ b' ≤ b, n ≤ N.choose b' :=
  ⟨fun h ↦ ⟨forkBeta N n, h, le_choose_forkBeta hN⟩,
   fun ⟨_, hb'b, hb'⟩ ↦ by rw [forkBeta_def]; exact (Nat.sInf_le hb').trans hb'b⟩

/-- Every layer `b < forkBeta N n` has binomial size strictly less than `n`. -/
theorem choose_lt_of_lt_forkBeta {N n b : ℕ} (hb : b < forkBeta N n) : N.choose b < n :=
  lt_of_not_ge fun hle ↦ hb.not_ge (by rw [forkBeta_def]; exact Nat.sInf_le hle)

/-- Upper bound $\beta(N, n) \le \lfloor \alpha(n) / 2 \rfloor$ for `spernerNumber n ≤ N`. -/
theorem forkBeta_le_spernerNumber_div_two {N n : ℕ} (hN : spernerNumber n ≤ N) :
    forkBeta N n ≤ spernerNumber n / 2 := by
  rw [forkBeta_def]
  exact Nat.sInf_le ((le_choose_spernerNumber n).trans (Nat.choose_le_choose _ hN))

/-- Antitonicity of `forkBeta N n` in `N` for `spernerNumber n ≤ N₁ ≤ N₂`. -/
theorem forkBeta_anti_left {N₁ N₂ n : ℕ} (hN₁ : spernerNumber n ≤ N₁) (h₁₂ : N₁ ≤ N₂) :
    forkBeta N₂ n ≤ forkBeta N₁ n := by
  rw [forkBeta_def]
  exact Nat.sInf_le ((le_choose_forkBeta hN₁).trans (Nat.choose_le_choose _ h₁₂))

/-- Positivity $1 \le \beta(N, n)$ for `2 ≤ n` and `spernerNumber n ≤ N`. -/
theorem one_le_forkBeta {N n : ℕ} (hn : 2 ≤ n) (hN : spernerNumber n ≤ N) :
    1 ≤ forkBeta N n := by
  have hch := le_choose_forkBeta hN
  rcases eq_or_ne (forkBeta N n) 0 with h0 | _
  · rw [h0, Nat.choose_zero_right] at hch; omega
  · omega

@[simp] theorem forkBeta_zero_right (N : ℕ) : forkBeta N 0 = 0 := by
  rw [forkBeta_def]; exact Nat.eq_zero_of_le_zero (Nat.sInf_le (Nat.zero_le _))

@[simp] theorem forkBeta_one_right (N : ℕ) : forkBeta N 1 = 0 := by
  rw [forkBeta_def]; exact Nat.eq_zero_of_le_zero (Nat.sInf_le (by simp))

/-- The fork threshold $N^*(n) = \max\{N \ge \alpha(n) : N - \beta(N, n) < \alpha(n)\}$. -/
noncomputable def forkThreshold (n : ℕ) : ℕ :=
  sSup {N : ℕ | spernerNumber n ≤ N ∧ N - forkBeta N n < spernerNumber n}

lemma forkThreshold_def (n : ℕ) :
    forkThreshold n =
      sSup {N : ℕ | spernerNumber n ≤ N ∧ N - forkBeta N n < spernerNumber n} := by rfl

/-- Boundedness above of the defining set of `forkThreshold`. -/
theorem bddAbove_forkThreshold_set (n : ℕ) :
    BddAbove {N : ℕ | spernerNumber n ≤ N ∧ N - forkBeta N n < spernerNumber n} := by
  refine ⟨2 * spernerNumber n, fun N ⟨h₁, h₂⟩ ↦ ?_⟩
  have hβ : forkBeta N n ≤ spernerNumber n / 2 := forkBeta_le_spernerNumber_div_two h₁
  omega

/-- Nonemptiness of the defining set of `forkThreshold` for `2 ≤ n`. -/
theorem nonempty_forkThreshold_set {n : ℕ} (hn : 2 ≤ n) :
    {N : ℕ | spernerNumber n ≤ N ∧ N - forkBeta N n < spernerNumber n}.Nonempty := by
  refine ⟨spernerNumber n, le_rfl, ?_⟩
  have hα : 2 ≤ spernerNumber n := spernerNumber_two ▸ spernerNumber_mono hn
  have hβ : 1 ≤ forkBeta (spernerNumber n) n := one_le_forkBeta hn le_rfl
  omega

private lemma forkThreshold_mem {n : ℕ} (hn : 2 ≤ n) :
    forkThreshold n ∈ {N : ℕ | spernerNumber n ≤ N ∧ N - forkBeta N n < spernerNumber n} := by
  rw [forkThreshold_def]
  exact Nat.sSup_mem (nonempty_forkThreshold_set hn) (bddAbove_forkThreshold_set n)

/-- Lower bound $\alpha(n) \le N^*(n)$ for `2 ≤ n`. -/
theorem spernerNumber_le_forkThreshold {n : ℕ} (hn : 2 ≤ n) :
    spernerNumber n ≤ forkThreshold n := by
  exact (forkThreshold_mem hn).1

/-- Attainment $N^*(n) - \beta(N^*(n), n) < \alpha(n)$ for `2 ≤ n`. -/
theorem forkThreshold_sub_forkBeta_lt {n : ℕ} (hn : 2 ≤ n) :
    forkThreshold n - forkBeta (forkThreshold n) n < spernerNumber n := by
  exact (forkThreshold_mem hn).2

/-- Maximality of $N^*(n)$: for `2 ≤ n` and any `N > forkThreshold n`,
`spernerNumber n ≤ N - forkBeta N n`. -/
theorem spernerNumber_le_sub_forkBeta_of_forkThreshold_lt {n N : ℕ}
    (hn : 2 ≤ n) (hlt : forkThreshold n < N) : spernerNumber n ≤ N - forkBeta N n := by
  have hN : spernerNumber n ≤ N := (spernerNumber_le_forkThreshold hn).trans hlt.le
  by_contra h
  rw [forkThreshold_def] at hlt
  exact hlt.not_ge (le_csSup (bddAbove_forkThreshold_set n) ⟨hN, Nat.lt_of_not_ge h⟩)

/-- Upper bound $N^*(n) < 2\alpha(n)$ for `2 ≤ n`. -/
theorem forkThreshold_lt_two_mul_spernerNumber {n : ℕ} (hn : 2 ≤ n) :
    forkThreshold n < 2 * spernerNumber n := by
  have h₁ := spernerNumber_le_forkThreshold hn
  have h₂ := forkThreshold_sub_forkBeta_lt hn
  have hβ := forkBeta_le_spernerNumber_div_two h₁
  omega

@[simp] theorem forkThreshold_zero : forkThreshold 0 = 0 := by simp [forkThreshold_def]
@[simp] theorem forkThreshold_one : forkThreshold 1 = 0 := by simp [forkThreshold_def]

/-- The upper fork threshold
$N_+(n) = \min\{N \ge \alpha(n) : N - \beta(N, n) \ge \alpha(2n - 1)\}$. -/
noncomputable def forkUpperThreshold (n : ℕ) : ℕ :=
  sInf {N : ℕ | spernerNumber n ≤ N ∧ spernerNumber (2 * n - 1) ≤ N - forkBeta N n}

lemma forkUpperThreshold_def (n : ℕ) :
    forkUpperThreshold n =
      sInf {N : ℕ | spernerNumber n ≤ N ∧ spernerNumber (2 * n - 1) ≤ N - forkBeta N n} := by rfl

private lemma exists_forkUpperThreshold_mem (n : ℕ) :
    ∃ N : ℕ, spernerNumber n ≤ N ∧ spernerNumber (2 * n - 1) ≤ N - forkBeta N n := by
  let N := spernerNumber n + spernerNumber (2 * n - 1)
  have hN : spernerNumber n ≤ N := Nat.le_add_right _ _
  have hβ : forkBeta N n ≤ spernerNumber n / 2 := forkBeta_le_spernerNumber_div_two hN
  exact ⟨N, hN, by omega⟩

/-- Attainment of `forkUpperThreshold`: `spernerNumber n ≤ forkUpperThreshold n` and
`spernerNumber (2 * n - 1) ≤ forkUpperThreshold n - forkBeta (forkUpperThreshold n) n`. -/
theorem forkUpperThreshold_spec (n : ℕ) :
    spernerNumber n ≤ forkUpperThreshold n ∧
      spernerNumber (2 * n - 1) ≤ forkUpperThreshold n - forkBeta (forkUpperThreshold n) n := by
  rw [forkUpperThreshold_def]
  exact Nat.sInf_mem
    (s := {N : ℕ | spernerNumber n ≤ N ∧ spernerNumber (2 * n - 1) ≤ N - forkBeta N n})
    (exists_forkUpperThreshold_mem n)

/-- Minimality of `forkUpperThreshold`. -/
theorem forkUpperThreshold_le {n N : ℕ} (hN : spernerNumber n ≤ N)
    (hsub : spernerNumber (2 * n - 1) ≤ N - forkBeta N n) : forkUpperThreshold n ≤ N := by
  rw [forkUpperThreshold_def]
  exact Nat.sInf_le ⟨hN, hsub⟩

end ExtremalParameters

/-! ### 3. Section 6 Conjecture Implications -/

section ConjectureImplications

/-- The strong off-diagonal cube Ramsey conjecture (`Order.StrongOffDiagCubeRamseyConjecture`)
implies the Lu–Thompson conjecture (`Order.LuThompsonCubeRamseyConjecture`). -/
theorem luThompson_of_strongOffDiag (h : StrongOffDiagCubeRamseyConjecture) :
    LuThompsonCubeRamseyConjecture :=
  luThompsonCubeRamseyConjecture_of_strongOffDiagCubeRamseyConjecture h

/-- Equivalence of `Order.WeakInducedCubeRamseyGapConjecture` with the $O(n)$ asymptotic gap bound
$R_2(Q_n) - \mathrm{R}^{\mathrm{w}}_2(Q_n) = O(n)$ as $n \to \infty$. -/
theorem weakInducedGap_iff_isBigO :
    WeakInducedCubeRamseyGapConjecture ↔
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ (posetRamseyDiag 2 (Finset (Fin n)) : ℝ) -
          (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ))
        (fun n : ℕ ↦ (n : ℝ)) :=
  weakInducedCubeRamseyGapConjecture_iff_isBigO

end ConjectureImplications

end Papers.arxiv_2402_13423
