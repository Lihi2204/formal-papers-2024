module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.Defs

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Soul Sequences, Regularity, Consistency, and Soul Populations

Set-sequence difference, endpoint, masking, and concatenation operations, regular and consistent
sequences of souls, populations of souls, the planar convex-union criterion for separated symmetric
differences, and the theorem that the base of any population of souls forms a population of sets,
formalized under standard Lean axioms.

Indexing convention: finite sequences of length $m$ are indexed by `Fin m` ($0, \dots, m - 1$),
corresponding to $\{1, \dots, m\}$ via $k_{\mathrm{1based}} = k + 1$, so $1$-based odd indices
$2\mathbb{N} - 1$ correspond to `k.val % 2 = 0` and $1$-based even indices $2\mathbb{N}$ to
`k.val % 2 = 1`.

## Main declarations

* `forwardDiff`, `backwardDiff`, `firstEntry`, `lastEntry`, `oddMask`, `evenMask`, `maskSeq`,
  `seqConcat`, `IsSoulSeq`: sequence operators and sequences of souls.
* `IsRegularSoulSeq`, `isRegularSoulSeq_pair_eq`, `isRegularSoulSeq_core_eq`,
  `isRegularSoulSeq_inter_adj_mem`, `IsRegularSoulSeq.concat`: regular soul sequences.
* `seqPrec`, `IsConsistentSoulSeq`, `IsSoulPopulation`: sequence precedence
  $\mathbf{q} \prec_{\mathbf{s}} \mathbf{r}$, consistent soul sequences, and populations of souls.
* `union_mem_compactConvexBodies_of_separated_sdiff`, `isSoulPopulation_inter_adj_nonempty`,
  `isSoulPopulation_sdiff_adj_separated`, `isSoulPopulation_outer_sdiff_eq_or_separated`,
  `isSetPopulation_of_adj_and_outer_conditions`, `IsSoulPopulation.isSetPopulation`: convex-union
  criterion and proof that every soul population has a set-population base.

## Source correspondence

* `forwardDiff`, `backwardDiff`, `firstEntry`, `lastEntry`, `maskSeq`, `oddMask`, `evenMask`,
  `IsSoulSeq`: `main.tex` lines 647–665.
* `IsRegularSoulSeq`:  (lines 667–670);  (lines 673–681).
* `seqPrec`, `IsConsistentSoulSeq`, `IsSoulPopulation`: line 686 (with $\subseteq$ on
  $s([k+1, l-1])$ matching lines 720, 953, 961, 1054, 1120), , .
* `IsSoulPopulation.isSetPopulation`: , , ,
   (lines 701–778).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03016

/-! ### 1. Sequence operations ($\Delta_1$, $\Delta_{-1}$, $\mathbf{J}$, $\mathbf{S}$, masks) -/

/-- Forward difference sequence $\Delta_1 \mathbf{t}$: empty at index $0$, and
$t(k) \setminus t(k - 1)$ for $k \ge 1$. -/
def forwardDiff {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) : Set Plane :=
  if hk : 0 < k.val then t k \ t ⟨k.val - 1, lt_trans (Nat.sub_lt hk zero_lt_one) k.isLt⟩ else ∅

theorem forwardDiff_def {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) : forwardDiff t k =
    if hk : 0 < k.val then t k \ t ⟨k.val - 1, lt_trans (Nat.sub_lt hk zero_lt_one) k.isLt⟩
    else ∅ := by rfl
@[simp] theorem forwardDiff_zero {m : ℕ} (hm : 0 < m) (t : Fin m → Set Plane) :
    forwardDiff t ⟨0, hm⟩ = ∅ := by rw [forwardDiff_def]; simp
theorem forwardDiff_of_pos {m : ℕ} (t : Fin m → Set Plane) {k : Fin m} (hk : 0 < k.val) :
    forwardDiff t k = t k \ t ⟨k.val - 1, lt_trans (Nat.sub_lt hk zero_lt_one) k.isLt⟩ := by
  rw [forwardDiff_def]; split_ifs; rfl
theorem forwardDiff_succ {m : ℕ} (t : Fin m → Set Plane) {k : ℕ} (hk : k + 1 < m) :
    forwardDiff t ⟨k + 1, hk⟩ = t ⟨k + 1, hk⟩ \ t ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  rw [forwardDiff_of_pos t (Nat.succ_pos k)]; rfl
theorem forwardDiff_subset {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) : forwardDiff t k ⊆ t k := by
  rw [forwardDiff_def]; split_ifs; · exact Set.sdiff_subset
  exact Set.empty_subset _
private theorem forwardDiff_image_of_inj {m : ℕ} {f : Plane → Plane} (hf : Function.Injective f)
    (t : Fin m → Set Plane) (k : Fin m) :
    forwardDiff (fun i ↦ f '' t i) k = f '' forwardDiff t k := by
  rw [forwardDiff_def, forwardDiff_def]; split_ifs
  · exact (Set.image_sdiff hf _ _).symm
  · exact (Set.image_empty f).symm
theorem forwardDiff_image_swapXY {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) :
    forwardDiff (fun i ↦ swapXY '' t i) k = swapXY '' forwardDiff t k :=
  forwardDiff_image_of_inj swapXY_injective t k
theorem forwardDiff_image_reflectX {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) :
    forwardDiff (fun i ↦ reflectX '' t i) k = reflectX '' forwardDiff t k :=
  forwardDiff_image_of_inj reflectX_injective t k

/-- Backward difference sequence $\Delta_{-1} \mathbf{t}$: $t(k) \setminus t(k + 1)$ when
$k + 1 < m$, and empty at the last index $m - 1$. -/
def backwardDiff {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) : Set Plane :=
  if hk : k.val + 1 < m then t k \ t ⟨k.val + 1, hk⟩ else ∅

theorem backwardDiff_def {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) :
    backwardDiff t k = if hk : k.val + 1 < m then t k \ t ⟨k.val + 1, hk⟩ else ∅ := by rfl
theorem backwardDiff_of_lt {m : ℕ} (t : Fin m → Set Plane) {k : Fin m} (hk : k.val + 1 < m) :
    backwardDiff t k = t k \ t ⟨k.val + 1, hk⟩ := by rw [backwardDiff_def]; split_ifs; rfl
theorem backwardDiff_of_ge {m : ℕ} (t : Fin m → Set Plane) {k : Fin m} (hk : m ≤ k.val + 1) :
    backwardDiff t k = ∅ := by rw [backwardDiff_def]; split_ifs <;> first | omega | rfl
@[simp] theorem backwardDiff_last {m : ℕ} (hm : 0 < m) (t : Fin m → Set Plane) :
    backwardDiff t ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = ∅ :=
  backwardDiff_of_ge t (by dsimp only; omega)
theorem backwardDiff_subset {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) :
    backwardDiff t k ⊆ t k := by
  rw [backwardDiff_def]; split_ifs; · exact Set.sdiff_subset
  exact Set.empty_subset _
private theorem backwardDiff_image_of_inj {m : ℕ} {f : Plane → Plane} (hf : Function.Injective f)
    (t : Fin m → Set Plane) (k : Fin m) :
    backwardDiff (fun i ↦ f '' t i) k = f '' backwardDiff t k := by
  rw [backwardDiff_def, backwardDiff_def]; split_ifs
  · exact (Set.image_sdiff hf _ _).symm
  · exact (Set.image_empty f).symm
theorem backwardDiff_image_swapXY {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) :
    backwardDiff (fun i ↦ swapXY '' t i) k = swapXY '' backwardDiff t k :=
  backwardDiff_image_of_inj swapXY_injective t k
theorem backwardDiff_image_reflectX {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) :
    backwardDiff (fun i ↦ reflectX '' t i) k = reflectX '' backwardDiff t k :=
  backwardDiff_image_of_inj reflectX_injective t k

/-- First entry $\mathbf{J}\mathbf{t} = t(0)$ of a set sequence (empty when $m = 0$). -/
def firstEntry {α : Type*} {m : ℕ} (t : Fin m → Set α) : Set α :=
  if hm : 0 < m then t ⟨0, hm⟩ else ∅
/-- Last entry $\mathbf{S}\mathbf{t} = t(m - 1)$ of a set sequence (empty when $m = 0$). -/
def lastEntry {α : Type*} {m : ℕ} (t : Fin m → Set α) : Set α :=
  if hm : 0 < m then t ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ else ∅

theorem firstEntry_def {α : Type*} {m : ℕ} (t : Fin m → Set α) :
    firstEntry t = if hm : 0 < m then t ⟨0, hm⟩ else ∅ := by rfl
theorem lastEntry_def {α : Type*} {m : ℕ} (t : Fin m → Set α) :
    lastEntry t = if hm : 0 < m then t ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ else ∅ := by rfl
@[simp] theorem firstEntry_of_pos {α : Type*} {m : ℕ} (hm : 0 < m) (t : Fin m → Set α) :
    firstEntry t = t ⟨0, hm⟩ := by rw [firstEntry_def]; split_ifs; rfl
@[simp] theorem lastEntry_of_pos {α : Type*} {m : ℕ} (hm : 0 < m) (t : Fin m → Set α) :
    lastEntry t = t ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by rw [lastEntry_def]; split_ifs; rfl
@[simp] theorem firstEntry_zero {α : Type*} (t : Fin 0 → Set α) : firstEntry t = ∅ := by
  rw [firstEntry_def]; simp
@[simp] theorem lastEntry_zero {α : Type*} (t : Fin 0 → Set α) : lastEntry t = ∅ := by
  rw [lastEntry_def]; simp
theorem firstEntry_image {α β : Type*} {m : ℕ} (f : α → β) (t : Fin m → Set α) :
    firstEntry (fun i ↦ f '' t i) = f '' firstEntry t := by
  rw [firstEntry_def, firstEntry_def]; split_ifs; · rfl
  exact (Set.image_empty f).symm
theorem lastEntry_image {α β : Type*} {m : ℕ} (f : α → β) (t : Fin m → Set α) :
    lastEntry (fun i ↦ f '' t i) = f '' lastEntry t := by
  rw [lastEntry_def, lastEntry_def]; split_ifs; · rfl
  exact (Set.image_empty f).symm

/-- Masking $\mathbf{s} |_{\mathfrak{m}}$ of a set sequence to $1$-based indices $k + 1 \in A$. -/
noncomputable def maskSeq {m : ℕ} (s : Fin m → Set Plane) (A : Set ℕ) (k : Fin m) : Set Plane := by
  classical exact if k.val + 1 ∈ A then s k else ∅
/-- Restriction $\mathbf{s} |_1 = \mathbf{s} |_{2\mathbb{N} - 1}$ to $1$-based odd indices. -/
def oddMask {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) : Set Plane :=
  if k.val % 2 = 0 then s k else ∅
/-- Restriction $\mathbf{s} |_{-1} = \mathbf{s} |_{2\mathbb{N}}$ to $1$-based even indices. -/
def evenMask {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) : Set Plane :=
  if k.val % 2 = 1 then s k else ∅

theorem maskSeq_def {m : ℕ} (s : Fin m → Set Plane) (A : Set ℕ) (k : Fin m) :
    maskSeq s A k = by classical exact if k.val + 1 ∈ A then s k else ∅ := by rfl
theorem oddMask_def {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) :
    oddMask s k = if k.val % 2 = 0 then s k else ∅ := by rfl
theorem evenMask_def {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) :
    evenMask s k = if k.val % 2 = 1 then s k else ∅ := by rfl
theorem maskSeq_of_mem {m : ℕ} (s : Fin m → Set Plane) {A : Set ℕ} {k : Fin m}
    (hk : k.val + 1 ∈ A) : maskSeq s A k = s k := by classical rw [maskSeq_def]; split_ifs; rfl
theorem maskSeq_of_notMem {m : ℕ} (s : Fin m → Set Plane) {A : Set ℕ} {k : Fin m}
    (hk : k.val + 1 ∉ A) : maskSeq s A k = ∅ := by classical rw [maskSeq_def]; split_ifs; rfl
theorem maskSeq_subset {m : ℕ} (s : Fin m → Set Plane) (A : Set ℕ) (k : Fin m) :
    maskSeq s A k ⊆ s k := by
  classical rw [maskSeq_def]; split_ifs; · exact Set.Subset.rfl
  exact Set.empty_subset _
theorem oddMask_eq_maskSeq {m : ℕ} (s : Fin m → Set Plane) :
    oddMask s = maskSeq s { n : ℕ | Odd n } := by
  classical funext k; rw [oddMask_def, maskSeq_def]
  have hiff : k.val + 1 ∈ { n : ℕ | Odd n } ↔ k.val % 2 = 0 := by
    change Odd (k.val + 1) ↔ k.val % 2 = 0; rw [Nat.odd_iff]; omega
  by_cases h0 : k.val % 2 = 0 <;> simp [h0, hiff]
theorem evenMask_eq_maskSeq {m : ℕ} (s : Fin m → Set Plane) :
    evenMask s = maskSeq s { n : ℕ | Even n } := by
  classical funext k; rw [evenMask_def, maskSeq_def]
  have hiff : k.val + 1 ∈ { n : ℕ | Even n } ↔ k.val % 2 = 1 := by
    change Even (k.val + 1) ↔ k.val % 2 = 1; rw [Nat.even_iff]; omega
  by_cases h1 : k.val % 2 = 1 <;> simp [h1, hiff]
theorem oddMask_of_mod_eq_zero {m : ℕ} (s : Fin m → Set Plane) {k : Fin m} (hk : k.val % 2 = 0) :
    oddMask s k = s k := by rw [oddMask_def]; split_ifs; rfl
theorem oddMask_of_mod_eq_one {m : ℕ} (s : Fin m → Set Plane) {k : Fin m} (hk : k.val % 2 = 1) :
    oddMask s k = ∅ := by rw [oddMask_def]; split_ifs <;> first | omega | rfl
theorem evenMask_of_mod_eq_one {m : ℕ} (s : Fin m → Set Plane) {k : Fin m} (hk : k.val % 2 = 1) :
    evenMask s k = s k := by rw [evenMask_def]; split_ifs; rfl
theorem evenMask_of_mod_eq_zero {m : ℕ} (s : Fin m → Set Plane) {k : Fin m} (hk : k.val % 2 = 0) :
    evenMask s k = ∅ := by rw [evenMask_def]; split_ifs <;> first | omega | rfl
@[simp] theorem oddMask_two_mul {m : ℕ} (s : Fin m → Set Plane) {j : ℕ} (hj : 2 * j < m) :
    oddMask s ⟨2 * j, hj⟩ = s ⟨2 * j, hj⟩ := oddMask_of_mod_eq_zero s (Nat.mul_mod_right 2 j)
@[simp] theorem oddMask_two_mul_add_one {m : ℕ} (s : Fin m → Set Plane) {j : ℕ}
    (hj : 2 * j + 1 < m) : oddMask s ⟨2 * j + 1, hj⟩ = ∅ :=
  oddMask_of_mod_eq_one s (by dsimp only; omega)
@[simp] theorem evenMask_two_mul {m : ℕ} (s : Fin m → Set Plane) {j : ℕ} (hj : 2 * j < m) :
    evenMask s ⟨2 * j, hj⟩ = ∅ := evenMask_of_mod_eq_zero s (Nat.mul_mod_right 2 j)
@[simp] theorem evenMask_two_mul_add_one {m : ℕ} (s : Fin m → Set Plane) {j : ℕ}
    (hj : 2 * j + 1 < m) : evenMask s ⟨2 * j + 1, hj⟩ = s ⟨2 * j + 1, hj⟩ :=
  evenMask_of_mod_eq_one s (by dsimp only; omega)
theorem oddMask_subset {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) : oddMask s k ⊆ s k := by
  rw [oddMask_def]; split_ifs; · exact Set.Subset.rfl
  exact Set.empty_subset _
theorem evenMask_subset {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) : evenMask s k ⊆ s k := by
  rw [evenMask_def]; split_ifs; · exact Set.Subset.rfl
  exact Set.empty_subset _
@[simp] theorem oddMask_union_evenMask {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) :
    oddMask s k ∪ evenMask s k = s k := by
  rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
  · rw [oddMask_of_mod_eq_zero s hk, evenMask_of_mod_eq_zero s hk, Set.union_empty]
  · rw [oddMask_of_mod_eq_one s hk, evenMask_of_mod_eq_one s hk, Set.empty_union]
theorem disjoint_oddMask_evenMask {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) :
    Disjoint (oddMask s k) (evenMask s k) := by
  rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
  · rw [evenMask_of_mod_eq_zero s hk]; exact disjoint_bot_right
  · rw [oddMask_of_mod_eq_one s hk]; exact disjoint_bot_left
@[simp] theorem oddMask_idem {m : ℕ} (s : Fin m → Set Plane) : oddMask (oddMask s) = oddMask s := by
  funext k; rw [oddMask_def, oddMask_def]; split_ifs <;> rfl
@[simp] theorem evenMask_idem {m : ℕ} (s : Fin m → Set Plane) :
    evenMask (evenMask s) = evenMask s := by
  funext k; rw [evenMask_def, evenMask_def]; split_ifs <;> rfl
@[simp] theorem oddMask_evenMask_apply {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) :
    oddMask (evenMask s) k = ∅ := by
  rw [oddMask_def, evenMask_def]; split_ifs <;> first | omega | rfl
@[simp] theorem evenMask_oddMask_apply {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) :
    evenMask (oddMask s) k = ∅ := by
  rw [evenMask_def, oddMask_def]; split_ifs <;> first | omega | rfl
theorem oddMask_image (f : Plane → Plane) {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) :
    oddMask (fun i ↦ f '' s i) k = f '' oddMask s k := by
  rw [oddMask_def, oddMask_def]; split_ifs; · rfl
  exact (Set.image_empty f).symm
theorem evenMask_image (f : Plane → Plane) {m : ℕ} (s : Fin m → Set Plane) (k : Fin m) :
    evenMask (fun i ↦ f '' s i) k = f '' evenMask s k := by
  rw [evenMask_def, evenMask_def]; split_ifs; · rfl
  exact (Set.image_empty f).symm
theorem maskSeq_image (f : Plane → Plane) {m : ℕ} (s : Fin m → Set Plane) (A : Set ℕ)
    (k : Fin m) : maskSeq (fun i ↦ f '' s i) A k = f '' maskSeq s A k := by
  classical rw [maskSeq_def, maskSeq_def]; split_ifs; · rfl
  exact (Set.image_empty f).symm

/-- Concatenation $\mathbf{a} \circ \mathbf{b}$ of two finite sequences of lengths $m$ and $n$. -/
def seqConcat {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) : Fin (m + n) → α :=
  Fin.append a b
theorem seqConcat_def {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    seqConcat a b = Fin.append a b := by rfl
@[simp] theorem seqConcat_left {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) (i : Fin m) :
    seqConcat a b (Fin.castAdd n i) = a i := Fin.append_left a b i
@[simp] theorem seqConcat_right {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) (j : Fin n) :
    seqConcat a b (Fin.natAdd m j) = b j := Fin.append_right a b j
theorem seqConcat_apply_lt {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    {k : Fin (m + n)} (hk : k.val < m) : seqConcat a b k = a ⟨k.val, hk⟩ :=
  (congrArg (seqConcat a b) (Fin.ext rfl : k = Fin.castAdd n ⟨k.val, hk⟩)).trans
    (seqConcat_left a b ⟨k.val, hk⟩)
theorem seqConcat_apply_ge {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    {k : Fin (m + n)} (hk : m ≤ k.val) :
    seqConcat a b k = b ⟨k.val - m, Nat.sub_lt_left_of_lt_add hk k.isLt⟩ :=
  (congrArg (seqConcat a b) (Fin.ext (Nat.add_sub_of_le hk).symm :
    k = Fin.natAdd m ⟨k.val - m, Nat.sub_lt_left_of_lt_add hk k.isLt⟩)).trans
      (seqConcat_right a b _)
theorem firstEntry_seqConcat {α : Type*} {m n : ℕ} (hm : 0 < m) (a : Fin m → Set α)
    (b : Fin n → Set α) : firstEntry (seqConcat a b) = firstEntry a := by
  rw [firstEntry_of_pos (Nat.add_pos_left hm n), firstEntry_of_pos hm, seqConcat_apply_lt a b hm]
theorem lastEntry_seqConcat {α : Type*} {m n : ℕ} (hn : 0 < n) (a : Fin m → Set α)
    (b : Fin n → Set α) : lastEntry (seqConcat a b) = lastEntry b := by
  rw [lastEntry_of_pos (Nat.add_pos_right m hn), lastEntry_of_pos hn,
    seqConcat_apply_ge a b (by dsimp only; omega)]
  exact congrArg b (Fin.ext (by dsimp only; omega))

/-- A pair of set sequences $\langle \mathbf{t}, \mathbf{t}_1 \rangle$ of length $m$ forms a
sequence of souls if $(t(k), t_1(k)) \in \tau_0$ for every $k$. -/
def IsSoulSeq {m : ℕ} (t t₁ : Fin m → Set Plane) : Prop := ∀ k : Fin m, IsSoul (t k, t₁ k)
theorem isSoulSeq_def {m : ℕ} (t t₁ : Fin m → Set Plane) :
    IsSoulSeq t t₁ = (∀ k : Fin m, IsSoul (t k, t₁ k)) := by rfl
@[simp, grind =] theorem isSoulSeq_iff {m : ℕ} {t t₁ : Fin m → Set Plane} :
    IsSoulSeq t t₁ ↔ ∀ k : Fin m, IsSoul (t k, t₁ k) := by rfl
theorem IsSoulSeq.subset {m : ℕ} {t t₁ : Fin m → Set Plane} (h : IsSoulSeq t t₁) (k : Fin m) :
    t₁ k ⊆ t k := (isSoul_iff.mp (h k)).1
theorem IsSoulSeq.base_mem {m : ℕ} {t t₁ : Fin m → Set Plane} (h : IsSoulSeq t t₁) (k : Fin m) :
    t k ∈ compactConvexBodies := (isSoul_iff.mp (h k)).2.1
theorem IsSoulSeq.sdiff_mem {m : ℕ} {t t₁ : Fin m → Set Plane} (h : IsSoulSeq t t₁) (k : Fin m) :
    t k \ t₁ k ∈ compactConvexBodies := (isSoul_iff.mp (h k)).2.2
theorem IsSoulSeq.concat {m n : ℕ} {t t₁ : Fin m → Set Plane} {t' t₁' : Fin n → Set Plane}
    (h : IsSoulSeq t t₁) (h' : IsSoulSeq t' t₁') :
    IsSoulSeq (seqConcat t t') (seqConcat t₁ t₁') := fun k ↦
  if hk : k.val < m then seqConcat_apply_lt t t' hk ▸ seqConcat_apply_lt t₁ t₁' hk ▸ h ⟨k.val, hk⟩
  else seqConcat_apply_ge t t' (Nat.le_of_not_lt hk) ▸
    seqConcat_apply_ge t₁ t₁' (Nat.le_of_not_lt hk) ▸ h' _
theorem isSoulSeq_image_swapXY_iff {m : ℕ} {t t₁ : Fin m → Set Plane} :
    IsSoulSeq (fun k ↦ swapXY '' t k) (fun k ↦ swapXY '' t₁ k) ↔ IsSoulSeq t t₁ :=
  forall_congr' fun _ ↦ isSoul_image_swapXY_iff
theorem isSoulSeq_image_reflectX_iff {m : ℕ} {t t₁ : Fin m → Set Plane} :
    IsSoulSeq (fun k ↦ reflectX '' t k) (fun k ↦ reflectX '' t₁ k) ↔ IsSoulSeq t t₁ :=
  forall_congr' fun _ ↦ isSoul_image_reflectX_iff

/-! ### 2. Regular soul sequences and their structural properties -/

/-- A soul sequence $\langle \mathbf{t}, \mathbf{t}_1 \rangle$ of length $M$ is regular if
$M > 0$ is even, $\mathbf{t}_1 |_1 = \Delta_1 \mathbf{t}$, and
$\mathbf{t}_1 |_{-1} = \Delta_{-1} \mathbf{t}$. -/
def IsRegularSoulSeq {M : ℕ} (t t₁ : Fin M → Set Plane) : Prop :=
  0 < M ∧ Even M ∧ IsSoulSeq t t₁ ∧ oddMask t₁ = forwardDiff t ∧ evenMask t₁ = backwardDiff t
theorem isRegularSoulSeq_def {M : ℕ} (t t₁ : Fin M → Set Plane) : IsRegularSoulSeq t t₁ =
    (0 < M ∧ Even M ∧ IsSoulSeq t t₁ ∧ oddMask t₁ = forwardDiff t ∧ evenMask t₁ = backwardDiff t) :=
  by rfl
@[simp, grind =] theorem isRegularSoulSeq_iff {M : ℕ} {t t₁ : Fin M → Set Plane} :
    IsRegularSoulSeq t t₁ ↔ 0 < M ∧ Even M ∧ IsSoulSeq t t₁ ∧
      oddMask t₁ = forwardDiff t ∧ evenMask t₁ = backwardDiff t := by rfl
theorem IsRegularSoulSeq.pos {M : ℕ} {t t₁ : Fin M → Set Plane} (h : IsRegularSoulSeq t t₁) :
    0 < M := h.1
theorem IsRegularSoulSeq.even {M : ℕ} {t t₁ : Fin M → Set Plane} (h : IsRegularSoulSeq t t₁) :
    Even M := h.2.1
theorem IsRegularSoulSeq.isSoulSeq {M : ℕ} {t t₁ : Fin M → Set Plane}
    (h : IsRegularSoulSeq t t₁) : IsSoulSeq t t₁ := h.2.2.1
theorem IsRegularSoulSeq.oddMask_eq {M : ℕ} {t t₁ : Fin M → Set Plane}
    (h : IsRegularSoulSeq t t₁) : oddMask t₁ = forwardDiff t := h.2.2.2.1
theorem IsRegularSoulSeq.evenMask_eq {M : ℕ} {t t₁ : Fin M → Set Plane}
    (h : IsRegularSoulSeq t t₁) : evenMask t₁ = backwardDiff t := h.2.2.2.2
theorem IsRegularSoulSeq.disturbance_zero {M : ℕ} {t t₁ : Fin M → Set Plane}
    (h : IsRegularSoulSeq t t₁) : t₁ ⟨0, h.pos⟩ = ∅ := by
  have h0 := congrFun h.oddMask_eq ⟨0, h.pos⟩
  rwa [oddMask_of_mod_eq_zero t₁ rfl, forwardDiff_zero h.pos t] at h0
theorem IsRegularSoulSeq.disturbance_last {M : ℕ} {t t₁ : Fin M → Set Plane}
    (h : IsRegularSoulSeq t t₁) : t₁ ⟨M - 1, Nat.sub_lt h.pos zero_lt_one⟩ = ∅ := by
  obtain ⟨m, hm⟩ := h.even; have hpos : 0 < M := h.pos
  have hlast := congrFun h.evenMask_eq ⟨M - 1, Nat.sub_lt hpos zero_lt_one⟩
  rwa [evenMask_of_mod_eq_one t₁ (by dsimp only; omega), backwardDiff_last hpos t] at hlast

/-- In a regular soul sequence, consecutive odd-even pairs $(2j, 2j + 1)$ have equal bases. -/
theorem isRegularSoulSeq_pair_eq {M : ℕ} {t t₁ : Fin M → Set Plane}
    (hreg : IsRegularSoulSeq t t₁) {j : ℕ} (hj : 2 * j + 1 < M) :
    t ⟨2 * j, Nat.lt_of_succ_lt hj⟩ = t ⟨2 * j + 1, hj⟩ := by
  have h_even := congrFun hreg.evenMask_eq ⟨2 * j, Nat.lt_of_succ_lt hj⟩
  rw [evenMask_two_mul t₁ (Nat.lt_of_succ_lt hj), backwardDiff_of_lt t hj] at h_even
  have h_odd := congrFun hreg.oddMask_eq ⟨2 * j + 1, hj⟩
  rw [oddMask_two_mul_add_one t₁ hj, forwardDiff_succ t hj] at h_odd
  exact Set.Subset.antisymm (sdiff_eq_bot_iff.mp h_even.symm) (sdiff_eq_bot_iff.mp h_odd.symm)

/-- In a regular soul sequence, $t(2j + 1) \setminus t_1(2j + 1) = t(2j + 1) \cap t(2j + 2)$. -/
theorem isRegularSoulSeq_core_odd_eq_inter {M : ℕ} {t t₁ : Fin M → Set Plane}
    (hreg : IsRegularSoulSeq t t₁) {j : ℕ} (hj : 2 * j + 2 < M) :
    t ⟨2 * j + 1, by omega⟩ \ t₁ ⟨2 * j + 1, by omega⟩ =
      t ⟨2 * j + 1, by omega⟩ ∩ t ⟨2 * j + 2, hj⟩ := by
  have h_even := congrFun hreg.evenMask_eq ⟨2 * j + 1, by omega⟩
  rw [evenMask_two_mul_add_one t₁ (by omega), backwardDiff_of_lt t hj] at h_even
  rw [h_even]; ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto

/-- In a regular soul sequence, $t(2j + 2) \setminus t_1(2j + 2) = t(2j + 1) \cap t(2j + 2)$. -/
theorem isRegularSoulSeq_core_even_eq_inter {M : ℕ} {t t₁ : Fin M → Set Plane}
    (hreg : IsRegularSoulSeq t t₁) {j : ℕ} (hj : 2 * j + 2 < M) :
    t ⟨2 * j + 2, hj⟩ \ t₁ ⟨2 * j + 2, hj⟩ =
      t ⟨2 * j + 1, by omega⟩ ∩ t ⟨2 * j + 2, hj⟩ := by
  have h_odd := congrFun hreg.oddMask_eq ⟨2 * j + 2, hj⟩
  have h2 : (⟨2 * j + 2, hj⟩ : Fin M) = ⟨2 * (j + 1), hj⟩ := Fin.ext (by ring)
  rw [h2, oddMask_two_mul t₁ hj, ← h2, forwardDiff_succ t hj] at h_odd
  rw [h_odd]; ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto

/-- In a regular soul sequence, consecutive interior transition cores agree. -/
theorem isRegularSoulSeq_core_eq {M : ℕ} {t t₁ : Fin M → Set Plane}
    (hreg : IsRegularSoulSeq t t₁) {j : ℕ} (hj : 2 * j + 2 < M) :
    t ⟨2 * j + 1, by omega⟩ \ t₁ ⟨2 * j + 1, by omega⟩ =
      t ⟨2 * j + 2, hj⟩ \ t₁ ⟨2 * j + 2, hj⟩ :=
  (isRegularSoulSeq_core_odd_eq_inter hreg hj).trans
    (isRegularSoulSeq_core_even_eq_inter hreg hj).symm

/-- In a regular soul sequence, every adjacent intersection $t(k) \cap t(k + 1)$ is in
$\mathcal{T}$. -/
theorem isRegularSoulSeq_inter_adj_mem {M : ℕ} {t t₁ : Fin M → Set Plane}
    (hreg : IsRegularSoulSeq t t₁) {k : ℕ} (hk : k + 1 < M) :
    t ⟨k, Nat.lt_of_succ_lt hk⟩ ∩ t ⟨k + 1, hk⟩ ∈ compactConvexBodies := by
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hj : 2 * (k / 2) + 1 < M := by omega
    rw [(Fin.ext (by dsimp only; omega) : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin M) =
        ⟨2 * (k / 2), Nat.lt_of_succ_lt hj⟩),
      (Fin.ext (by dsimp only; omega) : (⟨k + 1, hk⟩ : Fin M) = ⟨2 * (k / 2) + 1, hj⟩),
      ← isRegularSoulSeq_pair_eq hreg hj, Set.inter_self]
    exact hreg.isSoulSeq.base_mem _
  · have hj : 2 * (k / 2) + 2 < M := by omega
    rw [(Fin.ext (by dsimp only; omega) : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin M) =
        ⟨2 * (k / 2) + 1, by omega⟩),
      (Fin.ext (by dsimp only; omega) : (⟨k + 1, hk⟩ : Fin M) = ⟨2 * (k / 2) + 2, hj⟩),
      ← isRegularSoulSeq_core_odd_eq_inter hreg hj]
    exact hreg.isSoulSeq.sdiff_mem _

/-- Concatenating two regular soul sequences with $\mathbf{S}\mathbf{t} = \mathbf{J}\mathbf{t}'$
produces a regular soul sequence. -/
theorem IsRegularSoulSeq.concat {M M' : ℕ} {t t₁ : Fin M → Set Plane}
    {t' t₁' : Fin M' → Set Plane} (hreg : IsRegularSoulSeq t t₁)
    (hreg' : IsRegularSoulSeq t' t₁') (hjoin : lastEntry t = firstEntry t') :
    IsRegularSoulSeq (seqConcat t t') (seqConcat t₁ t₁') := by
  have hM : 0 < M := hreg.pos; have hM' : 0 < M' := hreg'.pos; obtain ⟨m₀, hm₀⟩ := hreg.even
  have hjoin_idx : t ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ = t' ⟨0, hM'⟩ := by
    simpa [lastEntry_of_pos hM, firstEntry_of_pos hM'] using hjoin
  refine ⟨Nat.add_pos_left hM M', hreg.even.add hreg'.even,
    hreg.isSoulSeq.concat hreg'.isSoulSeq, ?_, ?_⟩
  · funext k; by_cases hk : k.val < M
    · have hrhs : forwardDiff (seqConcat t t') k = forwardDiff t ⟨k.val, hk⟩ := by
        by_cases hk0 : 0 < k.val
        · rw [forwardDiff_of_pos _ hk0, forwardDiff_of_pos t hk0, seqConcat_apply_lt t t' hk,
            seqConcat_apply_lt t t' (lt_trans (Nat.sub_lt hk0 zero_lt_one) hk)]
        · rw [forwardDiff_def, forwardDiff_def]; simp [hk0]
      have hlhs : oddMask (seqConcat t₁ t₁') k = oddMask t₁ ⟨k.val, hk⟩ := by
        dsimp only [oddMask]; rw [seqConcat_apply_lt t₁ t₁' hk]
      rw [hlhs, hrhs, hreg.oddMask_eq]
    · have hge : M ≤ k.val := Nat.le_of_not_lt hk
      let j : Fin M' := ⟨k.val - M, Nat.sub_lt_left_of_lt_add hge k.isLt⟩
      have hmod : k.val % 2 = j.val % 2 := by change k.val % 2 = (k.val - M) % 2; omega
      have hrhs : forwardDiff (seqConcat t t') k = forwardDiff t' j := by
        rw [forwardDiff_of_pos _ (lt_of_lt_of_le hM hge)]
        by_cases hj0 : 0 < j.val
        · have hge_prev : M ≤ (⟨k.val - 1,
              lt_trans (Nat.sub_lt (lt_of_lt_of_le hM hge) zero_lt_one) k.isLt⟩ :
                Fin (M + M')).val := by change 0 < k.val - M at hj0; dsimp only; omega
          rw [forwardDiff_of_pos t' hj0, seqConcat_apply_ge t t' hge,
            seqConcat_apply_ge t t' hge_prev]
          exact congrArg (t' j \ t' ·) (Fin.ext (by change k.val - 1 - M = k.val - M - 1; omega))
        · have hj_val : j.val = 0 := Nat.eq_zero_of_not_pos hj0
          have hk_val : k.val = M := by change k.val - M = 0 at hj_val; omega
          have hlt_prev : (⟨k.val - 1, lt_trans (Nat.sub_lt (lt_of_lt_of_le hM hge) zero_lt_one)
              k.isLt⟩ : Fin (M + M')).val < M := by dsimp only; omega
          rw [(Fin.ext hj_val : j = ⟨0, hM'⟩), forwardDiff_zero hM' t',
            seqConcat_apply_ge t t' hge, seqConcat_apply_lt t t' hlt_prev,
            (Fin.ext (by dsimp only; omega) :
              (⟨k.val - M, Nat.sub_lt_left_of_lt_add hge k.isLt⟩ : Fin M') = ⟨0, hM'⟩),
            (Fin.ext (by dsimp only; omega) :
              (⟨k.val - 1, hlt_prev⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩),
            hjoin_idx, Set.sdiff_self]
      rw [oddMask_def, hmod, seqConcat_apply_ge t₁ t₁' hge, ← oddMask_def, hrhs, hreg'.oddMask_eq]
  · funext k; by_cases hk : k.val < M
    · have hrhs : backwardDiff (seqConcat t t') k = backwardDiff t ⟨k.val, hk⟩ := by
        by_cases hk1 : k.val + 1 < M
        · rw [backwardDiff_of_lt _ (by omega), backwardDiff_of_lt t hk1,
            seqConcat_apply_lt t t' hk, seqConcat_apply_lt t t' hk1]
        · have hk1_lt : k.val + 1 < M + M' := by omega
          have hge_next : M ≤ (⟨k.val + 1, hk1_lt⟩ : Fin (M + M')).val := by dsimp only; omega
          rw [backwardDiff_of_ge t (by dsimp only; omega), backwardDiff_of_lt _ hk1_lt,
            seqConcat_apply_lt t t' hk, seqConcat_apply_ge t t' hge_next,
            (Fin.ext (by dsimp only; omega) :
              (⟨k.val, hk⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩),
            (Fin.ext (by dsimp only; omega) :
              (⟨k.val + 1 - M, Nat.sub_lt_left_of_lt_add hge_next hk1_lt⟩ : Fin M') = ⟨0, hM'⟩),
            hjoin_idx, Set.sdiff_self]
      have hlhs : evenMask (seqConcat t₁ t₁') k = evenMask t₁ ⟨k.val, hk⟩ := by
        dsimp only [evenMask]; rw [seqConcat_apply_lt t₁ t₁' hk]
      rw [hlhs, hrhs, hreg.evenMask_eq]
    · have hge : M ≤ k.val := Nat.le_of_not_lt hk
      let j : Fin M' := ⟨k.val - M, Nat.sub_lt_left_of_lt_add hge k.isLt⟩
      have hmod : k.val % 2 = j.val % 2 := by change k.val % 2 = (k.val - M) % 2; omega
      have hrhs : backwardDiff (seqConcat t t') k = backwardDiff t' j := by
        by_cases hj1 : j.val + 1 < M'
        · have hk1_lt : k.val + 1 < M + M' := by change k.val - M + 1 < M' at hj1; omega
          have hge_next : M ≤ (⟨k.val + 1, hk1_lt⟩ : Fin (M + M')).val := by dsimp only; omega
          rw [backwardDiff_of_lt _ hk1_lt, backwardDiff_of_lt t' hj1,
            seqConcat_apply_ge t t' hge, seqConcat_apply_ge t t' hge_next]
          exact congrArg (t' j \ t' ·) (Fin.ext (by change k.val + 1 - M = k.val - M + 1; omega))
        · rw [backwardDiff_of_ge _ (by change ¬ (k.val - M + 1 < M') at hj1; omega),
            backwardDiff_of_ge t' (Nat.le_of_not_lt hj1)]
      rw [evenMask_def, hmod, seqConcat_apply_ge t₁ t₁' hge, ← evenMask_def, hrhs,
        hreg'.evenMask_eq]
theorem isRegularSoulSeq_image_swapXY_iff {M : ℕ} {t t₁ : Fin M → Set Plane} :
    IsRegularSoulSeq (fun k ↦ swapXY '' t k) (fun k ↦ swapXY '' t₁ k) ↔ IsRegularSoulSeq t t₁ := by
  rw [isRegularSoulSeq_iff, isRegularSoulSeq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr isSoulSeq_image_swapXY_iff
    (and_congr ?_ ?_) <;>
    simp [funext_iff, oddMask_image, evenMask_image, forwardDiff_image_swapXY,
      backwardDiff_image_swapXY, Set.image_eq_image swapXY_injective]
theorem isRegularSoulSeq_image_reflectX_iff {M : ℕ} {t t₁ : Fin M → Set Plane} :
    IsRegularSoulSeq (fun k ↦ reflectX '' t k) (fun k ↦ reflectX '' t₁ k) ↔
      IsRegularSoulSeq t t₁ := by
  rw [isRegularSoulSeq_iff, isRegularSoulSeq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr isSoulSeq_image_reflectX_iff
    (and_congr ?_ ?_) <;>
    simp [funext_iff, oddMask_image, evenMask_image, forwardDiff_image_reflectX,
      backwardDiff_image_reflectX, Set.image_eq_image reflectX_injective]

/-! ### 3. Sequence precedence ($\prec_{\mathbf{s}}$), consistency, and soul populations -/

/-- Precedence relation $\mathbf{q} \prec_{\mathbf{s}} \mathbf{r}$ on set sequences. -/
def seqPrec {m : ℕ} (s q r : Fin m → Set Plane) : Prop :=
  ∀ k l : Fin m, k < l → q k = r l ∨ AreSeparated (q k) (r l) ∨
    q k ⊆ (⋃ i ∈ Finset.Ioo k l, s i) ∨ r l ⊆ (⋃ i ∈ Finset.Ioo k l, s i)
theorem seqPrec_def {m : ℕ} (s q r : Fin m → Set Plane) :
    seqPrec s q r = (∀ k l : Fin m, k < l → q k = r l ∨ AreSeparated (q k) (r l) ∨
      q k ⊆ (⋃ i ∈ Finset.Ioo k l, s i) ∨ r l ⊆ (⋃ i ∈ Finset.Ioo k l, s i)) := by rfl
@[simp, grind =] theorem seqPrec_iff {m : ℕ} {s q r : Fin m → Set Plane} :
    seqPrec s q r ↔ ∀ k l : Fin m, k < l → q k = r l ∨ AreSeparated (q k) (r l) ∨
      q k ⊆ (⋃ i ∈ Finset.Ioo k l, s i) ∨ r l ⊆ (⋃ i ∈ Finset.Ioo k l, s i) := by rfl
theorem iUnion_Ioo_eq_empty_of_le_succ {m : ℕ} (s : Fin m → Set Plane) {k l : Fin m}
    (hkl : l.val ≤ k.val + 1) : (⋃ i ∈ Finset.Ioo k l, s i) = ∅ := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun _ ⟨hki, hil⟩ ↦ absurd (Fin.lt_def.mp hil) (by have := Fin.lt_def.mp hki; omega)
theorem iUnion_Ioo_eq_seqUnion {m : ℕ} (s : Fin m → Set Plane) {k l : Fin m}
    (hkl : k.val + 2 ≤ l.val) : (⋃ i ∈ Finset.Ioo k l, s i) =
      seqUnion s ⟨k.val + 1, by omega⟩ ⟨l.val - 1, by omega⟩ := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_Ioo, mem_seqUnion_iff, Fin.lt_def, Fin.le_def]
  exact ⟨fun ⟨i, ⟨h1, h2⟩, hx⟩ ↦ ⟨i, by omega, by omega, hx⟩,
    fun ⟨i, h1, h2, hx⟩ ↦ ⟨i, ⟨by omega, by omega⟩, hx⟩⟩
theorem seqPrec.mono_base {m : ℕ} {s₁ s₂ q r : Fin m → Set Plane} (h : seqPrec s₁ q r)
    (hs : ∀ i, s₁ i ⊆ s₂ i) : seqPrec s₂ q r := fun k l hkl ↦ by
  have hsub : (⋃ i ∈ Finset.Ioo k l, s₁ i) ⊆ (⋃ i ∈ Finset.Ioo k l, s₂ i) :=
    Set.iUnion₂_mono fun i _ ↦ hs i
  exact (h k l hkl).imp_right (Or.imp_right (Or.imp (·.trans hsub) (·.trans hsub)))
private theorem seqPrec_image_of_inj {m : ℕ} {f : Plane → Plane} (hf : Function.Injective f)
    (hsep : ∀ {a b : Set Plane}, AreSeparated (f '' a) (f '' b) ↔ AreSeparated a b)
    {s q r : Fin m → Set Plane} :
    seqPrec (fun i ↦ f '' s i) (fun i ↦ f '' q i) (fun i ↦ f '' r i) ↔ seqPrec s q r := by
  rw [seqPrec_iff, seqPrec_iff]
  refine forall₂_congr fun k l ↦ imp_congr_right fun _ ↦ ?_
  rw [← Set.image_iUnion₂ f, Set.image_eq_image hf, hsep, Set.image_subset_image_iff hf,
    Set.image_subset_image_iff hf]
theorem seqPrec_image_swapXY_iff {m : ℕ} {s q r : Fin m → Set Plane} :
    seqPrec (fun i ↦ swapXY '' s i) (fun i ↦ swapXY '' q i) (fun i ↦ swapXY '' r i) ↔
      seqPrec s q r := seqPrec_image_of_inj swapXY_injective areSeparated_image_swapXY_iff
theorem seqPrec_image_reflectX_iff {m : ℕ} {s q r : Fin m → Set Plane} :
    seqPrec (fun i ↦ reflectX '' s i) (fun i ↦ reflectX '' q i) (fun i ↦ reflectX '' r i) ↔
      seqPrec s q r := seqPrec_image_of_inj reflectX_injective areSeparated_image_reflectX_iff

/-- A soul sequence $\langle \mathbf{t}, \mathbf{t}_1 \rangle$ is consistent if
$\mathbf{t}_1 |_{-1} \prec_{\mathbf{t}} \mathbf{t}_1 |_1$. -/
def IsConsistentSoulSeq {M : ℕ} (t t₁ : Fin M → Set Plane) : Prop :=
  IsSoulSeq t t₁ ∧ seqPrec t (evenMask t₁) (oddMask t₁)
theorem isConsistentSoulSeq_def {M : ℕ} (t t₁ : Fin M → Set Plane) :
    IsConsistentSoulSeq t t₁ = (IsSoulSeq t t₁ ∧ seqPrec t (evenMask t₁) (oddMask t₁)) := by rfl
@[simp, grind =] theorem isConsistentSoulSeq_iff {M : ℕ} {t t₁ : Fin M → Set Plane} :
    IsConsistentSoulSeq t t₁ ↔ IsSoulSeq t t₁ ∧ seqPrec t (evenMask t₁) (oddMask t₁) := by rfl
theorem isConsistentSoulSeq_image_swapXY_iff {M : ℕ} {t t₁ : Fin M → Set Plane} :
    IsConsistentSoulSeq (fun k ↦ swapXY '' t k) (fun k ↦ swapXY '' t₁ k) ↔
      IsConsistentSoulSeq t t₁ := by
  rw [isConsistentSoulSeq_iff, isConsistentSoulSeq_iff, funext (evenMask_image swapXY t₁),
    funext (oddMask_image swapXY t₁), isSoulSeq_image_swapXY_iff, seqPrec_image_swapXY_iff]
theorem isConsistentSoulSeq_image_reflectX_iff {M : ℕ} {t t₁ : Fin M → Set Plane} :
    IsConsistentSoulSeq (fun k ↦ reflectX '' t k) (fun k ↦ reflectX '' t₁ k) ↔
      IsConsistentSoulSeq t t₁ := by
  rw [isConsistentSoulSeq_iff, isConsistentSoulSeq_iff, funext (evenMask_image reflectX t₁),
    funext (oddMask_image reflectX t₁), isSoulSeq_image_reflectX_iff, seqPrec_image_reflectX_iff]

/-- A soul sequence $\langle \mathbf{t}, \mathbf{t}_1 \rangle$ is a population of souls if it is
both regular and consistent. -/
def IsSoulPopulation {M : ℕ} (t t₁ : Fin M → Set Plane) : Prop :=
  IsRegularSoulSeq t t₁ ∧ IsConsistentSoulSeq t t₁
theorem isSoulPopulation_def {M : ℕ} (t t₁ : Fin M → Set Plane) :
    IsSoulPopulation t t₁ = (IsRegularSoulSeq t t₁ ∧ IsConsistentSoulSeq t t₁) := by rfl
@[simp, grind =] theorem isSoulPopulation_iff {M : ℕ} {t t₁ : Fin M → Set Plane} :
    IsSoulPopulation t t₁ ↔ IsRegularSoulSeq t t₁ ∧ IsConsistentSoulSeq t t₁ := by rfl
theorem IsSoulPopulation.isRegularSoulSeq {M : ℕ} {t t₁ : Fin M → Set Plane}
    (h : IsSoulPopulation t t₁) : IsRegularSoulSeq t t₁ := h.1
theorem IsSoulPopulation.isConsistentSoulSeq {M : ℕ} {t t₁ : Fin M → Set Plane}
    (h : IsSoulPopulation t t₁) : IsConsistentSoulSeq t t₁ := h.2
theorem IsSoulPopulation.isSoulSeq {M : ℕ} {t t₁ : Fin M → Set Plane}
    (h : IsSoulPopulation t t₁) : IsSoulSeq t t₁ := h.1.isSoulSeq
theorem IsSoulPopulation.seqPrec_diff {M : ℕ} {t t₁ : Fin M → Set Plane}
    (h : IsSoulPopulation t t₁) : seqPrec t (backwardDiff t) (forwardDiff t) := by
  have hp := h.2.2; rwa [h.1.evenMask_eq, h.1.oddMask_eq] at hp
theorem isSoulPopulation_image_swapXY_iff {M : ℕ} {t t₁ : Fin M → Set Plane} :
    IsSoulPopulation (fun k ↦ swapXY '' t k) (fun k ↦ swapXY '' t₁ k) ↔
      IsSoulPopulation t t₁ := by
  rw [isSoulPopulation_iff, isSoulPopulation_iff, isRegularSoulSeq_image_swapXY_iff,
    isConsistentSoulSeq_image_swapXY_iff]
theorem isSoulPopulation_image_reflectX_iff {M : ℕ} {t t₁ : Fin M → Set Plane} :
    IsSoulPopulation (fun k ↦ reflectX '' t k) (fun k ↦ reflectX '' t₁ k) ↔
      IsSoulPopulation t t₁ := by
  rw [isSoulPopulation_iff, isSoulPopulation_iff, isRegularSoulSeq_image_reflectX_iff,
    isConsistentSoulSeq_image_reflectX_iff]

/-- For any $T \in \mathcal{T}$, $((T, \emptyset), (T, \emptyset))$ forms a population of souls. -/
theorem isSoulPopulation_const_two {T : Set Plane} (hT : T ∈ compactConvexBodies) :
    IsSoulPopulation (fun _ : Fin 2 ↦ T) (fun _ : Fin 2 ↦ ∅) := by
  have hsoul : IsSoulSeq (fun _ : Fin 2 ↦ T) (fun _ : Fin 2 ↦ ∅) := fun _ ↦
    isSoul_iff.mpr ⟨Set.empty_subset T, hT, by simpa using hT⟩
  refine ⟨⟨by decide, ⟨1, rfl⟩, hsoul, ?_, ?_⟩, hsoul, fun _ _ _ ↦
    Or.inl (by simp [evenMask_def, oddMask_def])⟩
  · funext k; rw [oddMask_def, forwardDiff_def]; split_ifs <;> simp
  · funext k; rw [evenMask_def, backwardDiff_def]; split_ifs <;> simp

/-! ### 4. Convexity of the union of two bodies with separated symmetric differences -/

private theorem concave_chord_err {g : ℝ → ℝ} {x x' e ε M : ℝ} (hM_pos : 0 < M)
    (hge_e : |g e - g x| ≤ M) (hd : |x' - x| < ε * |e - x| / M) (hne : x ≠ e)
    (h_between : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * x + θ * e = x' ∧
      (1 - θ) * g x + θ * g e ≤ g x') : g x - ε < g x' := by
  obtain ⟨θ, hθ0, _, hcomb, hconc⟩ := h_between
  have hex_pos : 0 < |e - x| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hθ_eq : θ * |e - x| = |x' - x| := by
    rw [show x' - x = θ * (e - x) by linear_combination -hcomb, abs_mul, abs_of_nonneg hθ0]
  have hmul : (θ * |e - x|) * M < ε * |e - x| := hθ_eq ▸ (lt_div_iff₀ hM_pos).mp hd
  have hθM : θ * M < ε := lt_of_mul_lt_mul_right (by linarith : (θ * M) * |e - x| < ε * |e - x|)
    hex_pos.le
  have h_err : θ * |g e - g x| < ε := (mul_le_mul_of_nonneg_left hge_e hθ0).trans_lt hθM
  linarith [mul_le_mul_of_nonneg_left (neg_abs_le (g e - g x)) hθ0]

private theorem supFiber_exists {S : Set Plane} (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (a₀ v w : Plane) (hv : v ≠ 0)
    (hne : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ, a₀ + y • v + x • w ∈ S) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, a₀ + g x • v + x • w ∈ S) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, a₀ + y • v + x • w ∈ S → y ≤ g x) := by
  let Ψ : ℝ × ℝ → Plane := fun p ↦ a₀ + p.2 • v + p.1 • w
  have hΨ_cont : Continuous Ψ := (continuous_const.add (continuous_snd.smul continuous_const)).add
    (continuous_fst.smul continuous_const)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS_comp.isBounded
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv; let B : ℝ := (|R| + ‖a₀‖ + ‖w‖) / ‖v‖
  have hB_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, Ψ (x, y) ∈ S → y ∈ Set.Icc (-B) B := by
    intro x hx y hy; refine abs_le.mp ((le_div_iff₀ hv_pos).mpr ?_)
    rw [show |y| * ‖v‖ = ‖y • v‖ by rw [norm_smul, Real.norm_eq_abs],
      show y • v = Ψ (x, y) - a₀ - x • w by dsimp only [Ψ]; abel]
    have hx_norm : ‖x • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hx.1]; exact mul_le_of_le_one_left (norm_nonneg w) hx.2
    linarith [(hR _ hy).trans (le_abs_self R), norm_sub_le (Ψ (x, y) - a₀) (x • w),
      norm_sub_le (Ψ (x, y)) a₀]
  let F : ℝ → Set ℝ := fun x ↦ { y : ℝ | Ψ (x, y) ∈ S }
  have hF_comp : ∀ x ∈ Set.Icc (0 : ℝ) 1, IsCompact (F x) := fun x hx ↦
    isCompact_Icc.of_isClosed_subset
      (hS_comp.isClosed.preimage (hΨ_cont.comp (continuous_const.prodMk continuous_id)))
      (hB_bound x hx)
  let g : ℝ → ℝ := fun x ↦ sSup (F x)
  have hg_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ∈ F x := fun x hx ↦ (hF_comp x hx).sSup_mem (hne x hx)
  have hg_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, y ∈ F x → y ≤ g x := fun x hx _ hy ↦
    le_csSup (hF_comp x hx).bddAbove hy
  have hg_conc : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x₂ ∈ Set.Icc (0 : ℝ) 1,
      ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ → u₁ + u₂ = 1 →
        u₁ * g x₁ + u₂ * g x₂ ≤ g (u₁ * x₁ + u₂ * x₂) := fun x₁ hx₁ x₂ hx₂ u₁ u₂ hu₁ hu₂ hu ↦
    hg_le _ ⟨by nlinarith [hx₁.1, hx₂.1], by nlinarith [hx₁.2, hx₂.2]⟩ _ <| by
      change Ψ (u₁ * x₁ + u₂ * x₂, u₁ * g x₁ + u₂ * g x₂) ∈ S
      rw [show Ψ (u₁ * x₁ + u₂ * x₂, u₁ * g x₁ + u₂ * g x₂) =
          u₁ • Ψ (x₁, g x₁) + u₂ • Ψ (x₂, g x₂) by
        ext i; fin_cases i <;> simp [Ψ] <;> linear_combination -(a₀ _) * hu]
      exact hS_conv (hg_mem x₁ hx₁) (hg_mem x₂ hx₂) hu₁ hu₂ hu
  refine ⟨g, Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ?_, hg_mem, hg_le⟩
  let C : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (g x + ε / 2) B) ∩ Ψ ⁻¹' S
  have hC_comp : IsCompact C :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (hS_comp.isClosed.preimage hΨ_cont)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp
    (hC_comp.image continuous_fst).isClosed.isOpen_compl x
    (by rintro ⟨⟨x', y⟩, ⟨⟨_, hy_lo, _⟩, hyS⟩, rfl⟩; linarith [hg_le x' hx y hyS])
  let M_R : ℝ := |g 1 - g x| + 1; let M_L : ℝ := |g 0 - g x| + 1
  let δ_R : ℝ := if x < 1 then ε * |1 - x| / M_R else 1
  let δ_L : ℝ := if 0 < x then ε * |0 - x| / M_L else 1
  have hδR_pos : 0 < δ_R := by
    dsimp only [δ_R]; split_ifs with hx1
    · exact div_pos (mul_pos hε (abs_pos.mpr (sub_ne_zero.mpr hx1.ne'))) (by positivity)
    · exact zero_lt_one
  have hδL_pos : 0 < δ_L := by
    dsimp only [δ_L]; split_ifs with hx0
    · exact div_pos (mul_pos hε (abs_pos.mpr (sub_ne_zero.mpr hx0.ne))) (by positivity)
    · exact zero_lt_one
  refine ⟨min δ₁ (min δ_R δ_L), lt_min hδ₁ (lt_min hδR_pos hδL_pos), fun x' hx' hdist ↦ ?_⟩
  have hlt_up : g x' < g x + ε := by
    have hx'_notC := hball₁ (lt_of_lt_of_le hdist (min_le_left _ _))
    by_contra hge; exact hx'_notC ⟨(x', g x'),
      ⟨⟨hx', by linarith, (hB_bound x' hx' (g x') (hg_mem x' hx')).2⟩, hg_mem x' hx'⟩, rfl⟩
  have hlt_lo : g x - ε < g x' := by
    rcases le_total x x' with hxx' | hx'x
    · by_cases hx1 : x < 1
      · have hd : |x' - x| < ε * |1 - x| / M_R := by
          have h := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
          dsimp only [δ_R] at h; split_ifs at h; rwa [Real.dist_eq] at h
        have h1x : 0 < 1 - x := sub_pos.mpr hx1; let θ : ℝ := (x' - x) / (1 - x)
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hxx') h1x.le
        have hθ1 : θ ≤ 1 := (div_le_one h1x).mpr (by linarith [hx'.2])
        have hcomb : (1 - θ) * x + θ * 1 = x' := by dsimp only [θ]; field_simp; ring
        exact concave_chord_err (by positivity) (by dsimp only [M_R]; linarith) hd hx1.ne
          ⟨θ, hθ0, hθ1, hcomb, hcomb ▸ hg_conc x hx 1 ⟨zero_le_one, le_rfl⟩ (1 - θ) θ
            (sub_nonneg.mpr hθ1) hθ0 (by ring)⟩
      · rw [show x' = x by linarith [hx.2, hx'.2]]; linarith
    · by_cases hx0 : 0 < x
      · have hd : |x' - x| < ε * |0 - x| / M_L := by
          have h := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
          dsimp only [δ_L] at h; split_ifs at h; rwa [Real.dist_eq] at h
        let θ : ℝ := (x - x') / x
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx'x) hx0.le
        have hθ1 : θ ≤ 1 := (div_le_one hx0).mpr (by linarith [hx'.1])
        have hcomb : (1 - θ) * x + θ * 0 = x' := by dsimp only [θ]; field_simp; ring
        exact concave_chord_err (by positivity) (by dsimp only [M_L]; linarith) hd hx0.ne'
          ⟨θ, hθ0, hθ1, hcomb, hcomb ▸ hg_conc x hx 0 ⟨le_rfl, zero_le_one⟩ (1 - θ) θ
            (sub_nonneg.mpr hθ1) hθ0 (by ring)⟩
      · rw [show x' = x by linarith [hx.1, hx'.1]]; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private theorem convex_comb_mem_union_of_separated_sdiff {t t' : Set Plane}
    (ht_comp : IsCompact t) (ht_conv : Convex ℝ t) (ht'_comp : IsCompact t')
    (ht'_conv : Convex ℝ t') (hsep : AreSeparated (t \ t') (t' \ t)) {c a b : Plane}
    (hc : c ∈ t ∩ t') (ha : a ∈ t) (hb : b ∈ t') (hab : a ≠ b)
    {y₀ : ℝ} (hy₀_pos : 0 < y₀) (hy₀_lt : y₀ < 1) : (1 - y₀) • a + y₀ • b ∈ t ∪ t' := by
  by_contra hy₀_not
  have hv_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hv_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hv_ne
  obtain ⟨g, hg_cont, hg_mem, hg_le⟩ := supFiber_exists ht_comp ht_conv a (b - a) (c - a) hv_ne
    fun x hx ↦ ⟨0, by
      rw [show a + (0 : ℝ) • (b - a) + x • (c - a) = (1 - x) • a + x • c by
        ext i; fin_cases i <;> simp <;> ring]
      exact ht_conv ha hc.1 (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)⟩
  obtain ⟨g_neg, hg_neg_cont, hg_neg_mem, hg_neg_le⟩ :=
    supFiber_exists ht'_comp ht'_conv a (-(b - a)) (c - a) (neg_ne_zero.mpr hv_ne)
      fun x hx ↦ ⟨-(1 - x), by
        rw [show a + (-(1 - x)) • (-(b - a)) + x • (c - a) = (1 - x) • b + x • c by
          ext i; fin_cases i <;> simp <;> ring]
        exact ht'_conv hb hc.2 (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)⟩
  let g' : ℝ → ℝ := fun x ↦ -g_neg x
  have hg'_cont : ContinuousOn g' (Set.Icc (0 : ℝ) 1) := hg_neg_cont.neg
  have hg'_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, a + g' x • (b - a) + x • (c - a) ∈ t' := fun x hx ↦ by
    have hm := hg_neg_mem x hx; rwa [smul_neg, ← neg_smul] at hm
  have hg'_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, a + y • (b - a) + x • (c - a) ∈ t' →
      g' x ≤ y := fun x hx y hy ↦ by
    have hy' : a + (-y) • (-(b - a)) + x • (c - a) ∈ t' := by rwa [smul_neg, neg_smul, neg_neg]
    have hle := hg_neg_le x hx (-y) hy'; dsimp only [g']; linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h_line : ∀ y : ℝ, a + y • (b - a) + (0 : ℝ) • (c - a) = (1 - y) • a + y • b := by
    intro y; ext i; fin_cases i <;> simp <;> ring
  have hg0_lt : g 0 < y₀ := by
    by_contra hge; have hy₀_le : y₀ ≤ g 0 := not_lt.mp hge
    have hg0_pos : 0 < g 0 := lt_of_lt_of_le hy₀_pos hy₀_le; let θ : ℝ := y₀ / g 0
    have hpt : (1 - y₀) • a + y₀ • b = (1 - θ) • a + θ • ((1 - g 0) • a + g 0 • b) := by
      have hmul : θ * g 0 = y₀ := div_mul_cancel₀ y₀ hg0_pos.ne'
      rw [smul_add, smul_smul, smul_smul, hmul, ← add_assoc, ← add_smul,
        show (1 - θ) + θ * (1 - g 0) = 1 - y₀ by rw [mul_sub, mul_one, hmul]; ring]
    exact hy₀_not (Or.inl (hpt ▸ ht_conv ha (h_line (g 0) ▸ hg_mem 0 h0_mem)
      (sub_nonneg.mpr ((div_le_one hg0_pos).mpr hy₀_le))
      (div_nonneg hy₀_pos.le hg0_pos.le) (by ring)))
  have hy₀_lt_g'0 : y₀ < g' 0 := by
    by_contra hle; have hg'0_le : g' 0 ≤ y₀ := not_lt.mp hle
    have hden_pos : 0 < 1 - g' 0 := by linarith
    let θ : ℝ := (y₀ - g' 0) / (1 - g' 0)
    have hpt : (1 - y₀) • a + y₀ • b = (1 - θ) • ((1 - g' 0) • a + g' 0 • b) + θ • b := by
      have hcomb : (1 - θ) * g' 0 + θ = y₀ := by dsimp only [θ]; field_simp; ring
      rw [smul_add, smul_smul, smul_smul, show (1 - θ) * (1 - g' 0) = 1 - y₀ by
        linear_combination -hcomb, add_assoc, ← add_smul, hcomb]
    exact hy₀_not (Or.inr (hpt ▸ ht'_conv (h_line (g' 0) ▸ hg'_mem 0 h0_mem) hb
      (sub_nonneg.mpr ((div_le_one hden_pos).mpr (by linarith)))
      (div_nonneg (sub_nonneg.mpr hg'0_le) hden_pos.le) (by ring)))
  have hc_line : a + (0 : ℝ) • (b - a) + (1 : ℝ) • (c - a) = c := by ext i; fin_cases i <;> simp
  have hg1_nonneg : 0 ≤ g 1 := hg_le 1 h1_mem 0 (by rw [hc_line]; exact hc.1)
  have hg'1_nonpos : g' 1 ≤ 0 := hg'_le 1 h1_mem 0 (by rw [hc_line]; exact hc.2)
  obtain ⟨δ, hδ, hδ_le⟩ := areSeparated_iff_exists_pos_le.mp hsep
  let ε : ℝ := min ((g' 0 - g 0) / 2) (δ / (2 * ‖b - a‖))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ (by positivity))
  have hε_mem : ε ∈ Set.Icc (g' 1 - g 1) (g' 0 - g 0) :=
    ⟨by linarith, (min_le_left _ _).trans (by linarith)⟩
  obtain ⟨x, hx, hx_eq⟩ := intermediate_value_Icc' zero_le_one (hg'_cont.sub hg_cont) hε_mem
  rw [Pi.sub_apply] at hx_eq; have hlt_x : g x < g' x := by linarith
  let p_t : Plane := a + g x • (b - a) + x • (c - a)
  let p_t' : Plane := a + g' x • (b - a) + x • (c - a)
  have hdist_ge : δ ≤ ‖p_t' - p_t‖ := hδ_le p_t'
    ⟨hg'_mem x hx, fun h_in ↦ absurd (hg_le x hx (g' x) h_in) (not_le.mpr hlt_x)⟩ p_t
    ⟨hg_mem x hx, fun h_in ↦ absurd (hg'_le x hx (g x) h_in) (not_le.mpr hlt_x)⟩
  have hdiff_eq : p_t' - p_t = ε • (b - a) := by
    dsimp only [p_t', p_t]
    rw [show (a + g' x • (b - a) + x • (c - a)) - (a + g x • (b - a) + x • (c - a)) =
      (g' x - g x) • (b - a) by rw [sub_smul]; abel, hx_eq]
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hε_pos.le] at hdist_ge
  have hε_bound : ε * ‖b - a‖ ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le).trans_eq (by field_simp)
  linarith

/-- If $t, t' \in \mathcal{T}$ have separated differences $t \setminus t'$ and $t' \setminus t$
and nonempty intersection $t \cap t'$, then $t \cup t' \in \mathcal{T}$. -/
theorem union_mem_compactConvexBodies_of_separated_sdiff {t t' : Set Plane}
    (ht : t ∈ compactConvexBodies) (ht' : t' ∈ compactConvexBodies)
    (hsep : AreSeparated (t \ t') (t' \ t)) (hne : (t ∩ t').Nonempty) :
    t ∪ t' ∈ compactConvexBodies := by
  rcases mem_compactConvexBodies_iff.mp ht with ⟨ht_comp, ht_conv, ht_int⟩
  rcases mem_compactConvexBodies_iff.mp ht' with ⟨ht'_comp, ht'_conv, _⟩; rcases hne with ⟨c, hc⟩
  refine mem_compactConvexBodies_iff.mpr ⟨ht_comp.union ht'_comp, fun p hp q hq u v hu hv huv ↦ ?_,
    ht_int.mono (interior_mono Set.subset_union_left)⟩
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_add] at huv; subst huv; simp [hq]
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [add_zero] at huv; subst huv; simp [hp]
  rcases eq_or_ne p q with rfl | hpq
  · rw [← add_smul, huv, one_smul]; exact hp
  rcases hp with hpt | hpt'
  · rcases hq with hqt | hqt'
    · exact Or.inl (ht_conv hpt hqt hu hv huv)
    · rw [show u = 1 - v by linarith]
      exact convex_comb_mem_union_of_separated_sdiff ht_comp ht_conv ht'_comp ht'_conv hsep hc
        hpt hqt' hpq hv_pos (by linarith)
  · rcases hq with hqt | hqt'
    · rw [add_comm (u • p), show v = 1 - u by linarith]
      exact convex_comb_mem_union_of_separated_sdiff ht_comp ht_conv ht'_comp ht'_conv hsep hc
        hqt hpt' hpq.symm hu_pos (by linarith)
    · exact Or.inr (ht'_conv hpt' hqt' hu hv huv)

/-! ### 5. Soul populations yield set populations -/

/-- In a population of souls, every adjacent pair of bases $t(k)$ and $t(k + 1)$ has nonempty
intersection. -/
theorem isSoulPopulation_inter_adj_nonempty {M : ℕ} {t t₁ : Fin M → Set Plane}
    (hpop : IsSoulPopulation t t₁) {k : ℕ} (hk : k + 1 < M) :
    (t ⟨k, Nat.lt_of_succ_lt hk⟩ ∩ t ⟨k + 1, hk⟩).Nonempty :=
  nonempty_of_mem_compactConvexBodies (isRegularSoulSeq_inter_adj_mem hpop.isRegularSoulSeq hk)

/-- In a population of souls, $t(k) \setminus t(k + 1)$ and $t(k + 1) \setminus t(k)$ are
separated. -/
theorem isSoulPopulation_sdiff_adj_separated {M : ℕ} {t t₁ : Fin M → Set Plane}
    (hpop : IsSoulPopulation t t₁) {k : ℕ} (hk : k + 1 < M) :
    AreSeparated (t ⟨k, Nat.lt_of_succ_lt hk⟩ \ t ⟨k + 1, hk⟩)
      (t ⟨k + 1, hk⟩ \ t ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  let k₀ : Fin M := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin M := ⟨k + 1, hk⟩
  have hprec := hpop.seqPrec_diff k₀ k₁ (Fin.lt_def.mpr (Nat.lt_succ_self k))
  rw [backwardDiff_of_lt t hk, forwardDiff_succ t hk,
    iUnion_Ioo_eq_empty_of_le_succ t (le_refl (k + 1))] at hprec
  rcases hprec with heq | hsep | hsub0 | hsub1
  · have h_empty : t k₀ \ t k₁ = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]; exact fun hx ↦ hx.2 (heq ▸ hx).1
    rw [h_empty]; exact areSeparated_empty_left _
  · exact hsep
  · rw [Set.subset_empty_iff.mp hsub0]; exact areSeparated_empty_left _
  · rw [Set.subset_empty_iff.mp hsub1]; exact areSeparated_empty_right _

/-- In a population of souls, for $k + 2 \le l$, the outer remainders
$t(k) \setminus t([k + 1, l - 1])$ and $t(l) \setminus t([k + 1, l - 1])$ coincide or are
separated. -/
theorem isSoulPopulation_outer_sdiff_eq_or_separated {M : ℕ} {t t₁ : Fin M → Set Plane}
    (hpop : IsSoulPopulation t t₁) {k l : Fin M} (hkl : k.val + 2 ≤ l.val) :
    t k \ seqUnion t ⟨k.val + 1, by omega⟩ ⟨l.val - 1, by omega⟩ =
      t l \ seqUnion t ⟨k.val + 1, by omega⟩ ⟨l.val - 1, by omega⟩ ∨
    AreSeparated (t k \ seqUnion t ⟨k.val + 1, by omega⟩ ⟨l.val - 1, by omega⟩)
      (t l \ seqUnion t ⟨k.val + 1, by omega⟩ ⟨l.val - 1, by omega⟩) := by
  let k₁ : Fin M := ⟨k.val + 1, by omega⟩; let l₁ : Fin M := ⟨l.val - 1, by omega⟩
  let mid : Set Plane := seqUnion t k₁ l₁
  have hk₁_mid : t k₁ ⊆ mid := fun _ hx ↦
    mem_seqUnion_iff.mpr ⟨k₁, le_rfl, Fin.le_def.mpr (by dsimp only [k₁, l₁]; omega), hx⟩
  have hl₁_mid : t l₁ ⊆ mid := fun _ hx ↦
    mem_seqUnion_iff.mpr ⟨l₁, Fin.le_def.mpr (by dsimp only [k₁, l₁]; omega), le_rfl, hx⟩
  have hp_eq : t k \ mid = backwardDiff t k \ mid := by
    rw [backwardDiff_of_lt t (by omega : k.val + 1 < M)]
    ext x; have hsub := @hk₁_mid x; simp only [Set.mem_sdiff] at hsub ⊢; tauto
  have hq_eq : t l \ mid = forwardDiff t l \ mid := by
    rw [forwardDiff_of_pos t (by omega : 0 < l.val)]
    ext x; have hsub := @hl₁_mid x; simp only [Set.mem_sdiff] at hsub ⊢; tauto
  have hprec := hpop.seqPrec_diff k l (Fin.lt_def.mpr (by omega))
  rw [iUnion_Ioo_eq_seqUnion t hkl] at hprec
  change backwardDiff t k = forwardDiff t l ∨ AreSeparated (backwardDiff t k) (forwardDiff t l) ∨
    backwardDiff t k ⊆ mid ∨ forwardDiff t l ⊆ mid at hprec
  rw [hp_eq, hq_eq]
  rcases hprec with heq | hsep | hsub_k | hsub_l
  · exact Or.inl (heq ▸ rfl)
  · exact Or.inr (hsep.mono Set.sdiff_subset Set.sdiff_subset)
  · rw [sdiff_eq_bot_iff.mpr hsub_k]; exact Or.inr (areSeparated_empty_left _)
  · rw [sdiff_eq_bot_iff.mpr hsub_l]; exact Or.inr (areSeparated_empty_right _)

/-- Any sequence of compact convex bodies satisfying the adjacent intersection, adjacent
separation, and outer remainder conditions forms a population of sets. -/
theorem isSetPopulation_of_adj_and_outer_conditions {M : ℕ} {t : Fin M → Set Plane}
    (ht : ∀ k : Fin M, t k ∈ compactConvexBodies)
    (hadj_ne : ∀ (k : ℕ) (hk : k + 1 < M),
      (t ⟨k, Nat.lt_of_succ_lt hk⟩ ∩ t ⟨k + 1, hk⟩).Nonempty)
    (hadj_sep : ∀ (k : ℕ) (hk : k + 1 < M),
      AreSeparated (t ⟨k, Nat.lt_of_succ_lt hk⟩ \ t ⟨k + 1, hk⟩)
        (t ⟨k + 1, hk⟩ \ t ⟨k, Nat.lt_of_succ_lt hk⟩))
    (houter : ∀ (k l : Fin M) (hkl : k.val + 2 ≤ l.val),
      t k \ seqUnion t ⟨k.val + 1, by omega⟩ ⟨l.val - 1, by omega⟩ =
        t l \ seqUnion t ⟨k.val + 1, by omega⟩ ⟨l.val - 1, by omega⟩ ∨
      AreSeparated (t k \ seqUnion t ⟨k.val + 1, by omega⟩ ⟨l.val - 1, by omega⟩)
        (t l \ seqUnion t ⟨k.val + 1, by omega⟩ ⟨l.val - 1, by omega⟩)) :
    IsSetPopulation t := by
  have hmain : ∀ (d : ℕ) (k l : Fin M), k ≤ l → l.val - k.val = d →
      seqUnion t k l ∈ compactConvexBodies := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k l hkl hd; have hkl_val : k.val ≤ l.val := Fin.le_def.mp hkl
      rcases d with _ | _ | d'
      · rw [Fin.ext (by omega : k.val = l.val), seqUnion_self]; exact ht l
      · have hl_eq : l.val = k.val + 1 := by omega
        have hk1 : k.val + 1 < M := hl_eq ▸ l.isLt
        have hunion : seqUnion t k l = t k ∪ t l := by
          ext x; simp only [mem_seqUnion_iff, Set.mem_union, Fin.le_def]
          refine ⟨fun ⟨i, hi1, hi2, hx⟩ ↦ ?_, fun h ↦ h.elim
            (fun hx ↦ ⟨k, le_rfl, hkl_val, hx⟩) (fun hx ↦ ⟨l, hkl_val, le_rfl, hx⟩)⟩
          rcases (by omega : i.val = k.val ∨ i.val = l.val) with hi | hi
          · exact Or.inl ((Fin.ext hi : i = k) ▸ hx)
          · exact Or.inr ((Fin.ext hi : i = l) ▸ hx)
        rw [hunion, ← (Fin.ext rfl : (⟨k.val, Nat.lt_of_succ_lt hk1⟩ : Fin M) = k),
          ← (Fin.ext hl_eq.symm : (⟨k.val + 1, hk1⟩ : Fin M) = l)]
        exact union_mem_compactConvexBodies_of_separated_sdiff
          (ht _) (ht _) (hadj_sep k.val hk1) (hadj_ne k.val hk1)
      · have hge2 : k.val + 2 ≤ l.val := by omega
        let k₁ : Fin M := ⟨k.val + 1, by omega⟩; let l₁ : Fin M := ⟨l.val - 1, by omega⟩
        let A : Set Plane := seqUnion t k l₁; let B : Set Plane := seqUnion t k₁ l
        let mid : Set Plane := seqUnion t k₁ l₁
        have hA := ih (d' + 1) (by omega) k l₁ (Fin.le_def.mpr (by dsimp only [l₁]; omega))
          (by dsimp only [l₁]; omega)
        have hB := ih (d' + 1) (by omega) k₁ l (Fin.le_def.mpr (by dsimp only [k₁]; omega))
          (by dsimp only [k₁]; omega)
        have hmid := ih d' (by omega) k₁ l₁ (Fin.le_def.mpr (by dsimp only [k₁, l₁]; omega))
          (by dsimp only [k₁, l₁]; omega)
        have hA_decomp : A = t k ∪ mid := by
          ext x; simp only [A, mid, mem_seqUnion_iff, Set.mem_union, Fin.le_def]
          refine ⟨fun ⟨i, hi1, hi2, hx⟩ ↦ (eq_or_lt_of_le hi1).imp
            (fun hi ↦ (Fin.ext (Eq.symm hi) : i = k) ▸ hx)
            (fun _ ↦ ⟨i, by dsimp only [k₁]; omega, hi2, hx⟩),
            fun h ↦ h.elim (fun hx ↦ ⟨k, le_rfl, by dsimp only [l₁]; omega, hx⟩)
              (fun ⟨i, hi1, hi2, hx⟩ ↦ ⟨i, by dsimp only [k₁] at hi1; omega, hi2, hx⟩)⟩
        have hB_decomp : B = mid ∪ t l := by
          ext x; simp only [B, mid, mem_seqUnion_iff, Set.mem_union, Fin.le_def]
          refine ⟨fun ⟨i, hi1, hi2, hx⟩ ↦ (eq_or_lt_of_le hi2).symm.imp
            (fun _ ↦ ⟨i, hi1, by dsimp only [l₁]; omega, hx⟩)
            (fun hi ↦ (Fin.ext hi : i = l) ▸ hx),
            fun h ↦ h.elim (fun ⟨i, hi1, hi2, hx⟩ ↦ ⟨i, hi1, by dsimp only [l₁] at hi2; omega, hx⟩)
              (fun hx ↦ ⟨l, by dsimp only [k₁]; omega, le_rfl, hx⟩)⟩
        have hAB_eq : A ∪ B = seqUnion t k l := by
          ext x; simp only [A, B, Set.mem_union, mem_seqUnion_iff, Fin.le_def]
          refine ⟨fun h ↦ h.elim
            (fun ⟨i, hi1, hi2, hx⟩ ↦ ⟨i, hi1, by dsimp only [l₁] at hi2; omega, hx⟩)
            (fun ⟨i, hi1, hi2, hx⟩ ↦ ⟨i, by dsimp only [k₁] at hi1; omega, hi2, hx⟩),
            fun ⟨i, hi1, hi2, hx⟩ ↦ if hi_l : i.val ≤ l.val - 1 then Or.inl ⟨i, hi1, hi_l, hx⟩
              else Or.inr ⟨i, by dsimp only [k₁]; omega, hi2, hx⟩⟩
        rcases houter k l hge2 with heq_out | hsep_out
        · have htl_sub : t l ⊆ A := fun x hxl ↦ by
            by_cases hxm : x ∈ mid
            · rw [hA_decomp]; exact Or.inr hxm
            · have hx_out : x ∈ t k \ mid := heq_out.symm ▸ ⟨hxl, hxm⟩
              rw [hA_decomp]; exact Or.inl hx_out.1
          rw [← hAB_eq, hB_decomp, Set.union_eq_self_of_subset_right
            (Set.union_subset (hA_decomp ▸ Set.subset_union_right) htl_sub)]; exact hA
        · have hmid_inter : mid ⊆ A ∩ B := fun _ hx ↦ ⟨hA_decomp ▸ Or.inr hx, hB_decomp ▸ Or.inl hx⟩
          have hAB_sdiff : A \ B ⊆ t k \ mid := fun _ ⟨hxA, hxB⟩ ↦
            ⟨(hA_decomp ▸ hxA).resolve_right fun hm ↦ hxB (hB_decomp ▸ Or.inl hm),
              fun hm ↦ hxB (hB_decomp ▸ Or.inl hm)⟩
          have hBA_sdiff : B \ A ⊆ t l \ mid := fun _ ⟨hxB, hxA⟩ ↦
            ⟨(hB_decomp ▸ hxB).resolve_left fun hm ↦ hxA (hA_decomp ▸ Or.inr hm),
              fun hm ↦ hxA (hA_decomp ▸ Or.inr hm)⟩
          rw [← hAB_eq]
          exact union_mem_compactConvexBodies_of_separated_sdiff hA hB
            (hsep_out.mono hAB_sdiff hBA_sdiff)
            ((nonempty_of_mem_compactConvexBodies hmid).mono hmid_inter)
  exact isSetPopulation_iff.mpr fun k l hkl ↦ hmain (l.val - k.val) k l hkl rfl

/-- If $\langle \mathbf{t}, \mathbf{t}_1 \rangle$ is a population of souls, then its base
$\mathbf{t}$ forms a population of sets. -/
theorem IsSoulPopulation.isSetPopulation {M : ℕ} {t t₁ : Fin M → Set Plane}
    (hpop : IsSoulPopulation t t₁) : IsSetPopulation t :=
  isSetPopulation_of_adj_and_outer_conditions
    (fun k ↦ hpop.isSoulSeq.base_mem k) (fun _ hk ↦ isSoulPopulation_inter_adj_nonempty hpop hk)
    (fun _ hk ↦ isSoulPopulation_sdiff_adj_separated hpop hk)
    (fun _ _ hkl ↦ isSoulPopulation_outer_sdiff_eq_or_separated hpop hkl)

end Papers.arxiv_2407_03016
