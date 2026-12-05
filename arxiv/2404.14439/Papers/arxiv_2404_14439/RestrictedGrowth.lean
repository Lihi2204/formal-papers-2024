module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Acharyya,
   "Type B Set partitions, an analogue of restricted growth functions",
   arXiv:2404.14439 (v1), https://arxiv.org/abs/2404.14439v1.
   Original paper copyright (c) 2024 Amrita Acharyya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition

/-!
# Type A Set Partitions, Restricted Growth Functions, and Wachs--White Statistics

This module formalizes the Type A restricted growth functions ($R_n$, $R_{n,k}$), ordered and
standard set partitions ($O\Pi_{n,k}$, $\Pi_{n,k}$), the canonical bijections
$\Pi_{n,k} \simeq R_{n,k}$ and $\Sigma_k \Pi_{n,k} \simeq R_n$, and the Wachs--White
statistics ($lb, ls, rb, rs$) from the Preliminary section of Amrita Acharyya, *"Type B Set
partitions, an analogue of restricted growth functions"* (`arXiv:2404.14439v1`, lines 133--156).

## Main declarations

- `Papers.arxiv_2404_14439.RestrictedGrowthWord.IsRGF`, `RestrictedGrowthWord`,
  `RestrictedGrowthWordBlock`: restricted growth functions $R_n$ and $R_{n,k}$.
- `RestrictedGrowthWord.lbWord`, `lsWord`, `rbWord`, `rsWord`: Wachs--White word statistics.
- `OrderedSetPartition`, `StandardSetPartition`,
  `StandardSetPartition.equivRestrictedGrowthWordBlock`,
  `StandardSetPartition.sigmaEquivRestrictedGrowthWord`: set partitions and RGF bijections.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 133--156):
- Definition 1 (lines 134--141, 149): `RestrictedGrowthWord.IsRGF`, `RestrictedGrowthWord`,
  `RestrictedGrowthWord.maxLetter`, `RestrictedGrowthWordBlock`.
- Definition 2 & Wachs--White statistics (lines 144--156): `OrderedSetPartition`,
  `StandardSetPartition`, `StandardSetPartition.equivRestrictedGrowthWordBlock`,
  `StandardSetPartition.examplePartition_toWord`, `RestrictedGrowthWord.lbWord_benchmark`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14439

open scoped Finset

/-! ### 1. Restricted Growth Functions and Wachs--White Word Statistics -/

namespace RestrictedGrowthWord

/-- Predicate characterizing restricted growth functions of length `n`: positive entries, first
entry equal to `1` when `0 < n`, and `w i ≤ 1 + max_{j < i} w j` for `1 ≤ i.1`. -/
def IsRGF {n : ℕ} (w : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ w i) ∧ (∀ h : 0 < n, w ⟨0, h⟩ = 1) ∧
    (∀ i : Fin n, 1 ≤ i.1 → w i ≤ 1 + (Finset.Iio i).sup w)

lemma isRGF_def {n : ℕ} (w : Fin n → ℕ) :
    IsRGF w ↔ (∀ i : Fin n, 1 ≤ w i) ∧ (∀ h : 0 < n, w ⟨0, h⟩ = 1) ∧
      (∀ i : Fin n, 1 ≤ i.1 → w i ≤ 1 + (Finset.Iio i).sup w) := Iff.rfl

@[simp, grind =]
lemma isRGF_iff {n : ℕ} (w : Fin n → ℕ) :
    IsRGF w ↔ (∀ i : Fin n, 1 ≤ w i) ∧ (∀ h : 0 < n, w ⟨0, h⟩ = 1) ∧
      (∀ i : Fin n, 1 ≤ i.1 → w i ≤ 1 + (Finset.Iio i).sup w) := Iff.rfl

/-- Computable decidability of `RestrictedGrowthWord.IsRGF`. -/
instance instDecidablePredIsRGF {n : ℕ} : DecidablePred (@IsRGF n) := fun w ↦ by
  rw [isRGF_def]
  have : Decidable (∀ h : 0 < n, w ⟨0, h⟩ = 1) :=
    if hn : 0 < n then decidable_of_iff (w ⟨0, hn⟩ = 1) ⟨fun h _ ↦ h, fun h ↦ h hn⟩
    else isTrue fun h ↦ absurd h hn
  exact inferInstance

lemma IsRGF.one_le {n : ℕ} {w : Fin n → ℕ} (hw : IsRGF w) (i : Fin n) : 1 ≤ w i := hw.1 i
lemma IsRGF.apply_zero {n : ℕ} {w : Fin n → ℕ} (hw : IsRGF w) (h : 0 < n) : w ⟨0, h⟩ = 1 :=
  hw.2.1 h
lemma IsRGF.le_one_add_sup {n : ℕ} {w : Fin n → ℕ} (hw : IsRGF w) (i : Fin n) (hi : 1 ≤ i.1) :
    w i ≤ 1 + (Finset.Iio i).sup w := hw.2.2 i hi

/-- Every entry `w i` of a restricted growth function satisfies `w i ≤ i.1 + 1`. -/
lemma IsRGF.le_val_add_one {n : ℕ} {w : Fin n → ℕ} (hw : IsRGF w) (i : Fin n) :
    w i ≤ i.1 + 1 := by
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [hw.apply_zero hm]
    · have hstep := hw.le_one_add_sup ⟨m, hm⟩ hpos
      have hsup : (Finset.Iio (⟨m, hm⟩ : Fin n)).sup w ≤ m := Finset.sup_le fun ⟨jv, hjn⟩ hj ↦ by
        have hjm : jv < m := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
        have hjw : w ⟨jv, hjn⟩ ≤ jv + 1 := ih jv hjm hjn
        omega
      change w ⟨m, hm⟩ ≤ m + 1; omega

/-- Every entry `w i` of a restricted growth function of length `n` is at most `n`. -/
lemma IsRGF.le_length {n : ℕ} {w : Fin n → ℕ} (hw : IsRGF w) (i : Fin n) : w i ≤ n := by
  have h := hw.le_val_add_one i; omega

/-- Wachs--White left-bigger coordinate statistic $lb(a_j) = \#\{a_i : i < j,\; a_i > a_j\}$. -/
def lbCoord {n : ℕ} (w : Fin n → ℕ) (j : Fin n) : ℕ := #(((Finset.Iio j).image w).filter (· > w j))
lemma lbCoord_def {n : ℕ} (w : Fin n → ℕ) (j : Fin n) :
    lbCoord w j = #(((Finset.Iio j).image w).filter (· > w j)) := rfl
/-- Wachs--White left-smaller coordinate statistic $ls(a_j) = \#\{a_i : i < j,\; a_i < a_j\}$. -/
def lsCoord {n : ℕ} (w : Fin n → ℕ) (j : Fin n) : ℕ := #(((Finset.Iio j).image w).filter (· < w j))
lemma lsCoord_def {n : ℕ} (w : Fin n → ℕ) (j : Fin n) :
    lsCoord w j = #(((Finset.Iio j).image w).filter (· < w j)) := rfl
/-- Wachs--White right-bigger coordinate statistic $rb(a_j) = \#\{a_i : i > j,\; a_i > a_j\}$. -/
def rbCoord {n : ℕ} (w : Fin n → ℕ) (j : Fin n) : ℕ := #(((Finset.Ioi j).image w).filter (· > w j))
lemma rbCoord_def {n : ℕ} (w : Fin n → ℕ) (j : Fin n) :
    rbCoord w j = #(((Finset.Ioi j).image w).filter (· > w j)) := rfl
/-- Wachs--White right-smaller coordinate statistic $rs(a_j) = \#\{a_i : i > j,\; a_i < a_j\}$. -/
def rsCoord {n : ℕ} (w : Fin n → ℕ) (j : Fin n) : ℕ := #(((Finset.Ioi j).image w).filter (· < w j))
lemma rsCoord_def {n : ℕ} (w : Fin n → ℕ) (j : Fin n) :
    rsCoord w j = #(((Finset.Ioi j).image w).filter (· < w j)) := rfl
/-- Total Wachs--White left-bigger statistic $lb(w) = \sum_j lb(a_j)$. -/
def lbWord {n : ℕ} (w : Fin n → ℕ) : ℕ := ∑ j : Fin n, lbCoord w j
lemma lbWord_def {n : ℕ} (w : Fin n → ℕ) : lbWord w = ∑ j : Fin n, lbCoord w j := rfl
/-- Total Wachs--White left-smaller statistic $ls(w) = \sum_j ls(a_j)$. -/
def lsWord {n : ℕ} (w : Fin n → ℕ) : ℕ := ∑ j : Fin n, lsCoord w j
lemma lsWord_def {n : ℕ} (w : Fin n → ℕ) : lsWord w = ∑ j : Fin n, lsCoord w j := rfl
/-- Total Wachs--White right-bigger statistic $rb(w) = \sum_j rb(a_j)$. -/
def rbWord {n : ℕ} (w : Fin n → ℕ) : ℕ := ∑ j : Fin n, rbCoord w j
lemma rbWord_def {n : ℕ} (w : Fin n → ℕ) : rbWord w = ∑ j : Fin n, rbCoord w j := rfl
/-- Total Wachs--White right-smaller statistic $rs(w) = \sum_j rs(a_j)$. -/
def rsWord {n : ℕ} (w : Fin n → ℕ) : ℕ := ∑ j : Fin n, rsCoord w j
lemma rsWord_def {n : ℕ} (w : Fin n → ℕ) : rsWord w = ∑ j : Fin n, rsCoord w j := rfl
/-- Benchmark verification on $w = 12332412$: $lb(a_7) = 3$ (0-indexed at `6`). -/
theorem lbCoord_benchmark : lbCoord ![1, 2, 3, 3, 2, 4, 1, 2] 6 = 3 := by decide
/-- Benchmark verification $lb(12332412) = 0 + 0 + 0 + 0 + 1 + 0 + 3 + 2 = 6$. -/
theorem lbWord_benchmark : lbWord ![1, 2, 3, 3, 2, 4, 1, 2] = 6 := by decide
end RestrictedGrowthWord

/-- A restricted growth function (word) of length `n`, representing an element of $R_n$. -/
@[ext]
structure RestrictedGrowthWord (n : ℕ) where
  /-- Underlying positive-integer word of length `n`. -/
  val : Fin n → ℕ
  /-- Restricted growth condition on `val`. -/
  isRGF : RestrictedGrowthWord.IsRGF val
  deriving DecidableEq

namespace RestrictedGrowthWord

/-- Equivalence of `RestrictedGrowthWord n` with bounded words into `Fin (n + 1)`. -/
def equivBoundedWord (n : ℕ) :
    RestrictedGrowthWord n ≃ {f : Fin n → Fin (n + 1) // IsRGF fun i ↦ (f i).1} where
  toFun w := ⟨fun i ↦ ⟨w.val i, Nat.lt_succ_of_le (w.isRGF.le_length i)⟩, w.isRGF⟩
  invFun f := ⟨fun i ↦ (f.1 i).1, f.2⟩
  left_inv w := by ext i; rfl
  right_inv f := by ext i; rfl

/-- Constructive `Fintype` instance on $R_n$. -/
instance instFintype (n : ℕ) : Fintype (RestrictedGrowthWord n) :=
  Fintype.ofEquiv _ (equivBoundedWord n).symm

/-- Maximal letter $\max_{i \in \mathrm{Fin}\,n} w_i$ of `w` (`0` when `n = 0`). -/
def maxLetter {n : ℕ} (w : RestrictedGrowthWord n) : ℕ := Finset.univ.sup w.val
lemma maxLetter_def {n : ℕ} (w : RestrictedGrowthWord n) :
    w.maxLetter = Finset.univ.sup w.val := rfl
@[simp, grind =] lemma maxLetter_zero (w : RestrictedGrowthWord 0) : w.maxLetter = 0 := by
  simp [maxLetter_def]
lemma val_le_maxLetter {n : ℕ} (w : RestrictedGrowthWord n) (i : Fin n) :
    w.val i ≤ w.maxLetter := Finset.le_sup (f := w.val) (Finset.mem_univ i)
lemma maxLetter_le_length {n : ℕ} (w : RestrictedGrowthWord n) : w.maxLetter ≤ n :=
  Finset.sup_le fun i _ ↦ w.isRGF.le_length i

private lemma image_prefix_eq_Icc {n : ℕ} (w : RestrictedGrowthWord n) :
    ∀ t ≤ n, (Finset.univ.filter fun j : Fin n ↦ j.1 < t).image w.val =
      Finset.Icc 1 ((Finset.univ.filter fun j : Fin n ↦ j.1 < t).sup w.val) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    let i : Fin n := ⟨t, ht⟩
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < t
    have hfilter : (Finset.univ.filter fun j : Fin n ↦ j.1 < t + 1) = insert i S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S, i, Fin.ext_iff]
      omega
    have hIio : S = Finset.Iio i := by ext j; simp [S, i]; rfl
    rw [hfilter, Finset.image_insert, Finset.sup_insert, ih (Nat.le_of_lt ht)]
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hS : S = ∅ := by ext j; simp [S]
      simp [hS, i, w.isRGF.apply_zero ht]
    · have h1 : 1 ≤ w.val i := w.isRGF.one_le i
      have hbd : w.val i ≤ 1 + S.sup w.val := hIio ▸ w.isRGF.le_one_add_sup i htpos
      rcases le_or_gt (w.val i) (S.sup w.val) with hle | hgt
      · rw [sup_eq_right.mpr hle, Finset.insert_eq_of_mem (Finset.mem_Icc.mpr ⟨h1, hle⟩)]
      · have heq : w.val i = S.sup w.val + 1 := by omega
        rw [heq, sup_eq_left.mpr (Nat.le_succ _)]
        dsimp only [S]; ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega

/-- Letters strictly to the left of `i` in an RGF form `Icc 1 ((Finset.Iio i).sup w.val)`. -/
lemma image_Iio_eq_Icc {n : ℕ} (w : RestrictedGrowthWord n) (i : Fin n) :
    (Finset.Iio i).image w.val = Finset.Icc 1 ((Finset.Iio i).sup w.val) := by
  have heq : Finset.Iio i = Finset.univ.filter fun j : Fin n ↦ j.1 < i.1 := by ext j; simp
  rw [heq]; exact image_prefix_eq_Icc w i.1 (Nat.le_of_lt i.2)

/-- The image of a restricted growth function `w` over `Fin n` is `Finset.Icc 1 w.maxLetter`. -/
lemma image_univ_eq_Icc {n : ℕ} (w : RestrictedGrowthWord n) :
    Finset.univ.image w.val = Finset.Icc 1 w.maxLetter := by
  have heq : (Finset.univ : Finset (Fin n)) = Finset.univ.filter fun j : Fin n ↦ j.1 < n := by
    ext j; simp
  rw [maxLetter_def, heq]; exact image_prefix_eq_Icc w n le_rfl

end RestrictedGrowthWord

/-- A restricted growth function of length `n` with maximal letter `k` ($R_{n,k}$). -/
@[ext]
structure RestrictedGrowthWordBlock (n k : ℕ) where
  /-- Underlying restricted growth function of length `n`. -/
  val : RestrictedGrowthWord n
  /-- Maximal-letter condition `val.maxLetter = k`. -/
  maxLetter_eq : val.maxLetter = k
  deriving DecidableEq

namespace RestrictedGrowthWordBlock

/-- Canonical equivalence with `{w : RestrictedGrowthWord n // w.maxLetter = k}`. -/
def equivSubtype (n k : ℕ) :
    RestrictedGrowthWordBlock n k ≃ {w : RestrictedGrowthWord n // w.maxLetter = k} where
  toFun w := ⟨w.val, w.maxLetter_eq⟩
  invFun w := ⟨w.1, w.2⟩
  left_inv w := by cases w; rfl
  right_inv w := by cases w; rfl

@[simp, grind =]
lemma equivSubtype_apply (n k : ℕ) (w : RestrictedGrowthWordBlock n k) :
    (equivSubtype n k w).1 = w.val := rfl

@[simp, grind =]
lemma equivSubtype_symm_apply (n k : ℕ) (w : {w : RestrictedGrowthWord n // w.maxLetter = k}) :
    ((equivSubtype n k).symm w).val = w.1 := rfl

/-- Constructive `Fintype` instance on $R_{n,k}$. -/
instance instFintype (n k : ℕ) : Fintype (RestrictedGrowthWordBlock n k) :=
  Fintype.ofEquiv _ (equivSubtype n k).symm

end RestrictedGrowthWordBlock

/-! ### 2. Ordered Set Partitions, Openers, Closers, and Standard Set Partitions -/

/-- An ordered set partition of `{1, ..., n}` (`Finset.Icc 1 n`) into `k` nonempty pairwise
disjoint blocks $B_1 / \cdots / B_k$, representing an element of $O\Pi_{n,k}$. -/
@[ext]
structure OrderedSetPartition (n k : ℕ) where
  /-- Indexed sequence of `k` blocks. -/
  blocks : Fin k → Finset ℕ
  /-- Every block is nonempty. -/
  nonempty : ∀ j : Fin k, (blocks j).Nonempty
  /-- Distinct blocks are disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (blocks i) (blocks j)
  /-- The union of all blocks is `Finset.Icc 1 n`. -/
  biUnion_eq : Finset.univ.biUnion blocks = Finset.Icc 1 n
  deriving DecidableEq

namespace OrderedSetPartition

lemma subset_Icc {n k : ℕ} (π : OrderedSetPartition n k) (j : Fin k) :
    π.blocks j ⊆ Finset.Icc 1 n := fun _ hx ↦
  π.biUnion_eq ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩

lemma blocks_injective {n k : ℕ} (π : OrderedSetPartition n k) : Function.Injective π.blocks := by
  intro i j hij; by_contra hne
  have hdisj : Disjoint (π.blocks i) (π.blocks j) := π.pairwiseDisjoint hne
  rw [hij, disjoint_self, Finset.bot_eq_empty] at hdisj
  exact (π.nonempty j).ne_empty hdisj

/-- Equivalence between `OrderedSetPartition n k` and valid block tuples in `(Icc 1 n).powerset`. -/
def equivPowersetTuple (n k : ℕ) :
    OrderedSetPartition n k ≃
      {f : Fin k → (Finset.Icc 1 n).powerset //
        (∀ j, (f j).1.Nonempty) ∧ (∀ i j : Fin k, i ≠ j → Disjoint (f i).1 (f j).1) ∧
        Finset.univ.biUnion (fun j ↦ (f j).1) = Finset.Icc 1 n} where
  toFun π := ⟨fun j ↦ ⟨π.blocks j, Finset.mem_powerset.mpr (π.subset_Icc j)⟩,
    π.nonempty, fun _ _ h ↦ π.pairwiseDisjoint h, π.biUnion_eq⟩
  invFun f := ⟨fun j ↦ (f.1 j).1, f.2.1, fun _ _ h ↦ f.2.2.1 _ _ h, f.2.2.2⟩
  left_inv π := by ext j x; rfl
  right_inv f := by ext j x; rfl

/-- Constructive `Fintype` instance on $O\Pi_{n,k}$. -/
instance instFintype (n k : ℕ) : Fintype (OrderedSetPartition n k) :=
  Fintype.ofEquiv _ (equivPowersetTuple n k).symm

section BasicAPI
variable {n k : ℕ}

/-- Canonical forgetful map to `Finpartition (Finset.Icc 1 n)`. -/
def toFinpartition (π : OrderedSetPartition n k) : Finpartition (Finset.Icc 1 n) where
  parts := Finset.univ.image π.blocks
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hA _ hB hAB ↦ by
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
    exact π.pairwiseDisjoint fun hij ↦ hAB (congrArg π.blocks hij)
  sup_parts := by rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion, π.biUnion_eq]
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨j, _, hj⟩; exact (π.nonempty j).ne_empty hj

lemma toFinpartition_def (π : OrderedSetPartition n k) :
    π.toFinpartition.parts = Finset.univ.image π.blocks := rfl

@[simp, grind =] lemma parts_toFinpartition (π : OrderedSetPartition n k) :
    π.toFinpartition.parts = Finset.univ.image π.blocks := rfl

@[simp, grind =] lemma card_image_blocks (π : OrderedSetPartition n k) :
    #(Finset.univ.image π.blocks) = k := by
  rw [Finset.card_image_of_injective _ π.blocks_injective, Finset.card_fin]

@[grind =] lemma card_parts_toFinpartition (π : OrderedSetPartition n k) :
    #π.toFinpartition.parts = k := by
  rw [parts_toFinpartition, card_image_blocks]

/-- Opener (least element) $\min B_j$ of the `j`-th block of `π`. -/
def opener (π : OrderedSetPartition n k) (j : Fin k) : ℕ := (π.blocks j).min' (π.nonempty j)
lemma opener_def (π : OrderedSetPartition n k) (j : Fin k) :
    π.opener j = (π.blocks j).min' (π.nonempty j) := rfl

/-- Closer (greatest element) $\max B_j$ of the `j`-th block of `π`. -/
def closer (π : OrderedSetPartition n k) (j : Fin k) : ℕ := (π.blocks j).max' (π.nonempty j)
lemma closer_def (π : OrderedSetPartition n k) (j : Fin k) :
    π.closer j = (π.blocks j).max' (π.nonempty j) := rfl

@[simp] lemma opener_mem (π : OrderedSetPartition n k) (j : Fin k) :
    π.opener j ∈ π.blocks j := Finset.min'_mem _ _
@[simp] lemma closer_mem (π : OrderedSetPartition n k) (j : Fin k) :
    π.closer j ∈ π.blocks j := Finset.max'_mem _ _
lemma opener_mem_Icc (π : OrderedSetPartition n k) (j : Fin k) :
    π.opener j ∈ Finset.Icc 1 n := π.subset_Icc j (π.opener_mem j)
lemma closer_mem_Icc (π : OrderedSetPartition n k) (j : Fin k) :
    π.closer j ∈ Finset.Icc 1 n := π.subset_Icc j (π.closer_mem j)
lemma opener_le_of_mem (π : OrderedSetPartition n k) {j : Fin k} {x : ℕ} (hx : x ∈ π.blocks j) :
    π.opener j ≤ x := Finset.min'_le _ _ hx
lemma le_closer_of_mem (π : OrderedSetPartition n k) {j : Fin k} {x : ℕ} (hx : x ∈ π.blocks j) :
    x ≤ π.closer j := Finset.le_max' _ _ hx
lemma opener_le_closer (π : OrderedSetPartition n k) (j : Fin k) :
    π.opener j ≤ π.closer j := π.opener_le_of_mem (π.closer_mem j)

lemma opener_injective (π : OrderedSetPartition n k) : Function.Injective π.opener :=
  fun i j hij ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (π.pairwiseDisjoint hne) (π.opener_mem i) (hij ▸ π.opener_mem j)

lemma closer_injective (π : OrderedSetPartition n k) : Function.Injective π.closer :=
  fun i j hij ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (π.pairwiseDisjoint hne) (π.closer_mem i) (hij ▸ π.closer_mem j)

/-- Standard-form predicate $\min B_1 < \cdots < \min B_k$ on `OrderedSetPartition n k`. -/
def IsStandard (π : OrderedSetPartition n k) : Prop := StrictMono π.opener
lemma isStandard_def (π : OrderedSetPartition n k) : π.IsStandard ↔ StrictMono π.opener := Iff.rfl
@[simp, grind =] lemma isStandard_iff (π : OrderedSetPartition n k) :
    π.IsStandard ↔ StrictMono π.opener := Iff.rfl

/-- Computable decidability of `OrderedSetPartition.IsStandard`. -/
instance instDecidablePredIsStandard : DecidablePred (@IsStandard n k) := fun π ↦ by
  rw [isStandard_def]
  change Decidable (∀ a b : Fin k, a < b → π.opener a < π.opener b)
  exact inferInstance

lemma existsUnique_mem_blocks (π : OrderedSetPartition n k) {x : ℕ} (hx : x ∈ Finset.Icc 1 n) :
    ∃! b : Fin k, x ∈ π.blocks b := by
  obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp (π.biUnion_eq.symm ▸ hx)
  refine ⟨b, hxb, fun b' hxb' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (π.pairwiseDisjoint hne) hxb' hxb

/-- Unique block index `block(x) : Fin k` (counting from the left) containing `x ∈ Icc 1 n`. -/
def blockOf (π : OrderedSetPartition n k) (x : ℕ) (hx : x ∈ Finset.Icc 1 n) : Fin k :=
  Finset.univ.choose (fun b : Fin k ↦ x ∈ π.blocks b) <| by
    obtain ⟨b, hb, huniq⟩ := π.existsUnique_mem_blocks hx
    exact ⟨b, ⟨Finset.mem_univ b, hb⟩, fun b' hb' ↦ huniq b' hb'.2⟩

lemma blockOf_def (π : OrderedSetPartition n k) (x : ℕ) (hx : x ∈ Finset.Icc 1 n) :
    π.blockOf x hx = Finset.univ.choose (fun b : Fin k ↦ x ∈ π.blocks b)
      (by obtain ⟨b, hb, huniq⟩ := π.existsUnique_mem_blocks hx
          exact ⟨b, ⟨Finset.mem_univ b, hb⟩, fun b' hb' ↦ huniq b' hb'.2⟩) := rfl

@[simp] lemma mem_blocks_blockOf (π : OrderedSetPartition n k) (x : ℕ) (hx : x ∈ Finset.Icc 1 n) :
    x ∈ π.blocks (π.blockOf x hx) :=
  (Finset.choose_spec (fun b : Fin k ↦ x ∈ π.blocks b) Finset.univ _).2

lemma blockOf_eq_iff (π : OrderedSetPartition n k) {x : ℕ} (hx : x ∈ Finset.Icc 1 n) {b : Fin k} :
    π.blockOf x hx = b ↔ x ∈ π.blocks b :=
  ⟨fun h ↦ h ▸ π.mem_blocks_blockOf x hx,
    fun hxb ↦ (π.existsUnique_mem_blocks hx).unique (π.mem_blocks_blockOf x hx) hxb⟩

@[simp, grind =] lemma blockOf_opener (π : OrderedSetPartition n k) (b : Fin k) :
    π.blockOf (π.opener b) (π.opener_mem_Icc b) = b :=
  (π.blockOf_eq_iff (π.opener_mem_Icc b)).mpr (π.opener_mem b)

@[simp, grind =] lemma blockOf_closer (π : OrderedSetPartition n k) (b : Fin k) :
    π.blockOf (π.closer b) (π.closer_mem_Icc b) = b :=
  (π.blockOf_eq_iff (π.closer_mem_Icc b)).mpr (π.closer_mem b)

end BasicAPI
end OrderedSetPartition

/-- A standard set partition of `{1, ..., n}` into `k` nonempty blocks $B_1 / \cdots / B_k$
ordered by $\min B_1 < \cdots < \min B_k$, representing an element of $\Pi_{n,k}$. -/
@[ext]
structure StandardSetPartition (n k : ℕ) extends OrderedSetPartition n k where
  /-- Standard-form ordering $\min B_1 < \cdots < \min B_k$ on block openers. -/
  isStandard : toOrderedSetPartition.IsStandard
  deriving DecidableEq

namespace StandardSetPartition

/-- Canonical equivalence with `{π : OrderedSetPartition n k // π.IsStandard}`. -/
def equivSubtype (n k : ℕ) :
    StandardSetPartition n k ≃ {π : OrderedSetPartition n k // π.IsStandard} where
  toFun σ := ⟨σ.toOrderedSetPartition, σ.isStandard⟩
  invFun π := ⟨π.1, π.2⟩
  left_inv σ := by cases σ; rfl
  right_inv π := by cases π; rfl

/-- Constructive `Fintype` instance on $\Pi_{n,k}$. -/
instance instFintype (n k : ℕ) : Fintype (StandardSetPartition n k) :=
  Fintype.ofEquiv _ (equivSubtype n k).symm

/-- Opener $\min B_j$ of the `j`-th block of `σ`. -/
def opener {n k : ℕ} (σ : StandardSetPartition n k) (j : Fin k) : ℕ :=
  σ.toOrderedSetPartition.opener j

lemma opener_def {n k : ℕ} (σ : StandardSetPartition n k) (j : Fin k) :
    σ.opener j = σ.toOrderedSetPartition.opener j := rfl

lemma strictMono_opener {n k : ℕ} (σ : StandardSetPartition n k) : StrictMono σ.opener :=
  σ.isStandard

/-- In any standard set partition $B_1 / \cdots / B_k$ with $k > 0$, $\min B_1 = 1$. -/
@[simp, grind =]
theorem opener_zero_eq_one {n k : ℕ} (σ : StandardSetPartition n k) (hk : 0 < k) :
    σ.opener ⟨0, hk⟩ = 1 := by
  have hm0 : 1 ≤ σ.opener ⟨0, hk⟩ ∧ σ.opener ⟨0, hk⟩ ≤ n :=
    Finset.mem_Icc.mp (σ.toOrderedSetPartition.opener_mem_Icc ⟨0, hk⟩)
  have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  let j := σ.toOrderedSetPartition.blockOf 1 h1mem
  have hjle : σ.opener j ≤ 1 :=
    σ.toOrderedSetPartition.opener_le_of_mem (σ.toOrderedSetPartition.mem_blocks_blockOf 1 h1mem)
  have hj0 : j = ⟨0, hk⟩ := by
    by_contra hne
    have hlt : (⟨0, hk⟩ : Fin k) < j := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
    have hsm : σ.opener ⟨0, hk⟩ < σ.opener j := σ.strictMono_opener hlt
    omega
  rw [hj0] at hjle; omega

lemma one_mem_blocks_zero {n k : ℕ} (σ : StandardSetPartition n k) (hk : 0 < k) :
    1 ∈ σ.blocks ⟨0, hk⟩ := by
  have h : σ.opener ⟨0, hk⟩ ∈ σ.blocks ⟨0, hk⟩ := σ.toOrderedSetPartition.opener_mem ⟨0, hk⟩
  rwa [σ.opener_zero_eq_one hk] at h

lemma isRGF_toWordAux {n k : ℕ} (σ : StandardSetPartition n k) :
    RestrictedGrowthWord.IsRGF fun i : Fin n ↦
      (σ.toOrderedSetPartition.blockOf (i.1 + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 + 1 := by
  let f : Fin n → ℕ := fun i ↦
    (σ.toOrderedSetPartition.blockOf (i.1 + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 + 1
  refine ⟨fun _ ↦ Nat.succ_pos _, fun hn ↦ ?_, fun i hi ↦ ?_⟩
  · have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have hk : 0 < k := Nat.zero_lt_of_lt (σ.toOrderedSetPartition.blockOf 1 h1mem).2
    have hblk : σ.toOrderedSetPartition.blockOf 1 h1mem = ⟨0, hk⟩ :=
      (σ.toOrderedSetPartition.blockOf_eq_iff h1mem).mpr (σ.one_mem_blocks_zero hk)
    simp [hblk]
  · have himem : i.1 + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let j := σ.toOrderedSetPartition.blockOf (i.1 + 1) himem
    change j.1 + 1 ≤ 1 + (Finset.Iio i).sup f
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · omega
    · let j' : Fin k := ⟨j.1 - 1, by omega⟩
      have hop : σ.opener j' < σ.opener j :=
        σ.strictMono_opener (by simp [Fin.lt_def, j']; omega)
      have hople : σ.opener j ≤ i.1 + 1 :=
        σ.toOrderedSetPartition.opener_le_of_mem
          (σ.toOrderedSetPartition.mem_blocks_blockOf (i.1 + 1) himem)
      have hop_Icc : 1 ≤ σ.opener j' ∧ σ.opener j' ≤ n :=
        Finset.mem_Icc.mp (σ.toOrderedSetPartition.opener_mem_Icc j')
      let i' : Fin n := ⟨σ.opener j' - 1, by omega⟩
      have hi'lt : i' ∈ Finset.Iio i := by
        rw [Finset.mem_Iio, Fin.lt_def]; change σ.opener j' - 1 < i.1; omega
      have hfi' : f i' = j.1 := by
        dsimp [f]
        have hmem' : i'.1 + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hi'val : i'.1 + 1 = σ.opener j' := by change σ.opener j' - 1 + 1 = _; omega
        have hblk' : σ.toOrderedSetPartition.blockOf (i'.1 + 1) hmem' = j' := by
          rw [σ.toOrderedSetPartition.blockOf_eq_iff hmem', hi'val]
          exact σ.toOrderedSetPartition.opener_mem j'
        rw [hblk']; change j.1 - 1 + 1 = j.1; omega
      have hsup : f i' ≤ (Finset.Iio i).sup f := Finset.le_sup hi'lt
      omega

lemma maxLetter_toWordAux {n k : ℕ} (σ : StandardSetPartition n k) :
    Finset.univ.sup (fun i : Fin n ↦
      (σ.toOrderedSetPartition.blockOf (i.1 + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 + 1) = k := by
  let f : Fin n → ℕ := fun i ↦
    (σ.toOrderedSetPartition.blockOf (i.1 + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 + 1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hn0 : n = 0 := by
      by_contra hn
      have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn⟩
      rw [← σ.biUnion_eq] at h1; simp at h1
    subst hn0; simp
  · refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · have hlt := (σ.toOrderedSetPartition.blockOf (i.1 + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
      omega
    · let jmax : Fin k := ⟨k - 1, by omega⟩
      obtain ⟨x, hx⟩ := σ.nonempty jmax
      have hxIcc := Finset.mem_Icc.mp (σ.toOrderedSetPartition.subset_Icc jmax hx)
      let ix : Fin n := ⟨x - 1, by omega⟩
      have hix : ix.1 + 1 = x := by change x - 1 + 1 = x; omega
      have hfix : f ix = k := by
        dsimp [f]
        have hmem : ix.1 + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hblk : σ.toOrderedSetPartition.blockOf (ix.1 + 1) hmem = jmax := by
          rw [σ.toOrderedSetPartition.blockOf_eq_iff hmem, hix]; exact hx
        rw [hblk]; change k - 1 + 1 = k; omega
      exact hfix.symm.trans_le (Finset.le_sup (f := f) (Finset.mem_univ ix))

/-- Word $w(\sigma) \in R_{n,k}$ associated with `σ ∈ Π_{n,k}`, sending `i` to `j.1 + 1` iff
`i.1 + 1 ∈ σ.blocks j`. -/
def toWord {n k : ℕ} (σ : StandardSetPartition n k) : RestrictedGrowthWordBlock n k :=
  ⟨⟨fun i ↦ (σ.toOrderedSetPartition.blockOf (i.1 + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 + 1, isRGF_toWordAux σ⟩,
    maxLetter_toWordAux σ⟩

lemma toWord_def {n k : ℕ} (σ : StandardSetPartition n k) (i : Fin n) :
    σ.toWord.val.val i = (σ.toOrderedSetPartition.blockOf (i.1 + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 + 1 := rfl

@[simp, grind =]
lemma toWord_apply_eq_iff {n k : ℕ} (σ : StandardSetPartition n k) (i : Fin n) (j : Fin k) :
    σ.toWord.val.val i = j.1 + 1 ↔ i.1 + 1 ∈ σ.blocks j := by
  rw [toWord_def, Nat.add_right_cancel_iff, ← Fin.ext_iff,
    σ.toOrderedSetPartition.blockOf_eq_iff (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

/-- Underlying ordered set partition constructed from `w ∈ R_{n,k}`. -/
def ofWordOrdered {n k : ℕ} (w : RestrictedGrowthWordBlock n k) : OrderedSetPartition n k where
  blocks j := (Finset.univ.filter fun i : Fin n ↦ w.val.val i = j.1 + 1).image fun i ↦ i.1 + 1
  nonempty j := by
    have hjmem : j.1 + 1 ∈ Finset.Icc 1 w.val.maxLetter := by
      rw [w.maxLetter_eq, Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    rw [← w.val.image_univ_eq_Icc, Finset.mem_image] at hjmem
    obtain ⟨i, _, hi⟩ := hjmem
    exact ⟨i.1 + 1, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩⟩
  pairwiseDisjoint j₁ j₂ hne' := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    rcases Finset.mem_image.mp hx1 with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨i₂, hi₂, heq⟩
    obtain rfl : i₁ = i₂ := Fin.ext (by omega)
    have hw1 := (Finset.mem_filter.mp hi₁).2
    have hw2 := (Finset.mem_filter.mp hi₂).2
    exact hne' (Fin.ext (by omega))
  biUnion_eq := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Icc]
    refine ⟨fun ⟨_, i, _, hix⟩ ↦ by omega, fun ⟨hx1, hxn⟩ ↦ ?_⟩
    let i : Fin n := ⟨x - 1, by omega⟩
    have hw1 : 1 ≤ w.val.val i := w.val.isRGF.one_le i
    have hwk : w.val.val i ≤ k := (w.val.val_le_maxLetter i).trans_eq w.maxLetter_eq
    refine ⟨⟨w.val.val i - 1, by omega⟩, i, ?_, ?_⟩
    · change w.val.val i = (w.val.val i - 1) + 1; omega
    · change x - 1 + 1 = x; omega

lemma isStandard_ofWordOrdered {n k : ℕ} (w : RestrictedGrowthWordBlock n k) :
    (ofWordOrdered w).IsStandard := fun j₁ j₂ hjlt ↦ by
  let π := ofWordOrdered w
  have hm2 : π.opener j₂ ∈ (Finset.univ.filter fun i : Fin n ↦ w.val.val i = j₂.1 + 1).image
      (fun i ↦ i.1 + 1) := π.opener_mem j₂
  rcases Finset.mem_image.mp hm2 with ⟨i₂, hi₂, hi₂eq⟩
  have hw2 : w.val.val i₂ = j₂.1 + 1 := (Finset.mem_filter.mp hi₂).2
  have hi₂pos : 1 ≤ i₂.1 := by
    rcases Nat.eq_zero_or_pos i₂.1 with h0 | hpos
    · have hn0 : 0 < n := Nat.zero_lt_of_lt i₂.2
      have hw0 := w.val.isRGF.apply_zero hn0
      rw [← (Fin.ext h0 : i₂ = ⟨0, hn0⟩), hw2] at hw0
      have : j₁.1 < j₂.1 := hjlt; omega
    · exact hpos
  have hsup : j₁.1 + 1 ≤ (Finset.Iio i₂).sup w.val.val := by
    have hbd := w.val.isRGF.le_one_add_sup i₂ hi₂pos
    have : j₁.1 < j₂.1 := hjlt; omega
  have hj1mem : j₁.1 + 1 ∈ (Finset.Iio i₂).image w.val.val := by
    rw [w.val.image_Iio_eq_Icc i₂, Finset.mem_Icc]; exact ⟨by omega, hsup⟩
  rcases Finset.mem_image.mp hj1mem with ⟨i₁, hi₁lt, hw1⟩
  have hle1 : π.opener j₁ ≤ i₁.1 + 1 := π.opener_le_of_mem
    (Finset.mem_image.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hw1⟩, rfl⟩)
  have hlt12 : i₁.1 < i₂.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hi₁lt)
  change π.opener j₁ < π.opener j₂; omega

/-- Inverse construction sending `w ∈ R_{n,k}` to the standard set partition whose `j`-th block
is `{i.1 + 1 | w_i = j.1 + 1}`. -/
def ofWord {n k : ℕ} (w : RestrictedGrowthWordBlock n k) : StandardSetPartition n k :=
  ⟨ofWordOrdered w, isStandard_ofWordOrdered w⟩

lemma mem_ofWord_blocks_iff {n k : ℕ} (w : RestrictedGrowthWordBlock n k) (j : Fin k) (x : ℕ) :
    x ∈ (ofWord w).blocks j ↔ ∃ i : Fin n, w.val.val i = j.1 + 1 ∧ i.1 + 1 = x := by
  change x ∈ ((Finset.univ.filter fun i : Fin n ↦ w.val.val i = j.1 + 1).image fun i ↦ i.1 + 1) ↔ _
  simp

/-- Constructive bijection $\Pi_{n,k} \simeq R_{n,k}$ between standard set partitions with `k`
blocks and restricted growth functions with maximal letter `k`. -/
def equivRestrictedGrowthWordBlock (n k : ℕ) :
    StandardSetPartition n k ≃ RestrictedGrowthWordBlock n k where
  toFun := toWord
  invFun := ofWord
  left_inv σ := by
    ext j x; rw [mem_ofWord_blocks_iff]
    refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ (σ.toWord_apply_eq_iff i j).mp hi, fun hx ↦ ?_⟩
    have hxIcc := Finset.mem_Icc.mp (σ.toOrderedSetPartition.subset_Icc j hx)
    let ix : Fin n := ⟨x - 1, by omega⟩
    have hix : ix.1 + 1 = x := by change x - 1 + 1 = x; omega
    exact ⟨ix, (σ.toWord_apply_eq_iff ix j).mpr (hix.symm ▸ hx), hix⟩
  right_inv w := by
    ext i
    have hw1 : 1 ≤ w.val.val i := w.val.isRGF.one_le i
    have hwk : w.val.val i ≤ k := (w.val.val_le_maxLetter i).trans_eq w.maxLetter_eq
    let j : Fin k := ⟨w.val.val i - 1, by omega⟩
    have hj : j.1 + 1 = w.val.val i := by change w.val.val i - 1 + 1 = _; omega
    rw [← hj, (ofWord w).toWord_apply_eq_iff i j, mem_ofWord_blocks_iff]
    exact ⟨i, hj.symm, rfl⟩

@[simp, grind =]
lemma equivRestrictedGrowthWordBlock_apply (n k : ℕ) (σ : StandardSetPartition n k) :
    equivRestrictedGrowthWordBlock n k σ = σ.toWord := rfl

@[simp, grind =]
lemma equivRestrictedGrowthWordBlock_symm_apply (n k : ℕ) (w : RestrictedGrowthWordBlock n k) :
    (equivRestrictedGrowthWordBlock n k).symm w = ofWord w := rfl

/-- Constructive total bijection $\Sigma_k \Pi_{n,k} \simeq R_n$. -/
def sigmaEquivRestrictedGrowthWord (n : ℕ) :
    (Σ k : ℕ, StandardSetPartition n k) ≃ RestrictedGrowthWord n :=
  (Equiv.sigmaCongrRight (equivRestrictedGrowthWordBlock n)).trans
    { toFun := fun p ↦ p.2.val
      invFun := fun w ↦ ⟨w.maxLetter, ⟨w, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp, grind =]
lemma sigmaEquivRestrictedGrowthWord_apply (n : ℕ) (p : Σ k : ℕ, StandardSetPartition n k) :
    sigmaEquivRestrictedGrowthWord n p = p.2.toWord.val := rfl

@[simp, grind =]
lemma sigmaEquivRestrictedGrowthWord_symm_apply_fst (n : ℕ) (w : RestrictedGrowthWord n) :
    ((sigmaEquivRestrictedGrowthWord n).symm w).1 = w.maxLetter := rfl

/-- Wachs--White left-bigger statistic $lb(\sigma) = lb(w(\sigma))$ on $\Pi_{n,k}$. -/
def lb {n k : ℕ} (σ : StandardSetPartition n k) : ℕ := RestrictedGrowthWord.lbWord σ.toWord.val.val
lemma lb_def {n k : ℕ} (σ : StandardSetPartition n k) :
    σ.lb = RestrictedGrowthWord.lbWord σ.toWord.val.val := rfl

/-- Wachs--White left-smaller statistic $ls(\sigma) = ls(w(\sigma))$ on $\Pi_{n,k}$. -/
def ls {n k : ℕ} (σ : StandardSetPartition n k) : ℕ := RestrictedGrowthWord.lsWord σ.toWord.val.val
lemma ls_def {n k : ℕ} (σ : StandardSetPartition n k) :
    σ.ls = RestrictedGrowthWord.lsWord σ.toWord.val.val := rfl

/-- Wachs--White right-bigger statistic $rb(\sigma) = rb(w(\sigma))$ on $\Pi_{n,k}$. -/
def rb {n k : ℕ} (σ : StandardSetPartition n k) : ℕ := RestrictedGrowthWord.rbWord σ.toWord.val.val
lemma rb_def {n k : ℕ} (σ : StandardSetPartition n k) :
    σ.rb = RestrictedGrowthWord.rbWord σ.toWord.val.val := rfl

/-- Wachs--White right-smaller statistic $rs(\sigma) = rs(w(\sigma))$ on $\Pi_{n,k}$. -/
def rs {n k : ℕ} (σ : StandardSetPartition n k) : ℕ := RestrictedGrowthWord.rsWord σ.toWord.val.val
lemma rs_def {n k : ℕ} (σ : StandardSetPartition n k) :
    σ.rs = RestrictedGrowthWord.rsWord σ.toWord.val.val := rfl

/-- Benchmark standard set partition $\sigma = 16/23478/5 \in \Pi_{8,3}$. -/
def examplePartition : StandardSetPartition 8 3 where
  blocks := ![{1, 6}, {2, 3, 4, 7, 8}, {5}]
  nonempty := by decide
  pairwiseDisjoint i j hij := by revert i j hij; decide
  biUnion_eq := by decide
  isStandard := by decide

/-- Benchmark verification $w(16/23478/5) = 12223122$. -/
theorem examplePartition_toWord :
    examplePartition.toWord.val.val = ![1, 2, 2, 2, 3, 1, 2, 2] := by
  ext i; fin_cases i <;> decide

end StandardSetPartition


end Papers.arxiv_2404_14439
