module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.SubsetSum
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Encodings, Bellman's Algorithm, and Query-Cost Model

Core definitions and foundational lemmas for Karl Bringmann, Nick Fischer, and Vasileios Nakos,
*Beating Bellman's Algorithm for Subset Sum* (`arXiv:2410.21942`), Sections 1–3:

- High-dimensional integer boxes `[0 .. t]^d` and prefix-restricted filters
  `[0 .. t]^k × [0 .. ∞)^{d - k}` (`box`, `prefixRestrict`).
- Bounded and unbounded subset sums `subsetSums`, `subsetSumsUpTo` ($\mathcal{S}(X, t)$),
  `unboundedSubsetSums`, `unboundedSubsetSumsUpTo` ($\mathcal{S}^*(X, t)$), their 1D
  specializations, and the divide-and-conquer identity (`eq:divide-and-conquer`,
  `main.tex:368-370`).
- Base-$(2t + 1)$ vector-to-integer encoding (`encodeVec`, `decodeVec`; Footnote 1,
  `main.tex:352`).
- `Cslib.FreeM` query/cost model (`SumsetOp`, `SumsetProg`, `evalProg`, `costProg`,
  `runWithBudget`) charging elementary steps explicitly and weighting sparse nonnegative sumset
  queries by the deterministic and Las Vegas bounds of Lemma 2.2 (`lem:sparse-conv`,
  `main.tex:344-350`).
- Bellman's dynamic programming algorithm (`bellmanAlg`, Algorithm 1, `alg:bellman`,
  `main.tex:256-267`) with exact correctness and $O(|\mathcal{S}(X, t)| \cdot n)$ cost bound.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-! ### High-dimensional integer boxes and prefix restriction -/

/-- The discrete cube `[0 .. t]^d` of `d`-dimensional natural-number vectors with all coordinates
at most `t`. -/
def box (d t : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range (t + 1)

/-- Membership characterization for `box d t`: every coordinate is at most `t`. -/
theorem mem_box_iff {d t : ℕ} {x : Fin d → ℕ} :
    x ∈ box d t ↔ ∀ i : Fin d, x i ≤ t := by
  simp [box]

/-- The zero vector lies in `box d t`. -/
@[simp]
theorem zero_mem_box (d t : ℕ) : (0 : Fin d → ℕ) ∈ box d t :=
  mem_box_iff.2 fun _ ↦ Nat.zero_le t

/-- `box d t` is nonempty. -/
theorem box_nonempty (d t : ℕ) : (box d t).Nonempty :=
  ⟨0, zero_mem_box d t⟩

/-- Cardinality of the discrete cube `[0 .. t]^d`. -/
@[simp]
theorem card_box (d t : ℕ) : (box d t).card = (t + 1) ^ d := by
  simp [box]

/-- Monotonicity of `box d t` in the target `t`. -/
theorem box_mono {d t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : box d t₁ ⊆ box d t₂ := fun _ hx ↦
  mem_box_iff.2 fun i ↦ (mem_box_iff.1 hx i).trans h

/-- Filter a set of `d`-dimensional vectors to `[0 .. t]^k × [0 .. ∞)^{d - k}`, capping only the
first `k` coordinates by `t`. -/
def prefixRestrict (d k t : ℕ) (S : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  S.filter fun x ↦ ∀ i : Fin d, i.val < k → x i ≤ t

/-- Membership characterization for `prefixRestrict`. -/
theorem mem_prefixRestrict_iff {d k t : ℕ} {S : Finset (Fin d → ℕ)} {x : Fin d → ℕ} :
    x ∈ prefixRestrict d k t S ↔ x ∈ S ∧ ∀ i : Fin d, i.val < k → x i ≤ t := by
  simp [prefixRestrict]

/-- `prefixRestrict` with `k = 0` imposes no coordinate cap. -/
@[simp]
theorem prefixRestrict_zero (d t : ℕ) (S : Finset (Fin d → ℕ)) :
    prefixRestrict d 0 t S = S := by
  ext x
  simp [prefixRestrict]

/-- `prefixRestrict` with `k = d` coincides with intersection with `box d t`. -/
theorem prefixRestrict_full (d t : ℕ) (S : Finset (Fin d → ℕ)) :
    prefixRestrict d d t S = S ∩ box d t := by
  ext x
  simp [prefixRestrict, mem_box_iff]

/-- `prefixRestrict` is always a subset of the original set. -/
theorem prefixRestrict_subset (d k t : ℕ) (S : Finset (Fin d → ℕ)) :
    prefixRestrict d k t S ⊆ S :=
  Finset.filter_subset _ _

/-- `prefixRestrict` is monotone in the set argument. -/
theorem prefixRestrict_mono {d k t : ℕ} {S T : Finset (Fin d → ℕ)} (h : S ⊆ T) :
    prefixRestrict d k t S ⊆ prefixRestrict d k t T :=
  Finset.filter_subset_filter _ h

/-- `prefixRestrict` distributes over binary union. -/
theorem prefixRestrict_union (d k t : ℕ) (S T : Finset (Fin d → ℕ)) :
    prefixRestrict d k t (S ∪ T) = prefixRestrict d k t S ∪ prefixRestrict d k t T :=
  Finset.filter_union _ _ _

/-- `prefixRestrict` distributes over indexed `biUnion`. -/
theorem prefixRestrict_biUnion {ι : Type*} (d k t : ℕ) (s : Finset ι)
    (f : ι → Finset (Fin d → ℕ)) :
    prefixRestrict d k t (s.biUnion f) = s.biUnion fun i ↦ prefixRestrict d k t (f i) := by
  ext x
  simp only [prefixRestrict, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a, ha, hx⟩, h⟩; exact ⟨a, ha, hx, h⟩
  · rintro ⟨a, ha, hx, h⟩; exact ⟨⟨a, ha, hx⟩, h⟩

/-- `prefixRestrict d (k + 1) t S` equals restricting `prefixRestrict d k t S` at coordinate `k`. -/
theorem prefixRestrict_succ {d k t : ℕ} (hk : k < d) (S : Finset (Fin d → ℕ)) :
    prefixRestrict d (k + 1) t S =
      (prefixRestrict d k t S).filter (fun x ↦ x ⟨k, hk⟩ ≤ t) := by
  ext x
  simp only [mem_prefixRestrict_iff, Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩, h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
  · rintro ⟨⟨hx, h⟩, hk'⟩
    refine ⟨hx, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact h i hi
    · have : i = ⟨k, hk⟩ := Fin.ext hi
      simpa [this] using hk'

/-! ### Bounded subset sums -/

/-- The finite set of all subset sums $\mathcal{S}(X) = \{0, x_1\} + \dots + \{0, x_n\}$ of a
multiset `X` in a commutative additive monoid (`main.tex:355`). -/
def subsetSums {α : Type*} [AddCommMonoid α] [DecidableEq α] (X : Multiset α) : Finset α :=
  (X.map fun x ↦ ({0, x} : Finset α)).sum

/-- The subset sums of the empty multiset is `{0}`. -/
@[simp]
theorem subsetSums_zero {α : Type*} [AddCommMonoid α] [DecidableEq α] :
    subsetSums (0 : Multiset α) = {0} := by
  simp [subsetSums]
  rfl

/-- Cons identity for `subsetSums`. -/
theorem subsetSums_cons {α : Type*} [AddCommMonoid α] [DecidableEq α] (x : α) (X : Multiset α) :
    subsetSums (x ::ₘ X) = ({0, x} : Finset α) + subsetSums X := by
  simp [subsetSums]

/-- Explicit union-image expansion of `subsetSums (x ::ₘ X)`. -/
theorem subsetSums_cons_eq_union {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (x : α) (X : Multiset α) :
    subsetSums (x ::ₘ X) = subsetSums X ∪ (subsetSums X).image (· + x) := by
  rw [subsetSums_cons]
  ext s
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with ha | ha
    · left; rw [ha, zero_add]; exact hb
    · right; rw [ha]; exact ⟨b, hb, add_comm b x⟩
  · rintro (hs | ⟨b, hb, rfl⟩)
    · exact ⟨0, Or.inl rfl, s, hs, zero_add s⟩
    · exact ⟨x, Or.inr rfl, b, hb, add_comm x b⟩

/-- Additivity of `subsetSums` under multiset union. -/
theorem subsetSums_add {α : Type*} [AddCommMonoid α] [DecidableEq α] (X Y : Multiset α) :
    subsetSums (X + Y) = subsetSums X + subsetSums Y := by
  simp [subsetSums]

/-- Indexed additivity of `subsetSums` over a `Finset`. -/
theorem subsetSums_sum {ι α : Type*} [AddCommMonoid α] [DecidableEq α]
    (s : Finset ι) (f : ι → Multiset α) :
    subsetSums (∑ i ∈ s, f i) = ∑ i ∈ s, subsetSums (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, subsetSums_zero]
    rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, subsetSums_add, ih, Finset.sum_insert ha]

/-- `0` is always a subset sum. -/
@[simp]
theorem zero_mem_subsetSums {α : Type*} [AddCommMonoid α] [DecidableEq α] (X : Multiset α) :
    (0 : α) ∈ subsetSums X := by
  induction X using Multiset.induction with
  | empty => simp
  | cons x X ih =>
    rw [subsetSums_cons_eq_union]
    exact Finset.mem_union_left _ ih

/-- `subsetSums X` is always nonempty. -/
theorem subsetSums_nonempty {α : Type*} [AddCommMonoid α] [DecidableEq α] (X : Multiset α) :
    (subsetSums X).Nonempty :=
  ⟨0, zero_mem_subsetSums X⟩

/-- Characterization of `subsetSums X` as sums of sub-multisets `Y ≤ X`. -/
theorem mem_subsetSums_iff {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {X : Multiset α} {s : α} :
    s ∈ subsetSums X ↔ ∃ Y ≤ X, Y.sum = s := by
  induction X using Multiset.induction generalizing s with
  | empty =>
    simp only [subsetSums_zero, Finset.mem_singleton, Multiset.le_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, rfl⟩
    · rintro ⟨Y, rfl, rfl⟩; rfl
  | cons x X ih =>
    rw [subsetSums_cons_eq_union, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨Y, hY, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨Y, hY.trans (Multiset.le_cons_self X x), rfl⟩
      · obtain ⟨Y, hY, rfl⟩ := ih.1 hb
        exact ⟨x ::ₘ Y, Multiset.cons_le_cons x hY, by simp [add_comm]⟩
    · rintro ⟨Y, hY, rfl⟩
      by_cases hx : x ∈ Y
      · right
        refine ⟨(Y.erase x).sum, ih.2 ⟨Y.erase x, ?_, rfl⟩, ?_⟩
        · have hcons : x ::ₘ Y.erase x ≤ x ::ₘ X := by
            simpa [Multiset.cons_erase hx] using hY
          exact (Multiset.cons_le_cons_iff x).1 hcons
        · calc
            (Y.erase x).sum + x = x + (Y.erase x).sum := add_comm _ _
            _ = (x ::ₘ Y.erase x).sum := (Multiset.sum_cons x _).symm
            _ = Y.sum := by rw [Multiset.cons_erase hx]
      · left
        refine ⟨Y, ?_, rfl⟩
        exact (Multiset.le_cons_of_notMem hx).1 hY

/-- Monotonicity of `subsetSums` under sub-multisets. -/
theorem subsetSums_mono {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {X Y : Multiset α} (h : X ≤ Y) : subsetSums X ⊆ subsetSums Y := fun _ hs ↦
  let ⟨Z, hZ, hsum⟩ := mem_subsetSums_iff.1 hs
  mem_subsetSums_iff.2 ⟨Z, hZ.trans h, hsum⟩

/-- Every element of `X` is a subset sum of `X`. -/
theorem mem_subsetSums_of_mem {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {X : Multiset α} {x : α} (hx : x ∈ X) : x ∈ subsetSums X :=
  mem_subsetSums_iff.2 ⟨{x}, Multiset.singleton_le.2 hx, Multiset.sum_singleton x⟩

/-- For a `Finset A`, `subsetSums A.val` coincides with Mathlib's `A.subsetSum`. -/
theorem subsetSums_finset {α : Type*} [AddCommMonoid α] [DecidableEq α] (A : Finset α) :
    subsetSums A.val = A.subsetSum := by
  ext s
  rw [mem_subsetSums_iff, Finset.mem_subsetSum_iff]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    have hnd : Y.Nodup := Multiset.nodup_of_le hY A.nodup
    refine ⟨⟨Y, hnd⟩, ?_, (Finset.sum_val (s := ⟨Y, hnd⟩)).symm⟩
    intro x hx
    exact Multiset.mem_of_le hY hx
  · rintro ⟨B, hBA, rfl⟩
    exact ⟨B.val, Finset.val_le_iff.2 hBA, Finset.sum_val B⟩

/-- High-dimensional truncated subset sums $\mathcal{S}(X, t) = \mathcal{S}(X) \cap [0 \dots t]^d$
(`main.tex:355`). -/
def subsetSumsUpTo (d : ℕ) (X : Multiset (Fin d → ℕ)) (t : ℕ) : Finset (Fin d → ℕ) :=
  subsetSums X ∩ box d t

/-- Membership characterization for `subsetSumsUpTo`. -/
theorem mem_subsetSumsUpTo_iff {d : ℕ} {X : Multiset (Fin d → ℕ)} {t : ℕ} {s : Fin d → ℕ} :
    s ∈ subsetSumsUpTo d X t ↔ s ∈ subsetSums X ∧ ∀ i : Fin d, s i ≤ t := by
  simp [subsetSumsUpTo, mem_box_iff]

/-- `0` always belongs to `subsetSumsUpTo d X t`. -/
@[simp]
theorem zero_mem_subsetSumsUpTo (d : ℕ) (X : Multiset (Fin d → ℕ)) (t : ℕ) :
    (0 : Fin d → ℕ) ∈ subsetSumsUpTo d X t :=
  Finset.mem_inter.2 ⟨zero_mem_subsetSums X, zero_mem_box d t⟩

/-- `subsetSumsUpTo d X t` is always nonempty. -/
theorem subsetSumsUpTo_nonempty (d : ℕ) (X : Multiset (Fin d → ℕ)) (t : ℕ) :
    (subsetSumsUpTo d X t).Nonempty :=
  ⟨0, zero_mem_subsetSumsUpTo d X t⟩

/-- Cardinality of `subsetSumsUpTo d X t` is always positive. -/
theorem card_subsetSumsUpTo_pos (d : ℕ) (X : Multiset (Fin d → ℕ)) (t : ℕ) :
    0 < (subsetSumsUpTo d X t).card :=
  (subsetSumsUpTo_nonempty d X t).card_pos

/-- `subsetSumsUpTo d X t` is contained in `box d t`. -/
theorem subsetSumsUpTo_subset_box (d : ℕ) (X : Multiset (Fin d → ℕ)) (t : ℕ) :
    subsetSumsUpTo d X t ⊆ box d t :=
  Finset.inter_subset_right

/-- Monotonicity of `subsetSumsUpTo` in the multiset `X`. -/
theorem subsetSumsUpTo_mono {d : ℕ} {X Y : Multiset (Fin d → ℕ)} {t : ℕ} (h : X ≤ Y) :
    subsetSumsUpTo d X t ⊆ subsetSumsUpTo d Y t :=
  Finset.inter_subset_inter_right (subsetSums_mono h)

/-- Monotonicity of `subsetSumsUpTo` in the target `t`. -/
theorem subsetSumsUpTo_mono_target {d : ℕ} {X : Multiset (Fin d → ℕ)} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    subsetSumsUpTo d X t₁ ⊆ subsetSumsUpTo d X t₂ :=
  Finset.inter_subset_inter_left (box_mono h)

/-- Divide-and-conquer identity (`eq:divide-and-conquer`, `main.tex:368-370`):
$\mathcal{S}(X_1 + X_2, t) = (\mathcal{S}(X_1, t) + \mathcal{S}(X_2, t)) \cap [0 \dots t]^d$. -/
theorem subsetSumsUpTo_add (d : ℕ) (X₁ X₂ : Multiset (Fin d → ℕ)) (t : ℕ) :
    subsetSumsUpTo d (X₁ + X₂) t =
      (subsetSumsUpTo d X₁ t + subsetSumsUpTo d X₂ t) ∩ box d t := by
  ext s
  simp only [subsetSumsUpTo, subsetSums_add, Finset.mem_inter, Finset.mem_add, mem_box_iff]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hle⟩
    refine ⟨⟨a, ⟨ha, fun i ↦ (Nat.le_add_right (a i) (b i)).trans (hle i)⟩,
      b, ⟨hb, fun i ↦ (Nat.le_add_left (b i) (a i)).trans (hle i)⟩, rfl⟩, hle⟩
  · rintro ⟨⟨a, ⟨ha, _⟩, b, ⟨hb, _⟩, rfl⟩, hle⟩
    exact ⟨⟨a, ha, b, hb, rfl⟩, hle⟩

/-- Indexed sum of truncated subset sums lies inside the combined truncated subset sums whenever
the targets sum to at most `t`. -/
theorem sum_subsetSumsUpTo_subset {ι : Type*} (d : ℕ) (s : Finset ι)
    (X : ι → Multiset (Fin d → ℕ)) (tb : ι → ℕ) {t : ℕ} (ht : ∑ i ∈ s, tb i ≤ t) :
    ∑ i ∈ s, subsetSumsUpTo d (X i) (tb i) ⊆ subsetSumsUpTo d (∑ i ∈ s, X i) t := by
  classical
  have hsub : ∀ u : Finset ι,
      ∑ i ∈ u, subsetSumsUpTo d (X i) (tb i) ⊆
        subsetSumsUpTo d (∑ i ∈ u, X i) (∑ i ∈ u, tb i) := by
    intro u
    induction u using Finset.induction with
    | empty =>
      intro z hz
      rw [Finset.sum_empty] at hz ⊢
      have hz0 : z = 0 := Finset.mem_singleton.1 hz
      subst hz0
      exact zero_mem_subsetSumsUpTo d 0 0
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
      have hy' := ih hy
      rw [mem_subsetSumsUpTo_iff] at hx hy' ⊢
      refine ⟨?_, fun i ↦ Nat.add_le_add (hx.2 i) (hy'.2 i)⟩
      rw [subsetSums_add]
      exact Finset.add_mem_add hx.1 hy'.1
  exact (hsub s).trans (subsetSumsUpTo_mono_target ht)

/-- 1-dimensional truncated subset sums $\mathcal{S}(X, t) \subseteq [0 \dots t]$. -/
def subsetSumsUpTo1D (X : Multiset ℕ) (t : ℕ) : Finset ℕ :=
  subsetSums X ∩ Finset.range (t + 1)

/-- Canonical additive equivalence `Fin 1 → ℕ ≃+ ℕ` evaluating at coordinate `0`. -/
@[expose]
def vec1Equiv : (Fin 1 → ℕ) ≃+ ℕ where
  toFun v := v 0
  invFun n _ := n
  left_inv v := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Evaluation of `vec1Equiv` at coordinate `0`. -/
@[simp]
theorem vec1Equiv_apply (v : Fin 1 → ℕ) : vec1Equiv v = v 0 := rfl

/-- Evaluation of `vec1Equiv.symm` at any coordinate `i : Fin 1`. -/
@[simp]
theorem vec1Equiv_symm_apply (n : ℕ) (i : Fin 1) : vec1Equiv.symm n i = n := rfl

/-- Exact correspondence between 1D subset sums and `d = 1` vector subset sums. -/
theorem subsetSumsUpTo_one_equiv (X : Multiset ℕ) (t : ℕ) :
    (subsetSumsUpTo 1 (X.map vec1Equiv.symm) t).image vec1Equiv = subsetSumsUpTo1D X t := by
  ext s
  simp only [Finset.mem_image, mem_subsetSumsUpTo_iff, subsetSumsUpTo1D, Finset.mem_inter,
    Finset.mem_range, Nat.lt_succ_iff, mem_subsetSums_iff]
  constructor
  · rintro ⟨v, ⟨⟨Y, hY, rfl⟩, hv⟩, rfl⟩
    refine ⟨⟨Y.map vec1Equiv, ?_, ?_⟩, hv 0⟩
    · have h := Multiset.map_le_map (f := vec1Equiv) hY
      simpa [Multiset.map_map] using h
    · exact (map_multiset_sum vec1Equiv Y).symm
  · rintro ⟨⟨Y, hY, rfl⟩, hs⟩
    refine ⟨vec1Equiv.symm Y.sum, ⟨⟨Y.map vec1Equiv.symm, Multiset.map_le_map hY, ?_⟩, ?_⟩, ?_⟩
    · exact (map_multiset_sum vec1Equiv.symm Y).symm
    · intro i; fin_cases i; exact hs
    · exact vec1Equiv.apply_symm_apply Y.sum

/-! ### Unbounded subset sums -/

/-- The infinite set of unbounded subset sums $\mathcal{S}^*(X)$ (`main.tex:355`), modeled as
the additive submonoid generated by the elements of `X`. -/
def unboundedSubsetSums {α : Type*} [AddCommMonoid α] (X : Multiset α) : Set α :=
  (AddSubmonoid.closure {x | x ∈ X} : Set α)

/-- Computable high-dimensional truncated unbounded subset sums
$\mathcal{S}^*(X, t) = \mathcal{S}^*(X) \cap [0 \dots t]^d$ (`main.tex:355`). -/
def unboundedSubsetSumsUpTo (d : ℕ) (X : Multiset (Fin d → ℕ)) (t : ℕ) : Finset (Fin d → ℕ) :=
  subsetSumsUpTo d (X.toFinset.val.bind fun x ↦ Multiset.replicate t x) t

/-- Membership characterization for `unboundedSubsetSums`: it is the `AddSubmonoid.closure` of
the elements of `X`. -/
theorem mem_unboundedSubsetSums_iff {α : Type*} [AddCommMonoid α] {X : Multiset α} {s : α} :
    s ∈ unboundedSubsetSums X ↔ s ∈ AddSubmonoid.closure {x | x ∈ X} := by
  simp only [unboundedSubsetSums]; rfl

/-- Equivalence between `unboundedSubsetSumsUpTo d X t` and `subsetSumsUpTo` on the
`t`-replicated deduplicated multiset. -/
theorem unboundedSubsetSumsUpTo_eq_subsetSumsUpTo_bind (d : ℕ) (X : Multiset (Fin d → ℕ))
    (t : ℕ) :
    unboundedSubsetSumsUpTo d X t =
      subsetSumsUpTo d (X.toFinset.val.bind fun x ↦ Multiset.replicate t x) t := by
  simp only [unboundedSubsetSumsUpTo]

/-- Membership characterization: `unboundedSubsetSumsUpTo d X t` equals
$\mathcal{S}^*(X) \cap [0 \dots t]^d$ exactly. -/
theorem mem_unboundedSubsetSumsUpTo_iff {d : ℕ} {X : Multiset (Fin d → ℕ)} {t : ℕ}
    {s : Fin d → ℕ} :
    s ∈ unboundedSubsetSumsUpTo d X t ↔ s ∈ unboundedSubsetSums X ∧ s ∈ box d t := by
  classical
  simp only [unboundedSubsetSumsUpTo, unboundedSubsetSums, subsetSumsUpTo, Finset.mem_inter]
  constructor
  · rintro ⟨hs, hbox⟩
    refine ⟨?_, hbox⟩
    obtain ⟨Y, hY, rfl⟩ := mem_subsetSums_iff.1 hs
    change Y.sum ∈ AddSubmonoid.closure {x | x ∈ X}
    refine AddSubmonoid.multiset_sum_mem _ Y fun y hy ↦ ?_
    have hy' : y ∈ X.toFinset.val.bind fun x ↦ Multiset.replicate t x := Multiset.mem_of_le hY hy
    rw [Multiset.mem_bind] at hy'
    obtain ⟨x, hx, hyx⟩ := hy'
    have hyeq : y = x := Multiset.eq_of_mem_replicate hyx
    subst hyeq
    exact AddSubmonoid.subset_closure (Multiset.mem_toFinset.1 hx)
  · rintro ⟨hs, hbox⟩
    refine ⟨?_, hbox⟩
    have hex : ∃ Y : Multiset (Fin d → ℕ), (∀ y ∈ Y, y ∈ X ∧ y ≠ 0) ∧ Y.sum = s := by
      change s ∈ AddSubmonoid.closure {x | x ∈ X} at hs
      refine AddSubmonoid.closure_induction ?_ ?_ ?_ hs
      · intro x hx
        by_cases h0 : x = 0
        · exact ⟨0, by simp, h0.symm⟩
        · exact ⟨{x}, fun y hy ↦ by rw [Multiset.mem_singleton.1 hy]; exact ⟨hx, h0⟩,
            Multiset.sum_singleton x⟩
      · exact ⟨0, by simp, rfl⟩
      · rintro a b _ _ ⟨Y₁, hY₁, rfl⟩ ⟨Y₂, hY₂, rfl⟩
        refine ⟨Y₁ + Y₂, fun y hy ↦ ?_, Multiset.sum_add Y₁ Y₂⟩
        rcases Multiset.mem_add.1 hy with h1 | h2
        · exact hY₁ y h1
        · exact hY₂ y h2
    obtain ⟨Y, hY, rfl⟩ := hex
    refine mem_subsetSums_iff.2 ⟨Y, ?_, rfl⟩
    rw [Multiset.le_iff_count]
    intro y
    by_cases hyY : y ∈ Y
    · obtain ⟨hyX, hy0⟩ := hY y hyY
      have hcoord : ∃ i : Fin d, 1 ≤ y i := by
        by_contra h
        push Not at h
        apply hy0
        ext i
        exact Nat.lt_one_iff.1 (h i)
      obtain ⟨i, hi⟩ := hcoord
      have hcnt : Y.count y ≤ t := by
        have h1 : Y.count y * y i ≤ Y.sum i := by
          have hrep : Multiset.replicate (Y.count y) y ≤ Y :=
            Multiset.le_count_iff_replicate_le.1 le_rfl
          have hsum_le : (Multiset.replicate (Y.count y) y).sum i ≤ Y.sum i := by
            obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.1 hrep
            conv_rhs => rw [hR]
            rw [Multiset.sum_add, Pi.add_apply]
            exact Nat.le_add_right _ _
          simpa [Multiset.sum_replicate, nsmul_eq_mul] using hsum_le
        have h2 : Y.sum i ≤ t := mem_box_iff.1 hbox i
        have h3 : Y.count y ≤ Y.count y * y i := Nat.le_mul_of_pos_right _ hi
        exact h3.trans (h1.trans h2)
      have hmem_toFinset : y ∈ X.toFinset.val := Multiset.mem_toFinset.2 hyX
      have hle_bind : Multiset.replicate t y ≤
          X.toFinset.val.bind fun x ↦ Multiset.replicate t x := by
        obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hmem_toFinset
        rw [hR, Multiset.cons_bind]
        exact Multiset.le_add_right _ _
      have hcnt_bind : t ≤ (X.toFinset.val.bind fun x ↦ Multiset.replicate t x).count y := by
        have := Multiset.le_iff_count.1 hle_bind y
        simpa [Multiset.count_replicate_self] using this
      exact hcnt.trans hcnt_bind
    · rw [Multiset.count_eq_zero.2 hyY]
      exact Nat.zero_le _

/-- `0` always belongs to `unboundedSubsetSumsUpTo d X t`. -/
@[simp]
theorem zero_mem_unboundedSubsetSumsUpTo (d : ℕ) (X : Multiset (Fin d → ℕ)) (t : ℕ) :
    (0 : Fin d → ℕ) ∈ unboundedSubsetSumsUpTo d X t :=
  mem_unboundedSubsetSumsUpTo_iff.2 ⟨AddSubmonoid.zero_mem _, zero_mem_box d t⟩

/-- `unboundedSubsetSumsUpTo d X t` is always nonempty. -/
theorem unboundedSubsetSumsUpTo_nonempty (d : ℕ) (X : Multiset (Fin d → ℕ)) (t : ℕ) :
    (unboundedSubsetSumsUpTo d X t).Nonempty :=
  ⟨0, zero_mem_unboundedSubsetSumsUpTo d X t⟩

/-- `unboundedSubsetSumsUpTo d X t` is contained in `box d t`. -/
theorem unboundedSubsetSumsUpTo_subset_box (d : ℕ) (X : Multiset (Fin d → ℕ)) (t : ℕ) :
    unboundedSubsetSumsUpTo d X t ⊆ box d t := fun _ h ↦
  (mem_unboundedSubsetSumsUpTo_iff.1 h).2

/-- Monotonicity of `unboundedSubsetSumsUpTo` in `X`. -/
theorem unboundedSubsetSumsUpTo_mono {d : ℕ} {X Y : Multiset (Fin d → ℕ)} {t : ℕ} (h : X ≤ Y) :
    unboundedSubsetSumsUpTo d X t ⊆ unboundedSubsetSumsUpTo d Y t := by
  intro s hs
  rw [mem_unboundedSubsetSumsUpTo_iff] at hs ⊢
  refine ⟨AddSubmonoid.closure_mono (fun x hx ↦ Multiset.mem_of_le h hx) hs.1, hs.2⟩

/-- Monotonicity of `unboundedSubsetSumsUpTo` in `t`. -/
theorem unboundedSubsetSumsUpTo_mono_target {d : ℕ} {X : Multiset (Fin d → ℕ)} {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) :
    unboundedSubsetSumsUpTo d X t₁ ⊆ unboundedSubsetSumsUpTo d X t₂ := by
  intro s hs
  rw [mem_unboundedSubsetSumsUpTo_iff] at hs ⊢
  exact ⟨hs.1, box_mono h hs.2⟩

/-- Closure of `unboundedSubsetSums` under addition: bounded sums of elements in
`unboundedSubsetSumsUpTo d X t₁` and `unboundedSubsetSumsUpTo d X t₂` stay in
`unboundedSubsetSumsUpTo d X (t₁ + t₂)`. -/
theorem unboundedSubsetSumsUpTo_add_subset (d : ℕ) (X : Multiset (Fin d → ℕ)) (t₁ t₂ : ℕ) :
    unboundedSubsetSumsUpTo d X t₁ + unboundedSubsetSumsUpTo d X t₂ ⊆
      unboundedSubsetSumsUpTo d X (t₁ + t₂) := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hz
  rw [mem_unboundedSubsetSumsUpTo_iff] at ha hb ⊢
  exact ⟨AddSubmonoid.add_mem _ ha.1 hb.1,
    mem_box_iff.2 fun i ↦ Nat.add_le_add (mem_box_iff.1 ha.2 i) (mem_box_iff.1 hb.2 i)⟩

/-- 1-dimensional truncated unbounded subset sums $\mathcal{S}^*(X, t) \subseteq [0 \dots t]$. -/
def unboundedSubsetSumsUpTo1D (X : Multiset ℕ) (t : ℕ) : Finset ℕ :=
  subsetSumsUpTo1D (X.toFinset.val.bind fun x ↦ Multiset.replicate t x) t

/-- Exact correspondence between 1D unbounded subset sums and `d = 1` vector unbounded subset
sums. -/
theorem unboundedSubsetSumsUpTo_one_equiv (X : Multiset ℕ) (t : ℕ) :
    (unboundedSubsetSumsUpTo 1 (X.map vec1Equiv.symm) t).image vec1Equiv =
      unboundedSubsetSumsUpTo1D X t := by
  have h1 : ((X.map vec1Equiv.symm).toFinset.val.bind fun x ↦ Multiset.replicate t x) =
      (X.toFinset.val.bind fun x ↦ Multiset.replicate t x).map vec1Equiv.symm := by
    have htf : (X.map vec1Equiv.symm).toFinset.val = X.toFinset.val.map vec1Equiv.symm := by
      have : (X.map vec1Equiv.symm).toFinset = X.toFinset.image vec1Equiv.symm := by
        ext v; simp
      rw [this, Finset.image_val_of_injOn (vec1Equiv.symm.injective.injOn)]
    rw [htf, Multiset.map_bind, Multiset.bind_map]
    congr 1
    ext x
    simp [Multiset.map_replicate]
  simp only [unboundedSubsetSumsUpTo, unboundedSubsetSumsUpTo1D, h1]
  rw [subsetSumsUpTo_one_equiv]

/-! ### Base-$(2t + 1)$ encoding of vectors (Footnote 1, `main.tex:352`) -/

/-- Base-$(2t + 1)$ integer encoding $\phi(x) = \sum_{i=0}^{d-1} x_i (2t + 1)^i$ of a vector
`x : Fin d → ℕ` (Footnote 1, `main.tex:352`). -/
def encodeVec (d t : ℕ) (x : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, x i * (2 * t + 1) ^ i.val

/-- Inverse base-$(2t + 1)$ decoding recovering each coordinate from its digit. -/
def decodeVec (d t : ℕ) (n : ℕ) : Fin d → ℕ :=
  fun i ↦ (n / (2 * t + 1) ^ i.val) % (2 * t + 1)

/-- Additivity of `encodeVec`. -/
theorem encodeVec_add (d t : ℕ) (x y : Fin d → ℕ) :
    encodeVec d t (x + y) = encodeVec d t x + encodeVec d t y := by
  simp [encodeVec, add_mul, Finset.sum_add_distrib]

/-- `encodeVec` maps `0` to `0`. -/
@[simp]
theorem encodeVec_zero (d t : ℕ) : encodeVec d t 0 = 0 := by
  simp [encodeVec]

/-- Upper bound on `encodeVec` for vectors in `box d (2 * t)`. -/
theorem encodeVec_lt (d t : ℕ) {x : Fin d → ℕ} (hx : x ∈ box d (2 * t)) :
    encodeVec d t x < (2 * t + 1) ^ d := by
  have haux : ∀ m : ℕ, ∀ f : Fin m → ℕ, (∀ i, f i ≤ 2 * t) →
      ∑ i : Fin m, f i * (2 * t + 1) ^ i.val < (2 * t + 1) ^ m := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro f hf
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin m, f i.castSucc * (2 * t + 1) ^ i.val < (2 * t + 1) ^ m :=
        ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
      have h2 : f (Fin.last m) ≤ 2 * t := hf (Fin.last m)
      have h3 : (f (Fin.last m) + 1) * (2 * t + 1) ^ m ≤ (2 * t + 1) * (2 * t + 1) ^ m :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ h2)
      calc
        ∑ i : Fin m, f i.castSucc * (2 * t + 1) ^ (i.castSucc : ℕ) +
            f (Fin.last m) * (2 * t + 1) ^ (Fin.last m : ℕ)
          < (2 * t + 1) ^ m + f (Fin.last m) * (2 * t + 1) ^ m := Nat.add_lt_add_right h1 _
        _ = (f (Fin.last m) + 1) * (2 * t + 1) ^ m := by ring
        _ ≤ (2 * t + 1) * (2 * t + 1) ^ m := h3
        _ = (2 * t + 1) ^ (m + 1) := by rw [pow_succ']
  exact haux d x (mem_box_iff.1 hx)

/-- Left inverse property of `decodeVec` on `box d (2 * t)`. -/
theorem decodeVec_encodeVec (d t : ℕ) {x : Fin d → ℕ} (hx : x ∈ box d (2 * t)) :
    decodeVec d t (encodeVec d t x) = x := by
  have hb : 0 < 2 * t + 1 := Nat.succ_pos _
  ext j
  simp only [decodeVec, encodeVec]
  set B := 2 * t + 1
  let lo : Finset (Fin d) := Finset.univ.filter fun i ↦ i.val < j.val
  let hi : Finset (Fin d) := Finset.univ.filter fun i ↦ j.val < i.val
  have hpart : (∑ i : Fin d, x i * B ^ i.val) =
      (∑ i ∈ lo, x i * B ^ i.val) + x j * B ^ j.val + ∑ i ∈ hi, x i * B ^ i.val := by
    have hdisj1 : Disjoint lo {j} := by
      rw [Finset.disjoint_singleton_right]
      simp [lo]
    have hdisj2 : Disjoint (lo ∪ {j}) hi := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hi1 hi2
      rcases hi1 with ⟨_, hlt⟩ | rfl <;> omega
    have huniv : Finset.univ = (lo ∪ {j}) ∪ hi := by
      ext i
      simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        Finset.mem_univ, true_and, true_iff]
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlo : ∑ i ∈ lo, x i * B ^ i.val < B ^ j.val := by
    have heq : ∑ i ∈ lo, x i * B ^ i.val =
        ∑ i : Fin j.val, x ⟨i.val, i.isLt.trans j.isLt⟩ * B ^ i.val := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro b _
        exact ⟨⟨b.val, b.isLt.trans j.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [heq]
    exact encodeVec_lt j.val t
      (mem_box_iff.2 fun i ↦ mem_box_iff.1 hx ⟨i.val, i.isLt.trans j.isLt⟩)
  have hhi : ∃ q, ∑ i ∈ hi, x i * B ^ i.val = q * B ^ (j.val + 1) := by
    refine ⟨∑ i ∈ hi, x i * B ^ (i.val - (j.val + 1)), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    have hlt : j.val + 1 ≤ i.val := (Finset.mem_filter.1 hi').2
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hlt]
  obtain ⟨q, hq⟩ := hhi
  have hpow : 0 < B ^ j.val := pow_pos hb _
  rw [hpart, hq, show q * B ^ (j.val + 1) = (q * B) * B ^ j.val by rw [pow_succ]; ring]
  rw [show (∑ i ∈ lo, x i * B ^ i.val) + x j * B ^ j.val + (q * B) * B ^ j.val =
      (∑ i ∈ lo, x i * B ^ i.val) + (x j + q * B) * B ^ j.val by ring]
  rw [Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  exact Nat.lt_succ_of_le (mem_box_iff.1 hx j)

/-- Injectivity of `encodeVec d t` on `box d (2 * t)`. -/
theorem encodeVec_injOn (d t : ℕ) :
    Set.InjOn (encodeVec d t) (box d (2 * t) : Set (Fin d → ℕ)) := by
  intro x hx y hy hxy
  have hx' := decodeVec_encodeVec d t (Finset.mem_coe.1 hx)
  have hy' := decodeVec_encodeVec d t (Finset.mem_coe.1 hy)
  rw [← hx', ← hy', hxy]

/-- Sumset computation in `[0 .. t]^d` reduces to 1D integer sumset computation via `encodeVec`
and `decodeVec` (Footnote 1, `main.tex:352`). -/
theorem decodeVec_image_add_encodeVec {d t : ℕ} {A B : Finset (Fin d → ℕ)}
    (hA : A ⊆ box d t) (hB : B ⊆ box d t) :
    (A.image (encodeVec d t) + B.image (encodeVec d t)).image (decodeVec d t) = A + B := by
  have himg : A.image (encodeVec d t) + B.image (encodeVec d t) =
      (A + B).image (encodeVec d t) := by
    ext n
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, encodeVec_add d t a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨encodeVec d t a, ⟨a, ha, rfl⟩, encodeVec d t b, ⟨b, hb, rfl⟩,
        (encodeVec_add d t a b).symm⟩
  rw [himg, Finset.image_image]
  ext z
  simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hw
    have hwbox : a + b ∈ box d (2 * t) := mem_box_iff.2 fun i ↦ by
      have ha' := mem_box_iff.1 (hA ha) i
      have hb' := mem_box_iff.1 (hB hb) i
      change a i + b i ≤ 2 * t
      omega
    rw [decodeVec_encodeVec d t hwbox]
    exact Finset.add_mem_add ha hb
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hz
    have hwbox : a + b ∈ box d (2 * t) := mem_box_iff.2 fun i ↦ by
      have ha' := mem_box_iff.1 (hA ha) i
      have hb' := mem_box_iff.1 (hB hb) i
      change a i + b i ≤ 2 * t
      omega
    exact ⟨a + b, Finset.add_mem_add ha hb, decodeVec_encodeVec d t hwbox⟩

/-! ### `Cslib.FreeM` query/cost model and budgeted execution -/

/-- Primitive operations for algorithms in the sparse-sumset query-cost model (`Cslib.FreeM`):
- `sumset A B t` invokes Lemma 2.2 (`lem:sparse-conv`, `main.tex:344-350`) to compute `A + B`
  for `A, B ⊆ [0 .. t]^d`;
- `step c` charges `c` elementary RAM/bookkeeping operations. -/
inductive SumsetOp (d : ℕ) : Type → Type where
  /-- Sparse nonnegative sumset computation returning `A + B`. -/
  | sumset (A B : Finset (Fin d → ℕ)) (t : ℕ) : SumsetOp d (Finset (Fin d → ℕ))
  /-- Charge `c` elementary RAM/bookkeeping steps. -/
  | step (c : ℕ) : SumsetOp d PUnit

/-- Free-monad programs over `SumsetOp d` (using `Cslib.FreeM`). -/
abbrev SumsetProg (d : ℕ) := Cslib.FreeM (SumsetOp d)

/-- Issue a sparse sumset query `A + B` with coordinate bound `t`. -/
def sumsetQuery {d : ℕ} (A B : Finset (Fin d → ℕ)) (t : ℕ) :
    SumsetProg d (Finset (Fin d → ℕ)) :=
  Cslib.FreeM.lift (.sumset A B t)

/-- Charge `c` elementary steps. -/
def chargeSteps {d : ℕ} (c : ℕ) : SumsetProg d PUnit :=
  Cslib.FreeM.lift (.step c)

/-- Canonical exact semantics of `SumsetOp d`: `.sumset A B _` returns `A + B` and `.step _`
returns `PUnit.unit`. -/
def sumsetEval {d : ℕ} : {ι : Type} → SumsetOp d ι → ι
  | _, .sumset A B _ => A + B
  | _, .step _ => PUnit.unit

/-- Build a cost weight function on `SumsetOp d` from a cost function `convCost A B t` for
sparse sumset queries, charging `(c : ℝ)` per elementary step. -/
def sumsetWeightOf {d : ℕ}
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ) :
    {ι : Type} → SumsetOp d ι → ℝ
  | _, .sumset A B t => convCost A B t
  | _, .step c => (c : ℝ)

/-- Deterministic sparse sumset cost model (Lemma 2.2(1), Bringmann–Fischer–Nakos 2022,
`main.tex:347`): `C_conv * (|A + B| + 1) * (log(t + 2))^p`. -/
@[expose]
noncomputable def detConvCost {d : ℕ} (C_conv : ℝ) (p : ℕ)
    (A B : Finset (Fin d → ℕ)) (t : ℕ) : ℝ :=
  C_conv * (((A + B).card + 1 : ℕ) : ℝ) * (Real.log ((t : ℝ) + 2)) ^ p

/-- Las Vegas sparse sumset cost model (Lemma 2.2(2), Jin–Xu 2024, `main.tex:348`):
`C_conv * (|A + B| + 1) * log(|A + B| + 2)`. -/
@[expose]
noncomputable def lvConvCost {d : ℕ} (C_conv : ℝ)
    (A B : Finset (Fin d → ℕ)) (_t : ℕ) : ℝ :=
  C_conv * (((A + B).card + 1 : ℕ) : ℝ) * Real.log (((A + B).card : ℝ) + 2)

/-- Nonnegativity of `detConvCost` when `0 ≤ C_conv`. -/
theorem detConvCost_nonneg {d : ℕ} {C_conv : ℝ} (hC : 0 ≤ C_conv) (p : ℕ)
    (A B : Finset (Fin d → ℕ)) (t : ℕ) :
    0 ≤ detConvCost C_conv p A B t := by
  unfold detConvCost
  have hlog : 0 ≤ Real.log ((t : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
  exact mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hlog p)

/-- Nonnegativity of `lvConvCost` when `0 ≤ C_conv`. -/
theorem lvConvCost_nonneg {d : ℕ} {C_conv : ℝ} (hC : 0 ≤ C_conv)
    (A B : Finset (Fin d → ℕ)) (t : ℕ) :
    0 ≤ lvConvCost C_conv A B t := by
  unfold lvConvCost
  have hlog : 0 ≤ Real.log (((A + B).card : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (A + B).card])
  exact mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) hlog

/-- Upper bound on `detConvCost` from an upper bound on its log factor. -/
theorem detConvCost_le_mul {d : ℕ} {C_conv M : ℝ} {p t : ℕ}
    (h : C_conv * (Real.log ((t : ℝ) + 2)) ^ p ≤ M) (A B : Finset (Fin d → ℕ)) :
    detConvCost C_conv p A B t ≤ M * (((A + B).card + 1 : ℕ) : ℝ) := by
  unfold detConvCost
  calc
    C_conv * (((A + B).card + 1 : ℕ) : ℝ) * (Real.log ((t : ℝ) + 2)) ^ p
      = (C_conv * (Real.log ((t : ℝ) + 2)) ^ p) * (((A + B).card + 1 : ℕ) : ℝ) := by ring
    _ ≤ M * (((A + B).card + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

/-- Monotonicity of `detConvCost` in an upper bound on `(A + B).card`. -/
theorem detConvCost_le_of_card_le {d : ℕ} {C_conv : ℝ} (hC : 0 ≤ C_conv) (p : ℕ)
    {A B : Finset (Fin d → ℕ)} {m : ℕ} (hm : (A + B).card ≤ m) (t : ℕ) :
    detConvCost C_conv p A B t ≤
      C_conv * ((m + 1 : ℕ) : ℝ) * (Real.log ((t : ℝ) + 2)) ^ p := by
  unfold detConvCost
  have hlog : 0 ≤ (Real.log ((t : ℝ) + 2)) ^ p :=
    pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])) p
  have hc : (((A + B).card + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hm 1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hC) hlog

/-- Value of `lvConvCost` when `A + B = ∅`. -/
theorem lvConvCost_of_add_eq_empty {d : ℕ} (C_conv : ℝ) {A B : Finset (Fin d → ℕ)}
    (h : A + B = ∅) (t : ℕ) :
    lvConvCost C_conv A B t = C_conv * Real.log 2 := by
  simp [lvConvCost, h]

/-- Upper bound on `lvConvCost` from an upper bound on its log factor. -/
theorem lvConvCost_le_mul {d : ℕ} {C_conv M : ℝ} {A B : Finset (Fin d → ℕ)}
    (h : C_conv * Real.log (((A + B).card : ℝ) + 2) ≤ M) (t : ℕ) :
    lvConvCost C_conv A B t ≤ M * (((A + B).card + 1 : ℕ) : ℝ) := by
  unfold lvConvCost
  calc
    C_conv * (((A + B).card + 1 : ℕ) : ℝ) * Real.log (((A + B).card : ℝ) + 2)
      = (C_conv * Real.log (((A + B).card : ℝ) + 2)) * (((A + B).card + 1 : ℕ) : ℝ) := by ring
    _ ≤ M * (((A + B).card + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

/-- Monotonicity of `lvConvCost` in an upper bound on `(A + B).card`. -/
theorem lvConvCost_le_of_card_le {d : ℕ} {C_conv : ℝ} (hC : 0 ≤ C_conv)
    {A B : Finset (Fin d → ℕ)} {m : ℕ} (hm : (A + B).card ≤ m) (t : ℕ) :
    lvConvCost C_conv A B t ≤
      C_conv * ((m + 1 : ℕ) : ℝ) * Real.log ((m : ℝ) + 2) := by
  unfold lvConvCost
  have hcard_r : (((A + B).card + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hm 1
  have hlog_r : Real.log (((A + B).card : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) :=
    Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (A + B).card]) (by
      have : ((A + B).card : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
      linarith)
  have hlog_nn : 0 ≤ Real.log (((A + B).card : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (A + B).card])
  exact mul_le_mul (mul_le_mul_of_nonneg_left hcard_r hC) hlog_r hlog_nn
    (mul_nonneg hC (Nat.cast_nonneg _))

/-- Evaluate a `SumsetProg d` program under `sumsetEval`. -/
def evalProg {d : ℕ} {α : Type} (p : SumsetProg d α) : α :=
  Cslib.FreeM.eval sumsetEval p

/-- Total weighted cost of a `SumsetProg d` program under weight `w`. -/
def costProg {d : ℕ} {α : Type} (w : {ι : Type} → SumsetOp d ι → ℝ) (p : SumsetProg d α) : ℝ :=
  Cslib.FreeM.cost sumsetEval w p

/-- `evalProg` on `pure`. -/
@[simp]
theorem evalProg_pure {d : ℕ} {α : Type} (a : α) :
    evalProg (d := d) (pure a) = a := by
  simp [evalProg]

/-- `evalProg` on `bind`. -/
@[simp]
theorem evalProg_bind {d : ℕ} {α β : Type} (p : SumsetProg d α) (f : α → SumsetProg d β) :
    evalProg (p >>= f) = evalProg (f (evalProg p)) :=
  Cslib.FreeM.eval_bind sumsetEval p f

/-- `evalProg` on `Functor.map`. -/
@[simp]
theorem evalProg_map {d : ℕ} {α β : Type} (f : α → β) (p : SumsetProg d α) :
    evalProg (f <$> p) = f (evalProg p) :=
  Cslib.FreeM.eval_map sumsetEval p f

/-- `evalProg` on `sumsetQuery`. -/
@[simp]
theorem evalProg_sumsetQuery {d : ℕ} (A B : Finset (Fin d → ℕ)) (t : ℕ) :
    evalProg (sumsetQuery A B t) = A + B := by
  simp [evalProg, sumsetQuery, sumsetEval]

/-- `evalProg` on `chargeSteps`. -/
@[simp]
theorem evalProg_chargeSteps {d : ℕ} (c : ℕ) :
    evalProg (chargeSteps (d := d) c) = PUnit.unit := by
  simp [evalProg, chargeSteps, sumsetEval]

/-- `costProg` on `pure`. -/
@[simp]
theorem costProg_pure {d : ℕ} {α : Type} (w : {ι : Type} → SumsetOp d ι → ℝ) (a : α) :
    costProg w (pure a : SumsetProg d α) = 0 := by
  simp [costProg]

/-- `costProg` on `bind`. -/
@[simp]
theorem costProg_bind {d : ℕ} {α β : Type} (w : {ι : Type} → SumsetOp d ι → ℝ)
    (p : SumsetProg d α) (f : α → SumsetProg d β) :
    costProg w (p >>= f) = costProg w p + costProg w (f (evalProg p)) :=
  Cslib.FreeM.cost_bind sumsetEval w p f

/-- `costProg` on `Functor.map`. -/
@[simp]
theorem costProg_map {d : ℕ} {α β : Type} (w : {ι : Type} → SumsetOp d ι → ℝ)
    (f : α → β) (p : SumsetProg d α) :
    costProg w (f <$> p) = costProg w p :=
  Cslib.FreeM.cost_map sumsetEval w p f

/-- `costProg` on `sumsetQuery`. -/
@[simp]
theorem costProg_sumsetQuery {d : ℕ}
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ)
    (A B : Finset (Fin d → ℕ)) (t : ℕ) :
    costProg (sumsetWeightOf convCost) (sumsetQuery A B t) = convCost A B t := by
  simp [costProg, sumsetQuery, sumsetWeightOf]

/-- `costProg` on `chargeSteps`. -/
@[simp]
theorem costProg_chargeSteps {d : ℕ}
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ) (c : ℕ) :
    costProg (sumsetWeightOf convCost) (chargeSteps (d := d) c) = (c : ℝ) := by
  simp [costProg, chargeSteps, sumsetWeightOf]

/-- Nonnegativity of `costProg` whenever all operation weights are nonnegative. -/
theorem costProg_nonneg {d : ℕ} {α : Type} {w : {ι : Type} → SumsetOp d ι → ℝ}
    (hw : ∀ {ι : Type} (op : SumsetOp d ι), 0 ≤ w op) (p : SumsetProg d α) :
    0 ≤ costProg w p := by
  induction p with
  | pure a => simp
  | liftBind op cont ih =>
    change 0 ≤ w op + costProg w (cont (sumsetEval op))
    exact add_nonneg (hw op) (ih (sumsetEval op))

/-- Nonnegativity of `sumsetWeightOf convCost` whenever `convCost` is nonnegative. -/
theorem sumsetWeightOf_nonneg {d : ℕ}
    {convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ}
    (hconv : ∀ A B t, 0 ≤ convCost A B t) {ι : Type} (op : SumsetOp d ι) :
    0 ≤ sumsetWeightOf convCost op := by
  cases op with
  | sumset A B t => exact hconv A B t
  | step c => exact Nat.cast_nonneg c

/-- Budgeted execution of a `SumsetProg d` program (used for exponential-doubling guesses with
time-budget interruption in `thm:prefix-sumset-high-dim`, `main.tex:544-548`). Interrupts and
returns `none` before executing any operation that would exceed the remaining budget. -/
noncomputable def runWithBudget {d : ℕ} {α : Type} (w : {ι : Type} → SumsetOp d ι → ℝ)
    (budget : ℝ) : SumsetProg d α → Option α × ℝ
  | .pure a => (some a, 0)
  | .liftBind op cont =>
    let c := w op
    if c ≤ budget then
      let (res, spent) := runWithBudget w (budget - c) (cont (sumsetEval op))
      (res, c + spent)
    else
      (none, 0)

/-- Budgeted execution never spends more than `budget` (assuming nonnegative weights and
`0 ≤ budget`). -/
theorem runWithBudget_snd_le {d : ℕ} {α : Type} {w : {ι : Type} → SumsetOp d ι → ℝ}
    (hw : ∀ {ι : Type} (op : SumsetOp d ι), 0 ≤ w op)
    (p : SumsetProg d α) {budget : ℝ} (hb : 0 ≤ budget) :
    0 ≤ (runWithBudget w budget p).2 ∧ (runWithBudget w budget p).2 ≤ budget := by
  induction p generalizing budget with
  | pure a => exact ⟨le_rfl, hb⟩
  | liftBind op cont ih =>
    simp only [runWithBudget]
    split_ifs with h
    · have hrem : 0 ≤ budget - w op := sub_nonneg.2 h
      have ⟨h1, h2⟩ := ih (sumsetEval op) hrem
      exact ⟨add_nonneg (hw op) h1, by linarith⟩
    · exact ⟨le_rfl, hb⟩

/-- Whenever `runWithBudget` returns `some a`, `a` equals `evalProg p`. -/
theorem runWithBudget_eq_some_imp {d : ℕ} {α : Type} {w : {ι : Type} → SumsetOp d ι → ℝ}
    {p : SumsetProg d α} {budget : ℝ} {a : α}
    (h : (runWithBudget w budget p).1 = some a) :
    a = evalProg p := by
  induction p generalizing budget with
  | pure x =>
    simp only [runWithBudget, Option.some.injEq] at h
    exact h.symm
  | liftBind op cont ih =>
    simp only [runWithBudget] at h
    split_ifs at h with hle
    exact ih (sumsetEval op) h

/-- If the full program cost `costProg w p` is at most `budget`, then `runWithBudget` succeeds
with `some (evalProg p)` and exact cost `costProg w p`. -/
theorem runWithBudget_of_cost_le {d : ℕ} {α : Type} {w : {ι : Type} → SumsetOp d ι → ℝ}
    (hw : ∀ {ι : Type} (op : SumsetOp d ι), 0 ≤ w op)
    (p : SumsetProg d α) {budget : ℝ} (h : costProg w p ≤ budget) :
    runWithBudget w budget p = (some (evalProg p), costProg w p) := by
  induction p generalizing budget with
  | pure a => simp [runWithBudget, evalProg, costProg]
  | liftBind op cont ih =>
    have hcost : costProg w (.liftBind op cont) = w op + costProg w (cont (sumsetEval op)) := rfl
    have htail_nonneg : 0 ≤ costProg w (cont (sumsetEval op)) := costProg_nonneg hw _
    have hop_le : w op ≤ budget := by linarith
    have htail_le : costProg w (cont (sumsetEval op)) ≤ budget - w op := by linarith
    simp only [runWithBudget, hop_le, ↓reduceIte, ih (sumsetEval op) htail_le]
    rfl

/-! ### Bellman's dynamic programming algorithm (`alg:bellman`, `main.tex:256-267`) -/

/-- Bellman's dynamic programming algorithm (Algorithm 1, `alg:bellman`, `main.tex:256-267`),
extended cleanly to `d`-dimensional vectors (`main.tex:313`). Charges `S.card + 1` elementary
steps per item `x ∈ X`. -/
def bellmanAlg (d : ℕ) (X : List (Fin d → ℕ)) (t : ℕ) :
    SumsetProg d (Finset (Fin d → ℕ)) :=
  X.foldlM (fun S x ↦ do
    let _ ← chargeSteps (d := d) (S.card + 1)
    pure ((S ∪ S.image (· + x)) ∩ box d t)) {0}

private theorem bellmanAlg_aux (d : ℕ) (X : List (Fin d → ℕ)) (t : ℕ)
    (S₀ : Finset (Fin d → ℕ)) (hS₀ : S₀ ⊆ box d t) :
    evalProg (d := d) (X.foldlM (m := SumsetProg d) (fun S x ↦ do
      let _ ← chargeSteps (d := d) (S.card + 1)
      pure ((S ∪ S.image (· + x)) ∩ box d t)) S₀) =
      (S₀ + subsetSums (X : Multiset (Fin d → ℕ))) ∩ box d t := by
  induction X generalizing S₀ with
  | nil =>
    simp only [List.foldlM_nil, evalProg_pure, Multiset.coe_nil, subsetSums_zero]
    have hadd : S₀ + ({0} : Finset (Fin d → ℕ)) = S₀ := add_zero S₀
    rw [hadd]
    exact (Finset.inter_eq_left.2 hS₀).symm
  | cons x xs ih =>
    simp only [List.foldlM_cons, evalProg_bind, evalProg_pure]
    have hstep : ((S₀ ∪ S₀.image (· + x)) ∩ box d t) ⊆ box d t := Finset.inter_subset_right
    rw [ih _ hstep]
    have hcons : ((x :: xs : List (Fin d → ℕ)) : Multiset (Fin d → ℕ)) =
        x ::ₘ (xs : Multiset (Fin d → ℕ)) := rfl
    rw [hcons, subsetSums_cons_eq_union]
    ext z
    simp only [Finset.mem_inter, Finset.mem_add, Finset.mem_union, Finset.mem_image, mem_box_iff]
    constructor
    · rintro ⟨⟨u, ⟨hu | ⟨a, ha, rfl⟩, _⟩, v, hv, rfl⟩, hz⟩
      · exact ⟨⟨u, hu, v, Or.inl hv, rfl⟩, hz⟩
      · refine ⟨⟨a, ha, v + x, Or.inr ⟨v, hv, rfl⟩, ?_⟩, hz⟩
        abel
    · rintro ⟨⟨a, ha, w, hw | ⟨v, hv, rfl⟩, rfl⟩, hz⟩
      · refine ⟨⟨a, ⟨Or.inl ha, fun i ↦ (Nat.le_add_right _ _).trans (hz i)⟩, w, hw, rfl⟩, hz⟩
      · refine ⟨⟨a + x, ⟨Or.inr ⟨a, ha, rfl⟩, fun i ↦ ?_⟩, v, hv, by abel⟩, hz⟩
        have := hz i
        simp only [Pi.add_apply] at this ⊢
        omega

/-- Exact correctness of Bellman's algorithm (`alg:bellman`, `main.tex:256-267`):
`evalProg (bellmanAlg d X t) = subsetSumsUpTo d X t`. -/
theorem bellmanAlg_eval (d : ℕ) (X : List (Fin d → ℕ)) (t : ℕ) :
    evalProg (bellmanAlg d X t) = subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t := by
  have h := bellmanAlg_aux d X t {0} (Finset.singleton_subset_iff.2 (zero_mem_box d t))
  have h0 : ({0} : Finset (Fin d → ℕ)) + subsetSums (X : Multiset (Fin d → ℕ)) =
      subsetSums (X : Multiset (Fin d → ℕ)) := zero_add _
  rw [bellmanAlg, h, h0, subsetSumsUpTo]

private theorem bellmanAlg_cost_aux (d : ℕ)
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ)
    (X : List (Fin d → ℕ)) (t : ℕ) (S₀ : Finset (Fin d → ℕ)) (hS₀ : S₀ ⊆ box d t) :
    costProg (sumsetWeightOf convCost) (X.foldlM (m := SumsetProg d) (fun S x ↦ do
      let _ ← chargeSteps (d := d) (S.card + 1)
      pure ((S ∪ S.image (· + x)) ∩ box d t)) S₀) ≤
      ((((S₀ + subsetSums (X : Multiset (Fin d → ℕ))) ∩ box d t).card + 1) * X.length : ℕ) := by
  induction X generalizing S₀ with
  | nil =>
    simp [List.foldlM_nil]
  | cons x xs ih =>
    simp only [List.foldlM_cons, costProg_bind, costProg_chargeSteps, costProg_pure, add_zero,
      evalProg_bind, evalProg_pure]
    set S₁ := (S₀ ∪ S₀.image (· + x)) ∩ box d t
    have hS₁ : S₁ ⊆ box d t := Finset.inter_subset_right
    have hstep_eq : (S₁ + subsetSums (xs : Multiset (Fin d → ℕ))) ∩ box d t =
        (S₀ + subsetSums ((x :: xs : List (Fin d → ℕ)) : Multiset (Fin d → ℕ))) ∩ box d t := by
      have h1 := bellmanAlg_aux d (x :: xs) t S₀ hS₀
      have h2 := bellmanAlg_aux d xs t S₁ hS₁
      simp only [List.foldlM_cons, evalProg_bind, evalProg_pure] at h1
      exact h2.symm.trans h1
    have hS₀_sub : S₀ ⊆
        (S₀ + subsetSums ((x :: xs : List (Fin d → ℕ)) : Multiset _)) ∩ box d t := by
      intro a ha
      refine Finset.mem_inter.2 ⟨?_, hS₀ ha⟩
      simpa using Finset.add_mem_add ha (zero_mem_subsetSums ((x :: xs : List _) : Multiset _))
    have hcard0 : S₀.card ≤
        ((S₀ + subsetSums ((x :: xs : List (Fin d → ℕ)) : Multiset _)) ∩ box d t).card :=
      Finset.card_le_card hS₀_sub
    have htail := ih S₁ hS₁
    rw [hstep_eq] at htail
    set M := ((S₀ + subsetSums ((x :: xs : List (Fin d → ℕ)) : Multiset _)) ∩ box d t).card
    have h0r : ((S₀.card + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hcard0 1
    calc
      ((S₀.card + 1 : ℕ) : ℝ) + costProg (sumsetWeightOf convCost) _
        ≤ ((M + 1 : ℕ) : ℝ) + (((M + 1) * xs.length : ℕ) : ℝ) := add_le_add h0r htail
      _ = (((M + 1) * (x :: xs).length : ℕ) : ℝ) := by
          simp only [List.length_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring

/-- Running-time bound for Bellman's algorithm (`alg:bellman`, `main.tex:256-267`):
$O(|\mathcal{S}(X, t)| \cdot n)$ elementary steps, with zero sparse-sumset queries. -/
theorem bellmanAlg_cost_le (d : ℕ)
    (convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ)
    (X : List (Fin d → ℕ)) (t : ℕ) :
    costProg (sumsetWeightOf convCost) (bellmanAlg d X t) ≤
      ((((subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card + 1) * X.length : ℕ) : ℝ) := by
  have h := bellmanAlg_cost_aux d convCost X t {0}
    (Finset.singleton_subset_iff.2 (zero_mem_box d t))
  have h0 : ({0} : Finset (Fin d → ℕ)) + subsetSums (X : Multiset (Fin d → ℕ)) =
      subsetSums (X : Multiset (Fin d → ℕ)) := zero_add _
  rw [bellmanAlg]
  simpa [subsetSumsUpTo, h0] using h

end Papers.arxiv_2410_21942
