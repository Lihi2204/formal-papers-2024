module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuqiang Liu, Guihai Yu, Lihua Feng,
   Yongjiang Wu, "Snevily's Conjecture about $\mathcal{L}$-intersecting Families on Set Systems
   and its Analogue on Vector Spaces", arXiv:2403.04139 (v1), https://arxiv.org/abs/2403.04139.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Slice
public import Mathlib.Data.Finset.Sups
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Definitions and Shared Infrastructure for `arXiv:2403.04139v1`

This module formalizes the standing definitions, characteristic-vector / dot-product conventions,
and Gaussian binomial coefficient identities used throughout Jiuqiang Liu, Guihai Yu, Lihua Feng,
and Yongjiang Wu, *"Snevily's Conjecture about $\mathcal{L}$-intersecting Families on Set Systems
and its Analogue on Vector Spaces"* (`arXiv:2403.04139v1`).

## Main declarations

- `Papers.arxiv_2403_04139.IsTWiseIntersectingOf`: $t$-wise $\mathcal{L}$-intersecting set
  families (`main.tex:169,175,235`).
- `Papers.arxiv_2403_04139.IsHellyFamily`: $H_d$-families (Helly property of order $d$,
  `main.tex:339-341`).
- `Papers.arxiv_2403_04139.maxSubsetSize`: maximum subset size $k = \max_{A \in \mathcal{A}} |A|$
  (`main.tex:224,237,371,586`).
- `Papers.arxiv_2403_04139.charVec`, `Papers.arxiv_2403_04139.dotProd`: characteristic vectors
  $\mathbf{v}_F \in \{0, 1\}^{\alpha}$ and standard inner product satisfying
  $\mathbf{v}_E \cdot \mathbf{v}_F = |E \cap F|$ (`main.tex:409-410,429-430`).
- `Papers.arxiv_2403_04139.IsCrossPairIntersectingOf`: indexed cross-$\mathcal{L}$-intersecting
  pair of set families (`main.tex:415-416,584-586`).
- `Papers.arxiv_2403_04139.qBinom_cast_eq_prod_div`,
  `Papers.arxiv_2403_04139.card_subspaces_eq_qBinom`: Gaussian binomial product identity
  `\label{1.1}` (`main.tex:244-249`) and subspace count over $\mathbb{F}_q$.
- `Papers.arxiv_2403_04139.IsSubspaceIntersectingOf`,
  `Papers.arxiv_2403_04139.IsSpernerSubspaceFamily`,
  `Papers.arxiv_2403_04139.maxSubspaceDim`,
  `Papers.arxiv_2403_04139.subspaceSnevilyThreshold`: $\mathcal{L}$-intersecting and Sperner
  subspace families, maximum subspace dimension, and logarithmic dimension threshold
  (`main.tex:269-331`).

## Source correspondence

- `main.tex` (`arXiv:2403.04139v1`), lines 98--108, 169--181,
  221--250, 299--342, 408--431: standing definitions and `\label{1.1}`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for boundary notes on downstream
statements).
-/

public section

namespace Papers.arxiv_2403_04139

open Finset

section SetSystemDefs

variable {α : Type*}

/-- Maximum member cardinality `k = max_{A ∈ 𝒜} #A` of a finite set family (`0` when `𝒜 = ∅`). -/
def maxSubsetSize (𝒜 : Finset (Finset α)) : ℕ :=
  𝒜.sup Finset.card

/-- Definitional unfolding of `maxSubsetSize`. -/
theorem maxSubsetSize_def (𝒜 : Finset (Finset α)) :
    maxSubsetSize 𝒜 = 𝒜.sup Finset.card := by rfl

@[simp]
theorem maxSubsetSize_empty : maxSubsetSize (∅ : Finset (Finset α)) = 0 := by
  simp [maxSubsetSize]

theorem card_le_maxSubsetSize {𝒜 : Finset (Finset α)} {A : Finset α} (hA : A ∈ 𝒜) :
    #A ≤ maxSubsetSize 𝒜 :=
  Finset.le_sup (f := Finset.card) hA

theorem maxSubsetSize_mono {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) :
    maxSubsetSize 𝒜 ≤ maxSubsetSize ℬ :=
  Finset.sup_mono h

theorem exists_card_eq_maxSubsetSize {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) :
    ∃ A ∈ 𝒜, #A = maxSubsetSize 𝒜 := by
  obtain ⟨A, hA, hmax⟩ := 𝒜.exists_max_image Finset.card h𝒜
  refine ⟨A, hA, le_antisymm (card_le_maxSubsetSize hA) ?_⟩
  exact Finset.sup_le fun B hB ↦ hmax B hB

/-- A finite family `𝒜` of finite subsets of `α` is *`t`-wise `L`-intersecting* if the intersection
of every subfamily `𝒮 ⊆ 𝒜` of `t` distinct subsets has cardinality in `L`. -/
def IsTWiseIntersectingOf [DecidableEq α] (t : ℕ) (L : Set ℕ) (𝒜 : Finset (Finset α)) : Prop :=
  ∀ ⦃𝒮 : Finset (Finset α)⦄, 𝒮 ⊆ 𝒜 → #𝒮 = t → ∀ h𝒮 : 𝒮.Nonempty, #(𝒮.inf' h𝒮 id) ∈ L

/-- Definitional unfolding of `IsTWiseIntersectingOf`. -/
theorem isTWiseIntersectingOf_def [DecidableEq α] (t : ℕ) (L : Set ℕ)
    (𝒜 : Finset (Finset α)) :
    IsTWiseIntersectingOf t L 𝒜 =
      (∀ ⦃𝒮 : Finset (Finset α)⦄, 𝒮 ⊆ 𝒜 → #𝒮 = t →
        ∀ h𝒮 : 𝒮.Nonempty, #(𝒮.inf' h𝒮 id) ∈ L) := by rfl

@[simp, grind =]
theorem isTWiseIntersectingOf_iff [DecidableEq α] {t : ℕ} {L : Set ℕ}
    {𝒜 : Finset (Finset α)} :
    IsTWiseIntersectingOf t L 𝒜 ↔
      ∀ ⦃𝒮 : Finset (Finset α)⦄, 𝒮 ⊆ 𝒜 → #𝒮 = t →
        ∀ h𝒮 : 𝒮.Nonempty, #(𝒮.inf' h𝒮 id) ∈ L := by rfl

theorem IsTWiseIntersectingOf.anti [DecidableEq α] {t : ℕ} {L : Set ℕ}
    {𝒜 ℬ : Finset (Finset α)} (hℬ : ℬ ⊆ 𝒜) (h𝒜 : IsTWiseIntersectingOf t L 𝒜) :
    IsTWiseIntersectingOf t L ℬ :=
  fun _ h𝒮 hcard hne ↦ h𝒜 (h𝒮.trans hℬ) hcard hne

theorem IsTWiseIntersectingOf.mono_left [DecidableEq α] {t : ℕ} {L L' : Set ℕ}
    {𝒜 : Finset (Finset α)} (hL : L ⊆ L') (h𝒜 : IsTWiseIntersectingOf t L 𝒜) :
    IsTWiseIntersectingOf t L' 𝒜 :=
  fun _ h𝒮 hcard hne ↦ hL (h𝒜 h𝒮 hcard hne)

/-- `2`-wise `L`-intersecting families coincide with pairwise `L`-intersecting families
(`Set.IsIntersectingOf`). -/
theorem isTWiseIntersectingOf_two_iff [DecidableEq α] {L : Set ℕ}
    {𝒜 : Finset (Finset α)} :
    IsTWiseIntersectingOf 2 L 𝒜 ↔ Set.IsIntersectingOf L (𝒜 : Set (Finset α)) := by
  constructor
  · intro h A hA B hB hAB
    have hcard : #({A, B} : Finset (Finset α)) = 2 := card_pair hAB
    have hsub : ({A, B} : Finset (Finset α)) ⊆ 𝒜 :=
      insert_subset_iff.mpr ⟨hA, singleton_subset_iff.mpr hB⟩
    have hne : ({A, B} : Finset (Finset α)).Nonempty := insert_nonempty A {B}
    have hinf : ({A, B} : Finset (Finset α)).inf' hne id = A ∩ B := by
      simp [inf'_insert]
    exact hinf ▸ h hsub hcard hne
  · intro h 𝒮 h𝒮 hcard hne
    rw [card_eq_two] at hcard
    rcases hcard with ⟨A, B, hAB, rfl⟩
    have hA : A ∈ 𝒜 := h𝒮 (mem_insert_self A {B})
    have hB : B ∈ 𝒜 := h𝒮 (mem_insert_of_mem (mem_singleton_self B))
    have hinf : ({A, B} : Finset (Finset α)).inf' hne id = A ∩ B := by
      simp [inf'_insert]
    exact hinf ▸ h hA hB hAB

/-- As noted in `main.tex:107-108`, a `k`-uniform (`1 ≤ k`) family `𝒜` is intersecting if and only
if it is `{1, 2, ..., k - 1}`-intersecting (provided `𝒜` does not consist solely of `∅`, which is
excluded by `1 ≤ k` when `𝒜` is `k`-uniform). -/
theorem sized_intersecting_iff_isIntersectingOf_Icc [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {𝒜 : Finset (Finset α)} (hsz : (𝒜 : Set (Finset α)).Sized k) :
    (𝒜 : Set (Finset α)).Intersecting ↔
      Set.IsIntersectingOf ((Icc 1 (k - 1) : Finset ℕ) : Set ℕ) (𝒜 : Set (Finset α)) := by
  constructor
  · intro hint A hA B hB hAB
    rw [mem_coe, mem_Icc]
    have hnonempty : (A ∩ B).Nonempty := by
      obtain ⟨x, hxA, hxB⟩ := hint.exists_mem_finset hA hB
      exact ⟨x, mem_inter.mpr ⟨hxA, hxB⟩⟩
    have hAcard : #A = k := hsz hA
    have hBcard : #B = k := hsz hB
    have hnsub : ¬ A ⊆ B := fun hsub ↦ hAB (eq_of_subset_of_card_le hsub (by omega))
    have hssub : A ∩ B ⊂ A :=
      Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hnsub (inter_eq_left.mp h)⟩
    have hlt : #(A ∩ B) < k := hAcard ▸ card_lt_card hssub
    exact ⟨card_pos.mpr hnonempty, by omega⟩
  · intro hL A hA B hB hdisj
    by_cases hAB : A = B
    · subst hAB
      have hbot : A = ∅ := disjoint_self.mp hdisj
      have hk0 : k = 0 := by simpa [hbot] using (hsz hA).symm
      omega
    · have hmem := mem_Icc.mp (mem_coe.mp (hL hA hB hAB))
      rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty] at hmem
      omega

/-- A finite family `ℱ` of finite subsets of `α` is an *`H_d`-family* (`1 ≤ d`, `main.tex:339-341`)
if every nonempty subfamily `𝒢 ⊆ ℱ` with empty intersection admits a nonempty subfamily `𝒢' ⊆ 𝒢` of
cardinality at most `d` whose intersection is also empty. -/
def IsHellyFamily [DecidableEq α] (d : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  1 ≤ d ∧ ∀ ⦃𝒢 : Finset (Finset α)⦄, 𝒢 ⊆ ℱ → ∀ h𝒢 : 𝒢.Nonempty,
    𝒢.inf' h𝒢 id = ∅ → ∃ 𝒢' ⊆ 𝒢, ∃ h𝒢' : 𝒢'.Nonempty, #𝒢' ≤ d ∧ 𝒢'.inf' h𝒢' id = ∅

/-- Definitional unfolding of `IsHellyFamily`. -/
theorem isHellyFamily_def [DecidableEq α] (d : ℕ) (ℱ : Finset (Finset α)) :
    IsHellyFamily d ℱ =
      (1 ≤ d ∧ ∀ ⦃𝒢 : Finset (Finset α)⦄, 𝒢 ⊆ ℱ → ∀ h𝒢 : 𝒢.Nonempty,
        𝒢.inf' h𝒢 id = ∅ →
        ∃ 𝒢' ⊆ 𝒢, ∃ h𝒢' : 𝒢'.Nonempty, #𝒢' ≤ d ∧ 𝒢'.inf' h𝒢' id = ∅) := by rfl

@[simp, grind =]
theorem isHellyFamily_iff [DecidableEq α] {d : ℕ} {ℱ : Finset (Finset α)} :
    IsHellyFamily d ℱ ↔
      1 ≤ d ∧ ∀ ⦃𝒢 : Finset (Finset α)⦄, 𝒢 ⊆ ℱ → ∀ h𝒢 : 𝒢.Nonempty,
        𝒢.inf' h𝒢 id = ∅ →
        ∃ 𝒢' ⊆ 𝒢, ∃ h𝒢' : 𝒢'.Nonempty, #𝒢' ≤ d ∧ 𝒢'.inf' h𝒢' id = ∅ := by rfl

/-- Over any nonempty finite ground type `α`, `IsHellyFamily d ℱ` is equivalent to the `Finset.inf`
formulation on arbitrary (possibly empty) subfamilies `𝒢 ⊆ ℱ`. -/
theorem isHellyFamily_iff_inf_eq_empty [Fintype α] [Nonempty α] [DecidableEq α]
    {d : ℕ} {ℱ : Finset (Finset α)} :
    IsHellyFamily d ℱ ↔
      1 ≤ d ∧ ∀ ⦃𝒢 : Finset (Finset α)⦄, 𝒢 ⊆ ℱ →
        𝒢.inf id = ∅ → ∃ 𝒢' ⊆ 𝒢, #𝒢' ≤ d ∧ 𝒢'.inf id = ∅ := by
  refine ⟨fun ⟨hd, hH⟩ ↦ ⟨hd, fun 𝒢 h𝒢 hinf ↦ ?_⟩, fun ⟨hd, hH⟩ ↦ ⟨hd, fun 𝒢 h𝒢 hne hinf ↦ ?_⟩⟩
  · have hne : 𝒢.Nonempty := by
      rcases 𝒢.eq_empty_or_nonempty with rfl | hne
      · simp only [inf_empty, top_eq_univ, univ_eq_empty_iff] at hinf
        exact False.elim (not_isEmpty_of_nonempty α hinf)
      · exact hne
    rw [← inf'_eq_inf hne id] at hinf
    obtain ⟨𝒢', h𝒢'sub, h𝒢'ne, hcard, hinf'⟩ := hH h𝒢 hne hinf
    exact ⟨𝒢', h𝒢'sub, hcard, (inf'_eq_inf h𝒢'ne id).symm.trans hinf'⟩
  · rw [inf'_eq_inf hne id] at hinf
    obtain ⟨𝒢', h𝒢'sub, hcard, hinf'⟩ := hH h𝒢 hinf
    have h𝒢'ne : 𝒢'.Nonempty := by
      rcases 𝒢'.eq_empty_or_nonempty with rfl | hne'
      · simp only [inf_empty, top_eq_univ, univ_eq_empty_iff] at hinf'
        exact False.elim (not_isEmpty_of_nonempty α hinf')
      · exact hne'
    exact ⟨𝒢', h𝒢'sub, h𝒢'ne, hcard, (inf'_eq_inf h𝒢'ne id).trans hinf'⟩

/-- Characteristic vector `v_F : α → ℚ` of a subset `F : Finset α` (`main.tex:410`). -/
def charVec [DecidableEq α] (F : Finset α) : α → ℚ :=
  fun j ↦ if j ∈ F then 1 else 0

/-- Definitional unfolding of `charVec`. -/
theorem charVec_def [DecidableEq α] (F : Finset α) :
    charVec F = fun j ↦ if j ∈ F then 1 else 0 := by rfl

@[simp, grind =]
theorem charVec_apply [DecidableEq α] (F : Finset α) (j : α) :
    charVec F j = if j ∈ F then 1 else 0 := by rfl

/-- Standard inner product `x · y = ∑ j, x j * y j` on `α → ℚ` (`main.tex:429`). -/
def dotProd [Fintype α] (x y : α → ℚ) : ℚ :=
  ∑ j : α, x j * y j

/-- Definitional unfolding of `dotProd`. -/
theorem dotProd_def [Fintype α] (x y : α → ℚ) :
    dotProd x y = ∑ j : α, x j * y j := by rfl

/-- The inner product of characteristic vectors equals the cardinality of the intersection:
`v_E · v_F = #(E ∩ F)` (`main.tex:430`). -/
@[simp]
theorem dotProd_charVec_eq_card_inter [Fintype α] [DecidableEq α] (E F : Finset α) :
    dotProd (charVec E) (charVec F) = (#(E ∩ F) : ℚ) := by
  rw [dotProd_def]
  have hterm : ∀ j : α, charVec E j * charVec F j = if j ∈ E ∩ F then 1 else 0 := fun j ↦ by
    simp only [charVec_apply, mem_inter]
    split_ifs <;> simp_all
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Indexed cross-`L`-intersecting condition `|A_i ∩ B_j| ∈ L` for all `i ≠ j` (`main.tex:415,584`).
-/
def IsCrossPairIntersectingOf [DecidableEq α] {m : ℕ} (L : Set ℕ)
    (A B : Fin m → Finset α) : Prop :=
  ∀ i j : Fin m, i ≠ j → #(A i ∩ B j) ∈ L

/-- Definitional unfolding of `IsCrossPairIntersectingOf`. -/
theorem isCrossPairIntersectingOf_def [DecidableEq α] {m : ℕ} (L : Set ℕ)
    (A B : Fin m → Finset α) :
    IsCrossPairIntersectingOf L A B = (∀ i j : Fin m, i ≠ j → #(A i ∩ B j) ∈ L) := by rfl

@[simp, grind =]
theorem isCrossPairIntersectingOf_iff [DecidableEq α] {m : ℕ} {L : Set ℕ}
    {A B : Fin m → Finset α} :
    IsCrossPairIntersectingOf L A B ↔ ∀ i j : Fin m, i ≠ j → #(A i ∩ B j) ∈ L := by rfl

/-- Under `IsCrossPairIntersectingOf L A B`, `A i ⊆ B i`, and `#(A i) ∉ L`, the map `A` is
automatically injective (`m = #(univ.image A)`). -/
theorem injective_of_isCrossPairIntersectingOf [DecidableEq α] {m : ℕ} {L : Set ℕ}
    {A B : Fin m → Finset α} (hcross : IsCrossPairIntersectingOf L A B)
    (hsub : ∀ i : Fin m, A i ⊆ B i) (hnotMem : ∀ i : Fin m, #(A i) ∉ L) :
    Function.Injective A := by
  intro i j hij
  by_contra hne
  have hinter : A i ∩ B j = A j := by
    rw [hij, inter_eq_left]
    exact hsub j
  exact hnotMem j (hinter ▸ hcross i j hne)

end SetSystemDefs

section VectorSpaceDefs

/-- Gaussian binomial product formula `\label{1.1}` (`main.tex:244-246`): for `2 ≤ q` and `k ≤ n`,
`((qBinom q n k : ℕ) : ℝ) = ∏ i ∈ range k, ((q : ℝ) ^ (n - i) - 1) / ((q : ℝ) ^ (k - i) - 1)`. -/
theorem qBinom_cast_eq_prod_div {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) :
    ((qBinom q n k : ℕ) : ℝ) =
      ∏ i ∈ range k, ((q : ℝ) ^ (n - i) - 1) / ((q : ℝ) ^ (k - i) - 1) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hkn
    have hmul_nat := qBinom_mul_pow_sub_one q n k
    have hmul : ((qBinom q n (k + 1) : ℕ) : ℝ) * ((q : ℝ) ^ (k + 1) - 1) =
        ((qBinom q n k : ℕ) : ℝ) * ((q : ℝ) ^ (n - k) - 1) := by
      have hcast : ((qBinom q n (k + 1) * (q ^ (k + 1) - 1) : ℕ) : ℝ) =
          ((qBinom q n k * (q ^ (n - k) - 1) : ℕ) : ℝ) := congrArg Nat.cast hmul_nat
      have hq1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have hq2 : 1 ≤ q ^ (n - k) := Nat.one_le_pow _ _ (by omega)
      push_cast [hq1, hq2] at hcast
      exact hcast
    have hden_pos : (0 : ℝ) < (q : ℝ) ^ (k + 1) - 1 := by
      have hgt : (1 : ℝ) < (q : ℝ) ^ (k + 1) :=
        one_lt_pow₀ (by exact_mod_cast (show 1 < q by omega)) (Nat.succ_ne_zero k)
      linarith
    have hstep : ((qBinom q n (k + 1) : ℕ) : ℝ) =
        ((q : ℝ) ^ (n - k) - 1) / ((q : ℝ) ^ (k + 1) - 1) * ((qBinom q n k : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
      linarith
    rw [hstep, ih hk_le]
    have hprod_num :
        ∏ i ∈ range (k + 1), ((q : ℝ) ^ (n - i) - 1) =
          ((q : ℝ) ^ (n - k) - 1) * ∏ i ∈ range k, ((q : ℝ) ^ (n - i) - 1) := by
      rw [prod_range_succ, mul_comm]
    have hprod_den :
        ∏ i ∈ range (k + 1), ((q : ℝ) ^ (k + 1 - i) - 1) =
          ((q : ℝ) ^ (k + 1) - 1) * ∏ i ∈ range k, ((q : ℝ) ^ (k - i) - 1) := by
      rw [prod_range_succ']
      simp [Nat.succ_sub_succ_eq_sub, mul_comm]
    have hden_all_ne : (∏ i ∈ range k, ((q : ℝ) ^ (k - i) - 1)) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun i hi ↦ ?_
      have hi_lt : i < k := mem_range.mp hi
      have hgt : (1 : ℝ) < (q : ℝ) ^ (k - i) :=
        one_lt_pow₀ (by exact_mod_cast (show 1 < q by omega)) (by omega)
      linarith
    rw [prod_div_distrib, prod_div_distrib, hprod_num, hprod_den]
    field_simp [hden_pos.ne', hden_all_ne]

/-- Over a finite field `F` of order `q`, the number of `k`-dimensional subspaces of an
`n`-dimensional `F`-vector space `W` equals `qBinom q n k` (`main.tex:247-249`). -/
theorem card_subspaces_eq_qBinom (F W : Type*) [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] (k : ℕ)
    [DecidablePred fun V : Submodule F W ↦ Module.finrank F V = k] :
    #(univ.filter fun V : Submodule F W ↦ Module.finrank F V = k) =
      qBinom (Fintype.card F) (Module.finrank F W) k :=
  Submodule.card_finrank_eq k

/-- A family `𝒱` of subspaces of `W` over `F` is *`L`-intersecting* if `finrank F (U ⊓ V) ∈ L` for
every pair of distinct subspaces `U ≠ V` in `𝒱` (`main.tex:269,280,304,312,322`). -/
def IsSubspaceIntersectingOf {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    (L : Set ℕ) (𝒱 : Set (Submodule F W)) : Prop :=
  ∀ ⦃U⦄, U ∈ 𝒱 → ∀ ⦃V⦄, V ∈ 𝒱 → U ≠ V → Module.finrank F (U ⊓ V : Submodule F W) ∈ L

/-- Definitional unfolding of `IsSubspaceIntersectingOf`. -/
theorem isSubspaceIntersectingOf_def {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    (L : Set ℕ) (𝒱 : Set (Submodule F W)) :
    IsSubspaceIntersectingOf L 𝒱 =
      (∀ ⦃U⦄, U ∈ 𝒱 → ∀ ⦃V⦄, V ∈ 𝒱 → U ≠ V →
        Module.finrank F (U ⊓ V : Submodule F W) ∈ L) := by rfl

@[simp, grind =]
theorem isSubspaceIntersectingOf_iff {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    {L : Set ℕ} {𝒱 : Set (Submodule F W)} :
    IsSubspaceIntersectingOf L 𝒱 ↔
      ∀ ⦃U⦄, U ∈ 𝒱 → ∀ ⦃V⦄, V ∈ 𝒱 → U ≠ V →
        Module.finrank F (U ⊓ V : Submodule F W) ∈ L := by rfl

theorem IsSubspaceIntersectingOf.anti {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    {L : Set ℕ} {𝒱₁ 𝒱₂ : Set (Submodule F W)} (hsub : 𝒱₁ ⊆ 𝒱₂)
    (h₂ : IsSubspaceIntersectingOf L 𝒱₂) :
    IsSubspaceIntersectingOf L 𝒱₁ :=
  fun _ hU _ hV hne ↦ h₂ (hsub hU) (hsub hV) hne

theorem IsSubspaceIntersectingOf.mono_left {F W : Type*} [DivisionRing F] [AddCommGroup W]
    [Module F W] {L₁ L₂ : Set ℕ} {𝒱 : Set (Submodule F W)} (hL : L₁ ⊆ L₂)
    (h : IsSubspaceIntersectingOf L₁ 𝒱) :
    IsSubspaceIntersectingOf L₂ 𝒱 :=
  fun _ hU _ hV hne ↦ hL (h hU hV hne)

/-- A family `𝒱` of subspaces of `W` is *Sperner* (an antichain under subspace inclusion) if no
subspace in `𝒱` is contained in another distinct subspace in `𝒱` (`main.tex:299`). -/
def IsSpernerSubspaceFamily {F W : Type*} [Semiring F] [AddCommMonoid W] [Module F W]
    (𝒱 : Set (Submodule F W)) : Prop :=
  IsAntichain (· ≤ ·) 𝒱

/-- Definitional unfolding of `IsSpernerSubspaceFamily`. -/
theorem isSpernerSubspaceFamily_def {F W : Type*} [Semiring F] [AddCommMonoid W] [Module F W]
    (𝒱 : Set (Submodule F W)) :
    IsSpernerSubspaceFamily 𝒱 = IsAntichain (· ≤ ·) 𝒱 := by rfl

@[simp, grind =]
theorem isSpernerSubspaceFamily_iff {F W : Type*} [Semiring F] [AddCommMonoid W] [Module F W]
    {𝒱 : Set (Submodule F W)} :
    IsSpernerSubspaceFamily 𝒱 ↔ IsAntichain (· ≤ ·) 𝒱 := by rfl

theorem IsSpernerSubspaceFamily.anti {F W : Type*} [Semiring F] [AddCommMonoid W] [Module F W]
    {𝒱₁ 𝒱₂ : Set (Submodule F W)} (hsub : 𝒱₁ ⊆ 𝒱₂) (h₂ : IsSpernerSubspaceFamily 𝒱₂) :
    IsSpernerSubspaceFamily 𝒱₁ :=
  h₂.subset hsub

/-- As observed in `main.tex:322`, every `L`-intersecting family of subspaces of a
finite-dimensional vector space whose member dimensions all avoid `L` is automatically Sperner. -/
theorem IsSubspaceIntersectingOf.isSpernerSubspaceFamily_of_finrank_notMem
    {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    {L : Set ℕ} {𝒱 : Set (Submodule F W)} (hL : IsSubspaceIntersectingOf L 𝒱)
    (hdim : ∀ V ∈ 𝒱, Module.finrank F V ∉ L) :
    IsSpernerSubspaceFamily 𝒱 := by
  intro U hU V hV hne hle
  have hinf : (U ⊓ V : Submodule F W) = U := inf_eq_left.mpr hle
  exact hdim U hU (hinf ▸ hL hU hV hne)

/-- Maximum subspace dimension `k = max_{V ∈ 𝒱} dim(V)` of a finite subspace family (`0` when
`𝒱 = ∅`, `main.tex:306,314,327`). -/
noncomputable def maxSubspaceDim {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    (𝒱 : Finset (Submodule F W)) : ℕ :=
  𝒱.sup fun V ↦ Module.finrank F V

/-- Definitional unfolding of `maxSubspaceDim`. -/
theorem maxSubspaceDim_def {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    (𝒱 : Finset (Submodule F W)) :
    maxSubspaceDim 𝒱 = 𝒱.sup fun V ↦ Module.finrank F V := by rfl

theorem finrank_le_maxSubspaceDim {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    {𝒱 : Finset (Submodule F W)} {V : Submodule F W} (hV : V ∈ 𝒱) :
    Module.finrank F V ≤ maxSubspaceDim 𝒱 :=
  Finset.le_sup (f := fun U : Submodule F W ↦ Module.finrank F U) hV

theorem maxSubspaceDim_mono {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]
    {𝒱₁ 𝒱₂ : Finset (Submodule F W)} (h : 𝒱₁ ⊆ 𝒱₂) :
    maxSubspaceDim 𝒱₁ ≤ maxSubspaceDim 𝒱₂ :=
  Finset.sup_mono h

/-- Dimension threshold `max {log_q ((q^s - 1) [k^2; l₁ + 1]_q + 1) + l₁, 2s + 1}` in
Theorems 1.15, 1.16, and Corollary 1.17 (`main.tex:305-306,313-314,326-327`). -/
noncomputable def subspaceSnevilyThreshold (q s k l₁ : ℕ) : ℝ :=
  max
    (Real.logb (q : ℝ)
      (((q : ℝ) ^ s - 1) * ((qBinom q (k ^ 2) (l₁ + 1) : ℕ) : ℝ) + 1) + (l₁ : ℝ))
    ((2 * s + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `subspaceSnevilyThreshold`. -/
theorem subspaceSnevilyThreshold_def (q s k l₁ : ℕ) :
    subspaceSnevilyThreshold q s k l₁ =
      max
        (Real.logb (q : ℝ)
          (((q : ℝ) ^ s - 1) * ((qBinom q (k ^ 2) (l₁ + 1) : ℕ) : ℝ) + 1) + (l₁ : ℝ))
        ((2 * s + 1 : ℕ) : ℝ) := by rfl

/-- Exact natural-number reformulation of `subspaceSnevilyThreshold q s k l₁ ≤ (n : ℝ)` for
`2 ≤ q`. -/
theorem subspaceSnevilyThreshold_le_iff {q s k l₁ n : ℕ} (hq : 2 ≤ q) :
    subspaceSnevilyThreshold q s k l₁ ≤ (n : ℝ) ↔
      2 * s + 1 ≤ n ∧ l₁ ≤ n ∧
        (q ^ s - 1) * qBinom q (k ^ 2) (l₁ + 1) + 1 ≤ q ^ (n - l₁) := by
  rw [subspaceSnevilyThreshold_def, max_le_iff]
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hqs_ge : (1 : ℝ) ≤ (q : ℝ) ^ s :=
    one_le_pow₀ hq_gt.le
  set qb : ℕ := qBinom q (k ^ 2) (l₁ + 1)
  have harg_ge : (1 : ℝ) ≤ ((q : ℝ) ^ s - 1) * (qb : ℝ) + 1 := by
    have hnonneg : (0 : ℝ) ≤ ((q : ℝ) ^ s - 1) * (qb : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hqs_ge) (Nat.cast_nonneg qb)
    linarith
  have harg_pos : (0 : ℝ) < ((q : ℝ) ^ s - 1) * (qb : ℝ) + 1 :=
     zero_lt_one.trans_le harg_ge
  have hlog_nonneg :
      (0 : ℝ) ≤ Real.logb (q : ℝ) (((q : ℝ) ^ s - 1) * (qb : ℝ) + 1) :=
    Real.logb_nonneg hq_gt harg_ge
  constructor
  · rintro ⟨hlog, h2s⟩
    have h2s_nat : 2 * s + 1 ≤ n := by exact_mod_cast h2s
    have hl₁_real : (l₁ : ℝ) ≤ (n : ℝ) := by linarith
    have hl₁_nat : l₁ ≤ n := by exact_mod_cast hl₁_real
    have hlog_sub :
        Real.logb (q : ℝ) (((q : ℝ) ^ s - 1) * (qb : ℝ) + 1) ≤
          ((n - l₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hl₁_nat]
      linarith
    have hrpow := (Real.logb_le_iff_le_rpow hq_gt harg_pos).mp hlog_sub
    rw [Real.rpow_natCast] at hrpow
    have hqs_nat : 1 ≤ q ^ s := Nat.one_le_pow _ _ (by omega)
    have hexp_nat : (q ^ s - 1) * qb + 1 ≤ q ^ (n - l₁) := by
      have hrpow' : (((q ^ s - 1) * qb + 1 : ℕ) : ℝ) ≤
          ((q ^ (n - l₁) : ℕ) : ℝ) := by
        push_cast [hqs_nat]
        exact hrpow
      exact_mod_cast hrpow'
    exact ⟨h2s_nat, hl₁_nat, hexp_nat⟩
  · rintro ⟨h2s_nat, hl₁_nat, hexp_nat⟩
    refine ⟨?_, by exact_mod_cast h2s_nat⟩
    have hqs_nat : 1 ≤ q ^ s := Nat.one_le_pow _ _ (by omega)
    have hrpow : ((q : ℝ) ^ s - 1) * (qb : ℝ) + 1 ≤
        (q : ℝ) ^ ((n - l₁ : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have hcast : (((q ^ s - 1) * qb + 1 : ℕ) : ℝ) ≤
          ((q ^ (n - l₁) : ℕ) : ℝ) := by exact_mod_cast hexp_nat
      push_cast [hqs_nat] at hcast
      exact hcast
    have hlog_sub := (Real.logb_le_iff_le_rpow hq_gt harg_pos).mpr hrpow
    rw [Nat.cast_sub hl₁_nat] at hlog_sub
    linarith

end VectorSpaceDefs

end Papers.arxiv_2403_04139
end
