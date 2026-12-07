module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.FunLike.Fintype
public import PaperLib.Combinatorics.Matroid.Shifted

import PaperLib.Combinatorics.Matroid.ComponentwiseOrder

/-!
# Bases, Weakly Increasing Words, and Shifted Matroid Characterizations

Formalizes the first half of Section 2.1 of Ethan Partida, *Shifted and threshold matroids*
(`arXiv:2408.07810v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
matroid basis-exchange axiomatization, weakly increasing words and componentwise order (including
the Hasse diagram of $W(2,3)$, permutation invariance, and strict-word embedding), and shifted
matroid characterizations via principal order ideals, the vicinal preorder, and mutual basis
exchange.

## Main declarations

- `Papers.arxiv_2408_07810.finite_matroid_isBase_properties`,
  `Papers.arxiv_2408_07810.existsUnique_matroid_of_isBase_exchange`,
  `Papers.arxiv_2408_07810.isBase_family_iff_exchange`
- `Papers.arxiv_2408_07810.WeaklyIncWord`, `Papers.arxiv_2408_07810.weaklyIncWord23_covBy`,
  `Papers.arxiv_2408_07810.weaklyIncWord_le_iff_exists_perm`,
  `Papers.arxiv_2408_07810.wordOfFinset`,
  `Papers.arxiv_2408_07810.galeLe_iff_wordOfFinset_le`
- `Papers.arxiv_2408_07810.lowerSchubertMatroid_fig2_bases`,
  `Papers.arxiv_2408_07810.isLowerSet_bases_iff_principal`,
  `Papers.arxiv_2408_07810.isShifted_iff_exists_isLowerSet_iso`,
  `Papers.arxiv_2408_07810.isVicinalTotal_iff_isShifted`,
  `Papers.arxiv_2408_07810.existsUnique_definingBasis_of_vicinalMono`,
  `Papers.arxiv_2408_07810.isShifted_iff_forall_isBase_swap`

## Source correspondence

- `submission.tex` (`arXiv:2408.07810v2`, Section 2.1, L162–288):
  - Definition 2.1 (L167–169): `finite_matroid_isBase_properties`,
    `existsUnique_matroid_of_isBase_exchange`, `isBase_family_iff_exchange`.
  - Definition 2.2, Lemma 2.3 (L174–220):
    `WeaklyIncWord`, `weaklyIncWord23_univ`, `card_weaklyIncWord23`, `weaklyIncWord23_covBy_iff`,
    `weaklyIncWord23_covBy`, `weaklyIncWord_swap_adj_le`, `weaklyIncWord_le_iff_exists_perm`,
    `wordOfFinset`, `galeLe_iff_wordOfFinset_le`.
  - Definition 2.4,
    Lemma 2.8 (L221–288): `lowerSchubertMatroid_fig2_bases`,
    `isLowerSet_bases_iff_principal`, `isShifted_iff_exists_isLowerSet_iso`,
    `isVicinalTotal_iff_isShifted`, `existsUnique_definingBasis_of_vicinalMono`,
    `isShifted_iff_forall_isBase_swap`.
-/

public section

namespace Papers.arxiv_2408_07810

/-! ### Section 1: Matroid Bases and the Basis-Exchange Axiom -/

/-- Every finite matroid `M` has a nonempty collection of `M.rank`-element bases in `M.E`
satisfying basis exchange. -/
theorem finite_matroid_isBase_properties {α : Type*} (M : Matroid α) [hfin : M.Finite] :
    (∃ B, M.IsBase B) ∧ (∀ B, M.IsBase B → B ⊆ M.E ∧ B.ncard = M.rank) ∧
      ∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ →
        ∀ b₁ ∈ B₁ \ B₂, ∃ b₂ ∈ B₂ \ B₁, M.IsBase (insert b₂ (B₁ \ {b₁})) :=
  ⟨M.exists_isBase, fun B hB ↦ ⟨hB.subset_ground, ENat.natCast_inj.mp <| by
    rw [(hfin.ground_finite.subset hB.subset_ground).cast_ncard_eq, hB.encard_eq_eRank,
      M.cast_rank_eq]⟩,
    fun _ _ hB₁ hB₂ _ hb₁ ↦ hB₁.exchange hB₂ hb₁⟩

/-- Any nonempty collection `ℬ` of `k`-element subsets of a finite set `E` satisfying basis
exchange is the base family of a unique rank-`k` matroid on `E`. -/
theorem existsUnique_matroid_of_isBase_exchange {α : Type*} {E : Set α} (hE : E.Finite) (k : ℕ)
    (ℬ : Set (Set α)) (hne : ℬ.Nonempty) (hsub : ∀ B ∈ ℬ, B ⊆ E ∧ B.ncard = k)
    (hexch : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∀ b₁ ∈ B₁ \ B₂, ∃ b₂ ∈ B₂ \ B₁, insert b₂ (B₁ \ {b₁}) ∈ ℬ) :
    ∃! M : Matroid α, M.E = E ∧ (∀ B, M.IsBase B ↔ B ∈ ℬ) ∧ M.rank = k := by
  let M₀ := Matroid.ofIsBaseOfFinite hE (· ∈ ℬ) hne
    (fun B₁ B₂ h₁ h₂ b₁ hb₁ ↦ hexch B₁ h₁ B₂ h₂ b₁ hb₁) (fun B hB ↦ (hsub B hB).1)
  obtain ⟨B₀, hB₀⟩ := hne
  exact ⟨M₀, ⟨rfl, fun _ ↦ Iff.rfl, (show M₀.IsBase B₀ from hB₀).ncard_eq_rank.symm.trans
    (hsub B₀ hB₀).2⟩, fun _ ⟨hE', hB', _⟩ ↦ Matroid.ext_isBase hE' fun B _ ↦ hB' B⟩

/-- Basis-exchange equivalence for rank-`k` matroids on a finite ground set `E`. -/
theorem isBase_family_iff_exchange {α : Type*} {E : Set α} (hE : E.Finite) (k : ℕ)
    (ℬ : Set (Set α)) :
    (∃ M : Matroid α, M.E = E ∧ (∀ B, M.IsBase B ↔ B ∈ ℬ) ∧ M.rank = k) ↔
      ℬ.Nonempty ∧ (∀ B ∈ ℬ, B ⊆ E ∧ B.ncard = k) ∧
        ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∀ b₁ ∈ B₁ \ B₂, ∃ b₂ ∈ B₂ \ B₁, insert b₂ (B₁ \ {b₁}) ∈ ℬ := by
  refine ⟨fun ⟨M, hME, hB, hrk⟩ ↦ ?_, fun ⟨hne, hsub, hexch⟩ ↦
    let ⟨M, hM, _⟩ := existsUnique_matroid_of_isBase_exchange hE k ℬ hne hsub hexch; ⟨M, hM⟩⟩
  subst hME hrk; have _ : M.Finite := ⟨hE⟩
  obtain ⟨⟨B₀, hB₀⟩, hsub, hexch⟩ := finite_matroid_isBase_properties M
  exact ⟨⟨B₀, (hB B₀).mp hB₀⟩, fun B hm ↦ hsub B ((hB B).mpr hm), fun B₁ h₁ B₂ h₂ b₁ hb₁ ↦
    let ⟨b₂, hb₂, hins⟩ := hexch B₁ B₂ ((hB B₁).mpr h₁) ((hB B₂).mpr h₂) b₁ hb₁
    ⟨b₂, hb₂, (hB _).mp hins⟩⟩

/-! ### Section 2: Weakly Increasing Words, Hasse Diagram, and Permutation Invariance -/

/-- A **weakly increasing word** of length `k` over `Fin n` with componentwise partial order. -/
abbrev WeaklyIncWord (k n : ℕ) : Type := Fin k →o Fin n

/-- Componentwise characterization of the order on `WeaklyIncWord`. -/
theorem weaklyIncWord_le_iff {k n : ℕ} (S T : WeaklyIncWord k n) :
    S ≤ T ↔ ∀ i : Fin k, S i ≤ T i := Iff.rfl

/-- Extensionality for `WeaklyIncWord`. -/
theorem weaklyIncWord_ext {k n : ℕ} {S T : WeaklyIncWord k n} (h : ∀ i : Fin k, S i = T i) :
    S = T := DFunLike.ext S T h

/-- Computable finite enumeration of `WeaklyIncWord k n`. -/
scoped instance instFintypeWeaklyIncWord (k n : ℕ) : Fintype (WeaklyIncWord k n) :=
  Fintype.ofEquiv {f : Fin k → Fin n // ∀ a b : Fin k, a ≤ b → f a ≤ f b}
    ⟨fun f ↦ ⟨f.1, fun _ _ hab ↦ f.2 _ _ hab⟩, fun w ↦ ⟨⇑w, fun _ _ hab ↦ w.monotone hab⟩,
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ weaklyIncWord_ext fun _ ↦ rfl⟩

private theorem ext_weaklyIncWord2 {n : ℕ} (u v : WeaklyIncWord 2 n) :
    u = v ↔ (u 0).val = (v 0).val ∧ (u 1).val = (v 1).val := by
  rw [DFunLike.ext_iff, Fin.forall_fin_two, Fin.ext_iff, Fin.ext_iff]

/-- Construct a length-`2` weakly increasing word `(a, b)` over `Fin n` from `a ≤ b`. -/
def mkWeaklyIncWord2 {n : ℕ} (a b : Fin n) (hab : a ≤ b) : WeaklyIncWord 2 n where
  toFun i := if i.val = 0 then a else b
  monotone' i j hij := by fin_cases i <;> fin_cases j <;> simp_all

/-- Unfolded function value of `mkWeaklyIncWord2`. -/
theorem mkWeaklyIncWord2_def {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    ⇑(mkWeaklyIncWord2 a b hab) = fun i : Fin 2 ↦ if i.val = 0 then a else b := by rfl

/-- Evaluation of `mkWeaklyIncWord2` at index `0`. -/
@[simp] theorem mkWeaklyIncWord2_zero {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    mkWeaklyIncWord2 a b hab 0 = a := by rfl

/-- Evaluation of `mkWeaklyIncWord2` at index `1`. -/
@[simp] theorem mkWeaklyIncWord2_one {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    mkWeaklyIncWord2 a b hab 1 = b := by rfl

/-- The word `11` (0-indexed `(0, 0)`) in `WeaklyIncWord 2 3`. -/
def word11 : WeaklyIncWord 2 3 := mkWeaklyIncWord2 0 0 (by decide)
/-- The word `12` (0-indexed `(0, 1)`) in `WeaklyIncWord 2 3`. -/
def word12 : WeaklyIncWord 2 3 := mkWeaklyIncWord2 0 1 (by decide)
/-- The word `13` (0-indexed `(0, 2)`) in `WeaklyIncWord 2 3`. -/
def word13 : WeaklyIncWord 2 3 := mkWeaklyIncWord2 0 2 (by decide)
/-- The word `22` (0-indexed `(1, 1)`) in `WeaklyIncWord 2 3`. -/
def word22 : WeaklyIncWord 2 3 := mkWeaklyIncWord2 1 1 (by decide)
/-- The word `23` (0-indexed `(1, 2)`) in `WeaklyIncWord 2 3`. -/
def word23 : WeaklyIncWord 2 3 := mkWeaklyIncWord2 1 2 (by decide)
/-- The word `33` (0-indexed `(2, 2)`) in `WeaklyIncWord 2 3`. -/
def word33 : WeaklyIncWord 2 3 := mkWeaklyIncWord2 2 2 (by decide)
/-- Definition of `word11`. -/
theorem word11_def : word11 = mkWeaklyIncWord2 0 0 (by decide) := by rfl
/-- Definition of `word12`. -/
theorem word12_def : word12 = mkWeaklyIncWord2 0 1 (by decide) := by rfl
/-- Definition of `word13`. -/
theorem word13_def : word13 = mkWeaklyIncWord2 0 2 (by decide) := by rfl
/-- Definition of `word22`. -/
theorem word22_def : word22 = mkWeaklyIncWord2 1 1 (by decide) := by rfl
/-- Definition of `word23`. -/
theorem word23_def : word23 = mkWeaklyIncWord2 1 2 (by decide) := by rfl
/-- Definition of `word33`. -/
theorem word33_def : word33 = mkWeaklyIncWord2 2 2 (by decide) := by rfl
/-- Entry `0` of `word11`. -/
@[simp] theorem word11_zero : word11 0 = 0 := by rfl
/-- Entry `1` of `word11`. -/
@[simp] theorem word11_one : word11 1 = 0 := by rfl
/-- Entry `0` of `word12`. -/
@[simp] theorem word12_zero : word12 0 = 0 := by rfl
/-- Entry `1` of `word12`. -/
@[simp] theorem word12_one : word12 1 = 1 := by rfl
/-- Entry `0` of `word13`. -/
@[simp] theorem word13_zero : word13 0 = 0 := by rfl
/-- Entry `1` of `word13`. -/
@[simp] theorem word13_one : word13 1 = 2 := by rfl
/-- Entry `0` of `word22`. -/
@[simp] theorem word22_zero : word22 0 = 1 := by rfl
/-- Entry `1` of `word22`. -/
@[simp] theorem word22_one : word22 1 = 1 := by rfl
/-- Entry `0` of `word23`. -/
@[simp] theorem word23_zero : word23 0 = 1 := by rfl
/-- Entry `1` of `word23`. -/
@[simp] theorem word23_one : word23 1 = 2 := by rfl
/-- Entry `0` of `word33`. -/
@[simp] theorem word33_zero : word33 0 = 2 := by rfl
/-- Entry `1` of `word33`. -/
@[simp] theorem word33_one : word33 1 = 2 := by rfl

/-- Explicit enumeration of all elements of `WeaklyIncWord 2 3`. -/
theorem weaklyIncWord23_univ :
    (Finset.univ : Finset (WeaklyIncWord 2 3)) =
      {word11, word12, word13, word22, word23, word33} := by
  ext w; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
    ext_weaklyIncWord2, word11_zero, word11_one, word12_zero, word12_one, word13_zero, word13_one,
    word22_zero, word22_one, word23_zero, word23_one, word33_zero, word33_one, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  have := (w 0).isLt; have := (w 1).isLt
  have : (w 0).val ≤ (w 1).val := Fin.le_def.mp (w.monotone (by decide)); omega

/-- Exact cardinality of `WeaklyIncWord 2 3` (Figure 1). -/
theorem card_weaklyIncWord23 : Fintype.card (WeaklyIncWord 2 3) = 6 := by
  rw [← Finset.card_univ, weaklyIncWord23_univ]
  repeat' rw [Finset.card_insert_of_notMem (by simp [ext_weaklyIncWord2])]
  rw [Finset.card_singleton]

/-- Complete classification of covering relations in `WeaklyIncWord 2 3` (Figure 1). -/
theorem weaklyIncWord23_covBy_iff (u v : WeaklyIncWord 2 3) :
    u ⋖ v ↔ (u = word11 ∧ v = word12) ∨ (u = word12 ∧ v = word13) ∨
      (u = word12 ∧ v = word22) ∨ (u = word13 ∧ v = word23) ∨
      (u = word22 ∧ v = word23) ∨ (u = word23 ∧ v = word33) := by
  have hmem : ∀ w : WeaklyIncWord 2 3,
      w ∈ ({word11, word12, word13, word22, word23, word33} : Finset (WeaklyIncWord 2 3)) :=
    fun w ↦ weaklyIncWord23_univ ▸ Finset.mem_univ w
  rw [covBy_iff_lt_and_eq_or_eq, show (∀ c : WeaklyIncWord 2 3, u ≤ c → c ≤ v → c = u ∨ c = v) ↔
      ∀ c ∈ ({word11, word12, word13, word22, word23, word33} : Finset (WeaklyIncWord 2 3)),
        u ≤ c → c ≤ v → c = u ∨ c = v from ⟨fun h c _ ↦ h c, fun h c ↦ h c (hmem c)⟩]
  have hu := hmem u; have hv := hmem v
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hu hv ⊢
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [lt_iff_le_and_ne, ext_weaklyIncWord2, weaklyIncWord_le_iff]

/-- All six covering edges of the Hasse diagram of `WeaklyIncWord 2 3` (Figure 1). -/
theorem weaklyIncWord23_covBy :
    word11 ⋖ word12 ∧ word12 ⋖ word13 ∧ word12 ⋖ word22 ∧
      word13 ⋖ word23 ∧ word22 ⋖ word23 ∧ word23 ⋖ word33 := by
  simp [weaklyIncWord23_covBy_iff, ext_weaklyIncWord2]

/-- Adjacent-transposition descent-elimination step for weakly increasing words. -/
theorem weaklyIncWord_swap_adj_le {k n : ℕ} {S T : WeaklyIncWord k n} {π : Equiv.Perm (Fin k)}
    (hπ : ∀ i : Fin k, S i ≤ T (π i)) {i₀ : ℕ} (hi₀ : i₀ + 1 < k)
    (hdesc : π ⟨i₀ + 1, hi₀⟩ < π ⟨i₀, Nat.lt_of_succ_lt hi₀⟩) (i : Fin k) :
    S i ≤ T ((π * Equiv.swap (⟨i₀, Nat.lt_of_succ_lt hi₀⟩ : Fin k) ⟨i₀ + 1, hi₀⟩) i) := by
  let a : Fin k := ⟨i₀, Nat.lt_of_succ_lt hi₀⟩; let b : Fin k := ⟨i₀ + 1, hi₀⟩
  change S i ≤ T (π (Equiv.swap a b i))
  rcases eq_or_ne i a with rfl | hia
  · rw [Equiv.swap_apply_left]; exact (S.monotone (Fin.le_def.mpr (Nat.le_succ i₀))).trans (hπ b)
  · rcases eq_or_ne i b with rfl | hib
    · rw [Equiv.swap_apply_right]; exact (hπ b).trans (T.monotone hdesc.le)
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; exact hπ i

/-- Permutation invariance of the componentwise order on `WeaklyIncWord k n`. -/
theorem weaklyIncWord_le_iff_exists_perm {k n : ℕ} (S T : WeaklyIncWord k n) :
    S ≤ T ↔ ∃ π : Equiv.Perm (Fin k), ∀ i : Fin k, S i ≤ T (π i) :=
  Monotone.forall_le_iff_exists_perm_le S.monotone T.monotone

/-- Strict-word representation of a `k`-element subset `S : Finset (Fin n)`. -/
def wordOfFinset {k n : ℕ} (S : Finset (Fin n)) (hS : S.card = k) : WeaklyIncWord k n :=
  (S.orderEmbOfFin hS).toOrderHom

/-- Unfolded definition of `wordOfFinset`. -/
theorem wordOfFinset_def {k n : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    wordOfFinset S hS = (S.orderEmbOfFin hS).toOrderHom := by rfl

/-- Pointwise evaluation of `wordOfFinset`. -/
@[simp] theorem wordOfFinset_apply {k n : ℕ} (S : Finset (Fin n)) (hS : S.card = k) (i : Fin k) :
    wordOfFinset S hS i = S.orderEmbOfFin hS i := by rfl

/-- `wordOfFinset S hS` is strictly increasing. -/
theorem strictMono_wordOfFinset {k n : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    StrictMono (wordOfFinset S hS) := (S.orderEmbOfFin hS).strictMono

/-- Injectivity of `wordOfFinset`. -/
theorem wordOfFinset_injective {k n : ℕ} {S T : Finset (Fin n)} (hS : S.card = k)
    (hT : T.card = k) (h : wordOfFinset S hS = wordOfFinset T hT) : S = T := by
  rw [← Finset.image_orderEmbOfFin_univ S hS, ← Finset.image_orderEmbOfFin_univ T hT]
  exact Finset.image_congr fun i _ ↦ DFunLike.congr_fun h i

/-- A weakly increasing word arises from a `k`-element subset iff it is strictly increasing. -/
theorem exists_wordOfFinset_iff_strictMono {k n : ℕ} (w : WeaklyIncWord k n) :
    (∃ (S : Finset (Fin n)) (hS : S.card = k), wordOfFinset S hS = w) ↔ StrictMono w := by
  refine ⟨by rintro ⟨S, hS, rfl⟩; exact strictMono_wordOfFinset S hS, fun hsm ↦ ?_⟩
  have hS : (Finset.univ.image w).card = k := by
    rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_univ, Fintype.card_fin]
  exact ⟨Finset.univ.image w, hS, weaklyIncWord_ext fun i ↦ congrFun (Finset.orderEmbOfFin_unique
    hS (fun j ↦ Finset.mem_image_of_mem w (Finset.mem_univ j)) hsm).symm i⟩

/-- Equivalence between `Finset.GaleLe` and componentwise order on `wordOfFinset`. -/
theorem galeLe_iff_wordOfFinset_le {k n : ℕ} {S T : Finset (Fin n)} (hS : S.card = k)
    (hT : T.card = k) : S.GaleLe T ↔ wordOfFinset S hS ≤ wordOfFinset T hT :=
  Finset.galeLe_iff_orderEmbOfFin hS hT

/-! ### Section 3: Shifted Matroids, Vicinal Preorder, and Basis-Exchange Characterization -/

/-- Exact base and non-base family of `Matroid.lowerSchubertMatroid {1, 3}` on `Fin 4`
(Figure 2). -/
theorem lowerSchubertMatroid_fig2_bases :
    {B : Finset (Fin 4) |
        (Matroid.lowerSchubertMatroid ({1, 3} : Finset (Fin 4))).IsBase (B : Set (Fin 4))} =
      ({{1, 3}, {0, 3}, {1, 2}, {0, 2}, {0, 1}} : Set (Finset (Fin 4))) ∧
    {B : Finset (Fin 4) | B.card = 2 ∧
        ¬ (Matroid.lowerSchubertMatroid ({1, 3} : Finset (Fin 4))).IsBase (B : Set (Fin 4))} =
      ({{2, 3}} : Set (Finset (Fin 4))) := by
  refine ⟨by ext B; simp only [Set.mem_ofPred_eq, Matroid.lowerSchubertMatroid_isBase_coe_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]; revert B; decide,
    by ext B; simp only [Set.mem_ofPred_eq, Matroid.lowerSchubertMatroid_isBase_coe_iff,
      Set.mem_singleton_iff]; revert B; decide⟩

/-- Klivans' theorem for Gale order ideals on `Finset (Fin n)`: an order ideal in `GaleLe`
forms the base family of a matroid iff it is principal. -/
theorem isLowerSet_bases_iff_principal {n k : ℕ} (ℐ : Set (Finset (Fin n)))
    (hcard : ∀ B ∈ ℐ, B.card = k)
    (hlow : ∀ ⦃B C : Finset (Fin n)⦄, B ∈ ℐ → C.GaleLe B → C ∈ ℐ) :
    (∃ N : Matroid (Fin n), N.E = Set.univ ∧
        ∀ B : Finset (Fin n), N.IsBase (B : Set (Fin n)) ↔ B ∈ ℐ) ↔
      ∃! T : Finset (Fin n), T.card = k ∧ ∀ B : Finset (Fin n), B ∈ ℐ ↔ B.GaleLe T := by
  refine ⟨fun ⟨N, hNE, hNB⟩ ↦ ?_, fun ⟨T, ⟨_, hT⟩, _⟩ ↦
    ⟨Matroid.lowerSchubertMatroid T, Matroid.lowerSchubertMatroid_ground T,
      fun B ↦ (Matroid.lowerSchubertMatroid_isBase_coe_iff T B).trans (hT B).symm⟩⟩
  obtain ⟨T, hNT, _⟩ := Matroid.existsUnique_lowerSchubertMatroid_of_isLowerSet N hNE
    fun B C hB hCB ↦ (hNB C).mpr (hlow ((hNB B).mp hB) hCB)
  have hTmem : T ∈ ℐ := (hNB T).mp (hNT ▸ Matroid.lowerSchubertMatroid_isBase_self T)
  refine ⟨T, ⟨hcard T hTmem,
      fun B ↦ by rw [← hNB B, hNT, Matroid.lowerSchubertMatroid_isBase_coe_iff]⟩,
    fun T' ⟨_, hT'⟩ ↦ Finset.GaleLe.antisymm ?_ ((hT' T).mp hTmem)⟩
  rw [← Matroid.lowerSchubertMatroid_isBase_coe_iff, ← hNT, hNB]
  exact (hT' T').mpr (Finset.GaleLe.refl T')

/-- Order-ideal definition of `Matroid.IsShifted` (equivalent to principal `lowerSchubertMatroid`
isomorphism). -/
theorem isShifted_iff_exists_isLowerSet_iso {α : Type*} (M : Matroid α) :
    M.IsShifted ↔ ∃ (n : ℕ) (N : Matroid (Fin n)), N.E = Set.univ ∧
      (∀ B C : Finset (Fin n), N.IsBase (B : Set (Fin n)) → C.GaleLe B →
        N.IsBase (C : Set (Fin n))) ∧ M.IsIso N := by
  rw [Matroid.isShifted_iff]
  refine ⟨fun ⟨n, T, hiso⟩ ↦ ⟨n, Matroid.lowerSchubertMatroid T,
    Matroid.lowerSchubertMatroid_ground T, fun B C hB hCB ↦ ?_, hiso⟩, fun ⟨n, N, hNE, hlow, hiso⟩ ↦
    let ⟨T, hNT, _⟩ := Matroid.existsUnique_lowerSchubertMatroid_of_isLowerSet N hNE hlow
    ⟨n, T, hNT ▸ hiso⟩⟩
  rw [Matroid.lowerSchubertMatroid_isBase_coe_iff] at hB ⊢; exact hCB.trans hB

/-- Klivans' vicinal characterization of finite shifted matroids. -/
theorem isVicinalTotal_iff_isShifted {α : Type*} (M : Matroid α) [M.Finite] :
    M.IsVicinalTotal ↔ M.IsShifted := Matroid.isShifted_iff_isVicinalTotal.symm

/-- Unique defining basis induced by any `VicinalLe`-monotone numbering `φ : M.E ≃ Fin n`. -/
theorem existsUnique_definingBasis_of_vicinalMono {α : Type*} {M : Matroid α} {n : ℕ}
    (φ : M.E ≃ Fin n) (hφ : ∀ x y : M.E, φ x ≤ φ y → M.VicinalLe x.1 y.1) :
    ∃! T : Finset (Fin n), ∃ e : M.Iso (Matroid.lowerSchubertMatroid T),
      ∀ x : M.E, (e.toEquiv x : Fin n) = φ x :=
  Matroid.existsUnique_lowerSchubertMatroid_of_vicinalMono φ hφ

/-- Intrinsic basis-exchange characterization of finite shifted matroids. -/
theorem isShifted_iff_forall_isBase_swap {α : Type*} (M : Matroid α) [M.Finite] :
    M.IsShifted ↔ ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ →
      ∀ b₁ ∈ B₁ \ B₂, ∀ b₂ ∈ B₂ \ B₁,
        M.IsBase (insert b₂ (B₁ \ {b₁})) ∨ M.IsBase (insert b₁ (B₂ \ {b₂})) :=
  Matroid.isShifted_iff_basis_exchange

end Papers.arxiv_2408_07810
