module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chassidy Bozeman, Christine Cheng, Pamela
   E. Harris, Stephen Lasinis, Shanise Walker, "The Pinnacle Sets of a Graph", arXiv:2406.19562,
   https://arxiv.org/abs/2406.19562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19562.Basic
public import Papers.arxiv_2406_19562.Families
public import Papers.arxiv_2406_19562.Transformations
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Pinnacle Posets and Minimum Pinnacle Sets
Formalization of Sections 5.1 and 5.2 of Bozeman, Cheng, Harris, Lasinis, and Walker,
*The Pinnacle Sets of a Graph* (`arXiv:2406.19562`), under standard Lean axioms:
1. **The pinnacle poset $\mathcal{P}(G, k)$**: `PinnaclePoset G k`, greatest element
   `topElement` (`top1`), join semilattice `instSemilatticeSup` (`bigthm4`), and distributive
   lattice `cor4_distribLattice` whenever a minimum element exists (`cor4`).
2. **Cycles and paths**: `bottomCyclePinnacleSet` (`C_n`) and `bottomPathPinnacleSet` (`P_n`) as
   unique bottom elements, yielding `DistribLattice` instances.
3. **Two-bottom counterexample**: `fig9Graph` has distinct minimal size-`3` pinnacle sets
   `{2, 5, 6}` and `{3, 4, 6}`, hence no minimum element or greatest lower bound.
4. **BFS trees and ordered tree partitions**: `otp3`, `bfsTree`, `bottomthm1` (`k` connected
   components), `bottomthm2` (connected non-complete graphs, `k = 2`), and `fig11Graph` (`{3, 8}`).
## Main declarations
- `Papers.arxiv_2406_19562.PinnaclePoset`, `Papers.arxiv_2406_19562.top1`,
  `Papers.arxiv_2406_19562.bigthm4`, `Papers.arxiv_2406_19562.cor4_distribLattice`
- `Papers.arxiv_2406_19562.bottomCyclePinnacleSet`,
  `Papers.arxiv_2406_19562.isLeast_bottomCyclePinnacleSet`,
  `Papers.arxiv_2406_19562.bottomPathPinnacleSet`,
  `Papers.arxiv_2406_19562.isLeast_bottomPathPinnacleSet`
- `Papers.arxiv_2406_19562.fig9Graph`, `Papers.arxiv_2406_19562.fig9_isMin_2_5_6`,
  `Papers.arxiv_2406_19562.fig9_isMin_3_4_6`, `Papers.arxiv_2406_19562.fig9_not_exists_bot`,
  `Papers.arxiv_2406_19562.fig9_not_exists_glb`
- `Papers.arxiv_2406_19562.otp3`, `Papers.arxiv_2406_19562.bfsTree`,
  `Papers.arxiv_2406_19562.exists_sorted_connectedComponents`,
  `Papers.arxiv_2406_19562.bottomthm1`, `Papers.arxiv_2406_19562.bottomthm1_corollary`
- `Papers.arxiv_2406_19562.closedNhd`, `Papers.arxiv_2406_19562.alpha`,
  `Papers.arxiv_2406_19562.bottomthm2`, `Papers.arxiv_2406_19562.fig11Graph`,
  `Papers.arxiv_2406_19562.isLeast_fig11_3_8`
## Source correspondence
Corresponds to `mainarxiv.tex` (`arXiv:2406.19562v1`), Sections
5.1–5.2 (`lines 1536–2005`).
## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2406_19562

/-! ### 1. The Pinnacle Poset and Lattice Structure -/

section PinnaclePosetCore

/-- An element of the pinnacle poset of size-`k` pinnacle sets of `G`. -/
@[ext]
structure PinnaclePoset {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) where
  /-- The underlying finite set of pinnacle labels. -/
  val : Finset ℕ
  /-- Membership of `val` in the family of size-`k` pinnacle sets of `G`. -/
  mem_pinnacleSetsOfCard : val ∈ pinnacleSetsOfCard G k

namespace PinnaclePoset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
theorem val_injective : Function.Injective (val : PinnaclePoset G k → Finset ℕ) :=
  fun _ _ h ↦ PinnaclePoset.ext h
instance instDecidableEq : DecidableEq (PinnaclePoset G k) := fun P Q ↦
  decidable_of_iff (P.val = Q.val) PinnaclePoset.ext_iff.symm
instance instFinite : Finite (PinnaclePoset G k) :=
  Finite.of_injective (fun P : PinnaclePoset G k ↦
    (⟨P.val, P.mem_pinnacleSetsOfCard⟩ : pinnacleSetsOfCard G k))
    (fun _ _ h ↦ PinnaclePoset.ext (congrArg Subtype.val h))

/-- Construct a `PinnaclePoset G k` element from a pinnacle set of size `k`. -/
def ofIsPinnacleSet {S : Finset ℕ} (hS : IsPinnacleSet G S) (hcard : S.card = k) :
    PinnaclePoset G k := ⟨S, mem_pinnacleSetsOfCard_iff.mpr ⟨hS, hcard⟩⟩
@[simp] theorem ofIsPinnacleSet_val {S : Finset ℕ} (hS : IsPinnacleSet G S) (hcard : S.card = k) :
    (ofIsPinnacleSet hS hcard).val = S := rfl
theorem card_eq (P : PinnaclePoset G k) : P.val.card = k :=
  (mem_pinnacleSetsOfCard_iff.mp P.mem_pinnacleSetsOfCard).2
theorem isPinnacleSet (P : PinnaclePoset G k) : IsPinnacleSet G P.val :=
  (mem_pinnacleSetsOfCard_iff.mp P.mem_pinnacleSetsOfCard).1
theorem subset_Icc (P : PinnaclePoset G k) : P.val ⊆ Finset.Icc 1 (Fintype.card V) :=
  isPinnacleSet_subset_Icc P.isPinnacleSet

/-- The `i`-th smallest element of `P.val`. -/
noncomputable def nth (P : PinnaclePoset G k) (i : Fin k) : ℕ := P.val.orderEmbOfFin P.card_eq i
theorem nth_def (P : PinnaclePoset G k) (i : Fin k) :
    P.nth i = P.val.orderEmbOfFin P.card_eq i := rfl
theorem nth_strictMono (P : PinnaclePoset G k) : StrictMono P.nth :=
  (P.val.orderEmbOfFin P.card_eq).strictMono
theorem nth_injective (P : PinnaclePoset G k) : Function.Injective P.nth :=
  P.nth_strictMono.injective
theorem nth_mem (P : PinnaclePoset G k) (i : Fin k) : P.nth i ∈ P.val :=
  Finset.orderEmbOfFin_mem P.val P.card_eq i
theorem nth_mem_Icc (P : PinnaclePoset G k) (i : Fin k) :
    P.nth i ∈ Finset.Icc 1 (Fintype.card V) := P.subset_Icc (P.nth_mem i)
theorem mem_val_iff_exists_nth (P : PinnaclePoset G k) {x : ℕ} :
    x ∈ P.val ↔ ∃ i : Fin k, P.nth i = x :=
  ⟨fun hx ↦ (Finset.mem_image.mp
    ((Finset.image_orderEmbOfFin_univ P.val P.card_eq).symm ▸ hx)).imp fun _ ⟨_, hi⟩ ↦ hi,
   fun ⟨i, hi⟩ ↦ hi ▸ P.nth_mem i⟩
theorem image_nth_univ (P : PinnaclePoset G k) : Finset.univ.image P.nth = P.val :=
  Finset.image_orderEmbOfFin_univ P.val P.card_eq
theorem nth_eq_of_strictMono {P : PinnaclePoset G k} {f : Fin k → ℕ}
    (hval : P.val = Finset.univ.image f) (hf : StrictMono f) : P.nth = f :=
  (Finset.orderEmbOfFin_unique P.card_eq
    (fun i ↦ hval ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)) hf).symm
theorem ext_nth {P Q : PinnaclePoset G k} (h : ∀ i : Fin k, P.nth i = Q.nth i) : P = Q := by
  apply PinnaclePoset.ext; rw [← P.image_nth_univ, ← Q.image_nth_univ]; congr 1; exact funext h
theorem nth_le_top (P : PinnaclePoset G k) (i : Fin k) : P.nth i ≤ Fintype.card V - k + i.1 + 1 :=
  le_topPinnacleSet_nth P.mem_pinnacleSetsOfCard P.card_eq i
theorem k_le_card_of_inhabited (P : PinnaclePoset G k) : k ≤ Fintype.card V :=
  P.card_eq ▸ (Finset.card_le_card P.subset_Icc).trans_eq (by rw [Nat.card_Icc]; omega)
theorem nth_last_eq_card (P : PinnaclePoset G k) (hk : 1 ≤ k) :
    P.nth ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = Fintype.card V := by
  have hk_le := P.k_le_card_of_inhabited
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases P.mem_val_iff_exists_nth.mp (card_mem_of_isPinnacleSet P.isPinnacleSet) with ⟨j, hj⟩
  have hle := (Finset.mem_Icc.mp (P.nth_mem_Icc ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)).2
  have hge : Fintype.card V ≤ P.nth ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
    hj ▸ P.nth_strictMono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
  omega
noncomputable instance instPartialOrder (G : SimpleGraph V) (k : ℕ) :
    PartialOrder (PinnaclePoset G k) where
  le P Q := ∀ i : Fin k, P.nth i ≤ Q.nth i
  le_refl _ _ := le_rfl; le_trans _ _ _ hpq hqr i := le_trans (hpq i) (hqr i)
  le_antisymm _ _ hpq hqp := ext_nth fun i ↦ le_antisymm (hpq i) (hqp i)
theorem le_iff {P Q : PinnaclePoset G k} : P ≤ Q ↔ ∀ i : Fin k, P.nth i ≤ Q.nth i := Iff.rfl
theorem lt_iff {P Q : PinnaclePoset G k} :
    P < Q ↔ (∀ i : Fin k, P.nth i ≤ Q.nth i) ∧ ∃ i : Fin k, P.nth i < Q.nth i := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, ?_⟩, fun ⟨hle, i, hlt⟩ ↦ ⟨hle, fun h ↦ lt_irrefl _ (h ▸ hlt)⟩⟩
  by_contra hnot; push Not at hnot; exact hne (ext_nth fun i ↦ le_antisymm (hle i) (hnot i))

end PinnaclePoset

/-- The top size-`k` pinnacle set `topPinnacleSet (Fintype.card V) k` in `PinnaclePoset G k`. -/
noncomputable def topElement {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hne : (pinnacleSetsOfCard G k).Nonempty) : PinnaclePoset G k :=
  let h := mem_pinnacleSetsOfCard_iff.mp hne.choose_spec
  PinnaclePoset.ofIsPinnacleSet (isPinnacleSet_topPinnacleSet_of_bigthm2 h.1 h.2)
    (card_topPinnacleSet <| h.2 ▸ (Finset.card_le_card (isPinnacleSet_subset_Icc h.1)).trans_eq
      (by rw [Nat.card_Icc]; omega))
theorem topElement_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hne : (pinnacleSetsOfCard G k).Nonempty) :
    (topElement G k hne).val = topPinnacleSet (Fintype.card V) k := rfl
@[simp] theorem topElement_val {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hne : (pinnacleSetsOfCard G k).Nonempty) :
    (topElement G k hne).val = topPinnacleSet (Fintype.card V) k := rfl
@[simp] theorem topElement_nth {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hne : (pinnacleSetsOfCard G k).Nonempty) (i : Fin k) :
    (topElement G k hne).nth i = Fintype.card V - k + i.1 + 1 :=
  topPinnacleSet_orderEmbOfFin (topElement G k hne).k_le_card_of_inhabited i

/-- Whenever `pinnacleSetsOfCard G k` is nonempty, `topElement G k hne` is the greatest element of
`PinnaclePoset G k`. -/
theorem top1 {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hne : (pinnacleSetsOfCard G k).Nonempty) :
    IsGreatest (Set.univ : Set (PinnaclePoset G k)) (topElement G k hne) :=
  ⟨Set.mem_univ _, fun P _ i ↦ by rw [topElement_nth]; exact P.nth_le_top i⟩

/-- `OrderTop` structure on `PinnaclePoset G k` induced by `topElement G k hne`. -/
@[instance_reducible]
noncomputable def orderTopOfNonempty {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hne : (pinnacleSetsOfCard G k).Nonempty) : OrderTop (PinnaclePoset G k) where
  top := topElement G k hne; le_top P := (top1 G k hne).2 (Set.mem_univ P)

/-- Coordinatewise maximum join on `PinnaclePoset G k`. -/
noncomputable def supPinnacle {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P Q : PinnaclePoset G k) : PinnaclePoset G k :=
  let f : Fin k → ℕ := fun i ↦ max (P.nth i) (Q.nth i); let S := Finset.univ.image f
  have hf : StrictMono f := fun _ _ h ↦ max_lt_max (P.nth_strictMono h) (Q.nth_strictMono h)
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hsub : S ⊆ Finset.Icc 1 (Fintype.card V) := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases le_total (P.nth i) (Q.nth i) with h | h <;>
      [simpa [f, max_eq_right h] using Q.nth_mem_Icc i;
       simpa [f, max_eq_left h] using P.nth_mem_Icc i]
  have heS : S.orderEmbOfFin hcard = f := (Finset.orderEmbOfFin_unique hcard
    (fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ i)) hf).symm
  PinnaclePoset.ofIsPinnacleSet
    (bigthm2 P.isPinnacleSet hsub P.card_eq hcard fun i ↦ by rw [heS]; exact le_max_left _ _)
    hcard
theorem supPinnacle_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P Q : PinnaclePoset G k) :
    (supPinnacle P Q).val = Finset.univ.image (fun i : Fin k ↦ max (P.nth i) (Q.nth i)) := rfl
private lemma supPinnacle_nth {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P Q : PinnaclePoset G k) :
    (supPinnacle P Q).nth = fun i : Fin k ↦ max (P.nth i) (Q.nth i) :=
  PinnaclePoset.nth_eq_of_strictMono (supPinnacle_def P Q)
    fun _ _ h ↦ max_lt_max (P.nth_strictMono h) (Q.nth_strictMono h)
noncomputable instance instSemilatticeSup {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    SemilatticeSup (PinnaclePoset G k) where
  sup := supPinnacle
  le_sup_left P Q i := by rw [supPinnacle_nth]; exact le_max_left _ _
  le_sup_right P Q i := by rw [supPinnacle_nth]; exact le_max_right _ _
  sup_le P Q R hPR hQR i := by rw [supPinnacle_nth]; exact max_le (hPR i) (hQR i)
@[simp] theorem sup_nth {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P Q : PinnaclePoset G k) (i : Fin k) : (P ⊔ Q).nth i = max (P.nth i) (Q.nth i) :=
  congrFun (supPinnacle_nth P Q) i
theorem sup_val {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} (P Q : PinnaclePoset G k) :
    (P ⊔ Q).val = Finset.univ.image (fun i : Fin k ↦ max (P.nth i) (Q.nth i)) := rfl

/-- `PinnaclePoset G k` is a join semilattice whose join takes coordinatewise maxima. -/
theorem bigthm4 {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (P Q : PinnaclePoset G k) :
    (∀ i : Fin k, (P ⊔ Q).nth i = max (P.nth i) (Q.nth i)) ∧
      (P ⊔ Q).val = Finset.univ.image (fun i : Fin k ↦ max (P.nth i) (Q.nth i)) :=
  ⟨fun i ↦ sup_nth P Q i, sup_val P Q⟩

end PinnaclePosetCore

/-! ### 2. Bottom Pinnacle Sets of Cycles and Paths, and Distributive Lattices (`cor4`) -/

section BottomCyclesPathsAndCor4
private lemma bottomChainFun_strictMono {b n k : ℕ} (hbn : 2 * k + b ≤ n + 1) :
    StrictMono (fun i : Fin k ↦ if i.1 + 1 < k then 2 * (i.1 + 1) + b else n) := fun a b' hab ↦ by
  have := a.isLt; have := b'.isLt; have : a.1 < b'.1 := hab; dsimp only; split_ifs <;> omega
private lemma bottomChainSet_props {b n k : ℕ} (hbn : 2 * k + b ≤ n + 1) (hn : 1 ≤ n) :
    let S := Finset.univ.image fun i : Fin k ↦ if i.1 + 1 < k then 2 * (i.1 + 1) + b else n
    ∃ hcard : S.card = k, S ⊆ Finset.Icc 1 n ∧
      S.orderEmbOfFin hcard = fun i : Fin k ↦ if i.1 + 1 < k then 2 * (i.1 + 1) + b else n := by
  intro S; let f : Fin k → ℕ := fun i ↦ if i.1 + 1 < k then 2 * (i.1 + 1) + b else n
  have hf := bottomChainFun_strictMono hbn
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, fun x hx ↦ ?_, (Finset.orderEmbOfFin_unique hcard
    (fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ i)) hf).symm⟩
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
private lemma bottomChain_le_of_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {b n k : ℕ}
    (hk1 : 1 ≤ k) (hbn : 2 * k + b ≤ n + 1) {B P : PinnaclePoset G k}
    (hB : B.val = Finset.univ.image fun i : Fin k ↦ if i.1 + 1 < k then 2 * (i.1 + 1) + b else n)
    (h1 : ∀ i : Fin k, i.1 + 1 < k → 2 * (i.1 + 1) + b ≤ P.nth i)
    (h2 : P.nth ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ = n) : B ≤ P := fun i ↦ by
  rw [PinnaclePoset.nth_eq_of_strictMono hB (bottomChainFun_strictMono hbn)]
  have hi_lt := i.isLt; dsimp only; split_ifs with hi
  · exact h1 i hi
  · rw [show i = ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ from Fin.ext (by dsimp; omega)]
    exact le_of_eq h2.symm

/-- The minimum size-`k` pinnacle set `{3, 5, ..., 2k - 1, n}` of `C_n` (`{n}` if `k = 1`). -/
def bottomCyclePinnacleSet (n k : ℕ) : Finset ℕ :=
  Finset.univ.image fun i : Fin k ↦ if i.1 + 1 < k then 2 * (i.1 + 1) + 1 else n
theorem bottomCyclePinnacleSet_def (n k : ℕ) :
    bottomCyclePinnacleSet n k =
      Finset.univ.image fun i : Fin k ↦ if i.1 + 1 < k then 2 * (i.1 + 1) + 1 else n := rfl
theorem bottomCyclePinnacleSet_one (n : ℕ) : bottomCyclePinnacleSet n 1 = {n} := by
  ext x; simp only [bottomCyclePinnacleSet_def, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  exact ⟨fun ⟨i, h⟩ ↦ by fin_cases i; simpa using h.symm, fun h ↦ ⟨0, by simp [h]⟩⟩
theorem bottomCyclePinnacleSet_mem_pinnacleSetsOfCard {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : 2 * k ≤ n) :
    bottomCyclePinnacleSet n k ∈ pinnacleSetsOfCard (SimpleGraph.cycleGraph n) k := by
  obtain ⟨hcard, hsub, he⟩ := bottomChainSet_props (b := 1) (n := n) (k := k) (by omega) (by omega)
  refine mem_pinnacleSetsOfCard_iff.mpr ⟨?_, hcard⟩
  rw [bottomCyclePinnacleSet_def,
    isPinnacleSet_cycleGraph_iff hn hk1 (by omega : k ≤ n / 2) hsub hcard, he]
  exact ⟨fun i hi ↦ by dsimp only; split_ifs; rfl, by dsimp only; split_ifs <;> [omega; rfl]⟩

/-- The minimum element of `PinnaclePoset (SimpleGraph.cycleGraph n) k`. -/
noncomputable def bottomCyclePoset {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    PinnaclePoset (SimpleGraph.cycleGraph n) k :=
  ⟨bottomCyclePinnacleSet n k, bottomCyclePinnacleSet_mem_pinnacleSetsOfCard hn hk1 hkn⟩
@[simp] theorem bottomCyclePoset_val {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (bottomCyclePoset hn hk1 hkn).val = bottomCyclePinnacleSet n k := rfl
theorem isLeast_bottomCyclePinnacleSet_general {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : 2 * k ≤ n) :
    IsLeast (Set.univ : Set (PinnaclePoset (SimpleGraph.cycleGraph n) k))
      (bottomCyclePoset hn hk1 hkn) := by
  refine ⟨Set.mem_univ _, fun P _ ↦ ?_⟩
  have hsub := P.subset_Icc; rw [Fintype.card_fin] at hsub
  have hiff := (isPinnacleSet_cycleGraph_iff hn hk1 (by omega : k ≤ n / 2)
    hsub P.card_eq).mp P.isPinnacleSet
  exact bottomChain_le_of_iff (b := 1) hk1 (by omega) (bottomCyclePinnacleSet_def n k) hiff.1 hiff.2

/-- For `3 ≤ n`, `2 ≤ k`, `2 * k ≤ n`, `{3, 5, ..., 2k - 1, n}` is the minimum element of
`PinnaclePoset (SimpleGraph.cycleGraph n) k`. -/
theorem isLeast_bottomCyclePinnacleSet {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    IsLeast (Set.univ : Set (PinnaclePoset (SimpleGraph.cycleGraph n) k))
      (bottomCyclePoset hn (by omega) hkn) :=
  isLeast_bottomCyclePinnacleSet_general hn (by omega) hkn

/-- For `3 ≤ n`, `{n}` is the minimum element of `PinnaclePoset (SimpleGraph.cycleGraph n) 1`. -/
theorem isLeast_singleton_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsLeast (Set.univ : Set (PinnaclePoset (SimpleGraph.cycleGraph n) 1))
      (bottomCyclePoset hn le_rfl (by omega)) :=
  isLeast_bottomCyclePinnacleSet_general hn le_rfl (by omega)

/-- The minimum size-`k` pinnacle set `{2, 4, ..., 2k - 2, n}` of `P_n` (`{n}` if `k = 1`). -/
def bottomPathPinnacleSet (n k : ℕ) : Finset ℕ :=
  Finset.univ.image fun i : Fin k ↦ if i.1 + 1 < k then 2 * (i.1 + 1) else n
theorem bottomPathPinnacleSet_def (n k : ℕ) :
    bottomPathPinnacleSet n k =
      Finset.univ.image fun i : Fin k ↦ if i.1 + 1 < k then 2 * (i.1 + 1) else n := rfl
theorem bottomPathPinnacleSet_one (n : ℕ) : bottomPathPinnacleSet n 1 = {n} := by
  ext x; simp only [bottomPathPinnacleSet_def, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  exact ⟨fun ⟨i, h⟩ ↦ by fin_cases i; simpa using h.symm, fun h ↦ ⟨0, by simp [h]⟩⟩
theorem bottomPathPinnacleSet_mem_pinnacleSetsOfCard {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : 2 * k ≤ n + 1) :
    bottomPathPinnacleSet n k ∈ pinnacleSetsOfCard (SimpleGraph.pathGraph n) k := by
  obtain ⟨hcard, hsub, he⟩ := bottomChainSet_props (b := 0) (n := n) (k := k) (by omega) (by omega)
  simp only [Nat.add_zero] at hcard hsub he
  refine mem_pinnacleSetsOfCard_iff.mpr ⟨?_, hcard⟩
  rw [bottomPathPinnacleSet_def,
    isPinnacleSet_pathGraph_iff hn hk1 (by omega : k ≤ (n + 1) / 2) hsub hcard, he]
  exact ⟨fun i hi ↦ by dsimp only; split_ifs; rfl, by dsimp only; split_ifs <;> [omega; rfl]⟩

/-- The minimum element of `PinnaclePoset (SimpleGraph.pathGraph n) k`. -/
noncomputable def bottomPathPoset {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n + 1) :
    PinnaclePoset (SimpleGraph.pathGraph n) k :=
  ⟨bottomPathPinnacleSet n k, bottomPathPinnacleSet_mem_pinnacleSetsOfCard hn hk1 hkn⟩
@[simp] theorem bottomPathPoset_val {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n + 1) :
    (bottomPathPoset hn hk1 hkn).val = bottomPathPinnacleSet n k := rfl
theorem isLeast_bottomPathPinnacleSet_general {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : 2 * k ≤ n + 1) :
    IsLeast (Set.univ : Set (PinnaclePoset (SimpleGraph.pathGraph n) k))
      (bottomPathPoset hn hk1 hkn) := by
  refine ⟨Set.mem_univ _, fun P _ ↦ ?_⟩
  have hsub := P.subset_Icc; rw [Fintype.card_fin] at hsub
  have hiff := (isPinnacleSet_pathGraph_iff hn hk1 (by omega : k ≤ (n + 1) / 2)
    hsub P.card_eq).mp P.isPinnacleSet
  exact bottomChain_le_of_iff (b := 0) hk1 (by omega) (by simp [bottomPathPinnacleSet_def])
    (fun i hi ↦ by simpa [PinnaclePoset.nth_def] using hiff.1 i hi) hiff.2

/-- For `2 ≤ n`, `2 ≤ k`, `2 * k ≤ n + 1`, `{2, 4, ..., 2k - 2, n}` is the minimum element of
`PinnaclePoset (SimpleGraph.pathGraph n) k`. -/
theorem isLeast_bottomPathPinnacleSet {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : 2 * k ≤ n + 1) :
    IsLeast (Set.univ : Set (PinnaclePoset (SimpleGraph.pathGraph n) k))
      (bottomPathPoset hn (by omega) hkn) :=
  isLeast_bottomPathPinnacleSet_general hn (by omega) hkn

/-- For `2 ≤ n`, `{n}` is the minimum element of `PinnaclePoset (SimpleGraph.pathGraph n) 1`. -/
theorem isLeast_singleton_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    IsLeast (Set.univ : Set (PinnaclePoset (SimpleGraph.pathGraph n) 1))
      (bottomPathPoset hn le_rfl (by omega)) :=
  isLeast_bottomPathPinnacleSet_general hn le_rfl (by omega)

/-- Coordinatewise minimum meet on `PinnaclePoset G k` when `PinnaclePoset G k` has a bottom
element. -/
noncomputable def infOfBot {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hbot : ∃ B : PinnaclePoset G k, ∀ P, B ≤ P)
    (P Q : PinnaclePoset G k) : PinnaclePoset G k :=
  let B := Classical.choose hbot; let hB := Classical.choose_spec hbot
  let f : Fin k → ℕ := fun i ↦ min (P.nth i) (Q.nth i); let S := Finset.univ.image f
  have hf : StrictMono f := fun _ _ h ↦ min_lt_min (P.nth_strictMono h) (Q.nth_strictMono h)
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hsub : S ⊆ Finset.Icc 1 (Fintype.card V) := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases le_total (P.nth i) (Q.nth i) with h | h <;>
      [simpa [f, min_eq_left h] using P.nth_mem_Icc i;
       simpa [f, min_eq_right h] using Q.nth_mem_Icc i]
  have heS : S.orderEmbOfFin hcard = f := (Finset.orderEmbOfFin_unique hcard
    (fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ i)) hf).symm
  PinnaclePoset.ofIsPinnacleSet (bigthm2 B.isPinnacleSet hsub B.card_eq hcard
    fun i ↦ by rw [heS]; exact le_min (hB P i) (hB Q i)) hcard
theorem infOfBot_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hbot : ∃ B : PinnaclePoset G k, ∀ P, B ≤ P) (P Q : PinnaclePoset G k) :
    (infOfBot hbot P Q).val = Finset.univ.image (fun i : Fin k ↦ min (P.nth i) (Q.nth i)) := rfl
@[simp] theorem infOfBot_nth {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hbot : ∃ B : PinnaclePoset G k, ∀ P, B ≤ P) (P Q : PinnaclePoset G k) (i : Fin k) :
    (infOfBot hbot P Q).nth i = min (P.nth i) (Q.nth i) :=
  congrFun (PinnaclePoset.nth_eq_of_strictMono (infOfBot_def hbot P Q)
    (fun _ _ h ↦ min_lt_min (P.nth_strictMono h) (Q.nth_strictMono h))) i

/-- Whenever `PinnaclePoset G k` has a minimum element, it forms a distributive lattice with
coordinatewise minimum meet and coordinatewise maximum join. -/
@[instance_reducible]
noncomputable def cor4_distribLattice {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hbot : ∃ B : PinnaclePoset G k, ∀ P, B ≤ P) : DistribLattice (PinnaclePoset G k) :=
  { instSemilatticeSup G k with
    inf := infOfBot hbot
    inf_le_left := fun P Q i ↦ by rw [infOfBot_nth]; exact min_le_left _ _
    inf_le_right := fun P Q i ↦ by rw [infOfBot_nth]; exact min_le_right _ _
    le_inf := fun P Q R hPQ hPR i ↦ by rw [infOfBot_nth]; exact le_min (hPQ i) (hPR i)
    le_sup_inf := fun P Q R i ↦ by
      change (infOfBot hbot (P ⊔ Q) (P ⊔ R)).nth i ≤ (P ⊔ infOfBot hbot Q R).nth i
      rw [infOfBot_nth, sup_nth, sup_nth, sup_nth, infOfBot_nth]; omega }
theorem cor4_inf_nth {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hbot : ∃ B : PinnaclePoset G k, ∀ P, B ≤ P) (P Q : PinnaclePoset G k) (i : Fin k) :
    (@Min.min _ (cor4_distribLattice G k hbot).toMin P Q).nth i = min (P.nth i) (Q.nth i) :=
  infOfBot_nth hbot P Q i
theorem cor4_inf_val {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hbot : ∃ B : PinnaclePoset G k, ∀ P, B ≤ P) (P Q : PinnaclePoset G k) :
    (@Min.min _ (cor4_distribLattice G k hbot).toMin P Q).val =
      Finset.univ.image (fun i : Fin k ↦ min (P.nth i) (Q.nth i)) := rfl

/-- Distributive lattice structure on `PinnaclePoset (SimpleGraph.cycleGraph n) k`. -/
@[instance_reducible]
noncomputable def cycleGraphDistribLattice {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n / 2) : DistribLattice (PinnaclePoset (SimpleGraph.cycleGraph n) k) :=
  cor4_distribLattice (SimpleGraph.cycleGraph n) k ⟨bottomCyclePoset hn hk1 (by omega),
    fun P ↦ (isLeast_bottomCyclePinnacleSet_general hn hk1 (by omega)).2 (Set.mem_univ P)⟩

/-- Distributive lattice structure on `PinnaclePoset (SimpleGraph.pathGraph n) k`. -/
@[instance_reducible]
noncomputable def pathGraphDistribLattice {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ (n + 1) / 2) : DistribLattice (PinnaclePoset (SimpleGraph.pathGraph n) k) :=
  cor4_distribLattice (SimpleGraph.pathGraph n) k ⟨bottomPathPoset hn hk1 (by omega),
    fun P ↦ (isLeast_bottomPathPinnacleSet_general hn hk1 (by omega)).2 (Set.mem_univ P)⟩

end BottomCyclesPathsAndCor4

/-! ### 3. Two-Bottom Counterexample (6-Vertex Graph) -/

section Fig9Example

/-- The 6-vertex graph with edges `{s(0,1), s(1,2), s(2,3), s(2,4), s(2,5), s(3,5), s(4,5)}`,
whose size-`3` pinnacle poset has two distinct minimal elements `{2, 5, 6}` and `{3, 4, 6}`. -/
def fig9Graph : SimpleGraph (Fin 6) where
  Adj a b :=
    let f : Fin 6 → Fin 6 → Bool := fun x y ↦
      (x == 0 && y == 1) || (x == 1 && y == 2) || (x == 2 && y == 3) ||
      (x == 2 && y == 4) || (x == 2 && y == 5) || (x == 3 && y == 5) || (x == 4 && y == 5)
    (f a b || f b a) = true
  symm := ⟨fun _ _ h ↦ (Bool.or_comm _ _).trans h⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩
instance instDecidableRelFig9GraphAdj : DecidableRel fig9Graph.Adj :=
  fun _ _ ↦ by dsimp [fig9Graph]; infer_instance

/-- Labeling of `fig9Graph` realizing `{2, 5, 6}`: vertices `0..5` receive `2, 1, 3, 6, 5, 4`. -/
def lamFig9_256 : VertexLabeling (Fin 6) :=
  let f : Fin 6 → Fin 6 | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 5 | 4 => 4 | 5 => 3
  ({ toFun := f, invFun := f, left_inv := by decide, right_inv := by decide } :
      Fin 6 ≃ Fin 6).trans (Fin.castOrderIso (by decide : 6 = Fintype.card (Fin 6))).toEquiv
/-- Labeling of `fig9Graph` realizing `{3, 4, 6}`: vertices `0..5` receive `5, 6, 1, 3, 4, 2`. -/
def lamFig9_346 : VertexLabeling (Fin 6) :=
  let f : Fin 6 → Fin 6 | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 2 | 4 => 3 | 5 => 1
  let g : Fin 6 → Fin 6 | 0 => 2 | 1 => 5 | 2 => 3 | 3 => 4 | 4 => 0 | 5 => 1
  ({ toFun := f, invFun := g, left_inv := by decide, right_inv := by decide } :
      Fin 6 ≃ Fin 6).trans (Fin.castOrderIso (by decide : 6 = Fintype.card (Fin 6))).toEquiv
/-- Labeling of `fig9Graph` realizing `{3, 5, 6}`: vertices `0..5` receive `3, 1, 2, 6, 5, 4`. -/
def lamFig9_356 : VertexLabeling (Fin 6) :=
  let f : Fin 6 → Fin 6 | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 4 | 5 => 3
  let g : Fin 6 → Fin 6 | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 5 | 4 => 4 | 5 => 3
  ({ toFun := f, invFun := g, left_inv := by decide, right_inv := by decide } :
      Fin 6 ≃ Fin 6).trans (Fin.castOrderIso (by decide : 6 = Fintype.card (Fin 6))).toEquiv
/-- Labeling of `fig9Graph` realizing `{4, 5, 6}`: vertices `0..5` receive `1, 6, 2, 4, 5, 3`. -/
def lamFig9_456 : VertexLabeling (Fin 6) :=
  let f : Fin 6 → Fin 6 | 0 => 0 | 1 => 5 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 2
  let g : Fin 6 → Fin 6 | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 3 | 4 => 4 | 5 => 1
  ({ toFun := f, invFun := g, left_inv := by decide, right_inv := by decide } :
      Fin 6 ≃ Fin 6).trans (Fin.castOrderIso (by decide : 6 = Fintype.card (Fin 6))).toEquiv
theorem pinnacleSet_lamFig9_256 : pinnacleSet fig9Graph lamFig9_256 = {2, 5, 6} := by
  rw [pinnacleSet_def, preimagePinnacleSet_eq_filter]; decide
theorem pinnacleSet_lamFig9_346 : pinnacleSet fig9Graph lamFig9_346 = {3, 4, 6} := by
  rw [pinnacleSet_def, preimagePinnacleSet_eq_filter]; decide
theorem pinnacleSet_lamFig9_356 : pinnacleSet fig9Graph lamFig9_356 = {3, 5, 6} := by
  rw [pinnacleSet_def, preimagePinnacleSet_eq_filter]; decide
theorem pinnacleSet_lamFig9_456 : pinnacleSet fig9Graph lamFig9_456 = {4, 5, 6} := by
  rw [pinnacleSet_def, preimagePinnacleSet_eq_filter]; decide

/-- The element `{2, 5, 6}` of `PinnaclePoset fig9Graph 3`. -/
noncomputable def fig9_256 : PinnaclePoset fig9Graph 3 :=
  PinnaclePoset.ofIsPinnacleSet ⟨lamFig9_256, pinnacleSet_lamFig9_256⟩ (by decide)
/-- The element `{3, 4, 6}` of `PinnaclePoset fig9Graph 3`. -/
noncomputable def fig9_346 : PinnaclePoset fig9Graph 3 :=
  PinnaclePoset.ofIsPinnacleSet ⟨lamFig9_346, pinnacleSet_lamFig9_346⟩ (by decide)
/-- The element `{3, 5, 6}` of `PinnaclePoset fig9Graph 3`. -/
noncomputable def fig9_356 : PinnaclePoset fig9Graph 3 :=
  PinnaclePoset.ofIsPinnacleSet ⟨lamFig9_356, pinnacleSet_lamFig9_356⟩ (by decide)
/-- The element `{4, 5, 6}` of `PinnaclePoset fig9Graph 3`. -/
noncomputable def fig9_456 : PinnaclePoset fig9Graph 3 :=
  PinnaclePoset.ofIsPinnacleSet ⟨lamFig9_456, pinnacleSet_lamFig9_456⟩ (by decide)
theorem fig9_256_val : fig9_256.val = {2, 5, 6} := rfl
theorem fig9_346_val : fig9_346.val = {3, 4, 6} := rfl
private lemma nth_triple_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {P : PinnaclePoset G 3}
    {a b c : ℕ} (hab : a < b) (hbc : b < c) (hval : P.val = {a, b, c}) :
    P.nth = fun i : Fin 3 ↦ if i = 0 then a else if i = 1 then b else c := by
  refine PinnaclePoset.nth_eq_of_strictMono ?_ (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all; omega)
  rw [hval]; ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by
    rintro (rfl | rfl | rfl) <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨2, by simp⟩],
    fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
private lemma fig9_one_not_mem (Q : PinnaclePoset fig9Graph 3) : 1 ∉ Q.val := by
  intro hmem; rcases Q.isPinnacleSet with ⟨lam, hlam⟩
  rcases mem_pinnacleSet_iff.mp (hlam ▸ hmem) with ⟨v, _, hv_pin⟩
  have hex : ∃ w : Fin 6, fig9Graph.Adj v w := by fin_cases v <;> decide
  rcases hex with ⟨w, hadj⟩; have := hv_pin.lt_of_adj hadj; have := labelVal_pos lam w; omega
private lemma fig9_eq_256_of_two_mem (Q : PinnaclePoset fig9Graph 3) (h2 : 2 ∈ Q.val) :
    Q = fig9_256 := by
  rcases Q.isPinnacleSet with ⟨lam, hlam⟩
  rcases mem_pinnacleSet_iff.mp (hlam ▸ h2) with ⟨v, hv_val, hv_pin⟩
  have hdeg1 : ∀ w : Fin 6, fig9Graph.Adj v w → labelVal lam w = 1 := fun w hadj ↦ by
    have := hv_pin.lt_of_adj hadj; have := labelVal_pos lam w; omega
  have hv0 : v = 0 := by
    by_contra hne
    have htwo : ∃ a b : Fin 6, a ≠ b ∧ fig9Graph.Adj v a ∧ fig9Graph.Adj v b := by
      fin_cases v <;> first | exact absurd rfl hne | decide
    rcases htwo with ⟨a, b, hab, hva, hvb⟩
    exact hab (labelVal_injective lam ((hdeg1 a hva).trans (hdeg1 b hvb).symm))
  subst hv0; have h1_val : labelVal lam 1 = 1 := hdeg1 1 (by decide)
  have hge3 : ∀ x : Fin 6, x ≠ 0 → x ≠ 1 → 3 ≤ labelVal lam x := fun x hx0 hx1 ↦ by
    have := labelVal_pos lam x
    have hn1 : labelVal lam x ≠ 1 := fun h ↦ hx1 (labelVal_injective lam (h.trans h1_val.symm))
    have hn2 : labelVal lam x ≠ 2 := fun h ↦ hx0 (labelVal_injective lam (h.trans hv_val.symm))
    omega
  let I := preimagePinnacleSet fig9Graph lam
  have hI_card : I.card = 3 := by rw [← pinnacleSet_card_eq_preimage_card, hlam, Q.card_eq]
  have hnot_adj : ∀ a ∈ I, ∀ b, fig9Graph.Adj a b → b ∉ I := fun a ha b hadj hb ↦
    isIndepSet_preimagePinnacleSet fig9Graph lam ha hb hadj.ne hadj
  have h1_not : (1 : Fin 6) ∉ I := fun hp ↦ by
    have := (mem_preimagePinnacleSet_iff.mp hp).lt_of_adj (by decide : fig9Graph.Adj 1 0); omega
  have h2_not : (2 : Fin 6) ∉ I := fun h2m ↦ absurd (Finset.card_le_card (show I ⊆ {0, 2} from
    fun x hx ↦ by
      fin_cases x <;> first | exact absurd hx h1_not |
        exact absurd hx (hnot_adj 2 h2m _ (by decide)) | decide)) (by rw [hI_card]; decide)
  have h5_not : (5 : Fin 6) ∉ I := fun h5m ↦ absurd (Finset.card_le_card (show I ⊆ {0, 5} from
    fun x hx ↦ by
      fin_cases x <;> first | exact absurd hx h1_not | exact absurd hx h2_not |
        exact absurd hx (hnot_adj 5 h5m _ (by decide)) | decide)) (by rw [hI_card]; decide)
  have hI_eq : I = {0, 3, 4} := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    fin_cases x <;> first | exact absurd hx h1_not | exact absurd hx h2_not |
      exact absurd hx h5_not | decide) (by rw [hI_card]; decide)
  have h3_pin := mem_preimagePinnacleSet_iff.mp (show (3 : Fin 6) ∈ I by rw [hI_eq]; decide)
  have h4_pin := mem_preimagePinnacleSet_iff.mp (show (4 : Fin 6) ∈ I by rw [hI_eq]; decide)
  have hlt23 := h3_pin.lt_of_adj (by decide : fig9Graph.Adj 3 2)
  have hlt24 := h4_pin.lt_of_adj (by decide : fig9Graph.Adj 4 2)
  have hlt53 := h3_pin.lt_of_adj (by decide : fig9Graph.Adj 3 5)
  have hlt54 := h4_pin.lt_of_adj (by decide : fig9Graph.Adj 4 5)
  have h2_ge := hge3 2 (by decide) (by decide); have h5_ge := hge3 5 (by decide) (by decide)
  have h3_le : labelVal lam 3 ≤ 6 := by simpa using labelVal_le lam 3
  have h4_le : labelVal lam 4 ≤ 6 := by simpa using labelVal_le lam 4
  have h25_ne : labelVal lam 2 ≠ labelVal lam 5 :=
    fun h ↦ absurd (labelVal_injective lam h) (by decide)
  have h34_ne : labelVal lam 3 ≠ labelVal lam 4 :=
    fun h ↦ absurd (labelVal_injective lam h) (by decide)
  have hpinn_eq : pinnacleSet fig9Graph lam = {2, 5, 6} := by
    rw [pinnacleSet_def]; change I.image (labelVal lam) = {2, 5, 6}; rw [hI_eq]
    ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨by rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> omega, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, hv_val⟩
    · rcases show labelVal lam 3 = 5 ∨ labelVal lam 4 = 5 by omega with h | h <;>
        [exact ⟨3, Or.inr (Or.inl rfl), h⟩; exact ⟨4, Or.inr (Or.inr rfl), h⟩]
    · rcases show labelVal lam 3 = 6 ∨ labelVal lam 4 = 6 by omega with h | h <;>
        [exact ⟨3, Or.inr (Or.inl rfl), h⟩; exact ⟨4, Or.inr (Or.inr rfl), h⟩]
  exact PinnaclePoset.ext (hlam.symm.trans hpinn_eq)

/-- `{2, 5, 6}` is a minimal element of `PinnaclePoset fig9Graph 3`. -/
theorem fig9_isMin_2_5_6 : IsMin fig9_256 := fun Q hQ ↦ by
  have h0_le : Q.nth 0 ≤ 2 := by
    simpa [nth_triple_eq (by decide : 2 < 5) (by decide : 5 < 6) fig9_256_val] using hQ 0
  have h0_ge1 := (Finset.mem_Icc.mp (Q.nth_mem_Icc 0)).1
  have h0_ne1 : Q.nth 0 ≠ 1 := fun h ↦ fig9_one_not_mem Q (h ▸ Q.nth_mem 0)
  rw [fig9_eq_256_of_two_mem Q ((show Q.nth 0 = 2 by omega) ▸ Q.nth_mem 0)]

/-- `{3, 4, 6}` is a minimal element of `PinnaclePoset fig9Graph 3`. -/
theorem fig9_isMin_3_4_6 : IsMin fig9_346 := fun Q hQ ↦ by
  have h346 := nth_triple_eq (by decide : 3 < 4) (by decide : 4 < 6) fig9_346_val
  have h256 := nth_triple_eq (by decide : 2 < 5) (by decide : 5 < 6) fig9_256_val
  have h0_le : Q.nth 0 ≤ 3 := by simpa [h346] using hQ 0
  have h1_le : Q.nth 1 ≤ 4 := by simpa [h346] using hQ 1
  have h0_ge1 := (Finset.mem_Icc.mp (Q.nth_mem_Icc 0)).1
  have h0_ne1 : Q.nth 0 ≠ 1 := fun h ↦ fig9_one_not_mem Q (h ▸ Q.nth_mem 0)
  have h0_ne2 : Q.nth 0 ≠ 2 := fun h2 ↦ by
    have hq1 : Q.nth 1 = 5 := by rw [fig9_eq_256_of_two_mem Q (h2 ▸ Q.nth_mem 0), h256]; rfl
    omega
  have h0_eq : Q.nth 0 = 3 := by omega
  have h01 := Q.nth_strictMono (by decide : (0 : Fin 3) < 1); have h1_eq : Q.nth 1 = 4 := by omega
  have h2_eq : Q.nth 2 = 6 := by simpa [Fintype.card_fin] using Q.nth_last_eq_card (by decide)
  exact le_of_eq (PinnaclePoset.ext_nth fun i ↦ by
    rw [h346]; fin_cases i <;> simp [h0_eq, h1_eq, h2_eq]).symm
theorem fig9_256_ne_346 : fig9_256 ≠ fig9_346 := fun h ↦ by
  have hv := congrArg PinnaclePoset.val h; rw [fig9_256_val, fig9_346_val] at hv; revert hv; decide
/-- `PinnaclePoset fig9Graph 3` has no minimum element. -/
theorem fig9_not_exists_bot : ¬∃ B : PinnaclePoset fig9Graph 3, ∀ P, B ≤ P := fun ⟨_, hB⟩ ↦
  fig9_256_ne_346 ((le_antisymm (hB fig9_256) (fig9_isMin_2_5_6 (hB fig9_256))).symm.trans
    (le_antisymm (hB fig9_346) (fig9_isMin_3_4_6 (hB fig9_346))))
/-- `{fig9_256, fig9_346}` has no greatest lower bound in `PinnaclePoset fig9Graph 3`. -/
theorem fig9_not_exists_glb :
    ¬∃ infP : PinnaclePoset fig9Graph 3, IsGLB {fig9_256, fig9_346} infP := fun ⟨_, hinf⟩ ↦
  have h1 := hinf.1 (Set.mem_insert _ _)
  have h2 := hinf.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  fig9_256_ne_346 ((le_antisymm h1 (fig9_isMin_2_5_6 h1)).symm.trans
    (le_antisymm h2 (fig9_isMin_3_4_6 h2)))

end Fig9Example

/-! ### 4. Strengthening `otp1` for Minimal Elements (`otp3`) and BFS Spanning Trees -/

section OTP3AndBFSTree

/-- Any minimal element `B` of `PinnaclePoset G k` is realized with exact equality by an ordered
tree partition `P : OrderedTreePartition G k`. -/
theorem otp3 {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {B : PinnaclePoset G k} (hmin : IsMin B) :
    ∃ P : OrderedTreePartition G k, ∀ i : Fin k, otpPrefixSum P i = B.nth i := by
  obtain ⟨lam, hlam⟩ := B.isPinnacleSet; obtain ⟨P, hle⟩ := otp1 G lam hlam B.card_eq
  obtain ⟨lam', hpinn', _⟩ := otp2 P
  have hcard' : (Finset.univ.image (otpPrefixSum P)).card = k := by
    rw [Finset.card_image_of_injective _ (otpPrefixSum_strictMono P).injective,
      Finset.card_univ, Fintype.card_fin]
  let B' := PinnaclePoset.ofIsPinnacleSet ⟨lam', hpinn'⟩ hcard'
  have hB'_nth : B'.nth = otpPrefixSum P :=
    PinnaclePoset.nth_eq_of_strictMono rfl (otpPrefixSum_strictMono P)
  have hge_poset : B ≤ B' := hmin fun i ↦ by rw [hB'_nth, otpPrefixSum_def]; exact hle i
  refine ⟨P, fun i ↦ le_antisymm (by rw [otpPrefixSum_def]; exact hle i) ?_⟩
  have h := hge_poset i; rwa [hB'_nth] at h

/-- BFS distance from root `r` in a finite connected graph `H`. -/
noncomputable def bfsDist {W : Type*} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected)
    (r v : W) : ℕ := by
  classical
  exact Nat.find (exists_bfsLayer_of_reachable H {r}
    (fun x ↦ ⟨r, Finset.mem_singleton_self r, hconn r x⟩) v)
theorem bfsDist_def {W : Type*} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected) (r v : W) :
    bfsDist H hconn r v = by
      classical
      exact Nat.find (exists_bfsLayer_of_reachable H {r}
        (fun x ↦ ⟨r, Finset.mem_singleton_self r, hconn r x⟩) v) := by
  classical
  rfl
private lemma bfsDist_mem_bfsLayer {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hconn : H.Connected) (r v : W) : v ∈ bfsLayer H {r} (bfsDist H hconn r v) := by
  classical
  exact Nat.find_spec (exists_bfsLayer_of_reachable H {r}
    (fun x ↦ ⟨r, Finset.mem_singleton_self r, hconn r x⟩) v)
private lemma bfsDist_eq_of_mem_bfsLayer {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hconn : H.Connected) (r : W) {v : W} {i : ℕ} (hvi : v ∈ bfsLayer H {r} i) :
    bfsDist H hconn r v = i := by
  by_contra hne; exact Finset.disjoint_left.mp
    (bfsLayer_disjoint H {r} hne) (bfsDist_mem_bfsLayer H hconn r v) hvi
private lemma bfsDist_eq_zero_iff {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hconn : H.Connected) (r : W) {v : W} : bfsDist H hconn r v = 0 ↔ v = r :=
  ⟨fun hv0 ↦ by
    have h := bfsDist_mem_bfsLayer H hconn r v; rw [hv0, bfsLayer_zero] at h; simpa using h,
   by rintro rfl; exact bfsDist_eq_of_mem_bfsLayer H hconn v (by rw [bfsLayer_zero]; simp)⟩

/-- Existence of a BFS parent in the preceding layer for any non-root vertex `v ≠ r`. -/
theorem exists_bfsParent {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hconn : H.Connected) (r : W) {v : W} (hv : v ≠ r) :
    ∃ u : W, H.Adj u v ∧ bfsDist H hconn r u + 1 = bfsDist H hconn r v := by
  have hpos : 0 < bfsDist H hconn r v :=
    Nat.pos_of_ne_zero fun h0 ↦ hv ((bfsDist_eq_zero_iff H hconn r).mp h0)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hmem := bfsDist_mem_bfsLayer H hconn r v; rw [hm] at hmem
  obtain ⟨⟨u, hu, hadj⟩, _⟩ := (mem_bfsLayer_succ_iff H {r} m).mp hmem
  exact ⟨u, hadj, by rw [bfsDist_eq_of_mem_bfsLayer H hconn r hu, hm]⟩

/-- Chosen BFS parent of `v` relative to root `r` in a finite connected graph `H`. -/
noncomputable def bfsParent {W : Type*} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected)
    (r v : W) : W := by
  classical
  exact if hv : v = r then r else Classical.choose (exists_bfsParent H hconn r hv)
theorem bfsParent_def {W : Type*} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected)
    (r v : W) :
    bfsParent H hconn r v = by
      classical
      exact if hv : v = r then r else Classical.choose (exists_bfsParent H hconn r hv) := by
  classical
  rfl
private lemma bfsParent_spec {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hconn : H.Connected) (r : W) {v : W} (hv : v ≠ r) :
    H.Adj (bfsParent H hconn r v) v ∧
      bfsDist H hconn r (bfsParent H hconn r v) + 1 = bfsDist H hconn r v := by
  classical
  rw [bfsParent_def, dite_eq_right hv]; exact Classical.choose_spec (exists_bfsParent H hconn r hv)

/-- Spanning BFS tree subgraph of `H` rooted at `r`, preserving all neighbors of `r`. -/
noncomputable def bfsTree {W : Type*} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected)
    (r : W) : H.Subgraph where
  verts := Set.univ
  Adj u v := (u ≠ r ∧ bfsParent H hconn r u = v) ∨ (v ≠ r ∧ bfsParent H hconn r v = u)
  adj_sub := by
    rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩) <;>
      [exact (bfsParent_spec H hconn r hu).1.symm; exact (bfsParent_spec H hconn r hv).1]
  edge_vert := fun _ ↦ Set.mem_univ _; symm := ⟨fun _ _ h ↦ h.symm⟩
theorem bfsTree_verts {W : Type*} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected) (r : W) :
    (bfsTree H hconn r).verts = Set.univ := rfl
theorem bfsTree_adj_iff {W : Type*} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected)
    (r u v : W) :
    (bfsTree H hconn r).Adj u v ↔
      (u ≠ r ∧ bfsParent H hconn r u = v) ∨ (v ≠ r ∧ bfsParent H hconn r v = u) := Iff.rfl
private lemma bfsTree_reachable_aux {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hconn : H.Connected) (r : W) : ∀ (d : ℕ) (v : W), bfsDist H hconn r v = d →
      (bfsTree H hconn r).coe.Reachable ⟨r, Set.mem_univ r⟩ ⟨v, Set.mem_univ v⟩ := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hd; by_cases hvr : v = r
    · subst hvr; exact SimpleGraph.Reachable.refl _
    · obtain ⟨_, hdist⟩ := bfsParent_spec H hconn r hvr
      exact (ih _ (by omega) _ rfl).trans
        (show (bfsTree H hconn r).coe.Adj ⟨bfsParent H hconn r v, Set.mem_univ _⟩
          ⟨v, Set.mem_univ v⟩ from Or.inr ⟨hvr, rfl⟩).reachable
theorem bfsTree_isTree {W : Type*} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected) (r : W) :
    (bfsTree H hconn r).coe.IsTree := by
  rw [SimpleGraph.isTree_iff]; refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨⟨r, Set.mem_univ r⟩, fun ⟨v, _⟩ ↦ bfsTree_reachable_aux H hconn r _ v rfl⟩
  · refine SimpleGraph.isAcyclic_of_forall_adj_le_eq
        (fun x : (bfsTree H hconn r).verts ↦ bfsDist H hconn r x.1) fun v u w hvu hvw hu hw ↦ ?_
    have hp : ∀ {y : (bfsTree H hconn r).verts},
        (bfsTree H hconn r).Adj v.1 y.1 →
          bfsDist H hconn r y.1 ≤ bfsDist H hconn r v.1 →
          v.1 ≠ r ∧ bfsParent H hconn r v.1 = y.1 := fun h hy ↦ by
      rcases h with h' | ⟨hne, heq⟩
      · exact h'
      · have hdist := (bfsParent_spec H hconn r hne).2; rw [heq] at hdist; omega
    exact Subtype.ext ((hp hvu hu).2.symm.trans (hp hvw hw).2)
theorem bfsTree_adj_root_of_adj {W : Type*} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected)
    (r : W) {u : W} (hadj : H.Adj r u) : (bfsTree H hconn r).Adj r u := by
  have hur : u ≠ r := hadj.ne.symm
  have hu_le := bfsLayer_adj_le_succ H {r}
    (by rw [bfsLayer_zero]; exact Finset.mem_singleton_self r) (bfsDist_mem_bfsLayer H hconn r u)
    hadj
  have hu_pos : 0 < bfsDist H hconn r u :=
    Nat.pos_of_ne_zero fun h0 ↦ hur ((bfsDist_eq_zero_iff H hconn r).mp h0)
  have hpar_dist := (bfsParent_spec H hconn r hur).2
  exact Or.inr ⟨hur, (bfsDist_eq_zero_iff H hconn r).mp (by omega)⟩

/-- Map a subgraph `T` of an induced subgraph `G.induce S` back to a subgraph of `G`. -/
def induceSubgraphMap {V : Type*} {G : SimpleGraph V} {S : Set V}
    (T : (G.induce S).Subgraph) : G.Subgraph where
  verts := Subtype.val '' T.verts
  Adj u v := ∃ hu : u ∈ S, ∃ hv : v ∈ S, T.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := fun ⟨_, _, h⟩ ↦ T.adj_sub h; edge_vert := fun ⟨hu, _, h⟩ ↦ ⟨⟨_, hu⟩, h.fst_mem, rfl⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
theorem mem_verts_induceSubgraphMap_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    {T : (G.induce S).Subgraph} {v : V} :
    v ∈ (induceSubgraphMap T).verts ↔ ∃ hv : v ∈ S, ⟨v, hv⟩ ∈ T.verts :=
  ⟨fun ⟨⟨_, ha⟩, haT, heq⟩ ↦ heq ▸ ⟨ha, haT⟩, fun ⟨hv, hvT⟩ ↦ ⟨⟨v, hv⟩, hvT, rfl⟩⟩
theorem induceSubgraphMap_verts_of_univ {V : Type*} {G : SimpleGraph V} {S : Set V}
    {T : (G.induce S).Subgraph} (hT : T.verts = Set.univ) : (induceSubgraphMap T).verts = S := by
  ext v; rw [mem_verts_induceSubgraphMap_iff]; simp [hT]
theorem induceSubgraphMap_adj_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    {T : (G.induce S).Subgraph} {u v : V} :
    (induceSubgraphMap T).Adj u v ↔ ∃ hu : u ∈ S, ∃ hv : v ∈ S, T.Adj ⟨u, hu⟩ ⟨v, hv⟩ := Iff.rfl
theorem isTree_induceSubgraphMap {V : Type*} {G : SimpleGraph V} {S : Set V}
    {T : (G.induce S).Subgraph} (hT : T.coe.IsTree) : (induceSubgraphMap T).coe.IsTree := by
  let e : T.coe ≃g (induceSubgraphMap T).coe :=
    { toFun := fun x ↦ ⟨x.1.1, mem_verts_induceSubgraphMap_iff.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, (mem_verts_induceSubgraphMap_iff.mp x.2).1⟩,
        (mem_verts_induceSubgraphMap_iff.mp x.2).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨_, _, h⟩⟩ }
  exact (SimpleGraph.Iso.isTree_iff e).mp hT

end OTP3AndBFSTree

/-! ### 5. Minimum Element of Graphs with `k` Connected Components (`bottomthm1`) -/

section BottomThm1

/-- Number of vertices in a connected component `c` of `G`. -/
noncomputable def compCard {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) : ℕ :=
  c.supp.ncard
theorem compCard_def {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) :
    compCard G c = c.supp.ncard := rfl
theorem compCard_eq_toFinset_card {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent)
    [Fintype c.supp] : compCard G c = c.supp.toFinset.card := by
  rw [compCard_def, ← Set.ncard_coe_finset c.supp.toFinset, Set.coe_toFinset]
theorem compCard_pos {V : Type*} [Finite V] (G : SimpleGraph V) (c : G.ConnectedComponent) :
    0 < compCard G c := (Set.ncard_pos (Set.toFinite c.supp)).mpr c.nonempty_supp

/-- There exists an enumeration of the connected components of `G` in nondecreasing size order. -/
theorem exists_sorted_connectedComponents {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ e : Fin (Nat.card G.ConnectedComponent) ≃ G.ConnectedComponent,
      Monotone (fun i ↦ (e i).supp.ncard) := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let e₀ : Fin (Nat.card G.ConnectedComponent) ≃ G.ConnectedComponent :=
    (Equiv.cast (congrArg Fin Nat.card_eq_fintype_card)).trans
      (Fintype.equivFin G.ConnectedComponent).symm
  let f : Fin (Nat.card G.ConnectedComponent) → ℕ := fun i ↦ (e₀ i).supp.ncard
  exact ⟨(Tuple.sort f).trans e₀, Tuple.monotone_sort f⟩
private lemma sum_filter_le_of_monotone_equiv {k : ℕ} {α : Type*} (g : α → ℕ)
    (e₁ e₂ : Fin k ≃ α) (hmono : Monotone (g ∘ e₁)) (i : Fin k) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), g (e₁ j) ≤
      ∑ j ∈ Finset.univ.filter (· ≤ i), g (e₂ j) := by
  classical
  let σ : Equiv.Perm (Fin k) := e₂.trans e₁.symm
  let I : Finset (Fin k) := Finset.univ.filter (· ≤ i); let J : Finset (Fin k) := I.image σ
  have hsum2 : ∑ j ∈ I, g (e₂ j) = ∑ x ∈ J, g (e₁ x) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ σ.injective hab)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [σ]
  rw [hsum2]
  have hcard : (I \ J).card = (J \ I).card := by
    have hIJ := Finset.card_inter_add_card_sdiff I J
    have hJI := Finset.card_inter_add_card_sdiff J I
    have hcard_eq : J.card = I.card := Finset.card_image_of_injective I σ.injective
    rw [Finset.inter_comm] at hJI; omega
  have h1 : ∑ x ∈ I \ J, g (e₁ x) ≤ (I \ J).card * g (e₁ i) :=
    (Finset.sum_le_sum fun x hx ↦
      hmono ((Finset.mem_filter.mp (Finset.sdiff_subset hx)).2)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]; rfl)
  have h2 : (J \ I).card * g (e₁ i) ≤ ∑ y ∈ J \ I, g (e₁ y) :=
    (by rw [Finset.sum_const, smul_eq_mul]; rfl : (J \ I).card * g (e₁ i) = _).trans_le
      (Finset.sum_le_sum fun y hy ↦ hmono <| le_of_lt <| by
        have hy_not := (Finset.mem_sdiff.mp hy).2
        simpa [I, Finset.mem_filter, Finset.mem_univ] using hy_not)
  rw [hcard] at h1; have hdiff := le_trans h1 h2
  rw [← Finset.sum_inter_add_sum_sdiff I J (fun x ↦ g (e₁ x)),
    ← Finset.sum_inter_add_sum_sdiff J I (fun x ↦ g (e₁ x)), Finset.inter_comm J I]; omega

/-- The candidate minimum pinnacle set for a graph `G` with `k` connected components ordered by
`compOrder`: `{h₁, h₁ + h₂, ..., ∑_{j ≤ k} h_j}`. -/
noncomputable def bottomComponentSet {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (compOrder : Fin k ≃ G.ConnectedComponent) : Finset ℕ :=
  Finset.univ.image fun i : Fin k ↦ ∑ j ∈ Finset.univ.filter (· ≤ i), (compOrder j).supp.ncard
theorem bottomComponentSet_def {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (compOrder : Fin k ≃ G.ConnectedComponent) :
    bottomComponentSet G compOrder = Finset.univ.image fun i : Fin k ↦
      ∑ j ∈ Finset.univ.filter (· ≤ i), (compOrder j).supp.ncard := rfl
private lemma bottomComponentFun_strictMono {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (compOrder : Fin k ≃ G.ConnectedComponent) :
    StrictMono (fun i : Fin k ↦
      ∑ j ∈ Finset.univ.filter (· ≤ i), (compOrder j).supp.ncard) := fun a b hab ↦ by
  refine Finset.sum_lt_sum_of_subset
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hx).2 (le_of_lt hab)⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    (fun h ↦ absurd (Finset.mem_filter.mp h).2 (not_le_of_gt hab))
    (compCard_pos G (compOrder b)) (fun _ _ _ ↦ Nat.zero_le _)
private lemma exists_otp_of_components {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (compOrder : Fin k ≃ G.ConnectedComponent) :
    ∃ P : OrderedTreePartition G k,
      ∀ j : Fin k, (P.partFinset j).card = (compOrder j).supp.ncard := by
  classical
  let r : Fin k → V := fun i ↦ (compOrder i).nonempty_supp.some
  have hr : ∀ i : Fin k, r i ∈ (compOrder i).supp := fun i ↦ (compOrder i).nonempty_supp.some_mem
  let T : Fin k → G.Subgraph := fun i ↦ induceSubgraphMap
    (bfsTree (G.induce (compOrder i).supp) (compOrder i).connected_toSimpleGraph ⟨r i, hr i⟩)
  have hT : ∀ i : Fin k, (T i).verts = (compOrder i).supp :=
    fun i ↦ induceSubgraphMap_verts_of_univ (bfsTree_verts _ _ _)
  let P : OrderedTreePartition G k :=
    { tree := T, root := r, isTree := fun i ↦ isTree_induceSubgraphMap (bfsTree_isTree _ _ _)
      root_mem := fun i ↦ (hT i).symm ▸ hr i
      roots_indep := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hr i)
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hr j)
        exact hne (congrArg r (compOrder.injective
          (h1.symm.trans ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            hadj).trans h2))))
      pairwise_disjoint := fun i j hij ↦ by
        dsimp only; rw [hT i, hT j]
        exact G.pairwise_disjoint_supp_connectedComponent (compOrder.injective.ne hij)
      iUnion_eq_univ := by
        ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨compOrder.symm (G.connectedComponentMk v), by
          rw [hT, SimpleGraph.ConnectedComponent.mem_supp_iff, compOrder.apply_symm_apply]⟩
      adj_root_spec := fun u ⟨i, hadj⟩ ↦ by
        have hci := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hr i)
        have hcu := (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hci
        refine ⟨i, hadj, fun j hj ↦ le_of_eq (compOrder.injective (hcu.symm.trans
          ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hj).trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hr j))))), ?_⟩
        dsimp [T]; rw [induceSubgraphMap_adj_iff]
        exact ⟨hr i, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hcu,
          bfsTree_adj_root_of_adj _ _ _ hadj.symm⟩ }
  exact ⟨P, fun j ↦ by
    have heq : (P.partFinset j : Set V) = (compOrder j).supp := by
      ext v; rw [Finset.mem_coe, P.mem_partFinset_iff]; exact hT j ▸ Iff.rfl
    rw [← Set.ncard_coe_finset (P.partFinset j), heq]⟩
theorem bottomComponentSet_mem_pinnacleSetsOfCard {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (compOrder : Fin k ≃ G.ConnectedComponent) :
    bottomComponentSet G compOrder ∈ pinnacleSetsOfCard G k := by
  obtain ⟨P, hpart⟩ := exists_otp_of_components G compOrder; obtain ⟨lam, hpinn, _⟩ := otp2 P
  have hpinn_eq : pinnacleSet G lam = bottomComponentSet G compOrder := by
    rw [hpinn, bottomComponentSet_def]; congr 1; funext i; rw [otpPrefixSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ hpart j
  have hcard : (bottomComponentSet G compOrder).card = k := by
    rw [bottomComponentSet_def,
      Finset.card_image_of_injective _ (bottomComponentFun_strictMono compOrder).injective,
      Finset.card_univ, Fintype.card_fin]
  exact mem_pinnacleSetsOfCard_iff.mpr ⟨⟨lam, hpinn_eq⟩, hcard⟩

/-- The element `bottomComponentSet G compOrder` in `PinnaclePoset G k`. -/
noncomputable def bottomComponentPoset {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (compOrder : Fin k ≃ G.ConnectedComponent) : PinnaclePoset G k :=
  ⟨bottomComponentSet G compOrder, bottomComponentSet_mem_pinnacleSetsOfCard G compOrder⟩
@[simp] theorem bottomComponentPoset_val {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (compOrder : Fin k ≃ G.ConnectedComponent) :
    (bottomComponentPoset G compOrder).val = bottomComponentSet G compOrder := rfl
@[simp] theorem bottomComponentPoset_nth {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (compOrder : Fin k ≃ G.ConnectedComponent) (i : Fin k) :
    (bottomComponentPoset G compOrder).nth i =
      ∑ j ∈ Finset.univ.filter (· ≤ i), (compOrder j).supp.ncard :=
  congrFun (PinnaclePoset.nth_eq_of_strictMono
    (bottomComponentSet_def G compOrder) (bottomComponentFun_strictMono compOrder)) i

/-- If `G` has `k` connected components sorted in nondecreasing size order by `compOrder`, then
`bottomComponentPoset G compOrder` is the minimum element of `PinnaclePoset G k`. -/
theorem bottomthm1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (compOrder : Fin (Nat.card G.ConnectedComponent) ≃ G.ConnectedComponent)
    (hmono : ∀ i j, i ≤ j → (compOrder i).supp.ncard ≤ (compOrder j).supp.ncard) :
    IsLeast (Set.univ : Set (PinnaclePoset G (Nat.card G.ConnectedComponent)))
      (bottomComponentPoset G compOrder) := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let k := Nat.card G.ConnectedComponent
  refine ⟨Set.mem_univ _, fun Q _ i ↦ ?_⟩; rw [bottomComponentPoset_nth]
  rcases Q.isPinnacleSet with ⟨lam, hlam⟩
  let w : Fin k → V := fun j ↦ Classical.choose (mem_pinnacleSet_iff.mp (hlam ▸ Q.nth_mem j))
  have hw_spec : ∀ j : Fin k, labelVal lam (w j) = Q.nth j ∧ IsPinnacle G lam (w j) :=
    fun j ↦ Classical.choose_spec (mem_pinnacleSet_iff.mp (hlam ▸ Q.nth_mem j))
  have hw_inj : Function.Injective w :=
    fun a b hab ↦ Q.nth_injective (by rw [← (hw_spec a).1, ← (hw_spec b).1, hab])
  have hex_max : ∀ c : G.ConnectedComponent, ∃ z ∈ Finset.univ.filter (· ∈ c.supp),
      ∀ v ∈ Finset.univ.filter (· ∈ c.supp), labelVal lam v ≤ labelVal lam z := fun c ↦
    Finset.exists_max_image _ (labelVal lam)
      ⟨c.nonempty_supp.some, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.nonempty_supp.some_mem⟩⟩
  let zOf : G.ConnectedComponent → V := fun c ↦ (hex_max c).choose
  have hz_mem : ∀ c : G.ConnectedComponent, zOf c ∈ c.supp := fun c ↦
    (Finset.mem_filter.mp (hex_max c).choose_spec.1).2
  have hz_max : ∀ c : G.ConnectedComponent, ∀ v ∈ c.supp, labelVal lam v ≤ labelVal lam (zOf c) :=
    fun c v hv ↦ (hex_max c).choose_spec.2 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  have hz_pin : ∀ c : G.ConnectedComponent, IsPinnacle G lam (zOf c) := fun c u hadj ↦ by
    have hle := hz_max c u (c.mem_supp_of_adj_mem_supp (hz_mem c) hadj)
    have hne : labelVal lam u ≠ labelVal lam (zOf c) :=
      fun h ↦ hadj.ne.symm (labelVal_injective lam h)
    omega
  have hz_inj : Function.Injective zOf := fun c₁ c₂ heq ↦
    ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hz_mem c₁)).symm.trans
      (heq ▸ (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hz_mem c₂))
  have himg_eq : Finset.univ.image zOf = preimagePinnacleSet G lam :=
    Finset.eq_of_subset_of_card_le (fun v hv ↦ let ⟨c, _, hc⟩ := Finset.mem_image.mp hv
        hc ▸ mem_preimagePinnacleSet_iff.mpr (hz_pin c))
      (by rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, ← Nat.card_eq_fintype_card,
            ← pinnacleSet_card_eq_preimage_card, hlam, Q.card_eq])
  have hw_eq_z : ∀ j : Fin k, w j = zOf (G.connectedComponentMk (w j)) := fun j ↦ by
    have hmem : w j ∈ Finset.univ.image zOf :=
      himg_eq ▸ mem_preimagePinnacleSet_iff.mpr (hw_spec j).2
    rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
    have hmk := (SimpleGraph.ConnectedComponent.mem_supp_iff c (zOf c)).mp (hz_mem c)
    rw [hc] at hmk; rw [hmk, hc]
  let F : Fin k → G.ConnectedComponent := fun j ↦ G.connectedComponentMk (w j)
  have hF_inj : Function.Injective F := fun a b hab ↦ hw_inj (by
    rw [hw_eq_z a, hw_eq_z b]
    change G.connectedComponentMk (w a) = G.connectedComponentMk (w b) at hab; rw [hab])
  let eF : Fin k ≃ G.ConnectedComponent := Equiv.ofBijective F
    ((Fintype.bijective_iff_injective_and_card F).mpr
      ⟨hF_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]⟩)
  let filt := Finset.univ.filter (· ≤ i)
  let part : Fin k → Finset V := fun j ↦ Finset.univ.filter (· ∈ (eF j).supp)
  have hpart_card : ∀ j : Fin k, (part j).card = (eF j).supp.ncard := fun j ↦ by
    rw [← Set.ncard_coe_finset (part j)]; congr 1; ext v; simp [part]
  have hpart_disj : Pairwise fun a b : Fin k ↦ Disjoint (part a) (part b) := fun a b hab ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro v hva hvb
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
    exact Set.disjoint_left.mp
      (G.pairwise_disjoint_supp_connectedComponent (eF.injective.ne hab)) hva hvb
  have hsub_Icc : (filt.biUnion part).image (labelVal lam) ⊆ Finset.Icc 1 (Q.nth i) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rcases Finset.mem_biUnion.mp hv with ⟨j, hj, hvj⟩
    have hle1 := hz_max (eF j) v (Finset.mem_filter.mp hvj).2
    have hle2 : labelVal lam (zOf (eF j)) = Q.nth j := by
      change labelVal lam (zOf (F j)) = Q.nth j; rw [← hw_eq_z j, (hw_spec j).1]
    exact Finset.mem_Icc.mpr ⟨labelVal_pos lam v,
      le_trans (hle1.trans_eq hle2) (Q.nth_strictMono.monotone (Finset.mem_filter.mp hj).2)⟩
  calc ∑ j ∈ filt, (compOrder j).supp.ncard
      ≤ ∑ j ∈ filt, (eF j).supp.ncard := sum_filter_le_of_monotone_equiv
        (fun c : G.ConnectedComponent ↦ c.supp.ncard) compOrder eF (fun a b hab ↦ hmono a b hab) i
    _ = ∑ j ∈ filt, (part j).card := Finset.sum_congr rfl fun j _ ↦ (hpart_card j).symm
    _ = (filt.biUnion part).card := (Finset.card_biUnion fun a _ b _ hab ↦ hpart_disj hab).symm
    _ = ((filt.biUnion part).image (labelVal lam)).card :=
        (Finset.card_image_of_injective _ (labelVal_injective lam)).symm
    _ ≤ (Finset.Icc 1 (Q.nth i)).card := Finset.card_le_card hsub_Icc
    _ = Q.nth i := by rw [Nat.card_Icc]; omega

/-- Order-theoretic and interval characterization corollary for `PinnaclePoset G k` when `k` is
the number of connected components of `G` sorted in nondecreasing size order by `compOrder`. -/
theorem bottomthm1_corollary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (compOrder : Fin (Nat.card G.ConnectedComponent) ≃ G.ConnectedComponent)
    (hmono : ∀ i j, i ≤ j → (compOrder i).supp.ncard ≤ (compOrder j).supp.ncard) :
    Nonempty (DistribLattice (PinnaclePoset G (Nat.card G.ConnectedComponent))) ∧
      Nonempty (OrderTop (PinnaclePoset G (Nat.card G.ConnectedComponent))) ∧
      Nonempty (OrderBot (PinnaclePoset G (Nat.card G.ConnectedComponent))) ∧
      ∀ Q : Finset ℕ,
        Q ∈ pinnacleSetsOfCard G (Nat.card G.ConnectedComponent) ↔
          Q ⊆ Finset.Icc 1 (Fintype.card V) ∧
            ∃ hq : Q.card = Nat.card G.ConnectedComponent,
              ∀ i : Fin (Nat.card G.ConnectedComponent),
                (∑ j ∈ Finset.univ.filter (· ≤ i), (compOrder j).supp.ncard) ≤
                  Q.orderEmbOfFin hq i ∧
                Q.orderEmbOfFin hq i ≤
                  Fintype.card V - Nat.card G.ConnectedComponent + i.1 + 1 := by
  have hleast := bottomthm1 G compOrder hmono
  have hne : (pinnacleSetsOfCard G (Nat.card G.ConnectedComponent)).Nonempty :=
    ⟨bottomComponentSet G compOrder, bottomComponentSet_mem_pinnacleSetsOfCard G compOrder⟩
  have hbot : ∃ B : PinnaclePoset G (Nat.card G.ConnectedComponent), ∀ P, B ≤ P :=
    ⟨bottomComponentPoset G compOrder, fun P ↦ hleast.2 (Set.mem_univ P)⟩
  let instBot : OrderBot (PinnaclePoset G (Nat.card G.ConnectedComponent)) :=
    { bot := bottomComponentPoset G compOrder, bot_le := fun P ↦ hleast.2 (Set.mem_univ P) }
  refine ⟨⟨cor4_distribLattice G _ hbot⟩, ⟨orderTopOfNonempty G _ hne⟩, ⟨instBot⟩, fun Q ↦ ?_⟩
  constructor
  · intro hQ; let QP : PinnaclePoset G (Nat.card G.ConnectedComponent) := ⟨Q, hQ⟩
    refine ⟨QP.subset_Icc, QP.card_eq, fun i ↦ ⟨?_, QP.nth_le_top i⟩⟩
    have hle : (bottomComponentPoset G compOrder).nth i ≤ QP.nth i :=
      hleast.2 (Set.mem_univ QP) i
    rw [bottomComponentPoset_nth] at hle; exact hle
  · rintro ⟨hsub, hq, hbounds⟩
    exact mem_pinnacleSetsOfCard_iff.mpr ⟨bigthm2 (bottomComponentPoset G compOrder).isPinnacleSet
      hsub (bottomComponentPoset G compOrder).card_eq hq fun i ↦ by
        have hbi := (hbounds i).1; rw [← bottomComponentPoset_nth G compOrder i] at hbi; exact hbi,
      hq⟩

end BottomThm1

/-! ### 6. Minimum Size-`2` Pinnacle Set of Connected Graphs (`bottomthm2` and Fig. 11) -/

section BottomThm2

/-- The closed neighborhood `N[v] = {v} ∪ N(v)` of a vertex `v` in `G`. -/
noncomputable def closedNhd {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact insert v (G.neighborFinset v)
theorem closedNhd_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : closedNhd G v = insert v (G.neighborFinset v) := by
  classical
  ext u; simp [closedNhd]
@[simp, grind =] theorem mem_closedNhd_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V} :
    u ∈ closedNhd G v ↔ u = v ∨ G.Adj v u := by
  classical
  simp [closedNhd]

/-- The vertex count `α_v` of the largest connected component of `G - N[v]` (`0` if empty). -/
noncomputable def alpha {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  sSup (Set.range fun c : (G.induce (closedNhd G v : Set V)ᶜ).ConnectedComponent ↦ c.supp.ncard)
theorem alpha_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    alpha G v = sSup (Set.range fun c :
      (G.induce (closedNhd G v : Set V)ᶜ).ConnectedComponent ↦ c.supp.ncard) := rfl
private lemma alpha_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    BddAbove (Set.range fun c :
      (G.induce (closedNhd G v : Set V)ᶜ).ConnectedComponent ↦ c.supp.ncard) :=
  ⟨Fintype.card V, by
    rintro _ ⟨c, rfl⟩
    exact ((Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
      (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _))).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])⟩
private lemma le_alpha_of_connectedComponent {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (c : (G.induce (closedNhd G v : Set V)ᶜ).ConnectedComponent) : c.supp.ncard ≤ alpha G v :=
  le_csSup (alpha_bddAbove G v) ⟨c, rfl⟩
private lemma alpha_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {m : ℕ} :
    alpha G v ≤ m ↔
      ∀ c : (G.induce (closedNhd G v : Set V)ᶜ).ConnectedComponent, c.supp.ncard ≤ m := by
  refine ⟨fun h c ↦ le_trans (le_alpha_of_connectedComponent c) h, fun h ↦ ?_⟩
  by_cases hne : (Set.range fun c :
      (G.induce (closedNhd G v : Set V)ᶜ).ConnectedComponent ↦ c.supp.ncard).Nonempty
  · exact csSup_le hne (by rintro _ ⟨c, rfl⟩; exact h c)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [alpha_def, hne, csSup_empty]; exact Nat.zero_le m
private lemma exists_connectedComponent_eq_alpha {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} (hne : ∃ w : V, w ∉ closedNhd G v) :
    ∃ c : (G.induce (closedNhd G v : Set V)ᶜ).ConnectedComponent, c.supp.ncard = alpha G v := by
  obtain ⟨w, hw⟩ := hne
  let c₀ := (G.induce (closedNhd G v : Set V)ᶜ).connectedComponentMk ⟨w, hw⟩
  simpa [alpha_def] using Set.Nonempty.csSup_mem
    (⟨c₀.supp.ncard, ⟨c₀, rfl⟩⟩ : (Set.range fun c :
      (G.induce (closedNhd G v : Set V)ᶜ).ConnectedComponent ↦ c.supp.ncard).Nonempty)
    (Set.finite_range _)
private lemma alpha_pos_of_nontrivial {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (hne : ∃ w : V, w ∉ closedNhd G v) : 0 < alpha G v := by
  obtain ⟨c, hc⟩ := exists_connectedComponent_eq_alpha hne
  rw [← hc]; exact (Set.ncard_pos (Set.toFinite c.supp)).mpr c.nonempty_supp
private lemma alpha_lt_card {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (v : V) :
    alpha G v < Fintype.card V := by
  classical
  apply lt_of_le_of_lt _ (Nat.sub_lt Fintype.card_pos Nat.one_pos); rw [alpha_le_iff]; intro c
  have hsub : Subtype.val '' c.supp ⊆ ((Finset.univ.erase v : Finset V) : Set V) := by
    rintro x ⟨⟨x', hx'⟩, _, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq; apply hx'; rw [heq, Finset.mem_coe, mem_closedNhd_iff]; exact Or.inl rfl
  exact ((Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
    (Set.ncard_le_ncard hsub (Set.toFinite _))).trans_eq
    ((Set.ncard_coe_finset _).trans (by simp))
private lemma reachable_induce_compl_of_walk {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} {C : Set V} (hC_disj : ∀ x ∈ C, x ≠ v ∧ ¬G.Adj v x)
    (hC_comp : ∀ ⦃x y : V⦄, x ∈ C → y ∉ closedNhd G v → G.Adj x y → y ∈ C)
    {y : V} (r : G.Walk y v) (hy : y ∉ C) :
    (G.induce Cᶜ).Reachable ⟨y, hy⟩ ⟨v, fun hvC ↦ (hC_disj v hvC).1 rfl⟩ := by
  cases r with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons _ z _ hadj r' =>
    by_cases hzC : z ∈ C
    · have hu_nhd : y ∈ closedNhd G v := by
        by_contra hnot; exact hy (hC_comp hzC hnot hadj.symm)
      have hu_ne : y ≠ v := fun heq ↦ (hC_disj z hzC).2 (heq ▸ hadj)
      have huv : G.Adj v y := by
        rcases mem_closedNhd_iff.mp hu_nhd with rfl | hvu <;> [exact absurd rfl hu_ne; exact hvu]
      exact (show (G.induce Cᶜ).Adj ⟨y, hy⟩ ⟨v, fun hvC ↦ (hC_disj v hvC).1 rfl⟩ from
        huv.symm).reachable
    · exact (show (G.induce Cᶜ).Adj ⟨y, hy⟩ ⟨z, hzC⟩ from hadj).reachable.trans
        (reachable_induce_compl_of_walk hC_disj hC_comp r' hzC)
private lemma isPinnacleSet_pair_sub_alpha {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {v : V} (hne : ∃ w : V, w ∉ closedNhd G v) :
    IsPinnacleSet G {Fintype.card V - alpha G v, Fintype.card V} := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨C₀, hC₀_card⟩ := exists_connectedComponent_eq_alpha hne
  let C_V : Set V := Subtype.val '' C₀.supp
  have hC_disj : ∀ x ∈ C_V, x ≠ v ∧ ¬G.Adj v x := by
    rintro x ⟨⟨x', hx'⟩, _, rfl⟩
    rw [Set.mem_compl_iff, Finset.mem_coe, mem_closedNhd_iff, not_or] at hx'; exact hx'
  have hC_comp : ∀ ⦃x y : V⦄, x ∈ C_V → y ∉ closedNhd G v → G.Adj x y → y ∈ C_V := by
    rintro x y ⟨⟨x', hx'⟩, hxC, rfl⟩ hy_not hadj
    exact ⟨⟨y, hy_not⟩, C₀.mem_supp_of_adj_mem_supp hxC hadj, rfl⟩
  have hC_ncard : C_V.ncard = alpha G v :=
    (Set.ncard_image_of_injective _ Subtype.val_injective).trans hC₀_card
  have hv_compl : v ∈ C_Vᶜ := fun hvC ↦ (hC_disj v hvC).1 rfl
  have hconn_compl : (G.induce C_Vᶜ).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨⟨v, hv_compl⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨p⟩ := hconn x v; exact (reachable_induce_compl_of_walk hC_disj hC_comp p hx).symm
  have hmem_C : ∀ x ∈ C_V, ∃ hx : x ∈ (closedNhd G v : Set V)ᶜ, ⟨x, hx⟩ ∈ C₀.supp :=
    fun x ⟨⟨_, hy⟩, hyC, heq⟩ ↦ heq ▸ ⟨hy, hyC⟩
  let eC : (G.induce C_V) ≃g C₀.toSimpleGraph :=
    { toFun := fun x ↦ ⟨⟨x.1, (hmem_C x.1 x.2).1⟩, (hmem_C x.1 x.2).2⟩
      invFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hconn_C : (G.induce C_V).Connected := (eC.connected_iff).mpr C₀.connected_toSimpleGraph
  obtain ⟨w₀, hw₀⟩ := C₀.nonempty_supp
  let w : V := w₀.1; have hw_C : w ∈ C_V := ⟨w₀, hw₀, rfl⟩
  let T₀ := induceSubgraphMap (bfsTree (G.induce C_Vᶜ) hconn_compl ⟨v, hv_compl⟩)
  let T₁ := induceSubgraphMap (bfsTree (G.induce C_V) hconn_C ⟨w, hw_C⟩)
  have hT₀_verts : T₀.verts = C_Vᶜ := induceSubgraphMap_verts_of_univ (bfsTree_verts _ _ _)
  have hT₁_verts : T₁.verts = C_V := induceSubgraphMap_verts_of_univ (bfsTree_verts _ _ _)
  let P : OrderedTreePartition G 2 :=
    { tree := fun i ↦ if i = 0 then T₀ else T₁, root := fun i ↦ if i = 0 then v else w
      isTree := fun i ↦ by fin_cases i <;> exact isTree_induceSubgraphMap (bfsTree_isTree _ _ _)
      root_mem := fun i ↦ by
        fin_cases i <;> [exact hT₀_verts.symm ▸ hv_compl; exact hT₁_verts.symm ▸ hw_C]
      roots_indep := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj; fin_cases i <;> fin_cases j <;>
          first | exact hne rfl | exact (hC_disj w hw_C).2 hadj | exact (hC_disj w hw_C).2 hadj.symm
      pairwise_disjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change Disjoint T₀.verts T₁.verts; rw [hT₀_verts, hT₁_verts]; exact disjoint_compl_left
        · change Disjoint T₁.verts T₀.verts; rw [hT₀_verts, hT₁_verts]; exact disjoint_compl_right
        · exact absurd rfl hij
      iUnion_eq_univ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hx : x ∈ C_V <;> [exact ⟨1, hT₁_verts.symm ▸ hx⟩; exact ⟨0, hT₀_verts.symm ▸ hx⟩]
      adj_root_spec := fun u ⟨i, hadj⟩ ↦ by
        by_cases huv : G.Adj u v
        · refine ⟨0, huv, fun j _ ↦ Fin.zero_le j, ?_⟩; dsimp [T₀]; rw [induceSubgraphMap_adj_iff]
          exact ⟨hv_compl, fun huC ↦ (hC_disj u huC).2 huv.symm,
            bfsTree_adj_root_of_adj _ _ _ huv.symm⟩
        · have hu_w : G.Adj u w := by fin_cases i <;> [exact absurd hadj huv; exact hadj]
          have hu_not : u ∉ closedNhd G v := by
            rw [mem_closedNhd_iff, not_or]
            refine ⟨?_, fun hvu ↦ huv hvu.symm⟩; rintro rfl; exact (hC_disj w hw_C).2 hu_w
          refine ⟨1, hu_w, fun j hj ↦ by fin_cases j <;> [exact absurd hj huv; exact le_rfl], ?_⟩
          dsimp [T₁]; rw [induceSubgraphMap_adj_iff]
          exact ⟨hw_C, hC_comp hw_C hu_not hu_w.symm, bfsTree_adj_root_of_adj _ _ _ hu_w.symm⟩ }
  obtain ⟨lam, hpinn, _⟩ := otp2 P
  have hcard1 : (P.partFinset 1).card = alpha G v := by
    have heq : (P.partFinset 1 : Set V) = C_V := by
      ext x; rw [Finset.mem_coe, P.mem_partFinset_iff]; exact hT₁_verts ▸ Iff.rfl
    rw [← Set.ncard_coe_finset (P.partFinset 1), heq, hC_ncard]
  have hsum : (P.partFinset 0).card + (P.partFinset 1).card = Fintype.card V := by
    have hs := P.sum_card_partFinset; rw [Fin.sum_univ_two] at hs; exact hs
  have h0 : otpPrefixSum P 0 = Fintype.card V - alpha G v := by
    rw [otpPrefixSum_def, show Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} from by decide,
      Finset.sum_singleton]; omega
  have h1 : otpPrefixSum P 1 = Fintype.card V := by
    rw [← otpPrevSum_add_card_eq_otpPrefixSum P 1, otpPrevSum_def,
      show Finset.univ.filter (· < (1 : Fin 2)) = {0} from by decide, Finset.sum_singleton]; omega
  refine ⟨lam, hpinn.trans ?_⟩
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> [exact Or.inl h0; exact Or.inr h1],
    by rintro (rfl | rfl) <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩]⟩

/-- The maximum `max_{v ∈ V} α_v` of largest component sizes of `G - N[v]`. -/
noncomputable def maxAlpha {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (alpha G)
theorem maxAlpha_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxAlpha G = Finset.univ.sup (alpha G) := rfl
theorem maxAlpha_eq_sup' {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    maxAlpha G = Finset.univ.sup' Finset.univ_nonempty (alpha G) :=
  (Finset.sup'_eq_sup Finset.univ_nonempty (alpha G)).symm
private lemma exists_alpha_eq_maxAlpha {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, alpha G v = maxAlpha G := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (alpha G)
  exact ⟨v, hv.symm⟩
private lemma maxAlpha_pos_of_ne_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) : 0 < maxAlpha G := by
  have hnot : ∃ u v : V, u ≠ v ∧ ¬G.Adj u v := by
    by_contra h; push Not at h; apply hne; ext u v; exact ⟨fun hadj ↦ hadj.ne, fun h' ↦ h u v h'⟩
  obtain ⟨u, v, huv, hadj⟩ := hnot
  have hv_not : v ∉ closedNhd G u := by rw [mem_closedNhd_iff, not_or]; exact ⟨huv.symm, hadj⟩
  exact lt_of_lt_of_le (alpha_pos_of_nontrivial ⟨v, hv_not⟩)
    (Finset.le_sup (f := alpha G) (Finset.mem_univ u))
private lemma maxAlpha_lt_card {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    maxAlpha G < Fintype.card V := by
  obtain ⟨v, hv⟩ := exists_alpha_eq_maxAlpha G; rw [← hv]; exact alpha_lt_card G v
private lemma pinnacleSetsOfCard_two_nonempty_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (pinnacleSetsOfCard G 2).Nonempty ↔ G ≠ ⊤ := by
  classical
  rw [Finset.Nonempty]; simp only [mem_pinnacleSetsOfCard_iff]
  rw [exists_isPinnacleSet_card_iff_indep_of_connected G hconn (by omega) hn]
  constructor
  · rintro ⟨I, hI_indep, hI_card⟩ htop; rw [htop] at hI_indep
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
    exact hI_indep hu hv huv ((SimpleGraph.top_adj u v).mpr huv)
  · intro hne
    have hnot : ∃ u v : V, u ≠ v ∧ ¬G.Adj u v := by
      by_contra h; push Not at h; apply hne; ext u v; exact ⟨fun hadj ↦ hadj.ne, fun h' ↦ h u v h'⟩
    obtain ⟨u, v, huv, hadj⟩ := hnot
    refine ⟨{u, v}, fun a ha b hb hab hadj' ↦ ?_, Finset.card_pair huv⟩
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact hab rfl | exact hadj hadj' | exact hadj hadj'.symm

/-- When `G` is connected and not complete on `n ≥ 2` vertices, `PinnaclePoset G 2` is a
linear order. -/
@[instance_reducible]
noncomputable def bottomthm2_linearOrder {V : Type*} [Fintype V] (G : SimpleGraph V) :
    LinearOrder (PinnaclePoset G 2) :=
  { PinnaclePoset.instPartialOrder G 2 with
    le_total := fun P Q ↦ by
      have hp1 := P.nth_last_eq_card (by decide : 1 ≤ 2)
      have hq1 := Q.nth_last_eq_card (by decide : 1 ≤ 2)
      change P.nth 1 = Fintype.card V at hp1; change Q.nth 1 = Fintype.card V at hq1
      rcases le_total (P.nth 0) (Q.nth 0) with h | h
      · exact Or.inl fun i ↦ by fin_cases i <;> [exact h; (change P.nth 1 ≤ Q.nth 1; omega)]
      · exact Or.inr fun i ↦ by fin_cases i <;> [exact h; (change Q.nth 1 ≤ P.nth 1; omega)]
    toDecidableLE := by
      classical
      exact fun P Q ↦ inferInstanceAs (Decidable (∀ i : Fin 2, P.nth i ≤ Q.nth i))
    toDecidableEq := PinnaclePoset.instDecidableEq
    max := (· ⊔ ·)
    max_def := fun P Q ↦ by
      have hp1 := P.nth_last_eq_card (by decide : 1 ≤ 2)
      have hq1 := Q.nth_last_eq_card (by decide : 1 ≤ 2)
      change P.nth 1 = Fintype.card V at hp1; change Q.nth 1 = Fintype.card V at hq1
      split_ifs with h
      · apply PinnaclePoset.ext_nth; intro i; rw [sup_nth]; exact max_eq_right (h i)
      · apply PinnaclePoset.ext_nth; intro i; rw [sup_nth]
        have hqp : Q ≤ P := fun j ↦ by
          fin_cases j
          · by_contra hnot; push Not at hnot
            exact h fun k ↦ by
              fin_cases k <;> [exact le_of_lt hnot; (change P.nth 1 ≤ Q.nth 1; omega)]
          · change Q.nth 1 ≤ P.nth 1; omega
        exact max_eq_left (hqp i) }
private lemma bottomthm2_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (Q : PinnaclePoset G 2) : Fintype.card V - maxAlpha G ≤ Q.nth 0 := by
  classical
  rcases Q.isPinnacleSet with ⟨lam, hlam⟩; obtain ⟨P, hle⟩ := otp1 G lam hlam Q.card_eq
  let r₀ := P.root 0
  have hsub : (P.tree 1).verts ⊆ (closedNhd G r₀ : Set V)ᶜ := by
    intro u hu; rw [Set.mem_compl_iff, Finset.mem_coe, mem_closedNhd_iff, not_or]
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro rfl; exact Set.disjoint_left.mp
        (P.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1)) (P.root_mem 0) hu
    · obtain ⟨h, _, hmin, hadj_h⟩ := P.adj_root_spec u ⟨0, hadj.symm⟩
      have hh0 : h = 0 := Fin.ext (by have := hmin 0 hadj.symm; change h.1 ≤ 0 at this; omega)
      subst hh0; exact Set.disjoint_left.mp
        (P.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1)) hadj_h.snd_mem hu
  let H := G.induce (closedNhd G r₀ : Set V)ᶜ
  let D := H.connectedComponentMk ⟨P.root 1, hsub (P.root_mem 1)⟩
  have hT1_sub_D : ∀ u (hu : u ∈ (P.tree 1).verts), ⟨u, hsub hu⟩ ∈ D.supp := fun u hu ↦ by
    obtain ⟨w⟩ := (P.isTree 1).connected ⟨P.root 1, P.root_mem 1⟩ ⟨u, hu⟩
    let emb : (P.tree 1).coe →g H := ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun hadj ↦ hadj.adj_sub⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff D _).mpr
      (SimpleGraph.ConnectedComponent.sound (w.map emb).reachable).symm
  have hT1_le_D : (P.partFinset 1).card ≤ D.supp.ncard := by
    have himg : (P.partFinset 1 : Set V) ⊆ Subtype.val '' D.supp := fun u hu ↦ by
      rw [Finset.mem_coe, P.mem_partFinset_iff] at hu; exact ⟨⟨u, hsub hu⟩, hT1_sub_D u hu, rfl⟩
    exact ((Set.ncard_coe_finset _).symm.trans_le
      (Set.ncard_le_ncard himg (Set.toFinite _))).trans_eq
      (Set.ncard_image_of_injective _ Subtype.val_injective)
  have hD_le : D.supp.ncard ≤ maxAlpha G :=
    le_trans (le_alpha_of_connectedComponent D) (Finset.le_sup (f := alpha G) (Finset.mem_univ r₀))
  have hsum : (P.partFinset 0).card + (P.partFinset 1).card = Fintype.card V := by
    have hs := P.sum_card_partFinset; rw [Fin.sum_univ_two] at hs; exact hs
  have hle0 := hle 0
  rw [show Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} from by decide, Finset.sum_singleton] at hle0
  change (P.partFinset 0).card ≤ Q.nth 0 at hle0; omega

/-- Minimum size-`2` pinnacle set theorem for connected graphs on `n ≥ 2` vertices:
1. `PinnaclePoset G 2` is nonempty iff `G ≠ ⊤`.
2. When `G ≠ ⊤`, `PinnaclePoset G 2` is a linear order whose minimum element is
   `{n - max_v α_v, n}`. -/
theorem bottomthm2 {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    ((pinnacleSetsOfCard G 2).Nonempty ↔ G ≠ ⊤) ∧
      (G ≠ ⊤ →
        Nonempty (LinearOrder (PinnaclePoset G 2)) ∧
          ∃ hmem : {Fintype.card V - maxAlpha G, Fintype.card V} ∈ pinnacleSetsOfCard G 2,
            IsLeast (Set.univ : Set (PinnaclePoset G 2))
              ⟨{Fintype.card V - maxAlpha G, Fintype.card V}, hmem⟩) := by
  have : Nonempty V := hconn.nonempty
  refine ⟨pinnacleSetsOfCard_two_nonempty_iff G hconn hn, fun hne ↦ ?_⟩
  obtain ⟨vstar, hvstar⟩ := exists_alpha_eq_maxAlpha G
  have hpos : 0 < alpha G vstar := hvstar ▸ maxAlpha_pos_of_ne_top hne
  have hne_nhd : ∃ w : V, w ∉ closedNhd G vstar := by
    by_contra hnot; push Not at hnot
    have h0 : alpha G vstar = 0 := Nat.eq_zero_of_le_zero (alpha_le_iff.mpr fun c ↦ by
      have hw := c.nonempty_supp.some.2; rw [Set.mem_compl_iff, Finset.mem_coe] at hw
      exact absurd (hnot c.nonempty_supp.some.1) hw)
    omega
  have hpin := isPinnacleSet_pair_sub_alpha hconn hne_nhd; rw [hvstar] at hpin
  have hlt : Fintype.card V - maxAlpha G < Fintype.card V := by
    have := maxAlpha_pos_of_ne_top hne; have := maxAlpha_lt_card G; omega
  have hmem : {Fintype.card V - maxAlpha G, Fintype.card V} ∈ pinnacleSetsOfCard G 2 :=
    mem_pinnacleSetsOfCard_iff.mpr ⟨hpin, Finset.card_pair hlt.ne⟩
  refine ⟨⟨bottomthm2_linearOrder G⟩, hmem, Set.mem_univ _, fun Q _ i ↦ ?_⟩
  let B : PinnaclePoset G 2 := ⟨{Fintype.card V - maxAlpha G, Fintype.card V}, hmem⟩
  have hB_nth : B.nth = fun j : Fin 2 ↦
      if j = 0 then Fintype.card V - maxAlpha G else Fintype.card V := by
    refine PinnaclePoset.nth_eq_of_strictMono ?_ fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    change ({Fintype.card V - maxAlpha G, Fintype.card V} : Finset ℕ) = _
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨by rintro (rfl | rfl) <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩],
      fun ⟨j, hj⟩ ↦ by subst hj; fin_cases j <;> simp⟩
  change B.nth i ≤ Q.nth i; rw [hB_nth]
  fin_cases i <;> [exact bottomthm2_lower_bound Q;
    exact le_of_eq (Q.nth_last_eq_card (by decide : 1 ≤ 2)).symm]

end BottomThm2

/-! ### 7. Figure 11 Eight-Vertex Example -/

section Fig11Example

/-- Eight-vertex graph with triangles `{0, 1, 2}` and `{5, 6, 7}` joined by path `2—3—4—5`
(`w = 1`, `v = 2`, `u = 3`). -/
def fig11Graph : SimpleGraph (Fin 8) where
  Adj a b :=
    let f : Fin 8 → Fin 8 → Bool := fun x y ↦
      (x == 0 && y == 1) || (x == 0 && y == 2) || (x == 1 && y == 2) ||
      (x == 2 && y == 3) || (x == 3 && y == 4) || (x == 4 && y == 5) ||
      (x == 5 && y == 6) || (x == 5 && y == 7) || (x == 6 && y == 7)
    (f a b || f b a) = true
  symm := ⟨fun _ _ h ↦ (Bool.or_comm _ _).trans h⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩
instance instDecidableRelFig11GraphAdj : DecidableRel fig11Graph.Adj :=
  fun _ _ ↦ by dsimp [fig11Graph]; infer_instance
theorem fig11Graph_connected : fig11Graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
  have r02 : fig11Graph.Reachable 0 2 := (by decide : fig11Graph.Adj 0 2).reachable
  have r04 : fig11Graph.Reachable 0 4 :=
    r02.trans <| (by decide : fig11Graph.Adj 2 3).reachable.trans
      (by decide : fig11Graph.Adj 3 4).reachable
  have r05 : fig11Graph.Reachable 0 5 := r04.trans (by decide : fig11Graph.Adj 4 5).reachable
  fin_cases v <;> first | exact SimpleGraph.Reachable.refl _ |
    exact (by decide : fig11Graph.Adj 0 _).reachable |
    exact r02.trans (by decide : fig11Graph.Adj 2 3).reachable | exact r04 | exact r05 |
    exact r05.trans (by decide : fig11Graph.Adj 5 _).reachable
theorem fig11Graph_ne_top : fig11Graph ≠ ⊤ := fun h ↦ by
  have hadj : fig11Graph.Adj 0 3 := by rw [h]; decide
  revert hadj; decide

/-- Explicit labeling `3, 2, 1, 7, 8, 6, 5, 4` on `fig11Graph` realizing `{3, 8}`. -/
def lamFig11 : VertexLabeling (Fin 8) :=
  let f : Fin 8 → Fin 8 | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 6 | 4 => 7 | 5 => 5 | 6 => 4 | 7 => 3
  let g : Fin 8 → Fin 8 | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 7 | 4 => 6 | 5 => 5 | 6 => 3 | 7 => 4
  ({ toFun := f, invFun := g, left_inv := by decide, right_inv := by decide } :
      Fin 8 ≃ Fin 8).trans (Fin.castOrderIso (by decide : 8 = Fintype.card (Fin 8))).toEquiv
theorem pinnacleSet_lamFig11 : pinnacleSet fig11Graph lamFig11 = {3, 8} := by
  rw [pinnacleSet_def, preimagePinnacleSet_eq_filter]; decide
private lemma fig11_induce_adj {v a b : Fin 8} (ha : a ∉ closedNhd fig11Graph v)
    (hb : b ∉ closedNhd fig11Graph v) (hadj : fig11Graph.Adj a b) :
    (fig11Graph.induce (closedNhd fig11Graph v : Set (Fin 8))ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  (show (fig11Graph.induce (closedNhd fig11Graph v : Set (Fin 8))ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
    hadj).reachable
private lemma le_alpha_of_finset_reachable {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (A : Finset V) (hA_sub : ∀ a ∈ A, a ∉ closedNhd G v) (a₀ : V) (ha₀ : a₀ ∈ A)
    (hreach : ∀ a ∈ A, ∀ ha : a ∉ closedNhd G v,
      (G.induce (closedNhd G v : Set V)ᶜ).Reachable ⟨a₀, hA_sub a₀ ha₀⟩ ⟨a, ha⟩) :
    A.card ≤ alpha G v := by
  let c := (G.induce (closedNhd G v : Set V)ᶜ).connectedComponentMk ⟨a₀, hA_sub a₀ ha₀⟩
  have hsub : (A : Set V) ⊆ Subtype.val '' c.supp := fun a ha ↦
    ⟨⟨a, hA_sub a ha⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c _).mpr
      (SimpleGraph.ConnectedComponent.sound (hreach a ha (hA_sub a ha)).symm), rfl⟩
  exact ((Set.ncard_coe_finset A).symm.trans_le
    (Set.ncard_le_ncard hsub (Set.toFinite _))).trans_eq
    (Set.ncard_image_of_injective _ Subtype.val_injective) |>.trans
    (le_alpha_of_connectedComponent c)
private lemma alpha_le_card_compl_closedNhd {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    alpha G v ≤ Fintype.card V - (closedNhd G v).card := by
  classical
  rw [alpha_le_iff]; intro c
  have hsub : Subtype.val '' c.supp ⊆ ((closedNhd G v)ᶜ : Finset V) :=
    by rintro x ⟨⟨x', hx'⟩, _, rfl⟩; simpa using hx'
  exact ((Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
    (Set.ncard_le_ncard hsub (Set.toFinite _))).trans_eq
    ((Set.ncard_coe_finset _).trans (by rw [Finset.card_compl]))
private lemma fig11_component_le_of_closed {v : Fin 8} {A : Finset (Fin 8)}
    (c : (fig11Graph.induce (closedNhd fig11Graph v : Set (Fin 8))ᶜ).ConnectedComponent)
    (hxA : ∃ x ∈ c.supp, x.1 ∈ A)
    (hclosed : ∀ a ∈ A, ∀ b : Fin 8, fig11Graph.Adj a b → b ∉ closedNhd fig11Graph v → b ∈ A) :
    c.supp.ncard ≤ A.card := by
  rcases hxA with ⟨x, hx, hxA'⟩
  have hsub : Subtype.val '' c.supp ⊆ (A : Set (Fin 8)) := by
    rintro y ⟨y', hy', rfl⟩
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact
      (((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff c y').mp hy').symm)
    suffices ∀ {a b : ↑((closedNhd fig11Graph v : Set (Fin 8))ᶜ)},
        (fig11Graph.induce (closedNhd fig11Graph v : Set (Fin 8))ᶜ).Walk a b →
        a.1 ∈ A → b.1 ∈ A from this w hxA'
    intro a b p ha; induction p with | nil => exact ha | @cons _ m _ hadj _ ih =>
      exact ih (hclosed _ ha _ hadj m.2)
  exact ((Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
    (Set.ncard_le_ncard hsub (Set.toFinite _))).trans_eq (Set.ncard_coe_finset A)
theorem fig11_alpha_u : alpha fig11Graph 3 = 3 := by
  apply le_antisymm
  · rw [alpha_le_iff]; intro c; obtain ⟨⟨x, hx_not⟩, hx⟩ := c.nonempty_supp
    have hsplit : x ∈ ({0, 1} : Finset (Fin 8)) ∨ x ∈ ({5, 6, 7} : Finset (Fin 8)) := by
      rw [Set.mem_compl_iff, Finset.mem_coe, mem_closedNhd_iff] at hx_not
      revert hx_not; fin_cases x <;> decide
    rcases hsplit with hx01 | hx567 <;> exact le_trans
      (fig11_component_le_of_closed c ⟨⟨x, hx_not⟩, hx, by assumption⟩ fun a ha b hab hb ↦ by
        rw [mem_closedNhd_iff] at hb; revert ha hab hb
        fin_cases a <;> fin_cases b <;> decide) (by decide)
  · have hA : ∀ a ∈ ({5, 6, 7} : Finset (Fin 8)), a ∉ closedNhd fig11Graph 3 := fun a ha ↦ by
      rw [mem_closedNhd_iff]; revert ha; fin_cases a <;> decide
    refine (by decide : ({5, 6, 7} : Finset (Fin 8)).card = 3) ▸
      le_alpha_of_finset_reachable fig11Graph 3 {5, 6, 7} hA 5 (by decide) fun a ha ha' ↦ ?_
    fin_cases a <;> first | exact absurd ha (by decide) | exact SimpleGraph.Reachable.refl _ |
      exact fig11_induce_adj (hA 5 (by decide)) ha' (by decide)
theorem fig11_alpha_v : alpha fig11Graph 2 = 4 := by
  apply le_antisymm
  · have hle := alpha_le_card_compl_closedNhd fig11Graph 2
    rw [closedNhd_def, Fintype.card_fin] at hle
    have hc : (insert (2 : Fin 8) (fig11Graph.neighborFinset 2)).card = 4 := by decide
    omega
  · have hA : ∀ a ∈ ({4, 5, 6, 7} : Finset (Fin 8)), a ∉ closedNhd fig11Graph 2 := fun a ha ↦ by
      rw [mem_closedNhd_iff]; revert ha; fin_cases a <;> decide
    refine (by decide : ({4, 5, 6, 7} : Finset (Fin 8)).card = 4) ▸
      le_alpha_of_finset_reachable fig11Graph 2 {4, 5, 6, 7} hA 4 (by decide) fun a ha ha' ↦ ?_
    have r45 := fig11_induce_adj (hA 4 (by decide)) (hA 5 (by decide)) (by decide)
    fin_cases a <;> first | exact absurd ha (by decide) | exact SimpleGraph.Reachable.refl _ |
      exact fig11_induce_adj (hA 4 (by decide)) ha' (by decide) |
      exact r45.trans (fig11_induce_adj (hA 5 (by decide)) ha' (by decide))
theorem fig11_alpha_w : alpha fig11Graph 1 = 5 := by
  apply le_antisymm
  · have hle := alpha_le_card_compl_closedNhd fig11Graph 1
    rw [closedNhd_def, Fintype.card_fin] at hle
    have hc : (insert (1 : Fin 8) (fig11Graph.neighborFinset 1)).card = 3 := by decide
    omega
  · have hA : ∀ a ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)), a ∉ closedNhd fig11Graph 1 := fun a ha ↦ by
      rw [mem_closedNhd_iff]; revert ha; fin_cases a <;> decide
    refine (by decide : ({3, 4, 5, 6, 7} : Finset (Fin 8)).card = 5) ▸
      le_alpha_of_finset_reachable fig11Graph 1 {3, 4, 5, 6, 7} hA 3 (by decide) fun a ha ha' ↦ ?_
    have r34 := fig11_induce_adj (hA 3 (by decide)) (hA 4 (by decide)) (by decide)
    have r45 := fig11_induce_adj (hA 4 (by decide)) (hA 5 (by decide)) (by decide)
    fin_cases a <;> first | exact absurd ha (by decide) | exact SimpleGraph.Reachable.refl _ |
      exact fig11_induce_adj (hA 3 (by decide)) ha' (by decide) |
      exact r34.trans (fig11_induce_adj (hA 4 (by decide)) ha' (by decide)) |
      exact (r34.trans r45).trans (fig11_induce_adj (hA 5 (by decide)) ha' (by decide))
theorem fig11_maxAlpha : maxAlpha fig11Graph = 5 := by
  apply le_antisymm
  · rw [maxAlpha_def, Finset.sup_le_iff]; intro x _
    have hle := alpha_le_card_compl_closedNhd fig11Graph x
    rw [closedNhd_def, Fintype.card_fin] at hle
    have hcard : 3 ≤ (insert x (fig11Graph.neighborFinset x)).card := by fin_cases x <;> decide
    omega
  · rw [← fig11_alpha_w, maxAlpha_def]
    exact Finset.le_sup (f := alpha fig11Graph) (Finset.mem_univ 1)

/-- `{3, 8}` is the minimum element of `PinnaclePoset fig11Graph 2`. -/
theorem isLeast_fig11_3_8 :
    IsLeast (Set.univ : Set (PinnaclePoset fig11Graph 2))
      (PinnaclePoset.ofIsPinnacleSet ⟨lamFig11, pinnacleSet_lamFig11⟩ (by decide)) := by
  obtain ⟨_, hbot_imp⟩ := bottomthm2 fig11Graph fig11Graph_connected (by decide)
  obtain ⟨_, hmem, hleast⟩ := hbot_imp fig11Graph_ne_top
  have heq : (⟨{Fintype.card (Fin 8) - maxAlpha fig11Graph, Fintype.card (Fin 8)}, hmem⟩ :
      PinnaclePoset fig11Graph 2) =
      PinnaclePoset.ofIsPinnacleSet ⟨lamFig11, pinnacleSet_lamFig11⟩ (by decide) :=
    PinnaclePoset.ext (by
      change ({Fintype.card (Fin 8) - maxAlpha fig11Graph,
        Fintype.card (Fin 8)} : Finset ℕ) = {3, 8}
      rw [fig11_maxAlpha, Fintype.card_fin])
  exact heq ▸ hleast
end Fig11Example
end Papers.arxiv_2406_19562
