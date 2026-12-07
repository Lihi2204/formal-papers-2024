module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Grace Wisdom, "Leaky
   forcing and resilience of Cartesian products of $K_n$", arXiv:2411.03178v1,
   https://arxiv.org/abs/2411.03178v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.DirectProduct

import Papers.arxiv_2411_03178.ColumnExtensions
import Papers.arxiv_2411_03178.PathProducts
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# TikZ Witnesses, Odd-$n$ Counterexamples, and Non-$2$-Resilience of $K_n \times P_t$

TikZ figure verifications for $K_4 \times P_6$, $K_4 \times P_7$, and $K_5 \times P_8$, odd-$n$
construction counterexamples at $n = 3$, and the non-$2$-resilience conjecture for
$K_n \times P_t$ together with unconditional infinite families at $n = 2$ and $n = 3$ and the
complete analysis of the $K_4 \times P_6$ leak diagram, formalized under standard Lean axioms from
Rebekah Herrman and Grace Wisdom, *Leaky forcing and resilience of Cartesian products of $K_n$*.

## Main declarations

- **Odd-$n$ construction counterexamples & TikZ figures**:
  `Papers.arxiv_2411_03178.subcaseOneTwoK3P6Set`,
  `Papers.arxiv_2411_03178.not_isZeroForcingSet_subcaseOneTwoK3P6Set`,
  `Papers.arxiv_2411_03178.not_isLeakyForcingSet_one_subcaseOneTwoK3P6Set`,
  `Papers.arxiv_2411_03178.subcaseOneTwoK3P4Set`,
  `Papers.arxiv_2411_03178.isZeroForcingSet_subcaseOneTwoK3P4Set`,
  `Papers.arxiv_2411_03178.not_isLeakyForcingSet_one_subcaseOneTwoK3P4Set`,
  `Papers.arxiv_2411_03178.figOneBlueSet`,
  `Papers.arxiv_2411_03178.isLeakyForcingSet_one_figOneBlueSet`,
  `Papers.arxiv_2411_03178.figTwoBlueSet`,
  `Papers.arxiv_2411_03178.isLeakyForcingSet_one_figTwoBlueSet`,
  `Papers.arxiv_2411_03178.figFourBlueSet`, and
  `Papers.arxiv_2411_03178.isLeakyForcingSet_one_figFourBlueSet`.
- **Non-$2$-resilience conjecture, unconditional families, and leak diagram**:
  `Papers.arxiv_2411_03178.CompleteTensorPathNotTwoResilientConjecture`,
  `Papers.arxiv_2411_03178.isLeakyResilient_two_complete_tensor_path_of_le_one`,
  `Papers.arxiv_2411_03178.not_isLeakyResilient_two_complete_two_tensor_path`,
  `Papers.arxiv_2411_03178.le_leakyForcingNumber_two_complete_three_tensor_path`,
  `Papers.arxiv_2411_03178.not_isLeakyResilient_two_complete_three_tensor_path`,
  `Papers.arxiv_2411_03178.completeTensorPathNotTwoResilientConjecture_iff_four_le`,
  `Papers.arxiv_2411_03178.figThreeRedLeaks`,
  `Papers.arxiv_2411_03178.leakyForcingStep_figThreeRedLeaks_figOneBlueSet`,
  `Papers.arxiv_2411_03178.leakyForcingClosure_figThreeRedLeaks_figOneBlueSet`,
  `Papers.arxiv_2411_03178.figOneStallLeaks`, and
  `Papers.arxiv_2411_03178.not_isLeakyForcingSet_two_figOneBlueSet`.

## Source correspondence

Corresponds to `LeakyForcing.tex`:
- The $K_4 \times P_6$, $K_4 \times P_7$, and $K_5 \times P_8$ TikZ diagrams and the
  odd-$n$ construction in Theorem 2.1.
- The $K_4 \times P_6$ two-leak diagram and the non-$2$-resilience
  conjecture for $K_n \times P_t$.

## Formalization Notes

1. In `LeakyForcing.tex`, the Subcase 1.1/1.2 union formulas inside
   Theorem 2.1 have overlapping column index ranges, and even under the intended
   disjoint column assignment for odd $n = 3$, column $3$ omits row $1 = n - 2$ needed by Proof
   Subcase 1.2.1, failing zero forcing on $K_3 \times P_6$
   (`not_isZeroForcingSet_subcaseOneTwoK3P6Set`) and $1$-leaky forcing at leak `(0, 3)` on
   $K_3 \times P_4$ (`not_isLeakyForcingSet_one_subcaseOneTwoK3P4Set`); `pathCompleteEvenSet`
   covers all $n \ge 3$.
2. In the $K_4 \times P_6$ two-leak diagram, the depicted red leaks
   `{(1, 0), (2, 5)}` (`figThreeRedLeaks` in $0$-based `(y, x)` coords) restrict round 1 to
   `{(3, 1), (0, 4)}` (`leakyForcingStep_figThreeRedLeaks_figOneBlueSet`) yet continue in later
   rounds to color all $24$ vertices (`leakyForcingClosure_figThreeRedLeaks_figOneBlueSet`);
   placing the two leaks at `{(0, 0), (3, 5)}` (`figOneStallLeaks`) stalls `figOneBlueSet`
   immediately (`not_isLeakyForcingSet_two_figOneBlueSet`).
-/

public section

namespace Papers.arxiv_2411_03178

open PaperLib.SimpleGraph

/-! ### 1. Odd-$n$ Counterexamples and TikZ Witnesses ($K_4 \times P_6$, $K_4 \times P_7$) -/

section PathCompleteFigures

private lemma ncard_set_eq_sum_col {n t : ℕ} (S : Set (Fin n × Fin t)) :
    S.ncard = ∑ c : Fin t, ({i : Fin n | (i, c) ∈ S}).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card',
    show S.toFinset = Finset.univ.filter (fun p : Fin n × Fin t ↦ p ∈ S) by ext; simp,
    Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card', show ({i : Fin n | (i, c) ∈ S}).toFinset =
    Finset.univ.filter (fun i : Fin n ↦ (i, c) ∈ S) by ext; simp, Finset.card_filter]

private def prodList (n t : ℕ) : List (Fin n × Fin t) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange t).map (i, ·)

private lemma mem_prodList {n t : ℕ} (p : Fin n × Fin t) : p ∈ prodList n t := by simp [prodList]

private def ktAdjBool {n t : ℕ} (u v : Fin n × Fin t) : Bool :=
  decide (u.1 ≠ v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))

private lemma ktAdjBool_eq_true {n t : ℕ} (u v : Fin n × Fin t) : ktAdjBool u v = true ↔
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)).Adj u v := by
  simp [ktAdjBool, SimpleGraph.tensorProd_adj, SimpleGraph.pathGraph_adj]

private def zeroForcesBool {V : Type*} [DecidableEq V] (allV : List V)
    (adj : V → V → Bool) (C : Finset V) (u v : V) : Bool :=
  decide (u ∈ C ∧ v ∉ C ∧ adj u v = true) &&
    allV.all fun w ↦ !adj u w || decide (w ∈ C) || decide (w = v)

private lemma zeroForcesBool_eq_true {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (allV : List V) (hallV : ∀ v : V, v ∈ allV) (adj : V → V → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v) {C : Finset V} {u v : V}
    (h : zeroForcesBool allV adj C u v = true) : G.ZeroForces (C : Set V) u v := by
  simp only [zeroForcesBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff] at h
  refine ⟨h.1.1, h.1.2.1, (hadj u v).mp h.1.2.2, fun w haw hwC ↦ ?_⟩
  rcases h.2 w (hallV w) with (hnot | hw) | hweq <;>
    first | exact absurd ((hadj u w).mpr haw) hnot | exact absurd hw hwC | exact hweq

private def isForcingSeqBool {V : Type*} [DecidableEq V] (allV : List V) (adj : V → V → Bool) :
    Finset V → List (V × V) → Bool
  | _, [] => true
  | C, (u, v) :: rest =>
      zeroForcesBool allV adj C u v && isForcingSeqBool allV adj (insert v C) rest

private lemma isForcingSeq_of_isForcingSeqBool {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (allV : List V) (hallV : ∀ v : V, v ∈ allV) (adj : V → V → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v) {B : Finset V} {M : List (V × V)}
    (h : isForcingSeqBool allV adj B M = true) : G.IsForcingSeq (B : Set V) M := by
  induction M generalizing B with
  | nil => exact G.isForcingSeq_nil (B : Set V)
  | cons p rest ih =>
    rcases p with ⟨u, v⟩; simp only [isForcingSeqBool, Bool.and_eq_true] at h
    have hzf := zeroForcesBool_eq_true allV hallV adj hadj h.1
    have htail := ih h.2; rw [Finset.coe_insert] at htail
    rw [SimpleGraph.isForcingSeq_iff]; intro i; cases i using Fin.cases with
    | zero => simpa using hzf
    | succ j =>
      have hpref : SimpleGraph.forcingPrefix (B : Set V) ((u, v) :: rest) (j.1 + 1) =
          SimpleGraph.forcingPrefix (insert v (B : Set V)) rest j.1 := by
        ext w; simp [SimpleGraph.mem_forcingPrefix, List.take_succ_cons, or_assoc, or_left_comm]
      simpa [hpref] using (G.isForcingSeq_iff _ _).mp htail j

private def hasTwoForcersBool {V : Type*} [DecidableEq V]
    (Ms : List (List (V × V))) (v : V) : Bool :=
  let fs := (Ms.flatMap fun M ↦ M.filter fun p ↦ p.2 == v).map Prod.fst
  fs.any fun x ↦ fs.any fun y ↦ x != y

private lemma isLeakyForcingSet_one_of_list_cert {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (allV : List V) (hallV : ∀ v : V, v ∈ allV) (adj : V → V → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v) (B : Finset V) (Ms : List (List (V × V)))
    (hMs : Ms.all (isForcingSeqBool allV adj B) = true)
    (hcov : allV.all (fun v ↦ decide (v ∈ B) || hasTwoForcersBool Ms v) = true) :
    IsLeakyForcingSet G 1 (B : Set V) := by
  refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun v hvB ↦ ?_
  have hc := (List.all_eq_true.mp hcov) v (hallV v)
  simp only [Bool.or_eq_true, decide_eq_true_eq, show v ∉ B from by simpa using hvB,
    false_or, hasTwoForcersBool, List.any_eq_true, bne_iff_ne] at hc
  obtain ⟨x, hxfs, y, hyfs, hxy⟩ := hc
  simp only [List.mem_map, List.mem_flatMap, List.mem_filter, beq_iff_eq] at hxfs hyfs
  obtain ⟨⟨px1, px2⟩, ⟨M₁, hM₁, hpx, rfl⟩, rfl⟩ := hxfs
  obtain ⟨⟨py1, py2⟩, ⟨M₂, hM₂, hpy, rfl⟩, rfl⟩ := hyfs
  exact ⟨px1, py1, hxy,
    ⟨M₁, isForcingSeq_of_isForcingSeqBool allV hallV adj hadj
      (List.all_eq_true.mp hMs M₁ hM₁), hpx⟩,
    ⟨M₂, isForcingSeq_of_isForcingSeqBool allV hallV adj hadj
      (List.all_eq_true.mp hMs M₂ hM₂), hpy⟩⟩

private lemma isStalled_of_bool {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (allV : List V) (hallV : ∀ v : V, v ∈ allV) (adj : V → V → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v) (Llist Clist : List V)
    (h : Clist.all (fun u ↦ Llist.elem u ||
      allV.all (fun v ↦ Clist.elem v || !adj u v ||
        allV.any fun w ↦ !(Clist.elem w) && adj u w && decide (w ≠ v))) = true) :
    leakyForcingStep G {p | p ∈ Llist} {p | p ∈ Clist} = {p | p ∈ Clist} := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (subset_leakyForcingStep G _ _)
  rcases (mem_leakyForcingStep G _ _ v).mp hv with hvC | ⟨u, huL, huC, hvC, hadj', huniq⟩
  · exact hvC
  · exfalso; have huc := List.all_eq_true.mp h u huC
    simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq,
      show u ∉ Llist from huL, false_or, List.all_eq_true] at huc
    have hvc := huc v (hallV v)
    simp only [decide_eq_true_eq, show v ∉ Clist from hvC, false_or, Bool.not_eq_true',
      Bool.eq_false_iff, List.any_eq_true, Bool.and_eq_true, ne_eq] at hvc
    rcases hvc with (hbad | hbad)
    · exact hbad ((hadj u v).mpr hadj')
    · obtain ⟨w, _, ⟨hwC, hwa⟩, hwv⟩ := hbad; exact hwv (huniq w ((hadj u w).mp hwa) hwC)

/-- The literal odd-$n$ construction on $K_3 \times P_6$ (`{(2,0), (1,1), (1,2), (2,3), (1,4),
(0,5)}`), where every union term in the source formula is disjoint and has exact cardinality
$6 = (3 - 2) \cdot 6$. -/
def subcaseOneTwoK3P6Set : Set (Fin 3 × Fin 6) :=
  {(2, 0), (1, 1), (1, 2), (2, 3), (1, 4), (0, 5)}

lemma subcaseOneTwoK3P6Set_def :
    subcaseOneTwoK3P6Set = {(2, 0), (1, 1), (1, 2), (2, 3), (1, 4), (0, 5)} := by rfl

private def subcaseOneTwoK3P6Finset : Finset (Fin 3 × Fin 6) :=
  {(2, 0), (1, 1), (1, 2), (2, 3), (1, 4), (0, 5)}

private lemma coe_subcaseOneTwoK3P6Finset :
    (subcaseOneTwoK3P6Finset : Set (Fin 3 × Fin 6)) = subcaseOneTwoK3P6Set := by
  ext p; simp [subcaseOneTwoK3P6Finset, subcaseOneTwoK3P6Set]

/-- Cardinality of `subcaseOneTwoK3P6Set` is `6`. -/
theorem ncard_subcaseOneTwoK3P6Set : subcaseOneTwoK3P6Set.ncard = 6 := by
  rw [← coe_subcaseOneTwoK3P6Finset, Set.ncard_coe_finset]; decide

/-- `subcaseOneTwoK3P6Set` fails even to be a standard zero forcing set of $K_3 \times P_6$,
stalling at `8` colored vertices after `(2, 0) → (0, 1)` and `(0, 5) → (2, 4)`. -/
theorem not_isZeroForcingSet_subcaseOneTwoK3P6Set :
    ¬ ((⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph 6)).IsZeroForcingSet
      subcaseOneTwoK3P6Set := by
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph 6)
  intro hzf
  have h0 : IsLeakyForcingSet G 0 subcaseOneTwoK3P6Set :=
    isLeakyForcingSet_zero_iff.mpr hzf
  have hcl := h0 ∅ Set.finite_empty (by simp)
  let Clist : List (Fin 3 × Fin 6) :=
    [(2, 0), (0, 1), (1, 1), (1, 2), (2, 3), (1, 4), (2, 4), (0, 5)]
  have hsub : subcaseOneTwoK3P6Set ⊆ {p | p ∈ Clist} := fun p hp ↦ by
    simp only [subcaseOneTwoK3P6Set, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Clist]
  have hfix := isStalled_of_bool (prodList 3 6) mem_prodList ktAdjBool ktAdjBool_eq_true
    [] Clist (by decide)
  rw [show ({p : Fin 3 × Fin 6 | p ∈ ([] : List _)} : Set _) = ∅ by ext; simp] at hfix
  have hsub_cl := leakyForcingClosure_le_of_leakyForcingStep_eq hsub hfix
  rw [hcl] at hsub_cl; exact (by decide : (1, 0) ∉ Clist) (hsub_cl (Set.mem_univ _))

/-- `subcaseOneTwoK3P6Set` is consequently not a `1`-leaky forcing set of $K_3 \times P_6$. -/
theorem not_isLeakyForcingSet_one_subcaseOneTwoK3P6Set :
    ¬ IsLeakyForcingSet ((⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph 6)) 1
      subcaseOneTwoK3P6Set := fun h ↦
  not_isZeroForcingSet_subcaseOneTwoK3P6Set
    (isLeakyForcingSet_zero_iff.mp (h.anti_leaks (Nat.zero_le 1)))

/-- The odd-$n$ construction on $K_3 \times P_4$ (`{(2,0), (1,1), (1,2), (0,3)}`), which is a zero
forcing set of size `4` yet fails at leak `(0, 3)`. -/
def subcaseOneTwoK3P4Set : Set (Fin 3 × Fin 4) := {(2, 0), (1, 1), (1, 2), (0, 3)}

lemma subcaseOneTwoK3P4Set_def :
    subcaseOneTwoK3P4Set = {(2, 0), (1, 1), (1, 2), (0, 3)} := by rfl

private def subcaseOneTwoK3P4Finset : Finset (Fin 3 × Fin 4) := {(2, 0), (1, 1), (1, 2), (0, 3)}
private lemma coe_subcaseOneTwoK3P4Finset :
    (subcaseOneTwoK3P4Finset : Set (Fin 3 × Fin 4)) = subcaseOneTwoK3P4Set := by
  ext p; simp [subcaseOneTwoK3P4Finset, subcaseOneTwoK3P4Set]

/-- Cardinality of `subcaseOneTwoK3P4Set` is `4`. -/
theorem ncard_subcaseOneTwoK3P4Set : subcaseOneTwoK3P4Set.ncard = 4 := by
  rw [← coe_subcaseOneTwoK3P4Finset, Set.ncard_coe_finset]; decide

/-- `subcaseOneTwoK3P4Set` is a standard zero forcing set of $K_3 \times P_4$. -/
theorem isZeroForcingSet_subcaseOneTwoK3P4Set :
    ((⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph 4)).IsZeroForcingSet
      subcaseOneTwoK3P4Set := by
  let M : List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4)) :=
    [((2, 0), (0, 1)), ((0, 3), (2, 2)), ((0, 1), (1, 0)), ((1, 0), (2, 1)),
     ((1, 2), (2, 3)), ((2, 2), (1, 3)), ((2, 3), (0, 2)), ((2, 1), (0, 0))]
  have hseq : ((⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph 4)).IsForcingSeq
      subcaseOneTwoK3P4Set M := by
    rw [← coe_subcaseOneTwoK3P4Finset]
    exact isForcingSeq_of_isForcingSeqBool (prodList 3 4) mem_prodList ktAdjBool
      ktAdjBool_eq_true (by decide)
  refine SimpleGraph.isZeroForcingSet_of_isForcingSeq hseq (Set.eq_univ_iff_forall.mpr fun v ↦ ?_)
  fin_cases v <;> simp [subcaseOneTwoK3P4Set, M]

/-- `subcaseOneTwoK3P4Set` fails to be a `1`-leaky forcing set of $K_3 \times P_4$ at the single
leak `{(0, 3)}`. -/
theorem not_isLeakyForcingSet_one_subcaseOneTwoK3P4Set :
    ¬ IsLeakyForcingSet ((⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph 4)) 1
      subcaseOneTwoK3P4Set := by
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph 4)
  intro h; have hcl := h {(0, 3)} (Set.finite_singleton _) (by simp)
  let Clist : List (Fin 3 × Fin 4) := [(2, 0), (1, 1), (1, 2), (0, 3), (0, 1)]
  have hsub : subcaseOneTwoK3P4Set ⊆ {p | p ∈ Clist} := fun p hp ↦ by
    simp only [subcaseOneTwoK3P4Set, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [Clist]
  have hfix := isStalled_of_bool (prodList 3 4) mem_prodList ktAdjBool ktAdjBool_eq_true
    [(0, 3)] Clist (by decide)
  rw [show ({p : Fin 3 × Fin 4 | p ∈ ([(0, 3)] : List _)} : Set _) = {(0, 3)} by ext; simp] at hfix
  have hsub_cl := leakyForcingClosure_le_of_leakyForcingStep_eq hsub hfix
  rw [hcl] at hsub_cl; exact (by decide : (2, 2) ∉ Clist) (hsub_cl (Set.mem_univ _))

private def figOneBlueList : List (Fin 4 × Fin 6) :=
  [(0, 0), (1, 0), (1, 1), (2, 1), (1, 2), (2, 2), (0, 3), (3, 3), (1, 4), (2, 4), (2, 5), (3, 5)]

/-- The 12-vertex $1$-leaky forcing set of $K_4 \times P_6$ shown in the TikZ diagram of
$K_4 \times P_6$, indexed by `(y, x)` for TikZ vertical coordinate `y` and column `x`. -/
def figOneBlueSet : Set (Fin 4 × Fin 6) :=
  {(0, 0), (1, 0), (1, 1), (2, 1), (1, 2), (2, 2), (0, 3), (3, 3), (1, 4), (2, 4), (2, 5), (3, 5)}

lemma figOneBlueSet_def : figOneBlueSet =
    {(0, 0), (1, 0), (1, 1), (2, 1), (1, 2), (2, 2), (0, 3), (3, 3),
     (1, 4), (2, 4), (2, 5), (3, 5)} := by rfl

private lemma figOneBlueSet_eq_list : figOneBlueSet = {p | p ∈ figOneBlueList} := by
  ext p; simp [figOneBlueSet, figOneBlueList]
private lemma coe_figOneBlueList :
    (figOneBlueList.toFinset : Set (Fin 4 × Fin 6)) = figOneBlueSet := by
  ext p; simp [figOneBlueSet, figOneBlueList]

/-- Cardinality of `figOneBlueSet` is `12`. -/
theorem ncard_figOneBlueSet : figOneBlueSet.ncard = 12 := by
  rw [← coe_figOneBlueList, Set.ncard_coe_finset]; decide

private def figOneSeq1 : List ((Fin 4 × Fin 6) × (Fin 4 × Fin 6)) :=
  [((0, 0), (3, 1)), ((1, 0), (0, 1)), ((1, 2), (2, 3)), ((1, 4), (0, 5)), ((0, 5), (3, 4)),
   ((0, 3), (3, 2)), ((2, 2), (1, 3)), ((2, 4), (1, 5)), ((1, 5), (0, 4)), ((1, 3), (0, 2)),
   ((2, 1), (3, 0)), ((0, 1), (2, 0))]
private def figOneSeq2 : List ((Fin 4 × Fin 6) × (Fin 4 × Fin 6)) :=
  [((3, 5), (0, 4)), ((3, 3), (0, 2)), ((2, 5), (3, 4)), ((0, 3), (3, 2)), ((2, 1), (3, 0)),
   ((3, 0), (0, 1)), ((1, 1), (2, 0)), ((2, 0), (3, 1)), ((2, 2), (1, 3)), ((0, 2), (2, 3)),
   ((0, 4), (1, 5)), ((3, 4), (0, 5))]
private def figOneSeq3 : List ((Fin 4 × Fin 6) × (Fin 4 × Fin 6)) :=
  [((3, 5), (0, 4)), ((2, 5), (3, 4)), ((0, 0), (3, 1)), ((1, 0), (0, 1)), ((3, 3), (0, 2)),
   ((3, 1), (2, 0)), ((1, 2), (2, 3)), ((2, 3), (3, 2)), ((1, 1), (3, 0)), ((0, 2), (1, 3)),
   ((0, 4), (1, 5)), ((2, 4), (0, 5))]

/-- `figOneBlueSet` is a $1$-leaky forcing set of $K_4 \times P_6$. -/
theorem isLeakyForcingSet_one_figOneBlueSet :
    IsLeakyForcingSet ((⊤ : SimpleGraph (Fin 4)).tensorProd (SimpleGraph.pathGraph 6)) 1
      figOneBlueSet := by
  rw [← coe_figOneBlueList]
  exact isLeakyForcingSet_one_of_list_cert (prodList 4 6) mem_prodList ktAdjBool ktAdjBool_eq_true
    figOneBlueList.toFinset [figOneSeq1, figOneSeq2, figOneSeq3] (by decide) (by decide)

/-- The 16-vertex $1$-leaky forcing set of $K_4 \times P_7$ obtained from `figOneBlueSet` by
coloring all vertices in the final column. -/
def figTwoBlueSet : Set (Fin 4 × Fin 7) :=
  {p | if hp : p.2.val < 6 then (p.1, ⟨p.2.val, hp⟩) ∈ figOneBlueSet else True}

lemma figTwoBlueSet_def : figTwoBlueSet =
    {p | if hp : p.2.val < 6 then (p.1, ⟨p.2.val, hp⟩) ∈ figOneBlueSet else True} := by rfl

private lemma figTwoBlueSet_eq_union :
    let U : Set (Fin 4 × Fin 7) := {p | p.2.val < 6}
    let e := inducePathPrefixIso 4 6 7 (by omega)
    (Subtype.val '' (e.symm '' figOneBlueSet)) ∪ Uᶜ = figTwoBlueSet := by
  ext ⟨r, c⟩; dsimp [figTwoBlueSet]
  by_cases hc : c.val < 6
  · simp only [Set.mem_union, Set.mem_image, Subtype.exists, Set.mem_compl_iff,
      Set.mem_ofPred_eq, hc, not_true_eq_false, or_false, ↓reduceDIte]
    refine ⟨?_, fun h ↦
      ⟨(r, c), hc, ⟨(r, ⟨c.val, hc⟩), h, by simp⟩, rfl⟩⟩
    rintro ⟨p, hp, ⟨q, hq, hqp⟩, rfl⟩
    have he := congrArg (inducePathPrefixIso 4 6 7 (by omega)) hqp
    rw [RelIso.apply_symm_apply] at he; rw [he] at hq; simpa using hq
  · simp [hc]

/-- Cardinality of `figTwoBlueSet` is `16`. -/
theorem ncard_figTwoBlueSet : figTwoBlueSet.ncard = 16 := by
  let U : Set (Fin 4 × Fin 7) := {p | p.2.val < 6}
  rw [← figTwoBlueSet_eq_union,
    ncard_union_compl_of_induce_iso U (inducePathPrefixIso 4 6 7 (by omega))
      figOneBlueSet, ncard_figOneBlueSet]
  have hUc : Uᶜ = (fun r : Fin 4 ↦ (r, (6 : Fin 7))) '' Set.univ := by
    ext ⟨r, c⟩; have hlt := c.isLt
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, U, not_lt, Set.mem_image, Set.mem_univ,
      true_and]
    exact ⟨fun hc ↦ ⟨r, Prod.ext rfl (Fin.ext (by simp; omega))⟩,
      fun ⟨_, h⟩ ↦ (congrArg (fun x : Fin 4 × Fin 7 ↦ x.2.val) h).symm ▸ (by simp)⟩
  rw [hUc, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Set.ncard_univ,
    Nat.card_fin]

/-- `figTwoBlueSet` is a $1$-leaky forcing set of $K_4 \times P_7$. -/
theorem isLeakyForcingSet_one_figTwoBlueSet :
    IsLeakyForcingSet ((⊤ : SimpleGraph (Fin 4)).tensorProd (SimpleGraph.pathGraph 7)) 1
      figTwoBlueSet := by
  rw [← figTwoBlueSet_eq_union]
  exact isLeakyForcingSet_union_compl_of_induce_iso _
    (inducePathPrefixIso 4 6 7 (by omega)) isLeakyForcingSet_one_figOneBlueSet

/-- The 24-vertex $1$-leaky forcing set of $K_5 \times P_8$ shown in the TikZ diagram of
$K_5 \times P_8$, indexed by `(y, x)` for TikZ vertical coordinate `y` and column `x`. -/
def figFourBlueSet : Set (Fin 5 × Fin 8) :=
  {(0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2), (0, 3), (3, 3), (4, 3),
   (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (4, 5), (1, 6), (2, 6), (3, 6), (2, 7), (3, 7), (4, 7)}

lemma figFourBlueSet_def : figFourBlueSet =
    {(0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2),
     (0, 3), (3, 3), (4, 3), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (4, 5),
     (1, 6), (2, 6), (3, 6), (2, 7), (3, 7), (4, 7)} := by rfl

private def figFourBlueFinset : Finset (Fin 5 × Fin 8) :=
  {(0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2), (0, 3), (3, 3), (4, 3),
   (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (4, 5), (1, 6), (2, 6), (3, 6), (2, 7), (3, 7), (4, 7)}
private lemma coe_figFourBlueFinset :
    (figFourBlueFinset : Set (Fin 5 × Fin 8)) = figFourBlueSet := by
  ext p; simp [figFourBlueFinset, figFourBlueSet]

/-- Cardinality of `figFourBlueSet` is `24`. -/
theorem ncard_figFourBlueSet : figFourBlueSet.ncard = 24 := by
  rw [← coe_figFourBlueFinset, Set.ncard_coe_finset]; decide

private def figFourSeq1 : List ((Fin 5 × Fin 8) × (Fin 5 × Fin 8)) :=
  [((0, 0), (4, 1)), ((1, 0), (0, 1)), ((1, 2), (2, 3)), ((2, 2), (1, 3)), ((2, 4), (3, 5)),
   ((1, 4), (2, 5)), ((1, 6), (0, 7)), ((0, 7), (4, 6)), ((0, 5), (4, 4)), ((0, 3), (4, 2)),
   ((2, 6), (1, 7)), ((1, 7), (0, 6)), ((1, 5), (0, 4)), ((1, 3), (0, 2)), ((3, 1), (4, 0)),
   ((0, 1), (3, 0))]
private def figFourSeq2 : List ((Fin 5 × Fin 8) × (Fin 5 × Fin 8)) :=
  [((4, 7), (0, 6)), ((3, 7), (4, 6)), ((4, 5), (0, 4)), ((4, 3), (0, 2)), ((1, 5), (4, 4)),
   ((3, 3), (4, 2)), ((3, 1), (4, 0)), ((2, 1), (3, 0)), ((4, 0), (0, 1)), ((3, 0), (4, 1)),
   ((1, 2), (2, 3)), ((4, 2), (1, 3)), ((3, 4), (2, 5)), ((1, 4), (3, 5)), ((0, 6), (1, 7)),
   ((2, 6), (0, 7))]
private def figFourSeq3 : List ((Fin 5 × Fin 8) × (Fin 5 × Fin 8)) :=
  [((4, 7), (0, 6)), ((2, 7), (4, 6)), ((0, 0), (4, 1)), ((2, 0), (0, 1)), ((4, 5), (0, 4)),
   ((2, 2), (1, 3)), ((3, 2), (2, 3)), ((3, 4), (2, 5)), ((2, 5), (4, 4)), ((0, 4), (3, 5)),
   ((0, 6), (1, 7)), ((4, 6), (0, 7)), ((0, 3), (4, 2)), ((2, 3), (0, 2)), ((4, 1), (3, 0)),
   ((2, 1), (4, 0))]

/-- `figFourBlueSet` is a $1$-leaky forcing set of $K_5 \times P_8$. -/
theorem isLeakyForcingSet_one_figFourBlueSet :
    IsLeakyForcingSet ((⊤ : SimpleGraph (Fin 5)).tensorProd (SimpleGraph.pathGraph 8)) 1
      figFourBlueSet := by
  rw [← coe_figFourBlueFinset]
  exact isLeakyForcingSet_one_of_list_cert (prodList 5 8) mem_prodList ktAdjBool ktAdjBool_eq_true
    figFourBlueFinset [figFourSeq1, figFourSeq2, figFourSeq3] (by decide) (by decide)

end PathCompleteFigures

/-! ### 2. Conjecture on Non-$2$-Resilience of $K_n \times P_t$ and Infinite Families -/

section PathCompleteTwoResilience

/-- Open conjecture of Herrman and Wisdom: for all nontrivial complete and path factors (`2 ≤ n`
and `2 ≤ t`), $K_n \times P_t$ is not $2$-resilient. -/
def CompleteTensorPathNotTwoResilientConjecture : Prop :=
  ∀ ⦃n t : ℕ⦄, 2 ≤ n → 2 ≤ t →
    ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 2

lemma completeTensorPathNotTwoResilientConjecture_def :
    CompleteTensorPathNotTwoResilientConjecture =
      (∀ ⦃n t : ℕ⦄, 2 ≤ n → 2 ≤ t →
        ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 2) := by
  rfl

@[simp, grind =]
lemma completeTensorPathNotTwoResilientConjecture_iff :
    CompleteTensorPathNotTwoResilientConjecture ↔
      ∀ ⦃n t : ℕ⦄, 2 ≤ n → 2 ≤ t →
        ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 2 := by
  rfl

/-- Domain-sharpness witness: whenever `n ≤ 1` or `t ≤ 1`, $K_n \times P_t$ is edgeless and hence
$2$-resilient. -/
theorem isLeakyResilient_two_complete_tensor_path_of_le_one {n t : ℕ} (h : n ≤ 1 ∨ t ≤ 1) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 2 := by
  rw [complete_tensor_path_eq_bot_of_le_one h]
  exact isLeakyResilient_bot 2

/-- Unconditional infinite family (`n = 2`, `2 ≤ t`): $K_2 \times P_t$ is never $2$-resilient. -/
theorem not_isLeakyResilient_two_complete_two_tensor_path {t : ℕ} (ht : 2 ≤ t) :
    ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.pathGraph t)) 2 := by
  rw [isLeakyResilient_iff,
    leakyForcingNumber_top_fin_two_tensorProd_pathGraph_of_two_le (by omega) le_rfl,
    zeroForcingNumber_top_fin_two_tensorProd_pathGraph (by omega)]
  omega

/-- For every `2 ≤ t`, every $2$-leaky forcing set of $K_3 \times P_t$ contains all `6` end-column
vertices and at least `1` vertex in each of the `t - 2` interior columns, giving
$t + 4 \le Z_{(2)}(K_3 \times P_t)$. -/
theorem le_leakyForcingNumber_two_complete_three_tensor_path {t : ℕ} (ht : 2 ≤ t) : t + 4 ≤
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph t)) 2 := by
  classical
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph t)
  refine le_leakyForcingNumber_iff.mpr fun B hB ↦ ?_
  have hdeg_end : ∀ (i : Fin 3) (c : Fin t), c.val = 0 ∨ c.val = t - 1 → G.degree (i, c) ≤ 2 := by
    intro i c hc; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let c' : Fin t := ⟨if c.val = 0 then 1 else t - 2, by split_ifs <;> omega⟩
    let S : Finset (Fin 3 × Fin t) :=
      (Finset.univ.erase i).map ⟨fun j ↦ (j, c'), fun a b h ↦ (Prod.mk.inj h).1⟩
    have hsub : G.neighborFinset (i, c) ⊆ S := by
      rintro ⟨j, d⟩ hmem
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.tensorProd_adj, SimpleGraph.top_adj,
        SimpleGraph.pathGraph_adj] at hmem
      have hd_adj : c.val + 1 = d.val ∨ d.val + 1 = c.val := hmem.2
      have hdval : d.val = c'.val := by
        rcases hc with h0 | hlast
        · simp only [c', h0, ↓reduceIte]; omega
        · have hne : c.val ≠ 0 := by omega
          simp only [c', hne, ↓reduceIte]; omega
      refine Finset.mem_map.mpr ⟨j, Finset.mem_erase.mpr ⟨hmem.1.symm, Finset.mem_univ _⟩,
        Prod.ext rfl (Fin.ext hdval.symm)⟩
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hzf : G.IsZeroForcingSet B :=
    isLeakyForcingSet_zero_iff.mp (hB.anti_leaks (Nat.zero_le 2))
  let colB : Fin t → ℕ := fun c ↦ ({i : Fin 3 | (i, c) ∈ B}).ncard
  have hcol_ge1 : ∀ c : Fin t, 1 ≤ colB c := fun c ↦ by
    have huncol := ncard_uncolored_fiber_le_two 3 (SimpleGraph.pathGraph t) hzf c
    have hdisj : Disjoint {i : Fin 3 | (i, c) ∈ B} {i : Fin 3 | (i, c) ∉ B} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
    have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [show {i : Fin 3 | (i, c) ∈ B} ∪ {i : Fin 3 | (i, c) ∉ B} = Set.univ by ext i; simp [em],
      Set.ncard_univ, Nat.card_fin] at hsum
    have hcol_def : colB c = {i : Fin 3 | (i, c) ∈ B}.ncard := rfl; omega
  have hcol_end : ∀ c : Fin t, c.val = 0 ∨ c.val = t - 1 → colB c = 3 := fun c hc ↦ by
    have huniv : {i : Fin 3 | (i, c) ∈ B} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun i ↦ hB.mem_of_degree_le (hdeg_end i c hc)
    simp [colB, huniv]
  let c0 : Fin t := ⟨0, by omega⟩; let c1 : Fin t := ⟨t - 1, by omega⟩
  have hne01 : c1 ≠ c0 := fun h ↦ by have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
  have hsplit1 := Finset.add_sum_erase Finset.univ colB (Finset.mem_univ c0)
  have hsplit2 := Finset.add_sum_erase (Finset.univ.erase c0) colB
    (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ c1⟩)
  have hrem : t - 2 ≤ ∑ c ∈ (Finset.univ.erase c0).erase c1, colB c := by
    have hsum1 : ∑ _c ∈ (Finset.univ.erase c0).erase c1, 1 = t - 2 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ c1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]; omega
    exact hsum1 ▸ Finset.sum_le_sum fun c _ ↦ hcol_ge1 c
  rw [ncard_set_eq_sum_col B, ← hsplit1, ← hsplit2, hcol_end c0 (Or.inl rfl),
    hcol_end c1 (Or.inr rfl)]
  omega

/-- Unconditional infinite family (`n = 3`, `2 ≤ t`): $K_3 \times P_t$ is never $2$-resilient. -/
theorem not_isLeakyResilient_two_complete_three_tensor_path {t : ℕ} (ht : 2 ≤ t) :
    ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph t)) 2 := by
  have hlow := le_leakyForcingNumber_two_complete_three_tensor_path ht
  have h0 := (complete_tensor_path_one_resilient (n := 3) (t := t) le_rfl).2.2
  rw [isLeakyResilient_iff, h0]; split_ifs <;> omega

/-- Because `n = 2` and `n = 3` hold unconditionally, `CompleteTensorPathNotTwoResilientConjecture`
reduces equivalently to `4 ≤ n` and `2 ≤ t`. -/
theorem completeTensorPathNotTwoResilientConjecture_iff_four_le :
    CompleteTensorPathNotTwoResilientConjecture ↔
      ∀ ⦃n t : ℕ⦄, 4 ≤ n → 2 ≤ t →
        ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 2 := by
  rw [completeTensorPathNotTwoResilientConjecture_iff]
  refine ⟨fun h n t hn ht ↦ h (by omega) ht, fun h n t hn ht ↦ ?_⟩
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
  · exact not_isLeakyResilient_two_complete_two_tensor_path ht
  · exact not_isLeakyResilient_two_complete_three_tensor_path ht
  · exact h hn4 ht

/-- The two red leaky vertices `(1, 0)` and `(2, 5)` depicted in the $K_4 \times P_6$ leak diagram
(in `(y, x)` TikZ coordinates). -/
def figThreeRedLeaks : Set (Fin 4 × Fin 6) := {(1, 0), (2, 5)}

lemma figThreeRedLeaks_def : figThreeRedLeaks = {(1, 0), (2, 5)} := by rfl

/-- After one synchronous leaky forcing round from `figOneBlueSet` with leaks at
`figThreeRedLeaks`, exactly the two vertices `(3, 1)` and `(0, 4)` are newly colored. -/
theorem leakyForcingStep_figThreeRedLeaks_figOneBlueSet :
    leakyForcingStep ((⊤ : SimpleGraph (Fin 4)).tensorProd (SimpleGraph.pathGraph 6))
      figThreeRedLeaks figOneBlueSet = figOneBlueSet ∪ {(3, 1), (0, 4)} := by
  let G := (⊤ : SimpleGraph (Fin 4)).tensorProd (SimpleGraph.pathGraph 6)
  rw [← coe_figOneBlueList]; ext v; rw [mem_leakyForcingStep]
  refine or_congr_right ⟨fun ⟨u, huL, huB, hvB, hadj, huniq⟩ ↦ ?_, fun hv ↦ ?_⟩
  · have hb : ∀ u' ∈ figOneBlueList.toFinset, u' ≠ (1, 0) → u' ≠ (2, 5) → ∀ v' : Fin 4 × Fin 6,
        zeroForcesBool (prodList 4 6) ktAdjBool figOneBlueList.toFinset u' v' = true →
          v' = (3, 1) ∨ v' = (0, 4) := by decide
    have huL' : u ≠ (1, 0) ∧ u ≠ (2, 5) := by simpa [figThreeRedLeaks] using huL
    refine hb u (by simpa using huB) huL'.1 huL'.2 v ?_
    simp only [zeroForcesBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    refine ⟨⟨by simpa using huB, by simpa using hvB, (ktAdjBool_eq_true u v).mpr hadj⟩,
      fun w _ ↦ ?_⟩
    by_cases hwa : ktAdjBool u w = true
    · by_cases hwB : w ∈ figOneBlueList.toFinset
      · exact Or.inl (Or.inr hwB)
      · exact Or.inr (huniq w ((ktAdjBool_eq_true u w).mp hwa) (by simpa using hwB))
    · exact Or.inl (Or.inl hwa)
  · rcases hv with rfl | rfl
    · exact ⟨(0, 0), by simp [figThreeRedLeaks],
        zeroForcesBool_eq_true (prodList 4 6) mem_prodList ktAdjBool ktAdjBool_eq_true (by decide)⟩
    · exact ⟨(3, 5), by simp [figThreeRedLeaks],
        zeroForcesBool_eq_true (prodList 4 6) mem_prodList ktAdjBool ktAdjBool_eq_true (by decide)⟩

/-- Although `figThreeRedLeaks` restricts the first round to `{(3, 1), (0, 4)}`, continued rounds
nonetheless color all `24` vertices of $K_4 \times P_6$. -/
theorem leakyForcingClosure_figThreeRedLeaks_figOneBlueSet :
    leakyForcingClosure ((⊤ : SimpleGraph (Fin 4)).tensorProd (SimpleGraph.pathGraph 6))
      figThreeRedLeaks figOneBlueSet = Set.univ := by
  let M : List ((Fin 4 × Fin 6) × (Fin 4 × Fin 6)) :=
    [((0, 0), (3, 1)), ((3, 5), (0, 4)), ((3, 3), (0, 2)), ((3, 1), (2, 0)), ((2, 0), (0, 1)),
     ((1, 2), (2, 3)), ((2, 2), (1, 3)), ((0, 4), (1, 5)), ((1, 4), (0, 5)), ((0, 5), (3, 4)),
     ((0, 3), (3, 2)), ((0, 1), (3, 0))]
  have hM : ((⊤ : SimpleGraph (Fin 4)).tensorProd (SimpleGraph.pathGraph 6)).IsForcingSeq
      figOneBlueSet M := by
    rw [← coe_figOneBlueList]
    exact isForcingSeq_of_isForcingSeqBool (prodList 4 6) mem_prodList ktAdjBool
      ktAdjBool_eq_true (by decide)
  have hL : ∀ p ∈ M, p.1 ∉ figThreeRedLeaks := fun p hp ↦ by
    have hall : M.all (fun p ↦ !decide (p.1 = (1, 0) ∨ p.1 = (2, 5))) = true := by decide
    simpa [figThreeRedLeaks] using List.all_eq_true.mp hall p hp
  have huniv : figOneBlueSet ∪ {v | v ∈ M.map Prod.snd} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun v ↦ by fin_cases v <;> simp [figOneBlueSet, M]
  exact Set.eq_univ_of_univ_subset (huniv ▸ IsForcingSeq.subset_leakyForcingClosure hM hL)

/-- Two end-column leaks `{(0, 0), (3, 5)}` that immediately stall `figOneBlueSet` in
$K_4 \times P_6$. -/
def figOneStallLeaks : Set (Fin 4 × Fin 6) := {(0, 0), (3, 5)}

lemma figOneStallLeaks_def : figOneStallLeaks = {(0, 0), (3, 5)} := by rfl

/-- `figOneBlueSet` is not a $2$-leaky forcing set of $K_4 \times P_6$, witnessed by
`figOneStallLeaks`. -/
theorem not_isLeakyForcingSet_two_figOneBlueSet :
    ¬ IsLeakyForcingSet ((⊤ : SimpleGraph (Fin 4)).tensorProd (SimpleGraph.pathGraph 6)) 2
      figOneBlueSet := by
  let G := (⊤ : SimpleGraph (Fin 4)).tensorProd (SimpleGraph.pathGraph 6)
  intro h
  have hcard : figOneStallLeaks.ncard ≤ 2 := by rw [figOneStallLeaks, Set.ncard_pair (by decide)]
  have hcl := h figOneStallLeaks (Set.toFinite _) hcard
  have hfix := isStalled_of_bool (prodList 4 6) mem_prodList ktAdjBool ktAdjBool_eq_true
    [(0, 0), (3, 5)] figOneBlueList (by decide)
  rw [show ({p : Fin 4 × Fin 6 | p ∈ ([(0, 0), (3, 5)] : List _)} : Set _) = figOneStallLeaks by
    ext p; simp [figOneStallLeaks], ← figOneBlueSet_eq_list] at hfix
  have hsub := leakyForcingClosure_le_of_leakyForcingStep_eq Set.Subset.rfl hfix
  rw [hcl, figOneBlueSet_eq_list] at hsub
  exact (by decide : (2, 0) ∉ figOneBlueList) (hsub (Set.mem_univ _))

end PathCompleteTwoResilience

end Papers.arxiv_2411_03178
