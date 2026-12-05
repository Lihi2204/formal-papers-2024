module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.WoegingerPTAS
public import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Encodings and Closed Threshold Matchings

This module defines the raw binary and unary encodings for additive fair division instances and
partial allocations, and implements and certifies the polynomial-time closed threshold matching
subroutine (`findThresholdMatchingRaw`) for Hannaneh Akrami and Nidhi Rathi, *Achieving Maximin
Share and EFX/EF1 Guarantees Simultaneously* (`arXiv:2409.01963`), establishing the polynomial-time
computability assertions of Lemmas `lem:matching` (`main.tex:550-556`) and `lem:matching_efx`
(`main.tex:635-642`) via `Cslib.Complexity.BipartitePerfectMatching` and alternating-layer BFS.

## Main definitions

* `Papers.arxiv_2409_01963.RawInstance`, `Papers.arxiv_2409_01963.encInstanceBin`,
  `Papers.arxiv_2409_01963.encInstanceUnary`, `Papers.arxiv_2409_01963.encPartialAlloc`:
  binary and unary multitape encodings of fair division instances and partial allocations.
* `Papers.arxiv_2409_01963.toAdditiveValuation`, `Papers.arxiv_2409_01963.toBundleAllocation`:
  bridges between list-encoded raw instances/allocations and `CslibFrontier` fair-division types.
* `Papers.arxiv_2409_01963.findThresholdMatchingRaw`: polynomial-time closed non-empty matching
  subroutine in bipartite threshold graphs.

## Main results

* `Papers.arxiv_2409_01963.findThresholdMatchingRaw_spec` and
  `Papers.arxiv_2409_01963.computableInPolyTime_findThresholdMatchingRaw`: polynomial-time
  correctness of Lemmas `lem:matching` and `lem:matching_efx`.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.Complexity Cslib.Algorithms.Lean.MaxFlow
open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM ComputableInPolyTime

section RawInstances

/-- Raw integer valuation matrix: `V[i][g]` is agent `i`'s nonnegative integer value for good
`g`. -/
abbrev RawInstance := List (List ℕ)

/-- Predicate stating that `V` is an `n × m` matrix of integer valuations. -/
@[expose] def IsValidInstance (n m : ℕ) (V : RawInstance) : Prop :=
  V.length = n ∧ ∀ row ∈ V, row.length = m

/-- Binary multitape encoding of a raw additive valuation matrix (standard polynomial-time input
model). -/
abbrev encInstanceBin : RawInstance ↪ List Bool := encList (encList encNat)

/-- Unary multitape encoding of a raw additive valuation matrix (pseudo-polynomial-time input
model). -/
abbrev encInstanceUnary : RawInstance ↪ List Bool := encList (encList encUnary)

/-- Standard binary encoding of a partial allocation as a list of length `m` mapping each good to
`some i` (assigned to agent `i`) or `none` (unallocated). -/
abbrev encPartialAlloc : List (Option ℕ) ↪ List Bool := encList (encOption encNat)

/-- Internal unary encoding of a partial allocation (used inside polynomial-time loops since
`n ≤ |V|`). -/
abbrev encPartialAllocU : List (Option ℕ) ↪ List Bool := encList (encOption encUnary)

/-- Validity of a list-encoded partial allocation for `n` agents and `m` goods. -/
@[expose] def IsValidPartialAlloc (n m : ℕ) (pa : List (Option ℕ)) : Prop :=
  pa.length = m ∧ ∀ o ∈ pa, ∀ i, o = some i → i < n

/-- Real-valued `AdditiveValuation` induced by a valid integer valuation matrix `V`. -/
def toAdditiveValuation {n m : ℕ} (V : RawInstance) (hV : IsValidInstance n m V) :
    AdditiveValuation n m ℝ where
  weight i g := ((V[i.val]'(hV.1.symm ▸ i.isLt))[g.val]'(
    (hV.2 _ (List.getElem_mem _)).symm ▸ g.isLt) : ℝ)
  weight_nonneg _ _ := Nat.cast_nonneg _

theorem toAdditiveValuation_weight {n m : ℕ} (V : RawInstance) (hV : IsValidInstance n m V)
    (i : Fin n) (g : Fin m) :
    (toAdditiveValuation V hV).weight i g =
      (((V.getD i.val []).getD g.val 0 : ℕ) : ℝ) := by
  have hi : i.val < V.length := hV.1.symm ▸ i.isLt
  have hg : g.val < V[i.val].length := (hV.2 _ (List.getElem_mem hi)).symm ▸ g.isLt
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hg]
  rfl

/-- `BundleAllocation` induced by a valid list-encoded partial allocation `pa`. -/
def toBundleAllocation {n m : ℕ} (pa : List (Option ℕ)) (hpa : IsValidPartialAlloc n m pa) :
    BundleAllocation n m where
  bundle i := Finset.univ.filter fun g : Fin m =>
    pa[g.val]'(hpa.1.symm ▸ g.isLt) = some i.val
  pairwiseDisjoint := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro g hgi hgj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgi hgj
    rw [hgi] at hgj
    exact hij (Fin.ext (Option.some.inj hgj))

theorem mem_toBundleAllocation {n m : ℕ} (pa : List (Option ℕ)) (hpa : IsValidPartialAlloc n m pa)
    (i : Fin n) (g : Fin m) :
    g ∈ (toBundleAllocation pa hpa).bundle i ↔ pa.getD g.val none = some i.val := by
  have hg : g.val < pa.length := hpa.1.symm ▸ g.isLt
  rw [List.getD_eq_getElem _ _ hg]
  simp [toBundleAllocation]

theorem isComplete_toBundleAllocation_iff {n m : ℕ} (pa : List (Option ℕ))
    (hpa : IsValidPartialAlloc n m pa) :
    (toBundleAllocation pa hpa).IsComplete ↔ ∀ g < m, (pa.getD g none).isSome = true := by
  constructor
  · intro hcomp g hg
    obtain ⟨i, hi⟩ := hcomp ⟨g, hg⟩
    rw [mem_toBundleAllocation] at hi
    dsimp only at hi
    rw [hi]
    rfl
  · intro hall g
    have hsome := hall g.val g.isLt
    have hlt : g.val < pa.length := hpa.1.symm ▸ g.isLt
    cases hget : pa.getD g.val none with
    | none =>
      rw [hget] at hsome
      exact Bool.noConfusion hsome
    | some i =>
      have hmem : some i ∈ pa := by
        rw [List.getD_eq_getElem _ _ hlt] at hget
        exact hget ▸ List.getElem_mem hlt
      exact ⟨⟨i, hpa.2 _ hmem i rfl⟩, (mem_toBundleAllocation pa hpa _ g).2 hget⟩

/-- Raw value of a list of item indices `S` under an agent's weight row `row`. -/
@[expose] def rawBundleVal (row : List ℕ) (S : List ℕ) : ℕ :=
  (S.map fun g => row.getD g 0).sum

/-- Raw value of agent `i`'s bundle in partial allocation `pa` under weight row `row`. -/
@[expose] def rawAllocVal (row : List ℕ) (pa : List (Option ℕ)) (i : ℕ) : ℕ :=
  (((row.zip pa).filter fun p => p.2 == some i).map Prod.fst).sum

theorem rawBundleVal_nil (row : List ℕ) : rawBundleVal row [] = 0 := rfl

theorem rawBundleVal_cons (row : List ℕ) (g : ℕ) (S : List ℕ) :
    rawBundleVal row (g :: S) = row.getD g 0 + rawBundleVal row S := rfl

theorem rawBundleVal_eq_sum_map (row S : List ℕ) :
    rawBundleVal row S = (S.map fun g => row.getD g 0).sum := rfl

theorem rawBundleVal_perm (row : List ℕ) {a b : List ℕ} (h : a.Perm b) :
    rawBundleVal row a = rawBundleVal row b :=
  (h.map _).sum_eq

theorem rawBundleVal_map_succ (a : ℕ) (r S : List ℕ) :
    rawBundleVal (a :: r) (S.map Nat.succ) = rawBundleVal r S := by
  unfold rawBundleVal
  rw [List.map_map]
  rfl

theorem rawBundleVal_mono_sublist (row : List ℕ) {a b : List ℕ} (h : List.Sublist a b) :
    rawBundleVal row a ≤ rawBundleVal row b := by
  unfold rawBundleVal
  induction h with
  | slnil => exact le_rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons x _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem rawBundleVal_append (row S₁ S₂ : List ℕ) :
    rawBundleVal row (S₁ ++ S₂) = rawBundleVal row S₁ + rawBundleVal row S₂ := by
  simp [rawBundleVal]

theorem rawAllocVal_nil (pa : List (Option ℕ)) (i : ℕ) : rawAllocVal [] pa i = 0 := rfl

theorem rawAllocVal_nil_right (row : List ℕ) (i : ℕ) : rawAllocVal row [] i = 0 := by
  simp [rawAllocVal]

theorem rawAllocVal_cons (a : ℕ) (r : List ℕ) (o : Option ℕ) (p : List (Option ℕ)) (i : ℕ) :
    rawAllocVal (a :: r) (o :: p) i = (if o == some i then a else 0) + rawAllocVal r p i := by
  unfold rawAllocVal
  simp only [List.zip_cons_cons, List.filter_cons]
  cases (o == some i) <;> simp

theorem rawAllocVal_replicate_none (row : List ℕ) (m i : ℕ) :
    rawAllocVal row (List.replicate m none) i = 0 := by
  unfold rawAllocVal
  rw [List.sum_eq_zero_iff]
  intro y hy
  obtain ⟨pair, hpf, rfl⟩ := List.mem_map.1 hy
  obtain ⟨hpz, hpeq⟩ := List.mem_filter.1 hpf
  have hp2 := (List.mem_replicate.1 (List.of_mem_zip hpz).2).2
  rw [hp2] at hpeq
  cases hpeq

theorem rawAllocVal_le_sum (row : List ℕ) (pa : List (Option ℕ)) (i : ℕ) :
    rawAllocVal row pa i ≤ row.sum := by
  induction row generalizing pa with
  | nil => simp [rawAllocVal_nil]
  | cons a r ih =>
    cases pa with
    | nil => simp [rawAllocVal_nil_right]
    | cons o p =>
      rw [rawAllocVal_cons, List.sum_cons]
      have := ih p
      split_ifs <;> omega

theorem rawAllocVal_eq_rawBundleVal_filter (row : List ℕ) (pa : List (Option ℕ))
    (hlen : row.length = pa.length) (i : ℕ) :
    rawAllocVal row pa i =
      rawBundleVal row ((List.range pa.length).filter fun g => pa.getD g none == some i) := by
  have hgen : ∀ (r : List ℕ) (p : List (Option ℕ)), r.length = p.length →
      rawAllocVal r p i =
        rawBundleVal r ((List.range p.length).filter fun g => p.getD g none == some i) := by
    intro r; induction r with
    | nil =>
      intro p hp
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
    | cons a r ih =>
      intro p hp
      cases p with
      | nil => simp at hp
      | cons o p =>
        have hp' : r.length = p.length := by simpa using hp
        rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
        have hget0 : (o :: p).getD 0 none = o := rfl
        rw [hget0]
        have htail : rawBundleVal (a :: r)
            (((List.range p.length).filter fun g => (o :: p).getD (g + 1) none == some i).map
              Nat.succ) =
            rawBundleVal r ((List.range p.length).filter fun g => p.getD g none == some i) :=
          rawBundleVal_map_succ a r _
        rw [rawAllocVal_cons]
        cases ho : (o == some i)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          change rawAllocVal r p i =
            rawBundleVal (a :: r)
              (((List.range p.length).filter fun g => (o :: p).getD (g + 1) none == some i).map
                Nat.succ)
          rw [htail, ih p hp']
        · simp only [↓reduceIte]
          change a + rawAllocVal r p i =
            a + rawBundleVal (a :: r)
              (((List.range p.length).filter fun g => (o :: p).getD (g + 1) none == some i).map
                Nat.succ)
          rw [htail, ih p hp']
  exact hgen row pa hlen

theorem rawAllocVal_eq_rawBundleVal_of_bundle {m : ℕ} (row : List ℕ) (hrow : row.length = m)
    (pa : List (Option ℕ)) (hpa_len : pa.length = m) (i : ℕ) (B : List ℕ) (hBnd : B.Nodup)
    (hB_iff : ∀ g, g ∈ B ↔ g < m ∧ pa.getD g none = some i) :
    rawAllocVal row pa i = rawBundleVal row B := by
  rw [rawAllocVal_eq_rawBundleVal_filter row pa (hrow.trans hpa_len.symm) i]
  set F := (List.range pa.length).filter fun g => pa.getD g none == some i
  have hFnd : F.Nodup := List.nodup_range.filter _
  have hperm : F.Perm B := by
    rw [List.perm_ext_iff_of_nodup hFnd hBnd]
    intro g
    rw [hB_iff g]
    simp only [F, List.mem_filter, List.mem_range, beq_iff_eq, hpa_len]
  exact rawBundleVal_perm row hperm

theorem length_le_encInstanceBin (V : RawInstance) :
    V.length ≤ (encInstanceBin V).length :=
  length_le_length_encList (encList encNat) V

theorem length_le_encPartialAllocU (pa : List (Option ℕ)) :
    pa.length ≤ (encPartialAllocU pa).length :=
  length_le_length_encList (encOption encUnary) pa

theorem length_le_encPartialAllocU_of_mem {pa : List (Option ℕ)} {o : Option ℕ} (ho : o ∈ pa) :
    (encOption encUnary o).length ≤ (encPartialAllocU pa).length :=
  length_le_encList_of_mem (encOption encUnary) ho

theorem bundleVal_toBundleAllocation_eq_rawAllocVal {n m : ℕ} (V : RawInstance)
    (hV : IsValidInstance n m V) (pa : List (Option ℕ)) (hpa : IsValidPartialAlloc n m pa)
    (i j : Fin n) :
    (toAdditiveValuation V hV).bundleVal i ((toBundleAllocation pa hpa).bundle j) =
      (rawAllocVal (V.getD i.val []) pa j.val : ℝ) := by
  have hi : i.val < V.length := hV.1.symm ▸ i.isLt
  set row := V[i.val]
  have hrow_eq : V.getD i.val [] = row := List.getD_eq_getElem _ _ hi
  have hrow_len : row.length = m := hV.2 row (List.getElem_mem hi)
  rw [hrow_eq]
  unfold AdditiveValuation.bundleVal rawAllocVal
  have hsum_fin : ∑ g ∈ (toBundleAllocation pa hpa).bundle j,
      (toAdditiveValuation V hV).weight i g =
      ∑ g : Fin m, if pa[g.val]'(hpa.1.symm ▸ g.isLt) = some j.val then
        (row[g.val]'(hrow_len.symm ▸ g.isLt) : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun g : Fin m =>
        pa[g.val]'(hpa.1.symm ▸ g.isLt) = some j.val) =
        (toBundleAllocation pa hpa).bundle j := rfl
    rw [hfilt]
    exact Finset.sum_congr rfl fun g _ => by
      simp [toAdditiveValuation, row]
  rw [hsum_fin]
  have hsum_nat : (∑ g : Fin m, if pa[g.val]'(hpa.1.symm ▸ g.isLt) = some j.val then
      row[g.val]'(hrow_len.symm ▸ g.isLt) else 0) =
      (((row.zip pa).filter fun p => p.2 == some j.val).map Prod.fst).sum := by
    have hgen : ∀ (r : List ℕ) (p : List (Option ℕ)) (hp : p.length = r.length),
        (∑ g : Fin r.length, if p[g.val]'(hp.symm ▸ g.isLt) = some j.val then r[g.val] else 0) =
          (((r.zip p).filter fun x => x.2 == some j.val).map Prod.fst).sum := by
      intro r; induction r with
      | nil => intro p hp; cases p <;> simp at hp ⊢
      | cons a r ihr =>
        intro p hp; cases p with
        | nil => simp at hp
        | cons o p =>
          simp only [List.length_cons, List.zip_cons_cons, List.filter_cons, Fin.sum_univ_succ,
            Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [ihr p (by simpa using hp)]
          by_cases ho : o = some j.val
          · subst ho; simp
          · simp [ho, beq_false_of_ne ho]
    have hlen_eq : pa.length = row.length := hpa.1.trans hrow_len.symm
    have h := hgen row pa hlen_eq
    have hcast : ∀ (k : ℕ) (hk : row.length = k) (hpk : pa.length = k),
        (∑ g : Fin k, if pa[g.val]'(hpk.symm ▸ g.isLt) = some j.val then
          row[g.val]'(hk.symm ▸ g.isLt) else 0) =
        (∑ g : Fin row.length, if pa[g.val]'(hlen_eq.symm ▸ g.isLt) = some j.val then
          row[g.val] else 0) := by
      intro k hk hpk; subst hk; rfl
    rw [hcast m hrow_len hpa.1, h]
  rw [← hsum_nat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp

theorem computableInPolyTime_encInstanceUnary_to_bin :
    ComputableInPolyTime (fun V : RawInstance => V) encInstanceUnary encInstanceBin := by
  have hrow : ComputableInPolyTime (fun row : List ℕ => row) (encList encUnary) (encList encNat) :=
    (mapWithInput (list := fun r : List ℕ => r) (f := fun _ x => x)
      id' (unary_to_binary.comp (snd (encList encUnary) encUnary))).of_enc_eq fun r => by
        simp
  exact (mapWithInput (list := fun V : RawInstance => V) (f := fun _ r => r)
    id' (hrow.comp (snd encInstanceUnary (encList encUnary)))).of_enc_eq fun V => by
      simp

theorem computableInPolyTime_encPartialAllocU_to_bin :
    ComputableInPolyTime (fun pa : List (Option ℕ) => pa) encPartialAllocU encPartialAlloc := by
  have hopt : ComputableInPolyTime (fun o : Option ℕ => o)
      (encOption encUnary) (encOption encNat) :=
    (optionElimWithInput (value := fun o : Option ℕ => o)
      (fallback := fun _ => none) (body := fun _ x => some x)
      id' (const none) ((optionSome encNat).comp
        (unary_to_binary.comp (snd (encOption encUnary) encUnary)))).of_enc_eq fun o => by
          cases o <;> rfl
  exact (mapWithInput (list := fun pa : List (Option ℕ) => pa) (f := fun _ o => o)
    id' (hopt.comp (snd encPartialAllocU (encOption encUnary)))).of_enc_eq fun pa => by
      simp

theorem computableInPolyTime_rawBundleVal :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => rawBundleVal p.1 p.2)
      (encPair (encList encNat) (encList encUnary)) encNat := by
  unfold rawBundleVal
  have hmap := mapWithInput (list := fun p : List ℕ × List ℕ => p.2)
    (f := fun p g => p.1.getD g 0) (snd (encList encNat) (encList encUnary))
    (listGetDWithInput ((fst (encPair (encList encNat) (encList encUnary)) encUnary).fst')
      (snd (encPair (encList encNat) (encList encUnary)) encUnary) 0)
  exact binary_sum.comp hmap

/-- Input encoding for `rawAllocVal`: `((row, pa), i)` with binary weights and unary
allocation/agent indices. -/
abbrev encRawAllocValIn : (List ℕ × List (Option ℕ)) × ℕ ↪ List Bool :=
  encPair (encPair (encList encNat) encPartialAllocU) encUnary

theorem computableInPolyTime_rawAllocVal :
    ComputableInPolyTime (fun p : (List ℕ × List (Option ℕ)) × ℕ => rawAllocVal p.1.1 p.1.2 p.2)
      encRawAllocValIn encNat := by
  unfold rawAllocVal
  have hzip := (zip encNat (encOption encUnary)).comp
    (((fst (encPair (encList encNat) encPartialAllocU) encUnary).fst').prod
      ((fst (encPair (encList encNat) encPartialAllocU) encUnary).snd'))
  have htest_raw :=
    ((snd encRawAllocValIn (encPair encNat (encOption encUnary))).snd').beq
      ((optionSome encUnary).comp
        ((fst encRawAllocValIn (encPair encNat (encOption encUnary))).snd'))
  have hfilt := filterWithInput
    (list := fun p : (List ℕ × List (Option ℕ)) × ℕ => p.1.1.zip p.1.2)
    (test := fun p q => q.2 == some p.2) hzip (htest_raw.of_enc_eq fun _ => rfl)
  exact binary_sum.comp
    (mapWithInput hfilt (snd encRawAllocValIn (encPair encNat (encOption encUnary))).fst')

end RawInstances

section ThresholdMatchingPolyTime

/-- One alternating-layer BFS step on left vertices `0..n-1` from bitmask `L` given bipartite
adjacency bitstring `w` (row-major `n × n`) and matching edge list `M`. -/
@[expose] def altStepRaw (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) (L : List Bool) : List Bool :=
  (List.range n).map fun u =>
    L.getD u false ||
      M.any fun e => (e.1 == u) &&
        (List.range n).any fun u' => L.getD u' false && BipartitePerfectMatching.adj w n u' e.2

/-- Polynomial-time closed non-empty matching routine for Lemmas `lem:matching` and
`lem:matching_efx`: compute a maximum matching `M` via `BipartitePerfectMatching.maximumMatching`;
if `M` covers all `n` bundles return `M`, otherwise run `n` rounds of alternating-layer BFS from
unmatched bundles and restrict `M` to the reached bundles. -/
@[expose] def findThresholdMatchingRaw (w : List Bool) (n : ℕ) : List (ℕ × ℕ) :=
  let M := BipartitePerfectMatching.maximumMatching w n
  if (List.range n).all fun u => M.any fun e => e.1 == u then M
  else
    let L0 := (List.range n).map fun u => !(M.any fun e => e.1 == u)
    let Lstar := (altStepRaw w n M)^[n] L0
    M.filter fun e => Lstar.getD e.1 false

private theorem altStepRaw_length (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) (L : List Bool) :
    (altStepRaw w n M L).length = n := by
  simp [altStepRaw]

private theorem altIter_length (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) (t : ℕ) :
    ((altStepRaw w n M)^[t]
      ((List.range n).map fun u => !(M.any fun e => e.1 == u))).length = n := by
  induction t with
  | zero => simp
  | succ t _ =>
    rw [Function.iterate_succ_apply']
    exact altStepRaw_length ..

private theorem altIter_iff_mem_altLeft (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ))
    (hM_lt : ∀ e ∈ M, e.1 < n ∧ e.2 < n) (t : ℕ) (u : Fin n) :
    ((altStepRaw w n M)^[t]
        ((List.range n).map fun u => !(M.any fun e => e.1 == u))).getD u.val false = true ↔
      u ∈ altLeft (BipartitePerfectMatching.graph w n)
        (BipartitePerfectMatching.edgeSet n M) t := by
  induction t generalizing u with
  | zero =>
    simp only [Function.iterate_zero_apply, mem_altLeft_zero, mem_matchedLeft]
    have hlen : ((List.range n).map fun x => !(M.any fun e => e.1 == x)).length = n := by simp
    rw [List.getD_eq_getElem _ _ (hlen.symm ▸ u.isLt)]
    simp only [List.getElem_map, List.getElem_range]
    constructor
    · intro h ⟨v, hv⟩
      have hfalse : M.any (fun e => e.1 == u.val) = false := by
        cases hb : M.any (fun e => e.1 == u.val) with
        | false => rfl
        | true => rw [hb] at h; exact Bool.noConfusion h
      have hmem : (u.val, v.val) ∈ M := BipartitePerfectMatching.mem_edgeSet.1 hv
      have htrue : M.any (fun e => e.1 == u.val) = true :=
        List.any_eq_true.2 ⟨(u.val, v.val), hmem, by simp⟩
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    · intro h
      have hfalse : M.any (fun e => e.1 == u.val) = false := by
        rw [List.any_eq_false]
        intro e he hEq
        have he1 : e.1 = u.val := beq_iff_eq.1 hEq
        have hlt := hM_lt e he
        rcases e with ⟨e1, e2⟩
        dsimp only at he1 hlt
        subst he1
        exact h ⟨⟨e2, hlt.2⟩, BipartitePerfectMatching.mem_edgeSet.2 he⟩
      rw [hfalse]; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', mem_altLeft_succ]
    set L := (altStepRaw w n M)^[t] ((List.range n).map fun x => !(M.any fun e => e.1 == x))
    have hlen : (altStepRaw w n M L).length = n := altStepRaw_length ..
    rw [List.getD_eq_getElem _ _ (hlen.symm ▸ u.isLt)]
    simp only [altStepRaw, List.getElem_map, List.getElem_range, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range]
    constructor
    · rintro (hL | ⟨⟨e1, e2⟩, heM, he1, u', hu'lt, hLu', hadj⟩)
      · exact Or.inl ((ih u).1 hL)
      · right
        have hlt := hM_lt (e1, e2) heM
        dsimp only at he1 hlt
        subst he1
        refine ⟨⟨e2, hlt.2⟩, BipartitePerfectMatching.mem_edgeSet.2 heM,
          mem_altRight.2 ⟨⟨u', hu'lt⟩, (ih ⟨u', hu'lt⟩).1 hLu', hadj⟩⟩
    · rintro (hL | ⟨v, hvM, hvR⟩)
      · exact Or.inl ((ih u).2 hL)
      · right
        obtain ⟨u', hu'L, hadj⟩ := mem_altRight.1 hvR
        exact ⟨(u.val, v.val), BipartitePerfectMatching.mem_edgeSet.1 hvM, rfl,
          u'.val, u'.isLt, (ih u').2 hu'L, hadj⟩

private theorem altLeft_stable_of_le {n : ℕ} (G : Fin n × Fin n → Bool)
    (M : Finset (Fin n × Fin n)) :
    altLeft G M (n + 1) = altLeft G M n := by
  have hstep_eq : ∀ j, altLeft G M (j + 1) = altLeft G M j →
      ∀ k ≥ j, altLeft G M k = altLeft G M j := by
    intro j hj k hk
    induction k with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0; rfl
    | succ k ihk =>
      by_cases hkj : k < j
      · have : k + 1 = j := by omega
        rw [this]
      · have hprev := ihk (by omega)
        ext u
        rw [mem_altLeft_succ, hprev, ← hj, mem_altLeft_succ]
        simp only [mem_altRight, hprev]
        tauto
  by_contra hne
  have hstrict : ∀ j ≤ n, (altLeft G M j).card < (altLeft G M (j + 1)).card := by
    intro j hj
    have hsub := altLeft_mono (G := G) (M := M) (Nat.le_succ j)
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => ?_⟩)
    have h1 := hstep_eq j heq.symm (n + 1) (by omega)
    have h2 := hstep_eq j heq.symm n hj
    exact hne (h1.trans h2.symm)
  have hcard : ∀ j ≤ n + 1, j ≤ (altLeft G M j).card := by
    intro j; induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ihj =>
      intro hj
      have h1 := ihj (by omega)
      have h2 := hstrict j (by omega)
      omega
  have hgt := hcard (n + 1) le_rfl
  have hle : (altLeft G M (n + 1)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (altLeft G M (n + 1))
  omega

/-- **Correctness of `findThresholdMatchingRaw`** (Lemmas `lem:matching` & `lem:matching_efx`):
whenever `n > 0` and every bundle `u < n` has at least one acceptable agent `v < n`, the returned
list `M'` is a non-empty valid matching in the bipartite threshold graph with closed neighborhood
(`N(bundles(M')) = agents(M')`). -/
theorem findThresholdMatchingRaw_spec (w : List Bool) {n : ℕ} (hn : 0 < n)
    (hcover : ∀ u < n, ∃ v < n, BipartitePerfectMatching.adj w n u v = true) :
    let M' := findThresholdMatchingRaw w n
    M' ≠ [] ∧
      (∀ e ∈ M', e.1 < n ∧ e.2 < n ∧ BipartitePerfectMatching.adj w n e.1 e.2 = true) ∧
      (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧
      (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁.2 = e₂.2 → e₁.1 = e₂.1) ∧
      (∀ e ∈ M', ∀ v < n, BipartitePerfectMatching.adj w n e.1 v = true →
        ∃ u, (u, v) ∈ M') := by
  set M := BipartitePerfectMatching.maximumMatching w n
  have hM_lt : ∀ e ∈ M, e.1 < n ∧ e.2 < n := fun _ he =>
    BipartitePerfectMatching.lt_of_mem_maximumMatching he
  have hM_max : IsMaxMatching (BipartitePerfectMatching.graph w n)
      (BipartitePerfectMatching.edgeSet n M) :=
    BipartitePerfectMatching.isMaxMatching_maximumMatching w n
  have hM_match := hM_max.1
  have hM_edge : ∀ e ∈ M, e.1 < n ∧ e.2 < n ∧ BipartitePerfectMatching.adj w n e.1 e.2 = true := by
    intro ⟨u, v⟩ he
    have hlt := hM_lt (u, v) he
    have hmem : (⟨u, hlt.1⟩, ⟨v, hlt.2⟩) ∈ BipartitePerfectMatching.edgeSet n M :=
      BipartitePerfectMatching.mem_edgeSet.2 he
    exact ⟨hlt.1, hlt.2, hM_match.1 (⟨u, hlt.1⟩, ⟨v, hlt.2⟩) hmem⟩
  have hM_inj1 : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2 := by
    intro ⟨u₁, v₁⟩ he₁ ⟨u₂, v₂⟩ he₂ h1
    dsimp only at h1 ⊢
    subst h1
    have hlt₁ := hM_lt (u₁, v₁) he₁
    have hlt₂ := hM_lt (u₁, v₂) he₂
    have hm₁ : (⟨u₁, hlt₁.1⟩, ⟨v₁, hlt₁.2⟩) ∈ BipartitePerfectMatching.edgeSet n M :=
      BipartitePerfectMatching.mem_edgeSet.2 he₁
    have hm₂ : (⟨u₁, hlt₁.1⟩, ⟨v₂, hlt₂.2⟩) ∈ BipartitePerfectMatching.edgeSet n M :=
      BipartitePerfectMatching.mem_edgeSet.2 he₂
    exact congrArg Fin.val (hM_match.2.1 _ _ _ hm₁ hm₂)
  have hM_inj2 : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1 := by
    intro ⟨u₁, v₁⟩ he₁ ⟨u₂, v₂⟩ he₂ h2
    dsimp only at h2 ⊢
    subst h2
    have hlt₁ := hM_lt (u₁, v₁) he₁
    have hlt₂ := hM_lt (u₂, v₁) he₂
    have hm₁ : (⟨u₁, hlt₁.1⟩, ⟨v₁, hlt₁.2⟩) ∈ BipartitePerfectMatching.edgeSet n M :=
      BipartitePerfectMatching.mem_edgeSet.2 he₁
    have hm₂ : (⟨u₂, hlt₂.1⟩, ⟨v₁, hlt₁.2⟩) ∈ BipartitePerfectMatching.edgeSet n M :=
      BipartitePerfectMatching.mem_edgeSet.2 he₂
    exact congrArg Fin.val (hM_match.2.2 _ _ _ hm₁ hm₂)
  unfold findThresholdMatchingRaw
  dsimp only
  by_cases hperf : ((List.range n).all fun u => M.any fun e => e.1 == u) = true
  · rw [ite_eq_left hperf]
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq] at hperf
    have hcard_M : (BipartitePerfectMatching.edgeSet n M).card = n := by
      have hleft : matchedLeft (BipartitePerfectMatching.edgeSet n M) = Finset.univ := by
        ext u
        simp only [Finset.mem_univ, iff_true, mem_matchedLeft]
        obtain ⟨⟨e1, e2⟩, heM, he1⟩ := hperf u.val u.isLt
        have hlt := hM_lt (e1, e2) heM
        dsimp only at he1 hlt
        subst he1
        exact ⟨⟨e2, hlt.2⟩, BipartitePerfectMatching.mem_edgeSet.2 heM⟩
      have h1 := card_matchedLeft hM_match
      rw [hleft, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have hright : matchedRight (BipartitePerfectMatching.edgeSet n M) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [card_matchedRight hM_match, hcard_M, Fintype.card_fin]
    refine ⟨?_, hM_edge, hM_inj1, hM_inj2, ?_⟩
    · intro hnil
      change M = [] at hnil
      obtain ⟨e, heM, _⟩ := hperf 0 hn
      rw [hnil] at heM
      cases heM
    · intro _ _ v hv _
      have hmemR : (⟨v, hv⟩ : Fin n) ∈ matchedRight (BipartitePerfectMatching.edgeSet n M) := by
        rw [hright]; exact Finset.mem_univ _
      obtain ⟨u, hu⟩ := mem_matchedRight.1 hmemR
      exact ⟨u.val, BipartitePerfectMatching.mem_edgeSet.1 hu⟩
  · rw [ite_eq_right hperf]
    set L0 := (List.range n).map fun u => !(M.any fun e => e.1 == u)
    set Lstar := (altStepRaw w n M)^[n] L0
    have hno : NoShortAug (BipartitePerfectMatching.graph w n)
        (BipartitePerfectMatching.edgeSet n M) (n + 1) :=
      noShortAug_of_forall_not_isAugmentingPath hM_match
        (fun p => hM_max.not_isAugmentingPath) (n + 1)
    have hsubR : altRight (BipartitePerfectMatching.graph w n)
        (BipartitePerfectMatching.edgeSet n M) n ⊆
        matchedRight (BipartitePerfectMatching.edgeSet n M) :=
      hno n (Nat.lt_succ_self n)
    have hstab : altLeft (BipartitePerfectMatching.graph w n)
        (BipartitePerfectMatching.edgeSet n M) (n + 1) =
        altLeft (BipartitePerfectMatching.graph w n)
          (BipartitePerfectMatching.edgeSet n M) n :=
      altLeft_stable_of_le ..
    have hfilt_sub : ∀ e ∈ M.filter (fun e => Lstar.getD e.1 false), e ∈ M := fun _ he =>
      (List.mem_filter.1 he).1
    refine ⟨?_, fun e he => hM_edge e (hfilt_sub e he),
      fun e₁ h₁ e₂ h₂ => hM_inj1 e₁ (hfilt_sub e₁ h₁) e₂ (hfilt_sub e₂ h₂),
      fun e₁ h₁ e₂ h₂ => hM_inj2 e₁ (hfilt_sub e₁ h₁) e₂ (hfilt_sub e₂ h₂), ?_⟩
    · -- Non-emptiness: pick an unmatched bundle `u₀`, a neighbor `v₀`, and its mate `u₁ ∈ Lstar`.
      have hnot_all : ¬ ∀ u < n, ∃ e ∈ M, e.1 = u := by
        intro hall
        apply hperf
        simp only [List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq]
        exact hall
      push Not at hnot_all
      obtain ⟨u₀, hu₀lt, hu₀free⟩ := hnot_all
      have hu₀_in_L : (⟨u₀, hu₀lt⟩ : Fin n) ∈
          altLeft (BipartitePerfectMatching.graph w n)
            (BipartitePerfectMatching.edgeSet n M) n := by
        refine altLeft_mono (Nat.zero_le n) (mem_altLeft_zero.2 fun h => ?_)
        obtain ⟨v, hv⟩ := mem_matchedLeft.1 h
        exact hu₀free (u₀, v.val) (BipartitePerfectMatching.mem_edgeSet.1 hv) rfl
      obtain ⟨v₀, hv₀lt, hadj0⟩ := hcover u₀ hu₀lt
      have hv₀R : (⟨v₀, hv₀lt⟩ : Fin n) ∈
          altRight (BipartitePerfectMatching.graph w n)
            (BipartitePerfectMatching.edgeSet n M) n :=
        mem_altRight.2 ⟨⟨u₀, hu₀lt⟩, hu₀_in_L, hadj0⟩
      obtain ⟨u₁, hu₁M, hu₁L⟩ := (mem_altRight_iff_of_stable hM_match hstab hsubR).1 hv₀R
      have hmem : (u₁.val, v₀) ∈ M.filter fun e => Lstar.getD e.1 false := by
        rw [List.mem_filter]
        exact ⟨BipartitePerfectMatching.mem_edgeSet.1 hu₁M,
          (altIter_iff_mem_altLeft w n M hM_lt n u₁).2 hu₁L⟩
      intro hnil
      rw [hnil] at hmem
      cases hmem
    · -- Closed neighborhood: every neighbor `v` of a bundle in `M'` is matched in `M'`.
      intro e he v hv hadj
      obtain ⟨heM, heL⟩ := List.mem_filter.1 he
      have he1_lt := (hM_lt e heM).1
      have huL := (altIter_iff_mem_altLeft w n M hM_lt n ⟨e.1, he1_lt⟩).1 heL
      have hvR : (⟨v, hv⟩ : Fin n) ∈
          altRight (BipartitePerfectMatching.graph w n)
            (BipartitePerfectMatching.edgeSet n M) n :=
        mem_altRight.2 ⟨⟨e.1, he1_lt⟩, huL, hadj⟩
      obtain ⟨u', hu'M, hu'L⟩ := (mem_altRight_iff_of_stable hM_match hstab hsubR).1 hvR
      refine ⟨u'.val, List.mem_filter.2 ⟨BipartitePerfectMatching.mem_edgeSet.1 hu'M, ?_⟩⟩
      exact (altIter_iff_mem_altLeft w n M hM_lt n u').2 hu'L

private abbrev encAltPar : (List Bool × ℕ) × List (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair encBits encUnary) BipartitePerfectMatching.encUnaryEdges

private abbrev encAltStepIn : ((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool ↪ List Bool :=
  encPair encAltPar encBits

private abbrev encAltU :
    (((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool) × ℕ ↪ List Bool :=
  encPair encAltStepIn encUnary

private abbrev encAltUE :
    ((((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool) × ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encPair encAltU (encPair encUnary encUnary)

private theorem computableInPolyTime_altStepRaw :
    ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool =>
        altStepRaw q.1.1.1 q.1.1.2 q.1.2 q.2)
      encAltStepIn encBits := by
  have hw := (fst encAltPar encBits).fst'.fst'
  have hn := (fst encAltPar encBits).fst'.snd'
  have hM := (fst encAltPar encBits).snd'
  have hL := snd encAltPar encBits
  have hL_u : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool) × ℕ => p.1.2.getD p.2 false)
      encAltU encBool :=
    bitsGetDWithInput (hL.comp (fst encAltStepIn encUnary)) (snd encAltStepIn encUnary) false
  have hinner : ComputableInPolyTime
      (fun r : ((((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool) × ℕ) × (ℕ × ℕ) =>
        (r.2.1 == r.1.2) &&
          (List.range r.1.1.1.1.2).any fun u' =>
            r.1.1.2.getD u' false &&
              BipartitePerfectMatching.adj r.1.1.1.1.1 r.1.1.1.1.2 u' r.2.2)
      encAltUE encBool := by
    have he1 := ((snd encAltU (encPair encUnary encUnary)).fst').beq
      ((fst encAltU (encPair encUnary encUnary)).snd')
    have hrange := range.comp (hn.comp ((fst encAltU (encPair encUnary encUnary)).fst'))
    have htest : ComputableInPolyTime
        (fun s : (((((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool) × ℕ) × (ℕ × ℕ)) × ℕ =>
          s.1.1.1.2.getD s.2 false &&
            BipartitePerfectMatching.adj s.1.1.1.1.1.1 s.1.1.1.1.1.2 s.2 s.1.2.2)
        (encPair encAltUE encUnary) encBool := by
      have hLs := bitsGetDWithInput
        (hL.comp (((fst encAltUE encUnary).fst').fst')) (snd encAltUE encUnary) false
      have hidx : ComputableInPolyTime
          (fun s : (((((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool) × ℕ) × (ℕ × ℕ)) × ℕ =>
            s.1.2.2 + s.1.1.1.1.1.2 * s.2)
          (encPair encAltUE encUnary) encUnary :=
        unary_add.comp
          ((((fst encAltUE encUnary).snd').snd').prod
            (unary_mul.comp
              ((hn.comp (((fst encAltUE encUnary).fst').fst')).prod (snd encAltUE encUnary))))
      have hadj : ComputableInPolyTime
          (fun s : (((((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool) × ℕ) × (ℕ × ℕ)) × ℕ =>
            BipartitePerfectMatching.adj s.1.1.1.1.1.1 s.1.1.1.1.1.2 s.2 s.1.2.2)
          (encPair encAltUE encUnary) encBool :=
        bitsGetDWithInput (hw.comp (((fst encAltUE encUnary).fst').fst')) hidx false
      exact bool_and' hLs hadj
    exact bool_and' he1 (anyWithInput hrange htest)
  have hany := anyWithInput
    (list := fun p : (((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool) × ℕ => p.1.1.2)
    (test := fun p e => (e.1 == p.2) &&
      (List.range p.1.1.1.2).any fun u' =>
        p.1.2.getD u' false && BipartitePerfectMatching.adj p.1.1.1.1 p.1.1.1.2 u' e.2)
    (hM.comp (fst encAltStepIn encUnary)) hinner
  have hlist : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List (ℕ × ℕ)) × List Bool =>
        altStepRaw q.1.1.1 q.1.1.2 q.1.2 q.2)
      encAltStepIn (encList encBool) :=
    mapWithInput (range.comp hn) (bool_or' hL_u hany)
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- **Polynomial-time certificate for `findThresholdMatchingRaw`** (certifying the polynomial-time
clauses of Lemmas `lem:matching` and `lem:matching_efx`). -/
theorem computableInPolyTime_findThresholdMatchingRaw :
    ComputableInPolyTime (fun x : List Bool × ℕ => findThresholdMatchingRaw x.1 x.2)
      (encPair encBits encUnary) BipartitePerfectMatching.encUnaryEdges := by
  let encIn := encPair encBits encUnary
  have hw := fst encBits encUnary
  have hn := snd encBits encUnary
  have hM := BipartitePerfectMatching.computableInPolyTime_maximumMatching
  have hpar : ComputableInPolyTime
      (fun x : List Bool × ℕ => (x, BipartitePerfectMatching.maximumMatching x.1 x.2))
      encIn encAltPar := id'.prod hM
  have hperf : ComputableInPolyTime
      (fun x : List Bool × ℕ =>
        (List.range x.2).all fun u =>
          (BipartitePerfectMatching.maximumMatching x.1 x.2).any fun e => e.1 == u)
      encIn encBool := by
    have hinner : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℕ =>
          (BipartitePerfectMatching.maximumMatching q.1.1 q.1.2).any fun e => e.1 == q.2)
        (encPair encIn encUnary) encBool := by
      apply anyWithInput (hM.comp (fst encIn encUnary))
      exact ((snd (encPair encIn encUnary) (encPair encUnary encUnary)).fst').beq
        ((fst (encPair encIn encUnary) (encPair encUnary encUnary)).snd')
    exact allWith (encA := encUnary) (encP := encIn) (par := id)
      (list := fun x => List.range x.2)
      (test := fun q =>
        (BipartitePerfectMatching.maximumMatching q.1.1 q.1.2).any fun e => e.1 == q.2)
      hinner id' (range.comp hn)
  have hL0 : ComputableInPolyTime
      (fun x : List Bool × ℕ =>
        (List.range x.2).map fun u =>
          !((BipartitePerfectMatching.maximumMatching x.1 x.2).any fun e => e.1 == u))
      encIn encBits := by
    have hinner : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℕ =>
          !((BipartitePerfectMatching.maximumMatching q.1.1 q.1.2).any fun e => e.1 == q.2))
        (encPair encIn encUnary) encBool := by
      have hany : ComputableInPolyTime
          (fun q : (List Bool × ℕ) × ℕ =>
            (BipartitePerfectMatching.maximumMatching q.1.1 q.1.2).any fun e => e.1 == q.2)
          (encPair encIn encUnary) encBool := by
        apply anyWithInput (hM.comp (fst encIn encUnary))
        exact ((snd (encPair encIn encUnary) (encPair encUnary encUnary)).fst').beq
          ((fst (encPair encIn encUnary) (encPair encUnary encUnary)).snd')
      exact bool_not.comp hany
    exact (bits_encList_polyTime encBool).2.comp (mapWithInput (range.comp hn) hinner)
  have hB : PolyBounded (fun x : List Bool × ℕ => (encIn x).length) (fun x => x.2) :=
    hn.polyBounded
  have hLstar : ComputableInPolyTime
      (fun x : List Bool × ℕ =>
        (altStepRaw x.1 x.2 (BipartitePerfectMatching.maximumMatching x.1 x.2))^[x.2]
          ((List.range x.2).map fun u =>
            !((BipartitePerfectMatching.maximumMatching x.1 x.2).any fun e => e.1 == u)))
      encIn encBits :=
    iterateWith (encIn := encIn) (encState := encBits) (encPar := encAltPar)
      (par := fun x => (x, BipartitePerfectMatching.maximumMatching x.1 x.2))
      (count := fun x => x.2)
      (init := fun x => (List.range x.2).map fun u =>
        !((BipartitePerfectMatching.maximumMatching x.1 x.2).any fun e => e.1 == u))
      (step := fun p => altStepRaw p.1.1 p.1.2 p.2)
      hpar hn hL0 computableInPolyTime_altStepRaw hB fun x i _ => by
        simp only [encBits_apply]
        exact le_of_eq (altIter_length x.1 x.2 _ i)
  have hfilt : ComputableInPolyTime
      (fun x : List Bool × ℕ =>
        (BipartitePerfectMatching.maximumMatching x.1 x.2).filter fun e =>
          ((altStepRaw x.1 x.2 (BipartitePerfectMatching.maximumMatching x.1 x.2))^[x.2]
            ((List.range x.2).map fun u =>
              !((BipartitePerfectMatching.maximumMatching x.1 x.2).any fun f => f.1 == u))).getD
            e.1 false)
      encIn BipartitePerfectMatching.encUnaryEdges := by
    apply filterWithInput hM
    exact bitsGetDWithInput (hLstar.comp (fst encIn (encPair encUnary encUnary)))
      ((snd encIn (encPair encUnary encUnary)).fst') false
  exact hperf.ite hM hfilt

end ThresholdMatchingPolyTime


end Papers.arxiv_2409_01963
