module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07857.PartitionedRules
public import Papers.arxiv_2401_07857.MoveLaws
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Correspondence Between Multiset C-Realizability and State C*-Realizability

Equivalence between unit-step multiset realizability (`IsCZ6Realizable`, `IsCZ3Realizable`) and
state realizability (`IsCStarZ6Realizable`, `IsCStarZ3Realizable`) up to coordinate permutation,
together with untangled-tree trajectory lifting and the 10-entry zero-sum pairing benchmark from
Borobia and Canogar (`arXiv:2401.07857v1`).

## Main declarations

* `Papers.arxiv_2401_07857.IntTupleState.toMultisetCollection`,
  `Papers.arxiv_2401_07857.toMultisetCollection_initialState`,
  `Papers.arxiv_2401_07857.toMultisetCollection_singleTupleState`
* `Papers.arxiv_2401_07857.StateMove.unitCZ6Step_of_isValid`,
  `Papers.arxiv_2401_07857.StateMove.unitCZ3Step_of_isValid`,
  `Papers.arxiv_2401_07857.IsCStarZ6RealizableList.isCZ6Realizable`,
  `Papers.arxiv_2401_07857.IsCStarZ3RealizableList.isCZ3Realizable`
* `Papers.arxiv_2401_07857.IsCStarZ6RealizableList.append`,
  `Papers.arxiv_2401_07857.IsCStarZ3RealizableList.append`,
  `Papers.arxiv_2401_07857.isCZ6Realizable_iff_exists_list`,
  `Papers.arxiv_2401_07857.isCZ3Realizable_iff_exists_list`
* `Papers.arxiv_2401_07857.isCZ6Realizable_ofFn_iff_exists_perm`,
  `Papers.arxiv_2401_07857.isCZ3Realizable_ofFn_iff_exists_perm`
* `Papers.arxiv_2401_07857.untangledExamplePhiA`,
  `Papers.arxiv_2401_07857.untangledExamplePhiB`,
  `Papers.arxiv_2401_07857.untangledExamplePhiC2`,
  `Papers.arxiv_2401_07857.untangledExamplePhiD2`,
  `Papers.arxiv_2401_07857.untangledExamplePhiE2`,
  `Papers.arxiv_2401_07857.untangledExamplePhiF1`,
  `Papers.arxiv_2401_07857.untangledExamplePhiG1`,
  `Papers.arxiv_2401_07857.untangledExample_trajectory`,
  `Papers.arxiv_2401_07857.isCStarZ3RealizableList_untangledExample`,
  `Papers.arxiv_2401_07857.isCZ3Realizable_five_to_neg_five`,
  `Papers.arxiv_2401_07857.isCZ6Realizable_five_to_neg_five`

## Source correspondence

* Section 4 (`main.tex:454-462`, , Lemma 16 sufficiency):
  `IntTupleState.toMultisetCollection`, `StateMove.unitCZ6Step_of_isValid`,
  `StateMove.unitCZ3Step_of_isValid`, `IsCStarZ6RealizableList.isCZ6Realizable`,
  `IsCStarZ3RealizableList.isCZ3Realizable`.
* Section 4 (`main.tex:463-747`, , Lemma 16 necessity and equivalence;
  `main.tex:762-764`, , Lemma 17):
  `IsCStarZ6RealizableList.append`, `IsCStarZ3RealizableList.append`,
  `isCZ6Realizable_iff_exists_list`, `isCZ3Realizable_iff_exists_list`,
  `isCZ6Realizable_ofFn_iff_exists_perm`, `isCZ3Realizable_ofFn_iff_exists_perm`.
* Section 4 (`main.tex:469-735`, ,
  , , Figures 1 and 2):
  `untangledExamplePhiA`, `untangledExamplePhiB`, `untangledExamplePhiC2`,
  `untangledExamplePhiD2`, `untangledExamplePhiE2`, `untangledExamplePhiF1`,
  `untangledExamplePhiG1`, `untangledExample_trajectory`,
  `isCStarZ3RealizableList_untangledExample`, `isCZ3Realizable_five_to_neg_five`,
  `isCZ6Realizable_five_to_neg_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07857

open Matrix

/-! ### 1. State-to-Multiset Collection Map and Sufficiency -/

/-- Forget both the ordering of component tuples and the ordering of entries within each tuple,
mapping an integer-tuple state to a multiset of integer multisets. -/
def IntTupleState.toMultisetCollection (Φ : IntTupleState) : Multiset (Multiset ℤ) :=
  Multiset.ofList (Φ.tuples.map Multiset.ofList)

theorem IntTupleState.toMultisetCollection_def (Φ : IntTupleState) :
    Φ.toMultisetCollection = Multiset.ofList (Φ.tuples.map Multiset.ofList) := by rfl

@[simp, grind =] theorem IntTupleState.toMultisetCollection_mk (ts : List (List ℤ)) :
    (⟨ts⟩ : IntTupleState).toMultisetCollection = Multiset.ofList (ts.map Multiset.ofList) := by
  rfl

@[simp, grind =] theorem toMultisetCollection_initialState (n : ℕ) :
    (initialState n).toMultisetCollection = Multiset.replicate n {0} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [IntTupleState.toMultisetCollection_def, initialState_tuples] at ih
    rw [IntTupleState.toMultisetCollection_def, initialState_tuples, List.replicate_succ,
      List.map_cons, ← Multiset.cons_coe, ih, Multiset.replicate_succ]
    rfl

@[simp, grind =] theorem toMultisetCollection_singleTupleState (l : List ℤ) :
    (singleTupleState l).toMultisetCollection = {(l : Multiset ℤ)} := by
  simp [IntTupleState.toMultisetCollection_def]

private theorem coe_list_eq_cons_eraseIdx {α : Type*} :
    ∀ (l : List α) (a : ℕ) (ha : a < l.length),
      (l : Multiset α) = l[a] ::ₘ (l.eraseIdx a : Multiset α)
  | [], _, ha => by simp at ha
  | _ :: _, 0, _ => rfl
  | x :: xs, a + 1, ha => by
    simp only [List.length_cons] at ha
    rw [← Multiset.cons_coe, List.getElem_cons_succ, List.eraseIdx_cons_succ, ← Multiset.cons_coe,
      coe_list_eq_cons_eraseIdx xs a (by omega), Multiset.cons_swap]

private theorem coe_list_set_eq_cons_eraseIdx {α : Type*} :
    ∀ (l : List α) (a : ℕ) (_ha : a < l.length) (u : α),
      (l.set a u : Multiset α) = u ::ₘ (l.eraseIdx a : Multiset α)
  | [], _, ha, _ => by simp at ha
  | _ :: _, 0, _, _ => rfl
  | x :: xs, a + 1, ha, u => by
    simp only [List.length_cons] at ha
    rw [List.set_cons_succ, ← Multiset.cons_coe, List.eraseIdx_cons_succ, ← Multiset.cons_coe,
      coe_list_set_eq_cons_eraseIdx xs a (by omega) u, Multiset.cons_swap]

private theorem exists_multiset_decomp_pair :
    ∀ (l : List ℤ) (a b : ℕ) (ha : a < l.length) (hb : b < l.length),
      a ≠ b → ∀ (u w : ℤ), ∃ Δ : Multiset ℤ,
        (l : Multiset ℤ) = l[a] ::ₘ l[b] ::ₘ Δ ∧
          ((l.set a u).set b w : Multiset ℤ) = u ::ₘ w ::ₘ Δ
  | [], _, _, ha, _, _, _, _ => by simp at ha
  | _ :: _, 0, 0, _, _, hab, _, _ => absurd rfl hab
  | x :: xs, 0, b + 1, _, hb, _, u, w => by
    simp only [List.length_cons] at hb
    have hb' : b < xs.length := by omega
    refine ⟨(xs.eraseIdx b : Multiset ℤ), ?_, ?_⟩
    · rw [List.getElem_cons_zero, List.getElem_cons_succ, ← Multiset.cons_coe,
        coe_list_eq_cons_eraseIdx xs b hb']
    · rw [List.set_cons_zero, List.set_cons_succ, ← Multiset.cons_coe,
        coe_list_set_eq_cons_eraseIdx xs b hb' w]
  | x :: xs, a + 1, 0, ha, _, _, u, w => by
    simp only [List.length_cons] at ha
    have ha' : a < xs.length := by omega
    refine ⟨(xs.eraseIdx a : Multiset ℤ), ?_, ?_⟩
    · rw [List.getElem_cons_succ, List.getElem_cons_zero, ← Multiset.cons_coe,
        coe_list_eq_cons_eraseIdx xs a ha', Multiset.cons_swap]
    · rw [List.set_cons_succ, List.set_cons_zero, ← Multiset.cons_coe,
        coe_list_set_eq_cons_eraseIdx xs a ha' u, Multiset.cons_swap]
  | x :: xs, a + 1, b + 1, ha, hb, hab, u, w => by
    simp only [List.length_cons] at ha hb
    obtain ⟨Δ, h1, h2⟩ := exists_multiset_decomp_pair xs a b (by omega) (by omega)
      (fun h ↦ hab (congrArg Nat.succ h)) u w
    refine ⟨x ::ₘ Δ, ?_, ?_⟩
    · rw [List.getElem_cons_succ, List.getElem_cons_succ, ← Multiset.cons_coe, h1,
        Multiset.cons_swap x, Multiset.cons_swap x]
    · rw [List.set_cons_succ, List.set_cons_succ, ← Multiset.cons_coe, h2,
        Multiset.cons_swap x, Multiset.cons_swap x]

private theorem tuples_setEntry_eq_set :
    ∀ (ts : List (List ℤ)) (k : ℕ) (hk : k < ts.flatten.length) (v : ℤ),
      ((⟨ts⟩ : IntTupleState).setEntry k v).tuples =
        ts.set ((⟨ts⟩ : IntTupleState).tupleIdx k)
          ((ts[(⟨ts⟩ : IntTupleState).tupleIdx k]'(IntTupleState.tupleIdx_lt_length hk)).set
            (k - ((⟨ts⟩ : IntTupleState).sizes.take ((⟨ts⟩ : IntTupleState).tupleIdx k)).sum) v)
  | [], _, hk, _ => by simp at hk
  | t :: ts, k, hk, v => by
    have hk_tot : k < (⟨t :: ts⟩ : IntTupleState).totalLen := hk
    have hk_sum : k < t.length + ts.flatten.length := by
      simpa [List.flatten_cons, List.length_append] using hk
    by_cases hkt : k < t.length
    · have hlen : (t.set k v).length = t.length := List.length_set
      have hidx : (⟨t :: ts⟩ : IntTupleState).tupleIdx k = 0 :=
        ((⟨t :: ts⟩ : IntTupleState).tupleIdx_eq_iff hk_tot (by simp)).mpr
          ⟨by simp, by simp [hkt]⟩
      rw [IntTupleState.setEntry_def]
      simp only [IntTupleState.sizes_mk, List.map_cons, IntTupleState.flatten_mk,
        List.flatten_cons, List.set_append_left _ _ hkt, IntTupleState.ofSizesFlat_cons, hidx,
        List.take_zero, List.sum_nil, Nat.sub_zero, List.getElem_cons_zero, List.set_cons_zero]
      rw [← hlen, List.take_left, List.drop_left]
      exact congrArg (t.set k v :: ·)
        (congrArg IntTupleState.tuples (IntTupleState.ofSizesFlat_sizes_flatten ⟨ts⟩))
    · have hk' : k - t.length < ts.flatten.length := by omega
      have ih := tuples_setEntry_eq_set ts (k - t.length) hk' v
      have hm' : (⟨ts⟩ : IntTupleState).tupleIdx (k - t.length) < ts.length :=
        (⟨ts⟩ : IntTupleState).tupleIdx_lt_length hk'
      have hb' := (⟨ts⟩ : IntTupleState).tupleIdx_bounds hk'
      have hidx : (⟨t :: ts⟩ : IntTupleState).tupleIdx k =
          (⟨ts⟩ : IntTupleState).tupleIdx (k - t.length) + 1 := by
        rw [(⟨t :: ts⟩ : IntTupleState).tupleIdx_eq_iff hk_tot
          (by simp only [IntTupleState.numTuples_mk, List.length_cons]; omega)]
        simp only [IntTupleState.sizes_mk, List.map_cons, List.take_succ_cons, List.sum_cons]
          at hb' ⊢
        omega
      rw [IntTupleState.setEntry_def]
      simp only [IntTupleState.sizes_mk, List.map_cons, IntTupleState.flatten_mk,
        List.flatten_cons, List.set_append_right _ _ (Nat.le_of_not_lt hkt),
        IntTupleState.ofSizesFlat_cons, List.take_left, List.drop_left]
      rw [← IntTupleState.sizes_mk ts, ← IntTupleState.flatten_mk ts,
        ← IntTupleState.setEntry_def, ih]
      simp only [hidx, IntTupleState.sizes_mk, List.set_cons_succ,
        List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      congr 3; omega

private theorem tuples_setEntry {Φ : IntTupleState} {k : ℕ} (hk : k < Φ.totalLen) (v : ℤ) :
    (Φ.setEntry k v).tuples = Φ.tuples.set (Φ.tupleIdx k)
      ((Φ.tuples[Φ.tupleIdx k]'(Φ.tupleIdx_lt_length hk)).set
        (k - (Φ.sizes.take (Φ.tupleIdx k)).sum) v) :=
  tuples_setEntry_eq_set Φ.tuples k hk v

private theorem toMultisetCollection_tuples_set {Φ : IntTupleState} {m : ℕ}
    (hm : m < Φ.tuples.length) (t' : List ℤ) :
    ∃ R : Multiset (Multiset ℤ),
      Φ.toMultisetCollection = (Φ.tuples[m]'hm : Multiset ℤ) ::ₘ R ∧
        (⟨Φ.tuples.set m t'⟩ : IntTupleState).toMultisetCollection = (t' : Multiset ℤ) ::ₘ R := by
  let L := Φ.tuples.map Multiset.ofList
  have hmL : m < L.length := by simpa [L] using hm
  refine ⟨(L.eraseIdx m : Multiset (Multiset ℤ)), ?_, ?_⟩
  · simpa [IntTupleState.toMultisetCollection_def, L] using coe_list_eq_cons_eraseIdx L m hmL
  · rw [IntTupleState.toMultisetCollection_mk, List.map_set]
    exact coe_list_set_eq_cons_eraseIdx L m hmL (t' : Multiset ℤ)

private theorem toMultisetCollection_apply_type1 {Φ : IntTupleState} {d : ℕ}
    (hd : d + 1 < Φ.numTuples) :
    ∃ (Γ₁ Γ₂ : Multiset ℤ) (R : Multiset (Multiset ℤ)),
      Φ.toMultisetCollection = Γ₁ ::ₘ Γ₂ ::ₘ R ∧
        ((StateMove.type1 d).apply Φ).toMultisetCollection = (Γ₁ + Γ₂) ::ₘ R := by
  have hd_len : d + 1 < Φ.tuples.length := hd
  have hd0 : d < Φ.tuples.length := by omega
  let t₁ := Φ.tuples[d]'hd0
  let t₂ := Φ.tuples[d + 1]'hd_len
  let A : Multiset (Multiset ℤ) := Multiset.ofList ((Φ.tuples.take d).map Multiset.ofList)
  let B : Multiset (Multiset ℤ) := Multiset.ofList ((Φ.tuples.drop (d + 2)).map Multiset.ofList)
  have hsplit : Φ.tuples = Φ.tuples.take d ++ [t₁, t₂] ++ Φ.tuples.drop (d + 2) := by
    conv_lhs => rw [← List.take_append_drop d Φ.tuples]
    rw [List.drop_eq_getElem_cons hd0, List.drop_eq_getElem_cons hd_len]
    simp [t₁, t₂, List.append_assoc]
  refine ⟨(t₁ : Multiset ℤ), (t₂ : Multiset ℤ), A + B, ?_, ?_⟩
  · rw [IntTupleState.toMultisetCollection_def, hsplit]
    simp only [List.map_append, List.map_cons, List.map_nil, ← Multiset.coe_add,
      ← Multiset.cons_coe, Multiset.coe_nil]
    change (A + ((t₁ : Multiset ℤ) ::ₘ (t₂ : Multiset ℤ) ::ₘ 0)) + B =
      (t₁ : Multiset ℤ) ::ₘ (t₂ : Multiset ℤ) ::ₘ (A + B)
    rw [add_comm A, add_assoc, Multiset.cons_add, Multiset.cons_add, zero_add]
  · rw [IntTupleState.toMultisetCollection_def, StateMove.tuples_apply_type1_of_lt hd]
    simp only [List.map_append, List.map_cons, List.map_nil, ← Multiset.coe_add,
      ← Multiset.cons_coe, Multiset.coe_nil]
    change (A + (((t₁ : Multiset ℤ) + (t₂ : Multiset ℤ)) ::ₘ 0)) + B =
      ((t₁ : Multiset ℤ) + (t₂ : Multiset ℤ)) ::ₘ (A + B)
    rw [add_comm A, add_assoc, Multiset.cons_add, zero_add]

private theorem isOrderedPerronRoot_tuple_of_isDominantPos {Φ : IntTupleState} {i : ℕ}
    (hi_dom : Φ.IsDominantPos i) :
    IsOrderedPerronRoot
      (Φ.tuples[Φ.tupleIdx i]'(Φ.tupleIdx_lt_length hi_dom.lt) : Multiset ℤ) (Φ.entry i) := by
  obtain ⟨hi, hdom⟩ := (Φ.isDominantPos_def i).mp hi_dom
  rw [isOrderedPerronRoot_iff]
  refine ⟨Multiset.mem_coe.mpr (Φ.entry_mem_tuple hi), fun x hx ↦ ?_⟩
  rw [Φ.entry_eq_tuple_getElem hi]
  exact hdom.abs_le (Multiset.mem_coe.mp hx)

private theorem toMultisetCollection_pair_update {Φ : IntTupleState} {i j : ℕ}
    (hij : i ≠ j) (hst : Φ.SameTuple i j) (hi_dom : Φ.IsDominantPos i) (δ : ℤ) :
    ∃ (Δ : Multiset ℤ) (R : Multiset (Multiset ℤ)),
      Φ.toMultisetCollection = (Φ.entry i ::ₘ Φ.entry j ::ₘ Δ) ::ₘ R ∧
        ((Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j + δ)).toMultisetCollection =
          ((Φ.entry i + 1) ::ₘ (Φ.entry j + δ) ::ₘ Δ) ::ₘ R ∧
        IsOrderedPerronRoot (Φ.entry i ::ₘ Φ.entry j ::ₘ Δ) (Φ.entry i) := by
  have hi := hst.left_lt
  have hj := hst.right_lt
  let m := Φ.tupleIdx i
  have hm : m < Φ.tuples.length := Φ.tupleIdx_lt_length hi
  have hmj : Φ.tupleIdx j = m := hst.tupleIdx_eq.symm
  let t := Φ.tuples[m]'hm
  let loc_i := i - (Φ.sizes.take m).sum
  let loc_j := j - (Φ.sizes.take m).sum
  have hli : loc_i < t.length := Φ.tupleOffset_lt hi
  have hlj : loc_j < t.length := by
    have := Φ.tupleOffset_lt hj; simpa [t, loc_j, hmj] using this
  have hbi : (Φ.sizes.take m).sum ≤ i := (Φ.tupleIdx_bounds hi).1
  have hbj : (Φ.sizes.take m).sum ≤ j := by
    have := (Φ.tupleIdx_bounds hj).1; simpa [hmj] using this
  have hloc_ne : loc_i ≠ loc_j := by dsimp only [loc_i, loc_j]; omega
  have hti : t[loc_i]'hli = Φ.entry i := (Φ.entry_eq_tuple_getElem hi).symm
  have hcongr : ∀ (m₁ m₂ r₁ r₂ : ℕ) (hm₁ : m₁ < Φ.tuples.length) (hm₂ : m₂ < Φ.tuples.length)
      (hr₁ : r₁ < (Φ.tuples[m₁]'hm₁).length) (hr₂ : r₂ < (Φ.tuples[m₂]'hm₂).length),
      m₁ = m₂ → r₁ = r₂ → (Φ.tuples[m₁]'hm₁)[r₁]'hr₁ = (Φ.tuples[m₂]'hm₂)[r₂]'hr₂ := by
    rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
  have htj : t[loc_j]'hlj = Φ.entry j := by
    rw [Φ.entry_eq_tuple_getElem hj]
    exact hcongr m (Φ.tupleIdx j) loc_j _ hm (Φ.tupleIdx_lt_length hj) hlj
      (Φ.tupleOffset_lt hj) hmj.symm (by dsimp only [loc_j]; rw [hmj])
  obtain ⟨Δ, hΔ1, hΔ2⟩ :=
    exists_multiset_decomp_pair t loc_i loc_j hli hlj hloc_ne (Φ.entry i + 1) (Φ.entry j + δ)
  rw [hti, htj] at hΔ1
  let Φ₁ := Φ.setEntry i (Φ.entry i + 1)
  have ht1 : Φ₁.tuples = Φ.tuples.set m (t.set loc_i (Φ.entry i + 1)) :=
    tuples_setEntry hi (Φ.entry i + 1)
  have hj1 : j < Φ₁.totalLen := by simpa [Φ₁] using hj
  have hidx1 : Φ₁.tupleIdx j = m := by simp [Φ₁, hmj]
  have hget1 : Φ₁.tuples[Φ₁.tupleIdx j]'(Φ₁.tupleIdx_lt_length hj1) =
      t.set loc_i (Φ.entry i + 1) := by
    rw [List.getElem_eq_iff, ht1, hidx1, List.getElem?_set_self hm]
  have hoff1 : j - (Φ₁.sizes.take (Φ₁.tupleIdx j)).sum = loc_j := by simp [Φ₁, hidx1, loc_j]
  have ht2 : (Φ₁.setEntry j (Φ.entry j + δ)).tuples =
      Φ.tuples.set m ((t.set loc_i (Φ.entry i + 1)).set loc_j (Φ.entry j + δ)) := by
    rw [tuples_setEntry hj1 (Φ.entry j + δ), hget1, hoff1, ht1, hidx1, List.set_set]
  obtain ⟨R, hR1, hR2⟩ := toMultisetCollection_tuples_set hm
    ((t.set loc_i (Φ.entry i + 1)).set loc_j (Φ.entry j + δ))
  have hr : IsOrderedPerronRoot (Φ.entry i ::ₘ Φ.entry j ::ₘ Δ) (Φ.entry i) := by
    have hr0 := isOrderedPerronRoot_tuple_of_isDominantPos hi_dom
    rwa [show (Φ.tuples[Φ.tupleIdx i]'(Φ.tupleIdx_lt_length hi_dom.lt) : Multiset ℤ) =
      (t : Multiset ℤ) from rfl, hΔ1] at hr0
  refine ⟨Δ, R, ?_, ?_, hr⟩
  · rw [hR1, ← hΔ1]
  · have hEq : (Φ₁.setEntry j (Φ.entry j + δ)) =
        ⟨Φ.tuples.set m ((t.set loc_i (Φ.entry i + 1)).set loc_j (Φ.entry j + δ))⟩ := by
      ext1; exact ht2
    rw [hEq, hR2, hΔ2]

namespace StateMove

/-- Every valid move of types 1–3 on `Φ` induces a single `UnitCZ3Step` on the associated
multiset collection. -/
theorem unitCZ3Step_of_isValid {M : StateMove} {Φ : IntTupleState}
    (h13 : M.isType1To3) (hV : M.IsValid Φ) :
    UnitCZ3Step Φ.toMultisetCollection (M.apply Φ).toMultisetCollection := by
  cases M with
  | type1 d =>
    obtain ⟨Γ₁, Γ₂, R, h1, h2⟩ := toMultisetCollection_apply_type1 hV
    rw [h1, h2]
    exact .join Γ₁ Γ₂ R
  | type2 i =>
    have hi := hV.lt
    let m := Φ.tupleIdx i
    have hm : m < Φ.tuples.length := Φ.tupleIdx_lt_length hi
    let t := Φ.tuples[m]'hm
    let loc := i - (Φ.sizes.take m).sum
    have hloc : loc < t.length := Φ.tupleOffset_lt hi
    have hti : t[loc]'hloc = Φ.entry i := (Φ.entry_eq_tuple_getElem hi).symm
    let Δ : Multiset ℤ := (t.eraseIdx loc : Multiset ℤ)
    have ht1 : (t : Multiset ℤ) = Φ.entry i ::ₘ Δ := by
      rw [← hti]; exact coe_list_eq_cons_eraseIdx t loc hloc
    have ht2 : (t.set loc (Φ.entry i + 1) : Multiset ℤ) = (Φ.entry i + 1) ::ₘ Δ :=
      coe_list_set_eq_cons_eraseIdx t loc hloc (Φ.entry i + 1)
    obtain ⟨R, hR1, hR2⟩ := toMultisetCollection_tuples_set hm (t.set loc (Φ.entry i + 1))
    have happ : (type2 i).apply Φ = ⟨Φ.tuples.set m (t.set loc (Φ.entry i + 1))⟩ := by
      rw [apply_type2_eq_setEntry hi]; ext1
      exact tuples_setEntry hi (Φ.entry i + 1)
    have hr := isOrderedPerronRoot_tuple_of_isDominantPos hV
    rw [show (Φ.tuples[Φ.tupleIdx i]'(Φ.tupleIdx_lt_length hV.lt) : Multiset ℤ) =
      (t : Multiset ℤ) from rfl, ht1] at hr
    rw [hR1, show (Φ.tuples[m]'hm : Multiset ℤ) = (t : Multiset ℤ) from rfl, ht1,
      happ, hR2, ht2]
    exact .rule_ii R hr
  | type3 i j =>
    rcases hV with ⟨hij, hst, hi_dom, hj_le⟩
    obtain ⟨Δ, R, h1, h2, hr⟩ := toMultisetCollection_pair_update hij hst hi_dom (-1)
    rw [apply_type3_eq_setEntry hst.left_lt hst.right_lt hij, sub_eq_add_neg, h1, h2]
    simpa [sub_eq_add_neg] using UnitCZ3Step.rule_iii R hr hj_le
  | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd h13 id

/-- Every valid move on `Φ` induces a single `UnitCZ6Step` on the associated multiset
collection. -/
theorem unitCZ6Step_of_isValid {M : StateMove} {Φ : IntTupleState} (hV : M.IsValid Φ) :
    UnitCZ6Step Φ.toMultisetCollection (M.apply Φ).toMultisetCollection := by
  cases M with
  | type1 d | type2 d | type3 d _ =>
    exact (unitCZ3Step_of_isValid (by simp) hV).unitCZ6Step
  | type4 i j =>
    rcases hV with ⟨hij, hst, hi_dom, hj_pos⟩
    obtain ⟨Δ, R, h1, h2, hr⟩ := toMultisetCollection_pair_update hij hst hi_dom (-1)
    rw [apply_type4_eq_setEntry hst.left_lt hst.right_lt hij, sub_eq_add_neg, h1, h2]
    simpa [sub_eq_add_neg] using UnitCZ6Step.rule_iv R hr hj_pos
  | type5 i j =>
    rcases hV with ⟨hij, hst, hi_dom, hj_neg⟩
    obtain ⟨Δ, R, h1, h2, hr⟩ := toMultisetCollection_pair_update hij hst hi_dom 1
    rw [apply_type5_eq_setEntry hst.left_lt hst.right_lt hij, h1, h2]
    exact .rule_v R hr hj_neg
  | type6 i j =>
    rcases hV with ⟨hij, hst, hi_dom, hj_nonneg⟩
    obtain ⟨Δ, R, h1, h2, hr⟩ := toMultisetCollection_pair_update hij hst hi_dom 1
    rw [apply_type6_eq_setEntry hst.left_lt hst.right_lt hij, h1, h2]
    exact .rule_vi R hr hj_nonneg

end StateMove

/-- Every valid move sequence induces a `Relation.ReflTransGen UnitCZ6Step` derivation on
multiset collections. -/
theorem ValidMoveSeq.reflTransGen_unitCZ6Step {Φ Ψ : IntTupleState} {ms : List StateMove}
    (hms : ValidMoveSeq Φ ms Ψ) :
    Relation.ReflTransGen UnitCZ6Step Φ.toMultisetCollection Ψ.toMultisetCollection := by
  induction ms generalizing Φ with
  | nil => cases hms; exact .refl
  | cons M ms ih => exact .head (StateMove.unitCZ6Step_of_isValid hms.1) (ih hms.2)

/-- Every valid move sequence of types 1–3 induces a `Relation.ReflTransGen UnitCZ3Step`
derivation on multiset collections. -/
theorem ValidMoveSeq1To3.reflTransGen_unitCZ3Step {Φ Ψ : IntTupleState} {ms : List StateMove}
    (hms : ValidMoveSeq1To3 Φ ms Ψ) :
    Relation.ReflTransGen UnitCZ3Step Φ.toMultisetCollection Ψ.toMultisetCollection := by
  induction ms generalizing Φ with
  | nil => cases hms; exact .refl
  | cons M ms ih => exact .head (StateMove.unitCZ3Step_of_isValid hms.1 hms.2.1) (ih hms.2.2)

/-- Every $C^*_{\mathbb{Z},6}$-realizable integer list defines a $C_{\mathbb{Z},6}$-realizable
multiset. -/
theorem IsCStarZ6RealizableList.isCZ6Realizable {l : List ℤ}
    (h : IsCStarZ6RealizableList l) : IsCZ6Realizable (l : Multiset ℤ) := by
  obtain ⟨ms, hms⟩ := (isCStarZ6RealizableList_def l).mp h
  rw [isCZ6Realizable_def, Multiset.coe_card]
  simpa using hms.reflTransGen_unitCZ6Step

/-- Every $C^*_{\mathbb{Z},3}$-realizable integer list defines a $C_{\mathbb{Z},3}$-realizable
multiset. -/
theorem IsCStarZ3RealizableList.isCZ3Realizable {l : List ℤ}
    (h : IsCStarZ3RealizableList l) : IsCZ3Realizable (l : Multiset ℤ) := by
  obtain ⟨ms, hms⟩ := (isCStarZ3RealizableList_def l).mp h
  rw [isCZ3Realizable_def, Multiset.coe_card]
  simpa using hms.reflTransGen_unitCZ3Step

/-- Every $C^*_{\mathbb{Z},6}$-realizable $n$-tuple defines a $C_{\mathbb{Z},6}$-realizable
multiset. -/
theorem IsCStarZ6Realizable.isCZ6Realizable {n : ℕ} {v : Fin n → ℤ}
    (h : IsCStarZ6Realizable v) : IsCZ6Realizable (List.ofFn v : Multiset ℤ) :=
  IsCStarZ6RealizableList.isCZ6Realizable ((isCStarZ6Realizable_def v).mp h)

/-- Every $C^*_{\mathbb{Z},3}$-realizable $n$-tuple defines a $C_{\mathbb{Z},3}$-realizable
multiset. -/
theorem IsCStarZ3Realizable.isCZ3Realizable {n : ℕ} {v : Fin n → ℤ}
    (h : IsCStarZ3Realizable v) : IsCZ3Realizable (List.ofFn v : Multiset ℤ) :=
  IsCStarZ3RealizableList.isCZ3Realizable ((isCStarZ3Realizable_def v).mp h)

/-! ### 2. Untangled-Tree Trajectory Lifting and Necessity -/

private theorem isDominantInList_congr {l₁ l₂ : List ℤ} {a₁ a₂ : ℕ}
    (hl : l₁ = l₂) (ha : a₁ = a₂) : IsDominantInList l₁ a₁ ↔ IsDominantInList l₂ a₂ := by
  subst hl ha; rfl

private theorem lt_totalLen_append_right {Φ : IntTupleState} (R : List (List ℤ)) {k : ℕ}
    (hk : k < Φ.totalLen) : k < (⟨Φ.tuples ++ R⟩ : IntTupleState).totalLen := by
  have hsum : (Φ.tuples.map List.length).sum = Φ.totalLen := Φ.sizes_sum
  simp only [IntTupleState.totalLen_mk, List.flatten_append, List.length_append,
    List.length_flatten]
  omega

private theorem entry_append_right {Φ : IntTupleState} (R : List (List ℤ)) {k : ℕ}
    (hk : k < Φ.totalLen) : (⟨Φ.tuples ++ R⟩ : IntTupleState).entry k = Φ.entry k := by
  have hk_app := lt_totalLen_append_right R hk
  rw [IntTupleState.entry_eq_getElem hk_app, IntTupleState.entry_eq_getElem hk]
  simp only [IntTupleState.flatten_mk, List.flatten_append]
  exact List.getElem_append_left hk

private theorem tupleIdx_append_right {Φ : IntTupleState} (R : List (List ℤ)) {k : ℕ}
    (hk : k < Φ.totalLen) : (⟨Φ.tuples ++ R⟩ : IntTupleState).tupleIdx k = Φ.tupleIdx k := by
  have hk_app := lt_totalLen_append_right R hk
  have hm : Φ.tupleIdx k < Φ.tuples.length := Φ.tupleIdx_lt_length hk
  have hm_app : Φ.tupleIdx k < (⟨Φ.tuples ++ R⟩ : IntTupleState).numTuples := by
    simp only [IntTupleState.numTuples_mk, List.length_append]; omega
  rw [(⟨Φ.tuples ++ R⟩ : IntTupleState).tupleIdx_eq_iff hk_app hm_app]
  have hb := Φ.tupleIdx_bounds hk
  have ht1 : (⟨Φ.tuples ++ R⟩ : IntTupleState).sizes.take (Φ.tupleIdx k) =
      Φ.sizes.take (Φ.tupleIdx k) := by
    rw [IntTupleState.sizes_mk, List.map_append]
    exact List.take_append_of_le_length (by simp [hm.le])
  have ht2 : (⟨Φ.tuples ++ R⟩ : IntTupleState).sizes.take (Φ.tupleIdx k + 1) =
      Φ.sizes.take (Φ.tupleIdx k + 1) := by
    rw [IntTupleState.sizes_mk, List.map_append]
    exact List.take_append_of_le_length (by simp; omega)
  rwa [ht1, ht2]

private theorem sameTuple_append_right {Φ : IntTupleState} (R : List (List ℤ)) {i j : ℕ}
    (hst : Φ.SameTuple i j) : (⟨Φ.tuples ++ R⟩ : IntTupleState).SameTuple i j :=
  ⟨lt_totalLen_append_right R hst.left_lt, lt_totalLen_append_right R hst.right_lt, by
    rw [tupleIdx_append_right R hst.left_lt, tupleIdx_append_right R hst.right_lt,
      hst.tupleIdx_eq]⟩

private theorem isDominantPos_append_right {Φ : IntTupleState} (R : List (List ℤ)) {i : ℕ}
    (hdom : Φ.IsDominantPos i) : (⟨Φ.tuples ++ R⟩ : IntTupleState).IsDominantPos i := by
  obtain ⟨hi, hd⟩ := (Φ.isDominantPos_def i).mp hdom
  have hi_app := lt_totalLen_append_right R hi
  rw [IntTupleState.isDominantPos_def]
  refine ⟨hi_app, ?_⟩
  have hidx := tupleIdx_append_right R hi
  have hm : Φ.tupleIdx i < Φ.tuples.length := Φ.tupleIdx_lt_length hi
  have hget : (Φ.tuples ++ R)[(⟨Φ.tuples ++ R⟩ : IntTupleState).tupleIdx i]'(
      IntTupleState.tupleIdx_lt_length hi_app) = Φ.tuples[Φ.tupleIdx i]'hm := by
    rw [List.getElem_eq_iff, hidx, List.getElem?_append_left hm, List.getElem?_eq_getElem hm]
  have htake : (⟨Φ.tuples ++ R⟩ : IntTupleState).sizes.take
      ((⟨Φ.tuples ++ R⟩ : IntTupleState).tupleIdx i) = Φ.sizes.take (Φ.tupleIdx i) := by
    rw [hidx, IntTupleState.sizes_mk, List.map_append]
    exact List.take_append_of_le_length (by simp [hm.le])
  exact (isDominantInList_congr hget (by rw [htake])).mpr hd

private theorem setEntry_append_right {Φ : IntTupleState} (R : List (List ℤ)) {k : ℕ}
    (hk : k < Φ.totalLen) (v : ℤ) :
    (⟨Φ.tuples ++ R⟩ : IntTupleState).setEntry k v = ⟨(Φ.setEntry k v).tuples ++ R⟩ := by
  have hk_app := lt_totalLen_append_right R hk
  ext1
  rw [tuples_setEntry hk_app v, tuples_setEntry hk v]
  have hidx := tupleIdx_append_right R hk
  have hm : Φ.tupleIdx k < Φ.tuples.length := Φ.tupleIdx_lt_length hk
  have hget : (Φ.tuples ++ R)[(⟨Φ.tuples ++ R⟩ : IntTupleState).tupleIdx k]'(
      IntTupleState.tupleIdx_lt_length hk_app) = Φ.tuples[Φ.tupleIdx k]'hm := by
    rw [List.getElem_eq_iff, hidx, List.getElem?_append_left hm, List.getElem?_eq_getElem hm]
  have htake : (⟨Φ.tuples ++ R⟩ : IntTupleState).sizes.take
      ((⟨Φ.tuples ++ R⟩ : IntTupleState).tupleIdx k) = Φ.sizes.take (Φ.tupleIdx k) := by
    rw [hidx, IntTupleState.sizes_mk, List.map_append]
    exact List.take_append_of_le_length (by simp [hm.le])
  rw [hget, htake, hidx, List.set_append_left _ _ hm]

private theorem isValid_append_right {M : StateMove} {Φ : IntTupleState} (R : List (List ℤ))
    (hV : M.IsValid Φ) : M.IsValid ⟨Φ.tuples ++ R⟩ := by
  cases M with
  | type1 d =>
    simp only [StateMove.isValid_type1_iff, IntTupleState.numTuples_mk, List.length_append]
    have : d + 1 < Φ.tuples.length := hV; omega
  | type2 i => exact isDominantPos_append_right R hV
  | type3 i j =>
    rcases hV with ⟨hij, hst, hdom, hj⟩
    exact ⟨hij, sameTuple_append_right R hst, isDominantPos_append_right R hdom,
      by rwa [entry_append_right R hst.right_lt]⟩
  | type4 i j =>
    rcases hV with ⟨hij, hst, hdom, hj⟩
    exact ⟨hij, sameTuple_append_right R hst, isDominantPos_append_right R hdom,
      by rwa [entry_append_right R hst.right_lt]⟩
  | type5 i j =>
    rcases hV with ⟨hij, hst, hdom, hj⟩
    exact ⟨hij, sameTuple_append_right R hst, isDominantPos_append_right R hdom,
      by rwa [entry_append_right R hst.right_lt]⟩
  | type6 i j =>
    rcases hV with ⟨hij, hst, hdom, hj⟩
    exact ⟨hij, sameTuple_append_right R hst, isDominantPos_append_right R hdom,
      by rwa [entry_append_right R hst.right_lt]⟩

private theorem apply_append_right {M : StateMove} {Φ : IntTupleState} (R : List (List ℤ))
    (hA : M.IsAdmissible Φ) : M.apply ⟨Φ.tuples ++ R⟩ = ⟨(M.apply Φ).tuples ++ R⟩ := by
  cases M with
  | type1 d =>
    have hd : d + 1 < Φ.numTuples := hA
    have hd_len : d + 1 < Φ.tuples.length := hd
    have hd0 : d < Φ.tuples.length := by omega
    have hd_app : d + 1 < (⟨Φ.tuples ++ R⟩ : IntTupleState).numTuples := by
      simp only [IntTupleState.numTuples_mk, List.length_append]; omega
    have hd0_app : d < (⟨Φ.tuples ++ R⟩ : IntTupleState).tuples.length := by
      rw [← IntTupleState.numTuples_def]; omega
    have hget0 : (⟨Φ.tuples ++ R⟩ : IntTupleState).tuples[d]'hd0_app =
        Φ.tuples[d]'(by rw [← IntTupleState.numTuples_def]; omega) :=
      List.getElem_append_left hd0
    have hget1 : (⟨Φ.tuples ++ R⟩ : IntTupleState).tuples[d + 1]'hd_app =
        Φ.tuples[d + 1]'hd_len := List.getElem_append_left hd_len
    ext1
    rw [StateMove.tuples_apply_type1_of_lt hd_app, StateMove.tuples_apply_type1_of_lt hd,
      hget0, hget1]
    simp only [List.take_append_of_le_length hd0.le,
      List.drop_append_of_le_length (by omega : d + 2 ≤ Φ.tuples.length), List.append_assoc]
    rfl
  | type2 i =>
    have hi : i < Φ.totalLen := hA
    have hi_app := lt_totalLen_append_right R hi
    rw [StateMove.apply_type2_eq_setEntry hi_app, StateMove.apply_type2_eq_setEntry hi,
      entry_append_right R hi, setEntry_append_right R hi]
  | type3 i j =>
    rcases hA with ⟨hi, hj, hij⟩
    rw [StateMove.apply_type3_eq_setEntry (lt_totalLen_append_right R hi)
        (lt_totalLen_append_right R hj) hij,
      StateMove.apply_type3_eq_setEntry hi hj hij,
      entry_append_right R hi, entry_append_right R hj,
      setEntry_append_right R hi, setEntry_append_right R (by simpa using hj)]
  | type4 i j =>
    rcases hA with ⟨hi, hj, hij⟩
    rw [StateMove.apply_type4_eq_setEntry (lt_totalLen_append_right R hi)
        (lt_totalLen_append_right R hj) hij,
      StateMove.apply_type4_eq_setEntry hi hj hij,
      entry_append_right R hi, entry_append_right R hj,
      setEntry_append_right R hi, setEntry_append_right R (by simpa using hj)]
  | type5 i j =>
    rcases hA with ⟨hi, hj, hij⟩
    rw [StateMove.apply_type5_eq_setEntry (lt_totalLen_append_right R hi)
        (lt_totalLen_append_right R hj) hij,
      StateMove.apply_type5_eq_setEntry hi hj hij,
      entry_append_right R hi, entry_append_right R hj,
      setEntry_append_right R hi, setEntry_append_right R (by simpa using hj)]
  | type6 i j =>
    rcases hA with ⟨hi, hj, hij⟩
    rw [StateMove.apply_type6_eq_setEntry (lt_totalLen_append_right R hi)
        (lt_totalLen_append_right R hj) hij,
      StateMove.apply_type6_eq_setEntry hi hj hij,
      entry_append_right R hi, entry_append_right R hj,
      setEntry_append_right R hi, setEntry_append_right R (by simpa using hj)]

private theorem validMoveSeq_append_right {Φ Ψ : IntTupleState} {ms : List StateMove}
    (R : List (List ℤ)) (hms : ValidMoveSeq Φ ms Ψ) :
    ValidMoveSeq ⟨Φ.tuples ++ R⟩ ms ⟨Ψ.tuples ++ R⟩ := by
  induction ms generalizing Φ with
  | nil => cases hms; rfl
  | cons M ms ih =>
    refine ⟨isValid_append_right R hms.1, ?_⟩
    rw [apply_append_right R hms.1.isAdmissible]
    exact ih hms.2

private theorem validMoveSeq1To3_append_right {Φ Ψ : IntTupleState} {ms : List StateMove}
    (R : List (List ℤ)) (hms : ValidMoveSeq1To3 Φ ms Ψ) :
    ValidMoveSeq1To3 ⟨Φ.tuples ++ R⟩ ms ⟨Ψ.tuples ++ R⟩ := by
  rw [validMoveSeq1To3_iff] at hms ⊢
  exact ⟨validMoveSeq_append_right R hms.1, hms.2⟩

/-- Shift a `StateMove` across an untouched prepended tuple of length `s`. -/
private def shiftRight (s : ℕ) : StateMove → StateMove
  | .type1 d => .type1 (d + 1)
  | .type2 i => .type2 (s + i)
  | .type3 i j => .type3 (s + i) (s + j)
  | .type4 i j => .type4 (s + i) (s + j)
  | .type5 i j => .type5 (s + i) (s + j)
  | .type6 i j => .type6 (s + i) (s + j)

private theorem isType1To3_shiftRight (s : ℕ) (M : StateMove) :
    (shiftRight s M).isType1To3 ↔ M.isType1To3 := by
  cases M <;> rfl

private theorem lt_totalLen_prepend_left (l₁ : List ℤ) {Φ : IntTupleState} {k : ℕ}
    (hk : k < Φ.totalLen) : l₁.length + k < (⟨l₁ :: Φ.tuples⟩ : IntTupleState).totalLen := by
  have hsum : (Φ.tuples.map List.length).sum = Φ.totalLen := Φ.sizes_sum
  simp only [IntTupleState.totalLen_mk, List.flatten_cons, List.length_append,
    List.length_flatten]
  omega

private theorem entry_prepend_left (l₁ : List ℤ) {Φ : IntTupleState} {k : ℕ}
    (hk : k < Φ.totalLen) :
    (⟨l₁ :: Φ.tuples⟩ : IntTupleState).entry (l₁.length + k) = Φ.entry k := by
  have hk_pre := lt_totalLen_prepend_left l₁ hk
  rw [IntTupleState.entry_eq_getElem hk_pre, IntTupleState.entry_eq_getElem hk]
  simp only [IntTupleState.flatten_mk, List.flatten_cons,
    List.getElem_append_right (Nat.le_add_right l₁.length k), Nat.add_sub_cancel_left]
  rfl

private theorem tupleIdx_prepend_left (l₁ : List ℤ) {Φ : IntTupleState} {k : ℕ}
    (hk : k < Φ.totalLen) :
    (⟨l₁ :: Φ.tuples⟩ : IntTupleState).tupleIdx (l₁.length + k) = Φ.tupleIdx k + 1 := by
  have hk_pre := lt_totalLen_prepend_left l₁ hk
  have hm : Φ.tupleIdx k < Φ.tuples.length := Φ.tupleIdx_lt_length hk
  have hm_pre : Φ.tupleIdx k + 1 < (⟨l₁ :: Φ.tuples⟩ : IntTupleState).numTuples := by
    simp only [IntTupleState.numTuples_mk, List.length_cons]; omega
  rw [(⟨l₁ :: Φ.tuples⟩ : IntTupleState).tupleIdx_eq_iff hk_pre hm_pre]
  have hb := Φ.tupleIdx_bounds hk
  simp only [IntTupleState.sizes_mk, List.map_cons, List.take_succ_cons, List.sum_cons,
    ← IntTupleState.sizes_def]
  omega

private theorem sameTuple_prepend_left (l₁ : List ℤ) {Φ : IntTupleState} {i j : ℕ}
    (hst : Φ.SameTuple i j) :
    (⟨l₁ :: Φ.tuples⟩ : IntTupleState).SameTuple (l₁.length + i) (l₁.length + j) :=
  ⟨lt_totalLen_prepend_left l₁ hst.left_lt, lt_totalLen_prepend_left l₁ hst.right_lt, by
    rw [tupleIdx_prepend_left l₁ hst.left_lt, tupleIdx_prepend_left l₁ hst.right_lt,
      hst.tupleIdx_eq]⟩

private theorem isDominantPos_prepend_left (l₁ : List ℤ) {Φ : IntTupleState} {i : ℕ}
    (hdom : Φ.IsDominantPos i) :
    (⟨l₁ :: Φ.tuples⟩ : IntTupleState).IsDominantPos (l₁.length + i) := by
  obtain ⟨hi, hd⟩ := (Φ.isDominantPos_def i).mp hdom
  have hi_pre := lt_totalLen_prepend_left l₁ hi
  rw [IntTupleState.isDominantPos_def]
  refine ⟨hi_pre, ?_⟩
  have hidx := tupleIdx_prepend_left l₁ hi
  have hm : Φ.tupleIdx i < Φ.tuples.length := Φ.tupleIdx_lt_length hi
  have hget : (l₁ :: Φ.tuples)[(⟨l₁ :: Φ.tuples⟩ : IntTupleState).tupleIdx (l₁.length + i)]'(
      IntTupleState.tupleIdx_lt_length hi_pre) = Φ.tuples[Φ.tupleIdx i]'hm := by
    rw [List.getElem_eq_iff, hidx, List.getElem?_cons_succ, List.getElem?_eq_getElem hm]
  have hsum : l₁.length + i -
      ((⟨l₁ :: Φ.tuples⟩ : IntTupleState).sizes.take
        ((⟨l₁ :: Φ.tuples⟩ : IntTupleState).tupleIdx (l₁.length + i))).sum =
      i - (Φ.sizes.take (Φ.tupleIdx i)).sum := by
    rw [hidx, IntTupleState.sizes_mk, List.map_cons, List.take_succ_cons, List.sum_cons]
    have : Φ.tuples.map List.length = Φ.sizes := rfl
    rw [this]; omega
  exact (isDominantInList_congr hget hsum).mpr hd

private theorem setEntry_prepend_left (l₁ : List ℤ) (Φ : IntTupleState) (k : ℕ) (v : ℤ) :
    (⟨l₁ :: Φ.tuples⟩ : IntTupleState).setEntry (l₁.length + k) v =
      ⟨l₁ :: (Φ.setEntry k v).tuples⟩ := by
  rw [IntTupleState.setEntry_def, IntTupleState.setEntry_def]
  ext1
  simp only [IntTupleState.sizes_mk, List.map_cons, IntTupleState.flatten_mk, List.flatten_cons,
    List.set_append_right _ _ (Nat.le_add_right l₁.length k), Nat.add_sub_cancel_left,
    IntTupleState.ofSizesFlat_cons, List.take_left, List.drop_left]
  rfl

private theorem isValid_prepend_left (l₁ : List ℤ) {M : StateMove} {Φ : IntTupleState}
    (hV : M.IsValid Φ) : (shiftRight l₁.length M).IsValid ⟨l₁ :: Φ.tuples⟩ := by
  cases M with
  | type1 d =>
    simp only [shiftRight, StateMove.isValid_type1_iff, IntTupleState.numTuples_mk,
      List.length_cons]
    have : d + 1 < Φ.tuples.length := hV; omega
  | type2 i => exact isDominantPos_prepend_left l₁ hV
  | type3 i j =>
    rcases hV with ⟨hij, hst, hdom, hj⟩
    exact ⟨by omega, sameTuple_prepend_left l₁ hst, isDominantPos_prepend_left l₁ hdom,
      by rwa [entry_prepend_left l₁ hst.right_lt]⟩
  | type4 i j =>
    rcases hV with ⟨hij, hst, hdom, hj⟩
    exact ⟨by omega, sameTuple_prepend_left l₁ hst, isDominantPos_prepend_left l₁ hdom,
      by rwa [entry_prepend_left l₁ hst.right_lt]⟩
  | type5 i j =>
    rcases hV with ⟨hij, hst, hdom, hj⟩
    exact ⟨by omega, sameTuple_prepend_left l₁ hst, isDominantPos_prepend_left l₁ hdom,
      by rwa [entry_prepend_left l₁ hst.right_lt]⟩
  | type6 i j =>
    rcases hV with ⟨hij, hst, hdom, hj⟩
    exact ⟨by omega, sameTuple_prepend_left l₁ hst, isDominantPos_prepend_left l₁ hdom,
      by rwa [entry_prepend_left l₁ hst.right_lt]⟩

private theorem apply_prepend_left (l₁ : List ℤ) {M : StateMove} {Φ : IntTupleState}
    (hA : M.IsAdmissible Φ) :
    (shiftRight l₁.length M).apply ⟨l₁ :: Φ.tuples⟩ = ⟨l₁ :: (M.apply Φ).tuples⟩ := by
  cases M with
  | type1 d => rcases Φ with ⟨_ | ⟨t₂, ts⟩⟩ <;> rfl
  | type2 i =>
    have hi : i < Φ.totalLen := hA
    rw [shiftRight, StateMove.apply_type2_eq_setEntry (lt_totalLen_prepend_left l₁ hi),
      StateMove.apply_type2_eq_setEntry hi, entry_prepend_left l₁ hi, setEntry_prepend_left]
  | type3 i j =>
    rcases hA with ⟨hi, hj, hij⟩
    rw [shiftRight, StateMove.apply_type3_eq_setEntry (lt_totalLen_prepend_left l₁ hi)
        (lt_totalLen_prepend_left l₁ hj) (by omega),
      StateMove.apply_type3_eq_setEntry hi hj hij,
      entry_prepend_left l₁ hi, entry_prepend_left l₁ hj,
      setEntry_prepend_left, setEntry_prepend_left]
  | type4 i j =>
    rcases hA with ⟨hi, hj, hij⟩
    rw [shiftRight, StateMove.apply_type4_eq_setEntry (lt_totalLen_prepend_left l₁ hi)
        (lt_totalLen_prepend_left l₁ hj) (by omega),
      StateMove.apply_type4_eq_setEntry hi hj hij,
      entry_prepend_left l₁ hi, entry_prepend_left l₁ hj,
      setEntry_prepend_left, setEntry_prepend_left]
  | type5 i j =>
    rcases hA with ⟨hi, hj, hij⟩
    rw [shiftRight, StateMove.apply_type5_eq_setEntry (lt_totalLen_prepend_left l₁ hi)
        (lt_totalLen_prepend_left l₁ hj) (by omega),
      StateMove.apply_type5_eq_setEntry hi hj hij,
      entry_prepend_left l₁ hi, entry_prepend_left l₁ hj,
      setEntry_prepend_left, setEntry_prepend_left]
  | type6 i j =>
    rcases hA with ⟨hi, hj, hij⟩
    rw [shiftRight, StateMove.apply_type6_eq_setEntry (lt_totalLen_prepend_left l₁ hi)
        (lt_totalLen_prepend_left l₁ hj) (by omega),
      StateMove.apply_type6_eq_setEntry hi hj hij,
      entry_prepend_left l₁ hi, entry_prepend_left l₁ hj,
      setEntry_prepend_left, setEntry_prepend_left]

private theorem validMoveSeq_prepend_left (l₁ : List ℤ) {Φ Ψ : IntTupleState}
    {ms : List StateMove} (hms : ValidMoveSeq Φ ms Ψ) :
    ValidMoveSeq ⟨l₁ :: Φ.tuples⟩ (ms.map (shiftRight l₁.length)) ⟨l₁ :: Ψ.tuples⟩ := by
  induction ms generalizing Φ with
  | nil => cases hms; rfl
  | cons M ms ih =>
    simp only [List.map_cons, validMoveSeq_cons]
    refine ⟨isValid_prepend_left l₁ hms.1, ?_⟩
    rw [apply_prepend_left l₁ hms.1.isAdmissible]
    exact ih hms.2

private theorem validMoveSeq1To3_prepend_left (l₁ : List ℤ) {Φ Ψ : IntTupleState}
    {ms : List StateMove} (hms : ValidMoveSeq1To3 Φ ms Ψ) :
    ValidMoveSeq1To3 ⟨l₁ :: Φ.tuples⟩ (ms.map (shiftRight l₁.length)) ⟨l₁ :: Ψ.tuples⟩ := by
  rw [validMoveSeq1To3_iff] at hms ⊢
  refine ⟨validMoveSeq_prepend_left l₁ hms.1, fun N hN ↦ ?_⟩
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hN
  exact (isType1To3_shiftRight l₁.length M).mpr (hms.2 M hM)

@[simp] theorem isCStarZ3RealizableList_singleton_zero : IsCStarZ3RealizableList [0] :=
  (isCStarZ3RealizableList_def [0]).mpr ⟨[], rfl⟩

@[simp] theorem isCStarZ6RealizableList_singleton_zero : IsCStarZ6RealizableList [0] :=
  isCStarZ3RealizableList_singleton_zero.isCStarZ6RealizableList

private theorem apply_type1_zero_pair (l₁ l₂ : List ℤ) :
    (StateMove.type1 0).apply ⟨[l₁, l₂]⟩ = singleTupleState (l₁ ++ l₂) := by
  ext1
  rw [StateMove.tuples_apply_type1_of_lt (by simp), singleTupleState_tuples]
  rfl

/-- Untangled binary join closure: concatenating two $C^*_{\mathbb{Z},6}$-realizable lists yields
a $C^*_{\mathbb{Z},6}$-realizable list. -/
theorem IsCStarZ6RealizableList.append {l₁ l₂ : List ℤ}
    (h₁ : IsCStarZ6RealizableList l₁) (h₂ : IsCStarZ6RealizableList l₂) :
    IsCStarZ6RealizableList (l₁ ++ l₂) := by
  obtain ⟨ms₁, hms₁⟩ := (isCStarZ6RealizableList_def l₁).mp h₁
  obtain ⟨ms₂, hms₂⟩ := (isCStarZ6RealizableList_def l₂).mp h₂
  rw [isCStarZ6RealizableList_def]
  refine ⟨ms₁ ++ ms₂.map (shiftRight l₁.length) ++ [StateMove.type1 0], ?_⟩
  have hinit : initialState (l₁ ++ l₂).length =
      ⟨(initialState l₁.length).tuples ++ (initialState l₂.length).tuples⟩ := by
    ext1; simp only [List.length_append, initialState_tuples, List.replicate_add]
  rw [hinit, validMoveSeq_append_iff_exists]
  refine ⟨⟨[l₁, l₂]⟩, ?_, by simp, apply_type1_zero_pair l₁ l₂⟩
  rw [validMoveSeq_append_iff_exists]
  exact ⟨⟨l₁ :: (initialState l₂.length).tuples⟩,
    validMoveSeq_append_right (initialState l₂.length).tuples hms₁,
    validMoveSeq_prepend_left l₁ hms₂⟩

/-- Untangled binary join closure: concatenating two $C^*_{\mathbb{Z},3}$-realizable lists yields
a $C^*_{\mathbb{Z},3}$-realizable list. -/
theorem IsCStarZ3RealizableList.append {l₁ l₂ : List ℤ}
    (h₁ : IsCStarZ3RealizableList l₁) (h₂ : IsCStarZ3RealizableList l₂) :
    IsCStarZ3RealizableList (l₁ ++ l₂) := by
  obtain ⟨ms₁, hms₁⟩ := (isCStarZ3RealizableList_def l₁).mp h₁
  obtain ⟨ms₂, hms₂⟩ := (isCStarZ3RealizableList_def l₂).mp h₂
  rw [isCStarZ3RealizableList_def]
  refine ⟨ms₁ ++ ms₂.map (shiftRight l₁.length) ++ [StateMove.type1 0], ?_⟩
  have hinit : initialState (l₁ ++ l₂).length =
      ⟨(initialState l₁.length).tuples ++ (initialState l₂.length).tuples⟩ := by
    ext1; simp only [List.length_append, initialState_tuples, List.replicate_add]
  rw [hinit, validMoveSeq1To3_append_iff_exists]
  refine ⟨⟨[l₁, l₂]⟩, ?_, trivial, by simp, apply_type1_zero_pair l₁ l₂⟩
  rw [validMoveSeq1To3_append_iff_exists]
  exact ⟨⟨l₁ :: (initialState l₂.length).tuples⟩,
    validMoveSeq1To3_append_right (initialState l₂.length).tuples hms₁,
    validMoveSeq1To3_prepend_left l₁ hms₂⟩

private theorem exists_ne_getElem_of_mem_eraseIdx :
    ∀ (l : List ℤ) (i : ℕ) (a : ℤ), a ∈ l.eraseIdx i →
      ∃ (j : ℕ) (hj : j < l.length), i ≠ j ∧ l[j]'hj = a
  | [], _, _, ha => nomatch ha
  | _ :: xs, 0, _, ha => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact ⟨j + 1, Nat.succ_lt_succ hj, Nat.zero_ne_add_one j, rfl⟩
  | x :: xs, i + 1, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨0, Nat.zero_lt_succ _, Nat.succ_ne_zero i, rfl⟩
    · obtain ⟨j, hj, hij, hget⟩ := exists_ne_getElem_of_mem_eraseIdx xs i a ha'
      exact ⟨j + 1, Nat.succ_lt_succ hj, fun h ↦ hij (Nat.succ.inj h), hget⟩

private theorem exists_distinct_getElem_of_coe_eq_cons₂ (l : List ℤ) {r a : ℤ}
    {Δ : Multiset ℤ} (hl : (l : Multiset ℤ) = r ::ₘ a ::ₘ Δ) :
    ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i ≠ j ∧ l[i]'hi = r ∧ l[j]'hj = a := by
  have hr_mem : r ∈ l := Multiset.mem_coe.mp (by rw [hl]; simp)
  obtain ⟨i, hi, hli⟩ := List.getElem_of_mem hr_mem
  have her : (l.eraseIdx i : Multiset ℤ) = a ::ₘ Δ := by
    have h1 := coe_list_eq_cons_eraseIdx l i hi
    rw [hli, hl] at h1
    exact (Multiset.cons_inj_right r).mp h1.symm
  have ha_mem : a ∈ l.eraseIdx i := Multiset.mem_coe.mp (by rw [her]; simp)
  obtain ⟨j, hj, hij, hlj⟩ := exists_ne_getElem_of_mem_eraseIdx l i a ha_mem
  exact ⟨i, j, hi, hj, hij, hli, hlj⟩

private theorem isDominantPos_singleTupleState {l : List ℤ} {i : ℕ} (hi : i < l.length)
    (hdom : ∀ x ∈ (l : Multiset ℤ), |x| ≤ l[i]'hi) :
    (singleTupleState l).IsDominantPos i := by
  rw [IntTupleState.isDominantPos_def]
  refine ⟨by simpa using hi, ?_⟩
  simp only [tupleIdx_singleTupleState hi, singleTupleState_tuples, List.getElem_cons_zero,
    singleTupleState_sizes, List.take_zero, List.sum_nil, Nat.sub_zero, isDominantInList_iff]
  exact ⟨hi, fun x hx ↦ hdom x (Multiset.mem_coe.mpr hx)⟩

private theorem singleTupleState_step_rule_ii {l : List ℤ} {r : ℤ} {Δ : Multiset ℤ}
    (hl : (l : Multiset ℤ) = r ::ₘ Δ) (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) :
    ∃ (i : ℕ) (l' : List ℤ),
      l'.length = l.length ∧
      (l' : Multiset ℤ) = (r + 1) ::ₘ Δ ∧
      (StateMove.type2 i).IsValid (singleTupleState l) ∧
      (StateMove.type2 i).apply (singleTupleState l) = singleTupleState l' := by
  have hr_mem : r ∈ l := Multiset.mem_coe.mp (by rw [hl]; simp)
  obtain ⟨i, hi, hli⟩ := List.getElem_of_mem hr_mem
  have her : (l.eraseIdx i : Multiset ℤ) = Δ := by
    have h1 := coe_list_eq_cons_eraseIdx l i hi
    rw [hli, hl] at h1
    exact (Multiset.cons_inj_right r).mp h1.symm
  have hdom : (singleTupleState l).IsDominantPos i := by
    refine isDominantPos_singleTupleState hi fun x hx ↦ ?_
    rw [hli]; exact (isOrderedPerronRoot_iff.mp hr).2 x (hl ▸ hx)
  refine ⟨i, l.set i (r + 1), List.length_set, ?_, hdom, ?_⟩
  · rw [coe_list_set_eq_cons_eraseIdx l i hi (r + 1), her]
  · apply IntTupleState.ext_sizes_flatten
    · simp
    · rw [StateMove.flatten_apply_type2 (by simpa using hi), singleTupleState_flatten,
        singleTupleState_flatten, IntTupleState.entry_eq_getElem (by simpa using hi)]
      simp [hli]

private theorem singleTupleState_step_pair_setup {l : List ℤ} {r a : ℤ} {Δ : Multiset ℤ}
    (hl : (l : Multiset ℤ) = r ::ₘ a ::ₘ Δ) (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r)
    (δ : ℤ) :
    ∃ (i j : ℕ), i < l.length ∧ j < l.length ∧
      i ≠ j ∧ (singleTupleState l).SameTuple i j ∧
      (singleTupleState l).IsDominantPos i ∧ (singleTupleState l).entry j = a ∧
      ((l.set i (r + 1)).set j (a + δ) : Multiset ℤ) = (r + 1) ::ₘ (a + δ) ::ₘ Δ ∧
      (singleTupleState l).entry i = r := by
  obtain ⟨i, j, hi, hj, hij, hli, hlj⟩ := exists_distinct_getElem_of_coe_eq_cons₂ l hl
  obtain ⟨Δ', hΔ1, hΔ2⟩ := exists_multiset_decomp_pair l i j hi hj hij (r + 1) (a + δ)
  rw [hli, hlj, hl] at hΔ1
  have hΔ_eq : Δ = Δ' :=
    (Multiset.cons_inj_right a).mp ((Multiset.cons_inj_right r).mp hΔ1)
  subst hΔ_eq
  have hdom : (singleTupleState l).IsDominantPos i := by
    refine isDominantPos_singleTupleState hi fun x hx ↦ ?_
    rw [hli]; exact (isOrderedPerronRoot_iff.mp hr).2 x (hl ▸ hx)
  have hent_i : (singleTupleState l).entry i = r := by
    rw [IntTupleState.entry_eq_getElem (by simpa using hi)]; simpa using hli
  have hent_j : (singleTupleState l).entry j = a := by
    rw [IntTupleState.entry_eq_getElem (by simpa using hj)]; simpa using hlj
  exact ⟨i, j, hi, hj, hij, sameTuple_singleTupleState_iff.mpr ⟨hi, hj⟩, hdom, hent_j,
    hΔ2, hent_i⟩

/-- An integer multiset `Λ` is $C_{\mathbb{Z},6}$-realizable if and only if some list ordering
of `Λ` is $C^*_{\mathbb{Z},6}$-realizable. -/
theorem isCZ6Realizable_iff_exists_list (Λ : Multiset ℤ) :
    IsCZ6Realizable Λ ↔ ∃ l : List ℤ, (l : Multiset ℤ) = Λ ∧ IsCStarZ6RealizableList l := by
  refine ⟨fun hΛ ↦ ?_, fun ⟨l, hEq, hl⟩ ↦ hEq ▸ hl.isCZ6Realizable⟩
  refine IsCZ6Realizable.induction_on (P := fun Γ ↦ ∃ l : List ℤ,
      (l : Multiset ℤ) = Γ ∧ IsCStarZ6RealizableList l) hΛ
    ⟨[0], rfl, isCStarZ6RealizableList_singleton_zero⟩
    (fun _ _ ⟨l₁, hl₁, hr₁⟩ ⟨l₂, hl₂, hr₂⟩ ↦
      ⟨l₁ ++ l₂, by rw [← Multiset.coe_add, hl₁, hl₂], hr₁.append hr₂⟩)
    (fun _ hr ⟨l, hl, hrl⟩ ↦ ?_)
    (fun {r a _} _ hr ha ⟨l, hl, hrl⟩ ↦ ?_)
    (fun {r a _} _ hr ha ⟨l, hl, hrl⟩ ↦ ?_)
    (fun {r a _} _ hr ha ⟨l, hl, hrl⟩ ↦ ?_)
    (fun {r a _} _ hr ha ⟨l, hl, hrl⟩ ↦ ?_)
  · obtain ⟨ms, hms⟩ := (isCStarZ6RealizableList_def l).mp hrl
    obtain ⟨i, l', hlen, hcoe, hV, happ⟩ := singleTupleState_step_rule_ii hl hr
    refine ⟨l', hcoe, (isCStarZ6RealizableList_def l').mpr ⟨ms ++ [StateMove.type2 i], ?_⟩⟩
    rw [hlen, validMoveSeq_append_iff_exists]
    exact ⟨singleTupleState l, hms, by simp [hV, happ]⟩
  · obtain ⟨ms, hms⟩ := (isCStarZ6RealizableList_def l).mp hrl
    obtain ⟨i, j, hi, hj, hij, hst, hdom, hent_j, hcoe, hent_i⟩ :=
      singleTupleState_step_pair_setup hl hr (-1)
    let l' := (l.set i (r + 1)).set j (a - 1)
    have happ : (StateMove.type3 i j).apply (singleTupleState l) = singleTupleState l' := by
      apply IntTupleState.ext_sizes_flatten (by simp [l'])
      rw [StateMove.flatten_apply_type3 (by simpa using hi) (by simpa using hj) hij]
      simp [l', hent_i, hent_j]
    refine ⟨l', by simpa [l', sub_eq_add_neg] using hcoe,
      (isCStarZ6RealizableList_def l').mpr ⟨ms ++ [StateMove.type3 i j], ?_⟩⟩
    rw [show l'.length = l.length by simp [l'], validMoveSeq_append_iff_exists]
    exact ⟨singleTupleState l, hms, ⟨hij, hst, hdom, hent_j ▸ ha⟩, happ⟩
  · obtain ⟨ms, hms⟩ := (isCStarZ6RealizableList_def l).mp hrl
    obtain ⟨i, j, hi, hj, hij, hst, hdom, hent_j, hcoe, hent_i⟩ :=
      singleTupleState_step_pair_setup hl hr (-1)
    let l' := (l.set i (r + 1)).set j (a - 1)
    have happ : (StateMove.type4 i j).apply (singleTupleState l) = singleTupleState l' := by
      apply IntTupleState.ext_sizes_flatten (by simp [l'])
      rw [StateMove.flatten_apply_type4 (by simpa using hi) (by simpa using hj) hij]
      simp [l', hent_i, hent_j]
    refine ⟨l', by simpa [l', sub_eq_add_neg] using hcoe,
      (isCStarZ6RealizableList_def l').mpr ⟨ms ++ [StateMove.type4 i j], ?_⟩⟩
    rw [show l'.length = l.length by simp [l'], validMoveSeq_append_iff_exists]
    exact ⟨singleTupleState l, hms, ⟨hij, hst, hdom, hent_j ▸ ha⟩, happ⟩
  · obtain ⟨ms, hms⟩ := (isCStarZ6RealizableList_def l).mp hrl
    obtain ⟨i, j, hi, hj, hij, hst, hdom, hent_j, hcoe, hent_i⟩ :=
      singleTupleState_step_pair_setup hl hr 1
    let l' := (l.set i (r + 1)).set j (a + 1)
    have happ : (StateMove.type5 i j).apply (singleTupleState l) = singleTupleState l' := by
      apply IntTupleState.ext_sizes_flatten (by simp [l'])
      rw [StateMove.flatten_apply_type5 (by simpa using hi) (by simpa using hj) hij]
      simp [l', hent_i, hent_j]
    refine ⟨l', hcoe, (isCStarZ6RealizableList_def l').mpr ⟨ms ++ [StateMove.type5 i j], ?_⟩⟩
    rw [show l'.length = l.length by simp [l'], validMoveSeq_append_iff_exists]
    exact ⟨singleTupleState l, hms, ⟨hij, hst, hdom, hent_j ▸ ha⟩, happ⟩
  · obtain ⟨ms, hms⟩ := (isCStarZ6RealizableList_def l).mp hrl
    obtain ⟨i, j, hi, hj, hij, hst, hdom, hent_j, hcoe, hent_i⟩ :=
      singleTupleState_step_pair_setup hl hr 1
    let l' := (l.set i (r + 1)).set j (a + 1)
    have happ : (StateMove.type6 i j).apply (singleTupleState l) = singleTupleState l' := by
      apply IntTupleState.ext_sizes_flatten (by simp [l'])
      rw [StateMove.flatten_apply_type6 (by simpa using hi) (by simpa using hj) hij]
      simp [l', hent_i, hent_j]
    refine ⟨l', hcoe, (isCStarZ6RealizableList_def l').mpr ⟨ms ++ [StateMove.type6 i j], ?_⟩⟩
    rw [show l'.length = l.length by simp [l'], validMoveSeq_append_iff_exists]
    exact ⟨singleTupleState l, hms, ⟨hij, hst, hdom, hent_j ▸ ha⟩, happ⟩

/-- An integer multiset `Λ` is $C_{\mathbb{Z},3}$-realizable if and only if some list ordering
of `Λ` is $C^*_{\mathbb{Z},3}$-realizable. -/
theorem isCZ3Realizable_iff_exists_list (Λ : Multiset ℤ) :
    IsCZ3Realizable Λ ↔ ∃ l : List ℤ, (l : Multiset ℤ) = Λ ∧ IsCStarZ3RealizableList l := by
  refine ⟨fun hΛ ↦ ?_, fun ⟨l, hEq, hl⟩ ↦ hEq ▸ hl.isCZ3Realizable⟩
  refine IsCZ3Realizable.induction_on (P := fun Γ ↦ ∃ l : List ℤ,
      (l : Multiset ℤ) = Γ ∧ IsCStarZ3RealizableList l) hΛ
    ⟨[0], rfl, isCStarZ3RealizableList_singleton_zero⟩
    (fun _ _ ⟨l₁, hl₁, hr₁⟩ ⟨l₂, hl₂, hr₂⟩ ↦
      ⟨l₁ ++ l₂, by rw [← Multiset.coe_add, hl₁, hl₂], hr₁.append hr₂⟩)
    (fun _ hr ⟨l, hl, hrl⟩ ↦ ?_)
    (fun {r a _} _ hr ha ⟨l, hl, hrl⟩ ↦ ?_)
  · obtain ⟨ms, hms⟩ := (isCStarZ3RealizableList_def l).mp hrl
    obtain ⟨i, l', hlen, hcoe, hV, happ⟩ := singleTupleState_step_rule_ii hl hr
    refine ⟨l', hcoe, (isCStarZ3RealizableList_def l').mpr ⟨ms ++ [StateMove.type2 i], ?_⟩⟩
    rw [hlen, validMoveSeq1To3_append_iff_exists]
    exact ⟨singleTupleState l, hms, trivial, hV, happ⟩
  · obtain ⟨ms, hms⟩ := (isCStarZ3RealizableList_def l).mp hrl
    obtain ⟨i, j, hi, hj, hij, hst, hdom, hent_j, hcoe, hent_i⟩ :=
      singleTupleState_step_pair_setup hl hr (-1)
    let l' := (l.set i (r + 1)).set j (a - 1)
    have happ : (StateMove.type3 i j).apply (singleTupleState l) = singleTupleState l' := by
      apply IntTupleState.ext_sizes_flatten (by simp [l'])
      rw [StateMove.flatten_apply_type3 (by simpa using hi) (by simpa using hj) hij]
      simp [l', hent_i, hent_j]
    refine ⟨l', by simpa [l', sub_eq_add_neg] using hcoe,
      (isCStarZ3RealizableList_def l').mpr ⟨ms ++ [StateMove.type3 i j], ?_⟩⟩
    rw [show l'.length = l.length by simp [l'], validMoveSeq1To3_append_iff_exists]
    exact ⟨singleTupleState l, hms, trivial, ⟨hij, hst, hdom, hent_j ▸ ha⟩, happ⟩

private def liftFinPermZero {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv i := Fin.cases rfl (fun j ↦ by simp) i
  right_inv i := Fin.cases rfl (fun j ↦ by simp) i

private theorem perm_exists_fin_perm {α : Type*} :
    ∀ {l₁ l₂ : List α} (h : l₁.Perm l₂), ∃ σ : Equiv.Perm (Fin l₁.length),
      ∀ i : Fin l₁.length, l₁[i.1] = l₂[(σ i).1]'(by rw [← h.length_eq]; exact (σ i).2)
  | _, _, .nil => ⟨Equiv.refl (Fin 0), fun i ↦ Fin.elim0 i⟩
  | _, _, .cons x h => by
    obtain ⟨σ, hσ⟩ := perm_exists_fin_perm h
    refine ⟨liftFinPermZero σ, fun i ↦ Fin.cases rfl (fun j ↦ ?_) i⟩
    exact hσ j
  | _, _, .swap x y l => by
    let p0 : Fin (l.length + 2) := ⟨0, by omega⟩
    let p1 : Fin (l.length + 2) := ⟨1, by omega⟩
    refine ⟨Equiv.swap p0 p1, fun ⟨k, hk⟩ ↦ ?_⟩
    rcases k with _ | _ | k
    · simp [p0, p1]
    · simp [p0, p1]
    · have hne0 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ p0 := by simp [p0, Fin.ext_iff]
      have hne1 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ p1 := by simp [p1, Fin.ext_iff]
      have hsw : Equiv.swap p0 p1 ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ :=
        Equiv.swap_apply_of_ne_of_ne hne0 hne1
      simp [hsw]
  | _, _, .trans h₁₂ h₂₃ => by
    obtain ⟨σ₁, hσ₁⟩ := perm_exists_fin_perm h₁₂
    obtain ⟨σ₂, hσ₂⟩ := perm_exists_fin_perm h₂₃
    let e : Fin _ ≃ Fin _ := finCongr h₁₂.length_eq
    refine ⟨σ₁.trans (e.trans (σ₂.trans e.symm)), fun i ↦ ?_⟩
    exact (hσ₁ i).trans (hσ₂ (e (σ₁ i)))

private theorem coe_eq_ofFn_iff_exists_perm {n : ℕ} (l : List ℤ) (v : Fin n → ℤ) :
    (l : Multiset ℤ) = (List.ofFn v : Multiset ℤ) ↔
      ∃ σ : Equiv.Perm (Fin n), l = List.ofFn (v ∘ σ) := by
  rw [Multiset.coe_eq_coe]
  refine ⟨fun hp ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · have hlen : l.length = n := by simpa using hp.length_eq
    obtain ⟨σ₀, hσ₀⟩ := perm_exists_fin_perm hp
    let e : Fin n ≃ Fin l.length := finCongr hlen.symm
    let e₂ : Fin l.length ≃ Fin n := finCongr hlen
    refine ⟨e.trans (σ₀.trans e₂), List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_⟩
    have h := hσ₀ ⟨k, hk₁⟩
    simp only [List.getElem_ofFn, Function.comp_apply] at h ⊢
    exact h.trans (congrArg v (Fin.ext rfl))
  · subst hσ
    have hperm : ((List.finRange n).map σ).Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
        (List.nodup_finRange n)).mpr fun x ↦ by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨σ.symm x, σ.apply_symm_apply x⟩
    simpa [List.ofFn_eq_map, List.map_map] using hperm.map v

/-- Multiset $C_{\mathbb{Z},6}$-realizability of $\{\lambda_1, \dots, \lambda_n\}$ is equivalent
to state $C^*_{\mathbb{Z},6}$-realizability of $(\lambda_{\sigma(1)}, \dots, \lambda_{\sigma(n)})$
for at least one permutation $\sigma$. -/
theorem isCZ6Realizable_ofFn_iff_exists_perm {n : ℕ} (v : Fin n → ℤ) :
    IsCZ6Realizable (List.ofFn v : Multiset ℤ) ↔
      ∃ σ : Equiv.Perm (Fin n), IsCStarZ6Realizable (v ∘ σ) := by
  rw [isCZ6Realizable_iff_exists_list]
  refine ⟨fun ⟨l, hl, hr⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ⟨List.ofFn (v ∘ σ),
    (coe_eq_ofFn_iff_exists_perm _ v).mpr ⟨σ, rfl⟩, (isCStarZ6Realizable_def _).mp hσ⟩⟩
  obtain ⟨σ, rfl⟩ := (coe_eq_ofFn_iff_exists_perm l v).mp hl
  exact ⟨σ, (isCStarZ6Realizable_def _).mpr hr⟩

/-- Multiset $C_{\mathbb{Z},3}$-realizability of $\{\lambda_1, \dots, \lambda_n\}$ is equivalent
to state $C^*_{\mathbb{Z},3}$-realizability of $(\lambda_{\sigma(1)}, \dots, \lambda_{\sigma(n)})$
for at least one permutation $\sigma$. -/
theorem isCZ3Realizable_ofFn_iff_exists_perm {n : ℕ} (v : Fin n → ℤ) :
    IsCZ3Realizable (List.ofFn v : Multiset ℤ) ↔
      ∃ σ : Equiv.Perm (Fin n), IsCStarZ3Realizable (v ∘ σ) := by
  rw [isCZ3Realizable_iff_exists_list]
  refine ⟨fun ⟨l, hl, hr⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ⟨List.ofFn (v ∘ σ),
    (coe_eq_ofFn_iff_exists_perm _ v).mpr ⟨σ, rfl⟩, (isCStarZ3Realizable_def _).mp hσ⟩⟩
  obtain ⟨σ, rfl⟩ := (coe_eq_ofFn_iff_exists_perm l v).mp hl
  exact ⟨σ, (isCStarZ3Realizable_def _).mpr hr⟩

/-! ### 3. Untangled-Tree Benchmark Trajectory on 10 Positions -/

/-- Initial 10-tuple state `((0), ..., (0))` of the untangled-tree example. -/
def untangledExamplePhiA : IntTupleState := initialState 10

/-- Five-pair zero state `((0, 0), (0, 0), (0, 0), (0, 0), (0, 0))`. -/
def untangledExamplePhiB : IntTupleState := ⟨[[0, 0], [0, 0], [0, 0], [0, 0], [0, 0]]⟩

/-- Untangled five-pair state `((5, -5), (3, -3), (2, -2), (4, -4), (1, -1))`. -/
def untangledExamplePhiC2 : IntTupleState :=
  ⟨[[5, -5], [3, -3], [2, -2], [4, -4], [1, -1]]⟩

/-- Intermediate untangled state `((5, -5, 3, -3), (2, -2), (4, -4), (1, -1))`. -/
def untangledExamplePhiD2 : IntTupleState :=
  ⟨[[5, -5, 3, -3], [2, -2], [4, -4], [1, -1]]⟩

/-- Intermediate untangled state `((5, -5, 3, -3), (2, -2), (4, -4, 1, -1))`. -/
def untangledExamplePhiE2 : IntTupleState :=
  ⟨[[5, -5, 3, -3], [2, -2], [4, -4, 1, -1]]⟩

/-- Penultimate untangled state `((5, -5, 3, -3, 2, -2), (4, -4, 1, -1))`. -/
def untangledExamplePhiF1 : IntTupleState :=
  ⟨[[5, -5, 3, -3, 2, -2], [4, -4, 1, -1]]⟩

/-- Final single-tuple state `(5, -5, 3, -3, 2, -2, 4, -4, 1, -1)`. -/
def untangledExamplePhiG1 : IntTupleState :=
  singleTupleState [5, -5, 3, -3, 2, -2, 4, -4, 1, -1]

private def movesUntangledAB : List StateMove :=
  [.type1 0, .type1 1, .type1 2, .type1 3, .type1 4]

private def movesUntangledBC2 : List StateMove :=
  List.replicate 5 (.type3 0 1) ++ List.replicate 3 (.type3 2 3) ++
    List.replicate 2 (.type3 4 5) ++ List.replicate 4 (.type3 6 7) ++ [.type3 8 9]

private theorem valid_untangled_AB :
    ValidMoveSeq1To3 untangledExamplePhiA movesUntangledAB untangledExamplePhiB := by decide

private theorem valid_untangled_BC2 :
    ValidMoveSeq1To3 untangledExamplePhiB movesUntangledBC2 untangledExamplePhiC2 := by decide

private theorem valid_untangled_C2D2 :
    ValidMoveSeq1To3 untangledExamplePhiC2 [.type1 0] untangledExamplePhiD2 := by decide

private theorem valid_untangled_D2E2 :
    ValidMoveSeq1To3 untangledExamplePhiD2 [.type1 2] untangledExamplePhiE2 := by decide

private theorem valid_untangled_E2F1 :
    ValidMoveSeq1To3 untangledExamplePhiE2 [.type1 0] untangledExamplePhiF1 := by decide

private theorem valid_untangled_F1G1 :
    ValidMoveSeq1To3 untangledExamplePhiF1 [.type1 0] untangledExamplePhiG1 := by decide

/-- Stage-by-stage verification of valid type 1–3 move trajectories across all seven states of
the 10-entry untangled-tree example. -/
theorem untangledExample_trajectory :
    (∃ ms, ValidMoveSeq1To3 untangledExamplePhiA ms untangledExamplePhiB) ∧
    (∃ ms, ValidMoveSeq1To3 untangledExamplePhiB ms untangledExamplePhiC2) ∧
    (∃ ms, ValidMoveSeq1To3 untangledExamplePhiC2 ms untangledExamplePhiD2) ∧
    (∃ ms, ValidMoveSeq1To3 untangledExamplePhiD2 ms untangledExamplePhiE2) ∧
    (∃ ms, ValidMoveSeq1To3 untangledExamplePhiE2 ms untangledExamplePhiF1) ∧
    (∃ ms, ValidMoveSeq1To3 untangledExamplePhiF1 ms untangledExamplePhiG1) ∧
    (∃ ms, ValidMoveSeq1To3 (initialState 10) ms untangledExamplePhiG1) := by
  refine ⟨⟨_, valid_untangled_AB⟩, ⟨_, valid_untangled_BC2⟩, ⟨_, valid_untangled_C2D2⟩,
    ⟨_, valid_untangled_D2E2⟩, ⟨_, valid_untangled_E2F1⟩, ⟨_, valid_untangled_F1G1⟩, ?_⟩
  refine ⟨movesUntangledAB ++ movesUntangledBC2 ++ [.type1 0, .type1 2, .type1 0, .type1 0], ?_⟩
  rw [show initialState 10 = untangledExamplePhiA from rfl, validMoveSeq1To3_append_iff_exists]
  refine ⟨untangledExamplePhiC2, ?_, ?_⟩
  · rw [validMoveSeq1To3_append_iff_exists]
    exact ⟨untangledExamplePhiB, valid_untangled_AB, valid_untangled_BC2⟩
  · rw [show ([StateMove.type1 0, .type1 2, .type1 0, .type1 0] : List StateMove) =
      [.type1 0] ++ ([.type1 2] ++ ([.type1 0] ++ [.type1 0])) from rfl]
    rw [validMoveSeq1To3_append_iff_exists]
    refine ⟨untangledExamplePhiD2, valid_untangled_C2D2, ?_⟩
    rw [validMoveSeq1To3_append_iff_exists]
    refine ⟨untangledExamplePhiE2, valid_untangled_D2E2, ?_⟩
    rw [validMoveSeq1To3_append_iff_exists]
    exact ⟨untangledExamplePhiF1, valid_untangled_E2F1, valid_untangled_F1G1⟩

/-- The untangled 10-entry list `[5, -5, 3, -3, 2, -2, 4, -4, 1, -1]` is
$C^*_{\mathbb{Z},3}$-realizable. -/
theorem isCStarZ3RealizableList_untangledExample :
    IsCStarZ3RealizableList [5, -5, 3, -3, 2, -2, 4, -4, 1, -1] :=
  (isCStarZ3RealizableList_def _).mpr untangledExample_trajectory.2.2.2.2.2.2

/-- The symmetric 10-element integer multiset `{5, 4, 3, 2, 1, -1, -2, -3, -4, -5}` is
$C_{\mathbb{Z},3}$-realizable. -/
theorem isCZ3Realizable_five_to_neg_five :
    IsCZ3Realizable {5, 4, 3, 2, 1, -1, -2, -3, -4, -5} := by
  have h := isCStarZ3RealizableList_untangledExample.isCZ3Realizable
  have heq : ([5, -5, 3, -3, 2, -2, 4, -4, 1, -1] : Multiset ℤ) =
      ([5, 4, 3, 2, 1, -1, -2, -3, -4, -5] : Multiset ℤ) :=
    Multiset.coe_eq_coe.mpr (by decide)
  rw [heq] at h
  exact h

/-- The symmetric 10-element integer multiset `{5, 4, 3, 2, 1, -1, -2, -3, -4, -5}` is
$C_{\mathbb{Z},6}$-realizable. -/
theorem isCZ6Realizable_five_to_neg_five :
    IsCZ6Realizable {5, 4, 3, 2, 1, -1, -2, -3, -4, -5} :=
  isCZ3Realizable_five_to_neg_five.isCZ6Realizable

end Papers.arxiv_2401_07857
