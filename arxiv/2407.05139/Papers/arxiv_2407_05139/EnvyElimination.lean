module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Kaviani, Masoud Seddighin,
   AmirMohammad Shahrezaei, "Almost Envy-free Allocation of Indivisible Goods: A Tale of Two
   Valuations", arXiv:2407.05139, https://arxiv.org/abs/2407.05139. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05139.BasicTheory
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.WithBot
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Sublists
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.Multiset.Sort

/-!
# Section 5 Envy Elimination, Section 6 Invariants, and Appendix Lemma `\label{lem:phi}`

This module formalizes:
* Section 5 (`sec:5`): Property `\ref{prop:2}`, the source-sorted potential function `φ`,
  the envy-elimination procedure (`sec:ee`), and **Lemma `\label{lem:2}`** (`main.tex:596-601`).
* Section 6 (`sec:eh`): the compiled invariant properties `\ref{q1-no-greater-1-cycle}`,
  `\ref{q1-virtually-efx}`, and `\ref{q1-relevant}`, and Nash social welfare (`main.tex:614-621`).
* Appendix: **Lemma `\label{lem:phi}`** (`main.tex:915-976`), proving strict monotonicity of the
  source-sorted potential `φ` under unique-source improvement.
-/

public section

namespace Papers.arxiv_2407_05139

open Cslib.GameTheory.FairDivision.Indivisible

section SourcePotential

variable {n m : ℕ}

/-- Property `\ref{prop:2}` (`main.tex:561`): every agent holds only goods relevant to them. -/
def Property2 (W : RestrictedAdditive n m) (A : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, relevantGoods W.toMonotoneValuation (A.bundle i) i = A.bundle i

/-- Set of source agents (zero in-degree) in `G_{β, A}` (`main.tex:585`). -/
noncomputable def sourcesBeta (V : MonotoneValuation n m ℝ) (β : ℝ)
    (A : BundleAllocation n m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∀ j : Fin n, ¬ IsBetaEnvyEdge V β A j i

@[simp] theorem mem_sourcesBeta {V : MonotoneValuation n m ℝ} {β : ℝ}
    {A : BundleAllocation n m} {i : Fin n} :
    i ∈ sourcesBeta V β A ↔ ∀ j : Fin n, ¬ IsBetaEnvyEdge V β A j i := by
  classical
  simp [sourcesBeta]

/-- Sorted list of values of `f` on `S`, lifted into `WithTop ℝ` and terminated by `⊤`
(`main.tex:587`). -/
noncomputable def sourcePotentialList (S : Finset (Fin n)) (f : Fin n → ℝ) : List (WithTop ℝ) :=
  ((S.val.map f).sort (· ≤ ·)).map WithTop.some ++ [⊤]

/-- Section 5 source-sorted potential `φ(A) = [v(A_{s₁}), …, v(A_{s_k}), ∞]` (`main.tex:587`). -/
noncomputable def sourcePotential (W : RestrictedAdditive n m) (β : ℝ)
    (A : BundleAllocation n m) : List (WithTop ℝ) :=
  sourcePotentialList (sourcesBeta W.toMonotoneValuation β A) (fun i => W.inherentVal (A.bundle i))

/-- Removing elements from a sorted list of reals weakly increases `l.map WithTop.some ++ [⊤]`
in lexicographic order. -/
private theorem potList_le_of_sublist :
    ∀ {xs ys : List ℝ}, List.Sublist ys xs → xs.Pairwise (· ≤ ·) →
      xs.map WithTop.some ++ [⊤] ≤ ys.map WithTop.some ++ [⊤]
  | [], [], _, _ => le_rfl
  | x :: xs, [], _, _ => by
    right
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    exact List.Lex.rel (WithTop.coe_lt_top x)
  | x :: xs, y :: ys, hsub, hpw => by
    rw [List.pairwise_cons] at hpw
    cases hsub with
    | cons _ hsub' =>
      have hxy : x ≤ y := hpw.1 y (hsub'.subset (by simp))
      rcases lt_or_eq_of_le hxy with hlt | rfl
      · right
        simp only [List.map_cons, List.cons_append]
        exact List.Lex.rel (WithTop.coe_lt_coe.2 hlt)
      · have hysSub : List.Sublist ys xs := (List.sublist_cons_self x ys).trans hsub'
        have ih := potList_le_of_sublist hysSub hpw.2
        simpa only [List.map_cons, List.cons_append] using List.cons_le_cons (WithTop.some x) ih
    | cons_cons _ hsub' =>
      have ih := potList_le_of_sublist hsub' hpw.2
      simpa only [List.map_cons, List.cons_append] using List.cons_le_cons (WithTop.some x) ih

/-- If `ms₁ ≤ ms₂` as multisets of reals, then `ms₁.sort (· ≤ ·)` is a sublist of
`ms₂.sort (· ≤ ·)`. -/
private theorem sort_sublist_of_le :
    ∀ {ms₁ ms₂ : Multiset ℝ}, ms₁ ≤ ms₂ →
      List.Sublist (ms₁.sort (· ≤ ·)) (ms₂.sort (· ≤ ·)) := by
  intro ms₁ ms₂ hle
  obtain ⟨d, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  induction d using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    have hstep : List.Sublist ((ms₁ + t).sort (· ≤ ·)) ((a ::ₘ (ms₁ + t)).sort (· ≤ ·)) := by
      have hsplit : ∀ (s : Multiset ℝ),
          List.Sublist (s.sort (· ≤ ·)) ((a ::ₘ s).sort (· ≤ ·)) := by
        intro s
        let sLo := s.filter (fun x => x ≤ a)
        let sHi := s.filter (fun x => ¬ x ≤ a)
        have hsEq : s = sLo + sHi := (Multiset.filter_add_not (fun x => x ≤ a) s).symm
        have h1 : ∀ x ∈ sLo, ∀ y ∈ sHi, x ≤ y := fun x hx y hy =>
          (Multiset.mem_filter.1 hx).2.trans (lt_of_not_ge (Multiset.mem_filter.1 hy).2).le
        have h2 : ∀ x ∈ sLo, ∀ y ∈ a ::ₘ sHi, x ≤ y := fun x hx y hy => by
          rcases Multiset.mem_cons.1 hy with rfl | hyHi
          · exact (Multiset.mem_filter.1 hx).2
          · exact h1 x hx y hyHi
        have h3 : ∀ y ∈ sHi, a ≤ y := fun y hy =>
          (lt_of_not_ge (Multiset.mem_filter.1 hy).2).le
        have hLHS : s.sort (· ≤ ·) = sLo.sort (· ≤ ·) ++ sHi.sort (· ≤ ·) := by
          conv_lhs => rw [hsEq]
          exact Multiset.sort_add (r := (· ≤ ·)) h1
        have hRHS : (a ::ₘ s).sort (· ≤ ·) = sLo.sort (· ≤ ·) ++ a :: sHi.sort (· ≤ ·) := by
          have hcons : a ::ₘ s = sLo + (a ::ₘ sHi) := by
            conv_lhs => rw [hsEq]
            rw [Multiset.add_cons]
          rw [hcons, Multiset.sort_add (r := (· ≤ ·)) h2,
            Multiset.sort_cons (r := (· ≤ ·)) a sHi h3]
        rw [hLHS, hRHS]
        exact List.Sublist.append_left (List.sublist_cons_self a _) _
      exact hsplit (ms₁ + t)
    rw [Multiset.add_cons]
    exact (ih (Multiset.le_add_right ms₁ t)).trans hstep

/-- Shrinking the source set while keeping the values of remaining sources unchanged weakly
increases `sourcePotentialList`. -/
theorem sourcePotentialList_le_of_subset {S S' : Finset (Fin n)} {f f' : Fin n → ℝ}
    (hsub : S' ⊆ S) (heq : ∀ i ∈ S', f' i = f i) :
    sourcePotentialList S f ≤ sourcePotentialList S' f' := by
  have hmapEq : S'.val.map f' = S'.val.map f :=
    Multiset.map_congr rfl fun i hi => heq i hi
  have hmsLe : S'.val.map f' ≤ S.val.map f := by
    rw [hmapEq]
    exact Multiset.map_le_map (Finset.val_le_iff.2 hsub)
  exact potList_le_of_sublist (sort_sublist_of_le hmsLe) (Multiset.pairwise_sort _ _)

/-- Replacing a source `i` of value `x` while preserving all other sources of value `≤ x` and
having all new/remaining sources above `x` strictly increases `sourcePotentialList`. -/
theorem sourcePotentialList_lt_of_threshold {S S' : Finset (Fin n)} {f f' : Fin n → ℝ}
    {i : Fin n} (hiS : i ∈ S)
    (hkeep : ∀ u ∈ S, u ≠ i → f u ≤ f i → u ∈ S' ∧ f' u = f u)
    (hgt : ∀ u ∈ S', ¬ (u ∈ S ∧ u ≠ i ∧ f u ≤ f i) → f i < f' u) :
    sourcePotentialList S f < sourcePotentialList S' f' := by
  classical
  let x := f i
  let L : Finset (Fin n) := (S.erase i).filter fun u => f u ≤ x
  let R : Finset (Fin n) := S \ L
  let R' : Finset (Fin n) := S' \ L
  have hLsubS : L ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset i S)
  have hLsubS' : L ⊆ S' := fun u hu => by
    obtain ⟨huEr, hle⟩ := Finset.mem_filter.1 hu
    obtain ⟨hne, huS⟩ := Finset.mem_erase.1 huEr
    exact (hkeep u huS hne hle).1
  have hLval : L.val.map f' = L.val.map f :=
    Multiset.map_congr rfl fun u hu => by
      obtain ⟨huEr, hle⟩ := Finset.mem_filter.1 hu
      obtain ⟨hne, huS⟩ := Finset.mem_erase.1 huEr
      exact (hkeep u huS hne hle).2
  have hiR : i ∈ R := Finset.mem_sdiff.2 ⟨hiS, fun hiL =>
    (Finset.mem_erase.1 (Finset.mem_filter.1 hiL).1).1 rfl⟩
  have hSsplit : S.val = L.val + R.val := by
    have hunion : L.disjUnion R Finset.disjoint_sdiff = S := by
      rw [Finset.disjUnion_eq_union]
      exact Finset.union_sdiff_of_subset hLsubS
    rw [← hunion, Finset.disjUnion_val]
  have hS'split : S'.val = L.val + R'.val := by
    have hunion : L.disjUnion R' Finset.disjoint_sdiff = S' := by
      rw [Finset.disjUnion_eq_union]
      exact Finset.union_sdiff_of_subset hLsubS'
    rw [← hunion, Finset.disjUnion_val]
  have hRge : ∀ u ∈ R, x ≤ f u := fun u hu => by
    obtain ⟨huS, huNotL⟩ := Finset.mem_sdiff.1 hu
    by_cases hui : u = i
    · rw [hui]
    · by_contra hlt
      push Not at hlt
      exact huNotL (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hui, huS⟩, hlt.le⟩)
  have hR'gt : ∀ u ∈ R', x < f' u := fun u hu => by
    obtain ⟨huS', huNotL⟩ := Finset.mem_sdiff.1 hu
    refine hgt u huS' fun ⟨huS, hne, hle⟩ => huNotL ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, huS⟩, hle⟩
  have hL_le_R : ∀ a ∈ L.val.map f, ∀ b ∈ R.val.map f, a ≤ b := by
    intro a ha b hb
    obtain ⟨u, huL, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨v, hvR, rfl⟩ := Multiset.mem_map.1 hb
    have huL' : u ∈ L := huL
    exact (Finset.mem_filter.1 huL').2.trans (hRge v hvR)
  have hL_le_R' : ∀ a ∈ L.val.map f', ∀ b ∈ R'.val.map f', a ≤ b := by
    intro a ha b hb
    obtain ⟨u, huL, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨v, hvR', rfl⟩ := Multiset.mem_map.1 hb
    have huL' : u ∈ L := huL
    obtain ⟨huEr, hle⟩ := Finset.mem_filter.1 huL'
    obtain ⟨hne, huS⟩ := Finset.mem_erase.1 huEr
    rw [(hkeep u huS hne hle).2]
    exact hle.trans (hR'gt v hvR').le
  have hSortS : (S.val.map f).sort (· ≤ ·) =
      (L.val.map f).sort (· ≤ ·) ++ x :: ((R.erase i).val.map f).sort (· ≤ ·) := by
    have hRcons : R.val = i ::ₘ (R.erase i).val := by
      conv_lhs => rw [← Finset.insert_erase hiR]
      exact Finset.insert_val_of_notMem (Finset.notMem_erase i R)
    rw [hSsplit, Multiset.map_add, Multiset.sort_add (r := (· ≤ ·)) hL_le_R, hRcons,
      Multiset.map_cons, Multiset.sort_cons]
    intro b hb
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hb
    exact hRge v (Finset.mem_of_mem_erase hv)
  have hSortS' : (S'.val.map f').sort (· ≤ ·) =
      (L.val.map f).sort (· ≤ ·) ++ (R'.val.map f').sort (· ≤ ·) := by
    rw [hS'split, Multiset.map_add, Multiset.sort_add (r := (· ≤ ·)) hL_le_R', hLval]
  unfold sourcePotentialList
  rw [hSortS, hSortS']
  simp only [List.map_append, List.map_cons, List.append_assoc]
  refine List.Lex.append_left (· < ·) ?_ _
  cases hR'sort : (R'.val.map f').sort (· ≤ ·) with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    exact List.Lex.rel (WithTop.coe_lt_top x)
  | cons y ys =>
    have hyMem : y ∈ R'.val.map f' := by
      rw [← Multiset.mem_sort (r := (· ≤ ·)), hR'sort]
      simp
    obtain ⟨v, hvR', rfl⟩ := Multiset.mem_map.1 hyMem
    simp only [List.map_cons, List.cons_append]
    exact List.Lex.rel (WithTop.coe_lt_coe.2 (hR'gt v hvR'))

/-! ### Envy elimination procedure and Lemma `\label{lem:2}` (`main.tex:590-601`) -/

/-- Removes a single good `g` from agent `j`'s bundle (returning it to the pool). -/
def removeGoodFromBundle (A : BundleAllocation n m) (j : Fin n) (g : Fin m) :
    BundleAllocation n m where
  bundle k := if k = j then A.bundle j \ {g} else A.bundle k
  pairwiseDisjoint x y hxy := by
    have hsub (k : Fin n) : (if k = j then A.bundle j \ {g} else A.bundle k) ⊆ A.bundle k := by
      split_ifs with hk
      · subst hk; exact Finset.sdiff_subset
      · exact Finset.Subset.rfl
    exact (A.pairwiseDisjoint hxy).mono (hsub x) (hsub y)

@[simp] theorem removeGoodFromBundle_self (A : BundleAllocation n m) (j : Fin n) (g : Fin m) :
    (removeGoodFromBundle A j g).bundle j = A.bundle j \ {g} :=
  ite_eq_left rfl

theorem removeGoodFromBundle_ne (A : BundleAllocation n m) {j k : Fin n} (g : Fin m)
    (hkj : k ≠ j) :
    (removeGoodFromBundle A j g).bundle k = A.bundle k :=
  ite_eq_right hkj

theorem allocatedGoods_card_removeGoodFromBundle_lt {A : BundleAllocation n m} {j : Fin n}
    {g : Fin m} (hg : g ∈ A.bundle j) :
    (removeGoodFromBundle A j g).allocatedGoods.card < A.allocatedGoods.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro x hx
    obtain ⟨k, hkx⟩ := BundleAllocation.mem_allocatedGoods.1 hx
    refine BundleAllocation.mem_allocatedGoods.2 ⟨k, ?_⟩
    dsimp only [removeGoodFromBundle] at hkx
    split_ifs at hkx with hkj
    · subst hkj; exact (Finset.mem_sdiff.1 hkx).1
    · exact hkx
  · intro hEq
    have hgMem : g ∈ (removeGoodFromBundle A j g).allocatedGoods :=
      hEq.symm ▸ BundleAllocation.mem_allocatedGoods.2 ⟨j, hg⟩
    obtain ⟨k, hgk⟩ := BundleAllocation.mem_allocatedGoods.1 hgMem
    dsimp only [removeGoodFromBundle] at hgk
    split_ifs at hgk with hkj
    · exact (Finset.mem_sdiff.1 hgk).2 (Finset.mem_singleton.2 rfl)
    · exact hkj (A.eq_of_mem_bundle hgk hg)

/-- One single step of the envy-elimination process (`main.tex:592`): move `g ∈ A_j` to the pool
when `i` `β`-strongly envies `j` via `g`. -/
theorem envyElimStep_spec (W : RestrictedAdditive n m) {β : ℝ} (hβ : 1 ≤ β)
    {A : BundleAllocation n m} (hP2 : Property2 W A)
    {i j : Fin n} {g : Fin m} (hg : g ∈ A.bundle j)
    (hstrong : β * W.bundleVal i (A.bundle i) < W.bundleVal i (A.bundle j \ {g})) :
    let A' := removeGoodFromBundle A j g
    Property2 W A' ∧ sourcePotential W β A ≤ sourcePotential W β A' := by
  let A' := removeGoodFromBundle A j g
  have hij : i ≠ j := by
    intro hEq
    subst hEq
    have h1 : W.bundleVal i (A.bundle i \ {g}) ≤ W.bundleVal i (A.bundle i) :=
      W.toMonotoneValuation.mono i Finset.sdiff_subset
    have h2 : W.bundleVal i (A.bundle i) ≤ β * W.bundleVal i (A.bundle i) :=
      le_mul_of_one_le_left (W.bundleVal_nonneg i _) hβ
    linarith
  have hP2' : Property2 W A' := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      rw [removeGoodFromBundle_self]
      ext x
      simp only [W.mem_relevantGoods_iff, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · intro hx
        refine ⟨hx, ?_⟩
        have hxRel := hP2 k ▸ hx.1
        exact (W.mem_relevantGoods_iff.1 hxRel).2
    · rw [removeGoodFromBundle_ne A g hkj]
      exact hP2 k
  have hSrcSub : sourcesBeta W.toMonotoneValuation β A' ⊆
      sourcesBeta W.toMonotoneValuation β A := by
    intro u hu
    rw [mem_sourcesBeta] at hu ⊢
    intro a haEdge
    apply hu a
    refine ⟨haEdge.1, ?_⟩
    have huNeJ : u ≠ j := by
      intro hEq
      subst hEq
      apply hu i
      refine ⟨hij, ?_⟩
      simp only [A', AdditiveValuation.toMonotoneValuation_val,
        removeGoodFromBundle_ne A g hij, removeGoodFromBundle_self]
      exact hstrong
    simp only [A', AdditiveValuation.toMonotoneValuation_val,
      removeGoodFromBundle_ne A g huNeJ]
    by_cases haj : a = j
    · subst haj
      rw [removeGoodFromBundle_self]
      have hmono : W.bundleVal a (A.bundle a \ {g}) ≤ W.bundleVal a (A.bundle a) :=
        W.toMonotoneValuation.mono a Finset.sdiff_subset
      have hβ0 : 0 ≤ β := by linarith
      calc β * W.bundleVal a (A.bundle a \ {g})
          ≤ β * W.bundleVal a (A.bundle a) := mul_le_mul_of_nonneg_left hmono hβ0
        _ < W.bundleVal a (A.bundle u) := haEdge.2
    · rw [removeGoodFromBundle_ne A g haj]
      exact haEdge.2
  have hSrcEq : ∀ u ∈ sourcesBeta W.toMonotoneValuation β A',
      W.inherentVal (A'.bundle u) = W.inherentVal (A.bundle u) := by
    intro u hu
    have huNeJ : u ≠ j := by
      intro hEq
      subst hEq
      apply mem_sourcesBeta.1 hu i
      refine ⟨hij, ?_⟩
      simp only [A', AdditiveValuation.toMonotoneValuation_val,
        removeGoodFromBundle_ne A g hij, removeGoodFromBundle_self]
      exact hstrong
    rw [removeGoodFromBundle_ne A g huNeJ]
  exact ⟨hP2', sourcePotentialList_le_of_subset hSrcSub hSrcEq⟩

/-- Fuel-bounded recursive envy elimination (`main.tex:590-593`): repeatedly moves any good `g`
witnessing `β`-strong envy to the pool until the allocation is `(1/β)`-EFX. -/
noncomputable def envyEliminateAux (W : RestrictedAdditive n m) (β : ℝ) :
    ℕ → BundleAllocation n m → BundleAllocation n m
  | 0, A => A
  | fuel + 1, A => by
    classical
    exact
      if h : ∃ p : Fin n × Fin n × Fin m,
          p.2.2 ∈ A.bundle p.2.1 ∧
            β * W.bundleVal p.1 (A.bundle p.1) < W.bundleVal p.1 (A.bundle p.2.1 \ {p.2.2}) then
        let p := Classical.choose h
        envyEliminateAux W β fuel (removeGoodFromBundle A p.2.1 p.2.2)
      else A

/-- Full envy-elimination process (`main.tex:590-593`). -/
noncomputable def envyEliminate (W : RestrictedAdditive n m) (β : ℝ)
    (A : BundleAllocation n m) : BundleAllocation n m :=
  envyEliminateAux W β A.allocatedGoods.card A

private theorem envyEliminateAux_spec (W : RestrictedAdditive n m) {β : ℝ} (hβ : 1 ≤ β) :
    ∀ (fuel : ℕ) (A : BundleAllocation n m),
      A.allocatedGoods.card ≤ fuel →
      Property2 W A →
      let A' := envyEliminateAux W β fuel A
      Property2 W A' ∧
        IsInvBetaEFX W.toMonotoneValuation β A' ∧
        sourcePotential W β A ≤ sourcePotential W β A'
  | 0, A, hcard, hP2 => by
    have hemp : A.allocatedGoods = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    refine ⟨hP2, ?_, le_rfl⟩
    rw [isInvBetaEFX_iff]
    intro i j g hg
    have hmem : g ∈ A.allocatedGoods := BundleAllocation.mem_allocatedGoods.2 ⟨j, hg⟩
    rw [hemp] at hmem
    exact absurd hmem (Finset.notMem_empty g)
  | fuel + 1, A, hcard, hP2 => by
    classical
    dsimp only [envyEliminateAux]
    split_ifs with h
    · set p := Classical.choose h
      have hp : p.2.2 ∈ A.bundle p.2.1 ∧
          β * W.bundleVal p.1 (A.bundle p.1) < W.bundleVal p.1 (A.bundle p.2.1 \ {p.2.2}) :=
        Classical.choose_spec h
      have hltCard := allocatedGoods_card_removeGoodFromBundle_lt hp.1
      obtain ⟨hP2_1, hPot_1⟩ := envyElimStep_spec W hβ hP2 hp.1 hp.2
      obtain ⟨hP2_2, hEFX_2, hPot_2⟩ :=
        envyEliminateAux_spec W hβ fuel (removeGoodFromBundle A p.2.1 p.2.2) (by omega) hP2_1
      exact ⟨hP2_2, hEFX_2, hPot_1.trans hPot_2⟩
    · refine ⟨hP2, ?_, le_rfl⟩
      rw [isInvBetaEFX_iff]
      intro i j g hg
      by_contra hlt
      push Not at hlt
      exact h ⟨(i, j, g), hg, hlt⟩

/-- **Lemma `\label{lem:2}`** (`main.tex:596-601`, general `β ≥ 1`): applying envy elimination to
any allocation `A` satisfying Property `\ref{prop:2}` yields a `(1/β)`-EFX allocation preserving
Property `\ref{prop:2}` and satisfying `φ(A) ≤ φ(A')`. -/
theorem envyEliminate_spec (W : RestrictedAdditive n m) {β : ℝ} (hβ : 1 ≤ β)
    {A : BundleAllocation n m} (hP2 : Property2 W A) :
    let A' := envyEliminate W β A
    Property2 W A' ∧
      IsInvBetaEFX W.toMonotoneValuation β A' ∧
      sourcePotential W β A ≤ sourcePotential W β A' :=
  envyEliminateAux_spec W hβ A.allocatedGoods.card A le_rfl hP2

/-- **Lemma `\label{lem:2}`** (`main.tex:596-601`, `β = √2` specialization): applying envy
elimination with `β = √2` produces a `(√2/2)`-EFX allocation preserving Property `\ref{prop:2}`
with non-decreasing Section 5 potential `φ(A) ≤ φ(A')`. -/
theorem lem_envyElimination_sqrt2 (W : RestrictedAdditive n m) {A : BundleAllocation n m}
    (hP2 : Property2 W A) :
    let A' := envyEliminate W (Real.sqrt 2) A
    Property2 W A' ∧
      IsApproxEFX W.toMonotoneValuation (Real.sqrt 2 / 2) A' ∧
      sourcePotential W (Real.sqrt 2) A ≤ sourcePotential W (Real.sqrt 2) A' := by
  have hβ : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hβpos : (0 : ℝ) < Real.sqrt 2 := lt_of_lt_of_le zero_lt_one hβ
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hβpos.ne']
    linarith
  obtain ⟨hP2', hEFX', hPot'⟩ := envyEliminate_spec W hβ hP2
  refine ⟨hP2', ?_, hPot'⟩
  rw [← hinv, isApproxEFX_inv_iff_isInvBetaEFX hβpos]
  exact hEFX'

/-! ### Appendix Lemma `\label{lem:phi}` (`main.tex:915-976`) -/

/-- **Lemma `\label{lem:phi}`** (`main.tex:915-976`): for restricted additive valuations, `β ≥ 1`,
and allocations `A, A'` satisfying Property `\ref{prop:2}`, let `changed = {i | A_i ≠ A'_i}`,
`x = min_{i ∈ changed} v(A_i)`, and `x' = min_{i ∈ changed} v(A'_i)`. If `x < x'`, there is a
unique source `i ∈ changed` of `G_{β, A}`, and `v(A_i) = x`, then
`sourcePotential W β A < sourcePotential W β A'`. -/
theorem sourcePotential_lt_of_unique_source (W : RestrictedAdditive n m) {β : ℝ} (hβ : 1 ≤ β)
    {A A' : BundleAllocation n m} (hP2 : Property2 W A) (hP2' : Property2 W A')
    {changed : Finset (Fin n)}
    (hchDef : changed = Finset.univ.filter fun u => A.bundle u ≠ A'.bundle u)
    {x x' : ℝ}
    (hxMin : ∀ u ∈ changed, x ≤ W.inherentVal (A.bundle u))
    (hx'Min : ∀ u ∈ changed, x' ≤ W.inherentVal (A'.bundle u))
    (hxx' : x < x')
    {i : Fin n} (hiCh : i ∈ changed)
    (hiSrc : i ∈ sourcesBeta W.toMonotoneValuation β A)
    (huniq : ∀ u ∈ changed, u ∈ sourcesBeta W.toMonotoneValuation β A → u = i)
    (hxi : W.inherentVal (A.bundle i) = x) :
    sourcePotential W β A < sourcePotential W β A' := by
  have hmemCh : ∀ u : Fin n, u ∈ changed ↔ A.bundle u ≠ A'.bundle u := by
    intro u; rw [hchDef]; simp
  have hEqOfNotCh : ∀ u : Fin n, u ∉ changed → A'.bundle u = A.bundle u := by
    intro u hu
    by_contra hne
    exact hu ((hmemCh u).2 (Ne.symm hne))
  -- Build the prefix `L = {u ∈ sources(A) \ {i} | v(A_u) ≤ x}` and verify both cases.
  -- Notice `i` might or might not be in `sources(A')`; handle both cases!
  -- Wait: if `i ∈ sources(A')`, `v(A'_i) ≥ x' > x = v(A_i)`!
  -- So instead of requiring `i ∉ sources(A')`, check `i ∈ sources(A')` separately or prove
  -- directly using `L` (which works whether or not `i ∈ sources(A')`!).
  classical
  let S := sourcesBeta W.toMonotoneValuation β A
  let S' := sourcesBeta W.toMonotoneValuation β A'
  let f : Fin n → ℝ := fun u => W.inherentVal (A.bundle u)
  let f' : Fin n → ℝ := fun u => W.inherentVal (A'.bundle u)
  let L : Finset (Fin n) := (S.erase i).filter fun u => f u ≤ x
  let R : Finset (Fin n) := S \ L
  let R' : Finset (Fin n) := S' \ L
  have hLsubS : L ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset i S)
  have hLnotCh : ∀ u ∈ L, u ∉ changed := by
    intro u huL huCh
    obtain ⟨huEr, _⟩ := Finset.mem_filter.1 huL
    obtain ⟨hne, huS⟩ := Finset.mem_erase.1 huEr
    exact hne (huniq u huCh huS)
  have hLsubS' : L ⊆ S' := by
    intro u huL
    have huNotCh := hLnotCh u huL
    obtain ⟨huEr, hule⟩ := Finset.mem_filter.1 huL
    have huS : u ∈ S := (Finset.mem_erase.1 huEr).2
    rw [mem_sourcesBeta]
    intro j hjEdge
    by_cases hjCh : j ∈ changed
    · have h1 : W.bundleVal j (A'.bundle u) ≤ W.inherentVal (A'.bundle u) :=
        W.bundleVal_le_inherentVal j _
      have h2 : W.inherentVal (A'.bundle u) = W.inherentVal (A.bundle u) := by
        rw [hEqOfNotCh u huNotCh]
      have h3 : W.inherentVal (A'.bundle j) = W.bundleVal j (A'.bundle j) :=
        (W.bundleVal_eq_inherentVal_of_relevantGoods_eq (hP2' j)).symm
      have h4 : W.bundleVal j (A'.bundle j) ≤ β * W.bundleVal j (A'.bundle j) :=
        le_mul_of_one_le_left (W.bundleVal_nonneg j _) hβ
      have h5 : x' ≤ W.inherentVal (A'.bundle j) := hx'Min j hjCh
      have hlt := hjEdge.2
      simp only [AdditiveValuation.toMonotoneValuation_val] at hlt
      linarith
    · apply mem_sourcesBeta.1 huS j
      refine ⟨hjEdge.1, ?_⟩
      have hlt := hjEdge.2
      simp only [AdditiveValuation.toMonotoneValuation_val, hEqOfNotCh u huNotCh,
        hEqOfNotCh j hjCh] at hlt ⊢
      exact hlt
  have hLval : L.val.map f' = L.val.map f :=
    Multiset.map_congr rfl fun u hu => by simp [f, f', hEqOfNotCh u (hLnotCh u hu)]
  have hiR : i ∈ R := Finset.mem_sdiff.2 ⟨hiSrc, fun hiL =>
    (Finset.mem_erase.1 (Finset.mem_filter.1 hiL).1).1 rfl⟩
  have hSsplit : S.val = L.val + R.val := by
    have hunion : L.disjUnion R Finset.disjoint_sdiff = S := by
      rw [Finset.disjUnion_eq_union]
      exact Finset.union_sdiff_of_subset hLsubS
    rw [← hunion, Finset.disjUnion_val]
  have hS'split : S'.val = L.val + R'.val := by
    have hunion : L.disjUnion R' Finset.disjoint_sdiff = S' := by
      rw [Finset.disjUnion_eq_union]
      exact Finset.union_sdiff_of_subset hLsubS'
    rw [← hunion, Finset.disjUnion_val]
  have hRge : ∀ u ∈ R, x ≤ f u := fun u hu => by
    obtain ⟨huS, huNotL⟩ := Finset.mem_sdiff.1 hu
    by_cases hui : u = i
    · rw [hui]; exact hxi.ge
    · by_contra hlt
      push Not at hlt
      exact huNotL (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hui, huS⟩, hlt.le⟩)
  have hR'gt : ∀ j ∈ R', x < f' j := by
    intro j hjR'
    obtain ⟨hjS', hjNotL⟩ := Finset.mem_sdiff.1 hjR'
    by_cases hjCh : j ∈ changed
    · exact lt_of_lt_of_le hxx' (hx'Min j hjCh)
    · by_cases hjS : j ∈ S
      · have hji : j ≠ i := fun hEq => hjCh (hEq ▸ hiCh)
        have hjGt : x < f j := by
          by_contra hle
          push Not at hle
          exact hjNotL (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hji, hjS⟩, hle⟩)
        simpa [f', f, hEqOfNotCh j hjCh] using hjGt
      · rw [mem_sourcesBeta] at hjS
        push Not at hjS
        obtain ⟨j', hj'Edge⟩ := hjS
        have hj'Ch : j' ∈ changed := by
          by_contra hj'NotCh
          apply mem_sourcesBeta.1 hjS' j'
          refine ⟨hj'Edge.1, ?_⟩
          simp only [AdditiveValuation.toMonotoneValuation_val, hEqOfNotCh j hjCh,
            hEqOfNotCh j' hj'NotCh]
          exact hj'Edge.2
        have h1 : x ≤ W.inherentVal (A.bundle j') := hxMin j' hj'Ch
        have h2 : W.inherentVal (A.bundle j') = W.bundleVal j' (A.bundle j') :=
          (W.bundleVal_eq_inherentVal_of_relevantGoods_eq (hP2 j')).symm
        have h3 : W.bundleVal j' (A.bundle j') ≤ β * W.bundleVal j' (A.bundle j') :=
          le_mul_of_one_le_left (W.bundleVal_nonneg j' _) hβ
        have h4 : β * W.bundleVal j' (A.bundle j') < W.bundleVal j' (A.bundle j) := hj'Edge.2
        have h5 : W.bundleVal j' (A.bundle j) ≤ W.inherentVal (A.bundle j) :=
          W.bundleVal_le_inherentVal j' _
        have h6 : f' j = W.inherentVal (A.bundle j) := by simp [f', hEqOfNotCh j hjCh]
        linarith
  have hL_le_R : ∀ a ∈ L.val.map f, ∀ b ∈ R.val.map f, a ≤ b := by
    intro a ha b hb
    obtain ⟨u, huL, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨v, hvR, rfl⟩ := Multiset.mem_map.1 hb
    have huL' : u ∈ L := huL
    exact (Finset.mem_filter.1 huL').2.trans (hRge v hvR)
  have hL_le_R' : ∀ a ∈ L.val.map f', ∀ b ∈ R'.val.map f', a ≤ b := by
    intro a ha b hb
    obtain ⟨u, huL, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨v, hvR', rfl⟩ := Multiset.mem_map.1 hb
    have huL' : u ∈ L := huL
    have hEq : f' u = f u := by simp [f', f, hEqOfNotCh u (hLnotCh u huL')]
    rw [hEq]
    exact (Finset.mem_filter.1 huL').2.trans (hR'gt v hvR').le
  have hSortS : (S.val.map f).sort (· ≤ ·) =
      (L.val.map f).sort (· ≤ ·) ++ x :: ((R.erase i).val.map f).sort (· ≤ ·) := by
    have hRcons : R.val = i ::ₘ (R.erase i).val := by
      conv_lhs => rw [← Finset.insert_erase hiR]
      exact Finset.insert_val_of_notMem (Finset.notMem_erase i R)
    rw [hSsplit, Multiset.map_add, Multiset.sort_add (r := (· ≤ ·)) hL_le_R, hRcons,
      Multiset.map_cons, show f i = x from hxi, Multiset.sort_cons]
    intro b hb
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hb
    exact hRge v (Finset.mem_of_mem_erase hv)
  have hSortS' : (S'.val.map f').sort (· ≤ ·) =
      (L.val.map f).sort (· ≤ ·) ++ (R'.val.map f').sort (· ≤ ·) := by
    rw [hS'split, Multiset.map_add, Multiset.sort_add (r := (· ≤ ·)) hL_le_R', hLval]
  unfold sourcePotential sourcePotentialList
  change ((S.val.map f).sort (· ≤ ·)).map WithTop.some ++ [⊤] <
    ((S'.val.map f').sort (· ≤ ·)).map WithTop.some ++ [⊤]
  rw [hSortS, hSortS']
  simp only [List.map_append, List.map_cons, List.append_assoc]
  refine List.Lex.append_left (· < ·) ?_ _
  cases hR'sort : (R'.val.map f').sort (· ≤ ·) with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    exact List.Lex.rel (WithTop.coe_lt_top x)
  | cons y ys =>
    have hyMem : y ∈ R'.val.map f' := by
      rw [← Multiset.mem_sort (r := (· ≤ ·)), hR'sort]
      simp
    obtain ⟨v, hvR', rfl⟩ := Multiset.mem_map.1 hyMem
    simp only [List.map_cons, List.cons_append]
    exact List.Lex.rel (WithTop.coe_lt_coe.2 (hR'gt v hvR'))

end SourcePotential

/-! ### Section 6 (`sec:eh`) compiled invariant definitions -/

section Section6Defs

variable {n m : ℕ}

/-- Nash social welfare `∏ i, v_i(A_i)` used as the potential function in Section 6
(`main.tex:614`). -/
def nashSocialWelfare (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) : ℝ :=
  ∏ i : Fin n, V.val i (A.bundle i)

/-- Combined Section 6 (`sec:eh`) invariants `\ref{q1-no-greater-1-cycle}`,
`\ref{q1-virtually-efx}`, and `\ref{q1-relevant}` (`main.tex:616-621`). -/
def PropQ1 (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) : Prop :=
  (∃ r : Fin n → ℝ, LP1Feasible V A r) ∧
  IsVirtuallyEFX V A ∧
  (∀ i : Fin n, relevantGoods V (A.bundle i) i = A.bundle i)

end Section6Defs

end Papers.arxiv_2407_05139
