module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Frédéric
   Magniez, Ioan Todinca, "Deterministic Even-Cycle Detection in Broadcast CONGEST",
   arXiv:2412.11195, https://arxiv.org/abs/2412.11195. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Representative Families and Monien's Lemma

This file formalizes Section 2.4.1 of Fraigniaud, Luce, Magniez, and Todinca,
*Deterministic Even-Cycle Detection in Broadcast CONGEST* (`arXiv:2412.11195`), covering
`q`-representative families (`def:q-rep`), transitivity (`lem:rep_transi`), Monien's
Representative Lemma (`lem:erdos`, proved from first principles via Bollobás's Two-Families
Theorem using permutation counting), tightness when `p + q = n`, and a deterministic filtering
operator for path families.

## Main definitions

* `Papers.arxiv_2412_11195.IsQRepresentative`: `q`-representative subfamily predicate
  (`def:q-rep`).
* `Papers.arxiv_2412_11195.repFilter`: deterministic `q`-representative subfamily selector
  achieving cardinality at most `Nat.choose (p + q) p`.
* `Papers.arxiv_2412_11195.repFilterPaths`: deterministic `q`-representative filter on path
  families.

## Main results

* `Papers.arxiv_2412_11195.IsQRepresentative.trans`: transitivity of `q`-representativity
  (`lem:rep_transi`).
* `Papers.arxiv_2412_11195.bollobas_two_families`: Bollobás's Two-Families Theorem in
  denominator-free natural-number form.
* `Papers.arxiv_2412_11195.exists_qRepresentative_card_le`: Monien's Representative Lemma
  (`lem:erdos`) for arbitrary finite ground sets.
* `Papers.arxiv_2412_11195.exists_qRepresentative_card_le_fin`: exact `[n]` specialization of
  Monien's Representative Lemma (`lem:erdos`).
* `Papers.arxiv_2412_11195.isQRepresentative_powersetCard_eq`: tightness of Monien's bound when
  `p + q = n` and `𝒜 = powersetCard p univ`.
-/

public section

namespace Papers.arxiv_2412_11195

/-- A subfamily `ℬ ⊆ 𝒜` of finite sets is a `q`-representative of `𝒜` (`def:q-rep`) if for every
finite set `X` with `X.card ≤ q`, there exists a set in `𝒜` disjoint from `X` if and only if there
exists a set in `ℬ` disjoint from `X`. -/
def IsQRepresentative {α : Type*} (q : ℕ) (𝒜 ℬ : Finset (Finset α)) : Prop :=
  ℬ ⊆ 𝒜 ∧ ∀ X : Finset α, X.card ≤ q →
    ((∃ A ∈ 𝒜, Disjoint A X) ↔ (∃ B ∈ ℬ, Disjoint B X))

/-- Characterization of `IsQRepresentative` showing the backward direction is automatic from
`ℬ ⊆ 𝒜`. -/
theorem isQRepresentative_iff {α : Type*} {q : ℕ} {𝒜 ℬ : Finset (Finset α)} :
    IsQRepresentative q 𝒜 ℬ ↔
      ℬ ⊆ 𝒜 ∧ ∀ X : Finset α, X.card ≤ q → ∀ A ∈ 𝒜, Disjoint A X →
        ∃ B ∈ ℬ, Disjoint B X := by
  constructor
  · rintro ⟨hsub, hrep⟩
    exact ⟨hsub, fun X hX A hA hAX => (hrep X hX).1 ⟨A, hA, hAX⟩⟩
  · rintro ⟨hsub, himp⟩
    refine ⟨hsub, fun X hX => ⟨?_, ?_⟩⟩
    · rintro ⟨A, hA, hAX⟩
      exact himp X hX A hA hAX
    · rintro ⟨B, hB, hBX⟩
      exact ⟨B, hsub hB, hBX⟩

/-- Every family is a `q`-representative of itself. -/
theorem isQRepresentative_refl {α : Type*} (q : ℕ) (𝒜 : Finset (Finset α)) :
    IsQRepresentative q 𝒜 𝒜 :=
  ⟨Finset.Subset.refl _, fun _ _ => Iff.rfl⟩

/-- Transitivity of `q`-representativity (`lem:rep_transi`, `main.tex:240-242`). -/
theorem IsQRepresentative.trans {α : Type*} {q : ℕ} {𝒜 ℬ 𝒞 : Finset (Finset α)}
    (hAB : IsQRepresentative q 𝒜 ℬ) (hBC : IsQRepresentative q ℬ 𝒞) :
    IsQRepresentative q 𝒜 𝒞 :=
  ⟨hBC.1.trans hAB.1, fun X hX => (hAB.2 X hX).trans (hBC.2 X hX)⟩

/-- Monotonicity of `q`-representativity in `q`: a `q`-representative is also a
`q'`-representative for any `q' ≤ q`. -/
theorem IsQRepresentative.mono {α : Type*} {q q' : ℕ} {𝒜 ℬ : Finset (Finset α)}
    (h : IsQRepresentative q 𝒜 ℬ) (hq : q' ≤ q) :
    IsQRepresentative q' 𝒜 ℬ :=
  ⟨h.1, fun X hX => h.2 X (hX.trans hq)⟩

/-! ### Bollobás's Two-Families Theorem via permutation counting -/

private theorem choose_add_le_choose_add {a b p q : ℕ} (ha : a ≤ p) (hb : b ≤ q) :
    Nat.choose (a + b) a ≤ Nat.choose (p + q) p := by
  have h1 : ∀ d, Nat.choose (a + b) a ≤ Nat.choose (a + (b + d)) a := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc Nat.choose (a + b) a
          ≤ Nat.choose (a + (b + d)) a := ih
        _ ≤ Nat.choose (a + (b + d) + 1) a := Nat.choose_le_succ _ _
        _ = Nat.choose (a + (b + (d + 1))) a := rfl
  have h2 : ∀ d, Nat.choose (a + q) a ≤ Nat.choose ((a + d) + q) (a + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : Nat.choose ((a + d) + q) (a + d) ≤
          Nat.choose (((a + d) + q) + 1) ((a + d) + 1) := by
        rw [Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      calc Nat.choose (a + q) a
          ≤ Nat.choose ((a + d) + q) (a + d) := ih
        _ ≤ Nat.choose (((a + d) + q) + 1) ((a + d) + 1) := hstep
        _ = Nat.choose ((a + (d + 1)) + q) (a + (d + 1)) := by congr 1; omega
  have hb' : b + (q - b) = q := Nat.add_sub_cancel' hb
  have ha' : a + (p - a) = p := Nat.add_sub_cancel' ha
  calc Nat.choose (a + b) a
      ≤ Nat.choose (a + (b + (q - b))) a := h1 (q - b)
    _ = Nat.choose (a + q) a := by rw [hb']
    _ ≤ Nat.choose ((a + (p - a)) + q) (a + (p - a)) := h2 (p - a)
    _ = Nat.choose (p + q) p := by rw [ha']

private def permBefore {N : ℕ} (A B : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun π => ∀ a ∈ A, ∀ b ∈ B, π a < π b

private def rankIn {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) (x : Fin N) : ℕ :=
  (S.filter fun y => π y < π x).card

private def smallSlice {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) (a : ℕ) :
    Finset (Fin N) :=
  S.filter fun x => rankIn π S x < a

private theorem rankIn_lt_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N))
    {x y : Fin N} (hx : x ∈ S) :
    rankIn π S x < rankIn π S y ↔ π x < π y := by
  constructor
  · intro hlt
    by_contra hnot
    have hle : π y ≤ π x := not_lt.mp hnot
    have hsub : S.filter (fun z => π z < π y) ⊆ S.filter (fun z => π z < π x) := by
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 hle⟩
    exact not_lt_of_ge (Finset.card_le_card hsub) hlt
  · intro hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_trans hz.2 hlt⟩
    · intro heq
      have hxmem : x ∈ S.filter (fun z => π z < π y) := Finset.mem_filter.mpr ⟨hx, hlt⟩
      rw [← heq, Finset.mem_filter] at hxmem
      exact lt_irrefl _ hxmem.2

private theorem rankIn_injOn {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    Set.InjOn (rankIn π S) (S : Set (Fin N)) := by
  intro x hx y hy hEq
  have hx' : x ∈ S := hx
  have hy' : y ∈ S := hy
  by_contra hne
  rcases lt_or_gt_of_ne (π.injective.ne hne) with hlt | hgt
  · exact ne_of_lt ((rankIn_lt_iff π S hx').2 hlt) hEq
  · exact ne_of_gt ((rankIn_lt_iff π S hy').2 hgt) hEq

private theorem rankIn_lt_card {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N))
    {x : Fin N} (hx : x ∈ S) : rankIn π S x < S.card := by
  unfold rankIn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hx' : x ∈ S.filter (fun y => π y < π x) := by rw [heq]; exact hx
  exact lt_irrefl _ (Finset.mem_filter.mp hx').2

private theorem rankIn_image_eq_range {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    S.image (rankIn π S) = Finset.range S.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (rankIn_lt_card π S hx)
  · rw [Finset.card_range, Finset.card_image_of_injOn (rankIn_injOn π S)]

private theorem card_smallSlice {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N))
    {a : ℕ} (ha : a ≤ S.card) : (smallSlice π S a).card = a := by
  have hinj : Set.InjOn (rankIn π S) (smallSlice π S a : Set (Fin N)) :=
    (rankIn_injOn π S).mono (Finset.filter_subset _ _)
  have himg : (smallSlice π S a).image (rankIn π S) = Finset.range a := by
    ext k
    simp only [Finset.mem_image, smallSlice, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨_, hlt⟩, rfl⟩
      exact hlt
    · intro hk
      have hk' : k ∈ Finset.range S.card := Finset.mem_range.mpr (lt_of_lt_of_le hk ha)
      rw [← rankIn_image_eq_range π S, Finset.mem_image] at hk'
      rcases hk' with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, hk⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

private theorem mem_permBefore_iff_smallSlice_eq {N : ℕ} {A B : Finset (Fin N)}
    (hAB : Disjoint A B) (π : Equiv.Perm (Fin N)) :
    π ∈ permBefore A B ↔ smallSlice π (A ∪ B) A.card = A := by
  have hcardS : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have ha : A.card ≤ (A ∪ B).card := by omega
  constructor
  · intro hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left B hx, ?_⟩
      unfold rankIn
      have hsub : (A ∪ B).filter (fun y => π y < π x) ⊆ A.erase x := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyU, hlt⟩
        have hyA : y ∈ A := by
          rcases Finset.mem_union.mp hyU with hA | hB
          · exact hA
          · exact absurd (hπ' x hx y hB) (not_lt_of_gt hlt)
        exact Finset.mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ hlt), hyA⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx] at hle
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    · rw [card_smallSlice π (A ∪ B) ha]
  · intro heq
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx y hy => ?_⟩
    have hxS : x ∈ A ∪ B := Finset.mem_union_left B hx
    have hyS : y ∈ A ∪ B := Finset.mem_union_right A hy
    rw [← rankIn_lt_iff π (A ∪ B) hxS]
    have hxSlice : x ∈ smallSlice π (A ∪ B) A.card := by rw [heq]; exact hx
    have hyNotSlice : y ∉ smallSlice π (A ∪ B) A.card := by
      rw [heq]
      exact Finset.disjoint_right.mp hAB hy
    have h1 : rankIn π (A ∪ B) x < A.card := (Finset.mem_filter.mp hxSlice).2
    have h2 : ¬ rankIn π (A ∪ B) y < A.card := fun h =>
      hyNotSlice (Finset.mem_filter.mpr ⟨hyS, h⟩)
    omega

private theorem exists_perm_map_pair {N : ℕ} {S A T : Finset (Fin N)}
    (hAS : A ⊆ S) (hTS : T ⊆ S) (hcard : A.card = T.card) :
    ∃ σ : Equiv.Perm (Fin N),
      (∀ x, σ x ∈ T ↔ x ∈ A) ∧ (∀ x, σ x ∈ S \ T ↔ x ∈ S \ A) := by
  classical
  have h1 : Fintype.card {x : Fin N // x ∈ A} = Fintype.card {x : Fin N // x ∈ T} := by
    rw [Fintype.card_coe, Fintype.card_coe, hcard]
  have h2 : Fintype.card {x : Fin N // x ∈ S \ A} = Fintype.card {x : Fin N // x ∈ S \ T} := by
    rw [Fintype.card_coe, Fintype.card_coe,
      Finset.card_sdiff_of_subset hAS, Finset.card_sdiff_of_subset hTS, hcard]
  let e1 : {x : Fin N // x ∈ A} ≃ {x : Fin N // x ∈ T} := Fintype.equivOfCardEq h1
  let e2 : {x : Fin N // x ∈ S \ A} ≃ {x : Fin N // x ∈ S \ T} := Fintype.equivOfCardEq h2
  let toFun : Fin N → Fin N := fun x =>
    if hxA : x ∈ A then (e1 ⟨x, hxA⟩).1
    else if hxS : x ∈ S then (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩).1
    else x
  let invFun : Fin N → Fin N := fun y =>
    if hyT : y ∈ T then (e1.symm ⟨y, hyT⟩).1
    else if hyS : y ∈ S then (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyS, hyT⟩⟩).1
    else y
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hxA : x ∈ A
    · have hto : toFun x = (e1 ⟨x, hxA⟩).1 := by simp [toFun, hxA]
      have ht : (e1 ⟨x, hxA⟩).1 ∈ T := (e1 ⟨x, hxA⟩).2
      rw [hto]
      simp [invFun, ht]
    · by_cases hxS : x ∈ S
      · have hto : toFun x = (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩).1 := by
          simp [toFun, hxA, hxS]
        have hst := (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩).2
        have hnotT : (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩).1 ∉ T := (Finset.mem_sdiff.mp hst).2
        have hmemS : (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩).1 ∈ S := (Finset.mem_sdiff.mp hst).1
        rw [hto]
        simp [invFun, hnotT, hmemS]
      · have hto : toFun x = x := by simp [toFun, hxA, hxS]
        have hxnotT : x ∉ T := fun h => hxS (hTS h)
        rw [hto]
        simp [invFun, hxnotT, hxS]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    by_cases hyT : y ∈ T
    · have hinv : invFun y = (e1.symm ⟨y, hyT⟩).1 := by simp [invFun, hyT]
      have ha : (e1.symm ⟨y, hyT⟩).1 ∈ A := (e1.symm ⟨y, hyT⟩).2
      rw [hinv]
      simp [toFun, ha]
    · by_cases hyS : y ∈ S
      · have hinv : invFun y = (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyS, hyT⟩⟩).1 := by
          simp [invFun, hyT, hyS]
        have hsa := (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyS, hyT⟩⟩).2
        have hnotA : (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyS, hyT⟩⟩).1 ∉ A :=
          (Finset.mem_sdiff.mp hsa).2
        have hmemS : (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyS, hyT⟩⟩).1 ∈ S :=
          (Finset.mem_sdiff.mp hsa).1
        rw [hinv]
        simp [toFun, hnotA, hmemS]
      · have hinv : invFun y = y := by simp [invFun, hyT, hyS]
        have hynotA : y ∉ A := fun h => hyS (hAS h)
        rw [hinv]
        simp [toFun, hynotA, hyS]
  let σ : Equiv.Perm (Fin N) := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨σ, fun x => ?_, fun x => ?_⟩
  · change toFun x ∈ T ↔ x ∈ A
    by_cases hxA : x ∈ A
    · simp [toFun, hxA, (e1 ⟨x, hxA⟩).2]
    · by_cases hxS : x ∈ S
      · have hnotT := (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩).2).2
        simp [toFun, hxA, hxS, hnotT]
      · have hxnotT : x ∉ T := fun h => hxS (hTS h)
        simp [toFun, hxA, hxS, hxnotT]
  · change toFun x ∈ S \ T ↔ x ∈ S \ A
    by_cases hxA : x ∈ A
    · have ht := (e1 ⟨x, hxA⟩).2
      simp [toFun, Finset.mem_sdiff, hxA, ht]
    · by_cases hxS : x ∈ S
      · have hst := (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩).2
        simp [toFun, hxA, hxS, hst]
      · simp [toFun, Finset.mem_sdiff, hxA, hxS]

private theorem card_permBefore_eq {N : ℕ} {S A T : Finset (Fin N)}
    (hAS : A ⊆ S) (hTS : T ⊆ S) (hcard : A.card = T.card) :
    (permBefore T (S \ T)).card = (permBefore A (S \ A)).card := by
  obtain ⟨σ, hσT, hσST⟩ := exists_perm_map_pair hAS hTS hcard
  refine Finset.card_bij (fun π _ => σ.trans π) ?_ ?_ ?_
  · intro π hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => ?_⟩
    exact hπ' (σ a) ((hσT a).2 ha) (σ b) ((hσST b).2 hb)
  · intro π₁ _ π₂ _ hEq
    exact Equiv.ext fun x => by
      have hx := Equiv.congr_fun hEq (σ.symm x)
      simpa [Equiv.trans_apply] using hx
  · intro ρ hρ
    refine ⟨σ.symm.trans ρ, ?_, ?_⟩
    · have hρ' := (Finset.mem_filter.mp hρ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht z hz => ?_⟩
      have ht' : σ.symm t ∈ A := (hσT (σ.symm t)).1 (by simpa using ht)
      have hz' : σ.symm z ∈ S \ A := (hσST (σ.symm z)).1 (by simpa using hz)
      exact hρ' (σ.symm t) ht' (σ.symm z) hz'
    · ext x
      simp [Equiv.trans_apply]

private theorem choose_mul_card_permBefore {N : ℕ} {A B : Finset (Fin N)}
    (hAB : Disjoint A B) :
    Nat.choose (A.card + B.card) A.card * (permBefore A B).card = N.factorial := by
  set S := A ∪ B
  have hAS : A ⊆ S := Finset.subset_union_left
  have hSdiff : S \ A = B := Finset.union_sdiff_cancel_left hAB
  have hScard : S.card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have ha : A.card ≤ S.card := by omega
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
      smallSlice π S A.card ∈ S.powersetCard A.card := by
    intro π _
    exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, card_smallSlice π S ha⟩
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
  have hfiber : ∀ T ∈ S.powersetCard A.card,
      (Finset.univ.filter fun π => smallSlice π S A.card = T).card = (permBefore A B).card := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTcard⟩
    have hdisj : Disjoint T (S \ T) := Finset.disjoint_sdiff
    have hunion : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset hTS
    have heq : (Finset.univ.filter fun π => smallSlice π S A.card = T) =
        permBefore T (S \ T) := by
      ext π
      rw [mem_permBefore_iff_smallSlice_eq hdisj, hunion, hTcard]
      simp
    rw [heq, card_permBefore_eq hAS hTS hTcard.symm, hSdiff]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, hScard,
    smul_eq_mul] at hpart
  exact hpart.symm

/-- Bollobás's Two-Families Theorem (1965) in denominator-free natural-number form: if
`(A i, B i)` (`i ∈ I`) is a finite family of pairs of finite sets with `|A i| ≤ p`, `|B i| ≤ q`,
`Disjoint (A i) (B i)` for every `i ∈ I`, and `¬ Disjoint (A i) (B j)` for all distinct
`i, j ∈ I`, then `I.card ≤ Nat.choose (p + q) p`. -/
theorem bollobas_two_families {α ι : Type*} {I : Finset ι} {A B : ι → Finset α} {p q : ℕ}
    (hA : ∀ i ∈ I, (A i).card ≤ p)
    (hB : ∀ i ∈ I, (B i).card ≤ q)
    (hdisj : ∀ i ∈ I, Disjoint (A i) (B i))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) :
    I.card ≤ Nat.choose (p + q) p := by
  classical
  let U : Finset α := I.biUnion fun i => A i ∪ B i
  set N := U.card
  let e : U ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
  let embed : Finset α → Finset (Fin N) := fun s =>
    Finset.univ.filter fun k => (e.symm k).1 ∈ s
  have hembed_mem : ∀ {s : Finset α} {k : Fin N}, k ∈ embed s ↔ (e.symm k).1 ∈ s := by
    intro s k
    simp [embed]
  have hembed_card : ∀ {s : Finset α}, s ⊆ U → (embed s).card = s.card := by
    intro s hs
    refine Finset.card_bij (fun k _ => (e.symm k).1) ?_ ?_ ?_
    · intro k hk
      exact hembed_mem.mp hk
    · intro k₁ _ k₂ _ hEq
      exact e.symm.injective (Subtype.ext hEq)
    · intro x hx
      exact ⟨e ⟨x, hs hx⟩, hembed_mem.mpr (by simp [hx]), by simp⟩
  have hembed_disj : ∀ {s t : Finset α}, Disjoint s t → Disjoint (embed s) (embed t) := by
    intro s t hst
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact Finset.disjoint_left.mp hst (hembed_mem.mp hk1) (hembed_mem.mp hk2)
  have hembed_not_disj : ∀ {s t : Finset α}, s ⊆ U → t ⊆ U → ¬ Disjoint s t →
      ¬ Disjoint (embed s) (embed t) := by
    intro s t hs _ hnd hdisj'
    apply hnd
    rw [Finset.disjoint_left]
    intro x hxs hxt
    have hk1 : e ⟨x, hs hxs⟩ ∈ embed s := hembed_mem.mpr (by simp [hxs])
    have hk2 : e ⟨x, hs hxs⟩ ∈ embed t := hembed_mem.mpr (by simp [hxt])
    exact Finset.disjoint_left.mp hdisj' hk1 hk2
  have hsubA : ∀ i ∈ I, A i ⊆ U := fun i hi =>
    Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem (fun j => A j ∪ B j) hi)
  have hsubB : ∀ i ∈ I, B i ⊆ U := fun i hi =>
    Finset.subset_union_right.trans (Finset.subset_biUnion_of_mem (fun j => A j ∪ B j) hi)
  let E : ι → Finset (Equiv.Perm (Fin N)) := fun i => permBefore (embed (A i)) (embed (B i))
  have hpw : Set.PairwiseDisjoint (I : Set ι) E := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro π hπi hπj
    have hnd1 := hembed_not_disj (hsubA i hi) (hsubB j hj) (hcross i hi j hj hij)
    have hnd2 := hembed_not_disj (hsubA j hj) (hsubB i hi) (hcross j hj i hi hij.symm)
    rw [Finset.not_disjoint_iff] at hnd1 hnd2
    obtain ⟨x, hxAi, hxBj⟩ := hnd1
    obtain ⟨y, hyAj, hyBi⟩ := hnd2
    have hlt1 : π x < π y := (Finset.mem_filter.mp hπi).2 x hxAi y hyBi
    have hlt2 : π y < π x := (Finset.mem_filter.mp hπj).2 y hyAj x hxBj
    exact lt_asymm hlt1 hlt2
  have hsum_le : ∑ i ∈ I, (E i).card ≤ N.factorial := by
    rw [← Finset.card_biUnion hpw]
    calc (I.biUnion E).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin N))).card :=
          Finset.card_le_univ _
      _ = N.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hterm : ∀ i ∈ I, N.factorial ≤ Nat.choose (p + q) p * (E i).card := by
    intro i hi
    have h1 := choose_mul_card_permBefore (hembed_disj (hdisj i hi))
    rw [hembed_card (hsubA i hi), hembed_card (hsubB i hi)] at h1
    calc N.factorial
        = Nat.choose ((A i).card + (B i).card) (A i).card * (E i).card := h1.symm
      _ ≤ Nat.choose (p + q) p * (E i).card :=
          Nat.mul_le_mul_right _ (choose_add_le_choose_add (hA i hi) (hB i hi))
  have htotal : I.card * N.factorial ≤ Nat.choose (p + q) p * N.factorial := by
    calc I.card * N.factorial
        = ∑ _i ∈ I, N.factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ I, Nat.choose (p + q) p * (E i).card := Finset.sum_le_sum hterm
      _ = Nat.choose (p + q) p * ∑ i ∈ I, (E i).card := by rw [Finset.mul_sum]
      _ ≤ Nat.choose (p + q) p * N.factorial := Nat.mul_le_mul_left _ hsum_le
  exact Nat.le_of_mul_le_mul_right htotal (Nat.factorial_pos N)

/-! ### Monien's Representative Lemma (`lem:erdos`) and tightness -/

/-- Monien's Representative Lemma (`lem:erdos`, `main.tex:246-252`, general ground set):
every finite family `𝒜` of sets of cardinality at most `p` admits a `q`-representative subfamily
`ℬ ⊆ 𝒜` of cardinality at most `Nat.choose (p + q) p`. -/
theorem exists_qRepresentative_card_le {α : Type*}
    (p q : ℕ) (𝒜 : Finset (Finset α)) (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ p) :
    ∃ ℬ : Finset (Finset α), IsQRepresentative q 𝒜 ℬ ∧ ℬ.card ≤ Nat.choose (p + q) p := by
  classical
  let reps : Finset (Finset (Finset α)) := 𝒜.powerset.filter (fun ℬ => IsQRepresentative q 𝒜 ℬ)
  have hne : reps.Nonempty := ⟨𝒜, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), isQRepresentative_refl q 𝒜⟩⟩
  obtain ⟨ℬ, hℬmem, hℬmin⟩ := Finset.exists_min_image reps Finset.card hne
  have hℬrep : IsQRepresentative q 𝒜 ℬ := (Finset.mem_filter.mp hℬmem).2
  refine ⟨ℬ, hℬrep, ?_⟩
  have hcrit : ∀ A ∈ ℬ, ∃ X : Finset α,
      X.card ≤ q ∧ Disjoint A X ∧ ∀ B ∈ ℬ, B ≠ A → ¬ Disjoint B X := by
    intro A hA
    have hnot : ¬ IsQRepresentative q 𝒜 (ℬ.erase A) := by
      intro hrep'
      have hmem' : ℬ.erase A ∈ reps := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset A ℬ).trans hℬrep.1), hrep'⟩
      have hle := hℬmin (ℬ.erase A) hmem'
      rw [Finset.card_erase_of_mem hA] at hle
      have hpos : 0 < ℬ.card := Finset.card_pos.mpr ⟨A, hA⟩
      omega
    rw [isQRepresentative_iff] at hnot
    push Not at hnot
    obtain ⟨X, hXcard, A', hA'mem, hA'X, hnoB⟩ := hnot ((Finset.erase_subset A ℬ).trans hℬrep.1)
    obtain ⟨B, hBmem, hBX⟩ := (isQRepresentative_iff.mp hℬrep).2 X hXcard A' hA'mem hA'X
    have hBA : B = A := by
      by_contra hneBA
      exact hnoB B (Finset.mem_erase.mpr ⟨hneBA, hBmem⟩) hBX
    subst hBA
    exact ⟨X, hXcard, hBX, fun C hC hCA => hnoB C (Finset.mem_erase.mpr ⟨hCA, hC⟩)⟩
  let witness : Finset α → Finset α := fun A =>
    if hA : A ∈ ℬ then Classical.choose (hcrit A hA) else ∅
  have hwcard : ∀ A ∈ ℬ, (witness A).card ≤ q := by
    intro A hA
    simp only [witness, hA, ↓reduceDIte]
    exact (Classical.choose_spec (hcrit A hA)).1
  have hwdisj : ∀ A ∈ ℬ, Disjoint A (witness A) := by
    intro A hA
    simp only [witness, hA, ↓reduceDIte]
    exact (Classical.choose_spec (hcrit A hA)).2.1
  have hwcross : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → ¬ Disjoint A (witness B) := by
    intro A hA B hB hneAB
    simp only [witness, hB, ↓reduceDIte]
    exact (Classical.choose_spec (hcrit B hB)).2.2 A hA hneAB
  exact bollobas_two_families (I := ℬ) (A := id) (B := witness)
    (fun A hA => h𝒜 A (hℬrep.1 hA)) hwcard hwdisj hwcross

/-- Tightness of Monien's Representative Lemma (`main.tex:254`): when `p + q = n` and
`𝒜 = powersetCard p univ`, the only `q`-representative subfamily of `𝒜` is `𝒜` itself. -/
theorem isQRepresentative_powersetCard_eq {n p q : ℕ} (hpq : p + q = n)
    {ℬ : Finset (Finset (Fin n))}
    (hℬ : IsQRepresentative q (Finset.univ.powersetCard p) ℬ) :
    ℬ = Finset.univ.powersetCard p := by
  apply Finset.Subset.antisymm hℬ.1
  intro A hA
  have hAcard : A.card = p := (Finset.mem_powersetCard.mp hA).2
  let X : Finset (Fin n) := Finset.univ \ A
  have hXcard : X.card ≤ q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      hAcard]
    omega
  have hdisj : Disjoint A X := Finset.disjoint_sdiff
  obtain ⟨B, hBmem, hBX⟩ := (isQRepresentative_iff.mp hℬ).2 X hXcard A hA hdisj
  have hBcard : B.card = p := (Finset.mem_powersetCard.mp (hℬ.1 hBmem)).2
  have hBA : B ⊆ A := by
    intro x hx
    by_contra hxA
    have hxX : x ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
    exact Finset.disjoint_left.mp hBX hx hxX
  have heq : B = A := Finset.eq_of_subset_of_card_le hBA (by omega)
  exact heq ▸ hBmem

/-! ### Deterministic representative filtering for vertex-list families -/

/-- Deterministic `q`-representative filter on finite families of finite sets: returns a
`q`-representative subfamily of `𝒜` of cardinality at most `Nat.choose (p + q) p` whenever every
set in `𝒜` has cardinality at most `p` (and `∅` otherwise). -/
noncomputable def repFilter {α : Type*} (p q : ℕ) (𝒜 : Finset (Finset α)) :
    Finset (Finset α) := by
  classical
  exact if h : ∀ A ∈ 𝒜, A.card ≤ p then
    Classical.choose (exists_qRepresentative_card_le p q 𝒜 h)
  else ∅

/-- `repFilter p q 𝒜` is always a subset of `𝒜`. -/
theorem repFilter_subset {α : Type*} (p q : ℕ) (𝒜 : Finset (Finset α)) :
    repFilter p q 𝒜 ⊆ 𝒜 := by
  classical
  unfold repFilter
  split_ifs with h
  · exact (Classical.choose_spec (exists_qRepresentative_card_le p q 𝒜 h)).1.1
  · exact Finset.empty_subset _

/-- `repFilter p q 𝒜` is a `q`-representative of `𝒜` whenever every `A ∈ 𝒜` has `A.card ≤ p`. -/
theorem repFilter_isQRepresentative {α : Type*} {p q : ℕ} {𝒜 : Finset (Finset α)}
    (h : ∀ A ∈ 𝒜, A.card ≤ p) :
    IsQRepresentative q 𝒜 (repFilter p q 𝒜) := by
  unfold repFilter
  split_ifs
  exact (Classical.choose_spec (exists_qRepresentative_card_le p q 𝒜 h)).1

/-- `repFilter p q 𝒜` has cardinality at most `Nat.choose (p + q) p`. -/
theorem repFilter_card_le {α : Type*} (p q : ℕ) (𝒜 : Finset (Finset α)) :
    (repFilter p q 𝒜).card ≤ Nat.choose (p + q) p := by
  unfold repFilter
  split_ifs with h
  · exact (Classical.choose_spec (exists_qRepresentative_card_le p q 𝒜 h)).2
  · exact Nat.zero_le _

/-- Deterministic `q`-representative filter on a finite family of lists (paths): deduplicates by
underlying vertex set `L.toFinset`, applies `repFilter p q`, and retains one canonical list per
selected vertex set. -/
noncomputable def repFilterPaths {α : Type*} [DecidableEq α] (p q : ℕ)
    (Pfam : Finset (List α)) : Finset (List α) :=
  let 𝒜 : Finset (Finset α) := Pfam.image List.toFinset
  let ℬ : Finset (Finset α) := repFilter p q 𝒜
  ℬ.attach.image fun (S : {s // s ∈ ℬ}) =>
    have hmem : S.1 ∈ 𝒜 := repFilter_subset p q 𝒜 S.2
    Classical.choose (Finset.mem_image.mp hmem)

/-- Every path selected by `repFilterPaths` belongs to the input family `Pfam`. -/
theorem repFilterPaths_subset {α : Type*} [DecidableEq α] (p q : ℕ)
    (Pfam : Finset (List α)) : repFilterPaths p q Pfam ⊆ Pfam := by
  intro L hL
  unfold repFilterPaths at hL
  rcases Finset.mem_image.mp hL with ⟨S, _, rfl⟩
  exact (Classical.choose_spec (Finset.mem_image.mp (repFilter_subset p q _ S.2))).1

/-- `repFilterPaths p q Pfam` retains at most `Nat.choose (p + q) p` paths. -/
theorem repFilterPaths_card_le {α : Type*} [DecidableEq α] (p q : ℕ)
    (Pfam : Finset (List α)) : (repFilterPaths p q Pfam).card ≤ Nat.choose (p + q) p := by
  unfold repFilterPaths
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_attach]
  exact repFilter_card_le p q _

/-- If every path in `Pfam` has at most `p` distinct vertices and `P ∈ Pfam` is disjoint from a
vertex set `X` with `X.card ≤ q`, then `repFilterPaths p q Pfam` contains a path `P'` disjoint
from `X`. -/
theorem repFilterPaths_exists_disjoint {α : Type*} [DecidableEq α] {p q : ℕ}
    {Pfam : Finset (List α)} (hPfam : ∀ L ∈ Pfam, L.toFinset.card ≤ p)
    {X : Finset α} (hX : X.card ≤ q) {P : List α} (hP : P ∈ Pfam)
    (hPX : Disjoint P.toFinset X) :
    ∃ P' ∈ repFilterPaths p q Pfam, Disjoint P'.toFinset X := by
  let 𝒜 : Finset (Finset α) := Pfam.image List.toFinset
  have h𝒜 : ∀ A ∈ 𝒜, A.card ≤ p := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨L, hL, rfl⟩
    exact hPfam L hL
  have hrep := repFilter_isQRepresentative (q := q) h𝒜
  have hPmem : P.toFinset ∈ 𝒜 := Finset.mem_image_of_mem List.toFinset hP
  obtain ⟨B, hBmem, hBX⟩ := (isQRepresentative_iff.mp hrep).2 X hX P.toFinset hPmem hPX
  have hB𝒜 : B ∈ 𝒜 := repFilter_subset p q 𝒜 hBmem
  let P' := Classical.choose (Finset.mem_image.mp hB𝒜)
  have hP'spec := Classical.choose_spec (Finset.mem_image.mp hB𝒜)
  refine ⟨P', ?_, ?_⟩
  · unfold repFilterPaths
    exact Finset.mem_image.mpr ⟨⟨B, hBmem⟩, Finset.mem_attach _ _, rfl⟩
  · rw [hP'spec.2]
    exact hBX

end Papers.arxiv_2412_11195
