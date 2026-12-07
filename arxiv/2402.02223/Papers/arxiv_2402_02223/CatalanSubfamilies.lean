module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Largest bipartite sub-matchings of a random ordered matching or a problem with
   socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02223.DyckTrace
public import TauCeti.Combinatorics.PlanarMatching.DyckWord
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Crossing-Free and Nesting-Free Subfamilies (Catalan Enumeration)

Crossing-free and nesting-free (FIFO) ordered `2`-matchings, their unique determination by their
Dyck traces, canonical equivalences with `TauCeti.PlanarMatching (2 * n)` and Dyck words of
semilength `n`, and Catalan enumeration for Section 3 of Andrzej Dudek, Jarosław Grytczuk, and
Andrzej Ruciński, *Largest bipartite sub-matchings of a random ordered matching or a problem with
socks* (`arXiv:2402.02223v2`, `main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.IsCrossingFree`,
  `Papers.arxiv_2402_02223.OrderedMatching.isCrossingFree_iff_isNoncrossingMatching`,
  `Papers.arxiv_2402_02223.OrderedMatching.equivPlanarMatching`,
  `Papers.arxiv_2402_02223.OrderedMatching.dyckTraceCrossingFreeEquiv`,
  `Papers.arxiv_2402_02223.OrderedMatching.existsUnique_isCrossingFree_of_dyckTrace`,
  `Papers.arxiv_2402_02223.OrderedMatching.card_isCrossingFree`: crossing-free ordered
  `2`-matchings, equivalence with `TauCeti.PlanarMatching (2 * n)` and Dyck words, unique
  realization per Dyck trace, and Catalan count `catalan n`.
- `Papers.arxiv_2402_02223.OrderedMatching.IsNestingFree`,
  `Papers.arxiv_2402_02223.OrderedMatching.eq_of_isNestingFree_of_dyckTrace_eq`,
  `Papers.arxiv_2402_02223.OrderedMatching.fifoMatchingOfDyckWord`,
  `Papers.arxiv_2402_02223.OrderedMatching.existsUnique_isNestingFree_of_dyckTrace`,
  `Papers.arxiv_2402_02223.OrderedMatching.dyckTraceNestingFreeEquiv`,
  `Papers.arxiv_2402_02223.OrderedMatching.card_isNestingFree`: nesting-free (FIFO) ordered
  `2`-matchings, order-isomorphism uniqueness, explicit FIFO matching construction from a Dyck
  word, unique realization per Dyck trace, and Catalan count `catalan n`.

## Source correspondence

- `main.tex`:
  - Section 3: unique crossing-free and unique nesting-free matching realizing
    each Dyck trace `tr(M)`, and Catalan enumeration of both subfamilies.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset

namespace OrderedMatching

private lemma min_max_pair_lt {N : ℕ} {a b : Fin N} (hab : a < b)
    (h : ({a, b} : Finset (Fin N)).Nonempty) :
    ({a, b} : Finset (Fin N)).min' h = a ∧ ({a, b} : Finset (Fin N)).max' h = b := by
  refine ⟨?_, ?_⟩
  · rw [Finset.min'_eq_iff]
    refine ⟨by simp, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_rfl
    · rw [Finset.mem_singleton.mp hy']; exact hab.le
  · rw [Finset.max'_eq_iff]
    refine ⟨by simp, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hab.le
    · rw [Finset.mem_singleton.mp hy']

/-! ### 1. Crossing-Free Matchings and `TauCeti.PlanarMatching` -/

section CrossingFree

variable {n : ℕ}

/-- An ordered `2`-matching `M` is **crossing-free** if no two of its edges form a crossing
(`ABAB`). -/
@[expose] def IsCrossingFree {n : ℕ} (M : OrderedMatching 2 n) : Prop :=
  ∀ e₁ ∈ M.parts, ∀ e₂ ∈ M.parts, ¬ IsCrossing e₁ e₂

lemma isCrossingFree_def (M : OrderedMatching 2 n) :
    M.IsCrossingFree = (∀ e₁ ∈ M.parts, ∀ e₂ ∈ M.parts, ¬ IsCrossing e₁ e₂) :=
  rfl

@[simp]
lemma isCrossingFree_iff (M : OrderedMatching 2 n) :
    M.IsCrossingFree ↔ ∀ e₁ ∈ M.parts, ∀ e₂ ∈ M.parts, ¬ IsCrossing e₁ e₂ :=
  Iff.rfl

/-- An ordered `2`-matching is crossing-free if and only if its partner involution satisfies the
noninterleaving condition `¬ (a < b < M.partner a < M.partner b)`. -/
theorem isCrossingFree_iff_forall_partner (M : OrderedMatching 2 n) :
    M.IsCrossingFree ↔
      ∀ ⦃a b : Fin (2 * n)⦄, a < b → b < M.partner a → ¬ M.partner a < M.partner b := by
  rw [isCrossingFree_iff]
  constructor
  · intro h a b hab hba hcr
    have ha : a < M.partner a := hab.trans hba
    have hb : b < M.partner b := hba.trans hcr
    have he₁ : ({a, M.partner a} : Finset (Fin (2 * n))) ∈ M.parts :=
      M.mem_parts_two_iff.mpr ⟨a, rfl⟩
    have he₂ : ({b, M.partner b} : Finset (Fin (2 * n))) ∈ M.parts :=
      M.mem_parts_two_iff.mpr ⟨b, rfl⟩
    have hne₁ : ({a, M.partner a} : Finset (Fin (2 * n))).Nonempty := ⟨a, by simp⟩
    have hne₂ : ({b, M.partner b} : Finset (Fin (2 * n))).Nonempty := ⟨b, by simp⟩
    rcases min_max_pair_lt ha hne₁ with ⟨hmin₁, hmax₁⟩
    rcases min_max_pair_lt hb hne₂ with ⟨hmin₂, hmax₂⟩
    exact h _ he₁ _ he₂ ((isCrossing_iff _ _).mpr ⟨hne₁, hne₂,
      Or.inl ⟨by rw [hmin₁, hmin₂]; exact hab, by rw [hmin₂, hmax₁]; exact hba,
        by rw [hmax₁, hmax₂]; exact hcr⟩⟩)
  · intro h e₁ he₁ e₂ he₂ hcr
    obtain ⟨a₁, b₁, _, rfl, hpa₁, _, hmm₁⟩ := min_max_pair_of_partner he₁
    obtain ⟨a₂, b₂, _, rfl, hpa₂, _, hmm₂⟩ := min_max_pair_of_partner he₂
    rcases (isCrossing_iff _ _).mp hcr with ⟨h₁, h₂, hc | hc⟩
    · rw [(hmm₁ h₁).1, (hmm₁ h₁).2, (hmm₂ h₂).1, (hmm₂ h₂).2] at hc
      exact h hc.1 (hpa₁.symm ▸ hc.2.1) (by simpa [hpa₁, hpa₂] using hc.2.2)
    · rw [(hmm₁ h₁).1, (hmm₁ h₁).2, (hmm₂ h₂).1, (hmm₂ h₂).2] at hc
      exact h hc.1 (hpa₂.symm ▸ hc.2.1) (by simpa [hpa₁, hpa₂] using hc.2.2)

/-- Decidability of `IsCrossingFree` on `OrderedMatching 2 n`. -/
instance instDecidablePredIsCrossingFree : DecidablePred (IsCrossingFree (n := n)) := fun M ↦
  decidable_of_iff
    (∀ ⦃a b : Fin (2 * n)⦄, a < b → b < M.partner a → ¬ M.partner a < M.partner b)
    (isCrossingFree_iff_forall_partner M).symm

/-- An ordered `2`-matching is crossing-free if and only if the corresponding perfect matching in
`TauCeti.PerfectMatching (Fin (2 * n))` is noncrossing. -/
theorem isCrossingFree_iff_isNoncrossingMatching (M : OrderedMatching 2 n) :
    M.IsCrossingFree ↔ (equivPerfectMatching n M).val.IsNoncrossingMatching := by
  rw [isCrossingFree_iff_forall_partner, Equiv.Perm.isNoncrossingMatching_iff]
  simp only [partner_def]

/-- Canonical equivalence between crossing-free ordered `2`-matchings of size `n` and planar
matchings `TauCeti.PlanarMatching (2 * n)`. -/
@[expose] def equivPlanarMatching (n : ℕ) :
    {M : OrderedMatching 2 n // M.IsCrossingFree} ≃ TauCeti.PlanarMatching (2 * n) :=
  (equivPerfectMatching n).subtypeEquiv fun M ↦ isCrossingFree_iff_isNoncrossingMatching M

@[simp]
theorem equivPlanarMatching_apply_val (M : {M : OrderedMatching 2 n // M.IsCrossingFree}) :
    (equivPlanarMatching n M).val = equivPerfectMatching n M.1 :=
  rfl

@[simp]
theorem equivPlanarMatching_symm_apply_val (x : TauCeti.PlanarMatching (2 * n)) :
    ((equivPlanarMatching n).symm x).1 = (equivPerfectMatching n).symm x.1 :=
  rfl

/-- The Dyck trace of a crossing-free ordered `2`-matching coincides with the Dyck word
`toDyckWord` of its image in `TauCeti.PlanarMatching (2 * n)`. -/
theorem dyckTrace_eq_toDyckWord_equivPlanarMatching
    (M : {M : OrderedMatching 2 n // M.IsCrossingFree}) :
    M.1.dyckTrace = (equivPlanarMatching n M).toDyckWord := by
  rw [DyckWord.ext_iff, toList_dyckTrace, TauCeti.PlanarMatching.toList_toDyckWord]
  refine congrArg List.ofFn (funext fun a ↦ ?_)
  have hval : (equivPlanarMatching n M).1.val a = M.1.partner a := by
    rw [equivPlanarMatching_apply_val, ← partner_def]
  cases h : M.1.dyckStep a
  · have ha : a < M.1.partner a := (dyckStep_eq_U_iff M.1 a).mp h
    exact (TauCeti.PlanarMatching.dyckStep_eq_U_iff.mpr (hval ▸ ha)).symm
  · have ha : M.1.partner a < a := (dyckStep_eq_D_iff M.1 a).mp h
    exact (TauCeti.PlanarMatching.dyckStep_eq_D_iff.mpr (hval ▸ ha)).symm

/-- Bijection between crossing-free ordered `2`-matchings of size `n` and Dyck words of
semilength `n`, sending `M` to its Dyck trace `M.dyckTrace`. -/
@[expose] def dyckTraceCrossingFreeEquiv (n : ℕ) :
    {M : OrderedMatching 2 n // M.IsCrossingFree} ≃ {p : DyckWord // p.semilength = n} :=
  (equivPlanarMatching n).trans (TauCeti.PlanarMatching.dyckWordEquiv n)

@[simp]
theorem dyckTraceCrossingFreeEquiv_apply_val
    (M : {M : OrderedMatching 2 n // M.IsCrossingFree}) :
    (dyckTraceCrossingFreeEquiv n M).1 = M.1.dyckTrace := by
  rw [dyckTraceCrossingFreeEquiv, Equiv.trans_apply]
  exact (TauCeti.PlanarMatching.coe_dyckWordEquiv_apply n (equivPlanarMatching n M)).trans
    (dyckTrace_eq_toDyckWord_equivPlanarMatching M).symm

/-- The inverse of `dyckTraceCrossingFreeEquiv n` produces a crossing-free matching with the given
Dyck trace. -/
theorem dyckTrace_dyckTraceCrossingFreeEquiv_symm (p : {p : DyckWord // p.semilength = n}) :
    ((dyckTraceCrossingFreeEquiv n).symm p).1.dyckTrace = p.1 := by
  rw [← dyckTraceCrossingFreeEquiv_apply_val]
  exact congrArg Subtype.val ((dyckTraceCrossingFreeEquiv n).apply_symm_apply p)

/-- Every Dyck word of semilength `n` is the Dyck trace of a unique crossing-free ordered
`2`-matching. -/
theorem existsUnique_isCrossingFree_of_dyckTrace (p : {p : DyckWord // p.semilength = n}) :
    ∃! M : OrderedMatching 2 n, M.IsCrossingFree ∧ M.dyckTrace = p.1 := by
  refine ⟨((dyckTraceCrossingFreeEquiv n).symm p).1,
    ⟨((dyckTraceCrossingFreeEquiv n).symm p).2, dyckTrace_dyckTraceCrossingFreeEquiv_symm p⟩,
    fun M ⟨hM, htr⟩ ↦ ?_⟩
  have heq : dyckTraceCrossingFreeEquiv n ⟨M, hM⟩ = p := by
    ext1
    exact (dyckTraceCrossingFreeEquiv_apply_val ⟨M, hM⟩).trans htr
  exact congrArg (fun x ↦ x.1) ((dyckTraceCrossingFreeEquiv n).symm_apply_apply ⟨M, hM⟩ ▸
    congrArg (dyckTraceCrossingFreeEquiv n).symm heq)

/-- The number of crossing-free ordered `2`-matchings of size `n` equals the `n`-th Catalan
number `catalan n`. -/
theorem card_isCrossingFree (n : ℕ) :
    #(Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.IsCrossingFree) = catalan n := by
  rw [← Fintype.card_subtype, Fintype.card_congr (dyckTraceCrossingFreeEquiv n),
    DyckWord.card_dyckWord_semilength_eq_catalan]

end CrossingFree

/-! ### 2. Nesting-Free (FIFO) Matchings -/

section NestingFree

variable {n : ℕ}

/-- An ordered `2`-matching `M` is **nesting-free** if no two of its edges form a nesting
(`ABBA`). -/
@[expose] def IsNestingFree {n : ℕ} (M : OrderedMatching 2 n) : Prop :=
  ∀ e₁ ∈ M.parts, ∀ e₂ ∈ M.parts, ¬ IsNesting e₁ e₂

lemma isNestingFree_def (M : OrderedMatching 2 n) :
    M.IsNestingFree = (∀ e₁ ∈ M.parts, ∀ e₂ ∈ M.parts, ¬ IsNesting e₁ e₂) :=
  rfl

@[simp]
lemma isNestingFree_iff (M : OrderedMatching 2 n) :
    M.IsNestingFree ↔ ∀ e₁ ∈ M.parts, ∀ e₂ ∈ M.parts, ¬ IsNesting e₁ e₂ :=
  Iff.rfl

/-- An ordered `2`-matching is nesting-free if and only if `M.partner` is strictly increasing on
left endpoints (`a < b → M.partner a < M.partner b` whenever `a < M.partner a` and
`b < M.partner b`). -/
theorem isNestingFree_iff_forall_partner (M : OrderedMatching 2 n) :
    M.IsNestingFree ↔
      ∀ ⦃a b : Fin (2 * n)⦄, a < M.partner a → b < M.partner b → a < b →
        M.partner a < M.partner b := by
  rw [isNestingFree_iff]
  constructor
  · intro h a b ha hb hab
    by_contra hle
    have hne : M.partner a ≠ M.partner b := fun heq ↦
      hab.ne (by simpa [M.partner_partner] using congrArg M.partner heq)
    have hlt : M.partner b < M.partner a := lt_of_le_of_ne (not_lt.mp hle) hne.symm
    have he₁ : ({a, M.partner a} : Finset (Fin (2 * n))) ∈ M.parts :=
      M.mem_parts_two_iff.mpr ⟨a, rfl⟩
    have he₂ : ({b, M.partner b} : Finset (Fin (2 * n))) ∈ M.parts :=
      M.mem_parts_two_iff.mpr ⟨b, rfl⟩
    have hne₁ : ({a, M.partner a} : Finset (Fin (2 * n))).Nonempty := ⟨a, by simp⟩
    have hne₂ : ({b, M.partner b} : Finset (Fin (2 * n))).Nonempty := ⟨b, by simp⟩
    rcases min_max_pair_lt ha hne₁ with ⟨hmin₁, hmax₁⟩
    rcases min_max_pair_lt hb hne₂ with ⟨hmin₂, hmax₂⟩
    exact h _ he₁ _ he₂ ((isNesting_iff _ _).mpr ⟨hne₁, hne₂,
      Or.inl ⟨by rw [hmin₁, hmin₂]; exact hab, by rw [hmax₂, hmax₁]; exact hlt⟩⟩)
  · intro h e₁ he₁ e₂ he₂ hnest
    obtain ⟨a₁, b₁, hab₁, rfl, hpa₁, _, hmm₁⟩ := min_max_pair_of_partner he₁
    obtain ⟨a₂, b₂, hab₂, rfl, hpa₂, _, hmm₂⟩ := min_max_pair_of_partner he₂
    rcases (isNesting_iff _ _).mp hnest with ⟨h₁, h₂, hn | hn⟩
    · rw [(hmm₁ h₁).1, (hmm₁ h₁).2, (hmm₂ h₂).1, (hmm₂ h₂).2] at hn
      have hlt := h (hpa₁ ▸ hab₁) (hpa₂ ▸ hab₂) hn.1
      rw [hpa₁, hpa₂] at hlt
      exact lt_asymm hlt hn.2
    · rw [(hmm₁ h₁).1, (hmm₁ h₁).2, (hmm₂ h₂).1, (hmm₂ h₂).2] at hn
      have hlt := h (hpa₂ ▸ hab₂) (hpa₁ ▸ hab₁) hn.1
      rw [hpa₁, hpa₂] at hlt
      exact lt_asymm hlt hn.2

/-- Decidability of `IsNestingFree` on `OrderedMatching 2 n`. -/
instance instDecidablePredIsNestingFree : DecidablePred (IsNestingFree (n := n)) := fun M ↦
  decidable_of_iff
    (∀ ⦃a b : Fin (2 * n)⦄, a < M.partner a → b < M.partner b → a < b →
      M.partner a < M.partner b)
    (isNestingFree_iff_forall_partner M).symm

private lemma count_eq_card_filter_fin {α : Type*} [DecidableEq α] (l : List α) (s : α) :
    l.count s = #(Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = s) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fintype.sum_equiv (finCongr List.length_cons)
        (fun i : Fin (a :: l).length ↦ if (a :: l)[i.1] = s then 1 else 0)
        (fun i : Fin (l.length + 1) ↦ if (a :: l)[i.1] = s then 1 else 0) (fun _ ↦ rfl),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    by_cases h : a = s
    · subst h; simp [Nat.add_comm]
    · simp [h]

private lemma count_take_ofFn {α : Type*} [DecidableEq α] {N : ℕ} (f : Fin N → α) (k : ℕ)
    (s : α) :
    ((List.ofFn f).take k).count s = #((prefixFinset N k).filter fun i ↦ f i = s) := by
  rw [count_eq_card_filter_fin]
  have hlen : ((List.ofFn f).take k).length = min k N := by
    rw [List.length_take, List.length_ofFn]
  refine Finset.card_bij
    (fun i _ ↦ (⟨i.1, lt_of_lt_of_le (by rw [← hlen]; exact i.isLt) (min_le_right _ _)⟩ : Fin N))
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prefixFinset] at hi ⊢
    rw [List.getElem_take, List.getElem_ofFn] at hi
    exact ⟨lt_of_lt_of_le (by rw [← hlen]; exact i.isLt) (min_le_left _ _), hi⟩
  · simp only [Finset.mem_filter, mem_prefixFinset] at hj
    refine ⟨⟨j.1, by rw [hlen]; exact lt_min hj.1 j.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_take, List.getElem_ofFn]
    exact hj.2

private lemma count_ofFn {α : Type*} [DecidableEq α] {N : ℕ} (f : Fin N → α) (s : α) :
    (List.ofFn f).count s = #(Finset.univ.filter fun i : Fin N ↦ f i = s) := by
  have htake : (List.ofFn f).take N = List.ofFn f :=
    List.take_of_length_le (by rw [List.length_ofFn])
  rw [← htake, count_take_ofFn, prefixFinset_eq_univ_of_le le_rfl]

private def stepAtOfDyck (p : {p : DyckWord // p.semilength = n}) (i : Fin (2 * n)) : DyckStep :=
  p.1.toList[i.1]'(by rw [← p.1.two_mul_semilength_eq_length, p.2]; exact i.isLt)

private lemma ofFn_stepAtOfDyck (p : {p : DyckWord // p.semilength = n}) :
    List.ofFn (stepAtOfDyck p) = p.1.toList := by
  have hlen : p.1.toList.length = 2 * n := by rw [← p.1.two_mul_semilength_eq_length, p.2]
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp [stepAtOfDyck]

private def uPosOfDyck (p : {p : DyckWord // p.semilength = n}) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i ↦ stepAtOfDyck p i = DyckStep.U

private def dPosOfDyck (p : {p : DyckWord // p.semilength = n}) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i ↦ stepAtOfDyck p i = DyckStep.D

private lemma mem_uPosOfDyck_iff {p : {p : DyckWord // p.semilength = n}} {x : Fin (2 * n)} :
    x ∈ uPosOfDyck p ↔ stepAtOfDyck p x = DyckStep.U := by
  simp [uPosOfDyck]

private lemma mem_dPosOfDyck_iff {p : {p : DyckWord // p.semilength = n}} {x : Fin (2 * n)} :
    x ∈ dPosOfDyck p ↔ stepAtOfDyck p x = DyckStep.D := by
  simp [dPosOfDyck]

private lemma mem_dPosOfDyck_of_not_uPosOfDyck (p : {p : DyckWord // p.semilength = n})
    {x : Fin (2 * n)} (hx : x ∉ uPosOfDyck p) : x ∈ dPosOfDyck p := by
  rw [mem_uPosOfDyck_iff] at hx
  rw [mem_dPosOfDyck_iff]
  exact (stepAtOfDyck p x).dichotomy.resolve_left hx

private lemma not_mem_dPosOfDyck_of_mem_uPosOfDyck (p : {p : DyckWord // p.semilength = n})
    {x : Fin (2 * n)} (hx : x ∈ uPosOfDyck p) : x ∉ dPosOfDyck p := fun hxD ↦ by
  rw [mem_uPosOfDyck_iff] at hx
  rw [mem_dPosOfDyck_iff] at hxD
  have : DyckStep.U = DyckStep.D := hx.symm.trans hxD
  cases this

private lemma card_uPosOfDyck (p : {p : DyckWord // p.semilength = n}) : #(uPosOfDyck p) = n := by
  have h := count_ofFn (stepAtOfDyck p) DyckStep.U
  rw [ofFn_stepAtOfDyck] at h
  change p.1.semilength = #(uPosOfDyck p) at h
  omega

private lemma card_dPosOfDyck (p : {p : DyckWord // p.semilength = n}) : #(dPosOfDyck p) = n := by
  have h := count_ofFn (stepAtOfDyck p) DyckStep.D
  rw [ofFn_stepAtOfDyck, ← p.1.semilength_eq_count_D, p.2] at h
  exact h.symm

private def fifoMap (p : {p : DyckWord // p.semilength = n}) (x : Fin (2 * n)) : Fin (2 * n) :=
  let uIso := (uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p)
  let dIso := (dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p)
  if hx : x ∈ uPosOfDyck p then
    (dIso (uIso.symm ⟨x, hx⟩)).1
  else
    (uIso (dIso.symm ⟨x, mem_dPosOfDyck_of_not_uPosOfDyck p hx⟩)).1

private lemma fifoMap_of_mem_u (p : {p : DyckWord // p.semilength = n}) {x : Fin (2 * n)}
    (hx : x ∈ uPosOfDyck p) :
    fifoMap p x =
      ((dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p)
        (((uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p)).symm ⟨x, hx⟩)).1 := by
  rw [fifoMap, dite_eq_left hx]

private lemma fifoMap_of_not_mem_u (p : {p : DyckWord // p.semilength = n}) {x : Fin (2 * n)}
    (hx : x ∉ uPosOfDyck p) :
    fifoMap p x =
      ((uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p)
        (((dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p)).symm
          ⟨x, mem_dPosOfDyck_of_not_uPosOfDyck p hx⟩)).1 := by
  rw [fifoMap, dite_eq_right hx]

private lemma fifoMap_involutive (p : {p : DyckWord // p.semilength = n}) :
    Function.Involutive (fifoMap p) := fun x ↦ by
  let uIso := (uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p)
  let dIso := (dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p)
  by_cases hx : x ∈ uPosOfDyck p
  · have hyD : fifoMap p x ∈ dPosOfDyck p := by
      rw [fifoMap_of_mem_u p hx]
      exact (dIso _).2
    have hy : fifoMap p x ∉ uPosOfDyck p := fun hyU ↦
      not_mem_dPosOfDyck_of_mem_uPosOfDyck p hyU hyD
    rw [fifoMap_of_not_mem_u p hy]
    have hsub : (⟨fifoMap p x, mem_dPosOfDyck_of_not_uPosOfDyck p hy⟩ : dPosOfDyck p) =
        dIso (uIso.symm ⟨x, hx⟩) :=
      Subtype.ext (fifoMap_of_mem_u p hx)
    change (uIso (dIso.symm ⟨fifoMap p x, mem_dPosOfDyck_of_not_uPosOfDyck p hy⟩)).1 = x
    rw [hsub, dIso.symm_apply_apply]
    exact congrArg Subtype.val (uIso.apply_symm_apply ⟨x, hx⟩)
  · have hyU : fifoMap p x ∈ uPosOfDyck p := by
      rw [fifoMap_of_not_mem_u p hx]
      exact (uIso _).2
    rw [fifoMap_of_mem_u p hyU]
    have hsub : (⟨fifoMap p x, hyU⟩ : uPosOfDyck p) =
        uIso (dIso.symm ⟨x, mem_dPosOfDyck_of_not_uPosOfDyck p hx⟩) :=
      Subtype.ext (fifoMap_of_not_mem_u p hx)
    change (dIso (uIso.symm ⟨fifoMap p x, hyU⟩)).1 = x
    rw [hsub, uIso.symm_apply_apply]
    exact congrArg Subtype.val
      (dIso.apply_symm_apply ⟨x, mem_dPosOfDyck_of_not_uPosOfDyck p hx⟩)

private lemma fifoMap_ne (p : {p : DyckWord // p.semilength = n}) (x : Fin (2 * n)) :
    fifoMap p x ≠ x := fun h ↦ by
  let uIso := (uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p)
  let dIso := (dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p)
  by_cases hx : x ∈ uPosOfDyck p
  · have hyD : fifoMap p x ∈ dPosOfDyck p := by
      rw [fifoMap_of_mem_u p hx]
      exact (dIso _).2
    exact not_mem_dPosOfDyck_of_mem_uPosOfDyck p hx (h ▸ hyD)
  · have hyU : fifoMap p x ∈ uPosOfDyck p := by
      rw [fifoMap_of_not_mem_u p hx]
      exact (uIso _).2
    exact hx (h ▸ hyU)

/-- Constructs the unique nesting-free (FIFO) ordered `2`-matching realizing a Dyck word `p` of
semilength `n`, pairing the `i`-th `U`-position with the `i`-th `D`-position for each
`i : Fin n`. -/
def fifoMatchingOfDyckWord {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    OrderedMatching 2 n :=
  (equivPerfectMatching n).symm
    (TauCeti.PerfectMatching.ofInvolutive (fifoMap_involutive p) (fifoMap_ne p))

private lemma partner_fifoMatchingOfDyckWord (p : {p : DyckWord // p.semilength = n})
    (x : Fin (2 * n)) : (fifoMatchingOfDyckWord p).partner x = fifoMap p x := by
  rw [fifoMatchingOfDyckWord, partner_equivPerfectMatching_symm,
    TauCeti.PerfectMatching.ofInvolutive_apply]

private lemma partner_fifoMatchingOfDyckWord_u (p : {p : DyckWord // p.semilength = n})
    (i : Fin n) :
    (fifoMatchingOfDyckWord p).partner
        ((uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p) i).1 =
      ((dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p) i).1 := by
  let uIso := (uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p)
  let dIso := (dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p)
  have hx : (uIso i).1 ∈ uPosOfDyck p := (uIso i).2
  rw [partner_fifoMatchingOfDyckWord, fifoMap_of_mem_u p hx]
  have heq : (⟨(uIso i).1, hx⟩ : uPosOfDyck p) = uIso i := rfl
  change (dIso (uIso.symm ⟨(uIso i).1, hx⟩)).1 = (dIso i).1
  rw [heq, uIso.symm_apply_apply]

private lemma partner_fifoMatchingOfDyckWord_d (p : {p : DyckWord // p.semilength = n})
    (i : Fin n) :
    (fifoMatchingOfDyckWord p).partner
        ((dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p) i).1 =
      ((uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p) i).1 := by
  rw [← partner_fifoMatchingOfDyckWord_u p i, (fifoMatchingOfDyckWord p).partner_partner]

private lemma card_uPosOfDyck_filter_lt (p : {p : DyckWord // p.semilength = n}) (k : ℕ) :
    #((uPosOfDyck p).filter fun u ↦ u.1 < k) = (p.1.toList.take k).count DyckStep.U := by
  have h1 : (uPosOfDyck p).filter (fun u ↦ u.1 < k) =
      (prefixFinset (2 * n) k).filter (fun u ↦ stepAtOfDyck p u = DyckStep.U) := by
    ext u
    simp [uPosOfDyck, mem_prefixFinset, and_comm]
  rw [h1, ← count_take_ofFn, ofFn_stepAtOfDyck]

private lemma card_dPosOfDyck_filter_lt (p : {p : DyckWord // p.semilength = n}) (k : ℕ) :
    #((dPosOfDyck p).filter fun d ↦ d.1 < k) = (p.1.toList.take k).count DyckStep.D := by
  have h1 : (dPosOfDyck p).filter (fun d ↦ d.1 < k) =
      (prefixFinset (2 * n) k).filter (fun d ↦ stepAtOfDyck p d = DyckStep.D) := by
    ext d
    simp [dPosOfDyck, mem_prefixFinset, and_comm]
  rw [h1, ← count_take_ofFn, ofFn_stepAtOfDyck]

private lemma u_lt_d_ofDyck (p : {p : DyckWord // p.semilength = n}) (i : Fin n) :
    ((uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p) i).1 <
      ((dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p) i).1 := by
  let uIso := (uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p)
  let dIso := (dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p)
  let k : ℕ := (dIso i).1.1
  have hd_mem : (dIso i).1 ∈ dPosOfDyck p := (dIso i).2
  have hd_step : stepAtOfDyck p (dIso i).1 = DyckStep.D := mem_dPosOfDyck_iff.mp hd_mem
  have hd_count : (p.1.toList.take k).count DyckStep.D = i.1 := by
    rw [← card_dPosOfDyck_filter_lt]
    conv_rhs => rw [← Fintype.card_fin i.1, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (j : Fin i.1) _ ↦ (dIso ⟨j.1, lt_trans j.isLt i.isLt⟩).1)
      (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj (dIso.injective (Subtype.ext h))))
      (fun x hx ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨(dIso _).2, ?_⟩
      exact Fin.lt_def.mp (dIso.strictMono (Fin.lt_def.mpr j.isLt))
    · rw [Finset.mem_filter] at hx
      have hlt : dIso.symm ⟨x, hx.1⟩ < i := by
        rw [← dIso.lt_iff_lt]
        have hsub : (dIso (dIso.symm ⟨x, hx.1⟩) : Fin (2 * n)) = x :=
          congrArg Subtype.val (dIso.apply_symm_apply ⟨x, hx.1⟩)
        change (dIso (dIso.symm ⟨x, hx.1⟩) : Fin (2 * n)) < (dIso i).1
        rw [hsub]
        exact Fin.lt_def.mpr hx.2
      refine ⟨⟨(dIso.symm ⟨x, hx.1⟩).1, hlt⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (dIso.apply_symm_apply ⟨x, hx.1⟩)
  have hlen : p.1.toList.length = 2 * n := by rw [← p.1.two_mul_semilength_eq_length, p.2]
  have hk_lt : k < p.1.toList.length := by rw [hlen]; exact (dIso i).1.isLt
  have hget : p.1.toList[k]'hk_lt = DyckStep.D := hd_step
  have htake : p.1.toList.take (k + 1) = p.1.toList.take k ++ [DyckStep.D] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some, hget]
  have hbal := p.1.count_D_le_count_U (k + 1)
  have hneDU : (DyckStep.D == DyckStep.U) = false := rfl
  rw [htake, List.count_append, List.count_append] at hbal
  simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte, hneDU,
    Bool.false_eq_true, Nat.add_zero] at hbal
  rw [hd_count, ← card_uPosOfDyck_filter_lt] at hbal
  by_contra hnot
  have hdu_le : (dIso i).1 ≤ (uIso i).1 := not_lt.mp hnot
  have hdu : (dIso i).1 < (uIso i).1 := lt_of_le_of_ne hdu_le fun h ↦
    not_mem_dPosOfDyck_of_mem_uPosOfDyck p (uIso i).2 (h ▸ hd_mem)
  have hcard_iio : #(Finset.Iio i) = i.1 := by
    rw [← Fintype.card_fin i.1, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (j : Fin i.1) _ ↦ (⟨j.1, lt_trans j.isLt i.isLt⟩ : Fin n))
      (fun j _ ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr j.isLt))
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩, Finset.mem_univ _, rfl⟩)
  have hle_card : #((uPosOfDyck p).filter fun u ↦ u.1 < k) ≤ #(Finset.Iio i) := by
    refine Finset.card_le_card_of_injOn
      (fun u ↦ if hu : u ∈ uPosOfDyck p then uIso.symm ⟨u, hu⟩ else i)
      (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
    · dsimp only
      rw [Finset.mem_coe, Finset.mem_filter] at hu
      rw [dite_eq_left hu.1, Finset.mem_coe, Finset.mem_Iio, ← uIso.lt_iff_lt,
        uIso.apply_symm_apply]
      exact (Fin.lt_def.mpr hu.2).trans hdu
    · dsimp only at h
      rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
      rw [dite_eq_left hu₁.1, dite_eq_left hu₂.1] at h
      exact congrArg (fun x : uPosOfDyck p ↦ x.1) (uIso.symm.injective h)
  rw [hcard_iio] at hle_card
  omega

private lemma dyckStep_fifoMatchingOfDyckWord (p : {p : DyckWord // p.semilength = n})
    (x : Fin (2 * n)) :
    (fifoMatchingOfDyckWord p).dyckStep x = stepAtOfDyck p x := by
  let uIso := (uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p)
  let dIso := (dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p)
  by_cases hx : x ∈ uPosOfDyck p
  · let i := uIso.symm ⟨x, hx⟩
    have hxi : (uIso i).1 = x := congrArg Subtype.val (uIso.apply_symm_apply ⟨x, hx⟩)
    have hlt : x < (fifoMatchingOfDyckWord p).partner x := by
      rw [← hxi, partner_fifoMatchingOfDyckWord_u]
      exact u_lt_d_ofDyck p i
    rw [(dyckStep_eq_U_iff _ _).mpr hlt, (mem_uPosOfDyck_iff.mp hx).symm]
  · have hxD : x ∈ dPosOfDyck p := mem_dPosOfDyck_of_not_uPosOfDyck p hx
    let i := dIso.symm ⟨x, hxD⟩
    have hxi : (dIso i).1 = x := congrArg Subtype.val (dIso.apply_symm_apply ⟨x, hxD⟩)
    have hlt : (fifoMatchingOfDyckWord p).partner x < x := by
      rw [← hxi, partner_fifoMatchingOfDyckWord_d]
      exact u_lt_d_ofDyck p i
    rw [(dyckStep_eq_D_iff _ _).mpr hlt, (mem_dPosOfDyck_iff.mp hxD).symm]

/-- The Dyck trace of `fifoMatchingOfDyckWord p` equals `p.1`. -/
theorem dyckTrace_fifoMatchingOfDyckWord (p : {p : DyckWord // p.semilength = n}) :
    (fifoMatchingOfDyckWord p).dyckTrace = p.1 := by
  rw [dyckTrace_eq_iff, ← ofFn_stepAtOfDyck p]
  exact congrArg List.ofFn (funext (dyckStep_fifoMatchingOfDyckWord p))

/-- The FIFO matching `fifoMatchingOfDyckWord p` is nesting-free. -/
theorem isNestingFree_fifoMatchingOfDyckWord (p : {p : DyckWord // p.semilength = n}) :
    (fifoMatchingOfDyckWord p).IsNestingFree := by
  rw [isNestingFree_iff_forall_partner]
  intro a b ha hb hab
  let uIso := (uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p)
  have haU : a ∈ uPosOfDyck p :=
    mem_uPosOfDyck_iff.mpr ((dyckStep_fifoMatchingOfDyckWord p a).symm.trans
      ((dyckStep_eq_U_iff _ _).mpr ha))
  have hbU : b ∈ uPosOfDyck p :=
    mem_uPosOfDyck_iff.mpr ((dyckStep_fifoMatchingOfDyckWord p b).symm.trans
      ((dyckStep_eq_U_iff _ _).mpr hb))
  let i := uIso.symm ⟨a, haU⟩
  let j := uIso.symm ⟨b, hbU⟩
  have hij : i < j := by
    change uIso.symm ⟨a, haU⟩ < uIso.symm ⟨b, hbU⟩
    rw [uIso.symm.lt_iff_lt]
    exact hab
  have haeq : (uIso i).1 = a := congrArg Subtype.val (uIso.apply_symm_apply ⟨a, haU⟩)
  have hbeq : (uIso j).1 = b := congrArg Subtype.val (uIso.apply_symm_apply ⟨b, hbU⟩)
  rw [← haeq, ← hbeq, partner_fifoMatchingOfDyckWord_u, partner_fifoMatchingOfDyckWord_u]
  exact ((dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p)).strictMono hij

private lemma dyckStep_eq_of_dyckTrace_eq {M : OrderedMatching 2 n}
    {p : {p : DyckWord // p.semilength = n}} (htr : M.dyckTrace = p.1) (x : Fin (2 * n)) :
    M.dyckStep x = stepAtOfDyck p x := by
  have hx := congrArg (fun w : List DyckStep ↦ w[x.1]?)
    ((dyckTrace_eq_iff.mp htr).trans (ofFn_stepAtOfDyck p).symm)
  simpa using hx

private lemma eq_fifoMatchingOfDyckWord_of_isNestingFree {M : OrderedMatching 2 n}
    (hM : M.IsNestingFree) {p : {p : DyckWord // p.semilength = n}} (htr : M.dyckTrace = p.1) :
    M = fifoMatchingOfDyckWord p := by
  let uIso := (uPosOfDyck p).orderIsoOfFin (card_uPosOfDyck p)
  let dIso := (dPosOfDyck p).orderIsoOfFin (card_dPosOfDyck p)
  have hstep := dyckStep_eq_of_dyckTrace_eq htr
  have hmapU : ∀ x ∈ uPosOfDyck p, M.partner x ∈ dPosOfDyck p := fun x hx ↦ by
    rw [mem_uPosOfDyck_iff, ← hstep x] at hx
    rw [mem_dPosOfDyck_iff, ← hstep (M.partner x)]
    exact M.dyckStep_partner_of_eq_U hx
  have hmapD : ∀ y ∈ dPosOfDyck p, M.partner y ∈ uPosOfDyck p := fun y hy ↦ by
    rw [mem_dPosOfDyck_iff, ← hstep y] at hy
    rw [mem_uPosOfDyck_iff, ← hstep (M.partner y)]
    exact M.dyckStep_partner_of_eq_D hy
  have hmono : StrictMono
      (fun x : uPosOfDyck p ↦ (⟨M.partner x.1, hmapU x.1 x.2⟩ : dPosOfDyck p)) := by
    intro a b hab
    have haU : a.1 < M.partner a.1 :=
      (dyckStep_eq_U_iff M a.1).mp ((hstep a.1).trans (mem_uPosOfDyck_iff.mp a.2))
    have hbU : b.1 < M.partner b.1 :=
      (dyckStep_eq_U_iff M b.1).mp ((hstep b.1).trans (mem_uPosOfDyck_iff.mp b.2))
    exact Subtype.mk_lt_mk.mpr ((isNestingFree_iff_forall_partner M).mp hM haU hbU
      (Subtype.mk_lt_mk.mp hab))
  let iso : uPosOfDyck p ≃o dPosOfDyck p :=
    { toFun := fun x ↦ ⟨M.partner x.1, hmapU x.1 x.2⟩
      invFun := fun y ↦ ⟨M.partner y.1, hmapD y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (M.partner_partner x.1)
      right_inv := fun y ↦ Subtype.ext (M.partner_partner y.1)
      map_rel_iff' := hmono.le_iff_le }
  have hemb_eq : (fun i : Fin n ↦ ((uIso.trans iso) i : Fin (2 * n))) =
      (dPosOfDyck p).orderEmbOfFin (card_dPosOfDyck p) := by
    refine Finset.orderEmbOfFin_unique (card_dPosOfDyck p) (fun i ↦ ((uIso.trans iso) i).2) ?_
    intro i j hij
    exact Subtype.mk_lt_mk.mp ((uIso.trans iso).strictMono hij)
  have hs : ∀ x ∉ (uPosOfDyck p : Set (Fin (2 * n))),
      M.partner x ∈ (uPosOfDyck p : Set (Fin (2 * n))) := fun x hx ↦
    hmapD x (mem_dPosOfDyck_of_not_uPosOfDyck p hx)
  have heqOn : Set.EqOn (equivPerfectMatching n M).val
      (equivPerfectMatching n (fifoMatchingOfDyckWord p)).val
      (uPosOfDyck p : Set (Fin (2 * n))) := fun x hx ↦ by
    rw [← M.partner_def, ← (fifoMatchingOfDyckWord p).partner_def]
    let i := uIso.symm ⟨x, hx⟩
    have hxi : (uIso i).1 = x := congrArg Subtype.val (uIso.apply_symm_apply ⟨x, hx⟩)
    have h1 : M.partner (uIso i).1 = ((uIso.trans iso) i).1 := rfl
    have h2 : ((uIso.trans iso) i).1 = ((dPosOfDyck p).orderEmbOfFin (card_dPosOfDyck p) i) :=
      congrFun hemb_eq i
    have h3 : (dPosOfDyck p).orderEmbOfFin (card_dPosOfDyck p) i = (dIso i).1 :=
      (Finset.coe_orderIsoOfFin_apply (dPosOfDyck p) (card_dPosOfDyck p) i).symm
    rw [← hxi, h1, h2, h3, ← partner_fifoMatchingOfDyckWord_u]
  exact (equivPerfectMatching n).injective (TauCeti.PerfectMatching.ext_of_eqOn hs heqOn)

/-- Two nesting-free ordered `2`-matchings with the same Dyck trace are equal. -/
theorem eq_of_isNestingFree_of_dyckTrace_eq {M₁ M₂ : OrderedMatching 2 n}
    (h₁ : M₁.IsNestingFree) (h₂ : M₂.IsNestingFree) (htr : M₁.dyckTrace = M₂.dyckTrace) :
    M₁ = M₂ := by
  let p : {p : DyckWord // p.semilength = n} := ⟨M₂.dyckTrace, semilength_dyckTrace M₂⟩
  exact (eq_fifoMatchingOfDyckWord_of_isNestingFree h₁ htr).trans
    (eq_fifoMatchingOfDyckWord_of_isNestingFree h₂ (p := p) rfl).symm

/-- Every Dyck word of semilength `n` is the Dyck trace of a unique nesting-free ordered
`2`-matching. -/
theorem existsUnique_isNestingFree_of_dyckTrace (p : {p : DyckWord // p.semilength = n}) :
    ∃! M : OrderedMatching 2 n, M.IsNestingFree ∧ M.dyckTrace = p.1 :=
  ⟨fifoMatchingOfDyckWord p,
    ⟨isNestingFree_fifoMatchingOfDyckWord p, dyckTrace_fifoMatchingOfDyckWord p⟩,
    fun _ ⟨hM, htr⟩ ↦ eq_fifoMatchingOfDyckWord_of_isNestingFree hM htr⟩

/-- Bijection between nesting-free ordered `2`-matchings of size `n` and Dyck words of
semilength `n`, sending `M` to its Dyck trace `M.dyckTrace`. -/
@[expose] def dyckTraceNestingFreeEquiv (n : ℕ) :
    {M : OrderedMatching 2 n // M.IsNestingFree} ≃ {p : DyckWord // p.semilength = n} where
  toFun M := ⟨M.1.dyckTrace, semilength_dyckTrace M.1⟩
  invFun p := ⟨fifoMatchingOfDyckWord p, isNestingFree_fifoMatchingOfDyckWord p⟩
  left_inv M := Subtype.ext (eq_of_isNestingFree_of_dyckTrace_eq
    (isNestingFree_fifoMatchingOfDyckWord _) M.2 (dyckTrace_fifoMatchingOfDyckWord _))
  right_inv p := Subtype.ext (dyckTrace_fifoMatchingOfDyckWord p)

@[simp]
theorem dyckTraceNestingFreeEquiv_apply_val
    (M : {M : OrderedMatching 2 n // M.IsNestingFree}) :
    (dyckTraceNestingFreeEquiv n M).1 = M.1.dyckTrace :=
  rfl

/-- The inverse of `dyckTraceNestingFreeEquiv n` produces a nesting-free matching with the given
Dyck trace. -/
theorem dyckTrace_dyckTraceNestingFreeEquiv_symm (p : {p : DyckWord // p.semilength = n}) :
    ((dyckTraceNestingFreeEquiv n).symm p).1.dyckTrace = p.1 :=
  dyckTrace_fifoMatchingOfDyckWord p

/-- The number of nesting-free ordered `2`-matchings of size `n` equals the `n`-th Catalan number
`catalan n`. -/
theorem card_isNestingFree (n : ℕ) :
    #(Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.IsNestingFree) = catalan n := by
  rw [← Fintype.card_subtype, Fintype.card_congr (dyckTraceNestingFreeEquiv n),
    DyckWord.card_dyckWord_semilength_eq_catalan]

end NestingFree

end OrderedMatching

end Papers.arxiv_2402_02223
