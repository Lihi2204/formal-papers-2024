module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v3),
   https://arxiv.org/abs/2405.09162v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09162.TableauCalculus

/-!
# Saturation Characterizations and Structural Invariants of Tableau Branch States

Equivalence between saturation predicates (`IsSaturatedCommon`, `IsSaturatedK`, `IsSaturatedIB`)
and absence of non-redundant rule applications, together with structural invariants (`ReachableInv`)
preserved along all `KStep` and `IBStep` derivations from `BranchState.root`.

## Main declarations

- `Papers.arxiv_2405_09162.isSaturatedCommon_iff_no_step`,
  `Papers.arxiv_2405_09162.isSaturatedK_iff_no_step`,
  `Papers.arxiv_2405_09162.isSaturatedIB_iff_no_step`: saturation holds iff no non-redundant rule
  step applies.
- `Papers.arxiv_2405_09162.ReachableInv`: structural invariants (nominal tracking, accessibility
  shape, unique parent in $\prec_\Theta$, and introduction-order monotonicity) preserved across all
  rule transitions.
- `Papers.arxiv_2405_09162.ReachableInv.of_kStep`,
  `Papers.arxiv_2405_09162.ReachableInv.of_ibStep`: preservation of `ReachableInv` under `KStep`
  and `IBStep`.

## Source correspondence

- `main.tex` (`\label{secsyntaxK}`, Definition `deftableau` i),
  Figure `figrules`): `isSaturatedCommon_iff_no_step`, `isSaturatedK_iff_no_step`, `ReachableInv`.
- `main.tex` (`\label{subseccomp}`, Definition `defsat` and
  lines 561–567): `isSaturatedIB_iff_no_step`, `ReachableInv.of_ibStep`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_09162

universe u v

section SaturationCharacterizations

variable {P : Type u} {N : Type v}

/-- Every `CommonRuleStep` produces a nonempty list of child states, each extending `s.items` and
`s.introList` while keeping `rootNom` and `rootFormula` fixed. -/
theorem CommonRuleStep.children_spec {s : BranchState P N} {children : List (BranchState P N)}
    (h : CommonRuleStep s children) :
    children ≠ [] ∧ ∀ s' ∈ children,
      s'.rootNom = s.rootNom ∧ s'.rootFormula = s.rootFormula ∧
      s.items <+: s'.items ∧ s.introList <+: s'.introList := by
  cases h <;> simp

/-- Every `KStep` produces a nonempty list of child states extending `s`. -/
theorem KStep.children_spec {s : BranchState P N} {children : List (BranchState P N)}
    (h : KStep s children) :
    children ≠ [] ∧ ∀ s' ∈ children,
      s'.rootNom = s.rootNom ∧ s'.rootFormula = s.rootFormula ∧
      s.items <+: s'.items ∧ s.introList <+: s'.introList := by
  cases h with
  | common hc => exact hc.children_spec
  | negNom _ => simp
  | dia _ _ _ => simp

/-- Every `IBStep` produces a nonempty list of child states extending `s`. -/
theorem IBStep.children_spec {s : BranchState P N} {children : List (BranchState P N)}
    (h : IBStep s children) :
    children ≠ [] ∧ ∀ s' ∈ children,
      s'.rootNom = s.rootNom ∧ s'.rootFormula = s.rootFormula ∧
      s.items <+: s'.items ∧ s.introList <+: s'.introList := by
  cases h with
  | common hc => exact hc.children_spec
  | ref _ => simp
  | irest _ => simp
  | boxSymPos _ _ => simp
  | boxSym _ _ => simp
  | diaIB _ _ _ _ => simp

/-- If `s.items <+: s'.items` and `s'` contains an item not in `s.items`, then
`s.items.length < s'.items.length`. -/
theorem items_length_lt_of_prefix_of_not_mem {s s' : BranchState P N}
    (hpref : s.items <+: s'.items) {item : BranchItem P N}
    (hmem : item ∈ s'.items) (hnot : item ∉ s.items) :
    s.items.length < s'.items.length := by
  obtain ⟨tail, htail⟩ := hpref
  rw [← htail] at hmem ⊢
  cases tail with
  | nil =>
    rw [List.append_nil] at hmem
    exact absurd hmem hnot
  | cons x xs =>
    simp

/-- Equivalence between `IsSaturatedCommon` and absence of non-redundant `CommonRuleStep`s. -/
theorem isSaturatedCommon_iff_no_step (s : BranchState P N) :
    IsSaturatedCommon s ↔ ¬ ∃ children, CommonRuleStep s children ∧ AddsNewItem s children := by
  constructor
  · rintro ⟨hnn, hand, hnand, hndia, hat, hnat, hid⟩ ⟨children, hstep, hnew⟩
    cases hstep with
    | negNeg h =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hnot hmem
      · exact hnot (hnn _ _ _ h)
    | andRule h =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | rfl | rfl
      · exact hnot hmem
      · exact hnot (hand _ _ _ _ h).1
      · exact hnot (hand _ _ _ _ h).2
    | negAnd h =>
      rcases hnand _ _ _ _ h with hl | hr
      · obtain ⟨item, hmem, hnot⟩ := hnew _ List.mem_cons_self
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact hnot hmem
        · exact hnot hl
      · obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact hnot hmem
        · exact hnot hr
    | negDia h₁ h₂ =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hnot hmem
      · exact hnot (hndia _ _ _ _ _ h₁ h₂)
    | atRule h =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hnot hmem
      · exact hnot (hat _ _ _ _ h)
    | negAt h =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hnot hmem
      · exact hnot (hnat _ _ _ _ h)
    | idRule h₁ h₂ =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hnot hmem
      · exact hnot (hid _ _ _ _ h₁ h₂)
  · intro hno
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i φ b h
      by_contra hnot
      exact hno ⟨_, CommonRuleStep.negNeg h, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨i, φ, false⟩, by simp, hnot⟩⟩
    · intro i φ ψ b h
      refine ⟨?_, ?_⟩
      · by_contra hnot
        exact hno ⟨_, CommonRuleStep.andRule h, fun s' hs' ↦ by
          rw [List.mem_singleton] at hs'; subst hs'
          exact ⟨⟨i, φ, false⟩, by simp, hnot⟩⟩
      · by_contra hnot
        exact hno ⟨_, CommonRuleStep.andRule h, fun s' hs' ↦ by
          rw [List.mem_singleton] at hs'; subst hs'
          exact ⟨⟨i, ψ, false⟩, by simp, hnot⟩⟩
    · intro i φ ψ b h
      by_contra hnot
      rw [not_or] at hnot
      exact hno ⟨_, CommonRuleStep.negAnd h, fun s' hs' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl
        · exact ⟨⟨i, φ.neg, false⟩, by simp, hnot.1⟩
        · exact ⟨⟨i, ψ.neg, false⟩, by simp, hnot.2⟩⟩
    · intro i j φ b₁ b₂ h₁ h₂
      by_contra hnot
      exact hno ⟨_, CommonRuleStep.negDia h₁ h₂, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨j, φ.neg, false⟩, by simp, hnot⟩⟩
    · intro i j φ b h
      by_contra hnot
      exact hno ⟨_, CommonRuleStep.atRule h, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨j, φ, false⟩, by simp, hnot⟩⟩
    · intro i j φ b h
      by_contra hnot
      exact hno ⟨_, CommonRuleStep.negAt h, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨j, φ.neg, false⟩, List.mem_append_right _ (List.mem_singleton_self _), hnot⟩⟩
    · intro i j φ b₂ h₁ h₂
      by_contra hnot
      exact hno ⟨_, CommonRuleStep.idRule h₁ h₂, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨j, φ, false⟩, by simp, hnot⟩⟩

/-- When `N` is infinite, `IsSaturatedK s` holds iff no non-redundant `KStep` applies to `s`. -/
theorem isSaturatedK_iff_no_step [Infinite N] (s : BranchState P N) :
    IsSaturatedK s ↔ ¬ ∃ children, KStep s children ∧ AddsNewItem s children := by
  rw [isSaturatedK_def, isSaturatedCommon_iff_no_step]
  constructor
  · rintro ⟨hcom, hneg, hdia⟩ ⟨children, hstep, hnew⟩
    cases hstep with
    | common hc => exact hcom ⟨children, hc, hnew⟩
    | negNom h =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hnot hmem
      · exact hnot (hneg _ _ _ h)
    | dia h _ hnotwit => exact hnotwit (hdia _ _ h)
  · intro hno
    refine ⟨fun ⟨c, hc, hn⟩ ↦ hno ⟨c, KStep.common hc, hn⟩, ?_, ?_⟩
    · intro i j b h
      by_contra hnot
      exact hno ⟨_, KStep.negNom h, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨j, .nom j, false⟩, List.mem_append_right _ (List.mem_singleton_self _), hnot⟩⟩
    · intro i φ h
      by_contra hnot
      classical
      obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset
        (s.introList.toFinset ∪ (s.items.map BranchItem.nom).toFinset)
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, not_or, not_exists,
        not_and] at hj
      exact hno ⟨_, KStep.dia h hj.1 hnot, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨j, φ, false⟩, by simp, fun hmem ↦ hj.2 _ hmem rfl⟩⟩

/-- When `N` is infinite, `IsSaturatedIB s` holds iff no non-redundant `IBStep` applies to `s`. -/
theorem isSaturatedIB_iff_no_step [Infinite N] (s : BranchState P N) :
    IsSaturatedIB s ↔ ¬ ∃ children, IBStep s children ∧ AddsNewItem s children := by
  rw [isSaturatedIB_def, isSaturatedCommon_iff_no_step]
  constructor
  · rintro ⟨hcom, href, hirr, hsym, hdia⟩ ⟨children, hstep, hnew⟩
    cases hstep with
    | common hc => exact hcom ⟨children, hc, hnew⟩
    | ref hi =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hnot hmem
      · exact hnot (href _ hi)
    | irest hi =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hnot hmem
      · exact hnot (hirr _ hi)
    | @boxSymPos i j φ b₁ b₂ h₁ h₂ =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hnot hmem
      · rw [HybridFormula.box_def] at h₁
        have hnn_mem : ⟨j, φ.neg.neg, false⟩ ∈ s.items := hsym i j φ.neg b₁ b₂ h₁ h₂
        have hcom' : IsSaturatedCommon s := (isSaturatedCommon_iff_no_step s).mpr hcom
        exact hnot (hcom'.1 j φ false hnn_mem)
    | boxSym h₁ h₂ =>
      obtain ⟨item, hmem, hnot⟩ := hnew _ (List.mem_singleton_self _)
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hnot hmem
      · exact hnot (hsym _ _ _ _ _ h₁ h₂)
    | diaIB h hq _ hnotwit => exact hnotwit (hdia _ _ h hq)
  · intro hno
    refine ⟨fun ⟨c, hc, hn⟩ ↦ hno ⟨c, IBStep.common hc, hn⟩, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_contra hnot
      exact hno ⟨_, IBStep.ref hi, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨i, .nom i, false⟩, List.mem_append_right _ (List.mem_singleton_self _), hnot⟩⟩
    · intro i hi
      by_contra hnot
      exact hno ⟨_, IBStep.irest hi, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨i, (HybridFormula.nom i).dia.neg, false⟩,
          List.mem_append_right _ (List.mem_singleton_self _), hnot⟩⟩
    · intro i j ψ b₁ b₂ h₁ h₂
      by_contra hnot
      exact hno ⟨_, IBStep.boxSym h₁ h₂, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨j, ψ.neg, false⟩, List.mem_append_right _ (List.mem_singleton_self _), hnot⟩⟩
    · intro i φ h hq
      by_contra hnot
      classical
      obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset
        (s.introList.toFinset ∪ (s.items.map BranchItem.nom).toFinset)
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, not_or, not_exists,
        not_and] at hj
      exact hno ⟨_, IBStep.diaIB h hq hj.1 hnot, fun s' hs' ↦ by
        rw [List.mem_singleton] at hs'; subst hs'
        exact ⟨⟨j, φ, false⟩, by simp, fun hmem ↦ hj.2 _ hmem rfl⟩⟩

end SaturationCharacterizations

section ReachableInvariants

variable {P : Type u} {N : Type v}

/-- Structural invariant satisfied by all branch states reachable from `BranchState.root`. -/
structure ReachableInv (s : BranchState P N) : Prop where
  /-- The root item `@_{rootNom} rootFormula` is present on the branch. -/
  root_mem_items : ⟨s.rootNom, s.rootFormula, false⟩ ∈ s.items
  /-- `introList` starts with `rootNom :: formulaNominalsList rootFormula`. -/
  introList_prefix : ∃ tail : List N,
    s.introList = s.rootNom :: formulaNominalsList s.rootFormula ++ tail
  /-- Every nominal occurring in any item on `s` has been recorded in `s.introList`. -/
  occurs_mem_introList : ∀ item ∈ s.items, ∀ k : N, item.occursIn k → k ∈ s.introList
  /-- Every accessibility-tagged item has the form `@_i ◇ j *` for a fresh nominal `j` not in the
  root formula. -/
  acc_shape : ∀ item ∈ s.items, item.isAcc = true →
    ∃ j : N, item.formula = .dia (.nom j) ∧ j ≠ s.rootNom ∧
      ¬ HybridFormula.OccursIn j s.rootFormula
  /-- Every generated nominal has at most one parent under $\prec_\Theta$. -/
  gen_unique_parent : ∀ i₁ i₂ j : N, GenRel s i₁ j → GenRel s i₂ j → i₁ = i₂
  /-- Whenever $i \prec_\Theta j$, `i` appears strictly before the first occurrence of `j` in
  `s.introList`. -/
  gen_intro_order : ∀ i j : N, GenRel s i j →
    ∃ l₁ l₂ : List N, s.introList = l₁ ++ (j :: l₂) ∧ j ∉ l₁ ∧ i ∈ l₁

/-- The initial state `BranchState.root i₀ φ₀` satisfies `ReachableInv`. -/
theorem ReachableInv.root (i₀ : N) (φ₀ : HybridFormula P N) :
    ReachableInv (BranchState.root i₀ φ₀) where
  root_mem_items := by simp
  introList_prefix := ⟨[], by simp⟩
  occurs_mem_introList := by
    intro item hmem k hk
    simp only [BranchState.root_items, List.mem_singleton] at hmem
    subst hmem
    simp only [BranchItem.occursIn_iff, BranchState.root_introList, List.mem_cons,
      mem_formulaNominalsList_iff] at hk ⊢
    exact hk
  acc_shape := by
    intro item hmem hacc
    simp only [BranchState.root_items, List.mem_singleton] at hmem
    subst hmem
    cases hacc
  gen_unique_parent := by
    intro _ _ _ h₁ _
    simp at h₁
  gen_intro_order := by
    intro _ _ h
    simp at h

/-- `s.rootNom` always belongs to `s.introList` on any reachable state. -/
theorem ReachableInv.rootNom_mem_introList {s : BranchState P N} (hinv : ReachableInv s) :
    s.rootNom ∈ s.introList := by
  obtain ⟨tail, hpref⟩ := hinv.introList_prefix
  rw [hpref]
  exact List.mem_cons_self

/-- Every nominal occurring in `s.rootFormula` belongs to `s.introList` on any reachable state. -/
theorem ReachableInv.rootFormula_occurs_mem_introList {s : BranchState P N}
    (hinv : ReachableInv s) {k : N} (hk : HybridFormula.OccursIn k s.rootFormula) :
    k ∈ s.introList :=
  hinv.occurs_mem_introList _ hinv.root_mem_items k (Or.inr hk)

/-- No nominal occurring in the root formula `@_{rootNom} rootFormula` has a parent under
`GenRel s`. -/
theorem ReachableInv.not_genRel_of_root {s : BranchState P N} (hinv : ReachableInv s)
    {i j : N} (hj : j = s.rootNom ∨ HybridFormula.OccursIn j s.rootFormula) :
    ¬ GenRel s i j := by
  intro hgen
  obtain ⟨j', hform, hj_ne, hj_notocc⟩ := hinv.acc_shape _ hgen rfl
  have heq : j' = j := by
    cases HybridFormula.dia_inj.mp hform
    rfl
  subst heq
  rcases hj with rfl | hocc
  · exact hj_ne rfl
  · exact hj_notocc hocc

/-- On a reachable state, no accessibility-tagged item has a body that is a quasi-subformula of
`s.rootFormula`. -/
theorem ReachableInv.not_isQuasiSubformula_of_isAcc {s : BranchState P N} (hinv : ReachableInv s)
    {item : BranchItem P N} (hmem : item ∈ s.items) (hacc : item.isAcc = true) :
    ¬ HybridFormula.IsQuasiSubformula item.formula s.rootFormula := by
  obtain ⟨j, hform, _, hnotocc⟩ := hinv.acc_shape item hmem hacc
  rw [hform, HybridFormula.isQuasiSubformula_def]
  rintro (hsub | ⟨χ, hneg, _⟩)
  · exact hnotocc (HybridFormula.OccursIn.of_isSubformula hsub (by simp))
  · cases hneg

/-- On a reachable state, membership in `trueSet s i` uses only `isAcc = false` items. -/
theorem ReachableInv.mem_trueSet_iff_false {s : BranchState P N} (hinv : ReachableInv s)
    {i : N} {φ : HybridFormula P N} :
    φ ∈ trueSet s i ↔
      ⟨i, φ, false⟩ ∈ s.items ∧ HybridFormula.IsQuasiSubformula φ s.rootFormula := by
  rw [mem_trueSet_iff]
  refine and_congr_left fun hq ↦ ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ⟨false, h⟩⟩
  cases b with
  | false => exact hb
  | true => exact absurd hq (hinv.not_isQuasiSubformula_of_isAcc hb rfl)

/-- On a reachable state, `GenRel s` strictly increases `s.introList.idxOf`. -/
theorem ReachableInv.idxOf_lt_of_genRel [DecidableEq N] {s : BranchState P N}
    (hinv : ReachableInv s) {i j : N} (hgen : GenRel s i j) :
    s.introList.idxOf i < s.introList.idxOf j := by
  obtain ⟨l₁, l₂, hl, hj_not, hi_mem⟩ := hinv.gen_intro_order i j hgen
  rw [hl, List.idxOf_append_of_mem hi_mem, List.idxOf_append_of_notMem hj_not, List.idxOf_cons_self]
  simpa using List.idxOf_lt_length_of_mem hi_mem

/-- On a reachable state, `GenRel s` is well-founded (no infinite descending parent chain). -/
theorem ReachableInv.wellFounded_genRel {s : BranchState P N} (hinv : ReachableInv s) :
    WellFounded (GenRel s) := by
  classical
  exact Subrelation.wf (fun {_ _} h ↦ hinv.idxOf_lt_of_genRel h)
    (measure (fun x : N ↦ s.introList.idxOf x)).wf

private theorem ReachableInv.append_nonAcc {s : BranchState P N} (hinv : ReachableInv s)
    {newItems : List (BranchItem P N)}
    (hocc : ∀ item ∈ newItems, ∀ k : N, item.occursIn k → k ∈ s.introList)
    (hnonAcc : ∀ item ∈ newItems, item.isAcc = false) :
    ReachableInv (s.appendItems newItems []) where
  root_mem_items := by simp [hinv.root_mem_items]
  introList_prefix := by simpa using hinv.introList_prefix
  occurs_mem_introList := by
    intro item hmem k hk
    simp only [BranchState.appendItems_items, BranchState.appendItems_introList, List.append_nil,
      List.mem_append] at hmem ⊢
    rcases hmem with hmem | hmem
    · exact hinv.occurs_mem_introList item hmem k hk
    · exact hocc item hmem k hk
  acc_shape := by
    intro item hmem hacc
    simp only [BranchState.appendItems_items, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact hinv.acc_shape item hmem hacc
    · rw [hnonAcc item hmem] at hacc; cases hacc
  gen_unique_parent := by
    intro i₁ i₂ j h₁ h₂
    have h₁' : GenRel s i₁ j := by
      simp only [genRel_iff, BranchState.appendItems_items, List.mem_append] at h₁
      rcases h₁ with h₁ | h₁
      · exact h₁
      · have := hnonAcc _ h₁; cases this
    have h₂' : GenRel s i₂ j := by
      simp only [genRel_iff, BranchState.appendItems_items, List.mem_append] at h₂
      rcases h₂ with h₂ | h₂
      · exact h₂
      · have := hnonAcc _ h₂; cases this
    exact hinv.gen_unique_parent i₁ i₂ j h₁' h₂'
  gen_intro_order := by
    intro i j h
    have h' : GenRel s i j := by
      simp only [genRel_iff, BranchState.appendItems_items, List.mem_append] at h
      rcases h with h | h
      · exact h
      · have := hnonAcc _ h; cases this
    simpa using hinv.gen_intro_order i j h'

private theorem ReachableInv.append_dia {s : BranchState P N} (hinv : ReachableInv s)
    {i j : N} {φ : HybridFormula P N}
    (hmem : ⟨i, .dia φ, false⟩ ∈ s.items) (hj : j ∉ s.introList) :
    ReachableInv (s.appendItems [⟨i, .dia (.nom j), true⟩, ⟨j, φ, false⟩] [j]) := by
  have hi_mem : i ∈ s.introList :=
    hinv.occurs_mem_introList _ hmem i (Or.inl rfl)
  have hφ_mem : ∀ k : N, HybridFormula.OccursIn k φ → k ∈ s.introList := fun k hk ↦
    hinv.occurs_mem_introList _ hmem k (Or.inr (by simpa using hk))
  obtain ⟨tail, hpref⟩ := hinv.introList_prefix
  have hj_ne_root : j ≠ s.rootNom := fun heq ↦ hj (by rw [heq, hpref]; simp)
  have hj_not_rootFormula : ¬ HybridFormula.OccursIn j s.rootFormula := fun hocc ↦
    hj (by rw [hpref]; simp [hocc])
  have hno_old_gen : ∀ m : N, ¬ GenRel s m j := fun m hm ↦
    hj (hinv.occurs_mem_introList _ hm j (Or.inr (by simp)))
  refine
    { root_mem_items := by simp [hinv.root_mem_items]
      introList_prefix := ⟨tail ++ [j], by simp [hpref, List.append_assoc]⟩
      occurs_mem_introList := ?_
      acc_shape := ?_
      gen_unique_parent := ?_
      gen_intro_order := ?_ }
  · intro item hitem k hk
    simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hitem
    simp only [BranchState.appendItems_introList, List.mem_append, List.mem_singleton]
    rcases hitem with hitem | rfl | rfl
    · exact Or.inl (hinv.occurs_mem_introList item hitem k hk)
    · simp only [BranchItem.occursIn_iff, HybridFormula.occursIn_dia,
        HybridFormula.occursIn_nom] at hk
      rcases hk with rfl | rfl
      · exact Or.inl hi_mem
      · exact Or.inr rfl
    · simp only [BranchItem.occursIn_iff] at hk
      rcases hk with rfl | hk
      · exact Or.inr rfl
      · exact Or.inl (hφ_mem k hk)
  · intro item hitem hacc
    simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hitem
    rcases hitem with hitem | rfl | rfl
    · exact hinv.acc_shape item hitem hacc
    · exact ⟨j, rfl, hj_ne_root, hj_not_rootFormula⟩
    · cases hacc
  · intro i₁ i₂ m h₁ h₂
    simp only [genRel_iff, BranchState.appendItems_items, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, BranchItem.mk.injEq, HybridFormula.dia_inj,
      HybridFormula.nom.injEq, and_true, reduceCtorEq, and_false] at h₁ h₂
    rcases h₁ with h₁ | ⟨rfl, rfl⟩
    · rcases h₂ with h₂ | ⟨rfl, rfl⟩
      · exact hinv.gen_unique_parent i₁ i₂ m h₁ h₂
      · exact absurd h₁ (hno_old_gen i₁)
    · rcases h₂ with h₂ | ⟨rfl, _⟩
      · exact absurd h₂ (hno_old_gen i₂)
      · rfl
  · intro m₁ m₂ hm
    simp only [genRel_iff, BranchState.appendItems_items, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, BranchItem.mk.injEq, HybridFormula.dia_inj,
      HybridFormula.nom.injEq, and_true, reduceCtorEq, and_false] at hm
    rcases hm with hm | ⟨rfl, rfl⟩
    · obtain ⟨l₁, l₂, hl, hm₂, hm₁⟩ := hinv.gen_intro_order m₁ m₂ hm
      exact ⟨l₁, l₂ ++ [j], by simp [hl], hm₂, hm₁⟩
    · exact ⟨s.introList, [], by simp, hj, hi_mem⟩

/-- `ReachableInv` is preserved across all child states of `CommonRuleStep`. -/
theorem ReachableInv.of_commonRuleStep {s s' : BranchState P N} {children : List (BranchState P N)}
    (hinv : ReachableInv s) (hstep : CommonRuleStep s children) (hs' : s' ∈ children) :
    ReachableInv s' := by
  cases hstep with
  | @negNeg i φ b h =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    rw [List.mem_singleton] at hitem; subst hitem
    rcases BranchItem.occursIn_iff.mp hk with rfl | hk
    · exact hinv.occurs_mem_introList _ h _ (Or.inl rfl)
    · exact hinv.occurs_mem_introList _ h _ (Or.inr hk)
  | @andRule i φ ψ b h =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hitem
    rcases hitem with rfl | rfl
    · rcases BranchItem.occursIn_iff.mp hk with rfl | hk
      · exact hinv.occurs_mem_introList _ h _ (Or.inl rfl)
      · exact hinv.occurs_mem_introList _ h _ (Or.inr (Or.inl hk))
    · rcases BranchItem.occursIn_iff.mp hk with rfl | hk
      · exact hinv.occurs_mem_introList _ h _ (Or.inl rfl)
      · exact hinv.occurs_mem_introList _ h _ (Or.inr (Or.inr hk))
  | @negAnd i φ ψ b h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
      rw [List.mem_singleton] at hitem; subst hitem
      rcases BranchItem.occursIn_iff.mp hk with rfl | hk
      · exact hinv.occurs_mem_introList _ h _ (Or.inl rfl)
      · rw [HybridFormula.occursIn_neg] at hk
        exact hinv.occurs_mem_introList _ h _ (Or.inr (Or.inl hk))
    · refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
      rw [List.mem_singleton] at hitem; subst hitem
      rcases BranchItem.occursIn_iff.mp hk with rfl | hk
      · exact hinv.occurs_mem_introList _ h _ (Or.inl rfl)
      · rw [HybridFormula.occursIn_neg] at hk
        exact hinv.occurs_mem_introList _ h _ (Or.inr (Or.inr hk))
  | @negDia i j φ b₁ b₂ h₁ h₂ =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    rw [List.mem_singleton] at hitem; subst hitem
    rcases BranchItem.occursIn_iff.mp hk with rfl | hk
    · exact hinv.occurs_mem_introList _ h₂ _ (Or.inr rfl)
    · rw [HybridFormula.occursIn_neg] at hk
      exact hinv.occurs_mem_introList _ h₁ _ (Or.inr hk)
  | @atRule i j φ b h =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    rw [List.mem_singleton] at hitem; subst hitem
    rcases BranchItem.occursIn_iff.mp hk with rfl | hk
    · exact hinv.occurs_mem_introList _ h _ (Or.inr (Or.inl rfl))
    · exact hinv.occurs_mem_introList _ h _ (Or.inr (Or.inr hk))
  | @negAt i j φ b h =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    rw [List.mem_singleton] at hitem; subst hitem
    rcases BranchItem.occursIn_iff.mp hk with rfl | hk
    · exact hinv.occurs_mem_introList _ h _ (Or.inr (Or.inl rfl))
    · rw [HybridFormula.occursIn_neg] at hk
      exact hinv.occurs_mem_introList _ h _ (Or.inr (Or.inr hk))
  | @idRule i j φ b₂ h₁ h₂ =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    rw [List.mem_singleton] at hitem; subst hitem
    rcases BranchItem.occursIn_iff.mp hk with rfl | hk
    · exact hinv.occurs_mem_introList _ h₂ _ (Or.inr rfl)
    · exact hinv.occurs_mem_introList _ h₁ _ (Or.inr hk)

/-- `ReachableInv` is preserved across all child states of `KStep`. -/
theorem ReachableInv.of_kStep {s s' : BranchState P N} {children : List (BranchState P N)}
    (hinv : ReachableInv s) (hstep : KStep s children) (hs' : s' ∈ children) :
    ReachableInv s' := by
  cases hstep with
  | common hc => exact hinv.of_commonRuleStep hc hs'
  | @negNom i j b h =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    rw [List.mem_singleton] at hitem; subst hitem
    have hj : j ∈ s.introList := hinv.occurs_mem_introList _ h j (Or.inr rfl)
    rcases BranchItem.occursIn_iff.mp hk with rfl | hk
    · exact hj
    · rw [HybridFormula.occursIn_nom] at hk
      subst hk; exact hj
  | dia h hj _ =>
    rw [List.mem_singleton] at hs'; subst hs'
    exact hinv.append_dia h hj

/-- `ReachableInv` is preserved across all child states of `IBStep`. -/
theorem ReachableInv.of_ibStep {s s' : BranchState P N} {children : List (BranchState P N)}
    (hinv : ReachableInv s) (hstep : IBStep s children) (hs' : s' ∈ children) :
    ReachableInv s' := by
  cases hstep with
  | common hc => exact hinv.of_commonRuleStep hc hs'
  | @ref i hi =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    rw [List.mem_singleton] at hitem; subst hitem
    rcases BranchItem.occursIn_iff.mp hk with rfl | hk
    · exact hi
    · rw [HybridFormula.occursIn_nom] at hk
      subst hk; exact hi
  | @irest i hi =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    rw [List.mem_singleton] at hitem; subst hitem
    rcases BranchItem.occursIn_iff.mp hk with rfl | hk
    · exact hi
    · rw [HybridFormula.occursIn_neg, HybridFormula.occursIn_dia, HybridFormula.occursIn_nom] at hk
      subst hk; exact hi
  | @boxSymPos i j φ b₁ b₂ h₁ h₂ =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    rw [List.mem_singleton] at hitem; subst hitem
    rcases BranchItem.occursIn_iff.mp hk with rfl | hk
    · exact hinv.occurs_mem_introList _ h₂ _ (Or.inl rfl)
    · rw [HybridFormula.box_def] at h₁
      exact hinv.occurs_mem_introList _ h₁ _ (Or.inr hk)
  | @boxSym i j ψ b₁ b₂ h₁ h₂ =>
    rw [List.mem_singleton] at hs'; subst hs'
    refine hinv.append_nonAcc (fun item hitem k hk ↦ ?_) (by simp)
    rw [List.mem_singleton] at hitem; subst hitem
    rcases BranchItem.occursIn_iff.mp hk with rfl | hk
    · exact hinv.occurs_mem_introList _ h₂ _ (Or.inl rfl)
    · rw [HybridFormula.occursIn_neg] at hk
      exact hinv.occurs_mem_introList _ h₁ _ (Or.inr hk)
  | diaIB h _ hj _ =>
    rw [List.mem_singleton] at hs'; subst hs'
    exact hinv.append_dia h hj

end ReachableInvariants

end Papers.arxiv_2405_09162
