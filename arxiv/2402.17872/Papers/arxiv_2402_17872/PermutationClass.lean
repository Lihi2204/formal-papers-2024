module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryce Alan Christopherson, Darian Colgrove,
   "Conditional Park--Pham Bounds under Positive Correlation", arXiv:2402.17872v3,
   https://arxiv.org/abs/2402.17872v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17872.Background
public import PaperLib.Combinatorics.PermutationPattern.CatalanAvoidance
public import PaperLib.Combinatorics.Ramsey.PosetRamsey
public import PaperLib.Combinatorics.Permutation.WilfCollapse
public import PaperLib.Order.Lattice.OrthomodularPoset.Basic

/-!
# Finite Poset Minimal Elements and Stack-Sortable Permutation Classes

Formalization of the poset-minimal-element reduction and permutation-class constructions for
Section 5 (Examples 5.2 and 5.4) of Bryce Alan Christopherson and Darian Colgrove,
*Conditional Park--Pham Bounds under Positive Correlation* (`arXiv:2402.17872v3`).
-/

public section
noncomputable section

namespace Papers.arxiv_2402_17872

open BooleanFunction

section PosetEmbedding

/-- The finset of minimal elements of a subset `U` in a finite poset `P`. -/
@[expose] def posetMinimalElements {P : Type*} [PartialOrder P] [Finite P]
    (U : Set P) : Finset P :=
  (Set.toFinite (PaperLib.Order.minimalElements U)).toFinset

/-- Definitional characterization of `posetMinimalElements`. -/
lemma posetMinimalElements_def {P : Type*} [PartialOrder P] [Finite P] (U : Set P) :
    posetMinimalElements U = (Set.toFinite (PaperLib.Order.minimalElements U)).toFinset := rfl

/-- Membership in `posetMinimalElements U` characterizes minimal elements of `U`. -/
@[simp] lemma mem_posetMinimalElements_iff {P : Type*} [PartialOrder P] [Finite P]
    {U : Set P} {π : P} :
    π ∈ posetMinimalElements U ↔ π ∈ U ∧ ∀ τ ∈ U, τ ≤ π → τ = π :=
  (Set.Finite.mem_toFinset _).trans PaperLib.Order.mem_minimalElements_iff

/-- Every member of a subset `U` of a finite poset dominates some minimal element of `U`. -/
lemma exists_minimal_le_of_mem {P : Type*} [PartialOrder P] [Finite P]
    {U : Set P} {σ : P} (hσ : σ ∈ U) :
    ∃ π ∈ posetMinimalElements U, π ≤ σ := by
  obtain ⟨π, hπ, hπσ⟩ :=
    PaperLib.Order.exists_mem_minimalElements_le_of_finite (Set.toFinite U) hσ
  exact ⟨π, (Set.Finite.mem_toFinset _).mpr hπ, hπσ⟩

/-- A nonempty subset of a finite poset has at least one minimal element. -/
lemma posetMinimalElements_nonempty_of_nonempty {P : Type*} [PartialOrder P] [Finite P]
    {U : Set P} (hU : U.Nonempty) :
    (posetMinimalElements U).Nonempty := by
  obtain ⟨π, hπ⟩ := PaperLib.Order.minimalElements_nonempty_of_finite (Set.toFinite U) hU
  exact ⟨π, (Set.Finite.mem_toFinset _).mpr hπ⟩

/-- A nonempty upper set in a finite poset has nonempty minimal-element finset. -/
lemma posetMinimalElements_nonempty_of_upperSet {P : Type*} [PartialOrder P] [Finite P]
    (U : UpperSet P) (hU : (U : Set P).Nonempty) :
    (posetMinimalElements (U : Set P)).Nonempty :=
  posetMinimalElements_nonempty_of_nonempty hU

/-- The hitting family of minimal elements of `U` cuts out the image of `U` under
`Order.principalIdealEmbedding P`. -/
lemma hittingFamily_posetMinimal_inter_range_principalIdeal {P : Type*} [PartialOrder P]
    [Fintype P] (U : UpperSet P) :
    hittingFamily (posetMinimalElements (U : Set P)) ∩
        Set.range (Order.principalIdealEmbedding P) =
      (Order.principalIdealEmbedding P) '' (U : Set P) := by
  ext T
  simp only [Set.mem_inter_iff, mem_hittingFamily_iff, mem_posetMinimalElements_iff,
    Set.mem_range, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨π, ⟨hπU, _⟩, hπT⟩, σ, rfl⟩
    exact ⟨σ, U.upper (Order.mem_principalIdealEmbedding_iff.mp hπT) hπU, rfl⟩
  · rintro ⟨σ, hσU, rfl⟩
    obtain ⟨π, hπM, hπσ⟩ := exists_minimal_le_of_mem (U := (U : Set P)) hσU
    exact ⟨⟨π, mem_posetMinimalElements_iff.mp hπM,
      Order.mem_principalIdealEmbedding_iff.mpr hπσ⟩, σ, rfl⟩

/-- For a nonempty upper set `U`, the hitting family of minimal elements of `U` is a nontrivial
upper set in `2^P`. -/
lemma isNontrivialUpperSet_hittingFamily_posetMinimal {P : Type*} [PartialOrder P] [Fintype P]
    (U : UpperSet P) (hU : (U : Set P).Nonempty) :
    IsNontrivialUpperSet (hittingFamily (posetMinimalElements (U : Set P))) :=
  isNontrivialUpperSet_hittingFamily (posetMinimalElements_nonempty_of_upperSet U hU)

/-- For a nonempty upper set `U`, `maxMinimalCard (hittingFamily M) = 1`. -/
lemma maxMinimalCard_hittingFamily_posetMinimal {P : Type*} [PartialOrder P] [Fintype P]
    (U : UpperSet P) (hU : (U : Set P).Nonempty) :
    maxMinimalCard (hittingFamily (posetMinimalElements (U : Set P))) = 1 :=
  maxMinimalCard_hittingFamily (posetMinimalElements_nonempty_of_upperSet U hU)

/-- For a nonempty upper set `U`, `expectationThreshold (hittingFamily M) = 1 / (2 * |M|)`. -/
lemma expectationThreshold_hittingFamily_posetMinimal {P : Type*} [PartialOrder P] [Finite P]
    (U : UpperSet P) (hU : (U : Set P).Nonempty) :
    expectationThreshold (hittingFamily (posetMinimalElements (U : Set P))) =
      1 / (2 * ((posetMinimalElements (U : Set P)).card : ℝ)) :=
  expectationThreshold_hittingFamily (posetMinimalElements_nonempty_of_upperSet U hU)

end PosetEmbedding

section PermutationClass

/-- Permutation length on `WithBot PatternPerm`, sending `⊥` to `0` and `WithBot.some π` to
`π.size`. -/
@[expose] def permLength : WithBot PatternPerm → ℕ :=
  WithBot.recBotCoe 0 PatternPerm.size

/-- The empty permutation `⊥` has length `0`. -/
@[simp] lemma permLength_bot : permLength (⊥ : WithBot PatternPerm) = 0 := rfl

/-- A nonempty permutation `WithBot.some π` has length `π.size`. -/
@[simp] lemma permLength_coe (π : PatternPerm) : permLength (WithBot.some π) = π.size := rfl

/-- Pattern containment `σ ≤ τ` implies `permLength σ ≤ permLength τ`. -/
lemma permLength_le_of_le {σ τ : WithBot PatternPerm} (h : σ ≤ τ) :
    permLength σ ≤ permLength τ := by
  cases σ using WithBot.recBotCoe with
  | bot => simp
  | coe π₁ =>
    cases τ using WithBot.recBotCoe with
    | bot => exact absurd h (not_le_of_gt (WithBot.bot_lt_coe π₁))
    | coe π₂ => exact PatternPerm.size_le_of_le (WithBot.coe_le_coe.mp h)

/-- If `σ ≤ τ` and `permLength τ ≤ permLength σ`, then `σ = τ`. -/
lemma eq_of_le_of_permLength_le {σ τ : WithBot PatternPerm} (hle : σ ≤ τ)
    (hsz : permLength τ ≤ permLength σ) : σ = τ := by
  cases σ using WithBot.recBotCoe with
  | bot =>
    cases τ using WithBot.recBotCoe with
    | bot => rfl
    | coe π₂ =>
      simp only [permLength_bot, permLength_coe] at hsz
      exact absurd hsz (not_le_of_gt π₂.size_pos)
  | coe π₁ =>
    cases τ using WithBot.recBotCoe with
    | bot => exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe π₁))
    | coe π₂ =>
      simp only [permLength_coe] at hsz
      rw [PatternPerm.eq_of_le_of_size_le (WithBot.coe_le_coe.mp hle) hsz]

/-- Truncated permutation class `C_{\le n}` including the empty permutation `⊥`. -/
@[expose] def truncPermClass (C : Set PatternPerm) (n : ℕ) : Finset (WithBot PatternPerm) :=
  insert ⊥ ((Finset.Icc 1 n).biUnion fun r ↦
    (PatternPerm.classSlice C r).map ⟨WithBot.some, WithBot.coe_injective⟩)

/-- The empty permutation `⊥` belongs to `truncPermClass C n`. -/
@[simp] lemma bot_mem_truncPermClass (C : Set PatternPerm) (n : ℕ) :
    (⊥ : WithBot PatternPerm) ∈ truncPermClass C n := Finset.mem_insert_self _ _

/-- A nonempty permutation `WithBot.some π` lies in `truncPermClass C n` iff `π ∈ C` and
`π.size ≤ n`. -/
@[simp] lemma coe_mem_truncPermClass_iff {C : Set PatternPerm} {n : ℕ} {π : PatternPerm} :
    WithBot.some π ∈ truncPermClass C n ↔ π ∈ C ∧ π.size ≤ n := by
  simp only [truncPermClass, Finset.mem_insert, WithBot.coe_ne_bot, Finset.mem_biUnion,
    Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk,
    PatternPerm.mem_classSlice_iff, false_or]
  exact ⟨fun ⟨_, ⟨_, hrn⟩, _, ⟨rfl, hπ'C⟩, hEq⟩ ↦ (WithBot.coe_injective hEq) ▸ ⟨hπ'C, hrn⟩,
    fun ⟨hπC, hπn⟩ ↦ ⟨π.size, ⟨π.size_pos, hπn⟩, π, ⟨rfl, hπC⟩, rfl⟩⟩

/-- Membership characterization for `truncPermClass C n`. -/
lemma mem_truncPermClass_iff {C : Set PatternPerm} {n : ℕ} {σ : WithBot PatternPerm} :
    σ ∈ truncPermClass C n ↔ σ = ⊥ ∨ ∃ π ∈ C, π.size ≤ n ∧ σ = WithBot.some π := by
  cases σ using WithBot.recBotCoe with
  | bot => simp
  | coe π => simp [WithBot.coe_ne_bot, WithBot.coe_injective.eq_iff]

/-- Every truncated permutation class `truncPermClass C n` is nonempty (contains `⊥`). -/
lemma truncPermClass_nonempty (C : Set PatternPerm) (n : ℕ) : (truncPermClass C n).Nonempty :=
  ⟨⊥, bot_mem_truncPermClass C n⟩

/-- If `C` is downward closed, then `truncPermClass C n` is a lower set in `WithBot PatternPerm`. -/
lemma truncPermClass_isLowerSet {C : Set PatternPerm} (hC : IsLowerSet C) (n : ℕ) :
    IsLowerSet (truncPermClass C n : Set (WithBot PatternPerm)) := by
  intro σ τ hle hσ
  cases τ using WithBot.recBotCoe with
  | bot => exact Finset.mem_coe.mpr (bot_mem_truncPermClass C n)
  | coe π₂ =>
    cases σ using WithBot.recBotCoe with
    | bot => exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe π₂))
    | coe π₁ =>
      rw [Finset.mem_coe, coe_mem_truncPermClass_iff] at hσ ⊢
      have hπ : π₂ ≤ π₁ := WithBot.coe_le_coe.mp hle
      exact ⟨hC hπ hσ.1, (PatternPerm.size_le_of_le hπ).trans hσ.2⟩

private lemma card_biUnion_classSlice (C : Set PatternPerm) (k n : ℕ) :
    ((Finset.Icc k n).biUnion fun r ↦
      (PatternPerm.classSlice C r).map ⟨WithBot.some, WithBot.coe_injective⟩).card =
      ∑ r ∈ Finset.Icc k n, (PatternPerm.classSlice C r).card := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun r _ ↦ Finset.card_map _
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro σ h₁ h₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk,
      PatternPerm.mem_classSlice_iff] at h₁ h₂
    obtain ⟨π₁, ⟨rfl, _⟩, rfl⟩ := h₁; obtain ⟨π₂, ⟨rfl, _⟩, hEq⟩ := h₂
    cases WithBot.coe_injective hEq; exact hne rfl

/-- Cardinality of `truncPermClass C n` decomposes as
`1 + ∑ r ∈ Icc 1 n, (PatternPerm.classSlice C r).card`. -/
lemma card_truncPermClass (C : Set PatternPerm) (n : ℕ) :
    (truncPermClass C n).card =
      1 + ∑ r ∈ Finset.Icc 1 n, (PatternPerm.classSlice C r).card := by
  have hNotMem : (⊥ : WithBot PatternPerm) ∉ (Finset.Icc 1 n).biUnion fun r ↦
      (PatternPerm.classSlice C r).map ⟨WithBot.some, WithBot.coe_injective⟩ := by
    simp [WithBot.coe_ne_bot]
  rw [truncPermClass, Finset.card_insert_of_notMem hNotMem, card_biUnion_classSlice, add_comm]

end PermutationClass

section StackSortable

/-- The class `Av(231)` of one-stack-sortable (231-avoiding) permutations. -/
@[expose] def av231Class : Set PatternPerm := PatternPerm.avoidsClass {PatternPerm.perm231}

/-- Definitional characterization of `av231Class`. -/
lemma av231Class_def : av231Class = {π | π.Avoids PatternPerm.perm231} := by
  rw [av231Class, PatternPerm.avoidsClass_def]
  ext π; simp

/-- Membership characterization for `av231Class`. -/
@[simp] lemma mem_av231Class_iff {π : PatternPerm} :
    π ∈ av231Class ↔ π.Avoids PatternPerm.perm231 := by
  rw [av231Class, PatternPerm.mem_avoidsClass_iff, PatternPerm.avoids_iff]
  simp

/-- `av231Class` is downward closed under pattern containment. -/
lemma isLowerSet_av231Class : IsLowerSet av231Class :=
  (PatternPerm.isPermClass_def _).mp (PatternPerm.isPermClass_avoidsClass {PatternPerm.perm231})

/-- For `r > 0`, the number of `231`-avoiding permutations of length `r` equals `catalan r`. -/
theorem card_classSlice_av231Class (r : ℕ) (hr : 0 < r) :
    (PatternPerm.classSlice av231Class r).card = catalan r := by
  rw [← Equiv.Perm.card_avoidsPattern_perm231_eq_catalan r]; symm
  refine Finset.card_bij (fun ω _ ↦ PatternPerm.ofPerm hr ω) ?_
    (fun _ _ _ _ h ↦ PatternPerm.ofPerm_injective hr h) ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [PatternPerm.mem_classSlice_iff, PatternPerm.size_ofPerm, mem_av231Class_iff]
    exact ⟨rfl, (Equiv.Perm.avoidsPattern_iff_avoids_ofPerm hr ω PatternPerm.perm231).mp hω⟩
  · intro π hπ
    obtain ⟨hsz, hAv⟩ := PatternPerm.mem_classSlice_iff.mp hπ
    let ω := PatternPerm.sizeEquiv r hr ⟨π, hsz⟩
    have hEq : PatternPerm.ofPerm hr ω = π := by
      rw [← PatternPerm.sizeEquiv_symm_apply hr ω]; simp [ω]
    refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hEq⟩
    rw [Equiv.Perm.avoidsPattern_iff_avoids_ofPerm hr ω PatternPerm.perm231, hEq]
    exact mem_av231Class_iff.mp hAv

/-- Cardinality of `Av(231)_{\le n}` is `∑ r ∈ range (n + 1), catalan r`. -/
theorem card_truncPermClass_av231 (n : ℕ) :
    (truncPermClass av231Class n).card = ∑ r ∈ Finset.range (n + 1), catalan r := by
  rw [card_truncPermClass]
  have hSum : ∑ r ∈ Finset.Icc 1 n, (PatternPerm.classSlice av231Class r).card =
      ∑ r ∈ Finset.Icc 1 n, catalan r :=
    Finset.sum_congr rfl fun r hr ↦ card_classSlice_av231Class r (Finset.mem_Icc.mp hr).1
  have hRange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hSum, hRange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 n), catalan_zero]

/-- Upper set of permutations of length at least `k` inside `Av(231)_{\le n}`. -/
@[expose] def av231UpperSet (k n : ℕ) :
    UpperSet {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n} where
  carrier := {σ | k ≤ permLength σ.1}
  upper' _ _ hle hk := hk.trans (permLength_le_of_le hle)

/-- Membership in `av231UpperSet k n` means having length at least `k`. -/
@[simp] lemma mem_av231UpperSet_iff {k n : ℕ}
    {σ : {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n}} :
    σ ∈ av231UpperSet k n ↔ k ≤ permLength σ.1 := Iff.rfl

/-- Decidable membership in `(av231UpperSet k n : Set _)`. -/
instance instDecidablePredMemAv231UpperSet (k n : ℕ) :
    DecidablePred (· ∈ (av231UpperSet k n :
      Set {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})) :=
  fun σ ↦ inferInstanceAs (Decidable (k ≤ permLength σ.1))

/-- Decidable membership in `av231UpperSet k n`. -/
instance instDecidablePredAv231UpperSet (k n : ℕ) : DecidablePred (· ∈ av231UpperSet k n) :=
  fun σ ↦ inferInstanceAs (Decidable (k ≤ permLength σ.1))

/-- For `1 ≤ k ≤ n`, minimal elements of `av231UpperSet k n` are those of length `k`. -/
lemma posetMinimalElements_av231UpperSet {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {σ : {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n}} :
    σ ∈ posetMinimalElements (av231UpperSet k n : Set _) ↔ permLength σ.1 = k := by
  rw [mem_posetMinimalElements_iff, SetLike.mem_coe, mem_av231UpperSet_iff]
  constructor
  · rintro ⟨hkLen, hMin⟩
    rcases σ with ⟨σ₁, hσ₁⟩
    cases σ₁ using WithBot.recBotCoe with
    | bot => simp only [permLength_bot] at hkLen; omega
    | coe π =>
      simp only [permLength_coe] at hkLen ⊢
      obtain ⟨hπAv, _⟩ := coe_mem_truncPermClass_iff.mp hσ₁
      let S : Finset (Fin π.size) := Finset.univ.filter fun i : Fin π.size ↦ i.val < k
      have hSCard : S.card = k := by
        have hEq : S = Finset.univ.map ⟨Fin.castLE hkLen, Fin.castLE_injective hkLen⟩ := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castLE]
          exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
        rw [hEq, Finset.card_map, Finset.card_fin]
      have hS : S.Nonempty := Finset.card_pos.mp (hSCard ▸ hk)
      let π₀ : PatternPerm := π.subperm S hS
      have hπ₀Size : π₀.size = k := (PatternPerm.size_subperm π S hS).trans hSCard
      have hπ₀Le : π₀ ≤ π := PatternPerm.subperm_le π S hS
      let τ : {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n} :=
        ⟨WithBot.some π₀, coe_mem_truncPermClass_iff.mpr
          ⟨isLowerSet_av231Class hπ₀Le hπAv, hπ₀Size.symm ▸ hkn⟩⟩
      have hEq := hMin τ (by simp [τ, hπ₀Size]) (WithBot.coe_le_coe.mpr hπ₀Le)
      have hLen := congrArg (fun x ↦ permLength x.1) hEq
      simpa [τ, hπ₀Size] using hLen.symm
  · intro hEq
    exact ⟨hEq.ge, fun τ hτ hle ↦ Subtype.ext
      (eq_of_le_of_permLength_le hle (hEq.symm ▸ mem_av231UpperSet_iff.mp hτ))⟩

/-- For `1 ≤ k ≤ n`, the number of minimal elements of `av231UpperSet k n` is `catalan k`. -/
theorem card_posetMinimalElements_av231UpperSet {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (posetMinimalElements (av231UpperSet k n :
      Set {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})).card = catalan k := by
  rw [← card_classSlice_av231Class k hk]; symm
  refine Finset.card_bij
    (fun π hπ ↦ ⟨WithBot.some π,
      coe_mem_truncPermClass_iff.mpr
        ⟨(PatternPerm.mem_classSlice_iff.mp hπ).2,
          (PatternPerm.mem_classSlice_iff.mp hπ).1.symm ▸ hkn⟩⟩)
    (fun π hπ ↦ (posetMinimalElements_av231UpperSet hk hkn).mpr
      (by simpa using (PatternPerm.mem_classSlice_iff.mp hπ).1))
    (fun _ _ _ _ hEq ↦ WithBot.coe_injective (congrArg Subtype.val hEq)) ?_
  intro σ hσ
  have hLen : permLength σ.1 = k := (posetMinimalElements_av231UpperSet hk hkn).mp hσ
  rcases σ with ⟨σ₁, hσ₁⟩
  cases σ₁ using WithBot.recBotCoe with
  | bot => simp only [permLength_bot] at hLen; omega
  | coe π =>
    exact ⟨π, PatternPerm.mem_classSlice_iff.mpr
      ⟨hLen, (coe_mem_truncPermClass_iff.mp hσ₁).1⟩, rfl⟩

/-- For `1 ≤ k`, the cardinality of `av231UpperSet k n` is `∑ r ∈ Icc k n, catalan r`. -/
theorem card_av231UpperSet {k n : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter (fun σ : {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n} ↦
      σ ∈ av231UpperSet k n)).card = ∑ r ∈ Finset.Icc k n, catalan r := by
  have hSum : ∑ r ∈ Finset.Icc k n, catalan r =
      ∑ r ∈ Finset.Icc k n, (PatternPerm.classSlice av231Class r).card :=
    Finset.sum_congr rfl fun r hr ↦
      (card_classSlice_av231Class r (hk.trans (Finset.mem_Icc.mp hr).1)).symm
  rw [hSum, ← card_biUnion_classSlice]
  refine Finset.card_bij (fun σ _ ↦ σ.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro σ hσ
    have hkLen : k ≤ permLength σ.1 := mem_av231UpperSet_iff.mp (Finset.mem_filter.mp hσ).2
    rcases σ with ⟨σ₁, hσ₁⟩
    cases σ₁ using WithBot.recBotCoe with
    | bot => simp only [permLength_bot] at hkLen; omega
    | coe π =>
      obtain ⟨hπAv, hπn⟩ := coe_mem_truncPermClass_iff.mp hσ₁
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
        Function.Embedding.coeFn_mk, PatternPerm.mem_classSlice_iff]
      exact ⟨π.size, ⟨hkLen, hπn⟩, π, ⟨rfl, hπAv⟩, rfl⟩
  · intro τ hτ
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
      Function.Embedding.coeFn_mk, PatternPerm.mem_classSlice_iff] at hτ
    obtain ⟨r, ⟨hkr, hrn⟩, π, ⟨rfl, hπAv⟩, rfl⟩ := hτ
    refine ⟨⟨WithBot.some π, coe_mem_truncPermClass_iff.mpr ⟨hπAv, hrn⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [mem_av231UpperSet_iff] using hkr⟩, rfl⟩

/-- For `1 ≤ k ≤ n`, `av231UpperSet k n` is nonempty (contains `increasingPerm k`). -/
lemma av231UpperSet_nonempty {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (av231UpperSet k n :
      Set {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n}).Nonempty := by
  let π := PatternPerm.increasingPerm k hk
  have hπAv : π ∈ av231Class := by
    rw [mem_av231Class_iff, PatternPerm.avoids_perm231_iff]
    intro i j l hij hjl ⟨hli, _⟩
    simp only [π, PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply] at hli
    exact absurd (hij.trans hjl) (not_lt_of_gt hli)
  refine ⟨⟨WithBot.some π, coe_mem_truncPermClass_iff.mpr
    ⟨hπAv, (PatternPerm.size_increasingPerm k hk).symm ▸ hkn⟩⟩, ?_⟩
  simp only [SetLike.mem_coe, mem_av231UpperSet_iff, permLength_coe, π,
    PatternPerm.size_increasingPerm, le_rfl]

/-- For `1 ≤ k`, `av231UpperSet k n` is a proper subset of `Av(231)_{\le n}` (excludes `⊥`). -/
lemma av231UpperSet_ne_univ {k n : ℕ} (hk : 1 ≤ k) :
    (av231UpperSet k n :
      Set {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n}) ≠ Set.univ := by
  intro hEq
  have hMem : (⟨(⊥ : WithBot PatternPerm), bot_mem_truncPermClass av231Class n⟩ :
      {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n}) ∈
      (av231UpperSet k n : Set _) := hEq ▸ Set.mem_univ _
  simp only [SetLike.mem_coe, mem_av231UpperSet_iff, permLength_bot] at hMem; omega

end StackSortable

end Papers.arxiv_2402_17872
