module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Liang, Jingyu Lu, Manolis C. Tsakiris,
   Lihong Zhi, "Unlabeled Sensing Using Rank-One Moment Matrix Completion", arXiv:2405.16407,
   https://arxiv.org/abs/2405.16407. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16407.ExactDegree

/-!
# Birationality of the Power-Sum Map `f`

This file proves birationality of the power-sum morphism
`f(A, x) = (A, p₁(Ax), ..., p_{n+1}(Ax))` for `0 < n` and `n + 1 ≤ m` over a characteristic-zero
field `K`, establishing Theorem 1 of Hao Liang, Jingyu Lu, Manolis C. Tsakiris, and Lihong Zhi,
*Unlabeled Sensing Using Rank-One Moment Matrix Completion* (arXiv:2405.16407v1), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.16407».finrank_fieldKAp_n_succ_eq_factorial`:
  `[K(A, p₁(Ax), ..., p_{n+1}(Ax)) : K(A, p₁(Ax), ..., pₙ(Ax))] = n!`.
* `Papers.«arxiv-2405.16407».fieldKAp_n_succ_eq_top`:
  birationality of `f`, i.e., `K(A, p₁(Ax), ..., p_{n+1}(Ax)) = K(A, x)`.
* `Papers.«arxiv-2405.16407».exists_denom_mul_X_mem_adjoin_n_succ`:
  explicit polynomial rational-inverse representation `d * xⱼ ∈ K[A, p₁(Ax), ..., p_{n+1}(Ax)]`
  with `0 ≠ d ∈ K[A, p₁(Ax), ..., p_{n+1}(Ax)]`.

## Source correspondence

* Section 1 (`\label{thm:1}`) and Section 2.2 (`\label{2.2}`) of
  `arxiv.tex` (`arXiv:2405.16407v1`).
-/

namespace Papers.arxiv_2405_16407

open MvPolynomial

public section BirationalF

private def extraEntriesAfterSucc (m n : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ n + 1 ≤ p.1.1

private lemma extraEntriesAfterSucc_subset {m n : ℕ} :
    extraEntriesAfterSucc m n ⊆ extraEntries m n := by
  intro p hp
  have h : n + 1 ≤ p.1.1 := (Finset.mem_filter.mp hp).2
  exact mem_extraEntries.mpr (by omega)

private def embVarSucc {m n : ℕ} (hmn : n + 1 ≤ m) : Var (n + 1) n → Var m n
  | .inl (i, j) => .inl (Fin.castLE hmn i, j)
  | .inr j => .inr j

private lemma embVarSucc_injective {m n : ℕ} (hmn : n + 1 ≤ m) :
    Function.Injective (embVarSucc hmn) := by
  rintro (⟨i₁, j₁⟩ | j₁) (⟨i₂, j₂⟩ | j₂) h
  · simp only [embVarSucc, Sum.inl.injEq, Prod.mk.injEq] at h
    exact congrArg Sum.inl (Prod.ext (Fin.castLE_injective hmn h.1) h.2)
  · simp [embVarSucc] at h
  · simp [embVarSucc] at h
  · simp only [embVarSucc, Sum.inr.injEq] at h
    exact congrArg Sum.inr h

private lemma killVar_axEntryS {m n : ℕ} (K : Type*) [CommRing K]
    (S : Finset (Fin m × Fin n)) (p₀ : Fin m × Fin n) (i : Fin m) :
    killVar (K := K) (.inl p₀ : Var m n) (axEntryS K S i) = axEntryS K (insert p₀ S) i := by
  classical
  rw [axEntryS_def, axEntryS_def]
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hp : (i, j) = p₀
  · subst hp
    by_cases hmem : (i, j) ∈ S
    · simp [hmem, killVar_X]
    · simp [hmem, killVar_X]
  · have hne : (Sum.inl (i, j) : Var m n) ≠ .inl p₀ := fun h ↦ hp (Sum.inl.inj h)
    by_cases hmem : (i, j) ∈ S
    · have hmem' : (i, j) ∈ insert p₀ S := Finset.mem_insert_of_mem hmem
      simp [hmem, hmem', killVar_X]
    · have hmem' : (i, j) ∉ insert p₀ S := by
        rw [Finset.mem_insert]; exact not_or.mpr ⟨hp, hmem⟩
      simp [hmem, hmem', killVar_X, hne]

private lemma killVar_axPowerSumS {m n : ℕ} (K : Type*) [CommRing K]
    (S : Finset (Fin m × Fin n)) (p₀ : Fin m × Fin n) (k : ℕ) :
    killVar (K := K) (.inl p₀ : Var m n) (axPowerSumS K S k) =
      axPowerSumS K (insert p₀ S) k := by
  rw [axPowerSumS_def, axPowerSumS_def]
  simp only [map_sum, map_pow, killVar_axEntryS]

private lemma isIntegral_axPowerSumS {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    [CharZero K] (k : ℕ) :
    ∀ S : Finset (Fin m × Fin n), S ⊆ extraEntries m n →
      IsIntegral (fieldKApS K S)
        (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K S k)) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [fieldKApS_empty]
    have _ : FiniteDimensional (fieldKAp m n K n) (FuncField m n K) :=
      finiteDimensional_fieldKAp_n hnm K
    exact Algebra.IsIntegral.isIntegral _
  | @insert p₀ S _ ih =>
    intro hS_sub
    have hp₀_extra : p₀ ∈ extraEntries m n := hS_sub (Finset.mem_insert_self _ _)
    have hS_sub' : S ⊆ extraEntries m n :=
      Finset.Subset.trans (Finset.subset_insert _ _) hS_sub
    have hone_kill : killVar (K := K) (.inl p₀ : Var m n) (1 : PolyRing m n K) = 1 := map_one _
    have h1_ne : (1 : PolyRing m n K) ≠ 0 := one_ne_zero
    have h1_kill_ne : killVar (K := K) (.inl p₀ : Var m n) (1 : PolyRing m n K) ≠ 0 := by
      rw [hone_kill]; exact one_ne_zero
    have hint_div : IsIntegral (fieldKApS K S)
        (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K S k) /
          algebraMap (PolyRing m n K) (FuncField m n K) 1) := by
      rw [map_one, div_one]
      exact ih hS_sub'
    have hins := isIntegral_and_finrank_le_of_insert_extraEntry hnm K hS_sub' hp₀_extra
      h1_ne h1_kill_ne hint_div
    dsimp only at hins
    rw [hone_kill, map_one, div_one, killVar_axPowerSumS] at hins
    exact hins.1

private lemma step_extra_axPowerSumS_insert {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    [CharZero K] (k : ℕ) {S' : Finset (Fin m × Fin n)} (hS' : S' ⊆ extraEntries m n)
    {p₀ : Fin m × Fin n} (hp₀ : p₀ ∈ extraEntries m n)
    (hint' : IsIntegral (fieldKApS K S')
      (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K S' k))) :
    IsIntegral (fieldKApS K (insert p₀ S'))
      (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K (insert p₀ S') k)) ∧
      Module.finrank (fieldKApS K (insert p₀ S'))
        (IntermediateField.adjoin (fieldKApS K (insert p₀ S'))
          {algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K (insert p₀ S') k)}) ≤
      Module.finrank (fieldKApS K S')
        (IntermediateField.adjoin (fieldKApS K S')
          {algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K S' k)}) := by
  have hone_kill : killVar (K := K) (.inl p₀ : Var m n) (1 : PolyRing m n K) = 1 := map_one _
  have h1_ne : (1 : PolyRing m n K) ≠ 0 := one_ne_zero
  have h1_kill_ne : killVar (K := K) (.inl p₀ : Var m n) (1 : PolyRing m n K) ≠ 0 := by
    rw [hone_kill]; exact one_ne_zero
  have hint_div : IsIntegral (fieldKApS K S')
      (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K S' k) /
        algebraMap (PolyRing m n K) (FuncField m n K) 1) := by
    rw [map_one, div_one]
    exact hint'
  have hins := isIntegral_and_finrank_le_of_insert_extraEntry hnm K hS' hp₀
    h1_ne h1_kill_ne hint_div
  dsimp only at hins
  have hk1 : killVar (K := K) (.inl p₀ : Var m n) (axPowerSumS K S' k) =
      axPowerSumS K (insert p₀ S') k := killVar_axPowerSumS K S' p₀ k
  rw [hk1, hone_kill, map_one, div_one, div_one] at hins
  exact hins

private lemma finrank_adjoin_axPowerSumS_le {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    [CharZero K] (k : ℕ) :
    ∀ T : Finset (Fin m × Fin n), ∀ S' : Finset (Fin m × Fin n),
      S' ⊆ extraEntries m n → (∀ p ∈ T, p ∈ extraEntries m n) →
      IsIntegral (fieldKApS K S')
        (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K S' k)) →
      Module.finrank (fieldKApS K (S' ∪ T))
        (IntermediateField.adjoin (fieldKApS K (S' ∪ T))
          {algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K (S' ∪ T) k)}) ≤
      Module.finrank (fieldKApS K S')
        (IntermediateField.adjoin (fieldKApS K S')
          {algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K S' k)}) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro S' _ _ _
    rw [Finset.union_empty]
  | @insert p₀ T _ ih =>
    intro S' hS' hT hint'
    have hp₀ : p₀ ∈ extraEntries m n := hT p₀ (Finset.mem_insert_self _ _)
    have hT' : ∀ p ∈ T, p ∈ extraEntries m n :=
      fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)
    have hins := step_extra_axPowerSumS_insert hnm K k hS' hp₀ hint'
    have hS'_ins : insert p₀ S' ⊆ extraEntries m n := Finset.insert_subset hp₀ hS'
    have hfin := ih (insert p₀ S') hS'_ins hT' hins.1
    rw [Finset.insert_union, ← Finset.union_insert] at hfin
    exact hfin.trans hins.2

private lemma adjoin_axPowerSumS_extraEntriesAfterSucc_eq_top {m n : ℕ} (hn : 0 < n)
    (hmn : n + 1 ≤ m) (K : Type*) [Field K] [CharZero K] :
    IntermediateField.adjoin (fieldKApS K (extraEntriesAfterSucc m n))
      {algebraMap (PolyRing m n K) (FuncField m n K)
        (axPowerSumS K (extraEntriesAfterSucc m n) (n + 1))} = ⊤ := by
  let S₁ := extraEntriesAfterSucc m n
  let β₁ : FuncField m n K :=
    algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K S₁ (n + 1))
  let embFrac₁ : FuncField (n + 1) n K →ₐ[K] FuncField m n K :=
    IsFractionRing.liftAlgHom (K := FuncField (n + 1) n K)
      (g := (IsScalarTower.toAlgHom K (PolyRing m n K) (FuncField m n K)).comp
        (MvPolynomial.rename (embVarSucc hmn)))
      ((IsFractionRing.injective (PolyRing m n K) (FuncField m n K)).comp
        (MvPolynomial.rename_injective _ (embVarSucc_injective hmn)))
  have hemb₁_app : ∀ q : PolyRing (n + 1) n K,
      embFrac₁ (algebraMap (PolyRing (n + 1) n K) (FuncField (n + 1) n K) q) =
        algebraMap (PolyRing m n K) (FuncField m n K) (MvPolynomial.rename (embVarSucc hmn) q) :=
    IsFractionRing.lift_algebraMap
      (g := ((IsScalarTower.toAlgHom K (PolyRing m n K) (FuncField m n K)).comp
        (MvPolynomial.rename (embVarSucc hmn))).toRingHom)
      ((IsFractionRing.injective (PolyRing m n K) (FuncField m n K)).comp
        (MvPolynomial.rename_injective _ (embVarSucc_injective hmn)))
  let E₁ : IntermediateField K (FuncField m n K) :=
    (IntermediateField.adjoin (fieldKApS K S₁) {β₁}).restrictScalars K
  have hle_E₁ : (fieldKAp (n + 1) n K (n + 1)).map embFrac₁ ≤ E₁ := by
    rw [IntermediateField.map_le_iff_le_comap, fieldKAp_def, IntermediateField.adjoin_le_iff]
    rintro y (⟨⟨i, j⟩, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
    · change embFrac₁ _ ∈ E₁
      rw [hemb₁_app, rename_X]
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (fieldKApS K S₁) {β₁})
        ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inl (Fin.castLE hmn i, j), rfl⟩⟩
    · have hax_eq : MvPolynomial.rename (embVarSucc hmn) (axPowerSum (n + 1) n K k) =
          axPowerSumS K S₁ k := by
        rw [axPowerSum_def, axPowerSumS_def]
        simp only [map_sum, map_pow]
        refine Finset.sum_of_injOn (Fin.castLE hmn)
          (fun _ _ _ _ h ↦ Fin.castLE_injective hmn h)
          (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
        · intro i _ hi
          have hge : n + 1 ≤ i.1 := by
            by_contra hlt
            exact hi ⟨⟨i.1, not_le.mp hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
          have hex0 : axEntryS K S₁ i = 0 := by
            rw [axEntryS_def]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hm : (i, j) ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            simp [hm]
          rw [hex0, zero_pow (Nat.ne_of_gt hk1)]
        · intro i _
          congr 1
          rw [axEntry_def, axEntryS_def]
          simp only [map_sum, map_mul, rename_X, embVarSucc]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnot : (Fin.castLE hmn i, j) ∉ S₁ := by
            intro hm
            have hex := (Finset.mem_filter.mp hm).2
            exact absurd hex (not_le.mpr i.2)
          simp [hnot]
      change embFrac₁ _ ∈ E₁
      rw [hemb₁_app, hax_eq]
      by_cases hkn : k ≤ n
      · refine IntermediateField.algebraMap_mem (IntermediateField.adjoin (fieldKApS K S₁) {β₁})
          ⟨algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K S₁ k),
            IntermediateField.subset_adjoin _ _ ⟨.inr ⟨k - 1, by omega⟩, ?_⟩⟩
        dsimp only
        rw [pFamS_inr, show k - 1 + 1 = k by omega]
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton β₁)
  rw [fieldKAp_m_eq_top hn le_rfl K] at hle_E₁
  have hX_mem : ∀ v : Var m n,
      algebraMap (PolyRing m n K) (FuncField m n K) (X v) ∈ E₁ := by
    rintro (p | j)
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (fieldKApS K S₁) {β₁})
        ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inl p, rfl⟩⟩
    · have hj : algebraMap (PolyRing (n + 1) n K) (FuncField (n + 1) n K) (X (.inr j)) ∈
          (⊤ : IntermediateField K (FuncField (n + 1) n K)) := trivial
      have hmem := hle_E₁ ⟨_, hj, rfl⟩
      change embFrac₁ (algebraMap (PolyRing (n + 1) n K) (FuncField (n + 1) n K) (X (.inr j))) ∈
        E₁ at hmem
      rw [hemb₁_app, rename_X] at hmem
      exact hmem
  have hE₁_top : E₁ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := PolyRing m n K) z
    have hpoly : ∀ r : PolyRing m n K,
        algebraMap (PolyRing m n K) (FuncField m n K) r ∈ E₁ := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap (PolyRing m n K) (FuncField m n K) (C c) =
            algebraMap K (FuncField m n K) c := by
          change algebraMap (PolyRing m n K) (FuncField m n K)
            (algebraMap K (PolyRing m n K) c) = _
          rw [← IsScalarTower.algebraMap_apply]
        rw [hc]
        exact E₁.algebraMap_mem c
      | add u v hu hv => rw [map_add]; exact E₁.add_mem hu hv
      | mul_X u v hu => rw [map_mul]; exact E₁.mul_mem hu (hX_mem v)
    exact E₁.div_mem (hpoly p) (hpoly q)
  rw [eq_top_iff]
  intro z _
  have hz : z ∈ E₁ := by rw [hE₁_top]; trivial
  exact hz

private lemma adjoin_axPowerSumS_empty_eq {m n : ℕ} (K : Type*) [Field K] :
    IntermediateField.adjoin (fieldKAp m n K n)
      {algebraMap (PolyRing m n K) (FuncField m n K)
        (axPowerSumS K (∅ : Finset (Fin m × Fin n)) (n + 1))} =
      IntermediateField.extendScalars (fieldKAp_mono m n K (Nat.le_succ n)) := by
  let β₀ : FuncField m n K :=
    algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K ∅ (n + 1))
  have hsum : axPowerSumS K (∅ : Finset (Fin m × Fin n)) (n + 1) = axPowerSum m n K (n + 1) := by
    rw [axPowerSumS_def, axPowerSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [axEntryS_def, axEntry_def]
    simp
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    change _ ∈ IntermediateField.extendScalars (fieldKAp_mono m n K (Nat.le_succ n))
    rw [IntermediateField.mem_extendScalars]
    change β₀ ∈ fieldKAp m n K (n + 1)
    dsimp only [β₀]
    rw [hsum]
    exact mem_fieldKAp_axPowerSum m n K (by omega) le_rfl
  · intro z hz
    rw [IntermediateField.mem_extendScalars, fieldKAp_def] at hz
    have hle : fieldKAp m n K (n + 1) ≤
        (IntermediateField.adjoin (fieldKAp m n K n) {β₀}).restrictScalars K := by
      rw [fieldKAp_def, IntermediateField.adjoin_le_iff]
      rintro y (⟨p, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (fieldKAp m n K n) {β₀})
          ⟨_, mem_fieldKAp_X_inl m n K n p⟩
      · by_cases hkn : k ≤ n
        · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (fieldKAp m n K n) {β₀})
            ⟨_, mem_fieldKAp_axPowerSum m n K hk1 hkn⟩
        · have hkeq : k = n + 1 := by omega
          subst hkeq
          have hmem : β₀ ∈ IntermediateField.adjoin (fieldKAp m n K n) {β₀} :=
            IntermediateField.subset_adjoin _ _ (Set.mem_singleton β₀)
          change _ ∈ (IntermediateField.adjoin (fieldKAp m n K n) {β₀}).restrictScalars K at hmem
          dsimp only [β₀] at hmem
          rwa [hsum] at hmem
    exact hle hz

/-- Exact extension degree `[K(A, p₁(Ax), ..., p_{n+1}(Ax)) : K(A, p₁(Ax), ..., pₙ(Ax))] = n!`
for `0 < n` and `n + 1 ≤ m` in characteristic zero. -/
theorem finrank_fieldKAp_n_succ_eq_factorial {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    Module.finrank (fieldKAp m n K n)
      (IntermediateField.extendScalars (fieldKAp_mono m n K (Nat.le_succ n))) = n.factorial := by
  have hnm : n ≤ m := by omega
  have _ : FiniteDimensional (fieldKAp m n K n) (FuncField m n K) :=
    finiteDimensional_fieldKAp_n hnm K
  let S₁ := extraEntriesAfterSucc m n
  have hS₁_sub : S₁ ⊆ extraEntries m n := extraEntriesAfterSucc_subset
  let β₁ : FuncField m n K :=
    algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K S₁ (n + 1))
  let β₀ : FuncField m n K :=
    algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSumS K ∅ (n + 1))
  have hadj_empty := adjoin_axPowerSumS_empty_eq (m := m) (n := n) K
  have htop_S₁ := adjoin_axPowerSumS_extraEntriesAfterSucc_eq_top hn hmn K
  have hint_S₁ : IsIntegral (fieldKApS K S₁) β₁ :=
    isIntegral_axPowerSumS hnm K (n + 1) S₁ hS₁_sub
  have _ : FiniteDimensional (fieldKApS K S₁) (IntermediateField.adjoin (fieldKApS K S₁) {β₁}) :=
    IntermediateField.adjoin.finiteDimensional hint_S₁
  have htop_equiv : (⊤ : IntermediateField (fieldKApS K S₁) (FuncField m n K)) ≃ₗ[fieldKApS K S₁]
      FuncField m n K :=
    IntermediateField.topEquiv.toLinearEquiv
  have _ : FiniteDimensional (fieldKApS K S₁) (FuncField m n K) := by
    rw [htop_S₁] at *
    exact Module.Finite.equiv htop_equiv
  have hge_S₁ : n.factorial ≤
      Module.finrank (fieldKApS K S₁) (IntermediateField.adjoin (fieldKApS K S₁) {β₁}) := by
    obtain ⟨α, hint_α, hα_deg⟩ := exists_elem_finrank_ge_factorial_over_fieldKApS hnm K hS₁_sub
    have _ : FiniteDimensional (fieldKApS K S₁)
        (IntermediateField.adjoin (fieldKApS K S₁) {α}) :=
      IntermediateField.adjoin.finiteDimensional hint_α
    rw [htop_S₁, htop_equiv.finrank_eq]
    have hle : Module.finrank (fieldKApS K S₁)
        (IntermediateField.adjoin (fieldKApS K S₁) {α}).toSubalgebra.toSubmodule ≤
        Module.finrank (fieldKApS K S₁) (FuncField m n K) :=
      Submodule.finrank_le _
    exact hα_deg.trans hle
  have hint_0 : IsIntegral (fieldKApS K (∅ : Finset (Fin m × Fin n))) β₀ :=
    isIntegral_axPowerSumS hnm K (n + 1) ∅ (Finset.empty_subset _)
  have hdeg_step := finrank_adjoin_axPowerSumS_le hnm K (n + 1) S₁ ∅
    (Finset.empty_subset _) (fun p hp ↦ hS₁_sub hp) hint_0
  rw [Finset.empty_union, fieldKApS_empty] at hdeg_step
  have hge_0 : n.factorial ≤
      Module.finrank (fieldKAp m n K n)
        (IntermediateField.extendScalars (fieldKAp_mono m n K (Nat.le_succ n))) := by
    rw [← hadj_empty]
    exact hge_S₁.trans hdeg_step
  have hle_0 : Module.finrank (fieldKAp m n K n)
      (IntermediateField.extendScalars (fieldKAp_mono m n K (Nat.le_succ n))) ≤ n.factorial := by
    have hle_sub : Module.finrank (fieldKAp m n K n)
        (IntermediateField.extendScalars
          (fieldKAp_mono m n K (Nat.le_succ n))).toSubalgebra.toSubmodule ≤
        Module.finrank (fieldKAp m n K n) (FuncField m n K) :=
      Submodule.finrank_le _
    exact hle_sub.trans (finrank_fieldKAp_n_eq_factorial hnm K).le
  exact le_antisymm hle_0 hge_0

/-- Birationality of the power-sum map `f`: for `0 < n` and `n + 1 ≤ m` over a field `K` of
characteristic zero, `K(A, p₁(Ax), ..., p_{n+1}(Ax)) = K(A, x)`. -/
theorem fieldKAp_n_succ_eq_top {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m) (K : Type*)
    [Field K] [CharZero K] :
    fieldKAp m n K (n + 1) = ⊤ := by
  have hnm : n ≤ m := by omega
  let F := fieldKAp m n K n
  let E := IntermediateField.extendScalars (fieldKAp_mono m n K (Nat.le_succ n))
  let L := FuncField m n K
  have _ : FiniteDimensional F L := finiteDimensional_fieldKAp_n hnm K
  have _ : FiniteDimensional F E := FiniteDimensional.left F E L
  have htower := Module.finrank_mul_finrank F E L
  have hFE : Module.finrank F E = n.factorial :=
    finrank_fieldKAp_n_succ_eq_factorial hn hmn K
  have hFL : Module.finrank F L = n.factorial := finrank_fieldKAp_n_eq_factorial hnm K
  rw [hFE, hFL] at htower
  have hEL : Module.finrank E L = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) (htower.trans (mul_one _).symm)
  have hbot : (⊤ : Subalgebra E L) = ⊥ :=
    (Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr hEL).symm
  rw [eq_top_iff]
  intro z _
  have hz : z ∈ (⊥ : Subalgebra E L) := by rw [← hbot]; trivial
  obtain ⟨y, rfl⟩ := hz
  exact y.2

/-- Generator family `(A_{ij}, p₁(Ax), ..., p_{n+1}(Ax))` in `PolyRing m n K`. -/
@[expose] noncomputable def pFamSucc {m n : ℕ} (K : Type*) [CommRing K] :
    (Fin m × Fin n) ⊕ Fin (n + 1) → PolyRing m n K
  | .inl p => X (.inl p)
  | .inr k => axPowerSum m n K (k.1 + 1)

@[simp] lemma pFamSucc_inl {m n : ℕ} (K : Type*) [CommRing K] (p : Fin m × Fin n) :
    pFamSucc (m := m) (n := n) K (.inl p) = X (.inl p) := rfl

@[simp] lemma pFamSucc_inr {m n : ℕ} (K : Type*) [CommRing K] (k : Fin (n + 1)) :
    pFamSucc (m := m) (n := n) K (.inr k) = axPowerSum m n K (k.1 + 1) := rfl

/-- Polynomial rational-inverse representation for every coordinate `x_j`: there exists a nonzero
polynomial `d ∈ K[A, p₁(Ax), ..., p_{n+1}(Ax)]` (inside `PolyRing m n K`) such that
`d * X (.inr j) ∈ K[A, p₁(Ax), ..., p_{n+1}(Ax)]`. -/
theorem exists_denom_mul_X_mem_adjoin_n_succ {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] (j : Fin n) :
    ∃ d : PolyRing m n K, d ≠ 0 ∧
      d ∈ Algebra.adjoin K (Set.range (pFamSucc (m := m) (n := n) K)) ∧
      d * X (.inr j) ∈ Algebra.adjoin K (Set.range (pFamSucc (m := m) (n := n) K)) := by
  classical
  let R : Subalgebra K (PolyRing m n K) :=
    Algebra.adjoin K (Set.range (pFamSucc (m := m) (n := n) K))
  let ι : PolyRing m n K →ₐ[K] FuncField m n K :=
    IsScalarTower.toAlgHom K (PolyRing m n K) (FuncField m n K)
  have hmem : ι (X (.inr j)) ∈ fieldKAp m n K (n + 1) := by
    rw [fieldKAp_n_succ_eq_top hn hmn K]; trivial
  have hle_field : fieldKAp m n K (n + 1) ≤
      IntermediateField.adjoin K (ι '' Set.range (pFamSucc (m := m) (n := n) K)) := by
    rw [fieldKAp_def, IntermediateField.adjoin_le_iff]
    rintro y (⟨p, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ ⟨X (.inl p), ⟨.inl p, rfl⟩, rfl⟩
    · refine IntermediateField.subset_adjoin _ _
        ⟨axPowerSum m n K k, ⟨.inr ⟨k - 1, by omega⟩, ?_⟩, rfl⟩
      dsimp only [pFamSucc]
      rw [show k - 1 + 1 = k by omega]
  have hmem' : ι (X (.inr j)) ∈
      IntermediateField.adjoin K (ι '' Set.range (pFamSucc (m := m) (n := n) K)) := hle_field hmem
  rw [IntermediateField.mem_adjoin_iff_div] at hmem'
  have hpre : ∀ z ∈ Algebra.adjoin K (ι '' Set.range (pFamSucc (m := m) (n := n) K)),
      ∃ p ∈ R, ι p = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem u hu =>
      rcases hu with ⟨p, ⟨v, rfl⟩, rfl⟩
      exact ⟨pFamSucc K v, Algebra.subset_adjoin ⟨v, rfl⟩, rfl⟩
    | algebraMap c =>
      exact ⟨algebraMap K (PolyRing m n K) c, R.algebraMap_mem c,
        IsScalarTower.algebraMap_apply K (PolyRing m n K) (FuncField m n K) c⟩
    | add u v _ _ hu hv =>
      obtain ⟨pu, hpu, rfl⟩ := hu
      obtain ⟨pv, hpv, rfl⟩ := hv
      exact ⟨pu + pv, R.add_mem hpu hpv, map_add ι pu pv⟩
    | mul u v _ _ hu hv =>
      obtain ⟨pu, hpu, rfl⟩ := hu
      obtain ⟨pv, hpv, rfl⟩ := hv
      exact ⟨pu * pv, R.mul_mem hpu hpv, map_mul ι pu pv⟩
  obtain ⟨num, hnum, den, hden, hdiv⟩ := hmem'
  obtain ⟨pn, hpn, hpn_eq⟩ := hpre num hnum
  obtain ⟨pd, hpd, hpd_eq⟩ := hpre den hden
  rw [← hpn_eq, ← hpd_eq] at hdiv
  have hι_pd_ne : ι pd ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hdiv
    have hX_ne : ι (X (.inr j)) ≠ 0 := fun hx ↦
      X_ne_zero (.inr j) ((IsFractionRing.injective (PolyRing m n K) (FuncField m n K))
        (by rwa [map_zero]))
    exact hX_ne hdiv
  have hpd_ne : pd ≠ 0 := fun h0 ↦ hι_pd_ne (by rw [h0, map_zero])
  have hmul : pd * X (.inr j) = pn := by
    apply IsFractionRing.injective (PolyRing m n K) (FuncField m n K)
    have hmul' : algebraMap (PolyRing m n K) (FuncField m n K) (pd * X (.inr j)) =
        algebraMap (PolyRing m n K) (FuncField m n K) pn := by
      rw [map_mul]
      have hdiv' : algebraMap (PolyRing m n K) (FuncField m n K) (X (.inr j)) =
          algebraMap (PolyRing m n K) (FuncField m n K) pn /
            algebraMap (PolyRing m n K) (FuncField m n K) pd := hdiv
      rw [hdiv']
      exact mul_div_cancel₀ _ hι_pd_ne
    exact hmul'
  refine ⟨pd, hpd_ne, hpd, ?_⟩
  rw [hmul]
  exact hpn

end BirationalF

end Papers.arxiv_2405_16407
