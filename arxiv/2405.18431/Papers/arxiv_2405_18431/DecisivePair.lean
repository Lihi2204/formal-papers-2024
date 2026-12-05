module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Inamdar, "A Ramsey theorem for the
   reals", arXiv:2405.18431, https://arxiv.org/abs/2405.18431. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.ElementaryClub
public import PaperLib.SetTheory.IteratedProperForcing.CountableIdeal
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2405_18431.Saturation
public import Papers.arxiv_2405_18431.StartOfProof

/-!
# Decisive Saturation Pairs Over Fine Normal Ideals

This module develops the unsaturation and ideal-extension theory culminating in a decisive
saturation pair `(A, I)` and color pair `(i, j)` over fine normal ideals on countable subsets of
`H_ Ω`, formalized under standard Lean axioms.

## Main declarations

- `IsUnsaturated`, `isUnsaturated_def`, `isUnsaturated_iff`: `S`-unsaturation of a pair `(A, B)`
  over an ideal `I`, together with empty, singleton, insert, and `le₂`-antitonicity lemmas.
- `exists_isWeaklySaturated`: every `MemC2 Λ₁ A B I` triple admits a pair `(i, j) : Fin K × Fin K`
  for which `(A, B)` is weakly `(i, j)`-saturated over `I`.
- `exists_unsat_stabilizing_of_memC1`, `exists_unsat_stabilizing`: exhaustion argument producing a
  pair `(A, I)` in `MemC1 Λ₁`, a proper color-pair set `S ⊂ Finset.univ`, and `(i, j) ∉ S`
  forcing `(i, j)`-saturation from `S`-unsaturation below `(A, A, I)` while preserving
  `S`-unsaturation below every `MemC1` refinement `(B, J₀) ≤₁ (A, I)`.
- `exists_subset_isUnsaturated_of_le`, `exists_le₂_isUnsaturated_of_le`: diagonal-intersection
  lifting of `S`-unsaturation downward along an ideal inclusion `I ≤ J`, with dual-ideal
  saturation transfer `isSaturated_of_le_ideal`.
- `exists_decisive_pair`: construction of a decisive pair `(A, I)` and color pair `(i, j)` such
  that every `J`-positive subset `B ⊆ A` (for any fine normal ideal `J ≥ I`) contains
  `J`-positive subsets `S, T ⊆ B` that are `(i, j)`-saturated over `I`.

## Source correspondence

- `main.tex` (`arXiv:2405.18431`):
  - `\label{defnunsaturation}` (`main.tex:754-756`): `IsUnsaturated`.
  - `\label{weaksatij}` (`main.tex:759-776`): `exists_isWeaklySaturated`.
  - `\label{basicproperties}` (`main.tex:779-794`): `IsUnsaturated.mono_le₂`,
    `isUnsaturated_singleton_of_le₂`.
  - `\label{findinga}` (`main.tex:796-847`): `exists_unsat_stabilizing_of_memC1`,
    `exists_unsat_stabilizing`.
  - `\label{onestep}` and Remark (`main.tex:848-880`): `exists_subset_isUnsaturated_of_le`,
    `exists_le₂_isUnsaturated_of_le`, `isSaturated_of_le_ideal`.
  - `\label{firstmainlemma}` (`main.tex:882-891`): `exists_decisive_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18431

open Order Set
open scoped Cardinal ZFSet

universe u

/-! ### Unsaturation and downward monotonicity -/

section Unsaturation

variable {H X : Type*} {K : ℕ}

/-- A pair `(A, B)` is `S`-unsaturated over `I` for coloring `c` and selector `F` if `(A, B)` is
not weakly `(p.1, p.2)`-saturated over `I` for every `p ∈ S`. -/
def IsUnsaturated (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (S : Finset (Fin K × Fin K)) : Prop :=
  ∀ p ∈ S, ¬ IsWeaklySaturated I F c A B p.1 p.2

/-- Definitional unfolding of `IsUnsaturated`. -/
theorem isUnsaturated_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (S : Finset (Fin K × Fin K)) :
    IsUnsaturated I F c A B S =
      (∀ p ∈ S, ¬ IsWeaklySaturated I F c A B p.1 p.2) := by
  rfl

/-- Unfolding characterization of `IsUnsaturated`. -/
@[simp]
theorem isUnsaturated_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {S : Finset (Fin K × Fin K)} :
    IsUnsaturated I F c A B S ↔ ∀ p ∈ S, ¬ IsWeaklySaturated I F c A B p.1 p.2 := by
  exact Iff.rfl

/-- Every pair `(A, B)` is `∅`-unsaturated over `I`. -/
theorem isUnsaturated_empty (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) : IsUnsaturated I F c A B ∅ := by
  simp [isUnsaturated_iff]

/-- Singleton characterization of `IsUnsaturated`. -/
theorem isUnsaturated_singleton (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (i j : Fin K) :
    IsUnsaturated I F c A B {(i, j)} ↔ ¬ IsWeaklySaturated I F c A B i j := by
  simp [isUnsaturated_iff]

/-- Insert characterization of `IsUnsaturated`. -/
theorem isUnsaturated_insert (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (p : Fin K × Fin K) (S : Finset (Fin K × Fin K)) :
    IsUnsaturated I F c A B (insert p S) ↔
      ¬ IsWeaklySaturated I F c A B p.1 p.2 ∧ IsUnsaturated I F c A B S := by
  simp [isUnsaturated_iff]

/-- Membership in `S` yields failure of weak saturation from `IsUnsaturated`. -/
theorem IsUnsaturated.not_isWeaklySaturated {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {S : Finset (Fin K × Fin K)}
    (h : IsUnsaturated I F c A B S) {p : Fin K × Fin K} (hp : p ∈ S) :
    ¬ IsWeaklySaturated I F c A B p.1 p.2 :=
  h p hp

/-- Antitonicity of `IsUnsaturated` in the finite set of color pairs. -/
theorem IsUnsaturated.mono_finset {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {S₁ S₂ : Finset (Fin K × Fin K)}
    (hsub : S₁ ⊆ S₂) (h : IsUnsaturated I F c A B S₂) : IsUnsaturated I F c A B S₁ :=
  fun p hp ↦ h p (hsub hp)

/-- Downward monotonicity of `IsUnsaturated` in the two set arguments. -/
theorem IsUnsaturated.mono {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {C D A B : Set (Set.CountableSubset H)} {S : Finset (Fin K × Fin K)}
    (hCA : C ⊆ A) (hDB : D ⊆ B) (h : IsUnsaturated I F c A B S) :
    IsUnsaturated I F c C D S :=
  fun p hp hweak ↦ h p hp (hweak.mono hCA hDB)

/-- Covariance of `IsUnsaturated` under ideal extension `I ≤ J`. -/
theorem IsUnsaturated.mono_ideal {I J : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {A B : Set (Set.CountableSubset H)} {S : Finset (Fin K × Fin K)}
    (hIJ : I ≤ J) (h : IsUnsaturated I F c A B S) : IsUnsaturated J F c A B S :=
  fun p hp hweak ↦ h p hp (hweak.mono_ideal hIJ)

/-- Antitonicity of `IsUnsaturated` along the refinement ordering `le₂`. -/
theorem IsUnsaturated.mono_le₂ {I J : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {C D A B : Set (Set.CountableSubset H)} {S : Finset (Fin K × Fin K)}
    (hle : le₂ C D J A B I) (h : IsUnsaturated I F c A B S) :
    IsUnsaturated J F c C D S :=
  fun p hp hweak ↦ h p hp (hweak.of_le₂ hle)

/-- Singleton `le₂`-preservation of unsaturation. -/
theorem isUnsaturated_singleton_of_le₂ {I J : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {C D A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (hle : le₂ C D J A B I) (h : IsUnsaturated I F c A B {(i, j)}) :
    IsUnsaturated J F c C D {(i, j)} :=
  h.mono_le₂ hle

end Unsaturation

/-! ### Existence of a weakly saturated color pair -/

section WeakSaturationExistence

private lemma exists_existsIdeal_colorAt {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω)
    {K : ℕ} (hK : 0 < K) {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {Λ₁ A B : Set (Set.CountableSubset (H_ Ω).toSubstructure)}
    {I : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure))}
    (hI : Set.CountableSubset.IsFineIdeal I) (hBΛ₁ : B ⊆ Λ₁)
    (hA : A ∉ I) (hB : B ∉ I) {F : Set.CountableSubset (H_ Ω).toSubstructure → X}
    (h_F_notMem : ∀ M ∈ Λ₁, F M ∉ traceX e h_emb hX_H M) :
    ∃ i : Fin K, ExistsIdeal I A fun M ↦ ExistsIdeal I B fun N ↦ colorAt c (F M) (F N) i := by
  classical
  have hM_exists : ∀ M : Set.CountableSubset (H_ Ω).toSubstructure,
      ∃ i : Fin K, ExistsIdeal I B fun N ↦ colorAt c (F M) (F N) i := by
    intro M
    let x : X := F M
    have hfiber : {N ∈ B | F N = x} ∈ I :=
      fiber_eq_mem_ideal_of_isFineIdeal h_emb hX_H hI hBΛ₁ h_F_notMem x
    let C : Set (Set.CountableSubset (H_ Ω).toSubstructure) := {N ∈ B | F N ≠ x}
    have hC_notMem : C ∉ I := by
      intro hC
      have hsub : B ⊆ {N ∈ B | F N = x} ∪ C := by
        intro N hNB
        by_cases hFN : F N = x
        · exact Or.inl ⟨hNB, hFN⟩
        · exact Or.inr ⟨hNB, hFN⟩
      exact hB (I.lower hsub (I.sup_mem hfiber hC))
    have hC_sub : C ⊆ ⋃ i : Fin K, {N ∈ B | colorAt c x (F N) i} := by
      intro N ⟨hNB, hFN⟩
      obtain ⟨i, hi⟩ := exists_colorAt_of_ne c (Ne.symm hFN)
      exact Set.mem_iUnion.mpr ⟨i, hNB, hi⟩
    have hU_notMem : (⋃ i : Fin K, {N ∈ B | colorAt c x (F N) i}) ∉ I :=
      fun hU ↦ hC_notMem (I.lower hC_sub hU)
    obtain ⟨i, hi⟩ := hI.isCountablyComplete.exists_notMem_of_iUnion_notMem hU_notMem
    exact ⟨i, existsIdeal_iff.mpr hi⟩
  let col : Set.CountableSubset (H_ Ω).toSubstructure → Fin K := fun M ↦
    if h : ∃ i : Fin K, ExistsIdeal I B fun N ↦ colorAt c (F M) (F N) i
    then h.choose else ⟨0, hK⟩
  have hcol_spec : ∀ M, ExistsIdeal I B fun N ↦ colorAt c (F M) (F N) (col M) := by
    intro M
    have h := hM_exists M
    dsimp only [col]
    split_ifs
    exact h.choose_spec
  have hA_sub : A ⊆ ⋃ i : Fin K, {M ∈ A | col M = i} := fun M hMA ↦
    Set.mem_iUnion.mpr ⟨col M, hMA, rfl⟩
  have hU_notMem : (⋃ i : Fin K, {M ∈ A | col M = i}) ∉ I :=
    fun hU ↦ hA (I.lower hA_sub hU)
  obtain ⟨i, hi⟩ := hI.isCountablyComplete.exists_notMem_of_iUnion_notMem hU_notMem
  refine ⟨i, existsIdeal_iff.mpr fun hmem ↦ hi (I.lower (fun M ⟨hMA, hcol⟩ ↦ ?_) hmem)⟩
  exact ⟨hMA, hcol ▸ hcol_spec M⟩

/-- Every triple `(A, B, I)` in `MemC2 Λ₁` is weakly `(i, j)`-saturated over `I` for some pair
`(i, j) : Fin K × Fin K`. -/
theorem exists_isWeaklySaturated {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω)
    {K : ℕ} (hK : 0 < K) {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {Λ₁ A B : Set (Set.CountableSubset (H_ Ω).toSubstructure)}
    {I : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure))}
    (hAB : MemC2 Λ₁ A B I) {F : Set.CountableSubset (H_ Ω).toSubstructure → X}
    (h_F_notMem : ∀ M ∈ Λ₁, F M ∉ traceX e h_emb hX_H M) :
    ∃ i j : Fin K, IsWeaklySaturated I F c A B i j := by
  obtain ⟨hInorm, hAΛ₁, hBΛ₁, hA, hB⟩ := memC2_iff.mp hAB
  have hI : Set.CountableSubset.IsFineIdeal I := hInorm.isFineIdeal
  obtain ⟨i, hi⟩ := exists_existsIdeal_colorAt h_emb hX_H hK hI hBΛ₁ hA hB h_F_notMem
  obtain ⟨j, hj⟩ := exists_existsIdeal_colorAt h_emb hX_H hK hI hAΛ₁ hB hA h_F_notMem
  refine ⟨i, j, isWeaklySaturated_iff.mpr ⟨hi, ?_⟩⟩
  exact hj.mono fun _ _ hN ↦ hN.mono fun _ _ ↦ colorAt_symm

end WeakSaturationExistence

/-! ### Exhaustion argument for stabilizing unsaturation -/

section StabilizingUnsaturation

private noncomputable def sigma0 {H X : Type*} {K : ℕ}
    (I : Order.Ideal (Set (Set.CountableSubset H))) (F : Set.CountableSubset H → X)
    (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) (A B : Set (Set.CountableSubset H)) :
    Finset (Fin K × Fin K) := by
  classical
  exact Finset.univ.filter fun p ↦ ¬ IsWeaklySaturated I F c A B p.1 p.2

private lemma mem_sigma0_iff {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))} {F : Set.CountableSubset H → X}
    {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K} {A B : Set (Set.CountableSubset H)}
    {p : Fin K × Fin K} :
    p ∈ sigma0 I F c A B ↔ ¬ IsWeaklySaturated I F c A B p.1 p.2 := by
  classical
  simp [sigma0]

private lemma isUnsaturated_sigma0 {H X : Type*} {K : ℕ}
    (I : Order.Ideal (Set (Set.CountableSubset H))) (F : Set.CountableSubset H → X)
    (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) (A B : Set (Set.CountableSubset H)) :
    IsUnsaturated I F c A B (sigma0 I F c A B) :=
  fun _ hp ↦ mem_sigma0_iff.mp hp

private lemma sigma0_subset_of_le₂ {H X : Type*} {K : ℕ}
    {I J : Order.Ideal (Set (Set.CountableSubset H))} {F : Set.CountableSubset H → X}
    {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K} {C D A B : Set (Set.CountableSubset H)}
    (hle : le₂ C D J A B I) : sigma0 I F c A B ⊆ sigma0 J F c C D := by
  intro p hp
  rw [mem_sigma0_iff] at hp ⊢
  exact fun hweak ↦ hp (hweak.of_le₂ hle)

private def IsMaximalSigma0 {H X : Type*} {K : ℕ}
    (Λ₁ : Set (Set.CountableSubset H)) (F : Set.CountableSubset H → X)
    (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) (A B : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) : Prop :=
  MemC2 Λ₁ A B I ∧
    ∀ C D J, MemC2 Λ₁ C D J → le₂ C D J A B I → sigma0 J F c C D = sigma0 I F c A B

private lemma exists_maximal_sigma0_aux {H X : Type*} {K : ℕ}
    (Λ₁ : Set (Set.CountableSubset H)) (F : Set.CountableSubset H → X)
    (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) :
    ∀ n : ℕ, ∀ A B : Set (Set.CountableSubset H),
      ∀ I : Order.Ideal (Set (Set.CountableSubset H)),
        MemC2 Λ₁ A B I → (Finset.univ \ sigma0 I F c A B).card ≤ n →
          ∃ C D J, le₂ C D J A B I ∧ IsMaximalSigma0 Λ₁ F c C D J
  | 0, A, B, I, hAB, hcard => by
    refine ⟨A, B, I, le₂.refl A B I, hAB, fun C D J _ hle ↦ ?_⟩
    have hemp : Finset.univ \ sigma0 I F c A B = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have huniv : Finset.univ ⊆ sigma0 I F c A B := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact Finset.Subset.antisymm ((Finset.subset_univ _).trans huniv) (sigma0_subset_of_le₂ hle)
  | n + 1, A, B, I, hAB, hcard => by
    by_cases hmax :
        ∀ C D J, MemC2 Λ₁ C D J → le₂ C D J A B I → sigma0 J F c C D = sigma0 I F c A B
    · exact ⟨A, B, I, le₂.refl A B I, hAB, hmax⟩
    · push Not at hmax
      obtain ⟨C, D, J, hCD, hle, hne⟩ := hmax
      have hsub : sigma0 I F c A B ⊆ sigma0 J F c C D := sigma0_subset_of_le₂ hle
      have hssub : sigma0 I F c A B ⊂ sigma0 J F c C D :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
      obtain ⟨p, hpJ, hpI⟩ := Finset.exists_of_ssubset hssub
      have hdiff_sub : Finset.univ \ sigma0 J F c C D ⊆ Finset.univ \ sigma0 I F c A B :=
        Finset.sdiff_subset_sdiff Subset.rfl hsub
      have hdiff_ssub : Finset.univ \ sigma0 J F c C D ⊂ Finset.univ \ sigma0 I F c A B := by
        refine Finset.ssubset_iff_of_subset hdiff_sub |>.mpr ⟨p, ?_, ?_⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpI⟩
        · intro hmem
          exact (Finset.mem_sdiff.mp hmem).2 hpJ
      have hlt :
          (Finset.univ \ sigma0 J F c C D).card < (Finset.univ \ sigma0 I F c A B).card :=
        Finset.card_lt_card hdiff_ssub
      have hle_n : (Finset.univ \ sigma0 J F c C D).card ≤ n :=
        Nat.lt_succ_iff.mp (hlt.trans_le hcard)
      obtain ⟨E, G, L, hEL, hEmax⟩ := exists_maximal_sigma0_aux Λ₁ F c n C D J hCD hle_n
      exact ⟨E, G, L, hEL.trans hle, hEmax⟩

private lemma exists_maximal_sigma0 {H X : Type*} {K : ℕ}
    {Λ₁ A B : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (hAB : MemC2 Λ₁ A B I) :
    ∃ C D J, le₂ C D J A B I ∧ IsMaximalSigma0 Λ₁ F c C D J :=
  exists_maximal_sigma0_aux Λ₁ F c (Finset.univ \ sigma0 I F c A B).card A B I hAB le_rfl

private noncomputable def sigma1 {H X : Type*} {K : ℕ}
    (Λ₁ : Set (Set.CountableSubset H)) (F : Set.CountableSubset H → X)
    (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A B : Set (Set.CountableSubset H)) (I : Order.Ideal (Set (Set.CountableSubset H))) :
    Finset (Finset (Fin K × Fin K)) := by
  classical
  exact Finset.univ.filter fun S ↦
    ∃ C D J, le₂ C D J A B I ∧ IsMaximalSigma0 Λ₁ F c C D J ∧ sigma0 J F c C D = S

private lemma mem_sigma1_iff {H X : Type*} {K : ℕ}
    {Λ₁ A B : Set (Set.CountableSubset H)} {F : Set.CountableSubset H → X}
    {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {I : Order.Ideal (Set (Set.CountableSubset H))} {S : Finset (Fin K × Fin K)} :
    S ∈ sigma1 Λ₁ F c A B I ↔
      ∃ C D J, le₂ C D J A B I ∧ IsMaximalSigma0 Λ₁ F c C D J ∧ sigma0 J F c C D = S := by
  classical
  simp [sigma1]

private noncomputable def gamma {H X : Type*} {K : ℕ}
    (Λ₁ : Set (Set.CountableSubset H)) (F : Set.CountableSubset H → X)
    (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (A : Set (Set.CountableSubset H)) (I : Order.Ideal (Set (Set.CountableSubset H))) :
    Finset (Finset (Fin K × Fin K)) :=
  sigma1 Λ₁ F c A A I

private lemma mem_gamma_iff {H X : Type*} {K : ℕ}
    {Λ₁ A : Set (Set.CountableSubset H)} {F : Set.CountableSubset H → X}
    {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {I : Order.Ideal (Set (Set.CountableSubset H))} {S : Finset (Fin K × Fin K)} :
    S ∈ gamma Λ₁ F c A I ↔
      ∃ C D J, le₂ C D J A A I ∧ IsMaximalSigma0 Λ₁ F c C D J ∧ sigma0 J F c C D = S :=
  mem_sigma1_iff

private lemma gamma_subset_of_le₁ {H X : Type*} {K : ℕ}
    {Λ₁ B A : Set (Set.CountableSubset H)} {F : Set.CountableSubset H → X}
    {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {J I : Order.Ideal (Set (Set.CountableSubset H))} (hle : le₁ B J A I) :
    gamma Λ₁ F c B J ⊆ gamma Λ₁ F c A I := by
  intro S hS
  rw [mem_gamma_iff] at hS ⊢
  obtain ⟨C, D, L, hCD, hmax, rfl⟩ := hS
  have hBA : le₂ B B J A A I := le₂_iff.mpr ⟨hle.subset, hle.subset, hle.ideal_le⟩
  exact ⟨C, D, L, hCD.trans hBA, hmax, rfl⟩

private lemma exists_stabilizing_memC1_aux {H X : Type*} {K : ℕ}
    (Λ₁ : Set (Set.CountableSubset H)) (F : Set.CountableSubset H → X)
    (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) :
    ∀ n : ℕ, ∀ A₀ : Set (Set.CountableSubset H),
      ∀ I₀ : Order.Ideal (Set (Set.CountableSubset H)),
        MemC1 Λ₁ A₀ I₀ → (gamma Λ₁ F c A₀ I₀).card ≤ n →
          ∃ A I, le₁ A I A₀ I₀ ∧ MemC1 Λ₁ A I ∧
            ∀ B J, MemC1 Λ₁ B J → le₁ B J A I → gamma Λ₁ F c B J = gamma Λ₁ F c A I
  | 0, A₀, I₀, hA₀, hcard => by
    refine ⟨A₀, I₀, le₁.refl A₀ I₀, hA₀, fun B J _ hle ↦ ?_⟩
    have hemp : gamma Λ₁ F c A₀ I₀ = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hsub : gamma Λ₁ F c B J ⊆ ∅ := hemp ▸ gamma_subset_of_le₁ hle
    rw [hemp, Finset.subset_empty.mp hsub]
  | n + 1, A₀, I₀, hA₀, hcard => by
    by_cases hstab :
        ∀ B J, MemC1 Λ₁ B J → le₁ B J A₀ I₀ → gamma Λ₁ F c B J = gamma Λ₁ F c A₀ I₀
    · exact ⟨A₀, I₀, le₁.refl A₀ I₀, hA₀, hstab⟩
    · push Not at hstab
      obtain ⟨B, J, hB, hle, hne⟩ := hstab
      have hssub : gamma Λ₁ F c B J ⊂ gamma Λ₁ F c A₀ I₀ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨gamma_subset_of_le₁ hle, hne⟩
      have hlt : (gamma Λ₁ F c B J).card < (gamma Λ₁ F c A₀ I₀).card :=
        Finset.card_lt_card hssub
      have hle_n : (gamma Λ₁ F c B J).card ≤ n := Nat.lt_succ_iff.mp (hlt.trans_le hcard)
      obtain ⟨A, I, hAI, hAmem, hAstab⟩ :=
        exists_stabilizing_memC1_aux Λ₁ F c n B J hB hle_n
      exact ⟨A, I, hAI.trans hle, hAmem, hAstab⟩

private lemma exists_stabilizing_memC1 {H X : Type*} {K : ℕ}
    {Λ₁ A₀ : Set (Set.CountableSubset H)}
    {I₀ : Order.Ideal (Set (Set.CountableSubset H))}
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (hA₀ : MemC1 Λ₁ A₀ I₀) :
    ∃ A I, le₁ A I A₀ I₀ ∧ MemC1 Λ₁ A I ∧
      ∀ B J, MemC1 Λ₁ B J → le₁ B J A I → gamma Λ₁ F c B J = gamma Λ₁ F c A I :=
  exists_stabilizing_memC1_aux Λ₁ F c (gamma Λ₁ F c A₀ I₀).card A₀ I₀ hA₀ le_rfl

/-- Given `(A₀, I₀)` in `MemC1 Λ₁`, produces a refinement `(A, I) ≤₁ (A₀, I₀)` in `MemC1 Λ₁`, a
proper subset `S : Finset (Fin K × Fin K)` (`S ≠ Finset.univ`), and a color pair `(i, j) ∉ S`
such that `S`-unsaturation below `(A, A, I)` implies `(i, j)`-saturation, while every `MemC1`
refinement `(B, J₀) ≤₁ (A, I)` admits a further `MemC2` refinement `(C, D, J₁) ≤₂ (B, B, J₀)`
that is `S`-unsaturated over `J₁`. -/
theorem exists_unsat_stabilizing_of_memC1 {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω)
    {K : ℕ} (hK : 0 < K) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    {Λ₁ A₀ : Set (Set.CountableSubset (H_ Ω).toSubstructure)}
    {I₀ : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure))}
    (hA₀ : MemC1 Λ₁ A₀ I₀) (F : Set.CountableSubset (H_ Ω).toSubstructure → X)
    (h_F_notMem : ∀ M ∈ Λ₁, F M ∉ traceX e h_emb hX_H M) :
    ∃ A : Set (Set.CountableSubset (H_ Ω).toSubstructure),
      ∃ I : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure)),
        ∃ S : Finset (Fin K × Fin K), ∃ i j : Fin K,
          le₁ A I A₀ I₀ ∧ MemC1 Λ₁ A I ∧ S ≠ Finset.univ ∧ (i, j) ∉ S ∧
            (∀ C D J, MemC2 Λ₁ C D J → le₂ C D J A A I →
              IsUnsaturated J F c C D S → IsSaturated J F c C D i j) ∧
            (∀ B J₀, MemC1 Λ₁ B J₀ → le₁ B J₀ A I →
              ∃ C D J₁, MemC2 Λ₁ C D J₁ ∧ le₂ C D J₁ B B J₀ ∧
                IsUnsaturated J₁ F c C D S) := by
  obtain ⟨A, I, hle₀, hAI, hstab⟩ := exists_stabilizing_memC1 F c hA₀
  have hAAI : MemC2 Λ₁ A A I :=
    memC2_iff.mpr ⟨hAI.isFineNormalIdeal, hAI.subset, hAI.subset, hAI.notMem, hAI.notMem⟩
  obtain ⟨C₀, D₀, J₀, hle₀', hmax₀⟩ := exists_maximal_sigma0 F c hAAI
  have hne : (gamma Λ₁ F c A I).Nonempty :=
    ⟨sigma0 J₀ F c C₀ D₀, mem_gamma_iff.mpr ⟨C₀, D₀, J₀, hle₀', hmax₀, rfl⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image (gamma Λ₁ F c A I) Finset.card hne
  have hS_subset_max : ∀ G ∈ gamma Λ₁ F c A I, S ⊆ G → S = G := fun G hG hSG ↦
    Finset.eq_of_subset_of_card_le hSG (hS_max G hG)
  obtain ⟨C₁, D₁, J₁, _, hmax₁, hS_eq⟩ := mem_gamma_iff.mp hS_mem
  obtain ⟨i, j, hij_wsat⟩ := exists_isWeaklySaturated h_emb hX_H hK hmax₁.1 h_F_notMem
  have hij_notMem : (i, j) ∉ S := by
    intro hij
    rw [← hS_eq, mem_sigma0_iff] at hij
    exact hij hij_wsat
  have hS_ne_univ : S ≠ Finset.univ := fun huniv ↦ hij_notMem (huniv ▸ Finset.mem_univ (i, j))
  refine ⟨A, I, S, i, j, hle₀, hAI, hS_ne_univ, hij_notMem, ?_, ?_⟩
  · intro C D J hCD hle hS_unsat
    by_contra hnot_sat
    rw [isSaturated_iff] at hnot_sat
    push Not at hnot_sat
    obtain ⟨C', hC'C, D', hD'D, hC'J, hD'J, hnot_wsat⟩ := hnot_sat
    obtain ⟨hJ, hCΛ₁, hDΛ₁, _, _⟩ := memC2_iff.mp hCD
    have hCD' : MemC2 Λ₁ C' D' J :=
      memC2_iff.mpr ⟨hJ, hC'C.trans hCΛ₁, hD'D.trans hDΛ₁, hC'J, hD'J⟩
    have hle' : le₂ C' D' J C D J := le₂_iff.mpr ⟨hC'C, hD'D, le_rfl⟩
    have hS_unsat' : IsUnsaturated J F c C' D' S := hS_unsat.mono_le₂ hle'
    have h_ins_sub : insert (i, j) S ⊆ sigma0 J F c C' D' := by
      intro p hp
      rw [mem_sigma0_iff]
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact hnot_wsat
      · exact hS_unsat'.not_isWeaklySaturated hpS
    obtain ⟨C₂, D₂, J₂, hle₂, hmax₂⟩ := exists_maximal_sigma0 F c hCD'
    let G : Finset (Fin K × Fin K) := sigma0 J₂ F c C₂ D₂
    have hG_mem : G ∈ gamma Λ₁ F c A I :=
      mem_gamma_iff.mpr ⟨C₂, D₂, J₂, (hle₂.trans hle').trans hle, hmax₂, rfl⟩
    have h_ins_sub_G : insert (i, j) S ⊆ G := h_ins_sub.trans (sigma0_subset_of_le₂ hle₂)
    have hSG : S ⊆ G := (Finset.subset_insert (i, j) S).trans h_ins_sub_G
    have hS_eq_G : S = G := hS_subset_max G hG_mem hSG
    exact hij_notMem (hS_eq_G ▸ h_ins_sub_G (Finset.mem_insert_self (i, j) S))
  · intro B J₀ hB hle
    have hS_B : S ∈ gamma Λ₁ F c B J₀ := (hstab B J₀ hB hle).symm ▸ hS_mem
    obtain ⟨C, D, J₁, hCD, hmax, rfl⟩ := mem_gamma_iff.mp hS_B
    exact ⟨C, D, J₁, hmax.1, hCD, isUnsaturated_sigma0 J₁ F c C D⟩

/-- Stationary specialization of `exists_unsat_stabilizing_of_memC1` starting from
`(Λ₁, Set.CountableSubset.nonstationaryIdeal _)`. -/
theorem exists_unsat_stabilizing {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω)
    {K : ℕ} (hK : 0 < K) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    {Λ₁ : Set (Set.CountableSubset (H_ Ω).toSubstructure)}
    (hΛ₁ : Set.CountableSubset.IsStationary Λ₁)
    (F : Set.CountableSubset (H_ Ω).toSubstructure → X)
    (h_F_notMem : ∀ M ∈ Λ₁, F M ∉ traceX e h_emb hX_H M) :
    ∃ A : Set (Set.CountableSubset (H_ Ω).toSubstructure),
      ∃ I : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure)),
        ∃ S : Finset (Fin K × Fin K), ∃ i j : Fin K,
          MemC1 Λ₁ A I ∧ S ≠ Finset.univ ∧ (i, j) ∉ S ∧
            (∀ C D J, MemC2 Λ₁ C D J → le₂ C D J A A I →
              IsUnsaturated J F c C D S → IsSaturated J F c C D i j) ∧
            (∀ B J₀, MemC1 Λ₁ B J₀ → le₁ B J₀ A I →
              ∃ C D J₁, MemC2 Λ₁ C D J₁ ∧ le₂ C D J₁ B B J₀ ∧
                IsUnsaturated J₁ F c C D S) := by
  obtain ⟨A, I, S, i, j, _, hAI, hne, hij, hsat, hstep⟩ :=
    exists_unsat_stabilizing_of_memC1 h_emb hX_H hK c
      (memC1_nonstationaryIdeal hΛ₁) F h_F_notMem
  exact ⟨A, I, S, i, j, hAI, hne, hij, hsat, hstep⟩

end StabilizingUnsaturation

/-! ### Ideal-extension unsaturation lifting and decisive pair -/

section IdealExtensionAndDecisivePair

private lemma exists_subset_not_existsIdeal_of_not_existsIdeal {H : Type u} {X : Type*} {K : ℕ}
    {I J : Order.Ideal (Set (Set.CountableSubset H))}
    (hI : Set.CountableSubset.IsFineNormalIdeal I)
    (hJ : Set.CountableSubset.IsFineNormalIdeal J)
    {C D : Set (Set.CountableSubset H)} (hC : C ∉ J) (hD : D ∉ J)
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {g : X → H} (hg : Function.Injective g) {i : Fin K}
    (hnot : ¬ ExistsIdeal J C (fun M ↦ ExistsIdeal J D (fun N ↦ colorAt c (F M) (F N) i))) :
    ∃ S' T' : Set (Set.CountableSubset H), S' ⊆ C ∧ T' ⊆ D ∧ S' ∉ J ∧ T' ∉ J ∧
      ¬ ExistsIdeal I S' (fun M ↦ ExistsIdeal I T' (fun N ↦ colorAt c (F M) (F N) i)) := by
  classical
  have hC_forall :
      ForallIdeal J C (fun M ↦ ¬ ExistsIdeal J D (fun N ↦ colorAt c (F M) (F N) i)) :=
    not_existsIdeal_iff_forallIdeal_not.mp hnot
  let S' : Set (Set.CountableSubset H) :=
    {M ∈ C | ¬ ExistsIdeal J D (fun N ↦ colorAt c (F M) (F N) i)}
  have hS'_sub : S' ⊆ C := Set.sep_subset C _
  have hS'_notMem : S' ∉ J := hC_forall.nonempty_setOf hC
  let Tmap : H → Set (Set.CountableSubset H) := fun h ↦
    if hh : ∃ M ∈ S', g (F M) = h then {N ∈ D | ¬ colorAt c (F hh.choose) (F N) i} else D
  have hTmap_mem : ∀ h : H, Tmap h ∈ (J.restrict D).dualFilter := by
    intro h
    dsimp only [Tmap]
    split_ifs with hh
    · have hM : hh.choose ∈ S' := hh.choose_spec.1
      have hforall : ForallIdeal J D (fun N ↦ ¬ colorAt c (F hh.choose) (F N) i) :=
        not_existsIdeal_iff_forallIdeal_not.mp hM.2
      exact forallIdeal_def J D _ ▸ hforall
    · exact J.self_mem_dualFilter_restrict D
  have hdiag_mem : Set.CountableSubset.diagInter Tmap ∈ (J.restrict D).dualFilter :=
    (hJ.restrict hD).isNormalIdeal.diagInter_mem_dualFilter hTmap_mem
  let T' : Set (Set.CountableSubset H) := D ∩ Set.CountableSubset.diagInter Tmap
  have hT'_sub : T' ⊆ D := Set.inter_subset_left
  have hT'_notMem : T' ∉ J := by
    intro hT'
    have hdiff : D ∩ (Set.CountableSubset.diagInter Tmap)ᶜ ∈ J :=
      Order.Ideal.mem_restrict_iff.mp (Order.Ideal.mem_dualFilter_iff.mp hdiag_mem)
    have hD_sub : D ⊆ T' ∪ (D ∩ (Set.CountableSubset.diagInter Tmap)ᶜ) := by
      intro N hND
      by_cases hN : N ∈ Set.CountableSubset.diagInter Tmap
      · exact Or.inl ⟨hND, hN⟩
      · exact Or.inr ⟨hND, hN⟩
    exact hD (J.lower hD_sub (J.sup_mem hT' hdiff))
  refine ⟨S', T', hS'_sub, hT'_sub, hS'_notMem, hT'_notMem, ?_⟩
  rw [existsIdeal_iff]
  have hemp : {M ∈ S' | ExistsIdeal I T' (fun N ↦ colorAt c (F M) (F N) i)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun M ⟨hMS', hMex⟩ ↦ ?_
    rw [existsIdeal_iff] at hMex
    apply hMex
    have hh : ∃ M₀ ∈ S', g (F M₀) = g (F M) := ⟨M, hMS', rfl⟩
    have hF_eq : F hh.choose = F M := hg hh.choose_spec.2
    have hTmap_eq : Tmap (g (F M)) = {N ∈ D | ¬ colorAt c (F M) (F N) i} := by
      dsimp only [Tmap]
      split_ifs
      rw [hF_eq]
    have hdiag_I :
        Tmap (g (F M)) ∈ (I.restrict (Set.CountableSubset.diagInter Tmap)).dualFilter :=
      hI.isFineIdeal.mem_dualFilter_restrict_of_diagInter Tmap (g (F M))
    have hI_mem :
        Set.CountableSubset.diagInter Tmap ∩ (Tmap (g (F M)))ᶜ ∈ I :=
      Order.Ideal.mem_restrict_iff.mp (Order.Ideal.mem_dualFilter_iff.mp hdiag_I)
    have hsub_T' : {N ∈ T' | colorAt c (F M) (F N) i} ⊆
        Set.CountableSubset.diagInter Tmap ∩ (Tmap (g (F M)))ᶜ := by
      intro N ⟨hNT', hcol⟩
      refine ⟨hNT'.2, ?_⟩
      rw [hTmap_eq]
      exact fun ⟨_, hnc⟩ ↦ hnc hcol
    exact I.lower hsub_T' hI_mem
  rw [hemp]
  exact not_not.mpr I.bot_mem

private lemma exists_subset_not_isWeaklySaturated_of_le {H : Type u} {X : Type*} {K : ℕ}
    {I J : Order.Ideal (Set (Set.CountableSubset H))}
    (hI : Set.CountableSubset.IsFineNormalIdeal I)
    (hJ : Set.CountableSubset.IsFineNormalIdeal J)
    {C D : Set (Set.CountableSubset H)} (hC : C ∉ J) (hD : D ∉ J)
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {g : X → H} (hg : Function.Injective g) {i j : Fin K}
    (hnot : ¬ IsWeaklySaturated J F c C D i j) :
    ∃ S' T' : Set (Set.CountableSubset H), S' ⊆ C ∧ T' ⊆ D ∧ S' ∉ J ∧ T' ∉ J ∧
      ¬ IsWeaklySaturated I F c S' T' i j := by
  by_cases h1 : ExistsIdeal J C (fun M ↦ ExistsIdeal J D (fun N ↦ colorAt c (F M) (F N) i))
  · have h2 : ¬ ExistsIdeal J D (fun N ↦ ExistsIdeal J C (fun M ↦ colorAt c (F M) (F N) j)) :=
      fun h ↦ hnot (isWeaklySaturated_iff.mpr ⟨h1, h⟩)
    have h2' : ¬ ExistsIdeal J D (fun N ↦ ExistsIdeal J C (fun M ↦ colorAt c (F N) (F M) j)) :=
      fun h ↦ h2 (h.mono fun _ _ hN ↦ hN.mono fun _ _ ↦ colorAt_symm)
    obtain ⟨T', S', hT', hS', hT'J, hS'J, hnot'⟩ :=
      exists_subset_not_existsIdeal_of_not_existsIdeal hI hJ hD hC hg h2'
    refine ⟨S', T', hS', hT', hS'J, hT'J, fun hwsat ↦ hnot' ?_⟩
    exact (isWeaklySaturated_iff.mp hwsat).2.mono fun _ _ hN ↦ hN.mono fun _ _ ↦ colorAt_symm
  · obtain ⟨S', T', hS', hT', hS'J, hT'J, hnot'⟩ :=
      exists_subset_not_existsIdeal_of_not_existsIdeal hI hJ hC hD hg h1
    exact ⟨S', T', hS', hT', hS'J, hT'J, fun hwsat ↦ hnot' (isWeaklySaturated_iff.mp hwsat).1⟩

/-- Given fine normal ideals `I` and `J`, `J`-positive sets `C, D` that are `S`-unsaturated over
`J`, and an injection `g : X → H`, there exist `J`-positive subsets `S' ⊆ C` and `T' ⊆ D` such
that `(S', T')` is `S`-unsaturated over `I`. -/
theorem exists_subset_isUnsaturated_of_le {H : Type u} {X : Type*} {K : ℕ}
    {I J : Order.Ideal (Set (Set.CountableSubset H))}
    (hI : Set.CountableSubset.IsFineNormalIdeal I)
    (hJ : Set.CountableSubset.IsFineNormalIdeal J)
    {C D : Set (Set.CountableSubset H)} (hC : C ∉ J) (hD : D ∉ J)
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {g : X → H} (hg : Function.Injective g)
    {S : Finset (Fin K × Fin K)} (hS : IsUnsaturated J F c C D S) :
    ∃ S' T' : Set (Set.CountableSubset H), S' ⊆ C ∧ T' ⊆ D ∧ S' ∉ J ∧ T' ∉ J ∧
      IsUnsaturated I F c S' T' S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨C, D, Subset.rfl, Subset.rfl, hC, hD, isUnsaturated_empty I F c C D⟩
  | @insert p S₀ hp ih =>
    rw [isUnsaturated_insert] at hS
    obtain ⟨S₁, T₁, hS₁C, hT₁D, hS₁J, hT₁J, hS₀_I⟩ := ih hS.2
    have hnot_p : ¬ IsWeaklySaturated J F c S₁ T₁ p.1 p.2 :=
      fun hweak ↦ hS.1 (hweak.mono hS₁C hT₁D)
    obtain ⟨S', T', hS'S₁, hT'T₁, hS'J, hT'J, hnot_p_I⟩ :=
      exists_subset_not_isWeaklySaturated_of_le hI hJ hS₁J hT₁J hg hnot_p
    refine ⟨S', T', hS'S₁.trans hS₁C, hT'T₁.trans hT₁D, hS'J, hT'J, ?_⟩
    rw [isUnsaturated_insert]
    exact ⟨hnot_p_I, hS₀_I.mono hS'S₁ hT'T₁⟩

/-- Extension-ideal lifting of unsaturation: for fine normal ideals `I ≤ J`, any `MemC2 Λ₁ C D J`
pair that is `S`-unsaturated over `J` refines to `(S', T', J) ≤₂ (C, D, J)` in `MemC2 Λ₁` such
that `(S', T', I)` belongs to `MemC2 Λ₁` and `(S', T')` is `S`-unsaturated over `I`. -/
theorem exists_le₂_isUnsaturated_of_le {H : Type u} {X : Type*} {K : ℕ}
    {I J : Order.Ideal (Set (Set.CountableSubset H))}
    (hIJ : I ≤ J) (hI : Set.CountableSubset.IsFineNormalIdeal I)
    {Λ₁ C D : Set (Set.CountableSubset H)} (hCD : MemC2 Λ₁ C D J)
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {g : X → H} (hg : Function.Injective g)
    {S : Finset (Fin K × Fin K)} (hS : IsUnsaturated J F c C D S) :
    ∃ S' T' : Set (Set.CountableSubset H),
      MemC2 Λ₁ S' T' J ∧ MemC2 Λ₁ S' T' I ∧ le₂ S' T' J C D J ∧
        IsUnsaturated I F c S' T' S := by
  obtain ⟨hJ, hCΛ₁, hDΛ₁, hCJ, hDJ⟩ := memC2_iff.mp hCD
  obtain ⟨S', T', hS'C, hT'D, hS'J, hT'J, hS_I⟩ :=
    exists_subset_isUnsaturated_of_le hI hJ hCJ hDJ hg hS
  have hS'I : S' ∉ I := fun hmem ↦ hS'J (hIJ hmem)
  have hT'I : T' ∉ I := fun hmem ↦ hT'J (hIJ hmem)
  exact ⟨S', T',
    memC2_iff.mpr ⟨hJ, hS'C.trans hCΛ₁, hT'D.trans hDΛ₁, hS'J, hT'J⟩,
    memC2_iff.mpr ⟨hI, hS'C.trans hCΛ₁, hT'D.trans hDΛ₁, hS'I, hT'I⟩,
    le₂_iff.mpr ⟨hS'C, hT'D, le_rfl⟩, hS_I⟩

/-- Full `(i, j)`-saturation transfers upward along an inclusion `I ≤ J` of fine normal ideals
whenever `X` injects into `H`. -/
theorem isSaturated_of_le_ideal {H : Type u} {X : Type*} {K : ℕ}
    {I J : Order.Ideal (Set (Set.CountableSubset H))}
    (hIJ : I ≤ J) (hI : Set.CountableSubset.IsFineNormalIdeal I)
    (hJ : Set.CountableSubset.IsFineNormalIdeal J)
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {g : X → H} (hg : Function.Injective g)
    {A B : Set (Set.CountableSubset H)} {i j : Fin K}
    (h : IsSaturated I F c A B i j) : IsSaturated J F c A B i j := by
  rw [isSaturated_iff] at h ⊢
  intro C hCA D hDB hCJ hDJ
  by_contra hnot
  obtain ⟨S', T', hS'C, hT'D, hS'J, hT'J, hnot_I⟩ :=
    exists_subset_not_isWeaklySaturated_of_le hI hJ hCJ hDJ hg hnot
  have hS'I : S' ∉ I := fun hmem ↦ hS'J (hIJ hmem)
  have hT'I : T' ∉ I := fun hmem ↦ hT'J (hIJ hmem)
  exact hnot_I (h S' (hS'C.trans hCA) T' (hT'D.trans hDB) hS'I hT'I)

/-- Existence of a decisive pair `(A, I)` in `MemC1 Λ₁` and color pair `(i, j)` such that for
every fine normal ideal `J ≥ I` and every `J`-positive subset `B ⊆ A`, there exist `J`-positive
subsets `S, T ⊆ B` that are `(i, j)`-saturated over `I`. -/
theorem exists_decisive_pair {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω)
    {K : ℕ} (hK : 0 < K) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    {Λ₁ : Set (Set.CountableSubset (H_ Ω).toSubstructure)}
    (hΛ₁ : Set.CountableSubset.IsStationary Λ₁)
    (F : Set.CountableSubset (H_ Ω).toSubstructure → X)
    (h_F_notMem : ∀ M ∈ Λ₁, F M ∉ traceX e h_emb hX_H M) :
    ∃ A : Set (Set.CountableSubset (H_ Ω).toSubstructure),
      ∃ I : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure)),
        ∃ i j : Fin K,
          MemC1 Λ₁ A I ∧
            ∀ J : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure)),
              Set.CountableSubset.IsFineNormalIdeal J → I ≤ J →
                ∀ B ⊆ A, B ∉ J →
                  ∃ S T : Set (Set.CountableSubset (H_ Ω).toSubstructure),
                    S ⊆ B ∧ T ⊆ B ∧ S ∉ J ∧ T ∉ J ∧ IsSaturated I F c S T i j := by
  obtain ⟨A, I, S₀, i, j, hAI, _, _, hsat, hstep⟩ :=
    exists_unsat_stabilizing h_emb hX_H hK c hΛ₁ F h_F_notMem
  refine ⟨A, I, i, j, hAI, fun J hJ hIJ B hBA hBJ ↦ ?_⟩
  have hBJ_mem : MemC1 Λ₁ B J := memC1_iff.mpr ⟨hJ, hBA.trans hAI.subset, hBJ⟩
  have hle_B : le₁ B J A I := le₁_iff.mpr ⟨hBA, hIJ⟩
  obtain ⟨C, D, J₁, hCD, hle_CD, hunsat_J₁⟩ := hstep B J hBJ_mem hle_B
  obtain ⟨_, _, hJ_J₁⟩ := le₂_iff.mp hle_CD
  obtain ⟨S, T, hSTJ, hSTI, hle_ST, hunsat_I⟩ :=
    exists_le₂_isUnsaturated_of_le (hIJ.trans hJ_J₁) hAI.isFineNormalIdeal hCD
      (embToH_injective e h_emb hX_H) hunsat_J₁
  obtain ⟨hSC, hTD, _⟩ := le₂_iff.mp hle_ST
  obtain ⟨hCB, hDB, _⟩ := le₂_iff.mp hle_CD
  obtain ⟨_, _, _, hSJ₁, hTJ₁⟩ := memC2_iff.mp hSTJ
  have hSB : S ⊆ B := hSC.trans hCB
  have hTB : T ⊆ B := hTD.trans hDB
  have hSJ : S ∉ J := fun hmem ↦ hSJ₁ (hJ_J₁ hmem)
  have hTJ : T ∉ J := fun hmem ↦ hTJ₁ (hJ_J₁ hmem)
  have hle_AA : le₂ S T I A A I := le₂_iff.mpr ⟨hSB.trans hBA, hTB.trans hBA, le_rfl⟩
  exact ⟨S, T, hSB, hTB, hSJ, hTJ, hsat S T I hSTI hle_AA hunsat_I⟩

end IdealExtensionAndDecisivePair

end Papers.arxiv_2405_18431
