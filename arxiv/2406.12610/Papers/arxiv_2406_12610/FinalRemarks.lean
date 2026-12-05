module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Cerbai, Anders Claesson, Bruce E.
   Sagan, "Modified difference ascent sequences and Fishburn structures", arXiv:2406.12610,
   https://arxiv.org/abs/2406.12610, DOI: https://doi.org/10.1016/j.disc.2025.114719. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12610.ModifiedInversion
import Mathlib.Tactic.FinCases

/-!
# Final Remarks: Small Counts, Pattern Conjectures, and Parameterized Injections

This module formalizes Section 9 of Giulio Cerbai, Anders Claesson, and Bruce E. Sagan,
*Modified difference ascent sequences and Fishburn structures*, `arXiv:2406.12610`
(`mda.tex`, lines 3258–3313), under standard Lean axioms.

## Main declarations

- `card_modInversionSeq_zero`, `card_modInversionSeq_one`, `card_modInversionSeq_three`,
  `card_modInversionSeq_four`: exact initial counts `|\hat{\mathcal{I}}_n| = 1, 1, 3, 10, 43`
  for `n = 0, 1, 3, 4` (`n = 2` is `card_modInversionSeq_two` in `ModifiedInversion`).
- `SeqAvoidsPattern`, `pat121`, `perm45123`, `Asc0MaxHatConjecture`,
  `asc0MaxHatConjecture_le_three`: formalization of the four conjectured `maxHat` pattern-restricted
  bijections (`\label{section_final}`, `mda.tex:3278–3286`) and verification for `n ≤ 3`.
- `paramHatMap`, `paramHatMap_injective`, `dminHatMap`, `dminHatMap_injective`: generalized
  parameterized injection `(α, d_α) ↦ \mathrm{hat}_{d_α}(α)` and specialization `d_α = dmin(α)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12610

open Combinatorics Function

/-! ### Section 9: Small counts, pattern conjectures, and parameterized injections -/

/-- For `n = 0`, `|\hat{\mathcal{I}}_0| = 1`. -/
theorem card_modInversionSeq_zero : Fintype.card (ModInversionSeq 0) = 1 :=
  Fintype.card_eq_one_iff.mpr
    ⟨⟨dHat 0 ⟨Fin.elim0, isDAscentSeq_zero_len 0 _⟩, isModInversionSeq_dHat 0 _⟩,
      fun _ ↦ ModInversionSeq.ext (CayleyPerm.ext_apply fun i ↦ i.elim0)⟩

/-- For `n = 1`, `|\hat{\mathcal{I}}_1| = 1`. -/
theorem card_modInversionSeq_one : Fintype.card (ModInversionSeq 1) = 1 := by
  let α₁ : DAscentSeq 0 1 := ⟨fun _ ↦ 0, by rw [isDAscentSeq_def]; intro i; fin_cases i; simp⟩
  refine Fintype.card_eq_one_iff.mpr ⟨⟨dHat 0 α₁, isModInversionSeq_dHat 0 α₁⟩,
    fun γ ↦ ModInversionSeq.ext (CayleyPerm.ext_apply fun i ↦ Fin.ext (by
      fin_cases i; have h1 := γ.1.val_apply_lt_maxVal 0
      have h2 := (dHat 0 α₁).val_apply_lt_maxVal 0; rw [CayleyPerm.maxVal_one] at h1 h2; omega))⟩

private def dHatEval : ∀ {n : ℕ}, ℕ → (Fin n → ℕ) → (Fin n → ℕ)
  | 0, _, α => α | 1, _, α => α
  | m + 2, d, α =>
    let prev := dHatEval d (fun i : Fin (m + 1) ↦ α i.castSucc)
    let a := α (Fin.last (m + 1))
    if α (Fin.last m).castSucc < a + d then
      Fin.snoc (fun i ↦ prev i + if a ≤ prev i then 1 else 0) a
    else Fin.snoc prev a

private theorem dHatEval_eq_dHatSeq : ∀ {n : ℕ} (d : ℕ) (α : Fin n → ℕ),
    dHatEval d α = dHatSeq d α
  | 0, _, _ => Subsingleton.elim _ _
  | 1, _, α => by
    conv_rhs => rw [← snocSeq_initSeq_last α]
    rw [dHatSeq_snocSeq_zero, snocSeq_initSeq_last]; rfl
  | m + 2, d, α => by
    have ih := dHatEval_eq_dHatSeq d (initSeq α)
    conv_rhs => rw [← snocSeq_initSeq_last α]
    rw [dHatSeq_snocSeq_succ]
    have hinit : (fun i : Fin (m + 1) ↦ α i.castSucc) = initSeq α :=
      funext fun i ↦ (initSeq_apply α i).symm
    rw [dHatEval, hinit, ih, (initSeq_apply α (Fin.last m)).symm]
    split_ifs <;> funext k <;> refine Fin.lastCases (by simp [snocSeq_last])
      (fun i ↦ by simp [snocSeq_castSucc, liftGe_apply]) k

private def isDAscentEval : ∀ {n : ℕ}, ℕ → (Fin n → ℕ) → Bool
  | 0, _, _ => true | 1, _, α => decide (α 0 = 0)
  | m + 2, d, α =>
    let β := fun i : Fin (m + 1) ↦ α i.castSucc
    let asc := 1 + ((List.finRange m).filter fun j : Fin m ↦
      decide (β j.castSucc < β j.succ + d)).length
    isDAscentEval d β && decide (α (Fin.last (m + 1)) ≤ asc)

private theorem isDAscentEval_eq_isDAscentSeq : ∀ {n : ℕ} (d : ℕ) (α : Fin n → ℕ),
    isDAscentEval d α = true ↔ IsDAscentSeq d α
  | 0, _, _ => by simp [isDAscentEval]
  | 1, _, α => by
    simp only [isDAscentEval, decide_eq_true_eq, isDAscentSeq_def]
    exact ⟨fun h i ↦ by fin_cases i; simp [h],
      fun h ↦ Nat.eq_zero_of_le_zero (by simpa using h 0)⟩
  | m + 2, d, α => by
    have ih := isDAscentEval_eq_isDAscentSeq d (initSeq α)
    conv_rhs => rw [← snocSeq_initSeq_last α, isDAscentSeq_snocSeq_iff]
    have hinit : (fun i : Fin (m + 1) ↦ α i.castSucc) = initSeq α :=
      funext fun i ↦ (initSeq_apply α i).symm
    have hasc : dAscCount d (initSeq α) = 1 + ((List.finRange m).filter fun j : Fin m ↦
        decide (initSeq α j.castSucc < initSeq α j.succ + d)).length := by
      let S := Finset.univ.filter fun j : Fin m ↦ initSeq α j.castSucc < initSeq α j.succ + d
      have hmap : (dAscSet d (initSeq α)).erase 0 = S.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
        ext k; refine Fin.cases (by simp) (fun j ↦ ?_) k
        simp [Finset.mem_erase, mem_dAscSet_iff, isDAscentAt_succ, Fin.succ_ne_zero, S]
      rw [dAscCount_def,
        ← Finset.card_erase_add_one (mem_dAscSet_iff.mpr (isDAscentAt_zero d _)),
        hmap, Finset.card_map, Nat.add_comm,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      congr 2; ext j; simp [S]
    rw [isDAscentEval, Bool.and_eq_true, decide_eq_true_eq, hinit, ih, ← hasc]

private theorem nat_card_hatSet_eq_dedup_length {m : ℕ}
    (α : Combinatorics.InversionSequence (m + 1)) :
    Nat.card {γ : Combinatorics.CayleyPerm (m + 1) // γ ∈ hatSet α} =
      (((List.range (m + 1)).filter (fun d ↦ isDAscentEval d (invToNatSeq α))).map
        (fun d ↦ List.ofFn (dHatEval d (invToNatSeq α)))).dedup.length := by
  let L := ((List.range (m + 1)).filter (fun d ↦ isDAscentEval d (invToNatSeq α))).map
    (fun d ↦ List.ofFn (dHatEval d (invToNatSeq α)))
  have hmem : ∀ γ : Combinatorics.CayleyPerm (m + 1),
      γ ∈ hatSet α → List.ofFn (endToNatSeq γ) ∈ L := by
    intro γ hγ; rcases mem_hatSet_iff.mp hγ with ⟨d, hd, rfl⟩
    let d' := min d m; have hd'_min : dmin α ≤ d' := le_min hd (dmin_le_sub_one α)
    have heq_hat : dHat d' (invToDAscentSeq α hd'_min) = dHat d (invToDAscentSeq α hd) := by
      by_cases hdm : d ≤ m
      · have hd' : d' = d := min_eq_left hdm
        exact CayleyPerm.ext_apply fun i ↦ Fin.ext (by simp [val_dHat_apply, hd'])
      · rw [dHat_inv_eq_maxHat α (by omega) hd, dHat_inv_eq_maxHat α (by omega) hd'_min]
    simp only [L, List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨d', ⟨Nat.lt_succ_of_le (min_le_right d m), (isDAscentEval_eq_isDAscentSeq d' _).mpr
      (isDAscentSeq_inv_iff_dmin_le.mpr hd'_min)⟩, List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_⟩
    simp only [List.getElem_ofFn, dHatEval_eq_dHatSeq]
    have hval : (dHat d' (invToDAscentSeq α hd'_min) ⟨i, by simpa using hi₂⟩ : ℕ) =
        (dHat d (invToDAscentSeq α hd) ⟨i, by simpa using hi₂⟩ : ℕ) := by rw [heq_hat]
    rw [val_dHat_apply, toNatSeq_invToDAscentSeq] at hval; rw [hval, endToNatSeq_apply]
  let f : {γ : Combinatorics.CayleyPerm (m + 1) // γ ∈ hatSet α} → {l : List ℕ // l ∈ L.dedup} :=
    fun γ ↦ ⟨List.ofFn (endToNatSeq γ.1), List.mem_dedup.mpr (hmem γ.1 γ.2)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun γ₁ γ₂ h ↦ Subtype.ext (CayleyPerm.ext_apply fun i ↦ Fin.ext ?_), fun l ↦ ?_⟩
    · have hget := congrArg (fun x : {l // l ∈ L.dedup} ↦ x.1[i.val]?) h
      have h1 : i.val < (List.ofFn (endToNatSeq γ₁.1)).length := by simpa using i.isLt
      have h2 : i.val < (List.ofFn (endToNatSeq γ₂.1)).length := by simpa using i.isLt
      dsimp only [f] at hget
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, List.getElem_ofFn,
        List.getElem_ofFn, Option.some.injEq] at hget
      simpa only [endToNatSeq_apply] using hget
    · obtain ⟨d, hd, hof⟩ := List.mem_map.mp (List.mem_dedup.mp l.2)
      have hd' := isDAscentSeq_inv_iff_dmin_le.mp
        ((isDAscentEval_eq_isDAscentSeq d _).mp (List.mem_filter.mp hd).2)
      refine ⟨⟨dHat d (invToDAscentSeq α hd'), mem_hatSet_iff.mpr ⟨d, hd', rfl⟩⟩,
        Subtype.ext ?_⟩
      dsimp only [f]; rw [← hof]; congr 1; funext i
      rw [endToNatSeq_dHat, toNatSeq_invToDAscentSeq, dHatEval_eq_dHatSeq]
  let g : {l : List ℕ // l ∈ L.dedup} ≃ {l : List ℕ // l ∈ L.dedup.toFinset} :=
    Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm
  rw [Nat.card_congr ((Equiv.ofBijective f hbij).trans g), Nat.card_eq_fintype_card,
    Fintype.card_coe, List.toFinset_card_of_nodup (List.nodup_dedup L)]

private theorem card_modInversionSeq_eval {k : ℕ} {T : Type*} [Fintype T]
    (e : Combinatorics.InversionSequence (k + 1) ≃ T) (toSeq : T → Fin (k + 1) → ℕ)
    (hseq : ∀ p, invToNatSeq (e.symm p) = toSeq p) :
    Fintype.card (ModInversionSeq (k + 1)) = ∑ p : T, (((List.range (k + 1)).filter
      (fun d ↦ isDAscentEval d (toSeq p))).map
        (fun d ↦ List.ofFn (dHatEval d (toSeq p)))).dedup.length := by
  rw [card_modInversionSeq_eq_sum]; simp_rw [nat_card_hatSet_eq_dedup_length]
  exact Fintype.sum_equiv e _ _ (fun α ↦ by rw [← hseq (e α), e.symm_apply_apply])

private def tupleToSeq3 (p : Fin 1 × Fin 2 × Fin 3) : Fin 3 → ℕ
  | ⟨0, _⟩ => p.1.val | ⟨1, _⟩ => p.2.1.val | ⟨2, _⟩ => p.2.2.val
private def tupleToSeq4 (p : Fin 1 × Fin 2 × Fin 3 × Fin 4) : Fin 4 → ℕ
  | ⟨0, _⟩ => p.1.val | ⟨1, _⟩ => p.2.1.val | ⟨2, _⟩ => p.2.2.1.val | ⟨3, _⟩ => p.2.2.2.val

/-- For `n = 3`, `|\hat{\mathcal{I}}_3| = 10`. -/
theorem card_modInversionSeq_three : Fintype.card (ModInversionSeq 3) = 10 := by
  let e : Combinatorics.InversionSequence 3 ≃ Fin 1 × Fin 2 × Fin 3 :=
    { toFun := fun α ↦ (α 0, α 1, α 2)
      invFun := fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
      left_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [card_modInversionSeq_eval e tupleToSeq3
    (fun p ↦ funext fun i ↦ by rw [invToNatSeq_apply]; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
  decide

/-- For `n = 4`, `|\hat{\mathcal{I}}_4| = 43` (matching `mda.tex:3264`). -/
theorem card_modInversionSeq_four : Fintype.card (ModInversionSeq 4) = 43 := by
  let e : Combinatorics.InversionSequence 4 ≃ Fin 1 × Fin 2 × Fin 3 × Fin 4 :=
    { toFun := fun α ↦ (α 0, α 1, α 2, α 3)
      invFun := fun p i ↦ match i with
        | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2.1 | ⟨3, _⟩ => p.2.2.2
      left_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  rw [card_modInversionSeq_eval e tupleToSeq4
    (fun p ↦ funext fun i ↦ by rw [invToNatSeq_apply]; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.sum_univ_one]; decide

/-- Pattern avoidance for arbitrary `ℕ`-valued sequences `α : Fin n → ℕ` relative to a
`CayleyPerm.Pattern`. -/
def SeqAvoidsPattern {n : ℕ} (α : Fin n → ℕ) (p : Combinatorics.CayleyPerm.Pattern) : Prop :=
  ∀ e : Fin p.size ↪o Fin n, Combinatorics.CayleyPerm.standardize (α ∘ e) ≠ p.cayley
theorem seqAvoidsPattern_def {n : ℕ} (α : Fin n → ℕ) (p : Combinatorics.CayleyPerm.Pattern) :
    SeqAvoidsPattern α p ↔
      ∀ e : Fin p.size ↪o Fin n, Combinatorics.CayleyPerm.standardize (α ∘ e) ≠ p.cayley :=
  Iff.rfl

theorem seqAvoidsPattern_iff {n : ℕ} (α : Fin n → ℕ) (p : Combinatorics.CayleyPerm.Pattern) :
    SeqAvoidsPattern α p ↔
      ∀ f : Fin p.size → Fin n, (∀ i j : Fin p.size, i < j → f i < f j) →
        ¬ ∀ i j : Fin p.size, α (f i) < α (f j) ↔ p.cayley i < p.cayley j := by
  rw [seqAvoidsPattern_def]; constructor
  · intro h f hsm hlt; refine h (OrderEmbedding.ofStrictMono f hsm)
      (Combinatorics.CayleyPerm.eq_of_lt_iff fun i j ↦ ?_)
    rw [Combinatorics.CayleyPerm.standardize_lt_iff]; exact hlt i j
  · intro h e heq; refine h e e.strictMono fun i j ↦ ?_
    rw [← heq, Combinatorics.CayleyPerm.standardize_lt_iff]; rfl

instance instDecidableSeqAvoidsPattern {n : ℕ} (α : Fin n → ℕ)
    (p : Combinatorics.CayleyPerm.Pattern) : Decidable (SeqAvoidsPattern α p) :=
  decidable_of_iff _ (seqAvoidsPattern_iff α p).symm

theorem seqAvoidsPattern_of_lt {n : ℕ} (α : Fin n → ℕ) (p : Combinatorics.CayleyPerm.Pattern)
    (h : n < p.size) : SeqAvoidsPattern α p := fun e ↦ by
  have := Fintype.card_le_of_injective e e.injective; simp only [Fintype.card_fin] at this; omega

theorem seqAvoidsPattern_endToNatSeq_iff {n : ℕ} (γ : Combinatorics.CayleyPerm n)
    (p : Combinatorics.CayleyPerm.Pattern) : SeqAvoidsPattern (endToNatSeq γ) p ↔ γ.Avoids p := by
  rw [seqAvoidsPattern_def, Combinatorics.CayleyPerm.avoids_iff,
    Combinatorics.CayleyPerm.contains_iff_standardize, not_exists]
  refine forall_congr' fun e ↦ not_congr ?_
  rw [show Combinatorics.CayleyPerm.standardize (endToNatSeq γ ∘ e) =
      Combinatorics.CayleyPerm.standardize (γ ∘ e) from
    Combinatorics.CayleyPerm.eq_of_lt_iff fun i j ↦ by
      simp only [Combinatorics.CayleyPerm.standardize_lt_iff, Function.comp_apply,
        endToNatSeq_apply]
      exact Fin.lt_def.symm]

/-- The Cayley pattern `121` (`![0, 1, 0]` in 0-indexed coordinates). -/
@[expose] def pat121 : Combinatorics.CayleyPerm.Pattern :=
  ⟨3, by decide, ⟨![0, 1, 0], by
    rintro x y hxy ⟨i, rfl⟩
    fin_cases i <;> fin_cases x <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact absurd hxy (by decide)⟩⟩

/-- The classical permutation pattern `45123`. -/
@[expose] def perm45123 : PatternPerm :=
  PatternPerm.ofList [4, 5, 1, 2, 3] (by decide) (by decide) (by decide)

/-- Conjecture (`mda.tex:3278–3286`): `maxHatPerm` restricts to bijections from
pattern-avoiding `0`-ascent sequences `Asc₀(p)` onto doubly pattern-avoiding permutations
`Sym(q, r)` for `(123; 123, 213)`, `(112; 213, 312)`, `(121; 213, 231)`, `(213; 213, 45123)`. -/
def Asc0MaxHatConjecture : Prop :=
  ∀ n : ℕ,
    Set.BijOn (fun α : DAscentSeq 0 n ↦ maxHatPerm α.toInversionSeq)
      {α | SeqAvoidsPattern α.toNatSeq
        (Combinatorics.CayleyPerm.Pattern.ofPatternPerm PatternPerm.perm123)}
      {π | π.AvoidsPattern PatternPerm.perm123 ∧ π.AvoidsPattern PatternPerm.perm213} ∧
    Set.BijOn (fun α : DAscentSeq 0 n ↦ maxHatPerm α.toInversionSeq)
      {α | SeqAvoidsPattern α.toNatSeq Combinatorics.CayleyPerm.Pattern.pat112}
      {π | π.AvoidsPattern PatternPerm.perm213 ∧ π.AvoidsPattern PatternPerm.perm312} ∧
    Set.BijOn (fun α : DAscentSeq 0 n ↦ maxHatPerm α.toInversionSeq)
      {α | SeqAvoidsPattern α.toNatSeq pat121}
      {π | π.AvoidsPattern PatternPerm.perm213 ∧ π.AvoidsPattern PatternPerm.perm231} ∧
    Set.BijOn (fun α : DAscentSeq 0 n ↦ maxHatPerm α.toInversionSeq)
      {α | SeqAvoidsPattern α.toNatSeq Combinatorics.CayleyPerm.Pattern.pat213}
      {π | π.AvoidsPattern PatternPerm.perm213 ∧ π.AvoidsPattern perm45123}

private theorem bijOn_maxHatPerm_iff {n : ℕ} (P : (Fin n → ℕ) → Prop)
    (Q : Equiv.Perm (Fin n) → Prop)
    (h : ∀ α : Combinatorics.InversionSequence n,
      (IsDAscentSeq 0 (invToNatSeq α) ∧ P (invToNatSeq α)) ↔ Q (maxHatPerm α)) :
    Set.BijOn (fun α : DAscentSeq 0 n ↦ maxHatPerm α.toInversionSeq)
      {α | P α.toNatSeq} {π | Q π} := by
  refine ⟨fun α hα ↦ ?_, fun α₁ _ α₂ _ heq ↦
      DAscentSeq.toInversionSeq_injective (maxHatPerm_injective n heq), fun π hπ ↦ ?_⟩
  · have hseq : invToNatSeq α.toInversionSeq = α.toNatSeq := funext fun _ ↦ by simp
    exact (h α.toInversionSeq).mp ⟨hseq.symm ▸ isDAscentSeq_toNatSeq α, hseq.symm ▸ hα⟩
  · let ρ := (maxHatPermEquiv n).symm π
    have hρ := (h ρ).mpr (by rw [maxHatPerm_maxHatPermEquiv_symm]; exact hπ)
    let α : DAscentSeq 0 n := ⟨invToEndSeq ρ, by rw [endToNatSeq_invToEndSeq]; exact hρ.1⟩
    have hα_seq : α.toNatSeq = invToNatSeq ρ := funext fun i ↦ by
      rw [DAscentSeq.toNatSeq_apply, invToNatSeq_apply, val_invToEndSeq_apply]
    have hα_inv : α.toInversionSeq = ρ := funext fun i ↦ Fin.ext (by
      rw [DAscentSeq.val_toInversionSeq_apply, val_invToEndSeq_apply])
    exact ⟨α, by change P α.toNatSeq; rw [hα_seq]; exact hρ.2,
      by change maxHatPerm α.toInversionSeq = π; rw [hα_inv, maxHatPerm_maxHatPermEquiv_symm]⟩

/-- Verification of all four conjectured pattern-restricted bijections for lengths `n ≤ 3`. -/
theorem asc0MaxHatConjecture_le_three :
    ∀ n ≤ 3,
      Set.BijOn (fun α : DAscentSeq 0 n ↦ maxHatPerm α.toInversionSeq)
        {α | SeqAvoidsPattern α.toNatSeq
          (Combinatorics.CayleyPerm.Pattern.ofPatternPerm PatternPerm.perm123)}
        {π | π.AvoidsPattern PatternPerm.perm123 ∧ π.AvoidsPattern PatternPerm.perm213} ∧
      Set.BijOn (fun α : DAscentSeq 0 n ↦ maxHatPerm α.toInversionSeq)
        {α | SeqAvoidsPattern α.toNatSeq Combinatorics.CayleyPerm.Pattern.pat112}
        {π | π.AvoidsPattern PatternPerm.perm213 ∧ π.AvoidsPattern PatternPerm.perm312} ∧
      Set.BijOn (fun α : DAscentSeq 0 n ↦ maxHatPerm α.toInversionSeq)
        {α | SeqAvoidsPattern α.toNatSeq pat121}
        {π | π.AvoidsPattern PatternPerm.perm213 ∧ π.AvoidsPattern PatternPerm.perm231} ∧
      Set.BijOn (fun α : DAscentSeq 0 n ↦ maxHatPerm α.toInversionSeq)
        {α | SeqAvoidsPattern α.toNatSeq Combinatorics.CayleyPerm.Pattern.pat213}
        {π | π.AvoidsPattern PatternPerm.perm213 ∧ π.AvoidsPattern perm45123} := by
  have hsmall : ∀ {k : ℕ} (_ : k ≤ 2) (p : Combinatorics.CayleyPerm.Pattern) (_ : 3 ≤ p.size)
      (q r : PatternPerm) (_ : 3 ≤ q.size) (_ : 3 ≤ r.size),
      Set.BijOn (fun α : DAscentSeq 0 k ↦ maxHatPerm α.toInversionSeq)
        {α | SeqAvoidsPattern α.toNatSeq p} {π | π.AvoidsPattern q ∧ π.AvoidsPattern r} := by
    intro k hk p hp q r hq hr
    refine bijOn_maxHatPerm_iff (fun s ↦ SeqAvoidsPattern s p)
      (fun π ↦ π.AvoidsPattern q ∧ π.AvoidsPattern r) fun α ↦ iff_of_true ?_ ?_
    · exact ⟨(isInversionSeq_invToNatSeq α).isDAscentSeq_of_le (by omega),
        seqAvoidsPattern_of_lt _ p (by omega)⟩
    · constructor <;>
      · rw [← Combinatorics.CayleyPerm.avoids_ofPerm_ofPatternPerm,
          ← seqAvoidsPattern_endToNatSeq_iff]
        exact seqAvoidsPattern_of_lt _ _ (by simp; omega)
  have hcheck3 : ∀ (p : Combinatorics.CayleyPerm.Pattern) (q r : PatternPerm),
      (∀ t : Fin 1 × Fin 2 × Fin 3,
        (isDAscentEval 0 (tupleToSeq3 t) = true ∧ SeqAvoidsPattern (tupleToSeq3 t) p) ↔
          SeqAvoidsPattern (dHatEval 2 (tupleToSeq3 t))
            (Combinatorics.CayleyPerm.Pattern.ofPatternPerm q) ∧
            SeqAvoidsPattern (dHatEval 2 (tupleToSeq3 t))
              (Combinatorics.CayleyPerm.Pattern.ofPatternPerm r)) →
      Set.BijOn (fun α : DAscentSeq 0 3 ↦ maxHatPerm α.toInversionSeq)
        {α | SeqAvoidsPattern α.toNatSeq p} {π | π.AvoidsPattern q ∧ π.AvoidsPattern r} := by
    intro p q r h
    refine bijOn_maxHatPerm_iff (fun s ↦ SeqAvoidsPattern s p)
      (fun π ↦ π.AvoidsPattern q ∧ π.AvoidsPattern r) fun α ↦ ?_
    have hα := h (α 0, α 1, α 2)
    have htup : tupleToSeq3 (α 0, α 1, α 2) = invToNatSeq α :=
      funext fun i ↦ by rw [invToNatSeq_apply]; fin_cases i <;> rfl
    have hseq : endToNatSeq (Combinatorics.CayleyPerm.ofPerm (maxHatPerm α)) =
        dHatSeq 2 (invToNatSeq α) := funext fun i ↦ by
      rw [endToNatSeq_apply, Combinatorics.CayleyPerm.ofPerm_apply, val_maxHatPerm_apply,
        maxHatSeq_def]
    rwa [htup, isDAscentEval_eq_isDAscentSeq, dHatEval_eq_dHatSeq, ← hseq,
      seqAvoidsPattern_endToNatSeq_iff, seqAvoidsPattern_endToNatSeq_iff,
      Combinatorics.CayleyPerm.avoids_ofPerm_ofPatternPerm,
      Combinatorics.CayleyPerm.avoids_ofPerm_ofPatternPerm] at hα
  intro n hn; match n with
  | 0 | 1 | 2 =>
    exact ⟨hsmall (by omega) _ (by simp) _ _ (by simp) (by simp [PatternPerm.size_perm213]),
      hsmall (by omega) _ (by decide) _ _ (by simp [PatternPerm.size_perm213])
        (by simp [PatternPerm.size_perm312]),
      hsmall (by omega) _ (by decide) _ _ (by simp [PatternPerm.size_perm213])
        (by simp [PatternPerm.size_perm231]),
      hsmall (by omega) _
        (by simp [Combinatorics.CayleyPerm.Pattern.pat213_def, PatternPerm.size_perm213]) _ _
        (by simp [PatternPerm.size_perm213]) (by simp [perm45123, PatternPerm.size_ofList])⟩
  | 3 =>
    exact ⟨hcheck3 _ _ _ (by decide), hcheck3 _ _ _ (by decide), hcheck3 _ _ _ (by decide),
      hcheck3 _ _ _ (fun t ↦ (show (isDAscentEval 0 (tupleToSeq3 t) = true ∧
          SeqAvoidsPattern (tupleToSeq3 t) Combinatorics.CayleyPerm.Pattern.pat213) ↔
        SeqAvoidsPattern (dHatEval 2 (tupleToSeq3 t))
          (Combinatorics.CayleyPerm.Pattern.ofPatternPerm PatternPerm.perm213) by
        revert t; decide).trans ⟨fun hs ↦ ⟨hs, seqAvoidsPattern_of_lt _ _
          (by simp [perm45123, PatternPerm.size_ofList])⟩, And.left⟩)⟩
  | _ + 4 => omega

/-- Generalized parameterized injection (`mda.tex:3300–3306`): given any subset `U` of
inversion sequences and a parameter choice `d : (α : U) → {k : ℕ // dmin α.1 ≤ k}`, the map
`α ↦ dHat (d α).1 (invToDAscentSeq α.1 (d α).2)` into `ModInversionSeq n` is injective. -/
def paramHatMap {n : ℕ} (U : Set (Combinatorics.InversionSequence n))
    (d : (α : U) → {k : ℕ // dmin α.1 ≤ k}) (α : U) : ModInversionSeq n :=
  ⟨dHat (d α).1 (invToDAscentSeq α.1 (d α).2), isModInversionSeq_dHat _ _⟩
theorem paramHatMap_def {n : ℕ} (U : Set (Combinatorics.InversionSequence n))
    (d : (α : U) → {k : ℕ // dmin α.1 ≤ k}) (α : U) :
    paramHatMap U d α =
      ⟨dHat (d α).1 (invToDAscentSeq α.1 (d α).2), isModInversionSeq_dHat _ _⟩ := by rfl

theorem paramHatMap_injective {n : ℕ} (U : Set (Combinatorics.InversionSequence n))
    (d : (α : U) → {k : ℕ // dmin α.1 ≤ k}) : Function.Injective (paramHatMap U d) :=
  fun α₁ α₂ h ↦ Subtype.ext (eq_of_hatSet_inter_nonempty
    ⟨(paramHatMap U d α₁).1, mem_hatSet_iff.mpr ⟨(d α₁).1, (d α₁).2, rfl⟩,
      h ▸ mem_hatSet_iff.mpr ⟨(d α₂).1, (d α₂).2, rfl⟩⟩)

/-- Natural specialization of `paramHatMap` to `U = univ` and `d α = dmin α` (`mda.tex:3308`). -/
def dminHatMap (n : ℕ) (α : Combinatorics.InversionSequence n) : ModInversionSeq n :=
  ⟨dHat (dmin α) (invToDAscentSeq α le_rfl), isModInversionSeq_dHat _ _⟩
theorem dminHatMap_def (n : ℕ) (α : Combinatorics.InversionSequence n) :
    dminHatMap n α = ⟨dHat (dmin α) (invToDAscentSeq α le_rfl), isModInversionSeq_dHat _ _⟩ := by
  rfl

theorem dminHatMap_injective (n : ℕ) : Function.Injective (dminHatMap n) := fun α₁ α₂ h ↦
  eq_of_hatSet_inter_nonempty
    ⟨(dminHatMap n α₁).1, mem_hatSet_iff.mpr ⟨dmin α₁, le_rfl, rfl⟩,
      h ▸ mem_hatSet_iff.mpr ⟨dmin α₂, le_rfl, rfl⟩⟩

end Papers.arxiv_2406_12610
