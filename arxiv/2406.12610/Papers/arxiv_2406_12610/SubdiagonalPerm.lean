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

public import Papers.arxiv_2406_12610.RunDecomposition
import PaperLib.Combinatorics.Derangements.MajorIndex
import Mathlib.Tactic.FinCases

/-!
# Subdiagonal Permutations and Weak Descent Sequences

This module formalizes Sections 6.1 and 6.2 of Giulio Cerbai, Anders Claesson, and Bruce E. Sagan,
*Modified difference ascent sequences and Fishburn structures*, `arXiv:2406.12610`
(`mda.tex`, lines 2069–2340), under standard Lean axioms.

## Main declarations

- Section 6.1: `isIRSubdiagonal_liftLastPerm_iff`,
  `isDAscentSeq_zero_iff_isIRSubdiagonal_maxHatPerm`,
  `dAscentZeroEquivIRSubdiagonal`, `card_irSubdiagonal_eq_card_dAscentZero`,
  `primitiveAscentZeroEquivIRSubdiagonalAvoidsFlatMesh`.
- Section 6.2: `IsWeakDescentSeq`, `WeakDescentSeq`, `weakDescentSeqSuccEquiv`,
  `isDRSubdiagonal_liftLastPerm_iff`, `isWeakDescentSeq_iff_isDRSubdiagonal_maxHatPerm`,
  `weakDescentEquivDRSubdiagonal`, generating trees `Ω` and `Θ` (`omegaTreeLabel`,
  `thetaTreeLabel`, `genTreeLabelEquiv` for `\eqref{genrule}`),
  `primitiveAscentZeroEquivWeakDescent`, `card_weakDescentSeq_eq_card_primitiveAscentZero`, and
  `card_drSubdiagonal_eq_card_primitiveAscentZero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12610

open Combinatorics Function

/-! ### Section 6.1: `ir`-subdiagonal permutations and `0`-ascent sequences -/

private theorem descentSet_liftLastPerm_castSucc_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (a : Fin (n + 1)) (j : Fin n) (hj : j.val + 1 < n) :
    j.castSucc ∈ (liftLastPerm π a).descentSet ↔ j ∈ π.descentSet := by
  rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff,
    Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
  have hj' : j.castSucc.val + 1 < n + 1 := Nat.lt_succ_of_lt hj
  have heq : (⟨j.castSucc.val + 1, hj'⟩ : Fin (n + 1)) = (⟨j.val + 1, hj⟩ : Fin n).castSucc := rfl
  refine ⟨fun ⟨_, hlt⟩ ↦ ⟨hj, ?_⟩, fun ⟨_, hlt⟩ ↦ ⟨hj', ?_⟩⟩ <;>
    simpa only [heq, liftLastPerm_castSucc, Fin.succAbove_lt_succAbove_iff] using hlt

private theorem incRunIndex_liftLastPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n))
    (a : Fin (n + 1)) (i : Fin n) :
    incRunIndex (liftLastPerm π a) i.castSucc = incRunIndex π i := by
  rw [incRunIndex_def, incRunIndex_def]; congr 1
  have hset : (liftLastPerm π a).descentSet.filter (· < i.castSucc) =
      (π.descentSet.filter (· < i)).map Fin.castSuccEmb := by
    ext k; refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun j ↦ ?_) k
    simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
      exists_eq_right, Fin.castSucc_lt_castSucc_iff]
    exact and_congr_left fun hji ↦ descentSet_liftLastPerm_castSucc_iff π a j
      (lt_of_lt_of_le (Nat.succ_lt_succ (Fin.lt_def.mp hji)) i.isLt)
  rw [hset, Finset.card_map]

private theorem decRunIndex_liftLastPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n))
    (a : Fin (n + 1)) (i : Fin n) :
    decRunIndex (liftLastPerm π a) i.castSucc = decRunIndex π i := by
  rw [← incRunIndex_revPerm_mul, revPerm_mul_liftLastPerm, incRunIndex_liftLastPerm_castSucc,
    incRunIndex_revPerm_mul]

private theorem filter_lt_last_card {m : ℕ} (S : Finset (Fin (m + 2))) :
    (S.filter (· < Fin.last (m + 1))).card =
      (S.filter (· < (Fin.last m).castSucc)).card +
        if (Fin.last m).castSucc ∈ S then 1 else 0 := by
  have hsub : S.filter (· < Fin.last (m + 1)) = if (Fin.last m).castSucc ∈ S then
      insert (Fin.last m).castSucc (S.filter (· < (Fin.last m).castSucc))
    else S.filter (· < (Fin.last m).castSucc) := by
    ext j; refine Fin.lastCases
      (by split_ifs <;> simp [not_lt_of_ge (Fin.le_last _), ne_comm, Fin.castSucc_ne_last])
      (fun i ↦ by
        rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt <;>
          split_ifs <;> simp [Fin.castSucc_lt_last, Fin.castSucc_lt_castSucc_iff, *, ne_of_lt]) j
  rw [hsub]; split_ifs <;> simp [Finset.card_insert_of_notMem, Nat.add_comm]

private theorem incRunIndex_liftLastPerm_last {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (a : Fin (m + 2)) :
    incRunIndex (liftLastPerm π a) (Fin.last (m + 1)) =
      incRunIndex π (Fin.last m) + if a.val ≤ (π (Fin.last m)).val then 1 else 0 := by
  rw [← incRunIndex_liftLastPerm_castSucc π a (Fin.last m), incRunIndex_def, incRunIndex_def,
    filter_lt_last_card]
  have hmem : (Fin.last m).castSucc ∈ (liftLastPerm π a).descentSet ↔
      a.val ≤ (π (Fin.last m)).val := by
    rw [Equiv.Perm.castSucc_mem_descentSet_iff, Fin.succ_last, liftLastPerm_last, Fin.lt_def,
      val_liftLastPerm_castSucc]; split_ifs <;> omega
  split_ifs <;> simp_all

private theorem decRunIndex_liftLastPerm_last {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (a : Fin (m + 2)) :
    decRunIndex (liftLastPerm π a) (Fin.last (m + 1)) =
      decRunIndex π (Fin.last m) + if (π (Fin.last m)).val < a.val then 1 else 0 := by
  rw [← incRunIndex_revPerm_mul, revPerm_mul_liftLastPerm, incRunIndex_liftLastPerm_last,
    incRunIndex_revPerm_mul, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_rev]
  have := (π (Fin.last m)).isLt; have := a.isLt; split_ifs <;> omega

/-- Lemma `\label{subd_rec}` (`mda.tex:2087–2092`): `liftLastPerm π a` is ir-subdiagonal iff
`π` is ir-subdiagonal and `a.val ≤ dAscCount 0 (fun i ↦ (π i : ℕ))`. -/
theorem isIRSubdiagonal_liftLastPerm_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin (n + 1)) :
    IsIRSubdiagonal (liftLastPerm π a) ↔
      IsIRSubdiagonal π ∧ a.val ≤ dAscCount 0 (fun i ↦ (π i : ℕ)) := by
  rw [isIRSubdiagonal_iff_add_le, isIRSubdiagonal_iff_add_le]; rcases n with _ | m
  · refine ⟨fun _ ↦ ⟨fun i ↦ i.elim0, ?_⟩, fun _ k ↦ by fin_cases k; simp [incRunIndex_def]⟩
    rw [Nat.lt_one_iff.mp a.isLt, dAscCount_zero]
  · have hdes : incRunIndex π (Fin.last m) + dAscCount 0 (fun i ↦ (π i : ℕ)) = m + 2 := by
      rw [incRunIndex_last, dAscCount_zero_d_perm]
      have := Equiv.Perm.descentCount_add_ascentCount π; omega
    refine ⟨fun h ↦ ?_, fun ⟨hπ, ha⟩ ↦ Fin.lastCases ?_ fun i ↦ ?_⟩
    · have hlast := h (Fin.last (m + 1))
      rw [liftLastPerm_last, incRunIndex_liftLastPerm_last] at hlast
      refine ⟨fun i ↦ ?_, by split_ifs at hlast <;> omega⟩
      have hi := h i.castSucc
      rw [val_liftLastPerm_castSucc, incRunIndex_liftLastPerm_castSucc] at hi
      split_ifs at hi
      · omega
      · have := incRunIndex_mono π (Fin.le_last i); split_ifs at hlast <;> omega
    · rw [liftLastPerm_last, incRunIndex_liftLastPerm_last]; have := hπ (Fin.last m)
      split_ifs <;> omega
    · rw [val_liftLastPerm_castSucc, incRunIndex_liftLastPerm_castSucc]; have := hπ i
      split_ifs <;> omega

private noncomputable def invInit {m : ℕ} (α : Combinatorics.InversionSequence (m + 1)) :
    Combinatorics.InversionSequence m :=
  Combinatorics.InversionSequence.ofBound (initSeq (invToNatSeq α)) fun i ↦ by
    rw [initSeq_apply, invToNatSeq_apply]; exact α.val_le_coe i.castSucc

private theorem invToNatSeq_snoc_invInit {m : ℕ} (α : Combinatorics.InversionSequence (m + 1)) :
    invToNatSeq α = snocSeq (invToNatSeq (invInit α)) (α (Fin.last m) : ℕ) :=
  funext (Fin.lastCases (by rw [snocSeq_last, invToNatSeq_apply]) (fun i ↦ by
    rw [snocSeq_castSucc, invToNatSeq_apply, invToNatSeq_apply, invInit,
      Combinatorics.InversionSequence.val_ofBound, initSeq_apply, invToNatSeq_apply]))

/-- Theorem `\label{subD_iff}` (`mda.tex:2152–2159`): an inversion sequence `α` is a `0`-ascent
sequence if and only if `maxHatPerm α` is ir-subdiagonal. -/
theorem isDAscentSeq_zero_iff_isIRSubdiagonal_maxHatPerm {n : ℕ}
    (α : Combinatorics.InversionSequence n) :
    IsDAscentSeq 0 (invToNatSeq α) ↔ IsIRSubdiagonal (maxHatPerm α) := by
  induction n with
  | zero =>
    simp only [isDAscentSeq_zero_len, true_iff, isIRSubdiagonal_def]; exact fun i ↦ i.elim0
  | succ m ih =>
    have hsnoc := invToNatSeq_snoc_invInit α
    have hperm := liftLastPerm_maxHatPerm α (invInit α) (α (Fin.last m) : ℕ)
      (α (Fin.last m)).isLt hsnoc
    have hasc : dAscCount 0 (fun i ↦ (maxHatPerm (invInit α) i : ℕ)) =
        dAscCount 0 (invToNatSeq (invInit α)) := by
      have hprop := props_of_hatSet (invInit α) (maxHat_mem_hatSet (invInit α))
      rw [← show endToNatSeq (maxHat (invInit α)) = fun i ↦ (maxHatPerm (invInit α) i : ℕ) from
        funext fun t ↦ by rw [endToNatSeq_apply, maxHatPerm_apply],
        dAscCount_def, dAscCount_def, hprop.1]
    rw [hsnoc, isDAscentSeq_snocSeq_iff, ih (invInit α), ← hperm,
      isIRSubdiagonal_liftLastPerm_iff, hasc]

private def endSeqMaxHatEquiv {n : ℕ} (P : (Fin n → ℕ) → Prop) (Q : Equiv.Perm (Fin n) → Prop)
    (hinv : ∀ {α : Fin n → ℕ}, P α → IsInversionSeq α)
    (hPQ : ∀ α : Combinatorics.InversionSequence n, P (invToNatSeq α) ↔ Q (maxHatPerm α)) :
    {α : EndSeq n // P (endToNatSeq α)} ≃ {π : Equiv.Perm (Fin n) // Q π} where
  toFun α :=
    let ρ := Combinatorics.InversionSequence.ofBound (endToNatSeq α.1)
      (isInversionSeq_iff.mp (hinv α.2))
    ⟨maxHatPerm ρ, (hPQ ρ).mp (by
      rw [show invToNatSeq ρ = endToNatSeq α.1 from funext fun _ ↦ by simp [ρ]]; exact α.2)⟩
  invFun π := ⟨invToEndSeq ((maxHatPermEquiv n).symm π.1), by
    rw [endToNatSeq_invToEndSeq, hPQ, maxHatPerm_maxHatPermEquiv_symm]; exact π.2⟩
  left_inv α := Subtype.ext (funext fun i ↦ Fin.ext (by
    dsimp only; rw [val_invToEndSeq_apply, maxHatPermEquiv_symm_maxHatPerm,
      Combinatorics.InversionSequence.val_ofBound, endToNatSeq_apply]))
  right_inv π := Subtype.ext (by
    change maxHatPerm _ = π.1
    rw [show Combinatorics.InversionSequence.ofBound
        (endToNatSeq (invToEndSeq ((maxHatPermEquiv n).symm π.1))) _ =
      (maxHatPermEquiv n).symm π.1 from funext fun _ ↦ Fin.ext (by simp),
      maxHatPerm_maxHatPermEquiv_symm])

/-- Size-preserving bijection $\mathcal{A}_{0, n} \simeq \{\pi \in \mathfrak{S}_n \mid \pi \in
\mathrm{irsub}\}$ realized by `maxHatPerm`. -/
def dAscentZeroEquivIRSubdiagonal (n : ℕ) :
    DAscentSeq 0 n ≃ {π : Equiv.Perm (Fin n) // IsIRSubdiagonal π} :=
  endSeqMaxHatEquiv (IsDAscentSeq 0) IsIRSubdiagonal (fun h ↦ h.isInversionSeq)
    isDAscentSeq_zero_iff_isIRSubdiagonal_maxHatPerm

@[simp, grind =] theorem coe_dAscentZeroEquivIRSubdiagonal_apply (n : ℕ) (α : DAscentSeq 0 n) :
    (dAscentZeroEquivIRSubdiagonal n α).1 = maxHatPerm α.toInversionSeq := by
  change maxHatPerm _ = maxHatPerm α.toInversionSeq
  congr 1; exact funext fun _ ↦ Fin.ext (by simp)

/-- Corollary (`mda.tex:2181–2184`): the number of ir-subdiagonal permutations of length `n`
equals the `n`-th Fishburn number `Fintype.card (DAscentSeq 0 n)`. -/
theorem card_irSubdiagonal_eq_card_dAscentZero (n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin n) // IsIRSubdiagonal π} = Fintype.card (DAscentSeq 0 n) :=
  Fintype.card_congr (dAscentZeroEquivIRSubdiagonal n).symm

/-- Corollary (`mda.tex:2177–2187`): `maxHatPerm` restricts to a bijection between primitive
`0`-ascent sequences (no flat steps) and ir-subdiagonal permutations avoiding $\mathfrak{a}$. -/
def primitiveAscentZeroEquivIRSubdiagonalAvoidsFlatMesh (n : ℕ) :
    {α : DAscentSeq 0 n // ¬ HasFlatStep α.toNatSeq} ≃
      {π : Equiv.Perm (Fin n) // IsIRSubdiagonal π ∧ AvoidsFlatMeshPerm π} where
  toFun α := ⟨maxHatPerm α.1.toInversionSeq,
    coe_dAscentZeroEquivIRSubdiagonal_apply n α.1 ▸ (dAscentZeroEquivIRSubdiagonal n α.1).2,
    (not_hasFlatStep_iff_avoidsFlatMeshPerm α.1.toInversionSeq).mp (by
      rw [show invToNatSeq α.1.toInversionSeq = α.1.toNatSeq from funext fun _ ↦ by simp]
      exact α.2)⟩
  invFun π := ⟨(dAscentZeroEquivIRSubdiagonal n).symm ⟨π.1, π.2.1⟩, by
    have hcoe : ((dAscentZeroEquivIRSubdiagonal n).symm ⟨π.1, π.2.1⟩).toNatSeq =
        invToNatSeq ((maxHatPermEquiv n).symm π.1) := funext fun i ↦ by
      rw [DAscentSeq.toNatSeq_apply, invToNatSeq_apply]; exact val_invToEndSeq_apply _ i
    rw [hcoe, not_hasFlatStep_iff_avoidsFlatMeshPerm, maxHatPerm_maxHatPermEquiv_symm]
    exact π.2.2⟩
  left_inv α := Subtype.ext (by
    dsimp only; simp_rw [← coe_dAscentZeroEquivIRSubdiagonal_apply]
    exact (dAscentZeroEquivIRSubdiagonal n).left_inv α.1)
  right_inv π := Subtype.ext (by
    dsimp only; rw [← coe_dAscentZeroEquivIRSubdiagonal_apply,
      (dAscentZeroEquivIRSubdiagonal n).apply_symm_apply])

@[simp, grind =] theorem coe_primitiveAscentZeroEquivIRSubdiagonalAvoidsFlatMesh_apply (n : ℕ)
    (α : {α : DAscentSeq 0 n // ¬ HasFlatStep α.toNatSeq}) :
    (primitiveAscentZeroEquivIRSubdiagonalAvoidsFlatMesh n α).1 =
      maxHatPerm α.1.toInversionSeq := by rfl

theorem card_irSubdiagonal_avoidsFlatMesh_eq_card_primitiveAscentZero (n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin n) // IsIRSubdiagonal π ∧ AvoidsFlatMeshPerm π} =
      Fintype.card {α : DAscentSeq 0 n // ¬ HasFlatStep α.toNatSeq} :=
  Fintype.card_congr (primitiveAscentZeroEquivIRSubdiagonalAvoidsFlatMesh n).symm

/-! ### Section 6.2: `dr`-subdiagonal permutations, weak descent sequences, and `Ω`/`Θ` trees -/

/-- A sequence `α : Fin n → ℕ` is a weak descent sequence ($\mathcal{W}$) if every entry `α i`
is bounded above by the weak-descent count of its strict prefix ($a_i \le 1 + \mathrm{wdes}$). -/
def IsWeakDescentSeq {n : ℕ} (α : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, α i ≤ wDesCount (prefixSeq i.val (Nat.le_of_lt i.isLt) α)
theorem isWeakDescentSeq_def {n : ℕ} (α : Fin n → ℕ) :
    IsWeakDescentSeq α ↔
      ∀ i : Fin n, α i ≤ wDesCount (prefixSeq i.val (Nat.le_of_lt i.isLt) α) := Iff.rfl
instance instDecidablePredIsWeakDescentSeq {n : ℕ} :
    DecidablePred (IsWeakDescentSeq (n := n)) :=
  fun α ↦ decidable_of_iff _ (isWeakDescentSeq_def α).symm
@[simp] theorem isWeakDescentSeq_zero_len (α : Fin 0 → ℕ) : IsWeakDescentSeq α :=
  (isWeakDescentSeq_def α).mpr fun i ↦ i.elim0

theorem wDesCount_snocSeq_succ {m : ℕ} (β : Fin (m + 1) → ℕ) (a : ℕ) :
    wDesCount (snocSeq β a) = wDesCount β + if a ≤ β (Fin.last m) then 1 else 0 := by
  have := wDesCount_add_dAscCount_zero (snocSeq β a)
  have := wDesCount_add_dAscCount_zero β
  have h3 := dAscCount_snocSeq_succ 0 β a
  simp only [Nat.add_zero] at h3; split_ifs at h3 ⊢ <;> omega

@[simp, grind =] theorem isWeakDescentSeq_snocSeq_iff {n : ℕ} {β : Fin n → ℕ} {a : ℕ} :
    IsWeakDescentSeq (snocSeq β a) ↔ IsWeakDescentSeq β ∧ a ≤ wDesCount β := by
  rw [isWeakDescentSeq_def, isWeakDescentSeq_def]
  have hp : prefixSeq n (Nat.le_of_lt (Fin.last n).isLt) (snocSeq β a) = β :=
    funext fun i ↦ by rw [prefixSeq_apply]; exact snocSeq_castSucc β a i
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hβ, ha⟩ ↦ Fin.lastCases
      (by simpa only [Fin.val_last, snocSeq_last, hp] using ha) fun i ↦ ?_⟩
  · simpa only [Fin.val_castSucc, snocSeq_castSucc, prefixSeq_snocSeq_of_le (Nat.le_of_lt i.isLt)]
      using h i.castSucc
  · simpa only [Fin.val_last, snocSeq_last, hp] using h (Fin.last n)
  · simpa only [Fin.val_castSucc, snocSeq_castSucc, prefixSeq_snocSeq_of_le (Nat.le_of_lt i.isLt)]
      using hβ i

theorem isWeakDescentSeq_apply_zero {n : ℕ} {α : Fin n → ℕ} {hn : 0 < n}
    (h : IsWeakDescentSeq α) : α ⟨0, hn⟩ = 0 := by
  have h0 := (isWeakDescentSeq_def α).mp h ⟨0, hn⟩; rw [wDesCount_zero] at h0; omega

theorem IsWeakDescentSeq.prefixSeq {n k : ℕ} (hk : k ≤ n) {α : Fin n → ℕ}
    (h : IsWeakDescentSeq α) : IsWeakDescentSeq (arxiv_2406_12610.prefixSeq k hk α) := by
  rw [isWeakDescentSeq_def] at h ⊢
  exact fun i ↦ by
    simpa only [prefixSeq_apply, prefixSeq_prefixSeq] using
      h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

theorem IsWeakDescentSeq.isInversionSeq {n : ℕ} {α : Fin n → ℕ} (h : IsWeakDescentSeq α) :
    IsInversionSeq α := by
  rw [isWeakDescentSeq_def] at h; refine isInversionSeq_iff.mpr fun i ↦ ?_
  have := wDesCount_add_dAscCount_zero
    (arxiv_2406_12610.prefixSeq i.val (Nat.le_of_lt i.isLt) α)
  exact (h i).trans (by omega)

theorem isWeakDescentSeq_last_le_wDesCount {m : ℕ} {α : Fin (m + 1) → ℕ}
    (h : IsWeakDescentSeq α) : α (Fin.last m) ≤ wDesCount α := by
  rcases m with _ | r
  · rw [show Fin.last 0 = ⟨0, Nat.zero_lt_one⟩ from rfl,
      isWeakDescentSeq_apply_zero (hn := Nat.zero_lt_one) h]; exact Nat.zero_le _
  · have hsnoc := snocSeq_initSeq_last α
    have h' := isWeakDescentSeq_snocSeq_iff.mp (hsnoc ▸ h)
    have hw := wDesCount_snocSeq_succ (initSeq α) (α (Fin.last (r + 1)))
    rw [hsnoc] at hw; split_ifs at hw <;> omega

/-- Carrier $\mathcal{W}_n$ of weak descent sequences of length `n`. -/
@[expose] def WeakDescentSeq (n : ℕ) : Type :=
  {α : EndSeq n // IsWeakDescentSeq (endToNatSeq α)}
instance instFintypeWeakDescentSeq (n : ℕ) : Fintype (WeakDescentSeq n) :=
  inferInstanceAs (Fintype {α : EndSeq n // IsWeakDescentSeq (endToNatSeq α)})
instance instDecidableEqWeakDescentSeq (n : ℕ) : DecidableEq (WeakDescentSeq n) :=
  inferInstanceAs (DecidableEq {α : EndSeq n // IsWeakDescentSeq (endToNatSeq α)})

namespace WeakDescentSeq
/-- Underlying `ℕ`-valued sequence of `β : WeakDescentSeq n`. -/
def toNatSeq {n : ℕ} (β : WeakDescentSeq n) : Fin n → ℕ := endToNatSeq β.1
theorem toNatSeq_def {n : ℕ} (β : WeakDescentSeq n) : β.toNatSeq = endToNatSeq β.1 := by rfl
@[simp, grind =] theorem toNatSeq_apply {n : ℕ} (β : WeakDescentSeq n) (i : Fin n) :
    β.toNatSeq i = (β.1 i : ℕ) := by rw [toNatSeq_def, endToNatSeq_apply]
@[ext] theorem ext {n : ℕ} {β₁ β₂ : WeakDescentSeq n} (h : β₁.toNatSeq = β₂.toNatSeq) :
    β₁ = β₂ := Subtype.ext (endToNatSeq_injective (by simpa only [toNatSeq_def] using h))
/-- Underlying inversion sequence of `β : WeakDescentSeq n`. -/
def toInversionSeq {n : ℕ} (β : WeakDescentSeq n) : Combinatorics.InversionSequence n :=
  Combinatorics.InversionSequence.ofBound (endToNatSeq β.1)
    (isInversionSeq_iff.mp β.2.isInversionSeq)
theorem toInversionSeq_def {n : ℕ} (β : WeakDescentSeq n) :
    β.toInversionSeq = Combinatorics.InversionSequence.ofBound (endToNatSeq β.1)
      (isInversionSeq_iff.mp β.2.isInversionSeq) := by rfl
@[simp, grind =] theorem val_toInversionSeq_apply {n : ℕ} (β : WeakDescentSeq n) (i : Fin n) :
    (β.toInversionSeq i : ℕ) = (β.1 i : ℕ) := by
  rw [toInversionSeq_def, Combinatorics.InversionSequence.val_ofBound, endToNatSeq_apply]
theorem toInversionSeq_injective {n : ℕ} : Function.Injective (toInversionSeq (n := n)) :=
  fun _ _ h ↦ ext (funext fun i ↦ by
    simpa using congrArg (fun ρ : Combinatorics.InversionSequence n ↦ (ρ i : ℕ)) h)
theorem isWeakDescentSeq_toNatSeq {n : ℕ} (β : WeakDescentSeq n) : IsWeakDescentSeq β.toNatSeq :=
  by rw [toNatSeq_def]; exact β.2
end WeakDescentSeq

/-- Recursive step decomposition $\mathcal{W}_{n+1} \simeq \sum_{\beta \in \mathcal{W}_n}
\{0, \dots, \mathrm{wdes}(\beta)\}$. -/
def weakDescentSeqSuccEquiv (n : ℕ) :
    WeakDescentSeq (n + 1) ≃ Σ β : WeakDescentSeq n, Fin (wDesCount (endToNatSeq β.1) + 1) where
  toFun α :=
    let hsnoc := isWeakDescentSeq_snocSeq_iff.mp
      ((snocSeq_initSeq_last (endToNatSeq α.1)).symm ▸ α.2)
    let β : WeakDescentSeq n := ⟨fun i ↦ ⟨(α.1 i.castSucc : ℕ), by
      have hb := isInversionSeq_iff.mp hsnoc.1.isInversionSeq i
      rw [initSeq_apply, endToNatSeq_apply] at hb; exact Nat.lt_of_le_of_lt hb i.isLt⟩,
      by simpa [endToNatSeq_def, initSeq_def] using hsnoc.1⟩
    ⟨β, ⟨(α.1 (Fin.last n) : ℕ), by
      have hβ : endToNatSeq β.1 = initSeq (endToNatSeq α.1) := funext fun i ↦ by simp [β]
      have hlast' := hsnoc.2; rw [endToNatSeq_apply] at hlast'
      rw [hβ]; exact Nat.lt_succ_of_le hlast'⟩⟩
  invFun p :=
    let γ : Fin (n + 1) → ℕ := snocSeq (endToNatSeq p.1.1) p.2.val
    have hγ : IsWeakDescentSeq γ :=
      isWeakDescentSeq_snocSeq_iff.mpr ⟨p.1.2, Nat.le_of_lt_succ p.2.isLt⟩
    ⟨fun k ↦ ⟨γ k, Nat.lt_of_le_of_lt (isInversionSeq_iff.mp hγ.isInversionSeq k) k.isLt⟩,
     by rw [endToNatSeq_def]; exact hγ⟩
  left_inv α := Subtype.ext (funext (Fin.lastCases (Fin.ext (by simp))
    (fun i ↦ Fin.ext (by simp))))
  right_inv p := by
    dsimp only; refine Sigma.ext (Subtype.ext (funext fun i ↦ Fin.ext (by simp)))
      ((Fin.heq_ext_iff ?_).mpr (by simp))
    congr 3; exact funext fun i ↦ Fin.ext (by simp)

@[simp, grind =] theorem endToNatSeq_fst_weakDescentSeqSuccEquiv (n : ℕ)
    (α : WeakDescentSeq (n + 1)) :
    endToNatSeq (weakDescentSeqSuccEquiv n α).1.1 = initSeq (endToNatSeq α.1) :=
  funext fun i ↦ by rw [endToNatSeq_apply, initSeq_apply, endToNatSeq_apply]; rfl
@[simp, grind =] theorem val_snd_weakDescentSeqSuccEquiv (n : ℕ) (α : WeakDescentSeq (n + 1)) :
    ((weakDescentSeqSuccEquiv n α).2 : ℕ) = (α.1 (Fin.last n) : ℕ) := by rfl
@[simp, grind =] theorem endToNatSeq_weakDescentSeqSuccEquiv_symm (n : ℕ)
    (p : Σ β : WeakDescentSeq n, Fin (wDesCount (endToNatSeq β.1) + 1)) :
    endToNatSeq ((weakDescentSeqSuccEquiv n).symm p).1 =
      snocSeq (endToNatSeq p.1.1) p.2.val :=
  funext fun i ↦ by rw [endToNatSeq_apply]; rfl

/-- Theorem (`mda.tex:2221–2226`): `liftLastPerm π a` is dr-subdiagonal iff `π` is
dr-subdiagonal and `a.val ≤ wDesCount (fun i ↦ (π i : ℕ))`. -/
theorem isDRSubdiagonal_liftLastPerm_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin (n + 1)) :
    IsDRSubdiagonal (liftLastPerm π a) ↔
      IsDRSubdiagonal π ∧ a.val ≤ wDesCount (fun i ↦ (π i : ℕ)) := by
  rw [isDRSubdiagonal_iff_add_le, isDRSubdiagonal_iff_add_le]
  rcases n with _ | m
  · refine ⟨fun _ ↦ ⟨fun i ↦ i.elim0, ?_⟩, fun _ k ↦ by fin_cases k; simp [decRunIndex_def]⟩
    rw [Nat.lt_one_iff.mp a.isLt, wDesCount_zero]
  · have hwdes_dec : decRunIndex π (Fin.last m) + wDesCount (fun i ↦ (π i : ℕ)) = m + 1 := by
      have := wDesCount_add_dAscCount_zero (fun i ↦ (π i : ℕ))
      rw [dAscCount_zero_d_perm] at this; rw [decRunIndex_last]; omega
    constructor
    · intro h; have hlast := h (Fin.last (m + 1))
      rw [liftLastPerm_last, decRunIndex_liftLastPerm_last] at hlast
      have ha : a.val ≤ wDesCount (fun i ↦ (π i : ℕ)) := by
        split_ifs at hlast
        · omega
        · have hm := h (Fin.last m).castSucc
          rw [val_liftLastPerm_castSucc, decRunIndex_liftLastPerm_castSucc] at hm
          split_ifs at hm <;> omega
      refine ⟨fun i ↦ ?_, ha⟩
      have hi := h i.castSucc
      rw [val_liftLastPerm_castSucc, decRunIndex_liftLastPerm_castSucc] at hi
      split_ifs at hi
      · omega
      · have := decRunIndex_mono π (Fin.le_last i); omega
    · rintro ⟨hπ, ha⟩ k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [liftLastPerm_last, decRunIndex_liftLastPerm_last]; have := hπ (Fin.last m)
        split_ifs <;> omega
      · rw [val_liftLastPerm_castSucc, decRunIndex_liftLastPerm_castSucc]; have := hπ i
        split_ifs <;> omega

/-- Theorem (`mda.tex:2227–2232`): an inversion sequence `α` is a weak descent sequence if and
only if `maxHatPerm α` is dr-subdiagonal. -/
theorem isWeakDescentSeq_iff_isDRSubdiagonal_maxHatPerm {n : ℕ}
    (α : Combinatorics.InversionSequence n) :
    IsWeakDescentSeq (invToNatSeq α) ↔ IsDRSubdiagonal (maxHatPerm α) := by
  induction n with
  | zero =>
    simp only [isWeakDescentSeq_zero_len, true_iff, isDRSubdiagonal_def]; exact fun i ↦ i.elim0
  | succ m ih =>
    have hsnoc := invToNatSeq_snoc_invInit α
    have hperm := liftLastPerm_maxHatPerm α (invInit α) (α (Fin.last m) : ℕ)
      (α (Fin.last m)).isLt hsnoc
    have hwdes : wDesCount (fun i ↦ (maxHatPerm (invInit α) i : ℕ)) =
        wDesCount (invToNatSeq (invInit α)) := by
      have hprop := props_of_hatSet (invInit α) (maxHat_mem_hatSet (invInit α))
      have hseq : endToNatSeq (maxHat (invInit α)) = fun i ↦ (maxHatPerm (invInit α) i : ℕ) :=
        funext fun t ↦ by rw [endToNatSeq_apply, maxHatPerm_apply]
      rw [← hseq, wDesCount_def, wDesCount_def, hprop.2.1]
    rw [hsnoc, isWeakDescentSeq_snocSeq_iff, ih (invInit α), ← hperm,
      isDRSubdiagonal_liftLastPerm_iff, hwdes]

/-- Size-preserving bijection $\mathcal{W}_n \simeq \{\pi \in \mathfrak{S}_n \mid \pi \in
\mathrm{drsub}\}$ realized by `maxHatPerm`. -/
def weakDescentEquivDRSubdiagonal (n : ℕ) :
    WeakDescentSeq n ≃ {π : Equiv.Perm (Fin n) // IsDRSubdiagonal π} :=
  endSeqMaxHatEquiv IsWeakDescentSeq IsDRSubdiagonal (fun h ↦ h.isInversionSeq)
    isWeakDescentSeq_iff_isDRSubdiagonal_maxHatPerm

@[simp, grind =] theorem coe_weakDescentEquivDRSubdiagonal_apply (n : ℕ) (β : WeakDescentSeq n) :
    (weakDescentEquivDRSubdiagonal n β).1 = maxHatPerm β.toInversionSeq := by rfl

theorem card_drSubdiagonal_eq_card_weakDescentSeq (n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin n) // IsDRSubdiagonal π} =
      Fintype.card (WeakDescentSeq n) :=
  Fintype.card_congr (weakDescentEquivDRSubdiagonal n).symm

/-- Label `(a, ℓ)` of a nonempty `0`-ascent sequence in the generating tree `Ω`. -/
def omegaTreeLabel {m : ℕ} (α : DAscentSeq 0 (m + 1)) : ℕ × ℕ :=
  (dAscCount 0 α.toNatSeq, α.toNatSeq (Fin.last m) + 1)
theorem omegaTreeLabel_def {m : ℕ} (α : DAscentSeq 0 (m + 1)) :
    omegaTreeLabel α = (dAscCount 0 α.toNatSeq, α.toNatSeq (Fin.last m) + 1) := by rfl

/-- Label `(w, u)` of a nonempty weak descent sequence in the generating tree `Θ`. -/
def thetaTreeLabel {m : ℕ} (β : WeakDescentSeq (m + 1)) : ℕ × ℕ :=
  (wDesCount β.toNatSeq, β.toNatSeq (Fin.last m) + 1)
theorem thetaTreeLabel_def {m : ℕ} (β : WeakDescentSeq (m + 1)) :
    thetaTreeLabel β = (wDesCount β.toNatSeq, β.toNatSeq (Fin.last m) + 1) := by rfl

theorem omegaTreeLabel_bounds {m : ℕ} (α : DAscentSeq 0 (m + 1)) :
    1 ≤ (omegaTreeLabel α).2 ∧ (omegaTreeLabel α).2 ≤ (omegaTreeLabel α).1 := by
  have hlt := dHatSeq_lt_dAscCount (isDAscentSeq_toNatSeq α) (Fin.last m)
  rw [dHatSeq_last] at hlt; rw [omegaTreeLabel_def]; exact ⟨Nat.succ_pos _, hlt⟩

theorem thetaTreeLabel_bounds {m : ℕ} (β : WeakDescentSeq (m + 1)) :
    1 ≤ (thetaTreeLabel β).2 ∧ (thetaTreeLabel β).2 ≤ (thetaTreeLabel β).1 + 1 := by
  have hle := isWeakDescentSeq_last_le_wDesCount β.isWeakDescentSeq_toNatSeq
  rw [thetaTreeLabel_def]; exact ⟨Nat.succ_pos _, Nat.succ_le_succ hle⟩

/-- Linear bijection `\eqref{genrule}` mapping `Ω`-labels `(a, ℓ)` to `Θ`-labels
`(w, u) = (a - 1, a - ℓ + 1)`. -/
def genTreeLabelEquiv :
    {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1} ≃ {q : ℕ × ℕ // 1 ≤ q.2 ∧ q.2 ≤ q.1 + 1} where
  toFun p := ⟨(p.1.1 - 1, p.1.1 - p.1.2 + 1), by have := p.2; omega⟩
  invFun q := ⟨(q.1.1 + 1, q.1.1 + 2 - q.1.2), by have := q.2; omega⟩
  left_inv p := Subtype.ext (Prod.ext (by have := p.2; dsimp only; omega)
    (by have := p.2; dsimp only; omega))
  right_inv q := Subtype.ext (Prod.ext (by have := q.2; dsimp only; omega)
    (by have := q.2; dsimp only; omega))

@[simp, grind =] theorem genTreeLabelEquiv_apply (p : {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1}) :
    (genTreeLabelEquiv p).1 = (p.1.1 - 1, p.1.1 - p.1.2 + 1) := by rfl

private theorem not_hasFlatStep_snocSeq_iff {m : ℕ} {β : Fin (m + 1) → ℕ} {a : ℕ} :
    ¬ HasFlatStep (snocSeq β a) ↔ ¬ HasFlatStep β ∧ a ≠ β (Fin.last m) := by
  rw [hasFlatStep_def, hasFlatStep_def]; constructor
  · refine fun h ↦ ⟨fun ⟨i, hi, heq⟩ ↦ h ⟨i.castSucc, Nat.lt_succ_of_lt hi, ?_⟩, fun heq ↦ ?_⟩
    · exact (snocSeq_castSucc β a i).trans (heq.trans (snocSeq_castSucc β a ⟨i.val + 1, hi⟩).symm)
    · refine h ⟨(Fin.last m).castSucc, Nat.lt_succ_self _, ?_⟩
      exact (snocSeq_castSucc β a (Fin.last m)).trans (heq.symm.trans (snocSeq_last β a).symm)
  · rintro ⟨hβ, hne⟩ ⟨k, hk, heq⟩
    refine Fin.lastCases (fun hk' _ ↦ absurd hk' (Nat.lt_irrefl _)) (fun i hk' heq' ↦ ?_) k hk heq
    by_cases him : i.val + 1 < m + 1
    · exact hβ ⟨i, him, (snocSeq_castSucc β a i).symm.trans
        (heq'.trans (snocSeq_castSucc β a ⟨i.val + 1, him⟩))⟩
    · have hi : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      have hidx : (⟨i.castSucc.val + 1, hk'⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by simp [hi])
      rw [hidx, hi, snocSeq_castSucc, snocSeq_last] at heq'; exact hne heq'.symm

private theorem primSucc_heq {m : ℕ} {β₁ β₂ : DAscentSeq 0 (m + 1)} (h : β₁ = β₂)
    {h₁ : ¬ HasFlatStep β₁.toNatSeq} {h₂ : ¬ HasFlatStep β₂.toNatSeq}
    {i₁ : Fin (dAscCount 0 (endToNatSeq β₁.1) + 1)}
    {i₂ : Fin (dAscCount 0 (endToNatSeq β₂.1) + 1)}
    {hi₁ : i₁.val ≠ endToNatSeq β₁.1 (Fin.last m)}
    {hi₂ : i₂.val ≠ endToNatSeq β₂.1 (Fin.last m)} (hi : i₁ ≍ i₂) :
    (⟨⟨β₁, h₁⟩, ⟨i₁, hi₁⟩⟩ : Σ α' : {α' : DAscentSeq 0 (m + 1) // ¬ HasFlatStep α'.toNatSeq},
      {i : Fin (dAscCount 0 (endToNatSeq α'.1.1) + 1) //
        i.val ≠ endToNatSeq α'.1.1 (Fin.last m)}) = ⟨⟨β₂, h₂⟩, ⟨i₂, hi₂⟩⟩ := by
  subst h; obtain rfl := eq_of_heq hi; rfl

private def primSuccEquiv (m : ℕ) :
    {α : DAscentSeq 0 (m + 2) // ¬ HasFlatStep α.toNatSeq} ≃
      Σ α' : {α' : DAscentSeq 0 (m + 1) // ¬ HasFlatStep α'.toNatSeq},
        {i : Fin (dAscCount 0 (endToNatSeq α'.1.1) + 1) //
          i.val ≠ endToNatSeq α'.1.1 (Fin.last m)} where
  toFun α :=
    let p := dAscentSeqSuccEquiv 0 (m + 1) α.1
    have hsnoc : α.1.toNatSeq = snocSeq (endToNatSeq p.1.1) p.2.val := by
      rw [DAscentSeq.toNatSeq_def]
      conv_lhs => rw [← snocSeq_initSeq_last (endToNatSeq α.1.1)]
      rw [← endToNatSeq_fst_dAscentSeqSuccEquiv 0 (m + 1) α.1,
        endToNatSeq_apply, ← val_snd_dAscentSeqSuccEquiv 0 (m + 1) α.1]
    have hnot := not_hasFlatStep_snocSeq_iff.mp (hsnoc ▸ α.2)
    ⟨⟨p.1, by dsimp only [p]; rw [DAscentSeq.toNatSeq_def]; exact hnot.1⟩, p.2, hnot.2⟩
  invFun q :=
    ⟨(dAscentSeqSuccEquiv 0 (m + 1)).symm ⟨q.1.1, q.2.1⟩, by
      rw [DAscentSeq.toNatSeq_def, endToNatSeq_dAscentSeqSuccEquiv_symm,
        not_hasFlatStep_snocSeq_iff]
      exact ⟨by simpa only [DAscentSeq.toNatSeq_def] using q.1.2, q.2.2⟩⟩
  left_inv α := Subtype.ext ((dAscentSeqSuccEquiv 0 (m + 1)).left_inv α.1)
  right_inv q := by
    rcases q with ⟨⟨α', hα'⟩, ⟨i, hi⟩⟩
    have hp := (dAscentSeqSuccEquiv 0 (m + 1)).right_inv ⟨α', i⟩
    exact primSucc_heq (Sigma.ext_iff.mp hp).1 (Sigma.ext_iff.mp hp).2

private def primChildEquiv (a w ℓ₀ u₀ : ℕ) (ha : w + 1 = a) (hu : u₀ + ℓ₀ = w) (hℓ : ℓ₀ < a) :
    {i : Fin (a + 1) // i.val ≠ ℓ₀} ≃ Fin (w + 1) where
  toFun i := ⟨if i.1.val < ℓ₀ then w - i.1.val else a - i.1.val, by
    have := i.1.isLt; have := i.2; split_ifs <;> omega⟩
  invFun j := ⟨⟨if j.val ≤ u₀ then a - j.val else w - j.val, by
    have := j.isLt; split_ifs <;> omega⟩, by have := j.isLt; dsimp only; split_ifs <;> omega⟩
  left_inv i := Subtype.ext (Fin.ext (by
    have := i.1.isLt; have := i.2; dsimp only; split_ifs <;> omega))
  right_inv j := Fin.ext (by have := j.isLt; dsimp only; split_ifs <;> omega)

private theorem label_eq_parts {m : ℕ} {α : DAscentSeq 0 (m + 1)} {β : WeakDescentSeq (m + 1)}
    (h : thetaTreeLabel β = (genTreeLabelEquiv ⟨omegaTreeLabel α, omegaTreeLabel_bounds α⟩).1) :
    wDesCount (endToNatSeq β.1) + 1 = dAscCount 0 (endToNatSeq α.1) ∧
      endToNatSeq β.1 (Fin.last m) + endToNatSeq α.1 (Fin.last m) = wDesCount (endToNatSeq β.1) ∧
      endToNatSeq α.1 (Fin.last m) < dAscCount 0 (endToNatSeq α.1) := by
  have hb := omegaTreeLabel_bounds α
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [thetaTreeLabel_def, omegaTreeLabel_def, genTreeLabelEquiv_apply,
    WeakDescentSeq.toNatSeq_def, DAscentSeq.toNatSeq_def] at h1 h2 hb
  omega

private def primStepEquiv (m : ℕ)
    (ih : {α : DAscentSeq 0 (m + 1) // ¬ HasFlatStep α.toNatSeq} ≃ WeakDescentSeq (m + 1))
    (hinv : ∀ α, thetaTreeLabel (ih α) =
      (genTreeLabelEquiv ⟨omegaTreeLabel α.1, omegaTreeLabel_bounds α.1⟩).1) :
    {α : DAscentSeq 0 (m + 2) // ¬ HasFlatStep α.toNatSeq} ≃ WeakDescentSeq (m + 2) :=
  let child (α' : {α' : DAscentSeq 0 (m + 1) // ¬ HasFlatStep α'.toNatSeq}) :=
    have hp := label_eq_parts (hinv α')
    primChildEquiv (dAscCount 0 (endToNatSeq α'.1.1)) (wDesCount (endToNatSeq (ih α').1))
      (endToNatSeq α'.1.1 (Fin.last m)) (endToNatSeq (ih α').1 (Fin.last m)) hp.1 hp.2.1 hp.2.2
  ((primSuccEquiv m).trans (Equiv.sigmaCongr ih child)).trans
    (weakDescentSeqSuccEquiv (m + 1)).symm

private theorem thetaTreeLabel_primStepEquiv (m : ℕ)
    (ih : {α : DAscentSeq 0 (m + 1) // ¬ HasFlatStep α.toNatSeq} ≃ WeakDescentSeq (m + 1))
    (hinv : ∀ α, thetaTreeLabel (ih α) =
      (genTreeLabelEquiv ⟨omegaTreeLabel α.1, omegaTreeLabel_bounds α.1⟩).1)
    (α : {α : DAscentSeq 0 (m + 2) // ¬ HasFlatStep α.toNatSeq}) :
    thetaTreeLabel (primStepEquiv m ih hinv α) =
      (genTreeLabelEquiv ⟨omegaTreeLabel α.1, omegaTreeLabel_bounds α.1⟩).1 := by
  let α' := (primSuccEquiv m α).1; let i := (primSuccEquiv m α).2
  have hα_snoc : α.1.toNatSeq = snocSeq (endToNatSeq α'.1.1) i.1.val := by
    rw [← (dAscentSeqSuccEquiv 0 (m + 1)).symm_apply_apply α.1, DAscentSeq.toNatSeq_def,
      endToNatSeq_dAscentSeqSuccEquiv_symm]; rfl
  obtain ⟨h1, h2, h3⟩ := label_eq_parts (hinv α')
  let jval : ℕ := if i.1.val < endToNatSeq α'.1.1 (Fin.last m)
    then wDesCount (endToNatSeq (ih α').1) - i.1.val
    else dAscCount 0 (endToNatSeq α'.1.1) - i.1.val
  have he_snoc : (primStepEquiv m ih hinv α).toNatSeq =
      snocSeq (endToNatSeq (ih α').1) jval := by
    rw [WeakDescentSeq.toNatSeq_def]
    exact endToNatSeq_weakDescentSeqSuccEquiv_symm (m + 1) ⟨ih α', _⟩
  have hα_last : α.1.toNatSeq (Fin.last (m + 1)) = i.1.val := by rw [hα_snoc, snocSeq_last]
  have he_last : (primStepEquiv m ih hinv α).toNatSeq (Fin.last (m + 1)) = jval := by
    rw [he_snoc, snocSeq_last]
  have hα_asc : dAscCount 0 α.1.toNatSeq = dAscCount 0 (endToNatSeq α'.1.1) +
      if endToNatSeq α'.1.1 (Fin.last m) < i.1.val then 1 else 0 := by
    rw [hα_snoc, dAscCount_snocSeq_succ]; simp only [Nat.add_zero]
  have he_wdes : wDesCount (primStepEquiv m ih hinv α).toNatSeq =
      wDesCount (endToNatSeq (ih α').1) +
        if jval ≤ endToNatSeq (ih α').1 (Fin.last m) then 1 else 0 := by
    rw [he_snoc, wDesCount_snocSeq_succ]
  have hi_lt := i.1.isLt; have hi_ne := i.2
  simp only [thetaTreeLabel_def, omegaTreeLabel_def, genTreeLabelEquiv_apply]; ext <;> dsimp only
  · rw [he_wdes, hα_asc]; dsimp only [α', i, jval] at *; split_ifs <;> omega
  · rw [he_last, hα_asc, hα_last]; dsimp only [α', i, jval] at *; split_ifs <;> omega

private def primToWeakPair : ∀ m : ℕ,
    { e : {α : DAscentSeq 0 (m + 1) // ¬ HasFlatStep α.toNatSeq} ≃ WeakDescentSeq (m + 1) //
      ∀ α, thetaTreeLabel (e α) =
        (genTreeLabelEquiv ⟨omegaTreeLabel α.1, omegaTreeLabel_bounds α.1⟩).1 }
  | 0 =>
    let e : {α : DAscentSeq 0 1 // ¬ HasFlatStep α.toNatSeq} ≃ WeakDescentSeq 1 :=
      { toFun := fun _ ↦ ⟨fun _ ↦ 0, by rw [isWeakDescentSeq_def]; intro i; fin_cases i; simp⟩
        invFun := fun _ ↦ ⟨⟨fun _ ↦ 0, by rw [isDAscentSeq_def]; intro i; fin_cases i; simp⟩,
          not_hasFlatStep_one _⟩
        left_inv := fun α ↦ Subtype.ext (Subtype.ext (funext fun i ↦ Fin.ext (by
          fin_cases i; have h0 := isDAscentSeq_apply_zero (hn := Nat.zero_lt_one) α.1.2
          rw [endToNatSeq_apply] at h0; exact h0.symm)))
        right_inv := fun β ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
          fin_cases i; have h0 := isWeakDescentSeq_apply_zero (hn := Nat.zero_lt_one) β.2
          rw [endToNatSeq_apply] at h0; exact h0.symm)) }
    ⟨e, fun α ↦ by
      have hα0 : α.1.toNatSeq (Fin.last 0) = 0 := by
        rw [DAscentSeq.toNatSeq_apply, ← endToNatSeq_apply]
        exact isDAscentSeq_apply_zero (hn := Nat.zero_lt_one) α.1.2
      have h1 := dAscCount_one 0 α.1.toNatSeq; have h2 := wDesCount_one (e α).toNatSeq
      have h3 : (e α).toNatSeq (Fin.last 0) = 0 := by rw [WeakDescentSeq.toNatSeq_apply]; rfl
      rw [thetaTreeLabel_def, genTreeLabelEquiv_apply]; dsimp only
      rw [omegaTreeLabel_def, hα0, h1, h2, h3]; rfl⟩
  | m + 1 =>
    let ih := primToWeakPair m
    ⟨primStepEquiv m ih.1 ih.2, thetaTreeLabel_primStepEquiv m ih.1 ih.2⟩

/-- Explicit generating-tree isomorphism bijection between primitive `0`-ascent sequences (no flat
steps) and weak descent sequences of length `n`, induced by `\eqref{genrule}` (`Ω ≃ Θ`). -/
def primitiveAscentZeroEquivWeakDescent (n : ℕ) :
    {α : DAscentSeq 0 n // ¬ HasFlatStep α.toNatSeq} ≃ WeakDescentSeq n :=
  match n with
  | 0 =>
    { toFun := fun _ ↦ ⟨Fin.elim0, isWeakDescentSeq_zero_len _⟩
      invFun := fun _ ↦ ⟨⟨Fin.elim0, isDAscentSeq_zero_len 0 _⟩, not_hasFlatStep_zero _⟩
      left_inv := fun _ ↦ Subtype.ext (DAscentSeq.ext (Subsingleton.elim _ _))
      right_inv := fun _ ↦ WeakDescentSeq.ext (Subsingleton.elim _ _) }
  | m + 1 => (primToWeakPair m).1

theorem thetaTreeLabel_primitiveAscentZeroEquivWeakDescent {m : ℕ}
    (α : {α : DAscentSeq 0 (m + 1) // ¬ HasFlatStep α.toNatSeq}) :
    thetaTreeLabel (primitiveAscentZeroEquivWeakDescent (m + 1) α) =
      (genTreeLabelEquiv ⟨omegaTreeLabel α.1, omegaTreeLabel_bounds α.1⟩).1 :=
  (primToWeakPair m).2 α

/-- Corollary (`mda.tex:2323–2328`): the number of weak descent sequences of size `n` equals the
number of primitive `0`-ascent sequences of size `n`. -/
theorem card_weakDescentSeq_eq_card_primitiveAscentZero (n : ℕ) :
    Fintype.card (WeakDescentSeq n) =
      Fintype.card {α : DAscentSeq 0 n // ¬ HasFlatStep α.toNatSeq} :=
  Fintype.card_congr (primitiveAscentZeroEquivWeakDescent n).symm

theorem card_drSubdiagonal_eq_card_primitiveAscentZero (n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin n) // IsDRSubdiagonal π} =
      Fintype.card {α : DAscentSeq 0 n // ¬ HasFlatStep α.toNatSeq} :=
  (card_drSubdiagonal_eq_card_weakDescentSeq n).trans
    (card_weakDescentSeq_eq_card_primitiveAscentZero n)

end Papers.arxiv_2406_12610
