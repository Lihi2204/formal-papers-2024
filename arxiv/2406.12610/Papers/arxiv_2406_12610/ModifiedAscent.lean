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

public import PaperLib.Combinatorics.PermutationPattern.CayleyPerm
public import Papers.arxiv_2406_12610.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic

/-!
# Modified Difference Ascent Sequences and Injectivity of the $d$-Hat Map

This module formalizes Section 3, Section 4.1, and the classical $d = 0$ characterizations from
Section 2 of Giulio Cerbai, Anders Claesson, and Bruce E. Sagan, *Modified difference ascent
sequences and Fishburn structures*, `arXiv:2406.12610`
(`mda.tex`, lines 970–1027 and 1160–1665), under standard Lean
axioms.

## Main declarations

- `dHatSeq_castSucc_last`, `dHatSeq_last_two`, `dHat_last_two`: explicit formula for the last two
  entries of a $d$-hat sequence.
- `dHatSeq_lt_dAscCount`, `exists_dHatSeq_eq_of_lt_dAscCount`, `dHat`, `nub_dHat`, `maxVal_dHat`:
  Cayley permutation structure of $\hat{\phantom{a}}_d(\alpha)$ with
  $\mathrm{nub}(\hat{\alpha}) = \mathrm{Asc}_d(\alpha)$ and
  $\max(\hat{\alpha}) = \mathrm{asc}_d(\alpha)$.
- `IsModDAscentSeq`, `ModDAscentSeq`, `IsRecModDAscentSeq`,
  `isModDAscentSeq_iff_isRecModDAscentSeq`: carrier $\hat{\mathcal{A}}_{d, n}$ of modified
  $d$-ascent sequences and its standalone recursive characterization.
- `dAscSet_liftGe_subset`, `dAscSet_zero_liftGe`, `dAscSet_zero_dHatSeq`, `dAscSet_dHat_subset`,
  `dAscSet_subset_nub_of_isModDAscentSeq`: behavior of $d$-ascent and $0$-ascent sets under
  threshold lifting and the $d$-hat map.
- `IsRecModAscentZero`, `isRecModAscentZero_iff_isModDAscentSeq_zero`,
  `isModDAscentSeq_zero_iff_dAscSet_eq_nub`, `ContainsAscNotNubMesh`, `AvoidsAscNotNubMesh`,
  `ContainsNubNotAscMesh`, `AvoidsNubNotAscMesh`, `isModDAscentSeq_zero_iff_avoidsMesh`:
  recursive, ascent-equals-nub, and Cayley-mesh pattern characterizations of $\hat{\mathcal{A}}_0$.
- `dmin`, `isDAscentSeq_inv_iff_dmin_le`, `invToDAscentSeq`, `hatSet`, `dmin_le`,
  `dHat_inv_eq_of_sub_le`, `hatSet_eq_image_Icc`, `finite_hatSet`, `eq_of_dHatSeq_eq`,
  `eq_of_hatSet_inter_nonempty`, `pairwiseDisjoint_hatSet`, `dHat_injective`, `dHatEquiv`:
  minimal $d$-ascent parameter $\mathrm{dmin}(\alpha)$, finite pairwise-disjoint hat sets
  $H(\alpha)$, injectivity of $\hat{\phantom{a}}_d$, and bijection
  $\mathcal{A}_{d, n} \simeq \hat{\mathcal{A}}_{d, n}$.

## Source correspondence

- `mda.tex`:
  - `\eqref{eq_modasc_char}` & Cayley-mesh characterization (`lines 972–1026`):
    `isModDAscentSeq_zero_iff_dAscSet_eq_nub`, `AvoidsAscNotNubMesh`, `AvoidsNubNotAscMesh`,
    `isModDAscentSeq_zero_iff_avoidsMesh`, `not_all_modDAscentSeq_zero_isInversionSeq`.
  - `\label{final}` (`lines 1227–1250`): `dHatSeq_castSucc_last`, `dHatSeq_last_two`,
    `dHat_last_two`.
  - `\label{def_rec_modasc}` & `\eqref{eq_asc0_pres}` (`lines 1259–1299`):
    `dAscSet_zero_dHatSeq`, `dAscSet_zero_dHat`, `IsRecModAscentZero`,
    `isRecModAscentZero_iff_isModDAscentSeq_zero`, `exists_dAscSet_dHat_ne`.
  - `\label{dhat_is_cayley}` (`lines 1303–1364`): `dHatSeq_lt_dAscCount`,
    `exists_dHatSeq_eq_of_lt_dAscCount`, `dHat`, `nub_dHat`, `maxVal_dHat`.
  - `\label{def_rec_dinv}` & closing remark (`lines 1387–1424`): `IsRecModDAscentSeq`,
    `isModDAscentSeq_iff_isRecModDAscentSeq`, `not_isModDAscentSeq_zero_subset_one_two`.
  - `\label{dasc_beplus}`, `\label{dasc_cont_nub}` (`lines 1450–1526`):
    `dAscSet_liftGe_subset`, `dAscSet_zero_liftGe`, `dAscSet_dHat_subset`,
    `dAscSet_subset_nub_of_isModDAscentSeq`.
  - `\label{size_of_H}`, `\label{dhat_is_bij}`
    (`lines 1535–1664`): `dmin`, `hatSet`, `dmin_le`, `dHatSeq_inv_eq_of_sub_le`,
    `dHat_inv_eq_of_sub_le`, `hatSet_eq_image_Icc`, `finite_hatSet`,
    `eq_of_hatSet_inter_nonempty`, `pairwiseDisjoint_hatSet`, `dHat_injective`, `dHatEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12610

open Combinatorics Function

/-! ### Last two entries of the $d$-hat sequence -/

/-- Explicit formula for the penultimate entry of `dHatSeq d α` on a sequence of length `m + 2`:
it is incremented by `1` if and only if the final step is a `d`-ascent and a weak descent. -/
theorem dHatSeq_castSucc_last (d : ℕ) {m : ℕ} (α : Fin (m + 2) → ℕ) :
    dHatSeq d α (Fin.last m).castSucc =
      if α (Fin.last m).castSucc < α (Fin.last (m + 1)) + d ∧
          α (Fin.last (m + 1)) ≤ α (Fin.last m).castSucc then
        α (Fin.last m).castSucc + 1
      else α (Fin.last m).castSucc := by
  conv_lhs => rw [← snocSeq_initSeq_last α]
  rw [dHatSeq_snocSeq_succ]
  have hinit : initSeq α (Fin.last m) = α (Fin.last m).castSucc := initSeq_apply α (Fin.last m)
  have hlast : dHatSeq d (initSeq α) (Fin.last m) = α (Fin.last m).castSucc := by
    rw [dHatSeq_last, hinit]
  split_ifs with h₁ h₂ h₃
  · rw [snocSeq_castSucc, liftGe_apply, hlast]
    have hle := h₂.2
    split_ifs; omega
  · rw [snocSeq_castSucc, liftGe_apply, hlast]
    rw [hinit] at h₁
    have hnotle : ¬ α (Fin.last (m + 1)) ≤ α (Fin.last m).castSucc := fun hle ↦ h₂ ⟨h₁, hle⟩
    split_ifs; omega
  · rw [hinit] at h₁; exact absurd h₃.1 h₁
  · rw [snocSeq_castSucc, hlast]

/-- Explicit pair formula for the last two entries of `dHatSeq d α` on a sequence of length
`m + 2`. -/
theorem dHatSeq_last_two (d : ℕ) {m : ℕ} (α : Fin (m + 2) → ℕ) :
    (dHatSeq d α (Fin.last m).castSucc, dHatSeq d α (Fin.last (m + 1))) =
      if α (Fin.last m).castSucc < α (Fin.last (m + 1)) + d ∧
          α (Fin.last (m + 1)) ≤ α (Fin.last m).castSucc then
        (α (Fin.last m).castSucc + 1, α (Fin.last (m + 1)))
      else (α (Fin.last m).castSucc, α (Fin.last (m + 1))) := by
  rw [dHatSeq_castSucc_last, dHatSeq_last]; split_ifs <;> rfl

/-! ### Cayley permutation structure of $\hat{\phantom{a}}_d(\alpha)$ -/

private theorem liftGe_eq_iff {a n : ℕ} {β : Fin n → ℕ} {i j : Fin n} :
    liftGe a β i = liftGe a β j ↔ β i = β j := by
  simp only [le_antisymm_iff, liftGe_le_iff]

/-- The `toNatSeq` projection of `α : DAscentSeq d n` satisfies `IsDAscentSeq d`. -/
theorem isDAscentSeq_toNatSeq {d n : ℕ} (α : DAscentSeq d n) :
    IsDAscentSeq d α.toNatSeq := by
  rw [DAscentSeq.toNatSeq_def]; exact α.2

/-- Every coordinate of `dHatSeq d α` on a `d`-ascent sequence `α` is strictly bounded above by
`dAscCount d α`. -/
theorem dHatSeq_lt_dAscCount {d n : ℕ} {α : Fin n → ℕ} (hα : IsDAscentSeq d α) (i : Fin n) :
    dHatSeq d α i < dAscCount d α := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    rcases m with _ | k
    · fin_cases i
      have h0 : α 0 = 0 := isDAscentSeq_apply_zero (hn := Nat.zero_lt_one) hα
      have hsnoc : dHatSeq d α = α := by
        conv_lhs => rw [← snocSeq_initSeq_last α]
        rw [dHatSeq_snocSeq_zero, snocSeq_initSeq_last]
      rw [hsnoc, dAscCount_one]; change α 0 < 1; omega
    · have hsnoc := snocSeq_initSeq_last α
      rcases isDAscentSeq_snocSeq_iff.mp (hsnoc.symm ▸ hα) with ⟨hβ, ha⟩
      rw [← hsnoc, dHatSeq_snocSeq_succ, dAscCount_snocSeq_succ]
      split_ifs with hlt
      · refine Fin.lastCases (by rw [snocSeq_last]; omega) (fun j ↦ ?_) i
        rw [snocSeq_castSucc, liftGe_apply]; have hj := ih hβ j; split_ifs <;> omega
      · refine Fin.lastCases ?_ (fun j ↦ by rw [snocSeq_castSucc]; exact ih hβ j) i
        rw [snocSeq_last]
        have hb : initSeq α (Fin.last k) < dAscCount d (initSeq α) := by
          rw [← dHatSeq_last d (initSeq α)]; exact ih hβ (Fin.last k)
        omega

/-- Every natural number `k < dAscCount d α` is attained by `dHatSeq d α` when `α` is a
`d`-ascent sequence. -/
theorem exists_dHatSeq_eq_of_lt_dAscCount {d n : ℕ} {α : Fin n → ℕ} (hα : IsDAscentSeq d α)
    {k : ℕ} (hk : k < dAscCount d α) : ∃ i : Fin n, dHatSeq d α i = k := by
  induction n generalizing k with
  | zero => rw [dAscCount_zero] at hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rcases m with _ | r
    · rw [dAscCount_one] at hk
      have h0 : α 0 = 0 := isDAscentSeq_apply_zero (hn := Nat.zero_lt_one) hα
      have hsnoc : dHatSeq d α = α := by
        conv_lhs => rw [← snocSeq_initSeq_last α]
        rw [dHatSeq_snocSeq_zero, snocSeq_initSeq_last]
      exact ⟨0, by rw [hsnoc]; omega⟩
    · have hsnoc := snocSeq_initSeq_last α
      rcases isDAscentSeq_snocSeq_iff.mp (hsnoc.symm ▸ hα) with ⟨hβ, ha⟩
      set a := α (Fin.last (r + 1))
      rw [← hsnoc, dAscCount_snocSeq_succ] at hk
      rw [← hsnoc, dHatSeq_snocSeq_succ]
      split_ifs with hlt
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hk
        rcases lt_trichotomy k a with hka | rfl | hak
        · rcases ih hβ (Nat.lt_of_lt_of_le hka ha) with ⟨j, hj⟩
          exact ⟨j.castSucc, by rw [snocSeq_castSucc, liftGe_apply, hj]; split_ifs <;> omega⟩
        · exact ⟨Fin.last (r + 1), snocSeq_last _ _⟩
        · rcases ih hβ (by omega : k - 1 < dAscCount d (initSeq α)) with ⟨j, hj⟩
          exact ⟨j.castSucc, by rw [snocSeq_castSucc, liftGe_apply, hj]; split_ifs <;> omega⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)] at hk
        rcases ih hβ hk with ⟨j, hj⟩
        exact ⟨j.castSucc, by rw [snocSeq_castSucc, hj]⟩

private theorem leftmost_dHatSeq_iff_mem_dAscSet {d n : ℕ} {α : Fin n → ℕ}
    (hα : IsDAscentSeq d α) (i : Fin n) :
    (∀ j : Fin n, j < i → dHatSeq d α j ≠ dHatSeq d α i) ↔ i ∈ dAscSet d α := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    rcases m with _ | r
    · fin_cases i; simp [dAscSet_one_len]
    · have hsnoc := snocSeq_initSeq_last α
      rcases isDAscentSeq_snocSeq_iff.mp (hsnoc.symm ▸ hα) with ⟨hβ, _⟩
      set β := initSeq α
      set a := α (Fin.last (r + 1))
      rw [← hsnoc, dHatSeq_snocSeq_succ, dAscSet_snocSeq_succ]
      split_ifs with hlt
      · refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · simp only [snocSeq_last, Finset.mem_insert_self, iff_true]
          intro j hj
          rcases Fin.exists_castSucc_eq.mpr (ne_of_lt hj) with ⟨j', rfl⟩
          rw [snocSeq_castSucc]; exact liftGe_ne a (dHatSeq d β) j'
        · have hmem : k.castSucc ∈ insert (Fin.last (r + 1)) ((dAscSet d β).map Fin.castSuccEmb) ↔
              k ∈ dAscSet d β := by simp [Fin.castSucc_ne_last]
          rw [hmem, ← ih hβ k]
          refine ⟨fun h j' hj' ↦ ?_, fun h j hj ↦ ?_⟩
          · simpa only [snocSeq_castSucc, ne_eq, liftGe_eq_iff] using
              h j'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj')
          · rcases Fin.exists_castSucc_eq.mpr
              (ne_of_lt (hj.trans (Fin.castSucc_lt_last k))) with ⟨j', rfl⟩
            simp only [snocSeq_castSucc, ne_eq, liftGe_eq_iff]
            exact h j' (Fin.castSucc_lt_castSucc_iff.mp hj)
      · refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · have hnotMem : Fin.last (r + 1) ∉ (dAscSet d β).map Fin.castSuccEmb := by
            simp [Fin.castSucc_ne_last]
          simp only [snocSeq_last, hnotMem, iff_false, not_forall, Classical.not_not]
          have hb : β (Fin.last r) < dAscCount d β := by
            rw [← dHatSeq_last d β]; exact dHatSeq_lt_dAscCount hβ (Fin.last r)
          rcases exists_dHatSeq_eq_of_lt_dAscCount hβ (by omega : a < dAscCount d β) with ⟨j', hj'⟩
          exact ⟨j'.castSucc, Fin.castSucc_lt_last j', by rw [snocSeq_castSucc, hj']⟩
        · have hmem : k.castSucc ∈ (dAscSet d β).map Fin.castSuccEmb ↔ k ∈ dAscSet d β := by simp
          rw [hmem, ← ih hβ k]
          refine ⟨fun h j' hj' ↦ ?_, fun h j hj ↦ ?_⟩
          · simpa only [snocSeq_castSucc] using h j'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj')
          · rcases Fin.exists_castSucc_eq.mpr
              (ne_of_lt (hj.trans (Fin.castSucc_lt_last k))) with ⟨j', rfl⟩
            simpa only [snocSeq_castSucc] using h j' (Fin.castSucc_lt_castSucc_iff.mp hj)

/-- The `d`-hat operator $\hat{\phantom{a}}_d : \mathcal{A}_{d, n} \to \mathrm{Cay}_n$ sending a
`d`-ascent sequence `α` to its modified `d`-ascent Cayley permutation. -/
def dHat (d : ℕ) {n : ℕ} (α : DAscentSeq d n) : Combinatorics.CayleyPerm n :=
  CayleyPerm.ofNatFun (dHatSeq d α.toNatSeq)
    (fun i ↦ (dHatSeq_lt_dAscCount (isDAscentSeq_toNatSeq α) i).trans_le
      (dAscCount_le d α.toNatSeq))
    (fun _ _ hkm ⟨i, hi⟩ ↦
      exists_dHatSeq_eq_of_lt_dAscCount (isDAscentSeq_toNatSeq α)
        (Nat.lt_of_le_of_lt hkm (hi ▸ dHatSeq_lt_dAscCount (isDAscentSeq_toNatSeq α) i)))

theorem dHat_def (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    dHat d α = CayleyPerm.ofNatFun (dHatSeq d α.toNatSeq)
      (fun i ↦ (dHatSeq_lt_dAscCount (isDAscentSeq_toNatSeq α) i).trans_le
        (dAscCount_le d α.toNatSeq))
      (fun _ _ hkm ⟨i, hi⟩ ↦
        exists_dHatSeq_eq_of_lt_dAscCount (isDAscentSeq_toNatSeq α)
          (Nat.lt_of_le_of_lt hkm (hi ▸ dHatSeq_lt_dAscCount (isDAscentSeq_toNatSeq α) i))) := by
  rfl

@[simp, grind =] theorem val_dHat_apply (d : ℕ) {n : ℕ} (α : DAscentSeq d n) (i : Fin n) :
    (dHat d α i : ℕ) = dHatSeq d α.toNatSeq i := by
  rw [dHat_def, CayleyPerm.val_ofNatFun_apply]

@[simp, grind =] theorem endToNatSeq_dHat (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    endToNatSeq (dHat d α) = dHatSeq d α.toNatSeq := by
  funext i; rw [endToNatSeq_apply, val_dHat_apply]

/-- Explicit pair formula for the last two natural-number entries of `dHat d α` on
`α : DAscentSeq d (m + 2)`. -/
theorem dHat_last_two (d : ℕ) {m : ℕ} (α : DAscentSeq d (m + 2)) :
    ((dHat d α (Fin.last m).castSucc : ℕ), (dHat d α (Fin.last (m + 1)) : ℕ)) =
      if α.toNatSeq (Fin.last m).castSucc < α.toNatSeq (Fin.last (m + 1)) + d ∧
          α.toNatSeq (Fin.last (m + 1)) ≤ α.toNatSeq (Fin.last m).castSucc then
        (α.toNatSeq (Fin.last m).castSucc + 1, α.toNatSeq (Fin.last (m + 1)))
      else (α.toNatSeq (Fin.last m).castSucc, α.toNatSeq (Fin.last (m + 1))) := by
  rw [val_dHat_apply, val_dHat_apply]; exact dHatSeq_last_two d α.toNatSeq

/-- The leftmost-copy index set `nub` of `dHat d α` equals the `d`-ascent set `dAscSet d` of `α`. -/
@[simp, grind =] theorem nub_dHat (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    (dHat d α).nub = dAscSet d α.toNatSeq := by
  ext i
  rw [CayleyPerm.mem_nub_iff, ← leftmost_dHatSeq_iff_mem_dAscSet (isDAscentSeq_toNatSeq α) i]
  simp only [Fin.ext_iff, val_dHat_apply, ne_eq]

/-- The distinct-value count `maxVal` of `dHat d α` equals the `d`-ascent count `dAscCount d` of
`α`. -/
@[simp, grind =] theorem maxVal_dHat (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    (dHat d α).maxVal = dAscCount d α.toNatSeq := by
  rw [← CayleyPerm.card_nub, nub_dHat, dAscCount_def]

/-! ### Modified $d$-ascent sequences and recursive characterizations -/

/-- Predicate stating that a Cayley permutation `γ` is a modified `d`-ascent sequence, i.e. lies
in the image of `dHat d`. -/
def IsModDAscentSeq (d : ℕ) {n : ℕ} (γ : Combinatorics.CayleyPerm n) : Prop :=
  ∃ α : DAscentSeq d n, dHat d α = γ

theorem isModDAscentSeq_def (d : ℕ) {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    IsModDAscentSeq d γ ↔ ∃ α : DAscentSeq d n, dHat d α = γ := by rfl

@[simp, grind =] theorem isModDAscentSeq_iff {d n : ℕ} {γ : Combinatorics.CayleyPerm n} :
    IsModDAscentSeq d γ ↔ ∃ α : DAscentSeq d n, dHat d α = γ := by rfl

theorem isModDAscentSeq_dHat (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    IsModDAscentSeq d (dHat d α) := ⟨α, rfl⟩

/-- Computable decidability of `IsModDAscentSeq d`. -/
instance instDecidablePredIsModDAscentSeq (d : ℕ) {n : ℕ} :
    DecidablePred (IsModDAscentSeq d (n := n)) :=
  fun γ ↦ decidable_of_iff (∃ α : DAscentSeq d n, dHat d α = γ) isModDAscentSeq_iff.symm

/-- The carrier $\hat{\mathcal{A}}_{d, n}$ of modified `d`-ascent sequences of length `n`. -/
@[expose] def ModDAscentSeq (d n : ℕ) : Type :=
  {γ : Combinatorics.CayleyPerm n // IsModDAscentSeq d γ}

/-- Finite enumeration of `ModDAscentSeq d n`. -/
instance instFintypeModDAscentSeq (d n : ℕ) : Fintype (ModDAscentSeq d n) :=
  inferInstanceAs (Fintype {γ : Combinatorics.CayleyPerm n // IsModDAscentSeq d γ})

/-- Computable decidable equality on `ModDAscentSeq d n`. -/
instance instDecidableEqModDAscentSeq (d n : ℕ) : DecidableEq (ModDAscentSeq d n) :=
  inferInstanceAs (DecidableEq {γ : Combinatorics.CayleyPerm n // IsModDAscentSeq d γ})

namespace ModDAscentSeq

/-- Underlying Cayley permutation of `γ : ModDAscentSeq d n`. -/
def toCayleyPerm {d n : ℕ} (γ : ModDAscentSeq d n) : Combinatorics.CayleyPerm n := γ.1

theorem toCayleyPerm_def {d n : ℕ} (γ : ModDAscentSeq d n) : γ.toCayleyPerm = γ.1 := by rfl

@[simp, grind =] theorem coe_toCayleyPerm {d n : ℕ} (γ : ModDAscentSeq d n) (i : Fin n) :
    γ.toCayleyPerm i = γ.1 i := by rfl

/-- Extensionality of `ModDAscentSeq d n` via its underlying Cayley permutation. -/
@[ext] theorem ext {d n : ℕ} {γ₁ γ₂ : ModDAscentSeq d n} (h : γ₁.1 = γ₂.1) : γ₁ = γ₂ :=
  Subtype.ext h

end ModDAscentSeq

/-- Standalone recursive characterization of modified `d`-ascent sequences on `CayleyPerm n`,
defined directly via `maxVal` and `liftGe` without constructing `DAscentSeq` first. -/
def IsRecModDAscentSeq (d : ℕ) : ∀ {n : ℕ}, Combinatorics.CayleyPerm n → Prop
  | 0, _ => True
  | 1, γ => ∀ i : Fin 1, (γ i : ℕ) = 0
  | m + 2, γ =>
    ∃ β : Combinatorics.CayleyPerm (m + 1), IsRecModDAscentSeq d β ∧
      let b := (β (Fin.last m) : ℕ)
      let a := (γ (Fin.last (m + 1)) : ℕ)
      (a + d ≤ b ∧ endToNatSeq γ = snocSeq (endToNatSeq β) a) ∨
        (b < a + d ∧ a ≤ β.maxVal ∧ endToNatSeq γ = snocSeq (liftGe a (endToNatSeq β)) a)

@[simp] theorem isRecModDAscentSeq_zero_len (d : ℕ) (γ : Combinatorics.CayleyPerm 0) :
    IsRecModDAscentSeq d γ := trivial

@[simp, grind =] theorem isRecModDAscentSeq_one_len (d : ℕ) (γ : Combinatorics.CayleyPerm 1) :
    IsRecModDAscentSeq d γ ↔ ∀ i : Fin 1, (γ i : ℕ) = 0 := by rfl

theorem isRecModDAscentSeq_succ_succ (d : ℕ) {m : ℕ} (γ : Combinatorics.CayleyPerm (m + 2)) :
    IsRecModDAscentSeq d γ ↔
      ∃ β : Combinatorics.CayleyPerm (m + 1), IsRecModDAscentSeq d β ∧
        let b := (β (Fin.last m) : ℕ)
        let a := (γ (Fin.last (m + 1)) : ℕ)
        (a + d ≤ b ∧ endToNatSeq γ = snocSeq (endToNatSeq β) a) ∨
          (b < a + d ∧ a ≤ β.maxVal ∧ endToNatSeq γ = snocSeq (liftGe a (endToNatSeq β)) a) := by
  rfl

/-- Equivalence between `IsModDAscentSeq d` and the standalone recursive definition
`IsRecModDAscentSeq d`. -/
theorem isModDAscentSeq_iff_isRecModDAscentSeq (d : ℕ) {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    IsModDAscentSeq d γ ↔ IsRecModDAscentSeq d γ := by
  induction n with
  | zero =>
    simp only [isRecModDAscentSeq_zero_len, iff_true, isModDAscentSeq_iff]
    exact ⟨⟨Fin.elim0, isDAscentSeq_zero_len d _⟩, CayleyPerm.ext_apply fun i ↦ i.elim0⟩
  | succ m ih =>
    rcases m with _ | r
    · refine ⟨fun _ ↦ (isRecModDAscentSeq_one_len d γ).mpr fun i ↦ ?_, fun h ↦ ?_⟩
      · have hlt := γ.val_apply_lt_maxVal i; rw [CayleyPerm.maxVal_one] at hlt; omega
      · rw [isRecModDAscentSeq_one_len] at h
        let α₁ : DAscentSeq d 1 := ⟨fun _ ↦ 0, by rw [isDAscentSeq_def]; intro i; fin_cases i; simp⟩
        refine ⟨α₁, CayleyPerm.ext_apply fun i ↦ Fin.ext ?_⟩
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        have hsnoc : dHatSeq d α₁.toNatSeq = α₁.toNatSeq := by
          conv_lhs => rw [← snocSeq_initSeq_last α₁.toNatSeq]
          rw [dHatSeq_snocSeq_zero, snocSeq_initSeq_last]
        rw [val_dHat_apply, hsnoc, DAscentSeq.toNatSeq_apply, h 0]; rfl
    · rw [isRecModDAscentSeq_succ_succ]
      constructor
      · rintro ⟨α, rfl⟩
        set p := dAscentSeqSuccEquiv d (r + 1) α
        let β₀ : DAscentSeq d (r + 1) := p.1
        let a : ℕ := p.2.val
        have hα_snoc : α.toNatSeq = snocSeq β₀.toNatSeq a := by
          rw [DAscentSeq.toNatSeq_def, DAscentSeq.toNatSeq_def]
          have hp := congrArg (fun x : DAscentSeq d (r + 2) ↦ endToNatSeq x.1)
            ((dAscentSeqSuccEquiv d (r + 1)).symm_apply_apply α)
          simpa only [endToNatSeq_dAscentSeqSuccEquiv_symm] using hp.symm
        have ha_le : a ≤ dAscCount d β₀.toNatSeq := by
          rw [DAscentSeq.toNatSeq_def]; exact Nat.le_of_lt_succ p.2.isLt
        refine ⟨dHat d β₀, (ih (dHat d β₀)).mp (isModDAscentSeq_dHat d β₀), ?_⟩
        have hb_eq : (dHat d β₀ (Fin.last r) : ℕ) = β₀.toNatSeq (Fin.last r) := by
          rw [val_dHat_apply, dHatSeq_last]
        have ha_eq : (dHat d α (Fin.last (r + 1)) : ℕ) = a := by
          rw [val_dHat_apply, hα_snoc, dHatSeq_last, snocSeq_last]
        have hseq : endToNatSeq (dHat d α) = dHatSeq d (snocSeq β₀.toNatSeq a) := by
          rw [endToNatSeq_dHat, hα_snoc]
        rw [dHatSeq_snocSeq_succ] at hseq
        dsimp only; rw [hb_eq, ha_eq, maxVal_dHat]
        split_ifs at hseq with hlt
        · exact Or.inr ⟨hlt, ha_le, by rw [hseq, endToNatSeq_dHat]⟩
        · exact Or.inl ⟨by omega, by rw [hseq, endToNatSeq_dHat]⟩
      · rintro ⟨β, hrec, hcases⟩
        rcases (ih β).mpr hrec with ⟨β₀, rfl⟩
        set b := (dHat d β₀ (Fin.last r) : ℕ)
        set a := (γ (Fin.last (r + 1)) : ℕ)
        have hb_eq : b = β₀.toNatSeq (Fin.last r) := by
          dsimp only [b]; rw [val_dHat_apply, dHatSeq_last]
        have hmax : (dHat d β₀).maxVal = dAscCount d β₀.toNatSeq := maxVal_dHat d β₀
        have ha_lt : a < dAscCount d (endToNatSeq β₀.1) + 1 := by
          rw [← DAscentSeq.toNatSeq_def]
          rcases hcases with ⟨hle, _⟩ | ⟨_, hle, _⟩
          · have hlt_max : b < (dHat d β₀).maxVal := (dHat d β₀).val_apply_lt_maxVal (Fin.last r)
            omega
          · omega
        let α : DAscentSeq d (r + 2) := (dAscentSeqSuccEquiv d (r + 1)).symm ⟨β₀, ⟨a, ha_lt⟩⟩
        have hα_seq : α.toNatSeq = snocSeq β₀.toNatSeq a := by
          rw [DAscentSeq.toNatSeq_def, DAscentSeq.toNatSeq_def,
            endToNatSeq_dAscentSeqSuccEquiv_symm]
        refine ⟨α, CayleyPerm.ext_apply fun i ↦ Fin.ext ?_⟩
        have hgoal : endToNatSeq (dHat d α) = endToNatSeq γ := by
          rw [endToNatSeq_dHat, hα_seq, dHatSeq_snocSeq_succ, ← hb_eq, ← endToNatSeq_dHat]
          rcases hcases with ⟨hle, hγ⟩ | ⟨hlt, _, hγ⟩
          · rw [ite_eq_right_iff.mpr (by omega)]
            exact hγ.symm
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
            exact hγ.symm
        simpa only [endToNatSeq_apply] using congrFun hgoal i

/-- For `n = 2`, the modified `0`-ascent sequences are not contained in the modified `1`-ascent
sequences ($\hat{\mathcal{A}}_{0, 2} \not\subseteq \hat{\mathcal{A}}_{1, 2}$, witnessed by `11`). -/
theorem not_isModDAscentSeq_zero_subset_one_two :
    ¬ ({γ : Combinatorics.CayleyPerm 2 | IsModDAscentSeq 0 γ} ⊆
        {γ : Combinatorics.CayleyPerm 2 | IsModDAscentSeq 1 γ}) := by
  intro hsub
  let β₁ : Combinatorics.CayleyPerm 1 :=
    CayleyPerm.ofNatFun (fun _ ↦ 0) (fun _ ↦ Nat.zero_lt_one) (fun _ _ _ ⟨_, hi⟩ ↦ ⟨0, by omega⟩)
  let γ₀ : Combinatorics.CayleyPerm 2 :=
    CayleyPerm.ofNatFun (fun _ ↦ 0) (fun _ ↦ by decide) (fun _ _ _ ⟨_, hi⟩ ↦ ⟨0, by omega⟩)
  have h0 : IsModDAscentSeq 0 γ₀ := by
    rw [isModDAscentSeq_iff_isRecModDAscentSeq, isRecModDAscentSeq_succ_succ]
    refine ⟨β₁, (isRecModDAscentSeq_one_len 0 β₁).mpr fun _ ↦ rfl, Or.inl ⟨le_rfl, ?_⟩⟩
    exact funext (Fin.lastCases
      (by rw [endToNatSeq_apply, snocSeq_last])
      (fun j ↦ by
        rw [snocSeq_castSucc, endToNatSeq_apply, endToNatSeq_apply]; rfl))
  have h1 := (isModDAscentSeq_iff_isRecModDAscentSeq 1 γ₀).mp (hsub h0)
  rw [isRecModDAscentSeq_succ_succ] at h1
  rcases h1 with ⟨β, hβ, hcases⟩
  have hβ0 : (β (Fin.last 0) : ℕ) = 0 := (isRecModDAscentSeq_one_len 1 β).mp hβ (Fin.last 0)
  have hγ1 : (γ₀ (Fin.last 1) : ℕ) = 0 := rfl
  dsimp only at hcases; rw [hβ0, hγ1] at hcases
  rcases hcases with ⟨hle, _⟩ | ⟨_, _, hseq⟩
  · omega
  · have h0' := congrFun hseq (Fin.last 0).castSucc
    simp only [endToNatSeq_apply, snocSeq_castSucc, liftGe_apply, hβ0] at h0'
    have hγ0 : (γ₀ (Fin.last 0).castSucc : ℕ) = 0 := rfl
    rw [hγ0] at h0'; split_ifs at h0'; omega

/-! ### Threshold-lifting inclusions, $0$-ascent preservation, and classical characterizations -/

/-- Incrementing entries `≥ a` via `liftGe a` never creates new `d`-ascents:
$\mathrm{Asc}_d(\beta^+) \subseteq \mathrm{Asc}_d(\beta)$. -/
theorem dAscSet_liftGe_subset (d a : ℕ) {n : ℕ} (β : Fin n → ℕ) :
    dAscSet d (liftGe a β) ⊆ dAscSet d β := by
  intro i hi
  rcases n with _ | m
  · exact i.elim0
  · revert hi
    refine Fin.cases (fun _ ↦ mem_dAscSet_iff.mpr (isDAscentAt_zero d β)) (fun j hj ↦ ?_) i
    rw [mem_dAscSet_iff, isDAscentAt_succ] at hj ⊢
    simp only [liftGe_apply] at hj
    split_ifs at hj <;> omega

/-- Incrementing entries `≥ a` via `liftGe a` preserves the `0`-ascent set exactly:
$\mathrm{Asc}_0(\beta^+) = \mathrm{Asc}_0(\beta)$. -/
@[simp] theorem dAscSet_zero_liftGe (a : ℕ) {n : ℕ} (β : Fin n → ℕ) :
    dAscSet 0 (liftGe a β) = dAscSet 0 β := by
  ext i
  rcases n with _ | m
  · exact i.elim0
  · refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [mem_dAscSet_iff, mem_dAscSet_iff, isDAscentAt_zero_d_succ, isDAscentAt_zero_d_succ,
      liftGe_lt_iff]

/-- The `0`-ascent set of `dHatSeq d α` equals the `0`-ascent set of `α` for every `d` and `α`. -/
@[simp] theorem dAscSet_zero_dHatSeq (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    dAscSet 0 (dHatSeq d α) = dAscSet 0 α := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | r
    · simp
    · conv_lhs => rw [← snocSeq_initSeq_last α]
      conv_rhs => rw [← snocSeq_initSeq_last α]
      set β := initSeq α
      set a := α (Fin.last (r + 1))
      rw [dHatSeq_snocSeq_succ]
      split_ifs with hlt
      · rw [dAscSet_snocSeq_succ, dAscSet_snocSeq_succ, dAscSet_zero_liftGe, ih β, liftGe_apply,
          dHatSeq_last]
        split_ifs <;> first | rfl | omega
      · rw [dAscSet_snocSeq_succ, dAscSet_snocSeq_succ, ih β, dHatSeq_last]

/-- The `0`-ascent set of `dHat d α` equals the `0`-ascent set of `α`. -/
theorem dAscSet_zero_dHat (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    dAscSet 0 (endToNatSeq (dHat d α)) = dAscSet 0 α.toNatSeq := by
  rw [endToNatSeq_dHat, dAscSet_zero_dHatSeq]

/-- The `0`-ascent count of `dHat d α` equals the `0`-ascent count of `α`. -/
theorem dAscCount_zero_dHat (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    dAscCount 0 (endToNatSeq (dHat d α)) = dAscCount 0 α.toNatSeq := by
  rw [dAscCount_def, dAscCount_def, dAscSet_zero_dHat]

/-- For `d ≥ 1`, the `d`-ascent set is not preserved by `dHat d` in general (witnessed at `d = 1`,
`n = 2` by `11`, whose `1`-hat `21` loses its second `1`-ascent). -/
theorem exists_dAscSet_dHat_ne :
    ∃ α : DAscentSeq 1 2, dAscSet 1 (endToNatSeq (dHat 1 α)) ≠ dAscSet 1 α.toNatSeq := by
  let α₀ : DAscentSeq 1 0 := ⟨Fin.elim0, isDAscentSeq_zero_len 1 _⟩
  let α₁ : DAscentSeq 1 1 := (dAscentSeqSuccEquiv 1 0).symm ⟨α₀, 0⟩
  let α₂ : DAscentSeq 1 2 := (dAscentSeqSuccEquiv 1 1).symm ⟨α₁, 0⟩
  refine ⟨α₂, fun heq ↦ ?_⟩
  have hseq : α₂.toNatSeq = snocSeq α₁.toNatSeq 0 := by
    rw [DAscentSeq.toNatSeq_def, DAscentSeq.toNatSeq_def, endToNatSeq_dAscentSeqSuccEquiv_symm]
    rfl
  have hα₁0 : α₁.toNatSeq (Fin.last 0) = 0 := by
    rw [DAscentSeq.toNatSeq_def, endToNatSeq_dAscentSeqSuccEquiv_symm, snocSeq_last]; rfl
  have hmem : Fin.last 1 ∈ dAscSet 1 α₂.toNatSeq := by
    rw [hseq, mem_dAscSet_iff, isDAscentAt_snocSeq_last_succ, hα₁0]; omega
  have hpair := dHat_last_two 1 α₂
  have hc0 : α₂.toNatSeq (Fin.last 0).castSucc = 0 := by
    rw [hseq, snocSeq_castSucc, hα₁0]
  have hc1 : α₂.toNatSeq (Fin.last 1) = 0 := by
    rw [hseq, snocSeq_last]
  rw [hc0, hc1] at hpair
  have hd0 : (dHat 1 α₂ (Fin.last 0).castSucc : ℕ) = 1 := (Prod.mk.inj hpair).1
  have hd1 : (dHat 1 α₂ (Fin.last 1) : ℕ) = 0 := (Prod.mk.inj hpair).2
  have hmem' : (Fin.last 0).succ ∈ dAscSet 1 (endToNatSeq (dHat 1 α₂)) := heq.symm ▸ hmem
  rw [mem_dAscSet_iff, isDAscentAt_succ, endToNatSeq_apply, endToNatSeq_apply, Fin.succ_last,
    hd0, hd1] at hmem'
  omega

/-- The `d`-ascent set of `dHatSeq d α` is always a subset of `dAscSet d α`. -/
theorem dAscSet_dHatSeq_subset (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    dAscSet d (dHatSeq d α) ⊆ dAscSet d α := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | r
    · simp
    · rw [← snocSeq_initSeq_last α]
      set β := initSeq α
      set a := α (Fin.last (r + 1))
      rw [dHatSeq_snocSeq_succ]
      split_ifs with hlt
      · rw [dAscSet_snocSeq_succ d β a, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
          dAscSet_snocSeq_succ]
        have hsub : (dAscSet d (liftGe a (dHatSeq d β))).map Fin.castSuccEmb ⊆
            (dAscSet d β).map Fin.castSuccEmb :=
          Finset.map_subset_map.mpr ((dAscSet_liftGe_subset d a _).trans (ih β))
        split_ifs
        · exact Finset.insert_subset_insert _ hsub
        · exact hsub.trans (Finset.subset_insert _ _)
      · rw [dAscSet_snocSeq_succ, dAscSet_snocSeq_succ, dHatSeq_last]
        split_ifs; exact Finset.map_subset_map.mpr (ih β)

/-- The `d`-ascent set of `dHat d α` is contained in `dAscSet d α.toNatSeq`. -/
theorem dAscSet_dHat_subset (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    dAscSet d (endToNatSeq (dHat d α)) ⊆ dAscSet d α.toNatSeq := by
  rw [endToNatSeq_dHat]; exact dAscSet_dHatSeq_subset d α.toNatSeq

/-- Every modified `d`-ascent sequence `γ` satisfies $\mathrm{Asc}_d(\gamma) \subseteq
\mathrm{nub}(\gamma)$. -/
theorem dAscSet_subset_nub_of_isModDAscentSeq {d n : ℕ} {γ : Combinatorics.CayleyPerm n}
    (hγ : IsModDAscentSeq d γ) : dAscSet d (endToNatSeq γ) ⊆ γ.nub := by
  rcases hγ with ⟨α, rfl⟩; rw [nub_dHat]; exact dAscSet_dHat_subset d α

/-- Classical recursive characterization of modified `0`-ascent sequences using the `0`-ascent
count `dAscCount 0` of the prefix in place of `maxVal`. -/
def IsRecModAscentZero : ∀ {n : ℕ}, Combinatorics.CayleyPerm n → Prop
  | 0, _ => True
  | 1, γ => ∀ i : Fin 1, (γ i : ℕ) = 0
  | m + 2, γ =>
    ∃ β : Combinatorics.CayleyPerm (m + 1), IsRecModAscentZero β ∧
      let b := (β (Fin.last m) : ℕ)
      let a := (γ (Fin.last (m + 1)) : ℕ)
      (a ≤ b ∧ endToNatSeq γ = snocSeq (endToNatSeq β) a) ∨
        (b < a ∧ a ≤ dAscCount 0 (endToNatSeq β) ∧
          endToNatSeq γ = snocSeq (liftGe a (endToNatSeq β)) a)

@[simp] theorem isRecModAscentZero_zero_len (γ : Combinatorics.CayleyPerm 0) :
    IsRecModAscentZero γ := trivial

@[simp, grind =] theorem isRecModAscentZero_one_len (γ : Combinatorics.CayleyPerm 1) :
    IsRecModAscentZero γ ↔ ∀ i : Fin 1, (γ i : ℕ) = 0 := by rfl

theorem isRecModAscentZero_succ_succ {m : ℕ} (γ : Combinatorics.CayleyPerm (m + 2)) :
    IsRecModAscentZero γ ↔
      ∃ β : Combinatorics.CayleyPerm (m + 1), IsRecModAscentZero β ∧
        let b := (β (Fin.last m) : ℕ)
        let a := (γ (Fin.last (m + 1)) : ℕ)
        (a ≤ b ∧ endToNatSeq γ = snocSeq (endToNatSeq β) a) ∨
          (b < a ∧ a ≤ dAscCount 0 (endToNatSeq β) ∧
            endToNatSeq γ = snocSeq (liftGe a (endToNatSeq β)) a) := by rfl

/-- Equivalence between the classical recursive definition `IsRecModAscentZero` and
`IsModDAscentSeq 0`. -/
theorem isRecModAscentZero_iff_isModDAscentSeq_zero {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    IsRecModAscentZero γ ↔ IsModDAscentSeq 0 γ := by
  rw [isModDAscentSeq_iff_isRecModDAscentSeq]
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | r
    · simp
    · rw [isRecModAscentZero_succ_succ, isRecModDAscentSeq_succ_succ]
      refine exists_congr fun β ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
      · have h₁' := (ih β).mp h₁
        rcases (isModDAscentSeq_iff_isRecModDAscentSeq 0 β).mpr h₁' with ⟨β₀, rfl⟩
        have hcnt : dAscCount 0 (endToNatSeq (dHat 0 β₀)) = (dHat 0 β₀).maxVal := by
          rw [dAscCount_zero_dHat, maxVal_dHat]
        dsimp only at h₂ ⊢
        rcases h₂ with ⟨hle, heq⟩ | ⟨hlt, hle, heq⟩
        · exact ⟨h₁', Or.inl ⟨by omega, heq⟩⟩
        · exact ⟨h₁', Or.inr ⟨by omega, by omega, heq⟩⟩
      · have h₁' := (ih β).mpr h₁
        rcases (isModDAscentSeq_iff_isRecModDAscentSeq 0 β).mpr h₁ with ⟨β₀, rfl⟩
        have hcnt : dAscCount 0 (endToNatSeq (dHat 0 β₀)) = (dHat 0 β₀).maxVal := by
          rw [dAscCount_zero_dHat, maxVal_dHat]
        dsimp only at h₂ ⊢
        rcases h₂ with ⟨hle, heq⟩ | ⟨hlt, hle, heq⟩
        · exact ⟨h₁', Or.inl ⟨by omega, heq⟩⟩
        · exact ⟨h₁', Or.inr ⟨by omega, by omega, heq⟩⟩

/-- Characterization of modified `0`-ascent sequences among Cayley permutations via equality of
the `0`-ascent set and the leftmost-copy set:
$\hat{\mathcal{A}}_0 = \{\gamma \in \mathrm{Cay} \mid \mathrm{Asc}_0(\gamma) =
\mathrm{nub}(\gamma)\}$. -/
theorem isModDAscentSeq_zero_iff_dAscSet_eq_nub {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    IsModDAscentSeq 0 γ ↔ dAscSet 0 (endToNatSeq γ) = γ.nub := by
  refine ⟨fun ⟨α, hα⟩ ↦ by subst hα; rw [dAscSet_zero_dHat, nub_dHat], ?_⟩
  rw [isModDAscentSeq_iff_isRecModDAscentSeq]
  induction n with
  | zero => intro _; exact trivial
  | succ m ih =>
    rcases m with _ | r
    · intro _; rw [isRecModDAscentSeq_one_len]; intro i
      have hlt := γ.val_apply_lt_maxVal i; rw [CayleyPerm.maxVal_one] at hlt; omega
    · intro h
      rw [isRecModDAscentSeq_succ_succ]
      let δ : Fin (r + 1) → ℕ := fun i ↦ (γ i.castSucc : ℕ)
      set a := (γ (Fin.last (r + 1)) : ℕ)
      set b := δ (Fin.last r)
      have hsnoc : endToNatSeq γ = snocSeq δ a :=
        funext (Fin.lastCases (by simp [a]) (fun i ↦ by simp [δ]))
      let β := CayleyPerm.standardize δ
      have hβ_nub : dAscSet 0 (endToNatSeq β) = β.nub := by
        rw [CayleyPerm.nub_standardize]
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk_eq : k ∈ dAscSet 0 (endToNatSeq β) ↔ k ∈ dAscSet 0 δ := by
          refine Fin.cases (by simp) (fun j ↦ ?_) k
          rw [mem_dAscSet_iff, mem_dAscSet_iff, isDAscentAt_zero_d_succ, isDAscentAt_zero_d_succ,
            endToNatSeq_apply, endToNatSeq_apply, ← Fin.lt_def, CayleyPerm.standardize_lt_iff]
        have hk_γ : k ∈ dAscSet 0 δ ↔ k.castSucc ∈ γ.nub := by
          rw [← h, hsnoc, mem_dAscSet_iff, mem_dAscSet_iff, isDAscentAt_snocSeq_castSucc]
        rw [hk_eq, hk_γ, CayleyPerm.mem_nub_iff]
        refine ⟨fun hγ j hj ↦ ?_, fun hδ j hj ↦ ?_⟩
        · intro heq
          exact hγ j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj) (Fin.ext heq)
        · rcases Fin.exists_castSucc_eq.mpr
            (ne_of_lt (hj.trans (Fin.castSucc_lt_last k))) with ⟨j', rfl⟩
          exact fun heq ↦ hδ j' (Fin.castSucc_lt_castSucc_iff.mp hj) (congrArg Fin.val heq)
      have hlast_iff : b < a ↔ ∀ i : Fin (r + 1), δ i ≠ a := by
        have hm : Fin.last (r + 1) ∈ dAscSet 0 (endToNatSeq γ) ↔ Fin.last (r + 1) ∈ γ.nub := by
          rw [h]
        rw [hsnoc, mem_dAscSet_iff, isDAscentAt_snocSeq_last_succ, Nat.add_zero,
          CayleyPerm.mem_nub_iff] at hm
        refine hm.trans ⟨fun hnub i hδ ↦ hnub i.castSucc (Fin.castSucc_lt_last i) (Fin.ext hδ),
          fun hne j hj hγ ↦ ?_⟩
        rcases Fin.exists_castSucc_eq.mpr (ne_of_lt hj) with ⟨i, rfl⟩
        exact hne i (congrArg Fin.val hγ)
      refine ⟨β, ih β hβ_nub, ?_⟩
      by_cases hba : b < a
      · have hne : ∀ i : Fin (r + 1), δ i ≠ a := hlast_iff.mp hba
        have himg : Finset.univ.image δ = (Finset.range γ.maxVal).erase a := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
            Finset.mem_range]
          refine ⟨fun ⟨i, hi⟩ ↦ ⟨hi ▸ hne i, hi ▸ γ.val_apply_lt_maxVal i.castSucc⟩,
            fun ⟨hxa, hxlt⟩ ↦ ?_⟩
          rcases CayleyPerm.mem_range_iff_lt_maxVal.mpr
              (show (⟨x, hxlt.trans_le γ.maxVal_le⟩ : Fin (r + 2)).val < γ.maxVal from hxlt)
            with ⟨j, hj⟩
          have hjx : (γ j : ℕ) = x := congrArg Fin.val hj
          by_cases hjl : j = Fin.last (r + 1)
          · subst hjl; exact absurd hjx.symm hxa
          · rcases Fin.exists_castSucc_eq.mpr hjl with ⟨i, rfl⟩
            exact ⟨i, hjx⟩
        have hβ_val : ∀ i : Fin (r + 1), (β i : ℕ) = δ i - if a < δ i then 1 else 0 := by
          intro i
          rw [CayleyPerm.val_standardize_apply, himg]
          have hsub : ((Finset.range γ.maxVal).erase a).filter (· < δ i) =
              (Finset.range (δ i)).erase a := by
            have hlt_max : δ i < γ.maxVal := γ.val_apply_lt_maxVal i.castSucc
            ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
            omega
          rw [hsub]
          by_cases hai : a < δ i
          · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hai), Finset.card_range]
            split_ifs; rfl
          · rw [Finset.erase_eq_of_notMem (by simp [hai]), Finset.card_range]
            split_ifs; omega
        have hβ_last : (β (Fin.last r) : ℕ) = b := by
          rw [hβ_val]; change b - (if a < b then 1 else 0) = b; split_ifs <;> omega
        have ha_le : a ≤ β.maxVal := by
          have hamax : a < γ.maxVal := γ.val_apply_lt_maxVal (Fin.last (r + 1))
          rw [CayleyPerm.maxVal_standardize, himg,
            Finset.card_erase_of_mem (Finset.mem_range.mpr hamax), Finset.card_range]
          omega
        have hlift : liftGe a (endToNatSeq β) = δ := by
          funext i; rw [liftGe_apply, endToNatSeq_apply, hβ_val]
          have := hne i; split_ifs <;> omega
        dsimp only; rw [hβ_last, Nat.add_zero]
        exact Or.inr ⟨hba, ha_le, by rw [hlift, hsnoc]⟩
      · have hex : ∃ i₀ : Fin (r + 1), δ i₀ = a := by
          by_contra hno; push Not at hno; exact hba (hlast_iff.mpr hno)
        rcases hex with ⟨i₀, hi₀⟩
        have himg : Finset.univ.image δ = Finset.range γ.maxVal := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
          refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ γ.val_apply_lt_maxVal i.castSucc, fun hxlt ↦ ?_⟩
          rcases CayleyPerm.mem_range_iff_lt_maxVal.mpr
              (show (⟨x, hxlt.trans_le γ.maxVal_le⟩ : Fin (r + 2)).val < γ.maxVal from hxlt)
            with ⟨j, hj⟩
          have hjx : (γ j : ℕ) = x := congrArg Fin.val hj
          by_cases hjl : j = Fin.last (r + 1)
          · subst hjl; exact ⟨i₀, hi₀.trans hjx⟩
          · rcases Fin.exists_castSucc_eq.mpr hjl with ⟨i, rfl⟩
            exact ⟨i, hjx⟩
        have hβ_val : ∀ i : Fin (r + 1), (β i : ℕ) = δ i := by
          intro i
          rw [CayleyPerm.val_standardize_apply, himg]
          have hsub : (Finset.range γ.maxVal).filter (· < δ i) = Finset.range (δ i) := by
            have hlt_max : δ i < γ.maxVal := γ.val_apply_lt_maxVal i.castSucc
            ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hsub, Finset.card_range]
        have hβ_seq : endToNatSeq β = δ := funext fun i ↦ by rw [endToNatSeq_apply, hβ_val]
        dsimp only; rw [hβ_val (Fin.last r), Nat.add_zero]
        exact Or.inl ⟨Nat.not_lt.mp hba, by rw [hβ_seq, hsnoc]⟩

/-- Occurrence of the first forbidden Cayley-mesh pattern for $\hat{\mathcal{A}}_0$ (`212` with the
second and third positions adjacent): an ascent top `i₂ + 1` that is not a leftmost copy. -/
def ContainsAscNotNubMesh {n : ℕ} (γ : Combinatorics.CayleyPerm n) : Prop :=
  ∃ (i₁ i₂ : Fin n) (h : i₂.val + 1 < n),
    i₁ < i₂ ∧ γ i₂ < γ ⟨i₂.val + 1, h⟩ ∧ γ i₁ = γ ⟨i₂.val + 1, h⟩

theorem containsAscNotNubMesh_def {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    ContainsAscNotNubMesh γ ↔ ∃ (i₁ i₂ : Fin n) (h : i₂.val + 1 < n),
      i₁ < i₂ ∧ γ i₂ < γ ⟨i₂.val + 1, h⟩ ∧ γ i₁ = γ ⟨i₂.val + 1, h⟩ := by rfl

/-- Computable decidability of `ContainsAscNotNubMesh`. -/
instance instDecidableContainsAscNotNubMesh {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    Decidable (ContainsAscNotNubMesh γ) :=
  decidable_of_iff
    (∃ i₁ : Fin n, ∃ i₂ : Fin n, ∃ h : i₂.val + 1 < n,
      i₁ < i₂ ∧ γ i₂ < γ ⟨i₂.val + 1, h⟩ ∧ γ i₁ = γ ⟨i₂.val + 1, h⟩)
    (containsAscNotNubMesh_def γ).symm

/-- Avoidance of the ascent-not-leftmost-copy Cayley-mesh pattern. -/
def AvoidsAscNotNubMesh {n : ℕ} (γ : Combinatorics.CayleyPerm n) : Prop :=
  ¬ ContainsAscNotNubMesh γ

theorem avoidsAscNotNubMesh_def {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    AvoidsAscNotNubMesh γ ↔ ¬ ContainsAscNotNubMesh γ := by rfl

@[simp, grind =] theorem avoidsAscNotNubMesh_iff {n : ℕ} {γ : Combinatorics.CayleyPerm n} :
    AvoidsAscNotNubMesh γ ↔ ¬ ContainsAscNotNubMesh γ := by rfl

/-- Computable decidability of `AvoidsAscNotNubMesh`. -/
instance instDecidableAvoidsAscNotNubMesh {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    Decidable (AvoidsAscNotNubMesh γ) :=
  decidable_of_iff (¬ ContainsAscNotNubMesh γ) (avoidsAscNotNubMesh_def γ).symm

/-- `γ` avoids the ascent-not-nub Cayley-mesh pattern iff $\mathrm{Asc}_0(\gamma) \subseteq
\mathrm{nub}(\gamma)$. -/
theorem avoidsAscNotNubMesh_iff_dAscSet_zero_subset_nub {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    AvoidsAscNotNubMesh γ ↔ dAscSet 0 (endToNatSeq γ) ⊆ γ.nub := by
  rw [avoidsAscNotNubMesh_iff, containsAscNotNubMesh_def]
  constructor
  · intro hnot k hk
    rw [CayleyPerm.mem_nub_iff]
    intro i₁ hi₁ heq
    rw [mem_dAscSet_iff, isDAscentAt_def] at hk
    rcases hk with hk0 | ⟨hkpos, hlt⟩
    · have := Fin.lt_def.mp hi₁; omega
    · simp only [endToNatSeq_apply, Nat.add_zero] at hlt
      let i₂ : Fin n := ⟨k.val - 1, (Nat.sub_lt hkpos Nat.one_pos).trans k.isLt⟩
      have hi₂_succ : i₂.val + 1 < n := by dsimp [i₂]; omega
      have hk_eq : (⟨i₂.val + 1, hi₂_succ⟩ : Fin n) = k := Fin.ext (by dsimp [i₂]; omega)
      have hγlt : γ i₂ < γ k := Fin.lt_def.mpr hlt
      have hi₁_lt_i₂ : i₁ < i₂ := by
        have hne : i₁ ≠ i₂ := fun h_eq ↦ (ne_of_lt hγlt) (h_eq ▸ heq)
        have hlt_k := Fin.lt_def.mp hi₁
        exact lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by dsimp [i₂]; omega)) hne
      exact hnot ⟨i₁, i₂, hi₂_succ, hi₁_lt_i₂, hk_eq.symm ▸ hγlt, hk_eq.symm ▸ heq⟩
  · rintro hsub ⟨i₁, i₂, h, hi₁₂, hlt, heq⟩
    let k : Fin n := ⟨i₂.val + 1, h⟩
    have hk_asc : k ∈ dAscSet 0 (endToNatSeq γ) := by
      rw [mem_dAscSet_iff, isDAscentAt_def]
      let hp : 0 < k.val := Nat.succ_pos _
      refine Or.inr ⟨hp, ?_⟩
      have hprev : (⟨k.val - 1, (Nat.sub_lt hp Nat.one_pos).trans k.isLt⟩ : Fin n) = i₂ :=
        Fin.ext (by simp [k])
      rw [hprev, endToNatSeq_apply, endToNatSeq_apply, Nat.add_zero]
      exact Fin.lt_def.mp hlt
    have hk_nub := CayleyPerm.mem_nub_iff.mp (hsub hk_asc)
    exact hk_nub i₁ (lt_trans hi₁₂ (Fin.lt_def.mpr (Nat.lt_succ_self i₂.val))) heq

/-- Occurrence of the second forbidden Cayley-mesh pattern for $\hat{\mathcal{A}}_0$ (adjacent
strict descent `21` with no earlier occurrence of the smaller value): a leftmost copy that is not
an ascent. -/
def ContainsNubNotAscMesh {n : ℕ} (γ : Combinatorics.CayleyPerm n) : Prop :=
  ∃ (i₂ : Fin n) (h : i₂.val + 1 < n),
    γ ⟨i₂.val + 1, h⟩ < γ i₂ ∧ ∀ i₁ : Fin n, i₁ < i₂ → γ i₁ ≠ γ ⟨i₂.val + 1, h⟩

theorem containsNubNotAscMesh_def {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    ContainsNubNotAscMesh γ ↔ ∃ (i₂ : Fin n) (h : i₂.val + 1 < n),
      γ ⟨i₂.val + 1, h⟩ < γ i₂ ∧ ∀ i₁ : Fin n, i₁ < i₂ → γ i₁ ≠ γ ⟨i₂.val + 1, h⟩ := by rfl

/-- Computable decidability of `ContainsNubNotAscMesh`. -/
instance instDecidableContainsNubNotAscMesh {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    Decidable (ContainsNubNotAscMesh γ) :=
  decidable_of_iff
    (∃ i₂ : Fin n, ∃ h : i₂.val + 1 < n,
      γ ⟨i₂.val + 1, h⟩ < γ i₂ ∧ ∀ i₁ : Fin n, i₁ < i₂ → γ i₁ ≠ γ ⟨i₂.val + 1, h⟩)
    (containsNubNotAscMesh_def γ).symm

/-- Avoidance of the leftmost-copy-not-ascent Cayley-mesh pattern. -/
def AvoidsNubNotAscMesh {n : ℕ} (γ : Combinatorics.CayleyPerm n) : Prop :=
  ¬ ContainsNubNotAscMesh γ

theorem avoidsNubNotAscMesh_def {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    AvoidsNubNotAscMesh γ ↔ ¬ ContainsNubNotAscMesh γ := by rfl

@[simp, grind =] theorem avoidsNubNotAscMesh_iff {n : ℕ} {γ : Combinatorics.CayleyPerm n} :
    AvoidsNubNotAscMesh γ ↔ ¬ ContainsNubNotAscMesh γ := by rfl

/-- Computable decidability of `AvoidsNubNotAscMesh`. -/
instance instDecidableAvoidsNubNotAscMesh {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    Decidable (AvoidsNubNotAscMesh γ) :=
  decidable_of_iff (¬ ContainsNubNotAscMesh γ) (avoidsNubNotAscMesh_def γ).symm

/-- `γ` avoids the nub-not-ascent Cayley-mesh pattern iff $\mathrm{nub}(\gamma) \subseteq
\mathrm{Asc}_0(\gamma)$. -/
theorem avoidsNubNotAscMesh_iff_nub_subset_dAscSet_zero {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    AvoidsNubNotAscMesh γ ↔ γ.nub ⊆ dAscSet 0 (endToNatSeq γ) := by
  rw [avoidsNubNotAscMesh_iff, containsNubNotAscMesh_def]
  constructor
  · intro hnot k hk
    rw [mem_dAscSet_iff, isDAscentAt_def]
    by_cases hk0 : k.val = 0
    · exact Or.inl hk0
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      refine Or.inr ⟨hkpos, ?_⟩
      let i₂ : Fin n := ⟨k.val - 1, (Nat.sub_lt hkpos Nat.one_pos).trans k.isLt⟩
      have hi₂_succ : i₂.val + 1 < n := by dsimp [i₂]; omega
      have hk_eq : (⟨i₂.val + 1, hi₂_succ⟩ : Fin n) = k := Fin.ext (by dsimp [i₂]; omega)
      have hi₂_lt_k : i₂ < k := Fin.lt_def.mpr (by dsimp [i₂]; omega)
      have hnub := CayleyPerm.mem_nub_iff.mp hk
      have hne_i₂ : γ i₂ ≠ γ k := hnub i₂ hi₂_lt_k
      by_contra hnotlt
      simp only [endToNatSeq_apply, Nat.add_zero] at hnotlt
      have hle : γ k ≤ γ i₂ := Fin.le_iff_val_le_val.mpr (Nat.not_lt.mp hnotlt)
      have hlt : γ k < γ i₂ := lt_of_le_of_ne hle hne_i₂.symm
      refine hnot ⟨i₂, hi₂_succ, hk_eq.symm ▸ hlt, fun i₁ hi₁ ↦ ?_⟩
      rw [hk_eq]; exact hnub i₁ (lt_trans hi₁ hi₂_lt_k)
  · rintro hsub ⟨i₂, h, hlt, hne⟩
    let k : Fin n := ⟨i₂.val + 1, h⟩
    have hk_nub : k ∈ γ.nub := by
      rw [CayleyPerm.mem_nub_iff]
      intro i₁ hi₁
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Fin.lt_def.mp hi₁)) with hlt' | heq'
      · exact hne i₁ (Fin.lt_def.mpr hlt')
      · rw [show i₁ = i₂ from Fin.ext heq']; exact (ne_of_lt hlt).symm
    have hk_asc := (isDAscentAt_def 0 (endToNatSeq γ) k).mp (mem_dAscSet_iff.mp (hsub hk_nub))
    rcases hk_asc with hk0 | ⟨hp, hasc⟩
    · dsimp [k] at hk0; omega
    · have hprev : (⟨k.val - 1, (Nat.sub_lt hp Nat.one_pos).trans k.isLt⟩ : Fin n) = i₂ :=
        Fin.ext (by simp [k])
      rw [hprev, endToNatSeq_apply, endToNatSeq_apply, Nat.add_zero] at hasc
      exact lt_asymm hlt (Fin.lt_def.mpr hasc)

/-- Characterization of modified `0`-ascent sequences via simultaneous avoidance of the two
forbidden Cayley-mesh patterns. -/
theorem isModDAscentSeq_zero_iff_avoidsMesh {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    IsModDAscentSeq 0 γ ↔ AvoidsAscNotNubMesh γ ∧ AvoidsNubNotAscMesh γ := by
  rw [isModDAscentSeq_zero_iff_dAscSet_eq_nub, Finset.Subset.antisymm_iff,
    avoidsAscNotNubMesh_iff_dAscSet_zero_subset_nub,
    avoidsNubNotAscMesh_iff_nub_subset_dAscSet_zero]

/-- Not every modified `0`-ascent sequence is an inversion sequence (witnessed by `1312` in
$\hat{\mathcal{A}}_{0, 4}$, which violates the subdiagonal bound at index `1`). -/
theorem not_all_modDAscentSeq_zero_isInversionSeq :
    ∃ γ : ModDAscentSeq 0 4, ¬ IsInversionSeq (endToNatSeq γ.1) := by
  let f : Fin 4 → ℕ := fun i ↦ if i.val = 1 then 2 else if i.val = 3 then 1 else 0
  let γ : Combinatorics.CayleyPerm 4 :=
    CayleyPerm.ofNatFun f (fun i ↦ by dsimp [f]; split_ifs <;> decide)
      (fun k m hkm ⟨i, hi⟩ ↦ by
        have hm : m ≤ 2 := by dsimp [f] at hi; split_ifs at hi <;> omega
        by_cases hk0 : k = 0
        · exact ⟨0, by dsimp [f]; omega⟩
        · by_cases hk1 : k = 1
          · exact ⟨3, by dsimp [f]; omega⟩
          · exact ⟨1, by dsimp [f]; omega⟩)
  have hmod : IsModDAscentSeq 0 γ := (isModDAscentSeq_zero_iff_avoidsMesh γ).mpr (by decide)
  refine ⟨⟨γ, hmod⟩, fun hinv ↦ ?_⟩
  have h1 := isInversionSeq_iff.mp hinv 1
  rw [endToNatSeq_apply] at h1
  have hγ1 : (γ 1 : ℕ) = 2 := rfl
  rw [hγ1] at h1
  exact absurd h1 (by decide)

/-! ### Minimal $d$-ascent parameter $\mathrm{dmin}$, hat sets $H(\alpha)$, and injectivity -/

/-- The minimal parameter $\mathrm{dmin}(\alpha) = \min \{d \ge 0 \mid \alpha \in \mathcal{A}_d\}$
for an inversion sequence `α`. -/
def dmin {n : ℕ} (α : Combinatorics.InversionSequence n) : ℕ :=
  Nat.find ((isInversionSeq_iff_exists_isDAscentSeq (invToNatSeq α)).mp
    (isInversionSeq_invToNatSeq α))

theorem dmin_def {n : ℕ} (α : Combinatorics.InversionSequence n) :
    dmin α = Nat.find ((isInversionSeq_iff_exists_isDAscentSeq (invToNatSeq α)).mp
      (isInversionSeq_invToNatSeq α)) := by rfl

/-- Every inversion sequence `α` is a `(dmin α)`-ascent sequence. -/
theorem isDAscentSeq_dmin {n : ℕ} (α : Combinatorics.InversionSequence n) :
    IsDAscentSeq (dmin α) (invToNatSeq α) :=
  Nat.find_spec ((isInversionSeq_iff_exists_isDAscentSeq (invToNatSeq α)).mp
    (isInversionSeq_invToNatSeq α))

/-- An inversion sequence `α` is a `d`-ascent sequence if and only if `dmin α ≤ d`. -/
@[simp, grind =] theorem isDAscentSeq_inv_iff_dmin_le {d n : ℕ}
    {α : Combinatorics.InversionSequence n} :
    IsDAscentSeq d (invToNatSeq α) ↔ dmin α ≤ d :=
  ⟨fun h ↦ Nat.find_min' _ h, fun hd ↦ isDAscentSeq_mono hd (isDAscentSeq_dmin α)⟩

/-- View an inversion sequence `α` with `dmin α ≤ d` as an element of `DAscentSeq d n`. -/
def invToDAscentSeq {d n : ℕ} (α : Combinatorics.InversionSequence n) (hd : dmin α ≤ d) :
    DAscentSeq d n :=
  ⟨invToEndSeq α, by rw [endToNatSeq_invToEndSeq]; exact isDAscentSeq_inv_iff_dmin_le.mpr hd⟩

theorem invToDAscentSeq_def {d n : ℕ} (α : Combinatorics.InversionSequence n) (hd : dmin α ≤ d) :
    invToDAscentSeq α hd = ⟨invToEndSeq α, by
      rw [endToNatSeq_invToEndSeq]; exact isDAscentSeq_inv_iff_dmin_le.mpr hd⟩ := by rfl

@[simp, grind =] theorem toNatSeq_invToDAscentSeq {d n : ℕ}
    (α : Combinatorics.InversionSequence n) (hd : dmin α ≤ d) :
    (invToDAscentSeq α hd).toNatSeq = invToNatSeq α := by
  rw [DAscentSeq.toNatSeq_def, invToDAscentSeq_def, endToNatSeq_invToEndSeq]

@[simp, grind =] theorem toInversionSeq_invToDAscentSeq {d n : ℕ}
    (α : Combinatorics.InversionSequence n) (hd : dmin α ≤ d) :
    (invToDAscentSeq α hd).toInversionSeq = α :=
  funext fun i ↦ Fin.ext (by
    rw [DAscentSeq.val_toInversionSeq_apply, invToDAscentSeq_def, val_invToEndSeq_apply])

/-- The set $H(\alpha) = \{\hat{\phantom{a}}_d(\alpha) \mid d \ge \mathrm{dmin}(\alpha)\}$ of all
valid `d`-hat Cayley permutations of an inversion sequence `α`. -/
def hatSet {n : ℕ} (α : Combinatorics.InversionSequence n) : Set (Combinatorics.CayleyPerm n) :=
  {γ | ∃ (d : ℕ) (hd : dmin α ≤ d), dHat d (invToDAscentSeq α hd) = γ}

theorem hatSet_def {n : ℕ} (α : Combinatorics.InversionSequence n) :
    hatSet α = {γ | ∃ (d : ℕ) (hd : dmin α ≤ d), dHat d (invToDAscentSeq α hd) = γ} := by rfl

@[simp, grind =] theorem mem_hatSet_iff {n : ℕ} {α : Combinatorics.InversionSequence n}
    {γ : Combinatorics.CayleyPerm n} :
    γ ∈ hatSet α ↔ ∃ (d : ℕ) (hd : dmin α ≤ d), dHat d (invToDAscentSeq α hd) = γ := by rfl

/-- For any `α : DAscentSeq d n`, `dHat d α` belongs to `hatSet α.toInversionSeq`. -/
theorem dHat_mem_hatSet (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    dHat d α ∈ hatSet α.toInversionSeq := by
  have hseq : invToNatSeq α.toInversionSeq = α.toNatSeq := funext fun _ ↦ by simp
  have hd : dmin α.toInversionSeq ≤ d :=
    isDAscentSeq_inv_iff_dmin_le.mp (hseq.symm ▸ isDAscentSeq_toNatSeq α)
  refine ⟨d, hd, congrArg (dHat d) (DAscentSeq.ext ?_)⟩
  rw [toNatSeq_invToDAscentSeq, hseq]

/-- Every inversion sequence `α` of length `n` satisfies `dmin α ≤ n - 1` (in fact `≤ n - 2`). -/
theorem dmin_le_sub_one {n : ℕ} (α : Combinatorics.InversionSequence n) : dmin α ≤ n - 1 :=
  isDAscentSeq_inv_iff_dmin_le.mp ((isInversionSeq_invToNatSeq α).isDAscentSeq_of_le (by omega))

/-- Every inversion sequence `α` of length `n` satisfies `dmin α ≤ n`. -/
theorem dmin_le {n : ℕ} (α : Combinatorics.InversionSequence n) : dmin α ≤ n :=
  (dmin_le_sub_one α).trans (Nat.sub_le n 1)

/-- For `n - 1 ≤ d`, `dHatSeq d (invToNatSeq α)` stabilizes at `dHatSeq n (invToNatSeq α)`. -/
theorem dHatSeq_inv_eq_of_sub_le {d n : ℕ} (α : Combinatorics.InversionSequence n)
    (hd : n - 1 ≤ d) : dHatSeq d (invToNatSeq α) = dHatSeq n (invToNatSeq α) := by
  have hlist : ∀ k : ℕ, n ≤ k + 1 → dAscList k (invToNatSeq α) = List.finRange n := by
    intro k hk
    have hset := dAscSet_eq_univ_of_isInversionSeq (isInversionSeq_invToNatSeq α) hk
    rw [dAscList_def]
    exact List.filter_eq_self.mpr fun i _ ↦
      decide_eq_true (mem_dAscSet_iff.mp (hset ▸ Finset.mem_univ i))
  rw [dHatSeq_def, dHatSeq_def, hlist d (by omega), hlist n (Nat.le_succ n)]

/-- For `n - 1 ≤ d`, `dHat d` on `α` coincides with `dHat n` on `α`. -/
theorem dHat_inv_eq_of_sub_le {d n : ℕ} (α : Combinatorics.InversionSequence n)
    (hd : n - 1 ≤ d) (hdmin : dmin α ≤ d) :
    dHat d (invToDAscentSeq α hdmin) = dHat n (invToDAscentSeq α (dmin_le α)) := by
  apply CayleyPerm.ext_apply; intro i; apply Fin.ext
  rw [val_dHat_apply, val_dHat_apply, toNatSeq_invToDAscentSeq, toNatSeq_invToDAscentSeq]
  exact congrFun (dHatSeq_inv_eq_of_sub_le α hd) i

/-- Bounded-interval description $H(\alpha) = \{\hat{\phantom{a}}_d(\alpha) \mid
\mathrm{dmin}(\alpha) \le d \le n\}$. -/
theorem hatSet_eq_image_Icc {n : ℕ} (α : Combinatorics.InversionSequence n) :
    hatSet α =
      (((Finset.Icc (dmin α) n).attach.image fun d ↦
        dHat d.1 (invToDAscentSeq α (Finset.mem_Icc.mp d.2).1) :
          Finset (Combinatorics.CayleyPerm n)) : Set (Combinatorics.CayleyPerm n)) := by
  ext γ
  simp only [mem_hatSet_iff, Finset.coe_image, Finset.coe_attach, Set.image_univ, Set.mem_range,
    Subtype.exists, Finset.mem_Icc]
  refine ⟨?_, fun ⟨d, ⟨hd, _⟩, heq⟩ ↦ ⟨d, hd, heq⟩⟩
  rintro ⟨d, hd, rfl⟩
  by_cases hdn : d ≤ n
  · exact ⟨d, ⟨hd, hdn⟩, rfl⟩
  · exact ⟨n, ⟨dmin_le α, le_rfl⟩, (dHat_inv_eq_of_sub_le α (by omega) hd).symm⟩

/-- The set $H(\alpha)$ of `d`-hats of an inversion sequence `α` is finite. -/
theorem finite_hatSet {n : ℕ} (α : Combinatorics.InversionSequence n) : (hatSet α).Finite := by
  rw [hatSet_eq_image_Icc]; exact Finset.finite_toSet _

/-- If `α` is a `d`-ascent sequence and `σ` is a `k`-ascent sequence with equal hat sequences
`dHatSeq d α = dHatSeq k σ`, then `α = σ`. -/
theorem eq_of_dHatSeq_eq {d k n : ℕ} {α σ : Fin n → ℕ} (hα : IsDAscentSeq d α)
    (hσ : IsDAscentSeq k σ) (h : dHatSeq d α = dHatSeq k σ) : α = σ := by
  induction n with
  | zero => exact Subsingleton.elim α σ
  | succ m ih =>
    rcases m with _ | r
    · funext i; fin_cases i
      exact (isDAscentSeq_apply_zero (hn := Nat.zero_lt_one) hα).trans
        (isDAscentSeq_apply_zero (hn := Nat.zero_lt_one) hσ).symm
    · have hα_snoc := (snocSeq_initSeq_last α).symm
      have hσ_snoc := (snocSeq_initSeq_last σ).symm
      set β := initSeq α
      set τ := initSeq σ
      have hy : α (Fin.last (r + 1)) = σ (Fin.last (r + 1)) := by
        rw [← dHatSeq_last d α, h, dHatSeq_last k σ]
      set y := α (Fin.last (r + 1))
      rw [← hy] at hσ_snoc
      have hβ : IsDAscentSeq d β := (isDAscentSeq_snocSeq_iff.mp (hα_snoc ▸ hα)).1
      have hτ : IsDAscentSeq k τ := (isDAscentSeq_snocSeq_iff.mp (hσ_snoc ▸ hσ)).1
      have hasc_eq : dAscSet d α = dAscSet k σ := by
        ext i
        rw [← leftmost_dHatSeq_iff_mem_dAscSet hα i, ← leftmost_dHatSeq_iff_mem_dAscSet hσ i, h]
      have hlast_iff : β (Fin.last r) < y + d ↔ τ (Fin.last r) < y + k := by
        have hmem : Fin.last (r + 1) ∈ dAscSet d α ↔ Fin.last (r + 1) ∈ dAscSet k σ := by
          rw [hasc_eq]
        rw [hα_snoc, hσ_snoc, mem_dAscSet_iff, mem_dAscSet_iff,
          isDAscentAt_snocSeq_last_succ, isDAscentAt_snocSeq_last_succ] at hmem
        exact hmem
      rw [hα_snoc, hσ_snoc, dHatSeq_snocSeq_succ, dHatSeq_snocSeq_succ] at h
      by_cases hlt : β (Fin.last r) < y + d
      · have hlt' : τ (Fin.last r) < y + k := hlast_iff.mp hlt
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hlt hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd hlt' hc)] at h
        have hlift : liftGe y (dHatSeq d β) = liftGe y (dHatSeq k τ) := by
          simpa only [initSeq_snocSeq] using congrArg initSeq h
        rw [hα_snoc, hσ_snoc, ih hβ hτ (liftGe_injective y hlift)]
      · have hlt' : ¬ τ (Fin.last r) < y + k := fun hc ↦ hlt (hlast_iff.mpr hc)
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hlt),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hlt')] at h
        have hhat : dHatSeq d β = dHatSeq k τ := by
          simpa only [initSeq_snocSeq] using congrArg initSeq h
        rw [hα_snoc, hσ_snoc, ih hβ hτ hhat]

/-- If two inversion sequences `α` and `σ` have overlapping hat sets $H(\alpha) \cap H(\sigma) \ne
\emptyset$, then `α = σ`. -/
theorem eq_of_hatSet_inter_nonempty {n : ℕ} {α σ : Combinatorics.InversionSequence n}
    (h : (hatSet α ∩ hatSet σ).Nonempty) : α = σ := by
  rcases h with ⟨γ, ⟨d, hd, h₁⟩, ⟨k, hk, h₂⟩⟩
  have hseq : dHatSeq d (invToNatSeq α) = dHatSeq k (invToNatSeq σ) := by
    simpa only [endToNatSeq_dHat, toNatSeq_invToDAscentSeq] using
      congrArg (fun ρ : Combinatorics.CayleyPerm n ↦ endToNatSeq ρ) (h₁.trans h₂.symm)
  exact invToNatSeq_injective
    (eq_of_dHatSeq_eq (isDAscentSeq_inv_iff_dmin_le.mpr hd)
      (isDAscentSeq_inv_iff_dmin_le.mpr hk) hseq)

/-- The hat sets $H(\alpha)$ are pairwise disjoint across distinct inversion sequences `α`. -/
theorem pairwiseDisjoint_hatSet (n : ℕ) : Pairwise (Disjoint on (hatSet (n := n))) := by
  intro α σ hne
  rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
  by_contra hne_empty
  exact hne (eq_of_hatSet_inter_nonempty (Set.nonempty_iff_ne_empty.mpr hne_empty))

/-- For each `d` and `n`, the `d`-hat map `dHat d : DAscentSeq d n → CayleyPerm n` is injective. -/
theorem dHat_injective (d n : ℕ) : Function.Injective (dHat d (n := n)) := by
  intro α₁ α₂ h
  have hinter : (hatSet α₁.toInversionSeq ∩ hatSet α₂.toInversionSeq).Nonempty :=
    ⟨dHat d α₁, dHat_mem_hatSet d α₁, h ▸ dHat_mem_hatSet d α₂⟩
  exact DAscentSeq.toInversionSeq_injective (eq_of_hatSet_inter_nonempty hinter)

private theorem existsUnique_dHat_eq {d n : ℕ} (γ : ModDAscentSeq d n) :
    ∃! α : DAscentSeq d n, dHat d α = γ.1 :=
  existsUnique_of_exists_of_unique γ.2 fun _ _ h₁ h₂ ↦ dHat_injective d n (h₁.trans h₂.symm)

/-- Computable bijection $\hat{\phantom{a}}_d : \mathcal{A}_{d, n} \simeq \hat{\mathcal{A}}_{d, n}$
between `d`-ascent sequences and modified `d`-ascent sequences of length `n`. -/
def dHatEquiv (d n : ℕ) : DAscentSeq d n ≃ ModDAscentSeq d n where
  toFun α := ⟨dHat d α, isModDAscentSeq_dHat d α⟩
  invFun γ := Fintype.choose (fun α : DAscentSeq d n ↦ dHat d α = γ.1) (existsUnique_dHat_eq γ)
  left_inv α := dHat_injective d n
    (Fintype.choose_spec (fun α' : DAscentSeq d n ↦ dHat d α' = dHat d α)
      (existsUnique_dHat_eq ⟨dHat d α, isModDAscentSeq_dHat d α⟩))
  right_inv γ := ModDAscentSeq.ext
    (Fintype.choose_spec (fun α : DAscentSeq d n ↦ dHat d α = γ.1) (existsUnique_dHat_eq γ))

@[simp, grind =] theorem coe_dHatEquiv_apply (d n : ℕ) (α : DAscentSeq d n) :
    (dHatEquiv d n α).1 = dHat d α := by rfl

@[simp, grind =] theorem dHat_dHatEquiv_symm (d n : ℕ) (γ : ModDAscentSeq d n) :
    dHat d ((dHatEquiv d n).symm γ) = γ.1 :=
  Fintype.choose_spec (fun α : DAscentSeq d n ↦ dHat d α = γ.1) (existsUnique_dHat_eq γ)

@[simp] theorem dHatEquiv_symm_dHat (d n : ℕ) (α : DAscentSeq d n) :
    (dHatEquiv d n).symm ⟨dHat d α, isModDAscentSeq_dHat d α⟩ = α :=
  (dHatEquiv d n).left_inv α

/-- Exact equinumerosity $|\hat{\mathcal{A}}_{d, n}| = |\mathcal{A}_{d, n}|$ for all `d` and `n`. -/
theorem card_modDAscentSeq (d n : ℕ) :
    Fintype.card (ModDAscentSeq d n) = Fintype.card (DAscentSeq d n) :=
  Fintype.card_congr (dHatEquiv d n).symm

end Papers.arxiv_2406_12610
