module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08365.Basic
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Combinatorics.Enumerative.RStirling
public import Mathlib.Data.Fin.VecNotation
import TauCeti.Order.Partition.Finpartition

/-!
# Signed Set Partitions and Restricted Growth Word Bijections

This module formalizes set partitions of type $B$, their $r$-distinguished refinements, restricted
growth words of the second kind in types $A$ and $B$, and the bijections linking restricted growth
words to set partitions for Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues of
Stirling numbers of type $B$* (`arXiv:2401.08365v2`).

## Main declarations

- `Papers.arxiv_2401_08365.IsTypeARGWordSecond`, `Papers.arxiv_2401_08365.typeARGWordsSecond`,
  `Papers.arxiv_2401_08365.typeARGWordSecondEquivFinpartition`,
  `Papers.arxiv_2401_08365.card_typeARGWordsSecond`: type $A$ restricted growth words of the
  second kind, Milne's bijection with `k`-block partitions of `Fin n`, and `n.stirlingSecond k`.
- `Papers.arxiv_2401_08365.negPmBlock`, `Papers.arxiv_2401_08365.SignedSetPartition`,
  `Papers.arxiv_2401_08365.SignedSetPartition.IsZeroBlock`,
  `Papers.arxiv_2401_08365.SignedSetPartition.IsRepNonzeroBlock`,
  `Papers.arxiv_2401_08365.SignedSetPartition.repNonzeroBlocks`,
  `Papers.arxiv_2401_08365.typeBStirlingSecond`: signed set partitions of $[\pm n]$, canonical
  representative non-zero blocks, `#P.repNonzeroBlocks = #P.parts / 2`, and $S^B(n, k)$.
- `Papers.arxiv_2401_08365.SignedSetPartition.IsRDistinguished`,
  `Papers.arxiv_2401_08365.typeBRStirlingSecond`: $r$-distinguished signed set partitions and
  $S^B(n, k, r)$.
- `Papers.arxiv_2401_08365.IsTypeBRGWordSecond`, `Papers.arxiv_2401_08365.typeBRGWordsSecond`,
  `Papers.arxiv_2401_08365.typeBRGWordSecondEquiv`,
  `Papers.arxiv_2401_08365.card_typeBRGWordsSecond`,
  `Papers.arxiv_2401_08365.IsTypeBRRGWordSecond`,
  `Papers.arxiv_2401_08365.typeBRRGWordsSecond`,
  `Papers.arxiv_2401_08365.typeBRRGWordSecondEquiv`,
  `Papers.arxiv_2401_08365.card_typeBRRGWordsSecond`: type $B$ restricted growth words of the
  second kind, their $r$-prefix refinement, and bijections with signed set partitions.

## Source correspondence

- `main.tex`, lines 186–203: type $A$
  restricted growth words, examples, and Milne's bijection with set partitions.
- `main.tex`, lines 205–236: signed set partitions,
  representative non-zero blocks, and $S^B(n, k)$.
- `main.tex`, lines 312–324:
  $r$-distinguished signed set partitions and $S^B(n, k, r)$.
- `main.tex`, lines 333–371 and lines 436–445: type $B$ restricted growth words of the second
  kind, $R_{(ii)}^B(n, k)$, $R_{(ii)}^B(n, k, r)$, examples, and bijections with signed set
  partitions.

## Formalization Notes

- In `main.tex`, lines 315–317, the
  prose states only that no two elements of $\{1, \dots, r\}$ lie in the same block of $[\pm n]$.
  Taken literally, this allows elements of $\{1, \dots, r\}$ in the zero block (e.g. $\{\{1,-1\}\}$
  at $n = 1, k = 0, r = 1$), allows $i$ and $-j$ in the same block (e.g. $\{\{1,-2\},\{-1,2\}\}$
  at $n = 2, k = 1, r = 2$), and leaves $n < r$ nonzero, contradicting lines 327–329 and lines
  443–444. As stated on lines 443–444, the intended condition is $r \le n$ with pairwise separation
  of $[\pm r]$ across blocks; `SignedSetPartition.IsRDistinguished` formalizes this condition.
- In `main.tex`, lines 347–349 (`\label{def_RGB}`, Equation
  `\label{cond 2b}`), positivity is written for $\omega_t = \max_{s < t} |\omega_s| + 1$ rather
  than $|\omega_t| = \max_{s < t} |\omega_s| + 1$, as required by lines 357 and 363–365
  (`\omega' = (1, 0, -2, 2, 0, -2, -1)`). `IsTypeBRGWordSecond` formalizes the intended condition.
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset

/-! ### Internal fiber-partition and linear-order ranking helpers -/

private def fiberFinpartition {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (g : α → β) : Finpartition (Finset.univ : Finset α) :=
  (⊥ : Finpartition ((Finset.univ : Finset α).image g)).comap g

private theorem part_fiberFinpartition {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (g : α → β) (x : α) :
    (fiberFinpartition g).part x = Finset.univ.filter (fun y ↦ g y = g x) :=
  Finpartition.part_comap_bot (Finset.mem_univ x)

private theorem mem_parts_fiberFinpartition {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] {g : α → β} {B : Finset α} :
    B ∈ (fiberFinpartition g).parts ↔ ∃ x : α, Finset.univ.filter (fun y ↦ g y = g x) = B := by
  rw [fiberFinpartition, Finpartition.parts_comap, Finpartition.parts_bot]; simp [Finset.mem_image]

private def finsetRank {β γ : Type*} [LinearOrder γ] (S : Finset β) (μ : β → γ) (x : γ) : ℕ :=
  #(S.filter fun c ↦ μ c ≤ x)

private theorem card_le_of_injOn_icc {γ : Type*} {T : Finset γ} {r : γ → ℕ} {M : ℕ}
    (hinj : Set.InjOn r (T : Set γ)) (hbnd : ∀ c ∈ T, 1 ≤ r c ∧ r c ≤ M) : #T ≤ M := by
  classical
  have h := Finset.card_le_card (s := T.image r) (t := Finset.Icc 1 M) fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨c, hc, rfl⟩; exact Finset.mem_Icc.mpr (hbnd c hc)
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at h; omega

private theorem finsetRank_pos_le {β γ : Type*} [LinearOrder γ] {S : Finset β} {μ : β → γ}
    {b : β} (hb : b ∈ S) : 1 ≤ finsetRank S μ (μ b) ∧ finsetRank S μ (μ b) ≤ #S :=
  ⟨Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, le_refl _⟩⟩, Finset.card_filter_le _ _⟩

private theorem finsetRank_lt {β γ : Type*} [LinearOrder γ] {S : Finset β} {μ : β → γ}
    {b₁ b₂ : β} (hb₂ : b₂ ∈ S) (hlt : μ b₁ < μ b₂) :
    finsetRank S μ (μ b₁) < finsetRank S μ (μ b₂) := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
    ⟨b₂, Finset.mem_filter.mpr ⟨hb₂, le_refl _⟩,
      fun h ↦ not_lt_of_ge (Finset.mem_filter.mp h).2 hlt⟩)
  exact fun c hc ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,
    le_trans (Finset.mem_filter.mp hc).2 (le_of_lt hlt)⟩

private theorem finsetRank_injOn {β γ : Type*} [LinearOrder γ] {S : Finset β} {μ : β → γ}
    (hμ : Set.InjOn μ (S : Set β)) : Set.InjOn (fun b ↦ finsetRank S μ (μ b)) (S : Set β) := by
  intro b₁ hb₁ b₂ hb₂ heq
  rcases lt_trichotomy (μ b₁) (μ b₂) with hlt | hm | hgt
  · exact absurd heq (ne_of_lt (finsetRank_lt hb₂ hlt))
  · exact hμ hb₁ hb₂ hm
  · exact absurd heq (ne_of_gt (finsetRank_lt hb₁ hgt))

private theorem finsetRank_step {β γ : Type*} [LinearOrder γ] {S : Finset β} {μ : β → γ}
    (hμ : Set.InjOn μ (S : Set β)) {b : β} (hb : b ∈ S) {M : ℕ}
    (hprev : ∀ c ∈ S, μ c < μ b → finsetRank S μ (μ c) ≤ M) : finsetRank S μ (μ b) ≤ M + 1 := by
  classical
  have her := Finset.card_erase_add_one
    (Finset.mem_filter (p := fun c ↦ μ c ≤ μ b) |>.mpr ⟨hb, le_refl (μ b)⟩)
  have hle : #((S.filter fun c ↦ μ c ≤ μ b).erase b) ≤ M :=
    card_le_of_injOn_icc ((finsetRank_injOn hμ).mono fun c hc ↦
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).1) fun c hc ↦ by
        have hcS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).1
        have hcle := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).2
        have hne : μ c ≠ μ b := fun h ↦ (Finset.mem_erase.mp hc).1 (hμ hcS hb h)
        exact ⟨(finsetRank_pos_le hcS).1, hprev c hcS (lt_of_le_of_ne hcle hne)⟩
  change #(S.filter fun c ↦ μ c ≤ μ b) ≤ M + 1; omega

private theorem finsetRank_image_icc {β γ : Type*} [DecidableEq β] [LinearOrder γ] {k : ℕ}
    {F : ℕ → β} {μ : β → γ}
    (hmono : ∀ m₁ ∈ Finset.Icc 1 k, ∀ m₂ ∈ Finset.Icc 1 k, m₁ < m₂ → μ (F m₁) < μ (F m₂))
    {m : ℕ} (hm : m ∈ Finset.Icc 1 k) :
    finsetRank ((Finset.Icc 1 k).image F) μ (μ (F m)) = m := by
  have hmk := (Finset.mem_Icc.mp hm).2
  have hfilt : (((Finset.Icc 1 k).image F).filter fun C ↦ μ C ≤ μ (F m)) =
      (Finset.Icc 1 m).image F := by
    ext C; simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun ⟨⟨r, hr, hC⟩, hle⟩ ↦ ⟨r, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, ?_⟩, hC⟩,
      fun ⟨r, hr, hC⟩ ↦ ?_⟩
    · subst hC; by_contra! hlt; exact not_lt_of_ge hle (hmono m hm r hr hlt)
    · subst hC
      have hrk := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hr).1, le_trans (Finset.mem_Icc.mp hr).2 hmk⟩
      rcases lt_or_eq_of_le (Finset.mem_Icc.mp hr).2 with hlt | rfl
      · exact ⟨⟨r, hrk, rfl⟩, le_of_lt (hmono r hrk m hm hlt)⟩
      · exact ⟨⟨r, hrk, rfl⟩, le_refl _⟩
  have hinj : Set.InjOn F (Finset.Icc 1 m : Set ℕ) := fun r₁ hr₁ r₂ hr₂ hFr ↦ by
    have hr₁k := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hr₁).1, le_trans (Finset.mem_Icc.mp hr₁).2 hmk⟩
    have hr₂k := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hr₂).1, le_trans (Finset.mem_Icc.mp hr₂).2 hmk⟩
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact absurd (congrArg μ hFr) (ne_of_lt (hmono r₁ hr₁k r₂ hr₂k hlt))
    · exact heq
    · exact absurd (congrArg μ hFr) (ne_of_gt (hmono r₂ hr₂k r₁ hr₁k hgt))
  rw [finsetRank, hfilt, Finset.card_image_of_injOn hinj, Nat.card_Icc]
  have := (Finset.mem_Icc.mp hm).1; omega

/-! ### Section 2.1: Type $A$ restricted growth words of the second kind and Milne's bijection -/

/-- A word $\omega : \mathrm{Fin}\,n \to \mathbb{N}$ over $\{1, \dots, n\}$ is a restricted growth
word of type $A$ of the second kind if $\omega_0 = 1$ (when $n > 0$) and every subsequent entry is
at most one plus the maximum of the preceding entries. -/
def IsTypeARGWordSecond {n : ℕ} (ω : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ ω i ∧ ω i ≤ n) ∧
  ((h0 : 0 < n) → ω ⟨0, h0⟩ = 1) ∧
  ∀ i : Fin n, ∀ _ : 0 < i.val, ω i ≤ (Finset.univ.filter (· < i)).sup ω + 1

/-- Unfolding equivalence for `IsTypeARGWordSecond`. -/
@[simp]
theorem isTypeARGWordSecond_iff {n : ℕ} {ω : Fin n → ℕ} :
    IsTypeARGWordSecond ω ↔
      (∀ i : Fin n, 1 ≤ ω i ∧ ω i ≤ n) ∧
      ((h0 : 0 < n) → ω ⟨0, h0⟩ = 1) ∧
      ∀ i : Fin n, ∀ _ : 0 < i.val, ω i ≤ (Finset.univ.filter (· < i)).sup ω + 1 := by rfl

/-- Decidability of `IsTypeARGWordSecond`. -/
instance instDecidablePredIsTypeARGWordSecond {n : ℕ} :
    DecidablePred (@IsTypeARGWordSecond n) :=
  fun _ ↦ decidable_of_iff _ isTypeARGWordSecond_iff.symm

/-- Maximum entry $\max_i \omega_i$ of a word $\omega : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def typeARGWordSecondMax {n : ℕ} (ω : Fin n → ℕ) : ℕ := Finset.univ.sup ω

theorem typeARGWordSecondMax_def {n : ℕ} (ω : Fin n → ℕ) :
    typeARGWordSecondMax ω = Finset.univ.sup ω := by rfl

/-- The finite set of type $A$ restricted growth words of length `n` with maximum entry `k`. -/
def typeARGWordsSecond (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 n).filter fun ω ↦
    IsTypeARGWordSecond ω ∧ typeARGWordSecondMax ω = k

/-- Membership characterization for `typeARGWordsSecond`. -/
@[simp]
theorem mem_typeARGWordsSecond {n k : ℕ} {ω : Fin n → ℕ} :
    ω ∈ typeARGWordsSecond n k ↔ IsTypeARGWordSecond ω ∧ typeARGWordSecondMax ω = k := by
  simp only [typeARGWordsSecond, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  exact fun ⟨hω, _⟩ i ↦ hω.1 i

/-- Verification that `[1, 2, 2, 1, 2, 3]` is a restricted growth word of type $A$. -/
theorem isTypeARGWordSecond_example :
    IsTypeARGWordSecond (![1, 2, 2, 1, 2, 3] : Fin 6 → ℕ) := by decide

/-- Verification that `[1, 4, 2, 1, 3]` is not a restricted growth word of type $A$. -/
theorem not_isTypeARGWordSecond_example :
    ¬ IsTypeARGWordSecond (![1, 4, 2, 1, 3] : Fin 5 → ℕ) := by decide

private theorem isTypeARGWordSecond_first_hit {n : ℕ} {ω : Fin n → ℕ}
    (hω : IsTypeARGWordSecond ω) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ typeARGWordSecondMax ω) :
    ∃ i : Fin n, ω i = m ∧ ∀ j : Fin n, j < i → ω j < m := by
  have hex : ∃ j : Fin n, m ≤ ω j := by
    by_contra! h
    have : typeARGWordSecondMax ω ≤ m - 1 := Finset.sup_le fun j _ ↦ by have := h j; omega
    omega
  let S := Finset.univ.filter fun j : Fin n ↦ m ≤ ω j
  have hSne : S.Nonempty := ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
  let i₀ := S.min' hSne
  have hmi₀ : m ≤ ω i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hjlt : ∀ j : Fin n, j < i₀ → ω j < m := fun j hj ↦ by
    by_contra! hjm
    exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩))
  have hsup : (Finset.univ.filter (· < i₀)).sup ω ≤ m - 1 :=
    Finset.sup_le fun j hj ↦ by have := hjlt j (Finset.mem_filter.mp hj).2; omega
  have hstep : ω i₀ ≤ (Finset.univ.filter (· < i₀)).sup ω + 1 := by
    by_cases hi : 0 < i₀.val
    · exact hω.2.2 i₀ hi
    · have hn0 : 0 < n := Nat.zero_lt_of_lt i₀.2
      rw [(Fin.ext (Nat.eq_zero_of_not_pos hi) : i₀ = ⟨0, hn0⟩), hω.2.1 hn0]; omega
  exact ⟨i₀, by omega, hjlt⟩

private def blockKeyA {n : ℕ} (B : Finset (Fin n)) : WithTop ℕ := (B.image Fin.val).min

private theorem blockKeyA_eq {n : ℕ} {B : Finset (Fin n)} {x : Fin n} (hx : x ∈ B)
    (hm : ∀ y ∈ B, x ≤ y) : blockKeyA B = (x.1 : WithTop ℕ) :=
  le_antisymm (Finset.min_le (Finset.mem_image_of_mem Fin.val hx))
    (Finset.le_min fun _ hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨y, hyB, rfl⟩; exact Nat.cast_le.mpr (hm y hyB))

private def partToTypeARGWord {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin n) : ℕ :=
  finsetRank P.parts blockKeyA (blockKeyA (P.part j))

private theorem blockKeyA_injOn {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Set.InjOn blockKeyA (P.parts : Set (Finset (Fin n))) := by
  intro B₁ hB₁ B₂ hB₂ heq
  have h₁ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB₁)
  have h₂ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB₂)
  rw [blockKeyA_eq (Finset.min'_mem B₁ h₁) fun y hy ↦ Finset.min'_le B₁ y hy,
    blockKeyA_eq (Finset.min'_mem B₂ h₂) fun y hy ↦ Finset.min'_le B₂ y hy, Nat.cast_inj] at heq
  have hm : B₁.min' h₁ = B₂.min' h₂ := Fin.ext heq
  exact (P.part_eq_of_mem hB₁ (Finset.min'_mem B₁ h₁)).symm.trans
    (hm ▸ P.part_eq_of_mem hB₂ (Finset.min'_mem B₂ h₂))

private theorem isTypeARGWordSecond_partToTypeARGWord {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsTypeARGWordSecond (partToTypeARGWord P) ∧
      typeARGWordSecondMax (partToTypeARGWord P) = #P.parts := by
  have hbnd : ∀ i : Fin n, 1 ≤ partToTypeARGWord P i ∧ partToTypeARGWord P i ≤ #P.parts :=
    fun i ↦ finsetRank_pos_le (P.part_mem.mpr (Finset.mem_univ i))
  have hple : #P.parts ≤ n := by simpa using P.card_parts_le_card
  refine ⟨⟨fun i ↦ ⟨(hbnd i).1, le_trans (hbnd i).2 hple⟩, ?_, ?_⟩, ?_⟩
  · intro h0
    have hk0 : blockKeyA (P.part ⟨0, h0⟩) = ((0 : ℕ) : WithTop ℕ) :=
      blockKeyA_eq (P.mem_part (Finset.mem_univ ⟨0, h0⟩)) fun y _ ↦
        Fin.le_def.mpr (Nat.zero_le y.1)
    refine le_antisymm ?_ (hbnd ⟨0, h0⟩).1
    simpa [partToTypeARGWord] using finsetRank_step (blockKeyA_injOn P)
      (P.part_mem.mpr (Finset.mem_univ ⟨0, h0⟩)) (M := 0) fun C hCp hlt ↦ by
        have hC := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hCp)
        rw [hk0, blockKeyA_eq (Finset.min'_mem C hC) fun y hy ↦ Finset.min'_le C y hy,
          Nat.cast_lt] at hlt
        omega
  · intro i _
    have hne : (P.part i).Nonempty := ⟨i, P.mem_part (Finset.mem_univ i)⟩
    let mB := (P.part i).min' hne
    have hmB_le : mB ≤ i := Finset.min'_le _ i (P.mem_part (Finset.mem_univ i))
    rcases lt_or_eq_of_le hmB_le with hlt | heq
    · have hp : P.part mB = P.part i :=
        P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ i)) (Finset.min'_mem _ hne)
      have hw : partToTypeARGWord P i = partToTypeARGWord P mB := by simp [partToTypeARGWord, hp]
      have hsup : partToTypeARGWord P mB ≤
          (Finset.univ.filter (· < i)).sup (partToTypeARGWord P) :=
        Finset.le_sup (f := partToTypeARGWord P)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ mB, hlt⟩)
      omega
    · refine finsetRank_step (blockKeyA_injOn P) (P.part_mem.mpr (Finset.mem_univ i))
        fun C hCp hltC ↦ ?_
      have hC := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hCp)
      let c := C.min' hC
      rw [blockKeyA_eq (Finset.min'_mem _ hne) fun y hy ↦ Finset.min'_le _ y hy,
        blockKeyA_eq (Finset.min'_mem C hC) fun y hy ↦ Finset.min'_le C y hy] at hltC
      have hci : c < i := by rw [← heq, Fin.lt_def]; exact Nat.cast_lt.mp hltC
      have hpc : P.part c = C := P.part_eq_of_mem hCp (Finset.min'_mem C hC)
      have hwc : finsetRank P.parts blockKeyA (blockKeyA C) = partToTypeARGWord P c := by
        simp [partToTypeARGWord, hpc]
      exact hwc ▸ Finset.le_sup (f := partToTypeARGWord P)
        (Finset.mem_filter (p := (· < i)) |>.mpr ⟨Finset.mem_univ c, hci⟩)
  · apply le_antisymm (Finset.sup_le fun i _ ↦ (hbnd i).2)
    refine card_le_of_injOn_icc (finsetRank_injOn (blockKeyA_injOn P)) fun C hCp ↦ ?_
    rcases Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hCp) with ⟨c, hc⟩
    have hwc : finsetRank P.parts blockKeyA (blockKeyA C) = partToTypeARGWord P c := by
      simp [partToTypeARGWord, P.part_eq_of_mem hCp hc]
    exact ⟨hwc ▸ (hbnd c).1, hwc ▸ Finset.le_sup (f := partToTypeARGWord P) (Finset.mem_univ c)⟩

private theorem parts_fiber_typeARG {n : ℕ} {ω : Fin n → ℕ} (hω : IsTypeARGWordSecond ω) :
    (fiberFinpartition ω).parts =
      (Finset.Icc 1 (typeARGWordSecondMax ω)).image fun m ↦ Finset.univ.filter fun y ↦ ω y = m := by
  ext B; rw [mem_parts_fiberFinpartition, Finset.mem_image]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨ω x, Finset.mem_Icc.mpr ⟨(hω.1 x).1,
    Finset.le_sup (f := ω) (Finset.mem_univ x)⟩, hx⟩, fun ⟨m, hm, hB⟩ ↦ ?_⟩
  rcases isTypeARGWordSecond_first_hit hω (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 with
    ⟨x, hx, _⟩
  exact ⟨x, by simpa [hx] using hB⟩

/-- Milne's bijection between type $A$ restricted growth words of length `n` with maximum `k` and
set partitions of `Fin n` into `k` blocks. -/
def typeARGWordSecondEquivFinpartition (n k : ℕ) :
    {ω : Fin n → ℕ // ω ∈ typeARGWordsSecond n k} ≃
      {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts = k} where
  toFun ω := ⟨fiberFinpartition ω.1, by
    rcases ω with ⟨ω, hωmem⟩; rcases mem_typeARGWordsSecond.mp hωmem with ⟨hω, rfl⟩
    let F : ℕ → Finset (Fin n) := fun m ↦ Finset.univ.filter fun y ↦ ω y = m
    have hinj : Set.InjOn F (Finset.Icc 1 (typeARGWordSecondMax ω) : Set ℕ) :=
      fun m₁ hm₁ m₂ _ h ↦ by
        rcases isTypeARGWordSecond_first_hit hω (Finset.mem_Icc.mp hm₁).1
          (Finset.mem_Icc.mp hm₁).2 with ⟨x, hx, _⟩
        have hx₁ : x ∈ F m₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        rw [h] at hx₁; exact hx.symm.trans (Finset.mem_filter.mp hx₁).2
    rw [parts_fiber_typeARG hω, Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega⟩
  invFun P := ⟨partToTypeARGWord P.1, mem_typeARGWordsSecond.mpr
    ⟨(isTypeARGWordSecond_partToTypeARGWord P.1).1,
      (isTypeARGWordSecond_partToTypeARGWord P.1).2.trans P.2⟩⟩
  left_inv ω := by
    rcases ω with ⟨ω, hωmem⟩; rcases mem_typeARGWordsSecond.mp hωmem with ⟨hω, _⟩
    ext j; dsimp only [partToTypeARGWord]
    let K := typeARGWordSecondMax ω
    let F : ℕ → Finset (Fin n) := fun m ↦ Finset.univ.filter fun y ↦ ω y = m
    have hmono : ∀ m₁ ∈ Finset.Icc 1 K, ∀ m₂ ∈ Finset.Icc 1 K,
        m₁ < m₂ → blockKeyA (F m₁) < blockKeyA (F m₂) := by
      intro m₁ hm₁ m₂ hm₂ hlt
      rcases isTypeARGWordSecond_first_hit hω (Finset.mem_Icc.mp hm₁).1
        (Finset.mem_Icc.mp hm₁).2 with ⟨i₁, hi₁, hj₁⟩
      rcases isTypeARGWordSecond_first_hit hω (Finset.mem_Icc.mp hm₂).1
        (Finset.mem_Icc.mp hm₂).2 with ⟨i₂, hi₂, hj₂⟩
      rw [blockKeyA_eq (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩) fun b hb ↦ by
          by_contra! h; have := hj₁ b h; have := (Finset.mem_filter.mp hb).2; omega,
        blockKeyA_eq (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂⟩) fun b hb ↦ by
          by_contra! h; have := hj₂ b h; have := (Finset.mem_filter.mp hb).2; omega,
        Nat.cast_lt]
      by_contra! hle
      rcases lt_or_eq_of_le (Fin.le_def.mpr hle) with h | h
      · have := hj₁ i₂ h; omega
      · rw [← h] at hi₁; omega
    rw [parts_fiber_typeARG hω, part_fiberFinpartition ω j]
    exact finsetRank_image_icc hmono
      (Finset.mem_Icc.mpr ⟨(hω.1 j).1, Finset.le_sup (f := ω) (Finset.mem_univ j)⟩)
  right_inv P := by
    ext : 1; apply Finpartition.ext_of_part; intro j _
    change (fiberFinpartition (partToTypeARGWord P.1)).part j = P.1.part j
    rw [part_fiberFinpartition]; ext y; rw [Finset.mem_filter]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hy ↦ ⟨Finset.mem_univ y, ?_⟩⟩
    · exact finsetRank_injOn (blockKeyA_injOn P.1)
        (P.1.part_mem.mpr (Finset.mem_univ y)) (P.1.part_mem.mpr (Finset.mem_univ j)) h ▸
        P.1.mem_part (Finset.mem_univ y)
    · dsimp only [partToTypeARGWord]
      rw [P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ j)) hy]

/-- The number of type $A$ restricted growth words of length `n` with maximum entry `k` equals the
Stirling number of the second kind `n.stirlingSecond k`. -/
theorem card_typeARGWordsSecond (n k : ℕ) :
    #(typeARGWordsSecond n k) = n.stirlingSecond k := by
  have hcard := Fintype.card_congr (typeARGWordSecondEquivFinpartition n k)
  rw [Fintype.card_coe, Fintype.card_subtype] at hcard
  rw [hcard, Finpartition.card_filter_card_parts_eq]; simp

/-- Verification that Milne's bijection sends `[1, 2, 2, 1, 2, 3]` to `{{0, 3}, {1, 2, 4}, {5}}`. -/
theorem typeARGWordSecondEquivFinpartition_example :
    (typeARGWordSecondEquivFinpartition 6 3
      ⟨![1, 2, 2, 1, 2, 3], mem_typeARGWordsSecond.mpr ⟨by decide, by decide⟩⟩).1.parts =
      ({{0, 3}, {1, 2, 4}, {5}} : Finset (Finset (Fin 6))) := by
  ext B
  change B ∈ (fiberFinpartition (![1, 2, 2, 1, 2, 3] : Fin 6 → ℕ)).parts ↔ _
  rw [mem_parts_fiberFinpartition]
  refine ⟨fun ⟨x, hx⟩ ↦ by subst hx; fin_cases x <;> decide, fun hB ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl
  exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩]

/-! ### Section 2.2: Set partitions of type $B$ (`SignedSetPartition`) -/

/-- Elementwise negation $-B = \{-x \mid x \in B\}$ of a subset $B \subseteq [\pm n]$. -/
def negPmBlock {n : ℕ} (B : Finset (pmSet n)) : Finset (pmSet n) := B.image pmNeg

theorem negPmBlock_def {n : ℕ} (B : Finset (pmSet n)) : negPmBlock B = B.image pmNeg := by rfl

/-- Membership in `negPmBlock B` corresponds to negated membership in `B`. -/
@[simp]
theorem mem_negPmBlock {n : ℕ} {B : Finset (pmSet n)} {x : pmSet n} :
    x ∈ negPmBlock B ↔ pmNeg x ∈ B := by
  simp only [negPmBlock, Finset.mem_image]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨pmNeg x, hx, pmNeg_pmNeg x⟩⟩

/-- Blockwise negation is an involution on subsets of $[\pm n]$. -/
@[simp]
theorem negPmBlock_negPmBlock {n : ℕ} (B : Finset (pmSet n)) :
    negPmBlock (negPmBlock B) = B := by ext x; simp

/-- `negPmBlock B` is nonempty if and only if `B` is nonempty. -/
@[simp]
theorem nonempty_negPmBlock {n : ℕ} {B : Finset (pmSet n)} :
    (negPmBlock B).Nonempty ↔ B.Nonempty := by simp [negPmBlock]

/-- A set partition of $[n]$ of type $B$ (signed set partition): a partition of $[\pm n]$ closed
under blockwise negation with at most one negation-invariant block (the zero block). -/
structure SignedSetPartition (n : ℕ) extends Finpartition (Finset.univ : Finset (pmSet n)) where
  /-- Closure of blocks under elementwise negation $B \mapsto -B$. -/
  neg_mem_parts : ∀ {B}, B ∈ parts → negPmBlock B ∈ parts
  /-- Uniqueness of a negation-invariant block $-B = B$ (the zero block). -/
  zero_block_unique :
    ∀ {B₁ B₂}, B₁ ∈ parts → negPmBlock B₁ = B₁ → B₂ ∈ parts → negPmBlock B₂ = B₂ → B₁ = B₂

/-- Extensionality of signed set partitions by their sets of blocks. -/
@[ext]
theorem SignedSetPartition.ext {n : ℕ} {P Q : SignedSetPartition n}
    (h : P.parts = Q.parts) : P = Q := by cases P; cases Q; congr; exact Finpartition.ext h

/-- Extensionality of signed set partitions by block lookup `P.part`. -/
theorem SignedSetPartition.ext_of_part {n : ℕ} {P Q : SignedSetPartition n}
    (h : ∀ x : pmSet n, P.part x = Q.part x) : P = Q := by
  cases P; cases Q; congr; exact Finpartition.ext_of_part fun x _ ↦ h x

/-- Decidable equality on `SignedSetPartition n`. -/
instance instDecidableEqSignedSetPartition {n : ℕ} : DecidableEq (SignedSetPartition n) :=
  fun P Q ↦ decidable_of_iff (P.parts = Q.parts) SignedSetPartition.ext_iff.symm

/-- Finite enumeration instance on `SignedSetPartition n`. -/
instance instFintypeSignedSetPartition {n : ℕ} : Fintype (SignedSetPartition n) :=
  Fintype.ofEquiv
    {P : Finpartition (Finset.univ : Finset (pmSet n)) //
      P.parts.image negPmBlock ⊆ P.parts ∧ #(P.parts.filter fun B ↦ negPmBlock B = B) ≤ 1}
    { toFun := fun P ↦ ⟨P.1, fun hB ↦ P.2.1 (Finset.mem_image_of_mem negPmBlock hB),
        fun hB₁ hz₁ hB₂ hz₂ ↦ Finset.card_le_one.mp P.2.2
          _ (Finset.mem_filter.mpr ⟨hB₁, hz₁⟩) _ (Finset.mem_filter.mpr ⟨hB₂, hz₂⟩)⟩
      invFun := fun P ↦ ⟨P.toFinpartition,
        fun _ hB ↦ by rcases Finset.mem_image.mp hB with ⟨C, hC, rfl⟩; exact P.neg_mem_parts hC,
        Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦ P.zero_block_unique
          (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₁).2
          (Finset.mem_filter.mp h₂).1 (Finset.mem_filter.mp h₂).2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- In a signed set partition, the block of `-x` is the elementwise negation of the block of `x`. -/
@[simp]
theorem SignedSetPartition.part_pmNeg {n : ℕ} (P : SignedSetPartition n) (x : pmSet n) :
    P.part (pmNeg x) = negPmBlock (P.part x) :=
  P.part_eq_of_mem (P.neg_mem_parts (P.part_mem.mpr (Finset.mem_univ x)))
    (mem_negPmBlock.mpr (by simpa using P.mem_part (Finset.mem_univ x)))

/-- Predicate identifying the negation-invariant zero block $-B = B$ of a signed set partition. -/
def SignedSetPartition.IsZeroBlock {n : ℕ} (P : SignedSetPartition n)
    (B : Finset (pmSet n)) : Prop := B ∈ P.parts ∧ negPmBlock B = B

/-- Unfolding equivalence for `SignedSetPartition.IsZeroBlock`. -/
@[simp]
theorem SignedSetPartition.isZeroBlock_iff {n : ℕ} {P : SignedSetPartition n}
    {B : Finset (pmSet n)} : P.IsZeroBlock B ↔ B ∈ P.parts ∧ negPmBlock B = B := by rfl

/-- Decidability of `SignedSetPartition.IsZeroBlock`. -/
instance instDecidablePredIsZeroBlock {n : ℕ} (P : SignedSetPartition n) :
    DecidablePred P.IsZeroBlock :=
  fun _ ↦ decidable_of_iff _ SignedSetPartition.isZeroBlock_iff.symm

/-- Predicate identifying a representative non-zero block of a signed set partition: a block
$B \neq -B$ whose element of minimal absolute value is positive. -/
def SignedSetPartition.IsRepNonzeroBlock {n : ℕ} (P : SignedSetPartition n)
    (B : Finset (pmSet n)) : Prop :=
  B ∈ P.parts ∧ negPmBlock B ≠ B ∧ ∃ x ∈ B, 0 < x.1 ∧ ∀ y ∈ B, x.1.natAbs ≤ y.1.natAbs

/-- Unfolding equivalence for `SignedSetPartition.IsRepNonzeroBlock`. -/
@[simp]
theorem SignedSetPartition.isRepNonzeroBlock_iff {n : ℕ} {P : SignedSetPartition n}
    {B : Finset (pmSet n)} :
    P.IsRepNonzeroBlock B ↔
      B ∈ P.parts ∧ negPmBlock B ≠ B ∧ ∃ x ∈ B, 0 < x.1 ∧ ∀ y ∈ B, x.1.natAbs ≤ y.1.natAbs := by
  rfl

/-- Decidability of `SignedSetPartition.IsRepNonzeroBlock`. -/
instance instDecidablePredIsRepNonzeroBlock {n : ℕ} (P : SignedSetPartition n) :
    DecidablePred P.IsRepNonzeroBlock :=
  fun _ ↦ decidable_of_iff _ SignedSetPartition.isRepNonzeroBlock_iff.symm

private theorem SignedSetPartition.eq_of_mem_of_natAbs_eq {n : ℕ} (P : SignedSetPartition n)
    {B : Finset (pmSet n)} (hB : B ∈ P.parts) (hne : negPmBlock B ≠ B) {x y : pmSet n}
    (hx : x ∈ B) (hy : y ∈ B) (habs : x.1.natAbs = y.1.natAbs) : x = y := by
  by_contra hxy
  have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  have hxneg : x = pmNeg y := Subtype.ext (by rw [val_pmNeg]; omega)
  have hmem : x ∈ negPmBlock B := by rw [hxneg, mem_negPmBlock, pmNeg_pmNeg]; exact hy
  exact Finset.disjoint_left.mp (P.disjoint hB (P.neg_mem_parts hB) hne.symm) hx hmem

/-- In every non-zero block pair `{B, -B}` of a signed set partition, `B` is a representative
non-zero block if and only if `-B` is not. -/
theorem SignedSetPartition.isRepNonzeroBlock_iff_not_neg {n : ℕ} (P : SignedSetPartition n)
    {B : Finset (pmSet n)} (hB : B ∈ P.parts) (hne : negPmBlock B ≠ B) :
    P.IsRepNonzeroBlock B ↔ ¬ P.IsRepNonzeroBlock (negPmBlock B) := by
  rcases Finset.exists_min_image B (fun x : pmSet n ↦ x.1.natAbs)
      (Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB)) with ⟨x₀, hx₀, hmin⟩
  have hx₀_nz : x₀.1 ≠ 0 := (mem_pmSet.mp x₀.2).1
  refine ⟨fun ⟨_, _, x, hx, hxpos, hxmin⟩ ⟨_, _, z, hz, hzpos, hzmin⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have hzB : pmNeg z ∈ B := mem_negPmBlock.mp hz
    have hle1 : x.1.natAbs ≤ (pmNeg z).1.natAbs := hxmin (pmNeg z) hzB
    have hle2 : (pmNeg z).1.natAbs ≤ x.1.natAbs := by
      simpa [val_pmNeg] using hzmin (pmNeg x) (mem_negPmBlock.mpr (by simpa using hx))
    have hxz : x = pmNeg z := P.eq_of_mem_of_natAbs_eq hB hne hx hzB (le_antisymm hle1 hle2)
    have hval : x.1 = -z.1 := by simpa [val_pmNeg] using congrArg Subtype.val hxz
    omega
  · by_cases hxpos : 0 < x₀.1
    · exact ⟨hB, hne, x₀, hx₀, hxpos, hmin⟩
    · exfalso; refine hnot ⟨P.neg_mem_parts hB, by simpa using hne.symm, pmNeg x₀,
        mem_negPmBlock.mpr (by simpa using hx₀), by rw [val_pmNeg]; omega,
        fun y hy ↦ by simpa [val_pmNeg] using hmin (pmNeg y) (mem_negPmBlock.mp hy)⟩

/-- The finite set of representative non-zero blocks of a signed set partition. -/
def SignedSetPartition.repNonzeroBlocks {n : ℕ} (P : SignedSetPartition n) :
    Finset (Finset (pmSet n)) := P.parts.filter P.IsRepNonzeroBlock

/-- Membership characterization for `SignedSetPartition.repNonzeroBlocks`. -/
@[simp]
theorem SignedSetPartition.mem_repNonzeroBlocks {n : ℕ} {P : SignedSetPartition n}
    {B : Finset (pmSet n)} : B ∈ P.repNonzeroBlocks ↔ P.IsRepNonzeroBlock B := by
  simp only [SignedSetPartition.repNonzeroBlocks, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- The number of representative non-zero blocks of a signed set partition equals `#P.parts / 2`. -/
theorem SignedSetPartition.card_repNonzeroBlocks {n : ℕ} (P : SignedSetPartition n) :
    #P.repNonzeroBlocks = #P.parts / 2 := by
  let Z := P.parts.filter fun B ↦ negPmBlock B = B
  let NZ := P.parts.filter fun B ↦ negPmBlock B ≠ B
  have hsplit : #P.parts = #Z + #NZ :=
    (Finset.card_filter_add_card_filter_not (fun B ↦ negPmBlock B = B)).symm
  have hZ_le : #Z ≤ 1 := Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
    P.zero_block_unique (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₁).2
      (Finset.mem_filter.mp h₂).1 (Finset.mem_filter.mp h₂).2
  have hNZ_eq : NZ = P.repNonzeroBlocks ∪ P.repNonzeroBlocks.image negPmBlock := by
    ext B; simp only [NZ, Finset.mem_filter, Finset.mem_union,
      SignedSetPartition.mem_repNonzeroBlocks, Finset.mem_image]
    refine ⟨fun ⟨hB, hne⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hrep : P.IsRepNonzeroBlock B
      · exact Or.inl hrep
      · have hiff := P.isRepNonzeroBlock_iff_not_neg (P.neg_mem_parts hB) (by simpa using hne.symm)
        rw [negPmBlock_negPmBlock] at hiff
        exact Or.inr ⟨negPmBlock B, hiff.mpr hrep, negPmBlock_negPmBlock B⟩
    · rcases h with hrep | ⟨C, hCrep, rfl⟩
      · exact ⟨hrep.1, hrep.2.1⟩
      · exact ⟨P.neg_mem_parts hCrep.1, by simpa using hCrep.2.1.symm⟩
  have hdisj : Disjoint P.repNonzeroBlocks (P.repNonzeroBlocks.image negPmBlock) := by
    rw [Finset.disjoint_left]; intro B hB₁ hB₂
    rcases Finset.mem_image.mp hB₂ with ⟨C, hC, rfl⟩
    have hCr := SignedSetPartition.mem_repNonzeroBlocks.mp hC
    exact (P.isRepNonzeroBlock_iff_not_neg hCr.1 hCr.2.1).mp hCr
      (SignedSetPartition.mem_repNonzeroBlocks.mp hB₁)
  have hNZ_card : #NZ = 2 * #P.repNonzeroBlocks := by
    rw [hNZ_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Function.Involutive.injective negPmBlock_negPmBlock)]
    omega
  omega

/-- The Stirling number of type $B$ of the second kind $S^B(n, k)$, counting signed set partitions
of $[\pm n]$ with `k` representative non-zero blocks. -/
def typeBStirlingSecond (n k : ℕ) : ℕ := #{P : SignedSetPartition n | #P.repNonzeroBlocks = k}

theorem typeBStirlingSecond_def (n k : ℕ) :
    typeBStirlingSecond n k = #{P : SignedSetPartition n | #P.repNonzeroBlocks = k} := by rfl

/-! ### Section 3.1: $r$-distinguished signed set partitions and $S^B(n, k, r)$ -/

/-- A signed set partition of $[\pm n]$ is $r$-distinguished if $r \le n$ and all elements of
$[\pm r]$ lie in distinct blocks of `P`. -/
def SignedSetPartition.IsRDistinguished {n : ℕ} (r : ℕ) (P : SignedSetPartition n) : Prop :=
  r ≤ n ∧ ∀ x y : pmSet n, x.1.natAbs ≤ r → y.1.natAbs ≤ r → P.part x = P.part y → x = y

/-- Unfolding equivalence for `SignedSetPartition.IsRDistinguished`. -/
@[simp]
theorem SignedSetPartition.isRDistinguished_iff {n r : ℕ} {P : SignedSetPartition n} :
    P.IsRDistinguished r ↔
      r ≤ n ∧ ∀ x y : pmSet n, x.1.natAbs ≤ r → y.1.natAbs ≤ r → P.part x = P.part y → x = y := by
  rfl

/-- Decidability of `SignedSetPartition.IsRDistinguished`. -/
instance instDecidablePredIsRDistinguished {n : ℕ} (r : ℕ) :
    DecidablePred (@SignedSetPartition.IsRDistinguished n r) :=
  fun _ ↦ decidable_of_iff _ SignedSetPartition.isRDistinguished_iff.symm

/-- Equivalent characterization of `IsRDistinguished` in terms of $\{1, \dots, r\}$: $r \le n$,
none of $1, \dots, r$ lies in a zero block, and for distinct $i, j < r$, the element $+(i + 1)$
shares its block with neither $+(j + 1)$ nor $-(j + 1)$. -/
theorem SignedSetPartition.isRDistinguished_iff_pos_blocks {n r : ℕ}
    (P : SignedSetPartition n) :
    P.IsRDistinguished r ↔
      ∃ hr : r ≤ n,
        (∀ i : Fin r, ¬ P.IsZeroBlock (P.part (posMemPmSet ⟨i.1, lt_of_lt_of_le i.2 hr⟩))) ∧
        ∀ i j : Fin r, i ≠ j →
          P.part (posMemPmSet ⟨i.1, lt_of_lt_of_le i.2 hr⟩) ≠
            P.part (posMemPmSet ⟨j.1, lt_of_lt_of_le j.2 hr⟩) ∧
          P.part (posMemPmSet ⟨i.1, lt_of_lt_of_le i.2 hr⟩) ≠
            P.part (negMemPmSet ⟨j.1, lt_of_lt_of_le j.2 hr⟩) := by
  refine ⟨fun ⟨hr, hinj⟩ ↦ ⟨hr, fun i ⟨_, hz⟩ ↦ ?_, fun i j hij ↦ ?_⟩,
    fun ⟨hr, hnz, hsep⟩ ↦ ⟨hr, ?_⟩⟩
  · have hi_lt := i.2
    have hle : (posMemPmSet (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin n)).1.natAbs ≤ r := by
      rw [val_posMemPmSet]; dsimp only; omega
    have hle_n : (pmNeg (posMemPmSet (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin n))).1.natAbs ≤ r := by
      rw [val_pmNeg, Int.natAbs_neg]; exact hle
    exact pmNeg_ne_self _ (hinj _ _ hle hle_n (by rw [P.part_pmNeg, hz])).symm
  · have hi_lt := i.2; have hj_lt := j.2
    have hi : (posMemPmSet (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin n)).1.natAbs ≤ r := by
      rw [val_posMemPmSet]; dsimp only; omega
    have hj : (posMemPmSet (⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin n)).1.natAbs ≤ r := by
      rw [val_posMemPmSet]; dsimp only; omega
    have hj_n : (negMemPmSet (⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin n)).1.natAbs ≤ r := by
      rw [val_negMemPmSet]; dsimp only; omega
    refine ⟨fun h ↦ hij (Fin.ext ?_), fun h ↦ ?_⟩
    · have heq := congrArg Subtype.val (hinj _ _ hi hj h); simp only [val_posMemPmSet] at heq; omega
    · have heq := congrArg Subtype.val (hinj _ _ hi hj_n h)
      simp only [val_posMemPmSet, val_negMemPmSet] at heq; omega
  · have hpos_case : ∀ x y : pmSet n, 0 < x.1 → x.1.natAbs ≤ r → y.1.natAbs ≤ r →
        P.part x = P.part y → x = y := by
      intro x y hxp hx hy hp
      have hy_nz := (mem_pmSet.mp y.2).1
      let i : Fin r := ⟨x.1.natAbs - 1, by omega⟩
      let j : Fin r := ⟨y.1.natAbs - 1, by omega⟩
      have hx' : x = posMemPmSet ⟨i.1, lt_of_lt_of_le i.2 hr⟩ := by
        ext; rw [val_posMemPmSet]; dsimp only [i]; omega
      have hy_c : y = posMemPmSet ⟨j.1, lt_of_lt_of_le j.2 hr⟩ ∨
          y = negMemPmSet ⟨j.1, lt_of_lt_of_le j.2 hr⟩ := by
        by_cases hyp : 0 < y.1
        · left; ext; rw [val_posMemPmSet]; dsimp only [j]; omega
        · right; ext; rw [val_negMemPmSet]; dsimp only [j]; omega
      by_cases hij : i = j
      · have hij_val : j.1 = i.1 := congrArg Fin.val hij.symm
        have hfin : (⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin n) = ⟨i.1, lt_of_lt_of_le i.2 hr⟩ :=
          Fin.ext hij_val
        rcases hy_c with hy' | hy'
        · rw [hx', hy', hfin]
        · exfalso; rw [hx', hy', hfin, ← pmNeg_posMemPmSet, P.part_pmNeg] at hp
          exact hnz i ⟨P.part_mem.mpr (Finset.mem_univ _), hp.symm⟩
      · exfalso; rcases hy_c with hy' | hy' <;> rw [hx', hy'] at hp
        · exact (hsep i j hij).1 hp
        · exact (hsep i j hij).2 hp
    intro x y hx hy hp
    by_cases hxp : 0 < x.1
    · exact hpos_case x y hxp hx hy hp
    · have hnxp : 0 < (pmNeg x).1 := by have := (mem_pmSet.mp x.2).1; rw [val_pmNeg]; omega
      have hp' : P.part (pmNeg x) = P.part (pmNeg y) := by rw [P.part_pmNeg, P.part_pmNeg, hp]
      have hn := hpos_case (pmNeg x) (pmNeg y) hnxp (by simpa using hx) (by simpa using hy) hp'
      simpa using congrArg pmNeg hn

/-- Every signed set partition is `0`-distinguished. -/
theorem SignedSetPartition.isRDistinguished_zero {n : ℕ} (P : SignedSetPartition n) :
    P.IsRDistinguished 0 :=
  ⟨Nat.zero_le n, fun x _ hx _ _ ↦ by have := (mem_pmSet.mp x.2).1; omega⟩

/-- The $r$-Stirling number of type $B$ of the second kind $S^B(n, k, r)$, counting
$r$-distinguished signed set partitions of $[\pm n]$ with `k` representative non-zero blocks. -/
def typeBRStirlingSecond (n k r : ℕ) : ℕ :=
  #{P : SignedSetPartition n | #P.repNonzeroBlocks = k ∧ P.IsRDistinguished r}

theorem typeBRStirlingSecond_def (n k r : ℕ) :
    typeBRStirlingSecond n k r =
      #{P : SignedSetPartition n | #P.repNonzeroBlocks = k ∧ P.IsRDistinguished r} := by rfl

/-- At $r = 0$, the $r$-Stirling number $S^B(n, k, 0)$ specializes to $S^B(n, k)$. -/
@[simp]
theorem typeBRStirlingSecond_zero_right (n k : ℕ) :
    typeBRStirlingSecond n k 0 = typeBStirlingSecond n k := by
  simp only [typeBRStirlingSecond, typeBStirlingSecond, SignedSetPartition.isRDistinguished_zero,
    and_true]

/-! ### Sections 3.2 & 3.3: Type $B$ restricted growth words of the second kind and bijections -/

/-- A restricted growth word of type $B$ of the second kind over $\{0, \pm 1, \dots, \pm n\}$. -/
def IsTypeBRGWordSecond {n : ℕ} (ω : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, (ω i).natAbs ≤ n) ∧
  ((h0 : 0 < n) → ω ⟨0, h0⟩ = 0 ∨ ω ⟨0, h0⟩ = 1) ∧
  ∀ i : Fin n, ∀ _ : 0 < i.val,
    absZeroLE (ω i) (((Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) : ℕ) + 1 : ℤ) ∧
    ((ω i).natAbs = (Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) + 1 → 0 < ω i)

/-- Unfolding equivalence for `IsTypeBRGWordSecond`. -/
@[simp]
theorem isTypeBRGWordSecond_iff {n : ℕ} {ω : Fin n → ℤ} :
    IsTypeBRGWordSecond ω ↔
      (∀ i : Fin n, (ω i).natAbs ≤ n) ∧
      ((h0 : 0 < n) → ω ⟨0, h0⟩ = 0 ∨ ω ⟨0, h0⟩ = 1) ∧
      ∀ i : Fin n, ∀ _ : 0 < i.val,
        absZeroLE (ω i) (((Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) : ℕ) + 1 : ℤ) ∧
        ((ω i).natAbs = (Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) + 1 →
          0 < ω i) := by rfl

/-- Decidability of `IsTypeBRGWordSecond`. -/
instance instDecidablePredIsTypeBRGWordSecond {n : ℕ} :
    DecidablePred (@IsTypeBRGWordSecond n) :=
  fun _ ↦ decidable_of_iff _ isTypeBRGWordSecond_iff.symm

/-- Maximum absolute value $\max_i |\omega_i|$ of a signed word $\omega : \mathrm{Fin}\,n \to
\mathbb{Z}$. -/
def typeBRGWordSecondMax {n : ℕ} (ω : Fin n → ℤ) : ℕ := Finset.univ.sup fun i ↦ (ω i).natAbs

theorem typeBRGWordSecondMax_def {n : ℕ} (ω : Fin n → ℤ) :
    typeBRGWordSecondMax ω = Finset.univ.sup fun i ↦ (ω i).natAbs := by rfl

private theorem isTypeBRGWordSecond_step_all {n : ℕ} {ω : Fin n → ℤ}
    (hω : IsTypeBRGWordSecond ω) (i : Fin n) :
    (ω i).natAbs ≤ (Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) + 1 ∧
      ((ω i).natAbs = (Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) + 1 →
        ω i = (((Finset.univ.filter (· < i)).sup fun j ↦ (ω j).natAbs : ℕ) : ℤ) + 1) := by
  by_cases hi : 0 < i.val
  · rcases hω.2.2 i hi with ⟨habs, hpos⟩
    rw [absZeroLE_iff] at habs
    have hm : (((Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) : ℕ) + 1 : ℤ).natAbs =
        (Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) + 1 := by omega
    rw [hm] at habs; exact ⟨by omega, fun heq ↦ by have := hpos heq; omega⟩
  · have hn0 : 0 < n := Nat.zero_lt_of_lt i.2
    rw [(Fin.ext (Nat.eq_zero_of_not_pos hi) : i = ⟨0, hn0⟩)]
    have hsup : (Finset.univ.filter (· < (⟨0, hn0⟩ : Fin n))).sup (fun j ↦ (ω j).natAbs) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun j hj ↦
        absurd (Finset.mem_filter.mp hj).2 (Nat.not_lt_zero j.1))
    rw [hsup]; rcases hω.2.1 hn0 with h | h <;> rw [h] <;> decide

/-- In any type $B$ restricted growth word of the second kind, every integer
$1 \le m \le \max_j |\omega_j|$ occurs at a unique earliest index $i$ with $|\omega_i| \ge m$, and
at that index $\omega_i = +m > 0$. -/
theorem IsTypeBRGWordSecond.exists_first_pos_eq {n : ℕ} {ω : Fin n → ℤ}
    (hω : IsTypeBRGWordSecond ω) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ typeBRGWordSecondMax ω) :
    ∃ i : Fin n, ω i = (m : ℤ) ∧ ∀ j : Fin n, j < i → (ω j).natAbs < m := by
  have hex : ∃ j : Fin n, m ≤ (ω j).natAbs := by
    by_contra! h
    have : typeBRGWordSecondMax ω ≤ m - 1 := Finset.sup_le fun j _ ↦ by have := h j; omega
    omega
  let S := Finset.univ.filter fun j : Fin n ↦ m ≤ (ω j).natAbs
  have hSne : S.Nonempty := ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
  let i₀ := S.min' hSne
  have hmi₀ : m ≤ (ω i₀).natAbs := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hjlt : ∀ j : Fin n, j < i₀ → (ω j).natAbs < m := fun j hj ↦ by
    by_contra! hjm
    exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩))
  have hsup : (Finset.univ.filter (· < i₀)).sup (fun j ↦ (ω j).natAbs) ≤ m - 1 :=
    Finset.sup_le fun j hj ↦ by have := hjlt j (Finset.mem_filter.mp hj).2; omega
  rcases isTypeBRGWordSecond_step_all hω i₀ with ⟨hle, hpos⟩
  have hval := hpos (by omega)
  exact ⟨i₀, by omega, hjlt⟩

private theorem sup_natAbs_eq_max_on_downClosed {n : ℕ} {ω : Fin n → ℤ}
    (hω : IsTypeBRGWordSecond ω) (s : Finset (Fin n))
    (hdown : ∀ i ∈ s, ∀ j : Fin n, j < i → j ∈ s) :
    ((s.sup fun j ↦ (ω j).natAbs : ℕ) : ℤ) =
      (insert (0 : ℤ) (s.image ω)).max' (Finset.insert_nonempty _ _) := by
  let M := s.sup fun j ↦ (ω j).natAbs
  apply le_antisymm
  · by_cases hM : M = 0
    · change ((M : ℕ) : ℤ) ≤ _; rw [hM, Nat.cast_zero]
      exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
    · rcases hω.exists_first_pos_eq (Nat.pos_of_ne_zero hM)
        (Finset.sup_mono (Finset.subset_univ s)) with ⟨i₀, hi₀, hjlt⟩
      have hi₀_s : i₀ ∈ s := by
        by_contra his
        have hle : M ≤ M - 1 := Finset.sup_le fun j hj ↦ by
          have hne : j ≠ i₀ := fun h ↦ his (h ▸ hj)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hjlt j hlt; omega
          · exact absurd (hdown j hj i₀ hgt) his
        have := Nat.pos_of_ne_zero hM; omega
      exact Finset.le_max' _ (M : ℤ)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i₀, hi₀_s, hi₀⟩))
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.cast_nonneg M
    · rcases Finset.mem_image.mp hx' with ⟨j, hj, rfl⟩
      have hjM : (ω j).natAbs ≤ M := Finset.le_sup (f := fun j ↦ (ω j).natAbs) hj; omega

/-- For any type $B$ restricted growth word of the second kind and position `i`, the prefix
maximum of `|ω j|` (`j < i`) equals the maximum of `0` and the signed prefix entries `ω j`. -/
theorem IsTypeBRGWordSecond.sup_lt_natAbs_eq_max_prefix {n : ℕ} {ω : Fin n → ℤ}
    (hω : IsTypeBRGWordSecond ω) (i : Fin n) :
    (((Finset.univ.filter (· < i)).sup fun j ↦ (ω j).natAbs : ℕ) : ℤ) =
      (insert (0 : ℤ) ((Finset.univ.filter (· < i)).image ω)).max'
        (Finset.insert_nonempty _ _) :=
  sup_natAbs_eq_max_on_downClosed hω _ fun _ hk j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_trans hj (Finset.mem_filter.mp hk).2⟩

/-- For any type $B$ restricted growth word of the second kind, `typeBRGWordSecondMax ω` coincides
with the maximum of `0` and the signed entries `ω i`. -/
theorem IsTypeBRGWordSecond.typeBRGWordSecondMax_eq_max {n : ℕ} {ω : Fin n → ℤ}
    (hω : IsTypeBRGWordSecond ω) :
    (typeBRGWordSecondMax ω : ℤ) =
      (insert (0 : ℤ) (Finset.univ.image ω)).max' (Finset.insert_nonempty _ _) :=
  sup_natAbs_eq_max_on_downClosed hω Finset.univ fun _ _ j _ ↦ Finset.mem_univ j

/-- The finite set $R_{(ii)}^B(n, k)$ of type $B$ restricted growth words of the second kind of
length `n` with maximal entry `k`. -/
def typeBRGWordsSecond (n k : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun ω ↦
    IsTypeBRGWordSecond ω ∧ typeBRGWordSecondMax ω = k

/-- Membership characterization for `typeBRGWordsSecond`. -/
@[simp]
theorem mem_typeBRGWordsSecond {n k : ℕ} {ω : Fin n → ℤ} :
    ω ∈ typeBRGWordsSecond n k ↔ IsTypeBRGWordSecond ω ∧ typeBRGWordSecondMax ω = k := by
  simp only [typeBRGWordsSecond, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  exact fun ⟨hω, _⟩ i ↦ by have := hω.1 i; omega

/-- Verification that `[1, 0, 2, -2, 0, 2, -1]` is a restricted growth word of type $B$ of the
second kind. -/
theorem isTypeBRGWordSecond_example :
    IsTypeBRGWordSecond (![1, 0, 2, -2, 0, 2, -1] : Fin 7 → ℤ) := by decide

/-- Verification that `[1, 0, -2, 2, 0, -2, -1]` is not a restricted growth word of type $B$ of
the second kind. -/
theorem not_isTypeBRGWordSecond_example :
    ¬ IsTypeBRGWordSecond (![1, 0, -2, 2, 0, -2, -1] : Fin 7 → ℤ) := by decide

private def signedWordLabel {n : ℕ} (ω : Fin n → ℤ) (x : pmSet n) : ℤ :=
  if 0 < x.1 then ω (pmAbsFin x) else -ω (pmAbsFin x)

private theorem signedWordLabel_pmNeg {n : ℕ} (ω : Fin n → ℤ) (x : pmSet n) :
    signedWordLabel ω (pmNeg x) = -signedWordLabel ω x := by
  have := (mem_pmSet.mp x.2).1
  simp only [signedWordLabel, val_pmNeg, pmAbsFin_pmNeg]; split_ifs <;> omega

private def typeBRGWordToSignedPart {n : ℕ} (ω : Fin n → ℤ) : SignedSetPartition n where
  toFinpartition := fiberFinpartition (signedWordLabel ω)
  neg_mem_parts hB := by
    rcases mem_parts_fiberFinpartition.mp hB with ⟨x, rfl⟩
    refine mem_parts_fiberFinpartition.mpr ⟨pmNeg x, ?_⟩
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_negPmBlock,
      signedWordLabel_pmNeg]; omega
  zero_block_unique hB₁ hz₁ hB₂ hz₂ := by
    rcases mem_parts_fiberFinpartition.mp hB₁ with ⟨x₁, rfl⟩
    rcases mem_parts_fiberFinpartition.mp hB₂ with ⟨x₂, rfl⟩
    have hzero : ∀ x : pmSet n,
        negPmBlock (Finset.univ.filter fun y ↦ signedWordLabel ω y = signedWordLabel ω x) =
          (Finset.univ.filter fun y ↦ signedWordLabel ω y = signedWordLabel ω x) →
        signedWordLabel ω x = 0 := fun x hz ↦ by
      have hm : pmNeg x ∈ Finset.univ.filter (fun y ↦ signedWordLabel ω y = signedWordLabel ω x) :=
        by rw [← hz, mem_negPmBlock, pmNeg_pmNeg]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, signedWordLabel_pmNeg] at hm; omega
    rw [hzero x₁ hz₁, hzero x₂ hz₂]

private def blockKeyB {n : ℕ} (B : Finset (pmSet n)) : WithTop ℕ :=
  (B.image fun x ↦ x.1.natAbs).min

private theorem blockKeyB_eq {n : ℕ} {B : Finset (pmSet n)} {x : pmSet n} (hx : x ∈ B)
    (hm : ∀ y ∈ B, x.1.natAbs ≤ y.1.natAbs) : blockKeyB B = (x.1.natAbs : WithTop ℕ) :=
  le_antisymm (Finset.min_le (Finset.mem_image_of_mem (fun z : pmSet n ↦ z.1.natAbs) hx))
    (Finset.le_min fun _ hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨y, hyB, rfl⟩; exact Nat.cast_le.mpr (hm y hyB))

private theorem blockKeyB_negPmBlock {n : ℕ} (B : Finset (pmSet n)) :
    blockKeyB (negPmBlock B) = blockKeyB B := by
  simp only [blockKeyB, negPmBlock, Finset.image_image]; congr 2; ext x; simp [val_pmNeg]

private def repBlockIndex {n : ℕ} (P : SignedSetPartition n) (B : Finset (pmSet n)) : ℕ :=
  finsetRank P.repNonzeroBlocks blockKeyB (blockKeyB B)

private theorem repBlockIndex_negPmBlock {n : ℕ} (P : SignedSetPartition n)
    (B : Finset (pmSet n)) : repBlockIndex P (negPmBlock B) = repBlockIndex P B := by
  simp [repBlockIndex, blockKeyB_negPmBlock]

private theorem blockKeyB_injOn {n : ℕ} (P : SignedSetPartition n) :
    Set.InjOn blockKeyB (P.repNonzeroBlocks : Set (Finset (pmSet n))) := by
  intro B₁ hB₁ B₂ hB₂ heq
  rcases SignedSetPartition.mem_repNonzeroBlocks.mp hB₁ with ⟨hBp₁, _, x₁, hx₁, hx₁p, hm₁⟩
  rcases SignedSetPartition.mem_repNonzeroBlocks.mp hB₂ with ⟨hBp₂, _, x₂, hx₂, hx₂p, hm₂⟩
  rw [blockKeyB_eq hx₁ hm₁, blockKeyB_eq hx₂ hm₂, Nat.cast_inj] at heq
  have hxx : x₁ = x₂ := Subtype.ext (by omega)
  exact (P.part_eq_of_mem hBp₁ hx₁).symm.trans (hxx ▸ P.part_eq_of_mem hBp₂ hx₂)

private def signedPartToTypeBRGWord {n : ℕ} (P : SignedSetPartition n) (j : Fin n) : ℤ :=
  if negPmBlock (P.part (posMemPmSet j)) = P.part (posMemPmSet j) then 0
  else if P.IsRepNonzeroBlock (P.part (posMemPmSet j)) then
    (repBlockIndex P (P.part (posMemPmSet j)) : ℤ)
  else -(repBlockIndex P (P.part (posMemPmSet j)) : ℤ)

private theorem signedWordLabel_signedPartToTypeBRGWord {n : ℕ}
    (P : SignedSetPartition n) (x : pmSet n) :
    signedWordLabel (signedPartToTypeBRGWord P) x =
      if negPmBlock (P.part x) = P.part x then 0
      else if P.IsRepNonzeroBlock (P.part x) then (repBlockIndex P (P.part x) : ℤ)
      else -(repBlockIndex P (P.part x) : ℤ) := by
  have hx_nz := (mem_pmSet.mp x.2).1
  by_cases hxpos : 0 < x.1
  · have hx_eq : posMemPmSet (pmAbsFin x) = x := by
      ext; simp only [val_posMemPmSet, val_pmAbsFin]; omega
    simp only [signedWordLabel, hxpos, ↓reduceIte, signedPartToTypeBRGWord, hx_eq]
  · have hx_eq : posMemPmSet (pmAbsFin x) = pmNeg x := by
      ext; simp only [val_posMemPmSet, val_pmNeg, val_pmAbsFin]; omega
    simp only [signedWordLabel, hxpos, ↓reduceIte, signedPartToTypeBRGWord, hx_eq, P.part_pmNeg,
      negPmBlock_negPmBlock, repBlockIndex_negPmBlock]
    by_cases hz : negPmBlock (P.part x) = P.part x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz.symm), ite_eq_left_of_eq_true _ _ (eq_true hz),
        neg_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hz)),
        ite_eq_right_of_eq_false _ _ (eq_false hz)]
      have hiff := P.isRepNonzeroBlock_iff_not_neg (P.part_mem.mpr (Finset.mem_univ x)) hz
      by_cases hr : P.IsRepNonzeroBlock (P.part x)
      · have hnr : ¬ P.IsRepNonzeroBlock (negPmBlock (P.part x)) := hiff.mp hr
        simp only [hr, hnr, ↓reduceIte, neg_neg]
      · have hr' : P.IsRepNonzeroBlock (negPmBlock (P.part x)) := by tauto
        simp only [hr, hr', ↓reduceIte]

private theorem isTypeBRGWordSecond_signedPartToTypeBRGWord {n : ℕ}
    (P : SignedSetPartition n) :
    IsTypeBRGWordSecond (signedPartToTypeBRGWord P) ∧
      typeBRGWordSecondMax (signedPartToTypeBRGWord P) = #P.repNonzeroBlocks := by
  have hrep_bnd : ∀ B ∈ P.repNonzeroBlocks,
      1 ≤ repBlockIndex P B ∧ repBlockIndex P B ≤ #P.repNonzeroBlocks :=
    fun B hB ↦ finsetRank_pos_le hB
  have hω_le : ∀ i : Fin n, (signedPartToTypeBRGWord P i).natAbs ≤ #P.repNonzeroBlocks := by
    intro i; dsimp only [signedPartToTypeBRGWord]; split_ifs with hz hrep
    · simp
    · exact (hrep_bnd _ (SignedSetPartition.mem_repNonzeroBlocks.mpr hrep)).2
    · have hiff := P.isRepNonzeroBlock_iff_not_neg (P.part_mem.mpr (Finset.mem_univ _)) hz
      have hr' : negPmBlock (P.part (posMemPmSet i)) ∈ P.repNonzeroBlocks :=
        SignedSetPartition.mem_repNonzeroBlocks.mpr (by tauto)
      simpa [repBlockIndex_negPmBlock] using (hrep_bnd _ hr').2
  have hk_le : #P.repNonzeroBlocks ≤ n := by
    rw [P.card_repNonzeroBlocks]
    have hle : #P.parts ≤ #(Finset.univ : Finset (pmSet n)) := P.card_parts_le_card
    rw [Finset.card_univ, Fintype.card_coe, card_pmSet] at hle; omega
  have hval_min : ∀ C ∈ P.repNonzeroBlocks, ∀ xC ∈ C, 0 < xC.1 →
      signedPartToTypeBRGWord P (pmAbsFin xC) = (repBlockIndex P C : ℤ) := by
    intro C hCr xC hxC hxCpos
    have hxC_eq : posMemPmSet (pmAbsFin xC) = xC := by
      ext; simp only [val_posMemPmSet, val_pmAbsFin]; omega
    have hrepC := SignedSetPartition.mem_repNonzeroBlocks.mp hCr
    have hpart : P.part (posMemPmSet (pmAbsFin xC)) = C :=
      hxC_eq.symm ▸ P.part_eq_of_mem hrepC.1 hxC
    simp only [signedPartToTypeBRGWord, hpart, hrepC.2.1, hrepC, ↓reduceIte]
  refine ⟨⟨fun i ↦ le_trans (hω_le i) hk_le, ?_, ?_⟩, ?_⟩
  · intro h0; dsimp only [signedPartToTypeBRGWord]; split_ifs with hz hrep
    · exact Or.inl rfl
    · right
      have hk1 : blockKeyB (P.part (posMemPmSet ⟨0, h0⟩)) = ((1 : ℕ) : WithTop ℕ) := by
        have h1 : (posMemPmSet (⟨0, h0⟩ : Fin n)).1.natAbs = 1 := by
          rw [val_posMemPmSet]; dsimp only; omega
        rw [← h1]; refine blockKeyB_eq (P.mem_part (Finset.mem_univ _)) fun y _ ↦ ?_
        have := (mem_pmSet.mp y.2).1; rw [h1]; omega
      have hle1 : repBlockIndex P (P.part (posMemPmSet ⟨0, h0⟩)) ≤ 1 :=
        finsetRank_step (blockKeyB_injOn P) (SignedSetPartition.mem_repNonzeroBlocks.mpr hrep)
          (M := 0) fun C hCr hlt ↦ by
            rcases (SignedSetPartition.mem_repNonzeroBlocks.mp hCr).2.2 with ⟨c, hc, _, hcm⟩
            rw [hk1, blockKeyB_eq hc hcm, Nat.cast_lt] at hlt
            have := (mem_pmSet.mp c.2).1; omega
      have := (hrep_bnd _ (SignedSetPartition.mem_repNonzeroBlocks.mpr hrep)).1; omega
    · exfalso; refine hrep ⟨P.part_mem.mpr (Finset.mem_univ _), hz, posMemPmSet ⟨0, h0⟩,
        P.mem_part (Finset.mem_univ _), by simp [val_posMemPmSet], fun y _ ↦ ?_⟩
      have := (mem_pmSet.mp y.2).1; simp only [val_posMemPmSet]; omega
  · intro i _
    set M := (Finset.univ.filter (· < i)).sup fun j ↦ (signedPartToTypeBRGWord P j).natAbs
    have hMp : (((M : ℕ) + 1 : ℤ)).natAbs = M + 1 := by omega
    by_cases hz : negPmBlock (P.part (posMemPmSet i)) = P.part (posMemPmSet i)
    · have h0 : signedPartToTypeBRGWord P i = 0 := by
        dsimp only [signedPartToTypeBRGWord]; rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
      rw [h0, absZeroLE_iff, hMp]; exact ⟨Or.inl (by omega), by simp⟩
    · let B₀ := if P.IsRepNonzeroBlock (P.part (posMemPmSet i)) then P.part (posMemPmSet i)
        else negPmBlock (P.part (posMemPmSet i))
      have hB₀r : B₀ ∈ P.repNonzeroBlocks := by
        rw [SignedSetPartition.mem_repNonzeroBlocks]; dsimp only [B₀]
        have hiff := P.isRepNonzeroBlock_iff_not_neg (P.part_mem.mpr (Finset.mem_univ _)) hz
        split_ifs with hr <;> [exact hr; tauto]
      have hωabs : (signedPartToTypeBRGWord P i).natAbs = repBlockIndex P B₀ := by
        dsimp only [signedPartToTypeBRGWord, B₀]; split_ifs <;> simp [repBlockIndex_negPmBlock]
      rcases (SignedSetPartition.mem_repNonzeroBlocks.mp hB₀r).2.2 with ⟨x₀, hx₀, hx₀p, hx₀m⟩
      have hx₀_le : pmAbsFin x₀ ≤ i := by
        rw [Fin.le_def, val_pmAbsFin]
        by_cases hr : P.IsRepNonzeroBlock (P.part (posMemPmSet i))
        · have hm : posMemPmSet i ∈ B₀ := by
            dsimp only [B₀]; simp only [hr, ↓reduceIte]; exact P.mem_part (Finset.mem_univ _)
          have := hx₀m (posMemPmSet i) hm; rw [val_posMemPmSet] at this; omega
        · have hm : negMemPmSet i ∈ B₀ := by
            dsimp only [B₀]; simp only [hr, ↓reduceIte, mem_negPmBlock, pmNeg_negMemPmSet]
            exact P.mem_part (Finset.mem_univ _)
          have := hx₀m (negMemPmSet i) hm; rw [val_negMemPmSet] at this; omega
      have hωx₀ := hval_min B₀ hB₀r x₀ hx₀ hx₀p
      rcases lt_or_eq_of_le hx₀_le with hlt | heq
      · have h1 : (signedPartToTypeBRGWord P (pmAbsFin x₀)).natAbs ≤ M :=
          Finset.le_sup (f := fun j ↦ (signedPartToTypeBRGWord P j).natAbs)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        rw [hωx₀] at h1; rw [absZeroLE_iff, hMp, hωabs]
        exact ⟨Or.inl (by omega), fun h ↦ by omega⟩
      · have hωi : signedPartToTypeBRGWord P i = (repBlockIndex P B₀ : ℤ) := by
          simpa [heq] using hωx₀
        have hstep : repBlockIndex P B₀ ≤ M + 1 := finsetRank_step (blockKeyB_injOn P) hB₀r
          fun C hCr hltC ↦ by
            rcases (SignedSetPartition.mem_repNonzeroBlocks.mp hCr).2.2 with ⟨xC, hxC, hxCp, hxCm⟩
            rw [blockKeyB_eq hxC hxCm, blockKeyB_eq hx₀ hx₀m, Nat.cast_lt] at hltC
            have hjC : pmAbsFin xC < i := by
              rw [← heq, Fin.lt_def, val_pmAbsFin, val_pmAbsFin]
              have := (mem_pmSet.mp xC.2).1; omega
            have hsup : (signedPartToTypeBRGWord P (pmAbsFin xC)).natAbs ≤ M :=
              Finset.le_sup (f := fun j ↦ (signedPartToTypeBRGWord P j).natAbs)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC⟩)
            rwa [hval_min C hCr xC hxC hxCp] at hsup
        have hpos_idx := (hrep_bnd B₀ hB₀r).1
        rw [absZeroLE_iff, hMp, hωi]
        have habs_c : ((repBlockIndex P B₀ : ℤ)).natAbs = repBlockIndex P B₀ := by omega
        rw [habs_c]; refine ⟨?_, fun _ ↦ by omega⟩
        rcases lt_or_eq_of_le hstep with h | h <;> [left; right] <;> omega
  · apply le_antisymm (Finset.sup_le fun i _ ↦ hω_le i)
    refine card_le_of_injOn_icc (finsetRank_injOn (blockKeyB_injOn P)) fun C hCr ↦ ?_
    rcases (SignedSetPartition.mem_repNonzeroBlocks.mp hCr).2.2 with ⟨xC, hxC, hxCp, _⟩
    have hωC : (signedPartToTypeBRGWord P (pmAbsFin xC)).natAbs = repBlockIndex P C := by
      rw [hval_min C hCr xC hxC hxCp]; rfl
    have hsup : (signedPartToTypeBRGWord P (pmAbsFin xC)).natAbs ≤
        Finset.univ.sup (fun j ↦ (signedPartToTypeBRGWord P j).natAbs) :=
      Finset.le_sup (f := fun j ↦ (signedPartToTypeBRGWord P j).natAbs) (Finset.mem_univ _)
    rw [hωC] at hsup
    exact ⟨(hrep_bnd C hCr).1, hsup⟩

private theorem repNonzeroBlocks_typeBRGWordToSignedPart {n : ℕ} {ω : Fin n → ℤ}
    (hω : IsTypeBRGWordSecond ω) :
    (typeBRGWordToSignedPart ω).repNonzeroBlocks =
      (Finset.Icc 1 (typeBRGWordSecondMax ω)).image
        (fun m : ℕ ↦ Finset.univ.filter fun y : pmSet n ↦ signedWordLabel ω y = (m : ℤ)) := by
  let P := typeBRGWordToSignedPart ω
  let F : ℕ → Finset (pmSet n) :=
    fun m ↦ Finset.univ.filter fun y : pmSet n ↦ signedWordLabel ω y = (m : ℤ)
  have hF_rep : ∀ m ∈ Finset.Icc 1 (typeBRGWordSecondMax ω), P.IsRepNonzeroBlock (F m) := by
    intro m hm
    rcases hω.exists_first_pos_eq (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 with
      ⟨i₀, hi₀, hjlt⟩
    have hx₀_l : signedWordLabel ω (posMemPmSet i₀) = (m : ℤ) := by
      simp [signedWordLabel, val_posMemPmSet, hi₀]
    have hFm_p : F m ∈ P.parts := mem_parts_fiberFinpartition.mpr
      ⟨posMemPmSet i₀, by simp [F, hx₀_l]⟩
    have hFm_nz : negPmBlock (F m) ≠ F m := fun hz ↦ by
      have hmem : pmNeg (posMemPmSet i₀) ∈ F m := by
        rw [← hz, mem_negPmBlock, pmNeg_pmNeg]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_l⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, signedWordLabel_pmNeg,
        hx₀_l] at hmem
      have := (Finset.mem_Icc.mp hm).1; omega
    refine ⟨hFm_p, hFm_nz, posMemPmSet i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_l⟩,
      by simp [val_posMemPmSet], fun y hy ↦ ?_⟩
    have hyl := (Finset.mem_filter.mp hy).2
    have hyabs : (ω (pmAbsFin y)).natAbs = m := by
      simp only [signedWordLabel] at hyl; split_ifs at hyl <;> omega
    have hi₀_le : i₀ ≤ pmAbsFin y := by by_contra! hlt; have := hjlt (pmAbsFin y) hlt; omega
    rw [Fin.le_def, val_pmAbsFin] at hi₀_le
    have := (mem_pmSet.mp y.2).1; rw [val_posMemPmSet]; omega
  ext B; rw [SignedSetPartition.mem_repNonzeroBlocks, Finset.mem_image]
  refine ⟨fun hrep ↦ ?_, fun ⟨m, hm, hB⟩ ↦ hB ▸ hF_rep m hm⟩
  rcases hrep with ⟨hBp, hnez, x, hx, hxpos, hxmin⟩
  rcases mem_parts_fiberFinpartition.mp hBp with ⟨x₁, rfl⟩
  set v := signedWordLabel ω x₁
  have hv_nz : v ≠ 0 := fun hv0 ↦ hnez (by
    ext y; simp only [mem_negPmBlock, Finset.mem_filter, Finset.mem_univ, true_and,
      signedWordLabel_pmNeg]; omega)
  have hv_le : v.natAbs ≤ typeBRGWordSecondMax ω := by
    have habs : v.natAbs = (ω (pmAbsFin x₁)).natAbs := by
      simp only [v, signedWordLabel]; split_ifs <;> simp
    rw [habs, typeBRGWordSecondMax_def]
    exact Finset.le_sup (f := fun j ↦ (ω j).natAbs) (Finset.mem_univ _)
  have hm_mem : v.natAbs ∈ Finset.Icc 1 (typeBRGWordSecondMax ω) :=
    Finset.mem_Icc.mpr ⟨by omega, hv_le⟩
  by_cases hvpos : 0 < v
  · refine ⟨v.natAbs, hm_mem, ?_⟩
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · exfalso
    have hneg_eq : negPmBlock (Finset.univ.filter fun y ↦ signedWordLabel ω y = v) =
        F v.natAbs := by
      ext y; simp only [F, mem_negPmBlock, Finset.mem_filter, Finset.mem_univ, true_and,
        signedWordLabel_pmNeg]; omega
    exact (P.isRepNonzeroBlock_iff_not_neg hBp hnez).mp ⟨hBp, hnez, x, hx, hxpos, hxmin⟩
      (hneg_eq.symm ▸ hF_rep v.natAbs hm_mem)

/-- Bijection between type $B$ restricted growth words of the second kind in $R_{(ii)}^B(n, k)$
and signed set partitions of $[\pm n]$ with `k` representative non-zero blocks. -/
def typeBRGWordSecondEquiv (n k : ℕ) :
    {ω : Fin n → ℤ // ω ∈ typeBRGWordsSecond n k} ≃
      {P : SignedSetPartition n // #P.repNonzeroBlocks = k} where
  toFun ω := ⟨typeBRGWordToSignedPart ω.1, by
    rcases ω with ⟨ω, hωmem⟩; rcases mem_typeBRGWordsSecond.mp hωmem with ⟨hω, rfl⟩
    rw [repNonzeroBlocks_typeBRGWordToSignedPart hω]
    let F : ℕ → Finset (pmSet n) :=
      fun m ↦ Finset.univ.filter fun y : pmSet n ↦ signedWordLabel ω y = (m : ℤ)
    have hinj : Set.InjOn F (Finset.Icc 1 (typeBRGWordSecondMax ω) : Set ℕ) := by
      intro m₁ hm₁ m₂ _ hFm
      rcases hω.exists_first_pos_eq (Finset.mem_Icc.mp hm₁).1 (Finset.mem_Icc.mp hm₁).2 with
        ⟨i₀, hi₀, _⟩
      have hx₁ : posMemPmSet i₀ ∈ F m₁ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [signedWordLabel, val_posMemPmSet, hi₀]⟩
      rw [hFm] at hx₁
      have hx₂ := (Finset.mem_filter.mp hx₁).2
      have hpos₀ : 0 < (posMemPmSet i₀).1 := by simp [val_posMemPmSet]
      simp only [signedWordLabel, hpos₀, ↓reduceIte, pmAbsFin_posMemPmSet, hi₀] at hx₂
      omega
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega⟩
  invFun P := ⟨signedPartToTypeBRGWord P.1, mem_typeBRGWordsSecond.mpr
    ⟨(isTypeBRGWordSecond_signedPartToTypeBRGWord P.1).1,
      (isTypeBRGWordSecond_signedPartToTypeBRGWord P.1).2.trans P.2⟩⟩
  left_inv ω := by
    rcases ω with ⟨ω, hωmem⟩; rcases mem_typeBRGWordsSecond.mp hωmem with ⟨hω, _⟩
    ext j
    change signedPartToTypeBRGWord (typeBRGWordToSignedPart ω) j = ω j
    let K := typeBRGWordSecondMax ω
    let F : ℕ → Finset (pmSet n) :=
      fun m ↦ Finset.univ.filter fun y : pmSet n ↦ signedWordLabel ω y = (m : ℤ)
    have hB_eq : (typeBRGWordToSignedPart ω).part (posMemPmSet j) =
        Finset.univ.filter (fun y ↦ signedWordLabel ω y = ω j) := by
      change (fiberFinpartition (signedWordLabel ω)).part (posMemPmSet j) = _
      rw [part_fiberFinpartition]
      have hlbl : signedWordLabel ω (posMemPmSet j) = ω j := by
        simp [signedWordLabel, val_posMemPmSet]
      rw [hlbl]
    have hrep_set : (typeBRGWordToSignedPart ω).repNonzeroBlocks = (Finset.Icc 1 K).image F :=
      repNonzeroBlocks_typeBRGWordToSignedPart hω
    by_cases hω0 : ω j = 0
    · have hz : negPmBlock ((typeBRGWordToSignedPart ω).part (posMemPmSet j)) =
          (typeBRGWordToSignedPart ω).part (posMemPmSet j) := by
        ext y; simp only [hB_eq, hω0, mem_negPmBlock, Finset.mem_filter, Finset.mem_univ,
          true_and, signedWordLabel_pmNeg]; omega
      dsimp only [signedPartToTypeBRGWord]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hz), hω0]
    · have hm_mem : (ω j).natAbs ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr
        ⟨by omega, Finset.le_sup (f := fun i ↦ (ω i).natAbs) (Finset.mem_univ j)⟩
      have hmono : ∀ m₁ ∈ Finset.Icc 1 K, ∀ m₂ ∈ Finset.Icc 1 K,
          m₁ < m₂ → blockKeyB (F m₁) < blockKeyB (F m₂) := by
        intro m₁ hm₁ m₂ hm₂ hlt
        rcases hω.exists_first_pos_eq (Finset.mem_Icc.mp hm₁).1 (Finset.mem_Icc.mp hm₁).2 with
          ⟨i₁, hi₁, hj₁⟩
        rcases hω.exists_first_pos_eq (Finset.mem_Icc.mp hm₂).1 (Finset.mem_Icc.mp hm₂).2 with
          ⟨i₂, hi₂, hj₂⟩
        have hminF : ∀ (m : ℕ) (i₀ : Fin n), ω i₀ = (m : ℤ) → (∀ y < i₀, (ω y).natAbs < m) →
            blockKeyB (F m) = ((i₀.1 + 1 : ℕ) : WithTop ℕ) := fun m i₀ hi₀ hjm ↦ by
          have hx₀ : posMemPmSet i₀ ∈ F m := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [signedWordLabel, val_posMemPmSet, hi₀]⟩
          have habs₀ : (posMemPmSet i₀).1.natAbs = i₀.1 + 1 := by rw [val_posMemPmSet]; omega
          rw [← habs₀]; refine blockKeyB_eq hx₀ fun b hb ↦ ?_
          have hbl := (Finset.mem_filter.mp hb).2
          have hbabs : (ω (pmAbsFin b)).natAbs = m := by
            simp only [signedWordLabel] at hbl; split_ifs at hbl <;> omega
          have hle : i₀ ≤ pmAbsFin b := by by_contra! h; have := hjm (pmAbsFin b) h; omega
          rw [Fin.le_def, val_pmAbsFin] at hle
          have := (mem_pmSet.mp b.2).1; rw [habs₀]; omega
        rw [hminF m₁ i₁ hi₁ hj₁, hminF m₂ i₂ hi₂ hj₂, Nat.cast_lt]
        have hlt_idx : i₁ < i₂ := by
          by_contra! hle; rcases lt_or_eq_of_le hle with h | h
          · have := hj₁ i₂ h; omega
          · rw [← h] at hi₁; omega
        rw [Fin.lt_def] at hlt_idx; omega
      have hidx : repBlockIndex (typeBRGWordToSignedPart ω) (F (ω j).natAbs) = (ω j).natAbs := by
        dsimp only [repBlockIndex]; rw [hrep_set]; exact finsetRank_image_icc hmono hm_mem
      have hF_rep : (typeBRGWordToSignedPart ω).IsRepNonzeroBlock (F (ω j).natAbs) := by
        rw [← SignedSetPartition.mem_repNonzeroBlocks, hrep_set]
        exact Finset.mem_image.mpr ⟨(ω j).natAbs, hm_mem, rfl⟩
      by_cases hpos : 0 < ω j
      · have hBF : (typeBRGWordToSignedPart ω).part (posMemPmSet j) = F (ω j).natAbs := by
          ext y; simp only [hB_eq, F, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        dsimp only [signedPartToTypeBRGWord]
        rw [hBF, ite_eq_right_of_eq_false _ _ (eq_false hF_rep.2.1),
          ite_eq_left_of_eq_true _ _ (eq_true hF_rep), hidx]
        omega
      · have hBF : negPmBlock ((typeBRGWordToSignedPart ω).part (posMemPmSet j)) =
            F (ω j).natAbs := by
          ext y; simp only [hB_eq, F, mem_negPmBlock, Finset.mem_filter, Finset.mem_univ,
            true_and, signedWordLabel_pmNeg]; omega
        have hB_nz : negPmBlock ((typeBRGWordToSignedPart ω).part (posMemPmSet j)) ≠
            (typeBRGWordToSignedPart ω).part (posMemPmSet j) := by
          have := hF_rep.2.1; rw [← hBF, negPmBlock_negPmBlock] at this; exact this.symm
        have hnrep : ¬ (typeBRGWordToSignedPart ω).IsRepNonzeroBlock
            ((typeBRGWordToSignedPart ω).part (posMemPmSet j)) := fun hr ↦
          ((typeBRGWordToSignedPart ω).isRepNonzeroBlock_iff_not_neg
            ((typeBRGWordToSignedPart ω).part_mem.mpr (Finset.mem_univ _)) hB_nz).mp hr
            (hBF ▸ hF_rep)
        have hidxB : repBlockIndex (typeBRGWordToSignedPart ω)
            ((typeBRGWordToSignedPart ω).part (posMemPmSet j)) = (ω j).natAbs := by
          rw [← repBlockIndex_negPmBlock, hBF, hidx]
        dsimp only [signedPartToTypeBRGWord]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hB_nz),
          ite_eq_right_of_eq_false _ _ (eq_false hnrep), hidxB]
        omega
  right_inv P := by
    ext : 1; apply SignedSetPartition.ext_of_part; intro x
    change (fiberFinpartition (signedWordLabel (signedPartToTypeBRGWord P.1))).part x = P.1.part x
    rw [part_fiberFinpartition]; ext y; rw [Finset.mem_filter]
    refine ⟨fun ⟨_, hxy⟩ ↦ ?_, fun hy ↦ ⟨Finset.mem_univ y, ?_⟩⟩
    · rw [signedWordLabel_signedPartToTypeBRGWord,
        signedWordLabel_signedPartToTypeBRGWord] at hxy
      have hx_p := P.1.part_mem.mpr (Finset.mem_univ x)
      have hy_p := P.1.part_mem.mpr (Finset.mem_univ y)
      have hidx_pos : ∀ C ∈ P.1.parts, negPmBlock C ≠ C → 0 < repBlockIndex P.1 C := by
        intro C hCp hCnz
        by_cases hCr : P.1.IsRepNonzeroBlock C
        · exact (finsetRank_pos_le (SignedSetPartition.mem_repNonzeroBlocks.mpr hCr)).1
        · have hiff := P.1.isRepNonzeroBlock_iff_not_neg hCp hCnz
          rw [← repBlockIndex_negPmBlock]
          exact (finsetRank_pos_le (SignedSetPartition.mem_repNonzeroBlocks.mpr (by tauto))).1
      have hpart_eq : P.1.part y = P.1.part x := by
        by_cases hzy : negPmBlock (P.1.part y) = P.1.part y
        · by_cases hzx : negPmBlock (P.1.part x) = P.1.part x
          · exact P.1.zero_block_unique hy_p hzy hx_p hzx
          · exfalso; simp only [hzy, hzx, ↓reduceIte] at hxy
            have := hidx_pos _ hx_p hzx; split_ifs at hxy <;> omega
        · by_cases hzx : negPmBlock (P.1.part x) = P.1.part x
          · exfalso; simp only [hzy, hzx, ↓reduceIte] at hxy
            have := hidx_pos _ hy_p hzy; split_ifs at hxy <;> omega
          · simp only [hzy, hzx, ↓reduceIte] at hxy
            have hp_x := hidx_pos _ hx_p hzx; have hp_y := hidx_pos _ hy_p hzy
            by_cases hry : P.1.IsRepNonzeroBlock (P.1.part y) <;>
              by_cases hrx : P.1.IsRepNonzeroBlock (P.1.part x) <;>
              simp only [hry, hrx, ↓reduceIte] at hxy
            · exact finsetRank_injOn (blockKeyB_injOn P.1)
                (SignedSetPartition.mem_repNonzeroBlocks.mpr hry)
                (SignedSetPartition.mem_repNonzeroBlocks.mpr hrx)
                (by change repBlockIndex P.1 _ = repBlockIndex P.1 _; omega)
            · omega
            · omega
            · have hiy := P.1.isRepNonzeroBlock_iff_not_neg hy_p hzy
              have hix := P.1.isRepNonzeroBlock_iff_not_neg hx_p hzx
              have hry' : P.1.IsRepNonzeroBlock (negPmBlock (P.1.part y)) := by tauto
              have hrx' : P.1.IsRepNonzeroBlock (negPmBlock (P.1.part x)) := by tauto
              have hneg := finsetRank_injOn (blockKeyB_injOn P.1)
                (SignedSetPartition.mem_repNonzeroBlocks.mpr hry')
                (SignedSetPartition.mem_repNonzeroBlocks.mpr hrx')
                (by change repBlockIndex P.1 _ = repBlockIndex P.1 _
                    rw [repBlockIndex_negPmBlock, repBlockIndex_negPmBlock]; omega)
              simpa using congrArg negPmBlock hneg
      rw [← hpart_eq]; exact P.1.mem_part (Finset.mem_univ y)
    · rw [signedWordLabel_signedPartToTypeBRGWord, signedWordLabel_signedPartToTypeBRGWord,
        P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ x)) hy]

/-- The cardinality of $R_{(ii)}^B(n, k)$ equals the Stirling number of type $B$ of the second
kind $S^B(n, k)$. -/
theorem card_typeBRGWordsSecond (n k : ℕ) :
    #(typeBRGWordsSecond n k) = typeBStirlingSecond n k := by
  have hcard := Fintype.card_congr (typeBRGWordSecondEquiv n k)
  rw [Fintype.card_coe, Fintype.card_subtype] at hcard; exact hcard

/-- A restricted growth word of type $B$ of the second kind is $r$-distinguished if $r \le n$ and
its first $r$ entries are $1, 2, \dots, r$ in increasing order. -/
def IsTypeBRRGWordSecond {n : ℕ} (r : ℕ) (ω : Fin n → ℤ) : Prop :=
  IsTypeBRGWordSecond ω ∧ ∃ hr : r ≤ n, ∀ i : Fin r, ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ =
    (i.1 : ℤ) + 1

/-- Unfolding equivalence for `IsTypeBRRGWordSecond`. -/
@[simp]
theorem isTypeBRRGWordSecond_iff {n r : ℕ} {ω : Fin n → ℤ} :
    IsTypeBRRGWordSecond r ω ↔
      IsTypeBRGWordSecond ω ∧
        ∃ hr : r ≤ n, ∀ i : Fin r, ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = (i.1 : ℤ) + 1 := by rfl

/-- Decidability of `IsTypeBRRGWordSecond`. -/
instance instDecidablePredIsTypeBRRGWordSecond {n : ℕ} (r : ℕ) :
    DecidablePred (@IsTypeBRRGWordSecond n r) :=
  fun _ ↦ decidable_of_iff _ isTypeBRRGWordSecond_iff.symm

/-- The finite set $R_{(ii)}^B(n, k, r)$ of $r$-distinguished restricted growth words of type $B$
of the second kind of length `n` and maximal entry `k`. -/
def typeBRRGWordsSecond (n k r : ℕ) : Finset (Fin n → ℤ) :=
  (typeBRGWordsSecond n k).filter (IsTypeBRRGWordSecond r)

/-- Membership characterization for `typeBRRGWordsSecond`. -/
@[simp]
theorem mem_typeBRRGWordsSecond {n k r : ℕ} {ω : Fin n → ℤ} :
    ω ∈ typeBRRGWordsSecond n k r ↔ ω ∈ typeBRGWordsSecond n k ∧ IsTypeBRRGWordSecond r ω := by
  simp [typeBRRGWordsSecond]

private theorem isTypeBRRGWordSecond_iff_isRDistinguished {n k r : ℕ}
    (ω : {ω : Fin n → ℤ // ω ∈ typeBRGWordsSecond n k}) :
    IsTypeBRRGWordSecond r ω.1 ↔ (typeBRGWordSecondEquiv n k ω).1.IsRDistinguished r := by
  have hω : IsTypeBRGWordSecond ω.1 := (mem_typeBRGWordsSecond.mp ω.2).1
  let P := (typeBRGWordSecondEquiv n k ω).1
  have hpart_iff : ∀ x y : pmSet n,
      P.part x = P.part y ↔ signedWordLabel ω.1 x = signedWordLabel ω.1 y := by
    intro x y
    change (fiberFinpartition (signedWordLabel ω.1)).part x =
      (fiberFinpartition (signedWordLabel ω.1)).part y ↔ _
    rw [part_fiberFinpartition, part_fiberFinpartition]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have hx : x ∈ Finset.univ.filter (fun z ↦ signedWordLabel ω.1 z = signedWordLabel ω.1 x) :=
      by simp
    rw [h] at hx; exact (Finset.mem_filter.mp hx).2
  refine ⟨fun ⟨_, hr, hpref⟩ ↦ ⟨hr, fun x y hx hy hp ↦ ?_⟩, fun ⟨hr, hinj⟩ ↦ ⟨hω, hr, ?_⟩⟩
  · have hlabel : ∀ z : pmSet n, z.1.natAbs ≤ r → signedWordLabel ω.1 z = z.1 := fun z hz ↦ by
      have hznz := (mem_pmSet.mp z.2).1
      have hlt : (pmAbsFin z).1 < r := by rw [val_pmAbsFin]; omega
      have hωz := hpref ⟨(pmAbsFin z).1, hlt⟩
      have hfin : (⟨(pmAbsFin z).1, Nat.lt_of_lt_of_le hlt hr⟩ : Fin n) = pmAbsFin z := Fin.ext rfl
      rw [hfin, val_pmAbsFin] at hωz; simp only [signedWordLabel, hωz]; split_ifs <;> omega
    have hxy := (hpart_iff x y).mp hp; rw [hlabel x hx, hlabel y hy] at hxy; exact Subtype.ext hxy
  · intro ⟨m, hm⟩; revert hm; refine Nat.strong_induction_on m fun m ih hm ↦ ?_
    let i : Fin n := ⟨m, Nat.lt_of_lt_of_le hm hr⟩
    let x := posMemPmSet i
    have hx_abs : x.1.natAbs ≤ r := by simp only [x, i, val_posMemPmSet]; omega
    have hM : (Finset.univ.filter (· < i)).sup (fun j ↦ (ω.1 j).natAbs) = m := by
      apply le_antisymm
      · refine Finset.sup_le fun j hj ↦ ?_
        have hjlt : j.1 < m := (Finset.mem_filter.mp hj).2
        have hjr : j.1 < r := lt_of_lt_of_le hjlt (le_of_lt hm)
        have hfin : (⟨j.1, Nat.lt_of_lt_of_le hjr hr⟩ : Fin n) = j := Fin.ext rfl
        have hval := ih j.1 hjlt hjr; rw [hfin] at hval; omega
      · by_cases hm0 : m = 0
        · omega
        · let j₀ : Fin n := ⟨m - 1, by omega⟩
          have hj₀_mem : j₀ ∈ Finset.univ.filter (· < i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by simp only [j₀, i, Fin.lt_def]; omega⟩
          have hval : ω.1 j₀ = ((m - 1 : ℕ) : ℤ) + 1 := ih (m - 1) (by omega) (by omega)
          have hle : (ω.1 j₀).natAbs ≤ (Finset.univ.filter (· < i)).sup (fun j ↦ (ω.1 j).natAbs) :=
            Finset.le_sup (f := fun j ↦ (ω.1 j).natAbs) hj₀_mem
          rw [hval] at hle; omega
    rcases isTypeBRGWordSecond_step_all hω i with ⟨hle, hpos⟩
    rw [hM] at hle hpos
    by_cases heq : (ω.1 i).natAbs = m + 1
    · exact hpos heq
    · exfalso; by_cases h0 : ω.1 i = 0
      · have hp : P.part x = P.part (pmNeg x) := by
          rw [hpart_iff, signedWordLabel_pmNeg]; simp [x, signedWordLabel, val_posMemPmSet, h0]
        exact pmNeg_ne_self x (hinj x (pmNeg x) hx_abs (by simpa using hx_abs) hp).symm
      · let j₀ := (ω.1 i).natAbs - 1
        have hj₀_lt : j₀ < m := by omega
        have hj₀_r : j₀ < r := lt_of_lt_of_le hj₀_lt (le_of_lt hm)
        let j : Fin n := ⟨j₀, Nat.lt_of_lt_of_le hj₀_r hr⟩
        have hωj : ω.1 j = (j₀ : ℤ) + 1 := ih j₀ hj₀_lt hj₀_r
        by_cases hsign : 0 < ω.1 i
        · have hp : P.part x = P.part (posMemPmSet j) := by
            rw [hpart_iff]; simp only [x, signedWordLabel, val_posMemPmSet, pmAbsFin_posMemPmSet]
            split_ifs <;> omega
          have hj_abs : (posMemPmSet j).1.natAbs ≤ r := by simp only [j, val_posMemPmSet]; omega
          have hxj := congrArg Subtype.val (hinj x (posMemPmSet j) hx_abs hj_abs hp)
          simp only [x, i, j, val_posMemPmSet] at hxj; omega
        · have hp : P.part x = P.part (negMemPmSet j) := by
            rw [hpart_iff]; simp only [x, signedWordLabel, val_posMemPmSet, val_negMemPmSet,
              pmAbsFin_posMemPmSet, pmAbsFin_negMemPmSet]
            split_ifs <;> omega
          have hj_abs : (negMemPmSet j).1.natAbs ≤ r := by simp only [j, val_negMemPmSet]; omega
          have hxj := congrArg Subtype.val (hinj x (negMemPmSet j) hx_abs hj_abs hp)
          simp only [x, i, j, val_posMemPmSet, val_negMemPmSet] at hxj; omega

/-- Restricted bijection between $R_{(ii)}^B(n, k, r)$ and $r$-distinguished signed set partitions
of $[\pm n]$ with `k` representative non-zero blocks. -/
def typeBRRGWordSecondEquiv (n k r : ℕ) :
    {ω : Fin n → ℤ // ω ∈ typeBRRGWordsSecond n k r} ≃
      {P : SignedSetPartition n // #P.repNonzeroBlocks = k ∧ P.IsRDistinguished r} :=
  ({ toFun := fun ω ↦ ⟨⟨ω.1, (mem_typeBRRGWordsSecond.mp ω.2).1⟩,
       (mem_typeBRRGWordsSecond.mp ω.2).2⟩
     invFun := fun ω ↦ ⟨ω.1.1, mem_typeBRRGWordsSecond.mpr ⟨ω.1.2, ω.2⟩⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } :
    {ω : Fin n → ℤ // ω ∈ typeBRRGWordsSecond n k r} ≃
      {ω : {v : Fin n → ℤ // v ∈ typeBRGWordsSecond n k} // IsTypeBRRGWordSecond r ω.1}).trans
    (((typeBRGWordSecondEquiv n k).subtypeEquiv fun ω ↦
      isTypeBRRGWordSecond_iff_isRDistinguished ω).trans
      ({ toFun := fun P ↦ ⟨P.1.1, P.1.2, P.2⟩
         invFun := fun P ↦ ⟨⟨P.1, P.2.1⟩, P.2.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl } :
        {P : {Q : SignedSetPartition n // #Q.repNonzeroBlocks = k} // P.1.IsRDistinguished r} ≃
          {P : SignedSetPartition n // #P.repNonzeroBlocks = k ∧ P.IsRDistinguished r}))

/-- The cardinality of $R_{(ii)}^B(n, k, r)$ equals the $r$-Stirling number of type $B$ of the
second kind $S^B(n, k, r)$. -/
theorem card_typeBRRGWordsSecond (n k r : ℕ) :
    #(typeBRRGWordsSecond n k r) = typeBRStirlingSecond n k r := by
  have hcard := Fintype.card_congr (typeBRRGWordSecondEquiv n k r)
  rw [Fintype.card_coe, Fintype.card_subtype] at hcard; exact hcard

end Papers.arxiv_2401_08365
