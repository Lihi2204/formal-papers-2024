module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter,
   "Diagonal poset Ramsey numbers", arXiv:2402.13423v1, https://arxiv.org/abs/2402.13423, DOI:
   https://doi.org/10.1016/j.disc.2025.114858. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2402_13423.BlobLemmas

/-!
# Slice-Joined Weak Cubes $\mathcal{P}(n, s, t)$ and Sausage Chains in $\mathcal{Q}([N])$

Combinatorial formalization of Sections 5.1 and 5.2 of *Diagonal poset Ramsey numbers*
(`arXiv:2402.13423v1`) by Maria Axenovich and Christian Winter under standard Lean axioms:

1. **Slice-joined weak cubes $\mathcal{P}(n, s, t)$** (Section 5.1): `IsSliceJoinedWeakCube`,
   `isWeakSubposet_of_isSliceJoinedWeakCube`, `card_of_isSliceJoinedWeakCube`,
   `hasMonoWeakPosetCopy_of_isSliceJoinedWeakCube`, `hasMonoWeakPosetCopy_of_sliceJoined`, and the
   non-induced weak-copy separation witness `isSliceJoinedWeakCube_fin_four_and_isEmpty`.
2. **Sausage chains in $\mathcal{Q}([N])$** (Section 5.2): `lowerEndpoint`, `upperEndpoint`,
   `lowerSausage`, `upperSausage`, `middleSausage`, `sausageChain`, `sausageStepSize`, exact
   sausage cardinalities (`card_lowerSausage`, `card_upperSausage`, `card_middleSausage`), middle
   Boolean-lattice isomorphism (`middleSausageOrderIso`), strict chain ordering between sausages,
   and strict monotonicity of sausage cardinalities (`clog_two_eq_ceil_logb`,
   `strictMono_card_lowerSausage_sausageStepSize`, `strictAnti_card_upperSausage_sausageStepSize`).

## Main declarations

* `Papers.«arxiv-2402.13423».IsSliceJoinedWeakCube`,
  `Papers.«arxiv-2402.13423».isWeakSubposet_of_isSliceJoinedWeakCube`,
  `Papers.«arxiv-2402.13423».card_of_isSliceJoinedWeakCube`,
  `Papers.«arxiv-2402.13423».hasMonoWeakPosetCopy_of_isSliceJoinedWeakCube`,
  `Papers.«arxiv-2402.13423».hasMonoWeakPosetCopy_of_sliceJoined`,
  `Papers.«arxiv-2402.13423».isSliceJoinedWeakCube_fin_four_and_isEmpty`.
* `Papers.«arxiv-2402.13423».lowerEndpoint`, `Papers.«arxiv-2402.13423».upperEndpoint`,
  `Papers.«arxiv-2402.13423».lowerSausage`, `Papers.«arxiv-2402.13423».upperSausage`,
  `Papers.«arxiv-2402.13423».middleSausage`, `Papers.«arxiv-2402.13423».sausageChain`,
  `Papers.«arxiv-2402.13423».sausageStepSize`, `Papers.«arxiv-2402.13423».card_lowerSausage`,
  `Papers.«arxiv-2402.13423».card_upperSausage`, `Papers.«arxiv-2402.13423».middleSausageOrderIso`,
  `Papers.«arxiv-2402.13423».card_middleSausage`, `Papers.«arxiv-2402.13423».clog_two_eq_ceil_logb`,
  `Papers.«arxiv-2402.13423».lowerSausage_ssubset_lowerSausage`,
  `Papers.«arxiv-2402.13423».lowerSausage_ssubset_middleSausage`,
  `Papers.«arxiv-2402.13423».lowerSausage_ssubset_upperSausage`,
  `Papers.«arxiv-2402.13423».middleSausage_ssubset_upperSausage`,
  `Papers.«arxiv-2402.13423».upperSausage_ssubset_upperSausage`,
  `Papers.«arxiv-2402.13423».strictMono_card_lowerSausage_sausageStepSize`,
  `Papers.«arxiv-2402.13423».strictAnti_card_upperSausage_sausageStepSize`.

## Source correspondence

Corresponds to `Ramsey_Qn_Qn-preprint.tex` (`arXiv:2402.13423v1`):
* Section 5.1 (lines 710–725): `IsSliceJoinedWeakCube` through `hasMonoWeakPosetCopy_of_sliceJoined`
  and `isSliceJoinedWeakCube_fin_four_and_isEmpty`.
* Section 5.2 (lines 748–772): `lowerEndpoint` through
  `strictAnti_card_upperSausage_sausageStepSize`.
-/

public section

namespace Papers.arxiv_2402_13423

open Order

/-! ### 1. Slice-Joined Weak Cubes $\mathcal{P}(n, s, t)$ -/

section SliceJoinedWeakCube

/-- A finite subset `W` of a partial order `H` belongs to $\mathcal{P}(n, s, t)$ (`0 ≤ s ≤ t ≤ n`)
if `W` decomposes into lower blocks `P : Fin s → Finset H` of sizes `n.choose i`, an induced middle
copy `φ` of the `(s, t)`-truncated Boolean lattice on `Fin n`, and upper blocks
`P' : Fin (n - t) → Finset H` of sizes `n.choose (t + 1 + j)`, ordered strictly elementwise as
`P 0 < ... < P (s - 1) < im φ < P' 0 < ... < P' (n - t - 1)`. -/
def IsSliceJoinedWeakCube (n s t : ℕ) {H : Type*} [PartialOrder H] (W : Finset H) : Prop :=
  s ≤ t ∧ t ≤ n ∧
    ∃ (P : Fin s → Finset H)
      (φ : {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t} ↪o H)
      (P' : Fin (n - t) → Finset H),
      (∀ x, x ∈ W ↔ (∃ i, x ∈ P i) ∨ (∃ Z, φ Z = x) ∨ (∃ j, x ∈ P' j)) ∧
      (∀ i : Fin s, (P i).card = n.choose i.1) ∧
      (∀ j : Fin (n - t), (P' j).card = n.choose (t + 1 + j.1)) ∧
      (∀ i₁ i₂ : Fin s, i₁ < i₂ → ∀ x ∈ P i₁, ∀ y ∈ P i₂, x < y) ∧
      (∀ i : Fin s, ∀ x ∈ P i, ∀ Z, x < φ Z) ∧
      (∀ Z, ∀ j : Fin (n - t), ∀ y ∈ P' j, φ Z < y) ∧
      (∀ j₁ j₂ : Fin (n - t), j₁ < j₂ → ∀ x ∈ P' j₁, ∀ y ∈ P' j₂, x < y)

lemma isSliceJoinedWeakCube_def (n s t : ℕ) {H : Type*} [PartialOrder H] (W : Finset H) :
    IsSliceJoinedWeakCube n s t W = (s ≤ t ∧ t ≤ n ∧
      ∃ (P : Fin s → Finset H)
        (φ : {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t} ↪o H)
        (P' : Fin (n - t) → Finset H),
        (∀ x, x ∈ W ↔ (∃ i, x ∈ P i) ∨ (∃ Z, φ Z = x) ∨ (∃ j, x ∈ P' j)) ∧
        (∀ i : Fin s, (P i).card = n.choose i.1) ∧
        (∀ j : Fin (n - t), (P' j).card = n.choose (t + 1 + j.1)) ∧
        (∀ i₁ i₂ : Fin s, i₁ < i₂ → ∀ x ∈ P i₁, ∀ y ∈ P i₂, x < y) ∧
        (∀ i : Fin s, ∀ x ∈ P i, ∀ Z, x < φ Z) ∧
        (∀ Z, ∀ j : Fin (n - t), ∀ y ∈ P' j, φ Z < y) ∧
        (∀ j₁ j₂ : Fin (n - t), j₁ < j₂ → ∀ x ∈ P' j₁, ∀ y ∈ P' j₂, x < y)) := by rfl

@[grind =] lemma isSliceJoinedWeakCube_iff {n s t : ℕ} {H : Type*} [PartialOrder H]
    {W : Finset H} :
    IsSliceJoinedWeakCube n s t W ↔
      s ≤ t ∧ t ≤ n ∧
        ∃ (P : Fin s → Finset H)
          (φ : {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t} ↪o H)
          (P' : Fin (n - t) → Finset H),
          (∀ x, x ∈ W ↔ (∃ i, x ∈ P i) ∨ (∃ Z, φ Z = x) ∨ (∃ j, x ∈ P' j)) ∧
          (∀ i : Fin s, (P i).card = n.choose i.1) ∧
          (∀ j : Fin (n - t), (P' j).card = n.choose (t + 1 + j.1)) ∧
          (∀ i₁ i₂ : Fin s, i₁ < i₂ → ∀ x ∈ P i₁, ∀ y ∈ P i₂, x < y) ∧
          (∀ i : Fin s, ∀ x ∈ P i, ∀ Z, x < φ Z) ∧
          (∀ Z, ∀ j : Fin (n - t), ∀ y ∈ P' j, φ Z < y) ∧
          (∀ j₁ j₂ : Fin (n - t), j₁ < j₂ → ∀ x ∈ P' j₁, ∀ y ∈ P' j₂, x < y) := by rfl

private lemma card_filter_val_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ x.1 < m).card = m := by
  have heq : (Finset.univ.filter fun x : Fin N ↦ x.1 < m) =
      (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def sliceTruncatedCubeBase {n s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) :
    {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t} :=
  ⟨Finset.univ.filter fun a : Fin n ↦ a.1 < s,
    mem_sliceTruncatedCube_iff.mpr ⟨Finset.subset_univ _, by
      rw [card_filter_val_lt (hst.trans htn)]; exact ⟨le_rfl, hst⟩⟩⟩

private lemma val_equiv_fin_congr {s n : ℕ} {H : Type*}
    {L : Fin s → Finset (Finset (Fin n))} {P : Fin s → Finset H}
    (e : ∀ i, {A // A ∈ L i} ≃ {x // x ∈ P i}) {i j : Fin s} (hij : i = j)
    {A : Finset (Fin n)} (hAi : A ∈ L i) (hAj : A ∈ L j) :
    (e i ⟨A, hAi⟩).1 = (e j ⟨A, hAj⟩).1 := by
  subst hij; rfl

private lemma eq_of_val_equiv_fin_eq {s n : ℕ} {H : Type*}
    {L : Fin s → Finset (Finset (Fin n))} {P : Fin s → Finset H}
    (e : ∀ i, {A // A ∈ L i} ≃ {x // x ∈ P i}) {i j : Fin s} (hij : i = j)
    {A B : Finset (Fin n)} (hAi : A ∈ L i) (hBj : B ∈ L j)
    (heq : (e i ⟨A, hAi⟩).1 = (e j ⟨B, hBj⟩).1) : A = B := by
  subst hij; exact congrArg Subtype.val ((e i).injective (Subtype.ext heq))

private lemma exists_sliceJoined_bijection {n s t : ℕ} {H : Type*} [PartialOrder H]
    (hst : s ≤ t) (htn : t ≤ n) (P : Fin s → Finset H)
    (φ : {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t} ↪o H)
    (P' : Fin (n - t) → Finset H)
    (hP_card : ∀ i : Fin s, (P i).card = n.choose i.1)
    (hP'_card : ∀ j : Fin (n - t), (P' j).card = n.choose (t + 1 + j.1))
    (hPP : ∀ i₁ i₂ : Fin s, i₁ < i₂ → ∀ x ∈ P i₁, ∀ y ∈ P i₂, x < y)
    (hPφ : ∀ i : Fin s, ∀ x ∈ P i, ∀ Z, x < φ Z)
    (hφP' : ∀ Z, ∀ j : Fin (n - t), ∀ y ∈ P' j, φ Z < y)
    (hP'P' : ∀ j₁ j₂ : Fin (n - t), j₁ < j₂ → ∀ x ∈ P' j₁, ∀ y ∈ P' j₂, x < y) :
    ∃ ψ : Finset (Fin n) → H,
      Function.Injective ψ ∧ Monotone ψ ∧
        ∀ x, (∃ A, ψ A = x) ↔ (∃ i, x ∈ P i) ∨ (∃ Z, φ Z = x) ∨ (∃ j, x ∈ P' j) := by
  let lowLayer : Fin s → Finset (Finset (Fin n)) := fun i ↦
    (Finset.univ : Finset (Fin n)).powersetCard i.1
  let highLayer : Fin (n - t) → Finset (Finset (Fin n)) := fun j ↦
    (Finset.univ : Finset (Fin n)).powersetCard (t + 1 + j.1)
  let eLow : ∀ i : Fin s, {A // A ∈ lowLayer i} ≃ {x // x ∈ P i} := fun i ↦
    ((lowLayer i).equivFinOfCardEq (by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])).trans
      ((P i).equivFinOfCardEq (hP_card i)).symm
  let eHigh : ∀ j : Fin (n - t), {A // A ∈ highLayer j} ≃ {x // x ∈ P' j} := fun j ↦
    ((highLayer j).equivFinOfCardEq (by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])).trans
      ((P' j).equivFinOfCardEq (hP'_card j)).symm
  have hA_le_n : ∀ A : Finset (Fin n), A.card ≤ n := fun A ↦ by simpa using Finset.card_le_univ A
  let ψ : Finset (Fin n) → H := fun A ↦
    if h1 : A.card < s then
      (eLow ⟨A.card, h1⟩ ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, rfl⟩⟩).1
    else if h2 : A.card ≤ t then
      φ ⟨A, mem_sliceTruncatedCube_iff.mpr ⟨Finset.subset_univ A, Nat.le_of_not_lt h1, h2⟩⟩
    else
      have hj : A.card - (t + 1) < n - t := by have := hA_le_n A; omega
      (eHigh ⟨A.card - (t + 1), hj⟩
        ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, by
          change A.card = t + 1 + (A.card - (t + 1)); omega⟩⟩).1
  have hψ_low : ∀ {A : Finset (Fin n)} (h : A.card < s),
      ψ A = (eLow ⟨A.card, h⟩ ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, rfl⟩⟩).1 :=
    fun h ↦ by dsimp only [ψ]; split_ifs; rfl
  have hψ_mid : ∀ {A : Finset (Fin n)} (hAs : s ≤ A.card) (hAt : A.card ≤ t),
      ψ A = φ ⟨A, mem_sliceTruncatedCube_iff.mpr ⟨Finset.subset_univ A, hAs, hAt⟩⟩ :=
    fun hAs hAt ↦ by dsimp only [ψ]; split_ifs; all_goals first | rfl | omega
  have hψ_high : ∀ {A : Finset (Fin n)} (hAs : ¬ A.card < s) (hAt : ¬ A.card ≤ t)
      (hj : A.card - (t + 1) < n - t),
      ψ A = (eHigh ⟨A.card - (t + 1), hj⟩ ⟨A, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ A, by change A.card = t + 1 + (A.card - (t + 1)); omega⟩⟩).1 :=
    fun hAs hAt _ ↦ by dsimp only [ψ]; split_ifs; rfl
  let Z₀ := sliceTruncatedCubeBase hst htn
  have hPP' : ∀ (i : Fin s) (j : Fin (n - t)), ∀ x ∈ P i, ∀ y ∈ P' j, x < y :=
    fun i j x hx y hy ↦ (hPφ i x hx Z₀).trans (hφP' Z₀ j y hy)
  have hlt_nonmid : ∀ {A B : Finset (Fin n)},
      A.card < B.card → ¬ (s ≤ A.card ∧ B.card ≤ t) → ψ A < ψ B := by
    intro A B hlt hnot; dsimp only [ψ]
    split_ifs with hA1 hB1 hB2 hA2 hB1' hB2' hB1'' hB2''
    · exact hPP ⟨A.card, hA1⟩ ⟨B.card, hB1⟩ hlt _ (Subtype.prop _) _ (Subtype.prop _)
    · exact hPφ ⟨A.card, hA1⟩ _ (Subtype.prop _) _
    · exact hPP' ⟨A.card, hA1⟩ ⟨B.card - (t + 1), by have := hA_le_n B; omega⟩
        _ (Subtype.prop _) _ (Subtype.prop _)
    · omega
    · exact (hnot ⟨Nat.le_of_not_lt hA1, hB2'⟩).elim
    · exact hφP' _ ⟨B.card - (t + 1), by have := hA_le_n B; omega⟩ _ (Subtype.prop _)
    · omega
    · omega
    · have hjlt : (⟨A.card - (t + 1), by have := hA_le_n A; omega⟩ : Fin (n - t)) <
          ⟨B.card - (t + 1), by have := hA_le_n B; omega⟩ := by
        change A.card - (t + 1) < B.card - (t + 1); omega
      exact hP'P' _ _ hjlt _ (Subtype.prop _) _ (Subtype.prop _)
  have hmono : Monotone ψ := fun A B hAB ↦ by
    rcases eq_or_ne A B with rfl | hne
    · exact le_rfl
    · have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩)
      by_cases hmid : s ≤ A.card ∧ B.card ≤ t
      · rw [hψ_mid hmid.1 (hcard.le.trans hmid.2), hψ_mid (hmid.1.trans hcard.le) hmid.2]
        exact φ.monotone hAB
      · exact (hlt_nonmid hcard hmid).le
  have hinj_card_lt : ∀ {A B : Finset (Fin n)}, A.card < B.card → ψ A ≠ ψ B := by
    intro A B hcard heq
    by_cases hmid : s ≤ A.card ∧ B.card ≤ t
    · rw [hψ_mid hmid.1 (hcard.le.trans hmid.2), hψ_mid (hmid.1.trans hcard.le) hmid.2] at heq
      exact hcard.ne (congrArg Finset.card (congrArg Subtype.val (φ.injective heq)))
    · exact (hlt_nonmid hcard hmid).ne heq
  have hinj : Function.Injective ψ := fun A B heq ↦ by
    rcases lt_trichotomy A.card B.card with hlt | hcard_eq | hgt
    · exact (hinj_card_lt hlt heq).elim
    · by_cases h1 : A.card < s
      · have hB1 : B.card < s := hcard_eq ▸ h1
        rw [hψ_low h1, hψ_low hB1] at heq
        exact eq_of_val_equiv_fin_eq eLow (Fin.ext hcard_eq) _ _ heq
      · by_cases h2 : A.card ≤ t
        · rw [hψ_mid (not_lt.mp h1) h2,
            hψ_mid (hcard_eq ▸ not_lt.mp h1) (hcard_eq ▸ h2)] at heq
          exact congrArg Subtype.val (φ.injective heq)
        · have hB1 : ¬ B.card < s := hcard_eq ▸ h1
          have hB2 : ¬ B.card ≤ t := hcard_eq ▸ h2
          rw [hψ_high h1 h2 (by have := hA_le_n A; omega),
            hψ_high hB1 hB2 (by have := hA_le_n B; omega)] at heq
          exact eq_of_val_equiv_fin_eq eHigh (Fin.ext (by simp [hcard_eq])) _ _ heq
    · exact (hinj_card_lt hgt heq.symm).elim
  refine ⟨ψ, hinj, hmono, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨A, rfl⟩; dsimp only [ψ]; split_ifs with h1 h2
    · exact Or.inl ⟨⟨A.card, h1⟩, (eLow _ _).2⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨A.card - (t + 1), by have := hA_le_n A; omega⟩, (eHigh _ _).2⟩)
  · rintro (⟨i, hx⟩ | ⟨Z, rfl⟩ | ⟨j, hx⟩)
    · let A := (eLow i).symm ⟨x, hx⟩
      have hAc : A.1.card = i.1 := (Finset.mem_powersetCard.mp A.2).2
      have h1 : A.1.card < s := hAc ▸ i.2
      exact ⟨A.1, (hψ_low h1).trans ((val_equiv_fin_congr eLow (Fin.ext hAc) _ A.2).trans
        (congrArg Subtype.val ((eLow i).apply_symm_apply ⟨x, hx⟩)))⟩
    · obtain ⟨_, hZs, hZt⟩ := mem_sliceTruncatedCube_iff.mp Z.2
      exact ⟨Z.1, hψ_mid hZs hZt⟩
    · let A := (eHigh j).symm ⟨x, hx⟩
      have hAc : A.1.card = t + 1 + j.1 := (Finset.mem_powersetCard.mp A.2).2
      have h1 : ¬ A.1.card < s := by omega
      have h2 : ¬ A.1.card ≤ t := by omega
      have hsub : (⟨A.1.card - (t + 1), by have := hA_le_n A.1; omega⟩ : Fin (n - t)) = j :=
        Fin.ext (by dsimp; omega)
      exact ⟨A.1, (hψ_high h1 h2 _).trans ((val_equiv_fin_congr eHigh hsub _ A.2).trans
        (congrArg Subtype.val ((eHigh j).apply_symm_apply ⟨x, hx⟩)))⟩

/-- Every member `W` of $\mathcal{P}(n, s, t)$ in a partial order `H` contains `Finset (Fin n)` as
a weak subposet. -/
theorem isWeakSubposet_of_isSliceJoinedWeakCube {n s t : ℕ} {H : Type*} [PartialOrder H]
    {W : Finset H} (hW : IsSliceJoinedWeakCube n s t W) :
    IsWeakSubposet (Finset (Fin n)) {x // x ∈ W} := by
  obtain ⟨hst, htn, P, φ, P', hmem, hPc, hP'c, hPP, hPφ, hφP', hP'P'⟩ := hW
  obtain ⟨ψ, hinj, hmono, hrange⟩ :=
    exists_sliceJoined_bijection hst htn P φ P' hPc hP'c hPP hPφ hφP' hP'P'
  exact (isWeakSubposet_iff _ _).mpr
    ⟨fun A ↦ ⟨ψ A, (hmem (ψ A)).mpr ((hrange (ψ A)).mp ⟨A, rfl⟩)⟩,
      fun A B h ↦ hinj (congrArg Subtype.val h), hmono⟩

/-- Every member `W` of $\mathcal{P}(n, s, t)$ has exact cardinality `2 ^ n`. -/
theorem card_of_isSliceJoinedWeakCube {n s t : ℕ} {H : Type*} [PartialOrder H]
    {W : Finset H} (hW : IsSliceJoinedWeakCube n s t W) :
    W.card = 2 ^ n := by
  obtain ⟨hst, htn, P, φ, P', hmem, hPc, hP'c, hPP, hPφ, hφP', hP'P'⟩ := hW
  obtain ⟨ψ, hinj, -, hrange⟩ :=
    exists_sliceJoined_bijection hst htn P φ P' hPc hP'c hPP hPφ hφP' hP'P'
  let f : Finset (Fin n) → {x // x ∈ W} :=
    fun A ↦ ⟨ψ A, (hmem (ψ A)).mpr ((hrange (ψ A)).mp ⟨A, rfl⟩)⟩
  have hbij : Function.Bijective f :=
    ⟨fun A B h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨A, rfl⟩ := (hrange y).mpr ((hmem y).mp hy)
      exact ⟨A, rfl⟩⟩
  simpa [Fintype.card_coe] using (Fintype.card_of_bijective hbij).symm

/-- A monochromatic member `W` of $\mathcal{P}(n, s, t)$ in color `c` yields a monochromatic weak
copy of `Finset (Fin n)` in color `c`. -/
theorem hasMonoWeakPosetCopy_of_isSliceJoinedWeakCube {n s t : ℕ} {H κ : Type*} [PartialOrder H]
    {W : Finset H} (hW : IsSliceJoinedWeakCube n s t W) {χ : H → κ} {c : κ}
    (hmono_c : ∀ x ∈ W, χ x = c) :
    HasMonoWeakPosetCopy (Finset (Fin n)) χ c := by
  obtain ⟨f, hfinj, hfmono⟩ := isWeakSubposet_of_isSliceJoinedWeakCube hW
  exact hasMonoWeakPosetCopy_iff.mpr
    ⟨fun A ↦ (f A).1, fun A B h ↦ hfinj (Subtype.ext h), hfmono, fun A ↦ hmono_c _ (f A).2⟩

/-- Assembling monochromatic lower blocks `P`, middle `(s, t)`-truncated cube embedding `φ`, and
upper blocks `P'` in color `c` directly yields a monochromatic weak copy of `Finset (Fin n)`. -/
theorem hasMonoWeakPosetCopy_of_sliceJoined {n s t : ℕ} {H κ : Type*} [PartialOrder H]
    (hst : s ≤ t) (htn : t ≤ n)
    (P : Fin s → Finset H)
    (φ : {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin n)) s t} ↪o H)
    (P' : Fin (n - t) → Finset H)
    (hP_card : ∀ i : Fin s, (P i).card = n.choose i.1)
    (hP'_card : ∀ j : Fin (n - t), (P' j).card = n.choose (t + 1 + j.1))
    (hPP : ∀ i₁ i₂ : Fin s, i₁ < i₂ → ∀ x ∈ P i₁, ∀ y ∈ P i₂, x < y)
    (hPφ : ∀ i : Fin s, ∀ x ∈ P i, ∀ Z, x < φ Z)
    (hφP' : ∀ Z, ∀ j : Fin (n - t), ∀ y ∈ P' j, φ Z < y)
    (hP'P' : ∀ j₁ j₂ : Fin (n - t), j₁ < j₂ → ∀ x ∈ P' j₁, ∀ y ∈ P' j₂, x < y)
    {χ : H → κ} {c : κ}
    (hP_col : ∀ i : Fin s, ∀ x ∈ P i, χ x = c)
    (hφ_col : ∀ Z, χ (φ Z) = c)
    (hP'_col : ∀ j : Fin (n - t), ∀ y ∈ P' j, χ y = c) :
    HasMonoWeakPosetCopy (Finset (Fin n)) χ c := by
  classical
  let W : Finset H :=
    (Finset.univ.biUnion P ∪ Finset.univ.image φ) ∪ Finset.univ.biUnion P'
  have hmem : ∀ x, x ∈ W ↔ (∃ i, x ∈ P i) ∨ (∃ Z, φ Z = x) ∨ (∃ j, x ∈ P' j) := fun x ↦ by
    simp only [W, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, or_assoc]
  have hW : IsSliceJoinedWeakCube n s t W :=
    ⟨hst, htn, P, φ, P', hmem, hP_card, hP'_card, hPP, hPφ, hφP', hP'P'⟩
  refine hasMonoWeakPosetCopy_of_isSliceJoinedWeakCube hW fun x hx ↦ ?_
  rcases (hmem x).mp hx with ⟨i, hi⟩ | ⟨Z, rfl⟩ | ⟨j, hj⟩
  · exact hP_col i x hi
  · exact hφ_col Z
  · exact hP'_col j x hj

/-- Concrete member of $\mathcal{P}(2, 2, 2)$ in the $4$-element chain `Fin 4`: `Finset.univ` on
`Fin 4` satisfies `IsSliceJoinedWeakCube 2 2 2`, witnessing a weak copy of `Finset (Fin 2)` that
admits no induced order embedding `Finset (Fin 2) ↪o Fin 4`. -/
theorem isSliceJoinedWeakCube_fin_four_and_isEmpty :
    IsSliceJoinedWeakCube 2 2 2 (Finset.univ : Finset (Fin 4)) ∧
      IsWeakSubposet (Finset (Fin 2)) (Fin 4) ∧ IsEmpty (Finset (Fin 2) ↪o Fin 4) := by
  let P : Fin 2 → Finset (Fin 4) := fun i ↦ if i.1 = 0 then {0} else {1, 2}
  have hZ_eq : ∀ Z : {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin 2)) 2 2},
      Z.1 = Finset.univ := fun Z ↦
    Finset.eq_univ_of_card Z.1 (((mem_sliceTruncatedCube_iff.mp Z.2).2.1.antisymm
      (by simpa using Finset.card_le_univ Z.1)).symm.trans (Fintype.card_fin 2).symm)
  let φ : {Z // Z ∈ sliceTruncatedCube (Finset.univ : Finset (Fin 2)) 2 2} ↪o Fin 4 :=
    OrderEmbedding.ofMapLEIff (fun _ ↦ 3) fun Z₁ Z₂ ↦ by
      change (3 : Fin 4) ≤ 3 ↔ Z₁.1 ⊆ Z₂.1; rw [hZ_eq Z₁, hZ_eq Z₂]; simp
  have hW : IsSliceJoinedWeakCube 2 2 2 (Finset.univ : Finset (Fin 4)) := by
    refine ⟨le_rfl, le_rfl, P, φ, Fin.elim0, ?_, fun i ↦ by fin_cases i <;> decide,
      fun j ↦ j.elim0, ?_, ?_, fun _ j ↦ j.elim0, fun j ↦ j.elim0⟩
    · intro x; fin_cases x
      · exact ⟨fun _ ↦ Or.inl ⟨0, by decide⟩, fun _ ↦ Finset.mem_univ _⟩
      · exact ⟨fun _ ↦ Or.inl ⟨1, by decide⟩, fun _ ↦ Finset.mem_univ _⟩
      · exact ⟨fun _ ↦ Or.inl ⟨1, by decide⟩, fun _ ↦ Finset.mem_univ _⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inl ⟨sliceTruncatedCubeBase le_rfl le_rfl, rfl⟩),
          fun _ ↦ Finset.mem_univ _⟩
    · intro i₁ i₂ hlt x hx y hy; fin_cases i₁ <;> fin_cases i₂
      · exact (lt_irrefl _ hlt).elim
      · change x ∈ ({0} : Finset (Fin 4)) at hx; change y ∈ ({1, 2} : Finset (Fin 4)) at hy
        rcases Finset.mem_singleton.mp hx with rfl
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · decide
        · rcases Finset.mem_singleton.mp hy' with rfl; decide
      · exact absurd hlt (by decide)
      · exact (lt_irrefl _ hlt).elim
    · intro i x hx _; fin_cases i
      · rcases Finset.mem_singleton.mp (show x ∈ ({0} : Finset (Fin 4)) from hx) with rfl
        change (0 : Fin 4) < 3; decide
      · rcases Finset.mem_insert.mp (show x ∈ ({1, 2} : Finset (Fin 4)) from hx) with rfl | hx'
        · change (1 : Fin 4) < 3; decide
        · rcases Finset.mem_singleton.mp hx' with rfl; change (2 : Fin 4) < 3; decide
  obtain ⟨f, hfinj, hfmono⟩ := isWeakSubposet_of_isSliceJoinedWeakCube hW
  refine ⟨hW, ⟨fun A ↦ (f A).1, fun A B h ↦ hfinj (Subtype.ext h), hfmono⟩, ⟨fun emb ↦ ?_⟩⟩
  rcases le_total (emb ({0} : Finset (Fin 2))) (emb ({1} : Finset (Fin 2))) with hle | hle
  · exact (by decide : ¬ (({0} : Finset (Fin 2)) ⊆ {1})) (emb.le_iff_le.mp hle)
  · exact (by decide : ¬ (({1} : Finset (Fin 2)) ⊆ {0})) (emb.le_iff_le.mp hle)

end SliceJoinedWeakCube

/-! ### 2. Sausage Chain in `Finset (Fin N)` -/

section SausageChain

/-- The lower chain endpoint $Z_i = \{x \in \mathrm{Fin}\,N : x < \sum_{j \le i} \mathrm{sz}_j\}$
in `Finset (Fin N)`. -/
def lowerEndpoint (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : Finset (Fin N) :=
  Finset.univ.filter fun x : Fin N ↦ x.1 < ∑ j ∈ Finset.Iic i, sz j
lemma lowerEndpoint_def (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    lowerEndpoint N sz i =
      Finset.univ.filter (fun x : Fin N ↦ x.1 < ∑ j ∈ Finset.Iic i, sz j) := by rfl
@[simp, grind =] lemma mem_lowerEndpoint_iff {N k : ℕ} {sz : Fin (k + 1) → ℕ} {i : Fin (k + 1)}
    {x : Fin N} : x ∈ lowerEndpoint N sz i ↔ x.1 < ∑ j ∈ Finset.Iic i, sz j := by
  simp [lowerEndpoint_def]

/-- The upper chain endpoint $Z'_i = \{x \in \mathrm{Fin}\,N : x < N - \sum_{j \le i}
\mathrm{sz}_j\}$ in `Finset (Fin N)`. -/
def upperEndpoint (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : Finset (Fin N) :=
  Finset.univ.filter fun x : Fin N ↦ x.1 < N - ∑ j ∈ Finset.Iic i, sz j
lemma upperEndpoint_def (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    upperEndpoint N sz i =
      Finset.univ.filter (fun x : Fin N ↦ x.1 < N - ∑ j ∈ Finset.Iic i, sz j) := by rfl
@[simp, grind =] lemma mem_upperEndpoint_iff {N k : ℕ} {sz : Fin (k + 1) → ℕ} {i : Fin (k + 1)}
    {x : Fin N} : x ∈ upperEndpoint N sz i ↔ x.1 < N - ∑ j ∈ Finset.Iic i, sz j := by
  simp [upperEndpoint_def]

/-- The `i`-th bottom sausage $\mathcal{S}_i$ in `Finset (Fin N)`: sets `X` satisfying
`X ⊂ lowerEndpoint N sz 0` for `i = 0`, and `lowerEndpoint N sz (i - 1) ⊆ X ⊂ lowerEndpoint N sz i`
for `i ≥ 1`. -/
def lowerSausage (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    Finset (Finset (Fin N)) :=
  Finset.Ico (Finset.univ.filter fun x : Fin N ↦ x.1 < ∑ j ∈ Finset.Iio i, sz j)
    (lowerEndpoint N sz i)
lemma lowerSausage_def (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    lowerSausage N sz i =
      Finset.Ico (Finset.univ.filter fun x : Fin N ↦ x.1 < ∑ j ∈ Finset.Iio i, sz j)
        (lowerEndpoint N sz i) := by rfl

/-- The `i`-th top sausage $\mathcal{S}'_i$ in `Finset (Fin N)`: sets `X` satisfying
`upperEndpoint N sz 0 ⊂ X` for `i = 0`, and
`upperEndpoint N sz i ⊂ X ⊆ upperEndpoint N sz (i - 1)` for `i ≥ 1`. -/
def upperSausage (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    Finset (Finset (Fin N)) :=
  Finset.Ioc (upperEndpoint N sz i)
    (Finset.univ.filter fun x : Fin N ↦ x.1 < N - ∑ j ∈ Finset.Iio i, sz j)
lemma upperSausage_def (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    upperSausage N sz i =
      Finset.Ioc (upperEndpoint N sz i)
        (Finset.univ.filter fun x : Fin N ↦ x.1 < N - ∑ j ∈ Finset.Iio i, sz j) := by rfl

/-- The middle sausage $\mathcal{B} = \{X \in \mathcal{Q}([N]) : Z_k \subseteq X \subseteq Z'_k\}$
in `Finset (Fin N)`. -/
def middleSausage (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) : Finset (Finset (Fin N)) :=
  Finset.Icc (lowerEndpoint N sz (Fin.last k)) (upperEndpoint N sz (Fin.last k))
lemma middleSausage_def (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) :
    middleSausage N sz =
      Finset.Icc (lowerEndpoint N sz (Fin.last k)) (upperEndpoint N sz (Fin.last k)) := by rfl
@[simp, grind =] lemma mem_middleSausage_iff {N k : ℕ} {sz : Fin (k + 1) → ℕ}
    {X : Finset (Fin N)} : X ∈ middleSausage N sz ↔
      lowerEndpoint N sz (Fin.last k) ⊆ X ∧ X ⊆ upperEndpoint N sz (Fin.last k) := by
  exact Finset.mem_Icc

/-- The full sausage chain $\mathcal{S}_0 \cup \dots \cup \mathcal{S}_k \cup \mathcal{B} \cup
\mathcal{S}'_k \cup \dots \cup \mathcal{S}'_0$ in `Finset (Fin N)`. -/
def sausageChain (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ.biUnion (lowerSausage N sz) ∪ middleSausage N sz) ∪
    Finset.univ.biUnion (upperSausage N sz)
lemma sausageChain_def (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) :
    sausageChain N sz = (Finset.univ.biUnion (lowerSausage N sz) ∪ middleSausage N sz) ∪
      Finset.univ.biUnion (upperSausage N sz) := by rfl
@[simp, grind =] lemma mem_sausageChain_iff {N k : ℕ} {sz : Fin (k + 1) → ℕ}
    {X : Finset (Fin N)} : X ∈ sausageChain N sz ↔
      (∃ i, X ∈ lowerSausage N sz i) ∨ X ∈ middleSausage N sz ∨ (∃ j, X ∈ upperSausage N sz j) := by
  simp only [sausageChain_def, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    or_assoc]

/-- Canonical sausage step size $\lceil \log_2 \binom{n}{i} \rceil + 1$. -/
def sausageStepSize (n i : ℕ) : ℕ := Nat.clog 2 (n.choose i) + 1
lemma sausageStepSize_def (n i : ℕ) : sausageStepSize n i = Nat.clog 2 (n.choose i) + 1 := by rfl

private lemma Iio_zero_fin {k : ℕ} : Finset.Iio (0 : Fin (k + 1)) = ∅ := by ext m; simp
private lemma Iio_succ_eq_Iic_castSucc {k : ℕ} (j : Fin k) :
    Finset.Iio j.succ = Finset.Iic j.castSucc := by
  ext m; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, Fin.val_succ,
    Fin.val_castSucc]; omega

@[simp] lemma mem_lowerSausage_zero_iff {N k : ℕ} {sz : Fin (k + 1) → ℕ} {X : Finset (Fin N)} :
    X ∈ lowerSausage N sz 0 ↔ X ⊂ lowerEndpoint N sz 0 := by
  have hprev : (Finset.univ.filter fun x : Fin N ↦ x.1 < ∑ j ∈ Finset.Iio 0, sz j) = ∅ := by
    ext x; simp [Iio_zero_fin]
  rw [lowerSausage_def, hprev, Finset.mem_Ico]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Finset.empty_subset X, h⟩⟩
@[simp] lemma mem_lowerSausage_succ_iff {N k : ℕ} {sz : Fin (k + 1) → ℕ} (j : Fin k)
    {X : Finset (Fin N)} : X ∈ lowerSausage N sz j.succ ↔
      lowerEndpoint N sz j.castSucc ⊆ X ∧ X ⊂ lowerEndpoint N sz j.succ := by
  rw [lowerSausage_def, Iio_succ_eq_Iic_castSucc, ← lowerEndpoint_def, Finset.mem_Ico]
@[simp] lemma mem_upperSausage_zero_iff {N k : ℕ} {sz : Fin (k + 1) → ℕ} {X : Finset (Fin N)} :
    X ∈ upperSausage N sz 0 ↔ upperEndpoint N sz 0 ⊂ X := by
  have hprev : (Finset.univ.filter fun x : Fin N ↦ x.1 < N - ∑ j ∈ Finset.Iio 0, sz j) =
      Finset.univ := by ext x; simp [Iio_zero_fin]
  rw [upperSausage_def, hprev, Finset.mem_Ioc]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Finset.subset_univ X⟩⟩
@[simp] lemma mem_upperSausage_succ_iff {N k : ℕ} {sz : Fin (k + 1) → ℕ} (j : Fin k)
    {X : Finset (Fin N)} : X ∈ upperSausage N sz j.succ ↔
      upperEndpoint N sz j.succ ⊂ X ∧ X ⊆ upperEndpoint N sz j.castSucc := by
  rw [upperSausage_def, Iio_succ_eq_Iic_castSucc, ← upperEndpoint_def, Finset.mem_Ioc]

private lemma sum_Iic_le_univ {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    ∑ j ∈ Finset.Iic i, sz j ≤ ∑ j, sz j :=
  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma sum_Iio_add_eq_sum_Iic {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    (∑ j ∈ Finset.Iio i, sz j) + sz i = ∑ j ∈ Finset.Iic i, sz j := by
  have hins : insert i (Finset.Iio i) = Finset.Iic i := by ext j; simp [le_iff_eq_or_lt]
  rw [← hins, Finset.sum_insert (by simp), add_comm]

/-- Exact cardinality `∑ j ≤ i, sz j` of `lowerEndpoint N sz i` when `∑ j, sz j ≤ N`. -/
theorem card_lowerEndpoint {N k : ℕ} {sz : Fin (k + 1) → ℕ} (hN : ∑ j, sz j ≤ N)
    (i : Fin (k + 1)) :
    (lowerEndpoint N sz i).card = ∑ j ∈ Finset.Iic i, sz j :=
  card_filter_val_lt ((sum_Iic_le_univ sz i).trans hN)

/-- Exact cardinality `N - ∑ j ≤ i, sz j` of `upperEndpoint N sz i`. -/
theorem card_upperEndpoint (N : ℕ) {k : ℕ} (sz : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    (upperEndpoint N sz i).card = N - ∑ j ∈ Finset.Iic i, sz j :=
  card_filter_val_lt (Nat.sub_le N _)

private lemma card_Icc_finset {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) :
    (Finset.Icc A B).card = 2 ^ (B.card - A.card) := by
  have hblob : Finset.Icc A B = blob A (B \ A) := by rw [blob_def, Finset.union_sdiff_of_subset hAB]
  rw [hblob]
  have hcard := Fintype.card_congr (blobOrderIsoFin (S := A) (T := B \ A)
    disjoint_sdiff_self_right).toEquiv
  rwa [Fintype.card_coe, Fintype.card_finset, Fintype.card_fin,
    Finset.card_sdiff_of_subset hAB] at hcard

private lemma card_Ico_finset {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) :
    (Finset.Ico A B).card = 2 ^ (B.card - A.card) - 1 := by
  have herase : Finset.Ico A B = (Finset.Icc A B).erase B := by
    ext X; simp [Finset.mem_Ico, ssubset_iff_subset_ne, and_comm, and_left_comm]
  rw [herase, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hAB, Finset.Subset.refl B⟩),
    card_Icc_finset hAB]

private lemma card_Ioc_finset {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) :
    (Finset.Ioc A B).card = 2 ^ (B.card - A.card) - 1 := by
  have herase : Finset.Ioc A B = (Finset.Icc A B).erase A := by
    ext X
    simp only [Finset.mem_Ioc, Finset.mem_erase, Finset.mem_Icc, ssubset_iff_subset_ne, ne_comm]
    tauto
  rw [herase, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨Finset.Subset.refl A, hAB⟩),
    card_Icc_finset hAB]

/-- Exact cardinality `2 ^ sz i - 1` of `lowerSausage N sz i` when `∑ j, sz j ≤ N`. -/
theorem card_lowerSausage {N k : ℕ} {sz : Fin (k + 1) → ℕ} (hN : ∑ j, sz j ≤ N)
    (i : Fin (k + 1)) :
    (lowerSausage N sz i).card = 2 ^ sz i - 1 := by
  have hsum_eq := sum_Iio_add_eq_sum_Iic sz i
  have hle_i : ∑ j ∈ Finset.Iic i, sz j ≤ N := (sum_Iic_le_univ sz i).trans hN
  have hle_io : ∑ j ∈ Finset.Iio i, sz j ≤ N := by omega
  have hsub : (Finset.univ.filter fun x : Fin N ↦ x.1 < ∑ j ∈ Finset.Iio i, sz j) ⊆
      lowerEndpoint N sz i := fun x hx ↦ by
    have hx' := (Finset.mem_filter.mp hx).2
    exact mem_lowerEndpoint_iff.mpr (by omega)
  rw [lowerSausage_def, card_Ico_finset hsub, card_lowerEndpoint hN i, card_filter_val_lt hle_io]
  congr 2; omega

/-- Exact cardinality `2 ^ sz i - 1` of `upperSausage N sz i` when `∑ j, sz j ≤ N`. -/
theorem card_upperSausage {N k : ℕ} {sz : Fin (k + 1) → ℕ} (hN : ∑ j, sz j ≤ N)
    (i : Fin (k + 1)) :
    (upperSausage N sz i).card = 2 ^ sz i - 1 := by
  have hsum_eq := sum_Iio_add_eq_sum_Iic sz i
  have hle_i : ∑ j ∈ Finset.Iic i, sz j ≤ N := (sum_Iic_le_univ sz i).trans hN
  have hsub : upperEndpoint N sz i ⊆
      (Finset.univ.filter fun x : Fin N ↦ x.1 < N - ∑ j ∈ Finset.Iio i, sz j) := fun x hx ↦ by
    have hx' := mem_upperEndpoint_iff.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
  rw [upperSausage_def, card_Ioc_finset hsub, card_upperEndpoint N sz i,
    card_filter_val_lt (Nat.sub_le N _)]
  congr 2; omega

private lemma Iic_last_eq_univ (k : ℕ) : Finset.Iic (Fin.last k) = Finset.univ := by
  ext j; simp [Fin.le_last]

/-- Canonical order isomorphism identifying `{X // X ∈ middleSausage N sz}` with the Boolean
lattice `Finset (Fin (N - 2 * ∑ i, sz i))` when `2 * ∑ i, sz i ≤ N`. -/
def middleSausageOrderIso {N k : ℕ} {sz : Fin (k + 1) → ℕ} (hN : 2 * ∑ i, sz i ≤ N) :
    {X // X ∈ middleSausage N sz} ≃o Finset (Fin (N - 2 * ∑ i, sz i)) where
  toFun X := Finset.univ.filter fun y : Fin (N - 2 * ∑ i, sz i) ↦
    (⟨y.1 + ∑ i, sz i, by omega⟩ : Fin N) ∈ X.1
  invFun Y := ⟨lowerEndpoint N sz (Fin.last k) ∪
    Y.image (fun y ↦ (⟨y.1 + ∑ i, sz i, by omega⟩ : Fin N)), by
    refine mem_middleSausage_iff.mpr ⟨Finset.subset_union_left, Finset.union_subset ?_ ?_⟩
    · intro x hx
      rw [mem_lowerEndpoint_iff, Iic_last_eq_univ] at hx
      rw [mem_upperEndpoint_iff, Iic_last_eq_univ]; omega
    · intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_upperEndpoint_iff, Iic_last_eq_univ]
      change y.1 + ∑ i, sz i < N - ∑ i, sz i
      have hy := y.2; omega⟩
  left_inv X := by
    apply Subtype.ext; ext x
    obtain ⟨hlow, hup⟩ := mem_middleSausage_iff.mp X.2
    simp only [Finset.mem_union, mem_lowerEndpoint_iff, Iic_last_eq_univ, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hxX ↦ ?_⟩
    · rintro (hlt | ⟨y, hyX, rfl⟩)
      · exact hlow (by simpa [Iic_last_eq_univ] using hlt)
      · exact hyX
    · by_cases hlt : x.1 < ∑ i, sz i
      · exact Or.inl hlt
      · have hxup : x.1 < N - ∑ i, sz i := by simpa [Iic_last_eq_univ] using hup hxX
        have hadd : x.1 - ∑ i, sz i + ∑ i, sz i = x.1 := Nat.sub_add_cancel (Nat.le_of_not_lt hlt)
        refine Or.inr ⟨⟨x.1 - ∑ i, sz i, by omega⟩, ?_, Fin.ext hadd⟩
        have heq : (⟨x.1 - ∑ i, sz i + ∑ i, sz i, by omega⟩ : Fin N) = x := Fin.ext hadd
        exact heq.symm ▸ hxX
  right_inv Y := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_lowerEndpoint_iff, Iic_last_eq_univ, Finset.mem_image]
    refine ⟨?_, fun hyY ↦ Or.inr ⟨y, hyY, rfl⟩⟩
    rintro (hlt | ⟨z, hzY, hzy⟩)
    · omega
    · have hyeq : z = y := Fin.ext (Nat.add_right_cancel (Fin.mk.inj hzy))
      exact hyeq ▸ hzY
  map_rel_iff' := by
    intro X₁ X₂
    change (Finset.univ.filter _) ⊆ (Finset.univ.filter _) ↔ X₁.1 ⊆ X₂.1
    obtain ⟨_, hup₁⟩ := mem_middleSausage_iff.mp X₁.2
    obtain ⟨hlow₂, _⟩ := mem_middleSausage_iff.mp X₂.2
    refine ⟨fun hsub x hx₁ ↦ ?_, fun hsub y hy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hsub (Finset.mem_filter.mp hy).2⟩⟩
    by_cases hlt : x.1 < ∑ i, sz i
    · exact hlow₂ (by simpa [Iic_last_eq_univ] using hlt)
    · have hxup : x.1 < N - ∑ i, sz i := by simpa [Iic_last_eq_univ] using hup₁ hx₁
      have hadd : x.1 - ∑ i, sz i + ∑ i, sz i = x.1 := Nat.sub_add_cancel (Nat.le_of_not_lt hlt)
      let y : Fin (N - 2 * ∑ i, sz i) := ⟨x.1 - ∑ i, sz i, by omega⟩
      have hy_eq : (⟨y.1 + ∑ i, sz i, by omega⟩ : Fin N) = x := Fin.ext hadd
      have hy₁ : y ∈ Finset.univ.filter (fun z : Fin (N - 2 * ∑ i, sz i) ↦
          (⟨z.1 + ∑ i, sz i, by omega⟩ : Fin N) ∈ X₁.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_eq.symm ▸ hx₁⟩
      exact hy_eq ▸ (Finset.mem_filter.mp (hsub hy₁)).2

@[simp, grind =] lemma mem_middleSausageOrderIso_iff {N k : ℕ} {sz : Fin (k + 1) → ℕ}
    (hN : 2 * ∑ i, sz i ≤ N) (X : {X // X ∈ middleSausage N sz})
    (y : Fin (N - 2 * ∑ i, sz i)) :
    y ∈ middleSausageOrderIso hN X ↔ (⟨y.1 + ∑ i, sz i, by omega⟩ : Fin N) ∈ X.1 := by
  simp [middleSausageOrderIso]

@[simp, grind =] lemma middleSausageOrderIso_symm_apply_coe {N k : ℕ} {sz : Fin (k + 1) → ℕ}
    (hN : 2 * ∑ i, sz i ≤ N) (Y : Finset (Fin (N - 2 * ∑ i, sz i))) :
    ((middleSausageOrderIso hN).symm Y : Finset (Fin N)) =
      lowerEndpoint N sz (Fin.last k) ∪
        Y.image (fun y ↦ (⟨y.1 + ∑ i, sz i, by omega⟩ : Fin N)) := by rfl

/-- Exact cardinality `2 ^ (N - 2 * ∑ i, sz i)` of `middleSausage N sz` when
`2 * ∑ i, sz i ≤ N`. -/
theorem card_middleSausage {N k : ℕ} {sz : Fin (k + 1) → ℕ} (hN : 2 * ∑ i, sz i ≤ N) :
    (middleSausage N sz).card = 2 ^ (N - 2 * ∑ i, sz i) := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (middleSausageOrderIso hN).toEquiv).trans (by simp)

/-- Strict subset ordering $\mathcal{S}_{i_1} < \mathcal{S}_{i_2}$ between bottom sausages for
`i₁ < i₂`. -/
theorem lowerSausage_ssubset_lowerSausage {N k : ℕ} {sz : Fin (k + 1) → ℕ}
    {i₁ i₂ : Fin (k + 1)} (hlt : i₁ < i₂) {X Y : Finset (Fin N)}
    (hX : X ∈ lowerSausage N sz i₁) (hY : Y ∈ lowerSausage N sz i₂) : X ⊂ Y := by
  have hXlt : X ⊂ lowerEndpoint N sz i₁ := (Finset.mem_Ico.mp hX).2
  have hYge := (Finset.mem_Ico.mp hY).1
  refine hXlt.trans_subset (Finset.Subset.trans (fun x hx ↦ ?_) hYge)
  have hsum : ∑ j ∈ Finset.Iic i₁, sz j ≤ ∑ j ∈ Finset.Iio i₂, sz j :=
    Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hj).trans_lt hlt)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (mem_lowerEndpoint_iff.mp hx).trans_le hsum⟩

/-- Strict subset ordering $\mathcal{S}_i < \mathcal{B}$ between every bottom sausage and the
middle sausage. -/
theorem lowerSausage_ssubset_middleSausage {N k : ℕ} {sz : Fin (k + 1) → ℕ}
    {i : Fin (k + 1)} {X Y : Finset (Fin N)}
    (hX : X ∈ lowerSausage N sz i) (hY : Y ∈ middleSausage N sz) : X ⊂ Y := by
  have hXlt : X ⊂ lowerEndpoint N sz i := (Finset.mem_Ico.mp hX).2
  have hYge : lowerEndpoint N sz (Fin.last k) ⊆ Y := (mem_middleSausage_iff.mp hY).1
  refine hXlt.trans_subset (Finset.Subset.trans (fun x hx ↦ ?_) hYge)
  rw [mem_lowerEndpoint_iff, Iic_last_eq_univ]
  exact (mem_lowerEndpoint_iff.mp hx).trans_le (sum_Iic_le_univ sz i)

/-- Strict subset ordering $\mathcal{B} < \mathcal{S}'_j$ between the middle sausage and every top
sausage. -/
theorem middleSausage_ssubset_upperSausage {N k : ℕ} {sz : Fin (k + 1) → ℕ}
    {j : Fin (k + 1)} {X Y : Finset (Fin N)}
    (hX : X ∈ middleSausage N sz) (hY : Y ∈ upperSausage N sz j) : X ⊂ Y := by
  have hXle : X ⊆ upperEndpoint N sz (Fin.last k) := (mem_middleSausage_iff.mp hX).2
  have hYgt : upperEndpoint N sz j ⊂ Y := (Finset.mem_Ioc.mp hY).1
  refine (hXle.trans fun x hx ↦ ?_).trans_ssubset hYgt
  have hx' := mem_upperEndpoint_iff.mp hx
  rw [Iic_last_eq_univ] at hx'
  rw [mem_upperEndpoint_iff]
  have hle := sum_Iic_le_univ sz j
  omega

/-- Strict subset ordering $\mathcal{S}_i < \mathcal{S}'_j$ between any bottom sausage and any top
sausage when `2 * ∑ m, sz m ≤ N`. -/
theorem lowerSausage_ssubset_upperSausage {N k : ℕ} {sz : Fin (k + 1) → ℕ}
    (hN : 2 * ∑ m, sz m ≤ N) {i j : Fin (k + 1)} {X Y : Finset (Fin N)}
    (hX : X ∈ lowerSausage N sz i) (hY : Y ∈ upperSausage N sz j) : X ⊂ Y := by
  have hZmem : lowerEndpoint N sz (Fin.last k) ∈ middleSausage N sz := by
    refine mem_middleSausage_iff.mpr ⟨Finset.Subset.refl _, fun x hx ↦ ?_⟩
    rw [mem_lowerEndpoint_iff, Iic_last_eq_univ] at hx
    rw [mem_upperEndpoint_iff, Iic_last_eq_univ]; omega
  exact (lowerSausage_ssubset_middleSausage hX hZmem).trans
    (middleSausage_ssubset_upperSausage hZmem hY)

/-- Strict subset ordering $\mathcal{S}'_{j_1} < \mathcal{S}'_{j_2}$ between top sausages for
`j₂ < j₁`. -/
theorem upperSausage_ssubset_upperSausage {N k : ℕ} {sz : Fin (k + 1) → ℕ}
    {j₁ j₂ : Fin (k + 1)} (hlt : j₂ < j₁) {X Y : Finset (Fin N)}
    (hX : X ∈ upperSausage N sz j₁) (hY : Y ∈ upperSausage N sz j₂) : X ⊂ Y := by
  have hXle := (Finset.mem_Ioc.mp hX).2
  have hYgt : upperEndpoint N sz j₂ ⊂ Y := (Finset.mem_Ioc.mp hY).1
  refine (hXle.trans fun x hx ↦ ?_).trans_ssubset hYgt
  have hx' := (Finset.mem_filter.mp hx).2
  have hsum : ∑ m ∈ Finset.Iic j₂, sz m ≤ ∑ m ∈ Finset.Iio j₁, sz m :=
    Finset.sum_le_sum_of_subset fun m hm ↦
      Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hm).trans_lt hlt)
  rw [mem_upperEndpoint_iff]; omega

/-- Bridge identity confirming `Nat.clog 2 M = ⌈Real.logb 2 M⌉₊` for every `1 ≤ M`. -/
theorem clog_two_eq_ceil_logb {M : ℕ} (hM : 1 ≤ M) :
    Nat.clog 2 M = ⌈Real.logb 2 (M : ℝ)⌉₊ := by
  rcases eq_or_lt_of_le hM with rfl | h1M
  · simp
  · set c := Nat.clog 2 M
    have hc_pos : 0 < c := Nat.clog_pos (by decide) h1M
    have hlow : 2 ^ (c - 1) < M := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) h1M
    have hhi : M ≤ 2 ^ c := Nat.le_pow_clog (by decide) M
    symm
    rw [Nat.ceil_eq_iff hc_pos.ne']
    refine ⟨?_, ?_⟩
    · have hcast : ((2 : ℝ) ^ (c - 1)) < (M : ℝ) := by exact_mod_cast hlow
      have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hcast
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    · have hcast : (M : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast hhi
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Nat.cast_pos.mpr (by omega)) hcast
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

/-- When `3 * k ≤ n + 1` and `∑ i, sausageStepSize n i.1 ≤ N`, the bottom sausage cardinalities
`|𝒮_0| < ... < |𝒮_k|` are strictly increasing. -/
theorem strictMono_card_lowerSausage_sausageStepSize {n k N : ℕ} (hk : 3 * k ≤ n + 1)
    (hN : ∑ i : Fin (k + 1), sausageStepSize n i.1 ≤ N) :
    StrictMono (fun i : Fin (k + 1) ↦
      (lowerSausage N (fun j : Fin (k + 1) ↦ sausageStepSize n j.1) i).card) := by
  have hstep : ∀ m < k, sausageStepSize n m < sausageStepSize n (m + 1) := by
    intro m hm
    have h1 : 1 ≤ n.choose m := Nat.choose_pos (by omega)
    have h2mul : 2 * n.choose m ≤ n.choose (m + 1) := by
      have hid := Nat.choose_succ_right_eq n m
      have hle : 2 * (m + 1) ≤ n - m := by omega
      nlinarith
    have hclog : Nat.clog 2 (n.choose m) < Nat.clog 2 (n.choose (m + 1)) := by
      rcases eq_or_lt_of_le h1 with heq1 | hgt1
      · rw [← heq1, Nat.clog_one_right]; exact Nat.clog_pos (by decide) (by omega)
      · rw [Nat.lt_clog_iff_pow_lt (by decide)]
        have hc := Nat.clog_pos (b := 2) (by decide) hgt1
        have hpred : 2 ^ (Nat.clog 2 (n.choose m) - 1) < n.choose m := by
          simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) hgt1
        have hpow : 2 ^ Nat.clog 2 (n.choose m) = 2 * 2 ^ (Nat.clog 2 (n.choose m) - 1) := by
          conv_lhs => rw [show Nat.clog 2 (n.choose m) =
            (Nat.clog 2 (n.choose m) - 1) + 1 by omega]
          ring
        omega
    rw [sausageStepSize_def, sausageStepSize_def]; omega
  have hsz_mono : StrictMono (fun i : Fin (k + 1) ↦ sausageStepSize n i.1) := by
    intro a b hab
    have hnat : ∀ d : ℕ, a.1 + d ≤ k → d > 0 →
        sausageStepSize n a.1 < sausageStepSize n (a.1 + d) := by
      intro d hd hdpos
      induction d with
      | zero => omega
      | succ d ih =>
        rcases eq_or_ne d 0 with rfl | hne
        · simpa using hstep a.1 (by omega)
        · exact (ih (by omega) (by omega)).trans (hstep (a.1 + d) (by omega))
    have hlt := hnat (b.1 - a.1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel' hab.le] at hlt
  intro a b hab
  dsimp only
  rw [card_lowerSausage hN a, card_lowerSausage hN b]
  have hpow : 2 ^ sausageStepSize n a.1 < 2 ^ sausageStepSize n b.1 :=
    Nat.pow_lt_pow_right (by decide) (hsz_mono hab)
  have hpos : 1 ≤ 2 ^ sausageStepSize n a.1 := Nat.one_le_two_pow
  omega

/-- When `3 * k ≤ n + 1` and `∑ i, sausageStepSize n i.1 ≤ N`, the top sausage cardinalities
`|𝒮'_0| < ... < |𝒮'_k|` are strictly increasing in `i` (`|𝒮'_k| > ... > |𝒮'_0|` along the chain).
-/
theorem strictAnti_card_upperSausage_sausageStepSize {n k N : ℕ} (hk : 3 * k ≤ n + 1)
    (hN : ∑ i : Fin (k + 1), sausageStepSize n i.1 ≤ N) :
    StrictMono (fun i : Fin (k + 1) ↦
      (upperSausage N (fun j : Fin (k + 1) ↦ sausageStepSize n j.1) i).card) := by
  intro a b hab
  dsimp only
  rw [card_upperSausage hN a, card_upperSausage hN b,
    ← card_lowerSausage hN a, ← card_lowerSausage hN b]
  exact strictMono_card_lowerSausage_sausageStepSize hk hN hab

end SausageChain

end Papers.arxiv_2402_13423
