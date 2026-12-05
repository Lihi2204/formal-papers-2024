module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05726.LeftTree

import Mathlib.Tactic.FinCases

/-!
# Preserved Patterns and the Succession Rule `Ω_pCat`

Formalization of the characterization of patterns preserved by the left-growing generating tree
(Propositions 1 and 2), the 10-vs-3 classification of length-3 patterns, and the Catalan
succession rule $\Omega_{\mathrm{pCat}}$ for $\mathcal{I}(101)$ and $\mathcal{I}(110)$ from
Section 2 and Section 5 of Benjamin Testart, *Generating trees growing on the left for
pattern-avoiding inversion sequences* (`arXiv:2411.05726`, DMTCS 27:1, 2025), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Preserved patterns (Proposition 1)**:
   A pattern $\rho$ that has a single zero, or has exactly two zeros and begins with `00`, is
   preserved under `leftChild` (equivalently, `Avoids` is preserved under `leftParent`). This
   applies in particular to `201` and `210`.
2. **Non-preserved patterns (Proposition 2)**:
   Any pattern $\rho$ of length $k \ge 2$ with at least two zeros that either begins with `000`
   or has a zero to the right of a positive entry fails preservation, via the two explicit
   constructions `(0,0,...,k-1,k-1) · ρ'` with `Z = {0, 1}` and `(0)^k · ρ` with
   `Z = {max(Zeros(σ))}`.
3. **Classification of length-3 patterns**:
   Exactly `10` of the `13` length-3 patterns satisfy Proposition 1, while `000`, `010`, and `100`
   satisfy Proposition 2 and admit explicit counterexample witnesses.
4. **The succession rule `Ω_pCat`**:
   We define `omegaPCat` (`(0)`, `(k) ⇝ (k+1), (i)^i` for `i ∈ [1, k]`) and prove that the
   left-growing generating trees for $\mathcal{I}(101)$ and $\mathcal{I}(110)$ are both
   described by `omegaPCat` via $\sigma \mapsto |\mathrm{Zeros}(\sigma)|$.

## Main declarations

- `Papers.arxiv_2411_05726.propNecessaryPatterns`,
  `Papers.arxiv_2411_05726.propNecessaryPatterns_of_leftParent`,
  `Papers.arxiv_2411_05726.avoids_leftParent_of_necessary`,
  `Papers.arxiv_2411_05726.avoids_leftParent_pat201`,
  `Papers.arxiv_2411_05726.avoids_leftParent_pat210`: Proposition 1 and applications.
- `Papers.arxiv_2411_05726.propSufficientPatterns`,
  `Papers.arxiv_2411_05726.propSufficientPatterns_leftParent`: Proposition 2.
- `Papers.arxiv_2411_05726.preserved_ten_length3_patterns`,
  `Papers.arxiv_2411_05726.nonpreserved_pat000`,
  `Papers.arxiv_2411_05726.nonpreserved_pat010`,
  `Papers.arxiv_2411_05726.nonpreserved_pat100`,
  `Papers.arxiv_2411_05726.nonpreserved_three_length3_patterns`: 10-vs-3 length-3 split.
- `Papers.arxiv_2411_05726.omegaPCat`, `Papers.arxiv_2411_05726.count_omegaPCat_children`,
  `Papers.arxiv_2411_05726.isGeneratingTree_omegaPCat_101`,
  `Papers.arxiv_2411_05726.isGeneratingTree_omegaPCat_110`: $\Omega_{\mathrm{pCat}}$ for
  $\mathcal{I}(101)$ and $\mathcal{I}(110)$.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 131–177, and
Section 5, lines 538–540):
- Section 2 (`\Omega_{\text{pCat}}`): `omegaPCat`, `count_omegaPCat_children`,
  `isGeneratingTree_omegaPCat_101`, `isGeneratingTree_omegaPCat_110`.
- Proposition `\ref{PropNecessaryPatterns}`: `propNecessaryPatterns`,
  `propNecessaryPatterns_of_leftParent`, `avoids_leftParent_of_necessary`,
  `avoids_leftParent_pat201`, `avoids_leftParent_pat210`.
- Proposition `\ref{PropSufficientPatterns}`: `propSufficientPatterns`,
  `propSufficientPatterns_leftParent`.
- Section 5 (10 preserved vs 3 non-preserved length-3 patterns):
  `preserved_ten_length3_patterns`, `nonpreserved_pat000`, `nonpreserved_pat010`,
  `nonpreserved_pat100`, `nonpreserved_three_length3_patterns`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset

/-! ### 1. Proposition 1: Patterns preserved by the left-growing tree -/

section NecessaryPatterns

private theorem rho_eq_zero_of_occ_eq_zero {n k : ℕ} {σ : InversionSeq n} {ρ : Fin k → ℕ}
    (hρ : IsPattern ρ) {q : Fin k ↪o Fin n}
    (hq : IsOrderIsomorphic (fun i ↦ (σ (q i)).val) ρ) {i : Fin k}
    (hi : (σ (q i)).val = 0) : ρ i = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ := hρ.2 i 0 (Nat.pos_of_ne_zero hne)
  have hlt := (hq j i).mpr (hj ▸ Nat.pos_of_ne_zero hne)
  dsimp only at hlt
  omega

private theorem occ_eq_of_rho_eq {n k : ℕ} {σ : InversionSeq n} {ρ : Fin k → ℕ}
    {q : Fin k ↪o Fin n} (hq : IsOrderIsomorphic (fun i ↦ (σ (q i)).val) ρ)
    {i j : Fin k} (hij : ρ i = ρ j) : (σ (q i)).val = (σ (q j)).val := by
  have h1 : ¬ (σ (q i)).val < (σ (q j)).val := by rw [hq i j, hij]; exact lt_irrefl _
  have h2 : ¬ (σ (q j)).val < (σ (q i)).val := by rw [hq j i, hij]; exact lt_irrefl _
  omega

private theorem eq_succ_of_ne_zero {n : ℕ} {p : Fin (n + 1)} (hp : p.val ≠ 0) :
    ∃ r : Fin n, p = r.succ ∧ r.val = p.val - 1 :=
  ⟨⟨p.val - 1, by omega⟩, Fin.ext (by simp; omega), rfl⟩

private theorem leftChild_succ_eq_zero_iff {n : ℕ} {σ : InversionSeq n} {Z : Finset (Fin n)}
    (hZ : Z ⊆ zeros σ) (r : Fin n) :
    (leftChild σ Z hZ r.succ).val = 0 ↔ (σ r).val = 0 ∧ r ∉ Z := by
  rw [leftChild_succ]
  by_cases hrZ : r ∈ Z
  · simp [hrZ, mem_zeros.mp (hZ hrZ)]
  · by_cases hr0 : (σ r).val = 0
    · simp [hrZ, hr0]
    · have hpos := Nat.pos_of_ne_zero hr0
      simp only [hrZ, hpos, ↓reduceIte, add_zero, hr0, false_and, iff_false]
      omega

private theorem leftChild_succ_eq_one_iff {n : ℕ} {σ : InversionSeq n} {Z : Finset (Fin n)}
    (hZ : Z ⊆ zeros σ) (r : Fin n) :
    (leftChild σ Z hZ r.succ).val = 1 ↔ (σ r).val = 0 ∧ r ∈ Z := by
  rw [leftChild_succ]
  by_cases hrZ : r ∈ Z
  · simp [hrZ, mem_zeros.mp (hZ hrZ)]
  · by_cases hr0 : (σ r).val = 0
    · simp [hrZ, hr0]
    · simp only [hrZ, Nat.pos_of_ne_zero hr0, ↓reduceIte, add_zero, hr0, false_and, iff_false]
      omega

private theorem leftChild_succ_of_pos {n : ℕ} {σ : InversionSeq n} {Z : Finset (Fin n)}
    (hZ : Z ⊆ zeros σ) {r : Fin n} (hpos : 0 < (σ r).val) :
    (leftChild σ Z hZ r.succ).val = (σ r).val + 1 := by
  have hrZ : r ∉ Z := fun hm ↦ Nat.ne_of_gt hpos (mem_zeros.mp (hZ hm))
  simp [leftChild_succ, hpos, hrZ]

private theorem leftChild_succ_ge_two_iff {n : ℕ} {σ : InversionSeq n} {Z : Finset (Fin n)}
    (hZ : Z ⊆ zeros σ) (r : Fin n) :
    2 ≤ (leftChild σ Z hZ r.succ).val ↔ 0 < (σ r).val := by
  rw [leftChild_succ]
  by_cases hrZ : r ∈ Z
  · simp [hrZ, mem_zeros.mp (hZ hrZ)]
  · by_cases hr0 : (σ r).val = 0
    · simp [hrZ, hr0]
    · simp only [hrZ, Nat.pos_of_ne_zero hr0, ↓reduceIte, add_zero, iff_true]
      omega

private theorem leftChild_filter_eq {n : ℕ} {σ : InversionSeq n} {τ : InversionSeq (n + 1)}
    (hτ : leftParent τ = σ) :
    ∃ hZ : (Finset.univ.filter fun i : Fin n ↦ (τ i.succ).val = 1) ⊆ zeros σ,
      leftChild σ (Finset.univ.filter fun i : Fin n ↦ (τ i.succ).val = 1) hZ = τ := by
  subst hτ
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [mem_zeros, val_leftParent, (Finset.mem_filter.mp hi).2]
  · simpa [leftParentChildEquiv_apply, leftParentChildEquiv_symm_apply] using
      (leftParentChildEquiv n).right_inv τ

private theorem hasOccurrence_leftChild_of_zeros_agree {n k : ℕ} {σ : InversionSeq n}
    {ρ : Fin k → ℕ} {q : Fin k ↪o Fin n}
    (hq : IsOrderIsomorphic (fun i ↦ (σ (q i)).val) ρ) {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ)
    (hagree : ∀ i j : Fin k, (σ (q i)).val = 0 → (σ (q j)).val = 0 → (q i ∈ Z ↔ q j ∈ Z)) :
    HasOccurrence (leftChild σ Z hZ) ρ := by
  refine ⟨OrderEmbedding.ofStrictMono (fun i ↦ (q i).succ)
    (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr (q.strictMono h)), fun i j ↦ ?_⟩
  change (leftChild σ Z hZ (q i).succ).val < (leftChild σ Z hZ (q j).succ).val ↔ ρ i < ρ j
  rw [leftChild_succ, leftChild_succ, ← hq i j]
  by_cases hi0 : (σ (q i)).val = 0 <;> by_cases hj0 : (σ (q j)).val = 0
  · have hiff := hagree i j hi0 hj0
    by_cases hiZ : q i ∈ Z <;> by_cases hjZ : q j ∈ Z <;> simp_all
  · have hjZ : q j ∉ Z := fun hm ↦ hj0 (mem_zeros.mp (hZ hm))
    by_cases hiZ : q i ∈ Z <;> simp [hi0, hiZ, hjZ, Nat.pos_of_ne_zero hj0]
  · have hiZ : q i ∉ Z := fun hm ↦ hi0 (mem_zeros.mp (hZ hm))
    by_cases hjZ : q j ∈ Z <;> simp [hiZ, hj0, hjZ, Nat.pos_of_ne_zero hi0]
  · have hiZ : q i ∉ Z := fun hm ↦ hi0 (mem_zeros.mp (hZ hm))
    have hjZ : q j ∉ Z := fun hm ↦ hj0 (mem_zeros.mp (hZ hm))
    simp [hiZ, hjZ, Nat.pos_of_ne_zero hi0, Nat.pos_of_ne_zero hj0]

private theorem hasOccurrence_leftChild_swap_zero {n k : ℕ} {σ : InversionSeq n}
    {ρ : Fin k → ℕ} (hk2 : 2 ≤ k)
    (hzeros : (Finset.univ.filter fun i : Fin k ↦ ρ i = 0).card = 2 ∧
      ρ ⟨0, by omega⟩ = 0 ∧ ρ ⟨1, by omega⟩ = 0)
    {q : Fin k ↪o Fin n} (hq : IsOrderIsomorphic (fun i ↦ (σ (q i)).val) ρ)
    {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ) (idx01 : Fin (n + 1)) (hidx_pos : 0 < idx01)
    (hidx_gt : ∀ i : Fin k, 2 ≤ i.val → idx01 < (q i).succ)
    (hidx_val : (leftChild σ Z hZ idx01).val = 0)
    (hpos_ge2 : ∀ i : Fin k, 2 ≤ i.val → 0 < (σ (q i)).val) :
    HasOccurrence (leftChild σ Z hZ) ρ := by
  let qfun : Fin k → Fin (n + 1) :=
    fun i ↦ if i.val = 0 then 0 else if i.val = 1 then idx01 else (q i).succ
  have hsm : StrictMono qfun := by
    intro i j hij
    have hijv : i.val < j.val := hij
    dsimp only [qfun]
    split_ifs with hi0 hj0 hj1 hj0 hj1 <;>
      first
      | omega
      | exact Fin.succ_pos _
      | exact hidx_gt j (by omega)
      | exact Fin.succ_lt_succ_iff.mpr (q.strictMono hij)
  refine ⟨OrderEmbedding.ofStrictMono qfun hsm, fun i j ↦ ?_⟩
  have hrho_z : ∀ t : Fin k, t.val < 2 → ρ t = 0 := by
    intro t ht
    rcases (by omega : t.val = 0 ∨ t.val = 1) with h0 | h1
    · exact (congrArg ρ (Fin.ext h0)).trans hzeros.2.1
    · exact (congrArg ρ (Fin.ext h1)).trans hzeros.2.2
  have hrho_pos : ∀ t : Fin k, 2 ≤ t.val → 0 < ρ t := by
    intro t ht
    by_contra htz
    have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩, t} : Finset (Fin k)) ⊆
        Finset.univ.filter fun u : Fin k ↦ ρ u = 0 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | rfl | rfl <;>
        exact ⟨Finset.mem_univ _, by first | exact hzeros.2.1 | exact hzeros.2.2 | omega⟩
    have hcard := Finset.card_le_card hsub
    have h3 : ({⟨0, by omega⟩, ⟨1, by omega⟩, t} : Finset (Fin k)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Fin.ext_iff]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    omega
  have hval : ∀ t : Fin k, (leftChild σ Z hZ (qfun t)).val =
      if t.val < 2 then 0 else (σ (q t)).val + 1 := by
    intro t
    by_cases ht0 : t.val = 0
    · have hq0 : qfun t = 0 := by simp [qfun, ht0]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : t.val < 2) h), hq0, leftChild_zero]
    · by_cases ht1 : t.val = 1
      · have hq1 : qfun t = idx01 := by simp [qfun, ht1]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : t.val < 2) h), hq1, hidx_val]
      · have hq2 : qfun t = (q t).succ := by simp [qfun, ht0, ht1]
        have hp := hpos_ge2 t (by omega)
        have hnotZ : q t ∉ Z := fun hm ↦ Nat.ne_of_gt hp (mem_zeros.mp (hZ hm))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hq2, leftChild_succ]
        simp [hp, hnotZ]
  change (leftChild σ Z hZ (qfun i)).val < (leftChild σ Z hZ (qfun j)).val ↔ ρ i < ρ j
  rw [hval i, hval j]
  by_cases hi2 : i.val < 2 <;> by_cases hj2 : j.val < 2
  · simp [hi2, hj2, hrho_z i hi2, hrho_z j hj2]
  · simp [hi2, hj2, hrho_z i hi2, hrho_pos j (by omega)]
  · simp [hi2, hj2, hrho_z j hj2]
  · simp only [hi2, hj2, ↓reduceIte, Nat.add_lt_add_iff_right]
    exact hq i j

/-- **Proposition 1 (`PropNecessaryPatterns`)**: If `ρ` is a pattern containing either a single
zero or exactly two zeros both at the front (`00`), and `σ` contains `ρ`, then every child
`leftChild σ Z hZ` also contains `ρ`. -/
theorem propNecessaryPatterns {n k : ℕ} {σ : InversionSeq n} {ρ : Fin k → ℕ}
    (hρ : IsPattern ρ)
    (hzero : (Finset.univ.filter fun i : Fin k ↦ ρ i = 0).card = 1 ∨
      ∃ hk2 : 2 ≤ k, (Finset.univ.filter fun i : Fin k ↦ ρ i = 0).card = 2 ∧
        ρ ⟨0, by omega⟩ = 0 ∧ ρ ⟨1, by omega⟩ = 0)
    (hocc : HasOccurrence σ ρ) {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ) :
    HasOccurrence (leftChild σ Z hZ) ρ := by
  obtain ⟨q, hq⟩ := hocc
  rcases hzero with h1 | ⟨hk2, hcard2, h00, h01⟩
  · refine hasOccurrence_leftChild_of_zeros_agree hq hZ fun i j hi0 hj0 ↦ ?_
    have hi_mem : i ∈ Finset.univ.filter fun t : Fin k ↦ ρ t = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rho_eq_zero_of_occ_eq_zero hρ hq hi0⟩
    have hj_mem : j ∈ Finset.univ.filter fun t : Fin k ↦ ρ t = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rho_eq_zero_of_occ_eq_zero hρ hq hj0⟩
    have heq : i = j := Finset.card_le_one.mp (le_of_eq h1) i hi_mem j hj_mem
    subst heq; exact Iff.rfl
  · let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    have h01_eq : (σ (q i0)).val = (σ (q i1)).val := occ_eq_of_rho_eq hq (h00.trans h01.symm)
    by_cases hv : (σ (q i0)).val = 0
    · have hv1 : (σ (q i1)).val = 0 := h01_eq.symm.trans hv
      have huniq0 : ∀ t : Fin k, (σ (q t)).val = 0 → t = i0 ∨ t = i1 := by
        intro t ht
        have hrt := rho_eq_zero_of_occ_eq_zero hρ hq ht
        have hsub : ({i0, i1} : Finset (Fin k)) =
            Finset.univ.filter fun u : Fin k ↦ ρ u = 0 := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rw [Finset.mem_filter]
            rcases hu with rfl | rfl <;> exact ⟨Finset.mem_univ _, by assumption⟩
          · rw [hcard2, Finset.card_pair (by simp [i0, i1, Fin.ext_iff])]
        have ht_mem : t ∈ ({i0, i1} : Finset (Fin k)) :=
          hsub ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt⟩
        simpa [Finset.mem_insert, Finset.mem_singleton] using ht_mem
      have hpos_ge2 : ∀ t : Fin k, 2 ≤ t.val → 0 < (σ (q t)).val := by
        intro t ht
        by_contra h0
        rcases huniq0 t (Nat.eq_zero_of_not_pos h0) with rfl | rfl <;> simp [i0, i1] at ht
      by_cases hZ0 : q i0 ∈ Z <;> by_cases hZ1 : q i1 ∈ Z
      · refine hasOccurrence_leftChild_of_zeros_agree hq hZ fun a b ha hb ↦ ?_
        rcases huniq0 a ha with rfl | rfl <;> rcases huniq0 b hb with rfl | rfl <;>
          simp [hZ0, hZ1]
      · refine hasOccurrence_leftChild_swap_zero hk2 ⟨hcard2, h00, h01⟩ hq hZ (q i1).succ
          (Fin.succ_pos _)
          (fun t ht ↦ Fin.succ_lt_succ_iff.mpr (q.strictMono (Fin.mk_lt_mk.mpr (by omega))))
          (by simp [leftChild_succ, hv1, hZ1]) hpos_ge2
      · refine hasOccurrence_leftChild_swap_zero hk2 ⟨hcard2, h00, h01⟩ hq hZ (q i0).succ
          (Fin.succ_pos _)
          (fun t ht ↦ Fin.succ_lt_succ_iff.mpr (q.strictMono (Fin.mk_lt_mk.mpr (by omega))))
          (by simp [leftChild_succ, hv, hZ0]) hpos_ge2
      · refine hasOccurrence_leftChild_of_zeros_agree hq hZ fun a b ha hb ↦ ?_
        rcases huniq0 a ha with rfl | rfl <;> rcases huniq0 b hb with rfl | rfl <;>
          simp [hZ0, hZ1]
    · refine hasOccurrence_leftChild_of_zeros_agree hq hZ fun a b ha hb ↦ ?_
      have hra := rho_eq_zero_of_occ_eq_zero hρ hq ha
      have hval := occ_eq_of_rho_eq hq (hra.trans h00.symm)
      exact absurd (hval.symm.trans ha) hv

/-- Corollary of Proposition 1 in terms of `leftParent`: if `leftParent τ` contains `ρ`, then
`τ` contains `ρ`. -/
theorem propNecessaryPatterns_of_leftParent {n k : ℕ} {τ : InversionSeq (n + 1)}
    {ρ : Fin k → ℕ} (hρ : IsPattern ρ)
    (hzero : (Finset.univ.filter fun i : Fin k ↦ ρ i = 0).card = 1 ∨
      ∃ hk2 : 2 ≤ k, (Finset.univ.filter fun i : Fin k ↦ ρ i = 0).card = 2 ∧
        ρ ⟨0, by omega⟩ = 0 ∧ ρ ⟨1, by omega⟩ = 0)
    (hocc : HasOccurrence (leftParent τ) ρ) : HasOccurrence τ ρ := by
  obtain ⟨hZ, hτ⟩ := leftChild_filter_eq (rfl : leftParent τ = leftParent τ)
  rw [← hτ]
  exact propNecessaryPatterns hρ hzero hocc hZ

/-- Avoidance version of Proposition 1: if `τ` avoids `ρ`, then `leftParent τ` avoids `ρ`. -/
theorem avoids_leftParent_of_necessary {n k : ℕ} {τ : InversionSeq (n + 1)}
    {ρ : Fin k → ℕ} (hρ : IsPattern ρ)
    (hzero : (Finset.univ.filter fun i : Fin k ↦ ρ i = 0).card = 1 ∨
      ∃ hk2 : 2 ≤ k, (Finset.univ.filter fun i : Fin k ↦ ρ i = 0).card = 2 ∧
        ρ ⟨0, by omega⟩ = 0 ∧ ρ ⟨1, by omega⟩ = 0)
    (havoid : Avoids τ ρ) : Avoids (leftParent τ) ρ :=
  fun hocc ↦ havoid (propNecessaryPatterns_of_leftParent hρ hzero hocc)

/-- Specialization of Proposition 1 to `201`: `leftParent` preserves avoidance of `201`. -/
theorem avoids_leftParent_pat201 {n : ℕ} {τ : InversionSeq (n + 1)}
    (havoid : Avoids τ pat201) : Avoids (leftParent τ) pat201 :=
  avoids_leftParent_of_necessary isPattern_pat201 (Or.inl (by decide)) havoid

/-- Specialization of Proposition 1 to `210`: `leftParent` preserves avoidance of `210`. -/
theorem avoids_leftParent_pat210 {n : ℕ} {τ : InversionSeq (n + 1)}
    (havoid : Avoids τ pat210) : Avoids (leftParent τ) pat210 :=
  avoids_leftParent_of_necessary isPattern_pat210 (Or.inl (by decide)) havoid

end NecessaryPatterns

/-! ### 2. Proposition 2: Non-preserved patterns and explicit witnesses -/

section SufficientPatterns

private theorem propSufficientPatterns_case000 {k : ℕ} {ρ : Fin k → ℕ}
    (hρ : IsPattern ρ) (hk3 : 3 ≤ k) (h0 : ρ ⟨0, by omega⟩ = 0)
    (h1 : ρ ⟨1, by omega⟩ = 0) (h2 : ρ ⟨2, by omega⟩ = 0) :
    ∃ (n : ℕ) (σ : InversionSeq n) (Z : Finset (Fin n)) (hZ : Z ⊆ zeros σ),
      HasOccurrence σ ρ ∧ Avoids (leftChild σ Z hZ) ρ := by
  let n : ℕ := 2 * k + (k - 2)
  let v : Fin n → ℕ := fun p ↦
    if hp : p.val < 2 * k then p.val / 2
    else
      let i : Fin k := ⟨p.val - 2 * k + 2, by omega⟩
      ρ i + if 0 < ρ i then k else 0
  have hv : ∀ p : Fin n, v p ≤ p.val := fun p ↦ by
    dsimp only [v]
    by_cases hp : p.val < 2 * k
    · simp only [hp, ↓reduceDIte]; exact Nat.div_le_self _ _
    · simp only [hp, ↓reduceDIte]
      have hlt := lt_length_of_isPattern hρ ⟨p.val - 2 * k + 2, by omega⟩
      split_ifs <;> omega
  let σ : InversionSeq n := ofTuple v hv
  let Z : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hrZ_iff : ∀ r : Fin n, r ∈ Z ↔ r.val < 2 := fun r ↦ by
    simp only [Z, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hZ : Z ⊆ zeros σ := fun p hp ↦ by
    rw [mem_zeros]
    have hp2 : p.val < 2 := (hrZ_iff p).mp hp
    rcases (by omega : p.val = 0 ∨ p.val = 1) with h0' | h1'
    · simp [σ, v, h0', show 0 < 2 * k by omega]
    · simp [σ, v, h1', show 1 < 2 * k by omega]
  refine ⟨n, σ, Z, hZ, ?_, ?_⟩
  · let qfun : Fin k → Fin n := fun i ↦
      if hi : i.val < 2 then ⟨i.val, by omega⟩ else ⟨2 * k + (i.val - 2), by omega⟩
    have hsm : StrictMono qfun := fun i j hij ↦ by
      have : i.val < j.val := hij
      dsimp only [qfun]; split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
    have hqval : ∀ i : Fin k, (σ (qfun i)).val = ρ i + if 0 < ρ i then k else 0 := fun i ↦ by
      dsimp only [σ, val_ofTuple, qfun, v]
      by_cases hi0 : i.val = 0
      · have hri : ρ i = 0 := (congrArg ρ (Fin.ext hi0)).trans h0
        simp [hi0, hri, show 0 < 2 * k by omega]
      · by_cases hi1 : i.val = 1
        · have hri : ρ i = 0 := (congrArg ρ (Fin.ext hi1)).trans h1
          simp [hi1, hri, show 1 < 2 * k by omega]
        · have hi2 : ¬ i.val < 2 := by omega
          have hge : ¬ 2 * k + (i.val - 2) < 2 * k := by omega
          simp only [hi2, ↓reduceDIte, hge]
          exact congrArg (fun t ↦ ρ t + if 0 < ρ t then k else 0) (Fin.ext (by simp; omega))
    refine ⟨OrderEmbedding.ofStrictMono qfun hsm, fun i j ↦ ?_⟩
    change (σ (qfun i)).val < (σ (qfun j)).val ↔ ρ i < ρ j
    rw [hqval i, hqval j]; split_ifs <;> omega
  · rintro ⟨q, hq⟩
    let τ := leftChild σ Z hZ
    let v0 := (τ (q ⟨0, by omega⟩)).val
    have hv1 : (τ (q ⟨1, by omega⟩)).val = v0 := occ_eq_of_rho_eq hq (h1.trans h0.symm)
    have hv2 : (τ (q ⟨2, by omega⟩)).val = v0 := occ_eq_of_rho_eq hq (h2.trans h0.symm)
    by_cases hv0_zero : v0 = 0
    · let zrho := Finset.univ.filter fun i : Fin k ↦ ρ i = 0
      let tail : Finset (Fin (n + 1)) :=
        ((zrho.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).image fun i : Fin k ↦
          ⟨2 * k + (i.val - 2) + 1, by omega⟩
      have hsub : zrho.image q ⊆ insert 0 tail := by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        have hi0 : ρ i = 0 := (Finset.mem_filter.mp hi).2
        have htp : (τ (q i)).val = 0 := (occ_eq_of_rho_eq hq (hi0.trans h0.symm)).trans hv0_zero
        by_cases hq0 : (q i).val = 0
        · have hqi0 : q i = 0 := Fin.ext hq0
          rw [hqi0]; exact Finset.mem_insert_self _ _
        · obtain ⟨r, hr, hr_val⟩ := eq_succ_of_ne_zero hq0
          rw [hr] at htp
          obtain ⟨hσr, hr_notZ⟩ := (leftChild_succ_eq_zero_iff hZ r).mp htp
          have hr2 : 2 ≤ r.val := by have := (hrZ_iff r).not.mp hr_notZ; omega
          have hr_lt : ¬ r.val < 2 * k := fun hlt ↦ by
            have : (σ r).val = r.val / 2 := by simp [σ, v, hlt]
            omega
          let idx : Fin k := ⟨r.val - 2 * k + 2, by omega⟩
          have hidx0 : ρ idx = 0 := by
            have h := hσr
            simp only [σ, val_ofTuple, v, hr_lt, ↓reduceDIte] at h
            split_ifs at h <;> omega
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨idx, ?_, ?_⟩)
          · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, zrho,
              ne_eq, Fin.ext_iff]
            exact ⟨by dsimp only [idx]; omega, by dsimp only [idx]; omega, hidx0⟩
          · ext; dsimp only [idx]; omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ q.injective] at hle
      have h0m : (⟨0, by omega⟩ : Fin k) ∈ zrho := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      have h1m : (⟨1, by omega⟩ : Fin k) ∈ zrho.erase ⟨0, by omega⟩ := Finset.mem_erase.mpr
        ⟨by simp [Fin.ext_iff], Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
      have hcard_tail : tail.card ≤ zrho.card - 2 := by
        refine le_trans Finset.card_image_le ?_
        rw [Finset.card_erase_of_mem h1m, Finset.card_erase_of_mem h0m, Nat.sub_sub]
      have hcard_ins : (insert 0 tail).card ≤ 1 + tail.card :=
        (Finset.card_insert_le 0 tail).trans_eq (Nat.add_comm _ 1)
      have h3 : 3 ≤ zrho.card := by
        calc 3 = ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin k)).card := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [Fin.ext_iff]
              · simp [Fin.ext_iff]
          _ ≤ zrho.card := Finset.card_le_card fun u hu ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rw [Finset.mem_filter]
              rcases hu with rfl | rfl | rfl <;> exact ⟨Finset.mem_univ _, by assumption⟩
      omega
    · by_cases hv0_le : v0 ≤ k
      · have hpair : ∀ p : Fin (n + 1), (τ p).val = v0 →
            p ∈ ({⟨2 * (v0 - 1) + 1, by omega⟩,
              ⟨2 * (v0 - 1) + 2, by omega⟩} : Finset (Fin (n + 1))) := fun p hp ↦ by
          by_cases hp0 : p.val = 0
          · have hp' : p = 0 := Fin.ext hp0
            rw [hp', leftChild_zero] at hp; exact absurd hp.symm hv0_zero
          · obtain ⟨r, hr, hr_val⟩ := eq_succ_of_ne_zero hp0
            rw [hr] at hp
            by_cases hr_lt : r.val < 2 * k
            · have hrval : r.val / 2 + 1 = v0 := by
                by_cases hrZ : r ∈ Z
                · have h1 := (leftChild_succ_eq_one_iff hZ r).mpr ⟨mem_zeros.mp (hZ hrZ), hrZ⟩
                  have : r.val < 2 := (hrZ_iff r).mp hrZ
                  change (leftChild σ Z hZ r.succ).val = v0 at hp
                  omega
                · have : 2 ≤ r.val := by have := (hrZ_iff r).not.mp hrZ; omega
                  have hσr : (σ r).val = r.val / 2 := by simp [σ, v, hr_lt]
                  rw [leftChild_succ_of_pos hZ (by omega), hσr] at hp
                  exact hp
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
            · have hrZ : r ∉ Z := fun hm ↦ hr_lt (by have := (hrZ_iff r).mp hm; omega)
              let idx : Fin k := ⟨r.val - 2 * k + 2, by omega⟩
              have hσr : (σ r).val = ρ idx + if 0 < ρ idx then k else 0 := by
                simp [σ, v, hr_lt, idx]
              by_cases hρ0 : ρ idx = 0
              · have h0' := (leftChild_succ_eq_zero_iff hZ r).mpr
                  ⟨by rw [hσr, hρ0]; rfl, hrZ⟩
                change (leftChild σ Z hZ r.succ).val = v0 at hp
                omega
              · rw [leftChild_succ_of_pos hZ (by rw [hσr]; split_ifs <;> omega), hσr] at hp
                split_ifs at hp <;> omega
        have hsub : ({q ⟨0, by omega⟩, q ⟨1, by omega⟩, q ⟨2, by omega⟩} :
            Finset (Fin (n + 1))) ⊆
            {⟨2 * (v0 - 1) + 1, by omega⟩, ⟨2 * (v0 - 1) + 2, by omega⟩} := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact hpair _ rfl
          · exact hpair _ hv1
          · exact hpair _ hv2
        have hle := Finset.card_le_card hsub
        have h3 : ({q ⟨0, by omega⟩, q ⟨1, by omega⟩, q ⟨2, by omega⟩} :
            Finset (Fin (n + 1))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [q.eq_iff_eq, Fin.ext_iff]
          · simp [q.eq_iff_eq, Fin.ext_iff]
        have h2c : ({⟨2 * (v0 - 1) + 1, by omega⟩,
            ⟨2 * (v0 - 1) + 2, by omega⟩} : Finset (Fin (n + 1))).card ≤ 2 := Finset.card_le_two
        omega
      · have hsub : Finset.univ.image (fun i : Fin k ↦ (q i).val) ⊆
            Finset.Ico (2 * k + 1) (n + 1) := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          have hge : v0 ≤ (τ (q i)).val := by
            by_contra hlt
            have hri := (hq i ⟨0, by omega⟩).mp (Nat.lt_of_not_ge hlt)
            rw [h0] at hri; omega
          have hqi_ge : 2 * k + 1 ≤ (q i).val := by
            by_contra hlt
            by_cases hq0 : (q i).val = 0
            · have hqi0 : q i = 0 := Fin.ext hq0
              rw [hqi0, leftChild_zero] at hge; omega
            · obtain ⟨r, hr, hr_val⟩ := eq_succ_of_ne_zero hq0
              rw [hr] at hge
              have hr_lt : r.val < 2 * k := by omega
              by_cases hrZ : r ∈ Z
              · have h1 := (leftChild_succ_eq_one_iff hZ r).mpr ⟨mem_zeros.mp (hZ hrZ), hrZ⟩
                change v0 ≤ (leftChild σ Z hZ r.succ).val at hge
                omega
              · have hσr : (σ r).val = r.val / 2 := by simp [σ, v, hr_lt]
                have : 2 ≤ r.val := by have := (hrZ_iff r).not.mp hrZ; omega
                rw [leftChild_succ_of_pos hZ (by omega), hσr] at hge
                omega
          exact Finset.mem_Ico.mpr ⟨hqi_ge, (q i).isLt⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ q.injective (Fin.ext h)),
          Finset.card_fin, Nat.card_Ico] at hle
        omega

private theorem propSufficientPatterns_caseInvBottom {k : ℕ} {ρ : Fin k → ℕ}
    (hρ : IsPattern ρ) (hk2 : 2 ≤ k)
    (hz2 : 2 ≤ (Finset.univ.filter fun i : Fin k ↦ ρ i = 0).card)
    (i₀ j₀ : Fin k) (hij0 : i₀ < j₀) (hi0_pos : 0 < ρ i₀) (hj0_zero : ρ j₀ = 0) :
    ∃ (n : ℕ) (σ : InversionSeq n) (Z : Finset (Fin n)) (hZ : Z ⊆ zeros σ),
      HasOccurrence σ ρ ∧ Avoids (leftChild σ Z hZ) ρ := by
  let n : ℕ := k + k
  let v : Fin n → ℕ := fun p ↦ if hp : p.val < k then 0 else ρ ⟨p.val - k, by omega⟩
  have hv : ∀ p : Fin n, v p ≤ p.val := fun p ↦ by
    dsimp only [v]
    by_cases hp : p.val < k
    · simp [hp]
    · simp only [hp, ↓reduceDIte]
      have hlt := lt_length_of_isPattern hρ ⟨p.val - k, by omega⟩; omega
  let σ : InversionSeq n := ofTuple v hv
  have hne : (zeros σ).Nonempty := ⟨⟨0, by omega⟩, by simp [mem_zeros, σ, v]⟩
  let m : Fin n := (zeros σ).max' hne
  have hm_mem : m ∈ zeros σ := Finset.max'_mem _ hne
  have hm_ge : k + j₀.val ≤ m.val := Finset.le_max' (zeros σ) ⟨k + j₀.val, by omega⟩ (by
    simp [mem_zeros, σ, v, show ¬ k + j₀.val < k by omega, hj0_zero])
  let jmax : Fin k := ⟨m.val - k, by omega⟩
  have hjmax_zero : ρ jmax = 0 := by
    have hm0 := mem_zeros.mp hm_mem
    have hnot : ¬ m.val < k := by omega
    simpa [σ, v, hnot, jmax] using hm0
  have hij_max : i₀ < jmax := Fin.mk_lt_mk.mpr (by have : i₀.val < j₀.val := hij0; omega)
  let Z : Finset (Fin n) := {m}
  have hZ : Z ⊆ zeros σ := Finset.singleton_subset_iff.mpr hm_mem
  refine ⟨n, σ, Z, hZ, ?_, ?_⟩
  · refine ⟨OrderEmbedding.ofStrictMono (fun i : Fin k ↦ ⟨k + i.val, by omega⟩)
      (fun a b h ↦ Fin.mk_lt_mk.mpr (by have : a.val < b.val := h; omega)), fun i j ↦ ?_⟩
    have hσv : ∀ t : Fin k, (σ ⟨k + t.val, by omega⟩).val = ρ t := fun t ↦ by
      simp [σ, v, show ¬ k + t.val < k by omega]
    change (σ ⟨k + i.val, _⟩).val < (σ ⟨k + j.val, _⟩).val ↔ ρ i < ρ j
    rw [hσv i, hσv j]
  · rintro ⟨q, hq⟩
    let τ := leftChild σ Z hZ
    let zrho := Finset.univ.filter fun t : Fin k ↦ ρ t = 0
    let v0 := (τ (q jmax)).val
    have hv_eq : ∀ t ∈ zrho, (τ (q t)).val = v0 := fun t ht ↦
      occ_eq_of_rho_eq hq ((Finset.mem_filter.mp ht).2.trans hjmax_zero.symm)
    have hτ_le_k : ∀ p : Fin (n + 1), p.val ≤ k → (τ p).val = 0 := fun p hp ↦ by
      by_cases hp0 : p.val = 0
      · have hp' : p = 0 := Fin.ext hp0; rw [hp', leftChild_zero]
      · obtain ⟨r, hr, _⟩ := eq_succ_of_ne_zero hp0
        rw [hr]
        exact (leftChild_succ_eq_zero_iff hZ r).mpr
          ⟨by simp [σ, v, show r.val < k by omega], by simp [Z, Fin.ext_iff]; omega⟩
    by_cases hv0 : v0 = 0
    · let bot := Finset.univ.filter fun t : Fin k ↦ ρ t = 0 ∧ ∃ s : Fin k, s < t ∧ 0 < ρ s
      have hjmax_bot : jmax ∈ bot :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjmax_zero, i₀, hij_max, hi0_pos⟩
      let φ : Fin k → Fin k := fun t ↦ ⟨(q t).val - (k + 1), by omega⟩
      have hbot_info : ∀ t ∈ bot, k + 1 ≤ (q t).val ∧
          ∃ s : Fin k, s < t ∧ 0 < ρ s ∧ 0 < (τ (q s)).val ∧ k + 1 ≤ (q s).val := fun t ht ↦ by
        obtain ⟨_, hrt0, s, hst, hrs⟩ := Finset.mem_filter.mp ht
        have hqt0 : (τ (q t)).val = 0 :=
          (hv_eq t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt0⟩)).trans hv0
        have hqs_pos : 0 < (τ (q s)).val := by
          have hlt := (hq t s).mpr (by rw [hrt0]; exact hrs)
          change (τ (q t)).val < (τ (q s)).val at hlt; omega
        have hqs_ge : k + 1 ≤ (q s).val := by
          by_contra hle; have h0 := hτ_le_k (q s) (by omega); omega
        have hstq : (q s).val < (q t).val := q.strictMono hst
        exact ⟨by omega, s, hst, hrs, hqs_pos, hqs_ge⟩
      have hmap : bot.image φ ⊆ bot.erase jmax := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        have hrt0 : ρ t = 0 := (Finset.mem_filter.mp ht).2.1
        obtain ⟨hqt_ge, s, hst, _, hqs_pos, hqs_ge⟩ := hbot_info t ht
        have hqt0 : (τ (q t)).val = 0 :=
          (hv_eq t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt0⟩)).trans hv0
        obtain ⟨r, hr, hr_val⟩ := eq_succ_of_ne_zero (by omega : (q t).val ≠ 0)
        rw [hr] at hqt0
        obtain ⟨hσr0, hrZ⟩ := (leftChild_succ_eq_zero_iff hZ r).mp hqt0
        have hr_ne : r ≠ m := fun hrm ↦ hrZ (Finset.mem_singleton.mpr hrm)
        have hr_lt_m : r < m := lt_of_le_of_ne (Finset.le_max' _ _ (mem_zeros.mpr hσr0)) hr_ne
        obtain ⟨r', hr', hr'_val⟩ := eq_succ_of_ne_zero (by omega : (q s).val ≠ 0)
        rw [hr'] at hqs_pos
        have hr'_lt_r : r' < r := Fin.mk_lt_mk.mpr (by
          have hstq : (q s).val < (q t).val := q.strictMono hst; omega)
        have hr'Z : r' ∉ Z := fun hrm ↦
          ne_of_lt (lt_trans hr'_lt_r hr_lt_m) (Finset.mem_singleton.mp hrm)
        have hσr' : 0 < (σ r').val := by
          by_contra h0
          have h0' := (leftChild_succ_eq_zero_iff hZ r').mpr ⟨Nat.eq_zero_of_not_pos h0, hr'Z⟩
          change 0 < (leftChild σ Z hZ r'.succ).val at hqs_pos
          omega
        let s' : Fin k := ⟨r'.val - k, by omega⟩
        have hrs' : 0 < ρ s' := by
          have hnot : ¬ r'.val < k := by omega
          simpa [σ, v, hnot, s'] using hσr'
        have hφ_eq : φ t = ⟨r.val - k, by omega⟩ := by ext; simp [φ, hr_val]; omega
        have hφ_rho : ρ (φ t) = 0 := by
          have hnot : ¬ r.val < k := by omega
          rw [hφ_eq]; simpa [σ, v, hnot] using hσr0
        have hφ_ne : φ t ≠ jmax := fun heq ↦ hr_ne (Fin.ext (by
          have := congrArg Fin.val heq; simp [hφ_eq, jmax] at this; omega))
        have hs'_lt : s' < φ t := by
          rw [hφ_eq]; exact Fin.mk_lt_mk.mpr (by have : r'.val < r.val := hr'_lt_r; omega)
        exact Finset.mem_erase.mpr ⟨hφ_ne, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hφ_rho, s', hs'_lt, hrs'⟩⟩
      have hinj : Set.InjOn φ (bot : Finset (Fin k)) := fun a ha b hb hab ↦ by
        have hga := (hbot_info a ha).1
        have hgb := (hbot_info b hb).1
        have hv_eq_val := congrArg Fin.val hab; simp only [φ] at hv_eq_val
        exact q.injective (Fin.ext (by omega))
      have hcard_le := Finset.card_le_card hmap
      rw [Finset.card_image_of_injOn hinj] at hcard_le
      have hlt_erase := Finset.card_erase_lt_of_mem hjmax_bot
      omega
    · by_cases hv1 : v0 = 1
      · have huniq1 : ∀ p : Fin (n + 1), (τ p).val = 1 → p = m.succ := fun p hp ↦ by
          by_cases hp0 : p.val = 0
          · have hp' : p = 0 := Fin.ext hp0; rw [hp', leftChild_zero] at hp; omega
          · obtain ⟨r, hr, _⟩ := eq_succ_of_ne_zero hp0
            rw [hr] at hp
            have hrZ := ((leftChild_succ_eq_one_iff hZ r).mp hp).2
            rw [hr, Finset.mem_singleton.mp hrZ]
        obtain ⟨t1, ht1, t2, ht2, hne12⟩ :=
          Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hz2)
        exact hne12 (q.injective ((huniq1 _ ((hv_eq t1 ht1).trans hv1)).trans
          (huniq1 _ ((hv_eq t2 ht2).trans hv1)).symm))
      · have hge2_all : ∀ t : Fin k, 2 ≤ (τ (q t)).val := fun t ↦ by
          by_contra hlt
          have hrt := (hq t jmax).mp (by omega : (τ (q t)).val < (τ (q jmax)).val)
          rw [hjmax_zero] at hrt; omega
        have hqt_ge : ∀ t : Fin k, k + 1 ≤ (q t).val := fun t ↦ by
          have := hge2_all t
          by_contra hlt; have h0 := hτ_le_k (q t) (by omega); omega
        let ψ : Fin k → Fin k := fun t ↦ ⟨(q t).val - (k + 1), by omega⟩
        have hsub : Finset.univ.image ψ ⊆ Finset.univ.filter fun u : Fin k ↦ 0 < ρ u := by
          intro u hu
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
          have hge2 := hge2_all t
          have hqt := hqt_ge t
          obtain ⟨r, hr, hr_val⟩ := eq_succ_of_ne_zero (by omega : (q t).val ≠ 0)
          rw [hr] at hge2
          have hσ_pos := (leftChild_succ_ge_two_iff hZ r).mp hge2
          have hnot : ¬ r.val < k := by omega
          have hψ_eq : ψ t = ⟨r.val - k, by omega⟩ := by ext; simp [ψ, hr_val]; omega
          rw [hψ_eq, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa [σ, v, hnot] using hσ_pos⟩
        have hinj : Set.InjOn ψ (Finset.univ : Finset (Fin k)) := fun a _ b _ hab ↦ by
          have ha := hqt_ge a; have hb := hqt_ge b
          have hv_eq_val := congrArg Fin.val hab; simp only [ψ] at hv_eq_val
          exact q.injective (Fin.ext (by omega))
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin] at hle
        have heq : (Finset.univ.filter fun u : Fin k ↦ 0 < ρ u) = Finset.univ \ zrho := by
          ext u; simp [zrho, Nat.pos_iff_ne_zero]
        rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin] at hle
        have hz_card : 2 ≤ zrho.card := hz2
        omega

/-- **Proposition 2 (`PropSufficientPatterns`)**: If `ρ` is a pattern of length `k ≥ 2` with
at least two zeros that either begins with `000` or has a zero to the right of a positive entry,
then there exist `σ` containing `ρ` and a child `leftChild σ Z hZ` avoiding `ρ`. -/
theorem propSufficientPatterns {k : ℕ} {ρ : Fin k → ℕ}
    (hρ : IsPattern ρ) (hk2 : 2 ≤ k)
    (hz2 : 2 ≤ (Finset.univ.filter fun i : Fin k ↦ ρ i = 0).card)
    (hcase : (∃ hk3 : 3 ≤ k,
        ρ ⟨0, by omega⟩ = 0 ∧ ρ ⟨1, by omega⟩ = 0 ∧ ρ ⟨2, by omega⟩ = 0) ∨
      (∃ i j : Fin k, i < j ∧ 0 < ρ i ∧ ρ j = 0)) :
    ∃ (n : ℕ) (σ : InversionSeq n) (Z : Finset (Fin n)) (hZ : Z ⊆ zeros σ),
      HasOccurrence σ ρ ∧ Avoids (leftChild σ Z hZ) ρ := by
  rcases hcase with ⟨hk3, h0, h1, h2⟩ | ⟨i, j, hij, hi, hj⟩
  · exact propSufficientPatterns_case000 hρ hk3 h0 h1 h2
  · exact propSufficientPatterns_caseInvBottom hρ hk2 hz2 i j hij hi hj

/-- Parent-child phrasing of Proposition 2: there exist `σ : InversionSeq n` and
`τ : InversionSeq (n + 1)` with `leftParent τ = σ` such that `σ` contains `ρ` and `τ` avoids
`ρ`. -/
theorem propSufficientPatterns_leftParent {k : ℕ} {ρ : Fin k → ℕ}
    (hρ : IsPattern ρ) (hk2 : 2 ≤ k)
    (hz2 : 2 ≤ (Finset.univ.filter fun i : Fin k ↦ ρ i = 0).card)
    (hcase : (∃ hk3 : 3 ≤ k,
        ρ ⟨0, by omega⟩ = 0 ∧ ρ ⟨1, by omega⟩ = 0 ∧ ρ ⟨2, by omega⟩ = 0) ∨
      (∃ i j : Fin k, i < j ∧ 0 < ρ i ∧ ρ j = 0)) :
    ∃ (n : ℕ) (σ : InversionSeq n) (τ : InversionSeq (n + 1)),
      leftParent τ = σ ∧ HasOccurrence σ ρ ∧ Avoids τ ρ := by
  obtain ⟨n, σ, Z, hZ, hocc, havoid⟩ := propSufficientPatterns hρ hk2 hz2 hcase
  exact ⟨n, σ, leftChild σ Z hZ, leftParent_leftChild σ Z hZ, hocc, havoid⟩

end SufficientPatterns

/-! ### 3. The 10-vs-3 classification of length-3 patterns -/

section LengthThreeClassification

private theorem hasOccurrence_pat100_iff {n : ℕ} (σ : InversionSeq n) :
    HasOccurrence σ pat100 ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧
      (σ j).val = (σ k).val ∧ (σ j).val < (σ i).val := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q 0, q 1, q 2, q.strictMono (by decide), q.strictMono (by decide), ?_, ?_⟩
    · have h1 : ¬ (σ (q 1)).val < (σ (q 2)).val := by rw [hq 1 2]; decide
      have h2 : ¬ (σ (q 2)).val < (σ (q 1)).val := by rw [hq 2 1]; decide
      omega
    · exact (hq 1 0).mpr (by decide)
  · rintro ⟨i, j, k, hij, hjk, hjk_eq, hji⟩
    refine ⟨orderEmb3 hij hjk, fun u v ↦ ?_⟩
    have hval : ∀ t : Fin 3, (σ (orderEmb3 hij hjk t)).val =
        if t.val = 0 then (σ i).val else if t.val = 1 then (σ j).val else (σ k).val := by
      intro t; fin_cases t <;> rfl
    have hpat : ∀ t : Fin 3, pat100 t =
        if t.val = 0 then 1 else if t.val = 1 then 0 else 0 := by
      intro t; fin_cases t <;> rfl
    dsimp only
    rw [hval u, hval v, hpat u, hpat v]
    fin_cases u <;> fin_cases v <;> simp <;> omega

/-- `101` avoidance is preserved under `leftParent`. -/
theorem avoids_leftParent_pat101 {n : ℕ} {τ : InversionSeq (n + 1)}
    (havoid : Avoids τ pat101) : Avoids (leftParent τ) pat101 :=
  avoids_leftParent_of_necessary isPattern_pat101 (Or.inl (by decide)) havoid

/-- `110` avoidance is preserved under `leftParent`. -/
theorem avoids_leftParent_pat110 {n : ℕ} {τ : InversionSeq (n + 1)}
    (havoid : Avoids τ pat110) : Avoids (leftParent τ) pat110 :=
  avoids_leftParent_of_necessary isPattern_pat110 (Or.inl (by decide)) havoid

/-- Ten of the thirteen patterns of length `3` (`001`, `011`, `012`, `021`, `101`, `102`, `110`,
`120`, `201`, `210`) satisfy Proposition 1 and therefore preserve avoidance under `leftParent`. -/
theorem preserved_ten_length3_patterns :
    (∀ {n : ℕ} {τ : InversionSeq (n + 1)}, Avoids τ pat001 → Avoids (leftParent τ) pat001) ∧
    (∀ {n : ℕ} {τ : InversionSeq (n + 1)}, Avoids τ pat011 → Avoids (leftParent τ) pat011) ∧
    (∀ {n : ℕ} {τ : InversionSeq (n + 1)}, Avoids τ pat012 → Avoids (leftParent τ) pat012) ∧
    (∀ {n : ℕ} {τ : InversionSeq (n + 1)}, Avoids τ pat021 → Avoids (leftParent τ) pat021) ∧
    (∀ {n : ℕ} {τ : InversionSeq (n + 1)}, Avoids τ pat101 → Avoids (leftParent τ) pat101) ∧
    (∀ {n : ℕ} {τ : InversionSeq (n + 1)}, Avoids τ pat102 → Avoids (leftParent τ) pat102) ∧
    (∀ {n : ℕ} {τ : InversionSeq (n + 1)}, Avoids τ pat110 → Avoids (leftParent τ) pat110) ∧
    (∀ {n : ℕ} {τ : InversionSeq (n + 1)}, Avoids τ pat120 → Avoids (leftParent τ) pat120) ∧
    (∀ {n : ℕ} {τ : InversionSeq (n + 1)}, Avoids τ pat201 → Avoids (leftParent τ) pat201) ∧
    (∀ {n : ℕ} {τ : InversionSeq (n + 1)}, Avoids τ pat210 → Avoids (leftParent τ) pat210) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h; exact avoids_leftParent_of_necessary isPattern_pat001
      (Or.inr ⟨by omega, by decide⟩) h
  · intro _ _ h; exact avoids_leftParent_of_necessary isPattern_pat011 (Or.inl (by decide)) h
  · intro _ _ h; exact avoids_leftParent_of_necessary isPattern_pat012 (Or.inl (by decide)) h
  · intro _ _ h; exact avoids_leftParent_of_necessary isPattern_pat021 (Or.inl (by decide)) h
  · intro _ _ h; exact avoids_leftParent_pat101 h
  · intro _ _ h; exact avoids_leftParent_of_necessary isPattern_pat102 (Or.inl (by decide)) h
  · intro _ _ h; exact avoids_leftParent_pat110 h
  · intro _ _ h; exact avoids_leftParent_of_necessary isPattern_pat120 (Or.inl (by decide)) h
  · intro _ _ h; exact avoids_leftParent_pat201 h
  · intro _ _ h; exact avoids_leftParent_pat210 h

/-- `pat000` satisfies Proposition 2 and fails preservation, witnessed explicitly by `(0,0,0)`
and its child `(0,1,1,0)`. -/
theorem nonpreserved_pat000 :
    (∃ (n : ℕ) (σ : InversionSeq n) (Z : Finset (Fin n)) (hZ : Z ⊆ zeros σ),
      HasOccurrence σ pat000 ∧ Avoids (leftChild σ Z hZ) pat000) ∧
    let σ : InversionSeq 3 := ofTuple ![0, 0, 0] (by decide)
    let Z : Finset (Fin 3) := {0, 1}
    ∃ hZ : Z ⊆ zeros σ, HasOccurrence σ pat000 ∧ Avoids (leftChild σ Z hZ) pat000 := by
  refine ⟨propSufficientPatterns isPattern_pat000 (by omega) (by decide)
    (Or.inl ⟨by omega, by decide⟩), ?_⟩
  intro σ Z
  have hZ : Z ⊆ zeros σ := by decide
  refine ⟨hZ, by decide, ?_⟩
  have hchild : leftChild σ Z hZ = ofTuple ![0, 1, 1, 0] (by decide) := by
    ext i
    cases i using Fin.cases with
    | zero => rw [leftChild_zero]; rfl
    | succ j => fin_cases j <;> rw [leftChild_succ] <;> simp [σ, Z]
  rw [hchild]
  decide

/-- `pat010` satisfies Proposition 2 and fails preservation, witnessed by `(0,1,0)` and its child
`(0,0,2,1)` from Section 2. -/
theorem nonpreserved_pat010 :
    (∃ (n : ℕ) (σ : InversionSeq n) (Z : Finset (Fin n)) (hZ : Z ⊆ zeros σ),
      HasOccurrence σ pat010 ∧ Avoids (leftChild σ Z hZ) pat010) ∧
    let σ : InversionSeq 3 := ofTuple ![0, 1, 0] (by decide)
    let Z : Finset (Fin 3) := {2}
    ∃ hZ : Z ⊆ zeros σ, HasOccurrence σ pat010 ∧ Avoids (leftChild σ Z hZ) pat010 := by
  refine ⟨propSufficientPatterns isPattern_pat010 (by omega) (by decide)
    (Or.inr ⟨1, 2, by decide⟩), ?_⟩
  intro σ Z
  have hZ : Z ⊆ zeros σ := by decide
  refine ⟨hZ, example_leftParent_0021.2.2, ?_⟩
  have hchild : leftChild σ Z hZ = ofTuple ![0, 0, 2, 1] (by decide) := by
    ext i
    cases i using Fin.cases with
    | zero => rw [leftChild_zero]; rfl
    | succ j => fin_cases j <;> rw [leftChild_succ] <;> simp [σ, Z]
  rw [hchild]
  exact example_leftParent_0021.2.1

/-- `pat100` satisfies Proposition 2 and fails preservation, witnessed explicitly by `(0,1,0,0)`
and its child `(0,0,2,0,1)`. -/
theorem nonpreserved_pat100 :
    (∃ (n : ℕ) (σ : InversionSeq n) (Z : Finset (Fin n)) (hZ : Z ⊆ zeros σ),
      HasOccurrence σ pat100 ∧ Avoids (leftChild σ Z hZ) pat100) ∧
    let σ : InversionSeq 4 := ofTuple ![0, 1, 0, 0] (by decide)
    let Z : Finset (Fin 4) := {3}
    ∃ hZ : Z ⊆ zeros σ, HasOccurrence σ pat100 ∧ Avoids (leftChild σ Z hZ) pat100 := by
  refine ⟨propSufficientPatterns isPattern_pat100 (by omega) (by decide)
    (Or.inr ⟨0, 1, by decide⟩), ?_⟩
  intro σ Z
  have hZ : Z ⊆ zeros σ := by decide
  refine ⟨hZ, ?_, ?_⟩
  · rw [hasOccurrence_pat100_iff]
    exact ⟨1, 2, 3, by decide, by decide, by decide, by decide⟩
  · have hchild : leftChild σ Z hZ = ofTuple ![0, 0, 2, 0, 1] (by decide) := by
      ext i
      cases i using Fin.cases with
      | zero => rw [leftChild_zero]; rfl
      | succ j => fin_cases j <;> rw [leftChild_succ] <;> simp [σ, Z]
    rw [hchild, avoids_iff, hasOccurrence_pat100_iff]
    rintro ⟨i, j, k, hij, hjk, hjk_eq, hji⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- The three non-preserved patterns of length `3` (`000`, `010`, `100`) all fail preservation
under `leftParent`. -/
theorem nonpreserved_three_length3_patterns :
    (∃ (n : ℕ) (σ : InversionSeq n) (τ : InversionSeq (n + 1)),
      leftParent τ = σ ∧ HasOccurrence σ pat000 ∧ Avoids τ pat000) ∧
    (∃ (n : ℕ) (σ : InversionSeq n) (τ : InversionSeq (n + 1)),
      leftParent τ = σ ∧ HasOccurrence σ pat010 ∧ Avoids τ pat010) ∧
    (∃ (n : ℕ) (σ : InversionSeq n) (τ : InversionSeq (n + 1)),
      leftParent τ = σ ∧ HasOccurrence σ pat100 ∧ Avoids τ pat100) :=
  ⟨propSufficientPatterns_leftParent isPattern_pat000 (by omega) (by decide)
      (Or.inl ⟨by omega, by decide⟩),
   propSufficientPatterns_leftParent isPattern_pat010 (by omega) (by decide)
      (Or.inr ⟨1, 2, by decide⟩),
   propSufficientPatterns_leftParent isPattern_pat100 (by omega) (by decide)
      (Or.inr ⟨0, 1, by decide⟩)⟩

end LengthThreeClassification

/-! ### 4. The succession rule `Ω_pCat` for `I(101)` and `I(110)` -/

section OmegaPCat

/-- The Catalan-type succession rule `Ω_pCat` from Section 2:
`(0)` at the root, and `(k) ⇝ (k + 1)` together with `(i)^i` for `i ∈ [1, k]`. -/
def omegaPCat : SuccessionRule ℕ where
  axiomLabel := 0
  children k := (k + 1) ::ₘ (Finset.Icc 1 k).val.bind fun i ↦ Multiset.replicate i i

/-- Definitional unfolding of `omegaPCat`. -/
theorem omegaPCat_def :
    omegaPCat =
      { axiomLabel := 0
        children := fun k ↦
          (k + 1) ::ₘ (Finset.Icc 1 k).val.bind fun i ↦ Multiset.replicate i i } := by
  rfl

/-- Root label of `omegaPCat`. -/
@[simp]
theorem omegaPCat_axiomLabel : omegaPCat.axiomLabel = 0 := by rfl

/-- Production multiset of `omegaPCat` at label `k`. -/
@[simp]
theorem omegaPCat_children (k : ℕ) :
    omegaPCat.children k =
      (k + 1) ::ₘ (Finset.Icc 1 k).val.bind fun i ↦ Multiset.replicate i i := by
  rfl

/-- Production multiset of `omegaPCat` at label `0`. -/
theorem omegaPCat_children_zero : omegaPCat.children 0 = {1} := by
  rw [omegaPCat_children]; decide

/-- Multiplicity of label `ℓ` in `omegaPCat.children k`. -/
theorem count_omegaPCat_children (k ℓ : ℕ) :
    (omegaPCat.children k).count ℓ =
      if ℓ = k + 1 then 1 else if 1 ≤ ℓ ∧ ℓ ≤ k then ℓ else 0 := by
  rw [omegaPCat_children, Multiset.count_cons, Multiset.count_bind]
  have hsum : ((Finset.Icc 1 k).val.map
      fun i ↦ (Multiset.replicate i i).count ℓ).sum =
      ∑ i ∈ Finset.Icc 1 k, if ℓ = i then i else 0 := by
    rw [Finset.sum_eq_multiset_sum]
    congr 1
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp only [Multiset.count_replicate, eq_comm]
  rw [hsum, Finset.sum_ite_eq]
  split_ifs with h1 h2 h3 <;> simp_all [Finset.mem_Icc]

private theorem hasOccurrence_pat101_iff {n : ℕ} (σ : InversionSeq n) :
    HasOccurrence σ pat101 ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧
      (σ j).val < (σ i).val ∧ (σ i).val = (σ k).val := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q 0, q 1, q 2, q.strictMono (by decide), q.strictMono (by decide), ?_, ?_⟩
    · exact (hq 1 0).mpr (by decide)
    · have h1 : ¬ (σ (q 0)).val < (σ (q 2)).val := by rw [hq 0 2]; decide
      have h2 : ¬ (σ (q 2)).val < (σ (q 0)).val := by rw [hq 2 0]; decide
      omega
  · rintro ⟨i, j, k, hij, hjk, hji, hik⟩
    refine ⟨orderEmb3 hij hjk, fun u v ↦ ?_⟩
    have hval : ∀ t : Fin 3, (σ (orderEmb3 hij hjk t)).val =
        if t.val = 0 then (σ i).val else if t.val = 1 then (σ j).val else (σ k).val := by
      intro t; fin_cases t <;> rfl
    have hpat : ∀ t : Fin 3, pat101 t =
        if t.val = 0 then 1 else if t.val = 1 then 0 else 1 := by
      intro t; fin_cases t <;> rfl
    dsimp only
    rw [hval u, hval v, hpat u, hpat v]
    fin_cases u <;> fin_cases v <;> simp <;> omega

/-- When `σ` avoids `101`, `leftChild σ Z hZ` avoids `101` iff `Z` contains every element of
`zeros σ` lying strictly between two elements of `Z`. -/
theorem avoids_leftChild_pat101_iff {n : ℕ} {σ : InversionSeq n} (hσ : Avoids σ pat101)
    {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ) :
    Avoids (leftChild σ Z hZ) pat101 ↔
      ∀ i j k : Fin n, i < j → j < k → i ∈ Z → j ∈ zeros σ → k ∈ Z → j ∈ Z := by
  rw [avoids_iff, hasOccurrence_pat101_iff]
  constructor
  · intro hav i j k hij hjk hiZ hj0 hkZ
    by_contra hjZ
    apply hav
    refine ⟨i.succ, j.succ, k.succ, Fin.succ_lt_succ_iff.mpr hij,
      Fin.succ_lt_succ_iff.mpr hjk, ?_, ?_⟩
    · simp [leftChild_succ, mem_zeros.mp (hZ hiZ), hiZ, mem_zeros.mp hj0, hjZ]
    · simp [leftChild_succ, mem_zeros.mp (hZ hiZ), hiZ, mem_zeros.mp (hZ hkZ), hkZ]
  · rintro hconv ⟨a, b, c, hab, hbc, hba, hac⟩
    cases a using Fin.cases with
    | zero => rw [leftChild_zero] at hba; omega
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ j =>
        cases c using Fin.cases with
        | zero => exact absurd hbc (Fin.not_lt_zero _)
        | succ k =>
          have hij := Fin.succ_lt_succ_iff.mp hab
          have hjk := Fin.succ_lt_succ_iff.mp hbc
          by_cases hi1 : (leftChild σ Z hZ i.succ).val = 1
          · obtain ⟨_, hiZ⟩ := (leftChild_succ_eq_one_iff hZ i).mp hi1
            obtain ⟨_, hkZ⟩ := (leftChild_succ_eq_one_iff hZ k).mp (hac.symm.trans hi1)
            obtain ⟨hj0, hjZ⟩ := (leftChild_succ_eq_zero_iff hZ j).mp (by omega)
            exact hjZ (hconv i j k hij hjk hiZ (mem_zeros.mpr hj0) hkZ)
          · have ha_ge2 : 2 ≤ (leftChild σ Z hZ i.succ).val := by omega
            have hipos := (leftChild_succ_ge_two_iff hZ i).mp ha_ge2
            have hkpos := (leftChild_succ_ge_two_iff hZ k).mp (by omega)
            rw [leftChild_succ_of_pos hZ hipos, leftChild_succ_of_pos hZ hkpos] at hac
            have hji : (σ j).val < (σ i).val := by
              by_cases hjpos : 0 < (σ j).val
              · rw [leftChild_succ_of_pos hZ hjpos, leftChild_succ_of_pos hZ hipos] at hba
                omega
              · omega
            exact hσ ((hasOccurrence_pat101_iff σ).mpr ⟨i, j, k, hij, hjk, hji, by omega⟩)

/-- When `σ` avoids `110`, `leftChild σ Z hZ` avoids `110` iff `Z` has no two elements strictly
before an element of `zeros σ \ Z`. -/
theorem avoids_leftChild_pat110_iff {n : ℕ} {σ : InversionSeq n} (hσ : Avoids σ pat110)
    {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ) :
    Avoids (leftChild σ Z hZ) pat110 ↔
      ∀ i j k : Fin n, i < j → j < k → i ∈ Z → j ∈ Z → k ∈ zeros σ → k ∈ Z := by
  rw [avoids_iff, hasOccurrence_pat110_iff]
  constructor
  · intro hav i j k hij hjk hiZ hjZ hk0
    by_contra hkZ
    apply hav
    refine ⟨i.succ, j.succ, k.succ, Fin.succ_lt_succ_iff.mpr hij,
      Fin.succ_lt_succ_iff.mpr hjk, ?_, ?_⟩
    · simp [leftChild_succ, mem_zeros.mp (hZ hiZ), hiZ, mem_zeros.mp (hZ hjZ), hjZ]
    · simp [leftChild_succ, mem_zeros.mp (hZ hiZ), hiZ, mem_zeros.mp hk0, hkZ]
  · rintro hno ⟨a, b, c, hab, hbc, hab_eq, hca⟩
    cases a using Fin.cases with
    | zero => rw [leftChild_zero] at hca; omega
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ j =>
        cases c using Fin.cases with
        | zero => exact absurd hbc (Fin.not_lt_zero _)
        | succ k =>
          have hij := Fin.succ_lt_succ_iff.mp hab
          have hjk := Fin.succ_lt_succ_iff.mp hbc
          by_cases hi1 : (leftChild σ Z hZ i.succ).val = 1
          · obtain ⟨_, hiZ⟩ := (leftChild_succ_eq_one_iff hZ i).mp hi1
            obtain ⟨_, hjZ⟩ := (leftChild_succ_eq_one_iff hZ j).mp (hab_eq.symm.trans hi1)
            obtain ⟨hk0, hkZ⟩ := (leftChild_succ_eq_zero_iff hZ k).mp (by omega)
            exact hkZ (hno i j k hij hjk hiZ hjZ (mem_zeros.mpr hk0))
          · have ha_ge2 : 2 ≤ (leftChild σ Z hZ i.succ).val := by omega
            have hipos := (leftChild_succ_ge_two_iff hZ i).mp ha_ge2
            have hjpos := (leftChild_succ_ge_two_iff hZ j).mp (by omega)
            rw [leftChild_succ_of_pos hZ hipos, leftChild_succ_of_pos hZ hjpos] at hab_eq
            have hki : (σ k).val < (σ i).val := by
              by_cases hkpos : 0 < (σ k).val
              · rw [leftChild_succ_of_pos hZ hkpos, leftChild_succ_of_pos hZ hipos] at hca
                omega
              · omega
            exact hσ ((hasOccurrence_pat110_iff σ).mpr ⟨i, j, k, hij, hjk, by omega, hki⟩)

private def IsIntervalFin {k : ℕ} (A : Finset (Fin k)) : Prop :=
  ∀ a b c : Fin k, a < b → b < c → a ∈ A → c ∈ A → b ∈ A

private def No110Fin {k : ℕ} (A : Finset (Fin k)) : Prop :=
  ∀ a b c : Fin k, a < b → b < c → a ∈ A → b ∈ A → c ∈ A

private theorem card_filter_Ico_fin {k a b : ℕ} (_hab : a ≤ b) (hbk : b ≤ k) :
    (Finset.univ.filter fun t : Fin k ↦ a ≤ t.val ∧ t.val < b).card = b - a := by
  have himg : (Finset.univ.filter fun t : Fin k ↦ a ≤ t.val ∧ t.val < b).image Fin.val =
      Finset.Ico a b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨_, h, hx⟩ ↦ hx ▸ h, fun ⟨h1, h2⟩ ↦ ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private theorem card_filter_ge_fin {k a : ℕ} (hak : a ≤ k) :
    (Finset.univ.filter fun t : Fin k ↦ a ≤ t.val).card = k - a := by
  have h : (Finset.univ.filter fun t : Fin k ↦ a ≤ t.val) =
      Finset.univ.filter fun t : Fin k ↦ a ≤ t.val ∧ t.val < k := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h, t.isLt⟩, fun h ↦ h.1⟩
  rw [h, card_filter_Ico_fin hak le_rfl]

private theorem min_val_le_of_card_eq {k m : ℕ} {A : Finset (Fin k)} (hA : A.card = m)
    (hne : A.Nonempty) : (A.min' hne).val ≤ k - m := by
  have hsub : A.image Fin.val ⊆ Finset.Ico (A.min' hne).val k := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Ico.mpr ⟨Finset.min'_le A a ha, a.isLt⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, hA, Nat.card_Ico] at hle
  omega

private theorem card_intervalFin {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    Nat.card { A : Finset (Fin k) // A.card = m ∧ IsIntervalFin A } = k - m + 1 := by
  classical
  have hcard_eq : Nat.card { A : Finset (Fin k) // A.card = m ∧ IsIntervalFin A } =
      Nat.card (Fin (k - m + 1)) := by
    refine Nat.card_congr
      { toFun := fun A ↦
          ⟨(A.1.min' (Finset.card_pos.mp (by omega))).val,
            Nat.lt_succ_of_le (min_val_le_of_card_eq A.2.1 _)⟩
        invFun := fun r ↦
          ⟨Finset.univ.filter fun t : Fin k ↦ r.val ≤ t.val ∧ t.val < r.val + m,
            ⟨by rw [card_filter_Ico_fin (by omega) (by omega)]; omega,
             fun a b c hab hbc ha hc ↦ by
               simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hc ⊢
               have : a.val < b.val := hab; have : b.val < c.val := hbc; omega⟩⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨A, hA_card, hA_int⟩
      apply Subtype.ext
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      let a0 := A.min' hne
      have ha0_mem : a0 ∈ A := Finset.min'_mem A hne
      have hbound : ∀ t ∈ A, t.val < a0.val + m := fun t ht ↦ by
        by_contra hge
        have hsub : Finset.Ico a0.val (t.val + 1) ⊆ A.image Fin.val := by
          intro x hx; rw [Finset.mem_Ico] at hx
          refine Finset.mem_image.mpr ⟨⟨x, by omega⟩, ?_, rfl⟩
          rcases eq_or_lt_of_le hx.1 with hx0 | hgt
          · have h_eq : (⟨x, by omega⟩ : Fin k) = a0 := Fin.ext hx0.symm
            rw [h_eq]; exact ha0_mem
          · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hx.2) with hxt | hlt
            · have h_eq : (⟨x, by omega⟩ : Fin k) = t := Fin.ext hxt
              rw [h_eq]; exact ht
            · exact hA_int a0 ⟨x, by omega⟩ t hgt hlt ha0_mem ht
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, hA_card, Nat.card_Ico] at hle
        omega
      have hsub : A ⊆ Finset.univ.filter fun t : Fin k ↦ a0.val ≤ t.val ∧ t.val < a0.val + m :=
        fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le A t ht, hbound t ht⟩
      have hle_min := min_val_le_of_card_eq hA_card hne
      have hcard_rhs : (Finset.univ.filter fun t : Fin k ↦
          a0.val ≤ t.val ∧ t.val < a0.val + m).card = m := by
        rw [card_filter_Ico_fin (by omega) (by omega)]; omega
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_rhs, hA_card])).symm
    · intro r
      ext; dsimp only
      change _ = (⟨r.val, by omega⟩ : Fin k).val
      refine congrArg Fin.val ((Finset.min'_eq_iff _ _ _).mpr ⟨?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by dsimp only; omega⟩
      · intro t ht; exact Fin.mk_le_mk.mpr (Finset.mem_filter.mp ht).2.1
  rw [hcard_eq, Nat.card_fin]

private theorem card_no110Fin {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    Nat.card { A : Finset (Fin k) // A.card = m ∧ No110Fin A } = k - m + 1 := by
  classical
  have hcard_eq : Nat.card { A : Finset (Fin k) // A.card = m ∧ No110Fin A } =
      Nat.card (Fin (k - m + 1)) := by
    refine Nat.card_congr
      { toFun := fun A ↦
          ⟨(A.1.min' (Finset.card_pos.mp (by omega))).val,
            Nat.lt_succ_of_le (min_val_le_of_card_eq A.2.1 _)⟩
        invFun := fun r ↦
          ⟨if r.val = k - m then
              Finset.univ.filter fun t : Fin k ↦ k - m ≤ t.val
            else
              insert ⟨r.val, by omega⟩
                (Finset.univ.filter fun t : Fin k ↦ k - m + 1 ≤ t.val), ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · split_ifs with hr
      · refine ⟨by rw [card_filter_ge_fin (by omega)]; omega, fun a b c hab hbc ha hb ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        have : b.val < c.val := hbc; omega
      · refine ⟨?_, fun a b c hab hbc ha hb ↦ ?_⟩
        · have hnot : (⟨r.val, by omega⟩ : Fin k) ∉
              Finset.univ.filter fun t : Fin k ↦ k - m + 1 ≤ t.val := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [Finset.card_insert_of_notMem hnot, card_filter_ge_fin (by omega)]; omega
        · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
          have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
          have ha_ge : r.val ≤ a.val := by
            rcases ha with rfl | ha
            · exact le_rfl
            · omega
          rcases hb with rfl | hb
          · dsimp only at hab'; omega
          · exact Or.inr (by omega)
    · rintro ⟨A, hA_card, hA_no⟩
      apply Subtype.ext
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      let a0 := A.min' hne
      have ha0_mem : a0 ∈ A := Finset.min'_mem A hne
      have hle_min := min_val_le_of_card_eq hA_card hne
      dsimp only
      split_ifs with ha0_eq
      · have hsub : A ⊆ Finset.univ.filter fun t : Fin k ↦ k - m ≤ t.val := fun t ht ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0_eq ▸ Finset.min'_le A t ht⟩
        have hcard_rhs : (Finset.univ.filter fun t : Fin k ↦ k - m ≤ t.val).card = m := by
          rw [card_filter_ge_fin (by omega)]; omega
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_rhs, hA_card])).symm
      · have ha0_lt : a0.val < k - m := Nat.lt_of_le_of_ne hle_min ha0_eq
        have htop_sub : (Finset.univ.filter fun t : Fin k ↦ k - m + 1 ≤ t.val) ⊆ A := by
          intro c hc; rw [Finset.mem_filter] at hc
          by_contra hcA
          have hsub_erase : (A.erase a0).image Fin.val ⊆ Finset.Ico (c.val + 1) k := by
            intro x hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
            have hba0 : a0 < b := lt_of_le_of_ne (Finset.min'_le A b (Finset.mem_of_mem_erase hb))
              (Ne.symm (Finset.ne_of_mem_erase hb))
            have hbc : b ≠ c := fun heq ↦ hcA (heq ▸ Finset.mem_of_mem_erase hb)
            have hnot : ¬ b < c :=
              fun hlt ↦ hcA (hA_no a0 b c hba0 hlt ha0_mem (Finset.mem_of_mem_erase hb))
            exact Finset.mem_Ico.mpr
              ⟨lt_of_le_of_ne (Nat.le_of_not_lt hnot) (Fin.val_ne_of_ne hbc.symm), b.isLt⟩
          have hle := Finset.card_le_card hsub_erase
          rw [Finset.card_image_of_injective _ Fin.val_injective,
            Finset.card_erase_of_mem ha0_mem, hA_card, Nat.card_Ico] at hle
          have hck := c.isLt; have hcm := hc.2; omega
        have hsub : insert ⟨a0.val, by omega⟩
            (Finset.univ.filter fun t : Fin k ↦ k - m + 1 ≤ t.val) ⊆ A := fun t ht ↦ by
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact ha0_mem
          · exact htop_sub ht
        have hnot : (⟨a0.val, by omega⟩ : Fin k) ∉
            Finset.univ.filter fun t : Fin k ↦ k - m + 1 ≤ t.val := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hcard_lhs : (insert (⟨a0.val, by omega⟩ : Fin k)
            (Finset.univ.filter fun t : Fin k ↦ k - m + 1 ≤ t.val)).card = m := by
          rw [Finset.card_insert_of_notMem hnot, card_filter_ge_fin (by omega)]; omega
        exact Finset.eq_of_subset_of_card_le hsub (le_of_eq (hA_card.trans hcard_lhs.symm))
    · intro r
      ext; dsimp only
      change _ = (⟨r.val, by omega⟩ : Fin k).val
      refine congrArg Fin.val ((Finset.min'_eq_iff _ _ _).mpr ⟨?_, ?_⟩)
      · split_ifs
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · exact Finset.mem_insert_self _ _
      · intro t ht
        split_ifs at ht
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Fin.mk_le_mk.mpr (by omega)
        · rcases Finset.mem_insert.mp ht with rfl | ht
          · exact le_rfl
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact Fin.mk_le_mk.mpr (by omega)
  rw [hcard_eq, Nat.card_fin]

private theorem card_fiber_of_subset_equiv {n : ℕ}
    (P : ∀ {m : ℕ}, InversionSeq m → Prop)
    (hpar : ∀ {m : ℕ} (τ : InversionSeq (m + 1)), P τ → P (leftParent τ))
    (σ : { s : InversionSeq n // P s }) (ℓ : ℕ)
    (Q : Finset (Fin (zeros σ.1).card) → Prop)
    (hPQ : ∀ (Z : Finset (Fin n)) (hZ : Z ⊆ zeros σ.1),
      P (leftChild σ.1 Z hZ) ↔
        Q (Finset.univ.filter fun i : Fin (zeros σ.1).card ↦
          ((zeros σ.1).orderIsoOfFin rfl i).1 ∈ Z))
    (hQ_empty : Q ∅)
    (hQ_card : ∀ m : ℕ, 1 ≤ m → m ≤ (zeros σ.1).card →
      Nat.card { A : Finset (Fin (zeros σ.1).card) // A.card = m ∧ Q A } =
        (zeros σ.1).card - m + 1) :
    Nat.card { y : { τ : InversionSeq (n + 1) // P τ } //
        (⟨leftParent y.1, hpar y.1 y.2⟩ : { s : InversionSeq n // P s }) = σ ∧
        (zeros y.1).card = ℓ } =
      (omegaPCat.children (zeros σ.1).card).count ℓ := by
  let S := zeros σ.1
  let k := S.card
  have hk_eq : k = (zeros σ.1).card := rfl
  let e : Fin k ≃o S := S.orderIsoOfFin rfl
  let emb : Fin k ↪ Fin n := ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  let toFin : { Z : Finset (Fin n) // Z ⊆ S } ≃ Finset (Fin k) :=
    { toFun := fun Z ↦ Finset.univ.filter fun i : Fin k ↦ (e i).1 ∈ Z.1
      invFun := fun A ↦ ⟨A.map emb, fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact (e i).2⟩
      left_inv := fun Z ↦ Subtype.ext (Finset.ext fun x ↦ by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
        constructor
        · rintro ⟨i, hi, hix⟩; exact hix ▸ hi
        · intro hx
          refine ⟨e.symm ⟨x, Z.2 hx⟩, ?_, ?_⟩
          · rw [e.apply_symm_apply]; exact hx
          · change (e (e.symm ⟨x, Z.2 hx⟩)).1 = x; rw [e.apply_symm_apply])
      right_inv := fun A ↦ Finset.ext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun ⟨j, hj, hje⟩ ↦ (e.injective (Subtype.ext hje)) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩ }
  have hcard_toFin :
      ∀ Z : { Z : Finset (Fin n) // Z ⊆ S }, (toFin Z).card = Z.1.card := fun Z ↦ by
    have heq : (toFin Z).map emb = Z.1 := congrArg Subtype.val (toFin.left_inv Z)
    rw [← heq, Finset.card_map]
  let e1 : { y : { τ : InversionSeq (n + 1) // P τ } //
      (⟨leftParent y.1, hpar y.1 y.2⟩ : { s : InversionSeq n // P s }) = σ ∧
      (zeros y.1).card = ℓ } ≃
      { Z : { Z : Finset (Fin n) // Z ⊆ S } //
        P (leftChild σ.1 Z.1 Z.2) ∧ k - Z.1.card + 1 = ℓ } :=
    { toFun := fun y ↦
        let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (y.1.1 i.succ).val = 1
        let hτ : leftParent y.1.1 = σ.1 := congrArg Subtype.val y.2.1
        have h := leftChild_filter_eq hτ
        ⟨⟨Z, h.1⟩, by rw [h.2]; exact y.1.2,
          by rw [← y.2.2, ← h.2, card_zeros_leftChild]⟩
      invFun := fun Z ↦ ⟨⟨leftChild σ.1 Z.1.1 Z.1.2, Z.2.1⟩,
        Subtype.ext (leftParent_leftChild σ.1 Z.1.1 Z.1.2),
        by rw [card_zeros_leftChild]; exact Z.2.2⟩
      left_inv := fun y ↦ Subtype.ext (Subtype.ext
        (leftChild_filter_eq (congrArg Subtype.val y.2.1)).2)
      right_inv := fun Z ↦ by
        apply Subtype.ext; apply Subtype.ext
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (leftChild_succ_eq_one_iff Z.1.2 i).trans
          ⟨fun h ↦ h.2, fun h ↦ ⟨mem_zeros.mp (Z.1.2 h), h⟩⟩ }
  let e2 : { Z : { Z : Finset (Fin n) // Z ⊆ S } //
        P (leftChild σ.1 Z.1 Z.2) ∧ k - Z.1.card + 1 = ℓ } ≃
      { A : Finset (Fin k) // k - A.card + 1 = ℓ ∧ Q A } :=
    { toFun := fun Z ↦ ⟨toFin Z.1, by rw [hcard_toFin Z.1]; exact Z.2.2,
        (hPQ Z.1.1 Z.1.2).mp Z.2.1⟩
      invFun := fun A ↦ ⟨toFin.symm A.1,
        (hPQ _ _).mpr (by
          rw [show Finset.univ.filter (fun i : Fin k ↦ (e i).1 ∈ (toFin.symm A.1).1) =
            A.1 from toFin.apply_symm_apply A.1]
          exact A.2.2),
        by have hcardA : (toFin.symm A.1).1.card = A.1.card := by
             rw [← hcard_toFin (toFin.symm A.1), toFin.apply_symm_apply]
           rw [hcardA]; exact A.2.1⟩
      left_inv := fun Z ↦ Subtype.ext (toFin.left_inv Z.1)
      right_inv := fun A ↦ Subtype.ext (toFin.right_inv A.1) }
  have hStep1 :
      Nat.card { y : { τ : InversionSeq (n + 1) // P τ } //
          (⟨leftParent y.1, hpar y.1 y.2⟩ : { s : InversionSeq n // P s }) = σ ∧
          (zeros y.1).card = ℓ } =
        Nat.card { A : Finset (Fin k) // k - A.card + 1 = ℓ ∧ Q A } :=
    Nat.card_congr (e1.trans e2)
  rw [hStep1, count_omegaPCat_children]
  by_cases hℓ_rng : 1 ≤ ℓ ∧ ℓ ≤ k + 1
  · by_cases hℓ_top : ℓ = k + 1
    · subst hℓ_top
      have huniq : Unique { A : Finset (Fin k) // k - A.card + 1 = k + 1 ∧ Q A } :=
        { default := ⟨∅, by simp, hQ_empty⟩
          uniq := fun A ↦ Subtype.ext (Finset.card_eq_zero.mp (by
            have hle : A.1.card ≤ k := le_trans (Finset.card_le_univ _) (by simp)
            have := A.2.1; omega)) }
      rw [Nat.card_unique, ← hk_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · let m := k + 1 - ℓ
      have hm1 : 1 ≤ m := by omega
      have hmk : m ≤ k := by omega
      have hiff : ∀ A : Finset (Fin k), (k - A.card + 1 = ℓ) ↔ A.card = m := fun A ↦ by
        have hle : A.card ≤ k := le_trans (Finset.card_le_univ _) (by simp)
        omega
      have heq_sub : Nat.card { A : Finset (Fin k) // k - A.card + 1 = ℓ ∧ Q A } =
          Nat.card { A : Finset (Fin k) // A.card = m ∧ Q A } :=
        Nat.card_congr
          { toFun := fun A ↦ ⟨A.1, (hiff A.1).mp A.2.1, A.2.2⟩
            invFun := fun A ↦ ⟨A.1, (hiff A.1).mpr A.2.1, A.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq_sub, hQ_card m hm1 hmk, ← hk_eq]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ_top),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hℓ_rng.1, by omega⟩ h)]
      omega
  · have hle : ∀ A : Finset (Fin k), A.card ≤ k :=
      fun A ↦ le_trans (Finset.card_le_univ _) (by simp)
    have : IsEmpty { A : Finset (Fin k) // k - A.card + 1 = ℓ ∧ Q A } :=
      ⟨fun A ↦ by have := hle A.1; have := A.2.1; omega⟩
    rw [Nat.card_of_isEmpty, ← hk_eq]
    split_ifs <;> omega

/-- **Theorem (Corteel–Martinez–Savage–Weselcouch)**: The generating tree of `101`-avoiding
inversion sequences growing on the left is described by `omegaPCat` via `σ ↦ (zeros σ).card`. -/
theorem isGeneratingTree_omegaPCat_101 :
    IsGeneratingTree omegaPCat
      (fun n ↦ { σ : InversionSeq n // Avoids σ pat101 })
      ⟨emptySeq, avoids_emptySeq (by decide)⟩
      (fun τ ↦ ⟨leftParent τ.1, avoids_leftParent_pat101 τ.2⟩)
      (fun σ ↦ (zeros σ.1).card) := by
  rw [isGeneratingTree_iff]
  refine ⟨fun x ↦ Subtype.ext (eq_emptySeq x.1), by simp, fun {n} σ ℓ ↦ ?_⟩
  refine card_fiber_of_subset_equiv (fun τ ↦ Avoids τ pat101)
    (fun _ h ↦ avoids_leftParent_pat101 h) σ ℓ IsIntervalFin
    (fun Z hZ ↦ ?_) (fun _ _ _ _ _ ha ↦ by simp at ha)
    (fun m hm1 hmk ↦ card_intervalFin hm1 hmk)
  rw [avoids_leftChild_pat101_iff σ.2 hZ]
  constructor
  · intro h a b c hab hbc ha hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hc ⊢
    exact h _ _ _ (((zeros σ.1).orderIsoOfFin rfl).strictMono hab)
      (((zeros σ.1).orderIsoOfFin rfl).strictMono hbc) ha
      (((zeros σ.1).orderIsoOfFin rfl) b).2 hc
  · intro h i j k hij hjk hiZ hj0 hkZ
    let e := (zeros σ.1).orderIsoOfFin rfl
    have ha : e.symm ⟨i, hZ hiZ⟩ ∈ Finset.univ.filter fun t ↦ (e t).1 ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e.apply_symm_apply]; exact hiZ⟩
    have hc : e.symm ⟨k, hZ hkZ⟩ ∈ Finset.univ.filter fun t ↦ (e t).1 ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e.apply_symm_apply]; exact hkZ⟩
    have hb := h (e.symm ⟨i, hZ hiZ⟩) (e.symm ⟨j, hj0⟩) (e.symm ⟨k, hZ hkZ⟩)
      (e.symm.strictMono (Subtype.mk_lt_mk.mpr hij))
      (e.symm.strictMono (Subtype.mk_lt_mk.mpr hjk)) ha hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [e.apply_symm_apply] at hb
    exact hb

/-- **Theorem (Corteel–Martinez–Savage–Weselcouch)**: The generating tree of `110`-avoiding
inversion sequences growing on the left is described by `omegaPCat` via `σ ↦ (zeros σ).card`. -/
theorem isGeneratingTree_omegaPCat_110 :
    IsGeneratingTree omegaPCat
      (fun n ↦ { σ : InversionSeq n // Avoids σ pat110 })
      ⟨emptySeq, avoids_emptySeq (by decide)⟩
      (fun τ ↦ ⟨leftParent τ.1, avoids_leftParent_pat110 τ.2⟩)
      (fun σ ↦ (zeros σ.1).card) := by
  rw [isGeneratingTree_iff]
  refine ⟨fun x ↦ Subtype.ext (eq_emptySeq x.1), by simp, fun {n} σ ℓ ↦ ?_⟩
  refine card_fiber_of_subset_equiv (fun τ ↦ Avoids τ pat110)
    (fun _ h ↦ avoids_leftParent_pat110 h) σ ℓ No110Fin
    (fun Z hZ ↦ ?_) (fun _ _ _ _ _ ha ↦ by simp at ha)
    (fun m hm1 hmk ↦ card_no110Fin hm1 hmk)
  rw [avoids_leftChild_pat110_iff σ.2 hZ]
  constructor
  · intro h a b c hab hbc ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    exact h _ _ _ (((zeros σ.1).orderIsoOfFin rfl).strictMono hab)
      (((zeros σ.1).orderIsoOfFin rfl).strictMono hbc) ha hb
      (((zeros σ.1).orderIsoOfFin rfl) c).2
  · intro h i j k hij hjk hiZ hjZ hk0
    let e := (zeros σ.1).orderIsoOfFin rfl
    have ha : e.symm ⟨i, hZ hiZ⟩ ∈ Finset.univ.filter fun t ↦ (e t).1 ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e.apply_symm_apply]; exact hiZ⟩
    have hb : e.symm ⟨j, hZ hjZ⟩ ∈ Finset.univ.filter fun t ↦ (e t).1 ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e.apply_symm_apply]; exact hjZ⟩
    have hc := h (e.symm ⟨i, hZ hiZ⟩) (e.symm ⟨j, hZ hjZ⟩) (e.symm ⟨k, hk0⟩)
      (e.symm.strictMono (Subtype.mk_lt_mk.mpr hij))
      (e.symm.strictMono (Subtype.mk_lt_mk.mpr hjk)) ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [e.apply_symm_apply] at hc
    exact hc

end OmegaPCat

end Papers.arxiv_2411_05726
