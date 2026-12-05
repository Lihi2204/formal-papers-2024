module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Robertson, "A Multidimensional Rado
   Theorem", arXiv:2406.17657, https://arxiv.org/abs/2406.17657v1, DOI:
   https://doi.org/10.1016/j.aam.2026.103050. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.Deuber
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multidimensional Rado Systems: Columns Condition, Linear Vector Systems, and Degeneracy

This module defines the predicates and APIs for Aaron Robertson's *A Multidimensional Rado Theorem*
(`arXiv:2406.17657`) inside `namespace Papers.arxiv_2406_17657`, bridging the literal definitions
in the paper to the general `PaperLib.Combinatorics.Ramsey` infrastructure:

1. **Renumbered columns condition (`ColumnsCondRenumbered`)**: literal contiguous-block formulation
   of Rado's columns condition after column renumbering, together with an exact equivalence to
   `(A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition` and Rado's theorem over `ℕ+`
   (`rado_theorem`).
2. **Hadamard product and degeneracy (`hadamardProd`, `IsDegeneratePointSet`)**: pointwise product
   on `(ℕ+)^d`, degenerate vs. non-degenerate finite point sets in `(ℕ+)^d`, ray characterization,
   unconditional degeneracy in dimension `1`, and linear-independence non-degeneracy criteria.
3. **Multidimensional linear vector systems (`IsLinearVectorSol`, `IsDiagLinearVectorSol`,
   `padCols`)**: coordinatewise solutions `A_j x_j^T = 0` over `ℕ+`, diagonal specialization
   `A X^T = 0`, and dummy-variable zero-column padding preserving rank and Rado's columns
   condition.

## Main declarations

- `ColumnsCondRenumbered`, `columnsCondRenumbered_iff_satisfiesColumnsCondition`,
  `rado_theorem_of_columnsCond`, `rado_theorem`: renumbered block columns condition and Rado's
  theorem for integer matrices.
- `hadamardProd`, `IsDegeneratePointSet`, `isDegeneratePointSet_empty`,
  `isDegeneratePointSet_iff_scalar_ray`, `isDegeneratePointSet_of_dim_one`,
  `not_isDegeneratePointSet_of_not_rat_prop`: Hadamard product and degeneracy API.
- `IsLinearVectorSol`, `IsDiagLinearVectorSol`, `padCols`, `rank_padCols_map`,
  `satisfiesColumnsCondition_padCols_map`: linear vector systems and dummy-variable column padding.

## Source correspondence

Corresponds to `MultidimRadoAIC.tex`:
- `\label{colcond}`: `ColumnsCondRenumbered`, `columnsCondRenumbered_iff_satisfiesColumnsCondition`.
- `\label{RadoFullThm}`: `rado_theorem_of_columnsCond`, `rado_theorem`.
- `\label{lvs}`: `IsLinearVectorSol`, `IsDiagLinearVectorSol`.
- `\label{DegenDefn}`: `hadamardProd`, `IsDegeneratePointSet`,
  `isDegeneratePointSet_iff_scalar_ray`, `isDegeneratePointSet_of_dim_one`.
- Dummy-variable remark (Section 3.3): `padCols`, `rank_padCols_map`,
  `satisfiesColumnsCondition_padCols_map`.

## Formalization Notes

See `README.md#formalization-notes` for the quantifier-scope note on `\label{RadoFullThm}`
(formalized in `rado_theorem` with universal quantification over `r ≥ 1` inside the equivalence,
plus `rado_theorem_of_columnsCond` for fixed `r ≥ 1`).
-/

public section

namespace Papers.arxiv_2406_17657

open Finset Matrix Combinatorics
open scoped BigOperators

/-! ### 1. Renumbered Columns Condition and Rado's Theorem -/

section ColumnsCondition

/-- Literal contiguous-block formulation of Rado's columns condition for
`A : Matrix (Fin ℓ) (Fin k) ℤ`: after permuting columns by `σ : Equiv.Perm (Fin k)`, there exist
strictly increasing block boundaries `0 = idx 0 < idx 1 < ... < idx m = k` such that the first
block sums to `0` and each subsequent block sum lies in the `ℚ`-span of earlier columns. -/
def ColumnsCondRenumbered {ℓ k : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ) : Prop :=
  ∃ (m : ℕ) (σ : Equiv.Perm (Fin k)) (idx : Fin (m + 1) → ℕ),
    idx 0 = 0 ∧
    StrictMono idx ∧
    idx (Fin.last m) = k ∧
    (∀ (hm : 0 < m),
      (∑ i ∈ univ.filter fun i : Fin k ↦
          idx ⟨0, Nat.succ_pos m⟩ ≤ i.1 ∧ i.1 < idx ⟨1, by omega⟩,
        A.col (σ i)) = 0) ∧
    ∀ j : Fin m, 1 ≤ j.1 →
      (∑ i ∈ univ.filter fun i : Fin k ↦ idx j.castSucc ≤ i.1 ∧ i.1 < idx j.succ,
        (A.map (Int.cast : ℤ → ℚ)).col (σ i)) ∈
        Submodule.span ℚ {v : Fin ℓ → ℚ | ∃ i : Fin k,
          i.1 < idx j.castSucc ∧ (A.map (Int.cast : ℤ → ℚ)).col (σ i) = v}

/-- Definitional equality for `ColumnsCondRenumbered`. -/
theorem columnsCondRenumbered_def {ℓ k : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ) :
    ColumnsCondRenumbered A =
      (∃ (m : ℕ) (σ : Equiv.Perm (Fin k)) (idx : Fin (m + 1) → ℕ),
        idx 0 = 0 ∧ StrictMono idx ∧ idx (Fin.last m) = k ∧
        (∀ (hm : 0 < m),
          (∑ i ∈ univ.filter fun i : Fin k ↦
              idx ⟨0, Nat.succ_pos m⟩ ≤ i.1 ∧ i.1 < idx ⟨1, by omega⟩,
            A.col (σ i)) = 0) ∧
        ∀ j : Fin m, 1 ≤ j.1 →
          (∑ i ∈ univ.filter fun i : Fin k ↦ idx j.castSucc ≤ i.1 ∧ i.1 < idx j.succ,
            (A.map (Int.cast : ℤ → ℚ)).col (σ i)) ∈
            Submodule.span ℚ {v : Fin ℓ → ℚ | ∃ i : Fin k,
              i.1 < idx j.castSucc ∧ (A.map (Int.cast : ℤ → ℚ)).col (σ i) = v}) := by rfl

/-- Unfolding equivalence for `ColumnsCondRenumbered`. -/
@[simp, grind =] theorem columnsCondRenumbered_iff {ℓ k : ℕ} {A : Matrix (Fin ℓ) (Fin k) ℤ} :
    ColumnsCondRenumbered A ↔
      ∃ (m : ℕ) (σ : Equiv.Perm (Fin k)) (idx : Fin (m + 1) → ℕ),
        idx 0 = 0 ∧ StrictMono idx ∧ idx (Fin.last m) = k ∧
        (∀ (hm : 0 < m),
          (∑ i ∈ univ.filter fun i : Fin k ↦
              idx ⟨0, Nat.succ_pos m⟩ ≤ i.1 ∧ i.1 < idx ⟨1, by omega⟩,
            A.col (σ i)) = 0) ∧
        ∀ j : Fin m, 1 ≤ j.1 →
          (∑ i ∈ univ.filter fun i : Fin k ↦ idx j.castSucc ≤ i.1 ∧ i.1 < idx j.succ,
            (A.map (Int.cast : ℤ → ℚ)).col (σ i)) ∈
            Submodule.span ℚ {v : Fin ℓ → ℚ | ∃ i : Fin k,
              i.1 < idx j.castSucc ∧ (A.map (Int.cast : ℤ → ℚ)).col (σ i) = v} := by rfl

private lemma satisfiesColumnsCondition_of_columnsCondRenumbered {ℓ k : ℕ}
    (A : Matrix (Fin ℓ) (Fin k) ℤ) (h : ColumnsCondRenumbered A) :
    (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition := by
  classical
  let AQ := A.map (Int.cast : ℤ → ℚ)
  rw [satisfiesColumnsCondition_iff]
  rcases h with ⟨m, σ, idx, h0, hstrict, hlast, hfirst, htail⟩
  let B : Fin m → Finset (Fin k) := fun j ↦
    univ.filter fun c : Fin k ↦ idx j.castSucc ≤ (σ⁻¹ c).1 ∧ (σ⁻¹ c).1 < idx j.succ
  have hidx_le : ∀ u : Fin (m + 1), idx u ≤ k := fun u ↦ by
    rw [← hlast]; exact hstrict.monotone (Fin.le_last u)
  refine ⟨m, B, ?_, ?_, ?_, ?_⟩
  · intro j
    have hlt : idx j.castSucc < idx j.succ := hstrict j.castSucc_lt_succ
    have hbd : idx j.castSucc < k := hlt.trans_le (hidx_le j.succ)
    refine ⟨σ ⟨idx j.castSucc, hbd⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [hlt]
  · intro j₁ j₂ hne c hc₁ hc₂
    have h1 := (mem_filter.mp hc₁).2
    have h2 := (mem_filter.mp hc₂).2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : idx j₁.succ ≤ idx j₂.castSucc :=
        hstrict.monotone (Fin.le_def.mpr (by exact Fin.lt_def.mp hlt))
      omega
    · have hle : idx j₂.succ ≤ idx j₁.castSucc :=
        hstrict.monotone (Fin.le_def.mpr (by exact Fin.lt_def.mp hlt))
      omega
  · intro c
    have hc : (σ⁻¹ c).1 < idx (Fin.last m) := hlast ▸ (σ⁻¹ c).2
    have hex : ∃ j : Fin m, idx j.castSucc ≤ (σ⁻¹ c).1 ∧ (σ⁻¹ c).1 < idx j.succ := by
      induction m with
      | zero => simp [Fin.last, h0] at hc
      | succ m' _ =>
        by_contra hnone
        push Not at hnone
        have hall : ∀ s : Fin (m' + 2), idx s ≤ (σ⁻¹ c).1 := fun s ↦ by
          induction s using Fin.induction with
          | zero => rw [h0]; exact Nat.zero_le _
          | succ s' ih => exact hnone s' ih
        have := hall (Fin.last (m' + 1))
        omega
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  · intro j
    have hsum_eq : (∑ c ∈ B j, AQ.col c) =
        ∑ i ∈ univ.filter (fun i : Fin k ↦ idx j.castSucc ≤ i.1 ∧ i.1 < idx j.succ),
          AQ.col (σ i) := by
      refine Finset.sum_nbij' (fun c ↦ σ⁻¹ c) (fun i ↦ σ i) ?_ ?_ ?_ ?_ ?_
      · intro c hc; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
      · intro i hi; refine mem_filter.mpr ⟨mem_univ _, ?_⟩; simpa using (mem_filter.mp hi).2
      · intro c _; simp
      · intro i _; simp
      · intro c _; simp
    rw [hsum_eq]
    by_cases hj0 : j.1 = 0
    · have hm : 0 < m := j.pos
      have hj_eq : j = ⟨0, hm⟩ := Fin.ext hj0
      have hzero : (∑ i ∈ univ.filter (fun i : Fin k ↦
          idx j.castSucc ≤ i.1 ∧ i.1 < idx j.succ), A.col (σ i)) = 0 := by
        subst hj_eq
        convert hfirst hm using 2
        ext i; simp only [mem_filter, mem_univ, true_and]; rfl
      have hsum_zero : (∑ i ∈ univ.filter (fun i : Fin k ↦
          idx j.castSucc ≤ i.1 ∧ i.1 < idx j.succ), AQ.col (σ i)) = 0 := by
        ext r
        have hr : (∑ i ∈ univ.filter (fun i : Fin k ↦
            idx j.castSucc ≤ i.1 ∧ i.1 < idx j.succ), A.col (σ i)) r = 0 :=
          congrFun hzero r
        simp only [Finset.sum_apply, col_apply, AQ, map_apply, Pi.zero_apply] at hr ⊢
        exact_mod_cast hr
      rw [hsum_zero]
      exact Submodule.zero_mem _
    · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
      have hsp := htail j hj1
      have hset : {v : Fin ℓ → ℚ | ∃ i : Fin k, i.1 < idx j.castSucc ∧ AQ.col (σ i) = v} ⊆
          {v : Fin ℓ → ℚ | ∃ u < j, ∃ c ∈ B u, AQ.col c = v} := by
        rintro v ⟨i, hi_lt, rfl⟩
        have hex_u : ∃ u : Fin m, u < j ∧ idx u.castSucc ≤ i.1 ∧ i.1 < idx u.succ := by
          have hrec : ∀ s : Fin (m + 1), s.1 ≤ j.1 → i.1 < idx s →
              ∃ u : Fin m, u < j ∧ idx u.castSucc ≤ i.1 ∧ i.1 < idx u.succ := fun s hs his ↦ by
            induction s using Fin.induction with
            | zero => rw [h0] at his; exact absurd his (Nat.not_lt_zero _)
            | succ s' ih =>
              by_cases hs' : i.1 < idx s'.castSucc
              · exact ih (by simp only [Fin.val_castSucc, Fin.val_succ] at hs ⊢; omega) hs'
              · refine ⟨s', Fin.lt_def.mpr (by simpa using hs), not_lt.mp hs', his⟩
          exact hrec j.castSucc le_rfl hi_lt
        obtain ⟨u, hu_lt, hu_bd⟩ := hex_u
        exact ⟨u, hu_lt, σ i, mem_filter.mpr ⟨mem_univ _, by simpa using hu_bd⟩, rfl⟩
      exact Submodule.span_mono hset hsp

private def blockPref {t k : ℕ} (B : Fin t → Finset (Fin k)) (u : Fin (t + 1)) : ℕ :=
  ∑ s ∈ univ.filter (fun s : Fin t ↦ s.1 < u.1), #(B s)

private lemma blockPref_zero {t k : ℕ} (B : Fin t → Finset (Fin k)) : blockPref B 0 = 0 := by
  simp [blockPref]

private lemma blockPref_step {t k : ℕ} (B : Fin t → Finset (Fin k)) (j : Fin t) :
    blockPref B j.castSucc + #(B j) = blockPref B j.succ := by
  classical
  have hsub : univ.filter (fun s : Fin t ↦ s.1 < j.succ.1) =
      insert j (univ.filter fun s : Fin t ↦ s.1 < j.castSucc.1) := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ,
      Fin.val_castSucc]; omega
  have hnot : j ∉ univ.filter (fun s : Fin t ↦ s.1 < j.castSucc.1) := by simp
  dsimp only [blockPref]; rw [hsub, sum_insert hnot, add_comm]

private lemma blockPref_last {t k : ℕ} (B : Fin t → Finset (Fin k))
    (hsum : ∑ s : Fin t, #(B s) = k) : blockPref B (Fin.last t) = k := by
  classical
  have huniv : univ.filter (fun s : Fin t ↦ s.1 < (Fin.last t).1) = univ := by
    ext s; simp [Fin.last]
  simpa [blockPref, huniv] using hsum

private lemma blockPref_strictMono {t k : ℕ} (B : Fin t → Finset (Fin k))
    (hBne : ∀ s : Fin t, (B s).Nonempty) : StrictMono (blockPref B) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
  have hpos : 0 < #(B j) := Finset.card_pos.mpr (hBne j)
  have hstep := blockPref_step B j
  omega

private def blockMapFun {t k : ℕ} (B : Fin t → Finset (Fin k))
    (hBne : ∀ s : Fin t, (B s).Nonempty) (hsum : ∑ s : Fin t, #(B s) = k)
    (p : Σ s : Fin t, Fin (#(B s))) : Fin k :=
  ⟨blockPref B p.1.castSucc + p.2.1, by
    have hstep := blockPref_step B p.1
    have hlast : blockPref B p.1.succ ≤ blockPref B (Fin.last t) :=
      (blockPref_strictMono B hBne).monotone (Fin.le_last p.1.succ)
    have hlast_eq := blockPref_last B hsum
    have hr := p.2.2
    omega⟩

private lemma blockMapFun_bijective {t k : ℕ} (B : Fin t → Finset (Fin k))
    (hBne : ∀ s : Fin t, (B s).Nonempty) (hsum : ∑ s : Fin t, #(B s) = k) :
    Function.Bijective (blockMapFun B hBne hsum) := by
  refine (Fintype.bijective_iff_injective_and_card (blockMapFun B hBne hsum)).mpr ⟨?_, ?_⟩
  · rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ h_eq
    have hval : blockPref B s₁.castSucc + r₁.1 = blockPref B s₂.castSucc + r₂.1 :=
      congrArg Fin.val h_eq
    have hstrict := blockPref_strictMono B hBne
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have hle : blockPref B s₁.succ ≤ blockPref B s₂.castSucc :=
        hstrict.monotone (Fin.le_def.mpr (by exact Fin.lt_def.mp hlt))
      have hstep := blockPref_step B s₁
      have hr1 := r₁.2
      omega
    · have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr; rfl
    · have hle : blockPref B s₂.succ ≤ blockPref B s₁.castSucc :=
        hstrict.monotone (Fin.le_def.mpr (by exact Fin.lt_def.mp hgt))
      have hstep := blockPref_step B s₂
      have hr2 := r₂.2
      omega
  · simpa [Fintype.card_sigma, Fintype.card_fin] using hsum

private lemma columnsCondRenumbered_of_satisfiesColumnsCondition {ℓ k : ℕ}
    (A : Matrix (Fin ℓ) (Fin k) ℤ) (h : (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) :
    ColumnsCondRenumbered A := by
  classical
  let AQ := A.map (Int.cast : ℤ → ℚ)
  rw [satisfiesColumnsCondition_iff] at h
  obtain ⟨t, B, hBne, hBdisj, hBcov, hBspan⟩ := h
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, Equiv.refl _, fun _ ↦ 0, rfl, ?_, rfl, fun hm ↦ absurd hm (Nat.not_lt_zero _),
      fun j ↦ Fin.elim0 j⟩
    intro a b hab
    exact absurd hab (by fin_cases a; fin_cases b; decide)
  have hpart : (univ : Finset (Fin k)) = univ.biUnion B := by
    ext c; simp [hBcov c]
  have hsum_card : ∑ s : Fin t, #(B s) = k := by
    have h1 : #(univ.biUnion B) = ∑ s : Fin t, #(B s) :=
      card_biUnion fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦
        hBdisj s₁ s₂ hne c hc₁ hc₂
    rw [← hpart, card_univ, Fintype.card_fin] at h1
    exact h1.symm
  let eB (s : Fin t) : B s ≃ Fin (#(B s)) := (B s).equivFin
  let eSig : (Σ s : Fin t, B s) ≃ Fin k :=
    { toFun := fun p ↦ p.2.1
      invFun := fun c ↦ ⟨(hBcov c).choose, ⟨c, (hBcov c).choose_spec⟩⟩
      left_inv := fun ⟨s, ⟨c, hc⟩⟩ ↦ by
        have hs_eq : (hBcov c).choose = s := by_contra fun hne ↦
          hBdisj _ _ hne c (hBcov c).choose_spec hc
        subst hs_eq; rfl
      right_inv := fun _ ↦ rfl }
  let eBlock : Fin k ≃ (Σ s : Fin t, Fin (#(B s))) :=
    (Equiv.ofBijective (blockMapFun B hBne hsum_card)
      (blockMapFun_bijective B hBne hsum_card)).symm
  let σ : Equiv.Perm (Fin k) :=
    eBlock.trans ((Equiv.sigmaCongrRight fun s ↦ (eB s).symm).trans eSig)
  have hσ_block : ∀ (s : Fin t) (r : Fin (#(B s))),
      σ (blockMapFun B hBne hsum_card ⟨s, r⟩) = ((eB s).symm r).1 := fun s r ↦ by
    have he : eBlock (blockMapFun B hBne hsum_card ⟨s, r⟩) = ⟨s, r⟩ :=
      Equiv.symm_apply_apply (Equiv.ofBijective _ (blockMapFun_bijective B hBne hsum_card)) ⟨s, r⟩
    change eSig (Equiv.sigmaCongrRight (fun s ↦ (eB s).symm)
      (eBlock (blockMapFun B hBne hsum_card ⟨s, r⟩))) = _
    rw [he]; rfl
  have hstrict := blockPref_strictMono B hBne
  have hfilter_eq : ∀ j : Fin t,
      (univ.filter fun i : Fin k ↦
        blockPref B j.castSucc ≤ i.1 ∧ i.1 < blockPref B j.succ).image σ = B j := by
    intro j
    ext c
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      obtain ⟨⟨s, r⟩, hsr⟩ : ∃ p, blockMapFun B hBne hsum_card p = i :=
        ⟨eBlock i, Equiv.apply_symm_apply
          (Equiv.ofBijective _ (blockMapFun_bijective B hBne hsum_card)) i⟩
      subst hsr
      have hsj : s = j := by
        rcases lt_trichotomy s j with hlt | rfl | hgt
        · have hle : blockPref B s.succ ≤ blockPref B j.castSucc :=
            hstrict.monotone (Fin.le_def.mpr (by exact Fin.lt_def.mp hlt))
          have hstep := blockPref_step B s
          have hr := r.2
          dsimp only [blockMapFun] at hi1; omega
        · rfl
        · have hle : blockPref B j.succ ≤ blockPref B s.castSucc :=
            hstrict.monotone (Fin.le_def.mpr (by exact Fin.lt_def.mp hgt))
          dsimp only [blockMapFun] at hi2; omega
      subst hsj
      rw [hσ_block s r]
      exact ((eB s).symm r).2
    · intro hc
      let r : Fin (#(B j)) := eB j ⟨c, hc⟩
      refine ⟨blockMapFun B hBne hsum_card ⟨j, r⟩, ⟨Nat.le_add_right _ _, ?_⟩, ?_⟩
      · have hstep := blockPref_step B j
        have hr := r.2
        dsimp only [blockMapFun]; omega
      · rw [hσ_block j r]
        exact congrArg Subtype.val ((eB j).symm_apply_apply ⟨c, hc⟩)
  have hsum_block : ∀ j : Fin t,
      (∑ i ∈ univ.filter (fun i : Fin k ↦
        blockPref B j.castSucc ≤ i.1 ∧ i.1 < blockPref B j.succ), AQ.col (σ i)) =
          ∑ c ∈ B j, AQ.col c := fun j ↦ by
    rw [← hfilter_eq j, sum_image fun a _ b _ h ↦ σ.injective h]
  refine ⟨t, σ, blockPref B, blockPref_zero B, hstrict, blockPref_last B hsum_card, ?_, ?_⟩
  · intro ht
    have h0_eq := hBspan ⟨0, ht⟩
    have hempty : {v : Fin ℓ → ℚ | ∃ u < (⟨0, ht⟩ : Fin t), ∃ c ∈ B u, AQ.col c = v} = ∅ := by
      ext v; simp [Fin.lt_def]
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at h0_eq
    have hsum_zero : ∑ i ∈ univ.filter (fun i : Fin k ↦
        blockPref B ⟨0, Nat.succ_pos t⟩ ≤ i.1 ∧ i.1 < blockPref B ⟨1, by omega⟩),
          AQ.col (σ i) = 0 := by
      convert h0_eq using 1
      exact hsum_block ⟨0, ht⟩
    ext r
    have hr : (∑ i ∈ univ.filter (fun i : Fin k ↦
        blockPref B ⟨0, Nat.succ_pos t⟩ ≤ i.1 ∧ i.1 < blockPref B ⟨1, by omega⟩),
          AQ.col (σ i)) r = 0 := congrFun hsum_zero r
    simp only [Finset.sum_apply, col_apply, AQ, map_apply, Pi.zero_apply] at hr ⊢
    exact Int.cast_eq_zero (α := ℚ).mp (by rw [Int.cast_sum]; exact hr)
  · intro j _
    rw [hsum_block j]
    have hset : {v : Fin ℓ → ℚ | ∃ u < j, ∃ c ∈ B u, AQ.col c = v} ⊆
        {v : Fin ℓ → ℚ | ∃ i : Fin k, i.1 < blockPref B j.castSucc ∧ AQ.col (σ i) = v} := by
      rintro v ⟨u, hu, c, hc, rfl⟩
      let r : Fin (#(B u)) := eB u ⟨c, hc⟩
      refine ⟨blockMapFun B hBne hsum_card ⟨u, r⟩, ?_, ?_⟩
      · have hle : blockPref B u.succ ≤ blockPref B j.castSucc :=
          hstrict.monotone (Fin.le_def.mpr (by exact Fin.lt_def.mp hu))
        have hstep := blockPref_step B u
        have hr := r.2
        dsimp only [blockMapFun]; omega
      · rw [hσ_block u r]
        exact congrArg (fun x : B u ↦ AQ.col x.1) ((eB u).symm_apply_apply ⟨c, hc⟩)
    exact Submodule.span_mono hset (hBspan j)

/-- Equivalence between the contiguous renumbered-block columns condition
`ColumnsCondRenumbered` and `Matrix.SatisfiesColumnsCondition` over `ℚ`. -/
theorem columnsCondRenumbered_iff_satisfiesColumnsCondition {ℓ k : ℕ}
    (A : Matrix (Fin ℓ) (Fin k) ℤ) :
    ColumnsCondRenumbered A ↔ (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition :=
  ⟨satisfiesColumnsCondition_of_columnsCondRenumbered A,
    columnsCondRenumbered_of_satisfiesColumnsCondition A⟩

/-- **Rado's Theorem** (sufficiency for fixed `r ≥ 1`): if `A : Matrix (Fin ℓ) (Fin k) ℤ` satisfies
the columns condition, then any `r`-coloring of `ℕ+` (`1 ≤ r`) admits a monochromatic solution
to `A v = 0`. -/
theorem rado_theorem_of_columnsCond {ℓ k r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin ℓ) (Fin k) ℤ)
    (hcc : ColumnsCondRenumbered A) :
    ∀ χ : ℕ+ → Fin r, ∃ v : Fin k → ℕ+,
      (∃ c : Fin r, ∀ j, χ (v j) = c) ∧ A.mulVec (fun j ↦ (v j : ℤ)) = 0 := by
  have hpr := isPartitionRegular_of_satisfiesColumnsCondition A
    ((columnsCondRenumbered_iff_satisfiesColumnsCondition A).mp hcc)
  intro χ
  obtain ⟨v, hv_mono, hv_sol⟩ := (isPartitionRegular_iff_forall_fin.mp hpr) r hr χ
  exact ⟨v, isMonoVec_iff.mp hv_mono, hv_sol⟩

/-- **Rado's Theorem** (full characterization): an integer matrix `A : Matrix (Fin ℓ) (Fin k) ℤ`
admits a monochromatic solution in `ℕ+` under every `r`-coloring (`∀ r ≥ 1`) if and only if
`A` satisfies the columns condition (`ColumnsCondRenumbered`). -/
theorem rado_theorem {ℓ k : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ) :
    (∀ r : ℕ, 1 ≤ r → ∀ χ : ℕ+ → Fin r, ∃ v : Fin k → ℕ+,
      (∃ c : Fin r, ∀ j, χ (v j) = c) ∧ A.mulVec (fun j ↦ (v j : ℤ)) = 0) ↔
      ColumnsCondRenumbered A := by
  simp_rw [← isMonoVec_iff (x := _), ← isPartitionRegular_iff_forall_fin,
    isPartitionRegular_iff_satisfiesColumnsCondition,
    ← columnsCondRenumbered_iff_satisfiesColumnsCondition]

end ColumnsCondition

/-! ### 2. Hadamard Product and Degenerate Point Sets in `(ℕ+)^d` -/

section Degeneracy

/-- The Hadamard (pointwise) product `v ∘ w` of two vectors `v, w : Fin d → ℕ+`. -/
def hadamardProd {d : ℕ} (v w : Fin d → ℕ+) : Fin d → ℕ+ := fun i ↦ v i * w i

/-- Definitional equality for `hadamardProd`. -/
theorem hadamardProd_def {d : ℕ} (v w : Fin d → ℕ+) :
    hadamardProd v w = fun i ↦ v i * w i := by rfl

/-- Coordinate evaluation of `hadamardProd`. -/
@[simp, grind =] theorem hadamardProd_apply {d : ℕ} (v w : Fin d → ℕ+) (i : Fin d) :
    hadamardProd v w i = v i * w i := by rfl

/-- Commutativity of `hadamardProd`. -/
theorem hadamardProd_comm {d : ℕ} (v w : Fin d → ℕ+) :
    hadamardProd v w = hadamardProd w v := by
  ext i; exact mul_comm _ _

/-- A finite set of points `P : Set (Fin d → ℕ+)` is degenerate if there exist `v : Fin d → ℕ+`
and `n : ℕ+` such that `P ⊆ {hadamardProd v (fun _ ↦ i) | i ∈ Icc 1 n}`. -/
def IsDegeneratePointSet {d : ℕ} (P : Set (Fin d → ℕ+)) : Prop :=
  P.Finite ∧ ∃ (v : Fin d → ℕ+) (n : ℕ+),
    P ⊆ {p : Fin d → ℕ+ | ∃ i : ℕ+, i ≤ n ∧ p = hadamardProd v (fun _ ↦ i)}

/-- Definitional equality for `IsDegeneratePointSet`. -/
theorem isDegeneratePointSet_def {d : ℕ} (P : Set (Fin d → ℕ+)) :
    IsDegeneratePointSet P =
      (P.Finite ∧ ∃ (v : Fin d → ℕ+) (n : ℕ+),
        P ⊆ {p : Fin d → ℕ+ | ∃ i : ℕ+, i ≤ n ∧ p = hadamardProd v (fun _ ↦ i)}) := by rfl

/-- Unfolding equivalence for `IsDegeneratePointSet`. -/
@[simp, grind =] theorem isDegeneratePointSet_iff {d : ℕ} {P : Set (Fin d → ℕ+)} :
    IsDegeneratePointSet P ↔
      P.Finite ∧ ∃ (v : Fin d → ℕ+) (n : ℕ+),
        P ⊆ {p : Fin d → ℕ+ | ∃ i : ℕ+, i ≤ n ∧ p = hadamardProd v (fun _ ↦ i)} := by rfl

/-- The empty set `∅ : Set (Fin d → ℕ+)` is degenerate. -/
theorem isDegeneratePointSet_empty (d : ℕ) : IsDegeneratePointSet (∅ : Set (Fin d → ℕ+)) :=
  ⟨Set.finite_empty, fun _ ↦ 1, 1, Set.empty_subset _⟩

/-- Every subset of a degenerate point set is degenerate. -/
theorem IsDegeneratePointSet.subset {d : ℕ} {P Q : Set (Fin d → ℕ+)}
    (hPQ : P ⊆ Q) (hQ : IsDegeneratePointSet Q) : IsDegeneratePointSet P :=
  ⟨hQ.1.subset hPQ, hQ.2.imp fun _ ⟨n, hn⟩ ↦ ⟨n, hPQ.trans hn⟩⟩

/-- Ray characterization for a finite set `P : Set (Fin d → ℕ+)`: `P` is degenerate if and only if
there exists `v : Fin d → ℕ+` such that every `p ∈ P` has the form `hadamardProd v (fun _ ↦ i)`
for some `i : ℕ+`. -/
theorem isDegeneratePointSet_iff_scalar_ray {d : ℕ} {P : Set (Fin d → ℕ+)} (hP : P.Finite) :
    IsDegeneratePointSet P ↔
      ∃ v : Fin d → ℕ+, ∀ p ∈ P, ∃ i : ℕ+, p = hadamardProd v (fun _ ↦ i) := by
  classical
  refine ⟨fun ⟨_, v, _, hv⟩ ↦ ⟨v, fun p hp ↦ let ⟨i, _, hi⟩ := hv hp; ⟨i, hi⟩⟩, ?_⟩
  rintro ⟨v, hv⟩
  refine ⟨hP, v, ?_⟩
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, Set.empty_subset _⟩
  · let idx (p : Fin d → ℕ+) : ℕ+ := if hp : p ∈ P then (hv p hp).choose else 1
    let n : ℕ+ := hP.toFinset.sup' (hP.toFinset_nonempty.mpr hne) idx
    refine ⟨n, fun p hp ↦ ⟨idx p, ?_, ?_⟩⟩
    · exact Finset.le_sup' idx (hP.mem_toFinset.mpr hp)
    · simpa [idx, hp] using (hv p hp).choose_spec

/-- In dimension `d = 1`, every finite set `P : Set (Fin 1 → ℕ+)` is degenerate (taking
`v = fun _ ↦ 1`). -/
theorem isDegeneratePointSet_of_dim_one {P : Set (Fin 1 → ℕ+)} (hP : P.Finite) :
    IsDegeneratePointSet P := by
  rw [isDegeneratePointSet_iff_scalar_ray hP]
  refine ⟨fun _ ↦ 1, fun p _ ↦ ⟨p 0, ?_⟩⟩
  ext j; rw [Fin.eq_zero j]; simp

/-- If a finite set `P : Set (Fin d → ℕ+)` contains two points that are not rational scalar
multiples of each other, then `P` is non-degenerate. -/
theorem not_isDegeneratePointSet_of_not_rat_prop {d : ℕ} {P : Set (Fin d → ℕ+)}
    (p q : Fin d → ℕ+) (hp : p ∈ P) (hq : q ∈ P)
    (hnot : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 →
      (fun j ↦ a * (p j : ℚ)) ≠ (fun j ↦ b * (q j : ℚ))) :
    ¬ IsDegeneratePointSet P := by
  rintro ⟨_, v, _, hv⟩
  obtain ⟨ip, -, rfl⟩ := hv hp
  obtain ⟨iq, -, rfl⟩ := hv hq
  refine hnot (iq : ℚ) (ip : ℚ) (Nat.cast_ne_zero.mpr iq.ne_zero)
    (Nat.cast_ne_zero.mpr ip.ne_zero) (funext fun j ↦ ?_)
  simp only [hadamardProd_apply, PNat.mul_coe, Nat.cast_mul]
  ring

end Degeneracy

/-! ### 3. Multidimensional Linear Vector Systems and Dummy-Variable Padding -/

section LinearVectorSystem

/-- A `k`-tuple of points `X : Fin k → Fin d → ℕ+` solves the `d`-dimensional linear vector system
`(A j)_{j : Fin d}` if each `j`-th coordinates vector `i ↦ (X i j : ℤ)` lies in `ker (A j)`. -/
def IsLinearVectorSol {d k : ℕ} (ℓ : Fin d → ℕ)
    (A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ) (X : Fin k → Fin d → ℕ+) : Prop :=
  ∀ j : Fin d, (A j).mulVec (fun i : Fin k ↦ (X i j : ℤ)) = 0

/-- Definitional equality for `IsLinearVectorSol`. -/
theorem isLinearVectorSol_def {d k : ℕ} (ℓ : Fin d → ℕ)
    (A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ) (X : Fin k → Fin d → ℕ+) :
    IsLinearVectorSol ℓ A X =
      (∀ j : Fin d, (A j).mulVec (fun i : Fin k ↦ (X i j : ℤ)) = 0) := by rfl

/-- Unfolding equivalence for `IsLinearVectorSol`. -/
@[simp, grind =] theorem isLinearVectorSol_iff {d k : ℕ} {ℓ : Fin d → ℕ}
    {A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ} {X : Fin k → Fin d → ℕ+} :
    IsLinearVectorSol ℓ A X ↔
      ∀ j : Fin d, (A j).mulVec (fun i : Fin k ↦ (X i j : ℤ)) = 0 := by rfl

/-- A `k`-tuple of points `X : Fin k → Fin d → ℕ+` solves the diagonal `d`-dimensional linear
vector system `A` if every coordinate vector satisfies `A.mulVec (fun i ↦ (X i j : ℤ)) = 0`. -/
def IsDiagLinearVectorSol {d ℓ k : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ)
    (X : Fin k → Fin d → ℕ+) : Prop :=
  IsLinearVectorSol (fun _ ↦ ℓ) (fun _ ↦ A) X

/-- Definitional equality for `IsDiagLinearVectorSol`. -/
theorem isDiagLinearVectorSol_def {d ℓ k : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ)
    (X : Fin k → Fin d → ℕ+) :
    IsDiagLinearVectorSol A X =
      (∀ j : Fin d, A.mulVec (fun i : Fin k ↦ (X i j : ℤ)) = 0) := by rfl

/-- Unfolding equivalence for `IsDiagLinearVectorSol`. -/
@[simp, grind =] theorem isDiagLinearVectorSol_iff {d ℓ k : ℕ} {A : Matrix (Fin ℓ) (Fin k) ℤ}
    {X : Fin k → Fin d → ℕ+} :
    IsDiagLinearVectorSol A X ↔
      ∀ j : Fin d, A.mulVec (fun i : Fin k ↦ (X i j : ℤ)) = 0 := by rfl

/-- Zero-column padding of `A : Matrix (Fin ℓ) (Fin k₁) ℤ` to `Fin k` (`k₁ ≤ k`) by introducing
`k - k₁` dummy variables. -/
def padCols {ℓ k₁ k : ℕ} (A : Matrix (Fin ℓ) (Fin k₁) ℤ) : Matrix (Fin ℓ) (Fin k) ℤ :=
  Matrix.of fun r j ↦ if hj : j.1 < k₁ then A r ⟨j.1, hj⟩ else 0

/-- Definitional equality for `padCols`. -/
theorem padCols_def {ℓ k₁ k : ℕ} (A : Matrix (Fin ℓ) (Fin k₁) ℤ) :
    padCols (k := k) A =
      Matrix.of fun r j ↦ if hj : j.1 < k₁ then A r ⟨j.1, hj⟩ else 0 := by rfl

/-- Entry evaluation for `padCols`. -/
@[simp, grind =] theorem padCols_apply {ℓ k₁ k : ℕ} (A : Matrix (Fin ℓ) (Fin k₁) ℤ)
    (r : Fin ℓ) (j : Fin k) :
    padCols (k := k) A r j = if hj : j.1 < k₁ then A r ⟨j.1, hj⟩ else 0 := by rfl

private lemma sum_filter_lt_eq {k₁ k : ℕ} (hk : k₁ ≤ k) {R : Type*} [AddCommMonoid R]
    (f : Fin k₁ → R) :
    ∑ j ∈ univ.filter (fun j : Fin k ↦ j.1 < k₁),
      (if hj : j.1 < k₁ then f ⟨j.1, hj⟩ else 0) = ∑ i : Fin k₁, f i := by
  classical
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk1
  · simp
  · refine Finset.sum_nbij' (fun j : Fin k ↦ if hj : j.1 < k₁ then ⟨j.1, hj⟩ else ⟨0, hk1⟩)
      (fun i : Fin k₁ ↦ ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
    · intro j hj; have hj1 := (Finset.mem_filter.mp hj).2; ext; simp [hj1]
    · intro i _; ext; simp [i.2]
    · intro j hj; have hj1 := (Finset.mem_filter.mp hj).2; simp [hj1]

/-- Solutions to `padCols (k := k) A` restrict directly to solutions to `A` on the first `k₁`
variables. -/
theorem mulVec_padCols_eq {ℓ k₁ k : ℕ} (hk : k₁ ≤ k) (A : Matrix (Fin ℓ) (Fin k₁) ℤ)
    (v : Fin k → ℤ) :
    (padCols (k := k) A).mulVec v = A.mulVec (fun j ↦ v ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
  classical
  ext r
  simp only [mulVec, dotProduct, padCols_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun j : Fin k ↦ j.1 < k₁)]
  have hzero : ∑ j ∈ univ.filter (fun j : Fin k ↦ ¬ j.1 < k₁),
      (if hj : j.1 < k₁ then A r ⟨j.1, hj⟩ else 0) * v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hnot : ¬ j.1 < k₁ := (Finset.mem_filter.mp hj).2
      simp [hnot]
  rw [hzero, add_zero]
  have hterm : ∀ j : Fin k,
      (if hj : j.1 < k₁ then A r ⟨j.1, hj⟩ else 0) * v j =
        if hj : j.1 < k₁ then A r ⟨j.1, hj⟩ * v ⟨j.1, lt_of_lt_of_le hj hk⟩ else 0 :=
    fun j ↦ by split_ifs with hj <;> simp
  simp_rw [hterm]
  exact sum_filter_lt_eq hk fun i ↦ A r i * v ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- Zero-column padding preserves the `ℚ`-rank of `A` when `k₁ ≤ k`. -/
theorem rank_padCols_map {ℓ k₁ k : ℕ} (hk : k₁ ≤ k) (A : Matrix (Fin ℓ) (Fin k₁) ℤ) :
    ((padCols (k := k) A).map (Int.cast : ℤ → ℚ)).rank =
      (A.map (Int.cast : ℤ → ℚ)).rank := by
  classical
  let AP := (padCols (k := k) A).map (Int.cast : ℤ → ℚ)
  let AQ := A.map (Int.cast : ℤ → ℚ)
  have hrange : LinearMap.range AP.mulVecLin = LinearMap.range AQ.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨fun j ↦ v ⟨j.1, lt_of_lt_of_le j.2 hk⟩, ?_⟩
      ext r
      have hr : ∑ j : Fin k, AP r j * v j = y r := congrFun hv r
      rw [← hr]
      rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k))
        (fun j : Fin k ↦ j.1 < k₁)]
      have hz : ∑ j ∈ univ.filter (fun j : Fin k ↦ ¬ j.1 < k₁), AP r j * v j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hnot : ¬ j.1 < k₁ := (Finset.mem_filter.mp hj).2
          simp [AP, hnot]
      rw [hz, add_zero]
      have hterm : ∀ j : Fin k, AP r j * v j =
          if hj : j.1 < k₁ then AQ r ⟨j.1, hj⟩ * v ⟨j.1, lt_of_lt_of_le hj hk⟩ else 0 :=
        fun j ↦ by split_ifs with hj <;> simp [AP, AQ, hj]
      simp only [mulVec, dotProduct]
      simp_rw [hterm]
      exact (sum_filter_lt_eq hk fun i ↦ AQ r i * v ⟨i.1, lt_of_lt_of_le i.2 hk⟩).symm
    · rintro ⟨w, hw⟩
      refine ⟨fun j ↦ if hj : j.1 < k₁ then w ⟨j.1, hj⟩ else 0, ?_⟩
      ext r
      rw [← hw]
      simp only [mulVec, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k))
        (fun j : Fin k ↦ j.1 < k₁)]
      have hz : ∑ j ∈ univ.filter (fun j : Fin k ↦ ¬ j.1 < k₁),
          AP r j * (if hj : j.1 < k₁ then w ⟨j.1, hj⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hnot : ¬ j.1 < k₁ := (Finset.mem_filter.mp hj).2
          simp [AP, hnot]
      rw [hz, add_zero]
      have hterm : ∀ j : Fin k, AP r j * (if hj : j.1 < k₁ then w ⟨j.1, hj⟩ else 0) =
          if hj : j.1 < k₁ then AQ r ⟨j.1, hj⟩ * w ⟨j.1, hj⟩ else 0 :=
        fun j ↦ by split_ifs with hj <;> simp [AP, AQ, hj]
      simp_rw [hterm]
      exact sum_filter_lt_eq hk fun i ↦ AQ r i * w i
  rw [Matrix.rank, Matrix.rank, hrange]

/-- Zero-column padding preserves Rado's columns condition over `ℚ` when `k₁ ≤ k`. -/
theorem satisfiesColumnsCondition_padCols_map {ℓ k₁ k : ℕ} (hk : k₁ ≤ k)
    (A : Matrix (Fin ℓ) (Fin k₁) ℤ)
    (hcc : (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) :
    ((padCols (k := k) A).map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition := by
  classical
  let AP := (padCols (k := k) A).map (Int.cast : ℤ → ℚ)
  let AQ := A.map (Int.cast : ℤ → ℚ)
  rw [satisfiesColumnsCondition_iff] at hcc ⊢
  obtain ⟨t, B, hne, hdisj, hcov, hspan⟩ := hcc
  by_cases hfull : k₁ = k
  · subst hfull
    have heq : AP = AQ := by ext r j; simp [AP, AQ, j.2]
    rw [show (padCols (k := k₁) A).map (Int.cast : ℤ → ℚ) = AP from rfl, heq]
    exact ⟨t, B, hne, hdisj, hcov, hspan⟩
  · have hlt : k₁ < k := lt_of_le_of_ne hk hfull
    let ι : Fin k₁ → Fin k := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    have hι_inj : Function.Injective ι := fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj h)
    let B' : Fin (t + 1) → Finset (Fin k) :=
      Fin.snoc (fun s ↦ (B s).image ι) (univ.filter fun j : Fin k ↦ k₁ ≤ j.1)
    refine ⟨t + 1, B', ?_, ?_, ?_, ?_⟩
    · intro s
      refine Fin.lastCases ?_ (fun s' ↦ ?_) s
      · simp only [B', Fin.snoc_last]
        exact ⟨⟨k₁, hlt⟩, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
      · simp only [B', Fin.snoc_castSucc]
        exact (hne s').image ι
    · intro s₁ s₂ hne' j hj₁ hj₂
      rcases Fin.eq_or_lt_of_le (Fin.le_last s₁) with rfl | hs₁
      · rcases Fin.exists_castSucc_eq.mpr hne'.symm with ⟨u₂, rfl⟩
        simp only [B', Fin.snoc_last, Fin.snoc_castSucc, mem_filter, mem_univ, true_and,
          mem_image] at hj₁ hj₂
        rcases hj₂ with ⟨i, -, rfl⟩
        exact absurd i.2 (not_lt.mpr hj₁)
      · rcases Fin.exists_castSucc_eq.mpr hs₁.ne with ⟨u₁, rfl⟩
        rcases Fin.eq_or_lt_of_le (Fin.le_last s₂) with rfl | hs₂
        · simp only [B', Fin.snoc_last, Fin.snoc_castSucc, mem_filter, mem_univ, true_and,
            mem_image] at hj₁ hj₂
          rcases hj₁ with ⟨i, -, rfl⟩
          exact absurd i.2 (not_lt.mpr hj₂)
        · rcases Fin.exists_castSucc_eq.mpr hs₂.ne with ⟨u₂, rfl⟩
          simp only [B', Fin.snoc_castSucc, mem_image] at hj₁ hj₂
          rcases hj₁ with ⟨i₁, hi₁, hi₁_eq⟩
          rcases hj₂ with ⟨i₂, hi₂, hi₂_eq⟩
          obtain rfl := hι_inj (hi₁_eq.trans hi₂_eq.symm)
          have hu_ne : u₁ ≠ u₂ := fun h ↦ hne' (congrArg Fin.castSucc h)
          exact hdisj u₁ u₂ hu_ne i₁ hi₁ hi₂
    · intro j
      by_cases hj : j.1 < k₁
      · obtain ⟨s, hs⟩ := hcov ⟨j.1, hj⟩
        refine ⟨s.castSucc, ?_⟩
        simp only [B', Fin.snoc_castSucc, mem_image]
        exact ⟨⟨j.1, hj⟩, hs, by ext; rfl⟩
      · refine ⟨Fin.last t, ?_⟩
        simp only [B', Fin.snoc_last, mem_filter, mem_univ, true_and]
        exact not_lt.mp hj
    · intro s
      refine Fin.lastCases ?_ (fun s' ↦ ?_) s
      · have hzero : ∑ j ∈ B' (Fin.last t), AP.col j = 0 := by
          simp only [B', Fin.snoc_last]
          refine sum_eq_zero fun j hj ↦ ?_
          have hj_ge : ¬ j.1 < k₁ := not_lt.mpr (mem_filter.mp hj).2
          ext r; simp [AP, hj_ge]
        rw [hzero]
        exact Submodule.zero_mem _
      · simp only [B', Fin.snoc_castSucc]
        rw [sum_image fun a _ b _ h ↦ hι_inj h]
        have hcol_eq : ∀ i : Fin k₁, AP.col (ι i) = AQ.col i := fun i ↦ by
          ext r
          simp only [col_apply, AP, AQ, map_apply, padCols_apply, ι, i.2, ↓reduceDIte]
        rw [Finset.sum_congr rfl fun i _ ↦ hcol_eq i]
        have hset : {v : Fin ℓ → ℚ | ∃ u < s', ∃ i ∈ B u, AQ.col i = v} ⊆
            {v : Fin ℓ → ℚ | ∃ u < s'.castSucc, ∃ j ∈ B' u, AP.col j = v} := by
          rintro v ⟨u, hu, i, hi, rfl⟩
          refine ⟨u.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hu, ι i, ?_, hcol_eq i⟩
          simp only [B', Fin.snoc_castSucc, mem_image]
          exact ⟨i, hi, rfl⟩
        exact Submodule.span_mono hset (hspan s')

end LinearVectorSystem

end Papers.arxiv_2406_17657
