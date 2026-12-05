module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiang Zhou, "A combinatorial problem related to the classical probability", arXiv:2405.02577v1,
https://arxiv.org/abs/2405.02577v1 (Discrete Mathematics, 2024; DOI: 10.1016/j.disc.2024.114067).
Original paper copyright (c) 2024 Jiang Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2405_02577.Basic

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Positivity

/-!
# Linear-Algebraic Upper Bounds and Hadamard Equality for Classical Independent Events

This module formalizes the incidence-matrix positive-definiteness argument giving the upper bounds
`g(n) ≤ n` and `f(n) ≤ n + 1` for every positive integer `n`, together with the Hadamard matrix
constructions proving equality `g(n) = n` and `f(n) = n + 1` whenever a Hadamard matrix of order
`n` exists.

## Main declarations

- `ProbabilityTheory.eventIncidenceMatrix`,
  `ProbabilityTheory.transpose_mul_eventIncidenceMatrix`,
  `ProbabilityTheory.posDef_transpose_mul_eventIncidenceMatrix`: the `n × t` incidence matrix `B`
  of an intersecting pairwise independent family, the identity `Bᵀ * B = n⁻¹ u uᵀ + D`, and
  positive definiteness of `Bᵀ * B`.
- `ProbabilityTheory.exists_hadamard_equicard_family`,
  `ProbabilityTheory.maxIntersectingIndepCount_le`,
  `ProbabilityTheory.maxIntersectingIndepCount_eq_of_isHadamard`,
  `ProbabilityTheory.maxIntersectingIndepCount_le_and_eq_of_isHadamard`: upper bound `g(n) ≤ n`
  and equality when an order-`n` Hadamard matrix exists.
- `ProbabilityTheory.maxPairwiseIndepCount_le`,
  `ProbabilityTheory.maxPairwiseIndepCount_eq_of_isHadamard`,
  `ProbabilityTheory.maxPairwiseIndepCount_le_and_eq_of_isHadamard`: upper bound `f(n) ≤ n + 1`
  and equality when an order-`n` Hadamard matrix exists.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2405_02577

namespace ProbabilityTheory

section IncidenceMatrixUpperBound

/-- The `n × t` zero-one incidence matrix `B` of an indexed family `A : Fin t → Finset (Fin n)`
over `ℝ`, where `B i j = 1` iff `i ∈ A j`. -/
def eventIncidenceMatrix {n t : ℕ} (A : Fin t → Finset (Fin n)) : Matrix (Fin n) (Fin t) ℝ :=
  Matrix.of fun i j ↦ if i ∈ A j then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.eventIncidenceMatrix`. -/
theorem eventIncidenceMatrix_def {n t : ℕ} (A : Fin t → Finset (Fin n)) :
    eventIncidenceMatrix A = Matrix.of fun i j ↦ if i ∈ A j then (1 : ℝ) else 0 := rfl

/-- Entry evaluation for `ProbabilityTheory.eventIncidenceMatrix`. -/
@[simp, grind =]
theorem eventIncidenceMatrix_apply {n t : ℕ} (A : Fin t → Finset (Fin n)) (i : Fin n)
    (j : Fin t) : eventIncidenceMatrix A i j = if i ∈ A j then 1 else 0 := rfl

/-- Gram identity `Bᵀ * B = n⁻¹ • (u ⊗ u) + D` for the incidence matrix `B` of an injective
intersecting pairwise independent family on `Fin n` (`0 < n`). -/
theorem transpose_mul_eventIncidenceMatrix {n t : ℕ} (hn : 0 < n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsIntersectingIndepFamily n ℱ)
    (A : Fin t → Finset (Fin n)) (hinj : Function.Injective A) (hmem : ∀ j, A j ∈ ℱ) :
    (eventIncidenceMatrix A)ᵀ * eventIncidenceMatrix A =
      (n : ℝ)⁻¹ • Matrix.vecMulVec (fun j ↦ (#(A j) : ℝ)) (fun j ↦ (#(A j) : ℝ)) +
        Matrix.diagonal (fun j ↦ (#(A j) : ℝ) * (1 - (n : ℝ)⁻¹ * (#(A j) : ℝ))) := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hlhs :
      (∑ i : Fin n, (eventIncidenceMatrix A)ᵀ j₁ i * eventIncidenceMatrix A i j₂) =
        (#(A j₁ ∩ A j₂) : ℝ) := by
    have hterm : ∀ i : Fin n,
        (eventIncidenceMatrix A)ᵀ j₁ i * eventIncidenceMatrix A i j₂ =
          if i ∈ A j₁ ∩ A j₂ then (1 : ℝ) else 0 := fun i ↦ by
      rw [Matrix.transpose_apply, eventIncidenceMatrix_apply, eventIncidenceMatrix_apply]
      by_cases h₁ : i ∈ A j₁ <;> by_cases h₂ : i ∈ A j₂ <;> simp [h₁, h₂]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hlhs]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hEq : j₁ = j₂
  · subst hEq
    simp only [Matrix.diagonal_apply_eq, Finset.inter_self]
    field_simp [hn_ne]
    ring
  · simp only [Matrix.diagonal_apply_ne _ hEq, add_zero]
    have hAne : A j₁ ≠ A j₂ := fun h ↦ hEq (hinj h)
    have hid := (isPairwiseIndepEvents_iff_real hn).mp hℱ.2 (A j₁) (hmem j₁) (A j₂) (hmem j₂) hAne
    rw [hid, mul_assoc]

private lemma dotProduct_transpose_mul_eventIncidenceMatrix {n t : ℕ} (hn : 0 < n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsIntersectingIndepFamily n ℱ)
    (A : Fin t → Finset (Fin n)) (hinj : Function.Injective A) (hmem : ∀ j, A j ∈ ℱ)
    (x : Fin t → ℝ) :
    star x ⬝ᵥ ((eventIncidenceMatrix A)ᵀ * eventIncidenceMatrix A) *ᵥ x =
      (n : ℝ)⁻¹ * (∑ j : Fin t, (#(A j) : ℝ) * x j) ^ 2 +
        ∑ j : Fin t, (#(A j) : ℝ) * (1 - (n : ℝ)⁻¹ * (#(A j) : ℝ)) * x j ^ 2 := by
  let u : Fin t → ℝ := fun j ↦ (#(A j) : ℝ)
  let d : Fin t → ℝ := fun j ↦ (#(A j) : ℝ) * (1 - (n : ℝ)⁻¹ * (#(A j) : ℝ))
  have hgram : (eventIncidenceMatrix A)ᵀ * eventIncidenceMatrix A =
      (n : ℝ)⁻¹ • Matrix.vecMulVec u u + Matrix.diagonal d :=
    transpose_mul_eventIncidenceMatrix hn hℱ A hinj hmem
  rw [hgram, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : star x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (∑ j : Fin t, u j * x j) ^ 2 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
    calc
      ∑ i : Fin t, x i * ∑ j : Fin t, u i * u j * x j
          = ∑ i : Fin t, (u i * x i) * ∑ j : Fin t, u j * x j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin t, u i * x i) * ∑ j : Fin t, u j * x j := (Finset.sum_mul _ _ _).symm
  have h2 : star x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = ∑ j : Fin t, d j * x j ^ 2 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]

/-- Positive definiteness of `Bᵀ * B` for an injective intersecting pairwise independent family
on `Fin n` (`0 < n`). -/
theorem posDef_transpose_mul_eventIncidenceMatrix {n t : ℕ} (hn : 0 < n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsIntersectingIndepFamily n ℱ)
    (A : Fin t → Finset (Fin n)) (hinj : Function.Injective A) (hmem : ∀ j, A j ∈ ℱ) :
    ((eventIncidenceMatrix A)ᵀ * eventIncidenceMatrix A).PosDef := by
  have hHerm : ((eventIncidenceMatrix A)ᵀ * eventIncidenceMatrix A).IsHermitian := by
    ext j₁ j₂
    simp [Matrix.mul_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [dotProduct_transpose_mul_eventIncidenceMatrix hn hℱ A hinj hmem x]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_inv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hu_pos : ∀ j, (0 : ℝ) < #(A j) := fun j ↦
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hℱ.nonempty_of_mem (hmem j)))
  have hd_nonneg : ∀ j, 0 ≤ (#(A j) : ℝ) * (1 - (n : ℝ)⁻¹ * (#(A j) : ℝ)) := fun j ↦ by
    have hcard : (#(A j) : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ (A j)).trans (Fintype.card_fin n).le
    have hmul : (n : ℝ)⁻¹ * (#(A j) : ℝ) ≤ 1 := by
      calc
        (n : ℝ)⁻¹ * (#(A j) : ℝ) ≤ (n : ℝ)⁻¹ * n :=
          mul_le_mul_of_nonneg_left hcard hn_inv_pos.le
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'
    exact mul_nonneg (hu_pos j).le (sub_nonneg.mpr hmul)
  have hd_pos : ∀ {j}, A j ≠ Finset.univ →
      0 < (#(A j) : ℝ) * (1 - (n : ℝ)⁻¹ * (#(A j) : ℝ)) := fun {j} hne ↦ by
    have hlt : (#(A j) : ℝ) < n := by
      have hsub := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      simpa [Fintype.card_fin] using (Nat.cast_lt (α := ℝ)).mpr hsub
    have hmul : (n : ℝ)⁻¹ * (#(A j) : ℝ) < 1 := by
      calc
        (n : ℝ)⁻¹ * (#(A j) : ℝ) < (n : ℝ)⁻¹ * n := mul_lt_mul_of_pos_left hlt hn_inv_pos
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'
    exact mul_pos (hu_pos j) (sub_pos.mpr hmul)
  have ht1 : 0 ≤ (n : ℝ)⁻¹ * (∑ j : Fin t, (#(A j) : ℝ) * x j) ^ 2 :=
    mul_nonneg hn_inv_pos.le (sq_nonneg _)
  have ht2 : 0 ≤ ∑ j : Fin t, (#(A j) : ℝ) * (1 - (n : ℝ)⁻¹ * (#(A j) : ℝ)) * x j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd_nonneg j) (sq_nonneg _)
  by_contra hle
  rw [not_lt] at hle
  have ht1_zero : (n : ℝ)⁻¹ * (∑ j : Fin t, (#(A j) : ℝ) * x j) ^ 2 = 0 := by linarith
  have ht2_zero :
      ∑ j : Fin t, (#(A j) : ℝ) * (1 - (n : ℝ)⁻¹ * (#(A j) : ℝ)) * x j ^ 2 = 0 := by linarith
  have hsum_zero : ∑ j : Fin t, (#(A j) : ℝ) * x j = 0 := by
    have hsq0 : (∑ j : Fin t, (#(A j) : ℝ) * x j) ^ 2 = 0 :=
      (mul_eq_zero.mp ht1_zero).resolve_left hn_inv_pos.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hterm_zero :
      ∀ j ∈ Finset.univ,
        (#(A j) : ℝ) * (1 - (n : ℝ)⁻¹ * (#(A j) : ℝ)) * x j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hd_nonneg j) (sq_nonneg _)).mp
      ht2_zero
  have hx_ne_univ : ∀ {j}, A j ≠ Finset.univ → x j = 0 := fun {j} hne ↦ by
    have hj0 := hterm_zero j (Finset.mem_univ j)
    have hxsq : x j ^ 2 = 0 := (mul_eq_zero.mp hj0).resolve_left (hd_pos hne).ne'
    exact sq_eq_zero_iff.mp hxsq
  apply hx
  ext k
  by_cases hAk : A k = Finset.univ
  · have hother : ∀ j ∈ Finset.univ, j ≠ k → (#(A j) : ℝ) * x j = 0 := fun j _ hjk ↦ by
      have hne_u : A j ≠ Finset.univ := fun heq ↦ hjk (hinj (heq.trans hAk.symm))
      simp [hx_ne_univ hne_u]
    have hsingle : (#(A k) : ℝ) * x k = 0 := by
      rwa [Finset.sum_eq_single k hother (fun hk_nmem ↦ absurd (Finset.mem_univ k) hk_nmem)] at
        hsum_zero
    exact (mul_eq_zero.mp hsingle).resolve_left (hu_pos k).ne'
  · exact hx_ne_univ hAk

/-- Upper bound `g(n) ≤ n` for every positive integer `n`. -/
theorem maxIntersectingIndepCount_le {n : ℕ} (hn : 0 < n) :
    maxIntersectingIndepCount n ≤ n := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIntersectingIndepFamily_card_eq n
  let t := maxIntersectingIndepCount n
  let e : Fin t ≃ ℱ := (Fintype.equivFinOfCardEq (by simp [t, hcard])).symm
  let A : Fin t → Finset (Fin n) := fun j ↦ (e j).1
  have hinj : Function.Injective A := Subtype.val_injective.comp e.injective
  have hpos := posDef_transpose_mul_eventIncidenceMatrix hn hℱ A hinj (fun j ↦ (e j).2)
  have hrank_eq : ((eventIncidenceMatrix A)ᵀ * eventIncidenceMatrix A).rank = t := by
    simpa [Fintype.card_fin] using Matrix.rank_of_isUnit _ hpos.isUnit
  have hrank_le : ((eventIncidenceMatrix A)ᵀ * eventIncidenceMatrix A).rank ≤
      (eventIncidenceMatrix A).rank := Matrix.rank_mul_le_right _ _
  have hrank_n : (eventIncidenceMatrix A).rank ≤ n := by
    simpa [Fintype.card_fin] using (eventIncidenceMatrix A).rank_le_card_height
  omega

end IncidenceMatrixUpperBound

section HadamardEquality

/-- Given an order-`4 * m` integer Hadamard matrix (`0 < m`), constructs `4 * m - 1` subsets
`C_0, ..., C_{4m-2}` of `Fin (4 * m)` each of cardinality `2 * m` and pairwise intersecting in `m`
elements. -/
theorem exists_hadamard_equicard_family {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ} (hH : H.IsHadamard) :
    ∃ C : Fin (4 * m - 1) → Finset (Fin (4 * m)),
      Function.Injective C ∧ (∀ i, #(C i) = 2 * m) ∧
        (∀ {i₁ i₂ : Fin (4 * m - 1)}, i₁ ≠ i₂ → #(C i₁ ∩ C i₂) = m) ∧
        (∀ i, C i ≠ Finset.univ) := by
  let Hn := Matrix.normalizeHadamard (by omega : 0 < 4 * m) H
  have hHn : Hn.IsNormalizedHadamard :=
    hH.isNormalizedHadamard_normalizeHadamard (by omega)
  let emb : Fin (4 * m - 1) ↪ Fin (4 * m) :=
    ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
  let lastPt : Fin (4 * m) := ⟨4 * m - 1, by omega⟩
  have hlast_notMem : ∀ S : Finset (Fin (4 * m - 1)), lastPt ∉ S.map emb := by
    intro S hmem
    rcases Finset.mem_map.mp hmem with ⟨x, -, hx⟩
    have hv := congrArg Fin.val hx
    simp only [emb, Function.Embedding.coeFn_mk, Fin.val_castLE, lastPt] at hv
    omega
  let C : Fin (4 * m - 1) → Finset (Fin (4 * m)) := fun i ↦
    insert lastPt ((Matrix.hadamardCoreBlock Hn i).map emb)
  have hC_card : ∀ i, #(C i) = 2 * m := fun i ↦ by
    dsimp only [C]
    rw [Finset.card_insert_of_notMem (hlast_notMem _), Finset.card_map,
      hHn.card_hadamardCoreBlock hm i]
    omega
  have hC_inter : ∀ {i₁ i₂ : Fin (4 * m - 1)}, i₁ ≠ i₂ → #(C i₁ ∩ C i₂) = m := by
    intro i₁ i₂ hne
    have hinter_eq : C i₁ ∩ C i₂ = insert lastPt
        ((Matrix.hadamardCoreBlock Hn i₁ ∩ Matrix.hadamardCoreBlock Hn i₂).map emb) := by
      dsimp only [C]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro ⟨rfl | ⟨a, ha, hax⟩, h2⟩
        · exact Or.inl rfl
        · rcases h2 with heq | ⟨b, hb, hbx⟩
          · exact Or.inl heq
          · have hab : a = b := emb.injective (hax.trans hbx.symm)
            exact Or.inr ⟨a, ⟨ha, hab ▸ hb⟩, hax⟩
      · rintro (rfl | ⟨a, ⟨ha, hb⟩, rfl⟩)
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr ⟨a, ha, rfl⟩, Or.inr ⟨a, hb, rfl⟩⟩
    rw [hinter_eq, Finset.card_insert_of_notMem (hlast_notMem _), Finset.card_map,
      hHn.card_inter_hadamardCoreBlock hm hne]
    omega
  have hC_inj : Function.Injective C := by
    intro i₁ i₂ heq
    by_contra hne
    have hc := hC_inter hne
    rw [heq, Finset.inter_self, hC_card i₂] at hc
    omega
  have hC_ne_univ : ∀ i, C i ≠ Finset.univ := fun i heq ↦ by
    have hc := hC_card i
    rw [heq, Finset.card_univ, Fintype.card_fin] at hc
    omega
  exact ⟨C, hC_inj, hC_card, hC_inter, hC_ne_univ⟩

private lemma isIntersectingIndepFamily_hadamard_four_mul {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ} (hH : H.IsHadamard) :
    4 * m ≤ maxIntersectingIndepCount (4 * m) := by
  obtain ⟨C, hC_inj, hC_card, hC_inter, hC_ne_univ⟩ := exists_hadamard_equicard_family hm hH
  let ℱ₀ : Finset (Finset (Fin (4 * m))) := insert Finset.univ (Finset.univ.image C)
  have hℱ₀_card : #ℱ₀ = 4 * m := by
    have huniv_notMem : Finset.univ ∉ (Finset.univ : Finset (Fin (4 * m - 1))).image C := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
      exact hC_ne_univ i hi
    dsimp only [ℱ₀]
    rw [Finset.card_insert_of_notMem huniv_notMem,
      Finset.card_image_of_injective _ hC_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have hinter : (ℱ₀ : Set (Finset (Fin (4 * m)))).Intersecting := by
    rw [intersecting_iff_nonempty_inter]
    intro A hA B hB
    simp only [ℱ₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    rcases hA with rfl | ⟨i₁, rfl⟩ <;> rcases hB with rfl | ⟨i₂, rfl⟩
    · exact ⟨⟨0, by omega⟩, by simp⟩
    · exact Finset.card_pos.mp (by rw [Finset.univ_inter, hC_card]; omega)
    · exact Finset.card_pos.mp (by rw [Finset.inter_univ, hC_card]; omega)
    · rcases eq_or_ne i₁ i₂ with rfl | hne
      · exact Finset.card_pos.mp (by rw [Finset.inter_self, hC_card]; omega)
      · exact Finset.card_pos.mp (by rw [hC_inter hne]; exact hm)
  have hindep : IsPairwiseIndepEvents (4 * m) ℱ₀ := by
    rw [isPairwiseIndepEvents_iff]
    intro A hA B hB hne
    simp only [ℱ₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    rcases hA with rfl | ⟨i₁, rfl⟩ <;> rcases hB with rfl | ⟨i₂, rfl⟩
    · exact absurd rfl hne
    · simp [Fintype.card_fin, mul_comm]
    · simp [Fintype.card_fin, mul_comm]
    · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg C h)
      rw [hC_inter hi, hC_card i₁, hC_card i₂]
      ring
  have hle := card_le_maxIntersectingIndepCount ⟨hinter, hindep⟩
  rwa [hℱ₀_card] at hle

private lemma one_le_maxIntersectingIndepCount_one : 1 ≤ maxIntersectingIndepCount 1 := by
  let ℱ₀ : Finset (Finset (Fin 1)) := {Finset.univ}
  have hinter : (ℱ₀ : Set (Finset (Fin 1))).Intersecting := by
    rw [intersecting_iff_nonempty_inter]
    intro A hA B hB
    rw [Finset.mem_singleton] at hA hB
    subst hA; subst hB
    exact ⟨0, by simp⟩
  have hindep : IsPairwiseIndepEvents 1 ℱ₀ := fun A hA B hB hne ↦ by
    rw [Finset.mem_singleton] at hA hB
    exact absurd (hA.trans hB.symm) hne
  have hle := card_le_maxIntersectingIndepCount ⟨hinter, hindep⟩
  simpa [ℱ₀] using hle

/-- Equality `g(n) = n` whenever `0 < n` and there exists an `n × n` integer Hadamard matrix. -/
theorem maxIntersectingIndepCount_eq_of_isHadamard {n : ℕ} (hn : 0 < n)
    (hH : ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) :
    maxIntersectingIndepCount n = n := by
  apply le_antisymm (maxIntersectingIndepCount_le hn)
  obtain ⟨H, hH⟩ := hH
  rcases Matrix.eq_one_or_eq_two_or_four_dvd hn hH with rfl | rfl | ⟨m, rfl⟩
  · exact one_le_maxIntersectingIndepCount_one
  · rw [maxIntersectingIndepCount_of_prime Nat.prime_two]
  · exact isIntersectingIndepFamily_hadamard_four_mul (by omega) hH

/-- Upper bound `g(n) ≤ n` for all `n > 0`, with equality if a Hadamard matrix of order `n`
exists. -/
theorem maxIntersectingIndepCount_le_and_eq_of_isHadamard {n : ℕ} (hn : 0 < n) :
    maxIntersectingIndepCount n ≤ n ∧
      ((∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) → maxIntersectingIndepCount n = n) :=
  ⟨maxIntersectingIndepCount_le hn, maxIntersectingIndepCount_eq_of_isHadamard hn⟩

/-- Upper bound `f(n) ≤ n + 1` for every positive integer `n`. -/
theorem maxPairwiseIndepCount_le {n : ℕ} (hn : 0 < n) :
    maxPairwiseIndepCount n ≤ n + 1 := by
  rw [maxPairwiseIndepCount_eq_maxIntersectingIndepCount_add_one]
  exact Nat.add_le_add_right (maxIntersectingIndepCount_le hn) 1

/-- Equality `f(n) = n + 1` whenever `0 < n` and there exists an `n × n` integer Hadamard
matrix. -/
theorem maxPairwiseIndepCount_eq_of_isHadamard {n : ℕ} (hn : 0 < n)
    (hH : ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) :
    maxPairwiseIndepCount n = n + 1 := by
  rw [maxPairwiseIndepCount_eq_maxIntersectingIndepCount_add_one,
    maxIntersectingIndepCount_eq_of_isHadamard hn hH]

/-- Upper bound `f(n) ≤ n + 1` for all `n > 0`, with equality if a Hadamard matrix of order `n`
exists. -/
theorem maxPairwiseIndepCount_le_and_eq_of_isHadamard {n : ℕ} (hn : 0 < n) :
    maxPairwiseIndepCount n ≤ n + 1 ∧
      ((∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) → maxPairwiseIndepCount n = n + 1) :=
  ⟨maxPairwiseIndepCount_le hn, maxPairwiseIndepCount_eq_of_isHadamard hn⟩

end HadamardEquality

end ProbabilityTheory

end Papers.arxiv_2405_02577
