module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihyun Lee, Kyungyong Lee, "An unexpected
   property of $\mathbf{g}$-vectors for rank 3 mutation-cyclic quivers", arXiv:2409.00599,
   https://arxiv.org/abs/2409.00599. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_00599/README.md.
-/

public import Papers.arxiv_2409_00599.MutationCyclic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Regime Structural Induction for Rank-3 Mutation-Cyclic Quivers

This module proves the core two-regime induction (`regime1_or_regime2`) underlying Lee–Lee
(`arXiv:2409.00599`, Section 3–4). For any skew-symmetric mutation-cyclic `3 × 3` exchange matrix
`B₀`, initial mutation vertex `i₀`, and reduced word `u` starting with `i₀`:

1. **Regime 1 (`inNeighbor B₀ i₀ ∉ u`)**: `u` alternates in `{i₀, outNeighbor B₀ i₀}`, ending at
   `p` with partner `q`, and `(gMatrix B₀ u)ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ u` equals
   `aMatrixAtWord B₀ (u ++ [q])` (never `aMatrixAtWord B₀ u` unless by numerical coincidence).
2. **Transition and Regime 2 (`inNeighbor B₀ i₀ ∈ u`)**: Writing `u = u' ++ [m]` (`u' ≠ []`),
   `(gMatrix B₀ (u' ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (u' ++ [m])` equals
   `aMatrixAtWord B₀ u'`, together with opposite `c`-vector signs off `m`, sign matching
   `-cVectorSign ((ySeedAtWord B₀ (u' ++ [m])).cMatrix x) * TauCeti.matrixAtWord B₀ (u' ++ [m]) m x`
   positive, and entrywise dominance `|c_m j| ≤ |c_x j|` whenever `c_x` and `c_m` have opposite
   signs.

## Main declarations

- `regime1Invariant`: invariant preserved throughout Regime 1 (`inNeighbor B₀ i₀ ∉ u`).
- `regime2At`: invariant preserved throughout Regime 2 (`inNeighbor B₀ i₀ ∈ u`).
- `regime1_or_regime2`: complete two-regime dichotomy proved by induction along any reduced word
  starting with `i₀`.
- `regime1Invariant_mem`, `regime1Invariant_mul_eq`, `regime2At_mul_eq`, `regime2At_pos_edge`.

## Source correspondence

- `rank3_g_vec.tex` (`arXiv:2409.00599`):
  - Repaired induction underlying `sub4.1`, `sub4.2`, `thm-rank3`, and `cor-rank3`:
    `regime1Invariant`, `regime2At`, `regime1_or_regime2`.
-/

public section

namespace Papers.arxiv_2409_00599

open Matrix TauCeti ClusterAlgebra

/-! ### 1. Sign-Coherence Helpers and Single-Entry `G`-Matrix Step -/

section Helpers

private theorem fin3_cases' (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega

private theorem fin3_eq_of_ne {a b c x : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hxa : x ≠ a) (hxc : x ≠ c) : x = b := by omega

private theorem exists_third_fin3 {m k : Fin 3} (hkm : k ≠ m) :
    ∃ v : Fin 3, v ≠ m ∧ v ≠ k := by
  rcases fin3_cases' m with rfl | rfl | rfl <;> rcases fin3_cases' k with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hkm
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩

private theorem matrix_one_row_eq_single {I : Type*} [DecidableEq I] (i : I) :
    (1 : Matrix I I ℤ) i = Pi.single i 1 := by
  ext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

private theorem cVector_eq_sign_mul_abs {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (w : List (Fin 3)) (x j : Fin 3) :
    (ySeedAtWord B₀ w).cMatrix x j =
      cVectorSign ((ySeedAtWord B₀ w).cMatrix x) * |(ySeedAtWord B₀ w).cMatrix x j| := by
  have hnn := signRectifiedCVector_nonneg hB₀.isSkewSymmetrizer_one w x j
  rw [signRectifiedCVector_apply] at hnn
  rcases cVectorSign_eq_one_or_neg_one ((ySeedAtWord B₀ w).cMatrix x) with hs | hs
  · rw [hs, one_mul] at hnn ⊢
    exact (abs_of_nonneg hnn).symm
  · rw [hs] at hnn ⊢
    have hle : (ySeedAtWord B₀ w).cMatrix x j ≤ 0 := by linarith
    rw [abs_of_nonpos hle]; ring

private theorem cVectorSign_eq_of_mul_nonneg {c : Fin 3 → ℤ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hnn : ∀ j : Fin 3, 0 ≤ ε * c j) (hne : c ≠ 0) :
    cVectorSign c = ε := by
  have hex : ∃ j₀ : Fin 3, c j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  rcases hε with rfl | rfl
  · rw [cVectorSign_eq_one_iff]
    have h0 := hnn j₀
    exact ⟨j₀, by omega⟩
  · rw [cVectorSign_eq_neg_one_iff]
    intro j
    have h0 := hnn j
    omega

private theorem step_dom_and_sign_int (εm εk a b w : ℤ)
    (hεm : εm = 1 ∨ εm = -1) (hεk : εk = 1 ∨ εk = -1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 2 ≤ w) (hle : εk = -εm → a ≤ b) :
    b ≤ |εm * a + w * (εk * b)| ∧ 0 ≤ εk * (εm * a + w * (εk * b)) := by
  have h1 : εk * (εm * a + w * (εk * b)) = (εk * εm) * a + w * b := by
    rcases hεk with rfl | rfl <;> ring
  have hnn : 0 ≤ εk * (εm * a + w * (εk * b)) := by
    rw [h1]
    rcases hεm with rfl | rfl <;> rcases hεk with rfl | rfl
    · nlinarith
    · have := hle (by ring); nlinarith
    · have := hle (by ring); nlinarith
    · nlinarith
  have hle_b : b ≤ εk * (εm * a + w * (εk * b)) := by
    rw [h1]
    rcases hεm with rfl | rfl <;> rcases hεk with rfl | rfl
    · nlinarith
    · have := hle (by ring); nlinarith
    · have := hle (by ring); nlinarith
    · nlinarith
  have habs : |εm * a + w * (εk * b)| = εk * (εm * a + w * (εk * b)) := by
    rcases hεk with rfl | rfl
    · simp only [one_mul] at hnn ⊢
      exact abs_of_nonneg hnn
    · have hle0 : εm * a + w * (-1 * b) ≤ 0 := by linarith
      rw [abs_of_nonpos hle0]; ring
  exact ⟨habs ▸ hle_b, hnn⟩

private theorem isReducedWord_prefix {I : Type*} {w : List I} {a : I}
    (h : IsReducedWord (w ++ [a])) : IsReducedWord w := by
  rw [isReducedWord_iff] at h ⊢
  exact List.IsChain.prefix h (List.prefix_append w [a])

private theorem isReducedWord_last_ne {I : Type*} {w : List I} {p m : I}
    (hred : IsReducedWord (w ++ [m])) (hlast : w.getLast? = some p) : m ≠ p := by
  rw [isReducedWord_iff] at hred
  induction w using List.reverseRecOn with
  | nil => simp at hlast
  | append_singleton u k _ =>
    rw [List.getLast?_concat] at hlast
    cases hlast
    rw [List.append_assoc, List.singleton_append] at hred
    have hsub := hred.suffix (List.suffix_append u [p, m])
    rw [List.isChain_cons_cons] at hsub
    exact hsub.1.symm

private theorem gMatrix_step_singleEntry {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀) (w : List (Fin 3))
    {p m : Fin 3} (hpm : p ≠ m)
    (hpos : 0 < -cVectorSign ((ySeedAtWord B₀ w).cMatrix m) *
      TauCeti.matrixAtWord B₀ w p m) :
    gMatrix B₀ (w ++ [m]) =
      gMatrix B₀ w * dMatrix (pseudoCartanCompanion (TauCeti.matrixAtWord B₀ w)) p m := by
  have hB : IsSkewSymmetric (TauCeti.matrixAtWord B₀ w) := hB₀.matrixAtWord w
  have hc : IsOrientedThreeCycle (TauCeti.matrixAtWord B₀ w) :=
    hB.isOrientedThreeCycle_of_isMutationCyclic (hmc.matrixAtWord w)
  set ε := cVectorSign ((ySeedAtWord B₀ w).cMatrix m)
  have hε : ε = 1 ∨ ε = -1 := cVectorSign_eq_one_or_neg_one _
  have hother : ∀ r : Fin 3, r ≠ p → r ≠ m → (-ε * TauCeti.matrixAtWord B₀ w r m) ≤ 0 := by
    intro r hrp hrm
    have hopp := hB.threeCycle_col_opposite_signs hc hrp.symm hrm hpm.symm
    have hmul : (-ε * TauCeti.matrixAtWord B₀ w p m) *
        (-ε * TauCeti.matrixAtWord B₀ w r m) < 0 := by
      have h1 : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
      nlinarith [hopp.1]
    nlinarith [hpos]
  rw [gMatrix_append_singleton_eq_paper hB₀.isSkewSymmetrizer_one w m,
    gStepMat_eq_singleEntryMat (hB.apply_self m) hother,
    dMatrix_eq_diagSignFlip_add_singleEntryMat _ hpm.symm,
    pseudoCartanCompanion_apply_of_ne _ hpm]
  have habs : (-ε * TauCeti.matrixAtWord B₀ w p m)⁺ = |TauCeti.matrixAtWord B₀ w p m| := by
    rw [posPart_eq_self.mpr hpos.le]
    rcases hε with hε1 | hε1
    · rw [hε1] at hpos ⊢
      have hn : TauCeti.matrixAtWord B₀ w p m < 0 := by omega
      rw [abs_of_neg hn]; ring
    · rw [hε1] at hpos ⊢
      have hp : 0 < TauCeti.matrixAtWord B₀ w p m := by omega
      rw [abs_of_pos hp]; ring
  rw [habs]

private theorem dMatrix_pseudoCartan_eq_of_abs {B₁ B₂ : Matrix (Fin 3) (Fin 3) ℤ}
    {p m : Fin 3} (habs : |B₁ p m| = |B₂ p m|) (hpm : p ≠ m) :
    dMatrix (pseudoCartanCompanion B₁) p m = dMatrix (pseudoCartanCompanion B₂) p m := by
  rw [dMatrix_eq_diagSignFlip_add_singleEntryMat _ hpm.symm,
    dMatrix_eq_diagSignFlip_add_singleEntryMat _ hpm.symm,
    pseudoCartanCompanion_apply_of_ne _ hpm, pseudoCartanCompanion_apply_of_ne _ hpm, habs]

end Helpers

/-! ### 2. Regime 1, Transition into `inNeighbor`, and Regime 2 Induction -/

section TwoRegimes

/-- Regime 1 invariant preserved along alternating mutation sequences `w` in
`{i₀, outNeighbor B₀ i₀}` that have not yet visited `inNeighbor B₀ i₀`. -/
def regime1Invariant (B₀ : Matrix (Fin 3) (Fin 3) ℤ) (i₀ : Fin 3)
    (w : List (Fin 3)) (p : Fin 3) : Prop :=
  let q := if p = i₀ then outNeighbor B₀ i₀ else i₀
  let k_in := inNeighbor B₀ i₀
  (p = i₀ ∨ p = outNeighbor B₀ i₀) ∧
    (gMatrix B₀ w)ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ w = aMatrixAtWord B₀ (w ++ [q]) ∧
    0 < TauCeti.matrixAtWord B₀ w q p ∧
    0 < TauCeti.matrixAtWord B₀ w p k_in ∧
    0 < TauCeti.matrixAtWord B₀ w k_in q ∧
    cVectorSign ((ySeedAtWord B₀ w).cMatrix p) = -1 ∧
    cVectorSign ((ySeedAtWord B₀ w).cMatrix q) = 1 ∧
    cVectorSign ((ySeedAtWord B₀ w).cMatrix k_in) = 1 ∧
    (ySeedAtWord B₀ w).cMatrix k_in = Pi.single k_in 1 ∧
    (ySeedAtWord B₀ w).cMatrix p k_in = 0 ∧
    (ySeedAtWord B₀ w).cMatrix q k_in = 0 ∧
    ∀ j : Fin 3, -(ySeedAtWord B₀ w).cMatrix p j ≤ (ySeedAtWord B₀ w).cMatrix q j

private theorem regime1_base {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀) (i₀ : Fin 3) :
    regime1Invariant B₀ i₀ [i₀] i₀ := by
  have hc0 := hB₀.isOrientedThreeCycle_of_isMutationCyclic hmc
  have hnb := hB₀.threeCycle_neighbors hc0 i₀
  set k_out := outNeighbor B₀ i₀
  set k_in := inNeighbor B₀ i₀
  have h01_ne : k_out ≠ i₀ := hnb.1.symm
  have h02_ne : k_in ≠ i₀ := hnb.2.2.1
  have h12_ne : k_out ≠ k_in := hnb.2.1
  have hB_symm : B₀ k_out i₀ = -B₀ i₀ k_out := hB₀.apply_symm i₀ k_out
  have hB1 : IsSkewSymmetric (TauCeti.matrixAtWord B₀ [i₀]) := hB₀.matrixAtWord [i₀]
  have hc1 : IsOrientedThreeCycle (TauCeti.matrixAtWord B₀ [i₀]) :=
    hB1.isOrientedThreeCycle_of_isMutationCyclic (hmc.matrixAtWord [i₀])
  have hB1_out_i0 : 0 < TauCeti.matrixAtWord B₀ [i₀] k_out i₀ := by
    rw [TauCeti.matrixAtWord_singleton, squareMatrixMutation_apply_col, hB_symm]
    linarith [hnb.2.2.2.1]
  have hB1_i0_in : 0 < TauCeti.matrixAtWord B₀ [i₀] i₀ k_in := by
    rw [TauCeti.matrixAtWord_singleton, squareMatrixMutation_apply_row, hB₀.apply_symm k_in i₀]
    linarith [hnb.2.2.2.2.2]
  have hB1_in_out : 0 < TauCeti.matrixAtWord B₀ [i₀] k_in k_out := by
    have hopp := hB1.threeCycle_col_opposite_signs hc1 h02_ne.symm h12_ne.symm h01_ne
    have hB1_i0_out : TauCeti.matrixAtWord B₀ [i₀] i₀ k_out < 0 := by
      rw [hB1.apply_symm k_out i₀]; omega
    nlinarith [hopp.1]
  have hG1 : (gMatrix B₀ [i₀])ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ [i₀] =
      aMatrixAtWord B₀ [i₀, k_out] := by
    have hpos : 0 < -cVectorSign ((ySeedAtWord B₀ []).cMatrix i₀) *
        TauCeti.matrixAtWord B₀ [] k_out i₀ := by
      rw [ySeedAtWord_nil, initialYSeed_cMatrix, matrix_one_row_eq_single,
        cVectorSign_single_one, TauCeti.matrixAtWord_nil, hB_symm]
      linarith [hnb.2.2.2.1]
    have hg := gMatrix_step_singleEntry hB₀ hmc [] h01_ne hpos
    simp only [List.nil_append, gMatrix_nil, one_mul, TauCeti.matrixAtWord_nil] at hg
    have hd : dMatrix (pseudoCartanCompanion B₀) k_out i₀ =
        dMatrix (aMatrixAtWord B₀ [i₀]) k_out i₀ := by
      rw [hB₀.aMatrixAtWord_eq_pseudoCartanCompanion hmc [i₀]]
      refine dMatrix_pseudoCartan_eq_of_abs ?_ h01_ne
      rw [TauCeti.matrixAtWord_singleton, squareMatrixMutation_apply_col, abs_neg]
    rw [hg, hd, show ([i₀, k_out] : List (Fin 3)) = [i₀] ++ [k_out] from rfl,
      hB₀.aMatrixAtWord_append_singleton_eq_dMatrix [i₀] h01_ne.symm]
  have hC_i0 : (ySeedAtWord B₀ [i₀]).cMatrix i₀ = -Pi.single i₀ 1 := by
    ext j
    rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_cMatrix,
      initialYSeed_exchange, cMatrixMutation_apply_same, matrix_one_row_eq_single]
  have hC_out : (ySeedAtWord B₀ [i₀]).cMatrix k_out =
      Pi.single k_out 1 + B₀ i₀ k_out • Pi.single i₀ 1 := by
    ext j
    rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_cMatrix,
      initialYSeed_exchange, cMatrixMutation_apply_of_ne h01_ne, matrix_one_row_eq_single i₀,
      cVectorSign_single_one, one_mul, posPart_eq_self.mpr hnb.2.2.2.1.le,
      matrix_one_row_eq_single k_out]
    simp [Pi.single_apply]
  have hC_in : (ySeedAtWord B₀ [i₀]).cMatrix k_in = Pi.single k_in 1 := by
    ext j
    rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_cMatrix,
      initialYSeed_exchange, cMatrixMutation_apply_of_ne h02_ne, matrix_one_row_eq_single i₀,
      cVectorSign_single_one, one_mul,
      posPart_eq_zero.mpr (by rw [hB₀.apply_symm k_in i₀]; linarith [hnb.2.2.2.2.2]),
      zero_mul, add_zero, matrix_one_row_eq_single k_in]
  have hsign_i0 : cVectorSign ((ySeedAtWord B₀ [i₀]).cMatrix i₀) = -1 := by
    rw [hC_i0, cVectorSign_neg_single_one]
  have hsign_out : cVectorSign ((ySeedAtWord B₀ [i₀]).cMatrix k_out) = 1 := by
    rw [cVectorSign_eq_one_iff]
    refine ⟨k_out, ?_⟩
    rw [hC_out]
    simp [h01_ne]
  have hsign_in : cVectorSign ((ySeedAtWord B₀ [i₀]).cMatrix k_in) = 1 := by
    rw [hC_in, cVectorSign_single_one]
  refine ⟨Or.inl rfl, ?_⟩
  simp only [↓reduceIte]
  refine ⟨hG1, hB1_out_i0, hB1_i0_in, hB1_in_out, hsign_i0, hsign_out, hsign_in, hC_in, ?_, ?_, ?_⟩
  · rw [hC_i0, Pi.neg_apply, Pi.single_eq_of_ne h02_ne, neg_zero]
  · rw [hC_out, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h12_ne.symm,
      Pi.single_eq_of_ne h02_ne, smul_zero, add_zero]
  · intro j
    rw [hC_i0, hC_out]
    by_cases hji : j = i₀
    · subst hji; simp [h01_ne]; linarith [hnb.2.2.2.1]
    · by_cases hjq : j = k_out
      · subst hjq; simp [h01_ne]
      · simp [hji, hjq]

private theorem regime1_step {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀) {i₀ : Fin 3}
    {w : List (Fin 3)} {p : Fin 3} (hinv : regime1Invariant B₀ i₀ w p) :
    let q := if p = i₀ then outNeighbor B₀ i₀ else i₀
    regime1Invariant B₀ i₀ (w ++ [q]) q := by
  have hc0 := hB₀.isOrientedThreeCycle_of_isMutationCyclic hmc
  have hnb := hB₀.threeCycle_neighbors hc0 i₀
  dsimp only [regime1Invariant] at hinv
  rcases hinv with ⟨hp_mem, hG, hB_qp, hB_pk, hB_kq, hsign_p, hsign_q, hsign_k, hC_k, hCp_k,
    hCq_k, hle⟩
  set k_out := outNeighbor B₀ i₀
  set k_in := inNeighbor B₀ i₀
  set q := if p = i₀ then k_out else i₀
  have hpq : p ≠ q := by
    rcases hp_mem with rfl | rfl
    · simp [q, hnb.1]
    · simp [q, hnb.1.symm]
  have hpk : p ≠ k_in := by
    rcases hp_mem with rfl | rfl
    · exact hnb.2.2.1.symm
    · exact hnb.2.1
  have hqk : q ≠ k_in := by
    rcases hp_mem with rfl | rfl
    · simp [q, hnb.2.1]
    · simp [q, hnb.1.symm, hnb.2.2.1.symm]
  have hnew_q : (if q = i₀ then k_out else i₀) = p := by
    rcases hp_mem with rfl | rfl
    · simp [q, hnb.1.symm]
    · simp [q, hnb.1.symm]
  have hq_mem : q = i₀ ∨ q = k_out := by
    rcases hp_mem with rfl | rfl
    · exact Or.inr (by simp [q])
    · exact Or.inl (by simp [q, hnb.1.symm])
  have hBw : IsSkewSymmetric (TauCeti.matrixAtWord B₀ w) := hB₀.matrixAtWord w
  have hBwq : IsSkewSymmetric (TauCeti.matrixAtWord B₀ (w ++ [q])) := hB₀.matrixAtWord (w ++ [q])
  have hc_wq : IsOrientedThreeCycle (TauCeti.matrixAtWord B₀ (w ++ [q])) :=
    hBwq.isOrientedThreeCycle_of_isMutationCyclic (hmc.matrixAtWord (w ++ [q]))
  have hG' : (gMatrix B₀ (w ++ [q]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [q]) =
      aMatrixAtWord B₀ ((w ++ [q]) ++ [p]) := by
    have hpos : 0 < -cVectorSign ((ySeedAtWord B₀ w).cMatrix q) *
        TauCeti.matrixAtWord B₀ w p q := by
      rw [hsign_q, hBw.apply_symm q p]; linarith
    have hg := gMatrix_step_singleEntry hB₀ hmc w hpq hpos
    have hd : dMatrix (pseudoCartanCompanion (TauCeti.matrixAtWord B₀ w)) p q =
        dMatrix (aMatrixAtWord B₀ (w ++ [q])) p q := by
      rw [hB₀.aMatrixAtWord_eq_pseudoCartanCompanion hmc (w ++ [q])]
      refine dMatrix_pseudoCartan_eq_of_abs ?_ hpq
      rw [TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton,
        squareMatrixMutation_apply_col, abs_neg]
    calc
      (gMatrix B₀ (w ++ [q]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [q])
        = (dMatrix (aMatrixAtWord B₀ (w ++ [q])) p q)ᵀ *
            ((gMatrix B₀ w)ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ w) *
            dMatrix (aMatrixAtWord B₀ (w ++ [q])) p q := by
          rw [hg, hd, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (dMatrix (aMatrixAtWord B₀ (w ++ [q])) p q)ᵀ *
            aMatrixAtWord B₀ (w ++ [q]) * dMatrix (aMatrixAtWord B₀ (w ++ [q])) p q := by rw [hG]
      _ = aMatrixAtWord B₀ ((w ++ [q]) ++ [p]) :=
          (hB₀.aMatrixAtWord_append_singleton_eq_dMatrix (w ++ [q]) hpq.symm).symm
  have hB'_pq : 0 < TauCeti.matrixAtWord B₀ (w ++ [q]) p q := by
    rw [TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton,
      squareMatrixMutation_apply_col, hBw.apply_symm q p]
    linarith
  have hB'_qk : 0 < TauCeti.matrixAtWord B₀ (w ++ [q]) q k_in := by
    rw [TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton,
      squareMatrixMutation_apply_row, hBw.apply_symm k_in q]
    linarith
  have hB'_kp : 0 < TauCeti.matrixAtWord B₀ (w ++ [q]) k_in p := by
    have hopp := hBwq.threeCycle_col_opposite_signs hc_wq hqk hpk.symm hpq
    have hqn : TauCeti.matrixAtWord B₀ (w ++ [q]) q p < 0 := by
      rw [hBwq.apply_symm p q]; omega
    nlinarith [hopp.1]
  have hC'_q : (ySeedAtWord B₀ (w ++ [q])).cMatrix q = -(ySeedAtWord B₀ w).cMatrix q := by
    ext j
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same]
  have hsign'_q : cVectorSign ((ySeedAtWord B₀ (w ++ [q])).cMatrix q) = -1 := by
    rw [cVectorSign_cMatrix_append_singleton_same hB₀.isSkewSymmetrizer_one, hsign_q]
  have hC'_k : (ySeedAtWord B₀ (w ++ [q])).cMatrix k_in = Pi.single k_in 1 := by
    ext j
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
      cMatrixMutation_apply_of_ne hqk.symm, hsign_q, one_mul,
      posPart_eq_zero.mpr (by rw [hBw.apply_symm k_in q]; linarith), zero_mul, add_zero, hC_k]
  have hsign'_k : cVectorSign ((ySeedAtWord B₀ (w ++ [q])).cMatrix k_in) = 1 := by
    rw [hC'_k, cVectorSign_single_one]
  have hC'_p : ∀ j : Fin 3, (ySeedAtWord B₀ (w ++ [q])).cMatrix p j =
      (ySeedAtWord B₀ w).cMatrix p j +
        TauCeti.matrixAtWord B₀ w q p * (ySeedAtWord B₀ w).cMatrix q j := by
    intro j
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
      cMatrixMutation_apply_of_ne hpq, hsign_q, one_mul, posPart_eq_self.mpr hB_qp.le]
  have h2_qp : 2 ≤ TauCeti.matrixAtWord B₀ w q p := by
    have h2 := hB₀.two_le_abs_matrixAtWord hmc w hpq.symm
    rwa [abs_of_pos hB_qp] at h2
  have hCq_nn : ∀ j : Fin 3, 0 ≤ (ySeedAtWord B₀ w).cMatrix q j := by
    intro j
    have := cVector_eq_sign_mul_abs hB₀ w q j
    rw [hsign_q, one_mul] at this
    rw [this]
    exact abs_nonneg _
  have hle' : ∀ j : Fin 3, -(ySeedAtWord B₀ (w ++ [q])).cMatrix q j ≤
      (ySeedAtWord B₀ (w ++ [q])).cMatrix p j := by
    intro j
    rw [hC'_q, Pi.neg_apply, neg_neg, hC'_p j]
    have h1 : 2 * (ySeedAtWord B₀ w).cMatrix q j ≤
        TauCeti.matrixAtWord B₀ w q p * (ySeedAtWord B₀ w).cMatrix q j := by
      nlinarith [hCq_nn j, h2_qp]
    linarith [hle j, hCq_nn j]
  have hsign'_p : cVectorSign ((ySeedAtWord B₀ (w ++ [q])).cMatrix p) = 1 := by
    refine cVectorSign_eq_of_mul_nonneg (Or.inl rfl) (fun j ↦ ?_)
      (ySeedAtWord_cMatrix_ne_zero B₀ (w ++ [q]) p)
    rw [one_mul]
    have hq_le := hle' j
    rw [hC'_q, Pi.neg_apply, neg_neg] at hq_le
    linarith [hCq_nn j]
  refine ⟨hq_mem, ?_⟩
  rw [show (if q = i₀ then outNeighbor B₀ i₀ else i₀) = p from hnew_q]
  refine ⟨hG', hB'_pq, hB'_qk, hB'_kp, hsign'_q, hsign'_p, hsign'_k, hC'_k, ?_, ?_, hle'⟩
  · rw [hC'_q, Pi.neg_apply, hCq_k, neg_zero]
  · rw [hC'_p k_in, hCp_k, hCq_k]; ring

/-- Regime 2 invariant preserved once `inNeighbor B₀ i₀` has entered the reduced word `u ++ [m]`.
-/
def regime2At (B₀ : Matrix (Fin 3) (Fin 3) ℤ) (u : List (Fin 3)) (m : Fin 3) :
    Fin 3 → Prop := fun i₀ ↦
  (gMatrix B₀ (u ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (u ++ [m]) =
      aMatrixAtWord B₀ u ∧
    (∀ a b : Fin 3, a ≠ b → a ≠ m → b ≠ m →
      cVectorSign ((ySeedAtWord B₀ (u ++ [m])).cMatrix a) =
        -cVectorSign ((ySeedAtWord B₀ (u ++ [m])).cMatrix b)) ∧
    (∀ x : Fin 3, x ≠ m →
      0 < -cVectorSign ((ySeedAtWord B₀ (u ++ [m])).cMatrix x) *
        TauCeti.matrixAtWord B₀ (u ++ [m]) m x) ∧
    (∀ x : Fin 3, x ≠ m →
      cVectorSign ((ySeedAtWord B₀ (u ++ [m])).cMatrix x) =
        -cVectorSign ((ySeedAtWord B₀ (u ++ [m])).cMatrix m) →
      ∀ j : Fin 3, |(ySeedAtWord B₀ (u ++ [m])).cMatrix m j| ≤
        |(ySeedAtWord B₀ (u ++ [m])).cMatrix x j|)

private theorem regime1_to_regime2 {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀) {i₀ : Fin 3}
    {w : List (Fin 3)} {p : Fin 3} (hinv : regime1Invariant B₀ i₀ w p) :
    regime2At B₀ w (inNeighbor B₀ i₀) i₀ := by
  have hc0 := hB₀.isOrientedThreeCycle_of_isMutationCyclic hmc
  have hnb := hB₀.threeCycle_neighbors hc0 i₀
  dsimp only [regime1Invariant] at hinv
  rcases hinv with ⟨hp_mem, hG, hB_qp, hB_pk, hB_kq, hsign_p, hsign_q, hsign_k, hC_k, hCp_k,
    hCq_k, hle⟩
  set k_out := outNeighbor B₀ i₀
  set k_in := inNeighbor B₀ i₀
  set q := if p = i₀ then k_out else i₀
  have hpq : p ≠ q := by
    rcases hp_mem with rfl | rfl
    · simp [q, hnb.1]
    · simp [q, hnb.1.symm]
  have hpk : p ≠ k_in := by
    rcases hp_mem with rfl | rfl
    · exact hnb.2.2.1.symm
    · exact hnb.2.1
  have hqk : q ≠ k_in := by
    rcases hp_mem with rfl | rfl
    · simp [q, hnb.2.1]
    · simp [q, hnb.1.symm, hnb.2.2.1.symm]
  have hBw : IsSkewSymmetric (TauCeti.matrixAtWord B₀ w) := hB₀.matrixAtWord w
  have hG' : (gMatrix B₀ (w ++ [k_in]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [k_in]) =
      aMatrixAtWord B₀ w := by
    have hpos : 0 < -cVectorSign ((ySeedAtWord B₀ w).cMatrix k_in) *
        TauCeti.matrixAtWord B₀ w q k_in := by
      rw [hsign_k, hBw.apply_symm k_in q]; linarith
    have hg := gMatrix_step_singleEntry hB₀ hmc w hqk hpos
    have hd : dMatrix (pseudoCartanCompanion (TauCeti.matrixAtWord B₀ w)) q k_in =
        dMatrix (aMatrixAtWord B₀ (w ++ [q])) q k_in := by
      rw [hB₀.aMatrixAtWord_eq_pseudoCartanCompanion hmc (w ++ [q])]
      refine dMatrix_pseudoCartan_eq_of_abs ?_ hqk
      rw [TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton,
        squareMatrixMutation_apply_row, abs_neg]
    calc
      (gMatrix B₀ (w ++ [k_in]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w ++ [k_in])
        = (dMatrix (aMatrixAtWord B₀ (w ++ [q])) q k_in)ᵀ *
            ((gMatrix B₀ w)ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ w) *
            dMatrix (aMatrixAtWord B₀ (w ++ [q])) q k_in := by
          rw [hg, hd, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (dMatrix (aMatrixAtWord B₀ (w ++ [q])) q k_in)ᵀ *
            aMatrixAtWord B₀ (w ++ [q]) * dMatrix (aMatrixAtWord B₀ (w ++ [q])) q k_in := by rw [hG]
      _ = aMatrixAtWord B₀ ((w ++ [q]) ++ [q]) :=
          (hB₀.aMatrixAtWord_append_singleton_eq_dMatrix (w ++ [q]) hqk.symm).symm
      _ = aMatrixAtWord B₀ w := by
          rw [List.append_assoc, List.singleton_append]
          exact hB₀.aMatrixAtWord_append_pair_same w q
  have hC'_k : (ySeedAtWord B₀ (w ++ [k_in])).cMatrix k_in = -Pi.single k_in 1 := by
    ext j
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same,
      hC_k]
  have hsign'_k : cVectorSign ((ySeedAtWord B₀ (w ++ [k_in])).cMatrix k_in) = -1 := by
    rw [hC'_k, cVectorSign_neg_single_one]
  have hC'_p : (ySeedAtWord B₀ (w ++ [k_in])).cMatrix p = (ySeedAtWord B₀ w).cMatrix p := by
    ext j
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
      cMatrixMutation_apply_of_ne hpk, hsign_k, one_mul,
      posPart_eq_zero.mpr (by rw [hBw.apply_symm p k_in]; linarith), zero_mul, add_zero]
  have hsign'_p : cVectorSign ((ySeedAtWord B₀ (w ++ [k_in])).cMatrix p) = -1 := by
    rw [hC'_p, hsign_p]
  have hC'_q : ∀ j : Fin 3, (ySeedAtWord B₀ (w ++ [k_in])).cMatrix q j =
      (ySeedAtWord B₀ w).cMatrix q j +
        TauCeti.matrixAtWord B₀ w k_in q * (ySeedAtWord B₀ w).cMatrix k_in j := by
    intro j
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
      cMatrixMutation_apply_of_ne hqk, hsign_k, one_mul, posPart_eq_self.mpr hB_kq.le]
  have hCq_nn : ∀ j : Fin 3, 0 ≤ (ySeedAtWord B₀ w).cMatrix q j := by
    intro j
    have := cVector_eq_sign_mul_abs hB₀ w q j
    rw [hsign_q, one_mul] at this
    rw [this]; exact abs_nonneg _
  have hsign'_q : cVectorSign ((ySeedAtWord B₀ (w ++ [k_in])).cMatrix q) = 1 := by
    refine cVectorSign_eq_of_mul_nonneg (Or.inl rfl) (fun j ↦ ?_)
      (ySeedAtWord_cMatrix_ne_zero B₀ (w ++ [k_in]) q)
    rw [one_mul, hC'_q j, hC_k]
    have hnn := hCq_nn j
    by_cases hjk : j = k_in
    · subst hjk; simp; linarith
    · simp [hjk, hnn]
  have hopp_signs : ∀ a b : Fin 3, a ≠ b → a ≠ k_in → b ≠ k_in →
      cVectorSign ((ySeedAtWord B₀ (w ++ [k_in])).cMatrix a) =
        -cVectorSign ((ySeedAtWord B₀ (w ++ [k_in])).cMatrix b) := by
    intro a b hab hak hbk
    have ha : a = p ∨ a = q := by omega
    have hb : b = p ∨ b = q := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rw [hsign'_p, hsign'_q]
    · rw [hsign'_p, hsign'_q]; ring
    · exact absurd rfl hab
  have hpos_edge : ∀ x : Fin 3, x ≠ k_in →
      0 < -cVectorSign ((ySeedAtWord B₀ (w ++ [k_in])).cMatrix x) *
        TauCeti.matrixAtWord B₀ (w ++ [k_in]) k_in x := by
    intro x hxk
    have hx : x = p ∨ x = q := by omega
    rcases hx with hxp | hxq
    · rw [hxp, hsign'_p, TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton,
        squareMatrixMutation_apply_row, hBw.apply_symm p k_in]
      linarith
    · rw [hxq, hsign'_q, TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton,
        squareMatrixMutation_apply_row]
      linarith
  have hdom : ∀ x : Fin 3, x ≠ k_in →
      cVectorSign ((ySeedAtWord B₀ (w ++ [k_in])).cMatrix x) =
        -cVectorSign ((ySeedAtWord B₀ (w ++ [k_in])).cMatrix k_in) →
      ∀ j : Fin 3, |(ySeedAtWord B₀ (w ++ [k_in])).cMatrix k_in j| ≤
        |(ySeedAtWord B₀ (w ++ [k_in])).cMatrix x j| := by
    intro x hxk hxs j
    have hx : x = p ∨ x = q := by omega
    rcases hx with hxp | hxq
    · rw [hxp, hsign'_p, hsign'_k] at hxs; omega
    · rw [hxq, hC'_k, Pi.neg_apply, abs_neg, hC'_q j, hC_k]
      have h2_kq : 2 ≤ TauCeti.matrixAtWord B₀ w k_in q := by
        have h2 := hB₀.two_le_abs_matrixAtWord hmc w hqk.symm
        rwa [abs_of_pos hB_kq] at h2
      by_cases hjk : j = k_in
      · subst hjk
        simp only [Pi.single_eq_same, abs_one, hCq_k, zero_add, mul_one]
        rw [abs_of_pos hB_kq]; omega
      · simp [Pi.single_eq_of_ne hjk]
  exact ⟨hG', hopp_signs, hpos_edge, hdom⟩

private theorem regime2_step {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀) {i₀ : Fin 3}
    {u : List (Fin 3)} {m k : Fin 3} (hinv : regime2At B₀ u m i₀) (hkm : k ≠ m) :
    regime2At B₀ (u ++ [m]) k i₀ := by
  rcases hinv with ⟨hG, hopp, hpos_edge, hdom⟩
  set w' := u ++ [m]
  obtain ⟨v, hvm, hvk⟩ := exists_third_fin3 hkm
  have hBw' : IsSkewSymmetric (TauCeti.matrixAtWord B₀ w') := hB₀.matrixAtWord w'
  have hc' : IsOrientedThreeCycle (TauCeti.matrixAtWord B₀ w') :=
    hBw'.isOrientedThreeCycle_of_isMutationCyclic (hmc.matrixAtWord w')
  have hpos_mk := hpos_edge k hkm
  have hG' : (gMatrix B₀ (w' ++ [k]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w' ++ [k]) =
      aMatrixAtWord B₀ w' := by
    have hg := gMatrix_step_singleEntry hB₀ hmc w' hkm.symm hpos_mk
    have hd : dMatrix (pseudoCartanCompanion (TauCeti.matrixAtWord B₀ w')) m k =
        dMatrix (aMatrixAtWord B₀ u) m k := by
      rw [hB₀.aMatrixAtWord_eq_pseudoCartanCompanion hmc u]
      refine dMatrix_pseudoCartan_eq_of_abs ?_ hkm.symm
      rw [show w' = u ++ [m] from rfl, TauCeti.matrixAtWord_append,
        TauCeti.matrixAtWord_singleton, squareMatrixMutation_apply_row, abs_neg]
    calc
      (gMatrix B₀ (w' ++ [k]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (w' ++ [k])
        = (dMatrix (aMatrixAtWord B₀ u) m k)ᵀ *
            ((gMatrix B₀ w')ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ w') *
            dMatrix (aMatrixAtWord B₀ u) m k := by
          rw [hg, hd, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (dMatrix (aMatrixAtWord B₀ u) m k)ᵀ * aMatrixAtWord B₀ u *
            dMatrix (aMatrixAtWord B₀ u) m k := by rw [hG]
      _ = aMatrixAtWord B₀ w' :=
          (hB₀.aMatrixAtWord_append_singleton_eq_dMatrix u hkm).symm
  have hsign_k_neg : cVectorSign ((ySeedAtWord B₀ (w' ++ [k])).cMatrix k) =
      -cVectorSign ((ySeedAtWord B₀ w').cMatrix k) :=
    cVectorSign_cMatrix_append_singleton_same hB₀.isSkewSymmetrizer_one w' k
  have hsign_kv : cVectorSign ((ySeedAtWord B₀ w').cMatrix v) =
      -cVectorSign ((ySeedAtWord B₀ w').cMatrix k) :=
    hopp v k hvk hvm hkm
  have hsign_k_edge : 0 < cVectorSign ((ySeedAtWord B₀ w').cMatrix k) *
      TauCeti.matrixAtWord B₀ w' k m := by
    rw [hBw'.apply_symm m k]; linarith
  have hkv_neg : cVectorSign ((ySeedAtWord B₀ w').cMatrix k) *
      TauCeti.matrixAtWord B₀ w' k v < 0 := by
    have hopp_B := hBw'.threeCycle_col_opposite_signs hc' hvm.symm hvk hkm
    have hk_sq : cVectorSign ((ySeedAtWord B₀ w').cMatrix k) *
        cVectorSign ((ySeedAtWord B₀ w').cMatrix k) = 1 :=
      cVectorSign_mul_self _
    have h1 : (cVectorSign ((ySeedAtWord B₀ w').cMatrix k) * TauCeti.matrixAtWord B₀ w' k m) *
        (cVectorSign ((ySeedAtWord B₀ w').cMatrix k) * TauCeti.matrixAtWord B₀ w' k v) < 0 := by
      rw [hBw'.apply_symm m k, hBw'.apply_symm v k]
      have hfactor : (cVectorSign ((ySeedAtWord B₀ w').cMatrix k) *
            (-TauCeti.matrixAtWord B₀ w' m k)) *
          (cVectorSign ((ySeedAtWord B₀ w').cMatrix k) *
            (-TauCeti.matrixAtWord B₀ w' v k)) =
          (cVectorSign ((ySeedAtWord B₀ w').cMatrix k) *
            cVectorSign ((ySeedAtWord B₀ w').cMatrix k)) *
            (TauCeti.matrixAtWord B₀ w' m k * TauCeti.matrixAtWord B₀ w' v k) := by ring
      rw [hfactor, hk_sq, one_mul]; exact hopp_B.1
    nlinarith [hsign_k_edge]
  have hC'_v : (ySeedAtWord B₀ (w' ++ [k])).cMatrix v = (ySeedAtWord B₀ w').cMatrix v := by
    ext j
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
      cMatrixMutation_apply_of_ne hvk, posPart_eq_zero.mpr hkv_neg.le, zero_mul, add_zero]
  have hsign_v' : cVectorSign ((ySeedAtWord B₀ (w' ++ [k])).cMatrix v) =
      -cVectorSign ((ySeedAtWord B₀ w').cMatrix k) := by
    rw [hC'_v, hsign_kv]
  have hC'_k : (ySeedAtWord B₀ (w' ++ [k])).cMatrix k = -(ySeedAtWord B₀ w').cMatrix k := by
    ext j
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same]
  have hC'_m : ∀ j : Fin 3, (ySeedAtWord B₀ (w' ++ [k])).cMatrix m j =
      (ySeedAtWord B₀ w').cMatrix m j +
        |TauCeti.matrixAtWord B₀ w' k m| * (ySeedAtWord B₀ w').cMatrix k j := by
    intro j
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
      cMatrixMutation_apply_of_ne hkm.symm, posPart_eq_self.mpr hsign_k_edge.le]
    have hcoeff : cVectorSign ((ySeedAtWord B₀ w').cMatrix k) *
        TauCeti.matrixAtWord B₀ w' k m = |TauCeti.matrixAtWord B₀ w' k m| := by
      rcases cVectorSign_eq_one_or_neg_one ((ySeedAtWord B₀ w').cMatrix k) with hs | hs
      · rw [hs, one_mul] at hsign_k_edge ⊢; exact (abs_of_pos hsign_k_edge).symm
      · rw [hs] at hsign_k_edge ⊢
        have hn : TauCeti.matrixAtWord B₀ w' k m < 0 := by linarith
        rw [abs_of_neg hn]; ring
    rw [hcoeff]
  have hstep_j : ∀ j : Fin 3,
      |(ySeedAtWord B₀ (w' ++ [k])).cMatrix k j| ≤ |(ySeedAtWord B₀ (w' ++ [k])).cMatrix m j| ∧
        0 ≤ cVectorSign ((ySeedAtWord B₀ w').cMatrix k) *
          (ySeedAtWord B₀ (w' ++ [k])).cMatrix m j := by
    intro j
    have hrhs : (ySeedAtWord B₀ (w' ++ [k])).cMatrix m j =
        cVectorSign ((ySeedAtWord B₀ w').cMatrix m) * |(ySeedAtWord B₀ w').cMatrix m j| +
          |TauCeti.matrixAtWord B₀ w' k m| *
            (cVectorSign ((ySeedAtWord B₀ w').cMatrix k) * |(ySeedAtWord B₀ w').cMatrix k j|) := by
      have hm := cVector_eq_sign_mul_abs hB₀ w' m j
      have hk := cVector_eq_sign_mul_abs hB₀ w' k j
      rw [hC'_m j]
      exact congrArg₂ (· + |TauCeti.matrixAtWord B₀ w' k m| * ·) hm hk
    rw [hC'_k, Pi.neg_apply, abs_neg, hrhs]
    exact step_dom_and_sign_int
      (cVectorSign ((ySeedAtWord B₀ w').cMatrix m))
      (cVectorSign ((ySeedAtWord B₀ w').cMatrix k))
      |(ySeedAtWord B₀ w').cMatrix m j|
      |(ySeedAtWord B₀ w').cMatrix k j|
      |TauCeti.matrixAtWord B₀ w' k m|
      (cVectorSign_eq_one_or_neg_one _) (cVectorSign_eq_one_or_neg_one _)
      (abs_nonneg _) (abs_nonneg _)
      (hB₀.two_le_abs_matrixAtWord hmc w' hkm) (fun hxs ↦ hdom k hkm hxs j)
  have hsign_m' : cVectorSign ((ySeedAtWord B₀ (w' ++ [k])).cMatrix m) =
      cVectorSign ((ySeedAtWord B₀ w').cMatrix k) :=
    cVectorSign_eq_of_mul_nonneg (cVectorSign_eq_one_or_neg_one _) (fun j ↦ (hstep_j j).2)
      (ySeedAtWord_cMatrix_ne_zero B₀ (w' ++ [k]) m)
  have hopp' : ∀ a b : Fin 3, a ≠ b → a ≠ k → b ≠ k →
      cVectorSign ((ySeedAtWord B₀ (w' ++ [k])).cMatrix a) =
        -cVectorSign ((ySeedAtWord B₀ (w' ++ [k])).cMatrix b) := by
    intro a b hab hak hbk
    have ha : a = m ∨ a = v := by omega
    have hb : b = m ∨ b = v := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rw [hsign_m', hsign_v', neg_neg]
    · rw [hsign_m', hsign_v']
    · exact absurd rfl hab
  have hpos_edge' : ∀ x : Fin 3, x ≠ k →
      0 < -cVectorSign ((ySeedAtWord B₀ (w' ++ [k])).cMatrix x) *
        TauCeti.matrixAtWord B₀ (w' ++ [k]) k x := by
    intro x hxk
    have hx : x = m ∨ x = v := by omega
    rcases hx with hxm | hxv
    · rw [hxm, hsign_m', TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton,
        squareMatrixMutation_apply_row, hBw'.apply_symm m k]
      linarith [hpos_edge k hkm]
    · rw [hxv, hsign_v', TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton,
        squareMatrixMutation_apply_row]
      linarith [hkv_neg]
  have hdom' : ∀ x : Fin 3, x ≠ k →
      cVectorSign ((ySeedAtWord B₀ (w' ++ [k])).cMatrix x) =
        -cVectorSign ((ySeedAtWord B₀ (w' ++ [k])).cMatrix k) →
      ∀ j : Fin 3, |(ySeedAtWord B₀ (w' ++ [k])).cMatrix k j| ≤
        |(ySeedAtWord B₀ (w' ++ [k])).cMatrix x j| := by
    intro x hxk hxs j
    have hx : x = m ∨ x = v := by omega
    rcases hx with hxm | hxv
    · rw [hxm]; exact (hstep_j j).1
    · rw [hxv, hsign_v', hsign_k_neg] at hxs
      rcases cVectorSign_eq_one_or_neg_one ((ySeedAtWord B₀ w').cMatrix k) with hk1 | hk1 <;>
        rw [hk1] at hxs <;> omega
  exact ⟨hG', hopp', hpos_edge', hdom'⟩

/-- **Two-regime structural induction**: for any skew-symmetric mutation-cyclic `3 × 3` exchange
matrix `B₀`, initial mutation vertex `i₀`, and reduced word `u` starting with `i₀`, either `u`
stays in `{i₀, outNeighbor B₀ i₀}` (`regime1Invariant`) or `inNeighbor B₀ i₀ ∈ u` and `u`
satisfies `regime2At`. -/
theorem regime1_or_regime2 {B₀ : Matrix (Fin 3) (Fin 3) ℤ}
    (hB₀ : IsSkewSymmetric B₀) (hmc : IsMutationCyclic B₀) (i₀ : Fin 3)
    (u : List (Fin 3)) (hu : u.head? = some i₀) (hred : IsReducedWord u) :
    (inNeighbor B₀ i₀ ∉ u → ∃ p : Fin 3, u.getLast? = some p ∧ regime1Invariant B₀ i₀ u p) ∧
      (inNeighbor B₀ i₀ ∈ u → ∃ u' : List (Fin 3), ∃ m : Fin 3,
        u = u' ++ [m] ∧ u' ≠ [] ∧ regime2At B₀ u' m i₀) := by
  have hc0 := hB₀.isOrientedThreeCycle_of_isMutationCyclic hmc
  have hnb := hB₀.threeCycle_neighbors hc0 i₀
  induction u using List.reverseRecOn with
  | nil => simp at hu
  | append_singleton v x ih =>
    by_cases hv : v = []
    · subst hv
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hu
      subst x
      refine ⟨fun _ ↦ ⟨i₀, rfl, regime1_base hB₀ hmc i₀⟩, fun hmem ↦ ?_⟩
      simp only [List.nil_append, List.mem_singleton] at hmem
      exact absurd hmem hnb.2.2.1
    · have hv_head : v.head? = some i₀ := by
        cases v with
        | nil => contradiction
        | cons a l => simpa using hu
      have hv_red : IsReducedWord v := isReducedWord_prefix hred
      obtain ⟨ih1, ih2⟩ := ih hv_head hv_red
      constructor
      · intro hnot
        have hnot_v : inNeighbor B₀ i₀ ∉ v := fun h ↦ hnot (List.mem_append_left [x] h)
        obtain ⟨p, hlast, hinv1⟩ := ih1 hnot_v
        have hxp : x ≠ p := isReducedWord_last_ne hred hlast
        have hx_nin : x ≠ inNeighbor B₀ i₀ := fun h ↦ hnot (by simp [h])
        set q := if p = i₀ then outNeighbor B₀ i₀ else i₀
        have hp_mem : p = i₀ ∨ p = outNeighbor B₀ i₀ := hinv1.1
        have hxq : x = q := by
          rcases hp_mem with rfl | rfl
          · simp only [q, ↓reduceIte]
            exact fin3_eq_of_ne hnb.1 hnb.2.1 hnb.2.2.1 hxp hx_nin
          · simp only [q, hnb.1.symm, ↓reduceIte]
            exact fin3_eq_of_ne hnb.1.symm hnb.2.2.1.symm hnb.2.1.symm hxp hx_nin
        subst x
        exact ⟨q, by simp, regime1_step hB₀ hmc hinv1⟩
      · intro hin
        by_cases hin_v : inNeighbor B₀ i₀ ∈ v
        · obtain ⟨u', k, rfl, _, hinv2⟩ := ih2 hin_v
          have hxk : x ≠ k := isReducedWord_last_ne hred (by simp)
          exact ⟨u' ++ [k], x, rfl, List.append_ne_nil_of_right_ne_nil u' (by simp),
            regime2_step hB₀ hmc hinv2 hxk⟩
        · have hxk : x = inNeighbor B₀ i₀ := by
            simp only [List.mem_append, List.mem_singleton] at hin
            rcases hin with h | h
            · exact absurd h hin_v
            · exact h.symm
          subst x
          obtain ⟨_, _, hinv1⟩ := ih1 hin_v
          exact ⟨v, inNeighbor B₀ i₀, rfl, hv, regime1_to_regime2 hB₀ hmc hinv1⟩

/-- In Regime 1, the last vertex `p` lies in `{i₀, outNeighbor B₀ i₀}`. -/
theorem regime1Invariant_mem {B₀ : Matrix (Fin 3) (Fin 3) ℤ} {i₀ : Fin 3}
    {w : List (Fin 3)} {p : Fin 3} (h : regime1Invariant B₀ i₀ w p) :
    p = i₀ ∨ p = outNeighbor B₀ i₀ := h.1

/-- In Regime 1, `(gMatrix B₀ w)ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ w` equals
`aMatrixAtWord B₀ (w ++ [q])` where `q` is the partner of `p` in `{i₀, outNeighbor B₀ i₀}`. -/
theorem regime1Invariant_mul_eq {B₀ : Matrix (Fin 3) (Fin 3) ℤ} {i₀ : Fin 3}
    {w : List (Fin 3)} {p : Fin 3} (h : regime1Invariant B₀ i₀ w p) :
    (gMatrix B₀ w)ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ w =
      aMatrixAtWord B₀ (w ++ [if p = i₀ then outNeighbor B₀ i₀ else i₀]) := h.2.1

/-- In Regime 2, `(gMatrix B₀ (u ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (u ++ [m])`
equals `aMatrixAtWord B₀ u`. -/
theorem regime2At_mul_eq {B₀ : Matrix (Fin 3) (Fin 3) ℤ} {u : List (Fin 3)} {m i₀ : Fin 3}
    (h : regime2At B₀ u m i₀) :
    (gMatrix B₀ (u ++ [m]))ᵀ * aMatrixAtWord B₀ [i₀] * gMatrix B₀ (u ++ [m]) =
      aMatrixAtWord B₀ u := h.1

/-- In Regime 2, every `x ≠ m` satisfies the Section 4.2 sign condition
`-cVectorSign ((ySeedAtWord B₀ (u ++ [m])).cMatrix x) * TauCeti.matrixAtWord B₀ (u ++ [m]) m x > 0`.
-/
theorem regime2At_pos_edge {B₀ : Matrix (Fin 3) (Fin 3) ℤ} {u : List (Fin 3)} {m i₀ x : Fin 3}
    (h : regime2At B₀ u m i₀) (hxm : x ≠ m) :
    0 < -cVectorSign ((ySeedAtWord B₀ (u ++ [m])).cMatrix x) *
      TauCeti.matrixAtWord B₀ (u ++ [m]) m x := h.2.2.1 x hxm

end TwoRegimes

end Papers.arxiv_2409_00599
