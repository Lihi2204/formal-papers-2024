module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teddy Meissner, Karl Glasner, "Simultaneous
   model discovery and state estimation under high data corruption", arXiv:2406.06707,
   https://arxiv.org/abs/2406.06707, DOI: https://doi.org/10.1137/24m1681008. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06707.StepwiseComplexity

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Genuine-Carrier Hybrid BIC Counterexample to the Stepwise Iteration Bound

Lean 4 construction of a genuine linear-in-parameters `hybridLoss` / Mohimani `sparseHybridLoss` /
`hybridBIC` model-discovery instance ($p = 6$, $k_0 = 3$, $|D| = 8$) demonstrating that unmemoized
Algorithm 1 in Section 3.2 of Teddy Meissner and Karl Glasner, *Simultaneous model discovery and
state estimation under high data corruption* (`arXiv:2406.06707`,
`Manuscript.tex`, line 476), evaluates $6$ distinct masks yet takes
$7 = \lceil p / k_0 \rceil + k_0 + 2 > \lceil p / k_0 \rceil + k_0 + 1 = 6$ iterations to halt,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06707.exists_genuine_hybridBIC_seven_iter_counterexample`: genuine-carrier
  witness satisfying all standing assumptions of Sections 2 and 3.1–3.2 (both along the fixed
  full-model ranking $\theta^\dagger(\mathbf{1})$ and along the dynamic per-step solver ranking
  $\theta^\dagger(M)$).

## Source correspondence

*  (line 476) &  (lines
  491–533): `exists_genuine_hybridBIC_seven_iter_counterexample` (documented in
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2406_06707

open EuclideanSpace Set

noncomputable section

private def cexCoeff : Fin 6 → ℝ := ![1 / 2, 7 / 8, 9 / 8, 7 / 4, 5 / 2, 4]
private def cexBase (u : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun j : Fin 8 ↦ if h : j.1 < 6 then u j - cexCoeff ⟨j.1, h⟩ else u j - 1
private def cexLib (k : Fin 6) (_u : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun j : Fin 8 ↦ if j.1 = k.1 then 1 else 0
private def cexThetaOpt (M : Finset (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  maskParam M (WithLp.toLp 2 cexCoeff)
private def cexStateOpt (M : Finset (Fin 6)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun j : Fin 8 ↦
    if h : j.1 < 6 then (if (⟨j.1, h⟩ : Fin 6) ∈ M then 0 else cexCoeff ⟨j.1, h⟩ / 2) else 1 / 2
private def cexScalarPenObj (c t : ℝ) : ℝ :=
  (t - c) ^ 2 / 2 + (1 / 300) * (1 - Real.exp (-t ^ 2 / 2))

private lemma exists_cexScalarPenObj_min (c : ℝ) :
    ∃ t₀ ∈ Icc (c - 1 / 10) (c + 1 / 10), ∀ t : ℝ, cexScalarPenObj c t₀ ≤ cexScalarPenObj c t := by
  have hcont : Continuous (cexScalarPenObj c) := by
    unfold cexScalarPenObj; fun_prop
  have hne : (Icc (c - 1 / 10) (c + 1 / 10)).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  have hc_mem : c ∈ Icc (c - 1 / 10) (c + 1 / 10) := ⟨by linarith, by linarith⟩
  have hexp_c : 0 < Real.exp (-c ^ 2 / 2) := Real.exp_pos _
  have ht₀_le : cexScalarPenObj c t₀ ≤ 1 / 300 :=
    (ht₀_min hc_mem).trans (by
      unfold cexScalarPenObj
      linarith)
  refine ⟨t₀, ht₀_mem, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (c - 1 / 10) (c + 1 / 10)
  · exact ht₀_min ht
  · have hdist : (1 / 10 : ℝ) ^ 2 ≤ (t - c) ^ 2 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt <;> nlinarith
    have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have hpen_nn : 0 ≤ 1 - Real.exp (-t ^ 2 / 2) := sub_nonneg.mpr hexp
    have ht₀_val : (t₀ - c) ^ 2 / 2 + 1 / 300 * (1 - Real.exp (-t₀ ^ 2 / 2)) ≤ 1 / 300 := ht₀_le
    unfold cexScalarPenObj
    linarith

private def cexDagCoord (k : Fin 6) : ℝ :=
  (exists_cexScalarPenObj_min (cexCoeff k)).choose

private lemma cexDagCoord_mem (k : Fin 6) :
    cexDagCoord k ∈ Icc (cexCoeff k - 1 / 10) (cexCoeff k + 1 / 10) :=
  (exists_cexScalarPenObj_min (cexCoeff k)).choose_spec.1

private lemma cexDagCoord_min (k : Fin 6) (t : ℝ) :
    cexScalarPenObj (cexCoeff k) (cexDagCoord k) ≤ cexScalarPenObj (cexCoeff k) t :=
  (exists_cexScalarPenObj_min (cexCoeff k)).choose_spec.2 t

private def cexDagFull : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 cexDagCoord

private def cexSparseOpt (M : Finset (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  maskParam M cexDagFull

private def cexStateSparseOpt (M : Finset (Fin 6)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun j : Fin 8 ↦
    if h : j.1 < 6 then (cexCoeff ⟨j.1, h⟩ - cexSparseOpt M ⟨j.1, h⟩) / 2 else 1 / 2

private lemma cexLoss_coord_eq (M : Finset (Fin 6)) (θ : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 8)) :
    hybridLoss (linearLibraryResidual cexBase cexLib) Finset.univ 0 1 (maskParam M θ) u =
      (∑ k : Fin 6, ((u ⟨k.1, by omega⟩ - cexCoeff k + if k ∈ M then θ k else 0) ^ 2 +
        (u ⟨k.1, by omega⟩) ^ 2)) + ((u 6 - 1) ^ 2 + (u 6) ^ 2) + ((u 7 - 1) ^ 2 + (u 7) ^ 2) := by
  rw [hybridLoss_def, one_mul, zero_sub, norm_neg, norm_obsRestrict_sq,
    EuclideanSpace.real_norm_sq_eq]
  have hres : ∀ j : Fin 8, linearLibraryResidual cexBase cexLib u (maskParam M θ) j =
      if h : j.1 < 6 then
        u j - cexCoeff ⟨j.1, h⟩ + (if (⟨j.1, h⟩ : Fin 6) ∈ M then θ ⟨j.1, h⟩ else 0)
      else u j - 1 := by
    intro j; rw [linearLibraryResidual_def, PiLp.add_apply]
    have hsum_j : (∑ k : Fin 6, (maskParam M θ k • cexLib k u)) j =
        ∑ k : Fin 6, (if k ∈ M then θ k else 0) * (if j.1 = k.1 then (1 : ℝ) else 0) := by
      rw [Fin.sum_univ_six, Fin.sum_univ_six]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, maskParam_apply, cexLib]
    rw [hsum_j]; simp only [cexBase, mul_ite, mul_one, mul_zero]
    by_cases hj : j.1 < 6
    · simp only [hj, ↓reduceDIte]; congr 1
      rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp
      · intro k _ hk; have hne : j.1 ≠ k.1 := fun he ↦ hk (Fin.ext he.symm); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte, add_eq_left]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hne : j.1 ≠ k.1 := by omega
        simp [hne]
  simp only [hres, Fin.sum_univ_eight, Fin.sum_univ_six, Fin.isValue]
  norm_num; ring

private lemma cexLoss_opt_eq (M : Finset (Fin 6)) :
    hybridLoss (linearLibraryResidual cexBase cexLib) Finset.univ 0 1 (cexThetaOpt M)
      (cexStateOpt M) = 1 + ∑ k ∈ Finset.univ \ M, cexCoeff k ^ 2 / 2 := by
  have hm : cexThetaOpt M = maskParam M (WithLp.toLp 2 cexCoeff) := rfl
  rw [hm, cexLoss_coord_eq]
  have h6 : (cexStateOpt M 6 - 1) ^ 2 + (cexStateOpt M 6) ^ 2 = 1 / 2 := by
    simp [cexStateOpt]; norm_num
  have h7 : (cexStateOpt M 7 - 1) ^ 2 + (cexStateOpt M 7) ^ 2 = 1 / 2 := by
    simp [cexStateOpt]; norm_num
  have hsum : (∑ k : Fin 6,
      ((cexStateOpt M ⟨k.1, by omega⟩ - cexCoeff k + if k ∈ M then cexCoeff k else 0) ^ 2 +
        (cexStateOpt M ⟨k.1, by omega⟩) ^ 2)) =
      ∑ k ∈ Finset.univ \ M, cexCoeff k ^ 2 / 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ M))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k ∉ M := (Finset.mem_sdiff.mp hk).2
      simp [cexStateOpt, hkM]; ring
    · intro k _ hk
      have hkM : k ∈ M := by by_contra h; exact hk (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, h⟩)
      simp [cexStateOpt, hkM]
  rw [hsum, h6, h7]; ring

private lemma cexLoss_opt_pos (M : Finset (Fin 6)) :
    0 < hybridLoss (linearLibraryResidual cexBase cexLib) Finset.univ 0 1 (cexThetaOpt M)
      (cexStateOpt M) := by
  rw [cexLoss_opt_eq]
  have hnn : 0 ≤ ∑ k ∈ Finset.univ \ M, cexCoeff k ^ 2 / 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

private lemma cexLoss_isMinOn (M : Finset (Fin 6)) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 8) ↦
      hybridLoss (linearLibraryResidual cexBase cexLib) Finset.univ 0 1 (maskParam M p.1) p.2)
      univ (cexThetaOpt M, cexStateOpt M) := by
  rw [isMinOn_iff]; rintro ⟨θ, u⟩ _; dsimp only
  rw [show maskParam M (cexThetaOpt M) = cexThetaOpt M from maskParam_idem M _,
    cexLoss_opt_eq, cexLoss_coord_eq]
  have h6 : 1 / 2 ≤ (u 6 - 1) ^ 2 + (u 6) ^ 2 := by nlinarith [sq_nonneg (u 6 - 1 / 2)]
  have h7 : 1 / 2 ≤ (u 7 - 1) ^ 2 + (u 7) ^ 2 := by nlinarith [sq_nonneg (u 7 - 1 / 2)]
  have hsum : (∑ k ∈ Finset.univ \ M, cexCoeff k ^ 2 / 2) ≤
      ∑ k : Fin 6, ((u ⟨k.1, by omega⟩ - cexCoeff k + if k ∈ M then θ k else 0) ^ 2 +
        (u ⟨k.1, by omega⟩) ^ 2) := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity)
    have hkM : k ∉ M := (Finset.mem_sdiff.mp hk).2
    simp only [hkM, ↓reduceIte, add_zero]
    nlinarith [sq_nonneg (u ⟨k.1, by omega⟩ - cexCoeff k / 2)]
  linarith

private lemma cexSparseLoss_isMinOn (M : Finset (Fin 6)) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 8) ↦
      sparseHybridLoss (linearLibraryResidual cexBase cexLib) Finset.univ 0 1
        (fun ψ ↦ (1 / 300) * mohimaniPenalty 1 ψ) (maskParam M p.1) p.2)
      univ (cexSparseOpt M, cexStateSparseOpt M) := by
  rw [isMinOn_iff]; rintro ⟨θ, u⟩ _; dsimp only
  rw [sparseHybridLoss_def, sparseHybridLoss_def,
    show maskParam M (cexSparseOpt M) = cexSparseOpt M from maskParam_idem M _,
    show cexSparseOpt M = maskParam M cexDagFull from rfl,
    cexLoss_coord_eq, cexLoss_coord_eq, mohimaniPenalty_def, mohimaniPenalty_def,
    Finset.mul_sum, Finset.mul_sum]
  have hs6 : cexStateSparseOpt M 6 = 1 / 2 := by
    simp [cexStateSparseOpt]
  have hs7 : cexStateSparseOpt M 7 = 1 / 2 := by
    simp [cexStateSparseOpt]
  have h6 : (cexStateSparseOpt M 6 - 1) ^ 2 + (cexStateSparseOpt M 6) ^ 2 ≤
      (u 6 - 1) ^ 2 + (u 6) ^ 2 := by
    rw [hs6]; nlinarith [sq_nonneg (u 6 - 1 / 2)]
  have h7 : (cexStateSparseOpt M 7 - 1) ^ 2 + (cexStateSparseOpt M 7) ^ 2 ≤
      (u 7 - 1) ^ 2 + (u 7) ^ 2 := by
    rw [hs7]; nlinarith [sq_nonneg (u 7 - 1 / 2)]
  have hcoord : ∀ k : Fin 6,
      ((cexStateSparseOpt M ⟨k.1, by omega⟩ - cexCoeff k +
          if k ∈ M then cexDagFull k else 0) ^ 2 +
        (cexStateSparseOpt M ⟨k.1, by omega⟩) ^ 2) +
        (1 / 300) * (1 - Real.exp (-(maskParam M cexDagFull k) ^ 2 / (2 * 1 ^ 2))) ≤
      ((u ⟨k.1, by omega⟩ - cexCoeff k + if k ∈ M then θ k else 0) ^ 2 +
        (u ⟨k.1, by omega⟩) ^ 2) +
        (1 / 300) * (1 - Real.exp (-(maskParam M θ k) ^ 2 / (2 * 1 ^ 2))) := by
    intro k
    have hst : cexStateSparseOpt M ⟨k.1, by omega⟩ =
        (cexCoeff k - if k ∈ M then cexDagCoord k else 0) / 2 := by
      simp [cexStateSparseOpt, cexSparseOpt, cexDagFull, k.2]
    rw [hst]
    by_cases hk : k ∈ M
    · simp only [hk, ↓reduceIte, maskParam_apply, cexDagFull]
      have hquad : (cexDagCoord k - cexCoeff k) ^ 2 / 2 =
          ((cexCoeff k - cexDagCoord k) / 2 - cexCoeff k + cexDagCoord k) ^ 2 +
            ((cexCoeff k - cexDagCoord k) / 2) ^ 2 := by ring
      have hu_ge : (θ k - cexCoeff k) ^ 2 / 2 ≤
          (u ⟨k.1, by omega⟩ - cexCoeff k + θ k) ^ 2 + (u ⟨k.1, by omega⟩) ^ 2 := by
        nlinarith [sq_nonneg (u ⟨k.1, by omega⟩ - (cexCoeff k - θ k) / 2)]
      have hmin := cexDagCoord_min k (θ k)
      unfold cexScalarPenObj at hmin
      have hexp1 : Real.exp (-(cexDagCoord k) ^ 2 / (2 * (1 : ℝ) ^ 2)) =
          Real.exp (-(cexDagCoord k) ^ 2 / 2) := by ring_nf
      have hexp2 : Real.exp (-(θ k) ^ 2 / (2 * (1 : ℝ) ^ 2)) =
          Real.exp (-(θ k) ^ 2 / 2) := by ring_nf
      rw [hexp1, hexp2]
      linarith
    · simp only [hk, ↓reduceIte, maskParam_apply]
      nlinarith [sq_nonneg (u ⟨k.1, by omega⟩ - cexCoeff k / 2)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) fun (k : Fin 6) _ ↦ hcoord k
  have hadd1 := Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin 6)))
    (f := fun k : Fin 6 ↦
      (cexStateSparseOpt M ⟨k.1, by omega⟩ - cexCoeff k +
          if k ∈ M then cexDagFull k else 0) ^ 2 +
        (cexStateSparseOpt M ⟨k.1, by omega⟩) ^ 2)
    (g := fun k : Fin 6 ↦
      (1 / 300) * (1 - Real.exp (-(maskParam M cexDagFull k) ^ 2 / (2 * 1 ^ 2))))
  have hadd2 := Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin 6)))
    (f := fun k : Fin 6 ↦
      (u ⟨k.1, by omega⟩ - cexCoeff k + if k ∈ M then θ k else 0) ^ 2 +
        (u ⟨k.1, by omega⟩) ^ 2)
    (g := fun k : Fin 6 ↦
      (1 / 300) * (1 - Real.exp (-(maskParam M θ k) ^ 2 / (2 * 1 ^ 2))))
  linarith

private lemma cexDagFull_pos (k : Fin 6) : 0 < cexDagFull k := by
  have hk := (cexDagCoord_mem k).1
  change 0 < cexDagCoord k
  fin_cases k <;> (dsimp at hk ⊢; simp [cexCoeff] at hk; linarith)

private lemma cexDagFull_strictMono : StrictMono cexDagFull := by
  intro i j hij
  have hi := (cexDagCoord_mem i).2
  have hj := (cexDagCoord_mem j).1
  change cexDagCoord i < cexDagCoord j
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (dsimp at hi hj ⊢; simp [cexCoeff] at hi hj; linarith)

private lemma sort_univ_cexDagFull :
    (Finset.univ : Finset (Fin 6)).sort (geByMag cexDagFull) = [5, 4, 3, 2, 1, 0] := by
  refine List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba ↦ (instAntisymmGeByMag cexDagFull).antisymm a b hab hba)
    (Finset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_iff_get]
    intro i j hij
    have hlt : ([5, 4, 3, 2, 1, 0] : List (Fin 6)).get j <
        ([5, 4, 3, 2, 1, 0] : List (Fin 6)).get i := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [geByMag_def, leByMag_def]
    refine Or.inl ?_
    rw [abs_of_pos (cexDagFull_pos _), abs_of_pos (cexDagFull_pos _)]
    exact cexDagFull_strictMono hlt
  · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)]
    intro x; rw [Finset.mem_sort]; fin_cases x <;> decide

private lemma updateMask_cexSparseOpt_forward (M : Finset (Fin 6)) (k : ℕ) :
    updateMask (cexSparseOpt M) M k .forward = updateMask cexDagFull M k .forward := by
  simp only [updateMask_def]
  congr 2
  refine List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba ↦ (instAntisymmLeByMag cexDagFull).antisymm a b hab hba) ?_
    (Finset.pairwise_sort _ _) ?_
  · refine (Finset.pairwise_sort M (leByMag (cexSparseOpt M))).imp_of_mem fun {a b} ha hb h ↦ ?_
    have haM : a ∈ M := (Finset.mem_sort _).mp ha
    have hbM : b ∈ M := (Finset.mem_sort _).mp hb
    simpa [leByMag_def, cexSparseOpt, maskParam_apply, haM, hbM] using h
  · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (Finset.sort_nodup _ _)]
    intro a; simp

private def cexIC (M : Finset (Fin 6)) : ℝ :=
  hybridBIC (linearLibraryResidual cexBase cexLib) Finset.univ 0 1 (cexThetaOpt M) (cexStateOpt M)

private lemma cexIC_eq (M : Finset (Fin 6)) :
    cexIC M = Real.log 8 * (M.card : ℝ) +
      8 * Real.log (1 + ∑ k ∈ Finset.univ \ M, cexCoeff k ^ 2 / 2) := by
  have hc_ne : ∀ k ∈ M, (WithLp.toLp 2 cexCoeff : EuclideanSpace ℝ (Fin 6)) k ≠ 0 := by
    intro k _; change cexCoeff k ≠ 0; fin_cases k <;> simp [cexCoeff]
  rw [cexIC, hybridBIC_def, cexLoss_opt_eq]
  have hl0 : l0Norm (cexThetaOpt M) = M.card :=
    l0Norm_maskParam_eq_card_of_forall_ne_zero hc_ne
  have hcard8 : ((Finset.univ : Finset (Fin 8)).card : ℝ) = 8 := by norm_num
  rw [hl0, hcard8]

private lemma cex_log_lt_iff {m₁ m₂ : ℕ} {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hpow : (8 : ℝ) ^ m₁ * L₁ ^ 8 < (8 : ℝ) ^ m₂ * L₂ ^ 8) :
    Real.log 8 * (m₁ : ℝ) + 8 * Real.log L₁ < Real.log 8 * (m₂ : ℝ) + 8 * Real.log L₂ := by
  have hrew : ∀ (m : ℕ) {L : ℝ}, 0 < L →
      Real.log 8 * (m : ℝ) + 8 * Real.log L = Real.log ((8 : ℝ) ^ m * L ^ 8) := by
    intro m L hL
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [hrew m₁ hL₁, hrew m₂ hL₂, Real.log_lt_log_iff (by positivity) (by positivity)]
  exact hpow

private lemma sum_sdiff_topMask_cexDagFull (m : ℕ) :
    1 + ∑ k ∈ Finset.univ \ topMask cexDagFull m, cexCoeff k ^ 2 / 2 =
      1 + ∑ k : Fin 6,
        if k ∉ (([5, 4, 3, 2, 1, 0] : List (Fin 6)).take m).toFinset then cexCoeff k ^ 2 / 2
        else 0 := by
  rw [topMask_def, sort_univ_cexDagFull]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp

private lemma cexIC_topMask_ineqs :
    cexIC (topMask cexDagFull 3) < cexIC (topMask cexDagFull 6) ∧
    cexIC (topMask cexDagFull 3) < cexIC (topMask cexDagFull 0) ∧
    cexIC (topMask cexDagFull 3) < cexIC (topMask cexDagFull 2) ∧
    cexIC (topMask cexDagFull 4) < cexIC (topMask cexDagFull 3) ∧
    cexIC (topMask cexDagFull 5) < cexIC (topMask cexDagFull 4) := by
  have hl6 : 1 + ∑ k ∈ Finset.univ \ topMask cexDagFull 6, cexCoeff k ^ 2 / 2 = 1 := by
    rw [sum_sdiff_topMask_cexDagFull, Fin.sum_univ_six]; simp
  have hl5 : 1 + ∑ k ∈ Finset.univ \ topMask cexDagFull 5, cexCoeff k ^ 2 / 2 = 9 / 8 := by
    rw [sum_sdiff_topMask_cexDagFull, Fin.sum_univ_six]; simp [cexCoeff]; norm_num
  have hl4 : 1 + ∑ k ∈ Finset.univ \ topMask cexDagFull 4, cexCoeff k ^ 2 / 2 = 193 / 128 := by
    rw [sum_sdiff_topMask_cexDagFull, Fin.sum_univ_six]; simp [cexCoeff]; norm_num
  have hl3 : 1 + ∑ k ∈ Finset.univ \ topMask cexDagFull 3, cexCoeff k ^ 2 / 2 = 137 / 64 := by
    rw [sum_sdiff_topMask_cexDagFull, Fin.sum_univ_six]; simp [cexCoeff]; norm_num
  have hl2 : 1 + ∑ k ∈ Finset.univ \ topMask cexDagFull 2, cexCoeff k ^ 2 / 2 = 235 / 64 := by
    rw [sum_sdiff_topMask_cexDagFull, Fin.sum_univ_six]; simp [cexCoeff]; norm_num
  have hl0 : 1 + ∑ k ∈ Finset.univ \ topMask cexDagFull 0, cexCoeff k ^ 2 / 2 = 947 / 64 := by
    rw [sum_sdiff_topMask_cexDagFull, Fin.sum_univ_six]; simp [cexCoeff]; norm_num
  have hc : ∀ m ≤ 6, (topMask cexDagFull m).card = m := fun m hm ↦ card_topMask cexDagFull hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cexIC_eq, cexIC_eq, hc 3 (by omega), hc 6 (by omega), hl3, hl6]
    exact cex_log_lt_iff (by norm_num) (by norm_num) (by norm_num)
  · rw [cexIC_eq, cexIC_eq, hc 3 (by omega), hc 0 (by omega), hl3, hl0]
    exact cex_log_lt_iff (by norm_num) (by norm_num) (by norm_num)
  · rw [cexIC_eq, cexIC_eq, hc 3 (by omega), hc 2 (by omega), hl3, hl2]
    exact cex_log_lt_iff (by norm_num) (by norm_num) (by norm_num)
  · rw [cexIC_eq, cexIC_eq, hc 4 (by omega), hc 3 (by omega), hl4, hl3]
    exact cex_log_lt_iff (by norm_num) (by norm_num) (by norm_num)
  · rw [cexIC_eq, cexIC_eq, hc 5 (by omega), hc 4 (by omega), hl5, hl4]
    exact cex_log_lt_iff (by norm_num) (by norm_num) (by norm_num)

private def cexStepThetaDag (st : StepwiseState 6) : EuclideanSpace ℝ (Fin 6) :=
  if (cexIC st.mCand : WithTop ℝ) < st.icStar then
    match st.mode with
    | .forward => cexSparseOpt st.mCand
    | .backward => cexSparseOpt Finset.univ
  else if st.adaptive && decide (1 < st.k) then cexSparseOpt st.mStar
  else cexSparseOpt Finset.univ

private lemma cexStep_eq_const :
    ∀ t : ℕ,
      (stepwiseStep cexIC cexStepThetaDag)^[t] (initStepwiseState 6 3) =
        (stepwiseStep cexIC (fun _ ↦ cexDagFull))^[t] (initStepwiseState 6 3) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    set st := (stepwiseStep cexIC (fun _ ↦ cexDagFull))^[t] (initStepwiseState 6 3)
    by_cases hh : st.halted = true
    · simp [stepwiseStep_def, hh]
    · simp only [Bool.not_eq_true] at hh
      simp only [stepwiseStep_def, hh, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : (cexIC st.mCand : WithTop ℝ) < st.icStar
      · simp only [hlt, ↓reduceIte]
        cases hm : st.mode
        · simp [cexStepThetaDag, hm, hlt, updateMask_cexSparseOpt_forward]
        · simp [cexStepThetaDag, hm, hlt, cexSparseOpt]
      · simp only [hlt, ↓reduceIte]
        by_cases hb1 : (st.adaptive && decide (1 < st.k)) = true
        · have hk3 : 1 ≤ (3 : ℕ) := by decide
          have had_t : st.adaptive = true := (Bool.and_eq_true _ _ ▸ hb1).1
          have hmf : st.mode = .forward :=
            stepwiseStep_iterate_mode_of_adaptive hk3 cexIC (fun _ ↦ cexDagFull) t had_t
          simp only [hb1, ↓reduceIte, cexStepThetaDag, hlt, hmf]
          rw [updateMask_cexSparseOpt_forward]
        · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
          by_cases hb2 : (st.adaptive && decide (st.k = 1)) = true
          · simp [hb2, cexStepThetaDag, hlt, hb1, cexSparseOpt]
          · simp [hb2]

/-- **Genuine-carrier counterexample to the $\lceil p / k_0 \rceil + k_0 + 1$ iteration bound**:
at library size $p = 6$ and initial block size $k_0 = 3$ (where
$\lceil p / k_0 \rceil + k_0 + 1 = 6$), there exist a linear-in-parameters candidate library
$N(u; \theta) = N_0(u) + \sum_{k=1}^6 \theta_k N_k(u)$ on $8$-dimensional state/observation space
($D = \mathrm{univ}$, $|D| = 8$, $\hat{u} = 0$, $\lambda = 1 > 0$, Mohimani weight $r = 1/300 > 0$,
$\varepsilon = 1 > 0$) together with exact global minimizers $(\theta'(M), u'(M))$ of the
unpenalized `hybridLoss` and $(\theta^\dagger(M), u^\dagger(M))$ of the Mohimani-penalized
`sparseHybridLoss` for every subset mask $M \subseteq \mathrm{Fin}\, 6$ such that under the
induced `hybridBIC` score `icOf`, the adaptive stepwise selection loop evaluates $6$ distinct
masks, remains unhalted at iteration $6 = \lceil 6 / 3 \rceil + 3 + 1$, and halts at iteration
$7 = \lceil 6 / 3 \rceil + 3 + 2$. -/
theorem exists_genuine_hybridBIC_seven_iter_counterexample :
    ∃ (N₀ : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
      (lib : Fin 6 → EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
      (D : Finset (Fin 8)) (uhat : EuclideanSpace ℝ D) (lam r ε : ℝ)
      (θOpt : Finset (Fin 6) → EuclideanSpace ℝ (Fin 6))
      (uOpt : Finset (Fin 6) → EuclideanSpace ℝ (Fin 8))
      (θDagOpt : Finset (Fin 6) → EuclideanSpace ℝ (Fin 6))
      (uDagOpt : Finset (Fin 6) → EuclideanSpace ℝ (Fin 8))
      (thetaDag : StepwiseState 6 → EuclideanSpace ℝ (Fin 6)),
      D.card = 8 ∧ 0 < lam ∧ 0 < r ∧ 0 < ε ∧
      (∀ M : Finset (Fin 6),
        maskParam M (θOpt M) = θOpt M ∧ maskParam M (θDagOpt M) = θDagOpt M ∧
        0 < hybridLoss (linearLibraryResidual N₀ lib) D uhat lam (θOpt M) (uOpt M) ∧
        IsMinOn (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 8) ↦
          hybridLoss (linearLibraryResidual N₀ lib) D uhat lam (maskParam M p.1) p.2)
          univ (θOpt M, uOpt M) ∧
        IsMinOn (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 8) ↦
          sparseHybridLoss (linearLibraryResidual N₀ lib) D uhat lam
            (fun ψ ↦ r * mohimaniPenalty ε ψ) (maskParam M p.1) p.2)
          univ (θDagOpt M, uDagOpt M)) ∧
      (let icOf := fun M ↦
         hybridBIC (linearLibraryResidual N₀ lib) D uhat lam (θOpt M) (uOpt M)
       (6 + 3 - 1) / 3 + 3 + 1 = 6 ∧
       (evaluatedMasks icOf (fun _ ↦ θDagOpt Finset.univ) 3).card = 6 ∧
       (∀ t ≤ 6,
         ((stepwiseStep icOf (fun _ ↦ θDagOpt Finset.univ))^[t]
           (initStepwiseState 6 3)).halted = false ∧
         ((stepwiseStep icOf thetaDag)^[t] (initStepwiseState 6 3)).halted = false) ∧
       ((stepwiseStep icOf (fun _ ↦ θDagOpt Finset.univ))^[7]
         (initStepwiseState 6 3)).halted = true ∧
       ((stepwiseStep icOf thetaDag)^[7] (initStepwiseState 6 3)).halted = true) := by
  obtain ⟨hb36, hb30, hb32, hb43, hb54⟩ := cexIC_topMask_ineqs
  have hb56 : cexIC (topMask cexDagFull 5) < cexIC (topMask cexDagFull 6) :=
    (hb54.trans hb43).trans hb36
  set M := topMask cexDagFull
  set F := stepwiseStep cexIC (fun _ ↦ cexDagFull)
  set st₀ := initStepwiseState 6 3
  have h0 : st₀ = ⟨M 6, M 6, ⊤, 3, .forward, true, false⟩ := by
    simp [st₀, initStepwiseState_def, M]
  have h1 : F^[1] st₀ = ⟨M 3, M 6, cexIC (M 6), 3, .forward, true, false⟩ := by
    rw [Function.iterate_one, h0]
    simp only [F, stepwiseStep_def, Bool.false_eq_true, ↓reduceIte, WithTop.coe_lt_top,
      Bool.true_and, decide_eq_true_eq, show ¬((3 : ℕ) = 1) by decide]
    congr 1
    exact updateMask_topMask_forward cexDagFull (by omega : 6 ≤ 6) 3
  have h2 : F^[2] st₀ = ⟨M 0, M 3, cexIC (M 3), 3, .forward, true, false⟩ := by
    have hlt : (cexIC (M 3) : WithTop ℝ) < cexIC (M 6) := WithTop.coe_lt_coe.mpr hb36
    change F (F^[1] st₀) = _
    rw [h1]
    simp only [F, stepwiseStep_def, Bool.false_eq_true, ↓reduceIte, hlt, Bool.true_and,
      decide_eq_true_eq, show ¬((3 : ℕ) = 1) by decide]
    congr 1
    exact updateMask_topMask_forward cexDagFull (by omega : 3 ≤ 6) 3
  have h3 : F^[3] st₀ = ⟨M 2, M 3, cexIC (M 3), 1, .forward, true, false⟩ := by
    have hnl : ¬ ((cexIC (M 0) : WithTop ℝ) < cexIC (M 3)) :=
      not_lt.mpr (WithTop.coe_le_coe.mpr hb30.le)
    change F (F^[2] st₀) = _
    rw [h2]
    simp only [F, stepwiseStep_def, Bool.false_eq_true, ↓reduceIte, hnl, Bool.true_and,
      decide_eq_true_eq, show (1 : ℕ) < 3 by decide]
    congr 1
    exact updateMask_topMask_forward cexDagFull (by omega : 3 ≤ 6) 1
  have h4 : F^[4] st₀ = ⟨M 4, M 3, cexIC (M 3), 1, .backward, false, false⟩ := by
    have hnl : ¬ ((cexIC (M 2) : WithTop ℝ) < cexIC (M 3)) :=
      not_lt.mpr (WithTop.coe_le_coe.mpr hb32.le)
    change F (F^[3] st₀) = _
    rw [h3]
    simp only [F, stepwiseStep_def, Bool.false_eq_true, ↓reduceIte, hnl, Bool.true_and,
      decide_eq_true_eq, show ¬((1 : ℕ) < 1) by decide, decide_true]
    congr 1
    exact updateMask_topMask_backward cexDagFull 3 1
  have h5 : F^[5] st₀ = ⟨M 5, M 4, cexIC (M 4), 1, .backward, false, false⟩ := by
    have hlt : (cexIC (M 4) : WithTop ℝ) < cexIC (M 3) := WithTop.coe_lt_coe.mpr hb43
    change F (F^[4] st₀) = _
    rw [h4]
    simp only [F, stepwiseStep_def, Bool.false_eq_true, ↓reduceIte, hlt, Bool.false_and, ↓reduceIte]
    congr 1
    exact updateMask_topMask_backward cexDagFull 4 1
  have h6 : F^[6] st₀ = ⟨M 6, M 5, cexIC (M 5), 1, .backward, false, false⟩ := by
    have hlt : (cexIC (M 5) : WithTop ℝ) < cexIC (M 4) := WithTop.coe_lt_coe.mpr hb54
    change F (F^[5] st₀) = _
    rw [h5]
    simp only [F, stepwiseStep_def, Bool.false_eq_true, ↓reduceIte, hlt, Bool.false_and, ↓reduceIte]
    congr 1
    exact updateMask_topMask_backward cexDagFull 5 1
  have h7 : (F^[7] st₀).halted = true := by
    have hnl : ¬ ((cexIC (M 6) : WithTop ℝ) < cexIC (M 5)) :=
      not_lt.mpr (WithTop.coe_le_coe.mpr hb56.le)
    change (F (F^[6] st₀)).halted = true
    rw [h6]
    simp only [F, stepwiseStep_def, Bool.false_eq_true, ↓reduceIte, hnl, Bool.false_and]
  have hfull : cexSparseOpt Finset.univ = cexDagFull := maskParam_univ cexDagFull
  have hcard_eval : (evaluatedMasks cexIC (fun _ ↦ cexDagFull) 3).card = 6 := by
    refine le_antisymm (card_evaluatedMasks_le (by omega) cexIC cexDagFull) ?_
    let S : Finset ℕ := {0, 2, 3, 4, 5, 6}
    have hS_card : S.card = 6 := by decide
    have hmemS : ∀ m ∈ S, m = 0 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by decide
    have hcard_le : S.card ≤ (evaluatedMasks cexIC (fun _ ↦ cexDagFull) 3).card := by
      refine Finset.card_le_card_of_injOn (fun m ↦ M m) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
      · rw [Finset.mem_coe, evaluatedMasks_def, Finset.mem_image]
        rcases hmemS m hm with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨2, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by rw [stepwiseMaxFuel_def]; omega), ?_⟩, ?_⟩
          · change (!(F^[2] st₀).halted) = true; rw [h2]; rfl
          · change (F^[2] st₀).mCand = M 0; rw [h2]
        · refine ⟨3, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by rw [stepwiseMaxFuel_def]; omega), ?_⟩, ?_⟩
          · change (!(F^[3] st₀).halted) = true; rw [h3]; rfl
          · change (F^[3] st₀).mCand = M 2; rw [h3]
        · refine ⟨1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by rw [stepwiseMaxFuel_def]; omega), ?_⟩, ?_⟩
          · change (!(F^[1] st₀).halted) = true; rw [h1]; rfl
          · change (F^[1] st₀).mCand = M 3; rw [h1]
        · refine ⟨4, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by rw [stepwiseMaxFuel_def]; omega), ?_⟩, ?_⟩
          · change (!(F^[4] st₀).halted) = true; rw [h4]; rfl
          · change (F^[4] st₀).mCand = M 4; rw [h4]
        · refine ⟨5, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by rw [stepwiseMaxFuel_def]; omega), ?_⟩, ?_⟩
          · change (!(F^[5] st₀).halted) = true; rw [h5]; rfl
          · change (F^[5] st₀).mCand = M 5; rw [h5]
        · refine ⟨0, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by rw [stepwiseMaxFuel_def]; omega), ?_⟩, ?_⟩
          · change (!st₀.halted) = true; rw [h0]; rfl
          · change st₀.mCand = M 6; rw [h0]
      · have hm₁' : m₁ ≤ 6 := by
          rcases hmemS m₁ hm₁ with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hm₂' : m₂ ≤ 6 := by
          rcases hmemS m₂ hm₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hcard := congrArg Finset.card heq
        rwa [card_topMask cexDagFull hm₁', card_topMask cexDagFull hm₂'] at hcard
    exact hS_card.symm.trans_le hcard_le
  refine ⟨cexBase, cexLib, Finset.univ, 0, 1, 1 / 300, 1, cexThetaOpt, cexStateOpt,
    cexSparseOpt, cexStateSparseOpt, cexStepThetaDag, by decide, by norm_num, by norm_num,
    by norm_num, fun K ↦ ⟨maskParam_idem K _, maskParam_idem K _, cexLoss_opt_pos K,
      cexLoss_isMinOn K, cexSparseLoss_isMinOn K⟩, ?_⟩
  refine ⟨by decide, ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · rw [show (fun x ↦ cexSparseOpt Finset.univ) = fun _ ↦ cexDagFull from funext fun _ ↦ hfull]
    exact hcard_eval
  · constructor
    · rw [show (fun x ↦ cexSparseOpt Finset.univ) = fun _ ↦ cexDagFull from funext fun _ ↦ hfull]
      change (F^[t] st₀).halted = false
      have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
      rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Function.iterate_zero_apply, h0]
      · rw [h1]
      · rw [h2]
      · rw [h3]
      · rw [h4]
      · rw [h5]
      · rw [h6]
    · change ((stepwiseStep cexIC cexStepThetaDag)^[t] st₀).halted = false
      rw [cexStep_eq_const t]
      change (F^[t] st₀).halted = false
      have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
      rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Function.iterate_zero_apply, h0]
      · rw [h1]
      · rw [h2]
      · rw [h3]
      · rw [h4]
      · rw [h5]
      · rw [h6]
  · rw [show (fun x ↦ cexSparseOpt Finset.univ) = fun _ ↦ cexDagFull from funext fun _ ↦ hfull]
    exact h7
  · change ((stepwiseStep cexIC cexStepThetaDag)^[7] st₀).halted = true
    rw [cexStep_eq_const 7]; exact h7

end

end Papers.arxiv_2406_06707
