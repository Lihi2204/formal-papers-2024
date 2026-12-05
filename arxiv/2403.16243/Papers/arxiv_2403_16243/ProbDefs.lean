module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16243.CornerSets
public import Papers.arxiv_2403_16243.MacdonaldWeights

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quebecois Monomial Evaluation, Local Probabilities, and `τ · ζ` Factorization

This module defines the Quebecois monomial evaluation `ptVal`, the forward and backward local
transition probabilities `fwdProbIdx` / `bwdProbIdx` (eqs. (4.1)–(4.2)) and their partition-level
wrappers `fwdProb` / `bwdProb`, proves Lemma 4.5 (`lem:inverting q and t`), and establishes the
factorization `p = τ · ζ` and `p̄ = τ̄ · ζ̄` (eqs. (4.4)–(4.6)).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open YoungDiagram

/-! ### 1. Quebecois Monomial Evaluation -/

/-- Monomial `q ^ p.1 * t ^ p.2` associated to a Quebecois lattice point `p : ℤ × ℤ`. -/
def ptVal {K : Type*} [Field K] (q t : K) (p : ℤ × ℤ) : K :=
  q ^ p.1 * t ^ p.2

theorem ptVal_def {K : Type*} [Field K] (q t : K) (p : ℤ × ℤ) :
    ptVal q t p = q ^ p.1 * t ^ p.2 := by rfl

theorem ptVal_ne_zero {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) (p : ℤ × ℤ) :
    ptVal q t p ≠ 0 :=
  mul_ne_zero (zpow_ne_zero p.1 hq) (zpow_ne_zero p.2 ht)

theorem ptVal_div {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) (p₁ p₂ : ℤ × ℤ) :
    ptVal q t p₁ / ptVal q t p₂ = q ^ (p₁.1 - p₂.1) * t ^ (p₁.2 - p₂.2) := by
  rw [ptVal_def, ptVal_def, mul_div_mul_comm, zpow_sub₀ hq, zpow_sub₀ ht]

theorem ptVal_div_eq_pow_of_ptLt {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    {p₁ p₂ : ℤ × ℤ} (h : ptLt p₁ p₂) :
    ptVal q t p₂ / ptVal q t p₁ =
      q ^ (p₂.1 - p₁.1).toNat * t ^ (p₂.2 - p₁.2).toNat := by
  rw [ptLt_def] at h
  rw [ptVal_div hq ht]
  have h1 : (0 : ℤ) ≤ p₂.1 - p₁.1 := by linarith [h.1]
  have h2 : (0 : ℤ) ≤ p₂.2 - p₁.2 := by linarith [h.2.1]
  rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]

theorem one_sub_ptVal_div_ne_zero_of_ptLt {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {p₁ p₂ : ℤ × ℤ} (h : ptLt p₁ p₂) :
    1 - ptVal q t p₂ / ptVal q t p₁ ≠ 0 := by
  have hqt' := isGenericQT_iff.mp hqt
  rw [ptVal_div_eq_pow_of_ptLt hqt'.1 hqt'.2.1 h]
  rw [ptLt_def] at h
  apply hqt.one_sub_pow_mul_pow_ne_zero
  by_contra h0
  push Not at h0
  have h1 : (0 : ℤ) ≤ p₂.1 - p₁.1 := by linarith [h.1]
  have h2 : (0 : ℤ) ≤ p₂.2 - p₁.2 := by linarith [h.2.1]
  have he1 : p₂.1 - p₁.1 = 0 := by omega
  have he2 : p₂.2 - p₁.2 = 0 := by omega
  exact h.2.2 (Prod.ext (by omega) (by omega))

theorem ptVal_sub_ne_zero_of_ptLt {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {p₁ p₂ : ℤ × ℤ} (h : ptLt p₁ p₂) :
    ptVal q t p₁ - ptVal q t p₂ ≠ 0 := by
  have hqt' := isGenericQT_iff.mp hqt
  have hp1 : ptVal q t p₁ ≠ 0 := ptVal_ne_zero hqt'.1 hqt'.2.1 p₁
  have hfac : ptVal q t p₁ - ptVal q t p₂ =
      ptVal q t p₁ * (1 - ptVal q t p₂ / ptVal q t p₁) := by
    field_simp
  rw [hfac]
  exact mul_ne_zero hp1 (one_sub_ptVal_div_ne_zero_of_ptLt hqt h)

theorem ptVal_sub_ne_zero_of_ptLt_symm {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {p₁ p₂ : ℤ × ℤ} (h : ptLt p₁ p₂) :
    ptVal q t p₂ - ptVal q t p₁ ≠ 0 := by
  rw [← neg_sub]
  exact neg_ne_zero.mpr (ptVal_sub_ne_zero_of_ptLt hqt h)

theorem ptVal_inv_eq_swap {K : Type*} [Field K] (q t : K) (p : ℤ × ℤ) :
    ptVal q⁻¹ t⁻¹ p = ptVal t q (-p.2, -p.1) := by
  simp only [ptVal_def, inv_zpow, zpow_neg, mul_comm]

theorem ptVal_ptUL_eq {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) (c : ℕ × ℕ) :
    ptVal q t (ptUL c) = q⁻¹ * t * ptVal q t (ptLR c) := by
  simp only [ptVal_def, ptUL_def, ptLR_def]
  rw [zpow_sub_one₀ hq, zpow_add_one₀ ht]
  ring

/-! ### 2. Named Corner Points `R_i`, `I_i`, `O_j = S_j`, `S̄_j` -/

/-- Lower-right Quebecois coordinate `R_i` of the `i`-th removable inner corner. -/
def ptR (lam rho : YoungDiagram) (i : Fin (remCount lam rho)) : ℤ × ℤ :=
  ptLR (remCorner lam rho i)

/-- Upper-left Quebecois coordinate `I_i = R̄_i` of the `i`-th removable inner corner. -/
def ptI (lam rho : YoungDiagram) (i : Fin (remCount lam rho)) : ℤ × ℤ :=
  ptUL (remCorner lam rho i)

/-- Lower-right Quebecois coordinate `O_j = S_j` of the `j`-th addable outer corner. -/
def ptO (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho + 1)) : ℤ × ℤ :=
  ptLR (addCorner lam rho hcompat j)

/-- Upper-left Quebecois coordinate `S̄_j` of the `j`-th addable outer corner. -/
def ptSbar (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho + 1)) : ℤ × ℤ :=
  ptUL (addCorner lam rho hcompat j)

theorem ptR_def (lam rho : YoungDiagram) (i : Fin (remCount lam rho)) :
    ptR lam rho i = ptLR (remCorner lam rho i) := by rfl

theorem ptI_def (lam rho : YoungDiagram) (i : Fin (remCount lam rho)) :
    ptI lam rho i = ptUL (remCorner lam rho i) := by rfl

theorem ptO_def (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho + 1)) :
    ptO lam rho hcompat j = ptLR (addCorner lam rho hcompat j) := by rfl

theorem ptSbar_def (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho + 1)) :
    ptSbar lam rho hcompat j = ptUL (addCorner lam rho hcompat j) := by rfl

theorem ptVal_ptI_eq {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    (lam rho : YoungDiagram) (i : Fin (remCount lam rho)) :
    ptVal q t (ptI lam rho i) = q⁻¹ * t * ptVal q t (ptR lam rho i) :=
  ptVal_ptUL_eq hq ht (remCorner lam rho i)

theorem ptVal_ptSbar_eq {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho + 1)) :
    ptVal q t (ptSbar lam rho hcompat j) = q⁻¹ * t * ptVal q t (ptO lam rho hcompat j) :=
  ptVal_ptUL_eq hq ht (addCorner lam rho hcompat j)

theorem ptVal_ptR_transpose {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (i : Fin (remCount lam rho)) :
    ptVal t q (ptR rho.transpose lam.transpose (i.rev.cast (remCount_transpose lam rho).symm)) =
      ptVal q⁻¹ t⁻¹ (ptR lam rho i) := by
  rw [ptR_def, remCorner_transpose, Fin.rev_rev, ptLR_swap, ← ptVal_inv_eq_swap, ptR_def]

theorem ptVal_ptI_transpose {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (i : Fin (remCount lam rho)) :
    ptVal t q (ptI rho.transpose lam.transpose (i.rev.cast (remCount_transpose lam rho).symm)) =
      ptVal q⁻¹ t⁻¹ (ptI lam rho i) := by
  rw [ptI_def, remCorner_transpose, Fin.rev_rev, ptUL_swap, ← ptVal_inv_eq_swap, ptI_def]

theorem ptVal_ptO_transpose {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (j : Fin (remCount lam rho + 1)) :
    ptVal t q (ptO rho.transpose lam.transpose (isCompatiblePair_transpose hcompat)
      (j.rev.cast (congrArg (· + 1) (remCount_transpose lam rho).symm))) =
      ptVal q⁻¹ t⁻¹ (ptO lam rho hcompat j) := by
  rw [ptO_def, addCorner_transpose, Fin.rev_rev, ptLR_swap, ← ptVal_inv_eq_swap, ptO_def]

theorem ptVal_ptSbar_transpose {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (j : Fin (remCount lam rho + 1)) :
    ptVal t q (ptSbar rho.transpose lam.transpose (isCompatiblePair_transpose hcompat)
      (j.rev.cast (congrArg (· + 1) (remCount_transpose lam rho).symm))) =
      ptVal q⁻¹ t⁻¹ (ptSbar lam rho hcompat j) := by
  rw [ptSbar_def, addCorner_transpose, Fin.rev_rev, ptUL_swap, ← ptVal_inv_eq_swap, ptSbar_def]

/-! ### 3. Forward and Backward Local Probabilities (Eqs. (4.1)–(4.2)) -/

/-- Forward local probability `p_{R, S} = 𝒫_{λ, ρ}(μ^{(R)} → ν^{(S)})` (eq. (4.1)). -/
def fwdProbIdx {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) : K :=
  (∏ s ∈ S,
      (∏ i ∈ Rᶜ, (ptVal q t (ptO lam rho hcompat s) - ptVal q t (ptI lam rho i))) /
      (∏ j ∈ Sᶜ, (ptVal q t (ptO lam rho hcompat s) - ptVal q t (ptO lam rho hcompat j)))) *
  (∏ r ∈ R,
      (∏ j ∈ Sᶜ, (ptVal q t (ptR lam rho r) - ptVal q t (ptO lam rho hcompat j))) /
      (∏ i ∈ Rᶜ, (ptVal q t (ptR lam rho r) - ptVal q t (ptI lam rho i))))

/-- Backward local probability `p̄_{R, S} = 𝒫̄_{λ, ρ}(μ^{(R)} ← ν^{(S)})` (eq. (4.2)). -/
def bwdProbIdx {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) : K :=
  (∏ s ∈ S,
      (∏ i ∈ Rᶜ, (ptVal q t (ptSbar lam rho hcompat s) - ptVal q t (ptI lam rho i))) /
      (∏ j ∈ Sᶜ, (ptVal q t (ptSbar lam rho hcompat s) - ptVal q t (ptO lam rho hcompat j)))) *
  (∏ r ∈ R,
      (∏ j ∈ Sᶜ, (ptVal q t (ptI lam rho r) - ptVal q t (ptO lam rho hcompat j))) /
      (∏ i ∈ Rᶜ, (ptVal q t (ptI lam rho r) - ptVal q t (ptI lam rho i))))

theorem fwdProbIdx_def {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    fwdProbIdx q t lam rho hcompat R S =
      (∏ s ∈ S,
          (∏ i ∈ Rᶜ, (ptVal q t (ptO lam rho hcompat s) - ptVal q t (ptI lam rho i))) /
          (∏ j ∈ Sᶜ, (ptVal q t (ptO lam rho hcompat s) - ptVal q t (ptO lam rho hcompat j)))) *
      (∏ r ∈ R,
          (∏ j ∈ Sᶜ, (ptVal q t (ptR lam rho r) - ptVal q t (ptO lam rho hcompat j))) /
          (∏ i ∈ Rᶜ, (ptVal q t (ptR lam rho r) - ptVal q t (ptI lam rho i)))) := by
  rfl

theorem bwdProbIdx_def {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    bwdProbIdx q t lam rho hcompat R S =
      (∏ s ∈ S,
          (∏ i ∈ Rᶜ, (ptVal q t (ptSbar lam rho hcompat s) - ptVal q t (ptI lam rho i))) /
          (∏ j ∈ Sᶜ, (ptVal q t (ptSbar lam rho hcompat s) - ptVal q t (ptO lam rho hcompat j)))) *
      (∏ r ∈ R,
          (∏ j ∈ Sᶜ, (ptVal q t (ptI lam rho r) - ptVal q t (ptO lam rho hcompat j))) /
          (∏ i ∈ Rᶜ, (ptVal q t (ptI lam rho r) - ptVal q t (ptI lam rho i)))) := by
  rfl

@[simp]
theorem fwdProbIdx_empty_empty {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) :
    fwdProbIdx q t lam rho hcompat ∅ ∅ = 1 := by
  simp [fwdProbIdx_def]

@[simp]
theorem bwdProbIdx_empty_empty {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) :
    bwdProbIdx q t lam rho hcompat ∅ ∅ = 1 := by
  simp [bwdProbIdx_def]

/-- Under generic `(q, t)`, every factor in `fwdProbIdx` is nonzero, hence `fwdProbIdx ≠ 0`. -/
theorem fwdProbIdx_ne_zero {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    fwdProbIdx q t lam rho hcompat R S ≠ 0 := by
  rw [fwdProbIdx_def]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun s hs => ?_)
    (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
  · refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    · by_cases hsi : s.1 ≤ i.1
      · exact ptVal_sub_ne_zero_of_ptLt hqt (ptLt_O_I hcompat hsi)
      · exact ptVal_sub_ne_zero_of_ptLt_symm hqt (ptLt_I_O hcompat (by omega))
    · have hne : s ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hs)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ptVal_sub_ne_zero_of_ptLt hqt (ptLt_O_O hcompat hlt)
      · exact ptVal_sub_ne_zero_of_ptLt_symm hqt (ptLt_O_O hcompat hgt)
  · refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
    · by_cases hrj : r.1 < j.1
      · exact ptVal_sub_ne_zero_of_ptLt hqt (ptLt_R_O hcompat hrj)
      · exact ptVal_sub_ne_zero_of_ptLt_symm hqt (ptLt_O_R hcompat (by omega))
    · have hne : r ≠ i := fun h => (Finset.mem_compl.mp hi) (h ▸ hr)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ptVal_sub_ne_zero_of_ptLt hqt (ptLt_R_I hlt)
      · exact ptVal_sub_ne_zero_of_ptLt_symm hqt (ptLt_I_R hgt)

/-- Under generic `(q, t)`, every factor in `bwdProbIdx` is nonzero, hence `bwdProbIdx ≠ 0`. -/
theorem bwdProbIdx_ne_zero {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    bwdProbIdx q t lam rho hcompat R S ≠ 0 := by
  rw [bwdProbIdx_def]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun s hs => ?_)
    (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
  · refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    · by_cases hsi : s.1 ≤ i.1
      · exact ptVal_sub_ne_zero_of_ptLt hqt (ptLt_Sbar_I hcompat hsi)
      · exact ptVal_sub_ne_zero_of_ptLt_symm hqt (ptLt_I_Sbar hcompat (by omega))
    · have hne : s ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hs)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ptVal_sub_ne_zero_of_ptLt hqt (ptLt_Sbar_O hcompat hlt)
      · exact ptVal_sub_ne_zero_of_ptLt_symm hqt (ptLt_O_Sbar hcompat hgt)
  · refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
    · by_cases hrj : r.1 < j.1
      · exact ptVal_sub_ne_zero_of_ptLt hqt (ptLt_I_O hcompat hrj)
      · exact ptVal_sub_ne_zero_of_ptLt_symm hqt (ptLt_O_I hcompat (by omega))
    · have hne : r ≠ i := fun h => (Finset.mem_compl.mp hi) (h ▸ hr)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ptVal_sub_ne_zero_of_ptLt hqt (ptLt_I_I hlt)
      · exact ptVal_sub_ne_zero_of_ptLt_symm hqt (ptLt_I_I hgt)

/-! ### 4. Partition-Level Probabilities and Lemma 4.5 (`lem:inverting q and t`) -/

/-- Index subset `R ⊆ Fin d` of removable corners missing from `mu` in `lam ⊓ rho`. -/
def remIdxOf (lam rho mu : YoungDiagram) : Finset (Fin (remCount lam rho)) :=
  Finset.univ.filter fun i => remCorner lam rho i ∈ (lam ⊓ rho).cells \ mu.cells

/-- Index subset `S ⊆ Fin (d + 1)` of addable corners present in `nu \ (lam ⊔ rho)`. -/
def addIdxOf (lam rho nu : YoungDiagram) (hcompat : IsCompatiblePair lam rho) :
    Finset (Fin (remCount lam rho + 1)) :=
  Finset.univ.filter fun j => addCorner lam rho hcompat j ∈ nu.cells \ (lam ⊔ rho).cells

theorem remIdxOf_muOfIdx (lam rho : YoungDiagram) (R : Finset (Fin (remCount lam rho))) :
    remIdxOf lam rho (muOfIdx lam rho R) = R := by
  ext i; simp only [remIdxOf, Finset.mem_filter, Finset.mem_univ, true_and, muOfIdx_def]
  have hsub : R.image (remCorner lam rho) ⊆ removableCorners lam rho := fun _ hc => by
    rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩; exact remCorner_mem lam rho k
  rw [muOfCorners_sdiff_eq hsub, Finset.mem_image]
  exact ⟨fun ⟨_, hk, h⟩ => remCorner_injective lam rho h ▸ hk, fun hi => ⟨i, hi, rfl⟩⟩

theorem addIdxOf_nuOfIdx (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) :
    addIdxOf lam rho (nuOfIdx lam rho hcompat S) hcompat = S := by
  ext j; simp only [addIdxOf, Finset.mem_filter, Finset.mem_univ, true_and, nuOfIdx_def]
  have hsub : S.image (addCorner lam rho hcompat) ⊆ addableCorners lam rho := fun _ hc => by
    rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩; exact addCorner_mem lam rho hcompat k
  rw [nuOfCorners_sdiff_eq hsub, Finset.mem_image]
  exact ⟨fun ⟨_, hk, h⟩ => addCorner_injective lam rho hcompat h ▸ hk, fun hj => ⟨j, hj, rfl⟩⟩

theorem muOfIdx_remIdxOf {lam rho mu : YoungDiagram}
    (h1 : lam.InterlacedBy mu) (h2 : rho.IsVerticalStrip mu) :
    muOfIdx lam rho (remIdxOf lam rho mu) = mu := by
  have hmem : mu ∈ DSet lam rho ((lam ⊓ rho).cells \ mu.cells).card :=
    mem_DSet.mpr ⟨h1, h2, rfl⟩
  obtain ⟨⟨R, _⟩, heq⟩ := (muOfIdxEquiv lam rho (isCompatiblePair_of_down h1 h2) _).surjective
    ⟨mu, hmem⟩
  have hmu : muOfIdx lam rho R = mu := by
    simpa only [muOfIdxEquiv_apply] using congrArg Subtype.val heq
  rw [← hmu, remIdxOf_muOfIdx]

theorem nuOfIdx_addIdxOf {lam rho nu : YoungDiagram}
    (h1 : nu.IsVerticalStrip lam) (h2 : nu.InterlacedBy rho) :
    nuOfIdx lam rho (isCompatiblePair_of_up h1 h2)
      (addIdxOf lam rho nu (isCompatiblePair_of_up h1 h2)) = nu := by
  have hcompat := isCompatiblePair_of_up h1 h2
  have hmem : nu ∈ USet lam rho (nu.cells \ (lam ⊔ rho).cells).card :=
    mem_USet.mpr ⟨h1, h2, rfl⟩
  obtain ⟨⟨S, _⟩, heq⟩ := (nuOfIdxEquiv lam rho hcompat _).surjective ⟨nu, hmem⟩
  have hnu : nuOfIdx lam rho hcompat S = nu := by
    simpa only [nuOfIdxEquiv_apply] using congrArg Subtype.val heq
  have hS : addIdxOf lam rho nu hcompat = S := by rw [← hnu, addIdxOf_nuOfIdx]
  rw [hS, hnu]

theorem card_remIdxOf {lam rho mu : YoungDiagram}
    (h1 : lam.InterlacedBy mu) (h2 : rho.IsVerticalStrip mu) :
    (remIdxOf lam rho mu).card = ((lam ⊓ rho).cells \ mu.cells).card := by
  have hmem : mu ∈ DSet lam rho ((lam ⊓ rho).cells \ mu.cells).card := mem_DSet.mpr ⟨h1, h2, rfl⟩
  obtain ⟨⟨R, hR⟩, heq⟩ := (muOfIdxEquiv lam rho (isCompatiblePair_of_down h1 h2) _).surjective
    ⟨mu, hmem⟩
  have hmu : muOfIdx lam rho R = mu := by
    simpa only [muOfIdxEquiv_apply] using congrArg Subtype.val heq
  have hR' : remIdxOf lam rho mu = R := by rw [← hmu, remIdxOf_muOfIdx]
  rw [hR', hR]

theorem card_addIdxOf {lam rho nu : YoungDiagram}
    (h1 : nu.IsVerticalStrip lam) (h2 : nu.InterlacedBy rho) :
    (addIdxOf lam rho nu (isCompatiblePair_of_up h1 h2)).card =
      (nu.cells \ (lam ⊔ rho).cells).card := by
  have hcompat := isCompatiblePair_of_up h1 h2
  have hmem : nu ∈ USet lam rho (nu.cells \ (lam ⊔ rho).cells).card := mem_USet.mpr ⟨h1, h2, rfl⟩
  obtain ⟨⟨S, hS⟩, heq⟩ := (nuOfIdxEquiv lam rho hcompat _).surjective ⟨nu, hmem⟩
  have hnu : nuOfIdx lam rho hcompat S = nu := by
    simpa only [nuOfIdxEquiv_apply] using congrArg Subtype.val heq
  have hS' : addIdxOf lam rho nu hcompat = S := by rw [← hnu, addIdxOf_nuOfIdx]
  rw [hS', hS]

/-- The local strip-compatibility quadruple `μ ≺ λ ≺' ν` and `μ ≺' ρ ≺ ν`. -/
def IsValidLocalQuad (lam rho mu nu : YoungDiagram) : Prop :=
  lam.InterlacedBy mu ∧ rho.IsVerticalStrip mu ∧ nu.IsVerticalStrip lam ∧ nu.InterlacedBy rho

theorem isValidLocalQuad_iff (lam rho mu nu : YoungDiagram) :
    IsValidLocalQuad lam rho mu nu ↔
      lam.InterlacedBy mu ∧ rho.IsVerticalStrip mu ∧
        nu.IsVerticalStrip lam ∧ nu.InterlacedBy rho :=
  Iff.rfl

/-- Computable decidability of `IsValidLocalQuad`. -/
instance instDecidableIsValidLocalQuad (lam rho mu nu : YoungDiagram) :
    Decidable (IsValidLocalQuad lam rho mu nu) := by
  set N := max (max (lam.colLen 0) (rho.colLen 0)) (max (mu.colLen 0) (nu.colLen 0)) + 1
  refine decidable_of_iff
    (∀ i < N, (lam.rowLen (i + 1) ≤ mu.rowLen i ∧ mu.rowLen i ≤ lam.rowLen i) ∧
      (mu.rowLen i ≤ rho.rowLen i ∧ rho.rowLen i ≤ mu.rowLen i + 1) ∧
      (lam.rowLen i ≤ nu.rowLen i ∧ nu.rowLen i ≤ lam.rowLen i + 1) ∧
      (nu.rowLen (i + 1) ≤ rho.rowLen i ∧ rho.rowLen i ≤ nu.rowLen i)) ?_
  rw [isValidLocalQuad_iff, interlacedBy_iff, isVerticalStrip_iff, isVerticalStrip_iff,
    interlacedBy_iff]
  constructor
  · intro h
    have hall : ∀ i, (lam.rowLen (i + 1) ≤ mu.rowLen i ∧ mu.rowLen i ≤ lam.rowLen i) ∧
        (mu.rowLen i ≤ rho.rowLen i ∧ rho.rowLen i ≤ mu.rowLen i + 1) ∧
        (lam.rowLen i ≤ nu.rowLen i ∧ nu.rowLen i ≤ lam.rowLen i + 1) ∧
        (nu.rowLen (i + 1) ≤ rho.rowLen i ∧ rho.rowLen i ≤ nu.rowLen i) := fun i => by
      by_cases hi : i < N
      · exact h i hi
      · have h1 : lam.rowLen (i + 1) = 0 := rowLen_eq_zero_of_colLen_le (by omega)
        have h2 : lam.rowLen i = 0 := rowLen_eq_zero_of_colLen_le (by omega)
        have h3 : rho.rowLen i = 0 := rowLen_eq_zero_of_colLen_le (by omega)
        have h4 : mu.rowLen i = 0 := rowLen_eq_zero_of_colLen_le (by omega)
        have h5 : nu.rowLen (i + 1) = 0 := rowLen_eq_zero_of_colLen_le (by omega)
        have h6 : nu.rowLen i = 0 := rowLen_eq_zero_of_colLen_le (by omega)
        omega
    exact ⟨fun i => (hall i).1, fun i => (hall i).2.1, fun i => (hall i).2.2.1,
      fun i => (hall i).2.2.2⟩
  · intro ⟨h1, h2, h3, h4⟩ i _
    exact ⟨h1 i, h2 i, h3 i, h4 i⟩

theorem IsValidLocalQuad.isCompatiblePair {lam rho mu nu : YoungDiagram}
    (h : IsValidLocalQuad lam rho mu nu) : IsCompatiblePair lam rho :=
  isCompatiblePair_of_down h.1 h.2.1

/-- Partition-level forward probability `𝒫_{λ, ρ}(μ → ν)[q, t]`, equal to `0` outside the valid
strip domain `μ ≺ λ ≺' ν` and `μ ≺' ρ ≺ ν`. -/
def fwdProb {K : Type*} [Field K] (q t : K) (lam rho mu nu : YoungDiagram) : K :=
  if h : IsValidLocalQuad lam rho mu nu then
    fwdProbIdx q t lam rho h.isCompatiblePair (remIdxOf lam rho mu)
      (addIdxOf lam rho nu h.isCompatiblePair)
  else 0

/-- Partition-level backward probability `𝒫̄_{λ, ρ}(μ ← ν)[q, t]`, equal to `0` outside the valid
strip domain `μ ≺ λ ≺' ν` and `μ ≺' ρ ≺ ν`. -/
def bwdProb {K : Type*} [Field K] (q t : K) (lam rho mu nu : YoungDiagram) : K :=
  if h : IsValidLocalQuad lam rho mu nu then
    bwdProbIdx q t lam rho h.isCompatiblePair (remIdxOf lam rho mu)
      (addIdxOf lam rho nu h.isCompatiblePair)
  else 0

theorem fwdProb_def {K : Type*} [Field K] (q t : K) (lam rho mu nu : YoungDiagram) :
    fwdProb q t lam rho mu nu =
      if h : IsValidLocalQuad lam rho mu nu then
        fwdProbIdx q t lam rho h.isCompatiblePair (remIdxOf lam rho mu)
          (addIdxOf lam rho nu h.isCompatiblePair)
      else 0 := by rfl

theorem bwdProb_def {K : Type*} [Field K] (q t : K) (lam rho mu nu : YoungDiagram) :
    bwdProb q t lam rho mu nu =
      if h : IsValidLocalQuad lam rho mu nu then
        bwdProbIdx q t lam rho h.isCompatiblePair (remIdxOf lam rho mu)
          (addIdxOf lam rho nu h.isCompatiblePair)
      else 0 := by rfl

@[simp]
theorem fwdProb_muOfIdx_nuOfIdx {K : Type*} [Field K] (q t : K)
    {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    fwdProb q t lam rho (muOfIdx lam rho R) (nuOfIdx lam rho hcompat S) =
      fwdProbIdx q t lam rho hcompat R S := by
  have hm := mem_DSet.mp (muOfIdx_mem_DSet hcompat R)
  have hn := mem_USet.mp (nuOfIdx_mem_USet hcompat S)
  rw [fwdProb_def]
  split_ifs with h
  · rw [remIdxOf_muOfIdx, addIdxOf_nuOfIdx]
  · exact absurd ⟨hm.1, hm.2.1, hn.1, hn.2.1⟩ h

@[simp]
theorem bwdProb_muOfIdx_nuOfIdx {K : Type*} [Field K] (q t : K)
    {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    bwdProb q t lam rho (muOfIdx lam rho R) (nuOfIdx lam rho hcompat S) =
      bwdProbIdx q t lam rho hcompat R S := by
  have hm := mem_DSet.mp (muOfIdx_mem_DSet hcompat R)
  have hn := mem_USet.mp (nuOfIdx_mem_USet hcompat S)
  rw [bwdProb_def]
  split_ifs with h
  · rw [remIdxOf_muOfIdx, addIdxOf_nuOfIdx]
  · exact absurd ⟨hm.1, hm.2.1, hn.1, hn.2.1⟩ h

/-- Order-reversing equivalence `Fin m ≃ Fin n` given `m = n`, used to reindex corners under
transposition `(λ, ρ) ↦ (ρ', λ')`. -/
def revCastEquiv {m n : ℕ} (h : m = n) : Fin m ≃ Fin n :=
  Fin.revPerm.trans (finCongr h)

private theorem prod_compl_image_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M : Type*} [CommMonoid M]
    (e : α ≃ β) (A : Finset α) {f : α → M} {g : β → M} (hfg : ∀ x, f x = g (e x)) :
    ∏ x ∈ Aᶜ, f x = ∏ y ∈ (A.map e.toEmbedding)ᶜ, g y := by
  refine Finset.prod_bij (fun x _ => e x) (fun x hx => ?_) (fun _ _ _ _ h => e.injective h)
    (fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩) (fun x _ => hfg x)
  · simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding] at hx ⊢
    rintro ⟨x', hx', he⟩; exact hx (e.injective he ▸ hx')
  · simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding] at hy ⊢
    intro hm; exact hy ⟨e.symm y, hm, e.apply_symm_apply y⟩

/-- Index-level form of Lemma 4.5 (`lem:inverting q and t`) for forward probabilities. -/
theorem fwdProbIdx_inv_eq_transpose {K : Type*} [Field K] (q t : K)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    fwdProbIdx q⁻¹ t⁻¹ lam rho hcompat R S =
      fwdProbIdx t q rho.transpose lam.transpose (isCompatiblePair_transpose hcompat)
        (R.map (revCastEquiv (remCount_transpose lam rho).symm).toEmbedding)
        (S.map
          (revCastEquiv (congrArg (· + 1) (remCount_transpose lam rho).symm)).toEmbedding) := by
  set eR := revCastEquiv (remCount_transpose lam rho).symm
  set eS := revCastEquiv (congrArg (· + 1) (remCount_transpose lam rho).symm)
  have hO : ∀ s, ptVal t q (ptO rho.transpose lam.transpose
      (isCompatiblePair_transpose hcompat) (eS s)) = ptVal q⁻¹ t⁻¹ (ptO lam rho hcompat s) :=
    fun s => ptVal_ptO_transpose q t lam rho hcompat s
  have hR : ∀ r, ptVal t q (ptR rho.transpose lam.transpose (eR r)) =
      ptVal q⁻¹ t⁻¹ (ptR lam rho r) := fun r => ptVal_ptR_transpose q t lam rho r
  have hI : ∀ i, ptVal t q (ptI rho.transpose lam.transpose (eR i)) =
      ptVal q⁻¹ t⁻¹ (ptI lam rho i) := fun i => ptVal_ptI_transpose q t lam rho i
  rw [fwdProbIdx_def, fwdProbIdx_def]
  congr 1
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun s _ => ?_
    congr 1
    · exact prod_compl_image_equiv eR R fun i => by
        rw [Equiv.coe_toEmbedding, hO s, hI i]
    · exact prod_compl_image_equiv eS S fun j => by
        rw [Equiv.coe_toEmbedding, hO s, hO j]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    · exact prod_compl_image_equiv eS S fun j => by
        rw [Equiv.coe_toEmbedding, hR r, hO j]
    · exact prod_compl_image_equiv eR R fun i => by
        rw [Equiv.coe_toEmbedding, hR r, hI i]

/-- Index-level form of Lemma 4.5 (`lem:inverting q and t`) for backward probabilities. -/
theorem bwdProbIdx_inv_eq_transpose {K : Type*} [Field K] (q t : K)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    bwdProbIdx q⁻¹ t⁻¹ lam rho hcompat R S =
      bwdProbIdx t q rho.transpose lam.transpose (isCompatiblePair_transpose hcompat)
        (R.map (revCastEquiv (remCount_transpose lam rho).symm).toEmbedding)
        (S.map
          (revCastEquiv (congrArg (· + 1) (remCount_transpose lam rho).symm)).toEmbedding) := by
  set eR := revCastEquiv (remCount_transpose lam rho).symm
  set eS := revCastEquiv (congrArg (· + 1) (remCount_transpose lam rho).symm)
  have hSb : ∀ s, ptVal t q (ptSbar rho.transpose lam.transpose
      (isCompatiblePair_transpose hcompat) (eS s)) = ptVal q⁻¹ t⁻¹ (ptSbar lam rho hcompat s) :=
    fun s => ptVal_ptSbar_transpose q t lam rho hcompat s
  have hO : ∀ j, ptVal t q (ptO rho.transpose lam.transpose
      (isCompatiblePair_transpose hcompat) (eS j)) = ptVal q⁻¹ t⁻¹ (ptO lam rho hcompat j) :=
    fun j => ptVal_ptO_transpose q t lam rho hcompat j
  have hI : ∀ i, ptVal t q (ptI rho.transpose lam.transpose (eR i)) =
      ptVal q⁻¹ t⁻¹ (ptI lam rho i) := fun i => ptVal_ptI_transpose q t lam rho i
  rw [bwdProbIdx_def, bwdProbIdx_def]
  congr 1
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun s _ => ?_
    congr 1
    · exact prod_compl_image_equiv eR R fun i => by
        rw [Equiv.coe_toEmbedding, hSb s, hI i]
    · exact prod_compl_image_equiv eS S fun j => by
        rw [Equiv.coe_toEmbedding, hSb s, hO j]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    · exact prod_compl_image_equiv eS S fun j => by
        rw [Equiv.coe_toEmbedding, hI r, hO j]
    · exact prod_compl_image_equiv eR R fun i => by
        rw [Equiv.coe_toEmbedding, hI r, hI i]

/-- Lemma 4.5 (`lem:inverting q and t`), forward part:
`𝒫_{λ, ρ}(μ → ν)[q⁻¹, t⁻¹] = 𝒫_{ρ', λ'}(μ' → ν')[t, q]`. -/
theorem fwdProb_inv_eq_transpose {K : Type*} [Field K] (q t : K) (lam rho mu nu : YoungDiagram) :
    fwdProb q⁻¹ t⁻¹ lam rho mu nu =
      fwdProb t q rho.transpose lam.transpose mu.transpose nu.transpose := by
  have hiff : IsValidLocalQuad lam rho mu nu ↔
      IsValidLocalQuad rho.transpose lam.transpose mu.transpose nu.transpose := by
    simp only [isValidLocalQuad_iff, isVerticalStrip_iff_interlacedBy_transpose,
      transpose_transpose]
    tauto
  by_cases h : IsValidLocalQuad lam rho mu nu
  · have hcompat := isCompatiblePair_of_down h.1 h.2.1
    set R := remIdxOf lam rho mu
    set S := addIdxOf lam rho nu hcompat
    have hmu : mu = muOfIdx lam rho R := (muOfIdx_remIdxOf h.1 h.2.1).symm
    have hnu : nu = nuOfIdx lam rho hcompat S := (nuOfIdx_addIdxOf h.2.2.1 h.2.2.2).symm
    rw [hmu, hnu, muOfIdx_transpose, nuOfIdx_transpose, fwdProb_muOfIdx_nuOfIdx,
      fwdProb_muOfIdx_nuOfIdx, fwdProbIdx_inv_eq_transpose]
    congr 1 <;> (ext x; simp [revCastEquiv, Finset.mem_image, Finset.mem_map])
  · have h' : ¬ IsValidLocalQuad rho.transpose lam.transpose mu.transpose nu.transpose :=
      fun ht => h (hiff.mpr ht)
    simp only [fwdProb_def, h, h', ↓reduceDIte]

/-- Lemma 4.5 (`lem:inverting q and t`), backward part:
`𝒫̄_{λ, ρ}(μ ← ν)[q⁻¹, t⁻¹] = 𝒫̄_{ρ', λ'}(μ' ← ν')[t, q]`. -/
theorem bwdProb_inv_eq_transpose {K : Type*} [Field K] (q t : K) (lam rho mu nu : YoungDiagram) :
    bwdProb q⁻¹ t⁻¹ lam rho mu nu =
      bwdProb t q rho.transpose lam.transpose mu.transpose nu.transpose := by
  have hiff : IsValidLocalQuad lam rho mu nu ↔
      IsValidLocalQuad rho.transpose lam.transpose mu.transpose nu.transpose := by
    simp only [isValidLocalQuad_iff, isVerticalStrip_iff_interlacedBy_transpose,
      transpose_transpose]
    tauto
  by_cases h : IsValidLocalQuad lam rho mu nu
  · have hcompat := isCompatiblePair_of_down h.1 h.2.1
    set R := remIdxOf lam rho mu
    set S := addIdxOf lam rho nu hcompat
    have hmu : mu = muOfIdx lam rho R := (muOfIdx_remIdxOf h.1 h.2.1).symm
    have hnu : nu = nuOfIdx lam rho hcompat S := (nuOfIdx_addIdxOf h.2.2.1 h.2.2.2).symm
    rw [hmu, hnu, muOfIdx_transpose, nuOfIdx_transpose, bwdProb_muOfIdx_nuOfIdx,
      bwdProb_muOfIdx_nuOfIdx, bwdProbIdx_inv_eq_transpose]
    congr 1 <;> (ext x; simp [revCastEquiv, Finset.mem_image, Finset.mem_map])
  · have h' : ¬ IsValidLocalQuad rho.transpose lam.transpose mu.transpose nu.transpose :=
      fun ht => h (hiff.mpr ht)
    simp only [bwdProb_def, h, h', ↓reduceDIte]

/-! ### 5. Factorization `p = τ · ζ` and `p̄ = τ̄ · ζ̄` (Eqs. (4.4)–(4.6)) -/

/-- Exponent of `S_s` (and `S̄_s`) in `τ_{R, S}` (eq. (4.6)). -/
def expS {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) (s : Fin (d + 1)) : ℤ :=
  ((Rᶜ.filter fun i => s.1 ≤ i.1).card : ℤ) - ((Sᶜ.filter fun j => s.1 < j.1).card : ℤ)

/-- Exponent of `R_r` (and `R̄_r`) in `τ_{R, S}` (eq. (4.6)). -/
def expR {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) (r : Fin d) : ℤ :=
  ((Sᶜ.filter fun j => r.1 < j.1).card : ℤ) - ((Rᶜ.filter fun i => r.1 < i.1).card : ℤ)

/-- Exponent of `-O_j` in `τ_{R, S}` (eq. (4.6)). -/
def expO {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) (j : Fin (d + 1)) : ℤ :=
  ((R.filter fun r => j.1 ≤ r.1).card : ℤ) - ((S.filter fun s => j.1 < s.1).card : ℤ)

/-- Exponent of `-I_i` in `τ_{R, S}` (eq. (4.6)). -/
def expI {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) (i : Fin d) : ℤ :=
  ((S.filter fun s => i.1 < s.1).card : ℤ) - ((R.filter fun r => i.1 < r.1).card : ℤ)

/-- Monomial factor `τ_{R, S}` in eq. (4.6). -/
def tauIdx {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) : K :=
  (∏ s ∈ S, (ptVal q t (ptO lam rho hcompat s)) ^ expS R S s) *
  (∏ r ∈ R, (ptVal q t (ptR lam rho r)) ^ expR R S r) *
  (∏ j ∈ Sᶜ, (-ptVal q t (ptO lam rho hcompat j)) ^ expO R S j) *
  (∏ i ∈ Rᶜ, (-ptVal q t (ptI lam rho i)) ^ expI R S i)

/-- Companion monomial factor `τ̄_{R, S}` in eq. (4.6). -/
def tauBarIdx {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) : K :=
  (∏ s ∈ S, (ptVal q t (ptSbar lam rho hcompat s)) ^ expS R S s) *
  (∏ r ∈ R, (ptVal q t (ptI lam rho r)) ^ expR R S r) *
  (∏ j ∈ Sᶜ, (-ptVal q t (ptO lam rho hcompat j)) ^ expO R S j) *
  (∏ i ∈ Rᶜ, (-ptVal q t (ptI lam rho i)) ^ expI R S i)

/-- Rational binomial factor `ζ_{R, S}` in eq. (4.5). -/
def zetaIdx {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) : K :=
  ((∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => s.1 ≤ i.1),
      (1 - ptVal q t (ptI lam rho i) / ptVal q t (ptO lam rho hcompat s))) *
   (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => i.1 < s.1),
      (1 - ptVal q t (ptO lam rho hcompat s) / ptVal q t (ptI lam rho i))) *
   (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => r.1 < j.1),
      (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptR lam rho r))) *
   (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => j.1 ≤ r.1),
      (1 - ptVal q t (ptR lam rho r) / ptVal q t (ptO lam rho hcompat j)))) /
  ((∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => s.1 < j.1),
      (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptO lam rho hcompat s))) *
   (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => j.1 < s.1),
      (1 - ptVal q t (ptO lam rho hcompat s) / ptVal q t (ptO lam rho hcompat j))) *
   (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => r.1 < i.1),
      (1 - ptVal q t (ptI lam rho i) / ptVal q t (ptR lam rho r))) *
   (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => i.1 < r.1),
      (1 - ptVal q t (ptR lam rho r) / ptVal q t (ptI lam rho i))))

/-- Companion rational binomial factor `ζ̄_{R, S}` in eq. (4.5). -/
def zetaBarIdx {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) : K :=
  ((∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => s.1 ≤ i.1),
      (1 - ptVal q t (ptI lam rho i) / ptVal q t (ptSbar lam rho hcompat s))) *
   (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => i.1 < s.1),
      (1 - ptVal q t (ptSbar lam rho hcompat s) / ptVal q t (ptI lam rho i))) *
   (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => r.1 < j.1),
      (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptI lam rho r))) *
   (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => j.1 ≤ r.1),
      (1 - ptVal q t (ptI lam rho r) / ptVal q t (ptO lam rho hcompat j)))) /
  ((∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => s.1 < j.1),
      (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptSbar lam rho hcompat s))) *
   (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => j.1 < s.1),
      (1 - ptVal q t (ptSbar lam rho hcompat s) / ptVal q t (ptO lam rho hcompat j))) *
   (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => r.1 < i.1),
      (1 - ptVal q t (ptI lam rho i) / ptVal q t (ptI lam rho r))) *
   (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => i.1 < r.1),
      (1 - ptVal q t (ptI lam rho r) / ptVal q t (ptI lam rho i))))

private theorem prod_sub_split {α β K : Type*} [Field K]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)]
    (f : α → K) (g : β → K) (hf : ∀ a ∈ A, f a ≠ 0) (hg : ∀ b ∈ B, g b ≠ 0) :
    (∏ a ∈ A, ∏ b ∈ B, (f a - g b)) =
      (∏ a ∈ A, (f a) ^ (B.filter fun b => P a b).card) *
      (∏ b ∈ B, (-g b) ^ (A.filter fun a => ¬ P a b).card) *
      (∏ a ∈ A, ∏ b ∈ B.filter (fun b => P a b), (1 - g b / f a)) *
      (∏ a ∈ A, ∏ b ∈ B.filter (fun b => ¬ P a b), (1 - f a / g b)) := by
  have h1 : ∀ a ∈ A, (∏ b ∈ B, (f a - g b)) =
      (∏ b ∈ B.filter (fun b => P a b), (f a - g b)) *
      (∏ b ∈ B.filter (fun b => ¬ P a b), (f a - g b)) := fun a _ =>
    (Finset.prod_filter_mul_prod_filter_not B (P a) _).symm
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
  have hpos : (∏ a ∈ A, ∏ b ∈ B.filter (fun b => P a b), (f a - g b)) =
      (∏ a ∈ A, (f a) ^ (B.filter fun b => P a b).card) *
      (∏ a ∈ A, ∏ b ∈ B.filter (fun b => P a b), (1 - g b / f a)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    have hfa := hf a ha
    calc (∏ b ∈ B.filter (fun b => P a b), (f a - g b))
        = ∏ b ∈ B.filter (fun b => P a b), (f a * (1 - g b / f a)) :=
          Finset.prod_congr rfl fun b _ => by field_simp
      _ = (f a) ^ (B.filter fun b => P a b).card *
            ∏ b ∈ B.filter (fun b => P a b), (1 - g b / f a) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hneg : (∏ a ∈ A, ∏ b ∈ B.filter (fun b => ¬ P a b), (f a - g b)) =
      (∏ b ∈ B, (-g b) ^ (A.filter fun a => ¬ P a b).card) *
      (∏ a ∈ A, ∏ b ∈ B.filter (fun b => ¬ P a b), (1 - f a / g b)) := by
    have hpull : (∏ a ∈ A, ∏ b ∈ B.filter (fun b => ¬ P a b), (f a - g b)) =
        (∏ a ∈ A, ∏ b ∈ B.filter (fun b => ¬ P a b), (-g b)) *
        (∏ a ∈ A, ∏ b ∈ B.filter (fun b => ¬ P a b), (1 - f a / g b)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b hb => ?_
      have hgb := hg b (Finset.mem_filter.mp hb).1
      field_simp; ring
    rw [hpull]; congr 1
    have hswap : (∏ a ∈ A, ∏ b ∈ B.filter (fun b => ¬ P a b), (-g b)) =
        ∏ x ∈ (A ×ˢ B).filter (fun x => ¬ P x.1 x.2), (-g x.2) := by
      rw [Finset.prod_sigma', Finset.prod_bij (fun x _ => (x.1, x.2))]
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_filter] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1, hx.2.1⟩, hx.2.2⟩
      · intro x _ y _ h; cases x; cases y; cases h; rfl
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_product] at hy
        exact ⟨⟨y.1, y.2⟩, Finset.mem_sigma.mpr ⟨hy.1.1, Finset.mem_filter.mpr ⟨hy.1.2, hy.2⟩⟩, rfl⟩
      · intro _ _; rfl
    have hswap2 : (∏ b ∈ B, (-g b) ^ (A.filter fun a => ¬ P a b).card) =
        ∏ x ∈ (A ×ˢ B).filter (fun x => ¬ P x.1 x.2), (-g x.2) := by
      have hc : ∀ b ∈ B, (-g b) ^ (A.filter fun a => ¬ P a b).card =
          ∏ _a ∈ A.filter (fun a => ¬ P a b), (-g b) := fun b _ => (Finset.prod_const _).symm
      rw [Finset.prod_congr rfl hc, Finset.prod_sigma', Finset.prod_bij (fun x _ => (x.2, x.1))]
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_filter] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.2.1, hx.1⟩, hx.2.2⟩
      · intro x _ y _ h; cases x; cases y; cases h; rfl
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_product] at hy
        exact ⟨⟨y.2, y.1⟩, Finset.mem_sigma.mpr ⟨hy.1.2, Finset.mem_filter.mpr ⟨hy.1.1, hy.2⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hswap, hswap2]
  rw [hpos, hneg]; ring

private theorem prod_div_zpow_eq {α K : Type*} [Field K] (A : Finset α) (f : α → K)
    (hf : ∀ a ∈ A, f a ≠ 0) (m n : α → ℕ) :
    (∏ a ∈ A, (f a) ^ m a) / (∏ a ∈ A, (f a) ^ n a) =
      ∏ a ∈ A, (f a) ^ ((m a : ℤ) - (n a : ℤ)) := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [zpow_sub₀ (hf a ha), zpow_natCast, zpow_natCast]

private theorem prob_eq_tau_mul_zeta_aux {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))
    (pS : Fin (remCount lam rho + 1) → ℤ × ℤ) (pR : Fin (remCount lam rho) → ℤ × ℤ) :
    ((∏ s ∈ S,
        (∏ i ∈ Rᶜ, (ptVal q t (pS s) - ptVal q t (ptI lam rho i))) /
        (∏ j ∈ Sᶜ, (ptVal q t (pS s) - ptVal q t (ptO lam rho hcompat j)))) *
     (∏ r ∈ R,
        (∏ j ∈ Sᶜ, (ptVal q t (pR r) - ptVal q t (ptO lam rho hcompat j))) /
        (∏ i ∈ Rᶜ, (ptVal q t (pR r) - ptVal q t (ptI lam rho i))))) =
      ((∏ s ∈ S, (ptVal q t (pS s)) ^ expS R S s) *
       (∏ r ∈ R, (ptVal q t (pR r)) ^ expR R S r) *
       (∏ j ∈ Sᶜ, (-ptVal q t (ptO lam rho hcompat j)) ^ expO R S j) *
       (∏ i ∈ Rᶜ, (-ptVal q t (ptI lam rho i)) ^ expI R S i)) *
      (((∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => s.1 ≤ i.1),
          (1 - ptVal q t (ptI lam rho i) / ptVal q t (pS s))) *
        (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => i.1 < s.1),
          (1 - ptVal q t (pS s) / ptVal q t (ptI lam rho i))) *
        (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => r.1 < j.1),
          (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (pR r))) *
        (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => j.1 ≤ r.1),
          (1 - ptVal q t (pR r) / ptVal q t (ptO lam rho hcompat j)))) /
       ((∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => s.1 < j.1),
          (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (pS s))) *
        (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => j.1 < s.1),
          (1 - ptVal q t (pS s) / ptVal q t (ptO lam rho hcompat j))) *
        (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => r.1 < i.1),
          (1 - ptVal q t (ptI lam rho i) / ptVal q t (pR r))) *
        (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => i.1 < r.1),
          (1 - ptVal q t (pR r) / ptVal q t (ptI lam rho i))))) := by
  have hpv : ∀ p : ℤ × ℤ, ptVal q t p ≠ 0 := ptVal_ne_zero hq ht
  have hnpv : ∀ p : ℤ × ℤ, -ptVal q t p ≠ 0 := fun p => neg_ne_zero.mpr (hpv p)
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_div_comm]
  have hSI := prod_sub_split S Rᶜ (fun s i => s.1 ≤ i.1) (fun s => ptVal q t (pS s))
    (fun i => ptVal q t (ptI lam rho i)) (fun s _ => hpv _) (fun i _ => hpv _)
  have hSO := prod_sub_split S Sᶜ (fun s j => s.1 < j.1) (fun s => ptVal q t (pS s))
    (fun j => ptVal q t (ptO lam rho hcompat j)) (fun s _ => hpv _) (fun j _ => hpv _)
  have hRO := prod_sub_split R Sᶜ (fun r j => r.1 < j.1) (fun r => ptVal q t (pR r))
    (fun j => ptVal q t (ptO lam rho hcompat j)) (fun r _ => hpv _) (fun j _ => hpv _)
  have hRI := prod_sub_split R Rᶜ (fun r i => r.1 < i.1) (fun r => ptVal q t (pR r))
    (fun i => ptVal q t (ptI lam rho i)) (fun r _ => hpv _) (fun i _ => hpv _)
  have hSI_not : ∀ s : Fin (remCount lam rho + 1),
      Rᶜ.filter (fun i => ¬ s.1 ≤ i.1) = Rᶜ.filter (fun i => i.1 < s.1) := fun s =>
    Finset.filter_congr fun i _ => not_le
  have hSI_not' : ∀ i : Fin (remCount lam rho),
      S.filter (fun s => ¬ s.1 ≤ i.1) = S.filter (fun s => i.1 < s.1) := fun i =>
    Finset.filter_congr fun s _ => not_le
  have hSO_not : ∀ s ∈ S,
      Sᶜ.filter (fun j => ¬ s.1 < j.1) = Sᶜ.filter (fun j => j.1 < s.1) := fun s hs =>
    Finset.filter_congr fun j hj => by
      have hne : s ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hs)
      have : s.1 ≠ j.1 := fun h => hne (Fin.ext h)
      omega
  have hSO_not' : ∀ j ∈ Sᶜ,
      S.filter (fun s => ¬ s.1 < j.1) = S.filter (fun s => j.1 < s.1) := fun j hj =>
    Finset.filter_congr fun s hs => by
      have hne : s ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hs)
      have : s.1 ≠ j.1 := fun h => hne (Fin.ext h)
      omega
  have hRO_not : ∀ r : Fin (remCount lam rho),
      Sᶜ.filter (fun j => ¬ r.1 < j.1) = Sᶜ.filter (fun j => j.1 ≤ r.1) := fun r =>
    Finset.filter_congr fun j _ => not_lt
  have hRO_not' : ∀ j : Fin (remCount lam rho + 1),
      R.filter (fun r => ¬ r.1 < j.1) = R.filter (fun r => j.1 ≤ r.1) := fun j =>
    Finset.filter_congr fun r _ => not_lt
  have hRI_not : ∀ r ∈ R,
      Rᶜ.filter (fun i => ¬ r.1 < i.1) = Rᶜ.filter (fun i => i.1 < r.1) := fun r hr =>
    Finset.filter_congr fun i hi => by
      have hne : r ≠ i := fun h => (Finset.mem_compl.mp hi) (h ▸ hr)
      have : r.1 ≠ i.1 := fun h => hne (Fin.ext h)
      omega
  have hRI_not' : ∀ i ∈ Rᶜ,
      R.filter (fun r => ¬ r.1 < i.1) = R.filter (fun r => i.1 < r.1) := fun i hi =>
    Finset.filter_congr fun r hr => by
      have hne : r ≠ i := fun h => (Finset.mem_compl.mp hi) (h ▸ hr)
      have : r.1 ≠ i.1 := fun h => hne (Fin.ext h)
      omega
  rw [hSI, hSO, hRO, hRI]
  have hS_pow : (∏ s ∈ S, (ptVal q t (pS s)) ^ (Rᶜ.filter fun i => s.1 ≤ i.1).card) /
      (∏ s ∈ S, (ptVal q t (pS s)) ^ (Sᶜ.filter fun j => s.1 < j.1).card) =
      ∏ s ∈ S, (ptVal q t (pS s)) ^ expS R S s :=
    prod_div_zpow_eq S _ (fun s _ => hpv _) _ _
  have hR_pow : (∏ r ∈ R, (ptVal q t (pR r)) ^ (Sᶜ.filter fun j => r.1 < j.1).card) /
      (∏ r ∈ R, (ptVal q t (pR r)) ^ (Rᶜ.filter fun i => r.1 < i.1).card) =
      ∏ r ∈ R, (ptVal q t (pR r)) ^ expR R S r :=
    prod_div_zpow_eq R _ (fun r _ => hpv _) _ _
  have hO_pow : (∏ j ∈ Sᶜ, (-ptVal q t (ptO lam rho hcompat j)) ^
        (R.filter fun r => ¬ r.1 < j.1).card) /
      (∏ j ∈ Sᶜ, (-ptVal q t (ptO lam rho hcompat j)) ^
        (S.filter fun s => ¬ s.1 < j.1).card) =
      ∏ j ∈ Sᶜ, (-ptVal q t (ptO lam rho hcompat j)) ^ expO R S j := by
    rw [prod_div_zpow_eq Sᶜ _ (fun j _ => hnpv _)]
    refine Finset.prod_congr rfl fun j hj => by rw [hRO_not', hSO_not' j hj]; rfl
  have hI_pow : (∏ i ∈ Rᶜ, (-ptVal q t (ptI lam rho i)) ^
        (S.filter fun s => ¬ s.1 ≤ i.1).card) /
      (∏ i ∈ Rᶜ, (-ptVal q t (ptI lam rho i)) ^
        (R.filter fun r => ¬ r.1 < i.1).card) =
      ∏ i ∈ Rᶜ, (-ptVal q t (ptI lam rho i)) ^ expI R S i := by
    rw [prod_div_zpow_eq Rᶜ _ (fun i _ => hnpv _)]
    refine Finset.prod_congr rfl fun i hi => by rw [hSI_not', hRI_not' i hi]; rfl
  have hz1 : (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => ¬ s.1 ≤ i.1),
        (1 - ptVal q t (pS s) / ptVal q t (ptI lam rho i))) =
      ∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => i.1 < s.1),
        (1 - ptVal q t (pS s) / ptVal q t (ptI lam rho i)) :=
    Finset.prod_congr rfl fun s _ => by rw [hSI_not s]
  have hz2 : (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => ¬ r.1 < j.1),
        (1 - ptVal q t (pR r) / ptVal q t (ptO lam rho hcompat j))) =
      ∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => j.1 ≤ r.1),
        (1 - ptVal q t (pR r) / ptVal q t (ptO lam rho hcompat j)) :=
    Finset.prod_congr rfl fun r _ => by rw [hRO_not r]
  have hz3 : (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => ¬ s.1 < j.1),
        (1 - ptVal q t (pS s) / ptVal q t (ptO lam rho hcompat j))) =
      ∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => j.1 < s.1),
        (1 - ptVal q t (pS s) / ptVal q t (ptO lam rho hcompat j)) :=
    Finset.prod_congr rfl fun s hs => by rw [hSO_not s hs]
  have hz4 : (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => ¬ r.1 < i.1),
        (1 - ptVal q t (pR r) / ptVal q t (ptI lam rho i))) =
      ∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => i.1 < r.1),
        (1 - ptVal q t (pR r) / ptVal q t (ptI lam rho i)) :=
    Finset.prod_congr rfl fun r hr => by rw [hRI_not r hr]
  rw [hz1, hz2, hz3, hz4, ← hS_pow, ← hR_pow, ← hO_pow, ← hI_pow]
  have hrearr : ∀ (A1 B1 A2 B2 A3 B3 A4 B4 ZN1 ZN2 ZN3 ZN4 ZD1 ZD2 ZD3 ZD4 : K),
      (A1 * A4 * ZN1 * ZN2 * (A2 * A3 * ZN3 * ZN4)) /
        (B1 * B3 * ZD1 * ZD2 * (B2 * B4 * ZD3 * ZD4)) =
      (A1 / B1 * (A2 / B2) * (A3 / B3) * (A4 / B4)) *
        ((ZN1 * ZN2 * ZN3 * ZN4) / (ZD1 * ZD2 * ZD3 * ZD4)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp only [div_mul_div_comm]; congr 1 <;> ring
  exact hrearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Factorization `p_{R, S} = τ_{R, S} · ζ_{R, S}` (eq. (4.4)). -/
theorem fwdProbIdx_eq_tauIdx_mul_zetaIdx {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    fwdProbIdx q t lam rho hcompat R S =
      tauIdx q t lam rho hcompat R S * zetaIdx q t lam rho hcompat R S :=
  prob_eq_tau_mul_zeta_aux hq ht lam rho hcompat R S (ptO lam rho hcompat) (ptR lam rho)

/-- Factorization `p̄_{R, S} = τ̄_{R, S} · ζ̄_{R, S}` (eq. (4.4)). -/
theorem bwdProbIdx_eq_tauBarIdx_mul_zetaBarIdx {K : Type*} [Field K] {q t : K}
    (hq : q ≠ 0) (ht : t ≠ 0) (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    bwdProbIdx q t lam rho hcompat R S =
      tauBarIdx q t lam rho hcompat R S * zetaBarIdx q t lam rho hcompat R S :=
  prob_eq_tau_mul_zeta_aux hq ht lam rho hcompat R S (ptSbar lam rho hcompat) (ptI lam rho)

end Papers.arxiv_2403_16243
