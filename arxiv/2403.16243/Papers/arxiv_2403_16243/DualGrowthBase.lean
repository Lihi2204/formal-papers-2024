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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2403_16243.GrowthInsertion
public import Papers.arxiv_2403_16243.GrowthRules
public import Papers.arxiv_2403_16243.JackCases
public import Papers.arxiv_2403_16243.PathLimits

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_16243.HookFormula

/-!
# Global Dual Growth Probabilities, Compatibility, and Limits

This module establishes the foundational definitions, compatibility identities, and limit theorems
for global dual growth probabilities in Sections 4.4, 6.2, and 7 of Frieden and Schreier-Aigner
(`arXiv:2403.16243`), under standard Lean axioms:

- Global forward and backward probabilities `dualGrowthFwdProb`, `dualGrowthBwdProb`,
  `dRSKFwdProb`, `dRSKBwdProb`, and `dRSKPProb` (Definition 4.10), together with their transpose
  symmetries and nonnegativity.
- Continuous reduced extensions `fwdProbReduced`, `bwdProbReduced`, `dualGrowthFwdProbReduced`,
  `dualGrowthBwdProbReduced`, `dRSKFwdProbReduced`, and `dRSKBwdProbReduced` to `[0, 1)²`.
- Matrix and tableau-pair weights `matrixWeight`, `tableauMonomialX`, `tableauMonomialY`,
  `tableauPairWeight`, and content conservation `matrixWeight_eq_tableauMonomials`.
- **Lemma 4.12 (`lem_Lambda_compatibility`)**: 2D telescoping product proof of
  `grid_telescoping_compat`, `dualGrowth_compat_scalar`, `dualGrowth_compat`, and `dRSK_compat`.
- Dual RSK limits `(q, t) → (0, 0)` and `(q, t) → (∞, ∞)` (`tendsto_dRSKFwdProb_zero`,
  `tendsto_dRSKFwdProb_atTop`), Jack-limit growth and marginal `P`-tableau probabilities
  (`dualGrowthJackFwdProb`, `dRSKJackFwdProb`, `dRSKJackPProb`, `tendsto_dRSKPProb_jack_Ioo`),
  and column/row sparsity predicates `HasAtMostOnePerCol`, `HasAtMostOnePerRow`.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators Topology
open Finset Filter Set

/-- Local decidable equality on `YoungDiagram`. -/
local instance instDecidableEqYDDGB : DecidableEq YoungDiagram := decidableEqYD

/-! ### 1. Global Dual Growth Probabilities (Definition 4.10) -/

section GlobalProbs

/-- Forward probability `𝒫(Λ) = ∏_{(i,j)} 𝒫_{Λ_{i+1,j}, Λ_{i,j+1}}(Λ_{i,j} → Λ_{i+1,j+1})`
of a dual growth `Λ`. -/
def dualGrowthFwdProb {K : Type*} [Field K] (q t : K) {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) : K :=
  ∏ i : Fin m, ∏ j : Fin n,
    fwdProb q t (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
      (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ)

/-- Backward probability `𝒫̄(Λ) = ∏_{(i,j)} 𝒫̄_{Λ_{i+1,j}, Λ_{i,j+1}}(Λ_{i,j} ← Λ_{i+1,j+1})`
of a dual growth `Λ`. -/
def dualGrowthBwdProb {K : Type*} [Field K] (q t : K) {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) : K :=
  ∏ i : Fin m, ∏ j : Fin n,
    bwdProb q t (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
      (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ)

theorem dualGrowthFwdProb_def {K : Type*} [Field K] (q t : K) {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) :
    dualGrowthFwdProb q t Λ =
      ∏ i : Fin m, ∏ j : Fin n,
        fwdProb q t (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
          (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ) :=
  (rfl)

theorem dualGrowthBwdProb_def {K : Type*} [Field K] (q t : K) {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) :
    dualGrowthBwdProb q t Λ =
      ∏ i : Fin m, ∏ j : Fin n,
        bwdProb q t (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
          (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ) :=
  (rfl)

/-- **Definition 4.10**: Forward probability `𝒫(A → P, Q) = ∑_{Λ : A → (P, Q)} 𝒫(Λ)`. -/
noncomputable def dRSKFwdProb {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) : K := by
  classical
  exact ∑ Λ : DualGrowth A, if Λ.toPair = PQ then dualGrowthFwdProb q t Λ else 0

/-- **Definition 4.10**: Backward probability `𝒫̄(A ← P, Q) = ∑_{Λ : A → (P, Q)} 𝒫̄(Λ)`. -/
noncomputable def dRSKBwdProb {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) : K := by
  classical
  exact ∑ Λ : DualGrowth A, if Λ.toPair = PQ then dualGrowthBwdProb q t Λ else 0

theorem dRSKFwdProb_def {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) [DecidableEq (BoundedSSYTPair m n)] :
    dRSKFwdProb q t A PQ =
      ∑ Λ : DualGrowth A, if Λ.toPair = PQ then dualGrowthFwdProb q t Λ else 0 := by
  classical
  unfold dRSKFwdProb
  exact Finset.sum_congr rfl fun Λ _ ↦ by split_ifs <;> rfl

theorem dRSKBwdProb_def {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) [DecidableEq (BoundedSSYTPair m n)] :
    dRSKBwdProb q t A PQ =
      ∑ Λ : DualGrowth A, if Λ.toPair = PQ then dualGrowthBwdProb q t Λ else 0 := by
  classical
  unfold dRSKBwdProb
  exact Finset.sum_congr rfl fun Λ _ ↦ by split_ifs <;> rfl

/-- Marginal forward probability `𝒫(A → P)` of obtaining insertion tableau `P` from matrix `A`. -/
noncomputable def dRSKPProb {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : BoolMatrix m n) {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) : K := by
  classical
  exact ∑ Λ : DualGrowth A,
    if (⟨Λ.toShape, Λ.toP⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) = ⟨lam, P⟩ then
      dualGrowthFwdProb q t Λ
    else 0

theorem dRSKPProb_def {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : BoolMatrix m n) {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam)
    [DecidableEq (Σ d : YoungDiagram, TauCeti.BoundedSSYT m d)] :
    dRSKPProb q t A P =
      ∑ Λ : DualGrowth A,
        if (⟨Λ.toShape, Λ.toP⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) = ⟨lam, P⟩ then
          dualGrowthFwdProb q t Λ
        else 0 := by
  classical
  unfold dRSKPProb
  exact Finset.sum_congr rfl fun Λ _ ↦ by split_ifs <;> rfl

/-- Symmetry of `dualGrowthFwdProb` under transposition and `(q, t) ↦ (t⁻¹, q⁻¹)`. -/
theorem dualGrowthFwdProb_transpose {K : Type*} [Field K] (q t : K) {m n : ℕ}
    {A : BoolMatrix m n} (Λ : DualGrowth A) :
    dualGrowthFwdProb q t Λ.transpose = dualGrowthFwdProb t⁻¹ q⁻¹ Λ := by
  rw [dualGrowthFwdProb_def, dualGrowthFwdProb_def, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simpa only [DualGrowth.transpose_grid] using
    (fwdProb_inv_eq_transpose t q (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
      (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ)).symm

/-- Symmetry of `dualGrowthBwdProb` under transposition and `(q, t) ↦ (t⁻¹, q⁻¹)`. -/
theorem dualGrowthBwdProb_transpose {K : Type*} [Field K] (q t : K) {m n : ℕ}
    {A : BoolMatrix m n} (Λ : DualGrowth A) :
    dualGrowthBwdProb q t Λ.transpose = dualGrowthBwdProb t⁻¹ q⁻¹ Λ := by
  rw [dualGrowthBwdProb_def, dualGrowthBwdProb_def, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simpa only [DualGrowth.transpose_grid] using
    (bwdProb_inv_eq_transpose t q (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
      (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ)).symm

/-- Nonnegativity of `dualGrowthFwdProb` for `q, t ∈ (0, 1)` or `q, t ∈ (1, ∞)`. -/
theorem dualGrowthFwdProb_nonneg {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) :
    0 ≤ dualGrowthFwdProb q t Λ := by
  rw [dualGrowthFwdProb_def]
  exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
    fwdProb_nonneg _ _ hqt (Λ.mem_DSetUnion_square i j) (Λ.mem_USet_square i j)

/-- Nonnegativity of `dualGrowthBwdProb` for `q, t ∈ (0, 1)` or `q, t ∈ (1, ∞)`. -/
theorem dualGrowthBwdProb_nonneg {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) :
    0 ≤ dualGrowthBwdProb q t Λ := by
  rw [dualGrowthBwdProb_def]
  exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
    bwdProb_nonneg _ _ hqt (Λ.mem_DSetUnion_square i j) (Λ.mem_USet_square i j)

/-- Nonnegativity of `dRSKFwdProb` for `q, t ∈ (0, 1)` or `q, t ∈ (1, ∞)`. -/
theorem dRSKFwdProb_nonneg {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    0 ≤ dRSKFwdProb q t A PQ := by
  classical
  rw [dRSKFwdProb_def]
  exact Finset.sum_nonneg fun Λ _ ↦ by
    split_ifs
    · exact dualGrowthFwdProb_nonneg hqt Λ
    · exact le_rfl

/-- Nonnegativity of `dRSKBwdProb` for `q, t ∈ (0, 1)` or `q, t ∈ (1, ∞)`. -/
theorem dRSKBwdProb_nonneg {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    0 ≤ dRSKBwdProb q t A PQ := by
  classical
  rw [dRSKBwdProb_def]
  exact Finset.sum_nonneg fun Λ _ ↦ by
    split_ifs
    · exact dualGrowthBwdProb_nonneg hqt Λ
    · exact le_rfl

end GlobalProbs

/-! ### 2. Continuous Reduced Extensions to `[0, 1)²` -/

section ReducedProbs

/-- Partition-level reduced forward probability defined continuously on `[0, 1)²`. -/
noncomputable def fwdProbReduced (q t : ℝ) (lam rho mu nu : YoungDiagram) : ℝ :=
  if h : IsValidLocalQuad lam rho mu nu then
    fwdProbReducedIdx lam rho h.isCompatiblePair (remIdxOf lam rho mu)
      (addIdxOf lam rho nu h.isCompatiblePair) q t
  else 0

/-- Partition-level reduced backward probability defined continuously on `[0, 1)²`. -/
noncomputable def bwdProbReduced (q t : ℝ) (lam rho mu nu : YoungDiagram) : ℝ :=
  if h : IsValidLocalQuad lam rho mu nu then
    bwdProbReducedIdx lam rho h.isCompatiblePair (remIdxOf lam rho mu)
      (addIdxOf lam rho nu h.isCompatiblePair) q t
  else 0

private theorem isValidLocalQuad_of_mem_DSetUnion_USet {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    IsValidLocalQuad lam rho mu nu := by
  have hm := mem_DSetUnion.mp hmu
  have hn := mem_USet.mp hnu
  have hm' : lam.InterlacedBy mu ∧ rho.IsVerticalStrip mu := by
    rcases hm with h1 | ⟨_, h2⟩
    · exact ⟨(mem_DSet.mp h1).1, (mem_DSet.mp h1).2.1⟩
    · exact ⟨(mem_DSet.mp h2).1, (mem_DSet.mp h2).2.1⟩
  exact (isValidLocalQuad_iff _ _ _ _).mpr ⟨hm'.1, hm'.2, hn.1, hn.2.1⟩

theorem fwdProbReduced_eq_fwdProb {q t : ℝ} (hq : q ≠ 0) (ht : t ≠ 0)
    {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    fwdProbReduced q t lam rho mu nu = fwdProb q t lam rho mu nu := by
  have hv := isValidLocalQuad_of_mem_DSetUnion_USet hmu hnu
  have hcard : (addIdxOf lam rho nu hv.isCompatiblePair).card =
      (remIdxOf lam rho mu).card ∨
      (addIdxOf lam rho nu hv.isCompatiblePair).card = (remIdxOf lam rho mu).card + 1 := by
    have hn := mem_USet.mp hnu
    have hS : (addIdxOf lam rho nu hv.isCompatiblePair).card = k := by
      have h1 := card_addIdxOf hn.1 hn.2.1
      simpa only [hn.2.2] using h1
    rcases mem_DSetUnion.mp hmu with h1 | ⟨hk, h2⟩
    · have hm := mem_DSet.mp h1
      have hR : (remIdxOf lam rho mu).card = k := by
        rw [card_remIdxOf hm.1 hm.2.1, hm.2.2]
      exact Or.inl (by omega)
    · have hm := mem_DSet.mp h2
      have hR : (remIdxOf lam rho mu).card = k - 1 := by
        rw [card_remIdxOf hm.1 hm.2.1, hm.2.2]
      exact Or.inr (by omega)
  rw [fwdProbReduced, fwdProb_def]
  simp only [hv, ↓reduceDIte]
  exact (fwdProbIdx_eq_fwdProbReducedIdx lam rho hv.isCompatiblePair hq ht hcard).symm

theorem bwdProbReduced_eq_bwdProb {q t : ℝ} (hq : q ≠ 0) (ht : t ≠ 0)
    {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    bwdProbReduced q t lam rho mu nu = bwdProb q t lam rho mu nu := by
  have hv := isValidLocalQuad_of_mem_DSetUnion_USet hmu hnu
  have hcard : (addIdxOf lam rho nu hv.isCompatiblePair).card =
      (remIdxOf lam rho mu).card ∨
      (addIdxOf lam rho nu hv.isCompatiblePair).card = (remIdxOf lam rho mu).card + 1 := by
    have hn := mem_USet.mp hnu
    have hS : (addIdxOf lam rho nu hv.isCompatiblePair).card = k := by
      have h1 := card_addIdxOf hn.1 hn.2.1
      simpa only [hn.2.2] using h1
    rcases mem_DSetUnion.mp hmu with h1 | ⟨hk, h2⟩
    · have hm := mem_DSet.mp h1
      have hR : (remIdxOf lam rho mu).card = k := by
        rw [card_remIdxOf hm.1 hm.2.1, hm.2.2]
      exact Or.inl (by omega)
    · have hm := mem_DSet.mp h2
      have hR : (remIdxOf lam rho mu).card = k - 1 := by
        rw [card_remIdxOf hm.1 hm.2.1, hm.2.2]
      exact Or.inr (by omega)
  rw [bwdProbReduced, bwdProb_def]
  simp only [hv, ↓reduceDIte]
  exact (bwdProbIdx_eq_bwdProbReducedIdx lam rho hv.isCompatiblePair hq ht hcard).symm

/-- **Corollary 4.7(3) (partition-level, forward on `[0, 1)²`)**:
`fwdProbReduced q t lam rho mu nu ∈ [0, 1]` unconditionally for `q, t ∈ [0, 1)`. -/
theorem fwdProbReduced_mem_Icc {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    fwdProbReduced q t lam rho mu nu ∈ Icc (0 : ℝ) 1 := by
  have hcompat := isCompatiblePair_of_mem_DSetUnion hmu
  obtain ⟨⟨R, hR⟩, hmuEq⟩ := (muOfIdxUnionEquiv lam rho hcompat k).surjective ⟨mu, hmu⟩
  obtain ⟨⟨S, hS⟩, hnuEq⟩ := (nuOfIdxEquiv lam rho hcompat k).surjective ⟨nu, hnu⟩
  have hmu' : mu = muOfIdx lam rho R := by simpa using (congrArg Subtype.val hmuEq).symm
  have hnu' : nu = nuOfIdx lam rho hcompat S := by simpa using (congrArg Subtype.val hnuEq).symm
  have hv := isValidLocalQuad_of_mem_DSetUnion_USet hmu hnu
  rw [fwdProbReduced]; simp only [hv, ↓reduceDIte]
  have hR' : remIdxOf lam rho mu = R := by rw [hmu', remIdxOf_muOfIdx]
  have hS' : addIdxOf lam rho nu hv.isCompatiblePair = S := by
    convert addIdxOf_nuOfIdx lam rho hcompat S
  rw [hR', hS']
  exact fwdProbReducedIdx_mem_Icc lam rho hv.isCompatiblePair hq ht hR hS

/-- **Corollary 4.7(3) (partition-level, backward on `[0, 1)²`)**:
`bwdProbReduced q t lam rho mu nu ∈ [0, 1]` unconditionally for `q, t ∈ [0, 1)`. -/
theorem bwdProbReduced_mem_Icc {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    bwdProbReduced q t lam rho mu nu ∈ Icc (0 : ℝ) 1 := by
  have hcompat := isCompatiblePair_of_mem_DSetUnion hmu
  obtain ⟨⟨R, hR⟩, hmuEq⟩ := (muOfIdxUnionEquiv lam rho hcompat k).surjective ⟨mu, hmu⟩
  obtain ⟨⟨S, hS⟩, hnuEq⟩ := (nuOfIdxEquiv lam rho hcompat k).surjective ⟨nu, hnu⟩
  have hmu' : mu = muOfIdx lam rho R := by simpa using (congrArg Subtype.val hmuEq).symm
  have hnu' : nu = nuOfIdx lam rho hcompat S := by simpa using (congrArg Subtype.val hnuEq).symm
  have hv := isValidLocalQuad_of_mem_DSetUnion_USet hmu hnu
  rw [bwdProbReduced]; simp only [hv, ↓reduceDIte]
  have hR' : remIdxOf lam rho mu = R := by rw [hmu', remIdxOf_muOfIdx]
  have hS' : addIdxOf lam rho nu hv.isCompatiblePair = S := by
    convert addIdxOf_nuOfIdx lam rho hcompat S
  rw [hR', hS']
  exact bwdProbReducedIdx_mem_Icc lam rho hv.isCompatiblePair hq ht hR hS

/-- Reduced forward probability of a dual growth `Λ`, well-defined on `[0, 1)²`. -/
noncomputable def dualGrowthFwdProbReduced (q t : ℝ) {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) : ℝ :=
  ∏ i : Fin m, ∏ j : Fin n,
    fwdProbReduced q t (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
      (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ)

/-- Reduced backward probability of a dual growth `Λ`, well-defined on `[0, 1)²`. -/
noncomputable def dualGrowthBwdProbReduced (q t : ℝ) {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) : ℝ :=
  ∏ i : Fin m, ∏ j : Fin n,
    bwdProbReduced q t (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
      (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ)

/-- Reduced forward `qtRSK*` transition probability on `[0, 1)²`. -/
noncomputable def dRSKFwdProbReduced (q t : ℝ) {m n : ℕ}
    (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) : ℝ := by
  classical
  exact ∑ Λ : DualGrowth A, if Λ.toPair = PQ then dualGrowthFwdProbReduced q t Λ else 0

/-- Reduced backward `qtRSK*` transition probability on `[0, 1)²`. -/
noncomputable def dRSKBwdProbReduced (q t : ℝ) {m n : ℕ}
    (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) : ℝ := by
  classical
  exact ∑ Λ : DualGrowth A, if Λ.toPair = PQ then dualGrowthBwdProbReduced q t Λ else 0

theorem dualGrowthFwdProbReduced_eq {q t : ℝ} (hq : q ≠ 0) (ht : t ≠ 0)
    {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) :
    dualGrowthFwdProbReduced q t Λ = dualGrowthFwdProb q t Λ := by
  rw [dualGrowthFwdProbReduced, dualGrowthFwdProb_def]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
    fwdProbReduced_eq_fwdProb hq ht (Λ.mem_DSetUnion_square i j) (Λ.mem_USet_square i j)

theorem dualGrowthBwdProbReduced_eq {q t : ℝ} (hq : q ≠ 0) (ht : t ≠ 0)
    {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) :
    dualGrowthBwdProbReduced q t Λ = dualGrowthBwdProb q t Λ := by
  rw [dualGrowthBwdProbReduced, dualGrowthBwdProb_def]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
    bwdProbReduced_eq_bwdProb hq ht (Λ.mem_DSetUnion_square i j) (Λ.mem_USet_square i j)

theorem dRSKFwdProbReduced_eq {q t : ℝ} (hq : q ≠ 0) (ht : t ≠ 0)
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKFwdProbReduced q t A PQ = dRSKFwdProb q t A PQ := by
  classical
  unfold dRSKFwdProbReduced dRSKFwdProb
  exact Finset.sum_congr rfl fun Λ _ ↦ by
    split_ifs
    · exact dualGrowthFwdProbReduced_eq hq ht Λ
    · rfl

theorem dRSKBwdProbReduced_eq {q t : ℝ} (hq : q ≠ 0) (ht : t ≠ 0)
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKBwdProbReduced q t A PQ = dRSKBwdProb q t A PQ := by
  classical
  unfold dRSKBwdProbReduced dRSKBwdProb
  exact Finset.sum_congr rfl fun Λ _ ↦ by
    split_ifs
    · exact dualGrowthBwdProbReduced_eq hq ht Λ
    · rfl

theorem fwdProbReduced_nonneg_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (lam rho mu nu : YoungDiagram) : 0 ≤ fwdProbReduced q t lam rho mu nu := by
  rw [fwdProbReduced]
  split_ifs with h
  · exact fwdProbReducedIdx_nonneg_of_Ico lam rho h.isCompatiblePair _ _ hq ht
  · exact le_rfl

theorem bwdProbReduced_nonneg_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (lam rho mu nu : YoungDiagram) : 0 ≤ bwdProbReduced q t lam rho mu nu := by
  rw [bwdProbReduced]
  split_ifs with h
  · exact bwdProbReducedIdx_nonneg_of_Ico lam rho h.isCompatiblePair _ _ hq ht
  · exact le_rfl

theorem dRSKFwdProbReduced_nonneg_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    0 ≤ dRSKFwdProbReduced q t A PQ := by
  classical
  unfold dRSKFwdProbReduced
  refine Finset.sum_nonneg fun Λ _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
      fwdProbReduced_nonneg_of_Ico hq ht _ _ _ _
  · exact le_rfl

theorem dRSKBwdProbReduced_nonneg_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    0 ≤ dRSKBwdProbReduced q t A PQ := by
  classical
  unfold dRSKBwdProbReduced
  refine Finset.sum_nonneg fun Λ _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
      bwdProbReduced_nonneg_of_Ico hq ht _ _ _ _
  · exact le_rfl

end ReducedProbs

/-! ### 3. Matrix and Tableau Weights and Lemma 4.12 (Compatibility) -/

section WeightsAndCompat

private theorem prod_monomial_one {σ K ι : Type*} [CommSemiring K] (s : Finset ι)
    (f : ι → σ →₀ ℕ) :
    (∏ x ∈ s, MvPolynomial.monomial (f x) (1 : K)) = MvPolynomial.monomial (∑ x ∈ s, f x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s hmem ih =>
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem, ih,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem finsupp_finset_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hmem ih => rw [Finset.sum_insert hmem, Finset.sum_insert hmem, Finsupp.add_apply, ih]

/-- Matrix weight `ω(A) = ∏_{i, j} (x_i y_j)^{A_{i, j}}` in `K[x_0,…,x_{m-1}, y_0,…,y_{n-1}]`. -/
noncomputable def matrixWeight {K : Type*} [CommSemiring K] {m n : ℕ}
    (A : BoolMatrix m n) : MvPolynomial (Fin m ⊕ Fin n) K :=
  ∏ i : Fin m, ∏ j : Fin n,
    if A i j then MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) else 1

theorem matrixWeight_def {K : Type*} [CommSemiring K] {m n : ℕ} (A : BoolMatrix m n) :
    matrixWeight (K := K) A =
      ∏ i : Fin m, ∏ j : Fin n,
        if A i j then MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) else 1 :=
  (rfl)

/-- Monomial `x^P` in the first block of variables `Fin m ⊕ Fin n`. -/
noncomputable def tableauMonomialX {K : Type*} [CommSemiring K] {m n : ℕ} {lam : YoungDiagram}
    (P : TauCeti.BoundedSSYT m lam) : MvPolynomial (Fin m ⊕ Fin n) K :=
  MvPolynomial.monomial (Finsupp.mapDomain Sum.inl (TauCeti.BoundedSSYT.weight P)) 1

/-- Monomial `y^Q` in the second block of variables `Fin m ⊕ Fin n`. -/
noncomputable def tableauMonomialY {K : Type*} [CommSemiring K] {m n : ℕ} {lam : YoungDiagram}
    (Q : TauCeti.BoundedSSYT n lam.transpose) : MvPolynomial (Fin m ⊕ Fin n) K :=
  MvPolynomial.monomial (Finsupp.mapDomain Sum.inr (TauCeti.BoundedSSYT.weight Q)) 1

/-- Tableau-pair weight `ω̄(P, Q) = ψ_P(q, t) φ*_Q(q, t) x^P y^Q`. -/
noncomputable def tableauPairWeight {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (PQ : BoundedSSYTPair m n) : MvPolynomial (Fin m ⊕ Fin n) K :=
  MvPolynomial.C (psiTableau q t PQ.2.1 * phiStarDualTableau q t PQ.2.2) *
    tableauMonomialX PQ.2.1 * tableauMonomialY PQ.2.2

theorem tableauPairWeight_def {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (PQ : BoundedSSYTPair m n) :
    tableauPairWeight q t PQ =
      MvPolynomial.C (psiTableau q t PQ.2.1 * phiStarDualTableau q t PQ.2.2) *
        tableauMonomialX PQ.2.1 * tableauMonomialY PQ.2.2 :=
  (rfl)

/-- Weight entry `weight T i` equals the cardinality difference `|T^{(i+1)}| - |T^{(i)}|`. -/
theorem boundedSSYT_weight_eq_subShape_card_diff {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (i : Fin m) :
    TauCeti.BoundedSSYT.weight T i = (subShape T (i.1 + 1)).card - (subShape T i.1).card := by
  have hsub : (subShape T i.1).cells ⊆ (subShape T (i.1 + 1)).cells :=
    YoungDiagram.cells_subset_iff.mpr (subShape_mono T (Nat.le_succ _))
  have hsdiff : (subShape T (i.1 + 1)).cells \ (subShape T i.1).cells =
      lam.cells.filter fun c ↦ T.1 c.1 c.2 = i.1 := by
    ext c
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_subShape, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hl, hlt⟩, hnot⟩
      refine ⟨hl, ?_⟩
      by_contra hne
      exact hnot ⟨hl, by omega⟩
    · rintro ⟨hl, heq⟩
      exact ⟨⟨hl, by omega⟩, fun ⟨_, hlt⟩ ↦ by omega⟩
  rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply,
    ← Finset.card_sdiff_of_subset hsub, hsdiff]

/-- Row `i` sum of `A` equals the multiplicity of `i` in `Λ.toP`. -/
theorem weight_toP_eq_rowSum {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) (i : Fin m) :
    TauCeti.BoundedSSYT.weight Λ.toP i =
      (Finset.univ.filter fun j : Fin n ↦ A i j = true).card := by
  rw [boundedSSYT_weight_eq_subShape_card_diff]
  have h1 : (subShape Λ.toP (i.1 + 1)).card = nwCount A i.succ (Fin.last n) := by
    have := Λ.subShape_toP i.succ
    rw [Fin.val_succ] at this
    rw [this, Λ.card_eq]
  have h0 : (subShape Λ.toP i.1).card = nwCount A i.castSucc (Fin.last n) := by
    have := Λ.subShape_toP i.castSucc
    rw [Fin.val_castSucc] at this
    rw [this, Λ.card_eq]
  rw [h1, h0]
  have hdiff : nwCount A i.succ (Fin.last n) =
      nwCount A i.castSucc (Fin.last n) +
        (Finset.univ.filter fun j : Fin n ↦ A i j = true).card := by
    rw [nwCount_def, nwCount_def]
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Fin m × Fin n ↦
          p.1.1 < i.1 ∧ p.2.1 < n ∧ A p.1 p.2 = true)
        (Finset.univ.filter fun p : Fin m × Fin n ↦
          p.1.1 = i.1 ∧ p.2.1 < n ∧ A p.1 p.2 = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion :
        (Finset.univ.filter fun p : Fin m × Fin n ↦
          p.1.1 < i.1 + 1 ∧ p.2.1 < n ∧ A p.1 p.2 = true) =
        (Finset.univ.filter fun p : Fin m × Fin n ↦
          p.1.1 < i.1 ∧ p.2.1 < n ∧ A p.1 p.2 = true) ∪
        (Finset.univ.filter fun p : Fin m × Fin n ↦
          p.1.1 = i.1 ∧ p.2.1 < n ∧ A p.1 p.2 = true) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hc, hA⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inl ⟨hlt', hc, hA⟩
        · exact Or.inr ⟨heq, hc, hA⟩
      · rintro (⟨hlt', hc, hA⟩ | ⟨heq, hc, hA⟩)
        · exact ⟨Nat.lt_succ_of_lt hlt', hc, hA⟩
        · exact ⟨by omega, hc, hA⟩
    have hbij :
        (Finset.univ.filter fun p : Fin m × Fin n ↦
          p.1.1 = i.1 ∧ p.2.1 < n ∧ A p.1 p.2 = true).card =
        (Finset.univ.filter fun j : Fin n ↦ A i j = true).card := by
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro ⟨r, c⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hr : r = i := Fin.ext hp.1
        exact hr ▸ hp.2.2
      · intro ⟨r₁, c₁⟩ h1 ⟨r₂, c₂⟩ h2 hce
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Prod.ext (Fin.ext (h1.1.trans h2.1.symm)) hce
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact ⟨(i, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, c.isLt, hc⟩, rfl⟩
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]
  omega

/-- Column `j` sum of `A` equals the multiplicity of `j` in `Λ.toQ`. -/
theorem weight_toQ_eq_colSum {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) (j : Fin n) :
    TauCeti.BoundedSSYT.weight Λ.toQ j =
      (Finset.univ.filter fun i : Fin m ↦ A i j = true).card := by
  have h := weight_toP_eq_rowSum Λ.transpose j
  have hP : TauCeti.BoundedSSYT.weight Λ.transpose.toP j = TauCeti.BoundedSSYT.weight Λ.toQ j := by
    rw [DualGrowth.toP_transpose]
    have hcast : ∀ {d₁ d₂ : YoungDiagram} (he : d₁ = d₂) (T : TauCeti.BoundedSSYT n d₁),
        TauCeti.BoundedSSYT.weight (cast (congrArg (TauCeti.BoundedSSYT n) he) T) j =
          TauCeti.BoundedSSYT.weight T j := by
      rintro d _ rfl T; rfl
    exact hcast (DualGrowth.transpose_toShape Λ).symm Λ.toQ
  rw [← hP, h]
  rfl

/-- For any dual growth `Λ` of `A`, the monomial weight `ω(A)` equals `x^{P(Λ)} y^{Q(Λ)}`. -/
theorem matrixWeight_eq_tableauMonomials {K : Type*} [CommSemiring K] {m n : ℕ}
    {A : BoolMatrix m n} (Λ : DualGrowth A) :
    matrixWeight (K := K) A = tableauMonomialX Λ.toP * tableauMonomialY Λ.toQ := by
  rw [matrixWeight_def, tableauMonomialX, tableauMonomialY, MvPolynomial.monomial_mul_monomial,
    mul_one]
  have hterm : ∀ (i : Fin m) (j : Fin n),
      (if A i j then MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)
        else (1 : MvPolynomial (Fin m ⊕ Fin n) K)) =
      MvPolynomial.monomial
        (if A i j then Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 else 0) 1 := by
    intro i j
    split_ifs
    · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    · simp
  simp_rw [hterm, prod_monomial_one]
  refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : K)) ?_
  ext x
  rw [finsupp_finset_sum_apply, Finsupp.add_apply]
  have hinner : ∀ i : Fin m,
      (∑ j : Fin n, if A i j then Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1
        else (0 : (Fin m ⊕ Fin n) →₀ ℕ)) x =
      ∑ j : Fin n,
        (if A i j then Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1
          else (0 : (Fin m ⊕ Fin n) →₀ ℕ)) x := fun i ↦ finsupp_finset_sum_apply _ _ x
  simp_rw [hinner]
  rcases x with i | j
  · rw [Finsupp.mapDomain_apply_of_injective (f := Sum.inl) Sum.inl_injective]
    have hR : (Finsupp.mapDomain Sum.inr (TauCeti.BoundedSSYT.weight Λ.toQ)) (Sum.inl i) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨_, h⟩; cases h
    rw [hR, add_zero, weight_toP_eq_rowSum Λ i, Finset.card_eq_sum_ones]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    · intro i' _ hne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs <;> simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [Finsupp.mapDomain_apply_of_injective (f := Sum.inr) Sum.inr_injective]
    have hL : (Finsupp.mapDomain Sum.inl (TauCeti.BoundedSSYT.weight Λ.toP)) (Sum.inr j) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨_, h⟩; cases h
    rw [hL, zero_add, weight_toQ_eq_colSum Λ j, Finset.card_eq_sum_ones, Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    · intro j' _ hne
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs <;> simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ j) h

/-- **Telescoping identity on a grid of diagrams**: for any `(m + 1) × (n + 1)` grid whose
squares satisfy local weight compatibility, the interior `ψ` and `φ*` factors cancel, relating
the north-west boundary weights and forward probabilities to the south-east boundary weights and
backward probabilities. -/
theorem grid_telescoping_compat {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} (g : Fin (m + 1) → Fin (n + 1) → YoungDiagram)
    (hsq : ∀ (i : Fin m) (j : Fin n),
      omegaLocal q t (g i.succ j.castSucc) (g i.castSucc j.succ) (g i.castSucc j.castSucc) *
        fwdProb q t (g i.succ j.castSucc) (g i.castSucc j.succ)
          (g i.castSucc j.castSucc) (g i.succ j.succ) =
      bwdProb q t (g i.succ j.castSucc) (g i.castSucc j.succ)
        (g i.castSucc j.castSucc) (g i.succ j.succ) *
        omegaBarLocal q t (g i.succ j.castSucc) (g i.castSucc j.succ) (g i.succ j.succ)) :
    (∏ i : Fin m, psiSkew q t (g i.succ 0) (g i.castSucc 0)) *
      (∏ j : Fin n, phiStarSkew q t (g 0 j.succ) (g 0 j.castSucc)) *
      (∏ i : Fin m, ∏ j : Fin n,
        fwdProb q t (g i.succ j.castSucc) (g i.castSucc j.succ)
          (g i.castSucc j.castSucc) (g i.succ j.succ)) =
    (∏ i : Fin m, ∏ j : Fin n,
      bwdProb q t (g i.succ j.castSucc) (g i.castSucc j.succ)
        (g i.castSucc j.castSucc) (g i.succ j.succ)) *
      (∏ i : Fin m, psiSkew q t (g i.succ (Fin.last n)) (g i.castSucc (Fin.last n))) *
      (∏ j : Fin n, phiStarSkew q t (g (Fin.last m) j.succ) (g (Fin.last m) j.castSucc)) := by
  have hprod :
      (∏ i : Fin m, ∏ j : Fin n,
        (omegaLocal q t (g i.succ j.castSucc) (g i.castSucc j.succ) (g i.castSucc j.castSucc) *
          fwdProb q t (g i.succ j.castSucc) (g i.castSucc j.succ)
            (g i.castSucc j.castSucc) (g i.succ j.succ))) =
      ∏ i : Fin m, ∏ j : Fin n,
        (bwdProb q t (g i.succ j.castSucc) (g i.castSucc j.succ)
          (g i.castSucc j.castSucc) (g i.succ j.succ) *
          omegaBarLocal q t (g i.succ j.castSucc) (g i.castSucc j.succ) (g i.succ j.succ)) :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hsq i j
  simp_rw [Finset.prod_mul_distrib, omegaLocal_def, omegaBarLocal_def,
    Finset.prod_mul_distrib] at hprod
  have hpsi_tele : ∀ i : Fin m,
      (∏ j : Fin n, psiSkew q t (g i.succ j.castSucc) (g i.castSucc j.castSucc)) *
        psiSkew q t (g i.succ (Fin.last n)) (g i.castSucc (Fin.last n)) =
      psiSkew q t (g i.succ 0) (g i.castSucc 0) *
        ∏ j : Fin n, psiSkew q t (g i.succ j.succ) (g i.castSucc j.succ) := fun i ↦ by
    rw [← Fin.prod_univ_castSucc (fun j : Fin (n + 1) ↦ psiSkew q t (g i.succ j) (g i.castSucc j)),
      Fin.prod_univ_succ]
  have hphi_tele : ∀ j : Fin n,
      (∏ i : Fin m, phiStarSkew q t (g i.castSucc j.succ) (g i.castSucc j.castSucc)) *
        phiStarSkew q t (g (Fin.last m) j.succ) (g (Fin.last m) j.castSucc) =
      phiStarSkew q t (g 0 j.succ) (g 0 j.castSucc) *
        ∏ i : Fin m, phiStarSkew q t (g i.succ j.succ) (g i.succ j.castSucc) := fun j ↦ by
    rw [← Fin.prod_univ_castSucc
        (fun i : Fin (m + 1) ↦ phiStarSkew q t (g i j.succ) (g i j.castSucc)),
      Fin.prod_univ_succ]
  set P_psiL :=
    ∏ i : Fin m, ∏ j : Fin n, psiSkew q t (g i.succ j.castSucc) (g i.castSucc j.castSucc)
  set P_psiR := ∏ i : Fin m, ∏ j : Fin n, psiSkew q t (g i.succ j.succ) (g i.castSucc j.succ)
  set P_phiL :=
    ∏ i : Fin m, ∏ j : Fin n, phiStarSkew q t (g i.castSucc j.succ) (g i.castSucc j.castSucc)
  set P_phiR := ∏ i : Fin m, ∏ j : Fin n, phiStarSkew q t (g i.succ j.succ) (g i.succ j.castSucc)
  set psi0 := ∏ i : Fin m, psiSkew q t (g i.succ 0) (g i.castSucc 0)
  set psiN := ∏ i : Fin m, psiSkew q t (g i.succ (Fin.last n)) (g i.castSucc (Fin.last n))
  set phi0 := ∏ j : Fin n, phiStarSkew q t (g 0 j.succ) (g 0 j.castSucc)
  set phiM := ∏ j : Fin n, phiStarSkew q t (g (Fin.last m) j.succ) (g (Fin.last m) j.castSucc)
  have hpsi_all : P_psiL * psiN = psi0 * P_psiR := by
    simp only [P_psiL, P_psiR, psi0, psiN, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hpsi_tele i
  have hphi_L_comm : P_phiL =
      ∏ j : Fin n, ∏ i : Fin m, phiStarSkew q t (g i.castSucc j.succ) (g i.castSucc j.castSucc) :=
    Finset.prod_comm
  have hphi_R_comm : P_phiR =
      ∏ j : Fin n, ∏ i : Fin m, phiStarSkew q t (g i.succ j.succ) (g i.succ j.castSucc) :=
    Finset.prod_comm
  have hphi_all : P_phiL * phiM = phi0 * P_phiR := by
    rw [hphi_L_comm, hphi_R_comm]
    simp only [phi0, phiM, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ hphi_tele j
  have hne_psiR : P_psiR ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ psiSkew_ne_zero hqt _ _
  have hne_phiR : P_phiR ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ phiStarSkew_ne_zero hqt _ _
  set F := ∏ i : Fin m, ∏ j : Fin n,
    fwdProb q t (g i.succ j.castSucc) (g i.castSucc j.succ)
      (g i.castSucc j.castSucc) (g i.succ j.succ)
  set B := ∏ i : Fin m, ∏ j : Fin n,
    bwdProb q t (g i.succ j.castSucc) (g i.castSucc j.succ)
      (g i.castSucc j.castSucc) (g i.succ j.succ)
  have key : (psi0 * phi0 * F) * (P_psiR * P_phiR) = (B * psiN * phiM) * (P_psiR * P_phiR) := by
    calc (psi0 * phi0 * F) * (P_psiR * P_phiR)
        = (psi0 * P_psiR) * (phi0 * P_phiR) * F := by ring
      _ = (P_psiL * psiN) * (P_phiL * phiM) * F := by rw [← hpsi_all, ← hphi_all]
      _ = (P_psiL * P_phiL * F) * (psiN * phiM) := by ring
      _ = (B * (P_psiR * P_phiR)) * (psiN * phiM) := by rw [hprod]
      _ = (B * psiN * phiM) * (P_psiR * P_phiR) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hne_psiR hne_phiR) key

/-- **Lemma 4.12 (scalar form)**: for any dual growth `Λ`,
`𝒫(Λ) = 𝒫̄(Λ) · ψ_{P(Λ)}(q, t) · φ*_{Q(Λ)}(q, t)`. -/
theorem dualGrowth_compat_scalar {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) :
    dualGrowthFwdProb q t Λ =
      dualGrowthBwdProb q t Λ * psiTableau q t Λ.toP * phiStarDualTableau q t Λ.toQ := by
  have h := grid_telescoping_compat hqt Λ.grid fun i j ↦
    omegaLocal_mul_fwdProb_eq_bwdProb_mul_omegaBarLocal hqt
      (Λ.mem_DSetUnion_square i j) (Λ.mem_USet_square i j)
  have hL1 : ∏ i : Fin m, psiSkew q t (Λ.grid i.succ 0) (Λ.grid i.castSucc 0) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [Λ.grid_zero_right, Λ.grid_zero_right, psiSkew_self]
  have hL2 : ∏ j : Fin n, phiStarSkew q t (Λ.grid 0 j.succ) (Λ.grid 0 j.castSucc) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by rw [Λ.grid_zero_left, Λ.grid_zero_left, phiStarSkew_self]
  have hR1 : ∏ i : Fin m,
      psiSkew q t (Λ.grid i.succ (Fin.last n)) (Λ.grid i.castSucc (Fin.last n)) =
      psiTableau q t Λ.toP := by
    rw [psiTableau_def, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 := Λ.subShape_toP i.succ
    have h0 := Λ.subShape_toP i.castSucc
    rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h0
    rw [h1, h0]
  have hR2 : ∏ j : Fin n, phiStarSkew q t (Λ.grid (Fin.last m) j.succ)
        (Λ.grid (Fin.last m) j.castSucc) = phiStarDualTableau q t Λ.toQ := by
    rw [phiStarDualTableau_def, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 := Λ.subShape_toQ_transpose j.succ
    have h0 := Λ.subShape_toQ_transpose j.castSucc
    rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h0
    rw [h1, h0]
  rw [hL1, hL2, one_mul, one_mul, hR1, hR2] at h
  exact h

/-- **Lemma 4.12 (`lem_Lambda_compatibility`)**: for any dual growth `Λ` from `A` to `(P, Q)`,
`ω(A) · 𝒫(Λ) = 𝒫̄(Λ) · ω̄(P, Q)`. -/
theorem dualGrowth_compat {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) :
    matrixWeight A * MvPolynomial.C (dualGrowthFwdProb q t Λ) =
      MvPolynomial.C (dualGrowthBwdProb q t Λ) * tableauPairWeight q t Λ.toPair := by
  rw [matrixWeight_eq_tableauMonomials Λ, tableauPairWeight_def, DualGrowth.toPair_def,
    dualGrowth_compat_scalar hqt Λ]
  dsimp only
  rw [map_mul, map_mul, map_mul]
  ring

/-- Global detailed-balance compatibility for `qtRSK*`:
`ω(A) · 𝒫(A → P, Q) = 𝒫̄(A ← P, Q) · ω̄(P, Q)`. -/
theorem dRSK_compat {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    matrixWeight A * MvPolynomial.C (dRSKFwdProb q t A PQ) =
      MvPolynomial.C (dRSKBwdProb q t A PQ) * tableauPairWeight q t PQ := by
  classical
  rw [dRSKFwdProb_def, dRSKBwdProb_def, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  split_ifs with h
  · rw [← h]; exact dualGrowth_compat hqt Λ
  · simp

end WeightsAndCompat

/-! ### 4. Dual RSK Limits `(q, t) → (0, 0)` and `(∞, ∞)` -/

section DualRSKLimits

private theorem tendsto_finset_prod_real {ι β : Type*} {l : Filter β} (s : Finset ι)
    {f : ι → β → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s hmem ih =>
    simp_rw [Finset.prod_insert hmem]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum_real {ι β : Type*} {l : Filter β} (s : Finset ι)
    {f : ι → β → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s hmem ih =>
    simp_rw [Finset.sum_insert hmem]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- As `(q, t) → (0, 0)` within `(0, 1)²`, `𝒫(Λ)` converges to `1` if `Λ` is the `F^{row}`-dual
growth diagram of `A`, and `0` otherwise. -/
theorem tendsto_dualGrowthFwdProb_zero {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A)
    [Decidable (IsRuleGrowthDiagram rowLocalRule Λ)] :
    Tendsto (fun p : ℝ × ℝ ↦ dualGrowthFwdProb p.1 p.2 Λ)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if IsRuleGrowthDiagram rowLocalRule Λ then (1 : ℝ) else 0)) := by
  have hprod : Tendsto (fun p : ℝ × ℝ ↦ dualGrowthFwdProb p.1 p.2 Λ)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (∏ i : Fin m, ∏ j : Fin n,
        if Λ.grid i.succ j.succ =
            (rowRule (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ) (Λ.squareK i j)
              ⟨Λ.grid i.castSucc j.castSucc, Λ.mem_DSetUnion_square i j⟩).1
        then (1 : ℝ) else 0)) := by
    simp_rw [dualGrowthFwdProb_def]
    exact tendsto_finset_prod_real _ fun i _ ↦ tendsto_finset_prod_real _ fun j _ ↦
      tendsto_fwdProb_zero _ _ (Λ.mem_DSetUnion_square i j) (Λ.mem_USet_square i j)
  have hval : (∏ i : Fin m, ∏ j : Fin n,
      if Λ.grid i.succ j.succ =
          (rowRule (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ) (Λ.squareK i j)
            ⟨Λ.grid i.castSucc j.castSucc, Λ.mem_DSetUnion_square i j⟩).1
      then (1 : ℝ) else 0) = if IsRuleGrowthDiagram rowLocalRule Λ then (1 : ℝ) else 0 := by
    by_cases h : IsRuleGrowthDiagram rowLocalRule Λ
    · simp only [h, ↓reduceIte]
      refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
      have hij := (isRuleGrowthDiagram_iff rowLocalRule Λ).mp h i j
      rw [rowLocalRule_rule] at hij
      simp only [hij, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [isRuleGrowthDiagram_iff] at h; push Not at h
      obtain ⟨i, j, hne⟩ := h
      rw [rowLocalRule_rule] at hne
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hne]))
  rwa [hval] at hprod

/-- As `(q, t) → (0, 0)` within `(0, 1)²`, `𝒫(A → P, Q)` recovers the deterministic row-insertion
dual RSK bijection `rskStarEquiv rowLocalRule`. -/
theorem tendsto_dRSKFwdProb_zero {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n)
    [Decidable (rskStarEquiv rowLocalRule m n A = PQ)] :
    Tendsto (fun p : ℝ × ℝ ↦ dRSKFwdProb p.1 p.2 A PQ)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if rskStarEquiv rowLocalRule m n A = PQ then (1 : ℝ) else 0)) := by
  classical
  have hsum : Tendsto (fun p : ℝ × ℝ ↦ dRSKFwdProb p.1 p.2 A PQ)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (∑ Λ : DualGrowth A,
        if Λ.toPair = PQ then (if IsRuleGrowthDiagram rowLocalRule Λ then (1 : ℝ) else 0)
        else 0)) := by
    simp_rw [dRSKFwdProb_def]
    refine tendsto_finset_sum_real _ fun Λ _ ↦ ?_
    by_cases h : Λ.toPair = PQ
    · simp only [h, ↓reduceIte]
      exact tendsto_dualGrowthFwdProb_zero Λ
    · simp only [h, ↓reduceIte]
      exact tendsto_const_nhds
  have hval : (∑ Λ : DualGrowth A,
      if Λ.toPair = PQ then (if IsRuleGrowthDiagram rowLocalRule Λ then (1 : ℝ) else 0) else 0) =
      if rskStarEquiv rowLocalRule m n A = PQ then (1 : ℝ) else 0 := by
    let Λ₀ := (ruleGrowthOfMatrix rowLocalRule A).1
    have hΛ₀ : IsRuleGrowthDiagram rowLocalRule Λ₀ := (ruleGrowthOfMatrix rowLocalRule A).2
    rw [Finset.sum_eq_single Λ₀]
    · simp only [hΛ₀, ↓reduceIte, rskStarEquiv_apply]
      by_cases h : Λ₀.toPair = PQ <;> simp [h, Λ₀]
    · intro Λ _ hne
      have hn : ¬ IsRuleGrowthDiagram rowLocalRule Λ := fun h ↦
        hne (ruleGrowth_unique_of_matrix rowLocalRule h hΛ₀)
      simp [hn]
    · intro h; exact absurd (Finset.mem_univ Λ₀) h
  rwa [hval] at hsum

/-- As `(q, t) → (∞, ∞)`, `𝒫(Λ)` converges to `1` if `Λ` is the `F^{col}`-dual growth diagram
of `A`, and `0` otherwise. -/
theorem tendsto_dualGrowthFwdProb_atTop {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A)
    [Decidable (IsRuleGrowthDiagram colLocalRule Λ)] :
    Tendsto (fun p : ℝ × ℝ ↦ dualGrowthFwdProb p.1 p.2 Λ) (atTop ×ˢ atTop)
      (𝓝 (if IsRuleGrowthDiagram colLocalRule Λ then (1 : ℝ) else 0)) := by
  have hprod : Tendsto (fun p : ℝ × ℝ ↦ dualGrowthFwdProb p.1 p.2 Λ) (atTop ×ˢ atTop)
      (𝓝 (∏ i : Fin m, ∏ j : Fin n,
        if Λ.grid i.succ j.succ =
            (colRule (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ) (Λ.squareK i j)
              ⟨Λ.grid i.castSucc j.castSucc, Λ.mem_DSetUnion_square i j⟩).1
        then (1 : ℝ) else 0)) := by
    simp_rw [dualGrowthFwdProb_def]
    exact tendsto_finset_prod_real _ fun i _ ↦ tendsto_finset_prod_real _ fun j _ ↦
      tendsto_fwdProb_atTop _ _ (Λ.mem_DSetUnion_square i j) (Λ.mem_USet_square i j)
  have hval : (∏ i : Fin m, ∏ j : Fin n,
      if Λ.grid i.succ j.succ =
          (colRule (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ) (Λ.squareK i j)
            ⟨Λ.grid i.castSucc j.castSucc, Λ.mem_DSetUnion_square i j⟩).1
      then (1 : ℝ) else 0) = if IsRuleGrowthDiagram colLocalRule Λ then (1 : ℝ) else 0 := by
    by_cases h : IsRuleGrowthDiagram colLocalRule Λ
    · simp only [h, ↓reduceIte]
      refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
      have hij := (isRuleGrowthDiagram_iff colLocalRule Λ).mp h i j
      rw [colLocalRule_rule] at hij
      simp only [hij, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [isRuleGrowthDiagram_iff] at h; push Not at h
      obtain ⟨i, j, hne⟩ := h
      rw [colLocalRule_rule] at hne
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hne]))
  rwa [hval] at hprod

/-- As `(q, t) → (∞, ∞)`, `𝒫(A → P, Q)` recovers the deterministic column-insertion dual RSK
bijection `rskStarEquiv colLocalRule`. -/
theorem tendsto_dRSKFwdProb_atTop {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n)
    [Decidable (rskStarEquiv colLocalRule m n A = PQ)] :
    Tendsto (fun p : ℝ × ℝ ↦ dRSKFwdProb p.1 p.2 A PQ) (atTop ×ˢ atTop)
      (𝓝 (if rskStarEquiv colLocalRule m n A = PQ then (1 : ℝ) else 0)) := by
  classical
  have hsum : Tendsto (fun p : ℝ × ℝ ↦ dRSKFwdProb p.1 p.2 A PQ) (atTop ×ˢ atTop)
      (𝓝 (∑ Λ : DualGrowth A,
        if Λ.toPair = PQ then (if IsRuleGrowthDiagram colLocalRule Λ then (1 : ℝ) else 0)
        else 0)) := by
    simp_rw [dRSKFwdProb_def]
    refine tendsto_finset_sum_real _ fun Λ _ ↦ ?_
    by_cases h : Λ.toPair = PQ
    · simp only [h, ↓reduceIte]
      exact tendsto_dualGrowthFwdProb_atTop Λ
    · simp only [h, ↓reduceIte]
      exact tendsto_const_nhds
  have hval : (∑ Λ : DualGrowth A,
      if Λ.toPair = PQ then (if IsRuleGrowthDiagram colLocalRule Λ then (1 : ℝ) else 0) else 0) =
      if rskStarEquiv colLocalRule m n A = PQ then (1 : ℝ) else 0 := by
    let Λ₀ := (ruleGrowthOfMatrix colLocalRule A).1
    have hΛ₀ : IsRuleGrowthDiagram colLocalRule Λ₀ := (ruleGrowthOfMatrix colLocalRule A).2
    rw [Finset.sum_eq_single Λ₀]
    · simp only [hΛ₀, ↓reduceIte, rskStarEquiv_apply]
      by_cases h : Λ₀.toPair = PQ <;> simp [h, Λ₀]
    · intro Λ _ hne
      have hn : ¬ IsRuleGrowthDiagram colLocalRule Λ := fun h ↦
        hne (ruleGrowth_unique_of_matrix colLocalRule h hΛ₀)
      simp [hn]
    · intro h; exact absurd (Finset.mem_univ Λ₀) h
  rwa [hval] at hsum

end DualRSKLimits

/-! ### 5. Jack-Limit Probabilities and Column/Row Sparsity -/

section JackAndWords

/-- A `{0, 1}`-matrix has at most one `1` entry in each column. -/
def HasAtMostOnePerCol {m n : ℕ} (A : BoolMatrix m n) : Prop :=
  ∀ j : Fin n, (Finset.univ.filter fun i : Fin m ↦ A i j = true).card ≤ 1

/-- A `{0, 1}`-matrix has at most one `1` entry in each row. -/
def HasAtMostOnePerRow {m n : ℕ} (A : BoolMatrix m n) : Prop :=
  ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ A i j = true).card ≤ 1

theorem hasAtMostOnePerCol_iff {m n : ℕ} (A : BoolMatrix m n) :
    HasAtMostOnePerCol A ↔
      ∀ j : Fin n, (Finset.univ.filter fun i : Fin m ↦ A i j = true).card ≤ 1 :=
  Iff.rfl

theorem hasAtMostOnePerRow_iff {m n : ℕ} (A : BoolMatrix m n) :
    HasAtMostOnePerRow A ↔
      ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ A i j = true).card ≤ 1 :=
  Iff.rfl

theorem hasAtMostOnePerRow_transpose_iff {m n : ℕ} (A : BoolMatrix m n) :
    HasAtMostOnePerRow A.transpose ↔ HasAtMostOnePerCol A :=
  Iff.rfl

/-- Jack-limit forward probability `𝒫^{Jack}_α(Λ)` of a dual growth `Λ`. -/
noncomputable def dualGrowthJackFwdProb (α : ℝ) {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) : ℝ :=
  ∏ i : Fin m, ∏ j : Fin n,
    jackFwdProb α (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
      (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ)

theorem dualGrowthJackFwdProb_def (α : ℝ) {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) :
    dualGrowthJackFwdProb α Λ =
      ∏ i : Fin m, ∏ j : Fin n,
        jackFwdProb α (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
          (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ) :=
  (rfl)

/-- Jack-limit joint transition probability `𝒫^{Jack}_α(A → P, Q)`. -/
noncomputable def dRSKJackFwdProb (α : ℝ) {m n : ℕ}
    (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) : ℝ := by
  classical
  exact ∑ Λ : DualGrowth A, if Λ.toPair = PQ then dualGrowthJackFwdProb α Λ else 0

/-- Jack-limit marginal `P`-tableau probability `𝒫^{Jack}_α(A → P)`. -/
noncomputable def dRSKJackPProb (α : ℝ) {m n : ℕ}
    (A : BoolMatrix m n) {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) : ℝ := by
  classical
  exact ∑ Λ : DualGrowth A,
    if (⟨Λ.toShape, Λ.toP⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) = ⟨lam, P⟩ then
      dualGrowthJackFwdProb α Λ
    else 0

theorem dRSKJackPProb_def (α : ℝ) {m n : ℕ} (A : BoolMatrix m n) {lam : YoungDiagram}
    (P : TauCeti.BoundedSSYT m lam)
    [DecidableEq (Σ d : YoungDiagram, TauCeti.BoundedSSYT m d)] :
    dRSKJackPProb α A P =
      ∑ Λ : DualGrowth A,
        if (⟨Λ.toShape, Λ.toP⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) = ⟨lam, P⟩ then
          dualGrowthJackFwdProb α Λ
        else 0 := by
  classical
  unfold dRSKJackPProb
  exact Finset.sum_congr rfl fun Λ _ ↦ by split_ifs <;> rfl

/-- The Jack-limit dual growth probability is the `t → 1⁻` limit (`q = t^α`) of
`dualGrowthFwdProb`. -/
theorem tendsto_dualGrowthFwdProb_jack_Ioo {α : ℝ} (hα : 0 < α) {m n : ℕ}
    {A : BoolMatrix m n} (Λ : DualGrowth A) :
    Tendsto (fun t : ℝ ↦ dualGrowthFwdProb (t ^ α) t Λ) (𝓝[Ioo (0 : ℝ) 1] 1)
      (𝓝 (dualGrowthJackFwdProb α Λ)) := by
  rw [dualGrowthJackFwdProb_def]
  simp_rw [dualGrowthFwdProb_def]
  exact tendsto_finset_prod_real _ fun i _ ↦ tendsto_finset_prod_real _ fun j _ ↦
    tendsto_fwdProb_jack_Ioo hα (Λ.mem_DSetUnion_square i j) (Λ.mem_USet_square i j)

/-- The Jack-limit joint probability is the `t → 1⁻` limit (`q = t^α`) of `dRSKFwdProb`. -/
theorem tendsto_dRSKFwdProb_jack_Ioo {α : ℝ} (hα : 0 < α) {m n : ℕ}
    (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    Tendsto (fun t : ℝ ↦ dRSKFwdProb (t ^ α) t A PQ) (𝓝[Ioo (0 : ℝ) 1] 1)
      (𝓝 (dRSKJackFwdProb α A PQ)) := by
  classical
  unfold dRSKJackFwdProb
  simp_rw [dRSKFwdProb_def]
  refine tendsto_finset_sum_real _ fun Λ _ ↦ ?_
  split_ifs
  · exact tendsto_dualGrowthFwdProb_jack_Ioo hα Λ
  · exact tendsto_const_nhds

/-- The Jack-limit marginal `P`-tableau probability is the `t → 1⁻` limit (`q = t^α`) of
`dRSKPProb`. -/
theorem tendsto_dRSKPProb_jack_Ioo {α : ℝ} (hα : 0 < α) {m n : ℕ}
    (A : BoolMatrix m n) {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) :
    Tendsto (fun t : ℝ ↦ dRSKPProb (t ^ α) t A P) (𝓝[Ioo (0 : ℝ) 1] 1)
      (𝓝 (dRSKJackPProb α A P)) := by
  classical
  rw [dRSKJackPProb_def]
  simp_rw [dRSKPProb_def]
  refine tendsto_finset_sum_real _ fun Λ _ ↦ ?_
  split_ifs
  · exact tendsto_dualGrowthFwdProb_jack_Ioo hα Λ
  · exact tendsto_const_nhds

end JackAndWords

end Papers.arxiv_2403_16243
