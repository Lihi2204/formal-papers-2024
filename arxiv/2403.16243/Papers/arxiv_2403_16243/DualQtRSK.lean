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
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2403_16243.DualGrowthProb
public import Papers.arxiv_2403_16243.GrowthInsertion
public import Papers.arxiv_2403_16243.Operators
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import all Papers.arxiv_2403_16243.DualGrowthBase
import all Papers.arxiv_2403_16243.PathLimits

/-!
# The Dual `(q, t)`-RSK Correspondence (`qtRSK*`), Dual Cauchy Identities, and Insertion

This module establishes the main structural theorems of Section 4.4 together with the dual Cauchy
identities of Sections 2.1 and 3.2 of Frieden and Schreier-Aigner (`arXiv:2403.16243`), under
standard Lean axioms:

- **Theorem 4.11 (`thm:dRSK is prob bij`)**: `dRSKProbBijection`, refined scalar identities
  `sum_dRSKFwdProb_eq_psi_mul_phiStar` and `sum_dRSKBwdProb_mul_psi_phiStar_eq_one`, and complete
  `[0, 1]` bounds on `[0, 1)²` via continuity of `dRSKFwdProbReduced` and `dRSKBwdProbReduced`.
- **Corollary 3.6 & Theorem 2.3**: the Macdonald dual Cauchy identity (`macdonald_dual_cauchy`),
  vanishing outside `rectDiagram m n`, and the Schur dual Cauchy identity (`schur_dual_cauchy`)
  over any commutative ring.
- **Remark 4.13 (`rem:skew dual cauchy`)**: skew chains (`HorizChain`, `VertChain`), skew
  Macdonald polynomials (`skewMacdonaldP`), `skewDRSKProbBijection`, and the skew Macdonald dual
  Cauchy identity (`skew_macdonald_dual_cauchy`).
- **Theorem 4.14 (`thm:symmetry of qt prob`)**: transposition symmetries `dRSKFwdProb_transpose`
  and `dRSKBwdProb_transpose`.
- **Definition 4.15 (`def:qtRSK insertion`)**: single-column probabilistic insertion
  `qtRSKInsertProb`, `sum_qtRSKInsertProb_eq_one`, and deterministic limits
  `tendsto_qtRSKInsertProb_zero` and `tendsto_qtRSKInsertProb_atTop`.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators Topology
open Finset Filter Set

/-- Local decidable equality on `YoungDiagram`. -/
local instance instDecidableEqYDDQ : DecidableEq YoungDiagram := decidableEqYD

/-! ### 1. Theorem 4.11: Probabilistic Bijection, Refined Identities, and `[0, 1]` Bounds -/

section ProbBijectionAndBounds

/-- **Theorem 4.11 (`thm:dRSK is prob bij`)**: For generic `(q, t)`, the forward and backward
transition probabilities `dRSKFwdProb` and `dRSKBwdProb` define a probabilistic bijection between
`m × n` `{0, 1}`-matrices (weighted by `matrixWeight`) and pairs of bounded SSYT and dual SSYT of
common shape `λ ⊆ (m^n)` (weighted by `tableauPairWeight`). -/
noncomputable def dRSKProbBijection {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (m n : ℕ) :
    ProbabilisticBijection
      (matrixWeight (K := K) (m := m) (n := n))
      (tableauPairWeight q t (m := m) (n := n)) where
  fwd A PQ := MvPolynomial.C (dRSKFwdProb q t A PQ)
  bwd A PQ := MvPolynomial.C (dRSKBwdProb q t A PQ)
  sum_fwd A := by rw [← map_sum, sum_dRSKFwdProb_eq_one hqt A, map_one]
  sum_bwd PQ := by rw [← map_sum, sum_dRSKBwdProb_eq_one hqt PQ, map_one]
  compat A PQ := dRSK_compat hqt A PQ

@[simp]
theorem dRSKProbBijection_fwd {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    (dRSKProbBijection hqt m n).fwd A PQ = MvPolynomial.C (dRSKFwdProb q t A PQ) :=
  (rfl)

@[simp]
theorem dRSKProbBijection_bwd {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    (dRSKProbBijection hqt m n).bwd A PQ = MvPolynomial.C (dRSKBwdProb q t A PQ) :=
  (rfl)

/-- Scalar compatibility for `qtRSK*`:
`𝒫(A → P, Q) = 𝒫̄(A ← P, Q) · (ψ_P(q, t) · φ*_Q(q, t))`. -/
theorem dRSK_compat_scalar {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKFwdProb q t A PQ =
      dRSKBwdProb q t A PQ * (psiTableau q t PQ.2.1 * phiStarDualTableau q t PQ.2.2) := by
  classical
  rw [dRSKFwdProb_def, dRSKBwdProb_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  split_ifs with h
  · subst h
    rw [dualGrowth_compat_scalar hqt Λ, DualGrowth.toPair_def, mul_assoc]
  · rw [zero_mul]

/-- Refined forward scalar identity (`probabilities.tex:654`):
`∑_A 𝒫(A → P, Q) = ψ_P(q, t) · φ*_Q(q, t)`. -/
theorem sum_dRSKFwdProb_eq_psi_mul_phiStar {K : Type*} [Field K] {q t : K}
    (hqt : IsGenericQT q t) {m n : ℕ} (PQ : BoundedSSYTPair m n) :
    ∑ A : BoolMatrix m n, dRSKFwdProb q t A PQ =
      psiTableau q t PQ.2.1 * phiStarDualTableau q t PQ.2.2 := by
  simp_rw [dRSK_compat_scalar hqt]
  rw [← Finset.sum_mul, sum_dRSKBwdProb_eq_one hqt PQ, one_mul]

/-- Refined backward scalar identity (`probabilities.tex:655`):
`∑_{(P, Q)} 𝒫̄(A ← P, Q) · ψ_P(q, t) · φ*_Q(q, t) = 1`. -/
theorem sum_dRSKBwdProb_mul_psi_phiStar_eq_one {K : Type*} [Field K] {q t : K}
    (hqt : IsGenericQT q t) {m n : ℕ} (A : BoolMatrix m n) :
    ∑ PQ : BoundedSSYTPair m n,
      dRSKBwdProb q t A PQ * psiTableau q t PQ.2.1 * phiStarDualTableau q t PQ.2.2 = 1 := by
  simp_rw [mul_assoc, ← dRSK_compat_scalar hqt]
  exact sum_dRSKFwdProb_eq_one hqt A

private theorem continuousAt_sum_real {ι X : Type*} [TopologicalSpace X] {x : X} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_prod_real {ι X : Type*} [TopologicalSpace X] {x : X} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_zetaProd_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (pS : Fin (remCount lam rho + 1) → ℤ × ℤ) (pR : Fin (remCount lam rho) → ℤ × ℤ)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))
    (hp : IsInterlacedPtPair lam rho hcompat pS pR) :
    ContinuousAt (fun p : ℝ × ℝ ↦ zetaProd (ptBinom p.1 p.2) pS (ptO lam rho hcompat)
      pR (ptI lam rho) R S) (q, t) := by
  have h := zetaProd_prop lam rho hcompat (M := ℝ × ℝ → ℝ)
    (fun F ↦ ContinuousAt F (q, t) ∧ 0 < F (q, t)) ⟨continuousAt_const, zero_lt_one⟩
    (fun _ _ ha hb ↦ ⟨ha.1.mul hb.1, mul_pos ha.2 hb.2⟩)
    (fun _ _ ha hb ↦ ⟨ha.1.div hb.1 (ne_of_gt hb.2), div_pos ha.2 hb.2⟩)
    pS pR R S hp (fun p₁ p₂ p ↦ ptBinom p.1 p.2 p₁ p₂) fun hpt ↦
      ⟨(continuous_const.sub ((continuous_fst.pow _).mul (continuous_snd.pow _))).continuousAt,
        ptBinom_pos_of_Ico hq ht hpt⟩
  have heq : zetaProd (fun p₁ p₂ (p : ℝ × ℝ) ↦ ptBinom p.1 p.2 p₁ p₂) pS (ptO lam rho hcompat)
      pR (ptI lam rho) R S =
      fun p ↦ zetaProd (ptBinom p.1 p.2) pS (ptO lam rho hcompat) pR (ptI lam rho) R S := by
    funext p; simp [zetaProd]
  exact heq ▸ h.1

private theorem continuousAt_probReduced_aux {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (lam rho mu nu : YoungDiagram)
    (P : ℝ → ℝ → YoungDiagram → YoungDiagram → YoungDiagram → YoungDiagram → ℝ)
    (pS : (h : IsCompatiblePair lam rho) → Fin (remCount lam rho + 1) → ℤ × ℤ)
    (pR : (h : IsCompatiblePair lam rho) → Fin (remCount lam rho) → ℤ × ℤ)
    (hp : ∀ h : IsCompatiblePair lam rho, IsInterlacedPtPair lam rho h (pS h) (pR h))
    (hval : ∀ p : ℝ × ℝ, P p.1 p.2 lam rho mu nu =
      if h : IsValidLocalQuad lam rho mu nu then
        p.1 ^ tauExpQ lam rho h.isCompatiblePair (remIdxOf lam rho mu)
            (addIdxOf lam rho nu h.isCompatiblePair) *
          p.2 ^ tauExpT lam rho h.isCompatiblePair (remIdxOf lam rho mu)
            (addIdxOf lam rho nu h.isCompatiblePair) *
          zetaProd (ptBinom p.1 p.2) (pS h.isCompatiblePair) (ptO lam rho h.isCompatiblePair)
            (pR h.isCompatiblePair) (ptI lam rho) (remIdxOf lam rho mu)
            (addIdxOf lam rho nu h.isCompatiblePair)
      else 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ P p.1 p.2 lam rho mu nu) (q, t) := by
  have heq : (fun p : ℝ × ℝ ↦ P p.1 p.2 lam rho mu nu) = _ := funext hval
  rw [heq]
  by_cases h : IsValidLocalQuad lam rho mu nu
  · simp only [h, ↓reduceDIte]
    exact (((continuous_fst.pow _).mul (continuous_snd.pow _)).continuousAt).mul
      (continuousAt_zetaProd_of_Ico hq ht lam rho h.isCompatiblePair _ _ _ _
        (hp h.isCompatiblePair))
  · simp only [h, ↓reduceDIte]; exact continuousAt_const

private theorem continuousAt_dRSKProbReduced_aux {q t : ℝ} {m n : ℕ} (A : BoolMatrix m n)
    (PQ : BoundedSSYTPair m n) [DecidableEq (BoundedSSYTPair m n)]
    (P : ℝ → ℝ → YoungDiagram → YoungDiagram → YoungDiagram → YoungDiagram → ℝ)
    (hP : ∀ lam rho mu nu, ContinuousAt (fun p : ℝ × ℝ ↦ P p.1 p.2 lam rho mu nu) (q, t)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ ∑ Λ : DualGrowth A, if Λ.toPair = PQ then
      ∏ i : Fin m, ∏ j : Fin n, P p.1 p.2 (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
        (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ) else 0) (q, t) := by
  refine continuousAt_sum_real _ fun Λ _ ↦ ?_
  split_ifs
  · exact continuousAt_prod_real _ fun i _ ↦ continuousAt_prod_real _ fun j _ ↦ hP _ _ _ _
  · exact continuousAt_const

private theorem continuousAt_dRSKFwdProbReduced_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    ContinuousAt (fun p : ℝ × ℝ ↦ dRSKFwdProbReduced p.1 p.2 A PQ) (q, t) := by
  classical
  have h1 : (fun p : ℝ × ℝ ↦ dRSKFwdProbReduced p.1 p.2 A PQ) = fun p ↦
      ∑ Λ : DualGrowth A, if Λ.toPair = PQ then
        ∏ i : Fin m, ∏ j : Fin n,
          fwdProbReduced p.1 p.2 (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
            (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ) else 0 := funext fun p ↦ by
    change (∑ Λ : DualGrowth A, _) = _
    exact Finset.sum_congr rfl fun Λ _ ↦ by split_ifs <;> rfl
  rw [h1]
  exact continuousAt_dRSKProbReduced_aux A PQ fwdProbReduced fun lam rho mu nu ↦
    continuousAt_probReduced_aux hq ht lam rho mu nu fwdProbReduced
      (fun h ↦ ptO lam rho h) (fun _ ↦ ptR lam rho) (fun h ↦ isInterlacedPtPair_fwd lam rho h)
      (fun _ ↦ rfl)

private theorem continuousAt_dRSKBwdProbReduced_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    ContinuousAt (fun p : ℝ × ℝ ↦ dRSKBwdProbReduced p.1 p.2 A PQ) (q, t) := by
  classical
  have h1 : (fun p : ℝ × ℝ ↦ dRSKBwdProbReduced p.1 p.2 A PQ) = fun p ↦
      ∑ Λ : DualGrowth A, if Λ.toPair = PQ then
        ∏ i : Fin m, ∏ j : Fin n,
          bwdProbReduced p.1 p.2 (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
            (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ) else 0 := funext fun p ↦ by
    change (∑ Λ : DualGrowth A, _) = _
    exact Finset.sum_congr rfl fun Λ _ ↦ by split_ifs <;> rfl
  rw [h1]
  exact continuousAt_dRSKProbReduced_aux A PQ bwdProbReduced fun lam rho mu nu ↦
    continuousAt_probReduced_aux hq ht lam rho mu nu bwdProbReduced
      (fun h ↦ ptSbar lam rho h) (fun _ ↦ ptI lam rho) (fun h ↦ isInterlacedPtPair_bwd lam rho h)
      (fun _ ↦ rfl)

private theorem eq_one_of_continuousAt_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {f : ℝ × ℝ → ℝ} (hcont : ContinuousAt f (q, t))
    (hIoo : ∀ p : ℝ × ℝ, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → f p = 1) : f (q, t) = 1 := by
  have : (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (q, t)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioo (zero_ne_one' ℝ)]
    exact ⟨⟨hq.1, hq.2.le⟩, ⟨ht.1, ht.2.le⟩⟩
  refine tendsto_nhds_unique (l := 𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (q, t))
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with p hp using (hIoo p hp).symm

/-- Forward sum-to-one for the continuous extension `dRSKFwdProbReduced` on `[0, 1)²`. -/
theorem sum_dRSKFwdProbReduced_eq_one {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {m n : ℕ} (A : BoolMatrix m n) :
    ∑ PQ : BoundedSSYTPair m n, dRSKFwdProbReduced q t A PQ = 1 :=
  eq_one_of_continuousAt_Ico hq ht
    (continuousAt_sum_real _ fun PQ _ ↦ continuousAt_dRSKFwdProbReduced_of_Ico hq ht A PQ)
    fun p hp ↦ by
      rw [← sum_dRSKFwdProb_eq_one (isGenericQT_real_Ioo hp.1.1 hp.1.2 hp.2.1 hp.2.2) A]
      exact Finset.sum_congr rfl fun PQ _ ↦ dRSKFwdProbReduced_eq hp.1.1.ne' hp.2.1.ne' A PQ

/-- Backward sum-to-one for the continuous extension `dRSKBwdProbReduced` on `[0, 1)²`. -/
theorem sum_dRSKBwdProbReduced_eq_one {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {m n : ℕ} (PQ : BoundedSSYTPair m n) :
    ∑ A : BoolMatrix m n, dRSKBwdProbReduced q t A PQ = 1 :=
  eq_one_of_continuousAt_Ico hq ht
    (continuousAt_sum_real _ fun A _ ↦ continuousAt_dRSKBwdProbReduced_of_Ico hq ht A PQ)
    fun p hp ↦ by
      rw [← sum_dRSKBwdProb_eq_one (isGenericQT_real_Ioo hp.1.1 hp.1.2 hp.2.1 hp.2.2) PQ]
      exact Finset.sum_congr rfl fun A _ ↦ dRSKBwdProbReduced_eq hp.1.1.ne' hp.2.1.ne' A PQ

/-- **Theorem 4.11 (`[0, 1]` bound on `[0, 1)²`)**: `dRSKFwdProbReduced q t A PQ ∈ [0, 1]` for all
`q, t ∈ [0, 1)`. -/
theorem dRSKFwdProbReduced_mem_Icc {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKFwdProbReduced q t A PQ ∈ Icc (0 : ℝ) 1 :=
  ⟨dRSKFwdProbReduced_nonneg_of_Ico hq ht A PQ,
    sum_dRSKFwdProbReduced_eq_one hq ht A ▸
      Finset.single_le_sum (fun PQ' _ ↦ dRSKFwdProbReduced_nonneg_of_Ico hq ht A PQ')
        (Finset.mem_univ PQ)⟩

/-- **Theorem 4.11 (`[0, 1]` bound on `[0, 1)²`)**: `dRSKBwdProbReduced q t A PQ ∈ [0, 1]` for all
`q, t ∈ [0, 1)`. -/
theorem dRSKBwdProbReduced_mem_Icc {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKBwdProbReduced q t A PQ ∈ Icc (0 : ℝ) 1 :=
  ⟨dRSKBwdProbReduced_nonneg_of_Ico hq ht A PQ,
    sum_dRSKBwdProbReduced_eq_one hq ht PQ ▸
      Finset.single_le_sum (fun A' _ ↦ dRSKBwdProbReduced_nonneg_of_Ico hq ht A' PQ)
        (Finset.mem_univ A)⟩

end ProbBijectionAndBounds

/-! ### 2. Corollary 3.6 (Macdonald Dual Cauchy) and Theorem 2.3 (Schur Dual Cauchy) -/

section DualCauchy

/-- Expansion of `∏_{i, j} (1 + x_i y_j)` as the sum of `matrixWeight A` over all `{0, 1}`-matrices
`A : BoolMatrix m n`. -/
theorem prod_one_add_X_mul_X_eq_sum_matrixWeight {K : Type*} [CommSemiring K] (m n : ℕ) :
    (∏ i : Fin m, ∏ j : Fin n,
      (1 + MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin m ⊕ Fin n) K)) =
      ∑ A : BoolMatrix m n, matrixWeight (K := K) A := by
  have hprod :
      (∏ i : Fin m, ∏ j : Fin n,
        (1 + MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
          MvPolynomial (Fin m ⊕ Fin n) K)) =
      ∏ p : Fin m × Fin n, ∑ b : Bool,
        if b then MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) else 1 := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by simp [add_comm]
  let e : (Fin m × Fin n → Bool) ≃ BoolMatrix m n :=
    { toFun := fun f i j ↦ f (i, j)
      invFun := fun A p ↦ A p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [hprod, Fintype.prod_sum]
  refine Fintype.sum_equiv e _ _ fun f ↦ ?_
  rw [matrixWeight_def, Fintype.prod_prod_type]
  rfl

private theorem tableauMonomialX_eq {K : Type*} [CommSemiring K] {m n : ℕ} {lam : YoungDiagram}
    (P : TauCeti.BoundedSSYT m lam) :
    tableauMonomialX (K := K) (n := n) P =
      MvPolynomial.monomial (Finsupp.mapDomain Sum.inl (TauCeti.BoundedSSYT.weight P)) 1 := rfl

private theorem tableauMonomialY_eq {K : Type*} [CommSemiring K] {m n : ℕ} {lam : YoungDiagram}
    (Q : TauCeti.BoundedSSYT n lam.transpose) :
    tableauMonomialY (K := K) (m := m) Q =
      MvPolynomial.monomial (Finsupp.mapDomain Sum.inr (TauCeti.BoundedSSYT.weight Q)) 1 := rfl

/-- Sum of `tableauPairWeight q t PQ` over `BoundedSSYTPair m n` equals the Macdonald dual Cauchy
sum `∑_{λ ⊆ (m^n)} P_λ(x; q, t) P_{λ'}(y; t, q)`. -/
theorem sum_tableauPairWeight_eq {K : Type*} [Field K] (q t : K) (m n : ℕ) :
    ∑ PQ : BoundedSSYTPair m n, tableauPairWeight q t PQ =
      ∑ lam ∈ subDiagrams (rectDiagram m n),
        MvPolynomial.rename Sum.inl (macdonaldP q t m lam) *
          MvPolynomial.rename Sum.inr (macdonaldP t q n lam.transpose) := by
  rw [Fintype.sum_sigma]
  trans ∑ lam : {d : YoungDiagram // d ∈ subDiagrams (rectDiagram m n)},
      MvPolynomial.rename Sum.inl (macdonaldP q t m lam.1) *
        MvPolynomial.rename Sum.inr (macdonaldP t q n lam.1.transpose)
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Fintype.sum_prod_type, macdonaldP_def, macdonaldP_transpose_eq_sum_dualSSYT,
      map_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [tableauPairWeight_def, tableauMonomialX_eq, tableauMonomialY_eq,
      MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, mul_one]
  · exact Finset.sum_coe_sort (subDiagrams (rectDiagram m n)) fun lam ↦
      MvPolynomial.rename Sum.inl (macdonaldP q t m lam) *
        MvPolynomial.rename Sum.inr (macdonaldP t q n lam.transpose)

/-- **Corollary 3.6**: Macdonald dual Cauchy identity for generic `(q, t)`:
`∏_{i, j} (1 + x_i y_j) = ∑_{λ ⊆ (m^n)} P_λ(x; q, t) P_{λ'}(y; t, q)`. -/
theorem macdonald_dual_cauchy {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (m n : ℕ) :
    (∏ i : Fin m, ∏ j : Fin n,
      (1 + MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin m ⊕ Fin n) K)) =
      ∑ lam ∈ subDiagrams (rectDiagram m n),
        MvPolynomial.rename Sum.inl (macdonaldP q t m lam) *
          MvPolynomial.rename Sum.inr (macdonaldP t q n lam.transpose) := by
  rw [prod_one_add_X_mul_X_eq_sum_matrixWeight, (dRSKProbBijection hqt m n).sum_weight_eq,
    sum_tableauPairWeight_eq]

private theorem colLen_zero_le_of_boundedSSYT {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) : lam.colLen 0 ≤ m := by
  by_contra hlt; push Not at hlt
  have hge : ∀ r : ℕ, r < lam.colLen 0 → r ≤ T.1 r 0 := fun r ↦ by
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r' ih =>
      intro hr
      have hinc : T.1 r' 0 < T.1 (r' + 1) 0 :=
        T.1.col_strict (Nat.lt_succ_self r') (YoungDiagram.mem_iff_lt_colLen.mpr hr)
      have := ih (Nat.lt_of_succ_lt hr); omega
  have := hge m hlt; have := T.2 m 0 (YoungDiagram.mem_iff_lt_colLen.mpr hlt); omega

/-- If `λ` has more than `m` rows (`¬ λ.colLen 0 ≤ m`), then `P_λ(x_0, …, x_{m-1}; q, t) = 0`. -/
theorem macdonaldP_eq_zero_of_not_le_colLen {K : Type*} [Field K] (q t : K) (m : ℕ)
    {lam : YoungDiagram} (h : ¬ lam.colLen 0 ≤ m) : macdonaldP q t m lam = 0 := by
  rw [macdonaldP_def]
  exact Finset.sum_eq_zero fun T _ ↦ absurd (colLen_zero_le_of_boundedSSYT T) h

/-- If `λ` has more than `n` columns (`¬ λ.rowLen 0 ≤ n`), then
`P_{λ'}(y_0, …, y_{n-1}; t, q) = 0`. -/
theorem macdonaldP_transpose_eq_zero_of_not_le_rowLen {K : Type*} [Field K] (q t : K) (n : ℕ)
    {lam : YoungDiagram} (h : ¬ lam.rowLen 0 ≤ n) : macdonaldP t q n lam.transpose = 0 :=
  macdonaldP_eq_zero_of_not_le_colLen t q n (by simpa only [YoungDiagram.colLen_transpose] using h)

/-- Corollary 3.6 over any finite superset `S ⊇ subDiagrams (rectDiagram m n)`. -/
theorem macdonald_dual_cauchy_of_superset {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (m n : ℕ) {S : Finset YoungDiagram} (hS : subDiagrams (rectDiagram m n) ⊆ S) :
    (∏ i : Fin m, ∏ j : Fin n,
      (1 + MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin m ⊕ Fin n) K)) =
      ∑ lam ∈ S,
        MvPolynomial.rename Sum.inl (macdonaldP q t m lam) *
          MvPolynomial.rename Sum.inr (macdonaldP t q n lam.transpose) := by
  rw [macdonald_dual_cauchy hqt m n]
  refine Finset.sum_subset hS fun lam _ hnot ↦ ?_
  rw [mem_subDiagrams, le_rectDiagram_iff] at hnot; push Not at hnot
  by_cases hc : lam.colLen 0 ≤ m
  · rw [macdonaldP_transpose_eq_zero_of_not_le_rowLen q t n (not_le.mpr (hnot hc)),
      map_zero, mul_zero]
  · rw [macdonaldP_eq_zero_of_not_le_colLen q t m hc, map_zero, zero_mul]

/-- **Theorem 2.3 (`thm: Schur Dual Cauchy`)**: Over any commutative ring `K`,
`∏_{i, j} (1 + x_i y_j) = ∑_{λ ⊆ (m^n)} s_λ(x) s_{λ'}(y)`, proved directly via the
deterministic dual RSK bijection `rskStarEquiv rowLocalRule m n`. -/
theorem schur_dual_cauchy {K : Type*} [CommRing K] (m n : ℕ) :
    (∏ i : Fin m, ∏ j : Fin n,
      (1 + MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin m ⊕ Fin n) K)) =
      ∑ lam ∈ subDiagrams (rectDiagram m n),
        MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly m K lam) *
          MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly n K lam.transpose) := by
  rw [prod_one_add_X_mul_X_eq_sum_matrixWeight]
  have hbij :
      (∑ A : BoolMatrix m n, matrixWeight (K := K) A) =
        ∑ PQ : BoundedSSYTPair m n,
          tableauMonomialX (K := K) PQ.2.1 * tableauMonomialY (K := K) PQ.2.2 := by
    refine Fintype.sum_equiv (rskStarEquiv rowLocalRule m n) _ _ fun A ↦ ?_
    rw [rskStarEquiv_apply, DualGrowth.toPair_def]
    exact matrixWeight_eq_tableauMonomials (ruleGrowthOfMatrix rowLocalRule A).1
  rw [hbij, Fintype.sum_sigma]
  trans ∑ lam : {d : YoungDiagram // d ∈ subDiagrams (rectDiagram m n)},
      MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly m K lam.1) *
        MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly n K lam.1.transpose)
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Fintype.sum_prod_type, TauCeti.diagramSchurPoly_eq_sum, TauCeti.diagramSchurPoly_eq_sum,
      map_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [tableauMonomialX_eq, tableauMonomialY_eq, MvPolynomial.rename_monomial,
      MvPolynomial.rename_monomial]
  · exact Finset.sum_coe_sort (subDiagrams (rectDiagram m n)) fun lam ↦
      MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly m K lam) *
        MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly n K lam.transpose)

end DualCauchy

/-! ### 3. Remark 4.13: Skew Chains, Skew Macdonald Polynomials, and Skew Dual Cauchy -/

section SkewDualCauchy

/-- A horizontal-strip chain `μ = c 0 ≺ c 1 ≺ ⋯ ≺ c m = λ` representing a skew SSYT of shape
`λ / μ` with entries in `Fin m`. -/
structure HorizChain (m : ℕ) (mu lam : YoungDiagram) where
  /-- Sequence of Young diagrams along the chain. -/
  val : Fin (m + 1) → YoungDiagram
  /-- Starting shape equals `μ`. -/
  val_zero : val 0 = mu
  /-- Ending shape equals `λ`. -/
  val_last : val (Fin.last m) = lam
  /-- Each step adds a horizontal strip (`val (i + 1) ≻ val i`). -/
  step : ∀ i : Fin m, (val i.succ).InterlacedBy (val i.castSucc)

/-- A vertical-strip chain `μ = c 0 ≺' c 1 ≺' ⋯ ≺' c n = ρ` representing a skew dual SSYT of
shape `ρ / μ` with entries in `Fin n`. -/
structure VertChain (n : ℕ) (mu rho : YoungDiagram) where
  /-- Sequence of Young diagrams along the chain. -/
  val : Fin (n + 1) → YoungDiagram
  /-- Starting shape equals `μ`. -/
  val_zero : val 0 = mu
  /-- Ending shape equals `ρ`. -/
  val_last : val (Fin.last n) = rho
  /-- Each step adds a vertical strip (`val (j + 1) ≻' val j`). -/
  step : ∀ j : Fin n, (val j.succ).IsVerticalStrip (val j.castSucc)

theorem HorizChain.ext {m : ℕ} {mu lam : YoungDiagram} {c₁ c₂ : HorizChain m mu lam}
    (h : c₁.val = c₂.val) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [HorizChain.mk.injEq]; exact h

theorem VertChain.ext {n : ℕ} {mu rho : YoungDiagram} {c₁ c₂ : VertChain n mu rho}
    (h : c₁.val = c₂.val) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [VertChain.mk.injEq]; exact h

private theorem chain_mono_le {k : ℕ} {f : Fin (k + 1) → YoungDiagram}
    (h : ∀ i : Fin k, f i.castSucc ≤ f i.succ) (i : Fin (k + 1)) : f i ≤ f (Fin.last k) := by
  have aux : ∀ (a c : ℕ) (ha : a < k + 1) (hc : c < k + 1), a ≤ c → f ⟨a, ha⟩ ≤ f ⟨c, hc⟩ := by
    intro a c ha hc hac
    induction c with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ c' ih =>
      rcases eq_or_lt_of_le hac with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (h ⟨c', by omega⟩)
  exact aux i.1 k i.isLt (Nat.lt_succ_self k) (Nat.le_of_lt_succ i.isLt)

theorem finite_horizChain (m : ℕ) (mu lam : YoungDiagram) : Finite (HorizChain m mu lam) := by
  classical
  refine Finite.of_injective
    (β := Fin (m + 1) → {d : YoungDiagram // d ∈ subDiagrams lam})
    (fun c i ↦ ⟨c.val i, mem_subDiagrams.mpr
      ((chain_mono_le (fun j ↦ (c.step j).le) i).trans c.val_last.le)⟩) ?_
  intro c₁ c₂ h
  exact HorizChain.ext (funext fun i ↦ congrArg (fun f ↦ (f i).1) h)

theorem finite_vertChain (n : ℕ) (mu rho : YoungDiagram) : Finite (VertChain n mu rho) := by
  classical
  refine Finite.of_injective
    (β := Fin (n + 1) → {d : YoungDiagram // d ∈ subDiagrams rho})
    (fun c j ↦ ⟨c.val j, mem_subDiagrams.mpr
      ((chain_mono_le (fun i ↦ (c.step i).le) j).trans c.val_last.le)⟩) ?_
  intro c₁ c₂ h
  exact VertChain.ext (funext fun j ↦ congrArg (fun f ↦ (f j).1) h)

noncomputable instance instFintypeHorizChain (m : ℕ) (mu lam : YoungDiagram) :
    Fintype (HorizChain m mu lam) :=
  @Fintype.ofFinite _ (finite_horizChain m mu lam)

noncomputable instance instFintypeVertChain (n : ℕ) (mu rho : YoungDiagram) :
    Fintype (VertChain n mu rho) :=
  @Fintype.ofFinite _ (finite_vertChain n mu rho)

/-- Transposition bijection between vertical-strip chains `μ ≺' ⋯ ≺' ρ` and horizontal-strip
chains `μ' ≺ ⋯ ≺ ρ'`. -/
def vertChainEquivHorizChainTranspose (n : ℕ) (mu rho : YoungDiagram) :
    VertChain n mu rho ≃ HorizChain n mu.transpose rho.transpose where
  toFun c :=
    ⟨fun j ↦ (c.val j).transpose, congrArg YoungDiagram.transpose c.val_zero,
      congrArg YoungDiagram.transpose c.val_last,
      fun j ↦ YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp (c.step j)⟩
  invFun c :=
    ⟨fun j ↦ (c.val j).transpose, by rw [c.val_zero, YoungDiagram.transpose_transpose],
      by rw [c.val_last, YoungDiagram.transpose_transpose],
      fun j ↦ YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr
        (by simpa only [YoungDiagram.transpose_transpose] using c.step j)⟩
  left_inv c := VertChain.ext (funext fun j ↦ YoungDiagram.transpose_transpose (c.val j))
  right_inv c := HorizChain.ext (funext fun j ↦ YoungDiagram.transpose_transpose (c.val j))

/-- Skew weight `ψ_P(q, t) = ∏_i ψ_{c_{i+1} / c_i}(q, t)` of a horizontal-strip chain. -/
def psiChain {K : Type*} [Field K] (q t : K) {m : ℕ} {mu lam : YoungDiagram}
    (c : HorizChain m mu lam) : K :=
  ∏ i : Fin m, psiSkew q t (c.val i.succ) (c.val i.castSucc)

/-- Skew dual weight `φ*_Q(q, t) = ∏_j φ*_{c_{j+1} / c_j}(q, t)` of a vertical-strip chain. -/
def phiStarChain {K : Type*} [Field K] (q t : K) {n : ℕ} {mu rho : YoungDiagram}
    (c : VertChain n mu rho) : K :=
  ∏ j : Fin n, phiStarSkew q t (c.val j.succ) (c.val j.castSucc)

theorem psiChain_def {K : Type*} [Field K] (q t : K) {m : ℕ} {mu lam : YoungDiagram}
    (c : HorizChain m mu lam) :
    psiChain q t c = ∏ i : Fin m, psiSkew q t (c.val i.succ) (c.val i.castSucc) :=
  (rfl)

theorem phiStarChain_def {K : Type*} [Field K] (q t : K) {n : ℕ} {mu rho : YoungDiagram}
    (c : VertChain n mu rho) :
    phiStarChain q t c = ∏ j : Fin n, phiStarSkew q t (c.val j.succ) (c.val j.castSucc) :=
  (rfl)

theorem phiStarChain_eq_psiChain_transpose {K : Type*} [Field K] (q t : K) {n : ℕ}
    {mu rho : YoungDiagram} (c : VertChain n mu rho) :
    phiStarChain q t c = psiChain t q (vertChainEquivHorizChainTranspose n mu rho c) := by
  rw [phiStarChain_def, psiChain_def]
  exact Finset.prod_congr rfl fun j _ ↦ phiStarSkew_eq_psiSkew_transpose q t _ _

/-- Monomial content `i ↦ |c (i + 1)| - |c i|` of a chain of Young diagrams. -/
noncomputable def chainWeight {m : ℕ} (c : Fin (m + 1) → YoungDiagram) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ (c i.succ).card - (c i.castSucc).card

@[simp]
theorem chainWeight_apply {m : ℕ} (c : Fin (m + 1) → YoungDiagram) (i : Fin m) :
    chainWeight c i = (c i.succ).card - (c i.castSucc).card := by
  simp [chainWeight]

/-- Skew Macdonald polynomial `P_{λ / μ}(x_0, …, x_{m-1}; q, t)` via horizontal-strip chains. -/
noncomputable def skewMacdonaldP {K : Type*} [Field K] (q t : K) (m : ℕ)
    (lam mu : YoungDiagram) : MvPolynomial (Fin m) K :=
  ∑ c : HorizChain m mu lam, MvPolynomial.monomial (chainWeight c.val) (psiChain q t c)

theorem skewMacdonaldP_def {K : Type*} [Field K] (q t : K) (m : ℕ) (lam mu : YoungDiagram) :
    skewMacdonaldP q t m lam mu =
      ∑ c : HorizChain m mu lam, MvPolynomial.monomial (chainWeight c.val) (psiChain q t c) :=
  (rfl)

/-- For `μ = ⊥`, the skew Macdonald polynomial `P_{λ / ⊥}` coincides with `P_λ`. -/
@[simp]
theorem skewMacdonaldP_bot {K : Type*} [Field K] (q t : K) (m : ℕ) (lam : YoungDiagram) :
    skewMacdonaldP q t m lam ⊥ = macdonaldP q t m lam := by
  let e1 : TauCeti.BoundedSSYT m lam ≃ HorizChain m ⊥ lam :=
    { toFun := fun T ↦ ⟨fun i ↦ subShape T i.1, subShape_zero T, subShape_self T,
        fun i ↦ interlacedBy_subShape_succ T i.1⟩
      invFun := fun c ↦ cast (congrArg (TauCeti.BoundedSSYT m) c.val_last)
        (chainToBoundedSSYT m c.val c.val_zero c.step)
      left_inv := fun T ↦ by
        dsimp only
        rw [chainToBoundedSSYT_subShape T]
        refine Subtype.ext (SemistandardYoungTableau.ext fun r c ↦ ?_)
        rw [boundedSSYT_cast_val (subShape_self T), boundedSSYT_cast_val (subShape_self T).symm]
      right_inv := fun c ↦ HorizChain.ext (funext fun i ↦ by
        dsimp only
        rw [subShape_cast c.val_last, subShape_chainToBoundedSSYT]) }
  rw [skewMacdonaldP_def, macdonaldP_def]
  refine (Fintype.sum_equiv e1 _ _ fun T ↦ ?_).symm
  refine congrArg₂ (fun d c ↦ MvPolynomial.monomial d c) (Finsupp.ext fun i ↦ ?_) ?_
  · rw [chainWeight_apply]
    exact boundedSSYT_weight_eq_subShape_card_diff T i
  · rw [psiTableau_def, psiChain_def, ← Fin.prod_univ_eq_prod_range]
    rfl

/-- Vertical-strip chain expansion of `P_{ρ' / μ'}(y; t, q)`. -/
theorem skewMacdonaldP_transpose_eq_sum_vertChain {K : Type*} [Field K] (q t : K) (n : ℕ)
    (rho mu : YoungDiagram) :
    skewMacdonaldP t q n rho.transpose mu.transpose =
      ∑ c : VertChain n mu rho, MvPolynomial.monomial (chainWeight c.val) (phiStarChain q t c) := by
  rw [skewMacdonaldP_def]
  refine (Fintype.sum_equiv (vertChainEquivHorizChainTranspose n mu rho) _ _ fun c ↦ ?_).symm
  refine congrArg₂ (fun d a ↦ MvPolynomial.monomial d a) (Finsupp.ext fun j ↦ ?_)
    (phiStarChain_eq_psiChain_transpose q t c)
  simp [vertChainEquivHorizChainTranspose, YoungDiagram.card_transpose]

private theorem horizChain_colLen_le {m : ℕ} {mu lam : YoungDiagram} (c : HorizChain m mu lam) :
    lam.colLen 0 ≤ mu.colLen 0 + m := by
  have aux : ∀ k : ℕ, (hk : k < m + 1) → (c.val ⟨k, hk⟩).colLen 0 ≤ mu.colLen 0 + k := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [h0, c.val_zero, add_zero]
    | succ k' ih =>
      let k0 : Fin m := ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      have hk1 : k0.succ = ⟨k' + 1, hk⟩ := Fin.ext rfl
      have hk0 : k0.castSucc = ⟨k', Nat.lt_of_succ_lt hk⟩ := Fin.ext rfl
      have ih' := ih (Nat.lt_of_succ_lt hk)
      rw [← hk0] at ih'; rw [← hk1]
      by_contra hlt; push Not at hlt
      have hmem' : (mu.colLen 0 + k', 0) ∈ c.val k0.castSucc :=
        (c.step k0).mem_of_lt (Nat.lt_succ_self _) (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
      have := YoungDiagram.mem_iff_lt_colLen.mp hmem'
      omega
  have hm := aux m (Nat.lt_succ_self m)
  have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rwa [hlast, c.val_last] at hm

private theorem vertChain_rowLen_le {n : ℕ} {mu rho : YoungDiagram} (c : VertChain n mu rho) :
    rho.rowLen 0 ≤ mu.rowLen 0 + n := by
  have h := horizChain_colLen_le (vertChainEquivHorizChainTranspose n mu rho c)
  simpa only [YoungDiagram.colLen_transpose] using h

/-- Finite outer bounding box for `ν` in the skew dual Cauchy identity: every `ν` admitting both
a horizontal chain of length `m` from `ρ` and a vertical chain of length `n` from `λ` lies in
`skewOuterBox m n lam rho`. -/
noncomputable def skewOuterBox (m n : ℕ) (lam rho : YoungDiagram) : Finset YoungDiagram :=
  subDiagrams (rectDiagram (rho.colLen 0 + m) (lam.rowLen 0 + n))

theorem mem_skewOuterBox {m n : ℕ} {lam rho nu : YoungDiagram} :
    nu ∈ skewOuterBox m n lam rho ↔
      nu.colLen 0 ≤ rho.colLen 0 + m ∧ nu.rowLen 0 ≤ lam.rowLen 0 + n := by
  rw [skewOuterBox, mem_subDiagrams, le_rectDiagram_iff]

/-- Input space of triples `(A, P, Q)` for the skew `qtRSK*` probabilistic bijection
(Remark 4.13). -/
abbrev SkewInput (m n : ℕ) (lam rho : YoungDiagram) : Type :=
  BoolMatrix m n ×
    Σ mu : {d : YoungDiagram // d ∈ subDiagrams (lam ⊓ rho)},
      HorizChain m mu.1 lam × VertChain n mu.1 rho

/-- Output space of pairs `(P̂, Q̂)` for the skew `qtRSK*` probabilistic bijection (Remark 4.13). -/
abbrev SkewOutput (m n : ℕ) (lam rho : YoungDiagram) : Type :=
  Σ nu : {d : YoungDiagram // d ∈ skewOuterBox m n lam rho},
    HorizChain m rho nu.1 × VertChain n lam nu.1

/-- Weight `ω(A, P, Q) = ω(A) ψ_P(q, t) φ*_Q(q, t) x^P y^Q` on `SkewInput`. -/
noncomputable def skewInputWeight {K : Type*} [Field K] (q t : K) {m n : ℕ}
    {lam rho : YoungDiagram} (x : SkewInput m n lam rho) : MvPolynomial (Fin m ⊕ Fin n) K :=
  matrixWeight x.1 *
    MvPolynomial.C (psiChain q t x.2.2.1 * phiStarChain q t x.2.2.2) *
    MvPolynomial.monomial (Finsupp.mapDomain Sum.inl (chainWeight x.2.2.1.val)) 1 *
    MvPolynomial.monomial (Finsupp.mapDomain Sum.inr (chainWeight x.2.2.2.val)) 1

/-- Weight `ω̄(P̂, Q̂) = ψ_{P̂}(q, t) φ*_{Q̂}(q, t) x^{P̂} y^{Q̂}` on `SkewOutput`. -/
noncomputable def skewOutputWeight {K : Type*} [Field K] (q t : K) {m n : ℕ}
    {lam rho : YoungDiagram} (y : SkewOutput m n lam rho) : MvPolynomial (Fin m ⊕ Fin n) K :=
  MvPolynomial.C (psiChain q t y.2.1 * phiStarChain q t y.2.2) *
    MvPolynomial.monomial (Finsupp.mapDomain Sum.inl (chainWeight y.2.1.val)) 1 *
    MvPolynomial.monomial (Finsupp.mapDomain Sum.inr (chainWeight y.2.2.val)) 1

private def fwdGridToSkewOutput {m n : ℕ} {lam rho : YoungDiagram}
    {x : SkewInput m n lam rho} (g : FwdGrid x.2.2.1.val x.2.2.2.val x.1) :
    SkewOutput m n lam rho :=
  let Phat : HorizChain m rho (g.grid (Fin.last m) (Fin.last n)) :=
    ⟨fun i ↦ g.grid i (Fin.last n), by rw [g.grid_top, x.2.2.2.val_last], rfl,
      fun i ↦ g.interlaced_row i (Fin.last n)⟩
  let Qhat : VertChain n lam (g.grid (Fin.last m) (Fin.last n)) :=
    ⟨fun j ↦ g.grid (Fin.last m) j, by rw [g.grid_left, x.2.2.1.val_last], rfl,
      fun j ↦ g.vertical_col (Fin.last m) j⟩
  ⟨⟨g.grid (Fin.last m) (Fin.last n),
      mem_skewOuterBox.mpr ⟨horizChain_colLen_le Phat, vertChain_rowLen_le Qhat⟩⟩,
    Phat, Qhat⟩

private theorem fwdGridToSkewOutput_val1 {m n : ℕ} {lam rho : YoungDiagram}
    {x : SkewInput m n lam rho} (g : FwdGrid x.2.2.1.val x.2.2.2.val x.1) (i : Fin (m + 1)) :
    (fwdGridToSkewOutput g).2.1.val i = g.grid i (Fin.last n) := rfl

private theorem fwdGridToSkewOutput_val2 {m n : ℕ} {lam rho : YoungDiagram}
    {x : SkewInput m n lam rho} (g : FwdGrid x.2.2.1.val x.2.2.2.val x.1) (j : Fin (n + 1)) :
    (fwdGridToSkewOutput g).2.2.val j = g.grid (Fin.last m) j := rfl

/-- Forward skew transition probability `𝒫(A, P, Q → P̂, Q̂)` (Remark 4.13). -/
noncomputable def skewDRSKFwdProb {K : Type*} [Field K] (q t : K) {m n : ℕ}
    {lam rho : YoungDiagram} (x : SkewInput m n lam rho) (y : SkewOutput m n lam rho) : K := by
  classical
  exact ∑ g : FwdGrid x.2.2.1.val x.2.2.2.val x.1,
    if fwdGridToSkewOutput g = y then
      ∏ i : Fin m, ∏ j : Fin n,
        fwdProb q t (g.grid i.succ j.castSucc) (g.grid i.castSucc j.succ)
          (g.grid i.castSucc j.castSucc) (g.grid i.succ j.succ)
    else 0

/-- Backward skew transition probability `𝒫̄(A, P, Q ← P̂, Q̂)` (Remark 4.13). -/
noncomputable def skewDRSKBwdProb {K : Type*} [Field K] (q t : K) {m n : ℕ}
    {lam rho : YoungDiagram} (x : SkewInput m n lam rho) (y : SkewOutput m n lam rho) : K := by
  classical
  exact ∑ g : FwdGrid x.2.2.1.val x.2.2.2.val x.1,
    if fwdGridToSkewOutput g = y then
      ∏ i : Fin m, ∏ j : Fin n,
        bwdProb q t (g.grid i.succ j.castSucc) (g.grid i.castSucc j.succ)
          (g.grid i.castSucc j.castSucc) (g.grid i.succ j.succ)
    else 0

private theorem local_quad_mem_DSetUnion_USet {lam' rho' mu' nu' : YoungDiagram} (b : Bool)
    (h1 : lam'.InterlacedBy mu') (h2 : rho'.IsVerticalStrip mu')
    (h3 : nu'.IsVerticalStrip lam') (h4 : nu'.InterlacedBy rho')
    (hsq : nu'.card + mu'.card = lam'.card + rho'.card + if b then 1 else 0) :
    let k := (nu'.cells \ (lam' ⊔ rho').cells).card
    mu' ∈ DSetUnion lam' rho' k ∧ nu' ∈ USet lam' rho' k ∧
      k = ((lam' ⊓ rho').cells \ mu'.cells).card + if b then 1 else 0 := by
  have hsup : lam' ⊔ rho' ≤ nu' := sup_le h3.le h4.le
  have hinf : mu' ≤ lam' ⊓ rho' := le_inf h1.le h2.le
  have hsi : (lam' ⊔ rho').cells.card + (lam' ⊓ rho').cells.card =
      lam'.cells.card + rho'.cells.card :=
    Finset.card_union_add_card_inter lam'.cells rho'.cells
  have hs1 := Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsup)
  have hs2 := Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)
  have hl1 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hsup)
  have hl2 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinf)
  simp only [YoungDiagram.card] at hsq
  have hk_eq : (nu'.cells \ (lam' ⊔ rho').cells).card =
      ((lam' ⊓ rho').cells \ mu'.cells).card + if b then 1 else 0 := by omega
  refine ⟨?_, mem_USet.mpr ⟨h3, h4, rfl⟩, hk_eq⟩
  rw [mem_DSetUnion]
  cases b
  · left
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hk_eq
    exact mem_DSet.mpr ⟨h1, h2, hk_eq.symm⟩
  · right
    simp only [↓reduceIte] at hk_eq
    exact ⟨by omega, mem_DSet.mpr ⟨h1, h2, by omega⟩⟩

private theorem nwCount_row_diff {m n : ℕ} (A : BoolMatrix m n) (i : Fin m) :
    nwCount A i.succ (Fin.last n) =
      nwCount A i.castSucc (Fin.last n) +
        (Finset.univ.filter fun j : Fin n ↦ A i j = true).card := by
  classical
  have hsum : ∀ a : Fin (m + 1), nwCount A a (Fin.last n) =
      ∑ r : Fin m, ∑ c : Fin n, if r.1 < a.1 ∧ A r c = true then 1 else 0 := fun a ↦ by
    rw [nwCount_def, Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by simp [c.isLt]
  rw [hsum, hsum, Finset.card_filter]
  have hrow : (∑ j : Fin n, if A i j = true then 1 else 0) =
      ∑ r : Fin m, ∑ c : Fin n, if r.1 = i.1 ∧ A r c = true then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun c _ ↦ by simp
    · intro r _ hne; exact Finset.sum_eq_zero fun c _ ↦ by simp [Fin.val_ne_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hrow, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hA : A r c = true
  · simp only [hA, and_true]; split_ifs <;> omega
  · simp [hA]

private theorem nwCount_col_diff {m n : ℕ} (A : BoolMatrix m n) (j : Fin n) :
    nwCount A (Fin.last m) j.succ =
      nwCount A (Fin.last m) j.castSucc +
        (Finset.univ.filter fun i : Fin m ↦ A i j = true).card := by
  have h := nwCount_row_diff A.transpose j
  rwa [nwCount_transpose, nwCount_transpose] at h

private theorem matrixWeight_eq_monomial_rowColSum {K : Type*} [CommSemiring K] {m n : ℕ}
    (A : BoolMatrix m n) :
    matrixWeight (K := K) A =
      MvPolynomial.monomial
        (Finsupp.mapDomain Sum.inl
          (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦
            (Finset.univ.filter fun j : Fin n ↦ A i j = true).card) +
        Finsupp.mapDomain Sum.inr
          (Finsupp.equivFunOnFinite.symm fun j : Fin n ↦
            (Finset.univ.filter fun i : Fin m ↦ A i j = true).card)) 1 := by
  let Λ : DualGrowth A := (ruleGrowthOfMatrix rowLocalRule A).1
  rw [matrixWeight_eq_tableauMonomials Λ, tableauMonomialX_eq, tableauMonomialY_eq,
    MvPolynomial.monomial_mul_monomial, mul_one]
  refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : K)) (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg (Finsupp.mapDomain Sum.inl) (Finsupp.ext fun i ↦ weight_toP_eq_rowSum Λ i)
  · exact congrArg (Finsupp.mapDomain Sum.inr) (Finsupp.ext fun j ↦ weight_toQ_eq_colSum Λ j)

private theorem fwdGrid_monomial_compat {K : Type*} [CommSemiring K] {m n : ℕ}
    {lam rho : YoungDiagram} {x : SkewInput m n lam rho}
    (g : FwdGrid x.2.2.1.val x.2.2.2.val x.1) :
    matrixWeight (K := K) x.1 *
      MvPolynomial.monomial (Finsupp.mapDomain Sum.inl (chainWeight x.2.2.1.val)) 1 *
      MvPolynomial.monomial (Finsupp.mapDomain Sum.inr (chainWeight x.2.2.2.val)) 1 =
    MvPolynomial.monomial (Finsupp.mapDomain Sum.inl (chainWeight (fwdGridToSkewOutput g).2.1.val))
        1 *
      MvPolynomial.monomial
        (Finsupp.mapDomain Sum.inr (chainWeight (fwdGridToSkewOutput g).2.2.val)) 1 := by
  rw [matrixWeight_eq_monomial_rowColSum, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
  refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : K)) ?_
  ext z; simp only [Finsupp.add_apply]
  rcases z with i | j
  · have hzero : ∀ f : Fin n →₀ ℕ, Finsupp.mapDomain Sum.inr f (Sum.inl i) = 0 := fun f ↦ by
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; cases h
    rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective, hzero, hzero, hzero,
      add_zero, add_zero, add_zero, chainWeight_apply, chainWeight_apply]
    change (Finset.univ.filter fun j : Fin n ↦ x.1 i j = true).card +
        ((x.2.2.1.val i.succ).card - (x.2.2.1.val i.castSucc).card) =
      (g.grid i.succ (Fin.last n)).card - (g.grid i.castSucc (Fin.last n)).card
    have h1 := g.card_add_corner i.succ (Fin.last n)
    have h0 := g.card_add_corner i.castSucc (Fin.last n)
    have hnw := nwCount_row_diff x.1 i
    have hle1 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (x.2.2.1.step i).le)
    have hle2 := Finset.card_le_card
      (YoungDiagram.cells_subset_iff.mpr (g.interlaced_row i (Fin.last n)).le)
    simp only [YoungDiagram.card] at h1 h0 ⊢; omega
  · have hzero : ∀ f : Fin m →₀ ℕ, Finsupp.mapDomain Sum.inl f (Sum.inr j) = 0 := fun f ↦ by
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; cases h
    rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, hzero, hzero, hzero,
      zero_add, add_zero, zero_add, chainWeight_apply, chainWeight_apply]
    change (Finset.univ.filter fun i : Fin m ↦ x.1 i j = true).card +
        ((x.2.2.2.val j.succ).card - (x.2.2.2.val j.castSucc).card) =
      (g.grid (Fin.last m) j.succ).card - (g.grid (Fin.last m) j.castSucc).card
    have h1 := g.card_add_corner (Fin.last m) j.succ
    have h0 := g.card_add_corner (Fin.last m) j.castSucc
    have hnw := nwCount_col_diff x.1 j
    have hle1 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (x.2.2.2.step j).le)
    have hle2 := Finset.card_le_card
      (YoungDiagram.cells_subset_iff.mpr (g.vertical_col (Fin.last m) j).le)
    simp only [YoungDiagram.card] at h1 h0 ⊢; omega

private theorem skewOutput_ext {m n : ℕ} {lam rho : YoungDiagram}
    {d₁ d₂ : {d : YoungDiagram // d ∈ skewOuterBox m n lam rho}} (hd : d₁.1 = d₂.1)
    {P₁ : HorizChain m rho d₁.1} {Q₁ : VertChain n lam d₁.1}
    {P₂ : HorizChain m rho d₂.1} {Q₂ : VertChain n lam d₂.1}
    (hP : ∀ i, P₁.val i = P₂.val i) (hQ : ∀ j, Q₁.val j = Q₂.val j) :
    (⟨d₁, P₁, Q₁⟩ : SkewOutput m n lam rho) = ⟨d₂, P₂, Q₂⟩ := by
  rcases d₁ with ⟨nu₁, h1⟩; rcases d₂ with ⟨nu₂, h2⟩
  dsimp only at hd; subst hd
  congr 1; exact Prod.ext (HorizChain.ext (funext hP)) (VertChain.ext (funext hQ))

private theorem skewInput_ext {m n : ℕ} {lam rho : YoungDiagram} {A₁ A₂ : BoolMatrix m n}
    (hA : A₁ = A₂) {d₁ d₂ : {d : YoungDiagram // d ∈ subDiagrams (lam ⊓ rho)}} (hd : d₁.1 = d₂.1)
    {P₁ : HorizChain m d₁.1 lam} {Q₁ : VertChain n d₁.1 rho}
    {P₂ : HorizChain m d₂.1 lam} {Q₂ : VertChain n d₂.1 rho}
    (hP : ∀ i, P₁.val i = P₂.val i) (hQ : ∀ j, Q₁.val j = Q₂.val j) :
    ((A₁, ⟨d₁, P₁, Q₁⟩) : SkewInput m n lam rho) = (A₂, ⟨d₂, P₂, Q₂⟩) := by
  subst hA; rcases d₁ with ⟨m₁, h1⟩; rcases d₂ with ⟨m₂, h2⟩
  dsimp only at hd; subst hd
  congr 1; congr 1; exact Prod.ext (HorizChain.ext (funext hP)) (VertChain.ext (funext hQ))

private theorem sigma_fwdGrid_ext {m n : ℕ} {lam rho : YoungDiagram} {y : SkewOutput m n lam rho}
    {x₁ x₂ : SkewInput m n lam rho} (hx : x₁ = x₂)
    {g₁ : {g : FwdGrid x₁.2.2.1.val x₁.2.2.2.val x₁.1 // fwdGridToSkewOutput g = y}}
    {g₂ : {g : FwdGrid x₂.2.2.1.val x₂.2.2.2.val x₂.1 // fwdGridToSkewOutput g = y}}
    (hgrid : ∀ i j, g₁.1.grid i j = g₂.1.grid i j) :
    (⟨x₁, g₁⟩ : Σ x : SkewInput m n lam rho,
      {g : FwdGrid x.2.2.1.val x.2.2.2.val x.1 // fwdGridToSkewOutput g = y}) = ⟨x₂, g₂⟩ := by
  subst hx
  exact congrArg (Sigma.mk x₁)
    (Subtype.ext (FwdGrid.ext (funext fun i ↦ funext fun j ↦ hgrid i j)))

private def skewBwdEquiv {m n : ℕ} {lam rho : YoungDiagram}
    (nu : {d : YoungDiagram // d ∈ skewOuterBox m n lam rho})
    (Phat : HorizChain m rho nu.1) (Qhat : VertChain n lam nu.1) :
    (Σ x : SkewInput m n lam rho,
      {g : FwdGrid x.2.2.1.val x.2.2.2.val x.1 //
        fwdGridToSkewOutput g = ⟨nu, Phat, Qhat⟩}) ≃
      BwdGrid Qhat.val Phat.val where
  toFun := fun ⟨x, g, hg⟩ ↦
    ⟨g.grid, x.1,
      fun j ↦ (fwdGridToSkewOutput_val2 g j).symm.trans
        (congrArg (fun z : SkewOutput m n lam rho ↦ z.2.2.val j) hg),
      fun i ↦ (fwdGridToSkewOutput_val1 g i).symm.trans
        (congrArg (fun z : SkewOutput m n lam rho ↦ z.2.1.val i) hg),
      g.interlaced_row, g.vertical_col, g.sq⟩
  invFun := fun p ↦
    have hmu_l : p.grid 0 0 ≤ lam := by
      have h1 := chain_mono_le (f := fun i ↦ p.grid i 0) (fun i ↦ (p.interlaced_row i 0).le) 0
      rwa [p.grid_bot 0, Qhat.val_zero] at h1
    have hmu_r : p.grid 0 0 ≤ rho := by
      have h1 := chain_mono_le (f := fun j ↦ p.grid 0 j) (fun j ↦ (p.vertical_col 0 j).le) 0
      rwa [p.grid_right 0, Phat.val_zero] at h1
    let P : HorizChain m (p.grid 0 0) lam :=
      ⟨fun i ↦ p.grid i 0, rfl, by rw [p.grid_bot, Qhat.val_zero], fun i ↦ p.interlaced_row i 0⟩
    let Q : VertChain n (p.grid 0 0) rho :=
      ⟨fun j ↦ p.grid 0 j, rfl, by rw [p.grid_right, Phat.val_zero], fun j ↦ p.vertical_col 0 j⟩
    let x : SkewInput m n lam rho :=
      (p.mat, ⟨⟨p.grid 0 0, mem_subDiagrams.mpr (le_inf hmu_l hmu_r)⟩, P, Q⟩)
    let g : FwdGrid x.2.2.1.val x.2.2.2.val x.1 :=
      ⟨p.grid, fun _ ↦ rfl, fun _ ↦ rfl, p.interlaced_row, p.vertical_col, p.sq⟩
    have hnu_eq : g.grid (Fin.last m) (Fin.last n) = nu.1 := by
      change p.grid (Fin.last m) (Fin.last n) = nu.1
      rw [p.grid_right (Fin.last m), Phat.val_last]
    ⟨x, ⟨g, skewOutput_ext hnu_eq p.grid_right p.grid_bot⟩⟩
  left_inv := fun ⟨⟨A, ⟨⟨mu, hmu⟩, P, Q⟩⟩, g, _⟩ ↦
    sigma_fwdGrid_ext
      (skewInput_ext rfl (by dsimp only; rw [g.grid_left 0, P.val_zero]) g.grid_left g.grid_top)
      (fun _ _ ↦ rfl)
  right_inv := fun _ ↦ BwdGrid.ext rfl rfl

private theorem skewBwdEquiv_grid {m n : ℕ} {lam rho : YoungDiagram}
    (nu : {d : YoungDiagram // d ∈ skewOuterBox m n lam rho})
    (Phat : HorizChain m rho nu.1) (Qhat : VertChain n lam nu.1)
    (s : Σ x : SkewInput m n lam rho,
      {g : FwdGrid x.2.2.1.val x.2.2.2.val x.1 // fwdGridToSkewOutput g = ⟨nu, Phat, Qhat⟩}) :
    (skewBwdEquiv nu Phat Qhat s).grid = s.2.1.grid := rfl

private theorem sum_skewDRSKBwdProb_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} {lam rho : YoungDiagram} (y : SkewOutput m n lam rho) :
    ∑ x : SkewInput m n lam rho, skewDRSKBwdProb q t x y = 1 := by
  classical
  rcases y with ⟨nu, Phat, Qhat⟩
  let w : (Fin (m + 1) → Fin (n + 1) → YoungDiagram) → K := fun G ↦
    ∏ i : Fin m, ∏ j : Fin n,
      bwdProb q t (G i.succ j.castSucc) (G i.castSucc j.succ)
        (G i.castSucc j.castSucc) (G i.succ j.succ)
  let e := skewBwdEquiv nu Phat Qhat
  have hsigma :
      (∑ s : (Σ x : SkewInput m n lam rho,
          {g : FwdGrid x.2.2.1.val x.2.2.2.val x.1 //
            fwdGridToSkewOutput g = ⟨nu, Phat, Qhat⟩}), w s.2.1.grid) =
      ∑ x : SkewInput m n lam rho,
        ∑ g : {g : FwdGrid x.2.2.1.val x.2.2.2.val x.1 //
          fwdGridToSkewOutput g = ⟨nu, Phat, Qhat⟩}, w g.1.grid :=
    Fintype.sum_sigma _
  calc ∑ x : SkewInput m n lam rho, skewDRSKBwdProb q t x ⟨nu, Phat, Qhat⟩
      = ∑ x : SkewInput m n lam rho,
          ∑ g : {g : FwdGrid x.2.2.1.val x.2.2.2.val x.1 //
            fwdGridToSkewOutput g = ⟨nu, Phat, Qhat⟩}, w g.1.grid :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [skewDRSKBwdProb, ← Finset.sum_filter]
          exact Finset.sum_subtype
            (p := fun g : FwdGrid x.2.2.1.val x.2.2.2.val x.1 ↦
              fwdGridToSkewOutput g = ⟨nu, Phat, Qhat⟩)
            (Finset.univ.filter fun g : FwdGrid x.2.2.1.val x.2.2.2.val x.1 ↦
              fwdGridToSkewOutput g = ⟨nu, Phat, Qhat⟩)
            (fun _ ↦ by simp) (fun g ↦ w g.grid)
    _ = ∑ s : (Σ x : SkewInput m n lam rho,
          {g : FwdGrid x.2.2.1.val x.2.2.2.val x.1 //
            fwdGridToSkewOutput g = ⟨nu, Phat, Qhat⟩}), w s.2.1.grid := hsigma.symm
    _ = ∑ p : BwdGrid Qhat.val Phat.val, w p.grid :=
        Fintype.sum_equiv e _ _ fun s ↦ by simp only [e, skewBwdEquiv_grid]
    _ = 1 := sum_bwdGrid_eq_one hqt m n Qhat.val Phat.val
        (Phat.val_last.trans Qhat.val_last.symm) Qhat.step Phat.step

private theorem skewDRSK_compat {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} {lam rho : YoungDiagram} (x : SkewInput m n lam rho) (y : SkewOutput m n lam rho) :
    skewInputWeight q t x * MvPolynomial.C (skewDRSKFwdProb q t x y) =
      MvPolynomial.C (skewDRSKBwdProb q t x y) * skewOutputWeight q t y := by
  classical
  rw [skewDRSKFwdProb, skewDRSKBwdProb, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  split_ifs with hg
  · subst hg
    have htele := grid_telescoping_compat hqt g.grid fun i j ↦ by
      have hv := local_quad_mem_DSetUnion_USet (x.1 i j) (g.interlaced_row i j.castSucc)
        (g.vertical_col i.castSucc j) (g.vertical_col i.succ j) (g.interlaced_row i j.succ)
        (g.sq i j)
      exact omegaLocal_mul_fwdProb_eq_bwdProb_mul_omegaBarLocal hqt hv.1 hv.2.1
    have hL1 : (∏ i : Fin m, psiSkew q t (g.grid i.succ 0) (g.grid i.castSucc 0)) =
        psiChain q t x.2.2.1 :=
      Finset.prod_congr rfl fun i _ ↦ by rw [g.grid_left, g.grid_left]
    have hL2 : (∏ j : Fin n, phiStarSkew q t (g.grid 0 j.succ) (g.grid 0 j.castSucc)) =
        phiStarChain q t x.2.2.2 :=
      Finset.prod_congr rfl fun j _ ↦ by rw [g.grid_top, g.grid_top]
    rw [hL1, hL2] at htele
    have hteleC := congrArg (MvPolynomial.C (σ := Fin m ⊕ Fin n)) htele
    simp only [map_mul] at hteleC
    have hmon := fwdGrid_monomial_compat (K := K) g
    rw [skewInputWeight, skewOutputWeight, map_mul, map_mul]
    set M1 := MvPolynomial.monomial (Finsupp.mapDomain Sum.inl (chainWeight x.2.2.1.val)) (1 : K)
    set M2 := MvPolynomial.monomial (Finsupp.mapDomain Sum.inr (chainWeight x.2.2.2.val)) (1 : K)
    set M3 := MvPolynomial.monomial
      (Finsupp.mapDomain Sum.inl (chainWeight (fwdGridToSkewOutput g).2.1.val)) (1 : K)
    set M4 := MvPolynomial.monomial
      (Finsupp.mapDomain Sum.inr (chainWeight (fwdGridToSkewOutput g).2.2.val)) (1 : K)
    set F := ∏ i : Fin m, ∏ j : Fin n,
      fwdProb q t (g.grid i.succ j.castSucc) (g.grid i.castSucc j.succ)
        (g.grid i.castSucc j.castSucc) (g.grid i.succ j.succ)
    set B := ∏ i : Fin m, ∏ j : Fin n,
      bwdProb q t (g.grid i.succ j.castSucc) (g.grid i.castSucc j.succ)
        (g.grid i.castSucc j.castSucc) (g.grid i.succ j.succ)
    set R1 := ∏ i : Fin m,
      psiSkew q t (g.grid i.succ (Fin.last n)) (g.grid i.castSucc (Fin.last n))
    set R2 := ∏ j : Fin n,
      phiStarSkew q t (g.grid (Fin.last m) j.succ) (g.grid (Fin.last m) j.castSucc)
    change matrixWeight x.1 * (MvPolynomial.C (psiChain q t x.2.2.1) *
        MvPolynomial.C (phiStarChain q t x.2.2.2)) * M1 * M2 * MvPolynomial.C F =
      MvPolynomial.C B * (MvPolynomial.C R1 * MvPolynomial.C R2 * M3 * M4)
    calc matrixWeight x.1 * (MvPolynomial.C (psiChain q t x.2.2.1) *
            MvPolynomial.C (phiStarChain q t x.2.2.2)) * M1 * M2 * MvPolynomial.C F
        = (matrixWeight x.1 * M1 * M2) * (MvPolynomial.C (psiChain q t x.2.2.1) *
            MvPolynomial.C (phiStarChain q t x.2.2.2) * MvPolynomial.C F) := by ring
      _ = (M3 * M4) * (MvPolynomial.C B * MvPolynomial.C R1 * MvPolynomial.C R2) := by
          rw [hmon, hteleC]
      _ = MvPolynomial.C B * (MvPolynomial.C R1 * MvPolynomial.C R2 * M3 * M4) := by ring
  · simp

/-- **Remark 4.13 (`rem:skew dual cauchy`)**: For fixed partitions `λ, ρ` and generic `(q, t)`,
`skewDRSKFwdProb` and `skewDRSKBwdProb` define a probabilistic bijection between
`SkewInput m n lam rho` and `SkewOutput m n lam rho`. -/
noncomputable def skewDRSKProbBijection {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (m n : ℕ) (lam rho : YoungDiagram) :
    ProbabilisticBijection
      (skewInputWeight q t (m := m) (n := n) (lam := lam) (rho := rho))
      (skewOutputWeight q t (m := m) (n := n) (lam := lam) (rho := rho)) where
  fwd x y := MvPolynomial.C (skewDRSKFwdProb q t x y)
  bwd x y := MvPolynomial.C (skewDRSKBwdProb q t x y)
  sum_fwd x := by
    classical
    rw [← map_sum]
    have h1 : ∑ y : SkewOutput m n lam rho, skewDRSKFwdProb q t x y = 1 := by
      simp_rw [skewDRSKFwdProb]; rw [Finset.sum_comm]
      have hinner : ∀ g : FwdGrid x.2.2.1.val x.2.2.2.val x.1,
          (∑ y : SkewOutput m n lam rho, if fwdGridToSkewOutput g = y then
            ∏ i : Fin m, ∏ j : Fin n,
              fwdProb q t (g.grid i.succ j.castSucc) (g.grid i.castSucc j.succ)
                (g.grid i.castSucc j.castSucc) (g.grid i.succ j.succ) else 0) =
          ∏ i : Fin m, ∏ j : Fin n,
            fwdProb q t (g.grid i.succ j.castSucc) (g.grid i.castSucc j.succ)
              (g.grid i.castSucc j.castSucc) (g.grid i.succ j.succ) := fun _ ↦ by simp
      simp_rw [hinner]
      exact sum_fwdGrid_eq_one hqt m n x.2.2.1.val x.2.2.2.val
        (x.2.2.1.val_zero.trans x.2.2.2.val_zero.symm) x.2.2.1.step x.2.2.2.step x.1
    rw [h1, map_one]
  sum_bwd y := by rw [← map_sum, sum_skewDRSKBwdProb_eq_one hqt y, map_one]
  compat x y := skewDRSK_compat hqt x y

/-- **Remark 4.13 (eq. (4.11), Skew Macdonald Dual Cauchy Identity)**: for any partitions `λ, ρ`
and generic `(q, t)`,
`(∏_{i, j} (1 + x_i y_j)) · ∑_{μ ≤ λ ∩ ρ} P_{λ/μ}(x; q, t) P_{ρ'/μ'}(y; t, q)
  = ∑_{ν ∈ skewOuterBox m n λ ρ} P_{ν/ρ}(x; q, t) P_{ν'/λ'}(y; t, q)`. -/
theorem skew_macdonald_dual_cauchy {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (m n : ℕ) (lam rho : YoungDiagram) :
    (∏ i : Fin m, ∏ j : Fin n,
      (1 + MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin m ⊕ Fin n) K)) *
      (∑ mu ∈ subDiagrams (lam ⊓ rho),
        MvPolynomial.rename Sum.inl (skewMacdonaldP q t m lam mu) *
          MvPolynomial.rename Sum.inr (skewMacdonaldP t q n rho.transpose mu.transpose)) =
    ∑ nu ∈ skewOuterBox m n lam rho,
      MvPolynomial.rename Sum.inl (skewMacdonaldP q t m nu rho) *
        MvPolynomial.rename Sum.inr (skewMacdonaldP t q n nu.transpose lam.transpose) := by
  have hpair : ∀ (a b c d : YoungDiagram),
      (∑ pq : HorizChain m a b × VertChain n c d,
        MvPolynomial.C (psiChain q t pq.1 * phiStarChain q t pq.2) *
          MvPolynomial.monomial (Finsupp.mapDomain Sum.inl (chainWeight pq.1.val)) 1 *
          MvPolynomial.monomial (Finsupp.mapDomain Sum.inr (chainWeight pq.2.val)) 1) =
        MvPolynomial.rename Sum.inl (skewMacdonaldP q t m b a) *
          MvPolynomial.rename Sum.inr (skewMacdonaldP t q n d.transpose c.transpose) := by
    intro a b c d
    rw [Fintype.sum_prod_type, skewMacdonaldP_def, skewMacdonaldP_transpose_eq_sum_vertChain,
      map_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, mul_one]
  have hL :
      (∏ i : Fin m, ∏ j : Fin n,
        (1 + MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
          MvPolynomial (Fin m ⊕ Fin n) K)) *
        (∑ mu ∈ subDiagrams (lam ⊓ rho),
          MvPolynomial.rename Sum.inl (skewMacdonaldP q t m lam mu) *
            MvPolynomial.rename Sum.inr (skewMacdonaldP t q n rho.transpose mu.transpose)) =
      ∑ x : SkewInput m n lam rho, skewInputWeight q t x := by
    rw [prod_one_add_X_mul_X_eq_sum_matrixWeight, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum, Fintype.sum_sigma, ← Finset.sum_coe_sort (subDiagrams (lam ⊓ rho))]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [← hpair mu.1 lam mu.1 rho, Finset.mul_sum]
    exact Finset.sum_congr rfl fun pq _ ↦ by rw [skewInputWeight]; ring
  have hR :
      (∑ y : SkewOutput m n lam rho, skewOutputWeight q t y) =
      ∑ nu ∈ skewOuterBox m n lam rho,
        MvPolynomial.rename Sum.inl (skewMacdonaldP q t m nu rho) *
          MvPolynomial.rename Sum.inr (skewMacdonaldP t q n nu.transpose lam.transpose) := by
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (skewOuterBox m n lam rho)]
    exact Finset.sum_congr rfl fun nu _ ↦ hpair rho nu.1 lam nu.1
  rw [hL, (skewDRSKProbBijection hqt m n lam rho).sum_weight_eq, hR]

end SkewDualCauchy

/-! ### 4. Theorem 4.14: Transposition Symmetry of `qtRSK*` Probabilities -/

section Symmetry

private def dualGrowthTransposeEquiv {m n : ℕ} (A : BoolMatrix m n) :
    DualGrowth A ≃ DualGrowth A.transpose where
  toFun := DualGrowth.transpose
  invFun Λ' := cast (congrArg DualGrowth (Matrix.transpose_transpose A)) Λ'.transpose
  left_inv Λ := by
    ext i j c
    rw [DualGrowth.dualGrowth_cast_grid (Matrix.transpose_transpose A),
      DualGrowth.transpose_grid, DualGrowth.transpose_grid, YoungDiagram.transpose_transpose]
  right_inv Λ' := by
    ext j i c
    rw [DualGrowth.transpose_grid, DualGrowth.dualGrowth_cast_grid (Matrix.transpose_transpose A),
      DualGrowth.transpose_grid, YoungDiagram.transpose_transpose]

private theorem dRSKProb_transpose_aux {K : Type*} [Field K] {m n : ℕ} (A : BoolMatrix m n)
    (PQ : BoundedSSYTPair m n) [DecidableEq (BoundedSSYTPair n m)]
    [DecidableEq (BoundedSSYTPair m n)]
    (F : DualGrowth A.transpose → K) (G : DualGrowth A → K)
    (hFG : ∀ Λ : DualGrowth A, F Λ.transpose = G Λ) :
    (∑ Λ : DualGrowth A.transpose,
        if Λ.toPair = BoundedSSYTPair.swapPair PQ then F Λ else 0) =
      ∑ Λ : DualGrowth A, if Λ.toPair = PQ then G Λ else 0 := by
  refine (Fintype.sum_equiv (dualGrowthTransposeEquiv A) _ _ fun Λ ↦ ?_).symm
  have hiff : Λ.toPair = PQ ↔ Λ.transpose.toPair = BoundedSSYTPair.swapPair PQ := by
    rw [DualGrowth.toPair_transpose]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by simpa using congrArg BoundedSSYTPair.swapPair h⟩
  change (if Λ.toPair = PQ then G Λ else 0) =
    if Λ.transpose.toPair = BoundedSSYTPair.swapPair PQ then F Λ.transpose else 0
  rw [if_congr hiff rfl rfl]; split_ifs
  · exact (hFG Λ).symm
  · rfl

/-- **Theorem 4.14 (`thm:symmetry of qt prob`, forward)**:
`𝒫(A^T → Q', P')[q, t] = 𝒫(A → P, Q)[t⁻¹, q⁻¹]`. -/
theorem dRSKFwdProb_transpose {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKFwdProb q t A.transpose (BoundedSSYTPair.swapPair PQ) = dRSKFwdProb t⁻¹ q⁻¹ A PQ := by
  classical
  rw [dRSKFwdProb_def, dRSKFwdProb_def]
  exact dRSKProb_transpose_aux A PQ (fun Λ ↦ dualGrowthFwdProb q t Λ)
    (fun Λ ↦ dualGrowthFwdProb t⁻¹ q⁻¹ Λ) (dualGrowthFwdProb_transpose q t)

/-- **Theorem 4.14 (`thm:symmetry of qt prob`, backward)**:
`𝒫̄(A^T ← Q', P')[q, t] = 𝒫̄(A ← P, Q)[t⁻¹, q⁻¹]`. -/
theorem dRSKBwdProb_transpose {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKBwdProb q t A.transpose (BoundedSSYTPair.swapPair PQ) = dRSKBwdProb t⁻¹ q⁻¹ A PQ := by
  classical
  rw [dRSKBwdProb_def, dRSKBwdProb_def]
  exact dRSKProb_transpose_aux A PQ (fun Λ ↦ dualGrowthBwdProb q t Λ)
    (fun Λ ↦ dualGrowthBwdProb t⁻¹ q⁻¹ Λ) (dualGrowthBwdProb_transpose q t)

end Symmetry

/-! ### 5. Definition 4.15: Single-Column Dual `(q, t)`-RSK Insertion -/

section QTInsertion

/-- Validity predicate for a single-column dual `(q, t)`-RSK insertion `col → T = T'`: each
sub-shape `T'^{(i)}` differs from `T^{(i)}` by a vertical strip and each square satisfies the
local cardinality law determined by `col i`. -/
def IsValidInsertStep {m : ℕ} (col : Fin m → Bool) {lam lam' : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (T' : TauCeti.BoundedSSYT m lam') : Prop :=
  (∀ i : Fin (m + 1), (subShape T' i.1).IsVerticalStrip (subShape T i.1)) ∧
    ∀ i : Fin m,
      (subShape T' (i.1 + 1)).card + (subShape T i.1).card =
        (subShape T (i.1 + 1)).card + (subShape T' i.1).card + if col i then 1 else 0

theorem isValidInsertStep_iff {m : ℕ} (col : Fin m → Bool) {lam lam' : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (T' : TauCeti.BoundedSSYT m lam') :
    IsValidInsertStep col T T' ↔
      (∀ i : Fin (m + 1), (subShape T' i.1).IsVerticalStrip (subShape T i.1)) ∧
      ∀ i : Fin m,
        (subShape T' (i.1 + 1)).card + (subShape T i.1).card =
          (subShape T (i.1 + 1)).card + (subShape T' i.1).card + if col i then 1 else 0 :=
  Iff.rfl

/-- **Definition 4.15 (`def:qtRSK insertion`)**: Probability of obtaining the bounded SSYT `T'`
when inserting the strictly increasing column `{i | col i = true}` into `T` via the dual
`(q, t)`-RSK insertion algorithm. -/
noncomputable def qtRSKInsertProb {K : Type*} [Field K] (q t : K) {m : ℕ} (col : Fin m → Bool)
    {lam lam' : YoungDiagram} (T : TauCeti.BoundedSSYT m lam)
    (T' : TauCeti.BoundedSSYT m lam') : K := by
  classical
  exact if IsValidInsertStep col T T' then
    ∏ i : Fin m,
      fwdProb q t (subShape T (i.1 + 1)) (subShape T' i.1) (subShape T i.1) (subShape T' (i.1 + 1))
  else 0

theorem qtRSKInsertProb_def {K : Type*} [Field K] (q t : K) {m : ℕ} (col : Fin m → Bool)
    {lam lam' : YoungDiagram} (T : TauCeti.BoundedSSYT m lam)
    (T' : TauCeti.BoundedSSYT m lam') [Decidable (IsValidInsertStep col T T')] :
    qtRSKInsertProb q t col T T' =
      if IsValidInsertStep col T T' then
        ∏ i : Fin m,
          fwdProb q t (subShape T (i.1 + 1)) (subShape T' i.1) (subShape T i.1)
            (subShape T' (i.1 + 1))
      else 0 := by
  classical
  unfold qtRSKInsertProb
  split_ifs <;> rfl

/-- Finite space of candidate output tableaux `T'` for single-column insertion into a tableau of
shape `lam` (with `lam' ⊆ rectDiagram m (lam.rowLen 0 + 1)`). -/
abbrev InsertOutput (m : ℕ) (lam : YoungDiagram) : Type :=
  Σ lam' : {d : YoungDiagram // d ∈ subDiagrams (rectDiagram m (lam.rowLen 0 + 1))},
    TauCeti.BoundedSSYT m lam'.1

/-- Sum-to-one law for single-column dual `(q, t)`-RSK insertion (`sum_fwdGrid_eq_one` at
`n = 1`). -/
theorem sum_qtRSKInsertProb_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m : ℕ} (col : Fin m → Bool) {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) :
    ∑ out : InsertOutput m lam, qtRSKInsertProb q t col T out.2 = 1 := by
  classical
  let left : Fin (m + 1) → YoungDiagram := fun i ↦ subShape T i.1
  let top : Fin 2 → YoungDiagram := fun _ ↦ ⊥
  let A : BoolMatrix m 1 := fun i _ ↦ col i
  have hlh : ∀ i : Fin m, (left i.succ).InterlacedBy (left i.castSucc) := fun i ↦
    interlacedBy_subShape_succ T i.1
  have htv : ∀ j : Fin 1, (top j.succ).IsVerticalStrip (top j.castSucc) := fun _ ↦
    YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩
  let e : {out : InsertOutput m lam // IsValidInsertStep col T out.2} ≃ FwdGrid left top A :=
    { toFun := fun ⟨out, hval⟩ ↦
        ⟨fun i j ↦ Fin.cases (subShape T i.1) (fun _ ↦ subShape out.2 i.1) j,
          fun j ↦ Fin.cases (subShape_zero T) (fun _ ↦ subShape_zero out.2) j,
          fun _ ↦ rfl,
          fun i j ↦ Fin.cases (interlacedBy_subShape_succ T i.1)
            (fun _ ↦ interlacedBy_subShape_succ out.2 i.1) j,
          fun i j ↦ by have hj := Fin.eq_zero j; subst hj; exact hval.1 i,
          fun i j ↦ by have hj := Fin.eq_zero j; subst hj; exact hval.2 i⟩
      invFun := fun g ↦
        let c : Fin (m + 1) → YoungDiagram := fun i ↦ g.grid i 1
        let T' : TauCeti.BoundedSSYT m (c (Fin.last m)) :=
          chainToBoundedSSYT m c (g.grid_top 1) (fun i ↦ g.interlaced_row i 1)
        have hT'sub : ∀ i : Fin (m + 1), subShape T' i.1 = c i :=
          subShape_chainToBoundedSSYT m c (g.grid_top 1) (fun i ↦ g.interlaced_row i 1)
        have hrect : c (Fin.last m) ∈ subDiagrams (rectDiagram m (lam.rowLen 0 + 1)) := by
          rw [mem_subDiagrams, le_rectDiagram_iff]
          refine ⟨colLen_zero_le_of_boundedSSYT T', ?_⟩
          have hv := g.vertical_col (Fin.last m) 0
          have h0 : g.grid (Fin.last m) (0 : Fin 1).castSucc = lam := by
            rw [Fin.castSucc_zero, g.grid_left]; exact subShape_self T
          rw [h0] at hv
          exact hv.rowLen_le_succ 0
        ⟨⟨⟨c (Fin.last m), hrect⟩, T'⟩, by
          refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
          · rw [hT'sub i]; have hv := g.vertical_col i 0
            rwa [Fin.castSucc_zero, g.grid_left] at hv
          · have h1 := hT'sub i.succ; have h0 := hT'sub i.castSucc
            rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h0; rw [h1, h0]
            have hsq := g.sq i 0; rwa [Fin.castSucc_zero, g.grid_left, g.grid_left] at hsq⟩
      left_inv := fun ⟨⟨⟨lam', hlam'⟩, T'⟩, _⟩ ↦ by
        refine Subtype.ext (Sigma.ext (Subtype.ext (subShape_self T')) ?_)
        change chainToBoundedSSYT m (fun i ↦ subShape T' i.1) (subShape_zero T')
          (fun i ↦ interlacedBy_subShape_succ T' i.1) ≍ T'
        rw [chainToBoundedSSYT_subShape T']
        exact cast_heq _ T'
      right_inv := fun g ↦ FwdGrid.ext (funext fun i ↦ funext fun j ↦ by
        fin_cases j
        · exact (g.grid_left i).symm
        · exact subShape_chainToBoundedSSYT m (fun i ↦ g.grid i 1) (g.grid_top 1)
            (fun i ↦ g.interlaced_row i 1) i) }
  calc ∑ out : InsertOutput m lam, qtRSKInsertProb q t col T out.2
      = ∑ out : {out : InsertOutput m lam // IsValidInsertStep col T out.2},
          ∏ i : Fin m, fwdProb q t (subShape T (i.1 + 1)) (subShape out.1.2 i.1)
            (subShape T i.1) (subShape out.1.2 (i.1 + 1)) := by
        simp_rw [qtRSKInsertProb_def]; rw [← Finset.sum_filter]
        exact Finset.sum_subtype (Finset.univ.filter _) (fun _ ↦ by simp) _
    _ = ∑ g : FwdGrid left top A,
          ∏ i : Fin m, ∏ j : Fin 1,
            fwdProb q t (g.grid i.succ j.castSucc) (g.grid i.castSucc j.succ)
              (g.grid i.castSucc j.castSucc) (g.grid i.succ j.succ) :=
        Fintype.sum_equiv e _ _ fun _ ↦
          Finset.prod_congr rfl fun _ _ ↦ by rw [Fin.prod_univ_one]; rfl
    _ = 1 := sum_fwdGrid_eq_one hqt m 1 left top (subShape_zero T) hlh htv A

private theorem isValidInsertStep_growthInsert (F : LocalDualGrowthRule) {m : ℕ}
    (col : Fin m → Bool) {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) :
    IsValidInsertStep col T (growthInsert F T col) := by
  let res := insertionStepShape F T col m le_rfl
  refine ⟨fun i ↦ by rw [subShape_growthInsert]; exact res.2.2.2.1 i, fun i ↦ ?_⟩
  have h1 := subShape_growthInsert F T col i.succ
  have h0 := subShape_growthInsert F T col i.castSucc
  rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h0; rw [h1, h0]
  obtain ⟨hD, hstep⟩ := res.2.2.2.2 i
  set lamS := subShape T (i.1 + 1); set rhoS := res.1 i.castSucc
  set muS := subShape T i.1; set nuS := res.1 i.succ
  set sqk := ((lamS ⊓ rhoS).cells \ muS.cells).card + if col i then 1 else 0
  have hnu := mem_USet.mp (hstep ▸ (F.rule lamS rhoS sqk ⟨muS, hD⟩).2)
  have hsup : lamS ⊔ rhoS ≤ nuS := sup_le hnu.1.le hnu.2.1.le
  have hinf : muS ≤ lamS ⊓ rhoS :=
    le_inf (interlacedBy_subShape_succ T i.1).le (res.2.2.2.1 i.castSucc).le
  have hsi : (lamS ⊔ rhoS).cells.card + (lamS ⊓ rhoS).cells.card =
      lamS.cells.card + rhoS.cells.card :=
    Finset.card_union_add_card_inter lamS.cells rhoS.cells
  have hs1 := Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsup)
  have hs2 := Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)
  have hl1 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hsup)
  have hl2 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinf)
  have hcard_eq : (nuS.cells \ (lamS ⊔ rhoS).cells).card = sqk := hnu.2.2
  simp only [YoungDiagram.card]; dsimp only [sqk] at hcard_eq; omega

private theorem insertStep_mem_DSetUnion_USet {m : ℕ} (col : Fin m → Bool)
    {lam lam' : YoungDiagram} {T : TauCeti.BoundedSSYT m lam}
    {T' : TauCeti.BoundedSSYT m lam'} (hval : IsValidInsertStep col T T') (i : Fin m) :
    let lamS := subShape T (i.1 + 1); let rhoS := subShape T' i.1
    let muS := subShape T i.1; let nuS := subShape T' (i.1 + 1)
    let k := (nuS.cells \ (lamS ⊔ rhoS).cells).card
    muS ∈ DSetUnion lamS rhoS k ∧ nuS ∈ USet lamS rhoS k ∧
      k = ((lamS ⊓ rhoS).cells \ muS.cells).card + if col i then 1 else 0 :=
  local_quad_mem_DSetUnion_USet (col i) (interlacedBy_subShape_succ T i.1)
    (hval.1 i.castSucc) (hval.1 i.succ) (interlacedBy_subShape_succ T' i.1) (hval.2 i)

private theorem insertStep_rule_iff_eq_growthInsert (F : LocalDualGrowthRule) {m : ℕ}
    (col : Fin m → Bool) {lam lam' : YoungDiagram} {T : TauCeti.BoundedSSYT m lam}
    {T' : TauCeti.BoundedSSYT m lam'} (hval : IsValidInsertStep col T T') :
    (∀ i : Fin m,
      subShape T' (i.1 + 1) =
        (F.rule (subShape T (i.1 + 1)) (subShape T' i.1)
          ((subShape T' (i.1 + 1)).cells \ (subShape T (i.1 + 1) ⊔ subShape T' i.1).cells).card
          ⟨subShape T i.1, (insertStep_mem_DSetUnion_USet col hval i).1⟩).1) ↔
      (⟨lam', T'⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) =
        ⟨growthInsertShape F T col, growthInsert F T col⟩ := by
  constructor
  · intro hrule
    have hsub : ∀ r : ℕ, (hr : r < m + 1) →
        subShape T' r = (insertionStepShape F T col m le_rfl).1 ⟨r, hr⟩ := by
      intro r hr
      induction r with
      | zero =>
        have h0 : (⟨0, hr⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
        rw [h0, subShape_zero, (insertionStepShape F T col m le_rfl).2.1]
      | succ r' ih =>
        let ir : Fin m := ⟨r', Nat.lt_of_succ_lt_succ hr⟩
        have hirs : ir.succ = ⟨r' + 1, hr⟩ := Fin.ext rfl
        have hirc : ir.castSucc = ⟨r', Nat.lt_of_succ_lt hr⟩ := Fin.ext rfl
        rw [← hirs]
        obtain ⟨hD, hstep⟩ := (insertionStepShape F T col m le_rfl).2.2.2.2 ir
        have hrho : subShape T' ir.1 = (insertionStepShape F T col m le_rfl).1 ir.castSucc := by
          rw [hirc]; exact ih (Nat.lt_of_succ_lt hr)
        have hk : ((subShape T' (ir.1 + 1)).cells \
            (subShape T (ir.1 + 1) ⊔ subShape T' ir.1).cells).card =
            ((subShape T (ir.1 + 1) ⊓
              (insertionStepShape F T col m le_rfl).1 ir.castSucc).cells \
              (subShape T ir.1).cells).card + if col ir then 1 else 0 := by
          rw [(insertStep_mem_DSetUnion_USet col hval ir).2.2, hrho]
        rw [hrule ir, hstep]
        exact rule_congr_val F rfl hrho hk rfl
    have hsh : lam' = growthInsertShape F T col := by
      rw [← subShape_self T', ← subShape_self (growthInsert F T col)]
      have hl : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hsub m (Nat.lt_succ_self m), hl, ← subShape_growthInsert F T col (Fin.last m)]
      rfl
    refine Sigma.ext hsh ?_
    have hfun : (fun i : Fin (m + 1) ↦ subShape T' i.1) =
        (fun i : Fin (m + 1) ↦ subShape (growthInsert F T col) i.1) := funext fun i ↦ by
      rw [subShape_growthInsert]; exact hsub i.1 i.isLt
    have hcongr : ∀ (c₁ c₂ : Fin (m + 1) → YoungDiagram) (hc : c₁ = c₂)
        (h10 : c₁ 0 = ⊥) (h20 : c₂ 0 = ⊥)
        (hs1 : ∀ i : Fin m, (c₁ i.succ).InterlacedBy (c₁ i.castSucc))
        (hs2 : ∀ i : Fin m, (c₂ i.succ).InterlacedBy (c₂ i.castSucc)),
        chainToBoundedSSYT m c₁ h10 hs1 ≍ chainToBoundedSSYT m c₂ h20 hs2 := by
      rintro d _ rfl _ _ _ _; exact HEq.rfl
    have hheq := hcongr _ _ hfun (subShape_zero T') (subShape_zero _)
      (fun i ↦ interlacedBy_subShape_succ T' i.1) (fun i ↦ interlacedBy_subShape_succ _ i.1)
    rw [chainToBoundedSSYT_subShape T', chainToBoundedSSYT_subShape (growthInsert F T col)] at hheq
    exact (cast_heq _ T').symm.trans (hheq.trans (cast_heq _ _))
  · intro heq i
    have hsh : lam' = growthInsertShape F T col := congrArg Sigma.fst heq
    subst hsh
    have hT' : T' = growthInsert F T col := eq_of_heq (Sigma.mk.inj heq).2
    subst hT'
    obtain ⟨hD, hstep⟩ := (insertionStepShape F T col m le_rfl).2.2.2.2 i
    have h1 := subShape_growthInsert F T col i.succ
    have h0 := subShape_growthInsert F T col i.castSucc
    rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h0
    have hk := (insertStep_mem_DSetUnion_USet col hval i).2.2
    have hk' : ((subShape (growthInsert F T col) (i.1 + 1)).cells \
        (subShape T (i.1 + 1) ⊔ subShape (growthInsert F T col) i.1).cells).card =
        ((subShape T (i.1 + 1) ⊓ (insertionStepShape F T col m le_rfl).1 i.castSucc).cells \
          (subShape T i.1).cells).card + if col i then 1 else 0 := by rw [hk, h0]
    calc subShape (growthInsert F T col) (i.1 + 1)
        = (insertionStepShape F T col m le_rfl).1 i.succ := h1
      _ = (F.rule _ _ _ ⟨subShape T i.1, hD⟩).1 := hstep
      _ = (F.rule _ _ _ ⟨subShape T i.1, (insertStep_mem_DSetUnion_USet col hval i).1⟩).1 :=
          rule_congr_val F rfl h0.symm hk'.symm rfl

private theorem tendsto_qtRSKInsertProb_of_local (F : LocalDualGrowthRule)
    (l : Filter (ℝ × ℝ))
    (hloc : ∀ (lam rho mu nu : YoungDiagram) (k : ℕ)
      (hmu : mu ∈ DSetUnion lam rho k), nu ∈ USet lam rho k →
      Tendsto (fun p : ℝ × ℝ ↦ fwdProb p.1 p.2 lam rho mu nu) l
        (𝓝 (if nu = (F.rule lam rho k ⟨mu, hmu⟩).1 then (1 : ℝ) else 0)))
    {m : ℕ} (col : Fin m → Bool) {lam lam' : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (T' : TauCeti.BoundedSSYT m lam')
    [Decidable ((⟨lam', T'⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) =
      ⟨growthInsertShape F T col, growthInsert F T col⟩)] :
    Tendsto (fun p : ℝ × ℝ ↦ qtRSKInsertProb p.1 p.2 col T T') l
      (𝓝 (if (⟨lam', T'⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) =
          ⟨growthInsertShape F T col, growthInsert F T col⟩
        then (1 : ℝ) else 0)) := by
  classical
  by_cases hval : IsValidInsertStep col T T'
  · let step : Fin m → YoungDiagram := fun i ↦
      (F.rule (subShape T (i.1 + 1)) (subShape T' i.1)
        ((subShape T' (i.1 + 1)).cells \ (subShape T (i.1 + 1) ⊔ subShape T' i.1).cells).card
        ⟨subShape T i.1, (insertStep_mem_DSetUnion_USet col hval i).1⟩).1
    have hprod : Tendsto (fun p : ℝ × ℝ ↦ qtRSKInsertProb p.1 p.2 col T T') l
        (𝓝 (∏ i : Fin m, if subShape T' (i.1 + 1) = step i then (1 : ℝ) else 0)) := by
      simp_rw [qtRSKInsertProb_def, ite_eq_left_iff.mpr (fun h ↦ absurd hval h)]
      exact tendsto_finset_prod_real _ fun i _ ↦
        hloc _ _ _ _ _ (insertStep_mem_DSetUnion_USet col hval i).1
          (insertStep_mem_DSetUnion_USet col hval i).2.1
    have hval_eq :
        (∏ i : Fin m, if subShape T' (i.1 + 1) = step i then (1 : ℝ) else 0) =
        if (⟨lam', T'⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) =
            ⟨growthInsertShape F T col, growthInsert F T col⟩
        then (1 : ℝ) else 0 := by
      by_cases heq : (⟨lam', T'⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) =
          ⟨growthInsertShape F T col, growthInsert F T col⟩
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
        refine Finset.prod_eq_one fun i _ ↦
          ite_eq_left_iff.mpr fun h ↦
            absurd ((insertStep_rule_iff_eq_growthInsert F col hval).mpr heq i) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
        have hnot : ¬ ∀ i : Fin m, subShape T' (i.1 + 1) = step i := fun hall ↦
          heq ((insertStep_rule_iff_eq_growthInsert F col hval).mp hall)
        push Not at hnot; obtain ⟨i, hi⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (ite_eq_right_iff.mpr fun h ↦ absurd h hi)
    rwa [hval_eq] at hprod
  · have hne : (⟨lam', T'⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) ≠
        ⟨growthInsertShape F T col, growthInsert F T col⟩ := by
      intro heq
      have hsh : lam' = growthInsertShape F T col := congrArg Sigma.fst heq
      subst hsh
      have hT' : T' = growthInsert F T col := eq_of_heq (Sigma.mk.inj heq).2
      subst hT'; exact hval (isValidInsertStep_growthInsert F col T)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    simp_rw [qtRSKInsertProb_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hval)]
    exact tendsto_const_nhds

/-- As `(q, t) → (0, 0)` within `(0, 1)²`, `qtRSKInsertProb` converges to the point mass at the
deterministic row-insertion output `growthInsert rowLocalRule T col`. -/
theorem tendsto_qtRSKInsertProb_zero {m : ℕ} (col : Fin m → Bool) {lam lam' : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (T' : TauCeti.BoundedSSYT m lam')
    [Decidable ((⟨lam', T'⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) =
      ⟨growthInsertShape rowLocalRule T col, growthInsert rowLocalRule T col⟩)] :
    Tendsto (fun p : ℝ × ℝ ↦ qtRSKInsertProb p.1 p.2 col T T')
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if (⟨lam', T'⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) =
          ⟨growthInsertShape rowLocalRule T col, growthInsert rowLocalRule T col⟩
        then (1 : ℝ) else 0)) :=
  tendsto_qtRSKInsertProb_of_local rowLocalRule (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
    (fun lam rho _ _ _ hmu hnu ↦ by
      rw [rowLocalRule_rule]; exact tendsto_fwdProb_zero lam rho hmu hnu) col T T'

/-- As `(q, t) → (∞, ∞)`, `qtRSKInsertProb` converges to the point mass at the deterministic
column-insertion output `growthInsert colLocalRule T col`. -/
theorem tendsto_qtRSKInsertProb_atTop {m : ℕ} (col : Fin m → Bool) {lam lam' : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (T' : TauCeti.BoundedSSYT m lam')
    [Decidable ((⟨lam', T'⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) =
      ⟨growthInsertShape colLocalRule T col, growthInsert colLocalRule T col⟩)] :
    Tendsto (fun p : ℝ × ℝ ↦ qtRSKInsertProb p.1 p.2 col T T') (atTop ×ˢ atTop)
      (𝓝 (if (⟨lam', T'⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) =
          ⟨growthInsertShape colLocalRule T col, growthInsert colLocalRule T col⟩
        then (1 : ℝ) else 0)) :=
  tendsto_qtRSKInsertProb_of_local colLocalRule (atTop ×ˢ atTop)
    (fun lam rho _ _ _ hmu hnu ↦ by
      rw [colLocalRule_rule]; exact tendsto_fwdProb_atTop lam rho hmu hnu) col T T'

end QTInsertion

end Papers.arxiv_2403_16243
