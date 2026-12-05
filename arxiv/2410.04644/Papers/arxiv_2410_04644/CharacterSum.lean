module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlee J. Westrem, "A New Symmetric
   Function Identity With an Application to symmetric group character values",
   arXiv:2410.04644 (v1), https://arxiv.org/abs/2410.04644v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_04644/README.md.
-/

public import Papers.arxiv_2410_04644.PartitionMultiset
public import Papers.arxiv_2410_04644.SymmetricIdentity
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import PaperLib.Combinatorics.SymmetricFunction.Bases
import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic

/-!
# Symmetric Group Character Sums over $\mathrm{Ev}(\lambda)$

This module formalizes the general Section 3 character-sum theory from Karlee J. Westrem,
*A New Symmetric Function Identity With an Application to symmetric group character values*
(`arXiv:2410.04644v1`), under standard Lean axioms.

Given $\lambda \vdash n$, we define the length-signed and unsigned row sums over
$\mathrm{Ev}(\lambda)$ together with the full sums over $\mathcal{R}_{2N+1}(2n)$,
$\mathcal{R}_{2N}^c(2n)$, $\mathcal{R}_\infty(2n)$, and $\mathcal{R}_\infty^c(2n)$, express them
via the stable Hall inner product and Schur-polynomial expansions, deduce the first-row vanishing
corollary for $\mu_1 > n$ and the simplified form of Amdeberhan's conjecture, establish the
unbounded conjugation pairing, and unconditionally prove Amdeberhan's conjecture for $N = 0$ and
whenever $n \le 2N + 1$.

## Main declarations

- **Row and restricted character sums**:
  - `Papers.arxiv_2410_04644.evAltCharRowSum`, `Papers.arxiv_2410_04644.evCharRowSum`,
    `Papers.arxiv_2410_04644.evenRowAltCharSum`, `Papers.arxiv_2410_04644.evenColCharSum`,
    `Papers.arxiv_2410_04644.evenRowAltCharSumUnbounded`, and
    `Papers.arxiv_2410_04644.evenColCharSumUnbounded`, with order-swap theorems
    `evenRowAltCharSum_eq_sum_ev` and `evenColCharSum_eq_sum_ev`.
- **Hall inner product formulas and Schur-polynomial bridges**:
  - `Papers.arxiv_2410_04644.spechtCharValue_eq_stableHallInner`,
    `Papers.arxiv_2410_04644.evAltCharRowSum_eq_stableHallInner`,
    `Papers.arxiv_2410_04644.evAltCharRowSum_eq_stableHallInner_prod_doublePart`,
    `Papers.arxiv_2410_04644.evenRowAltCharSum_eq_stableHallInner`, and
    `Papers.arxiv_2410_04644.evenRowAltCharSum_eq_stableHallInner_prod_doublePart`.
  - `Papers.arxiv_2410_04644.sum_ev_alternating_psumPart_eq_sum_evAltCharRowSum_smul_schurPoly`,
    `Papers.arxiv_2410_04644.sum_ev_unsigned_psumPart_eq_list_prod`, and
    `Papers.arxiv_2410_04644.sum_ev_unsigned_psumPart_eq_sum_evCharRowSum_smul_schurPoly`.
- **First-row vanishing and simplified conjecture**:
  - `Papers.arxiv_2410_04644.evAltCharRowSum_eq_zero_of_lt`,
    `Papers.arxiv_2410_04644.sum_filter_rowLen_gt_evAltCharRowSum_eq_zero`,
    `Papers.arxiv_2410_04644.evenRowPartitions_filter_rowLen_gt_sum_eq_zero`,
    `Papers.arxiv_2410_04644.evenRowAltCharSum_eq_sum_filter_rowLen_le`,
    `Papers.arxiv_2410_04644.evenRowAltCharSumUnbounded_eq_sum_filter_rowLen_le`, and
    `Papers.arxiv_2410_04644.evenRowAltCharSum_eq_evenColCharSum_iff_filter_rowLen_le`.
- **Conjugation pairing, stabilization, and proved regimes**:
  - `Papers.arxiv_2410_04644.evAltCharRowSum_eq_evCharRowSum_conjugate`,
    `Papers.arxiv_2410_04644.evCharRowSum_eq_evAltCharRowSum_conjugate`,
    `Papers.arxiv_2410_04644.evenColCharSum_eq_sum_evenRowPartitionsUnbounded_filter_rowLen_le`,
    `Papers.arxiv_2410_04644.evenRowAltCharSumUnbounded_eq_evenColCharSumUnbounded`,
    `Papers.arxiv_2410_04644.evenRowAltCharSum_eq_evenRowAltCharSumUnbounded_of_le`, and
    `Papers.arxiv_2410_04644.evenColCharSum_eq_evenColCharSumUnbounded_of_le`.
  - `Papers.arxiv_2410_04644.evenRowAltCharSum_zero_eq_evenColCharSum_zero` and
    `Papers.arxiv_2410_04644.evenRowAltCharSum_eq_evenColCharSum_of_le`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.04644v1`)

- Section 2, line 107 ($\chi^\mu_\lambda = \langle p_\lambda, s_\mu \rangle$):
  `spechtCharValue_eq_stableHallInner`.
- Section 3, lines 214–219 (Amdeberhan's conjecture, unbounded pairing, and conjugate identity
  $\chi^\mu_{\tilde{\lambda}} = (-1)^{|\tilde{\lambda}| + \ell(\tilde{\lambda})}
  \chi^{\mu'}_{\tilde{\lambda}}$): `evenRowAltCharSum`, `evenColCharSum`,
  `evenRowAltCharSumUnbounded`, `evenColCharSumUnbounded`,
  `evAltCharRowSum_eq_evCharRowSum_conjugate`, `evCharRowSum_eq_evAltCharRowSum_conjugate`,
  `evenRowAltCharSumUnbounded_eq_evenColCharSumUnbounded`.
- Section 3, lines 336–337 (Hall inner product rewrites of the alternating sum):
  `evAltCharRowSum_eq_stableHallInner`, `evAltCharRowSum_eq_stableHallInner_prod_doublePart`,
  `evenRowAltCharSum_eq_stableHallInner`, `evenRowAltCharSum_eq_stableHallInner_prod_doublePart`.
- Section 3, Corollary 3.4 (`\label{corollary: 1}`, lines 342–360) and simplified conjecture
  (line 363): `evAltCharRowSum_eq_zero_of_lt`, `sum_filter_rowLen_gt_evAltCharRowSum_eq_zero`,
  `evenRowPartitions_filter_rowLen_gt_sum_eq_zero`, `evenRowAltCharSum_eq_sum_filter_rowLen_le`,
  `evenRowAltCharSumUnbounded_eq_sum_filter_rowLen_le`,
  `evenRowAltCharSum_eq_evenColCharSum_iff_filter_rowLen_le`.
- Section 3, lines 214–219, 304–308, 342–360 (small-$N$ and stabilization regimes):
  `evenRowAltCharSum_eq_evenRowAltCharSumUnbounded_of_le`,
  `evenColCharSum_eq_evenColCharSumUnbounded_of_le`,
  `evenRowAltCharSum_zero_eq_evenColCharSum_zero`, `evenRowAltCharSum_eq_evenColCharSum_of_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04644

open Finset MvPolynomial DirectSum
open scoped BigOperators

/-! ### 1. Row-sum and full-sum definitions -/

/-- The length-signed character row sum
$\sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} (-1)^{\ell(\tilde{\lambda})}
\chi^\mu_{\tilde{\lambda}}$ for $\lambda \vdash n$ and $\mu \vdash 2n$. -/
noncomputable def evAltCharRowSum {n : ℕ} (lam : n.Partition) (μ : (2 * n).Partition) : ℤ :=
  ((ev lam).map fun tildeLam ↦
    (-1 : ℤ) ^ tildeLam.parts.card * TauCeti.spechtCharValue μ tildeLam).sum

/-- Unfolding lemma for `evAltCharRowSum`. -/
theorem evAltCharRowSum_def {n : ℕ} (lam : n.Partition) (μ : (2 * n).Partition) :
    evAltCharRowSum lam μ =
      ((ev lam).map fun tildeLam ↦
        (-1 : ℤ) ^ tildeLam.parts.card * TauCeti.spechtCharValue μ tildeLam).sum := by
  rfl

/-- The unsigned character row sum
$\sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} \chi^\mu_{\tilde{\lambda}}$ for
$\lambda \vdash n$ and $\mu \vdash 2n$. -/
noncomputable def evCharRowSum {n : ℕ} (lam : n.Partition) (μ : (2 * n).Partition) : ℤ :=
  ((ev lam).map fun tildeLam ↦ TauCeti.spechtCharValue μ tildeLam).sum

/-- Unfolding lemma for `evCharRowSum`. -/
theorem evCharRowSum_def {n : ℕ} (lam : n.Partition) (μ : (2 * n).Partition) :
    evCharRowSum lam μ = ((ev lam).map fun tildeLam ↦ TauCeti.spechtCharValue μ tildeLam).sum := by
  rfl

/-- Left-hand side of Amdeberhan's conjecture: the sum of `evAltCharRowSum lam μ` over
$\mu \in \mathcal{R}_{2N+1}(2n)$. -/
noncomputable def evenRowAltCharSum {n : ℕ} (lam : n.Partition) (N : ℕ) : ℤ :=
  ∑ μ ∈ evenRowPartitions (2 * n) (2 * N + 1), evAltCharRowSum lam μ

/-- Unfolding lemma for `evenRowAltCharSum`. -/
theorem evenRowAltCharSum_def {n : ℕ} (lam : n.Partition) (N : ℕ) :
    evenRowAltCharSum lam N =
      ∑ μ ∈ evenRowPartitions (2 * n) (2 * N + 1), evAltCharRowSum lam μ := by
  rfl

/-- Right-hand side of Amdeberhan's conjecture: the sum of `evCharRowSum lam μ` over
$\mu \in \mathcal{R}_{2N}^c(2n)$. -/
noncomputable def evenColCharSum {n : ℕ} (lam : n.Partition) (N : ℕ) : ℤ :=
  ∑ μ ∈ evenColPartitions (2 * n) (2 * N), evCharRowSum lam μ

/-- Unfolding lemma for `evenColCharSum`. -/
theorem evenColCharSum_def {n : ℕ} (lam : n.Partition) (N : ℕ) :
    evenColCharSum lam N = ∑ μ ∈ evenColPartitions (2 * n) (2 * N), evCharRowSum lam μ := by
  rfl

/-- Unbounded alternating character sum over $\mathcal{R}_\infty(2n)$. -/
noncomputable def evenRowAltCharSumUnbounded {n : ℕ} (lam : n.Partition) : ℤ :=
  ∑ μ ∈ evenRowPartitionsUnbounded (2 * n), evAltCharRowSum lam μ

/-- Unfolding lemma for `evenRowAltCharSumUnbounded`. -/
theorem evenRowAltCharSumUnbounded_def {n : ℕ} (lam : n.Partition) :
    evenRowAltCharSumUnbounded lam =
      ∑ μ ∈ evenRowPartitionsUnbounded (2 * n), evAltCharRowSum lam μ := by
  rfl

/-- Unbounded unsigned character sum over $\mathcal{R}_\infty^c(2n)$. -/
noncomputable def evenColCharSumUnbounded {n : ℕ} (lam : n.Partition) : ℤ :=
  ∑ μ ∈ evenColPartitionsUnbounded (2 * n), evCharRowSum lam μ

/-- Unfolding lemma for `evenColCharSumUnbounded`. -/
theorem evenColCharSumUnbounded_def {n : ℕ} (lam : n.Partition) :
    evenColCharSumUnbounded lam = ∑ μ ∈ evenColPartitionsUnbounded (2 * n), evCharRowSum lam μ := by
  rfl

private theorem sum_finset_ev_swap {n : ℕ} (lam : n.Partition) (S : Finset (2 * n).Partition)
    (f : (2 * n).Partition → (2 * n).Partition → ℤ) :
    (∑ μ ∈ S, ((ev lam).map fun tildeLam ↦ f μ tildeLam).sum) =
      ((ev lam).map fun tildeLam ↦ ∑ μ ∈ S, f μ tildeLam).sum := by
  simp_rw [sum_map_ev]
  exact Finset.sum_comm

/-- Summing `evAltCharRowSum lam μ` over $\mu \in \mathcal{R}_{2N+1}(2n)$ agrees with summing
over $\tilde{\lambda} \in \mathrm{Ev}(\lambda)$ first and $\mu \in \mathcal{R}_{2N+1}(2n)$
second. -/
theorem evenRowAltCharSum_eq_sum_ev {n : ℕ} (lam : n.Partition) (N : ℕ) :
    evenRowAltCharSum lam N =
      ((ev lam).map fun tildeLam ↦
        ∑ μ ∈ evenRowPartitions (2 * n) (2 * N + 1),
          (-1 : ℤ) ^ tildeLam.parts.card * TauCeti.spechtCharValue μ tildeLam).sum := by
  rw [evenRowAltCharSum_def]
  exact sum_finset_ev_swap lam (evenRowPartitions (2 * n) (2 * N + 1))
    fun μ tildeLam ↦ (-1 : ℤ) ^ tildeLam.parts.card * TauCeti.spechtCharValue μ tildeLam

/-- Summing `evCharRowSum lam μ` over $\mu \in \mathcal{R}_{2N}^c(2n)$ agrees with summing over
$\tilde{\lambda} \in \mathrm{Ev}(\lambda)$ first and $\mu \in \mathcal{R}_{2N}^c(2n)$ second. -/
theorem evenColCharSum_eq_sum_ev {n : ℕ} (lam : n.Partition) (N : ℕ) :
    evenColCharSum lam N =
      ((ev lam).map fun tildeLam ↦
        ∑ μ ∈ evenColPartitions (2 * n) (2 * N), TauCeti.spechtCharValue μ tildeLam).sum := by
  rw [evenColCharSum_def]
  exact sum_finset_ev_swap lam (evenColPartitions (2 * n) (2 * N))
    fun μ tildeLam ↦ TauCeti.spechtCharValue μ tildeLam

/-! ### 2. Hall inner product formulas and Schur-polynomial bridges -/

/-- Character evaluation via the stable Hall inner product:
$\chi^\mu_\rho = \langle p_\rho, s_\mu \rangle_m$ over any commutative ring $R$. -/
theorem spechtCharValue_eq_stableHallInner (R : Type*) [CommRing R] {m : ℕ}
    (μ ρ : m.Partition) :
    (TauCeti.spechtCharValue μ ρ : R) =
      TauCeti.stableHallInner R m (TauCeti.stablePsumPartBases R ρ) (TauCeti.stableSchur R μ) :=
  (TauCeti.stableHallInner_stablePsumPart_stableSchur ρ μ).symm

/-- Rewriting the signed row sum `evAltCharRowSum lam μ` as the stable Hall inner product with
$\sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} (-1)^{\ell(\tilde{\lambda})}
p_{\tilde{\lambda}}$. -/
theorem evAltCharRowSum_eq_stableHallInner {n : ℕ} (lam : n.Partition) (μ : (2 * n).Partition) :
    evAltCharRowSum lam μ =
      TauCeti.stableHallInner ℤ (2 * n)
        ((ev lam).map fun tildeLam ↦
          (-1 : ℤ) ^ tildeLam.parts.card • TauCeti.stablePsumPartBases ℤ tildeLam).sum
        (TauCeti.stableSchur ℤ μ) := by
  rw [evAltCharRowSum_def, sum_map_ev, sum_map_ev]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
    TauCeti.stableHallInner_stablePsumPart_stableSchur, Int.cast_id]

/-- Rewriting the signed row sum `evAltCharRowSum lam μ` via the monomial product identity as
$2^{\ell(\lambda)} \langle \prod_{i=1}^{\ell(\lambda)} m_{(\lambda_i, \lambda_i)},
s_\mu \rangle_{2n}$. -/
theorem evAltCharRowSum_eq_stableHallInner_prod_doublePart {n : ℕ} (lam : n.Partition)
    (μ : (2 * n).Partition) :
    evAltCharRowSum lam μ =
      (2 : ℤ) ^ lam.parts.card *
        TauCeti.stableHallInner ℤ (2 * n)
          (((∏ i : Fin lam.parts.card,
              (DirectSum.of _ (2 * partAt lam i)
                (TauCeti.stableMsymm ℤ (doublePart (partAt lam i) (partAt_pos lam i))) :
                  TauCeti.SymmetricFunction ℤ)) (2 * n)))
          (TauCeti.stableSchur ℤ μ) := by
  rw [evAltCharRowSum_eq_stableHallInner, sum_ev_alternating_stablePsumPart ℤ lam, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- Hall inner product formula for `evenRowAltCharSum lam N` against
$\sum_{\mu \in \mathcal{R}_{2N+1}(2n)} s_\mu$. -/
theorem evenRowAltCharSum_eq_stableHallInner {n : ℕ} (lam : n.Partition) (N : ℕ) :
    evenRowAltCharSum lam N =
      TauCeti.stableHallInner ℤ (2 * n)
        ((ev lam).map fun tildeLam ↦
          (-1 : ℤ) ^ tildeLam.parts.card • TauCeti.stablePsumPartBases ℤ tildeLam).sum
        (∑ μ ∈ evenRowPartitions (2 * n) (2 * N + 1), TauCeti.stableSchur ℤ μ) := by
  rw [evenRowAltCharSum_def, map_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ evAltCharRowSum_eq_stableHallInner lam μ

/-- Monomial-product Hall inner product formula for `evenRowAltCharSum lam N`:
$\sum_{\mu \in \mathcal{R}_{2N+1}(2n)} \mathrm{evAltCharRowSum}(\lambda, \mu)
= 2^{\ell(\lambda)} \langle \prod_i m_{(\lambda_i, \lambda_i)},
\sum_{\mu \in \mathcal{R}_{2N+1}(2n)} s_\mu \rangle_{2n}$. -/
theorem evenRowAltCharSum_eq_stableHallInner_prod_doublePart {n : ℕ} (lam : n.Partition)
    (N : ℕ) :
    evenRowAltCharSum lam N =
      (2 : ℤ) ^ lam.parts.card *
        TauCeti.stableHallInner ℤ (2 * n)
          (((∏ i : Fin lam.parts.card,
              (DirectSum.of _ (2 * partAt lam i)
                (TauCeti.stableMsymm ℤ (doublePart (partAt lam i) (partAt_pos lam i))) :
                  TauCeti.SymmetricFunction ℤ)) (2 * n)))
          (∑ μ ∈ evenRowPartitions (2 * n) (2 * N + 1), TauCeti.stableSchur ℤ μ) := by
  rw [evenRowAltCharSum_eq_stableHallInner, sum_ev_alternating_stablePsumPart ℤ lam, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- Schur-polynomial expansion of the alternating power-sum sum over $\mathrm{Ev}(\lambda)$ in
`MvPolynomial σ R`:
$\sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} (-1)^{\ell(\tilde{\lambda})}
p_{\tilde{\lambda}} = \sum_{\mu \vdash 2n} \mathrm{evAltCharRowSum}(\lambda, \mu) s_\mu$. -/
theorem sum_ev_alternating_psumPart_eq_sum_evAltCharRowSum_smul_schurPoly {σ : Type*} [Fintype σ]
    (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    ((ev lam).map fun tildeLam ↦
        (-1 : MvPolynomial σ R) ^ tildeLam.parts.card * psumPart σ R tildeLam).sum =
      ∑ μ : (2 * n).Partition, (evAltCharRowSum lam μ : R) • TauCeti.schurPoly σ R μ := by
  rw [sum_map_ev]
  have hterm :
      (∑ c : Fin lam.parts.card → Bool,
          (-1 : MvPolynomial σ R) ^ (evChoice lam c).parts.card *
            psumPart σ R (evChoice lam c)) =
        ∑ c : Fin lam.parts.card → Bool, ∑ μ : (2 * n).Partition,
          ((-1 : ℤ) ^ (evChoice lam c).parts.card *
            TauCeti.spechtCharValue μ (evChoice lam c)) • TauCeti.schurPoly σ R μ := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly R (evChoice lam c)]
    have hzsmul :
        (-1 : MvPolynomial σ R) ^ (evChoice lam c).parts.card *
            (∑ μ : (2 * n).Partition,
              TauCeti.spechtCharValue μ (evChoice lam c) • TauCeti.schurPoly σ R μ) =
          ((-1 : ℤ) ^ (evChoice lam c).parts.card) •
            (∑ μ : (2 * n).Partition,
              TauCeti.spechtCharValue μ (evChoice lam c) • TauCeti.schurPoly σ R μ) := by
      rw [zsmul_eq_mul]
      simp
    rw [hzsmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← mul_smul]
  rw [hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_smul, evAltCharRowSum_def, sum_map_ev, Int.cast_smul_eq_zsmul]

private theorem sum_bool_prod_ite_semiring {A : Type*} [CommSemiring A] :
    ∀ (r : ℕ) (u v : Fin r → A),
      (∑ c : Fin r → Bool, ∏ k : Fin r, if c k then u k else v k) =
        ∏ k : Fin r, (u k + v k)
  | 0, u, v => by simp
  | r + 1, u, v => by
    let e : (Bool × (Fin r → Bool)) ≃ (Fin (r + 1) → Bool) :=
      { toFun := fun bc ↦ Fin.cons bc.1 bc.2
        invFun := fun c ↦ (c 0, fun j ↦ c j.succ)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun c ↦ by ext i; cases i using Fin.cases <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep : ∀ b : Bool,
        (∑ g : Fin r → Bool, ∏ k : Fin (r + 1), if e (b, g) k then u k else v k) =
          (if b then u 0 else v 0) *
            ∑ g : Fin r → Bool, ∏ j : Fin r, if g j then u j.succ else v j.succ := by
      intro b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [Fintype.sum_bool, hstep true, hstep false, ← add_mul,
      sum_bool_prod_ite_semiring r (fun j ↦ u j.succ) (fun j ↦ v j.succ), Fin.prod_univ_succ]
    simp

/-- Sorted-part factorized expansion of the unsigned power-sum sum over $\mathrm{Ev}(\lambda)$:
$\sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} p_{\tilde{\lambda}}
= \prod_{i=1}^{\ell(\lambda)} (p_{\lambda_i}^2 + p_{2\lambda_i})$. -/
theorem sum_ev_unsigned_psumPart_eq_prod_psum_sq_add {σ : Type*} [Fintype σ]
    (R : Type*) [CommSemiring R] {n : ℕ} (lam : n.Partition) :
    ((ev lam).map fun tildeLam ↦ psumPart σ R tildeLam).sum =
      ∏ i : Fin lam.parts.card, (psum σ R (partAt lam i) ^ 2 + psum σ R (2 * partAt lam i)) := by
  rw [sum_map_ev]
  simp_rw [psumPart_evChoice,
    sum_bool_prod_ite_semiring lam.parts.card (fun i ↦ psum σ R (partAt lam i) ^ 2)
      (fun i ↦ psum σ R (2 * partAt lam i))]

/-- List-parts factorized expansion of the unsigned power-sum sum over $\mathrm{Ev}(\lambda)$
whenever $\lambda$ has parts multiset `(L : Multiset ℕ)`. -/
theorem sum_ev_unsigned_psumPart_eq_list_prod {σ : Type*} [Fintype σ]
    (R : Type*) [CommSemiring R] {n : ℕ} (lam : n.Partition) (L : List ℕ)
    (hL : lam.parts = (L : Multiset ℕ)) :
    ((ev lam).map fun tildeLam ↦ psumPart σ R tildeLam).sum =
      (L.map fun k ↦ psum σ R k ^ 2 + psum σ R (2 * k)).prod := by
  let f : ℕ → MvPolynomial σ R := fun k ↦ psum σ R k ^ 2 + psum σ R (2 * k)
  rw [sum_ev_unsigned_psumPart_eq_prod_psum_sq_add, Finset.prod_eq_multiset_prod]
  change (Finset.univ.val.map (f ∘ partAt lam)).prod = (L.map f).prod
  rw [← Multiset.map_map, univ_map_partAt, hL, Multiset.map_coe, Multiset.prod_coe]

/-- Schur-polynomial expansion of the unsigned power-sum sum over $\mathrm{Ev}(\lambda)$ in
`MvPolynomial σ R`:
$\sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} p_{\tilde{\lambda}}
= \sum_{\mu \vdash 2n} \mathrm{evCharRowSum}(\lambda, \mu) s_\mu$. -/
theorem sum_ev_unsigned_psumPart_eq_sum_evCharRowSum_smul_schurPoly {σ : Type*} [Fintype σ]
    (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    ((ev lam).map fun tildeLam ↦ psumPart σ R tildeLam).sum =
      ∑ μ : (2 * n).Partition, (evCharRowSum lam μ : R) • TauCeti.schurPoly σ R μ := by
  rw [sum_map_ev]
  simp_rw [TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly R]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_smul, evCharRowSum_def, sum_map_ev, Int.cast_smul_eq_zsmul]

/-! ### 3. First-row vanishing and the simplified conjecture -/

/-- First-row vanishing for alternating character row sums: if $\mu \vdash 2n$ has first part
$\mu_1 > n$, then `evAltCharRowSum lam μ = 0`. -/
theorem evAltCharRowSum_eq_zero_of_lt {n : ℕ} (lam : n.Partition) (μ : (2 * n).Partition)
    (hμ : n < (YoungDiagram.ofPartition μ).rowLen 0) :
    evAltCharRowSum lam μ = 0 := by
  rw [evAltCharRowSum_eq_stableHallInner_prod_doublePart,
    stableHallInner_prod_doublePart_stableSchur_eq_zero_of_lt ℤ (partAt lam) (partAt_pos lam)
      (sum_partAt lam) μ hμ,
    mul_zero]

/-- Summing `evAltCharRowSum lam μ` over any set `S` filtered by $\mu_1 > n$ yields $0$. -/
theorem sum_filter_rowLen_gt_evAltCharRowSum_eq_zero {n : ℕ} (lam : n.Partition)
    (S : Finset (2 * n).Partition) :
    ∑ μ ∈ S.filter (fun μ ↦ n < (YoungDiagram.ofPartition μ).rowLen 0),
      evAltCharRowSum lam μ = 0 :=
  Finset.sum_eq_zero fun μ hμ ↦ evAltCharRowSum_eq_zero_of_lt lam μ (Finset.mem_filter.mp hμ).2

/-- Filtered $\mathcal{R}_N(2n)$ vanishing: the sum of `evAltCharRowSum lam μ` over partitions
$\mu \in \mathcal{R}_N(2n)$ with $\mu_1 > n$ equals $0$. -/
theorem evenRowPartitions_filter_rowLen_gt_sum_eq_zero {n : ℕ} (lam : n.Partition) (N : ℕ) :
    ∑ μ ∈ (evenRowPartitions (2 * n) N).filter
        (fun μ ↦ n < (YoungDiagram.ofPartition μ).rowLen 0),
      evAltCharRowSum lam μ = 0 :=
  sum_filter_rowLen_gt_evAltCharRowSum_eq_zero lam (evenRowPartitions (2 * n) N)

/-- Simplified left-hand side of Amdeberhan's conjecture: restricting $\mathcal{R}_{2N+1}(2n)$ to
partitions with $\mu_1 \le n$ preserves `evenRowAltCharSum lam N`. -/
theorem evenRowAltCharSum_eq_sum_filter_rowLen_le {n : ℕ} (lam : n.Partition) (N : ℕ) :
    evenRowAltCharSum lam N =
      ∑ μ ∈ (evenRowPartitions (2 * n) (2 * N + 1)).filter
          (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 ≤ n),
        evAltCharRowSum lam μ := by
  rw [evenRowAltCharSum_def,
    ← Finset.sum_filter_add_sum_filter_not (evenRowPartitions (2 * n) (2 * N + 1))
      (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 ≤ n) (evAltCharRowSum lam)]
  have hzero :
      (∑ μ ∈ (evenRowPartitions (2 * n) (2 * N + 1)).filter
          (fun μ ↦ ¬ (YoungDiagram.ofPartition μ).rowLen 0 ≤ n),
        evAltCharRowSum lam μ) = 0 := by
    simp only [not_le]
    exact evenRowPartitions_filter_rowLen_gt_sum_eq_zero lam (2 * N + 1)
  rw [hzero, add_zero]

/-- Unbounded counterpart of the simplified left-hand side: restricting
$\mathcal{R}_\infty(2n)$ to partitions with $\mu_1 \le n$ preserves
`evenRowAltCharSumUnbounded lam`. -/
theorem evenRowAltCharSumUnbounded_eq_sum_filter_rowLen_le {n : ℕ} (lam : n.Partition) :
    evenRowAltCharSumUnbounded lam =
      ∑ μ ∈ (evenRowPartitionsUnbounded (2 * n)).filter
          (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 ≤ n),
        evAltCharRowSum lam μ := by
  rw [evenRowAltCharSumUnbounded_def,
    ← Finset.sum_filter_add_sum_filter_not (evenRowPartitionsUnbounded (2 * n))
      (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 ≤ n) (evAltCharRowSum lam)]
  have hzero :
      (∑ μ ∈ (evenRowPartitionsUnbounded (2 * n)).filter
          (fun μ ↦ ¬ (YoungDiagram.ofPartition μ).rowLen 0 ≤ n),
        evAltCharRowSum lam μ) = 0 := by
    simp only [not_le]
    exact sum_filter_rowLen_gt_evAltCharRowSum_eq_zero lam (evenRowPartitionsUnbounded (2 * n))
  rw [hzero, add_zero]

/-- Equivalence between Amdeberhan's conjecture and its simplified form restricting the left-hand
sum to $\mu \in \mathcal{R}_{2N+1}(2n)$ with $\mu_1 \le n$. -/
theorem evenRowAltCharSum_eq_evenColCharSum_iff_filter_rowLen_le {n : ℕ} (lam : n.Partition)
    (N : ℕ) :
    evenRowAltCharSum lam N = evenColCharSum lam N ↔
      (∑ μ ∈ (evenRowPartitions (2 * n) (2 * N + 1)).filter
          (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 ≤ n),
        evAltCharRowSum lam μ) = evenColCharSum lam N := by
  rw [evenRowAltCharSum_eq_sum_filter_rowLen_le]

/-! ### 4. Conjugate pairing, stabilization, and proved regimes -/

private theorem neg_one_pow_two_mul_sub_eq {n k : ℕ} (hk : k ≤ 2 * n) :
    (-1 : ℤ) ^ (2 * n - k) = (-1 : ℤ) ^ k := by
  have hexp : 2 * n - k + k = 2 * n := Nat.sub_add_cancel hk
  have hmul : (-1 : ℤ) ^ (2 * n - k) * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, hexp, pow_mul, show (-1 : ℤ) ^ 2 = 1 by rfl, one_pow]
  calc
    (-1 : ℤ) ^ (2 * n - k)
        = (-1 : ℤ) ^ (2 * n - k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by
          rw [← pow_add, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by rfl, one_pow, mul_one]
    _ = ((-1 : ℤ) ^ (2 * n - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by rw [mul_assoc]
    _ = (-1 : ℤ) ^ k := by rw [hmul, one_mul]

/-- Conjugate row-sum identity: since $|\tilde{\lambda}| = 2n$ for $\tilde{\lambda} \in
\mathrm{Ev}(\lambda)$, conjugation transforms the signed row sum at $\mu$ into the unsigned row
sum at $\mu'$. -/
theorem evAltCharRowSum_eq_evCharRowSum_conjugate {n : ℕ} (lam : n.Partition)
    (μ : (2 * n).Partition) :
    evAltCharRowSum lam μ = evCharRowSum lam μ.conjugate := by
  rw [evAltCharRowSum_def, evCharRowSum_def]
  congr 1
  refine Multiset.map_congr rfl fun tildeLam _ ↦ ?_
  rw [TauCeti.spechtCharValue_conjugate, neg_one_pow_two_mul_sub_eq tildeLam.card_parts_le]

/-- Conjugate row-sum identity: the unsigned row sum at $\mu$ equals the signed row sum at the
conjugate partition $\mu'$. -/
theorem evCharRowSum_eq_evAltCharRowSum_conjugate {n : ℕ} (lam : n.Partition)
    (μ : (2 * n).Partition) :
    evCharRowSum lam μ = evAltCharRowSum lam μ.conjugate := by
  rw [evAltCharRowSum_eq_evCharRowSum_conjugate, Nat.Partition.conjugate_conjugate]

/-- Rewriting the column-parity sum `evenColCharSum lam N` via conjugation as a sum over
$\mu \in \mathcal{R}_\infty(2n)$ with $\mu_1 \le 2N$ of `evAltCharRowSum lam μ`. -/
theorem evenColCharSum_eq_sum_evenRowPartitionsUnbounded_filter_rowLen_le {n : ℕ}
    (lam : n.Partition) (N : ℕ) :
    evenColCharSum lam N =
      ∑ μ ∈ (evenRowPartitionsUnbounded (2 * n)).filter
          (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 ≤ 2 * N),
        evAltCharRowSum lam μ := by
  rw [evenColCharSum_def]
  symm
  refine Finset.sum_bij (fun μ _ ↦ μ.conjugate) ?_ ?_ ?_ ?_
  · intro μ hμ
    rw [Finset.mem_filter] at hμ
    exact (conjugate_mem_evenColPartitions_iff μ).mpr hμ
  · intro μ₁ _ μ₂ _ h
    have hc := congrArg Nat.Partition.conjugate h
    simpa only [Nat.Partition.conjugate_conjugate] using hc
  · intro ν hν
    refine ⟨ν.conjugate, ?_, Nat.Partition.conjugate_conjugate ν⟩
    rw [Finset.mem_filter]
    exact (conjugate_mem_evenColPartitions_iff ν.conjugate).mp
      (by rwa [Nat.Partition.conjugate_conjugate])
  · intro μ _
    exact evAltCharRowSum_eq_evCharRowSum_conjugate lam μ

/-- Unbounded pairing identity: summing `evAltCharRowSum lam μ` over $\mathcal{R}_\infty(2n)$
equals summing `evCharRowSum lam μ` over $\mathcal{R}_\infty^c(2n)$. -/
theorem evenRowAltCharSumUnbounded_eq_evenColCharSumUnbounded {n : ℕ} (lam : n.Partition) :
    evenRowAltCharSumUnbounded lam = evenColCharSumUnbounded lam := by
  rw [evenRowAltCharSumUnbounded_def, evenColCharSumUnbounded_def]
  refine Finset.sum_bij (fun μ _ ↦ μ.conjugate) ?_ ?_ ?_ ?_
  · intro μ hμ
    exact (conjugate_mem_evenColPartitionsUnbounded_iff μ).mpr hμ
  · intro μ₁ _ μ₂ _ h
    have hc := congrArg Nat.Partition.conjugate h
    simpa only [Nat.Partition.conjugate_conjugate] using hc
  · intro ν hν
    refine ⟨ν.conjugate, ?_, Nat.Partition.conjugate_conjugate ν⟩
    exact (conjugate_mem_evenRowPartitionsUnbounded_iff ν).mpr hν
  · intro μ _
    exact evAltCharRowSum_eq_evCharRowSum_conjugate lam μ

/-- Stabilization of the left-hand side: whenever $n \le 2N + 1$,
`evenRowAltCharSum lam N = evenRowAltCharSumUnbounded lam`. -/
theorem evenRowAltCharSum_eq_evenRowAltCharSumUnbounded_of_le {n N : ℕ} (h : n ≤ 2 * N + 1)
    (lam : n.Partition) :
    evenRowAltCharSum lam N = evenRowAltCharSumUnbounded lam := by
  rw [evenRowAltCharSum_def, evenRowAltCharSumUnbounded_def,
    evenRowPartitions_two_mul_eq_unbounded_of_le h]

/-- Stabilization of the right-hand side: whenever $n \le N$,
`evenColCharSum lam N = evenColCharSumUnbounded lam`. -/
theorem evenColCharSum_eq_evenColCharSumUnbounded_of_le {n N : ℕ} (h : n ≤ N)
    (lam : n.Partition) :
    evenColCharSum lam N = evenColCharSumUnbounded lam := by
  rw [evenColCharSum_def, evenColCharSumUnbounded_def,
    evenColPartitions_eq_unbounded_of_le (by omega : 2 * n ≤ 2 * N)]

/-- Unconditional proof of Amdeberhan's conjecture in the regime $n \le 2N + 1$. -/
theorem evenRowAltCharSum_eq_evenColCharSum_of_le {n N : ℕ} (h : n ≤ 2 * N + 1)
    (lam : n.Partition) :
    evenRowAltCharSum lam N = evenColCharSum lam N := by
  rw [evenRowAltCharSum_eq_evenRowAltCharSumUnbounded_of_le h lam, evenRowAltCharSumUnbounded_def,
    ← Finset.sum_filter_add_sum_filter_not (evenRowPartitionsUnbounded (2 * n))
      (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 ≤ 2 * N) (evAltCharRowSum lam),
    ← evenColCharSum_eq_sum_evenRowPartitionsUnbounded_filter_rowLen_le]
  have hzero :
      (∑ μ ∈ (evenRowPartitionsUnbounded (2 * n)).filter
          (fun μ ↦ ¬ (YoungDiagram.ofPartition μ).rowLen 0 ≤ 2 * N),
        evAltCharRowSum lam μ) = 0 := by
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    rw [Finset.mem_filter, mem_evenRowPartitionsUnbounded] at hμ
    have heven : Even ((YoungDiagram.ofPartition μ).rowLen 0) :=
      (forall_mem_parts_even_iff_forall_rowLen_even μ).mp hμ.1 0
    obtain ⟨k, hk⟩ := heven
    have hgt : 2 * N < (YoungDiagram.ofPartition μ).rowLen 0 := not_le.mp hμ.2
    have hlt : n < (YoungDiagram.ofPartition μ).rowLen 0 := by omega
    exact evAltCharRowSum_eq_zero_of_lt lam μ hlt
  rw [hzero, add_zero]

/-- Unconditional proof of Amdeberhan's conjecture at $N = 0$ for every $n \in \mathbb{N}$ and
$\lambda \vdash n$. -/
theorem evenRowAltCharSum_zero_eq_evenColCharSum_zero {n : ℕ} (lam : n.Partition) :
    evenRowAltCharSum lam 0 = evenColCharSum lam 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact evenRowAltCharSum_eq_evenColCharSum_of_le (by omega) lam
  · rw [evenRowAltCharSum_def, evenColCharSum_def, Nat.mul_zero, Nat.zero_add,
      evenRowPartitions_two_mul_one_right hn, evenColPartitions_zero_right (by omega),
      Finset.sum_singleton, Finset.sum_empty]
    refine evAltCharRowSum_eq_zero_of_lt lam (Nat.Partition.indiscrete (2 * n)) ?_
    rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by omega),
      Multiset.sort_singleton]
    change n < 2 * n
    omega

end Papers.arxiv_2410_04644
