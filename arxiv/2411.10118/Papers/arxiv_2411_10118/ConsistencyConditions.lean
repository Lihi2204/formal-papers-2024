module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender K. Jain, André Leroy, Ajit Iqbal
   Singh, "Products of Idempotents in Banach Algebras of Operators", arXiv:2411.10118
   (arXiv:2411.10118v1), https://arxiv.org/abs/2411.10118v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10118.DouglasFactorization
public import Papers.arxiv_2411_10118.LocalBlockTheory

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.TFAE

/-!
# Consistency Conditions and Uncountable Idempotent Factorizations

This module formalizes Section 4.2 Part 1 (Theorem 4.5, Corollary 4.6, Remark 4.7, Theorem 4.8,
and Remark 4.9) of Surender K. Jain, André Leroy, and Ajit Iqbal Singh,
*Products of Idempotents in Banach Algebras of Operators* (`arXiv:2411.10118v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2411_10118.residualEq1`–`Papers.arxiv_2411_10118.residualEq6`,
  `Papers.arxiv_2411_10118.residualPrimeEq1`–`Papers.arxiv_2411_10118.residualPrimeEq6`,
  `Papers.arxiv_2411_10118.id_sub_comp_self_eq_self_comp_id_sub`, and
  `Papers.arxiv_2411_10118.self_comp_id_sub_eq_id_sub_comp_self`: the six block residual
  equations `(4.1)`–`(4.6)`, their transformed prime counterparts `(4.1')`–`(4.6')`, and the
  commutation identities `(I_K - U) U = U (I_K - U)` and `D (I_L - D) = (I_L - D) D`.
* `Papers.arxiv_2411_10118.localBlockResidual_isIdempotentElem_tfae`,
  `Papers.arxiv_2411_10118.blockOp_upper_mem_idempotentPow_two_of_localBlockResidual`,
  `Papers.arxiv_2411_10118.exists_isLocalBlockRep_localBlockResidual_of_mem_idempotentPow_two`,
  `exists_isLocalBlockRep_localBlockResidual_of_mem_idempotentPow_two_any`,
  `Papers.arxiv_2411_10118.mem_idempotentIndexStratum_two_iff_exists_localBlockResidual`, and
  `Papers.arxiv_2411_10118.coordZeroProj_counterexample_localBlockRep_block11_ne_id`:
  Theorem 4.5(`(\alpha)`, sharp `(\beta)` for $T \notin \mathcal{E}$, and unconstrained `(\beta)`
  for all $T \in \mathcal{E}^2$ with $T \neq 0, I$) together with the $\mathbb{C}^2$
  counterexample to $T_1 \neq I_{\mathcal{K}}$ when $T \in \mathcal{E} \subseteq \mathcal{E}^2$.
* `Papers.arxiv_2411_10118.residualEq5_sub_residualEq1_eq_comp`,
  `Papers.arxiv_2411_10118.residualEq6_sub_residualEq2_eq_comp`,
  `Papers.arxiv_2411_10118.localBlockResidual_four_eq_systems_tfae`,
  `Papers.arxiv_2411_10118.localBlockResidual_eq_upper_iff`, and
  `Papers.arxiv_2411_10118.localBlockResidual_self_id_of_eq_comp`: algebraic difference
  identities and all six equivalent four-equation systems (Corollary 4.6) plus boundary
  observations (Remark 4.7).
* `Papers.arxiv_2411_10118.range_le_ker_iff_comp_eq_zero`,
  `Papers.arxiv_2411_10118.eq_zero_of_range_le_ker_of_ker_eq_bot`,
  `Papers.arxiv_2411_10118.consistencyC1`, `Papers.arxiv_2411_10118.consistencyC2`,
  `Papers.arxiv_2411_10118.isIdempotentElem_localBlockResidual_sub_id_iff`,
  `Papers.arxiv_2411_10118.consistency_factorization_of_range_le_ker`,
  `Papers.arxiv_2411_10118.consistency_of_sub_comp_eq_zero`,
  `Papers.arxiv_2411_10118.consistency_of_comp_eq_zero_of_isIdempotentElem`,
  `Papers.arxiv_2411_10118.exists_sub_comp_eq_zero_iff_range_le_of_closedComplemented_ker`,
  `Papers.arxiv_2411_10118.topDim_topologicalClosure_range_blockOp_upper_le_of_range_le`, and
  `Papers.arxiv_2411_10118.ker_eq_bot_iff_eq_id_of_isIdempotentElem`: consistency conditions
  `(C1)`–`(C2)` and unit-corner reductions `(4.1'')`–`(4.6'')`, `(4.3''')`, `(4.5''')`
  (Remark 4.9).
* `Papers.arxiv_2411_10118.uncountable_range_le_of_ne_bot`,
  `Papers.arxiv_2411_10118.factorization_of_eq_comp_of_ker_eq`,
  `Papers.arxiv_2411_10118.uncountable_factorizations_of_range_le_of_closedComplemented_ker`,
  `Papers.arxiv_2411_10118.hilbert_uncountable_factorizations_of_range_le`,
  `Papers.arxiv_2411_10118.factorization_of_isIdempotentElem_block11`,
  `Papers.arxiv_2411_10118.uncountable_factorizations_of_isIdempotentElem_block11`, and
  `banach_counterexample_uncomplemented_ker_block12_with_ker_block11_ne_bot`:
  Theorem 4.8(i) (Banach complemented and unconditional Hilbert versions, plus the Banach
  counterexample with $\mathcal{N}(T_1) \neq \{0\}$ when $\mathcal{N}(T_2)$ is uncomplemented) and
  Theorem 4.8(ii) (unconditional on all complex normed spaces).

## Source correspondence

* Section 4.2 (lines 1292–1533): `\label{tm:MC}` (Theorem 4.5), Corollary 4.6, Remark 4.7,
  `\label{tm:9}` (Theorem 4.8), and Remark 4.9(i)–(viii).

## Formalization Notes

* Theorem 4.5(`(\beta)`) (`\label{tm:MC}`, line 1365 in `arXiv:2411.10118v1`): the converse
  keeping $T_1 \neq I_{\mathcal{K}}$ requires $T \notin \mathcal{E}$ (i.e., $ii(T) = 2$ rather
  than merely $T \in \mathcal{E}^2$); on $\mathbb{C}^2$,
  $T = \mathrm{diag}(1, 0) \in \mathcal{E} \subseteq \mathcal{E}^2$ satisfies every standing
  assumption ($T \neq 0$, $T \neq I$, nonzero left and right annihilators), yet every local block
  representation of $T$ forces $\mathcal{K} = \mathcal{R}(T)$ and hence $T_1 = I_{\mathcal{K}}$
  (`coordZeroProj_counterexample_localBlockRep_block11_ne_id`; dropping $T_1 \neq I_{\mathcal{K}}$
  holds for all $T \in \mathcal{E}^2 \setminus \{0, I\}$ via
  `exists_isLocalBlockRep_localBlockResidual_of_mem_idempotentPow_two_any`).
* Theorem 4.8(i) (`\label{tm:9}`, lines 1427–1440 in `arXiv:2411.10118v1`): on general Banach
  spaces, invoking Theorem D (Douglas factorization) to obtain bounded
  $C \in \mathcal{B}(\mathcal{K}, \mathcal{L})$ satisfying $T_1 = T_2 C$ from
  $\mathcal{R}(T_1) \subseteq \mathcal{R}(T_2)$ requires $\mathcal{N}(T_2)$ to be topologically
  complemented in $\mathcal{L}$, refuted under all standing hypotheses (including
  $\mathcal{N}(T_1) \neq \{0\}$) on $((\ell^\infty / c_0) \times \mathbb{C}) \times \ell^\infty$
  (`banach_counterexample_uncomplemented_ker_block12_with_ker_block11_ne_bot`).
* Minor typographical slips noted quietly: line 1341 prints `{(4.1'), (4.2'), (4.3'), (4.4'),
  (4.6'), (4.6')}` for `{(4.1')–(4.6')}` (both sets are included in
  `localBlockResidual_isIdempotentElem_tfae`), and line 1434 writes $C \in \mathcal{B}(\mathcal{L},
  \mathcal{K})$ for $C \in \mathcal{B}(\mathcal{K}, \mathcal{L})$ in $T_1 = T_2 C$.
-/

public section

universe u

namespace Papers.arxiv_2411_10118

open Set Submodule ContinuousLinearMap

private lemma uncountable_real : Uncountable ℝ := by
  rw [← not_countable_iff]
  exact fun h => Cardinal.not_countable_real (Set.to_countable Set.univ)

/-! ### 1. Residual Block Equations and Transformed Prime System (Theorem 4.5(α)) -/

section ResidualEquations

variable {K L : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L]

/-- Upper-left idempotency equation `(T₁ - B ∘L C)² + (T₂ - B ∘L D) ∘L C = T₁ - B ∘L C` for a
residual block operator. -/
def residualEq1 (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) : Prop :=
  (T₁ - B ∘L C) ∘L (T₁ - B ∘L C) + (T₂ - B ∘L D) ∘L C = T₁ - B ∘L C

theorem residualEq1_def (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualEq1 T₁ T₂ B C D =
      ((T₁ - B ∘L C) ∘L (T₁ - B ∘L C) + (T₂ - B ∘L D) ∘L C = T₁ - B ∘L C) := by rfl

@[simp, grind =] theorem residualEq1_iff {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K}
    {C : K →L[ℂ] L} {D : L →L[ℂ] L} :
    residualEq1 T₁ T₂ B C D ↔
      (T₁ - B ∘L C) ∘L (T₁ - B ∘L C) + (T₂ - B ∘L D) ∘L C = T₁ - B ∘L C := by rfl

/-- Upper-right idempotency equation `(T₁ - B ∘L C) ∘L (T₂ - B ∘L D) + (T₂ - B ∘L D) ∘L D =
T₂ - B ∘L D` for a residual block operator. -/
def residualEq2 (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) : Prop :=
  (T₁ - B ∘L C) ∘L (T₂ - B ∘L D) + (T₂ - B ∘L D) ∘L D = T₂ - B ∘L D

theorem residualEq2_def (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualEq2 T₁ T₂ B C D =
      ((T₁ - B ∘L C) ∘L (T₂ - B ∘L D) + (T₂ - B ∘L D) ∘L D = T₂ - B ∘L D) := by rfl

@[simp, grind =] theorem residualEq2_iff {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K}
    {C : K →L[ℂ] L} {D : L →L[ℂ] L} :
    residualEq2 T₁ T₂ B C D ↔
      (T₁ - B ∘L C) ∘L (T₂ - B ∘L D) + (T₂ - B ∘L D) ∘L D = T₂ - B ∘L D := by rfl

/-- Lower-left idempotency equation `C ∘L (T₁ - B ∘L C) + D ∘L C = C` for a residual block
operator. -/
def residualEq3 (T₁ : K →L[ℂ] K) (B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) : Prop :=
  C ∘L (T₁ - B ∘L C) + D ∘L C = C

theorem residualEq3_def (T₁ : K →L[ℂ] K) (B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualEq3 T₁ B C D = (C ∘L (T₁ - B ∘L C) + D ∘L C = C) := by rfl

@[simp, grind =] theorem residualEq3_iff {T₁ : K →L[ℂ] K} {B : L →L[ℂ] K}
    {C : K →L[ℂ] L} {D : L →L[ℂ] L} :
    residualEq3 T₁ B C D ↔ C ∘L (T₁ - B ∘L C) + D ∘L C = C := by rfl

/-- Lower-right idempotency equation `C ∘L (T₂ - B ∘L D) + D ∘L D = D` for a residual block
operator. -/
def residualEq4 (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) : Prop :=
  C ∘L (T₂ - B ∘L D) + D ∘L D = D

theorem residualEq4_def (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualEq4 T₂ B C D = (C ∘L (T₂ - B ∘L D) + D ∘L D = D) := by rfl

@[simp, grind =] theorem residualEq4_iff {T₂ B : L →L[ℂ] K} {C : K →L[ℂ] L} {D : L →L[ℂ] L} :
    residualEq4 T₂ B C D ↔ C ∘L (T₂ - B ∘L D) + D ∘L D = D := by rfl

/-- Upper-left right-stabilizer equation `T₁ ∘L (T₁ - B ∘L C) + T₂ ∘L C = T₁`. -/
def residualEq5 (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) : Prop :=
  T₁ ∘L (T₁ - B ∘L C) + T₂ ∘L C = T₁

theorem residualEq5_def (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) :
    residualEq5 T₁ T₂ B C = (T₁ ∘L (T₁ - B ∘L C) + T₂ ∘L C = T₁) := by rfl

@[simp, grind =] theorem residualEq5_iff {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {C : K →L[ℂ] L} :
    residualEq5 T₁ T₂ B C ↔ T₁ ∘L (T₁ - B ∘L C) + T₂ ∘L C = T₁ := by rfl

/-- Upper-right right-stabilizer equation `T₁ ∘L (T₂ - B ∘L D) + T₂ ∘L D = T₂`. -/
def residualEq6 (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (D : L →L[ℂ] L) : Prop :=
  T₁ ∘L (T₂ - B ∘L D) + T₂ ∘L D = T₂

theorem residualEq6_def (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (D : L →L[ℂ] L) :
    residualEq6 T₁ T₂ B D = (T₁ ∘L (T₂ - B ∘L D) + T₂ ∘L D = T₂) := by rfl

@[simp, grind =] theorem residualEq6_iff {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {D : L →L[ℂ] L} :
    residualEq6 T₁ T₂ B D ↔ T₁ ∘L (T₂ - B ∘L D) + T₂ ∘L D = T₂ := by rfl

/-- Transformed upper-left residual equation `V ∘L C = (I_K - U) ∘L U` with `U = T₁ - B ∘L C` and
`V = T₂ - B ∘L D`. -/
def residualPrimeEq1 (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) : Prop :=
  (T₂ - B ∘L D) ∘L C = (.id ℂ K - (T₁ - B ∘L C)) ∘L (T₁ - B ∘L C)

theorem residualPrimeEq1_def (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K)
    (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualPrimeEq1 T₁ T₂ B C D =
      ((T₂ - B ∘L D) ∘L C = (.id ℂ K - (T₁ - B ∘L C)) ∘L (T₁ - B ∘L C)) := by rfl

@[simp, grind =] theorem residualPrimeEq1_iff {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K}
    {C : K →L[ℂ] L} {D : L →L[ℂ] L} :
    residualPrimeEq1 T₁ T₂ B C D ↔
      (T₂ - B ∘L D) ∘L C = (.id ℂ K - (T₁ - B ∘L C)) ∘L (T₁ - B ∘L C) := by rfl

/-- Transformed upper-right residual equation `U ∘L V = V ∘L (I_L - D)` with `U = T₁ - B ∘L C` and
`V = T₂ - B ∘L D`. -/
def residualPrimeEq2 (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) : Prop :=
  (T₁ - B ∘L C) ∘L (T₂ - B ∘L D) = (T₂ - B ∘L D) ∘L (.id ℂ L - D)

theorem residualPrimeEq2_def (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K)
    (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualPrimeEq2 T₁ T₂ B C D =
      ((T₁ - B ∘L C) ∘L (T₂ - B ∘L D) = (T₂ - B ∘L D) ∘L (.id ℂ L - D)) := by rfl

@[simp, grind =] theorem residualPrimeEq2_iff {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K}
    {C : K →L[ℂ] L} {D : L →L[ℂ] L} :
    residualPrimeEq2 T₁ T₂ B C D ↔
      (T₁ - B ∘L C) ∘L (T₂ - B ∘L D) = (T₂ - B ∘L D) ∘L (.id ℂ L - D) := by rfl

/-- Transformed lower-left residual equation `C ∘L U = (I_L - D) ∘L C` with `U = T₁ - B ∘L C`. -/
def residualPrimeEq3 (T₁ : K →L[ℂ] K) (B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) : Prop :=
  C ∘L (T₁ - B ∘L C) = (.id ℂ L - D) ∘L C

theorem residualPrimeEq3_def (T₁ : K →L[ℂ] K) (B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualPrimeEq3 T₁ B C D = (C ∘L (T₁ - B ∘L C) = (.id ℂ L - D) ∘L C) := by rfl

@[simp, grind =] theorem residualPrimeEq3_iff {T₁ : K →L[ℂ] K} {B : L →L[ℂ] K}
    {C : K →L[ℂ] L} {D : L →L[ℂ] L} :
    residualPrimeEq3 T₁ B C D ↔ C ∘L (T₁ - B ∘L C) = (.id ℂ L - D) ∘L C := by rfl

/-- Transformed lower-right residual equation `C ∘L V = D ∘L (I_L - D)` with `V = T₂ - B ∘L D`. -/
def residualPrimeEq4 (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) : Prop :=
  C ∘L (T₂ - B ∘L D) = D ∘L (.id ℂ L - D)

theorem residualPrimeEq4_def (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualPrimeEq4 T₂ B C D = (C ∘L (T₂ - B ∘L D) = D ∘L (.id ℂ L - D)) := by rfl

@[simp, grind =] theorem residualPrimeEq4_iff {T₂ B : L →L[ℂ] K} {C : K →L[ℂ] L} {D : L →L[ℂ] L} :
    residualPrimeEq4 T₂ B C D ↔ C ∘L (T₂ - B ∘L D) = D ∘L (.id ℂ L - D) := by rfl

/-- Transformed upper-left right-stabilizer equation `T₂ ∘L C = T₁ ∘L (I_K - U)` with
`U = T₁ - B ∘L C`. -/
def residualPrimeEq5 (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) : Prop :=
  T₂ ∘L C = T₁ ∘L (.id ℂ K - (T₁ - B ∘L C))

theorem residualPrimeEq5_def (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) :
    residualPrimeEq5 T₁ T₂ B C = (T₂ ∘L C = T₁ ∘L (.id ℂ K - (T₁ - B ∘L C))) := by rfl

@[simp, grind =] theorem residualPrimeEq5_iff {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {C : K →L[ℂ] L} :
    residualPrimeEq5 T₁ T₂ B C ↔ T₂ ∘L C = T₁ ∘L (.id ℂ K - (T₁ - B ∘L C)) := by rfl

/-- Transformed upper-right right-stabilizer equation `T₁ ∘L V = T₂ ∘L (I_L - D)` with
`V = T₂ - B ∘L D`. -/
def residualPrimeEq6 (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (D : L →L[ℂ] L) : Prop :=
  T₁ ∘L (T₂ - B ∘L D) = T₂ ∘L (.id ℂ L - D)

theorem residualPrimeEq6_def (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (D : L →L[ℂ] L) :
    residualPrimeEq6 T₁ T₂ B D = (T₁ ∘L (T₂ - B ∘L D) = T₂ ∘L (.id ℂ L - D)) := by rfl

@[simp, grind =] theorem residualPrimeEq6_iff {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {D : L →L[ℂ] L} :
    residualPrimeEq6 T₁ T₂ B D ↔ T₁ ∘L (T₂ - B ∘L D) = T₂ ∘L (.id ℂ L - D) := by rfl

/-- Any continuous linear endomorphism `U` commutes with `.id ℂ K - U`. -/
theorem id_sub_comp_self_eq_self_comp_id_sub (U : K →L[ℂ] K) :
    (.id ℂ K - U) ∘L U = U ∘L (.id ℂ K - U) := by
  rw [sub_comp, id_comp, comp_sub, comp_id]

/-- Any continuous linear endomorphism `D` commutes with `.id ℂ L - D`. -/
theorem self_comp_id_sub_eq_id_sub_comp_self (D : L →L[ℂ] L) :
    D ∘L (.id ℂ L - D) = (.id ℂ L - D) ∘L D := by
  rw [comp_sub, comp_id, sub_comp, id_comp]

theorem residualEq1_iff_residualPrimeEq1
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualEq1 T₁ T₂ B C D ↔ residualPrimeEq1 T₁ T₂ B C D := by
  have hr : (.id ℂ K - (T₁ - B ∘L C)) ∘L (T₁ - B ∘L C) =
      (T₁ - B ∘L C) - (T₁ - B ∘L C) ∘L (T₁ - B ∘L C) := by rw [sub_comp, id_comp]
  rw [residualEq1_iff, residualPrimeEq1_iff, hr, add_comm,
    eq_sub_iff_add_eq (c := (T₁ - B ∘L C) ∘L (T₁ - B ∘L C))]

theorem residualEq2_iff_residualPrimeEq2
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualEq2 T₁ T₂ B C D ↔ residualPrimeEq2 T₁ T₂ B C D := by
  have hr : (T₂ - B ∘L D) ∘L (.id ℂ L - D) = (T₂ - B ∘L D) - (T₂ - B ∘L D) ∘L D := by
    rw [comp_sub, comp_id]
  rw [residualEq2_iff, residualPrimeEq2_iff, hr, eq_sub_iff_add_eq (c := (T₂ - B ∘L D) ∘L D)]

theorem residualEq3_iff_residualPrimeEq3
    (T₁ : K →L[ℂ] K) (B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualEq3 T₁ B C D ↔ residualPrimeEq3 T₁ B C D := by
  have hr : (.id ℂ L - D) ∘L C = C - D ∘L C := by rw [sub_comp, id_comp]
  rw [residualEq3_iff, residualPrimeEq3_iff, hr, eq_sub_iff_add_eq]

theorem residualEq4_iff_residualPrimeEq4
    (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    residualEq4 T₂ B C D ↔ residualPrimeEq4 T₂ B C D := by
  have hr : D ∘L (.id ℂ L - D) = D - D ∘L D := by rw [comp_sub, comp_id]
  rw [residualEq4_iff, residualPrimeEq4_iff, hr, eq_sub_iff_add_eq]

theorem residualEq5_iff_residualPrimeEq5
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) :
    residualEq5 T₁ T₂ B C ↔ residualPrimeEq5 T₁ T₂ B C := by
  have hr : T₁ ∘L (.id ℂ K - (T₁ - B ∘L C)) = T₁ - T₁ ∘L (T₁ - B ∘L C) := by rw [comp_sub, comp_id]
  rw [residualEq5_iff, residualPrimeEq5_iff, hr, add_comm, eq_sub_iff_add_eq]

theorem residualEq6_iff_residualPrimeEq6
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (D : L →L[ℂ] L) :
    residualEq6 T₁ T₂ B D ↔ residualPrimeEq6 T₁ T₂ B D := by
  have hr : T₂ ∘L (.id ℂ L - D) = T₂ - T₂ ∘L D := by rw [comp_sub, comp_id]
  rw [residualEq6_iff, residualPrimeEq6_iff, hr, eq_sub_iff_add_eq]

end ResidualEquations

section Theorem45Alpha

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}

/-- Expansion of `IsIdempotentElem (localBlockResidual hKL T₁ T₂ B C D)` into the four block
equations `residualEq1`–`residualEq4`. -/
theorem isIdempotentElem_localBlockResidual_iff (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    IsIdempotentElem (localBlockResidual hKL T₁ T₂ B C D) ↔
      residualEq1 T₁ T₂ B C D ∧ residualEq2 T₁ T₂ B C D ∧
        residualEq3 T₁ B C D ∧ residualEq4 T₂ B C D := by
  rw [localBlockResidual_def, blockOp_isIdempotentElem_iff,
    residualEq1_iff, residualEq2_iff, residualEq3_iff, residualEq4_iff]

/-- Expansion of the right-stabilizer identity `T * S = T` for `T = blockOp hKL T₁ T₂ 0 0` and
`S = localBlockResidual hKL T₁ T₂ B C D` into `residualEq5` and `residualEq6`. -/
theorem blockOp_upper_mul_localBlockResidual_eq_self_iff (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    blockOp hKL T₁ T₂ 0 0 * localBlockResidual hKL T₁ T₂ B C D = blockOp hKL T₁ T₂ 0 0 ↔
      residualEq5 T₁ T₂ B C ∧ residualEq6 T₁ T₂ B D := by
  rw [localBlockResidual_def, blockOp_mul, blockOp_eq_iff, residualEq5_iff, residualEq6_iff]; simp

/-- Whenever `S = localBlockResidual hKL T₁ T₂ B C D` is idempotent, `T * S = T` holds
automatically because `T = localBlockIdemp hKL B * S`. -/
theorem blockOp_upper_mul_localBlockResidual_eq_self_of_isIdempotentElem (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {C : K →L[ℂ] L} {D : L →L[ℂ] L}
    (hS : IsIdempotentElem (localBlockResidual hKL T₁ T₂ B C D)) :
    blockOp hKL T₁ T₂ 0 0 * localBlockResidual hKL T₁ T₂ B C D = blockOp hKL T₁ T₂ 0 0 := by
  conv_lhs => rw [← localBlockIdemp_mul_localBlockResidual hKL T₁ T₂ B C D]
  rw [mul_assoc, hS.eq, localBlockIdemp_mul_localBlockResidual]

/-- Seven-way equivalence characterizing idempotency of the residual block operator
`S = localBlockResidual hKL T₁ T₂ B C D` via right-stabilization `T * S = T`, the four- and
six-equation unprimed systems, and the four-, six-, and five-equation primed systems. -/
theorem localBlockResidual_isIdempotentElem_tfae (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    List.TFAE
      [IsIdempotentElem (localBlockResidual hKL T₁ T₂ B C D),
       IsIdempotentElem (localBlockResidual hKL T₁ T₂ B C D) ∧
         blockOp hKL T₁ T₂ 0 0 * localBlockResidual hKL T₁ T₂ B C D = blockOp hKL T₁ T₂ 0 0,
       residualEq1 T₁ T₂ B C D ∧ residualEq2 T₁ T₂ B C D ∧
         residualEq3 T₁ B C D ∧ residualEq4 T₂ B C D,
       residualEq1 T₁ T₂ B C D ∧ residualEq2 T₁ T₂ B C D ∧
         residualEq3 T₁ B C D ∧ residualEq4 T₂ B C D ∧
         residualEq5 T₁ T₂ B C ∧ residualEq6 T₁ T₂ B D,
       residualPrimeEq1 T₁ T₂ B C D ∧ residualPrimeEq2 T₁ T₂ B C D ∧
         residualPrimeEq3 T₁ B C D ∧ residualPrimeEq4 T₂ B C D,
       residualPrimeEq1 T₁ T₂ B C D ∧ residualPrimeEq2 T₁ T₂ B C D ∧
         residualPrimeEq3 T₁ B C D ∧ residualPrimeEq4 T₂ B C D ∧
         residualPrimeEq5 T₁ T₂ B C ∧ residualPrimeEq6 T₁ T₂ B D,
       residualPrimeEq1 T₁ T₂ B C D ∧ residualPrimeEq2 T₁ T₂ B C D ∧
         residualPrimeEq3 T₁ B C D ∧ residualPrimeEq4 T₂ B C D ∧
         residualPrimeEq6 T₁ T₂ B D] := by
  have h13 := isIdempotentElem_localBlockResidual_iff hKL T₁ T₂ B C D
  have hmul := blockOp_upper_mul_localBlockResidual_eq_self_iff hKL T₁ T₂ B C D
  have hp1 := residualEq1_iff_residualPrimeEq1 T₁ T₂ B C D
  have hp2 := residualEq2_iff_residualPrimeEq2 T₁ T₂ B C D
  have hp3 := residualEq3_iff_residualPrimeEq3 T₁ B C D
  have hp4 := residualEq4_iff_residualPrimeEq4 T₂ B C D
  have hp5 := residualEq5_iff_residualPrimeEq5 T₁ T₂ B C
  have hp6 := residualEq6_iff_residualPrimeEq6 T₁ T₂ B D
  tfae_have 1 → 2 := fun h =>
    ⟨h, blockOp_upper_mul_localBlockResidual_eq_self_of_isIdempotentElem hKL h⟩
  tfae_have 2 → 4 := fun ⟨hS, hTS⟩ =>
    let ⟨e1, e2, e3, e4⟩ := h13.mp hS; let ⟨e5, e6⟩ := hmul.mp hTS; ⟨e1, e2, e3, e4, e5, e6⟩
  tfae_have 4 → 6 := fun ⟨e1, e2, e3, e4, e5, e6⟩ =>
    ⟨hp1.mp e1, hp2.mp e2, hp3.mp e3, hp4.mp e4, hp5.mp e5, hp6.mp e6⟩
  tfae_have 6 → 7 := fun ⟨p1, p2, p3, p4, _, p6⟩ => ⟨p1, p2, p3, p4, p6⟩
  tfae_have 7 → 5 := fun ⟨p1, p2, p3, p4, _⟩ => ⟨p1, p2, p3, p4⟩
  tfae_have 5 → 3 := fun ⟨p1, p2, p3, p4⟩ => ⟨hp1.mpr p1, hp2.mpr p2, hp3.mpr p3, hp4.mpr p4⟩
  tfae_have 3 → 1 := h13.mpr
  tfae_finish

/-- If `localBlockResidual hKL T₁ T₂ B C D` is idempotent, then `blockOp hKL T₁ T₂ 0 0` factors
as `localBlockIdemp hKL B * localBlockResidual hKL T₁ T₂ B C D` and lies in `idempotentPow 2`. -/
theorem blockOp_upper_mem_idempotentPow_two_of_localBlockResidual (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {C : K →L[ℂ] L} {D : L →L[ℂ] L}
    (hS : IsIdempotentElem (localBlockResidual hKL T₁ T₂ B C D)) :
    blockOp hKL T₁ T₂ 0 0 = localBlockIdemp hKL B * localBlockResidual hKL T₁ T₂ B C D ∧
      blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 :=
  ⟨(localBlockIdemp_mul_localBlockResidual hKL T₁ T₂ B C D).symm,
    mem_idempotentPow_two_iff.mpr ⟨localBlockIdemp hKL B, localBlockResidual hKL T₁ T₂ B C D,
      isIdempotentElem_localBlockIdemp hKL B, hS,
      localBlockIdemp_mul_localBlockResidual hKL T₁ T₂ B C D⟩⟩

/-- In any local block representation `IsLocalBlockRep T K L`, `T` is an idempotent with range `K`
if and only if `block11 h.isTopCompl T = .id ℂ K`. -/
theorem IsLocalBlockRep.mem_idempotentsWithRange_iff_block11_eq_id {T : X →L[ℂ] X}
    (h : IsLocalBlockRep T K L) :
    T ∈ idempotentsWithRange K ↔ block11 h.isTopCompl T = .id ℂ K := by
  rw [mem_idempotentsWithRange_iff_blocks h.isTopCompl T, h.block21_eq_zero, h.block22_eq_zero]
  simp

/-- Sufficiency of an idempotent residual operator `localBlockResidual` for a local block
representation `IsLocalBlockRep T K L` to express `T` as a product of two idempotents. -/
theorem IsLocalBlockRep.mem_idempotentPow_two_of_localBlockResidual {T : X →L[ℂ] X}
    (h : IsLocalBlockRep T K L) {B : L →L[ℂ] K} {C : K →L[ℂ] L} {D : L →L[ℂ] L}
    (hS : IsIdempotentElem
      (localBlockResidual h.isTopCompl (block11 h.isTopCompl T) (block12 h.isTopCompl T) B C D)) :
    T = localBlockIdemp h.isTopCompl B *
        localBlockResidual h.isTopCompl (block11 h.isTopCompl T) (block12 h.isTopCompl T) B C D ∧
      T ∈ idempotentPow (X →L[ℂ] X) 2 := by
  obtain ⟨heq, hmem⟩ := blockOp_upper_mem_idempotentPow_two_of_localBlockResidual h.isTopCompl hS
  exact ⟨h.eq_blockOp.trans heq, h.eq_blockOp.symm ▸ hmem⟩

end Theorem45Alpha

/-! ### 2. Necessity for Non-Idempotent Products and Idempotent Counterexample (Theorem 4.5(β)) -/

section Theorem45Beta

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Sharp converse for products of two idempotents: if `T ≠ 0` has a nonzero left annihilator,
belongs to `idempotentPow (X →L[ℂ] X) 2`, and is not itself idempotent, then `T` admits a local
block representation `X = K ⊕ L` (with `K = range Q`, `L = ker Q`, `B = 0` for any factorization
`T = Q * Q'`) such that `block11 h.isTopCompl T ≠ .id ℂ K` and the residual operator is
idempotent. -/
theorem exists_isLocalBlockRep_localBlockResidual_of_mem_idempotentPow_two {T : X →L[ℂ] X}
    (hT0 : T ≠ 0) (hleft : HasNonzeroLeftAnnihilator T)
    (hT2 : T ∈ idempotentPow (X →L[ℂ] X) 2) (hnot : ¬ IsIdempotentElem T) :
    ∃ (K L : Submodule ℂ X) (h : IsLocalBlockRep T K L)
      (B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L),
      B = 0 ∧ (C, D) ≠ (0, 0) ∧ block11 h.isTopCompl T ≠ .id ℂ K ∧
        IsIdempotentElem (localBlockResidual h.isTopCompl
          (block11 h.isTopCompl T) (block12 h.isTopCompl T) B C D) := by
  obtain ⟨Q, Q', hQ, hQ', hQQ'⟩ := mem_idempotentPow_two_iff.mp hT2
  let K := LinearMap.range (Q : X →ₗ[ℂ] X); let L := LinearMap.ker (Q : X →ₗ[ℂ] X)
  have hKL : K.IsTopCompl L := hQ.isTopCompl
  have hK_bot : K ≠ ⊥ := fun hbot => by
    have hQ0 : Q = 0 := ContinuousLinearMap.ext fun x => (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨x, rfl⟩)
    exact hT0 (by rw [← hQQ', hQ0, zero_mul])
  have hK_top : K ≠ ⊤ := fun htop => by
    have hQ1 : Q = 1 := ContinuousLinearMap.ext fun x => by
      rcases (show x ∈ K by rw [htop]; trivial) with ⟨y, rfl⟩; exact DFunLike.congr_fun hQ y
    exact hnot (by rw [← hQQ', hQ1, one_mul]; exact hQ')
  have hcl_le : (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure ≤ K :=
    Submodule.topologicalClosure_minimal _
      (by rintro _ ⟨x, rfl⟩; rw [← hQQ']; exact ⟨Q' x, rfl⟩) hKL.isClosed
  have hrep : IsLocalBlockRep T K L :=
    isLocalBlockRep_iff.mpr
      ⟨hT0, hleft, isProperTopCompl_iff_left_proper.mpr ⟨hK_bot, hK_top, hKL⟩, hcl_le⟩
  have hQ_eq : Q = localBlockIdemp hrep.isTopCompl 0 := by
    refine ext_blocks hrep.isTopCompl ?_ ?_ ?_ ?_
    · apply ContinuousLinearMap.ext; intro k; rcases k.2 with ⟨x, hx⟩
      have hQk : Q (k : X) = (k : X) := by rw [← hx]; exact DFunLike.congr_fun hQ x
      rw [block11_apply, hQk, Submodule.projectionOntoL_apply_left hKL k, block11_localBlockIdemp]
      rfl
    · ext l; have hQl : Q l = 0 := l.2; simp [hQl]
    · ext k; rcases k.2 with ⟨x, hx⟩
      have hQk : Q (k : X) = (k : X) := by rw [← hx]; exact DFunLike.congr_fun hQ x
      simp [hQk, Submodule.projectionOntoL_apply_right hKL.symm k]
    · ext l; have hQl : Q l = 0 := l.2; simp [hQl]
  have hmul : localBlockIdemp hrep.isTopCompl 0 * Q' =
      blockOp hrep.isTopCompl (block11 hrep.isTopCompl T) (block12 hrep.isTopCompl T) 0 0 := by
    rw [← hQ_eq, hQQ', ← hrep.eq_blockOp]
  obtain ⟨C, D, hQ'_eq⟩ :=
    (localBlockIdemp_mul_eq_upper_iff_exists_localBlockResidual hrep.isTopCompl
      (block11 hrep.isTopCompl T) (block12 hrep.isTopCompl T) 0 Q').mp hmul
  have hT1_ne : block11 hrep.isTopCompl T ≠ .id ℂ K := fun h1 =>
    hnot
      (mem_idempotentsWithRange_iff.mp (hrep.mem_idempotentsWithRange_iff_block11_eq_id.mpr h1)).1
  have hCD_ne : (C, D) ≠ (0, 0) := fun h00 => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h00
    rw [localBlockResidual_zero_zero, ← hrep.eq_blockOp] at hQ'_eq; exact hnot (hQ'_eq ▸ hQ')
  exact ⟨K, L, hrep, 0, C, D, rfl, hCD_ne, hT1_ne, hQ'_eq ▸ hQ'⟩

/-- Unconstrained converse for products of two idempotents: every operator
`T ∈ idempotentPow (X →L[ℂ] X) 2` with `T ≠ 0`, `T ≠ 1`, and a nonzero left annihilator admits a
local block representation `X = K ⊕ L` with `B = 0` whose residual operator `localBlockResidual`
is idempotent (dropping `block11 h.isTopCompl T ≠ .id ℂ K` and `(C, D) ≠ (0, 0)` when `T` is
itself idempotent). -/
theorem exists_isLocalBlockRep_localBlockResidual_of_mem_idempotentPow_two_any {T : X →L[ℂ] X}
    (hT0 : T ≠ 0) (hT1 : T ≠ 1) (hleft : HasNonzeroLeftAnnihilator T)
    (hT2 : T ∈ idempotentPow (X →L[ℂ] X) 2) :
    ∃ (K L : Submodule ℂ X) (h : IsLocalBlockRep T K L)
      (B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L),
      B = 0 ∧ IsIdempotentElem (localBlockResidual h.isTopCompl
        (block11 h.isTopCompl T) (block12 h.isTopCompl T) B C D) := by
  by_cases hnot : IsIdempotentElem T
  · let K := LinearMap.range (T : X →ₗ[ℂ] X)
    let L := LinearMap.ker (T : X →ₗ[ℂ] X)
    have hKL : K.IsTopCompl L := hnot.isTopCompl
    have hK_bot : K ≠ ⊥ := fun hbot =>
      hT0 (ContinuousLinearMap.ext fun x => (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨x, rfl⟩))
    have hK_top : K ≠ ⊤ := fun htop => hT1 <| ContinuousLinearMap.ext fun x => by
      rcases (show x ∈ K by rw [htop]; trivial) with ⟨y, rfl⟩
      exact DFunLike.congr_fun hnot y
    have hrep : IsLocalBlockRep T K L :=
      isLocalBlockRep_iff.mpr ⟨hT0, hleft,
        isProperTopCompl_iff_left_proper.mpr ⟨hK_bot, hK_top, hKL⟩,
        Submodule.topologicalClosure_minimal _ le_rfl hKL.isClosed⟩
    refine ⟨K, L, hrep, 0, 0, 0, rfl, ?_⟩
    rw [localBlockResidual_zero_zero, ← hrep.eq_blockOp]
    exact hnot
  · obtain ⟨K, L, h, B, C, D, hB, -, -, hres⟩ :=
      exists_isLocalBlockRep_localBlockResidual_of_mem_idempotentPow_two hT0 hleft hT2 hnot
    exact ⟨K, L, h, B, C, D, hB, hres⟩

/-- Exact characterization of the index-`2` stratum `idempotentIndexStratum (X →L[ℂ] X) 2` in
terms of local block representations with an idempotent residual operator. -/
theorem mem_idempotentIndexStratum_two_iff_exists_localBlockResidual {T : X →L[ℂ] X} :
    T ∈ idempotentIndexStratum (X →L[ℂ] X) 2 ↔
      ¬ IsIdempotentElem T ∧
        ∃ (K L : Submodule ℂ X) (h : IsLocalBlockRep T K L)
          (B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L),
          block11 h.isTopCompl T ≠ .id ℂ K ∧
            IsIdempotentElem (localBlockResidual h.isTopCompl
              (block11 h.isTopCompl T) (block12 h.isTopCompl T) B C D) := by
  constructor
  · intro hS2
    have hidx : idempotentIndex T = 2 := (mem_idempotentIndexStratum_iff.mp hS2).2
    have hnot : ¬ IsIdempotentElem T := two_le_idempotentIndex_iff.mp (by rw [hidx])
    have hT2 : T ∈ idempotentPow (X →L[ℂ] X) 2 := idempotentIndexStratum_subset_idempotentPow 2 hS2
    have hT0 : T ≠ 0 := fun h0 => hnot (h0 ▸ IsIdempotentElem.zero)
    obtain ⟨Q, Q', hQ, hQ', hQQ'⟩ := mem_idempotentPow_two_iff.mp hT2
    have hleft : HasNonzeroLeftAnnihilator T :=
      hasNonzeroLeftAnnihilator_iff.mpr ⟨1 - Q,
        fun h1Q => hnot (by rw [← hQQ', (sub_eq_zero.mp h1Q).symm, one_mul]; exact hQ'),
        by rw [← hQQ', ← mul_assoc, sub_mul, one_mul, hQ.eq, sub_self, zero_mul]⟩
    obtain ⟨K, L, h, B, C, D, -, -, hT1, hres⟩ :=
      exists_isLocalBlockRep_localBlockResidual_of_mem_idempotentPow_two hT0 hleft hT2 hnot
    exact ⟨hnot, K, L, h, B, C, D, hT1, hres⟩
  · rintro ⟨hnot, K, L, h, B, C, D, -, hres⟩
    exact mem_idempotentIndexStratum_iff.mpr ⟨by decide, le_antisymm
      (idempotentIndex_le_of_mem_idempotentPow (by decide : 1 ≤ 2)
        (h.mem_idempotentPow_two_of_localBlockResidual hres).2)
      (two_le_idempotentIndex_iff.mpr hnot)⟩

/-- Counterexample on $\mathbb{C}^2$ showing that a non-trivial idempotent
`T = coordZeroProj ∈ idempotentPow 2` satisfies `T ≠ 0`, `T ≠ 1`, and has nonzero left and right
annihilators, yet every local block representation `IsLocalBlockRep T K L` forces
`block11 h.isTopCompl T = .id ℂ K`. -/
theorem coordZeroProj_counterexample_localBlockRep_block11_ne_id :
    let H := EuclideanSpace ℂ (Fin 2)
    2 ≤ topDim ℂ H ∧ coordZeroProj ≠ 0 ∧ coordZeroProj ≠ 1 ∧
      HasNonzeroLeftAnnihilator coordZeroProj ∧ HasNonzeroRightAnnihilator coordZeroProj ∧
      coordZeroProj ∈ idempotentPow (H →L[ℂ] H) 2 ∧
      ¬ ∃ (K L : Submodule ℂ H) (h : IsLocalBlockRep coordZeroProj K L),
          block11 h.isTopCompl coordZeroProj ≠ .id ℂ K := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have hidem : IsIdempotentElem coordZeroProj := by ext v i; fin_cases i <;> simp
  have hne0 : coordZeroProj ≠ 0 := fun h0 => by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) (DFunLike.congr_fun h0 e₀)
    simp [e₀] at h
  have hne1 : coordZeroProj ≠ 1 := fun h1 => by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) (DFunLike.congr_fun h1 e₁)
    simp [e₁] at h
  have h1sub : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - coordZeroProj ≠ 0 :=
    sub_ne_zero.mpr hne1.symm
  refine ⟨two_le_topDim_euclideanSpace_fin_two, hne0, hne1,
    hasNonzeroLeftAnnihilator_iff.mpr
      ⟨1 - coordZeroProj, h1sub, by rw [sub_mul, one_mul, hidem.eq, sub_self]⟩,
    hasNonzeroRightAnnihilator_iff.mpr
      ⟨1 - coordZeroProj, h1sub, by rw [mul_sub, mul_one, hidem.eq, sub_self]⟩,
    mem_idempotentPow_two_iff.mpr ⟨coordZeroProj, coordZeroProj, hidem, hidem, hidem.eq⟩, ?_⟩
  rintro ⟨K, L, h, hT1_ne⟩
  apply hT1_ne
  rw [← h.mem_idempotentsWithRange_iff_block11_eq_id, mem_idempotentsWithRange_iff]
  refine ⟨hidem, le_antisymm h.range_le fun w hwK => ?_⟩
  have he₀K : e₀ ∈ K := h.range_le ⟨e₀, by ext i; fin_cases i <;> simp [e₀]⟩
  have hw1 : w 1 = 0 := by
    by_contra hw1_ne
    apply h.isProperTopCompl.ne_top_left
    rw [eq_top_iff]; intro x _
    have he₁K : e₁ ∈ K := by
      have hmem : (w 1)⁻¹ • (w - w 0 • e₀) ∈ K :=
        Submodule.smul_mem K (w 1)⁻¹ (Submodule.sub_mem K hwK (Submodule.smul_mem K (w 0) he₀K))
      have heq : (w 1)⁻¹ • (w - w 0 • e₀) = e₁ := by
        ext i; fin_cases i
        · change (w 1)⁻¹ * (w 0 - w 0 * e₀ 0) = e₁ 0; simp [e₀, e₁]
        · change (w 1)⁻¹ * (w 1 - w 0 * e₀ 1) = e₁ 1; simp [e₀, e₁, inv_mul_cancel₀ hw1_ne]
      rwa [heq] at hmem
    have hx : x 0 • e₀ + x 1 • e₁ = x := by
      ext i; fin_cases i
      · change x 0 * e₀ 0 + x 1 * e₁ 0 = x 0; simp [e₀, e₁]
      · change x 0 * e₀ 1 + x 1 * e₁ 1 = x 1; simp [e₀, e₁]
    exact hx ▸ Submodule.add_mem K (Submodule.smul_mem K (x 0) he₀K)
      (Submodule.smul_mem K (x 1) he₁K)
  exact ⟨w, by ext i; fin_cases i <;> simp [hw1]⟩

end Theorem45Beta

/-! ### 3. Difference Identities and Four-Equation Systems (Corollary 4.6 & Remark 4.7) -/

section Corollary46AndRemark47

variable {K L : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L]

/-- Exact algebraic difference between the left-hand sides of `residualEq5` and `residualEq1`,
factored through `B` and `residualEq3`. -/
theorem residualEq5_sub_residualEq1_eq_comp
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    (T₁ ∘L (T₁ - B ∘L C) + T₂ ∘L C - T₁) -
        ((T₁ - B ∘L C) ∘L (T₁ - B ∘L C) + (T₂ - B ∘L D) ∘L C - (T₁ - B ∘L C)) =
      B ∘L (C ∘L (T₁ - B ∘L C) + D ∘L C - C) := by
  ext k; simp only [sub_apply, add_apply, comp_apply, map_sub, map_add]; abel

/-- Exact algebraic difference between the left-hand sides of `residualEq6` and `residualEq2`,
factored through `B` and `residualEq4`. -/
theorem residualEq6_sub_residualEq2_eq_comp
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    (T₁ ∘L (T₂ - B ∘L D) + T₂ ∘L D - T₂) -
        ((T₁ - B ∘L C) ∘L (T₂ - B ∘L D) + (T₂ - B ∘L D) ∘L D - (T₂ - B ∘L D)) =
      B ∘L (C ∘L (T₂ - B ∘L D) + D ∘L D - D) := by
  ext l; simp only [sub_apply, add_apply, comp_apply, map_sub, map_add]; abel

/-- Under `residualEq3`, `residualEq1` and `residualEq5` are equivalent. -/
theorem residualEq1_iff_residualEq5_of_residualEq3
    {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {C : K →L[ℂ] L} {D : L →L[ℂ] L}
    (h3 : residualEq3 T₁ B C D) :
    residualEq1 T₁ T₂ B C D ↔ residualEq5 T₁ T₂ B C := by
  have hdiff := residualEq5_sub_residualEq1_eq_comp T₁ T₂ B C D
  rw [sub_eq_zero.mpr (residualEq3_iff.mp h3), comp_zero, sub_eq_zero] at hdiff
  rw [residualEq1_iff, residualEq5_iff, ← sub_eq_zero (b := T₁ - B ∘L C),
    ← sub_eq_zero (b := T₁), hdiff]

/-- Under `residualEq4`, `residualEq2` and `residualEq6` are equivalent. -/
theorem residualEq2_iff_residualEq6_of_residualEq4
    {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K} {C : K →L[ℂ] L} {D : L →L[ℂ] L}
    (h4 : residualEq4 T₂ B C D) :
    residualEq2 T₁ T₂ B C D ↔ residualEq6 T₁ T₂ B D := by
  have hdiff := residualEq6_sub_residualEq2_eq_comp T₁ T₂ B C D
  rw [sub_eq_zero.mpr (residualEq4_iff.mp h4), comp_zero, sub_eq_zero] at hdiff
  rw [residualEq2_iff, residualEq6_iff, ← sub_eq_zero (b := T₂ - B ∘L D),
    ← sub_eq_zero (b := T₂), hdiff]

end Corollary46AndRemark47

section Corollary46Block

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}

/-- Equivalence between `IsIdempotentElem (localBlockResidual hKL T₁ T₂ B C D)` and all six
four-equation systems obtained by pairing the lower-row equations with either upper-left or
stabilizer equations and either upper-right or stabilizer equations (unprimed and primed). -/
theorem localBlockResidual_four_eq_systems_tfae (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    List.TFAE
      [IsIdempotentElem (localBlockResidual hKL T₁ T₂ B C D),
       residualEq3 T₁ B C D ∧ residualEq4 T₂ B C D ∧
         residualEq5 T₁ T₂ B C ∧ residualEq6 T₁ T₂ B D,
       residualEq3 T₁ B C D ∧ residualEq4 T₂ B C D ∧
         residualEq1 T₁ T₂ B C D ∧ residualEq6 T₁ T₂ B D,
       residualEq3 T₁ B C D ∧ residualEq4 T₂ B C D ∧
         residualEq2 T₁ T₂ B C D ∧ residualEq5 T₁ T₂ B C,
       residualPrimeEq3 T₁ B C D ∧ residualPrimeEq4 T₂ B C D ∧
         residualPrimeEq5 T₁ T₂ B C ∧ residualPrimeEq6 T₁ T₂ B D,
       residualPrimeEq3 T₁ B C D ∧ residualPrimeEq4 T₂ B C D ∧
         residualPrimeEq1 T₁ T₂ B C D ∧ residualPrimeEq6 T₁ T₂ B D,
       residualPrimeEq3 T₁ B C D ∧ residualPrimeEq4 T₂ B C D ∧
         residualPrimeEq2 T₁ T₂ B C D ∧ residualPrimeEq5 T₁ T₂ B C] := by
  have hidem := isIdempotentElem_localBlockResidual_iff hKL T₁ T₂ B C D
  have hp1 := residualEq1_iff_residualPrimeEq1 T₁ T₂ B C D
  have hp2 := residualEq2_iff_residualPrimeEq2 T₁ T₂ B C D
  have hp3 := residualEq3_iff_residualPrimeEq3 T₁ B C D
  have hp4 := residualEq4_iff_residualPrimeEq4 T₂ B C D
  have hp5 := residualEq5_iff_residualPrimeEq5 T₁ T₂ B C
  have hp6 := residualEq6_iff_residualPrimeEq6 T₁ T₂ B D
  tfae_have 1 → 2 := fun h =>
    let ⟨e1, e2, e3, e4⟩ := hidem.mp h
    ⟨e3, e4, (residualEq1_iff_residualEq5_of_residualEq3 e3).mp e1,
      (residualEq2_iff_residualEq6_of_residualEq4 e4).mp e2⟩
  tfae_have 2 → 3 := fun ⟨e3, e4, e5, e6⟩ =>
    ⟨e3, e4, (residualEq1_iff_residualEq5_of_residualEq3 e3).mpr e5, e6⟩
  tfae_have 3 → 4 := fun ⟨e3, e4, e1, e6⟩ =>
    ⟨e3, e4, (residualEq2_iff_residualEq6_of_residualEq4 e4).mpr e6,
      (residualEq1_iff_residualEq5_of_residualEq3 e3).mp e1⟩
  tfae_have 4 → 5 := fun ⟨e3, e4, e2, e5⟩ =>
    ⟨hp3.mp e3, hp4.mp e4, hp5.mp e5,
      hp6.mp ((residualEq2_iff_residualEq6_of_residualEq4 e4).mp e2)⟩
  tfae_have 5 → 6 := fun ⟨p3, p4, p5, p6⟩ =>
    ⟨p3, p4, hp1.mp ((residualEq1_iff_residualEq5_of_residualEq3 (hp3.mpr p3)).mpr (hp5.mpr p5)),
      p6⟩
  tfae_have 6 → 7 := fun ⟨p3, p4, p1, p6⟩ =>
    ⟨p3, p4, hp2.mp ((residualEq2_iff_residualEq6_of_residualEq4 (hp4.mpr p4)).mpr (hp6.mpr p6)),
      hp5.mp ((residualEq1_iff_residualEq5_of_residualEq3 (hp3.mpr p3)).mp (hp1.mpr p1))⟩
  tfae_have 7 → 1 := fun ⟨p3, p4, p2, p5⟩ =>
    let e3 := hp3.mpr p3
    hidem.mpr ⟨(residualEq1_iff_residualEq5_of_residualEq3 e3).mpr (hp5.mpr p5),
      hp2.mpr p2, e3, hp4.mpr p4⟩
  tfae_finish

/-- The residual operator `localBlockResidual hKL T₁ T₂ B C D` coincides with the original
upper-row operator `blockOp hKL T₁ T₂ 0 0` if and only if `C = 0` and `D = 0`. -/
theorem localBlockResidual_eq_upper_iff (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    localBlockResidual hKL T₁ T₂ B C D = blockOp hKL T₁ T₂ 0 0 ↔ C = 0 ∧ D = 0 :=
  ⟨fun heq => ⟨by simpa using congrArg (block21 hKL) heq,
    by simpa using congrArg (block22 hKL) heq⟩,
   fun ⟨hC, hD⟩ => by subst hC hD; exact localBlockResidual_zero_zero hKL T₁ T₂ B⟩

/-- When `T₁ = T₂ ∘L C`, choosing `B = T₂` and `D = .id ℂ L` yields the idempotent residual
operator `blockOp hKL 0 0 C (.id ℂ L)` and factors `blockOp hKL T₁ T₂ 0 0` as a product of two
idempotents. -/
theorem localBlockResidual_self_id_of_eq_comp (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K} {C : K →L[ℂ] L} (hT₁ : T₁ = T₂ ∘L C) :
    localBlockResidual hKL T₁ T₂ T₂ C (.id ℂ L) = blockOp hKL 0 0 C (.id ℂ L) ∧
      IsIdempotentElem (localBlockResidual hKL T₁ T₂ T₂ C (.id ℂ L)) ∧
      blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 := by
  have hres : localBlockResidual hKL T₁ T₂ T₂ C (.id ℂ L) = blockOp hKL 0 0 C (.id ℂ L) := by
    rw [localBlockResidual_def, hT₁, sub_self, comp_id, sub_self]
  have hidem : IsIdempotentElem (localBlockResidual hKL T₁ T₂ T₂ C (.id ℂ L)) := by
    rw [hres, blockOp_isIdempotentElem_iff]; simp
  exact ⟨hres, hidem, (blockOp_upper_mem_idempotentPow_two_of_localBlockResidual hKL hidem).2⟩

end Corollary46Block

/-! ### 4. Consistency Conditions and Unit-Corner Reduction (Remark 4.9) -/

section Remark49

/-- For continuous linear maps `A` and `B`, `range A ≤ ker B` holds if and only if `B ∘L A = 0`. -/
theorem range_le_ker_iff_comp_eq_zero {G₁ G₂ G₃ : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]
    [NormedAddCommGroup G₃] [NormedSpace ℂ G₃]
    (A : G₁ →L[ℂ] G₂) (B : G₂ →L[ℂ] G₃) :
    LinearMap.range (A : G₁ →ₗ[ℂ] G₂) ≤ LinearMap.ker (B : G₂ →ₗ[ℂ] G₃) ↔ B ∘L A = 0 :=
  ⟨fun h => ContinuousLinearMap.ext fun x => h ⟨x, rfl⟩,
   fun h => by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x⟩

/-- If `ker B = ⊥` and `range A ≤ ker B`, then `A = 0`. -/
theorem eq_zero_of_range_le_ker_of_ker_eq_bot {G₁ G₂ G₃ : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]
    [NormedAddCommGroup G₃] [NormedSpace ℂ G₃]
    {A : G₁ →L[ℂ] G₂} {B : G₂ →L[ℂ] G₃}
    (hker : LinearMap.ker (B : G₂ →ₗ[ℂ] G₃) = ⊥)
    (hrange : LinearMap.range (A : G₁ →ₗ[ℂ] G₂) ≤ LinearMap.ker (B : G₂ →ₗ[ℂ] G₃)) :
    A = 0 :=
  ContinuousLinearMap.ext fun x => (Submodule.mem_bot ℂ).mp (hker ▸ hrange ⟨x, rfl⟩)

variable {K L : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L]

/-- First consistency condition `C ∘L (T₁ - T₂ ∘L C) = 0`. -/
def consistencyC1 (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) (C : K →L[ℂ] L) : Prop :=
  C ∘L (T₁ - T₂ ∘L C) = 0

theorem consistencyC1_def (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) (C : K →L[ℂ] L) :
    consistencyC1 T₁ T₂ C = (C ∘L (T₁ - T₂ ∘L C) = 0) := by rfl

@[simp, grind =] theorem consistencyC1_iff {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K} {C : K →L[ℂ] L} :
    consistencyC1 T₁ T₂ C ↔ C ∘L (T₁ - T₂ ∘L C) = 0 := by rfl

/-- Second consistency condition `(.id ℂ K - T₁) ∘L (T₁ - T₂ ∘L C) = 0`. -/
def consistencyC2 (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) (C : K →L[ℂ] L) : Prop :=
  (.id ℂ K - T₁) ∘L (T₁ - T₂ ∘L C) = 0

theorem consistencyC2_def (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) (C : K →L[ℂ] L) :
    consistencyC2 T₁ T₂ C = ((.id ℂ K - T₁) ∘L (T₁ - T₂ ∘L C) = 0) := by rfl

@[simp, grind =] theorem consistencyC2_iff {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K} {C : K →L[ℂ] L} :
    consistencyC2 T₁ T₂ C ↔ (.id ℂ K - T₁) ∘L (T₁ - T₂ ∘L C) = 0 := by rfl

/-- Equivalent fixed-point form `T₁ ∘L (T₁ - T₂ ∘L C) = T₁ - T₂ ∘L C` of `consistencyC2`. -/
theorem consistencyC2_iff_comp_eq {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K} {C : K →L[ℂ] L} :
    consistencyC2 T₁ T₂ C ↔ T₁ ∘L (T₁ - T₂ ∘L C) = T₁ - T₂ ∘L C := by
  rw [consistencyC2_iff, sub_comp, id_comp, sub_eq_zero, eq_comm]

/-- Specialization of the six prime residual equations to `D = .id ℂ L` and `B = T₂ - V`, with
`W = T₁ - T₂ ∘L C` and `U = W + V ∘L C`. -/
theorem residualPrimeEq_sub_id_iff (T₁ : K →L[ℂ] K) (T₂ V : L →L[ℂ] K) (C : K →L[ℂ] L) :
    let W := T₁ - T₂ ∘L C; let U := W + V ∘L C
    (residualPrimeEq1 T₁ T₂ (T₂ - V) C (.id ℂ L) ↔ V ∘L C = U ∘L (.id ℂ K - U)) ∧
      (residualPrimeEq2 T₁ T₂ (T₂ - V) C (.id ℂ L) ↔ W ∘L V + V ∘L C ∘L V = 0) ∧
      (residualPrimeEq3 T₁ (T₂ - V) C (.id ℂ L) ↔ C ∘L W + C ∘L V ∘L C = 0) ∧
      (residualPrimeEq4 T₂ (T₂ - V) C (.id ℂ L) ↔ C ∘L V = 0) ∧
      (residualPrimeEq5 T₁ T₂ (T₂ - V) C ↔ T₁ ∘L W + T₁ ∘L V ∘L C = W) ∧
      (residualPrimeEq6 T₁ T₂ (T₂ - V) (.id ℂ L) ↔ T₁ ∘L V = 0) := by
  intro W U
  have hV : T₂ - (T₂ - V) ∘L .id ℂ L = V := by rw [comp_id, sub_sub_cancel]
  have hU : T₁ - (T₂ - V) ∘L C = U := by
    change T₁ - (T₂ - V) ∘L C = (T₁ - T₂ ∘L C) + V ∘L C
    rw [sub_comp, sub_sub_eq_add_sub, add_sub_right_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [residualPrimeEq1_iff, hV, hU, id_sub_comp_self_eq_self_comp_id_sub]
  · rw [residualPrimeEq2_iff, hV, hU, sub_self, comp_zero]
    change (W + V ∘L C) ∘L V = 0 ↔ W ∘L V + V ∘L C ∘L V = 0; rw [add_comp, comp_assoc]
  · rw [residualPrimeEq3_iff, hU, sub_self, zero_comp]
    change C ∘L (W + V ∘L C) = 0 ↔ C ∘L W + C ∘L V ∘L C = 0; rw [comp_add]
  · rw [residualPrimeEq4_iff, hV, sub_self, comp_zero]
  · rw [residualPrimeEq5_iff, hU, comp_sub, comp_id]
    change T₂ ∘L C = T₁ - T₁ ∘L (W + V ∘L C) ↔ T₁ ∘L W + T₁ ∘L V ∘L C = T₁ - T₂ ∘L C
    rw [comp_add, eq_sub_iff_add_eq, add_comm (T₂ ∘L C), ← eq_sub_iff_add_eq]
  · rw [residualPrimeEq6_iff, hV, sub_self, comp_zero]

/-- Reduction of the lower-row prime pair at `(T₂ - V, C, .id ℂ L)` to `consistencyC1 T₁ T₂ C` and
`C ∘L V = 0`. -/
theorem residualPrimeEq3_and_4_sub_id_iff (T₁ : K →L[ℂ] K) (T₂ V : L →L[ℂ] K) (C : K →L[ℂ] L) :
    (residualPrimeEq3 T₁ (T₂ - V) C (.id ℂ L) ∧ residualPrimeEq4 T₂ (T₂ - V) C (.id ℂ L)) ↔
      consistencyC1 T₁ T₂ C ∧ C ∘L V = 0 := by
  obtain ⟨-, -, h3, h4, -, -⟩ := residualPrimeEq_sub_id_iff T₁ T₂ V C
  rw [h3, h4, consistencyC1_iff]
  exact ⟨fun ⟨hCW, hCV⟩ => ⟨by rwa [← comp_assoc, hCV, zero_comp, add_zero] at hCW, hCV⟩,
    fun ⟨hCW, hCV⟩ => ⟨by rw [← comp_assoc, hCV, zero_comp, add_zero, hCW], hCV⟩⟩

/-- Reduction of the stabilizer prime pair at `(T₂ - V, C, .id ℂ L)` to `consistencyC2 T₁ T₂ C` and
`T₁ ∘L V = 0`. -/
theorem residualPrimeEq5_and_6_sub_id_iff (T₁ : K →L[ℂ] K) (T₂ V : L →L[ℂ] K) (C : K →L[ℂ] L) :
    (residualPrimeEq5 T₁ T₂ (T₂ - V) C ∧ residualPrimeEq6 T₁ T₂ (T₂ - V) (.id ℂ L)) ↔
      consistencyC2 T₁ T₂ C ∧ T₁ ∘L V = 0 := by
  obtain ⟨-, -, -, -, h5, h6⟩ := residualPrimeEq_sub_id_iff T₁ T₂ V C
  rw [h5, h6, consistencyC2_iff_comp_eq]
  exact ⟨fun ⟨hTW, hTV⟩ => ⟨by rwa [← comp_assoc, hTV, zero_comp, add_zero] at hTW, hTV⟩,
    fun ⟨hTW, hTV⟩ => ⟨by rw [← comp_assoc, hTV, zero_comp, add_zero, hTW], hTV⟩⟩

/-- Both consistency conditions hold whenever `T₁ - T₂ ∘L C = 0`. -/
theorem consistency_of_sub_comp_eq_zero {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K} {C : K →L[ℂ] L}
    (hW : T₁ - T₂ ∘L C = 0) :
    consistencyC1 T₁ T₂ C ∧ consistencyC2 T₁ T₂ C := by
  rw [consistencyC1_iff, consistencyC2_iff, hW, comp_zero, comp_zero]; exact ⟨rfl, rfl⟩

/-- Both consistency conditions hold whenever `T₂ ∘L C = 0`, `C ∘L T₁ = 0`, and `T₁` is
idempotent. -/
theorem consistency_of_comp_eq_zero_of_isIdempotentElem {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K}
    {C : K →L[ℂ] L} (hT₂C : T₂ ∘L C = 0) (hCT₁ : C ∘L T₁ = 0) (hidem : IsIdempotentElem T₁) :
    consistencyC1 T₁ T₂ C ∧ consistencyC2 T₁ T₂ C := by
  have h1 : T₁ ∘L T₁ = T₁ := hidem
  rw [consistencyC1_iff, consistencyC2_iff_comp_eq, hT₂C, sub_zero]; exact ⟨hCT₁, h1⟩

/-- On Banach spaces `K` and `L` with `ker T₂` topologically complemented, `T₁ - T₂ ∘L C = 0` is
solvable in `C : K →L[ℂ] L` if and only if `range T₁ ≤ range T₂`; along any topological complement
`M` of `ker T₂`, there is a unique such `C` with `range C ≤ M`, satisfying `ker C = ker T₁`. -/
theorem exists_sub_comp_eq_zero_iff_range_le_of_closedComplemented_ker
    [CompleteSpace K] [CompleteSpace L] (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K)
    (hCompl : (LinearMap.ker (T₂ : L →ₗ[ℂ] K)).ClosedComplemented) :
    ((∃ C : K →L[ℂ] L, T₁ - T₂ ∘L C = 0) ↔
        LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤ LinearMap.range (T₂ : L →ₗ[ℂ] K)) ∧
      ∀ {M : Submodule ℂ L} (hM : (LinearMap.ker (T₂ : L →ₗ[ℂ] K)).IsTopCompl M),
        LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤ LinearMap.range (T₂ : L →ₗ[ℂ] K) →
        (∃! C : K →L[ℂ] L, T₁ - T₂ ∘L C = 0 ∧ LinearMap.range (C : K →ₗ[ℂ] L) ≤ M) ∧
          LinearMap.ker (banachRightFactorThru T₁ T₂ hM : K →ₗ[ℂ] L) =
            LinearMap.ker (T₁ : K →ₗ[ℂ] K) := by
  refine ⟨?_, fun {M} hM hR => ⟨?_, ker_banachRightFactorThru hM hR⟩⟩
  · simpa only [sub_eq_zero] using
      (range_le_iff_exists_comp_eq_of_closedComplemented_ker T₁ T₂ hCompl).symm
  · simpa only [sub_eq_zero] using existsUnique_comp_eq_and_range_le_compl hM hR

/-- For an idempotent endomorphism `T₁ : K →L[ℂ] K`, `ker T₁ = ⊥` holds if and only if
`T₁ = .id ℂ K`. -/
theorem ker_eq_bot_iff_eq_id_of_isIdempotentElem {T₁ : K →L[ℂ] K} (hidem : IsIdempotentElem T₁) :
    LinearMap.ker (T₁ : K →ₗ[ℂ] K) = ⊥ ↔ T₁ = .id ℂ K := by
  refine ⟨fun hker => ContinuousLinearMap.ext fun k => ?_, fun h => h ▸ LinearMap.ker_id⟩
  have hidem_k : T₁ (T₁ k) = T₁ k := DFunLike.congr_fun hidem k
  have hk : T₁ k - k ∈ LinearMap.ker (T₁ : K →ₗ[ℂ] K) := by
    change T₁ (T₁ k - k) = 0; rw [map_sub, hidem_k, sub_self]
  exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp (hker ▸ hk))

/-- Any idempotent endomorphism `T₁ : K →L[ℂ] K` distinct from `.id ℂ K` has a nontrivial
nullspace. -/
theorem ker_ne_bot_of_isIdempotentElem_of_ne_id {T₁ : K →L[ℂ] K}
    (hidem : IsIdempotentElem T₁) (hne : T₁ ≠ .id ℂ K) :
    LinearMap.ker (T₁ : K →ₗ[ℂ] K) ≠ ⊥ :=
  mt (ker_eq_bot_iff_eq_id_of_isIdempotentElem hidem).mp hne

end Remark49

section Remark49Block

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}

/-- Specialization of `localBlockResidual` to `B = T₂ - V` and `D = .id ℂ L`. -/
theorem localBlockResidual_sub_id_eq_blockOp (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ V : L →L[ℂ] K) (C : K →L[ℂ] L) :
    localBlockResidual hKL T₁ T₂ (T₂ - V) C (.id ℂ L) =
      blockOp hKL (T₁ - T₂ ∘L C + V ∘L C) V C (.id ℂ L) := by
  rw [localBlockResidual_def, comp_id, sub_sub_cancel, sub_comp, sub_sub_eq_add_sub,
    add_sub_right_comm]

/-- Exact characterization of idempotency of `blockOp hKL (T₁ - T₂ ∘L C + V ∘L C) V C (.id ℂ L)`
in terms of `consistencyC1`, `consistencyC2`, `C ∘L V = 0`, and `T₁ ∘L V = 0`. -/
theorem isIdempotentElem_localBlockResidual_sub_id_iff (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ V : L →L[ℂ] K) (C : K →L[ℂ] L) :
    IsIdempotentElem (blockOp hKL (T₁ - T₂ ∘L C + V ∘L C) V C (.id ℂ L)) ↔
      consistencyC1 T₁ T₂ C ∧ C ∘L V = 0 ∧ consistencyC2 T₁ T₂ C ∧ T₁ ∘L V = 0 := by
  rw [← localBlockResidual_sub_id_eq_blockOp hKL T₁ T₂ V C, isIdempotentElem_localBlockResidual_iff]
  have hp3 := residualEq3_iff_residualPrimeEq3 T₁ (T₂ - V) C (.id ℂ L)
  have hp4 := residualEq4_iff_residualPrimeEq4 T₂ (T₂ - V) C (.id ℂ L)
  have hp5 := residualEq5_iff_residualPrimeEq5 T₁ T₂ (T₂ - V) C
  have hp6 := residualEq6_iff_residualPrimeEq6 T₁ T₂ (T₂ - V) (.id ℂ L)
  have h34 := residualPrimeEq3_and_4_sub_id_iff T₁ T₂ V C
  have h56 := residualPrimeEq5_and_6_sub_id_iff T₁ T₂ V C
  constructor
  · rintro ⟨e1, e2, e3, e4⟩
    obtain ⟨c1, hCV⟩ := h34.mp ⟨hp3.mp e3, hp4.mp e4⟩
    obtain ⟨c2, hTV⟩ := h56.mp
      ⟨hp5.mp ((residualEq1_iff_residualEq5_of_residualEq3 e3).mp e1),
       hp6.mp ((residualEq2_iff_residualEq6_of_residualEq4 e4).mp e2)⟩
    exact ⟨c1, hCV, c2, hTV⟩
  · rintro ⟨c1, hCV, c2, hTV⟩
    obtain ⟨p3, p4⟩ := h34.mpr ⟨c1, hCV⟩; obtain ⟨p5, p6⟩ := h56.mpr ⟨c2, hTV⟩
    have e3 := hp3.mpr p3; have e4 := hp4.mpr p4
    exact ⟨(residualEq1_iff_residualEq5_of_residualEq3 e3).mpr (hp5.mpr p5),
      (residualEq2_iff_residualEq6_of_residualEq4 e4).mpr (hp6.mpr p6), e3, e4⟩

/-- Under `range V ≤ ker T₁`, `range V ≤ ker C`, `consistencyC1 T₁ T₂ C`, and
`consistencyC2 T₁ T₂ C`, `E₁ = localBlockIdemp hKL (T₂ - V)` and
`E₂ = blockOp hKL (T₁ - T₂ ∘L C + V ∘L C) V C (.id ℂ L)` are idempotents whose product equals
`blockOp hKL T₁ T₂ 0 0`. -/
theorem consistency_factorization_of_range_le_ker (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ V : L →L[ℂ] K} {C : K →L[ℂ] L}
    (hVT₁ : LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K))
    (hVC : LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (C : K →ₗ[ℂ] L))
    (hC1 : consistencyC1 T₁ T₂ C) (hC2 : consistencyC2 T₁ T₂ C) :
    let E₁ := localBlockIdemp hKL (T₂ - V)
    let E₂ := blockOp hKL (T₁ - T₂ ∘L C + V ∘L C) V C (.id ℂ L)
    IsIdempotentElem E₁ ∧ IsIdempotentElem E₂ ∧ E₁ * E₂ = blockOp hKL T₁ T₂ 0 0 := by
  intro E₁ E₂
  have hE₂ : E₂ = localBlockResidual hKL T₁ T₂ (T₂ - V) C (.id ℂ L) :=
    (localBlockResidual_sub_id_eq_blockOp hKL T₁ T₂ V C).symm
  have hidem₂ : IsIdempotentElem E₂ :=
    (isIdempotentElem_localBlockResidual_sub_id_iff hKL T₁ T₂ V C).mpr
      ⟨hC1, (range_le_ker_iff_comp_eq_zero V C).mp hVC,
        hC2, (range_le_ker_iff_comp_eq_zero V T₁).mp hVT₁⟩
  exact ⟨isIdempotentElem_localBlockIdemp hKL (T₂ - V), hidem₂,
    by rw [hE₂]; exact localBlockIdemp_mul_localBlockResidual hKL T₁ T₂ (T₂ - V) C (.id ℂ L)⟩

/-- Distinct choices of `V` yield distinct left and right idempotent factors in the consistency
factorization. -/
theorem consistency_factors_injective (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) (C : K →L[ℂ] L) :
    Function.Injective (fun V : L →L[ℂ] K => localBlockIdemp hKL (T₂ - V)) ∧
      Function.Injective
        (fun V : L →L[ℂ] K => blockOp hKL (T₁ - T₂ ∘L C + V ∘L C) V C (.id ℂ L)) :=
  ⟨fun _ _ h => by simpa using congrArg (block12 hKL) h,
   fun _ _ h => by simpa using congrArg (block12 hKL) h⟩

/-- When `range T₁ ≤ range T₂`, the topological dimension of the closure of
`range (blockOp hKL T₁ T₂ 0 0)` is at most `topDim ℂ L`. -/
theorem topDim_topologicalClosure_range_blockOp_upper_le_of_range_le (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K}
    (hrange : LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤ LinearMap.range (T₂ : L →ₗ[ℂ] K)) :
    topDim ℂ (LinearMap.range (blockOp hKL T₁ T₂ 0 0 : X →ₗ[ℂ] X)).topologicalClosure ≤
      topDim ℂ L := by
  have hsup : LinearMap.range (blockOp hKL T₁ T₂ 0 0 : X →ₗ[ℂ] X) =
      LinearMap.range (K.subtypeL ∘L T₂ : L →ₗ[ℂ] X) := by
    rw [range_blockOp_upper, sup_eq_right.mpr (Submodule.map_mono hrange)]; ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe, comp_apply]
    exact ⟨fun ⟨_, ⟨l, rfl⟩, hx⟩ => ⟨l, hx⟩, fun ⟨l, hx⟩ => ⟨T₂ l, ⟨l, rfl⟩, hx⟩⟩
  rw [hsup]; exact topDim_topologicalClosure_range_le (K.subtypeL ∘L T₂)

end Remark49Block

/-! ### 5. Uncountable Families of Idempotent Factorizations (Theorem 4.8) -/

section Theorem48

/-- On any complex normed spaces `K` and `L` with a nonzero vector in `L` and a nonzero submodule
`M` of `K`, Hahn–Banach yields an `ℝ`-indexed injective family of bounded operators `L →L[ℂ] K`
mapping into `M`, so `{V : L →L[ℂ] K | range V ≤ M}` is uncountable. -/
theorem uncountable_range_le_of_ne_bot {K L : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
    (hL : Nontrivial L) {M : Submodule ℂ K} (hM : M ≠ ⊥) :
    (∃ f : ℝ → L →L[ℂ] K, Function.Injective f ∧
        ∀ t : ℝ, LinearMap.range (f t : L →ₗ[ℂ] K) ≤ M) ∧
      Uncountable {V : L →L[ℂ] K | LinearMap.range (V : L →ₗ[ℂ] K) ≤ M} := by
  obtain ⟨l₀, hl₀⟩ := exists_ne (0 : L)
  obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  have hl₀_norm : ‖l₀‖ ≠ 0 := norm_ne_zero_iff.mpr hl₀
  obtain ⟨φ, -, hφl₀⟩ := exists_dual_vector ℂ l₀ hl₀_norm
  have hk_ne : φ l₀ • k₀ ≠ 0 :=
    smul_ne_zero (hφl₀ ▸ Complex.ofReal_ne_zero.mpr hl₀_norm) hk₀_ne
  let f : ℝ → L →L[ℂ] K := fun t => ((t : ℂ) • φ).smulRight k₀
  have hf_range : ∀ t : ℝ, LinearMap.range (f t : L →ₗ[ℂ] K) ≤ M := by
    rintro t _ ⟨l, rfl⟩; exact Submodule.smul_mem M (((t : ℂ) • φ) l) hk₀_mem
  have hf_inj : Function.Injective f := fun t₁ t₂ ht => by
    have hval : ((t₁ : ℂ) * φ l₀) • k₀ = ((t₂ : ℂ) * φ l₀) • k₀ := DFunLike.congr_fun ht l₀
    rw [← smul_smul, ← smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at hval
    exact Complex.ofReal_injective (sub_eq_zero.mp (hval.resolve_right hk_ne))
  have : Uncountable ℝ := uncountable_real
  let g : ℝ → {V : L →L[ℂ] K | LinearMap.range (V : L →ₗ[ℂ] K) ≤ M} := fun t => ⟨f t, hf_range t⟩
  exact ⟨⟨f, hf_inj, hf_range⟩,
    Function.Injective.uncountable (f := g) fun _ _ h => hf_inj (congrArg Subtype.val h)⟩

/-- Parametric Douglas-type factorization: given `C : K →L[ℂ] L` with `T₁ = T₂ ∘L C` and
`ker C = ker T₁`, every `V : L →L[ℂ] K` satisfying `range V ≤ ker T₁` gives idempotents
`E₁ = localBlockIdemp hKL (T₂ - V)` and `E₂ = blockOp hKL (V ∘L C) V C (.id ℂ L)` with
`E₁ * E₂ = blockOp hKL T₁ T₂ 0 0`. -/
theorem factorization_of_eq_comp_of_ker_eq {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {K L : Submodule ℂ X} (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ V : L →L[ℂ] K} {C : K →L[ℂ] L}
    (hT₁ : T₁ = T₂ ∘L C)
    (hkerC : LinearMap.ker (C : K →ₗ[ℂ] L) = LinearMap.ker (T₁ : K →ₗ[ℂ] K))
    (hV : LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K)) :
    IsIdempotentElem (localBlockIdemp hKL (T₂ - V)) ∧
      IsIdempotentElem (blockOp hKL (V ∘L C) V C (.id ℂ L)) ∧
      localBlockIdemp hKL (T₂ - V) * blockOp hKL (V ∘L C) V C (.id ℂ L) =
        blockOp hKL T₁ T₂ 0 0 := by
  have hW : T₁ - T₂ ∘L C = 0 := sub_eq_zero.mpr hT₁
  obtain ⟨hC1, hC2⟩ := consistency_of_sub_comp_eq_zero hW
  simpa only [hW, zero_add] using
    consistency_factorization_of_range_le_ker hKL hV (hkerC.symm ▸ hV) hC1 hC2

private lemma nontrivial_coe_of_ne_bot {X : Type u} [AddCommGroup X] [Module ℂ X]
    {L : Submodule ℂ X} (hL : L ≠ ⊥) : Nontrivial L := by
  obtain ⟨l, hl_mem, hl_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  exact ⟨⟨⟨l, hl_mem⟩, 0, fun h => hl_ne (congrArg Subtype.val h)⟩⟩

private lemma uncountable_subset_and_superset {α : Type*} (S₁ S₂ : Set α) (hsub : S₁ ⊆ S₂)
    {g : ℝ → α} (hg_mem : ∀ t, g t ∈ S₁) (hg_inj : Function.Injective g) :
    Uncountable S₁ ∧ Uncountable S₂ := by
  have : Uncountable ℝ := uncountable_real
  let φ₁ : ℝ → S₁ := fun t => ⟨g t, hg_mem t⟩
  let φ₂ : ℝ → S₂ := fun t => ⟨g t, hsub (hg_mem t)⟩
  exact ⟨Function.Injective.uncountable (f := φ₁) fun _ _ h => hg_inj (congrArg Subtype.val h),
    Function.Injective.uncountable (f := φ₂) fun _ _ h => hg_inj (congrArg Subtype.val h)⟩

/-- Banach-space complemented version of uncountable Douglas-type idempotent factorizations: on a
complex Banach space `X`, if `IsLocalBlockRep T K L` satisfies `ker T₁ ≠ ⊥` (which automatically
implies `T₁ ≠ .id ℂ K`), `range T₁ ≤ range T₂`, and `ClosedComplemented (ker T₂)`, then there
exists `C : K →L[ℂ] L` with `T₁ = T₂ ∘L C` and `ker C = ker T₁`, and both `{V | range V ≤ ker T₁}`
and the induced family of idempotent factorizations `(E₁, E₂)` of `T` are uncountable. -/
theorem uncountable_factorizations_of_range_le_of_closedComplemented_ker
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} {K L : Submodule ℂ X} (h : IsLocalBlockRep T K L)
    (hker : LinearMap.ker (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≠ ⊥)
    (hrange : LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≤
      LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K))
    (hCompl : (LinearMap.ker (block12 h.isTopCompl T : L →ₗ[ℂ] K)).ClosedComplemented) :
    let T₁ := block11 h.isTopCompl T; let T₂ := block12 h.isTopCompl T
    T₁ ≠ .id ℂ K ∧
      Uncountable {V : L →L[ℂ] K | LinearMap.range (V : L →ₗ[ℂ] K) ≤
        LinearMap.ker (T₁ : K →ₗ[ℂ] K)} ∧
      ∃ C : K →L[ℂ] L,
        T₁ = T₂ ∘L C ∧ LinearMap.ker (C : K →ₗ[ℂ] L) = LinearMap.ker (T₁ : K →ₗ[ℂ] K) ∧
          (∀ V : L →L[ℂ] K, LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K) →
            IsIdempotentElem (localBlockIdemp h.isTopCompl (T₂ - V)) ∧
              IsIdempotentElem (blockOp h.isTopCompl (V ∘L C) V C (.id ℂ L)) ∧
              localBlockIdemp h.isTopCompl (T₂ - V) *
                blockOp h.isTopCompl (V ∘L C) V C (.id ℂ L) = T) ∧
          Uncountable {p : (X →L[ℂ] X) × (X →L[ℂ] X) | ∃ V : L →L[ℂ] K,
            LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K) ∧
              p = (localBlockIdemp h.isTopCompl (T₂ - V),
                blockOp h.isTopCompl (V ∘L C) V C (.id ℂ L))} ∧
          Uncountable {p : (X →L[ℂ] X) × (X →L[ℂ] X) |
            IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧ p.1 * p.2 = T} := by
  intro T₁ T₂
  have : CompleteSpace K := h.isTopCompl.isClosed.completeSpace_coe
  have : CompleteSpace L := h.isTopCompl.isClosed'.completeSpace_coe
  have hT₁_ne : T₁ ≠ .id ℂ K := fun hid =>
    hker (by rw [show block11 h.isTopCompl T = .id ℂ K from hid]; exact LinearMap.ker_id)
  obtain ⟨⟨f, hf_inj, hf_range⟩, hV_unc⟩ :=
    uncountable_range_le_of_ne_bot (nontrivial_coe_of_ne_bot h.isProperTopCompl.ne_bot_right) hker
  obtain ⟨C, hT₁C, hkerC⟩ := exists_comp_eq_and_ker_eq_of_closedComplemented_ker hCompl hrange
  have hfact : ∀ V : L →L[ℂ] K, LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K) →
      IsIdempotentElem (localBlockIdemp h.isTopCompl (T₂ - V)) ∧
        IsIdempotentElem (blockOp h.isTopCompl (V ∘L C) V C (.id ℂ L)) ∧
        localBlockIdemp h.isTopCompl (T₂ - V) *
          blockOp h.isTopCompl (V ∘L C) V C (.id ℂ L) = T := fun V hV =>
    let ⟨h1, h2, hmul⟩ := factorization_of_eq_comp_of_ker_eq h.isTopCompl hT₁C hkerC hV
    ⟨h1, h2, hmul.trans h.eq_blockOp.symm⟩
  obtain ⟨hunc_fam, hunc_all⟩ := uncountable_subset_and_superset
    {p : (X →L[ℂ] X) × (X →L[ℂ] X) | ∃ V : L →L[ℂ] K,
      LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K) ∧
        p = (localBlockIdemp h.isTopCompl (T₂ - V),
          blockOp h.isTopCompl (V ∘L C) V C (.id ℂ L))}
    {p : (X →L[ℂ] X) × (X →L[ℂ] X) |
      IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧ p.1 * p.2 = T}
    (fun _ ⟨V, hV, hp⟩ => hp ▸ hfact V hV)
    (g := fun t => (localBlockIdemp h.isTopCompl (T₂ - f t),
      blockOp h.isTopCompl (f t ∘L C) (f t) C (.id ℂ L)))
    (fun t => ⟨f t, hf_range t, rfl⟩)
    (fun t₁ t₂ heq => hf_inj (by simpa using congrArg (block12 h.isTopCompl) (Prod.mk.inj heq).2))
  exact ⟨hT₁_ne, hV_unc, C, hT₁C, hkerC, hfact, hunc_fam, hunc_all⟩

/-- Unconditional Hilbert-space version of uncountable Douglas-type idempotent factorizations:
on a complete complex Hilbert space `H`, `IsLocalBlockRep T K L`, `ker T₁ ≠ ⊥` (which automatically
implies `T₁ ≠ .id ℂ K`), and `range T₁ ≤ range T₂` yield uncountably many distinct idempotent
factorizations of `T` without any complementedness hypothesis on `ker T₂`. -/
theorem hilbert_uncountable_factorizations_of_range_le
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {K L : Submodule ℂ H} (h : IsLocalBlockRep T K L)
    (hker : LinearMap.ker (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≠ ⊥)
    (hrange : LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≤
      LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K)) :
    let T₁ := block11 h.isTopCompl T; let T₂ := block12 h.isTopCompl T
    T₁ ≠ .id ℂ K ∧
      Uncountable {V : L →L[ℂ] K | LinearMap.range (V : L →ₗ[ℂ] K) ≤
        LinearMap.ker (T₁ : K →ₗ[ℂ] K)} ∧
      ∃ C : K →L[ℂ] L,
        T₁ = T₂ ∘L C ∧ LinearMap.ker (C : K →ₗ[ℂ] L) = LinearMap.ker (T₁ : K →ₗ[ℂ] K) ∧
          (∀ V : L →L[ℂ] K, LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K) →
            IsIdempotentElem (localBlockIdemp h.isTopCompl (T₂ - V)) ∧
              IsIdempotentElem (blockOp h.isTopCompl (V ∘L C) V C (.id ℂ L)) ∧
              localBlockIdemp h.isTopCompl (T₂ - V) *
                blockOp h.isTopCompl (V ∘L C) V C (.id ℂ L) = T) ∧
          Uncountable {p : (H →L[ℂ] H) × (H →L[ℂ] H) | ∃ V : L →L[ℂ] K,
            LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K) ∧
              p = (localBlockIdemp h.isTopCompl (T₂ - V),
                blockOp h.isTopCompl (V ∘L C) V C (.id ℂ L))} ∧
          Uncountable {p : (H →L[ℂ] H) × (H →L[ℂ] H) |
            IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧ p.1 * p.2 = T} := by
  have : CompleteSpace L := h.isTopCompl.isClosed'.completeSpace_coe
  exact uncountable_factorizations_of_range_le_of_closedComplemented_ker h hker hrange
    (closedComplemented_ker_of_hilbert (block12 h.isTopCompl T))

/-- Parametric idempotent-corner factorization: when `T₁` is idempotent, any `V : L →L[ℂ] K` and
`C : K →L[ℂ] L` satisfying `range V ≤ ker T₁`, `range V ⊔ range T₁ ≤ ker C`, and
`range C ≤ ker T₂` yield idempotents `E₁ = localBlockIdemp hKL (T₂ - V)` and
`E₂ = blockOp hKL (T₁ + V ∘L C) V C (.id ℂ L)` with `E₁ * E₂ = blockOp hKL T₁ T₂ 0 0`. -/
theorem factorization_of_isIdempotentElem_block11 {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X} (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ V : L →L[ℂ] K} {C : K →L[ℂ] L}
    (hidem : IsIdempotentElem T₁)
    (hVT₁ : LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K))
    (hVTC : LinearMap.range (V : L →ₗ[ℂ] K) ⊔ LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤
      LinearMap.ker (C : K →ₗ[ℂ] L))
    (hCT₂ : LinearMap.range (C : K →ₗ[ℂ] L) ≤ LinearMap.ker (T₂ : L →ₗ[ℂ] K)) :
    IsIdempotentElem (localBlockIdemp hKL (T₂ - V)) ∧
      IsIdempotentElem (blockOp hKL (T₁ + V ∘L C) V C (.id ℂ L)) ∧
      localBlockIdemp hKL (T₂ - V) * blockOp hKL (T₁ + V ∘L C) V C (.id ℂ L) =
        blockOp hKL T₁ T₂ 0 0 := by
  obtain ⟨hVC, hT₁C⟩ := sup_le_iff.mp hVTC
  have hT₂C : T₂ ∘L C = 0 := (range_le_ker_iff_comp_eq_zero C T₂).mp hCT₂
  obtain ⟨hC1, hC2⟩ := consistency_of_comp_eq_zero_of_isIdempotentElem hT₂C
    ((range_le_ker_iff_comp_eq_zero T₁ C).mp hT₁C) hidem
  simpa only [hT₂C, sub_zero] using
    consistency_factorization_of_range_le_ker hKL hVT₁ hVC hC1 hC2

/-- Unconditional normed-space theorem for idempotent upper-left corners: on any complex normed
space `X`, if `IsLocalBlockRep T K L` has `block11 h.isTopCompl T ≠ .id ℂ K` and
`IsIdempotentElem (block11 h.isTopCompl T)`, then `ker (block11 h.isTopCompl T) ≠ ⊥` and `T`
admits uncountably many distinct idempotent factorizations of the prescribed block form (realized
already at `C = 0`). -/
theorem uncountable_factorizations_of_isIdempotentElem_block11
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {K L : Submodule ℂ X} (h : IsLocalBlockRep T K L)
    (hT₁_ne : block11 h.isTopCompl T ≠ .id ℂ K)
    (hidem : IsIdempotentElem (block11 h.isTopCompl T)) :
    let T₁ := block11 h.isTopCompl T; let T₂ := block12 h.isTopCompl T
    LinearMap.ker (T₁ : K →ₗ[ℂ] K) ≠ ⊥ ∧
      Uncountable {p : (X →L[ℂ] X) × (X →L[ℂ] X) |
        ∃ (V : L →L[ℂ] K) (C : K →L[ℂ] L),
          LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K) ∧
            LinearMap.range (V : L →ₗ[ℂ] K) ⊔ LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤
              LinearMap.ker (C : K →ₗ[ℂ] L) ∧
            LinearMap.range (C : K →ₗ[ℂ] L) ≤ LinearMap.ker (T₂ : L →ₗ[ℂ] K) ∧
            p = (localBlockIdemp h.isTopCompl (T₂ - V),
              blockOp h.isTopCompl (T₁ + V ∘L C) V C (.id ℂ L))} ∧
      Uncountable {p : (X →L[ℂ] X) × (X →L[ℂ] X) |
        IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧ p.1 * p.2 = T} ∧
      T ∈ idempotentPow (X →L[ℂ] X) 2 := by
  intro T₁ T₂
  have hker : LinearMap.ker (T₁ : K →ₗ[ℂ] K) ≠ ⊥ :=
    ker_ne_bot_of_isIdempotentElem_of_ne_id hidem hT₁_ne
  obtain ⟨⟨f, hf_inj, hf_range⟩, -⟩ :=
    uncountable_range_le_of_ne_bot (nontrivial_coe_of_ne_bot h.isProperTopCompl.ne_bot_right) hker
  have hfact : ∀ (V : L →L[ℂ] K) (C : K →L[ℂ] L),
      LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K) →
      LinearMap.range (V : L →ₗ[ℂ] K) ⊔ LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤
        LinearMap.ker (C : K →ₗ[ℂ] L) →
      LinearMap.range (C : K →ₗ[ℂ] L) ≤ LinearMap.ker (T₂ : L →ₗ[ℂ] K) →
      IsIdempotentElem (localBlockIdemp h.isTopCompl (T₂ - V)) ∧
        IsIdempotentElem (blockOp h.isTopCompl (T₁ + V ∘L C) V C (.id ℂ L)) ∧
        localBlockIdemp h.isTopCompl (T₂ - V) *
          blockOp h.isTopCompl (T₁ + V ∘L C) V C (.id ℂ L) = T := fun V C hV hVTC hCT₂ =>
    let ⟨h1, h2, hmul⟩ := factorization_of_isIdempotentElem_block11 h.isTopCompl hidem hV hVTC hCT₂
    ⟨h1, h2, hmul.trans h.eq_blockOp.symm⟩
  obtain ⟨hunc_fam, hunc_all⟩ := uncountable_subset_and_superset
    {p : (X →L[ℂ] X) × (X →L[ℂ] X) |
      ∃ (V : L →L[ℂ] K) (C : K →L[ℂ] L),
        LinearMap.range (V : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K) ∧
          LinearMap.range (V : L →ₗ[ℂ] K) ⊔ LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤
            LinearMap.ker (C : K →ₗ[ℂ] L) ∧
          LinearMap.range (C : K →ₗ[ℂ] L) ≤ LinearMap.ker (T₂ : L →ₗ[ℂ] K) ∧
          p = (localBlockIdemp h.isTopCompl (T₂ - V),
            blockOp h.isTopCompl (T₁ + V ∘L C) V C (.id ℂ L))}
    {p : (X →L[ℂ] X) × (X →L[ℂ] X) |
      IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧ p.1 * p.2 = T}
    (fun _ ⟨V, C, hV, hVTC, hCT₂, hp⟩ => hp ▸ hfact V C hV hVTC hCT₂)
    (g := fun t => (localBlockIdemp h.isTopCompl (T₂ - f t),
      blockOp h.isTopCompl (T₁ + f t ∘L 0) (f t) 0 (.id ℂ L)))
    (fun t => ⟨f t, 0, hf_range t, by simp, by simp, rfl⟩)
    (fun t₁ t₂ heq => hf_inj (by simpa using congrArg (block12 h.isTopCompl) (Prod.mk.inj heq).2))
  obtain ⟨h1_0, h2_0, hmul_0⟩ := hfact (f 0) 0 (hf_range 0) (by simp) (by simp)
  exact ⟨hker, hunc_fam, hunc_all, mem_idempotentPow_two_iff.mpr ⟨_, _, h1_0, h2_0, hmul_0⟩⟩

private lemma ne_bot_of_mem_ne_zero {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {p : Submodule ℂ M} {x : M} (hx : x ∈ p) (hx0 : x ≠ 0) : p ≠ ⊥ :=
  fun h => hx0 ((Submodule.mem_bot ℂ).mp (h ▸ hx))

section CounterexampleHelpers

variable {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]

private noncomputable def prodFstProj : (G₁ × G₂) →L[ℂ] (G₁ × G₂) :=
  (ContinuousLinearMap.inl ℂ G₁ G₂).comp (ContinuousLinearMap.fst ℂ G₁ G₂)

private noncomputable def inRangeInl :
    G₁ →L[ℂ] LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) :=
  (ContinuousLinearMap.inl ℂ G₁ G₂).codRestrict _ fun x => ⟨x, rfl⟩

private noncomputable def outRangeInl :
    LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) →L[ℂ] G₁ :=
  (ContinuousLinearMap.fst ℂ G₁ G₂).comp (Submodule.subtypeL _)

private noncomputable def inRangeInr :
    G₂ →L[ℂ] LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) :=
  (ContinuousLinearMap.inr ℂ G₁ G₂).codRestrict _ fun y => ⟨y, rfl⟩

private noncomputable def outRangeInr :
    LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) →L[ℂ] G₂ :=
  (ContinuousLinearMap.snd ℂ G₁ G₂).comp (Submodule.subtypeL _)

private noncomputable def liftProd11 (A₁ : G₁ →L[ℂ] G₁) :
    LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) →L[ℂ]
      LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) :=
  inRangeInl ∘L A₁ ∘L outRangeInl

private noncomputable def liftProd12 (A₂ : G₂ →L[ℂ] G₁) :
    LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) →L[ℂ]
      LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) :=
  inRangeInl ∘L A₂ ∘L outRangeInr

private lemma isTopCompl_range_inl_range_inr :
    (LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂)).IsTopCompl
      (LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂)) := by
  have hP : IsIdempotentElem (prodFstProj (G₁ := G₁) (G₂ := G₂)) := by ext p <;> simp [prodFstProj]
  have hR : LinearMap.range (prodFstProj (G₁ := G₁) (G₂ := G₂)).toLinearMap =
      LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) := by
    ext ⟨x, y⟩; simp only [LinearMap.mem_range, coe_coe, prodFstProj, comp_apply, coe_fst',
      inl_apply, Prod.mk.injEq]
    exact ⟨fun ⟨p, hp1, hp2⟩ => ⟨p.1, hp1, hp2⟩, fun ⟨g, hg1, hg2⟩ => ⟨(g, 0), hg1, hg2⟩⟩
  have hK : LinearMap.ker (prodFstProj (G₁ := G₁) (G₂ := G₂)).toLinearMap =
      LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) := by
    ext ⟨x, y⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range, coe_coe, prodFstProj,
      comp_apply, coe_fst', inl_apply, inr_apply, Prod.mk_eq_zero, Prod.mk.injEq, and_true]
    exact ⟨fun hx => ⟨y, hx.symm, rfl⟩, fun ⟨_, hx, _⟩ => hx.symm⟩
  rw [← hR, ← hK]; exact hP.isTopCompl

private lemma isProperTopCompl_range_inl_range_inr [Nontrivial G₁] [Nontrivial G₂] :
    IsProperTopCompl
      (LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂))
      (LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂)) := by
  have hKL := isTopCompl_range_inl_range_inr (G₁ := G₁) (G₂ := G₂)
  obtain ⟨g₁, hg₁⟩ := exists_ne (0 : G₁); obtain ⟨g₂, hg₂⟩ := exists_ne (0 : G₂)
  refine isProperTopCompl_iff_left_proper.mpr
    ⟨ne_bot_of_mem_ne_zero ⟨g₁, rfl⟩ fun h => hg₁ (Prod.mk.inj h).1, fun htop => ?_, hKL⟩
  have hmem : ((0 : G₁), g₂) ∈
      LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) ⊓
        LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) :=
    ⟨htop ▸ trivial, ⟨g₂, rfl⟩⟩
  rw [hKL.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem; exact hg₂ (Prod.mk.inj hmem).2

private lemma prod_counterexample_package [CompleteSpace G₁] [CompleteSpace G₂]
    [Nontrivial G₁] [Nontrivial G₂] {A₁ : G₁ →L[ℂ] G₁} {A₂ : G₂ →L[ℂ] G₁}
    (hA₁_ne0 : A₁ ≠ 0) (hA₁_not_idem : ¬ IsIdempotentElem A₁)
    (hA₁_ker : LinearMap.ker (A₁ : G₁ →ₗ[ℂ] G₁) ≠ ⊥)
    (hA_range : LinearMap.range (A₁ : G₁ →ₗ[ℂ] G₁) ≤ LinearMap.range (A₂ : G₂ →ₗ[ℂ] G₁))
    (hA_noW : ¬ ∃ W : G₁ →L[ℂ] G₂, A₁ = A₂ ∘L W) :
    let X := G₁ × G₂
    let K : Submodule ℂ X := LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] X)
    let L : Submodule ℂ X := LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] X)
    ∃ (T : X →L[ℂ] X) (h : IsLocalBlockRep T K L),
      T ≠ 0 ∧ T ≠ 1 ∧
      HasNonzeroLeftAnnihilator T ∧ HasNonzeroRightAnnihilator T ∧
      block11 h.isTopCompl T ≠ .id ℂ K ∧
      ¬ IsIdempotentElem (block11 h.isTopCompl T) ∧
      LinearMap.ker (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≠ ⊥ ∧
      LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≤
        LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K) ∧
      ¬ (LinearMap.ker (block12 h.isTopCompl T : L →ₗ[ℂ] K)).ClosedComplemented ∧
      ¬ ∃ C : K →L[ℂ] L, block11 h.isTopCompl T = block12 h.isTopCompl T ∘L C := by
  dsimp only
  let hKL := isTopCompl_range_inl_range_inr (G₁ := G₁) (G₂ := G₂)
  have hProper := isProperTopCompl_range_inl_range_inr (G₁ := G₁) (G₂ := G₂)
  let T₁ := liftProd11 (G₂ := G₂) A₁
  let T₂ := liftProd12 A₂
  let T := blockOp hKL T₁ T₂ 0 0
  have hT₁_ne0 : T₁ ≠ 0 := fun h0 => hA₁_ne0 <| ContinuousLinearMap.ext fun x => by
    have h := congrArg (outRangeInl (G₁ := G₁) (G₂ := G₂))
      (DFunLike.congr_fun h0 (inRangeInl x))
    rw [zero_apply, map_zero] at h; exact h
  have hT0 : T ≠ 0 := fun h0 => hT₁_ne0 ((blockOp_eq_zero_iff hKL).mp h0).1
  have hT_ne1 : T ≠ 1 := fun h1 => by
    have h22 := ((blockOp_eq_one_iff hKL).mp h1).2.2.2
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : G₂)
    have h : (0 : G₂) = y₀ := congrArg (outRangeInr (G₁ := G₁) (G₂ := G₂))
      (DFunLike.congr_fun h22 (inRangeInr y₀))
    exact hy₀ h.symm
  have hleft : HasNonzeroLeftAnnihilator T := by
    refine hasNonzeroLeftAnnihilator_iff.mpr ⟨1 - localBlockIdemp hKL 0, fun h0 => ?_, ?_⟩
    · have h1 : localBlockIdemp hKL 0 = 1 := (sub_eq_zero.mp h0).symm
      exact hProper.ne_top_left (by rw [← range_localBlockIdemp hKL 0, h1]; ext x; simp)
    · rw [sub_mul, one_mul, localBlockIdemp_mul_upper, sub_self]
  have hLocal : IsLocalBlockRep T _ _ :=
    isLocalBlockRep_iff.mpr ⟨hT0, hleft, hProper, Submodule.topologicalClosure_minimal _
      ((blockOp_range_le_left_iff hKL T₁ T₂ 0 0).mpr ⟨rfl, rfl⟩) hKL.isClosed⟩
  have hb11 : block11 hLocal.isTopCompl T = T₁ := block11_blockOp hKL T₁ T₂ 0 0
  have hb12 : block12 hLocal.isTopCompl T = T₂ := block12_blockOp hKL T₁ T₂ 0 0
  have hker : LinearMap.ker (block11 hLocal.isTopCompl T).toLinearMap ≠ ⊥ := by
    rw [hb11]
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA₁_ker
    refine ne_bot_of_mem_ne_zero (x := inRangeInl x) ?_ fun h0 => hx0 <| by
      have h := congrArg (outRangeInl (G₁ := G₁) (G₂ := G₂)) h0
      rwa [map_zero] at h
    change inRangeInl (G₂ := G₂) (A₁ x) = 0; rw [show A₁ x = 0 from hx, map_zero]
  have hT₁_ne_id : block11 hLocal.isTopCompl T ≠ .id ℂ _ :=
    fun hid => hker (by rw [hid]; exact LinearMap.ker_id)
  have hT₁_not_idem : ¬ IsIdempotentElem (block11 hLocal.isTopCompl T) := fun hidem =>
    hA₁_not_idem <| ContinuousLinearMap.ext fun x => congrArg (outRangeInl (G₁ := G₁) (G₂ := G₂))
      (DFunLike.congr_fun (hb11 ▸ hidem).eq (inRangeInl x))
  have hRight : HasNonzeroRightAnnihilator T :=
    hLocal.hasNonzeroRightAnnihilator_iff.mpr (Or.inl hker)
  have hRange :
      LinearMap.range (block11 hLocal.isTopCompl T).toLinearMap ≤
        LinearMap.range (block12 hLocal.isTopCompl T).toLinearMap := by
    rw [hb11, hb12]; rintro _ ⟨k, rfl⟩
    obtain ⟨y, hy⟩ := hA_range ⟨outRangeInl k, rfl⟩
    exact ⟨inRangeInr y, congrArg inRangeInl hy⟩
  have hNoC : ¬ ∃ C, block11 hLocal.isTopCompl T = block12 hLocal.isTopCompl T ∘L C := by
    rw [hb11, hb12]; rintro ⟨C, hC⟩
    exact hA_noW ⟨outRangeInr ∘L C ∘L inRangeInl, ContinuousLinearMap.ext fun x =>
      congrArg (outRangeInl (G₁ := G₁) (G₂ := G₂)) (DFunLike.congr_fun hC (inRangeInl x))⟩
  have hNoCompl :
      ¬ (LinearMap.ker (block12 hLocal.isTopCompl T).toLinearMap).ClosedComplemented :=
    fun hCompl => by
      have := hKL.isClosed.completeSpace_coe
      have := hKL.isClosed'.completeSpace_coe
      exact hNoC ((range_le_iff_exists_comp_eq_of_closedComplemented_ker _ _ hCompl).mp hRange)
  exact ⟨T, hLocal, hT0, hT_ne1, hleft, hRight, hT₁_ne_id, hT₁_not_idem, hker, hRange,
    hNoCompl, hNoC⟩

end CounterexampleHelpers

/-- On the complete complex Banach space `X = (c0TreeQuot × ℂ) × lInftyTree` of topological
dimension at least `2`, with `K = range inl` and `L = range inr`, lifting
`(q, z) ↦ ((2 : ℂ) • q, 0)` on `c0TreeQuot × ℂ` and `y ↦ (c0TreeMkQ y, 0)` on `lInftyTree`
produces `T = blockOp hKL T₁ T₂ 0 0` satisfying `IsLocalBlockRep T K L`, `T ≠ 0`, `T ≠ 1`,
nonzero left and right annihilators, `block11 h.isTopCompl T ≠ .id ℂ K`,
`¬ IsIdempotentElem (block11 h.isTopCompl T)`, `ker (block11 h.isTopCompl T) ≠ ⊥`, and
`range (block11 h.isTopCompl T) ≤ range (block12 h.isTopCompl T)`, while
`ker (block12 h.isTopCompl T)` is not topologically complemented in `L` and no bounded
`C : K →L[ℂ] L` satisfies `block11 h.isTopCompl T = block12 h.isTopCompl T ∘L C`. -/
theorem banach_counterexample_uncomplemented_ker_block12_with_ker_block11_ne_bot :
    let X := (c0TreeQuot × ℂ) × lInftyTree
    let K : Submodule ℂ X :=
      LinearMap.range (ContinuousLinearMap.inl ℂ (c0TreeQuot × ℂ) lInftyTree :
        (c0TreeQuot × ℂ) →ₗ[ℂ] X)
    let L : Submodule ℂ X :=
      LinearMap.range (ContinuousLinearMap.inr ℂ (c0TreeQuot × ℂ) lInftyTree :
        lInftyTree →ₗ[ℂ] X)
    CompleteSpace X ∧
      2 ≤ topDim ℂ X ∧
      ∃ (T : X →L[ℂ] X) (h : IsLocalBlockRep T K L),
        T ≠ 0 ∧ T ≠ 1 ∧
        HasNonzeroLeftAnnihilator T ∧ HasNonzeroRightAnnihilator T ∧
        block11 h.isTopCompl T ≠ .id ℂ K ∧
        ¬ IsIdempotentElem (block11 h.isTopCompl T) ∧
        LinearMap.ker (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≠ ⊥ ∧
        LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≤
          LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K) ∧
        ¬ (LinearMap.ker (block12 h.isTopCompl T : L →ₗ[ℂ] K)).ClosedComplemented ∧
        ¬ ∃ C : K →L[ℂ] L, block11 h.isTopCompl T = block12 h.isTopCompl T ∘L C := by
  dsimp only
  have : Nontrivial (c0TreeQuot × ℂ) :=
    ⟨((0 : c0TreeQuot), (1 : ℂ)), (0, 0), fun h => one_ne_zero (Prod.mk.inj h).2⟩
  have : Nontrivial lInftyTree := by
    obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot c0TreeSub_ne_bot
    exact ⟨x, 0, hx0⟩
  have hdim : 2 ≤ topDim ℂ ((c0TreeQuot × ℂ) × lInftyTree) :=
    two_le_topDim_c0TreeQuot.trans (topDim_le_of_surjective_continuousLinearMap
      ((ContinuousLinearMap.fst ℂ c0TreeQuot ℂ).comp
        (ContinuousLinearMap.fst ℂ (c0TreeQuot × ℂ) lInftyTree))
      fun q => ⟨((q, 0), 0), rfl⟩)
  let A₁ : (c0TreeQuot × ℂ) →L[ℂ] (c0TreeQuot × ℂ) :=
    (ContinuousLinearMap.inl ℂ c0TreeQuot ℂ).comp
      ((2 : ℂ) • ContinuousLinearMap.fst ℂ c0TreeQuot ℂ)
  let A₂ : lInftyTree →L[ℂ] (c0TreeQuot × ℂ) :=
    (ContinuousLinearMap.inl ℂ c0TreeQuot ℂ).comp c0TreeMkQ
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : c0TreeQuot)
  have hA₁_ne0 : A₁ ≠ 0 := fun h0 => hq₀ <| by
    have h := congrArg Prod.fst (DFunLike.congr_fun h0 (q₀, 0))
    simp only [A₁, comp_apply, coe_fst', smul_apply, inl_apply, zero_apply, Prod.fst_zero,
      smul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  have hA₁_not_idem : ¬ IsIdempotentElem A₁ := fun hidem => hq₀ <| by
    have h : (2 : ℂ) • (2 : ℂ) • q₀ = (2 : ℂ) • q₀ :=
      congrArg Prod.fst (DFunLike.congr_fun hidem.eq (q₀, 0))
    have hsub : ((4 : ℂ) - 2) • q₀ = 0 := by
      rw [sub_smul, show (4 : ℂ) • q₀ = (2 : ℂ) • (2 : ℂ) • q₀ by rw [smul_smul]; norm_num, h,
        sub_self]
    norm_num at hsub; exact hsub
  have hA₁_ker : LinearMap.ker (A₁ : (c0TreeQuot × ℂ) →ₗ[ℂ] (c0TreeQuot × ℂ)) ≠ ⊥ := by
    refine ne_bot_of_mem_ne_zero (x := ((0 : c0TreeQuot), (1 : ℂ))) ?_
      fun h0 => one_ne_zero (Prod.mk.inj h0).2
    change A₁ (0, 1) = 0; ext <;> simp [A₁]
  have hA_range : LinearMap.range (A₁ : (c0TreeQuot × ℂ) →ₗ[ℂ] (c0TreeQuot × ℂ)) ≤
      LinearMap.range (A₂ : lInftyTree →ₗ[ℂ] (c0TreeQuot × ℂ)) := by
    rintro _ ⟨⟨q, z⟩, rfl⟩
    obtain ⟨y, hy⟩ := surjective_c0TreeMkQ ((2 : ℂ) • q)
    exact ⟨y, Prod.ext hy rfl⟩
  have hA_noW : ¬ ∃ W : (c0TreeQuot × ℂ) →L[ℂ] lInftyTree, A₁ = A₂ ∘L W := by
    rintro ⟨W, hW⟩
    refine not_exists_right_factor_c0TreeMkQ two_ne_zero
      ⟨W ∘L ContinuousLinearMap.inl ℂ c0TreeQuot ℂ, ?_⟩
    ext q
    exact congrArg Prod.fst (DFunLike.congr_fun hW (q, 0))
  exact ⟨inferInstance, hdim,
    prod_counterexample_package hA₁_ne0 hA₁_not_idem hA₁_ker hA_range hA_noW⟩

end Theorem48

end Papers.arxiv_2411_10118
