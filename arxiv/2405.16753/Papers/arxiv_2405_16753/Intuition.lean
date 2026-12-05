module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhefan Li, Pingyi Fan, "Multi-answer
   Constrained Optimal Querying: Maximum Information Gain Coding", arXiv:2405.16753 (v1),
   https://arxiv.org/abs/2405.16753v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2405_16753.Partitions

/-!
# Query Information Gain, Conditional Query Entropy, and Lemma 1

Formalizes Section III-B ("Intuition") of Li and Fan (`arXiv:2405.16753v1`, `MIGC.tex:304-353`)
and the per-query information upper bound used in Section IV-B (`MIGC.tex:522`) for an arbitrary
discrete probability distribution `p : PMF X` on a finite alphabet `X` and any deterministic
$D$-ary query `Q : X → Fin D`, verified under standard Lean axioms.

## Main declarations
- `queryMutualInfo`, `queryMutualInfo_def`: mutual information $I(X; Q)$ (in nats) between
  $X \sim p$ and a deterministic $D$-ary query $Q : X \to \mathrm{Fin}\,D$.
- `queryCondEntropy`, `queryCondEntropy_def`: conditional Shannon entropy $H(X \mid Q)$ (in nats)
  of $X \sim p$ given the query outcome $Q(X)$.
- `queryMutualInfo_eq_sub_condEntropy`: chain-rule decomposition $I(X; Q) = H(X) - H(X \mid Q)$.
- `queryCondEntropy_eq_sum_fiber`: fiber expansion
  $H(X \mid Q) = \sum_{j=1}^D p_j H(X \mid Q = j)$.
- `lemma_one_queryMutualInfo_eq_entropy`: **Lemma 1** ($I(X; Q) = H(Q)$) for any discrete
  probability distribution $p$ on $X$.
- `queryMutualInfo_answer_eq_partitionEntropy`: equality $I(X; S.\mathrm{answer}) = H(S)$ between
  query information gain and partition entropy for any global $D$-ary partition $S$.
- `queryMutualInfo_le_log_card`, `queryMutualInfo_eq_log_card_iff`, `queryMutualInfo_base_le_one`:
  sharp upper bound $I(X; Q) \le \log D$ (with equality iff $Q_\# p$ is uniform on
  $\mathrm{Fin}\,D$) and normalized base-$D$ bound $I(X; Q) / \log D \le 1$ for $2 \le D$.

## Source correspondence
In `MIGC.tex` (`arXiv:2405.16753v1`, Sections III-B and IV-B):
- Equations (5)--(7) (`MIGC.tex:307-316`): `queryMutualInfo`, `queryCondEntropy`,
  `queryMutualInfo_eq_sub_condEntropy`, `queryCondEntropy_eq_sum_fiber`.
- Lemma 1 (`MIGC.tex:318-348`): `lemma_one_queryMutualInfo_eq_entropy`.
- Uniform maximum information gain (`MIGC.tex:350`): `queryMutualInfo_le_log_card`,
  `queryMutualInfo_eq_log_card_iff`.
- Partition entropy identification (`MIGC.tex:352`): `queryMutualInfo_answer_eq_partitionEntropy`.
- Base-$D$ per-query bound (`MIGC.tex:522`): `queryMutualInfo_base_le_one`.

## Formalization Notes
None in Section III-B.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2405_16753

section QueryInformation

/-- Mutual information $I(X; Q)$ (in nats) between a discrete random variable $X \sim p$ and a
deterministic $D$-ary query $Q : X \to \mathrm{Fin}\,D$ (`MIGC.tex:312-321`). -/
@[expose] def queryMutualInfo {X : Type*} {D : ℕ} (p : PMF X) (Q : X → Fin D) : ℝ :=
  let _ : MeasurableSpace X := ⊤
  (InformationTheory.mutualInfoRV (id : X → X) Q p.toMeasure).toReal

/-- Definitional unfolding of `queryMutualInfo`. -/
lemma queryMutualInfo_def {X : Type*} {D : ℕ} (p : PMF X) (Q : X → Fin D) :
    queryMutualInfo p Q =
      let _ : MeasurableSpace X := ⊤
      (InformationTheory.mutualInfoRV (id : X → X) Q p.toMeasure).toReal := rfl

/-- Conditional Shannon entropy $H(X \mid Q)$ (in nats) of $X \sim p$ given a deterministic
$D$-ary query $Q : X \to \mathrm{Fin}\,D$ (`MIGC.tex:313-314`). -/
@[expose] def queryCondEntropy {X : Type*} [Fintype X] {D : ℕ} (p : PMF X) (Q : X → Fin D) : ℝ :=
  let _ : MeasurableSpace X := ⊤
  InformationTheory.condEntropyRVReal (id : X → X) Q p.toMeasure

/-- Definitional unfolding of `queryCondEntropy`. -/
lemma queryCondEntropy_def {X : Type*} [Fintype X] {D : ℕ} (p : PMF X) (Q : X → Fin D) :
    queryCondEntropy p Q =
      let _ : MeasurableSpace X := ⊤
      InformationTheory.condEntropyRVReal (id : X → X) Q p.toMeasure := rfl

/-- Chain-rule decomposition $I(X; Q) = H(X) - H(X \mid Q)$ for any discrete distribution $p$ on a
finite alphabet $X$ and any deterministic query $Q : X \to \mathrm{Fin}\,D$
(`MIGC.tex:312-316`). -/
theorem queryMutualInfo_eq_sub_condEntropy {X : Type*} [Fintype X] {D : ℕ}
    (p : PMF X) (Q : X → Fin D) :
    queryMutualInfo p Q =
      InformationTheory.pmfShannonEntropyReal p - queryCondEntropy p Q := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rw [queryMutualInfo_def, queryCondEntropy_def,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      measurable_id.aemeasurable measurable_from_top.aemeasurable,
    InformationTheory.shannonEntropyRVReal_def, MeasureTheory.Measure.map_id,
    InformationTheory.shannonEntropyReal_toMeasure]

/-- **Lemma 1** (`MIGC.tex:318-348`): for any discrete probability distribution `p : PMF X` on a
finite alphabet $X$ (not necessarily uniform) and any deterministic $D$-ary query
$Q : X \to \mathrm{Fin}\,D$, the information gain $I(X; Q)$ equals the answer entropy $H(Q)$. -/
theorem lemma_one_queryMutualInfo_eq_entropy {X : Type*} [Finite X] {D : ℕ}
    (p : PMF X) (Q : X → Fin D) :
    queryMutualInfo p Q = InformationTheory.pmfShannonEntropyReal (p.map Q) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hid : AEMeasurable (id : X → X) p.toMeasure := measurable_id.aemeasurable
  have hQ : AEMeasurable Q p.toMeasure := measurable_from_top.aemeasurable
  have hjoint := InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint hid hQ
  have hprod := InformationTheory.shannonEntropyRVReal_prod_eq_left hid hQ
  have hdet : InformationTheory.condEntropyRVReal Q (id : X → X) p.toMeasure = 0 := by
    simpa only [Function.comp_id] using
      InformationTheory.condEntropyRVReal_comp_self (g := Q) (V := id) measurable_from_top hid
  have hQ_ent :
      InformationTheory.shannonEntropyRVReal Q p.toMeasure =
        InformationTheory.pmfShannonEntropyReal (p.map Q) := by
    rw [InformationTheory.shannonEntropyRVReal_def,
      PMF.toMeasure_map Q p measurable_from_top,
      InformationTheory.shannonEntropyReal_toMeasure]
  rw [queryMutualInfo_def]
  linarith

/-- Fiber expansion $H(X \mid Q) = \sum_{j=1}^D p_j H(X \mid Q = j)$ of the conditional query
entropy (`MIGC.tex:314, 330`). -/
theorem queryCondEntropy_eq_sum_fiber {X : Type*} [Fintype X] {D : ℕ}
    (p : PMF X) (Q : X → Fin D) :
    queryCondEntropy p Q =
      ∑ j : Fin D, if hj : p.map Q j ≠ 0 then
        (p.map Q j).toReal * InformationTheory.pmfShannonEntropyReal (p.fiberCond Q j hj)
      else 0 := by
  have hsub := queryMutualInfo_eq_sub_condEntropy p Q
  have hlem1 := lemma_one_queryMutualInfo_eq_entropy p Q
  have hgrp := InformationTheory.pmfShannonEntropyReal_grouping p Q
  linarith

/-- Query information gain is always nonnegative: $0 \le I(X; Q)$. -/
lemma queryMutualInfo_nonneg {X : Type*} [Finite X] {D : ℕ} (p : PMF X) (Q : X → Fin D) :
    0 ≤ queryMutualInfo p Q := by
  rw [lemma_one_queryMutualInfo_eq_entropy]
  exact InformationTheory.pmfShannonEntropyReal_nonneg (p.map Q)

/-- Conditional query entropy is always nonnegative: $0 \le H(X \mid Q)$. -/
lemma queryCondEntropy_nonneg {X : Type*} [Fintype X] {D : ℕ} (p : PMF X) (Q : X → Fin D) :
    0 ≤ queryCondEntropy p Q := by
  let _ : MeasurableSpace X := ⊤
  exact InformationTheory.condEntropyRVReal_nonneg (id : X → X) Q p.toMeasure

/-- Conditioning on a query never increases entropy: $H(X \mid Q) \le H(X)$. -/
lemma queryCondEntropy_le_entropy {X : Type*} [Fintype X] {D : ℕ} (p : PMF X) (Q : X → Fin D) :
    queryCondEntropy p Q ≤ InformationTheory.pmfShannonEntropyReal p := by
  linarith [queryMutualInfo_eq_sub_condEntropy p Q, queryMutualInfo_nonneg p Q]

/-- Partition entropy identification (`MIGC.tex:352`): for any $D$-ary partition `S` of
`Finset.univ`, the information gain of its induced answer map `S.answer` equals the partition
entropy `partitionEntropy p S`. -/
theorem queryMutualInfo_answer_eq_partitionEntropy {X : Type*} [Fintype X] {D : ℕ}
    (p : PMF X) (S : DPartition D (Finset.univ : Finset X)) :
    queryMutualInfo p S.answer = partitionEntropy p S := by
  rw [lemma_one_queryMutualInfo_eq_entropy, partitionEntropy_eq_pmfShannonEntropyReal_answer]

/-- Every $D$-ary query $Q : X \to \mathrm{Fin}\,D$ acquires at most $\log D$ nats of mutual
information (`MIGC.tex:350`). -/
theorem queryMutualInfo_le_log_card {X : Type*} [Finite X] {D : ℕ}
    (p : PMF X) (Q : X → Fin D) :
    queryMutualInfo p Q ≤ Real.log D := by
  rw [lemma_one_queryMutualInfo_eq_entropy]
  simpa only [Fintype.card_fin] using InformationTheory.pmfShannonEntropyReal_le_log_card (p.map Q)

/-- Equality in the $\log D$ information gain bound (`MIGC.tex:350`): for $0 < D$, a $D$-ary
query attains $I(X; Q) = \log D$ if and only if its answer distribution $Q_\# p$ is uniform on
$\mathrm{Fin}\,D$. -/
theorem queryMutualInfo_eq_log_card_iff {X : Type*} [Finite X] {D : ℕ} [NeZero D]
    (p : PMF X) (Q : X → Fin D) :
    queryMutualInfo p Q = Real.log D ↔ p.map Q = PMF.uniformFintype (Fin D) := by
  rw [lemma_one_queryMutualInfo_eq_entropy]
  simpa only [Fintype.card_fin] using
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (p.map Q)

/-- Normalized base-$D$ query information gain satisfies $I(X; Q) / \log D \le 1$ whenever
$2 \le D$ (`MIGC.tex:522`). -/
theorem queryMutualInfo_base_le_one {X : Type*} [Finite X] {D : ℕ} (hD : 2 ≤ D)
    (p : PMF X) (Q : X → Fin D) :
    queryMutualInfo p Q / Real.log D ≤ 1 := by
  have hlog_pos : 0 < Real.log (D : ℝ) := by
    refine Real.log_pos ?_
    exact_mod_cast (by omega : 1 < D)
  exact (div_le_one hlog_pos).mpr (queryMutualInfo_le_log_card p Q)

end QueryInformation

end Papers.arxiv_2405_16753
