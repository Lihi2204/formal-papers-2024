module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, H. Vincent Poor, Iickho Song,
   Wenyi Zhang, "A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent
   Fidelity Criteria", arXiv:2405.11818 (v1), https://arxiv.org/abs/2405.11818. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11818.Cases
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Order.LiminfLimsup
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Operational Achievability and Subsequence Lemmas (`arXiv:2405.11818v1`)

Operational achievability predicates and subsequence/fidelity lemmas (Lemmas 2–4) from
Sections III-A and IV-B of Jiakun Liu, H. Vincent Poor, Iickho Song, and Wenyi Zhang, *"A
Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent Fidelity Criteria"*
(`arXiv:2405.11818v1`).

## Main declarations

- Operational achievability predicates (`\eqref{e:results.theorems.vla}`, Section III-A):
  `piProb`, `AchievesVLC`, `achievesVLC_def`, `achievesVLC_iff`, `AchievesLabelCode`,
  `achievesLabelCode_def`, `achievesLabelCode_iff`.
- Finite-product probability and weak law of large numbers helpers:
  `piProb_nonneg`, `piProb_le_one`, `piProb_mono`, `one_sub_piProb`, `piProb_of_forall`,
  `piProb_congr`, `tendsto_piProb_and`, `tendsto_piProb_forall`, `wlln_abs_le`,
  `wlln_ge_sub`, `wlln_le_add`.
- Sorted subsequences and classwise multiplexing:
  `subseqFinset`, `subseqFinset_eq_subseqByLabel`, `interleaveByLabel`,
  `subseqByLabel_interleaveByLabel`.
- Subsequence-by-label distribution equivalence (Lemma 2):
  `pi_subseqByLabel_prob_eq`, `piProb_subseqByLabel_eq_binomial_sum`,
  `tendsto_piProb_subseqByLabel`, `subseqByLabel_identDistrib_condLabelPMF`.
- Asymptotic random-block-length convergence (Lemma 3):
  `tendsto_prob_subseq_of_indep`.
- Deterministic fidelity-criterion combination (Lemma 4):
  `meetsFidelityCriterion_of_partition`, `not_meetsFidelityCriterion_of_partition`.

## Source correspondence

- `\eqref{e:results.theorems.vla}` and eq. (13):
  `AchievesVLC`, `AchievesLabelCode`.
- `\label{lem:sketches.ctc.distribution}` (Lemma 2): `subseqByLabel_identDistrib_condLabelPMF`.
- `\label{lem:sketches.ctc.asymlength}` (Lemma 3): `tendsto_prob_subseq_of_indep`.
- `\label{lem:sketches.ctc.fidelity}` (Lemma 4):
  `meetsFidelityCriterion_of_partition`, `not_meetsFidelityCriterion_of_partition`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_11818

section AchievabilityDefs

variable {S X Xhat U Λ : Type*}

/-- Probability of an event `P` under the $n$-fold i.i.d.\ product distribution `p^⊗n`. -/
def piProb {α : Type*} [Fintype α] (p : PMF α) (n : ℕ) (P : (Fin n → α) → Prop) : ℝ := by
  classical
  exact ∑ z : Fin n → α, if P z then (PMF.pi (fun _ : Fin n ↦ p) z).toReal else 0

/-- Definitional unfolding of `piProb`. -/
lemma piProb_def {α : Type*} [Fintype α] (p : PMF α) (n : ℕ) (P : (Fin n → α) → Prop) :
    piProb p n P = by
      classical
      exact ∑ z : Fin n → α, if P z then (PMF.pi (fun _ : Fin n ↦ p) z).toReal else 0 := rfl

/-- Evaluation of `piProb` with an explicit `DecidablePred` instance. -/
lemma piProb_eq_sum {α : Type*} [Fintype α] (p : PMF α) (n : ℕ) (P : (Fin n → α) → Prop)
    [DecidablePred P] :
    piProb p n P = ∑ z : Fin n → α, if P z then (PMF.pi (fun _ : Fin n ↦ p) z).toReal else 0 := by
  classical
  rw [piProb_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hP : P z <;> simp [hP]

/-- Operational achievability predicate for variable-length codes: `c` achieves `(R, D)` for
`(S, X) ~ pSX` and `{(d_l, S_sub l)}_{l ∈ Λ}` if `0 ≤ R` and for every `ε > 0`, the probability
under `pSX^⊗n` that `|c.encode(X^n)| ≤ n R` and `(S^n, X^n, c.decode(c.encode(X^n)))` meets
`(d_l, S_sub l, D l + ε)` for all `l ∈ Λ` converges to `1` as `n → ∞`. -/
def AchievesVLC [Fintype S] [Fintype X] (pSX : PMF (S × X))
    (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (R : ℝ) (D : Λ → ℝ)
    (c : VariableLengthCode X Xhat) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ piProb pSX n fun z ↦
      ((c.encode (List.ofFn fun i ↦ (z i).2)).length : ℝ) ≤ (n : ℝ) * R ∧
      ∀ l : Λ, MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
        (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
        (c.decode (c.encode (List.ofFn fun i ↦ (z i).2)))) atTop (nhds 1)

/-- Definitional unfolding of `AchievesVLC`. -/
lemma achievesVLC_def [Fintype S] [Fintype X] (pSX : PMF (S × X))
    (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (R : ℝ) (D : Λ → ℝ)
    (c : VariableLengthCode X Xhat) :
    AchievesVLC pSX d S_sub R D c =
      (0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ piProb pSX n fun z ↦
        ((c.encode (List.ofFn fun i ↦ (z i).2)).length : ℝ) ≤ (n : ℝ) * R ∧
        ∀ l : Λ, MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
          (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
          (c.decode (c.encode (List.ofFn fun i ↦ (z i).2)))) atTop (nhds 1)) := rfl

/-- Characterization of `AchievesVLC`. -/
@[simp, grind =]
theorem achievesVLC_iff [Fintype S] [Fintype X] {pSX : PMF (S × X)}
    {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S} {R : ℝ} {D : Λ → ℝ}
    {c : VariableLengthCode X Xhat} :
    AchievesVLC pSX d S_sub R D c ↔
      0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ piProb pSX n fun z ↦
        ((c.encode (List.ofFn fun i ↦ (z i).2)).length : ℝ) ≤ (n : ℝ) * R ∧
        ∀ l : Λ, MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
          (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
          (c.decode (c.encode (List.ofFn fun i ↦ (z i).2)))) atTop (nhds 1) := Iff.rfl

/-- Operational achievability predicate for label-based codes: `c` achieves `(R, D)` for
`(S, X) ~ pSX` and `{(d_l, S_sub l)}_{l ∈ Λ}` given `cls(X)` if `0 ≤ R` and for every `ε > 0`, the
probability under `pSX^⊗n` that `|c.encodePair(X^n, U^n)| ≤ n R` and
`(S^n, X^n, c.decode(c.encodePair(X^n, U^n), U^n))` meets `(d_l, S_sub l, D l + ε)` for all
`l ∈ Λ` (with `U_i = cls(X_i)`) converges to `1` as `n → ∞`. -/
def AchievesLabelCode [Fintype S] [Fintype X] (pSX : PMF (S × X))
    (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) (R : ℝ) (D : Λ → ℝ)
    (c : LabelBasedCode X Xhat U) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ piProb pSX n fun z ↦
      ((c.encodePair (List.ofFn fun i ↦ (z i).2)
        (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) ≤ (n : ℝ) * R ∧
      ∀ l : Λ, MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
        (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
        (c.decode (c.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2)) (List.ofFn fun i ↦ cls (z i).2))) atTop (nhds 1)

/-- Definitional unfolding of `AchievesLabelCode`. -/
lemma achievesLabelCode_def [Fintype S] [Fintype X] (pSX : PMF (S × X))
    (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) (R : ℝ) (D : Λ → ℝ)
    (c : LabelBasedCode X Xhat U) :
    AchievesLabelCode pSX d S_sub cls R D c =
      (0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ piProb pSX n fun z ↦
        ((c.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) ≤ (n : ℝ) * R ∧
        ∀ l : Λ, MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
          (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
          (c.decode (c.encodePair (List.ofFn fun i ↦ (z i).2)
            (List.ofFn fun i ↦ cls (z i).2)) (List.ofFn fun i ↦ cls (z i).2)))
        atTop (nhds 1)) := rfl

/-- Characterization of `AchievesLabelCode`. -/
@[simp, grind =]
theorem achievesLabelCode_iff [Fintype S] [Fintype X] {pSX : PMF (S × X)}
    {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S} {cls : X → U} {R : ℝ} {D : Λ → ℝ}
    {c : LabelBasedCode X Xhat U} :
    AchievesLabelCode pSX d S_sub cls R D c ↔
      0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ piProb pSX n fun z ↦
        ((c.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) ≤ (n : ℝ) * R ∧
        ∀ l : Λ, MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
          (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
          (c.decode (c.encodePair (List.ofFn fun i ↦ (z i).2)
            (List.ofFn fun i ↦ cls (z i).2)) (List.ofFn fun i ↦ cls (z i).2)))
        atTop (nhds 1) := Iff.rfl

end AchievabilityDefs

section FiniteProductHelpers

variable {α β : Type*}

/-- Nonnegativity of `piProb`. -/
lemma piProb_nonneg [Fintype α] (p : PMF α) (n : ℕ) (P : (Fin n → α) → Prop) :
    0 ≤ piProb p n P := by
  classical
  rw [piProb_eq_sum]
  exact Finset.sum_nonneg fun z _ ↦ by
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- `piProb` is at most `1`. -/
lemma piProb_le_one [Fintype α] (p : PMF α) (n : ℕ) (P : (Fin n → α) → Prop) :
    piProb p n P ≤ 1 := by
  classical
  rw [piProb_eq_sum, ← (PMF.pi (fun _ : Fin n ↦ p)).sum_toReal_eq_one]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- Monotonicity of `piProb`. -/
lemma piProb_mono [Fintype α] (p : PMF α) (n : ℕ) {P Q : (Fin n → α) → Prop}
    (hPQ : ∀ z, P z → Q z) :
    piProb p n P ≤ piProb p n Q := by
  classical
  rw [piProb_eq_sum, piProb_eq_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hP : P z
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hP),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (hPQ z hP))]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hP h)]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- Complement identity `1 - piProb p n P = piProb p n (fun z ↦ ¬ P z)`. -/
lemma one_sub_piProb [Fintype α] (p : PMF α) (n : ℕ) (P : (Fin n → α) → Prop) :
    1 - piProb p n P = piProb p n (fun z ↦ ¬ P z) := by
  classical
  rw [piProb_eq_sum, piProb_eq_sum, ← (PMF.pi (fun _ : Fin n ↦ p)).sum_toReal_eq_one,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hP : P z <;> simp [hP]

/-- Event holding everywhere has `piProb = 1`. -/
lemma piProb_of_forall [Fintype α] (p : PMF α) (n : ℕ) {P : (Fin n → α) → Prop}
    (hP : ∀ z, P z) : piProb p n P = 1 := by
  classical
  rw [piProb_eq_sum, ← (PMF.pi (fun _ : Fin n ↦ p)).sum_toReal_eq_one]
  refine Finset.sum_congr rfl fun z _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hP z))

/-- Congruence of `piProb` under pointwise equivalence. -/
lemma piProb_congr [Fintype α] (p : PMF α) (n : ℕ) {P Q : (Fin n → α) → Prop}
    (hPQ : ∀ z, P z ↔ Q z) : piProb p n P = piProb p n Q :=
  le_antisymm (piProb_mono p n fun z h ↦ (hPQ z).mp h) (piProb_mono p n fun z h ↦ (hPQ z).mpr h)

/-- `piProb` of a conjunction converges to `1` when both marginal events converge to `1`. -/
theorem tendsto_piProb_and [Fintype α] (p : PMF α) (P Q : ∀ n : ℕ, (Fin n → α) → Prop)
    (hP : Tendsto (fun n : ℕ ↦ piProb p n (P n)) atTop (nhds 1))
    (hQ : Tendsto (fun n : ℕ ↦ piProb p n (Q n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ piProb p n fun z ↦ P n z ∧ Q n z) atTop (nhds 1) := by
  classical
  have hlo : ∀ n : ℕ,
      piProb p n (P n) + piProb p n (Q n) - 1 ≤ piProb p n fun z ↦ P n z ∧ Q n z := by
    intro n
    rw [piProb_eq_sum, piProb_eq_sum, piProb_eq_sum,
      ← (PMF.pi (fun _ : Fin n ↦ p)).sum_toReal_eq_one,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hnn : 0 ≤ (PMF.pi (fun _ : Fin n ↦ p) z).toReal := ENNReal.toReal_nonneg
    by_cases hpz : P n z <;> by_cases hqz : Q n z
    · simp only [hpz, hqz, and_self, ↓reduceIte]; linarith
    · simp only [hpz, hqz, and_false, ↓reduceIte]; linarith
    · simp only [hpz, hqz, false_and, ↓reduceIte]; linarith
    · simp only [hpz, hqz, and_self, ↓reduceIte]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ piProb p n (P n) + piProb p n (Q n) - 1) atTop (nhds 1) := by
    simpa using (hP.add hQ).sub (tendsto_const_nhds (x := (1 : ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (Eventually.of_forall hlo) (Eventually.of_forall fun n ↦ piProb_le_one p n _)

/-- `piProb` of a finite universal conjunction converges to `1`. -/
theorem tendsto_piProb_forall [Fintype α] {ι : Type*} [Finite ι] (p : PMF α)
    (P : ι → ∀ n : ℕ, (Fin n → α) → Prop)
    (hP : ∀ i : ι, Tendsto (fun n : ℕ ↦ piProb p n (P i n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ piProb p n fun z ↦ ∀ i : ι, P i n z) atTop (nhds 1) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfinset : ∀ s : Finset ι,
      Tendsto (fun n : ℕ ↦ piProb p n fun z ↦ ∀ i ∈ s, P i n z) atTop (nhds 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hconst : (fun n : ℕ ↦ piProb p n fun z ↦ ∀ i ∈ (∅ : Finset ι), P i n z) =
          fun _ ↦ (1 : ℝ) := by
        ext n
        exact piProb_of_forall p n fun z i hi ↦ False.elim (Finset.notMem_empty i hi)
      rw [hconst]
      exact tendsto_const_nhds
    | @insert a s _ ih =>
      have hconj := tendsto_piProb_and p (P a) (fun n z ↦ ∀ i ∈ s, P i n z) (hP a) ih
      refine hconj.congr fun n ↦ piProb_congr p n fun z ↦ ?_
      simp
  refine (hfinset Finset.univ).congr fun n ↦ piProb_congr p n fun z ↦ ?_
  simp

private lemma piSplit_toReal_local {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ (eqv (a, rest) k.1)).toReal = (μ (rest k)).toReal
  rw [hk]

/-- Expectation of a single coordinate observable under `μ^⊗n`. -/
lemma sum_pi_eval_mul [Fintype α] (n : ℕ) (μ : PMF α) (g : α → ℝ) (i : Fin n) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, piSplit_toReal_local μ i a rest]
    ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ μ)).sum_toReal_eq_one,
    mul_one]

private lemma sum_pi_pair_mul_local [Fintype α] {M : ℕ} (μ : PMF α) {m m' : Fin M}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  let j₀ : {j : Fin M // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin M // j ≠ m} → α),
      (PMF.pi (fun _ : Fin M ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m)
          (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal_local μ m a rest]
      ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : Fin M // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : Fin M // j ≠ m} → α,
      (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) (eqv2 (b, rest2))).toReal * G a (eqv2 (b, rest2) j₀) =
          ((μ b).toReal * G a b) * (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal_local μ j₀ b rest2]
        ring
    simp_rw [hs2, ← Finset.mul_sum, (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ)).sum_toReal_eq_one,
      mul_one]
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Variance identity `E[(∑ g(W_i))^2] = n * E[g(W_1)^2]` for zero-mean `g` under `μ^⊗n`. -/
lemma sum_pi_centered_sq [Fintype α] (n : ℕ) (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
  have hexp : ∀ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j)) :=
    fun w ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have houter : ∀ i : Fin n,
      (∑ w : Fin n → α, ∑ j : Fin n,
        (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
        ∑ a : α, (μ a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
          if j = i then ∑ a : α, (μ a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, ← sq]
        exact sum_pi_eval_mul n μ (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]
        rw [sum_pi_pair_mul_local μ hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (μ a).toReal * (μ b).toReal * (g a * g b)) =
            ((μ a).toReal * g a) * ∑ b : α, (μ b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, zero_mul]
    simp_rw [hpair]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Weak law of large numbers (two-sided Chebyshev concentration) for real observables on `p^⊗n`. -/
theorem wlln_abs_le [Fintype α] (p : PMF α) (f : α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      piProb p n fun w ↦
        |(∑ i : Fin n, f (w i)) - (n : ℝ) * (∑ a : α, (p a).toReal * f a)| ≤ (n : ℝ) * ε)
      atTop (nhds 1) := by
  classical
  set μ : ℝ := ∑ a : α, (p a).toReal * f a
  set g : α → ℝ := fun a ↦ f a - μ
  set v : ℝ := ∑ a : α, (p a).toReal * (g a) ^ 2
  have hg_mean : ∑ a : α, (p a).toReal * g a = 0 := by
    dsimp only [g]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, sub_self]
  have hlo : ∀ᶠ n : ℕ in atTop,
      1 - v / ((n : ℝ) * ε ^ 2) ≤
        piProb p n fun w ↦ |(∑ i : Fin n, f (w i)) - (n : ℝ) * μ| ≤ (n : ℝ) * ε := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfail_le : piProb p n (fun w ↦ ¬ (|(∑ i : Fin n, f (w i)) - (n : ℝ) * μ| ≤ (n : ℝ) * ε)) ≤
        v / ((n : ℝ) * ε ^ 2) := by
      rw [piProb_eq_sum]
      have hvar := sum_pi_centered_sq n p hg_mean
      have hpt : ∀ w : Fin n → α,
          (if ¬ (|(∑ i : Fin n, f (w i)) - (n : ℝ) * μ| ≤ (n : ℝ) * ε)
            then (PMF.pi (fun _ : Fin n ↦ p) w).toReal else 0) * ((n : ℝ) * ε) ^ 2 ≤
            (PMF.pi (fun _ : Fin n ↦ p) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 := fun w ↦ by
        by_cases hfail : ¬ (|(∑ i : Fin n, f (w i)) - (n : ℝ) * μ| ≤ (n : ℝ) * ε)
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hfail)]
          have hgt : (n : ℝ) * ε < |(∑ i : Fin n, f (w i)) - (n : ℝ) * μ| := not_le.mp hfail
          have hdiff : ∑ i : Fin n, g (w i) = (∑ i : Fin n, f (w i)) - (n : ℝ) * μ := by
            simp [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          have hsq : ((n : ℝ) * ε) ^ 2 ≤ (∑ i : Fin n, g (w i)) ^ 2 := by
            rw [hdiff, ← sq_abs ((∑ i : Fin n, f (w i)) - (n : ℝ) * μ)]
            exact sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hn_pos hε), abs_abs]; exact hgt.le)
          exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hfail h), zero_mul]
          exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      have hsum := (Finset.sum_le_sum fun w _ ↦ hpt w).trans_eq hvar
      rw [← Finset.sum_mul] at hsum
      rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hε))]
      nlinarith
    have h1 := one_sub_piProb p n (fun w ↦ |(∑ i : Fin n, f (w i)) - (n : ℝ) * μ| ≤ (n : ℝ) * ε)
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ 1 - v / ((n : ℝ) * ε ^ 2)) atTop (nhds 1) := by
    have ht : Tendsto (fun n : ℕ ↦ v / ((n : ℝ) * ε ^ 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (v / ε ^ 2) * (1 / (n : ℝ))) atTop (nhds 0) := by
        simpa [one_div] using
          (tendsto_const_nhds (x := v / ε ^ 2)).mul tendsto_one_div_atTop_nhds_zero_nat
      exact h0.congr fun n ↦ by rw [div_mul_div_comm, mul_one, mul_comm (ε ^ 2)]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlo
    (Eventually.of_forall fun n ↦ piProb_le_one p n _)

/-- One-sided lower weak law of large numbers on `p^⊗n`. -/
theorem wlln_ge_sub [Fintype α] (p : PMF α) (f : α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      piProb p n fun w ↦ (n : ℝ) * ((∑ a : α, (p a).toReal * f a) - ε) ≤ ∑ i : Fin n, f (w i))
      atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (wlln_abs_le p f hε) tendsto_const_nhds
    (Eventually.of_forall fun n ↦ piProb_mono p n fun w hw ↦ ?_)
    (Eventually.of_forall fun n ↦ piProb_le_one p n _)
  have h1 := (abs_le.mp hw).1
  linarith

/-- One-sided upper weak law of large numbers on `p^⊗n`. -/
theorem wlln_le_add [Fintype α] (p : PMF α) (f : α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      piProb p n fun w ↦ (∑ i : Fin n, f (w i)) ≤ (n : ℝ) * ((∑ a : α, (p a).toReal * f a) + ε))
      atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (wlln_abs_le p f hε) tendsto_const_nhds
    (Eventually.of_forall fun n ↦ piProb_mono p n fun w hw ↦ ?_)
    (Eventually.of_forall fun n ↦ piProb_le_one p n _)
  have h2 := (abs_le.mp hw).2
  linarith

end FiniteProductHelpers

section SubsequenceAndMultiplex

variable {α U : Type*}

/-- Sorted subsequence `x_J` of a `Fin n`-indexed tuple along `J : Finset (Fin n)`. -/
def subseqFinset {n : ℕ} (x : Fin n → α) (J : Finset (Fin n)) : List α :=
  (J.sort (· ≤ ·)).map x

/-- Definitional unfolding of `subseqFinset`. -/
lemma subseqFinset_def {n : ℕ} (x : Fin n → α) (J : Finset (Fin n)) :
    subseqFinset x J = (J.sort (· ≤ ·)).map x := rfl

/-- Length of `subseqFinset x J` equals `J.card`. -/
@[simp]
lemma subseqFinset_length {n : ℕ} (x : Fin n → α) (J : Finset (Fin n)) :
    (subseqFinset x J).length = J.card := by
  simp [subseqFinset]

/-- `Finset.sort` of `Finset.univ.filter p` equals
`(List.finRange n).filter (fun i ↦ decide (p i))`. -/
lemma sort_filter_univ_eq_finRange_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).sort (· ≤ ·) = (List.finRange n).filter (fun i ↦ decide (p i)) := by
  have h1 : ((Finset.univ.filter p).sort (· ≤ ·)).SortedLT := Finset.sortedLT_sort _
  have h2 : ((List.finRange n).filter (fun i ↦ decide (p i))).SortedLT :=
    List.sortedLT_iff_pairwise.mpr ((List.pairwise_lt_finRange n).filter _)
  refine h1.eq_of_mem_iff h2 fun i ↦ ?_
  simp

/-- Agreement of `subseqFinset` on `{i | u i = u₀}` with `subseqByLabel` on `List.ofFn`. -/
theorem subseqFinset_eq_subseqByLabel {n : ℕ} (x : Fin n → α) (u : Fin n → U) (u₀ : U) :
    subseqFinset x (by classical exact Finset.univ.filter fun i ↦ u i = u₀) =
      subseqByLabel (List.ofFn x) (List.ofFn u) u₀ := by
  classical
  induction n with
  | zero =>
    rw [subseqFinset_def, List.ofFn_zero, List.ofFn_zero, subseqByLabel_nil]
    have hemp : (Finset.univ.filter fun i : Fin 0 ↦ u i = u₀) = ∅ := by ext i; exact Fin.elim0 i
    rw [hemp, Finset.sort_empty]; rfl
  | succ n ih =>
    rw [subseqFinset_def, sort_filter_univ_eq_finRange_filter, List.finRange_succ,
      List.filter_cons, List.ofFn_succ, List.ofFn_succ]
    have hfilt_tail : ((List.finRange n).map Fin.succ).filter (fun i ↦ decide (u i = u₀)) =
        ((List.finRange n).filter (fun i ↦ decide (u i.succ = u₀))).map Fin.succ := by
      rw [List.filter_map]; rfl
    have hih := ih (fun i ↦ x i.succ) (fun i ↦ u i.succ)
    rw [subseqFinset_def, sort_filter_univ_eq_finRange_filter] at hih
    by_cases h0 : u 0 = u₀
    · simp only [decide_eq_true h0, ↓reduceIte, List.map_cons, hfilt_tail, List.map_map]
      rw [subseqByLabel_cons_of_eq _ _ _ h0, ← hih]; rfl
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, hfilt_tail, List.map_map]
      rw [subseqByLabel_cons_of_ne _ _ _ h0, ← hih]; rfl

/-- Interleave per-class lists `ys : U → List α` according to the label sequence `us : List U`,
consuming the next available element from `ys u` at each position carrying label `u` (falling back
to `dflt` if exhausted). -/
def interleaveByLabel [DecidableEq U] (dflt : α) :
    List U → (U → List α) → List α
  | [], _ => []
  | u :: us, ys =>
    match ys u with
    | [] => dflt :: interleaveByLabel dflt us ys
    | y :: rest => y :: interleaveByLabel dflt us (Function.update ys u rest)

/-- `interleaveByLabel` always outputs a list of the same length as `us`. -/
@[simp]
theorem interleaveByLabel_length [DecidableEq U] (dflt : α) (us : List U) (ys : U → List α) :
    (interleaveByLabel dflt us ys).length = us.length := by
  induction us generalizing ys with
  | nil => rfl
  | cons u us ih =>
    dsimp [interleaveByLabel]
    cases ys u with
    | nil => simp [ih]
    | cons y rest => simp [ih]

/-- Taking `subseqByLabel` of `interleaveByLabel dflt us ys` recovers `ys u` whenever every class
list `ys v` has length equal to `(us.filter (fun w ↦ decide (w = v))).length`. -/
theorem subseqByLabel_interleaveByLabel [DecidableEq U] (dflt : α) (us : List U)
    (ys : U → List α) (hlen : ∀ v : U, (ys v).length = (us.filter fun w ↦ decide (w = v)).length)
    (u : U) :
    subseqByLabel (interleaveByLabel dflt us ys) us u = ys u := by
  induction us generalizing ys with
  | nil =>
    have h0 : (ys u).length = 0 := by simpa using hlen u
    rw [interleaveByLabel, subseqByLabel_nil, List.length_eq_zero_iff.mp h0]
  | cons u' us ih =>
    have hu'_len : (ys u').length = (us.filter fun w ↦ decide (w = u')).length + 1 := by
      simpa [List.filter_cons] using hlen u'
    cases hys : ys u' with
    | nil =>
      rw [hys, List.length_nil] at hu'_len
      omega
    | cons y rest =>
      have hlen' : ∀ v : U,
          (Function.update ys u' rest v).length = (us.filter fun w ↦ decide (w = v)).length := by
        intro v
        by_cases hv : v = u'
        · subst hv
          rw [Function.update_self]
          rw [hys, List.length_cons] at hu'_len
          omega
        · rw [Function.update_of_ne hv]
          simpa [List.filter_cons, Ne.symm hv] using hlen v
      dsimp [interleaveByLabel]
      rw [hys]
      by_cases hu : u' = u
      · subst hu
        rw [subseqByLabel_cons_of_eq _ _ _ rfl, ih (Function.update ys u' rest) hlen',
          Function.update_self, hys]
      · rw [subseqByLabel_cons_of_ne _ _ _ hu, ih (Function.update ys u' rest) hlen',
          Function.update_of_ne (Ne.symm hu)]

end SubsequenceAndMultiplex

section Lemma2Distribution

variable {Ω S X U : Type*}

/-- Generic binomial-subsequence distribution formula for an i.i.d.\ process with PMF `p : PMF β`,
value projection `val : β → α`, and label projection `lbl : β → U`. -/
private lemma piProb_subseq_generic {α β : Type*} [Fintype β]
    (p : PMF β) (val : β → α) (lbl : β → U) (u : U) (q : ℝ) (P_cond : PMF α)
    (hq : q = ∑ b : β, by classical exact if lbl b = u then (p b).toReal else 0)
    (hcond : ∀ a : α,
      (∑ b : β, by classical exact if lbl b = u ∧ val b = a then (p b).toReal else 0) =
        q * (P_cond a).toReal) :
    ∀ (n : ℕ) (L : List α),
      piProb p n (fun z ↦
        subseqByLabel (List.ofFn fun i ↦ val (z i)) (List.ofFn fun i ↦ lbl (z i)) u = L) =
      if L.length ≤ n then
        (Nat.choose n L.length : ℝ) * q ^ L.length * (1 - q) ^ (n - L.length) *
          (L.map fun a ↦ (P_cond a).toReal).prod
      else 0 := by
  classical
  have hnotq : (∑ b : β, if lbl b = u then 0 else (p b).toReal) = 1 - q := by
    rw [hq, ← p.sum_toReal_eq_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h0 : lbl b = u <;> simp [h0]
  intro n
  induction n with
  | zero =>
    intro L
    rw [piProb_eq_sum]
    cases L with
    | nil => simp [PMF.pi_apply]
    | cons a as =>
      have hgt : ¬ (a :: as).length ≤ 0 := by simp
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hgt h)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hnil : subseqByLabel (List.ofFn fun i ↦ val (z i))
          (List.ofFn fun i ↦ lbl (z i)) u = [] := rfl
      rw [hnil]; simp
  | succ n ih =>
    intro L
    rw [piProb_eq_sum]
    have hsplit : (∑ z : Fin (n + 1) → β,
        if subseqByLabel (List.ofFn fun i ↦ val (z i)) (List.ofFn fun i ↦ lbl (z i)) u = L
        then (PMF.pi (fun _ : Fin (n + 1) ↦ p) z).toReal else 0) =
        ∑ b0 : β, (p b0).toReal *
          (∑ tail : Fin n → β,
            if (if lbl b0 = u then val b0 :: subseqByLabel (List.ofFn fun i ↦ val (tail i))
                (List.ofFn fun i ↦ lbl (tail i)) u
                else subseqByLabel (List.ofFn fun i ↦ val (tail i))
                  (List.ofFn fun i ↦ lbl (tail i)) u) = L
            then (PMF.pi (fun _ : Fin n ↦ p) tail).toReal else 0) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ β)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b0 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail _ ↦ ?_
      let z0 : Fin (n + 1) → β := Fin.cons b0 tail
      have hpi : (PMF.pi (fun _ : Fin (n + 1) ↦ p) z0).toReal =
          (p b0).toReal * (PMF.pi (fun _ : Fin n ↦ p) tail).toReal := by
        rw [PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succ, ENNReal.toReal_mul]; simp [z0]
      have hsub : subseqByLabel (List.ofFn fun i ↦ val (z0 i)) (List.ofFn fun i ↦ lbl (z0 i)) u =
          if lbl b0 = u then
            val b0 :: subseqByLabel (List.ofFn fun i ↦ val (tail i))
              (List.ofFn fun i ↦ lbl (tail i)) u
          else subseqByLabel (List.ofFn fun i ↦ val (tail i))
              (List.ofFn fun i ↦ lbl (tail i)) u := by
        rw [List.ofFn_succ, List.ofFn_succ]
        simp only [z0, Fin.cons_zero, Fin.cons_succ]
        by_cases h0 : lbl b0 = u
        · rw [subseqByLabel_cons_of_eq _ _ _ h0, ite_eq_left_iff.mpr fun h ↦ False.elim (h h0)]
        · rw [subseqByLabel_cons_of_ne _ _ _ h0, ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)]
      change (if subseqByLabel (List.ofFn fun i ↦ val (z0 i)) (List.ofFn fun i ↦ lbl (z0 i)) u = L
          then (PMF.pi (fun _ : Fin (n + 1) ↦ p) z0).toReal else 0) = _
      rw [hpi, hsub]
      split_ifs <;> ring
    rw [hsplit]
    cases L with
    | nil =>
      have hinner : ∀ b0 : β,
          (p b0).toReal *
            (∑ tail : Fin n → β,
              if (if lbl b0 = u then val b0 :: subseqByLabel (List.ofFn fun i ↦ val (tail i))
                  (List.ofFn fun i ↦ lbl (tail i)) u
                  else subseqByLabel (List.ofFn fun i ↦ val (tail i))
                    (List.ofFn fun i ↦ lbl (tail i)) u) = []
              then (PMF.pi (fun _ : Fin n ↦ p) tail).toReal else 0) =
          (if lbl b0 = u then 0 else (p b0).toReal) * (1 - q) ^ n := by
        intro b0
        by_cases h0 : lbl b0 = u
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          have hih := ih []
          rw [piProb_eq_sum] at hih
          rw [hih]; simp
      simp_rw [hinner, ← Finset.sum_mul, hnotq]
      simp [pow_succ']
    | cons a as =>
      have hinner : ∀ b0 : β,
          (p b0).toReal *
            (∑ tail : Fin n → β,
              if (if lbl b0 = u then val b0 :: subseqByLabel (List.ofFn fun i ↦ val (tail i))
                  (List.ofFn fun i ↦ lbl (tail i)) u
                  else subseqByLabel (List.ofFn fun i ↦ val (tail i))
                    (List.ofFn fun i ↦ lbl (tail i)) u) = a :: as
              then (PMF.pi (fun _ : Fin n ↦ p) tail).toReal else 0) =
          (if lbl b0 = u ∧ val b0 = a then (p b0).toReal else 0) *
            (if as.length ≤ n then
              (Nat.choose n as.length : ℝ) * q ^ as.length * (1 - q) ^ (n - as.length) *
                (as.map fun x ↦ (P_cond x).toReal).prod
            else 0) +
          (if lbl b0 = u then 0 else (p b0).toReal) *
            (if (a :: as).length ≤ n then
              (Nat.choose n (a :: as).length : ℝ) * q ^ (a :: as).length *
                (1 - q) ^ (n - (a :: as).length) *
                ((a :: as).map fun x ↦ (P_cond x).toReal).prod
            else 0) := by
        intro b0
        by_cases h0 : lbl b0 = u
        · simp only [h0, ↓reduceIte, zero_mul, add_zero, true_and]
          by_cases hpa : val b0 = a
          · simp only [hpa, ↓reduceIte, List.cons.injEq, true_and]
            have hih := ih as
            rw [piProb_eq_sum] at hih
            rw [hih]
          · simp [hpa]
        · simp only [h0, false_and, ↓reduceIte, zero_mul, zero_add]
          have hih := ih (a :: as)
          rw [piProb_eq_sum] at hih
          rw [hih]
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, hnotq]
      rw [show (∑ b0 : β, if lbl b0 = u ∧ val b0 = a then (p b0).toReal else 0) =
          q * (P_cond a).toReal from hcond a]
      set k := as.length
      set P_as := (as.map fun x ↦ (P_cond x).toReal).prod
      set p_a := (P_cond a).toReal
      have hlen_cons : (a :: as).length = k + 1 := rfl
      have hprod_cons : ((a :: as).map fun x ↦ (P_cond x).toReal).prod = p_a * P_as := rfl
      rw [hlen_cons, hprod_cons]
      by_cases hle : k + 1 ≤ n + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)]
        have hk_le : k ≤ n := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hk_le)]
        by_cases hk1_le : k + 1 ≤ n
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hk1_le)]
          have hsub : n - k = (n - (k + 1)) + 1 := by omega
          have hsub' : n + 1 - (k + 1) = n - k := by omega
          rw [hsub', hsub, pow_succ, pow_succ, Nat.choose_succ_succ, Nat.cast_add]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk1_le h), mul_zero, add_zero]
          have hkn : k = n := by omega
          subst hkn
          simp [pow_succ]; ring
      · have hk_not : ¬ k ≤ n := by omega
        have hk1_not : ¬ k + 1 ≤ n := by omega
        simp [hle, hk_not, hk1_not]

/-- Exact finite-length distribution formula for the class-$u$ subsequence
`(S_{J(n,u)}, X_{J(n,u)})` under `pSX^⊗n`. -/
theorem pi_subseqByLabel_prob_eq [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (cls : X → U) {u : U} (hu : 0 < labelProb pSX.toMeasure cls u)
    (n : ℕ) (L : List (S × X)) :
    piProb pSX n (fun z ↦ subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u = L) =
    if L.length ≤ n then
      (Nat.choose n L.length : ℝ) *
        (labelProb pSX.toMeasure cls u) ^ L.length *
        (1 - labelProb pSX.toMeasure cls u) ^ (n - L.length) *
        (L.map fun p ↦ (condLabelPMF pSX cls u p).toReal).prod
    else 0 := by
  classical
  refine piProb_subseq_generic pSX id (fun p : S × X ↦ cls p.2) u
    (labelProb pSX.toMeasure cls u) (condLabelPMF pSX cls u)
    (labelProb_toMeasure pSX cls u) (fun a ↦ ?_) n L
  rw [Finset.sum_eq_single a]
  · by_cases ha : cls a.2 = u
    · simp only [ha, id_eq, and_self, ↓reduceIte]
      rw [condLabelPMF_apply_of_eq pSX cls hu a.1 ha]
      exact (mul_div_cancel₀ _ hu.ne').symm
    · simp only [ha, id_eq, false_and, ↓reduceIte]
      rw [condLabelPMF_apply_of_ne pSX cls hu ha, ENNReal.toReal_zero, mul_zero]
  · intro p0 _ hp0; simp [hp0]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Exact probability of a list predicate `F` evaluated on `(S_{J(n,u)}, X_{J(n,u)})` under
`pSX^⊗n` as a binomial mixture over the class cardinality `k ∈ {0, ..., n}` of the fixed-length
probabilities under `P_u^⊗k`. -/
theorem piProb_subseqByLabel_eq_binomial_sum [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (cls : X → U) {u : U} (hu : 0 < labelProb pSX.toMeasure cls u)
    (n : ℕ) (F : List (S × X) → Prop) :
    piProb pSX n (fun z ↦ F (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u)) =
    ∑ k ∈ Finset.range (n + 1),
      ((Nat.choose n k : ℝ) * (labelProb pSX.toMeasure cls u) ^ k *
        (1 - labelProb pSX.toMeasure cls u) ^ (n - k)) *
      piProb (condLabelPMF pSX cls u) k (fun w ↦ F (List.ofFn w)) := by
  classical
  rw [piProb_eq_sum]
  let sub : (Fin n → S × X) → List (S × X) :=
    fun z ↦ subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u
  have hlen_le : ∀ z : Fin n → S × X, (sub z).length ≤ n := fun z ↦ by
    simpa using subseqByLabel_length_le (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u
  have hpart : (∑ z : Fin n → S × X,
        if F (sub z) then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ z : Fin n → S × X,
          if (sub z).length = k ∧ F (sub z)
          then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_eq_single (sub z).length]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le z))))
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfiber : (∑ z : Fin n → S × X,
        if (sub z).length = k ∧ F (sub z) then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0) =
      ∑ w : Fin k → S × X,
        if F (List.ofFn w) then piProb pSX n (fun z ↦ sub z = List.ofFn w) else 0 := by
    have hrhs : (∑ w : Fin k → S × X,
          if F (List.ofFn w) then piProb pSX n (fun z ↦ sub z = List.ofFn w) else 0) =
        ∑ z : Fin n → S × X,
          ∑ w : Fin k → S × X,
            if F (List.ofFn w) ∧ sub z = List.ofFn w
            then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0 := by
      simp_rw [piProb_eq_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hFw : F (List.ofFn w) <;> simp [hFw]
    rw [hrhs]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hlen : (sub z).length = k
    · let w₀ : Fin k → S × X := fun i ↦ (sub z)[i.1]'(hlen ▸ i.2)
      have hw₀ : List.ofFn w₀ = sub z := by
        apply List.ext_getElem <;> simp [w₀, hlen]
      rw [Finset.sum_eq_single w₀]
      · simp [hw₀, hlen]
      · intro w _ hne
        have hneL : sub z ≠ List.ofFn w := by
          rw [← hw₀]
          intro heq
          exact hne (List.ofFn_injective heq).symm
        simp [hneL]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hlen, false_and, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hneL : sub z ≠ List.ofFn w := fun heq ↦ hlen (by rw [heq, List.length_ofFn])
      simp [hneL]
  rw [hfiber, piProb_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hFw : F (List.ofFn w)
  · simp only [hFw, ↓reduceIte]
    rw [pi_subseqByLabel_prob_eq pSX cls hu n (List.ofFn w)]
    simp only [List.length_ofFn, hk_le, ↓reduceIte]
    have hprod : ((List.ofFn w).map fun p ↦ (condLabelPMF pSX cls u p).toReal).prod =
        (PMF.pi (fun _ : Fin k ↦ condLabelPMF pSX cls u) w).toReal := by
      rw [PMF.pi_apply, ENNReal.toReal_prod, List.map_ofFn, List.prod_ofFn]
      rfl
    rw [hprod]
  · simp [hFw]

/-- Direct corollary of Lemmas 2–3 on the canonical finite product space `pSX^⊗n`: if
`u ∈ activeLabels pSX.toMeasure cls` and `F : List (S × X) → Prop` holds with probability tending
to `1` under `(condLabelPMF pSX cls u)^⊗k` as `k → ∞`, then `F` evaluated on the class-$u$
subsequence `(S_{J(n,u)}, X_{J(n,u)})` holds with probability tending to `1` under `pSX^⊗n` as
`n → ∞`. -/
theorem tendsto_piProb_subseqByLabel [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (cls : X → U) {u : U} (hu : 0 < labelProb pSX.toMeasure cls u)
    (F : List (S × X) → Prop)
    (hF : Tendsto (fun k : ℕ ↦ piProb (condLabelPMF pSX cls u) k fun w ↦ F (List.ofFn w))
      atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦ F (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u))
      atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hF) (ε / 2) (half_pos hε)
  have hK_ge : ∀ k ≥ K, 1 - ε / 2 ≤ piProb (condLabelPMF pSX cls u) k fun w ↦ F (List.ofFn w) := by
    intro k hk
    have h := hK k hk
    rw [Real.dist_eq, abs_sub_lt_iff] at h
    linarith
  have hcard_grow : Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦
        K ≤ (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).length)
      atTop (nhds 1) := by
    have hwlln := wlln_ge_sub pSX (fun p : S × X ↦ if cls p.2 = u then (1 : ℝ) else 0) (half_pos hu)
    have hmean : (∑ a : S × X, (pSX a).toReal * (if cls a.2 = u then (1 : ℝ) else 0)) =
        labelProb pSX.toMeasure cls u := by
      rw [labelProb_toMeasure]
      refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    rw [hmean] at hwlln
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((K : ℝ) / (labelProb pSX.toMeasure cls u / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hwlln tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
    filter_upwards [eventually_ge_atTop N0] with n hn
    refine piProb_mono pSX n fun z hz ↦ ?_
    have hlen_sum : ((subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).length : ℝ) =
        ∑ i : Fin n, if cls (z i).2 = u then (1 : ℝ) else 0 := by
      rw [← subseqFinset_eq_subseqByLabel, subseqFinset_length, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hK_le : (K : ℝ) ≤
        (n : ℝ) * (labelProb pSX.toMeasure cls u - labelProb pSX.toMeasure cls u / 2) := by
      have h1 : (K : ℝ) / (labelProb pSX.toMeasure cls u / 2) < (n : ℝ) :=
        lt_of_lt_of_le hN0 (by exact_mod_cast hn)
      have h2 := (div_lt_iff₀ (half_pos hu)).mp h1
      linarith
    have hnat : (K : ℝ) ≤
        ((subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).length : ℝ) := by
      rw [hlen_sum]; linarith
    exact_mod_cast hnat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hcard_grow) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcard_ge : 1 - ε / 2 ≤
      piProb pSX n fun z ↦
        K ≤ (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).length := by
    have h := hN n hn
    rw [Real.dist_eq, abs_sub_lt_iff] at h
    linarith
  have hbinom_card : piProb pSX n (fun z ↦
        K ≤ (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).length) =
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose n k : ℝ) * (labelProb pSX.toMeasure cls u) ^ k *
          (1 - labelProb pSX.toMeasure cls u) ^ (n - k)) * (if K ≤ k then (1 : ℝ) else 0) := by
    rw [piProb_subseqByLabel_eq_binomial_sum pSX cls hu n (fun L ↦ K ≤ L.length)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    by_cases hk : K ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hk)]
      exact piProb_of_forall _ _ fun w ↦ by simpa using hk
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk h), piProb_eq_sum]
      refine Finset.sum_eq_zero fun w _ ↦ by simp [hk]
  have hle1 : piProb pSX n
      (fun z ↦ F (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u)) ≤ 1 :=
    piProb_le_one pSX n _
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith⟩
  rcases le_or_gt ε 2 with hε2 | hε2
  · have hpos : 0 ≤ 1 - ε / 2 := by linarith
    have h1 : (1 - ε / 2) * piProb pSX n (fun z ↦
          K ≤ (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).length) ≤
        piProb pSX n fun z ↦ F (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u) := by
      rw [hbinom_card, piProb_subseqByLabel_eq_binomial_sum pSX cls hu n F, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hq_le1 : labelProb pSX.toMeasure cls u ≤ 1 := by
        have hle : labelProb pSX.toMeasure cls u ≤ ∑ p : S × X, (pSX p).toReal := by
          rw [labelProb_toMeasure]
          exact Finset.sum_le_sum fun p _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
        rwa [pSX.sum_toReal_eq_one] at hle
      have hbw_nn : 0 ≤ (Nat.choose n k : ℝ) * (labelProb pSX.toMeasure cls u) ^ k *
          (1 - labelProb pSX.toMeasure cls u) ^ (n - k) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.le k))
          (pow_nonneg (sub_nonneg.mpr hq_le1) (n - k))
      by_cases hk : K ≤ k
      · simp only [hk, ↓reduceIte, mul_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hK_ge k hk) hbw_nn
      · simp only [hk, ↓reduceIte, mul_zero]
        exact mul_nonneg hbw_nn (piProb_nonneg _ _ _)
    have hprod : (1 - ε / 2) * (1 - ε / 2) ≤ (1 - ε / 2) * piProb pSX n (fun z ↦
        K ≤ (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).length) :=
      mul_le_mul_of_nonneg_left hcard_ge hpos
    have hlt : 1 - ε < (1 - ε / 2) * (1 - ε / 2) := by nlinarith
    linarith
  · have hnn := piProb_nonneg pSX n
      (fun z ↦ F (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u))
    linarith

private lemma measure_eq_of_singleton_cl {γ : Type*} [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {μ ν : Measure γ} (h : ∀ a : γ, μ {a} = ν {a}) : μ = ν := by
  classical
  ext A _
  let sA : Finset γ := A.toFinite.toFinset
  have hA : A = ⋃ a ∈ sA, ({a} : Set γ) := by ext a; simp [sA]
  rw [hA, measure_biUnion_finset (fun _ _ _ _ h' ↦ Set.disjoint_singleton.mpr h')
    (fun a _ ↦ measurableSet_singleton a),
    measure_biUnion_finset (fun _ _ _ _ h' ↦ Set.disjoint_singleton.mpr h')
    (fun a _ ↦ measurableSet_singleton a)]
  exact Finset.sum_congr rfl fun a _ ↦ h a

private lemma map_pi_singleton_toReal {Ω β γ : Type*} [Fintype β]
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} {n : ℕ}
    (p : PMF β) (g : Ω → Fin n → β) (hg : Measurable g)
    (hlaw : P.map g = (PMF.pi (fun _ : Fin n ↦ p)).toMeasure)
    (f : (Fin n → β) → γ) (hf : Measurable f) (y : γ) :
    (P.map (f ∘ g) {y}).toReal = piProb p n (fun z ↦ f z = y) := by
  classical
  rw [← Measure.map_map hf hg, hlaw, Measure.map_apply hf (measurableSet_singleton y),
    PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun z _ ↦ by
      by_cases hz : z ∈ f ⁻¹' {y}
      · rw [Set.indicator_of_mem hz]; exact PMF.apply_ne_top _ z
      · rw [Set.indicator_of_notMem hz]; exact ENNReal.zero_ne_top),
    piProb_eq_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : f z = y
  · have hm : z ∈ f ⁻¹' {y} := hz
    rw [Set.indicator_of_mem hm, ite_eq_left_iff.mpr fun h ↦ False.elim (h hz)]
  · have hm : z ∉ f ⁻¹' {y} := hz
    rw [Set.indicator_of_notMem hm, ENNReal.toReal_zero,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)]

/-- Subsequence-by-label distribution equivalence: for $n \ge 1$, $u \in \bar{\mathcal{U}}$,
an i.i.d.\ process $\{(S_i, X_i)\}_{i=1}^n \sim p_{SX}^{\otimes n}$ with random index set
$J = \{i \in \mathrm{Fin}\, n \mid c(X_i) = u\}$, and an i.i.d.\ process
$\{(T_i, Y_i, c(X_i))\}_{i=1}^n$ where each $(T_i, Y_i) \sim P_u$ is independent of $c(X_i)$, the
random lists $(S_J, X_J)$ and $(T_J, Y_J)$ are identically distributed. -/
theorem subseqByLabel_identDistrib_condLabelPMF [Fintype S] [Fintype X] [Finite U]
    [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pSX : PMF (S × X)) (cls : X → U) {u : U} (hu : 0 < labelProb pSX.toMeasure cls u)
    (n : ℕ) {P : Measure Ω} [IsProbabilityMeasure P]
    (SX : Fin n → Ω → S × X) (TY : Fin n → Ω → S × X)
    (hSX_meas : ∀ i, Measurable (SX i)) (hTY_meas : ∀ i, Measurable (TY i))
    (hSX_law : P.map (fun ω i ↦ SX i ω) = (PMF.pi (fun _ : Fin n ↦ pSX)).toMeasure)
    (hTY_iid : iIndepFun (fun i ω ↦ (TY i ω, cls (SX i ω).2)) P)
    (hTY_ind : ∀ i, IndepFun (TY i) (fun ω ↦ cls (SX i ω).2) P)
    (hTY_law : ∀ i, P.map (TY i) = (condLabelPMF pSX cls u).toMeasure) :
    ∀ [MeasurableSpace (List (S × X))] [MeasurableSingletonClass (List (S × X))],
      IdentDistrib
        (fun ω ↦ subseqByLabel (List.ofFn fun i ↦ SX i ω) (List.ofFn fun i ↦ cls (SX i ω).2) u)
        (fun ω ↦ subseqByLabel (List.ofFn fun i ↦ TY i ω) (List.ofFn fun i ↦ cls (SX i ω).2) u)
        P P := by
  intro _ _
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have hcls_meas : Measurable cls := fun A _ ↦ (A.preimage cls).toFinite.measurableSet
  have hU_meas : ∀ i : Fin n, Measurable (fun ω ↦ cls (SX i ω).2) := fun i ↦
    hcls_meas.comp (measurable_snd.comp (hSX_meas i))
  have hSX_vec : Measurable (fun ω (i : Fin n) ↦ SX i ω) := Measurable.of_eval hSX_meas
  have hTYU_vec : Measurable (fun ω (i : Fin n) ↦ (TY i ω, cls (SX i ω).2)) :=
    Measurable.of_eval fun i ↦ (hTY_meas i).prodMk (hU_meas i)
  have hfin_SX : Measurable (fun z : Fin n → S × X ↦
      subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u) :=
    fun A _ ↦ (A.preimage _).toFinite.measurableSet
  have hfin_TY : Measurable (fun z : Fin n → (S × X) × U ↦
      subseqByLabel (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2) u) :=
    fun A _ ↦ (A.preimage _).toFinite.measurableSet
  have hmeas_list_SX : Measurable (fun ω ↦
      subseqByLabel (List.ofFn fun i ↦ SX i ω) (List.ofFn fun i ↦ cls (SX i ω).2) u) :=
    hfin_SX.comp hSX_vec
  have hmeas_list_TY : Measurable (fun ω ↦
      subseqByLabel (List.ofFn fun i ↦ TY i ω) (List.ofFn fun i ↦ cls (SX i ω).2) u) :=
    hfin_TY.comp hTYU_vec
  refine ⟨hmeas_list_SX.aemeasurable, hmeas_list_TY.aemeasurable, ?_⟩
  let pU : PMF U := pSX.map (cls ∘ Prod.snd)
  let pTYU : PMF ((S × X) × U) :=
    PMF.ofFintype (fun q : (S × X) × U ↦ condLabelPMF pSX cls u q.1 * pU q.2) (by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a : S × X, ∑ b : U, condLabelPMF pSX cls u a * pU b =
          condLabelPMF pSX cls u a := fun a ↦ by
        rw [← Finset.mul_sum, (tsum_fintype pU).symm.trans pU.tsum_coe, mul_one]
      simp_rw [h1]
      exact (tsum_fintype _).symm.trans (condLabelPMF pSX cls u).tsum_coe)
  have hU_law : ∀ i : Fin n, P.map (fun ω ↦ cls (SX i ω).2) = pU.toMeasure := fun i ↦ by
    have hproj : Measurable (fun z : Fin n → S × X ↦ cls (z i).2) :=
      fun A _ ↦ (A.preimage _).toFinite.measurableSet
    have h1 : P.map (fun ω ↦ cls (SX i ω).2) =
        (PMF.pi (fun _ : Fin n ↦ pSX)).toMeasure.map (fun z : Fin n → S × X ↦ cls (z i).2) := by
      rw [← hSX_law, Measure.map_map hproj hSX_vec]; rfl
    rw [h1, PMF.toMeasure_map _ _ hproj]
    congr 1
    ext v
    rw [PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
    have hpi_ne : ∀ z : Fin n → S × X, PMF.pi (fun _ : Fin n ↦ pSX) z ≠ ⊤ := fun z ↦
      PMF.apply_ne_top _ z
    have hreal : (∑ z : Fin n → S × X,
          if v = cls (z i).2 then PMF.pi (fun _ : Fin n ↦ pSX) z else 0).toReal =
        (∑ p : S × X, if v = cls p.2 then pSX p else 0).toReal := by
      rw [ENNReal.toReal_sum (fun z _ ↦ by split_ifs; exacts [hpi_ne z, ENNReal.zero_ne_top]),
        ENNReal.toReal_sum (fun p _ ↦ by
          split_ifs; exacts [pSX.apply_ne_top p, ENNReal.zero_ne_top])]
      have hl : (∑ z : Fin n → S × X,
            (if v = cls (z i).2 then PMF.pi (fun _ : Fin n ↦ pSX) z else 0).toReal) =
          ∑ z : Fin n → S × X, (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal *
            (fun p : S × X ↦ if v = cls p.2 then (1 : ℝ) else 0) (z i) :=
        Finset.sum_congr rfl fun z _ ↦ by
          by_cases h : v = cls (z i).2 <;> simp [h]
      rw [hl, sum_pi_eval_mul n pSX (fun p : S × X ↦ if v = cls p.2 then (1 : ℝ) else 0) i]
      exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : v = cls p.2 <;> simp [h]
    exact (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.sum_ne_top.mpr fun z _ ↦ by split_ifs; exacts [hpi_ne z, ENNReal.zero_ne_top])
      (ENNReal.sum_ne_top.mpr fun p _ ↦ by
        split_ifs; exacts [pSX.apply_ne_top p, ENNReal.zero_ne_top])).mp hreal
  have hTYU_law : P.map (fun ω i ↦ (TY i ω, cls (SX i ω).2)) =
      (PMF.pi (fun _ : Fin n ↦ pTYU)).toMeasure := by
    have hpair_law : ∀ i : Fin n, P.map (fun ω ↦ (TY i ω, cls (SX i ω).2)) = pTYU.toMeasure := by
      intro i
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hTY_meas i).aemeasurable
        (hU_meas i).aemeasurable).mp (hTY_ind i), hTY_law i, hU_law i]
      refine measure_eq_of_singleton_cl fun ⟨a, b⟩ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ (a, b) (measurableSet_singleton _),
        ← Set.singleton_prod_singleton, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ a (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ b (measurableSet_singleton _)]
      rfl
    refine measure_eq_of_singleton_cl fun f ↦ ?_
    rw [Measure.map_apply hTYU_vec (measurableSet_singleton f),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f), PMF.pi_apply]
    have hpre : (fun ω (i : Fin n) ↦ (TY i ω, cls (SX i ω).2)) ⁻¹' {f} =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)), (fun ω ↦ (TY i ω, cls (SX i ω).2)) ⁻¹' {f i} := by
      ext ω; simp [funext_iff]
    rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hTY_iid) Finset.univ
      (fun i _ ↦ measurableSet_singleton (f i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply ((hTY_meas i).prodMk (hU_meas i)) (measurableSet_singleton (f i)),
      hpair_law i, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (f i))]
  have hpU_u : (pU u).toReal = labelProb pSX.toMeasure cls u := by
    dsimp only [pU]
    rw [PMF.map_apply, tsum_fintype, labelProb_toMeasure,
      ENNReal.toReal_sum (fun p _ ↦ by
        split_ifs; exacts [pSX.apply_ne_top p, ENNReal.zero_ne_top])]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : cls p.2 = u
    · simp [hp]
    · have hne : u ≠ cls p.2 := Ne.symm hp; simp [hp, hne]
  have haux_TYU : ∀ (m : ℕ) (M : List (S × X)),
      piProb pTYU m (fun z ↦
        subseqByLabel (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2) u = M) =
      if M.length ≤ m then
        (Nat.choose m M.length : ℝ) * (labelProb pSX.toMeasure cls u) ^ M.length *
          (1 - labelProb pSX.toMeasure cls u) ^ (m - M.length) *
          (M.map fun p ↦ (condLabelPMF pSX cls u p).toReal).prod
      else 0 := by
    refine piProb_subseq_generic pTYU Prod.fst Prod.snd u
      (labelProb pSX.toMeasure cls u) (condLabelPMF pSX cls u) ?_ ?_
    · rw [Fintype.sum_prod_type]
      have h1 : ∀ a : S × X, (∑ b : U, if b = u then (pTYU (a, b)).toReal else 0) =
          (condLabelPMF pSX cls u a).toReal * labelProb pSX.toMeasure cls u := fun a ↦ by
        rw [Finset.sum_eq_single u]
        · simp [pTYU, ENNReal.toReal_mul, hpU_u]
        · intro b _ hb; simp [hb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      simp_rw [h1, ← Finset.sum_mul, (condLabelPMF pSX cls u).sum_toReal_eq_one, one_mul]
    · intro a
      rw [Finset.sum_eq_single (a, u)]
      · simp [pTYU, ENNReal.toReal_mul, hpU_u, mul_comm]
      · rintro ⟨a', b'⟩ _ hne
        by_cases h : b' = u ∧ a' = a
        · exact False.elim (hne (Prod.ext h.2 h.1))
        · simp [h]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hL_eq : ∀ L : List (S × X),
      P.map (fun ω ↦ subseqByLabel (List.ofFn fun i ↦ SX i ω)
        (List.ofFn fun i ↦ cls (SX i ω).2) u) {L} =
      P.map (fun ω ↦ subseqByLabel (List.ofFn fun i ↦ TY i ω)
        (List.ofFn fun i ↦ cls (SX i ω).2) u) {L} := by
    intro L
    have h1 := map_pi_singleton_toReal pSX (fun ω i ↦ SX i ω) hSX_vec hSX_law _ hfin_SX L
    have h2 := map_pi_singleton_toReal pTYU (fun ω i ↦ (TY i ω, cls (SX i ω).2)) hTYU_vec
      hTYU_law _ hfin_TY L
    rw [pi_subseqByLabel_prob_eq pSX cls hu n L] at h1
    rw [haux_TYU n L] at h2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h1.trans h2.symm)
  let S_lists : Finset (List (S × X)) :=
    (Finset.range (n + 1)).biUnion fun k ↦
      Finset.univ.image fun w : Fin k → S × X ↦ List.ofFn w
  have hsupp_len : ∀ (f : Ω → List (S × X)), Measurable f → (∀ ω, (f ω).length ≤ n) →
      P.map f (S_lists : Set (List (S × X)))ᶜ = 0 := by
    intro f hf hlen
    rw [Measure.map_apply hf S_lists.finite_toSet.measurableSet.compl]
    have hemp : f ⁻¹' (S_lists : Set (List (S × X)))ᶜ = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_not, S_lists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      refine ⟨(f ω).length, Nat.lt_succ_of_le (hlen ω), fun i : Fin (f ω).length ↦ (f ω)[i.1],
        Finset.mem_univ _, ?_⟩
      apply List.ext_getElem <;> simp
    rw [hemp, measure_empty]
  have hsupp_SX := hsupp_len _ hmeas_list_SX fun ω ↦ by
    simpa using subseqByLabel_length_le (List.ofFn fun i ↦ SX i ω)
      (List.ofFn fun i ↦ cls (SX i ω).2) u
  have hsupp_TY := hsupp_len _ hmeas_list_TY fun ω ↦ by
    simpa using subseqByLabel_length_le (List.ofFn fun i ↦ TY i ω)
      (List.ofFn fun i ↦ cls (SX i ω).2) u
  ext A _
  have hdecomp : ∀ (μ : Measure (List (S × X))), μ (S_lists : Set (List (S × X)))ᶜ = 0 →
      μ A = ∑ L ∈ S_lists.filter (· ∈ A), μ {L} := by
    intro μ hμ0
    have hsplit : μ A = μ (A ∩ (S_lists : Set (List (S × X)))) +
        μ (A \ (S_lists : Set (List (S × X)))) :=
      (measure_inter_add_sdiff A S_lists.finite_toSet.measurableSet).symm
    have h2 : μ (A \ (S_lists : Set (List (S × X)))) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl A _) hμ0
    rw [hsplit, h2, add_zero]
    have hset : A ∩ (S_lists : Set (List (S × X))) =
        ⋃ L ∈ S_lists.filter (· ∈ A), ({L} : Set (List (S × X))) := by
      ext L; simp [and_comm]
    rw [hset, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a)]
  rw [hdecomp _ hsupp_SX, hdecomp _ hsupp_TY]
  exact Finset.sum_congr rfl fun L _ ↦ hL_eq L

end Lemma2Distribution

section Lemma3AsymLength

variable {Ω α : Type*}

/-- Asymptotic random-block-length convergence: let $\{Y_i\}_{i=0}^\infty$ be an i.i.d.\
sequence of $\alpha$-valued random variables, and for each $n$ let $J(n)$ be a random subset of
a finite subset $B(n) \subset \mathbb{N}$ independent of $\{Y_i\}$. If
$\lim_{n \to \infty} \Pr[|J(n)| > k] = 1$ for every $k \in \mathbb{N}$ and
$\lim_{k \to \infty} \Pr[Y_{[0:k)} \in G] = 1$ for $G \subseteq \alpha^*$ whose $k$-ary slice
$\{w \in \alpha^k \mid \mathrm{ofFn}(w) \in G\}$ is measurable for each $k$, then
$\lim_{n \to \infty} \Pr[Y_{J(n)} \in G] = 1$. -/
theorem tendsto_prob_subseq_of_indep [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → α} (hY_meas : ∀ i, Measurable (Y i))
    (hY_ind : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {J : ℕ → Ω → Finset ℕ} (hJ_meas : ∀ n, Measurable (J n))
    {B : ℕ → Finset ℕ} (hJ_sub : ∀ n ω, J n ω ⊆ B n)
    (hJ_ind : ∀ n, IndepFun (J n) (fun ω (i : ℕ) ↦ Y i ω) P)
    (hJ_grow : ∀ k : ℕ, Tendsto (fun n ↦ P.real {ω | k < (J n ω).card}) atTop (nhds 1))
    (G : Set (List α))
    (hG_meas : ∀ k : ℕ, MeasurableSet {w : Fin k → α | List.ofFn w ∈ G})
    (hG_lim : Tendsto (fun k ↦ P.real {ω | (List.ofFn fun i : Fin k ↦ Y i.1 ω) ∈ G})
      atTop (nhds 1)) :
    Tendsto (fun n ↦ P.real {ω | (((J n ω).sort (· ≤ ·)).map fun i ↦ Y i ω) ∈ G})
      atTop (nhds 1) := by
  classical
  have hY_vec : Measurable (fun ω (i : ℕ) ↦ Y i ω) := Measurable.of_eval hY_meas
  have hident_sort : ∀ s : Finset ℕ,
      P {ω | ((s.sort (· ≤ ·)).map fun i ↦ Y i ω) ∈ G} =
        P {ω | (List.ofFn fun i : Fin s.card ↦ Y i.1 ω) ∈ G} := by
    intro s
    set k := s.card
    let e : Fin k ↪o ℕ := s.orderEmbOfFin rfl
    have hmap_eq : ∀ ω, ((s.sort (· ≤ ·)).map fun i ↦ Y i ω) =
        List.ofFn (fun i : Fin k ↦ Y (e i) ω) := fun ω ↦ by
      rw [← Finset.listMap_orderEmbOfFin_finRange s rfl, List.map_map, List.ofFn_eq_map]
      rfl
    have hm1 : Measurable (fun ω (i : Fin k) ↦ Y (e i) ω) :=
      Measurable.of_eval fun i ↦ hY_meas (e i)
    have hm2 : Measurable (fun ω (i : Fin k) ↦ Y i.1 ω) :=
      Measurable.of_eval fun i : Fin k ↦ hY_meas i.1
    have hlaw_e : P.map (fun ω (i : Fin k) ↦ Y (e i) ω) =
        P.map (fun ω (i : Fin k) ↦ Y i.1 ω) := by
      have hi1 : iIndepFun (fun i : Fin k ↦ Y (e i)) P := hY_ind.precomp e.injective
      have hi2 : iIndepFun (fun i : Fin k ↦ Y i.1) P := hY_ind.precomp Fin.val_injective
      have hprod1 : P.map (fun ω (i : Fin k) ↦ Y (e i) ω) =
          Measure.pi fun i : Fin k ↦ P.map (Y (e i)) :=
        (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hY_meas (e i)).aemeasurable).mp hi1
      have hprod2 : P.map (fun ω (i : Fin k) ↦ Y i.1 ω) =
          Measure.pi fun i : Fin k ↦ P.map (Y i.1) :=
        (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin k ↦ (hY_meas i.1).aemeasurable).mp hi2
      rw [hprod1, hprod2]
      refine congrArg Measure.pi (funext fun i ↦ ?_)
      exact (hY_ident (e i)).map_eq.trans (hY_ident i.1).map_eq.symm
    have hset1 : {ω | ((s.sort (· ≤ ·)).map fun i ↦ Y i ω) ∈ G} =
        (fun ω (i : Fin k) ↦ Y (e i) ω) ⁻¹' {w : Fin k → α | List.ofFn w ∈ G} := by
      ext ω; simp [hmap_eq]
    have hset2 : {ω | (List.ofFn fun i : Fin k ↦ Y i.1 ω) ∈ G} =
        (fun ω (i : Fin k) ↦ Y i.1 ω) ⁻¹' {w : Fin k → α | List.ofFn w ∈ G} := rfl
    rw [hset1, hset2, ← Measure.map_apply hm1 (hG_meas k), ← Measure.map_apply hm2 (hG_meas k),
      hlaw_e]
  have hmeas_s : ∀ s : Finset ℕ,
      MeasurableSet {f : ℕ → α | ((s.sort (· ≤ ·)).map f) ∈ G} := by
    intro s
    set k := s.card
    let e : Fin k ↪o ℕ := s.orderEmbOfFin rfl
    have hset : {f : ℕ → α | ((s.sort (· ≤ ·)).map f) ∈ G} =
        (fun (f : ℕ → α) (i : Fin k) ↦ f (e i)) ⁻¹' {w : Fin k → α | List.ofFn w ∈ G} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [← Finset.listMap_orderEmbOfFin_finRange s rfl, List.map_map, List.ofFn_eq_map]
      rfl
    rw [hset]
    exact (Measurable.of_eval fun i ↦ measurable_pi_apply (e i)) (hG_meas k)
  have hprob_decomp : ∀ n : ℕ,
      P.real {ω | (((J n ω).sort (· ≤ ·)).map fun i ↦ Y i ω) ∈ G} =
        ∑ s ∈ (B n).powerset,
          P.real (J n ⁻¹' {s}) * P.real {ω | (List.ofFn fun i : Fin s.card ↦ Y i.1 ω) ∈ G} := by
    intro n
    let E : Finset ℕ → Set Ω := fun s ↦
      J n ⁻¹' {s} ∩ (fun ω (i : ℕ) ↦ Y i ω) ⁻¹' {f : ℕ → α | ((s.sort (· ≤ ·)).map f) ∈ G}
    have hunion : {ω | (((J n ω).sort (· ≤ ·)).map fun i ↦ Y i ω) ∈ G} =
        ⋃ s ∈ (B n).powerset, E s := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Finset.mem_powerset]
      exact ⟨fun h ↦ ⟨J n ω, hJ_sub n ω, rfl, h⟩, fun ⟨_, _, hs, h⟩ ↦ hs ▸ h⟩
    have hdisj : Set.PairwiseDisjoint ((B n).powerset : Set (Finset ℕ)) E := by
      intro s₁ _ s₂ _ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
      exact (Set.mem_singleton_iff.mp h1.1).symm.trans (Set.mem_singleton_iff.mp h2.1)
    rw [hunion, Measure.real,
      measure_biUnion_finset hdisj
        (fun s _ ↦ (hJ_meas n (measurableSet_singleton s)).inter (hY_vec (hmeas_s s))),
      ENNReal.toReal_sum (fun s _ ↦ measure_ne_top P _)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [(hJ_ind n).measure_inter_preimage_eq_mul {s} _ (measurableSet_singleton s) (hmeas_s s),
      ENNReal.toReal_mul]
    have hEq : P ((fun ω (i : ℕ) ↦ Y i ω) ⁻¹' {f : ℕ → α | ((s.sort (· ≤ ·)).map f) ∈ G}) =
        P {ω | (List.ofFn fun i : Fin s.card ↦ Y i.1 ω) ∈ G} := hident_sort s
    rw [hEq]; rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hG_lim) (ε / 2) (half_pos hε)
  have hK_ge : ∀ k > K, 1 - ε / 2 ≤ P.real {ω | (List.ofFn fun i : Fin k ↦ Y i.1 ω) ∈ G} := by
    intro k hk
    have h := hK k (le_of_lt hk)
    rw [Real.dist_eq, abs_sub_lt_iff] at h
    linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hJ_grow K)) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hgrow_ge : 1 - ε / 2 ≤ P.real {ω | K < (J n ω).card} := by
    have h := hN n hn
    rw [Real.dist_eq, abs_sub_lt_iff] at h
    linarith
  have hgrow_decomp : P.real {ω | K < (J n ω).card} =
      ∑ s ∈ (B n).powerset, if K < s.card then P.real (J n ⁻¹' {s}) else 0 := by
    let E' : Finset ℕ → Set Ω := fun s ↦ J n ⁻¹' {s}
    have hu : {ω | K < (J n ω).card} =
        ⋃ s ∈ (B n).powerset.filter (fun s ↦ K < s.card), E' s := by
      ext ω
      simp only [E', Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h ↦ ⟨J n ω, ⟨hJ_sub n ω, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, hs⟩ ↦ hs ▸ h⟩
    have hdisj' : Set.PairwiseDisjoint ((B n).powerset.filter (fun s ↦ K < s.card) : Set (Finset ℕ))
        E' := fun s₁ _ s₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
    rw [hu, Measure.real,
      measure_biUnion_finset hdisj' (fun s _ ↦ hJ_meas n (measurableSet_singleton s)),
      ENNReal.toReal_sum (fun s _ ↦ measure_ne_top P _), Finset.sum_filter]
    rfl
  have hle1 : P.real {ω | (((J n ω).sort (· ≤ ·)).map fun i ↦ Y i ω) ∈ G} ≤ 1 := by
    rw [Measure.real, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith⟩
  rcases le_or_gt ε 2 with hε2 | hε2
  · have hpos : 0 ≤ 1 - ε / 2 := by linarith
    have hbound : (1 - ε / 2) * P.real {ω | K < (J n ω).card} ≤
        P.real {ω | (((J n ω).sort (· ≤ ·)).map fun i ↦ Y i ω) ∈ G} := by
      rw [hprob_decomp n, hgrow_decomp, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      by_cases hs : K < s.card
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs), mul_comm]
        exact mul_le_mul_of_nonneg_left (hK_ge s.card hs) ENNReal.toReal_nonneg
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hs h), mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hprod : (1 - ε / 2) * (1 - ε / 2) ≤ (1 - ε / 2) * P.real {ω | K < (J n ω).card} :=
      mul_le_mul_of_nonneg_left hgrow_ge hpos
    have hlt : 1 - ε < (1 - ε / 2) * (1 - ε / 2) := by nlinarith
    linarith
  · have hnn : 0 ≤ P.real {ω | (((J n ω).sort (· ≤ ·)).map fun i ↦ Y i ω) ∈ G} :=
      ENNReal.toReal_nonneg
    linarith

end Lemma3AsymLength

section Lemma4Fidelity

variable {S X Xhat U : Type*}

private lemma sum_subseqFinset_fidelity_eq {n : ℕ} (d : X → Xhat → ℝ) (S_star : Set S) (δ : ℝ)
    (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat) (J : Finset (Fin n)) :
    MeetsFidelityCriterion d S_star δ (subseqFinset s J) (subseqFinset x J) (subseqFinset xhat J) ↔
      (∑ i ∈ J, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) ≤ 0 := by
  classical
  let k := J.card
  let e : Fin k ↪o Fin n := J.orderEmbOfFin rfl
  have hs_eq : subseqFinset s J = List.ofFn (fun i : Fin k ↦ s (e i)) := by
    rw [subseqFinset_def, ← Finset.listMap_orderEmbOfFin_finRange J rfl, List.map_map,
      List.ofFn_eq_map]; rfl
  have hx_eq : subseqFinset x J = List.ofFn (fun i : Fin k ↦ x (e i)) := by
    rw [subseqFinset_def, ← Finset.listMap_orderEmbOfFin_finRange J rfl, List.map_map,
      List.ofFn_eq_map]; rfl
  have hxhat_eq : subseqFinset xhat J = List.ofFn (fun i : Fin k ↦ xhat (e i)) := by
    rw [subseqFinset_def, ← Finset.listMap_orderEmbOfFin_finRange J rfl, List.map_map,
      List.ofFn_eq_map]; rfl
  rw [hs_eq, hx_eq, hxhat_eq, meetsFidelityCriterion_ofFn, meetsFidelityCriterionFn_def]
  have hsum : (∑ i : Fin k, S_star.indicator (fun _ ↦ d (x (e i)) (xhat (e i)) - δ) (s (e i))) =
      ∑ j ∈ J, S_star.indicator (fun _ ↦ d (x j) (xhat j) - δ) (s j) := by
    rw [← Finset.image_orderEmbOfFin_univ J rfl, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
  rw [hsum]

/-- Index finset `{i : Fin n | s i ∈ S_star}` of coordinates belonging to `S_star`. -/
def subsourceFinset {n : ℕ} (S_star : Set S) (s : Fin n → S) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ s i ∈ S_star

private lemma fidelity_sum_partition_eq [Fintype U] {n : ℕ}
    (d : X → Xhat → ℝ) (S_star : Set S) (δ : ℝ)
    (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat)
    (J : U → Finset (Fin n))
    (hJ_disj : Pairwise (Function.onFun Disjoint J))
    (hJ_cover : Finset.univ.biUnion J = Finset.univ) :
    (∑ i : Fin n, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) =
      (∑ u : U, ∑ i ∈ J u ∩ subsourceFinset S_star s, d (x i) (xhat i)) -
        ((subsourceFinset S_star s).card : ℝ) * δ := by
  classical
  let J_star := subsourceFinset S_star s
  have hJ_star_def : J_star = Finset.univ.filter fun i ↦ s i ∈ S_star := rfl
  have h1 : (∑ i : Fin n, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) =
      (∑ i ∈ J_star, d (x i) (xhat i)) - (J_star.card : ℝ) * δ := by
    have hfilt : (∑ i : Fin n, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) =
        ∑ i ∈ J_star, (d (x i) (xhat i) - δ) := by
      rw [hJ_star_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hs : s i ∈ S_star <;> simp [hs]
    rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hbi : Finset.univ.biUnion (fun u : U ↦ J u ∩ J_star) = J_star := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨fun ⟨_, _, hi⟩ ↦ hi, fun hi ↦ by
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (hJ_cover ▸ Finset.mem_univ i)
      exact ⟨u, hu, hi⟩⟩
  rw [h1]
  congr 1
  conv_lhs => rw [← hbi]
  exact Finset.sum_biUnion fun u₁ _ u₂ _ hne ↦
    (hJ_disj hne).mono Finset.inter_subset_left Finset.inter_subset_left

private lemma sum_subseqFinset_inter_eq {n : ℕ} (d : X → Xhat → ℝ) (S_star : Set S) (δ : ℝ)
    (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat) (J : Finset (Fin n)) :
    MeetsFidelityCriterion d S_star δ (subseqFinset s J) (subseqFinset x J) (subseqFinset xhat J) ↔
      (∑ i ∈ J ∩ subsourceFinset S_star s, d (x i) (xhat i)) ≤
        ((J ∩ subsourceFinset S_star s).card : ℝ) * δ := by
  classical
  rw [sum_subseqFinset_fidelity_eq]
  have hfilt : (∑ i ∈ J, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) =
      (∑ i ∈ J ∩ subsourceFinset S_star s, d (x i) (xhat i)) -
        ((J ∩ subsourceFinset S_star s).card : ℝ) * δ := by
    have heq : J ∩ subsourceFinset S_star s = J.filter fun i ↦ s i ∈ S_star := by
      ext i; simp [subsourceFinset]
    rw [heq, Finset.sum_filter]
    have hcongr : (∑ i ∈ J, S_star.indicator (fun _ ↦ d (x i) (xhat i) - δ) (s i)) =
        ∑ i ∈ J, if s i ∈ S_star then d (x i) (xhat i) - δ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hs : s i ∈ S_star <;> simp [hs]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_filter]
  rw [hfilt, sub_nonpos]

/-- Fidelity-criterion combination (positive part): let `{J u}_{u ∈ U}` be a partition of `Fin n`
and `J_* = {i | s i ∈ S_*}`. If `(s_{J u}, x_{J u}, xhat_{J u})` meets `(d, S_*, δ_u)` for every
`u ∈ U` and `∑ u, |(J u) ∩ J_*| * δ_u ≤ |J_*| * δ`, then `(s, x, xhat)` meets `(d, S_*, δ)`. -/
theorem meetsFidelityCriterion_of_partition [Fintype U] {n : ℕ}
    (d : X → Xhat → ℝ) (S_star : Set S) (δ : ℝ) (δ_u : U → ℝ)
    (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat)
    (J : U → Finset (Fin n))
    (hJ_disj : Pairwise (Function.onFun Disjoint J))
    (hJ_cover : Finset.univ.biUnion J = Finset.univ)
    (hmeet : ∀ u : U, MeetsFidelityCriterion d S_star (δ_u u)
      (subseqFinset s (J u)) (subseqFinset x (J u)) (subseqFinset xhat (J u)))
    (hcomb : ∑ u : U, ((J u ∩ subsourceFinset S_star s).card : ℝ) * δ_u u ≤
      ((subsourceFinset S_star s).card : ℝ) * δ) :
    MeetsFidelityCriterion d S_star δ (List.ofFn s) (List.ofFn x) (List.ofFn xhat) := by
  rw [meetsFidelityCriterion_ofFn, meetsFidelityCriterionFn_def,
    fidelity_sum_partition_eq d S_star δ s x xhat J hJ_disj hJ_cover]
  have hsum_le : (∑ u : U, ∑ i ∈ J u ∩ subsourceFinset S_star s, d (x i) (xhat i)) ≤
      ∑ u : U, ((J u ∩ subsourceFinset S_star s).card : ℝ) * δ_u u :=
    Finset.sum_le_sum fun u _ ↦
      (sum_subseqFinset_inter_eq d S_star (δ_u u) s x xhat (J u)).mp (hmeet u)
  linarith

/-- Fidelity-criterion combination (negative part): if `(s_{J u}, x_{J u}, xhat_{J u})` fails
`(d, S_*, δ_u)` for every `u ∈ U` (with `Nonempty U`) and
`∑ u, |(J u) ∩ J_*| * δ_u ≥ |J_*| * δ`, then `(s, x, xhat)` fails `(d, S_*, δ)`. -/
theorem not_meetsFidelityCriterion_of_partition [Fintype U] [Nonempty U] {n : ℕ}
    (d : X → Xhat → ℝ) (S_star : Set S) (δ : ℝ) (δ_u : U → ℝ)
    (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat)
    (J : U → Finset (Fin n))
    (hJ_disj : Pairwise (Function.onFun Disjoint J))
    (hJ_cover : Finset.univ.biUnion J = Finset.univ)
    (hnot : ∀ u : U, ¬ MeetsFidelityCriterion d S_star (δ_u u)
      (subseqFinset s (J u)) (subseqFinset x (J u)) (subseqFinset xhat (J u)))
    (hcomb : ((subsourceFinset S_star s).card : ℝ) * δ ≤
      ∑ u : U, ((J u ∩ subsourceFinset S_star s).card : ℝ) * δ_u u) :
    ¬ MeetsFidelityCriterion d S_star δ (List.ofFn s) (List.ofFn x) (List.ofFn xhat) := by
  rw [meetsFidelityCriterion_ofFn, meetsFidelityCriterionFn_def, not_le,
    fidelity_sum_partition_eq d S_star δ s x xhat J hJ_disj hJ_cover]
  have hsum_gt : (∑ u : U, ((J u ∩ subsourceFinset S_star s).card : ℝ) * δ_u u) <
      ∑ u : U, ∑ i ∈ J u ∩ subsourceFinset S_star s, d (x i) (xhat i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦
      not_le.mp ((sum_subseqFinset_inter_eq d S_star (δ_u u) s x xhat (J u)).not.mp (hnot u))
  linarith

end Lemma4Fidelity

end Papers.arxiv_2405_11818

end
