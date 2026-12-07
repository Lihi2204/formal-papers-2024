module

/- Source paper attribution (adapted work):
   Adapted from: N. M. Markovich and M. Vaičiulis, "Investigation of triangle counts in graphs
   evolved by uniform clustering attachment", arXiv:2401.11548 (arXiv:2401.11548v1),
   https://arxiv.org/abs/2401.11548. Copyright (c) 2024 N. M. Markovich and M. Vaičiulis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   disclaimer of warranties). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2401_11548.ClusteringAttachment

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Attachment Weights, Successive Sampling PMFs, and CA Markov Trajectories

Probability infrastructure for the clustering attachment (CA) process on finite initial graphs:
1. Attachment selection weights: `caNodeWeight`, `caNodeWeight_nonneg`,
   `sum_caNodeWeight_eq_one`, `caNodeWeight_uniform_zero`,
   `card_filter_pos_caNodeWeight_of_pos_eps`, `card_active_le_card_filter_pos_caNodeWeight`.
2. Successive renormalization sampling: `successiveSampleWeight`,
   `successiveSampleWeight_nonneg`, `sum_successiveSampleWeight_eq_one`,
   `exists_injective_pos_successiveSampleWeight`, `successiveSamplePMF`.
3. Canonical Ionescu--Tulcea Markov trajectory: `CAGraphState`, `caInitState`, `caStepOfSample`,
   `caStepPMF`, `caTransitionKernel`, `caTrajMeasure`, `caTrajMeasure_ae_feasible_of_pos_eps`,
   `caTrajMeasure_ae_feasible_of_active`, `caTrajMeasure_ae_card_edges_of_pos_eps`,
   `caTrajMeasure_ae_card_edges_of_active`.

## Main declarations

- `Papers.arxiv_2401_11548.caNodeWeight`, `Papers.arxiv_2401_11548.caNodeWeight_uniform_zero`
- `Papers.arxiv_2401_11548.successiveSampleWeight`,
  `Papers.arxiv_2401_11548.successiveSamplePMF`
- `Papers.arxiv_2401_11548.CAGraphState`, `Papers.arxiv_2401_11548.caInitState`,
  `Papers.arxiv_2401_11548.caStepOfSample`, `Papers.arxiv_2401_11548.caStepPMF`,
  `Papers.arxiv_2401_11548.caTransitionKernel`, `Papers.arxiv_2401_11548.caTrajMeasure`
- `Papers.arxiv_2401_11548.caTrajMeasure_ae_feasible_of_pos_eps`,
  `Papers.arxiv_2401_11548.caTrajMeasure_ae_feasible_of_active`,
  `Papers.arxiv_2401_11548.caTrajMeasure_ae_card_edges_of_pos_eps`,
  `Papers.arxiv_2401_11548.caTrajMeasure_ae_card_edges_of_active`

## Source correspondence

Formalizes `arXiv:2401.11548v1`: Section 1 (Definition 1, Eqs. (1)–(5)),
Section 2, and Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_11548

open ProbabilityTheory MeasureTheory SimpleGraph
open scoped BigOperators ENNReal

/-! ### 1. Attachment Selection Weights -/

section NodeWeights
variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]

/-- Attachment selection weight `p_{i,n}` of vertex `i` at time `n`. -/
@[expose] noncomputable def caNodeWeight (f : ℝ → ℝ) (ε : ℝ) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ))
    [DecidableRel G.Adj] (i : V₀ ⊕ ℕ) : ℝ :=
  if hi : i ∈ caVertexFinset V₀ n then
    let H := induceFinset G (caVertexFinset V₀ n)
    (f (H.vertexClusteringCoeff ⟨i, hi⟩) + ε) /
      ∑ j : ↥(caVertexFinset V₀ n), (f (H.vertexClusteringCoeff j) + ε) else 0
theorem caNodeWeight_def (f : ℝ → ℝ) (ε : ℝ) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ))
    [DecidableRel G.Adj] (i : V₀ ⊕ ℕ) : caNodeWeight (V₀ := V₀) f ε n G i =
    if hi : i ∈ caVertexFinset V₀ n then
      let H := induceFinset G (caVertexFinset V₀ n)
      (f (H.vertexClusteringCoeff ⟨i, hi⟩) + ε) /
        ∑ j : ↥(caVertexFinset V₀ n), (f (H.vertexClusteringCoeff j) + ε) else 0 := rfl

/-- Nonnegativity of `caNodeWeight` for nonnegative `f` on `[0, 1]` and `0 ≤ ε`. -/
theorem caNodeWeight_nonneg {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {ε : ℝ}
    (hε : 0 ≤ ε) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] (i : V₀ ⊕ ℕ) :
    0 ≤ caNodeWeight (V₀ := V₀) f ε n G i := by
  rw [caNodeWeight_def]; split_ifs with hi
  · let H := induceFinset G (caVertexFinset V₀ n)
    have hterm : ∀ j : ↥(caVertexFinset V₀ n), 0 ≤ f (H.vertexClusteringCoeff j) + ε := fun j ↦
      add_nonneg (hf _ ⟨H.vertexClusteringCoeff_nonneg j, H.vertexClusteringCoeff_le_one j⟩) hε
    exact div_nonneg (hterm ⟨i, hi⟩) (Finset.sum_nonneg fun j _ ↦ hterm j)
  · exact le_rfl

/-- Whenever at least one vertex in `caVertexFinset V₀ n` has positive `caNodeWeight`, the weights
over `caVertexFinset V₀ n` sum to `1`. -/
theorem sum_caNodeWeight_eq_one {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {ε : ℝ}
    (hε : 0 ≤ ε) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj]
    (hpos : ∃ i ∈ caVertexFinset V₀ n, 0 < caNodeWeight (V₀ := V₀) f ε n G i) :
    ∑ i ∈ caVertexFinset V₀ n, caNodeWeight (V₀ := V₀) f ε n G i = 1 := by
  let H := induceFinset G (caVertexFinset V₀ n)
  let D : ℝ := ∑ j : ↥(caVertexFinset V₀ n), (f (H.vertexClusteringCoeff j) + ε)
  have hDpos : 0 < D := by
    obtain ⟨i, hi, hipos⟩ := hpos; rw [caNodeWeight_def] at hipos; split_ifs at hipos
    have hnn : 0 ≤ D := Finset.sum_nonneg fun j _ ↦
      add_nonneg (hf _ ⟨H.vertexClusteringCoeff_nonneg j, H.vertexClusteringCoeff_le_one j⟩) hε
    refine hnn.lt_of_ne' fun h0 ↦ ?_
    have h0' : (∑ j : ↥(caVertexFinset V₀ n), (f (H.vertexClusteringCoeff j) + ε)) = 0 := h0
    dsimp only [H] at hipos; rw [h0', div_zero] at hipos; exact lt_irrefl 0 hipos
  have hrew : (∑ j ∈ (caVertexFinset V₀ n).attach, caNodeWeight (V₀ := V₀) f ε n G j.1) =
      ∑ j : ↥(caVertexFinset V₀ n), (f (H.vertexClusteringCoeff j) + ε) / D :=
    Finset.sum_congr rfl fun j _ ↦ by rw [caNodeWeight_def]; simp [j.2, D, H]
  rw [← Finset.sum_attach (caVertexFinset V₀ n) (fun i ↦ caNodeWeight (V₀ := V₀) f ε n G i),
    hrew, ← Finset.sum_div]; exact div_self hDpos.ne'

/-- For `ε = 0` and `f = uniformAttachmentFun`, `caNodeWeight` is uniform on `caActiveVertices`
and `0` outside. -/
theorem caNodeWeight_uniform_zero (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj]
    (i : V₀ ⊕ ℕ) :
    caNodeWeight (V₀ := V₀) uniformAttachmentFun 0 n G i =
      if i ∈ caActiveVertices V₀ uniformAttachmentFun n G then
        1 / ((caActiveVertices V₀ uniformAttachmentFun n G).card : ℝ)
      else 0 := by
  let H := induceFinset G (caVertexFinset V₀ n)
  have hden : (∑ j : ↥(caVertexFinset V₀ n),
      (uniformAttachmentFun (H.vertexClusteringCoeff j) + 0)) =
      ((caActiveVertices V₀ uniformAttachmentFun n G).card : ℝ) := by
    have hpt : ∀ j : ↥(caVertexFinset V₀ n),
        uniformAttachmentFun (H.vertexClusteringCoeff j) + 0 =
          if j ∈ activeVertexFinset H uniformAttachmentFun then (1 : ℝ) else 0 := fun j ↦ by
      by_cases hc : 0 < H.vertexClusteringCoeff j <;>
        simp [mem_activeVertexFinset, uniformAttachmentFun_def, hc]
    rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, caActiveVertices_def, Finset.card_map]
  by_cases hiA : i ∈ caActiveVertices V₀ uniformAttachmentFun n G
  · obtain ⟨hiV, hiH⟩ := mem_caActiveVertices.mp hiA
    rw [caNodeWeight_def]; split_ifs
    have hc : 0 < H.vertexClusteringCoeff ⟨i, hiV⟩ := by
      have hm := mem_activeVertexFinset.mp hiH
      rw [uniformAttachmentFun_def] at hm; split_ifs at hm with h
      · exact h
      · linarith
    change (uniformAttachmentFun (H.vertexClusteringCoeff ⟨i, hiV⟩) + 0) /
      (∑ j : ↥(caVertexFinset V₀ n), (uniformAttachmentFun (H.vertexClusteringCoeff j) + 0)) = _
    rw [uniformAttachmentFun_of_pos hc, add_zero, hden]
  · rw [caNodeWeight_def]; split_ifs with hiV
    · have hiH : ⟨i, hiV⟩ ∉ activeVertexFinset H uniformAttachmentFun := fun h ↦
        hiA (mem_caActiveVertices.mpr ⟨hiV, h⟩)
      rw [mem_activeVertexFinset, uniformAttachmentFun_def] at hiH
      have h0 : ¬ 0 < H.vertexClusteringCoeff ⟨i, hiV⟩ := fun h ↦ by simp [h] at hiH
      change (uniformAttachmentFun (H.vertexClusteringCoeff ⟨i, hiV⟩) + 0) / _ = 0
      rw [uniformAttachmentFun_def, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, zero_add, zero_div]
    · rfl

/-- For `0 < ε`, every vertex in `caVertexFinset V₀ n` has strictly positive `caNodeWeight`. -/
theorem card_filter_pos_caNodeWeight_of_pos_eps {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] :
    ((caVertexFinset V₀ n).filter fun i ↦ 0 < caNodeWeight (V₀ := V₀) f ε n G i).card =
      (caVertexFinset V₀ n).card := by
  let H := induceFinset G (caVertexFinset V₀ n)
  rw [Finset.filter_eq_self.mpr fun i hi ↦ ?_]; rw [caNodeWeight_def]; split_ifs
  have hnum : 0 < f (H.vertexClusteringCoeff ⟨i, hi⟩) + ε := add_pos_of_nonneg_of_pos
    (hf _ ⟨H.vertexClusteringCoeff_nonneg ⟨i, hi⟩, H.vertexClusteringCoeff_le_one ⟨i, hi⟩⟩) hε
  exact div_pos hnum (Finset.sum_pos' (fun j _ ↦ add_nonneg
    (hf _ ⟨H.vertexClusteringCoeff_nonneg j, H.vertexClusteringCoeff_le_one j⟩) hε.le)
    ⟨⟨i, hi⟩, Finset.mem_univ _, hnum⟩)

/-- For `0 ≤ ε`, at least `(caActiveVertices V₀ f n G).card` vertices in `caVertexFinset V₀ n` have
strictly positive `caNodeWeight`. -/
theorem card_active_le_card_filter_pos_caNodeWeight {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] :
    (caActiveVertices V₀ f n G).card ≤
      ((caVertexFinset V₀ n).filter fun i ↦ 0 < caNodeWeight (V₀ := V₀) f ε n G i).card := by
  refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨(mem_caActiveVertices.mp hi).1, ?_⟩
  obtain ⟨hiV, hiH⟩ := mem_caActiveVertices.mp hi
  let H := induceFinset G (caVertexFinset V₀ n)
  have hnum : 0 < f (H.vertexClusteringCoeff ⟨i, hiV⟩) + ε :=
    add_pos_of_pos_of_nonneg (mem_activeVertexFinset.mp hiH) hε
  rw [caNodeWeight_def]; split_ifs
  exact div_pos hnum (Finset.sum_pos' (fun j _ ↦ add_nonneg
    (hf _ ⟨H.vertexClusteringCoeff_nonneg j, H.vertexClusteringCoeff_le_one j⟩) hε)
    ⟨⟨i, hiV⟩, Finset.mem_univ _, hnum⟩)

end NodeWeights

/-! ### 2. Successive Renormalization Sampling without Replacement -/

section SuccessiveSampling

private noncomputable def successiveSamplingWeight {α : Type*} (p : α → ℝ) {m : ℕ}
    (t : Fin m → α) : ℝ := by
  classical
  exact if Function.Injective t then
    ∏ r : Fin m, p (t r) / (1 - ∑ s ∈ Finset.univ.filter (· < r), p (t s))
  else 0

private lemma one_sub_sum_lt_pos {α : Type*} [Fintype α] (p : α → ℝ)
    (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) {m k : ℕ}
    (hm : m ≤ (Finset.univ.filter fun a ↦ 0 < p a).card)
    {t : Fin k → α} (ht : Function.Injective t) (S : Finset (Fin k)) (hS : S.card < m) :
    0 < 1 - ∑ s ∈ S, p (t s) := by
  classical
  have himg : (S.image t).card < (Finset.univ.filter fun a ↦ 0 < p a).card :=
    Finset.card_image_le.trans_lt (hS.trans_le hm)
  obtain ⟨a, haS, ha_nm⟩ := Finset.not_subset.mp fun h ↦ absurd (Finset.card_le_card h) himg.not_ge
  have hsp := Finset.sum_sdiff (Finset.subset_univ (S.image t)) (f := p)
  rw [hp_sum] at hsp
  have hsum : ∑ s ∈ S, p (t s) = ∑ x ∈ S.image t, p x :=
    (Finset.sum_image fun _ _ _ _ hxy ↦ ht hxy).symm
  have hdiff : 1 - ∑ s ∈ S, p (t s) = ∑ x ∈ Finset.univ \ S.image t, p x := by rw [hsum]; linarith
  rw [hdiff]
  exact lt_of_lt_of_le (Finset.mem_filter.mp haS).2
    (Finset.single_le_sum (fun x _ ↦ hp_nonneg x) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_nm⟩))

private lemma successiveSamplingWeight_nonneg {α : Type*} [Fintype α]
    (p : α → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) {m : ℕ}
    (hm : m ≤ (Finset.univ.filter fun a ↦ 0 < p a).card) (t : Fin m → α) :
    0 ≤ successiveSamplingWeight p t := by
  classical
  rw [successiveSamplingWeight]; split_ifs with ht
  · refine Finset.prod_nonneg fun r _ ↦ div_nonneg (hp_nonneg _) ?_
    have hr := r.isLt
    have hsub : Finset.univ.filter (· < r) ⊆ Finset.univ.erase r := fun s hs ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hs).2.ne, Finset.mem_univ _⟩
    have hcard : (Finset.univ.filter (· < r)).card < m := (Finset.card_le_card hsub).trans_lt
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]; omega)
    exact (one_sub_sum_lt_pos p hp_nonneg hp_sum hm ht _ hcard).le
  · exact le_rfl

private def finSnocEquiv (α : Type*) (k : ℕ) : (Fin k → α) × α ≃ (Fin (k + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun t := (Fin.init t, t (Fin.last k))
  left_inv _ := by ext <;> simp
  right_inv t := Fin.snoc_init_self t

private lemma injective_snoc_iff {α : Type*} {k : ℕ} {t' : Fin k → α} {a : α} :
    Function.Injective (Fin.snoc t' a) ↔ Function.Injective t' ∧ ∀ s : Fin k, t' s ≠ a := by
  refine ⟨fun hinj ↦ ⟨fun i j hij ↦ Fin.castSucc_injective k (hinj (by simpa using hij)),
    fun s hst ↦ Fin.castSucc_ne_last s (hinj (by simpa using hst))⟩,
    fun ⟨ht', ha⟩ i j hij ↦ ?_⟩
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => rfl
    | cast j' => exact absurd (by simpa using hij.symm) (ha j')
  | cast i' => induction j using Fin.lastCases with
    | last => exact absurd (by simpa using hij) (ha i')
    | cast j' => exact congrArg Fin.castSucc (ht' (by simpa using hij))

private lemma sum_successiveSamplingWeight_eq_one {α : Type*} [Fintype α]
    (p : α → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) (m : ℕ)
    (hm : m ≤ (Finset.univ.filter fun a ↦ 0 < p a).card) :
    ∑ t : Fin m → α, successiveSamplingWeight p t = 1 := by
  classical
  have hind : ∀ k : ℕ, k ≤ m → ∑ t : Fin k → α, successiveSamplingWeight p t = 1 := by
    intro k hk; induction k with
    | zero =>
      have hu : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
        ext t
        exact iff_of_true (Finset.mem_univ t) (Finset.mem_singleton.mpr (Subsingleton.elim t _))
      rw [hu, Finset.sum_singleton, successiveSamplingWeight]; split_ifs with h0
      · exact Finset.prod_empty
      · exact (h0 (fun a ↦ Fin.elim0 a)).elim
    | succ k ih =>
      rw [← Equiv.sum_comp (finSnocEquiv α k), Fintype.sum_prod_type]
      have hterm : ∀ (t' : Fin k → α) (a : α),
          successiveSamplingWeight p (finSnocEquiv α k (t', a)) =
            if Function.Injective t' ∧ ∀ s : Fin k, t' s ≠ a then
              successiveSamplingWeight p t' * (p a / (1 - ∑ s : Fin k, p (t' s))) else 0 :=
        fun t' a ↦ by
          let t : Fin (k + 1) → α := Fin.snoc t' a
          change successiveSamplingWeight p t = _; rw [successiveSamplingWeight]
          by_cases h1 : Function.Injective t
          · have h2 := injective_snoc_iff.mp h1
            rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), successiveSamplingWeight,
              ite_eq_left_iff.mpr (fun h ↦ (h h2.1).elim), Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun r _ ↦ ?_
              rw [show t r.castSucc = t' r by simp [t], show
                (∑ s ∈ Finset.univ.filter (· < r.castSucc), p (t s)) =
                  ∑ s ∈ Finset.univ.filter (· < r), p (t' s) by
                  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
                  simp [not_lt.mpr (Fin.castSucc_lt_last r).le, t]]
            · rw [show t (Fin.last k) = a by simp [t], show
                (∑ s ∈ Finset.univ.filter (· < Fin.last k), p (t s)) = ∑ s : Fin k, p (t' s) by
                  rw [Finset.sum_filter, Fin.sum_univ_castSucc]; simp [Fin.castSucc_lt_last, t]]
          · have h2 : ¬ (Function.Injective t' ∧ ∀ s : Fin k, t' s ≠ a) := by
              rwa [← injective_snoc_iff]
            rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
      simp_rw [hterm]
      have hrow : ∀ t' : Fin k → α,
          (∑ a : α, if Function.Injective t' ∧ ∀ s : Fin k, t' s ≠ a then
            successiveSamplingWeight p t' * (p a / (1 - ∑ s : Fin k, p (t' s))) else 0) =
            successiveSamplingWeight p t' := fun t' ↦ by
        by_cases ht' : Function.Injective t'
        · have hden_pos : 0 < 1 - ∑ s : Fin k, p (t' s) :=
            one_sub_sum_lt_pos p hp_nonneg hp_sum hm ht' Finset.univ (by simpa using hk)
          have hsum_compl : (∑ a ∈ Finset.univ \ Finset.univ.image t', p a) =
              1 - ∑ s : Fin k, p (t' s) := by
            have hsp := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image t')) (f := p)
            rw [hp_sum, Finset.sum_image (fun _ _ _ _ hxy ↦ ht' hxy)] at hsp; linarith
          simp_rw [ht', true_and]
          rw [← Finset.sum_filter, show (Finset.univ.filter fun a : α ↦ ∀ s : Fin k, t' s ≠ a) =
              Finset.univ \ Finset.univ.image t' by ext a; simp,
            ← Finset.mul_sum, ← Finset.sum_div, hsum_compl, div_self hden_pos.ne', mul_one]
        · simp [ht', successiveSamplingWeight]
      simp_rw [hrow]; exact ih (Nat.le_of_succ_le hk)
  exact hind m le_rfl

private lemma exists_injective_pos_successiveSamplingWeight {α : Type*} [Fintype α]
    (p : α → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) (m : ℕ)
    (hm : m ≤ (Finset.univ.filter fun a ↦ 0 < p a).card) :
    ∃ t : Fin m → α, Function.Injective t ∧ 0 < successiveSamplingWeight p t := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hm
  let e : Fin m ≃ T := (Finset.equivFinOfCardEq hTcard).symm
  let t : Fin m → α := fun r ↦ (e r).1
  have ht : Function.Injective t := fun _ _ h ↦ e.injective (Subtype.ext h)
  refine ⟨t, ht, ?_⟩; rw [successiveSamplingWeight]; split_ifs
  refine Finset.prod_pos fun r _ ↦ div_pos (Finset.mem_filter.mp (hTsub (e r).2)).2 ?_
  have hr := r.isLt
  have hsub : Finset.univ.filter (· < r) ⊆ Finset.univ.erase r := fun s hs ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hs).2.ne, Finset.mem_univ _⟩
  have hcard : (Finset.univ.filter (· < r)).card < m := (Finset.card_le_card hsub).trans_lt
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]; omega)
  exact one_sub_sum_lt_pos p hp_nonneg hp_sum hm ht _ hcard

/-- Sequential renormalization probability weight of an `m`-tuple `t : Fin m → V₀ ⊕ ℕ`. -/
@[expose]
noncomputable def successiveSampleWeight (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (f : ℝ → ℝ)
    (ε : ℝ) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] {m : ℕ}
    (t : Fin m → V₀ ⊕ ℕ) : ℝ := by
  classical
  exact if Function.Injective t ∧ ∀ r : Fin m, t r ∈ caVertexFinset V₀ n then
    ∏ r : Fin m, caNodeWeight (V₀ := V₀) f ε n G (t r) /
      (1 - ∑ s ∈ Finset.univ.filter (· < r), caNodeWeight (V₀ := V₀) f ε n G (t s)) else 0
theorem successiveSampleWeight_def (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (f : ℝ → ℝ)
    (ε : ℝ) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] {m : ℕ}
    (t : Fin m → V₀ ⊕ ℕ) : successiveSampleWeight V₀ f ε n G t = by
  classical
  exact if Function.Injective t ∧ ∀ r : Fin m, t r ∈ caVertexFinset V₀ n then
    ∏ r : Fin m, caNodeWeight (V₀ := V₀) f ε n G (t r) /
      (1 - ∑ s ∈ Finset.univ.filter (· < r), caNodeWeight (V₀ := V₀) f ε n G (t s)) else 0 := rfl

section WithV0Sample
variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]

private lemma successiveSampleWeight_coe_eq (f : ℝ → ℝ) (ε : ℝ) (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] {m : ℕ}
    (t : Fin m → ↥(caVertexFinset V₀ n)) :
    successiveSampleWeight V₀ f ε n G (fun r ↦ (t r).1) = successiveSamplingWeight
      (fun x : ↥(caVertexFinset V₀ n) ↦ caNodeWeight (V₀ := V₀) f ε n G x.1) t := by
  classical
  have hinj : Function.Injective (fun r ↦ (t r).1) ↔ Function.Injective t :=
    ⟨fun h _ _ hab ↦ h (congrArg Subtype.val hab), fun h _ _ hab ↦ h (Subtype.ext hab)⟩
  simp [successiveSampleWeight_def, successiveSamplingWeight, hinj, (t _).2]

private lemma caNodeWeight_sub_props {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} {G : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel G.Adj] {m : ℕ}
    (hm0 : 0 < m)
    (hm : m ≤ ((caVertexFinset V₀ n).filter fun i ↦
      0 < caNodeWeight (V₀ := V₀) f ε n G i).card) :
    (∀ x : ↥(caVertexFinset V₀ n), 0 ≤ caNodeWeight (V₀ := V₀) f ε n G x.1) ∧
      (∑ x : ↥(caVertexFinset V₀ n), caNodeWeight (V₀ := V₀) f ε n G x.1 = 1) ∧
      (m ≤ (Finset.univ.filter fun x : ↥(caVertexFinset V₀ n) ↦
        0 < caNodeWeight (V₀ := V₀) f ε n G x.1).card) := by
  have him : (Finset.univ.filter fun x : ↥(caVertexFinset V₀ n) ↦
      0 < caNodeWeight (V₀ := V₀) f ε n G x.1).map (Function.Embedding.subtype _) =
      (caVertexFinset V₀ n).filter fun i ↦ 0 < caNodeWeight (V₀ := V₀) f ε n G i := by
    ext i; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, ha, hp, rfl⟩ ↦ ⟨ha, hp⟩, fun ⟨ha, hp⟩ ↦ ⟨i, ha, hp, rfl⟩⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le hm0 hm)
  have hsum := sum_caNodeWeight_eq_one hf hε n G
    ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  rw [← Finset.sum_attach (caVertexFinset V₀ n) (fun j ↦ caNodeWeight (V₀ := V₀) f ε n G j)] at hsum
  exact ⟨fun x ↦ caNodeWeight_nonneg hf hε n G x.1, hsum,
    by rw [← Finset.card_map (Function.Embedding.subtype _), him]; exact hm⟩

/-- Nonnegativity of `successiveSampleWeight` when at least `m > 0` vertices have positive
weight. -/
theorem successiveSampleWeight_nonneg {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] {m : ℕ}
    (hm0 : 0 < m)
    (hm : m ≤ ((caVertexFinset V₀ n).filter fun i ↦
      0 < caNodeWeight (V₀ := V₀) f ε n G i).card) (t : Fin m → ↥(caVertexFinset V₀ n)) :
    0 ≤ successiveSampleWeight V₀ f ε n G (fun r ↦ (t r).1) := by
  obtain ⟨hnn, hsum, hcard⟩ := caNodeWeight_sub_props hf hε hm0 hm
  rw [successiveSampleWeight_coe_eq]; exact successiveSamplingWeight_nonneg _ hnn hsum hcard t

/-- Total probability `1` for `successiveSampleWeight` over `m`-tuples in `caVertexFinset V₀ n`. -/
theorem sum_successiveSampleWeight_eq_one {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] {m : ℕ}
    (hm0 : 0 < m)
    (hm : m ≤ ((caVertexFinset V₀ n).filter fun i ↦
      0 < caNodeWeight (V₀ := V₀) f ε n G i).card) :
    ∑ t : Fin m → ↥(caVertexFinset V₀ n),
      successiveSampleWeight V₀ f ε n G (fun r ↦ (t r).1) = 1 := by
  obtain ⟨hnn, hsum, hcard⟩ := caNodeWeight_sub_props hf hε hm0 hm
  simp_rw [successiveSampleWeight_coe_eq]
  exact sum_successiveSamplingWeight_eq_one _ hnn hsum m hcard

/-- Existence of an injective `m`-tuple in `caVertexFinset V₀ n` with positive sampling weight. -/
theorem exists_injective_pos_successiveSampleWeight {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] {m : ℕ} (hm0 : 0 < m)
    (hm : m ≤ ((caVertexFinset V₀ n).filter fun i ↦
      0 < caNodeWeight (V₀ := V₀) f ε n G i).card) :
    ∃ t : Fin m → ↥(caVertexFinset V₀ n),
      Function.Injective t ∧ 0 < successiveSampleWeight V₀ f ε n G (fun r ↦ (t r).1) := by
  obtain ⟨hnn, hsum, hcard⟩ := caNodeWeight_sub_props hf hε hm0 hm
  obtain ⟨t, ht, hpos⟩ := exists_injective_pos_successiveSamplingWeight _ hnn hsum m hcard
  exact ⟨t, ht, by rwa [successiveSampleWeight_coe_eq]⟩

/-- The `PMF` on `Fin m → ↥(caVertexFinset V₀ n)` induced by `successiveSampleWeight`. -/
@[expose] noncomputable def successiveSamplePMF {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] {m : ℕ}
    (hm0 : 0 < m)
    (hm : m ≤ ((caVertexFinset V₀ n).filter fun i ↦
      0 < caNodeWeight (V₀ := V₀) f ε n G i).card) :
    PMF (Fin m → ↥(caVertexFinset V₀ n)) :=
  PMF.ofFintype (fun t ↦ ENNReal.ofReal (successiveSampleWeight V₀ f ε n G (fun r ↦ (t r).1)))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦
          successiveSampleWeight_nonneg hf hε n G hm0 hm t),
          sum_successiveSampleWeight_eq_one hf hε n G hm0 hm, ENNReal.ofReal_one])

@[simp] theorem successiveSamplePMF_apply {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] {m : ℕ}
    (hm0 : 0 < m)
    (hm : m ≤ ((caVertexFinset V₀ n).filter fun i ↦
      0 < caNodeWeight (V₀ := V₀) f ε n G i).card) (t : Fin m → ↥(caVertexFinset V₀ n)) :
    successiveSamplePMF hf hε n G hm0 hm t =
      ENNReal.ofReal (successiveSampleWeight V₀ f ε n G (fun r ↦ (t r).1)) := rfl

end WithV0Sample

end SuccessiveSampling

/-! ### 3. Canonical Ionescu--Tulcea Markov Kernel and Feasibility Invariants -/

section TrajectoryMeasure

private lemma trajMeasure_dirac_ae_eq_zero {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [MeasurableSingletonClass (X 0)] (x₀ : X 0)
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    ∀ᵐ ω ∂(Kernel.trajMeasure (Measure.dirac x₀) κ), ω 0 = x₀ := by
  let e0 : (Π i : Finset.Iic 0, X i) ≃ᵐ X 0 := MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)
  have hid : ∀ ν : Measure (Π i : Finset.Iic 0, X i),
      (Kernel.id : Kernel _ _) ∘ₘ ν = ν := fun ν ↦ by
    ext s hs; rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hs]; exact lintegral_indicator_one hs
  have hmap : (Kernel.trajMeasure (Measure.dirac x₀) κ).map (fun ω ↦ ω 0) = Measure.dirac x₀ := by
    rw [Kernel.trajMeasure, show (fun ω : Π k : ℕ, X k ↦ ω 0) =
        e0 ∘ Preorder.frestrictLe (π := X) 0 from rfl,
      ← Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0),
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, hid, Measure.map_map e0.measurable e0.symm.measurable,
      e0.self_comp_symm, Measure.map_id]
  rw [ae_iff, show {ω : Π k : ℕ, X k | ¬ ω 0 = x₀} = (fun ω ↦ ω 0) ⁻¹' ({x₀}ᶜ) from rfl,
    ← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton x₀).compl, hmap,
    Measure.dirac_apply' _ (MeasurableSet.singleton x₀).compl, Set.indicator_of_notMem (by simp)]

private lemma trajMeasure_ae_step_rel {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, Finite (X n)] (x₀ : X 0)
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    {k : ℕ} (P : X k → Prop) (Q : X k → X (k + 1) → Prop)
    (hstep : ∀ hist : Π i : Finset.Iic k, X i, P (hist ⟨k, Finset.mem_Iic.2 le_rfl⟩) →
      ∀ᵐ g' ∂(κ k hist), Q (hist ⟨k, Finset.mem_Iic.2 le_rfl⟩) g')
    (hPk : ∀ᵐ ω ∂(Kernel.trajMeasure (Measure.dirac x₀) κ), P (ω k)) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (Measure.dirac x₀) κ), Q (ω k) (ω (k + 1)) := by
  let μ := Kernel.trajMeasure (Measure.dirac x₀) κ
  let proj : (Π i : Finset.Iic k, X i) × X (k + 1) → X k × X (k + 1) :=
    fun p ↦ (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩, p.2)
  let A : Set ((Π i : Finset.Iic k, X i) × X (k + 1)) := proj ⁻¹' {q | P q.1 ∧ ¬ Q q.1 q.2}
  have hAm : MeasurableSet A := MeasurableSet.preimage
    (Set.Finite.measurableSet (Set.toFinite {q : X k × X (k + 1) | P q.1 ∧ ¬ Q q.1 q.2}))
    ((measurable_pi_apply _).comp measurable_fst |>.prodMk measurable_snd)
  have hcomp : (μ.map (Preorder.frestrictLe k) ⊗ₘ κ k) A = 0 := by
    rw [Measure.compProd_apply hAm]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun hist ↦ ?_)
    by_cases hP : P (hist ⟨k, Finset.mem_Iic.2 le_rfl⟩)
    · exact measure_mono_null (fun _ hg' ↦ hg'.2) (ae_iff.mp (hstep hist hP))
    · have hempty : Prod.mk hist ⁻¹' A = ∅ := by ext g'; simp [A, proj, hP]
      simp [hempty]
  rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.map_apply ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1)))
      hAm] at hcomp
  have hPQ : ∀ᵐ ω ∂μ, ¬ (P (ω k) ∧ ¬ Q (ω k) (ω (k + 1))) :=
    ae_iff.mpr (by simpa [A, proj, Preorder.frestrictLe_apply] using hcomp)
  filter_upwards [hPk, hPQ] with ω h1 h2; by_contra hQ; exact h2 ⟨h1, hQ⟩

/-- State space at `0`-indexed step `k` (`1`-indexed time `n = k + 1`). -/
abbrev CAGraphState (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (k : ℕ) : Type _ :=
  {G : SimpleGraph (V₀ ⊕ ℕ) // IsSupportedOn (caVertexFinset V₀ (k + 1)) G}
/-- Discrete measurable space structure on the finite state space `CAGraphState V₀ k`. -/
instance instDiscreteMeasurableSpaceCAGraphState (V₀ : Type*) [Fintype V₀] [DecidableEq V₀]
    (k : ℕ) : DiscreteMeasurableSpace (CAGraphState V₀ k) := inferInstance

/-- Initial state `caInitState G₁` at `k = 0` (`n = 1`). -/
@[expose] def caInitState {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (G₁ : SimpleGraph V₀) :
    CAGraphState V₀ 0 := ⟨liftInitialGraph G₁, isSupportedOn_liftInitialGraph G₁⟩
theorem caInitState_def {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (G₁ : SimpleGraph V₀) :
    caInitState G₁ = ⟨liftInitialGraph G₁, isSupportedOn_liftInitialGraph G₁⟩ := rfl

/-- Deterministic graph transition induced by a sampled `m`-tuple `t`. -/
@[expose] noncomputable def caStepOfSample {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (k : ℕ) (g : CAGraphState V₀ k) {m : ℕ} (t : Fin m → ↥(caVertexFinset V₀ (k + 1))) :
    CAGraphState V₀ (k + 1) := by
  classical
  exact ⟨caAppendStep (k + 1) g.1 (Finset.univ.image fun r ↦ (t r).1),
    isSupportedOn_caAppendStep (Nat.succ_pos k) g.2 fun _ hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact (t r).2⟩
/-- Underlying graph of `caStepOfSample k g t` as `caAppendStep` on the sampled vertex image. -/
theorem caStepOfSample_coe {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (k : ℕ)
    (g : CAGraphState V₀ k) {m : ℕ} (t : Fin m → ↥(caVertexFinset V₀ (k + 1))) :
    (caStepOfSample k g t).1 = caAppendStep (k + 1) g.1 (Finset.univ.image fun r ↦ (t r).1) := by
  classical rfl

/-- One-step transition `PMF` from `CAGraphState V₀ k` to `CAGraphState V₀ (k + 1)`. -/
@[expose] noncomputable def caStepPMF (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (f : ℝ → ℝ) (ε : ℝ)
    (m k : ℕ) (g : CAGraphState V₀ k) : PMF (CAGraphState V₀ (k + 1)) := by
  classical
  exact if h : (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧ 0 ≤ ε ∧ 0 < m ∧
      m ≤ ((caVertexFinset V₀ (k + 1)).filter fun i ↦
        0 < caNodeWeight (V₀ := V₀) f ε (k + 1) g.1 i).card
    then (successiveSamplePMF h.1 h.2.1 (k + 1) g.1 h.2.2.1 h.2.2.2).map (caStepOfSample k g)
    else PMF.pure ⟨caAppendStep (k + 1) g.1 ∅,
      isSupportedOn_caAppendStep (Nat.succ_pos k) g.2 (Finset.empty_subset _)⟩
theorem caStepPMF_def (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (f : ℝ → ℝ) (ε : ℝ)
    (m k : ℕ) (g : CAGraphState V₀ k) : caStepPMF V₀ f ε m k g = by
  classical
  exact if h : (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧ 0 ≤ ε ∧ 0 < m ∧
      m ≤ ((caVertexFinset V₀ (k + 1)).filter fun i ↦
        0 < caNodeWeight (V₀ := V₀) f ε (k + 1) g.1 i).card
    then (successiveSamplePMF h.1 h.2.1 (k + 1) g.1 h.2.2.1 h.2.2.2).map (caStepOfSample k g)
    else PMF.pure ⟨caAppendStep (k + 1) g.1 ∅,
      isSupportedOn_caAppendStep (Nat.succ_pos k) g.2 (Finset.empty_subset _)⟩ := rfl

/-- One-step Markov kernel at time `k` for the clustering attachment process. -/
@[expose] noncomputable def caTransitionKernel (V₀ : Type*) [Fintype V₀] [DecidableEq V₀]
    (f : ℝ → ℝ) (ε : ℝ) (m k : ℕ) :
    Kernel (Π i : Finset.Iic k, CAGraphState V₀ i) (CAGraphState V₀ (k + 1)) where
  toFun hist := (caStepPMF V₀ f ε m k (hist ⟨k, Finset.mem_Iic.2 le_rfl⟩)).toMeasure
  measurable' := (measurable_of_countable fun g : CAGraphState V₀ k ↦
    (caStepPMF V₀ f ε m k g).toMeasure).comp
    (measurable_pi_apply (⟨k, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic k))
@[simp] theorem caTransitionKernel_apply (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (f : ℝ → ℝ)
    (ε : ℝ) (m k : ℕ) (hist : Π i : Finset.Iic k, CAGraphState V₀ i) :
    caTransitionKernel V₀ f ε m k hist =
      (caStepPMF V₀ f ε m k (hist ⟨k, Finset.mem_Iic.2 le_rfl⟩)).toMeasure := rfl
/-- `caTransitionKernel V₀ f ε m k` is a Markov kernel. -/
instance instIsMarkovKernelCaTransitionKernel (V₀ : Type*) [Fintype V₀] [DecidableEq V₀]
    (f : ℝ → ℝ) (ε : ℝ) (m k : ℕ) : IsMarkovKernel (caTransitionKernel V₀ f ε m k) :=
  ⟨fun hist ↦ by rw [caTransitionKernel_apply]; infer_instance⟩

section TrajProps
variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]

/-- Canonical Ionescu--Tulcea trajectory probability measure for the CA process. -/
@[expose] noncomputable def caTrajMeasure (G₁ : SimpleGraph V₀) (f : ℝ → ℝ) (ε : ℝ) (m : ℕ) :
    Measure (Π k : ℕ, CAGraphState V₀ k) :=
  Kernel.trajMeasure (Measure.dirac (caInitState G₁)) (caTransitionKernel V₀ f ε m)
theorem caTrajMeasure_def (G₁ : SimpleGraph V₀) (f : ℝ → ℝ) (ε : ℝ) (m : ℕ) :
    caTrajMeasure G₁ f ε m =
      Kernel.trajMeasure (Measure.dirac (caInitState G₁)) (caTransitionKernel V₀ f ε m) := rfl
/-- `caTrajMeasure G₁ f ε m` is a probability measure on `Π k : ℕ, CAGraphState V₀ k`. -/
instance instIsProbabilityMeasureCaTrajMeasure (G₁ : SimpleGraph V₀) (f : ℝ → ℝ) (ε : ℝ) (m : ℕ) :
    IsProbabilityMeasure (caTrajMeasure G₁ f ε m) := by rw [caTrajMeasure_def]; infer_instance
/-- Under `caTrajMeasure G₁ f ε m`, the initial state `ω 0` almost surely equals `caInitState G₁`.
-/
theorem caTrajMeasure_ae_eq_init (G₁ : SimpleGraph V₀) (f : ℝ → ℝ) (ε : ℝ) (m : ℕ) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m), ω 0 = caInitState G₁ :=
  trajMeasure_dirac_ae_eq_zero (caInitState G₁) (caTransitionKernel V₀ f ε m)

private lemma caTrajMeasure_ae_step_rel (G₁ : SimpleGraph V₀) (f : ℝ → ℝ) (ε : ℝ) (m : ℕ)
    {k : ℕ} (P : CAGraphState V₀ k → Prop) (Q : CAGraphState V₀ k → CAGraphState V₀ (k + 1) → Prop)
    (hstep : ∀ g, P g → ∀ g' ∈ (caStepPMF V₀ f ε m k g).support, Q g g')
    (hPk : ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m), P (ω k)) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m), Q (ω k) (ω (k + 1)) := by
  refine trajMeasure_ae_step_rel (caInitState G₁) (caTransitionKernel V₀ f ε m) P Q
    (fun hist hP ↦ ?_) hPk
  rw [caTransitionKernel_apply, ae_iff,
    PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
  exact fun g' hg' hnot ↦ hnot (hstep _ hP g' hg')

private lemma mem_support_caStepPMF_feasible {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    {ε : ℝ} (hε : 0 ≤ ε) {m k : ℕ} (hm0 : 0 < m) (g : CAGraphState V₀ k)
    (hfeas : ∃ inst : DecidableRel g.1.Adj, m ≤ ((caVertexFinset V₀ (k + 1)).filter fun i ↦
      0 < @caNodeWeight V₀ _ _ f ε (k + 1) g.1 inst i).card)
    {g' : CAGraphState V₀ (k + 1)} (hg' : g' ∈ (caStepPMF V₀ f ε m k g).support) :
    ∃ t : Fin m → ↥(caVertexFinset V₀ (k + 1)),
      Function.Injective t ∧ g' = caStepOfSample k g t := by
  classical
  rw [caStepPMF_def] at hg'; split_ifs at hg' with hc
  · rw [PMF.mem_support_map_iff] at hg'; rcases hg' with ⟨t, ht_supp, rfl⟩
    have hpos : 0 < successiveSampleWeight V₀ f ε (k + 1) g.1 (fun r ↦ (t r).1) := by
      rw [PMF.mem_support_iff, successiveSamplePMF_apply] at ht_supp
      by_contra! hle; exact ht_supp (ENNReal.ofReal_of_nonpos hle)
    refine ⟨t, fun a b hab ↦ by_contra fun hnab ↦ ?_, rfl⟩
    have hni : ¬ Function.Injective (fun r : Fin m ↦ (t r).1) :=
      fun h ↦ hnab (h (congrArg Subtype.val hab))
    simp [successiveSampleWeight_def, hni] at hpos
  · exfalso; obtain ⟨inst, hcard⟩ := hfeas; apply hc; refine ⟨hf, hε, hm0, ?_⟩
    convert hcard using 2; ext i; simp only [Finset.mem_filter, and_congr_right_iff]
    intro _; exact iff_of_eq (congrArg (fun d ↦ 0 < @caNodeWeight _ _ _ f ε (k + 1) g.1 d i)
      (Subsingleton.elim _ _))

private lemma chosen_of_caStepOfSample {k m : ℕ} {g : CAGraphState V₀ k}
    {g' : CAGraphState V₀ (k + 1)} (t : Fin m → ↥(caVertexFinset V₀ (k + 1)))
    (ht : Function.Injective t) (heq : g' = caStepOfSample k g t) :
    ∃ chosen ⊆ caVertexFinset V₀ (k + 1), chosen.card = m ∧
      g'.1 = caAppendStep (k + 1) g.1 chosen := by
  refine ⟨Finset.univ.image (fun r ↦ (t r).1), fun x hx ↦ ?_, ?_, by rw [heq, caStepOfSample_coe]⟩
  · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact (t r).2
  · rw [Finset.card_image_of_injective _ fun _ _ h ↦ ht (Subtype.ext h), Finset.card_fin]

private lemma exists_card_caActiveVertices_of_eq {f : ℝ → ℝ} {n m : ℕ}
    {A B : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel B.Adj] (h : A = B)
    (hm : m ≤ (caActiveVertices V₀ f n B).card) :
    ∃ inst : DecidableRel A.Adj, m ≤ (@caActiveVertices V₀ _ _ f n A inst).card := by
  subst h; exact ⟨inferInstance, hm⟩

/-- Under `0 < ε` and `m ≤ Fintype.card V₀`, `caTrajMeasure` almost surely satisfies
positive-weight feasibility and valid `m`-node transitions at all steps `k : ℕ`. -/
theorem caTrajMeasure_ae_feasible_of_pos_eps (G₁ : SimpleGraph V₀) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm0 : 0 < m)
    (hm : m ≤ Fintype.card V₀) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m), (ω 0 = caInitState G₁) ∧
      (∀ k : ℕ, ∃ chosen ⊆ caVertexFinset V₀ (k + 1), chosen.card = m ∧
        (ω (k + 1)).1 = caAppendStep (k + 1) (ω k).1 chosen) ∧
      (∀ k : ℕ, ∃ inst : DecidableRel (ω k).1.Adj,
        m ≤ ((caVertexFinset V₀ (k + 1)).filter fun i ↦
          0 < @caNodeWeight V₀ _ _ f ε (k + 1) (ω k).1 inst i).card) := by
  have hfeas : ∀ k (g : CAGraphState V₀ k), ∃ inst : DecidableRel g.1.Adj,
      m ≤ ((caVertexFinset V₀ (k + 1)).filter fun i ↦
        0 < @caNodeWeight V₀ _ _ f ε (k + 1) g.1 inst i).card := fun k g ↦ by
    classical
    refine ⟨inferInstance, ?_⟩
    rw [card_filter_pos_caNodeWeight_of_pos_eps hf hε, card_caVertexFinset (Nat.succ_pos k),
      card_caVertexFinset_one]; omega
  have hsteps : ∀ k : ℕ, ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m),
      ∃ chosen ⊆ caVertexFinset V₀ (k + 1), chosen.card = m ∧
        (ω (k + 1)).1 = caAppendStep (k + 1) (ω k).1 chosen := fun k ↦
    caTrajMeasure_ae_step_rel G₁ f ε m (fun _ ↦ True)
      (fun g g' ↦ ∃ chosen ⊆ caVertexFinset V₀ (k + 1), chosen.card = m ∧
        g'.1 = caAppendStep (k + 1) g.1 chosen)
      (fun g _ g' hg' ↦
        let ⟨t, ht, heq⟩ := mem_support_caStepPMF_feasible hf hε.le hm0 g (hfeas k g) hg'
        chosen_of_caStepOfSample t ht heq)
      (Filter.Eventually.of_forall fun _ ↦ trivial)
  filter_upwards [caTrajMeasure_ae_eq_init G₁ f ε m, ae_all_iff.mpr hsteps] with ω h0 hs
  exact ⟨h0, hs, fun k ↦ hfeas k (ω k)⟩

/-- Under `0 ≤ ε`, `IsZeroAtZeroPosOnIoc f`, and `m ≤ (activeVertexFinset G₁ f).card`,
`caTrajMeasure` almost surely preserves `m ≤ #(caActiveVertices ...)` and valid `m`-node steps. -/
theorem caTrajMeasure_ae_feasible_of_active (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) (hf_pos : IsZeroAtZeroPosOnIoc f)
    {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (hm0 : 0 < m) (hm : m ≤ (activeVertexFinset G₁ f).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m), (ω 0 = caInitState G₁) ∧
      (∀ k : ℕ, ∃ inst : DecidableRel (ω k).1.Adj,
        m ≤ (@caActiveVertices V₀ _ _ f (k + 1) (ω k).1 inst).card ∧
        m ≤ ((caVertexFinset V₀ (k + 1)).filter fun i ↦
          0 < @caNodeWeight V₀ _ _ f ε (k + 1) (ω k).1 inst i).card) ∧
      (∀ k : ℕ, ∃ chosen ⊆ caVertexFinset V₀ (k + 1), chosen.card = m ∧
        (ω (k + 1)).1 = caAppendStep (k + 1) (ω k).1 chosen) := by
  let P : ∀ k, CAGraphState V₀ k → Prop := fun k g ↦ ∃ inst : DecidableRel g.1.Adj,
    m ≤ (@caActiveVertices V₀ _ _ f (k + 1) g.1 inst).card
  have hfeas : ∀ k g, P k g → ∃ inst0 : DecidableRel g.1.Adj,
      m ≤ ((caVertexFinset V₀ (k + 1)).filter fun i ↦
        0 < @caNodeWeight V₀ _ _ f ε (k + 1) g.1 inst0 i).card := fun k g ⟨inst, hact⟩ ↦
    ⟨inst, hact.trans (card_active_le_card_filter_pos_caNodeWeight hf hε (k + 1) g.1)⟩
  have hind : ∀ k : ℕ, ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m), P k (ω k) := fun k ↦ by
    induction k with
    | zero =>
      filter_upwards [caTrajMeasure_ae_eq_init G₁ f ε m] with ω h0
      have h0' : (ω 0).1 = liftInitialGraph G₁ := congrArg Subtype.val h0
      exact exists_card_caActiveVertices_of_eq h0'
        (by rw [show (0 + 1 : ℕ) = 1 from rfl, card_caActiveVertices_liftInitialGraph]; exact hm)
    | succ k ih =>
      refine caTrajMeasure_ae_step_rel G₁ f ε m (P k) (fun _ g' ↦ P (k + 1) g')
        (fun g hg g' hg' ↦ ?_) ih
      classical
      have ⟨_, hact⟩ := hg
      obtain ⟨t, _, heq⟩ := mem_support_caStepPMF_feasible hf hε hm0 g (hfeas k g hg) hg'
      refine exists_card_caActiveVertices_of_eq (by rw [heq, caStepOfSample_coe])
        (hact.trans (Finset.card_le_card ?_))
      convert caActiveVertices_subset_caAppendStep hf_pos (k + 1) g.1
        (Finset.univ.image fun r ↦ (t r).1)
  have hsteps : ∀ k : ℕ, ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m),
      ∃ chosen ⊆ caVertexFinset V₀ (k + 1), chosen.card = m ∧
        (ω (k + 1)).1 = caAppendStep (k + 1) (ω k).1 chosen := fun k ↦
    caTrajMeasure_ae_step_rel G₁ f ε m (P k)
      (fun g g' ↦ ∃ chosen ⊆ caVertexFinset V₀ (k + 1), chosen.card = m ∧
        g'.1 = caAppendStep (k + 1) g.1 chosen)
      (fun g hg g' hg' ↦
        let ⟨t, ht, heq⟩ := mem_support_caStepPMF_feasible hf hε hm0 g (hfeas k g hg) hg'
        chosen_of_caStepOfSample t ht heq)
      (hind k)
  filter_upwards [caTrajMeasure_ae_eq_init G₁ f ε m, ae_all_iff.mpr hind,
    ae_all_iff.mpr hsteps] with ω h0 hi hs
  refine ⟨h0, fun k ↦ ?_, hs⟩; obtain ⟨inst, hact⟩ := hi k
  exact ⟨inst, hact, hact.trans (card_active_le_card_filter_pos_caNodeWeight hf hε (k + 1) (ω k).1)⟩

private lemma card_supportedEdgeFinset_traj_of_steps (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    {m : ℕ} {ω : Π k : ℕ, CAGraphState V₀ k} (h0 : ω 0 = caInitState G₁)
    (hsteps : ∀ k : ℕ, ∃ chosen ⊆ caVertexFinset V₀ (k + 1), chosen.card = m ∧
      (ω (k + 1)).1 = caAppendStep (k + 1) (ω k).1 chosen) (k : ℕ) :
    ∃ inst : DecidableRel (ω k).1.Adj,
      (@supportedEdgeFinset _ _ (caVertexFinset V₀ (k + 1)) (ω k).1 inst).card =
        G₁.edgeFinset.card + m * k := by
  classical
  have hcongr : ∀ {A B : SimpleGraph (V₀ ⊕ ℕ)} (h : A = B) (iA : DecidableRel A.Adj)
      (iB : DecidableRel B.Adj) (S : Finset (V₀ ⊕ ℕ)),
      (@supportedEdgeFinset _ _ S A iA).card = (@supportedEdgeFinset _ _ S B iB).card := by
    intro A B h _ _ S; subst h
    exact congrArg (fun d ↦ (@supportedEdgeFinset _ _ S _ d).card) (Subsingleton.elim _ _)
  refine ⟨inferInstance, ?_⟩
  induction k with
  | zero =>
    have h0' : (ω 0).1 = liftInitialGraph G₁ := congrArg Subtype.val h0
    rw [hcongr h0' _ (instDecidableRelLiftInitialGraphAdj G₁) (caVertexFinset V₀ 1),
      card_supportedEdgeFinset_liftInitialGraph, mul_zero, add_zero]
  | succ k ih =>
    obtain ⟨chosen, hsub, hcard, hstep⟩ := hsteps k
    rw [hcongr hstep _ inferInstance (caVertexFinset V₀ (k + 1 + 1)),
      card_supportedEdgeFinset_caAppendStep (Nat.succ_pos k) (ω k).2 hsub,
      ih, hcard, Nat.mul_succ, add_assoc]

/-- Under `0 < ε` and `m ≤ Fintype.card V₀`, `caTrajMeasure` almost surely satisfies the edge-count
evolution `#E_{k + 1} = #E_1 + m * k` at all steps `k : ℕ`. -/
theorem caTrajMeasure_ae_card_edges_of_pos_eps (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm0 : 0 < m) (hm : m ≤ Fintype.card V₀) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m), ∀ k : ℕ, ∃ inst : DecidableRel (ω k).1.Adj,
      (@supportedEdgeFinset _ _ (caVertexFinset V₀ (k + 1)) (ω k).1 inst).card =
        G₁.edgeFinset.card + m * k := by
  filter_upwards [caTrajMeasure_ae_feasible_of_pos_eps G₁ hf hε hm0 hm] with ω ⟨h0, hsteps, _⟩ k
  exact card_supportedEdgeFinset_traj_of_steps G₁ h0 hsteps k

/-- Under `0 ≤ ε`, `IsZeroAtZeroPosOnIoc f`, and `m ≤ (activeVertexFinset G₁ f).card`,
`caTrajMeasure` almost surely satisfies the edge-count evolution `#E_{k + 1} = #E_1 + m * k` at all
steps `k : ℕ`. -/
theorem caTrajMeasure_ae_card_edges_of_active (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) (hf_pos : IsZeroAtZeroPosOnIoc f)
    {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (hm0 : 0 < m) (hm : m ≤ (activeVertexFinset G₁ f).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m), ∀ k : ℕ, ∃ inst : DecidableRel (ω k).1.Adj,
      (@supportedEdgeFinset _ _ (caVertexFinset V₀ (k + 1)) (ω k).1 inst).card =
        G₁.edgeFinset.card + m * k := by
  filter_upwards [caTrajMeasure_ae_feasible_of_active G₁ hf hf_pos hε hm0 hm]
    with ω ⟨h0, _, hsteps⟩ k
  exact card_supportedEdgeFinset_traj_of_steps G₁ h0 hsteps k

end TrajProps

end TrajectoryMeasure

end Papers.arxiv_2401_11548
