module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v1),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07979.BernoulliGCR
public import Papers.arxiv_2405_07979.GeneralBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_07979.HorvitzThompsonGeneral
import TauCeti.Order.Partition.Finpartition

/-!
# Variance Bounds Under Bernoulli Graph Cluster Randomization

Neighborhood-restriction independence, closed-form variance proxy quadratic form, `γ_i^2` upper
bounds, general and simplified `GCR(C, p)` estimator variance bounds, and errata counterexamples
from Sections 5.1–5.2 and Appendix A.1 (`5_variance.tex`, `a1_proof_details.tex` in
`arXiv:2405.07979v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07979.indepFun_nbhdRestrict_gcrMeasure_iff`
* `Papers.arxiv_2405_07979.psiVec_pinv_clusterDesignMatrix_bernoulli_eq`,
  `Papers.arxiv_2405_07979.gammaParam_sq_gcrMeasure_eq` (`lem:quadratic_form_sum`)
* `Papers.arxiv_2405_07979.gammaParam_sq_gcrMeasure_le`,
  `Papers.arxiv_2405_07979.gammaParam_sq_gcrMeasure_le_of_le`,
  `Papers.arxiv_2405_07979.gammaParam_sq_gcrMeasure_le_min_prob`,
  `Papers.arxiv_2405_07979.not_gammaParam_sq_gcrMeasure_le_of_p_gt_half` (`lem:gamma_bound`)
* `Papers.arxiv_2405_07979.variance_tteHat_gcrMeasure_le`,
  `Papers.arxiv_2405_07979.card_not_disjoint_clusterNbhd_le`,
  `Papers.arxiv_2405_07979.variance_tteHat_gcrMeasure_simplified_le_maxOutDegree`,
  `Papers.arxiv_2405_07979.variance_tteHat_gcrMeasure_simplified_le_of_isSymmetric`,
  `Papers.arxiv_2405_07979.not_variance_tteHat_gcrMeasure_le_maxInDegree_directed_star`

## Source correspondence & errata

* `5_variance.tex`, `a1_proof_details.tex` (`arXiv:2405.07979v1`):
  `lem:quadratic_form_sum`, `lem:gamma_bound`, `eq:gamma_bound_gcr`, `thm:pi_gcr`.
* Lemma 3 requires `p ≤ 1 / 2` (or replacing `p` by `min p (1 - p)`), and Corollary 3 requires
  `maxOutDegree G` on directed graphs (recovering `maxInDegree G` when `G.IsSymmetric`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset ENNReal NNReal ProbabilityTheory

/-! ### GCR Neighborhood Restriction Independence -/

section GCRIndependence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `GCR(C, p)` with `0 < p` and `p < 1`, the neighborhood treatment restrictions
`nbhdRestrict G i` and `nbhdRestrict G j` are independent if and only if the cluster
neighborhoods `clusterNbhd G C i` and `clusterNbhd G C j` are disjoint. -/
theorem indepFun_nbhdRestrict_gcrMeasure_iff (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i j : V) :
    IndepFun (nbhdRestrict G i) (nbhdRestrict G j) (gcrMeasure C p) ↔
      Disjoint (clusterNbhd G C i) (clusterNbhd G C j) := by
  constructor
  · intro hIndep
    by_contra hNotDisj
    obtain ⟨K₀, hKi, hKj⟩ := Finset.not_disjoint_iff.mp hNotDisj
    obtain ⟨u, hu, huK⟩ := mem_clusterNbhd_iff.mp hKi
    obtain ⟨v, hv, hvK⟩ := mem_clusterNbhd_iff.mp hKj
    have hIndep_uv :
        IndepFun (fun z : V → Bool ↦ z u) (fun z : V → Bool ↦ z v) (gcrMeasure C p) := by
      have h1 : (fun z : V → Bool ↦ z u) =
          (fun f : inNbhd G i → Bool ↦ f ⟨u, hu⟩) ∘ nbhdRestrict G i := by ext z; simp
      have h2 : (fun z : V → Bool ↦ z v) =
          (fun f : inNbhd G j → Bool ↦ f ⟨v, hv⟩) ∘ nbhdRestrict G j := by ext z; simp
      rw [h1, h2]
      exact hIndep.comp (measurable_of_finite _) (measurable_of_finite _)
    have hmeas_uv := hIndep_uv.measure_inter_preimage_eq_mul {true} {true}
      MeasurableSet.of_discrete MeasurableSet.of_discrete
    have hprob : ∀ x : V,
        (gcrMeasure C p) ((fun z : V → Bool ↦ z x) ⁻¹' {true}) =
          bernoulliBoolMeasure p {true} := fun x ↦ by
      let Kx : C.parts := ⟨C.part x, C.part_mem.mpr (Finset.mem_univ x)⟩
      have hpre : clusterToUnit C ⁻¹' ((fun z : V → Bool ↦ z x) ⁻¹' {true}) =
          (({Kx} : Finset C.parts) : Set C.parts).pi (fun _ ↦ {true}) := by
        ext w; simp [Kx, clusterToUnit_apply]
      rw [gcrMeasure_def, Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
        hpre, bernoulliClusterMeasure_def, Measure.pi_pi_finset, Finset.prod_singleton]
    have hinter : (gcrMeasure C p) (((fun z : V → Bool ↦ z u) ⁻¹' {true}) ∩
          ((fun z : V → Bool ↦ z v) ⁻¹' {true})) = bernoulliBoolMeasure p {true} := by
      have hpre : clusterToUnit C ⁻¹' (((fun z : V → Bool ↦ z u) ⁻¹' {true}) ∩
            ((fun z : V → Bool ↦ z v) ⁻¹' {true})) =
          clusterToUnit C ⁻¹' ((fun z : V → Bool ↦ z u) ⁻¹' {true}) := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff,
          clusterToUnit_apply]
        have hpart : (⟨C.part u, C.part_mem.mpr (Finset.mem_univ u)⟩ : C.parts) =
            ⟨C.part v, C.part_mem.mpr (Finset.mem_univ v)⟩ := Subtype.ext (huK.trans hvK.symm)
        rw [hpart]; exact ⟨And.left, fun h ↦ ⟨h, h⟩⟩
      rw [gcrMeasure_def, Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
        hpre, ← Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
        ← gcrMeasure_def, hprob u]
    rw [hinter, hprob u, hprob v] at hmeas_uv
    have hreal := congrArg ENNReal.toReal hmeas_uv
    rw [ENNReal.toReal_mul, ← Measure.real_def,
      bernoulliBoolMeasure_singleton_real hp0.le hp1.le true] at hreal
    simp only [↓reduceIte] at hreal; nlinarith
  · intro hDisj
    let Si : Finset C.parts := Finset.univ.filter fun K ↦ K.1 ∈ clusterNbhd G C i
    let Sj : Finset C.parts := Finset.univ.filter fun K ↦ K.1 ∈ clusterNbhd G C j
    have hSij : Disjoint Si Sj := Finset.disjoint_left.mpr fun K hKi hKj ↦
      Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hKi).2 (Finset.mem_filter.mp hKj).2
    have hind_pi : iIndepFun (fun (K : C.parts) (w : C.parts → Bool) ↦ w K)
        (bernoulliClusterMeasure C p) := by
      rw [bernoulliClusterMeasure_def]
      exact ProbabilityTheory.iIndepFun_pi (X := fun _ (b : Bool) ↦ b)
        fun _ ↦ measurable_id.aemeasurable
    have hind_fin := hind_pi.indepFun_finset Si Sj hSij fun K ↦ measurable_pi_apply K
    let phi : (k : V) → (Finset.univ.filter (fun K : C.parts ↦ K.1 ∈ clusterNbhd G C k) → Bool) →
        (inNbhd G k → Bool) := fun k f x ↦
      f ⟨⟨C.part x.1, C.part_mem.mpr (Finset.mem_univ x.1)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_clusterNbhd_iff.mpr ⟨x.1, x.2, rfl⟩⟩⟩
    have hcomp_i : nbhdRestrict G i ∘ clusterToUnit C =
        phi i ∘ fun (w : C.parts → Bool) (K : Si) ↦ w K.1 := by ext w x; simp [phi]; rfl
    have hcomp_j : nbhdRestrict G j ∘ clusterToUnit C =
        phi j ∘ fun (w : C.parts → Bool) (K : Sj) ↦ w K.1 := by ext w x; simp [phi]; rfl
    have hind_comp : IndepFun (nbhdRestrict G i ∘ clusterToUnit C)
        (nbhdRestrict G j ∘ clusterToUnit C) (bernoulliClusterMeasure C p) := by
      rw [hcomp_i, hcomp_j]; exact hind_fin.comp (measurable_of_finite _) (measurable_of_finite _)
    rw [gcrMeasure_def, indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    rw [Measure.map_apply (measurable_of_finite _)
        ((hs.preimage (measurable_of_finite _)).inter (ht.preimage (measurable_of_finite _))),
      Measure.map_apply (measurable_of_finite _) (hs.preimage (measurable_of_finite _)),
      Measure.map_apply (measurable_of_finite _) (ht.preimage (measurable_of_finite _))]
    exact hind_comp.measure_inter_preimage_eq_mul s t hs ht

end GCRIndependence

/-! ### Lemma 7: Closed-Form Quadratic Form Sum -/

section QuadraticFormSum

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma subset_mem_clusterSubsets {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {β : ℕ} {i : V} {A X : Finset (Finset V)}
    (hAX : A ⊆ X) (hX : X ∈ clusterSubsets G C β i) : A ∈ clusterSubsets G C β i :=
  mem_clusterSubsets_iff.mpr ⟨hAX.trans (mem_clusterSubsets_iff.mp hX).1,
    (Finset.card_le_card hAX).trans (mem_clusterSubsets_iff.mp hX).2⟩

omit [Fintype V] in
private lemma sum_powerset_erase_empty_neg_inv_pow {p : ℝ} (hp0 : p ≠ 0) (X : Finset (Finset V)) :
    (∑ W ∈ X.powerset.erase ∅, (-p⁻¹ : ℝ) ^ #W) = ((p - 1) / p) ^ #X - 1 := by
  have hsum : (∑ W ∈ X.powerset, (-p⁻¹ : ℝ) ^ #W) = ((p - 1) / p) ^ #X := by
    have h1 : (∑ W ∈ X.powerset, (-p⁻¹ : ℝ) ^ #W) =
        ∑ W ∈ X.powerset, (-p⁻¹ : ℝ) ^ #W * (1 : ℝ) ^ (#X - #W) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [h1, Finset.sum_pow_mul_eq_add_pow]; congr 1; field_simp [hp0]; ring
  rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset X), hsum, Finset.card_empty, pow_zero]

/-- Closed-form binomial identity (`lem:quadratic_form_sum`, `a1_proof_details.tex:71-77`) for the
cluster quadratic form `(ψ_i^β)ᵀ E[w̃_i^β (w̃_i^β)ᵀ]† ψ_i^β` under `Bern(p)^C` (`0 < p < 1`). -/
theorem psiVec_pinv_clusterDesignMatrix_bernoulli_eq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (β : ℕ) (i : V) :
    psiVec G C β i ⬝ᵥ
        ((clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv *ᵥ psiVec G C β i) =
      ∑ x ∈ Finset.Icc 1 (min β #(clusterNbhd G C i)),
        ((#(clusterNbhd G C i)).choose x : ℝ) *
          (((1 - p) / p) ^ x - 2 * (-1 : ℝ) ^ x + (p / (1 - p)) ^ x) := by
  have hp0' : p ≠ 0 := hp0.ne'
  have hp1' : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  set S := clusterSubsets G C β i
  rw [pinv_clusterDesignMatrix_bernoulli G C hp0 hp1, dotProduct]
  simp_rw [mulVec, dotProduct, bernoulliClusterInv_apply, psiVec_apply]
  rw [Finset.sum_coe_sort S (fun V_sub ↦
    (if V_sub = ∅ then 0 else 1) * ∑ W_sub : S, ((-p⁻¹) ^ (#V_sub + #W_sub.1) *
      ∑ X ∈ S.filter (fun X ↦ V_sub ∪ W_sub.1 ⊆ X), (p / (1 - p)) ^ #X) *
        (if W_sub.1 = ∅ then 0 else 1))]
  have houter : ∀ V_sub ∈ S,
      (if V_sub = ∅ then 0 else 1) * (∑ W_sub : S, ((-p⁻¹) ^ (#V_sub + #W_sub.1) *
        ∑ X ∈ S.filter (fun X ↦ V_sub ∪ W_sub.1 ⊆ X), (p / (1 - p)) ^ #X) *
          (if W_sub.1 = ∅ then 0 else 1)) =
      ∑ X ∈ S, ∑ W_sub ∈ S, if V_sub ≠ ∅ ∧ W_sub ≠ ∅ ∧ V_sub ⊆ X ∧ W_sub ⊆ X then
        (p / (1 - p)) ^ #X * (-p⁻¹) ^ #V_sub * (-p⁻¹) ^ #W_sub else 0 := fun V_sub _ ↦ by
    rw [Finset.sum_coe_sort S (fun W_sub ↦ ((-p⁻¹) ^ (#V_sub + #W_sub) *
      ∑ X ∈ S.filter (fun X ↦ V_sub ∪ W_sub ⊆ X), (p / (1 - p)) ^ #X) *
        (if W_sub = ∅ then 0 else 1)), Finset.mul_sum]
    have hW : ∀ W_sub ∈ S, (if V_sub = ∅ then 0 else 1) * (((-p⁻¹) ^ (#V_sub + #W_sub) *
        ∑ X ∈ S.filter (fun X ↦ V_sub ∪ W_sub ⊆ X), (p / (1 - p)) ^ #X) *
          (if W_sub = ∅ then 0 else 1)) = ∑ X ∈ S,
        if V_sub ≠ ∅ ∧ W_sub ≠ ∅ ∧ V_sub ⊆ X ∧ W_sub ⊆ X then
          (p / (1 - p)) ^ #X * (-p⁻¹) ^ #V_sub * (-p⁻¹) ^ #W_sub else 0 := fun W_sub _ ↦ by
      rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      simp only [Finset.union_subset_iff, pow_add]
      by_cases hV : V_sub = ∅ <;> by_cases hW0 : W_sub = ∅ <;>
        by_cases hVX : V_sub ⊆ X <;> by_cases hWX : W_sub ⊆ X <;>
        simp [hV, hW0, hVX, hWX]; ring
    rw [Finset.sum_congr rfl hW, Finset.sum_comm]
  rw [Finset.sum_congr rfl houter, Finset.sum_comm]
  have hterm : ∀ X ∈ S, (∑ V_sub ∈ S, ∑ W_sub ∈ S,
        if V_sub ≠ ∅ ∧ W_sub ≠ ∅ ∧ V_sub ⊆ X ∧ W_sub ⊆ X then
          (p / (1 - p)) ^ #X * (-p⁻¹) ^ #V_sub * (-p⁻¹) ^ #W_sub else 0) =
      ((1 - p) / p) ^ #X - 2 * (-1 : ℝ) ^ #X + (p / (1 - p)) ^ #X := fun X hX ↦ by
    have hflt : S.filter (fun A ↦ A ≠ ∅ ∧ A ⊆ X) = X.powerset.erase ∅ := by
      ext A; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
      exact ⟨fun ⟨_, hne, hAX⟩ ↦ ⟨hne, hAX⟩,
        fun ⟨hne, hAX⟩ ↦ ⟨subset_mem_clusterSubsets hAX hX, hne, hAX⟩⟩
    have hfact : ∀ V_sub ∈ S, (∑ W_sub ∈ S,
          if V_sub ≠ ∅ ∧ W_sub ≠ ∅ ∧ V_sub ⊆ X ∧ W_sub ⊆ X then
            (p / (1 - p)) ^ #X * (-p⁻¹) ^ #V_sub * (-p⁻¹) ^ #W_sub else 0) =
        (p / (1 - p)) ^ #X * (if V_sub ≠ ∅ ∧ V_sub ⊆ X then (-p⁻¹) ^ #V_sub else 0) *
          ∑ W_sub ∈ X.powerset.erase ∅, (-p⁻¹) ^ #W_sub := fun V_sub _ ↦ by
      rw [← hflt, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W_sub _ ↦ ?_
      by_cases hV : V_sub ≠ ∅ ∧ V_sub ⊆ X <;> by_cases hW : W_sub ≠ ∅ ∧ W_sub ⊆ X <;>
        simp [hV, hW]; tauto
    rw [Finset.sum_congr rfl hfact, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_filter,
      hflt, sum_powerset_erase_empty_neg_inv_pow hp0', mul_assoc]
    have hc1 : (p / (1 - p)) * ((p - 1) / p) = -1 := by field_simp [hp0', hp1']; ring
    have hc2 : (p / (1 - p)) * ((p - 1) / p) * ((p - 1) / p) = (1 - p) / p := by
      field_simp [hp0', hp1']; ring
    calc
      (p / (1 - p)) ^ #X * ((((p - 1) / p) ^ #X - 1) * (((p - 1) / p) ^ #X - 1))
          = ((p / (1 - p)) * ((p - 1) / p) * ((p - 1) / p)) ^ #X -
              2 * ((p / (1 - p)) * ((p - 1) / p)) ^ #X + (p / (1 - p)) ^ #X := by
          simp only [mul_pow]; ring
      _ = ((1 - p) / p) ^ #X - 2 * (-1 : ℝ) ^ #X + (p / (1 - p)) ^ #X := by rw [hc2, hc1]
  rw [Finset.sum_congr rfl hterm]
  change ∑ X ∈ clusterSubsets G C β i, _ = _
  rw [clusterSubsets_def, Finset.powersetCardLe_eq_biUnion,
    Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun X hX₁ hX₂ ↦
      hne ((Finset.mem_powersetCard.mp hX₁).2.symm.trans (Finset.mem_powersetCard.mp hX₂).2))]
  have hcard_sum : ∀ k : ℕ, (∑ X ∈ (clusterNbhd G C i).powersetCard k,
        (((1 - p) / p) ^ #X - 2 * (-1 : ℝ) ^ #X + (p / (1 - p)) ^ #X)) =
      ((#(clusterNbhd G C i)).choose k : ℝ) *
        (((1 - p) / p) ^ k - 2 * (-1 : ℝ) ^ k + (p / (1 - p)) ^ k) := fun k ↦ by
    rw [Finset.sum_congr rfl (fun X hX ↦ by rw [(Finset.mem_powersetCard.mp hX).2]),
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  simp_rw [hcard_sum]
  symm
  refine Finset.sum_subset (fun x hx ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hx).2.trans (min_le_left _ _))))
    (fun k hk hnot ↦ ?_)
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  rw [Finset.mem_Icc, not_and, not_le] at hnot
  by_cases hk0 : k = 0
  · subst hk0; norm_num
  · have hlt : #(clusterNbhd G C i) < k := by
      have hmin := hnot (Nat.pos_of_ne_zero hk0); omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Closed-form binomial sum for `gammaParam G (gcrMeasure C p) β i ^ 2` under `GCR(C, p)`
(`0 < p < 1`). -/
theorem gammaParam_sq_gcrMeasure_eq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (β : ℕ) (i : V) :
    gammaParam G (gcrMeasure C p) β i ^ 2 =
      ∑ x ∈ Finset.Icc 1 (min β #(clusterNbhd G C i)),
        ((#(clusterNbhd G C i)).choose x : ℝ) *
          (((1 - p) / p) ^ x - 2 * (-1 : ℝ) ^ x + (p / (1 - p)) ^ x) := by
  rw [gammaParam_gcrMeasure_eq_clusterGammaParam G C hp0 hp1 β i, clusterGammaParam_sq,
    psiVec_pinv_clusterDesignMatrix_bernoulli_eq G C hp0 hp1 β i]

end QuadraticFormSum

/-! ### Lemma 3: Variance Proxy Bounds Under Bernoulli GCR -/

section GammaBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma gcrGammaTerm_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℕ) :
    0 ≤ ((1 - p) / p) ^ x - 2 * (-1 : ℝ) ^ x + (p / (1 - p)) ^ x := by
  let u : ℝ := ((1 - p) / p) ^ x
  have hu : 0 < u := pow_pos (div_pos (sub_pos.mpr hp1) hp0) x
  have hsq : ((-1 : ℝ) ^ x) ^ 2 = 1 := by rw [← pow_mul, mul_comm x 2, pow_mul]; norm_num
  have hid : ((1 - p) / p) ^ x - 2 * (-1 : ℝ) ^ x + (p / (1 - p)) ^ x =
      u⁻¹ * (u - (-1 : ℝ) ^ x) ^ 2 := by
    rw [show (p / (1 - p)) ^ x = u⁻¹ by dsimp only [u]; rw [← inv_pow, inv_div]]
    have hu_ne : u ≠ 0 := hu.ne'
    calc u - 2 * (-1 : ℝ) ^ x + u⁻¹ = u⁻¹ * (u ^ 2 - 2 * u * (-1 : ℝ) ^ x + 1) := by
          field_simp [hu_ne]
      _ = u⁻¹ * (u ^ 2 - 2 * u * (-1 : ℝ) ^ x + ((-1 : ℝ) ^ x) ^ 2) := by rw [hsq]
      _ = u⁻¹ * (u - (-1 : ℝ) ^ x) ^ 2 := by ring
  rw [hid]; exact mul_nonneg (inv_nonneg.mpr hu.le) (sq_nonneg _)

private lemma sum_Icc_choose_gcrGammaTerm_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {d : ℕ} (hd : 1 ≤ d) :
    (∑ x ∈ Finset.Icc 1 d, (d.choose x : ℝ) *
      (((1 - p) / p) ^ x - 2 * (-1 : ℝ) ^ x + (p / (1 - p)) ^ x)) =
      (1 - p)⁻¹ ^ d + p⁻¹ ^ d := by
  have hrange : (∑ x ∈ Finset.Icc 1 d, (d.choose x : ℝ) *
        (((1 - p) / p) ^ x - 2 * (-1 : ℝ) ^ x + (p / (1 - p)) ^ x)) =
      ∑ x ∈ Finset.range (d + 1), (d.choose x : ℝ) *
        (((1 - p) / p) ^ x - 2 * (-1 : ℝ) ^ x + (p / (1 - p)) ^ x) := by
    refine Finset.sum_subset (fun x hx ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hx).2)) (fun x hx hnot ↦ ?_)
    rw [Finset.mem_range, Nat.lt_succ_iff] at hx
    have hx0 : x = 0 := by rw [Finset.mem_Icc] at hnot; omega
    subst hx0; norm_num
  have hsplit : ∀ x : ℕ, (d.choose x : ℝ) *
        (((1 - p) / p) ^ x - 2 * (-1 : ℝ) ^ x + (p / (1 - p)) ^ x) =
      ((1 - p) / p) ^ x * (1 : ℝ) ^ (d - x) * (d.choose x : ℝ) -
        2 * ((-1 : ℝ) ^ x * (1 : ℝ) ^ (d - x) * (d.choose x : ℝ)) +
        (p / (1 - p)) ^ x * (1 : ℝ) ^ (d - x) * (d.choose x : ℝ) := fun x ↦ by rw [one_pow]; ring
  rw [hrange]; simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← add_pow]
  rw [show (1 - p) / p + 1 = p⁻¹ by field_simp [hp0.ne']; ring, show (-1 : ℝ) + 1 = 0 by ring,
    show p / (1 - p) + 1 = (1 - p)⁻¹ by field_simp [(sub_ne_zero.mpr hp1.ne')]; ring,
    zero_pow (Nat.ne_of_gt hd), mul_zero, sub_zero, add_comm]

private lemma div_pow_add_div_pow_le_inv_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    {x : ℕ} (hx : 1 ≤ x) :
    (p / (1 - p)) ^ x + ((1 - p) / p) ^ x ≤ p⁻¹ ^ x := by
  have h1mp_pos : 0 < 1 - p := by linarith
  have hp_sq_div : p ^ 2 / (1 - p) ≤ p := by rw [div_le_iff₀ h1mp_pos]; nlinarith
  have hmul : ((p / (1 - p)) ^ x + ((1 - p) / p) ^ x) * p ^ x =
      (p ^ 2 / (1 - p)) ^ x + (1 - p) ^ x := by
    rw [add_mul, ← mul_pow, ← mul_pow]; congr 2
    · field_simp [h1mp_pos.ne']
    · field_simp [hp0.ne']
  have hpow1 := pow_le_of_le_one (div_nonneg (sq_nonneg p) h1mp_pos.le)
    (hp_sq_div.trans (by linarith)) (Nat.ne_of_gt hx)
  have hpow2 := pow_le_of_le_one h1mp_pos.le (show 1 - p ≤ 1 by linarith) (Nat.ne_of_gt hx)
  have hle1 : ((p / (1 - p)) ^ x + ((1 - p) / p) ^ x) * p ^ x ≤ p⁻¹ ^ x * p ^ x := by
    rw [hmul, ← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow]; linarith
  exact le_of_mul_le_mul_right hle1 (pow_pos hp0 x)

private lemma sum_Icc_choose_le_pow (d β : ℕ) :
    (∑ x ∈ Finset.Icc 1 β, d.choose x) ≤ d ^ β := by
  by_cases hβ : β = 0
  · subst hβ; simp
  · let fam : Finset (Finset (Fin d)) :=
      ((Finset.univ : Finset (Fin d)).powersetCardLe β).erase ∅
    have hcard : #fam + 1 = 1 + ∑ x ∈ Finset.Icc 1 β, d.choose x := by
      have hrange : Finset.range (β + 1) = insert 0 (Finset.Icc 1 β) := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [Finset.card_erase_add_one (Finset.empty_mem_powersetCardLe β _),
        Finset.card_powersetCardLe, Finset.card_univ, Fintype.card_fin, hrange,
        Finset.sum_insert (by simp), Nat.choose_zero_right]
    let g : (Fin β → Fin d) → Finset (Fin d) := fun f ↦ Finset.univ.image f
    have hsub : fam ⊆ Finset.univ.image g := by
      intro S hS
      rw [Finset.mem_erase, Finset.mem_powersetCardLe] at hS
      obtain ⟨hne, _, hSle⟩ := hS
      obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let f : Fin β → Fin d := fun k ↦ if hk : (k : ℕ) < #S then (e ⟨k, hk⟩).1 else s₀
      refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
      ext s; simp only [g, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, fun hs ↦ ⟨⟨(e.symm ⟨s, hs⟩).1, (e.symm ⟨s, hs⟩).2.trans_le hSle⟩, ?_⟩⟩
      · rintro ⟨k, rfl⟩; dsimp only [f]; split_ifs with hk
        · exact (e ⟨k, hk⟩).2
        · exact hs₀
      · simp [f, (e.symm ⟨s, hs⟩).2]
    have hle : #fam ≤ d ^ β := calc
      #fam ≤ #(Finset.univ.image g) := Finset.card_le_card hsub
      _ ≤ #(Finset.univ : Finset (Fin β → Fin d)) := Finset.card_image_le
      _ = d ^ β := by simp
    omega

private lemma min_gcrBound_mono {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (β : ℕ)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    min (p⁻¹ ^ d₁) ((d₁ : ℝ) ^ β * p⁻¹ ^ β) ≤ min (p⁻¹ ^ d₂) ((d₂ : ℝ) ^ β * p⁻¹ ^ β) :=
  min_le_min (pow_le_pow_right₀ ((one_le_inv₀ hp0).mpr (by linarith)) hd)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg d₁) (Nat.cast_le.mpr hd) β)
      (pow_nonneg (inv_nonneg.mpr hp0.le) β))

/-- Lemma 3 (`lem:gamma_bound`, `eq:gamma_bound_gcr`, `5_variance.tex:79-85`): for
`0 < p ≤ 1 / 2`, `γ_i^2 ≤ 2 min(p^{-|C(N_i)|}, |C(N_i)|^β p^{-β})`. -/
theorem gammaParam_sq_gcrMeasure_le (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (β : ℕ) (i : V) :
    gammaParam G (gcrMeasure C p) β i ^ 2 ≤
      2 * min (p⁻¹ ^ #(clusterNbhd G C i)) ((#(clusterNbhd G C i) : ℝ) ^ β * p⁻¹ ^ β) := by
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp1 (by norm_num)
  rw [gammaParam_sq_gcrMeasure_eq G C hp0 hp_lt_one β i, mul_min_of_nonneg _ _ (by norm_num)]
  set d := #(clusterNbhd G C i)
  refine le_min ?_ ?_
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_right _ _))
        fun x _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (gcrGammaTerm_nonneg hp0 hp_lt_one x)).trans ?_
    by_cases hd0 : d = 0
    · rw [hd0]; simp
    · rw [sum_Icc_choose_gcrGammaTerm_eq hp0 hp_lt_one (Nat.pos_of_ne_zero hd0)]
      have hpow : (1 - p)⁻¹ ^ d ≤ p⁻¹ ^ d :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_anti₀ hp0 (by linarith)) d
      linarith
  · have hinv_ge_two : 2 ≤ p⁻¹ := by rw [le_inv_comm₀ (by norm_num) hp0]; linarith
    have hinv_ge_one : 1 ≤ p⁻¹ := by linarith
    have hterm : ∀ x ∈ Finset.Icc 1 (min β d),
        (d.choose x : ℝ) * (((1 - p) / p) ^ x - 2 * (-1 : ℝ) ^ x + (p / (1 - p)) ^ x) ≤
          (d.choose x : ℝ) * (2 * p⁻¹ ^ β) := fun x hx ↦ by
      rw [Finset.mem_Icc] at hx
      have hx_le_β : x ≤ β := hx.2.trans (min_le_left _ _)
      have hpow_le : p⁻¹ ^ x ≤ p⁻¹ ^ β := pow_le_pow_right₀ hinv_ge_one hx_le_β
      have h2_le : (2 : ℝ) ≤ p⁻¹ ^ β :=
        hinv_ge_two.trans (le_self_pow₀ hinv_ge_one (Nat.ne_of_gt (hx.1.trans hx_le_β)))
      have hpow_ineq := div_pow_add_div_pow_le_inv_pow hp0 hp1 hx.1
      have hneg_le : -2 * (-1 : ℝ) ^ x ≤ 2 := by
        rcases neg_one_pow_eq_or ℝ x with h | h <;> rw [h] <;> norm_num
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hle_sum : (∑ x ∈ Finset.Icc 1 (min β d), (d.choose x : ℝ) *
          (((1 - p) / p) ^ x - 2 * (-1 : ℝ) ^ x + (p / (1 - p)) ^ x)) ≤
        ∑ x ∈ Finset.Icc 1 β, (d.choose x : ℝ) * (2 * p⁻¹ ^ β) :=
      (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun _ _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (by positivity))
    refine hle_sum.trans ?_
    rw [← Finset.sum_mul]
    have hchoose : (∑ x ∈ Finset.Icc 1 β, (d.choose x : ℝ)) ≤ (d : ℝ) ^ β := by
      exact_mod_cast sum_Icc_choose_le_pow d β
    have hrhs := mul_le_mul_of_nonneg_right hchoose (show 0 ≤ 2 * p⁻¹ ^ β by positivity)
    linarith

/-- Monotonicity variant of Lemma 3 (`5_variance.tex:87`): any upper bound
`#(clusterNbhd G C i) ≤ cBound` yields `γ_i^2 ≤ 2 min(p^{-cBound}, cBound^β p^{-β})`. -/
theorem gammaParam_sq_gcrMeasure_le_of_le (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (β : ℕ) {cBound : ℕ} (i : V) (hc : #(clusterNbhd G C i) ≤ cBound) :
    gammaParam G (gcrMeasure C p) β i ^ 2 ≤
      2 * min (p⁻¹ ^ cBound) ((cBound : ℝ) ^ β * p⁻¹ ^ β) :=
  (gammaParam_sq_gcrMeasure_le G C hp0 hp1 β i).trans
    (mul_le_mul_of_nonneg_left (min_gcrBound_mono hp0 hp1 β hc) (by norm_num))

/-- Symmetric `0 < p < 1` form of Lemma 3 replacing `p` with `min p (1 - p)`. -/
theorem gammaParam_sq_gcrMeasure_le_min_prob (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (β : ℕ) (i : V) :
    gammaParam G (gcrMeasure C p) β i ^ 2 ≤
      2 * min ((min p (1 - p))⁻¹ ^ #(clusterNbhd G C i))
        ((#(clusterNbhd G C i) : ℝ) ^ β * (min p (1 - p))⁻¹ ^ β) := by
  by_cases hp : p ≤ 1 / 2
  · rw [min_eq_left (show p ≤ 1 - p by linarith)]
    exact gammaParam_sq_gcrMeasure_le G C hp0 hp β i
  · have hq0 : 0 < 1 - p := sub_pos.mpr hp1
    have hsymm : gammaParam G (gcrMeasure C p) β i ^ 2 =
        gammaParam G (gcrMeasure C (1 - p)) β i ^ 2 := by
      rw [gammaParam_sq_gcrMeasure_eq G C hp0 hp1 β i,
        gammaParam_sq_gcrMeasure_eq G C hq0 (by linarith) β i]
      exact Finset.sum_congr rfl fun x _ ↦ by congr 1; simp only [sub_sub_cancel]; ring
    rw [hsymm, min_eq_right (show 1 - p ≤ p by linarith)]
    exact gammaParam_sq_gcrMeasure_le G C hq0 (by linarith) β i

/-- Errata counterexample for Lemma 3 (`5_variance.tex:81`): without `p ≤ 1 / 2`, the bound fails
at `p = 9 / 10` on `Fin 1`, `G = ⊤`, `C = ⊥`, `β = 1`, where `γ_0^2 = 100 / 9 > 20 / 9`. -/
theorem not_gammaParam_sq_gcrMeasure_le_of_p_gt_half :
    let G : Digraph (Fin 1) := ⊤
    let C : Finpartition (Finset.univ : Finset (Fin 1)) := ⊥
    let p : ℝ := 9 / 10
    gammaParam G (gcrMeasure C p) 1 0 ^ 2 = 100 / 9 ∧
      2 * min (p⁻¹ ^ #(clusterNbhd G C 0)) ((#(clusterNbhd G C 0) : ℝ) ^ 1 * p⁻¹ ^ 1) =
        20 / 9 ∧
      ¬ gammaParam G (gcrMeasure C p) 1 0 ^ 2 ≤
        2 * min (p⁻¹ ^ #(clusterNbhd G C 0)) ((#(clusterNbhd G C 0) : ℝ) ^ 1 * p⁻¹ ^ 1) := by
  intro G C p
  have hin : inNbhd G 0 = {0} := by ext j; fin_cases j; simp [G, mem_inNbhd_iff]
  have hpart0 : C.part 0 = {0} := Finpartition.part_bot (Finset.mem_univ 0)
  have hcard : #(clusterNbhd G C 0) = 1 := by
    simp [clusterNbhd_def, clusterImage_def, hin, hpart0]
  have hval : gammaParam G (gcrMeasure C p) 1 0 ^ 2 = 100 / 9 := by
    rw [gammaParam_sq_gcrMeasure_eq G C (by norm_num) (by norm_num) 1 0, hcard]
    simp [p]; norm_num
  have hrhs : 2 * min (p⁻¹ ^ #(clusterNbhd G C 0))
      ((#(clusterNbhd G C 0) : ℝ) ^ 1 * p⁻¹ ^ 1) = 20 / 9 := by
    rw [hcard]; simp [p]; norm_num
  exact ⟨hval, hrhs, by rw [hval, hrhs]; norm_num⟩

end GammaBounds

/-! ### Corollary 3: GCR Variance Bounds and Directed-Star Counterexample -/

section GCRVariance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- General Bernoulli GCR variance bound (`thm:pi_gcr`, `var_bd_GCR_general`,
`5_variance.tex:94-96`) for `0 < p ≤ 1 / 2`. -/
theorem variance_tteHat_gcrMeasure_le (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {Y : V → (V → Bool) → ℝ} {B p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hNI : HasNeighborhoodInterference G Y) (hB : HasBoundedOutcomes Y B) (β : ℕ) :
    variance (tteHat G Y (gcrMeasure C p) β) (gcrMeasure C p) ≤
      2 * B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
        ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
            (fun q : V × V ↦ ¬ Disjoint (clusterNbhd G C q.1) (clusterNbhd G C q.2)),
          Real.sqrt
            (min (p⁻¹ ^ #(clusterNbhd G C q.1)) ((#(clusterNbhd G C q.1) : ℝ) ^ β * p⁻¹ ^ β) *
             min (p⁻¹ ^ #(clusterNbhd G C q.2))
               ((#(clusterNbhd G C q.2) : ℝ) ^ β * p⁻¹ ^ β)) := by
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp1 (by norm_num)
  have hvar := variance_tteHat_le (μ := gcrMeasure C p) hNI hB β
    (fun i j ↦ ¬ Disjoint (clusterNbhd G C i) (clusterNbhd G C j))
    (fun i j hdisj ↦ (indepFun_nbhdRestrict_gcrMeasure_iff G C hp0 hp_lt_one i j).mpr
      (not_not.mp hdisj))
  let m : V → ℝ := fun k ↦
    min (p⁻¹ ^ #(clusterNbhd G C k)) ((#(clusterNbhd G C k) : ℝ) ^ β * p⁻¹ ^ β)
  have hpair : ∀ q : V × V,
      gammaParam G (gcrMeasure C p) β q.1 * gammaParam G (gcrMeasure C p) β q.2 ≤
        2 * Real.sqrt (m q.1 * m q.2) := fun q ↦ by
    have hprod : gammaParam G (gcrMeasure C p) β q.1 ^ 2 *
          gammaParam G (gcrMeasure C p) β q.2 ^ 2 ≤ 4 * (m q.1 * m q.2) := by
      have hm : 0 ≤ m q.1 := by dsimp only [m]; positivity
      have h := mul_le_mul (gammaParam_sq_gcrMeasure_le G C hp0 hp1 β q.1)
        (gammaParam_sq_gcrMeasure_le G C hp0 hp1 β q.2) (sq_nonneg _) (by positivity)
      linarith
    calc
      gammaParam G (gcrMeasure C p) β q.1 * gammaParam G (gcrMeasure C p) β q.2
          = Real.sqrt (gammaParam G (gcrMeasure C p) β q.1 ^ 2 *
              gammaParam G (gcrMeasure C p) β q.2 ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (gammaParam_nonneg _ _ _ _),
              Real.sqrt_sq (gammaParam_nonneg _ _ _ _)]
      _ ≤ Real.sqrt (4 * (m q.1 * m q.2)) := Real.sqrt_le_sqrt hprod
      _ = 2 * Real.sqrt (m q.1 * m q.2) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hsum : (∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun q : V × V ↦ ¬ Disjoint (clusterNbhd G C q.1) (clusterNbhd G C q.2)),
        gammaParam G (gcrMeasure C p) β q.1 * gammaParam G (gcrMeasure C p) β q.2) ≤
      2 * ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun q : V × V ↦ ¬ Disjoint (clusterNbhd G C q.1) (clusterNbhd G C q.2)),
        Real.sqrt (m q.1 * m q.2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ ↦ hpair q
  calc
    variance (tteHat G Y (gcrMeasure C p) β) (gcrMeasure C p)
        ≤ B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
            (2 * ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
              (fun q : V × V ↦ ¬ Disjoint (clusterNbhd G C q.1) (clusterNbhd G C q.2)),
              Real.sqrt (m q.1 * m q.2)) :=
          hvar.trans (mul_le_mul_of_nonneg_left hsum (div_nonneg (sq_nonneg B) (sq_nonneg _)))
    _ = _ := by ring

/-- Counting bound on pairs of individuals with overlapping cluster neighborhoods in a directed
interference graph `G`: if `#(clusterNbhd G C i) ≤ cBound` for all `i` and `#K ≤ N` for all
`K ∈ C.parts`, then at most `|V| * cBound * N * maxOutDegree G` ordered pairs `(i, j)` have
non-disjoint cluster neighborhoods. -/
theorem card_not_disjoint_clusterNbhd_le (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {cBound N : ℕ}
    (hc : ∀ i, #(clusterNbhd G C i) ≤ cBound) (hN : ∀ K ∈ C.parts, #K ≤ N) :
    #((Finset.univ ×ˢ Finset.univ).filter
      fun q : V × V ↦ ¬ Disjoint (clusterNbhd G C q.1) (clusterNbhd G C q.2)) ≤
      Fintype.card V * cBound * N * maxOutDegree G := by
  have hcard_prod : #((Finset.univ ×ˢ Finset.univ).filter
        fun q : V × V ↦ ¬ Disjoint (clusterNbhd G C q.1) (clusterNbhd G C q.2)) =
      ∑ i : V, #(Finset.univ.filter fun j : V ↦
        ¬ Disjoint (clusterNbhd G C i) (clusterNbhd G C j)) := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm
  rw [hcard_prod]
  have hi_le : ∀ i : V, #(Finset.univ.filter fun j : V ↦
        ¬ Disjoint (clusterNbhd G C i) (clusterNbhd G C j)) ≤
      cBound * N * maxOutDegree G := fun i ↦ by
    have hsub : (Finset.univ.filter fun j : V ↦
          ¬ Disjoint (clusterNbhd G C i) (clusterNbhd G C j)) ⊆
        (clusterNbhd G C i).biUnion fun K ↦ K.biUnion fun u ↦ outNbhd G u := by
      intro j hj
      obtain ⟨K, hKi, hKj⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
      obtain ⟨u, hu, huK⟩ := mem_clusterNbhd_iff.mp hKj
      have hu_mem : u ∈ K := by rw [← huK]; exact C.mem_part (Finset.mem_univ u)
      exact Finset.mem_biUnion.mpr ⟨K, hKi,
        Finset.mem_biUnion.mpr ⟨u, hu_mem, mem_outNbhd_iff.mpr (mem_inNbhd_iff.mp hu)⟩⟩
    calc
      #(Finset.univ.filter fun j : V ↦ ¬ Disjoint (clusterNbhd G C i) (clusterNbhd G C j))
          ≤ #((clusterNbhd G C i).biUnion fun K ↦ K.biUnion fun u ↦ outNbhd G u) :=
            Finset.card_le_card hsub
      _ ≤ ∑ K ∈ clusterNbhd G C i, #(K.biUnion fun u ↦ outNbhd G u) := Finset.card_biUnion_le
      _ ≤ ∑ K ∈ clusterNbhd G C i, ∑ u ∈ K, #(outNbhd G u) :=
          Finset.sum_le_sum fun K _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ K ∈ clusterNbhd G C i, ∑ _u ∈ K, maxOutDegree G :=
          Finset.sum_le_sum fun K _ ↦ Finset.sum_le_sum fun u _ ↦
            card_outNbhd_le_maxOutDegree G u
      _ = ∑ K ∈ clusterNbhd G C i, #K * maxOutDegree G := by
          simp_rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ K ∈ clusterNbhd G C i, N * maxOutDegree G :=
          Finset.sum_le_sum fun K hK ↦
            Nat.mul_le_mul_right _ (hN K (subset_parts_of_mem_clusterNbhd hK))
      _ = #(clusterNbhd G C i) * (N * maxOutDegree G) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ cBound * (N * maxOutDegree G) := Nat.mul_le_mul_right _ (hc i)
      _ = cBound * N * maxOutDegree G := by ring
  calc
    ∑ i : V, #(Finset.univ.filter fun j : V ↦ ¬ Disjoint (clusterNbhd G C i) (clusterNbhd G C j))
        ≤ ∑ _i : V, (cBound * N * maxOutDegree G) := Finset.sum_le_sum fun i _ ↦ hi_le i
    _ = Fintype.card V * cBound * N * maxOutDegree G := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

/-- Simplified Bernoulli GCR variance bound (`thm:pi_gcr`, `var_bd_GCR_simplified`,
`5_variance.tex:98-101`) for general directed interference graphs `G`, using `maxOutDegree G`. -/
theorem variance_tteHat_gcrMeasure_simplified_le_maxOutDegree (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {Y : V → (V → Bool) → ℝ} {B p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (β : ℕ) {cBound N : ℕ}
    (hc : ∀ i, #(clusterNbhd G C i) ≤ cBound) (hN : ∀ K ∈ C.parts, #K ≤ N)
    (hNI : HasNeighborhoodInterference G Y) (hB : HasBoundedOutcomes Y B) :
    variance (tteHat G Y (gcrMeasure C p) β) (gcrMeasure C p) ≤
      2 * B ^ 2 * (cBound : ℝ) * (N : ℝ) * (maxOutDegree G : ℝ) / (Fintype.card V : ℝ) *
        min (p⁻¹ ^ cBound) ((cBound : ℝ) ^ β * p⁻¹ ^ β) := by
  let P : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter
    (fun q : V × V ↦ ¬ Disjoint (clusterNbhd G C q.1) (clusterNbhd G C q.2))
  let M : ℝ := min (p⁻¹ ^ cBound) ((cBound : ℝ) ^ β * p⁻¹ ^ β)
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
  have hterm : ∀ q ∈ P, Real.sqrt
        (min (p⁻¹ ^ #(clusterNbhd G C q.1)) ((#(clusterNbhd G C q.1) : ℝ) ^ β * p⁻¹ ^ β) *
         min (p⁻¹ ^ #(clusterNbhd G C q.2)) ((#(clusterNbhd G C q.2) : ℝ) ^ β * p⁻¹ ^ β)) ≤ M :=
    fun q _ ↦ by
      have hprod : min (p⁻¹ ^ #(clusterNbhd G C q.1))
            ((#(clusterNbhd G C q.1) : ℝ) ^ β * p⁻¹ ^ β) *
          min (p⁻¹ ^ #(clusterNbhd G C q.2))
            ((#(clusterNbhd G C q.2) : ℝ) ^ β * p⁻¹ ^ β) ≤ M * M :=
        mul_le_mul (min_gcrBound_mono hp0 hp1 β (hc q.1))
          (min_gcrBound_mono hp0 hp1 β (hc q.2)) (by positivity) hM_nonneg
      exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_mul_self hM_nonneg)
  have hsum : (∑ q ∈ P, Real.sqrt
        (min (p⁻¹ ^ #(clusterNbhd G C q.1)) ((#(clusterNbhd G C q.1) : ℝ) ^ β * p⁻¹ ^ β) *
         min (p⁻¹ ^ #(clusterNbhd G C q.2)) ((#(clusterNbhd G C q.2) : ℝ) ^ β * p⁻¹ ^ β))) ≤
      (Fintype.card V : ℝ) * (cBound : ℝ) * (N : ℝ) * (maxOutDegree G : ℝ) * M := by
    have hcard : (#P : ℝ) ≤
        (Fintype.card V : ℝ) * (cBound : ℝ) * (N : ℝ) * (maxOutDegree G : ℝ) := by
      exact_mod_cast card_not_disjoint_clusterNbhd_le G C hc hN
    calc _ ≤ ∑ _q ∈ P, M := Finset.sum_le_sum hterm
      _ = (#P : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hM_nonneg
  have hvar := (variance_tteHat_gcrMeasure_le G C hp0 hp1 hNI hB β).trans
    (mul_le_mul_of_nonneg_left hsum (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg B))
      (sq_nonneg _)))
  refine hvar.trans_eq ?_
  dsimp only [M]
  by_cases hV : (Fintype.card V : ℝ) = 0
  · simp [hV]
  · field_simp [hV]

/-- Symmetric-graph Corollary 3 (`thm:pi_gcr`, `var_bd_GCR_simplified`, `5_variance.tex:98-101`):
when `G.IsSymmetric`, `maxOutDegree G = maxInDegree G` recovers the `d_max = maxInDegree G` bound.
-/
theorem variance_tteHat_gcrMeasure_simplified_le_of_isSymmetric (G : Digraph V)
    [DecidableRel G.Adj] (hG : G.IsSymmetric)
    (C : Finpartition (Finset.univ : Finset V)) {Y : V → (V → Bool) → ℝ} {B p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (β : ℕ) {cBound N : ℕ}
    (hc : ∀ i, #(clusterNbhd G C i) ≤ cBound) (hN : ∀ K ∈ C.parts, #K ≤ N)
    (hNI : HasNeighborhoodInterference G Y) (hB : HasBoundedOutcomes Y B) :
    variance (tteHat G Y (gcrMeasure C p) β) (gcrMeasure C p) ≤
      2 * B ^ 2 * (cBound : ℝ) * (N : ℝ) * (maxInDegree G : ℝ) / (Fintype.card V : ℝ) *
        min (p⁻¹ ^ cBound) ((cBound : ℝ) ^ β * p⁻¹ ^ β) := by
  rw [← maxOutDegree_eq_maxInDegree_of_isSymmetric hG]
  exact variance_tteHat_gcrMeasure_simplified_le_maxOutDegree G C hp0 hp1 β hc hN hNI hB

/-- Errata counterexample for Corollary 3 (`5_variance.tex:98-101, 106`): on the reflexive
directed star `Adj u v ↔ u = 0 ∨ u = v` on `Fin 65` with singleton clusters `C = ⊥`, `p = 1 / 2`,
`β = 1`, and `Y i z = treatInd (z 0)`, all standing hypotheses hold with `maxInDegree G = 2`,
`#(clusterNbhd G C i) ≤ 2`, and `#K ≤ 1`, yet `Var(tteHat) ≥ 1 / 2 > 32 / 65`. -/
theorem not_variance_tteHat_gcrMeasure_le_maxInDegree_directed_star :
    let G : Digraph (Fin 65) := { Adj := fun u v ↦ u = 0 ∨ u = v }
    let C : Finpartition (Finset.univ : Finset (Fin 65)) := ⊥
    let Y : Fin 65 → (Fin 65 → Bool) → ℝ := fun _ z ↦ treatInd (z 0)
    (∀ i, G.Adj i i) ∧
      HasNeighborhoodInterference G Y ∧
      HasLowOrderInteractions G Y 1 ∧
      HasBoundedOutcomes Y 1 ∧
      maxInDegree G = 2 ∧
      (∀ i, #(clusterNbhd G C i) ≤ 2) ∧
      (∀ K ∈ C.parts, #K ≤ 1) ∧
      2 * (1 : ℝ) ^ 2 * 2 * 1 * (maxInDegree G : ℝ) / (Fintype.card (Fin 65) : ℝ) *
          min ((1 / 2 : ℝ)⁻¹ ^ 2) ((2 : ℝ) ^ 1 * (1 / 2 : ℝ)⁻¹ ^ 1) <
        variance (tteHat G Y (gcrMeasure C (1 / 2)) 1) (gcrMeasure C (1 / 2)) := by
  intro G C Y
  have hin_eq : ∀ i : Fin 65, inNbhd G i = {0, i} := fun i ↦ by ext j; simp [G, mem_inNbhd_iff]
  have hNI : HasNeighborhoodInterference G Y :=
    hasNeighborhoodInterference_iff.mpr fun i z z' hz ↦ by
      simp only [Y, hz 0 (mem_inNbhd_iff.mpr (Or.inl rfl))]
  have hLow : HasLowOrderInteractions G Y 1 := hasLowOrderInteractions_iff.mpr fun i S hS hlt ↦ by
    have hY_sum : ∀ z : Fin 65 → Bool, Y i z = ∑ T ∈ (inNbhd G i).powerset,
        (if T = ({0} : Finset (Fin 65)) then (1 : ℝ) else 0) *
          ∏ j ∈ T, treatInd (z j) := fun z ↦ by
      have hmem0 : ({0} : Finset (Fin 65)) ∈ (inNbhd G i).powerset := Finset.mem_powerset.mpr
        (Finset.singleton_subset_iff.mpr (mem_inNbhd_iff.mpr (Or.inl rfl)))
      rw [Finset.sum_eq_single {0} (fun T _ hne ↦ by simp [hne]) (fun h ↦ absurd hmem0 h)]
      simp [Y]
    rw [monomialCoeff_eq_of_outcome_eq_sum hY_sum hS]
    simp [show S ≠ {0} from fun h ↦ by rw [h, Finset.card_singleton] at hlt; omega]
  have hdeg_le : ∀ i : Fin 65, G.inDegree i ≤ 2 := fun i ↦ by
    rw [← card_inNbhd G i, hin_eq i]; exact Finset.card_le_two
  have hdeg_one : G.inDegree 1 = 2 := by
    rw [← card_inNbhd G 1, hin_eq 1]; exact Finset.card_pair (by decide)
  have hmaxIn : maxInDegree G = 2 := by
    refine le_antisymm ?_ (hdeg_one ▸ inDegree_le_maxInDegree G 1)
    rw [maxInDegree_def]; exact Finset.sup_le fun i _ ↦ hdeg_le i
  let μ := gcrMeasure C (1 / 2)
  have hpart : ∀ j : Fin 65, C.part j = {j} := fun j ↦ Finpartition.part_bot (Finset.mem_univ j)
  have hSupp : ∀ i (S : Finset (Fin 65)), S ⊆ inNbhd G i →
      μ {z | ∀ j ∈ inNbhd G i, (z j = true ↔ j ∈ S)} ≠ 0 := fun i S _ ↦ by
    let wS : C.parts → Bool := fun K ↦ decide (∃ j ∈ K.1, j ∈ S)
    have hmem : clusterToUnit C wS ∈ {z | ∀ j ∈ inNbhd G i, (z j = true ↔ j ∈ S)} := by
      have hctu : clusterToUnit C wS = subsetTreat S := by
        ext j; simp [clusterToUnit_apply, wS, hpart j]
      rw [hctu]; intro j _; simp
    have hpi_ne : bernoulliClusterMeasure C (1 / 2) {wS} ≠ 0 := by
      rw [bernoulliClusterMeasure_def, Measure.pi_singleton]
      refine Finset.prod_ne_zero_iff.mpr fun K _ ↦ ?_
      have hr := bernoulliBoolMeasure_singleton_real (p := 1 / 2) (by norm_num) (by norm_num)
        (wS K)
      have hne : (bernoulliBoolMeasure (1 / 2)).real {wS K} ≠ 0 := by
        rw [hr]; cases wS K <;> norm_num
      exact (ENNReal.toReal_ne_zero.mp hne).1
    intro h0; apply hpi_ne; dsimp only [μ] at h0
    rw [gcrMeasure_def, Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
      at h0
    exact le_antisymm (h0 ▸ measure_mono (Set.singleton_subset_iff.mpr hmem)) bot_le
  have hCol : ∀ i : Fin 65, ∃ v, designMatrix G μ 1 i *ᵥ v = thetaVec G 1 i := fun i ↦ by
    have hInv := isUnit_designMatrix_of_nbhd_support (G := G) (μ := μ) 1 (hSupp i)
    refine ⟨(designMatrix G μ 1 i)⁻¹ *ᵥ thetaVec G 1 i, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv),
      Matrix.one_mulVec]
  have hmean : ∫ z, tteHat G Y μ 1 z ∂μ = 1 := by
    rw [unbiased_tteHat_of_thetaVec_mem_col hNI hLow hCol, totalTreatmentEffect_def,
      show (∑ _i : Fin 65, (Y _i allTreat - Y _i allControl)) = (65 : ℝ) by simp [Y]]
    norm_num
  have hzero_on : ∀ z : Fin 65 → Bool, z 0 = false → tteHat G Y μ 1 z = 0 := fun z hz0 ↦ by
    rw [tteHat_eq_sum_outcome_mul, mul_eq_zero]
    right; exact Finset.sum_eq_zero fun i _ ↦ by simp [Y, hz0]
  let E : Set (Fin 65 → Bool) := {z | z 0 = false}
  have hvar_ge : μ.real E ≤ variance (tteHat G Y μ 1) μ := by
    rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hmean,
      show μ.real E = ∫ z, E.indicator (fun _ ↦ (1 : ℝ)) z ∂μ by
        rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ ?_
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz, hzero_on z hz]; norm_num
    · rw [Set.indicator_of_notMem hz]; exact sq_nonneg _
  have hE_real : μ.real E = 1 / 2 := by
    have hE_eq : E = {z | ∀ j ∈ inNbhd G 0, z j = false} := by ext z; simp [E, hin_eq 0]
    have hin0 : inNbhd G 0 = {0} := by rw [hin_eq 0]; ext j; simp
    have hc0 : #(clusterNbhd G C 0) = 1 := by
      simp [clusterNbhd_def, clusterImage_def, hin0, hpart 0]
    rw [hE_eq, gcrMeasure_real_nbhd_const G C (by norm_num) (by norm_num) 0 false, hc0]; norm_num
  have hlt : 2 * (1 : ℝ) ^ 2 * 2 * 1 * (maxInDegree G : ℝ) / (Fintype.card (Fin 65) : ℝ) *
      min ((1 / 2 : ℝ)⁻¹ ^ 2) ((2 : ℝ) ^ 1 * (1 / 2 : ℝ)⁻¹ ^ 1) <
      variance (tteHat G Y μ 1) μ := by
    rw [show 2 * (1 : ℝ) ^ 2 * 2 * 1 * (maxInDegree G : ℝ) / (Fintype.card (Fin 65) : ℝ) *
        min ((1 / 2 : ℝ)⁻¹ ^ 2) ((2 : ℝ) ^ 1 * (1 / 2 : ℝ)⁻¹ ^ 1) = 32 / 65 by
      rw [hmaxIn]; norm_num]
    linarith [hvar_ge, hE_real]
  exact ⟨fun _ ↦ Or.inr rfl, hNI, hLow,
    hasBoundedOutcomes_iff.mpr fun _ z ↦ abs_treatInd_le_one (z 0),
    hmaxIn, fun i ↦ (card_clusterNbhd_le_inDegree G C i).trans (hdeg_le i),
    fun K hK ↦ by obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.mp hK; simp, hlt⟩

end GCRVariance

end Papers.arxiv_2405_07979
