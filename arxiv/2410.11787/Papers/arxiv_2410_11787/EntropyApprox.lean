module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import TauCeti.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Partition Approximation Criterion for Zero Kolmogorov–Sinai Entropy

Provides partition refinement helpers and the symmetric-difference approximation criterion
`kolmogorovSinaiEntropy_eq_zero_of_approx` showing that a probability-preserving transformation
has zero Kolmogorov–Sinai entropy whenever every finite measurable partition can be approximated
in symmetric-difference measure by finite measurable partitions of arbitrarily small dynamical
entropy.

## Main declarations

- `Papers.«arxiv-2410.11787».kolmogorovSinaiEntropy_eq_zero_of_approx`: approximation criterion
  for zero Kolmogorov–Sinai entropy.

## Source correspondence

Supporting entropy-approximation infrastructure for Section 4 of `arXiv:2410.11787`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal symmDiff Topology

namespace Papers.arxiv_2410_11787

/-- On a probability space, `Set.univ` is not `⊥`. -/
lemma univ_ne_bot_prob {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (Set.univ : Set X) ≠ ⊥ := by
  intro h
  have h1 : μ Set.univ = 0 := by rw [h, Set.bot_eq_empty, measure_empty]
  exact one_ne_zero ((measure_univ (μ := μ)).symm.trans h1)

/-- Parts of `P ⊓ Q` are measurable when the parts of `P` and `Q` are measurable. -/
lemma measurableSet_of_mem_inf {X : Type*} [MeasurableSpace X]
    {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    (C : Set X) (hC : C ∈ (P ⊓ Q).parts) : MeasurableSet C := by
  rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hC
  rcases hC with ⟨_, ⟨A, B⟩, hAB, rfl⟩
  rw [Finset.mem_product] at hAB
  exact (hP A hAB.1).inter (hQ B hAB.2)

private lemma measurableSet_of_mem_of_le {X : Type*} [MeasurableSpace X]
    {P Q : Finpartition (Set.univ : Set X)}
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) (hQP : Q ≤ P)
    {A : Set X} (hA : A ∈ P.parts) : MeasurableSet A := by
  classical
  have hunion : (⋃ B ∈ Q.parts.filter (· ⊆ A), B) = A := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨B, ⟨_, hBA⟩, hxB⟩
      exact hBA hxB
    · intro hxA
      have hsup : (⋃ B ∈ Q.parts, B) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
      obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      obtain ⟨A', hA', hBA'⟩ := hQP hB
      have hAA' : A = A' := by
        by_contra hne
        exact (P.disjoint hA hA' hne).le_bot ⟨hxA, hBA' hxB⟩
      exact ⟨B, ⟨hB, hAA' ▸ hBA'⟩, hxB⟩
  rw [← hunion]
  exact Finset.measurableSet_biUnion _ fun B hB ↦ hQ B (Finset.mem_filter.mp hB).1

/-- Monotonicity of generated σ-algebras under partition refinement. -/
lemma generateFrom_parts_mono {X : Type*} {P Q : Finpartition (Set.univ : Set X)}
    (hQP : Q ≤ P) :
    MeasurableSpace.generateFrom (P.parts : Set (Set X)) ≤
      MeasurableSpace.generateFrom (Q.parts : Set (Set X)) := by
  refine MeasurableSpace.generateFrom_le fun A hA ↦ ?_
  exact @measurableSet_of_mem_of_le X
    (MeasurableSpace.generateFrom (Q.parts : Set (Set X)))
    P Q (fun _ hB ↦ MeasurableSpace.measurableSet_generateFrom hB) hQP A hA

/-- For `j < n`, the `n`-step dynamical refinement refines `(T^[j])⁻¹ P`. -/
lemma dynamicalRefinement_le_preimage_iterate {X : Type*}
    (P : Finpartition (Set.univ : Set X)) (T : X → X) {j n : ℕ} (hjn : j < n) :
    P.dynamicalRefinement T n ≤ P.preimage (T^[j]) := by
  have hanti : Antitone (P.dynamicalRefinement T) :=
    antitone_nat_of_succ_le fun m ↦ by
      rw [P.dynamicalRefinement_add T m 1, P.dynamicalRefinement_one T]
      exact inf_le_left
  refine (hanti (Nat.succ_le_of_lt hjn)).trans ?_
  rw [P.dynamicalRefinement_add T j 1, P.dynamicalRefinement_one T]
  exact inf_le_right

private lemma le_bipartition_of_measurableSet_generateFrom {X : Type*}
    {P : Finpartition (Set.univ : Set X)}
    {A : Set X} (hA : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set X))] A) :
    P ≤ Finpartition.bipartition A := by
  classical
  intro C hC
  have hsplit : C ⊆ A ∨ C ⊆ Aᶜ := by
    induction A, hA using MeasurableSpace.generateFrom_induction with
    | hC B hB =>
      by_cases hCB : C = B
      · exact Or.inl (hCB ▸ subset_rfl)
      · exact Or.inr (P.disjoint hC hB hCB).subset_compl_right
    | empty =>
      exact Or.inr (by simp)
    | compl B _ ih =>
      rcases ih with h1 | h2
      · exact Or.inr (by simpa using h1)
      · exact Or.inl h2
    | iUnion f _ ih =>
      by_cases hex : ∃ n, C ⊆ f n
      · obtain ⟨n, hn⟩ := hex
        exact Or.inl (hn.trans (Set.subset_iUnion f n))
      · refine Or.inr ?_
        rw [Set.compl_iUnion, Set.subset_iInter_iff]
        intro n
        exact (ih n).resolve_left (fun h ↦ hex ⟨n, h⟩)
  rcases hsplit with hCA | hCAc
  · exact ⟨A, Finpartition.mem_bipartition_of_ne_bot (ne_bot_of_le_ne_bot (P.ne_bot hC) hCA), hCA⟩
  · exact ⟨Aᶜ, Finpartition.parts_bipartition A ▸ Finset.mem_erase.mpr
      ⟨ne_bot_of_le_ne_bot (P.ne_bot hC) hCAc,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hCAc⟩

private lemma sum_parts_inf {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  classical
  let F := (P.parts ×ˢ Q.parts).filter (fun bc ↦ bc.1 ∩ bc.2 ≠ ∅)
  have hparts : (P ⊓ Q).parts = F.image (fun bc ↦ bc.1 ∩ bc.2) := by
    ext C
    simp only [Finpartition.parts_inf, Set.bot_eq_empty, Finset.mem_erase, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, F]
    constructor
    · rintro ⟨hCne, bc, hbc, rfl⟩
      exact ⟨bc, ⟨hbc, hCne⟩, rfl⟩
    · rintro ⟨bc, ⟨hbc, hne⟩, rfl⟩
      exact ⟨hne, bc, hbc, rfl⟩
  have hinj : Set.InjOn (fun bc : Set X × Set X ↦ bc.1 ∩ bc.2) (F : Set (Set X × Set X)) := by
    intro bc₁ h₁ bc₂ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, F] at h₁ h₂
    dsimp only at heq
    have hne : (bc₁.1 ∩ bc₁.2).Nonempty := Set.nonempty_iff_ne_empty.mpr h₁.2
    have h1 : bc₁.1 = bc₂.1 := by
      by_contra hne1
      have hsub1 : bc₁.1 ∩ bc₁.2 ⊆ bc₁.1 := Set.inter_subset_left
      have hsub2 : bc₁.1 ∩ bc₁.2 ⊆ bc₂.1 := by
        rw [heq]
        exact Set.inter_subset_left
      exact Set.not_disjoint_iff_nonempty_inter.mpr (by simpa using hne)
        ((P.disjoint h₁.1.1 h₂.1.1 hne1).mono hsub1 hsub2)
    have h2 : bc₁.2 = bc₂.2 := by
      by_contra hne2
      have hsub1 : bc₁.1 ∩ bc₁.2 ⊆ bc₁.2 := Set.inter_subset_right
      have hsub2 : bc₁.1 ∩ bc₁.2 ⊆ bc₂.2 := by
        rw [heq]
        exact Set.inter_subset_right
      exact Set.not_disjoint_iff_nonempty_inter.mpr (by simpa using hne)
        ((Q.disjoint h₁.1.2 h₂.1.2 hne2).mono hsub1 hsub2)
    exact Prod.ext h1 h2
  rw [hparts, Finset.sum_image hinj]
  have hsum_filter : ∑ bc ∈ F, g (bc.1 ∩ bc.2) = ∑ bc ∈ P.parts ×ˢ Q.parts, g (bc.1 ∩ bc.2) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun bc hbc hnot ↦ ?_
    simp only [Finset.mem_filter, hbc, true_and, not_not, F] at hnot
    rw [hnot, hg]
  rw [hsum_filter, ← Finset.sum_product']

/-- Shannon entropy of a bipartition `{E, Eᶜ}` is bounded by the sum of `negMulLog` of the two
part measures. -/
lemma partitionEntropy_bipartition_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (E : Set X) :
    partitionEntropy μ (Finpartition.bipartition E) ≤
      Real.negMulLog (μ.real E) + Real.negMulLog (μ.real Eᶜ) := by
  classical
  have hnn : ∀ A : Set X, 0 ≤ Real.negMulLog (μ.real A) := fun A ↦
    Real.negMulLog_nonneg measureReal_nonneg
      ((measureReal_mono (Set.subset_univ A)).trans_eq (by simp [Measure.real]))
  rw [partitionEntropy_def]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finpartition.parts_bipartition E ▸ Finset.erase_subset _ _)
    fun A _ _ ↦ hnn A).trans ?_
  by_cases hEE : E = Eᶜ
  · simp [← hEE, hnn E]
  · rw [Finset.sum_pair hEE]

lemma condPartitionEntropy_le_of_approx {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {R Q : Finpartition (Set.univ : Set X)}
    (hR : ∀ B ∈ R.parts, MeasurableSet B) (hQ : ∀ C ∈ Q.parts, MeasurableSet C)
    (A : R.parts → Set X) (hA_meas : ∀ B : R.parts, MeasurableSet (A B))
    (hQ_le : ∀ B : R.parts, Q ≤ Finpartition.bipartition (A B)) :
    let E := ⋃ B : R.parts, B.1 ∆ A B
    condPartitionEntropy μ R Q ≤
      μ.real E * Real.log R.parts.card +
        (Real.negMulLog (μ.real E) + Real.negMulLog (μ.real Eᶜ)) := by
  classical
  intro E
  have huniv_ne := univ_ne_bot_prob μ
  have hRne : R.parts.Nonempty := R.parts_nonempty huniv_ne
  let Papprox : Finpartition (Set.univ : Set X) :=
    Finset.univ.inf fun B : R.parts ↦ Finpartition.bipartition (A B)
  have hQ_Papprox : Q ≤ Papprox := Finset.le_inf fun B _ ↦ hQ_le B
  have hPapprox_meas : ∀ C ∈ Papprox.parts, MeasurableSet C := by
    intro C hC
    have hmem : ∀ B : R.parts, ∀ D ∈ (Finpartition.bipartition (A B)).parts, MeasurableSet D := by
      intro B D hD
      rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton] at hD
      rcases hD.2 with rfl | rfl
      · exact hA_meas B
      · exact (hA_meas B).compl
    have hind : ∀ (s : Finset R.parts) (C : Set X),
        C ∈ (s.inf fun B : R.parts ↦ Finpartition.bipartition (A B)).parts → MeasurableSet C := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro C hC
        rw [Finset.inf_empty, Finpartition.parts_top huniv_ne, Finset.mem_singleton] at hC
        exact hC ▸ MeasurableSet.univ
      | @insert B s _ ih =>
        intro C hC
        rw [Finset.inf_insert] at hC
        exact measurableSet_of_mem_inf (hmem B) ih C hC
    exact hind Finset.univ C hC
  have hcond1 : condPartitionEntropy μ R Q ≤ condPartitionEntropy μ R Papprox :=
    condPartitionEntropy_mono_right hR hQ hQ_Papprox
  have hEm : MeasurableSet E :=
    MeasurableSet.iUnion fun B ↦ (hR B.1 B.2).symmDiff (hA_meas B)
  let BE := Finpartition.bipartition E
  have hBE_meas : ∀ C ∈ BE.parts, MeasurableSet C := by
    intro C hC
    rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hC
    rcases hC.2 with rfl | rfl
    · exact hEm
    · exact hEm.compl
  let M := Papprox ⊓ BE
  have hM_meas : ∀ D ∈ M.parts, MeasurableSet D :=
    measurableSet_of_mem_inf hPapprox_meas hBE_meas
  have hR_M_meas : ∀ C ∈ (R ⊓ M).parts, MeasurableSet C :=
    measurableSet_of_mem_inf hR hM_meas
  have hanti1 : partitionEntropy μ (R ⊓ Papprox) ≤ partitionEntropy μ (R ⊓ M) := by
    refine partitionEntropy_anti hR_M_meas ?_
    rw [← inf_assoc]
    exact inf_le_left
  have hchain : partitionEntropy μ M ≤ partitionEntropy μ Papprox + partitionEntropy μ BE := by
    dsimp only [M]
    rw [inf_comm Papprox BE, partitionEntropy_inf_eq_add_condPartitionEntropy μ BE Papprox]
    exact add_le_add_right (condPartitionEntropy_le_partitionEntropy hBE_meas hPapprox_meas) _
  have hpart_RM : partitionEntropy μ (R ⊓ M) ≤
      partitionEntropy μ M + μ.real E * Real.log R.parts.card := by
    rw [partitionEntropy_def, partitionEntropy_def,
      sum_parts_inf R M (fun C ↦ Real.negMulLog (μ.real C)) (by simp), Finset.sum_comm]
    have hD_le : ∀ D ∈ M.parts,
        (∑ B ∈ R.parts, Real.negMulLog (μ.real (B ∩ D))) ≤
          Real.negMulLog (μ.real D) +
            (if D ⊆ E then μ.real D * Real.log R.parts.card else 0) := by
      intro D hD
      have hM_BE : M ≤ BE := inf_le_right
      obtain ⟨C, hC, hDC⟩ := hM_BE hD
      rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton] at hC
      rcases hC.2 with rfl | rfl
      · simp only [hDC, ↓reduceIte]
        by_cases hD0 : μ.real D = 0
        · have hBD0 : ∀ B ∈ R.parts, μ.real (B ∩ D) = 0 := fun B _ ↦
            le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hD0) measureReal_nonneg
          rw [Finset.sum_congr rfl fun B hB ↦ by rw [hBD0 B hB]]
          simp [hD0]
        · have hDpos : 0 < μ.real D := lt_of_le_of_ne measureReal_nonneg (Ne.symm hD0)
          have hcard_pos : 0 < (R.parts.card : ℝ) := Nat.cast_pos.mpr hRne.card_pos
          have hsum_p : ∑ B ∈ R.parts, μ.real (B ∩ D) / μ.real D = 1 := by
            rw [← Finset.sum_div]
            have hsupR : (⋃ B ∈ R.parts, B) = Set.univ := by
              simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
            have hunion : (⋃ B ∈ R.parts, B ∩ D) = D :=
              Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
                fun x hxD ↦ let ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp (hsupR.symm ▸ Set.mem_univ x)
                  Set.mem_iUnion₂.mpr ⟨B, hB, hxB, hxD⟩
            have hbi := (measureReal_biUnion_finset (μ := μ) (f := fun B ↦ B ∩ D)
              (fun _ h₁ _ h₂ hne ↦ (R.disjoint h₁ h₂ hne).mono
                Set.inter_subset_left Set.inter_subset_left)
              (fun B hB ↦ (hR B hB).inter (hM_meas D hD))).symm
            rw [hbi, hunion, div_self hD0]
          have hj := Real.concaveOn_negMulLog.le_map_sum
            (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
            (fun B _ ↦ (div_nonneg measureReal_nonneg measureReal_nonneg :
              μ.real (B ∩ D) / μ.real D ∈ Set.Ici (0 : ℝ)))
          simp only [smul_eq_mul, ← Finset.mul_sum, hsum_p, mul_one] at hj
          have hlog : ∑ B ∈ R.parts, Real.negMulLog (μ.real (B ∩ D) / μ.real D) ≤
              Real.log R.parts.card := by
            rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg] at hj
            exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hcard_pos)).mp hj
          have hexp : ∀ B ∈ R.parts, Real.negMulLog (μ.real (B ∩ D)) =
              (μ.real (B ∩ D) / μ.real D) * Real.negMulLog (μ.real D) +
                μ.real D * Real.negMulLog (μ.real (B ∩ D) / μ.real D) := by
            intro B _
            conv_lhs => rw [show μ.real (B ∩ D) = μ.real D * (μ.real (B ∩ D) / μ.real D) from
              (mul_div_cancel₀ _ hD0).symm]
            exact Real.negMulLog_mul _ _
          rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_p,
            one_mul, ← Finset.mul_sum]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hlog hDpos.le) _
      · have hDne : D.Nonempty := Set.nonempty_iff_ne_empty.mpr (M.ne_bot hD)
        obtain ⟨x₀, hx₀D⟩ := hDne
        have hsupR : (⋃ B ∈ R.parts, B) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
        obtain ⟨B₀, hB₀, hx₀B₀⟩ := Set.mem_iUnion₂.mp (hsupR.symm ▸ Set.mem_univ x₀)
        have hx₀Ec : x₀ ∈ Eᶜ := hDC hx₀D
        have hx₀not : x₀ ∉ B₀ ∆ A ⟨B₀, hB₀⟩ := fun hmem ↦
          hx₀Ec (Set.mem_iUnion.mpr ⟨⟨B₀, hB₀⟩, hmem⟩)
        have hx₀A : x₀ ∈ A ⟨B₀, hB₀⟩ := by
          by_contra hx₀nA
          exact hx₀not (Or.inl ⟨hx₀B₀, hx₀nA⟩)
        have hM_A : M ≤ Finpartition.bipartition (A ⟨B₀, hB₀⟩) :=
          inf_le_left.trans (Finset.inf_le (Finset.mem_univ (⟨B₀, hB₀⟩ : R.parts)))
        obtain ⟨CA, hCA, hDCA⟩ := hM_A hD
        rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton] at hCA
        have hDA : D ⊆ A ⟨B₀, hB₀⟩ := by
          rcases hCA.2 with rfl | rfl
          · exact hDCA
          · exact absurd (hDCA hx₀D) (not_not.mpr hx₀A)
        have hDB₀ : D ⊆ B₀ := by
          intro y hyD
          have hyEc : y ∈ Eᶜ := hDC hyD
          have hynot : y ∉ B₀ ∆ A ⟨B₀, hB₀⟩ := fun hmem ↦
            hyEc (Set.mem_iUnion.mpr ⟨⟨B₀, hB₀⟩, hmem⟩)
          by_contra hynB₀
          exact hynot (Or.inr ⟨hDA hyD, hynB₀⟩)
        have hsum_eq : ∑ B ∈ R.parts, Real.negMulLog (μ.real (B ∩ D)) =
            Real.negMulLog (μ.real D) := by
          rw [← Finset.add_sum_erase R.parts (fun B ↦ Real.negMulLog (μ.real (B ∩ D))) hB₀]
          have hrest : ∑ B ∈ R.parts.erase B₀, Real.negMulLog (μ.real (B ∩ D)) = 0 := by
            refine Finset.sum_eq_zero fun B hB ↦ ?_
            obtain ⟨hne, hBR⟩ := Finset.mem_erase.mp hB
            have hdisj : Disjoint B D := (R.disjoint hBR hB₀ hne).mono_right hDB₀
            rw [hdisj.inter_eq, measureReal_empty, Real.negMulLog_zero]
          rw [hrest, add_zero, Set.inter_eq_right.mpr hDB₀]
        rw [hsum_eq]
        split_ifs with hDE
        · exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg
            (Real.log_nonneg (by exact_mod_cast hRne.card_pos)))
        · rw [add_zero]
    refine (Finset.sum_le_sum hD_le).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add_right ?_ _
    let ME := M.parts.filter (· ⊆ E)
    have hsum_if : (∑ D ∈ M.parts, if D ⊆ E then μ.real D * Real.log R.parts.card else 0) =
        (∑ D ∈ ME, μ.real D) * Real.log R.parts.card := by
      rw [← Finset.sum_filter (p := fun D : Set X ↦ D ⊆ E), ← Finset.sum_mul]
    rw [hsum_if]
    have hME_sub : (⋃ D ∈ ME, D) ⊆ E :=
      Set.iUnion₂_subset fun D hD ↦ (Finset.mem_filter.mp hD).2
    have hME_le : ∑ D ∈ ME, μ.real D ≤ μ.real E := by
      have hbi := (measureReal_biUnion_finset (μ := μ) (s := ME) (f := id)
        (fun D₁ h₁ D₂ h₂ hne ↦ M.disjoint (Finset.mem_filter.mp h₁).1
          (Finset.mem_filter.mp h₂).1 hne)
        (fun D hD ↦ hM_meas D (Finset.mem_filter.mp hD).1)).symm
      simpa using hbi ▸ measureReal_mono (μ := μ) hME_sub
    exact mul_le_mul_of_nonneg_right hME_le
      (Real.log_nonneg (by exact_mod_cast hRne.card_pos))
  have hBE_le : partitionEntropy μ BE ≤ Real.negMulLog (μ.real E) + Real.negMulLog (μ.real Eᶜ) :=
    partitionEntropy_bipartition_le E
  simp only [condPartitionEntropy_def] at hcond1 ⊢
  linarith

/-- Symmetric-difference partition approximation criterion for zero Kolmogorov–Sinai entropy. -/
theorem kolmogorovSinaiEntropy_eq_zero_of_approx {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (happrox : ∀ (R : Finpartition (Set.univ : Set Ω)), (∀ B ∈ R.parts, MeasurableSet B) →
      ∀ (ε : ℝ) (δ : ℝ≥0∞), 0 < ε → 0 < δ →
        ∃ Q : Finpartition (Set.univ : Set Ω),
          (∀ C ∈ Q.parts, MeasurableSet C) ∧
          dynamicalPartitionEntropy T μ Q < ε ∧
          ∀ B ∈ R.parts, ∃ A : Set Ω,
            MeasurableSet[MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))] A ∧
            μ (B ∆ A) < δ) :
    kolmogorovSinaiEntropy T μ = 0 := by
  rw [kolmogorovSinaiEntropy_def]
  refine le_antisymm (iSup₂_le fun R hR ↦ ?_) bot_le
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  rw [zero_add]
  have huniv_ne := univ_ne_bot_prob μ
  have hcard_pos : 0 < (R.parts.card : ℝ) := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  let η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂, hcont1⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 1)) (η / 2) (half_pos hη)
  let δreal : ℝ := min (min δ₁ δ₂) (η / (Real.log R.parts.card + 1))
  have hδreal : 0 < δreal := lt_min (lt_min hδ₁ hδ₂) (by positivity)
  let δ : ℝ≥0∞ := ENNReal.ofReal (δreal / R.parts.card)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (div_pos hδreal hcard_pos)
  obtain ⟨Q, hQ, hQ_ent, hQ_app⟩ := happrox R hR (ε / 2) δ (half_pos hε) hδ
  choose A hA_gen hA_lt using fun B : R.parts ↦ hQ_app B.1 B.2
  have hA_meas : ∀ B : R.parts, MeasurableSet (A B) := fun B ↦
    MeasurableSpace.generateFrom_le hQ (A B) (hA_gen B)
  have hQ_le : ∀ B : R.parts, Q ≤ Finpartition.bipartition (A B) :=
    fun B ↦ le_bipartition_of_measurableSet_generateFrom (hA_gen B)
  let E := ⋃ B : R.parts, B.1 ∆ A B
  have hE_lt : μ.real E < δreal := by
    have hE_meas : μ E ≤ ∑ B : R.parts, μ (B.1 ∆ A B) :=
      (measure_iUnion_le fun B : R.parts ↦ B.1 ∆ A B).trans_eq (tsum_fintype _)
    have hsum_real_lt : ∑ B : R.parts, μ.real (B.1 ∆ A B) < δreal := by
      have hnonempty : (Finset.univ : Finset R.parts).Nonempty :=
        ⟨⟨_, (R.parts_nonempty huniv_ne).choose_spec⟩, Finset.mem_univ _⟩
      refine (Finset.sum_lt_sum_of_nonempty hnonempty fun B _ ↦
        ENNReal.toReal_lt_of_lt_ofReal (hA_lt B)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard_pos.ne']
    have hsum_eq : ∑ B : R.parts, μ (B.1 ∆ A B) =
        ENNReal.ofReal (∑ B : R.parts, μ.real (B.1 ∆ A B)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ (B.1 ∆ A B))]
    exact ENNReal.toReal_lt_of_lt_ofReal
      (lt_of_le_of_lt (hE_meas.trans_eq hsum_eq)
        ((ENNReal.ofReal_lt_ofReal_iff hδreal).mpr hsum_real_lt))
  have hE1 : μ.real E < δ₁ := hE_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hE2 : μ.real E < δ₂ := hE_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hE3 : μ.real E * Real.log R.parts.card < η := by
    have hle : μ.real E < η / (Real.log R.parts.card + 1) :=
      hE_lt.trans_le (min_le_right _ _)
    calc μ.real E * Real.log R.parts.card
        ≤ μ.real E * (Real.log R.parts.card + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg
      _ < (η / (Real.log R.parts.card + 1)) * (Real.log R.parts.card + 1) :=
          mul_lt_mul_of_pos_right hle (by positivity)
      _ = η := div_mul_cancel₀ _ (by positivity)
  have hnml0 : Real.negMulLog (μ.real E) < η / 2 := by
    have hd := hcont (x := μ.real E) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact hE1)
    rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hEm : MeasurableSet E :=
    MeasurableSet.iUnion fun B ↦ (hR B.1 B.2).symmDiff (hA_meas B)
  have hEc_eq : μ.real Eᶜ = 1 - μ.real E := by
    rw [measureReal_compl (μ := μ) hEm, probReal_univ]
  have hnml1 : Real.negMulLog (μ.real Eᶜ) < η / 2 := by
    have hd := hcont1 (x := μ.real Eᶜ) (by
      rw [Real.dist_eq, hEc_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg measureReal_nonneg]
      exact hE2)
    rw [Real.dist_eq, Real.negMulLog_one, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hcond_le := condPartitionEntropy_le_of_approx (μ := μ) hR hQ A hA_meas hQ_le
  have hcond_lt : condPartitionEntropy μ R Q < ε / 2 := by
    change condPartitionEntropy μ R Q ≤
      μ.real E * Real.log R.parts.card + (Real.negMulLog (μ.real E) + Real.negMulLog (μ.real Eᶜ))
      at hcond_le
    dsimp only [η] at hE3 hnml0 hnml1
    linarith
  linarith [hT.dynamicalPartitionEntropy_le_add hQ hR]

end Papers.arxiv_2410_11787
