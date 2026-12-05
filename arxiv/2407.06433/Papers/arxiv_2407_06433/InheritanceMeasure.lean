module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06433.ProfiniteTree
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Equal-Inheritance Measure on Profinite Completions of Rooted Trees

Constructs the equal-inheritance probability measure $\mu$ on `DescendantChain hG o` via the
Ionescu–Tulcea trajectory measure, verifies its exact cylinder formula
$\mu(\mathcal{T}(v)) = \prod_{a \in \mathbf{a}(v)} Q(a)^{-1}$, uniqueness on cylinders,
and subtree scaling under `subtreeChainEmb`.

## Main declarations

- `Papers.arxiv_2407_06433.inheritanceMeasure`: equal-inheritance probability measure $\mu$.
- `Papers.arxiv_2407_06433.inheritanceMeasure_sectorCylinder`: exact cylinder formula for $\mu$.
- `Papers.arxiv_2407_06433.inheritanceMeasure_eq_of_cylinder`: uniqueness from cylinders.
- `Papers.arxiv_2407_06433.inheritanceMeasure_map_subtreeChainEmb`: subtree restriction scaling.

## Source correspondence

Corresponds to `randomtree.tex`, Section 2 (lines 90–95) and the
inheritance scaling used in Section 4 (lines 223–226) and Section 5 (lines 294–306).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Preorder ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal

namespace Papers.arxiv_2407_06433

section InheritanceMeasure

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) [G.LocallyFinite]

private def idxEquiv (n : ℕ) : ↥(hG.ballFinset o n) ≃ Fin (hG.ballFinset o n).card :=
  (hG.ballFinset o n).equivFin

private def idxVert (n : ℕ) (i : Fin (hG.ballFinset o n).card) : V :=
  ((idxEquiv hG o n).symm i).1

private def embedSeq (c : DescendantChain hG o) :
    Π n : ℕ, Fin (hG.ballFinset o n).card :=
  fun n ↦ idxEquiv hG o n ⟨c.vert n, (hG.mem_ballFinset_iff).mpr (by simp)⟩

private lemma idxVert_embedSeq (c : DescendantChain hG o) (n : ℕ) :
    idxVert hG o n (embedSeq hG o c n) = c.vert n := by
  simp [idxVert, embedSeq]

private lemma range_embedSeq_eq :
    Set.range (embedSeq hG o) =
      ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ y 0) ⁻¹'
        {i | idxVert hG o 0 i = o}) ∩
      ⋂ n : ℕ, (fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ (y n, y (n + 1))) ⁻¹'
        {p | hG.IsChild o (idxVert hG o n p.1) (idxVert hG o (n + 1) p.2)} := by
  ext y
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨by simp [idxVert_embedSeq, c.vert_zero], fun n ↦ by
      simp [idxVert_embedSeq, c.isChild_succ]⟩
  · rintro ⟨h0, hsucc⟩
    refine ⟨⟨fun n ↦ idxVert hG o n (y n), h0, hsucc⟩, ?_⟩
    ext n
    simp [embedSeq, idxVert]

private lemma measurableSet_range_embedSeq :
    MeasurableSet (Set.range (embedSeq hG o)) := by
  rw [range_embedSeq_eq]
  refine (MeasurableSet.of_discrete.preimage (measurable_pi_apply 0)).inter
    (MeasurableSet.iInter fun n ↦ MeasurableSet.of_discrete.preimage ?_)
  exact (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))

private lemma childrenFinset_subset_ballFinset_succ {v : V} {n : ℕ}
    (hv : v ∈ hG.ballFinset o n) :
    hG.childrenFinset o v ⊆ hG.ballFinset o (n + 1) := by
  intro w hw
  rw [hG.mem_childrenFinset_iff] at hw
  rw [hG.mem_ballFinset_iff] at hv ⊢
  rw [hw.vertexLength_eq]
  omega

private def childIdxFinset (n : ℕ) (i : Fin (hG.ballFinset o n).card) :
    Finset (Fin (hG.ballFinset o (n + 1)).card) :=
  let v := idxVert hG o n i
  ((hG.childrenFinset o v).attach).image fun ⟨w, hw⟩ ↦
    have hw_ball : w ∈ hG.ballFinset o (n + 1) := by
      have hv_ball : v ∈ hG.ballFinset o n := ((idxEquiv hG o n).symm i).2
      exact childrenFinset_subset_ballFinset_succ hG o hv_ball hw
    idxEquiv hG o (n + 1) ⟨w, hw_ball⟩

private lemma childIdxFinset_nonempty (hne : ∀ v : V, (hG.children o v).Nonempty) (n : ℕ)
    (i : Fin (hG.ballFinset o n).card) :
    (childIdxFinset hG o n i).Nonempty := by
  obtain ⟨w, hw⟩ := hne (idxVert hG o n i)
  refine ⟨idxEquiv hG o (n + 1) ⟨w, ?_⟩, Finset.mem_image.mpr ⟨⟨w, ?_⟩, ?_, rfl⟩⟩
  · exact childrenFinset_subset_ballFinset_succ hG o ((idxEquiv hG o n).symm i).2
      (hG.mem_childrenFinset_iff.mpr hw)
  · exact hG.mem_childrenFinset_iff.mpr hw
  · exact Finset.mem_attach _ _

private lemma card_childIdxFinset (n : ℕ) (i : Fin (hG.ballFinset o n).card) :
    (childIdxFinset hG o n i).card = (hG.childrenFinset o (idxVert hG o n i)).card := by
  rw [childIdxFinset, Finset.card_image_of_injective, Finset.card_attach]
  rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
  have hsub := congrArg Subtype.val ((idxEquiv hG o (n + 1)).injective h)
  exact Subtype.ext hsub

private lemma mem_childIdxFinset_iff (n : ℕ)
    (i : Fin (hG.ballFinset o n).card) (j : Fin (hG.ballFinset o (n + 1)).card) :
    j ∈ childIdxFinset hG o n i ↔
      hG.IsChild o (idxVert hG o n i) (idxVert hG o (n + 1) j) := by
  simp only [childIdxFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨w, hw, hj⟩
    rw [← hj]
    simpa [idxVert] using hG.mem_childrenFinset_iff.mp hw
  · intro h
    refine ⟨idxVert hG o (n + 1) j, hG.mem_childrenFinset_iff.mpr h, ?_⟩
    simp [idxVert]

private noncomputable def uniformFinsetPMF {α : Type*} (s : Finset α)
    (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset ((s : Set α).indicator fun _ ↦ (s.card : ℝ≥0∞)⁻¹) s
    (by
      rw [Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem hx _]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hne0 : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
      exact ENNReal.mul_inv_cancel hne0 (ENNReal.natCast_ne_top s.card))
    (fun a ha ↦ Set.indicator_of_notMem ha _)

private lemma uniformFinsetPMF_toMeasure_apply {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Finset α) (hs : s.Nonempty)
    (t : Set α) [DecidablePred (· ∈ t)] :
    (uniformFinsetPMF s hs).toMeasure t =
      ((s.filter (· ∈ t)).card : ℝ≥0∞) / (s.card : ℝ≥0∞) := by
  classical
  rw [PMF.toMeasure_apply_eq_tsum]
  have hcount : (∑' a, t.indicator (uniformFinsetPMF s hs) a) =
      ∑ a ∈ s, t.indicator (uniformFinsetPMF s hs) a := by
    refine tsum_eq_sum fun a ha ↦ ?_
    simp [uniformFinsetPMF, Set.indicator_apply, ha]
  rw [hcount]
  have hterm : ∀ a ∈ s, t.indicator (uniformFinsetPMF s hs) a =
      if a ∈ t then (s.card : ℝ≥0∞)⁻¹ else 0 := by
    intro a ha
    by_cases hat : a ∈ t
    · rw [Set.indicator_of_mem hat]
      simp [uniformFinsetPMF, ha, hat]
    · rw [Set.indicator_of_notMem hat]
      simp [hat]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private noncomputable def stepKernel (hne : ∀ v : V, (hG.children o v).Nonempty) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, Fin (hG.ballFinset o i.1).card)
      (Fin (hG.ballFinset o (n + 1)).card) where
  toFun x := (uniformFinsetPMF (childIdxFinset hG o n (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
    (childIdxFinset_nonempty hG o hne n (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩))).toMeasure
  measurable' := measurable_of_finite _

private instance instIsMarkovKernelStepKernel (hne : ∀ v : V, (hG.children o v).Nonempty)
    (n : ℕ) : IsMarkovKernel (stepKernel hG o hne n) :=
  ⟨fun _ ↦ by dsimp [stepKernel]; exact PMF.toMeasure.isProbabilityMeasure _⟩

private def initBallIdx : Fin (hG.ballFinset o 0).card :=
  idxEquiv hG o 0 ⟨o, (hG.mem_ballFinset_iff).mpr (by simp)⟩

private noncomputable def trajRootMeasure (hne : ∀ v : V, (hG.children o v).Nonempty) :
    Measure (Π n : ℕ, Fin (hG.ballFinset o n).card) :=
  Kernel.trajMeasure (Measure.dirac (initBallIdx hG o)) (stepKernel hG o hne)

private instance instIsProbabilityMeasureTrajRootMeasure
    (hne : ∀ v : V, (hG.children o v).Nonempty) :
    IsProbabilityMeasure (trajRootMeasure hG o hne) := by
  rw [trajRootMeasure]
  infer_instance

private noncomputable def decodeChain (hne : ∀ v : V, (hG.children o v).Nonempty)
    (y : Π n : ℕ, Fin (hG.ballFinset o n).card) : DescendantChain hG o := by
  classical
  exact if h : idxVert hG o 0 (y 0) = o ∧
      ∀ n : ℕ, hG.IsChild o (idxVert hG o n (y n)) (idxVert hG o (n + 1) (y (n + 1))) then
    ⟨fun n ↦ idxVert hG o n (y n), h.1, h.2⟩
  else canonicalDescendantChain hG o hne

private lemma decodeChain_embedSeq (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c : DescendantChain hG o) :
    decodeChain hG o hne (embedSeq hG o c) = c := by
  have hvalid : idxVert hG o 0 (embedSeq hG o c 0) = o ∧
      ∀ n : ℕ, hG.IsChild o (idxVert hG o n (embedSeq hG o c n))
        (idxVert hG o (n + 1) (embedSeq hG o c (n + 1))) := by
    simp [idxVert_embedSeq, c.vert_zero, c.isChild_succ]
  dsimp only [decodeChain]
  rw [dite_eq_left hvalid]
  ext n
  simp [idxVert_embedSeq]

private lemma measurable_decodeChain (hne : ∀ v : V, (hG.children o v).Nonempty) :
    Measurable (decodeChain hG o hne) := by
  classical
  refine measurable_generateFrom ?_
  rintro s ⟨v, rfl⟩
  let S_valid : Set (Π n : ℕ, Fin (hG.ballFinset o n).card) := Set.range (embedSeq hG o)
  have hS_meas : MeasurableSet S_valid := measurableSet_range_embedSeq hG o
  have hv_cyl : MeasurableSet ((fun y : Π n : ℕ, Fin (hG.ballFinset o n).card ↦
      y (G.vertexLength o v)) ⁻¹' {i | idxVert hG o (G.vertexLength o v) i = v}) :=
    MeasurableSet.of_discrete.preimage (measurable_pi_apply (G.vertexLength o v))
  have hc_mem : (decodeChain hG o hne ⁻¹' sectorCylinder hG o v) =
      (S_valid ∩ ((fun y : Π n : ℕ, Fin (hG.ballFinset o n).card ↦
        y (G.vertexLength o v)) ⁻¹' {i | idxVert hG o (G.vertexLength o v) i = v})) ∪
      if canonicalDescendantChain hG o hne ∈ sectorCylinder hG o v then S_validᶜ else ∅ := by
    ext y
    by_cases hy : y ∈ S_valid
    · obtain ⟨c, rfl⟩ := hy
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        decodeChain_embedSeq, mem_sectorCylinder_iff_vert, idxVert_embedSeq]
      have hc_self : embedSeq hG o c ∈ S_valid := ⟨c, rfl⟩
      split_ifs with hcan
      · simp [hc_self]
      · simp [hc_self]
    · have hnot : ¬ (idxVert hG o 0 (y 0) = o ∧
          ∀ n : ℕ, hG.IsChild o (idxVert hG o n (y n)) (idxVert hG o (n + 1) (y (n + 1)))) := by
        intro h
        apply hy
        refine ⟨⟨fun n ↦ idxVert hG o n (y n), h.1, h.2⟩, ?_⟩
        ext n
        simp [embedSeq, idxVert]
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, hy, false_and, false_or]
      dsimp only [decodeChain]
      rw [dite_eq_right hnot]
      split_ifs with hc <;> simp [hy, hc]
  rw [hc_mem]
  refine (hS_meas.inter hv_cyl).union ?_
  split_ifs
  · exact hS_meas.compl
  · exact MeasurableSet.empty

private lemma trajRootMeasure_init (hne : ∀ v : V, (hG.children o v).Nonempty) :
    trajRootMeasure hG o hne
      ((fun y : Π n : ℕ, Fin (hG.ballFinset o n).card ↦ y 0) ⁻¹'
        {i | idxVert hG o 0 i = o}) = 1 := by
  have heq : ((fun y : Π n : ℕ, Fin (hG.ballFinset o n).card ↦ y 0) ⁻¹'
      {i | idxVert hG o 0 i = o}) =
      frestrictLe 0 ⁻¹' {x | x ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = initBallIdx hG o} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, frestrictLe_apply]
    constructor
    · intro h
      have h0 : (⟨idxVert hG o 0 (y 0), ((idxEquiv hG o 0).symm (y 0)).2⟩ :
          ↥(hG.ballFinset o 0)) = ⟨o, (hG.mem_ballFinset_iff).mpr (by simp)⟩ := Subtype.ext h
      simpa [initBallIdx, idxVert] using congrArg (idxEquiv hG o 0) h0
    · intro h
      have := congrArg (idxVert hG o 0) h
      simpa [initBallIdx, idxVert] using this
  rw [heq, trajRootMeasure, Kernel.trajMeasure]
  rw [← Measure.map_apply (measurable_frestrictLe 0) (MeasurableSet.of_discrete)]
  rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp]
  rw [Measure.map_dirac (initBallIdx hG o), Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  simp only [MeasurableEquiv.piUnique_symm_apply]
  rw [Set.indicator_of_mem (by simp [uniqueElim]), Pi.one_apply]

private lemma trajRootMeasure_step (hne : ∀ v : V, (hG.children o v).Nonempty) (n : ℕ) :
    trajRootMeasure hG o hne
      ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ (y n, y (n + 1))) ⁻¹'
        {p | hG.IsChild o (idxVert hG o n p.1) (idxVert hG o (n + 1) p.2)}) = 1 := by
  let f : (Π i : Finset.Iic n, Fin (hG.ballFinset o i.1).card) ×
      Fin (hG.ballFinset o (n + 1)).card → Prop :=
    fun p ↦ p.2 ∈ childIdxFinset hG o n (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  have hf_eq : ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ (y n, y (n + 1))) ⁻¹'
        {p | hG.IsChild o (idxVert hG o n p.1) (idxVert hG o (n + 1) p.2)}) =
      (fun y ↦ (frestrictLe n y, y (n + 1))) ⁻¹' {p | f p} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, f, mem_childIdxFinset_iff, frestrictLe_apply]
  rw [hf_eq, trajRootMeasure]
  have hm : Measurable (fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦
      (frestrictLe n y, y (n + 1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  rw [← Measure.map_apply hm (MeasurableSet.of_discrete)]
  rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
  rw [Measure.compProd_apply (MeasurableSet.of_discrete)]
  have hpt : ∀ x : Π i : Finset.Iic n, Fin (hG.ballFinset o i.1).card,
      stepKernel hG o hne n x (Prod.mk x ⁻¹' {p | f p}) = 1 := by
    intro x
    classical
    have hpre : Prod.mk x ⁻¹' {p | f p} =
        (childIdxFinset hG o n (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) :
          Set (Fin (hG.ballFinset o (n + 1)).card)) := by
      ext j
      rfl
    rw [hpre, stepKernel, Kernel.coe_mk, uniformFinsetPMF_toMeasure_apply]
    have hfilt : (childIdxFinset hG o n (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).filter
        (· ∈ (childIdxFinset hG o n (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) : Set _)) =
        childIdxFinset hG o n (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) := by
      ext j; simp
    rw [hfilt, ENNReal.div_self]
    · simp [(childIdxFinset_nonempty hG o hne n (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).card_pos.ne']
    · exact ENNReal.natCast_ne_top _
  simp_rw [hpt]
  simp

private lemma trajRootMeasure_range_embedSeq (hne : ∀ v : V, (hG.children o v).Nonempty) :
    trajRootMeasure hG o hne (Set.range (embedSeq hG o)) = 1 := by
  let S0 : Set (Π k : ℕ, Fin (hG.ballFinset o k).card) :=
    (fun y ↦ y 0) ⁻¹' {i | idxVert hG o 0 i = o}
  let Sn : ℕ → Set (Π k : ℕ, Fin (hG.ballFinset o k).card) := fun n ↦
    (fun y ↦ (y n, y (n + 1))) ⁻¹'
      {p | hG.IsChild o (idxVert hG o n p.1) (idxVert hG o (n + 1) p.2)}
  have hrange : Set.range (embedSeq hG o) = S0 ∩ ⋂ n : ℕ, Sn n := range_embedSeq_eq hG o
  rw [hrange]
  have hzero : trajRootMeasure hG o hne (S0 ∩ ⋂ n : ℕ, Sn n)ᶜ = 0 := by
    have hcompl : (S0 ∩ ⋂ n : ℕ, Sn n)ᶜ = S0ᶜ ∪ ⋃ n : ℕ, (Sn n)ᶜ := by
      ext y; simp
    rw [hcompl]
    refine le_antisymm ?_ zero_le
    calc
      trajRootMeasure hG o hne (S0ᶜ ∪ ⋃ n : ℕ, (Sn n)ᶜ)
          ≤ trajRootMeasure hG o hne S0ᶜ + trajRootMeasure hG o hne (⋃ n : ℕ, (Sn n)ᶜ) :=
        measure_union_le _ _
      _ ≤ trajRootMeasure hG o hne S0ᶜ + ∑' n : ℕ, trajRootMeasure hG o hne (Sn n)ᶜ :=
        add_le_add_right (measure_iUnion_le _) _
      _ = 0 := by
        have h0 : trajRootMeasure hG o hne S0ᶜ = 0 := by
          rw [measure_compl (MeasurableSet.of_discrete.preimage (measurable_pi_apply 0))
            (measure_ne_top _ _), trajRootMeasure_init, measure_univ, tsub_self]
        have hn : ∀ n : ℕ, trajRootMeasure hG o hne (Sn n)ᶜ = 0 := by
          intro n
          have hm : Measurable (fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ (y n, y (n + 1))) :=
            (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
          rw [measure_compl (MeasurableSet.of_discrete.preimage hm) (measure_ne_top _ _),
            trajRootMeasure_step, measure_univ, tsub_self]
        simp [h0, hn]
  have hmset : MeasurableSet (S0 ∩ ⋂ n : ℕ, Sn n) :=
    (MeasurableSet.of_discrete.preimage (measurable_pi_apply 0)).inter
      (MeasurableSet.iInter fun n ↦ MeasurableSet.of_discrete.preimage
        ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))))
  exact (prob_compl_eq_zero_iff hmset).mp hzero

/-- The equal-inheritance probability measure $\mu$ on `DescendantChain hG o` satisfying
$\mu(\mathcal{T}(v)) = \prod_{a \in \mathbf{a}(v)} Q(a)^{-1}$. -/
def inheritanceMeasure (hne : ∀ v : V, (hG.children o v).Nonempty) :
    Measure (DescendantChain hG o) :=
  (trajRootMeasure hG o hne).map (decodeChain hG o hne)

private lemma inheritanceMeasure_eq (hne : ∀ v : V, (hG.children o v).Nonempty) :
    inheritanceMeasure hG o hne = (trajRootMeasure hG o hne).map (decodeChain hG o hne) := rfl

instance instIsProbabilityMeasureInheritanceMeasure
    (hne : ∀ v : V, (hG.children o v).Nonempty) :
    IsProbabilityMeasure (inheritanceMeasure hG o hne) := by
  rw [inheritanceMeasure_eq]
  infer_instance

private lemma trajRootMeasure_vert_eq (hne : ∀ v : V, (hG.children o v).Nonempty)
    [DecidableEq V] (v : V) :
    trajRootMeasure hG o hne
      ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ y (G.vertexLength o v)) ⁻¹'
        {i | idxVert hG o (G.vertexLength o v) i = v}) =
      ∏ a ∈ strictAncestorFinset hG o v, ((hG.childrenFinset o a).card : ℝ≥0∞)⁻¹ := by
  have hrec : ∀ (n : ℕ) (v : V), G.vertexLength o v = n →
      trajRootMeasure hG o hne
        ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ y n) ⁻¹'
          {i | idxVert hG o n i = v}) =
        ∏ a ∈ strictAncestorFinset hG o v, ((hG.childrenFinset o a).card : ℝ≥0∞)⁻¹ := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have hvo : v = o := (hG.vertexLength_eq_zero_iff).mp hv
      rw [hvo]
      simpa using trajRootMeasure_init hG o hne
    | succ n ih =>
      intro v hv
      have hne_o : v ≠ o := by
        intro h
        rw [h, vertexLength_self] at hv
        omega
      let u := hG.treeParent o v
      have hchild : hG.IsChild o u v := hG.isChild_treeParent hne_o
      have hu_len : G.vertexLength o u = n := by
        have := hchild.vertexLength_eq
        omega
      have hu_ball : u ∈ hG.ballFinset o n := (hG.mem_ballFinset_iff).mpr hu_len.le
      have hv_ball : v ∈ hG.ballFinset o (n + 1) := (hG.mem_ballFinset_iff).mpr hv.le
      let iu := idxEquiv hG o n ⟨u, hu_ball⟩
      let iv := idxEquiv hG o (n + 1) ⟨v, hv_ball⟩
      have hae : ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ y (n + 1)) ⁻¹'
            {i | idxVert hG o (n + 1) i = v})
          =ᵐ[trajRootMeasure hG o hne]
          ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ (y n, y (n + 1))) ⁻¹'
            {p | idxVert hG o n p.1 = u ∧ idxVert hG o (n + 1) p.2 = v}) := by
        have hstep_ae : ∀ᵐ y ∂trajRootMeasure hG o hne,
            hG.IsChild o (idxVert hG o n (y n)) (idxVert hG o (n + 1) (y (n + 1))) := by
          rw [ae_iff]
          have hc := trajRootMeasure_step hG o hne n
          have hm : MeasurableSet
              ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ (y n, y (n + 1))) ⁻¹'
                {p | hG.IsChild o (idxVert hG o n p.1) (idxVert hG o (n + 1) p.2)}) :=
            MeasurableSet.of_discrete.preimage
              ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
          change trajRootMeasure hG o hne
              ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ (y n, y (n + 1))) ⁻¹'
                {p | hG.IsChild o (idxVert hG o n p.1) (idxVert hG o (n + 1) p.2)})ᶜ = 0
          rw [measure_compl hm (measure_ne_top _ _), hc, measure_univ, tsub_self]
        filter_upwards [hstep_ae] with y hy
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        refine ⟨fun hv_eq ↦ ?_, fun h ↦ h.2⟩
        rw [hv_eq] at hy
        exact ⟨(hG.isAncestor_treeParent_of_isChild hy).symm, hv_eq⟩
      rw [measure_congr hae]
      have hpre : ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ (y n, y (n + 1))) ⁻¹'
            {p | idxVert hG o n p.1 = u ∧ idxVert hG o (n + 1) p.2 = v}) =
          (fun y ↦ (frestrictLe n y, y (n + 1))) ⁻¹'
            {p | p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = iu ∧ p.2 = iv} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, frestrictLe_apply]
        constructor
        · rintro ⟨hyu, hyv⟩
          refine ⟨?_, ?_⟩
          · have h1 : (⟨idxVert hG o n (y n), ((idxEquiv hG o n).symm (y n)).2⟩ :
                ↥(hG.ballFinset o n)) = ⟨u, hu_ball⟩ := Subtype.ext hyu
            simpa [iu, idxVert] using congrArg (idxEquiv hG o n) h1
          · have h2 : (⟨idxVert hG o (n + 1) (y (n + 1)),
                ((idxEquiv hG o (n + 1)).symm (y (n + 1))).2⟩ :
                ↥(hG.ballFinset o (n + 1))) = ⟨v, hv_ball⟩ := Subtype.ext hyv
            simpa [iv, idxVert] using congrArg (idxEquiv hG o (n + 1)) h2
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · have := congrArg (idxVert hG o n) h1
            simpa [iu, idxVert] using this
          · have := congrArg (idxVert hG o (n + 1)) h2
            simpa [iv, idxVert] using this
      rw [hpre, trajRootMeasure,
        ← Measure.map_apply ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
          (MeasurableSet.of_discrete),
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.compProd_apply (MeasurableSet.of_discrete)]
      have hker : ∀ x : Π i : Finset.Iic n, Fin (hG.ballFinset o i.1).card,
          stepKernel hG o hne n x
            (Prod.mk x ⁻¹' {p | p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = iu ∧ p.2 = iv}) =
            {x | x ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = iu}.indicator
              (fun _ ↦ ((hG.childrenFinset o u).card : ℝ≥0∞)⁻¹) x := by
        intro x
        by_cases hx : x ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = iu
        · have hpre2 :
              Prod.mk x ⁻¹' {p | p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = iu ∧ p.2 = iv} = {iv} := by
            ext j; simp [hx]
          rw [hpre2, Set.indicator_of_mem hx]
          simp only [stepKernel, Kernel.coe_mk, uniformFinsetPMF_toMeasure_apply]
          have hiv_mem : iv ∈ childIdxFinset hG o n iu := by
            rw [mem_childIdxFinset_iff]
            simpa [iu, iv, idxVert] using hchild
          have hfilt : (childIdxFinset hG o n iu).filter (· ∈ ({iv} : Set _)) = {iv} := by
            ext j
            simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hiv_mem, h⟩⟩
          rw [hx, hfilt, Finset.card_singleton, Nat.cast_one, card_childIdxFinset]
          have hbu : idxVert hG o n iu = u := by simp [idxVert, iu]
          rw [hbu, one_div]
        · have hpre2 :
              Prod.mk x ⁻¹' {p | p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = iu ∧ p.2 = iv} = ∅ := by
            ext j; simp [hx]
          rw [hpre2, Set.indicator_of_notMem hx, measure_empty]
      simp_rw [hker]
      let S_iu : Set ((i : ↥(Finset.Iic n)) → Fin (hG.ballFinset o ↑i).card) :=
        {x | x ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = iu}
      have hs_meas : MeasurableSet S_iu := by
        change MeasurableSet
          ((fun x : (i : ↥(Finset.Iic n)) → Fin (hG.ballFinset o ↑i).card ↦
            x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' {iu})
        exact MeasurableSet.of_discrete.preimage (measurable_pi_apply _)
      rw [lintegral_indicator hs_meas, setLIntegral_const]
      have hmap_n : ((trajRootMeasure hG o hne).map
          (frestrictLe (π := fun k : ℕ ↦ Fin (hG.ballFinset o k).card) n)) S_iu =
          trajRootMeasure hG o hne
            ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ y n) ⁻¹'
              {i | idxVert hG o n i = u}) := by
        rw [Measure.map_apply (measurable_frestrictLe n) hs_meas]
        congr 1
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_iu, frestrictLe_apply]
        constructor
        · intro h
          have := congrArg (idxVert hG o n) h
          simpa [iu, idxVert] using this
        · intro h
          have h1 : (⟨idxVert hG o n (y n), ((idxEquiv hG o n).symm (y n)).2⟩ :
              ↥(hG.ballFinset o n)) = ⟨u, hu_ball⟩ := Subtype.ext h
          simpa [iu, idxVert] using congrArg (idxEquiv hG o n) h1
      change ((hG.childrenFinset o u).card : ℝ≥0∞)⁻¹ *
          ((trajRootMeasure hG o hne).map
            (frestrictLe (π := fun k : ℕ ↦ Fin (hG.ballFinset o k).card) n)) S_iu = _
      rw [hmap_n, ih u hu_len, strictAncestorFinset_of_isChild hG o hchild]
      have hu_not : u ∉ strictAncestorFinset hG o u := by simp
      rw [Finset.prod_insert hu_not, mul_comm]
  exact hrec (G.vertexLength o v) v rfl

/-- Exact inheritance cylinder measure formula:
$\mu(\mathcal{T}(v)) = \prod_{a \in \mathbf{a}(v)} Q(a)^{-1}$. -/
theorem inheritanceMeasure_sectorCylinder (hne : ∀ v : V, (hG.children o v).Nonempty)
    [DecidableEq V] (v : V) :
    inheritanceMeasure hG o hne (sectorCylinder hG o v) =
      ∏ a ∈ strictAncestorFinset hG o v, ((hG.childrenFinset o a).card : ℝ≥0∞)⁻¹ := by
  rw [inheritanceMeasure_eq,
    Measure.map_apply (measurable_decodeChain hG o hne) (measurableSet_sectorCylinder hG o v)]
  have hae : decodeChain hG o hne ⁻¹' sectorCylinder hG o v =ᵐ[trajRootMeasure hG o hne]
      ((fun y : Π k : ℕ, Fin (hG.ballFinset o k).card ↦ y (G.vertexLength o v)) ⁻¹'
        {i | idxVert hG o (G.vertexLength o v) i = v}) := by
    have hvalid : ∀ᵐ y ∂trajRootMeasure hG o hne, y ∈ Set.range (embedSeq hG o) := by
      rw [ae_iff]
      have hc := trajRootMeasure_range_embedSeq hG o hne
      change trajRootMeasure hG o hne (Set.range (embedSeq hG o))ᶜ = 0
      rw [measure_compl (measurableSet_range_embedSeq hG o) (measure_ne_top _ _),
        hc, measure_univ, tsub_self]
    filter_upwards [hvalid] with y hy
    obtain ⟨c, rfl⟩ := hy
    simp only [Set.mem_preimage, decodeChain_embedSeq, mem_sectorCylinder_iff_vert]
    constructor
    · intro h
      have h1 : (⟨c.vert (G.vertexLength o v), (hG.mem_ballFinset_iff).mpr (by simp)⟩ :
          ↥(hG.ballFinset o (G.vertexLength o v))) =
          ⟨v, (hG.mem_ballFinset_iff).mpr le_rfl⟩ := Subtype.ext h
      simpa [idxVert, embedSeq] using congrArg (idxVert hG o (G.vertexLength o v))
        (congrArg (idxEquiv hG o (G.vertexLength o v)) h1)
    · intro h
      simpa [idxVert_embedSeq] using h
  rw [measure_congr hae]
  convert trajRootMeasure_vert_eq hG o hne v

/-- Real-valued inheritance measure of any cylinder $\mathcal{T}(v)$. -/
theorem inheritanceMeasure_real_sectorCylinder (hne : ∀ v : V, (hG.children o v).Nonempty)
    [DecidableEq V] (v : V) :
    (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) =
      ∏ a ∈ strictAncestorFinset hG o v, ((hG.childrenFinset o a).card : ℝ)⁻¹ := by
  rw [Measure.real, inheritanceMeasure_sectorCylinder, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem inheritanceMeasure_real_sectorCylinder_pos
    (hne : ∀ v : V, (hG.children o v).Nonempty) (v : V) :
    0 < (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) := by
  classical
  rw [inheritanceMeasure_real_sectorCylinder]
  refine Finset.prod_pos fun a _ ↦ inv_pos.mpr ?_
  obtain ⟨w, hw⟩ := hne a
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, (hG.mem_childrenFinset_iff).mpr hw⟩)

theorem inheritanceMeasure_real_sectorCylinder_le_one
    (hne : ∀ v : V, (hG.children o v).Nonempty) (v : V) :
    (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) ≤ 1 :=
  measureReal_le_one

theorem inheritanceMeasure_sectorCylinder_eq_sum_children
    (hne : ∀ v : V, (hG.children o v).Nonempty) (v : V) :
    inheritanceMeasure hG o hne (sectorCylinder hG o v) =
      ∑ w ∈ hG.childrenFinset o v, inheritanceMeasure hG o hne (sectorCylinder hG o w) := by
  have heq : sectorCylinder hG o v =
      ⋃ w ∈ hG.childrenFinset o v, sectorCylinder hG o w := by
    rw [sectorCylinder_eq_biUnion_children]
    simp
  rw [heq, measure_biUnion_finset]
  · intro w₁ hw₁ w₂ hw₂ hne_w
    exact disjoint_sectorCylinder_of_isChild_ne hG o
      ((hG.mem_childrenFinset_iff).mp hw₁) ((hG.mem_childrenFinset_iff).mp hw₂) hne_w
  · intro w _
    exact measurableSet_sectorCylinder hG o w

omit [G.LocallyFinite] in
private lemma isPiSystem_insert_empty_range_sectorCylinder :
    IsPiSystem (insert (∅ : Set (DescendantChain hG o)) (Set.range (sectorCylinder hG o))) := by
  intro s hs t ht _
  rcases hs with rfl | ⟨u, rfl⟩
  · simp
  rcases ht with rfl | ⟨v, rfl⟩
  · simp
  rcases sectorCylinder_inter_subset_or_disjoint hG o u v with huv | hvu | hdisj
  · rw [Set.inter_eq_left.mpr huv]
    exact Or.inr ⟨u, rfl⟩
  · rw [Set.inter_eq_right.mpr hvu]
    exact Or.inr ⟨v, rfl⟩
  · rw [hdisj.inter_eq]
    exact Or.inl rfl

/-- Uniqueness of the equal-inheritance probability measure $\mu$ from its cylinder values. -/
theorem inheritanceMeasure_eq_of_cylinder (hne : ∀ v : V, (hG.children o v).Nonempty)
    (ν : Measure (DescendantChain hG o)) [IsProbabilityMeasure ν]
    (hν : ∀ v : V,
      ν (sectorCylinder hG o v) = inheritanceMeasure hG o hne (sectorCylinder hG o v)) :
    ν = inheritanceMeasure hG o hne := by
  refine Measure.ext_of_generateFrom_of_iUnion (C := insert ∅ (Set.range (sectorCylinder hG o)))
    (fun _ ↦ Set.univ) ?_ (isPiSystem_insert_empty_range_sectorCylinder hG o)
    (Set.iUnion_const _) (fun _ ↦ Or.inr ⟨o, sectorCylinder_root hG o⟩)
    (fun _ ↦ by simp) ?_
  · refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨v, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨v, rfl⟩)
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s (rfl | ⟨v, rfl⟩)
      · exact MeasurableSet.empty
      · exact measurableSet_sectorCylinder hG o v
  · rintro s (rfl | ⟨v, rfl⟩)
    · simp
    · exact hν v

theorem inheritanceMeasure_subtree_sectorCylinder (hne : ∀ u : V, (hG.children o u).Nonempty)
    (v : V) (w : hG.sector o v) :
    inheritanceMeasure (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
        (subtreeChildren_nonempty hG o v hne)
        (sectorCylinder (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) w) *
      inheritanceMeasure hG o hne (sectorCylinder hG o v) =
      inheritanceMeasure hG o hne (sectorCylinder hG o w.1) := by
  classical
  rw [inheritanceMeasure_sectorCylinder, inheritanceMeasure_sectorCylinder,
    inheritanceMeasure_sectorCylinder]
  have hunion := strictAncestorFinset_eq_union_subtree hG o v w
  have hdisj := disjoint_strictAncestorFinset_subtree hG o v w
  have hprod :
      ∏ a ∈ strictAncestorFinset hG o w.1, ((hG.childrenFinset o a).card : ℝ≥0∞)⁻¹ =
      (∏ a ∈ strictAncestorFinset hG o v, ((hG.childrenFinset o a).card : ℝ≥0∞)⁻¹) *
        ∏ a ∈ (strictAncestorFinset (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) w).image
          Subtype.val, ((hG.childrenFinset o a).card : ℝ≥0∞)⁻¹ := by
    conv_lhs => rw [hunion]
    exact Finset.prod_union hdisj
  rw [hprod, Finset.prod_image (fun a _ b _ h ↦ Subtype.ext h), mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [subtreeChildrenFinset_card hG o v a]

theorem measurable_subtreeChainEmb (v : V) :
    Measurable (subtreeChainEmb hG o v) := by
  have hcomp : subtreeChainEmb hG o v =
      fun c ↦ ((subtreeChainEquiv hG o v c : sectorCylinder hG o v) : DescendantChain hG o) := by
    funext c
    exact (subtreeChainEquiv_apply hG o v c).symm
  rw [hcomp]
  exact (continuous_subtype_val.comp (subtreeChainEquiv hG o v).continuous).measurable

theorem inheritanceMeasure_map_subtreeChainEmb (hne : ∀ u : V, (hG.children o u).Nonempty)
    (v : V) :
    (inheritanceMeasure (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
        (subtreeChildren_nonempty hG o v hne)).map (subtreeChainEmb hG o v) =
      (inheritanceMeasure hG o hne (sectorCylinder hG o v))⁻¹ •
        (inheritanceMeasure hG o hne).restrict (sectorCylinder hG o v) := by
  classical
  let μ := inheritanceMeasure hG o hne
  let μsub := inheritanceMeasure (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
    (subtreeChildren_nonempty hG o v hne)
  have hpos : μ (sectorCylinder hG o v) ≠ 0 := by
    intro h0
    have hlt := inheritanceMeasure_real_sectorCylinder_pos hG o hne v
    change 0 < (μ (sectorCylinder hG o v)).toReal at hlt
    simp [h0] at hlt
  have htop : μ (sectorCylinder hG o v) ≠ ⊤ := measure_ne_top _ _
  refine Measure.ext_of_generateFrom_of_iUnion (C := insert ∅ (Set.range (sectorCylinder hG o)))
    (fun _ ↦ Set.univ) ?_ (isPiSystem_insert_empty_range_sectorCylinder hG o)
    (Set.iUnion_const _) (fun _ ↦ Or.inr ⟨o, sectorCylinder_root hG o⟩)
    (fun _ ↦ by simp) ?_
  · refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨w, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨w, rfl⟩)
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s (rfl | ⟨w, rfl⟩)
      · exact MeasurableSet.empty
      · exact measurableSet_sectorCylinder hG o w
  · rintro s (rfl | ⟨w, rfl⟩)
    · simp
    · rw [Measure.map_apply (measurable_subtreeChainEmb hG o v)
          (measurableSet_sectorCylinder hG o w),
        smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_sectorCylinder hG o w)]
      by_cases hwv : w ∈ hG.sector o v
      · have hinter : sectorCylinder hG o w ∩ sectorCylinder hG o v = sectorCylinder hG o w :=
          Set.inter_eq_left.mpr (sectorCylinder_subset_of_isAncestor hG o hwv)
        rw [subtreeChainEmb_preimage_sectorCylinder_of_mem_sector hG o v hwv, hinter,
          ← inheritanceMeasure_subtree_sectorCylinder hG o hne v ⟨w, hwv⟩,
          mul_comm (μsub _), ← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
      · by_cases hw_anc : hG.IsAncestor o w v
        · have hinter : sectorCylinder hG o w ∩ sectorCylinder hG o v = sectorCylinder hG o v :=
            Set.inter_eq_right.mpr (sectorCylinder_subset_of_isAncestor hG o hw_anc)
          rw [subtreeChainEmb_preimage_sectorCylinder_of_isAncestor hG o v hw_anc, hinter,
            measure_univ, ENNReal.inv_mul_cancel hpos htop]
        · have hdisj : Disjoint (sectorCylinder hG o w) (sectorCylinder hG o v) := by
            rw [Set.disjoint_left]
            intro c hcw hcv
            rcases le_total (G.vertexLength o w) (G.vertexLength o v) with hle | hle
            · exact hw_anc (isAncestor_of_mem_sectorCylinder hG o hcw hcv hle)
            · exact hwv (isAncestor_of_mem_sectorCylinder hG o hcv hcw hle)
          rw [subtreeChainEmb_preimage_sectorCylinder_of_not_mem hG o v hwv hw_anc,
            hdisj.inter_eq, measure_empty, measure_empty, mul_zero]

end InheritanceMeasure

end Papers.arxiv_2407_06433
