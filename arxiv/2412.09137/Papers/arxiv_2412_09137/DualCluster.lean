module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import Papers.arxiv_2412_09137.DualCumulants
public import Papers.arxiv_2412_09137.ReducedDuality
import PaperLib.Order.Partition.Mobius
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Alternating-Subset Cumulant Identity and Reduced Observable Evolution

This module formalizes the alternating-subset cumulant identity for lifted sector observables,
reduced observable sector evolution `evolveReducedSector`, its bridge to the
ordered-tuple expansion and low-order sectors, and the `C_γ` sequence-level evolution operator
`evolveReducedSeq` from Section 2 of V. I. Gerasimenko, *Towards kinetic equations of open systems
of active soft matter* (`arXiv:2412.09137`).

## Main declarations

- `Papers.arxiv_2412_09137.liftEnvSubsetCLM_update_outside`: invariance of `liftEnvSubsetCLM K b`
  under environment coordinate updates outside `K`.
- `Papers.arxiv_2412_09137.obsCumulant_liftEnvSubsetCLM`: alternating-subset identity evaluating
  `obsCumulant` on any lifted observable `liftEnvSubsetCLM K b`.
- `Papers.arxiv_2412_09137.evolveReducedSector`,
  `Papers.arxiv_2412_09137.evolveReducedSector_eq_reducedObsTerm`,
  `Papers.arxiv_2412_09137.evolveReducedSector_add`,
  `Papers.arxiv_2412_09137.evolveReducedSector_eq_sum_emb`,
  `Papers.arxiv_2412_09137.evolveReducedSector_zero`,
  `evolveReducedSector_one`: reduced observable sector evolution, conjugation identity with
  `reducedObsTerm`, semigroup composition, ordered-tuple
  bridge, and zero- and one-environment specializations.
- `Papers.arxiv_2412_09137.evolveReducedSeq`,
  `Papers.arxiv_2412_09137.evolveReducedSeq_eq_conj`,
  `Papers.arxiv_2412_09137.evolveReducedSeq_add`,
  `Papers.arxiv_2412_09137.norm_evolveReducedSeq_le`: sequence-level evolution on `C_γ`
  bounded by `Real.exp (2 * γ)`.

## Source correspondence

Corresponds to Section 2 of V. I. Gerasimenko, *Towards kinetic equations of open systems of
active soft matter*, `arXiv:2412.09137` (`main.tex`, lines
422–463 and 498–507):
- Reduced observable cumulant expansion `\label{sdh}` (`main.tex:422-455`):
  `obsCumulant_liftEnvSubsetCLM`, `evolveReducedSector`, `evolveReducedSector_eq_sum_emb`,
  `evolveReducedSector_zero`, `evolveReducedSector_one`.
- Conjugation and `C_γ` weighted norm bound (`main.tex:498-507`): `evolveReducedSeq`,
  `evolveReducedSeq_eq_conj`, `evolveReducedSeq_zero`, `evolveReducedSeq_add`,
  `norm_evolveReducedSeq_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

/-! ### Alternating-Subset Identity and Reduced Observable Evolution -/

section DualClusterEvolution

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private lemma noncommProd_congr' {α R : Type*} [Monoid R] {s₁ s₂ : Finset α}
    {f g : α → R} (h₁ : s₁ = s₂) (h₂ : ∀ x ∈ s₂, f x = g x)
    (hc₁ : (s₁ : Set α).Pairwise (Function.onFun Commute f))
    (_hc₂ : (s₂ : Set α).Pairwise (Function.onFun Commute g)) :
    s₁.noncommProd f hc₁ = s₂.noncommProd g _hc₂ :=
  Finset.noncommProd_congr h₁ h₂ hc₁

private lemma mu_top_real_eq {α : Type*} [DecidableEq α] {U : Finset α} (P : Finpartition U) :
    (IncidenceAlgebra.mu ℤ P (⊤ : Finpartition U) : ℝ) =
      (-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ) := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have hP : P = ⊤ := Finpartition.ext_of_part fun _ hx ↦ (Finset.notMem_empty _ hx).elim
    subst hP; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
  · rw [IncidenceAlgebra.intCast_mu, IncidenceAlgebra.mu_top_finpartition hU P]

private lemma clm_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Finset ι) (T : ι → E →L[ℝ] F) (v : E) :
    (∑ i ∈ S, T i) v = ∑ i ∈ S, T i v :=
  map_sum (ContinuousLinearMap.apply ℝ F v) T S

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S T : E →L[ℝ] E) (v : E) : (S * T) v = S (T v) := rfl

private lemma eval_sum_bbm {X ι : Type*} [MeasurableSpace X] (S : Finset ι)
    (f : ι → BoundedBorelMap X ℝ) (x : X) : (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  simpa only [BoundedBorelMap.evalCLM_apply] using map_sum (BoundedBorelMap.evalCLM x) f S

/-- Updating an environment coordinate `i ∉ K` leaves `liftEnvSubsetCLM K b` unchanged. -/
theorem liftEnvSubsetCLM_update_outside {s : ℕ} (K : Finset (Fin s))
    (b : BoundedBorelMap (Config Ω #K) ℝ) {i : Fin s} (hi : i ∉ K) (x : Config Ω s) (v : Ω) :
    liftEnvSubsetCLM K b (x.1, Function.update x.2 i v) = liftEnvSubsetCLM K b x := by
  simp only [liftEnvSubsetCLM_apply, restrictEnv_apply]
  exact congrArg b (congrArg (Prod.mk x.1) (funext fun r ↦ Function.update_of_ne
    (fun hr : K.orderEmbOfFin rfl r = i ↦ hi (hr ▸ Finset.orderEmbOfFin_mem K rfl r)) v x.2))

private lemma obsBlockExp_liftEnv_of_notMem (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {s : ℕ}
    (K : Finset (Fin s)) (b : BoundedBorelMap (Config Ω #K) ℝ)
    {B : Finset (ClusterElem (Finset.univ \ K))} (hnone : none ∉ B) :
    obsBlockExp sys ε t K B (liftEnvSubsetCLM K b) = liftEnvSubsetCLM K b := by
  rw [obsBlockExp_def]
  refine exp_obsSubsetGenerator_apply_eq_self sys ε t _ _ (fun htr ↦ ?_) (fun i hi x v ↦ ?_)
  · rw [fst_decluster, decide_eq_true_eq] at htr; exact (hnone htr).elim
  · rcases (mem_snd_decluster K B).1 hi with ⟨hn, _⟩ | ⟨hiZ, _⟩
    · exact (hnone hn).elim
    · exact liftEnvSubsetCLM_update_outside K b (Finset.mem_sdiff.1 hiZ).2 x v

private lemma obsBlockCumulant_liftEnv_of_notMem (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    {s : ℕ} (K : Finset (Fin s)) (b : BoundedBorelMap (Config Ω #K) ℝ)
    {B : Finset (ClusterElem (Finset.univ \ K))} (hnone : none ∉ B) (hB : B.Nonempty) :
    obsBlockCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right B
      (liftEnvSubsetCLM K b) = if #B = 1 then liftEnvSubsetCLM K b else 0 := by
  rw [obsBlockCumulant_def, clm_sum_apply]
  have hterm : ∀ P_B : Finpartition B,
      (((-1 : ℝ) ^ (#P_B.parts - 1) * ((#P_B.parts - 1)! : ℝ)) •
        P_B.parts.noncommProd (obsBlockExp sys ε t K)
          (pairwise_commute_parts P_B (commute_obsBlockExp sys ε t disjoint_sdiff_self_right)))
        (liftEnvSubsetCLM K b) =
        IncidenceAlgebra.mu ℤ P_B (⊤ : Finpartition B) • liftEnvSubsetCLM K b := fun P_B ↦ by
    have hfix : (P_B.parts.noncommProd (obsBlockExp sys ε t K)
        (pairwise_commute_parts P_B (commute_obsBlockExp sys ε t disjoint_sdiff_self_right)))
        (liftEnvSubsetCLM K b) = liftEnvSubsetCLM K b :=
      Finset.noncommProd_induction P_B.parts (obsBlockExp sys ε t K) _
        (fun T ↦ T (liftEnvSubsetCLM K b) = liftEnvSubsetCLM K b)
        (fun _ _ h₁ h₂ ↦ by rw [clm_mul_apply, h₂, h₁]) rfl
        (fun C hC ↦ obsBlockExp_liftEnv_of_notMem sys ε t K b fun hn ↦ hnone (P_B.le hC hn))
    rw [smul_apply, hfix, ← mu_top_real_eq P_B, Int.cast_smul_eq_zsmul (R := ℝ)]
  simp_rw [hterm]
  rw [show (Finset.univ : Finset (Finpartition B)) = Finset.Icc ⊥ ⊤ by ext; simp,
    ← Finset.sum_smul, IncidenceAlgebra.sum_Icc_mu_left]
  by_cases h1 : #B = 1
  · simp [h1, (Finpartition.card_parts_eq_one_iff hB.ne_empty).1
      ((Finpartition.card_bot B).trans h1)]
  · have hbt : (⊥ : Finpartition B) ≠ ⊤ := fun heq ↦ h1 <| by
      have hc := congrArg (fun P : Finpartition B ↦ #P.parts) heq
      rwa [Finpartition.card_bot, Finpartition.parts_top hB.ne_empty, Finset.card_singleton] at hc
    simp [h1, hbt]

private lemma sum_alternating_powerset_univ {α E : Type*} [Fintype α]
    [AddCommGroup E] [Module ℝ E] (f : Finset α → E) :
    (∑ D : Finset α, ((-1 : ℝ) ^ (Fintype.card α - #D)) • ∑ C ∈ D.powerset, f C) =
      f Finset.univ := by
  classical
  have hite : ∀ D : Finset α, ((-1 : ℝ) ^ (Fintype.card α - #D)) • (∑ C ∈ D.powerset, f C) =
      ∑ C : Finset α, if C ⊆ D then ((-1 : ℝ) ^ (Fintype.card α - #D)) • f C else 0 := fun D ↦ by
    rw [Finset.smul_sum, ← Finset.sum_filter]; exact Finset.sum_congr (by ext C; simp) fun _ _ ↦ rfl
  simp_rw [hite]; rw [Finset.sum_comm]
  have hinner : ∀ C : Finset α,
      (∑ D : Finset α, if C ⊆ D then ((-1 : ℝ) ^ (Fintype.card α - #D)) • f C else 0) =
        if C = Finset.univ then f C else 0 := fun C ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_smul]
    have hbij : (∑ D ∈ Finset.univ.filter (fun D : Finset α ↦ C ⊆ D),
        (-1 : ℝ) ^ (Fintype.card α - #D)) = ∑ S ∈ (Finset.univ \ C).powerset, (-1 : ℝ) ^ #S :=
      Finset.sum_nbij' (fun D ↦ Finset.univ \ D) (fun S ↦ Finset.univ \ S)
        (fun _ hD ↦ Finset.mem_powerset.2
          (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.mem_filter.1 hD).2))
        (fun S hS ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a haC ↦ Finset.mem_sdiff.2
          ⟨Finset.mem_univ a, fun haS ↦ (Finset.mem_sdiff.1 (Finset.mem_powerset.1 hS haS)).2 haC⟩⟩)
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) fun _ _ ↦ by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hpow : (∑ S ∈ (Finset.univ \ C).powerset, (-1 : ℝ) ^ #S) =
        if Finset.univ \ C = ∅ then 1 else 0 := by
      simpa [Int.cast_sum, apply_ite (Int.cast (R := ℝ))] using congrArg (Int.cast (R := ℝ))
        (Finset.sum_powerset_neg_one_pow_card (x := Finset.univ \ C))
    have hiff : Finset.univ \ C = ∅ ↔ C = Finset.univ := Finset.sdiff_eq_empty_iff_subset.trans
      ⟨Finset.Subset.antisymm (Finset.subset_univ C), fun h ↦ h ▸ Finset.Subset.rfl⟩
    rw [hbij, hpow]; split_ifs with h₁ h₂ h₂ <;> simp_all
  simp [hinner]

/-- Fundamental alternating-subset identity evaluating `obsCumulant` on any lifted observable
`liftEnvSubsetCLM K b` (`main.tex:432-437`). -/
theorem obsCumulant_liftEnvSubsetCLM (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {s : ℕ}
    (K : Finset (Fin s)) (b : BoundedBorelMap (Config Ω #K) ℝ) :
    obsCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right (liftEnvSubsetCLM K b) =
      ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin s) ↦ K ⊆ M),
        ((-1 : ℝ) ^ (s - #M)) •
          NormedSpace.exp (t • obsSubsetGenerator sys ε true M) (liftEnvSubsetCLM K b) := by
  let Z : Finset (Fin s) := Finset.univ \ K; let v := liftEnvSubsetCLM K b
  let A := obsBlockCumulant sys ε t K Z disjoint_sdiff_self_right
  let hcA := commute_obsBlockCumulant sys ε t (K := K) (Z := Z) disjoint_sdiff_self_right
  let U : Finset ↥Z → Finset (ClusterElem Z) := fun D ↦ insert none (D.image some)
  have hU_ne : ∀ D : Finset ↥Z, (U D).Nonempty := fun _ ↦ ⟨none, Finset.mem_insert_self _ _⟩
  have hU_univ : U Finset.univ = (Finset.univ : Finset (ClusterElem Z)) := by
    ext o; cases o <;> simp [U]
  have hU_decluster : ∀ D : Finset ↥Z,
      decluster K (U D) = (true, K ∪ D.image Subtype.val) := fun D ↦ by
    ext1; · simp [U]
    · ext i; rw [mem_snd_decluster]
      simp only [U, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
        false_or, true_or, true_and, Finset.mem_union, Subtype.exists]
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨_, z, hzZ, hzD, heq⟩)
        · exact Or.inl h
        · exact Or.inr ⟨z, hzZ, hzD, congrArg Subtype.val heq⟩
      · rintro (h | ⟨a, haZ, haD, rfl⟩); exacts [Or.inl h, Or.inr ⟨haZ, a, haZ, haD, rfl⟩]
  have hcexd_D : ∀ D : Finset ↥Z,
      obsBlockExp sys ε t K (U D) v = ∑ C ∈ D.powerset, A (U C) v := fun D ↦ by
    have hnone_mem : (none : ClusterElem Z) ∈ U D := Finset.mem_insert_self _ _
    rw [obsBlockExp_eq_sum_obsBlockCumulant sys ε t K Z disjoint_sdiff_self_right (hU_ne D),
      clm_sum_apply]
    let singPred : Finpartition (U D) → Prop := fun P ↦ ∀ B ∈ P.parts.erase (P.part none), #B = 1
    classical
    have hUC_part : ∀ P : Finpartition (U D),
        U (D.filter fun z ↦ (some z : ClusterElem Z) ∈ P.part none) = P.part none := fun P ↦ by
      ext o; cases o with
      | none => exact iff_of_true (Finset.mem_insert_self _ _) (P.mem_part hnone_mem)
      | some z =>
        simp only [U, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
          exists_eq_right, false_or, Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun hzP ↦ ⟨by simpa [U] using P.part_subset none hzP, hzP⟩⟩
    have hsplit : ∀ P : Finpartition (U D),
        (P.parts.noncommProd A (pairwise_commute_parts P hcA)) v = A (P.part none)
          (((P.parts.erase (P.part none)).noncommProd A ((pairwise_commute_parts P hcA).mono
            (Finset.coe_subset.2 (Finset.erase_subset _ _)))) v) := fun P ↦ by
      have hins : P.parts = insert (P.part none) (P.parts.erase (P.part none)) :=
        (Finset.insert_erase (P.part_mem.2 hnone_mem)).symm
      rw [noncommProd_congr' hins (fun _ _ ↦ rfl) _
          (by rw [← hins]; exact pairwise_commute_parts P hcA),
        Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase _ _), clm_mul_apply]
    have hkill : ∀ P : Finpartition (U D), ¬ singPred P →
        (P.parts.noncommProd A (pairwise_commute_parts P hcA)) v = 0 := fun P hnot ↦ by
      dsimp only [singPred] at hnot; push Not at hnot; obtain ⟨B₀, hB₀_er, hB₀_card⟩ := hnot
      have hnB₀ : none ∉ B₀ := fun hn ↦ (Finset.mem_erase.1 hB₀_er).1
        (P.part_eq_of_mem (Finset.mem_of_mem_erase hB₀_er) hn).symm
      have hB₀_zero : A B₀ v = 0 := by
        simpa [A, Z, v, hB₀_card] using obsBlockCumulant_liftEnv_of_notMem sys ε t K b hnB₀
          (P.nonempty_of_mem_parts (Finset.mem_of_mem_erase hB₀_er))
      rw [hsplit P, ← Finset.noncommProd_erase_mul (P.parts.erase (P.part none)) hB₀_er A _,
        clm_mul_apply, hB₀_zero, map_zero, map_zero]
    have hkeep : ∀ P : Finpartition (U D), singPred P →
        (P.parts.noncommProd A (pairwise_commute_parts P hcA)) v = A (P.part none) v :=
      fun P hP ↦ by
      rw [hsplit P]; refine congrArg (A (P.part none)) (Finset.noncommProd_induction _ A _
        (fun T ↦ T v = v) (fun _ _ h₁ h₂ ↦ by rw [clm_mul_apply, h₂, h₁]) rfl fun B hB ↦ ?_)
      have hn : none ∉ B := fun hnB ↦
        (Finset.mem_erase.1 hB).1 (P.part_eq_of_mem (Finset.mem_of_mem_erase hB) hnB).symm
      simpa [A, Z, v, hP B hB] using obsBlockCumulant_liftEnv_of_notMem sys ε t K b hn
        (P.nonempty_of_mem_parts (Finset.mem_of_mem_erase hB))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ singPred,
      Finset.sum_eq_zero fun P hP ↦ hkill P (Finset.mem_filter.1 hP).2, add_zero]
    have hUC_sub : ∀ C : Finset ↥Z, C ⊆ D → U C ⊆ U D := fun _ hCD ↦
      Finset.insert_subset_insert none (Finset.image_subset_image hCD)
    let mkPart (C : Finset ↥Z) (hCD : C ⊆ D) : Finpartition (U D) :=
      Finpartition.disjUnionCompl (hUC_sub C hCD) ⊤ ⊥
    have hmk_none : ∀ (C : Finset ↥Z) (hCD : C ⊆ D), (mkPart C hCD).part none = U C := fun C hCD ↦
      (Finpartition.part_disjUnionCompl_of_mem (hUC_sub C hCD) ⊤ ⊥
        (Finset.mem_insert_self _ _)).trans (Finpartition.part_top (Finset.mem_insert_self _ _))
    refine Finset.sum_nbij' (fun P ↦ D.filter fun z ↦ (some z : ClusterElem Z) ∈ P.part none)
      (fun C ↦ if hCD : C ⊆ D then mkPart C hCD else ⊥)
      (fun _ _ ↦ Finset.mem_powerset.2 (Finset.filter_subset _ D))
      (fun C hC ↦ by
        have hCD : C ⊆ D := Finset.mem_powerset.1 hC
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; simp only [hCD, ↓reduceDIte]
        intro B hB
        have hparts_mk : (mkPart C hCD).parts = {U C} ∪ (⊥ : Finpartition (U D \ U C)).parts := by
          rw [Finpartition.parts_disjUnionCompl, Finpartition.parts_top (hU_ne C).ne_empty]
        have hBer := Finset.mem_erase.1 hB; rw [hmk_none C hCD] at hBer
        rcases Finset.mem_union.1 (hparts_mk ▸ hBer.2) with hBU | hBbot
        · exact (hBer.1 (Finset.mem_singleton.1 hBU)).elim
        · obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.1 hBbot; exact Finset.card_singleton x)
      (fun P hP ↦ by
        have hPsing : singPred P := (Finset.mem_filter.1 hP).2
        let C := D.filter fun z ↦ (some z : ClusterElem Z) ∈ P.part none
        have hCD : C ⊆ D := Finset.filter_subset _ D; simp only [C, hCD, ↓reduceDIte]
        refine Finpartition.ext_of_part fun x hx ↦ ?_
        by_cases hxN : x ∈ U C
        · rw [Finpartition.part_disjUnionCompl_of_mem (hUC_sub C hCD) ⊤ ⊥ hxN,
            Finpartition.part_top hxN, hUC_part P]
          exact ((P.mem_part_iff_part_eq_part hx hnone_mem).1 (hUC_part P ▸ hxN)).symm
        · rw [Finpartition.part_disjUnionCompl_of_notMem (hUC_sub C hCD) ⊤ ⊥ hx hxN,
            Finpartition.part_bot (Finset.mem_sdiff.2 ⟨hx, hxN⟩)]
          obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (hPsing (P.part x) (Finset.mem_erase.2
            ⟨fun heq ↦ hxN ((hUC_part P).symm ▸ heq ▸ P.mem_part hx), P.part_mem.2 hx⟩))
          exact (hy.trans (congrArg singleton
            (Finset.mem_singleton.1 (hy ▸ P.mem_part hx)).symm)).symm)
      (fun C hC ↦ by
        have hCD : C ⊆ D := Finset.mem_powerset.1 hC
        simp only [hCD, ↓reduceDIte]; rw [hmk_none C hCD]; ext z
        simp only [U, Finset.mem_filter, Finset.mem_insert, reduceCtorEq, Finset.mem_image,
          Option.some.injEq, exists_eq_right, false_or]
        exact ⟨fun h ↦ h.2, fun hz ↦ ⟨hCD hz, hz⟩⟩)
      (fun P hP ↦ by rw [hkeep P (Finset.mem_filter.1 hP).2, hUC_part P])
  have hinv := sum_alternating_powerset_univ (fun C : Finset ↥Z ↦ A (U C) v)
  simp_rw [← hcexd_D] at hinv
  have hA_top : A (U Finset.univ) v =
      obsCumulant sys ε t K Z disjoint_sdiff_self_right v := by
    dsimp only [A]; rw [hU_univ, obsCumulant_def, ← obsBlockCumulant_def]
  rw [← hA_top, ← hinv]
  refine Finset.sum_nbij' (fun D ↦ K ∪ D.image Subtype.val)
    (fun M ↦ Finset.univ.filter fun z : ↥Z ↦ z.1 ∈ M)
    (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun D _ ↦ by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Subtype.exists]
      refine ⟨?_, fun hzD ↦ Or.inr ⟨z.1, z.2, hzD, rfl⟩⟩
      rintro (hzK | ⟨a, haZ, haD, hav⟩)
      · exact ((Finset.mem_sdiff.1 z.2).2 hzK).elim
      · exact (Subtype.ext hav : (⟨a, haZ⟩ : ↥Z) = z) ▸ haD)
    (fun M hM ↦ by
      have hKM : K ⊆ M := (Finset.mem_filter.1 hM).2; ext i
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Subtype.exists]
      refine ⟨fun h ↦ h.elim (fun hiK ↦ hKM hiK) fun ⟨_, _, hiM, heq⟩ ↦ heq ▸ hiM, fun hiM ↦ ?_⟩
      by_cases hiK : i ∈ K
      · exact Or.inl hiK
      · exact Or.inr ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiK⟩, hiM, rfl⟩)
    fun D _ ↦ ?_
  have hdisj_KD : Disjoint K (D.image Subtype.val) := Finset.disjoint_left.2 fun i hiK himg ↦ by
    rcases Finset.mem_image.1 himg with ⟨z, _, rfl⟩; exact (Finset.mem_sdiff.1 z.2).2 hiK
  have hcard_M : #(K ∪ D.image Subtype.val) = #K + #D := by
    rw [Finset.card_union_of_disjoint hdisj_KD,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hcard_Z : Fintype.card ↥Z = s - #K := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have := D.card_le_univ; have := K.card_le_univ.trans_eq (Fintype.card_fin s)
  rw [show Fintype.card ↥Z - #D = s - #(K ∪ D.image Subtype.val) by omega, obsBlockExp_def,
    hU_decluster D]

private lemma clm_intertwine_exp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (L : E₁ →L[ℝ] E₂) (A : E₁ →L[ℝ] E₁) (B : E₂ →L[ℝ] E₂)
    (h : ∀ g : E₁, B (L g) = L (A g)) (t : ℝ) (g : E₁) :
    NormedSpace.exp (t • B) (L g) = L (NormedSpace.exp (t • A) g) := by
  have hpow : ∀ k : ℕ, (((t • B) ^ k) (L g)) = L (((t • A) ^ k) g) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', clm_mul_apply, clm_mul_apply, smul_apply, smul_apply, ih,
        map_smul, h]
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).mapL
    (ContinuousLinearMap.apply ℝ E₂ (L g))).unique
      (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
        (ContinuousLinearMap.apply ℝ E₁ g)).mapL L |>.congr_fun fun k ↦ ?_)
  change (k !⁻¹ : ℝ) • (((t • B) ^ k) (L g)) = L ((k !⁻¹ : ℝ) • (((t • A) ^ k) g))
  rw [map_smul, hpow k]

private lemma obsSubsetGenerator_liftEnvSubsetCLM (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    {s : ℕ} (M : Finset (Fin s)) (g : BoundedBorelMap (Config Ω #M) ℝ) :
    obsSubsetGenerator sys ε true M (liftEnvSubsetCLM M g) =
      liftEnvSubsetCLM M (obsSubsetGenerator (n := #M) sys ε true Finset.univ g) := by
  let e : Fin #M ↪ Fin s := (M.orderEmbOfFin rfl).toEmbedding
  have heM : Finset.univ.map e = M := Finset.map_orderEmbOfFin_univ M rfl
  have hsum_map : ∀ (u : Finset (Fin #M)) (S : Finset (Fin s)), u.map e = S →
      ∀ f : Fin s → ℝ, (∑ i ∈ S, f i) = ∑ r ∈ u, f (e r) := by
    rintro u _ rfl f; exact Finset.sum_map u e f
  have hsum_M := hsum_map Finset.univ M heM
  have hsum_er : ∀ (r₁ : Fin #M) (f : Fin s → ℝ),
      (∑ i₂ ∈ M.erase (e r₁), f i₂) = ∑ r₂ ∈ Finset.univ.erase r₁, f (e r₂) :=
    fun r₁ ↦ hsum_map (Finset.univ.erase r₁) (M.erase (e r₁))
      (by ext j; simp [← Finset.ext_iff.1 heM])
  have hupd : ∀ (r : Fin #M) (x : Config Ω s) (v : Ω),
      (fun i ↦ Function.update x.2 (e r) v (M.orderEmbOfFin rfl i)) =
        Function.update (fun i ↦ x.2 (M.orderEmbOfFin rfl i)) r v := fun r x v ↦ by
    ext r'; change Function.update x.2 (e r) v (e r') = Function.update (fun i ↦ x.2 (e i)) r v r'
    by_cases hrr' : r' = r
    · subst hrr'; simp
    · simp [Function.update_of_ne hrr', Function.update_of_ne (e.injective.ne hrr')]
  ext x; simp only [obsSubsetGenerator_def, ↓reduceIte, add_apply, smul_apply, clm_sum_apply,
    BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply, smul_eq_mul, eval_sum_bbm,
    obsTracerOp_apply, obsIntOp_apply, obsEnv1Op_apply, obsEnv2Op_apply, liftEnvSubsetCLM_apply]
  rw [hsum_M, hsum_M, hsum_M]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · simp [restrictEnv_apply]
  · exact congrArg (ε * ·) (Finset.sum_congr rfl fun r _ ↦ by simp only [restrictEnv_apply, e]; rfl)
  · exact Finset.sum_congr rfl fun r _ ↦ by simp only [restrictEnv_apply, hupd]; rfl
  · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; rw [hsum_er r₁]
    exact Finset.sum_congr rfl fun r₂ _ ↦ by simp only [restrictEnv_apply, hupd]; rfl

private lemma exp_obsSubsetGenerator_liftEnvSubsetCLM (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    {s : ℕ} (M : Finset (Fin s)) (g : BoundedBorelMap (Config Ω #M) ℝ) :
    NormedSpace.exp (t • obsSubsetGenerator (n := s) sys ε true M) (liftEnvSubsetCLM M g) =
      liftEnvSubsetCLM M
        (NormedSpace.exp (t • obsSubsetGenerator (n := #M) sys ε true Finset.univ) g) :=
  clm_intertwine_exp (liftEnvSubsetCLM (Ω := Ω) M)
    (obsSubsetGenerator (n := #M) sys ε true Finset.univ)
    (obsSubsetGenerator (n := s) sys ε true M) (obsSubsetGenerator_liftEnvSubsetCLM sys ε M) t g

private lemma liftEnvSubsetCLM_unreducedObsTerm (B₀ : ∀ n, ObservableSector Ω n) {s : ℕ}
    (M : Finset (Fin s)) :
    liftEnvSubsetCLM M (unreducedObsTerm B₀ #M).1 =
      ∑ K ∈ M.powerset, liftEnvSubsetCLM K (B₀ #K).1 := by
  ext x; rw [liftEnvSubsetCLM_apply, unreducedObsTerm_apply, eval_sum_bbm]
  let emb := (M.orderEmbOfFin rfl).toEmbedding
  refine Finset.sum_nbij' (fun L ↦ L.map emb) (fun K ↦ K.preimage emb emb.injective.injOn)
    (fun L _ ↦ Finset.mem_powerset.2 fun a ha ↦ by
      rcases Finset.mem_map.1 ha with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem M rfl i)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp)
    (fun K hK ↦ by
      ext a; simp only [Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun ⟨i, hi, hia⟩ ↦ hia ▸ hi, fun ha ↦ ?_⟩
      have haM : a ∈ Finset.univ.map emb := by
        simpa [emb, Finset.map_orderEmbOfFin_univ] using Finset.mem_powerset.1 hK ha
      rcases Finset.mem_map.1 haM with ⟨i, _, rfl⟩; exact ⟨i, ha, rfl⟩)
    fun L _ ↦ ?_
  rw [liftEnvSubsetCLM_apply]
  let eL : Fin #L ↪ Fin s := (L.orderEmbOfFin rfl).toEmbedding.trans emb
  have heL : Finset.univ.map eL = L.map emb := by
    rw [← Finset.map_map, Finset.map_orderEmbOfFin_univ]
  have hcard : #(L.map emb) = #L := Finset.card_map emb
  rw [show restrictEnv L (restrictEnv M x) = (x.1, fun i ↦ x.2 (eL i)) by
      simp [restrictEnv_apply, eL, emb],
    (B₀ #L).isEnvSymmetric.eval_emb_eq_cast_restrictEnv eL heL hcard x,
    (by intro m k hk y; subst hk; rfl :
      ∀ {m k : ℕ} (hk : k = m) (y : Config Ω k), (B₀ m).1 (hk ▸ y) = (B₀ k).1 y) hcard]

private lemma sum_obsCumulant_eq_reduced_evolve (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) :
    (∑ K : Finset (Fin s), obsCumulant sys ε t K (Finset.univ \ K)
        disjoint_sdiff_self_right (liftEnvSubsetCLM K (B₀ #K).1)) =
      (reducedObsTerm (fun m ↦
        evolveObservableSector sys.toManyBody ε m t (unreducedObsTerm B₀ m)) s).1 := by
  rw [Finset.sum_congr rfl fun K _ ↦ obsCumulant_liftEnvSubsetCLM sys ε t K (B₀ #K).1]
  have hswap : (∑ K : Finset (Fin s),
        ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin s) ↦ K ⊆ M),
          ((-1 : ℝ) ^ (s - #M)) •
            NormedSpace.exp (t • obsSubsetGenerator sys ε true M) (liftEnvSubsetCLM K (B₀ #K).1)) =
      ∑ M : Finset (Fin s), ∑ K ∈ M.powerset,
        ((-1 : ℝ) ^ (s - #M)) •
          NormedSpace.exp (t • obsSubsetGenerator sys ε true M)
            (liftEnvSubsetCLM K (B₀ #K).1) := by
    trans ∑ K : Finset (Fin s), ∑ M : Finset (Fin s), if K ⊆ M then ((-1 : ℝ) ^ (s - #M)) •
      NormedSpace.exp (t • obsSubsetGenerator sys ε true M) (liftEnvSubsetCLM K (B₀ #K).1) else 0
    · exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_filter _ _
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext K; simp) fun _ _ ↦ rfl
  rw [hswap]; ext x; rw [reducedObsTerm_apply, eval_sum_bbm]
  simp only [eval_sum_bbm, BoundedBorelMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun M _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
  rw [← eval_sum_bbm, ← map_sum, ← liftEnvSubsetCLM_unreducedObsTerm B₀ M,
    exp_obsSubsetGenerator_liftEnvSubsetCLM sys ε t M, ← coe_evolveObservableSector_twoBody,
    liftEnvSubsetCLM_apply]

/-- Sector `s` of the evolved reduced observable sequence `B(t)` given by the cumulant expansion
(`\label{sdh}`, `main.tex:422-429`). -/
def evolveReducedSector (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) : ObservableSector Ω s :=
  ⟨∑ K : Finset (Fin s), obsCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right
    (liftEnvSubsetCLM K (B₀ #K).1), by
    rw [sum_obsCumulant_eq_reduced_evolve]; exact (reducedObsTerm _ s).2⟩

@[simp] theorem coe_evolveReducedSector (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) :
    (evolveReducedSector sys ε t B₀ s).1 = ∑ K : Finset (Fin s),
      obsCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right
        (liftEnvSubsetCLM K (B₀ #K).1) := by
  unfold evolveReducedSector; rfl

/-- Conjugation identity expressing `evolveReducedSector` as `reducedObsTerm` applied to the
Liouville evolution of `unreducedObsTerm B₀`. -/
theorem evolveReducedSector_eq_reducedObsTerm (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) :
    evolveReducedSector sys ε t B₀ s = reducedObsTerm (fun m ↦
      evolveObservableSector sys.toManyBody ε m t (unreducedObsTerm B₀ m)) s :=
  Subtype.ext (sum_obsCumulant_eq_reduced_evolve sys ε t B₀ s)

@[simp] theorem unreducedObsTerm_evolveReducedSector (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) :
    unreducedObsTerm (evolveReducedSector sys ε t B₀) s =
      evolveObservableSector sys.toManyBody ε s t (unreducedObsTerm B₀ s) := by
  rw [funext (evolveReducedSector_eq_reducedObsTerm sys ε t B₀), unreducedObsTerm_reducedObsTerm]

@[simp] theorem evolveReducedSector_zero_time (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) :
    evolveReducedSector sys ε 0 B₀ s = B₀ s := by
  rw [evolveReducedSector_eq_reducedObsTerm,
    show (fun m ↦ evolveObservableSector sys.toManyBody ε m 0 (unreducedObsTerm B₀ m)) =
      unreducedObsTerm B₀ from funext fun m ↦ evolveObservableSector_zero _ ε m _,
    reducedObsTerm_unreducedObsTerm]

/-- One-parameter semigroup composition law for `evolveReducedSector`. -/
theorem evolveReducedSector_add (sys : TwoBodyOpenSystem Ω μ) (ε t₁ t₂ : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) :
    evolveReducedSector sys ε (t₁ + t₂) B₀ s =
      evolveReducedSector sys ε t₁ (evolveReducedSector sys ε t₂ B₀) s := by
  rw [evolveReducedSector_eq_reducedObsTerm, evolveReducedSector_eq_reducedObsTerm]
  congr 1; ext1 m; rw [unreducedObsTerm_evolveReducedSector, evolveObservableSector_add_apply]

private lemma card_emb_fiber_local {n s : ℕ} (J : Finset (Fin s)) (hJ : #J = n) :
    #{e : Fin n ↪ Fin s | Finset.univ.map e = J} = n ! := by
  let embOfPerm : Equiv.Perm (Fin n) → {e : Fin n ↪ Fin s // Finset.univ.map e = J} := fun σ ↦
    ⟨σ.toEmbedding.trans (J.orderEmbOfFin hJ).toEmbedding, by
      rw [← Finset.map_map, Finset.univ_map_equiv_to_embedding, Finset.map_orderEmbOfFin_univ]⟩
  have hinj : Function.Injective embOfPerm := fun σ₁ σ₂ h ↦ Equiv.ext fun i ↦
    (J.orderEmbOfFin hJ).injective (DFunLike.congr_fun (Subtype.ext_iff.1 h) i)
  have hsurj : Function.Surjective embOfPerm := by
    rintro ⟨e, he⟩
    let u : Fin n → J := fun i ↦
      ⟨e i, (Finset.ext_iff.1 he (e i)).1 (Finset.mem_map_of_mem e (Finset.mem_univ i))⟩
    have hu_bij : Function.Bijective u := (Fintype.bijective_iff_injective_and_card u).2
      ⟨fun _ _ hij ↦ e.injective (Subtype.ext_iff.1 hij), by simp [hJ]⟩
    refine ⟨(Equiv.ofBijective u hu_bij).trans (J.orderIsoOfFin hJ).toEquiv.symm,
      Subtype.ext (Function.Embedding.ext fun i ↦ ?_)⟩
    change ((J.orderIsoOfFin hJ) ((J.orderIsoOfFin hJ).toEquiv.symm
      (Equiv.ofBijective u hu_bij i))).1 = e i
    simp [u]
  have hcard := Fintype.card_of_bijective ⟨hinj, hsurj⟩
  rwa [Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype, eq_comm] at hcard

/-- Bridge between the subset definition `evolveReducedSector` and the printed ordered-tuple
expansion `\label{sdh}` (`main.tex:422-429`). -/
theorem evolveReducedSector_eq_sum_emb (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) (x : Config Ω s) :
    (evolveReducedSector sys ε t B₀ s).1 x =
      ∑ n ∈ Finset.range (s + 1), (1 / (n ! : ℝ)) *
        ∑ e : Fin n ↪ Fin s,
          obsCumulant sys ε t (Finset.univ \ Finset.univ.map e) (Finset.univ.map e)
            disjoint_sdiff_self_left
            (liftEnvSubsetCLM (Finset.univ \ Finset.univ.map e)
              (B₀ #(Finset.univ \ Finset.univ.map e)).1) x := by
  let g : Finset (Fin s) → ℝ := fun J ↦
    obsCumulant sys ε t (Finset.univ \ J) J disjoint_sdiff_self_left
      (liftEnvSubsetCLM (Finset.univ \ J) (B₀ #(Finset.univ \ J)).1) x
  have hinner : ∀ n ∈ Finset.range (s + 1),
      (1 / (n ! : ℝ)) * (∑ e : Fin n ↪ Fin s, g (Finset.univ.map e)) =
        ∑ J ∈ (Finset.univ : Finset (Fin s)).powersetCard n, g J := fun n _ ↦ by
    have hfib : (∑ e : Fin n ↪ Fin s, g (Finset.univ.map e)) =
        ∑ J ∈ (Finset.univ : Finset (Fin s)).powersetCard n,
          ∑ e ∈ Finset.univ.filter (fun e : Fin n ↪ Fin s ↦ Finset.univ.map e = J),
            g (Finset.univ.map e) :=
      (Finset.sum_fiberwise_of_maps_to (fun e _ ↦ Finset.mem_powersetCard.2
        ⟨Finset.subset_univ _, by simp⟩) _).symm
    rw [hfib, Finset.mul_sum]; refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [Finset.sum_congr rfl (fun e he ↦ by rw [(Finset.mem_filter.1 he).2]), Finset.sum_const,
      card_emb_fiber_local J (Finset.mem_powersetCard.1 hJ).2, nsmul_eq_mul]
    have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    field_simp [hfact]
  rw [Finset.sum_congr rfl hinner]
  have hpow : (∑ n ∈ Finset.range (s + 1),
      ∑ J ∈ (Finset.univ : Finset (Fin s)).powersetCard n, g J) = ∑ J : Finset (Fin s), g J := by
    trans ∑ n ∈ Finset.range (s + 1),
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin s) ↦ #J = n), g J
    · exact Finset.sum_congr rfl fun n _ ↦
        Finset.sum_congr (by ext J; simp [Finset.mem_powersetCard]) fun _ _ ↦ rfl
    · exact Finset.sum_fiberwise_of_maps_to (fun J _ ↦ Finset.mem_range.2
        (Nat.lt_succ_iff.2 (J.card_le_univ.trans_eq (Fintype.card_fin s)))) _
  rw [hpow, coe_evolveReducedSector, eval_sum_bbm]
  refine Finset.sum_nbij' (fun K ↦ Finset.univ \ K) (fun J ↦ Finset.univ \ J)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) fun K _ ↦ ?_
  exact (by rintro _ _ rfl; rfl :
    ∀ (K' : Finset (Fin s)) (hdisj : Disjoint K' (Finset.univ \ K)), K' = K →
      obsCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right
        (liftEnvSubsetCLM K (B₀ #K).1) x =
      obsCumulant sys ε t K' (Finset.univ \ K) hdisj (liftEnvSubsetCLM K' (B₀ #K').1) x)
    (Finset.univ \ (Finset.univ \ K)) disjoint_sdiff_self_left (by ext i; simp)

private lemma liftEnvSubsetCLM_univ (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) :
    liftEnvSubsetCLM (Finset.univ : Finset (Fin s))
      (B₀ #(Finset.univ : Finset (Fin s))).1 = (B₀ s).1 := by
  have hs : #(Finset.univ : Finset (Fin s)) = s := by simp
  ext x; rw [liftEnvSubsetCLM_apply, (by intro m hm y; subst hm; rfl :
    ∀ {m : ℕ} (hm : m = s) (y : Config Ω m), (B₀ m).1 y = (B₀ s).1 (hm ▸ y)) hs]
  exact (B₀ s).isEnvSymmetric.restrictEnv_univ hs x

/-- Zero-environment sector expansion `B_{1+0}(t) = \mathfrak{A}_1(t, {◇}) B_{1+0}^0`
(`main.tex:450`). -/
theorem evolveReducedSector_zero (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) :
    (evolveReducedSector sys ε t B₀ 0).1 =
      obsCumulant (m := 0) sys ε t ∅ ∅ (Finset.disjoint_empty_right ∅) (B₀ 0).1 := by
  rw [coe_evolveReducedSector, show (Finset.univ : Finset (Finset (Fin 0))) = {Finset.univ} by
      ext K; simp [Finset.eq_empty_of_forall_notMem fun i : Fin 0 ↦ Fin.elim0 i],
    Finset.sum_singleton]
  exact (by rintro _ _ _ _ rfl rfl rfl; rfl : ∀ (K Z : Finset (Fin 0)) (hKZ : Disjoint K Z)
    (g : BoundedBorelMap (Config Ω 0) ℝ), K = ∅ → Z = ∅ → g = (B₀ 0).1 →
      obsCumulant sys ε t K Z hKZ g =
        obsCumulant (m := 0) sys ε t ∅ ∅ (Finset.disjoint_empty_right ∅) (B₀ 0).1)
    Finset.univ (Finset.univ \ Finset.univ) disjoint_sdiff_self_right _
    (by ext i; exact Fin.elim0 i) (Finset.sdiff_self _) (liftEnvSubsetCLM_univ B₀ 0)

/-- One-environment sector expansion
`B_{1+1}(t) = \mathfrak{A}_1(t, {◇, 1}) B_{1+1}^0 + \mathfrak{A}_2(t, ◇, 1) B_{1+0}^0`
(`main.tex:451-452`). -/
theorem evolveReducedSector_one (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) :
    (evolveReducedSector sys ε t B₀ 1).1 =
      obsCumulant (m := 1) sys ε t Finset.univ ∅
        (Finset.disjoint_empty_right Finset.univ) (B₀ 1).1 +
      obsCumulant (m := 1) sys ε t ∅ Finset.univ
        (Finset.disjoint_empty_left Finset.univ) (liftEnvSubsetCLM ∅ (B₀ 0).1) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {Finset.univ, ∅} := by
    ext K; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ K <;> [left; right] <;> (ext i; rw [Fin.eq_zero i]; simp [h0])
  rw [coe_evolveReducedSector, huniv,
    Finset.sum_pair (Finset.Nonempty.ne_empty ⟨0, Finset.mem_univ 0⟩)]
  exact (by rintro _ _ _ _ _ _ rfl rfl rfl rfl; rfl :
    ∀ (K₁ Z₁ Z₂ : Finset (Fin 1)) (h₁ : Disjoint K₁ Z₁) (h₂ : Disjoint ∅ Z₂)
      (g₁ : BoundedBorelMap (Config Ω 1) ℝ),
      K₁ = Finset.univ → Z₁ = ∅ → Z₂ = Finset.univ → g₁ = (B₀ 1).1 →
      obsCumulant sys ε t K₁ Z₁ h₁ g₁ +
        obsCumulant sys ε t ∅ Z₂ h₂ (liftEnvSubsetCLM ∅ (B₀ 0).1) = _)
    Finset.univ (Finset.univ \ Finset.univ) (Finset.univ \ ∅) disjoint_sdiff_self_right
    disjoint_sdiff_self_right _ rfl (Finset.sdiff_self _) Finset.sdiff_empty
    (liftEnvSubsetCLM_univ B₀ 1)

private lemma evolveReducedSector_eq_conj_term {γ : ℝ} {hγ : 0 < γ}
    (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0) (B₀ : ObservableSeq Ω γ hγ) :
    evolveReducedSector sys ε (t : ℝ) B₀.term =
      (toReducedObservable
        (observableSemigroup sys.toManyBody hε t (fromReducedObservable B₀))).term := by
  ext1 s; rw [toReducedObservable_term, evolveReducedSector_eq_reducedObsTerm]
  congr 1; ext1 m; rw [observableSemigroup_term, fromReducedObservable_term]

/-- Sequence-level evolution operator on `ObservableSeq Ω γ hγ` (`C_γ`) for reduced observables
when `0 < γ` and `0 ≤ ε`. -/
def evolveReducedSeq {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℝ≥0) : ObservableSeq Ω γ hγ →ₗ[ℝ] ObservableSeq Ω γ hγ where
  toFun B₀ :=
    { term := evolveReducedSector sys ε (t : ℝ) B₀.term
      bddAbove := by
        rw [evolveReducedSector_eq_conj_term sys hε t B₀]
        exact (toReducedObservable
          (observableSemigroup sys.toManyBody hε t (fromReducedObservable B₀))).bddAbove }
  map_add' B₁ B₂ := ObservableSeq.ext fun s ↦ Subtype.ext <| by
    simp only [coe_evolveReducedSector, ObservableSeq.add_term, Submodule.coe_add, map_add,
      Finset.sum_add_distrib]
  map_smul' r B₀ := ObservableSeq.ext fun s ↦ Subtype.ext <| by
    simp only [coe_evolveReducedSector, ObservableSeq.smul_term, RingHom.id_apply,
      Submodule.coe_smul, map_smul, Finset.smul_sum]

@[simp] theorem evolveReducedSeq_term {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0) (B₀ : ObservableSeq Ω γ hγ) (s : ℕ) :
    (evolveReducedSeq sys hε t B₀).term s = evolveReducedSector sys ε (t : ℝ) B₀.term s := by
  unfold evolveReducedSeq; rfl

/-- Conjugation of `observableSemigroup` on `C_γ` by `toReducedObservable` and
`fromReducedObservable`. -/
theorem evolveReducedSeq_eq_conj {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0) (B₀ : ObservableSeq Ω γ hγ) :
    evolveReducedSeq sys hε t B₀ =
      toReducedObservable
        (observableSemigroup sys.toManyBody hε t (fromReducedObservable B₀)) :=
  ObservableSeq.ext fun s ↦ by
    rw [evolveReducedSeq_term, congrFun (evolveReducedSector_eq_conj_term sys hε t B₀) s]

@[simp] theorem evolveReducedSeq_zero {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    evolveReducedSeq (γ := γ) (hγ := hγ) sys hε 0 = LinearMap.id := by
  ext1 B₀; rw [evolveReducedSeq_eq_conj, observableSemigroup_zero, LinearMap.id_apply,
    toReducedObservable_fromReducedObservable, LinearMap.id_apply]

/-- Semigroup composition law for `evolveReducedSeq` on `ObservableSeq Ω γ hγ`. -/
theorem evolveReducedSeq_add {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) (t₁ t₂ : ℝ≥0) :
    evolveReducedSeq (γ := γ) (hγ := hγ) sys hε (t₁ + t₂) =
      (evolveReducedSeq sys hε t₁).comp (evolveReducedSeq sys hε t₂) := by
  ext1 B₀; rw [LinearMap.comp_apply, evolveReducedSeq_eq_conj, evolveReducedSeq_eq_conj,
    evolveReducedSeq_eq_conj, fromReducedObservable_toReducedObservable, observableSemigroup_add,
    LinearMap.comp_apply]

/-- Weighted norm bound `‖evolveReducedSeq sys hε t B₀‖_{C_γ} ≤ exp(2 γ) ‖B₀‖_{C_γ}` on `C_γ`
(`main.tex:498-507`). -/
theorem norm_evolveReducedSeq_le {γ : ℝ} {hγ : 0 < γ} (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0) (B₀ : ObservableSeq Ω γ hγ) :
    (evolveReducedSeq sys hε t B₀).norm ≤ Real.exp (2 * γ) * B₀.norm := by
  rw [evolveReducedSeq_eq_conj]
  refine (norm_toReducedObservable_le _).trans ((mul_le_mul_of_nonneg_left
    ((norm_observableSemigroup_le sys.toManyBody hε t _).trans
      (norm_fromReducedObservable_le B₀))
    (Real.exp_nonneg γ)).trans_eq ?_)
  rw [← mul_assoc, ← Real.exp_add, two_mul]

end DualClusterEvolution

end

end Papers.arxiv_2412_09137
