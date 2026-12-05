module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2411_09430.Duality

import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Reflexivity of `E`-Direct Sums for Arbitrary Index Sets

Appendix B Lemma B.2 (`main.tex` lines 2559--2580) of `arXiv:2411.09430`: characterization of
reflexivity for `DirectSumSeq Γ E X` over an arbitrary index set `Γ` (without `[Countable Γ]`),
including arbitrary-`Γ` sequential order continuity of reflexive Banach sequence spaces,
arbitrary-`Γ` Köthe/direct-sum duality isomorphisms, sufficiency without nontriviality
hypotheses, necessity under `[∀ γ, Nontrivial (X γ)]` (`main.tex` line 468 standing convention),
and a subsingleton-fiber sharpness witness `directSumSeq_lp_one_zero_fiber_witness`.
-/

public section

namespace Papers.arxiv_2411_09430

open Filter Metric Set TopologicalSpace Topology

/-! ### 1. Lemma B.2: Reflexivity of `E`-Direct Sums for Arbitrary Index Sets -/

section LemmaB2

private lemma extract_subseq_nat' {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  choose step hge hp using h
  let φ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step (prev + 1)
  exact ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hge (φ k + 1),
    fun k ↦ by cases k with | zero => exact hp 0 | succ k => exact hp (φ k + 1)⟩

private lemma surjective_inclusionInDoubleDual_of_retract {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (J : Y →L[ℝ] Z) (R : Z →L[ℝ] Y)
    (hRJ : ∀ y, R (J y) = y)
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y) := by
  intro Φ
  let pre : StrongDual ℝ Z →L[ℝ] StrongDual ℝ Y :=
    ({ toFun := fun g ↦ g.comp J
       map_add' := fun _ _ ↦ by ext1 y; simp
       map_smul' := fun _ _ ↦ by ext1 y; simp } : StrongDual ℝ Z →ₗ[ℝ] StrongDual ℝ Y).mkContinuous
      ‖J‖ fun g ↦ (g.opNorm_comp_le J).trans (mul_comm _ _).le
  obtain ⟨z, hz⟩ := hZ (Φ.comp pre)
  refine ⟨R z, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have heq : (f.comp R).comp J = f := by ext1 y; simp [hRJ y]
  calc NormedSpace.inclusionInDoubleDual ℝ Y (R z) f
      = (NormedSpace.inclusionInDoubleDual ℝ Z z) (f.comp R) := by
          rw [NormedSpace.dual_def, NormedSpace.dual_def]; rfl
    _ = Φ ((f.comp R).comp J) := by rw [hz]; rfl
    _ = Φ f := by rw [heq]

section Necessity
variable {Γ E : Type*} {X : Γ → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
  [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]

/-- Reflexivity of `(⨁_{γ ∈ Γ} X_γ)_E` implies reflexivity of every fiber `X_γ`. -/
theorem surjective_inclusionInDoubleDual_coord_of_directSumSeq
    (hDS : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (DirectSumSeq Γ E X)))
    (γ : Γ) : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X γ)) :=
  surjective_inclusionInDoubleDual_of_retract (coordEmbed (E := E) (X := X) γ)
    (coordProj (E := E) (X := X) γ)
    (fun v ↦ by rw [coordProj_apply, coordEmbed_apply_self]) hDS

/-- Under `[∀ γ, Nontrivial (X γ)]` (standing convention of `main.tex` L468), reflexivity of
`(⨁_{γ ∈ Γ} X_γ)_E` implies reflexivity of `E`. -/
theorem surjective_inclusionInDoubleDual_seq_of_directSumSeq [∀ γ, Nontrivial (X γ)]
    (hDS : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (DirectSumSeq Γ E X))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  choose u hu using fun γ ↦
    let ⟨w, hw⟩ := exists_ne (0 : X γ)
    (⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩ : ∃ v : X γ, ‖v‖ = 1)
  obtain ⟨P, _, hP⟩ := exists_seqRetract_leftInverse (E := E) (X := X) u hu
  exact surjective_inclusionInDoubleDual_of_retract
    (seqEmbed (E := E) u hu).toContinuousLinearMap P hP hDS

end Necessity

section ReflexiveOrderContinuity
variable {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]

/-- Over an arbitrary index set `Γ`, every reflexive Banach sequence space is sequentially order
continuous (`main.tex` L2572--2573). -/
theorem isSeqOrderContinuous_of_surjective_inclusionInDoubleDual
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    IsSeqOrderContinuous Γ E := by
  by_contra hnot; rw [isSeqOrderContinuous_iff] at hnot; push Not at hnot
  obtain ⟨x, u, hnn, hdisj, hdom, hnt⟩ := hnot
  rw [Metric.tendsto_atTop] at hnt; push Not at hnt
  obtain ⟨ε, hε, hbad⟩ := hnt
  obtain ⟨φ, hφ, hφ_norm⟩ := extract_subseq_nat' fun N ↦ by
    obtain ⟨n, hn, hd⟩ := hbad N
    exact ⟨n, hn, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hd⟩
  let v : ℕ → E := fun k ↦ u (φ k)
  have hv_nn : ∀ k γ, 0 ≤ v k γ := fun k γ ↦ isSeqNonneg_iff.mp (hnn (φ k)) γ
  have hv_disj : Pairwise (fun j k ↦ IsSeqDisjoint Γ (v j) (v k)) := fun _ _ hjk ↦
    hdisj (hφ.injective.ne hjk)
  let s : ℕ → E := fun N ↦ ∑ k ∈ Finset.range N, v k
  have hs_le_abs : ∀ N γ, 0 ≤ s N γ ∧ s N γ ≤ |x γ| := fun N γ ↦ by
    dsimp only [s]; rw [coe_sum]
    by_cases hex : ∃ k ∈ Finset.range N, v k γ ≠ 0
    · obtain ⟨k₀, hk₀, hne₀⟩ := hex
      rw [Finset.sum_eq_single k₀]
      · exact ⟨hv_nn k₀ γ, hdom (φ k₀) γ⟩
      · intro k _ hkne
        exact (isSeqDisjoint_iff_eq_zero_or_eq_zero.mp (hv_disj hkne) γ).resolve_right hne₀
      · exact fun h' ↦ absurd hk₀ h'
    · push Not at hex; rw [Finset.sum_eq_zero fun k hk ↦ hex k hk]; exact ⟨le_rfl, abs_nonneg _⟩
  have hs_norm : ∀ N, s N ∈ Metric.closedBall (0 : E) ‖x‖ := fun N ↦ by
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
      rw [abs_of_nonneg (hs_le_abs N γ).1]; exact (hs_le_abs N γ).2
  have hs_mono : ∀ {M N}, M ≤ N → ∀ γ, s M γ ≤ s N γ := fun {M N} hMN γ ↦ by
    dsimp only [s]; rw [coe_sum, coe_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun k _ _ ↦ hv_nn k γ
  have hseq_cpt : IsSeqCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) ‖x‖) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hE 0 ‖x‖)
  obtain ⟨w, _, ψ, hψ, hw_lim⟩ := hseq_cpt fun N ↦ ⟨s N, hs_norm N, rfl⟩
  let z : E := (toWeakSpace ℝ E).symm w
  have hz_w : Tendsto (fun j ↦ toWeakSpace ℝ E (s (ψ j))) atTop (𝓝 (toWeakSpace ℝ E z)) := by
    simpa [Function.comp_def, z] using hw_lim
  have hz_pt : ∀ γ, Tendsto (fun j ↦ s (ψ j) γ) atTop (𝓝 (z γ)) := fun γ ↦ by
    simpa only [seqEvalCLM_apply] using
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_w (seqEvalCLM Γ E γ)
  have hs_le_z : ∀ N γ, s N γ ≤ z γ := fun N γ ↦
    ge_of_tendsto (hz_pt γ)
      (eventually_atTop.mpr ⟨N, fun j hj ↦ hs_mono (hj.trans (hψ.id_le j)) γ⟩)
  have hv_le_z_sub : ∀ N γ, v N γ ≤ z γ - s N γ := fun N γ ↦ by
    by_cases hv0 : v N γ = 0
    · rw [hv0]; linarith [hs_le_z N γ]
    · have hsum_eq : ∀ j ≥ N + 1, s (ψ j) γ - s N γ = v N γ := fun j hj ↦ by
        have hN_lt : N + 1 ≤ ψ j := hj.trans (hψ.id_le j)
        have hs_diff : s (ψ j) γ - s N γ = ∑ k ∈ Finset.Ico N (ψ j), v k γ := by
          dsimp only [s]; rw [coe_sum, coe_sum]
          linarith [Finset.sum_range_add_sum_Ico (fun k ↦ v k γ) (by omega : N ≤ ψ j)]
        rw [hs_diff, Finset.sum_eq_single N]
        · intro k _ hkne
          exact (isSeqDisjoint_iff_eq_zero_or_eq_zero.mp (hv_disj hkne) γ).resolve_right hv0
        · exact fun h' ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hN_lt⟩) h'
      exact le_of_eq (tendsto_nhds_unique ((hz_pt γ).sub_const (s N γ))
        (tendsto_const_nhds.congr' (eventually_atTop.mpr
          ⟨N + 1, fun j hj ↦ (hsum_eq j hj).symm⟩))).symm
  obtain ⟨F, c, hc_nn, hc_sum, happrox⟩ :=
    TauCeti.exists_sum_smul_mem_of_tendsto_weak hz_w 0 (Metric.ball_mem_nhds z (half_pos hε))
  simp only [zero_add, Metric.mem_ball, dist_eq_norm] at happrox
  let N : ℕ := F.sup ψ
  have hle_sum : ∀ γ, 0 ≤ z γ - s N γ ∧ z γ - s N γ ≤ z γ - (∑ j ∈ F, c j • s (ψ j)) γ :=
    fun γ ↦ ⟨sub_nonneg.mpr (hs_le_z N γ), sub_le_sub_left (by
      rw [coe_sum]
      calc (∑ j ∈ F, (c j • s (ψ j)) γ) = ∑ j ∈ F, c j * s (ψ j) γ :=
            Finset.sum_congr rfl fun j _ ↦ coe_smul _ _ _
        _ ≤ ∑ j ∈ F, c j * s N γ := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hs_mono (Finset.le_sup hj) γ) (hc_nn j hj)
        _ = (∑ j ∈ F, c j) * s N γ := (Finset.sum_mul _ _ _).symm
        _ = s N γ := by rw [hc_sum, one_mul]) _⟩
  have hvn_le : ‖v N‖ ≤ ‖z - s N‖ := norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
    rw [coe_sub, abs_of_nonneg (hv_nn N γ), abs_of_nonneg (hle_sum γ).1]; exact hv_le_z_sub N γ
  have hzn_le : ‖z - s N‖ ≤ ‖(∑ j ∈ F, c j • s (ψ j)) - z‖ := by
    rw [norm_sub_rev (∑ j ∈ F, c j • s (ψ j)) z]
    refine norm_le_of_abs_le (Γ := Γ) fun γ ↦ ?_
    rw [coe_sub, coe_sub, abs_of_nonneg (hle_sum γ).1,
      abs_of_nonneg ((hle_sum γ).1.trans (hle_sum γ).2)]
    exact (hle_sum γ).2
  linarith [hφ_norm N, hvn_le, hzn_le, happrox]

private lemma exists_finset_tendsto_seq_of_isSeqOrderContinuous (hOC : IsSeqOrderContinuous Γ E)
    (x : E) : ∃ F : ℕ → Finset Γ, Monotone F ∧
      Tendsto (fun n ↦ seqRestrictCLM Γ E (F n : Set Γ) x) atTop (𝓝 x) := by
  classical
  let A : ℕ → Set Γ := fun k ↦ {γ : Γ | (1 / (k + 1 : ℝ)) ≤ |x γ| * ‖seqSingle Γ E γ‖}
  have hA_fin : ∀ k, (A k).Finite := fun k ↦ by
    by_contra hinf
    let f : ℕ ↪ ↥(A k) := (Set.not_finite.mp hinf).natEmbedding
    let u : ℕ → E := fun n ↦ |x (f n).1| • seqSingle Γ E (f n).1
    have hu_nn : ∀ n, IsSeqNonneg Γ (u n) := fun n ↦ isSeqNonneg_iff.mpr fun γ ↦ by
      dsimp only [u]; rw [coe_smul, seqSingle_apply]; split_ifs <;> positivity
    have hu_disj : Pairwise (fun m n ↦ IsSeqDisjoint Γ (u m) (u n)) := fun m n hmn ↦
      isSeqDisjoint_iff_eq_zero_or_eq_zero.mpr fun γ ↦ by
        dsimp only [u]; rw [coe_smul, coe_smul, seqSingle_apply, seqSingle_apply]
        by_cases hm : γ = (f m).1
        · right; simp [hm, show (f m).1 ≠ (f n).1 from fun h ↦ hmn (f.injective (Subtype.ext h))]
        · left; simp [hm]
    have hu_le : ∀ n γ, u n γ ≤ |x γ| := fun n γ ↦ by
      dsimp only [u]; rw [coe_smul, seqSingle_apply]; split_ifs with h <;> [subst h; skip] <;> simp
    have hu_norm : ∀ n, (1 / (k + 1 : ℝ)) ≤ ‖u n‖ := fun n ↦ by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _)]; exact (f n).2
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      ((isSeqOrderContinuous_iff.mp hOC) x u hu_nn hu_disj hu_le) (1 / (k + 1 : ℝ)) (by positivity)
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact (hu_norm N).not_gt hlt
  let F : ℕ → Finset Γ := fun n ↦ (Finset.range (n + 1)).biUnion fun k ↦ (hA_fin k).toFinset
  have hF_mono : Monotone F := fun _ _ hmn ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.add_le_add_right hmn 1))
  let U : Set Γ := ⋃ n, (F n : Set Γ)
  have hx_zero : ∀ γ ∉ U, x γ = 0 := fun γ hγ ↦ by
    have hnot : ∀ k : ℕ, γ ∉ A k := fun k hk ↦ hγ <| Set.mem_iUnion.mpr ⟨k,
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), (hA_fin k).mem_toFinset.mpr hk⟩)⟩
    have hle : |x γ| * ‖seqSingle Γ E γ‖ ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hlt : |x γ| * ‖seqSingle Γ E γ‖ < 1 / (k + 1 : ℝ) := not_le.mp (hnot k)
      linarith
    have h0 : |x γ| * ‖seqSingle Γ E γ‖ = 0 :=
      le_antisymm hle (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    exact abs_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right
      (norm_seqSingle_pos (Γ := Γ) (E := E) γ).ne')
  let S : ℕ → Set Γ := fun n ↦ U ∩ (F n : Set Γ)ᶜ
  have hS_anti : Antitone S := fun _ _ h ↦ Set.inter_subset_inter_right U
    (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (hF_mono h)))
  have hS_empty : (⋂ n, S n) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun γ hγ ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hγ 0).1
    exact (Set.mem_iInter.mp hγ n).2 hn
  have hcompl : ∀ n, ‖seqRestrictCLM Γ E (F n : Set Γ) x - x‖ =
      ‖seqRestrictCLM Γ E (S n) x‖ := fun n ↦ by
    refine le_antisymm (norm_le_of_abs_le (Γ := Γ) fun γ ↦ ?_)
      (norm_le_of_abs_le (Γ := Γ) fun γ ↦ ?_) <;>
    · rw [coe_sub, seqRestrictCLM_apply, seqRestrictCLM_apply]
      by_cases hγ : γ ∈ U
      · by_cases hFn : γ ∈ F n <;> simp [S, hγ, hFn]
      · have hFn : γ ∉ F n := fun h ↦ hγ (Set.mem_iUnion.mpr ⟨n, h⟩)
        simp [S, hγ, hFn, hx_zero γ hγ]
  refine ⟨F, hF_mono, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simp_rw [hcompl]
  exact tendsto_seqRestrictCLM_of_antitone_iInter_empty hOC x hS_anti hS_empty

private lemma exists_finset_tendsto_directSumSeq_of_isSeqOrderContinuous {X : Γ → Type*}
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
    (hOC : IsSeqOrderContinuous Γ E) (x : DirectSumSeq Γ E X) :
    ∃ F : ℕ → Finset Γ, Monotone F ∧
      Tendsto (fun n ↦ directSumRestrictCLM (E := E) (X := X) (F n : Set Γ) x) atTop (𝓝 x) := by
  classical
  obtain ⟨F, hF_mono, hF_lim⟩ :=
    exists_finset_tendsto_seq_of_isSeqOrderContinuous hOC (normProfile x)
  refine ⟨F, hF_mono, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hsub : ∀ n, ‖directSumRestrictCLM (E := E) (X := X) (F n : Set Γ) x - x‖ =
      ‖seqRestrictCLM Γ E (F n : Set Γ) (normProfile x) - normProfile x‖ := fun n ↦ by
    rw [DirectSumSeq.norm_def]
    refine le_antisymm (norm_le_of_abs_le (Γ := Γ) fun γ ↦ ?_)
      (norm_le_of_abs_le (Γ := Γ) fun γ ↦ ?_) <;>
    · rw [normProfile_apply, DirectSumSeq.sub_apply, directSumRestrictCLM_apply,
        coe_sub, seqRestrictCLM_apply, normProfile_apply]
      by_cases h : γ ∈ F n <;> simp [h]
  simp_rw [hsub]
  exact tendsto_iff_norm_sub_tendsto_zero.mp hF_lim

/-- Arbitrary-`Γ` version of `kotheDualEquivStrongDualOfOrderContinuous`: whenever `E` is
sequentially order continuous (no `[Countable Γ]` required), `E^× ≃ₗᵢ[ℝ] E^*`. -/
noncomputable def kotheDualEquivStrongDualOfOrderContinuousAny (hOC : IsSeqOrderContinuous Γ E) :
    KotheDual Γ E ≃ₗᵢ[ℝ] StrongDual ℝ E :=
  LinearIsometryEquiv.ofBounds
    { toFun := kotheDualPairing, invFun := kotheDualOfStrongDual,
      map_add' := map_add kotheDualPairing, map_smul' := map_smul kotheDualPairing,
      left_inv := kotheDualOfStrongDual_kotheDualPairing
      right_inv := fun f ↦ ContinuousLinearMap.ext fun y ↦ by
        obtain ⟨F, _, hF⟩ := exists_finset_tendsto_seq_of_isSeqOrderContinuous hOC y
        let g : StrongDual ℝ E := kotheDualPairing (kotheDualOfStrongDual f)
        have hEq : ∀ n, g (seqRestrictCLM Γ E (F n : Set Γ) y) =
            f (seqRestrictCLM Γ E (F n : Set Γ) y) := fun n ↦ by
          rw [seqRestrictCLM_finset_eq_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; congr 1
          dsimp only [g]; rw [kotheDualPairing_seqSingle, kotheDualOfStrongDual_apply]
        exact tendsto_nhds_unique ((g.continuous.tendsto y).comp hF)
          (((f.continuous.tendsto y).comp hF).congr fun n ↦ (hEq n).symm) }
    (fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by
      rw [Real.norm_eq_abs]; change |kotheDualPairing x y| ≤ ‖x‖ * ‖y‖
      rw [kotheDualPairing_apply]; exact abs_tsum_mul_le_norm_kotheDual x y)
    norm_kotheDualOfStrongDual_le

@[simp, grind =] theorem kotheDualEquivStrongDualOfOrderContinuousAny_apply
    (hOC : IsSeqOrderContinuous Γ E) (x : KotheDual Γ E) :
    kotheDualEquivStrongDualOfOrderContinuousAny hOC x = kotheDualPairing x := by rfl

@[simp, grind =] theorem kotheDualEquivStrongDualOfOrderContinuousAny_symm_apply
    (hOC : IsSeqOrderContinuous Γ E) (f : StrongDual ℝ E) :
    (kotheDualEquivStrongDualOfOrderContinuousAny hOC).symm f = kotheDualOfStrongDual f := by rfl

/-- Arbitrary-`Γ` version of `directSumDualEquivOfOrderContinuous`: whenever `E` is
sequentially order continuous (no `[Countable Γ]` required),
`(⨁_{γ ∈ Γ} X_γ^*)_{E^×} ≃ₗᵢ[ℝ] ((⨁_{γ ∈ Γ} X_γ)_E)^*`. -/
noncomputable def directSumDualEquivOfOrderContinuousAny {X : Γ → Type*}
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)] (hOC : IsSeqOrderContinuous Γ E) :
    DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ)) ≃ₗᵢ[ℝ]
      StrongDual ℝ (DirectSumSeq Γ E X) :=
  LinearIsometryEquiv.ofBounds
    { toFun := directSumDualPairing, invFun := directSumDualCoords,
      map_add' := map_add directSumDualPairing, map_smul' := map_smul directSumDualPairing,
      left_inv := directSumDualCoords_directSumDualPairing
      right_inv := fun xStar ↦ ContinuousLinearMap.ext fun x ↦ by
        obtain ⟨F, _, hF⟩ :=
          exists_finset_tendsto_directSumSeq_of_isSeqOrderContinuous (E := E) (X := X) hOC x
        let yStar : StrongDual ℝ (DirectSumSeq Γ E X) :=
          directSumDualPairing (directSumDualCoords xStar)
        have hEq : ∀ n, yStar (directSumRestrictCLM (E := E) (X := X) (F n : Set Γ) x) =
            xStar (directSumRestrictCLM (E := E) (X := X) (F n : Set Γ) x) := fun n ↦ by
          rw [directSumRestrictCLM_finset_eq_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          change (yStar.comp (coordEmbed γ)) (x γ) = (xStar.comp (coordEmbed γ)) (x γ)
          simp [yStar]
        exact tendsto_nhds_unique ((yStar.continuous.tendsto x).comp hF)
          (((xStar.continuous.tendsto x).comp hF).congr fun n ↦ (hEq n).symm) }
    norm_directSumDualPairing_le norm_directSumDualCoords_le

@[simp, grind =] theorem directSumDualEquivOfOrderContinuousAny_apply {X : Γ → Type*}
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
    (hOC : IsSeqOrderContinuous Γ E)
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) :
    directSumDualEquivOfOrderContinuousAny hOC φ = directSumDualPairing φ := by rfl

@[simp, grind =] theorem directSumDualEquivOfOrderContinuousAny_symm_apply {X : Γ → Type*}
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
    (hOC : IsSeqOrderContinuous Γ E) (xStar : StrongDual ℝ (DirectSumSeq Γ E X)) :
    (directSumDualEquivOfOrderContinuousAny hOC).symm xStar =
      directSumDualCoords xStar := by rfl

theorem surjective_inclusionInDoubleDual_kotheDual
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (KotheDual Γ E)) := by
  have hOC := isSeqOrderContinuous_of_surjective_inclusionInDoubleDual (Γ := Γ) (E := E) hE
  exact ((kotheDualEquivStrongDualOfOrderContinuousAny
    hOC).toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff).mpr
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hE)

theorem surjective_toKotheBidual_of_surjective_inclusionInDoubleDual
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Surjective (toKotheBidual (Γ := Γ) (E := E)) := by
  intro b
  have hOC := isSeqOrderContinuous_of_surjective_inclusionInDoubleDual (Γ := Γ) (E := E) hE
  let e₁ := kotheDualEquivStrongDualOfOrderContinuousAny (Γ := Γ) (E := E) hOC
  let Θ : StrongDual ℝ (StrongDual ℝ E) :=
    (kotheDualPairing b).comp e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨a, ha⟩ := hE Θ
  refine ⟨a, KotheDual.ext (funext fun γ ↦ ?_)⟩
  rw [toKotheBidual_apply, ← seqEvalCLM_apply (Γ := Γ) (E := E) γ a,
    ← NormedSpace.dual_def ℝ E a (seqEvalCLM Γ E γ), ha]
  change kotheDualPairing b (e₁.symm (seqEvalCLM Γ E γ)) = b.toFun γ
  rw [kotheDualEquivStrongDualOfOrderContinuousAny_symm_apply]
  classical
  rw [kotheDualPairing_apply, tsum_eq_single γ]
  · change b.toFun γ * (kotheDualOfStrongDual (seqEvalCLM Γ E γ)).toFun γ = b.toFun γ
    rw [kotheDualOfStrongDual_apply, seqEvalCLM_apply, seqSingle_apply]; simp
  · intro γ' hne
    change b.toFun γ' * (kotheDualOfStrongDual (seqEvalCLM Γ E γ)).toFun γ' = 0
    rw [kotheDualOfStrongDual_apply, seqEvalCLM_apply, seqSingle_apply]; simp [Ne.symm hne]

end ReflexiveOrderContinuity

section SufficiencyAndIff
variable {Γ E : Type*} {X : Γ → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
  [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]

/-- Sufficiency of **Lemma B.2** (`main.tex` L2568--2580) for arbitrary `Γ` (without `[Countable Γ]`
or `[∀ γ, Nontrivial (X γ)]`): if `E` and all `X_γ` are reflexive, then `(⨁_{γ ∈ Γ} X_γ)_E` is
reflexive. -/
theorem surjective_inclusionInDoubleDual_directSumSeq
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hX : ∀ γ, Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X γ))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (DirectSumSeq Γ E X)) := by
  have hOC : IsSeqOrderContinuous Γ E :=
    isSeqOrderContinuous_of_surjective_inclusionInDoubleDual (Γ := Γ) (E := E) hE
  have hOC' : IsSeqOrderContinuous Γ (KotheDual Γ E) :=
    isSeqOrderContinuous_of_surjective_inclusionInDoubleDual
      (surjective_inclusionInDoubleDual_kotheDual (Γ := Γ) (E := E) hE)
  let Υ₁ := directSumDualEquivOfOrderContinuousAny (Γ := Γ) (E := E) (X := X) hOC
  let Υ₂ := directSumDualEquivOfOrderContinuousAny (Γ := Γ) (E := KotheDual Γ E)
    (X := fun γ ↦ StrongDual ℝ (X γ)) hOC'
  intro Ψ
  let Ψ' : StrongDual ℝ (DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) :=
    Ψ.comp Υ₁.toContinuousLinearEquiv.toContinuousLinearMap
  let Φ := Υ₂.symm Ψ'
  choose x₀ hx₀ using fun γ ↦ hX γ (Φ γ)
  have hx₀_norm : ∀ γ, ‖x₀ γ‖ = ‖Φ γ‖ := fun γ ↦ by
    have hnorm : ‖NormedSpace.inclusionInDoubleDual ℝ (X γ) (x₀ γ)‖ = ‖x₀ γ‖ := le_antisymm
      (NormedSpace.double_dual_bound ℝ (X γ) (x₀ γ))
      (NormedSpace.norm_le_dual_bound ℝ (x₀ γ) (norm_nonneg _)
        fun f ↦ by rw [← NormedSpace.dual_def ℝ (X γ) (x₀ γ) f]
                   exact (NormedSpace.inclusionInDoubleDual ℝ (X γ) (x₀ γ)).le_opNorm f)
    rw [← hnorm, hx₀ γ]
  obtain ⟨a, ha⟩ :=
    surjective_toKotheBidual_of_surjective_inclusionInDoubleDual hE (normProfile Φ)
  let x : DirectSumSeq Γ E X := ⟨x₀, a, fun γ ↦ by
    have haγ : a γ = (normProfile Φ).toFun γ :=
      (toKotheBidual_apply a γ).symm.trans
        (congrArg (fun z : KotheDual Γ (KotheDual Γ E) ↦ z.toFun γ) ha)
    have hnp : (normProfile Φ).toFun γ = ‖Φ.toFun γ‖ := normProfile_apply Φ γ
    rw [haγ, hnp, ← hx₀_norm γ]⟩
  refine ⟨x, ContinuousLinearMap.ext fun xStar ↦ ?_⟩
  let φ := Υ₁.symm xStar
  have hxStar : xStar = directSumDualPairing φ :=
    (Υ₁.apply_symm_apply xStar).symm.trans (directSumDualEquivOfOrderContinuousAny_apply hOC φ)
  have hΨ' : directSumDualPairing Φ = Ψ' :=
    (directSumDualEquivOfOrderContinuousAny_apply hOC' Φ).symm.trans (Υ₂.apply_symm_apply Ψ')
  rw [hxStar]
  calc NormedSpace.inclusionInDoubleDual ℝ (DirectSumSeq Γ E X) x (directSumDualPairing φ)
      = ∑' γ, φ γ (x γ) := by
          rw [NormedSpace.dual_def ℝ (DirectSumSeq Γ E X) x (directSumDualPairing φ),
            directSumDualPairing_apply]
    _ = ∑' γ, Φ γ (φ γ) := tsum_congr fun γ ↦ by
        change φ γ (x₀ γ) = Φ γ (φ γ)
        rw [← hx₀ γ, NormedSpace.dual_def ℝ (X γ) (x₀ γ) (φ γ)]
    _ = (directSumDualPairing Φ) φ := (directSumDualPairing_apply Φ φ).symm
    _ = Ψ' φ := congrArg (fun T : StrongDual ℝ _ ↦ T φ) hΨ'
    _ = Ψ (directSumDualPairing φ) := by
        change Ψ (Υ₁ φ) = Ψ (directSumDualPairing φ)
        rw [directSumDualEquivOfOrderContinuousAny_apply]

/-- **Lemma B.2** (`main.tex` L2559--2580): under `[∀ γ, Nontrivial (X γ)]` (standing convention of
`main.tex` L468), `(⨁_{γ ∈ Γ} X_γ)_E` is reflexive iff `E` and every `X_γ` are reflexive. -/
theorem surjective_inclusionInDoubleDual_directSumSeq_iff [∀ γ, Nontrivial (X γ)] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (DirectSumSeq Γ E X)) ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧
        ∀ γ, Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X γ)) :=
  ⟨fun hDS ↦ ⟨surjective_inclusionInDoubleDual_seq_of_directSumSeq hDS,
      surjective_inclusionInDoubleDual_coord_of_directSumSeq hDS⟩,
    fun ⟨hE, hX⟩ ↦ surjective_inclusionInDoubleDual_directSumSeq hE hX⟩

end SufficiencyAndIff

end LemmaB2

/-! ### 2. Non-Vacuity and Boundary Witnesses -/

section Witnesses

theorem surjective_inclusionInDoubleDual_directSumSeq_lp_two :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 2) (fun _ ↦ lp (fun _ : ℕ ↦ ℝ) 2))) :=
  surjective_inclusionInDoubleDual_directSumSeq
    (lp.surjective_inclusionInDoubleDual (by norm_num) ENNReal.coe_ne_top)
    fun _ ↦ lp.surjective_inclusionInDoubleDual (by norm_num) ENNReal.coe_ne_top

/-- Subsingleton-fiber witness showing `[∀ γ, Nontrivial (X γ)]` is necessary for the `E`-part of
`surjective_inclusionInDoubleDual_directSumSeq_iff`: `DirectSumSeq ℕ ℓ¹ (fun _ ↦ Fin 0 → ℝ)` is
reflexive even though `ℓ¹` is not. -/
theorem directSumSeq_lp_one_zero_fiber_witness :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 1) (fun _ ↦ (Fin 0 → ℝ)))) ∧
      ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  refine ⟨fun Φ ↦ ⟨0, ContinuousLinearMap.ext fun f ↦ ?_⟩,
    lp.not_surjective_inclusionInDoubleDual_one⟩
  have hsub : Subsingleton (StrongDual ℝ (DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 1)
      (fun _ ↦ (Fin 0 → ℝ)))) :=
    ⟨fun g₁ g₂ ↦ ContinuousLinearMap.ext fun x ↦ by
      have hx0 : x = 0 := DirectSumSeq.ext (funext fun _ ↦ Subsingleton.elim _ _)
      simp [hx0]⟩
  have hf0 : f = 0 := Subsingleton.elim f 0
  simp [hf0]

end Witnesses

end Papers.arxiv_2411_09430
