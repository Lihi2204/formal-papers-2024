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

public import Mathlib.Analysis.Normed.Module.Dual
public import Papers.arxiv_2411_09430.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# `E`-Direct Sums of Families of Banach Spaces

Construction and structural operators for the `E`-direct sum `(⨁_{γ ∈ Γ} X_γ)_E` (`DirectSumSeq`)
of a family `X : Γ → Type*` of normed/Banach spaces modeled on a Banach sequence space `E` over `Γ`,
including the constant-fiber Köthe--Bochner sequence space `KotheBochnerSeq`, the norm-profile map
`normProfile`, coordinate projections and embeddings `coordProj` and `coordEmbed`, isometric copies
`seqEmbed` and `1`-complementing retractions `seqRetract`, and subset cutoff operators
`directSumRestrictCLM`.

## Main declarations

- `Papers.«arxiv-2411.09430».DirectSumSeq`, `KotheBochnerSeq`, `normProfile`,
  `DirectSumSeq.instCompleteSpace`
- `Papers.«arxiv-2411.09430».coordProj`, `coordEmbed`, `coordEmbedNormedLI`
- `Papers.«arxiv-2411.09430».seqEmbed`, `seqRetract`, `exists_seqRetract_leftInverse`
- `Papers.«arxiv-2411.09430».directSumRestrictCLM`,
  `tendsto_directSumRestrictCLM_of_antitone_iInter_empty`,
  `exists_finset_exhaustion_tendsto_directSumSeq`

## Source correspondence

- `main.tex` §2.d (lines 673--870).
-/

public section

namespace Papers.arxiv_2411_09430

open Filter Metric Set Topology

section DirectSums

/-- The *`E`-direct sum* `(⨁_{γ ∈ Γ} X_γ)_E` of a family `X : Γ → Type*` of normed spaces modeled
on a Banach sequence space `E` over `Γ`. -/
@[ext] structure DirectSumSeq (Γ E : Type*) (X : Γ → Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [∀ γ, NormedAddCommGroup (X γ)] where
  /-- Underlying dependent vector sequence `γ ↦ x(γ) ∈ X_γ`. -/
  toFun : ∀ γ, X γ
  /-- Membership of the coordinatewise norm profile `γ ↦ ‖x(γ)‖` in `E`. -/
  exists_norm_seq' : ∃ e : E, ∀ γ, e γ = ‖toFun γ‖

/-- The *Köthe--Bochner sequence space* `E(Y)` as the constant-fiber case of `DirectSumSeq`. -/
abbrev KotheBochnerSeq (Γ E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E] [NormedAddCommGroup Y] :=
  DirectSumSeq Γ E (fun _ ↦ Y)

variable {Γ E : Type*} {X : Γ → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E] [∀ γ, NormedAddCommGroup (X γ)]

/-- Dependent function coercion on `DirectSumSeq Γ E X`. -/
instance DirectSumSeq.instCoeFun : CoeFun (DirectSumSeq Γ E X) (fun _ ↦ ∀ γ, X γ) :=
  ⟨DirectSumSeq.toFun⟩

@[simp] theorem DirectSumSeq.mk_apply (f : ∀ γ, X γ) (hf : ∃ e : E, ∀ γ, e γ = ‖f γ‖)
    (γ : Γ) : (⟨f, hf⟩ : DirectSumSeq Γ E X) γ = f γ := by rfl

/-- Norm-profile mapping `⌊x⌉ : DirectSumSeq Γ E X → E` sending `x` to `γ ↦ ‖x(γ)‖`. -/
noncomputable def normProfile (x : DirectSumSeq Γ E X) : E := x.exists_norm_seq'.choose
@[simp, grind =] theorem normProfile_apply (x : DirectSumSeq Γ E X) (γ : Γ) :
    normProfile x γ = ‖x γ‖ := x.exists_norm_seq'.choose_spec γ

/-- Norm on `DirectSumSeq Γ E X` defined by `‖x‖ = ‖normProfile x‖_E`. -/
noncomputable instance DirectSumSeq.instNorm : Norm (DirectSumSeq Γ E X) :=
  ⟨fun x ↦ ‖normProfile x‖⟩
theorem DirectSumSeq.norm_def (x : DirectSumSeq Γ E X) : ‖x‖ = ‖normProfile x‖ := by rfl
@[simp, grind =] theorem norm_normProfile (x : DirectSumSeq Γ E X) : ‖normProfile x‖ = ‖x‖ := by rfl

private lemma exists_norm_seq_of_le (e : E) (f : ∀ γ, X γ) (hf : ∀ γ, ‖f γ‖ ≤ |e γ|) :
    ∃ z : E, ∀ γ, z γ = ‖f γ‖ :=
  let ⟨z, hz, _⟩ := IsBanachSequenceSpace.solid e (fun γ ↦ ‖f γ‖) fun γ ↦ by
    rw [abs_norm]; exact hf γ
  ⟨z, hz⟩

/-- Additive commutative group structure on `DirectSumSeq Γ E X`. -/
instance DirectSumSeq.instAddCommGroup : AddCommGroup (DirectSumSeq Γ E X) where
  zero := ⟨0, 0, fun γ ↦ by simp [coe_zero (Γ := Γ)]⟩
  add x y := ⟨x.toFun + y.toFun, by
    refine exists_norm_seq_of_le (normProfile x + normProfile y) _ fun γ ↦
      (norm_add_le (x γ) (y γ)).trans ?_
    rw [coe_add, normProfile_apply, normProfile_apply]; exact le_abs_self _⟩
  neg x := ⟨-x.toFun, normProfile x, fun γ ↦ by simp [normProfile_apply]⟩
  sub x y := ⟨x.toFun - y.toFun, by
    refine exists_norm_seq_of_le (normProfile x + normProfile y) _ fun γ ↦
      (norm_sub_le (x γ) (y γ)).trans ?_
    rw [coe_add, normProfile_apply, normProfile_apply]; exact le_abs_self _⟩
  nsmul n x := ⟨n • x.toFun, by
    refine exists_norm_seq_of_le ((n : ℝ) • normProfile x) _ fun γ ↦ ?_
    change ‖n • x γ‖ ≤ |((n : ℝ) • normProfile x) γ|; rw [coe_smul, normProfile_apply]
    exact norm_nsmul_le.trans (le_abs_self _)⟩
  zsmul n x := ⟨n • x.toFun, by
    refine exists_norm_seq_of_le (|(n : ℝ)| • normProfile x) _ fun γ ↦ ?_
    change ‖n • x γ‖ ≤ |(|(n : ℝ)| • normProfile x) γ|; rw [coe_smul, normProfile_apply]
    exact (norm_zsmul_le n (x γ)).trans
      ((by rw [Int.norm_eq_abs] : ‖n‖ * ‖x γ‖ ≤ |(n : ℝ)| * ‖x γ‖).trans (le_abs_self _))⟩
  add_assoc _ _ _ := DirectSumSeq.ext (add_assoc _ _ _); zero_add _ := DirectSumSeq.ext (zero_add _)
  add_zero _ := DirectSumSeq.ext (add_zero _); add_comm _ _ := DirectSumSeq.ext (add_comm _ _)
  neg_add_cancel _ := DirectSumSeq.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := DirectSumSeq.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := DirectSumSeq.ext (zero_nsmul _)
  nsmul_succ _ _ := DirectSumSeq.ext (succ_nsmul _ _)
  zsmul_zero' _ := DirectSumSeq.ext (zero_zsmul _)
  zsmul_succ' _ _ := DirectSumSeq.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := DirectSumSeq.ext (SubNegMonoid.zsmul_neg' _ _)
@[simp, grind =] theorem DirectSumSeq.zero_apply (γ : Γ) : (0 : DirectSumSeq Γ E X) γ = 0 := by rfl
@[simp, grind =] theorem DirectSumSeq.add_apply (x y : DirectSumSeq Γ E X) (γ : Γ) :
    (x + y) γ = x γ + y γ := by rfl
@[simp, grind =] theorem DirectSumSeq.neg_apply (x : DirectSumSeq Γ E X) (γ : Γ) :
    (-x) γ = -x γ := by rfl
@[simp, grind =] theorem DirectSumSeq.sub_apply (x y : DirectSumSeq Γ E X) (γ : Γ) :
    (x - y) γ = x γ - y γ := by rfl
@[simp, grind =] theorem DirectSumSeq.sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → DirectSumSeq Γ E X) (γ : Γ) : (∑ i ∈ s, f i) γ = ∑ i ∈ s, f i γ := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]
@[simp, grind =] theorem normProfile_zero : normProfile (0 : DirectSumSeq Γ E X) = 0 :=
  IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun _ ↦ by simp
/-- Lipschitz-1 bound `‖normProfile x - normProfile y‖ ≤ ‖x - y‖`. -/
theorem norm_normProfile_sub_le (x y : DirectSumSeq Γ E X) :
    ‖normProfile x - normProfile y‖ ≤ ‖x - y‖ :=
  norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
    rw [coe_sub, normProfile_apply, normProfile_apply, normProfile_apply, DirectSumSeq.sub_apply,
      abs_of_nonneg (norm_nonneg _)]
    exact abs_norm_sub_norm_le (x γ) (y γ)
/-- Coordinate norm bound `‖x γ‖ * ‖seqSingle Γ E γ‖ ≤ ‖x‖` in `DirectSumSeq Γ E X`. -/
theorem norm_apply_mul_norm_seqSingle_le (x : DirectSumSeq Γ E X) (γ : Γ) :
    ‖x γ‖ * ‖seqSingle Γ E γ‖ ≤ ‖x‖ := by
  simpa [normProfile_apply] using abs_apply_mul_norm_seqSingle_le (normProfile x) γ

variable [∀ γ, NormedSpace ℝ (X γ)]
/-- Real vector space structure on `DirectSumSeq Γ E X`. -/
instance DirectSumSeq.instModule : Module ℝ (DirectSumSeq Γ E X) where
  smul c x := ⟨c • x.toFun, |c| • normProfile x, fun γ ↦ by
    change (|c| • normProfile x) γ = ‖c • x γ‖
    rw [coe_smul, normProfile_apply, norm_smul, Real.norm_eq_abs]⟩
  one_smul _ := DirectSumSeq.ext (one_smul ℝ _); mul_smul _ _ _ := DirectSumSeq.ext (mul_smul _ _ _)
  smul_zero _ := DirectSumSeq.ext (smul_zero _); zero_smul _ := DirectSumSeq.ext (zero_smul ℝ _)
  smul_add _ _ _ := DirectSumSeq.ext (smul_add _ _ _)
  add_smul _ _ _ := DirectSumSeq.ext (add_smul _ _ _)
@[simp, grind =] theorem DirectSumSeq.smul_apply (c : ℝ) (x : DirectSumSeq Γ E X) (γ : Γ) :
    (c • x) γ = c • x γ := by rfl
/-- `NormedSpace.Core` witnessing the norm axioms on `DirectSumSeq Γ E X`. -/
theorem DirectSumSeq.normedSpaceCore : NormedSpace.Core ℝ (DirectSumSeq Γ E X) where
  norm_nonneg x := norm_nonneg (normProfile x)
  norm_smul c x := by
    have hsmul : normProfile (c • x) = |c| • normProfile x :=
      IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun _ ↦ by simp [norm_smul, Real.norm_eq_abs]
    rw [DirectSumSeq.norm_def, DirectSumSeq.norm_def, hsmul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_abs]
  norm_triangle x y := (norm_le_of_seqNonneg_of_seqLe (isSeqNonneg_iff.mpr fun γ ↦ by simp)
    (seqLe_iff.mpr fun γ ↦ by
      rw [normProfile_apply, coe_add, normProfile_apply, normProfile_apply, DirectSumSeq.add_apply]
      exact norm_add_le _ _)).trans (norm_add_le _ _)
  norm_eq_zero_iff x := ⟨fun hx ↦ DirectSumSeq.ext (funext fun γ ↦ norm_eq_zero.mp <| by
    have hp0 : normProfile x = 0 := norm_eq_zero.mp hx
    simpa [hp0] using (normProfile_apply x γ).symm), by rintro rfl; simp [DirectSumSeq.norm_def]⟩
/-- Normed group structure on `DirectSumSeq Γ E X`. -/
noncomputable instance DirectSumSeq.instNormedAddCommGroup :
    NormedAddCommGroup (DirectSumSeq Γ E X) :=
  NormedAddCommGroup.ofCore DirectSumSeq.normedSpaceCore
/-- Normed `ℝ`-space structure on `DirectSumSeq Γ E X`. -/
noncomputable instance DirectSumSeq.instNormedSpace : NormedSpace ℝ (DirectSumSeq Γ E X) :=
  NormedSpace.ofCore DirectSumSeq.normedSpaceCore
/-- Completeness of `(⨁_{γ ∈ Γ} X_γ)_E` when every fiber `X_γ` is complete. -/
instance DirectSumSeq.instCompleteSpace [∀ γ, CompleteSpace (X γ)] :
    CompleteSpace (DirectSumSeq Γ E X) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun k ↦ (1 / 2 : ℝ) ^ k)
    (fun k ↦ pow_pos (by norm_num) k) fun u hu ↦ ?_
  let d : ℕ → DirectSumSeq Γ E X := fun k ↦ u (k + 1) - u k
  have hd : ∀ k, ‖d k‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [← dist_eq_norm]; exact (hu k (k + 1) k (Nat.le_succ k) le_rfl).le
  have hp_sum : Summable (fun k ↦ normProfile (d k)) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun k ↦
      (norm_normProfile (d k)).trans_le (hd k)
  have hc_sum : ∀ γ, Summable (fun k ↦ d k γ) := fun γ ↦
    Summable.of_norm_bounded ((seqEvalCLM Γ E γ).summable hp_sum) fun k ↦ by
      rw [seqEvalCLM_apply, normProfile_apply]
  let xlim : ∀ γ, X γ := fun γ ↦ u 0 γ + ∑' k, d k γ
  have hu_tele : ∀ K γ, u K γ = u 0 γ + ∑ k ∈ Finset.range K, d k γ := fun K γ ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      change u (K + 1) γ = u K γ + (u (K + 1) γ - u K γ); abel
  have hu_lim : ∀ γ, Tendsto (fun K ↦ u K γ) atTop (𝓝 (xlim γ)) := fun γ ↦
    (tendsto_const_nhds.add (hc_sum γ).hasSum.tendsto_sum_nat).congr fun K ↦ (hu_tele K γ).symm
  have hu_diff : ∀ K M γ, u (M + K) γ - u K γ = ∑ j ∈ Finset.range M, d (j + K) γ := fun K M γ ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih, Nat.succ_add]
      change u (M + K + 1) γ - u K γ = u (M + K) γ - u K γ + (u (M + K + 1) γ - u (M + K) γ); abel
  let t : ℕ → E := fun K ↦ ∑' j : ℕ, normProfile (d (j + K))
  have ht_sum : ∀ K, Summable (fun j ↦ normProfile (d (j + K))) := fun K ↦
    hp_sum.comp_injective (add_left_injective K)
  have htail : ∀ K γ, ‖xlim γ - u K γ‖ ≤ t K γ := fun K γ ↦ by
    refine le_of_tendsto_of_tendsto
      ((((hu_lim γ).comp (tendsto_add_atTop_nat K)).sub_const (u K γ)).norm)
      (by simpa using ((seqEvalCLM Γ E γ).hasSum (ht_sum K).hasSum).tendsto_sum_nat)
      (Eventually.of_forall fun M ↦ ?_)
    dsimp only [Function.comp_def]; rw [hu_diff K M γ]; exact norm_sum_le _ _
  have ht_nn : ∀ K γ, 0 ≤ t K γ := fun K γ ↦ by
    have h : HasSum (fun j ↦ normProfile (d (j + K)) γ) (t K γ) := by
      simpa using (seqEvalCLM Γ E γ).hasSum (ht_sum K).hasSum
    exact h.tsum_eq ▸ tsum_nonneg fun j ↦ by simp
  let x : DirectSumSeq Γ E X := ⟨xlim, exists_norm_seq_of_le (t 0 + normProfile (u 0)) xlim
    fun γ ↦ by
      rw [coe_add, normProfile_apply, abs_of_nonneg (add_nonneg (ht_nn 0 γ) (norm_nonneg (u 0 γ)))]
      exact (sub_add_cancel (xlim γ) (u 0 γ) ▸ norm_add_le _ _).trans
        (add_le_add_left (htail 0 γ) _)⟩
  have ht_norm : ∀ K, ‖t K‖ ≤ (1 / 2 : ℝ) ^ K * 2 := fun K ↦ by
    have hg : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + K)) := by
      simp_rw [pow_add]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    have htsum : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + K) = (1 / 2 : ℝ) ^ K * 2 := by
      simp_rw [pow_add]; rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    refine le_of_tendsto_of_tendsto (ht_sum K).hasSum.tendsto_sum_nat.norm
      (htsum ▸ hg.hasSum.tendsto_sum_nat) (Eventually.of_forall fun _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          (norm_normProfile _).trans_le (hd (j + K))))
  refine ⟨x, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (g := fun K ↦ (1 / 2 : ℝ) ^ K * 2) (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) ?_⟩
  · rw [DirectSumSeq.norm_def]; refine (norm_le_of_abs_le (Γ := Γ) fun γ ↦ ?_).trans (ht_norm K)
    rw [normProfile_apply, DirectSumSeq.sub_apply, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (ht_nn K γ), norm_sub_rev]; exact htail K γ
  · have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (2 : ℝ)
    rwa [zero_mul] at h0

/-- Continuous coordinate projection `π_γ : (⨁ X_γ)_E →L[ℝ] X_γ`. -/
noncomputable def coordProj (γ : Γ) : DirectSumSeq Γ E X →L[ℝ] X γ :=
  ({ toFun := fun x ↦ x γ, map_add' := fun x y ↦ DirectSumSeq.add_apply x y γ,
     map_smul' := fun c x ↦ DirectSumSeq.smul_apply c x γ } :
    DirectSumSeq Γ E X →ₗ[ℝ] X γ).mkContinuous ‖seqSingle Γ E γ‖⁻¹ fun x ↦ by
    rw [inv_mul_eq_div, le_div_iff₀ (norm_seqSingle_pos (Γ := Γ) (E := E) γ)]
    exact norm_apply_mul_norm_seqSingle_le x γ
@[simp, grind =] theorem coordProj_apply (γ : Γ) (x : DirectSumSeq Γ E X) :
    coordProj (E := E) (X := X) γ x = x γ := by rfl
theorem norm_coordProj_le (γ : Γ) : ‖coordProj (E := E) (X := X) γ‖ ≤ ‖seqSingle Γ E γ‖⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (norm_nonneg _)) _

private noncomputable def singleCoord (X : Γ → Type*) [∀ γ, Zero (X γ)] (γ : Γ) (v : X γ)
    (γ' : Γ) : X γ' := by classical exact if h : γ' = γ then h ▸ v else 0
private lemma singleCoord_eq (X : Γ → Type*) [∀ γ, Zero (X γ)] (γ γ' : Γ) [Decidable (γ' = γ)]
    (v : X γ) : singleCoord X γ v γ' = if h : γ' = γ then h ▸ v else 0 := by
  dsimp [singleCoord]; split_ifs <;> rfl

/-- Continuous coordinate embedding `j_γ : X_γ →L[ℝ] (⨁ X_γ)_E` sending `v` to `v ⊗ e_γ`. -/
noncomputable def coordEmbed (γ : Γ) : X γ →L[ℝ] DirectSumSeq Γ E X :=
  let toSeq (v : X γ) : DirectSumSeq Γ E X := ⟨singleCoord X γ v, ‖v‖ • seqSingle Γ E γ, fun γ' ↦ by
    classical
    rw [coe_smul, seqSingle_apply, singleCoord_eq]; split_ifs with h <;> [subst h; skip] <;> simp⟩
  ({ toFun := toSeq
     map_add' := fun v w ↦ DirectSumSeq.ext (funext fun γ' ↦ by
       classical
       change singleCoord X γ (v + w) γ' = singleCoord X γ v γ' + singleCoord X γ w γ'
       rw [singleCoord_eq, singleCoord_eq, singleCoord_eq]
       split_ifs with h <;> [subst h; skip] <;> simp)
     map_smul' := fun c v ↦ DirectSumSeq.ext (funext fun γ' ↦ by
       classical
       change singleCoord X γ (c • v) γ' = c • singleCoord X γ v γ'
       rw [singleCoord_eq, singleCoord_eq]; split_ifs with h <;> [subst h; skip] <;> simp) } :
    X γ →ₗ[ℝ] DirectSumSeq Γ E X).mkContinuous ‖seqSingle Γ E γ‖ fun v ↦ by
    have hp : normProfile (toSeq v) = ‖v‖ • seqSingle Γ E γ :=
      IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ' ↦ by
        classical
        rw [normProfile_apply, coe_smul, seqSingle_apply]
        change ‖singleCoord X γ v γ'‖ = _; rw [singleCoord_eq]
        split_ifs with h <;> [subst h; skip] <;> simp
    change ‖toSeq v‖ ≤ ‖seqSingle Γ E γ‖ * ‖v‖
    rw [DirectSumSeq.norm_def, hp, norm_smul, Real.norm_of_nonneg (norm_nonneg v), mul_comm]

@[simp, grind =] theorem coordEmbed_apply_self (γ : Γ) (v : X γ) :
    coordEmbed (E := E) (X := X) γ v γ = v := by
  classical
  change singleCoord X γ v γ = v; simp [singleCoord_eq]
theorem coordEmbed_apply_ne {γ γ' : Γ} (v : X γ) (h : γ' ≠ γ) :
    coordEmbed (E := E) (X := X) γ v γ' = 0 := by
  classical
  change singleCoord X γ v γ' = 0; simp [singleCoord_eq, h]
theorem coordEmbed_apply (γ γ' : Γ) [Decidable (γ' = γ)] (v : X γ) :
    coordEmbed (E := E) (X := X) γ v γ' = if h : γ' = γ then h ▸ v else 0 :=
  singleCoord_eq X γ γ' v
@[simp, grind =] theorem normProfile_coordEmbed (γ : Γ) (v : X γ) :
    normProfile (coordEmbed (E := E) (X := X) γ v) = ‖v‖ • seqSingle Γ E γ :=
  IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ' ↦ by
    classical
    rw [normProfile_apply, coordEmbed_apply, coe_smul, seqSingle_apply]
    split_ifs with h <;> [subst h; skip] <;> simp
@[simp, grind =] theorem norm_coordEmbed_apply (γ : Γ) (v : X γ) :
    ‖coordEmbed (E := E) (X := X) γ v‖ = ‖v‖ * ‖seqSingle Γ E γ‖ := by
  rw [DirectSumSeq.norm_def, normProfile_coordEmbed, norm_smul, Real.norm_of_nonneg (norm_nonneg v)]
theorem norm_coordEmbed_le (γ : Γ) : ‖coordEmbed (E := E) (X := X) γ‖ ≤ ‖seqSingle Γ E γ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    rw [norm_coordEmbed_apply, mul_comm]
@[simp, grind =] theorem coordProj_comp_coordEmbed_self (γ : Γ) :
    (coordProj (E := E) (X := X) γ).comp (coordEmbed γ) = ContinuousLinearMap.id ℝ (X γ) := by
  ext1 v; simp
theorem coordProj_comp_coordEmbed_ne {γ γ' : Γ} (h : γ' ≠ γ) :
    (coordProj (E := E) (X := X) γ').comp (coordEmbed γ) = 0 := by
  ext1 v; simp [coordEmbed_apply_ne v h]

/-- Normalized isometric coordinate embedding `v ↦ ‖seqSingle Γ E γ‖⁻¹ • coordEmbed γ v`. -/
noncomputable def coordEmbedNormedLI (γ : Γ) : X γ →ₗᵢ[ℝ] DirectSumSeq Γ E X where
  toLinearMap := ‖seqSingle Γ E γ‖⁻¹ • (coordEmbed (E := E) (X := X) γ).toLinearMap
  norm_map' v := by
    have hpos := norm_seqSingle_pos (Γ := Γ) (E := E) γ
    change ‖‖seqSingle Γ E γ‖⁻¹ • coordEmbed (E := E) (X := X) γ v‖ = ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), norm_coordEmbed_apply,
      mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
@[simp, grind =] theorem coordEmbedNormedLI_apply (γ : Γ) (v : X γ) :
    coordEmbedNormedLI (E := E) (X := X) γ v =
      ‖seqSingle Γ E γ‖⁻¹ • coordEmbed (E := E) (X := X) γ v := by rfl

/-- Isometric embedding `j_E : E →ₗᵢ[ℝ] (⨁ X_γ)_E` associated to unit vectors `u : ∀ γ, X γ`. -/
noncomputable def seqEmbed (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) : E →ₗᵢ[ℝ] DirectSumSeq Γ E X :=
  let toSeq (a : E) : DirectSumSeq Γ E X := ⟨fun γ ↦ a γ • u γ, seqAbs Γ E a, fun γ ↦ by
    rw [seqAbs_apply, norm_smul, hu γ, mul_one, Real.norm_eq_abs]⟩
  { toFun := toSeq
    map_add' := fun a b ↦ DirectSumSeq.ext (funext fun γ ↦ by
      change (a + b) γ • u γ = a γ • u γ + b γ • u γ; rw [coe_add, add_smul])
    map_smul' := fun c a ↦ DirectSumSeq.ext (funext fun γ ↦ by
      change (c • a) γ • u γ = c • (a γ • u γ); rw [coe_smul, mul_smul])
    norm_map' := fun a ↦ by
      have hp : normProfile (toSeq a) = seqAbs Γ E a :=
        IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
          rw [normProfile_apply, seqAbs_apply]; change ‖a γ • u γ‖ = |a γ|
          rw [norm_smul, hu γ, mul_one, Real.norm_eq_abs]
      change ‖toSeq a‖ = ‖a‖; rw [DirectSumSeq.norm_def, hp, norm_seqAbs] }
@[simp, grind =] theorem seqEmbed_apply (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) (a : E) (γ : Γ) :
    seqEmbed (E := E) u hu a γ = a γ • u γ := by rfl
@[simp, grind =] theorem normProfile_seqEmbed (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) (a : E) :
    normProfile (seqEmbed (E := E) u hu a) = seqAbs Γ E a :=
  IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by simp [norm_smul, hu γ]

private lemma abs_dual_apply_le (f : ∀ γ, StrongDual ℝ (X γ)) (hf : ∀ γ, ‖f γ‖ ≤ 1)
    (x : DirectSumSeq Γ E X) (γ : Γ) : |f γ (x γ)| ≤ |normProfile x γ| := by
  rw [normProfile_apply, abs_of_nonneg (norm_nonneg (x γ)), ← Real.norm_eq_abs]
  exact ((f γ).le_opNorm (x γ)).trans (mul_le_of_le_one_left (norm_nonneg _) (hf γ))

/-- Contractive linear retraction `(⨁ X_γ)_E →L[ℝ] E` induced by sub-unit dual functionals. -/
noncomputable def seqRetract (f : ∀ γ, StrongDual ℝ (X γ)) (hf : ∀ γ, ‖f γ‖ ≤ 1) :
    DirectSumSeq Γ E X →L[ℝ] E :=
  let hs (x : DirectSumSeq Γ E X) :=
    IsBanachSequenceSpace.solid (normProfile x) (fun γ ↦ f γ (x γ)) (abs_dual_apply_le f hf x)
  ({ toFun := fun x ↦ (hs x).choose
     map_add' := fun x y ↦ IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
       rw [(hs (x + y)).choose_spec.1 γ, coe_add, (hs x).choose_spec.1 γ, (hs y).choose_spec.1 γ]
       simp
     map_smul' := fun c x ↦ IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
       rw [(hs (c • x)).choose_spec.1 γ, RingHom.id_apply, coe_smul, (hs x).choose_spec.1 γ]
       simp } : DirectSumSeq Γ E X →ₗ[ℝ] E).mkContinuous 1 fun x ↦ by
    simpa using (hs x).choose_spec.2

@[simp, grind =] theorem seqRetract_apply (f : ∀ γ, StrongDual ℝ (X γ)) (hf : ∀ γ, ‖f γ‖ ≤ 1)
    (x : DirectSumSeq Γ E X) (γ : Γ) : seqRetract (E := E) f hf x γ = f γ (x γ) :=
  (IsBanachSequenceSpace.solid (normProfile x) (fun γ' ↦ f γ' (x γ'))
    (abs_dual_apply_le f hf x)).choose_spec.1 γ
theorem norm_seqRetract_apply_le (f : ∀ γ, StrongDual ℝ (X γ)) (hf : ∀ γ, ‖f γ‖ ≤ 1)
    (x : DirectSumSeq Γ E X) : ‖seqRetract (E := E) f hf x‖ ≤ ‖x‖ :=
  norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
    rw [seqRetract_apply]; exact abs_dual_apply_le f hf x γ
theorem norm_seqRetract_le (f : ∀ γ, StrongDual ℝ (X γ)) (hf : ∀ γ, ‖f γ‖ ≤ 1) :
    ‖seqRetract (E := E) f hf‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using norm_seqRetract_apply_le f hf x
theorem seqRetract_seqEmbed (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) (f : ∀ γ, StrongDual ℝ (X γ))
    (hf : ∀ γ, ‖f γ‖ ≤ 1) (hfu : ∀ γ, f γ (u γ) = 1) (a : E) :
    seqRetract (E := E) f hf (seqEmbed u hu a) = a :=
  IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
    rw [seqRetract_apply, seqEmbed_apply, map_smul, hfu γ, smul_eq_mul, mul_one]

/-- Every isometric copy `seqEmbed u hu` of `E` inside `(⨁ X_γ)_E` admits a norm-one linear
left inverse, making `seqEmbed u hu (E)` a `1`-complemented subspace. -/
theorem exists_seqRetract_leftInverse (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) :
    ∃ P : DirectSumSeq Γ E X →L[ℝ] E, ‖P‖ ≤ 1 ∧ ∀ a : E, P (seqEmbed u hu a) = a := by
  have hf_ex : ∀ γ : Γ, ∃ f : StrongDual ℝ (X γ), ‖f‖ = 1 ∧ f (u γ) = 1 := fun γ ↦ by
    obtain ⟨f, hfn, hfu⟩ := exists_dual_vector ℝ (u γ) (by rw [hu γ]; exact one_ne_zero)
    exact ⟨f, hfn, hfu.trans (hu γ)⟩
  choose f hfn hfu using hf_ex
  exact ⟨seqRetract f fun γ ↦ (hfn γ).le, norm_seqRetract_le f _, seqRetract_seqEmbed u hu f _ hfu⟩

private noncomputable def restrictCoord (X : Γ → Type*) [∀ γ, Zero (X γ)] (S : Set Γ)
    (x : ∀ γ, X γ) (γ : Γ) : X γ := by classical exact if γ ∈ S then x γ else 0
private lemma restrictCoord_eq (X : Γ → Type*) [∀ γ, Zero (X γ)] (S : Set Γ) (x : ∀ γ, X γ)
    (γ : Γ) [Decidable (γ ∈ S)] : restrictCoord X S x γ = if γ ∈ S then x γ else 0 := by
  dsimp [restrictCoord]; split_ifs <;> rfl

/-- Contractive coordinate cutoff projection onto `S : Set Γ` on `DirectSumSeq Γ E X`. -/
noncomputable def directSumRestrictCLM (S : Set Γ) :
    DirectSumSeq Γ E X →L[ℝ] DirectSumSeq Γ E X :=
  let toSeq (x : DirectSumSeq Γ E X) : DirectSumSeq Γ E X :=
    ⟨restrictCoord X S x, seqRestrictCLM Γ E S (normProfile x), fun γ ↦ by
      classical rw [seqRestrictCLM_apply, normProfile_apply, restrictCoord_eq]; split_ifs <;> simp⟩
  ({ toFun := toSeq
     map_add' := fun x y ↦ DirectSumSeq.ext (funext fun γ ↦ by
       classical
       change restrictCoord X S (x + y) γ = restrictCoord X S x γ + restrictCoord X S y γ
       rw [restrictCoord_eq, restrictCoord_eq, restrictCoord_eq]; split_ifs <;> simp)
     map_smul' := fun c x ↦ DirectSumSeq.ext (funext fun γ ↦ by
       classical
       change restrictCoord X S (c • x) γ = c • restrictCoord X S x γ
       rw [restrictCoord_eq, restrictCoord_eq]; split_ifs <;> simp) } :
    DirectSumSeq Γ E X →ₗ[ℝ] DirectSumSeq Γ E X).mkContinuous 1 fun x ↦ by
    have hp : normProfile (toSeq x) = seqRestrictCLM Γ E S (normProfile x) :=
      IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
        classical
        rw [normProfile_apply, seqRestrictCLM_apply, normProfile_apply]
        change ‖restrictCoord X S x γ‖ = _; rw [restrictCoord_eq]; split_ifs <;> simp
    change ‖toSeq x‖ ≤ 1 * ‖x‖; rw [one_mul, DirectSumSeq.norm_def, hp, ← norm_normProfile x]
    exact norm_seqRestrictCLM_apply_le (Γ := Γ) S (normProfile x)

@[simp, grind =] theorem directSumRestrictCLM_apply (S : Set Γ) (x : DirectSumSeq Γ E X) (γ : Γ)
    [Decidable (γ ∈ S)] :
    directSumRestrictCLM (E := E) (X := X) S x γ = if γ ∈ S then x γ else 0 :=
  restrictCoord_eq X S x γ
theorem directSumRestrictCLM_apply_of_mem {S : Set Γ} (x : DirectSumSeq Γ E X) {γ : Γ}
    (h : γ ∈ S) : directSumRestrictCLM (E := E) (X := X) S x γ = x γ := by classical simp [h]
theorem directSumRestrictCLM_apply_of_notMem {S : Set Γ} (x : DirectSumSeq Γ E X) {γ : Γ}
    (h : γ ∉ S) : directSumRestrictCLM (E := E) (X := X) S x γ = 0 := by classical simp [h]
@[simp, grind =] theorem normProfile_directSumRestrictCLM (S : Set Γ) (x : DirectSumSeq Γ E X) :
    normProfile (directSumRestrictCLM (E := E) (X := X) S x) =
      seqRestrictCLM Γ E S (normProfile x) :=
  IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
    classical
    rw [normProfile_apply, directSumRestrictCLM_apply, seqRestrictCLM_apply, normProfile_apply]
    split_ifs <;> simp
theorem norm_directSumRestrictCLM_eq (S : Set Γ) (x : DirectSumSeq Γ E X) :
    ‖directSumRestrictCLM (E := E) (X := X) S x‖ = ‖seqRestrictCLM Γ E S (normProfile x)‖ := by
  rw [DirectSumSeq.norm_def, normProfile_directSumRestrictCLM]
theorem norm_directSumRestrictCLM_apply_le (S : Set Γ) (x : DirectSumSeq Γ E X) :
    ‖directSumRestrictCLM (E := E) (X := X) S x‖ ≤ ‖x‖ := by
  rw [norm_directSumRestrictCLM_eq]; exact norm_seqRestrictCLM_apply_le S (normProfile x)

theorem directSumRestrictCLM_add_compl (S : Set Γ) :
    directSumRestrictCLM (E := E) (X := X) S + directSumRestrictCLM Sᶜ =
      ContinuousLinearMap.id ℝ (DirectSumSeq Γ E X) := by
  classical
  ext1 x; refine DirectSumSeq.ext (funext fun γ ↦ ?_)
  simp only [FunLike.coe_add, Pi.add_apply, DirectSumSeq.add_apply, directSumRestrictCLM_apply,
    Set.mem_compl_iff, ContinuousLinearMap.id_apply]; split_ifs <;> simp

/-- Cutoff onto a finite set `F : Finset Γ` expands as a finite sum of coordinate embeddings. -/
theorem directSumRestrictCLM_finset_eq_sum (F : Finset Γ) (x : DirectSumSeq Γ E X) :
    directSumRestrictCLM (E := E) (X := X) (F : Set Γ) x = ∑ γ ∈ F, coordEmbed γ (x γ) := by
  classical
  refine DirectSumSeq.ext (funext fun γ' ↦ ?_)
  rw [directSumRestrictCLM_apply, DirectSumSeq.sum_apply]
  simp only [Finset.mem_coe, coordEmbed_apply]
  by_cases h : γ' ∈ F
  · simp only [h, ↓reduceIte]; rw [Finset.sum_eq_single γ']
    exacts [by simp, fun b _ hb ↦ by simp [hb.symm], fun h' ↦ absurd h h']
  · simp only [h, ↓reduceIte]; symm
    exact Finset.sum_eq_zero fun b hb ↦ by simp [show γ' ≠ b from fun hEq ↦ h (hEq ▸ hb)]

/-- Decreasing subset cutoffs with empty intersection vanish in norm on `(⨁ X_γ)_E` when `E` is
order continuous. -/
theorem tendsto_directSumRestrictCLM_of_antitone_iInter_empty (hOC : IsSeqOrderContinuous Γ E)
    (x : DirectSumSeq Γ E X) {S : ℕ → Set Γ} (hS_anti : Antitone S) (hS_empty : (⋂ n, S n) = ∅) :
    Tendsto (fun n ↦ ‖directSumRestrictCLM (E := E) (X := X) (S n) x‖) atTop (𝓝 0) := by
  simp_rw [norm_directSumRestrictCLM_eq]
  exact tendsto_seqRestrictCLM_of_antitone_iInter_empty hOC (normProfile x) hS_anti hS_empty

/-- Over `[Countable Γ]`, order continuity of `E` yields an increasing exhaustion by finite sets
whose coordinate cutoffs converge in norm to the identity on `(⨁ X_γ)_E`. -/
theorem exists_finset_exhaustion_tendsto_directSumSeq [Countable Γ]
    (hOC : IsSeqOrderContinuous Γ E) :
    ∃ F : ℕ → Finset Γ, Monotone F ∧ (⋃ n, (F n : Set Γ)) = Set.univ ∧ ∀ x : DirectSumSeq Γ E X,
      Tendsto (fun n ↦ directSumRestrictCLM (E := E) (X := X) (F n : Set Γ) x) atTop (𝓝 x) := by
  obtain ⟨F, hF_mono, hF_univ⟩ := exists_finset_exhaustion Γ
  have hS_anti : Antitone (fun n ↦ (F n : Set Γ)ᶜ) := fun _ _ h ↦
    Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (hF_mono h))
  have hS_empty : (⋂ n, (F n : Set Γ)ᶜ) = ∅ := by rw [← Set.compl_iUnion, hF_univ, Set.compl_univ]
  refine ⟨F, hF_mono, hF_univ, fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hcompl : ∀ n, ‖directSumRestrictCLM (E := E) (X := X) (F n : Set Γ) x - x‖ =
      ‖directSumRestrictCLM (E := E) (X := X) (F n : Set Γ)ᶜ x‖ := fun n ↦ by
    have hadd : directSumRestrictCLM (E := E) (X := X) (F n : Set Γ) x +
        directSumRestrictCLM (F n : Set Γ)ᶜ x = x :=
      congrArg (fun T : DirectSumSeq Γ E X →L[ℝ] DirectSumSeq Γ E X ↦ T x)
        (directSumRestrictCLM_add_compl (E := E) (X := X) (F n : Set Γ))
    have hsub : directSumRestrictCLM (E := E) (X := X) (F n : Set Γ) x - x =
        -directSumRestrictCLM (E := E) (X := X) (F n : Set Γ)ᶜ x := by
      nth_rw 2 [← hadd]; abel
    rw [hsub, norm_neg]
  simp_rw [hcompl]
  exact tendsto_directSumRestrictCLM_of_antitone_iInter_empty hOC x hS_anti hS_empty

end DirectSums

end Papers.arxiv_2411_09430
