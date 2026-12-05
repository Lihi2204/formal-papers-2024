module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Tolga M. Duman, "Capacity
   Bounds for the Poisson-Repeat Channel", arXiv:2410.02342 (v1),
   https://arxiv.org/abs/2410.02342. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02342.PoissonEntropy

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Block Entropy Identities, Asymptotic Conditioning Limits, and Capacity Attainment

Formalizes Section V Eqs. `\eqref{Hv}` and `\eqref{cond_ent}`, Section IV line 350 limits, and
compactness attainment of the single-block mutual information maximizer for $I(X^L; Y^{L'})$ in
Mohammad Kazemi and Tolga M. Duman, *Capacity Bounds for the Poisson-Repeat Channel*
(`arXiv:2410.02342v1`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Nat Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2410_02342

/-! ### Private `PMF` product, `PMF.pi`, and entropy helpers -/

section PrivateHelpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma summable_toReal_pmf {α : Type*} (μ : PMF α) : Summable fun a ↦ (μ a).toReal :=
  ENNReal.summable_toReal (f := μ) (by simp [μ.tsum_coe])

private lemma hasSum_one_toReal_pmf {α : Type*} (μ : PMF α) : HasSum (fun a ↦ (μ a).toReal) 1 :=
  (show (∑' a : α, (μ a).toReal) = 1 by
    rw [← ENNReal.tsum_toReal_eq (fun a ↦ μ.apply_ne_top a), μ.tsum_coe,
      ENNReal.toReal_one]) ▸ (summable_toReal_pmf μ).hasSum

private lemma toReal_pmf_le_one {α : Type*} (μ : PMF α) (a : α) : (μ a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one a)

private lemma pmf_eq_of_subsingleton {α : Type*} [Subsingleton α] (p q : PMF α) : p = q := by
  ext x
  have h1 : ∀ r : PMF α, r x = 1 := fun r ↦ by
    simpa [tsum_eq_single x (fun y hy ↦ False.elim (hy (Subsingleton.elim y x)))] using r.tsum_coe
  exact (h1 p).trans (h1 q).symm

private lemma countablePMFEntropyBase2_of_subsingleton {α : Type*} [Subsingleton α] (μ : PMF α) :
    countablePMFEntropyBase2 μ = 0 := by
  rw [countablePMFEntropyBase2_def]
  have h0 : ∀ x : α, Real.negMulLog (μ x).toReal = 0 := fun x ↦ by
    rw [pmf_eq_of_subsingleton μ (PMF.pure x)]; simp
  simp_rw [h0, tsum_zero, zero_div]

private lemma hasSum_negMulLog_pmfProd_inner {Y₁ Y₂ : Type*} (μ₁ : PMF Y₁) (μ₂ : PMF Y₂)
    (h₂ : Summable fun y₂ : Y₂ ↦ Real.negMulLog (μ₂ y₂).toReal) (y₁ : Y₁) :
    HasSum (fun y₂ : Y₂ ↦ Real.negMulLog (μ₁.prod μ₂ (y₁, y₂)).toReal)
      (Real.negMulLog (μ₁ y₁).toReal +
        (μ₁ y₁).toReal * ∑' y₂ : Y₂, Real.negMulLog (μ₂ y₂).toReal) := by
  have hpt : (fun y₂ : Y₂ ↦ Real.negMulLog (μ₁.prod μ₂ (y₁, y₂)).toReal) = fun y₂ : Y₂ ↦
      (μ₂ y₂).toReal * Real.negMulLog (μ₁ y₁).toReal +
        (μ₁ y₁).toReal * Real.negMulLog (μ₂ y₂).toReal :=
    funext fun y₂ ↦ by rw [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
  rw [hpt]
  simpa using ((hasSum_one_toReal_pmf μ₂).mul_right (Real.negMulLog (μ₁ y₁).toReal)).add
    (h₂.hasSum.mul_left (μ₁ y₁).toReal)

private lemma summable_negMulLog_pmfProd {Y₁ Y₂ : Type*} (μ₁ : PMF Y₁) (μ₂ : PMF Y₂)
    (h₁ : Summable fun y₁ : Y₁ ↦ Real.negMulLog (μ₁ y₁).toReal)
    (h₂ : Summable fun y₂ : Y₂ ↦ Real.negMulLog (μ₂ y₂).toReal) :
    Summable fun z : Y₁ × Y₂ ↦ Real.negMulLog (μ₁.prod μ₂ z).toReal := by
  rw [summable_prod_of_nonneg (fun z ↦
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_pmf_le_one (μ₁.prod μ₂) z))]
  refine ⟨fun y₁ ↦ (hasSum_negMulLog_pmfProd_inner μ₁ μ₂ h₂ y₁).summable, ?_⟩
  simp_rw [fun y₁ ↦ (hasSum_negMulLog_pmfProd_inner μ₁ μ₂ h₂ y₁).tsum_eq]
  exact h₁.add ((summable_toReal_pmf μ₁).mul_right _)

private lemma countablePMFEntropyBase2_pmfProd {Y₁ Y₂ : Type*} (μ₁ : PMF Y₁) (μ₂ : PMF Y₂)
    (h₁ : Summable fun y₁ : Y₁ ↦ Real.negMulLog (μ₁ y₁).toReal)
    (h₂ : Summable fun y₂ : Y₂ ↦ Real.negMulLog (μ₂ y₂).toReal) :
    countablePMFEntropyBase2 (μ₁.prod μ₂) =
      countablePMFEntropyBase2 μ₁ + countablePMFEntropyBase2 μ₂ := by
  rw [countablePMFEntropyBase2_def, (summable_negMulLog_pmfProd μ₁ μ₂ h₁ h₂).tsum_prod'
    (fun y₁ ↦ (hasSum_negMulLog_pmfProd_inner μ₁ μ₂ h₂ y₁).summable)]
  simp_rw [fun y₁ ↦ (hasSum_negMulLog_pmfProd_inner μ₁ μ₂ h₂ y₁).tsum_eq]
  have houter := h₁.hasSum.add
    ((hasSum_one_toReal_pmf μ₁).mul_right (∑' y₂ : Y₂, Real.negMulLog (μ₂ y₂).toReal))
  rw [one_mul] at houter
  rw [houter.tsum_eq, add_div, ← countablePMFEntropyBase2_def, ← countablePMFEntropyBase2_def]

private lemma pmfPi_succ_eq_map {Q : ℕ} {α : Fin (Q + 1) → Type*}
    (μ : ∀ i : Fin (Q + 1), PMF (α i)) :
    PMF.pi μ = (PMF.prod (μ 0) (PMF.pi fun i : Fin Q ↦ μ i.succ)).map (Fin.consEquiv α) := by
  classical
  ext x; rw [PMF.map_apply, tsum_eq_single ((Fin.consEquiv α).symm x)]
  · split_ifs with h
    · rw [PMF.prod_apply, Fin.consEquiv_symm_apply, PMF.pi_apply]
      exact Fin.prod_univ_succ (fun i : Fin (Q + 1) ↦ μ i (x i))
    · exact False.elim (h ((Fin.consEquiv α).apply_symm_apply x).symm)
  · intro z hz; split_ifs with h
    · exact False.elim (hz ((Fin.consEquiv α).symm_apply_eq.mpr h).symm)
    · rfl

private lemma pmfProd_eq_bind {α₁ α₂ : Type*} (p₁ : PMF α₁) (p₂ : PMF α₂) :
    PMF.prod p₁ p₂ = p₁.bind fun a₁ ↦ p₂.map fun a₂ ↦ (a₁, a₂) := by
  classical
  ext ⟨a₁, a₂⟩; rw [PMF.prod_apply, PMF.bind_apply, tsum_eq_single a₁]
  · rw [PMF.map_apply, tsum_eq_single a₂] <;> [simp; exact fun a₂' h ↦ by simp [h.symm]]
  · intro a₁' ha₁'
    have h0 : (p₂.map fun a₂' ↦ (a₁', a₂')) (a₁, a₂) = 0 := by
      rw [PMF.map_apply]
      have hne : ∀ a₂' : α₂, ¬ ((a₁, a₂) = (a₁', a₂')) := fun _ h ↦ ha₁' (Prod.mk.inj h).1.symm
      simp [hne]
    rw [h0, mul_zero]

private lemma pmfPi_map_comp {Q : ℕ} {α β : Fin Q → Type*}
    (μ : ∀ i : Fin Q, PMF (α i)) (f : ∀ i : Fin Q, α i → β i) :
    (PMF.pi μ).map (fun x i ↦ f i (x i)) = PMF.pi fun i ↦ (μ i).map (f i) := by
  induction Q with
  | zero => exact pmf_eq_of_subsingleton _ _
  | succ Q ih =>
    rw [pmfPi_succ_eq_map, pmfPi_succ_eq_map, PMF.map_comp]
    have hcomp : ((fun (x : ∀ i : Fin (Q + 1), α i) i ↦ f i (x i)) ∘ Fin.consEquiv α) =
        Fin.consEquiv β ∘ Prod.map (f 0) (fun x i ↦ f i.succ (x i)) :=
      funext fun ⟨_, _⟩ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    have hprod : (PMF.prod (μ 0) (PMF.pi fun i : Fin Q ↦ μ i.succ)).map
        (Prod.map (f 0) (fun x i ↦ f i.succ (x i))) =
        PMF.prod ((μ 0).map (f 0))
          ((PMF.pi fun i : Fin Q ↦ μ i.succ).map (fun x i ↦ f i.succ (x i))) := by
      rw [pmfProd_eq_bind, pmfProd_eq_bind, PMF.map_bind, PMF.bind_map]
      exact congrArg ((μ 0).bind ·)
        (funext fun _ ↦ by simp only [Function.comp_apply, PMF.map_comp]; rfl)
    rw [hcomp, ← PMF.map_comp, hprod, ih]

private lemma pmfPi_map_eval {Q : ℕ} {α : Fin Q → Type*}
    (μ : ∀ i : Fin Q, PMF (α i)) (i : Fin Q) : (PMF.pi μ).map (fun x ↦ x i) = μ i := by
  induction Q with
  | zero => exact Fin.elim0 i
  | succ Q ih =>
    rw [pmfPi_succ_eq_map, PMF.map_comp]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change ((PMF.prod (μ 0) (PMF.pi fun k : Fin Q ↦ μ k.succ)).map Prod.fst) = μ 0
      rw [pmfProd_eq_bind, PMF.map_bind]
      exact (congrArg ((μ 0).bind ·) (funext fun a₁ ↦ by
        rw [PMF.map_comp]; exact PMF.map_const _ a₁)).trans (PMF.bind_pure _)
    · have hsnd : (PMF.prod (μ 0) (PMF.pi fun k : Fin Q ↦ μ k.succ)).map Prod.snd =
          PMF.pi fun k : Fin Q ↦ μ k.succ := by
        rw [pmfProd_eq_bind, PMF.map_bind]
        exact (congrArg ((μ 0).bind ·) (funext fun _ ↦ by
          rw [PMF.map_comp]; exact PMF.map_id _)).trans (PMF.bind_const _ _)
      change ((PMF.prod (μ 0) (PMF.pi fun k : Fin Q ↦ μ k.succ)).map
        ((fun y : ∀ k : Fin Q, α k.succ ↦ y j) ∘ Prod.snd)) = μ j.succ
      rw [← PMF.map_comp, hsnd, ih]

private lemma pmfProd_bind_prod {α₁ α₂ β₁ β₂ : Type*}
    (p₁ : PMF α₁) (p₂ : PMF α₂) (K₁ : α₁ → PMF β₁) (K₂ : α₂ → PMF β₂) :
    (PMF.prod p₁ p₂).bind (fun z ↦ PMF.prod (K₁ z.1) (K₂ z.2)) =
      PMF.prod (p₁.bind K₁) (p₂.bind K₂) := by
  ext ⟨b₁, b₂⟩
  rw [PMF.bind_apply, tsum_prod', PMF.prod_apply, PMF.bind_apply, PMF.bind_apply]
  simp_rw [PMF.prod_apply, mul_mul_mul_comm _ (p₂ _), ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private lemma pmfPi_bind_pi {Q : ℕ} {α β : Fin Q → Type*}
    (q : ∀ i : Fin Q, PMF (α i)) (W : ∀ i : Fin Q, α i → PMF (β i)) :
    (PMF.pi q).bind (fun x ↦ PMF.pi fun i ↦ W i (x i)) = PMF.pi fun i ↦ (q i).bind (W i) := by
  induction Q with
  | zero => exact pmf_eq_of_subsingleton _ _
  | succ Q ih =>
    rw [pmfPi_succ_eq_map, PMF.bind_map, pmfPi_succ_eq_map (fun i ↦ (q i).bind (W i))]
    change ((PMF.prod (q 0) (PMF.pi fun i : Fin Q ↦ q i.succ)).bind
        fun z ↦ PMF.pi fun i : Fin (Q + 1) ↦ W i (Fin.consEquiv α z i)) = _
    have hbody : (fun z : α 0 × (∀ i : Fin Q, α i.succ) ↦
        PMF.pi fun i : Fin (Q + 1) ↦ W i (Fin.consEquiv α z i)) = fun z ↦
          (PMF.prod (W 0 z.1) (PMF.pi fun i : Fin Q ↦ W i.succ (z.2 i))).map (Fin.consEquiv β) :=
      funext fun z ↦ by rw [pmfPi_succ_eq_map]; rfl
    rw [hbody, ← PMF.map_bind, pmfProd_bind_prod (K₁ := W 0)
      (K₂ := fun (y : ∀ i : Fin Q, α i.succ) ↦ PMF.pi fun i : Fin Q ↦ W i.succ (y i)), ih]

private lemma summable_negMulLog_map_snd {Y V : Type*} (Q : PMF (Y × V))
    (hQ_ent : Summable fun z : Y × V ↦ Real.negMulLog (Q z).toReal) :
    Summable fun v : V ↦ Real.negMulLog ((Q.map Prod.snd) v).toReal := by
  have hfst := summable_negMulLog_map_fst (Q.map Prod.swap)
    (summable_negMulLog_map_of_injective Q Prod.swap_injective hQ_ent)
  rwa [PMF.map_comp] at hfst

private lemma summable_pi_prod_of_nonneg {Q : ℕ} (g : Fin Q → ℕ → ℝ)
    (hg_nn : ∀ i k, 0 ≤ g i k) (hg_sum : ∀ i, Summable (g i)) :
    Summable fun v : Fin Q → ℕ ↦ ∏ i : Fin Q, g i (v i) := by
  induction Q with
  | zero => exact Summable.of_finite
  | succ Q ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (Q + 1) ↦ ℕ)).summable_iff]
    refine ((hg_sum 0).mul_of_nonneg (ih (fun i ↦ g i.succ) (fun i ↦ hg_nn i.succ)
      (fun i ↦ hg_sum i.succ)) (hg_nn 0)
      (fun v ↦ Finset.prod_nonneg fun i _ ↦ hg_nn i.succ (v i))).congr fun ⟨k, v⟩ ↦ ?_
    exact (Fin.prod_univ_succ fun i : Fin (Q + 1) ↦ g i (Fin.cons (α := fun _ ↦ ℕ) k v i)).symm

end PrivateHelpers

/-! ### Part 1: Genuine Section V Eq. `\eqref{Hv}` (multi-block side-information entropy) -/

section MultiBlockSideInfoEntropy

/-- Joint distribution $\mathrm{Po}(L\lambda)^{\otimes Q}$ of $Q$ block lengths (`\eqref{Hv}`). -/
def prcSideInfoJointPMF (lam : ℝ≥0) (L Q : ℕ) : PMF (Fin Q → ℕ) :=
  PMF.pi fun _ : Fin Q ↦ poissonPMF ((L : ℝ≥0) * lam)

/-- Definitional unfolding of `prcSideInfoJointPMF`. -/
lemma prcSideInfoJointPMF_def (lam : ℝ≥0) (L Q : ℕ) :
    prcSideInfoJointPMF lam L Q = PMF.pi fun _ : Fin Q ↦ poissonPMF ((L : ℝ≥0) * lam) := rfl

/-- Pointwise evaluation of `prcSideInfoJointPMF lam L Q` at `v : Fin Q → ℕ`. -/
@[simp, grind =]
theorem prcSideInfoJointPMF_apply (lam : ℝ≥0) (L Q : ℕ) (v : Fin Q → ℕ) :
    prcSideInfoJointPMF lam L Q v = ∏ i : Fin Q, poissonPMF ((L : ℝ≥0) * lam) (v i) :=
  PMF.pi_apply _ v

/-- Real-valued pointwise evaluation of `prcSideInfoJointPMF lam L Q` at `v : Fin Q → ℕ`. -/
theorem toReal_prcSideInfoJointPMF_apply (lam : ℝ≥0) (L Q : ℕ) (v : Fin Q → ℕ) :
    (prcSideInfoJointPMF lam L Q v).toReal =
      ∏ i : Fin Q, (poissonPMF ((L : ℝ≥0) * lam) (v i)).toReal := by
  rw [prcSideInfoJointPMF_apply, ENNReal.toReal_prod]

/-- Summability of the base-$2$ Shannon entropy series of `PMF.pi μ`. -/
theorem summable_negMulLog_pi {Q : ℕ} {α : Fin Q → Type*} (μ : ∀ i : Fin Q, PMF (α i))
    (h : ∀ i, Summable fun a ↦ Real.negMulLog (μ i a).toReal) :
    Summable fun x : ∀ i, α i ↦ Real.negMulLog (PMF.pi μ x).toReal := by
  induction Q with
  | zero => exact Summable.of_finite
  | succ Q ih =>
    rw [pmfPi_succ_eq_map]
    refine summable_negMulLog_map_of_injective _ (Fin.consEquiv α).injective ?_
    exact summable_negMulLog_pmfProd (μ 0) (PMF.pi fun i : Fin Q ↦ μ i.succ)
      (h 0) (ih (fun i ↦ μ i.succ) (fun i ↦ h i.succ))

/-- Additivity of countable base-$2$ Shannon entropy on `PMF.pi`. -/
theorem countablePMFEntropyBase2_pi {Q : ℕ} {α : Fin Q → Type*} (μ : ∀ i : Fin Q, PMF (α i))
    (h : ∀ i, Summable fun a ↦ Real.negMulLog (μ i a).toReal) :
    countablePMFEntropyBase2 (PMF.pi μ) = ∑ i : Fin Q, countablePMFEntropyBase2 (μ i) := by
  induction Q with
  | zero => rw [countablePMFEntropyBase2_of_subsingleton]; simp
  | succ Q ih =>
    have htail_sum := summable_negMulLog_pi (fun i : Fin Q ↦ μ i.succ) (fun i ↦ h i.succ)
    rw [pmfPi_succ_eq_map, countablePMFEntropyBase2_map_of_injective _ (Fin.consEquiv α).injective,
      countablePMFEntropyBase2_pmfProd _ _ (h 0) htail_sum,
      ih (fun i ↦ μ i.succ) (fun i ↦ h i.succ), Fin.sum_univ_succ]

/-- Summability of the joint Shannon entropy series of `prcSideInfoJointPMF lam L Q`. -/
theorem summable_negMulLog_prcSideInfoJointPMF (lam : ℝ≥0) (L Q : ℕ) :
    Summable fun v : Fin Q → ℕ ↦ Real.negMulLog (prcSideInfoJointPMF lam L Q v).toReal :=
  summable_negMulLog_pi (fun _ : Fin Q ↦ poissonPMF ((L : ℝ≥0) * lam))
    fun _ ↦ summable_negMulLog_poissonPMF ((L : ℝ≥0) * lam)

/-- **Section V, Eq. `\eqref{Hv}` (sum form)**: $H(V^Q) = \sum_{i=1}^Q H(V_i)$. -/
theorem countablePMFEntropyBase2_prcSideInfoJointPMF_eq_sum (lam : ℝ≥0) (L Q : ℕ) :
    countablePMFEntropyBase2 (prcSideInfoJointPMF lam L Q) =
      ∑ _ : Fin Q, poissonEntropyBase2 ((L : ℝ≥0) * lam) :=
  (congrArg countablePMFEntropyBase2 (prcSideInfoJointPMF_def lam L Q)).trans
    (countablePMFEntropyBase2_pi _ fun _ ↦ summable_negMulLog_poissonPMF ((L : ℝ≥0) * lam))

/-- **Section V, Eq. `\eqref{Hv}` (product form)**: $H(V^Q) = Q \cdot H(Z_{L\lambda})$. -/
theorem countablePMFEntropyBase2_prcSideInfoJointPMF (lam : ℝ≥0) (L Q : ℕ) :
    countablePMFEntropyBase2 (prcSideInfoJointPMF lam L Q) =
      (Q : ℝ) * poissonEntropyBase2 ((L : ℝ≥0) * lam) := by
  rw [countablePMFEntropyBase2_prcSideInfoJointPMF_eq_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Per-bit side-information entropy rate identity (Section V, Eq. `\eqref{Hv}`). -/
theorem sideInfo_block_entropy_rate (lam : ℝ≥0) {Q : ℕ} (hQ : 0 < Q) (L : ℕ) :
    countablePMFEntropyBase2 (prcSideInfoJointPMF lam L Q) / ((Q * L : ℕ) : ℝ) =
      poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ) := by
  rw [countablePMFEntropyBase2_prcSideInfoJointPMF, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr hQ).ne']

/-- Asymptotic limit of the side-information block entropy rate (Section V, Eq. `\eqref{Hv}`). -/
theorem tendsto_sideInfo_block_entropy_rate (lam : ℝ≥0) (L : ℕ) :
    Tendsto
      (fun Q : ℕ ↦ countablePMFEntropyBase2 (prcSideInfoJointPMF lam L Q) / ((Q * L : ℕ) : ℝ))
      atTop (𝓝 (poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Q hQ
  exact (sideInfo_block_entropy_rate lam hQ L).symm

end MultiBlockSideInfoEntropy

/-! ### Part 2: Genuine Section V Eq. `\eqref{cond_ent}` (multi-block conditional entropy) -/

section MultiBlockCondEntropy

/-- The $Q$-block tuple Poisson-repeat channel on `Fin Q → Fin L → Bool` (`\eqref{cond_ent}`). -/
def prcMultiBlockTupleChannel (lam : ℝ≥0) (L Q : ℕ) :
    DiscreteChannel (Fin Q → Fin L → Bool) (Fin Q → List Bool) :=
  fun x ↦ PMF.pi fun i : Fin Q ↦ prcBlockChannel lam L (x i)

/-- Definitional unfolding of `prcMultiBlockTupleChannel`. -/
lemma prcMultiBlockTupleChannel_def (lam : ℝ≥0) (L Q : ℕ) :
    prcMultiBlockTupleChannel lam L Q =
      fun x ↦ PMF.pi fun i : Fin Q ↦ prcBlockChannel lam L (x i) := rfl

/-- Pointwise evaluation of `prcMultiBlockTupleChannel lam L Q`. -/
@[simp, grind =]
theorem prcMultiBlockTupleChannel_apply (lam : ℝ≥0) (L Q : ℕ)
    (x : Fin Q → Fin L → Bool) (y : Fin Q → List Bool) :
    prcMultiBlockTupleChannel lam L Q x y = ∏ i : Fin Q, prcBlockChannel lam L (x i) (y i) :=
  PMF.pi_apply _ y

/-- Joint $Q$-block tuple output distribution $P(Y^Q)$ on `Fin Q → List Bool` induced by `q`. -/
def prcMultiBlockTupleOutputPMF (lam : ℝ≥0) (L Q : ℕ) (q : PMF (Fin Q → Fin L → Bool)) :
    PMF (Fin Q → List Bool) :=
  channelOutputPMF q (prcMultiBlockTupleChannel lam L Q)

/-- Definitional unfolding of `prcMultiBlockTupleOutputPMF`. -/
lemma prcMultiBlockTupleOutputPMF_def (lam : ℝ≥0) (L Q : ℕ) (q : PMF (Fin Q → Fin L → Bool)) :
    prcMultiBlockTupleOutputPMF lam L Q q =
      channelOutputPMF q (prcMultiBlockTupleChannel lam L Q) := rfl

/-- The block output length vector has law `prcSideInfoJointPMF lam L Q`. -/
@[simp, grind =]
theorem map_lengths_prcMultiBlockTupleOutputPMF (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) :
    (prcMultiBlockTupleOutputPMF lam L Q q).map (fun y i ↦ (y i).length) =
      prcSideInfoJointPMF lam L Q := by
  rw [prcMultiBlockTupleOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  have hchan : (fun x : Fin Q → Fin L → Bool ↦
      (prcMultiBlockTupleChannel lam L Q x).map (fun y i ↦ (y i).length)) =
      fun _ ↦ prcSideInfoJointPMF lam L Q := funext fun x ↦ by
    rw [prcMultiBlockTupleChannel_def, pmfPi_map_comp]
    simp_rw [map_length_prcBlockChannel, prcSideInfoJointPMF_def]
  rw [hchan, PMF.bind_const]

/-- The $i$-th block output marginal has the single-block channel output distribution. -/
theorem map_eval_prcMultiBlockTupleOutputPMF (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) (i : Fin Q) :
    (prcMultiBlockTupleOutputPMF lam L Q q).map (fun y ↦ y i) =
      channelOutputPMF (q.map (fun x ↦ x i)) (prcBlockChannel lam L) := by
  rw [prcMultiBlockTupleOutputPMF_def, channelOutputPMF_def, channelOutputPMF_def,
    PMF.map_bind, PMF.bind_map]
  exact congrArg (q.bind ·) (funext fun x ↦ pmfPi_map_eval (fun j ↦ prcBlockChannel lam L (x j)) i)

private noncomputable def tupleListBoolSigmaVectorEquiv (Q : ℕ) :
    (Σ v : Fin Q → ℕ, ∀ i : Fin Q, List.Vector Bool (v i)) ≃ (Fin Q → List Bool) := by
  refine Equiv.ofBijective (fun s i ↦ (s.2 i).toList) ⟨?_, ?_⟩
  · rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ h
    have hv : v₁ = v₂ := funext fun i ↦ by
      simpa [(w₁ i).toList_length, (w₂ i).toList_length] using congrArg List.length (congrFun h i)
    subst hv; exact congrArg (Sigma.mk v₁) (funext fun i ↦ Subtype.ext (congrFun h i))
  · exact fun y ↦ ⟨⟨fun i ↦ (y i).length, fun i ↦ ⟨y i, rfl⟩⟩, rfl⟩

private lemma tupleListBoolSigmaVectorEquiv_apply (Q : ℕ)
    (s : Σ v : Fin Q → ℕ, ∀ i : Fin Q, List.Vector Bool (v i)) :
    tupleListBoolSigmaVectorEquiv Q s = fun i ↦ (s.2 i).toList := rfl

private def vectorEquivFn (n : ℕ) : List.Vector Bool n ≃ (Fin n → Bool) where
  toFun w j := w.1.get (j.cast w.2.symm)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv := fun ⟨l, hl⟩ ↦ by subst hl; exact Subtype.ext (List.ofFn_get l)
  right_inv f := funext fun j ↦ by simp

private lemma card_pi_vector_bool {Q : ℕ} (v : Fin Q → ℕ) :
    Fintype.card (∀ i : Fin Q, List.Vector Bool (v i)) = 2 ^ (∑ i : Fin Q, v i) := by
  rw [Fintype.card_pi]
  have hcard : ∀ i : Fin Q, Fintype.card (List.Vector Bool (v i)) = 2 ^ (v i) := fun i ↦ by
    rw [Fintype.card_congr (vectorEquivFn (v i)), Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  simp_rw [hcard, Finset.prod_pow_eq_pow_sum]

private lemma sum_tupleVector_toReal_prcMultiBlockTupleOutputPMF (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) (v : Fin Q → ℕ) :
    (∑ w : ∀ i : Fin Q, List.Vector Bool (v i),
      (prcMultiBlockTupleOutputPMF lam L Q q (fun i ↦ (w i).toList)).toReal) =
      (prcSideInfoJointPMF lam L Q v).toReal := by
  set μ := prcMultiBlockTupleOutputPMF lam L Q q
  have h1 : (∑ w : ∀ i : Fin Q, List.Vector Bool (v i), μ (fun i ↦ (w i).toList)) =
      μ.map (fun y i ↦ (y i).length) v := by
    let s : Set (Fin Q → List Bool) := {y | (fun i ↦ (y i).length) = v}
    let e : (∀ i : Fin Q, List.Vector Bool (v i)) ≃ s :=
      { toFun := fun w ↦ ⟨fun i ↦ (w i).toList, funext fun i ↦ (w i).toList_length⟩
        invFun := fun y i ↦ ⟨y.1 i, congrFun y.2 i⟩
        left_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← tsum_fintype (L := SummationFilter.unconditional _), ← e.symm.tsum_eq]
    change (∑' y : s, μ y.1) = μ.map (fun y i ↦ (y i).length) v
    rw [tsum_subtype (s := s) μ, PMF.map_apply]
    exact tsum_congr fun y ↦ by
      by_cases h : (fun i ↦ (y i).length) = v <;>
        [simp [s, Set.indicator, h]; simp [s, Set.indicator, h, Ne.symm h]]
  rw [← ENNReal.toReal_sum fun w _ ↦ μ.apply_ne_top _, h1,
    map_lengths_prcMultiBlockTupleOutputPMF]

/-- Multi-block conditional output entropy $H(Y^Q \mid V^Q = v)$ (Eq. `\eqref{cond_ent}`). -/
def prcMultiBlockCondEntropyAtLength (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) (v : Fin Q → ℕ) : ℝ :=
  (∑ w : ∀ i : Fin Q, List.Vector Bool (v i), Real.negMulLog
    ((prcMultiBlockTupleOutputPMF lam L Q q (fun i ↦ (w i).toList)).toReal /
      (prcSideInfoJointPMF lam L Q v).toReal)) / Real.log 2

/-- Definitional unfolding of `prcMultiBlockCondEntropyAtLength`. -/
lemma prcMultiBlockCondEntropyAtLength_def (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) (v : Fin Q → ℕ) :
    prcMultiBlockCondEntropyAtLength lam L Q q v =
      (∑ w : ∀ i : Fin Q, List.Vector Bool (v i), Real.negMulLog
        ((prcMultiBlockTupleOutputPMF lam L Q q (fun i ↦ (w i).toList)).toReal /
          (prcSideInfoJointPMF lam L Q v).toReal)) / Real.log 2 := rfl

/-- Non-negativity of $H(Y^Q \mid V^Q = v) \ge 0$. -/
theorem prcMultiBlockCondEntropyAtLength_nonneg (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) (v : Fin Q → ℕ) :
    0 ≤ prcMultiBlockCondEntropyAtLength lam L Q q v := by
  rw [prcMultiBlockCondEntropyAtLength_def]
  refine div_nonneg (Finset.sum_nonneg fun w _ ↦ Real.negMulLog_nonneg
    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_) log_two_pos.le
  by_cases hqv : (prcSideInfoJointPMF lam L Q v).toReal = 0
  · rw [hqv, div_zero]; exact zero_le_one
  rw [div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqv)),
    ← sum_tupleVector_toReal_prcMultiBlockTupleOutputPMF lam L Q q v]
  exact Finset.single_le_sum (f := fun w' : ∀ i : Fin Q, List.Vector Bool (v i) ↦
    (prcMultiBlockTupleOutputPMF lam L Q q (fun i ↦ (w' i).toList)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ w)

/-- Pointwise upper bound $H(Y^Q \mid V^Q = v) \le \sum_{i=1}^Q v_i + (\ln 2)^{-1}$. -/
theorem prcMultiBlockCondEntropyAtLength_le (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) (v : Fin Q → ℕ) :
    prcMultiBlockCondEntropyAtLength lam L Q q v ≤
      ((∑ i : Fin Q, v i : ℕ) : ℝ) + (Real.log 2)⁻¹ := by
  set μ := prcMultiBlockTupleOutputPMF lam L Q q
  set qv := (prcSideInfoJointPMF lam L Q v).toReal
  set S := ∑ i : Fin Q, v i
  have hsum_r : (∑ w : ∀ i : Fin Q, List.Vector Bool (v i),
      (μ (fun i ↦ (w i).toList)).toReal / qv) ≤ 1 := by
    rw [← Finset.sum_div, sum_tupleVector_toReal_prcMultiBlockTupleOutputPMF lam L Q q v]
    by_cases hq : qv = 0 <;> [simp [hq]; rw [div_self hq]]
  have hterm : ∀ w : ∀ i : Fin Q, List.Vector Bool (v i),
      Real.negMulLog ((μ (fun i ↦ (w i).toList)).toReal / qv) ≤
        ((μ (fun i ↦ (w i).toList)).toReal / qv) * ((S : ℝ) * Real.log 2) +
          ((2 : ℝ) ^ S)⁻¹ := fun w ↦ by
    set rw := (μ (fun i ↦ (w i).toList)).toReal / qv
    have hrw_nn : 0 ≤ rw := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hrw_nn with hr0 | hr_pos
    · simp only [← hr0, Real.negMulLog_zero, zero_mul, zero_add]; positivity
    have h2S_pos : (0 : ℝ) < ((2 : ℝ) ^ S)⁻¹ := by positivity
    have hkl := Real.log_le_sub_one_of_pos (div_pos h2S_pos hr_pos)
    rw [Real.log_div h2S_pos.ne' hr_pos.ne', Real.log_inv, Real.log_pow] at hkl
    have hmul := mul_le_mul_of_nonneg_left hkl hr_pos.le
    have hid : rw * (((2 : ℝ) ^ S)⁻¹ / rw - 1) = ((2 : ℝ) ^ S)⁻¹ - rw := by
      rw [mul_sub, mul_div_cancel₀ _ hr_pos.ne', mul_one]
    rw [Real.negMulLog_def]; linarith
  have hsum_le := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hterm w
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    card_pi_vector_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_inv_cancel₀ (by positivity)] at hsum_le
  have hmul := mul_le_mul_of_nonneg_right hsum_r (mul_nonneg (Nat.cast_nonneg S) log_two_pos.le)
  rw [prcMultiBlockCondEntropyAtLength_def, div_le_iff₀ log_two_pos, add_mul,
    inv_mul_cancel₀ log_two_pos.ne']
  linarith

/-- Fiberwise chain-rule decomposition of `Real.negMulLog` (Eq. `\eqref{cond_ent}`). -/
theorem sum_tupleVector_negMulLog_prcMultiBlockTupleOutputPMF (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) (v : Fin Q → ℕ) :
    (∑ w : ∀ i : Fin Q, List.Vector Bool (v i),
      Real.negMulLog (prcMultiBlockTupleOutputPMF lam L Q q (fun i ↦ (w i).toList)).toReal) =
      Real.negMulLog (prcSideInfoJointPMF lam L Q v).toReal +
        (prcSideInfoJointPMF lam L Q v).toReal *
          prcMultiBlockCondEntropyAtLength lam L Q q v * Real.log 2 := by
  set μ := prcMultiBlockTupleOutputPMF lam L Q q
  set qv := (prcSideInfoJointPMF lam L Q v).toReal
  by_cases hq : qv = 0
  · have hw0 : ∀ w : ∀ i : Fin Q, List.Vector Bool (v i),
        (μ (fun i ↦ (w i).toList)).toReal = 0 := fun w ↦
      le_antisymm ((Finset.single_le_sum (f := fun w' : ∀ i : Fin Q, List.Vector Bool (v i) ↦
        (μ (fun i ↦ (w' i).toList)).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_univ w)).trans_eq
        ((sum_tupleVector_toReal_prcMultiBlockTupleOutputPMF lam L Q q v).trans hq))
        ENNReal.toReal_nonneg
    simp [hq, hw0]
  have hpt : ∀ w : ∀ i : Fin Q, List.Vector Bool (v i),
      Real.negMulLog (μ (fun i ↦ (w i).toList)).toReal =
        ((μ (fun i ↦ (w i).toList)).toReal / qv) * Real.negMulLog qv +
          qv * Real.negMulLog ((μ (fun i ↦ (w i).toList)).toReal / qv) := fun w ↦ by
    conv_lhs => rw [(mul_div_cancel₀ (μ (fun i ↦ (w i).toList)).toReal hq).symm]
    rw [Real.negMulLog_mul]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    sum_tupleVector_toReal_prcMultiBlockTupleOutputPMF lam L Q q v,
    show (prcSideInfoJointPMF lam L Q v).toReal / qv = 1 from div_self hq,
    one_mul, ← Finset.mul_sum, prcMultiBlockCondEntropyAtLength_def]
  dsimp [μ, qv]; rw [mul_assoc, div_mul_cancel₀ _ log_two_pos.ne']

/-- Summability of the conditional entropy series (Section V, Eq. `\eqref{cond_ent}`). -/
theorem summable_prcMultiBlockCondEntropyAtLength (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) :
    Summable fun v : Fin Q → ℕ ↦
      (prcSideInfoJointPMF lam L Q v).toReal * prcMultiBlockCondEntropyAtLength lam L Q q v := by
  set μ := prcSideInfoJointPMF lam L Q
  set ν := poissonPMF ((L : ℝ≥0) * lam)
  have hcoord : ∀ i : Fin Q, Summable fun v : Fin Q → ℕ ↦ (μ v).toReal * (v i : ℝ) := fun i ↦ by
    let g : Fin Q → ℕ → ℝ := fun j k ↦ if j = i then (ν k).toReal * (k : ℝ) else (ν k).toReal
    have hEq : (fun v : Fin Q → ℕ ↦ (μ v).toReal * (v i : ℝ)) =
        fun v : Fin Q → ℕ ↦ ∏ j : Fin Q, g j (v j) := funext fun v ↦ by
      dsimp [μ, g]; rw [prcSideInfoJointPMF_apply, ENNReal.toReal_prod]
      have hprod :
          (∏ j : Fin Q, if j = i then (ν (v j)).toReal * (v j : ℝ) else (ν (v j)).toReal) =
          (∏ j : Fin Q, (ν (v j)).toReal) * ∏ j : Fin Q, if j = i then (v j : ℝ) else 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hprod, Finset.prod_ite_eq']
      split_ifs with hi <;> [rfl; exact absurd (Finset.mem_univ i) hi]
    rw [hEq]
    refine summable_pi_prod_of_nonneg g (fun j k ↦ by dsimp [g]; split_ifs <;> positivity)
      fun j ↦ by dsimp [g]; split_ifs <;>
        [exact (hasSum_poissonPMF_mul_natCast ((L : ℝ≥0) * lam)).summable;
          exact summable_toReal_pmf ν]
  have hmean : Summable fun v : Fin Q → ℕ ↦ (μ v).toReal * ((∑ i : Fin Q, v i : ℕ) : ℝ) := by
    have hEq : (fun v : Fin Q → ℕ ↦ (μ v).toReal * ((∑ i : Fin Q, v i : ℕ) : ℝ)) =
        fun v : Fin Q → ℕ ↦ ∑ i : Fin Q, (μ v).toReal * (v i : ℝ) :=
      funext fun v ↦ by push_cast; rw [Finset.mul_sum]
    rw [hEq]; exact summable_sum fun i _ ↦ hcoord i
  refine Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg ENNReal.toReal_nonneg (prcMultiBlockCondEntropyAtLength_nonneg lam L Q q v))
    (fun v ↦ ((mul_le_mul_of_nonneg_left (prcMultiBlockCondEntropyAtLength_le lam L Q q v)
      ENNReal.toReal_nonneg).trans_eq (by ring)))
    (hmean.add ((summable_toReal_pmf μ).mul_right (Real.log 2)⁻¹))

/-- Summability of the joint tuple output Shannon entropy series. -/
theorem summable_negMulLog_prcMultiBlockTupleOutputPMF (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) :
    Summable fun y : Fin Q → List Bool ↦
      Real.negMulLog (prcMultiBlockTupleOutputPMF lam L Q q y).toReal := by
  rw [← (tupleListBoolSigmaVectorEquiv Q).summable_iff]
  simp only [Function.comp_def, tupleListBoolSigmaVectorEquiv_apply]
  refine (summable_sigma_of_nonneg
    (f := fun s : Σ v : Fin Q → ℕ, ∀ i : Fin Q, List.Vector Bool (v i) ↦
      Real.negMulLog (prcMultiBlockTupleOutputPMF lam L Q q (fun i ↦ (s.2 i).toList)).toReal)
    (fun s ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (toReal_pmf_le_one (prcMultiBlockTupleOutputPMF lam L Q q) _))).mpr
    ⟨fun _ ↦ Summable.of_finite, ?_⟩
  simp_rw [tsum_fintype, sum_tupleVector_negMulLog_prcMultiBlockTupleOutputPMF]
  exact (summable_negMulLog_prcSideInfoJointPMF lam L Q).add
    ((summable_prcMultiBlockCondEntropyAtLength lam L Q q).mul_right (Real.log 2))

/-- Multi-block conditional output entropy $H(Y^Q \mid V^Q)$ (Eq. `\eqref{cond_ent}`). -/
def prcMultiBlockCondEntropyGivenLength (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) : ℝ :=
  ∑' v : Fin Q → ℕ,
    (prcSideInfoJointPMF lam L Q v).toReal * prcMultiBlockCondEntropyAtLength lam L Q q v

/-- Definitional unfolding of `prcMultiBlockCondEntropyGivenLength`. -/
lemma prcMultiBlockCondEntropyGivenLength_def (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) :
    prcMultiBlockCondEntropyGivenLength lam L Q q =
      ∑' v : Fin Q → ℕ, (prcSideInfoJointPMF lam L Q v).toReal *
        prcMultiBlockCondEntropyAtLength lam L Q q v := rfl

/-- Non-negativity of $H(Y^Q \mid V^Q) \ge 0$. -/
theorem prcMultiBlockCondEntropyGivenLength_nonneg (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) : 0 ≤ prcMultiBlockCondEntropyGivenLength lam L Q q :=
  tsum_nonneg fun v ↦
    mul_nonneg ENNReal.toReal_nonneg (prcMultiBlockCondEntropyAtLength_nonneg lam L Q q v)

/-- Chain-rule decomposition $H(Y^Q) = H(V^Q) + H(Y^Q \mid V^Q)$ (Eq. `\eqref{cond_ent}`). -/
theorem prcMultiBlockCondEntropyGivenLength_eq_sub (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) :
    countablePMFEntropyBase2 (prcMultiBlockTupleOutputPMF lam L Q q) =
      countablePMFEntropyBase2 (prcSideInfoJointPMF lam L Q) +
        prcMultiBlockCondEntropyGivenLength lam L Q q := by
  have hsum_sigma : Summable (fun s : Σ v : Fin Q → ℕ, ∀ i : Fin Q, List.Vector Bool (v i) ↦
      Real.negMulLog
        (prcMultiBlockTupleOutputPMF lam L Q q (fun i ↦ (s.2 i).toList)).toReal) := by
    simpa only [Function.comp_def, tupleListBoolSigmaVectorEquiv_apply] using
      (tupleListBoolSigmaVectorEquiv Q).summable_iff.mpr
        (summable_negMulLog_prcMultiBlockTupleOutputPMF lam L Q q)
  rw [countablePMFEntropyBase2_def, ← (tupleListBoolSigmaVectorEquiv Q).tsum_eq]
  simp_rw [tupleListBoolSigmaVectorEquiv_apply]
  rw [hsum_sigma.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  simp_rw [tsum_fintype, sum_tupleVector_negMulLog_prcMultiBlockTupleOutputPMF]
  rw [(summable_negMulLog_prcSideInfoJointPMF lam L Q).tsum_add
      ((summable_prcMultiBlockCondEntropyAtLength lam L Q q).mul_right (Real.log 2)),
    tsum_mul_right, add_div, mul_div_cancel_right₀ _ log_two_pos.ne',
    ← countablePMFEntropyBase2_def, ← prcMultiBlockCondEntropyGivenLength_def]

/-- Subadditivity of countable base-$2$ Shannon entropy on `Fin Q → α`. -/
theorem countablePMFEntropyBase2_le_sum_marginals {Q : ℕ} {α : Type*} (μ : PMF (Fin Q → α))
    (hμ : Summable fun y : Fin Q → α ↦ Real.negMulLog (μ y).toReal) :
    countablePMFEntropyBase2 μ ≤ ∑ i : Fin Q, countablePMFEntropyBase2 (μ.map fun y ↦ y i) := by
  induction Q with
  | zero => rw [countablePMFEntropyBase2_of_subsingleton]; simp
  | succ Q ih =>
    let e := Fin.consEquiv (fun _ : Fin (Q + 1) ↦ α)
    let P : PMF (α × (Fin Q → α)) := μ.map e.symm
    have hP := summable_negMulLog_map_of_injective μ e.symm.injective hμ
    have hPsnd := summable_negMulLog_map_snd P hP
    have hadd := countablePMFEntropyBase2_le_add_map_fst_map_snd P hP hPsnd
    have hPe : P.map e = μ := by dsimp [P]; rw [PMF.map_comp, Equiv.self_comp_symm, PMF.map_id]
    have hPfst : P.map Prod.fst = μ.map (fun y ↦ y 0) := by dsimp [P]; rw [PMF.map_comp]; rfl
    have hPsnd_eval : ∀ i : Fin Q, (P.map Prod.snd).map (fun z ↦ z i) =
        μ.map (fun y ↦ y i.succ) := fun i ↦ by dsimp [P]; rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [← countablePMFEntropyBase2_map_of_injective P e.injective, hPe, hPfst] at hadd
    have htail := ih (P.map Prod.snd) hPsnd
    simp_rw [hPsnd_eval] at htail
    rw [Fin.sum_univ_succ]; linarith

/-- Conditional entropy subadditivity $H(Y^Q \mid V^Q) \le \sum_i H(Y_i \mid V_i)$. -/
theorem prcMultiBlockCondEntropyGivenLength_le_sum (lam : ℝ≥0) (L Q : ℕ)
    (q : PMF (Fin Q → Fin L → Bool)) :
    prcMultiBlockCondEntropyGivenLength lam L Q q ≤
      ∑ i : Fin Q, prcSingleBlockCondEntropyGivenLength lam L (q.map (fun x ↦ x i)) := by
  have hchain := prcMultiBlockCondEntropyGivenLength_eq_sub lam L Q q
  rw [countablePMFEntropyBase2_prcSideInfoJointPMF_eq_sum] at hchain
  have hsub := countablePMFEntropyBase2_le_sum_marginals (prcMultiBlockTupleOutputPMF lam L Q q)
    (summable_negMulLog_prcMultiBlockTupleOutputPMF lam L Q q)
  have hmarg : (∑ i : Fin Q,
      countablePMFEntropyBase2 ((prcMultiBlockTupleOutputPMF lam L Q q).map fun y ↦ y i)) =
      (∑ _ : Fin Q, poissonEntropyBase2 ((L : ℝ≥0) * lam)) +
        ∑ i : Fin Q, prcSingleBlockCondEntropyGivenLength lam L (q.map fun x ↦ x i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_eval_prcMultiBlockTupleOutputPMF, prcSingleBlockCondEntropyGivenLength_eq_sub]
  linarith

/-- Conditional entropy i.i.d. identity $H(Y^Q \mid V^Q) = Q \cdot H(Y_1 \mid V_1)$. -/
theorem prcMultiBlockCondEntropyGivenLength_iid (lam : ℝ≥0) (L Q : ℕ) (p : PMF (Fin L → Bool)) :
    prcMultiBlockCondEntropyGivenLength lam L Q (PMF.pi fun _ ↦ p) =
      (Q : ℝ) * prcSingleBlockCondEntropyGivenLength lam L p := by
  have hout_pi : prcMultiBlockTupleOutputPMF lam L Q (PMF.pi fun _ ↦ p) =
      PMF.pi fun _ : Fin Q ↦ channelOutputPMF p (prcBlockChannel lam L) := by
    rw [prcMultiBlockTupleOutputPMF_def, channelOutputPMF_def]
    exact pmfPi_bind_pi (fun _ : Fin Q ↦ p) (fun _ ↦ prcBlockChannel lam L)
  have hent_out :
      countablePMFEntropyBase2 (prcMultiBlockTupleOutputPMF lam L Q (PMF.pi fun _ ↦ p)) =
      (Q : ℝ) * (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
        prcSingleBlockCondEntropyGivenLength lam L p) := by
    rw [hout_pi, countablePMFEntropyBase2_pi _ (fun _ ↦ summable_negMulLog_prcOutputPMF lam L p),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      prcSingleBlockCondEntropyGivenLength_eq_sub]
  have hchain := prcMultiBlockCondEntropyGivenLength_eq_sub lam L Q (PMF.pi fun _ ↦ p)
  rw [countablePMFEntropyBase2_prcSideInfoJointPMF] at hchain
  linarith

/-- Per-bit conditional entropy rate upper bound (Section V, Eq. `\eqref{cond_ent}`). -/
theorem subblock_condEntropy_rate_le (lam : ℝ≥0) {Q : ℕ} (hQ : 0 < Q) (L : ℕ)
    (p : PMF (Fin L → Bool)) (q : PMF (Fin Q → Fin L → Bool))
    (hmarg : ∀ i : Fin Q, q.map (fun x ↦ x i) = p) :
    prcMultiBlockCondEntropyGivenLength lam L Q q / ((Q * L : ℕ) : ℝ) ≤
      prcSingleBlockCondEntropyGivenLength lam L p / (L : ℝ) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hle : prcMultiBlockCondEntropyGivenLength lam L Q q ≤
      (Q : ℝ) * prcSingleBlockCondEntropyGivenLength lam L p := by
    refine (prcMultiBlockCondEntropyGivenLength_le_sum lam L Q q).trans_eq ?_
    simp_rw [hmarg]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_mul]
  exact (div_le_div_of_nonneg_right hle (mul_nonneg hQ_pos.le (Nat.cast_nonneg L))).trans_eq
    (mul_div_mul_left _ _ hQ_pos.ne')

/-- Asymptotic conditional entropy rate limit for i.i.d. inputs (Eq. `\eqref{cond_ent}`). -/
theorem tendsto_subblock_condEntropy_rate_iid (lam : ℝ≥0) (L : ℕ) (p : PMF (Fin L → Bool)) :
    Tendsto (fun Q : ℕ ↦
        prcMultiBlockCondEntropyGivenLength lam L Q (PMF.pi fun _ ↦ p) / ((Q * L : ℕ) : ℝ))
      atTop (𝓝 (prcSingleBlockCondEntropyGivenLength lam L p / (L : ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Q hQ
  rw [prcMultiBlockCondEntropyGivenLength_iid, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr hQ).ne']

end MultiBlockCondEntropy

/-! ### Part 3: Section IV Line 350 Limits ($P_s \to 1$, $H_b(P_s) \to 0$) -/

section AsymptoticConditioningLimits

private lemma continuous_binEntropyBase2 : Continuous binEntropyBase2 := by
  have hfn : binEntropyBase2 = fun p : ℝ ↦ Real.binEntropy p / Real.log 2 :=
    funext binEntropyBase2_def
  rw [hfn]; exact Continuous.div_const Real.binEntropy_continuous (Real.log 2)

/-- The Poisson CDF $F(R; r)$ converges to $1$ as $R \to \infty$. -/
theorem tendsto_poissonCDF_atTop (r : ℝ≥0) : Tendsto (fun R : ℕ ↦ poissonCDF R r) atTop (𝓝 1) := by
  refine (((hasSum_one_toReal_pmf (poissonPMF r)).tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)).congr fun R ↦ ?_
  rw [poissonCDF_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ toReal_poissonPMF_apply r k

/-- Asymptotic limit $P_s \to 1$ under per-bit truncation (Section IV, line 350). -/
theorem tendsto_prcPerBitProb_atTop (lam : ℝ≥0) (L : ℕ) :
    Tendsto (fun r_m : ℕ ↦ prcEventProb lam L (prcPerBitFinset L r_m)) atTop (𝓝 1) := by
  simp_rw [prcPatternPMF_sum_perBitFinset]
  simpa only [one_pow] using (tendsto_poissonCDF_atTop lam).pow L

/-- Asymptotic limit $H_b(P_s) \to 0$ under per-bit truncation (Section IV, line 350). -/
theorem tendsto_binEntropyBase2_prcPerBitProb_atTop (lam : ℝ≥0) (L : ℕ) :
    Tendsto (fun r_m : ℕ ↦ binEntropyBase2 (prcEventProb lam L (prcPerBitFinset L r_m)))
      atTop (𝓝 0) :=
  ((continuous_binEntropyBase2.tendsto 1).comp (tendsto_prcPerBitProb_atTop lam L)).trans_eq
    (congrArg 𝓝 binEntropyBase2_one)

/-- Asymptotic limit $P_s \to 1$ under combined truncation (Section IV, line 350). -/
theorem tendsto_prcCombinedProb_atTop (lam : ℝ≥0) (L : ℕ) :
    Tendsto (fun n : ℕ ↦ prcCombinedProb lam L n (L * n)) atTop (𝓝 1) := by
  refine (tendsto_prcPerBitProb_atTop lam L).congr fun n ↦ ?_
  rw [prcCombinedProb_def, prcCombinedFinset_eq_perBitFinset_of_le L n (L * n) le_rfl]

/-- Asymptotic limit $H_b(P_s) \to 0$ under combined truncation (Section IV, line 350). -/
theorem tendsto_binEntropyBase2_prcCombinedProb_atTop (lam : ℝ≥0) (L : ℕ) :
    Tendsto (fun n : ℕ ↦ binEntropyBase2 (prcCombinedProb lam L n (L * n))) atTop (𝓝 0) :=
  ((continuous_binEntropyBase2.tendsto 1).comp (tendsto_prcCombinedProb_atTop lam L)).trans_eq
    (congrArg 𝓝 binEntropyBase2_one)

end AsymptoticConditioningLimits

/-! ### Part 4: Compactness Maximizer for $I(X^L; Y^{L'})$ -/

section MutualInfoCompactnessMaximizer

private lemma negMulLog_le_one_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.negMulLog t ≤ 1 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  have hlog : -Real.log t ≤ 1 / t - 1 :=
    (Real.log_inv t ▸ one_div t ▸ Real.log_le_sub_one_of_pos (one_div_pos.mpr ht_pos))
  have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
  have hid : t * (1 / t - 1) = 1 - t := by field_simp [ht_pos.ne']
  rw [Real.negMulLog_def]; linarith

private noncomputable def pmfOfStdSimplex {X : Type*} [Fintype X]
    (w : Convexity.StdSimplex ℝ X) : PMF X :=
  PMF.ofFintype (fun x : X ↦ ENNReal.ofReal (w.weights x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ w.weights_nonneg x),
      w.total_of_fintype, ENNReal.ofReal_one])

private lemma toReal_pmfOfStdSimplex_apply {X : Type*} [Fintype X]
    (w : Convexity.StdSimplex ℝ X) (x : X) : (pmfOfStdSimplex w x).toReal = w.weights x := by
  rw [pmfOfStdSimplex, PMF.ofFintype_apply, ENNReal.toReal_ofReal (w.weights_nonneg x)]

private noncomputable def stdSimplexOfPMF {X : Type*} [Fintype X]
    (q : PMF X) : Convexity.StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm (fun x ↦ (q x).toReal)
  nonneg x := by simp
  total := by simp [Finsupp.sum_fintype]

private lemma pmfOfStdSimplex_stdSimplexOfPMF {X : Type*} [Fintype X] (q : PMF X) :
    pmfOfStdSimplex (stdSimplexOfPMF q) = q :=
  PMF.ext fun x ↦ by
    rw [pmfOfStdSimplex, PMF.ofFintype_apply, stdSimplexOfPMF]
    simp [ENNReal.ofReal_toReal (q.apply_ne_top x)]

/-- Compactness attainment of mutual information on finite-input countable-output channels. -/
theorem exists_maximizing_input_countableChannelMutualInfo {X Y : Type*}
    [Fintype X] [Nonempty X] (W : DiscreteChannel X Y) :
    ∃ p : PMF X, ∀ q : PMF X, countableChannelMutualInfo q W ≤ countableChannelMutualInfo p W := by
  let f : Y → Convexity.StdSimplex ℝ X → ℝ := fun y w ↦
    (Real.negMulLog (∑ x : X, w.weights x * (W x y).toReal) -
      ∑ x : X, w.weights x * Real.negMulLog (W x y).toReal) / Real.log 2
  have hf_eq : ∀ (w : Convexity.StdSimplex ℝ X) (y : Y),
      f y w = outputInfoTerm (pmfOfStdSimplex w) W y := fun w y ↦ by
    dsimp [f]; rw [outputInfoTerm_def, toReal_channelOutputPMF_apply]
    simp_rw [toReal_pmfOfStdSimplex_apply w]
  have hf_bound : ∀ (y : Y) (w : Convexity.StdSimplex ℝ X),
      ‖f y w‖ ≤ ∑ x : X, (W x y).toReal * (1 / Real.log 2) := fun y w ↦ by
    rw [hf_eq w y, Real.norm_of_nonneg (outputInfoTerm_nonneg (pmfOfStdSimplex w) W y)]
    refine (outputInfoTerm_le_sum_input (pmfOfStdSimplex w) W y).trans
      (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    exact div_le_div_of_nonneg_right (negMulLog_le_one_of_mem_Icc ENNReal.toReal_nonneg
      (toReal_pmf_le_one (pmfOfStdSimplex w) x)) log_two_pos.le
  have htsum_cont : Continuous (fun w : Convexity.StdSimplex ℝ X ↦ ∑' y : Y, f y w) :=
    continuous_tsum (fun y ↦ by dsimp [f]; fun_prop)
      (summable_sum fun x _ ↦ (summable_toReal_pmf (W x)).mul_right (1 / Real.log 2)) hf_bound
  obtain ⟨w₀, _, hw₀_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty htsum_cont.continuousOn
  refine ⟨pmfOfStdSimplex w₀, fun q ↦ ?_⟩
  have hq_eq : countableChannelMutualInfo q W = ∑' y : Y, f y (stdSimplexOfPMF q) := by
    rw [countableChannelMutualInfo_def]
    exact tsum_congr fun y ↦ by rw [hf_eq (stdSimplexOfPMF q) y, pmfOfStdSimplex_stdSimplexOfPMF]
  have hp_eq : countableChannelMutualInfo (pmfOfStdSimplex w₀) W = ∑' y : Y, f y w₀ := by
    rw [countableChannelMutualInfo_def]; exact tsum_congr fun y ↦ (hf_eq w₀ y).symm
  rw [hq_eq, hp_eq]; exact hw₀_max (Set.mem_univ (stdSimplexOfPMF q))

/-- Existence of a capacity-achieving single-block input distribution $P_1^*(X^L)$. -/
theorem exists_isMaxOn_prcBlockMutualInfo (lam : ℝ≥0) (L : ℕ) :
    ∃ p : PMF (Fin L → Bool),
      countableChannelMutualInfo p (prcBlockChannel lam L) = prcAuxBlockCapacity lam L := by
  obtain ⟨p, hp⟩ := exists_maximizing_input_countableChannelMutualInfo (prcBlockChannel lam L)
  refine ⟨p, le_antisymm (countableChannelMutualInfo_le_prcAuxBlockCapacity lam L p) ?_⟩
  rw [prcAuxBlockCapacity_def]
  exact csSup_le ⟨countableChannelMutualInfo p (prcBlockChannel lam L), ⟨p, rfl⟩⟩
    (by rintro _ ⟨q, rfl⟩; exact hp q)

end MutualInfoCompactnessMaximizer

end Papers.arxiv_2410_02342
