module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13697.ConverseSplitting

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Converse Unstable Backward Contraction Estimate

Formalizes backward $\mu$-contraction of $\Phi(-n, \ell + n, \theta^n \omega)$ along the unstable
fibers $Z_{\Theta^n(\ell, \omega)}$ under admissibility and bounded $\mu$-growth in Section 3 of
`arXiv:2410.13697`, proved under standard Lean axioms on arbitrary measurable spaces
$(\Omega, \mathcal{F})$ via measurable level-set localization without singleton measurability.

## Main declarations

- `Papers.arxiv_2410_13697.unstable_decay_of_admissible`: existence of forward $\Theta$-invariant
  positive random variables $D_2, b : \mathbb{N} \to \tilde{\Omega} \to (0, +\infty)$ giving
  backward $(\mu_{\ell + n} / \mu_\ell)^{-b(\ell, \omega)}$ contraction on
  `unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω)`.

## Source correspondence

- `main.tex`, lines 1125--1255 (Lemma 3.9): `unstable_decay_of_admissible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics
open scoped Topology

section Helpers

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω} {s : Set Ω} {hs : IsZActionInvariant θ s}
  {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ} {N : RandomNorm ℝ Ω X}
  {P : ℕ → ↥s → (X →L[ℝ] X)} {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω}

omit [NormedSpace ℝ X] in
private lemma sm_of_slices (f : ℕ → ↥s → ℕ → X)
    (hf : ∀ (ℓ k : ℕ), StronglyMeasurable (fun ω : ↥s ↦ f ℓ ω k)) :
    StronglyMeasurable (fun q : (ℕ × ↥s) × ℕ ↦ f q.1.1 q.1.2 q.2) :=
  (stronglyMeasurable_uncurry_of_countable fun k ↦
    stronglyMeasurable_uncurry_of_countable fun ℓ ↦ hf ℓ k).comp_measurable measurable_swap

private noncomputable def tnorm [CompleteSpace X] (hadm : IsAdmissible hs Φ μ_rate N P C hC) : ℝ :=
  max ‖admissSolutionOp hadm‖ 1

private lemma tnorm_pos [CompleteSpace X] (hadm : IsAdmissible hs Φ μ_rate N P C hC) :
    0 < tnorm hadm := zero_lt_one.trans_le (le_max_right _ _)

private noncomputable def orbNorm (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (N : RandomNorm ℝ Ω X) (ω₁ : ↥s) (z₀ : X) (k : ℕ) : ℝ :=
  N k (zActionRestrict hs (k : ℤ) ω₁).1 (Φ k 0 ω₁.1 z₀)

private lemma orbNorm_nonneg (ω₁ : ↥s) (z₀ : X) (k : ℕ) : 0 ≤ orbNorm hs Φ N ω₁ z₀ k :=
  N.nonneg _ _ _

private lemma orbNorm_zero (ω₁ : ↥s) (k : ℕ) : orbNorm hs Φ N ω₁ 0 k = 0 := by simp [orbNorm]

private noncomputable def lowerConst [CompleteSpace X]
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) (η L₁ : ℝ) (lam_bg M : ℕ → ↥s → ℝ) :
    ℕ → ↥s → ℝ := fun ℓ ω ↦
  C ℓ ω * (1 - L₁ ^ (-lam_bg ℓ ω)) / (M ℓ ω * lam_bg ℓ ω * tnorm hadm * η ^ lam_bg ℓ ω)

private lemma isSkewShiftRV_lowerConst [CompleteSpace X] (hC_rv : IsSkewShiftRV hs C)
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) (η L₁ : ℝ) {lam_bg M : ℕ → ↥s → ℝ}
    (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M) :
    IsSkewShiftRV hs (lowerConst hadm η L₁ lam_bg M) := by
  obtain ⟨hlam_rv, _, hM_rv, _, _⟩ := hasBoundedGrowthOn_iff.mp hbg
  exact (hC_rv.mul ((IsSkewShiftRV.const hs 1).sub
    ((IsSkewShiftRV.const hs L₁).rpow (hlam_rv.comp measurable_neg)))).div
    (((hM_rv.mul hlam_rv).mul (IsSkewShiftRV.const hs (tnorm hadm))).mul
      ((IsSkewShiftRV.const hs η).rpow hlam_rv))

private noncomputable def threshRV [CompleteSpace X]
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) (η L₁ : ℝ) (lam_bg M : ℕ → ↥s → ℝ) :
    ℕ → ↥s → ℝ := fun ℓ ω ↦
  η * Real.exp (Real.exp 1 * tnorm hadm / (C ℓ ω * lowerConst hadm η L₁ lam_bg M ℓ ω))

private lemma isSkewShiftRV_threshRV [CompleteSpace X] (hC_rv : IsSkewShiftRV hs C)
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) (η L₁ : ℝ) {lam_bg M : ℕ → ↥s → ℝ}
    (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M) :
    IsSkewShiftRV hs (threshRV hadm η L₁ lam_bg M) :=
  (IsSkewShiftRV.const hs η).mul (((IsSkewShiftRV.const hs (Real.exp 1 * tnorm hadm)).div
    (hC_rv.mul (isSkewShiftRV_lowerConst hC_rv hadm η L₁ hbg))).exp)

private noncomputable def winSteps [CompleteSpace X]
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) (η L₁ : ℝ) (lam_bg M : ℕ → ↥s → ℝ) :
    ℕ → ↥s → ℕ := fun ℓ ω ↦
  max 1 (Nat.ceil (Real.log (threshRV hadm η L₁ lam_bg M ℓ ω) / Real.log L₁))

section OrbitEstimates

variable [CompleteSpace X] (hθ : IsMeasurePreservingZAction θ μ_meas) (hΦ : IsLinearNRDS θ Φ)
  {η : ℝ} (hμ : IsGrowthRateWith μ_rate η) {q : ℕ → ℕ} {L₁ L₂ : ℝ}
  (hw : HasGrowthWindow μ_rate q L₁ L₂) (hC_rv : IsSkewShiftRV hs C)
  (hadm : IsAdmissible hs Φ μ_rate N P C hC) {lam_bg M : ℕ → ↥s → ℝ}
  (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M)

include hθ hΦ hC_rv in
private lemma orbNorm_pos {ω₁ : ↥s} {z₀ : X}
    (hz₀ : z₀ ∈ effectiveUnstableZero hadm ω₁) (hz₀_ne : z₀ ≠ 0) (k : ℕ) :
    0 < orbNorm hs Φ N ω₁ z₀ k := by
  rw [orbNorm, N.pos_iff_ne_zero]
  exact fun hk0 ↦ hz₀_ne (unstable_inj_iter hθ hΦ hC_rv hadm k 0 ω₁
    ((unstableSubspace_zero hθ hΦ hadm ω₁).symm ▸ hz₀) hk0)

include hθ hΦ hbg in
omit [CompleteSpace X] in
private lemma orbNorm_boundedGrowth (ω₁ : ↥s) (z₀ : X) (m k : ℕ) :
    orbNorm hs Φ N ω₁ z₀ (m + k) ≤
      M 0 ω₁ * (μ_rate (m + k) / μ_rate m) ^ (lam_bg 0 ω₁) * orbNorm hs Φ N ω₁ z₀ m := by
  obtain ⟨hlam_rv, _, hM_rv, _, hbg_est⟩ := hasBoundedGrowthOn_iff.mp hbg
  set ω_m := zActionRestrict hs (m : ℤ) ω₁
  have hω : zActionRestrict hs ((m + k : ℕ) : ℤ) ω₁ = zActionRestrict hs (k : ℤ) ω_m := by
    dsimp [ω_m]; rw [← zActionRestrict_add hθ]; congr 1; omega
  have hcoc : Φ (m + k) 0 ω₁.1 z₀ = Φ k m ω_m.1 (Φ m 0 ω₁.1 z₀) := by
    rw [Nat.add_comm m k, hΦ.add_apply k m 0 ω₁.1, Nat.zero_add, ← coe_zActionRestrict hs (m : ℤ)]
  dsimp only [orbNorm]; rw [hω, hcoc, ← hM_rv.shift_add hθ m 0 ω₁, ← hlam_rv.shift_add hθ m 0 ω₁]
  simpa [ω_m] using hbg_est k m ω_m (Φ m 0 ω₁.1 z₀)

include hθ hΦ hμ hC_rv in
private lemma unstable_sum_est {ω₁ : ↥s} {z₀ : X}
    (hz₀ : z₀ ∈ effectiveUnstableZero hadm ω₁) (hz₀_ne : z₀ ≠ 0) {k₀ S : ℕ} (hkS : k₀ < S) :
    C 0 ω₁ * orbNorm hs Φ N ω₁ z₀ k₀ *
      ∑ j ∈ Finset.Icc (k₀ + 1) S, (growthRatio μ_rate j * orbNorm hs Φ N ω₁ z₀ j)⁻¹ ≤
      tnorm hadm := by
  classical
  obtain ⟨y_init, hy_init⟩ := mem_effectiveUnstableZero.mp hz₀
  let z : ↥s → X := fun ω ↦ admissSolutionOp hadm y_init 0 ω 0
  have hz_sm : StronglyMeasurable z := (admissSolutionOp hadm y_init).stronglyMeasurable_toFun
    |>.comp_measurable ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  let fk : ℕ → ↥s → ℝ := fun k ω ↦ orbNorm hs Φ N ω (z ω) k
  have hfk_meas : ∀ k : ℕ, Measurable (fk k) := fun k ↦ N.measurable_apply measurable_const
    (measurable_subtype_coe.comp (measurable_zActionRestrict hθ hs (k : ℤ)))
    (hΦ.stronglyMeasurable_comp_apply measurable_const measurable_const measurable_subtype_coe
      hz_sm)
  have hfk_eq : ∀ k : ℕ, fk k ω₁ = orbNorm hs Φ N ω₁ z₀ k := fun k ↦ by simp [fk, z, hy_init]
  have hfk_pos : ∀ k : ℕ, 0 < fk k ω₁ := fun k ↦
    (hfk_eq k).symm ▸ orbNorm_pos hθ hΦ hC_rv hadm hz₀ hz₀_ne k
  have hIcc_ne : (Finset.Icc 1 S).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  let δ₀ : ℝ := (Finset.Icc 1 S).inf' hIcc_ne (fun k ↦ fk k ω₁)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hIcc_ne).mpr fun k _ ↦ hfk_pos k
  let B₀ : ℝ := C 0 ω₁ + ∑ k ∈ Finset.range (S + 1), fk k ω₁
  have hB₀_pos : 0 < B₀ := add_pos_of_pos_of_nonneg (hC 0 ω₁)
    (Finset.sum_nonneg fun k _ ↦ (hfk_pos k).le)
  let E : Set (ℕ × ↥s) := {p | p.1 = 0 ∧ C 0 p.2 ≤ B₀ ∧
    (∀ k ∈ Finset.range (S + 1), fk k p.2 ≤ B₀) ∧ (∀ k ∈ Finset.Icc 1 S, δ₀ ≤ fk k p.2)}
  have hE_meas : MeasurableSet E := by
    have heq : E = (({p : ℕ × ↥s | p.1 = 0} ∩ {p : ℕ × ↥s | C 0 p.2 ≤ B₀}) ∩
        ⋂ k ∈ Finset.range (S + 1), {p : ℕ × ↥s | fk k p.2 ≤ B₀}) ∩
        ⋂ k ∈ Finset.Icc 1 S, {p : ℕ × ↥s | δ₀ ≤ fk k p.2} := by ext p; simp [E, and_assoc]
    exact heq ▸ (((measurable_fst (measurableSet_singleton 0)).inter
      (((hC_rv.measurable_omega 0).comp measurable_snd) measurableSet_Iic)).inter
      (Finset.measurableSet_biInter _ fun k _ ↦
        ((hfk_meas k).comp measurable_snd) measurableSet_Iic)).inter
      (Finset.measurableSet_biInter _ fun k _ ↦
        ((hfk_meas k).comp measurable_snd) measurableSet_Ici)
  have hω₁_mem : (0, ω₁) ∈ E := ⟨rfl,
    by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (S + 1)) ↦ (hfk_pos k).le],
    fun k hk ↦ by linarith [hC 0 ω₁,
      Finset.single_le_sum (f := fun j ↦ fk j ω₁) (fun j _ ↦ (hfk_pos j).le) hk],
    fun k hk ↦ Finset.inf'_le (f := fun j ↦ fk j ω₁) hk⟩
  have hslice_E : ∀ ℓ : ℕ, MeasurableSet {ω : ↥s | (ℓ, ω) ∈ E} := fun ℓ ↦
    hE_meas.preimage (measurable_const.prodMk measurable_id)
  have hΦz_sm : ∀ k : ℕ, StronglyMeasurable (fun ω : ↥s ↦ Φ k 0 ω.1 (z ω)) := fun k ↦
    hΦ.stronglyMeasurable_comp_apply measurable_const measurable_const measurable_subtype_coe hz_sm
  let yFun : ℕ → ↥s → ℕ → X := fun ℓ ω k ↦
    if (ℓ, ω) ∈ E ∧ k ∈ Finset.Icc 1 S then -(fk k ω)⁻¹ • Φ k 0 ω.1 (z ω) else 0
  have hy_bdd : ∀ ℓ ω k, N (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (yFun ℓ ω k) ≤ 1 := by
    intro ℓ ω k; dsimp only [yFun]; by_cases h : (ℓ, ω) ∈ E ∧ k ∈ Finset.Icc 1 S
    · rcases h with ⟨⟨rfl, hCB, hup, hlo⟩, hk⟩
      have hpos : 0 < fk k ω := hδ₀_pos.trans_le (hlo k hk)
      rw [ite_eq_left ⟨⟨rfl, hCB, hup, hlo⟩, hk⟩, Nat.zero_add, neg_smul, N.norm_neg, N.map_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
      exact (inv_mul_cancel₀ hpos.ne').le
    · rw [ite_eq_right h, N.norm_zero]; exact zero_le_one
  let y : AdmissZeroSpace hs N := ⟨⟨yFun, sm_of_slices yFun fun ℓ k ↦
      StronglyMeasurable.ite ((hslice_E ℓ).inter (MeasurableSet.const _))
        ((hfk_meas k).inv.neg.stronglyMeasurable.smul (hΦz_sm k)) stronglyMeasurable_const,
      ⟨1, hy_bdd⟩⟩, fun ℓ ω ↦ ite_eq_right fun ⟨_, hk⟩ ↦ by simp at hk⟩
  let coeff : ↥s → ℕ → ℝ := fun ω k ↦
    ∑ j ∈ Finset.Icc (k + 1) S, (growthRatio μ_rate j * fk j ω)⁻¹
  let R_sum : ℝ := ∑ j ∈ Finset.Icc 1 S, (growthRatio μ_rate j * δ₀)⁻¹
  have hR_nn : 0 ≤ R_sum := Finset.sum_nonneg fun j _ ↦
    inv_nonneg.mpr (mul_nonneg (hμ.growthRatio_pos j).le hδ₀_pos.le)
  have hBx_nn : 0 ≤ B₀ * (R_sum * B₀) := mul_nonneg hB₀_pos.le (mul_nonneg hR_nn hB₀_pos.le)
  let xFun : ℕ → ↥s → ℕ → X := fun ℓ ω k ↦ if (ℓ, ω) ∈ E then coeff ω k • Φ k 0 ω.1 (z ω) else 0
  let x : AdmissWeightedSpace hs N P C hC :=
    ⟨xFun, sm_of_slices xFun fun ℓ k ↦ StronglyMeasurable.ite (hslice_E ℓ)
        ((Finset.measurable_sum _ fun j _ ↦
          (measurable_const.mul (hfk_meas j)).inv).stronglyMeasurable.smul (hΦz_sm k))
        stronglyMeasurable_const,
      fun ℓ ω ↦ by
        dsimp only [xFun]; by_cases h : (ℓ, ω) ∈ E
        · rcases h.1 with rfl; rw [ite_eq_left h, hΦ.zero_apply, map_smul,
            (admissSolutionOp hadm y_init).init_ker 0 ω, smul_zero]
        · rw [ite_eq_right h, map_zero],
      ⟨B₀ * (R_sum * B₀), fun ℓ ω k ↦ by
        dsimp only [xFun]; by_cases h : (ℓ, ω) ∈ E
        · rcases h with ⟨rfl, hCB, hup, hlo⟩; rw [ite_eq_left ⟨rfl, hCB, hup, hlo⟩, Nat.zero_add]
          by_cases hk : k < S
          · have hsub := Finset.Icc_subset_Icc_left (b := S) (by omega : 1 ≤ k + 1)
            have hc_nn : 0 ≤ coeff ω k := Finset.sum_nonneg fun j hj ↦ inv_nonneg.mpr
              (mul_nonneg (hμ.growthRatio_pos j).le (hδ₀_pos.le.trans (hlo j (hsub hj))))
            have hc_le : coeff ω k ≤ R_sum :=
              (Finset.sum_le_sum fun j hj ↦ inv_anti₀ (mul_pos (hμ.growthRatio_pos j) hδ₀_pos)
                (mul_le_mul_of_nonneg_left (hlo j (hsub hj)) (hμ.growthRatio_pos j).le)).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ inv_nonneg.mpr
                  (mul_nonneg (hμ.growthRatio_pos j).le hδ₀_pos.le))
            rw [N.map_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
            exact mul_le_mul hCB (mul_le_mul hc_le (hup k (Finset.mem_range.mpr (by omega)))
              (N.nonneg _ _ _) hR_nn) (mul_nonneg hc_nn (N.nonneg _ _ _)) hB₀_pos.le
          · simp only [coeff, Finset.Icc_eq_empty (by omega : ¬(k + 1 ≤ S)), Finset.sum_empty,
              zero_smul, N.norm_zero, mul_zero]; exact hBx_nn
        · rw [ite_eq_right h, N.norm_zero, mul_zero]; exact hBx_nn⟩⟩
  have hsol : SolvesAdmissEq hs Φ μ_rate x y := solvesAdmissEq_iff.mpr fun ℓ ω k ↦ by
    change xFun ℓ ω (k + 1) = Φ 1 (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (xFun ℓ ω k) +
      (growthRatio μ_rate (ℓ + k + 1))⁻¹ • yFun ℓ ω (k + 1)
    dsimp only [xFun, yFun]; by_cases hE : (ℓ, ω) ∈ E
    · rcases hE.1 with rfl
      rw [ite_eq_left hE, ite_eq_left hE, map_smul, coe_zActionRestrict, ← hΦ.succ_apply k 0 ω.1,
        Nat.zero_add]
      by_cases hk1 : k + 1 ≤ S
      · have hsplit : Finset.Icc (k + 1) S = insert (k + 1) (Finset.Icc (k + 2) S) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hcoeff : coeff ω k =
            (growthRatio μ_rate (k + 1) * fk (k + 1) ω)⁻¹ + coeff ω (k + 1) := by
          dsimp only [coeff]; rw [hsplit, Finset.sum_insert (by simp)]
        rw [ite_eq_left ⟨hE, Finset.mem_Icc.mpr ⟨by omega, hk1⟩⟩, hcoeff, add_smul, smul_smul,
          mul_neg, ← mul_inv, neg_smul]; abel
      · rw [ite_eq_right fun ⟨_, hm⟩ ↦ hk1 (Finset.mem_Icc.mp hm).2]
        simp [coeff, Finset.Icc_eq_empty (by omega : ¬(k + 1 ≤ S)),
          Finset.Icc_eq_empty (by omega : ¬(k + 2 ≤ S))]
    · rw [ite_eq_right hE, ite_eq_right hE, ite_eq_right fun h ↦ hE h.1, map_zero, smul_zero,
        add_zero]
  have hx_norm : ‖x‖ ≤ tnorm hadm := eq_admissSolutionOp_of_solves hadm hsol ▸
    ((admissSolutionOp hadm).le_opNorm y).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((AdmissZeroSpace.norm_le_iff zero_le_one).mpr hy_bdd)).trans (le_max_left _ _))
  have hpt := (x.pointwise_norm_le 0 ω₁ k₀).trans hx_norm
  have hx_val : x 0 ω₁ k₀ = coeff ω₁ k₀ • Φ k₀ 0 ω₁.1 z₀ := by
    change xFun 0 ω₁ k₀ = _; dsimp only [xFun, z]; rw [ite_eq_left hω₁_mem, hy_init]
  have hc_nn : 0 ≤ coeff ω₁ k₀ := Finset.sum_nonneg fun j _ ↦
    inv_nonneg.mpr (mul_nonneg (hμ.growthRatio_pos j).le (hfk_pos j).le)
  rw [Nat.zero_add, hx_val, N.map_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn,
    show coeff ω₁ k₀ = ∑ j ∈ Finset.Icc (k₀ + 1) S,
      (growthRatio μ_rate j * orbNorm hs Φ N ω₁ z₀ j)⁻¹ from
        Finset.sum_congr rfl fun j _ ↦ by rw [hfk_eq j]] at hpt
  exact (le_of_eq (by dsimp [orbNorm]; ring)).trans hpt

include hμ hw hbg in
private lemma lowerConst_pos (ℓ : ℕ) (ω : ↥s) : 0 < lowerConst hadm η L₁ lam_bg M ℓ ω := by
  obtain ⟨_, hlam_pos, _, hM_ge, _⟩ := hasBoundedGrowthOn_iff.mp hbg
  have hpow_lt : L₁ ^ (-lam_bg ℓ ω) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (hasGrowthWindow_iff.mp hw).1 (neg_lt_zero.mpr (hlam_pos ℓ ω))
  exact div_pos (mul_pos (hC ℓ ω) (sub_pos.mpr hpow_lt))
    (mul_pos (mul_pos (mul_pos (zero_lt_one.trans_le (hM_ge ℓ ω)) (hlam_pos ℓ ω))
      (tnorm_pos hadm)) (Real.rpow_pos_of_pos hμ.eta_pos (lam_bg ℓ ω)))

include hθ hΦ hμ hw hC_rv hbg in
private lemma lower_bound_orbit {ω₁ : ↥s} {z₀ : X}
    (hz₀ : z₀ ∈ effectiveUnstableZero hadm ω₁) {k m : ℕ} (hkm : k ≤ m) :
    lowerConst hadm η L₁ lam_bg M 0 ω₁ * orbNorm hs Φ N ω₁ z₀ k ≤ orbNorm hs Φ N ω₁ z₀ m := by
  rcases eq_or_ne z₀ 0 with rfl | hz₀_ne
  · simp [orbNorm_zero]
  obtain ⟨_, hlam_pos_fn, _, hM_ge_fn, _⟩ := hasBoundedGrowthOn_iff.mp hbg
  obtain ⟨hL₁, _, hw_step⟩ := hasGrowthWindow_iff.mp hw
  set S := q (m + 1) - 1
  have hq_ge : m + 2 ≤ q (m + 1) := (hw_step (m + 1)).1
  have hC_orb_pos : 0 < C 0 ω₁ * orbNorm hs Φ N ω₁ z₀ k :=
    mul_pos (hC 0 ω₁) (orbNorm_pos hθ hΦ hC_rv hadm hz₀ hz₀_ne k)
  have hsum_res := (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.add_le_add_right hkm 1))
      fun j _ _ ↦ inv_nonneg.mpr
        (mul_nonneg (hμ.growthRatio_pos j).le (orbNorm_nonneg ω₁ z₀ j))) hC_orb_pos.le).trans
    (unstable_sum_est hθ hΦ hμ hC_rv hadm hz₀ hz₀_ne (k₀ := k) (S := S) (by omega))
  set lam := lam_bg 0 ω₁
  have hlam_pos : 0 < lam := hlam_pos_fn 0 ω₁
  have hM_pos : 0 < M 0 ω₁ := zero_lt_one.trans_le (hM_ge_fn 0 ω₁)
  have horb_m_pos : 0 < orbNorm hs Φ N ω₁ z₀ m := orbNorm_pos hθ hΦ hC_rv hadm hz₀ hz₀_ne m
  have hterm_lo : ∀ j ∈ Finset.Icc (m + 1) S,
      (M 0 ω₁ * orbNorm hs Φ N ω₁ z₀ m)⁻¹ * μ_rate m ^ lam *
          (μ_rate j ^ (-(lam + 1)) * growthDiff μ_rate j) ≤
        (growthRatio μ_rate j * orbNorm hs Φ N ω₁ z₀ j)⁻¹ := fun j hj ↦ by
    have hmj : m ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hbg_j : orbNorm hs Φ N ω₁ z₀ j ≤
        M 0 ω₁ * (μ_rate j / μ_rate m) ^ lam * orbNorm hs Φ N ω₁ z₀ m := by
      simpa [Nat.add_sub_of_le hmj] using orbNorm_boundedGrowth hθ hΦ hbg ω₁ z₀ m (j - m)
    have hinv := inv_anti₀ (mul_pos (hμ.growthRatio_pos j) (orbNorm_pos hθ hΦ hC_rv hadm hz₀
      hz₀_ne j)) (mul_le_mul_of_nonneg_left hbg_j (hμ.growthRatio_pos j).le)
    have hμj := hμ.pos j; have hμm := hμ.pos m
    have hrp : μ_rate j ^ (-(lam + 1)) = (μ_rate j ^ lam)⁻¹ * (μ_rate j)⁻¹ := by
      rw [show -(lam + 1) = -lam + (-1 : ℝ) by ring, Real.rpow_add hμj,
        Real.rpow_neg hμj.le, Real.rpow_neg_one]
    have halg : (growthRatio μ_rate j *
        (M 0 ω₁ * (μ_rate j / μ_rate m) ^ lam * orbNorm hs Φ N ω₁ z₀ m))⁻¹ =
        (M 0 ω₁ * orbNorm hs Φ N ω₁ z₀ m)⁻¹ * μ_rate m ^ lam *
          (μ_rate j ^ (-(lam + 1)) * growthDiff μ_rate j) := by
      rw [growthRatio_def, Real.div_rpow hμj.le hμm.le, hrp]
      field_simp [hμj.ne', hμm.ne', (hμ.growthDiff_pos j).ne', hM_pos.ne', horb_m_pos.ne',
        (Real.rpow_pos_of_pos hμj lam).ne', (Real.rpow_pos_of_pos hμm lam).ne']
    exact halg ▸ hinv
  have hint_lo := (sum_rpow_mul_growthDiff_bounds hμ (by linarith : 0 < lam + 1)
    (by linarith : lam + 1 ≠ 1) (by omega : m + 1 ≤ S)).1
  rw [show S + 1 = q (m + 1) by omega, show (1 : ℝ) - (lam + 1) = -lam by ring,
    show (μ_rate (q (m + 1)) ^ (-lam) - μ_rate (m + 1) ^ (-lam)) / (-lam) =
      (μ_rate (m + 1) ^ (-lam) - μ_rate (q (m + 1)) ^ (-lam)) / lam by ring] at hint_lo
  have hdiff_lo : μ_rate (m + 1) ^ (-lam) * (1 - L₁ ^ (-lam)) ≤
      μ_rate (m + 1) ^ (-lam) - μ_rate (q (m + 1)) ^ (-lam) := by
    have hq_ratio := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hL₁) (hw_step (m + 1)).2.1
      (by linarith : -lam ≤ 0)
    have hmul_eq : μ_rate (m + 1) ^ (-lam) * (μ_rate (q (m + 1)) / μ_rate (m + 1)) ^ (-lam) =
        μ_rate (q (m + 1)) ^ (-lam) := by
      rw [← Real.mul_rpow (hμ.pos (m + 1)).le (hμ.div_pos _ _).le,
        mul_div_cancel₀ _ (hμ.ne_zero (m + 1))]
    nlinarith [Real.rpow_pos_of_pos (hμ.pos (m + 1)) (-lam)]
  have hη_step : (η ^ lam)⁻¹ ≤ μ_rate m ^ lam * μ_rate (m + 1) ^ (-lam) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (hμ.pos (m + 1)) (hμ.mul_le m) (by linarith : -lam ≤ 0)
    rw [Real.mul_rpow hμ.eta_pos.le (hμ.pos m).le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (hμ.pos m) lam).le
    rwa [mul_left_comm, ← Real.rpow_add (hμ.pos m), add_neg_cancel, Real.rpow_zero, mul_one,
      Real.rpow_neg hμ.eta_pos.le] at h2
  have h1L_nn : 0 ≤ (1 - L₁ ^ (-lam)) / lam := div_nonneg
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hL₁ (neg_lt_zero.mpr hlam_pos))).le hlam_pos.le
  have hcore_lo : (1 - L₁ ^ (-lam)) / (lam * η ^ lam) ≤
      μ_rate m ^ lam * ∑ j ∈ Finset.Icc (m + 1) S,
        μ_rate j ^ (-(lam + 1)) * growthDiff μ_rate j := by
    rw [div_mul_eq_div_div, div_eq_mul_inv (_ / _), mul_comm _ (η ^ lam)⁻¹]
    refine (mul_le_mul_of_nonneg_right hη_step h1L_nn).trans ?_
    rw [mul_assoc, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hdiff_lo hlam_pos.le).trans
      hint_lo) (Real.rpow_pos_of_pos (hμ.pos m) lam).le
  have hsum_lo : (M 0 ω₁ * orbNorm hs Φ N ω₁ z₀ m)⁻¹ * ((1 - L₁ ^ (-lam)) / (lam * η ^ lam)) ≤
      ∑ j ∈ Finset.Icc (m + 1) S, (growthRatio μ_rate j * orbNorm hs Φ N ω₁ z₀ j)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hcore_lo
      (inv_nonneg.mpr (mul_pos hM_pos horb_m_pos).le)).trans ?_
    rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_le_sum hterm_lo
  have hcomb := (mul_le_mul_of_nonneg_left hsum_lo hC_orb_pos.le).trans hsum_res
  have hrew : C 0 ω₁ * orbNorm hs Φ N ω₁ z₀ k *
      ((M 0 ω₁ * orbNorm hs Φ N ω₁ z₀ m)⁻¹ * ((1 - L₁ ^ (-lam)) / (lam * η ^ lam))) =
      C 0 ω₁ * (1 - L₁ ^ (-lam)) * orbNorm hs Φ N ω₁ z₀ k /
        (M 0 ω₁ * lam * η ^ lam * orbNorm hs Φ N ω₁ z₀ m) := by
    field_simp [hM_pos.ne', horb_m_pos.ne', hlam_pos.ne', (Real.rpow_pos_of_pos hμ.eta_pos lam).ne']
  rw [hrew, div_le_iff₀ (mul_pos (mul_pos (mul_pos hM_pos hlam_pos)
    (Real.rpow_pos_of_pos hμ.eta_pos lam)) horb_m_pos)] at hcomb
  change (C 0 ω₁ * (1 - L₁ ^ (-lam)) / (M 0 ω₁ * lam * tnorm hadm * η ^ lam)) *
    orbNorm hs Φ N ω₁ z₀ k ≤ orbNorm hs Φ N ω₁ z₀ m
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (mul_pos (mul_pos hM_pos hlam_pos)
    (tnorm_pos hadm)) (Real.rpow_pos_of_pos hμ.eta_pos lam))]; linarith

include hθ hΦ hμ hw hC_rv hbg in
private lemma exp_step_orbit {ω₁ : ↥s} {z₀ : X}
    (hz₀ : z₀ ∈ effectiveUnstableZero hadm ω₁) {k m : ℕ} (hkm : k < m)
    (hN₀ : threshRV hadm η L₁ lam_bg M 0 ω₁ * μ_rate k ≤ μ_rate m) :
    Real.exp 1 * orbNorm hs Φ N ω₁ z₀ k ≤ orbNorm hs Φ N ω₁ z₀ m := by
  rcases eq_or_ne z₀ 0 with rfl | hz₀_ne
  · simp [orbNorm_zero]
  set L₀ := lowerConst hadm η L₁ lam_bg M 0 ω₁
  have hL₀_pos : 0 < L₀ := lowerConst_pos hμ hw hadm hbg 0 ω₁
  have horb_m_pos : 0 < orbNorm hs Φ N ω₁ z₀ m := orbNorm_pos hθ hΦ hC_rv hadm hz₀ hz₀_ne m
  have hterm_lo : ∀ j ∈ Finset.Icc (k + 1) m,
      (L₀ / orbNorm hs Φ N ω₁ z₀ m) * (growthDiff μ_rate j / μ_rate j) ≤
        (growthRatio μ_rate j * orbNorm hs Φ N ω₁ z₀ j)⁻¹ := fun j hj ↦ by
    have hj_le := (le_div_iff₀' hL₀_pos).mpr
      (lower_bound_orbit hθ hΦ hμ hw hC_rv hadm hbg hz₀ (Finset.mem_Icc.mp hj).2)
    have hinv := inv_anti₀ (mul_pos (hμ.growthRatio_pos j) (orbNorm_pos hθ hΦ hC_rv hadm hz₀
      hz₀_ne j)) (mul_le_mul_of_nonneg_left hj_le (hμ.growthRatio_pos j).le)
    have halg : (growthRatio μ_rate j * (orbNorm hs Φ N ω₁ z₀ m / L₀))⁻¹ =
        (L₀ / orbNorm hs Φ N ω₁ z₀ m) * (growthDiff μ_rate j / μ_rate j) := by
      rw [growthRatio_def]
      field_simp [(hμ.pos j).ne', (hμ.growthDiff_pos j).ne', hL₀_pos.ne', horb_m_pos.ne']
    exact halg ▸ hinv
  set E_arg := Real.exp 1 * tnorm hadm / (C 0 ω₁ * L₀)
  have hexp_le : Real.exp E_arg ≤ μ_rate (m + 1) / μ_rate (k + 1) := by
    rw [le_div_iff₀ (hμ.pos (k + 1))]
    refine (mul_le_mul_of_nonneg_left (hμ.mul_le k) (Real.exp_pos E_arg).le).trans ?_
    exact (le_of_eq (by dsimp [threshRV, E_arg, L₀]; ring)).trans
      (hN₀.trans (hμ.le_of_le (Nat.le_succ m)))
  have hsum_lo : (L₀ / orbNorm hs Φ N ω₁ z₀ m) * E_arg ≤
      ∑ j ∈ Finset.Icc (k + 1) m, (growthRatio μ_rate j * orbNorm hs Φ N ω₁ z₀ j)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (Real.log_exp E_arg ▸
      (Real.log_le_log (Real.exp_pos E_arg) hexp_le).trans
        (sum_growthDiff_div_bounds hμ (Nat.succ_le_of_lt hkm)).1)
      (div_pos hL₀_pos horb_m_pos).le).trans ?_
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_lo
  have hcomb := (mul_le_mul_of_nonneg_left hsum_lo (mul_nonneg (hC 0 ω₁).le
    (orbNorm_nonneg ω₁ z₀ k))).trans (unstable_sum_est hθ hΦ hμ hC_rv hadm hz₀ hz₀_ne hkm)
  have hrew : C 0 ω₁ * orbNorm hs Φ N ω₁ z₀ k * ((L₀ / orbNorm hs Φ N ω₁ z₀ m) * E_arg) =
      Real.exp 1 * orbNorm hs Φ N ω₁ z₀ k * tnorm hadm / orbNorm hs Φ N ω₁ z₀ m := by
    dsimp [E_arg]; field_simp [(hC 0 ω₁).ne', hL₀_pos.ne', horb_m_pos.ne']
  rw [hrew, div_le_iff₀ horb_m_pos] at hcomb
  exact le_of_mul_le_mul_right (by linarith : (Real.exp 1 * orbNorm hs Φ N ω₁ z₀ k) * tnorm hadm ≤
    orbNorm hs Φ N ω₁ z₀ m * tnorm hadm) (tnorm_pos hadm)

include hμ hw in
private lemma thresh_le_pow_winSteps (ℓ : ℕ) (ω : ↥s) :
    threshRV hadm η L₁ lam_bg M ℓ ω ≤ L₁ ^ winSteps hadm η L₁ lam_bg M ℓ ω := by
  have hL₁ : 1 < L₁ := (hasGrowthWindow_iff.mp hw).1
  set K₀ := winSteps hadm η L₁ lam_bg M ℓ ω
  exact (Real.log_le_log_iff (mul_pos hμ.eta_pos (Real.exp_pos _))
    (pow_pos (zero_lt_one.trans hL₁) K₀)).mp (Real.log_pow L₁ K₀ ▸ (div_le_iff₀
      (Real.log_pos hL₁)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))))

include hθ hΦ hμ hw hC_rv hbg in
private lemma iter_exp_orbit {ω₁ : ↥s} {z₀ : X}
    (hz₀ : z₀ ∈ effectiveUnstableZero hadm ω₁) (ℓ r : ℕ) :
    (Real.exp 1) ^ r * orbNorm hs Φ N ω₁ z₀ ℓ ≤
      orbNorm hs Φ N ω₁ z₀ (windowIter q ℓ (r * winSteps hadm η L₁ lam_bg M 0 ω₁)) := by
  set K₀ := winSteps hadm η L₁ lam_bg M 0 ω₁
  have hK₀_pos : 0 < K₀ := Nat.zero_lt_one.trans_le (le_max_left _ _)
  induction r with
  | zero => simp
  | succ r ih =>
    set a := windowIter q ℓ (r * K₀)
    have hab : a < windowIter q a K₀ := by
      simpa [windowIter_zero] using hw.strictMono_windowIter a hK₀_pos
    have hN₀ : threshRV hadm η L₁ lam_bg M 0 ω₁ * μ_rate a ≤ μ_rate (windowIter q a K₀) :=
      (le_div_iff₀ (hμ.pos a)).mp ((thresh_le_pow_winSteps hμ hw hadm 0 ω₁).trans
        (hw.pow_bounds_windowIter hμ.isGrowthRate a K₀).1)
    rw [Nat.succ_mul, windowIter_add, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos 1).le).trans
      (exp_step_orbit hθ hΦ hμ hw hC_rv hadm hbg hz₀ hab hN₀)

include hθ hΦ hμ hw hC_rv hbg in
private lemma growth_orbit {ω₁ : ↥s} {z₀ : X}
    (hz₀ : z₀ ∈ effectiveUnstableZero hadm ω₁) (ℓ n : ℕ) :
    orbNorm hs Φ N ω₁ z₀ ℓ ≤
      (Real.exp 1 / lowerConst hadm η L₁ lam_bg M 0 ω₁) *
        (μ_rate (ℓ + n) / μ_rate ℓ) ^
          (-(((winSteps hadm η L₁ lam_bg M 0 ω₁ : ℝ) * Real.log L₂)⁻¹)) *
        orbNorm hs Φ N ω₁ z₀ (ℓ + n) := by
  classical
  have hL₂ : 1 < L₂ := (hasGrowthWindow_iff.mp hw).2.1
  set L₀ := lowerConst hadm η L₁ lam_bg M 0 ω₁
  set K₀ := winSteps hadm η L₁ lam_bg M 0 ω₁
  have hL₀_pos : 0 < L₀ := lowerConst_pos hμ hw hadm hbg 0 ω₁
  have hK₀_one : 1 ≤ K₀ := le_max_left _ _
  have hex : ∃ m : ℕ, ℓ + n < windowIter q ℓ (m * K₀) :=
    ⟨n + 1, by linarith [hw.le_windowIter_add ℓ ((n + 1) * K₀),
      Nat.le_mul_of_pos_right (n + 1) hK₀_one]⟩
  set m₀ := Nat.find hex
  have hspec : ℓ + n < windowIter q ℓ (m₀ * K₀) := Nat.find_spec hex
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by rw [h0, Nat.zero_mul, windowIter_zero] at hspec; omega
  set r := m₀ - 1
  have hr_le : windowIter q ℓ (r * K₀) ≤ ℓ + n :=
    Nat.le_of_not_lt (Nat.find_min hex (by omega : r < m₀))
  have hr_lt : ℓ + n < windowIter q ℓ ((r + 1) * K₀) :=
    (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm₀_ne)) ▸ hspec
  have horb_lo := (mul_le_mul_of_nonneg_left (iter_exp_orbit hθ hΦ hμ hw hC_rv hadm hbg hz₀ ℓ r)
    hL₀_pos.le).trans (lower_bound_orbit hθ hΦ hμ hw hC_rv hadm hbg hz₀ hr_le)
  have hratio_up : μ_rate (ℓ + n) / μ_rate ℓ ≤ L₂ ^ ((r + 1) * K₀) :=
    (div_le_div_of_nonneg_right (hμ.le_of_le hr_lt.le) (hμ.pos ℓ).le).trans
      (hw.pow_bounds_windowIter hμ.isGrowthRate ℓ ((r + 1) * K₀)).2
  set b₀ : ℝ := ((K₀ : ℝ) * Real.log L₂)⁻¹
  have hlogL₂ : 0 < Real.log L₂ := Real.log_pos hL₂
  have hK₀_pos : 0 < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_one
  have hexp_r_lo : (Real.exp 1)⁻¹ * (μ_rate (ℓ + n) / μ_rate ℓ) ^ b₀ ≤ (Real.exp 1) ^ r := by
    rw [inv_mul_le_iff₀ (Real.exp_pos 1), mul_comm]
    refine (Real.rpow_le_rpow (hμ.div_pos (ℓ + n) ℓ).le hratio_up
      (inv_pos.mpr (mul_pos hK₀_pos hlogL₂)).le).trans_eq ?_
    have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₂_pos.le, Real.rpow_def_of_pos hL₂_pos]
    have hexp_eq : Real.log L₂ * ((((r + 1) * K₀ : ℕ) : ℝ) * ((K₀ : ℝ) * Real.log L₂)⁻¹) =
        (r : ℝ) * 1 + 1 := by push_cast; field_simp [hK₀_pos.ne', hlogL₂.ne']
    rw [hexp_eq, Real.exp_add, Real.exp_nat_mul]
  have hfull_lo := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hexp_r_lo (orbNorm_nonneg ω₁ z₀ ℓ)) hL₀_pos.le).trans horb_lo
  have hden_pos : 0 < L₀ * (Real.exp 1)⁻¹ * (μ_rate (ℓ + n) / μ_rate ℓ) ^ b₀ :=
    mul_pos (mul_pos hL₀_pos (inv_pos.mpr (Real.exp_pos 1)))
      (Real.rpow_pos_of_pos (hμ.div_pos (ℓ + n) ℓ) b₀)
  refine ((le_div_iff₀' hden_pos).mpr (by linarith :
    L₀ * (Real.exp 1)⁻¹ * (μ_rate (ℓ + n) / μ_rate ℓ) ^ b₀ * orbNorm hs Φ N ω₁ z₀ ℓ ≤
      orbNorm hs Φ N ω₁ z₀ (ℓ + n))).trans_eq ?_
  rw [Real.rpow_neg (hμ.div_pos (ℓ + n) ℓ).le]
  field_simp [hL₀_pos.ne', (Real.exp_pos 1).ne',
    (Real.rpow_pos_of_pos (hμ.div_pos (ℓ + n) ℓ) b₀).ne']

end OrbitEstimates

end Helpers

/-- Backward contraction estimate along unstable fibers: if `(𝒴_C^Π(Ω̃), 𝒴^0(Ω̃))` is admissible
for `(Φ, μ_rate)` and `Φ` has bounded `μ_rate`-growth with respect to `N`, then there exist
positive forward `Θ`-invariant random variables `D₂, b` giving backward `μ_rate`-decay of
`Φ(-n, ℓ + n, θ^n ω)` along every unstable fiber `Z_{Θ^n(ℓ, ω)}`. -/
theorem unstable_decay_of_admissible {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ_meas) {s : Set Ω} {hs : IsZActionInvariant θ s}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} (hΦ : IsLinearNRDS θ Φ)
    {μ_rate : ℕ → ℝ} {η : ℝ} (hμ : IsGrowthRateWith μ_rate η)
    {q : ℕ → ℕ} {L₁ L₂ : ℝ} (hw : HasGrowthWindow μ_rate q L₁ L₂)
    {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)}
    {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω} (hC_rv : IsSkewShiftRV hs C)
    (hadm : IsAdmissible hs Φ μ_rate N P C hC)
    {lam_bg M : ℕ → ↥s → ℝ} (hbg : HasBoundedGrowthOn hs Φ μ_rate N lam_bg M) :
    ∃ D₂ b : ℕ → ↥s → ℝ,
      IsSkewShiftRV hs D₂ ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < D₂ ℓ ω) ∧
      IsSkewShiftRV hs b ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < b ℓ ω) ∧
      ∀ (n ℓ : ℕ) (ω : ↥s),
        ∀ v ∈ unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω),
          N ℓ ω.1 (splittingBackLinear hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω v) ≤
            D₂ ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-b ℓ ω) *
              N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 v := by
  have hL₂ : 1 < L₂ := (hasGrowthWindow_iff.mp hw).2.1
  let D₂ : ℕ → ↥s → ℝ := fun ℓ ω ↦ Real.exp 1 / lowerConst hadm η L₁ lam_bg M ℓ ω
  let b : ℕ → ↥s → ℝ := fun ℓ ω ↦ ((winSteps hadm η L₁ lam_bg M ℓ ω : ℝ) * Real.log L₂)⁻¹
  have hD₂_rv : IsSkewShiftRV hs D₂ := (IsSkewShiftRV.const hs (Real.exp 1)).div
    (isSkewShiftRV_lowerConst hC_rv hadm η L₁ hbg)
  have hb_rv : IsSkewShiftRV hs b := ((IsSkewShiftRV.natCeil_max_one
    (((isSkewShiftRV_threshRV hC_rv hadm η L₁ hbg).log).div
      (IsSkewShiftRV.const hs (Real.log L₁)))).mul (IsSkewShiftRV.const hs (Real.log L₂))).inv
  refine ⟨D₂, b, hD₂_rv, fun ℓ ω ↦ div_pos (Real.exp_pos 1) (lowerConst_pos hμ hw hadm hbg ℓ ω),
    hb_rv, fun ℓ ω ↦ inv_pos.mpr (mul_pos
      (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le (le_max_left _ _))) (Real.log_pos hL₂)),
    fun n ℓ ω v hv ↦ ?_⟩
  set ω₁ := zActionRestrict hs (-(ℓ : ℤ)) ω
  have hbase : zActionRestrict hs (-((ℓ + n : ℕ) : ℤ)) (zActionRestrict hs (n : ℤ) ω) = ω₁ := by
    dsimp [ω₁]; rw [← zActionRestrict_add hθ]; congr 1; omega
  obtain ⟨z₀, hz₀, hv_eq⟩ := mem_unstableSubspace.mp hv
  rw [hbase] at hz₀ hv_eq
  set z_ℓ := Φ ℓ 0 ω₁.1 z₀
  have hθ_inv : θ (ℓ : ℤ) ω₁.1 = ω.1 := by dsimp [ω₁]; rw [coe_zActionRestrict, hθ.apply_neg_self]
  have hback : splittingBackLinear hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω v = z_ℓ := by
    have hcoc := hΦ.add_apply n ℓ 0 ω₁.1 z₀
    rw [Nat.zero_add, hθ_inv, Nat.add_comm n ℓ, hv_eq] at hcoc; rw [hcoc]
    exact splittingBackLinear_of_mem_unstable hθ hΦ hμ.isGrowthRate hC_rv hadm n ℓ ω
      (mem_unstableSubspace.mpr ⟨z₀, hz₀, rfl⟩)
  have horb_ℓ : orbNorm hs Φ N ω₁ z₀ ℓ = N ℓ ω.1 z_ℓ := by
    dsimp only [orbNorm, z_ℓ, ω₁]; rw [zActionRestrict_self_neg hθ]
  have horb_n : orbNorm hs Φ N ω₁ z₀ (ℓ + n) = N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 v := by
    dsimp only [orbNorm, ω₁]; rw [← zActionRestrict_add hθ, hv_eq]; congr 3; omega
  have hgrow : orbNorm hs Φ N ω₁ z₀ ℓ ≤
      D₂ 0 ω₁ * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-b 0 ω₁) * orbNorm hs Φ N ω₁ z₀ (ℓ + n) :=
    growth_orbit hθ hΦ hμ hw hC_rv hadm hbg hz₀ ℓ n
  rwa [hback, ← horb_ℓ, ← horb_n, ← (by simpa [ω₁] using hD₂_rv.shift_sub hθ (le_refl ℓ) ω :
    D₂ 0 ω₁ = D₂ ℓ ω), ← (by simpa [ω₁] using hb_rv.shift_sub hθ (le_refl ℓ) ω : b 0 ω₁ = b ℓ ω)]

end Papers.arxiv_2410_13697
