module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua M. Siktar, "Existence of Solutions
   for Fractional Optimal Control Problems with Superlinear-subcritical Controls",
   arXiv:2408.09586, https://arxiv.org/abs/2408.09586. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NemytskiiMountainPass
public import PaperLib.Analysis.PDE.NemytskiiPotential
public import PaperLib.Analysis.Sobolev.CylinderMorrey
public import PaperLib.Analysis.Sobolev.FractionalExtension
public import PaperLib.Analysis.Sobolev.FractionalRellich
public import Papers.arxiv_2408_09586.Defs
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Functional Embeddings and Existence of Nontrivial States (Section 2.3)

Formalization of Section 2.3 (Lemma 2.5 embeddings and Propositions 2.6–2.7 existence of
nontrivial weak solutions to the nonlocal and local state equations) of Joshua M. Siktar,
*Existence of Solutions for Fractional Optimal Control Problems with Superlinear-subcritical
Controls* (`arXiv:2408.09586v1`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09586

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace Interval
open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Functional-Analytic Embeddings (Lemma 2.5) -/

section Embeddings

variable {n : ℕ}

private lemma wsp_lp_ne_top {Ω : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ HsSpace Ω s) :
    ∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ := by
  have hmem := (TauCeti.memWsp_def 2 s Ω u).mp (mem_hsSpace_iff.mp hu)
  have he := hmem.1.eLpNorm_lt_top
  rw [ENNReal.ofReal_ofNat, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hmem.1.aestronglyMeasurable, ENNReal.toReal_ofNat] at he
  intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at he; exact lt_irrefl ⊤ he

/-- Comparison `TauCeti.wspNorm 2 s Ω u ≤ hsNorm Ω s u` on `HsSpace Ω s`. -/
theorem wspNorm_two_le_hsNorm {Ω : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ HsSpace Ω s) :
    TauCeti.wspNorm 2 s Ω u ≤ hsNorm Ω s u := by
  have hmem := (TauCeti.memWsp_def 2 s Ω u).mp (mem_hsSpace_iff.mp hu)
  set A : ℝ := (∫⁻ x in Ω, ‖u x‖ₑ ^ (2 : ℝ) ∂volume).toReal
  set B : ℝ := (TauCeti.gagliardoEnergy 2 s Ω u).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hlp_eq : (eLpNorm u 2 (volume.restrict Ω)).toReal = A ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hmem.1.aestronglyMeasurable, ENNReal.toReal_ofNat, ENNReal.toReal_rpow]
  rw [TauCeti.wspNorm_def, hsNorm_def, hsSeminorm_def, TauCeti.gagliardoSeminorm_def, hlp_eq,
    ENNReal.toReal_add (wsp_lp_ne_top hu) hmem.2]
  change (A + B) ^ (1 / (2 : ℝ)) ≤ A ^ (1 / (2 : ℝ)) + B ^ (1 / (2 : ℝ))
  have hsq : A + B ≤ (A ^ (1 / (2 : ℝ)) + B ^ (1 / (2 : ℝ))) ^ 2 := by
    have hA_sq : (A ^ (1 / (2 : ℝ))) ^ 2 = A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
    have hB_sq : (B ^ (1 / (2 : ℝ))) ^ 2 = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num
    nlinarith [Real.rpow_nonneg hA (1 / (2 : ℝ)), Real.rpow_nonneg hB (1 / (2 : ℝ))]
  calc (A + B) ^ (1 / (2 : ℝ))
      ≤ ((A ^ (1 / (2 : ℝ)) + B ^ (1 / (2 : ℝ))) ^ 2) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hsq (by positivity)
    _ = A ^ (1 / (2 : ℝ)) + B ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- Comparison `hsNorm Ω s u ≤ 2 * TauCeti.wspNorm 2 s Ω u` on `HsSpace Ω s`. -/
theorem hsNorm_le_two_mul_wspNorm_two {Ω : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ HsSpace Ω s) :
    hsNorm Ω s u ≤ 2 * TauCeti.wspNorm 2 s Ω u := by
  have hmem := (TauCeti.memWsp_def 2 s Ω u).mp (mem_hsSpace_iff.mp hu)
  have hlp_le : (eLpNorm u 2 (volume.restrict Ω)).toReal ≤ TauCeti.wspNorm 2 s Ω u := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hmem.1.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      TauCeti.wspNorm_def]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨wsp_lp_ne_top hu, hmem.2⟩) le_self_add) (by norm_num)
  have hsemi_le : hsSeminorm Ω s u ≤ TauCeti.wspNorm 2 s Ω u :=
    TauCeti.gagliardoSeminorm_le_wspNorm zero_lt_two s Ω (wsp_lp_ne_top hu) hmem.2
  rw [hsNorm_def]; linarith

/-- **Lemma 2.5 (`P2`)**: on a bounded Lipschitz domain `Ω ⊂ ℝ^n` with `0 < s < 1` and `2 s < n`,
every `H^s(Ω)`-bounded sequence admits a subsequence converging in `L^q(Ω)` for every
`q ∈ [1, 2^*_s)`. -/
theorem hsSpace_compactEmbedding_lp (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hs2 : 2 * s < (n : ℝ)) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain Ω) {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ k, u k ∈ HsSpace Ω s) {M : ℝ} (hM : ∀ k, hsNorm Ω s (u k) ≤ M)
    {q : ℝ} (hq : q ∈ Set.Ico 1 (sobolevCritFrac n s)) :
    ∃ (u_lim : EuclideanSpace ℝ (Fin n) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto
        (fun j ↦ eLpNorm (u (φ j) - u_lim) (ENNReal.ofReal q) (volume.restrict Ω))
        Filter.atTop (nhds 0) :=
  MeasureTheory.exists_subseq_tendsto_eLpNorm_of_bounded_wspNorm hn hs0 hs1 hs2 hΩ
    (fun k ↦ mem_hsSpace_iff.mp (hu k)) (fun k ↦ (wspNorm_two_le_hsNorm (hu k)).trans (hM k))
    hq.1 hq.2

/-- **Lemma 2.5 (`P4`)**: for `r > n + 1` and `M > 0`, `W^{1,r}(Ω × (-M, M))` embeds compactly
and continuously into `C_b(Ω × (-M, M))`. -/
theorem cylinderW1r_compactEmbedding_continuous (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {M r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (hM : 0 < M) (hr : (n : ℝ) + 1 < r) :
    ∃ T : W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r) →L[ℝ]
        ((MeasureTheory.cylinderOpen Ω M : Set _) →ᵇ ℝ),
      IsCompactOperator T ∧
        ∀ w, ∀ᵐ z ∂volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _),
          ∀ hz : z ∈ MeasureTheory.cylinderOpen Ω M, T w ⟨z, hz⟩ = W1p.value w z :=
  MeasureTheory.exists_compact_cylinderBoundedContCLM hn hΩ hM hr

private lemma aemeasurable_of_isAdmissibleKernel (hn : 0 < n) {s : ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K) :
    AEMeasurable K volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  have hdenom : AEMeasurable (fun x : E ↦ min (‖x‖ ^ 2) (1 : ℝ)) volume :=
    ((continuous_norm.pow 2).min continuous_const).measurable.aemeasurable
  refine ((hK.integrable_min.aestronglyMeasurable.aemeasurable).div hdenom).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
  exact mul_div_cancel_left₀ (K x)
    (lt_min (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)) zero_lt_one).ne'

private lemma ae_fst_ne_snd (hn : 0 < n) :
    ∀ᵐ z ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume), z.1 ≠ z.2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  rw [ae_iff]; push Not
  change (volume.prod volume) (diagonal E) = 0
  rw [Measure.prod_apply isClosed_diagonal.measurableSet]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpre : Prod.mk x ⁻¹' diagonal E = {x} := by ext y; simp [diagonal, eq_comm]
  dsimp only; rw [hpre]; exact measure_singleton x

private lemma quasiMeasurePreserving_sub :
    QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 - z.2)
      (volume.prod volume) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : (E × E) ≃ᵐ (E × E) :=
    { toFun := fun z ↦ (z.1, z.1 - z.2), invFun := fun z ↦ (z.1, z.1 - z.2)
      left_inv := fun z ↦ by ext <;> simp, right_inv := fun z ↦ by ext <;> simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd) }
  have he_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
    refine ⟨e.measurable, Measure.ext fun S hS ↦ ?_⟩
    rw [Measure.map_apply e.measurable hS, Measure.prod_apply (e.measurable hS),
      Measure.prod_apply hS]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' (e ⁻¹' S) = (fun y ↦ x + -y) ⁻¹' (Prod.mk x ⁻¹' S) := by
      ext y; simp [e, sub_eq_add_neg]
    rw [hpre]
    exact ((measurePreserving_add_left volume x).comp
      (Measure.measurePreserving_neg volume)).measure_preimage
        (measurable_prodMk_left hS).nullMeasurableSet
  exact Measure.quasiMeasurePreserving_snd.comp he_mp.quasiMeasurePreserving

/-- **Lemma 2.5 (`P5`)**: under `IsAdmissibleKernel n s K`, `X(Ω)` embeds continuously into
`H^s(Ω)` with `hsNorm Ω s u ≤ C * xNorm K Ω u`. -/
theorem xSpace_continuousEmbedding_hsSpace (hn : 0 < n) {s : ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, MemXSpace K Ω u →
      u ∈ HsSpace Ω s ∧ hsNorm Ω s u ≤ C * xNorm K Ω u := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  have hfin : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  obtain ⟨lam, hlam, hlb⟩ := hK.lower_bound
  let C : ℝ := max 1 (lam ^ (-(1 / (2 : ℝ))))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u hu ↦ ?_⟩
  have hdiag : ∀ x : E, ∀ᵐ y ∂volume.restrict Ω, x ≠ y := fun x ↦ by
    refine ae_restrict_of_ae ?_; rw [ae_iff]; push Not
    have heq : {y : E | x = y} = {x} := by ext y; simp [eq_comm]
    rw [heq]; exact measure_singleton x
  have hprod_aem : AEMeasurable (fun z : E × E ↦
      ENNReal.ofReal (K (z.1 - z.2)) * ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ))
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict]
    refine ((ENNReal.measurable_ofReal.comp_aemeasurable
      ((aemeasurable_of_isAdmissibleKernel hn hK).comp_quasiMeasurePreserving
        quasiMeasurePreserving_sub)).mul ?_).mono_measure Measure.restrict_le_self
    exact (((hu.1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hu.1.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).eNorm).pow_const 2
  have hgag_le : ENNReal.ofReal lam * TauCeti.gagliardoEnergy 2 s Ω u ≤
      kernelGagliardoEnergy K Ω u := by
    rw [TauCeti.gagliardoEnergy_def, hfin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hinner_le : ∀ x : E, ENNReal.ofReal lam * ∫⁻ y in Ω,
        ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume ≤
        ∫⁻ y in Ω, ENNReal.ofReal (K (x - y)) * ‖u x - u y‖ₑ ^ (2 : ℝ) ∂volume := fun x ↦ by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hdiag x] with y hxy
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hlam_pt : ENNReal.ofReal lam / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ≤
          ENNReal.ofReal (K (x - y)) := by
        rw [div_eq_mul_inv, ← ENNReal.rpow_neg, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hne), ← ENNReal.ofReal_mul hlam.le]
        exact ENNReal.ofReal_le_ofReal (hlb (x - y) hne)
      calc ENNReal.ofReal lam * (‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s))
          = (ENNReal.ofReal lam / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s)) * ‖u x - u y‖ₑ ^ (2 : ℝ) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ ≤ ENNReal.ofReal (K (x - y)) * ‖u x - u y‖ₑ ^ (2 : ℝ) := mul_le_mul_left hlam_pt _
    calc ∫⁻ x in Ω, ENNReal.ofReal lam * ∫⁻ y in Ω,
            ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume ∂volume
        ≤ ∫⁻ x in Ω, ∫⁻ y in Ω,
            ENNReal.ofReal (K (x - y)) * ‖u x - u y‖ₑ ^ (2 : ℝ) ∂volume ∂volume :=
          lintegral_mono hinner_le
      _ = ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (K (z.1 - z.2)) * ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ)
            ∂(volume.prod volume) := by rw [← Measure.prod_restrict, lintegral_prod _ hprod_aem]
      _ ≤ kernelGagliardoEnergy K Ω u :=
          lintegral_mono_set fun z hz ↦ Or.inl ⟨hz.1, trivial⟩
  have hgag_ne : TauCeti.gagliardoEnergy 2 s Ω u ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam).ne'] at hgag_le
    exact hu.2.2 (top_le_iff.mp hgag_le)
  have hgag_mul : TauCeti.gagliardoEnergy 2 s Ω u ≤
      ENNReal.ofReal lam⁻¹ * kernelGagliardoEnergy K Ω u := by
    calc TauCeti.gagliardoEnergy 2 s Ω u
        = ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal lam * TauCeti.gagliardoEnergy 2 s Ω u) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
            inv_mul_cancel₀ hlam.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal lam⁻¹ * kernelGagliardoEnergy K Ω u := mul_le_mul_right hgag_le _
  have hsemi_le : hsSeminorm Ω s u ≤ lam ^ (-(1 / (2 : ℝ))) * xSeminorm K Ω u := by
    have hreal : (TauCeti.gagliardoEnergy 2 s Ω u).toReal ≤
        lam⁻¹ * (kernelGagliardoEnergy K Ω u).toReal := by
      have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2.2) hgag_mul
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hlam.le)] at hm
    rw [hsSeminorm_def, TauCeti.gagliardoSeminorm_def, xSeminorm_def]
    calc ((TauCeti.gagliardoEnergy 2 s Ω u).toReal) ^ (1 / (2 : ℝ))
        ≤ (lam⁻¹ * (kernelGagliardoEnergy K Ω u).toReal) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by positivity)
      _ = lam ^ (-(1 / (2 : ℝ))) * (kernelGagliardoEnergy K Ω u).toReal ^ (1 / (2 : ℝ)) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hlam.le) ENNReal.toReal_nonneg,
            Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
  have hmem2 : MemLp u (ENNReal.ofReal 2) (volume.restrict Ω) := by
    simpa only [ENNReal.ofReal_ofNat] using hu.2.1
  refine ⟨mem_hsSpace_iff.mpr ((TauCeti.memWsp_def 2 s Ω u).mpr ⟨hmem2, hgag_ne⟩), ?_⟩
  rw [hsNorm_def, xNorm_def]
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : lam ^ (-(1 / (2 : ℝ))) ≤ C := le_max_right _ _
  have hlp_nn : 0 ≤ (eLpNorm u 2 (volume.restrict Ω)).toReal := ENNReal.toReal_nonneg
  have hxs_nn : 0 ≤ xSeminorm K Ω u := Real.rpow_nonneg ENNReal.toReal_nonneg _
  nlinarith

private lemma kernelGagliardoEnergy_val_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} (hn : 0 < n) (hK : IsAdmissibleKernel n s K)
    (u : XZeroSpace Ω K) :
    kernelGagliardoEnergy K Ω (u.val : EuclideanSpace ℝ (Fin n) → ℝ) ≤
      ∫⁻ z, ‖u.diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hae_eq : (fun z : E × E ↦ ENNReal.ofReal (K (z.1 - z.2)) *
        ‖u.val z.1 - u.val z.2‖ₑ ^ (2 : ℝ)) =ᵐ[volume.prod volume]
      fun z ↦ ‖u.diff z‖ₑ ^ (2 : ℝ) := by
    filter_upwards [u.diff_ae, ae_fst_ne_snd hn] with z hzd hne
    have hsqrt : ‖Real.sqrt (K (z.1 - z.2))‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (K (z.1 - z.2)) := by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
        Real.sq_sqrt (hK.nonneg _ (sub_ne_zero.mpr hne))]
    rw [hzd, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, hsqrt]
  rw [kernelGagliardoEnergy_def, ← lintegral_congr_ae hae_eq]
  exact setLIntegral_le_lintegral _ _

private lemma lintegral_diff_sq_lt_top {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (u : XZeroSpace Ω K) :
    ∫⁻ z, ‖u.diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ⊤ := by
  have he := (Lp.memLp u.diff).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable u.diff), ENNReal.toReal_ofNat] at he
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at he; exact lt_irrefl ⊤ he

private lemma xSeminorm_val_le_norm_xZeroSpace {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [h : Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (u : XZeroSpace Ω K) : xSeminorm K Ω (u.val : EuclideanSpace ℝ (Fin n) → ℝ) ≤ ‖u‖ := by
  obtain ⟨hn, _, _, _, _, hK⟩ := h.out
  have hnorm_eq : ‖u‖ = (∫⁻ z, ‖u.diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)).toReal ^
      (1 / (2 : ℝ)) := by
    rw [XZeroSpace.norm_eq_norm_diff, Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable u.diff), ENNReal.toReal_ofNat, ENNReal.toReal_rpow]
  rw [xSeminorm_def, hnorm_eq]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (lintegral_diff_sq_lt_top u).ne (kernelGagliardoEnergy_val_le hn hK u))
    (by norm_num)

private lemma xNorm_val_le_mul_norm_xZeroSpace {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧ ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {C_p : ℝ} (hp_val : ∀ u : XZeroSpace Ω K, ‖u.val‖ ≤ C_p * ‖u.diff‖)
    (u : XZeroSpace Ω K) :
    xNorm K Ω (u.val : EuclideanSpace ℝ (Fin n) → ℝ) ≤ (C_p + 1) * ‖u‖ := by
  rw [xNorm_def]
  have h1 : (eLpNorm u.val 2 (volume.restrict Ω)).toReal ≤ C_p * ‖u‖ := by
    calc (eLpNorm u.val 2 (volume.restrict Ω)).toReal
        ≤ (eLpNorm u.val 2 volume).toReal := ENNReal.toReal_mono
          (Lp.eLpNorm_ne_top u.val) (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ = ‖u.val‖ := (Lp.norm_def u.val).symm
      _ ≤ C_p * ‖u‖ := by rw [XZeroSpace.norm_eq_norm_diff]; exact hp_val u
  have h2 := xSeminorm_val_le_norm_xZeroSpace (Ω := Ω) (K := K) u
  linarith

private lemma exists_memLp_and_bound_xZeroSpace (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {q : ℝ} (hq : q ∈ Set.Ico 1 (sobolevCritFrac n s)) :
    ∃ C_emb : ℝ, 0 < C_emb ∧
      ∀ u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K,
        MemLp (u.val : EuclideanSpace ℝ (Fin n) → ℝ) (ENNReal.ofReal q)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        eLpNorm (u.val : EuclideanSpace ℝ (Fin n) → ℝ) (ENNReal.ofReal q)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
            ENNReal.ofReal (C_emb * ‖u‖) := by
  have hn0 : 0 < n := by omega
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hs2 : 2 * s < (n : ℝ) := by have : (2 : ℝ) < n := Nat.cast_lt.mpr hn; linarith
  obtain ⟨C_S, hCS, hsob⟩ := MeasureTheory.exists_eLpNorm_sobolevCrit_le_wspNorm hn0 hs0 hs1 hs2 hΩ
  obtain ⟨C_x, hCx, hx_hs⟩ := xSpace_continuousEmbedding_hsSpace hn0 hK (Ω : Set _)
  obtain ⟨C_p, hCp, hp_val⟩ :=
    XZeroSpace.exists_norm_val_le_norm_diff (Ω := (Ω : Set _)) (K := K) hn0
      Ω.isOpen.measurableSet hbdd hs0 hK
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  have hq0 : 0 < q := by linarith [hq.1]
  have hqs0 : 0 < sobolevCritFrac n s := by linarith [hq.1, hq.2]
  let M_vol : ℝ := (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^
    (1 / q - 1 / sobolevCritFrac n s)
  have hMvol_nn : 0 ≤ M_vol := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let C_emb : ℝ := C_S * C_x * (C_p + 1) * M_vol + 1
  refine ⟨C_emb, by positivity, fun u ↦ ?_⟩
  obtain ⟨hu_hs, hu_hs_le⟩ := hx_hs u.val (XZeroSpace.memXSpace_val hn0 hK u)
  have hxnorm_le := xNorm_val_le_mul_norm_xZeroSpace hp_val u
  have hcrit_le : eLpNorm u.val (ENNReal.ofReal (sobolevCritFrac n s)) μ ≤
      ENNReal.ofReal (C_S * C_x * (C_p + 1) * ‖u‖) := by
    refine (hsob u.val (mem_hsSpace_iff.mp hu_hs)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hwsp := (wspNorm_two_le_hsNorm hu_hs).trans
      (hu_hs_le.trans (mul_le_mul_of_nonneg_left hxnorm_le hCx.le))
    nlinarith [mul_le_mul_of_nonneg_left hwsp hCS.le]
  have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hq.2.le)
    ((Lp.aestronglyMeasurable u.val).restrict (s := (Ω : Set _)))
  simp only [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hqs0.le,
    Measure.restrict_apply_univ] at hhold
  have hvol_eq : (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^
      (1 / q - 1 / sobolevCritFrac n s) = ENNReal.ofReal M_vol := by
    dsimp only [M_vol, Measure.real]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hq.2.le)),
      ENNReal.ofReal_toReal hbdd.measure_lt_top.ne]
  have hq_le : eLpNorm u.val (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C_emb * ‖u‖) := by
    calc eLpNorm u.val (ENNReal.ofReal q) μ
        ≤ ENNReal.ofReal (C_S * C_x * (C_p + 1) * ‖u‖) * ENNReal.ofReal M_vol :=
          hhold.trans (mul_le_mul' hcrit_le (le_of_eq hvol_eq))
      _ = ENNReal.ofReal (C_S * C_x * (C_p + 1) * ‖u‖ * M_vol) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (C_emb * ‖u‖) :=
          ENNReal.ofReal_le_ofReal (by dsimp only [C_emb]; nlinarith [norm_nonneg u])
  exact ⟨hq_le.trans_lt ENNReal.ofReal_lt_top, hq_le⟩

/-- Continuous linear embedding `XZeroSpace Ω K →L[ℝ] L^q(Ω)` for `q ∈ [1, 2^*_s)`. -/
def xZeroToLpCLM (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Ico 1 (sobolevCritFrac n s)) :
    XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  let hdata := exists_memLp_and_bound_xZeroSpace hn hs0 hs1 hΩ hK hq
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hdata.choose_spec.2 u).1.toLp (u.val : EuclideanSpace ℝ (Fin n) → ℝ)
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards [(hdata.choose_spec.2 (u + v)).1.coeFn_toLp,
          (hdata.choose_spec.2 u).1.coeFn_toLp, (hdata.choose_spec.2 v).1.coeFn_toLp,
          Lp.coeFn_add ((hdata.choose_spec.2 u).1.toLp _) ((hdata.choose_spec.2 v).1.toLp _),
          ae_restrict_of_ae (Lp.coeFn_add u.val v.val)] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5; rw [h1, h4, h2, h3]; exact h5)
      map_smul' := fun c u ↦ Lp.ext (by
        filter_upwards [(hdata.choose_spec.2 (c • u)).1.coeFn_toLp,
          (hdata.choose_spec.2 u).1.coeFn_toLp,
          Lp.coeFn_smul c ((hdata.choose_spec.2 u).1.toLp _),
          ae_restrict_of_ae (Lp.coeFn_smul c u.val)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply, RingHom.id_apply] at h3 h4 ⊢; rw [h1, h3, h2]; exact h4) }
    hdata.choose
    fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def,
        eLpNorm_congr_ae (hdata.choose_spec.2 u).1.coeFn_toLp]
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdata.choose_spec.2 u).2
      rwa [ENNReal.toReal_ofReal (mul_nonneg hdata.choose_spec.1.le (norm_nonneg u))] at hle

/-- Almost-everywhere evaluation of `xZeroToLpCLM` on `Ω`. -/
@[simp]
theorem xZeroToLpCLM_apply_ae (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Ico 1 (sobolevCritFrac n s))
    (u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K) :
    (xZeroToLpCLM hn hs0 hs1 hΩ hK hq u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      (u.val : EuclideanSpace ℝ (Fin n) → ℝ) :=
  (exists_memLp_and_bound_xZeroSpace hn hs0 hs1 hΩ hK hq).choose_spec.2 u |>.1.coeFn_toLp

/-- Compactness of `xZeroToLpCLM : XZeroSpace Ω K →L[ℝ] L^q(Ω)` for `q ∈ [1, 2^*_s)`. -/
theorem isCompactOperator_xZeroToLpCLM (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Ico 1 (sobolevCritFrac n s)) :
    IsCompactOperator (xZeroToLpCLM hn hs0 hs1 hΩ hK hq) := by
  have hn0 : 0 < n := by omega
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hs2 : 2 * s < (n : ℝ) := by have : (2 : ℝ) < n := Nat.cast_lt.mpr hn; linarith
  have hq0 : 0 < q := by linarith [hq.1]
  let ι := xZeroToLpCLM hn hs0 hs1 hΩ hK hq
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall ι.toLinearMap zero_lt_one).mpr
    (isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_)
  have hex_u : ∀ k : ℕ, ∃ u : XZeroSpace (Ω : Set _) K,
      ‖u‖ ≤ 1 ∧ dist (ι u) (y k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨z, ⟨u, hu, rfl⟩, hzy⟩ := Metric.mem_closure_iff.mp (hy k)
      (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨u, by simpa [dist_zero_right] using hu, by rwa [dist_comm]⟩
  choose u hu_norm hu_dist using hex_u
  obtain ⟨C_x, hCx, hx_hs⟩ := xSpace_continuousEmbedding_hsSpace hn0 hK (Ω : Set _)
  obtain ⟨C_p, hCp, hp_val⟩ :=
    XZeroSpace.exists_norm_val_le_norm_diff (Ω := (Ω : Set _)) (K := K) hn0
      Ω.isOpen.measurableSet hbdd hs0 hK
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hu_hs_bdd : ∀ k, hsNorm (Ω : Set _) s (u k).val ≤ C_x * (C_p + 1) := fun k ↦
    ((hx_hs (u k).val (XZeroSpace.memXSpace_val hn0 hK (u k))).2).trans
      (mul_le_mul_of_nonneg_left ((xNorm_val_le_mul_norm_xZeroSpace hp_val (u k)).trans
        ((mul_le_mul_of_nonneg_left (hu_norm k) (add_nonneg hCp.le zero_le_one)).trans_eq
          (mul_one _))) hCx.le)
  obtain ⟨u_lim, φ, hφ, hφ_lim⟩ := hsSpace_compactEmbedding_lp hn0 hs0 hs1 hs2 hΩ
    (fun k ↦ (hx_hs (u k).val (XZeroSpace.memXSpace_val hn0 hK (u k))).1) hu_hs_bdd hq
  obtain ⟨C_emb, hCemb, hmem_emb⟩ := exists_memLp_and_bound_xZeroSpace hn hs0 hs1 hΩ hK hq
  have hulim_mem : MemLp u_lim (ENNReal.ofReal q) μ :=
    (eLpNorm_le_of_tendstoInMeasure
      (Filter.Eventually.of_forall fun j ↦
        (hmem_emb (u (φ j))).2.trans (ENNReal.ofReal_le_ofReal (by nlinarith [hu_norm (φ j)])))
      (tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hq0).ne' hφ_lim)
      (fun j ↦ (Lp.aestronglyMeasurable (u (φ j)).val).restrict)).trans_lt ENNReal.ofReal_lt_top
  let z_lim : Lp ℝ (ENNReal.ofReal q) μ := hulim_mem.toLp u_lim
  have hι_lim : Filter.Tendsto (fun j ↦ ι (u (φ j))) Filter.atTop (nhds z_lim) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ_lim
      (fun _ ↦ bot_le) fun j ↦ le_of_eq (eLpNorm_congr_ae ?_)
    filter_upwards [xZeroToLpCLM_apply_ae hn hs0 hs1 hΩ hK hq (u (φ j)),
      hulim_mem.coeFn_toLp] with x hx1 hx2
    simp only [Pi.sub_apply] at hx1 hx2 ⊢; rw [hx1, hx2]
  have hy_lim : Filter.Tendsto (fun j ↦ y (φ j)) Filter.atTop (nhds z_lim) := by
    rw [Metric.tendsto_atTop] at hι_lim ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hι_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
    have h1 := hN₁ j ((le_max_left N₁ N₂).trans hj)
    have h2 : dist (ι (u (φ j))) (y (φ j)) < ε / 2 := by
      refine (hu_dist (φ j)).trans ?_
      rw [div_lt_iff₀ (by positivity)]
      have hN₂_le : (N₂ : ℝ) ≤ (φ j : ℝ) := by
        exact_mod_cast ((le_max_right N₁ N₂).trans hj).trans (hφ.id_le j)
      have hN₂' : 2 / ε < (φ j : ℝ) + 1 := by linarith
      nlinarith [half_pos hε, (show (ε / 2) * (2 / ε) = 1 by field_simp [hε.ne'])]
    exact (dist_triangle_left (y (φ j)) z_lim (ι (u (φ j)))).trans_lt (by linarith)
  exact ⟨z_lim, isClosed_closure.mem_of_tendsto hy_lim
    (Filter.Eventually.of_forall fun j ↦ hy (φ j)), φ, hφ, hy_lim⟩

end Embeddings

/-! ### 2. Existence of Nontrivial States (Propositions 2.6–2.7) -/

section StateExistence

variable {n : ℕ}

private lemma isControlCore_zero_right {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsControlCore Ω a₁ a₂ μ r q C g) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) : g x 0 = 0 := by
  rcases hg with ⟨_, _, _, _, _, _, hcont, _, _, hzero⟩
  have hc0 : Continuous fun t : ℝ ↦ g x t :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id) fun t ↦ ⟨hx, mem_univ t⟩
  by_contra hne
  have hpos : 0 < |g x 0| := abs_pos.mpr hne
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp (hc0.continuousAt (x := 0))
    (|g x 0| / 2) (half_pos hpos)
  obtain ⟨δ₂, hδ₂, hsmall⟩ := hzero 1 zero_lt_one
  let t := min (δ₁ / 2) (min (δ₂ / 2) (|g x 0| / 4))
  have ht_pos : 0 < t := lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) (by positivity))
  have ht1 : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have ht2 : |t| < δ₂ := by
    rw [abs_of_pos ht_pos]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₂)
  have hgt : |g x t| ≤ |t| := by
    have := hsmall x hx t ht_pos.ne' ht2
    rw [abs_div, div_lt_one (abs_pos.mpr ht_pos.ne')] at this; exact this.le
  have hdiff := hclose ht1; rw [Real.dist_eq, abs_sub_comm] at hdiff
  have habs := abs_sub_abs_le_abs_sub (g x 0) (g x t)
  have ht3 : |t| ≤ |g x 0| / 4 := by
    rw [abs_of_pos ht_pos]; exact (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- Extending an admissible control by zero outside `Ω` yields a Carathéodory Nemytskii
nonlinearity on `Ω`. -/
theorem isCaratheodoryNemytskii_extendZero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    [DecidablePred (· ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsControlCore Ω a₁ a₂ μ r q C g) :
    MeasureTheory.PDE.IsCaratheodoryNemytskii
      (fun x t ↦ if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g x t else 0)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) q a₁ a₂ where
  measurableSet := Ω.isOpen.measurableSet
  one_lt_q := one_lt_two.trans hg.2.2.2.2.1
  nonneg_a₁ := hg.1.le
  nonneg_a₂ := hg.2.1.le
  measurable_left t := by
    have hcont_sub : Continuous fun x : (Ω : Set (EuclideanSpace ℝ (Fin n))) ↦ g x.1 t :=
      hg.2.2.2.2.2.2.1.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun x ↦ ⟨x.2, mem_univ t⟩
    have hext := (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).measurable_extend
      hcont_sub.measurable (measurable_const (a := (0 : ℝ)))
    convert hext using 1; ext x
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [hx, ↓reduceIte]
      exact (Subtype.val_injective.extend_apply
        (fun y : (Ω : Set _) ↦ g y.1 t) (fun _ ↦ (0 : ℝ)) ⟨x, hx⟩).symm
    · simp only [hx, ↓reduceIte]
      exact (Function.extend_apply' (f := Subtype.val)
        (fun y : (Ω : Set _) ↦ g y.1 t) (fun _ ↦ (0 : ℝ)) x
        (by rintro ⟨⟨a, ha_mem⟩, ha⟩; exact hx (ha ▸ ha_mem))).symm
  continuous_right x hx := by
    simp only [hx, ↓reduceIte]
    exact hg.2.2.2.2.2.2.1.comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨hx, mem_univ t⟩
  growth x hx t := by
    simp only [hx, ↓reduceIte]
    exact hg.2.2.2.2.2.2.2.2.1 x hx t

private lemma exists_smooth_bump_eLpNorm_pos (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {q : ℝ} (hq : 1 ≤ q) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      tsupport g ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      0 < eLpNorm g (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨g, hgs, hgc, hg, _, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds hx₀)
  have hgx₀_ne : g x₀ ≠ 0 := by simp [hgx₀]
  refine ⟨g, hgs, hgc, hg, ?_⟩
  rw [pos_iff_ne_zero]; intro h0
  have hae0 : g =ᵐ[volume.restrict (Ω : Set _)] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (by linarith)).ne').mp h0
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  obtain ⟨r₁, hr₁, hg_ball⟩ := Metric.continuousAt_iff.mp (hg.continuous.continuousAt (x := x₀))
    (|g x₀| / 2) (half_pos (abs_pos.mpr hgx₀_ne))
  let δ := min r₀ r₁
  have hδ : 0 < δ := lt_min hr₀ hr₁
  have hsub_Ω : Metric.ball x₀ δ ⊆ (Ω : Set _) :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub
  have hnull_ball : volume (Metric.ball x₀ δ ∩ {x | g x ≠ 0}) = 0 := by
    refine measure_mono_null (Set.inter_subset_inter_left _ hsub_Ω) ?_
    have hae' := (ae_restrict_iff' Ω.isOpen.measurableSet).mp hae0
    rw [ae_iff] at hae'
    convert hae' using 2; ext x; simp [not_imp]
  have hdiff_pos : 0 < volume (Metric.ball x₀ δ \ {x | g x ≠ 0}) := by
    rw [← Set.sdiff_self_inter, measure_sdiff_null hnull_ball]
    exact Metric.measure_ball_pos (volume : Measure _) x₀ hδ
  obtain ⟨x₁, hx₁_ball, hx₁_not⟩ := nonempty_of_measure_ne_zero hdiff_pos.ne'
  simp only [Set.mem_ofPred_eq, Decidable.not_not] at hx₁_not
  have hclose := hg_ball ((Metric.mem_ball.mp hx₁_ball).trans_le (min_le_right _ _))
  rw [hx₁_not, Real.dist_eq, zero_sub, abs_neg] at hclose
  linarith [abs_pos.mpr hgx₀_ne]

private lemma exists_nontrivial_xZeroSpace (hn : 0 < n) {s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K) {q : ℝ} (hq : 1 ≤ q) :
    ∃ φ₀ : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K,
      0 < eLpNorm (φ₀.val : EuclideanSpace ℝ (Fin n) → ℝ) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  obtain ⟨g, hgs, hgc, hg, hg_pos⟩ := exists_smooth_bump_eLpNorm_pos hn hΩ_ne hq
  have hg_memLp : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  let B : Set E := tsupport g
  have hB_cpt : IsCompact B := hgc.isCompact
  have hB_meas : MeasurableSet B := (isClosed_tsupport g).measurableSet
  obtain ⟨M_g, hMg⟩ := hB_cpt.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨L_g, hLg⟩ := (hgc.fderiv ℝ).isCompact.exists_bound_of_continuousOn
    ((hg.continuous_fderiv (by simp)).continuousOn)
  let M₀ : ℝ := max M_g 1
  let L₀ : ℝ := max L_g 1
  let C_g : ℝ := max (L₀ ^ 2) ((2 * M₀) ^ 2)
  have hCg_pos : 0 < C_g := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hMg_all : ∀ x : E, |g x| ≤ M₀ := fun x ↦ by
    by_cases hx : x ∈ B
    · exact (hMg x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact (le_max_right _ _).trans' zero_le_one
  have hlip : ∀ x y : E, |g x - g y| ≤ L₀ * ‖x - y‖ := fun x y ↦ by
    refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hg.differentiable (by simp) z) (fun z _ ↦ ?_) (mem_univ y) (mem_univ x))
    by_cases hz : z ∈ tsupport (fderiv ℝ g)
    · exact (hLg z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact (le_max_right _ _).trans' zero_le_one
  have hdiff_bound : ∀ x y : E, (g x - g y) ^ 2 ≤ C_g * min (‖x - y‖ ^ 2) 1 := fun x y ↦ by
    rcases le_total (‖x - y‖ ^ 2) 1 with h1 | h1
    · rw [min_eq_left h1, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hlip x y) 2).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · rw [min_eq_right h1, ← sq_abs]
      have hab : |g x - g y| ≤ 2 * M₀ := (abs_sub _ _).trans (by linarith [hMg_all x, hMg_all y])
      exact (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans
        (by nlinarith [le_max_right (L₀ ^ 2) ((2 * M₀) ^ 2)])
  have hK_aem : AEMeasurable K volume := aemeasurable_of_isAdmissibleKernel hn hK
  have hdiag : ∀ᵐ z ∂((volume : Measure E).prod volume), z.1 ≠ z.2 := ae_fst_ne_snd hn
  let F_diff : E × E → ℝ := fun z ↦ Real.sqrt (K (z.1 - z.2)) * (g z.1 - g z.2)
  let Φ : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (min (‖z.1 - z.2‖ ^ 2) 1 * K (z.1 - z.2))
  have hF_memLp : MemLp F_diff 2 (volume.prod volume) := by
    have hint_min : ∫⁻ y : E, ENNReal.ofReal (min (‖y‖ ^ 2) 1 * K y) ∂volume < ⊤ :=
      (lintegral_mono fun y ↦ Real.ofReal_le_eNorm _).trans_lt hK.integrable_min.2
    have haem_min : AEMeasurable
        (fun w : E ↦ ENNReal.ofReal (min (‖w‖ ^ 2) 1 * K w)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((continuous_norm.pow 2).min continuous_const).measurable.aemeasurable.mul hK_aem)
    have haem_pair : AEMeasurable Φ (volume.prod volume) :=
      haem_min.comp_quasiMeasurePreserving quasiMeasurePreserving_sub
    have hB1 : ∫⁻ z in B ×ˢ univ, Φ z ∂(volume.prod volume) < ⊤ := by
      rw [← Measure.prod_restrict, lintegral_prod _ (haem_pair.mono_measure
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))]
      have hstep1 : ∀ x : E,
          ∫⁻ y : E, Φ (x, y) ∂volume = ∫⁻ y : E, ENNReal.ofReal (min (‖y‖ ^ 2) 1 * K y) ∂volume :=
        fun x ↦ by
          let homeo : E ≃ₜ E := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
          have heq : (fun y : E ↦ Φ (x, y)) =
              (fun w : E ↦ ENNReal.ofReal (min (‖w‖ ^ 2) 1 * K w)) ∘ homeo := by
            ext y; simp [Φ, homeo, sub_eq_add_neg]
          rw [heq]; exact ((measurePreserving_add_left volume x).comp
            (Measure.measurePreserving_neg volume)).lintegral_comp_emb homeo.measurableEmbedding
            (fun w : E ↦ ENNReal.ofReal (min (‖w‖ ^ 2) 1 * K w))
      simp_rw [Measure.restrict_univ, hstep1]
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top hint_min hB_cpt.measure_lt_top
    have hB2 : ∫⁻ z in univ ×ˢ B, Φ z ∂(volume.prod volume) < ⊤ := by
      refine lt_of_le_of_lt ?_ hB1
      rw [← lintegral_indicator (MeasurableSet.univ.prod hB_meas),
        ← lintegral_indicator (hB_meas.prod MeasurableSet.univ)]
      have h1 : ∫⁻ z, ((univ : Set E) ×ˢ B).indicator Φ z ∂(volume.prod volume) =
          ∫⁻ z, ((B ×ˢ (univ : Set E)).indicator Φ) (Prod.swap z) ∂(volume.prod volume) := by
        refine lintegral_congr_ae (hdiag.mono fun z hne ↦ ?_)
        by_cases hz : z.2 ∈ B
        · have hneg : K (z.1 - z.2) = K (z.2 - z.1) := by
            simpa [neg_sub] using hK.even (z.2 - z.1) (sub_ne_zero.mpr hne.symm)
          simp only [mem_prod, mem_univ, and_true, hz, Set.indicator_of_mem,
            Prod.fst_swap, Prod.snd_swap, Φ]
          rw [norm_sub_rev, hneg]
        · simp [hz]
      rw [h1]
      exact ((Measure.measurePreserving_swap (μ := (volume : Measure E))
        (ν := (volume : Measure E))).lintegral_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding _).le
    have hsup_sub : {z : E × E | ‖F_diff z‖ₑ ^ (2 : ℝ) ≠ 0} ⊆ (B ×ˢ univ) ∪ (univ ×ˢ B) := by
      intro z hz; by_contra hnot
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or] at hnot
      apply hz; simp [F_diff, image_eq_zero_of_notMem_tsupport hnot.1,
        image_eq_zero_of_notMem_tsupport hnot.2]
    have hdom_all : ∫⁻ z, ‖F_diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) ≤
        ENNReal.ofReal C_g * ((∫⁻ z in B ×ˢ univ, Φ z ∂(volume.prod volume)) +
          (∫⁻ z in univ ×ˢ B, Φ z ∂(volume.prod volume))) := by
      rw [← setLIntegral_eq_of_support_subset hsup_sub]
      refine (setLIntegral_mono_ae (haem_pair.const_mul (ENNReal.ofReal C_g)).restrict
        (hdiag.mono fun z hne _ ↦ ?_)).trans
        ((lintegral_union_le (fun z ↦ ENNReal.ofReal C_g * Φ z) (B ×ˢ univ) (univ ×ˢ B)).trans_eq
          ?_)
      · have hKnn : 0 ≤ K (z.1 - z.2) := hK.nonneg _ (sub_ne_zero.mpr hne)
        have hsq : ‖F_diff z‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal (K (z.1 - z.2) * (g z.1 - g z.2) ^ 2) := by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
          dsimp only [F_diff]; rw [mul_pow, Real.sq_sqrt hKnn]
        rw [hsq, ← ENNReal.ofReal_mul hCg_pos.le]
        exact ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_le_mul_of_nonneg_left (hdiff_bound z.1 z.2) hKnn])
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_add]
    have hF_meas : AEStronglyMeasurable F_diff (volume.prod volume) :=
      ((Real.continuous_sqrt.measurable.comp_aemeasurable
        (hK_aem.comp_quasiMeasurePreserving quasiMeasurePreserving_sub)).mul
        ((hg.continuous.comp continuous_fst).sub
          (hg.continuous.comp continuous_snd)).measurable.aemeasurable).aestronglyMeasurable
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF_meas,
      ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (hdom_all.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨hB1, hB2⟩))).ne
  let φ₀ : XZeroSpace (Ω : Set _) K :=
    { val := hg_memLp.toLp g
      diff := hF_memLp.toLp F_diff
      ae_zero_compl := by
        filter_upwards [ae_restrict_of_ae hg_memLp.coeFn_toLp,
          ae_restrict_mem Ω.isOpen.measurableSet.compl] with x hx hxΩ
        rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hxB ↦ hxΩ (hgs hxB)
      diff_ae := by
        filter_upwards [hF_memLp.coeFn_toLp,
          Measure.quasiMeasurePreserving_fst.ae hg_memLp.coeFn_toLp,
          Measure.quasiMeasurePreserving_snd.ae hg_memLp.coeFn_toLp] with z hzd hz1 hz2
        rw [hzd, hz1, hz2] }
  refine ⟨φ₀, ?_⟩
  rwa [eLpNorm_congr_ae (ae_restrict_of_ae hg_memLp.coeFn_toLp)]

private lemma ambrosettiRabinowitz_extendZero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    [DecidablePred (· ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {a₁ a₂ μ r q ω₀ : ℝ} {C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcore : IsControlCore Ω a₁ a₂ μ r q C g) (hω : 0 < ω₀)
    (har : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω₀ ≤ |t| →
      0 < μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t) :
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ,
      |t| ≤ δ → |(if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g x t else 0)| ≤ ε * |t|) ∧
    (∃ μ_ar > 2, ∃ r₀ > 0, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, r₀ ≤ |t| →
      0 < μ_ar * MeasureTheory.PDE.nemytskiiPrimitive
        (fun y τ ↦ if y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g y τ else 0) x t ∧
      μ_ar * MeasureTheory.PDE.nemytskiiPrimitive
        (fun y τ ↦ if y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g y τ else 0) x t ≤
        t * (if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g x t else 0)) := by
  classical
  refine ⟨fun ε hε ↦ ?_, ⟨μ, hcore.2.2.1, ω₀, hω, fun x hx t ht ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hsm⟩ := hcore.2.2.2.2.2.2.2.2.2 ε hε
    refine ⟨δ / 2, half_pos hδ, fun x hx t ht ↦ ?_⟩
    simp only [hx, ↓reduceIte]
    by_cases ht0 : t = 0
    · rw [ht0, isControlCore_zero_right hcore hx, abs_zero, mul_zero]
    · have h1 := (hsm x hx t ht0 (ht.trans_lt (half_lt_self hδ))).le
      rw [abs_div, div_le_iff₀ (abs_pos.mpr ht0)] at h1; exact h1
  · have har_x := har x hx t ht
    have hG_eq : MeasureTheory.PDE.nemytskiiPrimitive
        (fun y τ ↦ if y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g y τ else 0) x t =
        antiderivG g x t := by
      rw [MeasureTheory.PDE.nemytskiiPrimitive_def, antiderivG_def]
      exact intervalIntegral.integral_congr fun τ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
    rw [hG_eq]; simpa only [hx, ↓reduceIte] using har_x

/-- Trivial zero state `(0, g)` belongs to `NonlocalAdmissiblePairs` for every repaired control. -/
theorem zero_mem_nonlocalAdmissiblePairs {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {s a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀ δ C g) :
    ((0 : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K), g) ∈
      NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C := by
  refine ⟨hg, fun v ↦ ?_⟩
  rw [nonlocalEnergyFrechet_def, inner_zero_left, zero_sub, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))]
    with x hx hx0
  rw [XZeroSpace.val_zero, hx0, Pi.zero_apply, isControlCore_zero_right hg.2.2.2.1 hx, zero_mul]

/-- **Proposition 2.6**: for any admissible control `g ∈ Z_{ad}`, there exists a nontrivial
weak solution `u ≠ 0` in `XZeroSpace Ω K` to the nonlocal state equation. -/
theorem exists_nontrivial_nonlocalState (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsAdmissibleControl Ω s a₁ a₂ μ r q C g) :
    ∃ u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K,
      u ≠ 0 ∧ ∀ v : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K,
        nonlocalEnergyFrechet g u v = 0 := by
  classical
  rcases hg with ⟨hqs, hcore, ω₀, hω, har⟩
  have hq2 : 2 < q := hcore.2.2.2.2.1
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let ι := xZeroToLpCLM hn hs0 hs1 hΩ hK ⟨by linarith, hqs⟩
  have hι_comp : IsCompactOperator ι :=
    isCompactOperator_xZeroToLpCLM hn hs0 hs1 hΩ hK ⟨by linarith, hqs⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_nontrivial_xZeroSpace (q := q) (by omega) hΩ_ne hK (by linarith)
  have hι_nontriv : ∃ φ : XZeroSpace (Ω : Set _) K,
      0 < eLpNorm (ι φ) (ENNReal.ofReal q) (volume.restrict (Ω : Set _)) :=
    ⟨φ₀, by rwa [eLpNorm_congr_ae (xZeroToLpCLM_apply_ae hn hs0 hs1 hΩ hK ⟨by linarith, hqs⟩ φ₀)]⟩
  obtain ⟨h0deriv, har_ext⟩ := ambrosettiRabinowitz_extendZero hcore hω har
  obtain ⟨u_star, hu_ne, hu_crit⟩ :=
    MeasureTheory.PDE.exists_nontrivial_critical_of_ambrosettiRabinowitz
      hq2 (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top ι hι_comp hι_nontriv
      (isCaratheodoryNemytskii_extendZero hcore) h0deriv har_ext
  refine ⟨u_star, hu_ne, fun v ↦ ?_⟩
  rw [nonlocalEnergyFrechet_def, hu_crit v, sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    xZeroToLpCLM_apply_ae hn hs0 hs1 hΩ hK ⟨by linarith, hqs⟩ u_star,
    xZeroToLpCLM_apply_ae hn hs0 hs1 hΩ hK ⟨by linarith, hqs⟩ v] with x hx hxu hxv
  simp only [hx, ↓reduceIte]; rw [hxu, hxv]

/-- Corollary of Proposition 2.6: for any repaired admissible control `g`, there exists
`u ≠ 0` such that `(u, g) ∈ NonlocalAdmissiblePairs`. -/
theorem exists_nontrivial_mem_nonlocalAdmissiblePairs (hn : 2 < n) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀ δ C g) :
    ∃ u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K,
      u ≠ 0 ∧ (u, g) ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C := by
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_nontrivial_nonlocalState hn hs0 hs1 hΩ hΩ_ne hK
    hg.toIsAdmissibleControl
  exact ⟨u, hu_ne, hg, hu_eq⟩

private lemma sobolev_rel_exponent_lt_of_lt_critLoc (hn : 2 < n) {q : ℝ}
    (hq : q ∈ Set.Ico 1 (sobolevCritLoc n)) :
    (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal q)⁻¹ + (n : ℝ≥0∞)⁻¹ := by
  have hn0 : 0 < n := by omega
  have hq0 : 0 < q := by linarith [hq.1]
  have hql : q < 2 * (n : ℝ) / ((n : ℝ) - 2) := hq.2
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := Nat.cast_lt.mpr hn; linarith
  rw [lt_div_iff₀ hn2] at hql
  have hreal : (1 / 2 : ℝ) < 1 / q + 1 / (n : ℝ) := by
    rw [one_div_add_one_div hq0.ne' (Nat.cast_ne_zero.mpr hn0.ne'), lt_div_iff₀ (by positivity)]
    linarith
  have h12 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have h1q : (ENNReal.ofReal q)⁻¹ = ENNReal.ofReal (1 / q) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hq0]
  have h1n : ((n : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn0), ENNReal.ofReal_natCast]
  rw [h12, h1q, h1n, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal

private def w1p0SubtypeL (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    H1ZeroSpace Ω →L[ℝ] H1Space Ω :=
  (TauCeti.w1p0Submodule volume Ω 2).subtypeL

private def h1ZeroCompCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (S : H1Space Ω →L[ℝ] F) :
    H1ZeroSpace Ω →L[ℝ] F :=
  S.comp (w1p0SubtypeL Ω)

private lemma isCompactOperator_h1ZeroCompCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {S : H1Space Ω →L[ℝ] F} (hS : IsCompactOperator S) :
    IsCompactOperator (h1ZeroCompCLM Ω S) :=
  hS.comp_clm (w1p0SubtypeL Ω)

private lemma exists_w1p_pullback_affineIsometryEquivL
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (V : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))
    (hV_eq : (V : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) = e '' (Ω : Set _)) :
    ∃ S_W1p : W1p volume Ω 2 →L[ℝ] W1p volume V 2,
      ∀ u : W1p volume Ω 2,
        W1p.value (S_W1p u) =ᵐ[volume.restrict (V : Set _)]
          fun y ↦ W1p.value u (e.symm y) := by
  have hVΩ : (V : Set _) = e.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set _) := by
    rw [hV_eq]; ext y
    simp only [mem_preimage, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, e.symm_apply_apply]; exact hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  refine ⟨W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hVΩ, fun u ↦ ?_⟩
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hVΩ u]
    with y hy
  exact hy

private lemma exists_lp_pullback_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {e : α → β} (he : MeasurePreserving e μ ν) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ P : Lp ℝ p ν →L[ℝ] Lp ℝ p μ,
      ∀ f : Lp ℝ p ν, (P f : α → ℝ) =ᵐ[μ] fun x ↦ f (e x) := by
  have hP_mem : ∀ f : Lp ℝ p ν, MemLp ((f : β → ℝ) ∘ e) p μ :=
    fun f ↦ (Lp.memLp f).comp_measurePreserving he
  have hP_ae : ∀ f : Lp ℝ p ν, ((hP_mem f).toLp ((f : β → ℝ) ∘ e) : α → ℝ) =ᵐ[μ]
      (f : β → ℝ) ∘ e :=
    fun f ↦ (hP_mem f).coeFn_toLp
  let P : Lp ℝ p ν →L[ℝ] Lp ℝ p μ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (hP_mem f).toLp ((f : β → ℝ) ∘ e)
        map_add' := fun f g ↦ Lp.ext (by
          filter_upwards [hP_ae (f + g), hP_ae f, hP_ae g,
            Lp.coeFn_add ((hP_mem f).toLp _) ((hP_mem g).toLp _),
            he.quasiMeasurePreserving.ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
          simp only [Pi.add_apply] at h4 h5 ⊢
          rw [h1, h4, h2, h3]
          exact h5)
        map_smul' := fun c f ↦ Lp.ext (by
          filter_upwards [hP_ae (c • f), hP_ae f,
            Lp.coeFn_smul c ((hP_mem f).toLp _),
            he.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
          simp only [Pi.smul_apply, RingHom.id_apply] at h3 h4 ⊢
          rw [h1, h3, h2]
          exact h4) }
      1
      (fun f ↦ by
        rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (hP_ae f),
          eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) he])
  exact ⟨P, hP_ae⟩

private lemma finrank_withLp_prod_euclidean (hn : 2 < n) :
    Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
    (EuclideanSpace ℝ (Fin (n - 1)))).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
  omega

private lemma exists_compact_h1ToLpCLM_compose
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {V : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))}
    {e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))}
    (hres : MeasurePreserving e (volume.restrict (Ω : Set _)) (volume.restrict (V : Set _)))
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (S_W1p : H1Space Ω →L[ℝ] W1p volume V 2)
    (hval_S : ∀ u : H1Space Ω,
      (W1p.value (S_W1p u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) → ℝ) =ᵐ[
        volume.restrict (V : Set _)] fun y ↦ W1p.value u (e.symm y))
    (S₀ : W1p volume V 2 →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict (V : Set _)))
    (hS₀_comp : IsCompactOperator S₀)
    (hS₀_ae : ∀ w : W1p volume V 2,
      (S₀ w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) → ℝ) =ᵐ[
        volume.restrict (V : Set _)] W1p.value w)
    (P : Lp ℝ (ENNReal.ofReal q)
        (volume.restrict (V : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hP_ae : ∀ f : Lp ℝ (ENNReal.ofReal q)
        (volume.restrict (V : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))),
      (P f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        (f : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) → ℝ) ∘ e) :
    ∃ S_Ω : H1Space Ω →L[ℝ]
        Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      IsCompactOperator S_Ω ∧
        ∀ u : H1Space Ω,
          (S_Ω u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
            (Ω : Set (EuclideanSpace ℝ (Fin n)))]
            TauCeti.W1p.value u := by
  let S_VS : H1Space Ω →L[ℝ]
      Lp ℝ (ENNReal.ofReal q)
        (volume.restrict (V : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))) :=
    S₀.comp S_W1p
  let S_Ω : H1Space Ω →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    P.comp S_VS
  refine ⟨S_Ω, (hS₀_comp.comp_clm S_W1p).clm_comp P, fun u ↦ ?_⟩
  have hS_eq : S_Ω u = P (S₀ (S_W1p u)) := rfl
  have hpull_S₀ : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      (S₀ (S_W1p u)) (e x) = W1p.value (S_W1p u) (e x) :=
    hres.quasiMeasurePreserving.ae (hS₀_ae (S_W1p u))
  have hpull_val : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (S_W1p u) (e x) = W1p.value u x := by
    filter_upwards [hres.quasiMeasurePreserving.ae (hval_S u)] with x hx; simpa using hx
  filter_upwards [hP_ae (S₀ (S_W1p u)), hpull_S₀, hpull_val] with x hx1 hx2 hx3
  rw [hS_eq, hx1]
  dsimp only [Function.comp_apply]
  rw [hx2, hx3]

private lemma exists_compact_h1ToLpCLM_of_split (hn : 2 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (hmp_e : MeasurePreserving e volume volume)
    (V : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))
    (hV_eq : (V : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) = e '' (Ω : Set _))
    {L : ℝ≥0}
    (hV_lip : (V : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))).IsLipschitzDomainWith L)
    (hV_bdd : IsBounded (V : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))))
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Ico 1 (sobolevCritLoc n)) :
    ∃ S_Ω : H1Space Ω →L[ℝ]
        Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      IsCompactOperator S_Ω ∧
        ∀ u : H1Space Ω,
          (S_Ω u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
            (Ω : Set (EuclideanSpace ℝ (Fin n)))]
            TauCeti.W1p.value u := by
  obtain ⟨S_W1p, hval_S⟩ := exists_w1p_pullback_affineIsometryEquivL e V hV_eq
  have hpq : (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal q)⁻¹ +
      (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0∞)⁻¹ := by
    rw [finrank_withLp_prod_euclidean hn]; exact sobolev_rel_exponent_lt_of_lt_critLoc hn hq
  obtain ⟨S₀, hS₀_comp, hS₀_ae⟩ := W1p.exists_isCompactOperator_of_isLipschitzDomainWith (Ω := V)
    (p := 2) (q := ENNReal.ofReal q) ENNReal.ofReal_ne_top hpq hV_lip hV_bdd
  have hres : MeasurePreserving e (volume.restrict (Ω : Set _)) (volume.restrict (V : Set _)) := by
    have hpre : e ⁻¹' (V : Set _) = (Ω : Set _) := by
      rw [hV_eq, Set.preimage_image_eq _ e.injective]
    have h1 := hmp_e.restrict_preimage V.isOpen.measurableSet
    rwa [hpre] at h1
  obtain ⟨P, hP_ae⟩ := exists_lp_pullback_measurePreserving hres (p := ENNReal.ofReal q)
  exact exists_compact_h1ToLpCLM_compose hres S_W1p hval_S S₀ hS₀_comp hS₀_ae P hP_ae

private lemma exists_compact_h1ZeroToLpCLM (hn : 2 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Ico 1 (sobolevCritLoc n)) :
    ∃ T : H1ZeroSpace Ω →L[ℝ]
        Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      IsCompactOperator T ∧
        ∀ u : H1ZeroSpace Ω,
          (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
            (Ω : Set (EuclideanSpace ℝ (Fin n)))]
            TauCeti.W1p.value (u : H1Space Ω) := by
  have hn0 : 0 < n := by omega
  let e := TauCeti.PDE.euclideanSplitEquiv hn0
  let V : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
    ⟨e '' (Ω : Set _), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hlip := TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hn0
  obtain ⟨S_Ω, hS_comp, hS_ae⟩ := exists_compact_h1ToLpCLM_of_split hn e
    (TauCeti.PDE.measurePreserving_euclideanSplitEquiv hn0) V rfl
    hlip.choose_spec.1 hlip.choose_spec.2 hq
  exact ⟨h1ZeroCompCLM Ω S_Ω, isCompactOperator_h1ZeroCompCLM Ω hS_comp,
    fun u ↦ hS_ae (u : H1Space Ω)⟩

/-- Continuous linear embedding `H1ZeroSpace Ω →L[ℝ] L^q(Ω)` for `q ∈ [1, 2^*_1)`. -/
def h1ZeroToLpCLM (hn : 2 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Ico 1 (sobolevCritLoc n)) :
    H1ZeroSpace Ω →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (exists_compact_h1ZeroToLpCLM hn hΩ hq).choose

/-- Almost-everywhere evaluation of `h1ZeroToLpCLM` on `Ω`. -/
@[simp]
theorem h1ZeroToLpCLM_apply_ae (hn : 2 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Ico 1 (sobolevCritLoc n))
    (u : H1ZeroSpace Ω) :
    (h1ZeroToLpCLM hn hΩ hq u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      TauCeti.W1p.value (u : H1Space Ω) :=
  (exists_compact_h1ZeroToLpCLM hn hΩ hq).choose_spec.2 u

/-- Compactness of `h1ZeroToLpCLM : H1ZeroSpace Ω →L[ℝ] L^q(Ω)` for `q ∈ [1, 2^*_1)`. -/
theorem isCompactOperator_h1ZeroToLpCLM (hn : 2 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Ico 1 (sobolevCritLoc n)) :
    IsCompactOperator (h1ZeroToLpCLM hn hΩ hq) :=
  (exists_compact_h1ZeroToLpCLM hn hΩ hq).choose_spec.1

/-- Trivial zero state `(0, g)` belongs to `LocalAdmissiblePairs` for every repaired control. -/
theorem zero_mem_localAdmissiblePairs {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀ δ C g) :
    ((0 : H1ZeroSpace Ω), g) ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C := by
  refine ⟨hg, fun v ↦ ?_⟩
  rw [localEnergyFrechet_def]
  have hgrad0 : TauCeti.W1p.gradient ((0 : H1ZeroSpace Ω) : H1Space Ω) = 0 := by
    rw [← W1p.gradientL_apply, Submodule.coe_zero, map_zero]
  have hval0 : TauCeti.W1p.value ((0 : H1ZeroSpace Ω) : H1Space Ω) = 0 := by
    rw [← W1p.valueL_apply, Submodule.coe_zero, map_zero]
  rw [hgrad0, inner_zero_left, zero_sub, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx hx0
  rw [hval0, hx0, Pi.zero_apply, isControlCore_zero_right hg.2.2.2.1 hx, zero_mul]

private lemma poincare_h1ZeroSpace (hn : 0 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ u : H1ZeroSpace Ω,
      ‖TauCeti.W1p.value (u : H1Space Ω)‖ ≤ C_p * ‖TauCeti.W1p.gradient (u : H1Space Ω)‖ := by
  obtain ⟨R, hR⟩ := hbdd.subset_ball 0
  let R₀ := max R 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 R₀ :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  refine ⟨2 * R₀, by positivity, fun u ↦ ?_⟩
  have hclosedL : IsClosed {v : H1Space Ω | ‖W1p.valueL v‖ ≤ 2 * R₀ * ‖W1p.gradientL v‖} :=
    isClosed_le (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.norm
      ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.norm.const_mul _)
  have hclosed : IsClosed {v : H1Space Ω | ‖W1p.value v‖ ≤ 2 * R₀ * ‖W1p.gradient v‖} := by
    simpa only [W1p.valueL_apply, W1p.gradientL_apply] using hclosedL
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.2
  have hk : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((n - 1) + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hk.symm)
  let V : Opens (EuclideanSpace ℝ (Fin ((n - 1) + 1))) :=
    ⟨e '' (Ω : Set _), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hV_ball : (V : Set (EuclideanSpace ℝ (Fin ((n - 1) + 1)))) ⊆ Metric.ball 0 R₀ := by
    rintro _ ⟨x, hx, rfl⟩; simpa [dist_eq_norm] using hsub hx
  let ψ : 𝓓(V, ℝ) :=
    { toFun := fun y ↦ φ (e.symm y), contDiff' := φ.contDiff.comp e.symm.contDiff,
      hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph,
      tsupport_subset' := fun y hy ↦ by
        have hy' : e.symm y ∈ tsupport φ := by
          have hpre : (e.symm : _ → _) ⁻¹' closure (Function.support φ) =
              closure ((e.symm : _ → _) ⁻¹' Function.support φ) :=
            e.symm.toHomeomorph.preimage_closure (Function.support φ)
          exact (Set.ext_iff.mp hpre y).mpr hy
        exact ⟨e.symm y, φ.tsupport_subset hy', e.apply_symm_apply y⟩ }
  have hpoinc_V := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (p := (2 : ℝ≥0∞)) hV_ball (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ)
  have hval_eq : ∀ {k : ℕ} {W : Opens (EuclideanSpace ℝ (Fin k))} (f : 𝓓(W, ℝ)),
      ‖W1p.value (W1p.ofTestFunctionₗ volume W 2 f)‖ = (eLpNorm (f : _ → ℝ) 2 volume).toReal :=
    fun f ↦ by
      rw [W1p.value_ofTestFunctionₗ, Lp.norm_def, ← Lp.eNorm_def, enorm_testFunctionLp_eq_eLpNorm]
  have hgrad_eq : ∀ {k : ℕ} {W : Opens (EuclideanSpace ℝ (Fin k))} (f : 𝓓(W, ℝ)),
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume W 2 f)‖ =
        (eLpNorm (fderiv ℝ (f : _ → ℝ)) 2 volume).toReal := fun f ↦ by
    rw [W1p.gradient_ofTestFunctionₗ, Lp.norm_def, ← Lp.eNorm_def,
      enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
  have hmp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have heLp_val : eLpNorm (ψ : _ → ℝ) 2 volume = eLpNorm (φ : _ → ℝ) 2 volume :=
    eLpNorm_comp_measurePreserving φ.contDiff.continuous.aestronglyMeasurable hmp
  have hfderiv_ψ : ∀ y, fderiv ℝ (ψ : _ → ℝ) y =
      (fderiv ℝ (φ : _ → ℝ) (e.symm y)).comp e.symm.toContinuousLinearMap :=
    fun y ↦ ((φ.contDiff.differentiable (by simp) (e.symm y)).hasFDerivAt.comp y
      e.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  have heLp_grad : eLpNorm (fderiv ℝ (ψ : _ → ℝ)) 2 volume =
      eLpNorm (fderiv ℝ (φ : _ → ℝ)) 2 volume := by
    have hnorm_eq : ∀ y,
        ‖fderiv ℝ (ψ : _ → ℝ) y‖ₑ = ‖fderiv ℝ (φ : _ → ℝ) (e.symm y)‖ₑ := fun y ↦ by
      have hop : ‖fderiv ℝ (ψ : _ → ℝ) y‖ = ‖fderiv ℝ (φ : _ → ℝ) (e.symm y)‖ := by
        refine le_antisymm ?_ ?_
        · rw [hfderiv_ψ y]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _)
              e.symm.toLinearIsometry.norm_toContinuousLinearMap_le)
        · have hback : fderiv ℝ (φ : _ → ℝ) (e.symm y) =
              (fderiv ℝ (ψ : _ → ℝ) y).comp e.toContinuousLinearMap := by
            ext v; simp [hfderiv_ψ y]
          rw [hback]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _)
              e.toLinearIsometry.norm_toContinuousLinearMap_le)
      exact ENNReal.coe_inj.mpr (NNReal.eq hop)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (ψ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    simp only [ENNReal.rpow_two]
    simp_rw [hnorm_eq]
    have hf_aem : AEMeasurable (fun x ↦ ‖fderiv ℝ (φ : _ → ℝ) x‖ₑ ^ 2)
        (Measure.map e.symm volume) := by
      rw [hmp.map_eq]
      exact ((((φ.contDiff.continuous_fderiv (by simp)).eNorm).measurable).pow_const
        2).aemeasurable
    have hint_eq : ∫⁻ x, ‖fderiv ℝ (φ : _ → ℝ) (e.symm x)‖ₑ ^ 2 ∂volume =
        ∫⁻ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ₑ ^ 2 ∂volume := by
      refine (lintegral_map' hf_aem hmp.measurable.aemeasurable).symm.trans ?_
      rw [hmp.map_eq]
    exact congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ)) hint_eq
  dsimp only [Set.mem_ofPred_eq]
  rw [hval_eq φ, hgrad_eq φ, ← heLp_val, ← heLp_grad, ← hval_eq ψ, ← hgrad_eq ψ]
  exact hpoinc_V

private lemma eq_of_gradient_eq_h1ZeroSpace (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u v : H1ZeroSpace Ω}
    (hgrad : TauCeti.W1p.gradient (u : H1Space Ω) = TauCeti.W1p.gradient (v : H1Space Ω)) :
    u = v := by
  obtain ⟨C_p, _, hpoinc⟩ := poincare_h1ZeroSpace hn hbdd
  have hdiff_val : TauCeti.W1p.value (u : H1Space Ω) - TauCeti.W1p.value (v : H1Space Ω) = 0 := by
    rw [← W1p.valueL_apply, ← W1p.valueL_apply, ← map_sub, ← Submodule.coe_sub, W1p.valueL_apply]
    have hle := hpoinc (u - v)
    rw [Submodule.coe_sub, W1p.gradient_sub, hgrad, sub_self, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  exact Subtype.ext (TauCeti.W1p.ext (sub_eq_zero.mp hdiff_val) hgrad)

private lemma exists_nontrivial_image_on_gradSubmodule (hn : 2 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : q ∈ Set.Ico 1 (sobolevCritLoc n))
    (G : Submodule ℝ
      (Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (toH1 : G →L[ℝ] H1ZeroSpace Ω)
    (htoH1 : ∀ y : G, TauCeti.W1p.gradient (toH1 y : H1Space Ω) = y.1)
    (htr : ∀ v : H1ZeroSpace Ω, TauCeti.W1p.gradient (v : H1Space Ω) ∈ G) :
    ∃ ψ₀ : G, 0 < eLpNorm (((h1ZeroToLpCLM hn hΩ hq).comp toH1) ψ₀)
      (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨f₀, hf₀_supp, hf₀_cpt, hf₀_cd, hf₀_pos⟩ :=
    exists_smooth_bump_eLpNorm_pos (q := q) (by omega) hΩ_ne (by linarith [hq.1])
  let φ₀ : 𝓓(Ω, ℝ) :=
    { toFun := f₀, contDiff' := hf₀_cd,
      hasCompactSupport' := hf₀_cpt, tsupport_subset' := hf₀_supp }
  let w₀ : H1ZeroSpace Ω :=
    ⟨W1p.ofTestFunctionₗ volume Ω 2 φ₀, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₀⟩
  let y₀ : G := ⟨TauCeti.W1p.gradient (w₀ : H1Space Ω), htr w₀⟩
  have hsame_grad : toH1 y₀ = w₀ :=
    eq_of_gradient_eq_h1ZeroSpace (by omega) hbdd (htoH1 y₀)
  refine ⟨y₀, ?_⟩
  have hae : (((h1ZeroToLpCLM hn hΩ hq).comp toH1) y₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f₀ := by
    change (h1ZeroToLpCLM hn hΩ hq (toH1 y₀) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f₀
    rw [hsame_grad]
    filter_upwards [h1ZeroToLpCLM_apply_ae hn hΩ hq w₀,
      testFunctionLp_apply_ae (mu := volume) 2 φ₀] with x h2 h3
    have hval : W1p.value (w₀ : H1Space Ω) = testFunctionLp (mu := volume) 2 φ₀ :=
      W1p.value_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) φ₀
    rw [hval] at h2
    exact h2.trans h3
  rwa [eLpNorm_congr_ae hae]

private lemma exists_nontrivial_critical_on_gradSubmodule (hn : 2 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    [DecidablePred (· ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {a₁ a₂ μ r q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ∈ Set.Ico 1 (sobolevCritLoc n))
    {C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsLocalAdmissibleControl Ω a₁ a₂ μ r q C g)
    (G : Submodule ℝ
      (Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    [CompleteSpace G]
    (toH1 : G →L[ℝ] H1ZeroSpace Ω)
    (htoH1 : ∀ y : G, TauCeti.W1p.gradient (toH1 y : H1Space Ω) = y.1)
    (htr : ∀ v : H1ZeroSpace Ω, TauCeti.W1p.gradient (v : H1Space Ω) ∈ G) :
    ∃ u_dir : G, u_dir ≠ 0 ∧ ∀ yv : G,
      inner ℝ u_dir yv =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then
            g x (((h1ZeroToLpCLM hn hΩ hq).comp toH1) u_dir x)
          else 0) *
          (((h1ZeroToLpCLM hn hΩ hq).comp toH1) yv x) := by
  rcases hg with ⟨_, hcore, ω₀, hω, har⟩
  have hq2 : 2 < q := hcore.2.2.2.2.1
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨h0deriv, har_ext⟩ := ambrosettiRabinowitz_extendZero hcore hω har
  exact MeasureTheory.PDE.exists_nontrivial_critical_of_ambrosettiRabinowitz
    hq2 hbdd.measure_lt_top
    ((h1ZeroToLpCLM hn hΩ hq).comp toH1)
    ((isCompactOperator_h1ZeroToLpCLM hn hΩ hq).comp_clm toH1)
    (exists_nontrivial_image_on_gradSubmodule hn hΩ hΩ_ne hq G toH1 htoH1 htr)
    (isCaratheodoryNemytskii_extendZero hcore) h0deriv har_ext

private lemma localEnergyFrechet_eq_zero_of_critical_on_gradSubmodule
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    [DecidablePred (· ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (toH1 : H →L[ℝ] H1ZeroSpace Ω)
    (ι : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hι_ae : ∀ y : H, (ι y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      TauCeti.W1p.value (toH1 y : H1Space Ω))
    (u_dir : H)
    (hinner : ∀ y : H, inner ℝ u_dir y =
      inner ℝ (TauCeti.W1p.gradient (toH1 u_dir : H1Space Ω))
        (TauCeti.W1p.gradient (toH1 y : H1Space Ω)))
    (hu_crit : ∀ yv : H,
      inner ℝ u_dir yv =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g x (ι u_dir x) else 0) * ι yv x)
    (yv : H) :
    localEnergyFrechet g (toH1 u_dir) (toH1 yv) = 0 := by
  have hint_eq :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g x (ι u_dir x) else 0) * ι yv x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        g x (TauCeti.W1p.value (toH1 u_dir : H1Space Ω) x) *
          TauCeti.W1p.value (toH1 yv : H1Space Ω) x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hι_ae u_dir, hι_ae yv] with x hx hxu hxv
    rw [ite_eq_left_iff.mpr (fun hnx ↦ absurd hx hnx)]
    exact congrArg₂ (fun a b ↦ g x a * b) hxu hxv
  have h1 := localEnergyFrechet_def g (toH1 u_dir) (toH1 yv)
  have h2 := hinner yv
  have h3 := hu_crit yv
  linarith

private lemma exists_nontrivial_localState_of_gradSubmodule (hn : 2 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsLocalAdmissibleControl Ω a₁ a₂ μ r q C g)
    (G : Submodule ℝ
      (Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    [CompleteSpace G]
    (toH1 : G →L[ℝ] H1ZeroSpace Ω)
    (htoH1 : ∀ y : G, TauCeti.W1p.gradient (toH1 y : H1Space Ω) = y.1)
    (htr : ∀ v : H1ZeroSpace Ω, TauCeti.W1p.gradient (v : H1Space Ω) ∈ G) :
    ∃ u : H1ZeroSpace Ω,
      u ≠ 0 ∧ ∀ v : H1ZeroSpace Ω, localEnergyFrechet g u v = 0 := by
  classical
  have hql : q < sobolevCritLoc n := hg.1
  have hq2 : 2 < q := hg.2.1.2.2.2.2.1
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hq : q ∈ Set.Ico 1 (sobolevCritLoc n) := ⟨by linarith, hql⟩
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨u_dir, hu_ne, hu_crit⟩ :=
    exists_nontrivial_critical_on_gradSubmodule hn hΩ hΩ_ne hq hg G toH1 htoH1 htr
  refine ⟨toH1 u_dir, fun h0 ↦ hu_ne (Subtype.ext (by
    rw [← htoH1 u_dir, h0, Submodule.coe_zero, ← W1p.gradientL_apply, map_zero]; rfl)),
    fun v ↦ ?_⟩
  let yv : G := ⟨TauCeti.W1p.gradient (v : H1Space Ω), htr v⟩
  have hsame_v : toH1 yv = v := eq_of_gradient_eq_h1ZeroSpace (by omega) hbdd (htoH1 yv)
  exact hsame_v ▸ localEnergyFrechet_eq_zero_of_critical_on_gradSubmodule
    toH1 ((h1ZeroToLpCLM hn hΩ hq).comp toH1)
    (fun y ↦ h1ZeroToLpCLM_apply_ae hn hΩ hq (toH1 y))
    u_dir (fun y ↦ by rw [htoH1 u_dir, htoH1 y]; rfl) hu_crit yv

private lemma norm_h1ZeroSpace_le_gradL (hn : 2 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H1ZeroSpace Ω,
      ‖u‖ ≤ C * ‖h1ZeroCompCLM Ω (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) u‖ := by
  obtain ⟨C_p, hCp_pos, hpoinc⟩ := poincare_h1ZeroSpace (by omega) hbdd
  refine ⟨C_p + 1, by linarith, fun u ↦ ?_⟩
  rw [← Submodule.norm_coe, ← Submodule.norm_coe (u : H1Space Ω)]
  have h1 := Sobolev1JetLp.norm_le_norm_value_add_norm_gradient
    ((u : H1Space Ω) : Sobolev1JetLp volume Ω 2)
  rw [← W1p.value_coe, ← W1p.gradient_coe] at h1
  have h2 : ‖W1p.value (u : H1Space Ω)‖ ≤ C_p * ‖W1p.gradient (u : H1Space Ω)‖ := hpoinc u
  have hg : h1ZeroCompCLM Ω (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) u =
      W1p.gradient (u : H1Space Ω) :=
    W1p.gradientL_apply (u : H1Space Ω)
  rw [hg]; linarith

private lemma exists_tendsto_of_cauchySeq_h1ZeroSpace
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : ℕ → H1ZeroSpace Ω) (hu : CauchySeq u) :
    ∃ u₀ : H1ZeroSpace Ω, Tendsto u atTop (𝓝 u₀) := by
  have hu' : CauchySeq (fun k ↦ (u k : H1Space Ω)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    exact fun ε hε ↦ hu ε hε
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hu'
  have hw₀_mem : w₀ ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    (TauCeti.w1p0Submodule volume Ω 2).isClosed.mem_of_tendsto hw₀
      (Filter.Eventually.of_forall fun k ↦ (u k).2)
  exact ⟨⟨w₀, hw₀_mem⟩, tendsto_subtype_rng.mpr hw₀⟩

private lemma isClosed_range_h1ZeroGradL (hn : 2 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsClosed (SetLike.coe (LinearMap.range
      (h1ZeroCompCLM Ω (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))).toLinearMap)) := by
  obtain ⟨C, hC, hbound⟩ := norm_h1ZeroSpace_le_gradL hn hbdd
  let L := h1ZeroCompCLM Ω (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
  refine isSeqClosed_iff_isClosed.mp fun y y₀ hy_mem hy_lim ↦ ?_
  choose u hu_eq using fun k ↦ LinearMap.mem_range.mp (SetLike.mem_coe.mp (hy_mem k))
  have hu_eq' : ∀ k, L (u k) = y k := fun k ↦ hu_eq k
  have hu_cauchy : CauchySeq u := by
    have hy_cauchy := hy_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hy_cauchy ⊢
    refine fun ε hε ↦ (hy_cauchy (ε / C) (div_pos hε hC)).imp fun N hN j hj k hk ↦ ?_
    rw [dist_eq_norm]
    calc ‖u j - u k‖ ≤ C * ‖L (u j - u k)‖ := hbound _
      _ = C * dist (y j) (y k) := by rw [L.map_sub, hu_eq' j, hu_eq' k, dist_eq_norm]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN j hj k hk) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  obtain ⟨u₀, hu₀⟩ := exists_tendsto_of_cauchySeq_h1ZeroSpace u hu_cauchy
  exact LinearMap.mem_range.mpr ⟨u₀,
    tendsto_nhds_unique ((L.continuous.tendsto u₀).comp hu₀)
      (hy_lim.congr fun k ↦ (hu_eq' k).symm)⟩

private lemma exists_gradSubmodule_rightInverse (hn : 2 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (G : Submodule ℝ
        (Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (_ : CompleteSpace G) (toH1 : G →L[ℝ] H1ZeroSpace Ω),
      (∀ y : G, TauCeti.W1p.gradient (toH1 y : H1Space Ω) = y.1) ∧
      (∀ v : H1ZeroSpace Ω, TauCeti.W1p.gradient (v : H1Space Ω) ∈ G) := by
  obtain ⟨C, _, hbound⟩ := norm_h1ZeroSpace_le_gradL hn hbdd
  let L := h1ZeroCompCLM Ω (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
  let G : Submodule ℝ
      (Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
    LinearMap.range L.toLinearMap
  have instG : CompleteSpace G := (isClosed_range_h1ZeroGradL hn hbdd).completeSpace_coe
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have h0 : ‖u‖ ≤ 0 := (hbound u).trans_eq (by rw [hu, norm_zero, mul_zero])
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg u))
  let invG (y : G) : H1ZeroSpace Ω := (LinearMap.mem_range.mp y.2).choose
  have hinvG (y : G) : L (invG y) = y.1 := (LinearMap.mem_range.mp y.2).choose_spec
  have huniq (y : G) (v : H1ZeroSpace Ω) (hv : L v = y.1) : invG y = v :=
    hL_inj ((hinvG y).trans hv.symm)
  let toH1 : G →L[ℝ] H1ZeroSpace Ω :=
    LinearMap.mkContinuous
      { toFun := invG
        map_add' := fun y₁ y₂ ↦ huniq (y₁ + y₂) (invG y₁ + invG y₂)
          (by rw [L.map_add, hinvG y₁, hinvG y₂]; rfl)
        map_smul' := fun c y ↦ huniq (c • y) (c • invG y)
          (by rw [L.map_smul, hinvG y]; rfl) }
      C
      (fun y ↦ (hbound (invG y)).trans_eq (by rw [hinvG y]; rfl))
  have hgrad_apply : ∀ u : H1ZeroSpace Ω,
      TauCeti.W1p.gradient (u : H1Space Ω) = L u :=
    fun u ↦ (W1p.gradientL_apply (u : H1Space Ω)).symm
  exact ⟨G, instG, toH1, fun y ↦ (hgrad_apply (toH1 y)).trans (hinvG y),
    fun v ↦ LinearMap.mem_range.mpr ⟨v, (hgrad_apply v).symm⟩⟩

/-- **Proposition 2.7**: for any admissible local control `g ∈ Z^{loc}_{ad}`, there exists a
nontrivial weak solution `u ≠ 0` in `H_0^1(Ω)` to the local state equation. -/
theorem exists_nontrivial_localState (hn : 2 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsLocalAdmissibleControl Ω a₁ a₂ μ r q C g) :
    ∃ u : H1ZeroSpace Ω,
      u ≠ 0 ∧ ∀ v : H1ZeroSpace Ω, localEnergyFrechet g u v = 0 := by
  obtain ⟨G, instG, toH1, htoH1, htr⟩ :=
    exists_gradSubmodule_rightInverse hn (isBoundedLipschitzDomain_iff.mp hΩ).1
  exact exists_nontrivial_localState_of_gradSubmodule hn hΩ hΩ_ne hg G toH1 htoH1 htr

/-- Corollary of Proposition 2.7: for any repaired local admissible control `g`, there exists
`u ≠ 0` such that `(u, g) ∈ LocalAdmissiblePairs`. -/
theorem exists_nontrivial_mem_localAdmissiblePairs (hn : 2 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀ δ C g) :
    ∃ u : H1ZeroSpace Ω,
      u ≠ 0 ∧ (u, g) ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C := by
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_nontrivial_localState hn hΩ hΩ_ne hg.toIsLocalAdmissibleControl
  exact ⟨u, hu_ne, hg, hu_eq⟩

end StateExistence

end Papers.arxiv_2408_09586

end
