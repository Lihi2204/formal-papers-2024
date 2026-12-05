module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.EquilibriumExistence
public import Papers.arxiv_2405_05056.EnsemblePartition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Filter.AtTopBot.Basic
import Papers.arxiv_2405_05056.PartitionLowerBound
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Large-Deviation Tail Restriction for Symmetric Dominators

This module formalizes Lemma `lem:expectation_values_restrict` from Section 3.2 of Khalkhali,
Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled to fermions*
(`arXiv:2405.05056`): for any observable dominated by `symmAvg m N g` whose coincidence marginals
are integrable against `exp (-h.u)`, the expectation integral outside `A_{N, η}` vanishes as
`N → ∞`, proved under standard Lean axioms.

## Main declarations

* `integrable_eigenvalueMeasure_of_le_symmAvg`: integrability under `eigenvalueMeasure` for
  observables bounded by `symmAvg m N g`.
* `tendsto_integral_compl_aSet_zero`: large-deviation restriction to `A_{N, η}` under
  coincidence-marginal integrability.
* `coincidence_integrable_of_pow_bound`: polynomial-growth criterion for coincidence-marginal
  integrability.
* `tendsto_integral_compl_aSet_zero_one`, `tendsto_eigenvalueMeasure_compl_aSet_zero`: single-trace
  and measure-mass special cases.

## Source correspondence

* Lemma `lem:expectation_values_restrict` (`main.tex`,
  lines 660–708).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section LargeDeviationRestriction

private def boltzmannMeas {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal ((∫ z, Real.exp (-h.u z))⁻¹ * Real.exp (-h.u t))

private theorem isProbabilityMeasure_boltzmannMeas {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    IsProbabilityMeasure (boltzmannMeas h) := by
  have hZ := integral_exp_neg_u_pos h
  refine ⟨?_⟩
  rw [boltzmannMeas, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_u h).const_mul _)
      (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le),
    integral_const_mul, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

private theorem lintegral_pi_boltzmannMeas {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    ∀ (r : ℕ) {H : (Fin r → ℝ) → ℝ≥0∞}, Measurable H →
      ∫⁻ z, H z ∂(Measure.pi fun _ : Fin r ↦ boltzmannMeas h) =
        ENNReal.ofReal (((∫ t, Real.exp (-h.u t))⁻¹) ^ r) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (-∑ j : Fin r, h.u (z j))) * H z ∂volume
  | 0, H, _ => by
      let _ := isProbabilityMeasure_boltzmannMeas h
      rw [Measure.pi_of_empty,
        show (volume : Measure (Fin 0 → ℝ)) = Measure.dirac isEmptyElim from Measure.pi_of_empty _]
      simp
  | r + 1, H, hHm => by
      let _ := isProbabilityMeasure_boltzmannMeas h
      let Z₁ : ℝ := ∫ t, Real.exp (-h.u t)
      have hZ₁ : 0 < Z₁ := integral_exp_neg_u_pos h
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0
      have hGe : Measurable (H ∘ e.symm) := hHm.comp e.symm.measurable
      have h1 : ∫⁻ z, H z ∂(Measure.pi fun _ : Fin (r + 1) ↦ boltzmannMeas h) =
          ∫⁻ x₀, ∫⁻ x', H (e.symm (x₀, x')) ∂(Measure.pi fun _ : Fin r ↦ boltzmannMeas h)
            ∂(boltzmannMeas h) := by
        calc ∫⁻ z, H z ∂(Measure.pi fun _ : Fin (r + 1) ↦ boltzmannMeas h)
            = ∫⁻ z, (H ∘ e.symm) (e z) ∂(Measure.pi fun _ : Fin (r + 1) ↦ boltzmannMeas h) := by
              simp
          _ = ∫⁻ p, (H ∘ e.symm) p
                ∂((boltzmannMeas h).prod (Measure.pi fun _ : Fin r ↦ boltzmannMeas h)) :=
              (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ boltzmannMeas h) 0
                ).lintegral_comp_emb e.measurableEmbedding (H ∘ e.symm)
          _ = _ := lintegral_prod _ hGe.aemeasurable
      let F_vol : (Fin (r + 1) → ℝ) → ℝ≥0∞ := fun z ↦
        ENNReal.ofReal (Real.exp (-∑ j : Fin (r + 1), h.u (z j))) * H z
      have hF_m : Measurable F_vol :=
        ((Real.measurable_exp.comp
          (Finset.measurable_sum _ fun j _ ↦ h.continuous_u.measurable.comp
            (measurable_pi_apply j)).neg).ennreal_ofReal).mul hHm
      have h2 : ∫⁻ z, F_vol z ∂(volume : Measure (Fin (r + 1) → ℝ)) =
          ∫⁻ x₀, ∫⁻ x', F_vol (e.symm (x₀, x')) ∂(volume : Measure (Fin r → ℝ)) ∂volume := by
        calc ∫⁻ z, F_vol z ∂(volume : Measure (Fin (r + 1) → ℝ))
            = ∫⁻ z, (F_vol ∘ e.symm) (e z)
                ∂(Measure.pi fun _ : Fin (r + 1) ↦ (volume : Measure ℝ)) := by simp; rfl
          _ = ∫⁻ p, (F_vol ∘ e.symm) p
                ∂((volume : Measure ℝ).prod (volume : Measure (Fin r → ℝ))) :=
              (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ (volume : Measure ℝ)) 0
                ).lintegral_comp_emb e.measurableEmbedding (F_vol ∘ e.symm)
          _ = _ := lintegral_prod _ (hF_m.comp e.symm.measurable).aemeasurable
      have hd_m : Measurable fun t : ℝ ↦ ENNReal.ofReal (Z₁⁻¹ * Real.exp (-h.u t)) :=
        (measurable_const.mul
          (Real.measurable_exp.comp h.continuous_u.measurable.neg)).ennreal_ofReal
      let innerF : ℝ × (Fin r → ℝ) → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal (Real.exp (-∑ j : Fin r, h.u (p.2 j))) * H (e.symm p)
      have hinnerF_m : Measurable innerF :=
        ((Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ ↦
          h.continuous_u.measurable.comp ((measurable_pi_apply j).comp measurable_snd)).neg
          ).ennreal_ofReal).mul hGe
      have hinner_m : Measurable fun x₀ : ℝ ↦ ENNReal.ofReal ((Z₁⁻¹) ^ r) *
          ∫⁻ x', innerF (x₀, x') ∂(volume : Measure (Fin r → ℝ)) :=
        measurable_const.mul hinnerF_m.lintegral_prod_right'
      have hih : ∀ x₀ : ℝ,
          ∫⁻ x', H (e.symm (x₀, x')) ∂(Measure.pi fun _ : Fin r ↦ boltzmannMeas h) =
            ENNReal.ofReal ((Z₁⁻¹) ^ r) *
              ∫⁻ x', innerF (x₀, x') ∂(volume : Measure (Fin r → ℝ)) := fun x₀ ↦
        lintegral_pi_boltzmannMeas h r (H := fun x' ↦ H (e.symm (x₀, x')))
          (hGe.comp (measurable_const.prodMk measurable_id))
      rw [h1, lintegral_congr hih, boltzmannMeas,
        lintegral_withDensity_eq_lintegral_mul volume hd_m hinner_m]
      change (∫⁻ x₀, ENNReal.ofReal (Z₁⁻¹ * Real.exp (-h.u x₀)) *
          (ENNReal.ofReal ((Z₁⁻¹) ^ r) * ∫⁻ x', innerF (x₀, x')
            ∂(volume : Measure (Fin r → ℝ))) ∂volume) =
        ENNReal.ofReal ((Z₁⁻¹) ^ (r + 1)) * ∫⁻ z, F_vol z ∂volume
      rw [h2]
      have hpull : ENNReal.ofReal ((Z₁⁻¹) ^ (r + 1)) *
          ∫⁻ x₀, ∫⁻ x', F_vol (e.symm (x₀, x')) ∂(volume : Measure (Fin r → ℝ)) ∂volume =
          ∫⁻ x₀, ENNReal.ofReal ((Z₁⁻¹) ^ (r + 1)) *
            ∫⁻ x', F_vol (e.symm (x₀, x')) ∂(volume : Measure (Fin r → ℝ)) ∂volume := by
        symm
        exact lintegral_const_mul _ ((hF_m.comp e.symm.measurable).lintegral_prod_right')
      rw [hpull]
      refine lintegral_congr fun x₀ ↦ ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZ₁.le), mul_assoc,
        ← mul_assoc (ENNReal.ofReal (Real.exp (-h.u x₀))),
        mul_comm (ENNReal.ofReal (Real.exp (-h.u x₀))) (ENNReal.ofReal ((Z₁⁻¹) ^ r)),
        mul_assoc (ENNReal.ofReal ((Z₁⁻¹) ^ r)), ← mul_assoc (ENNReal.ofReal Z₁⁻¹),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ₁.le), ← pow_succ']
      congr 1
      rw [← lintegral_const_mul _ (f := fun x' ↦ innerF (x₀, x'))
        (hinnerF_m.comp (measurable_const.prodMk measurable_id))]
      refine lintegral_congr fun x' ↦ ?_
      dsimp only [innerF, F_vol]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.sum_univ_succ]
      simp; ring

private theorem integral_symmAvg_mul_exp_le {β : ℝ} {k m : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {g : (Fin m → ℝ) → ℝ} (hg_m : Measurable g)
    (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : ∀ (r : ℕ) (τ : Fin m → Fin r),
      Integrable (fun z : Fin r → ℝ ↦ g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j))) volume) :
    ∃ C_g : ℝ, 0 ≤ C_g ∧
      (∀ N : ℕ, Integrable
        (fun x : Fin N → ℝ ↦ symmAvg m N g x * Real.exp (-∑ j : Fin N, h.u (x j))) volume) ∧
      ∀ N : ℕ, 1 ≤ N →
        ∫ x : Fin N → ℝ, symmAvg m N g x * Real.exp (-∑ j : Fin N, h.u (x j)) ≤
          C_g * (∫ t, Real.exp (-h.u t)) ^ N := by
  let _ := isProbabilityMeasure_boltzmannMeas h
  let Z₁ : ℝ := ∫ t, Real.exp (-h.u t)
  have hZ₁ : 0 < Z₁ := integral_exp_neg_u_pos h
  let term : ∀ r : ℕ, (Fin m → Fin r) → ℝ := fun r τ ↦
    (Z₁⁻¹) ^ r * ∫ z : Fin r → ℝ, g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j))
  have hterm_nn : ∀ (r : ℕ) (τ : Fin m → Fin r), 0 ≤ term r τ := fun r τ ↦
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hZ₁.le) r)
      (integral_nonneg fun z ↦ mul_nonneg (hg_nn _) (Real.exp_pos _).le)
  let C_g : ℝ := ∑ r : Fin (m + 1), ∑ τ : Fin m → Fin r, term r τ
  have hCg_nn : 0 ≤ C_g := Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun τ _ ↦ hterm_nn r τ
  have hmap_bound : ∀ {N : ℕ}, 1 ≤ N → ∀ ι : Fin m → Fin N,
      ∫⁻ x : Fin N → ℝ,
        ENNReal.ofReal (g (x ∘ ι) * Real.exp (-∑ j : Fin N, h.u (x j))) ∂volume ≤
          ENNReal.ofReal (C_g * Z₁ ^ N) := by
    intro N _ ι
    classical
    let S : Finset (Fin N) := Finset.univ.image ι
    let r : ℕ := S.card
    have hrm : r ≤ m := Finset.card_image_le.trans_eq (by simp)
    let eqv : S ≃ Fin r := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
    let emb : Fin r ↪ Fin N := eqv.symm.toEmbedding.trans (Function.Embedding.subtype _)
    let τ : Fin m → Fin r := fun i ↦ eqv ⟨ι i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hcomp : ∀ x : Fin N → ℝ, x ∘ ι = (x ∘ emb) ∘ τ := fun x ↦ by ext i; simp [emb, τ]
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin N ↦ boltzmannMeas h) emb
    have hgm_τ : Measurable fun z : Fin r → ℝ ↦ ENNReal.ofReal (g (z ∘ τ)) :=
      (hg_m.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (τ i))).ennreal_ofReal
    have heq_boltz : ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (g (x ∘ ι))
          ∂(Measure.pi fun _ : Fin N ↦ boltzmannMeas h) =
        ∫⁻ z : Fin r → ℝ, ENNReal.ofReal (g (z ∘ τ))
          ∂(Measure.pi fun _ : Fin r ↦ boltzmannMeas h) := by
      simp_rw [hcomp]
      exact hmp.lintegral_comp (f := fun z : Fin r → ℝ ↦ ENNReal.ofReal (g (z ∘ τ))) hgm_τ
    rw [lintegral_pi_boltzmannMeas h N (H := fun x ↦ ENNReal.ofReal (g (x ∘ ι)))
      ((hg_m.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (ι i))).ennreal_ofReal),
      lintegral_pi_boltzmannMeas h r (H := fun z ↦ ENNReal.ofReal (g (z ∘ τ))) hgm_τ] at heq_boltz
    have hprod_eq : ∀ {d : ℕ} (F : (Fin d → ℝ) → ℝ), (∀ z, 0 ≤ F z) →
        (∫⁻ z : Fin d → ℝ,
          ENNReal.ofReal (Real.exp (-∑ j : Fin d, h.u (z j))) * ENNReal.ofReal (F z) ∂volume) =
        ∫⁻ z : Fin d → ℝ,
          ENNReal.ofReal (F z * Real.exp (-∑ j : Fin d, h.u (z j))) ∂volume := fun F _ ↦
      lintegral_congr fun z ↦ by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    rw [hprod_eq (fun x ↦ g (x ∘ ι)) (fun _ ↦ hg_nn _),
      hprod_eq (fun z ↦ g (z ∘ τ)) (fun _ ↦ hg_nn _),
      ← ofReal_integral_eq_lintegral_ofReal (hg_int r τ)
        (Eventually.of_forall fun _ ↦ mul_nonneg (hg_nn _) (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hZ₁.le) r)] at heq_boltz
    have hmul := congrArg (ENNReal.ofReal (Z₁ ^ N) * ·) heq_boltz
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hZ₁.le N),
      ← mul_pow, mul_inv_cancel₀ hZ₁.ne', one_pow, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (pow_nonneg hZ₁.le N)] at hmul
    rw [hmul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hZ₁.le N)
    let r_fin : Fin (m + 1) := ⟨r, Nat.lt_succ_of_le hrm⟩
    calc term r τ ≤ ∑ τ' : Fin m → Fin r_fin, term r_fin τ' :=
          Finset.single_le_sum (fun τ' _ ↦ hterm_nn r_fin τ') (Finset.mem_univ τ)
      _ ≤ C_g := Finset.single_le_sum
          (f := fun r' : Fin (m + 1) ↦ ∑ τ' : Fin m → Fin r', term r' τ')
          (fun r' _ ↦ Finset.sum_nonneg fun τ' _ ↦ hterm_nn r' τ') (Finset.mem_univ r_fin)
  have hmain : ∀ {N : ℕ}, 1 ≤ N →
      ∫⁻ x : Fin N → ℝ,
        ENNReal.ofReal (symmAvg m N g x * Real.exp (-∑ j : Fin N, h.u (x j))) ∂volume ≤
          ENNReal.ofReal (C_g * Z₁ ^ N) := by
    intro N hN1
    have hNm_pos : 0 < (N : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (by omega)) m
    have hterm_m : ∀ ι : Fin m → Fin N, Measurable fun x : Fin N → ℝ ↦
        ENNReal.ofReal (g (x ∘ ι) * Real.exp (-∑ j : Fin N, h.u (x j))) := fun ι ↦
      ((hg_m.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (ι i))).mul
        (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ ↦
          h.continuous_u.measurable.comp (measurable_pi_apply j)).neg)).ennreal_ofReal
    have hpt : ∀ x : Fin N → ℝ,
        ENNReal.ofReal (symmAvg m N g x * Real.exp (-∑ j : Fin N, h.u (x j))) =
          ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) * ∑ ι : Fin m → Fin N,
            ENNReal.ofReal (g (x ∘ ι) * Real.exp (-∑ j : Fin N, h.u (x j))) := fun x ↦ by
      rw [symmAvg_apply, mul_assoc, Finset.sum_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hNm_pos.le),
        ENNReal.ofReal_sum_of_nonneg fun ι _ ↦ mul_nonneg (hg_nn _) (Real.exp_pos _).le]
    simp_rw [hpt]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun ι _ ↦ hterm_m ι),
      MeasureTheory.lintegral_finsetSum Finset.univ fun ι _ ↦ hterm_m ι]
    calc ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) * ∑ ι : Fin m → Fin N,
          ∫⁻ x, ENNReal.ofReal (g (x ∘ ι) * Real.exp (-∑ j, h.u (x j))) ∂volume
      _ ≤ ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) *
            ∑ _ : Fin m → Fin N, ENNReal.ofReal (C_g * Z₁ ^ N) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ι _ ↦ hmap_bound hN1 ι) zero_le
      _ = ENNReal.ofReal (C_g * Z₁ ^ N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, Nat.cast_pow,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hNm_pos.le), inv_mul_cancel₀ hNm_pos.ne',
            ENNReal.ofReal_one, one_mul]
  have hint_all : ∀ N : ℕ, Integrable
      (fun x : Fin N → ℝ ↦ symmAvg m N g x * Real.exp (-∑ j : Fin N, h.u (x j))) volume := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
        change IsFiniteMeasure (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)); infer_instance
      exact (integrable_const (symmAvg m 0 g isEmptyElim *
        Real.exp (-∑ j : Fin 0, h.u (isEmptyElim j)))).congr
        (Eventually.of_forall fun x ↦ by rw [Subsingleton.elim x isEmptyElim])
    · have hm : Measurable
          (fun x : Fin N → ℝ ↦ symmAvg m N g x * Real.exp (-∑ j : Fin N, h.u (x j))) :=
        (measurable_symmAvg hg_m).mul (Real.measurable_exp.comp
          (Finset.measurable_sum _ fun j _ ↦ h.continuous_u.measurable.comp
            (measurable_pi_apply j)).neg)
      have hnn : ∀ x : Fin N → ℝ,
          0 ≤ symmAvg m N g x * Real.exp (-∑ j : Fin N, h.u (x j)) := fun x ↦
        mul_nonneg (symmAvg_nonneg hg_nn x) (Real.exp_pos _).le
      exact ⟨hm.stronglyMeasurable.aestronglyMeasurable,
        (lintegral_congr fun x ↦ Real.eNorm_of_nonneg (hnn x)).trans_lt
          ((hmain hN_pos).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨C_g, hCg_nn, hint_all, fun N hN1 ↦ ?_⟩
  have hnn : ∀ x : Fin N → ℝ,
      0 ≤ symmAvg m N g x * Real.exp (-∑ j : Fin N, h.u (x j)) := fun x ↦
    mul_nonneg (symmAvg_nonneg hg_nn x) (Real.exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
    (hint_all N).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmain hN1)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCg_nn (pow_nonneg hZ₁.le N)))

/-- Any strongly measurable observable `F` bounded by `symmAvg m N g` (with coincidence-marginal
integrability of `g` against `exp (-h.u)`) is integrable with respect to `eigenvalueMeasure`. -/
theorem integrable_eigenvalueMeasure_of_le_symmAvg {β : ℝ} {k m : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {g : (Fin m → ℝ) → ℝ} (hg_m : Measurable g)
    (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : ∀ (r : ℕ) (τ : Fin m → Fin r),
      Integrable (fun z : Fin r → ℝ ↦ g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j))) volume)
    (N : ℕ) {F : (Fin N → ℝ) → ℝ} (hF_m : AEStronglyMeasurable F volume)
    (hF_le : ∀ x, |F x| ≤ symmAvg m N g x) :
    Integrable F (eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
      (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)) := by
  obtain ⟨_, _, hint_g, _⟩ := integral_symmAvg_mul_exp_le h hg_m hg_nn hg_int
  obtain ⟨b, hb⟩ := eigenvalueWeight_le_prod_exp_neg_u h
  have hw_F : Integrable (fun x : Fin N → ℝ ↦ eigenvalueWeight β k U N x * F x) volume := by
    refine ((hint_g N).const_mul (Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * b))).mono'
      ((continuous_eigenvalueWeight h.β_pos h.continuous_U N).aestronglyMeasurable.mul hF_m)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (eigenvalueWeight_nonneg β k U N x)]
    calc eigenvalueWeight β k U N x * |F x|
        ≤ (Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * b) * ∏ j : Fin N, Real.exp (-h.u (x j))) *
            symmAvg m N g x :=
          mul_le_mul (hb N x) (hF_le x) (abs_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
      _ = Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * b) *
            (symmAvg m N g x * Real.exp (-∑ j : Fin N, h.u (x j))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]; ring
  rw [eigenvalueMeasure_toMeasure, integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr (eigenvaluePartition_ne_top h N))
    (ENNReal.inv_ne_top.mpr (eigenvaluePartition_ne_zero h N)),
    integrable_withDensity_iff_integrable_smul'
      ((measurable_eigenvalueWeight h.continuous_U.measurable N).ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hw_F.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (eigenvalueWeight_nonneg β k U N x)]

/-- Large-deviation restriction (`lem:expectation_values_restrict`): for any `η > 0` and any
observable sequence `F N` dominated by `symmAvg m N g` whose coincidence marginals are integrable
against `exp (-h.u)`, the integral of `F N` outside `A_{N, η}` vanishes as `N → ∞`. -/
theorem tendsto_integral_compl_aSet_zero {β : ℝ} {k m : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {η : ℝ} (hη : 0 < η) {g : (Fin m → ℝ) → ℝ}
    (hg_m : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : ∀ (r : ℕ) (τ : Fin m → Fin r),
      Integrable (fun z : Fin r → ℝ ↦ g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j))) volume)
    {F : ∀ N : ℕ, (Fin N → ℝ) → ℝ} (hF_m : ∀ N, AEStronglyMeasurable (F N) volume)
    (hF_le : ∀ N x, |F N x| ≤ symmAvg m N g x) :
    Tendsto (fun N : ℕ ↦
      ∫ x in (aSet β k U (minEnergy β k U).toReal η N)ᶜ, F N x
        ∂(eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop (𝓝 0) := by
  let E := (minEnergy β k U).toReal
  let Z₁ : ℝ := ∫ t, Real.exp (-h.u t)
  have hZ₁ : 0 < Z₁ := integral_exp_neg_u_pos h
  obtain ⟨C_g, hCg_nn, hint_g, hbound_g⟩ := integral_symmAvg_mul_exp_le h hg_m hg_nn hg_int
  let c : ℝ := E + η + Real.log Z₁
  have hdecay : Tendsto (fun N : ℕ ↦ C_g * Real.exp (-(N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C_g)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdecay
  let N₀ : ℕ := Nat.ceil ((2 / η) * (|c| + 1)) + 2
  filter_upwards [eventually_ge_atTop N₀, eventually_inv_eigenvaluePartition_le_exp h hη]
    with N hN_ge hZ_inv
  have hN2 : 2 ≤ N := by omega
  let A := aSet β k U E η N
  let pN : Measure (Fin N → ℝ) :=
    (eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
      (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))
  have hF_pN := integrable_eigenvalueMeasure_of_le_symmAvg h hg_m hg_nn hg_int N (hF_m N) (hF_le N)
  have hg_pN := integrable_eigenvalueMeasure_of_le_symmAvg h hg_m hg_nn hg_int N
    (measurable_symmAvg hg_m).aestronglyMeasurable
    (fun x ↦ (abs_of_nonneg (symmAvg_nonneg hg_nn x)).le)
  have hset_le : ‖(∫ x in Aᶜ, F N x ∂pN) - 0‖ ≤ ∫ x in Aᶜ, symmAvg m N g x ∂pN := by
    rw [sub_zero]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_ae_restrict
      hF_pN.norm.integrableOn hg_pN.integrableOn
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hF_le N x))
  have hind_eq : ∫ x in Aᶜ, symmAvg m N g x ∂pN =
      (eigenvaluePartition β k U N).toReal⁻¹ *
        ∫ x : Fin N → ℝ,
          eigenvalueWeight β k U N x * Aᶜ.indicator (symmAvg m N g) x := by
    rw [← integral_indicator (measurableSet_aSet h.continuous_U.measurable E η N).compl]
    exact integral_eigenvalueMeasure h.continuous_U.measurable N
      (eigenvaluePartition_ne_zero h N) (eigenvaluePartition_ne_top h N) _
  have hpt_compl : ∀ x : Fin N → ℝ,
      eigenvalueWeight β k U N x * Aᶜ.indicator (symmAvg m N g) x ≤
        Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * (E + η)) *
          (symmAvg m N g x * Real.exp (-∑ j : Fin N, h.u (x j))) := fun x ↦ by
    by_cases hxA : x ∈ Aᶜ
    · rw [Set.indicator_of_mem hxA]
      by_cases hdiag : x ∈ diagonalPairSet N
      · rw [eigenvalueWeight_eq_zero_of_mem_diagonal h.β_pos k U N hdiag, zero_mul]
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (symmAvg_nonneg hg_nn x) (Real.exp_pos _).le)
      · rw [eigenvalueWeight_eq_exp_neg_action β k U N hdiag]
        have hexp_le : Real.exp (-eigenvalueAction β k U N x) ≤
            Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * (E + η)) *
              Real.exp (-∑ j : Fin N, h.u (x j)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hgt : E + η < symmAvg k N U x - permAvg 2 N (uVdm β) x := by
            by_contra hle; push Not at hle
            exact hxA (mem_aSet_iff.mpr
              ⟨fun i j hij heq ↦ hdiag (mem_diagonalPairSet_iff.mpr ⟨i, j, hij, heq⟩), hle⟩)
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
            have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
            linarith
          have h1 : ∑ j : Fin N, h.u (x j) ≤ (N : ℝ) * symmAvg k N U x := by
            have hm := mul_le_mul_of_nonneg_left (symmAvg_ge_avg_u h (by omega) x)
              (Nat.cast_nonneg N)
            have hr : (N : ℝ) * ((N : ℝ)⁻¹ * ∑ j, h.u (x j)) = ∑ j, h.u (x j) := by
              field_simp [hN0]
            linarith
          have h2 := mul_le_mul_of_nonneg_left hgt.le (mul_nonneg (Nat.cast_nonneg N) hN1_nn)
          rw [eigenvalueAction_apply]; nlinarith
        exact (mul_le_mul_of_nonneg_right hexp_le (symmAvg_nonneg hg_nn x)).trans_eq (by ring)
    · rw [Set.indicator_of_notMem hxA, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (symmAvg_nonneg hg_nn x) (Real.exp_pos _).le)
  have hw_ind_int : Integrable (fun x : Fin N → ℝ ↦
      eigenvalueWeight β k U N x * Aᶜ.indicator (symmAvg m N g) x) volume := by
    refine ((hint_g N).const_mul (Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * (E + η)))).mono'
      ((continuous_eigenvalueWeight h.β_pos h.continuous_U N).aestronglyMeasurable.mul
        ((measurable_symmAvg hg_m).indicator
          (measurableSet_aSet h.continuous_U.measurable E η N).compl).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (eigenvalueWeight_nonneg β k U N x)
      (Set.indicator_nonneg (fun y _ ↦ symmAvg_nonneg hg_nn y) x))]
    exact hpt_compl x
  have hint_compl_le : ∫ x : Fin N → ℝ,
      eigenvalueWeight β k U N x * Aᶜ.indicator (symmAvg m N g) x ≤
        Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * (E + η)) * (C_g * Z₁ ^ N) :=
    (integral_mono hw_ind_int ((hint_g N).const_mul _) hpt_compl).trans
      ((integral_const_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hbound_g N (by omega)) (Real.exp_pos _).le))
  have hZ1_pow : Z₁ ^ N = Real.exp ((N : ℝ) * Real.log Z₁) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hZ₁, mul_comm]
  have hexp_bound : -(η / 2) * (N : ℝ) ^ 2 + c * (N : ℝ) ≤ -(N : ℝ) := by
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge_ceil : (2 / η) * (|c| + 1) ≤ (N : ℝ) := by
      have : Nat.ceil ((2 / η) * (|c| + 1)) ≤ N := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have hmul_η := mul_le_mul_of_nonneg_left hge_ceil (by positivity : (0 : ℝ) ≤ η / 2)
    rw [show (η / 2) * ((2 / η) * (|c| + 1)) = |c| + 1 by field_simp [hη.ne']] at hmul_η
    have hc_le : c ≤ |c| := le_abs_self c
    nlinarith
  calc ‖(∫ x in Aᶜ, F N x ∂pN) - 0‖
      ≤ ∫ x in Aᶜ, symmAvg m N g x ∂pN := hset_le
    _ ≤ Real.exp ((N : ℝ) ^ 2 * (E + η / 2)) *
          (Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * (E + η)) * (C_g * Z₁ ^ N)) := by
        rw [hind_eq]
        exact mul_le_mul hZ_inv hint_compl_le
          (integral_nonneg fun x ↦ mul_nonneg (eigenvalueWeight_nonneg β k U N x)
            (Set.indicator_nonneg (fun y _ ↦ symmAvg_nonneg hg_nn y) x))
          (Real.exp_pos _).le
    _ = C_g * Real.exp (-(η / 2) * (N : ℝ) ^ 2 + c * (N : ℝ)) := by
        rw [hZ1_pow]
        have : Real.exp ((N : ℝ) ^ 2 * (E + η / 2)) *
            (Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * (E + η)) *
              (C_g * Real.exp ((N : ℝ) * Real.log Z₁))) =
            C_g * (Real.exp ((N : ℝ) ^ 2 * (E + η / 2)) *
              Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * (E + η)) *
              Real.exp ((N : ℝ) * Real.log Z₁)) := by ring
        rw [this, ← Real.exp_add, ← Real.exp_add]
        congr 2; dsimp [c]; ring
    _ ≤ C_g * Real.exp (-(N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) hCg_nn

/-- Polynomial-growth criterion for coincidence-marginal integrability: if
`0 ≤ g y ≤ C * (1 + ∑ i, |y i| ^ p)` and `|t| ^ p * exp (-h.u t)` is Lebesgue integrable on `ℝ`,
then every coincidence marginal of `g` is integrable against `exp (-∑ j, h.u (z j))`. -/
theorem coincidence_integrable_of_pow_bound {β : ℝ} {k m : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {p : ℕ}
    (hp_int : Integrable (fun t : ℝ ↦ |t| ^ p * Real.exp (-h.u t)) volume)
    {g : (Fin m → ℝ) → ℝ} (hg_m : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    {C : ℝ} (hg_le : ∀ y, g y ≤ C * (1 + ∑ i : Fin m, |y i| ^ p))
    (r : ℕ) (τ : Fin m → Fin r) :
    Integrable (fun z : Fin r → ℝ ↦ g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j))) volume := by
  let C₀ : ℝ := max 0 C
  have h0_int : Integrable (fun z : Fin r → ℝ ↦ ∏ j : Fin r, Real.exp (-h.u (z j))) volume :=
    integrable_prod_pi r fun _ ↦ integrable_exp_neg_u h
  have hi_int : ∀ i : Fin m, Integrable
      (fun z : Fin r → ℝ ↦ |z (τ i)| ^ p * ∏ j : Fin r, Real.exp (-h.u (z j))) volume := fun i ↦ by
    classical
    let fi : Fin r → ℝ → ℝ := fun j t ↦
      if j = τ i then |t| ^ p * Real.exp (-h.u t) else Real.exp (-h.u t)
    refine (integrable_prod_pi r (f := fi) fun j ↦ ?_).congr (Eventually.of_forall fun z ↦ ?_)
    · dsimp [fi]; split_ifs; exacts [hp_int, integrable_exp_neg_u h]
    · dsimp [fi]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (τ i))]
      simp only [↓reduceIte]
      have herase : ∏ x ∈ Finset.univ.erase (τ i),
          (if x = τ i then |z x| ^ p * Real.exp (-h.u (z x)) else Real.exp (-h.u (z x))) =
          ∏ x ∈ Finset.univ.erase (τ i), Real.exp (-h.u (z x)) :=
        Finset.prod_congr rfl fun x hx ↦ ite_eq_right_iff.mpr fun h1 ↦
          absurd h1 (Finset.ne_of_mem_erase hx)
      rw [herase, mul_comm (|z (τ i)| ^ p), ← mul_assoc,
        Finset.prod_erase_mul _ _ (Finset.mem_univ (τ i)), mul_comm]
  refine ((h0_int.add (integrable_finsetSum Finset.univ fun i _ ↦ hi_int i)).const_mul C₀).mono'
    ((hg_m.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (τ i))).mul
      (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ ↦
        h.continuous_u.measurable.comp (measurable_pi_apply j)).neg)).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hg_nn _) (Real.exp_pos _).le)]
  have hle_C0 : g (z ∘ τ) ≤ C₀ * (1 + ∑ i : Fin m, |z (τ i)| ^ p) :=
    (hg_le (z ∘ τ)).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) p)))
  have hexp_eq : Real.exp (-∑ j : Fin r, h.u (z j)) = ∏ j : Fin r, Real.exp (-h.u (z j)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  calc g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j))
      ≤ (C₀ * (1 + ∑ i : Fin m, |z (τ i)| ^ p)) * ∏ j : Fin r, Real.exp (-h.u (z j)) := by
        rw [hexp_eq]; exact mul_le_mul_of_nonneg_right hle_C0
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    _ = C₀ * ((∏ j : Fin r, Real.exp (-h.u (z j))) +
          ∑ i : Fin m, |z (τ i)| ^ p * ∏ j : Fin r, Real.exp (-h.u (z j))) := by
        rw [mul_assoc, one_add_mul, Finset.sum_mul]

/-- Single-trace (`m = 1`) large-deviation restriction under 1D Lebesgue integrability of
`t ↦ g (fun _ ↦ t) * exp (-h.u t)`. -/
theorem tendsto_integral_compl_aSet_zero_one {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {η : ℝ} (hη : 0 < η) {g : (Fin 1 → ℝ) → ℝ}
    (hg_m : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg1_int : Integrable (fun t : ℝ ↦ g (fun _ ↦ t) * Real.exp (-h.u t)) volume)
    {F : ∀ N : ℕ, (Fin N → ℝ) → ℝ} (hF_m : ∀ N, AEStronglyMeasurable (F N) volume)
    (hF_le : ∀ N x, |F N x| ≤ symmAvg 1 N g x) :
    Tendsto (fun N : ℕ ↦
      ∫ x in (aSet β k U (minEnergy β k U).toReal η N)ᶜ, F N x
        ∂(eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop (𝓝 0) := by
  refine tendsto_integral_compl_aSet_zero h hη hg_m hg_nn (fun r τ ↦ ?_) hF_m hF_le
  classical
  let f_coord : Fin r → ℝ → ℝ := fun j t ↦
    if j = τ 0 then g (fun _ ↦ t) * Real.exp (-h.u t) else Real.exp (-h.u t)
  refine (integrable_prod_pi r (f := f_coord) fun j ↦ ?_).congr (Eventually.of_forall fun z ↦ ?_)
  · dsimp [f_coord]; split_ifs; exacts [hg1_int, integrable_exp_neg_u h]
  · dsimp [f_coord]
    have hcomp : z ∘ τ = fun _ : Fin 1 ↦ z (τ 0) := by ext i; rw [Fin.eq_zero i]; rfl
    rw [hcomp, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (τ 0))]
    simp only [↓reduceIte]
    have herase : ∏ x ∈ Finset.univ.erase (τ 0),
        (if x = τ 0 then g (fun _ ↦ z x) * Real.exp (-h.u (z x)) else Real.exp (-h.u (z x))) =
        ∏ x ∈ Finset.univ.erase (τ 0), Real.exp (-h.u (z x)) :=
      Finset.prod_congr rfl fun x hx ↦ ite_eq_right_iff.mpr fun h1 ↦
        absurd h1 (Finset.ne_of_mem_erase hx)
    rw [herase, mul_comm (g _), ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ (τ 0)),
      ← Real.exp_sum, Finset.sum_neg_distrib, mul_comm]

/-- For every `η > 0`, the `eigenvalueMeasure` mass of `(A_{N, η})ᶜ` converges to `0` as `N → ∞`. -/
theorem tendsto_eigenvalueMeasure_compl_aSet_zero {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦
      ((eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
        (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)).real
        (aSet β k U (minEnergy β k U).toReal η N)ᶜ))
      atTop (𝓝 0) := by
  have htend := tendsto_integral_compl_aSet_zero h hη (m := 0) (g := fun _ ↦ 1) measurable_const
    (fun _ ↦ zero_le_one)
    (fun r _ ↦ by
      simpa [← Real.exp_sum, Finset.sum_neg_distrib] using
        integrable_prod_pi r fun _ ↦ integrable_exp_neg_u h)
    (F := fun _ _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const)
    (fun N x ↦ by rw [symmAvg_const (Or.inr rfl), abs_one])
  simpa [setIntegral_one_eq_measureReal] using htend

end LargeDeviationRestriction

end Papers.arxiv_2405_05056
