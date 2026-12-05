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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2405_05056.ConcentrationSets
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Diagonal-Coincidence Counterexample for Large-Deviation Tail Restriction

This module formalizes a genuine-carrier counterexample (`β = 2, k = 2, m = 2`) showing that
integrability of `y ↦ g y * exp (-∑ i, h.u (y i))` on `ℝ^m` alone does not guarantee
integrability of `symmAvg m N g * eigenvalueWeight` on `(A_{N, η})ᶜ` due to diagonal coincidence
terms `ι = const` in `symmAvg`.

## Main declarations

* `erratum_expectation_restrict_diagonal_coincidence`: explicit continuous symmetric nonnegative
  `g` integrable against `exp (-(y 0)^2 - (y 1)^2)` on `ℝ^2` whose symmetrized average fails to
  be `eigenvalueWeight`-integrable on `(A_{N, 1})ᶜ` for all `N ≥ 2`.

## Source correspondence

* Proof of Lemma `lem:expectation_values_restrict` (`main.tex`,
  lines 679–684) and `thm:convergence_of_tracial_observables` (lines 507–511).

## Formalization notes

* Diagonal-coincidence integrability hypothesis for `m ≥ 2`
  (`erratum_expectation_restrict_diagonal_coincidence`); see `Papers/arxiv-2405.05056/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section DiagonalCoincidenceErrata

/-- Diagonal-coincidence counterexample for `lem:expectation_values_restrict` (`β = 2, k = 2,
m = 2`): there exist `U` satisfying `MultiTraceInteractionAssumptions 2 2 U` (`h.u z = z ^ 2`) and
a continuous symmetric nonnegative `g : (Fin 2 → ℝ) → ℝ` such that
`y ↦ g y * exp (-((y 0) ^ 2 + (y 1) ^ 2))` is Lebesgue integrable on `ℝ^2`, yet for every `N ≥ 2`
the diagonal coincidence `ι = const` in `symmAvg 2 N g` causes
`x ↦ symmAvg 2 N g x * eigenvalueWeight 2 2 U N x` to fail to be Lebesgue integrable on
`(A_{N, 1})ᶜ`. -/
theorem erratum_expectation_restrict_diagonal_coincidence :
    let U : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 0) ^ 2 + (y 1) ^ 2
    let g : (Fin 2 → ℝ) → ℝ := fun y ↦
      Real.exp (min ((y 0) ^ 4) ((y 1) ^ 4)) *
        max 0 (1 - Real.exp (max ((y 0) ^ 4) ((y 1) ^ 4)) *
          (1 + (y 0) ^ 2) * (1 + (y 1) ^ 2) * |y 0 - y 1|)
    ∃ h : MultiTraceInteractionAssumptions 2 2 U,
      (∀ z : ℝ, h.u z = z ^ 2) ∧
      Continuous g ∧ (∀ (σ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ), g (y ∘ σ) = g y) ∧
      (∀ y, 0 ≤ g y) ∧
      Integrable (fun y : Fin 2 → ℝ ↦ g y * Real.exp (-∑ i : Fin 2, h.u (y i))) volume ∧
      ∀ N : ℕ, 2 ≤ N →
        ¬ IntegrableOn (fun x : Fin N → ℝ ↦ symmAvg 2 N g x * eigenvalueWeight 2 2 U N x)
          (aSet 2 2 U (minEnergy 2 2 U).toReal 1 N)ᶜ volume := by
  intro U g
  have hU_cont : Continuous U := by dsimp [U]; fun_prop
  have hU_perm : ∀ (σ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ), U (y ∘ σ) = U y := fun σ y ↦ by
    dsimp [U]; simpa [Fin.sum_univ_two] using Equiv.sum_comp σ (fun i : Fin 2 ↦ (y i) ^ 2)
  have hU_ge : ∀ (i : Fin 2) (y : Fin 2 → ℝ), (y i) ^ 2 ≤ U y := fun i y ↦ by
    fin_cases i <;> dsimp [U] <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  let hassump : MultiTraceInteractionAssumptions 2 2 U :=
    { β_pos := by norm_num
      k_ge_two := le_rfl
      continuous_U := hU_cont
      perm_invariant := hU_perm
      u := fun z ↦ z ^ 2
      continuous_u := by fun_prop
      U_ge_u := hU_ge
      tendsto_u_sub_log := by
        rw [show max (2 : ℝ) 2 / 2 = 1 by norm_num, cocompact_eq_atBot_atTop, tendsto_sup]
        have hdom : ∀ z : ℝ, z ^ 2 / 2 - Real.log 2 ≤ z ^ 2 - 1 * Real.log (1 + z ^ 2) :=
          fun z ↦ by
            have h1 : 1 + z ^ 2 ≤ 2 * Real.exp (z ^ 2 / 2) := by
              linarith [Real.add_one_le_exp (z ^ 2 / 2)]
            have hl := Real.log_le_log (by positivity) h1
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl; linarith
        have hsq : Tendsto (fun z : ℝ ↦ z ^ 2 / 2 - Real.log 2) atTop atTop :=
          ((Filter.tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)).atTop_add
            tendsto_const_nhds
        exact ⟨Filter.tendsto_atTop_mono hdom
            ((hsq.comp tendsto_neg_atBot_atTop).congr fun z ↦ by simp),
          Filter.tendsto_atTop_mono hdom hsq⟩
      candidateSet := Set.univ
      minimizer_mem_candidateSet := fun _ _ ↦ trivial
      convex_integral_U := fun μ _ ν _ _ _ hU_int ↦ by
        have hsq_int : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            Integrable (fun z : ℝ ↦ z ^ 2) (probMix μ ν s : Measure ℝ) := by
          intro s hs
          let ρ : Measure ℝ := (probMix μ ν s : Measure ℝ)
          have hdom : Integrable (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2)
              (Measure.pi fun _ : Fin 2 ↦ ρ) :=
            (hU_int s hs).mono' (Continuous.aestronglyMeasurable (by fun_prop))
              (Eventually.of_forall fun y ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                dsimp [U]; linarith [sq_nonneg (y 1), le_abs_self ((y 0) ^ 2 + (y 1) ^ 2)])
          have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ ρ) 0
          change Integrable (fun z : ℝ ↦ z ^ 2) ρ
          rw [← hmp.map_eq]
          exact (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
            hmp.measurable.aemeasurable).mpr hdom
        have heq_int : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ∫ y : Fin 2 → ℝ, U y ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ)) =
              2 * ∫ z : ℝ, z ^ 2 ∂(probMix μ ν s : Measure ℝ) := by
          intro s hs
          let ρ : Measure ℝ := (probMix μ ν s : Measure ℝ)
          have hsq_s := hsq_int s hs
          have hi : ∀ j : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ (y j) ^ 2)
              (Measure.pi fun _ : Fin 2 ↦ ρ) := fun j ↦
            (measurePreserving_eval (fun _ : Fin 2 ↦ ρ) j).integrable_comp_of_integrable hsq_s
          have hev : ∀ j : Fin 2,
              ∫ y : Fin 2 → ℝ, (y j) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ ρ) = ∫ z : ℝ, z ^ 2 ∂ρ :=
            fun j ↦ by
              have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ ρ) j
              conv_rhs => rw [← hmp.map_eq]
              exact (integral_map hmp.measurable.aemeasurable
                (by rw [hmp.map_eq]; exact hsq_s.aestronglyMeasurable)).symm
          change ∫ y : Fin 2 → ℝ, ((y 0) ^ 2 + (y 1) ^ 2) ∂(Measure.pi fun _ : Fin 2 ↦ ρ) = _
          rw [integral_add (hi 0) (hi 1), hev 0, hev 1]; ring
        refine ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hcomb : a * s₁ + b * s₂ ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hs₁ hs₂ ha hb hab
        have hμ2 : Integrable (fun z : ℝ ↦ z ^ 2) (μ : Measure ℝ) := by
          simpa using hsq_int 0 ⟨le_rfl, zero_le_one⟩
        have hν2 : Integrable (fun z : ℝ ↦ z ^ 2) (ν : Measure ℝ) := by
          simpa using hsq_int 1 ⟨zero_le_one, le_rfl⟩
        rw [heq_int _ hcomb, heq_int _ hs₁, heq_int _ hs₂,
          integral_probMix_of_mem μ ν hcomb hμ2 hν2, integral_probMix_of_mem μ ν hs₁ hμ2 hν2,
          integral_probMix_of_mem μ ν hs₂ hμ2 hν2, show a = 1 - b by linarith]
        exact le_of_eq (by ring) }
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_nn : ∀ y : Fin 2 → ℝ, 0 ≤ g y := fun y ↦
    mul_nonneg (Real.exp_pos _).le (le_max_left 0 _)
  have hg_symm : ∀ (σ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ), g (y ∘ σ) = g y := fun σ y ↦ by
    dsimp [g]
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0 <;>
      rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · simp [h0, h1]
    · simp [h0, h1, min_comm, max_comm, abs_sub_comm, mul_assoc, mul_left_comm]
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  have hg_int : Integrable (fun y : Fin 2 → ℝ ↦ g y * Real.exp (-((y 0) ^ 2 + (y 1) ^ 2)))
      volume := by
    let G_prod : ℝ × ℝ → ℝ := fun p ↦ g ![p.1, p.2] * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))
    have hG_cont : Continuous G_prod := by
      refine (hg_cont.comp ?_).mul (Real.continuous_exp.comp (by fun_prop))
      exact continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    have hG_nn : ∀ p : ℝ × ℝ, 0 ≤ G_prod p := fun p ↦
      mul_nonneg (hg_nn _) (Real.exp_pos _).le
    have hL_lt : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (G_prod p) ∂(volume.prod volume) < ⊤ := by
      rw [lintegral_prod _ hG_cont.measurable.ennreal_ofReal.aemeasurable]
      have hslice : ∀ a : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal (G_prod (a, b)) ∂volume ≤
          ENNReal.ofReal (2 * (1 + a ^ 2)⁻¹) := fun a ↦ by
        let δ : ℝ := (Real.exp (a ^ 4) * (1 + a ^ 2))⁻¹
        have hδ_pos : 0 < δ := by positivity
        have hpt_b : ∀ b : ℝ, ENNReal.ofReal (G_prod (a, b)) ≤
            (Set.Icc (a - δ) (a + δ)).indicator
              (fun _ ↦ ENNReal.ofReal (Real.exp (a ^ 4))) b := fun b ↦ by
          by_cases hb : b ∈ Set.Icc (a - δ) (a + δ)
          · rw [Set.indicator_of_mem hb]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp [G_prod, g]
            have h1 : Real.exp (min (a ^ 4) (b ^ 4)) ≤ Real.exp (a ^ 4) :=
              Real.exp_le_exp.mpr (min_le_left _ _)
            have h2 : max 0 (1 - Real.exp (max (a ^ 4) (b ^ 4)) *
                (1 + a ^ 2) * (1 + b ^ 2) * |a - b|) ≤ 1 :=
              max_le zero_le_one (sub_le_self _ (by positivity))
            have h3 : Real.exp (-(a ^ 2 + b ^ 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg a, sq_nonneg b])
            calc Real.exp (min (a ^ 4) (b ^ 4)) *
                  max 0 (1 - Real.exp (max (a ^ 4) (b ^ 4)) *
                    (1 + a ^ 2) * (1 + b ^ 2) * |a - b|) *
                  Real.exp (-(a ^ 2 + b ^ 2))
                ≤ Real.exp (a ^ 4) * 1 * 1 :=
                  mul_le_mul (mul_le_mul h1 h2 (le_max_left 0 _) (Real.exp_pos _).le) h3
                    (Real.exp_pos _).le (by positivity)
              _ = Real.exp (a ^ 4) := by ring
          · rw [Set.indicator_of_notMem hb]
            have hab_gt : δ < |a - b| := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
              rw [lt_abs]
              rcases hb with hlt | hgt
              · exact Or.inl (by linarith)
              · exact Or.inr (by linarith)
            have hprod_gt : 1 < Real.exp (max (a ^ 4) (b ^ 4)) *
                (1 + a ^ 2) * (1 + b ^ 2) * |a - b| := by
              have h1 : Real.exp (a ^ 4) * (1 + a ^ 2) * 1 ≤
                  Real.exp (max (a ^ 4) (b ^ 4)) * (1 + a ^ 2) * (1 + b ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (le_max_left _ _)) (by positivity))
                  (by linarith [sq_nonneg b]) zero_le_one (by positivity)
              calc (1 : ℝ) = (Real.exp (a ^ 4) * (1 + a ^ 2) * 1) * δ := by
                    dsimp [δ]; rw [mul_one, mul_inv_cancel₀ (by positivity)]
                _ < _ := mul_lt_mul_of_pos_of_nonneg h1 hab_gt (by positivity) (by positivity)
            have hmax0 : max (0 : ℝ) (1 - Real.exp (max (a ^ 4) (b ^ 4)) *
                (1 + a ^ 2) * (1 + b ^ 2) * |a - b|) = 0 :=
              max_eq_left (by linarith)
            simp [G_prod, g, hmax0]
        refine (lintegral_mono hpt_b).trans ?_
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
          show a + δ - (a - δ) = 2 * δ by ring,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact le_of_eq (congrArg ENNReal.ofReal (by
          dsimp [δ]; field_simp [(Real.exp_pos (a ^ 4)).ne', show 1 + a ^ 2 ≠ 0 by positivity]))
      refine (lintegral_mono hslice).trans_lt ?_
      exact (lintegral_congr fun a : ℝ ↦ (Real.eNorm_of_nonneg (by positivity :
        0 ≤ 2 * (1 + a ^ 2)⁻¹)).symm).trans_lt
        (integrable_inv_one_add_sq.const_mul 2).hasFiniteIntegral
    have hprod_int : Integrable G_prod (volume.prod volume) :=
      ⟨hG_cont.aestronglyMeasurable,
        (lintegral_congr fun p ↦ Real.eNorm_of_nonneg (hG_nn p)).trans_lt hL_lt⟩
    have hmp := measurePreserving_finTwoArrow (volume : Measure ℝ)
    refine (hmp.integrable_comp_of_integrable hprod_int).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp [G_prod, Function.comp_def]
    congr 2; ext i; fin_cases i <;> rfl
  refine ⟨hassump, fun _ ↦ rfl, hg_cont, hg_symm, hg_nn, ?_, fun N hN2 hint_on ↦ ?_⟩
  · simpa [Fin.sum_univ_two] using hg_int
  · let A := aSet 2 2 U (minEnergy 2 2 U).toReal 1 N
    obtain ⟨R₀, hR₀⟩ := (isCompact_aSet hassump _ 1 N).isBounded.subset_closedBall 0
    let c_N : ℝ := ((N : ℝ) ^ 2)⁻¹ * (1 / 2 : ℝ) ^ (N ^ 2) * (1 / 2 : ℝ) ^ (N - 1)
    have hc_pos : 0 < c_N := by positivity
    let L_tot : ℝ≥0∞ := ∫⁻ x in Aᶜ,
      ENNReal.ofReal (symmAvg 2 N g x * eigenvalueWeight 2 2 U N x) ∂volume
    have hL_fin : L_tot < ⊤ := by
      refine (lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans_lt
        hint_on.hasFiniteIntegral
      exact (Real.eNorm_of_nonneg (mul_nonneg (symmAvg_nonneg hg_nn x)
        (eigenvalueWeight_nonneg 2 2 U N x))).symm
    let M : ℝ := max (R₀ + 1) (4 * (N : ℝ) + 4 + (L_tot.toReal / c_N + 1))
    have hMR : R₀ + 1 ≤ M := le_max_left _ _
    have hMK : 4 * (N : ℝ) + 4 + (L_tot.toReal / c_N + 1) ≤ M := le_max_right _ _
    have hNN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hL_nn : 0 ≤ L_tot.toReal / c_N := div_nonneg ENNReal.toReal_nonneg hc_pos.le
    have hM4 : 4 ≤ M := by linarith
    let a_pt : Fin N → ℝ := fun i ↦ if (i : ℕ) = 0 then M else (i : ℝ)
    let b_pt : Fin N → ℝ := fun i ↦ if (i : ℕ) = 0 then M + 1 else (i : ℝ) + 1 / 2
    have hB_sub : Set.Icc a_pt b_pt ⊆ Aᶜ := fun x hx hxA ↦ by
      have hnorm : |x ⟨0, by omega⟩| ≤ R₀ := by
        have := mem_closedBall_zero_iff.mp (hR₀ hxA)
        exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm x ⟨0, by omega⟩).trans this
      have hx0_ge : M ≤ x ⟨0, by omega⟩ := by simpa [a_pt] using hx.1 ⟨0, by omega⟩
      linarith [le_abs_self (x ⟨0, by omega⟩)]
    have hvol_B : volume (Set.Icc a_pt b_pt) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (N - 1)) := by
      rcases N with _ | N'
      · omega
      · rw [Real.volume_Icc_pi, Fin.prod_univ_succ]
        have h0 : b_pt 0 - a_pt 0 = 1 := by simp [a_pt, b_pt]
        have hsucc : ∀ j : Fin N', b_pt j.succ - a_pt j.succ = 1 / 2 := fun j ↦ by
          simp [a_pt, b_pt]
        simp_rw [h0, hsucc, ENNReal.ofReal_one, one_mul, Finset.prod_const, Finset.card_fin,
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), Nat.add_sub_cancel]
    have hpt_B : ∀ x ∈ Set.Icc a_pt b_pt,
        ((N : ℝ) ^ 2)⁻¹ * (1 / 2 : ℝ) ^ (N ^ 2) *
          Real.exp (M ^ 4 - 2 * (N : ℝ) ^ 2 * (M + 1) ^ 2) ≤
          symmAvg 2 N g x * eigenvalueWeight 2 2 U N x := fun x hx ↦ by
      have hg_ge : ((N : ℝ) ^ 2)⁻¹ * Real.exp (M ^ 4) ≤ symmAvg 2 N g x := by
        rw [symmAvg_apply]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        let ι₀ : Fin 2 → Fin N := fun _ ↦ ⟨0, by omega⟩
        calc Real.exp (M ^ 4) ≤ g (x ∘ ι₀) := by
              have hx0 : M ≤ x ⟨0, by omega⟩ := by simpa [a_pt] using hx.1 ⟨0, by omega⟩
              have hg0 : g (x ∘ ι₀) = Real.exp ((x ⟨0, by omega⟩) ^ 4) := by simp [g, ι₀]
              rw [hg0]; exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) hx0 4)
          _ ≤ ∑ ι : Fin 2 → Fin N, g (x ∘ ι) :=
              Finset.single_le_sum (fun ι _ ↦ hg_nn (x ∘ ι)) (Finset.mem_univ ι₀)
      have hx_coord : ∀ i : Fin N, 0 ≤ x i ∧ x i ≤ M + 1 := fun i ↦ by
        have h1 := hx.1 i; have h2 := hx.2 i
        dsimp [a_pt, b_pt] at h1 h2
        split_ifs at h1 h2 with hi0
        · exact ⟨by linarith, h2⟩
        · have hi_le : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt.le
          have hi_nn : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
          exact ⟨by linarith, by linarith⟩
      have hU_le : symmAvg 2 N U x ≤ 2 * (M + 1) ^ 2 := by
        have hN2_pos : 0 < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
        rw [symmAvg_apply]
        calc ((N : ℝ) ^ 2)⁻¹ * ∑ ι : Fin 2 → Fin N, U (x ∘ ι)
            ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _ : Fin 2 → Fin N, (2 * (M + 1) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ι _ ↦ ?_) (by positivity)
              dsimp [U]
              nlinarith [(hx_coord (ι 0)).1, (hx_coord (ι 0)).2,
                (hx_coord (ι 1)).1, (hx_coord (ι 1)).2]
          _ = 2 * (M + 1) ^ 2 := by
              simp [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN2_pos.ne']
      have hsep : ∀ (i j : Fin N), i ≠ j → 1 / 2 ≤ |x i - x j| := by
        intro i j hij
        wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
        · rw [abs_sub_comm]; exact this j i hij.symm (by omega)
        have hi1 := hx.1 i; have hi2 := hx.2 i; have hj1 := hx.1 j; have hj2 := hx.2 j
        dsimp [a_pt, b_pt] at hi1 hi2 hj1 hj2
        by_cases hi0 : (i : ℕ) = 0
        · have hj0 : (j : ℕ) ≠ 0 := by omega
          simp only [hi0, ↓reduceIte, hj0] at hi1 hj2
          have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt.le
          exact (by linarith : 1 / 2 ≤ x i - x j).trans (le_abs_self _)
        · have hj0 : (j : ℕ) ≠ 0 := by omega
          simp only [hi0, hj0, ↓reduceIte] at hi2 hj1
          have hij_c : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
          rw [abs_sub_comm]; exact (by linarith : 1 / 2 ≤ x j - x i).trans (le_abs_self _)
      have hw_ge : Real.exp (-2 * (N : ℝ) ^ 2 * (M + 1) ^ 2) * (1 / 2 : ℝ) ^ (N ^ 2) ≤
          eigenvalueWeight 2 2 U N x := by
        rw [eigenvalueWeight_apply]
        refine mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) ?_ (by positivity)
          (Real.exp_pos _).le
        let S := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)
        have hScard : S.card ≤ N ^ 2 :=
          S.card_le_univ.trans_eq (by simp [sq])
        calc (1 / 2 : ℝ) ^ (N ^ 2) ≤ (1 / 2 : ℝ) ^ S.card :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hScard
          _ = ∏ _ ∈ S, (1 / 2 : ℝ) := by simp
          _ ≤ ∏ p ∈ S, |x p.1 - x p.2| ^ ((2 : ℝ) / 2) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun p hp ↦ by
                rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
                exact hsep p.1 p.2 (Finset.mem_filter.mp hp).2
      calc ((N : ℝ) ^ 2)⁻¹ * (1 / 2 : ℝ) ^ (N ^ 2) *
            Real.exp (M ^ 4 - 2 * (N : ℝ) ^ 2 * (M + 1) ^ 2)
          = (((N : ℝ) ^ 2)⁻¹ * Real.exp (M ^ 4)) *
              (Real.exp (-2 * (N : ℝ) ^ 2 * (M + 1) ^ 2) * (1 / 2 : ℝ) ^ (N ^ 2)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ symmAvg 2 N g x * eigenvalueWeight 2 2 U N x :=
            mul_le_mul hg_ge hw_ge (by positivity) (symmAvg_nonneg hg_nn x)
    have hL_ge : ENNReal.ofReal (c_N * Real.exp (M ^ 4 - 2 * (N : ℝ) ^ 2 * (M + 1) ^ 2)) ≤
        L_tot := by
      have hconst_le := setLIntegral_mono' (μ := volume) measurableSet_Icc fun x hx ↦
        ENNReal.ofReal_le_ofReal (hpt_B x hx)
      rw [setLIntegral_const, hvol_B, ← ENNReal.ofReal_mul (by positivity)] at hconst_le
      refine (le_of_eq (congrArg ENNReal.ofReal (by dsimp [c_N]; ring))).trans
        (hconst_le.trans (lintegral_mono' (Measure.restrict_mono hB_sub le_rfl) fun _ ↦ le_rfl))
    have hreal_le := ENNReal.toReal_mono hL_fin.ne hL_ge
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal_le
    have h4N : 4 * (N : ℝ) ≤ M := by linarith
    have hsq_N : 16 * (N : ℝ) ^ 2 ≤ M ^ 2 := by nlinarith
    have hM1_sq : (M + 1) ^ 2 ≤ 4 * M ^ 2 := by nlinarith
    have hexp_arg : L_tot.toReal / c_N + 1 ≤ M ^ 4 - 2 * (N : ℝ) ^ 2 * (M + 1) ^ 2 := by
      have h1 : 2 * (N : ℝ) ^ 2 * (M + 1) ^ 2 ≤ (1 / 2) * M ^ 4 := by
        nlinarith [sq_nonneg M, sq_nonneg (N : ℝ)]
      have h2 : M ≤ (1 / 2) * M ^ 4 := by nlinarith [sq_nonneg M]
      linarith
    have hexp_gt : L_tot.toReal / c_N + 1 ≤ Real.exp (M ^ 4 - 2 * (N : ℝ) ^ 2 * (M + 1) ^ 2) :=
      (by linarith [Real.add_one_le_exp (L_tot.toReal / c_N + 1)] :
        L_tot.toReal / c_N + 1 ≤ Real.exp (L_tot.toReal / c_N + 1)).trans
        (Real.exp_le_exp.mpr hexp_arg)
    have hmul_c := mul_le_mul_of_nonneg_left hexp_gt hc_pos.le
    rw [mul_add, mul_div_cancel₀ _ hc_pos.ne', mul_one] at hmul_c
    linarith

end DiagonalCoincidenceErrata

end Papers.arxiv_2405_05056
