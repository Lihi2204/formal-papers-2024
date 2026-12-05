module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.SemigroupInequalities

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Variance

/-!
# Abstract Rothaus Linearization and `SoftMixtureSMCAssumptions` Helpers

Formalizes the abstract Rothaus linearization (`LSI → Poincaré`, `poincare_of_generator_lsi`)
for core-based reversible Markov semigroups (`S.InCore`), together with the probability-measure
and Markov-kernel lemmas for `SoftMixtureSMCAssumptions` (`isProbabilityMeasure_μ`,
`isMarkovKernel_kernelAt`) in Lee & Santana-Gijzen (`arXiv:2405.19553v1`).

## Main declarations

- `Papers.arxiv_2405_19553.SoftMixtureSMCAssumptions.isProbabilityMeasure_μ`,
  `Papers.arxiv_2405_19553.SoftMixtureSMCAssumptions.isMarkovKernel_kernelAt`: mixture
  probability measure and mutation Markov kernel properties.
- `Papers.arxiv_2405_19553.poincare_of_generator_lsi`: Poincaré inequality derived from a
  log-Sobolev inequality on the semigroup core `S.InCore`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2405_19553

section AssumptionsHelpers

/-- Every level mixture measure `A.μ k` is a probability measure. -/
lemma SoftMixtureSMCAssumptions.isProbabilityMeasure_μ {E : Type*} [MeasurableSpace E]
    {steps : ℕ} (A : SoftMixtureSMCAssumptions (E := E) steps) (k : Fin (steps + 1)) :
    IsProbabilityMeasure (A.μ k) := by
  have := A.ν_prob k
  rw [A.μ_def k]
  exact isProbabilityMeasure_mixtureMeasure (fun i ↦ (A.w_pos k i).le) (A.w_sum_one k) (A.ν k)

/-- Every mutation kernel `A.kernelAt t k` at nonnegative mixing time `t k ≥ 0` is a Markov
kernel. -/
lemma SoftMixtureSMCAssumptions.isMarkovKernel_kernelAt {E : Type*} [MeasurableSpace E]
    {steps : ℕ} (A : SoftMixtureSMCAssumptions (E := E) steps) {t : Fin (steps + 1) → ℝ}
    (ht : ∀ k, 0 ≤ t k) (k : Fin (steps + 1)) :
    IsMarkovKernel (A.kernelAt t k) := by
  rw [A.kernelAt_def t]
  exact (A.S k).isMarkovKernel (ht k)

end AssumptionsHelpers

section AbstractRothaus

private lemma scalar_taylor_one_add_sq_mul_log {r : ℝ} (hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |(1 + r) ^ 2 * Real.log ((1 + r) ^ 2) - (2 * r + 3 * r ^ 2)| ≤ (4 / 3 : ℝ) * |r| ^ 3 := by
  let D : ℝ → ℝ := fun u ↦ (1 + u) ^ 2 * Real.log ((1 + u) ^ 2) - (2 * u + 3 * u ^ 2)
  let D' : ℝ → ℝ := fun u ↦ 4 * (1 + u) * Real.log (1 + u) - 4 * u
  let D'' : ℝ → ℝ := fun u ↦ 4 * Real.log (1 + u)
  have hD_eq : ∀ u : ℝ, 0 < 1 + u →
      D u = 2 * (1 + u) ^ 2 * Real.log (1 + u) - (2 * u + 3 * u ^ 2) := fun u hu ↦ by
    dsimp only [D]
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  have hD_deriv : ∀ {u : ℝ}, 0 < 1 + u → HasDerivAt D (D' u) u := fun {u} hu ↦ by
    have hloc : D =ᶠ[𝓝 u] fun v ↦
        2 * (1 + v) ^ 2 * Real.log (1 + v) - (2 * v + 3 * v ^ 2) := by
      filter_upwards
        [(continuous_const.add continuous_id).isOpen_preimage _ isOpen_Ioi |>.mem_nhds hu]
        with v hv
      exact hD_eq v hv
    have hd1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add (1 : ℝ)
    have hd_sq : HasDerivAt (fun v : ℝ ↦ 2 * (1 + v) ^ 2) (4 * (1 + u)) u :=
      ((hd1.pow 2).const_mul 2).congr_deriv (by ring)
    have hd_log : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) ((1 + u)⁻¹) u := by
      simpa [one_div] using hd1.log hu.ne'
    have hd_poly : HasDerivAt (fun v : ℝ ↦ 2 * v + 3 * v ^ 2) (2 + 6 * u) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun v : ℝ ↦ 3 * v ^ 2) (6 * u) u :=
        (((hasDerivAt_id u).pow 2).const_mul (3 : ℝ)).congr_deriv (by simp only [id_eq]; ring)
      exact h1.add h2
    refine (((hd_sq.mul hd_log).sub hd_poly).congr_of_eventuallyEq hloc).congr_deriv ?_
    dsimp only [D']
    field_simp [hu.ne']
    ring
  have hD'_deriv : ∀ {u : ℝ}, 0 < 1 + u → HasDerivAt D' (D'' u) u := fun {u} hu ↦ by
    have hd1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add 1
    have hd_lin : HasDerivAt (fun v : ℝ ↦ 4 * (1 + v)) 4 u := by
      simpa using hd1.const_mul 4
    have hd_log : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) ((1 + u)⁻¹) u := by
      simpa [one_div] using hd1.log hu.ne'
    have hd_4u : HasDerivAt (fun v : ℝ ↦ 4 * v) 4 u := by
      simpa using (hasDerivAt_id u).const_mul 4
    refine ((hd_lin.mul hd_log).sub hd_4u).congr_deriv ?_
    dsimp only [D'']; field_simp [hu.ne']; ring
  have hmono_Icc : ∀ {a b : ℝ} {f f' : ℝ → ℝ},
      (∀ u ∈ Icc a b, HasDerivAt f (f' u) u) → (∀ u ∈ Icc a b, 0 ≤ f' u) →
      MonotoneOn f (Icc a b) := fun {a b f f'} hd hnn ↦
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ hnn u (interior_subset hu))
  have hanti_Icc : ∀ {a b : ℝ} {f f' : ℝ → ℝ},
      (∀ u ∈ Icc a b, HasDerivAt f (f' u) u) → (∀ u ∈ Icc a b, f' u ≤ 0) →
      AntitoneOn f (Icc a b) := fun {a b f f'} hd hnp ↦
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ hnp u (interior_subset hu))
  rcases le_total 0 r with hr0 | hr0
  · have hD''_nn : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ D'' u := fun u hu ↦
      mul_nonneg zero_le_four (Real.log_nonneg (by linarith [hu.1]))
    have hD''_le : ∀ u ∈ Icc (0 : ℝ) (1 / 2), D'' u ≤ 8 * u := fun u hu ↦ by
      have hlog := Real.log_le_sub_one_of_pos (by linarith [hu.1] : 0 < 1 + u)
      dsimp only [D'']; linarith [hu.1]
    have hD'_nn : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ D' u := fun u hu ↦ by
      have hm := hmono_Icc (fun v hv ↦ hD'_deriv (by linarith [hv.1])) hD''_nn
      simpa [D'] using hm (left_mem_Icc.mpr (by norm_num)) hu hu.1
    have hD_nn : 0 ≤ D r := by
      have hm := hmono_Icc (fun v hv ↦ hD_deriv (by linarith [hv.1])) hD'_nn
      simpa [D] using hm (left_mem_Icc.mpr (by norm_num)) ⟨hr0, hr.2⟩ hr0
    let G' : ℝ → ℝ := fun u ↦ 4 * u ^ 2 - D' u
    let G : ℝ → ℝ := fun u ↦ (4 / 3) * u ^ 3 - D u
    have hG'_deriv : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt G' (8 * u - D'' u) u := fun u hu ↦
      ((((hasDerivAt_id u).pow 2).const_mul 4).congr_deriv (by simp only [id_eq]; ring)).sub
        (hD'_deriv (by linarith [hu.1]))
    have hG_deriv : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt G (G' u) u := fun u hu ↦
      ((((hasDerivAt_id u).pow 3).const_mul (4 / 3)).congr_deriv
        (by simp only [id_eq]; ring)).sub (hD_deriv (by linarith [hu.1]))
    have hG'_nn : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ G' u := fun u hu ↦ by
      have hm := hmono_Icc hG'_deriv (fun v hv ↦ by linarith [hD''_le v hv])
      simpa [G', D'] using hm (left_mem_Icc.mpr (by norm_num)) hu hu.1
    have hG_nn : 0 ≤ G r := by
      have hm := hmono_Icc hG_deriv hG'_nn
      simpa [G, D] using hm (left_mem_Icc.mpr (by norm_num)) ⟨hr0, hr.2⟩ hr0
    change |D r| ≤ (4 / 3 : ℝ) * |r| ^ 3
    rw [abs_of_nonneg hD_nn, abs_of_nonneg hr0]
    dsimp only [G] at hG_nn; linarith
  · have hD''_np : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, D'' u ≤ 0 := fun u hu ↦
      mul_nonpos_of_nonneg_of_nonpos zero_le_four
        (Real.log_nonpos (by linarith [hu.1]) (by linarith [hu.2]))
    have hD''_ge : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, 8 * u ≤ D'' u := fun u hu ↦ by
      have hu_pos : 0 < 1 + u := by linarith [hu.1]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at hlog
      have hbound : (1 + u)⁻¹ - 1 ≤ -2 * u := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hu_pos]
        nlinarith [hu.1, hu.2]
      dsimp only [D'']; linarith
    have hD'_nn : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, 0 ≤ D' u := fun u hu ↦ by
      have ha := hanti_Icc (fun v hv ↦ hD'_deriv (by linarith [hv.1])) hD''_np
      simpa [D'] using ha hu (right_mem_Icc.mpr (by norm_num)) hu.2
    have hD_np : D r ≤ 0 := by
      have hm := hmono_Icc (fun v hv ↦ hD_deriv (by linarith [hv.1])) hD'_nn
      simpa [D] using hm ⟨hr.1, hr0⟩ (right_mem_Icc.mpr (by norm_num)) hr0
    let H' : ℝ → ℝ := fun u ↦ D' u - 4 * u ^ 2
    let H : ℝ → ℝ := fun u ↦ D u - (4 / 3) * u ^ 3
    have hH'_deriv : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, HasDerivAt H' (D'' u - 8 * u) u := fun u hu ↦
      (hD'_deriv (by linarith [hu.1])).sub
        ((((hasDerivAt_id u).pow 2).const_mul 4).congr_deriv (by simp only [id_eq]; ring))
    have hH_deriv : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, HasDerivAt H (H' u) u := fun u hu ↦
      (hD_deriv (by linarith [hu.1])).sub
        ((((hasDerivAt_id u).pow 3).const_mul (4 / 3)).congr_deriv
          (by simp only [id_eq]; ring))
    have hH'_np : ∀ u ∈ Icc (-1 / 2 : ℝ) 0, H' u ≤ 0 := fun u hu ↦ by
      have hm := hmono_Icc hH'_deriv (fun v hv ↦ by linarith [hD''_ge v hv])
      simpa [H', D'] using hm hu (right_mem_Icc.mpr (by norm_num)) hu.2
    have hH_nn : 0 ≤ H r := by
      have ha := hanti_Icc hH_deriv hH'_np
      simpa [H, D] using ha ⟨hr.1, hr0⟩ (right_mem_Icc.mpr (by norm_num)) hr0
    change |D r| ≤ (4 / 3 : ℝ) * |r| ^ 3
    rw [abs_of_nonpos hD_np, abs_of_nonpos hr0, show (-r) ^ 3 = -r ^ 3 by ring]
    dsimp only [H] at hH_nn; linarith

/-- **Abstract Rothaus Linearization (`LSI → Poincaré` for Reversible Markov Semigroups)**:
for any probability measure `ν` and reversible Markov semigroup `S` on `(E, ν)` satisfying the
log-Sobolev inequality `Ent_ν(g²) ≤ 2 C* (-⟨g, S.L g⟩_ν)` on nonnegative core observables `g`,
the Poincaré inequality `Var_ν(f) ≤ C* (-⟨f, S.L f⟩_ν)` holds for every core observable `f`. -/
theorem poincare_of_generator_lsi {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] (S : ReversibleMarkovSemigroup ν) {Cstar : ℝ}
    (hlsi : ∀ {g : E → ℝ}, S.InCore g → (∀ x, 0 ≤ g x) →
      ν.entropy (fun x ↦ g x ^ 2) ≤ 2 * Cstar * (-∫ x, g x * S.L g x ∂ν))
    {f : E → ℝ} (hf : S.InCore f) :
    variance f ν ≤ Cstar * (-∫ x, f x * S.L f x ∂ν) := by
  have hf_bm := S.core_bm hf
  obtain ⟨M0, hM0⟩ := hf_bm.exists_abs_le
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM : ∀ x, |f x| ≤ M := fun x ↦ (hM0 x).trans (le_max_left _ _)
  let m : ℝ := ∫ y, f y ∂ν
  let h : E → ℝ := fun x ↦ f x - m
  have hh_core : S.InCore h := S.core_sub hf (S.core_const m)
  have hh_bm : IsBoundedMeasurable h := S.core_bm hh_core
  have hh_mean : ∫ x, h x ∂ν = 0 := by
    rw [integral_sub hf_bm.integrable_finite (integrable_const m), integral_const, probReal_univ,
      one_smul]
    dsimp only [m]; ring
  have hm_le : |m| ≤ M := by
    calc |m| ≤ ∫ y, |f y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂ν := integral_mono hf_bm.integrable_finite.abs (integrable_const M) hM
      _ = M := by simp
  have hh_bdd : ∀ x, |h x| ≤ 2 * M := fun x ↦
    (abs_sub (f x) m).trans (by linarith [hM x, hm_le])
  let V : ℝ := variance f ν
  have hV_nn : 0 ≤ V := variance_nonneg f ν
  have hV_eq : ∫ x, h x ^ 2 ∂ν = V := by
    dsimp only [V, h, m]; exact (variance_eq_integral hf_bm.measurable.aemeasurable).symm
  have hLh_eq : ∀ x, S.L h x = S.L f x := fun x ↦ by
    change S.L (f - fun _ ↦ m) x = S.L f x
    rw [S.L_sub hf (S.core_const m) x, S.L_const m x, sub_zero]
  have hint_Lf0 : ∫ x, S.L f x ∂ν = 0 := S.integral_L_eq_zero hf
  have hdir_h : ∫ x, h x * S.L h x ∂ν = ∫ x, f x * S.L f x ∂ν := by
    have hpt : (fun x ↦ h x * S.L h x) = fun x ↦ f x * S.L f x - m * S.L f x := by
      ext x; rw [hLh_eq x]; dsimp only [h]; ring
    have hi1 : Integrable (fun x ↦ f x * S.L f x) ν :=
      (S.L_integrable hf).bdd_mul hf_bm.measurable.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
    have hi2 : Integrable (fun x ↦ m * S.L f x) ν := (S.L_integrable hf).const_mul m
    rw [hpt, integral_sub hi1 hi2, integral_const_mul, hint_Lf0, mul_zero, sub_zero]
  let ε₀ : ℝ := 1 / (4 * M + 1)
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hstep : ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2 ≤ Cstar * (-∫ x, f x * S.L f x ∂ν) := by
    intro ε hε0 hε1
    let g : E → ℝ := fun x ↦ 1 + ε * h x
    have hg_core : S.InCore g := S.core_add (S.core_const 1) (S.core_smul ε hh_core)
    have hg_bm : IsBoundedMeasurable g := S.core_bm hg_core
    have hg_eps_bdd : ∀ x, |ε * h x| ≤ 1 / 2 := fun x ↦ by
      rw [abs_mul, abs_of_pos hε0]
      calc ε * |h x| ≤ (1 / (4 * M + 1)) * (2 * M) :=
            mul_le_mul hε1 (hh_bdd x) (abs_nonneg _) hε₀.le
        _ ≤ 1 / 2 := by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
      have := (abs_le.mp (hg_eps_bdd x)).1; dsimp only [g]; linarith
    have hLg : ∀ x, S.L g x = ε * S.L h x := fun x ↦ by
      change S.L ((fun _ ↦ (1 : ℝ)) + (fun y ↦ ε * h y)) x = ε * S.L h x
      rw [S.L_add (S.core_const 1) (S.core_smul ε hh_core) x, S.L_const 1 x, zero_add,
        S.L_smul ε hh_core x]
    have hdir_g : ∫ x, g x * S.L g x ∂ν = ε ^ 2 * ∫ x, f x * S.L f x ∂ν := by
      have hpt : (fun x ↦ g x * S.L g x) =
          fun x ↦ ε * S.L f x + ε ^ 2 * (h x * S.L h x) := by
        ext x; rw [hLg x, hLh_eq x]; dsimp only [g]; ring
      have hi1 : Integrable (fun x ↦ ε * S.L f x) ν := (S.L_integrable hf).const_mul ε
      have hi2 : Integrable (fun x ↦ ε ^ 2 * (h x * S.L h x)) ν :=
        ((S.L_integrable hh_core).bdd_mul hh_bm.measurable.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hh_bdd x)).const_mul (ε ^ 2)
      rw [hpt, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        hint_Lf0, mul_zero, zero_add, hdir_h]
    have hlsi_g := hlsi hg_core hg_nn
    rw [hdir_g] at hlsi_g
    have hg2_mean : ∫ x, g x ^ 2 ∂ν = 1 + ε ^ 2 * V := by
      have hexp : (fun x ↦ g x ^ 2) = fun x ↦ (1 + (2 * ε) * h x) + ε ^ 2 * h x ^ 2 := by
        ext x; dsimp only [g]; ring
      have hi1a : Integrable (fun x ↦ (2 * ε) * h x) ν :=
        (hh_bm.const_mul (2 * ε)).integrable_finite
      have hi1 : Integrable (fun x ↦ 1 + (2 * ε) * h x) ν := (integrable_const 1).add hi1a
      have hi2 : Integrable (fun x ↦ ε ^ 2 * h x ^ 2) ν :=
        ((hh_bm.pow 2).const_mul (ε ^ 2)).integrable_finite
      rw [hexp, integral_add hi1 hi2, integral_add (integrable_const 1) hi1a, integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_const_mul, hh_mean, hV_eq]
      ring
    have hg2log_int : Integrable (fun x ↦ g x ^ 2 * Real.log (g x ^ 2)) ν := by
      have hcont : Continuous (fun r : ℝ ↦ r * Real.log r) := Real.continuous_mul_log
      obtain ⟨Mg, hMg⟩ := (hg_bm.pow 2).exists_abs_le
      obtain ⟨r0, _, hr0⟩ := isCompact_Icc.exists_isMaxOn
        ⟨0, le_rfl, le_max_right Mg 0⟩ hcont.continuousOn.norm
      exact IsBoundedMeasurable.integrable_finite
        ⟨hcont.measurable.comp (hg_bm.pow 2).measurable, ‖r0 * Real.log r0‖, fun x ↦ by
          simpa [Real.norm_eq_abs] using
            hr0 ⟨sq_nonneg _, (le_abs_self _).trans ((hMg x).trans (le_max_left _ _))⟩⟩
    have hent_lb : 2 * ε ^ 2 * V - (32 / 3) * M ^ 3 * ε ^ 3 - ε ^ 4 * V ^ 2 ≤
        ν.entropy (fun x ↦ g x ^ 2) := by
      have htaylor : ∀ x, (2 * (ε * h x) + 3 * (ε * h x) ^ 2) - (32 / 3) * M ^ 3 * ε ^ 3 ≤
          g x ^ 2 * Real.log (g x ^ 2) := fun x ↦ by
        obtain ⟨h1, h2⟩ := abs_le.mp (hg_eps_bdd x)
        have hmem_eps : ε * h x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
        have h1' := (abs_le.mp (scalar_taylor_one_add_sq_mul_log hmem_eps)).1
        have hcube : |ε * h x| ^ 3 ≤ (2 * M * ε) ^ 3 := by
          rw [abs_mul, abs_of_pos hε0]
          exact pow_le_pow_left₀ (by positivity)
            ((mul_le_mul_of_nonneg_left (hh_bdd x) hε0.le).trans_eq (by ring)) 3
        have hcube' : (32 / 3 : ℝ) * M ^ 3 * ε ^ 3 = (4 / 3) * (2 * M * ε) ^ 3 := by ring
        dsimp only [g]; linarith
      have hlin_eq : (fun x ↦ (2 * (ε * h x) + 3 * (ε * h x) ^ 2) - (32 / 3) * M ^ 3 * ε ^ 3) =
          fun x ↦ ((2 * ε) * h x + (3 * ε ^ 2) * h x ^ 2) - (32 / 3) * M ^ 3 * ε ^ 3 := by
        ext x; ring
      have hlin1a : Integrable (fun x ↦ (2 * ε) * h x) ν :=
        (hh_bm.const_mul (2 * ε)).integrable_finite
      have hlin1b : Integrable (fun x ↦ (3 * ε ^ 2) * h x ^ 2) ν :=
        ((hh_bm.pow 2).const_mul (3 * ε ^ 2)).integrable_finite
      have hlin1 : Integrable (fun x ↦ (2 * ε) * h x + (3 * ε ^ 2) * h x ^ 2) ν :=
        hlin1a.add hlin1b
      have hlin_int : Integrable (fun x ↦
          (2 * (ε * h x) + 3 * (ε * h x) ^ 2) - (32 / 3) * M ^ 3 * ε ^ 3) ν := by
        rw [hlin_eq]; exact hlin1.sub (integrable_const _)
      have hint_lb : 3 * ε ^ 2 * V - (32 / 3) * M ^ 3 * ε ^ 3 ≤
          ∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂ν := by
        have hmono := integral_mono hlin_int hg2log_int htaylor
        have hlhs : ∫ x, ((2 * (ε * h x) + 3 * (ε * h x) ^ 2) - (32 / 3) * M ^ 3 * ε ^ 3) ∂ν =
            3 * ε ^ 2 * V - (32 / 3) * M ^ 3 * ε ^ 3 := by
          rw [hlin_eq, integral_sub hlin1 (integrable_const _), integral_add hlin1a hlin1b,
            integral_const_mul, integral_const_mul, hh_mean, hV_eq, integral_const, probReal_univ,
            one_smul]
          ring
        linarith
      have hmean_ub : (1 + ε ^ 2 * V) * Real.log (1 + ε ^ 2 * V) ≤
          ε ^ 2 * V + ε ^ 4 * V ^ 2 := by
        have hpos : 0 < 1 + ε ^ 2 * V := by positivity
        have hlog : Real.log (1 + ε ^ 2 * V) ≤ ε ^ 2 * V := by
          linarith [Real.log_le_sub_one_of_pos hpos]
        nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le]
      rw [Measure.entropy_def, hg2_mean]; linarith
    have hcomb : (2 * ε ^ 2) * (V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2) ≤
        (2 * ε ^ 2) * (Cstar * (-∫ x, f x * S.L f x ∂ν)) := by
      calc (2 * ε ^ 2) * (V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2)
          = 2 * ε ^ 2 * V - (32 / 3) * M ^ 3 * ε ^ 3 - ε ^ 4 * V ^ 2 := by ring
        _ ≤ ν.entropy (fun x ↦ g x ^ 2) := hent_lb
        _ ≤ 2 * Cstar * (-(ε ^ 2 * ∫ x, f x * S.L f x ∂ν)) := hlsi_g
        _ = (2 * ε ^ 2) * (Cstar * (-∫ x, f x * S.L f x ∂ν)) := by ring
    exact le_of_mul_le_mul_left hcomb (by positivity)
  have htend : Tendsto (fun ε : ℝ ↦ V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 V) := by
    have hc : Continuous (fun ε : ℝ ↦ V - (16 / 3) * M ^ 3 * ε - ε ^ 2 * V ^ 2 / 2) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε; exact hstep hε.1 hε.2)

end AbstractRothaus

end Papers.arxiv_2405_19553
