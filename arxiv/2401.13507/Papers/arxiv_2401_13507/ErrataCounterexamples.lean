module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sebastiani, Marius Alexander
   Schmidt, "On the GREM approximation of TAP free energies", arXiv:2401.13507 (v1),
   https://arxiv.org/abs/2401.13507v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13507.KullbackLeiblerTools

import PaperLib.InformationTheory.KullbackLeibler.FreeEnergyVariational
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Case-1 Errata Counterexamples

Formal Case-1 counterexamples for the three discrepancies documented in
`README.md#formalization-notes` from Sebastiani and Schmidt, *On the GREM approximation of
TAP free energies* (`arXiv:2401.13507v1`).

## Main declarations

* `erratum_tapFSK_unbounded`, `erratum_tapFunctionalSK_not_continuous`: Case-1 counterexample to
  the claimed boundedness of `tapFSK` and weak continuity of `tapFunctionalSK` (witnessed by
  finitely supported measures; `main.tex:319,355`).
* `erratum_bg_not_concave`, `erratum_bg_nonunique_maximizer`: Case-1 counterexample to concavity
  and uniqueness of maximizers in Theorem 2.1 under general continuous `Φ` (`main.tex:427`).
* `erratum_parisiLowerBound_sign_counterexample`: Case-1 counterexample to the printed `+ sup`
  lower bound at `main.tex:453` (repaired by `parisiValue_lower_bound` in `ParisiMinimizer.lean`).

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - `main.tex:319,355`: `erratum_tapFSK_unbounded`, `erratum_tapFunctionalSK_not_continuous`.
  - `main.tex:427`: `erratum_bg_not_concave`, `erratum_bg_nonunique_maximizer`.
  - `main.tex:453`: `erratum_parisiLowerBound_sign_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Finset Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

section ErrataCounterexamples

private lemma continuous_tanh : Continuous Real.tanh := by
  have heq : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')

private lemma tanh_neg (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma continuous_tapVarphiSK_loc (β h : ℝ) : Continuous (tapVarphiSK β h) := by
  have heq : tapVarphiSK β h = fun x : ℝ ↦ Real.tanh (h + β * x) ^ 2 :=
    funext (tapVarphiSK_apply β h)
  rw [heq]
  exact (continuous_tanh.comp (continuous_const.add (continuous_const.mul continuous_id))).pow 2

private lemma continuous_tapFSK_loc (β h : ℝ) : Continuous (tapFSK β h) := by
  have heq : tapFSK β h = fun x : ℝ ↦
      -(β / 2) * x * Real.tanh (h + β * x) + Real.log (Real.cosh (h + β * x)) :=
    funext (tapFSK_apply β h)
  rw [heq]
  have htanh : Continuous (fun x : ℝ ↦ Real.tanh (h + β * x)) :=
    continuous_tanh.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hlog : Continuous (fun x : ℝ ↦ Real.log (Real.cosh (h + β * x))) :=
    Continuous.log (Real.continuous_cosh.comp (continuous_const.add (continuous_const.mul
      continuous_id))) fun x ↦ (Real.cosh_pos _).ne'
  exact ((continuous_const.mul continuous_id).mul htanh).add hlog

private lemma tapFSK_ge_of_nonneg {β : ℝ} (hβ : β ≠ 0) (h : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    M / 2 + h - Real.log 2 ≤ tapFSK β h (M / β) := by
  rw [tapFSK_apply]
  have harg : h + β * (M / β) = h + M := by field_simp
  have htanh : -(β / 2) * (M / β) * Real.tanh (h + M) = -(M / 2) * Real.tanh (h + M) := by
    field_simp
  rw [harg, htanh]
  have h1 : -(M / 2) ≤ -(M / 2) * Real.tanh (h + M) := by
    have hlt := (Real.abs_tanh_lt_one (h + M)).le
    have := (abs_le.mp hlt).2
    nlinarith
  have hcosh_gt : Real.exp (h + M) / 2 < Real.cosh (h + M) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(h + M))]
  have hlog_ge : h + M - Real.log 2 ≤ Real.log (Real.cosh (h + M)) := by
    have hlog := Real.log_lt_log (by positivity) hcosh_gt
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
    exact hlog.le
  linarith

/-- Case-1 erratum (`main.tex:319,355`, `README.md#formalization-notes` §1): for every `β ≠ 0` and
`h : ℝ`, `tapFSK β h`
is unbounded on `ℝ` (`∃ x, C < |tapFSK β h x|` for all `C : ℝ`). -/
theorem erratum_tapFSK_unbounded {β : ℝ} (hβ : β ≠ 0) (h C : ℝ) :
    ∃ x : ℝ, C < |tapFSK β h x| := by
  set M : ℝ := 2 * (|C| + |h| + Real.log 2 + 1)
  have hM : 0 ≤ M := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  refine ⟨M / β, ?_⟩
  have hge := tapFSK_ge_of_nonneg hβ h hM
  have hgt : C < tapFSK β h (M / β) := by
    dsimp only [M] at hge
    linarith [le_abs_self C, neg_abs_le h]
  exact lt_of_lt_of_le hgt (le_abs_self _)

/-- Case-1 erratum (`main.tex:319,355`, `README.md#formalization-notes` §1): for every `0 < n`,
`β ≠ 0`, and `h : ℝ`,
`tapFunctionalSK β h` is not weakly continuous on `ProbabilityMeasure (Fin n → ℝ)`, as witnessed
even on finitely supported two-point mixtures converging weakly to a Dirac measure. -/
theorem erratum_tapFunctionalSK_not_continuous {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : β ≠ 0)
    (h : ℝ) : ¬ Continuous (tapFunctionalSK (n := n) β h) := by
  intro hc
  let ν₀ : ProbabilityMeasure (Fin n → ℝ) := (Measure.dirac (0 : Fin n → ℝ)).toProbabilityMeasure
  let A : ℝ := |tapFunctionalSK β h ν₀| + |β ^ 2 / 4| + |tapFSK β h 0| + |h| + Real.log 2 + 2
  have hA : 0 ≤ A := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  let xSeq : ℕ → Fin n → ℝ := fun k j ↦ if j.1 = 0 then (2 * ((k : ℝ) + 1) * A) / β else 0
  let aSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have ha0 : ∀ k : ℕ, 0 ≤ aSeq k := fun k ↦ by dsimp only [aSeq]; positivity
  have ha1 : ∀ k : ℕ, aSeq k ≤ 1 := fun k ↦ by
    dsimp only [aSeq]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let νSeq : ℕ → ProbabilityMeasure (Fin n → ℝ) := fun k ↦
    mixProbMeasure (aSeq k) (ha0 k) (ha1 k) (Measure.dirac (xSeq k)).toProbabilityMeasure ν₀
  have htend : Tendsto νSeq atTop (𝓝 ν₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hint : ∀ k : ℕ,
        ∫ x : Fin n → ℝ, g x ∂(νSeq k : Measure (Fin n → ℝ)) =
          aSeq k * g (xSeq k) + (1 - aSeq k) * g 0 := fun k ↦ by
      dsimp only [νSeq]
      rw [mixProbMeasure_toMeasure]
      have h1 : (aSeq k).toNNReal • ((Measure.dirac (xSeq k)).toProbabilityMeasure :
          Measure (Fin n → ℝ)) =
          ((aSeq k).toNNReal : ℝ≥0∞) • Measure.dirac (xSeq k) :=
        Measure.ext fun _ _ ↦ by rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]; rfl
      have h2 : (1 - aSeq k).toNNReal • (ν₀ : Measure (Fin n → ℝ)) =
          ((1 - aSeq k).toNNReal : ℝ≥0∞) • Measure.dirac (0 : Fin n → ℝ) :=
        Measure.ext fun _ _ ↦ by rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]; rfl
      have hs1 : Integrable g ((aSeq k).toNNReal •
          ((Measure.dirac (xSeq k)).toProbabilityMeasure : Measure (Fin n → ℝ))) := by
        rw [h1]; exact (g.integrable _).smul_measure ENNReal.coe_ne_top
      have hs2 : Integrable g ((1 - aSeq k).toNNReal • (ν₀ : Measure (Fin n → ℝ))) := by
        rw [h2]; exact (g.integrable _).smul_measure ENNReal.coe_ne_top
      rw [integral_add_measure hs1 hs2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
        Real.coe_toNNReal _ (ha0 k), Real.coe_toNNReal _ (sub_nonneg.mpr (ha1 k))]
      change aSeq k * ∫ x, g x ∂Measure.dirac (xSeq k) +
          (1 - aSeq k) * ∫ x, g x ∂Measure.dirac (0 : Fin n → ℝ) = _
      rw [integral_dirac' _ _ g.continuous.stronglyMeasurable,
        integral_dirac' _ _ g.continuous.stronglyMeasurable]
    simp_rw [hint]
    have ha_tend : Tendsto aSeq atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h_first : Tendsto (fun k : ℕ ↦ aSeq k * g (xSeq k)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (by simpa using ha_tend.mul_const ‖g‖))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 k)]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (ha0 k)
    have h_second : Tendsto (fun k : ℕ ↦ (1 - aSeq k) * g 0) atTop (𝓝 (g 0)) := by
      convert ((tendsto_const_nhds (x := (1 : ℝ))).sub ha_tend).mul_const (g 0) using 2
      ring
    have h_lim := h_first.add h_second
    rw [zero_add] at h_lim
    have hν₀_int : ∫ x : Fin n → ℝ, g x ∂(ν₀ : Measure (Fin n → ℝ)) = g 0 := by
      change ∫ x : Fin n → ℝ, g x ∂Measure.dirac (0 : Fin n → ℝ) = g 0
      rw [integral_dirac' _ _ g.continuous.stronglyMeasurable]
    rwa [hν₀_int]
  have hval_tend := (hc.tendsto ν₀).comp htend
  have hbig : ∀ k : ℕ, tapFunctionalSK β h ν₀ + 1 ≤ tapFunctionalSK β h (νSeq k) := fun k ↦ by
    rw [tapFunctionalSK_def β h (νSeq k)]
    have hsum_xk : ∑ j : Fin n, xSeq k j = (2 * ((k : ℝ) + 1) * A) / β := by
      have hne : ∀ j ∈ Finset.univ, j ≠ (⟨0, hn⟩ : Fin n) → xSeq k j = 0 := fun j _ hj ↦ by
        dsimp only [xSeq]
        have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        simp [hj0]
      rw [Finset.sum_eq_single ⟨0, hn⟩ hne (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      dsimp only [xSeq]
      simp
    have hsum_0 : ∑ j : Fin n, (0 : ℝ) = 0 := by simp
    have hphi_bd : -|β ^ 2 / 4| ≤
        tapPhiSK β (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ j : Fin n, x j)
          ∂(νSeq k : Measure (Fin n → ℝ))) := by
      rw [tapPhiSK_apply]
      have hvar_int : Integrable (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ j : Fin n, x j))
          (νSeq k : Measure (Fin n → ℝ)) :=
        Integrable.of_bound
          ((continuous_tapVarphiSK_loc β h).comp
            (continuous_finsetSum Finset.univ fun j _ ↦
              continuous_apply j)).measurable.aestronglyMeasurable
          1 (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, tapVarphiSK_apply, abs_of_nonneg (sq_nonneg _)]
            exact (Real.tanh_sq_lt_one _).le)
      have h0_le : 0 ≤ ∫ x : Fin n → ℝ, tapVarphiSK β h (∑ j : Fin n, x j)
          ∂(νSeq k : Measure (Fin n → ℝ)) :=
        integral_nonneg fun x ↦ by rw [tapVarphiSK_apply]; exact sq_nonneg _
      have h_le1 : ∫ x : Fin n → ℝ, tapVarphiSK β h (∑ j : Fin n, x j)
          ∂(νSeq k : Measure (Fin n → ℝ)) ≤ 1 := by
        rw [← show ∫ _ : Fin n → ℝ, (1 : ℝ) ∂(νSeq k : Measure (Fin n → ℝ)) = 1 by simp]
        exact integral_mono hvar_int (integrable_const 1) fun x ↦ by
          rw [tapVarphiSK_apply]; exact (Real.tanh_sq_lt_one _).le
      have hsq_le : (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ j : Fin n, x j)
          ∂(νSeq k : Measure (Fin n → ℝ))) ^ 2 ≤ 1 := by nlinarith
      have hsub_nonneg : 0 ≤ 1 - (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ j : Fin n, x j)
          ∂(νSeq k : Measure (Fin n → ℝ))) ^ 2 := by linarith
      have hmul_nonneg : 0 ≤ (β ^ 2 / 4) * (1 - (∫ x : Fin n → ℝ, tapVarphiSK β h
          (∑ j : Fin n, x j) ∂(νSeq k : Measure (Fin n → ℝ))) ^ 2) :=
        mul_nonneg (by positivity) hsub_nonneg
      linarith [abs_nonneg (β ^ 2 / 4)]
    have hf_int :
        ∫ x : Fin n → ℝ, tapFSK β h (∑ j : Fin n, x j) ∂(νSeq k : Measure (Fin n → ℝ)) =
          aSeq k * tapFSK β h ((2 * ((k : ℝ) + 1) * A) / β) + (1 - aSeq k) * tapFSK β h 0 := by
      let fn : (Fin n → ℝ) → ℝ := fun x ↦ tapFSK β h (∑ j : Fin n, x j)
      have hfn_meas : StronglyMeasurable fn :=
        ((continuous_tapFSK_loc β h).comp
          (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j)).stronglyMeasurable
      dsimp only [νSeq]
      rw [mixProbMeasure_toMeasure]
      have h1 : (aSeq k).toNNReal • ((Measure.dirac (xSeq k)).toProbabilityMeasure :
          Measure (Fin n → ℝ)) =
          ((aSeq k).toNNReal : ℝ≥0∞) • Measure.dirac (xSeq k) :=
        Measure.ext fun _ _ ↦ by rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]; rfl
      have h2 : (1 - aSeq k).toNNReal • (ν₀ : Measure (Fin n → ℝ)) =
          ((1 - aSeq k).toNNReal : ℝ≥0∞) • Measure.dirac (0 : Fin n → ℝ) :=
        Measure.ext fun _ _ ↦ by rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]; rfl
      have hs1 : Integrable fn ((aSeq k).toNNReal •
          ((Measure.dirac (xSeq k)).toProbabilityMeasure : Measure (Fin n → ℝ))) := by
        rw [h1]
        exact (integrable_dirac' hfn_meas (by simp)).smul_measure ENNReal.coe_ne_top
      have hs2 : Integrable fn ((1 - aSeq k).toNNReal • (ν₀ : Measure (Fin n → ℝ))) := by
        rw [h2]
        exact (integrable_dirac' hfn_meas (by simp)).smul_measure ENNReal.coe_ne_top
      change ∫ x, fn x ∂((aSeq k).toNNReal • _ + (1 - aSeq k).toNNReal • _) = _
      rw [integral_add_measure hs1 hs2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
        Real.coe_toNNReal _ (ha0 k), Real.coe_toNNReal _ (sub_nonneg.mpr (ha1 k))]
      change aSeq k * ∫ x, fn x ∂Measure.dirac (xSeq k) +
          (1 - aSeq k) * ∫ x, fn x ∂Measure.dirac (0 : Fin n → ℝ) = _
      rw [integral_dirac' _ _ hfn_meas, integral_dirac' _ _ hfn_meas]
      simp [fn, hsum_xk, hsum_0]
    have hM_nonneg : 0 ≤ 2 * ((k : ℝ) + 1) * A := by positivity
    have htail := tapFSK_ge_of_nonneg hβ h hM_nonneg
    have ha_mul : aSeq k * (2 * ((k : ℝ) + 1) * A / 2 + h - Real.log 2) ≤
        aSeq k * tapFSK β h ((2 * ((k : ℝ) + 1) * A) / β) :=
      mul_le_mul_of_nonneg_left htail (ha0 k)
    have hcancel : aSeq k * (2 * ((k : ℝ) + 1) * A / 2) = A := by
      dsimp only [aSeq]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hrest : -(|h| + Real.log 2) ≤ aSeq k * (h - Real.log 2) := by
      have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlb : -(|h| + Real.log 2) ≤ h - Real.log 2 := by linarith [neg_abs_le h]
      calc -(|h| + Real.log 2) = 1 * -(|h| + Real.log 2) := (one_mul _).symm
        _ ≤ aSeq k * -(|h| + Real.log 2) :=
          mul_le_mul_of_nonpos_right (ha1 k) (neg_nonpos.mpr (add_nonneg (abs_nonneg h) hlog2_pos))
        _ ≤ aSeq k * (h - Real.log 2) := mul_le_mul_of_nonneg_left hlb (ha0 k)
    have hterm2_bd : -|tapFSK β h 0| ≤ (1 - aSeq k) * tapFSK β h 0 := by
      have h0_le : 0 ≤ 1 - aSeq k := sub_nonneg.mpr (ha1 k)
      have h1_le : 1 - aSeq k ≤ 1 := by linarith [ha0 k]
      nlinarith [neg_abs_le (tapFSK β h 0), le_abs_self (tapFSK β h 0)]
    have hmul_split : aSeq k * (2 * ((k : ℝ) + 1) * A / 2 + h - Real.log 2) =
        aSeq k * (2 * ((k : ℝ) + 1) * A / 2) + aSeq k * (h - Real.log 2) := by ring
    rw [hf_int]
    dsimp only [A] at hcancel
    linarith [le_abs_self (tapFunctionalSK β h ν₀)]
  have hle_lim : tapFunctionalSK β h ν₀ + 1 ≤ tapFunctionalSK β h ν₀ :=
    ge_of_tendsto hval_tend (Eventually.of_forall hbig)
  linarith

private lemma prodMeasure_fin1_eq_map {X : Type*} [MeasurableSpace X] (μ₀ : ProbabilityMeasure X) :
    (Measure.pi (fun _ : Fin 1 ↦ (μ₀ : Measure X))) =
      (μ₀ : Measure X).map (fun r (_ : Fin 1) ↦ r) := by
  refine Measure.pi_eq (μ := fun _ : Fin 1 ↦ (μ₀ : Measure X))
    (μ' := (μ₀ : Measure X).map (fun r (_ : Fin 1) ↦ r)) fun s hs ↦ ?_
  have hm : Measurable (fun (r : X) (_ : Fin 1) ↦ r) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : ((fun (r : X) (_ : Fin 1) ↦ r) ⁻¹' Set.univ.pi s) = s 0 := by
    ext r
    simp [Fin.forall_fin_one]
  rw [hpre, Fin.prod_univ_one]

private lemma klDiv_dirac_twoPoint_symm (r : ℝ) (hr : r ≠ 0) :
    let μ₀ : ProbabilityMeasure ℝ := mixProbMeasure (1 / 2) (by norm_num) (by norm_num)
      (Measure.dirac (-r)).toProbabilityMeasure (Measure.dirac r).toProbabilityMeasure
    klDiv (Measure.dirac r) (μ₀ : Measure ℝ) = ENNReal.ofReal (Real.log 2) ∧
      klDiv (Measure.dirac (-r)) (μ₀ : Measure ℝ) = ENNReal.ofReal (Real.log 2) := by
  intro μ₀
  have hne : -r ≠ r := fun h ↦ hr (by linarith)
  have hhalf : (1 / 2 : ℝ).toNNReal = (2⁻¹ : ℝ≥0) := by
    ext; norm_num
  have hhalf' : (1 - 1 / 2 : ℝ).toNNReal = (2⁻¹ : ℝ≥0) := by
    ext; norm_num
  have hμ₀_eq : (μ₀ : Measure ℝ) =
      (2⁻¹ : ℝ≥0) • Measure.dirac (-r) + (2⁻¹ : ℝ≥0) • Measure.dirac r := by
    dsimp only [μ₀]
    rw [mixProbMeasure_toMeasure, hhalf, hhalf']
    rfl
  refine ⟨?_, ?_⟩
  · rw [hμ₀_eq, add_comm]
    exact InformationTheory.klDiv_dirac_midpoint_of_ne hne.symm
  · rw [hμ₀_eq]
    exact InformationTheory.klDiv_dirac_midpoint_of_ne hne

private lemma lowerSemicontinuousOn_toReal_of_le {X : Type*} [TopologicalSpace X]
    {f : X → ℝ≥0∞} {s : Set X} {M : ℝ} (hf : LowerSemicontinuous f)
    (hs : ∀ x ∈ s, f x ≤ ENNReal.ofReal M) :
    LowerSemicontinuousOn (fun x ↦ (f x).toReal) s := by
  intro x hx y hy
  by_cases hy0 : y < 0
  · exact Eventually.of_forall fun _ ↦ hy0.trans_le ENNReal.toReal_nonneg
  · have hy_nonneg : 0 ≤ y := le_of_not_gt hy0
    have hx_ne : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hs x hx)
    have hlt : ENNReal.ofReal y < f x := (ENNReal.ofReal_lt_iff_lt_toReal hy_nonneg hx_ne).mpr hy
    have hev : ∀ᶠ x' in 𝓝 x, ENNReal.ofReal y < f x' := hf x (ENNReal.ofReal y) hlt
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with x' hx' hxs'
    have hx'_ne : f x' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hs x' hxs')
    exact (ENNReal.ofReal_lt_iff_lt_toReal hy_nonneg hx'_ne).mp hx'

/-- Case-1 erratum (`main.tex:427`, `README.md#formalization-notes` §2): under weak continuity of
`Φ` alone,
`ν ↦ Φ(ν) - H(ν | μ)` need not be concave on `entropicSet γ Θ μ`. -/
theorem erratum_bg_not_concave :
    ∃ (n : ℕ) (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ)
      (Φ : ProbabilityMeasure (Fin n → ℝ) → ℝ),
      (∀ k, 0 < γ k) ∧ (∑ k, γ k = 1) ∧ 0 < Θ ∧ Continuous Φ ∧
      ∃ ν₀ ∈ entropicSet γ Θ μ, ∃ ν₁ ∈ entropicSet γ Θ μ,
        mixProbMeasure (1 / 2) (by norm_num) (by norm_num) ν₀ ν₁ ∈ entropicSet γ Θ μ ∧
        (Φ (mixProbMeasure (1 / 2) (by norm_num) (by norm_num) ν₀ ν₁) -
          (klDiv (mixProbMeasure (1 / 2) (by norm_num) (by norm_num) ν₀ ν₁ : Measure (Fin n → ℝ))
            (prodMeasure μ : Measure (Fin n → ℝ))).toReal) <
          (1 / 2 : ℝ) * (Φ ν₀ - (klDiv (ν₀ : Measure (Fin n → ℝ))
            (prodMeasure μ : Measure (Fin n → ℝ))).toReal) +
          (1 / 2 : ℝ) * (Φ ν₁ - (klDiv (ν₁ : Measure (Fin n → ℝ))
            (prodMeasure μ : Measure (Fin n → ℝ))).toReal) := by
  let γ : Fin 1 → ℝ := fun _ ↦ 1
  let Θ : ℝ := 1
  let μ₀ : ProbabilityMeasure ℝ := mixProbMeasure (1 / 2) (by norm_num) (by norm_num)
    (Measure.dirac (-1 : ℝ)).toProbabilityMeasure (Measure.dirac (1 : ℝ)).toProbabilityMeasure
  let μ : Fin 1 → ProbabilityMeasure ℝ := fun _ ↦ μ₀
  let g : BoundedContinuousFunction (Fin 1 → ℝ) ℝ :=
    ⟨⟨fun x ↦ Real.tanh (x 0), continuous_tanh.comp (continuous_apply 0)⟩, 2, fun x y ↦ by
      rw [Real.dist_eq]
      calc |Real.tanh (x 0) - Real.tanh (y 0)|
          ≤ |Real.tanh (x 0)| + |Real.tanh (y 0)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_tanh_lt_one _).le (Real.abs_tanh_lt_one _).le
        _ = 2 := by norm_num⟩
  let C : ℝ := (8 * Real.log 2) / (Real.tanh 1 ^ 2)
  let Φ : ProbabilityMeasure (Fin 1 → ℝ) → ℝ := fun ν ↦
    C * (∫ x : Fin 1 → ℝ, g x ∂(ν : Measure (Fin 1 → ℝ))) ^ 2
  have hΦ_cont : Continuous Φ := continuous_const.mul
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).pow 2)
  let ν₀ : ProbabilityMeasure (Fin 1 → ℝ) :=
    (Measure.dirac (fun _ : Fin 1 ↦ (-1 : ℝ))).toProbabilityMeasure
  let ν₁ : ProbabilityMeasure (Fin 1 → ℝ) :=
    (Measure.dirac (fun _ : Fin 1 ↦ (1 : ℝ))).toProbabilityMeasure
  have hkl_symm := klDiv_dirac_twoPoint_symm 1 one_ne_zero
  have hkl_map : ∀ r : ℝ,
      klDiv ((Measure.dirac (fun _ : Fin 1 ↦ r)).toProbabilityMeasure : Measure (Fin 1 → ℝ))
        (prodMeasure μ : Measure (Fin 1 → ℝ)) = klDiv (Measure.dirac r) (μ₀ : Measure ℝ) := by
    intro r
    have hconst_meas : Measurable (fun (t : ℝ) (_ : Fin 1) ↦ t) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    have hdir_map : Measure.dirac (fun _ : Fin 1 ↦ r) =
        (Measure.dirac r).map (fun t (_ : Fin 1) ↦ t) := by
      ext s hs
      rw [Measure.map_apply hconst_meas hs, Measure.dirac_apply' _ hs,
        Measure.dirac_apply' _ (hconst_meas hs)]
      rfl
    rw [prodMeasure_toMeasure, prodMeasure_fin1_eq_map μ₀, Measure.coe_toProbabilityMeasure,
      hdir_map]
    exact klDiv_map_of_leftInverse (Measure.dirac r) (μ₀ : Measure ℝ)
      (f := fun t (_ : Fin 1) ↦ t) (g := fun x : Fin 1 → ℝ ↦ x 0)
      hconst_meas (measurable_pi_apply 0) (fun _ ↦ rfl)
  have hν₀_kl : klDiv (ν₀ : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ)) =
      ENNReal.ofReal (Real.log 2) := by
    rw [hkl_map (-1)]; exact hkl_symm.2
  have hν₁_kl : klDiv (ν₁ : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ)) =
      ENNReal.ofReal (Real.log 2) := by
    rw [hkl_map 1]; exact hkl_symm.1
  have hmem : ∀ ν : ProbabilityMeasure (Fin 1 → ℝ),
      klDiv (ν : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ)) ≤
        ENNReal.ofReal (Real.log 2) → ν ∈ entropicSet γ Θ μ := fun ν hle ↦ by
    rw [mem_entropicSet_iff_fin]
    intro k
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    simpa [prefixMarginal_self, entropicBound_def, γ, Θ] using hle
  have hν₀_mem : ν₀ ∈ entropicSet γ Θ μ := hmem ν₀ hν₀_kl.le
  have hν₁_mem : ν₁ ∈ entropicSet γ Θ μ := hmem ν₁ hν₁_kl.le
  have hmid_mem : mixProbMeasure (1 / 2) (by norm_num) (by norm_num) ν₀ ν₁ ∈
      entropicSet γ Θ μ :=
    mixProbMeasure_mem_entropicSet (1 / 2) (by norm_num) (by norm_num) hν₀_mem hν₁_mem
  have hmid_eq : mixProbMeasure (1 / 2) (by norm_num) (by norm_num) ν₀ ν₁ = prodMeasure μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [mixProbMeasure_toMeasure, prodMeasure_toMeasure, prodMeasure_fin1_eq_map μ₀]
    dsimp only [ν₀, ν₁, μ₀]
    ext s hs
    have hf_meas : Measurable (fun (t : ℝ) (_ : Fin 1) ↦ t) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [Measure.map_apply hf_meas hs, mixProbMeasure_toMeasure]
    simp only [Measure.coe_toProbabilityMeasure, add_apply, smul_apply, ENNReal.smul_def,
      smul_eq_mul, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hf_meas hs)]
    rfl
  have hInt_ν₀ : ∫ x : Fin 1 → ℝ, g x ∂(ν₀ : Measure (Fin 1 → ℝ)) = -Real.tanh 1 := by
    dsimp only [ν₀]
    change ∫ x : Fin 1 → ℝ, g x ∂Measure.dirac (fun _ : Fin 1 ↦ (-1 : ℝ)) = _
    rw [integral_dirac' _ _ g.continuous.stronglyMeasurable]
    simp [g]
  have hInt_ν₁ : ∫ x : Fin 1 → ℝ, g x ∂(ν₁ : Measure (Fin 1 → ℝ)) = Real.tanh 1 := by
    dsimp only [ν₁]
    change ∫ x : Fin 1 → ℝ, g x ∂Measure.dirac (fun _ : Fin 1 ↦ (1 : ℝ)) = _
    rw [integral_dirac' _ _ g.continuous.stronglyMeasurable]
    simp [g]
  have hInt_mid : ∫ x : Fin 1 → ℝ, g x ∂(prodMeasure μ : Measure (Fin 1 → ℝ)) = 0 := by
    rw [← hmid_eq, mixProbMeasure_toMeasure]
    have h1 : (1 / 2 : ℝ).toNNReal • (ν₀ : Measure (Fin 1 → ℝ)) =
        ((1 / 2 : ℝ).toNNReal : ℝ≥0∞) • (ν₀ : Measure (Fin 1 → ℝ)) :=
      Measure.ext fun _ _ ↦ by rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    have h2 : (1 - 1 / 2 : ℝ).toNNReal • (ν₁ : Measure (Fin 1 → ℝ)) =
        ((1 - 1 / 2 : ℝ).toNNReal : ℝ≥0∞) • (ν₁ : Measure (Fin 1 → ℝ)) :=
      Measure.ext fun _ _ ↦ by rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    have hs1 : Integrable g ((1 / 2 : ℝ).toNNReal • (ν₀ : Measure (Fin 1 → ℝ))) := by
      rw [h1]; exact (g.integrable _).smul_measure ENNReal.coe_ne_top
    have hs2 : Integrable g ((1 - 1 / 2 : ℝ).toNNReal • (ν₁ : Measure (Fin 1 → ℝ))) := by
      rw [h2]; exact (g.integrable _).smul_measure ENNReal.coe_ne_top
    rw [integral_add_measure hs1 hs2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
      Real.coe_toNNReal _ (by norm_num), Real.coe_toNNReal _ (by norm_num), hInt_ν₀, hInt_ν₁]
    ring
  have htanh1_ne : Real.tanh 1 ≠ 0 := (tanh_pos_of_pos zero_lt_one).ne'
  have hΦ_ν₀ : Φ ν₀ = 8 * Real.log 2 := by
    dsimp only [Φ, C]
    rw [hInt_ν₀, neg_sq]
    field_simp
  have hΦ_ν₁ : Φ ν₁ = 8 * Real.log 2 := by
    dsimp only [Φ, C]
    rw [hInt_ν₁]
    field_simp
  have hΦ_mid : Φ (prodMeasure μ) = 0 := by
    dsimp only [Φ]
    rw [hInt_mid]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1, γ, Θ, μ, Φ, fun _ ↦ zero_lt_one, by simp [γ], zero_lt_one, hΦ_cont,
    ν₀, hν₀_mem, ν₁, hν₁_mem, hmid_mem, ?_⟩
  rw [hmid_eq, hΦ_mid, klDiv_self, ENNReal.toReal_zero, sub_zero,
    hΦ_ν₀, hΦ_ν₁, hν₀_kl, hν₁_kl, ENNReal.toReal_ofReal hlog2_pos.le]
  linarith

/-- Case-1 erratum (`main.tex:427`, `README.md#formalization-notes` §2): under weak continuity of
`Φ` alone,
the Boltzmann–Gibbs variational objective `ν ↦ Φ(ν) - H(ν | μ)` need not have a unique maximizer
on `entropicSet γ Θ μ` (though at least one maximizer exists by compactness and upper
semicontinuity). -/
theorem erratum_bg_nonunique_maximizer :
    ∃ (n : ℕ) (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ)
      (Φ : ProbabilityMeasure (Fin n → ℝ) → ℝ),
      (∀ k, 0 < γ k) ∧ (∑ k, γ k = 1) ∧ 0 < Θ ∧ Continuous Φ ∧
      ∃ ν₁ ∈ entropicSet γ Θ μ, ∃ ν₂ ∈ entropicSet γ Θ μ, ν₁ ≠ ν₂ ∧
        IsMaxOn (fun ν ↦ Φ ν - (klDiv (ν : Measure (Fin n → ℝ))
          (prodMeasure μ : Measure (Fin n → ℝ))).toReal) (entropicSet γ Θ μ) ν₁ ∧
        IsMaxOn (fun ν ↦ Φ ν - (klDiv (ν : Measure (Fin n → ℝ))
          (prodMeasure μ : Measure (Fin n → ℝ))).toReal) (entropicSet γ Θ μ) ν₂ := by
  let γ : Fin 1 → ℝ := fun _ ↦ 1
  let Θ : ℝ := 1
  let μ₀ : ProbabilityMeasure ℝ := mixProbMeasure (1 / 2) (by norm_num) (by norm_num)
    (Measure.dirac (-1 : ℝ)).toProbabilityMeasure (Measure.dirac (1 : ℝ)).toProbabilityMeasure
  let μ : Fin 1 → ProbabilityMeasure ℝ := fun _ ↦ μ₀
  let g : BoundedContinuousFunction (Fin 1 → ℝ) ℝ :=
    ⟨⟨fun x ↦ Real.tanh (x 0), continuous_tanh.comp (continuous_apply 0)⟩, 2, fun x y ↦ by
      rw [Real.dist_eq]
      calc |Real.tanh (x 0) - Real.tanh (y 0)|
          ≤ |Real.tanh (x 0)| + |Real.tanh (y 0)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_tanh_lt_one _).le (Real.abs_tanh_lt_one _).le
        _ = 2 := by norm_num⟩
  let C : ℝ := (8 * Real.log 2) / (Real.tanh 1 ^ 2)
  let Φ : ProbabilityMeasure (Fin 1 → ℝ) → ℝ := fun ν ↦
    C * (∫ x : Fin 1 → ℝ, g x ∂(ν : Measure (Fin 1 → ℝ))) ^ 2
  have hΦ_cont : Continuous Φ := continuous_const.mul
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).pow 2)
  have hγ_sum : ∑ k : Fin 1, γ k = 1 := by simp [γ]
  have hK_ne : (entropicSet γ Θ μ).Nonempty := entropicSet_nonempty γ Θ μ
  have hK_comp : IsCompact (entropicSet γ Θ μ) := isCompact_entropicSet hγ_sum Θ μ
  have hkl_lsc : LowerSemicontinuous
      (fun ν : ProbabilityMeasure (Fin 1 → ℝ) ↦
        klDiv (ν : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ))) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_id.prodMk continuous_const)
  have hkl_real_lsc : LowerSemicontinuousOn
      (fun ν : ProbabilityMeasure (Fin 1 → ℝ) ↦
        (klDiv (ν : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal)
      (entropicSet γ Θ μ) :=
    lowerSemicontinuousOn_toReal_of_le hkl_lsc
      fun ν hν ↦ klDiv_le_of_mem_entropicSet hγ_sum hν
  have husc : UpperSemicontinuousOn
      (fun ν : ProbabilityMeasure (Fin 1 → ℝ) ↦
        Φ ν - (klDiv (ν : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal)
      (entropicSet γ Θ μ) := by
    have heq : (fun ν : ProbabilityMeasure (Fin 1 → ℝ) ↦
        Φ ν - (klDiv (ν : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal) =
        fun ν ↦ Φ ν + -(klDiv (ν : Measure (Fin 1 → ℝ))
          (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal := funext fun _ ↦ sub_eq_add_neg _ _
    rw [heq]
    exact hΦ_cont.continuousOn.upperSemicontinuousOn.add hkl_real_lsc.neg
  obtain ⟨ν₁, hν₁_mem, hν₁_max⟩ := husc.exists_isMaxOn hK_ne hK_comp
  have hμ₀_neg : (μ₀ : Measure ℝ).map Neg.neg = (μ₀ : Measure ℝ) := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    dsimp only [μ₀]
    have h12 : (1 - 2⁻¹ : ℝ).toNNReal = (2⁻¹ : ℝ).toNNReal := by ext; norm_num
    simp only [mixProbMeasure_toMeasure, Measure.coe_toProbabilityMeasure, add_apply, smul_apply,
      ENNReal.smul_def, smul_eq_mul, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (measurable_neg hs)]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (-1 : ℝ) ∈ s <;> simp [h1, h2, h12, add_comm]
  have hμ_neg : (prodMeasure μ : Measure (Fin 1 → ℝ)).map Neg.neg =
      (prodMeasure μ : Measure (Fin 1 → ℝ)) := by
    rw [prodMeasure_toMeasure]
    refine (Measure.pi_eq (μ := fun _ : Fin 1 ↦ (μ₀ : Measure ℝ))
      (μ' := (Measure.pi (fun _ : Fin 1 ↦ (μ₀ : Measure ℝ))).map Neg.neg) fun s hs ↦ ?_).symm
    rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
    have hpre : (Neg.neg ⁻¹' Set.univ.pi s : Set (Fin 1 → ℝ)) =
        Set.univ.pi (fun i ↦ Neg.neg ⁻¹' s i) := by
      ext x
      simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hm := congrArg (fun m : Measure ℝ ↦ m (s i)) hμ₀_neg
    rw [Measure.map_apply measurable_neg (hs i)] at hm
    exact hm
  let ν₂ : ProbabilityMeasure (Fin 1 → ℝ) := ν₁.map Neg.neg
  have hkl_inv : klDiv (ν₂ : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ)) =
      klDiv (ν₁ : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ)) := by
    have hm := klDiv_map_of_leftInverse (ν₁ : Measure (Fin 1 → ℝ))
      (prodMeasure μ : Measure (Fin 1 → ℝ)) measurable_neg measurable_neg neg_neg
    dsimp only [ν₂]
    rw [ProbabilityMeasure.toMeasure_map, ← hm, hμ_neg]
  have hν₂_mem : ν₂ ∈ entropicSet γ Θ μ := by
    rw [mem_entropicSet_iff]
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h0 := mem_entropicSet_iff.mp hν₁_mem 0 hk
      have heq : (prefixMarginal 0 hk ν₂ : Measure (Fin 0 → ℝ)) =
          (prefixMarginal 0 hk ν₁ : Measure (Fin 0 → ℝ)) := by
        ext s _
        by_cases h0s : (0 : Fin 0 → ℝ) ∈ s
        · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x 0 ▸ h0s
          rw [hs, measure_univ, measure_univ]
        · have hs : s = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h0s (Subsingleton.elim 0 x ▸ hx)
          rw [hs, measure_empty, measure_empty]
      rwa [heq]
    · have hk1 : k = 1 := by omega
      subst hk1
      have h1 := mem_entropicSet_iff.mp hν₁_mem 1 le_rfl
      simpa only [prefixMarginal_self, hkl_inv] using h1
  have hint_neg : ∫ x : Fin 1 → ℝ, g x ∂(ν₂ : Measure (Fin 1 → ℝ)) =
      -∫ x : Fin 1 → ℝ, g x ∂(ν₁ : Measure (Fin 1 → ℝ)) := by
    dsimp only [ν₂]
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map measurable_neg.aemeasurable g.continuous.aestronglyMeasurable]
    have heq : (fun x : Fin 1 → ℝ ↦ g (-x)) = fun x ↦ -g x := funext fun x ↦ by
      simp [g]
    rw [heq, integral_neg]
  have hΦ_ν₂ : Φ ν₂ = Φ ν₁ := by
    dsimp only [Φ]
    rw [hint_neg, neg_sq]
  have hν₂_max : IsMaxOn (fun ν ↦ Φ ν - (klDiv (ν : Measure (Fin 1 → ℝ))
      (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal) (entropicSet γ Θ μ) ν₂ := fun ν hν ↦ by
    have h1 : Φ ν - (klDiv (ν : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal ≤
        Φ ν₁ - (klDiv (ν₁ : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal :=
      hν₁_max hν
    change Φ ν - (klDiv (ν : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal ≤
      Φ ν₂ - (klDiv (ν₂ : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal
    rw [hΦ_ν₂, hkl_inv]
    exact h1
  let δPos : ProbabilityMeasure (Fin 1 → ℝ) :=
    (Measure.dirac (fun _ : Fin 1 ↦ (1 : ℝ))).toProbabilityMeasure
  have hkl_δPos : klDiv (δPos : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ)) =
      ENNReal.ofReal (Real.log 2) := by
    have hconst_meas : Measurable (fun (t : ℝ) (_ : Fin 1) ↦ t) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    have hdir_map : Measure.dirac (fun _ : Fin 1 ↦ (1 : ℝ)) =
        (Measure.dirac (1 : ℝ)).map (fun t (_ : Fin 1) ↦ t) := by
      ext s hs
      rw [Measure.map_apply hconst_meas hs, Measure.dirac_apply' _ hs,
        Measure.dirac_apply' _ (hconst_meas hs)]
      rfl
    dsimp only [δPos]
    rw [prodMeasure_toMeasure, prodMeasure_fin1_eq_map μ₀, Measure.coe_toProbabilityMeasure,
      hdir_map,
      klDiv_map_of_leftInverse (Measure.dirac (1 : ℝ)) (μ₀ : Measure ℝ)
        (f := fun t (_ : Fin 1) ↦ t) (g := fun x : Fin 1 → ℝ ↦ x 0)
        hconst_meas (measurable_pi_apply 0) (fun _ ↦ rfl)]
    exact (klDiv_dirac_twoPoint_symm 1 one_ne_zero).1
  have hδPos_mem : δPos ∈ entropicSet γ Θ μ := by
    rw [mem_entropicSet_iff]
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have heq : (prefixMarginal 0 hk δPos : Measure (Fin 0 → ℝ)) =
          (prefixMarginal 0 hk (prodMeasure μ) : Measure (Fin 0 → ℝ)) := by
        ext s _
        by_cases h0s : (0 : Fin 0 → ℝ) ∈ s
        · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x 0 ▸ h0s
          rw [hs, measure_univ, measure_univ]
        · have hs : s = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h0s (Subsingleton.elim 0 x ▸ hx)
          rw [hs, measure_empty, measure_empty]
      rw [heq, klDiv_self]
      exact bot_le
    · have hk1 : k = 1 := by omega
      subst hk1
      simpa only [prefixMarginal_self, entropicBound_self γ Θ hγ_sum, Θ, one_mul] using
        hkl_δPos.le
  have hInt_δPos : ∫ x : Fin 1 → ℝ, g x ∂(δPos : Measure (Fin 1 → ℝ)) = Real.tanh 1 := by
    dsimp only [δPos]
    change ∫ x : Fin 1 → ℝ, g x ∂Measure.dirac (fun _ : Fin 1 ↦ (1 : ℝ)) = _
    rw [integral_dirac' _ _ g.continuous.stronglyMeasurable]
    simp [g]
  have htanh1_ne : Real.tanh 1 ≠ 0 := (tanh_pos_of_pos zero_lt_one).ne'
  have hΦ_δPos : Φ δPos = 8 * Real.log 2 := by
    dsimp only [Φ, C]
    rw [hInt_δPos]
    field_simp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hobj_pos : 0 < Φ ν₁ - (klDiv (ν₁ : Measure (Fin 1 → ℝ))
      (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal := by
    have hge : Φ δPos - (klDiv (δPos : Measure (Fin 1 → ℝ))
          (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal ≤
        Φ ν₁ - (klDiv (ν₁ : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal :=
      hν₁_max hδPos_mem
    rw [hΦ_δPos, hkl_δPos, ENNReal.toReal_ofReal hlog2_pos.le] at hge
    linarith
  have hne : ν₁ ≠ ν₂ := by
    intro heq
    have hint_eq : ∫ x : Fin 1 → ℝ, g x ∂(ν₁ : Measure (Fin 1 → ℝ)) =
        ∫ x : Fin 1 → ℝ, g x ∂(ν₂ : Measure (Fin 1 → ℝ)) := by rw [heq]
    rw [hint_neg] at hint_eq
    have h0 : ∫ x : Fin 1 → ℝ, g x ∂(ν₁ : Measure (Fin 1 → ℝ)) = 0 := by linarith
    have hΦ0 : Φ ν₁ = 0 := by dsimp only [Φ]; rw [h0]; ring
    rw [hΦ0, zero_sub] at hobj_pos
    linarith [ENNReal.toReal_nonneg (a := klDiv (ν₁ : Measure (Fin 1 → ℝ))
      (prodMeasure μ : Measure (Fin 1 → ℝ)))]
  exact ⟨1, γ, Θ, μ, Φ, fun _ ↦ zero_lt_one, hγ_sum, zero_lt_one, hΦ_cont,
    ν₁, hν₁_mem, ν₂, hν₂_mem, hne, hν₁_max, hν₂_max⟩

/-- Case-1 erratum (`main.tex:453`, `README.md#formalization-notes` §3): even under all standing
Section 4 hypotheses
(`φ, f` bounded and continuous, `Φ` twice differentiable with `Φ'' < 0` on `[inf φ, sup φ]`, and
`q ∈ [inf φ, sup φ]`), the printed lower bound
`Φ(q) - q Φ'(q) + sup |Φ'(q) φ + f| + ∑ γ_k Θ log 2 / m_k - Θ log 2 ≤ P(q, m)` fails
(witnessed by `n = 1, Φ(x) = -x^2, φ(x) = sin(x₀), f ≡ -1, γ ≡ 1, Θ = 1, q = 0, m ≡ 1`);
the repaired `- (|Φ'(q)| * Cφ + Cf)` bound is proved in `parisiValue_lower_bound`. -/
theorem erratum_parisiLowerBound_sign_counterexample :
    ∃ (n : ℕ) (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ) (γ : Fin n → ℝ) (Θ : ℝ)
      (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ),
      (∀ k, 0 < γ k) ∧ (∑ k, γ k = 1) ∧ 0 < Θ ∧ m ∈ parisiSimplex n ∧
      Continuous φ ∧ Continuous f ∧ (∃ Cφ, ∀ x, |φ x| ≤ Cφ) ∧ (∃ Cf, ∀ x, |f x| ≤ Cf) ∧
      (∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
        DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (deriv Φ) x ∧ deriv (deriv Φ) x < 0) ∧
      q ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ∧
      parisiValue Φ φ f γ Θ μ q m <
        Φ q - q * deriv Φ q +
          sSup (Set.range fun x : Fin n → ℝ ↦ |deriv Φ q * φ x + f x|) +
          (∑ k : Fin n, γ k * Θ * Real.log 2 / m k) - Θ * Real.log 2 := by
  let Φ : ℝ → ℝ := fun x ↦ -(x ^ 2)
  let φ : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.sin (x 0)
  let f : (Fin 1 → ℝ) → ℝ := fun _ ↦ -1
  let γ : Fin 1 → ℝ := fun _ ↦ 1
  let Θ : ℝ := 1
  let μ : Fin 1 → ProbabilityMeasure ℝ := fun _ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure
  let q : ℝ := 0
  let m : Fin 1 → ℝ := fun _ ↦ 1
  have hφ_cont : Continuous φ := Real.continuous_sin.comp (continuous_apply 0)
  have hf_cont : Continuous f := continuous_const
  have hφ_bdd : ∀ x : Fin 1 → ℝ, |φ x| ≤ 1 := fun x ↦ Real.abs_sin_le_one (x 0)
  have hf_bdd : ∀ x : Fin 1 → ℝ, |f x| ≤ 1 := fun _ ↦ by norm_num
  have hΦ_has : ∀ x : ℝ, HasDerivAt Φ (-2 * x) x := fun x ↦ by
    have hpow := hasDerivAt_pow 2 x
    convert hpow.neg using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hΦ_deriv : deriv Φ = fun x : ℝ ↦ -2 * x := funext fun x ↦ (hΦ_has x).deriv
  have hΦ'_has : ∀ x : ℝ, HasDerivAt (deriv Φ) (-2) x := fun x ↦ by
    rw [hΦ_deriv]
    simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
  have hΦ_deriv0 : deriv Φ 0 = 0 := by rw [hΦ_deriv]; ring
  have hφ_bddB : BddBelow (Set.range φ) :=
    ⟨-1, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hφ_bdd x)).1⟩
  have hφ_bddA : BddAbove (Set.range φ) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hφ_bdd x)).2⟩
  have hq_mem : q ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) := by
    have hφ0 : φ 0 = q := by simp [φ, q]
    exact ⟨hφ0 ▸ csInf_le hφ_bddB ⟨0, rfl⟩, hφ0 ▸ le_csSup hφ_bddA ⟨0, rfl⟩⟩
  have hP0 : parisiAux Φ φ f μ q m 0 0 = -1 := by
    rw [parisiAux_lt Φ φ f μ q m Nat.zero_lt_one]
    have hinner : (fun y : ℝ ↦ Real.exp (m ⟨0, Nat.zero_lt_one⟩ *
        parisiAux Φ φ f μ q m 1 (Function.update 0 ⟨0, Nat.zero_lt_one⟩ y))) =
        fun _ ↦ Real.exp (-1) := funext fun y ↦ by
      rw [parisiAux_of_le Φ φ f μ q m le_rfl]
      simp [q, hΦ_deriv0, f, m]
    rw [hinner]
    change (1 : ℝ)⁻¹ * Real.log (∫ _ : ℝ, Real.exp (-1) ∂Measure.dirac (0 : ℝ)) = -1
    simp [Real.log_exp]
  have hP : parisiValue Φ φ f γ Θ μ q m = -1 := by
    rw [parisiValue_apply, hP0]
    simp [Φ, q, hΦ_deriv0, γ, Θ, m]
  have hsup : sSup (Set.range fun x : Fin 1 → ℝ ↦ |deriv Φ q * φ x + f x|) = 1 := by
    have hr : (Set.range fun x : Fin 1 → ℝ ↦ |deriv Φ q * φ x + f x|) = {1} := by
      ext y
      simp [q, hΦ_deriv0, f]
    rw [hr, csSup_singleton]
  refine ⟨1, Φ, φ, f, γ, Θ, μ, q, m, fun _ ↦ zero_lt_one, by simp [γ], zero_lt_one,
    ones_mem_parisiSimplex 1, hφ_cont, hf_cont, ⟨1, hφ_bdd⟩, ⟨1, hf_bdd⟩,
    fun x _ ↦ ⟨(hΦ_has x).differentiableAt, (hΦ'_has x).differentiableAt,
      by rw [(hΦ'_has x).deriv]; norm_num⟩,
    hq_mem, ?_⟩
  rw [hP, hsup]
  simp [Φ, q, hΦ_deriv0, γ, Θ, m]

end ErrataCounterexamples

end Papers.arxiv_2401_13507
