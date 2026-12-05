module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.LagrangianDuality
public import Papers.arxiv_2412_19677.RandomDuality2Layer
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Papers.arxiv_2412_19677.LiftedRandomDuality
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Moments.Pi

/-!
# Unconditional 2-Layer Plain RDT Saddle-Point Injectivity Bridge

Proves the `d = 0` specializations `rdtObjectiveMulti_zero_eq_rdtObjective2` and
`plRdtObjectiveMulti_zero_eq_plRdtObjective2` and establishes the unconditional 2-layer plain
RDT saddle-point injectivity theorem `isTypicallyInjectiveByMode_two_of_rdtObjective2_pos`
(`(eq:hrd16)`–`(eq:hrd17)`) without external convergence or inner-supremum boundedness
assumptions, using Chebyshev LLN concentration of Gaussian sample averages together with
continuum Gordon minimax comparison and `O(1 / √n)` Lipschitz concentration.

## Source Correspondence

- `rdtObjectiveMulti_zero_eq_rdtObjective2`, `plRdtObjectiveMulti_zero_eq_plRdtObjective2`:
  `(eq:3layhrd18)`–`(eq:3layhrd20)`, `(eq:pl3layhrd18)`–`(eq:pl3layhrd20)` at `d = 0`.
- `tendsto_measureReal_fRp2_pos_of_rdtObjective2_pos`,
  `isTypicallyInjectiveByMode_two_of_rdtObjective2_pos`: Section 3.1.1, `(eq:hrd5)`–`(eq:hrd17)`
  and Theorem 1 (`thm:thm1`, `(eq:ta17)`).
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_19677

/-! ### Part 1: Depth-2 Specializations and Shared WLLN / Support-Indicator Helpers -/

public section

/-- At `d = 0` (depth 2), `rdtObjectiveMulti` reduces identically to `rdtObjective2`. -/
theorem rdtObjectiveMulti_zero_eq_rdtObjective2 (mode : InjectivityMode) (α₁ α₂ : ℝ) :
    rdtObjectiveMulti mode ![α₁] α₂ = rdtObjective2 mode α₁ α₂ := by
  rw [rdtObjectiveMulti_def, rdtObjective2_def]
  congr 1; ext val; constructor
  · rintro ⟨rHid, gbarHid, gbarLast, hr, hg, hgL, rfl⟩
    refine ⟨rHid 0, gbarHid 0, gbarLast, hr 0, hg 0, hgL, ?_⟩
    congr 1; ext w; constructor
    · rintro ⟨ν, γHid, hν, hγ, rfl⟩
      refine ⟨ν, γHid 0, hν, hγ 0, ?_⟩
      have hrE : rHid = ![rHid 0] := by ext i; fin_cases i; rfl
      have hgE : gbarHid = ![gbarHid 0] := by ext i; fin_cases i; rfl
      have hγE : γHid = ![γHid 0] := by ext i; fin_cases i; rfl
      rw [hrE, hgE, hγE, rdtKernelMulti_zero_eq_rdtKernel2]
      simp only [Matrix.cons_val_zero]
    · rintro ⟨ν, γ, hν, hγ, rfl⟩
      refine ⟨ν, ![γ], hν, fun i ↦ by fin_cases i; exact hγ, ?_⟩
      have hrE : rHid = ![rHid 0] := by ext i; fin_cases i; rfl
      have hgE : gbarHid = ![gbarHid 0] := by ext i; fin_cases i; rfl
      rw [hrE, hgE, rdtKernelMulti_zero_eq_rdtKernel2]
      simp only [Matrix.cons_val_zero]
  · rintro ⟨r, gbar1, gbar2, hr, hg1, hg2, rfl⟩
    refine ⟨![r], ![gbar1], gbar2, fun i ↦ by fin_cases i; exact hr,
      fun i ↦ by fin_cases i; exact hg1, hg2, ?_⟩
    congr 1; ext w; constructor
    · rintro ⟨ν, γ, hν, hγ, rfl⟩
      refine ⟨ν, ![γ], hν, fun i ↦ by fin_cases i; exact hγ, ?_⟩
      exact (rdtKernelMulti_zero_eq_rdtKernel2 mode α₁ α₂ r gbar1 gbar2 ν γ).symm
    · rintro ⟨ν, γHid, hν, hγ, rfl⟩
      refine ⟨ν, γHid 0, hν, by simpa using hγ 0, ?_⟩
      have hγE : γHid = ![γHid 0] := by ext i; fin_cases i; rfl
      rw [hγE, rdtKernelMulti_zero_eq_rdtKernel2]
      simp only [Matrix.cons_val_zero]

/-- At `d = 0` (depth 2), `plRdtObjectiveMulti` reduces identically to `plRdtObjective2`. -/
theorem plRdtObjectiveMulti_zero_eq_plRdtObjective2 (mode : InjectivityMode) (α₁ α₂ : ℝ) :
    plRdtObjectiveMulti mode ![α₁] α₂ = plRdtObjective2 mode α₁ α₂ := by
  rw [plRdtObjectiveMulti_def, plRdtObjective2_def]
  congr 1; ext u; constructor
  · rintro ⟨c₃, hc₃, rfl⟩
    refine ⟨c₃, hc₃, ?_⟩
    rw [plRdtObjective2AtC3_def]
    congr 1; ext val; constructor
    · rintro ⟨rHid, gbarHid, gbarLast, hr, hg, hgL, rfl⟩
      refine ⟨rHid 0, gbarHid 0, gbarLast, hr 0, hg 0, hgL, ?_⟩
      congr 1; ext w; constructor
      · rintro ⟨ν, γHid, hν, hγ, hs2, rfl⟩
        refine ⟨ν, γHid 0, ?_, ?_⟩
        · rw [isValidPlDual2_iff]
          obtain ⟨h1, h2, h3⟩ := hγ 0
          simp only [prevRadius_zero, mul_one] at h1 h2 h3
          exact ⟨hν, h1, h2, by linarith, by simpa [Fin.last_zero] using hs2⟩
        · have hrE : rHid = ![rHid 0] := by ext i; fin_cases i; rfl
          have hgE : gbarHid = ![gbarHid 0] := by ext i; fin_cases i; rfl
          have hγE : γHid = ![γHid 0] := by ext i; fin_cases i; rfl
          rw [hrE, hgE, hγE, plRdtKernelMulti_zero_eq_plRdtKernel2]
          simp only [Matrix.cons_val_zero]
      · rintro ⟨ν, γ, hval, rfl⟩
        obtain ⟨hν, h1, h2, h3, hs2⟩ := (isValidPlDual2_iff _ _ _ _ _ _).mp hval
        refine ⟨ν, ![γ], hν, fun i ↦ by fin_cases i; simpa [prevRadius_zero, mul_one] using
          ⟨h1, h2, by linarith⟩, by simpa [Fin.last_zero] using hs2, ?_⟩
        have hrE : rHid = ![rHid 0] := by ext i; fin_cases i; rfl
        have hgE : gbarHid = ![gbarHid 0] := by ext i; fin_cases i; rfl
        rw [hrE, hgE, plRdtKernelMulti_zero_eq_plRdtKernel2]
        simp only [Matrix.cons_val_zero]
    · rintro ⟨r, gbar1, gbar2, hr, hg1, hg2, rfl⟩
      refine ⟨![r], ![gbar1], gbar2, fun i ↦ by fin_cases i; exact hr,
        fun i ↦ by fin_cases i; exact hg1, hg2, ?_⟩
      congr 1; ext w; constructor
      · rintro ⟨ν, γ, hval, rfl⟩
        obtain ⟨hν, h1, h2, h3, hs2⟩ := (isValidPlDual2_iff _ _ _ _ _ _).mp hval
        refine ⟨ν, ![γ], hν, fun i ↦ by fin_cases i; simpa [prevRadius_zero, mul_one] using
          ⟨h1, h2, by linarith⟩, by simpa [Fin.last_zero] using hs2, ?_⟩
        exact (plRdtKernelMulti_zero_eq_plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ).symm
      · rintro ⟨ν, γHid, hν, hγ, hs2, rfl⟩
        refine ⟨ν, γHid 0, ?_, ?_⟩
        · rw [isValidPlDual2_iff]
          obtain ⟨h1, h2, h3⟩ := hγ 0
          simp only [prevRadius_zero, mul_one, Matrix.cons_val_zero] at h1 h2 h3
          exact ⟨hν, h1, h2, by linarith, by simpa [Fin.last_zero] using hs2⟩
        · have hγE : γHid = ![γHid 0] := by ext i; fin_cases i; rfl
          rw [hγE, plRdtKernelMulti_zero_eq_plRdtKernel2]
          simp only [Matrix.cons_val_zero]
  · rintro ⟨c₃, hc₃, rfl⟩
    refine ⟨c₃, hc₃, ?_⟩
    rw [plRdtObjective2AtC3_def]
    congr 1; ext val; constructor
    · rintro ⟨r, gbar1, gbar2, hr, hg1, hg2, rfl⟩
      refine ⟨![r], ![gbar1], gbar2, fun i ↦ by fin_cases i; exact hr,
        fun i ↦ by fin_cases i; exact hg1, hg2, ?_⟩
      congr 1; ext w; constructor
      · rintro ⟨ν, γ, hval, rfl⟩
        obtain ⟨hν, h1, h2, h3, hs2⟩ := (isValidPlDual2_iff _ _ _ _ _ _).mp hval
        refine ⟨ν, ![γ], hν, fun i ↦ by fin_cases i; simpa [prevRadius_zero, mul_one] using
          ⟨h1, h2, by linarith⟩, by simpa [Fin.last_zero] using hs2, ?_⟩
        exact (plRdtKernelMulti_zero_eq_plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ).symm
      · rintro ⟨ν, γHid, hν, hγ, hs2, rfl⟩
        refine ⟨ν, γHid 0, ?_, ?_⟩
        · rw [isValidPlDual2_iff]
          obtain ⟨h1, h2, h3⟩ := hγ 0
          simp only [prevRadius_zero, mul_one, Matrix.cons_val_zero] at h1 h2 h3
          exact ⟨hν, h1, h2, by linarith, by simpa [Fin.last_zero] using hs2⟩
        · have hγE : γHid = ![γHid 0] := by ext i; fin_cases i; rfl
          rw [hγE, plRdtKernelMulti_zero_eq_plRdtKernel2]
          simp only [Matrix.cons_val_zero]
    · rintro ⟨rHid, gbarHid, gbarLast, hr, hg, hgL, rfl⟩
      refine ⟨rHid 0, gbarHid 0, gbarLast, hr 0, hg 0, hgL, ?_⟩
      congr 1; ext w; constructor
      · rintro ⟨ν, γHid, hν, hγ, hs2, rfl⟩
        refine ⟨ν, γHid 0, ?_, ?_⟩
        · rw [isValidPlDual2_iff]
          obtain ⟨h1, h2, h3⟩ := hγ 0
          simp only [prevRadius_zero, mul_one] at h1 h2 h3
          exact ⟨hν, h1, h2, by linarith, by simpa [Fin.last_zero] using hs2⟩
        · have hrE : rHid = ![rHid 0] := by ext i; fin_cases i; rfl
          have hgE : gbarHid = ![gbarHid 0] := by ext i; fin_cases i; rfl
          have hγE : γHid = ![γHid 0] := by ext i; fin_cases i; rfl
          rw [hrE, hgE, hγE, plRdtKernelMulti_zero_eq_plRdtKernel2]
          simp only [Matrix.cons_val_zero]
      · rintro ⟨ν, γ, hval, rfl⟩
        obtain ⟨hν, h1, h2, h3, hs2⟩ := (isValidPlDual2_iff _ _ _ _ _ _).mp hval
        refine ⟨ν, ![γ], hν, fun i ↦ by fin_cases i; simpa [prevRadius_zero, mul_one] using
          ⟨h1, h2, by linarith⟩, by simpa [Fin.last_zero] using hs2, ?_⟩
        have hrE : rHid = ![rHid 0] := by ext i; fin_cases i; rfl
        have hgE : gbarHid = ![gbarHid 0] := by ext i; fin_cases i; rfl
        rw [hrE, hgE, plRdtKernelMulti_zero_eq_plRdtKernel2]
        simp only [Matrix.cons_val_zero]

/-- Two-valued sign indicator (`1` if `0 < u`, `-1` if `u ≤ 0`) matching `activeSupportCard`. -/
noncomputable def posSignInd (u : ℝ) : ℝ :=
  if 0 < u then 1 else -1

theorem posSignInd_def (u : ℝ) : posSignInd u = if 0 < u then 1 else -1 := by
  unfold posSignInd; rfl

theorem activeSupportCard_eq_half_sum_one_add_posSignInd {m : ℕ} (t : Fin m → ℝ)
    {s : ℝ} (hs : 0 < s) :
    (activeSupportCard t : ℝ) = (1 / 2) * ∑ j : Fin m, (1 + posSignInd (t j / s)) := by
  rw [TauCeti.Probability.activeSupportCard_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 < t j
  · have hj' : 0 < t j / s := div_pos hj hs
    simp [posSignInd, hj, hj']; norm_num
  · have hj' : ¬ 0 < t j / s := mt (div_pos_iff_of_pos_right hs).mp hj
    simp [posSignInd, hj, hj']

theorem add_fq2Bar_le_sq_add_mul_posSignInd (g₂ : ℝ) {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) (u : ℝ) :
    g₂ ^ 2 + fq2Bar g₂ ν₁ ≤ (g₂ - u) ^ 2 + ν₁ * posSignInd u := by
  have hsInf_le : ∀ w : ℝ, g₂ ^ 2 + fq2Bar g₂ ν₁ ≤ fq2InnerObj g₂ ν₁ w := fun w ↦ by
    rw [← sInf_fq2InnerObj_eq_add_fq2Bar g₂ hν₁]
    refine csInf_le ⟨-ν₁, fun _ ⟨z, hz⟩ ↦ ?_⟩ ⟨w, rfl⟩
    rw [hz, fq2InnerObj_def]
    rcases lt_trichotomy z 0 with hz' | rfl | hz'
    · rw [realSign_of_neg hz']; nlinarith [sq_nonneg (g₂ - z)]
    · rw [realSign_zero]; nlinarith [sq_nonneg g₂]
    · rw [realSign_of_pos hz']; nlinarith [sq_nonneg (g₂ - z)]
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · have h := hsInf_le u
    rw [fq2InnerObj_def, realSign_of_pos hu] at h
    rw [posSignInd_def, ite_eq_left hu]; exact h
  · rw [posSignInd_def]; simp only [lt_irrefl, ↓reduceIte, sub_zero]; rw [fq2Bar_def]
    split_ifs with hg₀ hga
    · nlinarith [sq_nonneg g₂]
    · linarith
    · push Not at hg₀ hga
      have hsq : 2 * ν₁ ≤ g₂ ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm.le.trans (by nlinarith [Real.sqrt_nonneg (2 * ν₁)])
      linarith
  · have h := hsInf_le u
    rw [fq2InnerObj_def, realSign_of_neg hu] at h
    rw [posSignInd_def, ite_eq_right (not_lt_of_gt hu)]; exact h

theorem mode_threshold_cast_eq_bridge (mode : InjectivityMode) (n : ℕ) :
    (mode.threshold n : ℝ) = (mode.threshold 1 : ℝ) * (n : ℝ) := by
  cases mode <;> simp [Nat.cast_mul]

/-- Finite-index intersection of events whose probabilities each tend to `1` also tends to `1`. -/
theorem tendsto_measureReal_iInter_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {ι : Type*} [Finite ι] (S : ι → ∀ n, Set (Ω n))
    (hS_m : ∀ i n, MeasurableSet (S i n))
    (hS_t : ∀ i, Tendsto (fun n ↦ (μ n).real (S i n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (μ n).real (⋂ i : ι, S i n)) atTop (nhds 1) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι,
      (∀ n, MeasurableSet (⋂ i ∈ s, S i n)) ∧
        Tendsto (fun n ↦ (μ n).real (⋂ i ∈ s, S i n)) atTop (nhds 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ by simp, ?_⟩
      simp
    | @insert a s ha ih =>
      have heq : ∀ n, (⋂ i ∈ insert a s, S i n) = S a n ∩ ⋂ i ∈ s, S i n := fun n ↦ by
        ext x; simp
      simp_rw [heq]
      exact ⟨fun n ↦ (hS_m a n).inter (ih.1 n),
        tendsto_measureReal_inter_one μ (S a) (fun n ↦ ⋂ i ∈ s, S i n)
          (hS_m a) ih.1 (hS_t a) ih.2⟩
  simpa using (hfin Finset.univ).2

/-- Weak law of large numbers in `Measure.real` for an `L²` observable along `m n → ∞`. -/
theorem tendsto_measureReal_pi_sum_div_sub_integral_lt {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_mem : MemLp f 2 ν)
    {m : ℕ → ℕ} (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ ν).real
        {x : Fin (m n) → Ω | |(∑ j, f (x j)) / (m n : ℝ) - ∫ a, f a ∂ν| < t})
      atTop (nhds 1) := by
  refine tendsto_measureReal_one_of_one_sub_le
    (fun n ↦ Measure.pi fun _ : Fin (m n) ↦ ν)
    (fun n ↦ {x : Fin (m n) → Ω | |(∑ j, f (x j)) / (m n : ℝ) - ∫ a, f a ∂ν| < t})
    (fun n ↦ Var[f; ν] / ((m n : ℝ) * t ^ 2))
    ((tendsto_const_nhds (x := Var[f; ν])).div_atTop
      (by simpa [mul_comm] using Filter.Tendsto.pos_mul_atTop
            (pow_pos ht 2) (tendsto_const_nhds (x := t ^ 2)) hm)) ?_
  filter_upwards [hm.eventually_ge_atTop (1 : ℝ)] with n hn1
  have hm_pos : 0 < m n := by
    by_contra h0
    have hz : m n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, Nat.cast_zero] at hn1
    norm_num at hn1
  have : Nonempty (Fin (m n)) := ⟨⟨0, hm_pos⟩⟩
  let μn := Measure.pi fun _ : Fin (m n) ↦ ν
  let S : Set (Fin (m n) → Ω) :=
    {x | |(∑ j, f (x j)) / (m n : ℝ) - ∫ a, f a ∂ν| < t}
  have hfn_meas : Measurable (fun x : Fin (m n) → Ω ↦
      |(∑ j, f (x j)) / (m n : ℝ) - ∫ a, f a ∂ν|) :=
    continuous_abs.measurable.comp
      (((Finset.measurable_sum Finset.univ fun j _ ↦
        hf_meas.comp (measurable_pi_apply j)).div_const _).sub_const _)
  have hS_meas : MeasurableSet S := measurableSet_lt hfn_meas measurable_const
  have hcompl : Sᶜ = {x : Fin (m n) → Ω |
      t ≤ |(∑ j, f (x j)) / Fintype.card (Fin (m n)) - ∫ a, f a ∂ν|} := by
    ext x; simp [S, not_lt]
  have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin (m n)) hf_mem ht
  have hreal : μn.real Sᶜ ≤ Var[f; ν] / ((m n : ℝ) * t ^ 2) := by
    rw [hcompl, Measure.real]
    have hrhs_nn : 0 ≤ Var[f; ν] / ((m n : ℝ) * t ^ 2) :=
      div_nonneg (variance_nonneg f ν) (by positivity)
    calc (μn {x | t ≤ |(∑ j, f (x j)) / Fintype.card (Fin (m n)) - ∫ a, f a ∂ν|}).toReal
        ≤ (ENNReal.ofReal (Var[f; ν] / (Fintype.card (Fin (m n)) * t ^ 2))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = Var[f; ν] / ((m n : ℝ) * t ^ 2) := by
          rw [Fintype.card_fin, ENNReal.toReal_ofReal hrhs_nn]
  rw [probReal_compl_eq_one_sub hS_meas] at hreal
  linarith

private lemma memLp_two_sq_gaussianReal :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) := by
  have h := TauCeti.memLp_two_eval_gaussianReal 0 1 (Polynomial.X ^ 2)
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h

theorem memLp_two_sq_add_fq2Bar {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) :
    MemLp (fun g : ℝ ↦ g ^ 2 + fq2Bar g ν₁) 2 (gaussianReal 0 1) := by
  have hdom : MemLp (fun g : ℝ ↦ (Polynomial.X ^ 2 + Polynomial.C ν₁).eval g) 2
      (gaussianReal 0 1) :=
    TauCeti.memLp_two_eval_gaussianReal 0 1 (Polynomial.X ^ 2 + Polynomial.C ν₁)
  refine MemLp.mono' hdom
    (((continuous_id.pow 2).add (continuous_fq2Bar hν₁)).aestronglyMeasurable)
    (Eventually.of_forall fun g ↦ ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Real.norm_eq_abs]
  rw [fq2Bar_def]
  split_ifs with hg₀ hga
  · rw [show g ^ 2 + (-g ^ 2 - ν₁) = -ν₁ by ring, abs_neg, abs_of_nonneg hν₁]
    linarith [sq_nonneg g]
  · rw [abs_le]; constructor <;> linarith [sq_nonneg g]
  · rw [show g ^ 2 + (-g ^ 2 + ν₁) = ν₁ by ring, abs_of_nonneg hν₁]
    linarith [sq_nonneg g]

theorem memLp_two_fq1Bar_prod {gbar1 γ : ℝ} (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) :
    MemLp (fun p : ℝ × ℝ ↦ fq1Bar p.1 p.2 gbar1 γ) 2
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let μ := gaussianReal 0 1
  let c₁ : ℝ := 1 / (4 * gbar1) + 2 / (4 * gbar1 * (1 + 4 * γ * gbar1))
  let c₂ : ℝ := 8 * gbar1 ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1))
  have h1 : MemLp (fun x : ℝ ↦ (Polynomial.C c₁ * Polynomial.X ^ 2).eval x) 2 μ :=
    TauCeti.memLp_two_eval_gaussianReal 0 1 _
  have h2 : MemLp (fun x : ℝ ↦ (Polynomial.C c₂ * Polynomial.X ^ 2).eval x) 2 μ :=
    TauCeti.memLp_two_eval_gaussianReal 0 1 _
  have hmp1 : MeasurePreserving Prod.fst (μ.prod μ) μ := ⟨measurable_fst, Measure.fst_prod⟩
  have hmp2 : MeasurePreserving Prod.snd (μ.prod μ) μ := ⟨measurable_snd, Measure.snd_prod⟩
  have hdom : MemLp (fun p : ℝ × ℝ ↦ c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2) 2 (μ.prod μ) := by
    have h1p : MemLp (fun p : ℝ × ℝ ↦ c₁ * p.1 ^ 2) 2 (μ.prod μ) := by
      simpa only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] using h1.comp_measurePreserving hmp1
    have h2p : MemLp (fun p : ℝ × ℝ ↦ c₂ * p.2 ^ 2) 2 (μ.prod μ) := by
      simpa only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] using h2.comp_measurePreserving hmp2
    exact h1p.add h2p
  refine MemLp.mono' hdom (continuous_fq1Bar hgbar1 hden).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  let D : ℝ := 4 * gbar1 * (1 + 4 * γ * gbar1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hrl_sq : relu (p.1 - 2 * p.2 * gbar1) ^ 2 ≤ (p.1 - 2 * p.2 * gbar1) ^ 2 := by
    rcases le_total (p.1 - 2 * p.2 * gbar1) 0 with h | h <;> simp [relu_def, h, sq_nonneg]
  have hquad : (p.1 - 2 * p.2 * gbar1) ^ 2 ≤ 2 * p.1 ^ 2 + 8 * gbar1 ^ 2 * p.2 ^ 2 := by
    nlinarith [sq_nonneg (p.1 + 2 * p.2 * gbar1)]
  have hq_abs : |p.1 ^ 2 / (4 * gbar1) - relu (p.1 - 2 * p.2 * gbar1) ^ 2 / D| ≤
      c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2 := by
    have hdiv_le : relu (p.1 - 2 * p.2 * gbar1) ^ 2 / D ≤
        (2 * p.1 ^ 2 + 8 * gbar1 ^ 2 * p.2 ^ 2) / D :=
      div_le_div_of_nonneg_right (hrl_sq.trans hquad) hD.le
    have hdiv_nn : 0 ≤ relu (p.1 - 2 * p.2 * gbar1) ^ 2 / D := div_nonneg (sq_nonneg _) hD.le
    have hp1_nn : 0 ≤ p.1 ^ 2 / (4 * gbar1) := div_nonneg (sq_nonneg _) (by positivity)
    have hrhs : p.1 ^ 2 / (4 * gbar1) + (2 * p.1 ^ 2 + 8 * gbar1 ^ 2 * p.2 ^ 2) / D =
        c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2 := by
      dsimp [c₁, c₂, D]; ring
    rw [abs_le]
    constructor <;> linarith
  rw [fq1Bar_def]
  change |if p.1 ≤ 0 then min 0 (p.1 ^ 2 / (4 * gbar1) - relu (p.1 - 2 * p.2 * gbar1) ^ 2 / D)
    else p.1 ^ 2 / (4 * gbar1) - relu (p.1 - 2 * p.2 * gbar1) ^ 2 / D| ≤
      c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2
  split_ifs
  · rcases le_total 0 (p.1 ^ 2 / (4 * gbar1) - relu (p.1 - 2 * p.2 * gbar1) ^ 2 / D) with hm | hm
    · rw [min_eq_left hm, abs_zero]
      exact add_nonneg (mul_nonneg (by dsimp [c₁]; positivity) (sq_nonneg _))
        (mul_nonneg (by dsimp [c₂]; positivity) (sq_nonneg _))
    · rw [min_eq_right hm]; exact hq_abs
  · exact hq_abs

theorem tendsto_measureReal_pi_sq_div_sub_one_lt {m : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).real
        {x : Fin (m n) → ℝ | |(∑ j, x j ^ 2) / (m n : ℝ) - 1| < t})
      atTop (nhds 1) := by
  have hint_sq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
    simpa using hvar
  simpa only [hint_sq] using
    tendsto_measureReal_pi_sum_div_sub_integral_lt (f := fun x : ℝ ↦ x ^ 2)
      (continuous_id.pow 2).measurable memLp_two_sq_gaussianReal hm ht

theorem tendsto_measureReal_pi_fq2_lt {m : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop) {ν₁ t : ℝ} (hν₁ : 0 ≤ ν₁) (ht : 0 < t) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).real
        {g : Fin (m n) → ℝ | |(∑ j, (g j ^ 2 + fq2Bar (g j) ν₁)) / (m n : ℝ) - fq2 ν₁| < t})
      atTop (nhds 1) := by
  rw [← integral_sq_add_fq2Bar_gaussianReal hν₁]
  exact tendsto_measureReal_pi_sum_div_sub_integral_lt (f := fun g : ℝ ↦ g ^ 2 + fq2Bar g ν₁)
    ((continuous_id.pow 2).add (continuous_fq2Bar hν₁)).measurable
    (memLp_two_sq_add_fq2Bar hν₁) hm ht

theorem tendsto_measureReal_prod_fq1_lt {m : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop) {gbar1 γ t : ℝ}
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) (ht : 0 < t) :
    Tendsto (fun n ↦
        ((Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)).real
        {p : (Fin (m n) → ℝ) × (Fin (m n) → ℝ) |
          |(∑ i, fq1Bar (p.1 i) (p.2 i) gbar1 γ) / (m n : ℝ) - fq1 gbar1 γ| < t})
      atTop (nhds 1) := by
  have hpi := tendsto_measureReal_pi_sum_div_sub_integral_lt
    (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun p : ℝ × ℝ ↦ fq1Bar p.1 p.2 gbar1 γ)
    (continuous_fq1Bar hgbar1 hden).measurable (memLp_two_fq1Bar_prod hgbar1 hden) hm ht
  rw [← fq1_def] at hpi
  refine hpi.congr fun n ↦ ?_
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (m n))
  have he := MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (m n))
    (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)
  let S : Set ((Fin (m n) → ℝ) × (Fin (m n) → ℝ)) :=
    {p | |(∑ i, fq1Bar (p.1 i) (p.2 i) gbar1 γ) / (m n : ℝ) - fq1 gbar1 γ| < t}
  have hcont : Continuous (fun p : (Fin (m n) → ℝ) × (Fin (m n) → ℝ) ↦
      |(∑ i, fq1Bar (p.1 i) (p.2 i) gbar1 γ) / (m n : ℝ) - fq1 gbar1 γ|) := by
    have hfq : Continuous (fun q : ℝ × ℝ ↦ fq1Bar q.1 q.2 gbar1 γ) :=
      continuous_fq1Bar hgbar1 hden
    have hsum : Continuous (fun p : (Fin (m n) → ℝ) × (Fin (m n) → ℝ) ↦
        ∑ i, fq1Bar (p.1 i) (p.2 i) gbar1 γ) :=
      continuous_finsetSum _ fun i _ ↦
        have hp : Continuous (fun p : (Fin (m n) → ℝ) × (Fin (m n) → ℝ) ↦ (p.1 i, p.2 i)) := by
          fun_prop
        hfq.comp hp
    exact ((hsum.div_const _).sub continuous_const).abs
  have hS_meas : MeasurableSet S := measurableSet_lt hcont.measurable measurable_const
  rw [← he.measureReal_preimage hS_meas.nullMeasurableSet]
  rfl

theorem tendsto_atTop_of_div_tendsto_pos {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α)) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop := by
  have hmul := Filter.Tendsto.pos_mul_atTop hα hm tendsto_natCast_atTop_atTop
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact div_mul_cancel₀ _ hn_ne

theorem eventually_pos_of_div_tendsto_pos {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α)) :
    ∀ᶠ n : ℕ in atTop, 0 < m n :=
  (hm.eventually (lt_mem_nhds hα)).mono fun n hn ↦ by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn

end

/-! ### Part 2: 2-Layer Dual Probability Concentration and Unconditional Injectivity Bridge -/

private lemma mp_dual2_g2 (m₀ m₁ m₂ : ℕ) :
    MeasurePreserving (fun G : GaussianDual2 m₀ m₁ m₂ ↦ G.2.1)
      (gaussianDual2Measure m₀ m₁ m₂) (Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1) := by
  rw [gaussianDual2Measure_def]
  exact measurePreserving_fst.comp measurePreserving_snd

private lemma mp_dual2_h1 (m₀ m₁ m₂ : ℕ) :
    MeasurePreserving (fun G : GaussianDual2 m₀ m₁ m₂ ↦ G.2.2.1)
      (gaussianDual2Measure m₀ m₁ m₂) (Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1) := by
  rw [gaussianDual2Measure_def]
  exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)

private lemma mp_dual2_h2 (m₀ m₁ m₂ : ℕ) :
    MeasurePreserving (fun G : GaussianDual2 m₀ m₁ m₂ ↦ G.2.2.2)
      (gaussianDual2Measure m₀ m₁ m₂) (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1) := by
  rw [gaussianDual2Measure_def]
  exact measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)

private lemma mp_dual2_g1_h2 (m₀ m₁ m₂ : ℕ) :
    MeasurePreserving (fun G : GaussianDual2 m₀ m₁ m₂ ↦ (G.1, G.2.2.2))
      (gaussianDual2Measure m₀ m₁ m₂)
      ((Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1)) := by
  rw [gaussianDual2Measure_def]
  exact (MeasurePreserving.id _).prod (measurePreserving_snd.comp measurePreserving_snd)

private lemma rdt2_cell_box_lower (mode : InjectivityMode) {m₀ m₁ m₂ : ℕ}
    (n : ℕ) (hn_pos : (0 : ℝ) < n) (hm0_cast : (m₀ : ℝ) = n)
    (hm1_r : 0 < (m₁ : ℝ)) (hm2_r : 0 < (m₂ : ℝ))
    (G : GaussianDual2 m₀ m₁ m₂) (z' : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
    {α₁ α₂ r g1 g2 ν γ φ δg ε₁ : ℝ}
    (hr : 0 < r) (hg1 : 0 < g1) (hg2 : 0 < g2) (hν : 0 ≤ ν) (hden : 0 < 1 + 4 * γ * g1)
    (hδg : δg = φ / 16) (hε₁ : ε₁ = φ / 32)
    (hrz : euclNorm (reluVec z') = r * √(n : ℝ)) (ht_inj : fInj mode m₀ t < 0)
    (hk₁ : g1 + (euclNorm (fun i ↦ G.1 i - z' i) / √(n : ℝ)) ^ 2 / (4 * g1) - δg / 4 ≤
      euclNorm (fun i ↦ G.1 i - z' i) / √(n : ℝ))
    (hk₂ : g2 + ((√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) /
        √(n : ℝ)) ^ 2 / (4 * g2) - δg / 4 ≤
      (√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) / √(n : ℝ))
    (h_h1 : euclNorm G.2.2.1 ≤ (1 + ε₁) * √(n : ℝ))
    (h_fq1 : α₁ * fq1 g1 γ - φ / 32 ≤
      (m₁ : ℝ) / (n : ℝ) * ((∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) g1 γ) / (m₁ : ℝ)))
    (h_fq2 : α₂ * (r ^ 2 * fq2 (4 * g2 * ν / r ^ 2)) / (4 * g2) -
        ν * (2 * (mode.threshold 1 : ℝ) - α₂) - φ / 32 ≤
      (m₂ : ℝ) / (n : ℝ) * (r ^ 2 / (4 * g2)) *
        ((∑ j : Fin m₂, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (4 * g2 * ν / r ^ 2))) / (m₂ : ℝ)) -
        ν * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (n : ℝ)))
    (hkern : 7 * φ / 8 ≤ rdtKernel2 mode α₁ α₂ r g1 g2 ν γ) :
    (3 * φ / 4) * √(n : ℝ) ≤
      euclNorm (fun i ↦ G.1 i - z' i) - euclNorm G.2.2.1 +
        (√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) +
        (√(n : ℝ))⁻¹ * (∑ i : Fin m₁, relu (z' i) * G.2.2.2 i) := by
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let ν₁ : ℝ := 4 * g2 * ν / r ^ 2
  have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  let S₁ : ℝ :=
    (m₁ : ℝ) / (n : ℝ) * ((∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) g1 γ) / (m₁ : ℝ))
  let S₂ : ℝ :=
    (m₂ : ℝ) / (n : ℝ) * (r ^ 2 / (4 * g2)) *
      ((∑ j : Fin m₂, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) ν₁)) / (m₂ : ℝ)) -
      ν * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (n : ℝ))
  have hnorm1 : (g1 - δg / 4) * √(n : ℝ) +
      (∑ i : Fin m₁, (G.1 i - z' i) ^ 2) / (4 * g1 * √(n : ℝ)) ≤
      euclNorm (fun i ↦ G.1 i - z' i) := by
    have hm := mul_le_mul_of_nonneg_right hk₁ hsn_pos.le
    have hu1_sq : (euclNorm (fun i ↦ G.1 i - z' i) / √(n : ℝ)) ^ 2 / (4 * g1) * √(n : ℝ) =
        (∑ i : Fin m₁, (G.1 i - z' i) ^ 2) / (4 * g1 * √(n : ℝ)) := by
      rw [div_pow, euclNorm_sq]; field_simp [hsn_pos.ne', hg1.ne']
    have hdiv : euclNorm (fun i ↦ G.1 i - z' i) / √(n : ℝ) * √(n : ℝ) =
        euclNorm (fun i ↦ G.1 i - z' i) := div_mul_cancel₀ _ hsn_pos.ne'
    nlinarith only [hm, hu1_sq, hdiv]
  have hrz_sq : ∑ i : Fin m₁, relu (z' i) ^ 2 = r ^ 2 * (n : ℝ) := by
    have h1 : ∑ i : Fin m₁, relu (z' i) ^ 2 = euclNorm (reluVec z') ^ 2 := by
      rw [euclNorm_sq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.Probability.reluVec_apply]
    rw [h1, hrz, mul_pow, Real.sq_sqrt hn_pos.le]
  have hB_cell : (g1 - δg / 4 - γ * r ^ 2 + S₁) * √(n : ℝ) ≤
      euclNorm (fun i ↦ G.1 i - z' i) +
        (√(n : ℝ))⁻¹ * ∑ i : Fin m₁, relu (z' i) * G.2.2.2 i := by
    have hsum_fq1 : ∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) g1 γ ≤
        ∑ i : Fin m₁, fq1InnerObj (G.1 i) (G.2.2.2 i) g1 γ (z' i) :=
      Finset.sum_le_sum fun i _ ↦ fq1Bar_le_fq1InnerObj hg1 hden (z' i)
    have hsum_eq : (√(n : ℝ))⁻¹ * ∑ i : Fin m₁, fq1InnerObj (G.1 i) (G.2.2.2 i) g1 γ (z' i) =
        (∑ i : Fin m₁, (G.1 i - z' i) ^ 2) / (4 * g1 * √(n : ℝ)) +
          (√(n : ℝ))⁻¹ * (∑ i : Fin m₁, relu (z' i) * G.2.2.2 i) + γ * r ^ 2 * √(n : ℝ) := by
      simp_rw [fq1InnerObj_def, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hrz_sq]
      field_simp [hsn_pos.ne', hg1.ne']
      ring_nf; rw [Real.sq_sqrt hn_pos.le]
    have hS1_eq : S₁ * √(n : ℝ) =
        (√(n : ℝ))⁻¹ * ∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) g1 γ := by
      dsimp [S₁]; field_simp [hsn_pos.ne', hn_pos.ne', hm1_r.ne']
      rw [Real.sq_sqrt hn_pos.le]; ring
    have hm := mul_le_mul_of_nonneg_left hsum_fq1 (inv_nonneg.mpr hsn_pos.le)
    have hadd_eq : (g1 - δg / 4 - γ * r ^ 2 + S₁) * √(n : ℝ) =
        (g1 - δg / 4) * √(n : ℝ) - γ * r ^ 2 * √(n : ℝ) + S₁ * √(n : ℝ) := by ring
    linarith only [hnorm1, hm, hsum_eq, hS1_eq, hadd_eq]
  have hnorm2 : (g2 - δg / 4) * √(n : ℝ) +
      (√(n : ℝ))⁻¹ * (r ^ 2 / (4 * g2)) *
        ∑ j : Fin m₂, (G.2.1 j - t j / (r * √(n : ℝ))) ^ 2 ≤
      (√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) := by
    have hm := mul_le_mul_of_nonneg_right hk₂ hsn_pos.le
    have hu2_sq : ((√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) /
        √(n : ℝ)) ^ 2 / (4 * g2) * √(n : ℝ) =
        (√(n : ℝ))⁻¹ * (r ^ 2 / (4 * g2)) *
          ∑ j : Fin m₂, (G.2.1 j - t j / (r * √(n : ℝ))) ^ 2 := by
      rw [div_pow, mul_pow, euclNorm_sq]
      have hterm : ∑ j : Fin m₂, ((r * √(n : ℝ)) * G.2.1 j - t j) ^ 2 =
          (r * √(n : ℝ)) ^ 2 * ∑ j : Fin m₂, (G.2.1 j - t j / (r * √(n : ℝ))) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hr.ne', hsn_pos.ne']
      rw [hterm]; field_simp [hsn_pos.ne', hg2.ne']
    have hdiv : (√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) /
        √(n : ℝ) * √(n : ℝ) =
        (√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) :=
      div_mul_cancel₀ _ hsn_pos.ne'
    nlinarith only [hm, hu2_sq, hdiv]
  have hinj_le : (activeSupportCard t : ℝ) ≤ (mode.threshold 1 : ℝ) * (n : ℝ) := by
    have hfi' : (activeSupportCard t : ℝ) ≤ (mode.threshold m₀ : ℝ) := by
      exact_mod_cast ((fInj_lt_zero_iff mode m₀ t).mp ht_inj).le
    rwa [mode_threshold_cast_eq_bridge mode m₀, hm0_cast] at hfi'
  have hcard := activeSupportCard_eq_half_sum_one_add_posSignInd t (mul_pos hr hsn_pos)
  have hν_nonpos : (2 * ν / √(n : ℝ)) *
      ((1 / 2) * (∑ j : Fin m₂, (1 + posSignInd (t j / (r * √(n : ℝ))))) -
        (mode.threshold 1 : ℝ) * (n : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith only [hν]) hsn_pos.le)
      (by linarith only [hinj_le, hcard])
  have hC_cell : (g2 - δg / 4 + S₂) * √(n : ℝ) ≤
      (√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) := by
    have hsum_fq2 : ∑ j : Fin m₂, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) ν₁) ≤
        ∑ j : Fin m₂,
          ((G.2.1 j - t j / (r * √(n : ℝ))) ^ 2 +
            ν₁ * posSignInd (t j / (r * √(n : ℝ)))) :=
      Finset.sum_le_sum fun j _ ↦
        add_fq2Bar_le_sq_add_mul_posSignInd (G.2.1 j) hν₁ (t j / (r * √(n : ℝ)))
    have hcoef_ν : (√(n : ℝ))⁻¹ * (r ^ 2 / (4 * g2)) * ν₁ = ν / √(n : ℝ) := by
      dsimp [ν₁]; field_simp [hsn_pos.ne', hg2.ne', hr.ne']
    have hsum_eq : (√(n : ℝ))⁻¹ * (r ^ 2 / (4 * g2)) *
        ∑ j : Fin m₂,
          ((G.2.1 j - t j / (r * √(n : ℝ))) ^ 2 + ν₁ * posSignInd (t j / (r * √(n : ℝ)))) =
        (√(n : ℝ))⁻¹ * (r ^ 2 / (4 * g2)) *
            ∑ j : Fin m₂, (G.2.1 j - t j / (r * √(n : ℝ))) ^ 2 +
          (ν / √(n : ℝ)) * ∑ j : Fin m₂, posSignInd (t j / (r * √(n : ℝ))) := by
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc, hcoef_ν]
    have hconst_eq : (2 * ν / √(n : ℝ)) *
        ((1 / 2) * (∑ j : Fin m₂, (1 + posSignInd (t j / (r * √(n : ℝ))))) -
          (mode.threshold 1 : ℝ) * (n : ℝ)) =
        -ν * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (n : ℝ)) * √(n : ℝ) +
          (ν / √(n : ℝ)) * ∑ j : Fin m₂, posSignInd (t j / (r * √(n : ℝ))) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      field_simp [hsn_pos.ne', hn_pos.ne']
      ring_nf; rw [Real.sq_sqrt hn_pos.le]; ring_nf
    have hS2_eq : S₂ * √(n : ℝ) =
        (√(n : ℝ))⁻¹ * (r ^ 2 / (4 * g2)) *
            ∑ j : Fin m₂, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) ν₁) -
          ν * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (n : ℝ)) * √(n : ℝ) := by
      dsimp [S₂]; field_simp [hsn_pos.ne', hn_pos.ne', hm2_r.ne', hg2.ne']
      rw [Real.sq_sqrt hn_pos.le]; ring
    have hcoef_nn : 0 ≤ (√(n : ℝ))⁻¹ * (r ^ 2 / (4 * g2)) := by positivity
    have hm := mul_le_mul_of_nonneg_left hsum_fq2 hcoef_nn
    have hadd_eq : (g2 - δg / 4 + S₂) * √(n : ℝ) =
        (g2 - δg / 4) * √(n : ℝ) + S₂ * √(n : ℝ) := by ring
    linarith only [hnorm2, hν_nonpos, hm, hsum_eq, hconst_eq, hS2_eq, hadd_eq]
  have hker_eq : rdtKernel2 mode α₁ α₂ r g1 g2 ν γ =
      (g1 - γ * r ^ 2 + g2 - 1) + α₁ * fq1 g1 γ +
        (α₂ * (r ^ 2 * fq2 ν₁) / (4 * g2) - ν * (2 * (mode.threshold 1 : ℝ) - α₂)) := by
    rw [rdtKernel2_def]; dsimp [ν₁]; ring
  have hscalar : 3 * φ / 4 ≤
      (g1 - δg / 4 - γ * r ^ 2 + S₁) + (g2 - δg / 4 + S₂) - (1 + ε₁) := by
    have hS1' : α₁ * fq1 g1 γ - φ / 32 ≤ S₁ := h_fq1
    have hS2' : α₂ * (r ^ 2 * fq2 ν₁) / (4 * g2) - ν * (2 * (mode.threshold 1 : ℝ) - α₂) -
        φ / 32 ≤ S₂ := h_fq2
    linarith only [hkern, hker_eq, hS1', hS2', hδg, hε₁]
  have hmul := mul_le_mul_of_nonneg_right hscalar hsn_pos.le
  have hdist : ((g1 - δg / 4 - γ * r ^ 2 + S₁) + (g2 - δg / 4 + S₂) - (1 + ε₁)) * √(n : ℝ) =
      (g1 - δg / 4 - γ * r ^ 2 + S₁) * √(n : ℝ) + (g2 - δg / 4 + S₂) * √(n : ℝ) -
        (1 + ε₁) * √(n : ℝ) := by ring
  linarith only [hmul, hdist, hB_cell, hC_cell, h_h1]

private lemma euclNorm_add_le_bridge {d : ℕ} (u v : Fin d → ℝ) :
    euclNorm (u + v) ≤ euclNorm u + euclNorm v := by
  rw [euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp, WithLp.toLp_add]
  exact norm_add_le _ _

private lemma rdt2_perturbation_gap {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) (z z' : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
    {r s δ Bh2 Bg2 : ℝ}
    (hs : 0 < s) (hz'_rv : euclNorm (reluVec z') = r * s)
    (hz'_diff : euclNorm (z' - z) ≤ 4 * δ * s)
    (hrv_diff : euclNorm (reluVec z' - reluVec z) ≤ 2 * δ * s)
    (h_h2_norm : euclNorm G.2.2.2 ≤ Bh2 * s)
    (h_g2_norm : euclNorm G.2.1 ≤ Bg2 * s) :
    (euclNorm (fun i ↦ G.1 i - z' i) - euclNorm G.2.2.1 +
        s⁻¹ * euclNorm (fun j ↦ (r * s) * G.2.1 j - t j) +
        s⁻¹ * (∑ i, relu (z' i) * G.2.2.2 i)) -
      (euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.1 +
        s⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
        s⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)) ≤
      (4 + 2 * Bh2 + 2 * Bg2) * δ * s := by
  have htri1 : euclNorm (fun i ↦ G.1 i - z' i) ≤
      euclNorm (fun i ↦ G.1 i - z i) + euclNorm (z' - z) := by
    have hrew : (fun i ↦ G.1 i - z' i) = (fun i ↦ G.1 i - z i) + (-(1 : ℝ) • (z' - z)) := by
      ext i; simp
    have hle : euclNorm (fun i ↦ G.1 i - z' i) ≤
        euclNorm (fun i ↦ G.1 i - z i) + euclNorm (-(1 : ℝ) • (z' - z)) := by
      rw [hrew]; exact euclNorm_add_le_bridge _ _
    rw [euclNorm_smul, abs_neg, abs_one, one_mul] at hle
    exact hle
  have hsum_diff : s⁻¹ * ∑ i : Fin m₁, relu (z' i) * G.2.2.2 i -
      s⁻¹ * ∑ i : Fin m₁, relu (z i) * G.2.2.2 i ≤ 2 * δ * Bh2 * s := by
    have hBh2_nn : 0 ≤ Bh2 :=
      nonneg_of_mul_nonneg_left ((euclNorm_nonneg _).trans h_h2_norm) hs
    have hδ_nn : 0 ≤ δ := by
      have h1 := (euclNorm_nonneg (reluVec z' - reluVec z)).trans hrv_diff
      nlinarith only [h1, hs]
    have hrew : (∑ i : Fin m₁, relu (z' i) * G.2.2.2 i) -
        (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) =
        ∑ i : Fin m₁, (reluVec z' - reluVec z) i * G.2.2.2 i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.sub_apply, TauCeti.Probability.reluVec_apply]; ring
    have hcs : (∑ i : Fin m₁, (reluVec z' - reluVec z) i * G.2.2.2 i) ≤
        (2 * δ * s) * (Bh2 * s) := by
      calc _ ≤ |∑ i : Fin m₁, (reluVec z' - reluVec z) i * G.2.2.2 i| := le_abs_self _
        _ ≤ euclNorm (reluVec z' - reluVec z) * euclNorm G.2.2.2 := abs_sum_mul_le_euclNorm _ _
        _ ≤ (2 * δ * s) * (Bh2 * s) :=
            mul_le_mul hrv_diff h_h2_norm (euclNorm_nonneg _) (mul_nonneg (by positivity) hs.le)
    rw [← mul_sub, hrew]
    calc s⁻¹ * ∑ i, (reluVec z' - reluVec z) i * G.2.2.2 i
        ≤ s⁻¹ * ((2 * δ * s) * (Bh2 * s)) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hs.le)
      _ = 2 * δ * Bh2 * s := by field_simp [hs.ne']
  have htri2 : s⁻¹ * euclNorm (fun j ↦ (r * s) * G.2.1 j - t j) -
      s⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) ≤ 2 * δ * Bg2 * s := by
    have hvec : euclNorm (fun j ↦ (r * s) * G.2.1 j - t j) -
        euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) ≤
        |euclNorm (reluVec z') - euclNorm (reluVec z)| * euclNorm G.2.1 := by
      have hrew : (fun j ↦ (r * s) * G.2.1 j - t j) =
          (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
            (euclNorm (reluVec z') - euclNorm (reluVec z)) • G.2.1 := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz'_rv]; ring
      have hadd : euclNorm (fun j ↦ (r * s) * G.2.1 j - t j) ≤
          euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
            euclNorm ((euclNorm (reluVec z') - euclNorm (reluVec z)) • G.2.1) := by
        rw [hrew]; exact euclNorm_add_le_bridge _ _
      rw [euclNorm_smul] at hadd; linarith only [hadd]
    have hrev : |euclNorm (reluVec z') - euclNorm (reluVec z)| ≤
        euclNorm (reluVec z' - reluVec z) := by
      have h1 := sub_le_euclNorm_sub (reluVec z) (reluVec z')
      have h2 := sub_le_euclNorm_sub (reluVec z') (reluVec z)
      have hneg : euclNorm (reluVec z - reluVec z') = euclNorm (reluVec z' - reluVec z) := by
        have : reluVec z - reluVec z' = (-1 : ℝ) • (reluVec z' - reluVec z) := by ext i; simp
        rw [this, euclNorm_smul]; simp
      rw [abs_sub_le_iff]; constructor <;> linarith only [h1, h2, hneg]
    have hbnd : |euclNorm (reluVec z') - euclNorm (reluVec z)| * euclNorm G.2.1 ≤
        (2 * δ * s) * (Bg2 * s) :=
      mul_le_mul (hrev.trans hrv_diff) h_g2_norm (euclNorm_nonneg _)
        (le_trans (abs_nonneg _) (hrev.trans hrv_diff))
    rw [← mul_sub]
    calc s⁻¹ * (euclNorm (fun j ↦ (r * s) * G.2.1 j - t j) -
          euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j))
        ≤ s⁻¹ * ((2 * δ * s) * (Bg2 * s)) :=
          mul_le_mul_of_nonneg_left (hvec.trans hbnd) (inv_nonneg.mpr hs.le)
      _ = 2 * δ * Bg2 * s := by field_simp [hs.ne']
  have hcomb : (4 + 2 * Bh2 + 2 * Bg2) * δ * s =
      4 * δ * s + 2 * δ * Bh2 * s + 2 * δ * Bg2 * s := by ring
  linarith only [htri1, hz'_diff, hsum_diff, htri2, hcomb]

private lemma tendsto_measureReal_fRd2Ball_ge_half_of_rdtObjective2_pos (mode : InjectivityMode)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hpos : 0 < rdtObjective2 mode α₁ α₂) :
    let φ := rdtObjective2 mode α₁ α₂
    let R₁ := 2 * (√α₁ + 1) + 1
    let R₂ := 2 * R₁ * (√α₂ + √α₁) + 1
    Tendsto (fun n ↦ (gaussianDual2Measure (m n 0) (m n 1) (m n 2)).real
        {G | φ / 2 ≤ fRd2Ball mode R₁ R₂ G})
      atTop (nhds 1) := by
  classical
  intro φ R₁ R₂
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
  obtain ⟨hm0, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁, α₂]).mp hprop
  have hm0_lim : Tendsto (fun n : ℕ ↦ (m n 0 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.congr fun n ↦ (hm0 n).symm ▸ rfl
  have hm1_div : Tendsto (fun n ↦ (m n 1 : ℝ) / (n : ℝ)) atTop (nhds α₁) := by simpa using hlim 1
  have hm2_div : Tendsto (fun n ↦ (m n 2 : ℝ) / (n : ℝ)) atTop (nhds α₂) := by simpa using hlim 2
  have hm1_lim : Tendsto (fun n : ℕ ↦ (m n 1 : ℝ)) atTop atTop :=
    tendsto_atTop_of_div_tendsto_pos hα₁ hm1_div
  have hm2_lim : Tendsto (fun n : ℕ ↦ (m n 2 : ℝ)) atTop atTop :=
    tendsto_atTop_of_div_tendsto_pos hα₂ hm2_div
  let ε₁ : ℝ := φ / 32
  have hε₁ : 0 < ε₁ := by positivity
  let Bh2 : ℝ := √(2 * (α₁ + 1))
  let Bg2 : ℝ := √(2 * (α₂ + 1))
  have hBh2 : 0 < Bh2 := by dsimp [Bh2]; positivity
  have hBg2 : 0 < Bg2 := by dsimp [Bg2]; positivity
  let Cpert : ℝ := 4 + 2 * Bh2 + 2 * Bg2
  have hCpert : 0 < Cpert := by dsimp [Cpert]; positivity
  let δ : ℝ := min (R₁ / 4) (φ / (16 * Cpert))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h2δ : 2 * δ < R₁ := by have := min_le_left (R₁ / 4) (φ / (16 * Cpert)); linarith
  have hδ_err : Cpert * δ ≤ φ / 16 := by
    have := min_le_right (R₁ / 4) (φ / (16 * Cpert))
    calc Cpert * δ ≤ Cpert * (φ / (16 * Cpert)) := mul_le_mul_of_nonneg_left this hCpert.le
      _ = φ / 16 := by field_simp [hCpert.ne']
  let K : ℕ := ⌊R₁ / δ⌋₊
  have hK_pos : 0 < K := Nat.floor_pos.mpr (by linarith [(lt_div_iff₀ hδ).mpr h2δ])
  have : NeZero K := ⟨hK_pos.ne'⟩
  let rGrid : Fin K → ℝ := fun k ↦ ((k.val : ℝ) + 1) * δ
  have hr_pos : ∀ k : Fin K, 0 < rGrid k := fun k ↦ by dsimp [rGrid]; positivity
  have hr_le : ∀ k : Fin K, rGrid k ≤ R₁ := fun k ↦ by
    have hk_le : (k.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast k.isLt
    have hK_le : (K : ℝ) ≤ R₁ / δ := Nat.floor_le (div_nonneg hR₁_pos.le hδ.le)
    calc rGrid k ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_right hk_le hδ.le
      _ ≤ (R₁ / δ) * δ := mul_le_mul_of_nonneg_right hK_le hδ.le
      _ = R₁ := div_mul_cancel₀ R₁ hδ.ne'
  let δg : ℝ := φ / 16
  have hδg : 0 < δg := by positivity
  let M : ℝ := 1 + ε₁ + R₁ * Bh2 + 5 * φ / 8
  have hM : 0 < M := by dsimp [M]; positivity
  let N : ℕ := max 1 ⌈M / δg⌉₊
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le one_pos (le_max_left _ _))⟩
  have hM_le : M ≤ (N : ℝ) * δg := (div_le_iff₀ hδg).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈M / δg⌉₊))
  let S_rdt : Set ℝ := {val : ℝ | ∃ r gbar1 gbar2 : ℝ, 0 < r ∧ 0 < gbar1 ∧ 0 < gbar2 ∧
    val = sSup {w : ℝ | ∃ ν γ : ℝ, 0 ≤ ν ∧ 0 < 1 + 4 * γ * gbar1 ∧
      w = rdtKernel2 mode α₁ α₂ r gbar1 gbar2 ν γ}}
  have hS_bdd : BddBelow S_rdt := by
    by_contra hnb
    have h0 : φ = 0 := by dsimp [φ]; rw [rdtObjective2_def]; exact Real.sInf_of_not_bddBelow hnb
    linarith
  have hchoice : ∀ p : Fin K × Fin N × Fin N,
      ∃ q : ℝ × ℝ, 0 ≤ q.1 ∧ 0 < 1 + 4 * q.2 * gridGamma δg p.2.1 ∧
        7 * φ / 8 ≤ rdtKernel2 mode α₁ α₂ (rGrid p.1)
          (gridGamma δg p.2.1) (gridGamma δg p.2.2) q.1 q.2 := by
    intro p
    let r := rGrid p.1
    let gbar1 := gridGamma δg p.2.1
    let gbar2 := gridGamma δg p.2.2
    let W : Set ℝ := {w : ℝ | ∃ ν γ : ℝ, 0 ≤ ν ∧ 0 < 1 + 4 * γ * gbar1 ∧
      w = rdtKernel2 mode α₁ α₂ r gbar1 gbar2 ν γ}
    by_cases hW_bdd : BddAbove W
    · have hW_ne : W.Nonempty := ⟨_, 0, 0, le_rfl, by norm_num, rfl⟩
      have hinf_le : φ ≤ sSup W := by
        dsimp [φ]; rw [rdtObjective2_def]
        exact csInf_le hS_bdd ⟨r, gbar1, gbar2, hr_pos p.1,
          gridGamma_pos hδg p.2.1, gridGamma_pos hδg p.2.2, rfl⟩
      obtain ⟨w, ⟨ν, γ, hν, hden, rfl⟩, hw⟩ :=
        exists_lt_of_lt_csSup hW_ne (by linarith : 7 * φ / 8 < sSup W)
      exact ⟨(ν, γ), hν, hden, hw.le⟩
    · rw [not_bddAbove_iff] at hW_bdd
      obtain ⟨w, ⟨ν, γ, hν, hden, rfl⟩, hw⟩ := hW_bdd (7 * φ / 8)
      exact ⟨(ν, γ), hν, hden, hw.le⟩
  choose dualPair hν_nn hden_pos hkern_ge using hchoice
  let νMap : Fin K × Fin N × Fin N → ℝ := fun p ↦ (dualPair p).1
  let γMap : Fin K × Fin N × Fin N → ℝ := fun p ↦ (dualPair p).2
  let E_h1 : ∀ n, Set (GaussianDual2 (m n 0) (m n 1) (m n 2)) := fun n ↦
    {G | |(∑ a : Fin (m n 0), G.2.2.1 a ^ 2) / (m n 0 : ℝ) - 1| < ε₁}
  let E_h2 : ∀ n, Set (GaussianDual2 (m n 0) (m n 1) (m n 2)) := fun n ↦
    {G | |(∑ i : Fin (m n 1), G.2.2.2 i ^ 2) / (m n 1 : ℝ) - 1| < 1}
  let E_g2 : ∀ n, Set (GaussianDual2 (m n 0) (m n 1) (m n 2)) := fun n ↦
    {G | |(∑ j : Fin (m n 2), G.2.1 j ^ 2) / (m n 2 : ℝ) - 1| < 1}
  let tol1 : ℝ := φ / (64 * (α₁ + 1))
  have htol1 : 0 < tol1 := by positivity
  let ν1Map : Fin K × Fin N × Fin N → ℝ := fun p ↦
    4 * gridGamma δg p.2.2 * νMap p / rGrid p.1 ^ 2
  have hν1_nn : ∀ p, 0 ≤ ν1Map p := fun p ↦ by
    have := gridGamma_pos hδg p.2.2
    have := hν_nn p
    dsimp [ν1Map]; positivity
  let tol2 : Fin K × Fin N × Fin N → ℝ := fun p ↦
    φ / (64 * ((α₂ + 1) * (rGrid p.1 ^ 2 / (4 * gridGamma δg p.2.2)) + 1))
  have htol2 : ∀ p, 0 < tol2 p := fun p ↦ by
    have := gridGamma_pos hδg p.2.2; dsimp [tol2]; positivity
  let E_fq1 : Fin K × Fin N × Fin N → ∀ n, Set (GaussianDual2 (m n 0) (m n 1) (m n 2)) :=
    fun p n ↦ {G | |(∑ i : Fin (m n 1), fq1Bar (G.1 i) (G.2.2.2 i) (gridGamma δg p.2.1)
      (γMap p)) / (m n 1 : ℝ) - fq1 (gridGamma δg p.2.1) (γMap p)| < tol1}
  let E_fq2 : Fin K × Fin N × Fin N → ∀ n, Set (GaussianDual2 (m n 0) (m n 1) (m n 2)) :=
    fun p n ↦ {G | |(∑ j : Fin (m n 2), (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (ν1Map p))) /
      (m n 2 : ℝ) - fq2 (ν1Map p)| < tol2 p}
  have hEh1_m : ∀ n, MeasurableSet (E_h1 n) := fun n ↦
    measurableSet_lt (by fun_prop) measurable_const
  have hEh2_m : ∀ n, MeasurableSet (E_h2 n) := fun n ↦
    measurableSet_lt (by fun_prop) measurable_const
  have hEg2_m : ∀ n, MeasurableSet (E_g2 n) := fun n ↦
    measurableSet_lt (by fun_prop) measurable_const
  have hEfq1_m : ∀ p n, MeasurableSet (E_fq1 p n) := fun p n ↦ by
    have hfq : Continuous (fun q : ℝ × ℝ ↦ fq1Bar q.1 q.2 (gridGamma δg p.2.1) (γMap p)) :=
      continuous_fq1Bar (gridGamma_pos hδg p.2.1) (hden_pos p)
    have hcont : Continuous (fun G : GaussianDual2 (m n 0) (m n 1) (m n 2) ↦
        |(∑ i : Fin (m n 1), fq1Bar (G.1 i) (G.2.2.2 i) (gridGamma δg p.2.1) (γMap p)) /
          (m n 1 : ℝ) - fq1 (gridGamma δg p.2.1) (γMap p)|) := by
      have hsum : Continuous (fun G : GaussianDual2 (m n 0) (m n 1) (m n 2) ↦
          ∑ i, fq1Bar (G.1 i) (G.2.2.2 i) (gridGamma δg p.2.1) (γMap p)) :=
        continuous_finsetSum _ fun i _ ↦
          have hG : Continuous (fun G : GaussianDual2 (m n 0) (m n 1) (m n 2) ↦
              (G.1 i, G.2.2.2 i)) := by
            fun_prop
          hfq.comp hG
      exact ((hsum.div_const _).sub continuous_const).abs
    exact measurableSet_lt hcont.measurable measurable_const
  have hEfq2_m : ∀ p n, MeasurableSet (E_fq2 p n) := fun p n ↦ by
    have hfq := continuous_fq2Bar (hν1_nn p)
    have hcont : Continuous (fun G : GaussianDual2 (m n 0) (m n 1) (m n 2) ↦
        |(∑ j : Fin (m n 2), (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (ν1Map p))) /
          (m n 2 : ℝ) - fq2 (ν1Map p)|) := by
      have hsum : Continuous (fun G : GaussianDual2 (m n 0) (m n 1) (m n 2) ↦
          ∑ j, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (ν1Map p))) :=
        continuous_finsetSum _ fun j _ ↦
          (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).pow 2).add
            (hfq.comp ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))
      exact ((hsum.div_const _).sub continuous_const).abs
    exact measurableSet_lt hcont.measurable measurable_const
  have hEh1_t : Tendsto (fun n ↦ (gaussianDual2Measure (m n 0) (m n 1) (m n 2)).real (E_h1 n))
      atTop (nhds 1) := by
    refine (tendsto_measureReal_pi_sq_div_sub_one_lt hm0_lim hε₁).congr fun n ↦ ?_
    have hmp := mp_dual2_h1 (m n 0) (m n 1) (m n 2)
    have hm_s : MeasurableSet {x : Fin (m n 0) → ℝ |
        |(∑ a, x a ^ 2) / (m n 0 : ℝ) - 1| < ε₁} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact (hmp.measureReal_preimage hm_s.nullMeasurableSet).symm
  have hEh2_t : Tendsto (fun n ↦ (gaussianDual2Measure (m n 0) (m n 1) (m n 2)).real (E_h2 n))
      atTop (nhds 1) := by
    refine (tendsto_measureReal_pi_sq_div_sub_one_lt hm1_lim one_pos).congr fun n ↦ ?_
    have hmp := mp_dual2_h2 (m n 0) (m n 1) (m n 2)
    have hm_s : MeasurableSet {x : Fin (m n 1) → ℝ |
        |(∑ i, x i ^ 2) / (m n 1 : ℝ) - 1| < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact (hmp.measureReal_preimage hm_s.nullMeasurableSet).symm
  have hEg2_t : Tendsto (fun n ↦ (gaussianDual2Measure (m n 0) (m n 1) (m n 2)).real (E_g2 n))
      atTop (nhds 1) := by
    refine (tendsto_measureReal_pi_sq_div_sub_one_lt hm2_lim one_pos).congr fun n ↦ ?_
    have hmp := mp_dual2_g2 (m n 0) (m n 1) (m n 2)
    have hm_s : MeasurableSet {x : Fin (m n 2) → ℝ |
        |(∑ j, x j ^ 2) / (m n 2 : ℝ) - 1| < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact (hmp.measureReal_preimage hm_s.nullMeasurableSet).symm
  have hEfq1_t : ∀ p, Tendsto (fun n ↦
      (gaussianDual2Measure (m n 0) (m n 1) (m n 2)).real (E_fq1 p n)) atTop (nhds 1) := by
    intro p
    refine (tendsto_measureReal_prod_fq1_lt hm1_lim
      (gridGamma_pos hδg p.2.1) (hden_pos p) htol1).congr fun n ↦ ?_
    have hmp := mp_dual2_g1_h2 (m n 0) (m n 1) (m n 2)
    have hfq : Continuous (fun q : ℝ × ℝ ↦ fq1Bar q.1 q.2 (gridGamma δg p.2.1) (γMap p)) :=
      continuous_fq1Bar (gridGamma_pos hδg p.2.1) (hden_pos p)
    have hm_s : MeasurableSet {q : (Fin (m n 1) → ℝ) × (Fin (m n 1) → ℝ) |
        |(∑ i, fq1Bar (q.1 i) (q.2 i) (gridGamma δg p.2.1) (γMap p)) / (m n 1 : ℝ) -
          fq1 (gridGamma δg p.2.1) (γMap p)| < tol1} := by
      have hcont : Continuous (fun q : (Fin (m n 1) → ℝ) × (Fin (m n 1) → ℝ) ↦
          |(∑ i, fq1Bar (q.1 i) (q.2 i) (gridGamma δg p.2.1) (γMap p)) / (m n 1 : ℝ) -
            fq1 (gridGamma δg p.2.1) (γMap p)|) := by
        have hsum : Continuous (fun q : (Fin (m n 1) → ℝ) × (Fin (m n 1) → ℝ) ↦
            ∑ i, fq1Bar (q.1 i) (q.2 i) (gridGamma δg p.2.1) (γMap p)) :=
          continuous_finsetSum _ fun i _ ↦
            have hq : Continuous (fun q : (Fin (m n 1) → ℝ) × (Fin (m n 1) → ℝ) ↦
                (q.1 i, q.2 i)) := by
              fun_prop
            hfq.comp hq
        exact ((hsum.div_const _).sub continuous_const).abs
      exact measurableSet_lt hcont.measurable measurable_const
    exact (hmp.measureReal_preimage hm_s.nullMeasurableSet).symm
  have hEfq2_t : ∀ p, Tendsto (fun n ↦
      (gaussianDual2Measure (m n 0) (m n 1) (m n 2)).real (E_fq2 p n)) atTop (nhds 1) := by
    intro p
    refine (tendsto_measureReal_pi_fq2_lt hm2_lim (hν1_nn p) (htol2 p)).congr fun n ↦ ?_
    have hmp := mp_dual2_g2 (m n 0) (m n 1) (m n 2)
    have hfq := continuous_fq2Bar (hν1_nn p)
    have hm_s : MeasurableSet {g : Fin (m n 2) → ℝ |
        |(∑ j, (g j ^ 2 + fq2Bar (g j) (ν1Map p))) / (m n 2 : ℝ) - fq2 (ν1Map p)| < tol2 p} := by
      have hcont : Continuous (fun g : Fin (m n 2) → ℝ ↦
          |(∑ j, (g j ^ 2 + fq2Bar (g j) (ν1Map p))) / (m n 2 : ℝ) - fq2 (ν1Map p)|) := by
        have hsum : Continuous (fun g : Fin (m n 2) → ℝ ↦
            ∑ j, (g j ^ 2 + fq2Bar (g j) (ν1Map p))) :=
          continuous_finsetSum _ fun j _ ↦
            ((continuous_apply j).pow 2).add (hfq.comp (continuous_apply j))
        exact ((hsum.div_const _).sub continuous_const).abs
      exact measurableSet_lt hcont.measurable measurable_const
    exact (hmp.measureReal_preimage hm_s.nullMeasurableSet).symm
  let E_all : ∀ n, Set (GaussianDual2 (m n 0) (m n 1) (m n 2)) := fun n ↦
    E_h1 n ∩ E_h2 n ∩ E_g2 n ∩ (⋂ p, E_fq1 p n) ∩ (⋂ p, E_fq2 p n)
  have hE_t : Tendsto (fun n ↦ (gaussianDual2Measure (m n 0) (m n 1) (m n 2)).real (E_all n))
      atTop (nhds 1) := by
    let μ := fun n ↦ gaussianDual2Measure (m n 0) (m n 1) (m n 2)
    have h12 : Tendsto (fun n ↦ (μ n).real (E_h1 n ∩ E_h2 n)) atTop (nhds 1) :=
      tendsto_measureReal_inter_one μ E_h1 E_h2 hEh1_m hEh2_m hEh1_t hEh2_t
    have h123 : Tendsto (fun n ↦ (μ n).real (E_h1 n ∩ E_h2 n ∩ E_g2 n)) atTop (nhds 1) :=
      tendsto_measureReal_inter_one μ (fun n ↦ E_h1 n ∩ E_h2 n) E_g2
        (fun n ↦ (hEh1_m n).inter (hEh2_m n)) hEg2_m h12 hEg2_t
    have hq1_m : ∀ n, MeasurableSet (⋂ p, E_fq1 p n) := fun n ↦
      MeasurableSet.iInter fun p ↦ hEfq1_m p n
    have hq2_m : ∀ n, MeasurableSet (⋂ p, E_fq2 p n) := fun n ↦
      MeasurableSet.iInter fun p ↦ hEfq2_m p n
    have hq1_t : Tendsto (fun n ↦ (μ n).real (⋂ p, E_fq1 p n)) atTop (nhds 1) :=
      tendsto_measureReal_iInter_one μ E_fq1 hEfq1_m hEfq1_t
    have hq2_t : Tendsto (fun n ↦ (μ n).real (⋂ p, E_fq2 p n)) atTop (nhds 1) :=
      tendsto_measureReal_iInter_one μ E_fq2 hEfq2_m hEfq2_t
    have h1234 : Tendsto (fun n ↦ (μ n).real (E_h1 n ∩ E_h2 n ∩ E_g2 n ∩ ⋂ p, E_fq1 p n))
        atTop (nhds 1) :=
      tendsto_measureReal_inter_one μ (fun n ↦ E_h1 n ∩ E_h2 n ∩ E_g2 n) (fun n ↦ ⋂ p, E_fq1 p n)
        (fun n ↦ ((hEh1_m n).inter (hEh2_m n)).inter (hEg2_m n)) hq1_m h123 hq1_t
    exact tendsto_measureReal_inter_one μ _ _
      (fun n ↦ (((hEh1_m n).inter (hEh2_m n)).inter (hEg2_m n)).inter (hq1_m n))
      hq2_m h1234 hq2_t
  have hm1_big : ∀ᶠ n : ℕ in atTop, (R₁ / δ) ^ 2 ≤ (m n 1 : ℝ) :=
    hm1_lim.eventually_ge_atTop ((R₁ / δ) ^ 2)
  have hm1_le : ∀ᶠ n : ℕ in atTop, (m n 1 : ℝ) / (n : ℝ) ≤ α₁ + 1 :=
    (hm1_div.eventually (gt_mem_nhds (by linarith : α₁ < α₁ + 1))).mono fun _ h ↦ h.le
  have hm2_le : ∀ᶠ n : ℕ in atTop, (m n 2 : ℝ) / (n : ℝ) ≤ α₂ + 1 :=
    (hm2_div.eventually (gt_mem_nhds (by linarith : α₂ < α₂ + 1))).mono fun _ h ↦ h.le
  have hdiff1_ev : ∀ᶠ n : ℕ in atTop, ∀ p : Fin K × Fin N × Fin N,
      |((m n 1 : ℝ) / (n : ℝ) - α₁) * fq1 (gridGamma δg p.2.1) (γMap p)| ≤ φ / 64 := by
    rw [Filter.eventually_all]
    intro p
    let c := fq1 (gridGamma δg p.2.1) (γMap p)
    have ht0 : Tendsto (fun n ↦ |((m n 1 : ℝ) / (n : ℝ) - α₁) * c|) atTop (nhds 0) := by
      simpa only [sub_self, zero_mul, abs_zero] using
        ((hm1_div.sub (tendsto_const_nhds (x := α₁))).mul_const c).abs
    exact (ht0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < φ / 64))).mono fun _ h ↦ h.le
  have hdiff2_ev : ∀ᶠ n : ℕ in atTop, ∀ p : Fin K × Fin N × Fin N,
      |((m n 2 : ℝ) / (n : ℝ) - α₂) *
        ((rGrid p.1 ^ 2 / (4 * gridGamma δg p.2.2)) * fq2 (ν1Map p) + νMap p)| ≤ φ / 64 := by
    rw [Filter.eventually_all]
    intro p
    let c := (rGrid p.1 ^ 2 / (4 * gridGamma δg p.2.2)) * fq2 (ν1Map p) + νMap p
    have ht0 : Tendsto (fun n ↦ |((m n 2 : ℝ) / (n : ℝ) - α₂) * c|) atTop (nhds 0) := by
      simpa only [sub_self, zero_mul, abs_zero] using
        ((hm2_div.sub (tendsto_const_nhds (x := α₂))).mul_const c).abs
    exact (ht0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < φ / 64))).mono fun _ h ↦ h.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE_t tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_pos_of_div_tendsto_pos hα₁ hm1_div,
    eventually_pos_of_div_tendsto_pos hα₂ hm2_div, hm1_big, hm1_le, hm2_le,
    hdiff1_ev, hdiff2_ev] with n hn1 hm1p hm2p hm1b hm1u hm2u hdiff1 hdiff2
  have : NeZero (m n 0) := ⟨by rw [hm0 n]; exact Nat.pos_iff_ne_zero.mp hn1⟩
  have : NeZero (m n 1) := ⟨hm1p.ne'⟩
  have : NeZero (m n 2) := ⟨hm2p.ne'⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_eq : √(m n 0 : ℝ) = √(n : ℝ) := by rw [hm0 n]
  have hm1_r : 0 < (m n 1 : ℝ) := Nat.cast_pos.mpr hm1p
  have hm2_r : 0 < (m n 2 : ℝ) := Nat.cast_pos.mpr hm2p
  refine measureReal_mono fun G hG ↦ ?_
  rcases hG with ⟨⟨⟨⟨hG_h1, hG_h2⟩, hG_g2⟩, hG_fq1⟩, hG_fq2⟩
  dsimp only [E_h1, E_h2, E_g2, E_fq1, E_fq2] at hG_h1 hG_h2 hG_g2 hG_fq1 hG_fq2 ⊢
  rw [Set.mem_iInter] at hG_fq1 hG_fq2
  simp only [Set.mem_ofPred_eq] at hG_h1 hG_h2 hG_g2 hG_fq1 hG_fq2 ⊢
  have hm0_cast : (m n 0 : ℝ) = (n : ℝ) := by rw [hm0 n]
  have h_h1_norm : euclNorm G.2.2.1 ≤ (1 + ε₁) * √(n : ℝ) := by
    have h1 : (∑ a : Fin (m n 0), G.2.2.1 a ^ 2) ≤ (1 + ε₁) * (n : ℝ) := by
      have := (abs_lt.mp hG_h1).2
      rw [hm0_cast, sub_lt_iff_lt_add, div_lt_iff₀ hn_pos] at this
      linarith only [this]
    have h2 : (1 + ε₁) * (n : ℝ) ≤ ((1 + ε₁) * √(n : ℝ)) ^ 2 := by
      have h1le : 1 + ε₁ ≤ (1 + ε₁) ^ 2 := by nlinarith only [hε₁]
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      exact mul_le_mul_of_nonneg_right h1le hn_pos.le
    have hsq : euclNorm G.2.2.1 ^ 2 ≤ ((1 + ε₁) * √(n : ℝ)) ^ 2 := by
      rw [euclNorm_sq]; linarith only [h1, h2]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have h_h2_norm : euclNorm G.2.2.2 ≤ Bh2 * √(n : ℝ) := by
    have h1 : (∑ i : Fin (m n 1), G.2.2.2 i ^ 2) ≤ 2 * (m n 1 : ℝ) := by
      have := (abs_lt.mp hG_h2).2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hm1_r] at this
      linarith only [this]
    have hm1_n : (m n 1 : ℝ) ≤ (α₁ + 1) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hm1u
    have h2 : 2 * (m n 1 : ℝ) ≤ (Bh2 * √(n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by positivity)]
      linarith only [hm1_n]
    have hsq : euclNorm G.2.2.2 ^ 2 ≤ (Bh2 * √(n : ℝ)) ^ 2 := by
      rw [euclNorm_sq]; linarith only [h1, h2]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have h_g2_norm : euclNorm G.2.1 ≤ Bg2 * √(n : ℝ) := by
    have h1 : (∑ j : Fin (m n 2), G.2.1 j ^ 2) ≤ 2 * (m n 2 : ℝ) := by
      have := (abs_lt.mp hG_g2).2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hm2_r] at this
      linarith only [this]
    have hm2_n : (m n 2 : ℝ) ≤ (α₂ + 1) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hm2u
    have h2 : 2 * (m n 2 : ℝ) ≤ (Bg2 * √(n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by positivity)]
      linarith only [hm2_n]
    have hsq : euclNorm G.2.1 ^ 2 ≤ (Bg2 * √(n : ℝ)) ^ 2 := by
      rw [euclNorm_sq]; linarith only [h1, h2]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  rw [fRd2Ball_eq_sInf_norm]
  let S : Set ℝ := {v : ℝ | ∃ (z : Fin (m n 1) → ℝ) (t : Fin (m n 2) → ℝ),
    euclNorm z ≤ R₁ * √(m n 0 : ℝ) ∧ euclNorm t ≤ R₂ * (m n 0 : ℝ) ∧
    fInj mode (m n 0) t < 0 ∧
    v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.1 +
      (√(m n 0 : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
      (√(m n 0 : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)}
  have hS_ne : S.Nonempty := ⟨_, 0, 0, by rw [euclNorm_zero]; positivity,
    by rw [euclNorm_zero]; positivity, fInj_zero_lt_zero mode (m n 0) (m n 2), rfl⟩
  have hsInf_ge : (φ / 2) * √(n : ℝ) ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro v ⟨z, t, hz, ht, hfi, rfl⟩
    rw [hm0 n] at hz
    obtain ⟨k, z', _, hkr_le, _, hz'_rv, hz'_diff, hrv_diff⟩ :=
      exists_grid_relu_norm_perturbation (R := R₁) (δ := δ) (s := √(n : ℝ))
        hsn_pos hδ h2δ hm1b z hz
    let r : ℝ := rGrid k
    have hr_pos_k : 0 < r := hr_pos k
    have hz'_rv' : euclNorm (reluVec z') = r * √(n : ℝ) := hz'_rv
    let v' : ℝ := euclNorm (fun i ↦ G.1 i - z' i) - euclNorm G.2.2.1 +
      (√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) +
      (√(n : ℝ))⁻¹ * (∑ i, relu (z' i) * G.2.2.2 i)
    have hslice_ge : (5 * φ / 8) * √(n : ℝ) ≤ v' := by
      let u₁ : ℝ := euclNorm (fun i ↦ G.1 i - z' i) / √(n : ℝ)
      let u₂ : ℝ := (√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) / √(n : ℝ)
      have hu₁_nn : 0 ≤ u₁ := div_nonneg (euclNorm_nonneg _) hsn_pos.le
      have hu₂_nn : 0 ≤ u₂ :=
        div_nonneg (mul_nonneg (inv_nonneg.mpr hsn_pos.le) (euclNorm_nonneg _)) hsn_pos.le
      by_cases hu_box : u₁ ≤ M ∧ u₂ ≤ M
      · obtain ⟨k₁, hk₁⟩ := exists_gridGamma_secant_le hδg hu₁_nn (hu_box.1.trans hM_le)
        obtain ⟨k₂, hk₂⟩ := exists_gridGamma_secant_le hδg hu₂_nn (hu_box.2.trans hM_le)
        let p : Fin K × Fin N × Fin N := (k, k₁, k₂)
        let g1 : ℝ := gridGamma δg k₁
        let g2 : ℝ := gridGamma δg k₂
        have hg1 : 0 < g1 := gridGamma_pos hδg k₁
        have hg2 : 0 < g2 := gridGamma_pos hδg k₂
        have hsum1_err : α₁ * fq1 g1 (γMap p) - φ / 32 ≤
            (m n 1 : ℝ) / (n : ℝ) * ((∑ i : Fin (m n 1), fq1Bar (G.1 i) (G.2.2.2 i) g1
              (γMap p)) / (m n 1 : ℝ)) := by
          have hm1_nn : 0 ≤ (m n 1 : ℝ) / (n : ℝ) := by positivity
          have hpart1 : |(m n 1 : ℝ) / (n : ℝ) *
              ((∑ i : Fin (m n 1), fq1Bar (G.1 i) (G.2.2.2 i) g1 (γMap p)) / (m n 1 : ℝ) -
                fq1 g1 (γMap p))| ≤ φ / 64 := by
            rw [abs_mul, abs_of_nonneg hm1_nn]
            calc (m n 1 : ℝ) / (n : ℝ) *
                  |(∑ i : Fin (m n 1), fq1Bar (G.1 i) (G.2.2.2 i) g1 (γMap p)) / (m n 1 : ℝ) -
                    fq1 g1 (γMap p)|
                ≤ (α₁ + 1) * tol1 :=
                  mul_le_mul hm1u (hG_fq1 p).le (abs_nonneg _) (by positivity)
              _ = φ / 64 := by
                  dsimp [tol1]; rw [← div_div]; exact mul_div_cancel₀ _ (by positivity)
          have hpart2 := abs_le.mp (hdiff1 p)
          have hpart1' := abs_le.mp hpart1
          have hid : (m n 1 : ℝ) / (n : ℝ) * ((∑ i, fq1Bar (G.1 i) (G.2.2.2 i) g1 (γMap p)) /
                (m n 1 : ℝ)) - α₁ * fq1 g1 (γMap p) =
              (m n 1 : ℝ) / (n : ℝ) * ((∑ i, fq1Bar (G.1 i) (G.2.2.2 i) g1 (γMap p)) /
                (m n 1 : ℝ) - fq1 g1 (γMap p)) +
              ((m n 1 : ℝ) / (n : ℝ) - α₁) * fq1 (gridGamma δg p.2.1) (γMap p) := by
            dsimp only [p, g1]; ring
          linarith only [hid, hpart1'.1, hpart2.1]
        have hsum2_err : α₂ * (r ^ 2 * fq2 (4 * g2 * νMap p / r ^ 2)) / (4 * g2) -
            νMap p * (2 * (mode.threshold 1 : ℝ) - α₂) - φ / 32 ≤
            (m n 2 : ℝ) / (n : ℝ) * (r ^ 2 / (4 * g2)) *
              ((∑ j : Fin (m n 2),
                (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (4 * g2 * νMap p / r ^ 2))) / (m n 2 : ℝ)) -
              νMap p * (2 * (mode.threshold 1 : ℝ) - (m n 2 : ℝ) / (n : ℝ)) := by
          have hm2_nn : 0 ≤ (m n 2 : ℝ) / (n : ℝ) := by positivity
          have hc2_nn : 0 ≤ r ^ 2 / (4 * g2) := by positivity
          have hpart1 : |(m n 2 : ℝ) / (n : ℝ) * (r ^ 2 / (4 * g2)) *
              ((∑ j : Fin (m n 2), (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (ν1Map p))) / (m n 2 : ℝ) -
                fq2 (ν1Map p))| ≤ φ / 64 := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hm2_nn hc2_nn)]
            calc (m n 2 : ℝ) / (n : ℝ) * (r ^ 2 / (4 * g2)) *
                  |(∑ j : Fin (m n 2), (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (ν1Map p))) / (m n 2 : ℝ) -
                    fq2 (ν1Map p)|
                ≤ ((α₂ + 1) * (r ^ 2 / (4 * g2)) + 1) * tol2 p := by
                  refine mul_le_mul ?_ (hG_fq2 p).le (abs_nonneg _) (by positivity)
                  linarith only [mul_le_mul_of_nonneg_right hm2u hc2_nn]
              _ = φ / 64 := by
                  dsimp [tol2, p, r, g2]
                  have hg2_pos := gridGamma_pos hδg p.2.2
                  let den : ℝ := (α₂ + 1) * (rGrid p.1 ^ 2 / (4 * gridGamma δg p.2.2)) + 1
                  have hden : den ≠ 0 := by dsimp [den]; positivity
                  change den * (φ / (64 * den)) = φ / 64
                  rw [show φ / (64 * den) = (φ / 64) / den by ring]
                  exact mul_div_cancel₀ _ hden
          have hpart2 := abs_le.mp (hdiff2 p)
          have hpart1' := abs_le.mp hpart1
          have hid : (m n 2 : ℝ) / (n : ℝ) * (r ^ 2 / (4 * g2)) *
                ((∑ j, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (4 * g2 * νMap p / r ^ 2))) /
                  (m n 2 : ℝ)) -
                νMap p * (2 * (mode.threshold 1 : ℝ) - (m n 2 : ℝ) / (n : ℝ)) -
                (α₂ * (r ^ 2 * fq2 (4 * g2 * νMap p / r ^ 2)) / (4 * g2) -
                  νMap p * (2 * (mode.threshold 1 : ℝ) - α₂)) =
              (m n 2 : ℝ) / (n : ℝ) * (r ^ 2 / (4 * g2)) *
                ((∑ j, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (ν1Map p))) / (m n 2 : ℝ) -
                  fq2 (ν1Map p)) +
              ((m n 2 : ℝ) / (n : ℝ) - α₂) *
                ((rGrid p.1 ^ 2 / (4 * gridGamma δg p.2.2)) * fq2 (ν1Map p) + νMap p) := by
            dsimp only [p, r, g2, ν1Map]; ring
          linarith only [hid, hpart1'.1, hpart2.1]
        have hv'_ge := rdt2_cell_box_lower mode n hn_pos hm0_cast hm1_r hm2_r G z' t
          hr_pos_k hg1 hg2 (hν_nn p) (hden_pos p) rfl rfl hz'_rv' hfi
          hk₁ hk₂ h_h1_norm hsum1_err hsum2_err (hkern_ge p)
        calc (5 * φ / 8) * √(n : ℝ) ≤ (3 * φ / 4) * √(n : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hpos]) hsn_pos.le
          _ ≤ v' := hv'_ge
      · have hu_gt : M * √(n : ℝ) < euclNorm (fun i ↦ G.1 i - z' i) +
            (√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j) := by
          have h1_nn := euclNorm_nonneg (fun i ↦ G.1 i - z' i)
          have h2_nn := mul_nonneg (inv_nonneg.mpr hsn_pos.le)
            (euclNorm_nonneg (fun j ↦ (r * √(n : ℝ)) * G.2.1 j - t j))
          by_cases hu1 : u₁ ≤ M
          · linarith only [h1_nn, (lt_div_iff₀ hsn_pos).mp (not_le.mp fun h2 ↦ hu_box ⟨hu1, h2⟩)]
          · linarith only [h2_nn, (lt_div_iff₀ hsn_pos).mp (not_le.mp hu1)]
        have hcs2 : -(r * (Bh2 * √(n : ℝ))) ≤
            (√(n : ℝ))⁻¹ * ∑ i : Fin (m n 1), relu (z' i) * G.2.2.2 i := by
          have heq : (∑ i : Fin (m n 1), relu (z' i) * G.2.2.2 i) =
              ∑ i : Fin (m n 1), reluVec z' i * G.2.2.2 i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.Probability.reluVec_apply]
          rw [heq]
          have hcs := neg_le_of_abs_le (abs_sum_mul_le_euclNorm (reluVec z') G.2.2.2)
          rw [hz'_rv'] at hcs
          have hmul : -(r * √(n : ℝ) * (Bh2 * √(n : ℝ))) ≤
              ∑ i : Fin (m n 1), reluVec z' i * G.2.2.2 i := by
            have h1 := mul_le_mul_of_nonneg_left h_h2_norm (mul_nonneg hr_pos_k.le hsn_pos.le)
            linarith only [hcs, h1]
          have hm := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hsn_pos.le)
          have hcan : (√(n : ℝ))⁻¹ * -(r * √(n : ℝ) * (Bh2 * √(n : ℝ))) =
              -(r * (Bh2 * √(n : ℝ))) := by field_simp [hsn_pos.ne']
          linarith only [hm, hcan]
        have hrBh2 : r * (Bh2 * √(n : ℝ)) ≤ R₁ * Bh2 * √(n : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hkr_le hBh2.le
          calc r * (Bh2 * √(n : ℝ)) = (r * Bh2) * √(n : ℝ) := by ring
            _ ≤ R₁ * Bh2 * √(n : ℝ) := mul_le_mul_of_nonneg_right h1 hsn_pos.le
        have hM_eq : M * √(n : ℝ) =
            (1 + ε₁) * √(n : ℝ) + R₁ * Bh2 * √(n : ℝ) + (5 * φ / 8) * √(n : ℝ) := by
          dsimp [M]; ring
        dsimp [v']
        linarith only [hu_gt, hcs2, hrBh2, hM_eq, h_h1_norm]
    have hpert := rdt2_perturbation_gap G z z' t hsn_pos hz'_rv' hz'_diff hrv_diff
      h_h2_norm h_g2_norm
    have herr_pert : (4 + 2 * Bh2 + 2 * Bg2) * δ * √(n : ℝ) ≤ (φ / 16) * √(n : ℝ) := by
      change Cpert * δ * √(n : ℝ) ≤ (φ / 16) * √(n : ℝ)
      exact mul_le_mul_of_nonneg_right hδ_err hsn_pos.le
    have hgap : (φ / 2) * √(n : ℝ) + (φ / 16) * √(n : ℝ) < (5 * φ / 8) * √(n : ℝ) := by
      rw [← add_mul]
      exact mul_lt_mul_of_pos_right (by linarith only [hpos]) hsn_pos
    rw [hsqrt_eq]
    dsimp [v'] at hslice_ge hpert
    linarith only [hslice_ge, hpert, herr_pert, hgap]
  calc φ / 2 = (√(m n 0 : ℝ))⁻¹ * ((φ / 2) * √(n : ℝ)) := by
        rw [hsqrt_eq]; field_simp [hsn_pos.ne']
    _ ≤ (√(m n 0 : ℝ))⁻¹ * sInf S :=
        mul_le_mul_of_nonneg_left hsInf_ge (inv_nonneg.mpr (Real.sqrt_nonneg _))

public section

/-- **2-layer plain RDT primal probability implication (`(eq:hrd16)`–`(eq:hrd17)`):** if
`0 < rdtObjective2 mode α₁ α₂` (with zero convergence or inner-supremum boundedness assumptions),
then `ℙ(0 < fRp2 mode A₁ A₂) → 1` along any proportional regime `m` with expansion ratios
`(1, α₁, α₂)`. -/
theorem tendsto_measureReal_fRp2_pos_of_rdtObjective2_pos (mode : InjectivityMode)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hpos : 0 < rdtObjective2 mode α₁ α₂) :
    Tendsto (fun n ↦ ((stdGaussianMatrix (m n 1) (m n 0)).prod
        (stdGaussianMatrix (m n 2) (m n 1))).real
      {A | 0 < fRp2 mode A.1 A.2}) atTop (nhds 1) := by
  let φ := rdtObjective2 mode α₁ α₂
  let R₁ := 2 * (√α₁ + 1) + 1
  let R₂ := 2 * R₁ * (√α₂ + √α₁) + 1
  have hR₁_nn : 0 ≤ R₁ := by dsimp [R₁]; positivity
  have hR₂_nn : 0 ≤ R₂ := by dsimp [R₂]; positivity
  let V := 2 + 2 * R₁ ^ 2
  have hV : 0 < V := by positivity
  obtain ⟨hm0, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁, α₂]).mp hprop
  have hm1_pos := eventually_pos_of_div_tendsto_pos hα₁ (by simpa using hlim 1)
  have hm2_pos := eventually_pos_of_div_tendsto_pos hα₂ (by simpa using hlim 2)
  have hdual_ev := tendsto_measureReal_fRd2Ball_ge_half_of_rdtObjective2_pos mode hα₁ hα₂ hprop hpos
  have hconc_lim : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-((n : ℝ) * (φ / 8) ^ 2 / (2 * V))))
      atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ 2 * Real.exp (-((n : ℝ) * (φ / 8) ^ 2 / (2 * V)))) =
        fun n : ℕ ↦ 2 * Real.exp (-((φ / 8) ^ 2 / (2 * V)) * (n : ℝ)) := by
      ext n; congr 2; ring
    rw [heq]
    simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (by positivity : 0 < (φ / 8) ^ 2 / (2 * V)))
      tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)
  have hmean_ev : ∀ᶠ n : ℕ in atTop, φ / 4 + φ / 8 ≤
      ∫ G, fRd2Ball mode R₁ R₂ G ∂gaussianDual2Measure (m n 0) (m n 1) (m n 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hm1_pos, hm2_pos,
      hdual_ev.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hconc_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn1 hm1p hm2p hP_dual hP_conc
    have : NeZero (m n 0) := ⟨by rw [hm0 n]; exact Nat.pos_iff_ne_zero.mp hn1⟩
    have : NeZero (m n 1) := ⟨hm1p.ne'⟩
    have : NeZero (m n 2) := ⟨hm2p.ne'⟩
    have hconc := measureReal_abs_fRd2Ball_sub_integral_ge_le mode hR₁_nn hR₂_nn
      (m n 0) (m n 1) (m n 2) (ε := φ / 8) (by positivity)
    have hm0_cast : (m n 0 : ℝ) = (n : ℝ) := by rw [hm0 n]
    rw [hm0_cast] at hconc
    let A := {G : GaussianDual2 (m n 0) (m n 1) (m n 2) | φ / 2 ≤ fRd2Ball mode R₁ R₂ G}
    let B := {G : GaussianDual2 (m n 0) (m n 1) (m n 2) |
      φ / 8 ≤ |fRd2Ball mode R₁ R₂ G -
        ∫ G', fRd2Ball mode R₁ R₂ G' ∂gaussianDual2Measure (m n 0) (m n 1) (m n 2)|}
    have hnot_sub : ¬ (A ⊆ B) := fun hsub ↦ by
      have h1 := (measureReal_mono (μ := gaussianDual2Measure (m n 0) (m n 1) (m n 2)) hsub).trans
        (hconc.trans hP_conc.le)
      linarith
    rw [Set.not_subset] at hnot_sub
    obtain ⟨G₀, hG₀_A, hG₀_nB⟩ := hnot_sub
    simp only [A, B, Set.mem_ofPred_eq, not_le] at hG₀_A hG₀_nB
    linarith [(abs_lt.mp hG₀_nB).2]
  let a : ℝ := (φ / 8) ^ 2 / (2 * V)
  have ha : 0 < a := by positivity
  have hball : Tendsto (fun n ↦ ((stdGaussianMatrix (m n 1) (m n 0)).prod
      (stdGaussianMatrix (m n 2) (m n 1))).real
      {A | φ / 8 < fRp2Ball mode R₁ R₂ A.1 A.2}) atTop (nhds 1) := by
    refine tendsto_measureReal_one_of_one_sub_le
      (fun n ↦ (stdGaussianMatrix (m n 1) (m n 0)).prod (stdGaussianMatrix (m n 2) (m n 1)))
      (fun n ↦ {A | φ / 8 < fRp2Ball mode R₁ R₂ A.1 A.2})
      (fun n ↦ (V / (φ / 8) ^ 2) * Real.exp (-a * (n : ℝ)))
      (by simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr ha) tendsto_natCast_atTop_atTop)).const_mul (V / (φ / 8) ^ 2)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hm1_pos, hm2_pos, hmean_ev]
      with n hn1 hm1p hm2p hmean
    have : NeZero (m n 0) := ⟨by rw [hm0 n]; exact Nat.pos_iff_ne_zero.mp hn1⟩
    have : NeZero (m n 1) := ⟨hm1p.ne'⟩
    have : NeZero (m n 2) := ⟨hm2p.ne'⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have htail := measureReal_fRp2Ball_le_sub_le mode hR₁_nn hR₂_nn (m n 0) (m n 1) (m n 2)
      (φ / 4) (by positivity : 0 < φ / 8)
    have hmpD := measurePreserving_dual2MeasEquiv (m n 0) (m n 1) (m n 2)
    have hint_eq : (∫ G, max 0 (φ / 4 - fRd2Ball mode R₁ R₂ G)
          ∂gaussianDual2Measure (m n 0) (m n 1) (m n 2)) =
        ∫ h, max 0 (φ / 4 - fRd2Ball mode R₁ R₂ (dual2OfFlat h))
          ∂Measure.pi fun _ : Dual2Idx (m n 0) (m n 1) (m n 2) ↦ gaussianReal 0 1 := by
      rw [← hmpD.integral_comp' (fun G ↦ max 0 (φ / 4 - fRd2Ball mode R₁ R₂ G))]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by dsimp only; rw [dual2MeasEquiv_apply])
    have hmean_flat : φ / 4 + φ / 8 ≤
        ∫ h, fRd2Ball mode R₁ R₂ (dual2OfFlat h)
          ∂Measure.pi fun _ : Dual2Idx (m n 0) (m n 1) (m n 2) ↦ gaussianReal 0 1 := by
      have hcomp := hmpD.integral_comp' (fRd2Ball mode R₁ R₂)
      have hcomp2 : ∫ h, fRd2Ball mode R₁ R₂ (dual2MeasEquiv (m n 0) (m n 1) (m n 2) h)
          ∂Measure.pi (fun _ : Dual2Idx (m n 0) (m n 1) (m n 2) ↦ gaussianReal 0 1) =
          ∫ h, fRd2Ball mode R₁ R₂ (dual2OfFlat h)
            ∂Measure.pi (fun _ : Dual2Idx (m n 0) (m n 1) (m n 2) ↦ gaussianReal 0 1) :=
        integral_congr_ae (ae_of_all _ fun h ↦ by dsimp only; rw [dual2MeasEquiv_apply])
      linarith
    have hlip := lipschitzWith_fRd2Ball mode hR₁_nn hR₂_nn (m n 0) (m n 1) (m n 2)
    have hKpos : (0 : ℝ) < (⟨√(2 + 2 * R₁ ^ 2) / √(m n 0 : ℝ), by positivity⟩ : ℝ≥0) := by
      change 0 < √(2 + 2 * R₁ ^ 2) / √(m n 0 : ℝ)
      rw [hm0 n]
      exact div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hn_pos)
    have hmgf := integral_max_zero_sub_le_of_lipschitzWith hlip hKpos (by positivity : 0 < φ / 8)
      hmean_flat
    have hKsq : (√(2 + 2 * R₁ ^ 2) / √(m n 0 : ℝ)) ^ 2 = V / (n : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by positivity), hm0 n, Real.sq_sqrt hn_pos.le]
    have hexp_eq : -(φ / 8) ^ 2 / (2 * (√(2 + 2 * R₁ ^ 2) / √(m n 0 : ℝ)) ^ 2) =
        -a * (n : ℝ) := by
      rw [hKsq]; dsimp [a]; field_simp [hn_pos.ne', hV.ne']
    have hmgf' : (φ / 8)⁻¹ * ∫ G, max 0 (φ / 4 - fRd2Ball mode R₁ R₂ G)
          ∂gaussianDual2Measure (m n 0) (m n 1) (m n 2) ≤
        (V / (φ / 8) ^ 2) * Real.exp (-a * (n : ℝ)) := by
      rw [hint_eq]
      have hmul := mul_le_mul_of_nonneg_left hmgf (inv_nonneg.mpr (by positivity : 0 ≤ φ / 8))
      have hsimp : (φ / 8)⁻¹ * (((√(2 + 2 * R₁ ^ 2) / √(m n 0 : ℝ)) ^ 2 / (φ / 8)) *
            Real.exp (-(φ / 8) ^ 2 / (2 * (√(2 + 2 * R₁ ^ 2) / √(m n 0 : ℝ)) ^ 2))) =
          ((n : ℝ)⁻¹ * (V / (φ / 8) ^ 2)) * Real.exp (-a * (n : ℝ)) := by
        rw [hexp_eq, hKsq]; field_simp [hn_pos.ne', (show φ / 8 ≠ 0 by positivity)]
      have hn_inv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge
      calc (φ / 8)⁻¹ * ∫ h, max 0 (φ / 4 - fRd2Ball mode R₁ R₂ (dual2OfFlat h)) ∂_
          ≤ ((n : ℝ)⁻¹ * (V / (φ / 8) ^ 2)) * Real.exp (-a * (n : ℝ)) := hmul.trans_eq hsimp
        _ ≤ (1 * (V / (φ / 8) ^ 2)) * Real.exp (-a * (n : ℝ)) := by gcongr
        _ = (V / (φ / 8) ^ 2) * Real.exp (-a * (n : ℝ)) := by ring
    have hmeas_le : MeasurableSet
        {A : Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ × Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ |
          fRp2Ball mode R₁ R₂ A.1 A.2 ≤ φ / 8} :=
      measurableSet_le (measurable_fRp2Ball mode hR₁_nn hR₂_nn (m n 0) (m n 1) (m n 2))
        measurable_const
    have hcompl : {A : Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ ×
          Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ |
          fRp2Ball mode R₁ R₂ A.1 A.2 ≤ φ / 8}ᶜ =
        {A | φ / 8 < fRp2Ball mode R₁ R₂ A.1 A.2} := by
      ext A; simp [not_le]
    have hcompl_eq := probReal_compl_eq_one_sub
      (μ := (stdGaussianMatrix (m n 1) (m n 0)).prod (stdGaussianMatrix (m n 2) (m n 1))) hmeas_le
    rw [hcompl] at hcompl_eq
    have hle_tail : ((stdGaussianMatrix (m n 1) (m n 0)).prod
        (stdGaussianMatrix (m n 2) (m n 1))).real {A | fRp2Ball mode R₁ R₂ A.1 A.2 ≤ φ / 8} ≤
        (V / (φ / 8) ^ 2) * Real.exp (-a * (n : ℝ)) := by
      have hrew : φ / 4 - φ / 8 = φ / 8 := by ring
      exact (hrew ▸ htail).trans hmgf'
    linarith
  exact tendsto_measureReal_fRp2_pos_of_ball mode (by positivity : 0 < φ / 8)
    hα₁ hα₂ (by dsimp [R₁]; linarith) (by dsimp [R₂]; linarith) hprop hball

/-- **Unconditional 2-layer plain RDT saddle-point injectivity theorem
(`(eq:hrd16)`–`(eq:hrd17)`):** if `0 < rdtObjective2 mode α₁ α₂` (with zero external convergence
or inner-supremum boundedness assumptions) and the first-layer prefix is typically injective in
`mode`, then the 2-layer Gaussian ReLU network is typically injective in `mode`. -/
theorem isTypicallyInjectiveByMode_two_of_rdtObjective2_pos (mode : InjectivityMode)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hpos : 0 < rdtObjective2 mode α₁ α₂) :
    IsTypicallyInjectiveByMode mode m := by
  obtain ⟨hm0, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁, α₂]).mp hprop
  have hm1_pos := eventually_pos_of_div_tendsto_pos hα₁ (by simpa using hlim 1)
  have hm2_pos := eventually_pos_of_div_tendsto_pos hα₂ (by simpa using hlim 2)
  have hprod := tendsto_measureReal_fRp2_pos_of_rdtObjective2_pos mode hα₁ hα₂ hprop hpos
  refine isTypicallyInjectiveByMode_two_of_fRp2_pos mode hm0 hPrev (hprod.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop 1, hm1_pos, hm2_pos] with n hn1 hm1p hm2p
  have : NeZero (m n 0) := ⟨by rw [hm0 n]; exact Nat.pos_iff_ne_zero.mp hn1⟩
  have : NeZero (m n 1) := ⟨hm1p.ne'⟩
  have : NeZero (m n 2) := ⟨hm2p.ne'⟩
  exact (measurePreserving_two_matrixChainMeasure (m n)).measureReal_preimage
    (measurableSet_fRp2_pos mode (m n 0) (m n 1) (m n 2)).nullMeasurableSet |>.symm

end

end Papers.arxiv_2412_19677
