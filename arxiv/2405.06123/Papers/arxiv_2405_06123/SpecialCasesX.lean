module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.ProportionalMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Special Cases for `m_X(t; j)`: Gompertz & Generalized Gompertz (`arXiv:2405.06123v1`)

This module formalizes Cases (i)–(ii) of Section 7 (`\label{Sec:special-cases}`), the
corresponding entries of Tables 3, 5, and 6 (`\label{tab:Tabella7}`, `\label{tab:Tabella8}`,
`\label{tab:Tabella10}`), and canonical `canonicalMeasure` counterexamples and sharp repairs for
all discrepancies in Cases (i)–(ii) under standard Lean axioms. Cases (iii)–(iv) and (v)–(vi) live
in `SpecialCasesXLogistic` and `SpecialCasesXKorf`.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 7 (L1124–L1356):
  - Case (i) Gompertz: Table 3 (L1164, L1176–L1177), L1202/L1204, Table 5 (L1285–L1289),
    Table 6 (L1325–L1326, L1337, L1347).
  - Case (ii) Generalized Gompertz: Table 3 (L1165, L1179–L1181), Table 5 (L1290–L1295),
    Table 6 (L1327, L1338–L1339, L1348).

## Formalization notes

* Case (i): reversed `≥` and mangled `log(ρ - 2)` threshold in `meanX > meanY`; reversed `≥` and
  missing `ρ` inside `log(2ρ/(ρ+1))` in `IsUnderdispersed`; false `sgn(Corr) = +1`; scrambled
  `𝒱_{1,1}`, wrong `𝒞_{1,1}` coeffs, missing `j` in `ℛ_{1,1}`; bogus `𝒱_{1,2}` and `1 + 1/j`
  (`α → 0`), `0` and `1 + 3/j + ...` (`α → ∞`), `1 + 1/j` (`β → 0`), `+∞` for `Var_Y` (`β → ∞`).
* Case (ii): missing `-` and upside-down `j` in `cvX`; `+∞` threshold for `meanX > meanY`
  (`ρ ≤ 2`); swapped branches and `≤` in `IsUnderdispersed`; `2^{Ab}` and spurious `2j` in
  `𝒞_{2,1}`.
-/

public section

open MeasureTheory Filter Topology
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_06123

section SharedHelpers

private lemma ite_rho_ne {α : Sort*} {rho : ℝ} [Decidable (rho ≠ 1)] (hne : rho ≠ 1)
    (a b : α) : (if rho ≠ 1 then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hne).elim

private lemma exp_two_mul_eq (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
  rw [show (2 : ℝ) * x = (2 : ℕ) * x by norm_num, Real.exp_nat_mul]

private lemma two_lt_exp_two : (2 : ℝ) < Real.exp 2 := by
  have := Real.exp_one_gt_d9
  nlinarith [exp_two_mul_eq 1, show Real.exp (2 * 1) = Real.exp 2 by norm_num]

private lemma not_tendsto_atTop_of_tendsto_nhds {ι : Type*} {F : Filter ι} [F.NeBot]
    {f : ι → ℝ} {L : ℝ} (hf : Tendsto f F (𝓝 L)) : ¬ Tendsto f F atTop := fun htop ↦ by
  obtain ⟨_, h1, h2⟩ := ((hf.eventually (Iio_mem_nhds (by linarith : L < L + 1))).and
    (htop.eventually_ge_atTop (L + 1))).exists
  linarith

private lemma bd_of_eq {Ω : Type*} [MeasurableSpace Ω] {P₁ P₂ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (heq : P₁ = P₂)
    {X Y : ℝ → Ω → ℕ} {lam mu : ℝ → ℝ} {j : ℕ}
    [h : IsTwoDimBirthDeathProcess P₁ X Y lam mu j] :
    IsTwoDimBirthDeathProcess P₂ X Y lam mu j := by subst heq; exact h

private lemma exists_canonical_prop {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 ≤ rho)
    (hc : ContinuousOn mu (Set.Ici 0)) (hnn : ∀ s ≥ 0, 0 ≤ mu s) (j : ℕ)
    {Q : ∀ (P : Measure CanonicalSpace) [IsProbabilityMeasure P], IsTwoDimBirthDeathProcess P
      canonicalSpreaders canonicalInactives (fun s ↦ rho * mu s) mu j → Prop}
    (hQ : ∀ P [IsProbabilityMeasure P] (hbd : IsTwoDimBirthDeathProcess P canonicalSpreaders
      canonicalInactives (fun s ↦ rho * mu s) mu j), Q P hbd) :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (hbd : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ rho * mu s) mu j), Q P hbd :=
  ⟨canonicalMeasure (fun s ↦ rho * mu s) mu (continuousOn_const.mul hc) hc
    (fun s hs ↦ mul_nonneg hrho (hnn s hs)) hnn j, inferInstance, inferInstance, hQ _ _⟩

private lemma exists_param_prop (mu : ℝ → ℝ → ℝ) (rho : ℝ) (j : ℕ) (D : ℝ → Prop) (a₀ : ℝ)
    (ha₀ : D a₀) (hc : ∀ a, D a → ContinuousOn (mu a) (Set.Ici 0))
    (hnn : ∀ a, D a → ∀ s ≥ 0, 0 ≤ mu a s) (hrho : 0 ≤ rho) :
    ∃ (P : ℝ → Measure CanonicalSpace) (hp : ∀ a, IsProbabilityMeasure (P a)),
      ∀ a, D a → @IsTwoDimBirthDeathProcess CanonicalSpace _ (P a) (hp a)
        canonicalSpreaders canonicalInactives (fun s ↦ rho * mu a s) (mu a) j := by
  classical
  let mk (a : ℝ) (ha : D a) := canonicalMeasure (fun s ↦ rho * mu a s) (mu a)
    (continuousOn_const.mul (hc a ha)) (hc a ha) (fun s hs ↦ mul_nonneg hrho (hnn a ha s hs))
    (hnn a ha) j
  let P : ℝ → Measure CanonicalSpace := fun a ↦ if h : D a then mk a h else mk a₀ ha₀
  have hp : ∀ a, IsProbabilityMeasure (P a) := fun a ↦ by dsimp [P]; split_ifs <;> infer_instance
  refine ⟨P, hp, fun a ha ↦ ?_⟩
  exact @bd_of_eq CanonicalSpace _ (mk a ha) (P a) inferInstance (hp a)
    (by dsimp [P]; split_ifs; rfl) canonicalSpreaders canonicalInactives
    (fun s ↦ rho * mu a s) (mu a) j inferInstance

private lemma cumInact_eq_on_Ici {mu : ℝ → ℝ} (F : ℝ → ℝ) (hmu : ContinuousOn mu (Set.Ici 0))
    (hF0 : F 0 = 0) (hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt F (mu s) (Set.Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) : cumInact mu t = F t := by
  have h0 := eq_on_Ici_of_hasDerivWithinAt_zero (fun s hs ↦
    ((hasDerivWithinAt_cumInact hmu hs).fun_sub (hd s hs)).congr_deriv (sub_self _)) ht
  simp only [cumInact_zero, hF0, sub_zero] at h0; linarith

private lemma corrXY_neg_of_covXY_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t)
    (hcov : covXY P X Y t < 0) : corrXY P X Y t < 0 := by
  have hX2 := memLp_spreaders P X Y hlam hmu hlam_nn hmu_nn j 2 ht
  have hY2 := memLp_inactives P X Y hlam hmu hlam_nn hmu_nn j 2 ht
  have hce := covXY_eq P X Y hlam hmu hlam_nn hmu_nn j ht
  have hz : ∀ {f g : Ω → ℝ}, MemLp f 2 P → ProbabilityTheory.variance f P = 0 →
      (∫ ω, f ω * g ω ∂P) = (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P := fun hf hv ↦ by
    rw [integral_congr_ae ((ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hf hv).mono
      fun _ hω ↦ by rw [hω]), integral_const_mul]
  have hvx : 0 < varX P X t := by
    rw [varX_def]; refine lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) fun h ↦ ?_
    have h1 := hz (g := fun ω ↦ (Y t ω : ℝ)) hX2 h.symm
    rw [hce, mixedMoment_def, meanX_def, meanY_def, h1, sub_self] at hcov; exact hcov.false
  have hvy : 0 < varY P Y t := by
    rw [varY_def]; refine lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) fun h ↦ ?_
    have h1 := hz (g := fun ω ↦ (X t ω : ℝ)) hY2 h.symm
    simp_rw [mul_comm (Y t _ : ℝ) (X t _ : ℝ)] at h1
    rw [hce, mixedMoment_def, meanX_def, meanY_def, h1, mul_comm, sub_self] at hcov
    exact hcov.false
  rw [corrXY_def, ProbabilityTheory.pearsonCorr_def, ← covXY_def, ← varX_def, ← varY_def]
  exact div_neg_of_neg_of_pos hcov (mul_pos (Real.sqrt_pos.mpr hvx) (Real.sqrt_pos.mpr hvy))

private lemma tendsto_lim_eq {ι α : Type*} {F : Filter ι} {f : ι → α} {a b : α}
    [TopologicalSpace α] (h : Tendsto f F (𝓝 a)) (hab : a = b) : Tendsto f F (𝓝 b) := hab ▸ h

private lemma tendsto_moments_of_cumInact_nhds {ι Ω : Type*} [MeasurableSpace Ω] {F : Filter ι}
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (X Y : ι → ℝ → Ω → ℕ)
    (mu : ι → ℝ → ℝ) (t_fn : ι → ℝ) {rho M₀ : ℝ} (hrho : 1 < rho) (j : ℕ)
    (hev : ∀ᶠ i in F, ContinuousOn (mu i) (Set.Ici 0) ∧ (∀ s ≥ 0, 0 ≤ mu i s) ∧ 0 ≤ t_fn i ∧
      IsTwoDimBirthDeathProcess (P i) (X i) (Y i) (fun s ↦ rho * mu i s) (mu i) j)
    (hM : Tendsto (fun i ↦ cumInact (mu i) (t_fn i)) F (𝓝 M₀)) :
    let L₀ := (rho - 1) * M₀
    Tendsto (fun i ↦ meanX (P i) (X i) (t_fn i)) F (𝓝 ((j : ℝ) * Real.exp L₀)) ∧
    Tendsto (fun i ↦ meanY (P i) (Y i) (t_fn i)) F (𝓝 ((j : ℝ) * (Real.exp L₀ - 1) / (rho - 1))) ∧
    Tendsto (fun i ↦ varX (P i) (X i) (t_fn i)) F
      (𝓝 ((j : ℝ) * (rho + 1) * Real.exp L₀ * (Real.exp L₀ - 1) / (rho - 1))) ∧
    Tendsto (fun i ↦ varY (P i) (Y i) (t_fn i)) F (𝓝 ((j : ℝ) * ((rho + 1) * Real.exp (2 * L₀) +
      (rho ^ 2 - 4 * rho * L₀ - 1) * Real.exp L₀ - rho * (rho + 1)) / (rho - 1) ^ 3)) ∧
    Tendsto (fun i ↦ covXY (P i) (X i) (Y i) (t_fn i)) F (𝓝 ((j : ℝ) * Real.exp L₀ *
      ((rho + 1) * Real.exp L₀ - 1 - rho * (1 + 2 * L₀)) / (rho - 1) ^ 2)) := by
  have hr0 : 0 < rho := by linarith
  have hne := hrho.ne'
  have hL := hM.const_mul (rho - 1)
  have he1 : Tendsto (fun i ↦ Real.exp ((rho - 1) * cumInact (mu i) (t_fn i))) F
      (𝓝 (Real.exp ((rho - 1) * M₀))) := Real.continuous_exp.continuousAt.tendsto.comp hL
  have he2 : Tendsto (fun i ↦ Real.exp (2 * ((rho - 1) * cumInact (mu i) (t_fn i)))) F
      (𝓝 (Real.exp (2 * ((rho - 1) * M₀)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hL.const_mul 2)
  refine ⟨(he1.const_mul (j : ℝ)).congr' (hev.mono fun i ⟨hm, hnn, ht, _⟩ ↦
      (meanX_prop (P i) (X i) (Y i) hr0 hm hnn j ht).symm),
    (((he1.sub_const 1).const_mul (j : ℝ)).div_const (rho - 1)).congr' (hev.mono fun i
      ⟨hm, hnn, ht, _⟩ ↦ by
        dsimp; rw [meanY_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne]; ring),
    ((((he1.const_mul ((j : ℝ) * (rho + 1))).mul (he1.sub_const 1))).div_const (rho - 1)).congr'
      (hev.mono fun i ⟨hm, hnn, ht, _⟩ ↦ by
        dsimp; rw [varX_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne]; ring),
    (((((he2.const_mul (rho + 1)).add ((((tendsto_const_nhds (x := rho ^ 2)).sub
      (hL.const_mul (4 * rho))).sub_const 1).mul he1)).sub_const (rho * (rho + 1))).const_mul
      (j : ℝ)).div_const ((rho - 1) ^ 3)).congr' (hev.mono fun i ⟨hm, hnn, ht, _⟩ ↦ by
        dsimp; rw [varY_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne]),
    ((((he1.const_mul (j : ℝ)).mul (((he1.const_mul (rho + 1)).sub_const 1).sub
      (((hL.const_mul 2).const_add 1).const_mul rho))).div_const ((rho - 1) ^ 2))).congr'
      (hev.mono fun i ⟨hm, hnn, ht, _⟩ ↦ by
        dsimp; rw [covXY_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne])⟩

private lemma tendsto_prop_of_cumInact_pos {ι Ω : Type*} [MeasurableSpace Ω] {F : Filter ι}
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (X Y : ι → ℝ → Ω → ℕ)
    (mu : ι → ℝ → ℝ) (t_fn : ι → ℝ) {rho M₀ : ℝ} (hrho : 1 < rho) (hM₀ : 0 < M₀) {j : ℕ}
    (hj : 1 ≤ j) (hev : ∀ᶠ i in F, ContinuousOn (mu i) (Set.Ici 0) ∧ (∀ s ≥ 0, 0 ≤ mu i s) ∧
      0 ≤ t_fn i ∧ IsTwoDimBirthDeathProcess (P i) (X i) (Y i) (fun s ↦ rho * mu i s) (mu i) j)
    (hM : Tendsto (fun i ↦ cumInact (mu i) (t_fn i)) F (𝓝 M₀)) :
    let L₀ := (rho - 1) * M₀
    Tendsto (fun i ↦ meanX (P i) (X i) (t_fn i)) F (𝓝 ((j : ℝ) * Real.exp L₀)) ∧
    Tendsto (fun i ↦ meanY (P i) (Y i) (t_fn i)) F (𝓝 ((j : ℝ) * (Real.exp L₀ - 1) / (rho - 1))) ∧
    Tendsto (fun i ↦ varX (P i) (X i) (t_fn i)) F
      (𝓝 ((j : ℝ) * (rho + 1) * Real.exp L₀ * (Real.exp L₀ - 1) / (rho - 1))) ∧
    Tendsto (fun i ↦ varY (P i) (Y i) (t_fn i)) F (𝓝 ((j : ℝ) * ((rho + 1) * Real.exp (2 * L₀) +
      (rho ^ 2 - 4 * rho * L₀ - 1) * Real.exp L₀ - rho * (rho + 1)) / (rho - 1) ^ 3)) ∧
    Tendsto (fun i ↦ covXY (P i) (X i) (Y i) (t_fn i)) F (𝓝 ((j : ℝ) * Real.exp L₀ *
      ((rho + 1) * Real.exp L₀ - 1 - rho * (1 + 2 * L₀)) / (rho - 1) ^ 2)) ∧
    Tendsto (fun i ↦ corrIndex (P i) (X i) (Y i) (t_fn i)) F
      (𝓝 (((Real.exp L₀ - 1) * (1 + (j : ℝ) * (rho - 1) + rho) - 2 * L₀ * rho) /
        ((j : ℝ) * (rho - 1) * (Real.exp L₀ - 1)))) := by
  have hr0 : 0 < rho := by linarith
  have hne := hrho.ne'
  have hr1 : 0 < rho - 1 := by linarith
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hene : Real.exp ((rho - 1) * M₀) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr1 hM₀)).ne'
  have hm := tendsto_moments_of_cumInact_nhds P X Y mu t_fn hrho j hev hM
  have he1 : Tendsto (fun i ↦ Real.exp ((rho - 1) * cumInact (mu i) (t_fn i))) F
      (𝓝 (Real.exp ((rho - 1) * M₀))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hM.const_mul (rho - 1))
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, (tendsto_lim_eq
    ((tendsto_const_nhds (x := 1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)))).sub
      (((hM.const_mul 2).mul_const rho).div ((he1.sub_const 1).const_mul (j : ℝ))
        (mul_ne_zero hj0 hene))) (by field_simp [hr1.ne', hj0, hene]; ring)).congr'
    ((hev.and (hM (Ioi_mem_nhds hM₀))).mono fun i ⟨⟨hm, hnn, ht, _⟩, hMt⟩ ↦ by
      dsimp; rw [corrIndex_prop _ _ _ hr0 hm hnn hj ht hMt, ite_rho_ne hne])⟩

private lemma tendsto_prop_of_cumInact_zero {ι Ω : Type*} [MeasurableSpace Ω] {F : Filter ι}
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (X Y : ι → ℝ → Ω → ℕ)
    (mu : ι → ℝ → ℝ) (t_fn : ι → ℝ) {rho : ℝ} (hrho : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    (hev : ∀ᶠ i in F, ContinuousOn (mu i) (Set.Ici 0) ∧ (∀ s ≥ 0, 0 ≤ mu i s) ∧ 0 ≤ t_fn i ∧
      IsTwoDimBirthDeathProcess (P i) (X i) (Y i) (fun s ↦ rho * mu i s) (mu i) j)
    (hM : Tendsto (fun i ↦ cumInact (mu i) (t_fn i)) F (𝓝[>] 0)) :
    Tendsto (fun i ↦ meanX (P i) (X i) (t_fn i)) F (𝓝 (j : ℝ)) ∧
    Tendsto (fun i ↦ meanY (P i) (Y i) (t_fn i)) F (𝓝 0) ∧
    Tendsto (fun i ↦ varX (P i) (X i) (t_fn i)) F (𝓝 0) ∧
    Tendsto (fun i ↦ varY (P i) (Y i) (t_fn i)) F (𝓝 0) ∧
    Tendsto (fun i ↦ covXY (P i) (X i) (Y i) (t_fn i)) F (𝓝 0) ∧
    Tendsto (fun i ↦ corrIndex (P i) (X i) (Y i) (t_fn i)) F (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hr0 : 0 < rho := by linarith
  have hne := hrho.ne'
  have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hm :=
    tendsto_moments_of_cumInact_nhds P X Y mu t_fn hrho j hev (hM.mono_right nhdsWithin_le_nhds)
  simp only [mul_zero, Real.exp_zero, mul_one, sub_self, zero_div] at hm
  have hratio : Tendsto (fun i ↦ cumInact (mu i) (t_fn i) /
      (Real.exp ((rho - 1) * cumInact (mu i) (t_fn i)) - 1)) F (𝓝 (rho - 1)⁻¹) :=
    (by simpa only [inv_div] using (Real.tendsto_exp_mul_sub_one_div (rho - 1)).inv₀ hr1 :
      Tendsto (fun x : ℝ ↦ x / (Real.exp ((rho - 1) * x) - 1)) (𝓝[≠] 0) (𝓝 (rho - 1)⁻¹)).comp
      (hM.mono_right (nhdsWithin_mono 0 fun _ hx ↦ hx.ne'))
  refine ⟨hm.1, hm.2.1, hm.2.2.1, tendsto_lim_eq hm.2.2.2.1 (by ring),
    tendsto_lim_eq hm.2.2.2.2 (by ring),
    (tendsto_lim_eq ((tendsto_const_nhds (x := 1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)))).sub
      (hratio.const_mul (2 * rho / (j : ℝ))))
      (by have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring)).congr'
      ((hev.and (hM self_mem_nhdsWithin)).mono fun i ⟨⟨hm, hnn, ht, _⟩, hMt⟩ ↦ by
        dsimp; rw [corrIndex_prop _ _ _ hr0 hm hnn hj ht hMt, ite_rho_ne hne]
        have := sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hr1 hMt.ne'))
        field_simp)⟩

private lemma tendsto_prop_of_cumInact_atTop {ι Ω : Type*} [MeasurableSpace Ω] {F : Filter ι}
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (X Y : ι → ℝ → Ω → ℕ)
    (mu : ι → ℝ → ℝ) (t_fn : ι → ℝ) {rho : ℝ} (hrho : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    (hev : ∀ᶠ i in F, ContinuousOn (mu i) (Set.Ici 0) ∧ (∀ s ≥ 0, 0 ≤ mu i s) ∧ 0 ≤ t_fn i ∧
      IsTwoDimBirthDeathProcess (P i) (X i) (Y i) (fun s ↦ rho * mu i s) (mu i) j)
    (hM : Tendsto (fun i ↦ cumInact (mu i) (t_fn i)) F atTop) :
    Tendsto (fun i ↦ meanX (P i) (X i) (t_fn i)) F atTop ∧
    Tendsto (fun i ↦ meanY (P i) (Y i) (t_fn i)) F atTop ∧
    Tendsto (fun i ↦ varX (P i) (X i) (t_fn i)) F atTop ∧
    Tendsto (fun i ↦ varY (P i) (Y i) (t_fn i)) F atTop ∧
    Tendsto (fun i ↦ covXY (P i) (X i) (Y i) (t_fn i)) F atTop ∧
    Tendsto (fun i ↦ corrIndex (P i) (X i) (Y i) (t_fn i)) F
      (𝓝 ((1 + (j : ℝ) * (rho - 1) + rho) / ((j : ℝ) * (rho - 1)))) := by
  have hr0 : 0 < rho := by linarith
  have hne := hrho.ne'
  have hr1 : 0 < rho - 1 := by linarith
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  let L_fn := fun i ↦ (rho - 1) * cumInact (mu i) (t_fn i)
  have hL : Tendsto L_fn F atTop := hM.const_mul_atTop hr1
  have hev' := hev.and (hM.eventually_gt_atTop 0)
  have he_top : Tendsto (fun i ↦ Real.exp (L_fn i)) F atTop := Real.tendsto_exp_atTop.comp hL
  have he2_top : Tendsto (fun i ↦ Real.exp (2 * L_fn i)) F atTop :=
    Real.tendsto_exp_atTop.comp (hL.const_mul_atTop two_pos)
  have he_neg : Tendsto (fun i ↦ Real.exp (-(L_fn i))) F (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
  have he2_neg : Tendsto (fun i ↦ Real.exp (-(2 * L_fn i))) F (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hL.const_mul_atTop two_pos))
  have hme : Tendsto (fun i ↦ L_fn i * Real.exp (-(L_fn i))) F (𝓝 0) :=
    (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
      Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0)).comp hL
  have hvy_fac : Tendsto (fun i ↦ (rho + 1) + (rho ^ 2 - 1) * Real.exp (-(L_fn i)) -
      4 * rho * (L_fn i * Real.exp (-(L_fn i))) - rho * (rho + 1) * Real.exp (-(2 * L_fn i)))
      F (𝓝 (rho + 1)) := by
    simpa only [mul_zero, add_zero, sub_zero] using (((tendsto_const_nhds.add
      (he_neg.const_mul (rho ^ 2 - 1))).sub (hme.const_mul (4 * rho))).sub
      (he2_neg.const_mul (rho * (rho + 1))))
  have hcov_fac : Tendsto (fun i ↦ (rho + 1) - (1 + rho) * Real.exp (-(L_fn i)) -
      2 * rho * (L_fn i * Real.exp (-(L_fn i)))) F (𝓝 (rho + 1)) := by
    simpa only [mul_zero, sub_zero] using
      ((tendsto_const_nhds.sub (he_neg.const_mul (1 + rho))).sub (hme.const_mul (2 * rho)))
  refine ⟨(he_top.const_mul_atTop hj_pos).congr' (hev'.mono fun i ⟨⟨hm, hnn, ht, _⟩, _⟩ ↦
      (meanX_prop (P i) (X i) (Y i) hr0 hm hnn j ht).symm),
    ((he_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).const_mul_atTop
      (div_pos hj_pos hr1)).congr' (hev'.mono fun i ⟨⟨hm, hnn, ht, _⟩, _⟩ ↦ by
        dsimp; rw [meanY_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne]; ring),
    (Tendsto.const_mul_atTop (div_pos (mul_pos hj_pos (by positivity : 0 < rho + 1)) hr1)
      (he_top.atTop_mul_atTop₀ (he_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))).congr'
      (hev'.mono fun i ⟨⟨hm, hnn, ht, _⟩, _⟩ ↦ by
        dsimp; rw [varX_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne]; ring),
    (he2_top.atTop_mul_pos (div_pos (mul_pos (by positivity : 0 < rho + 1) hj_pos)
      (pow_pos hr1 3)) ((hvy_fac.mul_const (j : ℝ)).div_const ((rho - 1) ^ 3))).congr'
      (hev'.mono fun i ⟨⟨hm, hnn, ht, _⟩, _⟩ ↦ by
        dsimp; rw [varY_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne]
        dsimp; simp_rw [Real.exp_neg, exp_two_mul_eq]
        have := Real.exp_ne_zero (L_fn i); have := (pow_pos hr1 3).ne'; field_simp; ring),
    (he2_top.atTop_mul_pos (div_pos (mul_pos (by positivity : 0 < rho + 1) hj_pos)
      (pow_pos hr1 2)) ((hcov_fac.mul_const (j : ℝ)).div_const ((rho - 1) ^ 2))).congr'
      (hev'.mono fun i ⟨⟨hm, hnn, ht, _⟩, _⟩ ↦ by
        dsimp; rw [covXY_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne]
        dsimp; simp_rw [Real.exp_neg, exp_two_mul_eq]
        have := Real.exp_ne_zero (L_fn i); have := (pow_pos hr1 2).ne'; field_simp; ring),
    (tendsto_lim_eq ((tendsto_const_nhds (x := (1 + (j : ℝ) * (rho - 1) + rho) /
        ((j : ℝ) * (rho - 1)))).sub ((hme.div (tendsto_lim_eq (tendsto_const_nhds.sub he_neg)
          (sub_zero _)) one_ne_zero).const_mul (2 * rho / ((j : ℝ) * (rho - 1)))))
        (by ring)).congr' (hev'.mono fun i ⟨⟨hm, hnn, ht, _⟩, hMt⟩ ↦ by
        dsimp [L_fn, Pi.div_apply]
        rw [corrIndex_prop _ _ _ hr0 hm hnn hj ht hMt, ite_rho_ne hne, Real.exp_neg]
        have := Real.exp_ne_zero ((rho - 1) * cumInact (mu i) (t_fn i))
        have he1 : Real.exp ((rho - 1) * cumInact (mu i) (t_fn i)) - 1 ≠ 0 :=
          sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr1 hMt)).ne'
        have h1e : 1 - (Real.exp ((rho - 1) * cumInact (mu i) (t_fn i)))⁻¹ ≠ 0 := fun h ↦
          he1 (sub_eq_zero.mpr (inv_eq_one.mp (by linarith)))
        have := hj_pos.ne'; have := hr1.ne'; field_simp; ring)⟩

private lemma tendsto_nhdsGT_zero_of_eq {f g : ℝ → ℝ} (hg : ContinuousAt g 0) (hg0 : g 0 = 0)
    (heq : ∀ᶠ a in 𝓝[>] (0 : ℝ), f a = g a) (hpos : ∀ a > 0, 0 < f a) :
    Tendsto f (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨((hg0 ▸ hg.tendsto).mono_left nhdsWithin_le_nhds).congr'
    (heq.mono fun _ h ↦ h.symm), Filter.Eventually.mono self_mem_nhdsWithin hpos⟩

end SharedHelpers


/-! ### 1. Case (i): Gompertz growth curve -/

section GompertzCase

/-- Per-capita inactivity intensity `μ(t) = α β e^{-β t} / (ρ - 1)` for the Gompertz model. -/
noncomputable def gompertzInact (alpha beta rho t : ℝ) : ℝ :=
  alpha * beta * Real.exp (-beta * t) / (rho - 1)
theorem gompertzInact_def (alpha beta rho : ℝ) : gompertzInact alpha beta rho =
    fun t ↦ alpha * beta * Real.exp (-beta * t) / (rho - 1) := by rfl
@[simp, grind =] theorem gompertzInact_apply (alpha beta rho t : ℝ) :
    gompertzInact alpha beta rho t = alpha * beta * Real.exp (-beta * t) / (rho - 1) := by rfl
theorem gompertzInact_pos {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho)
    (t : ℝ) : 0 < gompertzInact alpha beta rho t :=
  div_pos (mul_pos (mul_pos ha hb) (Real.exp_pos _)) (sub_pos.mpr hr)
theorem gompertzInact_nonneg {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho)
    (t : ℝ) : 0 ≤ gompertzInact alpha beta rho t := (gompertzInact_pos ha hb hr t).le
theorem continuousOn_gompertzInact (alpha beta rho : ℝ) :
    ContinuousOn (gompertzInact alpha beta rho) (Set.Ici 0) := by rw [gompertzInact_def]; fun_prop
private lemma gompertz_hyp {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho) :
    ContinuousOn (gompertzInact alpha beta rho) (Set.Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ gompertzInact alpha beta rho s :=
  ⟨continuousOn_gompertzInact alpha beta rho, fun s _ ↦ gompertzInact_nonneg ha hb hr s⟩

/-- Cumulative inactivity intensity `M(t) = α (1 - e^{-β t}) / (ρ - 1)` (Table 3 L1164). -/
theorem cumInact_gompertz {alpha beta rho : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    cumInact (gompertzInact alpha beta rho) t = alpha * (1 - Real.exp (-beta * t)) / (rho - 1) :=
  cumInact_eq_on_Ici (fun s ↦ alpha * (1 - Real.exp (-beta * s)) / (rho - 1))
    (continuousOn_gompertzInact alpha beta rho) (by norm_num) (fun s _ ↦ by
      have he : HasDerivAt (fun τ ↦ Real.exp (-beta * τ)) (-beta * Real.exp (-beta * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-beta)).exp
      exact (((((hasDerivAt_const s (1 : ℝ)).sub he).const_mul alpha).div_const
        (rho - 1)).hasDerivWithinAt).congr_deriv (by rw [gompertzInact_apply]; ring)) ht

private lemma cumInact_gompertz_pos {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta)
    (hr : 1 < rho) {t : ℝ} (ht : 0 < t) : 0 < cumInact (gompertzInact alpha beta rho) t := by
  rw [cumInact_gompertz ht.le]
  exact div_pos (mul_pos ha (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))))
    (sub_pos.mpr hr)

/-- Sharp `m_X > m_Y` threshold in the Gompertz model (fixing Table 3 L1164). -/
noncomputable def gompertzMeanDiffTime (alpha beta rho : ℝ) : ℝ :=
  Real.log (alpha / (alpha - Real.log (1 / (2 - rho)))) / beta
@[simp, grind =] theorem gompertzMeanDiffTime_apply (alpha beta rho : ℝ) : gompertzMeanDiffTime
    alpha beta rho = Real.log (alpha / (alpha - Real.log (1 / (2 - rho)))) / beta := by rfl

/-- Sharp underdispersion threshold in the Gompertz model (fixing Table 3 L1176–L1177). -/
noncomputable def gompertzUnderdispTime (alpha beta rho : ℝ) : ℝ :=
  Real.log (alpha / (alpha - Real.log (2 * rho / (rho + 1)))) / beta
@[simp, grind =] theorem gompertzUnderdispTime_apply (alpha beta rho : ℝ) : gompertzUnderdispTime
    alpha beta rho = Real.log (alpha / (alpha - Real.log (2 * rho / (rho + 1)))) / beta := by rfl

/-- Sharp Table 6 variance limit `𝒱_{1,1}(j)` (`t, β → +∞`, fixing L1325). -/
noncomputable def gompertzV11 (alpha rho : ℝ) (j : ℕ) : ℝ := (j : ℝ) * ((rho + 1) *
  Real.exp (2 * alpha) + (rho ^ 2 - 4 * rho * alpha - 1) * Real.exp alpha - rho * (rho + 1)) /
  (rho - 1) ^ 3
theorem gompertzV11_def (alpha rho : ℝ) : gompertzV11 alpha rho = fun j : ℕ ↦ (j : ℝ) *
    ((rho + 1) * Real.exp (2 * alpha) + (rho ^ 2 - 4 * rho * alpha - 1) * Real.exp alpha -
      rho * (rho + 1)) / (rho - 1) ^ 3 := by rfl
@[simp, grind =] theorem gompertzV11_apply (alpha rho : ℝ) (j : ℕ) : gompertzV11 alpha rho j =
    (j : ℝ) * ((rho + 1) * Real.exp (2 * alpha) + (rho ^ 2 - 4 * rho * alpha - 1) *
      Real.exp alpha - rho * (rho + 1)) / (rho - 1) ^ 3 := by rfl

/-- Sharp Table 6 covariance limit `𝒞_{1,1}(j)` (`t, β → +∞`, fixing L1337). -/
noncomputable def gompertzC11 (alpha rho : ℝ) (j : ℕ) : ℝ := (j : ℝ) * Real.exp alpha *
  ((rho + 1) * Real.exp alpha - 1 - rho * (1 + 2 * alpha)) / (rho - 1) ^ 2
theorem gompertzC11_def (alpha rho : ℝ) : gompertzC11 alpha rho = fun j : ℕ ↦ (j : ℝ) *
    Real.exp alpha * ((rho + 1) * Real.exp alpha - 1 - rho * (1 + 2 * alpha)) /
      (rho - 1) ^ 2 := by rfl
@[simp, grind =] theorem gompertzC11_apply (alpha rho : ℝ) (j : ℕ) : gompertzC11 alpha rho j =
    (j : ℝ) * Real.exp alpha * ((rho + 1) * Real.exp alpha - 1 - rho * (1 + 2 * alpha)) /
      (rho - 1) ^ 2 := by rfl

/-- Sharp Table 6 correlation index limit `ℛ_{1,1}(j)` (`t, β → +∞`, fixing L1347). -/
noncomputable def gompertzR11 (alpha rho : ℝ) (j : ℕ) : ℝ :=
  ((Real.exp alpha - 1) * (1 + (j : ℝ) * (rho - 1) + rho) - 2 * alpha * rho) /
    ((j : ℝ) * (rho - 1) * (Real.exp alpha - 1))
theorem gompertzR11_def (alpha rho : ℝ) : gompertzR11 alpha rho = fun j : ℕ ↦
    ((Real.exp alpha - 1) * (1 + (j : ℝ) * (rho - 1) + rho) - 2 * alpha * rho) /
      ((j : ℝ) * (rho - 1) * (Real.exp alpha - 1)) := by rfl
@[simp, grind =] theorem gompertzR11_apply (alpha rho : ℝ) (j : ℕ) : gompertzR11 alpha rho j =
    ((Real.exp alpha - 1) * (1 + (j : ℝ) * (rho - 1) + rho) - 2 * alpha * rho) /
      ((j : ℝ) * (rho - 1) * (Real.exp alpha - 1)) := by rfl

private lemma gompertz_lt_iff {alpha beta L t : ℝ} (ha : 0 < alpha) (hb : 0 < beta)
    (h : L < alpha) :
    alpha * (1 - Real.exp (-beta * t)) < L ↔ t < Real.log (alpha / (alpha - L)) / beta := by
  have hd : 0 < alpha - L := sub_pos.mpr h
  rw [lt_div_iff₀ hb, Real.lt_log_iff_exp_lt (div_pos ha hd), mul_comm t beta,
    show Real.exp (beta * t) = (Real.exp (-beta * t))⁻¹ by rw [← Real.exp_neg]; ring_nf,
    inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) hd]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

section GompertzMoments
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X Y : ℝ → Ω → ℕ)

/-- Table 3 (L1164): Gompertz conditional mean `m_X(t; j) = j exp(α (1 - e^{-β t}))`. -/
theorem meanX_gompertz {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * gompertzInact alpha beta rho s)
      (gompertzInact alpha beta rho) j] {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = (j : ℝ) * Real.exp (alpha * (1 - Real.exp (-beta * t))) := by
  obtain ⟨hc, hnn⟩ := gompertz_hyp ha hb hr
  rw [meanX_prop P X Y (rho := rho) (by linarith) hc hnn j ht, cumInact_gompertz ht,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hr.ne')]

/-- Gompertz conditional variance `Var_X(t; j)` for `t ≥ 0`. -/
theorem varX_gompertz {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * gompertzInact alpha beta rho s)
      (gompertzInact alpha beta rho) j] {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = (j : ℝ) * (rho + 1) / (rho - 1) * Real.exp (alpha * (1 - Real.exp (-beta * t))) *
      (Real.exp (alpha * (1 - Real.exp (-beta * t))) - 1) := by
  obtain ⟨hc, hnn⟩ := gompertz_hyp ha hb hr
  rw [varX_prop P X Y (rho := rho) (by linarith) hc hnn j ht, ite_rho_ne hr.ne',
    cumInact_gompertz ht, mul_div_cancel₀ _ (sub_ne_zero.mpr hr.ne')]

/-- Table 3 (L1176): Gompertz Fano factor `D_X(t; j)`. -/
theorem fanoX_gompertz {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j]
    {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t =
      (rho + 1) / (rho - 1) * (Real.exp (alpha - alpha * Real.exp (-beta * t)) - 1) := by
  obtain ⟨hc, hnn⟩ := gompertz_hyp ha hb hr
  rw [fanoX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    cumInact_gompertz ht, mul_div_cancel₀ _ (sub_ne_zero.mpr hr.ne'), mul_one_sub]

/-- Table 3 (L1177): exact Gompertz coefficient of variation `σ_X(t; j)`. -/
theorem cvX_gompertz {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j]
    {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t = Real.exp (-alpha / 2) / (j : ℝ) * Real.sqrt ((j : ℝ) * (rho + 1) / (rho - 1) *
      (Real.exp alpha - Real.exp (alpha * Real.exp (-beta * t)))) := by
  obtain ⟨hc, hnn⟩ := gompertz_hyp ha hb hr
  have hcp : 0 < Real.exp (-alpha / 2) / (j : ℝ) :=
    div_pos (Real.exp_pos _) (by exact_mod_cast hj)
  rw [cvX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    cumInact_gompertz ht, mul_div_cancel₀ _ (sub_ne_zero.mpr hr.ne'), ← Real.sqrt_sq hcp.le,
    ← Real.sqrt_mul (sq_nonneg _), div_pow, ← Real.exp_nat_mul]; congr 1
  have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'; have hae := Real.exp_ne_zero alpha
  rw [show (2 : ℕ) * (-alpha / 2) = -alpha by norm_num; ring,
    show -(alpha * (1 - Real.exp (-beta * t))) = alpha * Real.exp (-beta * t) - alpha by ring,
    Real.exp_sub, Real.exp_neg]; field_simp

/-- Sharp `m_X > m_Y` characterization in the Gompertz model (fixing Table 3 L1164). -/
theorem meanX_gt_meanY_gompertz {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta)
    (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t > meanY P Y t ↔ 2 ≤ rho ∨ (rho < 2 ∧ (alpha ≤ Real.log (1 / (2 - rho)) ∨
        t < gompertzMeanDiffTime alpha beta rho)) := by
  obtain ⟨hc, hnn⟩ := gompertz_hyp ha hb hr
  by_cases h2 : 2 ≤ rho
  · exact iff_of_true (meanY_lt_meanX_prop P X Y (rho := rho) h2 hc hnn hj ht) (Or.inl h2)
  · have hlt2 : rho < 2 := lt_of_not_ge h2
    rw [meanX_gt_meanY_iff_prop P X Y (rho := rho) (by linarith) hlt2 hc hnn hj ht,
      ite_rho_ne hr.ne', cumInact_gompertz ht, div_lt_div_iff_of_pos_right (sub_pos.mpr hr)]
    by_cases hle : alpha ≤ Real.log (1 / (2 - rho))
    · exact iff_of_true (lt_of_lt_of_le (by nlinarith [Real.exp_pos (-beta * t)]) hle)
        (Or.inr ⟨hlt2, Or.inl hle⟩)
    · rw [gompertzMeanDiffTime_apply, gompertz_lt_iff ha hb (lt_of_not_ge hle)]
      exact ⟨fun h ↦ Or.inr ⟨hlt2, Or.inr h⟩, fun h ↦ by
        rcases h with h | ⟨_, h | h⟩ <;> [exact absurd h h2; exact absurd h hle; exact h]⟩

/-- Sharp underdispersion characterization in the Gompertz model (fixing Table 3 L1176). -/
theorem isUnderdispersed_X_gompertz {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta)
    (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j]
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsUnderdispersed (fun ω ↦ (X t ω : ℝ)) P ↔
      alpha ≤ Real.log (2 * rho / (rho + 1)) ∨ t < gompertzUnderdispTime alpha beta rho := by
  obtain ⟨hc, hnn⟩ := gompertz_hyp ha hb hr
  rw [isUnderdispersed_X_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    cumInact_gompertz ht, div_lt_div_iff_of_pos_right (sub_pos.mpr hr)]
  by_cases hle : alpha ≤ Real.log (2 * rho / (rho + 1))
  · exact iff_of_true (lt_of_lt_of_le (by nlinarith [Real.exp_pos (-beta * t)]) hle) (Or.inl hle)
  · rw [gompertzUnderdispTime_apply, gompertz_lt_iff ha hb (lt_of_not_ge hle)]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd h' hle) id⟩

/-- Initial covariance slope `d/dt|_{t=0⁺} Cov(X(t), Y(t)) = -j α β / (ρ - 1) < 0` in Gompertz
(refuting Table 3 `sgn(Corr) = +1` and L1202/L1204). -/
theorem hasDerivWithinAt_covXY_gompertz_zero {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta)
    (hr : 1 < rho) (j : ℕ) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j] :
    HasDerivWithinAt (covXY P X Y) (-(j : ℝ) * (alpha * beta / (rho - 1))) (Set.Ici 0) 0 := by
  obtain ⟨hc, hnn⟩ := gompertz_hyp ha hb hr
  simpa [gompertzInact_apply] using
    hasDerivWithinAt_covXY_prop_zero P X Y (rho := rho) (by linarith) hc hnn j

theorem derivWithin_covXY_gompertz_zero_neg {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta)
    (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j] :
    derivWithin (covXY P X Y) (Set.Ici 0) 0 < 0 := by
  rw [(hasDerivWithinAt_covXY_gompertz_zero P X Y ha hb hr j).derivWithin
    (uniqueDiffWithinAt_Ici 0)]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hj))
    (div_pos (mul_pos ha hb) (sub_pos.mpr hr))

theorem tendsto_corrIndex_gompertz_nhdsGT_zero {alpha beta rho : ℝ} (ha : 0 < alpha)
    (hb : 0 < beta) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j] :
    Tendsto (corrIndex P X Y) (𝓝[>] 0) (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := tendsto_corrIndex_prop_nhdsGT_zero P X Y (rho := rho) (by linarith)
    (continuousOn_gompertzInact alpha beta rho) (fun s _ ↦ gompertzInact_pos ha hb hr s) hj
  rwa [show (1 : ℝ) - 1 / (j : ℝ) = ((j : ℝ) - 1) / (j : ℝ) by field_simp] at h
end GompertzMoments

section GompertzLimits
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Table 5 (L1285) and Table 6 (repaired): Gompertz time limits `t → +∞`. -/
theorem tendsto_gompertz_atTop_t (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    [hp : IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * gompertzInact alpha beta rho s)
      (gompertzInact alpha beta rho) j] :
    Tendsto (meanX P X) atTop (𝓝 ((j : ℝ) * Real.exp alpha)) ∧
    Tendsto (meanY P Y) atTop (𝓝 ((j : ℝ) * (Real.exp alpha - 1) / (rho - 1))) ∧
    Tendsto (varX P X) atTop
      (𝓝 ((j : ℝ) * (rho + 1) * Real.exp alpha * (Real.exp alpha - 1) / (rho - 1))) ∧
    Tendsto (varY P Y) atTop (𝓝 (gompertzV11 alpha rho j)) ∧
    Tendsto (covXY P X Y) atTop (𝓝 (gompertzC11 alpha rho j)) ∧
    Tendsto (corrIndex P X Y) atTop (𝓝 (gompertzR11 alpha rho j)) := by
  have hr1 : 0 < rho - 1 := sub_pos.mpr hr
  have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hb))
  have hM : Tendsto (cumInact (gompertzInact alpha beta rho)) atTop (𝓝 (alpha / (rho - 1))) :=
    (tendsto_lim_eq ((((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul alpha).div_const
      (rho - 1)) (by ring)).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
        (cumInact_gompertz ht).symm)
  have h := tendsto_prop_of_cumInact_pos (fun _ ↦ P) (fun _ ↦ X) (fun _ ↦ Y)
    (fun _ ↦ gompertzInact alpha beta rho) id hr (div_pos ha hr1) hj
    ((eventually_ge_atTop 0).mono fun _ ht ↦
      ⟨continuousOn_gompertzInact _ _ _, fun s _ ↦ gompertzInact_nonneg ha hb hr s, ht, hp⟩) hM
  rwa [mul_div_cancel₀ _ hr1.ne'] at h

/-- Table 5 (L1286 repaired): Gompertz parameter limit `α → 0⁺` for fixed `t > 0`. -/
theorem tendsto_gompertz_nhdsGT_zero_alpha (P : ℝ → Measure Ω)
    [∀ alpha, IsProbabilityMeasure (P alpha)] (X Y : ℝ → ℝ → Ω → ℕ)
    {beta rho : ℝ} (hb : 0 < beta) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t)
    (hproc : ∀ alpha > 0, IsTwoDimBirthDeathProcess (P alpha) (X alpha) (Y alpha)
      (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j) :
    Tendsto (fun a ↦ meanX (P a) (X a) t) (𝓝[>] 0) (𝓝 (j : ℝ)) ∧
    Tendsto (fun a ↦ meanY (P a) (Y a) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a ↦ varX (P a) (X a) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a ↦ varY (P a) (Y a) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a ↦ covXY (P a) (X a) (Y a) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a ↦ corrIndex (P a) (X a) (Y a) t) (𝓝[>] 0) (𝓝 (((j : ℝ) - 1) / (j : ℝ))) :=
  tendsto_prop_of_cumInact_zero P X Y (fun a ↦ gompertzInact a beta rho) (fun _ ↦ t) hr hj
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ ha ↦ ⟨continuousOn_gompertzInact _ _ _,
      fun s _ ↦ gompertzInact_nonneg ha hb hr s, ht.le, hproc _ ha⟩)
    (tendsto_nhdsGT_zero_of_eq (by fun_prop : ContinuousAt
        (fun a : ℝ ↦ a * (1 - Real.exp (-beta * t)) / (rho - 1)) 0) (by ring)
      (Filter.Eventually.of_forall fun _ ↦ cumInact_gompertz ht.le)
      fun _ ha ↦ cumInact_gompertz_pos ha hb hr ht)

/-- Table 5 (L1287 repaired): Gompertz parameter limit `α → +∞` for fixed `t > 0`. -/
theorem tendsto_gompertz_atTop_alpha (P : ℝ → Measure Ω) [∀ alpha, IsProbabilityMeasure (P alpha)]
    (X Y : ℝ → ℝ → Ω → ℕ) {beta rho : ℝ} (hb : 0 < beta) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t) (hproc : ∀ alpha > 0, IsTwoDimBirthDeathProcess (P alpha) (X alpha)
      (Y alpha) (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j) :
    Tendsto (fun a ↦ meanX (P a) (X a) t) atTop atTop ∧
    Tendsto (fun a ↦ meanY (P a) (Y a) t) atTop atTop ∧
    Tendsto (fun a ↦ varX (P a) (X a) t) atTop atTop ∧
    Tendsto (fun a ↦ varY (P a) (Y a) t) atTop atTop ∧
    Tendsto (fun a ↦ covXY (P a) (X a) (Y a) t) atTop atTop ∧
    Tendsto (fun a ↦ corrIndex (P a) (X a) (Y a) t) atTop
      (𝓝 ((1 + (j : ℝ) * (rho - 1) + rho) / ((j : ℝ) * (rho - 1)))) :=
  tendsto_prop_of_cumInact_atTop P X Y (fun a ↦ gompertzInact a beta rho) (fun _ ↦ t) hr hj
    ((eventually_gt_atTop 0).mono fun _ ha ↦ ⟨continuousOn_gompertzInact _ _ _,
      fun s _ ↦ gompertzInact_nonneg ha hb hr s, ht.le, hproc _ ha⟩)
    ((tendsto_id.atTop_mul_const (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (show -beta * t < 0 by nlinarith))) (sub_pos.mpr hr))).congr fun _ ↦ by
      rw [cumInact_gompertz ht.le]; dsimp only [id_eq]; ring)

/-- Table 5 (L1288 repaired): Gompertz parameter limit `β → 0⁺` for fixed `t > 0`. -/
theorem tendsto_gompertz_nhdsGT_zero_beta (P : ℝ → Measure Ω)
    [∀ beta, IsProbabilityMeasure (P beta)] (X Y : ℝ → ℝ → Ω → ℕ) {alpha rho : ℝ}
    (ha : 0 < alpha) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t)
    (hproc : ∀ beta > 0, IsTwoDimBirthDeathProcess (P beta) (X beta) (Y beta)
      (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j) :
    Tendsto (fun b ↦ meanX (P b) (X b) t) (𝓝[>] 0) (𝓝 (j : ℝ)) ∧
    Tendsto (fun b ↦ meanY (P b) (Y b) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun b ↦ varX (P b) (X b) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun b ↦ varY (P b) (Y b) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun b ↦ covXY (P b) (X b) (Y b) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun b ↦ corrIndex (P b) (X b) (Y b) t) (𝓝[>] 0) (𝓝 (((j : ℝ) - 1) / (j : ℝ))) :=
  tendsto_prop_of_cumInact_zero P X Y (fun b ↦ gompertzInact alpha b rho) (fun _ ↦ t) hr hj
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hb ↦ ⟨continuousOn_gompertzInact _ _ _,
      fun s _ ↦ gompertzInact_nonneg ha hb hr s, ht.le, hproc _ hb⟩)
    (tendsto_nhdsGT_zero_of_eq (by fun_prop : ContinuousAt
        (fun b : ℝ ↦ alpha * (1 - Real.exp (-b * t)) / (rho - 1)) 0) (by simp)
      (Filter.Eventually.of_forall fun _ ↦ cumInact_gompertz ht.le)
      fun _ hb ↦ cumInact_gompertz_pos ha hb hr ht)

/-- Table 5 (L1289 repaired): Gompertz parameter limit `β → +∞` for fixed `t > 0`. -/
theorem tendsto_gompertz_atTop_beta (P : ℝ → Measure Ω) [∀ beta, IsProbabilityMeasure (P beta)]
    (X Y : ℝ → ℝ → Ω → ℕ) {alpha rho : ℝ} (ha : 0 < alpha) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t) (hproc : ∀ beta > 0, IsTwoDimBirthDeathProcess (P beta) (X beta)
      (Y beta) (fun s ↦ rho * gompertzInact alpha beta rho s) (gompertzInact alpha beta rho) j) :
    Tendsto (fun b ↦ meanX (P b) (X b) t) atTop (𝓝 ((j : ℝ) * Real.exp alpha)) ∧
    Tendsto (fun b ↦ meanY (P b) (Y b) t) atTop (𝓝 ((j : ℝ) * (Real.exp alpha - 1) / (rho - 1))) ∧
    Tendsto (fun b ↦ varX (P b) (X b) t) atTop
      (𝓝 ((j : ℝ) * (rho + 1) * Real.exp alpha * (Real.exp alpha - 1) / (rho - 1))) ∧
    Tendsto (fun b ↦ varY (P b) (Y b) t) atTop (𝓝 (gompertzV11 alpha rho j)) ∧
    Tendsto (fun b ↦ covXY (P b) (X b) (Y b) t) atTop (𝓝 (gompertzC11 alpha rho j)) ∧
    Tendsto (fun b ↦ corrIndex (P b) (X b) (Y b) t) atTop (𝓝 (gompertzR11 alpha rho j)) := by
  have hr1 : 0 < rho - 1 := sub_pos.mpr hr
  have hexp : Tendsto (fun b : ℝ ↦ Real.exp (-b * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (((tendsto_id.atTop_mul_const ht).const_mul_atTop_of_neg
      (by norm_num : (-1 : ℝ) < 0)).congr fun _ ↦ by dsimp only [id_eq]; ring)
  have hM : Tendsto (fun b ↦ cumInact (gompertzInact alpha b rho) t) atTop
      (𝓝 (alpha / (rho - 1))) :=
    (tendsto_lim_eq ((((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul alpha).div_const
      (rho - 1)) (by ring)).congr fun _ ↦ (cumInact_gompertz ht.le).symm
  have h := tendsto_prop_of_cumInact_pos P X Y (fun b ↦ gompertzInact alpha b rho) (fun _ ↦ t)
    hr (div_pos ha hr1) hj ((eventually_gt_atTop 0).mono fun _ hb ↦
      ⟨continuousOn_gompertzInact _ _ _, fun s _ ↦ gompertzInact_nonneg ha hb hr s,
        ht.le, hproc _ hb⟩) hM
  rwa [mul_div_cancel₀ _ hr1.ne'] at h
end GompertzLimits

section GompertzErrata

/-- **Table 3 L1164 Gompertz erratum counterexample (`m_X > m_Y`)**. -/
theorem erratum_gompertz_mean_comparison_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (3 / 2 : ℝ) * gompertzInact 2 1 (3 / 2) s) (gompertzInact 2 1 (3 / 2)) 1),
      (3 / 2 : ℝ) - 2 < 0 ∧ 0 < gompertzMeanDiffTime 2 1 (3 / 2) ∧
      meanX P canonicalSpreaders 0 > meanY P canonicalInactives 0 ∧
      gompertzMeanDiffTime 2 1 (3 / 2) ≤ 2 ∧
      ¬ (meanX P canonicalSpreaders 2 > meanY P canonicalInactives 2) := by
  refine exists_canonical_prop (by norm_num) (continuousOn_gompertzInact 2 1 (3 / 2))
    (fun s _ ↦ gompertzInact_nonneg (by norm_num) one_pos (by norm_num) s) 1 fun P _ _ ↦ ?_
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hl' := Real.log_two_lt_d9
  have h2 : (1 : ℝ) / (2 - (3 / 2 : ℝ)) = 2 := by norm_num
  have ht0 : 0 < gompertzMeanDiffTime 2 1 (3 / 2) := by
    rw [gompertzMeanDiffTime_apply, h2, div_one]
    exact Real.log_pos (by rw [lt_div_iff₀] <;> linarith)
  have ht2 : gompertzMeanDiffTime 2 1 (3 / 2) < 2 := by
    rw [gompertzMeanDiffTime_apply, h2, div_one,
      Real.log_lt_iff_lt_exp (div_pos (by norm_num) (by linarith))]
    exact ((div_lt_iff₀ (by linarith)).mpr (by nlinarith)).trans two_lt_exp_two
  have hm := fun {t : ℝ} (ht : 0 ≤ t) ↦ meanX_gt_meanY_gompertz P canonicalSpreaders
    canonicalInactives (alpha := 2) (beta := 1) (rho := 3 / 2) (by norm_num) one_pos
    (by norm_num) le_rfl ht
  refine ⟨by norm_num, ht0, (hm le_rfl).mpr (Or.inr ⟨by norm_num, Or.inr ht0⟩), ht2.le,
    fun h ↦ ?_⟩
  rcases (hm (by norm_num)).mp h with _ | ⟨_, hle | _⟩ <;>
    [linarith; (rw [h2] at hle; linarith); linarith]

/-- **Table 3 L1176–L1177 Gompertz erratum counterexample (underdispersion)**. -/
theorem erratum_gompertz_underdispersion_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * gompertzInact 1 1 2 s) (gompertzInact 1 1 2) 1),
      (1 : ℝ) / 1 * Real.log (1 / (1 - Real.log 2 + Real.log (1 + 2))) ≤ 2 ∧
      ¬ ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders 2 ω : ℝ)) P := by
  refine exists_canonical_prop (by norm_num) (continuousOn_gompertzInact 1 1 2)
    (fun s _ ↦ gompertzInact_nonneg one_pos one_pos (by norm_num) s) 1 fun P _ _ ↦ ?_
  have hlog43 : Real.log (4 / 3) ≤ 1 / 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hp : (1 : ℝ) / 1 * Real.log (1 / (1 - Real.log 2 + Real.log (1 + 2))) < 0 := by
    rw [one_div, inv_one, one_mul, show (1 + 2 : ℝ) = 3 by norm_num,
      show (1 : ℝ) - Real.log 2 + Real.log 3 = 1 + (Real.log 3 - Real.log 2) by ring,
      ← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_neg (div_pos one_pos (by linarith))
      ((div_lt_one (by linarith)).mpr (by linarith))
  have ht2 : gompertzUnderdispTime 1 1 2 < 2 := by
    rw [gompertzUnderdispTime_apply, div_one, show (2 : ℝ) * 2 / (2 + 1) = 4 / 3 by norm_num,
      Real.log_lt_iff_lt_exp (div_pos one_pos (by linarith))]
    linarith [two_lt_exp_two,
      (div_le_iff₀ (by linarith)).mpr (by linarith : (1 : ℝ) ≤ 3 / 2 * (1 - Real.log (4 / 3)))]
  refine ⟨hp.le.trans (by norm_num), fun h ↦ ?_⟩
  rcases (isUnderdispersed_X_gompertz P canonicalSpreaders canonicalInactives (alpha := 1)
    (beta := 1) (rho := 2) one_pos one_pos (by norm_num) le_rfl (by norm_num)).mp h with hle | _
  · rw [show (2 : ℝ) * 2 / (2 + 1) = 4 / 3 by norm_num] at hle; linarith
  · linarith

/-- **Table 3 L1164 & L1202/L1204 Gompertz erratum counterexample (`sgn(Corr) = +1`)**. -/
theorem erratum_gompertz_corr_sign_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * gompertzInact 1 1 2 s) (gompertzInact 1 1 2) 1),
      derivWithin (covXY P canonicalSpreaders canonicalInactives) (Set.Ici 0) 0 < 0 ∧
      Tendsto (corrIndex P canonicalSpreaders canonicalInactives) (𝓝[>] 0) (𝓝 0) ∧
      covXY P canonicalSpreaders canonicalInactives (1 / 4) < 0 ∧
      corrXY P canonicalSpreaders canonicalInactives (1 / 4) < 0 ∧
      corrIndex P canonicalSpreaders canonicalInactives (1 / 4) < 1 := by
  let mu := gompertzInact 1 1 2
  have hc := continuousOn_gompertzInact 1 1 2
  have hnn : ∀ s ≥ 0, 0 ≤ mu s := fun s _ ↦ gompertzInact_nonneg one_pos one_pos (by norm_num) s
  have hlam : ContinuousOn (fun s ↦ (2 : ℝ) * mu s) (Set.Ici 0) :=
    (continuousOn_const (c := (2 : ℝ))).mul hc
  refine exists_canonical_prop (by norm_num) hc hnn 1 fun P _ _ ↦ ?_
  have hMp : 0 < cumInact mu (1 / 4) :=
    cumInact_gompertz_pos one_pos one_pos (by norm_num) (by norm_num)
  have hMl : cumInact mu (1 / 4) < 1 / 4 := by
    rw [cumInact_gompertz (by norm_num)]; norm_num
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)]
  have hex : Real.exp (cumInact mu (1 / 4)) < (1 - cumInact mu (1 / 4))⁻¹ := by
    rw [lt_inv_comm₀ (Real.exp_pos _) (by linarith), ← Real.exp_neg]
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hMp.ne')]
  have hcov : covXY P canonicalSpreaders canonicalInactives (1 / 4) < 0 := by
    rw [covXY_prop P canonicalSpreaders canonicalInactives (mu := mu) (rho := 2) (by norm_num)
      hc hnn 1 (by norm_num), ite_rho_ne (by norm_num)]
    dsimp only; rw [Nat.cast_one, one_mul,
      show (2 - 1 : ℝ) * cumInact mu (1 / 4) = cumInact mu (1 / 4) by ring]
    have h1m : 0 < 1 - cumInact mu (1 / 4) := by linarith
    have hn : 3 * (1 - cumInact mu (1 / 4))⁻¹ - 1 - 2 * (1 + 2 * cumInact mu (1 / 4)) < 0 := by
      rw [show 3 * (1 - cumInact mu (1 / 4))⁻¹ - 1 - 2 * (1 + 2 * cumInact mu (1 / 4)) =
          cumInact mu (1 / 4) * (4 * cumInact mu (1 / 4) - 1) / (1 - cumInact mu (1 / 4)) by
        field_simp [h1m.ne']; ring]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hMp (by linarith)) h1m
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) (by nlinarith))
      (by norm_num)
  have hmX : 0 < meanX P canonicalSpreaders (1 / 4) := by
    rw [meanX_prop P canonicalSpreaders canonicalInactives (mu := mu) (rho := 2) (by norm_num)
      hc hnn 1 (by norm_num)]; positivity
  have hmY := meanY_prop_pos P canonicalSpreaders canonicalInactives (mu := mu) (rho := 2)
    (by norm_num) hc hnn le_rfl (by norm_num) hMp
  have hlim := tendsto_corrIndex_gompertz_nhdsGT_zero P canonicalSpreaders canonicalInactives
    (alpha := 1) (beta := 1) (rho := 2) one_pos one_pos (by norm_num) le_rfl
  norm_num at hlim
  exact ⟨derivWithin_covXY_gompertz_zero_neg P canonicalSpreaders canonicalInactives (alpha := 1)
      (beta := 1) (rho := 2) one_pos one_pos (by norm_num) le_rfl,
    hlim, hcov, corrXY_neg_of_covXY_neg P canonicalSpreaders canonicalInactives hlam hc
      (fun s hs ↦ mul_nonneg (by norm_num) (hnn s hs)) hnn 1 (by norm_num) hcov,
    (corrIndex_lt_one_iff_covXY_neg P canonicalSpreaders canonicalInactives hlam hc
      (fun s hs ↦ mul_nonneg (by norm_num) (hnn s hs)) hnn 1 (by norm_num) hmX hmY).mpr hcov⟩

/-- **Table 6 (L1325, L1326, L1337, L1347) Gompertz errata counterexamples**. -/
theorem erratum_gompertz_table6_counterexamples :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * gompertzInact 2 3 2 s) (gompertzInact 2 3 2) 1),
      Tendsto (varY P canonicalInactives) atTop (𝓝 (gompertzV11 2 2 1)) ∧
      ¬ Tendsto (varY P canonicalInactives) atTop (𝓝 (3 * (-2 * (1 + 2) + (1 + 2) * Real.exp 2 +
        Real.exp 1 * (-1 + 2 ^ 2 - 4 * 2 * 1)) / (2 - 1 : ℝ) ^ 3)) ∧
      (3 : ℝ) * Real.exp (1 - 2 * Real.exp (-2)) *
        (Real.exp (1 * Real.exp (-2)) - Real.exp 1) < 0 ∧
      Tendsto (covXY P canonicalSpreaders canonicalInactives) atTop (𝓝 (gompertzC11 2 2 1)) ∧
      ¬ Tendsto (covXY P canonicalSpreaders canonicalInactives) atTop
        (𝓝 (1 * Real.exp 2 * (1 - 2 * (3 + 2 * 2) + Real.exp 2 * (3 * 2 - 1)) /
          (2 - 1 : ℝ) ^ 2)) ∧
      Tendsto (corrIndex P canonicalSpreaders canonicalInactives) atTop (𝓝 (gompertzR11 2 2 1)) ∧
      ¬ Tendsto (corrIndex P canonicalSpreaders canonicalInactives) atTop
        (𝓝 ((1 + 1 - (3 + 2 * 2 + 1) * 2 + Real.exp 2 * (-1 + 1 * (2 - 1) + 3 * 2)) /
          ((Real.exp 2 - 1) * (2 - 1 : ℝ)))) := by
  refine exists_canonical_prop (by norm_num) (continuousOn_gompertzInact 2 3 2)
    (fun s _ ↦ gompertzInact_nonneg (by norm_num) (by norm_num) (by norm_num) s) 1 fun P _ _ ↦ ?_
  have hl := tendsto_gompertz_atTop_t (alpha := 2) (beta := 3) (rho := 2) P canonicalSpreaders
    canonicalInactives (by norm_num) (by norm_num) (by norm_num) le_rfl
  have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  refine ⟨hl.2.2.2.1, fun h ↦ ?_, mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.exp_pos _))
      (sub_neg.mpr (Real.exp_lt_exp.mpr (by simp [Real.exp_lt_one_iff]))),
    hl.2.2.2.2.1, fun h ↦ ?_, hl.2.2.2.2.2, fun h ↦ ?_⟩
  · have heq := tendsto_nhds_unique hl.2.2.2.1 h
    simp only [gompertzV11_apply, Nat.cast_one] at heq; norm_num at heq; rw [he4, he2] at heq
    have hp : 0 < 3 * Real.exp 1 ^ 2 - 22 := by nlinarith
    nlinarith [mul_pos (sq_pos_of_pos (Real.exp_pos 1)) hp]
  · have heq := tendsto_nhds_unique hl.2.2.2.2.1 h
    simp only [gompertzC11_apply, Nat.cast_one] at heq; norm_num at heq; rw [he2] at heq
    nlinarith [Real.exp_pos 1]
  · have heq := tendsto_nhds_unique hl.2.2.2.2.2 h
    simp only [gompertzR11_apply, Nat.cast_one] at heq
    have h1 : Real.exp 2 - 1 ≠ 0 := by rw [he2]; nlinarith
    norm_num at heq; field_simp at heq; rw [he2] at heq; nlinarith

/-- **Table 5 (L1286–L1289) Gompertz parameter-limit errata counterexamples**. -/
theorem erratum_gompertz_table5_param_counterexamples :
    (∃ (P : ℝ → Measure CanonicalSpace) (_ : ∀ a, IsProbabilityMeasure (P a))
        (_ : ∀ a > 0, IsTwoDimBirthDeathProcess (P a) canonicalSpreaders canonicalInactives
          (fun s ↦ (2 : ℝ) * gompertzInact a 1 2 s) (gompertzInact a 1 2) 1),
      Tendsto (fun a ↦ varY (P a) canonicalInactives 1) (𝓝[>] 0) (𝓝 0) ∧
      (1 : ℝ) * Real.exp (1 - 2 * Real.exp (-2)) *
        (Real.exp (1 * Real.exp (-2)) - Real.exp 1) ≠ 0 ∧
      Tendsto (fun a ↦ corrIndex (P a) canonicalSpreaders canonicalInactives 1) (𝓝[>] 0) (𝓝 0) ∧
      ¬ Tendsto (fun a ↦ corrIndex (P a) canonicalSpreaders canonicalInactives 1) (𝓝[>] 0)
        (𝓝 ((1 : ℝ) + 1 / 1)) ∧
      Tendsto (fun a ↦ varY (P a) canonicalInactives 1) atTop atTop ∧
      ¬ Tendsto (fun a ↦ varY (P a) canonicalInactives 1) atTop (𝓝 0) ∧
      Tendsto (fun a ↦ corrIndex (P a) canonicalSpreaders canonicalInactives 1) atTop (𝓝 4) ∧
      ¬ Tendsto (fun a ↦ corrIndex (P a) canonicalSpreaders canonicalInactives 1) atTop
        (𝓝 ((1 : ℝ) + 3 / 1 + 2 / (1 * (2 - 1))))) ∧
    (∃ (Q : ℝ → Measure CanonicalSpace) (_ : ∀ b, IsProbabilityMeasure (Q b))
        (_ : ∀ b > 0, IsTwoDimBirthDeathProcess (Q b) canonicalSpreaders canonicalInactives
          (fun s ↦ (2 : ℝ) * gompertzInact 2 b 2 s) (gompertzInact 2 b 2) 1),
      Tendsto (fun b ↦ corrIndex (Q b) canonicalSpreaders canonicalInactives 1) (𝓝[>] 0) (𝓝 0) ∧
      ¬ Tendsto (fun b ↦ corrIndex (Q b) canonicalSpreaders canonicalInactives 1) (𝓝[>] 0)
        (𝓝 ((1 : ℝ) + 1 / 1)) ∧
      Tendsto (fun b ↦ varY (Q b) canonicalInactives 1) atTop (𝓝 (gompertzV11 2 2 1)) ∧
      ¬ Tendsto (fun b ↦ varY (Q b) canonicalInactives 1) atTop atTop) := by
  obtain ⟨P, hPp, hPp'⟩ := exists_param_prop (fun a ↦ gompertzInact a 1 2) 2 1 (0 < ·) 1
    one_pos (fun a _ ↦ continuousOn_gompertzInact a 1 2)
    (fun _ ha s _ ↦ gompertzInact_nonneg ha one_pos (by norm_num) s) (by norm_num)
  obtain ⟨Q, hQp, hQp'⟩ := exists_param_prop (fun b ↦ gompertzInact 2 b 2) 2 1 (0 < ·) 1
    one_pos (fun b _ ↦ continuousOn_gompertzInact 2 b 2)
    (fun _ hb s _ ↦ gompertzInact_nonneg (by norm_num) hb (by norm_num) s) (by norm_num)
  have hPa0 := tendsto_gompertz_nhdsGT_zero_alpha P (fun _ ↦ canonicalSpreaders)
    (fun _ ↦ canonicalInactives) one_pos (by norm_num) le_rfl one_pos hPp'
  have hPat := tendsto_gompertz_atTop_alpha P (fun _ ↦ canonicalSpreaders)
    (fun _ ↦ canonicalInactives) one_pos (by norm_num) le_rfl one_pos hPp'
  have hQb0 := tendsto_gompertz_nhdsGT_zero_beta Q (fun _ ↦ canonicalSpreaders)
    (fun _ ↦ canonicalInactives) (by norm_num) (by norm_num) le_rfl one_pos hQp'
  have hQbt := tendsto_gompertz_atTop_beta Q (fun _ ↦ canonicalSpreaders)
    (fun _ ↦ canonicalInactives) (by norm_num) (by norm_num) le_rfl one_pos hQp'
  norm_num at hPa0 hPat hQb0
  exact ⟨⟨P, hPp, hPp', hPa0.2.2.2.1, (mul_neg_of_pos_of_neg (mul_pos one_pos (Real.exp_pos _))
      (sub_neg.mpr (Real.exp_lt_exp.mpr (by simp [Real.exp_lt_one_iff])))).ne, hPa0.2.2.2.2.2,
      fun h ↦ by linarith [tendsto_nhds_unique hPa0.2.2.2.2.2 h], hPat.2.2.2.1,
      fun h ↦ not_tendsto_atTop_of_tendsto_nhds h hPat.2.2.2.1, hPat.2.2.2.2.2,
      fun h ↦ by linarith [tendsto_nhds_unique hPat.2.2.2.2.2 h]⟩,
    ⟨Q, hQp, hQp', hQb0.2.2.2.2.2, fun h ↦ by linarith [tendsto_nhds_unique hQb0.2.2.2.2.2 h],
      hQbt.2.2.2.1, not_tendsto_atTop_of_tendsto_nhds hQbt.2.2.2.1⟩⟩

end GompertzErrata
end GompertzCase

/-! ### 2. Case (ii): Generalized Gompertz growth curve -/

section GenGompertzCase

/-- Per-capita inactivity intensity `μ(t) = A b² / ((ρ - 1) (t + b)²)` (generalized Gompertz). -/
noncomputable def genGompertzInact (A b rho t : ℝ) : ℝ := A * b ^ 2 / ((rho - 1) * (t + b) ^ 2)

theorem genGompertzInact_def (A b rho : ℝ) :
    genGompertzInact A b rho = fun t ↦ A * b ^ 2 / ((rho - 1) * (t + b) ^ 2) := by rfl
@[simp, grind =] theorem genGompertzInact_apply (A b rho t : ℝ) :
    genGompertzInact A b rho t = A * b ^ 2 / ((rho - 1) * (t + b) ^ 2) := by rfl

theorem genGompertzInact_pos {A b rho : ℝ} (hA : 0 < A) (hb : 0 < b) (hr : 1 < rho) {t : ℝ}
    (ht : 0 ≤ t) : 0 < genGompertzInact A b rho t :=
  div_pos (mul_pos hA (sq_pos_of_pos hb)) (mul_pos (sub_pos.mpr hr) (sq_pos_of_pos (by linarith)))
theorem genGompertzInact_nonneg {A b rho : ℝ} (hA : 0 < A) (hr : 1 < rho) (t : ℝ) :
    0 ≤ genGompertzInact A b rho t :=
  div_nonneg (mul_nonneg hA.le (sq_nonneg _)) (mul_nonneg (sub_pos.mpr hr).le (sq_nonneg _))
theorem continuousOn_genGompertzInact (A b rho : ℝ) (hb : 0 < b) (hr : 1 < rho) :
    ContinuousOn (genGompertzInact A b rho) (Set.Ici 0) := by
  rw [genGompertzInact_def]
  exact continuousOn_const.div (continuousOn_const.mul ((continuousOn_id.add
    continuousOn_const).pow 2)) fun s (hs : 0 ≤ s) ↦
      mul_ne_zero (sub_pos.mpr hr).ne' (pow_ne_zero 2 (by linarith))

private lemma genGompertz_hyp {A b rho : ℝ} (hA : 0 < A) (hb : 0 < b) (hr : 1 < rho) :
    ContinuousOn (genGompertzInact A b rho) (Set.Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ genGompertzInact A b rho s :=
  ⟨continuousOn_genGompertzInact A b rho hb hr, fun s _ ↦ genGompertzInact_nonneg hA hr s⟩

/-- Cumulative inactivity intensity `M(t) = A b t / ((ρ - 1) (t + b))` (Table 3 L1165). -/
theorem cumInact_genGompertz {A b rho : ℝ} (hb : 0 < b) (hr : 1 < rho) {t : ℝ} (ht : 0 ≤ t) :
    cumInact (genGompertzInact A b rho) t = A * b * t / ((rho - 1) * (t + b)) := by
  have hr1 : rho - 1 ≠ 0 := (sub_pos.mpr hr).ne'; have htb : t + b ≠ 0 := by linarith
  have h := cumInact_eq_on_Ici (fun s ↦ A * b / (rho - 1) * (s / (s + b)))
    (continuousOn_genGompertzInact A b rho hb hr) (by simp) (fun s (hs : 0 ≤ s) ↦ by
      have hsb : s + b ≠ 0 := by linarith
      have hd : HasDerivAt (fun τ ↦ τ / (τ + b)) (b / (s + b) ^ 2) s :=
        ((hasDerivAt_id' s).div ((hasDerivAt_id' s).add_const b) hsb).congr_deriv
          (by field_simp; ring)
      exact (hd.const_mul (A * b / (rho - 1))).hasDerivWithinAt.congr_deriv
        (by rw [genGompertzInact_apply]; field_simp)) ht
  rw [h]; field_simp

private lemma cumInact_genGompertz_pos {A b rho : ℝ} (hA : 0 < A) (hb : 0 < b) (hr : 1 < rho)
    {t : ℝ} (ht : 0 < t) : 0 < cumInact (genGompertzInact A b rho) t := by
  rw [cumInact_genGompertz hb hr ht.le]
  exact div_pos (mul_pos (mul_pos hA hb) ht) (mul_pos (sub_pos.mpr hr) (by linarith))

private lemma genGompertz_mul_cumInact {A b rho : ℝ} (hb : 0 < b) (hr : 1 < rho) {t : ℝ}
    (ht : 0 ≤ t) : (rho - 1) * cumInact (genGompertzInact A b rho) t = A * b * t / (t + b) := by
  rw [cumInact_genGompertz hb hr ht]; have := (sub_pos.mpr hr).ne'; field_simp

/-- Sharp `m_X > m_Y` threshold in generalized Gompertz (fixing Table 3 L1165). -/
noncomputable def genGompertzMeanDiffTime (A b rho : ℝ) : ℝ :=
  b * Real.log (1 / (2 - rho)) / (A * b - Real.log (1 / (2 - rho)))
@[simp, grind =] theorem genGompertzMeanDiffTime_apply (A b rho : ℝ) :
    genGompertzMeanDiffTime A b rho =
      b * Real.log (1 / (2 - rho)) / (A * b - Real.log (1 / (2 - rho))) := by rfl

/-- Sharp underdispersion threshold in generalized Gompertz (fixing Table 3 L1179–L1180). -/
noncomputable def genGompertzUnderdispTime (A b rho : ℝ) : ℝ :=
  b * Real.log (2 * rho / (rho + 1)) / (A * b - Real.log (2 * rho / (rho + 1)))
@[simp, grind =] theorem genGompertzUnderdispTime_apply (A b rho : ℝ) :
    genGompertzUnderdispTime A b rho =
      b * Real.log (2 * rho / (rho + 1)) / (A * b - Real.log (2 * rho / (rho + 1))) := by rfl

/-- Table 6 (L1327): exact variance limit `𝒱_{2,1}(x; j)`. -/
noncomputable def genGompertzV21 (A x rho : ℝ) (j : ℕ) : ℝ := (j : ℝ) * (Real.exp (2 * (A * x)) *
  (rho + 1) - rho * (rho + 1) + Real.exp (A * x) * (-1 - 4 * A * x * rho + rho ^ 2)) /
  (rho - 1) ^ 3
theorem genGompertzV21_def (A x rho : ℝ) : genGompertzV21 A x rho = fun j : ℕ ↦ (j : ℝ) *
    (Real.exp (2 * (A * x)) * (rho + 1) - rho * (rho + 1) +
      Real.exp (A * x) * (-1 - 4 * A * x * rho + rho ^ 2)) / (rho - 1) ^ 3 := by rfl
@[simp, grind =] theorem genGompertzV21_apply (A x rho : ℝ) (j : ℕ) : genGompertzV21 A x rho j =
    (j : ℝ) * (Real.exp (2 * (A * x)) * (rho + 1) - rho * (rho + 1) +
      Real.exp (A * x) * (-1 - 4 * A * x * rho + rho ^ 2)) / (rho - 1) ^ 3 := by rfl

/-- Sharp Table 6 covariance limit `𝒞_{2,1}(j)` (`t → +∞`, fixing L1338). -/
noncomputable def genGompertzC21 (A b rho : ℝ) (j : ℕ) : ℝ := (j : ℝ) * Real.exp (A * b) *
  ((rho + 1) * Real.exp (A * b) - 1 - rho * (1 + 2 * A * b)) / (rho - 1) ^ 2
theorem genGompertzC21_def (A b rho : ℝ) : genGompertzC21 A b rho = fun j : ℕ ↦ (j : ℝ) *
    Real.exp (A * b) * ((rho + 1) * Real.exp (A * b) - 1 - rho * (1 + 2 * A * b)) /
      (rho - 1) ^ 2 := by rfl
@[simp, grind =] theorem genGompertzC21_apply (A b rho : ℝ) (j : ℕ) : genGompertzC21 A b rho j =
    (j : ℝ) * Real.exp (A * b) * ((rho + 1) * Real.exp (A * b) - 1 - rho * (1 + 2 * A * b)) /
      (rho - 1) ^ 2 := by rfl

/-- Table 6 (L1339): exact covariance limit `C_{2,2}(t; j)` (`b → +∞`). -/
noncomputable def genGompertzC22 (A t rho : ℝ) (j : ℕ) : ℝ := (j : ℝ) * Real.exp (A * t) *
  (-1 + Real.exp (A * t) * (rho + 1) - rho * (1 + 2 * A * t)) / (rho - 1) ^ 2
theorem genGompertzC22_def (A t rho : ℝ) : genGompertzC22 A t rho = fun j : ℕ ↦ (j : ℝ) *
    Real.exp (A * t) * (-1 + Real.exp (A * t) * (rho + 1) - rho * (1 + 2 * A * t)) /
      (rho - 1) ^ 2 := by rfl
@[simp, grind =] theorem genGompertzC22_apply (A t rho : ℝ) (j : ℕ) : genGompertzC22 A t rho j =
    (j : ℝ) * Real.exp (A * t) * (-1 + Real.exp (A * t) * (rho + 1) - rho * (1 + 2 * A * t)) /
      (rho - 1) ^ 2 := by rfl

/-- Table 6 (L1348): exact correlation index limit `ℛ_{2,1}(x; j)`. -/
noncomputable def genGompertzR21 (A x rho : ℝ) (j : ℕ) : ℝ :=
  (-2 * A * x * rho + (Real.exp (A * x) - 1) * (1 + (j : ℝ) * (rho - 1) + rho)) /
    ((j : ℝ) * (rho - 1) * (Real.exp (A * x) - 1))
theorem genGompertzR21_def (A x rho : ℝ) : genGompertzR21 A x rho = fun j : ℕ ↦
    (-2 * A * x * rho + (Real.exp (A * x) - 1) * (1 + (j : ℝ) * (rho - 1) + rho)) /
      ((j : ℝ) * (rho - 1) * (Real.exp (A * x) - 1)) := by rfl
@[simp, grind =] theorem genGompertzR21_apply (A x rho : ℝ) (j : ℕ) : genGompertzR21 A x rho j =
    (-2 * A * x * rho + (Real.exp (A * x) - 1) * (1 + (j : ℝ) * (rho - 1) + rho)) /
      ((j : ℝ) * (rho - 1) * (Real.exp (A * x) - 1)) := by rfl

private lemma genGompertz_lt_iff {A b L t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hgt : L < A * b) :
    A * b * t / (t + b) < L ↔ t < b * L / (A * b - L) := by
  rw [div_lt_iff₀ (by linarith : 0 < t + b), lt_div_iff₀ (sub_pos.mpr hgt)]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

section GenGompertzMoments

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X Y : ℝ → Ω → ℕ)

/-- Table 3 (L1165): generalized Gompertz conditional mean `m_X(t; j)`. -/
theorem meanX_genGompertz {A b rho : ℝ} (hA : 0 < A) (hb : 0 < b) (hr : 1 < rho) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * genGompertzInact A b rho s)
      (genGompertzInact A b rho) j] {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = (j : ℝ) * Real.exp (A * b * (1 - b / (t + b))) := by
  obtain ⟨hc, hnn⟩ := genGompertz_hyp hA hb hr; have htb : t + b ≠ 0 := by linarith
  rw [meanX_prop P X Y (rho := rho) (by linarith) hc hnn j ht, genGompertz_mul_cumInact hb hr ht]
  congr 2; field_simp; ring

/-- Generalized Gompertz conditional variance `Var_X(t; j)` for `t ≥ 0`. -/
theorem varX_genGompertz {A b rho : ℝ} (hA : 0 < A) (hb : 0 < b) (hr : 1 < rho) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * genGompertzInact A b rho s)
      (genGompertzInact A b rho) j] {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = (j : ℝ) * (rho + 1) / (rho - 1) * Real.exp (A * b * t / (t + b)) *
      (Real.exp (A * b * t / (t + b)) - 1) := by
  obtain ⟨hc, hnn⟩ := genGompertz_hyp hA hb hr
  rw [varX_prop P X Y (rho := rho) (by linarith) hc hnn j ht, ite_rho_ne hr.ne',
    genGompertz_mul_cumInact hb hr ht]

/-- Table 3 (L1179): generalized Gompertz Fano factor `D_X(t; j)`. -/
theorem fanoX_genGompertz {A b rho : ℝ} (hA : 0 < A) (hb : 0 < b) (hr : 1 < rho) {j : ℕ}
    (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * genGompertzInact A b rho s)
      (genGompertzInact A b rho) j] {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t = (rho + 1) / (rho - 1) * (Real.exp (A * b * t / (t + b)) - 1) := by
  obtain ⟨hc, hnn⟩ := genGompertz_hyp hA hb hr
  rw [fanoX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    genGompertz_mul_cumInact hb hr ht]

/-- Sharp generalized Gompertz coefficient of variation `σ_X(t; j)` (fixing Table 3 L1181). -/
theorem cvX_genGompertz {A b rho : ℝ} (hA : 0 < A) (hb : 0 < b) (hr : 1 < rho) {j : ℕ}
    (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * genGompertzInact A b rho s)
      (genGompertzInact A b rho) j] {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t = Real.sqrt ((rho + 1) / ((j : ℝ) * (rho - 1)) *
      (1 - Real.exp (-(A * b * t / (t + b))))) := by
  obtain ⟨hc, hnn⟩ := genGompertz_hyp hA hb hr
  rw [cvX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    genGompertz_mul_cumInact hb hr ht]

/-- Sharp `m_X > m_Y` characterization in generalized Gompertz (fixing Table 3 L1165). -/
theorem meanX_gt_meanY_genGompertz {A b rho : ℝ} (hA : 0 < A) (hb : 0 < b) (hr : 1 < rho)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * genGompertzInact A b rho s) (genGompertzInact A b rho) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t > meanY P Y t ↔ 2 ≤ rho ∨ (rho < 2 ∧ (A * b ≤ Real.log (1 / (2 - rho)) ∨
        t < genGompertzMeanDiffTime A b rho)) := by
  obtain ⟨hc, hnn⟩ := genGompertz_hyp hA hb hr
  by_cases h2 : 2 ≤ rho
  · exact iff_of_true (meanY_lt_meanX_prop P X Y (rho := rho) h2 hc hnn hj ht) (Or.inl h2)
  · have hlt2 : rho < 2 := lt_of_not_ge h2
    rw [meanX_gt_meanY_iff_prop P X Y (rho := rho) (by linarith) hlt2 hc hnn hj ht,
      ite_rho_ne hr.ne', lt_div_iff₀ (sub_pos.mpr hr), mul_comm _ (rho - 1),
      genGompertz_mul_cumInact hb hr ht]
    by_cases hle : A * b ≤ Real.log (1 / (2 - rho))
    · exact iff_of_true (lt_of_lt_of_le ((div_lt_iff₀ (by linarith)).mpr
        (by nlinarith [mul_pos hA hb])) hle) (Or.inr ⟨hlt2, Or.inl hle⟩)
    · rw [genGompertzMeanDiffTime_apply, genGompertz_lt_iff hb ht (lt_of_not_ge hle)]
      exact ⟨fun h ↦ Or.inr ⟨hlt2, Or.inr h⟩, fun h ↦ by
        rcases h with h | ⟨_, h | h⟩ <;> [exact absurd h h2; exact absurd h hle; exact h]⟩

/-- Sharp underdispersion in generalized Gompertz (fixing Table 3 L1179–L1180). -/
theorem isUnderdispersed_X_genGompertz {A b rho : ℝ} (hA : 0 < A) (hb : 0 < b) (hr : 1 < rho)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * genGompertzInact A b rho s) (genGompertzInact A b rho) j]
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsUnderdispersed (fun ω ↦ (X t ω : ℝ)) P ↔
      A * b ≤ Real.log (2 * rho / (rho + 1)) ∨ t < genGompertzUnderdispTime A b rho := by
  obtain ⟨hc, hnn⟩ := genGompertz_hyp hA hb hr
  rw [isUnderdispersed_X_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    lt_div_iff₀ (sub_pos.mpr hr), mul_comm _ (rho - 1), genGompertz_mul_cumInact hb hr ht]
  by_cases hle : A * b ≤ Real.log (2 * rho / (rho + 1))
  · exact iff_of_true (lt_of_lt_of_le ((div_lt_iff₀ (by linarith)).mpr
      (by nlinarith [mul_pos hA hb])) hle) (Or.inl hle)
  · rw [genGompertzUnderdispTime_apply, genGompertz_lt_iff hb ht (lt_of_not_ge hle)]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd h' hle) id⟩

end GenGompertzMoments

section GenGompertzLimits
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tendsto_div_add_atTop (c : ℝ) : Tendsto (fun x : ℝ ↦ x / (x + c)) atTop (𝓝 1) := by
  have hden : Tendsto (fun x : ℝ ↦ 1 + c / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
  refine (tendsto_lim_eq (hden.inv₀ one_ne_zero) inv_one).congr'
    ((eventually_gt_atTop (max 0 (-c))).mono fun x hx ↦ ?_)
  have := (lt_of_le_of_lt (le_max_left _ _) hx).ne'
  have : x + c ≠ 0 := by linarith [le_max_right (0 : ℝ) (-c)]
  field_simp

/-- Table 5 (L1290) and Table 6 (`𝒱_{2,1}`, repaired `𝒞_{2,1}`, `ℛ_{2,1}`): `t → +∞`. -/
theorem tendsto_genGompertz_atTop_t (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {A b rho : ℝ} (hA : 0 < A) (hb : 0 < b) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    [hp : IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * genGompertzInact A b rho s)
      (genGompertzInact A b rho) j] :
    Tendsto (meanX P X) atTop (𝓝 ((j : ℝ) * Real.exp (A * b))) ∧
    Tendsto (meanY P Y) atTop (𝓝 ((j : ℝ) * (Real.exp (A * b) - 1) / (rho - 1))) ∧
    Tendsto (varX P X) atTop
      (𝓝 ((j : ℝ) * (rho + 1) * Real.exp (A * b) * (Real.exp (A * b) - 1) / (rho - 1))) ∧
    Tendsto (varY P Y) atTop (𝓝 (genGompertzV21 A b rho j)) ∧
    Tendsto (covXY P X Y) atTop (𝓝 (genGompertzC21 A b rho j)) ∧
    Tendsto (corrIndex P X Y) atTop (𝓝 (genGompertzR21 A b rho j)) := by
  have hr1 : 0 < rho - 1 := sub_pos.mpr hr
  have hM : Tendsto (cumInact (genGompertzInact A b rho)) atTop (𝓝 (A * b / (rho - 1))) :=
    (tendsto_lim_eq ((tendsto_div_add_atTop b).const_mul (A * b / (rho - 1))) (mul_one _)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
        rw [cumInact_genGompertz hb hr ht]; have := hr1.ne'; field_simp)
  have h := tendsto_prop_of_cumInact_pos (fun _ ↦ P) (fun _ ↦ X) (fun _ ↦ Y)
    (fun _ ↦ genGompertzInact A b rho) id hr (div_pos (mul_pos hA hb) hr1) hj
    ((eventually_ge_atTop 0).mono fun _ ht ↦ ⟨continuousOn_genGompertzInact A b rho hb hr,
      fun s _ ↦ genGompertzInact_nonneg hA hr s, ht, hp⟩) hM
  rw [mul_div_cancel₀ _ hr1.ne'] at h
  exact ⟨h.1, h.2.1, h.2.2.1, tendsto_lim_eq h.2.2.2.1 (by rw [genGompertzV21_apply]; ring),
    tendsto_lim_eq h.2.2.2.2.1 (by rw [genGompertzC21_apply]; ring),
    tendsto_lim_eq h.2.2.2.2.2 (by rw [genGompertzR21_apply]; ring)⟩

/-- Table 5 (L1292): generalized Gompertz parameter limit `A → +∞` for fixed `t > 0`. -/
theorem tendsto_genGompertz_atTop_A (P : ℝ → Measure Ω) [∀ A, IsProbabilityMeasure (P A)]
    (X Y : ℝ → ℝ → Ω → ℕ) {b rho : ℝ} (hb : 0 < b) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t) (hproc : ∀ A > 0, IsTwoDimBirthDeathProcess (P A) (X A) (Y A)
      (fun s ↦ rho * genGompertzInact A b rho s) (genGompertzInact A b rho) j) :
    Tendsto (fun A ↦ meanX (P A) (X A) t) atTop atTop ∧
    Tendsto (fun A ↦ meanY (P A) (Y A) t) atTop atTop ∧
    Tendsto (fun A ↦ varX (P A) (X A) t) atTop atTop ∧
    Tendsto (fun A ↦ varY (P A) (Y A) t) atTop atTop ∧
    Tendsto (fun A ↦ covXY (P A) (X A) (Y A) t) atTop atTop ∧
    Tendsto (fun A ↦ corrIndex (P A) (X A) (Y A) t) atTop
      (𝓝 ((1 + (j : ℝ) * (rho - 1) + rho) / ((j : ℝ) * (rho - 1)))) :=
  tendsto_prop_of_cumInact_atTop P X Y (fun A ↦ genGompertzInact A b rho) (fun _ ↦ t) hr hj
    ((eventually_gt_atTop 0).mono fun _ hA ↦ ⟨continuousOn_genGompertzInact _ b rho hb hr,
      fun s _ ↦ genGompertzInact_nonneg hA hr s, ht.le, hproc _ hA⟩)
    ((tendsto_id.atTop_mul_const (div_pos (mul_pos hb ht)
      (mul_pos (sub_pos.mpr hr) (by linarith : 0 < t + b)))).congr fun _ ↦ by
      dsimp only [id_eq]; rw [cumInact_genGompertz hb hr ht.le]; ring)

/-- Table 5 (L1293): generalized Gompertz parameter limit `A → 0⁺` for fixed `t > 0`. -/
theorem tendsto_genGompertz_nhdsGT_zero_A (P : ℝ → Measure Ω) [∀ A, IsProbabilityMeasure (P A)]
    (X Y : ℝ → ℝ → Ω → ℕ) {b rho : ℝ} (hb : 0 < b) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t) (hproc : ∀ A > 0, IsTwoDimBirthDeathProcess (P A) (X A) (Y A)
      (fun s ↦ rho * genGompertzInact A b rho s) (genGompertzInact A b rho) j) :
    Tendsto (fun A ↦ meanX (P A) (X A) t) (𝓝[>] 0) (𝓝 (j : ℝ)) ∧
    Tendsto (fun A ↦ meanY (P A) (Y A) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun A ↦ varX (P A) (X A) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun A ↦ varY (P A) (Y A) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun A ↦ covXY (P A) (X A) (Y A) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun A ↦ corrIndex (P A) (X A) (Y A) t) (𝓝[>] 0) (𝓝 (((j : ℝ) - 1) / (j : ℝ))) :=
  tendsto_prop_of_cumInact_zero P X Y (fun A ↦ genGompertzInact A b rho) (fun _ ↦ t) hr hj
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hA ↦
      ⟨continuousOn_genGompertzInact _ b rho hb hr,
        fun s _ ↦ genGompertzInact_nonneg hA hr s, ht.le, hproc _ hA⟩)
    (tendsto_nhdsGT_zero_of_eq (by fun_prop : ContinuousAt
        (fun A : ℝ ↦ A * b * t / ((rho - 1) * (t + b))) 0) (by ring)
      (Filter.Eventually.of_forall fun _ ↦ cumInact_genGompertz hb hr ht.le)
      fun _ hA ↦ cumInact_genGompertz_pos hA hb hr ht)

/-- Table 5 (L1294) and Table 6 (`𝒱_{2,1}`, `C_{2,2}`, `ℛ_{2,1}`): `b → +∞` (`t > 0`). -/
theorem tendsto_genGompertz_atTop_b (P : ℝ → Measure Ω) [∀ b, IsProbabilityMeasure (P b)]
    (X Y : ℝ → ℝ → Ω → ℕ) {A rho : ℝ} (hA : 0 < A) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t) (hproc : ∀ b > 0, IsTwoDimBirthDeathProcess (P b) (X b) (Y b)
      (fun s ↦ rho * genGompertzInact A b rho s) (genGompertzInact A b rho) j) :
    Tendsto (fun b ↦ meanX (P b) (X b) t) atTop (𝓝 ((j : ℝ) * Real.exp (A * t))) ∧
    Tendsto (fun b ↦ meanY (P b) (Y b) t) atTop
      (𝓝 ((j : ℝ) * (Real.exp (A * t) - 1) / (rho - 1))) ∧
    Tendsto (fun b ↦ varX (P b) (X b) t) atTop
      (𝓝 ((j : ℝ) * (rho + 1) * Real.exp (A * t) * (Real.exp (A * t) - 1) / (rho - 1))) ∧
    Tendsto (fun b ↦ varY (P b) (Y b) t) atTop (𝓝 (genGompertzV21 A t rho j)) ∧
    Tendsto (fun b ↦ covXY (P b) (X b) (Y b) t) atTop (𝓝 (genGompertzC22 A t rho j)) ∧
    Tendsto (fun b ↦ corrIndex (P b) (X b) (Y b) t) atTop (𝓝 (genGompertzR21 A t rho j)) := by
  have hr1 : 0 < rho - 1 := sub_pos.mpr hr
  have hM : Tendsto (fun b ↦ cumInact (genGompertzInact A b rho) t) atTop
      (𝓝 (A * t / (rho - 1))) :=
    (tendsto_lim_eq ((tendsto_div_add_atTop t).const_mul (A * t / (rho - 1))) (mul_one _)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hb ↦ by
        dsimp only; rw [cumInact_genGompertz hb hr ht.le]; have := hr1.ne'; field_simp; ring)
  have h := tendsto_prop_of_cumInact_pos P X Y (fun b ↦ genGompertzInact A b rho) (fun _ ↦ t)
    hr (div_pos (mul_pos hA ht) hr1) hj ((eventually_gt_atTop 0).mono fun _ hb ↦
      ⟨continuousOn_genGompertzInact A _ rho hb hr,
        fun s _ ↦ genGompertzInact_nonneg hA hr s, ht.le, hproc _ hb⟩) hM
  rw [mul_div_cancel₀ _ hr1.ne'] at h
  exact ⟨h.1, h.2.1, h.2.2.1, tendsto_lim_eq h.2.2.2.1 (by rw [genGompertzV21_apply]; ring),
    tendsto_lim_eq h.2.2.2.2.1 (by rw [genGompertzC22_apply]; ring),
    tendsto_lim_eq h.2.2.2.2.2 (by rw [genGompertzR21_apply]; ring)⟩

/-- Table 5 (L1295): generalized Gompertz parameter limit `b → 0⁺` for fixed `t > 0`. -/
theorem tendsto_genGompertz_nhdsGT_zero_b (P : ℝ → Measure Ω) [∀ b, IsProbabilityMeasure (P b)]
    (X Y : ℝ → ℝ → Ω → ℕ) {A rho : ℝ} (hA : 0 < A) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t) (hproc : ∀ b > 0, IsTwoDimBirthDeathProcess (P b) (X b) (Y b)
      (fun s ↦ rho * genGompertzInact A b rho s) (genGompertzInact A b rho) j) :
    Tendsto (fun b ↦ meanX (P b) (X b) t) (𝓝[>] 0) (𝓝 (j : ℝ)) ∧
    Tendsto (fun b ↦ meanY (P b) (Y b) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun b ↦ varX (P b) (X b) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun b ↦ varY (P b) (Y b) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun b ↦ covXY (P b) (X b) (Y b) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun b ↦ corrIndex (P b) (X b) (Y b) t) (𝓝[>] 0) (𝓝 (((j : ℝ) - 1) / (j : ℝ))) :=
  tendsto_prop_of_cumInact_zero P X Y (fun b ↦ genGompertzInact A b rho) (fun _ ↦ t) hr hj
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hb ↦
      ⟨continuousOn_genGompertzInact A _ rho hb hr,
        fun s _ ↦ genGompertzInact_nonneg hA hr s, ht.le, hproc _ hb⟩)
    (tendsto_nhdsGT_zero_of_eq ((continuousAt_const.mul continuousAt_id |>.mul
      continuousAt_const).div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      (mul_ne_zero (sub_pos.mpr hr).ne' (by linarith)) :
      ContinuousAt (fun b : ℝ ↦ A * b * t / ((rho - 1) * (t + b))) 0) (by simp)
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hb ↦ cumInact_genGompertz hb hr ht.le)
      fun _ hb ↦ cumInact_genGompertz_pos hA hb hr ht)
end GenGompertzLimits

section GenGompertzErrata

/-- **Table 3 L1181 generalized Gompertz erratum counterexample (`σ_X`)**. -/
theorem erratum_genGompertz_cvX_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * genGompertzInact 1 1 2 s) (genGompertzInact 1 1 2) 2),
      0 < cvX P canonicalSpreaders 1 ∧
      (2 : ℝ) * (2 + 1) / (2 - 1) * (1 - Real.exp (1 * 1 * 1 / (1 + 1))) < 0 ∧
      cvX P canonicalSpreaders 1 ≠ Real.sqrt ((2 : ℝ) * (2 + 1) / (2 - 1) *
        (1 - Real.exp (1 * 1 * 1 / (1 + 1)))) := by
  refine exists_canonical_prop (by norm_num) (continuousOn_genGompertzInact 1 1 2 one_pos
    (by norm_num)) (fun s _ ↦ genGompertzInact_nonneg one_pos (by norm_num) s) 2 fun P _ _ ↦ ?_
  have hcv : cvX P canonicalSpreaders 1 = Real.sqrt (3 / 2 * (1 - Real.exp (-(1 / 2)))) := by
    rw [cvX_genGompertz P canonicalSpreaders canonicalInactives (A := 1) (b := 1) (rho := 2)
      (j := 2) one_pos one_pos (by norm_num) (by omega) zero_le_one]; norm_num
  have hpos : 0 < cvX P canonicalSpreaders 1 := hcv ▸ Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))))
  have hneg : (2 : ℝ) * (2 + 1) / (2 - 1) * (1 - Real.exp (1 * 1 * 1 / (1 + 1))) < 0 := by
    nlinarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 * 1 * 1 / (1 + 1))]
  exact ⟨hpos, hneg, by rw [Real.sqrt_eq_zero_of_nonpos hneg.le]; exact hpos.ne'⟩

/-- **Table 3 L1165 generalized Gompertz erratum counterexample (`m_X > m_Y`)**. -/
theorem erratum_genGompertz_mean_comparison_counterexample :
    (∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
        (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
          (fun s ↦ (2 : ℝ) * genGompertzInact 1 1 2 s) (genGompertzInact 1 1 2) 1),
      ¬ ((2 : ℝ) < 2) ∧ meanX P canonicalSpreaders 0 > meanY P canonicalInactives 0 ∧
      meanX P canonicalSpreaders 1 > meanY P canonicalInactives 1) ∧
    (∃ (Q : Measure CanonicalSpace) (_ : IsProbabilityMeasure Q)
        (_ : IsTwoDimBirthDeathProcess Q canonicalSpreaders canonicalInactives
          (fun s ↦ (3 / 2 : ℝ) * genGompertzInact 1 1 (3 / 2) s)
          (genGompertzInact 1 1 (3 / 2)) 1),
      0 < genGompertzMeanDiffTime 1 1 (3 / 2) ∧
      meanX Q canonicalSpreaders 0 > meanY Q canonicalInactives 0 ∧
      genGompertzMeanDiffTime 1 1 (3 / 2) < 3 ∧
      ¬ (meanX Q canonicalSpreaders 3 > meanY Q canonicalInactives 3)) := by
  refine ⟨exists_canonical_prop (by norm_num) (continuousOn_genGompertzInact 1 1 2 one_pos
      (by norm_num)) (fun s _ ↦ genGompertzInact_nonneg one_pos (by norm_num) s) 1 fun P _ _ ↦
      ⟨lt_irrefl _, (meanX_gt_meanY_genGompertz P canonicalSpreaders canonicalInactives one_pos
        one_pos (by norm_num) le_rfl le_rfl).mpr (Or.inl le_rfl), (meanX_gt_meanY_genGompertz P
        canonicalSpreaders canonicalInactives one_pos one_pos (by norm_num) le_rfl
        zero_le_one).mpr (Or.inl le_rfl)⟩,
    exists_canonical_prop (by norm_num) (continuousOn_genGompertzInact 1 1 (3 / 2) one_pos
      (by norm_num)) (fun s _ ↦ genGompertzInact_nonneg one_pos (by norm_num) s) 1 fun Q _ _ ↦ ?_⟩
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2); have hlog2_lt := Real.log_two_lt_d9
  have h2 : (1 : ℝ) / (2 - (3 / 2 : ℝ)) = 2 := by norm_num
  have ht_pos : 0 < genGompertzMeanDiffTime 1 1 (3 / 2) := by
    rw [genGompertzMeanDiffTime_apply, h2]; exact div_pos (by linarith) (by linarith)
  have ht_lt : genGompertzMeanDiffTime 1 1 (3 / 2) < 3 := by
    rw [genGompertzMeanDiffTime_apply, h2, div_lt_iff₀ (by linarith)]; linarith
  have hm := fun {t : ℝ} (ht : 0 ≤ t) ↦ meanX_gt_meanY_genGompertz Q canonicalSpreaders
    canonicalInactives (A := 1) (b := 1) (rho := 3 / 2) one_pos one_pos (by norm_num) le_rfl ht
  refine ⟨ht_pos, (hm le_rfl).mpr (Or.inr ⟨by norm_num, Or.inr ht_pos⟩), ht_lt, fun h ↦ ?_⟩
  rcases (hm (by norm_num)).mp h with _ | ⟨_, hle | _⟩ <;>
    [linarith; (rw [h2] at hle; linarith); linarith]

/-- **Table 3 L1179–L1180 generalized Gompertz erratum counterexample (underdispersion)**. -/
theorem erratum_genGompertz_underdispersion_counterexample :
    (∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
        (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
          (fun s ↦ (2 : ℝ) * genGompertzInact (1 / 5) 1 2 s)
          (genGompertzInact (1 / 5) 1 2) 1),
      (1 / 5 : ℝ) * 1 - Real.log (2 * 2 / (2 + 1)) < 0 ∧
      1 * Real.log (2 * 2 / (2 + 1)) / (Real.log (2 * 2 / (2 + 1)) - 1 / 5 * 1) < 10 ∧
      ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders 10 ω : ℝ)) P) ∧
    (∃ (Q : Measure CanonicalSpace) (_ : IsProbabilityMeasure Q)
        (_ : IsTwoDimBirthDeathProcess Q canonicalSpreaders canonicalInactives
          (fun s ↦ (2 : ℝ) * genGompertzInact 1 1 2 s) (genGompertzInact 1 1 2) 1),
      0 ≤ (1 : ℝ) * 1 - Real.log (2 * 2 / (2 + 1)) ∧
      0 < genGompertzUnderdispTime 1 1 2 ∧ genGompertzUnderdispTime 1 1 2 < 1 ∧
      ¬ ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders 1 ω : ℝ)) Q ∧
      ¬ ProbabilityTheory.IsUnderdispersed
        (fun ω ↦ (canonicalSpreaders (genGompertzUnderdispTime 1 1 2) ω : ℝ)) Q) := by
  have hlog_ge : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have hlog_le : Real.log (4 / 3) ≤ 1 / 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have h43 : (2 : ℝ) * 2 / (2 + 1) = 4 / 3 := by norm_num
  refine ⟨exists_canonical_prop (by norm_num) (continuousOn_genGompertzInact (1 / 5) 1 2 one_pos
      (by norm_num)) (fun s _ ↦ genGompertzInact_nonneg (by norm_num) (by norm_num) s)
      1 fun P _ _ ↦ ⟨by rw [h43]; linarith, (div_lt_iff₀ (by rw [h43]; linarith)).mpr
        (by rw [h43]; linarith), (isUnderdispersed_X_genGompertz P canonicalSpreaders
        canonicalInactives (A := 1 / 5) (b := 1) (rho := 2) (by norm_num) one_pos (by norm_num)
        le_rfl (by norm_num)).mpr (Or.inl (by rw [h43]; linarith))⟩,
    exists_canonical_prop (by norm_num) (continuousOn_genGompertzInact 1 1 2 one_pos (by norm_num))
      (fun s _ ↦ genGompertzInact_nonneg one_pos (by norm_num) s) 1 fun Q _ _ ↦ ?_⟩
  have ht_pos : 0 < genGompertzUnderdispTime 1 1 2 := by
    rw [genGompertzUnderdispTime_apply, h43]; exact div_pos (by linarith) (by linarith)
  have ht_lt : genGompertzUnderdispTime 1 1 2 < 1 := by
    rw [genGompertzUnderdispTime_apply, h43, div_lt_iff₀ (by linarith)]; linarith
  have hu := fun {t : ℝ} (ht : 0 ≤ t) ↦ isUnderdispersed_X_genGompertz Q canonicalSpreaders
    canonicalInactives (A := 1) (b := 1) (rho := 2) one_pos one_pos (by norm_num) le_rfl ht
  rw [h43]; refine ⟨by linarith, ht_pos, ht_lt, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (hu zero_le_one).mp h with hle | _ <;> [rw [h43] at hle; skip] <;> linarith
  · rcases (hu ht_pos.le).mp h with hle | _ <;> [rw [h43] at hle; skip] <;> linarith

/-- **Table 6 (L1338) generalized Gompertz erratum counterexample (`𝒞_{2,1}`)**: refutes `2^{Ab}`
and spurious `2j`. -/
theorem erratum_genGompertz_C21_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * genGompertzInact 1 1 2 s) (genGompertzInact 1 1 2) 1),
      Tendsto (covXY P canonicalSpreaders canonicalInactives) atTop
        (𝓝 (genGompertzC21 1 1 2 1)) ∧
      ¬ Tendsto (covXY P canonicalSpreaders canonicalInactives) atTop
        (𝓝 ((1 : ℝ) * Real.exp (1 * 1) * (-1 + 2 * 1 - (1 + 2 * 1 * 1 + 2 * 1) * 2 +
          (2 : ℝ) ^ (1 * 1 : ℝ) * (1 + 2 * 1 * (2 - 1) + 2)) / (2 - 1 : ℝ) ^ 2)) := by
  refine exists_canonical_prop (by norm_num) (continuousOn_genGompertzInact 1 1 2 one_pos
    (by norm_num)) (fun s _ ↦ genGompertzInact_nonneg one_pos (by norm_num) s) 1 fun P _ _ ↦ ?_
  have hlim := (tendsto_genGompertz_atTop_t P canonicalSpreaders canonicalInactives (A := 1)
    (b := 1) (rho := 2) one_pos one_pos (by norm_num) le_rfl).2.2.2.2.1
  refine ⟨hlim, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim hbad
  simp only [genGompertzC21_apply, Nat.cast_one] at heq; norm_num at heq
  nlinarith [Real.exp_one_gt_d9]
end GenGompertzErrata

end GenGompertzCase

end Papers.arxiv_2405_06123
