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
public import Papers.arxiv_2405_06123.SpecialCasesYMitscherlich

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
# Special Cases for `m_X(t; j)`: Logistic & Extended Logistic (`arXiv:2405.06123v1`)

Formalizes Section 7 Case (iii) (Classical Logistic) and Case (iv) (Extended Logistic) of
Di Crescenzo and Paraggio (`arXiv:2405.06123v1`), the corresponding entries of Tables 3, 5, and 6
(`\label{tab:Tabella7}`, `\label{tab:Tabella8}`, `\label{tab:Tabella10}`), and canonical
`canonicalMeasure` errata counterexamples and sharp repairs under standard Lean axioms.

## Source correspondence
* `Paper-MMAS-arXiv.tex`, Section 7 (`\label{Sec:special-cases}`):
  - Case (iii) Logistic (L1137, L1166, L1183, L1201, L1296–L1299, L1328, L1340–L1341, L1349–L1350):
    repairs Table 3 L1166 (`m_X > m_Y`), L1183 (underdispersion), L1201/L1296/L1298/L1299 (`Var_Y`
    limits), Table 6 L1328 (`𝒱_{3,1}`), and L1349 (`ℛ_{3,1}`).
  - Case (iv) Extended Logistic (L1138, L1150–L1156, L1167, L1185, L1300–L1303, L1329–L1330):
    repairs L1155 (`M^{(el)}(t)` numerator sign) and Table 5 L1303 (`-1 < ε < 1` guard).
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
  exact ⟨P, hp, fun a ha ↦ @bd_of_eq CanonicalSpace _ (mk a ha) (P a) inferInstance (hp a)
    (by dsimp [P]; split_ifs; rfl) canonicalSpreaders canonicalInactives
    (fun s ↦ rho * mu a s) (mu a) j inferInstance⟩

private lemma cumInact_eq_on_Ici {mu : ℝ → ℝ} (F : ℝ → ℝ) (hmu : ContinuousOn mu (Set.Ici 0))
    (hF0 : F 0 = 0) (hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt F (mu s) (Set.Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) : cumInact mu t = F t := by
  have h0 := eq_on_Ici_of_hasDerivWithinAt_zero (fun s hs ↦
    ((hasDerivWithinAt_cumInact hmu hs).fun_sub (hd s hs)).congr_deriv (sub_self _)) ht
  simp only [cumInact_zero, hF0, sub_zero] at h0; linarith

private lemma tendsto_lim_eq {ι α : Type*} {F : Filter ι} {f : ι → α} {a b : α}
    [TopologicalSpace α] (h : Tendsto f F (𝓝 a)) (hab : a = b) : Tendsto f F (𝓝 b) := hab ▸ h

private lemma tendsto_div_add_atTop (c : ℝ) : Tendsto (fun x : ℝ ↦ x / (x + c)) atTop (𝓝 1) := by
  have hden : Tendsto (fun x : ℝ ↦ 1 + c / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
  refine (tendsto_lim_eq (hden.inv₀ one_ne_zero) inv_one).congr'
    ((eventually_gt_atTop (max 0 (-c))).mono fun x hx ↦ ?_)
  have hx0 : x ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hx).ne'
  have hxc0 : x + c ≠ 0 := by linarith [le_max_right (0 : ℝ) (-c)]
  field_simp [hx0, hxc0]

private lemma tendsto_prop_atTop_of_cumInact_atTop {ι Ω : Type*} [MeasurableSpace Ω] {F : Filter ι}
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (X Y : ι → ℝ → Ω → ℕ)
    (mu : ι → ℝ → ℝ) (t_fn : ι → ℝ) {rho : ℝ} (hrho : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    (hev : ∀ᶠ i in F, ContinuousOn (mu i) (Set.Ici 0) ∧ (∀ s ≥ 0, 0 ≤ mu i s) ∧ 0 ≤ t_fn i ∧
      IsTwoDimBirthDeathProcess (P i) (X i) (Y i) (fun s ↦ rho * mu i s) (mu i) j)
    (hM : Tendsto (fun i ↦ cumInact (mu i) (t_fn i)) F atTop) :
    Tendsto (fun i ↦ meanX (P i) (X i) (t_fn i)) F atTop ∧
    Tendsto (fun i ↦ meanY (P i) (Y i) (t_fn i)) F atTop ∧
    Tendsto (fun i ↦ varX (P i) (X i) (t_fn i)) F atTop ∧
    Tendsto (fun i ↦ varY (P i) (Y i) (t_fn i)) F atTop := by
  have hr0 : 0 < rho := by linarith
  have hne := hrho.ne'; have hr1 : 0 < rho - 1 := by linarith
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  let L_fn := fun i ↦ (rho - 1) * cumInact (mu i) (t_fn i)
  have hL : Tendsto L_fn F atTop := hM.const_mul_atTop hr1
  have he_top := Real.tendsto_exp_atTop.comp hL
  have he2_top := Real.tendsto_exp_atTop.comp (hL.const_mul_atTop two_pos)
  have he_neg := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
  have he2_neg := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (hL.const_mul_atTop two_pos))
  have hme : Tendsto (fun i ↦ L_fn i * Real.exp (-(L_fn i))) F (𝓝 0) :=
    (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
      Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0)).comp hL
  have hvy_fac : Tendsto (fun i ↦ (rho + 1) + (rho ^ 2 - 1) * Real.exp (-(L_fn i)) -
      4 * rho * (L_fn i * Real.exp (-(L_fn i))) - rho * (rho + 1) * Real.exp (-(2 * L_fn i)))
      F (𝓝 (rho + 1)) := by
    simpa only [Function.comp_apply, mul_zero, add_zero, sub_zero] using
      (((tendsto_const_nhds.add (he_neg.const_mul (rho ^ 2 - 1))).sub
        (hme.const_mul (4 * rho))).sub (he2_neg.const_mul (rho * (rho + 1))))
  refine ⟨(he_top.const_mul_atTop hj_pos).congr' (hev.mono fun i ⟨hm, hnn, ht, _⟩ ↦
      (meanX_prop (P i) (X i) (Y i) hr0 hm hnn j ht).symm),
    ((he_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).const_mul_atTop
      (div_pos hj_pos hr1)).congr' (hev.mono fun i ⟨hm, hnn, ht, _⟩ ↦ by
        dsimp; rw [meanY_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne]; ring),
    (Tendsto.const_mul_atTop (div_pos (mul_pos hj_pos (by positivity : 0 < rho + 1)) hr1)
      (he_top.atTop_mul_atTop₀ (he_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))).congr'
      (hev.mono fun i ⟨hm, hnn, ht, _⟩ ↦ by
        dsimp; rw [varX_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne]; ring),
    (he2_top.atTop_mul_pos (div_pos (mul_pos (by positivity : 0 < rho + 1) hj_pos)
      (pow_pos hr1 3)) ((hvy_fac.mul_const (j : ℝ)).div_const ((rho - 1) ^ 3))).congr'
      (hev.mono fun i ⟨hm, hnn, ht, _⟩ ↦ by
        dsimp; rw [varY_prop (P i) (X i) (Y i) hr0 hm hnn j ht, ite_rho_ne hne]
        dsimp; simp_rw [Real.exp_neg, exp_two_mul_eq]
        have he0 := Real.exp_ne_zero (L_fn i); have hr3 := (pow_pos hr1 3).ne'
        field_simp [he0, hr3]; ring)⟩

private lemma logistic_exp_lt_iff {a b r t : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    a < b * Real.exp (-r * t) ↔ t < 1 / r * Real.log (b / a) := by
  have he : 0 < Real.exp (r * t) := Real.exp_pos _
  rw [show Real.exp (-r * t) = (Real.exp (r * t))⁻¹ by rw [← Real.exp_neg]; ring_nf,
    show 1 / r * Real.log (b / a) = Real.log (b / a) / r by ring,
    lt_div_iff₀' hr, Real.lt_log_iff_exp_lt (div_pos hb ha), lt_div_iff₀' ha,
    ← div_eq_mul_inv, lt_div_iff₀ he]

end SharedHelpers

/-! ### 1. Case (iii): Classical Logistic growth curve -/

section LogisticCase

/-- Per-capita inactivity intensity
`μ(t) = r (C - j) / ((ρ - 1) (j e^{r t} + C - j))` for the classical logistic model. -/
noncomputable def logisticInact (C r rho : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  r * (C - (j : ℝ)) / ((rho - 1) * ((j : ℝ) * Real.exp (r * t) + C - (j : ℝ)))
theorem logisticInact_def (C r rho : ℝ) (j : ℕ) : logisticInact C r rho j = fun t ↦
    r * (C - (j : ℝ)) / ((rho - 1) * ((j : ℝ) * Real.exp (r * t) + C - (j : ℝ))) := by rfl
@[simp, grind =] theorem logisticInact_apply (C r rho : ℝ) (j : ℕ) (t : ℝ) :
    logisticInact C r rho j t =
      r * (C - (j : ℝ)) / ((rho - 1) * ((j : ℝ) * Real.exp (r * t) + C - (j : ℝ))) := by rfl

private lemma logistic_denom_pos {C r : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (t : ℝ) :
    0 < (j : ℝ) * Real.exp (r * t) + C - (j : ℝ) := by
  have : 0 < (j : ℝ) * Real.exp (r * t) := mul_pos (by exact_mod_cast hj) (Real.exp_pos _)
  linarith

private lemma logistic_denom_alt_pos {C r : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (t : ℝ) :
    0 < (j : ℝ) + (C - (j : ℝ)) * Real.exp (-r * t) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have : 0 < (C - (j : ℝ)) * Real.exp (-r * t) := mul_pos (sub_pos.mpr hC) (Real.exp_pos _)
  linarith

theorem logisticInact_pos {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 0 < r)
    (hrho : 1 < rho) (t : ℝ) : 0 < logisticInact C r rho j t :=
  div_pos (mul_pos hr (sub_pos.mpr hC)) (mul_pos (sub_pos.mpr hrho) (logistic_denom_pos hj hC t))

theorem logisticInact_nonneg {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 0 < r)
    (hrho : 1 < rho) (t : ℝ) : 0 ≤ logisticInact C r rho j t :=
  (logisticInact_pos hj hC hr hrho t).le

theorem continuousOn_logisticInact {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hrho : 1 < rho) : ContinuousOn (logisticInact C r rho j) (Set.Ici 0) := by
  rw [logisticInact_def]
  have hden : Continuous fun t : ℝ ↦
      (rho - 1) * ((j : ℝ) * Real.exp (r * t) + C - (j : ℝ)) := by fun_prop
  exact continuousOn_const.div hden.continuousOn fun t _ ↦
    mul_ne_zero (sub_pos.mpr hrho).ne' (logistic_denom_pos hj hC t).ne'

private lemma logistic_hyp {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 0 < r)
    (hrho : 1 < rho) :
    ContinuousOn (logisticInact C r rho j) (Set.Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ logisticInact C r rho j s :=
  ⟨continuousOn_logisticInact hj hC hrho, fun s _ ↦ logisticInact_nonneg hj hC hr hrho s⟩

/-- Table 3 (L1166): cumulative inactivity intensity `M(t)` in the classical logistic model. -/
theorem cumInact_logistic {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hrho : 1 < rho)
    {t : ℝ} (ht : 0 ≤ t) :
    cumInact (logisticInact C r rho j) t =
      1 / (rho - 1) * (r * t + Real.log (C / (C + (j : ℝ) * (Real.exp (r * t) - 1)))) := by
  have hCpos : 0 < C := lt_trans (by exact_mod_cast hj : (0 : ℝ) < j) hC
  let G : ℝ → ℝ := fun s ↦
    1 / (rho - 1) * (r * s + Real.log C - Real.log ((j : ℝ) * Real.exp (r * s) + C - (j : ℝ)))
  have hG_eq : ∀ s : ℝ, G s = 1 / (rho - 1) *
      (r * s + Real.log (C / (C + (j : ℝ) * (Real.exp (r * s) - 1)))) := fun s ↦ by
    have hd := logistic_denom_pos (r := r) hj hC s
    dsimp [G]; rw [show C + (j : ℝ) * (Real.exp (r * s) - 1) =
      (j : ℝ) * Real.exp (r * s) + C - (j : ℝ) by ring, Real.log_div hCpos.ne' hd.ne']; ring
  rw [← hG_eq t]
  refine cumInact_eq_on_Ici G (continuousOn_logisticInact hj hC hrho)
    (by rw [hG_eq 0]; simp [hCpos.ne']) (fun s _ ↦ ?_) ht
  have hd_pos := logistic_denom_pos (r := r) hj hC s
  have he : HasDerivAt (fun τ ↦ Real.exp (r * τ)) (r * Real.exp (r * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul r).exp
  have hlog := ((((he.const_mul (j : ℝ)).add_const C).sub_const (j : ℝ)).log hd_pos.ne')
  have hsum := ((((hasDerivAt_id s).const_mul r).congr_deriv (mul_one r)).add_const
    (Real.log C)).sub hlog
  refine (hsum.const_mul (1 / (rho - 1))).hasDerivWithinAt.congr_deriv ?_
  rw [logisticInact_apply]
  have hr1 : rho - 1 ≠ 0 := (sub_pos.mpr hrho).ne'; have hd0 := hd_pos.ne'
  field_simp [hr1, hd0]; ring

private lemma cumInact_logistic_log_form {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hrho : 1 < rho) {t : ℝ} (ht : 0 ≤ t) :
    cumInact (logisticInact C r rho j) t =
      1 / (rho - 1) * Real.log (C / ((j : ℝ) + (C - (j : ℝ)) * Real.exp (-r * t))) := by
  have hCpos : 0 < C := lt_trans (by exact_mod_cast hj : (0 : ℝ) < j) hC
  have hd1 : 0 < C + (j : ℝ) * (Real.exp (r * t) - 1) := by
    rw [show C + (j : ℝ) * (Real.exp (r * t) - 1) = (j : ℝ) * Real.exp (r * t) + C - (j : ℝ) by
      ring]; exact logistic_denom_pos hj hC t
  have hd2 := logistic_denom_alt_pos (r := r) hj hC t
  rw [cumInact_logistic hj hC hrho ht]; congr 1
  nth_rw 1 [← Real.log_exp (r * t)]
  rw [← Real.log_mul (Real.exp_pos _).ne' (div_pos hCpos hd1).ne']; congr 1
  rw [show -r * t = -(r * t) by ring, Real.exp_neg]
  have he := Real.exp_ne_zero (r * t); have h1 := hd1.ne'; have h2 := hd2.ne'
  field_simp [he, h1, h2]; ring

private lemma cumInact_logistic_pos {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 0 < r) (hrho : 1 < rho) {t : ℝ} (ht : 0 < t) :
    0 < cumInact (logisticInact C r rho j) t :=
  cumInact_pos (continuousOn_logisticInact hj hC hrho)
    (fun s _ ↦ logisticInact_pos hj hC hr hrho s) ht

/-- Exponential identity `exp((ρ - 1) M(t)) = C / (j + (C - j) e^{-r t})` for `t ≥ 0`. -/
theorem exp_logisticCumInact {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hrho : 1 < rho) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((rho - 1) * cumInact (logisticInact C r rho j) t) =
      C / ((j : ℝ) + (C - (j : ℝ)) * Real.exp (-r * t)) := by
  have hCpos : 0 < C := lt_trans (by exact_mod_cast hj : (0 : ℝ) < j) hC
  rw [cumInact_logistic_log_form hj hC hrho ht, ← mul_assoc,
    mul_one_div_cancel (sub_pos.mpr hrho).ne', one_mul,
    Real.exp_log (div_pos hCpos (logistic_denom_alt_pos hj hC t))]

/-- Sharp `m_X > m_Y` threshold `t̃ = (1 / r) log ((C - j) / (C (2 - ρ) - j))` (Table 3 L1166). -/
noncomputable def logisticMeanDiffTime (C r rho : ℝ) (j : ℕ) : ℝ :=
  1 / r * Real.log ((C - (j : ℝ)) / (C * (2 - rho) - (j : ℝ)))
theorem logisticMeanDiffTime_def (C r rho : ℝ) : logisticMeanDiffTime C r rho = fun j : ℕ ↦
    1 / r * Real.log ((C - (j : ℝ)) / (C * (2 - rho) - (j : ℝ))) := by rfl
@[simp, grind =] theorem logisticMeanDiffTime_apply (C r rho : ℝ) (j : ℕ) :
    logisticMeanDiffTime C r rho j =
      1 / r * Real.log ((C - (j : ℝ)) / (C * (2 - rho) - (j : ℝ))) := by rfl

/-- Sharp underdispersion threshold `t̃ = (1 / r) log (2ρ (C - j) / (C (ρ + 1) - 2ρ j))`
(fixing Table 3 L1183). -/
noncomputable def logisticUnderdispTime (C r rho : ℝ) (j : ℕ) : ℝ :=
  1 / r * Real.log (2 * rho * (C - (j : ℝ)) / (C * (rho + 1) - 2 * rho * (j : ℝ)))
theorem logisticUnderdispTime_def (C r rho : ℝ) : logisticUnderdispTime C r rho = fun j : ℕ ↦
    1 / r * Real.log (2 * rho * (C - (j : ℝ)) / (C * (rho + 1) - 2 * rho * (j : ℝ))) := by rfl
@[simp, grind =] theorem logisticUnderdispTime_apply (C r rho : ℝ) (j : ℕ) :
    logisticUnderdispTime C r rho j =
      1 / r * Real.log (2 * rho * (C - (j : ℝ)) / (C * (rho + 1) - 2 * rho * (j : ℝ))) := by rfl

/-- Finite `Var_Y` limit as `t → +∞` and `r → +∞` in the logistic model (fixing L1201, L1296,
L1299). -/
noncomputable def logisticV31Inf (C rho : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * ((rho + 1) * (C / (j : ℝ)) ^ 2 +
    (rho ^ 2 - 4 * rho * Real.log (C / (j : ℝ)) - 1) * (C / (j : ℝ)) - rho * (rho + 1)) /
    (rho - 1) ^ 3
theorem logisticV31Inf_def (C rho : ℝ) : logisticV31Inf C rho = fun j : ℕ ↦
    (j : ℝ) * ((rho + 1) * (C / (j : ℝ)) ^ 2 + (rho ^ 2 - 4 * rho * Real.log (C / (j : ℝ)) - 1) *
      (C / (j : ℝ)) - rho * (rho + 1)) / (rho - 1) ^ 3 := by rfl
@[simp, grind =] theorem logisticV31Inf_apply (C rho : ℝ) (j : ℕ) : logisticV31Inf C rho j =
    (j : ℝ) * ((rho + 1) * (C / (j : ℝ)) ^ 2 + (rho ^ 2 - 4 * rho * Real.log (C / (j : ℝ)) - 1) *
      (C / (j : ℝ)) - rho * (rho + 1)) / (rho - 1) ^ 3 := by rfl

/-- Table 6 (L1340): covariance limit `C_{3,1}(j)` (`t, r → +∞`). -/
noncomputable def logisticC31 (C rho : ℝ) (j : ℕ) : ℝ :=
  C * ((rho + 1) * (C - (j : ℝ)) - 2 * rho * (j : ℝ) * Real.log (C / (j : ℝ))) /
    ((j : ℝ) * (rho - 1) ^ 2)
theorem logisticC31_def (C rho : ℝ) : logisticC31 C rho = fun j : ℕ ↦
    C * ((rho + 1) * (C - (j : ℝ)) - 2 * rho * (j : ℝ) * Real.log (C / (j : ℝ))) /
      ((j : ℝ) * (rho - 1) ^ 2) := by rfl
@[simp, grind =] theorem logisticC31_apply (C rho : ℝ) (j : ℕ) : logisticC31 C rho j =
    C * ((rho + 1) * (C - (j : ℝ)) - 2 * rho * (j : ℝ) * Real.log (C / (j : ℝ))) /
      ((j : ℝ) * (rho - 1) ^ 2) := by rfl

/-- Repaired Table 6 (L1349): correlation index limit `ℛ_{3,1}(j)` (`t, r → +∞`). -/
noncomputable def logisticR31 (C rho : ℝ) (j : ℕ) : ℝ :=
  1 + (1 + rho) / ((j : ℝ) * (rho - 1)) -
    2 * rho * Real.log (C / (j : ℝ)) / ((rho - 1) * (C - (j : ℝ)))
theorem logisticR31_def (C rho : ℝ) : logisticR31 C rho = fun j : ℕ ↦
    1 + (1 + rho) / ((j : ℝ) * (rho - 1)) -
      2 * rho * Real.log (C / (j : ℝ)) / ((rho - 1) * (C - (j : ℝ))) := by rfl
@[simp, grind =] theorem logisticR31_apply (C rho : ℝ) (j : ℕ) : logisticR31 C rho j =
    1 + (1 + rho) / ((j : ℝ) * (rho - 1)) -
      2 * rho * Real.log (C / (j : ℝ)) / ((rho - 1) * (C - (j : ℝ))) := by rfl

/-- Repaired Table 6 (L1328): variance limit `𝒱_{3,1}(t; j)` (`C → +∞`). -/
noncomputable def logisticV31 (r t rho : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * ((rho + 1) * Real.exp (2 * r * t) +
    (rho ^ 2 - 4 * r * rho * t - 1) * Real.exp (r * t) - rho * (rho + 1)) / (rho - 1) ^ 3
theorem logisticV31_def (r t rho : ℝ) : logisticV31 r t rho = fun j : ℕ ↦
    (j : ℝ) * ((rho + 1) * Real.exp (2 * r * t) + (rho ^ 2 - 4 * r * rho * t - 1) *
      Real.exp (r * t) - rho * (rho + 1)) / (rho - 1) ^ 3 := by rfl
@[simp, grind =] theorem logisticV31_apply (r t rho : ℝ) (j : ℕ) : logisticV31 r t rho j =
    (j : ℝ) * ((rho + 1) * Real.exp (2 * r * t) + (rho ^ 2 - 4 * r * rho * t - 1) *
      Real.exp (r * t) - rho * (rho + 1)) / (rho - 1) ^ 3 := by rfl

/-- Table 6 (L1341): covariance limit `𝒞_{3,2}(t; j)` (`C → +∞`). -/
noncomputable def logisticC32 (r t rho : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * Real.exp (r * t) *
    (Real.exp (r * t) * (rho + 1) - 1 - rho * (1 + 2 * r * t)) / (rho - 1) ^ 2
theorem logisticC32_def (r t rho : ℝ) : logisticC32 r t rho = fun j : ℕ ↦
    (j : ℝ) * Real.exp (r * t) *
      (Real.exp (r * t) * (rho + 1) - 1 - rho * (1 + 2 * r * t)) / (rho - 1) ^ 2 := by rfl
@[simp, grind =] theorem logisticC32_apply (r t rho : ℝ) (j : ℕ) : logisticC32 r t rho j =
    (j : ℝ) * Real.exp (r * t) *
      (Real.exp (r * t) * (rho + 1) - 1 - rho * (1 + 2 * r * t)) / (rho - 1) ^ 2 := by rfl

/-- Table 6 (L1350): correlation index limit `ℛ_{3,2}(t; j)` (`C → +∞`). -/
noncomputable def logisticR32 (r t rho : ℝ) (j : ℕ) : ℝ :=
  (1 - (j : ℝ) + rho * (1 - 2 * r * t / (Real.exp (r * t) - 1) + (j : ℝ))) /
    ((j : ℝ) * (rho - 1))
theorem logisticR32_def (r t rho : ℝ) : logisticR32 r t rho = fun j : ℕ ↦
    (1 - (j : ℝ) + rho * (1 - 2 * r * t / (Real.exp (r * t) - 1) + (j : ℝ))) /
      ((j : ℝ) * (rho - 1)) := by rfl
@[simp, grind =] theorem logisticR32_apply (r t rho : ℝ) (j : ℕ) : logisticR32 r t rho j =
    (1 - (j : ℝ) + rho * (1 - 2 * r * t / (Real.exp (r * t) - 1) + (j : ℝ))) /
      ((j : ℝ) * (rho - 1)) := by rfl

section LogisticMoments

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X Y : ℝ → Ω → ℕ)

/-- Table 3 (L1166): logistic conditional mean `m_X(t; j) = C j / (j + (C - j) e^{-r t})`. -/
theorem meanX_logistic {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 0 < r)
    (hrho : 1 < rho) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * logisticInact C r rho j s)
      (logisticInact C r rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = C * (j : ℝ) / ((j : ℝ) + (C - (j : ℝ)) * Real.exp (-r * t)) := by
  obtain ⟨hc, hnn⟩ := logistic_hyp hj hC hr hrho
  rw [meanX_prop P X Y (rho := rho) (by linarith) hc hnn j ht, exp_logisticCumInact hj hC hrho ht]
  ring

/-- Logistic conditional mean `m_Y(t; j)` for `t ≥ 0`. -/
theorem meanY_logistic {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 0 < r)
    (hrho : 1 < rho) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * logisticInact C r rho j s)
      (logisticInact C r rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = (j : ℝ) * (C - (j : ℝ)) * (1 - Real.exp (-r * t)) /
      ((rho - 1) * ((j : ℝ) + (C - (j : ℝ)) * Real.exp (-r * t))) := by
  obtain ⟨hc, hnn⟩ := logistic_hyp hj hC hr hrho
  have hd0 := (logistic_denom_alt_pos (r := r) hj hC t).ne'; have hr1 := (sub_pos.mpr hrho).ne'
  rw [meanY_prop P X Y (rho := rho) (by linarith) hc hnn j ht, ite_rho_ne hrho.ne',
    exp_logisticCumInact hj hC hrho ht]
  field_simp [hd0, hr1]; ring

/-- Logistic conditional variance `Var_X(t; j)` for `t ≥ 0`. -/
theorem varX_logistic {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 0 < r)
    (hrho : 1 < rho) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * logisticInact C r rho j s)
      (logisticInact C r rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = (j : ℝ) * (rho + 1) * C * (C - (j : ℝ)) * (1 - Real.exp (-r * t)) /
      ((rho - 1) * ((j : ℝ) + (C - (j : ℝ)) * Real.exp (-r * t)) ^ 2) := by
  obtain ⟨hc, hnn⟩ := logistic_hyp hj hC hr hrho
  have hd0 := (logistic_denom_alt_pos (r := r) hj hC t).ne'; have hr1 := (sub_pos.mpr hrho).ne'
  rw [varX_prop P X Y (rho := rho) (by linarith) hc hnn j ht, ite_rho_ne hrho.ne',
    exp_logisticCumInact hj hC hrho ht]
  field_simp [hd0, hr1]; ring

/-- Table 3 (L1183): logistic Fano factor `D_X(t; j)`. -/
theorem fanoX_logistic {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 0 < r)
    (hrho : 1 < rho) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * logisticInact C r rho j s)
      (logisticInact C r rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t =
      (rho + 1) / (rho - 1) * (C / ((j : ℝ) + Real.exp (-r * t) * (C - (j : ℝ))) - 1) := by
  obtain ⟨hc, hnn⟩ := logistic_hyp hj hC hr hrho
  rw [fanoX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hrho.ne',
    exp_logisticCumInact hj hC hrho ht, mul_comm (C - (j : ℝ))]

/-- Table 3 (L1183): exact logistic coefficient of variation `σ_X(t; j)`. -/
theorem cvX_logistic {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 0 < r)
    (hrho : 1 < rho) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * logisticInact C r rho j s)
      (logisticInact C r rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t =
      Real.exp (-r * t) * (C + (Real.exp (r * t) - 1) * (j : ℝ)) / (C * (j : ℝ)) *
        Real.sqrt (C * Real.exp (r * t) * (Real.exp (r * t) - 1) * (rho + 1) * (C - (j : ℝ)) *
          (j : ℝ) / ((rho - 1) * (C + (j : ℝ) * (Real.exp (r * t) - 1)) ^ 2)) := by
  obtain ⟨hc, hnn⟩ := logistic_hyp hj hC hr hrho
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hC_pos : 0 < C := lt_trans hj_pos hC
  have hA_pos : 0 < C + (Real.exp (r * t) - 1) * (j : ℝ) := by
    rw [show C + (Real.exp (r * t) - 1) * (j : ℝ) = (j : ℝ) * Real.exp (r * t) + C - (j : ℝ) by
      ring]; exact logistic_denom_pos hj hC t
  have hpre_pos : 0 < Real.exp (-r * t) * (C + (Real.exp (r * t) - 1) * (j : ℝ)) /
      (C * (j : ℝ)) := div_pos (mul_pos (Real.exp_pos _) hA_pos) (mul_pos hC_pos hj_pos)
  rw [cvX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hrho.ne', Real.exp_neg,
    exp_logisticCumInact hj hC hrho ht, ← Real.sqrt_sq hpre_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  have hr1 := (sub_pos.mpr hrho).ne'; have hC0 := hC_pos.ne'; have hj0 := hj_pos.ne'
  have hA0 : C + (j : ℝ) * (Real.exp (r * t) - 1) ≠ 0 := by rw [mul_comm (j : ℝ)]; exact hA_pos.ne'
  have he := Real.exp_ne_zero (r * t)
  rw [show -r * t = -(r * t) by ring, Real.exp_neg]; field_simp [hr1, hC0, hj0, hA0, he]; ring

/-- Sharp `m_X > m_Y` characterization in the classical logistic model (fixing Table 3 L1166). -/
theorem meanX_gt_meanY_logistic {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 0 < r)
    (hrho : 1 < rho) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * logisticInact C r rho j s)
      (logisticInact C r rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t > meanY P Y t ↔
      2 ≤ rho ∨ (rho < 2 ∧ (C * (2 - rho) ≤ (j : ℝ) ∨ t < logisticMeanDiffTime C r rho j)) := by
  obtain ⟨hc, hnn⟩ := logistic_hyp hj hC hr hrho
  by_cases h2 : 2 ≤ rho
  · exact iff_of_true (meanY_lt_meanX_prop P X Y (rho := rho) h2 hc hnn hj ht) (Or.inl h2)
  · have hlt2 : rho < 2 := lt_of_not_ge h2; have h2r : 0 < 2 - rho := sub_pos.mpr hlt2
    rw [meanX_gt_meanY_iff_prop P X Y (rho := rho) (by linarith) hlt2 hc hnn hj ht,
      ite_rho_ne hrho.ne', lt_div_iff₀ (sub_pos.mpr hrho), mul_comm _ (rho - 1),
      Real.lt_log_iff_exp_lt (div_pos one_pos h2r), exp_logisticCumInact hj hC hrho ht,
      div_lt_div_iff₀ (logistic_denom_alt_pos (r := r) hj hC t) h2r, one_mul]
    by_cases hle : C * (2 - rho) ≤ (j : ℝ)
    · have : 0 < (C - (j : ℝ)) * Real.exp (-r * t) := mul_pos (sub_pos.mpr hC) (Real.exp_pos _)
      exact iff_of_true (by linarith) (Or.inr ⟨hlt2, Or.inl hle⟩)
    · have hiff := logistic_exp_lt_iff (sub_pos.mpr (lt_of_not_ge hle)) (sub_pos.mpr hC) hr (t := t)
      rw [show C * (2 - rho) < (j : ℝ) + (C - (j : ℝ)) * Real.exp (-r * t) ↔
          C * (2 - rho) - (j : ℝ) < (C - (j : ℝ)) * Real.exp (-r * t) by
          constructor <;> intro h <;> linarith, hiff, ← logisticMeanDiffTime_apply]
      exact ⟨fun h ↦ Or.inr ⟨hlt2, Or.inr h⟩, fun h ↦ by
        rcases h with h | ⟨_, h | h⟩ <;> [exact absurd h h2; exact absurd h hle; exact h]⟩

/-- Sharp underdispersion characterization in the classical logistic model (fixing Table 3
L1183). -/
theorem isUnderdispersed_X_logistic {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 0 < r) (hrho : 1 < rho) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * logisticInact C r rho j s) (logisticInact C r rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsUnderdispersed (fun ω ↦ (X t ω : ℝ)) P ↔
      C * (rho + 1) ≤ 2 * rho * (j : ℝ) ∨ t < logisticUnderdispTime C r rho j := by
  obtain ⟨hc, hnn⟩ := logistic_hyp hj hC hr hrho
  have hrp : 0 < rho + 1 := by linarith
  rw [isUnderdispersed_X_prop P X Y (rho := rho) (by linarith) hc hnn hj ht,
    ite_rho_ne hrho.ne', lt_div_iff₀ (sub_pos.mpr hrho), mul_comm _ (rho - 1),
    Real.lt_log_iff_exp_lt (div_pos (by linarith) hrp), exp_logisticCumInact hj hC hrho ht,
    div_lt_div_iff₀ (logistic_denom_alt_pos (r := r) hj hC t) hrp]
  by_cases hle : C * (rho + 1) ≤ 2 * rho * (j : ℝ)
  · have : 0 < 2 * rho * (C - (j : ℝ)) * Real.exp (-r * t) :=
      mul_pos (mul_pos (by linarith) (sub_pos.mpr hC)) (Real.exp_pos _)
    exact iff_of_true (by linarith) (Or.inl hle)
  · have hiff := logistic_exp_lt_iff (sub_pos.mpr (lt_of_not_ge hle))
      (mul_pos (by linarith : (0 : ℝ) < 2 * rho) (sub_pos.mpr hC)) hr (t := t)
    rw [show C * (rho + 1) < 2 * rho * ((j : ℝ) + (C - (j : ℝ)) * Real.exp (-r * t)) ↔
        C * (rho + 1) - 2 * rho * (j : ℝ) < 2 * rho * (C - (j : ℝ)) * Real.exp (-r * t) by
        constructor <;> intro h <;> linarith, hiff, ← logisticUnderdispTime_apply]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd h' hle) id⟩

end LogisticMoments

section LogisticLimits

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tendsto_logistic_of_cumInact_log_Cj {ι : Type*} {F : Filter ι}
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (X Y : ι → ℝ → Ω → ℕ)
    (mu : ι → ℝ → ℝ) (t_fn : ι → ℝ) {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hrho : 1 < rho) (hmu : ∀ᶠ i in F, ContinuousOn (mu i) (Set.Ici 0))
    (hmu_nn : ∀ᶠ i in F, ∀ s ≥ 0, 0 ≤ mu i s) (ht_nn : ∀ᶠ i in F, 0 ≤ t_fn i)
    (hproc : ∀ᶠ i in F, IsTwoDimBirthDeathProcess (P i) (X i) (Y i)
      (fun s ↦ rho * mu i s) (mu i) j)
    (hM : Tendsto (fun i ↦ cumInact (mu i) (t_fn i)) F
      (𝓝 (1 / (rho - 1) * Real.log (C / (j : ℝ))))) :
    Tendsto (fun i ↦ meanX (P i) (X i) (t_fn i)) F (𝓝 C) ∧
    Tendsto (fun i ↦ meanY (P i) (Y i) (t_fn i)) F (𝓝 ((C - (j : ℝ)) / (rho - 1))) ∧
    Tendsto (fun i ↦ varX (P i) (X i) (t_fn i)) F
      (𝓝 (C * (rho + 1) * (C / (j : ℝ) - 1) / (rho - 1))) ∧
    Tendsto (fun i ↦ varY (P i) (Y i) (t_fn i)) F (𝓝 (logisticV31Inf C rho j)) ∧
    Tendsto (fun i ↦ covXY (P i) (X i) (Y i) (t_fn i)) F (𝓝 (logisticC31 C rho j)) ∧
    Tendsto (fun i ↦ corrIndex (P i) (X i) (Y i) (t_fn i)) F (𝓝 (logisticR31 C rho j)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hCj_gt : 1 < C / (j : ℝ) := (one_lt_div hj_pos).mpr hC
  have hb := tendsto_prop_moments_of_tendsto_pos (F := F) P X Y mu t_fn hrho
    (mul_pos (one_div_pos.mpr hr1) (Real.log_pos hCj_gt)) hj hmu hmu_nn ht_nn hproc hM
  have hL : (rho - 1) * (1 / (rho - 1) * Real.log (C / (j : ℝ))) = Real.log (C / (j : ℝ)) := by
    field_simp [hr1.ne']
  have he1 : Real.exp ((rho - 1) * (1 / (rho - 1) * Real.log (C / (j : ℝ)))) = C / (j : ℝ) := by
    rw [hL, Real.exp_log (by linarith)]
  have he2 : Real.exp (2 * ((rho - 1) * (1 / (rho - 1) * Real.log (C / (j : ℝ))))) =
      (C / (j : ℝ)) ^ 2 := by rw [exp_two_mul_eq, he1]
  have hj0 := hj_pos.ne'; have hr10 := hr1.ne'; have hCj0 : C - (j : ℝ) ≠ 0 := (sub_pos.mpr hC).ne'
  refine ⟨tendsto_lim_eq hb.1 (by rw [he1]; field_simp [hj0]),
    tendsto_lim_eq hb.2.1 (by rw [he1]; field_simp [hj0, hr10]),
    tendsto_lim_eq hb.2.2.1 (by rw [he1]; field_simp [hj0, hr10]),
    tendsto_lim_eq hb.2.2.2.1 (by dsimp only; rw [he2, he1, hL, logisticV31Inf_apply]),
    tendsto_lim_eq hb.2.2.2.2.1 (by
      dsimp only; rw [he1, hL, logisticC31_apply]; field_simp [hj0, hr10]; ring),
    tendsto_lim_eq hb.2.2.2.2.2 (by
      rw [he1, logisticR31_apply]; have hne : C / (j : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hCj_gt.ne'
      field_simp [hj0, hr10, hCj0, hne]; ring)⟩

private lemma tendsto_cumInact_logistic_of_exp_zero {ι : Type*} {F : Filter ι}
    (r_fn t_fn : ι → ℝ) {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hrho : 1 < rho)
    (ht : ∀ᶠ i in F, 0 ≤ t_fn i) (hexp : Tendsto (fun i ↦ Real.exp (-r_fn i * t_fn i)) F (𝓝 0)) :
    Tendsto (fun i ↦ cumInact (logisticInact C (r_fn i) rho j) (t_fn i)) F
      (𝓝 (1 / (rho - 1) * Real.log (C / (j : ℝ)))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hden : Tendsto (fun i ↦ (j : ℝ) + (C - (j : ℝ)) * Real.exp (-r_fn i * t_fn i)) F
      (𝓝 (j : ℝ)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hexp.const_mul (C - (j : ℝ)))
  exact (((tendsto_const_nhds.div hden hj_pos.ne').log
    (div_pos (lt_trans hj_pos hC) hj_pos).ne').const_mul (1 / (rho - 1))).congr'
      (ht.mono fun _ h ↦ (cumInact_logistic_log_form hj hC hrho h).symm)

/-- Table 5 (L1296 repaired) & Table 6 (`logisticV31Inf`, `C_{3,1}`, repaired `ℛ_{3,1}`):
logistic time limit `t → +∞`. -/
theorem tendsto_logistic_atTop_t (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {C r rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 0 < r) (hrho : 1 < rho)
    [hp : IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * logisticInact C r rho j s)
      (logisticInact C r rho j) j] :
    Tendsto (meanX P X) atTop (𝓝 C) ∧
    Tendsto (meanY P Y) atTop (𝓝 ((C - (j : ℝ)) / (rho - 1))) ∧
    Tendsto (varX P X) atTop (𝓝 (C * (rho + 1) * (C / (j : ℝ) - 1) / (rho - 1))) ∧
    Tendsto (varY P Y) atTop (𝓝 (logisticV31Inf C rho j)) ∧
    Tendsto (covXY P X Y) atTop (𝓝 (logisticC31 C rho j)) ∧
    Tendsto (corrIndex P X Y) atTop (𝓝 (logisticR31 C rho j)) :=
  tendsto_logistic_of_cumInact_log_Cj (fun _ ↦ P) (fun _ ↦ X) (fun _ ↦ Y)
    (fun _ ↦ logisticInact C r rho j) id hj hC hrho
    (Filter.Eventually.of_forall fun _ ↦ continuousOn_logisticInact hj hC hrho)
    (Filter.Eventually.of_forall fun _ s _ ↦ logisticInact_nonneg hj hC hr hrho s)
    (eventually_ge_atTop 0) (Filter.Eventually.of_forall fun _ ↦ hp)
    (tendsto_cumInact_logistic_of_exp_zero (fun _ ↦ r) id hj hC hrho (eventually_ge_atTop 0)
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))))

/-- Table 5 (L1299 repaired) & Table 6: logistic parameter limit `r → +∞` (`t > 0`). -/
theorem tendsto_logistic_atTop_r (P : ℝ → Measure Ω) [∀ r, IsProbabilityMeasure (P r)]
    (X Y : ℝ → ℝ → Ω → ℕ) {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hrho : 1 < rho)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ r > 0, IsTwoDimBirthDeathProcess (P r) (X r) (Y r)
      (fun s ↦ rho * logisticInact C r rho j s) (logisticInact C r rho j) j) :
    Tendsto (fun r ↦ meanX (P r) (X r) t) atTop (𝓝 C) ∧
    Tendsto (fun r ↦ meanY (P r) (Y r) t) atTop (𝓝 ((C - (j : ℝ)) / (rho - 1))) ∧
    Tendsto (fun r ↦ varX (P r) (X r) t) atTop
      (𝓝 (C * (rho + 1) * (C / (j : ℝ) - 1) / (rho - 1))) ∧
    Tendsto (fun r ↦ varY (P r) (Y r) t) atTop (𝓝 (logisticV31Inf C rho j)) ∧
    Tendsto (fun r ↦ covXY (P r) (X r) (Y r) t) atTop (𝓝 (logisticC31 C rho j)) ∧
    Tendsto (fun r ↦ corrIndex (P r) (X r) (Y r) t) atTop (𝓝 (logisticR31 C rho j)) :=
  tendsto_logistic_of_cumInact_log_Cj P X Y (fun r ↦ logisticInact C r rho j) (fun _ ↦ t)
    hj hC hrho ((eventually_gt_atTop 0).mono fun _ _ ↦ continuousOn_logisticInact hj hC hrho)
    ((eventually_gt_atTop 0).mono fun _ hr s _ ↦ logisticInact_nonneg hj hC hr hrho s)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    ((eventually_gt_atTop 0).mono fun r hr ↦ hproc r hr)
    (tendsto_cumInact_logistic_of_exp_zero id (fun _ ↦ t) hj hC hrho
      (Filter.Eventually.of_forall fun _ ↦ ht.le)
      (Real.tendsto_exp_atBot.comp (((tendsto_id.atTop_mul_const ht).const_mul_atTop_of_neg
        (by norm_num : (-1 : ℝ) < 0)).congr fun _ ↦ by dsimp only [id_eq]; ring)))

/-- Table 5 (L1297) & Table 6 (repaired `𝒱_{3,1}`, `𝒞_{3,2}`, `ℛ_{3,2}`):
logistic parameter limit `C → +∞` (`t > 0`). -/
theorem tendsto_logistic_atTop_C (P : ℝ → Measure Ω) [∀ C, IsProbabilityMeasure (P C)]
    (X Y : ℝ → ℝ → Ω → ℕ) {r rho : ℝ} (hr : 0 < r) (hrho : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ C > (j : ℝ), IsTwoDimBirthDeathProcess (P C) (X C) (Y C)
      (fun s ↦ rho * logisticInact C r rho j s) (logisticInact C r rho j) j) :
    Tendsto (fun C ↦ meanX (P C) (X C) t) atTop (𝓝 ((j : ℝ) * Real.exp (r * t))) ∧
    Tendsto (fun C ↦ meanY (P C) (Y C) t) atTop
      (𝓝 ((j : ℝ) * (Real.exp (r * t) - 1) / (rho - 1))) ∧
    Tendsto (fun C ↦ varX (P C) (X C) t) atTop
      (𝓝 ((j : ℝ) * Real.exp (r * t) * (Real.exp (r * t) - 1) * (1 + rho) / (rho - 1))) ∧
    Tendsto (fun C ↦ varY (P C) (Y C) t) atTop (𝓝 (logisticV31 r t rho j)) ∧
    Tendsto (fun C ↦ covXY (P C) (X C) (Y C) t) atTop (𝓝 (logisticC32 r t rho j)) ∧
    Tendsto (fun C ↦ corrIndex (P C) (X C) (Y C) t) atTop (𝓝 (logisticR32 r t rho j)) := by
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hM : Tendsto (fun C ↦ cumInact (logisticInact C r rho j) t) atTop (𝓝 (r * t / (rho -
    1))) := by
    have hlog := (tendsto_div_add_atTop ((j : ℝ) * (Real.exp (r * t) - 1))).log one_ne_zero
    rw [Real.log_one] at hlog
    exact (tendsto_lim_eq ((hlog.const_add (r * t)).const_mul (1 / (rho - 1))) (by ring)).congr'
      ((eventually_gt_atTop (j : ℝ)).mono fun _ hC ↦ (cumInact_logistic hj hC hrho ht.le).symm)
  have hb := tendsto_prop_moments_of_tendsto_pos (F := atTop) P X Y
    (fun C ↦ logisticInact C r rho j) (fun _ ↦ t) hrho (div_pos (mul_pos hr ht) hr1) hj
    ((eventually_gt_atTop (j : ℝ)).mono fun _ hC ↦ continuousOn_logisticInact hj hC hrho)
    ((eventually_gt_atTop (j : ℝ)).mono fun _ hC s _ ↦ logisticInact_nonneg hj hC hr hrho s)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    ((eventually_gt_atTop (j : ℝ)).mono fun C hC ↦ hproc C hC) hM
  have hL : (rho - 1) * (r * t / (rho - 1)) = r * t := mul_div_cancel₀ _ hr1.ne'
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hr10 := hr1.ne'
  have he1 : Real.exp (r * t) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr ht)).ne'
  refine ⟨tendsto_lim_eq hb.1 (by rw [hL]), tendsto_lim_eq hb.2.1 (by rw [hL]; ring),
    tendsto_lim_eq hb.2.2.1 (by rw [hL]; ring),
    tendsto_lim_eq hb.2.2.2.1 (by
      dsimp only; rw [hL, logisticV31_apply, show 2 * (r * t) = 2 * r * t by ring]; ring),
    tendsto_lim_eq hb.2.2.2.2.1 (by dsimp only; rw [hL, logisticC32_apply]; ring),
    tendsto_lim_eq hb.2.2.2.2.2 (by rw [hL, logisticR32_apply]; field_simp [hj0, hr10, he1]; ring)⟩

/-- Table 5 (L1298 repaired): logistic parameter limit `r → 0⁺` (`t > 0`, proving `Var_Y → 0`). -/
theorem tendsto_logistic_nhdsGT_zero_r (P : ℝ → Measure Ω) [∀ r, IsProbabilityMeasure (P r)]
    (X Y : ℝ → ℝ → Ω → ℕ) {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hrho : 1 < rho)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ r > 0, IsTwoDimBirthDeathProcess (P r) (X r) (Y r)
      (fun s ↦ rho * logisticInact C r rho j s) (logisticInact C r rho j) j) :
    Tendsto (fun r ↦ meanX (P r) (X r) t) (𝓝[>] 0) (𝓝 (j : ℝ)) ∧
    Tendsto (fun r ↦ meanY (P r) (Y r) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r ↦ varX (P r) (X r) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r ↦ varY (P r) (Y r) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r ↦ covXY (P r) (X r) (Y r) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r ↦ corrIndex (P r) (X r) (Y r) t) (𝓝[>] 0) (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hC_pos : 0 < C := lt_trans (by exact_mod_cast hj : (0 : ℝ) < j) hC
  have hev_r : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hM : Tendsto (fun r ↦ cumInact (logisticInact C r rho j) t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev_r.mono fun r hr ↦
      cumInact_logistic_pos hj hC hr hrho ht⟩
    have hcont : ContinuousAt (fun r : ℝ ↦
        1 / (rho - 1) * (r * t + Real.log (C / (C + (j : ℝ) * (Real.exp (r * t) - 1))))) 0 := by
      refine continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).add ?_)
      have hden0 : ContinuousAt (fun r : ℝ ↦ C + (j : ℝ) * (Real.exp (r * t) - 1)) 0 := by fun_prop
      exact (continuousAt_const.div hden0 (by simpa using hC_pos.ne')).log (by simp [hC_pos.ne'])
    have h0 : 1 / (rho - 1) * (0 * t + Real.log (C / (C + (j : ℝ) * (Real.exp (0 * t) - 1)))) =
        0 := by simp [hC_pos.ne']
    exact ((h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds).congr'
      (hev_r.mono fun _ _ ↦ (cumInact_logistic hj hC hrho ht.le).symm)
  exact tendsto_prop_moments_of_tendsto_zero (F := 𝓝[>] 0) P X Y
    (fun r ↦ logisticInact C r rho j) (fun _ ↦ t) hrho hj
    (hev_r.mono fun _ _ ↦ continuousOn_logisticInact hj hC hrho)
    (hev_r.mono fun _ hr s _ ↦ logisticInact_nonneg hj hC hr hrho s)
    (Filter.Eventually.of_forall fun _ ↦ ht.le) (hev_r.mono fun r hr ↦ hproc r hr) hM

end LogisticLimits

section LogisticErrata

/-- **Table 3 L1166 logistic erratum counterexample (`m_X > m_Y`)**: at `C = 3, r = 1, ρ = 3/2,
j = 1`, `0 < t̃ = log 4 < 2`, `m_X(0) > m_Y(0)`, and `¬ (m_X(2) > m_Y(2))` (refuting `t ≥ t̃`). -/
theorem erratum_logistic_mean_comparison_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (3 / 2 : ℝ) * logisticInact 3 1 (3 / 2) 1 s)
        (logisticInact 3 1 (3 / 2) 1) 1),
      0 < logisticMeanDiffTime 3 1 (3 / 2) 1 ∧
      meanX P canonicalSpreaders 0 > meanY P canonicalInactives 0 ∧
      logisticMeanDiffTime 3 1 (3 / 2) 1 < 2 ∧
      ¬ (meanX P canonicalSpreaders 2 > meanY P canonicalInactives 2) := by
  refine exists_canonical_prop (by norm_num) (continuousOn_logisticInact le_rfl (by norm_num)
    (by norm_num)) (fun s _ ↦ logisticInact_nonneg le_rfl (by norm_num) one_pos (by norm_num) s) 1
    fun P _ _ ↦ ?_
  have ht_eq : logisticMeanDiffTime 3 1 (3 / 2) 1 = 2 * Real.log 2 := by
    rw [logisticMeanDiffTime_apply, Nat.cast_one]; norm_num
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have ht_pos : 0 < logisticMeanDiffTime 3 1 (3 / 2) 1 := by
    rw [ht_eq]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have ht_lt : logisticMeanDiffTime 3 1 (3 / 2) 1 < 2 := by
    rw [ht_eq]; linarith [Real.log_two_lt_d9]
  have hm := fun {t : ℝ} (ht : 0 ≤ t) ↦ meanX_gt_meanY_logistic P canonicalSpreaders
    canonicalInactives (C := 3) (r := 1) (rho := 3 / 2) le_rfl (by norm_num) one_pos (by norm_num)
    ht
  refine ⟨ht_pos, (hm le_rfl).mpr (Or.inr ⟨by norm_num, Or.inr ht_pos⟩), ht_lt, fun h ↦ ?_⟩
  rcases (hm (by norm_num)).mp h with h | ⟨_, h | h⟩ <;> linarith

/-- **Table 3 L1183 logistic erratum counterexample (underdispersion)**: at `C = 2, r = 1, ρ = 2,
j = 1`, the paper's threshold `log((C - j)(ρ - 1) / (ρ(C - j) + C + j)) / r < 0`, yet both `X(0)`
and `X(1 / 10)` are strictly underdispersed. -/
theorem erratum_logistic_underdispersion_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * logisticInact 2 1 2 1 s) (logisticInact 2 1 2 1) 1),
      (1 : ℝ) / 1 * Real.log (((2 : ℝ) - 1) * (2 - 1) / (2 * (2 - 1) + 2 + 1)) < 0 ∧
      ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders 0 ω : ℝ)) P ∧
      ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders (1 / 10) ω : ℝ)) P := by
  refine exists_canonical_prop (by norm_num) (continuousOn_logisticInact le_rfl (by norm_num)
    (by norm_num)) (fun s _ ↦ logisticInact_nonneg le_rfl (by norm_num) one_pos (by norm_num) s) 1
    fun P _ _ ↦ ?_
  have ht_eq : logisticUnderdispTime 2 1 2 1 = Real.log 2 := by
    rw [logisticUnderdispTime_apply, Nat.cast_one]; norm_num
  have hlog2 := Real.log_two_gt_d9
  have hu := fun {t : ℝ} (ht : 0 ≤ t) ↦ isUnderdispersed_X_logistic P canonicalSpreaders
    canonicalInactives (C := 2) (r := 1) (rho := 2) le_rfl (by norm_num) one_pos (by norm_num) ht
  exact ⟨by norm_num; exact Real.log_neg (by norm_num) (by norm_num),
    (hu le_rfl).mpr (Or.inr (by rw [ht_eq]; linarith)),
    (hu (by norm_num)).mpr (Or.inr (by rw [ht_eq]; linarith))⟩

/-- **L1201, Table 5 (L1296, L1298, L1299), and Table 6 (L1349) logistic errata counterexamples**:
at `C = 2, r = 1, ρ = 2, j = 1`, refuting `Var_Y → +∞` (`t, r → +∞`), `Var_Y → 4` (`r → 0⁺`),
and Table 6 L1349's `ℛ_{3,1}`. -/
theorem erratum_logistic_varY_and_R31_counterexamples :
    (∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
        (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
          (fun s ↦ (2 : ℝ) * logisticInact 2 1 2 1 s) (logisticInact 2 1 2 1) 1),
      Tendsto (varY P canonicalInactives) atTop (𝓝 (logisticV31Inf 2 2 1)) ∧
      ¬ Tendsto (varY P canonicalInactives) atTop atTop ∧
      Tendsto (corrIndex P canonicalSpreaders canonicalInactives) atTop (𝓝 (logisticR31 2 2 1)) ∧
      ¬ Tendsto (corrIndex P canonicalSpreaders canonicalInactives) atTop
        (𝓝 (1 + (1 + (2 : ℝ)) / ((1 : ℝ) * (2 - 1) -
          2 * 2 * Real.log (2 / 1) / ((2 - 1) * (2 - 1)))))) ∧
    (∃ (Q : ℝ → Measure CanonicalSpace) (_ : ∀ r, IsProbabilityMeasure (Q r))
        (_ : ∀ r > 0, IsTwoDimBirthDeathProcess (Q r) canonicalSpreaders canonicalInactives
          (fun s ↦ (2 : ℝ) * logisticInact 2 r 2 1 s) (logisticInact 2 r 2 1) 1),
      Tendsto (fun r ↦ varY (Q r) canonicalInactives 1) atTop (𝓝 (logisticV31Inf 2 2 1)) ∧
      ¬ Tendsto (fun r ↦ varY (Q r) canonicalInactives 1) atTop atTop ∧
      Tendsto (fun r ↦ varY (Q r) canonicalInactives 1) (𝓝[>] 0) (𝓝 0) ∧
      ¬ Tendsto (fun r ↦ varY (Q r) canonicalInactives 1) (𝓝[>] 0)
        (𝓝 ((1 : ℝ) * (1 + 2 + 1 * (2 - 1)) / (2 - 1) ^ 3))) := by
  refine ⟨exists_canonical_prop (by norm_num) (continuousOn_logisticInact le_rfl (by norm_num)
      (by norm_num)) (fun s _ ↦ logisticInact_nonneg le_rfl (by norm_num) one_pos (by norm_num) s)
      1 fun P _ _ ↦ ?_, ?_⟩
  · have hl := tendsto_logistic_atTop_t P canonicalSpreaders canonicalInactives
      (C := 2) (r := 1) (rho := 2) le_rfl (by norm_num) one_pos (by norm_num)
    refine ⟨hl.2.2.2.1, not_tendsto_atTop_of_tendsto_nhds hl.2.2.2.1, hl.2.2.2.2.2, fun hbad ↦ ?_⟩
    have heq := tendsto_nhds_unique hl.2.2.2.2.2 hbad
    rw [logisticR31_apply, Nat.cast_one] at heq; norm_num at heq
    have hl1 := Real.log_two_gt_d9; have hl2 := Real.log_two_lt_d9
    have hneg : 3 / (1 - 4 * Real.log 2) < 0 :=
      div_neg_of_pos_of_neg (by norm_num) (by linarith)
    linarith
  · obtain ⟨Q, hQp, hQbd⟩ := exists_param_prop (fun r ↦ logisticInact 2 r 2 1) 2 1 (0 < ·) 1
      one_pos (fun _ _ ↦ continuousOn_logisticInact le_rfl (by norm_num) (by norm_num))
      (fun _ hr s _ ↦ logisticInact_nonneg le_rfl (by norm_num) hr (by norm_num) s) (by norm_num)
    have htop := tendsto_logistic_atTop_r Q (fun _ ↦ canonicalSpreaders)
      (fun _ ↦ canonicalInactives) (C := 2) (rho := 2) le_rfl (by norm_num) (by norm_num) one_pos
      hQbd
    have h0 := tendsto_logistic_nhdsGT_zero_r Q (fun _ ↦ canonicalSpreaders)
      (fun _ ↦ canonicalInactives) (C := 2) (rho := 2) le_rfl (by norm_num) (by norm_num) one_pos
      hQbd
    exact ⟨Q, hQp, hQbd, htop.2.2.2.1, not_tendsto_atTop_of_tendsto_nhds htop.2.2.2.1,
      h0.2.2.2.1, fun hbad ↦ by have heq := tendsto_nhds_unique h0.2.2.2.1 hbad; norm_num at heq⟩

/-- **Table 6 L1328 logistic erratum counterexample (`𝒱_{3,1}`)**: as `C → +∞` at `r = 1, ρ = 2,
j = 1, t = 1`, `Var_Y → logisticV31 1 1 2 1` (`e^{2rt}` coefficient `ρ + 1 = 3`), refuting
Table 6 L1328's coefficient `2 - j + ρ(2 + j) = 7`. -/
theorem erratum_logistic_V31_counterexample :
    ∃ (P : ℝ → Measure CanonicalSpace) (_ : ∀ C, IsProbabilityMeasure (P C))
      (_ : ∀ C > (1 : ℝ), IsTwoDimBirthDeathProcess (P C) canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * logisticInact C 1 2 1 s) (logisticInact C 1 2 1) 1),
      Tendsto (fun C ↦ varY (P C) canonicalInactives 1) atTop (𝓝 (logisticV31 1 1 2 1)) ∧
      ¬ Tendsto (fun C ↦ varY (P C) canonicalInactives 1) atTop
        (𝓝 ((1 : ℝ) * (-(2 : ℝ) * (1 + 2) + Real.exp (1 * 1) * (2 ^ 2 - 4 * 1 * 2 * 1 - 1) +
          Real.exp (2 * 1 * 1) * (2 - 1 + 2 * (2 + 1))) / (2 - 1) ^ 3)) := by
  obtain ⟨P, hPp, hPbd⟩ := exists_param_prop (fun C ↦ logisticInact C 1 2 1) 2 1 ((1 : ℝ) < ·) 2
    (by norm_num) (fun _ hC ↦ continuousOn_logisticInact le_rfl (by simpa using hC) (by norm_num))
    (fun _ hC s _ ↦ logisticInact_nonneg le_rfl (by simpa using hC) one_pos (by norm_num) s)
    (by norm_num)
  have hlim := (tendsto_logistic_atTop_C P (fun _ ↦ canonicalSpreaders)
    (fun _ ↦ canonicalInactives) (r := 1) (rho := 2) (j := 1) one_pos (by norm_num) le_rfl
    one_pos (by simpa using hPbd)).2.2.2.1
  refine ⟨P, hPp, hPbd, hlim, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim hbad
  rw [logisticV31_apply, Nat.cast_one] at heq; norm_num at heq; linarith [Real.exp_pos (2 : ℝ)]

end LogisticErrata
end LogisticCase

/-! ### 2. Case (iv): Extended Logistic growth curve -/

section ExtLogisticCase

/-- Auxiliary parameter `D₀(N, ε, j) = 2 ε j + N (1 - ε)` for the extended logistic model. -/
def extLogisticD0 (N eps : ℝ) (j : ℕ) : ℝ := 2 * eps * (j : ℝ) + N * (1 - eps)
theorem extLogisticD0_def (N eps : ℝ) :
    extLogisticD0 N eps = fun j : ℕ ↦ 2 * eps * (j : ℝ) + N * (1 - eps) := by rfl
@[simp, grind =] theorem extLogisticD0_apply (N eps : ℝ) (j : ℕ) :
    extLogisticD0 N eps j = 2 * eps * (j : ℝ) + N * (1 - eps) := by rfl

/-- Automatic positivity of `D₀ = (1 + ε) j + (1 - ε) (N - j)` whenever `1 ≤ j < N` and
`-1 < ε ≤ 1`. -/
theorem extLogisticD0_pos_of_le_one {N eps : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (heps1 : eps ≤ 1) : 0 < extLogisticD0 N eps j := by
  rw [extLogisticD0_apply, show 2 * eps * (j : ℝ) + N * (1 - eps) =
      (1 + eps) * (j : ℝ) + (1 - eps) * (N - (j : ℝ)) by ring]
  have h1 : 0 < (1 + eps) * (j : ℝ) := mul_pos (by linarith) (by exact_mod_cast hj)
  have h2 : 0 ≤ (1 - eps) * (N - (j : ℝ)) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Per-capita inactivity intensity for the extended logistic growth curve (Case (iv)). -/
noncomputable def extLogisticInact (N eps rho : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (1 + eps) ^ 2 * (N - (j : ℝ)) * extLogisticD0 N eps j * Real.exp ((1 + eps) * t) /
    ((rho - 1) * (2 * eps * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t)) *
      ((eps - 1) * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t)))
theorem extLogisticInact_def (N eps rho : ℝ) (j : ℕ) : extLogisticInact N eps rho j = fun t ↦
    (1 + eps) ^ 2 * (N - (j : ℝ)) * extLogisticD0 N eps j * Real.exp ((1 + eps) * t) /
      ((rho - 1) * (2 * eps * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t)) *
        ((eps - 1) * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t))) := by rfl
@[simp, grind =] theorem extLogisticInact_apply (N eps rho : ℝ) (j : ℕ) (t : ℝ) :
    extLogisticInact N eps rho j t =
      (1 + eps) ^ 2 * (N - (j : ℝ)) * extLogisticD0 N eps j * Real.exp ((1 + eps) * t) /
        ((rho - 1) * (2 * eps * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t)) *
          ((eps - 1) * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t))) := by rfl

/-- True cumulative inactivity intensity `M^{(el)}(t)` for the extended logistic model (fixing the
reversed numerator sign in Eq. L1155). -/
noncomputable def extLogisticCumInact (N eps rho : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  1 / (rho - 1) * Real.log
    (((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
      (2 * eps * (j : ℝ) * (N - (j : ℝ)) +
        Real.exp ((1 + eps) * t) * (j : ℝ) * extLogisticD0 N eps j))
theorem extLogisticCumInact_def (N eps rho : ℝ) (j : ℕ) : extLogisticCumInact N eps rho j = fun t ↦
    1 / (rho - 1) * Real.log
      (((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
        (2 * eps * (j : ℝ) * (N - (j : ℝ)) +
          Real.exp ((1 + eps) * t) * (j : ℝ) * extLogisticD0 N eps j)) := by rfl
@[simp, grind =] theorem extLogisticCumInact_apply (N eps rho : ℝ) (j : ℕ) (t : ℝ) :
    extLogisticCumInact N eps rho j t = 1 / (rho - 1) * Real.log
      (((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
        (2 * eps * (j : ℝ) * (N - (j : ℝ)) +
          Real.exp ((1 + eps) * t) * (j : ℝ) * extLogisticD0 N eps j)) := by rfl

/-- Eq. L1151: extended logistic conditional mean `m_X^{(el)}(t; j)`. -/
noncomputable def extLogisticMeanX (N eps : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
    (2 * eps * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * extLogisticD0 N eps j)
theorem extLogisticMeanX_def (N eps : ℝ) (j : ℕ) : extLogisticMeanX N eps j = fun t ↦
    ((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
      (2 * eps * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * extLogisticD0 N eps j) := by rfl
@[simp, grind =] theorem extLogisticMeanX_apply (N eps : ℝ) (j : ℕ) (t : ℝ) :
    extLogisticMeanX N eps j t =
      ((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
        (2 * eps * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * extLogisticD0 N eps j) := by rfl

/-- Table 6 (L1329–L1330): variance limit `𝒱_{4,1}(t; j)` (`ε → 1`). -/
noncomputable def extLogisticV41 (N rho t : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) / ((rho - 1) ^ 3 * (N + (j : ℝ) * (Real.exp (2 * t) - 1)) ^ 2) *
    ((Real.exp (2 * t) - 1) * (N - (j : ℝ)) * (1 + rho) *
        ((N - (j : ℝ)) * rho + Real.exp (2 * t) * (N + (j : ℝ) * rho)) +
      4 * Real.exp (2 * t) * N * ((Real.exp (2 * t) - 1) * (j : ℝ) + N) * rho *
        (-2 * t + Real.log (((Real.exp (2 * t) - 1) * (j : ℝ) + N) / N)))
theorem extLogisticV41_def (N rho t : ℝ) : extLogisticV41 N rho t = fun j : ℕ ↦
    (j : ℝ) / ((rho - 1) ^ 3 * (N + (j : ℝ) * (Real.exp (2 * t) - 1)) ^ 2) *
      ((Real.exp (2 * t) - 1) * (N - (j : ℝ)) * (1 + rho) *
          ((N - (j : ℝ)) * rho + Real.exp (2 * t) * (N + (j : ℝ) * rho)) +
        4 * Real.exp (2 * t) * N * ((Real.exp (2 * t) - 1) * (j : ℝ) + N) * rho *
          (-2 * t + Real.log (((Real.exp (2 * t) - 1) * (j : ℝ) + N) / N))) := by rfl
@[simp, grind =] theorem extLogisticV41_apply (N rho t : ℝ) (j : ℕ) : extLogisticV41 N rho t j =
    (j : ℝ) / ((rho - 1) ^ 3 * (N + (j : ℝ) * (Real.exp (2 * t) - 1)) ^ 2) *
      ((Real.exp (2 * t) - 1) * (N - (j : ℝ)) * (1 + rho) *
          ((N - (j : ℝ)) * rho + Real.exp (2 * t) * (N + (j : ℝ) * rho)) +
        4 * Real.exp (2 * t) * N * ((Real.exp (2 * t) - 1) * (j : ℝ) + N) * rho *
          (-2 * t + Real.log (((Real.exp (2 * t) - 1) * (j : ℝ) + N) / N))) := by rfl

private lemma extLogisticDen1_eq (N eps : ℝ) (j : ℕ) (t : ℝ) :
    2 * eps * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t) =
      N * (1 + eps) + (Real.exp ((1 + eps) * t) - 1) * extLogisticD0 N eps j := by
  rw [extLogisticD0_apply]; ring

private lemma extLogisticDen2_eq (N eps : ℝ) (j : ℕ) (t : ℝ) :
    (eps - 1) * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t) =
      (j : ℝ) * (1 + eps) + (Real.exp ((1 + eps) * t) - 1) * extLogisticD0 N eps j := by
  rw [extLogisticD0_apply]; ring

theorem extLogisticDen1_pos {N eps : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N) (heps : -1 < eps)
    (hD0 : 0 < extLogisticD0 N eps j) {t : ℝ} (ht : 0 ≤ t) :
    0 < 2 * eps * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t) := by
  rw [extLogisticDen1_eq]
  have hN_pos : 0 < N := lt_trans (by exact_mod_cast hj : (0 : ℝ) < j) hN
  have he1 : 0 ≤ Real.exp ((1 + eps) * t) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by linarith) ht))
  nlinarith [mul_pos hN_pos (show 0 < 1 + eps by linarith), mul_nonneg he1 hD0.le]

theorem extLogisticDen2_pos {N eps : ℝ} {j : ℕ} (hj : 1 ≤ j) (heps : -1 < eps)
    (hD0 : 0 < extLogisticD0 N eps j) {t : ℝ} (ht : 0 ≤ t) :
    0 < (eps - 1) * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t) := by
  rw [extLogisticDen2_eq]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have he1 : 0 ≤ Real.exp ((1 + eps) * t) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by linarith) ht))
  nlinarith [mul_pos hj_pos (show 0 < 1 + eps by linarith), mul_nonneg he1 hD0.le]

theorem extLogisticInact_pos {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hrho : 1 < rho) (hD0 : 0 < extLogisticD0 N eps j) {t : ℝ} (ht : 0 ≤ t) :
    0 < extLogisticInact N eps rho j t := by
  rw [extLogisticInact_apply]
  exact div_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (sub_pos.mpr hN)) hD0)
    (Real.exp_pos _)) (mul_pos (mul_pos (sub_pos.mpr hrho) (extLogisticDen1_pos hj hN heps hD0 ht))
      (extLogisticDen2_pos hj heps hD0 ht))

theorem extLogisticInact_nonneg {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hrho : 1 < rho) (hD0 : 0 < extLogisticD0 N eps j) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ extLogisticInact N eps rho j t :=
  (extLogisticInact_pos hj hN heps hrho hD0 ht).le

theorem continuousOn_extLogisticInact {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hrho : 1 < rho) (hD0 : 0 < extLogisticD0 N eps j) :
    ContinuousOn (extLogisticInact N eps rho j) (Set.Ici 0) := by
  rw [extLogisticInact_def]
  have hnum : Continuous fun t : ℝ ↦
      (1 + eps) ^ 2 * (N - (j : ℝ)) * extLogisticD0 N eps j * Real.exp ((1 + eps) * t) := by
    fun_prop
  have hden : Continuous fun t : ℝ ↦
      (rho - 1) * (2 * eps * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t)) *
        ((eps - 1) * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t)) := by
    fun_prop
  exact hnum.continuousOn.div hden.continuousOn fun t ht ↦
    mul_ne_zero (mul_ne_zero (sub_pos.mpr hrho).ne' (extLogisticDen1_pos hj hN heps hD0 ht).ne')
      (extLogisticDen2_pos hj heps hD0 ht).ne'

private lemma extLogistic_hyp {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hrho : 1 < rho) (hD0 : 0 < extLogisticD0 N eps j) :
    ContinuousOn (extLogisticInact N eps rho j) (Set.Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ extLogisticInact N eps rho j s :=
  ⟨continuousOn_extLogisticInact hj hN heps hrho hD0,
    fun _ hs ↦ extLogisticInact_nonneg hj hN heps hrho hD0 hs⟩

private lemma extLogistic_ratio_eq (N eps : ℝ) (j : ℕ) (t : ℝ) :
    ((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
      (2 * eps * (j : ℝ) * (N - (j : ℝ)) +
        Real.exp ((1 + eps) * t) * (j : ℝ) * extLogisticD0 N eps j) =
      (N * ((eps - 1) * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * t))) /
        ((j : ℝ) * (2 * eps * (N - (j : ℝ)) +
          extLogisticD0 N eps j * Real.exp ((1 + eps) * t))) := by congr 1 <;> ring

private lemma extLogistic_ratio_pos {N eps : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hD0 : 0 < extLogisticD0 N eps j) {t : ℝ} (ht : 0 ≤ t) :
    0 < ((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
      (2 * eps * (j : ℝ) * (N - (j : ℝ)) +
        Real.exp ((1 + eps) * t) * (j : ℝ) * extLogisticD0 N eps j) := by
  rw [extLogistic_ratio_eq]; have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  exact div_pos (mul_pos (lt_trans hj_pos hN) (extLogisticDen2_pos hj heps hD0 ht))
    (mul_pos hj_pos (extLogisticDen1_pos hj hN heps hD0 ht))

/-- Exact cumulative inactivity intensity for the extended logistic model on `[0, ∞)` (repaired
sign relative to Eq. L1155). -/
theorem cumInact_extLogistic {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hrho : 1 < rho) (hD0 : 0 < extLogisticD0 N eps j) {t : ℝ} (ht : 0 ≤ t) :
    cumInact (extLogisticInact N eps rho j) t = extLogisticCumInact N eps rho j t := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hN_pos : 0 < N := lt_trans hj_pos hN
  let G : ℝ → ℝ := fun s ↦ 1 / (rho - 1) * (Real.log (N / (j : ℝ)) +
    Real.log ((eps - 1) * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * s)) -
    Real.log (2 * eps * (N - (j : ℝ)) + extLogisticD0 N eps j * Real.exp ((1 + eps) * s)))
  have hG_eq : ∀ s ≥ 0, G s = extLogisticCumInact N eps rho j s := fun s hs ↦ by
    have hd1 := extLogisticDen1_pos hj hN heps hD0 hs
    have hd2 := extLogisticDen2_pos hj heps hD0 hs
    rw [extLogisticCumInact_apply, extLogistic_ratio_eq]; dsimp [G]; congr 1
    rw [Real.log_div (mul_pos hN_pos hd2).ne' (mul_pos hj_pos hd1).ne',
      Real.log_mul hN_pos.ne' hd2.ne', Real.log_mul hj_pos.ne' hd1.ne',
      Real.log_div hN_pos.ne' hj_pos.ne']; ring
  have hG0 : G 0 = 0 := by
    rw [hG_eq 0 le_rfl, extLogisticCumInact_apply, extLogistic_ratio_eq,
      extLogisticDen1_eq, extLogisticDen2_eq]
    simp only [mul_zero, Real.exp_zero, sub_self, zero_mul, add_zero]
    have h1 : N * ((j : ℝ) * (1 + eps)) / ((j : ℝ) * (N * (1 + eps))) = 1 := by
      have h1e : 1 + eps ≠ 0 := by linarith
      have hN0 := hN_pos.ne'; have hj0 := hj_pos.ne'; field_simp [h1e, hN0, hj0]
    rw [h1, Real.log_one, mul_zero]
  rw [← hG_eq t ht]
  refine cumInact_eq_on_Ici G (continuousOn_extLogisticInact hj hN heps hrho hD0) hG0
    (fun s hs ↦ ?_) ht
  have hd1 := extLogisticDen1_pos hj hN heps hD0 hs
  have hd2 := extLogisticDen2_pos hj heps hD0 hs
  have he : HasDerivAt (fun τ ↦ Real.exp ((1 + eps) * τ))
      ((1 + eps) * Real.exp ((1 + eps) * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (1 + eps)).exp
  have h1 := ((he.const_mul (extLogisticD0 N eps j)).const_add _).log hd1.ne'
  have h2 := ((he.const_mul (extLogisticD0 N eps j)).const_add _).log hd2.ne'
  have hsub := ((hasDerivAt_const s (Real.log (N / (j : ℝ)))).add h2).sub h1
  refine (hsub.const_mul (1 / (rho - 1))).hasDerivWithinAt.congr_deriv ?_
  rw [extLogisticInact_apply]
  have hr1 := (sub_pos.mpr hrho).ne'; have hd10 := hd1.ne'; have hd20 := hd2.ne'
  set D0 := extLogisticD0 N eps j
  set A := 2 * eps * (N - (j : ℝ)) + D0 * Real.exp ((1 + eps) * s)
  set B := (eps - 1) * (N - (j : ℝ)) + D0 * Real.exp ((1 + eps) * s)
  field_simp [hr1, hd10, hd20]; dsimp [A, B]; ring

/-- Exponential identity for the extended logistic cumulative intensity on `[0, ∞)`. -/
theorem exp_extLogisticCumInact {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hrho : 1 < rho) (hD0 : 0 < extLogisticD0 N eps j) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((rho - 1) * cumInact (extLogisticInact N eps rho j) t) =
      extLogisticMeanX N eps j t / (j : ℝ) := by
  rw [cumInact_extLogistic hj hN heps hrho hD0 ht, extLogisticCumInact_apply, ← mul_assoc,
    mul_one_div_cancel (sub_pos.mpr hrho).ne', one_mul,
    Real.exp_log (extLogistic_ratio_pos hj hN heps hD0 ht), extLogisticMeanX_apply]
  have hden : 2 * eps * (j : ℝ) * (N - (j : ℝ)) +
      Real.exp ((1 + eps) * t) * (j : ℝ) * extLogisticD0 N eps j =
      (j : ℝ) * (2 * eps * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * extLogisticD0 N eps j) := by
    ring
  rw [hden, div_div, mul_comm (j : ℝ)]

section ExtLogisticMoments

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X Y : ℝ → Ω → ℕ)

/-- Eq. L1151: extended logistic conditional mean `m_X(t; j) = m_X^{(el)}(t; j)`. -/
theorem meanX_extLogistic {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hrho : 1 < rho) (hD0 : 0 < extLogisticD0 N eps j)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * extLogisticInact N eps rho j s)
      (extLogisticInact N eps rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = extLogisticMeanX N eps j t := by
  obtain ⟨hc, hnn⟩ := extLogistic_hyp hj hN heps hrho hD0
  rw [meanX_prop P X Y (rho := rho) (by linarith) hc hnn j ht,
    exp_extLogisticCumInact hj hN heps hrho hD0 ht,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Extended logistic conditional mean `m_Y(t; j) = (m_X^{(el)}(t; j) - j) / (ρ - 1)`. -/
theorem meanY_extLogistic {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hrho : 1 < rho) (hD0 : 0 < extLogisticD0 N eps j)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * extLogisticInact N eps rho j s)
      (extLogisticInact N eps rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = (extLogisticMeanX N eps j t - (j : ℝ)) / (rho - 1) := by
  obtain ⟨hc, hnn⟩ := extLogistic_hyp hj hN heps hrho hD0
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hr1 := (sub_pos.mpr hrho).ne'
  rw [meanY_prop P X Y (rho := rho) (by linarith) hc hnn j ht, ite_rho_ne hrho.ne',
    exp_extLogisticCumInact hj hN heps hrho hD0 ht]; field_simp [hj0, hr1]

/-- Extended logistic conditional variance `Var_X(t; j)` for `t ≥ 0`. -/
theorem varX_extLogistic {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hrho : 1 < rho) (hD0 : 0 < extLogisticD0 N eps j)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * extLogisticInact N eps rho j s)
      (extLogisticInact N eps rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = (rho + 1) / ((j : ℝ) * (rho - 1)) * extLogisticMeanX N eps j t *
      (extLogisticMeanX N eps j t - (j : ℝ)) := by
  obtain ⟨hc, hnn⟩ := extLogistic_hyp hj hN heps hrho hD0
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hr1 := (sub_pos.mpr hrho).ne'
  rw [varX_prop P X Y (rho := rho) (by linarith) hc hnn j ht, ite_rho_ne hrho.ne',
    exp_extLogisticCumInact hj hN heps hrho hD0 ht]; field_simp [hj0, hr1]

/-- Table 3 (L1185): exact extended logistic Fano factor `D_X(t; j)`. -/
theorem fanoX_extLogistic {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N)
    (heps : -1 < eps) (hrho : 1 < rho) (hD0 : 0 < extLogisticD0 N eps j)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * extLogisticInact N eps rho j s)
      (extLogisticInact N eps rho j) j] {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t = (Real.exp ((1 + eps) * t) - 1) * (N - (j : ℝ)) * (rho + 1) *
        extLogisticD0 N eps j /
      ((j : ℝ) * (2 * eps * (N - (j : ℝ)) +
        Real.exp ((1 + eps) * t) * extLogisticD0 N eps j) * (rho - 1)) := by
  obtain ⟨hc, hnn⟩ := extLogistic_hyp hj hN heps hrho hD0
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1 : rho - 1 ≠ 0 := (sub_pos.mpr hrho).ne'
  have hd1 : 2 * eps * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * extLogisticD0 N eps j ≠ 0 := by
    simpa [mul_comm (Real.exp _)] using (extLogisticDen1_pos hj hN heps hD0 ht).ne'
  rw [fanoX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hrho.ne',
    exp_extLogisticCumInact hj hN heps hrho hD0 ht, extLogisticMeanX_apply]
  set D0 := extLogisticD0 N eps j
  set A := 2 * eps * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * D0
  field_simp [hj0, hr1, hd1]; dsimp [A, D0]; rw [extLogisticD0_apply]; ring

end ExtLogisticMoments

section ExtLogisticLimits

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Table 5 (L1300): extended logistic time limit `t → +∞`, giving exact finite `Var_Y` limit
`logisticV31Inf N rho j`. -/
theorem tendsto_extLogistic_atTop_t (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {N eps rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N) (heps : -1 < eps) (hrho : 1 < rho)
    (hD0 : 0 < extLogisticD0 N eps j)
    [hp : IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * extLogisticInact N eps rho j s)
      (extLogisticInact N eps rho j) j] :
    Tendsto (meanX P X) atTop (𝓝 N) ∧
    Tendsto (meanY P Y) atTop (𝓝 ((N - (j : ℝ)) / (rho - 1))) ∧
    Tendsto (varX P X) atTop (𝓝 (N * (N - (j : ℝ)) * (1 + rho) / ((j : ℝ) * (rho - 1)))) ∧
    Tendsto (varY P Y) atTop (𝓝 (logisticV31Inf N rho j)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hN_pos : 0 < N := lt_trans hj_pos hN
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 + eps) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hnum : Tendsto (fun t : ℝ ↦ (eps - 1) * N * (N - (j : ℝ)) * Real.exp (-(1 + eps) * t) +
      N * extLogisticD0 N eps j) atTop (𝓝 (N * extLogisticD0 N eps j)) := by
    simpa only [mul_zero, zero_add] using
      (hexp.const_mul ((eps - 1) * N * (N - (j : ℝ)))).add_const (N * extLogisticD0 N eps j)
  have hden : Tendsto (fun t : ℝ ↦ 2 * eps * (j : ℝ) * (N - (j : ℝ)) * Real.exp (-(1 + eps) * t) +
      (j : ℝ) * extLogisticD0 N eps j) atTop (𝓝 ((j : ℝ) * extLogisticD0 N eps j)) := by
    simpa only [mul_zero, zero_add] using
      (hexp.const_mul (2 * eps * (j : ℝ) * (N - (j : ℝ)))).add_const
        ((j : ℝ) * extLogisticD0 N eps j)
  have hq : Tendsto (fun t : ℝ ↦
      ((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
        (2 * eps * (j : ℝ) * (N - (j : ℝ)) +
          Real.exp ((1 + eps) * t) * (j : ℝ) * extLogisticD0 N eps j)) atTop (𝓝 (N / (j : ℝ))) := by
    refine (tendsto_lim_eq (hnum.div hden (mul_pos hj_pos hD0).ne')
      (by have := hD0.ne'; field_simp)).congr fun t ↦ ?_
    dsimp only [Pi.div_apply]; have he := Real.exp_ne_zero ((1 + eps) * t)
    rw [show -(1 + eps) * t = -((1 + eps) * t) by ring, Real.exp_neg]; field_simp [he]
  have hM : Tendsto (cumInact (extLogisticInact N eps rho j)) atTop
      (𝓝 (1 / (rho - 1) * Real.log (N / (j : ℝ)))) :=
    ((hq.log (div_pos hN_pos hj_pos).ne').const_mul (1 / (rho - 1))).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
        (cumInact_extLogistic hj hN heps hrho hD0 ht).symm)
  have h := tendsto_logistic_of_cumInact_log_Cj (fun _ ↦ P) (fun _ ↦ X) (fun _ ↦ Y)
    (fun _ ↦ extLogisticInact N eps rho j) id hj hN hrho
    (Filter.Eventually.of_forall fun _ ↦ continuousOn_extLogisticInact hj hN heps hrho hD0)
    (Filter.Eventually.of_forall fun _ _ hs ↦ extLogisticInact_nonneg hj hN heps hrho hD0 hs)
    (eventually_ge_atTop 0) (Filter.Eventually.of_forall fun _ ↦ hp) hM
  refine ⟨h.1, h.2.1, tendsto_lim_eq h.2.2.1 ?_, h.2.2.2.1⟩
  have hj0 := hj_pos.ne'; have hr1 := (sub_pos.mpr hrho).ne'; field_simp [hj0, hr1]; ring

/-- Table 5 (L1301) & Table 6 (L1329–L1330): extended logistic parameter limit `ε → 1` (`t > 0`),
recovering `𝒱_{4,1}(t; j)` verbatim. -/
theorem tendsto_extLogistic_nhds_one_eps (P : ℝ → Measure Ω)
    [∀ eps, IsProbabilityMeasure (P eps)] (X Y : ℝ → ℝ → Ω → ℕ)
    {N rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N) (hrho : 1 < rho) {t : ℝ} (ht : 0 < t)
    (hproc : ∀ eps, -1 < eps → 0 < extLogisticD0 N eps j →
      IsTwoDimBirthDeathProcess (P eps) (X eps) (Y eps)
        (fun s ↦ rho * extLogisticInact N eps rho j s) (extLogisticInact N eps rho j) j) :
    Tendsto (fun eps ↦ meanX (P eps) (X eps) t) (𝓝 1)
        (𝓝 ((j : ℝ) * N * Real.exp (2 * t) / ((Real.exp (2 * t) - 1) * (j : ℝ) + N))) ∧
    Tendsto (fun eps ↦ meanY (P eps) (Y eps) t) (𝓝 1)
        (𝓝 ((Real.exp (2 * t) - 1) * (j : ℝ) * (N - (j : ℝ)) /
          ((rho - 1) * (N + (j : ℝ) * (Real.exp (2 * t) - 1))))) ∧
    Tendsto (fun eps ↦ varX (P eps) (X eps) t) (𝓝 1)
        (𝓝 (Real.exp (2 * t) * (Real.exp (2 * t) - 1) * (j : ℝ) * N * (N - (j : ℝ)) * (1 + rho) /
          ((rho - 1) * ((Real.exp (2 * t) - 1) * (j : ℝ) + N) ^ 2))) ∧
    Tendsto (fun eps ↦ varY (P eps) (Y eps) t) (𝓝 1) (𝓝 (extLogisticV41 N rho t j)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hN_pos : 0 < N := lt_trans hj_pos hN; have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hD0_1 : 0 < extLogisticD0 N 1 j := by rw [extLogisticD0_apply]; linarith
  have hD0_cont : Continuous fun eps : ℝ ↦ extLogisticD0 N eps j := by
    simp_rw [extLogisticD0_apply]; fun_prop
  have hev : ∀ᶠ eps in 𝓝 (1 : ℝ), -1 < eps ∧ 0 < extLogisticD0 N eps j :=
    Filter.Eventually.and (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))
      (hD0_cont.continuousAt.eventually (Ioi_mem_nhds hD0_1))
  let D : ℝ := N + (j : ℝ) * (Real.exp (2 * t) - 1)
  have he2t_gt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  let u : ℝ := N * Real.exp (2 * t) / D
  have hu_gt : 1 < u := by dsimp [u, D]; rw [one_lt_div hD_pos]; nlinarith
  have hM : Tendsto (fun eps ↦ cumInact (extLogisticInact N eps rho j) t) (𝓝 1)
      (𝓝 (1 / (rho - 1) * Real.log u)) := by
    have hnum_c : Continuous fun eps : ℝ ↦
        (eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j := by
      simp_rw [extLogisticD0_apply]; fun_prop
    have hden_c : Continuous fun eps : ℝ ↦
        2 * eps * (j : ℝ) * (N - (j : ℝ)) +
          Real.exp ((1 + eps) * t) * (j : ℝ) * extLogisticD0 N eps j := by
      simp_rw [extLogisticD0_apply]; fun_prop
    have hden1 : 2 * (1 : ℝ) * (j : ℝ) * (N - (j : ℝ)) +
        Real.exp ((1 + 1) * t) * (j : ℝ) * extLogisticD0 N 1 j = 2 * (j : ℝ) * D := by
      rw [extLogisticD0_apply]; dsimp [D]; ring_nf
    have hnum1 : ((1 : ℝ) - 1) * N * (N - (j : ℝ)) +
        Real.exp ((1 + 1) * t) * N * extLogisticD0 N 1 j =
        2 * (j : ℝ) * (N * Real.exp (2 * t)) := by rw [extLogisticD0_apply]; ring_nf
    have hq : Tendsto (fun eps : ℝ ↦
        ((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
          (2 * eps * (j : ℝ) * (N - (j : ℝ)) +
            Real.exp ((1 + eps) * t) * (j : ℝ) * extLogisticD0 N eps j)) (𝓝 1) (𝓝 u) := by
      refine tendsto_lim_eq
        ((hnum_c.tendsto 1).div (hden_c.tendsto 1) (by rw [hden1]; positivity)) ?_
      rw [hnum1, hden1]; dsimp [u]; field_simp [hj_pos.ne', hD_pos.ne']
    exact ((hq.log (by linarith)).const_mul (1 / (rho - 1))).congr' (hev.mono fun _ ⟨h1, h2⟩ ↦
      (cumInact_extLogistic hj hN h1 hrho h2 ht.le).symm)
  have hb := tendsto_prop_moments_of_tendsto_pos (F := 𝓝 1) P X Y
    (fun eps ↦ extLogisticInact N eps rho j) (fun _ ↦ t) hrho
    (mul_pos (one_div_pos.mpr hr1) (Real.log_pos hu_gt)) hj
    (hev.mono fun _ ⟨h1, h2⟩ ↦ continuousOn_extLogisticInact hj hN h1 hrho h2)
    (hev.mono fun _ ⟨h1, h2⟩ _ hs ↦ extLogisticInact_nonneg hj hN h1 hrho h2 hs)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    (hev.mono fun eps ⟨h1, h2⟩ ↦ hproc eps h1 h2) hM
  have hL : (rho - 1) * (1 / (rho - 1) * Real.log u) = Real.log u := by field_simp [hr1.ne']
  have he1 : Real.exp ((rho - 1) * (1 / (rho - 1) * Real.log u)) = u := by
    rw [hL, Real.exp_log (by linarith)]
  have he2 : Real.exp (2 * ((rho - 1) * (1 / (rho - 1) * Real.log u))) = u ^ 2 := by
    rw [exp_two_mul_eq, he1]
  have hD_eq : (Real.exp (2 * t) - 1) * (j : ℝ) + N = D := by dsimp [D]; ring
  have hlog_u : Real.log u = -(-2 * t + Real.log (((Real.exp (2 * t) - 1) * (j : ℝ) + N) / N)) := by
    rw [hD_eq, Real.log_div hD_pos.ne' hN_pos.ne']
    dsimp [u]; rw [Real.log_div (mul_pos hN_pos (Real.exp_pos _)).ne' hD_pos.ne',
      Real.log_mul hN_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hD0 := hD_pos.ne'; have hr10 := hr1.ne'
  refine ⟨tendsto_lim_eq hb.1 (by rw [he1, hD_eq]; dsimp [u]; ring),
    tendsto_lim_eq hb.2.1 (by rw [he1]; dsimp [u, D] at *; field_simp [hD0, hr10]; ring),
    tendsto_lim_eq hb.2.2.1 (by rw [he1, hD_eq]; dsimp [u, D] at *; field_simp [hD0, hr10]; ring),
    tendsto_lim_eq hb.2.2.2.1 (by
      dsimp only; rw [he2, he1, hL, hlog_u, extLogisticV41_apply]
      set K := -2 * t + Real.log (((Real.exp (2 * t) - 1) * (j : ℝ) + N) / N)
      rw [hD_eq]; dsimp [u, D] at *; field_simp [hD0, hr10]; ring)⟩

/-- Table 5 (L1302): extended logistic parameter limit `ε → (-1)⁺` (`t > 0`), confirming the exact
limits of `m_X`, `m_Y`, `Var_X`, and a finite limit for `Var_Y`. -/
theorem tendsto_extLogistic_nhdsGT_neg_one_eps (P : ℝ → Measure Ω)
    [∀ eps, IsProbabilityMeasure (P eps)] (X Y : ℝ → ℝ → Ω → ℕ)
    {N rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hN : (j : ℝ) < N) (hrho : 1 < rho) {t : ℝ} (ht : 0 < t)
    (hproc : ∀ eps, -1 < eps → 0 < extLogisticD0 N eps j →
      IsTwoDimBirthDeathProcess (P eps) (X eps) (Y eps)
        (fun s ↦ rho * extLogisticInact N eps rho j s) (extLogisticInact N eps rho j) j) :
    Tendsto (fun eps ↦ meanX (P eps) (X eps) t) (𝓝[>] (-1))
        (𝓝 (N * ((j : ℝ) - 2 * (j : ℝ) * t + 2 * N * t) /
          (N - 2 * (j : ℝ) * t + 2 * N * t))) ∧
    Tendsto (fun eps ↦ meanY (P eps) (Y eps) t) (𝓝[>] (-1))
        (𝓝 (2 * (N - (j : ℝ)) ^ 2 * t / ((rho - 1) * (N - 2 * (j : ℝ) * t + 2 * N * t)))) ∧
    Tendsto (fun eps ↦ varX (P eps) (X eps) t) (𝓝[>] (-1))
        (𝓝 (2 * (N - (j : ℝ)) ^ 2 * N * (1 + rho) * t * (2 * N * t - (j : ℝ) * (2 * t - 1)) /
          ((j : ℝ) * (rho - 1) * (N - 2 * (j : ℝ) * t + 2 * N * t) ^ 2))) ∧
    ∃ L : ℝ, Tendsto (fun eps ↦ varY (P eps) (Y eps) t) (𝓝[>] (-1)) (𝓝 L) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hD0_m1 : 0 < extLogisticD0 N (-1) j := by rw [extLogisticD0_apply]; linarith
  have hD0_cont : Continuous fun eps : ℝ ↦ extLogisticD0 N eps j := by
    simp_rw [extLogisticD0_apply]; fun_prop
  have hev_m1 : ∀ᶠ eps in 𝓝[>] (-1 : ℝ), -1 < eps := self_mem_nhdsWithin
  have hev : ∀ᶠ eps in 𝓝[>] (-1 : ℝ), -1 < eps ∧ 0 < extLogisticD0 N eps j :=
    hev_m1.and ((hD0_cont.continuousAt.eventually
      (Ioi_mem_nhds hD0_m1)).filter_mono nhdsWithin_le_nhds)
  have hdelta : Tendsto (fun eps : ℝ ↦ 1 + eps) (𝓝[>] (-1)) (𝓝[≠] 0) := by
    have hc : Continuous fun eps : ℝ ↦ (1 : ℝ) + eps := by fun_prop
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds,
      hev_m1.mono fun x h ↦ show 1 + x ≠ 0 by linarith⟩
  have hexp_div : Tendsto (fun eps : ℝ ↦ (Real.exp ((1 + eps) * t) - 1) / (1 + eps))
      (𝓝[>] (-1)) (𝓝 t) :=
    ((Real.tendsto_exp_mul_sub_one_div t).comp hdelta).congr fun eps ↦ by
      dsimp only [Function.comp_def]; rw [mul_comm t]
  have hD0_lim : Tendsto (fun eps : ℝ ↦ extLogisticD0 N eps j) (𝓝[>] (-1))
      (𝓝 (2 * (N - (j : ℝ)))) :=
    tendsto_lim_eq ((hD0_cont.tendsto (-1)).mono_left nhdsWithin_le_nhds)
      (by rw [extLogisticD0_apply]; ring)
  let A₀ : ℝ := N - 2 * (j : ℝ) * t + 2 * N * t
  let B₀ : ℝ := (j : ℝ) - 2 * (j : ℝ) * t + 2 * N * t
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; nlinarith
  let u : ℝ := N * B₀ / ((j : ℝ) * A₀)
  have hu_gt : 1 < u := by
    dsimp [u, A₀, B₀]; rw [one_lt_div (mul_pos hj_pos hA₀_pos)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hN)]
  have hq : Tendsto (fun eps : ℝ ↦
      (N * ((j : ℝ) + ((Real.exp ((1 + eps) * t) - 1) / (1 + eps)) * extLogisticD0 N eps j)) /
        ((j : ℝ) * (N + ((Real.exp ((1 + eps) * t) - 1) / (1 + eps)) * extLogisticD0 N eps j)))
      (𝓝[>] (-1)) (𝓝 u) := by
    have hprod := hexp_div.mul hD0_lim
    refine tendsto_lim_eq (((hprod.const_add (j : ℝ)).const_mul N).div
      ((hprod.const_add N).const_mul (j : ℝ)) (by
        have : (j : ℝ) * (N + t * (2 * (N - (j : ℝ)))) = (j : ℝ) * A₀ := by dsimp [A₀]; ring
        rw [this]; exact (mul_pos hj_pos hA₀_pos).ne')) ?_
    dsimp [u, A₀, B₀]; congr 1 <;> ring
  have hM : Tendsto (fun eps ↦ cumInact (extLogisticInact N eps rho j) t) (𝓝[>] (-1))
      (𝓝 (1 / (rho - 1) * Real.log u)) := by
    refine ((hq.log (by linarith)).const_mul (1 / (rho -
      1))).congr' (hev.mono fun eps ⟨h1, h2⟩ ↦ ?_)
    dsimp only; rw [cumInact_extLogistic hj hN h1 hrho h2 ht.le, extLogisticCumInact_apply,
      extLogistic_ratio_eq, extLogisticDen1_eq, extLogisticDen2_eq]; congr 2
    have h1e : 1 + eps ≠ 0 := by linarith
    have hd1 : N * (1 + eps) + (Real.exp ((1 + eps) * t) - 1) * extLogisticD0 N eps j ≠ 0 := by
      rw [← extLogisticDen1_eq]; exact (extLogisticDen1_pos hj hN h1 h2 ht.le).ne'
    have hA_ne : N + (Real.exp ((1 + eps) * t) - 1) / (1 + eps) * extLogisticD0 N eps j ≠ 0 := by
      intro h; apply hd1; have := congr_arg (· * (1 + eps)) h
      simp only [zero_mul] at this
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ h1e] at this; linarith
    have hj0 := hj_pos.ne'; set D0 := extLogisticD0 N eps j
    field_simp [h1e, hd1, hA_ne, hj0]
  have hb := tendsto_prop_moments_of_tendsto_pos (F := 𝓝[>] (-1)) P X Y
    (fun eps ↦ extLogisticInact N eps rho j) (fun _ ↦ t) hrho
    (mul_pos (one_div_pos.mpr hr1) (Real.log_pos hu_gt)) hj
    (hev.mono fun _ ⟨h1, h2⟩ ↦ continuousOn_extLogisticInact hj hN h1 hrho h2)
    (hev.mono fun _ ⟨h1, h2⟩ _ hs ↦ extLogisticInact_nonneg hj hN h1 hrho h2 hs)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    (hev.mono fun eps ⟨h1, h2⟩ ↦ hproc eps h1 h2) hM
  have he1 : Real.exp ((rho - 1) * (1 / (rho - 1) * Real.log u)) = u := by
    rw [← mul_assoc, mul_one_div_cancel hr1.ne', one_mul, Real.exp_log (by linarith)]
  have hj0 := hj_pos.ne'; have hA0 := hA₀_pos.ne'; have hr10 := hr1.ne'
  refine ⟨tendsto_lim_eq hb.1 (by rw [he1]; dsimp [u, A₀, B₀] at *; field_simp [hj0, hA0]),
    tendsto_lim_eq hb.2.1 (by
      rw [he1]; dsimp [u, A₀, B₀] at *; set A := N - 2 * (j : ℝ) * t + 2 * N * t
      field_simp [hj0, hA0, hr10]; dsimp [A]; ring),
    tendsto_lim_eq hb.2.2.1 (by
      rw [he1]; dsimp [u, A₀, B₀] at *; set A := N - 2 * (j : ℝ) * t + 2 * N * t
      field_simp [hj0, hA0, hr10]; dsimp [A]; ring),
    ⟨_, hb.2.2.2.1⟩⟩

/-- Table 5 (L1303 with required `-1 < ε < 1` guard): extended logistic limit `N → +∞` (`t > 0`). -/
theorem tendsto_extLogistic_atTop_N (P : ℝ → Measure Ω) [∀ N, IsProbabilityMeasure (P N)]
    (X Y : ℝ → ℝ → Ω → ℕ) {eps rho : ℝ} (heps : -1 < eps) (heps1 : eps < 1) (hrho : 1 < rho)
    {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t)
    (hproc : ∀ N > (j : ℝ), IsTwoDimBirthDeathProcess (P N) (X N) (Y N)
      (fun s ↦ rho * extLogisticInact N eps rho j s) (extLogisticInact N eps rho j) j) :
    Tendsto (fun N ↦ meanX (P N) (X N) t) atTop atTop ∧
    Tendsto (fun N ↦ meanY (P N) (Y N) t) atTop atTop ∧
    Tendsto (fun N ↦ varX (P N) (X N) t) atTop atTop ∧
    Tendsto (fun N ↦ varY (P N) (Y N) t) atTop atTop := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have he1 : 0 < Real.exp ((1 + eps) * t) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by linarith) ht))
  have hD0_top : Tendsto (fun N : ℝ ↦ extLogisticD0 N eps j) atTop atTop := by
    have : (fun N : ℝ ↦ extLogisticD0 N eps j) = fun N ↦ 2 * eps * (j : ℝ) + N * (1 - eps) := by
      ext N; exact extLogisticD0_apply N eps j
    rw [this]; exact tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const (sub_pos.mpr heps1))
  have hB_top : Tendsto (fun N : ℝ ↦
      (j : ℝ) * (1 + eps) + (Real.exp ((1 + eps) * t) - 1) * extLogisticD0 N eps j) atTop atTop :=
    tendsto_const_nhds.add_atTop (hD0_top.const_mul_atTop he1)
  have hD0_div : Tendsto (fun N : ℝ ↦ extLogisticD0 N eps j / N) atTop (𝓝 (1 - eps)) := by
    have h0 : Tendsto (fun N : ℝ ↦ 2 * eps * (j : ℝ) / N + (1 - eps)) atTop (𝓝 (1 - eps)) := by
      simpa only [zero_add, id_eq] using
        ((tendsto_const_nhds (x := 2 * eps * (j : ℝ))).div_atTop tendsto_id).add_const (1 - eps)
    exact h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun N hN ↦ by
      dsimp only; rw [extLogisticD0_apply]; field_simp [hN.ne'])
  let c₀ : ℝ := (1 + eps) + (Real.exp ((1 + eps) * t) - 1) * (1 - eps)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; nlinarith
  have hA_div : Tendsto (fun N : ℝ ↦
      ((1 + eps) + (Real.exp ((1 + eps) * t) - 1) * (extLogisticD0 N eps j / N)) * (j : ℝ))
      atTop (𝓝 (c₀ * (j : ℝ))) :=
    ((hD0_div.const_mul (Real.exp ((1 + eps) * t) - 1)).const_add (1 + eps)).mul_const (j : ℝ)
  have hq_top : Tendsto (fun N : ℝ ↦
      ((eps - 1) * N * (N - (j : ℝ)) + Real.exp ((1 + eps) * t) * N * extLogisticD0 N eps j) /
        (2 * eps * (j : ℝ) * (N - (j : ℝ)) +
          Real.exp ((1 + eps) * t) * (j : ℝ) * extLogisticD0 N eps j)) atTop atTop := by
    refine (hB_top.atTop_mul_pos (inv_pos.mpr (mul_pos hc₀_pos hj_pos))
      (hA_div.inv₀ (mul_pos hc₀_pos hj_pos).ne')).congr'
      ((eventually_gt_atTop (j : ℝ)).mono fun N hN ↦ ?_)
    dsimp only; have hN_pos : 0 < N := lt_trans hj_pos hN
    have hD0 := extLogisticD0_pos_of_le_one hj hN heps heps1.le
    rw [extLogistic_ratio_eq, extLogisticDen1_eq, extLogisticDen2_eq]
    have hd1 : N * (1 + eps) + (Real.exp ((1 + eps) * t) - 1) * extLogisticD0 N eps j ≠ 0 := by
      rw [← extLogisticDen1_eq]; exact (extLogisticDen1_pos hj hN heps hD0 ht.le).ne'
    have hj0 := hj_pos.ne'; have hN0 := hN_pos.ne'; set D0 := extLogisticD0 N eps j
    field_simp [hd1, hj0, hN0]
  have hM : Tendsto (fun N ↦ cumInact (extLogisticInact N eps rho j) t) atTop atTop :=
    ((Real.tendsto_log_atTop.comp hq_top).const_mul_atTop
      (one_div_pos.mpr (sub_pos.mpr hrho))).congr'
      ((eventually_gt_atTop (j : ℝ)).mono fun N hN ↦
        (cumInact_extLogistic hj hN heps hrho
          (extLogisticD0_pos_of_le_one hj hN heps heps1.le) ht.le).symm)
  exact tendsto_prop_atTop_of_cumInact_atTop P X Y (fun N ↦ extLogisticInact N eps rho j)
    (fun _ ↦ t) hrho hj ((eventually_gt_atTop (j : ℝ)).mono fun N hN ↦
      have hD0 := extLogisticD0_pos_of_le_one hj hN heps heps1.le
      ⟨continuousOn_extLogisticInact hj hN heps hrho hD0,
        fun _ hs ↦ extLogisticInact_nonneg hj hN heps hrho hD0 hs, ht.le, hproc N hN⟩) hM

/-- Boundary case `ε = 1` of Table 5 L1303 (`N → +∞`): `m_X, m_Y, Var_X, Var_Y` all converge to
finite logistic (`r = 2`) limits instead of `+∞`. -/
theorem tendsto_extLogistic_atTop_N_eps_one (P : ℝ → Measure Ω) [∀ N, IsProbabilityMeasure (P N)]
    (X Y : ℝ → ℝ → Ω → ℕ) {rho : ℝ} (hrho : 1 < rho) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t)
    (hproc : ∀ N > (j : ℝ), IsTwoDimBirthDeathProcess (P N) (X N) (Y N)
      (fun s ↦ rho * extLogisticInact N 1 rho j s) (extLogisticInact N 1 rho j) j) :
    Tendsto (fun N ↦ meanX (P N) (X N) t) atTop (𝓝 ((j : ℝ) * Real.exp (2 * t))) ∧
    Tendsto (fun N ↦ meanY (P N) (Y N) t) atTop
      (𝓝 ((j : ℝ) * (Real.exp (2 * t) - 1) / (rho - 1))) ∧
    Tendsto (fun N ↦ varX (P N) (X N) t) atTop
      (𝓝 ((j : ℝ) * (rho + 1) * Real.exp (2 * t) * (Real.exp (2 * t) - 1) / (rho - 1))) ∧
    Tendsto (fun N ↦ varY (P N) (Y N) t) atTop (𝓝 (logisticV31 2 t rho j)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hM : Tendsto (fun N ↦ cumInact (extLogisticInact N 1 rho j) t) atTop
      (𝓝 (2 * t / (rho - 1))) := by
    have hq : Tendsto (fun N : ℝ ↦ N / (N + (j : ℝ) * (Real.exp (2 * t) - 1)) * Real.exp (2 * t))
        atTop (𝓝 (Real.exp (2 * t))) := by
      simpa only [one_mul] using
        (tendsto_div_add_atTop ((j : ℝ) * (Real.exp (2 * t) - 1))).mul_const (Real.exp (2 * t))
    have hlog := (hq.log (Real.exp_pos _).ne').const_mul (1 / (rho - 1))
    rw [Real.log_exp] at hlog
    refine (tendsto_lim_eq hlog (by ring)).congr' ((eventually_gt_atTop (j : ℝ)).mono fun N hN ↦ ?_)
    dsimp only; have hD0 := extLogisticD0_pos_of_le_one hj hN (by norm_num : (-1 : ℝ) < 1) le_rfl
    rw [cumInact_extLogistic hj hN (by norm_num) hrho hD0 ht.le, extLogisticCumInact_apply,
      extLogisticD0_apply]; congr 2
    rw [show (1 + (1 : ℝ)) * t = 2 * t by ring]
    have hden_pos : 0 < N + (j : ℝ) * (Real.exp (2 * t) - 1) := by
      have : 0 < Real.exp (2 * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
      nlinarith
    rw [show 2 * (1 : ℝ) * (j : ℝ) * (N - (j : ℝ)) +
        Real.exp (2 * t) * (j : ℝ) * (2 * 1 * (j : ℝ) + N * (1 - 1)) =
        2 * (j : ℝ) * (N + (j : ℝ) * (Real.exp (2 * t) - 1)) by ring]
    have hj0 := hj_pos.ne'; have hd0 := hden_pos.ne'
    set D := N + (j : ℝ) * (Real.exp (2 * t) - 1)
    field_simp [hj0, hd0]; ring
  have hb := tendsto_prop_moments_of_tendsto_pos (F := atTop) P X Y
    (fun N ↦ extLogisticInact N 1 rho j) (fun _ ↦ t) hrho (div_pos (by linarith) hr1) hj
    ((eventually_gt_atTop (j : ℝ)).mono fun N hN ↦
      continuousOn_extLogisticInact hj hN (by norm_num) hrho
        (extLogisticD0_pos_of_le_one hj hN (by norm_num) le_rfl))
    ((eventually_gt_atTop (j : ℝ)).mono fun N hN _ hs ↦
      extLogisticInact_nonneg hj hN (by norm_num) hrho
        (extLogisticD0_pos_of_le_one hj hN (by norm_num) le_rfl) hs)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    ((eventually_gt_atTop (j : ℝ)).mono fun N hN ↦ hproc N hN) hM
  have hL : (rho - 1) * (2 * t / (rho - 1)) = 2 * t := mul_div_cancel₀ _ hr1.ne'
  refine ⟨tendsto_lim_eq hb.1 (by rw [hL]), tendsto_lim_eq hb.2.1 (by rw [hL]; ring),
    tendsto_lim_eq hb.2.2.1 (by rw [hL]; ring), tendsto_lim_eq hb.2.2.2.1 (by
      dsimp only; rw [hL, logisticV31_apply, show 2 * (2 * t) = 2 * 2 * t by ring]; ring)⟩

end ExtLogisticLimits

section ExtLogisticErrata

/-- **Eq. L1155 extended logistic erratum counterexample (`M^{(el)}(t)`)**: at `N = 2, ε = 0,
ρ = 2, j = 1, t = 1`, the paper's numerator `(-1) * 2 * 1 + e * 2 * (2 * (-1) - 0) < 0` produces a
negative logarithm argument, whereas the true `cumInact = log(2 - e^{-1}) > 0` and recovers
`meanX = 2 - e^{-1}`. -/
theorem erratum_extLogistic_cumInact_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * extLogisticInact 2 0 2 1 s) (extLogisticInact 2 0 2 1) 1),
      ((0 : ℝ) - 1) * 2 * (2 - 1) + Real.exp ((1 + 0) * 1) * 2 * (2 * (0 - 1) - 2 * 0 * 1) < 0 ∧
      0 < 2 * (0 : ℝ) * 1 * (2 - 1) +
        Real.exp ((1 + 0) * 1) * 1 * (2 * 0 * 1 + 2 - 0 * 2) ∧
      cumInact (extLogisticInact 2 0 2 1) 1 = Real.log (2 - Real.exp (-1)) ∧
      0 < cumInact (extLogisticInact 2 0 2 1) 1 ∧
      meanX P canonicalSpreaders 1 = 2 - Real.exp (-1) := by
  have hD0 : 0 < extLogisticD0 2 0 1 := extLogisticD0_pos_of_le_one le_rfl (by norm_num)
    (by norm_num) (by norm_num)
  refine exists_canonical_prop (by norm_num) (continuousOn_extLogisticInact le_rfl (by norm_num)
    (by norm_num) (by norm_num) hD0) (fun _ hs ↦ extLogisticInact_nonneg le_rfl (by norm_num)
    (by norm_num) (by norm_num) hD0 hs) 1 fun P _ _ ↦ ?_
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hfrac : (-2 + 4 * Real.exp 1) / (2 * Real.exp 1) = 2 - Real.exp (-1) := by
    rw [Real.exp_neg]; field_simp [he1.ne']; ring
  have hM1 : cumInact (extLogisticInact 2 0 2 1) 1 = Real.log (2 - Real.exp (-1)) := by
    rw [cumInact_extLogistic le_rfl (by norm_num) (by norm_num) (by norm_num) hD0 zero_le_one,
      extLogisticCumInact_apply, extLogisticD0_apply, Nat.cast_one]
    norm_num; rw [show (-2 + Real.exp 1 * 2 * 2) / (Real.exp 1 * 2) =
      (-2 + 4 * Real.exp 1) / (2 * Real.exp 1) by ring, hfrac]
  have hmX1 : meanX P canonicalSpreaders 1 = 2 - Real.exp (-1) := by
    rw [meanX_extLogistic P canonicalSpreaders canonicalInactives (rho := 2) le_rfl (by norm_num)
      (by norm_num) (by norm_num) hD0 zero_le_one, extLogisticMeanX_apply, extLogisticD0_apply,
      Nat.cast_one]
    norm_num; rw [show (-2 + Real.exp 1 * 2 * 2) / (Real.exp 1 * 2) =
      (-2 + 4 * Real.exp 1) / (2 * Real.exp 1) by ring, hfrac]
  have hlog_pos : 0 < Real.log (2 - Real.exp (-1)) :=
    Real.log_pos (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
  refine ⟨by norm_num; linarith, by norm_num; linarith, hM1, hM1 ▸ hlog_pos, hmX1⟩

/-- **Table 5 L1303 extended logistic erratum counterexample (missing `ε < 1` guard)**: at
`ε = 1, ρ = 2, j = 1, t = 1`, `m_X(1; 1) → e² < +∞` as `N → +∞`, so `¬ Tendsto ... atTop`. -/
theorem erratum_extLogistic_N_atTop_eps_one_counterexample :
    ∃ (P : ℝ → Measure CanonicalSpace) (_ : ∀ N, IsProbabilityMeasure (P N))
      (_ : ∀ N > (1 : ℝ), IsTwoDimBirthDeathProcess (P N) canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * extLogisticInact N 1 2 1 s) (extLogisticInact N 1 2 1) 1),
      Tendsto (fun N ↦ meanX (P N) canonicalSpreaders 1) atTop (𝓝 (Real.exp 2)) ∧
      ¬ Tendsto (fun N ↦ meanX (P N) canonicalSpreaders 1) atTop atTop := by
  obtain ⟨P, hPp, hPbd⟩ := exists_param_prop (fun N ↦ extLogisticInact N 1 2 1) 2 1 ((1 : ℝ) < ·) 2
    (by norm_num) (fun _ hN ↦ continuousOn_extLogisticInact le_rfl (by simpa using hN) (by norm_num)
      (by norm_num) (extLogisticD0_pos_of_le_one le_rfl (by simpa using hN) (by norm_num) le_rfl))
    (fun _ hN _ hs ↦ extLogisticInact_nonneg le_rfl (by simpa using hN) (by norm_num) (by norm_num)
      (extLogisticD0_pos_of_le_one le_rfl (by simpa using hN) (by norm_num) le_rfl) hs)
    (by norm_num)
  have hlim := (tendsto_extLogistic_atTop_N_eps_one P (fun _ ↦ canonicalSpreaders)
    (fun _ ↦ canonicalInactives) (rho := 2) (j := 1) (by norm_num) le_rfl one_pos
    (by simpa using hPbd)).1
  norm_num at hlim
  exact ⟨P, hPp, hPbd, hlim, not_tendsto_atTop_of_tendsto_nhds hlim⟩

end ExtLogisticErrata
end ExtLogisticCase

end Papers.arxiv_2405_06123
