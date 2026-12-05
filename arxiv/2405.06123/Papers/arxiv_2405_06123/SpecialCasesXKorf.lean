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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Special Cases for `m_X(t; j)`: Multisigmoidal Logistic & Modified Korf (`arXiv:2405.06123v1`)

This module formalizes Cases (v)–(vi) of Section 7 (`\label{Sec:special-cases}`), the
corresponding entries of Tables 3, 5, and 6 (`\label{tab:Tabella7}`, `\label{tab:Tabella8}`,
`\label{tab:Tabella10}`), and canonical `canonicalMeasure` counterexamples and sharp repairs for
all discrepancies in Cases (v)–(vi) under standard Lean axioms.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 7 (L1139–L1355):
  - Case (v) multisigmoidal logistic: Table 3 (L1159, L1168, L1187), Figure 23 (L1269),
    Table 5 (L1304–L1307).
  - Case (vi) modified Korf: Table 3 (L1169, L1189–L1192), Table 5 (L1308–L1312),
    Table 6 (L1331–L1333, L1342–L1343, L1351–L1352).

## Formalization notes

* Case (v) multisigmoidal logistic:
  - Table 3 L1168 drops the minus signs on `Q_β(t)` in `M(t)`.
  - Figure 23 L1269 uses `Q_β(t) = t - t^2 + 10 t^3 - t^4`, which has `Q_β'(0) = 1 > 0` and hence
    yields a negative inactivity rate `μ(0) < 0`.
  - Table 5 L1304 (`t → +∞`) and L1305 (`β_i → -∞`) report `m_Y → 0` and `Var_X → 0` instead of
    `(C - j) / (ρ - 1)` and `C (C - j) (ρ + 1) / (j (ρ - 1))`, and L1305 reports
    `Cov → C j / (ρ - 1)` instead of `𝒞_{3,1}(j)`.
  - Table 5 L1306 (`β_i → +∞`) forces `Q_β(t) → +∞` and negative rates on `[0, t]`, and any
    nonnegative proportional birth-death process with `ρ > 1` satisfies `m_X(t; j) ≥ j`, refuting
    `m_X → 0`.
  - Table 5 L1307 (`C → +∞`) reports `j e^{Q_β(t)}` for `m_X`, `j e^{Q_β(t) - 1} / (ρ - 1)` for
    `m_Y`, and omits `1 / j` while using `e^{Q_β(t)} - 1` instead of `e^{-Q_β(t)} - 1` in `r`.
* Case (vi) modified Korf:
  - Table 3 L1169 writes `A, b` for `α, β` in `M(t)`, omits `ρ < 2`, reverses `t < t̃` to `t ≥ t̃`,
    and mangles `t̃` as `e^{-1/β} (1 + (β / α) log(2 - ρ))`.
  - Table 3 L1189–L1192 reverses underdispersion `t < t̃` to `t ≥ t̃` and strict `< 0` vs `≤ 0`.
  - Table 5 L1308/L1311 mislabel `𝒱_{6,1}, 𝒞_{6,1}, 𝒞_{6,2}` as `𝒱_{1,1}, 𝒞_6, 𝒞_7`, and
    L1312 (`β → +∞`) reports `Var_Y → +∞` instead of `0`.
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

private lemma tendsto_lim_eq {ι α : Type*} {F : Filter ι} {f : ι → α} {a b : α}
    [TopologicalSpace α] (h : Tendsto f F (𝓝 a)) (hab : a = b) : Tendsto f F (𝓝 b) := hab ▸ h

private lemma not_tendsto_atTop_of_tendsto_nhds {ι : Type*} {F : Filter ι} [F.NeBot]
    {f : ι → ℝ} {L : ℝ} (hf : Tendsto f F (𝓝 L)) : ¬ Tendsto f F atTop := fun htop ↦ by
  obtain ⟨_, h1, h2⟩ := ((hf.eventually (Iio_mem_nhds (by linarith : L < L + 1))).and
    (htop.eventually_ge_atTop (L + 1))).exists
  linarith

private lemma bd_of_eq {Ω : Type*} [MeasurableSpace Ω] {P₁ P₂ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (heq : P₁ = P₂)
    {X Y : ℝ → Ω → ℕ} {lam mu : ℝ → ℝ} {j : ℕ} [h : IsTwoDimBirthDeathProcess P₁ X Y lam mu j] :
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
  refine ⟨P, hp, fun a ha ↦ @bd_of_eq CanonicalSpace _ (mk a ha) (P a) inferInstance (hp a)
    (by dsimp [P]; split_ifs; rfl) canonicalSpreaders canonicalInactives
    (fun s ↦ rho * mu a s) (mu a) j inferInstance⟩

private lemma cumInact_eq_on_Ici {mu : ℝ → ℝ} (F : ℝ → ℝ) (hmu : ContinuousOn mu (Set.Ici 0))
    (hF0 : F 0 = 0) (hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt F (mu s) (Set.Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) : cumInact mu t = F t := by
  have h0 := eq_on_Ici_of_hasDerivWithinAt_zero (fun s hs ↦
    ((hasDerivWithinAt_cumInact hmu hs).fun_sub (hd s hs)).congr_deriv (sub_self _)) ht
  simp only [cumInact_zero, hF0, sub_zero] at h0; linarith

private lemma tendsto_sum_zero {α ι : Type*} {F : Filter α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ k ∈ s, Tendsto (f k) F (𝓝 0)) : Tendsto (fun x ↦ ∑ k ∈ s, f k x) F (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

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
          he1 (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp h).symm))
        have := hj_pos.ne'; have := hr1.ne'; field_simp; ring)⟩

end SharedHelpers

/-! ### 1. Case (v): Multisigmoidal logistic growth curve -/

section MultisigmoidalLogistic

/-- Polynomial `Q_β(t) = ∑_{k=0}^{n-1} β_k t^{k+1}` driving the multisigmoidal logistic curve. -/
def multisigPoly {n : ℕ} (beta : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin n, beta k * t ^ (k.1 + 1)
theorem multisigPoly_def {n : ℕ} (beta : Fin n → ℝ) :
    multisigPoly beta = fun t ↦ ∑ k : Fin n, beta k * t ^ (k.1 + 1) := by rfl
@[simp, grind =] theorem multisigPoly_apply {n : ℕ} (beta : Fin n → ℝ) (t : ℝ) :
    multisigPoly beta t = ∑ k : Fin n, beta k * t ^ (k.1 + 1) := by rfl

/-- Derivative `Q_β'(t) = ∑_{k=0}^{n-1} (k + 1) β_k t^k` of `multisigPoly`. -/
def multisigPolyDeriv {n : ℕ} (beta : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ) * beta k * t ^ k.1
theorem multisigPolyDeriv_def {n : ℕ} (beta : Fin n → ℝ) :
    multisigPolyDeriv beta = fun t ↦ ∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ) * beta k * t ^ k.1 := by
  rfl
@[simp, grind =] theorem multisigPolyDeriv_apply {n : ℕ} (beta : Fin n → ℝ) (t : ℝ) :
    multisigPolyDeriv beta t = ∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ) * beta k * t ^ k.1 := by rfl

theorem multisigPoly_zero {n : ℕ} (beta : Fin n → ℝ) : multisigPoly beta 0 = 0 := by
  simp [multisigPoly_apply, zero_pow (Nat.succ_ne_zero _)]

theorem hasDerivAt_multisigPoly {n : ℕ} (beta : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (multisigPoly beta) (multisigPolyDeriv beta t) t := by
  rw [multisigPoly_def, multisigPolyDeriv_apply]
  simpa only [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ)
    (A := fun k (x : ℝ) ↦ beta k * x ^ (k.1 + 1))
    (A' := fun k ↦ ((k.1 + 1 : ℕ) : ℝ) * beta k * t ^ k.1)
    fun k _ ↦ ((hasDerivAt_pow (k.1 + 1) t).const_mul (beta k)).congr_deriv (by
      simp only [Nat.add_sub_cancel]; push_cast; ring)

theorem continuous_multisigPolyDeriv {n : ℕ} (beta : Fin n → ℝ) :
    Continuous (multisigPolyDeriv beta) := by rw [multisigPolyDeriv_def]; fun_prop

theorem multisigPoly_nonpos_of_deriv_nonpos {n : ℕ} {beta : Fin n → ℝ}
    (hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    multisigPoly beta t ≤ 0 := by
  have hanti : AntitoneOn (multisigPoly beta) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s _ ↦ (hasDerivAt_multisigPoly beta s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_multisigPoly beta s).hasDerivWithinAt)
      (fun s hs ↦ hQ' s (interior_subset hs))
  simpa only [multisigPoly_zero] using hanti (le_refl 0) ht ht

private lemma multisigPoly_update {n : ℕ} (beta : Fin n → ℝ) (i : Fin n) (b t : ℝ) :
    multisigPoly (Function.update beta i b) t =
      b * t ^ (i.1 + 1) + ∑ k ∈ Finset.univ.erase i, beta k * t ^ (k.1 + 1) := by
  rw [multisigPoly_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1])

/-- Per-capita inactivity intensity for the multisigmoidal logistic model. -/
noncomputable def multisigInact {n : ℕ} (C rho : ℝ) (j : ℕ) (beta : Fin n → ℝ) (t : ℝ) : ℝ :=
  -multisigPolyDeriv beta t * (C - (j : ℝ)) * Real.exp (multisigPoly beta t) /
    ((rho - 1) * ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t)))
theorem multisigInact_def {n : ℕ} (C rho : ℝ) (j : ℕ) (beta : Fin n → ℝ) :
    multisigInact C rho j beta = fun t ↦
      -multisigPolyDeriv beta t * (C - (j : ℝ)) * Real.exp (multisigPoly beta t) /
        ((rho - 1) * ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t))) := by rfl
@[simp, grind =] theorem multisigInact_apply {n : ℕ} (C rho : ℝ) (j : ℕ) (beta : Fin n → ℝ)
    (t : ℝ) : multisigInact C rho j beta t =
      -multisigPolyDeriv beta t * (C - (j : ℝ)) * Real.exp (multisigPoly beta t) /
        ((rho - 1) * ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t))) := by rfl

private lemma multisigDen_pos {n : ℕ} {C : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (beta : Fin n → ℝ) (t : ℝ) :
    0 < (j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t) := by
  have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have : 0 < C - (j : ℝ) := sub_pos.mpr hC
  positivity

theorem multisigInact_nonneg {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) {beta : Fin n → ℝ} (hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ multisigInact C rho j beta t := by
  rw [multisigInact_apply]
  exact div_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr (hQ' t ht)) (sub_pos.mpr hC).le)
    (Real.exp_pos _).le) (mul_pos (sub_pos.mpr hr) (multisigDen_pos hj hC beta t)).le

theorem continuousOn_multisigInact {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) (beta : Fin n → ℝ) :
    ContinuousOn (multisigInact C rho j beta) (Set.Ici 0) := by
  rw [multisigInact_def]
  have hQ : Continuous (multisigPoly beta) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_multisigPoly beta t).continuousAt
  exact (((((continuous_multisigPolyDeriv beta).neg.mul continuous_const).mul
    (Real.continuous_exp.comp hQ))).div (continuous_const.mul (continuous_const.add
      (continuous_const.mul (Real.continuous_exp.comp hQ))))
    fun t ↦ (mul_pos (sub_pos.mpr hr) (multisigDen_pos hj hC beta t)).ne').continuousOn

private lemma multisig_hyp {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) {beta : Fin n → ℝ} (hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0) :
    ContinuousOn (multisigInact C rho j beta) (Set.Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ multisigInact C rho j beta s :=
  ⟨continuousOn_multisigInact hj hC hr beta, fun _ hs ↦ multisigInact_nonneg hj hC hr hQ' hs⟩

theorem multisigInact_neg_iff_deriv_pos {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hC : (j : ℝ) < C) (hr : 1 < rho) (beta : Fin n → ℝ) (t : ℝ) :
    multisigInact C rho j beta t < 0 ↔ 0 < multisigPolyDeriv beta t := by
  rw [multisigInact_apply, div_neg_iff, mul_assoc]
  have hden := mul_pos (sub_pos.mpr hr) (multisigDen_pos hj hC beta t)
  have hfac := mul_pos (sub_pos.mpr hC) (Real.exp_pos (multisigPoly beta t))
  exact ⟨fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ by linarith) fun ⟨hnum, _⟩ ↦ by
      have : -multisigPolyDeriv beta t < 0 :=
        (mul_neg_iff.mp hnum).elim (fun ⟨_, h'⟩ ↦ by linarith) (·.1)
      linarith,
    fun hp ↦ Or.inr ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hfac, hden⟩⟩

/-- Repaired cumulative inactivity intensity for the multisigmoidal logistic model. -/
noncomputable def multisigCumInact {n : ℕ} (C rho : ℝ) (j : ℕ) (beta : Fin n → ℝ) (t : ℝ) : ℝ :=
  1 / (rho - 1) * (-multisigPoly beta t +
    Real.log (C / (C + (j : ℝ) * (Real.exp (-multisigPoly beta t) - 1))))
theorem multisigCumInact_def {n : ℕ} (C rho : ℝ) (j : ℕ) (beta : Fin n → ℝ) :
    multisigCumInact C rho j beta = fun t ↦ 1 / (rho - 1) * (-multisigPoly beta t +
      Real.log (C / (C + (j : ℝ) * (Real.exp (-multisigPoly beta t) - 1)))) := by rfl
@[simp, grind =] theorem multisigCumInact_apply {n : ℕ} (C rho : ℝ) (j : ℕ) (beta : Fin n → ℝ)
    (t : ℝ) : multisigCumInact C rho j beta t = 1 / (rho - 1) * (-multisigPoly beta t +
      Real.log (C / (C + (j : ℝ) * (Real.exp (-multisigPoly beta t) - 1)))) := by rfl

private lemma multisigDen2_eq {n : ℕ} (C : ℝ) (j : ℕ) (beta : Fin n → ℝ) (t : ℝ) :
    C + (j : ℝ) * (Real.exp (-multisigPoly beta t) - 1) =
      Real.exp (-multisigPoly beta t) *
        ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t)) := by
  rw [Real.exp_neg]; have := Real.exp_ne_zero (multisigPoly beta t); field_simp; ring

private lemma multisigCumInact_eq_log {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (beta : Fin n → ℝ) (t : ℝ) :
    multisigCumInact C rho j beta t =
      Real.log (C / ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t))) / (rho - 1) := by
  have hC_pos : 0 < C := (by exact_mod_cast hj : (0 : ℝ) < (j : ℝ)).trans hC
  have hden1 := multisigDen_pos hj hC beta t
  have hden2 := multisigDen2_eq C j beta t
  have hden2_pos : 0 < C + (j : ℝ) * (Real.exp (-multisigPoly beta t) - 1) := by
    rw [hden2]; positivity
  rw [multisigCumInact_apply, one_div, inv_mul_eq_div]
  congr 1; nth_rw 1 [← Real.log_exp (-multisigPoly beta t)]
  rw [← Real.log_mul (Real.exp_pos _).ne' (div_pos hC_pos hden2_pos).ne']
  congr 1; rw [hden2]; have := Real.exp_ne_zero (-multisigPoly beta t); field_simp

/-- Exact cumulative inactivity intensity `M(t)` for the multisigmoidal logistic model. -/
theorem cumInact_multisig {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) (beta : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    cumInact (multisigInact C rho j beta) t = multisigCumInact C rho j beta t := by
  rw [multisigCumInact_eq_log hj hC beta t]
  have hC_pos : 0 < C := (by exact_mod_cast hj : (0 : ℝ) < (j : ℝ)).trans hC
  refine cumInact_eq_on_Ici
    (fun s ↦ Real.log (C / ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta s))) /
      (rho - 1))
    (continuousOn_multisigInact hj hC hr beta) (by simp [hC_pos.ne']) (fun s _ ↦ ?_) ht
  have hden_pos := multisigDen_pos hj hC beta s
  have hden_d : HasDerivAt (fun τ ↦ (j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta τ))
      ((C - (j : ℝ)) * (Real.exp (multisigPoly beta s) * multisigPolyDeriv beta s)) s := by
    simpa using ((hasDerivAt_multisigPoly beta s).exp.const_mul (C - (j : ℝ))).const_add (j : ℝ)
  have hdiv : HasDerivAt
      (fun τ ↦ Real.log (C / ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta τ))) /
        (rho - 1))
      (-((C - (j : ℝ)) * (Real.exp (multisigPoly beta s) * multisigPolyDeriv beta s) /
        ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta s))) / (rho - 1)) s :=
    (((hden_d.log hden_pos.ne').const_sub (Real.log C)).div_const (rho - 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by
        dsimp only; rw [Real.log_div hC_pos.ne' (multisigDen_pos hj hC beta τ).ne'])
  exact hdiv.hasDerivWithinAt.congr_deriv (by
    rw [multisigInact_apply]; have := (sub_pos.mpr hr).ne'; have := hden_pos.ne'; field_simp)

/-- Exponential identity `exp((ρ - 1) M(t)) = C / (j + (C - j) e^{Q_β(t)})`. -/
theorem exp_multisigCumInact {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) (beta : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((rho - 1) * cumInact (multisigInact C rho j beta) t) =
      C / ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t)) := by
  have hC_pos : 0 < C := (by exact_mod_cast hj : (0 : ℝ) < (j : ℝ)).trans hC
  rw [cumInact_multisig hj hC hr beta ht, multisigCumInact_eq_log hj hC beta t,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hr.ne'),
    Real.exp_log (div_pos hC_pos (multisigDen_pos hj hC beta t))]

/-- Repaired Table 5 variance limit for `Y(t)` when `Q_β → -∞` in the multisigmoidal model. -/
noncomputable def multisigVarYLim (C rho : ℝ) (j : ℕ) : ℝ := (j : ℝ) * ((rho + 1) *
  (C / (j : ℝ)) ^ 2 + (rho ^ 2 - 4 * rho * Real.log (C / (j : ℝ)) - 1) * (C / (j : ℝ)) -
  rho * (rho + 1)) / (rho - 1) ^ 3
theorem multisigVarYLim_def (C rho : ℝ) : multisigVarYLim C rho = fun j : ℕ ↦ (j : ℝ) *
    ((rho + 1) * (C / (j : ℝ)) ^ 2 + (rho ^ 2 - 4 * rho * Real.log (C / (j : ℝ)) - 1) *
      (C / (j : ℝ)) - rho * (rho + 1)) / (rho - 1) ^ 3 := by rfl
@[simp, grind =] theorem multisigVarYLim_apply (C rho : ℝ) (j : ℕ) : multisigVarYLim C rho j =
    (j : ℝ) * ((rho + 1) * (C / (j : ℝ)) ^ 2 + (rho ^ 2 - 4 * rho * Real.log (C / (j : ℝ)) - 1) *
      (C / (j : ℝ)) - rho * (rho + 1)) / (rho - 1) ^ 3 := by rfl

/-- Covariance limit `𝒞_{3,1}(j)` when `Q_β → -∞` in the multisigmoidal logistic model. -/
noncomputable def multisigC31 (C rho : ℝ) (j : ℕ) : ℝ :=
  C * ((rho + 1) * (C - (j : ℝ)) - 2 * rho * (j : ℝ) * Real.log (C / (j : ℝ))) /
    ((j : ℝ) * (rho - 1) ^ 2)
theorem multisigC31_def (C rho : ℝ) : multisigC31 C rho = fun j : ℕ ↦ C * ((rho + 1) *
    (C - (j : ℝ)) - 2 * rho * (j : ℝ) * Real.log (C / (j : ℝ))) / ((j : ℝ) * (rho - 1) ^ 2) := by
  rfl
@[simp, grind =] theorem multisigC31_apply (C rho : ℝ) (j : ℕ) : multisigC31 C rho j = C *
    ((rho + 1) * (C - (j : ℝ)) - 2 * rho * (j : ℝ) * Real.log (C / (j : ℝ))) /
    ((j : ℝ) * (rho - 1) ^ 2) := by rfl

/-- Correlation index limit `ℛ_{3,1}(j)` when `Q_β → -∞` in the multisigmoidal logistic model. -/
noncomputable def multisigR31 (C rho : ℝ) (j : ℕ) : ℝ :=
  1 + (1 + rho) / ((j : ℝ) * (rho - 1)) -
    2 * rho * Real.log (C / (j : ℝ)) / ((rho - 1) * (C - (j : ℝ)))
theorem multisigR31_def (C rho : ℝ) : multisigR31 C rho = fun j : ℕ ↦ 1 + (1 + rho) /
    ((j : ℝ) * (rho - 1)) - 2 * rho * Real.log (C / (j : ℝ)) / ((rho - 1) * (C - (j : ℝ))) := by
  rfl
@[simp, grind =] theorem multisigR31_apply (C rho : ℝ) (j : ℕ) : multisigR31 C rho j = 1 +
    (1 + rho) / ((j : ℝ) * (rho - 1)) -
    2 * rho * Real.log (C / (j : ℝ)) / ((rho - 1) * (C - (j : ℝ))) := by rfl

section MultisigMoments
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X Y : ℝ → Ω → ℕ)

/-- Multisigmoidal logistic conditional mean `m_X(t; j)` (Table 3). -/
theorem meanX_multisig {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) {beta : Fin n → ℝ} (hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * multisigInact C rho j beta s)
      (multisigInact C rho j beta) j] {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = C * (j : ℝ) / ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t)) := by
  obtain ⟨hc, hnn⟩ := multisig_hyp hj hC hr hQ'
  rw [meanX_prop P X Y (rho := rho) (by linarith) hc hnn j ht,
    exp_multisigCumInact hj hC hr beta ht]; ring

/-- Multisigmoidal logistic conditional mean `m_Y(t; j)`. -/
theorem meanY_multisig {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) {beta : Fin n → ℝ} (hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * multisigInact C rho j beta s)
      (multisigInact C rho j beta) j] {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = (j : ℝ) * (C - (j : ℝ)) * (1 - Real.exp (multisigPoly beta t)) /
      ((rho - 1) * ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t))) := by
  obtain ⟨hc, hnn⟩ := multisig_hyp hj hC hr hQ'
  have := (multisigDen_pos hj hC beta t).ne'; have := (sub_pos.mpr hr).ne'
  rw [meanY_prop P X Y (rho := rho) (by linarith) hc hnn j ht, ite_rho_ne hr.ne',
    exp_multisigCumInact hj hC hr beta ht]; field_simp; ring

/-- Multisigmoidal logistic conditional variance `Var_X(t; j)`. -/
theorem varX_multisig {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) {beta : Fin n → ℝ} (hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * multisigInact C rho j beta s)
      (multisigInact C rho j beta) j] {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = C * (j : ℝ) * (C - (j : ℝ)) * (rho + 1) *
      (1 - Real.exp (multisigPoly beta t)) /
      ((rho - 1) * ((j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t)) ^ 2) := by
  obtain ⟨hc, hnn⟩ := multisig_hyp hj hC hr hQ'
  have := (multisigDen_pos hj hC beta t).ne'; have := (sub_pos.mpr hr).ne'
  rw [varX_prop P X Y (rho := rho) (by linarith) hc hnn j ht, ite_rho_ne hr.ne',
    exp_multisigCumInact hj hC hr beta ht]; field_simp; ring

/-- Multisigmoidal logistic Fano factor `D_X(t; j)` (Table 3). -/
theorem fanoX_multisig {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) {beta : Fin n → ℝ} (hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * multisigInact C rho j beta s)
      (multisigInact C rho j beta) j] {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t = (rho + 1) / (rho - 1) *
      (C / ((j : ℝ) + Real.exp (multisigPoly beta t) * (C - (j : ℝ))) - 1) := by
  obtain ⟨hc, hnn⟩ := multisig_hyp hj hC hr hQ'
  rw [fanoX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    exp_multisigCumInact hj hC hr beta ht, mul_comm (C - (j : ℝ))]

/-- Multisigmoidal logistic coefficient of variation `σ_X(t; j)` matching Table 3. -/
theorem cvX_multisig {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) {beta : Fin n → ℝ} (hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0)
    [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * multisigInact C rho j beta s)
      (multisigInact C rho j beta) j] {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t = Real.exp (multisigPoly beta t) *
        (C + (Real.exp (-multisigPoly beta t) - 1) * (j : ℝ)) / (C * (j : ℝ)) *
      Real.sqrt (C * Real.exp (-multisigPoly beta t) *
        (Real.exp (-multisigPoly beta t) - 1) * (rho + 1) * (C - (j : ℝ)) * (j : ℝ) /
        ((rho - 1) * (C + (j : ℝ) * (Real.exp (-multisigPoly beta t) - 1)) ^ 2)) := by
  obtain ⟨hc, hnn⟩ := multisig_hyp hj hC hr hQ'
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hC_pos : 0 < C := hj_pos.trans hC
  have hden := multisigDen_pos hj hC beta t
  have hden2 := multisigDen2_eq C j beta t
  have hfac_eq : Real.exp (multisigPoly beta t) *
      (C + (Real.exp (-multisigPoly beta t) - 1) * (j : ℝ)) =
      (j : ℝ) + (C - (j : ℝ)) * Real.exp (multisigPoly beta t) := by
    rw [mul_comm (_ - 1) (j : ℝ), hden2, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  have hpref_pos : 0 < Real.exp (multisigPoly beta t) *
      (C + (Real.exp (-multisigPoly beta t) - 1) * (j : ℝ)) / (C * (j : ℝ)) := by
    rw [hfac_eq]; exact div_pos hden (mul_pos hC_pos hj_pos)
  rw [cvX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    Real.exp_neg, exp_multisigCumInact hj hC hr beta ht,
    ← Real.sqrt_sq hpref_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; rw [hfac_eq, hden2, Real.exp_neg]
  have := (sub_pos.mpr hr).ne'; have := Real.exp_ne_zero (multisigPoly beta t)
  field_simp [hC_pos.ne', hj_pos.ne', hden.ne']; ring
end MultisigMoments

section MultisigLimits
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tendsto_multisig_of_poly_atBot {ι : Type*} {F : Filter ι}
    (P : ι → Measure Ω) [∀ a, IsProbabilityMeasure (P a)] (X Y : ι → ℝ → Ω → ℕ)
    {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 1 < rho)
    (beta_fn : ι → Fin n → ℝ) (t_fn : ι → ℝ)
    (hQ'_ev : ∀ᶠ a in F, ∀ s ≥ 0, multisigPolyDeriv (beta_fn a) s ≤ 0)
    (ht_ev : ∀ᶠ a in F, 0 ≤ t_fn a)
    (hproc : ∀ᶠ a in F, IsTwoDimBirthDeathProcess (P a) (X a) (Y a)
      (fun s ↦ rho * multisigInact C rho j (beta_fn a) s) (multisigInact C rho j (beta_fn a)) j)
    (hQ_bot : Tendsto (fun a ↦ multisigPoly (beta_fn a) (t_fn a)) F atBot) :
    Tendsto (fun a ↦ meanX (P a) (X a) (t_fn a)) F (𝓝 C) ∧
    Tendsto (fun a ↦ meanY (P a) (Y a) (t_fn a)) F (𝓝 ((C - (j : ℝ)) / (rho - 1))) ∧
    Tendsto (fun a ↦ varX (P a) (X a) (t_fn a)) F
      (𝓝 (C * (C - (j : ℝ)) * (rho + 1) / ((j : ℝ) * (rho - 1)))) ∧
    Tendsto (fun a ↦ varY (P a) (Y a) (t_fn a)) F (𝓝 (multisigVarYLim C rho j)) ∧
    Tendsto (fun a ↦ covXY (P a) (X a) (Y a) (t_fn a)) F (𝓝 (multisigC31 C rho j)) ∧
    Tendsto (fun a ↦ corrIndex (P a) (X a) (Y a) (t_fn a)) F (𝓝 (multisigR31 C rho j)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hC_pos : 0 < C := hj_pos.trans hC
  have hr1 : 0 < rho - 1 := sub_pos.mpr hr
  have hCj : 0 < C - (j : ℝ) := sub_pos.mpr hC
  have hM0_pos : 0 < Real.log (C / (j : ℝ)) / (rho - 1) :=
    div_pos (Real.log_pos ((one_lt_div hj_pos).mpr hC)) hr1
  have hden_lim : Tendsto (fun a ↦ (j : ℝ) + (C - (j : ℝ)) *
      Real.exp (multisigPoly (beta_fn a) (t_fn a))) F (𝓝 (j : ℝ)) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp hQ_bot).const_mul (C - (j : ℝ)))
  have hM : Tendsto (fun a ↦ cumInact (multisigInact C rho j (beta_fn a)) (t_fn a)) F
      (𝓝 (Real.log (C / (j : ℝ)) / (rho - 1))) :=
    (((Real.continuousAt_log (div_pos hC_pos hj_pos).ne').tendsto.comp
      (tendsto_const_nhds.div hden_lim hj_pos.ne')).div_const (rho - 1)).congr'
      (ht_ev.mono fun a ht ↦ by
        dsimp only [Function.comp_def, Pi.div_apply]
        rw [cumInact_multisig hj hC hr (beta_fn a) ht, multisigCumInact_eq_log hj hC])
  have hmain := tendsto_prop_moments_of_tendsto_pos P X Y
    (fun a ↦ multisigInact C rho j (beta_fn a)) t_fn hr hM0_pos hj
    (Filter.Eventually.of_forall fun a ↦ continuousOn_multisigInact hj hC hr (beta_fn a))
    (hQ'_ev.mono fun a hQ' s hs ↦ multisigInact_nonneg hj hC hr hQ' hs) ht_ev hproc hM
  have hL : (rho - 1) * (Real.log (C / (j : ℝ)) / (rho - 1)) = Real.log (C / (j : ℝ)) :=
    mul_div_cancel₀ _ hr1.ne'
  have heL : Real.exp ((rho - 1) * (Real.log (C / (j : ℝ)) / (rho - 1))) = C / (j : ℝ) := by
    rw [hL, Real.exp_log (div_pos hC_pos hj_pos)]
  have he2L : Real.exp (2 * ((rho - 1) * (Real.log (C / (j : ℝ)) / (rho - 1)))) =
      (C / (j : ℝ)) ^ 2 := by rw [exp_two_mul_eq, heL]
  refine ⟨tendsto_lim_eq hmain.1 (by rw [heL]; field_simp [hj_pos.ne']),
    tendsto_lim_eq hmain.2.1 (by rw [heL]; field_simp [hj_pos.ne', hr1.ne']),
    tendsto_lim_eq hmain.2.2.1 (by rw [heL]; field_simp [hj_pos.ne', hr1.ne']),
    tendsto_lim_eq hmain.2.2.2.1 (by dsimp only; rw [he2L, heL, hL, multisigVarYLim_apply]),
    tendsto_lim_eq hmain.2.2.2.2.1 (by
      dsimp only; rw [heL, hL, multisigC31_apply]; field_simp [hj_pos.ne', hr1.ne']; ring),
    tendsto_lim_eq hmain.2.2.2.2.2 (by
      rw [heL, multisigR31_apply]; field_simp [hj_pos.ne', hr1.ne', hCj.ne']; ring)⟩

private lemma tendsto_multisigPoly_atBot_of_lead_neg {n : ℕ} (hn : 1 ≤ n) {beta : Fin n → ℝ}
    (hbn : beta ⟨n - 1, by omega⟩ < 0) : Tendsto (multisigPoly beta) atTop atBot := by
  let top : Fin n := ⟨n - 1, by omega⟩
  have hterms : ∀ k ∈ Finset.univ.erase top,
      Tendsto (fun t : ℝ ↦ beta k * t ^ (k.1 + 1) / t ^ n) atTop (𝓝 0) := fun k hk ↦ by
    have hlt : k.1 + 1 < n := by
      have : k.1 ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h); omega
    have hpow : Tendsto (fun t : ℝ ↦ beta k * (t ^ (n - (k.1 + 1)))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Pi.inv_apply] using
        ((tendsto_pow_atTop (by omega : n - (k.1 + 1) ≠ 0)).inv_tendsto_atTop).const_mul (beta k)
    refine hpow.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have htpow : t ^ n = t ^ (k.1 + 1) * t ^ (n - (k.1 + 1)) := by rw [← pow_add]; congr 1; omega
    dsimp only; rw [htpow]
    have := (pow_pos ht (k.1 + 1)).ne'; have := (pow_pos ht (n - (k.1 + 1))).ne'; field_simp
  have hsum : Tendsto (fun t : ℝ ↦ beta top +
      ∑ k ∈ Finset.univ.erase top, beta k * t ^ (k.1 + 1) / t ^ n) atTop (𝓝 (beta top)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_sum_zero (Finset.univ.erase top) (fun k t ↦ beta k * t ^ (k.1 + 1) / t ^ n) hterms)
  refine ((tendsto_pow_atTop (by omega : n ≠ 0)).atTop_mul_neg hbn hsum).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  rw [multisigPoly_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ top), mul_add,
    Finset.mul_sum, show top.1 + 1 = n by dsimp [top]; omega, mul_comm (t ^ n) (beta top)]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  have := (pow_pos ht n).ne'; field_simp

/-- Repaired Table 5 time limits (`t → +∞`) for the multisigmoidal logistic model. -/
theorem tendsto_multisig_atTop_t (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C) (hr : 1 < rho)
    {beta : Fin n → ℝ} (hbn : beta ⟨n - 1, by omega⟩ < 0)
    (hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0)
    [hp : IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * multisigInact C rho j beta s)
      (multisigInact C rho j beta) j] :
    Tendsto (meanX P X) atTop (𝓝 C) ∧
    Tendsto (meanY P Y) atTop (𝓝 ((C - (j : ℝ)) / (rho - 1))) ∧
    Tendsto (varX P X) atTop (𝓝 (C * (C - (j : ℝ)) * (rho + 1) / ((j : ℝ) * (rho - 1)))) ∧
    Tendsto (varY P Y) atTop (𝓝 (multisigVarYLim C rho j)) ∧
    Tendsto (covXY P X Y) atTop (𝓝 (multisigC31 C rho j)) ∧
    Tendsto (corrIndex P X Y) atTop (𝓝 (multisigR31 C rho j)) :=
  tendsto_multisig_of_poly_atBot (fun _ ↦ P) (fun _ ↦ X) (fun _ ↦ Y) hj hC hr
    (fun _ ↦ beta) id (Filter.Eventually.of_forall fun _ ↦ hQ') (eventually_ge_atTop 0)
    (Filter.Eventually.of_forall fun _ ↦ hp) (tendsto_multisigPoly_atBot_of_lead_neg hn hbn)

/-- Repaired Table 5 coefficient limits (`β_i → -∞`) for the multisigmoidal logistic model. -/
theorem tendsto_multisig_atBot_beta (P : ℝ → Measure Ω) [∀ b, IsProbabilityMeasure (P b)]
    (X Y : ℝ → ℝ → Ω → ℕ) {n : ℕ} {C rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC : (j : ℝ) < C)
    (hr : 1 < rho) (beta : Fin n → ℝ) (i : Fin n) {t : ℝ} (ht : 0 < t)
    (hQ'_ev : ∀ᶠ b in atBot, ∀ s ≥ 0, multisigPolyDeriv (Function.update beta i b) s ≤ 0)
    (hproc : ∀ᶠ b in atBot, IsTwoDimBirthDeathProcess (P b) (X b) (Y b)
      (fun s ↦ rho * multisigInact C rho j (Function.update beta i b) s)
      (multisigInact C rho j (Function.update beta i b)) j) :
    Tendsto (fun b ↦ meanX (P b) (X b) t) atBot (𝓝 C) ∧
    Tendsto (fun b ↦ meanY (P b) (Y b) t) atBot (𝓝 ((C - (j : ℝ)) / (rho - 1))) ∧
    Tendsto (fun b ↦ varX (P b) (X b) t) atBot
      (𝓝 (C * (C - (j : ℝ)) * (rho + 1) / ((j : ℝ) * (rho - 1)))) ∧
    Tendsto (fun b ↦ varY (P b) (Y b) t) atBot (𝓝 (multisigVarYLim C rho j)) ∧
    Tendsto (fun b ↦ covXY (P b) (X b) (Y b) t) atBot (𝓝 (multisigC31 C rho j)) ∧
    Tendsto (fun b ↦ corrIndex (P b) (X b) (Y b) t) atBot (𝓝 (multisigR31 C rho j)) :=
  tendsto_multisig_of_poly_atBot P X Y hj hC hr (fun b ↦ Function.update beta i b)
    (fun _ ↦ t) hQ'_ev (Filter.Eventually.of_forall fun _ ↦ ht.le) hproc
    (by simp_rw [multisigPoly_update]
        exact (tendsto_id.atBot_mul_const (pow_pos ht _)).atBot_add tendsto_const_nhds)

/-- Repaired Table 5 carrying-capacity limits (`C → +∞`) for the multisigmoidal logistic model. -/
theorem tendsto_multisig_atTop_C (P : ℝ → Measure Ω) [∀ C, IsProbabilityMeasure (P C)]
    (X Y : ℝ → ℝ → Ω → ℕ) {n : ℕ} {rho : ℝ} {j : ℕ} (hj : 1 ≤ j) (hr : 1 < rho)
    {beta : Fin n → ℝ} (hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (hQ_neg : multisigPoly beta t < 0)
    (hproc : ∀ᶠ C in atTop, IsTwoDimBirthDeathProcess (P C) (X C) (Y C)
      (fun s ↦ rho * multisigInact C rho j beta s) (multisigInact C rho j beta) j) :
    let Q := multisigPoly beta t
    Tendsto (fun C ↦ meanX (P C) (X C) t) atTop (𝓝 ((j : ℝ) * Real.exp (-Q))) ∧
    Tendsto (fun C ↦ meanY (P C) (Y C) t) atTop
      (𝓝 ((j : ℝ) * (Real.exp (-Q) - 1) / (rho - 1))) ∧
    Tendsto (fun C ↦ varX (P C) (X C) t) atTop
      (𝓝 ((j : ℝ) * Real.exp (-Q) * (Real.exp (-Q) - 1) * (1 + rho) / (rho - 1))) ∧
    Tendsto (fun C ↦ varY (P C) (Y C) t) atTop
      (𝓝 ((j : ℝ) * ((rho + 1) * Real.exp (-2 * Q) +
        (rho ^ 2 + 4 * rho * Q - 1) * Real.exp (-Q) - rho * (rho + 1)) / (rho - 1) ^ 3)) ∧
    Tendsto (fun C ↦ covXY (P C) (X C) (Y C) t) atTop
      (𝓝 ((j : ℝ) * Real.exp (-Q) *
        ((rho + 1) * Real.exp (-Q) - 1 - rho * (1 - 2 * Q)) / (rho - 1) ^ 2)) ∧
    Tendsto (fun C ↦ corrIndex (P C) (X C) (Y C) t) atTop
      (𝓝 (((1 + (j : ℝ) * (rho - 1) + rho) / (j : ℝ) +
        2 * rho * Q / ((j : ℝ) * (Real.exp (-Q) - 1))) / (rho - 1))) := by
  dsimp only; set Q := multisigPoly beta t
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr1 : 0 < rho - 1 := sub_pos.mpr hr
  have hinvC : Tendsto (fun C : ℝ ↦ (j : ℝ) / C) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden_lim : Tendsto (fun C : ℝ ↦ (j : ℝ) / C + (1 - (j : ℝ) / C) * Real.exp Q) atTop
      (𝓝 (Real.exp Q)) := by
    simpa only [zero_add, sub_zero, one_mul] using
      hinvC.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hinvC).mul_const (Real.exp Q))
  have hratio : Tendsto (fun C : ℝ ↦ C / ((j : ℝ) + (C - (j : ℝ)) * Real.exp Q)) atTop
      (𝓝 (Real.exp (-Q))) := by
    refine (by simpa only [Real.exp_neg] using hden_lim.inv₀ (Real.exp_pos Q).ne' :
      Tendsto (fun C : ℝ ↦ ((j : ℝ) / C + (1 - (j : ℝ) / C) * Real.exp Q)⁻¹) atTop
        (𝓝 (Real.exp (-Q)))).congr' ((eventually_gt_atTop (j : ℝ)).mono fun C hC ↦ ?_)
    have := (hj_pos.trans hC).ne'; have := (multisigDen_pos hj hC beta t).ne'; field_simp
  have hM : Tendsto (fun C ↦ cumInact (multisigInact C rho j beta) t) atTop
      (𝓝 (-Q / (rho - 1))) := by
    refine (by simpa only [Function.comp_def, Real.log_exp] using
      ((Real.continuousAt_log (Real.exp_pos (-Q)).ne').tendsto.comp hratio).div_const (rho - 1) :
      Tendsto (fun C : ℝ ↦ Real.log (C / ((j : ℝ) + (C - (j : ℝ)) * Real.exp Q)) / (rho - 1))
        atTop (𝓝 (-Q / (rho - 1)))).congr' ((eventually_gt_atTop (j : ℝ)).mono fun C hC ↦ by
      dsimp only; rw [cumInact_multisig hj hC hr beta ht, multisigCumInact_eq_log hj hC])
  have hmain := tendsto_prop_moments_of_tendsto_pos P X Y
    (fun C ↦ multisigInact C rho j beta) (fun _ ↦ t) hr (div_pos (neg_pos.mpr hQ_neg) hr1) hj
    ((eventually_gt_atTop (j : ℝ)).mono fun C hC ↦ continuousOn_multisigInact hj hC hr beta)
    ((eventually_gt_atTop (j : ℝ)).mono fun C hC _ hs ↦ multisigInact_nonneg hj hC hr hQ' hs)
    (Filter.Eventually.of_forall fun _ ↦ ht) hproc hM
  have hL : (rho - 1) * (-Q / (rho - 1)) = -Q := mul_div_cancel₀ _ hr1.ne'
  have hene : Real.exp (-Q) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hQ_neg)).ne'
  refine ⟨tendsto_lim_eq hmain.1 (by rw [hL]),
    tendsto_lim_eq hmain.2.1 (by rw [hL]; ring),
    tendsto_lim_eq hmain.2.2.1 (by rw [hL]; ring),
    tendsto_lim_eq hmain.2.2.2.1 (by
      dsimp only; rw [hL, show (2 : ℝ) * -Q = -2 * Q by ring]; ring),
    tendsto_lim_eq hmain.2.2.2.2.1 (by dsimp only; rw [hL]; ring),
    tendsto_lim_eq hmain.2.2.2.2.2 (by rw [hL]; field_simp [hj_pos.ne', hr1.ne', hene]; ring)⟩
end MultisigLimits

section MultisigErrata

/-- Refutation of Table 3 `M(t)` formula for multisigmoidal logistic (at `n = 1, β₀ = -1, C = 2,
`j = 1, ρ = 2, t = 1`) and Figure 23 polynomial `Q_β(t) = t - t^2 + 10 t^3 - t^4` producing
negative inactivity rate at `t = 0`. -/
theorem erratum_multisig_cumInact_and_fig23_counterexample :
    (∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * multisigInact 2 2 1 (fun _ : Fin 1 ↦ (-1 : ℝ)) s)
        (multisigInact 2 2 1 (fun _ : Fin 1 ↦ (-1 : ℝ))) 1),
      cumInact (multisigInact 2 2 1 (fun _ : Fin 1 ↦ (-1 : ℝ))) 1 ≠
        1 / ((2 : ℝ) - 1) * (multisigPoly (fun _ : Fin 1 ↦ (-1 : ℝ)) 1 +
          Real.log (2 / (2 + (1 : ℝ) *
            (Real.exp (multisigPoly (fun _ : Fin 1 ↦ (-1 : ℝ)) 1) - 1))))) ∧
    (let fig23Beta : Fin 4 → ℝ := ![1, -1, 10, -1];
      (∀ t : ℝ, multisigPoly fig23Beta t = t - t ^ 2 + 10 * t ^ 3 - t ^ 4) ∧
      multisigInact 20 (3 / 2) 1 fig23Beta 0 < 0) := by
  constructor
  · let beta : Fin 1 → ℝ := fun _ ↦ -1
    have hQ' : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0 := fun s _ ↦ by
      simp [beta, multisigPolyDeriv_apply]
    refine exists_canonical_prop (by norm_num)
      (continuousOn_multisigInact le_rfl (by norm_num) (by norm_num) beta)
      (fun _ hs ↦ multisigInact_nonneg le_rfl (by norm_num) (by norm_num) hQ' hs) 1 fun _ _ _ ↦ ?_
    rw [cumInact_multisig le_rfl (by norm_num) (by norm_num) beta zero_le_one,
      multisigCumInact_eq_log le_rfl (by norm_num) beta 1,
      show multisigPoly beta 1 = -1 by simp [beta, multisigPoly_apply], Nat.cast_one,
      show (2 : ℝ) + (1 : ℝ) * (Real.exp (-1) - 1) = (1 : ℝ) + (2 - 1) * Real.exp (-1) by ring]
    norm_num
  · dsimp only
    let fig23Beta : Fin 4 → ℝ := ![1, -1, 10, -1]
    refine ⟨fun t ↦ by simp [multisigPoly_apply, Fin.sum_univ_four]; ring, ?_⟩
    rw [multisigInact_neg_iff_deriv_pos le_rfl (by norm_num) (by norm_num) fig23Beta 0]
    simp [fig23Beta, multisigPolyDeriv_apply, Fin.sum_univ_four]

/-- Refutation of Table 5 (`β_i → +∞`) for multisigmoidal logistic:
(a) for any `t > 0`, `beta`, `i`, as `b → +∞`, `Q_{update beta i b}(t) → +∞`, forcing a negative
rate `μ(s) < 0` at some `s ∈ [0, t]`; and
(b) for any nonnegative proportional birth-death process with `ρ > 1` and `j ≥ 1`,
`j ≤ m_X(t; j)` for all `t ≥ 0`, so `m_X` cannot tend to `0` along any nontrivial filter. -/
theorem erratum_multisig_beta_atTop_counterexample :
    (∀ {n : ℕ} {C rho : ℝ} {j : ℕ}, 1 ≤ j → (j : ℝ) < C → 1 < rho →
      ∀ (beta : Fin n → ℝ) (i : Fin n) {t : ℝ}, 0 < t →
        Tendsto (fun b ↦ multisigPoly (Function.update beta i b) t) atTop atTop ∧
        ∀ᶠ b in atTop, ∃ s ∈ Set.Icc 0 t,
          multisigInact C rho j (Function.update beta i b) s < 0) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ}, 1 < rho →
      ContinuousOn mu (Set.Ici 0) → (∀ s ≥ 0, 0 ≤ mu s) →
      ∀ {j : ℕ}, 1 ≤ j →
        [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * mu s) mu j] →
        ∀ {t : ℝ}, 0 ≤ t → (j : ℝ) ≤ meanX P X t) ∧
    (∀ {ι Ω : Type*} [MeasurableSpace Ω] {F : Filter ι} [F.NeBot]
      (P : ι → Measure Ω) [∀ a, IsProbabilityMeasure (P a)] (X Y : ι → ℝ → Ω → ℕ)
      (mu : ι → ℝ → ℝ) {rho : ℝ}, 1 < rho → ∀ {j : ℕ}, 1 ≤ j → ∀ {t : ℝ}, 0 ≤ t →
      (∀ᶠ a in F, ContinuousOn (mu a) (Set.Ici 0) ∧ (∀ s ≥ 0, 0 ≤ mu a s) ∧
        IsTwoDimBirthDeathProcess (P a) (X a) (Y a) (fun s ↦ rho * mu a s) (mu a) j) →
      ¬ Tendsto (fun a ↦ meanX (P a) (X a) t) F (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n C rho j hj hC hr beta i t ht
    have htop : Tendsto (fun b ↦ multisigPoly (Function.update beta i b) t) atTop atTop := by
      simp_rw [multisigPoly_update]
      exact (tendsto_id.atTop_mul_const (pow_pos ht _)).atTop_add tendsto_const_nhds
    refine ⟨htop, (htop.eventually_gt_atTop 0).mono fun b hpos ↦ ?_⟩
    obtain ⟨s, hs, hderiv⟩ := exists_hasDerivAt_eq_slope (multisigPoly (Function.update beta i b))
      (multisigPolyDeriv (Function.update beta i b)) ht
      (fun x _ ↦ (hasDerivAt_multisigPoly _ x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hasDerivAt_multisigPoly _ x)
    refine ⟨s, Set.Ioo_subset_Icc_self hs,
      (multisigInact_neg_iff_deriv_pos hj hC hr _ s).mpr ?_⟩
    rw [hderiv, multisigPoly_zero, sub_zero, sub_zero]; exact div_pos hpos ht
  · intro Ω _ P _ X Y mu rho hr hmu hnn j hj _ t ht
    rw [meanX_prop P X Y (rho := rho) (by linarith) hmu hnn j ht]
    have := Real.one_le_exp (mul_nonneg (sub_pos.mpr hr).le (cumInact_nonneg hnn ht))
    nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
  · intro ι Ω _ F _ P _ X Y mu rho hr j hj t ht hev hlim
    obtain ⟨a, ⟨hm, hnn, _⟩, hlt_a⟩ :=
      (hev.and (hlim.eventually (Iio_mem_nhds (by exact_mod_cast hj : (0 : ℝ) < (j : ℝ))))).exists
    have hge : (j : ℝ) ≤ meanX (P a) (X a) t := by
      rw [meanX_prop (P a) (X a) (Y a) (rho := rho) (by linarith) hm hnn j ht]
      have := Real.one_le_exp (mul_nonneg (sub_pos.mpr hr).le (cumInact_nonneg hnn ht))
      nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
    linarith

/-- Canonical counterexamples refuting the Table 5 limits for multisigmoidal logistic
(`t → +∞`, `β_i → -∞`, and `C → +∞`). -/
theorem erratum_multisig_table5_counterexamples :
    (∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * multisigInact 2 2 1 (fun _ : Fin 1 ↦ (-1 : ℝ)) s)
        (multisigInact 2 2 1 (fun _ : Fin 1 ↦ (-1 : ℝ))) 1),
      ¬ Tendsto (meanY P canonicalInactives) atTop (𝓝 0) ∧
      ¬ Tendsto (varX P canonicalSpreaders) atTop (𝓝 0)) ∧
    (∃ (P : ℝ → Measure CanonicalSpace) (hp : ∀ b, IsProbabilityMeasure (P b)),
      (∀ b ≤ 0, @IsTwoDimBirthDeathProcess CanonicalSpace _ (P b) (hp b)
        canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * multisigInact 2 2 1 (Function.update (fun _ : Fin 1 ↦ -1) 0 b) s)
        (multisigInact 2 2 1 (Function.update (fun _ : Fin 1 ↦ -1) 0 b)) 1) ∧
      ¬ Tendsto (fun b ↦ meanY (P b) canonicalInactives 1) atBot (𝓝 0) ∧
      ¬ Tendsto (fun b ↦ varX (P b) canonicalSpreaders 1) atBot (𝓝 0) ∧
      ¬ Tendsto (fun b ↦ covXY (P b) canonicalSpreaders canonicalInactives 1) atBot
        (𝓝 (2 * (1 : ℝ) / (2 - 1)))) ∧
    (∃ (P : ℝ → Measure CanonicalSpace) (hp : ∀ C, IsProbabilityMeasure (P C)),
      (∀ C > 2, @IsTwoDimBirthDeathProcess CanonicalSpace _ (P C) (hp C)
        canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * multisigInact C 2 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) s)
        (multisigInact C 2 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) 2) ∧
      let Q := multisigPoly (fun _ : Fin 1 ↦ (-1 : ℝ)) 1;
      ¬ Tendsto (fun C ↦ meanX (P C) canonicalSpreaders 1) atTop (𝓝 ((2 : ℝ) * Real.exp Q)) ∧
      ¬ Tendsto (fun C ↦ meanY (P C) canonicalInactives 1) atTop
        (𝓝 ((2 : ℝ) * Real.exp (Q - 1) / (2 - 1))) ∧
      ¬ Tendsto (fun C ↦ corrIndex (P C) canonicalSpreaders canonicalInactives 1) atTop
        (𝓝 (((1 + (2 : ℝ) * (2 - 1) + 2) / (2 : ℝ) -
          2 * 2 * Q / (Real.exp Q - 1)) / (2 - 1)))) := by
  let beta : Fin 1 → ℝ := fun _ ↦ -1
  have hQ'_beta : ∀ s ≥ 0, multisigPolyDeriv beta s ≤ 0 := fun s _ ↦ by
    simp [beta, multisigPolyDeriv_apply]
  refine ⟨?_, ?_, ?_⟩
  · refine exists_canonical_prop (by norm_num)
      (continuousOn_multisigInact le_rfl (by norm_num) (by norm_num) beta)
      (fun _ hs ↦ multisigInact_nonneg le_rfl (by norm_num) (by norm_num) hQ'_beta hs) 1
      fun P _ _ ↦ ?_
    have hlim := tendsto_multisig_atTop_t P canonicalSpreaders canonicalInactives
      (n := 1) le_rfl (C := 2) (rho := 2) (j := 1) le_rfl (by norm_num) (by norm_num)
      (by simp [beta]) hQ'_beta
    exact ⟨fun h0 ↦ by have := tendsto_nhds_unique hlim.2.1 h0; norm_num at this,
      fun h0 ↦ by have := tendsto_nhds_unique hlim.2.2.1 h0; norm_num at this⟩
  · have hQ'_upd : ∀ b ≤ 0, ∀ s ≥ 0,
        multisigPolyDeriv (Function.update beta 0 b) s ≤ 0 := fun b hb s _ ↦ by
      simpa [multisigPolyDeriv_apply] using hb
    obtain ⟨P, hp, hproc⟩ := exists_param_prop
      (fun b ↦ multisigInact 2 2 1 (Function.update beta 0 b)) 2 1 (fun b ↦ b ≤ 0) (-1)
      (by norm_num) (fun b _ ↦ continuousOn_multisigInact le_rfl (by norm_num) (by norm_num) _)
      (fun b hb _ hs ↦ multisigInact_nonneg le_rfl (by norm_num) (by norm_num) (hQ'_upd b hb) hs)
      (by norm_num)
    have hlim := @tendsto_multisig_atBot_beta CanonicalSpace _ P hp
      (fun _ ↦ canonicalSpreaders) (fun _ ↦ canonicalInactives) 1 2 2 1 le_rfl (by norm_num)
      (by norm_num) beta 0 1 one_pos
      ((eventually_le_atBot (0 : ℝ)).mono fun b hb ↦ hQ'_upd b hb)
      ((eventually_le_atBot (0 : ℝ)).mono fun b hb ↦ hproc b hb)
    refine ⟨P, hp, hproc,
      fun h0 ↦ by have := tendsto_nhds_unique hlim.2.1 h0; norm_num at this,
      fun h0 ↦ by have := tendsto_nhds_unique hlim.2.2.1 h0; norm_num at this,
      fun hcov ↦ by
        have heq := tendsto_nhds_unique hlim.2.2.2.2.1 hcov
        rw [multisigC31_apply] at heq; norm_num at heq; linarith [Real.log_two_gt_d9]⟩
  · obtain ⟨P, hp, hproc⟩ := exists_param_prop
      (fun C ↦ multisigInact C 2 2 beta) 2 2 (fun C ↦ C > 2) 3 (by norm_num)
      (fun C hC ↦ continuousOn_multisigInact (by norm_num) (by norm_num; linarith) (by norm_num)
        beta)
      (fun C hC _ hs ↦ multisigInact_nonneg (by norm_num) (by norm_num; linarith) (by norm_num)
        hQ'_beta hs) (by norm_num)
    have hQ1 : multisigPoly beta 1 = -1 := by simp [beta, multisigPoly_apply]
    have hlim := @tendsto_multisig_atTop_C CanonicalSpace _ P hp
      (fun _ ↦ canonicalSpreaders) (fun _ ↦ canonicalInactives) 1 2 2 (by norm_num) (by norm_num)
      beta hQ'_beta 1 zero_le_one (by rw [hQ1]; norm_num)
      ((eventually_gt_atTop (2 : ℝ)).mono fun C hC ↦ hproc C hC)
    dsimp only at hlim ⊢; rw [hQ1] at hlim ⊢
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    refine ⟨P, hp, hproc,
      fun hX ↦ by have heq := tendsto_nhds_unique hlim.1 hX; norm_num at heq,
      fun hY ↦ by
        have heq := tendsto_nhds_unique hlim.2.1 hY; norm_num at heq
        have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith,
      fun hr ↦ by
        have heq := tendsto_nhds_unique hlim.2.2.2.2.2 hr
        rw [neg_neg, Real.exp_neg] at heq; norm_num at heq
        have he1_ne : Real.exp 1 - 1 ≠ 0 := (sub_pos.mpr he1).ne'
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        rw [show (Real.exp 1)⁻¹ - 1 = -(Real.exp 1 - 1) / Real.exp 1 by
          field_simp [he_ne]; ring] at heq
        field_simp [he_ne, he1_ne] at heq; linarith⟩
end MultisigErrata

end MultisigmoidalLogistic

/-! ### 2. Case (vi): Modified Korf growth curve -/

section ModifiedKorf

/-- Per-capita inactivity intensity `μ(t) = α (1 + t)^{-β - 1} / (ρ - 1)` for Modified Korf. -/
noncomputable def modKorfInact (alpha beta rho t : ℝ) : ℝ :=
  alpha * (1 + t) ^ (-beta - 1) / (rho - 1)
theorem modKorfInact_def (alpha beta rho : ℝ) :
    modKorfInact alpha beta rho = fun t ↦ alpha * (1 + t) ^ (-beta - 1) / (rho - 1) := by rfl
@[simp, grind =] theorem modKorfInact_apply (alpha beta rho t : ℝ) :
    modKorfInact alpha beta rho t = alpha * (1 + t) ^ (-beta - 1) / (rho - 1) := by rfl

theorem modKorfInact_pos {alpha beta rho : ℝ} (ha : 0 < alpha) (hr : 1 < rho) {t : ℝ}
    (ht : 0 ≤ t) : 0 < modKorfInact alpha beta rho t :=
  div_pos (mul_pos ha (Real.rpow_pos_of_pos (by linarith) _)) (sub_pos.mpr hr)

theorem modKorfInact_nonneg {alpha beta rho : ℝ} (ha : 0 < alpha) (hr : 1 < rho) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ modKorfInact alpha beta rho t := (modKorfInact_pos ha hr ht).le

theorem continuousOn_modKorfInact (alpha beta rho : ℝ) :
    ContinuousOn (modKorfInact alpha beta rho) (Set.Ici 0) := by
  rw [modKorfInact_def]
  exact (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
    fun s hs ↦ Or.inl (show (1 : ℝ) + s ≠ 0 by linarith [Set.mem_Ici.mp hs]))).div_const (rho - 1)

private lemma modKorf_hyp {alpha beta rho : ℝ} (ha : 0 < alpha) (hr : 1 < rho) :
    ContinuousOn (modKorfInact alpha beta rho) (Set.Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ modKorfInact alpha beta rho s :=
  ⟨continuousOn_modKorfInact alpha beta rho, fun _ hs ↦ modKorfInact_nonneg ha hr hs⟩

/-- Cumulative inactivity intensity `M(t) = α / (β (ρ - 1)) * (1 - (1 + t)^{-β})` (Table 3). -/
theorem cumInact_modKorf {alpha beta rho : ℝ} (hb : beta ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    cumInact (modKorfInact alpha beta rho) t =
      alpha / (beta * (rho - 1)) * (1 - (1 + t) ^ (-beta)) := by
  refine cumInact_eq_on_Ici (fun s ↦ alpha / (beta * (rho - 1)) * (1 - (1 + s) ^ (-beta)))
    (continuousOn_modKorfInact alpha beta rho) (by simp) (fun s hs ↦ ?_) ht
  have h1s : (1 : ℝ) + s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
  have hrp : HasDerivAt (fun τ ↦ (1 + τ) ^ (-beta)) ((-beta) * (1 + s) ^ (-beta - 1)) s := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id s).const_add (1 : ℝ)).rpow_const (p := -beta) (Or.inl h1s))
  exact (((hrp.const_sub (1 : ℝ)).const_mul
    (alpha / (beta * (rho - 1)))).hasDerivWithinAt).congr_deriv
    (by rw [modKorfInact_apply]; field_simp [hb])

private lemma mul_cumInact_modKorf {alpha beta rho t : ℝ} (hb : beta ≠ 0) (hr : 1 < rho)
    (ht : 0 ≤ t) :
    (rho - 1) * cumInact (modKorfInact alpha beta rho) t =
      alpha / beta * (1 - (1 + t) ^ (-beta)) := by
  rw [cumInact_modKorf hb ht]; field_simp [hb, (sub_pos.mpr hr).ne']

private lemma cumInact_modKorf_pos {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta)
    (hr : 1 < rho) {t : ℝ} (ht : 0 < t) : 0 < cumInact (modKorfInact alpha beta rho) t := by
  rw [cumInact_modKorf hb.ne' ht.le]
  have hpow : (1 + t) ^ (-beta) < 1 := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + t), Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (Real.log_pos (by linarith)) (neg_neg_of_pos hb)
  exact mul_pos (div_pos ha (mul_pos hb (sub_pos.mpr hr))) (sub_pos.mpr hpow)

/-- Sharp `m_X > m_Y` threshold for the Modified Korf model. -/
noncomputable def modKorfMeanDiffTime (alpha beta rho : ℝ) : ℝ :=
  (1 + beta / alpha * Real.log (2 - rho)) ^ (-1 / beta) - 1
theorem modKorfMeanDiffTime_def (alpha beta : ℝ) : modKorfMeanDiffTime alpha beta =
    fun rho ↦ (1 + beta / alpha * Real.log (2 - rho)) ^ (-1 / beta) - 1 := by rfl
@[simp, grind =] theorem modKorfMeanDiffTime_apply (alpha beta rho : ℝ) :
    modKorfMeanDiffTime alpha beta rho =
      (1 + beta / alpha * Real.log (2 - rho)) ^ (-1 / beta) - 1 := by rfl

/-- Sharp underdispersion threshold for the Modified Korf model. -/
noncomputable def modKorfUnderdispTime (alpha beta rho : ℝ) : ℝ :=
  (1 - beta / alpha * Real.log (2 * rho / (1 + rho))) ^ (-1 / beta) - 1
theorem modKorfUnderdispTime_def (alpha beta : ℝ) : modKorfUnderdispTime alpha beta =
    fun rho ↦ (1 - beta / alpha * Real.log (2 * rho / (1 + rho))) ^ (-1 / beta) - 1 := by rfl
@[simp, grind =] theorem modKorfUnderdispTime_apply (alpha beta rho : ℝ) :
    modKorfUnderdispTime alpha beta rho =
      (1 - beta / alpha * Real.log (2 * rho / (1 + rho))) ^ (-1 / beta) - 1 := by rfl

/-- Table 6 variance limit `𝒱_{6,1}(t; j)` (`β → 0⁺`, `Var_X`). -/
noncomputable def modKorfV61 (alpha rho t : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * (1 + rho) * (1 + t) ^ alpha * ((1 + t) ^ alpha - 1) / (rho - 1)
theorem modKorfV61_def (alpha rho t : ℝ) : modKorfV61 alpha rho t = fun j : ℕ ↦
    (j : ℝ) * (1 + rho) * (1 + t) ^ alpha * ((1 + t) ^ alpha - 1) / (rho - 1) := by rfl
@[simp, grind =] theorem modKorfV61_apply (alpha rho t : ℝ) (j : ℕ) : modKorfV61 alpha rho t j =
    (j : ℝ) * (1 + rho) * (1 + t) ^ alpha * ((1 + t) ^ alpha - 1) / (rho - 1) := by rfl

/-- Table 6 variance limit `𝒱_{6,2}(j)` (`t → +∞`, `Var_Y`). -/
noncomputable def modKorfV62 (alpha beta rho : ℝ) (j : ℕ) : ℝ := (j : ℝ) *
  (-4 * alpha * Real.exp (alpha / beta) * rho + beta * (Real.exp (alpha / beta) - 1) *
    (1 + rho) * (Real.exp (alpha / beta) + rho)) / (beta * (rho - 1) ^ 3)
theorem modKorfV62_def (alpha beta rho : ℝ) : modKorfV62 alpha beta rho = fun j : ℕ ↦ (j : ℝ) *
    (-4 * alpha * Real.exp (alpha / beta) * rho + beta * (Real.exp (alpha / beta) - 1) *
      (1 + rho) * (Real.exp (alpha / beta) + rho)) / (beta * (rho - 1) ^ 3) := by rfl
@[simp, grind =] theorem modKorfV62_apply (alpha beta rho : ℝ) (j : ℕ) : modKorfV62 alpha beta
    rho j = (j : ℝ) * (-4 * alpha * Real.exp (alpha / beta) * rho + beta *
      (Real.exp (alpha / beta) - 1) * (1 + rho) * (Real.exp (alpha / beta) + rho)) /
      (beta * (rho - 1) ^ 3) := by rfl

/-- Table 6 variance limit `𝒱_{6,3}(t; j)` (`β → 0⁺`, `Var_Y`). -/
noncomputable def modKorfV63 (alpha rho t : ℝ) (j : ℕ) : ℝ := (j : ℝ) * ((1 + rho) *
  ((1 + t) ^ alpha - 1) * (rho + (1 + t) ^ alpha) -
  4 * alpha * rho * (1 + t) ^ alpha * Real.log (1 + t)) / (rho - 1) ^ 3
theorem modKorfV63_def (alpha rho t : ℝ) : modKorfV63 alpha rho t = fun j : ℕ ↦ (j : ℝ) *
    ((1 + rho) * ((1 + t) ^ alpha - 1) * (rho + (1 + t) ^ alpha) -
      4 * alpha * rho * (1 + t) ^ alpha * Real.log (1 + t)) / (rho - 1) ^ 3 := by rfl
@[simp, grind =] theorem modKorfV63_apply (alpha rho t : ℝ) (j : ℕ) : modKorfV63 alpha rho t j =
    (j : ℝ) * ((1 + rho) * ((1 + t) ^ alpha - 1) * (rho + (1 + t) ^ alpha) -
      4 * alpha * rho * (1 + t) ^ alpha * Real.log (1 + t)) / (rho - 1) ^ 3 := by rfl

/-- Table 6 covariance limit `𝒞_{6,1}(j)` (`t → +∞`). -/
noncomputable def modKorfC61 (alpha beta rho : ℝ) (j : ℕ) : ℝ := Real.exp (alpha / beta) *
  (j : ℝ) * (-2 * alpha * rho + beta * (Real.exp (alpha / beta) - 1) * (rho + 1)) /
  (beta * (rho - 1) ^ 2)
theorem modKorfC61_def (alpha beta rho : ℝ) : modKorfC61 alpha beta rho = fun j : ℕ ↦
    Real.exp (alpha / beta) * (j : ℝ) * (-2 * alpha * rho + beta *
      (Real.exp (alpha / beta) - 1) * (rho + 1)) / (beta * (rho - 1) ^ 2) := by rfl
@[simp, grind =] theorem modKorfC61_apply (alpha beta rho : ℝ) (j : ℕ) : modKorfC61 alpha beta
    rho j = Real.exp (alpha / beta) * (j : ℝ) * (-2 * alpha * rho + beta *
      (Real.exp (alpha / beta) - 1) * (rho + 1)) / (beta * (rho - 1) ^ 2) := by rfl

/-- Table 6 covariance limit `𝒞_{6,2}(t; j)` (`β → 0⁺`). -/
noncomputable def modKorfC62 (alpha rho t : ℝ) (j : ℕ) : ℝ := (j : ℝ) * (1 + t) ^ alpha *
  ((1 + rho) * (-1 + (1 + t) ^ alpha) - 2 * alpha * rho * Real.log (1 + t)) / (rho - 1) ^ 2
theorem modKorfC62_def (alpha rho t : ℝ) : modKorfC62 alpha rho t = fun j : ℕ ↦ (j : ℝ) *
    (1 + t) ^ alpha * ((1 + rho) * (-1 + (1 + t) ^ alpha) - 2 * alpha * rho * Real.log (1 + t)) /
    (rho - 1) ^ 2 := by rfl
@[simp, grind =] theorem modKorfC62_apply (alpha rho t : ℝ) (j : ℕ) : modKorfC62 alpha rho t j =
    (j : ℝ) * (1 + t) ^ alpha * ((1 + rho) * (-1 + (1 + t) ^ alpha) -
      2 * alpha * rho * Real.log (1 + t)) / (rho - 1) ^ 2 := by rfl

/-- Table 6 correlation index limit `ℛ_{6,1}(j)` (`t → +∞`). -/
noncomputable def modKorfR61 (alpha beta rho : ℝ) (j : ℕ) : ℝ := (1 + (j : ℝ) * (rho - 1) + rho +
  2 * alpha * rho / (beta * (1 - Real.exp (alpha / beta)))) / ((j : ℝ) * (rho - 1))
theorem modKorfR61_def (alpha beta rho : ℝ) : modKorfR61 alpha beta rho = fun j : ℕ ↦
    (1 + (j : ℝ) * (rho - 1) + rho + 2 * alpha * rho / (beta * (1 - Real.exp (alpha / beta)))) /
      ((j : ℝ) * (rho - 1)) := by rfl
@[simp, grind =] theorem modKorfR61_apply (alpha beta rho : ℝ) (j : ℕ) : modKorfR61 alpha beta
    rho j = (1 + (j : ℝ) * (rho - 1) + rho +
      2 * alpha * rho / (beta * (1 - Real.exp (alpha / beta)))) / ((j : ℝ) * (rho - 1)) := by rfl

/-- Table 6 correlation index limit `ℛ_{6,2}(t; j)` (`β → 0⁺`). -/
noncomputable def modKorfR62 (alpha rho t : ℝ) (j : ℕ) : ℝ := (1 + (j : ℝ) * (rho - 1) + rho -
  2 * alpha * rho * Real.log (1 + t) / ((1 + t) ^ alpha - 1)) / ((j : ℝ) * (rho - 1))
theorem modKorfR62_def (alpha rho t : ℝ) : modKorfR62 alpha rho t = fun j : ℕ ↦
    (1 + (j : ℝ) * (rho - 1) + rho -
      2 * alpha * rho * Real.log (1 + t) / ((1 + t) ^ alpha - 1)) / ((j : ℝ) * (rho - 1)) := by
  rfl
@[simp, grind =] theorem modKorfR62_apply (alpha rho t : ℝ) (j : ℕ) : modKorfR62 alpha rho t j =
    (1 + (j : ℝ) * (rho - 1) + rho -
      2 * alpha * rho * Real.log (1 + t) / ((1 + t) ^ alpha - 1)) / ((j : ℝ) * (rho - 1)) := by
  rfl

private lemma modKorf_lt_iff {alpha beta L t : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (ht : 0 ≤ t)
    (h : 0 < alpha - beta * L) : alpha / beta * (1 - (1 + t) ^ (-beta)) < L ↔
      t < (1 - beta / alpha * L) ^ (-1 / beta) - 1 := by
  have h1t : 0 < 1 + t := by linarith
  have hpos : 0 < 1 - beta / alpha * L := by
    rw [show (1 : ℝ) - beta / alpha * L = (alpha - beta * L) / alpha by field_simp [ha.ne']]
    exact div_pos h ha
  have hstep1 : alpha / beta * (1 - (1 + t) ^ (-beta)) < L ↔
      1 - beta / alpha * L < (1 + t) ^ (-beta) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb]
    nth_rw 2 [← mul_lt_mul_iff_right₀ ha]
    rw [show alpha * (1 - beta / alpha * L) = alpha - beta * L by field_simp [ha.ne']]
    constructor <;> intro h' <;> linarith
  rw [hstep1]
  have hinv : ((1 + t) ^ (-beta)) ^ (-1 / beta) = 1 + t := by
    rw [← Real.rpow_mul h1t.le, show (-beta) * (-1 / beta) = 1 by field_simp [hb.ne'],
      Real.rpow_one]
  have hinv2 : ((1 - beta / alpha * L) ^ (-1 / beta)) ^ (-beta) = 1 - beta / alpha * L := by
    rw [← Real.rpow_mul hpos.le, show (-1 / beta) * (-beta) = 1 by field_simp [hb.ne'],
      Real.rpow_one]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have h1 := Real.rpow_lt_rpow_of_neg hpos hlt
      (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hb)
    rw [hinv] at h1; linarith
  · have h1 := Real.rpow_lt_rpow_of_neg h1t
      (by linarith : 1 + t < (1 - beta / alpha * L) ^ (-1 / beta)) (neg_neg_of_pos hb)
    rwa [hinv2] at h1

section ModKorfMoments
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X Y : ℝ → Ω → ℕ)

/-- Modified Korf conditional mean `m_X(t; j)` (Table 3). -/
theorem meanX_modKorf {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * modKorfInact alpha beta rho s)
      (modKorfInact alpha beta rho) j] {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = (j : ℝ) * Real.exp (alpha / beta * (1 - (1 + t) ^ (-beta))) := by
  obtain ⟨hc, hnn⟩ := modKorf_hyp (beta := beta) ha hr
  rw [meanX_prop P X Y (rho := rho) (by linarith) hc hnn j ht, mul_cumInact_modKorf hb.ne' hr ht]

/-- Modified Korf conditional mean `m_Y(t; j)`. -/
theorem meanY_modKorf {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * modKorfInact alpha beta rho s)
      (modKorfInact alpha beta rho) j] {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = (j : ℝ) / (rho - 1) *
      (Real.exp (alpha / beta * (1 - (1 + t) ^ (-beta))) - 1) := by
  obtain ⟨hc, hnn⟩ := modKorf_hyp (beta := beta) ha hr
  rw [meanY_prop P X Y (rho := rho) (by linarith) hc hnn j ht, ite_rho_ne hr.ne',
    mul_cumInact_modKorf hb.ne' hr ht]

/-- Modified Korf conditional variance `Var_X(t; j)`. -/
theorem varX_modKorf {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * modKorfInact alpha beta rho s)
      (modKorfInact alpha beta rho) j] {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = (j : ℝ) * (rho + 1) / (rho - 1) *
      Real.exp (alpha / beta * (1 - (1 + t) ^ (-beta))) *
      (Real.exp (alpha / beta * (1 - (1 + t) ^ (-beta))) - 1) := by
  obtain ⟨hc, hnn⟩ := modKorf_hyp (beta := beta) ha hr
  rw [varX_prop P X Y (rho := rho) (by linarith) hc hnn j ht, ite_rho_ne hr.ne',
    mul_cumInact_modKorf hb.ne' hr ht]

/-- Modified Korf Fano factor `D_X(t; j)` (Table 3). -/
theorem fanoX_modKorf {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * modKorfInact alpha beta rho s) (modKorfInact alpha beta rho) j]
    {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t = (rho + 1) / (rho - 1) *
      (Real.exp (alpha / beta * (1 - (1 + t) ^ (-beta))) - 1) := by
  obtain ⟨hc, hnn⟩ := modKorf_hyp (beta := beta) ha hr
  rw [fanoX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    mul_cumInact_modKorf hb.ne' hr ht]

/-- Modified Korf coefficient of variation `σ_X(t; j)` (Table 3). -/
theorem cvX_modKorf {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * modKorfInact alpha beta rho s) (modKorfInact alpha beta rho) j]
    {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t = Real.sqrt ((1 + rho) / ((j : ℝ) * (rho - 1)) *
      (1 - Real.exp (alpha / beta * ((1 + t) ^ (-beta) - 1)))) := by
  obtain ⟨hc, hnn⟩ := modKorf_hyp (beta := beta) ha hr
  rw [cvX_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    mul_cumInact_modKorf hb.ne' hr ht,
    show -(alpha / beta * (1 - (1 + t) ^ (-beta))) = alpha / beta * ((1 + t) ^ (-beta) - 1) by
      ring, add_comm rho 1]

/-- Sharp `m_X > m_Y` characterization in the Modified Korf model. -/
theorem meanX_gt_meanY_modKorf {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta)
    (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * modKorfInact alpha beta rho s) (modKorfInact alpha beta rho) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t > meanY P Y t ↔ 2 ≤ rho ∨ (rho < 2 ∧
      (alpha + beta * Real.log (2 - rho) ≤ 0 ∨ t < modKorfMeanDiffTime alpha beta rho)) := by
  obtain ⟨hc, hnn⟩ := modKorf_hyp (beta := beta) ha hr
  by_cases h2 : 2 ≤ rho
  · exact iff_of_true (meanY_lt_meanX_prop P X Y (rho := rho) h2 hc hnn hj ht) (Or.inl h2)
  · have hlt2 : rho < 2 := lt_of_not_ge h2
    have hr1 : 0 < rho - 1 := sub_pos.mpr hr
    rw [meanX_gt_meanY_iff_prop P X Y (rho := rho) (by linarith) hlt2 hc hnn hj ht,
      ite_rho_ne hr.ne', lt_div_iff₀ hr1, mul_comm _ (rho - 1), mul_cumInact_modKorf hb.ne' hr ht,
      one_div, Real.log_inv]
    by_cases hle : alpha + beta * Real.log (2 - rho) ≤ 0
    · have hpow : 0 < (1 + t) ^ (-beta) := Real.rpow_pos_of_pos (by linarith) _
      exact iff_of_true (by rw [div_mul_eq_mul_div, div_lt_iff₀ hb]; nlinarith)
        (Or.inr ⟨hlt2, Or.inl hle⟩)
    · rw [modKorf_lt_iff ha hb ht (by linarith),
        show (1 - beta / alpha * -Real.log (2 - rho)) ^ (-1 / beta) - 1 =
          modKorfMeanDiffTime alpha beta rho by rw [modKorfMeanDiffTime_apply]; ring_nf]
      exact ⟨fun h ↦ Or.inr ⟨hlt2, Or.inr h⟩, fun h ↦ by
        rcases h with h | ⟨_, h | h⟩ <;> [exact absurd h h2; exact absurd h hle; exact h]⟩

/-- Sharp underdispersion characterization for `X(t)` in the Modified Korf model. -/
theorem isUnderdispersed_X_modKorf {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta)
    (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y
      (fun s ↦ rho * modKorfInact alpha beta rho s) (modKorfInact alpha beta rho) j]
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsUnderdispersed (fun ω ↦ (X t ω : ℝ)) P ↔
      alpha - beta * Real.log (2 * rho / (1 + rho)) ≤ 0 ∨
        t < modKorfUnderdispTime alpha beta rho := by
  obtain ⟨hc, hnn⟩ := modKorf_hyp (beta := beta) ha hr
  have hr1 : 0 < rho - 1 := sub_pos.mpr hr
  rw [isUnderdispersed_X_prop P X Y (rho := rho) (by linarith) hc hnn hj ht, ite_rho_ne hr.ne',
    lt_div_iff₀ hr1, mul_comm _ (rho - 1), mul_cumInact_modKorf hb.ne' hr ht, add_comm rho 1]
  by_cases hle : alpha - beta * Real.log (2 * rho / (1 + rho)) ≤ 0
  · have hpow : 0 < (1 + t) ^ (-beta) := Real.rpow_pos_of_pos (by linarith) _
    exact iff_of_true (by rw [div_mul_eq_mul_div, div_lt_iff₀ hb]; nlinarith) (Or.inl hle)
  · rw [modKorf_lt_iff ha hb ht (lt_of_not_ge hle), ← modKorfUnderdispTime_apply]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd h' hle) id⟩
end ModKorfMoments

section ModKorfLimits
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Table 5 and Table 6 time limits (`t → +∞`) for the Modified Korf model. -/
theorem tendsto_modKorf_atTop_t (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {alpha beta rho : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    [hp : IsTwoDimBirthDeathProcess P X Y (fun s ↦ rho * modKorfInact alpha beta rho s)
      (modKorfInact alpha beta rho) j] :
    Tendsto (meanX P X) atTop (𝓝 ((j : ℝ) * Real.exp (alpha / beta))) ∧
    Tendsto (meanY P Y) atTop (𝓝 ((j : ℝ) * (Real.exp (alpha / beta) - 1) / (rho - 1))) ∧
    Tendsto (varX P X) atTop
      (𝓝 (Real.exp (alpha / beta) * (Real.exp (alpha / beta) - 1) * (j : ℝ) * (rho + 1) /
        (rho - 1))) ∧
    Tendsto (varY P Y) atTop (𝓝 (modKorfV62 alpha beta rho j)) ∧
    Tendsto (covXY P X Y) atTop (𝓝 (modKorfC61 alpha beta rho j)) ∧
    Tendsto (corrIndex P X Y) atTop (𝓝 (modKorfR61 alpha beta rho j)) := by
  have hr1 : 0 < rho - 1 := sub_pos.mpr hr
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hM : Tendsto (cumInact (modKorfInact alpha beta rho)) atTop
      (𝓝 (alpha / (beta * (rho - 1)))) :=
    (tendsto_lim_eq ((tendsto_const_nhds.sub
      ((tendsto_rpow_neg_atTop hb).comp (tendsto_const_nhds.add_atTop tendsto_id))).const_mul
        (alpha / (beta * (rho - 1)))) (by ring)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (cumInact_modKorf hb.ne' ht).symm)
  have hmain := tendsto_prop_moments_of_tendsto_pos (fun _ ↦ P) (fun _ ↦ X) (fun _ ↦ Y)
    (fun _ ↦ modKorfInact alpha beta rho) id hr (div_pos ha (mul_pos hb hr1)) hj
    (Filter.Eventually.of_forall fun _ ↦ continuousOn_modKorfInact alpha beta rho)
    (Filter.Eventually.of_forall fun _ _ hs ↦ modKorfInact_nonneg ha hr hs)
    (eventually_ge_atTop 0) (Filter.Eventually.of_forall fun _ ↦ hp) hM
  have hL : (rho - 1) * (alpha / (beta * (rho - 1))) = alpha / beta := by
    field_simp [hb.ne', hr1.ne']
  have he1_ne : Real.exp (alpha / beta) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (div_pos ha hb)).ne'
  have h1e_ne : 1 - Real.exp (alpha / beta) ≠ 0 := fun h ↦ he1_ne (by linarith)
  refine ⟨tendsto_lim_eq hmain.1 (by rw [hL]),
    tendsto_lim_eq hmain.2.1 (by rw [hL]; ring),
    tendsto_lim_eq hmain.2.2.1 (by rw [hL]; ring),
    tendsto_lim_eq hmain.2.2.2.1 (by
      dsimp only; rw [hL, exp_two_mul_eq, modKorfV62_apply]; field_simp [hb.ne', hr1.ne']; ring),
    tendsto_lim_eq hmain.2.2.2.2.1 (by
      dsimp only; rw [hL, modKorfC61_apply]; field_simp [hb.ne', hr1.ne']; ring),
    tendsto_lim_eq hmain.2.2.2.2.2 (by
      rw [hL, modKorfR61_apply]; field_simp [hj_pos.ne', hr1.ne', hb.ne', he1_ne, h1e_ne]; ring)⟩

/-- Table 5 parameter limits (`α → 0⁺`) for the Modified Korf model. -/
theorem tendsto_modKorf_nhdsGT_zero_alpha (P : ℝ → Measure Ω) [∀ a, IsProbabilityMeasure (P a)]
    (X Y : ℝ → ℝ → Ω → ℕ) {beta rho : ℝ} (hb : 0 < beta) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ a > 0, IsTwoDimBirthDeathProcess (P a) (X a) (Y a)
      (fun s ↦ rho * modKorfInact a beta rho s) (modKorfInact a beta rho) j) :
    Tendsto (fun a ↦ meanX (P a) (X a) t) (𝓝[>] 0) (𝓝 (j : ℝ)) ∧
    Tendsto (fun a ↦ meanY (P a) (Y a) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a ↦ varX (P a) (X a) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a ↦ varY (P a) (Y a) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a ↦ covXY (P a) (X a) (Y a) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a ↦ corrIndex (P a) (X a) (Y a) t) (𝓝[>] 0) (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hM : Tendsto (fun a ↦ cumInact (modKorfInact a beta rho) t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      Filter.Eventually.mono self_mem_nhdsWithin fun a ha ↦ cumInact_modKorf_pos ha hb hr ht⟩
    have hc : ContinuousAt (fun a : ℝ ↦ a / (beta * (rho - 1)) * (1 - (1 + t) ^ (-beta))) 0 := by
      fun_prop
    exact ((by simpa using hc.tendsto : Tendsto (fun a : ℝ ↦
      a / (beta * (rho - 1)) * (1 - (1 + t) ^ (-beta))) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).congr' (Filter.Eventually.of_forall fun _ ↦
        (cumInact_modKorf hb.ne' ht.le).symm)
  exact tendsto_prop_moments_of_tendsto_zero P X Y (fun a ↦ modKorfInact a beta rho) (fun _ ↦ t)
    hr hj (Filter.Eventually.of_forall fun a ↦ continuousOn_modKorfInact a beta rho)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ ha _ hs ↦ modKorfInact_nonneg ha hr hs)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    (Filter.Eventually.mono self_mem_nhdsWithin fun a ha ↦ hproc a ha) hM

/-- Table 5 parameter limits (`α → +∞`) for the Modified Korf model. -/
theorem tendsto_modKorf_atTop_alpha (P : ℝ → Measure Ω) [∀ a, IsProbabilityMeasure (P a)]
    (X Y : ℝ → ℝ → Ω → ℕ) {beta rho : ℝ} (hb : 0 < beta) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ a > 0, IsTwoDimBirthDeathProcess (P a) (X a) (Y a)
      (fun s ↦ rho * modKorfInact a beta rho s) (modKorfInact a beta rho) j) :
    Tendsto (fun a ↦ meanX (P a) (X a) t) atTop atTop ∧
    Tendsto (fun a ↦ meanY (P a) (Y a) t) atTop atTop ∧
    Tendsto (fun a ↦ varX (P a) (X a) t) atTop atTop ∧
    Tendsto (fun a ↦ varY (P a) (Y a) t) atTop atTop ∧
    Tendsto (fun a ↦ covXY (P a) (X a) (Y a) t) atTop atTop ∧
    Tendsto (fun a ↦ corrIndex (P a) (X a) (Y a) t) atTop
      (𝓝 ((1 + (j : ℝ) * (rho - 1) + rho) / ((j : ℝ) * (rho - 1)))) := by
  have hc_pos : 0 < (1 - (1 + t) ^ (-beta)) / (beta * (rho - 1)) := by
    have h1 := cumInact_modKorf_pos one_pos hb hr ht
    rwa [cumInact_modKorf hb.ne' ht.le, one_div_mul_eq_div] at h1
  exact tendsto_prop_of_cumInact_atTop P X Y (fun a ↦ modKorfInact a beta rho) (fun _ ↦ t) hr hj
    ((eventually_gt_atTop 0).mono fun a ha ↦ ⟨continuousOn_modKorfInact a beta rho,
      fun _ hs ↦ modKorfInact_nonneg ha hr hs, ht.le, hproc a ha⟩)
    ((tendsto_id.atTop_mul_const hc_pos).congr fun _ ↦ by
      rw [cumInact_modKorf hb.ne' ht.le]; dsimp only [id_eq]; ring)

/-- Table 5 and Table 6 parameter limits (`β → 0⁺`) for the Modified Korf model. -/
theorem tendsto_modKorf_nhdsGT_zero_beta (P : ℝ → Measure Ω) [∀ b, IsProbabilityMeasure (P b)]
    (X Y : ℝ → ℝ → Ω → ℕ) {alpha rho : ℝ} (ha : 0 < alpha) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ b > 0, IsTwoDimBirthDeathProcess (P b) (X b) (Y b)
      (fun s ↦ rho * modKorfInact alpha b rho s) (modKorfInact alpha b rho) j) :
    Tendsto (fun b ↦ meanX (P b) (X b) t) (𝓝[>] 0) (𝓝 ((j : ℝ) * (1 + t) ^ alpha)) ∧
    Tendsto (fun b ↦ meanY (P b) (Y b) t) (𝓝[>] 0)
      (𝓝 ((j : ℝ) * (-1 + (1 + t) ^ alpha) / (rho - 1))) ∧
    Tendsto (fun b ↦ varX (P b) (X b) t) (𝓝[>] 0) (𝓝 (modKorfV61 alpha rho t j)) ∧
    Tendsto (fun b ↦ varY (P b) (Y b) t) (𝓝[>] 0) (𝓝 (modKorfV63 alpha rho t j)) ∧
    Tendsto (fun b ↦ covXY (P b) (X b) (Y b) t) (𝓝[>] 0) (𝓝 (modKorfC62 alpha rho t j)) ∧
    Tendsto (fun b ↦ corrIndex (P b) (X b) (Y b) t) (𝓝[>] 0) (𝓝 (modKorfR62 alpha rho t j)) := by
  have hr1 : 0 < rho - 1 := sub_pos.mpr hr
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have h1t : 0 < 1 + t := by linarith
  have hlog : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have hderiv : HasDerivAt (fun b : ℝ ↦ 1 - Real.exp (-b * Real.log (1 + t)))
      (Real.log (1 + t)) 0 := by
    have hlin : HasDerivAt (fun b : ℝ ↦ -b * Real.log (1 + t)) (-Real.log (1 + t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (Real.log (1 + t))
    simpa using hlin.exp.const_sub (1 : ℝ)
  have hslope : Tendsto (fun b : ℝ ↦ (1 - (1 + t) ^ (-b)) / b) (𝓝[>] 0)
      (𝓝 (Real.log (1 + t))) :=
    hderiv.tendsto_slope_zero_right.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun b _ ↦ by
      dsimp only; rw [Real.rpow_def_of_pos h1t]; simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
  have hM : Tendsto (fun b ↦ cumInact (modKorfInact alpha b rho) t) (𝓝[>] 0)
      (𝓝 (alpha * Real.log (1 + t) / (rho - 1))) :=
    (tendsto_lim_eq (hslope.const_mul (alpha / (rho - 1))) (by ring)).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun b hb ↦ by
        dsimp only; rw [cumInact_modKorf hb.ne' ht.le]; field_simp [hb.ne', hr1.ne'])
  have hmain := tendsto_prop_moments_of_tendsto_pos P X Y (fun b ↦ modKorfInact alpha b rho)
    (fun _ ↦ t) hr (div_pos (mul_pos ha hlog) hr1) hj
    (Filter.Eventually.of_forall fun b ↦ continuousOn_modKorfInact alpha b rho)
    (Filter.Eventually.of_forall fun _ _ hs ↦ modKorfInact_nonneg ha hr hs)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    (Filter.Eventually.mono self_mem_nhdsWithin fun b hb ↦ hproc b hb) hM
  have hL : (rho - 1) * (alpha * Real.log (1 + t) / (rho - 1)) = alpha * Real.log (1 + t) :=
    mul_div_cancel₀ _ hr1.ne'
  have heL : Real.exp (alpha * Real.log (1 + t)) = (1 + t) ^ alpha := by
    rw [Real.rpow_def_of_pos h1t, mul_comm]
  have hp1 : (1 + t) ^ alpha - 1 ≠ 0 :=
    sub_ne_zero.mpr (by rw [← heL]; exact (Real.one_lt_exp_iff.mpr (mul_pos ha hlog)).ne')
  refine ⟨tendsto_lim_eq hmain.1 (by rw [hL, heL]),
    tendsto_lim_eq hmain.2.1 (by rw [hL, heL]; ring),
    tendsto_lim_eq hmain.2.2.1 (by rw [hL, heL, modKorfV61_apply]; ring),
    tendsto_lim_eq hmain.2.2.2.1 (by
      dsimp only; rw [hL, exp_two_mul_eq, heL, modKorfV63_apply]; ring),
    tendsto_lim_eq hmain.2.2.2.2.1 (by dsimp only; rw [hL, heL, modKorfC62_apply]; ring),
    tendsto_lim_eq hmain.2.2.2.2.2 (by
      rw [hL, heL, modKorfR62_apply]; field_simp [hj_pos.ne', hr1.ne', hp1]; ring)⟩

/-- Repaired Table 5 parameter limits (`β → +∞`) for the Modified Korf model (`Var_Y → 0`). -/
theorem tendsto_modKorf_atTop_beta (P : ℝ → Measure Ω) [∀ b, IsProbabilityMeasure (P b)]
    (X Y : ℝ → ℝ → Ω → ℕ) {alpha rho : ℝ} (ha : 0 < alpha) (hr : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ b > 0, IsTwoDimBirthDeathProcess (P b) (X b) (Y b)
      (fun s ↦ rho * modKorfInact alpha b rho s) (modKorfInact alpha b rho) j) :
    Tendsto (fun b ↦ meanX (P b) (X b) t) atTop (𝓝 (j : ℝ)) ∧
    Tendsto (fun b ↦ meanY (P b) (Y b) t) atTop (𝓝 0) ∧
    Tendsto (fun b ↦ varX (P b) (X b) t) atTop (𝓝 0) ∧
    Tendsto (fun b ↦ varY (P b) (Y b) t) atTop (𝓝 0) ∧
    Tendsto (fun b ↦ covXY (P b) (X b) (Y b) t) atTop (𝓝 0) ∧
    Tendsto (fun b ↦ corrIndex (P b) (X b) (Y b) t) atTop (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have h1t : 0 < 1 + t := by linarith
  have hlog : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have hrp0 : Tendsto (fun b : ℝ ↦ (1 + t) ^ (-b)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hlog))).congr fun b ↦ by
      dsimp only [Function.comp_def, id_eq]; rw [Real.rpow_def_of_pos h1t]; congr 1; ring
  have hfac : Tendsto (fun b : ℝ ↦ alpha / (b * (rho - 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const (sub_pos.mpr hr))
  have hM : Tendsto (fun b ↦ cumInact (modKorfInact alpha b rho) t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_lim_eq (hfac.mul (tendsto_const_nhds.sub hrp0))
      (by ring)).congr' ((eventually_gt_atTop 0).mono fun _ hb ↦
        (cumInact_modKorf hb.ne' ht.le).symm),
      (eventually_gt_atTop 0).mono fun _ hb ↦ cumInact_modKorf_pos ha hb hr ht⟩
  exact tendsto_prop_moments_of_tendsto_zero P X Y (fun b ↦ modKorfInact alpha b rho) (fun _ ↦ t)
    hr hj (Filter.Eventually.of_forall fun b ↦ continuousOn_modKorfInact alpha b rho)
    (Filter.Eventually.of_forall fun _ _ hs ↦ modKorfInact_nonneg ha hr hs)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    ((eventually_gt_atTop 0).mono fun b hb ↦ hproc b hb) hM
end ModKorfLimits

section ModKorfErrata

/-- Canonical counterexample refuting Table 3 `m_X > m_Y` threshold and `t ≥ t̃` for Modified Korf
at `α = 1, β = 1, ρ = 3 / 2, j = 1`. -/
theorem erratum_modKorf_mean_comparison_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (3 / 2 : ℝ) * modKorfInact 1 1 (3 / 2) s) (modKorfInact 1 1 (3 / 2)) 1),
      Real.exp (-1 / 1) * (1 + (1 : ℝ) / 1 * Real.log (2 - 3 / 2)) <
        modKorfMeanDiffTime 1 1 (3 / 2) ∧
      meanX P canonicalSpreaders 0 > meanY P canonicalInactives 0 ∧
      ¬ (meanX P canonicalSpreaders 10 > meanY P canonicalInactives 10) := by
  refine exists_canonical_prop (by norm_num) (continuousOn_modKorfInact 1 1 (3 / 2))
    (fun _ hs ↦ modKorfInact_nonneg one_pos (by norm_num) hs) 1 fun P _ _ ↦ ?_
  have hlog2_lt := Real.log_two_lt_d9
  have hlog2_gt := Real.log_two_gt_d9
  have hloghalf : Real.log (2 - (3 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (2 - (3 / 2 : ℝ) : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hpos : 0 < 1 - Real.log 2 := by linarith
  have ht_eq : modKorfMeanDiffTime 1 1 (3 / 2) = (1 - Real.log 2)⁻¹ - 1 := by
    rw [modKorfMeanDiffTime_apply, hloghalf, div_one, one_mul,
      show (1 : ℝ) + -Real.log 2 = 1 - Real.log 2 by ring,
      show (-1 : ℝ) / 1 = -1 by norm_num, Real.rpow_neg_one]
  have ht_gt2 : 2 < modKorfMeanDiffTime 1 1 (3 / 2) := by
    rw [ht_eq]; have : 3 < (1 - Real.log 2)⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hpos]; linarith
    linarith
  have ht_lt10 : modKorfMeanDiffTime 1 1 (3 / 2) < 10 := by
    rw [ht_eq]
    have : (1 - Real.log 2)⁻¹ < 11 := by rw [inv_lt_comm₀ hpos (by norm_num)]; linarith
    linarith
  have hpaper : Real.exp (-1 / 1) * (1 + (1 : ℝ) / 1 * Real.log (2 - 3 / 2)) < 1 := by
    rw [hloghalf]; norm_num
    nlinarith [Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hm := fun {t : ℝ} (ht : 0 ≤ t) ↦ meanX_gt_meanY_modKorf P canonicalSpreaders
    canonicalInactives (alpha := 1) (beta := 1) (rho := 3 / 2) one_pos one_pos (by norm_num)
    le_rfl ht
  refine ⟨by linarith, (hm le_rfl).mpr (Or.inr ⟨by norm_num, Or.inr (by linarith)⟩), fun h ↦ ?_⟩
  rcases (hm (by norm_num)).mp h with _ | ⟨_, hle | _⟩
  · linarith
  · rw [hloghalf] at hle; linarith
  · linarith

/-- Canonical counterexample refuting Table 3 underdispersion `t ≥ t̃` and boundary equality for
Modified Korf at `α = 1, β = 1, ρ = 2, j = 1`. -/
theorem erratum_modKorf_underdispersion_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * modKorfInact 1 1 2 s) (modKorfInact 1 1 2) 1),
      0 < modKorfUnderdispTime 1 1 2 ∧ modKorfUnderdispTime 1 1 2 < 1 ∧
      ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders 0 ω : ℝ)) P ∧
      ¬ ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders 1 ω : ℝ)) P ∧
      ¬ ProbabilityTheory.IsUnderdispersed
        (fun ω ↦ (canonicalSpreaders (modKorfUnderdispTime 1 1 2) ω : ℝ)) P := by
  refine exists_canonical_prop (by norm_num) (continuousOn_modKorfInact 1 1 2)
    (fun _ hs ↦ modKorfInact_nonneg one_pos (by norm_num) hs) 1 fun P _ _ ↦ ?_
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog43_le : Real.log (4 / 3) ≤ 1 / 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have h43 : 2 * (2 : ℝ) / (1 + 2) = 4 / 3 := by norm_num
  have hpos : 0 < 1 - Real.log (4 / 3) := by linarith
  have ht_eq : modKorfUnderdispTime 1 1 2 = (1 - Real.log (4 / 3))⁻¹ - 1 := by
    rw [modKorfUnderdispTime_apply, h43, div_one, one_mul,
      show (-1 : ℝ) / 1 = -1 by norm_num, Real.rpow_neg_one]
  have ht_pos : 0 < modKorfUnderdispTime 1 1 2 := by
    rw [ht_eq]; have : 1 < (1 - Real.log (4 / 3))⁻¹ := by rw [lt_inv_comm₀ one_pos hpos]; linarith
    linarith
  have ht_lt1 : modKorfUnderdispTime 1 1 2 < 1 := by
    rw [ht_eq]; have : (1 - Real.log (4 / 3))⁻¹ < 2 := by rw [inv_lt_comm₀ hpos two_pos]; linarith
    linarith
  have hu := fun {t : ℝ} (ht : 0 ≤ t) ↦ isUnderdispersed_X_modKorf P canonicalSpreaders
    canonicalInactives (alpha := 1) (beta := 1) (rho := 2) one_pos one_pos (by norm_num) le_rfl ht
  refine ⟨ht_pos, ht_lt1, (hu le_rfl).mpr (Or.inr ht_pos), fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (hu zero_le_one).mp h with hle | _ <;> [rw [h43] at hle; skip] <;> linarith
  · rcases (hu ht_pos.le).mp h with hle | _ <;> [rw [h43] at hle; skip] <;> linarith

/-- Canonical counterexample refuting Table 5 `Var_Y → +∞` as `β → +∞` for Modified Korf
at `α = 1, ρ = 2, j = 1, t = 1`. -/
theorem erratum_modKorf_beta_atTop_varY_counterexample :
    ∃ (P : ℝ → Measure CanonicalSpace) (hp : ∀ b, IsProbabilityMeasure (P b)),
      (∀ b > 0, @IsTwoDimBirthDeathProcess CanonicalSpace _ (P b) (hp b)
        canonicalSpreaders canonicalInactives
        (fun s ↦ (2 : ℝ) * modKorfInact 1 b 2 s) (modKorfInact 1 b 2) 1) ∧
      Tendsto (fun b ↦ varY (P b) canonicalInactives 1) atTop (𝓝 0) ∧
      ¬ Tendsto (fun b ↦ varY (P b) canonicalInactives 1) atTop atTop := by
  obtain ⟨P, hp, hproc⟩ := exists_param_prop (fun b ↦ modKorfInact 1 b 2) 2 1 (fun b ↦ b > 0) 1
    one_pos (fun b _ ↦ continuousOn_modKorfInact 1 b 2)
    (fun _ _ _ hs ↦ modKorfInact_nonneg one_pos (by norm_num) hs) (by norm_num)
  have hlim := (@tendsto_modKorf_atTop_beta CanonicalSpace _ P hp (fun _ ↦ canonicalSpreaders)
    (fun _ ↦ canonicalInactives) 1 2 one_pos (by norm_num) 1 le_rfl 1 one_pos hproc).2.2.2.1
  exact ⟨P, hp, hproc, hlim, not_tendsto_atTop_of_tendsto_nhds hlim⟩
end ModKorfErrata

end ModifiedKorf

end Papers.arxiv_2405_06123
