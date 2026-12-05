module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Hejazi, Modjtaba Shokrian Zini, Juan
   Miguel Arrazola, "Better bounds for low-energy product formulas", arXiv:2402.10362,
   https://arxiv.org/abs/2402.10362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10362.NestedCommutators
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generator, Interaction-Picture Dyson Series, and Coefficient Bounds

This module formalizes the differential equations, Dyson-series representations, and Hadamard
coefficient `L^1` bounds of Section III and Supplemental Material Sections II–III:

1. Product-formula Schrödinger equation (Supplemental Material Eqs. (12)–(13)):
   `\frac{d}{ds} \mathcal{W}(s) = -i \mathcal{F}(s) \mathcal{W}(s)`
   and its left Dyson-series representation (Main Eq. (11)).
2. Interaction-picture Dyson-series factorization (Supplemental Material Eqs. (16), (18)):
   `\mathcal{W}(s) = e^{-iHs} \mathcal{T}\exp(-i \int_0^s \mathcal{E}^I(\sigma)\,d\sigma)`.
3. Variation-of-constants integral representation of `\mathcal{W}(s) - e^{-iHs}`
   (Supplemental Material Eqs. (31)–(32)).
4. Exact `L^1` bounds on the Hadamard coefficients `f_{\{m_i\},m}` and `f^I_{\{m_i\},m}`:
   `\sum |f_n| \le A^{n+1} / n!` and `\sum |f^I_N| \le A (M + A)^N / N!`.

## Main results

- `hasDerivAt_eval`: `\frac{d}{ds}\mathcal{W}(s) = -i \mathcal{F}(s)\mathcal{W}(s)`.
- `eval_eq_dysonSeriesLeft`: Dyson-series formula for `\mathcal{W}(s)`.
- `eval_eq_timeEvolution_mul_interactionDyson`: interaction-picture Dyson-series factorization.
- `eval_sub_timeEvolution_eq_integral`: integral representation of `\mathcal{W}(s) - e^{-iHs}`.
- `norm_eval_sub_timeEvolution_le_integral`: `\int_0^s \|\mathcal{E}(\sigma)\|\,d\sigma` bound.
- `fWeightSum_le`, `fWeightSumI_le`: factorial `L^1` bounds for `f` and `f^I`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10362

open scoped Nat
open intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Derivatives, Continuity, and Dyson Series -/

section DerivativesAndDyson

omit [FiniteDimensional ℂ E] in
/-- Derivative of `t ↦ exp((-i a t) • A)` in `E →L[ℂ] E`. -/
theorem hasDerivAt_exp_neg_I_smul (A : E →L[ℂ] E) (a s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-Complex.I * ((a * t : ℝ) : ℂ)) • A))
      (((-Complex.I * (a : ℂ)) • A) *
        NormedSpace.exp ((-Complex.I * ((a * s : ℝ) : ℂ)) • A)) s := by
  have hsmul : ∀ t : ℝ,
      (-Complex.I * ((a * t : ℝ) : ℂ)) • A = t • ((-Complex.I * (a : ℂ)) • A) := by
    intro t
    rw [← algebraMap_smul ℂ t, smul_smul]
    congr 1
    change -Complex.I * ((a * t : ℝ) : ℂ) = (t : ℂ) * (-Complex.I * (a : ℂ))
    push_cast
    ring
  have hfun : (fun t : ℝ ↦ NormedSpace.exp ((-Complex.I * ((a * t : ℝ) : ℂ)) • A)) =
      fun t : ℝ ↦ NormedSpace.exp (t • ((-Complex.I * (a : ℂ)) • A)) := by
    funext t
    rw [hsmul t]
  rw [hfun]
  refine (hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I * (a : ℂ)) • A) s).congr_deriv ?_
  rw [hsmul s]

/-- Derivative of exact time evolution `t ↦ e^{-i H t}`. -/
theorem hasDerivAt_timeEvolution (H : LocalHamiltonian E V) (s : ℝ) :
    HasDerivAt H.timeEvolution (((-Complex.I) • H.totalOp) * H.timeEvolution s) s := by
  have hfun : H.timeEvolution =
      fun t : ℝ ↦ NormedSpace.exp ((-Complex.I * ((1 * t : ℝ) : ℂ)) • H.totalOp) := by
    funext t
    simp [LocalHamiltonian.timeEvolution_eq]
  rw [hfun]
  refine (hasDerivAt_exp_neg_I_smul H.totalOp 1 s).congr_deriv ?_
  simp

/-- Continuity of `H.timeEvolution`. -/
theorem continuous_timeEvolution (H : LocalHamiltonian E V) : Continuous H.timeEvolution :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_timeEvolution H s).continuousAt

/-- Derivative of `t ↦ e^{i H t} = H.timeEvolution (-t)`. -/
theorem hasDerivAt_timeEvolution_neg (H : LocalHamiltonian E V) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ H.timeEvolution (-t))
      ((Complex.I • H.totalOp) * H.timeEvolution (-s)) s := by
  have hfun : (fun t : ℝ ↦ H.timeEvolution (-t)) =
      fun t : ℝ ↦ NormedSpace.exp ((-Complex.I * ((-1 * t : ℝ) : ℂ)) • H.totalOp) := by
    funext t
    rw [LocalHamiltonian.timeEvolution_eq]
    congr 2
    push_cast
    ring
  rw [hfun]
  refine (hasDerivAt_exp_neg_I_smul H.totalOp (-1) s).congr_deriv ?_
  rw [LocalHamiltonian.timeEvolution_eq]
  congr 1
  · simp
  · congr 2
    push_cast
    ring

/-- Derivative of a single stage exponential `t ↦ e^{-i a_\nu t H_{m_\nu}}`. -/
theorem hasDerivAt_stageExp (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (ν : Fin W.numStages) (s : ℝ) :
    HasDerivAt (W.stageExp H ν)
      (((-Complex.I * (W.coeff ν : ℂ)) • H.groupOp (W.idx ν)) * W.stageExp H ν s) s := by
  have hfun : W.stageExp H ν =
      fun t : ℝ ↦ NormedSpace.exp ((-Complex.I * ((W.coeff ν * t : ℝ) : ℂ)) •
        H.groupOp (W.idx ν)) := by
    funext t
    exact W.stageExp_eq H ν t
  rw [hfun]
  exact hasDerivAt_exp_neg_I_smul (H.groupOp (W.idx ν)) (W.coeff ν) s

/-- Partial generator formed from stages `ν ≥ k`. -/
private def suffixGenerator (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (k : ℕ) (s : ℝ) : E →L[ℂ] E :=
  ∑ ν : Fin W.numStages,
    if k ≤ ν.val then
      (W.coeff ν : ℂ) • (W.tailProd H ν s * H.groupOp (W.idx ν) * star (W.tailProd H ν s))
    else
      0

private theorem suffixGenerator_ge (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {k : ℕ} (hk : W.numStages ≤ k) (s : ℝ) :
    suffixGenerator H W k s = 0 := by
  unfold suffixGenerator
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  have : ¬ (k ≤ ν.val) := by omega
  simp [this]

private theorem suffixGenerator_lt (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {k : ℕ} (hk : k < W.numStages) (s : ℝ) :
    suffixGenerator H W k s =
      suffixGenerator H W (k + 1) s +
        (W.coeff ⟨k, hk⟩ : ℂ) •
          (W.tailProd H ⟨k, hk⟩ s * H.groupOp (W.idx ⟨k, hk⟩) * star (W.tailProd H ⟨k, hk⟩ s)) := by
  unfold suffixGenerator
  let fk : Fin W.numStages → E →L[ℂ] E := fun ν ↦
    if k ≤ ν.val then
      (W.coeff ν : ℂ) • (W.tailProd H ν s * H.groupOp (W.idx ν) * star (W.tailProd H ν s))
    else 0
  let fk1 : Fin W.numStages → E →L[ℂ] E := fun ν ↦
    if k + 1 ≤ ν.val then
      (W.coeff ν : ℂ) • (W.tailProd H ν s * H.groupOp (W.idx ν) * star (W.tailProd H ν s))
    else 0
  change ∑ ν, fk ν = (∑ ν, fk1 ν) + _
  rw [← Finset.add_sum_erase Finset.univ fk (Finset.mem_univ (⟨k, hk⟩ : Fin W.numStages))]
  rw [← Finset.add_sum_erase Finset.univ fk1 (Finset.mem_univ (⟨k, hk⟩ : Fin W.numStages))]
  have h1 : fk ⟨k, hk⟩ = (W.coeff ⟨k, hk⟩ : ℂ) •
      (W.tailProd H ⟨k, hk⟩ s * H.groupOp (W.idx ⟨k, hk⟩) * star (W.tailProd H ⟨k, hk⟩ s)) := by
    simp [fk]
  have h2 : fk1 ⟨k, hk⟩ = 0 := by simp [fk1]
  have hrest :
      ∑ ν ∈ Finset.univ.erase (⟨k, hk⟩ : Fin W.numStages), fk ν =
      ∑ ν ∈ Finset.univ.erase (⟨k, hk⟩ : Fin W.numStages), fk1 ν := by
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hne : ν.val ≠ k := fun h ↦ (Finset.mem_erase.mp hν).1 (Fin.ext h)
    have hiff : k ≤ ν.val ↔ k + 1 ≤ ν.val := by omega
    simp only [fk, fk1, hiff]
  rw [h1, h2, zero_add, hrest, add_comm]

private theorem suffixGenerator_zero (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) :
    suffixGenerator H W 0 s = W.generator H s := by
  simp [suffixGenerator, ProductFormula.generator_eq]

/-- Derivative of `t ↦ W.suffixProd H t k`. -/
private theorem hasDerivAt_suffixProd (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (k : ℕ) (s : ℝ) :
    HasDerivAt (fun t ↦ W.suffixProd H t k)
      (((-Complex.I) • suffixGenerator H W k s) * W.suffixProd H s k) s := by
  induction hd : W.numStages - k generalizing k with
  | zero =>
    have hk : W.numStages ≤ k := Nat.sub_eq_zero_iff_le.mp hd
    have hfun : (fun t ↦ W.suffixProd H t k) = fun _ ↦ 1 :=
      funext fun t ↦ W.suffixProd_ge H t hk
    rw [hfun, suffixGenerator_ge H W hk s]
    simpa using hasDerivAt_const s (1 : E →L[ℂ] E)
  | succ r ih =>
    have hk : k < W.numStages := by omega
    have hfun : (fun t ↦ W.suffixProd H t k) =
        fun t ↦ W.suffixProd H t (k + 1) * W.stageExp H ⟨k, hk⟩ t :=
      funext fun t ↦ W.suffixProd_lt H t hk
    rw [hfun]
    have h1 := ih (k + 1) (by omega)
    have h2 := hasDerivAt_stageExp H W ⟨k, hk⟩ s
    refine (h1.mul h2).congr_deriv ?_
    have hu := W.suffixProd_mem_unitary H s (k + 1)
    have hstar : star (W.suffixProd H s (k + 1)) * W.suffixProd H s (k + 1) = 1 :=
      (Unitary.mem_iff.mp hu).1
    rw [suffixGenerator_lt H W hk s, W.tailProd_eq_suffixProd H ⟨k, hk⟩ s,
      W.suffixProd_lt H s hk, smul_add, add_mul, mul_assoc]
    congr 1
    calc W.suffixProd H s (k + 1) *
            (((-Complex.I * (W.coeff ⟨k, hk⟩ : ℂ)) • H.groupOp (W.idx ⟨k, hk⟩)) *
              W.stageExp H ⟨k, hk⟩ s)
        = (-Complex.I * (W.coeff ⟨k, hk⟩ : ℂ)) •
            (W.suffixProd H s (k + 1) * H.groupOp (W.idx ⟨k, hk⟩) *
              (1 * W.stageExp H ⟨k, hk⟩ s)) := by
            rw [one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = (-Complex.I * (W.coeff ⟨k, hk⟩ : ℂ)) •
            (W.suffixProd H s (k + 1) * H.groupOp (W.idx ⟨k, hk⟩) *
              ((star (W.suffixProd H s (k + 1)) * W.suffixProd H s (k + 1)) *
                W.stageExp H ⟨k, hk⟩ s)) := by
            rw [hstar]
      _ = ((-Complex.I) • ((W.coeff ⟨k, hk⟩ : ℂ) •
            (W.suffixProd H s (k + 1) * H.groupOp (W.idx ⟨k, hk⟩) *
              star (W.suffixProd H s (k + 1))))) *
            (W.suffixProd H s (k + 1) * W.stageExp H ⟨k, hk⟩ s) := by
            rw [smul_smul, smul_mul_assoc]
            simp only [mul_assoc]

/-- Product-formula Schrödinger equation (Supplemental Material Eq. (12)):
`\frac{d}{ds} \mathcal{W}(s) = -i \mathcal{F}(s) \mathcal{W}(s)`. -/
theorem hasDerivAt_eval (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) :
    HasDerivAt (W.eval H) (((-Complex.I) • W.generator H s) * W.eval H s) s := by
  have hfun : W.eval H = fun t ↦ W.suffixProd H t 0 := funext fun t ↦ W.eval_eq_suffixProd H t
  rw [hfun, ← suffixGenerator_zero H W s]
  exact hasDerivAt_suffixProd H W 0 s

/-- Continuity of `t ↦ W.suffixProd H t k`. -/
theorem continuous_suffixProd (H : LocalHamiltonian E V) (W : ProductFormula H.M) (k : ℕ) :
    Continuous fun t ↦ W.suffixProd H t k :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_suffixProd H W k s).continuousAt

/-- Continuity of `t ↦ W.tailProd H ν t`. -/
theorem continuous_tailProd (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (ν : Fin W.numStages) : Continuous fun t ↦ W.tailProd H ν t := by
  have hfun : (fun t ↦ W.tailProd H ν t) = fun t ↦ W.suffixProd H t (ν.val + 1) :=
    funext fun t ↦ W.tailProd_eq_suffixProd H ν t
  rw [hfun]
  exact continuous_suffixProd H W (ν.val + 1)

/-- Continuity of `W.eval H`. -/
theorem continuous_eval (H : LocalHamiltonian E V) (W : ProductFormula H.M) :
    Continuous (W.eval H) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_eval H W s).continuousAt

/-- Continuity of `W.generator H`. -/
theorem continuous_generator (H : LocalHamiltonian E V) (W : ProductFormula H.M) :
    Continuous (W.generator H) := by
  have hfun : W.generator H = fun s ↦ ∑ ν : Fin W.numStages,
      ((W.coeff ν : ℂ) • (W.tailProd H ν s * H.groupOp (W.idx ν) * star (W.tailProd H ν s))) :=
    funext fun s ↦ W.generator_eq H s
  rw [hfun]
  have hterm : ∀ ν : Fin W.numStages,
      Continuous fun s ↦ (W.coeff ν : ℂ) •
        (W.tailProd H ν s * H.groupOp (W.idx ν) * star (W.tailProd H ν s)) := fun ν ↦
    (((continuous_tailProd H W ν).mul continuous_const).mul
      (continuous_tailProd H W ν).star).const_smul (W.coeff ν : ℂ)
  classical
  induction (Finset.univ : Finset (Fin W.numStages)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert ν s hν ih =>
    simp_rw [Finset.sum_insert hν]
    exact (hterm ν).add ih

/-- Continuity of `W.errorOp H`. -/
theorem continuous_errorOp (H : LocalHamiltonian E V) (W : ProductFormula H.M) :
    Continuous (W.errorOp H) := by
  have hfun : W.errorOp H = fun s ↦ W.generator H s - H.totalOp :=
    funext fun s ↦ W.errorOp_eq H s
  rw [hfun]
  exact (continuous_generator H W).sub continuous_const

/-- Continuity of `W.interactionErrorOp H`. -/
theorem continuous_interactionErrorOp (H : LocalHamiltonian E V) (W : ProductFormula H.M) :
    Continuous (W.interactionErrorOp H) := by
  have hfun : W.interactionErrorOp H =
      fun s ↦ H.timeEvolution (-s) * W.errorOp H s * H.timeEvolution s :=
    funext fun s ↦ W.interactionErrorOp_eq H s
  rw [hfun]
  exact (((continuous_timeEvolution H).comp continuous_neg).mul (continuous_errorOp H W)).mul
    (continuous_timeEvolution H)

/-- Dyson-series representation of `\mathcal{W}(s)` (Section III Eq. (11),
Supplemental Material Eq. (13)). -/
theorem eval_eq_dysonSeriesLeft (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) :
    W.eval H s = TauCeti.dysonSeriesLeft (fun t ↦ (-Complex.I) • W.generator H t) s := by
  have hp : Continuous (fun t ↦ (-Complex.I) • W.generator H t) :=
    (continuous_generator H W).const_smul (-Complex.I)
  have h := TauCeti.eq_dysonSeriesLeft_mul hp (hasDerivAt_eval H W) s
  simpa [ProductFormula.eval_zero] using h

/-- Interaction-picture unitary `e^{iHs} \mathcal{W}(s)` equals the left Dyson series of
`-i \mathcal{E}^I(t)` (Supplemental Material Eqs. (16), (18)). -/
theorem timeEvolution_neg_mul_eval_eq_dysonSeriesLeft (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) (s : ℝ) :
    H.timeEvolution (-s) * W.eval H s =
      TauCeti.dysonSeriesLeft (fun t ↦ (-Complex.I) • W.interactionErrorOp H t) s := by
  have hp : Continuous (fun t ↦ (-Complex.I) • W.interactionErrorOp H t) :=
    (continuous_interactionErrorOp H W).const_smul (-Complex.I)
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun τ ↦ H.timeEvolution (-τ) * W.eval H τ)
        (((-Complex.I) • W.interactionErrorOp H t) * (H.timeEvolution (-t) * W.eval H t)) t := by
    intro t
    refine ((hasDerivAt_timeEvolution_neg H t).mul (hasDerivAt_eval H W t)).congr_deriv ?_
    have hcomm : Commute H.totalOp (H.timeEvolution (-t)) := by
      rw [LocalHamiltonian.timeEvolution_eq]
      exact (commute_exp_smul_of_commute (Commute.refl H.totalOp) _).symm
    have hmul : H.timeEvolution t * H.timeEvolution (-t) = 1 := by
      rw [← H.timeEvolution_add, add_neg_cancel, H.timeEvolution_eq]
      simp
    rw [W.interactionErrorOp_eq, W.errorOp_eq]
    calc (Complex.I • H.totalOp) * H.timeEvolution (-t) * W.eval H t +
            H.timeEvolution (-t) * (((-Complex.I) • W.generator H t) * W.eval H t)
        = (-Complex.I) • (H.timeEvolution (-t) * (W.generator H t - H.totalOp) *
            (1 * W.eval H t)) := by
            simp only [one_mul, mul_sub, sub_mul, smul_sub, neg_smul, sub_neg_eq_add,
              smul_mul_assoc, mul_smul_comm, mul_assoc, hcomm.eq, neg_mul, mul_neg]
            abel
      _ = (-Complex.I) • (H.timeEvolution (-t) * (W.generator H t - H.totalOp) *
            ((H.timeEvolution t * H.timeEvolution (-t)) * W.eval H t)) := by
            rw [hmul]
      _ = ((-Complex.I) • (H.timeEvolution (-t) * (W.generator H t - H.totalOp) *
            H.timeEvolution t)) * (H.timeEvolution (-t) * W.eval H t) := by
            rw [smul_mul_assoc]
            simp only [mul_assoc]
  have h := TauCeti.eq_dysonSeriesLeft_mul hp hderiv s
  simpa [LocalHamiltonian.timeEvolution_eq] using h

/-- Interaction-picture Dyson-series factorization of `\mathcal{W}(s)` (Supplemental Material
Eqs. (16), (18)):
`\mathcal{W}(s) = e^{-iHs} \mathcal{T}\exp(-i \int_0^s \mathcal{E}^I(\sigma)\,d\sigma)`. -/
theorem eval_eq_timeEvolution_mul_interactionDyson (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) (s : ℝ) :
    W.eval H s =
      H.timeEvolution s *
        TauCeti.dysonSeriesLeft (fun t ↦ (-Complex.I) • W.interactionErrorOp H t) s := by
  rw [← timeEvolution_neg_mul_eval_eq_dysonSeriesLeft H W s, ← mul_assoc, ← H.timeEvolution_add,
    add_neg_cancel, H.timeEvolution_eq]
  simp

/-- Variation-of-constants integral identity (Supplemental Material Eq. (31)):
`\mathcal{W}(s) - e^{-iHs}` equals
`-i \int_0^s e^{-iH(s-\sigma)} \mathcal{E}(\sigma) \mathcal{W}(\sigma)\,d\sigma`. -/
theorem eval_sub_timeEvolution_eq_integral (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (s : ℝ) :
    W.eval H s - H.timeEvolution s =
      ∫ σ in (0 : ℝ)..s,
        (-Complex.I) • (H.timeEvolution (s - σ) * W.errorOp H σ * W.eval H σ) := by
  let g : ℝ → E →L[ℂ] E := fun σ ↦ H.timeEvolution (s - σ) * W.eval H σ
  let f : ℝ → E →L[ℂ] E := fun σ ↦
    (-Complex.I) • (H.timeEvolution (s - σ) * W.errorOp H σ * W.eval H σ)
  have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) s, HasDerivAt g (f σ) σ := by
    intro σ _
    have hsplit : (fun τ : ℝ ↦ H.timeEvolution (s - τ)) =
        fun τ ↦ H.timeEvolution s * H.timeEvolution (-τ) := by
      funext τ
      rw [sub_eq_add_neg, H.timeEvolution_add]
    have hcomm_s : Commute H.totalOp (H.timeEvolution s) := by
      rw [LocalHamiltonian.timeEvolution_eq]
      exact (commute_exp_smul_of_commute (Commute.refl H.totalOp) _).symm
    have h1 : HasDerivAt (fun τ ↦ H.timeEvolution (s - τ))
        ((Complex.I • H.totalOp) * H.timeEvolution (s - σ)) σ := by
      rw [hsplit]
      refine ((hasDerivAt_timeEvolution_neg H σ).const_mul (H.timeEvolution s)).congr_deriv ?_
      rw [sub_eq_add_neg, H.timeEvolution_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        ← mul_assoc, ← hcomm_s.eq, mul_assoc]
    refine (h1.mul (hasDerivAt_eval H W σ)).congr_deriv ?_
    have hcomm : Commute H.totalOp (H.timeEvolution (s - σ)) := by
      rw [LocalHamiltonian.timeEvolution_eq]
      exact (commute_exp_smul_of_commute (Commute.refl H.totalOp) _).symm
    simp only [f, W.errorOp_eq, mul_sub, sub_mul, smul_sub, neg_smul, sub_neg_eq_add,
      smul_mul_assoc, mul_smul_comm, mul_assoc, hcomm.eq, neg_mul, mul_neg]
    abel
  have hcont : Continuous f := by
    refine (((continuous_timeEvolution H).comp (continuous_const.sub continuous_id)).mul
      (continuous_errorOp H W)).mul (continuous_eval H W) |>.const_smul (-Complex.I)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 s)
  have hg_s : g s = W.eval H s := by
    simp [g, LocalHamiltonian.timeEvolution_eq]
  have hg_0 : g 0 = H.timeEvolution s := by
    simp [g]
  rw [hftc, hg_s, hg_0]

/-- Integral error bound (Supplemental Material Eq. (32)):
`\|\mathcal{W}(s) - e^{-iHs}\| \le \int_0^s \|\mathcal{E}(\sigma)\|\,d\sigma` for `s \ge 0`. -/
theorem norm_eval_sub_timeEvolution_le_integral (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖W.eval H s - H.timeEvolution s‖ ≤ ∫ σ in (0 : ℝ)..s, ‖W.errorOp H σ‖ := by
  rw [eval_sub_timeEvolution_eq_integral H W s]
  refine intervalIntegral.norm_integral_le_of_norm_le hs ?_
    ((continuous_errorOp H W).norm.intervalIntegrable 0 s)
  refine MeasureTheory.ae_of_all _ fun σ _ ↦ ?_
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul, mul_assoc,
    norm_unitary_mul (H.timeEvolution_mem_unitary (s - σ)),
    norm_mul_unitary (W.eval_mem_unitary H σ)]

end DerivativesAndDyson

/-! ### `L^1` Coefficient Bounds for `fCoeff` and `fCoeffI` -/

section CoefficientBounds

/-- Concatenate a `k`-tuple and an `(n - k)`-tuple into an `n`-tuple (`k ≤ n`). -/
def splitConcat {M : ℕ} {n k : ℕ} (hk : k ≤ n)
    (pref : Fin k → Fin M) (suff : Fin (n - k) → Fin M) : Fin n → Fin M :=
  fun i ↦ if h : i.val < k then pref ⟨i.val, h⟩ else suff ⟨i.val - k, by omega⟩

/-- Equivalence splitting `Fin n → Fin M` at index `k ≤ n` into prefix and suffix functions. -/
def splitEquiv {M : ℕ} {n k : ℕ} (hk : k ≤ n) :
    ((Fin k → Fin M) × (Fin (n - k) → Fin M)) ≃ (Fin n → Fin M) where
  toFun p := splitConcat hk p.1 p.2
  invFun seq := (fun j ↦ seq ⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
    fun i ↦ seq ⟨k + i.val, by omega⟩)
  left_inv p := by
    ext j
    · simp [splitConcat, j.isLt]
    · have hnot : ¬ (k + j.val < k) := by omega
      simp [splitConcat, hnot]
  right_inv seq := by
    funext i
    simp only [splitConcat]
    split_ifs with h
    · rfl
    · congr 1
      exact Fin.ext (by dsimp; omega)

/-- Evaluating `splitConcat` on suffix indices recovers `suff`. -/
theorem splitConcat_suffix {M : ℕ} {n k : ℕ} (hk : k ≤ n)
    (pref : Fin k → Fin M) (suff : Fin (n - k) → Fin M) :
    (fun i : Fin (n - k) ↦ splitConcat hk pref suff ⟨k + i.val, by omega⟩) = suff := by
  funext i
  have hnot : ¬ (k + i.val < k) := by omega
  simp [splitConcat, hnot]

/-- Explicit pointwise formula for `splitConcat`. -/
theorem splitConcat_apply {M : ℕ} {n k : ℕ} (hk : k ≤ n)
    (pref : Fin k → Fin M) (suff : Fin (n - k) → Fin M) (i : Fin n) :
    splitConcat hk pref suff i =
      if h : i.val < k then pref ⟨i.val, h⟩ else suff ⟨i.val - k, by omega⟩ := by rfl

/-- Explicit forward map of `splitEquiv`. -/
theorem splitEquiv_apply {M : ℕ} {n k : ℕ} (hk : k ≤ n)
    (p : (Fin k → Fin M) × (Fin (n - k) → Fin M)) :
    splitEquiv hk p = splitConcat hk p.1 p.2 := by rfl

/-- Prefix-constant filtering identity on `Fin n → Fin M`: summing over sequences whose first `k`
entries equal `m₀` reduces to summing over all suffix sequences `Fin (n - k) → Fin M`. -/
theorem sum_prefix_const_eq {M : ℕ} {α : Type*} [AddCommMonoid α]
    (m₀ : Fin M) {n k : ℕ} (hk : k ≤ n)
    (g : (Fin (n - k) → Fin M) → α) :
    (∑ seq : Fin n → Fin M,
      if ∀ j : Fin k, seq ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = m₀ then
        g (fun i ↦ seq ⟨k + i.val, by omega⟩)
      else 0) =
    ∑ τ : Fin (n - k) → Fin M, g τ := by
  classical
  rw [← (splitEquiv hk).sum_comp, Fintype.sum_prod_type]
  have hcond : ∀ (pref : Fin k → Fin M) (τ : Fin (n - k) → Fin M),
      (∀ j : Fin k, splitConcat hk pref τ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = m₀) ↔
      pref = fun _ ↦ m₀ := by
    intro pref τ
    constructor
    · intro h
      funext j
      simpa [splitConcat, j.isLt] using h j
    · intro h j
      subst h
      simp [splitConcat, j.isLt]
  simp_rw [splitEquiv, Equiv.coe_fn_mk, hcond, splitConcat_suffix]
  rw [Finset.sum_eq_single (fun _ : Fin k ↦ m₀)]
  · simp
  · intro pref _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `L^1` step bound for `prependExpCoeff`: if `∑ |c m| ≤ C R^m / m!`, then
`∑ |prependExpCoeff a m₀ c n| ≤ C (|a| + R)^n / n!`. -/
private theorem sum_abs_prependExpCoeff_le {M : ℕ} (a : ℝ) (m₀ : Fin M)
    (c : ∀ n, (Fin n → Fin M) → ℝ) {C R : ℝ}
    (hc : ∀ m, ∑ τ : Fin m → Fin M, |c m τ| ≤ C * R ^ m / (m.factorial : ℝ)) (n : ℕ) :
    ∑ seq : Fin n → Fin M, |ProductFormula.prependExpCoeff a m₀ c n seq| ≤
      C * (|a| + R) ^ n / (n.factorial : ℝ) := by
  have h1 : ∑ seq : Fin n → Fin M, |ProductFormula.prependExpCoeff a m₀ c n seq| ≤
      ∑ seq : Fin n → Fin M, ∑ k : Fin (n + 1),
        if ∀ j : Fin k.val, seq ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩ = m₀ then
          (|a| ^ k.val / (k.val.factorial : ℝ)) *
            |c (n - k.val) (fun i ↦ seq ⟨k.val + i.val, by omega⟩)|
        else 0 := by
    refine Finset.sum_le_sum fun seq _ ↦ ?_
    rw [ProductFormula.prependExpCoeff_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs
    · rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
    · simp
  rw [Finset.sum_comm] at h1
  have h2 :
      (∑ k : Fin (n + 1), ∑ seq : Fin n → Fin M,
        if ∀ j : Fin k.val, seq ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩ = m₀ then
          (|a| ^ k.val / (k.val.factorial : ℝ)) *
            |c (n - k.val) (fun i ↦ seq ⟨k.val + i.val, by omega⟩)|
        else 0) =
      ∑ k : Fin (n + 1), (|a| ^ k.val / (k.val.factorial : ℝ)) *
        ∑ τ : Fin (n - k.val) → Fin M, |c (n - k.val) τ| := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_prefix_const_eq m₀ (Nat.le_of_lt_succ k.isLt)
      (fun τ ↦ (|a| ^ k.val / (k.val.factorial : ℝ)) * |c (n - k.val) τ|), ← Finset.mul_sum]
  rw [h2] at h1
  refine h1.trans ?_
  calc ∑ k : Fin (n + 1), (|a| ^ k.val / (k.val.factorial : ℝ)) *
          ∑ τ : Fin (n - k.val) → Fin M, |c (n - k.val) τ|
      ≤ ∑ k : Fin (n + 1), (|a| ^ k.val / (k.val.factorial : ℝ)) *
          (C * R ^ (n - k.val) / ((n - k.val).factorial : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hc (n - k.val)) (by positivity)
    _ = ∑ k ∈ Finset.range (n + 1),
          (|a| ^ k / (k.factorial : ℝ)) * (C * R ^ (n - k) / ((n - k).factorial : ℝ)) :=
        Fin.sum_univ_eq_sum_range
          (fun k ↦ (|a| ^ k / (k.factorial : ℝ)) * (C * R ^ (n - k) / ((n - k).factorial : ℝ)))
          (n + 1)
    _ = C / (n.factorial : ℝ) *
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * |a| ^ k * R ^ (n - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hch : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
            (n.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
        have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hfnk : ((n - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
        field_simp [hfn, hfk, hfnk]
        rw [← hch]
        ring
    _ = C * (|a| + R) ^ n / (n.factorial : ℝ) := by
        have hbin : (|a| + R) ^ n =
            ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * |a| ^ k * R ^ (n - k) := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [← hbin]
        ring

/-- Accumulated tail weight `\sum_{j < r, \nu+1+j < q} |a_{\nu+1+j}|`. -/
def stageTailWeight {M : ℕ} (W : ProductFormula M) (ν : Fin W.numStages) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
    if h : ν.val + 1 + r < W.numStages then
      |W.coeff ⟨ν.val + 1 + r, h⟩| + stageTailWeight W ν r
    else
      stageTailWeight W ν r

/-- Nonnegativity of `stageTailWeight`. -/
theorem stageTailWeight_nonneg {M : ℕ} (W : ProductFormula M) (ν : Fin W.numStages)
    (r : ℕ) : 0 ≤ stageTailWeight W ν r := by
  induction r with
  | zero => simp [stageTailWeight]
  | succ r ih =>
    simp only [stageTailWeight]
    split_ifs
    · linarith [abs_nonneg (W.coeff ⟨ν.val + 1 + r, ‹_›⟩)]
    · exact ih

private theorem stageTailWeight_eq_sum {M : ℕ} (W : ProductFormula M) (ν : Fin W.numStages)
    (r : ℕ) :
    stageTailWeight W ν r =
      ∑ j : Fin W.numStages,
        if ν.val + 1 ≤ j.val ∧ j.val < ν.val + 1 + r then |W.coeff j| else 0 := by
  induction r with
  | zero =>
    simp only [stageTailWeight]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp
  | succ r ih =>
    simp only [stageTailWeight]
    split_ifs with h
    · rw [ih]
      let g1 : Fin W.numStages → ℝ := fun j ↦
        if ν.val + 1 ≤ j.val ∧ j.val < ν.val + 1 + (r + 1) then |W.coeff j| else 0
      let g0 : Fin W.numStages → ℝ := fun j ↦
        if ν.val + 1 ≤ j.val ∧ j.val < ν.val + 1 + r then |W.coeff j| else 0
      change |W.coeff ⟨ν.val + 1 + r, h⟩| + ∑ j, g0 j = ∑ j, g1 j
      rw [← Finset.add_sum_erase Finset.univ g1
        (Finset.mem_univ (⟨ν.val + 1 + r, h⟩ : Fin W.numStages))]
      rw [← Finset.add_sum_erase Finset.univ g0
        (Finset.mem_univ (⟨ν.val + 1 + r, h⟩ : Fin W.numStages))]
      have hself : g1 ⟨ν.val + 1 + r, h⟩ = |W.coeff ⟨ν.val + 1 + r, h⟩| := by
        dsimp only [g1]
        split_ifs with hc
        · rfl
        · omega
      have hzero : g0 ⟨ν.val + 1 + r, h⟩ = 0 := by simp [g0]
      have hrest :
          ∑ j ∈ Finset.univ.erase (⟨ν.val + 1 + r, h⟩ : Fin W.numStages), g0 j =
          ∑ j ∈ Finset.univ.erase (⟨ν.val + 1 + r, h⟩ : Fin W.numStages), g1 j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j.val ≠ ν.val + 1 + r := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        have hiff : (ν.val + 1 ≤ j.val ∧ j.val < ν.val + 1 + r) ↔
            (ν.val + 1 ≤ j.val ∧ j.val < ν.val + 1 + (r + 1)) := by omega
        simp only [g0, g1, hiff]
      rw [hself, hzero, zero_add, hrest]
    · rw [ih]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.val < W.numStages := j.isLt
      have hiff : (ν.val + 1 ≤ j.val ∧ j.val < ν.val + 1 + r) ↔
          (ν.val + 1 ≤ j.val ∧ j.val < ν.val + 1 + (r + 1)) := by omega
      simp only [hiff]

/-- Every partial tail weight is at most `W.weightNorm`. -/
theorem stageTailWeight_le_weightNorm {M : ℕ} (W : ProductFormula M)
    (ν : Fin W.numStages) (r : ℕ) :
    stageTailWeight W ν r ≤ W.weightNorm := by
  rw [stageTailWeight_eq_sum, W.weightNorm_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- `L^1` bound for `stageConjCoeff`. -/
theorem sum_abs_stageConjCoeff_le {M : ℕ} (W : ProductFormula M) (ν : Fin W.numStages)
    (r n : ℕ) :
    ∑ seq : Fin n → Fin M, |W.stageConjCoeff ν r n seq| ≤
      |W.coeff ν| * stageTailWeight W ν r ^ n / (n.factorial : ℝ) := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp [ProductFormula.stageConjCoeff_zero, stageTailWeight]
    | succ n =>
      simp [ProductFormula.stageConjCoeff_zero, stageTailWeight]
  | succ r ih =>
    simp_rw [ProductFormula.stageConjCoeff_succ]
    split_ifs with h
    · have hstep := sum_abs_prependExpCoeff_le (W.coeff ⟨ν.val + 1 + r, h⟩)
        (W.idx ⟨ν.val + 1 + r, h⟩) (W.stageConjCoeff ν r) ih n
      simpa [stageTailWeight, h] using hstep
    · simpa [stageTailWeight, h] using ih n

/-- Factorial `L^1` bound on the Hadamard coefficients `f`:
`\sum_{m, m_1, \dots, m_n} |f_{\{m_i\}, m}| \le A^{n + 1} / n!`
where `A = \sum_\nu |a_\nu|` is `W.weightNorm`. -/
theorem fWeightSum_le {M : ℕ} (W : ProductFormula M) (n : ℕ) :
    W.fWeightSum n ≤ W.weightNorm ^ (n + 1) / (n.factorial : ℝ) := by
  rw [W.fWeightSum_eq]
  calc ∑ m : Fin M, ∑ seq : Fin n → Fin M, |W.fCoeff n seq m|
      ≤ ∑ m : Fin M, ∑ seq : Fin n → Fin M, ∑ ν : Fin W.numStages,
          if W.idx ν = m then |W.stageConjCoeff ν (W.numStages - (ν.val + 1)) n seq| else 0 := by
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun seq _ ↦ ?_
        rw [W.fCoeff_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
        split_ifs <;> simp
    _ = ∑ ν : Fin W.numStages, ∑ seq : Fin n → Fin M,
          |W.stageConjCoeff ν (W.numStages - (ν.val + 1)) n seq| := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Fin M)))
          (t := (Finset.univ : Finset (Fin W.numStages)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.sum_eq_single (W.idx ν)]
        · simp
        · intro m _ hm
          simp [Ne.symm hm]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ ≤ ∑ ν : Fin W.numStages, |W.coeff ν| * W.weightNorm ^ n / (n.factorial : ℝ) := by
        refine Finset.sum_le_sum fun ν _ ↦ ?_
        refine (sum_abs_stageConjCoeff_le W ν (W.numStages - (ν.val + 1)) n).trans ?_
        have hle := stageTailWeight_le_weightNorm W ν (W.numStages - (ν.val + 1))
        have hnn := stageTailWeight_nonneg W ν (W.numStages - (ν.val + 1))
        gcongr
    _ = W.weightNorm ^ (n + 1) / (n.factorial : ℝ) := by
        simp_rw [mul_div_assoc, ← Finset.sum_mul, ← W.weightNorm_eq, pow_succ']
        ring

/-- Factorial `L^1` bound on the interaction-picture coefficients `f^I`:
`\sum_{m, m_1, \dots, m_N} |f^I_{\{m_i\}, m}| \le A (M + A)^N / N!`. -/
theorem fWeightSumI_le {M : ℕ} (W : ProductFormula M) (p N : ℕ) :
    W.fWeightSumI p N ≤ W.weightNorm * ((M : ℝ) + W.weightNorm) ^ N / (N.factorial : ℝ) := by
  by_cases hN : p ≤ N
  · rw [W.fWeightSumI_eq]
    have h1 : ∑ m : Fin M, ∑ seq : Fin N → Fin M, |W.fCoeffI p N seq m| ≤
        ∑ r : Fin (N - p + 1), (1 / (r.val.factorial : ℝ)) *
          ∑ m : Fin M, ∑ seq : Fin N → Fin M,
            |W.fCoeff (N - r.val) (fun i ↦ seq ⟨r.val + i.val, by omega⟩) m| := by
      have hstep : ∑ m : Fin M, ∑ seq : Fin N → Fin M, |W.fCoeffI p N seq m| ≤
          ∑ m : Fin M, ∑ seq : Fin N → Fin M, ∑ r : Fin (N - p + 1),
            (1 / (r.val.factorial : ℝ)) *
              |W.fCoeff (N - r.val) (fun i ↦ seq ⟨r.val + i.val, by omega⟩) m| := by
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun seq _ ↦ ?_
        rw [W.fCoeffI_eq]
        simp only [hN, ↓reduceIte]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      refine hstep.trans_eq ?_
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Fin M)))
        (t := (Finset.univ : Finset (Fin (N - p + 1))))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [← Finset.mul_sum]
    have hsplit : ∀ r : Fin (N - p + 1),
        (∑ m : Fin M, ∑ seq : Fin N → Fin M,
          |W.fCoeff (N - r.val) (fun i ↦ seq ⟨r.val + i.val, by omega⟩) m|) =
        (M : ℝ) ^ r.val * W.fWeightSum (N - r.val) := by
      intro r
      have hr : r.val ≤ N := by omega
      rw [W.fWeightSum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← (splitEquiv hr).sum_comp, Fintype.sum_prod_type]
      simp_rw [splitEquiv, Equiv.coe_fn_mk, splitConcat_suffix, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    simp_rw [hsplit] at h1
    refine h1.trans ?_
    calc ∑ r : Fin (N - p + 1), (1 / (r.val.factorial : ℝ)) *
            ((M : ℝ) ^ r.val * W.fWeightSum (N - r.val))
        ≤ ∑ r : Fin (N - p + 1), (1 / (r.val.factorial : ℝ)) *
            ((M : ℝ) ^ r.val *
              (W.weightNorm ^ (N - r.val + 1) / ((N - r.val).factorial : ℝ))) := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (fWeightSum_le W (N - r.val)) (by positivity))
            (by positivity)
      _ = ∑ r ∈ Finset.range (N - p + 1),
            (1 / (r.factorial : ℝ)) *
              ((M : ℝ) ^ r * (W.weightNorm ^ (N - r + 1) / ((N - r).factorial : ℝ))) :=
          Fin.sum_univ_eq_sum_range
            (fun r ↦ (1 / (r.factorial : ℝ)) *
              ((M : ℝ) ^ r * (W.weightNorm ^ (N - r + 1) / ((N - r).factorial : ℝ))))
            (N - p + 1)
      _ = ∑ r ∈ Finset.range (N - p + 1),
            W.weightNorm * ((M : ℝ) ^ r / (r.factorial : ℝ)) *
              (W.weightNorm ^ (N - r) / ((N - r).factorial : ℝ)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [pow_succ']
          ring
      _ ≤ ∑ r ∈ Finset.range (N + 1),
            W.weightNorm * ((M : ℝ) ^ r / (r.factorial : ℝ)) *
              (W.weightNorm ^ (N - r) / ((N - r).factorial : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun r _ _ ↦ ?_
          have hA := W.weightNorm_nonneg
          positivity
      _ = W.weightNorm / (N.factorial : ℝ) *
            ∑ r ∈ Finset.range (N + 1),
              (Nat.choose N r : ℝ) * (M : ℝ) ^ r * W.weightNorm ^ (N - r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hch : (Nat.choose N r : ℝ) * (r.factorial : ℝ) * ((N - r).factorial : ℝ) =
              (N.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrN
          have hfN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
          have hfr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          have hfNr : ((N - r).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - r))
          field_simp [hfN, hfr, hfNr]
          rw [← hch]
          ring
      _ = W.weightNorm * ((M : ℝ) + W.weightNorm) ^ N / (N.factorial : ℝ) := by
          have hbin : ((M : ℝ) + W.weightNorm) ^ N =
              ∑ r ∈ Finset.range (N + 1),
                (Nat.choose N r : ℝ) * (M : ℝ) ^ r * W.weightNorm ^ (N - r) := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [← hbin]
          ring
  · have hzero : W.fWeightSumI p N = 0 := by
      rw [W.fWeightSumI_eq]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun seq _ ↦ ?_
      rw [W.fCoeffI_eq_zero_of_lt (not_le.mp hN), abs_zero]
    rw [hzero]
    have hA := W.weightNorm_nonneg
    positivity

end CoefficientBounds

end Papers.arxiv_2402_10362
