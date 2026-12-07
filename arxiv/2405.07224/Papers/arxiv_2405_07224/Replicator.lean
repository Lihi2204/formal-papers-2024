module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2405_07224.Payoffs
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.Opens


/-!
# Logit Choice, Replicator Vector Fields, and Simplex Tangent Space

This module formalizes Section 3 (`eq:logit`, `eq:RD`), Section 4 (`eq:repfield`,
`eq:repfield-eff`), Appendix B (`ex:22-game`), and Appendix C (`lemma:tangent-space-simplex`)
of `arXiv:2405.07224v2`.

## Main declarations

- `Papers.arxiv_2405_07224.logitChoice`, `Papers.arxiv_2405_07224.logitChoiceProfile`,
  `Papers.arxiv_2405_07224.hasDerivAt_logitChoice`: logit choice map (`eq:logit`) and its
  differential relation connecting `(EW)` to `(RD)`.
- `Papers.arxiv_2405_07224.repField`, `Papers.arxiv_2405_07224.effRepField`: full and
  effective replicator vector fields (`eq:repfield`, `eq:repfield-eff`), chart compatibility,
  smoothness, and strategic-equivalence invariance.
- `Papers.arxiv_2405_07224.range_mfderiv_coe_interiorSimplex`: tangent space characterization
  (`lemma:tangent-space-simplex`) via `TauCeti.range_mfderiv_coe_regularFiber`.
- `Papers.arxiv_2405_07224.ex22_effPayoff_eq`,
  `Papers.arxiv_2405_07224.ex22_effPayoffField_eq`: explicit $2\times 2$ effective formulas
  (`ex:22-game`).
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open scoped ContDiff Manifold

section LogitAndReplicatorField

/-- Logit choice map (`eq:logit`):
$\Lambda_i(y_i)_\alpha = \exp(y_{i,\alpha}) / \sum_\beta \exp(y_{i,\beta})$. -/
noncomputable def logitChoice {α : Type*} [Fintype α] (y : α → ℝ) (a : α) : ℝ :=
  Real.exp (y a) / ∑ b : α, Real.exp (y b)

theorem logitChoice_apply {α : Type*} [Fintype α] (y : α → ℝ) (a : α) :
    logitChoice y a = Real.exp (y a) / ∑ b : α, Real.exp (y b) :=
  rfl

theorem logitChoice_pos {α : Type*} [Fintype α] [Nonempty α] (y : α → ℝ) (a : α) :
    0 < logitChoice y a := by
  refine div_pos (Real.exp_pos _) ?_
  exact Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty

@[simp]
theorem sum_logitChoice {α : Type*} [Fintype α] [Nonempty α] (y : α → ℝ) :
    ∑ a : α, logitChoice y a = 1 := by
  simp only [logitChoice, ← Finset.sum_div]
  have hpos : 0 < ∑ b : α, Real.exp (y b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact div_self hpos.ne'

theorem logitChoice_shift {α : Type*} [Fintype α] (y : α → ℝ) (c : ℝ) :
    logitChoice (fun a ↦ y a + c) = logitChoice y := by
  ext a
  simp only [logitChoice, Real.exp_add]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos c).ne']

theorem contDiff_logitChoice {α : Type*} [Fintype α] [Nonempty α] {n : WithTop ℕ∞} :
    ContDiff ℝ n (logitChoice (α := α)) := by
  refine contDiff_pi.mpr fun a ↦ ContDiff.div ?_ ?_ ?_
  · exact Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : α ↦ ℝ) a)
  · exact ContDiff.sum fun b _ ↦ Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : α ↦ ℝ) b)
  · intro y
    exact (Finset.sum_pos (fun b _ ↦ Real.exp_pos (y b)) Finset.univ_nonempty).ne'

/-- Derivative of `logitChoice` along a differentiable score curve $y(t)$ (`Dynamics.tex`,
`eq:EW` $\implies$ `eq:RD`). -/
theorem hasDerivAt_logitChoice {α : Type*} [Fintype α] [Nonempty α] {y y' : α → ℝ}
    {f : ℝ → α → ℝ} {t : ℝ} (hf : HasDerivAt f y' t) (hft : f t = y) (a : α) :
    HasDerivAt (fun s ↦ logitChoice (f s) a)
      (logitChoice y a * (y' a - ∑ b : α, logitChoice y b * y' b)) t := by
  have hcoord : ∀ b : α, HasDerivAt (fun s ↦ f s b) (y' b) t := fun b ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) b).hasFDerivAt.comp_hasDerivAt t hf
  have hexp : ∀ b : α, HasDerivAt (fun s ↦ Real.exp (f s b)) (Real.exp (y b) * y' b) t :=
    fun b ↦ by
      have hc := HasDerivAt.comp t (Real.hasDerivAt_exp (f t b)) (hcoord b)
      simpa only [Function.comp_def, hft, mul_comm] using hc
  have hsum : HasDerivAt (fun s ↦ ∑ b : α, Real.exp (f s b))
      (∑ b : α, Real.exp (y b) * y' b) t :=
    HasDerivAt.fun_sum fun b _ ↦ hexp b
  have hSpos : 0 < ∑ b : α, Real.exp (f t b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hdiv := HasDerivAt.div (hexp a) hsum hSpos.ne'
  refine hdiv.congr_deriv ?_
  rw [hft]
  set S : ℝ := ∑ b : α, Real.exp (y b)
  have hSne : S ≠ 0 :=
    (Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hsum_eq : (∑ b : α, logitChoice y b * y' b) =
      (∑ b : α, Real.exp (y b) * y' b) / S := by
    simp only [logitChoice, div_mul_eq_mul_div, ← Finset.sum_div, S]
  rw [hsum_eq]
  simp only [logitChoice]
  change (Real.exp (y a) * y' a * S - Real.exp (y a) * ∑ b : α, Real.exp (y b) * y' b) /
      S ^ 2 = Real.exp (y a) / S * (y' a - (∑ b : α, Real.exp (y b) * y' b) / S)
  field_simp [hSne]

/-- Multi-player profile-level logit choice map $\Lambda(y) \in \mathcal{X}^\circ$. -/
noncomputable def logitChoiceProfile {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (y : Weights ι A) : Weights ι A :=
  fun i ↦ logitChoice (y i)

@[simp]
theorem logitChoiceProfile_apply {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (y : Weights ι A) (i : ι) :
    logitChoiceProfile y i = logitChoice (y i) :=
  rfl

theorem logitChoiceProfile_mem_interiorSimplexWeights {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (y : Weights ι A) :
    logitChoiceProfile y ∈ interiorSimplexWeights :=
  fun i ↦ ⟨logitChoice_pos (y i), sum_logitChoice (y i)⟩

theorem contDiff_logitChoiceProfile {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {n : WithTop ℕ∞} :
    ContDiff ℝ n (logitChoiceProfile (ι := ι) (A := A)) :=
  contDiff_pi.mpr fun i ↦
    contDiff_logitChoice.comp (contDiff_apply ℝ (fun j ↦ A j → ℝ) i)

/-- Full replicator dynamics vector field (`eq:repfield`):
$\mathrm{RD}_{i,\alpha}(x) = x_{i,\alpha}(v_{i,\alpha}(x) - \sum_\beta x_{i,\beta} v_{i,\beta}(x))$.
-/
noncomputable def repField {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) : Weights ι A :=
  fun i a ↦ x i a * (payoffField u x i a - ∑ b : A i, x i b * payoffField u x i b)

theorem repField_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) (i : ι) (a : A i) :
    repField u x i a = x i a * (payoffField u x i a - ∑ b : A i, x i b * payoffField u x i b) :=
  rfl

/-- Effective replicator dynamics vector field (`eq:repfield-eff`):
$\tilde{v}^\sharp_{i,\mu}(\tilde{x}) =
\tilde{x}_{i,\mu}(\tilde{v}_{i,\mu}(\tilde{x}) -
\sum_\nu \tilde{x}_{i,\nu}\tilde{v}_{i,\nu}(\tilde{x}))$. -/
noncomputable def effRepField {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) : EffWeights A a₀ :=
  fun i μ ↦
    xe i μ *
      (effPayoffField u a₀ xe i μ - ∑ ν : EffAction A a₀ i, xe i ν * effPayoffField u a₀ xe i ν)

theorem effRepField_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) (i : ι) (μ : EffAction A a₀ i) :
    effRepField u a₀ xe i μ =
      xe i μ *
        (effPayoffField u a₀ xe i μ -
          ∑ ν : EffAction A a₀ i, xe i ν * effPayoffField u a₀ xe i ν) :=
  rfl

section ReplicatorProps

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

theorem sum_repField_eq_zero (u : ι → (∀ j, A j) → ℝ) {x : Weights ι A}
    (hx : ∀ i, ∑ a : A i, x i a = 1) (i : ι) :
    ∑ a : A i, repField u x i a = 0 := by
  simp only [repField, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx i, one_mul, sub_self]

theorem piZero_repField_eq_effRepField (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {x : Weights ι A} (hx : ∀ i, ∑ a : A i, x i a = 1) :
    piZero a₀ (repField u x) = effRepField u a₀ (piZero a₀ x) := by
  ext i μ
  simp only [piZero_apply, repField, effRepField]
  have hmean :
      (∑ ν : EffAction A a₀ i, x i ν.1 * effPayoffField u a₀ (piZero a₀ x) i ν) =
        (∑ b : A i, x i b * payoffField u x i b) - payoffField u x i (a₀ i) := by
    have hcongr : (∑ ν : EffAction A a₀ i, x i ν.1 * effPayoffField u a₀ (piZero a₀ x) i ν) =
        ∑ ν : EffAction A a₀ i, x i ν.1 * (payoffField u x i ν.1 - payoffField u x i (a₀ i)) :=
      Finset.sum_congr rfl fun ν _ ↦ by
        rw [effPayoffField_eq_of_piZero u a₀ hx]
    rw [hcongr]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsplit := sum_eq_base_add_sum_eff a₀ i (fun b ↦ x i b * payoffField u x i b)
    have hsplit_x := sum_eq_base_add_sum_eff a₀ i (x i)
    rw [hx i] at hsplit_x
    have hxeff : ∑ ν : EffAction A a₀ i, x i ν.1 = 1 - x i (a₀ i) := by linarith
    rw [hxeff]
    linarith
  rw [hmean, effPayoffField_eq_of_piZero u a₀ hx]
  ring

theorem iotaZeroLinear_effRepField_eq_repField (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) :
    iotaZeroLinear a₀ (effRepField u a₀ xe) = repField u (iotaZero a₀ xe) := by
  have hx : ∀ i, ∑ a : A i, iotaZero a₀ xe i a = 1 := sum_iotaZero_eq_one a₀ xe
  have hpi := piZero_repField_eq_effRepField u a₀ hx
  rw [piZero_iotaZero] at hpi
  ext i a
  by_cases ha : a = a₀ i
  · subst ha
    rw [iotaZeroLinear_apply_base]
    have heq : (∑ μ : EffAction A a₀ i, effRepField u a₀ xe i μ) =
        ∑ μ : EffAction A a₀ i, repField u (iotaZero a₀ xe) i μ.1 :=
      Finset.sum_congr rfl fun μ _ ↦ (congrFun (congrFun hpi i) μ).symm
    have hsplit := sum_eq_base_add_sum_eff a₀ i (repField u (iotaZero a₀ xe) i)
    rw [sum_repField_eq_zero u hx i] at hsplit
    rw [heq]
    linarith
  · rw [iotaZeroLinear_apply_ne a₀ _ ha]
    exact (congrFun (congrFun hpi i) ⟨a, ha⟩).symm

theorem contDiff_repField (u : ι → (∀ j, A j) → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (repField u) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun a ↦ ?_
  have hx_cd : ContDiff ℝ n (fun x : Weights ι A ↦ x i a) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) i)).contDiff
  have hv_cd : ContDiff ℝ n (fun x : Weights ι A ↦ payoffField u x i a) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) i)).contDiff.comp
      (contDiff_payoffField u)
  have hsum_cd : ContDiff ℝ n (fun x : Weights ι A ↦ ∑ b : A i, x i b * payoffField u x i b) := by
    refine ContDiff.sum fun b _ ↦ ContDiff.mul ?_ ?_
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) i)).contDiff
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) i)).contDiff.comp
        (contDiff_payoffField u)
  exact hx_cd.mul (hv_cd.sub hsum_cd)

theorem contDiff_effRepField (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) {n : WithTop ℕ∞} :
    ContDiff ℝ n (effRepField u a₀) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun μ ↦ ?_
  have hx_cd : ContDiff ℝ n (fun xe : EffWeights A a₀ ↦ xe i μ) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) μ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ EffAction A a₀ k → ℝ) i)).contDiff
  have hv_cd : ContDiff ℝ n (fun xe : EffWeights A a₀ ↦ effPayoffField u a₀ xe i μ) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) μ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ EffAction A a₀ k → ℝ) i)).contDiff.comp
      (contDiff_effPayoffField u a₀)
  have hsum_cd : ContDiff ℝ n
      (fun xe : EffWeights A a₀ ↦ ∑ ν : EffAction A a₀ i, xe i ν * effPayoffField u a₀ xe i ν) :=
    ContDiff.sum fun ν _ ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) ν).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ EffAction A a₀ k → ℝ) i)).contDiff).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) ν).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ EffAction A a₀ k → ℝ) i)).contDiff.comp
          (contDiff_effPayoffField u a₀))
  exact hx_cd.mul (hv_cd.sub hsum_cd)

theorem effRepField_eq_of_isStrategicallyEquivalent {u u' : ι → (∀ j, A j) → ℝ}
    (h : IsStrategicallyEquivalent u u') (a₀ : ∀ i, A i) :
    effRepField u a₀ = effRepField u' a₀ := by
  have heff := (isStrategicallyEquivalent_iff_effPayoffField_eq u u' a₀).mp h
  ext xe i μ
  simp only [effRepField, heff]

theorem repField_eq_of_isStrategicallyEquivalent {u u' : ι → (∀ j, A j) → ℝ}
    (h : IsStrategicallyEquivalent u u') {x : Weights ι A} (hx : ∀ i, ∑ a : A i, x i a = 1) :
    repField u x = repField u' x := by
  have _ : ∀ i, Nonempty (A i) := fun i ↦ by
    by_contra hne
    have h0 : ∑ a : A i, x i a = 0 := Finset.sum_eq_zero fun a _ ↦ (hne ⟨a⟩).elim
    linarith [hx i]
  let a₀ : ∀ i, A i := fun i ↦ Classical.arbitrary (A i)
  have hpi := iotaZeroLinear_effRepField_eq_repField u a₀ (piZero a₀ x)
  have hpi' := iotaZeroLinear_effRepField_eq_repField u' a₀ (piZero a₀ x)
  rw [iotaZero_piZero_eq_self a₀ hx] at hpi hpi'
  rw [← hpi, ← hpi', effRepField_eq_of_isStrategicallyEquivalent h a₀]

end ReplicatorProps

end LogitAndReplicatorField

section SimplexTangentSpace

/-- Open positive orthant $\mathbb{R}_{++}^\alpha$ for a single player's action set $\alpha$. -/
def posOrthantFactor (α : Type*) [Finite α] : TopologicalSpace.Opens (α → ℝ) :=
  ⟨{x | ∀ a, 0 < x a}, by
    have heq : {x : α → ℝ | ∀ a, 0 < x a} = ⋂ a : α, {x : α → ℝ | 0 < x a} := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun a ↦ isOpen_lt continuous_const (continuous_apply a)⟩

@[simp]
theorem mem_posOrthantFactor_iff {α : Type*} [Finite α] {x : α → ℝ} :
    x ∈ posOrthantFactor α ↔ ∀ a, 0 < x a :=
  Iff.rfl

/-- Total probability sum map $S(x) = \sum_a x_a$ on `posOrthantFactor α`. -/
def simplexSumFun {α : Type*} [Fintype α] (x : posOrthantFactor α) : ℝ :=
  ∑ a : α, x.1 a

@[simp]
theorem simplexSumFun_apply {α : Type*} [Fintype α] (x : posOrthantFactor α) :
    simplexSumFun x = ∑ a : α, x.1 a :=
  rfl

theorem contMDiff_simplexSumFun {α : Type*} [Fintype α] :
    ContMDiff 𝓘(ℝ, α → ℝ) 𝓘(ℝ, ℝ) ⊤ (simplexSumFun (α := α)) := by
  let L : (α → ℝ) →L[ℝ] ℝ := ∑ a : α, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a
  have hL : (simplexSumFun (α := α)) = L ∘ Subtype.val := by
    ext x
    simp [simplexSumFun, L]
  rw [hL]
  exact L.contDiff.contMDiff.comp contMDiff_subtype_val

theorem mfderiv_simplexSumFun_apply {α : Type*} [Fintype α] (z : posOrthantFactor α)
    (v : TangentSpace 𝓘(ℝ, α → ℝ) z) :
    mvfderiv 𝓘(ℝ, α → ℝ) (simplexSumFun (α := α)) z v =
      ∑ a : α, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : α → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv z v)) a := by
  let L : (α → ℝ) →L[ℝ] ℝ := ∑ a : α, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a
  have hL : (simplexSumFun (α := α)) = L ∘ Subtype.val := by
    ext x; simp [simplexSumFun, L]
  have hsub : MDifferentiableAt 𝓘(ℝ, α → ℝ) 𝓘(ℝ, α → ℝ)
      (Subtype.val : posOrthantFactor α → α → ℝ) z :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero z
  have hLmd : MDifferentiableAt 𝓘(ℝ, α → ℝ) 𝓘(ℝ, ℝ) (⇑L) (z : α → ℝ) :=
    L.contDiff.contMDiff.mdifferentiable one_ne_zero _
  rw [mvfderiv_apply_eq_mfderiv_apply, hL, mfderiv_comp_apply z hLmd hsub v,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, L.hasFDerivAt.fderiv]
  refine (congrArg L (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (z : α → ℝ)
    (TauCeti.Manifold.tangentSpaceOpenEquiv z v)).symm).trans ?_
  simp [L]

theorem isRegularValue_simplexSumFun_one {α : Type*} [Fintype α] [Nonempty α] :
    TauCeti.IsRegularValue 𝓘(ℝ, α → ℝ) 𝓘(ℝ, ℝ) (simplexSumFun (α := α)) 1 := by
  rw [TauCeti.isRegularValue_iff]
  intro z _
  rw [TauCeti.isRegularPoint_iff]
  intro r
  classical
  let a₀ : α := Classical.arbitrary α
  let r₀ : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (simplexSumFun z) r
  let w : TangentSpace 𝓘(ℝ, α → ℝ) z :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv z).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : α → ℝ)).symm (Pi.single a₀ r₀))
  refine ⟨w, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (simplexSumFun z)).injective ?_⟩
  rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_simplexSumFun_apply]
  dsimp only [w]
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp [r₀]

/-- Lemma `lemma:tangent-space-simplex`: for the regular level set
$\mathring{\Delta}(\alpha) = \{x \in \mathbb{R}_{++}^\alpha \mid \sum_a x_a = 1\}$,
the tangent space at any interior strategy equals $\{v \in \mathbb{R}^\alpha \mid \sum_a v_a = 0\}$.
-/
theorem range_mfderiv_coe_interiorSimplex {α : Type*} [Fintype α] [Nonempty α] :
    let hf := contMDiff_simplexSumFun (α := α)
    let hreg := isRegularValue_simplexSumFun_one (α := α)
    let hc := BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ)) (x := (1 : ℝ))
    let := TauCeti.regularFiberChartedSpace (by simp : (1 : ℕ∞ω) ≤ ⊤) hf hc hreg
    ∀ z : {x : posOrthantFactor α // simplexSumFun x = 1},
      ∀ v : TangentSpace 𝓘(ℝ, α → ℝ) z.1,
        v ∈ (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (α → ℝ) - Module.finrank ℝ ℝ) → ℝ)
          𝓘(ℝ, α → ℝ) Subtype.val z).range ↔
        ∑ a : α, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.1 : α → ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv z.1 v)) a = 0 := by
  intro hf hreg hc _ z v
  rw [TauCeti.range_mfderiv_coe_regularFiber (by simp : (1 : ℕ∞ω) ≤ ⊤) hf hc hreg]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply]
  constructor
  · intro hv
    exact (mfderiv_simplexSumFun_apply z.1 v).symm.trans hv
  · intro hsum
    have hz : mfderiv 𝓘(ℝ, α → ℝ) 𝓘(ℝ, ℝ) (simplexSumFun (α := α)) z.1 v = 0 := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (simplexSumFun z.1)).injective
      rw [NormedSpace.fromTangentSpace_apply, map_zero, ← mvfderiv_apply_eq_mfderiv_apply,
        mfderiv_simplexSumFun_apply, hsum]
    simpa only [mvfderiv_apply_eq_mfderiv_apply] using hz

theorem range_mvfderiv_coe_interiorSimplex {α : Type*} [Fintype α] [Nonempty α] :
    let hf := contMDiff_simplexSumFun (α := α)
    let hreg := isRegularValue_simplexSumFun_one (α := α)
    let hc := BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ)) (x := (1 : ℝ))
    let := TauCeti.regularFiberChartedSpace (by simp : (1 : ℕ∞ω) ≤ ⊤) hf hc hreg
    ∀ z : {x : posOrthantFactor α // simplexSumFun x = 1},
      ∀ v : α → ℝ,
        v ∈ (mvfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (α → ℝ) - Module.finrank ℝ ℝ) → ℝ)
          (fun x : {x : posOrthantFactor α // simplexSumFun x = 1} ↦ (x.1 : α → ℝ))
          z).range ↔ ∑ a : α, v a = 0 := by
  intro hf hreg hc _ z v
  let I₀ := 𝓘(ℝ, Fin (Module.finrank ℝ (α → ℝ) - Module.finrank ℝ ℝ) → ℝ)
  have hmd₁ : MDifferentiableAt I₀ 𝓘(ℝ, α → ℝ)
      (Subtype.val : {x : posOrthantFactor α // simplexSumFun x = 1} → posOrthantFactor α) z :=
    (TauCeti.isSmoothEmbedding_coe_regularFiber
      (by simp : (1 : ℕ∞ω) ≤ ⊤) hf hc hreg).contMDiff.mdifferentiable
        (by simp : (⊤ : ℕ∞ω) ≠ 0) z
  have hmd₂ : MDifferentiableAt 𝓘(ℝ, α → ℝ) 𝓘(ℝ, α → ℝ)
      (Subtype.val : posOrthantFactor α → α → ℝ) z.1 :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero z.1
  let e : TangentSpace 𝓘(ℝ, α → ℝ) z.1 ≃L[ℝ] (α → ℝ) :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv z.1).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.1 : α → ℝ))
  have hmvf (w : TangentSpace I₀ z) :
      mvfderiv I₀ (fun x : {x : posOrthantFactor α // simplexSumFun x = 1} ↦ (x.1 : α → ℝ)) z w =
        e (mfderiv I₀ 𝓘(ℝ, α → ℝ) Subtype.val z w) := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    have hcomp :
        (fun x : {x : posOrthantFactor α // simplexSumFun x = 1} ↦ (x.1 : α → ℝ)) =
          (Subtype.val : posOrthantFactor α → α → ℝ) ∘ Subtype.val := rfl
    rw [hcomp, mfderiv_comp_apply z hmd₂ hmd₁ w, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe]
    rfl
  have hrange :
      v ∈ (mvfderiv I₀ (fun x : {x : posOrthantFactor α // simplexSumFun x = 1} ↦
          (x.1 : α → ℝ)) z).range ↔
        e.symm v ∈ (mfderiv I₀ 𝓘(ℝ, α → ℝ) Subtype.val z).range := by
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, e.injective ?_⟩
      rw [ContinuousLinearEquiv.apply_symm_apply, ← hmvf, hw]
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [hmvf, hw, ContinuousLinearEquiv.apply_symm_apply]
  rw [hrange, range_mfderiv_coe_interiorSimplex]
  have he :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.1 : α → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv z.1 (e.symm v)) = v :=
    e.apply_symm_apply v
  rw [he]

end SimplexTangentSpace

section ExampleTwoByTwo

private theorem sum_pi_finTwo (f : (∀ _ : Fin 2, Fin 2) → ℝ) :
    (∑ a : ∀ _ : Fin 2, Fin 2, f a) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : (∀ _ : Fin 2, Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun a ↦ (a 0, a 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun a ↦ by ext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heq : (∑ a : ∀ _ : Fin 2, Fin 2, f a) = ∑ p : Fin 2 × Fin 2, f (e.symm p) :=
    Fintype.sum_equiv e f (fun p ↦ f (e.symm p)) fun a ↦ congrArg f (e.left_inv a).symm
  rw [heq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [e, Equiv.coe_fn_symm_mk]
  ring

private theorem sum_effAction_finTwo (i : Fin 2)
    (g : EffAction (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ (0 : Fin 2)) i → ℝ) :
    (∑ μ : EffAction (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ (0 : Fin 2)) i, g μ) =
      g ⟨(1 : Fin 2), show (1 : Fin 2) ≠ 0 by decide⟩ := by
  refine Finset.sum_eq_single
    (⟨(1 : Fin 2), show (1 : Fin 2) ≠ 0 by decide⟩ :
      EffAction (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ (0 : Fin 2)) i) ?_ ?_
  · rintro ⟨m, hm⟩ _ hne
    fin_cases m
    · exact (hm rfl).elim
    · exact (hne rfl).elim
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Effective payoff formula (`ex:22-game`, `App-Reduction.tex:233-240`) for a $2\times 2$ game
with base action $0 \in \mathrm{Fin}\,2$. -/
def ex22EffPayoff (u : Fin 2 → (∀ _ : Fin 2, Fin 2) → ℝ) (i : Fin 2) (x₁ x₂ : ℝ) : ℝ :=
  x₁ * x₂ * (u i ![0, 0] - u i ![0, 1] - u i ![1, 0] + u i ![1, 1]) +
    x₁ * (-u i ![0, 0] + u i ![1, 0]) +
    x₂ * (-u i ![0, 0] + u i ![0, 1]) +
    u i ![0, 0]

theorem ex22EffPayoff_def (u : Fin 2 → (∀ _ : Fin 2, Fin 2) → ℝ) (i : Fin 2) (x₁ x₂ : ℝ) :
    ex22EffPayoff u i x₁ x₂ =
      x₁ * x₂ * (u i ![0, 0] - u i ![0, 1] - u i ![1, 0] + u i ![1, 1]) +
        x₁ * (-u i ![0, 0] + u i ![1, 0]) +
        x₂ * (-u i ![0, 0] + u i ![0, 1]) +
        u i ![0, 0] :=
  rfl

theorem ex22_effPayoff_eq (u : Fin 2 → (∀ _ : Fin 2, Fin 2) → ℝ) (i : Fin 2)
    (xe : EffWeights (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ 0)) :
    effFun (fun _ ↦ (0 : Fin 2)) (GameTheory.multilinearPayoff u i) xe =
      ex22EffPayoff u i (xe 0 ⟨1, by decide⟩) (xe 1 ⟨1, by decide⟩) := by
  rw [effFun_apply, GameTheory.multilinearPayoff_apply, sum_pi_finTwo]
  have h0_0 : iotaZero (fun _ ↦ (0 : Fin 2)) xe 0 0 = 1 - xe 0 ⟨1, by decide⟩ := by
    rw [iotaZero_apply_base, sum_effAction_finTwo]
  have h0_1 : iotaZero (fun _ ↦ (0 : Fin 2)) xe 0 1 = xe 0 ⟨1, by decide⟩ :=
    iotaZero_apply_eff (fun _ ↦ 0) xe ⟨1, by decide⟩
  have h1_0 : iotaZero (fun _ ↦ (0 : Fin 2)) xe 1 0 = 1 - xe 1 ⟨1, by decide⟩ := by
    rw [iotaZero_apply_base, sum_effAction_finTwo]
  have h1_1 : iotaZero (fun _ ↦ (0 : Fin 2)) xe 1 1 = xe 1 ⟨1, by decide⟩ :=
    iotaZero_apply_eff (fun _ ↦ 0) xe ⟨1, by decide⟩
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0_0, h0_1, h1_0, h1_1,
    ex22EffPayoff]
  ring

theorem ex22_effPayoffField_eq_zero (u : Fin 2 → (∀ _ : Fin 2, Fin 2) → ℝ)
    (xe : EffWeights (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ 0)) :
    effPayoffField u (fun _ ↦ 0) xe 0 ⟨1, by decide⟩ =
      xe 1 ⟨1, by decide⟩ *
        (u 0 ![0, 0] - u 0 ![0, 1] - u 0 ![1, 0] + u 0 ![1, 1]) -
        u 0 ![0, 0] + u 0 ![1, 0] := by
  rw [effPayoffField_apply, payoffField_apply, payoffField_apply]
  have hx0 (b : Fin 2) :
      GameTheory.multilinearPayoff u 0
          (Function.update (iotaZero (fun _ ↦ 0) xe) 0 (Pi.single b 1)) =
        (1 - xe 1 ⟨1, by decide⟩) * u 0 ![b, 0] + xe 1 ⟨1, by decide⟩ * u 0 ![b, 1] := by
    rw [GameTheory.multilinearPayoff_apply, sum_pi_finTwo]
    have h1_0 : iotaZero (fun _ ↦ (0 : Fin 2)) xe 1 0 = 1 - xe 1 ⟨1, by decide⟩ := by
      rw [iotaZero_apply_base, sum_effAction_finTwo]
    have h1_1 : iotaZero (fun _ ↦ (0 : Fin 2)) xe 1 1 = xe 1 ⟨1, by decide⟩ :=
      iotaZero_apply_eff (fun _ ↦ 0) xe ⟨1, by decide⟩
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), h1_0, h1_1]
    fin_cases b <;> simp
  rw [hx0 1, hx0 0]
  ring

theorem ex22_effPayoffField_eq_one (u : Fin 2 → (∀ _ : Fin 2, Fin 2) → ℝ)
    (xe : EffWeights (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ 0)) :
    effPayoffField u (fun _ ↦ 0) xe 1 ⟨1, by decide⟩ =
      xe 0 ⟨1, by decide⟩ *
        (u 1 ![0, 0] - u 1 ![0, 1] - u 1 ![1, 0] + u 1 ![1, 1]) -
        u 1 ![0, 0] + u 1 ![0, 1] := by
  rw [effPayoffField_apply, payoffField_apply, payoffField_apply]
  have hx1 (b : Fin 2) :
      GameTheory.multilinearPayoff u 1
          (Function.update (iotaZero (fun _ ↦ 0) xe) 1 (Pi.single b 1)) =
        (1 - xe 0 ⟨1, by decide⟩) * u 1 ![0, b] + xe 0 ⟨1, by decide⟩ * u 1 ![1, b] := by
    rw [GameTheory.multilinearPayoff_apply, sum_pi_finTwo]
    have h0_0 : iotaZero (fun _ ↦ (0 : Fin 2)) xe 0 0 = 1 - xe 0 ⟨1, by decide⟩ := by
      rw [iotaZero_apply_base, sum_effAction_finTwo]
    have h0_1 : iotaZero (fun _ ↦ (0 : Fin 2)) xe 0 1 = xe 0 ⟨1, by decide⟩ :=
      iotaZero_apply_eff (fun _ ↦ 0) xe ⟨1, by decide⟩
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), h0_0, h0_1]
    fin_cases b <;> simp
  rw [hx1 1, hx1 0]
  ring

end ExampleTwoByTwo

end Papers.arxiv_2405_07224
