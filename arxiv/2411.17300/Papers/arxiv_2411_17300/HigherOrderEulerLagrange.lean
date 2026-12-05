module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serdar Çite, Oğul Esen, "Locally Conformal
   Higher Order Lagrangian Dynamics", arXiv:2411.17300 (v1), https://arxiv.org/abs/2411.17300v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17300/README.md.
-/

public import Papers.arxiv_2411_17300.BellDerivatives
public import Papers.arxiv_2411_17300.LowOrderLagrangian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Locally Conformal Higher-Order Euler–Lagrange Equations

This module formalizes Sections 6 and 8 of Serdar Çite and Oğul Esen,
*Locally Conformal Higher Order Lagrangian Dynamics* (`arXiv:2411.17300v1`), deriving the
locally conformal $n$-th order Euler–Lagrange equations via variational calculus, the Leibniz
rule, and the higher-order conformal Bell polynomials $\mathcal{B}_s$, together with the
specializations $n = 1, 2, 3$.

## Main declarations

* `jetCurve`, `lagrangianPartialN`: $n$-th order jet prolongation
  $t \mapsto (q(t), \dot{q}(t), \dots, q_{(n)}(t))$ and coordinate partial derivatives
  $\partial L / \partial q^i_{(s)}$.
* `conformalLagrangianN`, `conformalLagrangianN_overlap`: local $n$-th order conformal
  Lagrangian $L_\alpha = e^{-\sigma} L$ and chart overlap gluing.
* `eulerLagrangeN`: classical $n$-th order Euler–Lagrange operator.
* `higherOrderAction`, `hasDerivAt_higherOrderAction`,
  `hasDerivAt_higherOrderAction_conformalLagrangianN`,
  `deriv_higherOrderAction_conformalLagrangianN`,
  `eulerLagrangeN_conformalLagrangianN_expanded`: $n$-th order action variation, iterated
  integration by parts, and expanded variational equations.
* `conformalForcingN`, `eulerLagrangeN_conformalLagrangianN`,
  `locallyConformalEulerLagrangeN_iff`: **Proposition 8.1**, characterizing locally conformal
  $n$-th order
  Euler–Lagrange dynamics via $\mathcal{A}^n_i[L]$.
* `conformalForcingN_const`, `eulerLagrangeN_conformalLagrangianN_const_iff`: vanishing of
  $\mathcal{A}^n_i[L]$ for constant conformal factors, recovering `\label{HOEL+}`.
* `conformalForcingN_one_eq`, `conformalForcingN_one_eq_conformalForcing1`,
  `conformalForcingN_two_eq`, `conformalForcingN_two_eq_conformalForcing2`,
  `conformalForcingN_three_eq`: **Examples 8.1, 8.2, and 8.3**.

## Source correspondence

* Section 6:
  - Higher-order Euler–Lagrange operator: `eulerLagrangeN`
  - Chart overlap gluing: `conformalLagrangianN_overlap`
  - Local $n$-th order Lagrangian: `conformalLagrangianN`
  - Action variation & integration by parts:
    `hasDerivAt_higherOrderAction`, `hasDerivAt_higherOrderAction_conformalLagrangianN`,
    `deriv_higherOrderAction_conformalLagrangianN`
  - Expanded variational equations:
    `eulerLagrangeN_conformalLagrangianN_expanded`
* Section 8:
  - Proposition 8.1:
    `conformalForcingN`, `eulerLagrangeN_conformalLagrangianN`,
    `locallyConformalEulerLagrangeN_iff`
  - Classical limit: `conformalForcingN_const`,
    `eulerLagrangeN_conformalLagrangianN_const_iff`
  - Example 8.1: `conformalForcingN_one_eq`,
    `conformalForcingN_one_eq_conformalForcing1`
  - Example 8.2: `conformalForcingN_two_eq`,
    `conformalForcingN_two_eq_conformalForcing2`
  - Example 8.3: `conformalForcingN_three_eq`

All theorems are proved under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17300

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped BigOperators ContDiff Interval Topology

/-! ### Smoothness and Calculus Helpers -/

section Helpers

private lemma contDiff_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k m : ℕ} {f : ℝ → E} (hf : ContDiff ℝ (m + k) f) :
    ContDiff ℝ m (iteratedDeriv k f) := by
  induction k generalizing m with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hk : ContDiff ℝ ((m + 1) + k) f := by
      have heq : (↑m + 1 + ↑k : WithTop ℕ∞) = ↑m + ↑(k + 1) := by
        push_cast
        ring
      rw [heq]
      exact hf
    have h1 := ih hk
    simpa [fderiv_apply_one_eq_deriv] using
      (h1.fderiv_right (m := m) le_rfl).clm_apply (contDiff_const (c := (1 : ℝ)))

private lemma contDiff_top_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {f : ℝ → E} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    simpa [fderiv_apply_one_eq_deriv] using
      (ih.fderiv_right (m := ⊤) le_rfl).clm_apply (contDiff_const (c := (1 : ℝ)))

private lemma iteratedDeriv_eval_pi {r : ℕ} (k : ℕ) {f : ℝ → Fin r → ℝ}
    (hf : ContDiff ℝ ⊤ f) (t : ℝ) (i : Fin r) :
    iteratedDeriv k f t i = iteratedDeriv k (fun τ ↦ f τ i) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hdk : DifferentiableAt ℝ (iteratedDeriv k f) t :=
      ((contDiff_top_iteratedDeriv k hf).differentiable (by simp)) t
    have hpi := (hasDerivAt_pi.mp hdk.hasDerivAt i).deriv
    rw [← hpi]
    congr 1
    funext τ
    exact ih τ

private lemma contDiff_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hsum : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
      convert IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) using 1
      ext t
      exact (Finset.sum_apply t s f).symm
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma jet_basis_expansion {r n : ℕ} (v : Fin (n + 1) → Fin r → ℝ) :
    v = ∑ s : Fin (n + 1), ∑ i : Fin r, v s i • Pi.single s (Pi.single i 1) := by
  ext s₀ i₀
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ite_apply,
    Pi.zero_apply]
  simp

private lemma fderiv_jet_eq_sum {r n : ℕ} (L : (Fin (n + 1) → Fin r → ℝ) → ℝ)
    (j v : Fin (n + 1) → Fin r → ℝ) :
    fderiv ℝ L j v =
      ∑ s : Fin (n + 1), ∑ i : Fin r,
        fderiv ℝ L j (Pi.single s (Pi.single i 1)) * v s i := by
  conv_lhs => rw [jet_basis_expansion v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma integral_mul_iteratedDeriv_eq_of_bdry {m n : ℕ} (hmn : m ≤ n)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) {a b : ℝ}
    (hbdry : ∀ k < n, iteratedDeriv k g a = 0 ∧ iteratedDeriv k g b = 0) :
    ∫ t in a..b, f t * iteratedDeriv m g t =
      ∫ t in a..b, ((-1 : ℝ) ^ m * iteratedDeriv m f t) * g t := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hf' : ContDiff ℝ ⊤ (deriv f) := by
      simpa [← iteratedDeriv_one] using contDiff_top_iteratedDeriv 1 hf
    have hgm : ContDiff ℝ ⊤ (iteratedDeriv m g) := contDiff_top_iteratedDeriv m hg
    have hgm' : ContDiff ℝ ⊤ (deriv (iteratedDeriv m g)) := by
      simpa [← iteratedDeriv_one] using contDiff_top_iteratedDeriv 1 hgm
    have hfd : ∀ t ∈ uIcc a b, HasDerivAt f (deriv f t) t := fun t _ ↦
      ((hf.differentiable (by simp)) t).hasDerivAt
    have hgd : ∀ t ∈ uIcc a b, HasDerivAt (iteratedDeriv m g) (deriv (iteratedDeriv m g) t) t :=
      fun t _ ↦ ((hgm.differentiable (by simp)) t).hasDerivAt
    have hf_int : IntervalIntegrable (deriv f) volume a b :=
      hf'.continuous.intervalIntegrable a b
    have hg_int : IntervalIntegrable (deriv (iteratedDeriv m g)) volume a b :=
      hgm'.continuous.intervalIntegrable a b
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hfd hgd hf_int hg_int
    obtain ⟨hga, hgb⟩ := hbdry m (Nat.lt_of_succ_le hmn)
    rw [iteratedDeriv_succ, hibp, hga, hgb, mul_zero, mul_zero, sub_self, zero_sub,
      ih (Nat.le_of_succ_le hmn) hf', ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [iteratedDeriv_succ', pow_succ]
    ring

private lemma fderiv_slice_jet {r n : ℕ} {L : (Fin (n + 1) → Fin r → ℝ) → ℝ}
    {j : Fin (n + 1) → Fin r → ℝ} (hL : DifferentiableAt ℝ L j)
    (s : Fin (n + 1)) (i : Fin r) :
    fderiv ℝ L j (Pi.single s (Pi.single i 1)) =
      fderiv ℝ (fun u : Fin r → ℝ ↦ L (Function.update j s u)) (j s) (Pi.single i 1) := by
  let ins : (Fin r → ℝ) → (Fin (n + 1) → Fin r → ℝ) := fun u ↦ Function.update j s u
  let compCLM : Fin (n + 1) → (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := fun s' ↦
    if s' = s then ContinuousLinearMap.id ℝ (Fin r → ℝ) else 0
  let dmap : (Fin r → ℝ) →L[ℝ] (Fin (n + 1) → Fin r → ℝ) := ContinuousLinearMap.pi compCLM
  have hd_ins : HasFDerivAt ins dmap (j s) := by
    rw [hasFDerivAt_pi]
    intro s'
    by_cases hs : s' = s
    · subst hs
      simpa [ins, dmap, compCLM] using hasFDerivAt_id (𝕜 := ℝ) (j s')
    · have hconst : (fun u : Fin r → ℝ ↦ ins u s') = fun _ ↦ j s' := by
        funext u
        simp [ins, hs]
      rw [hconst]
      simpa [dmap, compCLM, hs] using hasFDerivAt_const (𝕜 := ℝ) (j s') (j s)
  have hd_apply : dmap (Pi.single i 1) = Pi.single s (Pi.single i 1) := by
    ext s' k
    simp only [dmap, compCLM, ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs with hs
    · subst hs
      simp
    · simp
  have hj0 : ins (j s) = j := Function.update_eq_self s j
  have hL' : HasFDerivAt L (fderiv ℝ L j) (ins (j s)) := by
    rw [hj0]
    exact hL.hasFDerivAt
  have hcomp : HasFDerivAt (L ∘ ins) ((fderiv ℝ L j).comp dmap) (j s) :=
    hL'.comp (j s) hd_ins
  change fderiv ℝ L j (Pi.single s (Pi.single i 1)) = fderiv ℝ (L ∘ ins) (j s) (Pi.single i 1)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hd_apply]

end Helpers

/-! ### Section 6: Higher-Order Jet Coordinates, Conformal Lagrangians & Action Variation -/

section HigherOrderJet

/-- The $n$-th order jet prolongation `t ↦ (q(t), q̇(t), …, q_{(n)}(t))` of a curve
`q : ℝ → Fin r → ℝ`. -/
noncomputable def jetCurve {r : ℕ} (n : ℕ) (q : ℝ → Fin r → ℝ) (t : ℝ) :
    Fin (n + 1) → Fin r → ℝ :=
  fun s ↦ iteratedDeriv s.1 q t

theorem jetCurve_def {r : ℕ} (n : ℕ) (q : ℝ → Fin r → ℝ) (t : ℝ) :
    jetCurve n q t = fun s ↦ iteratedDeriv s.1 q t :=
  rfl

@[simp]
theorem jetCurve_apply {r : ℕ} (n : ℕ) (q : ℝ → Fin r → ℝ) (t : ℝ) (s : Fin (n + 1)) :
    jetCurve n q t s = iteratedDeriv s.1 q t :=
  rfl

theorem jetCurve_zero {r : ℕ} (n : ℕ) (q : ℝ → Fin r → ℝ) (t : ℝ) :
    jetCurve n q t 0 = q t := by
  simp [jetCurve]

/-- The coordinate partial derivative `∂L / ∂q^i_{(s)}` of an $n$-th order Lagrangian `L` at the
jet point `j`. -/
noncomputable def lagrangianPartialN {r n : ℕ}
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (j : Fin (n + 1) → Fin r → ℝ)
    (s : Fin (n + 1)) (i : Fin r) : ℝ :=
  fderiv ℝ L j (Pi.single s (Pi.single i 1))

theorem lagrangianPartialN_def {r n : ℕ}
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (j : Fin (n + 1) → Fin r → ℝ)
    (s : Fin (n + 1)) (i : Fin r) :
    lagrangianPartialN L j s i = fderiv ℝ L j (Pi.single s (Pi.single i 1)) :=
  rfl

/-- The local $n$-th order Lagrangian `L_α(j) = exp(-σ(j 0)) * L(j)` associated to a global
Lagrangian `L` and conformal factor `σ`. -/
noncomputable def conformalLagrangianN {r n : ℕ} (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (j : Fin (n + 1) → Fin r → ℝ) : ℝ :=
  Real.exp (-σ (j 0)) * L j

theorem conformalLagrangianN_def {r n : ℕ} (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (j : Fin (n + 1) → Fin r → ℝ) :
    conformalLagrangianN σ L j = Real.exp (-σ (j 0)) * L j :=
  rfl

@[simp]
theorem conformalLagrangianN_apply {r n : ℕ} (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (j : Fin (n + 1) → Fin r → ℝ) :
    conformalLagrangianN σ L j = Real.exp (-σ (j 0)) * L j :=
  rfl

/-- **Chart gluing of local $n$-th order Lagrangians**.
If `exp(σ_α(q)) * L_α(j) = exp(σ_β(q)) * L_β(j)` on a chart overlap, then `L_α` and `L_β` both
arise as conformal rescalings of the common glued Lagrangian `L`. -/
theorem conformalLagrangianN_overlap {r n : ℕ} {σ_α σ_β : (Fin r → ℝ) → ℝ}
    {L_α L_β : (Fin (n + 1) → Fin r → ℝ) → ℝ}
    (hglue : ∀ j, Real.exp (σ_α (j 0)) * L_α j = Real.exp (σ_β (j 0)) * L_β j) :
    let L : (Fin (n + 1) → Fin r → ℝ) → ℝ := fun j ↦ Real.exp (σ_α (j 0)) * L_α j
    L_α = conformalLagrangianN σ_α L ∧ L_β = conformalLagrangianN σ_β L := by
  intro L
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · simp [L, conformalLagrangianN, ← mul_assoc, ← Real.exp_add]
  · simp only [L, conformalLagrangianN]
    rw [hglue j, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The classical $n$-th order Euler–Lagrange operator:
`∑_{s=0}^n (-1)^s d^s/dt^s (∂L / ∂q^i_{(s)})`. -/
noncomputable def eulerLagrangeN {r : ℕ} (n : ℕ)
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) : ℝ :=
  ∑ s : Fin (n + 1), (-1 : ℝ) ^ s.1 *
    iteratedDeriv s.1 (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) t

theorem eulerLagrangeN_def {r : ℕ} (n : ℕ)
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) :
    eulerLagrangeN n L q t i = ∑ s : Fin (n + 1), (-1 : ℝ) ^ s.1 *
      iteratedDeriv s.1 (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) t :=
  rfl

/-- The $n$-th order action functional `∫ t in a..b, L(q(t), q̇(t), …, q_{(n)}(t))`. -/
noncomputable def higherOrderAction {r : ℕ} (n : ℕ)
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L (jetCurve n q t)

theorem higherOrderAction_def {r : ℕ} (n : ℕ)
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (a b : ℝ) :
    higherOrderAction n L q a b = ∫ t in a..b, L (jetCurve n q t) :=
  rfl

private lemma jetCurve_add_smul {r : ℕ} (n : ℕ) {q δq : ℝ → Fin r → ℝ}
    (hq : ContDiff ℝ ⊤ q) (hδq : ContDiff ℝ ⊤ δq) (ε t : ℝ) :
    jetCurve n (fun τ ↦ q τ + ε • δq τ) t = jetCurve n q t + ε • jetCurve n δq t := by
  ext s i
  have hq_s : ContDiffAt ℝ s.1 q t := (hq.of_le le_top).contDiffAt
  have hδq_s : ContDiffAt ℝ s.1 (ε • δq) t :=
    ((contDiff_const.smul hδq).of_le le_top).contDiffAt
  have hsum : (fun τ ↦ q τ + ε • δq τ) = q + (ε • δq) := rfl
  simp only [jetCurve_apply, Pi.add_apply, Pi.smul_apply]
  rw [hsum, iteratedDeriv_add hq_s hδq_s, iteratedDeriv_const_smul_field]
  rfl

private lemma contDiff_top_jetCurve {r : ℕ} (n : ℕ) {q : ℝ → Fin r → ℝ}
    (hq : ContDiff ℝ ⊤ q) : ContDiff ℝ ⊤ (jetCurve n q) := by
  rw [contDiff_pi]
  intro s
  exact contDiff_top_iteratedDeriv s.1 hq

private lemma contDiff_jetCurve {r : ℕ} (n m : ℕ) {q : ℝ → Fin r → ℝ}
    (hq : ContDiff ℝ (m + n) q) : ContDiff ℝ m (jetCurve n q) := by
  rw [contDiff_pi]
  intro s
  have hle : (↑(m + s.1) : WithTop ℕ∞) ≤ ↑(m + n) := by
    exact_mod_cast Nat.add_le_add_left (Nat.le_of_lt_succ s.2) m
  exact contDiff_iteratedDeriv (hq.of_le hle)

/-- **First variation and iterated integration by parts for the $n$-th order action**: for
smooth `L₀`, `q`, and variation `δq` vanishing
together with its derivatives up to order `n - 1` at `a` and `b`, the variation of the action
at `ε = 0` equals the integral of the $n$-th order Euler–Lagrange expression paired with `δq`. -/
theorem hasDerivAt_higherOrderAction {r : ℕ} (n : ℕ)
    {L₀ : (Fin (n + 1) → Fin r → ℝ) → ℝ} {q δq : ℝ → Fin r → ℝ}
    (hL₀ : ContDiff ℝ ⊤ L₀) (hq : ContDiff ℝ ⊤ q) (hδq : ContDiff ℝ ⊤ δq)
    (a b : ℝ) (hbdry : ∀ k < n, iteratedDeriv k δq a = 0 ∧ iteratedDeriv k δq b = 0) :
    HasDerivAt (fun ε : ℝ ↦ higherOrderAction n L₀ (fun t ↦ q t + ε • δq t) a b)
      (∫ t in a..b, ∑ i : Fin r, eulerLagrangeN n L₀ q t i * δq t i) 0 := by
  let jq := jetCurve n q
  let jδq := jetCurve n δq
  let G : ℝ × ℝ → ℝ := fun z ↦ L₀ (jq z.2 + z.1 • jδq z.2)
  have hjq : ContDiff ℝ ⊤ jq := contDiff_top_jetCurve n hq
  have hjδq : ContDiff ℝ ⊤ jδq := contDiff_top_jetCurve n hδq
  have hG : ContDiff ℝ ⊤ G :=
    hL₀.comp ((hjq.comp contDiff_snd).add (contDiff_fst.smul (hjδq.comp contDiff_snd)))
  have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    (hG.of_le le_top).contDiffOn (x₀ := 0) (a := a) (b := b) (Set.subset_univ _)).2
  have hact : (fun ε : ℝ ↦ higherOrderAction n L₀ (fun t ↦ q t + ε • δq t) a b) =
      fun ε : ℝ ↦ ∫ t in a..b, G (ε, t) := by
    funext ε
    simp only [higherOrderAction, G, jq, jδq]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [jetCurve_add_smul n hq hδq ε t]
  rw [hact]
  refine hparam.congr_deriv ?_
  have hpt : ∀ t : ℝ, fderiv ℝ G (0, t) (1, 0) =
      ∑ s : Fin (n + 1), ∑ i : Fin r,
        lagrangianPartialN L₀ (jq t) s i * iteratedDeriv s.1 (fun τ ↦ δq τ i) t := by
    intro t
    have hpath : HasDerivAt (fun ε : ℝ ↦ (ε, t)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 t)
    have hG_at : HasDerivAt (G ∘ fun ε : ℝ ↦ (ε, t)) (fderiv ℝ G (0, t) (1, 0)) 0 :=
      ((hG.differentiable (by simp)) (0, t)).hasFDerivAt.comp_hasDerivAt 0 hpath
    have hline : HasDerivAt (fun ε : ℝ ↦ jq t + ε • jδq t) (jδq t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (jδq t)).const_add (jq t)
    have hL_at : HasFDerivAt L₀ (fderiv ℝ L₀ (jq t)) (jq t + (0 : ℝ) • jδq t) := by
      simpa using ((hL₀.differentiable (by simp)) (jq t)).hasFDerivAt
    have hG_at' : HasDerivAt (fun ε : ℝ ↦ G (ε, t)) (fderiv ℝ L₀ (jq t) (jδq t)) 0 :=
      hL_at.comp_hasDerivAt 0 hline
    rw [hG_at.unique hG_at', fderiv_jet_eq_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : jδq t s i = iteratedDeriv s.1 (fun τ ↦ δq τ i) t :=
      iteratedDeriv_eval_pi s.1 hδq t i
    rw [lagrangianPartialN_def, hcoord]
  rw [intervalIntegral.integral_congr fun t _ ↦ hpt t]
  have hcont_term : ∀ (s : Fin (n + 1)) (i : Fin r),
      ContDiff ℝ ⊤ (fun t ↦ lagrangianPartialN L₀ (jq t) s i *
        iteratedDeriv s.1 (fun τ ↦ δq τ i) t) := by
    intro s i
    have h1 : ContDiff ℝ ⊤ (fun t ↦ lagrangianPartialN L₀ (jq t) s i) :=
      ((hL₀.fderiv_right le_top).clm_apply contDiff_const).comp hjq
    have h2 : ContDiff ℝ ⊤ (iteratedDeriv s.1 (fun τ ↦ δq τ i)) :=
      contDiff_top_iteratedDeriv s.1 ((contDiff_pi.mp hδq) i)
    exact h1.mul h2
  rw [intervalIntegral_finset_sum Finset.univ fun s _ ↦
      (Continuous.intervalIntegrable (ContDiff.continuous
        (contDiff_finset_sum Finset.univ fun i _ ↦ hcont_term s i)) a b)]
  have hsum_comm : (∫ t in a..b, ∑ i : Fin r, eulerLagrangeN n L₀ q t i * δq t i) =
      ∑ s : Fin (n + 1), ∫ t in a..b, ∑ i : Fin r,
        ((-1 : ℝ) ^ s.1 * iteratedDeriv s.1 (fun τ ↦ lagrangianPartialN L₀ (jq τ) s i) t) *
          δq t i := by
    have hrew : (fun t ↦ ∑ i : Fin r, eulerLagrangeN n L₀ q t i * δq t i) =
        fun t ↦ ∑ s : Fin (n + 1), ∑ i : Fin r,
          ((-1 : ℝ) ^ s.1 * iteratedDeriv s.1 (fun τ ↦ lagrangianPartialN L₀ (jq τ) s i) t) *
            δq t i := by
      funext t
      simp only [eulerLagrangeN_def, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hrew, intervalIntegral_finset_sum Finset.univ]
    intro s _
    refine Continuous.intervalIntegrable
      (ContDiff.continuous (contDiff_finset_sum Finset.univ fun i _ ↦ ?_)) a b
    have h1 : ContDiff ℝ ⊤ (fun t ↦ lagrangianPartialN L₀ (jq t) s i) :=
      ((hL₀.fderiv_right le_top).clm_apply contDiff_const).comp hjq
    exact (contDiff_const.mul (contDiff_top_iteratedDeriv s.1 h1)).mul ((contDiff_pi.mp hδq) i)
  rw [hsum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ fun i _ ↦
      (hcont_term s i).continuous.intervalIntegrable a b,
    intervalIntegral_finset_sum Finset.univ]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hf : ContDiff ℝ ⊤ (fun t ↦ lagrangianPartialN L₀ (jq t) s i) :=
      ((hL₀.fderiv_right le_top).clm_apply contDiff_const).comp hjq
    have hg : ContDiff ℝ ⊤ (fun t ↦ δq t i) := (contDiff_pi.mp hδq) i
    have hbdry_i : ∀ k < n, iteratedDeriv k (fun t ↦ δq t i) a = 0 ∧
        iteratedDeriv k (fun t ↦ δq t i) b = 0 := by
      intro k hk
      obtain ⟨ha, hb⟩ := hbdry k hk
      rw [← iteratedDeriv_eval_pi k hδq a i, ← iteratedDeriv_eval_pi k hδq b i]
      exact ⟨congrFun ha i, congrFun hb i⟩
    exact integral_mul_iteratedDeriv_eq_of_bdry (Nat.le_of_lt_succ s.2) hf hg hbdry_i
  · intro i _
    have h1 : ContDiff ℝ ⊤ (fun t ↦ lagrangianPartialN L₀ (jq t) s i) :=
      ((hL₀.fderiv_right le_top).clm_apply contDiff_const).comp hjq
    exact ((contDiff_const.mul (contDiff_top_iteratedDeriv s.1 h1)).mul
      ((contDiff_pi.mp hδq) i)).continuous.intervalIntegrable a b

private lemma contDiff_top_conformalLagrangianN {r n : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L : (Fin (n + 1) → Fin r → ℝ) → ℝ}
    (hL : ContDiff ℝ ⊤ L) (hσ : ContDiff ℝ ⊤ σ) :
    ContDiff ℝ ⊤ (conformalLagrangianN σ L) := by
  have heval0 : ContDiff ℝ ⊤ (fun j : Fin (n + 1) → Fin r → ℝ ↦ j 0) :=
    contDiff_pi.mp contDiff_id 0
  exact (((hσ.comp heval0).neg).exp).mul hL

/-- **Variation of the locally conformal $n$-th order action**:
differentiating `∫_a^b e^{-σ(q + ε δq)} L(q + ε δq, …, (q + ε δq)_{(n)}) dt` at `ε = 0` and
integrating by parts `n` times produces the $n$-th order Euler–Lagrange operator of
`conformalLagrangianN σ L` paired with `δq`. -/
theorem hasDerivAt_higherOrderAction_conformalLagrangianN {r : ℕ} (n : ℕ)
    {σ : (Fin r → ℝ) → ℝ} {L : (Fin (n + 1) → Fin r → ℝ) → ℝ} {q δq : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ ⊤ L) (hσ : ContDiff ℝ ⊤ σ) (hq : ContDiff ℝ ⊤ q) (hδq : ContDiff ℝ ⊤ δq)
    (a b : ℝ) (hbdry : ∀ k < n, iteratedDeriv k δq a = 0 ∧ iteratedDeriv k δq b = 0) :
    HasDerivAt
      (fun ε : ℝ ↦ higherOrderAction n (conformalLagrangianN σ L)
        (fun t ↦ q t + ε • δq t) a b)
      (∫ t in a..b, ∑ i : Fin r,
        eulerLagrangeN n (conformalLagrangianN σ L) q t i * δq t i) 0 :=
  hasDerivAt_higherOrderAction n
    (contDiff_top_conformalLagrangianN hL hσ) hq hδq a b hbdry

/-- Derivative form of the locally conformal $n$-th order action variation. -/
theorem deriv_higherOrderAction_conformalLagrangianN {r : ℕ} (n : ℕ)
    {σ : (Fin r → ℝ) → ℝ} {L : (Fin (n + 1) → Fin r → ℝ) → ℝ} {q δq : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ ⊤ L) (hσ : ContDiff ℝ ⊤ σ) (hq : ContDiff ℝ ⊤ q) (hδq : ContDiff ℝ ⊤ δq)
    (a b : ℝ) (hbdry : ∀ k < n, iteratedDeriv k δq a = 0 ∧ iteratedDeriv k δq b = 0) :
    deriv
      (fun ε : ℝ ↦ higherOrderAction n (conformalLagrangianN σ L)
        (fun t ↦ q t + ε • δq t) a b) 0 =
      ∫ t in a..b, ∑ i : Fin r,
        eulerLagrangeN n (conformalLagrangianN σ L) q t i * δq t i :=
  (hasDerivAt_higherOrderAction_conformalLagrangianN n hL hσ hq hδq a b hbdry).deriv

private lemma differentiableAt_conformalLagrangianN {r n : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L : (Fin (n + 1) → Fin r → ℝ) → ℝ} {j : Fin (n + 1) → Fin r → ℝ}
    (hL : DifferentiableAt ℝ L j) (hσ : DifferentiableAt ℝ σ (j 0)) :
    DifferentiableAt ℝ (conformalLagrangianN σ L) j := by
  have hid : Differentiable ℝ (fun w : Fin (n + 1) → Fin r → ℝ ↦ w) := differentiable_id
  have heval0 : DifferentiableAt ℝ (fun w : Fin (n + 1) → Fin r → ℝ ↦ w 0) j :=
    (differentiable_pi.mp hid 0) j
  exact (((hσ.comp j heval0).neg).exp).mul hL

private lemma lagrangianPartialN_conformalLagrangianN_zero {r n : ℕ}
    {σ : (Fin r → ℝ) → ℝ} {L : (Fin (n + 1) → Fin r → ℝ) → ℝ}
    (hL : Differentiable ℝ L) (hσ : Differentiable ℝ σ)
    (j : Fin (n + 1) → Fin r → ℝ) (i : Fin r) :
    lagrangianPartialN (conformalLagrangianN σ L) j 0 i =
      Real.exp (-σ (j 0)) * lagrangianPartialN L j 0 i -
        Real.exp (-σ (j 0)) * partialCoord σ (j 0) ![i] * L j := by
  have heval0 : HasFDerivAt (fun w : Fin (n + 1) → Fin r → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (0 : Fin (n + 1))) j := hasFDerivAt_apply (𝕜 := ℝ) 0 j
  have hexp_at : HasFDerivAt (fun w : Fin (n + 1) → Fin r → ℝ ↦ Real.exp (-σ (w 0)))
      (Real.exp (-σ (j 0)) • (-((fderiv ℝ σ (j 0)).comp (ContinuousLinearMap.proj 0)))) j :=
    (((hσ (j 0)).hasFDerivAt.comp j heval0).neg).exp
  have hprod : fderiv ℝ ((fun w ↦ Real.exp (-σ (w 0))) * L) j =
      Real.exp (-σ (j 0)) • fderiv ℝ L j +
        L j • fderiv ℝ (fun w ↦ Real.exp (-σ (w 0))) j :=
    fderiv_mul hexp_at.differentiableAt (hL j)
  change fderiv ℝ ((fun w ↦ Real.exp (-σ (w 0))) * L) j (Pi.single 0 (Pi.single i 1)) = _
  rw [hprod, add_apply, smul_apply, smul_apply, hexp_at.fderiv, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, lagrangianPartialN_def, partialCoord_one]
  change Real.exp (-σ (j 0)) * fderiv ℝ L j (Pi.single 0 (Pi.single i 1)) +
      L j * (Real.exp (-σ (j 0)) * -fderiv ℝ σ (j 0) (Pi.single i 1)) =
    Real.exp (-σ (j 0)) * fderiv ℝ L j (Pi.single 0 (Pi.single i 1)) -
      Real.exp (-σ (j 0)) * fderiv ℝ σ (j 0) (Pi.single i 1) * L j
  ring

private lemma lagrangianPartialN_conformalLagrangianN_succ {r n : ℕ}
    {σ : (Fin r → ℝ) → ℝ} {L : (Fin (n + 1) → Fin r → ℝ) → ℝ}
    (hL : Differentiable ℝ L) (hσ : Differentiable ℝ σ)
    (j : Fin (n + 1) → Fin r → ℝ) (s : Fin n) (i : Fin r) :
    lagrangianPartialN (conformalLagrangianN σ L) j s.succ i =
      Real.exp (-σ (j 0)) * lagrangianPartialN L j s.succ i := by
  have hcL : DifferentiableAt ℝ (conformalLagrangianN σ L) j :=
    differentiableAt_conformalLagrangianN (hL j) (hσ (j 0))
  have hconst_slice :
      (fun u : Fin r → ℝ ↦ conformalLagrangianN σ L (Function.update j s.succ u)) =
      fun u : Fin r → ℝ ↦ Real.exp (-σ (j 0)) * L (Function.update j s.succ u) := by
    funext u
    simp [conformalLagrangianN, s.succ_ne_zero.symm]
  have hL_slice : DifferentiableAt ℝ (fun u : Fin r → ℝ ↦ L (Function.update j s.succ u))
      (j s.succ) := by
    have hins_cd : ContDiff ℝ ⊤ (fun u : Fin r → ℝ ↦ Function.update j s.succ u) := by
      rw [contDiff_pi]
      intro s'
      by_cases hs : s' = s.succ
      · subst hs
        have hid : ContDiff ℝ ⊤ (fun u : Fin r → ℝ ↦ u) := contDiff_id
        simpa [Function.update] using hid
      · have hcon : (fun u : Fin r → ℝ ↦ Function.update j s.succ u s') = fun _ ↦ j s' := by
          funext u
          simp [hs]
        rw [hcon]
        exact contDiff_const
    exact (hL (Function.update j s.succ (j s.succ))).comp (j s.succ)
      ((hins_cd.differentiable (by simp)) (j s.succ))
  rw [lagrangianPartialN_def, fderiv_slice_jet hcL, hconst_slice, fderiv_const_mul hL_slice,
    smul_apply, smul_eq_mul, lagrangianPartialN_def, fderiv_slice_jet (hL j)]

/-- **Expanded locally conformal $n$-th order Euler–Lagrange expression**:
`eulerLagrangeN n (exp(-σ) * L) q t i = ∑_{s=0}^n (-1)^s d^s/dt^s (exp(-σ(q)) * ∂L/∂q^i_{(s)}) -`
`exp(-σ(q(t))) * (∂σ/∂q^i) * L`. -/
theorem eulerLagrangeN_conformalLagrangianN_expanded {r : ℕ} (n : ℕ)
    {σ : (Fin r → ℝ) → ℝ} {L : (Fin (n + 1) → Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ 1 L) (hσ : ContDiff ℝ 1 σ) (t : ℝ) (i : Fin r) :
    eulerLagrangeN n (conformalLagrangianN σ L) q t i =
      (∑ s : Fin (n + 1), (-1 : ℝ) ^ s.1 *
        iteratedDeriv s.1 (fun τ ↦ Real.exp (-σ (q τ)) *
          lagrangianPartialN L (jetCurve n q τ) s i) t) -
      Real.exp (-σ (q t)) * partialCoord σ (q t) ![i] * L (jetCurve n q t) := by
  have hLd : Differentiable ℝ L := hL.differentiable one_ne_zero
  have hσd : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  rw [eulerLagrangeN_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero, Fin.val_succ]
  rw [lagrangianPartialN_conformalLagrangianN_zero hLd hσd]
  simp_rw [lagrangianPartialN_conformalLagrangianN_succ hLd hσd, jetCurve_zero]
  ring

end HigherOrderJet

/-! ### Section 8: Locally Conformal Higher-Order Euler–Lagrange Equations -/

section HigherOrderLCEL

/-- The $n$-th order locally conformal forcing operator $\mathcal{A}^n_i[L]$:
`𝒜^n_i[L](t) = φ_i L +`
`∑_{s=1}^n (-1)^{s+1} ∑_{a=0}^{s-1} C(s, a) ℬ_{s-a} d^a/dt^a (∂L/∂q^i_{(s)})`. -/
noncomputable def conformalForcingN {r : ℕ} (n : ℕ) (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) : ℝ :=
  partialCoord σ (q t) ![i] * L (jetCurve n q t) +
    ∑ s ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (s + 1) *
      ∑ a ∈ Finset.range s, (Nat.choose s a : ℝ) *
        conformalBell (s - a) σ q t *
        iteratedDeriv a (fun τ ↦ if hs : s < n + 1 then
          lagrangianPartialN L (jetCurve n q τ) ⟨s, hs⟩ i else 0) t

theorem conformalForcingN_def {r : ℕ} (n : ℕ) (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) :
    conformalForcingN n σ L q t i =
      partialCoord σ (q t) ![i] * L (jetCurve n q t) +
        ∑ s ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (s + 1) *
          ∑ a ∈ Finset.range s, (Nat.choose s a : ℝ) *
            conformalBell (s - a) σ q t *
            iteratedDeriv a (fun τ ↦ if hs : s < n + 1 then
              lagrangianPartialN L (jetCurve n q τ) ⟨s, hs⟩ i else 0) t :=
  rfl

/-- Explicit relation between the $n$-th order Euler–Lagrange expression of `L_α = exp(-σ) * L`
and the $n$-th order locally conformal forcing operator $\mathcal{A}^n_i[L]$:
`eulerLagrangeN n (exp(-σ) * L) q t i =`
`exp(-σ(q(t))) * (eulerLagrangeN n L q t i - 𝒜^n_i[L](t))`. -/
theorem eulerLagrangeN_conformalLagrangianN {r : ℕ} (n : ℕ)
    {σ : (Fin r → ℝ) → ℝ} {L : (Fin (n + 1) → Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ (n + 1) L) (hσ : ContDiff ℝ (max 1 n) σ) (hq : ContDiff ℝ (2 * n) q)
    (t : ℝ) (i : Fin r) :
    eulerLagrangeN n (conformalLagrangianN σ L) q t i =
      Real.exp (-σ (q t)) * (eulerLagrangeN n L q t i - conformalForcingN n σ L q t i) := by
  have hL1 : ContDiff ℝ 1 L :=
    hL.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  have hσ1 : ContDiff ℝ 1 σ :=
    hσ.of_le (le_max_left (1 : WithTop ℕ∞) ↑n)
  have hσn : ContDiff ℝ n σ :=
    hσ.of_le (le_max_right (1 : WithTop ℕ∞) ↑n)
  have hqn : ContDiff ℝ n q :=
    hq.of_le (by exact_mod_cast Nat.le_mul_of_pos_left n (by decide))
  have hq2n : ContDiff ℝ (n + n) q := by
    have heq : (2 * ↑n : WithTop ℕ∞) = ↑(n + n) := by
      push_cast
      ring
    rwa [heq] at hq
  have hjq : ContDiff ℝ n (jetCurve n q) := contDiff_jetCurve n n hq2n
  have hexp_cd : ContDiff ℝ n (fun τ ↦ Real.exp (-σ (q τ))) :=
    ((hσn.comp hqn).neg).exp
  have hpart_cd : ∀ s : Fin (n + 1),
      ContDiff ℝ n (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) := fun s ↦
    ((hL.fderiv_right (m := n) le_rfl).clm_apply contDiff_const).comp hjq
  have hterm : ∀ s : Fin (n + 1),
      (-1 : ℝ) ^ s.1 *
        iteratedDeriv s.1 (fun τ ↦ Real.exp (-σ (q τ)) *
          lagrangianPartialN L (jetCurve n q τ) s i) t =
      Real.exp (-σ (q t)) *
        ((-1 : ℝ) ^ s.1 *
          iteratedDeriv s.1 (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) t) -
      Real.exp (-σ (q t)) *
        ((-1 : ℝ) ^ (s.1 + 1) *
          ∑ a ∈ Finset.range s.1, (Nat.choose s.1 a : ℝ) *
            conformalBell (s.1 - a) σ q t *
            iteratedDeriv a (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) t) := by
    intro s
    have hs_le : (↑s.1 : WithTop ℕ∞) ≤ ↑n := by
      exact_mod_cast Nat.le_of_lt_succ s.2
    have hmul := iteratedDeriv_mul (n := s.1) (x := t)
      ((hpart_cd s).of_le hs_le).contDiffAt (hexp_cd.of_le hs_le).contDiffAt
    have hcomm :
        (fun τ ↦ Real.exp (-σ (q τ)) * lagrangianPartialN L (jetCurve n q τ) s i) =
        (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) *
          (fun τ ↦ Real.exp (-σ (q τ))) := by
      funext τ
      exact mul_comm _ _
    have hlast :
        (Nat.choose s.1 s.1 : ℝ) *
          iteratedDeriv s.1 (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) t *
          iteratedDeriv (s.1 - s.1) (fun τ ↦ Real.exp (-σ (q τ))) t =
        Real.exp (-σ (q t)) *
          iteratedDeriv s.1 (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) t := by
      rw [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul, iteratedDeriv_zero, mul_comm]
    rw [hcomm, hmul, Finset.sum_range_succ, hlast]
    have hsub : ∀ a ∈ Finset.range s.1,
        (Nat.choose s.1 a : ℝ) *
          iteratedDeriv a (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) t *
          iteratedDeriv (s.1 - a) (fun τ ↦ Real.exp (-σ (q τ))) t =
        Real.exp (-σ (q t)) * ((Nat.choose s.1 a : ℝ) *
          conformalBell (s.1 - a) σ q t *
          iteratedDeriv a (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) t) := by
      intro a ha
      have hsa_le : (↑(s.1 - a) : WithTop ℕ∞) ≤ ↑n := by
        exact_mod_cast (Nat.sub_le s.1 a).trans (Nat.le_of_lt_succ s.2)
      rw [iteratedDeriv_exp_neg_comp (s.1 - a)
        (hσn.of_le hsa_le).contDiffAt (hqn.of_le hsa_le).contDiffAt]
      ring
    rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, pow_succ]
    ring
  rw [eulerLagrangeN_conformalLagrangianN_expanded n hL1 hσ1 t i]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_succ (n := n) (f := fun s : Fin (n + 1) ↦
    (-1 : ℝ) ^ (s.1 + 1) * ∑ a ∈ Finset.range s.1, (Nat.choose s.1 a : ℝ) *
      conformalBell (s.1 - a) σ q t *
      iteratedDeriv a (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) s i) t)]
  simp only [Fin.val_zero, Fin.val_succ, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
  have hsum_icc :
      (∑ x : Fin n, (-1 : ℝ) ^ (x.1 + 1 + 1) *
        ∑ a ∈ Finset.range (x.1 + 1), (Nat.choose (x.1 + 1) a : ℝ) *
          conformalBell (x.1 + 1 - a) σ q t *
          iteratedDeriv a (fun τ ↦ lagrangianPartialN L (jetCurve n q τ) x.succ i) t) =
      ∑ s ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (s + 1) *
        ∑ a ∈ Finset.range s, (Nat.choose s a : ℝ) *
          conformalBell (s - a) σ q t *
          iteratedDeriv a (fun τ ↦ if hs : s < n + 1 then
            lagrangianPartialN L (jetCurve n q τ) ⟨s, hs⟩ i else 0) t := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_bij (fun (k : ℕ) _ ↦ k + 1)
      (fun k hk ↦ by
        have hkn : k < n := Finset.mem_range.mp hk
        exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, Nat.succ_le_of_lt hkn⟩)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
      (fun s hs ↦ by
        obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
        exact ⟨s - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hs1⟩)
      (fun k hk ↦ ?_)
    have hkn : k < n := Finset.mem_range.mp hk
    have hlt : k + 1 < n + 1 := Nat.succ_lt_succ hkn
    simp only [dite_eq_left_of_eq_true (eq_true hkn), dite_eq_left_of_eq_true (eq_true hlt)]
    rfl
  rw [hsum_icc, eulerLagrangeN_def, conformalForcingN_def]
  ring

/-- **Proposition 8.1**: For a `C^{n+1}`
Lagrangian `L`, a `C^{max 1 n}` conformal factor `σ`, and a `C^{2n}` curve `q`, the curve `q`
satisfies the classical $n$-th order Euler–Lagrange equations for the local Lagrangian
`L_α(j) = exp(-σ(j 0)) * L(j)` if and only if it satisfies the locally conformal $n$-th order
Euler–Lagrange equations `eulerLagrangeN n L q t i = conformalForcingN n σ L q t i`. -/
theorem locallyConformalEulerLagrangeN_iff {r : ℕ} (n : ℕ)
    {σ : (Fin r → ℝ) → ℝ} {L : (Fin (n + 1) → Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ (n + 1) L) (hσ : ContDiff ℝ (max 1 n) σ) (hq : ContDiff ℝ (2 * n) q)
    (t : ℝ) (i : Fin r) :
    eulerLagrangeN n (conformalLagrangianN σ L) q t i = 0 ↔
      eulerLagrangeN n L q t i = conformalForcingN n σ L q t i := by
  rw [eulerLagrangeN_conformalLagrangianN n hL hσ hq t i,
    mul_eq_zero, or_iff_right (Real.exp_ne_zero (-σ (q t))), sub_eq_zero]

/-- Smooth (`C^∞`) specialization of Proposition 8.1. -/
theorem locallyConformalEulerLagrangeN_iff_smooth {r : ℕ} (n : ℕ)
    {σ : (Fin r → ℝ) → ℝ} {L : (Fin (n + 1) → Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ ⊤ L) (hσ : ContDiff ℝ ⊤ σ) (hq : ContDiff ℝ ⊤ q)
    (t : ℝ) (i : Fin r) :
    eulerLagrangeN n (conformalLagrangianN σ L) q t i = 0 ↔
      eulerLagrangeN n L q t i = conformalForcingN n σ L q t i :=
  locallyConformalEulerLagrangeN_iff n (hL.of_le le_top) (hσ.of_le le_top) (hq.of_le le_top) t i

private lemma conformalBell_const_succ {r : ℕ} (k : ℕ) (c : ℝ)
    (q : ℝ → Fin r → ℝ) (t : ℝ) :
    conformalBell (k + 1) (fun _ ↦ c) q t = 0 := by
  rw [conformalBell_def]
  refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun I _ ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hidx : indexedBellPoly (k + 1) 0 q t I = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
      exact absurd (Finset.card_eq_zero.mp (Finset.mem_filter.mp hp).2)
        (p.parts_nonempty (Finset.bot_eq_empty ▸ hne.ne_empty)).ne_empty
    rw [hidx, mul_zero]
  · have hphi : phiTensor (fun _ ↦ c) (q t) I = 0 := by
      rw [phiTensor_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
      obtain ⟨S, hS⟩ := p.parts_nonempty (Finset.bot_eq_empty ▸ huniv_ne.ne_empty)
      have hS_pos : 0 < S.card := Finset.card_pos.mpr (p.nonempty_of_mem_parts hS)
      have hblock : partialCoordBlock (fun _ ↦ c) (q t) I S = 0 := by
        rw [partialCoordBlock_def, partialCoord_def,
          iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hS_pos)]
        simp
      rw [Finset.prod_eq_zero hS hblock, mul_zero]
    rw [hphi, zero_mul]

/-- **Trivial-factor reduction (Section 8)**: when the conformal factor `σ` is constant
(`φ_k = 0`), the $n$-th order conformal forcing operator $\mathcal{A}^n_i[L]$ vanishes
identically. -/
theorem conformalForcingN_const {r : ℕ} (n : ℕ) (c : ℝ)
    (L : (Fin (n + 1) → Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) :
    conformalForcingN n (fun _ ↦ c) L q t i = 0 := by
  rw [conformalForcingN_def, partialCoord_one]
  change fderiv ℝ (Function.const (Fin r → ℝ) c) (q t) (coordVec i) * L (jetCurve n q t) + _ = 0
  rw [fderiv_const]
  simp only [Pi.zero_apply, zero_apply, zero_mul, zero_add]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs_ge : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hinner :
      (∑ a ∈ Finset.range s, (Nat.choose s a : ℝ) *
        conformalBell (s - a) (fun _ ↦ c) q t *
        iteratedDeriv a (fun τ ↦ if hs' : s < n + 1 then
          lagrangianPartialN L (jetCurve n q τ) ⟨s, hs'⟩ i else 0) t) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have has : a < s := Finset.mem_range.mp ha
    have hsub : s - a = (s - a - 1) + 1 := by omega
    rw [hsub, conformalBell_const_succ, mul_zero, zero_mul]
  rw [hinner, mul_zero]

/-- For a constant conformal factor `σ(q) = c`, Proposition 8.1 reduces to the classical
$n$-th order Euler–Lagrange equation. -/
theorem eulerLagrangeN_conformalLagrangianN_const_iff {r : ℕ} (n : ℕ) (c : ℝ)
    {L : (Fin (n + 1) → Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ (n + 1) L) (hq : ContDiff ℝ (2 * n) q) (t : ℝ) (i : Fin r) :
    eulerLagrangeN n (conformalLagrangianN (fun _ ↦ c) L) q t i = 0 ↔
      eulerLagrangeN n L q t i = 0 := by
  rw [locallyConformalEulerLagrangeN_iff n hL contDiff_const hq t i, conformalForcingN_const]

end HigherOrderLCEL

/-! ### Section 8 Examples: Specializations $n = 1, 2, 3$ -/

section Examples

/-- **Example 8.1**: for `n = 1`, the conformal forcing
operator expands as `𝒜¹_i[L] = φ_i L + ℬ_1 (∂L/∂q̇^i)`. -/
theorem conformalForcingN_one_eq {r : ℕ} (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin 2 → Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) :
    conformalForcingN 1 σ L q t i =
      partialCoord σ (q t) ![i] * L (jetCurve 1 q t) +
        conformalBell 1 σ q t * lagrangianPartialN L (jetCurve 1 q t) 1 i := by
  rw [conformalForcingN_def, Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_one]
  norm_num [iteratedDeriv_zero]

/-- **Agreement of Example 8.1 with Proposition 3.1**: for a first-order Lagrangian `L(q, v)`,
`conformalForcingN 1` agrees identically with `conformalForcing1` from
`LowOrderLagrangian`. -/
theorem conformalForcingN_one_eq_conformalForcing1 {r : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L : (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 1 L (q t, deriv q t))
    (hσ : ContDiffAt ℝ 1 σ (q t)) (hq : ContDiffAt ℝ 1 q t) (i : Fin r) :
    conformalForcingN 1 σ (fun j ↦ L (j 0, j 1)) q t i =
      conformalForcing1 σ L q t i := by
  have hj0 : jetCurve 1 q t 0 = q t := jetCurve_zero 1 q t
  have hj1 : jetCurve 1 q t 1 = deriv q t := congrFun iteratedDeriv_one t
  have hLd : DifferentiableAt ℝ (fun j : Fin 2 → Fin r → ℝ ↦ L (j 0, j 1)) (jetCurve 1 q t) := by
    have hp : DifferentiableAt ℝ (fun j : Fin 2 → Fin r → ℝ ↦ (j 0, j 1)) (jetCurve 1 q t) :=
      (hasFDerivAt_apply (𝕜 := ℝ) 0 (jetCurve 1 q t)).differentiableAt.prodMk
        (hasFDerivAt_apply (𝕜 := ℝ) 1 (jetCurve 1 q t)).differentiableAt
    have hL' : DifferentiableAt ℝ L (jetCurve 1 q t 0, jetCurve 1 q t 1) := by
      simpa [hj0, hj1] using hL.differentiableAt one_ne_zero
    exact hL'.comp (jetCurve 1 q t) hp
  have hpart1 :
      lagrangianPartialN (fun j : Fin 2 → Fin r → ℝ ↦ L (j 0, j 1)) (jetCurve 1 q t) 1 i =
        fderiv ℝ (fun u ↦ L (q t, u)) (deriv q t) (Pi.single i 1) := by
    rw [lagrangianPartialN_def, fderiv_slice_jet hLd 1 i, hj1]
    have hfun : (fun u : Fin r → ℝ ↦
        L (Function.update (jetCurve 1 q t) 1 u 0, Function.update (jetCurve 1 q t) 1 u 1)) =
        fun u : Fin r → ℝ ↦ L (q t, u) := by
      funext u
      simp
    rw [hfun]
  have hdq : ∀ k : Fin r, deriv (fun τ ↦ q τ k) t = deriv q t k := fun k ↦
    (hasDerivAt_pi.mp (hq.differentiableAt one_ne_zero).hasDerivAt k).deriv
  rw [conformalForcingN_one_eq, conformalBell_one hσ hq, hpart1, hj0, hj1]
  simp_rw [partialCoord_one, hdq]
  change fderiv ℝ σ (q t) (Pi.single i 1) * L (q t, deriv q t) +
      -(∑ k : Fin r, fderiv ℝ σ (q t) (Pi.single k 1) * deriv q t k) *
        fderiv ℝ (fun u ↦ L (q t, u)) (deriv q t) (Pi.single i 1) =
    fderiv ℝ σ (q t) (Pi.single i 1) * L (q t, deriv q t) -
      ∑ k : Fin r, fderiv ℝ σ (q t) (Pi.single k 1) * deriv q t k *
        fderiv ℝ (fun u ↦ L (q t, u)) (deriv q t) (Pi.single i 1)
  simp only [← Finset.sum_mul]
  ring

/-- **Example 8.2**: for `n = 2`, the conformal
forcing operator expands as
`𝒜²_i[L] = φ_i L + ℬ_1 (∂L/∂q̇^i) - (ℬ_2 + 2 ℬ_1 d/dt)(∂L/∂q̈^i)`. -/
theorem conformalForcingN_two_eq {r : ℕ} (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin 3 → Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) :
    conformalForcingN 2 σ L q t i =
      partialCoord σ (q t) ![i] * L (jetCurve 2 q t) +
        conformalBell 1 σ q t * lagrangianPartialN L (jetCurve 2 q t) 1 i -
        (conformalBell 2 σ q t * lagrangianPartialN L (jetCurve 2 q t) 2 i +
          2 * conformalBell 1 σ q t *
            deriv (fun τ ↦ lagrangianPartialN L (jetCurve 2 q τ) 2 i) t) := by
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [conformalForcingN_def, hIcc2, Finset.sum_pair (by decide), Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- **Agreement of Example 8.2 with Proposition 5.1**: for a second-order Lagrangian
`L(q, v, a)`, `conformalForcingN 2` agrees identically with `conformalForcing2` from
`LowOrderLagrangian`. -/
theorem conformalForcingN_two_eq_conformalForcing2 {r : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ 1 L) (hσ : ContDiff ℝ 2 σ) (hq : ContDiff ℝ 2 q)
    (t : ℝ) (i : Fin r) :
    conformalForcingN 2 σ (fun j ↦ L (j 0, j 1, j 2)) q t i =
      conformalForcing2 σ L q t i := by
  let L' : (Fin 3 → Fin r → ℝ) → ℝ := fun j ↦ L (j 0, j 1, j 2)
  have hLd : Differentiable ℝ L' := by
    have hp : Differentiable ℝ (fun j : Fin 3 → Fin r → ℝ ↦ (j 0, j 1, j 2)) :=
      (differentiable_pi.mp differentiable_id 0).prodMk
        ((differentiable_pi.mp differentiable_id 1).prodMk
          (differentiable_pi.mp differentiable_id 2))
    exact (hL.differentiable one_ne_zero).comp hp
  have hj0 : jetCurve 2 q t 0 = q t := jetCurve_zero 2 q t
  have hj1 : jetCurve 2 q t 1 = deriv q t := congrFun iteratedDeriv_one t
  have hj2 : jetCurve 2 q t 2 = iteratedDeriv 2 q t := rfl
  have hpart1 :
      lagrangianPartialN L' (jetCurve 2 q t) 1 i =
        fderiv ℝ (fun u ↦ L (q t, u, iteratedDeriv 2 q t)) (deriv q t) (Pi.single i 1) := by
    rw [lagrangianPartialN_def, fderiv_slice_jet (hLd (jetCurve 2 q t)) 1 i, hj1]
    have hfun : (fun u : Fin r → ℝ ↦
        L' (Function.update (jetCurve 2 q t) 1 u)) =
        fun u : Fin r → ℝ ↦ L (q t, u, iteratedDeriv 2 q t) := by
      funext u
      simp [L']
    rw [hfun]
  have hpart2 :
      (fun τ ↦ lagrangianPartialN L' (jetCurve 2 q τ) 2 i) =
      fun τ ↦ fderiv ℝ (fun w ↦ L (q τ, deriv q τ, w)) (iteratedDeriv 2 q τ) (Pi.single i 1) := by
    funext τ
    rw [lagrangianPartialN_def, fderiv_slice_jet (hLd (jetCurve 2 q τ)) 2 i]
    have hfun : (fun w : Fin r → ℝ ↦
        L' (Function.update (jetCurve 2 q τ) 2 w)) =
        fun w : Fin r → ℝ ↦ L (q τ, deriv q τ, w) := by
      funext w
      simp [L', jetCurve, iteratedDeriv_one]
    rw [hfun]
    rfl
  have hdq1 : ∀ k : Fin r, deriv (fun τ ↦ q τ k) t = deriv q t k := fun k ↦
    (hasDerivAt_pi.mp ((hq.of_le one_le_two).differentiable one_ne_zero t).hasDerivAt k).deriv
  have hdq2 : ∀ k : Fin r, iteratedDeriv 2 (fun τ ↦ q τ k) t = iteratedDeriv 2 q t k := by
    intro k
    rw [show (2 : ℕ) = 1 + 1 from rfl]
    simp_rw [iteratedDeriv_succ, iteratedDeriv_zero]
    have hq' : Differentiable ℝ (deriv q) := by
      simpa [← iteratedDeriv_one] using
        (contDiff_iteratedDeriv (k := 1) (m := 1) hq).differentiable one_ne_zero
    have hfun : (deriv fun τ ↦ q τ k) = fun τ ↦ deriv q τ k := by
      funext τ
      exact (hasDerivAt_pi.mp
        ((hq.of_le one_le_two).differentiable one_ne_zero τ).hasDerivAt k).deriv
    rw [hfun]
    exact (hasDerivAt_pi.mp (hq' t).hasDerivAt k).deriv
  have hφ₂_eq : ∀ k l : Fin r,
      fderiv ℝ (fderiv ℝ σ) (q t) (coordVec k) (coordVec l) =
        fderiv ℝ (fun y ↦ fderiv ℝ σ y (coordVec l)) (q t) (coordVec k) := by
    intro k l
    have hfd : DifferentiableAt ℝ (fderiv ℝ σ) (q t) :=
      ((hσ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) (q t)
    have hc := (ContinuousLinearMap.apply ℝ ℝ (coordVec l)).hasFDerivAt.comp (q t)
      hfd.hasFDerivAt
    exact congrArg (fun L ↦ L (coordVec k)) hc.fderiv.symm
  rw [conformalForcingN_two_eq,
    conformalBell_one (hσ.of_le one_le_two).contDiffAt (hq.of_le one_le_two).contDiffAt,
    conformalBell_two hσ.contDiffAt hq.contDiffAt, hpart1, hpart2, congrFun hpart2 t,
    hj0, hj1, hj2]
  simp_rw [partialCoord_one, partialCoord_two, hdq1, hdq2]
  simp_rw [hφ₂_eq]
  let φ : Fin r → ℝ := fun k ↦ fderiv ℝ σ (q t) (Pi.single k 1)
  let φ₂ : Fin r → Fin r → ℝ := fun k l ↦
    fderiv ℝ (fun y ↦ fderiv ℝ σ y (Pi.single l 1)) (q t) (Pi.single k 1)
  change φ i * L (q t, deriv q t, iteratedDeriv 2 q t) +
      -(∑ k : Fin r, φ k * deriv q t k) *
        fderiv ℝ (fun u ↦ L (q t, u, iteratedDeriv 2 q t)) (deriv q t) (Pi.single i 1) -
      ((-(∑ k : Fin r, φ k * iteratedDeriv 2 q t k) +
          ∑ k : Fin r, ∑ l : Fin r, (φ k * φ l - φ₂ k l) * (deriv q t k * deriv q t l)) *
        fderiv ℝ (fun w ↦ L (q t, deriv q t, w)) (iteratedDeriv 2 q t) (Pi.single i 1) +
        2 * -(∑ k : Fin r, φ k * deriv q t k) *
          deriv (fun s ↦ fderiv ℝ (fun w ↦ L (q s, deriv q s, w))
            (iteratedDeriv 2 q s) (Pi.single i 1)) t) =
    φ i * L (q t, deriv q t, iteratedDeriv 2 q t) -
      (∑ k : Fin r, φ k * deriv q t k) *
        fderiv ℝ (fun u ↦ L (q t, u, iteratedDeriv 2 q t)) (deriv q t) (Pi.single i 1) +
      ((∑ k : Fin r, φ k * iteratedDeriv 2 q t k) +
        (∑ k : Fin r, ∑ l : Fin r, φ₂ k l * deriv q t k * deriv q t l) -
        (∑ k : Fin r, ∑ l : Fin r, φ k * φ l * deriv q t k * deriv q t l)) *
        fderiv ℝ (fun w ↦ L (q t, deriv q t, w)) (iteratedDeriv 2 q t) (Pi.single i 1) +
      2 * (∑ k : Fin r, φ k * deriv q t k) *
        deriv (fun s ↦ fderiv ℝ (fun w ↦ L (q s, deriv q s, w))
          (iteratedDeriv 2 q s) (Pi.single i 1)) t
  have hsum_alg :
      (-(∑ k : Fin r, φ k * iteratedDeriv 2 q t k) +
        ∑ k : Fin r, ∑ l : Fin r, (φ k * φ l - φ₂ k l) * (deriv q t k * deriv q t l)) =
      -((∑ k : Fin r, φ k * iteratedDeriv 2 q t k) +
        (∑ k : Fin r, ∑ l : Fin r, φ₂ k l * deriv q t k * deriv q t l) -
        (∑ k : Fin r, ∑ l : Fin r, φ k * φ l * deriv q t k * deriv q t l)) := by
    have hkl :
        (∑ k : Fin r, ∑ l : Fin r, (φ k * φ l - φ₂ k l) * (deriv q t k * deriv q t l)) =
        (∑ k : Fin r, ∑ l : Fin r, φ k * φ l * deriv q t k * deriv q t l) -
          ∑ k : Fin r, ∑ l : Fin r, φ₂ k l * deriv q t k * deriv q t l := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hkl]
    ring
  rw [hsum_alg]
  ring

/-- **Example 8.3**: for `n = 3`, the conformal forcing operator
expands as
`𝒜³_i[L] = φ_i L + ℬ_1 (∂L/∂q̇^i) - (ℬ_2 + 2 ℬ_1 d/dt)(∂L/∂q̈^i) +`
`(ℬ_3 + 3 ℬ_2 d/dt + 3 ℬ_1 d²/dt²)(∂L/∂q^i_{(3)})`. -/
theorem conformalForcingN_three_eq {r : ℕ} (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin 4 → Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) :
    conformalForcingN 3 σ L q t i =
      partialCoord σ (q t) ![i] * L (jetCurve 3 q t) +
        conformalBell 1 σ q t * lagrangianPartialN L (jetCurve 3 q t) 1 i -
        (conformalBell 2 σ q t * lagrangianPartialN L (jetCurve 3 q t) 2 i +
          2 * conformalBell 1 σ q t *
            deriv (fun τ ↦ lagrangianPartialN L (jetCurve 3 q τ) 2 i) t) +
        (conformalBell 3 σ q t * lagrangianPartialN L (jetCurve 3 q t) 3 i +
          3 * conformalBell 2 σ q t *
            deriv (fun τ ↦ lagrangianPartialN L (jetCurve 3 q τ) 3 i) t +
          3 * conformalBell 1 σ q t *
            iteratedDeriv 2 (fun τ ↦ lagrangianPartialN L (jetCurve 3 q τ) 3 i) t) := by
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [conformalForcingN_def, hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity check on a genuine 1-dimensional third-order system with linear conformal factor
`σ(q) = c * q 0` and quadratic jerk Lagrangian `L(j) = (1 / 2) * (j 3 0) ^ 2`: the hypotheses of
Proposition 8.1 (`locallyConformalEulerLagrangeN_iff 3`) are jointly satisfied. -/
theorem locallyConformalEulerLagrangeN_three_witness (c : ℝ) (q : ℝ → Fin 1 → ℝ)
    (hq : ContDiff ℝ 6 q) (t : ℝ) :
    eulerLagrangeN 3 (conformalLagrangianN (fun y : Fin 1 → ℝ ↦ c * y 0)
        (fun j : Fin 4 → Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (j 3 0) ^ 2)) q t 0 = 0 ↔
      eulerLagrangeN 3 (fun j : Fin 4 → Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (j 3 0) ^ 2) q t 0 =
        conformalForcingN 3 (fun y : Fin 1 → ℝ ↦ c * y 0)
          (fun j : Fin 4 → Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (j 3 0) ^ 2) q t 0 := by
  have hσ : ContDiff ℝ (max 1 3) (fun y : Fin 1 → ℝ ↦ c * y 0) :=
    contDiff_const.mul ((contDiff_pi.mp contDiff_id) 0)
  have hL : ContDiff ℝ 4 (fun j : Fin 4 → Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (j 3 0) ^ 2) :=
    contDiff_const.mul (((contDiff_pi.mp ((contDiff_pi.mp contDiff_id) 3)) 0).pow 2)
  exact locallyConformalEulerLagrangeN_iff 3 hL hσ hq t 0

end Examples

end Papers.arxiv_2411_17300
