module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akinori Nishino, Naomichi Hatano, "Exact
   time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of
   time-evolving resonant states", arXiv:2403.10251 (v1), https://arxiv.org/abs/2403.10251, DOI:
   https://doi.org/10.1088/1751-8121/ad4d31. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10251.DoubleQuantumDot
public import Papers.arxiv_2403_10251.Wavefunctions
public import Papers.arxiv_2403_10251.SchrodingerEq
public import Papers.arxiv_2403_10251.TwoElectronScatteringDefs
public import Papers.arxiv_2403_10251.TwoElectronScatteringSlater

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Interaction-Kernel Schrödinger Reduction for Two-Electron Scattering States

This module proves that adding `interactionKernelWavefunction dqd X` to the Slater determinant of
two one-electron Schrödinger solutions `ψ₁, ψ₂` automatically satisfies six of the seven
`IsTwoElectronSchrodingerSol` conditions (antisymmetry, two-lead chiral PDE, characteristic
invariance, lead matching across $x_1 = 0$ and $x_2 = 0$, mixed lead-dot PDE, and lead-dot
matching across $x = 0$) and reduces the double-occupancy ODE to the forced scalar ODE
$\mathrm{i}\partial_t X_\alpha(-t) - E_R^{(2)} X_\alpha(-t) =
U' f^{\mathrm{Slater}}_{\alpha\overline{\alpha}}(t)$.

## Main declarations

- `interactionKernelWavefunction_isAntisymmetric`: antisymmetry of the interaction kernel.
- `slater_add_interactionKernel_isSol`: general sufficiency criterion proving
  `IsTwoElectronSchrodingerSol dqd (twoElectronSlaterWavefunction ψ₁ ψ₂ +
  interactionKernelWavefunction dqd X)`.

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
  - Two-electron interaction kernel verification (Steps 3–7): Section 3.2, lines 1203–1246 and
    1441–1710.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

open DoubleQuantumDot (twoElectronSlaterWavefunction)

/-! ### Private algebraic, calculus, and step-limit helpers -/

private lemma one_div_I_eq_neg_I : (1 / Complex.I : ℂ) = -Complex.I := by
  rw [one_div, Complex.inv_I]

private lemma gamma_eq (dqd : DoubleQuantumDot) (α β : Fin 2) :
    dqd.gamma α β = (1 / 2 : ℂ) * ∑ m : Fin 2, star (dqd.v m α) * dqd.v m β := rfl

private lemma twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar := rfl

private lemma interactionKernelLead_eq
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    interactionKernelLead dqd X m₁ m₂ x₁ x₂ t =
      -Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
          dqd.couplingY (![m₁, m₂] (Q 1)) α s * X α (![x₁, x₂] (Q 1) - t) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
            ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
          heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0)) := rfl

private lemma interactionKernelLeadDot_eq
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ) (m α : Fin 2) (x t : ℝ) :
    interactionKernelLeadDot dqd X m α x t =
      -(∑ s : BranchSign, dqd.couplingY m α s * X α (x - t) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))) * heavisideHalf x := rfl

private lemma interactionKernelDoubleOcc_eq
    (X : Fin 2 → ℝ → ℂ) (α β : Fin 2) (t : ℝ) :
    interactionKernelDoubleOcc X α β t = if α = β then 0 else X α (-t) := rfl

private lemma sum_star_v_mul_sum_v (dqd : DoubleQuantumDot) (e : Fin 2 → ℂ) (α : Fin 2) :
    (∑ m : Fin 2, star (dqd.v m α) * (∑ β : Fin 2, dqd.v m β * e β)) =
      2 * dqd.gamma α α * e α + 2 * dqd.gamma α (otherDot α) * e (otherDot α) := by
  simp only [gamma_eq, sum_fin2]
  fin_cases α <;> simp <;> ring

private lemma sum_doubleOcc_gammaBar (dqd : DoubleQuantumDot) (α : Fin 2) :
    (∑ m : Fin 2, (star (dqd.v m α) * dqd.v m α +
      star (dqd.v m (otherDot α)) * dqd.v m (otherDot α))) =
      4 * (dqd.gammaBar : ℂ) := by
  rw [dqd.gammaBar_eq_alpha α]
  simp only [gamma_eq, sum_fin2]
  fin_cases α <;> simp <;> ring

private lemma heavisideHalf_add_of_mul_pos {x a : ℝ} (hxa : 0 < x * (x + a)) :
    heavisideHalf (x + a) = heavisideHalf x := by
  rcases mul_pos_iff.mp hxa with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [heavisideHalf_pos h2, heavisideHalf_pos h1]
  · rw [heavisideHalf_neg h2, heavisideHalf_neg h1]

private lemma eventuallyEq_heavisideHalf_of_ne {z : ℝ} (hz : z ≠ 0) :
    heavisideHalf =ᶠ[nhds z] fun _ ↦ heavisideHalf z := by
  rcases lt_or_gt_of_ne hz with h | h
  · exact (eventuallyEq_heavisideHalf_of_neg h).mono fun _ hy ↦ by
      rw [hy, heavisideHalf_neg h]
  · exact (eventuallyEq_heavisideHalf_of_pos h).mono fun _ hy ↦ by
      rw [hy, heavisideHalf_pos h]

private lemma continuous_of_smooth_neg {X X₀ : ℝ → ℂ}
    (hzero : ∀ τ, 0 ≤ τ → X τ = 0)
    (hsmooth : (∀ τ < 0, X τ = X₀ τ) ∧ Differentiable ℝ X₀ ∧ X₀ 0 = 0) :
    Continuous X := by
  rw [continuous_iff_continuousAt]
  intro τ
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · exact (hsmooth.2.1 τ).continuousAt.congr
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hneg) fun s hs ↦ (hsmooth.1 s hs).symm)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hleft : Filter.Tendsto X (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
      have hlim := (hsmooth.2.1.continuous.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 0))
      rw [hsmooth.2.2] at hlim
      exact hlim.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun s hs ↦ (hsmooth.1 s hs).symm)
    rw [Metric.tendsto_nhdsWithin_nhds] at hleft
    obtain ⟨δ, hδ, hlt⟩ := hleft ε hε
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    rw [hzero 0 le_rfl]
    rcases lt_or_ge s 0 with hsneg | hsnonneg
    · exact hlt hsneg hs
    · simp [hzero s hsnonneg, hε]
  · exact continuousAt_const.congr
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hpos) fun s hs ↦ (hzero s hs.le).symm)

private lemma differentiableAt_of_smooth_neg {X X₀ : ℝ → ℂ}
    (hzero : ∀ τ, 0 ≤ τ → X τ = 0)
    (hsmooth : (∀ τ < 0, X τ = X₀ τ) ∧ Differentiable ℝ X₀ ∧ X₀ 0 = 0)
    {τ : ℝ} (hτ : τ ≠ 0) :
    DifferentiableAt ℝ X τ := by
  rcases lt_or_gt_of_ne hτ with hneg | hpos
  · exact (hsmooth.2.1 τ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hneg) fun s hs ↦ hsmooth.1 s hs)
  · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hpos) fun s hs ↦ hzero s hs.le)

/-! ### Kernel antisymmetry, PDEs, and matching conditions -/

/-- Fermionic antisymmetry of `interactionKernelWavefunction dqd X` when $X_{\overline{\alpha}} =
-X_\alpha$. -/
theorem interactionKernelWavefunction_isAntisymmetric
    (dqd : DoubleQuantumDot) {X : Fin 2 → ℝ → ℂ}
    (hX_anti : ∀ α τ, X (otherDot α) τ = -X α τ) :
    (interactionKernelWavefunction dqd X).IsAntisymmetric := by
  refine ⟨fun m₁ m₂ x₁ x₂ t ↦ ?_, fun α β t ↦ ?_⟩
  · simp only [interactionKernelWavefunction_lead, interactionKernelLead_eq]
    rw [← mul_neg]
    congr 1
    have hcomm :
        ∀ (f : Equiv.Perm (Fin 2) → Fin 2 → BranchSign → ℂ),
          (∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign, f Q α s) =
            ∑ s : BranchSign, ∑ α : Fin 2, ∑ Q : Equiv.Perm (Fin 2), f Q α s := by
      intro f
      calc
        (∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign, f Q α s)
          = ∑ Q : Equiv.Perm (Fin 2), ∑ s : BranchSign, ∑ α : Fin 2, f Q α s :=
              Finset.sum_congr rfl fun Q _ ↦ Finset.sum_comm
        _ = ∑ s : BranchSign, ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, f Q α s := Finset.sum_comm
        _ = ∑ s : BranchSign, ∑ α : Fin 2, ∑ Q : Equiv.Perm (Fin 2), f Q α s :=
              Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    rw [hcomm, hcomm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have ha := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.v (![m₁, m₂] i) α * dqd.couplingY (![m₁, m₂] j) α s * X α (![x₁, x₂] j - t) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
          ((![x₁, x₂] j : ℂ) - ![x₁, x₂] i)) *
        heavisideHalf (![x₁, x₂] j - ![x₁, x₂] i) * heavisideHalf (![x₁, x₂] i))
    have hb := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.v (![m₂, m₁] i) α * dqd.couplingY (![m₂, m₁] j) α s * X α (![x₂, x₁] j - t) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
          ((![x₂, x₁] j : ℂ) - ![x₂, x₁] i)) *
        heavisideHalf (![x₂, x₁] j - ![x₂, x₁] i) * heavisideHalf (![x₂, x₁] i))
    have ha' : ∀ (a : Fin 2 → Fin 2) (u : Fin 2 → ℝ),
        (∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) * dqd.v (a (Q 0)) α *
          dqd.couplingY (a (Q 1)) α s * X α (u (Q 1) - t) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((u (Q 1) : ℂ) - u (Q 0))) *
          heavisideHalf (u (Q 1) - u (Q 0)) * heavisideHalf (u (Q 0))) =
        ∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) * (dqd.v (a (Q 0)) α *
          dqd.couplingY (a (Q 1)) α s * X α (u (Q 1) - t) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((u (Q 1) : ℂ) - u (Q 0))) *
          heavisideHalf (u (Q 1) - u (Q 0)) * heavisideHalf (u (Q 0))) := by
      intro a u
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      ring
    rw [ha' ![m₁, m₂] ![x₁, x₂], ha' ![m₂, m₁] ![x₂, x₁], ha, hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [interactionKernelWavefunction_doubleOcc, interactionKernelDoubleOcc_eq]
    rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
    · simp
    · simpa [otherDot_one] using hX_anti 1 (-t)
    · simpa [otherDot_zero] using hX_anti 0 (-t)
    · simp

private lemma hasDerivAt_sub_const_arg {f : ℝ → ℂ} {df : ℂ} {x c : ℝ}
    (hf : HasDerivAt f df (x - c)) :
    HasDerivAt (fun y : ℝ ↦ f (y - c)) df x := by
  convert hf.scomp x ((hasDerivAt_id x).sub_const c) using 1
  · rfl
  · exact (one_smul ℝ df).symm

private lemma hasDerivAt_const_sub_arg {f : ℝ → ℂ} {df : ℂ} {c x : ℝ}
    (hf : HasDerivAt f df (c - x)) :
    HasDerivAt (fun y : ℝ ↦ f (c - y)) (-df) x := by
  convert hf.scomp x ((hasDerivAt_id x).const_sub c) using 1
  · rfl
  · exact (neg_one_smul ℝ df).symm

private lemma continuousAt_sum_fin2 {f : Fin 2 → ℝ → ℂ} {x : ℝ}
    (hf : ∀ α, ContinuousAt (f α) x) :
    ContinuousAt (fun y ↦ ∑ α : Fin 2, f α y) x := by
  have heq : (fun y ↦ ∑ α : Fin 2, f α y) = fun y ↦ f 0 y + f 1 y :=
    funext fun y ↦ sum_fin2 fun α ↦ f α y
  rw [heq]
  exact (hf 0).add (hf 1)

private lemma continuousAt_sum_branchSign {f : BranchSign → ℝ → ℂ} {x : ℝ}
    (hf : ∀ s, ContinuousAt (f s) x) :
    ContinuousAt (fun y ↦ ∑ s : BranchSign, f s y) x := by
  have heq : (fun y ↦ ∑ s : BranchSign, f s y) = fun y ↦ f .pos y + f .neg y :=
    funext fun y ↦ sum_branchSign fun s ↦ f s y
  rw [heq]
  exact (hf .pos).add (hf .neg)

private lemma kernel_lead_term_hasDerivAt
    (c lam : ℂ) {X X₀ : ℝ → ℂ}
    (hzero : ∀ τ, 0 ≤ τ → X τ = 0)
    (hsmooth : (∀ τ < 0, X τ = X₀ τ) ∧ Differentiable ℝ X₀ ∧ X₀ 0 = 0)
    {u v t : ℝ} (hv0 : v ≠ 0) (hut : u ≠ t) (huv : u ≠ v) :
    ∃ du dv dt : ℂ,
      HasDerivAt (fun (y : ℝ) ↦ c * X (y - t) * Complex.exp (lam * ((y : ℂ) - v)) *
        heavisideHalf (y - v) * heavisideHalf v) du u ∧
      HasDerivAt (fun (y : ℝ) ↦ c * X (u - t) * Complex.exp (lam * ((u : ℂ) - y)) *
        heavisideHalf (u - y) * heavisideHalf y) dv v ∧
      HasDerivAt (fun (τ : ℝ) ↦ c * X (u - τ) * Complex.exp (lam * ((u : ℂ) - v)) *
        heavisideHalf (u - v) * heavisideHalf v) dt t ∧
      Complex.I * dt = (1 / Complex.I) * (du + dv) := by
  have hdX : DifferentiableAt ℝ X (u - t) :=
    differentiableAt_of_smooth_neg hzero hsmooth (sub_ne_zero.mpr hut)
  have hXc := hdX.hasDerivAt
  set dX : ℂ := deriv X (u - t)
  set E0 : ℂ := Complex.exp (lam * ((u : ℂ) - v))
  set Xv : ℂ := X (u - t)
  set H1 : ℂ := (heavisideHalf (u - v) : ℂ)
  set H0 : ℂ := (heavisideHalf v : ℂ)
  have hHu : (fun y : ℝ ↦ (heavisideHalf (y - v) : ℂ)) =ᶠ[nhds u] fun _ ↦ H1 := by
    have hev := (continuous_sub_right v).continuousAt.eventually
      (eventuallyEq_heavisideHalf_of_ne (sub_ne_zero.mpr huv))
    exact hev.mono fun y hy ↦ congrArg Complex.ofReal hy
  have hHv : (fun y : ℝ ↦ (heavisideHalf (u - y) : ℂ) * heavisideHalf y) =ᶠ[nhds v]
      fun _ ↦ H1 * H0 := by
    have hev1 := (continuous_sub_left u).continuousAt.eventually
      (eventuallyEq_heavisideHalf_of_ne (sub_ne_zero.mpr huv))
    have hev2 := eventuallyEq_heavisideHalf_of_ne hv0
    filter_upwards [hev1, hev2] with y hy1 hy2
    exact congrArg₂ (· * ·) (congrArg Complex.ofReal hy1) (congrArg Complex.ofReal hy2)
  have hX_u : HasDerivAt (fun y : ℝ ↦ X (y - t)) dX u := hasDerivAt_sub_const_arg hXc
  have hE_u : HasDerivAt (fun y : ℝ ↦ Complex.exp (lam * ((y : ℂ) - v))) (lam * E0) u :=
    hasDerivAt_cexp_chiral_x lam u v
  have hdu : HasDerivAt
      (fun y : ℝ ↦ c * X (y - t) * Complex.exp (lam * ((y : ℂ) - v)) *
        heavisideHalf (y - v) * heavisideHalf v)
      ((c * dX * E0 + c * Xv * (lam * E0)) * H1 * H0) u := by
    have hprod := ((hX_u.const_mul c).mul hE_u).mul_const (H1 * H0)
    have hprod' : HasDerivAt
        (fun y : ℝ ↦ (c * X (y - t) * Complex.exp (lam * ((y : ℂ) - v))) * (H1 * H0))
        ((c * dX * E0 + c * Xv * (lam * E0)) * H1 * H0) u := by
      convert hprod using 1
      ring
    refine hprod'.congr_of_eventuallyEq ?_
    filter_upwards [hHu] with y hy
    calc
      c * X (y - t) * Complex.exp (lam * ((y : ℂ) - v)) * heavisideHalf (y - v) *
          heavisideHalf v
        = (c * X (y - t) * Complex.exp (lam * ((y : ℂ) - v))) *
            ((heavisideHalf (y - v) : ℂ) * H0) := by ring
      _ = (c * X (y - t) * Complex.exp (lam * ((y : ℂ) - v))) * (H1 * H0) := by rw [hy]
  have hE_v : HasDerivAt (fun y : ℝ ↦ Complex.exp (lam * ((u : ℂ) - y))) (-lam * E0) v :=
    hasDerivAt_cexp_chiral_t lam u v
  have hdv : HasDerivAt
      (fun y : ℝ ↦ c * X (u - t) * Complex.exp (lam * ((u : ℂ) - y)) *
        heavisideHalf (u - y) * heavisideHalf y)
      (c * Xv * (-lam * E0) * H1 * H0) v := by
    have hbase := (hE_v.const_mul (c * Xv)).mul_const (H1 * H0)
    have hbase' : HasDerivAt
        (fun y : ℝ ↦ c * Xv * Complex.exp (lam * ((u : ℂ) - y)) * (H1 * H0))
        (c * Xv * (-lam * E0) * H1 * H0) v := by
      convert hbase using 1
      ring
    refine hbase'.congr_of_eventuallyEq ?_
    filter_upwards [hHv] with y hy
    calc
      c * X (u - t) * Complex.exp (lam * ((u : ℂ) - y)) * heavisideHalf (u - y) *
          heavisideHalf y
        = c * Xv * Complex.exp (lam * ((u : ℂ) - y)) *
            ((heavisideHalf (u - y) : ℂ) * heavisideHalf y) := by ring
      _ = c * Xv * Complex.exp (lam * ((u : ℂ) - y)) * (H1 * H0) := by rw [hy]
  have hX_t : HasDerivAt (fun τ : ℝ ↦ X (u - τ)) (-dX) t := hasDerivAt_const_sub_arg hXc
  have hdt : HasDerivAt
      (fun τ : ℝ ↦ c * X (u - τ) * Complex.exp (lam * ((u : ℂ) - v)) *
        heavisideHalf (u - v) * heavisideHalf v)
      (c * (-dX) * E0 * H1 * H0) t :=
    (((hX_t.const_mul c).mul_const E0).mul_const H1).mul_const H0
  refine ⟨_, _, _, hdu, hdv, hdt, ?_⟩
  rw [one_div_I_eq_neg_I]
  ring

private lemma interactionKernelLead_eq_sub
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    interactionKernelLead dqd X m₁ m₂ x₁ x₂ t =
      -Complex.I *
        ((∑ α : Fin 2, ∑ s : BranchSign,
            dqd.v m₁ α * dqd.couplingY m₂ α s * X α (x₂ - t) *
              Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((x₂ : ℂ) - x₁)) *
              heavisideHalf (x₂ - x₁) * heavisideHalf x₁) -
          ∑ α : Fin 2, ∑ s : BranchSign,
            dqd.v m₂ α * dqd.couplingY m₁ α s * X α (x₁ - t) *
              Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((x₁ : ℂ) - x₂)) *
              heavisideHalf (x₁ - x₂) * heavisideHalf x₂) := by
  rw [interactionKernelLead_eq]
  congr 1
  have hre :
      (∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
          dqd.couplingY (![m₁, m₂] (Q 1)) α s * X α (![x₁, x₂] (Q 1) - t) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
            ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
          heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0))) =
      ∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) *
        ∑ α : Fin 2, ∑ s : BranchSign,
          dqd.v (![m₁, m₂] (Q 0)) α * dqd.couplingY (![m₁, m₂] (Q 1)) α s *
            X α (![x₁, x₂] (Q 1) - t) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
              ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
            heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
            heavisideHalf (![x₁, x₂] (Q 0)) := by
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hre, sum_perm_fin2 (fun i j : Fin 2 ↦ ∑ α : Fin 2, ∑ s : BranchSign,
    dqd.v (![m₁, m₂] i) α * dqd.couplingY (![m₁, m₂] j) α s * X α (![x₁, x₂] j - t) *
      Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((![x₁, x₂] j : ℂ) - ![x₁, x₂] i)) *
      heavisideHalf (![x₁, x₂] j - ![x₁, x₂] i) * heavisideHalf (![x₁, x₂] i))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma kernel_lead_pde
    (dqd : DoubleQuantumDot) {X X₀ : Fin 2 → ℝ → ℂ}
    (hX_zero : ∀ α τ, 0 ≤ τ → X α τ = 0)
    (hX_smooth : ∀ α, (∀ τ < 0, X α τ = X₀ α τ) ∧ Differentiable ℝ (X₀ α) ∧ X₀ α 0 = 0)
    {m₁ m₂ : Fin 2} {x₁ x₂ t : ℝ}
    (hx10 : x₁ ≠ 0) (hx20 : x₂ ≠ 0) (hx12 : x₁ ≠ x₂) (hx1t : x₁ ≠ t) (hx2t : x₂ ≠ t) :
    ∃ gx₁ gx₂ gt : ℂ,
      HasDerivAt (fun y₁ ↦ interactionKernelLead dqd X m₁ m₂ y₁ x₂ t) gx₁ x₁ ∧
      HasDerivAt (fun y₂ ↦ interactionKernelLead dqd X m₁ m₂ x₁ y₂ t) gx₂ x₂ ∧
      HasDerivAt (fun τ ↦ interactionKernelLead dqd X m₁ m₂ x₁ x₂ τ) gt t ∧
      Complex.I * gt = (1 / Complex.I) * (gx₁ + gx₂) := by
  have hA : ∀ (α : Fin 2) (s : BranchSign),
      ∃ dx₁ dx₂ dt : ℂ,
        HasDerivAt (fun y₁ : ℝ ↦ dqd.v m₁ α * dqd.couplingY m₂ α s * X α (x₂ - t) *
          Complex.exp ((-Complex.I * dqd.oneBodyResEnergy s) * ((x₂ : ℂ) - y₁)) *
          heavisideHalf (x₂ - y₁) * heavisideHalf y₁) dx₁ x₁ ∧
        HasDerivAt (fun y₂ : ℝ ↦ dqd.v m₁ α * dqd.couplingY m₂ α s * X α (y₂ - t) *
          Complex.exp ((-Complex.I * dqd.oneBodyResEnergy s) * ((y₂ : ℂ) - x₁)) *
          heavisideHalf (y₂ - x₁) * heavisideHalf x₁) dx₂ x₂ ∧
        HasDerivAt (fun τ : ℝ ↦ dqd.v m₁ α * dqd.couplingY m₂ α s * X α (x₂ - τ) *
          Complex.exp ((-Complex.I * dqd.oneBodyResEnergy s) * ((x₂ : ℂ) - x₁)) *
          heavisideHalf (x₂ - x₁) * heavisideHalf x₁) dt t ∧
        Complex.I * dt = (1 / Complex.I) * (dx₁ + dx₂) := fun α s ↦ by
    obtain ⟨du, dv, dt, hdu, hdv, hdt, hpde⟩ :=
      kernel_lead_term_hasDerivAt (dqd.v m₁ α * dqd.couplingY m₂ α s)
        (-Complex.I * dqd.oneBodyResEnergy s) (hX_zero α) (hX_smooth α) hx10 hx2t hx12.symm
    exact ⟨dv, du, dt, hdv, hdu, hdt, by linear_combination hpde⟩
  have hB : ∀ (α : Fin 2) (s : BranchSign),
      ∃ dx₁ dx₂ dt : ℂ,
        HasDerivAt (fun y₁ : ℝ ↦ dqd.v m₂ α * dqd.couplingY m₁ α s * X α (y₁ - t) *
          Complex.exp ((-Complex.I * dqd.oneBodyResEnergy s) * ((y₁ : ℂ) - x₂)) *
          heavisideHalf (y₁ - x₂) * heavisideHalf x₂) dx₁ x₁ ∧
        HasDerivAt (fun y₂ : ℝ ↦ dqd.v m₂ α * dqd.couplingY m₁ α s * X α (x₁ - t) *
          Complex.exp ((-Complex.I * dqd.oneBodyResEnergy s) * ((x₁ : ℂ) - y₂)) *
          heavisideHalf (x₁ - y₂) * heavisideHalf y₂) dx₂ x₂ ∧
        HasDerivAt (fun τ : ℝ ↦ dqd.v m₂ α * dqd.couplingY m₁ α s * X α (x₁ - τ) *
          Complex.exp ((-Complex.I * dqd.oneBodyResEnergy s) * ((x₁ : ℂ) - x₂)) *
          heavisideHalf (x₁ - x₂) * heavisideHalf x₂) dt t ∧
        Complex.I * dt = (1 / Complex.I) * (dx₁ + dx₂) := fun α s ↦
    kernel_lead_term_hasDerivAt (dqd.v m₂ α * dqd.couplingY m₁ α s)
      (-Complex.I * dqd.oneBodyResEnergy s) (hX_zero α) (hX_smooth α) hx20 hx1t hx12
  choose ax₁ ax₂ at_ hax₁ hax₂ hat hpdeA using hA
  choose bx₁ bx₂ bt_ hbx₁ hbx₂ hbt hpdeB using hB
  refine ⟨-Complex.I * ((∑ α : Fin 2, ∑ s : BranchSign, ax₁ α s) -
      ∑ α : Fin 2, ∑ s : BranchSign, bx₁ α s),
    -Complex.I * ((∑ α : Fin 2, ∑ s : BranchSign, ax₂ α s) -
      ∑ α : Fin 2, ∑ s : BranchSign, bx₂ α s),
    -Complex.I * ((∑ α : Fin 2, ∑ s : BranchSign, at_ α s) -
      ∑ α : Fin 2, ∑ s : BranchSign, bt_ α s), ?_, ?_, ?_, ?_⟩
  · have h1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun α _ ↦
      HasDerivAt.fun_sum (u := (Finset.univ : Finset BranchSign)) fun s _ ↦ hax₁ α s
    have h2 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun α _ ↦
      HasDerivAt.fun_sum (u := (Finset.univ : Finset BranchSign)) fun s _ ↦ hbx₁ α s
    exact ((h1.fun_sub h2).const_mul (-Complex.I)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y₁ ↦ interactionKernelLead_eq_sub dqd X m₁ m₂ y₁ x₂ t))
  · have h1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun α _ ↦
      HasDerivAt.fun_sum (u := (Finset.univ : Finset BranchSign)) fun s _ ↦ hax₂ α s
    have h2 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun α _ ↦
      HasDerivAt.fun_sum (u := (Finset.univ : Finset BranchSign)) fun s _ ↦ hbx₂ α s
    exact ((h1.fun_sub h2).const_mul (-Complex.I)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y₂ ↦ interactionKernelLead_eq_sub dqd X m₁ m₂ x₁ y₂ t))
  · have h1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun α _ ↦
      HasDerivAt.fun_sum (u := (Finset.univ : Finset BranchSign)) fun s _ ↦ hat α s
    have h2 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun α _ ↦
      HasDerivAt.fun_sum (u := (Finset.univ : Finset BranchSign)) fun s _ ↦ hbt α s
    exact ((h1.fun_sub h2).const_mul (-Complex.I)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun τ ↦ interactionKernelLead_eq_sub dqd X m₁ m₂ x₁ x₂ τ))
  · have hsumA : Complex.I * ∑ α : Fin 2, ∑ s : BranchSign, at_ α s =
        (1 / Complex.I) * ∑ α : Fin 2, ∑ s : BranchSign, (ax₁ α s + ax₂ α s) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦ hpdeA α s
    have hsumB : Complex.I * ∑ α : Fin 2, ∑ s : BranchSign, bt_ α s =
        (1 / Complex.I) * ∑ α : Fin 2, ∑ s : BranchSign, (bx₁ α s + bx₂ α s) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦ hpdeB α s
    simp_rw [Finset.sum_add_distrib] at hsumA hsumB
    linear_combination -Complex.I * hsumA + Complex.I * hsumB

private lemma kernel_lead_at_zero_second
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ) (m₁ m₂ : Fin 2) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    interactionKernelLead dqd X m₁ m₂ x 0 t =
      if 0 < x then
        -(1 / 2 : ℂ) * Complex.I * ∑ α : Fin 2,
          dqd.v m₂ α * interactionKernelLeadDot dqd X m₁ α x t
      else 0 := by
  rw [interactionKernelLead_eq_sub]
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · simp [not_lt.mpr hxneg.le, heavisideHalf_neg hxneg]
  · have hnx : -x < 0 := neg_lt_zero.mpr hxpos
    simp only [hxpos, ↓reduceIte, Complex.ofReal_zero, zero_sub, sub_zero, heavisideHalf_neg hnx,
      heavisideHalf_pos hxpos, heavisideHalf_zero, interactionKernelLeadDot_eq,
      sum_fin2, sum_branchSign]
    push_cast
    ring

private lemma kernel_lead_matching_second
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ)
    {x : ℝ} (hx : x ≠ 0) (t : ℝ) (m₁ m₂ : Fin 2) :
    ∃ g2Plus g2Minus : ℂ,
      Filter.Tendsto (fun y ↦ interactionKernelLead dqd X m₁ m₂ x y t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds g2Plus) ∧
      Filter.Tendsto (fun y ↦ interactionKernelLead dqd X m₁ m₂ x y t)
        (nhdsWithin 0 (Set.Iio 0)) (nhds g2Minus) ∧
      g2Plus - g2Minus +
        Complex.I * ∑ α : Fin 2, dqd.v m₂ α * interactionKernelLeadDot dqd X m₁ α x t = 0 ∧
      interactionKernelLead dqd X m₁ m₂ x 0 t = (1 / 2 : ℂ) * (g2Plus + g2Minus) := by
  have hminus : Filter.Tendsto (fun y ↦ interactionKernelLead dqd X m₁ m₂ x y t)
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    refine tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
    have hyneg : y < 0 := hy
    rw [interactionKernelLead_eq_sub]
    rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · simp [heavisideHalf_neg hxneg, heavisideHalf_neg hyneg]
    · have hyx : y - x < 0 := by linarith
      simp [heavisideHalf_neg hyx, heavisideHalf_neg hyneg]
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · refine ⟨0, 0, ?_, hminus, ?_, ?_⟩
    · refine tendsto_const_nhds.congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
      have hypos : 0 < y := hy
      have hxy : x - y < 0 := by linarith
      rw [interactionKernelLead_eq_sub]
      simp [heavisideHalf_neg hxneg, heavisideHalf_neg hxy]
    · simp [interactionKernelLeadDot_eq, heavisideHalf_neg hxneg]
    · rw [kernel_lead_at_zero_second dqd X m₁ m₂ hx t]
      simp [not_lt.mpr hxneg.le]
  · set gP : ℂ := -Complex.I * ∑ α : Fin 2,
      dqd.v m₂ α * interactionKernelLeadDot dqd X m₁ α x t
    refine ⟨gP, 0, ?_, hminus, ?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℝ ↦ Complex.I * ∑ α : Fin 2, ∑ s : BranchSign,
          dqd.v m₂ α * dqd.couplingY m₁ α s * X α (x - t) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((x : ℂ) - y))) 0 := by
        refine continuousAt_const.mul (continuousAt_sum_fin2 fun α ↦
          continuousAt_sum_branchSign fun s ↦ continuousAt_const.mul ?_)
        exact Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (continuousAt_const.sub Complex.continuous_ofReal.continuousAt))
      have hlim : Filter.Tendsto (fun y : ℝ ↦ Complex.I * ∑ α : Fin 2, ∑ s : BranchSign,
            dqd.v m₂ α * dqd.couplingY m₁ α s * X α (x - t) *
              Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((x : ℂ) - y)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds gP) := by
        have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        convert h0 using 2
        simp only [gP, interactionKernelLeadDot_eq, heavisideHalf_pos hxpos, Complex.ofReal_one,
          mul_one, Complex.ofReal_zero, sub_zero, sum_fin2, sum_branchSign]
        ring
      exact hlim.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hxpos) fun y hy ↦ by
        rw [interactionKernelLead_eq_sub]
        have hyx : y - x < 0 := sub_neg.mpr hy.2
        have hxy : 0 < x - y := sub_pos.mpr hy.2
        simp only [heavisideHalf_neg hyx, heavisideHalf_pos hxy, heavisideHalf_pos hy.1,
          Complex.ofReal_zero, Complex.ofReal_one, sum_fin2, sum_branchSign]
        ring)
    · simp [gP]
    · rw [kernel_lead_at_zero_second dqd X m₁ m₂ hx t]
      simp [hxpos, gP]
      ring

private lemma kernel_leadDot_pde
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) {X X₀ : Fin 2 → ℝ → ℂ}
    (hX_anti : ∀ α τ, X (otherDot α) τ = -X α τ)
    (hX_zero : ∀ α τ, 0 ≤ τ → X α τ = 0)
    (hX_smooth : ∀ α, (∀ τ < 0, X α τ = X₀ α τ) ∧ Differentiable ℝ (X₀ α) ∧ X₀ α 0 = 0)
    {x t : ℝ} (hx0 : x ≠ 0) (hxt : x ≠ t) (m α : Fin 2) :
    ∃ ex et : ℂ,
      HasDerivAt (fun y ↦ interactionKernelLeadDot dqd X m α y t) ex x ∧
      HasDerivAt (fun τ ↦ interactionKernelLeadDot dqd X m α x τ) et t ∧
      Complex.I * et =
        (1 / Complex.I) * ex +
          (dqd.epsD α : ℂ) * interactionKernelLeadDot dqd X m α x t +
          (∑ n : Fin 2, star (dqd.v n α) * interactionKernelLead dqd X m n x 0 t) +
          dqd.vPrimeDot α * interactionKernelLeadDot dqd X m (otherDot α) x t := by
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · have hy_ev : (fun y ↦ interactionKernelLeadDot dqd X m α y t) =ᶠ[nhds x] fun _ ↦ 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hxneg] with y hy
      simp [interactionKernelLeadDot_eq, heavisideHalf_neg hy]
    have ht_ev : (fun τ ↦ interactionKernelLeadDot dqd X m α x τ) =ᶠ[nhds t] fun _ ↦ 0 := by
      filter_upwards with τ
      simp [interactionKernelLeadDot_eq, heavisideHalf_neg hxneg]
    refine ⟨0, 0, (hasDerivAt_const x 0).congr_of_eventuallyEq hy_ev,
      (hasDerivAt_const t 0).congr_of_eventuallyEq ht_ev, ?_⟩
    have hl0 : ∀ n : Fin 2, interactionKernelLead dqd X m n x 0 t = 0 := fun n ↦ by
      rw [kernel_lead_at_zero_second dqd X m n hx0 t]
      simp [not_lt.mpr hxneg.le]
    simp [hl0, interactionKernelLeadDot_eq, heavisideHalf_neg hxneg]
  · have hdX : DifferentiableAt ℝ (X α) (x - t) :=
      differentiableAt_of_smooth_neg (hX_zero α) (hX_smooth α) (sub_ne_zero.mpr hxt)
    have hXc := hdX.hasDerivAt
    set dX : ℂ := deriv (X α) (x - t)
    set E : BranchSign → ℂ := fun s ↦ Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))
    have hX_y : HasDerivAt (fun y : ℝ ↦ X α (y - t)) dX x := hasDerivAt_sub_const_arg hXc
    have hX_t : HasDerivAt (fun τ : ℝ ↦ X α (x - τ)) (-dX) t := hasDerivAt_const_sub_arg hXc
    have hE_y : ∀ s : BranchSign,
        HasDerivAt (fun y : ℝ ↦ Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (y : ℂ)))
          ((-Complex.I * dqd.oneBodyResEnergy s) * E s) x := fun s ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ (-Complex.I * dqd.oneBodyResEnergy s) * w)
          (-Complex.I * dqd.oneBodyResEnergy s) x := by
        simpa using (hasDerivAt_id (x : ℂ)).const_mul (-Complex.I * dqd.oneBodyResEnergy s)
      simpa [E, mul_comm] using hlin.cexp.comp_ofReal
    have hy_deriv : HasDerivAt (fun y : ℝ ↦ interactionKernelLeadDot dqd X m α y t)
        (-(∑ s : BranchSign, dqd.couplingY m α s *
          (dX * E s + X α (x - t) * ((-Complex.I * dqd.oneBodyResEnergy s) * E s)))) x := by
      have hsum : HasDerivAt (fun y : ℝ ↦
          -(∑ s : BranchSign, dqd.couplingY m α s * X α (y - t) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (y : ℂ))))
          (-(∑ s : BranchSign, dqd.couplingY m α s *
            (dX * E s + X α (x - t) * ((-Complex.I * dqd.oneBodyResEnergy s) * E s)))) x := by
        refine (HasDerivAt.fun_sum (u := (Finset.univ : Finset BranchSign)) fun s _ ↦ ?_).neg
        have hmul := (hX_y.const_mul (dqd.couplingY m α s)).mul (hE_y s)
        have hmul' : HasDerivAt
            (fun y : ℝ ↦ (dqd.couplingY m α s * X α (y - t)) *
              Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (y : ℂ)))
            (dqd.couplingY m α s *
              (dX * E s + X α (x - t) * ((-Complex.I * dqd.oneBodyResEnergy s) * E s))) x := by
          convert hmul using 1
          ring
        exact hmul'.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by ring))
      refine hsum.congr_of_eventuallyEq ?_
      filter_upwards [eventuallyEq_heavisideHalf_of_pos hxpos] with y hy
      simp [interactionKernelLeadDot_eq, hy]
    have ht_deriv : HasDerivAt (fun τ : ℝ ↦ interactionKernelLeadDot dqd X m α x τ)
        (-(∑ s : BranchSign, dqd.couplingY m α s * (-dX) * E s) * heavisideHalf x) t := by
      refine (HasDerivAt.fun_sum (u := (Finset.univ : Finset BranchSign))
        fun s _ ↦ ?_).neg.mul_const (heavisideHalf x : ℂ)
      exact (hX_t.const_mul (dqd.couplingY m α s)).mul_const (E s)
    refine ⟨_, _, hy_deriv, ht_deriv, ?_⟩
    have hlead0 : ∀ n : Fin 2, interactionKernelLead dqd X m n x 0 t =
        -(1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2,
          dqd.v n β * interactionKernelLeadDot dqd X m β x t := fun n ↦ by
      rw [kernel_lead_at_zero_second dqd X m n hx0 t]
      simp [hxpos]
    have hsum_lead :
        (∑ n : Fin 2, star (dqd.v n α) * interactionKernelLead dqd X m n x 0 t) =
          -Complex.I * dqd.gamma α α * interactionKernelLeadDot dqd X m α x t -
            Complex.I * dqd.gamma α (otherDot α) *
              interactionKernelLeadDot dqd X m (otherDot α) x t := by
      calc
        (∑ n : Fin 2, star (dqd.v n α) * interactionKernelLead dqd X m n x 0 t)
          = -(1 / 2 : ℂ) * Complex.I *
              ∑ n : Fin 2, star (dqd.v n α) *
                ∑ β : Fin 2, dqd.v n β * interactionKernelLeadDot dqd X m β x t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [hlead0 n]
            ring
        _ = -(1 / 2 : ℂ) * Complex.I *
              (2 * dqd.gamma α α * interactionKernelLeadDot dqd X m α x t +
                2 * dqd.gamma α (otherDot α) *
                  interactionKernelLeadDot dqd X m (otherDot α) x t) := by
            rw [sum_star_v_mul_sum_v dqd (fun β ↦ interactionKernelLeadDot dqd X m β x t) α]
        _ = -Complex.I * dqd.gamma α α * interactionKernelLeadDot dqd X m α x t -
              Complex.I * dqd.gamma α (otherDot α) *
                interactionKernelLeadDot dqd X m (otherDot α) x t := by ring
    have hcoup :
        (∑ s : BranchSign, dqd.couplingY m α s * dqd.oneBodyResEnergy s * X α (x - t) * E s) =
          ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) *
            (∑ s : BranchSign, dqd.couplingY m α s * X α (x - t) * E s) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            (∑ s : BranchSign, dqd.couplingY m (otherDot α) s *
              X (otherDot α) (x - t) * E s) := by
      have hterm_s : ∀ s : BranchSign,
          dqd.couplingY m α s * dqd.oneBodyResEnergy s * X α (x - t) * E s =
            ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) *
              (dqd.couplingY m α s * X α (x - t) * E s) +
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              (dqd.couplingY m (otherDot α) s * X (otherDot α) (x - t) * E s) := by
        intro s
        rw [dqd.oneBodyResEnergy_eq_lambda α s, hX_anti α (x - t)]
        have hrel := dqd.couplingY_relation m α s hη
        linear_combination (X α (x - t) * E s) * hrel
      simp_rw [hterm_s, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_lead, one_div_I_eq_neg_I]
    simp only [interactionKernelLeadDot_eq, heavisideHalf_pos hxpos, Complex.ofReal_one, mul_one]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hsum_cancel :
        Complex.I * (-(∑ s : BranchSign, dqd.couplingY m α s * (-dX) * E s)) +
          Complex.I * (-(∑ s : BranchSign, dqd.couplingY m α s *
            (dX * E s + X α (x - t) * ((-Complex.I * dqd.oneBodyResEnergy s) * E s)))) =
          -(∑ s : BranchSign,
            dqd.couplingY m α s * dqd.oneBodyResEnergy s * X α (x - t) * E s) := by
      rw [mul_neg, mul_neg, ← neg_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      calc
        Complex.I * (dqd.couplingY m α s * (-dX) * E s) +
            Complex.I * (dqd.couplingY m α s *
              (dX * E s + X α (x - t) * (-Complex.I * dqd.oneBodyResEnergy s * E s)))
          = -(Complex.I * Complex.I) *
              (dqd.couplingY m α s * dqd.oneBodyResEnergy s * X α (x - t) * E s) := by ring
        _ = dqd.couplingY m α s * dqd.oneBodyResEnergy s * X α (x - t) * E s := by
            rw [hI2]; ring
    linear_combination hsum_cancel - hcoup

private lemma kernel_leadDot_matching
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) {X : Fin 2 → ℝ → ℂ}
    (hX_cont : ∀ α, Continuous (X α)) {t : ℝ} (m α : Fin 2) :
    ∃ ePlus eMinus : ℂ,
      Filter.Tendsto (fun x ↦ interactionKernelLeadDot dqd X m α x t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ePlus) ∧
      Filter.Tendsto (fun x ↦ interactionKernelLeadDot dqd X m α x t)
        (nhdsWithin 0 (Set.Iio 0)) (nhds eMinus) ∧
      ePlus - eMinus -
        Complex.I * dqd.v m (otherDot α) * interactionKernelDoubleOcc X α (otherDot α) t = 0 ∧
      interactionKernelLeadDot dqd X m α 0 t = (1 / 2 : ℂ) * (ePlus + eMinus) := by
  have hsum_y : -(∑ s : BranchSign, dqd.couplingY m α s * X α (-t)) =
      Complex.I * dqd.v m (otherDot α) * X α (-t) := by
    rw [← Finset.sum_mul, dqd.sum_couplingY m α hη]
    ring
  refine ⟨Complex.I * dqd.v m (otherDot α) * X α (-t), 0, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousAt (fun x : ℝ ↦ -(∑ s : BranchSign, dqd.couplingY m α s * X α (x - t) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ)))) 0 := by
      refine (continuousAt_sum_branchSign fun s ↦ (continuousAt_const.mul
        ((hX_cont α).continuousAt.comp (continuous_id.sub continuous_const).continuousAt)).mul
        (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))).neg
    have hlim : Filter.Tendsto (fun x : ℝ ↦ -(∑ s : BranchSign, dqd.couplingY m α s * X α (x - t) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I * dqd.v m (otherDot α) * X α (-t))) := by
      have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [hsum_y] using h0
    exact hlim.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ by
      have hxpos : 0 < x := hx
      simp [interactionKernelLeadDot_eq, heavisideHalf_pos hxpos])
  · refine tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
    have hxneg : x < 0 := hx
    simp [interactionKernelLeadDot_eq, heavisideHalf_neg hxneg]
  · have hne : α ≠ otherDot α := (otherDot_ne α).symm
    simp [interactionKernelDoubleOcc_eq, hne]
  · simp [interactionKernelLeadDot_eq, hsum_y]
    ring

/-! ### General Slater + interaction-kernel Schrödinger solution criterion -/

/-- General sufficiency criterion for `twoElectronSlaterWavefunction ψ₁ ψ₂ +
interactionKernelWavefunction dqd X` to solve the two-electron time-dependent Schrödinger
equations of `dqd`. -/
theorem slater_add_interactionKernel_isSol
    {dqd : DoubleQuantumDot} (hη : dqd.eta ≠ 0)
    {ψ₁ ψ₂ : OneElectronWavefunction}
    (hψ₁ : IsOneElectronSchrodingerSol dqd ψ₁) (hψ₂ : IsOneElectronSchrodingerSol dqd ψ₂)
    {X X₀ : Fin 2 → ℝ → ℂ}
    (hX_anti : ∀ α τ, X (otherDot α) τ = -X α τ)
    (hX_zero : ∀ α τ, 0 ≤ τ → X α τ = 0)
    (hX_smooth : ∀ α, (∀ τ < 0, X α τ = X₀ α τ) ∧ Differentiable ℝ (X₀ α) ∧ X₀ α 0 = 0)
    (hX_ode : ∀ t : ℝ, 0 < t → ∀ α : Fin 2,
      ∃ xt : ℂ,
        HasDerivAt (fun τ : ℝ ↦ X α (-τ)) xt t ∧
        Complex.I * xt - dqd.twoBodyResEnergy * X α (-t) =
          (dqd.uPrime : ℂ) * (twoElectronSlaterWavefunction ψ₁ ψ₂).doubleOcc α (otherDot α) t) :
    IsTwoElectronSchrodingerSol dqd
      (twoElectronSlaterWavefunction ψ₁ ψ₂ + interactionKernelWavefunction dqd X) := by
  have hX_cont : ∀ α, Continuous (X α) :=
    fun α ↦ continuous_of_smooth_neg (hX_zero α) (hX_smooth α)
  set S : TwoElectronWavefunction := twoElectronSlaterWavefunction ψ₁ ψ₂
  set K : TwoElectronWavefunction := interactionKernelWavefunction dqd X
  have hanti : (S + K).IsAntisymmetric :=
    TwoElectronWavefunction.add_isAntisymmetric
      (twoElectronSlaterWavefunction_antisymm ψ₁ ψ₂)
      (interactionKernelWavefunction_isAntisymmetric dqd hX_anti)
  refine ⟨hanti, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht m₁ m₂ x₁ x₂ hx10 hx20 hx12 hx1t hx2t
    obtain ⟨gx1a, gx2a, gta, hgx1a, hgx2a, hgta, hpdea⟩ :=
      twoElectronSlaterWavefunction_lead_pde hψ₁ hψ₂ ht hx10 hx20 hx1t hx2t
    obtain ⟨gx1b, gx2b, gtb, hgx1b, hgx2b, hgtb, hpdeb⟩ :=
      kernel_lead_pde dqd hX_zero hX_smooth hx10 hx20 hx12 hx1t hx2t
    refine ⟨gx1a + gx1b, gx2a + gx2b, gta + gtb, hgx1a.add hgx1b, hgx2a.add hgx2b,
      hgta.add hgtb, ?_⟩
    linear_combination hpdea + hpdeb
  · intro m₁ m₂ x₁ x₂ hx10 hx20 t ht a hx1a hx2a hta
    simp only [TwoElectronWavefunction.add_lead]
    rw [twoElectronSlaterWavefunction_lead_characteristic hψ₁ hψ₂ m₁ m₂ hx10 hx20 ht hx1a hx2a hta]
    congr 1
    simp only [K, interactionKernelWavefunction_lead, interactionKernelLead_eq]
    congr 1
    refine Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun s _ ↦ ?_
    have hq0 : ![x₁ + a, x₂ + a] (Q 0) = ![x₁, x₂] (Q 0) + a := by fin_cases Q <;> rfl
    have hq1 : ![x₁ + a, x₂ + a] (Q 1) = ![x₁, x₂] (Q 1) + a := by fin_cases Q <;> rfl
    have hmul : 0 < ![x₁, x₂] (Q 0) * (![x₁, x₂] (Q 0) + a) := by
      fin_cases Q <;> assumption
    rw [hq0, hq1, heavisideHalf_add_of_mul_pos hmul]
    have hxt : ![x₁, x₂] (Q 1) + a - (t + a) = ![x₁, x₂] (Q 1) - t := by ring
    have hxd : ((![x₁, x₂] (Q 1) + a : ℝ) : ℂ) - (![x₁, x₂] (Q 0) + a : ℝ) =
        (![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0) := by push_cast; ring
    have hxdR : ![x₁, x₂] (Q 1) + a - (![x₁, x₂] (Q 0) + a) =
        ![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0) := by ring
    rw [hxt, hxd, hxdR]
  · intro t ht x hx0 _ m₁ m₂
    have h2 : ∀ n₁ n₂ : Fin 2,
        ∃ g2Plus g2Minus : ℂ,
          Filter.Tendsto (fun y ↦ (S + K).lead n₁ n₂ x y t)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds g2Plus) ∧
          Filter.Tendsto (fun y ↦ (S + K).lead n₁ n₂ x y t)
            (nhdsWithin 0 (Set.Iio 0)) (nhds g2Minus) ∧
          g2Plus - g2Minus + Complex.I * ∑ α : Fin 2, dqd.v n₂ α * (S + K).leadDot n₁ α x t = 0 ∧
          (S + K).lead n₁ n₂ x 0 t = (1 / 2 : ℂ) * (g2Plus + g2Minus) := by
      intro n₁ n₂
      obtain ⟨gp1, gm1, hgp1, hgm1, hj1, hm1⟩ :=
        twoElectronSlaterWavefunction_lead_matching_second hψ₁ hψ₂ ht x n₁ n₂
      obtain ⟨gp2, gm2, hgp2, hgm2, hj2, hm2⟩ :=
        kernel_lead_matching_second dqd X hx0 t n₁ n₂
      refine ⟨gp1 + gp2, gm1 + gm2, hgp1.add hgp2, hgm1.add hgm2, ?_, ?_⟩
      · simp only [TwoElectronWavefunction.add_leadDot, K, interactionKernelWavefunction_leadDot,
          mul_add, Finset.sum_add_distrib]
        linear_combination hj1 + hj2
      · simp only [TwoElectronWavefunction.add_lead, K, interactionKernelWavefunction_lead]
        linear_combination hm1 + hm2
    exact ⟨h2 m₁ m₂, lead_matching_first_of_second hanti (h2 m₂ m₁)⟩
  · intro t ht x hx0 hxt m α
    obtain ⟨exa, eta, hexa, heta, hpdea⟩ :=
      twoElectronSlaterWavefunction_leadDot_pde hψ₁ hψ₂ ht hx0 hxt m α
    obtain ⟨exb, etb, hexb, hetb, hpdeb⟩ :=
      kernel_leadDot_pde dqd hη hX_anti hX_zero hX_smooth hx0 hxt m α
    refine ⟨exa + exb, eta + etb, hexa.add hexb, heta.add hetb, ?_⟩
    simp only [TwoElectronWavefunction.add_leadDot, TwoElectronWavefunction.add_lead, K,
      interactionKernelWavefunction_leadDot, interactionKernelWavefunction_lead,
      mul_add, Finset.sum_add_distrib]
    linear_combination hpdea + hpdeb
  · intro t ht m α
    obtain ⟨epa, ema, hepa, hema, hja, hma⟩ :=
      twoElectronSlaterWavefunction_leadDot_matching hψ₁ hψ₂ ht m α
    obtain ⟨epb, emb, hepb, hemb, hjb, hmb⟩ :=
      kernel_leadDot_matching dqd hη hX_cont m α
    refine ⟨epa + epb, ema + emb, hepa.add hepb, hema.add hemb, ?_, ?_⟩
    · simp only [TwoElectronWavefunction.add_doubleOcc, K, interactionKernelWavefunction_doubleOcc]
      linear_combination hja + hjb
    · simp only [TwoElectronWavefunction.add_leadDot, K, interactionKernelWavefunction_leadDot]
      linear_combination hma + hmb
  · intro t ht α
    obtain ⟨fta, hfta, hodea⟩ := twoElectronSlaterWavefunction_doubleOcc_ode hψ₁ hψ₂ ht α
    obtain ⟨xt, hxt, hodeX⟩ := hX_ode t ht α
    have hne : α ≠ otherDot α := (otherDot_ne α).symm
    have hK_eq : (fun τ ↦ K.doubleOcc α (otherDot α) τ) = fun τ ↦ X α (-τ) := by
      ext τ
      simp [K, interactionKernelWavefunction_doubleOcc, interactionKernelDoubleOcc_eq, hne]
    have hftb : HasDerivAt (fun τ ↦ K.doubleOcc α (otherDot α) τ) xt t := by
      rw [hK_eq]
      exact hxt
    refine ⟨fta + xt, hfta.add hftb, ?_⟩
    have hK0 : ∀ m β : Fin 2, K.leadDot m β 0 t =
        (1 / 2 : ℂ) * Complex.I * dqd.v m (otherDot β) * X β (-t) := by
      intro m β
      simp only [K, interactionKernelWavefunction_leadDot, interactionKernelLeadDot_eq,
        zero_sub, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        heavisideHalf_zero, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have hsum : (∑ s : BranchSign, dqd.couplingY m β s * X β (-t)) =
          -Complex.I * dqd.v m (otherDot β) * X β (-t) := by
        rw [← Finset.sum_mul, dqd.sum_couplingY m β hη]
      rw [hsum]
      ring
    have hK_sum :
        (∑ m : Fin 2,
          (star (dqd.v m α) * K.leadDot m (otherDot α) 0 t -
            star (dqd.v m (otherDot α)) * K.leadDot m α 0 t)) =
          -2 * Complex.I * (dqd.gammaBar : ℂ) * X α (-t) := by
      have hterm : ∀ m : Fin 2,
          star (dqd.v m α) * K.leadDot m (otherDot α) 0 t -
            star (dqd.v m (otherDot α)) * K.leadDot m α 0 t =
          -((1 / 2 : ℂ) * Complex.I * X α (-t)) *
            (star (dqd.v m α) * dqd.v m α +
              star (dqd.v m (otherDot α)) * dqd.v m (otherDot α)) := by
        intro m
        rw [hK0 m (otherDot α), hK0 m α, otherDot_otherDot, hX_anti α (-t)]
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_doubleOcc_gammaBar dqd α]
      ring
    have hK_docc : K.doubleOcc α (otherDot α) t = X α (-t) := by
      simp [K, interactionKernelWavefunction_doubleOcc, interactionKernelDoubleOcc_eq, hne]
    have hSK_sum :
        (∑ m : Fin 2,
          (star (dqd.v m α) * (S + K).leadDot m (otherDot α) 0 t -
            star (dqd.v m (otherDot α)) * (S + K).leadDot m α 0 t)) =
        (∑ m : Fin 2,
          (star (dqd.v m α) * S.leadDot m (otherDot α) 0 t -
            star (dqd.v m (otherDot α)) * S.leadDot m α 0 t)) +
        (∑ m : Fin 2,
          (star (dqd.v m α) * K.leadDot m (otherDot α) 0 t -
            star (dqd.v m (otherDot α)) * K.leadDot m α 0 t)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [TwoElectronWavefunction.add_leadDot]
      ring
    simp only [TwoElectronWavefunction.add_doubleOcc]
    rw [hSK_sum, hK_docc, hK_sum]
    have hE2 := twoBodyResEnergy_eq dqd
    linear_combination hodea + hodeX + X α (-t) * hE2

end Papers.arxiv_2403_10251
