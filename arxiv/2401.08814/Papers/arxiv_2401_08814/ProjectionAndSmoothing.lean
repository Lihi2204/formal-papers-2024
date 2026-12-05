module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814,
   https://arxiv.org/abs/2401.08814v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Constrained $L^2$ Projection and Base State Smoothing Operator

Formalizes Appendices D and E of Kouskiya and Acharya, *Inviscid Burgers as a degenerate elliptic
problem* (`arXiv:2401.08814`): constrained $L^2$ projections in 1D/2D, nodal-timeline averaging,
identification with `Matrix.p1Mass1D`, and the 1D smoothing operator $\mathcal{S}[f] = u$ solving
$u - \eta u_{xx} = f$.

## Source correspondence

* Appendix D (`\label{app:L2}`, `\eqref{eq:weak_L2}`, `\eqref{eq:L2_project}`): `l2ProjObj1D`,
  `l2GramMatrix1D`, `l2LoadVec1D`, `l2ProjObj2D`, `l2GramMatrix2D`, `l2LoadVec2D`,
  `nodalTimelineAvg`, `l2GramMatrix1D_hatFun1D_eq_p1Mass1D`.
* Appendix E (`\label{app:Smoothing}`, `\eqref{eq:smooth_strong}`): `gaussEndpointBC`,
  `IsStrongSmoothingSol`, `IsWeakSmoothingSol`, `smoothingEnergy`, `smoothingGalerkinMatrix`,
  `smoothingWitnessSol`, `smoothingWitnessRHS`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Filter Set MeasureTheory
open scoped Topology ContDiff Interval Matrix

section Helpers

private lemma contOn_sum {ι X : Type*} [TopologicalSpace X] {s : Set X} (t : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).fun_add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma const_mul_contOn {X : Type*} [TopologicalSpace X] {s : Set X} (c : ℝ)
    {f : X → ℝ} (hf : ContinuousOn f s) : ContinuousOn (fun x ↦ c * f x) s :=
  continuousOn_const.fun_mul hf

private lemma contOn_ii {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hab]

private lemma intervalIntegral_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ b} = 0)] with x hxb hx
  rw [Set.uIoc_of_le hab] at hx; exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    IntervalIntegrable g volume a b := by
  refine hf.congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ b} = 0)] with x hxb hx
  rw [Set.uIoc_of_le hab] at hx; exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private lemma eq_zero_on_Ioo_of_nonneg_integral_eq_zero {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hint : (∫ x in a..b, f x) = 0) : ∀ x ∈ Set.Ioo a b, f x = 0 := by
  intro x hx; by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hnn x (Ioo_subset_Icc_self hx)) (Ne.symm hne)
  obtain ⟨U, hUs, hUo, hUm⟩ := _root_.mem_nhds_iff.mp
    (((hf.continuousAt (Icc_mem_nhds hx.1 hx.2)).eventually (Ioi_mem_nhds hpos)).and
      (isOpen_Ioo.mem_nhds hx))
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hnn y (Ioc_subset_Icc_self hy))
    ((hf.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)).mp
    (by rwa [← intervalIntegral.integral_of_le hab.le])
  rw [Filter.EventuallyEq, ae_iff] at hae
  have h1 : volume ({y : ℝ | f y ≠ 0} ∩ Set.Ioc a b) = 0 := by
    have ha : volume.restrict (Set.Ioc a b) {y : ℝ | f y ≠ 0} = 0 := by simpa using hae
    rwa [Measure.restrict_apply₀' measurableSet_Ioc.nullMeasurableSet] at ha
  have hsub : U ⊆ {y : ℝ | f y ≠ 0} ∩ Set.Ioc a b := fun y hy ↦
    ⟨(hUs hy).1.ne', Ioo_subset_Ioc_self (hUs hy).2⟩
  exact (hUo.measure_pos volume ⟨x, hUm⟩).ne' (measure_mono_null hsub h1)

private lemma eq_zero_on_Icc_of_nonneg_integral_eq_zero {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hint : (∫ x in a..b, f x) = 0) : ∀ x ∈ Set.Icc a b, f x = 0 :=
  Set.EqOn.of_subset_closure (eq_zero_on_Ioo_of_nonneg_integral_eq_zero hab hf hnn hint)
    hf continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])

private lemma abs_sum {X ι : Type*} [TopologicalSpace X] {S : Set X} {I : (X → ℝ) → ℝ}
    (hadd : ∀ f g, ContinuousOn f S → ContinuousOn g S → I (fun x ↦ f x + g x) = I f + I g)
    (hzero : I (fun _ ↦ 0) = 0) (t : Finset ι) (F : ι → X → ℝ)
    (hF : ∀ i ∈ t, ContinuousOn (F i) S) : I (fun x ↦ ∑ i ∈ t, F i x) = ∑ i ∈ t, I (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hzero
  | insert i t hi ih =>
    have ht := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [hadd _ _ (hF i (Finset.mem_insert_self i t)) (contOn_sum t ht), ih ht]

private lemma abs_gram_quadForm {X : Type*} [TopologicalSpace X] {m : ℕ} {S : Set X}
    {I : (X → ℝ) → ℝ}
    (hcongr : ∀ f g, (∀ x ∈ S, f x = g x) → I f = I g)
    (hadd : ∀ f g, ContinuousOn f S → ContinuousOn g S → I (fun x ↦ f x + g x) = I f + I g)
    (hzero : I (fun _ ↦ 0) = 0) (hsmul : ∀ c f, I (fun x ↦ c * f x) = c * I f)
    {N : Fin m → X → ℝ} (hN : ∀ A, ContinuousOn (N A) S) (v : Fin m → ℝ) :
    v ⬝ᵥ (Matrix.of (fun A B ↦ I fun x ↦ N A x * N B x) *ᵥ v) =
      I fun x ↦ (∑ A : Fin m, v A * N A x) ^ 2 := by
  have hS : ∀ A B : Fin m, ContinuousOn (fun x ↦ (v A * N A x) * (v B * N B x)) S := fun A B ↦
    (const_mul_contOn (v A) (hN A)).fun_mul (const_mul_contOn (v B) (hN B))
  calc v ⬝ᵥ (Matrix.of (fun A B ↦ I fun x ↦ N A x * N B x) *ᵥ v)
      = ∑ A, ∑ B, I fun x ↦ (v A * N A x) * (v B * N B x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by
          have h := (hcongr (fun x ↦ (v A * N A x) * (v B * N B x))
            (fun x ↦ (v A * v B) * (N A x * N B x)) fun x _ ↦ by ring).trans (hsmul _ _)
          rw [h]; ring
    _ = ∑ A, I fun x ↦ ∑ B, (v A * N A x) * (v B * N B x) :=
        Finset.sum_congr rfl fun A _ ↦ (abs_sum hadd hzero Finset.univ _ fun B _ ↦ hS A B).symm
    _ = I fun x ↦ ∑ A, ∑ B, (v A * N A x) * (v B * N B x) :=
        (abs_sum hadd hzero Finset.univ (fun A x ↦ ∑ B, (v A * N A x) * (v B * N B x))
          fun A _ ↦ contOn_sum Finset.univ fun B _ ↦ hS A B).symm
    _ = I fun x ↦ (∑ A, v A * N A x) ^ 2 :=
        hcongr _ _ fun x _ ↦ by rw [sq, Finset.sum_mul_sum]

private lemma abs_proj_expand {X : Type*} [TopologicalSpace X] {m : ℕ} {S : Set X}
    {I : (X → ℝ) → ℝ}
    (hcongr : ∀ f g, (∀ x ∈ S, f x = g x) → I f = I g)
    (hadd : ∀ f g, ContinuousOn f S → ContinuousOn g S → I (fun x ↦ f x + g x) = I f + I g)
    (hsub : ∀ f g, ContinuousOn f S → ContinuousOn g S → I (fun x ↦ f x - g x) = I f - I g)
    (hzero : I (fun _ ↦ 0) = 0) (hsmul : ∀ c f, I (fun x ↦ c * f x) = c * I f)
    {N : Fin m → X → ℝ} {u : X → ℝ} (hu : ContinuousOn u S)
    (hN : ∀ A, ContinuousOn (N A) S) (c δ : Fin m → ℝ) (ε : ℝ) :
    (1 / 2 : ℝ) * I (fun x ↦ (u x - ∑ B : Fin m, (c + ε • δ) B * N B x) ^ 2) =
      (1 / 2 : ℝ) * I (fun x ↦ (u x - ∑ B : Fin m, c B * N B x) ^ 2) +
        ε * (δ ⬝ᵥ (Matrix.of (fun A B ↦ I fun x ↦ N A x * N B x) *ᵥ c -
          fun A ↦ I fun x ↦ N A x * u x)) +
        (ε ^ 2 / 2) * (δ ⬝ᵥ (Matrix.of (fun A B ↦ I fun x ↦ N A x * N B x) *ᵥ δ)) := by
  let r : X → ℝ := fun x ↦ u x - ∑ B, c B * N B x
  let w : X → ℝ := fun x ↦ ∑ B, δ B * N B x
  let lin : X → ℝ := fun x ↦ w x * (∑ B, c B * N B x) - w x * u x
  have hcw : ContinuousOn (fun x ↦ ∑ B, c B * N B x) S :=
    contOn_sum Finset.univ fun B _ ↦ const_mul_contOn (c B) (hN B)
  have hwc : ContinuousOn w S := contOn_sum Finset.univ fun B _ ↦ const_mul_contOn (δ B) (hN B)
  have hlinc : ContinuousOn lin S := (hwc.fun_mul hcw).fun_sub (hwc.fun_mul hu)
  have hpt : ∀ x, (u x - ∑ B, (c + ε • δ) B * N B x) ^ 2 = r x ^ 2 + (2 * ε) * lin x +
      ε ^ 2 * w x ^ 2 := fun x ↦ by
    have hs : ∑ B, (c + ε • δ) B * N B x = (∑ B, c B * N B x) + ε * w x := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, w]
    rw [hs]; dsimp [r, lin, w]; ring
  have hS : ∀ A B : Fin m, ContinuousOn (fun x ↦ (δ A * N A x) * (c B * N B x)) S := fun A B ↦
    (const_mul_contOn (δ A) (hN A)).fun_mul (const_mul_contOn (c B) (hN B))
  have hcross1 : I (fun x ↦ w x * ∑ B, c B * N B x) =
      δ ⬝ᵥ (Matrix.of (fun A B ↦ I fun x ↦ N A x * N B x) *ᵥ c) := by
    rw [hcongr _ _ (fun x _ ↦ show w x * ∑ B, c B * N B x =
        ∑ A, ∑ B, (δ A * N A x) * (c B * N B x) by
          dsimp only [w]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun A _ ↦ by rw [Finset.mul_sum]),
      abs_sum hadd hzero Finset.univ _ fun A _ ↦ contOn_sum Finset.univ fun B _ ↦ hS A B]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by
      rw [abs_sum hadd hzero Finset.univ _ fun B _ ↦ hS A B]
      exact Finset.sum_congr rfl fun B _ ↦ by
        have h := (hcongr (fun x ↦ (δ A * N A x) * (c B * N B x))
          (fun x ↦ (δ A * c B) * (N A x * N B x)) fun x _ ↦ by ring).trans (hsmul _ _)
        rw [h]; ring
  have hcross2 : I (fun x ↦ w x * u x) = δ ⬝ᵥ (fun A ↦ I fun x ↦ N A x * u x) := by
    rw [hcongr _ _ (fun x _ ↦ show w x * u x = ∑ A, δ A * (N A x * u x) by
          simp only [w, Finset.sum_mul, mul_assoc]),
      abs_sum hadd hzero Finset.univ _ fun A _ ↦ const_mul_contOn (δ A) ((hN A).fun_mul hu)]
    simp [dotProduct, hsmul]
  rw [hcongr _ _ fun x _ ↦ hpt x,
    hadd _ _ (((hu.fun_sub hcw).fun_pow 2).fun_add (const_mul_contOn (2 * ε) hlinc))
      (const_mul_contOn (ε ^ 2) (hwc.fun_pow 2)),
    hadd _ _ ((hu.fun_sub hcw).fun_pow 2) (const_mul_contOn (2 * ε) hlinc),
    hsmul, hsmul, hsub _ _ (hwc.fun_mul hcw) (hwc.fun_mul hu),
    hcross1, hcross2, ← dotProduct_sub, ← abs_gram_quadForm hcongr hadd hzero hsmul hN δ]
  ring

private lemma ibp_zero_L {L : ℝ} {f f' g : ℝ → ℝ} (hL : 0 ≤ L)
    (hfc : ContinuousOn f (Set.Icc 0 L)) (hgc : ContinuousOn g (Set.Icc 0 L))
    (hfd : ∀ x ∈ Set.Ioo 0 L, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ g x)
    (hfc' : ContinuousOn f' (Set.Icc 0 L)) (hgc' : ContinuousOn (deriv g) (Set.Icc 0 L))
    (hg0 : g 0 = 0) (hgL : g L = 0) :
    (∫ x in 0..L, f x * deriv g x) = -∫ x in 0..L, f' x * g x := by
  have hfu : ContinuousOn f (Set.uIcc 0 L) := by rwa [Set.uIcc_of_le hL]
  have hgu : ContinuousOn g (Set.uIcc 0 L) := by rwa [Set.uIcc_of_le hL]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hfu hgu
    (fun x hx ↦ by rw [min_eq_left hL, max_eq_right hL] at hx; exact hfd x hx)
    (fun x hx ↦ by rw [min_eq_left hL, max_eq_right hL] at hx; exact (hgd x hx).hasDerivAt)
    (contOn_ii hL hfc') (contOn_ii hL hgc')
  simpa [hg0, hgL] using h

end Helpers

/-! ### Appendix D: 1D Constrained $L^2$ Projection -/

section L2Projection1D

variable {m : ℕ}

/-- Constrained 1D $L^2$ projection objective $\frac{1}{2} \int_a^b (u - \sum_B c_B N_B)^2 dx$. -/
def l2ProjObj1D (a b : ℝ) (N : Fin m → ℝ → ℝ) (u : ℝ → ℝ) (c : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in a..b, (u x - ∑ B : Fin m, c B * N B x) ^ 2
theorem l2ProjObj1D_def (a b : ℝ) (N : Fin m → ℝ → ℝ) (u : ℝ → ℝ) : l2ProjObj1D a b N u =
    fun c ↦ (1 / 2 : ℝ) * ∫ x in a..b, (u x - ∑ B : Fin m, c B * N B x) ^ 2 := (rfl)
@[simp, grind =] theorem l2ProjObj1D_apply (a b : ℝ) (N : Fin m → ℝ → ℝ) (u : ℝ → ℝ)
    (c : Fin m → ℝ) : l2ProjObj1D a b N u c =
      (1 / 2 : ℝ) * ∫ x in a..b, (u x - ∑ B : Fin m, c B * N B x) ^ 2 := (rfl)

/-- 1D finite element Gram (mass) matrix $M_{AB} = \int_a^b N_A(x) N_B(x)\,dx$. -/
def l2GramMatrix1D (a b : ℝ) (N : Fin m → ℝ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun A B ↦ ∫ x in a..b, N A x * N B x
theorem l2GramMatrix1D_def (a b : ℝ) (N : Fin m → ℝ → ℝ) :
    l2GramMatrix1D a b N = Matrix.of fun A B ↦ ∫ x in a..b, N A x * N B x := (rfl)
@[simp, grind =] theorem l2GramMatrix1D_apply (a b : ℝ) (N : Fin m → ℝ → ℝ) (A B : Fin m) :
    l2GramMatrix1D a b N A B = ∫ x in a..b, N A x * N B x := (rfl)

/-- 1D finite element $L^2$ load vector $b_A = \int_a^b N_A(x) u(x)\,dx$. -/
def l2LoadVec1D (a b : ℝ) (N : Fin m → ℝ → ℝ) (u : ℝ → ℝ) : Fin m → ℝ :=
  fun A ↦ ∫ x in a..b, N A x * u x
theorem l2LoadVec1D_def (a b : ℝ) (N : Fin m → ℝ → ℝ) (u : ℝ → ℝ) :
    l2LoadVec1D a b N u = fun A ↦ ∫ x in a..b, N A x * u x := (rfl)
@[simp, grind =] theorem l2LoadVec1D_apply (a b : ℝ) (N : Fin m → ℝ → ℝ) (u : ℝ → ℝ)
    (A : Fin m) : l2LoadVec1D a b N u A = ∫ x in a..b, N A x * u x := (rfl)

/-- Admissible coefficient vectors satisfying Dirichlet constraints $c_A = g_A$ on $A \in K$. -/
def IsAdmissibleL2Coeff (K : Finset (Fin m)) (g c : Fin m → ℝ) : Prop := ∀ A ∈ K, c A = g A
theorem isAdmissibleL2Coeff_def (K : Finset (Fin m)) (g c : Fin m → ℝ) :
    IsAdmissibleL2Coeff K g c = (∀ A ∈ K, c A = g A) := (rfl)
@[simp, grind =] theorem isAdmissibleL2Coeff_iff (K : Finset (Fin m)) (g c : Fin m → ℝ) :
    IsAdmissibleL2Coeff K g c ↔ ∀ A ∈ K, c A = g A := (Iff.rfl)

/-- Admissible test variations satisfying $\delta_A = 0$ on constrained nodes $A \in K$. -/
def IsZeroOnMask (K : Finset (Fin m)) (δ : Fin m → ℝ) : Prop := ∀ A ∈ K, δ A = 0
theorem isZeroOnMask_def (K : Finset (Fin m)) (δ : Fin m → ℝ) :
    IsZeroOnMask K δ = (∀ A ∈ K, δ A = 0) := (rfl)
@[simp, grind =] theorem isZeroOnMask_iff (K : Finset (Fin m)) (δ : Fin m → ℝ) :
    IsZeroOnMask K δ ↔ ∀ A ∈ K, δ A = 0 := (Iff.rfl)

private lemma isMin_quad_iff_lin {K : Finset (Fin m)} {g c : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {J : (Fin m → ℝ) → ℝ} {r : Fin m → ℝ}
    (hM : M.PosSemidef) (hc : IsAdmissibleL2Coeff K g c)
    (hexp : ∀ ε δ, J (c + ε • δ) = J c + ε * (δ ⬝ᵥ r) + (ε ^ 2 / 2) * (δ ⬝ᵥ (M *ᵥ δ))) :
    (∀ c', IsAdmissibleL2Coeff K g c' → J c ≤ J c') ↔ (∀ δ, IsZeroOnMask K δ → δ ⬝ᵥ r = 0) := by
  constructor
  · intro hmin δ hδ; by_contra hne
    have hnn : ∀ ε : ℝ, 0 ≤ ε * (δ ⬝ᵥ r) + (ε ^ 2 / 2) * (δ ⬝ᵥ (M *ᵥ δ)) := fun ε ↦ by
      have hle := hmin (c + ε • δ) fun A hA ↦ by simp [hδ A hA, hc A hA]
      rw [hexp] at hle; linarith
    have hQ : 0 ≤ δ ⬝ᵥ (M *ᵥ δ) := by simpa using hM.dotProduct_mulVec_nonneg δ
    set B := δ ⬝ᵥ r; set Q := δ ⬝ᵥ (M *ᵥ δ); have hneg := hnn (-B / (Q + 1))
    have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hne
    rw [show (-B / (Q + 1)) * B + ((-B / (Q + 1)) ^ 2 / 2) * Q =
      -(B ^ 2 * (Q + 2)) / (2 * (Q + 1) ^ 2) by field_simp; ring] at hneg
    linarith [div_neg_of_neg_of_pos (show -(B ^ 2 * (Q + 2)) < 0 by nlinarith)
      (show 0 < 2 * (Q + 1) ^ 2 by positivity)]
  · intro hgal c' hc'
    set δ := c' - c; have hδ : IsZeroOnMask K δ := fun A hA ↦ by simp [δ, hc' A hA, hc A hA]
    rw [show c' = c + (1 : ℝ) • δ from funext fun A ↦ by simp [δ], hexp, hgal δ hδ]
    have hQ : 0 ≤ δ ⬝ᵥ (M *ᵥ δ) := by simpa using hM.dotProduct_mulVec_nonneg δ
    nlinarith

private lemma galerkin_iff_freeNodes {K : Finset (Fin m)} (r : Fin m → ℝ) :
    (∀ δ, IsZeroOnMask K δ → δ ⬝ᵥ r = 0) ↔ ∀ A ∉ K, r A = 0 := by
  constructor
  · intro h A hA
    simpa [dotProduct, Pi.single_apply] using h (Pi.single A 1) fun B hB ↦ by
      simp [Pi.single_eq_of_ne (fun hEq : B = A ↦ hA (hEq ▸ hB))]
  · intro h δ hδ; refine Finset.sum_eq_zero fun A _ ↦ ?_
    by_cases hA : A ∈ K
    · rw [hδ A hA, zero_mul]
    · rw [h A hA, mul_zero]

/-- Symmetry of the 1D finite element Gram matrix `l2GramMatrix1D`. -/
theorem isSymm_l2GramMatrix1D (a b : ℝ) (N : Fin m → ℝ → ℝ) : (l2GramMatrix1D a b N).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [l2GramMatrix1D_apply, mul_comm]

/-- Quadratic form identity $v^\top M v = \int_a^b (\sum_A v_A N_A(x))^2 dx$. -/
theorem l2GramMatrix1D_quadForm {a b : ℝ} {N : Fin m → ℝ → ℝ} (hab : a ≤ b)
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc a b)) (v : Fin m → ℝ) :
    v ⬝ᵥ (l2GramMatrix1D a b N *ᵥ v) = ∫ x in a..b, (∑ A : Fin m, v A * N A x) ^ 2 := by
  rw [l2GramMatrix1D_def]
  exact abs_gram_quadForm (S := Set.Icc a b) (I := fun f ↦ ∫ x in a..b, f x)
    (fun _ _ h ↦ intervalIntegral.integral_congr fun x hx ↦ h x (Set.uIcc_of_le hab ▸ hx))
    (fun _ _ hf hg ↦ intervalIntegral.integral_add (contOn_ii hab hf) (contOn_ii hab hg))
    intervalIntegral.integral_zero (fun c f ↦ intervalIntegral.integral_const_mul c f) hN v

/-- Positive semidefiniteness of `l2GramMatrix1D` for continuous basis functions on `[a, b]`. -/
theorem posSemidef_l2GramMatrix1D {a b : ℝ} {N : Fin m → ℝ → ℝ} (hab : a ≤ b)
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc a b)) : (l2GramMatrix1D a b N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_l2GramMatrix1D a b N).eq) fun v ↦ ?_
  simpa only [star_trivial, l2GramMatrix1D_quadForm hab hN v] using
    intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _

/-- Positive definiteness of `l2GramMatrix1D` under linear independence of `N` on `(a, b)`. -/
theorem posDef_l2GramMatrix1D_of_linearIndependent {a b : ℝ} {N : Fin m → ℝ → ℝ}
    (hab : a < b) (hN : ∀ A, ContinuousOn (N A) (Set.Icc a b))
    (hli : ∀ v : Fin m → ℝ, (∀ x ∈ Set.Ioo a b, ∑ A : Fin m, v A * N A x = 0) → v = 0) :
    (l2GramMatrix1D a b N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_l2GramMatrix1D a b N).eq) fun v hv ↦ ?_
  rw [star_trivial, l2GramMatrix1D_quadForm hab.le hN v]
  refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg _)
    (Ne.symm fun hzero ↦ hv ?_)
  exact hli v fun x hx ↦ sq_eq_zero_iff.mp (eq_zero_on_Ioo_of_nonneg_integral_eq_zero hab
    ((contOn_sum Finset.univ fun A _ ↦ const_mul_contOn (v A) (hN A)).fun_pow 2)
    (fun _ _ ↦ sq_nonneg _) hzero x hx)

/-- Exact quadratic expansion of `l2ProjObj1D` under coefficient perturbations `c + ε • δ`. -/
theorem l2ProjObj1D_add_perturbation {a b : ℝ} {N : Fin m → ℝ → ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hu : ContinuousOn u (Set.Icc a b))
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc a b)) (c δ : Fin m → ℝ) (ε : ℝ) :
    l2ProjObj1D a b N u (c + ε • δ) = l2ProjObj1D a b N u c +
      ε * (δ ⬝ᵥ (l2GramMatrix1D a b N *ᵥ c - l2LoadVec1D a b N u)) +
      (ε ^ 2 / 2) * (δ ⬝ᵥ (l2GramMatrix1D a b N *ᵥ δ)) := by
  rw [l2ProjObj1D_apply, l2ProjObj1D_apply, l2GramMatrix1D_def, l2LoadVec1D_def]
  exact abs_proj_expand (S := Set.Icc a b) (I := fun f ↦ ∫ x in a..b, f x)
    (fun _ _ h ↦ intervalIntegral.integral_congr fun x hx ↦ h x (Set.uIcc_of_le hab ▸ hx))
    (fun _ _ hf hg ↦ intervalIntegral.integral_add (contOn_ii hab hf) (contOn_ii hab hg))
    (fun _ _ hf hg ↦ intervalIntegral.integral_sub (contOn_ii hab hf) (contOn_ii hab hg))
    intervalIntegral.integral_zero (fun c f ↦ intervalIntegral.integral_const_mul c f)
    hu hN c δ ε

/-- First variation derivative of `l2ProjObj1D` along direction `δ` at `c`. -/
theorem hasDerivAt_l2ProjObj1D {a b : ℝ} {N : Fin m → ℝ → ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hu : ContinuousOn u (Set.Icc a b))
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc a b)) (c δ : Fin m → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ l2ProjObj1D a b N u (c + ε • δ))
      (δ ⬝ᵥ (l2GramMatrix1D a b N *ᵥ c - l2LoadVec1D a b N u)) (0 : ℝ) := by
  rw [show (fun ε : ℝ ↦ l2ProjObj1D a b N u (c + ε • δ)) = fun ε : ℝ ↦
      l2ProjObj1D a b N u c + ε * (δ ⬝ᵥ (l2GramMatrix1D a b N *ᵥ c - l2LoadVec1D a b N u)) +
        (ε ^ 2 / 2) * (δ ⬝ᵥ (l2GramMatrix1D a b N *ᵥ δ)) from
    funext fun ε ↦ l2ProjObj1D_add_perturbation hab hu hN c δ ε]
  exact ((((hasDerivAt_const (0 : ℝ) (l2ProjObj1D a b N u c)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const _)).fun_add
    ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).div_const 2).mul_const _))).congr_deriv
      (by simp only [id_eq]; ring)

/-- Equivalence between constrained 1D $L^2$ minimization and the weak Galerkin equation. -/
theorem l2Proj1D_isMin_iff_galerkin {K : Finset (Fin m)} {g c : Fin m → ℝ}
    {a b : ℝ} {N : Fin m → ℝ → ℝ} {u : ℝ → ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Set.Icc a b)) (hN : ∀ A, ContinuousOn (N A) (Set.Icc a b))
    (hc : IsAdmissibleL2Coeff K g c) :
    (∀ c', IsAdmissibleL2Coeff K g c' → l2ProjObj1D a b N u c ≤ l2ProjObj1D a b N u c') ↔
      ∀ δ, IsZeroOnMask K δ → δ ⬝ᵥ (l2GramMatrix1D a b N *ᵥ c) = δ ⬝ᵥ l2LoadVec1D a b N u :=
  (isMin_quad_iff_lin (posSemidef_l2GramMatrix1D hab hN) hc
    (fun ε δ ↦ l2ProjObj1D_add_perturbation hab hu hN c δ ε)).trans
    (forall₂_congr fun _ _ ↦ by rw [dotProduct_sub, sub_eq_zero])

/-- Equivalence between the masked 1D Galerkin equation and the free-node linear system. -/
theorem l2Proj1D_galerkin_iff_freeNodes {K : Finset (Fin m)} {c : Fin m → ℝ}
    {a b : ℝ} {N : Fin m → ℝ → ℝ} {u : ℝ → ℝ} :
    (∀ δ, IsZeroOnMask K δ → δ ⬝ᵥ (l2GramMatrix1D a b N *ᵥ c) = δ ⬝ᵥ l2LoadVec1D a b N u) ↔
      ∀ A ∉ K, ∑ B : Fin m, l2GramMatrix1D a b N A B * c B = l2LoadVec1D a b N u A :=
  Iff.trans (forall₂_congr fun _ _ ↦ by rw [dotProduct_sub, sub_eq_zero])
    ((galerkin_iff_freeNodes (K := K) (l2GramMatrix1D a b N *ᵥ c - l2LoadVec1D a b N u)).trans
      (forall₂_congr fun _ _ ↦ by simp [Matrix.mulVec, dotProduct, sub_eq_zero]))

/-- Equivalence between constrained 1D $L^2$ minimization and the free-node linear system. -/
theorem l2Proj1D_isMin_iff_freeNodes {K : Finset (Fin m)} {g c : Fin m → ℝ}
    {a b : ℝ} {N : Fin m → ℝ → ℝ} {u : ℝ → ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Set.Icc a b)) (hN : ∀ A, ContinuousOn (N A) (Set.Icc a b))
    (hc : IsAdmissibleL2Coeff K g c) :
    (∀ c', IsAdmissibleL2Coeff K g c' → l2ProjObj1D a b N u c ≤ l2ProjObj1D a b N u c') ↔
      ∀ A ∉ K, ∑ B : Fin m, l2GramMatrix1D a b N A B * c B = l2LoadVec1D a b N u A :=
  (l2Proj1D_isMin_iff_galerkin hab hu hN hc).trans l2Proj1D_galerkin_iff_freeNodes

/-- Uniqueness of constrained 1D $L^2$ projection under free-node linear independence on `(a, b)`.
-/
theorem l2Proj1D_unique_of_freeIndependent {K : Finset (Fin m)} {g c₁ c₂ : Fin m → ℝ}
    {a b : ℝ} {N : Fin m → ℝ → ℝ} {u : ℝ → ℝ} (hab : a < b)
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc a b))
    (hfree : ∀ v : Fin m → ℝ, IsZeroOnMask K v →
      (∀ x ∈ Set.Ioo a b, ∑ A : Fin m, v A * N A x = 0) → ∀ A ∉ K, v A = 0)
    (hc1 : IsAdmissibleL2Coeff K g c₁) (hc2 : IsAdmissibleL2Coeff K g c₂)
    (hg1 : ∀ δ, IsZeroOnMask K δ →
      δ ⬝ᵥ (l2GramMatrix1D a b N *ᵥ c₁) = δ ⬝ᵥ l2LoadVec1D a b N u)
    (hg2 : ∀ δ, IsZeroOnMask K δ →
      δ ⬝ᵥ (l2GramMatrix1D a b N *ᵥ c₂) = δ ⬝ᵥ l2LoadVec1D a b N u) : c₁ = c₂ := by
  let δ : Fin m → ℝ := c₁ - c₂
  have hmask : IsZeroOnMask K δ := fun A hA ↦ by simp [δ, hc1 A hA, hc2 A hA]
  have hquad : δ ⬝ᵥ (l2GramMatrix1D a b N *ᵥ δ) = 0 := by
    rw [Matrix.mulVec_sub, dotProduct_sub, hg1 δ hmask, hg2 δ hmask, sub_self]
  rw [l2GramMatrix1D_quadForm hab.le hN δ] at hquad
  have hsq := eq_zero_on_Ioo_of_nonneg_integral_eq_zero hab
    ((contOn_sum Finset.univ fun A _ ↦ const_mul_contOn (δ A) (hN A)).fun_pow 2)
    (fun _ _ ↦ sq_nonneg _) hquad
  have hfree0 := hfree δ hmask fun x hx ↦ sq_eq_zero_iff.mp (hsq x hx)
  ext A; by_cases hA : A ∈ K <;> [rw [hc1 A hA, hc2 A hA]; exact sub_eq_zero.mp (hfree0 A hA)]

end L2Projection1D

/-! ### Appendix D: 2D Constrained $L^2$ Projection and Nodal-Timeline Average -/

section L2Projection2D

variable {m : ℕ}

/-- Constrained 2D $L^2$ projection objective on `[xl, xr] × [t0, t1]` via `rectIntegral`. -/
def l2ProjObj2D (xl xr t0 t1 : ℝ) (N : Fin m → ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) (c : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * rectIntegral xl xr t0 t1 fun p ↦ (u p - ∑ B : Fin m, c B * N B p) ^ 2
theorem l2ProjObj2D_def (xl xr t0 t1 : ℝ) (N : Fin m → ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    l2ProjObj2D xl xr t0 t1 N u = fun c ↦
      (1 / 2 : ℝ) * rectIntegral xl xr t0 t1 fun p ↦ (u p - ∑ B : Fin m, c B * N B p) ^ 2 := (rfl)
@[simp, grind =] theorem l2ProjObj2D_apply (xl xr t0 t1 : ℝ) (N : Fin m → ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (c : Fin m → ℝ) : l2ProjObj2D xl xr t0 t1 N u c =
      (1 / 2 : ℝ) * rectIntegral xl xr t0 t1 fun p ↦ (u p - ∑ B : Fin m, c B * N B p) ^ 2 := (rfl)

/-- 2D finite element Gram (mass) matrix on `[xl, xr] × [t0, t1]`. -/
def l2GramMatrix2D (xl xr t0 t1 : ℝ) (N : Fin m → ℝ × ℝ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun A B ↦ rectIntegral xl xr t0 t1 fun p ↦ N A p * N B p
theorem l2GramMatrix2D_def (xl xr t0 t1 : ℝ) (N : Fin m → ℝ × ℝ → ℝ) :
    l2GramMatrix2D xl xr t0 t1 N =
      Matrix.of fun A B ↦ rectIntegral xl xr t0 t1 fun p ↦ N A p * N B p := (rfl)
@[simp, grind =] theorem l2GramMatrix2D_apply (xl xr t0 t1 : ℝ) (N : Fin m → ℝ × ℝ → ℝ)
    (A B : Fin m) :
    l2GramMatrix2D xl xr t0 t1 N A B = rectIntegral xl xr t0 t1 fun p ↦ N A p * N B p := (rfl)

/-- 2D finite element $L^2$ load vector on `[xl, xr] × [t0, t1]`. -/
def l2LoadVec2D (xl xr t0 t1 : ℝ) (N : Fin m → ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Fin m → ℝ :=
  fun A ↦ rectIntegral xl xr t0 t1 fun p ↦ N A p * u p
theorem l2LoadVec2D_def (xl xr t0 t1 : ℝ) (N : Fin m → ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    l2LoadVec2D xl xr t0 t1 N u = fun A ↦ rectIntegral xl xr t0 t1 fun p ↦ N A p * u p := (rfl)
@[simp, grind =] theorem l2LoadVec2D_apply (xl xr t0 t1 : ℝ) (N : Fin m → ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (A : Fin m) :
    l2LoadVec2D xl xr t0 t1 N u A = rectIntegral xl xr t0 t1 fun p ↦ N A p * u p := (rfl)

/-- Symmetry of the 2D finite element Gram matrix `l2GramMatrix2D`. -/
theorem isSymm_l2GramMatrix2D (xl xr t0 t1 : ℝ) (N : Fin m → ℝ × ℝ → ℝ) :
    (l2GramMatrix2D xl xr t0 t1 N).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [l2GramMatrix2D_apply, mul_comm]

/-- 2D quadratic form identity $v^\top M v = \int_\Omega (\sum_A v_A N_A)^2$. -/
theorem l2GramMatrix2D_quadForm {xl xr t0 t1 : ℝ} {N : Fin m → ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc xl xr ×ˢ Set.Icc t0 t1)) (v : Fin m → ℝ) :
    v ⬝ᵥ (l2GramMatrix2D xl xr t0 t1 N *ᵥ v) =
      rectIntegral xl xr t0 t1 fun p ↦ (∑ A : Fin m, v A * N A p) ^ 2 := by
  rw [l2GramMatrix2D_def]
  exact abs_gram_quadForm (S := Set.Icc xl xr ×ˢ Set.Icc t0 t1) (I := rectIntegral xl xr t0 t1)
    (fun _ _ h ↦ rectIntegral_congr hx ht h) (fun _ _ hf hg ↦ rectIntegral_add hx ht hf hg)
    (rectIntegral_zero xl xr t0 t1) (fun c f ↦ rectIntegral_smul xl xr t0 t1 c f) hN v

/-- Positive semidefiniteness of `l2GramMatrix2D` for continuous basis functions. -/
theorem posSemidef_l2GramMatrix2D {xl xr t0 t1 : ℝ} {N : Fin m → ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc xl xr ×ˢ Set.Icc t0 t1)) :
    (l2GramMatrix2D xl xr t0 t1 N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_l2GramMatrix2D xl xr t0 t1 N).eq) fun v ↦ ?_
  rw [star_trivial, l2GramMatrix2D_quadForm hx ht hN v, rectIntegral_apply]
  exact intervalIntegral.integral_nonneg hx fun x _ ↦
    intervalIntegral.integral_nonneg ht fun t _ ↦ sq_nonneg _

/-- Exact quadratic expansion of `l2ProjObj2D` under coefficient perturbations `c + ε • δ`. -/
theorem l2ProjObj2D_add_perturbation {xl xr t0 t1 : ℝ} {N : Fin m → ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1) (hu : ContinuousOn u (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (c δ : Fin m → ℝ) (ε : ℝ) :
    l2ProjObj2D xl xr t0 t1 N u (c + ε • δ) = l2ProjObj2D xl xr t0 t1 N u c +
      ε * (δ ⬝ᵥ (l2GramMatrix2D xl xr t0 t1 N *ᵥ c - l2LoadVec2D xl xr t0 t1 N u)) +
      (ε ^ 2 / 2) * (δ ⬝ᵥ (l2GramMatrix2D xl xr t0 t1 N *ᵥ δ)) := by
  rw [l2ProjObj2D_apply, l2ProjObj2D_apply, l2GramMatrix2D_def, l2LoadVec2D_def]
  exact abs_proj_expand (S := Set.Icc xl xr ×ˢ Set.Icc t0 t1) (I := rectIntegral xl xr t0 t1)
    (fun _ _ h ↦ rectIntegral_congr hx ht h) (fun _ _ hf hg ↦ rectIntegral_add hx ht hf hg)
    (fun _ _ hf hg ↦ rectIntegral_sub hx ht hf hg) (rectIntegral_zero xl xr t0 t1)
    (fun c f ↦ rectIntegral_smul xl xr t0 t1 c f) hu hN c δ ε

/-- Equivalence between constrained 2D $L^2$ minimization and the weak Galerkin equation. -/
theorem l2Proj2D_isMinOn_iff_galerkin {K : Finset (Fin m)} {g c : Fin m → ℝ}
    {xl xr t0 t1 : ℝ} {N : Fin m → ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1) (hu : ContinuousOn u (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hN : ∀ A, ContinuousOn (N A) (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hc : IsAdmissibleL2Coeff K g c) :
    (∀ c', IsAdmissibleL2Coeff K g c' →
        l2ProjObj2D xl xr t0 t1 N u c ≤ l2ProjObj2D xl xr t0 t1 N u c') ↔
      ∀ δ, IsZeroOnMask K δ →
        δ ⬝ᵥ (l2GramMatrix2D xl xr t0 t1 N *ᵥ c) = δ ⬝ᵥ l2LoadVec2D xl xr t0 t1 N u :=
  (isMin_quad_iff_lin (posSemidef_l2GramMatrix2D hx ht hN) hc
    (fun ε δ ↦ l2ProjObj2D_add_perturbation hx ht hu hN c δ ε)).trans
    (forall₂_congr fun _ _ ↦ by rw [dotProduct_sub, sub_eq_zero])

/-- Nodal-timeline average of adjacent-element time-derivative traces along a cutoff line. -/
def nodalTimelineAvg (fBelow fAbove : ℝ → ℝ) (x : ℝ) : ℝ := (fBelow x + fAbove x) / 2
theorem nodalTimelineAvg_def (fBelow fAbove : ℝ → ℝ) :
    nodalTimelineAvg fBelow fAbove = fun x ↦ (fBelow x + fAbove x) / 2 := (rfl)
@[simp, grind =] theorem nodalTimelineAvg_apply (fBelow fAbove : ℝ → ℝ) (x : ℝ) :
    nodalTimelineAvg fBelow fAbove x = (fBelow x + fAbove x) / 2 := (rfl)

/-- `nodalTimelineAvg` equals the common value when both element traces coincide at `x`. -/
theorem nodalTimelineAvg_eq_of_eq {fBelow fAbove : ℝ → ℝ} {x : ℝ}
    (h : fBelow x = fAbove x) : nodalTimelineAvg fBelow fAbove x = fBelow x := by
  rw [nodalTimelineAvg_apply, h]; ring

/-- Symmetry of `nodalTimelineAvg` in the two adjacent-element traces. -/
theorem nodalTimelineAvg_comm (fBelow fAbove : ℝ → ℝ) :
    nodalTimelineAvg fBelow fAbove = nodalTimelineAvg fAbove fBelow := by
  ext x; simp only [nodalTimelineAvg_apply, add_comm]

end L2Projection2D

/-! ### Appendix D: Canonical 1D $P_1$ Mass Matrix Bridge -/

section P1MassBridge

/-- Exact identification of `l2GramMatrix1D` for `Matrix.hatFun1D 0 h` with `Matrix.p1Mass1D`. -/
theorem l2GramMatrix1D_hatFun1D_eq_p1Mass1D (m : ℕ) {h : ℝ} (hh : 0 < h) :
    l2GramMatrix1D 0 ((m + 1 : ℝ) * h) (Matrix.hatFun1D (m := m) 0 h) = Matrix.p1Mass1D m h := by
  ext i j; rw [l2GramMatrix1D_apply]
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦
    ((Matrix.continuous_hatFun1D (m := m) 0 h i).fun_mul
      (Matrix.continuous_hatFun1D 0 h j)).intervalIntegrable _ _ :
    ∀ k < m + 1, IntervalIntegrable
      (fun x ↦ Matrix.hatFun1D (m := m) 0 h i x * Matrix.hatFun1D (m := m) 0 h j x) volume
      (Matrix.gridNode1D 0 h k) (Matrix.gridNode1D 0 h (k + 1)))
  rw [Matrix.gridNode1D_zero, show Matrix.gridNode1D 0 h (m + 1) = (m + 1 : ℝ) * h by
    simp [Matrix.gridNode1D_def] ] at hsplit
  rw [← hsplit, ← Fin.sum_univ_eq_sum_range (f := fun k ↦
    ∫ x in Matrix.gridNode1D 0 h k..Matrix.gridNode1D 0 h (k + 1),
      Matrix.hatFun1D (m := m) 0 h i x * Matrix.hatFun1D (m := m) 0 h j x)]
  have hcell : ∀ k : Fin (m + 1),
      (∫ x in Matrix.gridNode1D 0 h k.1..Matrix.gridNode1D 0 h (k.1 + 1),
        Matrix.hatFun1D (m := m) 0 h i x * Matrix.hatFun1D (m := m) 0 h j x) =
      ∫ x in Matrix.gridNode1D 0 h k.1..Matrix.gridNode1D 0 h (k.1 + 1),
        Matrix.cellHat1D k i 0 h x * Matrix.cellHat1D k j 0 h x := fun k ↦ by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (Matrix.gridNode1D_mono 0 hh.le (Nat.le_succ k.1))] at hx
    rw [Matrix.hatFun1D_eq_cellHat1D hh k i hx, Matrix.hatFun1D_eq_cellHat1D hh k j hx]
  simp_rw [hcell]; exact Matrix.sum_integral_cellHat1D_mul m 0 h i j

/-- Positive definiteness of the 1D $P_1$ Gram matrix on `[0, (m + 1) * h]` for `0 < h`. -/
theorem posDef_l2GramMatrix1D_hatFun1D (m : ℕ) {h : ℝ} (hh : 0 < h) :
    (l2GramMatrix1D 0 ((m + 1 : ℝ) * h) (Matrix.hatFun1D (m := m) 0 h)).PosDef := by
  rw [l2GramMatrix1D_hatFun1D_eq_p1Mass1D m hh]; exact Matrix.posDef_p1Mass1D m hh

/-- Uniqueness of constrained 1D $P_1$ $L^2$ projection on `[0, (m + 1) * h]` for `0 < h`. -/
theorem l2Proj1D_hatFun1D_unique (m : ℕ) {h : ℝ} (hh : 0 < h) {K : Finset (Fin m)}
    {g c₁ c₂ : Fin m → ℝ} {u : ℝ → ℝ}
    (hc1 : IsAdmissibleL2Coeff K g c₁) (hc2 : IsAdmissibleL2Coeff K g c₂)
    (hg1 : ∀ δ, IsZeroOnMask K δ →
      δ ⬝ᵥ (l2GramMatrix1D 0 ((m + 1 : ℝ) * h) (Matrix.hatFun1D (m := m) 0 h) *ᵥ c₁) =
        δ ⬝ᵥ l2LoadVec1D 0 ((m + 1 : ℝ) * h) (Matrix.hatFun1D (m := m) 0 h) u)
    (hg2 : ∀ δ, IsZeroOnMask K δ →
      δ ⬝ᵥ (l2GramMatrix1D 0 ((m + 1 : ℝ) * h) (Matrix.hatFun1D (m := m) 0 h) *ᵥ c₂) =
        δ ⬝ᵥ l2LoadVec1D 0 ((m + 1 : ℝ) * h) (Matrix.hatFun1D (m := m) 0 h) u) : c₁ = c₂ := by
  let δ : Fin m → ℝ := c₁ - c₂
  have hmask : IsZeroOnMask K δ := fun A hA ↦ by simp [δ, hc1 A hA, hc2 A hA]
  have hquad : δ ⬝ᵥ
      (l2GramMatrix1D 0 ((m + 1 : ℝ) * h) (Matrix.hatFun1D (m := m) 0 h) *ᵥ δ) = 0 := by
    rw [Matrix.mulVec_sub, dotProduct_sub, hg1 δ hmask, hg2 δ hmask, sub_self]
  by_contra hne
  have hlt := (posDef_l2GramMatrix1D_hatFun1D m hh).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [star_trivial] at hlt; exact hlt.ne' hquad

end P1MassBridge

/-! ### Appendix E: Base State Smoothing Operator $\mathcal{S}$ -/

section SmoothingOperator

/-- Gauss-point average endpoint boundary condition `(f1 + f2) / 2`. -/
def gaussEndpointBC (f1 f2 : ℝ) : ℝ := (f1 + f2) / 2
theorem gaussEndpointBC_def (f1 f2 : ℝ) : gaussEndpointBC f1 f2 = (f1 + f2) / 2 := (rfl)
@[simp, grind =] theorem gaussEndpointBC_apply (f1 f2 : ℝ) :
    gaussEndpointBC f1 f2 = (f1 + f2) / 2 := (rfl)

/-- Strong 1D smoothing equation $u - \eta \partial_{xx} u = f$ on $(0, L)$. -/
def IsStrongSmoothingSol (L η : ℝ) (f u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo 0 L, ContDiffAt ℝ 2 u x) ∧
    (∀ x ∈ Set.Ioo 0 L, u x - η * deriv (deriv u) x = f x)
theorem isStrongSmoothingSol_def (L η : ℝ) (f u : ℝ → ℝ) :
    IsStrongSmoothingSol L η f u = ((∀ x ∈ Set.Ioo 0 L, ContDiffAt ℝ 2 u x) ∧
      (∀ x ∈ Set.Ioo 0 L, u x - η * deriv (deriv u) x = f x)) := (rfl)
@[grind =] theorem isStrongSmoothingSol_iff (L η : ℝ) (f u : ℝ → ℝ) :
    IsStrongSmoothingSol L η f u ↔ (∀ x ∈ Set.Ioo 0 L, ContDiffAt ℝ 2 u x) ∧
      (∀ x ∈ Set.Ioo 0 L, u x - η * deriv (deriv u) x = f x) := (Iff.rfl)

/-- Weak 1D smoothing equation $\int_0^L (u\,\delta u + \eta u' (\delta u)' - f\,\delta u)\,dx = 0$
against $C^\infty$ test functions vanishing at `0` and `L`. -/
def IsWeakSmoothingSol (L η : ℝ) (f u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 L) ∧ (∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ u x) ∧
    ContinuousOn (deriv u) (Set.Icc 0 L) ∧
    ∀ δu : ℝ → ℝ, ContDiff ℝ ∞ δu → δu 0 = 0 → δu L = 0 →
      (∫ x in 0..L, (u x * δu x + η * deriv u x * deriv δu x - f x * δu x)) = 0
theorem isWeakSmoothingSol_def (L η : ℝ) (f u : ℝ → ℝ) : IsWeakSmoothingSol L η f u =
    (ContinuousOn u (Set.Icc 0 L) ∧ (∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ u x) ∧
      ContinuousOn (deriv u) (Set.Icc 0 L) ∧
      ∀ δu : ℝ → ℝ, ContDiff ℝ ∞ δu → δu 0 = 0 → δu L = 0 →
        (∫ x in 0..L, (u x * δu x + η * deriv u x * deriv δu x - f x * δu x)) = 0) := (rfl)
@[grind =] theorem isWeakSmoothingSol_iff (L η : ℝ) (f u : ℝ → ℝ) :
    IsWeakSmoothingSol L η f u ↔ ContinuousOn u (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ u x) ∧ ContinuousOn (deriv u) (Set.Icc 0 L) ∧
      ∀ δu : ℝ → ℝ, ContDiff ℝ ∞ δu → δu 0 = 0 → δu L = 0 →
        (∫ x in 0..L, (u x * δu x + η * deriv u x * deriv δu x - f x * δu x)) = 0 := (Iff.rfl)

private lemma c2_deriv_contOn {L : ℝ} {u : ℝ → ℝ} (hu : ∀ x ∈ Set.Icc 0 L, ContDiffAt ℝ 2 u x) :
    ContinuousOn u (Set.Icc 0 L) ∧ ContinuousOn (deriv u) (Set.Icc 0 L) ∧
      ContinuousOn (deriv (deriv u)) (Set.Icc 0 L) :=
  ⟨fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt,
   fun x hx ↦ ((hu x hx).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt,
   fun x hx ↦ (((hu x hx).derivWithin (m := 1) (by norm_num)).derivWithin (m := 0)
     (by norm_num)).continuousAt.continuousWithinAt⟩

private lemma c2_weak_eq_strong_pair {L : ℝ} (η : ℝ) {u w : ℝ → ℝ} (hL : 0 ≤ L)
    (hu : ∀ x ∈ Set.Icc 0 L, ContDiffAt ℝ 2 u x) (hwc : ContinuousOn w (Set.Icc 0 L))
    (hwd : ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ w x)
    (hwc' : ContinuousOn (deriv w) (Set.Icc 0 L)) (hw0 : w 0 = 0) (hwL : w L = 0) :
    (∫ x in 0..L, (u x * w x + η * deriv u x * deriv w x)) =
      ∫ x in 0..L, (u x - η * deriv (deriv u) x) * w x := by
  obtain ⟨huc, hdu_c, hd2u_c⟩ := c2_deriv_contOn hu
  have hibp := ibp_zero_L hL hdu_c hwc (fun x hx ↦
    (((hu x (Ioo_subset_Icc_self hx)).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt) hwd hd2u_c hwc' hw0 hwL
  have hi_u := contOn_ii hL (huc.fun_mul hwc)
  have hi_du := contOn_ii hL (const_mul_contOn η (hdu_c.fun_mul hwc'))
  have hi_d2u := contOn_ii hL ((const_mul_contOn η hd2u_c).fun_mul hwc)
  have hmul : (∫ x in 0..L, η * deriv (deriv u) x * w x) =
      η * ∫ x in 0..L, deriv (deriv u) x * w x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [show (fun x ↦ u x * w x + η * deriv u x * deriv w x) =
      fun x ↦ u x * w x + η * (deriv u x * deriv w x) from funext fun _ ↦ by ring,
    intervalIntegral.integral_add hi_u hi_du, intervalIntegral.integral_const_mul, hibp,
    show (fun x ↦ (u x - η * deriv (deriv u) x) * w x) =
      fun x ↦ u x * w x - η * deriv (deriv u) x * w x from funext fun _ ↦ by ring,
    intervalIntegral.integral_sub hi_u hi_d2u, hmul]
  ring

/-- Strong $C^2$ smoothing solutions satisfy the weak variational identity against any $C^1$ test
function vanishing at `0` and `L`. -/
theorem weakSmoothing_of_strong_c1Test {L η : ℝ} {f u δu : ℝ → ℝ} (hL : 0 ≤ L)
    (hu : ∀ x ∈ Set.Icc 0 L, ContDiffAt ℝ 2 u x) (hstrong : IsStrongSmoothingSol L η f u)
    (hδc : ContinuousOn δu (Set.Icc 0 L)) (hδd : ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ δu x)
    (hδc' : ContinuousOn (deriv δu) (Set.Icc 0 L)) (hδ0 : δu 0 = 0) (hδL : δu L = 0) :
    (∫ x in 0..L, (u x * δu x + η * deriv u x * deriv δu x - f x * δu x)) = 0 := by
  obtain ⟨huc, hdu_c, hd2u_c⟩ := c2_deriv_contOn hu
  have hi_lhs := contOn_ii hL ((huc.fun_mul hδc).fun_add ((const_mul_contOn η hdu_c).fun_mul hδc'))
  have hi_f := intervalIntegrable_congr_Ioo hL
    (contOn_ii hL ((huc.fun_sub (const_mul_contOn η hd2u_c)).fun_mul hδc))
    fun x hx ↦ by rw [hstrong.2 x hx]
  rw [intervalIntegral.integral_sub hi_lhs hi_f,
    c2_weak_eq_strong_pair η hL hu hδc hδd hδc' hδ0 hδL,
    intervalIntegral_congr_Ioo hL fun x hx ↦ by rw [hstrong.2 x hx], sub_self]

/-- Equivalence between strong and weak 1D smoothing solutions for $C^2$ functions on `[0, L]`. -/
theorem isStrongSmoothingSol_iff_isWeakSmoothingSol {L η : ℝ} {f u : ℝ → ℝ}
    (hL : 0 < L) (hf : ContinuousOn f (Set.Icc 0 L))
    (hu : ∀ x ∈ Set.Icc 0 L, ContDiffAt ℝ 2 u x) :
    IsStrongSmoothingSol L η f u ↔ IsWeakSmoothingSol L η f u := by
  obtain ⟨huc, hdu_c, hd2u_c⟩ := c2_deriv_contOn hu
  constructor
  · exact fun hs ↦ ⟨huc, fun x hx ↦ (hu x hx).differentiableAt (by norm_num), hdu_c,
      fun δu hδ h0 hL' ↦ weakSmoothing_of_strong_c1Test hL.le hu hs hδ.continuous.continuousOn
        (fun x _ ↦ (hδ.differentiable (by norm_num)).differentiableAt)
        (hδ.continuous_deriv (by norm_num)).continuousOn h0 hL'⟩
  · intro hw; refine ⟨fun x hx ↦ hu x (Ioo_subset_Icc_self hx), fun x hx ↦ sub_eq_zero.mp ?_⟩
    refine eq_zero_of_intervalIntegral_mul_test_eq_zero
      (((huc.fun_sub (const_mul_contOn η hd2u_c)).fun_sub hf).mono Ioo_subset_Icc_self)
      (fun ψ hψ hsupp ↦ ?_) x hx
    have hψ0 : ψ 0 = 0 := Function.notMem_support.mp fun hm ↦
      (lt_irrefl (0 : ℝ)) (hsupp (subset_tsupport _ hm)).1
    have hψL : ψ L = 0 := Function.notMem_support.mp fun hm ↦
      (lt_irrefl L) (hsupp (subset_tsupport _ hm)).2
    have h1 := hw.2.2.2 ψ hψ hψ0 hψL
    have hi_lhs := contOn_ii hL.le ((huc.fun_mul hψ.continuous.continuousOn).fun_add
      ((const_mul_contOn η hdu_c).fun_mul (hψ.continuous_deriv (by norm_num)).continuousOn))
    have hi_f := contOn_ii hL.le (hf.fun_mul hψ.continuous.continuousOn)
    rw [intervalIntegral.integral_sub hi_lhs hi_f,
      c2_weak_eq_strong_pair η hL.le hu hψ.continuous.continuousOn
        (fun x _ ↦ (hψ.differentiable (by norm_num)).differentiableAt)
        (hψ.continuous_deriv (by norm_num)).continuousOn hψ0 hψL] at h1
    rw [show (fun x ↦ (u x - η * deriv (deriv u) x - f x) * ψ x) =
        fun x ↦ (u x - η * deriv (deriv u) x) * ψ x - f x * ψ x from funext fun _ ↦ by ring,
      intervalIntegral.integral_sub (contOn_ii hL.le
        ((huc.fun_sub (const_mul_contOn η hd2u_c)).fun_mul hψ.continuous.continuousOn)) hi_f, h1]

private lemma contDiff_infty_of_hasDerivAt_contDiff {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : ContDiff ℝ ∞ f') : ContDiff ℝ ∞ f := by
  have hdiff : Differentiable ℝ f := fun x ↦ (hf x).differentiableAt
  rw [contDiff_infty]; intro n; cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ n =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun hn ↦ False.elim (by simp at hn), ?_⟩
    rw [show deriv f = f' from funext fun x ↦ (hf x).deriv]; exact hf'.of_le (by simp)

/-- Du Bois–Reymond extension: a weak smoothing solution also satisfies the weak identity
against every $C^1$ test function on `[0, L]` vanishing at `0` and `L`. -/
theorem weakSmoothing_c1Test_of_isWeakSmoothingSol {L η : ℝ} {f u w : ℝ → ℝ}
    (hL : 0 < L) (hf : ContinuousOn f (Set.Icc 0 L)) (hu : IsWeakSmoothingSol L η f u)
    (hwc : ContinuousOn w (Set.Icc 0 L)) (hwd : ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ w x)
    (hwc' : ContinuousOn (deriv w) (Set.Icc 0 L)) (hw0 : w 0 = 0) (hwL : w L = 0) :
    (∫ x in 0..L, (u x * w x + η * deriv u x * deriv w x - f x * w x)) = 0 := by
  let F : ℝ → ℝ := fun x ↦ ∫ t in 0..x, (u t - f t)
  have huf_c : ContinuousOn (fun t ↦ u t - f t) (Set.Icc 0 L) := hu.1.fun_sub hf
  have hFc : ContinuousOn F (Set.Icc 0 L) := by
    have hint_on : IntegrableOn (fun t ↦ u t - f t) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le hL.le]; exact huf_c.integrableOn_Icc (μ := volume)
    simpa only [Set.uIcc_of_le hL.le] using intervalIntegral.continuousOn_primitive_interval hint_on
  have hFd : ∀ x ∈ Set.Ioo 0 L, HasDerivAt F (u x - f x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      (contOn_ii hx.1.le (huf_c.mono (Set.Icc_subset_Icc le_rfl hx.2.le)))
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun y hy ↦ huf_c.continuousAt (Icc_mem_nhds hy.1 hy.2)) x hx)
      (huf_c.continuousAt (Icc_mem_nhds hx.1 hx.2))
  let g : ℝ → ℝ := fun x ↦ η * deriv u x - F x
  have hgc : ContinuousOn g (Set.Icc 0 L) := (const_mul_contOn η hu.2.2.1).fun_sub hFc
  have hg_zero : ∀ δu : ℝ → ℝ, ContDiff ℝ ∞ δu → δu 0 = 0 → δu L = 0 →
      (∫ x in 0..L, g x * deriv δu x) = 0 := fun δu hδ hδ0 hδL ↦ by
    have hi1 := contOn_ii hL.le (huf_c.fun_mul hδ.continuous.continuousOn)
    have hi2 := contOn_ii hL.le ((const_mul_contOn η hu.2.2.1).fun_mul
      (hδ.continuous_deriv (by norm_num)).continuousOn)
    have hw' : (∫ x in 0..L, (u x - f x) * δu x) + ∫ x in 0..L, η * deriv u x * deriv δu x = 0 := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      simpa only [sub_mul, add_sub_right_comm] using hu.2.2.2 δu hδ hδ0 hδL
    rw [show (fun x ↦ g x * deriv δu x) = fun x ↦ η * deriv u x * deriv δu x - F x * deriv δu x
        from funext fun _ ↦ by dsimp [g]; ring,
      intervalIntegral.integral_sub hi2 (contOn_ii hL.le
        (hFc.fun_mul (hδ.continuous_deriv (by norm_num)).continuousOn)),
      ibp_zero_L hL.le hFc hδ.continuous.continuousOn hFd
        (fun x _ ↦ (hδ.differentiable (by norm_num)).differentiableAt) huf_c
        (hδ.continuous_deriv (by norm_num)).continuousOn hδ0 hδL]
    linarith
  let B : ContDiffBump (L / 2) := ⟨L / 4, L / 3, by linarith, by linarith⟩
  let φ : ℝ → ℝ := fun x ↦ B x
  have hφ_pos : 0 < ∫ x in 0..L, φ x := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ B.nonneg) (B.continuous.intervalIntegrable 0 L)]
    refine ⟨hL, (Metric.measure_ball_pos volume (L / 2) B.rOut_pos).trans_le (measure_mono ?_)⟩
    intro x hx
    have hm : x ∈ Function.support φ := by rwa [show φ = (B : ℝ → ℝ) from rfl, B.support_eq]
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    change -(L / 3) < x - L / 2 ∧ x - L / 2 < L / 3 at hx; exact ⟨hm, by linarith, by linarith⟩
  let χ : ℝ → ℝ := fun x ↦ (∫ t in 0..L, φ t)⁻¹ * φ x
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_const.mul B.contDiff
  have hχ_int : (∫ x in 0..L, χ x) = 1 := by
    rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hφ_pos.ne']
  let C0 : ℝ := ∫ x in 0..L, g x * χ x
  have hg_const : ∀ x ∈ Set.Icc 0 L, g x = C0 := by
    refine Set.EqOn.of_subset_closure (fun x hx ↦ sub_eq_zero.mp ?_) hgc continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hL.ne])
    refine eq_zero_of_intervalIntegral_mul_test_eq_zero
      ((hgc.fun_sub continuousOn_const).mono Ioo_subset_Icc_self) (fun ψ hψ _ ↦ ?_) x hx
    let mψ : ℝ := ∫ x in 0..L, ψ x; let h : ℝ → ℝ := fun x ↦ ψ x - mψ * χ x
    let δu : ℝ → ℝ := fun x ↦ ∫ t in 0..x, h t
    have hh_cd : ContDiff ℝ ∞ h := hψ.sub (contDiff_const.mul hχ_cd)
    have hδ_der : ∀ y : ℝ, HasDerivAt δu (h y) y := fun y ↦
      intervalIntegral.integral_hasDerivAt_right (hh_cd.continuous.intervalIntegrable 0 y)
        (hh_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 y)) hh_cd.continuous.continuousAt
    have hδL : δu L = 0 := by
      dsimp [δu, h]
      rw [intervalIntegral.integral_sub (hψ.continuous.intervalIntegrable 0 L)
          ((contDiff_const.mul hχ_cd).continuous.intervalIntegrable 0 L),
        intervalIntegral.integral_const_mul, hχ_int, mul_one, sub_self]
    have hz := hg_zero δu (contDiff_infty_of_hasDerivAt_contDiff hδ_der hh_cd)
      intervalIntegral.integral_same hδL
    rw [show deriv δu = h from funext fun y ↦ (hδ_der y).deriv] at hz
    have hi_gψ := contOn_ii hL.le (hgc.fun_mul hψ.continuous.continuousOn)
    have hm_eq : (∫ y in 0..L, g y * (mψ * χ y)) = mψ * C0 := by
      rw [show (fun y ↦ g y * (mψ * χ y)) = fun y ↦ mψ * (g y * χ y) from
        funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]
    rw [show (fun y ↦ (g y - C0) * ψ y) = fun y ↦ g y * ψ y - C0 * ψ y from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_sub hi_gψ (contOn_ii hL.le
        (const_mul_contOn C0 hψ.continuous.continuousOn)),
      intervalIntegral.integral_const_mul]
    rw [show (fun y ↦ g y * h y) = fun y ↦ g y * ψ y - g y * (mψ * χ y) from
        funext fun _ ↦ by dsimp [h]; ring,
      intervalIntegral.integral_sub hi_gψ (contOn_ii hL.le
        (hgc.fun_mul (const_mul_contOn mψ hχ_cd.continuous.continuousOn))), hm_eq] at hz
    linarith
  have hcw : (∫ x in 0..L, C0 * deriv w x) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hwc
        (fun x hx ↦ (hwd x hx).hasDerivAt) (contOn_ii hL.le hwc'), hwL, hw0, sub_self, mul_zero]
  have hcongr : (∫ x in 0..L, (u x * w x + η * deriv u x * deriv w x - f x * w x)) =
      ∫ x in 0..L, ((u x - f x) * w x + F x * deriv w x + C0 * deriv w x) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hL.le] at hx
      have hgx := hg_const x hx; dsimp [g] at hgx; linear_combination (deriv w x) * hgx
  rw [hcongr, intervalIntegral.integral_add ((contOn_ii hL.le (huf_c.fun_mul hwc)).add
      (contOn_ii hL.le (hFc.fun_mul hwc'))) (contOn_ii hL.le (const_mul_contOn C0 hwc')),
    intervalIntegral.integral_add (contOn_ii hL.le (huf_c.fun_mul hwc))
      (contOn_ii hL.le (hFc.fun_mul hwc')),
    hcw, ibp_zero_L hL.le hFc hwc hFd hwd huf_c hwc' hw0 hwL]
  ring

/-- 1D Dirichlet smoothing energy functional
$\mathcal{E}(v) = \int_0^L \bigl(\frac{1}{2} v^2 + \frac{\eta}{2} (v')^2 - f v\bigr)\,dx$. -/
def smoothingEnergy (L η : ℝ) (f v : ℝ → ℝ) : ℝ :=
  ∫ x in 0..L, ((v x) ^ 2 / 2 + η * (deriv v x) ^ 2 / 2 - f x * v x)
theorem smoothingEnergy_def (L η : ℝ) (f v : ℝ → ℝ) : smoothingEnergy L η f v =
    ∫ x in 0..L, ((v x) ^ 2 / 2 + η * (deriv v x) ^ 2 / 2 - f x * v x) := (rfl)
@[simp, grind =] theorem smoothingEnergy_apply (L η : ℝ) (f v : ℝ → ℝ) : smoothingEnergy L η f v =
    ∫ x in 0..L, ((v x) ^ 2 / 2 + η * (deriv v x) ^ 2 / 2 - f x * v x) := (rfl)

/-- Exact quadratic expansion of `smoothingEnergy` around a $C^1$ baseline `u`. -/
theorem smoothingEnergy_eq_add_quad {L : ℝ} (η : ℝ) {f u v : ℝ → ℝ} (hL : 0 ≤ L)
    (hf : ContinuousOn f (Set.Icc 0 L))
    (huc : ContinuousOn u (Set.Icc 0 L)) (hud : ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ u x)
    (hduc : ContinuousOn (deriv u) (Set.Icc 0 L))
    (hvc : ContinuousOn v (Set.Icc 0 L)) (hvd : ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ v x)
    (hdvc : ContinuousOn (deriv v) (Set.Icc 0 L)) :
    smoothingEnergy L η f v = smoothingEnergy L η f u +
      (∫ x in 0..L, (u x * (v x - u x) + η * deriv u x * deriv (fun y ↦ v y - u y) x -
        f x * (v x - u x))) +
      ∫ x in 0..L, ((v x - u x) ^ 2 / 2 + η * (deriv (fun y ↦ v y - u y) x) ^ 2 / 2) := by
  let w : ℝ → ℝ := fun y ↦ v y - u y
  have hwc : ContinuousOn w (Set.Icc 0 L) := hvc.fun_sub huc
  have hdw_eq : ∀ x ∈ Set.Icc 0 L, deriv w x = deriv v x - deriv u x := fun x hx ↦
    deriv_sub (hvd x hx) (hud x hx)
  have hdwc : ContinuousOn (deriv w) (Set.Icc 0 L) :=
    (hdvc.fun_sub hduc).congr fun x hx ↦ hdw_eq x hx
  have hi1 := contOn_ii hL ((((huc.fun_pow 2).div_const 2).fun_add
    ((const_mul_contOn η (hduc.fun_pow 2)).div_const 2)).fun_sub (hf.fun_mul huc))
  have hi2 := contOn_ii hL (((huc.fun_mul hwc).fun_add
    ((const_mul_contOn η hduc).fun_mul hdwc)).fun_sub (hf.fun_mul hwc))
  have hi3 := contOn_ii hL (((hwc.fun_pow 2).div_const 2).fun_add
    ((const_mul_contOn η (hdwc.fun_pow 2)).div_const 2))
  have hcongr : (∫ x in 0..L, ((v x) ^ 2 / 2 + η * (deriv v x) ^ 2 / 2 - f x * v x)) =
      ∫ x in 0..L, (((u x) ^ 2 / 2 + η * (deriv u x) ^ 2 / 2 - f x * u x) +
        (u x * w x + η * deriv u x * deriv w x - f x * w x) +
        ((w x) ^ 2 / 2 + η * (deriv w x) ^ 2 / 2)) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hL] at hx
      rw [show v x = u x + w x by dsimp [w]; ring, show deriv v x = deriv u x + deriv w x by
        rw [hdw_eq x hx]; ring]
      ring
  rw [smoothingEnergy_apply, hcongr, intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2, smoothingEnergy_apply]

/-- Dirichlet energy optimality: for `0 ≤ L` and `0 ≤ η`, a weak smoothing solution `u`
minimizes `smoothingEnergy` among all $C^1$ candidates `v` matching `u` at `0` and `L`. -/
theorem smoothingEnergy_min_of_isWeakSmoothingSol {L η : ℝ} {f u v : ℝ → ℝ}
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hf : ContinuousOn f (Set.Icc 0 L)) (hu : IsWeakSmoothingSol L η f u)
    (hvc : ContinuousOn v (Set.Icc 0 L)) (hvd : ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ v x)
    (hdvc : ContinuousOn (deriv v) (Set.Icc 0 L)) (hv0 : v 0 = u 0) (hvL : v L = u L) :
    smoothingEnergy L η f u ≤ smoothingEnergy L η f v := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp [smoothingEnergy_apply]
  · rw [smoothingEnergy_eq_add_quad η hL hf hu.1 hu.2.1 hu.2.2.1 hvc hvd hdvc]
    have hmid := weakSmoothing_c1Test_of_isWeakSmoothingSol hL_pos hf hu (hvc.fun_sub hu.1)
      (fun x hx ↦ (hvd x (Ioo_subset_Icc_self hx)).fun_sub (hu.2.1 x (Ioo_subset_Icc_self hx)))
      ((hdvc.fun_sub hu.2.2.1).congr fun x hx ↦ deriv_sub (hvd x hx) (hu.2.1 x hx))
      (sub_eq_zero.mpr hv0) (sub_eq_zero.mpr hvL)
    have hquad_nn : 0 ≤ ∫ x in 0..L,
        ((v x - u x) ^ 2 / 2 + η * (deriv (fun y ↦ v y - u y) x) ^ 2 / 2) :=
      intervalIntegral.integral_nonneg hL fun x _ ↦ add_nonneg (div_nonneg (sq_nonneg _)
        (by norm_num)) (div_nonneg (mul_nonneg hη (sq_nonneg _)) (by norm_num))
    linarith

/-- Uniqueness of weak smoothing solutions on `[0, L]` with shared Dirichlet boundary values. -/
theorem smoothing_uniqueness_of_dirichlet {L η : ℝ} {f u₁ u₂ : ℝ → ℝ}
    (hL : 0 < L) (hη : 0 ≤ η) (hf : ContinuousOn f (Set.Icc 0 L))
    (hu1 : IsWeakSmoothingSol L η f u₁) (hu2 : IsWeakSmoothingSol L η f u₂)
    (h0 : u₁ 0 = u₂ 0) (hL_bc : u₁ L = u₂ L) : ∀ x ∈ Set.Icc 0 L, u₁ x = u₂ x := by
  have hmin := smoothingEnergy_min_of_isWeakSmoothingSol hL.le hη hf hu2 hu1.1 hu1.2.1 hu1.2.2.1
    h0 hL_bc
  have hexp := smoothingEnergy_eq_add_quad η hL.le hf hu1.1 hu1.2.1 hu1.2.2.1
    hu2.1 hu2.2.1 hu2.2.2.1
  have hmid := weakSmoothing_c1Test_of_isWeakSmoothingSol hL hf hu1 (hu2.1.fun_sub hu1.1)
    (fun x hx ↦ (hu2.2.1 x (Ioo_subset_Icc_self hx)).fun_sub
      (hu1.2.1 x (Ioo_subset_Icc_self hx)))
    ((hu2.2.2.1.fun_sub hu1.2.2.1).congr fun x hx ↦ deriv_sub (hu2.2.1 x hx) (hu1.2.1 x hx))
    (sub_eq_zero.mpr h0.symm) (sub_eq_zero.mpr hL_bc.symm)
  have hnn : ∀ x ∈ Set.Icc 0 L,
      0 ≤ (u₂ x - u₁ x) ^ 2 / 2 + η * (deriv (fun y ↦ u₂ y - u₁ y) x) ^ 2 / 2 := fun _ _ ↦
    add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (div_nonneg (mul_nonneg hη (sq_nonneg _)) (by norm_num))
  have hq_nn : 0 ≤ ∫ x in 0..L,
      ((u₂ x - u₁ x) ^ 2 / 2 + η * (deriv (fun y ↦ u₂ y - u₁ y) x) ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hL.le hnn
  have hq_zero : (∫ x in 0..L,
      ((u₂ x - u₁ x) ^ 2 / 2 + η * (deriv (fun y ↦ u₂ y - u₁ y) x) ^ 2 / 2)) = 0 := by linarith
  have hdwc : ContinuousOn (deriv fun y ↦ u₂ y - u₁ y) (Set.Icc 0 L) :=
    (hu2.2.2.1.fun_sub hu1.2.2.1).congr fun x hx ↦ deriv_sub (hu2.2.1 x hx) (hu1.2.1 x hx)
  have hpt := eq_zero_on_Icc_of_nonneg_integral_eq_zero hL
    ((((hu2.1.fun_sub hu1.1).fun_pow 2).div_const 2).fun_add
      ((const_mul_contOn η (hdwc.fun_pow 2)).div_const 2)) hnn hq_zero
  intro x hx
  have h1 : 0 ≤ (u₂ x - u₁ x) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  have h2 : 0 ≤ η * (deriv (fun y ↦ u₂ y - u₁ y) x) ^ 2 / 2 :=
    div_nonneg (mul_nonneg hη (sq_nonneg _)) (by norm_num)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [hpt x hx]))).symm

/-- 1D $P_1$ Galerkin smoothing matrix $M_{m,h}^{1D} + \eta K_{m,h}^{1D}$. -/
def smoothingGalerkinMatrix (m : ℕ) (h η : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.p1Mass1D m h + η • Matrix.p1Stiffness1D m h
theorem smoothingGalerkinMatrix_def (m : ℕ) (h η : ℝ) :
    smoothingGalerkinMatrix m h η = Matrix.p1Mass1D m h + η • Matrix.p1Stiffness1D m h := (rfl)
@[simp, grind =] theorem smoothingGalerkinMatrix_apply (m : ℕ) (h η : ℝ) (i j : Fin m) :
    smoothingGalerkinMatrix m h η i j =
      Matrix.p1Mass1D m h i j + η * Matrix.p1Stiffness1D m h i j := (rfl)

/-- Cell-by-cell integral assembly of `smoothingGalerkinMatrix`. -/
theorem smoothingGalerkinMatrix_eq_sum_cell_integral (m : ℕ) (h η : ℝ) (i j : Fin m) :
    ∑ k : Fin (m + 1), ∫ x in Matrix.gridNode1D 0 h k.1..Matrix.gridNode1D 0 h (k.1 + 1),
        (Matrix.cellHat1D k i 0 h x * Matrix.cellHat1D k j 0 h x +
          η * Matrix.cellHatDeriv1D k i h * Matrix.cellHatDeriv1D k j h) =
      smoothingGalerkinMatrix m h η i j := by
  have heq : ∀ k : Fin (m + 1),
      (∫ x in Matrix.gridNode1D 0 h k.1..Matrix.gridNode1D 0 h (k.1 + 1),
        (Matrix.cellHat1D k i 0 h x * Matrix.cellHat1D k j 0 h x +
          η * Matrix.cellHatDeriv1D k i h * Matrix.cellHatDeriv1D k j h)) =
      (∫ x in Matrix.gridNode1D 0 h k.1..Matrix.gridNode1D 0 h (k.1 + 1),
          Matrix.cellHat1D k i 0 h x * Matrix.cellHat1D k j 0 h x) +
        η * ∫ _x in Matrix.gridNode1D 0 h k.1..Matrix.gridNode1D 0 h (k.1 + 1),
          Matrix.cellHatDeriv1D k i h * Matrix.cellHatDeriv1D k j h := fun k ↦ by
    have h1 : IntervalIntegrable (fun x ↦ Matrix.cellHat1D k i 0 h x * Matrix.cellHat1D k j 0 h x)
        volume (Matrix.gridNode1D 0 h k.1) (Matrix.gridNode1D 0 h (k.1 + 1)) :=
      ((Matrix.continuous_cellHat1D k i 0 h).fun_mul
        (Matrix.continuous_cellHat1D k j 0 h)).intervalIntegrable _ _
    rw [show (fun x ↦ Matrix.cellHat1D k i 0 h x * Matrix.cellHat1D k j 0 h x +
          η * Matrix.cellHatDeriv1D k i h * Matrix.cellHatDeriv1D k j h) =
        fun x ↦ Matrix.cellHat1D k i 0 h x * Matrix.cellHat1D k j 0 h x +
          η * (Matrix.cellHatDeriv1D k i h * Matrix.cellHatDeriv1D k j h) from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_add h1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ heq k, Finset.sum_add_distrib, ← Finset.mul_sum,
    Matrix.sum_integral_cellHat1D_mul, Matrix.sum_integral_cellHatDeriv1D_mul,
    smoothingGalerkinMatrix_apply]

/-- Global integral representation of `smoothingGalerkinMatrix` on `[0, (m + 1) * h]` for `0 < h`.
-/
theorem smoothingGalerkinMatrix_eq_integral (m : ℕ) {h : ℝ} (hh : 0 < h) (η : ℝ) (i j : Fin m) :
    (∫ x in 0..((m + 1 : ℝ) * h),
        (Matrix.hatFun1D (m := m) 0 h i x * Matrix.hatFun1D (m := m) 0 h j x +
          η * deriv (Matrix.hatFun1D (m := m) 0 h i) x *
            deriv (Matrix.hatFun1D (m := m) 0 h j) x)) =
      smoothingGalerkinMatrix m h η i j := by
  have hcell_eq : ∀ (k : Fin (m + 1)) {x : ℝ},
      x ∈ Set.Ioo (Matrix.gridNode1D 0 h k.1) (Matrix.gridNode1D 0 h (k.1 + 1)) →
      Matrix.hatFun1D (m := m) 0 h i x * Matrix.hatFun1D (m := m) 0 h j x +
        η * deriv (Matrix.hatFun1D (m := m) 0 h i) x *
          deriv (Matrix.hatFun1D (m := m) 0 h j) x =
      Matrix.cellHat1D k i 0 h x * Matrix.cellHat1D k j 0 h x +
        η * Matrix.cellHatDeriv1D k i h * Matrix.cellHatDeriv1D k j h := fun k x hx ↦ by
    have hd : ∀ l : Fin m, deriv (Matrix.hatFun1D (m := m) 0 h l) x = Matrix.cellHatDeriv1D k l h :=
      fun l ↦ ((Matrix.hasDerivAt_cellHat1D k l 0 h x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          Matrix.hatFun1D_eq_cellHat1D hh k l (Ioo_subset_Icc_self hy))).deriv
    rw [Matrix.hatFun1D_eq_cellHat1D hh k i (Ioo_subset_Icc_self hx),
      Matrix.hatFun1D_eq_cellHat1D hh k j (Ioo_subset_Icc_self hx), hd i, hd j]
  have hint : ∀ k : ℕ, k < m + 1 → IntervalIntegrable
      (fun x ↦ Matrix.hatFun1D (m := m) 0 h i x * Matrix.hatFun1D (m := m) 0 h j x +
        η * deriv (Matrix.hatFun1D (m := m) 0 h i) x *
          deriv (Matrix.hatFun1D (m := m) 0 h j) x) volume
      (Matrix.gridNode1D 0 h k) (Matrix.gridNode1D 0 h (k + 1)) := fun k hk ↦
    intervalIntegrable_congr_Ioo (Matrix.gridNode1D_mono 0 hh.le (Nat.le_succ k))
      ((((Matrix.continuous_cellHat1D ⟨k, hk⟩ i 0 h).mul
        (Matrix.continuous_cellHat1D ⟨k, hk⟩ j 0 h)).add continuous_const).intervalIntegrable _ _)
      fun x hx ↦ (hcell_eq ⟨k, hk⟩ hx).symm
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [Matrix.gridNode1D_zero, show Matrix.gridNode1D 0 h (m + 1) = (m + 1 : ℝ) * h by
    simp [Matrix.gridNode1D_def] ] at hsplit
  rw [← hsplit, ← Fin.sum_univ_eq_sum_range (f := fun k ↦
    ∫ x in Matrix.gridNode1D 0 h k..Matrix.gridNode1D 0 h (k + 1),
      (Matrix.hatFun1D (m := m) 0 h i x * Matrix.hatFun1D (m := m) 0 h j x +
        η * deriv (Matrix.hatFun1D (m := m) 0 h i) x *
          deriv (Matrix.hatFun1D (m := m) 0 h j) x))]
  have hcell : ∀ k : Fin (m + 1),
      (∫ x in Matrix.gridNode1D 0 h k.1..Matrix.gridNode1D 0 h (k.1 + 1),
        (Matrix.hatFun1D (m := m) 0 h i x * Matrix.hatFun1D (m := m) 0 h j x +
          η * deriv (Matrix.hatFun1D (m := m) 0 h i) x *
            deriv (Matrix.hatFun1D (m := m) 0 h j) x)) =
      ∫ x in Matrix.gridNode1D 0 h k.1..Matrix.gridNode1D 0 h (k.1 + 1),
        (Matrix.cellHat1D k i 0 h x * Matrix.cellHat1D k j 0 h x +
          η * Matrix.cellHatDeriv1D k i h * Matrix.cellHatDeriv1D k j h) := fun k ↦
    intervalIntegral_congr_Ioo (Matrix.gridNode1D_mono 0 hh.le (Nat.le_succ k.1))
      fun x hx ↦ hcell_eq k hx
  simp_rw [hcell]; exact smoothingGalerkinMatrix_eq_sum_cell_integral m h η i j

/-- Symmetry of `smoothingGalerkinMatrix`. -/
theorem isSymm_smoothingGalerkinMatrix (m : ℕ) (h η : ℝ) :
    (smoothingGalerkinMatrix m h η).IsSymm :=
  (Matrix.isSymm_p1Mass1D m h).add ((Matrix.isSymm_p1Stiffness1D m h).smul η)

/-- Positive definiteness of `smoothingGalerkinMatrix` when `0 < h` and `0 ≤ η`. -/
theorem posDef_smoothingGalerkinMatrix (m : ℕ) {h η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) :
    (smoothingGalerkinMatrix m h η).PosDef :=
  (Matrix.posDef_p1Mass1D m hh).add_posSemidef
    ((Matrix.posDef_p1Stiffness1D m hh).posSemidef.smul hη)

/-- Invertibility of `smoothingGalerkinMatrix` when `0 < h` and `0 ≤ η`. -/
theorem isUnit_smoothingGalerkinMatrix (m : ℕ) {h η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) :
    IsUnit (smoothingGalerkinMatrix m h η) :=
  (posDef_smoothingGalerkinMatrix m hh hη).isUnit

/-- Concrete $C^\infty$ smoothing solution $u(x) = x(1 - x)$ on $[0, 1]$. -/
def smoothingWitnessSol (x : ℝ) : ℝ := x * (1 - x)
theorem smoothingWitnessSol_def : smoothingWitnessSol = fun x : ℝ ↦ x * (1 - x) := (rfl)
@[simp, grind =] theorem smoothingWitnessSol_apply (x : ℝ) :
    smoothingWitnessSol x = x * (1 - x) := (rfl)

/-- Concrete forcing function $f(x) = x(1 - x) + 2 \cdot 10^{-4}$ matching `smoothingWitnessSol`.
-/
def smoothingWitnessRHS (x : ℝ) : ℝ := x * (1 - x) + 2 * (1e-4 : ℝ)
theorem smoothingWitnessRHS_def :
    smoothingWitnessRHS = fun x : ℝ ↦ x * (1 - x) + 2 * (1e-4 : ℝ) := (rfl)
@[simp, grind =] theorem smoothingWitnessRHS_apply (x : ℝ) :
    smoothingWitnessRHS x = x * (1 - x) + 2 * (1e-4 : ℝ) := (rfl)

private lemma deriv2_smoothingWitnessSol (x : ℝ) : deriv (deriv smoothingWitnessSol) x = -2 := by
  have hd : deriv smoothingWitnessSol = fun y : ℝ ↦ 1 - 2 * y := by
    ext y
    have h := (hasDerivAt_id y).fun_mul ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y))
    rw [show (fun i : ℝ ↦ id i * (1 - id i)) = smoothingWitnessSol from
      smoothingWitnessSol_def.symm] at h
    exact (h.congr_deriv (by simp only [id_eq]; ring)).deriv
  rw [hd]
  exact (((hasDerivAt_const x (1 : ℝ)).fun_sub
    ((hasDerivAt_id x).const_mul (2 : ℝ))).congr_deriv (by ring)).deriv

private lemma smoothingWitness_contDiff : ContDiff ℝ 2 smoothingWitnessSol := by
  rw [smoothingWitnessSol_def]; exact contDiff_id.mul (contDiff_const.sub contDiff_id)

private lemma smoothingWitnessRHS_contOn : ContinuousOn smoothingWitnessRHS (Set.Icc 0 1) := by
  rw [smoothingWitnessRHS_def]
  exact ((continuous_id.mul (continuous_const.sub continuous_id)).add continuous_const).continuousOn

/-- The $C^\infty$ witness `smoothingWitnessSol` satisfies `IsStrongSmoothingSol` for
`L = 1, η = 1e-4`. -/
theorem smoothingWitness_isStrong :
    IsStrongSmoothingSol 1 1e-4 smoothingWitnessRHS smoothingWitnessSol := by
  refine ⟨fun x _ ↦ smoothingWitness_contDiff.contDiffAt, fun x _ ↦ ?_⟩
  rw [deriv2_smoothingWitnessSol x, smoothingWitnessSol_apply, smoothingWitnessRHS_apply]; ring

/-- The $C^\infty$ witness `smoothingWitnessSol` satisfies `IsWeakSmoothingSol` for
`L = 1, η = 1e-4`. -/
theorem smoothingWitness_isWeak :
    IsWeakSmoothingSol 1 1e-4 smoothingWitnessRHS smoothingWitnessSol :=
  (isStrongSmoothingSol_iff_isWeakSmoothingSol one_pos smoothingWitnessRHS_contOn
    fun _ _ ↦ smoothingWitness_contDiff.contDiffAt).mp smoothingWitness_isStrong

/-- Left Dirichlet boundary value `smoothingWitnessSol 0 = 0`. -/
theorem smoothingWitness_bc_left : smoothingWitnessSol 0 = 0 := by simp

/-- Right Dirichlet boundary value `smoothingWitnessSol 1 = 0`. -/
theorem smoothingWitness_bc_right : smoothingWitnessSol 1 = 0 := by simp

/-- Optimality of `smoothingWitnessSol` for `smoothingEnergy 1 1e-4 smoothingWitnessRHS`. -/
theorem smoothingWitness_min_energy {v : ℝ → ℝ} (hvc : ContinuousOn v (Set.Icc 0 1))
    (hvd : ∀ x ∈ Set.Icc 0 1, DifferentiableAt ℝ v x)
    (hdvc : ContinuousOn (deriv v) (Set.Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    smoothingEnergy 1 1e-4 smoothingWitnessRHS smoothingWitnessSol ≤
      smoothingEnergy 1 1e-4 smoothingWitnessRHS v :=
  smoothingEnergy_min_of_isWeakSmoothingSol zero_le_one (by norm_num) smoothingWitnessRHS_contOn
    smoothingWitness_isWeak hvc hvd hdvc (by simpa using hv0) (by simpa using hv1)

end SmoothingOperator

end Papers.arxiv_2401_08814
