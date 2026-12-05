module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Wiegmann, "Multivalued
   Wess-Zumino-Novikov Functional and Chiral Anomaly in Hydrodynamics", arXiv:2403.19909 (v1),
   https://arxiv.org/abs/2403.19909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19909.Defs
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Helicity Current, Chiral Anomaly, and Level Quantization (`arXiv:2403.19909v1`)

Under standard Lean axioms, this module formalizes Sections 1–3 of `arXiv:2403.19909v1`:
3D helicity density `h^0 = p ⬝ᵥ curl3D p` (with Erratum 1 for `lowerIndex h 0`), gauge shifts
of `h^μ` and `I^μ` and Bianchi-based divergence-freeness (with Erratum 2), anomaly identities
for `h^μ`, `n^μ`, `Σ^μ`, and `j^μ` (with Erratum 3), even-dimensional `(d-1)`-forms, `(1+1)`-D
chiral boson divergence, exact Pontryagin integral vanishing, integrated particle-number vs.
helicity sign (Erratum 4), and level quantization `k ∈ ℤ`.
-/

public section

namespace Papers.arxiv_2403_19909

open PaperLib PaperLib.Dynamics MeasureTheory Set
open scoped ContDiff Manifold

/-! ### Internal calculus and antisymmetry helpers -/

section Helpers

private theorem sum_eq_zero_of_skew {ι : Type*} [Fintype ι] {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) : ∑ a : ι, ∑ b : ι, f a b = 0 := by
  linarith [show ∑ a : ι, ∑ b : ι, f a b = -∑ a : ι, ∑ b : ι, f a b by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ hf b a]

private theorem sum4_skew02 {f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hf : ∀ μ ν lam σ, f lam ν μ σ = f μ ν lam σ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν lam σ * f μ ν lam σ) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun ν _ ↦ by
    conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun σ _ ↦
      sum_eq_zero_of_skew fun μ lam ↦ by rw [leviCivita4_swap02 μ ν lam σ, hf]; ring

private theorem cdCoord {d : ℕ} (j : Fin d) : ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ x j) :=
  contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j

private theorem cd_diffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    DifferentiableAt ℝ f x :=
  (hf.differentiable (WithTop.coe_ne_zero.mpr (by decide))).differentiableAt

private theorem partialDeriv_coord_eq {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ y j) x = if i = j then 1 else 0 := by
  split_ifs with h; exacts [h ▸ partialDeriv_coord_self i x, partialDeriv_coord_of_ne h x]

private theorem contDiff_partialDeriv {n : ℕ} {m : WithTop ℕ∞} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (m + 1) f) (i : Fin n) : ContDiff ℝ m (partialDeriv i f) :=
  (show partialDeriv i f = fun x ↦ fderiv ℝ f x (Pi.single i (1 : ℝ)) from
    funext fun x ↦ partialDeriv_apply i f x) ▸
    (hf.fderiv_right (le_refl (m + 1))).clm_apply contDiff_const

private theorem contDiffAt_component {d n : ℕ} {m : WithTop ℕ∞} {f : (Fin d → ℝ) → Fin n → ℝ}
    {x : Fin d → ℝ} (hf : ContDiffAt ℝ m f x) (i : Fin n) :
    ContDiffAt ℝ m (fun y ↦ f y i) x := (contDiffAt_pi.mp hf) i

private theorem contDiff_component {d n : ℕ} {m : WithTop ℕ∞} {f : (Fin d → ℝ) → Fin n → ℝ}
    (hf : ContDiff ℝ m f) (i : Fin n) : ContDiff ℝ m (fun y ↦ f y i) := contDiff_pi.mp hf i

private theorem differentiableAt_helicityCurrent {π : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hπ : ContDiffAt ℝ 2 π x) : DifferentiableAt ℝ (helicityCurrent π) x := by
  rw [helicityCurrent_def, differentiableAt_pi]
  exact fun μ ↦ DifferentiableAt.fun_sum fun ν _ ↦ DifferentiableAt.fun_sum fun lam _ ↦
    DifferentiableAt.fun_sum fun σ _ ↦ (((contDiffAt_component hπ ν).differentiableAt
      (by norm_num)).mul (differentiableAt_partialDeriv (contDiffAt_component hπ σ) lam)).const_mul
      _

private theorem contDiff_helicityCurrent {m : WithTop ℕ∞} {π : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hπ : ContDiff ℝ (m + 1) π) : ContDiff ℝ m (helicityCurrent π) := by
  rw [helicityCurrent_def, contDiff_pi]
  exact fun μ ↦ ContDiff.sum fun ν _ ↦ ContDiff.sum fun lam _ ↦ ContDiff.sum fun σ _ ↦
    contDiff_const.mul (((contDiff_component hπ ν).of_le le_self_add).mul
      (contDiff_partialDeriv (contDiff_component hπ σ) lam))

private theorem div4_linear_comb {n V : (Fin 4 → ℝ) → Fin 4 → ℝ} (k : ℝ) {x : Fin 4 → ℝ}
    (hn : DifferentiableAt ℝ n x) (hV : DifferentiableAt ℝ V x) :
    div4 (fun y μ ↦ n y μ + (k / 2) * V y μ) x = div4 n x + (k / 2) * div4 V x := by
  rw [div4_def, show (fun y μ ↦ n y μ + (k / 2) * V y μ) = fun y ↦ n y + (k / 2) • V y from rfl,
    divergence_add (v := n) (w := fun y ↦ (k / 2) • V y) hn (hV.const_smul (k / 2)),
    divergence_const_smul, ← div4_def, ← div4_def]

private theorem dualTensor_curl4_apply (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (y : Fin 4 → ℝ)
    (μ ν : Fin 4) : dualTensor (curl4 A y) μ ν = ∑ lam : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν lam σ * partialDeriv lam (fun z ↦ A z σ) y := by
  rw [dualTensor_apply]
  have h2 : (∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ *
      partialDeriv σ (fun z ↦ A z lam) y) = -(∑ lam : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν lam σ * partialDeriv lam (fun z ↦ A z σ) y) := by
    rw [Finset.sum_comm]; simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [leviCivita4_swap23]; ring
  simp only [curl4_apply, mul_sub, Finset.sum_sub_distrib, h2]; ring

private theorem differentiableAt_dualTensor_curl4 {A : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hA : ContDiffAt ℝ 2 A x) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ dualTensor (curl4 A y) μ ν) x := by
  rw [show (fun y ↦ dualTensor (curl4 A y) μ ν) = fun y ↦ ∑ lam : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν lam σ * partialDeriv lam (fun z ↦ A z σ) y from
    funext fun y ↦ dualTensor_curl4_apply A y μ ν]
  exact DifferentiableAt.fun_sum fun lam _ ↦ DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_partialDeriv (contDiffAt_component hA σ) lam).const_mul _

private theorem dualContract_symm (A B : Fin 4 → Fin 4 → ℝ) :
    dualContract A B = dualContract B A := by
  simp only [dualContract_apply, dualTensor_apply, Finset.mul_sum]
  simp_rw [fun μ ↦ show (∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
        A μ ν * ((1 / 2 : ℝ) * (leviCivita4 μ ν lam σ * B lam σ))) =
      ∑ lam, ∑ σ, ∑ ν, A μ ν * ((1 / 2 : ℝ) * (leviCivita4 μ ν lam σ * B lam σ)) by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  exact Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun σ _ ↦
    Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
      rw [leviCivita4_swap_pairs μ ν lam σ]; ring

private theorem dualContract_add_left (A₁ A₂ B : Fin 4 → Fin 4 → ℝ) :
    dualContract (fun μ ν ↦ A₁ μ ν + A₂ μ ν) B = dualContract A₁ B + dualContract A₂ B := by
  simp only [dualContract_apply, add_mul, Finset.sum_add_distrib]

private theorem dualContract_add_right (A B₁ B₂ : Fin 4 → Fin 4 → ℝ) :
    dualContract A (fun μ ν ↦ B₁ μ ν + B₂ μ ν) = dualContract A B₁ + dualContract A B₂ := by
  rw [dualContract_symm, dualContract_add_left, dualContract_symm A B₁, dualContract_symm A B₂]

private theorem dualContract_curl4_eq (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ)
    (hT : ∀ μ ν, T ν μ = -T μ ν) (x : Fin 4 → ℝ) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, curl4 p x μ ν * T μ ν =
      2 * ∑ μ : Fin 4, ∑ ν : Fin 4, partialDeriv μ (fun y ↦ p y ν) x * T μ ν := by
  simp only [curl4_apply, sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ μ : Fin 4, ∑ ν : Fin 4, partialDeriv ν (fun y ↦ p y μ) x * T μ ν) =
      -(∑ μ : Fin 4, ∑ ν : Fin 4, partialDeriv μ (fun y ↦ p y ν) x * T μ ν) by
    rw [Finset.sum_comm]; simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by rw [hT μ ν]; ring]; ring

private theorem dualContract_curl4_self (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    dualContract (curl4 π x) (curl4 π x) =
      2 * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ *
        (partialDeriv μ (fun y ↦ π y ν) x * partialDeriv lam (fun y ↦ π y σ) x) := by
  rw [dualContract_apply, dualContract_curl4_eq π _ (dualTensor_antisymm (curl4 π x)) x]
  congr 1; simp_rw [dualTensor_curl4_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem sum_leviCivita4_zero (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 0 ν lam σ * f ν lam σ =
      f 1 2 3 - f 1 3 2 - f 2 1 3 + f 2 3 1 + f 3 1 2 - f 3 2 1 := by
  have h0132 : leviCivita4 0 1 3 2 = -1 := by rw [leviCivita4_swap23 0 1 2 3, leviCivita4_0123]
  have h0213 : leviCivita4 0 2 1 3 = -1 := by rw [leviCivita4_swap12 0 1 2 3, leviCivita4_0123]
  have h0231 : leviCivita4 0 2 3 1 = 1 := by rw [leviCivita4_swap23 0 2 1 3, h0213, neg_neg]
  have h0312 : leviCivita4 0 3 1 2 = 1 := by rw [leviCivita4_swap13 0 2 1 3, h0213, neg_neg]
  have h0321 : leviCivita4 0 3 2 1 = -1 := by rw [leviCivita4_swap13 0 1 2 3, leviCivita4_0123]
  simp only [Fin.sum_univ_four, leviCivita4_eq_zero_01, leviCivita4_eq_zero_02,
    leviCivita4_eq_zero_03, leviCivita4_eq_zero_12, leviCivita4_eq_zero_13, leviCivita4_eq_zero_23,
    leviCivita4_0123, h0132, h0213, h0231, h0312, h0321, zero_mul, one_mul, neg_one_mul,
    add_zero, zero_add]; ring

end Helpers

/-! ### 1. 3D helicity density and Erratum 1 -/

section Helicity3D

/-- Spatial 3-vector slice `p_i(t, y)` (`i = 1, 2, 3`) of a 4-covector field `p`. -/
def spatialVec (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (t : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  p ![t, y 0, y 1, y 2] i.succ

theorem spatialVec_def (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (t : ℝ) (y : Fin 3 → ℝ) :
    spatialVec p t y = fun i ↦ p ![t, y 0, y 1, y 2] i.succ := by rfl

@[simp] theorem spatialVec_apply (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (t : ℝ) (y : Fin 3 → ℝ)
    (i : Fin 3) : spatialVec p t y i = p ![t, y 0, y 1, y 2] i.succ := by rfl

private theorem partialDeriv_spatialVec (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (t : ℝ) (y : Fin 3 → ℝ)
    {σ : Fin 4} (hpσ : DifferentiableAt ℝ (fun z ↦ p z σ) ![t, y 0, y 1, y 2]) (i : Fin 3) :
    partialDeriv i (fun z : Fin 3 → ℝ ↦ p ![t, z 0, z 1, z 2] σ) y =
      partialDeriv i.succ (fun z ↦ p z σ) ![t, y 0, y 1, y 2] := by
  change partialDeriv i ((fun z ↦ p z σ) ∘ fun z ↦ ![t, z 0, z 1, z 2]) y = _
  rw [partialDeriv_comp_vec (g := fun z ↦ p z σ) (φ := fun z ↦ ![t, z 0, z 1, z 2]) hpσ
    (differentiableAt_pi.mpr fun k ↦ by fin_cases k; exacts [differentiableAt_const t,
      (differentiable_apply 0).differentiableAt, (differentiable_apply 1).differentiableAt,
      (differentiable_apply 2).differentiableAt]) i]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    partialDeriv_const, mul_zero, zero_add, partialDeriv_coord_eq]
  fin_cases i <;> norm_num

/-- Contravariant time component `h^0` equals the 3D helicity density `p ⬝ᵥ curl3D p`. -/
theorem helicityCurrent_zero_eq_dotProduct_curl3D {p : (Fin 4 → ℝ) → Fin 4 → ℝ} {t : ℝ}
    {y : Fin 3 → ℝ} (hp : DifferentiableAt ℝ p ![t, y 0, y 1, y 2]) :
    helicityCurrent p ![t, y 0, y 1, y 2] 0 =
      dotProduct (spatialVec p t y) (curl3D (spatialVec p t) y) := by
  have hs := fun {σ} i ↦ partialDeriv_spatialVec p t y (differentiableAt_pi.mp hp σ) i
  have h0 : (0 : Fin 3).succ = 1 := rfl
  have h1 : (1 : Fin 3).succ = 2 := rfl; have h2 : (2 : Fin 3).succ = 3 := rfl
  rw [helicityCurrent_apply, sum_leviCivita4_zero (fun ν lam σ ↦
      p ![t, y 0, y 1, y 2] ν * partialDeriv lam (fun z ↦ p z σ) ![t, y 0, y 1, y 2]),
    dotProduct, Fin.sum_univ_three, curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
  simp only [spatialVec_apply]
  rw [h0, h1, h2, hs 1, hs 2, hs 2, hs 0, hs 0, hs 1, h0, h1, h2]; ring

/-- Lowering index `0` under signature `(-, +, +, +)` negates `h^0`. -/
theorem lowerIndex_helicityCurrent_zero (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    lowerIndex (helicityCurrent p x) 0 = -helicityCurrent p x 0 := by
  simp only [lowerIndex_apply, minkowskiSign_zero, neg_one_mul]

/-- **Erratum 1**: `lowerIndex (helicityCurrent p x) 0 = -p ⬝ᵥ curl3D p ≠ +p ⬝ᵥ curl3D p`. -/
theorem erratum_helicity_lower_time_component :
    ∃ (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (t : ℝ) (y : Fin 3 → ℝ),
      ContDiff ℝ ∞ p ∧ lowerIndex (helicityCurrent p ![t, y 0, y 1, y 2]) 0 ≠
        dotProduct (spatialVec p t y) (curl3D (spatialVec p t) y) := by
  let p : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z ↦ ![0, 0, z 1, 1]
  have hps : ContDiff ℝ ∞ p := contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [contDiff_const, contDiff_const, cdCoord 1, contDiff_const]
  refine ⟨p, 0, 0, hps, ?_⟩
  rw [lowerIndex_helicityCurrent_zero, helicityCurrent_zero_eq_dotProduct_curl3D (cd_diffAt hps _),
    show spatialVec p 0 = fun z : Fin 3 → ℝ ↦ ![0, z 0, 1] from funext fun z ↦ funext fun i ↦ by
      fin_cases i <;> rfl, dotProduct, Fin.sum_univ_three, curl3D_apply_zero,
    curl3D_apply_one, curl3D_apply_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, partialDeriv_const, partialDeriv_coord_eq]; norm_num

end Helicity3D

/-! ### 2. Gauge transformation & Erratum 2 -/

section GaugeTransformation

/-- Gauge invariance of `curl4` under `π_μ ↦ π_μ + ∂_μ Θ` for `C²` `Θ`. -/
theorem curl4_add_partialDeriv {π : (Fin 4 → ℝ) → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hπ : DifferentiableAt ℝ π x) (hΘ : ContDiffAt ℝ 2 Θ x) (μ ν : Fin 4) :
    curl4 (fun y ρ ↦ π y ρ + partialDeriv ρ Θ y) x μ ν = curl4 π x μ ν := by
  rw [curl4_apply, curl4_apply,
    partialDeriv_add μ (differentiableAt_pi.mp hπ ν) (differentiableAt_partialDeriv hΘ ν),
    partialDeriv_add ν (differentiableAt_pi.mp hπ μ) (differentiableAt_partialDeriv hΘ μ),
    partialDeriv_comm hΘ μ ν]; ring

/-- Canonical 4-vorticity `Ω_{μν} = ∂_μ p_ν - ∂_ν p_μ + F_{μν}` equals `curl4 (p + A)`. -/
theorem vorticityTensor_canonical {p A : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : DifferentiableAt ℝ p x) (hA : DifferentiableAt ℝ A x) (μ ν : Fin 4) :
    vorticityTensor p (curl4 A) x μ ν = curl4 (fun y ρ ↦ p y ρ + A y ρ) x μ ν := by
  rw [vorticityTensor_apply, curl4_apply, curl4_apply, curl4_apply,
    partialDeriv_add μ (differentiableAt_pi.mp hp ν) (differentiableAt_pi.mp hA ν),
    partialDeriv_add ν (differentiableAt_pi.mp hp μ) (differentiableAt_pi.mp hA μ)]; ring

/-- Gauge shift of the canonical helicity current `h^μ` under `π_μ ↦ π_μ + ∂_μ Θ`. -/
theorem helicityCurrent_gauge_shift {π : (Fin 4 → ℝ) → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hπ : DifferentiableAt ℝ π x) (hΘ : ContDiffAt ℝ 2 Θ x) (μ : Fin 4) :
    helicityCurrent (fun y ρ ↦ π y ρ + partialDeriv ρ Θ y) x μ =
      helicityCurrent π x μ + ∑ ν : Fin 4, partialDeriv ν Θ x * dualTensor (curl4 π x) μ ν := by
  rw [helicityCurrent_apply, helicityCurrent_apply]
  have hskew : ∀ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν lam σ * partialDeriv lam (partialDeriv σ Θ) x = 0 := fun ν ↦
    sum_eq_zero_of_skew fun lam σ ↦ by
      rw [leviCivita4_swap23 μ ν lam σ, partialDeriv_comm hΘ σ lam]; ring
  simp_rw [fun ν lam σ ↦ show leviCivita4 μ ν lam σ * ((π x ν + partialDeriv ν Θ x) *
        partialDeriv lam (fun y ↦ π y σ + partialDeriv σ Θ y) x) =
      leviCivita4 μ ν lam σ * (π x ν * partialDeriv lam (fun y ↦ π y σ) x) +
      leviCivita4 μ ν lam σ * (partialDeriv ν Θ x * partialDeriv lam (fun y ↦ π y σ) x) +
      (π x ν + partialDeriv ν Θ x) *
        (leviCivita4 μ ν lam σ * partialDeriv lam (partialDeriv σ Θ) x) by
      rw [partialDeriv_add lam (differentiableAt_pi.mp hπ σ) (differentiableAt_partialDeriv hΘ σ)]
      ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, hskew, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1; exact Finset.sum_congr rfl fun ν _ ↦ by
    simp only [dualTensor_curl4_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Gauge shift of the Noether current `I^μ = n^μ + (k/2) h^μ` under `π_μ ↦ π_μ + ∂_μ Θ`. -/
theorem noetherCurrent_gauge_shift (n : (Fin 4 → ℝ) → Fin 4 → ℝ)
    {π : (Fin 4 → ℝ) → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ} (k : ℝ) {x : Fin 4 → ℝ}
    (hπ : DifferentiableAt ℝ π x) (hΘ : ContDiffAt ℝ 2 Θ x) (μ : Fin 4) :
    noetherCurrent n (fun y ρ ↦ π y ρ + partialDeriv ρ Θ y) k x μ =
      noetherCurrent n π k x μ +
        (k / 2) * ∑ ν : Fin 4, partialDeriv ν Θ x * dualTensor (curl4 π x) μ ν := by
  rw [noetherCurrent_apply, noetherCurrent_apply, helicityCurrent_gauge_shift hπ hΘ μ]; ring

/-- Bianchi identity `∑ μ, ∂_μ ({}^*F^{μν}) = 0` for `F = curl4 A`. -/
theorem div4_dualTensor_curl4_eq_zero {A : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hA : ContDiffAt ℝ 2 A x) (ν : Fin 4) :
    ∑ μ : Fin 4, partialDeriv μ (fun y ↦ dualTensor (curl4 A y) μ ν) x = 0 := by
  have hd := fun lam σ ↦ differentiableAt_partialDeriv (contDiffAt_component hA σ) lam
  simp_rw [fun μ : Fin 4 ↦ show partialDeriv μ (fun y ↦ dualTensor (curl4 A y) μ ν) x =
      ∑ lam, ∑ σ, leviCivita4 μ ν lam σ * partialDeriv μ (partialDeriv lam fun z ↦ A z σ) x by
    rw [show (fun y ↦ dualTensor (curl4 A y) μ ν) = fun y ↦ ∑ lam, ∑ σ, leviCivita4 μ ν lam σ *
        partialDeriv lam (fun z ↦ A z σ) y from funext fun y ↦ dualTensor_curl4_apply A y μ ν,
      partialDeriv_finset_sum Finset.univ μ fun lam _ ↦
        DifferentiableAt.fun_sum fun σ _ ↦ (hd lam σ).const_mul _]
    exact Finset.sum_congr rfl fun lam _ ↦ by
      rw [partialDeriv_finset_sum Finset.univ μ fun σ _ ↦ (hd lam σ).const_mul _]
      exact Finset.sum_congr rfl fun σ _ ↦ partialDeriv_const_mul μ (leviCivita4 μ ν lam σ) _ x]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_eq_zero fun σ _ ↦ sum_eq_zero_of_skew fun μ lam ↦ by
    rw [leviCivita4_swap02 μ ν lam σ, partialDeriv_comm (contDiffAt_component hA σ) lam μ]; ring

private theorem div4_mul_dualTensor_curl4 (c : ℝ) (g A : (Fin 4 → ℝ) → Fin 4 → ℝ)
    {x : Fin 4 → ℝ} (hg : ∀ ν, DifferentiableAt ℝ (fun y ↦ g y ν) x)
    (hA : ContDiffAt ℝ 2 A x) :
    div4 (fun y μ ↦ c * ∑ ν : Fin 4, g y ν * dualTensor (curl4 A y) μ ν) x =
      c * ∑ μ : Fin 4, ∑ ν : Fin 4,
        partialDeriv μ (fun y ↦ g y ν) x * dualTensor (curl4 A x) μ ν := by
  have hd := fun μ ν ↦ differentiableAt_dualTensor_curl4 hA μ ν
  rw [div4_apply]
  simp_rw [fun μ : Fin 4 ↦ show partialDeriv μ
      (fun y ↦ c * ∑ ν : Fin 4, g y ν * dualTensor (curl4 A y) μ ν) x =
      c * ∑ ν : Fin 4, (partialDeriv μ (fun y ↦ g y ν) x * dualTensor (curl4 A x) μ ν +
        g x ν * partialDeriv μ (fun y ↦ dualTensor (curl4 A y) μ ν) x) by
    rw [partialDeriv_const_mul, partialDeriv_finset_sum Finset.univ
      (f := fun ν y ↦ g y ν * dualTensor (curl4 A y) μ ν) μ fun ν _ ↦ (hg ν).mul (hd μ ν)]
    exact congrArg (c * ·) <| Finset.sum_congr rfl fun ν _ ↦ partialDeriv_mul μ (hg ν) (hd μ ν),
    ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [show (∑ μ : Fin 4, ∑ ν : Fin 4,
      g x ν * partialDeriv μ (fun y ↦ dualTensor (curl4 A y) μ ν) x) = 0 by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun ν _ ↦ by
      rw [← Finset.mul_sum, div4_dualTensor_curl4_eq_zero hA ν, mul_zero], add_zero]

/-- Local `C²` divergence-freeness of `(k / 2) * ∑ ν, ∂_ν Θ * dualTensor (curl4 π) μ ν`. -/
theorem div4_gauge_shift_eq_zero_at {π : (Fin 4 → ℝ) → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ}
    (k : ℝ) {x : Fin 4 → ℝ} (hπ : ContDiffAt ℝ 2 π x) (hΘ : ContDiffAt ℝ 2 Θ x) :
    div4 (fun y μ ↦ (k / 2) * ∑ ν : Fin 4, partialDeriv ν Θ y * dualTensor (curl4 π y) μ ν) x =
      0 := by
  rw [div4_mul_dualTensor_curl4 (k / 2) (fun y ν ↦ partialDeriv ν Θ y) π
    (fun ν ↦ differentiableAt_partialDeriv hΘ ν) hπ, sum_eq_zero_of_skew fun μ ν ↦ by
      rw [partialDeriv_comm hΘ ν μ, dualTensor_antisymm (curl4 π x) μ ν]; ring, mul_zero]

/-- Global `C²` divergence-freeness of the gauge shift. -/
theorem div4_gauge_shift_eq_zero {π : (Fin 4 → ℝ) → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ}
    (k : ℝ) (hπ : ContDiff ℝ 2 π) (hΘ : ContDiff ℝ 2 Θ) (x : Fin 4 → ℝ) :
    div4 (fun y μ ↦ (k / 2) * ∑ ν : Fin 4, partialDeriv ν Θ y * dualTensor (curl4 π y) μ ν) x =
      0 := div4_gauge_shift_eq_zero_at k hπ.contDiffAt hΘ.contDiffAt

/-- **Erratum 2**: the Noether current gauge shift has coefficient `k / 2`, not `k`. -/
theorem erratum_noether_gauge_shift_coeff :
    ∃ (n π : (Fin 4 → ℝ) → Fin 4 → ℝ) (Θ : (Fin 4 → ℝ) → ℝ) (k : ℝ) (x : Fin 4 → ℝ)
      (μ : Fin 4), ContDiff ℝ ∞ n ∧ ContDiff ℝ ∞ π ∧ ContDiff ℝ ∞ Θ ∧ k = 1 ∧
        noetherCurrent n (fun y ρ ↦ π y ρ + partialDeriv ρ Θ y) k x μ ≠
          noetherCurrent n π k x μ +
            k * ∑ ν : Fin 4, partialDeriv ν Θ x * dualTensor (curl4 π x) μ ν := by
  let π : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![0, 0, 0, y 2]
  have hπs : ContDiff ℝ ∞ π := contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [contDiff_const, contDiff_const, contDiff_const, cdCoord 2]
  refine ⟨fun _ _ ↦ 0, π, fun y ↦ y 1, 1, 0, 0, contDiff_const, hπs, cdCoord 1, rfl, ?_⟩
  rw [noetherCurrent_gauge_shift _ 1 (cd_diffAt hπs 0)
      ((cdCoord 1).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) 0,
    Fin.sum_univ_four, partialDeriv_coord_eq, partialDeriv_coord_eq, partialDeriv_coord_eq,
    partialDeriv_coord_eq, show dualTensor (curl4 π 0) 0 1 = 1 by
      rw [dualTensor_curl4_apply]; simp only [Fin.sum_univ_four, π, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, partialDeriv_const, partialDeriv_coord_eq]; norm_num]; norm_num

end GaugeTransformation

/-! ### 3. Anomaly identities & Erratum 3 -/

section AnomalyIdentities

/-- Divergence of the canonical helicity current: `∂_μ h^μ = (1 / 2) Ω_{μν} {}^*Ω^{μν}`. -/
theorem div4_helicityCurrent {π : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hπ : ContDiffAt ℝ 2 π x) :
    div4 (helicityCurrent π) x = (1 / 2 : ℝ) * dualContract (curl4 π x) (curl4 π x) := by
  rw [div4_apply]
  have hν := fun ν ↦ (contDiffAt_component hπ ν).differentiableAt (by norm_num)
  have hσ := fun lam σ ↦ differentiableAt_partialDeriv (contDiffAt_component hπ σ) lam
  have hd : ∀ μ ν lam σ : Fin 4, DifferentiableAt ℝ
      (fun y ↦ leviCivita4 μ ν lam σ * (π y ν * partialDeriv lam (fun z ↦ π z σ) y)) x :=
    fun μ ν lam σ ↦ ((hν ν).mul (hσ lam σ)).const_mul _
  simp_rw [fun μ : Fin 4 ↦ show partialDeriv μ (fun y ↦ helicityCurrent π y μ) x =
      ∑ ν, ∑ lam, ∑ σ, leviCivita4 μ ν lam σ * (partialDeriv μ (fun y ↦ π y ν) x *
        partialDeriv lam (fun y ↦ π y σ) x +
        π x ν * partialDeriv μ (partialDeriv lam (fun y ↦ π y σ)) x) by
    rw [show (fun y ↦ helicityCurrent π y μ) = fun y ↦ ∑ ν, ∑ lam, ∑ σ, leviCivita4 μ ν lam σ *
        (π y ν * partialDeriv lam (fun z ↦ π z σ) y) from
      funext fun y ↦ helicityCurrent_apply π y μ,
      partialDeriv_finset_sum Finset.univ μ fun ν _ ↦
        DifferentiableAt.fun_sum fun lam _ ↦ DifferentiableAt.fun_sum fun σ _ ↦ hd μ ν lam σ]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [partialDeriv_finset_sum Finset.univ μ fun lam _ ↦
        DifferentiableAt.fun_sum fun σ _ ↦ hd μ ν lam σ]
      exact Finset.sum_congr rfl fun lam _ ↦ by
        rw [partialDeriv_finset_sum Finset.univ μ fun σ _ ↦ hd μ ν lam σ]
        exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [partialDeriv_const_mul, partialDeriv_mul μ (hν ν) (hσ lam σ)],
    mul_add, Finset.sum_add_distrib]
  rw [add_comm, sum4_skew02 fun μ ν lam σ ↦ by
      rw [partialDeriv_comm (contDiffAt_component hπ σ) lam μ],
    zero_add, dualContract_curl4_self π x]; ring

/-- **Erratum 3**: `div4 (helicityCurrent π) x = (1 / 2) Ω_{μν} {}^*Ω^{μν}`, refuting `1 / 4`. -/
theorem erratum_div4_helicity_coeff :
    ∃ (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ), ContDiff ℝ ∞ π ∧
      div4 (helicityCurrent π) x ≠ (1 / 4 : ℝ) * dualContract (curl4 π x) (curl4 π x) := by
  let π : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![-y 1, 0, -y 3, 0]
  have hπs : ContDiff ℝ ∞ π := contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [(cdCoord 1).neg, contDiff_const, (cdCoord 3).neg, contDiff_const]
  refine ⟨π, 0, hπs, ?_⟩
  rw [div4_helicityCurrent (hπs.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hpd : ∀ a b : Fin 4, partialDeriv a (fun y ↦ π y b) 0 =
      (if a = 1 ∧ b = 0 then -1 else 0) + (if a = 3 ∧ b = 2 then -1 else 0) := fun a b ↦ by
    fin_cases b <;> first
    | (change partialDeriv a (fun _ ↦ (0 : ℝ)) 0 = _; rw [partialDeriv_const]
       fin_cases a <;> norm_num)
    | (change partialDeriv a (fun y ↦ -y 1) 0 = _; rw [partialDeriv_neg, partialDeriv_coord_eq]
       fin_cases a <;> norm_num)
    | (change partialDeriv a (fun y ↦ -y 3) 0 = _; rw [partialDeriv_neg, partialDeriv_coord_eq]
       fin_cases a <;> norm_num)
  have hdc : dualContract (curl4 π 0) (curl4 π 0) = 4 := by
    rw [dualContract_curl4_self]; simp_rw [hpd, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte,
      add_zero, zero_add, mul_zero, zero_mul, leviCivita4_eq_zero_02]
    rw [leviCivita4_swap_pairs 1 0 3 2, leviCivita4_swap01 0 1 3 2,
      leviCivita4_swap23 0 1 2 3, leviCivita4_0123]; ring
  rw [hdc]; norm_num

/-- Particle production anomaly: `∂_μ n^μ = -(k/2) ∂_μ h^μ = -(k/4) Ω_{μν} {}^*Ω^{μν}`. -/
theorem particle_production_anomaly {n π : (Fin 4 → ℝ) → Fin 4 → ℝ} (k : ℝ) {x : Fin 4 → ℝ}
    (hn : DifferentiableAt ℝ n x) (hπ : ContDiffAt ℝ 2 π x)
    (hcons : div4 (noetherCurrent n π k) x = 0) :
    div4 n x = -(k / 2) * div4 (helicityCurrent π) x ∧
      div4 n x = -(k / 4) * dualContract (curl4 π x) (curl4 π x) := by
  have h1 : div4 n x = -(k / 2) * div4 (helicityCurrent π) x := by
    have hI := div4_linear_comb k hn (differentiableAt_helicityCurrent hπ)
    rw [show (fun y μ ↦ n y μ + (k / 2) * helicityCurrent π y μ) = noetherCurrent n π k from
      funext fun y ↦ funext fun μ ↦ (noetherCurrent_apply n π k y μ).symm, hcons] at hI; linarith
  exact ⟨h1, by rw [h1, div4_helicityCurrent hπ]; ring⟩

/-- Exact decomposition `I^μ = j^μ + (k/2) ε^{μνλσ}[∂_λ(A_ν p_σ) + A_ν ∂_λ A_σ]` for
`π = p + A`. -/
theorem noetherCurrent_eq_gaugeInvariantCurrent_add (n : (Fin 4 → ℝ) → Fin 4 → ℝ)
    {p A : (Fin 4 → ℝ) → Fin 4 → ℝ} (k : ℝ) {x : Fin 4 → ℝ}
    (hp : DifferentiableAt ℝ p x) (hA : DifferentiableAt ℝ A x) (μ : Fin 4) :
    noetherCurrent n (fun y ρ ↦ p y ρ + A y ρ) k x μ =
      gaugeInvariantCurrent n p (curl4 A) k x μ +
        (k / 2) * ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ *
          (partialDeriv lam (fun y ↦ A y ν * p y σ) x +
            A x ν * partialDeriv lam (fun y ↦ A y σ) x) := by
  rw [noetherCurrent_apply, gaugeInvariantCurrent_apply, helicityCurrent_apply,
    kineticHelicity_apply, add_assoc, ← mul_add (k / 2)]; congr 2
  have hdiff := fun ν lam σ ↦
    partialDeriv_mul lam (differentiableAt_pi.mp hA ν) (differentiableAt_pi.mp hp σ)
  have hadd := fun lam σ ↦
    partialDeriv_add lam (differentiableAt_pi.mp hp σ) (differentiableAt_pi.mp hA σ)
  have hcyc : (∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ *
        (partialDeriv lam (fun y ↦ A y ν) x * p x σ)) = ∑ ν, ∑ lam, ∑ σ,
      leviCivita4 μ ν lam σ * (p x ν * partialDeriv σ (fun y ↦ A y lam) x) := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun lam _ ↦
      Finset.sum_congr rfl fun σ _ ↦ by
        rw [leviCivita4_swap23 μ lam ν σ, leviCivita4_swap12 μ ν lam σ]; ring
  simp_rw [hdiff, hadd, curl4_apply, add_mul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]; linarith

private theorem differentiableAt_kineticHelicity {p A : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hp : ContDiffAt ℝ 2 p x) (hA : ContDiffAt ℝ 2 A x) :
    DifferentiableAt ℝ (kineticHelicity p (curl4 A)) x := by
  rw [kineticHelicity_def, differentiableAt_pi]
  exact fun μ ↦ DifferentiableAt.fun_sum fun ν _ ↦ DifferentiableAt.fun_sum fun lam _ ↦
    DifferentiableAt.fun_sum fun σ _ ↦ (((contDiffAt_component hp ν).differentiableAt
      (by norm_num)).mul ((differentiableAt_partialDeriv (contDiffAt_component hp σ) lam).add
        (by rw [show (fun y ↦ curl4 A y lam σ) = fun y ↦ partialDeriv lam (fun z ↦ A z σ) y -
              partialDeriv σ (fun z ↦ A z lam) y from funext fun y ↦ curl4_apply A y lam σ]
            exact (differentiableAt_partialDeriv (contDiffAt_component hA σ) lam).sub
              (differentiableAt_partialDeriv (contDiffAt_component hA lam) σ)))).const_mul _

/-- Exact divergence identity: `2 ∂_μ Σ^μ = Ω_{μν} {}^*Ω^{μν} - F_{μν} {}^*F^{μν}`. -/
theorem two_mul_div4_kineticHelicity {p A : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p x) (hA : ContDiffAt ℝ 2 A x) :
    2 * div4 (kineticHelicity p (curl4 A)) x =
      dualContract (vorticityTensor p (curl4 A) x) (vorticityTensor p (curl4 A) x) -
        dualContract (curl4 A x) (curl4 A x) := by
  let K : (Fin 4 → ℝ) → Fin 4 → ℝ :=
    fun y μ ↦ 2 * ∑ ν : Fin 4, p y ν * dualTensor (curl4 A y) μ ν
  have hKdiff : DifferentiableAt ℝ K x := differentiableAt_pi.mpr fun μ ↦
    (DifferentiableAt.fun_sum fun ν _ ↦ ((contDiffAt_component hp ν).differentiableAt
      (by norm_num)).mul (differentiableAt_dualTensor_curl4 hA μ ν)).const_mul 2
  have hsplit : kineticHelicity p (curl4 A) = fun y ↦ helicityCurrent p y + K y := by
    ext y μ; rw [kineticHelicity_apply, Pi.add_apply, helicityCurrent_apply]
    simp only [K, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun ν _ ↦ by
      simp only [dualTensor_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show div4 (kineticHelicity p (curl4 A)) x = div4 (helicityCurrent p) x + div4 K x by
      rw [div4_def, hsplit, divergence_add (differentiableAt_helicityCurrent hp) hKdiff,
        ← div4_def, ← div4_def],
    div4_helicityCurrent hp, show div4 K x = dualContract (curl4 p x) (curl4 A x) from by
      rw [div4_mul_dualTensor_curl4 2 p A
          (fun ν ↦ (contDiffAt_component hp ν).differentiableAt (by norm_num)) hA,
        dualContract_apply, dualContract_curl4_eq p _ (dualTensor_antisymm (curl4 A x)) x],
    show vorticityTensor p (curl4 A) x = fun μ ν ↦ curl4 p x μ ν + curl4 A x μ ν from
      funext fun μ ↦ funext fun ν ↦ vorticityTensor_apply p (curl4 A) x μ ν,
    dualContract_add_left, dualContract_add_right, dualContract_add_right,
    dualContract_symm (curl4 A x) (curl4 p x)]; ring

/-- Traditional chiral anomaly: `∂_μ j^μ = -(k / 4) F_{μν} {}^*F^{μν}` for `F = curl4 A`. -/
theorem chiral_anomaly_gaugeInvariantCurrent {n p A : (Fin 4 → ℝ) → Fin 4 → ℝ} (k : ℝ)
    {x : Fin 4 → ℝ} (hn : DifferentiableAt ℝ n x) (hp : ContDiffAt ℝ 2 p x)
    (hA : ContDiffAt ℝ 2 A x)
    (hcons : div4 (noetherCurrent n (fun y ρ ↦ p y ρ + A y ρ) k) x = 0) :
    div4 (gaugeInvariantCurrent n p (curl4 A) k) x =
      -(k / 4) * dualContract (curl4 A x) (curl4 A x) := by
  have hprod := (particle_production_anomaly k hn (hp.add hA) hcons).2
  rw [show curl4 (fun x ↦ p x + A x) x = vorticityTensor p (curl4 A) x from funext fun μ ↦
    funext fun ν ↦ (vorticityTensor_canonical (hp.differentiableAt (by norm_num))
      (hA.differentiableAt (by norm_num)) μ ν).symm] at hprod
  have hdivK : div4 (kineticHelicity p (curl4 A)) x = (1 / 2 : ℝ) *
      (dualContract (vorticityTensor p (curl4 A) x) (vorticityTensor p (curl4 A) x) -
        dualContract (curl4 A x) (curl4 A x)) := by linarith [two_mul_div4_kineticHelicity hp hA]
  rw [show gaugeInvariantCurrent n p (curl4 A) k =
      fun y μ ↦ n y μ + (k / 2) * kineticHelicity p (curl4 A) y μ from
    funext fun y ↦ funext fun μ ↦ gaugeInvariantCurrent_apply n p (curl4 A) k y μ,
    div4_linear_comb k hn (differentiableAt_kineticHelicity hp hA), hprod, hdivK]; ring

end AnomalyIdentities

/-! ### 4. Even-dimensional `(d-1)`-form, `(1+1)`-D chiral boson, and Pontryagin integral -/

section DifferentialForms

/-- Even-dimensional `(d-1)`-form `(k / m!) p ∧ (dp)^{m - 1}` for `m = d / 2`. -/
noncomputable def anomalousCurrentForm {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] (k : ℝ) (m : ℕ) (p : TauCeti.SmoothForm I M ℝ 1) :
    TauCeti.SmoothForm I M ℝ (1 + 2 * (m - 1)) :=
  (k / (Nat.factorial m : ℝ)) •
    TauCeti.SmoothForm.wedge p ((TauCeti.mextDerivₗ I 1 p).wedgePow (m - 1))

theorem anomalousCurrentForm_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] (k : ℝ) (m : ℕ) (p : TauCeti.SmoothForm I M ℝ 1) :
    anomalousCurrentForm k m p = (k / (Nat.factorial m : ℝ)) •
      TauCeti.SmoothForm.wedge p ((TauCeti.mextDerivₗ I 1 p).wedgePow (m - 1)) := by rfl

private theorem wedgePow_zero_apply_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {q : ℕ} (form : TauCeti.SmoothForm I M ℝ q) (x : M) :
    (form.wedgePow 0).1 x 0 = 1 := by
  rw [TauCeti.SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply]

/-- For `m = 1` (`d = 2`), `anomalousCurrentForm k 1 p = k • p`. -/
theorem anomalousCurrentForm_one {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] (k : ℝ) (p : TauCeti.SmoothForm I M ℝ 1) :
    anomalousCurrentForm k 1 p = k • p := by
  rw [anomalousCurrentForm_def, Nat.factorial_one, Nat.cast_one, div_one]
  congr 1; apply TauCeti.SmoothBundleForm.ext; intro x v
  rw [TauCeti.SmoothForm.wedge_apply_zero_right, wedgePow_zero_apply_zero, mul_one]

private theorem wedgePow_one_twoForm {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (form : TauCeti.SmoothForm I M ℝ 2) : form.wedgePow 1 = form := by
  rw [TauCeti.SmoothForm.wedgePow_succ form 0]
  apply TauCeti.SmoothBundleForm.ext; intro x v
  change (TauCeti.SmoothForm.wedge (form.wedgePow 0) form).1 x v = form.1 x v
  rw [TauCeti.SmoothForm.wedge_comm, TauCeti.SmoothForm.wedge_apply_zero_right,
    wedgePow_zero_apply_zero, mul_one]
  simp only [mul_zero, zero_mul, pow_zero, one_smul]; rfl

/-- For `m = 2` (`d = 4`), `anomalousCurrentForm k 2 p = (k / 2) • (p ∧ dp)`. -/
theorem anomalousCurrentForm_two {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] (k : ℝ) (p : TauCeti.SmoothForm I M ℝ 1) :
    anomalousCurrentForm k 2 p =
      (k / 2 : ℝ) • TauCeti.SmoothForm.wedge p (TauCeti.mextDerivₗ I 1 p) := by
  rw [anomalousCurrentForm_def]; change (k / ((2 : ℕ).factorial : ℝ)) •
    TauCeti.SmoothForm.wedge p ((TauCeti.mextDerivₗ I 1 p).wedgePow 1) = _
  rw [wedgePow_one_twoForm (TauCeti.mextDerivₗ I 1 p)]; norm_num

/-- Exterior derivative of `anomalousCurrentForm k 2 p` is `(k / 2) • (dp ∧ dp)`. -/
theorem mextDerivₗ_anomalousCurrentForm_two {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] (k : ℝ) (p : TauCeti.SmoothForm I M ℝ 1) :
    TauCeti.mextDerivₗ I 3 (anomalousCurrentForm k 2 p) = (k / 2 : ℝ) •
      TauCeti.SmoothForm.wedge (TauCeti.mextDerivₗ I 1 p) (TauCeti.mextDerivₗ I 1 p) := by
  rw [anomalousCurrentForm_two, TauCeti.SmoothForm.mextDerivₗ_smul,
    TauCeti.SmoothForm.mextDerivₗ_wedge (I := I) (k := 1) (l := 2) p (TauCeti.mextDerivₗ I 1 p),
    show TauCeti.mextDerivₗ I 2 (TauCeti.mextDerivₗ I 1 p) = 0 from by
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
        congrArg (fun L ↦ L p) (TauCeti.mextDerivₗ_comp_mextDerivₗ I (M := M) (F := ℝ) 1),
    map_zero, map_zero, smul_zero, add_zero]; congr 1

/-- 2D coordinate divergence `∂_μ J^μ` on `Fin 2 → ℝ`. -/
noncomputable def div2 (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) : ℝ := divergence J x

theorem div2_def (J : (Fin 2 → ℝ) → Fin 2 → ℝ) : div2 J = divergence J := by rfl

@[simp] theorem div2_apply (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    div2 J x = ∑ μ : Fin 2, partialDeriv μ (fun y ↦ J y μ) x := by
  rw [div2_def, divergence_def]

/-- Divergence of the `(1+1)`-D chiral boson Noether current `I^μ = n^μ + k ε^{μν} p_ν`. -/
theorem div2_chiralCurrent2D {n p : (Fin 2 → ℝ) → Fin 2 → ℝ} (k : ℝ) {x : Fin 2 → ℝ}
    (hn : DifferentiableAt ℝ n x) (hp : DifferentiableAt ℝ p x) :
    div2 (chiralCurrent2D n p k) x = div2 n x +
      k * (partialDeriv 0 (fun y ↦ p y 1) x - partialDeriv 1 (fun y ↦ p y 0) x) := by
  rw [div2_apply, div2_apply]
  have hterm : ∀ μ : Fin 2, partialDeriv μ (fun y ↦ chiralCurrent2D n p k y μ) x =
      partialDeriv μ (fun y ↦ n y μ) x +
        k * ∑ ν : Fin 2, leviCivita2 μ ν * partialDeriv μ (fun y ↦ p y ν) x := fun μ ↦ by
    have hpν := fun ν ↦ differentiableAt_pi.mp hp ν
    rw [show (fun y ↦ chiralCurrent2D n p k y μ) = fun y ↦ n y μ + k * ∑ ν, leviCivita2 μ ν * p y ν
        from funext fun y ↦ chiralCurrent2D_apply n p k y μ,
      partialDeriv_add μ (differentiableAt_pi.mp hn μ)
        ((DifferentiableAt.fun_sum fun ν _ ↦ (hpν ν).const_mul _).const_mul k),
      partialDeriv_const_mul, partialDeriv_finset_sum Finset.univ μ fun ν _ ↦ (hpν ν).const_mul _]
    congr 2; exact Finset.sum_congr rfl fun ν _ ↦ partialDeriv_const_mul μ (leviCivita2 μ ν) _ x
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Fin.sum_univ_two,
    leviCivita2_zero_zero, leviCivita2_zero_one, leviCivita2_one_zero, leviCivita2_one_one]; ring

/-- **Vanishing of exact Pontryagin integral**: on a closed oriented 4-manifold, if `Ω = dπ`
globally, then `∫ Ω ∧ Ω = 0`. -/
theorem pontryagin_integral_exact_eq_zero {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (π : TauCeti.SmoothForm I M ℝ 1) : TauCeti.integralTopForm o
      (TauCeti.SmoothForm.wedge (TauCeti.mextDerivₗ I 1 π) (TauCeti.mextDerivₗ I 1 π) :
        TauCeti.RoughForm I M ℝ 4) = 0 := by
  let φ : TauCeti.SmoothForm I M ℝ 3 := TauCeti.SmoothForm.wedge π (TauCeti.mextDerivₗ I 1 π)
  have h3 : TauCeti.mextDerivₗ I 3 φ =
      TauCeti.SmoothForm.wedge (TauCeti.mextDerivₗ I 1 π) (TauCeti.mextDerivₗ I 1 π) := by
    simpa only [anomalousCurrentForm_two, show (2 : ℝ) / 2 = 1 by norm_num, one_smul] using
      mextDerivₗ_anomalousCurrentForm_two (I := I) 2 π
  rw [show (TauCeti.SmoothForm.wedge (TauCeti.mextDerivₗ I 1 π) (TauCeti.mextDerivₗ I 1 π) :
      TauCeti.RoughForm I M ℝ 4) = TauCeti.mextDeriv φ.1 by rw [← h3, TauCeti.mextDerivₗ_apply]]
  exact TauCeti.integralTopForm_mextDeriv_eq_zero o
    (φ.isSmoothForm.of_le (WithTop.coe_le_coe.mpr le_top)) (_root_.isClosed_tsupport _).isCompact

end DifferentialForms

/-! ### 5. Semiclassical quantization -/

section Quantization

/-- Total particle number `N(t) = ∫ n^0(t, y) d³y` at time slice `t`. -/
noncomputable def totalParticleNumber (n : (Fin 4 → ℝ) → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  ∫ y : Fin 3 → ℝ, n ![t, y 0, y 1, y 2] 0

theorem totalParticleNumber_def (n : (Fin 4 → ℝ) → Fin 4 → ℝ) :
    totalParticleNumber n = fun t ↦ ∫ y : Fin 3 → ℝ, n ![t, y 0, y 1, y 2] 0 := by rfl

@[simp] theorem totalParticleNumber_apply (n : (Fin 4 → ℝ) → Fin 4 → ℝ) (t : ℝ) :
    totalParticleNumber n t = ∫ y : Fin 3 → ℝ, n ![t, y 0, y 1, y 2] 0 := by rfl

/-- Total fluid helicity `H(t) = ∫ h^0(t, y) d³y` at time slice `t`. -/
noncomputable def totalHelicity (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  ∫ y : Fin 3 → ℝ, helicityCurrent π ![t, y 0, y 1, y 2] 0

theorem totalHelicity_def (π : (Fin 4 → ℝ) → Fin 4 → ℝ) :
    totalHelicity π = fun t ↦ ∫ y : Fin 3 → ℝ, helicityCurrent π ![t, y 0, y 1, y 2] 0 := by rfl

@[simp] theorem totalHelicity_apply (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (t : ℝ) :
    totalHelicity π t = ∫ y : Fin 3 → ℝ, helicityCurrent π ![t, y 0, y 1, y 2] 0 := by rfl

/-- On differentiable 4-momenta, `totalHelicity π t = ∫ (π ⬝ᵥ curl3D π) d³y`. -/
theorem totalHelicity_eq_integral_dotProduct_curl3D {π : (Fin 4 → ℝ) → Fin 4 → ℝ} {t : ℝ}
    (hπ : ∀ y : Fin 3 → ℝ, DifferentiableAt ℝ π ![t, y 0, y 1, y 2]) :
    totalHelicity π t =
      ∫ y : Fin 3 → ℝ, dotProduct (spatialVec π t y) (curl3D (spatialVec π t) y) := by
  rw [totalHelicity_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    helicityCurrent_zero_eq_dotProduct_curl3D (hπ y))

private theorem integrable_slice_of_box {g : (Fin 4 → ℝ) → Fin 4 → ℝ} (hg : Continuous g)
    {c d : Fin 3 → ℝ} (t : ℝ) (hvan : ∀ y ∉ Set.Icc c d, g ![t, y 0, y 1, y 2] 0 = 0) :
    Integrable (fun y : Fin 3 → ℝ ↦ g ![t, y 0, y 1, y 2] 0) :=
  (integrableOn_iff_integrable_of_support_subset (s := Set.Icc c d) fun y hy ↦ by
    by_contra hyF; rw [Function.mem_support, hvan y hyF] at hy; exact hy rfl).mp
    (((continuous_apply 0).comp (hg.comp (continuous_pi_iff.mpr fun j ↦ by
      fin_cases j; exacts [continuous_const, continuous_apply 0, continuous_apply 1,
        continuous_apply 2]))).continuousOn.integrableOn_Icc)

/-- Particle number change `ΔN = -(k/2) ΔH` for spatially compactly supported conserved
Noether current `div4 (noetherCurrent n π k) = 0`. -/
theorem delta_particleNumber_eq_neg_half_k_delta_helicity
    (n π : (Fin 4 → ℝ) → Fin 4 → ℝ) (k t₀ t₁ : ℝ) (ht : t₀ ≤ t₁)
    (hn : ContDiff ℝ 1 n) (hπ : ContDiff ℝ 2 π)
    (hsupp : ∃ K : Set (Fin 3 → ℝ), IsCompact K ∧ ∀ t ∈ Set.Icc t₀ t₁, ∀ y ∉ K,
      n ![t, y 0, y 1, y 2] = 0 ∧ helicityCurrent π ![t, y 0, y 1, y 2] = 0)
    (hcons : ∀ x, div4 (noetherCurrent n π k) x = 0) :
    totalParticleNumber n t₁ - totalParticleNumber n t₀ =
      -(k / 2) * (totalHelicity π t₁ - totalHelicity π t₀) := by
  obtain ⟨K, hK, hKsupp⟩ := hsupp
  obtain ⟨R, hRpos, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : Fin 3 → ℝ)
  let a : Fin 4 → ℝ := ![t₀, -R, -R, -R]; let b : Fin 4 → ℝ := ![t₁, R, R, R]
  have hR : -R ≤ R := by linarith
  have hI : ContDiff ℝ 1 (noetherCurrent n π k) :=
    (show noetherCurrent n π k = fun x μ ↦ n x μ + (k / 2) * helicityCurrent π x μ from
      funext fun x ↦ funext fun μ ↦ noetherCurrent_apply n π k x μ) ▸ contDiff_pi.mpr fun μ ↦
      (contDiff_component hn μ).add
        (contDiff_const.mul (contDiff_component (contDiff_helicityCurrent (m := 1) hπ) μ))
  let f : Fin 4 → (Fin 4 → ℝ) → ℝ := fun μ x ↦ noetherCurrent n π k x μ
  have hsum0 : ∀ x : Fin 4 → ℝ, (∑ μ : Fin 4, fderiv ℝ (f μ) x (Pi.single μ (1 : ℝ))) = 0 :=
    fun x ↦ by rw [show (∑ μ : Fin 4, fderiv ℝ (f μ) x (Pi.single μ (1 : ℝ))) =
      div4 (noetherCurrent n π k) x from by rw [div4_apply]; exact Finset.sum_congr rfl fun μ _ ↦
        (partialDeriv_apply μ (f μ) x).symm, hcons x]
  have hdivthm := integral_divergence_of_hasFDerivAt_off_countable' a b
    (fun i ↦ by fin_cases i; exacts [ht, hR, hR, hR]) f (fun μ x ↦ fderiv ℝ (f μ) x) ∅
    countable_empty (fun μ ↦ (contDiff_component hI μ).continuous.continuousOn)
    (fun x _ μ ↦ ((contDiff_component hI μ).differentiable one_ne_zero x).hasFDerivAt)
    (by simp_rw [hsum0]; exact integrableOn_zero)
  simp_rw [hsum0, MeasureTheory.integral_zero] at hdivthm
  have hspatial : ∀ μ : Fin 4, μ ≠ 0 →
      ((∫ y in Set.Icc (a ∘ μ.succAbove) (b ∘ μ.succAbove),
          f μ (Fin.insertNth (α := fun _ ↦ ℝ) μ (b μ) y)) -
        ∫ y in Set.Icc (a ∘ μ.succAbove) (b ∘ μ.succAbove),
          f μ (Fin.insertNth (α := fun _ ↦ ℝ) μ (a μ) y)) = 0 := fun μ hμ ↦ by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hμ
    have hface : ∀ (c : ℝ) (_ : R ≤ |c|) (y : Fin 3 → ℝ)
        (_ : y ∈ Set.Icc (a ∘ i.succ.succAbove) (b ∘ i.succ.succAbove)),
        f i.succ (Fin.insertNth (α := fun _ ↦ ℝ) i.succ c y) = 0 := fun c hcR y hy ↦ by
      have hy0 : y 0 ∈ Set.Icc t₀ t₁ := by
        have h0 : i.succ.succAbove 0 = 0 := by fin_cases i <;> rfl
        simpa only [Function.comp_apply, h0, a, b, Matrix.cons_val_zero] using ⟨hy.1 0, hy.2 0⟩
      let x : Fin 4 → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) i.succ c y
      let z : Fin 3 → ℝ := fun j ↦ x j.succ
      have hx : x = ![y 0, z 0, z 1, z 2] :=
        funext fun j ↦ by fin_cases j <;> (dsimp only [x]; fin_cases i <;> rfl)
      obtain ⟨hnz, hhz⟩ := hKsupp (y 0) hy0 z fun hzK ↦ not_lt.mpr
        (((by simp only [z, x, Fin.insertNth_apply_same] : z i = c) ▸ hcR).trans
          (norm_le_pi_norm z i)) (by simpa only [Metric.mem_ball, dist_zero_right] using hKR hzK)
      change noetherCurrent n π k x i.succ = 0
      rw [hx, noetherCurrent_apply, hnz, hhz, Pi.zero_apply]; ring
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun y hy ↦ hface (b i.succ)
        (by rw [show b i.succ = R by fin_cases i <;> rfl, abs_of_pos hRpos]) y hy),
      setIntegral_eq_zero_of_forall_eq_zero (fun y hy ↦ hface (a i.succ)
        (by rw [show a i.succ = -R by fin_cases i <;> rfl, abs_neg, abs_of_pos hRpos]) y hy),
      sub_zero]
  rw [Fin.sum_univ_four, hspatial 1 (by decide), hspatial 2 (by decide), hspatial 3 (by decide),
    add_zero, add_zero, add_zero] at hdivthm
  have hface0_eq : ∀ {t : ℝ}, t ∈ Set.Icc t₀ t₁ →
      (∫ y in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
          f 0 (Fin.insertNth (0 : Fin 4) t y)) =
        totalParticleNumber n t + (k / 2) * totalHelicity π t := fun {t} htI ↦ by
    have hKsub : K ⊆ Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove) :=
      fun y hyK ↦
        have hyB : ∀ i, |y i| ≤ R := fun i ↦ (norm_le_pi_norm y i).trans
          (by simpa only [Metric.mem_ball, dist_zero_right] using hKR hyK : ‖y‖ < R).le
        ⟨fun i ↦ (show (a ∘ (0 : Fin 4).succAbove) i = -R by fin_cases i <;> rfl) ▸
            (abs_le.mp (hyB i)).1,
         fun i ↦ (show (b ∘ (0 : Fin 4).succAbove) i = R by fin_cases i <;> rfl) ▸
            (abs_le.mp (hyB i)).2⟩
    rw [show (fun y : Fin 3 → ℝ ↦ f 0 (Fin.insertNth (0 : Fin 4) t y)) = fun y ↦
          n ![t, y 0, y 1, y 2] 0 + (k / 2) * helicityCurrent π ![t, y 0, y 1, y 2] 0 from
        funext fun y ↦ by dsimp only [f]; rw [show Fin.insertNth (0 : Fin 4) t y =
          ![t, y 0, y 1, y 2] from funext fun j ↦ by fin_cases j <;> rfl, noetherCurrent_apply],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hyF ↦ by
        obtain ⟨hnz, hhz⟩ := hKsupp t htI y fun h ↦ hyF (hKsub h)
        rw [hnz, hhz, Pi.zero_apply, mul_zero, add_zero],
      integral_add (integrable_slice_of_box hn.continuous t fun y hyF ↦ by
          rw [(hKsupp t htI y fun h ↦ hyF (hKsub h)).1, Pi.zero_apply])
        ((integrable_slice_of_box (contDiff_helicityCurrent (m := 1) hπ).continuous t fun y hyF ↦
          by rw [(hKsupp t htI y fun h ↦ hyF (hKsub h)).2, Pi.zero_apply]).const_mul (k / 2)),
      integral_const_mul, totalParticleNumber_apply, totalHelicity_apply]
  rw [show b 0 = t₁ from rfl, show a 0 = t₀ from rfl, hface0_eq ⟨ht, le_rfl⟩,
    hface0_eq ⟨le_rfl, ht⟩] at hdivthm; linarith

/-- **Erratum 4 (`main.tex:429`, `\la{15}`)**: printed `ΔN = +(k/2) ΔH` conflicts with conservation
`∂_μ I^μ = 0`, which forces `ΔN = -(k/2) ΔH`; witnessed with `k = 1`, `ΔH = 2`, `ΔN = -1 ≠ +1`. -/
theorem erratum_particle_helicity_sign :
    ∃ (n π : (Fin 4 → ℝ) → Fin 4 → ℝ) (t₀ t₁ : ℝ),
      t₀ < t₁ ∧ ContDiff ℝ ∞ n ∧ ContDiff ℝ ∞ π ∧
      (∃ K : Set (Fin 3 → ℝ), IsCompact K ∧ ∀ t ∈ Set.Icc t₀ t₁, ∀ y ∉ K,
        n ![t, y 0, y 1, y 2] = 0 ∧ helicityCurrent π ![t, y 0, y 1, y 2] = 0) ∧
      (∀ x, div4 (noetherCurrent n π 1) x = 0) ∧
      totalHelicity π t₁ - totalHelicity π t₀ = 2 ∧
      totalParticleNumber n t₁ - totalParticleNumber n t₀ = -1 ∧
      totalParticleNumber n t₁ - totalParticleNumber n t₀ ≠
        ((1 : ℝ) / 2) * (totalHelicity π t₁ - totalHelicity π t₀) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f₀ : (Fin 3 → ℝ) → ℝ := fun y ↦ b (y 0) * b (y 1) * b (y 2)
  have hf₀_s : ContDiff ℝ ∞ f₀ :=
    ((b.contDiff.comp (cdCoord 0)).mul (b.contDiff.comp (cdCoord 1))).mul
      (b.contDiff.comp (cdCoord 2))
  let K : Set (Fin 3 → ℝ) := Metric.closedBall 0 2
  have hf₀_supp : ∀ y ∉ K, f₀ y = 0 := fun y hy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, 2 < |y i| := by
      by_contra h; push Not at h
      exact hy <| by simpa only [K, Metric.mem_closedBall, dist_zero_right] using
        (pi_norm_le_iff_of_nonneg (x := y) zero_le_two).mpr fun i ↦
          (Real.norm_eq_abs (y i)).symm ▸ h i
    have hbi : b (y i) = 0 :=
      b.zero_of_le_dist (by simpa only [Real.dist_eq, sub_zero] using hi.le)
    fin_cases i <;> first | exact mul_eq_zero_of_left (mul_eq_zero_of_left hbi _) _ |
      exact mul_eq_zero_of_left (mul_eq_zero_of_right _ hbi) _ | exact mul_eq_zero_of_right _ hbi
  let I₀ : ℝ := ∫ y : Fin 3 → ℝ, (f₀ y) ^ 2
  have hI₀ : 0 < I₀ := integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Fin 3 → ℝ))
    (hf₀_s.continuous.pow 2) ((integrableOn_iff_integrable_of_support_subset (s := K) fun y hy ↦ by
      by_contra hyK; rw [Function.mem_support, hf₀_supp y hyK, zero_pow two_ne_zero] at hy
      exact hy rfl).mp ((hf₀_s.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 2))) (fun y ↦ sq_nonneg _) (by
      have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
      simp only [f₀, Pi.zero_apply, hb0]; norm_num)
  let c : ℝ := (Real.sqrt I₀)⁻¹; let f : (Fin 3 → ℝ) → ℝ := fun y ↦ c * f₀ y
  have hf_s : ContDiff ℝ ∞ f := contDiff_const.mul hf₀_s
  let π : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x ↦
    ![0, -x 2 * x 0 * f ![x 1, x 2, x 3], x 1 * x 0 * f ![x 1, x 2, x 3], x 0 * f ![x 1, x 2, x 3]]
  let n : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x μ ↦ -(1 / 2 : ℝ) * helicityCurrent π x μ
  have hπ_s : ContDiff ℝ ∞ π := contDiff_pi.mpr fun i ↦ by
    have hfx : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ f ![x 1, x 2, x 3]) :=
      hf_s.comp (contDiff_pi.mpr fun j ↦ by fin_cases j; exacts [cdCoord 1, cdCoord 2, cdCoord 3])
    fin_cases i; exacts [contDiff_const, (((cdCoord 2).neg).mul (cdCoord 0)).mul hfx,
      ((cdCoord 1).mul (cdCoord 0)).mul hfx, (cdCoord 0).mul hfx]
  have hvan : ∀ t : ℝ, ∀ y : Fin 3 → ℝ, t * f y = 0 →
      n ![t, y 0, y 1, y 2] = 0 ∧ helicityCurrent π ![t, y 0, y 1, y 2] = 0 := fun t y htf ↦ by
    have hπ0 : π ![t, y 0, y 1, y 2] = 0 := funext fun i ↦ by
      fin_cases i; exacts [rfl, by change -y 1 * t * f y = 0; rw [mul_assoc, htf, mul_zero],
        by change y 0 * t * f y = 0; rw [mul_assoc, htf, mul_zero], htf]
    have hh0 : helicityCurrent π ![t, y 0, y 1, y 2] = 0 := funext fun μ ↦ by
      rw [helicityCurrent_apply]
      simp only [hπ0, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero]
    exact ⟨funext fun μ ↦ by dsimp only [n]; rw [congrFun hh0 μ, Pi.zero_apply, mul_zero], hh0⟩
  have hbeltrami : ∀ y : Fin 3 → ℝ, helicityCurrent π ![1, y 0, y 1, y 2] 0 = 2 * (f y) ^ 2 :=
    fun y ↦ by
      rw [helicityCurrent_zero_eq_dotProduct_curl3D (cd_diffAt hπ_s _),
        show spatialVec π 1 = fun z : Fin 3 → ℝ ↦ ![-z 1 * f z, z 0 * f z, f z] from
          funext fun z ↦ funext fun i ↦ by
            fin_cases i <;> first | exact congrArg (· * f z) (mul_one _) | exact one_mul _,
        dotProduct, Fin.sum_univ_three, curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hmul : ∀ i j : Fin 3, partialDeriv i (fun z : Fin 3 → ℝ ↦ z j * f z) y =
          (if i = j then 1 else 0) * f y + y j * partialDeriv i f y := fun i j ↦ by
        rw [partialDeriv_mul i (differentiable_apply j).differentiableAt (cd_diffAt hf_s y),
          partialDeriv_coord_eq]
      have hnmul : ∀ i j : Fin 3, partialDeriv i (fun z : Fin 3 → ℝ ↦ -z j * f z) y =
          -((if i = j then 1 else 0) * f y + y j * partialDeriv i f y) := fun i j ↦ by
        rw [show (fun z : Fin 3 → ℝ ↦ -z j * f z) = fun z ↦ -(z j * f z) from
          funext fun z ↦ neg_mul _ _, partialDeriv_neg, hmul i j]
      rw [hmul 0 0, hnmul 1 1, hmul 2 0, hnmul 2 1]; norm_num; ring
  have hH0 : totalHelicity π 0 = 0 := by
    rw [totalHelicity_apply]
    simp_rw [fun y ↦ congrFun (hvan 0 y (zero_mul _)).2 0, Pi.zero_apply, integral_zero]
  have hH1 : totalHelicity π 1 = 2 := by
    rw [totalHelicity_apply, show (fun y : Fin 3 → ℝ ↦ helicityCurrent π ![1, y 0, y 1, y 2] 0) =
      fun y ↦ (2 * c ^ 2) * (f₀ y) ^ 2 from funext fun y ↦ by rw [hbeltrami]; dsimp only [f]; ring,
      integral_const_mul, mul_assoc, show c ^ 2 * I₀ = 1 from by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt hI₀.le, inv_mul_cancel₀ hI₀.ne'], mul_one]
  have hN : ∀ t, totalParticleNumber n t = -(1 / 2 : ℝ) * totalHelicity π t := fun t ↦ by
    rw [totalParticleNumber_apply]; exact (integral_const_mul _ _).trans
      (congrArg _ (totalHelicity_apply π t).symm)
  refine ⟨n, π, 0, 1, zero_lt_one, contDiff_pi.mpr fun μ ↦
      contDiff_const.mul (contDiff_component (contDiff_helicityCurrent hπ_s) μ), hπ_s,
    ⟨K, isCompact_closedBall 0 2, fun t _ y hy ↦
      hvan t y (by dsimp only [f]; rw [hf₀_supp y hy, mul_zero, mul_zero])⟩,
    fun x ↦ by rw [show noetherCurrent n π 1 = 0 from funext fun y ↦ funext fun μ ↦ by
      rw [noetherCurrent_apply]; dsimp only [n]; rw [Pi.zero_apply, Pi.zero_apply]; ring,
      div4_def, divergence_zero], by rw [hH1, hH0, sub_zero], ?_, ?_⟩ <;>
  · rw [hN, hN, hH1, hH0]; norm_num

/-- **Level quantization**: if `ΔH = 2 ΔLk` with `|ΔLk| = 1` and `ΔN ∈ ℤ`, then `k ∈ ℤ`. -/
theorem level_integer_of_linking_jump
    (n π : (Fin 4 → ℝ) → Fin 4 → ℝ) (k t₀ t₁ : ℝ) (ht : t₀ ≤ t₁)
    (hn : ContDiff ℝ 1 n) (hπ : ContDiff ℝ 2 π)
    (hsupp : ∃ K : Set (Fin 3 → ℝ), IsCompact K ∧ ∀ t ∈ Set.Icc t₀ t₁, ∀ y ∉ K,
      n ![t, y 0, y 1, y 2] = 0 ∧ helicityCurrent π ![t, y 0, y 1, y 2] = 0)
    (hcons : ∀ x, div4 (noetherCurrent n π k) x = 0)
    (hH : ∃ dLk : ℤ, |dLk| = 1 ∧ totalHelicity π t₁ - totalHelicity π t₀ = 2 * (dLk : ℝ))
    (hN : ∃ m : ℤ, totalParticleNumber n t₁ - totalParticleNumber n t₀ = (m : ℝ)) :
    ∃ z : ℤ, (z : ℝ) = k := by
  have hdelta := delta_particleNumber_eq_neg_half_k_delta_helicity n π k t₀ t₁ ht hn hπ hsupp hcons
  obtain ⟨dLk, hdLk, hHeq⟩ := hH; obtain ⟨m, hNeq⟩ := hN; rw [hNeq, hHeq] at hdelta
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdLk with h1 | hm1
  · refine ⟨-m, ?_⟩; rw [h1] at hdelta; push_cast at hdelta ⊢; linarith
  · refine ⟨m, ?_⟩; rw [hm1] at hdelta; push_cast at hdelta ⊢; linarith

end Quantization

end Papers.arxiv_2403_19909
