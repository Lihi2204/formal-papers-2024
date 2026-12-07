module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Süleyman Yıldız, Pawan Goyal, Peter Benner,
   "Structure-preserving learning for multi-symplectic PDEs", arXiv:2409.10432 (v1),
   https://arxiv.org/abs/2409.10432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2409_10432.Defs

/-!
# Multi-Symplectic Full-Order Model: Continuous Conservation Laws and Discretization

This module formalizes Section 2 (`sec:FOM`) of Yıldız, Goyal, and Benner (`arXiv:2409.10432v1`),
covering:
1. Continuous multi-symplectic, local momentum, local energy, and periodic global energy
   conservation laws (`eqn:Ms_PDEs`, `eqn:mscons`, `eqn:GCL`).
2. Commutation laws and the discrete Leibniz rule for finite-difference and averaging operators.
3. Skew-symmetry and node/component slice properties of the Kronecker-product semi-discrete
   full-order model (`eqn:semi-discrete-element`, `eqn:Ms-semi-discrete`).

## Main declarations

- `symplecticForm_neg_of_isSkewSymm`, `symplecticForm_self_eq_zero_of_isSkewSymm`,
  `symplecticForm_eq_of_isSymm`, `hasDerivAt_symplecticForm`:
  bilinear pairing identities and Leibniz product rules for matrix quadratic/symplectic forms.
- `multiSymplectic_conservation_law`, `local_momentum_conservation_law`,
  `local_energy_conservation_law`, `global_energy_conservation_law`:
  exact conservation laws for continuous multi-symplectic PDEs.
- `deltaTHalf_deltaX_comm`, `deltaT_muX_comm`, `muT_deltaXHalf_comm`, `deltaT_mul_leibniz`,
  `deltaT_mul_midpoint`, `deltaT_sq`, `periodicCentralDiffMat_isSkewSymm`:
  discrete difference/mean operator identities and skew-symmetry of periodic central differences.
- `kronStateMat_isSkewSymm`, `kronSpaceMat_isSkewSymm`, `kronStateMat_mulVec_nodeSlice`,
  `kronSpaceMat_mulVec_componentSlice`, `kronSpaceMat_mulVec_nodeSlice`:
  structural properties of the Kronecker-lifted semi-discrete full-order operators.

## Source correspondence

- `fom.tex` (lines 3–66).
-/

public section

namespace Papers.arxiv_2409_10432

open Matrix Set
open scoped Kronecker

noncomputable section

section BilinearCalculus

/-- Transposing the matrix in `symplecticForm` swaps its vector arguments. -/
theorem symplecticForm_transpose {n α : Type*} [Fintype n] [CommRing α]
    (M : Matrix n n α) (ξ η : n → α) :
    symplecticForm Mᵀ ξ η = symplecticForm M η ξ := by
  simp only [symplecticForm_apply, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A skew-symmetric matrix induces an alternating bilinear form `ξᵀ M η = -ηᵀ M ξ`. -/
theorem symplecticForm_neg_of_isSkewSymm {n α : Type*} [Fintype n] [CommRing α]
    {M : Matrix n n α} (hM : IsSkewSymm M) (ξ η : n → α) :
    symplecticForm M ξ η = -symplecticForm M η ξ := by
  have h1 : symplecticForm Mᵀ ξ η = symplecticForm M η ξ := symplecticForm_transpose M ξ η
  rw [(isSkewSymm_iff M).mp hM] at h1
  simp only [symplecticForm_apply, neg_mulVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1
  exact neg_eq_iff_eq_neg.mp h1

/-- Self-pairing `ξᵀ M ξ` vanishes identically for any skew-symmetric matrix `M` over ℝ. -/
theorem symplecticForm_self_eq_zero_of_isSkewSymm {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : IsSkewSymm M) (ξ : n → ℝ) :
    symplecticForm M ξ ξ = 0 := by
  have h := symplecticForm_neg_of_isSkewSymm hM ξ ξ
  linarith

/-- A symmetric matrix induces a symmetric bilinear form `ξᵀ M η = ηᵀ M ξ`. -/
theorem symplecticForm_eq_of_isSymm {n α : Type*} [Fintype n] [CommRing α]
    {M : Matrix n n α} (hM : M.IsSymm) (ξ η : n → α) :
    symplecticForm M ξ η = symplecticForm M η ξ := by
  rw [← symplecticForm_transpose M η ξ, hM.eq]

/-- Splitting `K = K₊ - K₊ᵀ` decomposes `ξᵀ K η = ξᵀ K₊ η - ηᵀ K₊ ξ`. -/
theorem symplecticForm_splitting {n α : Type*} [Fintype n] [CommRing α]
    {K KPlus : Matrix n n α} (hSplit : IsMultiSymplecticSplitting K KPlus) (ξ η : n → α) :
    symplecticForm K ξ η = symplecticForm KPlus ξ η - symplecticForm KPlus η ξ := by
  rw [(isMultiSymplecticSplitting_iff K KPlus).mp hSplit]
  simp only [symplecticForm_apply, sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [← symplecticForm_apply KPlusᵀ ξ η, symplecticForm_transpose KPlus ξ η, symplecticForm_apply]

/-- Product rule for differentiating `t ↦ ξ(t)ᵀ M η(t)` with constant matrix `M`. -/
theorem hasDerivAt_symplecticForm {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) {ξ η : ℝ → n → ℝ} {ξ' η' : n → ℝ} {t : ℝ}
    (hξ : ∀ i, HasDerivAt (fun s ↦ ξ s i) (ξ' i) t)
    (hη : ∀ i, HasDerivAt (fun s ↦ η s i) (η' i) t) :
    HasDerivAt (fun s ↦ symplecticForm M (ξ s) (η s))
      (symplecticForm M ξ' (η t) + symplecticForm M (ξ t) η') t := by
  have hterm : ∀ i ∈ (Finset.univ : Finset n),
      HasDerivAt (fun s ↦ ξ s i * (M *ᵥ η s) i)
        (ξ' i * (M *ᵥ η t) i + ξ t i * (M *ᵥ η') i) t := by
    intro i _
    have hMη : HasDerivAt (fun s ↦ (M *ᵥ η s) i) ((M *ᵥ η') i) t := by
      simp only [mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun j _ ↦ (hη j).const_mul (M i j)
    exact (hξ i).mul hMη
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  all_goals simp only [symplecticForm_apply, Finset.sum_add_distrib]

/-- Product rule for quadratic form `t ↦ (1 / 2) * ξ(t)ᵀ M ξ(t)` with symmetric `M`. -/
theorem hasDerivAt_symplecticForm_self_of_isSymm {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {ξ : ℝ → n → ℝ} {ξ' : n → ℝ} {t : ℝ}
    (hξ : ∀ i, HasDerivAt (fun s ↦ ξ s i) (ξ' i) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * symplecticForm M (ξ s) (ξ s))
      (symplecticForm M ξ' (ξ t)) t := by
  have h := (hasDerivAt_symplecticForm M hξ hξ).const_mul (1 / 2 : ℝ)
  have hsym : symplecticForm M (ξ t) ξ' = symplecticForm M ξ' (ξ t) :=
    symplecticForm_eq_of_isSymm hM (ξ t) ξ'
  convert h using 1
  linarith

end BilinearCalculus

section ContinuousConservationLaws

/-- **Multi-symplectic conservation law (`fom.tex`)**:
for skew-symmetric `K, L`, symmetric Hessian `H(x, t)`, and two smooth variational solutions
`ξ, η` of `K ξₜ + L ξₓ = H ξ`, the 2-forms `ω = ξᵀ K η` and `κ = ξᵀ L η` satisfy
`∂ₜ ω + ∂ₓ κ = 0`. -/
theorem multiSymplectic_conservation_law {d : ℕ}
    {K L : Matrix (Fin d) (Fin d) ℝ} (hK : IsSkewSymm K) (hL : IsSkewSymm L)
    {H : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ x t, (H x t).IsSymm)
    {ξ ξt ξx η ηt ηx : ℝ → ℝ → Fin d → ℝ}
    (hξt : ∀ x t i, HasDerivAt (fun s ↦ ξ x s i) (ξt x t i) t)
    (hξx : ∀ x t i, HasDerivAt (fun y ↦ ξ y t i) (ξx x t i) x)
    (hηt : ∀ x t i, HasDerivAt (fun s ↦ η x s i) (ηt x t i) t)
    (hηx : ∀ x t i, HasDerivAt (fun y ↦ η y t i) (ηx x t i) x)
    (hvarξ : ∀ x t, K *ᵥ ξt x t + L *ᵥ ξx x t = H x t *ᵥ ξ x t)
    (hvarη : ∀ x t, K *ᵥ ηt x t + L *ᵥ ηx x t = H x t *ᵥ η x t)
    (x t : ℝ) :
    ∃ ωt κx : ℝ,
      HasDerivAt (fun s ↦ multiSymplecticOmega K (ξ x s) (η x s)) ωt t ∧
      HasDerivAt (fun y ↦ multiSymplecticKappa L (ξ y t) (η y t)) κx x ∧
      ωt + κx = 0 := by
  refine ⟨symplecticForm K (ξt x t) (η x t) + symplecticForm K (ξ x t) (ηt x t),
    symplecticForm L (ξx x t) (η x t) + symplecticForm L (ξ x t) (ηx x t),
    hasDerivAt_symplecticForm K (hξt x t) (hηt x t),
    hasDerivAt_symplecticForm L (hξx x t) (hηx x t), ?_⟩
  have h1 : symplecticForm K (ξt x t) (η x t) = -symplecticForm K (η x t) (ξt x t) :=
    symplecticForm_neg_of_isSkewSymm hK _ _
  have h2 : symplecticForm L (ξx x t) (η x t) = -symplecticForm L (η x t) (ξx x t) :=
    symplecticForm_neg_of_isSkewSymm hL _ _
  have hpdeξ : symplecticForm K (η x t) (ξt x t) + symplecticForm L (η x t) (ξx x t) =
      symplecticForm (H x t) (η x t) (ξ x t) := by
    have hv := congrArg (fun w ↦ ∑ i, η x t i * w i) (hvarξ x t)
    simpa only [symplecticForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib] using hv
  have hpdeη : symplecticForm K (ξ x t) (ηt x t) + symplecticForm L (ξ x t) (ηx x t) =
      symplecticForm (H x t) (ξ x t) (η x t) := by
    have hv := congrArg (fun w ↦ ∑ i, ξ x t i * w i) (hvarη x t)
    simpa only [symplecticForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib] using hv
  have hsymH : symplecticForm (H x t) (ξ x t) (η x t) =
      symplecticForm (H x t) (η x t) (ξ x t) :=
    symplecticForm_eq_of_isSymm (hH x t) _ _
  linarith

/-- **Local momentum conservation law (`fom.tex`, lines 14–16)**:
for any smooth solution `z` of `K zₜ + L zₓ = ∇_z S(z)` with `K = K₊ - K₊ᵀ`,
the momentum density `I = -zₓᵀ K₊ z` and flux `G = S(z) + zₜᵀ K₊ z` satisfy `Iₜ + Gₓ = 0`. -/
theorem local_momentum_conservation_law {d : ℕ}
    {K L KPlus : Matrix (Fin d) (Fin d) ℝ}
    {S : (Fin d → ℝ) → ℝ} {gradS : (Fin d → ℝ) → Fin d → ℝ}
    {z zt zx zxt ztx : ℝ → ℝ → Fin d → ℝ}
    (hpde : IsMultiSymplecticPDE K L gradS z zt zx)
    (hSplit : IsMultiSymplecticSplitting K KPlus)
    (hzt : ∀ x t i, HasDerivAt (fun s ↦ z x s i) (zt x t i) t)
    (hzx : ∀ x t i, HasDerivAt (fun y ↦ z y t i) (zx x t i) x)
    (hzxt : ∀ x t i, HasDerivAt (fun s ↦ zx x s i) (zxt x t i) t)
    (hztx : ∀ x t i, HasDerivAt (fun y ↦ zt y t i) (ztx x t i) x)
    (hmixed : ∀ x t, zxt x t = ztx x t)
    (hSx : ∀ x t, HasDerivAt (fun y ↦ S (z y t)) (∑ i, zx x t i * gradS (z x t) i) x)
    (x t : ℝ) :
    ∃ It Gx : ℝ,
      HasDerivAt (fun s ↦ localMomentumDensity KPlus (z x s) (zx x s)) It t ∧
      HasDerivAt (fun y ↦ localMomentumFlux S KPlus (z y t) (zt y t)) Gx x ∧
      It + Gx = 0 := by
  refine ⟨-(symplecticForm KPlus (zxt x t) (z x t) + symplecticForm KPlus (zx x t) (zt x t)),
    (∑ i, zx x t i * gradS (z x t) i) +
      (symplecticForm KPlus (ztx x t) (z x t) + symplecticForm KPlus (zt x t) (zx x t)),
    (hasDerivAt_symplecticForm KPlus (hzxt x t) (hzt x t)).neg,
    (hSx x t).add (hasDerivAt_symplecticForm KPlus (hztx x t) (hzx x t)), ?_⟩
  rcases (isMultiSymplecticPDE_iff K L gradS z zt zx).mp hpde with ⟨_, hL, heq⟩
  have hgrad : ∑ i, zx x t i * gradS (z x t) i =
      symplecticForm K (zx x t) (zt x t) + symplecticForm L (zx x t) (zx x t) := by
    have hv := congrArg (fun w ↦ ∑ i, zx x t i * w i) (heq x t).symm
    simpa only [symplecticForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib] using hv
  have hLzero : symplecticForm L (zx x t) (zx x t) = 0 :=
    symplecticForm_self_eq_zero_of_isSkewSymm hL _
  have hKsplit : symplecticForm K (zx x t) (zt x t) =
      symplecticForm KPlus (zx x t) (zt x t) - symplecticForm KPlus (zt x t) (zx x t) :=
    symplecticForm_splitting hSplit _ _
  have hmix : symplecticForm KPlus (zxt x t) (z x t) = symplecticForm KPlus (ztx x t) (z x t) := by
    rw [hmixed x t]
  linarith

/-- **Local energy conservation law (`fom.tex`, lines 19–21)**:
for any smooth solution `z` of `K zₜ + L zₓ = ∇_z S(z)` with `L = L₊ - L₊ᵀ`,
the local energy density `E = S(z) + zₓᵀ L₊ z` and flux `F = -zₜᵀ L₊ z` satisfy `Eₜ + Fₓ = 0`. -/
theorem local_energy_conservation_law {d : ℕ}
    {K L LPlus : Matrix (Fin d) (Fin d) ℝ}
    {S : (Fin d → ℝ) → ℝ} {gradS : (Fin d → ℝ) → Fin d → ℝ}
    {z zt zx zxt ztx : ℝ → ℝ → Fin d → ℝ}
    (hpde : IsMultiSymplecticPDE K L gradS z zt zx)
    (hSplit : IsMultiSymplecticSplitting L LPlus)
    (hzt : ∀ x t i, HasDerivAt (fun s ↦ z x s i) (zt x t i) t)
    (hzx : ∀ x t i, HasDerivAt (fun y ↦ z y t i) (zx x t i) x)
    (hzxt : ∀ x t i, HasDerivAt (fun s ↦ zx x s i) (zxt x t i) t)
    (hztx : ∀ x t i, HasDerivAt (fun y ↦ zt y t i) (ztx x t i) x)
    (hmixed : ∀ x t, zxt x t = ztx x t)
    (hSt : ∀ x t, HasDerivAt (fun s ↦ S (z x s)) (∑ i, zt x t i * gradS (z x t) i) t)
    (x t : ℝ) :
    ∃ Et Fx : ℝ,
      HasDerivAt (fun s ↦ localEnergyDensity S LPlus (z x s) (zx x s)) Et t ∧
      HasDerivAt (fun y ↦ localEnergyFlux LPlus (z y t) (zt y t)) Fx x ∧
      Et + Fx = 0 := by
  refine ⟨(∑ i, zt x t i * gradS (z x t) i) +
      (symplecticForm LPlus (zxt x t) (z x t) + symplecticForm LPlus (zx x t) (zt x t)),
    -(symplecticForm LPlus (ztx x t) (z x t) + symplecticForm LPlus (zt x t) (zx x t)),
    (hSt x t).add (hasDerivAt_symplecticForm LPlus (hzxt x t) (hzt x t)),
    (hasDerivAt_symplecticForm LPlus (hztx x t) (hzx x t)).neg, ?_⟩
  rcases (isMultiSymplecticPDE_iff K L gradS z zt zx).mp hpde with ⟨hK, _, heq⟩
  have hgrad : ∑ i, zt x t i * gradS (z x t) i =
      symplecticForm K (zt x t) (zt x t) + symplecticForm L (zt x t) (zx x t) := by
    have hv := congrArg (fun w ↦ ∑ i, zt x t i * w i) (heq x t).symm
    simpa only [symplecticForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib] using hv
  have hKzero : symplecticForm K (zt x t) (zt x t) = 0 :=
    symplecticForm_self_eq_zero_of_isSkewSymm hK _
  have hLsplit : symplecticForm L (zt x t) (zx x t) =
      symplecticForm LPlus (zt x t) (zx x t) - symplecticForm LPlus (zx x t) (zt x t) :=
    symplecticForm_splitting hSplit _ _
  have hmix : symplecticForm LPlus (zxt x t) (z x t) = symplecticForm LPlus (ztx x t) (z x t) := by
    rw [hmixed x t]
  linarith

/-- **Global energy conservation law (`fom.tex`)**:
integrating `Eₜ + Fₓ = 0` over `[a, b]` under periodic boundary flux matching
`F(b, t₀) = F(a, t₀)` yields `d/dt 𝓔(t₀) = 0`. -/
theorem global_energy_conservation_law {d : ℕ}
    {S : (Fin d → ℝ) → ℝ} {LPlus : Matrix (Fin d) (Fin d) ℝ}
    {z zt zx : ℝ → ℝ → Fin d → ℝ} {Fx : ℝ → ℝ → ℝ}
    {a b δ t₀ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hE_cont : ContinuousOn
      (Function.uncurry fun x t ↦ localEnergyDensity S LPlus (z x t) (zx x t))
      (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFx_cont : ContinuousOn
      (Function.uncurry fun x t ↦ -Fx x t)
      (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hEt : ∀ x ∈ Icc a b, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ localEnergyDensity S LPlus (z x s) (zx x s)) (-Fx x t) t)
    (hFx : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y ↦ localEnergyFlux LPlus (z y t₀) (zt y t₀)) (Fx x t₀) x)
    (hperiodic : localEnergyFlux LPlus (z b t₀) (zt b t₀) =
      localEnergyFlux LPlus (z a t₀) (zt a t₀)) :
    HasDerivAt (fun s ↦ globalEnergy S LPlus a b (fun x ↦ z x s) (fun x ↦ zx x s)) 0 t₀ := by
  have hint : HasDerivAt
      (fun s ↦ ∫ x in (fun _ : ℝ ↦ a) s..(fun _ : ℝ ↦ b) s,
        localEnergyDensity S LPlus (z x s) (zx x s))
      (localEnergyDensity S LPlus (z b t₀) (zx b t₀) * (0 : ℝ) -
        localEnergyDensity S LPlus (z a t₀) (zx a t₀) * (0 : ℝ) +
        ∫ x in a..b, -Fx x t₀) t₀ :=
    intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := fun x t ↦ localEnergyDensity S LPlus (z x t) (zx x t))
      (Ft := fun x t ↦ -Fx x t)
      (r := fun _ ↦ a) (s := fun _ ↦ b) (r' := 0) (s' := 0)
      hδ hE_cont hFx_cont hEt
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, hab⟩)
      (Filter.Eventually.of_forall fun _ ↦ ⟨hab, le_rfl⟩)
      (hasDerivAt_const t₀ a) (hasDerivAt_const t₀ b)
  have hFx_int : IntervalIntegrable (fun x ↦ Fx x t₀) MeasureTheory.volume a b := by
    have hcont_neg : ContinuousOn (fun x ↦ -Fx x t₀) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hFx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ ⟨hx, ⟨by linarith, by linarith⟩⟩)
    have hcont_fx : ContinuousOn (fun x ↦ Fx x t₀) (uIcc a b) :=
      hcont_neg.neg.congr fun x _ ↦ (neg_neg (Fx x t₀)).symm
    exact hcont_fx.intervalIntegrable
  have hftc : ∫ x in a..b, Fx x t₀ =
      localEnergyFlux LPlus (z b t₀) (zt b t₀) - localEnergyFlux LPlus (z a t₀) (zt a t₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFx hFx_int
  have hzero : localEnergyDensity S LPlus (z b t₀) (zx b t₀) * (0 : ℝ) -
      localEnergyDensity S LPlus (z a t₀) (zx a t₀) * (0 : ℝ) +
      ∫ x in a..b, -Fx x t₀ = 0 := by
    rw [intervalIntegral.integral_neg, hftc, hperiodic]
    ring
  rw [hzero] at hint
  exact hint

end ContinuousConservationLaws

section DiscreteOperatorIdentities

/-- Commutation `δₜ^{1/2} δₓ vⱼⁿ = δₓ δₜ^{1/2} vⱼⁿ` (`fom.tex`, line 42). -/
theorem deltaTHalf_deltaX_comm (dt dx : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaTHalf dt (deltaX dx v) j n = deltaX dx (deltaTHalf dt v) j n := by
  simp only [deltaTHalf_apply, deltaX_apply]
  ring

/-- Commutation `δₜ μₓ vⱼⁿ = μₓ δₜ vⱼⁿ` (`fom.tex`, line 42). -/
theorem deltaT_muX_comm (dt : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaT dt (muX v) j n = muX (deltaT dt v) j n := by
  simp only [deltaT_apply, muX_apply]
  ring

/-- Commutation `μₜ δₓ^{1/2} vⱼⁿ = δₓ^{1/2} μₜ vⱼⁿ` (`fom.tex`, line 42). -/
theorem muT_deltaXHalf_comm (dx : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    muT (deltaXHalf dx v) j n = deltaXHalf dx (muT v) j n := by
  simp only [muT_apply, deltaXHalf_apply]
  ring

/-- Commutation `δₜ δₓ vⱼⁿ = δₓ δₜ vⱼⁿ`. -/
theorem deltaT_deltaX_comm (dt dx : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaT dt (deltaX dx v) j n = deltaX dx (deltaT dt v) j n := by
  simp only [deltaT_apply, deltaX_apply]
  ring

/-- Commutation `δₜ δₓ^{1/2} vⱼⁿ = δₓ^{1/2} δₜ vⱼⁿ`. -/
theorem deltaT_deltaXHalf_comm (dt dx : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaT dt (deltaXHalf dx v) j n = deltaXHalf dx (deltaT dt v) j n := by
  simp only [deltaT_apply, deltaXHalf_apply]
  ring

/-- Commutation `μₜ δₓ vⱼⁿ = δₓ μₜ vⱼⁿ`. -/
theorem muT_deltaX_comm (dx : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    muT (deltaX dx v) j n = deltaX dx (muT v) j n := by
  simp only [muT_apply, deltaX_apply]
  ring

/-- Commutation `μₜ μₓ vⱼⁿ = μₓ μₜ vⱼⁿ`. -/
theorem muT_muX_comm (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    muT (muX v) j n = muX (muT v) j n := by
  simp only [muT_apply, muX_apply]
  ring

/-- **Discrete Leibniz rule (`fom.tex`, line 45)**:
`δₜ (u v)ⱼⁿ = (ε uⱼ^{n+1} + (1 - ε) uⱼⁿ) δₜ vⱼⁿ + δₜ uⱼⁿ ((1 - ε) vⱼ^{n+1} + ε vⱼⁿ)`. -/
theorem deltaT_mul_leibniz (dt ε : ℝ) (u v : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaT dt (fun j' n' ↦ u j' n' * v j' n') j n =
      (ε * u j (n + 1) + (1 - ε) * u j n) * deltaT dt v j n +
        deltaT dt u j n * ((1 - ε) * v j (n + 1) + ε * v j n) := by
  simp only [deltaT_apply]
  ring

/-- Midpoint discrete Leibniz rule (`ε = 1/2`):
`δₜ (u v)ⱼⁿ = (μₜ uⱼⁿ)(δₜ vⱼⁿ) + (δₜ uⱼⁿ)(μₜ vⱼⁿ)`. -/
theorem deltaT_mul_midpoint (dt : ℝ) (u v : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaT dt (fun j' n' ↦ u j' n' * v j' n') j n =
      muT u j n * deltaT dt v j n + deltaT dt u j n * muT v j n := by
  simp only [deltaT_apply, muT_apply]
  ring

/-- Discrete square identity `δₜ (u²)ⱼⁿ = 2 (μₜ uⱼⁿ)(δₜ uⱼⁿ)`. -/
theorem deltaT_sq (dt : ℝ) (u : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaT dt (fun j' n' ↦ (u j' n') ^ 2) j n = 2 * muT u j n * deltaT dt u j n := by
  simp only [deltaT_apply, muT_apply]
  ring

/-- Midpoint discrete product rule for time-indexed vector sequences. -/
theorem seqDeltaT_mul_midpoint {m : Type*} (dt : ℝ) (u v : ℕ → m → ℝ) (n : ℕ) (i : m) :
    seqDeltaT dt (fun n' i' ↦ u n' i' * v n' i') n i =
      seqMuT u n i * seqDeltaT dt v n i + seqDeltaT dt u n i * seqMuT v n i := by
  simp only [seqDeltaT_apply, seqMuT_apply]
  ring

/-- Discrete square identity for time-indexed vector sequences. -/
theorem seqDeltaT_sq {m : Type*} (dt : ℝ) (u : ℕ → m → ℝ) (n : ℕ) (i : m) :
    seqDeltaT dt (fun n' i' ↦ (u n' i') ^ 2) n i =
      2 * seqMuT u n i * seqDeltaT dt u n i := by
  simp only [seqDeltaT_apply, seqMuT_apply]
  ring

/-- The periodic central difference matrix `Dₓ` is skew-symmetric for every `N ≥ 1`. -/
theorem periodicCentralDiffMat_isSkewSymm (N : ℕ) [NeZero N] (dx : ℝ) :
    IsSkewSymm (periodicCentralDiffMat N dx) := by
  rw [isSkewSymm_iff]
  ext i j
  have h1 : (i = j - 1) ↔ (j = i + 1) := by
    constructor <;> intro h <;> simp [h]
  have h2 : (i = j + 1) ↔ (j = i - 1) := by
    constructor <;> intro h <;> simp [h]
  simp only [Matrix.transpose_apply, Matrix.neg_apply, periodicCentralDiffMat_apply, h1, h2]
  ring

end DiscreteOperatorIdentities

section KroneckerFOM

/-- Lifting a skew-symmetric matrix `K` to `K ⊗ₖ I_N` preserves skew-symmetry. -/
theorem kronStateMat_isSkewSymm {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : IsSkewSymm K) (N : ℕ) :
    IsSkewSymm (kronStateMat K N) := by
  rw [isSkewSymm_iff]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  have hKT : K j1 i1 = -K i1 j1 := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrFun (congrFun ((isSkewSymm_iff K).mp hK) i1) j1
  simp only [Matrix.transpose_apply, Matrix.neg_apply, kronStateMat_apply, hKT]
  by_cases h : i2 = j2
  · subst h
    simp
  · have h' : j2 ≠ i2 := Ne.symm h
    simp [h, h']

/-- Lifting a skew-symmetric matrix `D` to `I_d ⊗ₖ D` preserves skew-symmetry. -/
theorem kronSpaceMat_isSkewSymm (d : ℕ) {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : IsSkewSymm D) :
    IsSkewSymm (kronSpaceMat d D) := by
  rw [isSkewSymm_iff]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  have hDT : D j2 i2 = -D i2 j2 := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrFun (congrFun ((isSkewSymm_iff D).mp hD) i2) j2
  simp only [Matrix.transpose_apply, Matrix.neg_apply, kronSpaceMat_apply, hDT]
  by_cases h : i1 = j1
  · subst h
    simp
  · have h' : j1 ≠ i1 := Ne.symm h
    simp [h, h']

/-- Action of `K ⊗ₖ I_N` at spatial node `m` restricts to `K` on `nodeSlice z m`
(`fom.tex`). -/
theorem kronStateMat_mulVec_nodeSlice {d N : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d × Fin N → ℝ) (m : Fin N) :
    nodeSlice (kronStateMat K N *ᵥ z) m = K *ᵥ nodeSlice z m := by
  ext i
  simp only [nodeSlice_apply, mulVec, dotProduct, kronStateMat_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ hnm
    simp [one_apply_ne (Ne.symm hnm)]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Action of `I_d ⊗ₖ D` on state component `i` restricts to `D` on `componentSlice z i`. -/
theorem kronSpaceMat_mulVec_componentSlice {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin d × Fin N → ℝ) (i : Fin d) :
    componentSlice (kronSpaceMat d D *ᵥ z) i = D *ᵥ componentSlice z i := by
  ext m
  simp only [componentSlice_apply, mulVec, dotProduct, kronSpaceMat_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  · intro j _ hji
    simp [one_apply_ne (Ne.symm hji)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Node-wise entry `((I_d ⊗ₖ D) z)_m i` equals `(D *ᵥ componentSlice z i) m`. -/
theorem kronSpaceMat_mulVec_nodeSlice {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin d × Fin N → ℝ) (m : Fin N) (i : Fin d) :
    nodeSlice (kronSpaceMat d D *ᵥ z) m i = (D *ᵥ componentSlice z i) m := by
  rw [nodeSlice_apply, ← componentSlice_apply (z := kronSpaceMat d D *ᵥ z),
    kronSpaceMat_mulVec_componentSlice]

end KroneckerFOM

end

end Papers.arxiv_2409_10432

end
