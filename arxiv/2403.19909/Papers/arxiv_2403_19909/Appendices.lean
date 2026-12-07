module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Wiegmann, "Multivalued
   Wess-Zumino-Novikov Functional and Chiral Anomaly in Hydrodynamics", arXiv:2403.19909 (v4),
   https://arxiv.org/abs/2403.19909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19909.HelicityAnomaly
public import Papers.arxiv_2403_19909.Thermodynamics
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reservoir Entropy Production, Homentropic Flows, and Weyl Fermions (`arXiv:2403.19909v4`)

Under standard Lean axioms, this module formalizes Appendices A, B, and D of `arXiv:2403.19909v4`:
- **Appendix A (`main.tex:750-758`)**: isoenergy reservoir derivative `(∂n̄/∂n)_ε` and repaired
  entropy-production laws for `s^μ = S n^μ` in open and vorticity-instanton flows.
- **Appendix B (`main.tex:777-781`)**: Pfaffian identity `Ω_{μν} {}^*Ω^{μν} = 4 Pf(Ω)` and
  `(Ω_{μν} {}^*Ω^{μν})^2 = 16 det Ω`, kernel degeneracy (`rank ≤ 2`) for alternating `4 × 4`
  matrices, and homentropic conservation `∂_μ n^μ = ∂_μ h^μ = 0` with
  `∂_μ Σ^μ = -(1/2) F_{μν} {}^*F^{μν}`.
- **Appendix D (`main.tex:790-861`, `\la{V}`, `\la{53}`, `[F5]`)**: electromagnetic tensor
  `F(E, B)`, leading-order stationary spatial kinetic helicity `Σ = w^2 (∇ × u) - 2 p_0 B`,
  rotating equilibrium spin current, Vilenkin's low-temperature Fermi-gas comparison, `[F5]`
  liquid-state correction, and the antiparticle current difference characterization.

## Formalization Notes

- **Erratum 10 (`main.tex:753, 756`)**: Under signature `(-, +, +, +)`, `p_μ n^μ = -n w`, so
  contracting `\la{46}` with `n^ν` yields `∂_μ s^μ = +(∂n̄/∂n)_ε (∂_μ n^μ)` and
  `∂_μ s^μ = -(k / 4) (∂n̄/∂n)_ε Ω_{μν} {}^*Ω^{μν}` rather than the printed opposite signs
  (`erratum_entropy_production_sign`).
- **Erratum 11 (`main.tex:778`)**: For an alternating `4 × 4` real matrix `Ω`,
  `{}^*Ω^{μν} Ω_{μν} = 4 Pf(Ω)` (so `|{}^*Ω^{μν} Ω_{μν}| = 4 √(det Ω)`), missing a factor of `4`
  and overlooking negative Pfaffians (`erratum_pfaffian_dualContract_factor`).
-/

public section

namespace Papers.arxiv_2403_19909

open PaperLib PaperLib.Dynamics
open scoped Matrix Topology

/-! ### Internal helpers -/

section Helpers

open scoped ContDiff

private theorem cdCoord {d : ℕ} (j : Fin d) :
    ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ x j) :=
  contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j

private theorem partialDeriv_coord_eq {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ y j) x = if i = j then 1 else 0 := by
  split_ifs with h
  exacts [h ▸ partialDeriv_coord_self i x, partialDeriv_coord_of_ne h x]

private theorem sum_eq_zero_of_skew_quad {f : Fin 4 → Fin 4 → ℝ}
    (hf : ∀ a b, f b a = -f a b) (u : Fin 4 → ℝ) :
    ∑ ν : Fin 4, (∑ μ : Fin 4, u μ * f μ ν) * u ν = 0 := by
  have hneg : (∑ ν : Fin 4, (∑ μ : Fin 4, u μ * f μ ν) * u ν) =
      -(∑ ν : Fin 4, (∑ μ : Fin 4, u μ * f μ ν) * u ν) := by
    simp_rw [Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hf μ ν]
    ring
  linarith

private theorem pair4_isoMomentum_self (eps : ℝ → ℝ → ℝ) (S : ℝ) {n : Fin 4 → ℝ}
    (hn : IsTimelikeCurrent n) :
    pair4 (isoMomentum eps S n) n =
      -(particleDensity n * isoEnthalpy eps (particleDensity n) S) := by
  have h1 := neg_pressure_eq_pair4_add_energy eps S hn
  have h2 := isoPressure_apply eps (particleDensity n) S
  linarith

private theorem hasDerivAt_uncurry_comp {eps : ℝ → ℝ → ℝ} {n S : ℝ → ℝ} {dn dS t₀ : ℝ}
    (heps : DifferentiableAt ℝ (Function.uncurry eps) (n t₀, S t₀))
    (hn : HasDerivAt n dn t₀) (hS : HasDerivAt S dS t₀) :
    HasDerivAt (fun t ↦ eps (n t) (S t))
      (isoEnthalpy eps (n t₀) (S t₀) * dn + isoTemperature eps (n t₀) (S t₀) * dS) t₀ := by
  let f : ℝ × ℝ → ℝ := Function.uncurry eps
  have h1 : isoEnthalpy eps (n t₀) (S t₀) = fderiv ℝ f (n t₀, S t₀) (1, 0) := by
    rw [isoEnthalpy_apply]
    change deriv (f ∘ fun r : ℝ ↦ (r, S t₀)) (n t₀) = _
    exact (heps.hasFDerivAt.comp_hasDerivAt (n t₀)
      ((hasDerivAt_id' (n t₀)).prodMk (hasDerivAt_const (n t₀) (S t₀)))).deriv
  have h2 : isoTemperature eps (n t₀) (S t₀) = fderiv ℝ f (n t₀, S t₀) (0, 1) := by
    rw [isoTemperature_apply]
    change deriv (f ∘ fun s : ℝ ↦ (n t₀, s)) (S t₀) = _
    exact (heps.hasFDerivAt.comp_hasDerivAt (S t₀)
      ((hasDerivAt_const (S t₀) (n t₀)).prodMk (hasDerivAt_id' (S t₀)))).deriv
  have hcomp := heps.hasFDerivAt.comp_hasDerivAt t₀ (HasDerivAt.prodMk hn hS)
  refine hcomp.congr_deriv ?_
  have hvec : (dn, dS) = dn • (1, 0) + dS • (0, 1) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]
  change fderiv ℝ f (n t₀, S t₀) (dn, dS) = _
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← h1, ← h2]
  ring

private theorem dualContract_eq_four_mul_pfaffian_aux {M : Fin 4 → Fin 4 → ℝ}
    (hM : ∀ a b, M b a = -M a b) :
    dualContract M M = 4 * (M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2) := by
  have hdiag : ∀ a, M a a = 0 := fun a ↦ by linarith [hM a a]
  have lc0132 : leviCivita4 0 1 3 2 = -1 := by
    rw [leviCivita4_swap23 0 1 2 3, leviCivita4_0123]
  have lc0213 : leviCivita4 0 2 1 3 = -1 := by
    rw [leviCivita4_swap12 0 1 2 3, leviCivita4_0123]
  have lc0231 : leviCivita4 0 2 3 1 = 1 := by
    rw [leviCivita4_swap23 0 2 1 3, lc0213, neg_neg]
  have lc0312 : leviCivita4 0 3 1 2 = 1 := by
    rw [leviCivita4_swap13 0 2 1 3, lc0213, neg_neg]
  have lc0321 : leviCivita4 0 3 2 1 = -1 := by
    rw [leviCivita4_swap13 0 1 2 3, leviCivita4_0123]
  have lc1203 : leviCivita4 1 2 0 3 = 1 := by rw [leviCivita4_swap_pairs, lc0312]
  have lc1230 : leviCivita4 1 2 3 0 = -1 := by rw [leviCivita4_swap23 1 2 0 3, lc1203]
  have lc1302 : leviCivita4 1 3 0 2 = -1 := by rw [leviCivita4_swap_pairs, lc0213]
  have lc1320 : leviCivita4 1 3 2 0 = 1 := by rw [leviCivita4_swap23 1 3 0 2, lc1302, neg_neg]
  have lc2301 : leviCivita4 2 3 0 1 = 1 := by rw [leviCivita4_swap_pairs, leviCivita4_0123]
  have lc2310 : leviCivita4 2 3 1 0 = -1 := by rw [leviCivita4_swap23 2 3 0 1, lc2301]
  have hdt01 : dualTensor M 0 1 = M 2 3 := by
    rw [dualTensor_apply]
    simp only [Fin.sum_univ_four, leviCivita4_eq_zero_02, leviCivita4_eq_zero_03,
      leviCivita4_eq_zero_12, leviCivita4_eq_zero_13, leviCivita4_eq_zero_23,
      zero_mul, add_zero, zero_add]
    rw [leviCivita4_0123, lc0132, hM 2 3]; ring
  have hdt02 : dualTensor M 0 2 = -M 1 3 := by
    rw [dualTensor_apply]
    simp only [Fin.sum_univ_four, leviCivita4_eq_zero_02, leviCivita4_eq_zero_03,
      leviCivita4_eq_zero_12, leviCivita4_eq_zero_13, leviCivita4_eq_zero_23,
      zero_mul, add_zero, zero_add]
    rw [lc0213, lc0231, hM 1 3]; ring
  have hdt03 : dualTensor M 0 3 = M 1 2 := by
    rw [dualTensor_apply]
    simp only [Fin.sum_univ_four, leviCivita4_eq_zero_02, leviCivita4_eq_zero_03,
      leviCivita4_eq_zero_12, leviCivita4_eq_zero_13, leviCivita4_eq_zero_23,
      zero_mul, add_zero, zero_add]
    rw [lc0312, lc0321, hM 1 2]; ring
  have hdt12 : dualTensor M 1 2 = M 0 3 := by
    rw [dualTensor_apply]
    simp only [Fin.sum_univ_four, leviCivita4_eq_zero_02, leviCivita4_eq_zero_03,
      leviCivita4_eq_zero_12, leviCivita4_eq_zero_13, leviCivita4_eq_zero_23,
      zero_mul, add_zero, zero_add]
    rw [lc1203, lc1230, hM 0 3]; ring
  have hdt13 : dualTensor M 1 3 = -M 0 2 := by
    rw [dualTensor_apply]
    simp only [Fin.sum_univ_four, leviCivita4_eq_zero_02, leviCivita4_eq_zero_03,
      leviCivita4_eq_zero_12, leviCivita4_eq_zero_13, leviCivita4_eq_zero_23,
      zero_mul, add_zero, zero_add]
    rw [lc1302, lc1320, hM 0 2]; ring
  have hdt23 : dualTensor M 2 3 = M 0 1 := by
    rw [dualTensor_apply]
    simp only [Fin.sum_univ_four, leviCivita4_eq_zero_02, leviCivita4_eq_zero_03,
      leviCivita4_eq_zero_12, leviCivita4_eq_zero_13, leviCivita4_eq_zero_23,
      zero_mul, add_zero, zero_add]
    rw [lc2301, lc2310, hM 0 1]; ring
  rw [dualContract_apply, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, hdiag, dualTensor_diag, mul_zero, add_zero, zero_add]
  have hs : ∀ i j : Fin 4, M j i * dualTensor M j i = M i j * dualTensor M i j := fun i j ↦ by
    rw [hM i j, dualTensor_antisymm M i j]; ring
  rw [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3,
    hdt01, hdt02, hdt03, hdt12, hdt13, hdt23]
  ring

private theorem contDiffAt_comp_fin {d n : ℕ} {m : WithTop ℕ∞} {f : (Fin d → ℝ) → Fin n → ℝ}
    {x : Fin d → ℝ} (hf : ContDiffAt ℝ m f x) (i : Fin n) :
    ContDiffAt ℝ m (fun y ↦ f y i) x :=
  (contDiffAt_pi.mp hf) i

private theorem partialDeriv_spatialVec (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (t : ℝ) (y : Fin 3 → ℝ)
    {σ : Fin 4} (hpσ : DifferentiableAt ℝ (fun z ↦ p z σ) ![t, y 0, y 1, y 2]) (i : Fin 3) :
    partialDeriv i (fun z : Fin 3 → ℝ ↦ p ![t, z 0, z 1, z 2] σ) y =
      partialDeriv i.succ (fun z ↦ p z σ) ![t, y 0, y 1, y 2] := by
  change partialDeriv i ((fun z ↦ p z σ) ∘ fun z ↦ ![t, z 0, z 1, z 2]) y = _
  rw [partialDeriv_comp_vec (g := fun z ↦ p z σ) (φ := fun z ↦ ![t, z 0, z 1, z 2]) hpσ
    (differentiableAt_pi.mpr fun k ↦ by
      fin_cases k; exacts [differentiableAt_const t, (differentiable_apply 0).differentiableAt,
        (differentiable_apply 1).differentiableAt, (differentiable_apply 2).differentiableAt]) i]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    partialDeriv_const, mul_zero, zero_add, partialDeriv_coord_eq]
  fin_cases i <;> norm_num

end Helpers

/-! ### Appendix A: Vorticity instantons, entropy production, and Erratum 10 -/

section AppendixA

open scoped ContDiff

/-- Isoenergy reservoir density derivative `(∂n̄ / ∂n)_ε = S - n (∂_n ε / ∂_S ε)`
(`main.tex:753`, `FootnoteE` at `main.tex:1129`). -/
noncomputable def reservoirIsoEnergyDeriv (eps : ℝ → ℝ → ℝ) (n S : ℝ) : ℝ :=
  S - n * (isoEnthalpy eps n S / isoTemperature eps n S)

theorem reservoirIsoEnergyDeriv_def (eps : ℝ → ℝ → ℝ) :
    reservoirIsoEnergyDeriv eps =
      fun n S ↦ S - n * (isoEnthalpy eps n S / isoTemperature eps n S) := by
  rfl

@[simp] theorem reservoirIsoEnergyDeriv_apply (eps : ℝ → ℝ → ℝ) (n S : ℝ) :
    reservoirIsoEnergyDeriv eps n S =
      S - n * (isoEnthalpy eps n S / isoTemperature eps n S) := by
  rfl

/-- Along an isoenergy curve `d(ε(n(t), S(t)))/dt = 0`, the derivative of `n̄(t) = n(t) S(t)`
with respect to `n` equals `reservoirIsoEnergyDeriv eps (n t₀) (S t₀)`. -/
theorem isoEnergy_reservoirDeriv_eq {eps : ℝ → ℝ → ℝ} {n S : ℝ → ℝ} {dn dS t₀ : ℝ}
    (hn : HasDerivAt n dn t₀) (hS : HasDerivAt S dS t₀) (hdn : dn ≠ 0)
    (heps : ContDiffAt ℝ 2 (Function.uncurry eps) (n t₀, S t₀))
    (hT : isoTemperature eps (n t₀) (S t₀) ≠ 0)
    (hiso : deriv (fun t ↦ eps (n t) (S t)) t₀ = 0) :
    deriv (fun t ↦ n t * S t) t₀ / dn = reservoirIsoEnergyDeriv eps (n t₀) (S t₀) := by
  have heps' := hasDerivAt_uncurry_comp (heps.differentiableAt (by norm_num)) hn hS
  rw [heps'.deriv] at hiso
  have hdS : dS = -(isoEnthalpy eps (n t₀) (S t₀) / isoTemperature eps (n t₀) (S t₀)) * dn := by
    have hmul : dS * isoTemperature eps (n t₀) (S t₀) =
        -(isoEnthalpy eps (n t₀) (S t₀) * dn) := by linarith
    rw [eq_div_of_mul_eq hT hmul]; ring
  rw [(hn.fun_mul hS).deriv, hdS, reservoirIsoEnergyDeriv_apply]
  field_simp [hdn]
  ring

/-- **Repaired Appendix A entropy-production law (`main.tex:753`)**: contracting `\la{46}` with
`n^ν` yields `∂_μ s^μ = +(∂n̄ / ∂n)_ε (∂_μ n^μ)` (no minus sign). -/
theorem div4_entropyCurrent_eq {eps : ℝ → ℝ → ℝ} {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {S : (Fin 4 → ℝ) → ℝ} {Ω : Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (htime : IsTimelikeCurrent (nVec x)) (hn : DifferentiableAt ℝ nVec x)
    (hS : DifferentiableAt ℝ S x)
    (hT : isoTemperature eps (particleDensity (nVec x)) (S x) ≠ 0)
    (hΩ : ∀ a b, Ω b a = -Ω a b)
    (heuler : ∀ ν : Fin 4,
      ∑ μ : Fin 4, nVec x μ * Ω μ ν + isoMomentum eps (S x) (nVec x) ν * div4 nVec x =
        isoTemperature eps (particleDensity (nVec x)) (S x) * partialDeriv ν S x) :
    div4 (entropyCurrent S nVec) x =
      reservoirIsoEnergyDeriv eps (particleDensity (nVec x)) (S x) * div4 nVec x := by
  have hcon : ∑ ν : Fin 4, nVec x ν * partialDeriv ν S x =
      -(particleDensity (nVec x) * isoEnthalpy eps (particleDensity (nVec x)) (S x) /
        isoTemperature eps (particleDensity (nVec x)) (S x)) * div4 nVec x := by
    have hsum := Finset.sum_congr rfl fun ν (_ : ν ∈ Finset.univ) ↦
      congrArg (· * nVec x ν) (heuler ν)
    simp only [add_mul, Finset.sum_add_distrib, sum_eq_zero_of_skew_quad hΩ, zero_add] at hsum
    have hp : (∑ ν : Fin 4, isoMomentum eps (S x) (nVec x) ν * div4 nVec x * nVec x ν) =
        pair4 (isoMomentum eps (S x) (nVec x)) (nVec x) * div4 nVec x := by
      rw [pair4_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    have hrhs : (∑ ν : Fin 4, isoTemperature eps (particleDensity (nVec x)) (S x) *
        partialDeriv ν S x * nVec x ν) =
        (∑ ν : Fin 4, nVec x ν * partialDeriv ν S x) *
          isoTemperature eps (particleDensity (nVec x)) (S x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hp, pair4_isoMomentum_self eps (S x) htime, hrhs] at hsum
    rw [eq_div_of_mul_eq hT hsum.symm]
    ring
  have hdivS : div4 (entropyCurrent S nVec) x =
      (∑ μ : Fin 4, nVec x μ * partialDeriv μ S x) + S x * div4 nVec x := by
    rw [div4_apply, div4_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hfn : (fun y ↦ entropyCurrent S nVec y μ) = fun y ↦ S y * nVec y μ :=
      funext fun y ↦ entropyCurrent_apply S nVec y μ
    rw [hfn, partialDeriv_mul μ hS (differentiableAt_pi.mp hn μ)]
    ring
  rw [hdivS, hcon, reservoirIsoEnergyDeriv_apply]
  ring

/-- **Repaired Appendix A vorticity-instanton entropy law (`main.tex:756`)**: substituting
`\eq{C}` gives `∂_μ s^μ = -(k / 4) (∂n̄ / ∂n)_ε Ω_{μν} {}^*Ω^{μν}`. -/
theorem div4_entropyCurrent_vorticity_eq {eps : ℝ → ℝ → ℝ} {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {S : (Fin 4 → ℝ) → ℝ} {Ω : Fin 4 → Fin 4 → ℝ} {k : ℝ} {x : Fin 4 → ℝ}
    (htime : IsTimelikeCurrent (nVec x)) (hn : DifferentiableAt ℝ nVec x)
    (hS : DifferentiableAt ℝ S x)
    (hT : isoTemperature eps (particleDensity (nVec x)) (S x) ≠ 0)
    (hΩ : ∀ a b, Ω b a = -Ω a b)
    (heuler : ∀ ν : Fin 4,
      ∑ μ : Fin 4, nVec x μ * Ω μ ν + isoMomentum eps (S x) (nVec x) ν * div4 nVec x =
        isoTemperature eps (particleDensity (nVec x)) (S x) * partialDeriv ν S x)
    (hanom : div4 nVec x = -(k / 4 : ℝ) * dualContract Ω Ω) :
    div4 (entropyCurrent S nVec) x =
      -(k / 4 : ℝ) * reservoirIsoEnergyDeriv eps (particleDensity (nVec x)) (S x) *
        dualContract Ω Ω := by
  rw [div4_entropyCurrent_eq htime hn hS hT hΩ heuler, hanom]
  ring

/-- **Erratum 10 (`main.tex:753, 756`)**: Smooth timelike instanton fluid witness satisfying
`\la{46}` and `\eq{C}` with `k = 2`, `Ω = curl4 p 0`, `dualContract Ω Ω = -2`, `div4 s 0 = 1`,
refuting `-(∂n̄ / ∂n)_ε (∂_μ n^μ) = -1` and `+(k / 4) (∂n̄ / ∂n)_ε Ω ⋅ {}^*Ω = -1`. -/
theorem erratum_entropy_production_sign :
    ∃ (eps : ℝ → ℝ → ℝ) (nVec : (Fin 4 → ℝ) → Fin 4 → ℝ) (S : (Fin 4 → ℝ) → ℝ)
      (x : Fin 4 → ℝ) (k : ℝ),
      ContDiff ℝ ∞ (Function.uncurry eps) ∧ ContDiff ℝ ∞ nVec ∧ ContDiff ℝ ∞ S ∧
      IsTimelikeCurrent (nVec x) ∧
      isoTemperature eps (particleDensity (nVec x)) (S x) ≠ 0 ∧
      (∀ ν : Fin 4,
        ∑ μ : Fin 4, nVec x μ * curl4 (fun y ↦ isoMomentum eps (S y) (nVec y)) x μ ν +
            isoMomentum eps (S x) (nVec x) ν * div4 nVec x =
          isoTemperature eps (particleDensity (nVec x)) (S x) * partialDeriv ν S x) ∧
      dualContract (curl4 (fun y ↦ isoMomentum eps (S y) (nVec y)) x)
        (curl4 (fun y ↦ isoMomentum eps (S y) (nVec y)) x) = -2 ∧
      div4 nVec x = -(k / 4 : ℝ) *
        dualContract (curl4 (fun y ↦ isoMomentum eps (S y) (nVec y)) x)
          (curl4 (fun y ↦ isoMomentum eps (S y) (nVec y)) x) ∧
      div4 (entropyCurrent S nVec) x = 1 ∧
      div4 (entropyCurrent S nVec) x ≠
        -(reservoirIsoEnergyDeriv eps (particleDensity (nVec x)) (S x) * div4 nVec x) ∧
      div4 (entropyCurrent S nVec) x ≠
        (k / 4 : ℝ) * reservoirIsoEnergyDeriv eps (particleDensity (nVec x)) (S x) *
          dualContract (curl4 (fun y ↦ isoMomentum eps (S y) (nVec y)) x)
            (curl4 (fun y ↦ isoMomentum eps (S y) (nVec y)) x) := by
  let eps : ℝ → ℝ → ℝ := fun r s ↦ r + s
  let nVec : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![2 + y 0, y 2, -y 1, y 0]
  let S : (Fin 4 → ℝ) → ℝ := fun y ↦ 3 - y 0 + y 3
  let x : Fin 4 → ℝ := 0
  let p : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ isoMomentum eps (S y) (nVec y)
  have heps_cd : ContDiff ℝ ∞ (Function.uncurry eps) := contDiff_fst.add contDiff_snd
  have hn_cd : ContDiff ℝ ∞ nVec := contDiff_pi.mpr fun μ ↦ by
    fin_cases μ
    exacts [contDiff_const.add (cdCoord 0), cdCoord 2, (cdCoord 1).neg, cdCoord 0]
  have hS_cd : ContDiff ℝ ∞ S := (contDiff_const.sub (cdCoord 0)).add (cdCoord 3)
  have hn_diff : DifferentiableAt ℝ nVec x :=
    (hn_cd.differentiable (WithTop.coe_ne_zero.mpr (by decide))).differentiableAt
  have hS_diff : DifferentiableAt ℝ S x :=
    (hS_cd.differentiable (WithTop.coe_ne_zero.mpr (by decide))).differentiableAt
  have h0 : nVec x 0 = 2 := by simp [nVec, x]
  have h1 : nVec x 1 = 0 := by simp [nVec, x]
  have h2 : nVec x 2 = 0 := by simp [nVec, x]
  have h3 : nVec x 3 = 0 := by simp [nVec, x]
  have htime : IsTimelikeCurrent (nVec x) := by
    rw [isTimelikeCurrent_iff, minkowskiDot_apply, h0, h1, h2, h3]; norm_num
  have hdens : particleDensity (nVec x) = 2 := by
    rw [particleDensity_apply, minkowskiDot_apply, h0, h1, h2, h3,
      show -(-(2 * 2) + 0 * 0 + 0 * 0 + 0 * 0 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hw_eq : ∀ r s, isoEnthalpy eps r s = 1 := fun r s ↦ by
    rw [isoEnthalpy_apply]; exact ((hasDerivAt_id r).add_const s).deriv
  have hT_eq : isoTemperature eps (particleDensity (nVec x)) (S x) = 1 := by
    rw [isoTemperature_apply]
    exact ((hasDerivAt_id (S x)).const_add (particleDensity (nVec x))).deriv
  have hp_mom : p x = ![-1, 0, 0, 0] := by
    ext μ
    simp only [p, isoMomentum_apply, hw_eq, one_mul, lowerIndex_apply, fourVelocity_apply, hdens]
    fin_cases μ <;> simp [h0, h1, h2, h3]
  have hn_pd : ∀ i μ : Fin 4, partialDeriv i (fun y ↦ nVec y μ) x =
      if μ = 0 then (if i = 0 then 1 else 0)
      else if μ = 1 then (if i = 2 then 1 else 0)
      else if μ = 2 then (if i = 1 then -1 else 0)
      else (if i = 0 then 1 else 0) := fun i μ ↦ by
    fin_cases μ
    · change partialDeriv i (fun y ↦ (2 : ℝ) + y 0) x = _
      rw [partialDeriv_add i (differentiableAt_const 2) (differentiableAt_apply 0 x),
        partialDeriv_const, partialDeriv_coord_eq, zero_add]; rfl
    · change partialDeriv i (fun y ↦ y 2) x = _
      rw [partialDeriv_coord_eq]; rfl
    · change partialDeriv i (fun y ↦ -(y 1)) x = if i = 1 then -1 else 0
      rw [partialDeriv_neg, partialDeriv_coord_eq]; split_ifs <;> norm_num
    · change partialDeriv i (fun y ↦ y 0) x = _
      rw [partialDeriv_coord_eq]; rfl
  have hdivn : div4 nVec x = 1 := by
    rw [div4_apply, Fin.sum_univ_four, hn_pd 0 0, hn_pd 1 1, hn_pd 2 2, hn_pd 3 3]
    norm_num
  have hdS : ∀ ν : Fin 4, partialDeriv ν S x = ![-1, 0, 0, 1] ν := fun ν ↦ by
    have hdiff1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ 3 - y 0) x :=
      (differentiableAt_const 3).sub (differentiableAt_apply 0 x)
    change partialDeriv ν (fun y ↦ (3 - y 0) + y 3) x = _
    rw [partialDeriv_add ν hdiff1 (differentiableAt_apply 3 x),
      partialDeriv_sub ν (differentiableAt_const 3) (differentiableAt_apply 0 x),
      partialDeriv_const, zero_sub, partialDeriv_coord_eq, partialDeriv_coord_eq]
    fin_cases ν <;> simp
  have hdens_pd : ∀ i : Fin 4, partialDeriv i (fun y ↦ particleDensity (nVec y)) x =
      if i = 0 then 1 else 0 := fun i ↦ by
    have hf : HasFDerivAt (fun y ↦ particleDensity (nVec y))
        ((-pair4CLM (lowerIndex (fourVelocity (nVec x)))).comp (fderiv ℝ nVec x)) x :=
      (hasFDerivAt_particleDensity htime).comp x hn_diff.hasFDerivAt
    rw [partialDeriv_apply, hf.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, pair4CLM_apply,
      pair4_def, lowerIndex_apply, fourVelocity_apply, hdens]
    have hfp : ∀ μ, (fderiv ℝ nVec x (Pi.single i (1 : ℝ))) μ =
        partialDeriv i (fun y ↦ nVec y μ) x := fun μ ↦ by
      have hev := congrArg (fun L ↦ L (Pi.single i (1 : ℝ)))
        ((hasFDerivAt_apply (𝕜 := ℝ) μ (nVec x)).comp x hn_diff.hasFDerivAt).fderiv
      simpa only [partialDeriv_apply, Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply] using hev.symm
    simp_rw [hfp, Fin.sum_univ_four, h0, h1, h2, h3, minkowskiSign_zero, hn_pd i 0]
    fin_cases i <;> norm_num
  have hdens_diff : DifferentiableAt ℝ (fun y ↦ particleDensity (nVec y)) x :=
    (hasFDerivAt_particleDensity htime).differentiableAt.comp x hn_diff
  have hp_pd : ∀ i μ : Fin 4, partialDeriv i (fun y ↦ p y μ) x =
      (minkowskiSign μ * partialDeriv i (fun y ↦ nVec y μ) x -
        minkowskiSign μ * nVec x μ * partialDeriv i (fun y ↦ particleDensity (nVec y)) x / 2) /
        2 := fun i μ ↦ by
    have hpfn : (fun y ↦ p y μ) =
        fun y ↦ (minkowskiSign μ * nVec y μ) / particleDensity (nVec y) := funext fun y ↦ by
      simp only [p, isoMomentum_apply, hw_eq, one_mul, lowerIndex_apply, fourVelocity_apply]
      ring
    rw [hpfn, partialDeriv_div i ((differentiableAt_pi.mp hn_diff μ).const_mul _) hdens_diff
        (particleDensity_ne_zero htime),
      partialDeriv_const_mul, hdens]
    ring
  have hc01 : curl4 p x 0 1 = 0 := by
    rw [curl4_apply, hp_pd 0 1, hp_pd 1 0, hn_pd 0 1, hn_pd 1 0, hdens_pd 1, h0, h1]; norm_num
  have hc02 : curl4 p x 0 2 = 0 := by
    rw [curl4_apply, hp_pd 0 2, hp_pd 2 0, hn_pd 0 2, hn_pd 2 0, hdens_pd 2, h0, h2]; norm_num
  have hc03 : curl4 p x 0 3 = 1 / 2 := by
    rw [curl4_apply, hp_pd 0 3, hp_pd 3 0, hn_pd 0 3, hn_pd 3 0, hdens_pd 3, h0, h3,
      minkowskiSign_three]; norm_num
  have hc12 : curl4 p x 1 2 = -1 := by
    rw [curl4_apply, hp_pd 1 2, hp_pd 2 1, hn_pd 1 2, hn_pd 2 1, h1, h2,
      minkowskiSign_one, minkowskiSign_two]; norm_num
  have hc13 : curl4 p x 1 3 = 0 := by
    rw [curl4_apply, hp_pd 1 3, hp_pd 3 1, hn_pd 1 3, hn_pd 3 1, h1, h3]; norm_num
  have hc23 : curl4 p x 2 3 = 0 := by
    rw [curl4_apply, hp_pd 2 3, hp_pd 3 2, hn_pd 2 3, hn_pd 3 2, h2, h3]; norm_num
  have heuler : ∀ ν : Fin 4,
      ∑ μ : Fin 4, nVec x μ * curl4 p x μ ν + isoMomentum eps (S x) (nVec x) ν * div4 nVec x =
        isoTemperature eps (particleDensity (nVec x)) (S x) * partialDeriv ν S x := fun ν ↦ by
    rw [Fin.sum_univ_four, h0, h1, h2, h3, zero_mul, zero_mul, zero_mul, add_zero, add_zero,
      add_zero, hdivn, mul_one, hT_eq, one_mul, hdS ν]
    change 2 * curl4 p x 0 ν + p x ν = _
    rw [hp_mom]
    fin_cases ν
    · change 2 * curl4 p x 0 0 + ![-1, 0, 0, 0] 0 = ![-1, 0, 0, 1] 0
      rw [curl4_diag]; norm_num
    · change 2 * curl4 p x 0 1 + ![-1, 0, 0, 0] 1 = ![-1, 0, 0, 1] 1
      rw [hc01]; norm_num
    · change 2 * curl4 p x 0 2 + ![-1, 0, 0, 0] 2 = ![-1, 0, 0, 1] 2
      rw [hc02]; norm_num
    · change 2 * curl4 p x 0 3 + ![-1, 0, 0, 0] 3 = ![-1, 0, 0, 1] 3
      rw [hc03]; norm_num
  have hdc : dualContract (curl4 p x) (curl4 p x) = -2 := by
    rw [dualContract_eq_four_mul_pfaffian_aux (curl4_antisymm p x),
      hc01, hc23, hc02, hc13, hc03, hc12]
    norm_num
  have hres : reservoirIsoEnergyDeriv eps (particleDensity (nVec x)) (S x) = 1 := by
    rw [reservoirIsoEnergyDeriv_apply, hT_eq, hdens, hw_eq]
    have hSx : S x = 3 := by simp [S, x]
    rw [hSx]; norm_num
  have hdivs : div4 (entropyCurrent S nVec) x = 1 := by
    rw [div4_entropyCurrent_eq htime hn_diff hS_diff (by rw [hT_eq]; exact one_ne_zero)
      (fun a b ↦ curl4_antisymm p x a b) heuler, hres, hdivn, mul_one]
  refine ⟨eps, nVec, S, x, 2, heps_cd, hn_cd, hS_cd, htime,
    by rw [hT_eq]; exact one_ne_zero, heuler, hdc, by rw [hdivn, hdc]; norm_num, hdivs, ?_, ?_⟩
  · rw [hdivs, hres, hdivn]; norm_num
  · rw [hdivs, hres, hdc]; norm_num

end AppendixA

/-! ### Appendix B: Homentropic flows, Pfaffian, and Erratum 11 -/

section AppendixB

/-- **Pfaffian identity (`main.tex:778`)**: for any `4 × 4` alternating real matrix `M`,
`M_{μν} {}^*M^{μν} = 4 Pf(M)`. -/
theorem dualContract_eq_four_mul_pfaffian {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsAlternating) : dualContract M M = 4 * hM.pfaffian (m := 2) := by
  change dualContract (fun i j ↦ M i j) (fun i j ↦ M i j) = _
  rw [dualContract_eq_four_mul_pfaffian_aux (fun a b ↦ hM.apply_symm a b), hM.pfaffian_two]

/-- Squared and modulus determinant relations for an alternating `4 × 4` real matrix:
`(M_{μν} {}^*M^{μν})^2 = 16 det M` and `|M_{μν} {}^*M^{μν}| = 4 √(det M)`. -/
theorem dualContract_sq_eq_sixteen_mul_det {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsAlternating) :
    (dualContract M M) ^ 2 = 16 * M.det ∧ |dualContract M M| = 4 * Real.sqrt M.det := by
  have hpf := dualContract_eq_four_mul_pfaffian hM
  have hsq : (hM.pfaffian (m := 2)) ^ 2 = M.det := hM.pfaffian_sq_eq_det (m := 2)
  refine ⟨by rw [hpf, ← hsq]; ring, ?_⟩
  rw [hpf, abs_mul, show |(4 : ℝ)| = 4 by norm_num, ← hsq, Real.sqrt_sq_eq_abs]

/-- **Erratum 11 (`main.tex:778`)**: For `M = !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; ...]`
(`M 0 1 = -1`, `M 2 3 = 1`), `M.det = 1`, `Real.sqrt M.det = 1`, and `dualContract M M = -4`,
refuting both `{}^*M^{μν} M_{μν} = √(det M)` and `|{}^*M^{μν} M_{μν}| = √(det M)`. -/
theorem erratum_pfaffian_dualContract_factor :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      M.IsAlternating ∧ M.det = 1 ∧ Real.sqrt M.det = 1 ∧
      dualContract M M = -4 ∧
      dualContract M M ≠ Real.sqrt M.det ∧
      |dualContract M M| ≠ Real.sqrt M.det := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
  have hM : M.IsAlternating := Matrix.isAlternating_iff.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num [M],
      fun i ↦ by fin_cases i <;> norm_num [M]⟩
  have hpf : hM.pfaffian (m := 2) = -1 := by
    rw [hM.pfaffian_two]
    change M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 = -1
    norm_num [M]
  have hdet : M.det = 1 := by rw [← hM.pfaffian_sq_eq_det (m := 2), hpf]; norm_num
  have hsqrt : Real.sqrt M.det = 1 := by rw [hdet, Real.sqrt_one]
  have hdc : dualContract M M = -4 := by
    rw [dualContract_eq_four_mul_pfaffian hM, hpf]; norm_num
  exact ⟨M, hM, hdet, hsqrt, hdc, by rw [hdc, hsqrt]; norm_num, by rw [hdc, hsqrt]; norm_num⟩

/-- **Kernel degeneracy for alternating `4 × 4` matrices (`main.tex:777-778`)**: if `M` is
alternating and has a nonzero left kernel vector `v`, then `M.det = 0`, `hM.pfaffian = 0`,
`dualContract M M = 0`, and `M.rank ≤ 2`. -/
theorem alternating4_det_eq_zero_of_kernel {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsAlternating) (hker : ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ ∀ ν, ∑ μ, v μ * M μ ν = 0) :
    M.det = 0 ∧ hM.pfaffian (m := 2) = 0 ∧ dualContract M M = 0 ∧ M.rank ≤ 2 := by
  obtain ⟨v, hv0, hv⟩ := hker
  have hMv : M *ᵥ v = 0 := by
    ext μ
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hneg : (∑ ν : Fin 4, M μ ν * v ν) = -(∑ ν : Fin 4, v ν * M ν μ) := by
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [hM.apply_symm μ ν]; ring
    rw [hneg, hv μ, neg_zero]
  have hdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hMv⟩
  have hpf : hM.pfaffian (m := 2) = 0 := by
    have hsq : (hM.pfaffian (m := 2)) ^ 2 = 0 := (hM.pfaffian_sq_eq_det (m := 2)).trans hdet
    exact sq_eq_zero_iff.mp hsq
  have hdc : dualContract M M = 0 := by
    rw [dualContract_eq_four_mul_pfaffian hM, hpf, mul_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, v i₀ ≠ 0 := Function.ne_iff.mp hv0
  let f : Fin 3 → Fin 4 := i₀.succAbove
  let N : Matrix (Fin 3) (Fin 3) ℝ := M.submatrix f f
  have hN : N.IsAlternating := hM.submatrix f
  have hNdet : N.det = 0 := hN.det_eq_zero_of_odd ⟨1, rfl⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hNdet
  let w : Fin 4 → ℝ := i₀.insertNth 0 c
  have hw0 : w ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hc0
    exact Function.ne_iff.mpr ⟨f a, by simpa [w, f] using ha⟩
  have hwi₀ : w i₀ = 0 := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i₀ 0 c
  have hMw_succ : ∀ b : Fin 3, (M *ᵥ w) (f b) = 0 := fun b ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_succAbove _ i₀, hwi₀, mul_zero, zero_add]
    have hsum : (∑ a : Fin 3, M (f b) (f a) * w (f a)) = (N *ᵥ c) b := by
      rw [Matrix.mulVec_apply]
      simp only [dotProduct, Matrix.row_apply, Matrix.submatrix_apply, f, N, w,
        Fin.insertNth_apply_succAbove]
    rw [hsum, hc, Pi.zero_apply]
  have hMw_i0 : (M *ᵥ w) i₀ = 0 := by
    have hdot : (∑ μ : Fin 4, v μ * (M *ᵥ w) μ) = 0 := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun ν _ ↦ by
        simp_rw [← mul_assoc, ← Finset.sum_mul, hv ν, zero_mul]
    rw [Fin.sum_univ_succAbove _ i₀] at hdot
    have htail : (∑ b : Fin 3, v (f b) * (M *ᵥ w) (f b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [hMw_succ b, mul_zero]
    rw [htail, add_zero] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hi₀
  have hMw : M *ᵥ w = 0 := by
    ext μ
    by_cases hμ : μ = i₀
    · subst hμ; exact hMw_i0
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hμ
      exact hMw_succ b
  have hli : LinearIndependent ℝ ![v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : (∑ j : Fin 2, g j • ![v, w] j) i₀ = 0 := congrFun hg i₀
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwi₀, mul_zero, add_zero] at h0
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h0).resolve_right hi₀
    have hg1 : g 1 = 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
      have hj0 : (∑ k : Fin 2, g k • ![v, w] k) j = 0 := congrFun hg j
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg0, zero_mul, zero_add] at hj0
      exact (mul_eq_zero.mp hj0).resolve_right hj
    fin_cases i <;> assumption
  have hspan_le : Submodule.span ℝ (Set.range ![v, w]) ≤ LinearMap.ker M.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hMv
    · exact hMw
  have hker_ge : 2 ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
    have hfr := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at hfr
    exact hfr.symm.trans_le (Submodule.finrank_mono hspan_le)
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  have hrank : M.rank ≤ 2 := by rw [Matrix.rank]; omega
  exact ⟨hdet, hpf, hdc, hrank⟩

/-- **Appendix B homentropic Euler degeneracy (`main.tex:777-779`)**: in a homentropic timelike
flow with nonzero enthalpy (`w ≠ 0`), `\la{46}` forces `∂_μ n^μ = 0`, `n^μ Ω_{μν} = 0`,
`det Ω = 0`, `Ω_{μν} {}^*Ω^{μν} = 0`, and `rank Ω ≤ 2`. -/
theorem homentropic_euler_degeneracy {eps : ℝ → ℝ → ℝ} {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {S : (Fin 4 → ℝ) → ℝ} {Ω : Matrix (Fin 4) (Fin 4) ℝ} {x : Fin 4 → ℝ}
    (hS_hom : ∀ ν : Fin 4, partialDeriv ν S x = 0)
    (hw : isoEnthalpy eps (particleDensity (nVec x)) (S x) ≠ 0)
    (htime : IsTimelikeCurrent (nVec x))
    (hΩ : ∀ a b, Ω b a = -Ω a b)
    (heuler : ∀ ν : Fin 4,
      ∑ μ : Fin 4, nVec x μ * Ω μ ν + isoMomentum eps (S x) (nVec x) ν * div4 nVec x =
        isoTemperature eps (particleDensity (nVec x)) (S x) * partialDeriv ν S x) :
    div4 nVec x = 0 ∧
    (∀ ν : Fin 4, ∑ μ : Fin 4, nVec x μ * Ω μ ν = 0) ∧
    Ω.det = 0 ∧
    dualContract Ω Ω = 0 ∧
    Ω.rank ≤ 2 := by
  have hdiv : div4 nVec x = 0 := by
    have hsum := Finset.sum_congr rfl fun ν (_ : ν ∈ Finset.univ) ↦
      congrArg (· * nVec x ν) (heuler ν)
    simp only [hS_hom, mul_zero, zero_mul, Finset.sum_const_zero, add_mul,
      Finset.sum_add_distrib, sum_eq_zero_of_skew_quad hΩ, zero_add] at hsum
    have hp : (∑ ν : Fin 4, isoMomentum eps (S x) (nVec x) ν * div4 nVec x * nVec x ν) =
        pair4 (isoMomentum eps (S x) (nVec x)) (nVec x) * div4 nVec x := by
      rw [pair4_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hp, pair4_isoMomentum_self eps (S x) htime] at hsum
    have hnw : -(particleDensity (nVec x) *
        isoEnthalpy eps (particleDensity (nVec x)) (S x)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (particleDensity_ne_zero htime) hw)
    exact (mul_eq_zero.mp hsum).resolve_left hnw
  have hker : ∀ ν : Fin 4, ∑ μ : Fin 4, nVec x μ * Ω μ ν = 0 := fun ν ↦ by
    have hv := heuler ν
    rw [hS_hom ν, mul_zero, hdiv, mul_zero, add_zero] at hv
    exact hv
  have hn_ne : nVec x ≠ 0 := fun h0 ↦ by
    have ht := (isTimelikeCurrent_iff (nVec x)).mp htime
    rw [h0, minkowskiDot_apply] at ht
    norm_num at ht
  have hΩ_alt : Ω.IsAlternating :=
    (Matrix.isAlternating_iff_transpose_eq_neg (fun z hz ↦ by linarith) Ω).mpr
      (Matrix.ext fun a b ↦ by
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using hΩ a b)
  obtain ⟨hdet, _, hdc, hrank⟩ := alternating4_det_eq_zero_of_kernel hΩ_alt ⟨nVec x, hn_ne, hker⟩
  exact ⟨hdiv, hker, hdet, hdc, hrank⟩

/-- **Appendix B homentropic conservation & kinetic helicity anomaly (`main.tex:779-781`)**: when
`Ω = vorticityTensor p (curl4 A) x` with `C^2` fields `p, A, Θ` and `π = p + A + ∂Θ`,
homentropy yields `∂_μ n^μ = 0`, `∂_μ h^μ = 0`, and `∂_μ Σ^μ = -(1 / 2) F_{μν} {}^*F^{μν}`. -/
theorem homentropic_helicity_anomaly {eps : ℝ → ℝ → ℝ} {nVec p A : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {S Θ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hS_hom : ∀ ν : Fin 4, partialDeriv ν S x = 0)
    (hw : isoEnthalpy eps (particleDensity (nVec x)) (S x) ≠ 0)
    (htime : IsTimelikeCurrent (nVec x))
    (hp : ContDiffAt ℝ 2 p x) (hA : ContDiffAt ℝ 2 A x) (hΘ : ContDiffAt ℝ 2 Θ x)
    (heuler : ∀ ν : Fin 4,
      ∑ μ : Fin 4, nVec x μ * vorticityTensor p (curl4 A) x μ ν +
          isoMomentum eps (S x) (nVec x) ν * div4 nVec x =
        isoTemperature eps (particleDensity (nVec x)) (S x) * partialDeriv ν S x) :
    div4 nVec x = 0 ∧
    div4 (helicityCurrent (fun y ρ ↦ p y ρ + A y ρ + partialDeriv ρ Θ y)) x = 0 ∧
    div4 (kineticHelicity p (curl4 A)) x =
      -(1 / 2 : ℝ) * dualContract (curl4 A x) (curl4 A x) := by
  have hΩ_skew : ∀ a b, vorticityTensor p (curl4 A) x b a =
      -vorticityTensor p (curl4 A) x a b := fun a b ↦ by
    simp only [vorticityTensor_apply, curl4_antisymm p x a b, curl4_antisymm A x a b]; ring
  obtain ⟨hdiv, _, _, hdc_vort, _⟩ :=
    homentropic_euler_degeneracy hS_hom hw htime hΩ_skew heuler
  let π₀ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ρ ↦ p y ρ + A y ρ
  let G : (Fin 4 → ℝ) → Fin 4 → ℝ :=
    fun y μ ↦ (2 / 2 : ℝ) * ∑ ν : Fin 4, partialDeriv ν Θ y * dualTensor (curl4 π₀ y) μ ν
  have hπ₀_cd : ContDiffAt ℝ 2 π₀ x := hp.add hA
  have hp_diff : DifferentiableAt ℝ p x := hp.differentiableAt (by norm_num)
  have hA_diff : DifferentiableAt ℝ A x := hA.differentiableAt (by norm_num)
  have hcurl_eq : curl4 π₀ x = vorticityTensor p (curl4 A) x := funext fun μ ↦ funext fun ν ↦
    (vorticityTensor_canonical hp_diff hA_diff μ ν).symm
  have hdiv_h0 : div4 (helicityCurrent π₀) x = 0 := by
    rw [div4_helicityCurrent hπ₀_cd, hcurl_eq, hdc_vort, mul_zero]
  have hdiv_G : div4 G x = 0 := div4_gauge_shift_eq_zero_at 2 hπ₀_cd hΘ
  have hev : ∀ᶠ y in 𝓝 x,
      helicityCurrent (fun z ρ ↦ p z ρ + A z ρ + partialDeriv ρ Θ z) y =
        fun μ ↦ helicityCurrent π₀ y μ + G y μ := by
    filter_upwards [hπ₀_cd.eventually (by norm_num), hΘ.eventually (by norm_num)] with y hyπ hyΘ
    ext μ
    have hsh := helicityCurrent_gauge_shift (hyπ.differentiableAt (by norm_num)) hyΘ μ
    simpa [π₀, G] using hsh
  have hhel_diff : DifferentiableAt ℝ (helicityCurrent π₀) x := by
    rw [helicityCurrent_def, differentiableAt_pi]
    exact fun μ ↦ DifferentiableAt.fun_sum fun ν _ ↦ DifferentiableAt.fun_sum fun lam _ ↦
      DifferentiableAt.fun_sum fun σ _ ↦ (((contDiffAt_comp_fin hπ₀_cd ν).differentiableAt
        (by norm_num)).mul
          (differentiableAt_partialDeriv (contDiffAt_comp_fin hπ₀_cd σ) lam)).const_mul _
  have hG_diff : DifferentiableAt ℝ G x := by
    rw [differentiableAt_pi]
    intro μ
    have hdt_eq : ∀ (y : Fin 4 → ℝ) (ν : Fin 4), dualTensor (curl4 π₀ y) μ ν =
        ∑ lam : Fin 4, ∑ σ : Fin 4,
          leviCivita4 μ ν lam σ * partialDeriv lam (fun z ↦ π₀ z σ) y := fun y ν ↦ by
      rw [dualTensor_apply]
      have h2 : (∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ *
          partialDeriv σ (fun z ↦ π₀ z lam) y) = -(∑ lam : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν lam σ * partialDeriv lam (fun z ↦ π₀ z σ) y) := by
        rw [Finset.sum_comm]; simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [leviCivita4_swap23]; ring
      simp only [curl4_apply, mul_sub, Finset.sum_sub_distrib, h2]; ring
    have hdt_diff : ∀ ν : Fin 4, DifferentiableAt ℝ (fun y ↦ dualTensor (curl4 π₀ y) μ ν) x :=
      fun ν ↦ by
        rw [show (fun y ↦ dualTensor (curl4 π₀ y) μ ν) = fun y ↦ ∑ lam : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν lam σ * partialDeriv lam (fun z ↦ π₀ z σ) y from
          funext fun y ↦ hdt_eq y ν]
        exact DifferentiableAt.fun_sum fun lam _ ↦ DifferentiableAt.fun_sum fun σ _ ↦
          (differentiableAt_partialDeriv (contDiffAt_comp_fin hπ₀_cd σ) lam).const_mul _
    exact (DifferentiableAt.fun_sum fun ν _ ↦
      (differentiableAt_partialDeriv hΘ ν).mul (hdt_diff ν)).const_mul _
  have hdiv_pi : div4 (helicityCurrent (fun y ρ ↦ p y ρ + A y ρ + partialDeriv ρ Θ y)) x = 0 := by
    rw [div4_apply]
    have hterms : ∀ μ : Fin 4,
        partialDeriv μ
            (fun y ↦ helicityCurrent (fun z ρ ↦ p z ρ + A z ρ + partialDeriv ρ Θ z) y μ)
          x = partialDeriv μ (fun y ↦ helicityCurrent π₀ y μ) x +
            partialDeriv μ (fun y ↦ G y μ) x := fun μ ↦ by
      have hevμ :
          (fun y ↦ helicityCurrent (fun z ρ ↦ p z ρ + A z ρ + partialDeriv ρ Θ z) y μ) =ᶠ[𝓝 x]
            fun y ↦ helicityCurrent π₀ y μ + G y μ := hev.mono fun y hy ↦ congrFun hy μ
      rw [partialDeriv_congr_eventuallyEq μ hevμ,
        partialDeriv_add μ
          (differentiableAt_pi.mp hhel_diff μ) (differentiableAt_pi.mp hG_diff μ)]
    simp_rw [hterms, Finset.sum_add_distrib]
    rw [← div4_apply, ← div4_apply, hdiv_h0, hdiv_G, add_zero]
  have hdiv_sig : div4 (kineticHelicity p (curl4 A)) x =
      -(1 / 2 : ℝ) * dualContract (curl4 A x) (curl4 A x) := by
    have h2 := two_mul_div4_kineticHelicity hp hA
    rw [hdc_vort, zero_sub] at h2
    linarith
  exact ⟨hdiv, hdiv_pi, hdiv_sig⟩

end AppendixB

/-! ### Appendix D: Comparison with Weyl fermions and Vilenkin's formula -/

section AppendixD

/-- Spatial 3-vector slice `Σ^i(t, y)` (`i = 1, 2, 3`) of the kinetic helicity 4-current
(`main.tex:807`). -/
noncomputable def spatialKineticHelicity (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (t : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  kineticHelicity p F ![t, y 0, y 1, y 2] i.succ

theorem spatialKineticHelicity_def (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (t : ℝ) (y : Fin 3 → ℝ) :
    spatialKineticHelicity p F t y = fun i ↦ kineticHelicity p F ![t, y 0, y 1, y 2] i.succ := by
  rfl

@[simp] theorem spatialKineticHelicity_apply (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (t : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    spatialKineticHelicity p F t y i = kineticHelicity p F ![t, y 0, y 1, y 2] i.succ := by
  rfl

/-- Standard 4D electromagnetic field strength tensor `F_{μν}` constructed from electric and
magnetic 3-vector fields `E, B : (Fin 4 → ℝ) → Fin 3 → ℝ`: `F_{0, i+1} = -E_i`,
`F_{i+1, 0} = E_i`, and `F_{j+1, k+1} = ∑ i, ε^{ijk} B_i` (`F_{23} = B_0, F_{31} = B_1,
F_{12} = B_2`). -/
noncomputable def emFieldEB (E B : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  Fin.cases (Fin.cases 0 (fun j ↦ -E x j))
    (fun i ↦ Fin.cases (E x i) (fun j ↦ ∑ k : Fin 3, leviCivita ![k, i, j] * B x k))

theorem emFieldEB_def (E B : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    emFieldEB E B x = Fin.cases (Fin.cases 0 (fun j ↦ -E x j))
      (fun i ↦ Fin.cases (E x i) (fun j ↦ ∑ k : Fin 3, leviCivita ![k, i, j] * B x k)) := by
  rfl

@[simp] theorem emFieldEB_zero_zero (E B : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    emFieldEB E B x 0 0 = 0 := by rfl

@[simp] theorem emFieldEB_zero_succ (E B : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ)
    (j : Fin 3) : emFieldEB E B x 0 j.succ = -E x j := by rfl

@[simp] theorem emFieldEB_succ_zero (E B : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ)
    (i : Fin 3) : emFieldEB E B x i.succ 0 = E x i := by rfl

@[simp] theorem emFieldEB_succ_succ (E B : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ)
    (i j : Fin 3) :
    emFieldEB E B x i.succ j.succ = ∑ k : Fin 3, leviCivita ![k, i, j] * B x k := by rfl

/-- Antisymmetry `F_{νμ} = -F_{μν}` of `emFieldEB`. -/
theorem emFieldEB_antisymm (E B : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    emFieldEB E B x ν μ = -emFieldEB E B x μ ν := by
  cases μ using Fin.cases with
  | zero =>
    cases ν using Fin.cases with
    | zero => simp
    | succ j => simp
  | succ i =>
    cases ν using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [emFieldEB_succ_succ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsw : (![k, j, i] : Fin 3 → Fin 3) = ![k, i, j] ∘ Equiv.swap 1 2 := by
        ext m; fin_cases m <;> rfl
      rw [hsw, leviCivita_comp_swap (by decide)]
      ring

private theorem leviCivita3_012 : leviCivita (![0, 1, 2] : Fin 3 → Fin 3) = 1 := by
  have h : (![0, 1, 2] : Fin 3 → Fin 3) = id := by ext i; fin_cases i <;> rfl
  rw [h, leviCivita_id]

private theorem leviCivita3_eval (k i j : Fin 3) :
    leviCivita ![k, i, j] =
      if (k, i, j) = (0, 1, 2) ∨ (k, i, j) = (1, 2, 0) ∨ (k, i, j) = (2, 0, 1) then 1
      else if (k, i, j) = (0, 2, 1) ∨ (k, i, j) = (1, 0, 2) ∨ (k, i, j) = (2, 1, 0) then -1
      else 0 := by
  have h120 : leviCivita (![1, 2, 0] : Fin 3 → Fin 3) = 1 := by
    have h1 : (![1, 2, 0] : Fin 3 → Fin 3) = ![1, 0, 2] ∘ Equiv.swap 1 2 := by
      ext m; fin_cases m <;> rfl
    have h2 : (![1, 0, 2] : Fin 3 → Fin 3) = ![0, 1, 2] ∘ Equiv.swap 0 1 := by
      ext m; fin_cases m <;> rfl
    rw [h1, leviCivita_comp_swap (by decide), h2, leviCivita_comp_swap (by decide),
      leviCivita3_012]
    ring
  have h201 : leviCivita (![2, 0, 1] : Fin 3 → Fin 3) = 1 := by
    have h1 : (![2, 0, 1] : Fin 3 → Fin 3) = ![0, 2, 1] ∘ Equiv.swap 0 1 := by
      ext m; fin_cases m <;> rfl
    have h2 : (![0, 2, 1] : Fin 3 → Fin 3) = ![0, 1, 2] ∘ Equiv.swap 1 2 := by
      ext m; fin_cases m <;> rfl
    rw [h1, leviCivita_comp_swap (by decide), h2, leviCivita_comp_swap (by decide),
      leviCivita3_012]
    ring
  have h021 : leviCivita (![0, 2, 1] : Fin 3 → Fin 3) = -1 := by
    have h1 : (![0, 2, 1] : Fin 3 → Fin 3) = ![0, 1, 2] ∘ Equiv.swap 1 2 := by
      ext m; fin_cases m <;> rfl
    rw [h1, leviCivita_comp_swap (by decide), leviCivita3_012]
  have h102 : leviCivita (![1, 0, 2] : Fin 3 → Fin 3) = -1 := by
    have h1 : (![1, 0, 2] : Fin 3 → Fin 3) = ![0, 1, 2] ∘ Equiv.swap 0 1 := by
      ext m; fin_cases m <;> rfl
    rw [h1, leviCivita_comp_swap (by decide), leviCivita3_012]
  have h210 : leviCivita (![2, 1, 0] : Fin 3 → Fin 3) = -1 := by
    have h1 : (![2, 1, 0] : Fin 3 → Fin 3) = ![0, 1, 2] ∘ Equiv.swap 0 2 := by
      ext m; fin_cases m <;> rfl
    rw [h1, leviCivita_comp_swap (by decide), leviCivita3_012]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    first
    | exact leviCivita3_012
    | exact h120
    | exact h201
    | exact h021
    | exact h102
    | exact h210
    | exact leviCivita_eq_zero_of_eq (i := 0) (j := 1) (by decide) rfl
    | exact leviCivita_eq_zero_of_eq (i := 0) (j := 2) (by decide) rfl
    | exact leviCivita_eq_zero_of_eq (i := 1) (j := 2) (by decide) rfl

/-- Standard magnetic components `F_{23} = B_0`, `F_{31} = B_1`, `F_{12} = B_2` for
`emFieldEB`. -/
theorem emFieldEB_magnetic_components (E B : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    emFieldEB E B x 2 3 = B x 0 ∧ emFieldEB E B x 3 1 = B x 1 ∧ emFieldEB E B x 1 2 = B x 2 := by
  have h23 : emFieldEB E B x (1 : Fin 3).succ (2 : Fin 3).succ = B x 0 := by
    rw [emFieldEB_succ_succ, Fin.sum_univ_three]
    simp only [leviCivita3_eval]
    norm_num
  have h31 : emFieldEB E B x (2 : Fin 3).succ (0 : Fin 3).succ = B x 1 := by
    rw [emFieldEB_succ_succ, Fin.sum_univ_three]
    simp only [leviCivita3_eval]
    norm_num
  have h12 : emFieldEB E B x (0 : Fin 3).succ (1 : Fin 3).succ = B x 2 := by
    rw [emFieldEB_succ_succ, Fin.sum_univ_three]
    simp only [leviCivita3_eval]
    norm_num
  exact ⟨h23, h31, h12⟩

/-- **Leading-order stationary kinetic helicity (`main.tex:807-810`)**: for a stationary flow
(`∂_0 p_σ = 0`) with `p_0 = -w` and `p_i = w u_i` and purely magnetic `E = 0`,
`Σ = w^2 (∇ × u) - 2 p_0 B` (with exact cancellation of `∇w × u` even for non-constant `w`). -/
theorem spatialKineticHelicity_stationary_leading
    {p : (Fin 4 → ℝ) → Fin 4 → ℝ} {B : (Fin 4 → ℝ) → Fin 3 → ℝ}
    {w : (Fin 3 → ℝ) → ℝ} {u : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {t : ℝ} {y : Fin 3 → ℝ}
    (hp : DifferentiableAt ℝ p ![t, y 0, y 1, y 2])
    (hw : DifferentiableAt ℝ w y) (hu : DifferentiableAt ℝ u y)
    (hstat : ∀ σ : Fin 4, partialDeriv 0 (fun z ↦ p z σ) ![t, y 0, y 1, y 2] = 0)
    (hp0 : ∀ z : Fin 3 → ℝ, p ![t, z 0, z 1, z 2] 0 = -w z)
    (hpi : ∀ (z : Fin 3 → ℝ) (i : Fin 3), spatialVec p t z i = w z * u z i) :
    spatialKineticHelicity p (emFieldEB 0 B) t y =
      (w y) ^ 2 • curl3D u y - (2 * p ![t, y 0, y 1, y 2] 0) • B ![t, y 0, y 1, y 2] := by
  let x : Fin 4 → ℝ := ![t, y 0, y 1, y 2]
  have hp_comp : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z ↦ p z σ) x :=
    fun σ ↦ differentiableAt_pi.mp hp σ
  have hpx0 : p x 0 = -w y := hp0 y
  have hpxi : ∀ i : Fin 3, p x i.succ = w y * u y i := fun i ↦ by
    simpa [spatialVec_apply, x] using hpi y i
  have hpd0 : ∀ k : Fin 3,
      partialDeriv k.succ (fun z ↦ p z 0) x = -partialDeriv k w y := fun k ↦ by
    rw [← partialDeriv_spatialVec p t y (hp_comp 0) k]
    rw [show (fun z : Fin 3 → ℝ ↦ p ![t, z 0, z 1, z 2] 0) = fun z ↦ -w z from funext hp0,
      partialDeriv_neg]
  have hpdi : ∀ (k i : Fin 3), partialDeriv k.succ (fun z ↦ p z i.succ) x =
      partialDeriv k w y * u y i + w y * partialDeriv k (fun z ↦ u z i) y := fun k i ↦ by
    rw [← partialDeriv_spatialVec p t y (hp_comp i.succ) k]
    have hfn : (fun z : Fin 3 → ℝ ↦ p ![t, z 0, z 1, z 2] i.succ) = fun z ↦ w z * u z i :=
      funext fun z ↦ by simpa [spatialVec_apply] using hpi z i
    rw [hfn, partialDeriv_mul k hw (differentiableAt_pi.mp hu i)]
  have lc0132 : leviCivita4 0 1 3 2 = -1 := by
    rw [leviCivita4_swap23 0 1 2 3, leviCivita4_0123]
  have lc0213 : leviCivita4 0 2 1 3 = -1 := by
    rw [leviCivita4_swap12 0 1 2 3, leviCivita4_0123]
  have lc0231 : leviCivita4 0 2 3 1 = 1 := by
    rw [leviCivita4_swap23 0 2 1 3, lc0213, neg_neg]
  have lc0312 : leviCivita4 0 3 1 2 = 1 := by
    rw [leviCivita4_swap13 0 2 1 3, lc0213, neg_neg]
  have lc0321 : leviCivita4 0 3 2 1 = -1 := by
    rw [leviCivita4_swap13 0 1 2 3, leviCivita4_0123]
  have lc1023 : leviCivita4 1 0 2 3 = -1 := by rw [leviCivita4_swap01 0 1 2 3, leviCivita4_0123]
  have lc1032 : leviCivita4 1 0 3 2 = 1 := by rw [leviCivita4_swap01 0 1 3 2, lc0132, neg_neg]
  have lc1203 : leviCivita4 1 2 0 3 = 1 := by rw [leviCivita4_swap_pairs, lc0312]
  have lc1230 : leviCivita4 1 2 3 0 = -1 := by rw [leviCivita4_swap23 1 2 0 3, lc1203]
  have lc1302 : leviCivita4 1 3 0 2 = -1 := by rw [leviCivita4_swap_pairs, lc0213]
  have lc1320 : leviCivita4 1 3 2 0 = 1 := by rw [leviCivita4_swap23 1 3 0 2, lc1302, neg_neg]
  have lc2013 : leviCivita4 2 0 1 3 = 1 := by rw [leviCivita4_swap01 0 2 1 3, lc0213, neg_neg]
  have lc2031 : leviCivita4 2 0 3 1 = -1 := by rw [leviCivita4_swap01 0 2 3 1, lc0231]
  have lc2103 : leviCivita4 2 1 0 3 = -1 := by rw [leviCivita4_swap02 0 1 2 3, leviCivita4_0123]
  have lc2130 : leviCivita4 2 1 3 0 = 1 := by rw [leviCivita4_swap23 2 1 0 3, lc2103, neg_neg]
  have lc2301 : leviCivita4 2 3 0 1 = 1 := by rw [leviCivita4_swap_pairs, leviCivita4_0123]
  have lc2310 : leviCivita4 2 3 1 0 = -1 := by rw [leviCivita4_swap23 2 3 0 1, lc2301]
  have lc3012 : leviCivita4 3 0 1 2 = -1 := by rw [leviCivita4_swap01 0 3 1 2, lc0312]
  have lc3021 : leviCivita4 3 0 2 1 = 1 := by rw [leviCivita4_swap01 0 3 2 1, lc0321, neg_neg]
  have lc3102 : leviCivita4 3 1 0 2 = 1 := by rw [leviCivita4_swap01 1 3 0 2, lc1302, neg_neg]
  have lc3120 : leviCivita4 3 1 2 0 = -1 := by rw [leviCivita4_swap23 3 1 0 2, lc3102]
  have lc3201 : leviCivita4 3 2 0 1 = -1 := by rw [leviCivita4_swap01 2 3 0 1, lc2301]
  have lc3210 : leviCivita4 3 2 1 0 = 1 := by rw [leviCivita4_swap23 3 2 0 1, lc3201, neg_neg]
  obtain ⟨hB23, hB31, hB12⟩ := emFieldEB_magnetic_components 0 B x
  have hB32 : emFieldEB 0 B x 3 2 = -B x 0 := by rw [emFieldEB_antisymm, hB23]
  have hB13 : emFieldEB 0 B x 1 3 = -B x 1 := by rw [emFieldEB_antisymm, hB31]
  have hB21 : emFieldEB 0 B x 2 1 = -B x 2 := by rw [emFieldEB_antisymm, hB12]
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  have hE1 : emFieldEB 0 B x 0 1 = 0 ∧ emFieldEB 0 B x 1 0 = 0 :=
    ⟨(emFieldEB_zero_succ 0 B x 0).trans (by simp), (emFieldEB_succ_zero 0 B x 0).trans (by simp)⟩
  have hE2 : emFieldEB 0 B x 0 2 = 0 ∧ emFieldEB 0 B x 2 0 = 0 :=
    ⟨(emFieldEB_zero_succ 0 B x 1).trans (by simp), (emFieldEB_succ_zero 0 B x 1).trans (by simp)⟩
  have hE3 : emFieldEB 0 B x 0 3 = 0 ∧ emFieldEB 0 B x 3 0 = 0 :=
    ⟨(emFieldEB_zero_succ 0 B x 2).trans (by simp), (emFieldEB_succ_zero 0 B x 2).trans (by simp)⟩
  have hk_expand : ∀ i : Fin 3,
      spatialKineticHelicity p (emFieldEB 0 B) t y i =
        ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 i.succ ν lam σ *
          (p x ν * (partialDeriv lam (fun z ↦ p z σ) x + emFieldEB 0 B x lam σ)) := fun i ↦ by
    rw [spatialKineticHelicity_apply, kineticHelicity_apply]
  ext i
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  fin_cases i
  · change spatialKineticHelicity p (emFieldEB 0 B) t y 0 =
        w y ^ 2 * curl3D u y 0 - 2 * p ![t, y 0, y 1, y 2] 0 * B ![t, y 0, y 1, y 2] 0
    rw [hk_expand 0, hs0, curl3D_apply_zero]
    simp only [Fin.sum_univ_four, leviCivita4_eq_zero_01, leviCivita4_eq_zero_02,
      leviCivita4_eq_zero_03, leviCivita4_eq_zero_12, leviCivita4_eq_zero_13,
      leviCivita4_eq_zero_23, zero_mul, add_zero, zero_add]
    rw [lc1023, lc1032, lc1203, lc1230, lc1302, lc1320,
      hstat 2, hstat 3, hE2.1, hE2.2, hE3.1, hE3.2, hB23, hB32,
      ← hs1, ← hs2, hpdi 1 2, hpdi 2 1, hpd0 1, hpd0 2, hpxi 1, hpxi 2, hpx0]
    ring
  · change spatialKineticHelicity p (emFieldEB 0 B) t y 1 =
        w y ^ 2 * curl3D u y 1 - 2 * p ![t, y 0, y 1, y 2] 0 * B ![t, y 0, y 1, y 2] 1
    rw [hk_expand 1, hs1, curl3D_apply_one]
    simp only [Fin.sum_univ_four, leviCivita4_eq_zero_01, leviCivita4_eq_zero_02,
      leviCivita4_eq_zero_03, leviCivita4_eq_zero_12, leviCivita4_eq_zero_13,
      leviCivita4_eq_zero_23, zero_mul, add_zero, zero_add]
    rw [lc2013, lc2031, lc2103, lc2130, lc2301, lc2310,
      hstat 1, hstat 3, hE1.1, hE1.2, hE3.1, hE3.2, hB13, hB31,
      ← hs0, ← hs2, hpdi 2 0, hpdi 0 2, hpd0 0, hpd0 2, hpxi 0, hpxi 2, hpx0]
    ring
  · change spatialKineticHelicity p (emFieldEB 0 B) t y 2 =
        w y ^ 2 * curl3D u y 2 - 2 * p ![t, y 0, y 1, y 2] 0 * B ![t, y 0, y 1, y 2] 2
    rw [hk_expand 2, hs2, curl3D_apply_two]
    simp only [Fin.sum_univ_four, leviCivita4_eq_zero_01, leviCivita4_eq_zero_02,
      leviCivita4_eq_zero_03, leviCivita4_eq_zero_12, leviCivita4_eq_zero_13,
      leviCivita4_eq_zero_23, zero_mul, add_zero, zero_add]
    rw [lc3012, lc3021, lc3102, lc3120, lc3201, lc3210,
      hstat 1, hstat 2, hE1.1, hE1.2, hE2.1, hE2.2, hB12, hB21,
      ← hs0, ← hs1, hpdi 0 1, hpdi 1 0, hpd0 0, hpd0 1, hpxi 0, hpxi 1, hpx0]
    ring

/-- The curl of a solid-body rotation field `z ↦ ω × z` equals `2 • ω`. -/
theorem curl3D_crossProduct_const (ω y : Fin 3 → ℝ) :
    curl3D (fun z ↦ ω ⨯₃ z) y = (2 : ℝ) • ω := by
  have hd : ∀ (a : ℝ) (j : Fin 3) (b : ℝ) (k : Fin 3) (i : Fin 3),
      partialDeriv i (fun z : Fin 3 → ℝ ↦ a * z j - b * z k) y =
        a * (if i = j then 1 else 0) - b * (if i = k then 1 else 0) := fun a j b k i ↦ by
    rw [partialDeriv_sub i ((differentiableAt_apply j y).const_mul a)
        ((differentiableAt_apply k y).const_mul b),
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord_eq,
      partialDeriv_coord_eq]
  ext i
  rw [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change curl3D (fun z ↦ ω ⨯₃ z) y 0 = 2 * ω 0
    rw [curl3D_apply_zero,
      show (fun z : Fin 3 → ℝ ↦ (ω ⨯₃ z) 2) = fun z ↦ ω 0 * z 1 - ω 1 * z 0 from rfl,
      show (fun z : Fin 3 → ℝ ↦ (ω ⨯₃ z) 1) = fun z ↦ ω 2 * z 0 - ω 0 * z 2 from rfl,
      hd (ω 0) 1 (ω 1) 0 1, hd (ω 2) 0 (ω 0) 2 2]
    norm_num; ring
  · change curl3D (fun z ↦ ω ⨯₃ z) y 1 = 2 * ω 1
    rw [curl3D_apply_one,
      show (fun z : Fin 3 → ℝ ↦ (ω ⨯₃ z) 0) = fun z ↦ ω 1 * z 2 - ω 2 * z 1 from rfl,
      show (fun z : Fin 3 → ℝ ↦ (ω ⨯₃ z) 2) = fun z ↦ ω 0 * z 1 - ω 1 * z 0 from rfl,
      hd (ω 1) 2 (ω 2) 1 2, hd (ω 0) 1 (ω 1) 0 0]
    norm_num; ring
  · change curl3D (fun z ↦ ω ⨯₃ z) y 2 = 2 * ω 2
    rw [curl3D_apply_two,
      show (fun z : Fin 3 → ℝ ↦ (ω ⨯₃ z) 1) = fun z ↦ ω 2 * z 0 - ω 0 * z 2 from rfl,
      show (fun z : Fin 3 → ℝ ↦ (ω ⨯₃ z) 0) = fun z ↦ ω 1 * z 2 - ω 2 * z 1 from rfl,
      hd (ω 2) 0 (ω 0) 2 0, hd (ω 1) 2 (ω 2) 1 1]
    norm_num; ring

/-- Rotating equilibrium formula (`\la{53}`, `main.tex:841-843`): adding solid-body rotation
`ω × z` shifts `curl3D u` by `2 • ω`, and at equilibrium `curl3D u = 0` yields
`Σ = 2 (w^2 ω - p_0 B)`. -/
theorem spatialKineticHelicity_rotating_equilibrium
    {p : (Fin 4 → ℝ) → Fin 4 → ℝ} {B : (Fin 4 → ℝ) → Fin 3 → ℝ}
    {w : (Fin 3 → ℝ) → ℝ} {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (ω : Fin 3 → ℝ)
    {t : ℝ} {y : Fin 3 → ℝ}
    (hp : DifferentiableAt ℝ p ![t, y 0, y 1, y 2])
    (hw : DifferentiableAt ℝ w y) (hu : DifferentiableAt ℝ u y)
    (hstat : ∀ σ : Fin 4, partialDeriv 0 (fun z ↦ p z σ) ![t, y 0, y 1, y 2] = 0)
    (hp0 : ∀ z : Fin 3 → ℝ, p ![t, z 0, z 1, z 2] 0 = -w z)
    (hpi : ∀ (z : Fin 3 → ℝ) (i : Fin 3), spatialVec p t z i = w z * (u z + ω ⨯₃ z) i)
    (heq : curl3D u y = 0) :
    spatialKineticHelicity p (emFieldEB 0 B) t y =
      (2 : ℝ) • ((w y) ^ 2 • ω - p ![t, y 0, y 1, y 2] 0 • B ![t, y 0, y 1, y 2]) := by
  let v : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z ↦ u z + ω ⨯₃ z
  have hcross_diff : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ ω ⨯₃ z) y :=
    differentiableAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact ((differentiableAt_apply 2 y).const_mul (ω 1)).sub
          ((differentiableAt_apply 1 y).const_mul (ω 2))
      · exact ((differentiableAt_apply 0 y).const_mul (ω 2)).sub
          ((differentiableAt_apply 2 y).const_mul (ω 0))
      · exact ((differentiableAt_apply 1 y).const_mul (ω 0)).sub
          ((differentiableAt_apply 0 y).const_mul (ω 1))
  have hv_diff : DifferentiableAt ℝ v y := hu.add hcross_diff
  have hcurl_v : curl3D v y = curl3D u y + (2 : ℝ) • ω := by
    have hpd : ∀ (k i : Fin 3), partialDeriv k (fun z ↦ v z i) y =
        partialDeriv k (fun z ↦ u z i) y + partialDeriv k (fun z ↦ (ω ⨯₃ z) i) y :=
      fun k i ↦ partialDeriv_add k (differentiableAt_pi.mp hu i)
        (differentiableAt_pi.mp hcross_diff i)
    ext i
    fin_cases i
    · change curl3D v y 0 = (curl3D u y + (2 : ℝ) • ω) 0
      rw [curl3D_apply_zero, hpd 1 2, hpd 2 1]
      have h0 : (2 : ℝ) • ω = curl3D (fun z ↦ ω ⨯₃ z) y := (curl3D_crossProduct_const ω y).symm
      rw [Pi.add_apply, curl3D_apply_zero, congrFun h0 0, curl3D_apply_zero]; ring
    · change curl3D v y 1 = (curl3D u y + (2 : ℝ) • ω) 1
      rw [curl3D_apply_one, hpd 2 0, hpd 0 2]
      have h0 : (2 : ℝ) • ω = curl3D (fun z ↦ ω ⨯₃ z) y := (curl3D_crossProduct_const ω y).symm
      rw [Pi.add_apply, curl3D_apply_one, congrFun h0 1, curl3D_apply_one]; ring
    · change curl3D v y 2 = (curl3D u y + (2 : ℝ) • ω) 2
      rw [curl3D_apply_two, hpd 0 1, hpd 1 0]
      have h0 : (2 : ℝ) • ω = curl3D (fun z ↦ ω ⨯₃ z) y := (curl3D_crossProduct_const ω y).symm
      rw [Pi.add_apply, curl3D_apply_two, congrFun h0 2, curl3D_apply_two]; ring
  rw [spatialKineticHelicity_stationary_leading hp hw hv_diff hstat hp0 hpi, hcurl_v, heq,
    zero_add]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- **Vilenkin low-temperature Fermi-gas comparison (`\la{V}`, `main.tex:801, 845`)**:
substituting `w = μ (1 + π^2 T^2 / (6 μ^2))` and `-p_0 = μ` into `2 (w^2 ω - p_0 B)` reproduces
`2 ((μ^2 + π^2 T^2 / 3) ω + μ B)` up to the `O(T^4)` remainder `(π^4 T^4 / (18 μ^2)) ω`. -/
theorem vilenkin_fermi_gas_comparison {μ T w p₀ : ℝ} {ω B : Fin 3 → ℝ} (hμ : μ ≠ 0)
    (hw : w = μ * (1 + Real.pi ^ 2 * T ^ 2 / (6 * μ ^ 2))) (hp₀ : -p₀ = μ) :
    (2 : ℝ) • (w ^ 2 • ω - p₀ • B) =
      (2 : ℝ) • ((μ ^ 2 + Real.pi ^ 2 * T ^ 2 / 3) • ω + μ • B) +
        (Real.pi ^ 4 * T ^ 4 / (18 * μ ^ 2)) • ω := by
  have hp : p₀ = -μ := by linarith
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hw, hp]
  field_simp [hμ]
  ring

/-- **Liquid-state correction `[F5]` (`main.tex:1146`)**: when `-p_0 = μ + T S`, the magnetic
contribution `-(2 p_0) B` equals `(2 (μ + T S)) B`. -/
theorem liquid_state_magnetic_correction {μ T S w p₀ : ℝ} {ω B : Fin 3 → ℝ}
    (hp₀ : -p₀ = μ + T * S) :
    -(2 * p₀) • B = (2 * (μ + T * S)) • B ∧
      (2 : ℝ) • (w ^ 2 • ω - p₀ • B) = (2 : ℝ) • (w ^ 2 • ω + (μ + T * S) • B) := by
  have hp : p₀ = -(μ + T * S) := by linarith
  refine ⟨?_, ?_⟩
  · ext i; simp only [Pi.smul_apply, smul_eq_mul, hp]; ring
  · ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hp]; ring

/-- **Antiparticle difference characterization (`main.tex:795`)**: when
`j(μ) = n(μ) + (1 / 2) Sig(μ)`, the relation `j(μ) - j(-μ) = Sig(μ)` holds if and only if
`n(μ) - n(-μ) = (1 / 2) (Sig(μ) + Sig(-μ))`. -/
theorem antiparticle_current_diff_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {j n Sig : ℝ → V} (hj : ∀ m : ℝ, j m = n m + (1 / 2 : ℝ) • Sig m) (μ : ℝ) :
    j μ - j (-μ) = Sig μ ↔ n μ - n (-μ) = (1 / 2 : ℝ) • (Sig μ + Sig (-μ)) := by
  rw [hj μ, hj (-μ)]
  have hhalf : Sig μ = (1 / 2 : ℝ) • Sig μ + (1 / 2 : ℝ) • Sig μ := by
    rw [← add_smul]; norm_num
  constructor <;> intro h
  · rw [smul_add]
    have h' : n μ - n (-μ) + (1 / 2 : ℝ) • Sig μ - (1 / 2 : ℝ) • Sig (-μ) =
        (1 / 2 : ℝ) • Sig μ + (1 / 2 : ℝ) • Sig μ := by
      calc n μ - n (-μ) + (1 / 2 : ℝ) • Sig μ - (1 / 2 : ℝ) • Sig (-μ)
          = (n μ + (1 / 2 : ℝ) • Sig μ) - (n (-μ) + (1 / 2 : ℝ) • Sig (-μ)) := by abel
        _ = Sig μ := h
        _ = (1 / 2 : ℝ) • Sig μ + (1 / 2 : ℝ) • Sig μ := hhalf
    have h'' : n μ - n (-μ) = (1 / 2 : ℝ) • Sig μ + (1 / 2 : ℝ) • Sig (-μ) := by
      calc n μ - n (-μ)
          = (n μ - n (-μ) + (1 / 2 : ℝ) • Sig μ - (1 / 2 : ℝ) • Sig (-μ)) -
              (1 / 2 : ℝ) • Sig μ + (1 / 2 : ℝ) • Sig (-μ) := by abel
        _ = ((1 / 2 : ℝ) • Sig μ + (1 / 2 : ℝ) • Sig μ) -
              (1 / 2 : ℝ) • Sig μ + (1 / 2 : ℝ) • Sig (-μ) := by rw [h']
        _ = (1 / 2 : ℝ) • Sig μ + (1 / 2 : ℝ) • Sig (-μ) := by abel
    exact h''
  · rw [smul_add] at h
    calc (n μ + (1 / 2 : ℝ) • Sig μ) - (n (-μ) + (1 / 2 : ℝ) • Sig (-μ))
        = (n μ - n (-μ)) + (1 / 2 : ℝ) • Sig μ - (1 / 2 : ℝ) • Sig (-μ) := by abel
      _ = ((1 / 2 : ℝ) • Sig μ + (1 / 2 : ℝ) • Sig (-μ)) +
            (1 / 2 : ℝ) • Sig μ - (1 / 2 : ℝ) • Sig (-μ) := by rw [h]
      _ = (1 / 2 : ℝ) • Sig μ + (1 / 2 : ℝ) • Sig μ := by abel
      _ = Sig μ := hhalf.symm

/-- When `n` is even in `μ` and `Sig` is odd in `μ` (such as the chiral magnetic term `2 μ B`),
`j(μ) - j(-μ) = Sig(μ)` holds identically. -/
theorem antiparticle_current_diff_of_even_odd {V : Type*} [AddCommGroup V] [Module ℝ V]
    {j n Sig : ℝ → V} (hj : ∀ m : ℝ, j m = n m + (1 / 2 : ℝ) • Sig m) (μ : ℝ)
    (hn : n (-μ) = n μ) (hSig : Sig (-μ) = -Sig μ) : j μ - j (-μ) = Sig μ :=
  (antiparticle_current_diff_iff hj μ).mpr (by rw [hn, hSig, sub_self, add_neg_cancel, smul_zero])

end AppendixD

end Papers.arxiv_2403_19909
