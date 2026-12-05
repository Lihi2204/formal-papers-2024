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

public import Papers.arxiv_2403_19909.HelicityAnomaly
public import Papers.arxiv_2403_19909.Thermodynamics

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spin, Spin-Orbit Coupling, and Antisymmetric Spin Current (`arXiv:2403.19909v1`)

Under standard Lean axioms, this module formalizes Section 11 and Appendix C of
`arXiv:2403.19909v1`: the covariant spin helicity `{}^*Ω^{μν} p_ν` and its decomposition
against `kineticHelicity`, the Schouten spin-orbit contraction identity, the zero-field and
electromagnetically repaired Newtonian Euler / spin-orbit equations, and the totally
antisymmetric rank-3 spin current `σ_{μαβ}`, spin tensor `σ_{αβ}`, dual spin tensor
`{}^*σ^{μν}`, and spin density `σ^ν = u_μ {}^*σ^{μν}`.

## Main declarations

- `covariantSpinHelicity`, `covariantSpinHelicity_eq_helicityCurrent_add`,
  `kineticHelicity_eq_covariantSpinHelicity_add`, `covariantSpinHelicity_zeroF`: decomposition of
  `{}^*Ω^{μν} p_ν` and `Σ^μ`.
- `dualTensor_contract_antisymm`, `covariantSpinHelicity_contract_vorticity`: Schouten identity
  `∑ μ, {}^*Ω^{μλ} Ω_{μν} = (1 / 4) δ^λ_ν Ω ⋅ {}^*Ω` and its contraction with `p`.
- `half_p_mul_div4_kineticHelicity_zeroF`, `spin_orbit_newtonian_euler_zeroF`,
  `half_p_mul_div4_kineticHelicity`, `spin_orbit_newtonian_euler_repaired`: exact zero-field
  and general-`F` spin-orbit identities.
- `antisym3`, `spinCurrentPaper`, `spinCurrent`, `spinTensor`, `dualSpinTensor`, `spinDensity`,
  `spinDensity_spinCurrent_eq`, `spinDensity_spinCurrentPaper_eq`: Appendix C spin current
  algebra and contraction with 4-velocity.
- `erratum_spin_div_identity_with_F`, `erratum_spin_orbit_euler_with_F`,
  `erratum_spin_orbit_euler_zero_k`, `erratum_spin_current_factor`: explicit counterexamples
  for the Section 11 (`F ≠ 0`) and Appendix C (`-1/6` vs `-1/2`) factor discrepancies.

## Source correspondence

- `main.tex` (`arXiv:2403.19909v1`), Section 11 (`\la{Sec11}`,
  `\la{48}`), Appendix C, and Footnote `[FFF]`.

## Formalization Notes

- **Erratum 9 (`main.tex:729-730`, `\la{48}`)**: When `F ≠ 0`, both
  `(1 / 2) p_ν ∂_μ Σ^μ = Σ^μ Ω_{μν}` and `n^μ ∂_μ p_ν + ∂_ν P = k Σ^μ Ω_{μν}` fail; the exact
  repaired Newtonian Euler equation retains the Lorentz force `F_{νλ} n^λ` and replaces `Σ^μ`
  by `covariantSpinHelicity p F x μ = {}^*Ω^{μλ} p_λ`.
- **Erratum 12 (`main.tex:787`, Appendix C)**: Under unnormalized 3-index antisymmetrization
  `antisym3`, `-(1 / 6) p_{[μ} (∂_α p_{β]} + F_{αβ]})` yields `σ^ν = (1 / 6) Σ^ν` rather than
  `(1 / 2) Σ^ν`; the exact prefactor is `-(1 / 2)` (`spinCurrent`), or `-3` under `(1/6)`-
  normalized antisymmetrization (where literal `-(1 / 6)` gives `-(1 / 36) antisym3`).
-/

public section

namespace Papers.arxiv_2403_19909

open PaperLib PaperLib.Dynamics
open scoped ContDiff Topology

/-! ### Internal helpers -/

section Helpers

private theorem sum_eq_zero_of_skew {ι : Type*} [Fintype ι] {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) : ∑ a : ι, ∑ b : ι, f a b = 0 := by
  linarith [show ∑ a : ι, ∑ b : ι, f a b = -∑ a : ι, ∑ b : ι, f a b by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ hf b a]

private theorem dualTensor_curl4_apply (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (μ ν : Fin 4) : dualTensor (curl4 p x) μ ν = ∑ lam : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν lam σ * partialDeriv lam (fun y ↦ p y σ) x := by
  rw [dualTensor_apply]
  have h2 : (∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ *
      partialDeriv σ (fun y ↦ p y lam) x) = -(∑ lam : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν lam σ * partialDeriv lam (fun y ↦ p y σ) x) := by
    rw [Finset.sum_comm]; simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [leviCivita4_swap23]; ring
  simp only [curl4_apply, mul_sub, Finset.sum_sub_distrib, h2]; ring

private theorem cdCoord {d : ℕ} (j : Fin d) : ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ x j) :=
  contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j

private theorem partialDeriv_coord_eq {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ y j) x = if i = j then 1 else 0 := by
  split_ifs with h; exacts [h ▸ partialDeriv_coord_self i x, partialDeriv_coord_of_ne h x]

private theorem leviCivita4_0132 : leviCivita4 0 1 3 2 = -1 := by
  rw [leviCivita4_swap23 0 1 2 3, leviCivita4_0123]

private theorem leviCivita4_1023 : leviCivita4 1 0 2 3 = -1 := by
  rw [leviCivita4_swap01 0 1 2 3, leviCivita4_0123]

private theorem leviCivita4_1032 : leviCivita4 1 0 3 2 = 1 := by
  rw [leviCivita4_swap01 0 1 3 2, leviCivita4_0132, neg_neg]

private theorem leviCivita4_2301 : leviCivita4 2 3 0 1 = 1 := by
  rw [leviCivita4_swap_pairs 0 1 2 3, leviCivita4_0123]

private theorem leviCivita4_2310 : leviCivita4 2 3 1 0 = -1 := by
  rw [leviCivita4_swap23 2 3 0 1, leviCivita4_2301]

private theorem leviCivita4_3201 : leviCivita4 3 2 0 1 = -1 := by
  rw [leviCivita4_swap01 2 3 0 1, leviCivita4_2301]

private theorem leviCivita4_3210 : leviCivita4 3 2 1 0 = 1 := by
  rw [leviCivita4_swap01 2 3 1 0, leviCivita4_2310, neg_neg]

private theorem curl4_A01 (a b : Fin 4) :
    curl4 (fun y : Fin 4 → ℝ ↦ ![0, y 0, 0, 0]) 0 a b =
      (if a = 0 ∧ b = 1 then 1 else 0) - (if b = 0 ∧ a = 1 then 1 else 0) := by
  have hpd : ∀ c d : Fin 4,
      partialDeriv c (fun y : Fin 4 → ℝ ↦ (![0, y 0, 0, 0] : Fin 4 → ℝ) d) 0 =
        if c = 0 ∧ d = 1 then 1 else 0 := fun c d ↦ by
    fin_cases d
    · change partialDeriv c (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) 0 = _
      rw [partialDeriv_const]; fin_cases c <;> norm_num
    · change partialDeriv c (fun y : Fin 4 → ℝ ↦ y 0) 0 = _
      rw [partialDeriv_coord_eq]; fin_cases c <;> norm_num
    · change partialDeriv c (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) 0 = _
      rw [partialDeriv_const]; fin_cases c <;> norm_num
    · change partialDeriv c (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) 0 = _
      rw [partialDeriv_const]; fin_cases c <;> norm_num
  rw [curl4_apply, hpd a b, hpd b a]

private theorem isoMomentum_sq_add {n : Fin 4 → ℝ} (hn : IsTimelikeCurrent n) (s : ℝ)
    (μ : Fin 4) : isoMomentum (fun r s' ↦ r ^ 2 + s') s n μ = 2 * lowerIndex n μ := by
  have hw : isoEnthalpy (fun r s' ↦ r ^ 2 + s') (particleDensity n) s =
      2 * particleDensity n := by
    rw [isoEnthalpy_apply]
    have hd := (hasDerivAt_pow 2 (particleDensity n)).add_const s
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hd.deriv
  have hden := particleDensity_ne_zero hn
  rw [isoMomentum_apply, hw, lowerIndex_apply, lowerIndex_apply, fourVelocity_apply]
  field_simp [hden]

private theorem isoTemperature_sq_add (r s : ℝ) :
    isoTemperature (fun r' s' ↦ r' ^ 2 + s') r s = 1 := by
  rw [isoTemperature_apply]
  change deriv (fun s' : ℝ ↦ r ^ 2 + s') s = 1
  exact ((hasDerivAt_id s).const_add (r ^ 2)).deriv

end Helpers

/-! ### 1. Section 11: Spin, Spin-Orbit Coupling, and Erratum 9 -/

section SpinOrbit

/-- Covariant spin helicity `{}^*Ω^{μν} p_ν` constructed from the full vorticity dual. -/
noncomputable def covariantSpinHelicity (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, dualTensor (vorticityTensor p F x) μ ν * p x ν

theorem covariantSpinHelicity_def (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) :
    covariantSpinHelicity p F = fun x μ ↦
      ∑ ν : Fin 4, dualTensor (vorticityTensor p F x) μ ν * p x ν := by rfl

@[simp] theorem covariantSpinHelicity_apply (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    covariantSpinHelicity p F x μ =
      ∑ ν : Fin 4, dualTensor (vorticityTensor p F x) μ ν * p x ν := by rfl

/-- Decomposition `{}^*Ω^{μν} p_ν = h^μ + {}^*F^{μν} p_ν`. -/
theorem covariantSpinHelicity_eq_helicityCurrent_add (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    covariantSpinHelicity p F x μ =
      helicityCurrent p x μ + ∑ ν : Fin 4, dualTensor (F x) μ ν * p x ν := by
  rw [covariantSpinHelicity_apply, helicityCurrent_apply]
  have hsplit : ∀ ν : Fin 4, dualTensor (vorticityTensor p F x) μ ν * p x ν =
      (∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ *
        (p x ν * partialDeriv lam (fun y ↦ p y σ) x)) + dualTensor (F x) μ ν * p x ν := by
    intro ν
    have hd : dualTensor (vorticityTensor p F x) μ ν =
        dualTensor (curl4 p x) μ ν + dualTensor (F x) μ ν := by
      simp only [dualTensor_apply, vorticityTensor_apply, mul_add, Finset.sum_add_distrib]
    rw [hd, dualTensor_curl4_apply, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun lam _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib]

/-- Exact relation between `kineticHelicity` and `covariantSpinHelicity`, reflecting the
`(1 / 2)` vs `1` relative weights of `∂p` and `F` in `\label{Sigma}` (`main.tex:356`):
`Σ^μ = {}^*Ω^{μν} p_ν + {}^*F^{μν} p_ν`. -/
theorem kineticHelicity_eq_covariantSpinHelicity_add (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    kineticHelicity p F x μ =
      covariantSpinHelicity p F x μ + ∑ ν : Fin 4, dualTensor (F x) μ ν * p x ν := by
  rw [covariantSpinHelicity_eq_helicityCurrent_add, add_assoc, ← two_mul,
    kineticHelicity_apply, helicityCurrent_apply]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    simp only [dualTensor_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    ring

/-- At zero electromagnetic field (`F = 0`), `covariantSpinHelicity` equals `kineticHelicity`. -/
theorem covariantSpinHelicity_zeroF (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (μ : Fin 4) : covariantSpinHelicity p 0 x μ = kineticHelicity p 0 x μ := by
  have h0 : ∑ ν : Fin 4, dualTensor ((0 : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) x) μ ν * p x ν =
      0 := Finset.sum_eq_zero fun ν _ ↦ by
    simp only [dualTensor_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul]
  rw [kineticHelicity_eq_covariantSpinHelicity_add, h0, add_zero]

/-- At zero electromagnetic field (`F = 0`), `covariantSpinHelicity` equals `helicityCurrent`. -/
theorem covariantSpinHelicity_zeroF_eq_helicityCurrent (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (μ : Fin 4) :
    covariantSpinHelicity p 0 x μ = helicityCurrent p x μ := by
  rw [covariantSpinHelicity_eq_helicityCurrent_add]
  simp only [dualTensor_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul,
    add_zero]

/-- At zero electromagnetic field (`F = 0`), `kineticHelicity` equals `helicityCurrent`. -/
theorem kineticHelicity_zeroF_eq_helicityCurrent (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (μ : Fin 4) : kineticHelicity p 0 x μ = helicityCurrent p x μ := by
  rw [← covariantSpinHelicity_zeroF, covariantSpinHelicity_zeroF_eq_helicityCurrent]

/-- **Schouten spin-orbit contraction** (`main.tex:700-701`, from `\la{392}`): for any
antisymmetric 2-tensor `Ω`, `∑ μ, {}^*Ω^{μλ} Ω_{μν} = (1 / 4) δ^λ_ν (Ω ⋅ {}^*Ω)`. -/
theorem dualTensor_contract_antisymm {Ω : Fin 4 → Fin 4 → ℝ} (hΩ : ∀ a b, Ω b a = -Ω a b)
    (lam ν : Fin 4) :
    ∑ μ : Fin 4, dualTensor Ω μ lam * Ω μ ν =
      if lam = ν then (1 / 4 : ℝ) * dualContract Ω Ω else 0 := by
  let X : Fin 4 → ℝ := fun i ↦ if i = ν then 1 else 0
  have hcol : ∀ (g : Fin 4 → ℝ), ∑ i : Fin 4, X i * g i = g ν := fun g ↦ by
    simp only [X, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsch : ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (leviCivita4 a b c d * X lam + leviCivita4 b c d lam * X a +
        leviCivita4 c d lam a * X b + leviCivita4 d lam a b * X c +
        leviCivita4 lam a b c * X d) * (Ω a b * Ω c d) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
        rw [leviCivita4_schouten X a b c d lam, zero_mul]
  have hS1 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a b c d * X lam * (Ω a b * Ω c d)) =
      if lam = ν then 2 * dualContract Ω Ω else 0 := by
    have hsum : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 a b c d * X lam * (Ω a b * Ω c d)) =
        X lam * (2 * dualContract Ω Ω) := by
      simp only [dualContract_apply, dualTensor_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    rw [hsum]; dsimp only [X]; split_ifs <;> ring
  have hS2 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 b c d lam * X a * (Ω a b * Ω c d)) =
      -2 * ∑ μ : Fin 4, dualTensor Ω μ lam * Ω μ ν := by
    have ha : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 b c d lam * X a * (Ω a b * Ω c d)) =
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 μ c d lam * (Ω ν μ * Ω c d) := by
      rw [← hcol (fun a ↦ ∑ b, ∑ c, ∑ d, leviCivita4 b c d lam * (Ω a b * Ω c d))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun d _ ↦ by ring
    rw [ha]
    simp only [dualTensor_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun d _ ↦ by
        rw [leviCivita4_cycle4 lam μ c d, leviCivita4_swap01 μ lam c d, hΩ μ ν]; ring
  have hS3 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 c d lam a * X b * (Ω a b * Ω c d)) =
      -2 * ∑ μ : Fin 4, dualTensor Ω μ lam * Ω μ ν := by
    have hb : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 c d lam a * X b * (Ω a b * Ω c d)) =
        ∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 c d lam μ * (Ω μ ν * Ω c d) := by
      rw [Finset.sum_comm, ← hcol
        (fun b ↦ ∑ a, ∑ c, ∑ d, leviCivita4 c d lam a * (Ω a b * Ω c d))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hb]
    simp only [dualTensor_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun d _ ↦ by
        rw [leviCivita4_swap_pairs lam μ c d, leviCivita4_swap01 μ lam c d]; ring
  have hS4 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 d lam a b * X c * (Ω a b * Ω c d)) =
      -2 * ∑ μ : Fin 4, dualTensor Ω μ lam * Ω μ ν := by
    have hc : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 d lam a b * X c * (Ω a b * Ω c d)) =
        ∑ μ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, leviCivita4 μ lam a b * (Ω a b * Ω ν μ) := by
      have hswap : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 d lam a b * X c * (Ω a b * Ω c d)) =
          ∑ c : Fin 4, X c * ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            leviCivita4 d lam a b * (Ω a b * Ω c d) := by
        calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
                leviCivita4 d lam a b * X c * (Ω a b * Ω c d))
            = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
                leviCivita4 d lam a b * X c * (Ω a b * Ω c d) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
                leviCivita4 d lam a b * X c * (Ω a b * Ω c d) := Finset.sum_comm
          _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4,
                leviCivita4 d lam a b * X c * (Ω a b * Ω c d) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                leviCivita4 d lam a b * X c * (Ω a b * Ω c d) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ c : Fin 4, X c * ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                leviCivita4 d lam a b * (Ω a b * Ω c d) := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hswap, hcol]
    rw [hc]
    simp only [dualTensor_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by rw [hΩ μ ν]; ring
  have hS5 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 lam a b c * X d * (Ω a b * Ω c d)) =
      -2 * ∑ μ : Fin 4, dualTensor Ω μ lam * Ω μ ν := by
    have hd : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 lam a b c * X d * (Ω a b * Ω c d)) =
        ∑ μ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, leviCivita4 lam a b μ * (Ω a b * Ω μ ν) := by
      have hswap : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 lam a b c * X d * (Ω a b * Ω c d)) =
          ∑ d : Fin 4, X d * ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            leviCivita4 lam a b c * (Ω a b * Ω c d) := by
        calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
                leviCivita4 lam a b c * X d * (Ω a b * Ω c d))
            = ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4,
                leviCivita4 lam a b c * X d * (Ω a b * Ω c d) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
                leviCivita4 lam a b c * X d * (Ω a b * Ω c d) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
                leviCivita4 lam a b c * X d * (Ω a b * Ω c d) := Finset.sum_comm
          _ = ∑ d : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
                leviCivita4 lam a b c * X d * (Ω a b * Ω c d) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ d : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                leviCivita4 lam a b c * X d * (Ω a b * Ω c d) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ d : Fin 4, X d * ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                leviCivita4 lam a b c * (Ω a b * Ω c d) := by
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hswap, hcol]
    rw [hd]
    simp only [dualTensor_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by rw [leviCivita4_cycle4 μ lam a b]; ring
  simp only [add_mul, Finset.sum_add_distrib] at hsch
  rw [hS1, hS2, hS3, hS4, hS5] at hsch
  by_cases hln : lam = ν
  · simp only [hln, ↓reduceIte] at hsch ⊢; linarith
  · simp only [hln, ↓reduceIte] at hsch ⊢; linarith

/-- Contraction of `covariantSpinHelicity` with `vorticityTensor` for antisymmetric `F x`:
`∑ μ, {}^*Ω^{μλ} p_λ Ω_{μν} = (1 / 4) p_ν (Ω ⋅ {}^*Ω)`. -/
theorem covariantSpinHelicity_contract_vorticity (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} (hF : ∀ a b, F x b a = -F x a b)
    (ν : Fin 4) :
    ∑ μ : Fin 4, covariantSpinHelicity p F x μ * vorticityTensor p F x μ ν =
      (1 / 4 : ℝ) * p x ν * dualContract (vorticityTensor p F x) (vorticityTensor p F x) := by
  have hΩ : ∀ a b, vorticityTensor p F x b a = -vorticityTensor p F x a b := fun a b ↦ by
    rw [vorticityTensor_apply, vorticityTensor_apply, curl4_antisymm, hF]; ring
  simp_rw [covariantSpinHelicity_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ lam : Fin 4, (∑ μ : Fin 4,
      dualTensor (vorticityTensor p F x) μ lam * p x lam * vorticityTensor p F x μ ν) =
      p x lam * ∑ μ : Fin 4,
        dualTensor (vorticityTensor p F x) μ lam * vorticityTensor p F x μ ν := fun lam ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  simp only [hterm, dualTensor_contract_antisymm hΩ, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Zero-field Section 11 spin-divergence identity (`main.tex:729`, `F = 0`): for `C²` `p`,
`(1 / 2) p_ν (∂_μ Σ^μ) = Σ^μ Ω_{μν}`. -/
theorem half_p_mul_div4_kineticHelicity_zeroF {p : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p x) (ν : Fin 4) :
    (1 / 2 : ℝ) * p x ν * div4 (kineticHelicity p 0) x =
      ∑ μ : Fin 4, kineticHelicity p 0 x μ * vorticityTensor p 0 x μ ν := by
  have h0 : ∀ a b : Fin 4, (0 : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) x b a =
      -((0 : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) x a b) := fun _ _ ↦ by
    simp only [Pi.zero_apply, neg_zero]
  have hvort : vorticityTensor p 0 x = curl4 p x := funext fun μ ↦ funext fun σ ↦ by
    simp only [vorticityTensor_apply, Pi.zero_apply, add_zero]
  have hcon := covariantSpinHelicity_contract_vorticity p h0 ν
  simp only [covariantSpinHelicity_zeroF, hvort] at hcon
  have hk : kineticHelicity p 0 = helicityCurrent p :=
    funext fun y ↦ funext fun μ ↦ kineticHelicity_zeroF_eq_helicityCurrent p y μ
  rw [hk, div4_helicityCurrent hp, hvort]
  have hcon' : ∑ μ : Fin 4, helicityCurrent p x μ * curl4 p x μ ν =
      (1 / 4 : ℝ) * p x ν * dualContract (curl4 p x) (curl4 p x) := by
    simpa only [← hk] using hcon
  rw [hcon']; ring

/-- Zero-field Section 11 Newtonian Euler / spin-orbit equation (`main.tex:730`, `\la{48}` for
`F = 0`): from `\la{46}`, `\la{21}`, and `\eq{C}`, `n^μ ∂_μ p_ν + ∂_ν P = k Σ^μ Ω_{μν}`. -/
theorem spin_orbit_newtonian_euler_zeroF {n p : (Fin 4 → ℝ) → Fin 4 → ℝ} {P : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} {ν : Fin 4} {k dEps_n : ℝ}
    (h46 : ∑ μ : Fin 4, n x μ * curl4 p x μ ν + p x ν * div4 n x = dEps_n)
    (h21 : -partialDeriv ν P x - dEps_n =
      ∑ μ : Fin 4, n x μ * partialDeriv ν (fun y ↦ p y μ) x)
    (hC : div4 n x = -(k / 4 : ℝ) * dualContract (curl4 p x) (curl4 p x)) :
    ∑ μ : Fin 4, n x μ * partialDeriv μ (fun y ↦ p y ν) x + partialDeriv ν P x =
      k * ∑ μ : Fin 4, kineticHelicity p 0 x μ * vorticityTensor p 0 x μ ν := by
  have h0 : ∀ a b : Fin 4, (0 : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) x b a =
      -((0 : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) x a b) := fun _ _ ↦ by
    simp only [Pi.zero_apply, neg_zero]
  have hvort : vorticityTensor p 0 x = curl4 p x := funext fun μ ↦ funext fun σ ↦ by
    simp only [vorticityTensor_apply, Pi.zero_apply, add_zero]
  have hcon := covariantSpinHelicity_contract_vorticity p h0 ν
  simp only [covariantSpinHelicity_zeroF, hvort] at hcon
  have heul : ∑ μ : Fin 4, n x μ * partialDeriv μ (fun y ↦ p y ν) x + partialDeriv ν P x =
      -p x ν * div4 n x := by
    have hcurl : ∑ μ : Fin 4, n x μ * curl4 p x μ ν =
        (∑ μ : Fin 4, n x μ * partialDeriv μ (fun y ↦ p y ν) x) -
          ∑ μ : Fin 4, n x μ * partialDeriv ν (fun y ↦ p y μ) x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun μ _ ↦ by rw [curl4_apply]; ring
    linarith
  rw [heul, hC, hvort, hcon]; ring

/-- General-`F` repaired spin-divergence identity (`F = curl4 A`):
`(1 / 2) p_ν (∂_μ Σ^μ) = ({}^*Ω^{μλ} p_λ) Ω_{μν} - (1 / 4) p_ν (F ⋅ {}^*F)`. -/
theorem half_p_mul_div4_kineticHelicity {p A : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p x) (hA : ContDiffAt ℝ 2 A x) (ν : Fin 4) :
    (1 / 2 : ℝ) * p x ν * div4 (kineticHelicity p (curl4 A)) x =
      ∑ μ : Fin 4, covariantSpinHelicity p (curl4 A) x μ * vorticityTensor p (curl4 A) x μ ν -
        (1 / 4 : ℝ) * p x ν * dualContract (curl4 A x) (curl4 A x) := by
  have hdiv := two_mul_div4_kineticHelicity hp hA
  have hcon := covariantSpinHelicity_contract_vorticity p
    (fun a b ↦ curl4_antisymm A x a b) ν
  calc (1 / 2 : ℝ) * p x ν * div4 (kineticHelicity p (curl4 A)) x
      = (1 / 4 : ℝ) * p x ν * (2 * div4 (kineticHelicity p (curl4 A)) x) := by ring
    _ = (1 / 4 : ℝ) * p x ν * (dualContract (vorticityTensor p (curl4 A) x)
          (vorticityTensor p (curl4 A) x) - dualContract (curl4 A x) (curl4 A x)) := by
        rw [hdiv]
    _ = ∑ μ : Fin 4, covariantSpinHelicity p (curl4 A) x μ *
          vorticityTensor p (curl4 A) x μ ν -
          (1 / 4 : ℝ) * p x ν * dualContract (curl4 A x) (curl4 A x) := by
        rw [hcon]; ring

/-- General-`F` repaired Newtonian Euler / spin-orbit equation (`main.tex:730`, `\la{48}`):
retaining the Lorentz force `F_{νλ} n^λ` from `\la{47}` and replacing `Σ^μ` by
`covariantSpinHelicity p F x μ = {}^*Ω^{μλ} p_λ`:
`n^μ ∂_μ p_ν + ∂_ν P = F_{νλ} n^λ + k ({}^*Ω^{μλ} p_λ) Ω_{μν}`. -/
theorem spin_orbit_newtonian_euler_repaired {n p : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {P : (Fin 4 → ℝ) → ℝ} {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} {ν : Fin 4}
    {k dEps_n : ℝ} (hF : ∀ a b, F x b a = -F x a b)
    (h46 : ∑ μ : Fin 4, n x μ * vorticityTensor p F x μ ν + p x ν * div4 n x = dEps_n)
    (h21 : -partialDeriv ν P x - dEps_n =
      ∑ μ : Fin 4, n x μ * partialDeriv ν (fun y ↦ p y μ) x)
    (hC : div4 n x =
      -(k / 4 : ℝ) * dualContract (vorticityTensor p F x) (vorticityTensor p F x)) :
    ∑ μ : Fin 4, n x μ * partialDeriv μ (fun y ↦ p y ν) x + partialDeriv ν P x =
      ∑ lam : Fin 4, F x ν lam * n x lam +
        k * ∑ μ : Fin 4, covariantSpinHelicity p F x μ * vorticityTensor p F x μ ν := by
  have hvort : ∑ μ : Fin 4, n x μ * vorticityTensor p F x μ ν =
      (∑ μ : Fin 4, n x μ * partialDeriv μ (fun y ↦ p y ν) x) -
        (∑ μ : Fin 4, n x μ * partialDeriv ν (fun y ↦ p y μ) x) -
        ∑ lam : Fin 4, F x ν lam * n x lam := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [vorticityTensor_apply, curl4_apply, hF μ ν]; ring
  have heul : ∑ μ : Fin 4, n x μ * partialDeriv μ (fun y ↦ p y ν) x + partialDeriv ν P x =
      ∑ lam : Fin 4, F x ν lam * n x lam - p x ν * div4 n x := by linarith
  have hcon := covariantSpinHelicity_contract_vorticity p hF ν
  rw [heul, hC, hcon]; ring

/-- **Erratum 9a (`main.tex:729`)**: When `F ≠ 0`, the literal Section 11 spin-divergence
identity `(1 / 2) p_ν (∂_μ Σ^μ) = Σ^μ Ω_{μν}` fails (`1 ≠ 2`). -/
theorem erratum_spin_div_identity_with_F :
    ∃ (p A : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4),
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ A ∧
      (1 / 2 : ℝ) * p x ν * div4 (kineticHelicity p (curl4 A)) x = 1 ∧
      ∑ μ : Fin 4, kineticHelicity p (curl4 A) x μ *
        vorticityTensor p (curl4 A) x μ ν = 2 ∧
      (1 / 2 : ℝ) * p x ν * div4 (kineticHelicity p (curl4 A)) x ≠
        ∑ μ : Fin 4, kineticHelicity p (curl4 A) x μ *
          vorticityTensor p (curl4 A) x μ ν := by
  let p : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![0, 0, 1, y 2]
  let A : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![0, y 0, 0, 0]
  have hps : ContDiff ℝ ∞ p := contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [contDiff_const, contDiff_const, contDiff_const, cdCoord 2]
  have hAs : ContDiff ℝ ∞ A := contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [contDiff_const, cdCoord 0, contDiff_const, contDiff_const]
  have hpd_p : ∀ a b : Fin 4, partialDeriv a (fun y ↦ p y b) 0 =
      if a = 2 ∧ b = 3 then 1 else 0 := fun a b ↦ by
    fin_cases b
    · change partialDeriv a (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) 0 = _
      rw [partialDeriv_const]; fin_cases a <;> norm_num
    · change partialDeriv a (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) 0 = _
      rw [partialDeriv_const]; fin_cases a <;> norm_num
    · change partialDeriv a (fun _ : Fin 4 → ℝ ↦ (1 : ℝ)) 0 = _
      rw [partialDeriv_const]; fin_cases a <;> norm_num
    · change partialDeriv a (fun y : Fin 4 → ℝ ↦ y 2) 0 = _
      rw [partialDeriv_coord_eq]; fin_cases a <;> norm_num
  have hF0 : ∀ a b : Fin 4, curl4 A 0 a b =
      (if a = 0 ∧ b = 1 then 1 else 0) - (if b = 0 ∧ a = 1 then 1 else 0) := curl4_A01
  have hΩ0 : ∀ a b : Fin 4, vorticityTensor p (curl4 A) 0 a b =
      (if a = 2 ∧ b = 3 then 1 else 0) - (if b = 2 ∧ a = 3 then 1 else 0) +
      ((if a = 0 ∧ b = 1 then 1 else 0) - (if b = 0 ∧ a = 1 then 1 else 0)) := fun a b ↦ by
    rw [vorticityTensor_apply, curl4_apply, hpd_p a b, hpd_p b a, hF0 a b]
  have hFF : dualContract (curl4 A 0) (curl4 A 0) = 0 := by
    simp only [dualContract_apply, dualTensor_apply, hF0, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, sub_self,
      zero_sub, sub_zero, mul_zero, mul_one, mul_neg, add_zero, zero_add, leviCivita4_eq_zero_01,
      leviCivita4_eq_zero_02, leviCivita4_eq_zero_03, leviCivita4_eq_zero_12,
      leviCivita4_eq_zero_13, leviCivita4_eq_zero_23]
    ring
  have hΩΩ : dualContract (vorticityTensor p (curl4 A) 0)
      (vorticityTensor p (curl4 A) 0) = 4 := by
    simp only [dualContract_apply, dualTensor_apply, hΩ0, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, sub_self,
      zero_sub, sub_zero, zero_add, add_zero, mul_zero, zero_mul, leviCivita4_eq_zero_01,
      leviCivita4_eq_zero_02, leviCivita4_eq_zero_03, leviCivita4_eq_zero_12,
      leviCivita4_eq_zero_13, leviCivita4_eq_zero_23, leviCivita4_0123, leviCivita4_0132,
      leviCivita4_1023, leviCivita4_1032, leviCivita4_2301, leviCivita4_2310, leviCivita4_3201,
      leviCivita4_3210]
    ring
  have hdiv : div4 (kineticHelicity p (curl4 A)) 0 = 2 := by
    have h2 := two_mul_div4_kineticHelicity
      (hps.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hAs.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (x := (0 : Fin 4 → ℝ))
    rw [hΩΩ, hFF] at h2; linarith
  have hp0 : ∀ i : Fin 4, p 0 i = if i = 2 then 1 else 0 := fun i ↦ by fin_cases i <;> rfl
  have hlhs : (1 / 2 : ℝ) * p 0 2 * div4 (kineticHelicity p (curl4 A)) 0 = 1 := by
    rw [hp0 2, hdiv]; norm_num
  have hrhs : ∑ μ : Fin 4,
      kineticHelicity p (curl4 A) 0 μ * vorticityTensor p (curl4 A) 0 μ 2 = 2 := by
    rw [Fin.sum_univ_four]
    have h02 : vorticityTensor p (curl4 A) 0 0 2 = 0 := by rw [hΩ0]; norm_num
    have h12 : vorticityTensor p (curl4 A) 0 1 2 = 0 := by rw [hΩ0]; norm_num
    have h22 : vorticityTensor p (curl4 A) 0 2 2 = 0 := by rw [hΩ0]; norm_num
    have h32 : vorticityTensor p (curl4 A) 0 3 2 = -1 := by rw [hΩ0]; norm_num
    have hK3 : kineticHelicity p (curl4 A) 0 3 = -2 := by
      rw [kineticHelicity_apply]
      simp_rw [hp0, hpd_p, hF0]
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
        ↓reduceIte, mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero, zero_sub,
        leviCivita4_eq_zero_01, leviCivita4_eq_zero_02, leviCivita4_eq_zero_03,
        leviCivita4_eq_zero_12, leviCivita4_eq_zero_13, leviCivita4_eq_zero_23, leviCivita4_3201,
        leviCivita4_3210]
      norm_num
    rw [h02, h12, h22, h32, hK3]; ring
  exact ⟨p, A, 0, 2, hps, hAs, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- **Erratum 9b (`main.tex:730`, `\la{48}`)**: Explicit smooth timelike fluid (`k = 1`)
satisfying `\la{46}`, `\la{21}`, and `\eq{C}`, where BOTH the literal `\la{48}` RHS and the
naive Lorentz-augmented RHS with `Σ^μ` fail (`1 ≠ 2`). -/
theorem erratum_spin_orbit_euler_with_F :
    ∃ (nVec A : (Fin 4 → ℝ) → Fin 4 → ℝ) (eps : ℝ → ℝ → ℝ) (S : (Fin 4 → ℝ) → ℝ)
      (x : Fin 4 → ℝ) (ν : Fin 4),
      let p : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ isoMomentum eps (S y) (nVec y)
      let P : (Fin 4 → ℝ) → ℝ := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
      let F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ := curl4 A
      ContDiff ℝ ∞ nVec ∧ ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ S ∧
      ContDiff ℝ ∞ (Function.uncurry eps) ∧
      IsTimelikeCurrent (nVec x) ∧
      (∀ ν' : Fin 4, ∑ μ : Fin 4, nVec x μ * vorticityTensor p F x μ ν' + p x ν' * div4 nVec x =
        isoTemperature eps (particleDensity (nVec x)) (S x) * partialDeriv ν' S x) ∧
      (∀ ν' : Fin 4, -partialDeriv ν' P x -
          isoTemperature eps (particleDensity (nVec x)) (S x) * partialDeriv ν' S x =
        ∑ μ : Fin 4, nVec x μ * partialDeriv ν' (fun y ↦ p y μ) x) ∧
      div4 nVec x = -(1 / 4 : ℝ) * dualContract (vorticityTensor p F x) (vorticityTensor p F x) ∧
      ∑ μ : Fin 4, nVec x μ * partialDeriv μ (fun y ↦ p y ν) x + partialDeriv ν P x = 1 ∧
      (1 : ℝ) * ∑ μ : Fin 4, kineticHelicity p F x μ * vorticityTensor p F x μ ν = 2 ∧
      ∑ lam : Fin 4, F x ν lam * nVec x lam +
        (1 : ℝ) * ∑ μ : Fin 4, kineticHelicity p F x μ * vorticityTensor p F x μ ν = 2 ∧
      ∑ μ : Fin 4, nVec x μ * partialDeriv μ (fun y ↦ p y ν) x + partialDeriv ν P x ≠
        (1 : ℝ) * ∑ μ : Fin 4, kineticHelicity p F x μ * vorticityTensor p F x μ ν ∧
      ∑ μ : Fin 4, nVec x μ * partialDeriv μ (fun y ↦ p y ν) x + partialDeriv ν P x ≠
        ∑ lam : Fin 4, F x ν lam * nVec x lam +
          (1 : ℝ) * ∑ μ : Fin 4, kineticHelicity p F x μ * vorticityTensor p F x μ ν := by
  let eps : ℝ → ℝ → ℝ := fun r s ↦ r ^ 2 + s
  let nVec : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![2 - y 0, 0, 1 / 2, (1 / 2) * y 2]
  let A : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![0, y 0, 0, 0]
  let S : (Fin 4 → ℝ) → ℝ := fun y ↦ 4 * y 0 + 2 * y 1 - y 2 + (1 / 2) * y 3
  let p : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ isoMomentum eps (S y) (nVec y)
  let P : (Fin 4 → ℝ) → ℝ := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
  let F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ := curl4 A
  have hn_s : ContDiff ℝ ∞ nVec := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const.sub (cdCoord 0)
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const.mul (cdCoord 2)
  have hA_s : ContDiff ℝ ∞ A := contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [contDiff_const, cdCoord 0, contDiff_const, contDiff_const]
  have hS_s : ContDiff ℝ ∞ S :=
    (((contDiff_const.mul (cdCoord 0)).add (contDiff_const.mul (cdCoord 1))).sub (cdCoord 2)).add
      (contDiff_const.mul (cdCoord 3))
  have heps_s : ContDiff ℝ ∞ (Function.uncurry eps) := by
    change ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2)
    exact (contDiff_fst.pow 2).add contDiff_snd
  have hn0_0 : nVec 0 0 = 2 := by simp only [nVec, Matrix.cons_val_zero, Pi.zero_apply, sub_zero]
  have hn0_1 : nVec 0 1 = 0 := rfl
  have hn0_2 : nVec 0 2 = 1 / 2 := rfl
  have hn0_3 : nVec 0 3 = 0 := by
    simp only [nVec, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
      mul_zero]
  have htime : IsTimelikeCurrent (nVec 0) := by
    rw [isTimelikeCurrent_iff, minkowskiDot_apply, hn0_0, hn0_1, hn0_2, hn0_3]; norm_num
  have hcont_dot : ContinuousAt (fun y ↦ -minkowskiDot (nVec y) (nVec y)) 0 := by
    rw [show (fun y ↦ -minkowskiDot (nVec y) (nVec y)) =
        fun y ↦ -(-(nVec y 0 * nVec y 0) + nVec y 1 * nVec y 1 + nVec y 2 * nVec y 2 +
          nVec y 3 * nVec y 3) from funext fun y ↦ by rw [minkowskiDot_apply]]
    have hc (i : Fin 4) : Continuous fun y ↦ nVec y i := (continuous_apply i).comp hn_s.continuous
    exact (((((hc 0).mul (hc 0)).neg.add ((hc 1).mul (hc 1))).add
      ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3))).neg.continuousAt
  have hp_form : ∀ᶠ y in 𝓝 (0 : Fin 4 → ℝ), ∀ μ : Fin 4,
      p y μ = 2 * lowerIndex (nVec y) μ :=
    (hcont_dot.eventually (isOpen_Ioi.mem_nhds
      ((isTimelikeCurrent_iff (nVec 0)).mp htime))).mono fun y hy μ ↦
      isoMomentum_sq_add ((isTimelikeCurrent_iff (nVec y)).mpr hy) (S y) μ
  have hp0_val : ∀ μ : Fin 4, p 0 μ = ![-4, 0, 1, 0] μ := fun μ ↦ by
    rw [hp_form.self_of_nhds μ, lowerIndex_apply]
    fin_cases μ
    · simp [hn0_0]; norm_num
    · simp [hn0_1]
    · simp [hn0_2]
    · simp [hn0_3]
  have hpd_p : ∀ a b : Fin 4, partialDeriv a (fun y ↦ p y b) 0 =
      if a = 0 ∧ b = 0 then 2 else if a = 2 ∧ b = 3 then 1 else 0 := fun a b ↦ by
    have h0 : partialDeriv a (fun y ↦ p y 0) 0 = if a = 0 then 2 else 0 := by
      have hev : (fun y ↦ p y 0) =ᶠ[𝓝 (0 : Fin 4 → ℝ)] fun y ↦ -4 + 2 * y 0 :=
        hp_form.mono fun y hy ↦ by
          dsimp only; rw [hy 0, lowerIndex_apply, minkowskiSign_zero]
          change 2 * (-1 * (2 - y 0)) = _; ring
      rw [partialDeriv_congr_eventuallyEq a hev, partialDeriv_add a (differentiableAt_const (-4))
        (((differentiable_apply 0).differentiableAt (x := 0)).const_mul (2 : ℝ)),
        partialDeriv_const, partialDeriv_const_mul, partialDeriv_coord_eq, zero_add]
      fin_cases a <;> norm_num
    have h1 : partialDeriv a (fun y ↦ p y 1) 0 = 0 := by
      have hev : (fun y ↦ p y 1) =ᶠ[𝓝 (0 : Fin 4 → ℝ)] fun _ ↦ 0 :=
        hp_form.mono fun y hy ↦ by
          dsimp only; rw [hy 1, lowerIndex_apply, minkowskiSign_one]
          change 2 * (1 * 0) = 0; ring
      rw [partialDeriv_congr_eventuallyEq a hev, partialDeriv_const]
    have h2 : partialDeriv a (fun y ↦ p y 2) 0 = 0 := by
      have hev : (fun y ↦ p y 2) =ᶠ[𝓝 (0 : Fin 4 → ℝ)] fun _ ↦ 1 :=
        hp_form.mono fun y hy ↦ by
          dsimp only; rw [hy 2, lowerIndex_apply, minkowskiSign_two]
          change 2 * (1 * (1 / 2)) = 1; ring
      rw [partialDeriv_congr_eventuallyEq a hev, partialDeriv_const]
    have h3 : partialDeriv a (fun y ↦ p y 3) 0 = if a = 2 then 1 else 0 := by
      have hev : (fun y ↦ p y 3) =ᶠ[𝓝 (0 : Fin 4 → ℝ)] fun y ↦ y 2 :=
        hp_form.mono fun y hy ↦ by
          dsimp only; rw [hy 3, lowerIndex_apply, minkowskiSign_three]
          change 2 * (1 * ((1 / 2) * y 2)) = y 2; ring
      rw [partialDeriv_congr_eventuallyEq a hev, partialDeriv_coord_eq]
    fin_cases b
    · change partialDeriv a (fun y ↦ p y 0) 0 =
        if a = 0 ∧ (0 : Fin 4) = 0 then 2 else if a = 2 ∧ (0 : Fin 4) = 3 then 1 else 0
      rw [h0]; simp only [Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte]
    · change partialDeriv a (fun y ↦ p y 1) 0 =
        if a = 0 ∧ (1 : Fin 4) = 0 then 2 else if a = 2 ∧ (1 : Fin 4) = 3 then 1 else 0
      rw [h1]; simp only [Fin.isValue, Fin.reduceEq, and_false, ↓reduceIte]
    · change partialDeriv a (fun y ↦ p y 2) 0 =
        if a = 0 ∧ (2 : Fin 4) = 0 then 2 else if a = 2 ∧ (2 : Fin 4) = 3 then 1 else 0
      rw [h2]; simp only [Fin.isValue, Fin.reduceEq, and_false, ↓reduceIte]
    · change partialDeriv a (fun y ↦ p y 3) 0 =
        if a = 0 ∧ (3 : Fin 4) = 0 then 2 else if a = 2 ∧ (3 : Fin 4) = 3 then 1 else 0
      rw [h3]; simp only [Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte]
  have hF0 : ∀ a b : Fin 4, F 0 a b =
      (if a = 0 ∧ b = 1 then 1 else 0) - (if b = 0 ∧ a = 1 then 1 else 0) := curl4_A01
  have hΩ0 : ∀ a b : Fin 4, vorticityTensor p F 0 a b =
      (if a = 2 ∧ b = 3 then 1 else 0) - (if b = 2 ∧ a = 3 then 1 else 0) +
      ((if a = 0 ∧ b = 1 then 1 else 0) - (if b = 0 ∧ a = 1 then 1 else 0)) := fun a b ↦ by
    rw [vorticityTensor_apply, curl4_apply, hpd_p a b, hpd_p b a, hF0 a b]
    fin_cases a <;> fin_cases b <;> norm_num
  have hdiv_n : div4 nVec 0 = -1 := by
    rw [div4_apply, Fin.sum_univ_four]
    have h0 : partialDeriv 0 (fun y ↦ nVec y 0) 0 = -1 := by
      change partialDeriv 0 (fun y : Fin 4 → ℝ ↦ 2 - y 0) 0 = -1
      rw [partialDeriv_sub 0 (differentiableAt_const 2)
        ((differentiable_apply 0).differentiableAt (x := 0)),
        partialDeriv_const, partialDeriv_coord_self]; norm_num
    have h1 : partialDeriv 1 (fun y ↦ nVec y 1) 0 = 0 := partialDeriv_const 1 0 0
    have h2 : partialDeriv 2 (fun y ↦ nVec y 2) 0 = 0 := partialDeriv_const 2 (1 / 2) 0
    have h3 : partialDeriv 3 (fun y ↦ nVec y 3) 0 = 0 := by
      change partialDeriv 3 (fun y : Fin 4 → ℝ ↦ (1 / 2) * y 2) 0 = 0
      rw [partialDeriv_const_mul, partialDeriv_coord_of_ne (by decide), mul_zero]
    rw [h0, h1, h2, h3]; ring
  have hΩΩ : dualContract (vorticityTensor p F 0) (vorticityTensor p F 0) = 4 := by
    simp only [dualContract_apply, dualTensor_apply, hΩ0, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, sub_self,
      zero_sub, sub_zero, zero_add, add_zero, mul_zero, zero_mul, leviCivita4_eq_zero_01,
      leviCivita4_eq_zero_02, leviCivita4_eq_zero_03, leviCivita4_eq_zero_12,
      leviCivita4_eq_zero_13, leviCivita4_eq_zero_23, leviCivita4_0123, leviCivita4_0132,
      leviCivita4_1023, leviCivita4_1032, leviCivita4_2301, leviCivita4_2310, leviCivita4_3201,
      leviCivita4_3210]
    ring
  have hT : isoTemperature eps (particleDensity (nVec 0)) (S 0) = 1 :=
    isoTemperature_sq_add (particleDensity (nVec 0)) (S 0)
  have hpd_S : ∀ ν' : Fin 4, partialDeriv ν' S 0 = ![4, 2, -1, 1 / 2] ν' := fun ν' ↦ by
    have hSfn : S = fun y ↦ 4 * y 0 + 2 * y 1 + (-y 2 + (1 / 2) * y 3) := by ext y; ring
    have d0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ 4 * y 0) 0 :=
      ((differentiable_apply (𝕜 := ℝ) 0).differentiableAt (x := 0)).const_mul 4
    have d1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ 2 * y 1) 0 :=
      ((differentiable_apply (𝕜 := ℝ) 1).differentiableAt (x := 0)).const_mul 2
    have d2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ -y 2) 0 :=
      ((differentiable_apply (𝕜 := ℝ) 2).differentiableAt (x := 0)).neg
    have d3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * y 3) 0 :=
      ((differentiable_apply (𝕜 := ℝ) 3).differentiableAt (x := 0)).const_mul (1 / 2)
    rw [hSfn, partialDeriv_add ν' (d0.fun_add d1) (d2.fun_add d3), partialDeriv_add ν' d0 d1,
      partialDeriv_add ν' d2 d3, partialDeriv_const_mul, partialDeriv_const_mul,
      partialDeriv_neg, partialDeriv_const_mul, partialDeriv_coord_eq, partialDeriv_coord_eq,
      partialDeriv_coord_eq, partialDeriv_coord_eq]
    fin_cases ν' <;> norm_num
  have h21 : ∀ ν' : Fin 4, -partialDeriv ν' P 0 -
      isoTemperature eps (particleDensity (nVec 0)) (S 0) * partialDeriv ν' S 0 =
      ∑ μ : Fin 4, nVec 0 μ * partialDeriv ν' (fun y ↦ p y μ) 0 := fun ν' ↦ by
    have h := hasFDerivAt_pressure_neg (heps_s.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hn_s.differentiable (WithTop.coe_ne_zero.mpr (by decide)) 0)
      (hS_s.differentiable (WithTop.coe_ne_zero.mpr (by decide)) 0) htime ν'
    rwa [← isoTemperature_apply] at h
  have h46 : ∀ ν' : Fin 4, ∑ μ : Fin 4, nVec 0 μ * vorticityTensor p F 0 μ ν' +
      p 0 ν' * div4 nVec 0 =
      isoTemperature eps (particleDensity (nVec 0)) (S 0) * partialDeriv ν' S 0 := fun ν' ↦ by
    rw [Fin.sum_univ_four, hn0_0, hn0_1, hn0_2, hn0_3, hdiv_n, hT, hpd_S ν']
    fin_cases ν' <;> simp only [hΩ0, hp0_val, Fin.isValue] <;> norm_num
  have hlhs : ∑ μ : Fin 4, nVec 0 μ * partialDeriv μ (fun y ↦ p y 2) 0 + partialDeriv 2 P 0 =
      1 := by
    have h21_2 := h21 2
    rw [hT, hpd_S 2, Fin.sum_univ_four, hpd_p 2 0, hpd_p 2 1, hpd_p 2 2, hpd_p 2 3,
      hn0_0, hn0_1, hn0_2, hn0_3] at h21_2
    simp only [Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h21_2
    norm_num [← partialDeriv_apply] at h21_2
    have hP2 : partialDeriv 2 P 0 = 1 := by linarith
    have hm : ∑ μ : Fin 4, nVec 0 μ * partialDeriv μ (fun y ↦ p y 2) 0 = 0 := by
      rw [Fin.sum_univ_four, hpd_p 0 2, hpd_p 1 2, hpd_p 2 2, hpd_p 3 2]; norm_num
    rw [hm, hP2]; ring
  have hrhs_lit : (1 : ℝ) * ∑ μ : Fin 4,
      kineticHelicity p F 0 μ * vorticityTensor p F 0 μ 2 = 2 := by
    have hK3 : kineticHelicity p F 0 3 = -2 := by
      rw [kineticHelicity_apply]
      simp_rw [hp0_val, hpd_p, hF0]
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, mul_zero,
        zero_mul, one_mul, add_zero, zero_add, sub_zero, zero_sub, leviCivita4_eq_zero_01,
        leviCivita4_eq_zero_02, leviCivita4_eq_zero_03, leviCivita4_eq_zero_12,
        leviCivita4_eq_zero_13, leviCivita4_eq_zero_23, leviCivita4_3201, leviCivita4_3210]
      norm_num
    rw [Fin.sum_univ_four]
    have hv0 : vorticityTensor p F 0 0 2 = 0 := by rw [hΩ0]; norm_num
    have hv1 : vorticityTensor p F 0 1 2 = 0 := by rw [hΩ0]; norm_num
    have hv2 : vorticityTensor p F 0 2 2 = 0 := by rw [hΩ0]; norm_num
    have hv3 : vorticityTensor p F 0 3 2 = -1 := by rw [hΩ0]; norm_num
    rw [hv0, hv1, hv2, hv3, hK3]; ring
  have hlor : ∑ lam : Fin 4, F 0 2 lam * nVec 0 lam = 0 := by
    rw [Fin.sum_univ_four]; simp only [hF0]; norm_num
  refine ⟨nVec, A, eps, S, 0, 2, hn_s, hA_s, hS_s, heps_s, htime, h46, h21,
    by rw [hdiv_n, hΩΩ]; norm_num, hlhs, hrhs_lit, by rw [hlor, zero_add, hrhs_lit],
    by rw [hlhs, hrhs_lit]; norm_num, by rw [hlhs, hlor, zero_add, hrhs_lit]; norm_num⟩

/-- **Erratum 9c (`main.tex:730`, `\la{48}` at `k = 0`)**: Even at zero anomaly level `k = 0`,
literal `\la{48}` (`0 = 0`) misses the Lorentz force `F_{νλ} n^λ` when `F ≠ 0`. -/
theorem erratum_spin_orbit_euler_zero_k :
    ∃ (nVec A : (Fin 4 → ℝ) → Fin 4 → ℝ) (eps : ℝ → ℝ → ℝ) (S : (Fin 4 → ℝ) → ℝ)
      (x : Fin 4 → ℝ) (ν : Fin 4),
      let p : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ isoMomentum eps (S y) (nVec y)
      let P : (Fin 4 → ℝ) → ℝ := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
      let F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ := curl4 A
      ContDiff ℝ ∞ nVec ∧ ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ S ∧
      ContDiff ℝ ∞ (Function.uncurry eps) ∧
      IsTimelikeCurrent (nVec x) ∧
      (∀ ν' : Fin 4, ∑ μ : Fin 4, nVec x μ * vorticityTensor p F x μ ν' + p x ν' * div4 nVec x =
        isoTemperature eps (particleDensity (nVec x)) (S x) * partialDeriv ν' S x) ∧
      (∀ ν' : Fin 4, -partialDeriv ν' P x -
          isoTemperature eps (particleDensity (nVec x)) (S x) * partialDeriv ν' S x =
        ∑ μ : Fin 4, nVec x μ * partialDeriv ν' (fun y ↦ p y μ) x) ∧
      div4 nVec x = -(0 / 4 : ℝ) * dualContract (vorticityTensor p F x) (vorticityTensor p F x) ∧
      ∑ μ : Fin 4, nVec x μ * partialDeriv μ (fun y ↦ p y ν) x + partialDeriv ν P x =
        ∑ lam : Fin 4, F x ν lam * nVec x lam ∧
      ∑ μ : Fin 4, nVec x μ * partialDeriv μ (fun y ↦ p y ν) x + partialDeriv ν P x = -2 ∧
      (0 : ℝ) * ∑ μ : Fin 4, kineticHelicity p F x μ * vorticityTensor p F x μ ν = 0 ∧
      ∑ μ : Fin 4, nVec x μ * partialDeriv μ (fun y ↦ p y ν) x + partialDeriv ν P x ≠
        (0 : ℝ) * ∑ μ : Fin 4, kineticHelicity p F x μ * vorticityTensor p F x μ ν := by
  let eps : ℝ → ℝ → ℝ := fun r s ↦ r ^ 2 + s
  let nVec : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ ↦ ![2, 0, 0, 0]
  let A : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![0, y 0, 0, 0]
  let S : (Fin 4 → ℝ) → ℝ := fun y ↦ 2 * y 1
  let p : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ isoMomentum eps (S y) (nVec y)
  let P : (Fin 4 → ℝ) → ℝ := fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)
  let F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ := curl4 A
  have hn_s : ContDiff ℝ ∞ nVec := contDiff_const
  have hA_s : ContDiff ℝ ∞ A := contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [contDiff_const, cdCoord 0, contDiff_const, contDiff_const]
  have hS_s : ContDiff ℝ ∞ S := contDiff_const.mul (cdCoord 1)
  have heps_s : ContDiff ℝ ∞ (Function.uncurry eps) := by
    change ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2)
    exact (contDiff_fst.pow 2).add contDiff_snd
  have hn0_0 : nVec 0 0 = 2 := rfl; have hn0_1 : nVec 0 1 = 0 := rfl
  have hn0_2 : nVec 0 2 = 0 := rfl; have hn0_3 : nVec 0 3 = 0 := rfl
  have htime : IsTimelikeCurrent (nVec 0) := by
    rw [isTimelikeCurrent_iff, minkowskiDot_apply, hn0_0, hn0_1, hn0_2, hn0_3]; norm_num
  have hp_const : ∀ y μ, p y μ = ![-4, 0, 0, 0] μ := fun y μ ↦ by
    rw [show p y μ = isoMomentum eps (S y) (nVec y) μ from rfl,
      isoMomentum_sq_add htime (S y) μ, lowerIndex_apply]
    fin_cases μ
    · simp [nVec]; norm_num
    · simp [nVec]
    · simp [nVec]
    · simp [nVec]
  have hpd_p : ∀ a b : Fin 4, partialDeriv a (fun y ↦ p y b) 0 = 0 := fun a b ↦ by
    have hfn : (fun y ↦ p y b) = fun _ ↦ ![-4, 0, 0, 0] b := funext fun y ↦ hp_const y b
    rw [hfn, partialDeriv_const]
  have hF0 : ∀ a b : Fin 4, F 0 a b =
      (if a = 0 ∧ b = 1 then 1 else 0) - (if b = 0 ∧ a = 1 then 1 else 0) := curl4_A01
  have hT : isoTemperature eps (particleDensity (nVec 0)) (S 0) = 1 :=
    isoTemperature_sq_add (particleDensity (nVec 0)) (S 0)
  have hpd_S : ∀ ν' : Fin 4, partialDeriv ν' S 0 = if ν' = 1 then 2 else 0 := fun ν' ↦ by
    change partialDeriv ν' (fun y : Fin 4 → ℝ ↦ 2 * y 1) 0 = _
    rw [partialDeriv_const_mul, partialDeriv_coord_eq]
    fin_cases ν' <;> norm_num
  have hdiv_n : div4 nVec 0 = 0 := by
    rw [div4_apply, Fin.sum_univ_four]
    simp only [nVec, partialDeriv_const, add_zero]
  have h21 : ∀ ν' : Fin 4, -partialDeriv ν' P 0 -
      isoTemperature eps (particleDensity (nVec 0)) (S 0) * partialDeriv ν' S 0 =
      ∑ μ : Fin 4, nVec 0 μ * partialDeriv ν' (fun y ↦ p y μ) 0 := fun ν' ↦ by
    have h := hasFDerivAt_pressure_neg (heps_s.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hn_s.differentiable (WithTop.coe_ne_zero.mpr (by decide)) 0)
      (hS_s.differentiable (WithTop.coe_ne_zero.mpr (by decide)) 0) htime ν'
    rwa [← isoTemperature_apply] at h
  have h46 : ∀ ν' : Fin 4, ∑ μ : Fin 4, nVec 0 μ * vorticityTensor p F 0 μ ν' +
      p 0 ν' * div4 nVec 0 =
      isoTemperature eps (particleDensity (nVec 0)) (S 0) * partialDeriv ν' S 0 := fun ν' ↦ by
    rw [Fin.sum_univ_four, hn0_0, hn0_1, hn0_2, hn0_3, hdiv_n, hT, hpd_S ν']
    fin_cases ν' <;> simp only [vorticityTensor_apply, curl4_apply, hpd_p, hF0] <;> norm_num
  have hlor : ∑ lam : Fin 4, F 0 1 lam * nVec 0 lam = -2 := by
    rw [Fin.sum_univ_four, hn0_0, hn0_1, hn0_2, hn0_3]
    simp only [hF0]; norm_num
  have hlhs : ∑ μ : Fin 4, nVec 0 μ * partialDeriv μ (fun y ↦ p y 1) 0 + partialDeriv 1 P 0 =
      -2 := by
    have h21_1 := h21 1
    simp only [hT, hpd_S 1, ↓reduceIte, hpd_p, mul_zero, Finset.sum_const_zero] at h21_1 ⊢
    linarith
  refine ⟨nVec, A, eps, S, 0, 1, hn_s, hA_s, hS_s, heps_s, htime, h46, h21,
    by rw [hdiv_n]; ring, by rw [hlhs, hlor], hlhs, zero_mul _, by rw [hlhs, zero_mul]; norm_num⟩

end SpinOrbit

/-! ### 2. Appendix C: Totally Antisymmetric Spin Current and Erratum 12 -/

section SpinCurrent

/-- Three-index antisymmetrization `T_{[μ α β]}` (unnormalized 6-term alternating sum). -/
def antisym3 (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ α β : Fin 4) : ℝ :=
  T μ α β + T α β μ + T β μ α - T μ β α - T β α μ - T α μ β

theorem antisym3_def (T : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    antisym3 T = fun μ α β ↦ T μ α β + T α β μ + T β μ α - T μ β α - T β α μ - T α μ β := by
  rfl

@[simp] theorem antisym3_apply (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ α β : Fin 4) :
    antisym3 T μ α β = T μ α β + T α β μ + T β μ α - T μ β α - T β α μ - T α μ β := by
  rfl

theorem antisym3_swap01 (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ α β : Fin 4) :
    antisym3 T α μ β = -antisym3 T μ α β := by
  simp only [antisym3_apply]; ring

theorem antisym3_swap12 (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ α β : Fin 4) :
    antisym3 T μ β α = -antisym3 T μ α β := by
  simp only [antisym3_apply]; ring

theorem antisym3_swap02 (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ α β : Fin 4) :
    antisym3 T β α μ = -antisym3 T μ α β := by
  simp only [antisym3_apply]; ring

theorem antisym3_eq_zero_01 (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ β : Fin 4) :
    antisym3 T μ μ β = 0 := by
  simp only [antisym3_apply]; ring

theorem antisym3_eq_zero_12 (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ α : Fin 4) :
    antisym3 T μ α α = 0 := by
  simp only [antisym3_apply]; ring

theorem antisym3_eq_zero_02 (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ α : Fin 4) :
    antisym3 T μ α μ = 0 := by
  simp only [antisym3_apply]; ring

/-- Literal Appendix C spin current `σ_{μαβ} = -(1 / 6) p_{[μ} (∂_α p_{β]} + F_{αβ]})`
(`main.tex:787`) under unnormalized `antisym3`. -/
noncomputable def spinCurrentPaper (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) : ℝ :=
  -(1 / 6 : ℝ) *
    antisym3 (fun a b c ↦ p x a * (partialDeriv b (fun y ↦ p y c) x + F x b c)) μ α β

theorem spinCurrentPaper_def (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) :
    spinCurrentPaper p F = fun x μ α β ↦ -(1 / 6 : ℝ) *
      antisym3 (fun a b c ↦ p x a * (partialDeriv b (fun y ↦ p y c) x + F x b c)) μ α β := by
  rfl

@[simp] theorem spinCurrentPaper_apply (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) :
    spinCurrentPaper p F x μ α β = -(1 / 6 : ℝ) *
      antisym3 (fun a b c ↦ p x a * (partialDeriv b (fun y ↦ p y c) x + F x b c)) μ α β := by
  rfl

/-- Repaired Appendix C totally antisymmetric spin current
`σ_{μαβ} = -(1 / 2) p_{[μ} (∂_α p_{β]} + F_{αβ]})` (equivalently `-3` times the
`(1 / 6)`-normalized antisymmetrization), yielding `σ^ν = (1 / 2) Σ^ν`. -/
noncomputable def spinCurrent (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) : ℝ :=
  -(1 / 2 : ℝ) *
    antisym3 (fun a b c ↦ p x a * (partialDeriv b (fun y ↦ p y c) x + F x b c)) μ α β

theorem spinCurrent_def (p : (Fin 4 → ℝ) → Fin 4 → ℝ) (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) :
    spinCurrent p F = fun x μ α β ↦ -(1 / 2 : ℝ) *
      antisym3 (fun a b c ↦ p x a * (partialDeriv b (fun y ↦ p y c) x + F x b c)) μ α β := by
  rfl

@[simp] theorem spinCurrent_apply (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) :
    spinCurrent p F x μ α β = -(1 / 2 : ℝ) *
      antisym3 (fun a b c ↦ p x a * (partialDeriv b (fun y ↦ p y c) x + F x b c)) μ α β := by
  rfl

/-- `spinCurrent = 3 * spinCurrentPaper`. -/
theorem spinCurrent_eq_three_mul_spinCurrentPaper (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) :
    spinCurrent p F x μ α β = 3 * spinCurrentPaper p F x μ α β := by
  rw [spinCurrent_apply, spinCurrentPaper_apply]; ring

/-- `spinCurrent` equals `-3` times the normalized `(1 / 6)`-weighted antisymmetrization. -/
theorem spinCurrent_eq_neg_three_mul_norm (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) :
    spinCurrent p F x μ α β = -3 * ((1 / 6 : ℝ) *
      antisym3 (fun a b c ↦ p x a * (partialDeriv b (fun y ↦ p y c) x + F x b c)) μ α β) := by
  rw [spinCurrent_apply]; ring

theorem spinCurrent_swap01 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) :
    spinCurrent p F x α μ β = -spinCurrent p F x μ α β := by
  rw [spinCurrent_apply, spinCurrent_apply, antisym3_swap01]; ring

theorem spinCurrent_swap12 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) :
    spinCurrent p F x μ β α = -spinCurrent p F x μ α β := by
  rw [spinCurrent_apply, spinCurrent_apply, antisym3_swap12]; ring

theorem spinCurrent_swap02 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) :
    spinCurrent p F x β α μ = -spinCurrent p F x μ α β := by
  rw [spinCurrent_apply, spinCurrent_apply, antisym3_swap02]; ring

theorem spinCurrent_eq_zero_01 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ β : Fin 4) :
    spinCurrent p F x μ μ β = 0 := by
  rw [spinCurrent_apply, antisym3_eq_zero_01, mul_zero]

theorem spinCurrent_eq_zero_12 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α : Fin 4) :
    spinCurrent p F x μ α α = 0 := by
  rw [spinCurrent_apply, antisym3_eq_zero_12, mul_zero]

theorem spinCurrent_eq_zero_02 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α : Fin 4) :
    spinCurrent p F x μ α μ = 0 := by
  rw [spinCurrent_apply, antisym3_eq_zero_02, mul_zero]

theorem spinCurrentPaper_swap01 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) :
    spinCurrentPaper p F x α μ β = -spinCurrentPaper p F x μ α β := by
  rw [spinCurrentPaper_apply, spinCurrentPaper_apply, antisym3_swap01]; ring

theorem spinCurrentPaper_swap12 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) :
    spinCurrentPaper p F x μ β α = -spinCurrentPaper p F x μ α β := by
  rw [spinCurrentPaper_apply, spinCurrentPaper_apply, antisym3_swap12]; ring

theorem spinCurrentPaper_swap02 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α β : Fin 4) :
    spinCurrentPaper p F x β α μ = -spinCurrentPaper p F x μ α β := by
  rw [spinCurrentPaper_apply, spinCurrentPaper_apply, antisym3_swap02]; ring

theorem spinCurrentPaper_eq_zero_01 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ β : Fin 4) :
    spinCurrentPaper p F x μ μ β = 0 := by
  rw [spinCurrentPaper_apply, antisym3_eq_zero_01, mul_zero]

theorem spinCurrentPaper_eq_zero_12 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α : Fin 4) :
    spinCurrentPaper p F x μ α α = 0 := by
  rw [spinCurrentPaper_apply, antisym3_eq_zero_12, mul_zero]

theorem spinCurrentPaper_eq_zero_02 (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ α : Fin 4) :
    spinCurrentPaper p F x μ α μ = 0 := by
  rw [spinCurrentPaper_apply, antisym3_eq_zero_02, mul_zero]

/-- Spin tensor `σ_{αβ} = -u^ν σ_{ναβ}` (`main.tex:785`). -/
def spinTensor (u : (Fin 4 → ℝ) → Fin 4 → ℝ) (σ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  -∑ ν : Fin 4, u x ν * σ x ν α β

theorem spinTensor_def (u : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (σ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    spinTensor u σ = fun x α β ↦ -∑ ν : Fin 4, u x ν * σ x ν α β := by rfl

@[simp] theorem spinTensor_apply (u : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (σ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    spinTensor u σ x α β = -∑ ν : Fin 4, u x ν * σ x ν α β := by rfl

/-- Dual spin tensor `{}^*σ^{μν} = (1 / 2) ε^{μναβ} σ_{αβ}` (`main.tex:785`). -/
noncomputable def dualSpinTensor (u : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (σ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  dualTensor (spinTensor u σ x) μ ν

theorem dualSpinTensor_def (u : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (σ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    dualSpinTensor u σ = fun x μ ν ↦ dualTensor (spinTensor u σ x) μ ν := by rfl

@[simp] theorem dualSpinTensor_apply (u : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (σ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    dualSpinTensor u σ x μ ν = dualTensor (spinTensor u σ x) μ ν := by rfl

/-- Spin density `σ^ν = u_μ {}^*σ^{μν}` (`main.tex:785`). -/
noncomputable def spinDensity (u : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (σ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  ∑ μ : Fin 4, lowerIndex (u x) μ * dualSpinTensor u σ x μ ν

theorem spinDensity_def (u : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (σ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    spinDensity u σ = fun x ν ↦ ∑ μ : Fin 4, lowerIndex (u x) μ * dualSpinTensor u σ x μ ν := by
  rfl

@[simp] theorem spinDensity_apply (u : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (σ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    spinDensity u σ x ν = ∑ μ : Fin 4, lowerIndex (u x) μ * dualSpinTensor u σ x μ ν := by
  rfl

private theorem spinDensity_const_mul (u : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (σ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (c : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    spinDensity u (fun y a b c' ↦ c * σ y a b c') x ν = c * spinDensity u σ x ν := by
  simp only [spinDensity_apply, dualSpinTensor_apply, dualTensor_apply, spinTensor_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun β _ ↦ ?_
  have hs : (∑ a : Fin 4, u x a * (c * σ x a α β)) = c * ∑ a : Fin 4, u x a * σ x a α β := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hs]; ring

private theorem spinDensity_antisym3_eq {u p : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} {w C : ℝ}
    (hu : minkowskiDot (u x) (u x) = -1) (hp : p x = w • lowerIndex (u x)) (ν : Fin 4) :
    spinDensity u (fun y a b c ↦ C *
      antisym3 (fun a' b' c' ↦ p y a' * (partialDeriv b' (fun z ↦ p z c') y + F y b' c'))
        a b c) x ν = -C * kineticHelicity p F x ν := by
  let M : Fin 4 → Fin 4 → ℝ := fun b c ↦ partialDeriv b (fun z ↦ p z c) x + F x b c
  have hdot : ∑ a : Fin 4, u x a * p x a = -w := by
    have hpa : ∀ a : Fin 4, p x a = w * lowerIndex (u x) a := fun a ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hp a
    calc ∑ a : Fin 4, u x a * p x a
        = w * pair4 (u x) (lowerIndex (u x)) := by
          rw [pair4_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hpa a]; ring
      _ = -w := by rw [pair4_lowerIndex_right, hu]; ring
  have hkill02 : ∀ β : Fin 4,
      (∑ μ : Fin 4, ∑ α : Fin 4,
        leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x α)) = 0 := fun β ↦ by
    have hpa : ∀ α : Fin 4, p x α = w * lowerIndex (u x) α := fun α ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hp α
    exact sum_eq_zero_of_skew fun μ α ↦ by
      rw [leviCivita4_swap02 μ ν α β, hpa μ, hpa α]; ring
  have hkill03 : ∀ α : Fin 4,
      (∑ μ : Fin 4, ∑ β : Fin 4,
        leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x β)) = 0 := fun α ↦ by
    have hpb : ∀ β : Fin 4, p x β = w * lowerIndex (u x) β := fun β ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hp β
    exact sum_eq_zero_of_skew fun μ β ↦ by
      rw [leviCivita4_swap03 μ ν α β, hpb μ, hpb β]; ring
  have hsplit_a : ∀ α β : Fin 4,
      (∑ a : Fin 4, u x a *
        antisym3 (fun a' b' c' ↦ p x a' * M b' c') a α β) =
      -w * (M α β - M β α) + p x α * (∑ a : Fin 4, u x a * (M β a - M a β)) +
        p x β * (∑ a : Fin 4, u x a * (M a α - M α a)) := fun α β ↦ by
    have hterm : ∀ a : Fin 4, u x a * antisym3 (fun a' b' c' ↦ p x a' * M b' c') a α β =
        (u x a * p x a) * (M α β - M β α) + p x α * (u x a * (M β a - M a β)) +
          p x β * (u x a * (M a α - M α a)) := fun a ↦ by
      simp only [antisym3_apply]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hdot]
  have hmain : spinDensity u (fun y a b c ↦
      antisym3 (fun a' b' c' ↦ p y a' * (partialDeriv b' (fun z ↦ p z c') y + F y b' c'))
        a b c) x ν = -kineticHelicity p F x ν := by
    rw [spinDensity_apply]
    simp only [dualSpinTensor_apply, dualTensor_apply, spinTensor_apply]
    have hpa : ∀ μ : Fin 4, w * lowerIndex (u x) μ = p x μ := fun μ ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using (congrFun hp μ).symm
    let A : Fin 4 → ℝ := fun β ↦ ∑ a : Fin 4, u x a * (M β a - M a β)
    let B : Fin 4 → ℝ := fun α ↦ ∑ a : Fin 4, u x a * (M a α - M α a)
    have hterm : ∀ μ α β : Fin 4,
        lowerIndex (u x) μ * ((1 / 2 : ℝ) * (leviCivita4 μ ν α β *
          (-∑ a : Fin 4, u x a * antisym3 (fun a' b' c' ↦ p x a' * M b' c') a α β))) =
        (1 / 2 : ℝ) * (p x μ * (leviCivita4 μ ν α β * (M α β - M β α))) +
          (-(1 / 2 : ℝ)) * (A β * (leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x α))) +
          (-(1 / 2 : ℝ)) * (B α * (leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x β))) :=
      fun μ α β ↦ by rw [hsplit_a α β, ← hpa μ]; ring
    have hsum_step : ∀ μ : Fin 4,
        lowerIndex (u x) μ * ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          leviCivita4 μ ν α β * (-∑ a : Fin 4, u x a *
            antisym3 (fun a' b' c' ↦ p x a' * M b' c') a α β)) =
        ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          p x μ * (leviCivita4 μ ν α β * (M α β - M β α))) +
        (-(1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          A β * (leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x α))) +
        (-(1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          B α * (leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x β))) := fun μ ↦ by
      simp_rw [Finset.mul_sum, hterm]
      simp only [Finset.sum_add_distrib]
    change ∑ μ : Fin 4, lowerIndex (u x) μ * ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
        leviCivita4 μ ν α β * (-∑ a : Fin 4, u x a *
          antisym3 (fun a' b' c' ↦ p x a' * M b' c') a α β)) = _
    simp_rw [hsum_step, Finset.sum_add_distrib]
    have hZ2 : (∑ μ : Fin 4, -(1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
        A β * (leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x α))) = 0 := by
      rw [← Finset.mul_sum]
      have hs : (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          A β * (leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x α))) = 0 := by
        simp_rw [Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm (s := Finset.univ)
          (t := Finset.univ) (f := fun α β ↦
            A β * (leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x α)))]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun β _ ↦ by
          simp_rw [← Finset.mul_sum]; rw [hkill02 β, mul_zero]
      rw [hs, mul_zero]
    have hZ3 : (∑ μ : Fin 4, -(1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
        B α * (leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x β))) = 0 := by
      rw [← Finset.mul_sum]
      have hs : (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          B α * (leviCivita4 μ ν α β * (lowerIndex (u x) μ * p x β))) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun α _ ↦ by
          simp_rw [← Finset.mul_sum]; rw [hkill03 α, mul_zero]
      rw [hs, mul_zero]
    rw [hZ2, hZ3, add_zero, add_zero, kineticHelicity_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hswap : (∑ α : Fin 4, ∑ β : Fin 4, p x μ * (leviCivita4 μ ν α β * M β α)) =
        -(∑ α : Fin 4, ∑ β : Fin 4, p x μ * (leviCivita4 μ ν α β * M α β)) := by
      rw [Finset.sum_comm]; simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        rw [leviCivita4_swap23 μ ν β α]; ring
    have hsplitM : (∑ α : Fin 4, ∑ β : Fin 4, p x μ * (leviCivita4 μ ν α β * (M α β - M β α))) =
        2 * ∑ α : Fin 4, ∑ β : Fin 4, p x μ * (leviCivita4 μ ν α β * M α β) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hswap]; ring
    rw [hsplitM, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
      rw [leviCivita4_swap01 ν μ α β]; dsimp only [M]; ring
  rw [spinDensity_const_mul, hmain]; ring

/-- Exact Appendix C spin-density identity (`main.tex:787`): when `u^μ u_μ = -1` and
`p_μ = w u_μ` (`\la{19}`), the repaired spin current `spinCurrent` yields
`σ^ν = (1 / 2) Σ^ν`. -/
theorem spinDensity_spinCurrent_eq {u p : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} {w : ℝ}
    (hu : minkowskiDot (u x) (u x) = -1) (hp : p x = w • lowerIndex (u x)) (ν : Fin 4) :
    spinDensity u (spinCurrent p F) x ν = (1 / 2 : ℝ) * kineticHelicity p F x ν := by
  have hfn : spinCurrent p F = fun y a b c ↦ -(1 / 2 : ℝ) *
      antisym3 (fun a' b' c' ↦ p y a' * (partialDeriv b' (fun z ↦ p z c') y + F y b' c'))
        a b c := funext fun y ↦ funext fun a ↦ funext fun b ↦ funext fun c ↦
    spinCurrent_apply p F y a b c
  rw [hfn, spinDensity_antisym3_eq hu hp ν]; ring

/-- Literal `spinCurrentPaper` (with `-(1 / 6)` prefactor under unnormalized `antisym3`)
contracts to `(1 / 6) Σ^ν` instead of `(1 / 2) Σ^ν`. -/
theorem spinDensity_spinCurrentPaper_eq {u p : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} {w : ℝ}
    (hu : minkowskiDot (u x) (u x) = -1) (hp : p x = w • lowerIndex (u x)) (ν : Fin 4) :
    spinDensity u (spinCurrentPaper p F) x ν = (1 / 6 : ℝ) * kineticHelicity p F x ν := by
  have hfn : spinCurrentPaper p F = fun y a b c ↦ -(1 / 6 : ℝ) *
      antisym3 (fun a' b' c' ↦ p y a' * (partialDeriv b' (fun z ↦ p z c') y + F y b' c'))
        a b c := funext fun y ↦ funext fun a ↦ funext fun b ↦ funext fun c ↦
    spinCurrentPaper_apply p F y a b c
  rw [hfn, spinDensity_antisym3_eq hu hp ν]; ring

/-- Under the `(1 / 6)`-normalized antisymmetrization convention, the literal `-(1 / 6)`
prefactor gives `-(1 / 36) antisym3 ...`, which contracts to `(1 / 36) Σ^ν`. -/
theorem spinDensity_spinCurrent_norm_paper_eq {u p : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} {w : ℝ}
    (hu : minkowskiDot (u x) (u x) = -1) (hp : p x = w • lowerIndex (u x)) (ν : Fin 4) :
    spinDensity u (fun y a b c ↦ -(1 / 6 : ℝ) * ((1 / 6 : ℝ) *
      antisym3 (fun a' b' c' ↦ p y a' * (partialDeriv b' (fun z ↦ p z c') y + F y b' c'))
        a b c)) x ν = (1 / 36 : ℝ) * kineticHelicity p F x ν := by
  have hfn : (fun y a b c ↦ -(1 / 6 : ℝ) * ((1 / 6 : ℝ) *
      antisym3 (fun a' b' c' ↦ p y a' * (partialDeriv b' (fun z ↦ p z c') y + F y b' c'))
        a b c)) = fun y a b c ↦ -(1 / 36 : ℝ) *
      antisym3 (fun a' b' c' ↦ p y a' * (partialDeriv b' (fun z ↦ p z c') y + F y b' c'))
        a b c := by ext y a b c; ring
  rw [hfn, spinDensity_antisym3_eq hu hp ν]; ring

/-- **Erratum 12 (`main.tex:787`, Appendix C)**: For `u = ![1, 0, 0, 0]`, `p = lowerIndex u`,
and constant antisymmetric `F` (`F_{23} = 1 / 2`), `spinDensity u (spinCurrentPaper p F) 0 1`
equals `1 / 6`, whereas `(1 / 2) Σ^1 = 1 / 2` (`1 / 6 ≠ 1 / 2`), and
`spinDensity u (spinCurrent p F) 0 1 = 1 / 2`. -/
theorem erratum_spin_current_factor :
    ∃ (u p : (Fin 4 → ℝ) → Fin 4 → ℝ) (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
      (x : Fin 4 → ℝ) (ν : Fin 4),
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ p ∧
      (∀ y : Fin 4 → ℝ, minkowskiDot (u y) (u y) = -1) ∧
      (∀ y : Fin 4 → ℝ, p y = (1 : ℝ) • lowerIndex (u y)) ∧
      (∀ y a b : Fin 4, F y b a = -F y a b) ∧
      spinDensity u (spinCurrentPaper p F) x ν = 1 / 6 ∧
      spinDensity u (spinCurrent p F) x ν = 1 / 2 ∧
      (1 / 2 : ℝ) * kineticHelicity p F x ν = 1 / 2 ∧
      spinDensity u (spinCurrentPaper p F) x ν ≠ (1 / 2 : ℝ) * kineticHelicity p F x ν := by
  let u : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ ↦ ![1, 0, 0, 0]
  let p : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ lowerIndex (u y)
  let F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
    fun _ a b ↦ if a = 2 ∧ b = 3 then 1 / 2 else if a = 3 ∧ b = 2 then -(1 / 2) else 0
  have hu_dot : ∀ y : Fin 4 → ℝ, minkowskiDot (u y) (u y) = -1 := fun y ↦ by
    rw [minkowskiDot_apply]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hp_smul : ∀ y : Fin 4 → ℝ, p y = (1 : ℝ) • lowerIndex (u y) := fun y ↦ (one_smul ℝ _).symm
  have hF_anti : ∀ y a b : Fin 4, F y b a = -F y a b := fun _ a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [F]
  have hK : kineticHelicity p F 0 1 = 1 := by
    rw [kineticHelicity_apply]
    have hp0 : ∀ a : Fin 4, p 0 a = if a = 0 then -1 else 0 := fun a ↦ by
      fin_cases a <;> simp [p, u, lowerIndex_apply]
    have hpd : ∀ b c : Fin 4, partialDeriv b (fun y ↦ p y c) 0 = 0 := fun b c ↦ by
      change partialDeriv b (fun _ : Fin 4 → ℝ ↦ lowerIndex ![1, 0, 0, 0] c) 0 = 0
      exact partialDeriv_const b _ 0
    simp_rw [hp0, hpd]
    simp only [Fin.sum_univ_four, F, Fin.isValue, Fin.reduceEq, and_true, and_false,
      ↓reduceIte, zero_add, add_zero, mul_zero, zero_mul, leviCivita4_eq_zero_01,
      leviCivita4_eq_zero_02, leviCivita4_eq_zero_03, leviCivita4_eq_zero_12,
      leviCivita4_eq_zero_13, leviCivita4_eq_zero_23, leviCivita4_1023, leviCivita4_1032]
    norm_num
  have h1 := spinDensity_spinCurrentPaper_eq (F := F) (hu_dot 0) (hp_smul 0) 1
  have h2 := spinDensity_spinCurrent_eq (F := F) (hu_dot 0) (hp_smul 0) 1
  rw [hK] at h1 h2
  refine ⟨u, p, F, 0, 1, contDiff_const,
    show ContDiff ℝ ∞ (fun _ : Fin 4 → ℝ ↦ lowerIndex ![1, 0, 0, 0]) from contDiff_const,
    hu_dot, hp_smul, hF_anti, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hK]; norm_num
  · rw [hK]; linarith

end SpinCurrent

end Papers.arxiv_2403_19909
