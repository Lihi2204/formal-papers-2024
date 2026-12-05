module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Basilio, V. G. Kupriyanov, M. A.
   Kurkov, "Charged Particle in Lie-Poisson Electrodynamics", arXiv:2412.10247 (v1),
   https://arxiv.org/abs/2412.10247. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10247.MinkowskiPoisson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Purely Spatial Non-Commutativity, Temporal Gauge, and `su(2)` Mechanics

Formalization of `arXiv:2412.10247v1`, Sections 3a–3b and Appendix A:

- Purely spatial non-commutativity `{t, x^i} = 0` (`IsPurelySpatial`, Eqs. `\eqref{simple1}`–
  `\eqref{simple2}`), temporal gauge `τ = t` positive mass-shell root `p_0 = A_0 + √(m^2 + |π|^2)`
  (`temporalGaugeRoot`, Eq. `\eqref{constre}`), reduced spatial Hamiltonian
  `H(x, p) = √(m^2 + |π(x, p)|^2) + A_0(x)` (`spatialHamiltonian`, Eq. `\eqref{LLHami}`), and
  reduced spatial Hamilton equations `spatial_hamilton_eom` (Eq. `\eqref{Hami}`).
- 3D `su(2)` Lie-algebra structure constants `{x^k, x^l} = 2α ε^{klm} x^m`
  (`su2StructureConstants`, Eq. `\eqref{su2}`), form factors `χ(t)` and `b(t)` (Eq. `\eqref{chi}`),
  and the differential identity `2 ∂_q b(q) + χ(q) b(q) + 1 = 0` (`su2_consirel`,
  Eq. `\eqref{consirel}`).
- The `3 × 3` `su(2)` matrix `γ^k_a(p)` (`su2Gamma`, Eq. `\eqref{gammasu2a}`) and proof of the
  first master equation `su2Gamma_firstMasterEq` on the regular region `α ≠ 0`, `p ≠ 0`,
  `sin(√(α^2 |p|^2)) ≠ 0`.
- Appendix A gauge-invariant momenta `π̄(p, A)` (`su2PiBar`, Eq. `\eqref{tildepi1}`) and
  `π(p, A)` (`su2Pi`, Eq. `\eqref{tildepi}` / `\eqref{pi}`), proofs of the gauge-invariance PDE
  `\eqref{mepi1}` (`su2PiBar_gauge_pde`, `su2Pi_gauge_pde`), and the zero-potential identity
  `π(p, 0) = p` (`su2Pi_zero_potential`, Eq. (A.11)).
- Change of variables `k = (sin(√(α^2 |p|^2)) / √(α^2 |p|^2)) p` (`su2KVar`, Eq. (3.21)),
  `γ̃(k)` (`su2GammaTilde`, Eq. (3.22)), `π̃(k, A)` (`su2PiTilde`, Eq. `\eqref{pisu2}`), proofs of
  `su2GammaTilde_firstMasterEq` and `su2PiTilde_gauge_pde`, and the deformed Kepler Hamiltonian
  `su2KeplerHamiltonian` (Eq. `\eqref{su2NewHam}`).

## Main declarations

- `Papers.arxiv_2412_10247.spatialNormSq`
- `Papers.arxiv_2412_10247.IsPurelySpatial`
- `Papers.arxiv_2412_10247.temporalGaugeRoot`
- `Papers.arxiv_2412_10247.spatialHamiltonian`
- `Papers.arxiv_2412_10247.spatial_hamilton_eom`
- `Papers.arxiv_2412_10247.su2StructureConstants`
- `Papers.arxiv_2412_10247.su2Chi`
- `Papers.arxiv_2412_10247.su2B`
- `Papers.arxiv_2412_10247.su2_consirel`
- `Papers.arxiv_2412_10247.su2Gamma`
- `Papers.arxiv_2412_10247.su2Gamma_firstMasterEq`
- `Papers.arxiv_2412_10247.su2PiBar`
- `Papers.arxiv_2412_10247.su2Pi`
- `Papers.arxiv_2412_10247.su2PiBar_gauge_pde`
- `Papers.arxiv_2412_10247.su2Pi_gauge_pde`
- `Papers.arxiv_2412_10247.su2Pi_zero_potential`
- `Papers.arxiv_2412_10247.su2KVar`
- `Papers.arxiv_2412_10247.su2GammaTilde`
- `Papers.arxiv_2412_10247.su2PiTilde`
- `Papers.arxiv_2412_10247.su2GammaTilde_firstMasterEq`
- `Papers.arxiv_2412_10247.su2PiTilde_gauge_pde`
- `Papers.arxiv_2412_10247.su2KeplerHamiltonian`

## Source correspondence

- `MQ_01d++.tex`:
  - Eqs. `\eqref{simple1}`–`\eqref{Hami}` (lines 875–913): purely spatial non-commutativity,
    temporal gauge `τ = t`, mass-shell root, and reduced spatial Hamilton equations.
  - Eqs. `\eqref{su2}`–`\eqref{su2NewHam}` (lines 944–991): `su(2)` structure constants,
    form factors `χ` and `b`, matrix `γ^k_a(p)`, gauge-invariant momenta `π̄` and `π`,
    change of variables `k`, `γ̃`, `π̃`, and deformed Kepler Hamiltonian.
  - Eqs. `\eqref{pi1}`–(A.11) (lines 1216–1270): Appendix A derivation of `π̄`, differential
    identity `\eqref{consirel}`, `π`, and `π|_{A=0} = p`.

## Formalization Notes

- In Eq. `\eqref{gammasu2a}` (line 951), the spatial contraction `p_a p^k` uses the Euclidean
  spatial convention `p^k = p_k` (consistent with line 868, the universal form factor `G(p̂)`,
  the first master equation `\eqref{firstmaster}`, and Eq. (3.22)).
- In Eq. (3.23) (line 980), the cross-product term in `π̃(k, A)` is printed as
  `+α (k × A)` instead of `+α (A × k)` (consistent with Eqs. `\eqref{tildepi1}` and
  `\eqref{tildepi1}`, lines 963 and 1255, where `π̄` carries `+α (A × p)`, under the rescaling
  `k = (sin √r / √r) p` and `A ↦ (sin √q / √q) A`). Disproved by
  `su2_eq323_sign_counterexample` and repaired in `su2PiTilde` and `su2PiTilde_gauge_pde`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10247

/-! ### Section 3a: Purely spatial non-commutativity and temporal gauge -/

/-- Euclidean squared norm `|v|^2 = ∑_j (v_j)^2` on `ℝ^d`. -/
def spatialNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, v j ^ 2

theorem spatialNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ spatialNormSq v :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j)

@[simp]
theorem spatialNormSq_zero {d : ℕ} : spatialNormSq (0 : Fin d → ℝ) = 0 := by
  simp [spatialNormSq]

theorem spatialNormSq_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) :
    spatialNormSq v = 0 ↔ v = 0 := by
  simp only [spatialNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (v j)),
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

/-- Purely spatial non-commutativity in `n`-dimensional spacetime (Eqs. `\eqref{simple1}`–
`\eqref{simple2}`): `{t, x^μ} = 0`, `γ^0_μ = δ^0_μ = γ^μ_0`, and `γ` is independent of `p_0`. -/
structure IsPurelySpatial {n : ℕ} [NeZero n] (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Time-space structure constants vanish: `C^{0μ}_σ = 0`. -/
  c_zero_left : ∀ μ σ : Fin n, C.c 0 μ σ = 0
  /-- Time-component structure constants vanish: `C^{μν}_0 = 0`. -/
  c_zero_right : ∀ μ ν : Fin n, C.c μ ν 0 = 0
  /-- Time row of `γ` is trivial: `γ^0_μ(p) = δ^0_μ`. -/
  gamma_zero_row : ∀ (p : Fin n → ℝ) (μ : Fin n), γ p 0 μ = if μ = 0 then 1 else 0
  /-- Time column of `γ` is trivial: `γ^μ_0(p) = δ^μ_0`. -/
  gamma_zero_col : ∀ (p : Fin n → ℝ) (μ : Fin n), γ p μ 0 = if μ = 0 then 1 else 0
  /-- `γ(p)` does not depend on the temporal momentum `p_0`. -/
  gamma_indep_zero : ∀ p q : Fin n → ℝ, (∀ i : Fin n, i ≠ 0 → p i = q i) → γ p = γ q

theorem IsPurelySpatial.poissonBivector_zero_left {n : ℕ} [NeZero n]
    {C : LieStructureConstants n} {γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsPurelySpatial C γ) (x : Fin n → ℝ) (μ : Fin n) :
    C.poissonBivector x 0 μ = 0 := by
  rw [LieStructureConstants.poissonBivector_def]
  simp [h.c_zero_left]

/-- Positive mass-shell root `p_0 = A_0 + √(m^2 + |π|^2)` in temporal gauge `τ = t`
(Eq. `\eqref{constre}`). -/
noncomputable def temporalGaugeRoot {d : ℕ} (A0 m : ℝ) (piVec : Fin d → ℝ) : ℝ :=
  A0 + Real.sqrt (m ^ 2 + spatialNormSq piVec)

/-- `temporalGaugeRoot` solves the mass-shell constraint `(p_0 - A_0)^2 - |π|^2 - m^2 = 0`
(Eq. `\eqref{constre}`). -/
theorem temporalGaugeRoot_satisfies_mass_shell {d : ℕ} (A0 m : ℝ) (piVec : Fin d → ℝ) :
    (temporalGaugeRoot A0 m piVec - A0) ^ 2 - spatialNormSq piVec - m ^ 2 = 0 := by
  have hnonneg : 0 ≤ m ^ 2 + spatialNormSq piVec :=
    add_nonneg (sq_nonneg m) (spatialNormSq_nonneg piVec)
  simp only [temporalGaugeRoot, add_sub_cancel_left, Real.sq_sqrt hnonneg]
  ring

/-- Reduced spatial Hamiltonian `H(x, p) = √(m^2 + |π(x, p)|^2) + A_0(x)` after eliminating
`p_0` and `Λ` in temporal gauge `τ = t` (Eq. `\eqref{LLHami}`). -/
noncomputable def spatialHamiltonian {d : ℕ}
    (piSpatial : (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ)
    (A0 : (Fin d → ℝ) → ℝ) (m : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  Real.sqrt (m ^ 2 + spatialNormSq (piSpatial z.1 z.2)) + A0 z.1

/-- Reduced spatial Hamilton equations `{H, x^j}` and `{H, p_j}` on spatial phase space
(Eq. `\eqref{Hami}`). -/
theorem spatial_hamilton_eom {d : ℕ} (C : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (piSpatial : (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ)
    (A0 : (Fin d → ℝ) → ℝ) (m : ℝ) (x p : Fin d → ℝ) (j : Fin d) :
    liePoissonBracket C γ (spatialHamiltonian piSpatial A0 m) (fun z ↦ z.1 j) x p =
      -(∑ k : Fin d,
          C.poissonBivector x j k *
            partialCoord k (fun y ↦ spatialHamiltonian piSpatial A0 m (y, p)) x) -
      (∑ k : Fin d,
          γ p j k * partialCoord k (fun q ↦ spatialHamiltonian piSpatial A0 m (x, q)) p) ∧
    liePoissonBracket C γ (spatialHamiltonian piSpatial A0 m) (fun z ↦ z.2 j) x p =
      ∑ k : Fin d,
        γ p k j * partialCoord k (fun y ↦ spatialHamiltonian piSpatial A0 m (y, p)) x := by
  classical
  let H := spatialHamiltonian piSpatial A0 m
  constructor
  · rw [liePoissonBracket_antisymm, liePoissonBracket_def]
    simp only [partialCoord_proj, partialCoord_const, mul_zero, sub_zero]
    have h1 : (∑ μ : Fin d, ∑ ν : Fin d,
        C.poissonBivector x μ ν * (if j = μ then 1 else 0) *
          partialCoord ν (fun y ↦ spatialHamiltonian piSpatial A0 m (y, p)) x) =
        ∑ k : Fin d, C.poissonBivector x j k *
          partialCoord k (fun y ↦ spatialHamiltonian piSpatial A0 m (y, p)) x := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro μ _ hμ
        refine Finset.sum_eq_zero fun ν _ ↦ ?_
        simp [hμ.symm]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    have h2 : (∑ μ : Fin d, ∑ ν : Fin d,
        γ p μ ν * ((if j = μ then 1 else 0) *
          partialCoord ν (fun q ↦ spatialHamiltonian piSpatial A0 m (x, q)) p)) =
        ∑ k : Fin d, γ p j k *
          partialCoord k (fun q ↦ spatialHamiltonian piSpatial A0 m (x, q)) p := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro μ _ hμ
        refine Finset.sum_eq_zero fun ν _ ↦ ?_
        simp [hμ.symm]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [h1, h2]
    ring
  · rw [liePoissonBracket_antisymm, liePoissonBracket_def]
    simp only [partialCoord_proj, partialCoord_const, mul_zero,
      zero_mul, Finset.sum_const_zero, zero_add, zero_sub]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro ν _ hν
      simp [hν.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))

/-! ### Section 3b: 3D `su(2)` structure constants and form factors `χ`, `b` -/

private theorem leviCivita3_apply (k l m : Fin 3) :
    leviCivita3 k l m =
      if (k = 0 ∧ l = 1 ∧ m = 2) ∨ (k = 1 ∧ l = 2 ∧ m = 0) ∨ (k = 2 ∧ l = 0 ∧ m = 1) then 1
      else if (k = 0 ∧ l = 2 ∧ m = 1) ∨ (k = 2 ∧ l = 1 ∧ m = 0) ∨ (k = 1 ∧ l = 0 ∧ m = 2) then -1
      else 0 := rfl

private lemma crossProduct_zero (u v : Fin 3 → ℝ) :
    crossProduct u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [crossProduct, LinearMap.mk₂_apply]

private lemma crossProduct_one (u v : Fin 3 → ℝ) :
    crossProduct u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [crossProduct, LinearMap.mk₂_apply]

private lemma crossProduct_two (u v : Fin 3 → ℝ) :
    crossProduct u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [crossProduct, LinearMap.mk₂_apply]

/-- 3D `su(2)` Lie-algebra structure constants `C^{kl}_m = 2α ε^{klm}` (Eq. `\eqref{su2}`). -/
def su2StructureConstants (α : ℝ) : LieStructureConstants 3 where
  c k l m := 2 * α * leviCivita3 k l m
  antisymm k l m := by
    fin_cases k <;> fin_cases l <;> fin_cases m <;> simp [leviCivita3_apply]
  jacobi k l r lam := by
    fin_cases k <;> fin_cases l <;> fin_cases r <;> fin_cases lam <;>
      simp [Fin.sum_univ_three, leviCivita3_apply]

@[simp]
theorem su2StructureConstants_c (α : ℝ) (k l m : Fin 3) :
    (su2StructureConstants α).c k l m = 2 * α * leviCivita3 k l m := rfl

theorem su2StructureConstants_poissonBivector (α : ℝ) (x : Fin 3 → ℝ) (k l : Fin 3) :
    (su2StructureConstants α).poissonBivector x k l =
      2 * α * ∑ m : Fin 3, leviCivita3 k l m * x m := by
  rw [LieStructureConstants.poissonBivector_def]
  simp [Finset.mul_sum, mul_assoc]

/-- The `su(2)` form factor `χ(t) = (√t cot(√t) - 1) / t` (Eq. `\eqref{chi}`). -/
noncomputable def su2Chi (t : ℝ) : ℝ :=
  (Real.sqrt t * Real.cot (Real.sqrt t) - 1) / t

/-- The `su(2)` form factor `b(t) = √t cot(√t)` (Eq. `\eqref{chi}`). -/
noncomputable def su2B (t : ℝ) : ℝ :=
  Real.sqrt t * Real.cot (Real.sqrt t)

theorem su2B_eq_one_add_mul_su2Chi {t : ℝ} (ht : t ≠ 0) :
    su2B t = 1 + t * su2Chi t := by
  simp only [su2B, su2Chi]
  field_simp [ht]
  ring

theorem hasDerivAt_su2B {q : ℝ} (hq : 0 < q) (hsin : Real.sin (Real.sqrt q) ≠ 0) :
    HasDerivAt su2B (-(su2Chi q * su2B q + 1) / 2) q := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt q)) q :=
    Real.hasDerivAt_sqrt hq.ne'
  have hcot0 : HasDerivAt (fun x ↦ Real.cos (Real.sqrt x) / Real.sin (Real.sqrt x))
      ((-Real.sin (Real.sqrt q) * (1 / (2 * Real.sqrt q)) * Real.sin (Real.sqrt q) -
        Real.cos (Real.sqrt q) * (Real.cos (Real.sqrt q) * (1 / (2 * Real.sqrt q)))) /
       Real.sin (Real.sqrt q) ^ 2) q :=
    ((Real.hasDerivAt_cos (Real.sqrt q)).comp q hsq).div
      ((Real.hasDerivAt_sin (Real.sqrt q)).comp q hsq) hsin
  have hcot_eq : (fun x ↦ Real.cot (Real.sqrt x)) =
      fun x ↦ Real.cos (Real.sqrt x) / Real.sin (Real.sqrt x) := by
    ext x; exact Real.cot_eq_cos_div_sin (Real.sqrt x)
  have hcot : HasDerivAt (fun x ↦ Real.cot (Real.sqrt x))
      ((-Real.sin (Real.sqrt q) * (1 / (2 * Real.sqrt q)) * Real.sin (Real.sqrt q) -
        Real.cos (Real.sqrt q) * (Real.cos (Real.sqrt q) * (1 / (2 * Real.sqrt q)))) /
       Real.sin (Real.sqrt q) ^ 2) q :=
    hcot_eq ▸ hcot0
  have hmul := hsq.mul hcot
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have htrig : Real.cos (Real.sqrt q) ^ 2 = 1 - Real.sin (Real.sqrt q) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (Real.sqrt q)]
  have hval : 1 / (2 * Real.sqrt q) * Real.cot (Real.sqrt q) +
      Real.sqrt q * ((-Real.sin (Real.sqrt q) * (1 / (2 * Real.sqrt q)) * Real.sin (Real.sqrt q) -
        Real.cos (Real.sqrt q) * (Real.cos (Real.sqrt q) * (1 / (2 * Real.sqrt q)))) /
       Real.sin (Real.sqrt q) ^ 2) =
      -(su2Chi q * su2B q + 1) / 2 := by
    have hsq_eq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    have hcube_eq : Real.sqrt q ^ 3 = Real.sqrt q * q := by
      calc Real.sqrt q ^ 3 = Real.sqrt q * Real.sqrt q ^ 2 := by ring
        _ = Real.sqrt q * q := by rw [hsq_eq]
    simp only [su2Chi, su2B, Real.cot_eq_cos_div_sin]
    field_simp [hq.ne', hsqrt_ne, hsin]
    ring_nf
    rw [htrig, hcube_eq, hsq_eq]
    ring
  rwa [hval] at hmul

/-- Differential identity `2 ∂_q b(q) + χ(q) b(q) + 1 = 0` for `0 < q` and `sin(√q) ≠ 0`
(Eq. `\eqref{consirel}`, line 1241). -/
theorem su2_consirel {q : ℝ} (hq : 0 < q) (hsin : Real.sin (Real.sqrt q) ≠ 0) :
    2 * deriv su2B q + su2Chi q * su2B q + 1 = 0 := by
  rw [(hasDerivAt_su2B hq hsin).deriv]
  ring

private lemma hasDerivAt_su2Chi {q : ℝ} (hq : 0 < q) (hsin : Real.sin (Real.sqrt q) ≠ 0) :
    HasDerivAt su2Chi (-(su2Chi q * su2B q + 1 + 2 * su2Chi q) / (2 * q)) q := by
  have hb := (hasDerivAt_su2B hq hsin).sub_const (1 : ℝ)
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 q := hasDerivAt_id q
  have hdiv : HasDerivAt (fun x ↦ (su2B x - 1) / x)
      ((-(su2Chi q * su2B q + 1) / 2 * q - (su2B q - 1) * 1) / q ^ 2) q :=
    hb.div hid hq.ne'
  have hval : (-(su2Chi q * su2B q + 1) / 2 * q - (su2B q - 1) * 1) / q ^ 2 =
      -(su2Chi q * su2B q + 1 + 2 * su2Chi q) / (2 * q) := by
    rw [su2B_eq_one_add_mul_su2Chi hq.ne']
    field_simp [hq.ne']
    ring
  rwa [hval] at hdiv

/-! ### Section 3b: `su(2)` matrix `γ^k_a(p)` and first master equation -/

/-- The `3 × 3` `su(2)` deformation matrix
`γ^k_a(p) = b(α^2 |p|^2) δ^k_a - α^2 χ(α^2 |p|^2) p_a p_k - α ε^{akl} p_l`
(Eq. `\eqref{gammasu2a}`). -/
noncomputable def su2Gamma (α : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k a ↦
    (if k = a then su2B (α ^ 2 * spatialNormSq p) else 0) -
    α ^ 2 * su2Chi (α ^ 2 * spatialNormSq p) * p a * p k -
    α * ∑ l : Fin 3, leviCivita3 a k l * p l

theorem su2Gamma_apply (α : ℝ) (p : Fin 3 → ℝ) (k a : Fin 3) :
    su2Gamma α p k a =
      (if k = a then su2B (α ^ 2 * spatialNormSq p) else 0) -
      α ^ 2 * su2Chi (α ^ 2 * spatialNormSq p) * p a * p k -
      α * ∑ l : Fin 3, leviCivita3 a k l * p l := rfl

private lemma hasFDerivAt_spatialNormSq (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ ↦ spatialNormSq q)
      (∑ i : Fin 3, (2 * p i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) p := by
  have heq : (fun q : Fin 3 → ℝ ↦ spatialNormSq q) =
      ∑ i : Fin 3, fun q : Fin 3 → ℝ ↦ q i ^ 2 := by
    ext q
    simp [spatialNormSq]
  rw [heq]
  refine HasFDerivAt.sum fun i _ ↦ ?_
  have hproj : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) p := by
    have hfn : (fun q : Fin 3 → ℝ ↦ q i) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) := rfl
    rw [hfn]
    exact ContinuousLinearMap.hasFDerivAt _
  simpa [sq, two_mul, add_smul] using hproj.fun_mul hproj

private lemma partialCoord_comp_radial {g : ℝ → ℝ} {g' : ℝ} {α : ℝ} {p : Fin 3 → ℝ}
    (hg : HasDerivAt g g' (α ^ 2 * spatialNormSq p)) (c : Fin 3) :
    partialCoord c (fun q ↦ g (α ^ 2 * spatialNormSq q)) p =
      2 * α ^ 2 * p c * g' := by
  have hr : HasFDerivAt (fun q : Fin 3 → ℝ ↦ α ^ 2 * spatialNormSq q)
      (α ^ 2 • ∑ i : Fin 3, (2 * p i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) p :=
    (hasFDerivAt_spatialNormSq p).const_mul (α ^ 2)
  have hcomp : HasFDerivAt (fun q : Fin 3 → ℝ ↦ g (α ^ 2 * spatialNormSq q))
      (g' • (α ^ 2 • ∑ i : Fin 3, (2 * p i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)) p := by
    simpa [Function.comp_def] using hg.comp_hasFDerivAt p hr
  rw [partialCoord_def, hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases c <;> simp <;> ring

private lemma hasFDerivAt_su2Gamma_entry {α : ℝ} {p : Fin 3 → ℝ}
    (hr : 0 < α ^ 2 * spatialNormSq p)
    (hsin : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) ≠ 0) (l a : Fin 3) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ su2Gamma α q l a) p := by
  have hrad : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ α ^ 2 * spatialNormSq q) p :=
    (hasFDerivAt_spatialNormSq p).differentiableAt.const_mul (α ^ 2)
  have hb : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ su2B (α ^ 2 * spatialNormSq q)) p := by
    simpa [Function.comp_def] using (hasDerivAt_su2B hr hsin).differentiableAt.comp p hrad
  have hchi : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ su2Chi (α ^ 2 * spatialNormSq q)) p := by
    simpa [Function.comp_def] using (hasDerivAt_su2Chi hr hsin).differentiableAt.comp p hrad
  have hp : ∀ i : Fin 3, DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q i) p := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt
  have h1 : DifferentiableAt ℝ
      (fun q : Fin 3 → ℝ ↦ if l = a then su2B (α ^ 2 * spatialNormSq q) else 0) p := by
    by_cases hla : l = a
    · simp [hla, hb]
    · simp [hla, differentiableAt_const]
  have h2 : DifferentiableAt ℝ
      (fun q : Fin 3 → ℝ ↦ α ^ 2 * su2Chi (α ^ 2 * spatialNormSq q) * q a * q l) p :=
    (((hchi.const_mul (α ^ 2)).mul (hp a)).mul (hp l))
  have h3 : DifferentiableAt ℝ
      (fun q : Fin 3 → ℝ ↦ α * ∑ m : Fin 3, leviCivita3 a l m * q m) p :=
    (DifferentiableAt.fun_sum fun m _ ↦ (hp m).const_mul _).const_mul α
  exact (h1.sub h2).sub h3

private lemma partialCoord_su2Gamma {α : ℝ} {p : Fin 3 → ℝ}
    (hr : 0 < α ^ 2 * spatialNormSq p)
    (hsin : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) ≠ 0) (c l a : Fin 3) :
    partialCoord c (fun q ↦ su2Gamma α q l a) p =
      (if l = a then
        2 * α ^ 2 * p c * (-(su2Chi (α ^ 2 * spatialNormSq p) *
          su2B (α ^ 2 * spatialNormSq p) + 1) / 2)
      else 0) -
      (2 * α ^ 4 * p c * (-(su2Chi (α ^ 2 * spatialNormSq p) *
          su2B (α ^ 2 * spatialNormSq p) + 1 +
          2 * su2Chi (α ^ 2 * spatialNormSq p)) / (2 * (α ^ 2 * spatialNormSq p))) *
        p a * p l +
       α ^ 2 * su2Chi (α ^ 2 * spatialNormSq p) * (if a = c then 1 else 0) * p l +
       α ^ 2 * su2Chi (α ^ 2 * spatialNormSq p) * p a * (if l = c then 1 else 0)) -
      α * ∑ m : Fin 3, leviCivita3 a l m * (if m = c then 1 else 0) := by
  have hrad : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ α ^ 2 * spatialNormSq q) p :=
    (hasFDerivAt_spatialNormSq p).differentiableAt.const_mul (α ^ 2)
  have hb : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ su2B (α ^ 2 * spatialNormSq q)) p := by
    simpa [Function.comp_def] using (hasDerivAt_su2B hr hsin).differentiableAt.comp p hrad
  have hchi : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ su2Chi (α ^ 2 * spatialNormSq q)) p := by
    simpa [Function.comp_def] using (hasDerivAt_su2Chi hr hsin).differentiableAt.comp p hrad
  have hp : ∀ i : Fin 3, DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q i) p := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt
  have h1d : DifferentiableAt ℝ
      (fun q : Fin 3 → ℝ ↦ if l = a then su2B (α ^ 2 * spatialNormSq q) else 0) p := by
    by_cases hla : l = a <;> simp [hla, hb, differentiableAt_const]
  have h2d : DifferentiableAt ℝ
      (fun q : Fin 3 → ℝ ↦ α ^ 2 * su2Chi (α ^ 2 * spatialNormSq q) * q a * q l) p :=
    ((hchi.const_mul (α ^ 2)).mul (hp a)).mul (hp l)
  have h3d : DifferentiableAt ℝ
      (fun q : Fin 3 → ℝ ↦ α * ∑ m : Fin 3, leviCivita3 a l m * q m) p :=
    (DifferentiableAt.fun_sum fun m _ ↦ (hp m).const_mul _).const_mul α
  have h1 : partialCoord c
      (fun q : Fin 3 → ℝ ↦ if l = a then su2B (α ^ 2 * spatialNormSq q) else 0) p =
      if l = a then
        2 * α ^ 2 * p c * (-(su2Chi (α ^ 2 * spatialNormSq p) *
          su2B (α ^ 2 * spatialNormSq p) + 1) / 2)
      else 0 := by
    by_cases hla : l = a
    · simp only [hla, ↓reduceIte]
      exact partialCoord_comp_radial (hasDerivAt_su2B hr hsin) c
    · simp [hla]
  have h2 : partialCoord c
      (fun q : Fin 3 → ℝ ↦ α ^ 2 * su2Chi (α ^ 2 * spatialNormSq q) * q a * q l) p =
      2 * α ^ 4 * p c * (-(su2Chi (α ^ 2 * spatialNormSq p) *
          su2B (α ^ 2 * spatialNormSq p) + 1 +
          2 * su2Chi (α ^ 2 * spatialNormSq p)) / (2 * (α ^ 2 * spatialNormSq p))) *
        p a * p l +
      α ^ 2 * su2Chi (α ^ 2 * spatialNormSq p) * (if a = c then 1 else 0) * p l +
      α ^ 2 * su2Chi (α ^ 2 * spatialNormSq p) * p a * (if l = c then 1 else 0) := by
    let g1 : (Fin 3 → ℝ) → ℝ := fun q ↦ α ^ 2 * su2Chi (α ^ 2 * spatialNormSq q)
    let g2 : (Fin 3 → ℝ) → ℝ := fun q ↦ q a
    let g3 : (Fin 3 → ℝ) → ℝ := fun q ↦ q l
    have hg1 : DifferentiableAt ℝ g1 p := hchi.const_mul (α ^ 2)
    have hg2 : DifferentiableAt ℝ g2 p := hp a
    have hg3 : DifferentiableAt ℝ g3 p := hp l
    have hg12 : DifferentiableAt ℝ (fun q ↦ g1 q * g2 q) p := hg1.mul hg2
    have heq2 : (fun q : Fin 3 → ℝ ↦ α ^ 2 * su2Chi (α ^ 2 * spatialNormSq q) * q a * q l) =
        fun q ↦ (g1 q * g2 q) * g3 q := rfl
    rw [heq2, partialCoord_mul c hg12 hg3, partialCoord_mul c hg1 hg2]
    simp only [g1, g2, g3, partialCoord_smul c (α ^ 2) hchi,
      partialCoord_comp_radial (hasDerivAt_su2Chi hr hsin) c,
      partialCoord_proj]
    ring
  have h3 : partialCoord c
      (fun q : Fin 3 → ℝ ↦ α * ∑ m : Fin 3, leviCivita3 a l m * q m) p =
      α * ∑ m : Fin 3, leviCivita3 a l m * (if m = c then 1 else 0) := by
    have hsm : ∀ m : Fin 3,
        partialCoord c (fun q : Fin 3 → ℝ ↦ leviCivita3 a l m * q m) p =
          leviCivita3 a l m * (if m = c then 1 else 0) := fun m ↦ by
      rw [partialCoord_smul c _ (hp m), partialCoord_proj]
    rw [partialCoord_smul c α (DifferentiableAt.fun_sum fun m _ ↦ (hp m).const_mul _)]
    congr 1
    simp only [partialCoord_def, fderiv_fun_sum (fun m _ ↦ (hp m).const_mul _),
      sum_apply] at hsm ⊢
    exact Finset.sum_congr rfl fun m _ ↦ hsm m
  have heq : (fun q ↦ su2Gamma α q l a) =
      fun q ↦ ((if l = a then su2B (α ^ 2 * spatialNormSq q) else 0) -
        α ^ 2 * su2Chi (α ^ 2 * spatialNormSq q) * q a * q l) -
        α * ∑ m : Fin 3, leviCivita3 a l m * q m := rfl
  rw [heq, partialCoord_sub c (h1d.fun_sub h2d) h3d, partialCoord_sub c h1d h2d, h1, h2, h3]

/-- `su2Gamma α` satisfies the first master equation `\eqref{firstmaster}` with
`su2StructureConstants α` on the regular region `α ≠ 0`, `p ≠ 0`, `sin(√(α^2 |p|^2)) ≠ 0`. -/
theorem su2Gamma_firstMasterEq {α : ℝ} (hα : α ≠ 0) {p : Fin 3 → ℝ} (hp : p ≠ 0)
    (hsin : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) ≠ 0) (k l a : Fin 3) :
    (∑ c : Fin 3,
      (su2Gamma α p k c * partialCoord c (fun q ↦ su2Gamma α q l a) p -
       su2Gamma α p l c * partialCoord c (fun q ↦ su2Gamma α q k a) p)) -
    (∑ c : Fin 3, su2Gamma α p c a * (su2StructureConstants α).c k l c) = 0 := by
  have hp_sq_pos : 0 < spatialNormSq p :=
    lt_of_le_of_ne (spatialNormSq_nonneg p) (Ne.symm (mt (spatialNormSq_eq_zero_iff p).mp hp))
  have hr : 0 < α ^ 2 * spatialNormSq p := mul_pos (sq_pos_of_ne_zero hα) hp_sq_pos
  have hb_rel := su2B_eq_one_add_mul_su2Chi hr.ne'
  simp only [partialCoord_su2Gamma hr hsin]
  simp only [Fin.sum_univ_three, su2Gamma_apply, su2StructureConstants_c, hb_rel]
  generalize su2Chi (α ^ 2 * spatialNormSq p) = chi
  have hr_eq : α ^ 2 * spatialNormSq p = α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    simp [spatialNormSq, Fin.sum_univ_three]
  rw [hr_eq] at hr ⊢
  have hr_ne : α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ≠ 0 := hr.ne'
  fin_cases k <;> fin_cases l <;> fin_cases a <;>
    simp [leviCivita3_apply] <;> field_simp [hr_ne] <;> ring

/-! ### Section 3b & Appendix A: Gauge-invariant momenta `π̄(p, A)` and `π(p, A)` -/

/-- Intermediate `su(2)` gauge-invariant momentum `π̄(p, A)` (Eqs. `\eqref{tildepi1}` and
`\eqref{pi1}`, lines 962–964 and 1254–1256). -/
noncomputable def su2PiBar (α : ℝ) (p A : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r := α ^ 2 * spatialNormSq p
  let q := α ^ 2 * spatialNormSq A
  ((Real.sin (Real.sqrt r) / Real.sqrt r) * Real.cos (Real.sqrt q)) • p -
  ((Real.sin (Real.sqrt q) / Real.sqrt q) * Real.cos (Real.sqrt r)) • A +
  (α * (Real.sin (Real.sqrt q) / Real.sqrt q) * (Real.sin (Real.sqrt r) / Real.sqrt r)) •
    crossProduct A p

/-- Normalized `su(2)` gauge-invariant momentum `π(p, A)` satisfying `π(p, 0) = p`
(Eqs. `\eqref{tildepi}` and `\eqref{pi}`). -/
noncomputable def su2Pi (α : ℝ) (p A : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let pbar := su2PiBar α p A
  let u := α ^ 2 * spatialNormSq pbar
  (Real.arcsin (Real.sqrt u) / Real.sqrt u) • pbar

/-- Change of variables `k(p) = (sin(√(α^2 |p|^2)) / √(α^2 |p|^2)) p` (Eq. (3.21)). -/
noncomputable def su2KVar (α : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) /
    Real.sqrt (α ^ 2 * spatialNormSq p)) • p

/-- Transformed `su(2)` matrix `γ̃^i_j(k) = √(1 - α^2 |k|^2) δ^i_j - α ε^{jim} k_m`
(Eq. (3.22)). -/
noncomputable def su2GammaTilde (α : ℝ) (k : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then Real.sqrt (1 - α ^ 2 * spatialNormSq k) else 0) -
    α * ∑ m : Fin 3, leviCivita3 j i m * k m

/-- Gauge-invariant momentum `π̃(k, A)` in the `k` coordinates corresponding to Eq. (3.19)
under Eq. (3.21) (`+ α A × k`; note Eq. (3.23) prints `+ α k × A`). -/
noncomputable def su2PiTilde (α : ℝ) (k A : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Real.sqrt (1 - α ^ 2 * spatialNormSq A) • k -
  Real.sqrt (1 - α ^ 2 * spatialNormSq k) • A +
  α • crossProduct A k

theorem su2PiBar_eq_su2PiTilde (α : ℝ) (p A : Fin 3 → ℝ) :
    su2PiBar α p A =
      Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A)) • su2KVar α p -
      Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) • su2KVar α A +
      α • crossProduct (su2KVar α A) (su2KVar α p) := by
  ext j
  simp only [su2PiBar, su2KVar, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    crossProduct, LinearMap.mk₂_apply]
  fin_cases j <;> simp <;> ring

private lemma su2_bilinear_gauge_cancel (α u0 v0 : ℝ) (u v : Fin 3 → ℝ) (k j : Fin 3) :
    let dA_v0 : ℝ := -α ^ 2 * v k
    let dA_v : Fin 3 → ℝ := fun b ↦
      (if k = b then v0 else 0) - α * ∑ m : Fin 3, leviCivita3 b k m * v m
    let dp_u0 : ℝ := -α ^ 2 * u k
    let dp_u : Fin 3 → ℝ := fun b ↦
      (if k = b then u0 else 0) - α * ∑ m : Fin 3, leviCivita3 b k m * u m
    (dA_v0 * u j - u0 * dA_v j + α * crossProduct dA_v u j) +
    (v0 * dp_u j - dp_u0 * v j + α * crossProduct v dp_u j) = 0 := by
  dsimp only
  simp only [Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply]
  fin_cases k <;> fin_cases j <;> simp [leviCivita3_apply] <;> ring

private lemma hasDerivAt_cosSqrt {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun x ↦ Real.cos (Real.sqrt x))
      (-Real.sin (Real.sqrt q) / (2 * Real.sqrt q)) q := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt q)) q := Real.hasDerivAt_sqrt hq.ne'
  have hcos := (Real.hasDerivAt_cos (Real.sqrt q)).comp q hsq
  have hval : -Real.sin (Real.sqrt q) * (1 / (2 * Real.sqrt q)) =
      -Real.sin (Real.sqrt q) / (2 * Real.sqrt q) := by ring
  rwa [hval] at hcos

private lemma hasDerivAt_sincSqrt {q : ℝ} (hq : 0 < q) (hsin : Real.sin (Real.sqrt q) ≠ 0) :
    HasDerivAt (fun x ↦ Real.sin (Real.sqrt x) / Real.sqrt x)
      ((Real.sin (Real.sqrt q) / Real.sqrt q) * (su2Chi q / 2)) q := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt q)) q := Real.hasDerivAt_sqrt hq.ne'
  have hsin_d := (Real.hasDerivAt_sin (Real.sqrt q)).comp q hsq
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hdiv := hsin_d.div hsq hsqrt_ne
  have hsq_eq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hval : (Real.cos (Real.sqrt q) * (1 / (2 * Real.sqrt q)) * Real.sqrt q -
      Real.sin (Real.sqrt q) * (1 / (2 * Real.sqrt q))) / Real.sqrt q ^ 2 =
      (Real.sin (Real.sqrt q) / Real.sqrt q) * (su2Chi q / 2) := by
    simp only [su2Chi, Real.cot_eq_cos_div_sin]
    field_simp [hq.ne', hsqrt_ne, hsin]
    rw [hsq_eq]
    ring
  simp only [Function.comp_def, Pi.div_def] at hdiv
  rwa [hval] at hdiv

private lemma partialCoord_crossProduct_right (u : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → Fin 3 → ℝ)
    {x : Fin 3 → ℝ} (hv : ∀ m : Fin 3, DifferentiableAt ℝ (fun q ↦ v q m) x)
    (a j : Fin 3) :
    partialCoord a (fun q ↦ crossProduct u (v q) j) x =
      crossProduct u (fun m ↦ partialCoord a (fun q ↦ v q m) x) j := by
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, crossProduct_zero, crossProduct_one,
      crossProduct_two]
  · rw [partialCoord_sub a ((hv 2).const_mul _) ((hv 1).const_mul _),
      partialCoord_smul a _ (hv 2), partialCoord_smul a _ (hv 1)]
  · rw [partialCoord_sub a ((hv 0).const_mul _) ((hv 2).const_mul _),
      partialCoord_smul a _ (hv 0), partialCoord_smul a _ (hv 2)]
  · rw [partialCoord_sub a ((hv 1).const_mul _) ((hv 0).const_mul _),
      partialCoord_smul a _ (hv 1), partialCoord_smul a _ (hv 0)]

private lemma partialCoord_crossProduct_left (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (v : Fin 3 → ℝ)
    {x : Fin 3 → ℝ} (hu : ∀ m : Fin 3, DifferentiableAt ℝ (fun q ↦ u q m) x)
    (a j : Fin 3) :
    partialCoord a (fun q ↦ crossProduct (u q) v j) x =
      crossProduct (fun m ↦ partialCoord a (fun q ↦ u q m) x) v j := by
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, crossProduct_zero, crossProduct_one,
      crossProduct_two]
  · rw [partialCoord_sub a ((hu 1).fun_mul (differentiableAt_const _))
        ((hu 2).fun_mul (differentiableAt_const _)),
      partialCoord_mul a (hu 1) (differentiableAt_const _),
      partialCoord_mul a (hu 2) (differentiableAt_const _),
      partialCoord_const, partialCoord_const]
    ring
  · rw [partialCoord_sub a ((hu 2).fun_mul (differentiableAt_const _))
        ((hu 0).fun_mul (differentiableAt_const _)),
      partialCoord_mul a (hu 2) (differentiableAt_const _),
      partialCoord_mul a (hu 0) (differentiableAt_const _),
      partialCoord_const, partialCoord_const]
    ring
  · rw [partialCoord_sub a ((hu 0).fun_mul (differentiableAt_const _))
        ((hu 1).fun_mul (differentiableAt_const _)),
      partialCoord_mul a (hu 0) (differentiableAt_const _),
      partialCoord_mul a (hu 1) (differentiableAt_const _),
      partialCoord_const, partialCoord_const]
    ring

private lemma su2Gamma_deriv_cosSqrt {α : ℝ} (hα : α ≠ 0) {p : Fin 3 → ℝ} (hp : p ≠ 0)
    (k : Fin 3) :
    (∑ a : Fin 3, su2Gamma α p k a *
      partialCoord a (fun q ↦ Real.cos (Real.sqrt (α ^ 2 * spatialNormSq q))) p) =
      -α ^ 2 * su2KVar α p k := by
  have hp_sq_pos : 0 < spatialNormSq p :=
    lt_of_le_of_ne (spatialNormSq_nonneg p) (Ne.symm (mt (spatialNormSq_eq_zero_iff p).mp hp))
  have hr : 0 < α ^ 2 * spatialNormSq p := mul_pos (sq_pos_of_ne_zero hα) hp_sq_pos
  have hsqrt_ne : Real.sqrt (α ^ 2 * spatialNormSq p) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hb_rel := su2B_eq_one_add_mul_su2Chi hr.ne'
  simp only [partialCoord_comp_radial (hasDerivAt_cosSqrt hr)]
  simp only [Fin.sum_univ_three, su2Gamma_apply, su2KVar, Pi.smul_apply, smul_eq_mul, hb_rel]
  have hr_eq : α ^ 2 * spatialNormSq p = α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    simp [spatialNormSq, Fin.sum_univ_three]
  rw [hr_eq] at hsqrt_ne ⊢
  fin_cases k <;> simp [leviCivita3_apply] <;> field_simp [hsqrt_ne] <;> ring

private lemma su2Gamma_deriv_su2KVar {α : ℝ} (hα : α ≠ 0) {p : Fin 3 → ℝ} (hp : p ≠ 0)
    (hsin : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) ≠ 0) (k b : Fin 3) :
    (∑ a : Fin 3, su2Gamma α p k a * partialCoord a (fun q ↦ su2KVar α q b) p) =
      (if k = b then Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) else 0) -
      α * ∑ m : Fin 3, leviCivita3 b k m * su2KVar α p m := by
  have hp_sq_pos : 0 < spatialNormSq p :=
    lt_of_le_of_ne (spatialNormSq_nonneg p) (Ne.symm (mt (spatialNormSq_eq_zero_iff p).mp hp))
  have hr : 0 < α ^ 2 * spatialNormSq p := mul_pos (sq_pos_of_ne_zero hα) hp_sq_pos
  have hsqrt_ne : Real.sqrt (α ^ 2 * spatialNormSq p) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hb_rel := su2B_eq_one_add_mul_su2Chi hr.ne'
  have hrad : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ α ^ 2 * spatialNormSq q) p :=
    (hasFDerivAt_spatialNormSq p).differentiableAt.const_mul (α ^ 2)
  have hsinc_d : DifferentiableAt ℝ
      (fun q : Fin 3 → ℝ ↦ Real.sin (Real.sqrt (α ^ 2 * spatialNormSq q)) /
        Real.sqrt (α ^ 2 * spatialNormSq q)) p := by
    simpa [Function.comp_def] using (hasDerivAt_sincSqrt hr hsin).differentiableAt.comp p hrad
  have hpb_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q b) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).differentiableAt
  have hpart : ∀ a : Fin 3, partialCoord a (fun q ↦ su2KVar α q b) p =
      (2 * α ^ 2 * p a * ((Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) /
        Real.sqrt (α ^ 2 * spatialNormSq p)) *
        (su2Chi (α ^ 2 * spatialNormSq p) / 2))) * p b +
      (Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) /
        Real.sqrt (α ^ 2 * spatialNormSq p)) * (if b = a then 1 else 0) := by
    intro a
    have heq : (fun q ↦ su2KVar α q b) =
        fun q ↦ (Real.sin (Real.sqrt (α ^ 2 * spatialNormSq q)) /
          Real.sqrt (α ^ 2 * spatialNormSq q)) * q b := rfl
    rw [heq, partialCoord_mul a hsinc_d hpb_d,
      partialCoord_comp_radial (hasDerivAt_sincSqrt hr hsin) a, partialCoord_proj]
  simp only [hpart]
  simp only [Fin.sum_univ_three, su2Gamma_apply, su2KVar, Pi.smul_apply, smul_eq_mul, hb_rel]
  have hcot : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) *
      Real.cot (Real.sqrt (α ^ 2 * spatialNormSq p)) =
      Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) := by
    rw [Real.cot_eq_cos_div_sin, mul_div_cancel₀ _ hsin]
  have hchi_sin : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) *
      su2Chi (α ^ 2 * spatialNormSq p) =
      (Real.sqrt (α ^ 2 * spatialNormSq p) * Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) -
        Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p))) / (α ^ 2 * spatialNormSq p) := by
    simp only [su2Chi]
    have h1 : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) *
        ((Real.sqrt (α ^ 2 * spatialNormSq p) *
          Real.cot (Real.sqrt (α ^ 2 * spatialNormSq p)) - 1) / (α ^ 2 * spatialNormSq p)) =
        (Real.sqrt (α ^ 2 * spatialNormSq p) *
          (Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) *
            Real.cot (Real.sqrt (α ^ 2 * spatialNormSq p))) -
          Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p))) / (α ^ 2 * spatialNormSq p) := by ring
    rw [h1, hcot]
  have hr_eq : α ^ 2 * spatialNormSq p = α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    simp [spatialNormSq, Fin.sum_univ_three]
  generalize su2Chi (α ^ 2 * spatialNormSq p) = chi at hchi_sin ⊢
  rw [hr_eq] at hr hsqrt_ne hchi_sin ⊢
  have hr_ne : α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ≠ 0 := hr.ne'
  have hchi_mul : Real.sin (Real.sqrt (α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))) * chi *
      (α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) =
      Real.sqrt (α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) *
        Real.cos (Real.sqrt (α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))) -
      Real.sin (Real.sqrt (α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))) := by
    rw [hchi_sin, div_mul_cancel₀ _ hr_ne]
  fin_cases k <;> fin_cases b <;> simp [leviCivita3_apply] <;> field_simp [hr_ne, hsqrt_ne] <;>
    nlinarith [hchi_mul]

/-- `su2PiBar` satisfies the gauge-invariance PDE `\eqref{mepi1}` on the regular region where
`α ≠ 0`, `p ≠ 0`, `A ≠ 0`, `sin(√(α^2 |p|^2)) ≠ 0`, and `sin(√(α^2 |A|^2)) ≠ 0`. -/
theorem su2PiBar_gauge_pde {α : ℝ} (hα : α ≠ 0) {p A : Fin 3 → ℝ} (hp : p ≠ 0) (hA : A ≠ 0)
    (hsinp : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) ≠ 0)
    (hsinA : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq A)) ≠ 0) (k j : Fin 3) :
    (∑ a : Fin 3, su2Gamma α A k a * partialCoord a (fun B ↦ su2PiBar α p B j) A) +
    (∑ a : Fin 3, su2Gamma α p k a * partialCoord a (fun q ↦ su2PiBar α q A j) p) = 0 := by
  have hp_sq_pos : 0 < spatialNormSq p :=
    lt_of_le_of_ne (spatialNormSq_nonneg p) (Ne.symm (mt (spatialNormSq_eq_zero_iff p).mp hp))
  have hA_sq_pos : 0 < spatialNormSq A :=
    lt_of_le_of_ne (spatialNormSq_nonneg A) (Ne.symm (mt (spatialNormSq_eq_zero_iff A).mp hA))
  have hr : 0 < α ^ 2 * spatialNormSq p := mul_pos (sq_pos_of_ne_zero hα) hp_sq_pos
  have hq : 0 < α ^ 2 * spatialNormSq A := mul_pos (sq_pos_of_ne_zero hα) hA_sq_pos
  have hcos_d : ∀ x : Fin 3 → ℝ, 0 < α ^ 2 * spatialNormSq x →
      DifferentiableAt ℝ
        (fun y : Fin 3 → ℝ ↦ Real.cos (Real.sqrt (α ^ 2 * spatialNormSq y))) x := by
    intro x hx
    simpa [Function.comp_def] using (hasDerivAt_cosSqrt hx).differentiableAt.comp x
      ((hasFDerivAt_spatialNormSq x).differentiableAt.const_mul (α ^ 2))
  have hk_d : ∀ x : Fin 3 → ℝ, 0 < α ^ 2 * spatialNormSq x →
      Real.sin (Real.sqrt (α ^ 2 * spatialNormSq x)) ≠ 0 → ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ su2KVar α y i) x := by
    intro x hx hsx i
    have h1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦
        Real.sin (Real.sqrt (α ^ 2 * spatialNormSq y)) /
          Real.sqrt (α ^ 2 * spatialNormSq y)) x := by
      simpa [Function.comp_def] using (hasDerivAt_sincSqrt hx hsx).differentiableAt.comp x
        ((hasFDerivAt_spatialNormSq x).differentiableAt.const_mul (α ^ 2))
    have h2 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt
    exact h1.mul h2
  have hpartA : ∀ a : Fin 3, partialCoord a (fun B ↦ su2PiBar α p B j) A =
      partialCoord a (fun B ↦ Real.cos (Real.sqrt (α ^ 2 * spatialNormSq B))) A * su2KVar α p j -
      Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) *
        partialCoord a (fun B ↦ su2KVar α B j) A +
      α * crossProduct (fun b ↦ partialCoord a (fun B ↦ su2KVar α B b) A) (su2KVar α p) j := by
    intro a
    have heq : (fun B ↦ su2PiBar α p B j) =
        fun B ↦ (Real.cos (Real.sqrt (α ^ 2 * spatialNormSq B)) * su2KVar α p j -
          Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) * su2KVar α B j) +
          α * crossProduct (su2KVar α B) (su2KVar α p) j := by
      ext B
      rw [su2PiBar_eq_su2PiTilde]
      simp
    have hd1 : DifferentiableAt ℝ
        (fun B ↦ Real.cos (Real.sqrt (α ^ 2 * spatialNormSq B)) * su2KVar α p j) A :=
      (hcos_d A hq).mul (differentiableAt_const _)
    have hd2 : DifferentiableAt ℝ
        (fun B ↦ Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) * su2KVar α B j) A :=
      (differentiableAt_const _).mul (hk_d A hq hsinA j)
    have hcross_d0 : DifferentiableAt ℝ
        (fun B ↦ crossProduct (su2KVar α B) (su2KVar α p) j) A := by
      fin_cases j <;> simp only [crossProduct, LinearMap.mk₂_apply] <;>
        exact ((hk_d A hq hsinA _).mul (differentiableAt_const _)).sub
          ((hk_d A hq hsinA _).mul (differentiableAt_const _))
    have hcross_d : DifferentiableAt ℝ
        (fun B ↦ α * crossProduct (su2KVar α B) (su2KVar α p) j) A :=
      hcross_d0.const_mul α
    rw [heq, partialCoord_add a (hd1.fun_sub hd2) hcross_d, partialCoord_sub a hd1 hd2,
      partialCoord_mul a (hcos_d A hq) (differentiableAt_const _),
      partialCoord_mul a (differentiableAt_const _) (hk_d A hq hsinA j),
      partialCoord_const, partialCoord_const, partialCoord_smul a α hcross_d0,
      partialCoord_crossProduct_left (fun B ↦ su2KVar α B) (su2KVar α p) (hk_d A hq hsinA) a j]
    ring
  have hpartp : ∀ a : Fin 3, partialCoord a (fun q ↦ su2PiBar α q A j) p =
      Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A)) *
        partialCoord a (fun q ↦ su2KVar α q j) p -
      partialCoord a (fun q ↦ Real.cos (Real.sqrt (α ^ 2 * spatialNormSq q))) p * su2KVar α A j +
      α * crossProduct (su2KVar α A) (fun b ↦ partialCoord a (fun q ↦ su2KVar α q b) p) j := by
    intro a
    have heq : (fun q ↦ su2PiBar α q A j) =
        fun q ↦ (Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A)) * su2KVar α q j -
          Real.cos (Real.sqrt (α ^ 2 * spatialNormSq q)) * su2KVar α A j) +
          α * crossProduct (su2KVar α A) (su2KVar α q) j := by
      ext q
      rw [su2PiBar_eq_su2PiTilde]
      simp
    have hd1 : DifferentiableAt ℝ
        (fun q ↦ Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A)) * su2KVar α q j) p :=
      (differentiableAt_const _).mul (hk_d p hr hsinp j)
    have hd2 : DifferentiableAt ℝ
        (fun q ↦ Real.cos (Real.sqrt (α ^ 2 * spatialNormSq q)) * su2KVar α A j) p :=
      (hcos_d p hr).mul (differentiableAt_const _)
    have hcross_d0 : DifferentiableAt ℝ
        (fun q ↦ crossProduct (su2KVar α A) (su2KVar α q) j) p := by
      fin_cases j <;> simp only [crossProduct, LinearMap.mk₂_apply] <;>
        exact ((differentiableAt_const _).mul (hk_d p hr hsinp _)).sub
          ((differentiableAt_const _).mul (hk_d p hr hsinp _))
    have hcross_d : DifferentiableAt ℝ
        (fun q ↦ α * crossProduct (su2KVar α A) (su2KVar α q) j) p :=
      hcross_d0.const_mul α
    rw [heq, partialCoord_add a (hd1.fun_sub hd2) hcross_d, partialCoord_sub a hd1 hd2,
      partialCoord_mul a (differentiableAt_const _) (hk_d p hr hsinp j),
      partialCoord_mul a (hcos_d p hr) (differentiableAt_const _),
      partialCoord_const, partialCoord_const, partialCoord_smul a α hcross_d0,
      partialCoord_crossProduct_right (su2KVar α A) (fun q ↦ su2KVar α q) (hk_d p hr hsinp) a j]
    ring
  have hsumA : (∑ a : Fin 3, su2Gamma α A k a * partialCoord a (fun B ↦ su2PiBar α p B j) A) =
      (-α ^ 2 * su2KVar α A k) * su2KVar α p j -
      Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) *
        ((if k = j then Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A)) else 0) -
          α * ∑ m : Fin 3, leviCivita3 j k m * su2KVar α A m) +
      α * crossProduct (fun b ↦
        (if k = b then Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A)) else 0) -
          α * ∑ m : Fin 3, leviCivita3 b k m * su2KVar α A m) (su2KVar α p) j := by
    have hcA := su2Gamma_deriv_cosSqrt hα hA k
    have hkA := fun b ↦ su2Gamma_deriv_su2KVar hα hA hsinA k b
    simp only [hpartA, Fin.sum_univ_three] at hcA hkA ⊢
    have hkA0 := hkA 0
    have hkA1 := hkA 1
    have hkA2 := hkA 2
    fin_cases j
    · simp only [Fin.zero_eta, crossProduct_zero]
      linear_combination su2KVar α p 0 * hcA +
        (-Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p))) * hkA0 +
        (α * su2KVar α p 2) * hkA1 +
        (-α * su2KVar α p 1) * hkA2
    · simp only [Fin.mk_one, crossProduct_one]
      linear_combination su2KVar α p 1 * hcA +
        (-Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p))) * hkA1 +
        (α * su2KVar α p 0) * hkA2 +
        (-α * su2KVar α p 2) * hkA0
    · simp only [Fin.reduceFinMk, crossProduct_two]
      linear_combination su2KVar α p 2 * hcA +
        (-Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p))) * hkA2 +
        (α * su2KVar α p 1) * hkA0 +
        (-α * su2KVar α p 0) * hkA1
  have hsump : (∑ a : Fin 3, su2Gamma α p k a * partialCoord a (fun q ↦ su2PiBar α q A j) p) =
      Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A)) *
        ((if k = j then Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) else 0) -
          α * ∑ m : Fin 3, leviCivita3 j k m * su2KVar α p m) -
      (-α ^ 2 * su2KVar α p k) * su2KVar α A j +
      α * crossProduct (su2KVar α A) (fun b ↦
        (if k = b then Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) else 0) -
          α * ∑ m : Fin 3, leviCivita3 b k m * su2KVar α p m) j := by
    have hcp := su2Gamma_deriv_cosSqrt hα hp k
    have hkp := fun b ↦ su2Gamma_deriv_su2KVar hα hp hsinp k b
    simp only [hpartp, Fin.sum_univ_three] at hcp hkp ⊢
    have hkp0 := hkp 0
    have hkp1 := hkp 1
    have hkp2 := hkp 2
    fin_cases j
    · simp only [Fin.zero_eta, crossProduct_zero]
      linear_combination (-su2KVar α A 0) * hcp +
        (Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A))) * hkp0 +
        (-α * su2KVar α A 2) * hkp1 +
        (α * su2KVar α A 1) * hkp2
    · simp only [Fin.mk_one, crossProduct_one]
      linear_combination (-su2KVar α A 1) * hcp +
        (Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A))) * hkp1 +
        (-α * su2KVar α A 0) * hkp2 +
        (α * su2KVar α A 2) * hkp0
    · simp only [Fin.reduceFinMk, crossProduct_two]
      linear_combination (-su2KVar α A 2) * hcp +
        (Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A))) * hkp2 +
        (-α * su2KVar α A 1) * hkp0 +
        (α * su2KVar α A 0) * hkp1
  rw [hsumA, hsump]
  exact su2_bilinear_gauge_cancel α
    (Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)))
    (Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A)))
    (su2KVar α p) (su2KVar α A) k j

/-- Normalized `su(2)` momentum `su2Pi` satisfies the gauge-invariance PDE `\eqref{mepi1}`
where `0 < α^2 |π̄|^2 < 1` on the regular region of `su2PiBar` (Eq. `\eqref{pi}`). -/
theorem su2Pi_gauge_pde {α : ℝ} (hα : α ≠ 0) {p A : Fin 3 → ℝ} (hp : p ≠ 0) (hA : A ≠ 0)
    (hsinp : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) ≠ 0)
    (hsinA : Real.sin (Real.sqrt (α ^ 2 * spatialNormSq A)) ≠ 0)
    (hu_pos : 0 < α ^ 2 * spatialNormSq (su2PiBar α p A))
    (hu_lt : α ^ 2 * spatialNormSq (su2PiBar α p A) < 1) (k j : Fin 3) :
    (∑ a : Fin 3, su2Gamma α A k a * partialCoord a (fun B ↦ su2Pi α p B j) A) +
    (∑ a : Fin 3, su2Gamma α p k a * partialCoord a (fun q ↦ su2Pi α q A j) p) = 0 := by
  let phi : ℝ → ℝ := fun u ↦ Real.arcsin (Real.sqrt u) / Real.sqrt u
  have hphi_d : DifferentiableAt ℝ phi (α ^ 2 * spatialNormSq (su2PiBar α p A)) := by
    have hsq := Real.hasDerivAt_sqrt hu_pos.ne'
    have hsqrt_pos : 0 < Real.sqrt (α ^ 2 * spatialNormSq (su2PiBar α p A)) :=
      Real.sqrt_pos.mpr hu_pos
    have hsqrt_lt : Real.sqrt (α ^ 2 * spatialNormSq (su2PiBar α p A)) < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hu_pos.le hu_lt
    have harc := (Real.hasDerivAt_arcsin (by linarith) hsqrt_lt.ne).comp
      (α ^ 2 * spatialNormSq (su2PiBar α p A)) hsq
    exact (harc.div hsq hsqrt_pos.ne').differentiableAt
  have hpbar_dA : ∀ i : Fin 3, DifferentiableAt ℝ (fun B ↦ su2PiBar α p B i) A := by
    intro i
    have hq : 0 < α ^ 2 * spatialNormSq A :=
      mul_pos (sq_pos_of_ne_zero hα)
        (lt_of_le_of_ne (spatialNormSq_nonneg A) (Ne.symm (mt (spatialNormSq_eq_zero_iff A).mp hA)))
    have hcos_d : DifferentiableAt ℝ
        (fun B ↦ Real.cos (Real.sqrt (α ^ 2 * spatialNormSq B))) A := by
      simpa [Function.comp_def] using (hasDerivAt_cosSqrt hq).differentiableAt.comp A
        ((hasFDerivAt_spatialNormSq A).differentiableAt.const_mul (α ^ 2))
    have hk_d : ∀ m : Fin 3, DifferentiableAt ℝ (fun B ↦ su2KVar α B m) A := by
      intro m
      have h1 : DifferentiableAt ℝ (fun B ↦
          Real.sin (Real.sqrt (α ^ 2 * spatialNormSq B)) /
            Real.sqrt (α ^ 2 * spatialNormSq B)) A := by
        simpa [Function.comp_def] using (hasDerivAt_sincSqrt hq hsinA).differentiableAt.comp A
          ((hasFDerivAt_spatialNormSq A).differentiableAt.const_mul (α ^ 2))
      exact h1.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).differentiableAt
    have heq : (fun B ↦ su2PiBar α p B i) =
        fun B ↦ (Real.cos (Real.sqrt (α ^ 2 * spatialNormSq B)) * su2KVar α p i -
          Real.cos (Real.sqrt (α ^ 2 * spatialNormSq p)) * su2KVar α B i) +
          α * crossProduct (su2KVar α B) (su2KVar α p) i := by
      ext B; rw [su2PiBar_eq_su2PiTilde]; simp
    rw [heq]
    fin_cases i <;> simp only [crossProduct, LinearMap.mk₂_apply] <;>
      exact ((hcos_d.mul (differentiableAt_const _)).sub
        ((differentiableAt_const _).mul (hk_d _))).add
        ((((hk_d _).mul (differentiableAt_const _)).sub
          ((hk_d _).mul (differentiableAt_const _))).const_mul α)
  have hpbar_dp : ∀ i : Fin 3, DifferentiableAt ℝ (fun q ↦ su2PiBar α q A i) p := by
    intro i
    have hr : 0 < α ^ 2 * spatialNormSq p :=
      mul_pos (sq_pos_of_ne_zero hα)
        (lt_of_le_of_ne (spatialNormSq_nonneg p) (Ne.symm (mt (spatialNormSq_eq_zero_iff p).mp hp)))
    have hcos_d : DifferentiableAt ℝ
        (fun q ↦ Real.cos (Real.sqrt (α ^ 2 * spatialNormSq q))) p := by
      simpa [Function.comp_def] using (hasDerivAt_cosSqrt hr).differentiableAt.comp p
        ((hasFDerivAt_spatialNormSq p).differentiableAt.const_mul (α ^ 2))
    have hk_d : ∀ m : Fin 3, DifferentiableAt ℝ (fun q ↦ su2KVar α q m) p := by
      intro m
      have h1 : DifferentiableAt ℝ (fun q ↦
          Real.sin (Real.sqrt (α ^ 2 * spatialNormSq q)) /
            Real.sqrt (α ^ 2 * spatialNormSq q)) p := by
        simpa [Function.comp_def] using (hasDerivAt_sincSqrt hr hsinp).differentiableAt.comp p
          ((hasFDerivAt_spatialNormSq p).differentiableAt.const_mul (α ^ 2))
      exact h1.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).differentiableAt
    have heq : (fun q ↦ su2PiBar α q A i) =
        fun q ↦ (Real.cos (Real.sqrt (α ^ 2 * spatialNormSq A)) * su2KVar α q i -
          Real.cos (Real.sqrt (α ^ 2 * spatialNormSq q)) * su2KVar α A i) +
          α * crossProduct (su2KVar α A) (su2KVar α q) i := by
      ext q; rw [su2PiBar_eq_su2PiTilde]; simp
    rw [heq]
    fin_cases i <;> simp only [crossProduct, LinearMap.mk₂_apply] <;>
      exact (((differentiableAt_const _).mul (hk_d _)).sub
        (hcos_d.mul (differentiableAt_const _))).add
        ((((differentiableAt_const _).mul (hk_d _)).sub
          ((differentiableAt_const _).mul (hk_d _))).const_mul α)
  have hnorm_dA : DifferentiableAt ℝ (fun B ↦ α ^ 2 * spatialNormSq (su2PiBar α p B)) A := by
    have heq : (fun B ↦ α ^ 2 * spatialNormSq (su2PiBar α p B)) =
        fun B ↦ α ^ 2 * ∑ i : Fin 3,
          ((fun q ↦ su2PiBar α p q i) * (fun q ↦ su2PiBar α p q i)) B := by
      ext B; simp [spatialNormSq, sq]
    rw [heq]
    exact (DifferentiableAt.fun_sum fun i _ ↦ (hpbar_dA i).mul (hpbar_dA i)).const_mul (α ^ 2)
  have hnorm_dp : DifferentiableAt ℝ (fun q ↦ α ^ 2 * spatialNormSq (su2PiBar α q A)) p := by
    have heq : (fun q ↦ α ^ 2 * spatialNormSq (su2PiBar α q A)) =
        fun q ↦ α ^ 2 * ∑ i : Fin 3,
          ((fun B ↦ su2PiBar α B A i) * (fun B ↦ su2PiBar α B A i)) q := by
      ext q; simp [spatialNormSq, sq]
    rw [heq]
    exact (DifferentiableAt.fun_sum fun i _ ↦ (hpbar_dp i).mul (hpbar_dp i)).const_mul (α ^ 2)
  have hchainA : ∀ a : Fin 3, partialCoord a (fun B ↦ su2Pi α p B j) A =
      deriv phi (α ^ 2 * spatialNormSq (su2PiBar α p A)) *
        partialCoord a (fun B ↦ α ^ 2 * spatialNormSq (su2PiBar α p B)) A *
        su2PiBar α p A j +
      phi (α ^ 2 * spatialNormSq (su2PiBar α p A)) *
        partialCoord a (fun B ↦ su2PiBar α p B j) A := by
    intro a
    have heq : (fun B ↦ su2Pi α p B j) =
        fun B ↦ (phi ∘ fun q ↦ α ^ 2 * spatialNormSq (su2PiBar α p q)) B *
          su2PiBar α p B j := rfl
    rw [heq, partialCoord_mul a (hphi_d.comp A hnorm_dA) (hpbar_dA j)]
    congr 1
    rw [partialCoord_def, fderiv_comp A hphi_d hnorm_dA]
    simp [partialCoord_def, smul_eq_mul, mul_comm]
  have hchainp : ∀ a : Fin 3, partialCoord a (fun q ↦ su2Pi α q A j) p =
      deriv phi (α ^ 2 * spatialNormSq (su2PiBar α p A)) *
        partialCoord a (fun q ↦ α ^ 2 * spatialNormSq (su2PiBar α q A)) p *
        su2PiBar α p A j +
      phi (α ^ 2 * spatialNormSq (su2PiBar α p A)) *
        partialCoord a (fun q ↦ su2PiBar α q A j) p := by
    intro a
    have heq : (fun q ↦ su2Pi α q A j) =
        fun q ↦ (phi ∘ fun B ↦ α ^ 2 * spatialNormSq (su2PiBar α B A)) q *
          su2PiBar α q A j := rfl
    rw [heq, partialCoord_mul a (hphi_d.comp p hnorm_dp) (hpbar_dp j)]
    congr 1
    rw [partialCoord_def, fderiv_comp p hphi_d hnorm_dp]
    simp [partialCoord_def, smul_eq_mul, mul_comm]
  have hnorm_partA : ∀ a : Fin 3,
      partialCoord a (fun B ↦ α ^ 2 * spatialNormSq (su2PiBar α p B)) A =
      2 * α ^ 2 * ∑ i : Fin 3, su2PiBar α p A i * partialCoord a (fun B ↦ su2PiBar α p B i) A := by
    intro a
    have heq : (fun B ↦ α ^ 2 * spatialNormSq (su2PiBar α p B)) =
        fun B ↦ α ^ 2 * ∑ i : Fin 3,
          ((fun q ↦ su2PiBar α p q i) * (fun q ↦ su2PiBar α p q i)) B := by
      ext B; simp [spatialNormSq, sq]
    rw [heq, partialCoord_smul a (α ^ 2)
      (DifferentiableAt.fun_sum fun i _ ↦ (hpbar_dA i).mul (hpbar_dA i))]
    simp only [partialCoord_def,
      fderiv_fun_sum (fun i _ ↦ (hpbar_dA i).mul (hpbar_dA i)), sum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : (fderiv ℝ ((fun q ↦ su2PiBar α p q i) * (fun q ↦ su2PiBar α p q i)) A)
        (Pi.single a 1) =
        partialCoord a (fun B ↦ su2PiBar α p B i) A * su2PiBar α p A i +
          su2PiBar α p A i * partialCoord a (fun B ↦ su2PiBar α p B i) A :=
      partialCoord_mul a (hpbar_dA i) (hpbar_dA i)
    simp only [partialCoord_def] at hm ⊢
    rw [hm]
    ring
  have hnorm_partp : ∀ a : Fin 3,
      partialCoord a (fun q ↦ α ^ 2 * spatialNormSq (su2PiBar α q A)) p =
      2 * α ^ 2 * ∑ i : Fin 3, su2PiBar α p A i * partialCoord a (fun q ↦ su2PiBar α q A i) p := by
    intro a
    have heq : (fun q ↦ α ^ 2 * spatialNormSq (su2PiBar α q A)) =
        fun q ↦ α ^ 2 * ∑ i : Fin 3,
          ((fun B ↦ su2PiBar α B A i) * (fun B ↦ su2PiBar α B A i)) q := by
      ext q; simp [spatialNormSq, sq]
    rw [heq, partialCoord_smul a (α ^ 2)
      (DifferentiableAt.fun_sum fun i _ ↦ (hpbar_dp i).mul (hpbar_dp i))]
    simp only [partialCoord_def,
      fderiv_fun_sum (fun i _ ↦ (hpbar_dp i).mul (hpbar_dp i)), sum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : (fderiv ℝ ((fun B ↦ su2PiBar α B A i) * (fun B ↦ su2PiBar α B A i)) p)
        (Pi.single a 1) =
        partialCoord a (fun q ↦ su2PiBar α q A i) p * su2PiBar α p A i +
          su2PiBar α p A i * partialCoord a (fun q ↦ su2PiBar α q A i) p :=
      partialCoord_mul a (hpbar_dp i) (hpbar_dp i)
    simp only [partialCoord_def] at hm ⊢
    rw [hm]
    ring
  simp only [hchainA, hchainp, hnorm_partA, hnorm_partp]
  have hpde := fun i : Fin 3 ↦ su2PiBar_gauge_pde hα hp hA hsinp hsinA k i
  have hpde0 := hpde 0
  have hpde1 := hpde 1
  have hpde2 := hpde 2
  have hpdej := hpde j
  simp only [Fin.sum_univ_three] at hpde0 hpde1 hpde2 hpdej ⊢
  linear_combination
    (deriv phi (α ^ 2 * spatialNormSq (su2PiBar α p A)) * su2PiBar α p A j *
      (2 * α ^ 2 * su2PiBar α p A 0)) * hpde0 +
    (deriv phi (α ^ 2 * spatialNormSq (su2PiBar α p A)) * su2PiBar α p A j *
      (2 * α ^ 2 * su2PiBar α p A 1)) * hpde1 +
    (deriv phi (α ^ 2 * spatialNormSq (su2PiBar α p A)) * su2PiBar α p A j *
      (2 * α ^ 2 * su2PiBar α p A 2)) * hpde2 +
    phi (α ^ 2 * spatialNormSq (su2PiBar α p A)) * hpdej

/-- Zero-potential identity `π(p, 0) = p` for `0 < α`, `p ≠ 0`, and
`α * √(∑_i p_i^2) < π / 2` (Eq. (A.11), line 1269). -/
theorem su2Pi_zero_potential {α : ℝ} (hα : 0 < α) {p : Fin 3 → ℝ} (hp : p ≠ 0)
    (hbound : α * Real.sqrt (spatialNormSq p) < Real.pi / 2) :
    su2Pi α p 0 = p := by
  have hp_sq_pos : 0 < spatialNormSq p :=
    lt_of_le_of_ne (spatialNormSq_nonneg p) (Ne.symm (mt (spatialNormSq_eq_zero_iff p).mp hp))
  have hr_eq : Real.sqrt (α ^ 2 * spatialNormSq p) = α * Real.sqrt (spatialNormSq p) := by
    rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  have hr_pos : 0 < Real.sqrt (α ^ 2 * spatialNormSq p) := by
    rw [hr_eq]
    exact mul_pos hα (Real.sqrt_pos.mpr hp_sq_pos)
  have hsin_pos : 0 < Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) :=
    Real.sin_pos_of_pos_of_lt_pi hr_pos (by linarith [hr_eq, Real.pi_pos])
  have hpbar0 : su2PiBar α p 0 =
      (Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) /
        Real.sqrt (α ^ 2 * spatialNormSq p)) • p := by
    ext j
    simp [su2PiBar]
  have hu_eq : α ^ 2 * spatialNormSq (su2PiBar α p 0) =
      Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) ^ 2 := by
    rw [hpbar0]
    simp only [spatialNormSq, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    have hsq : Real.sqrt (α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) ^ 2 =
        α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) :=
      Real.sq_sqrt (mul_nonneg (sq_nonneg α) (by positivity))
    have hne : Real.sqrt (α ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) ≠ 0 := by
      simpa [spatialNormSq, Fin.sum_univ_three] using hr_pos.ne'
    field_simp [hne]
    nlinarith [hsq]
  have hsqrt_u : Real.sqrt (α ^ 2 * spatialNormSq (su2PiBar α p 0)) =
      Real.sin (Real.sqrt (α ^ 2 * spatialNormSq p)) := by
    rw [hu_eq, Real.sqrt_sq hsin_pos.le]
  have harcsin_u : Real.arcsin (Real.sqrt (α ^ 2 * spatialNormSq (su2PiBar α p 0))) =
      Real.sqrt (α ^ 2 * spatialNormSq p) := by
    rw [hsqrt_u]
    exact Real.arcsin_sin (by linarith) (by linarith [hr_eq])
  ext j
  dsimp only [su2Pi]
  rw [harcsin_u, hsqrt_u, hpbar0]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hsin_pos.ne', hr_pos.ne']

/-! ### Section 3b: Change of variables `k`, `γ̃(k)`, `π̃(k, A)`, and Kepler Hamiltonian -/

private lemma partialCoord_sqrt_one_sub {α : ℝ} {k : Fin 3 → ℝ}
    (hk : α ^ 2 * spatialNormSq k < 1) (a : Fin 3) :
    partialCoord a (fun q ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq q)) k =
      -α ^ 2 * k a / Real.sqrt (1 - α ^ 2 * spatialNormSq k) := by
  have hpos : 0 < 1 - α ^ 2 * spatialNormSq k := sub_pos.mpr hk
  have hrad : HasFDerivAt (fun q : Fin 3 → ℝ ↦ 1 - α ^ 2 * spatialNormSq q)
      (-(α ^ 2) • ∑ i : Fin 3, (2 * k i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) k := by
    have heq : (fun q : Fin 3 → ℝ ↦ 1 - α ^ 2 * spatialNormSq q) =
        fun q ↦ 1 + (-α ^ 2) * spatialNormSq q := by
      ext q; ring
    rw [heq]
    exact ((hasFDerivAt_spatialNormSq k).const_mul (-α ^ 2)).const_add 1
  have hcomp : HasFDerivAt (fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq q))
      ((1 / (2 * Real.sqrt (1 - α ^ 2 * spatialNormSq k))) •
        (-(α ^ 2) • ∑ i : Fin 3, (2 * k i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)) k := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt k hrad
  rw [partialCoord_def, hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases a <;> simp <;> ring

/-- `su2GammaTilde α` satisfies the first master equation `\eqref{firstmaster}` with
`su2StructureConstants α` on the ball `α^2 |k|^2 < 1` (Eq. (3.22)). -/
theorem su2GammaTilde_firstMasterEq (α : ℝ) {k : Fin 3 → ℝ}
    (hk : α ^ 2 * spatialNormSq k < 1) (i j a : Fin 3) :
    (∑ c : Fin 3,
      (su2GammaTilde α k i c * partialCoord c (fun q ↦ su2GammaTilde α q j a) k -
       su2GammaTilde α k j c * partialCoord c (fun q ↦ su2GammaTilde α q i a) k)) -
    (∑ c : Fin 3, su2GammaTilde α k c a * (su2StructureConstants α).c i j c) = 0 := by
  have hpos : 0 < 1 - α ^ 2 * spatialNormSq k := sub_pos.mpr hk
  have hsqrt_ne : Real.sqrt (1 - α ^ 2 * spatialNormSq k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (1 - α ^ 2 * spatialNormSq k) ^ 2 = 1 - α ^ 2 * spatialNormSq k :=
    Real.sq_sqrt hpos.le
  have hrad_d : DifferentiableAt ℝ (fun q ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq q)) k := by
    have heq : (fun q : Fin 3 → ℝ ↦ 1 - α ^ 2 * spatialNormSq q) =
        fun q ↦ 1 + (-α ^ 2) * spatialNormSq q := by ext q; ring
    exact (Real.hasDerivAt_sqrt hpos.ne').differentiableAt.comp k
      (heq ▸ ((hasFDerivAt_spatialNormSq k).differentiableAt.const_mul (-α ^ 2)).const_add 1)
  have hp_d : ∀ m : Fin 3, DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q m) k := fun m ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).differentiableAt
  have hpart : ∀ (c r s : Fin 3), partialCoord c (fun q ↦ su2GammaTilde α q r s) k =
      (if r = s then -α ^ 2 * k c / Real.sqrt (1 - α ^ 2 * spatialNormSq k) else 0) -
      α * ∑ m : Fin 3, leviCivita3 s r m * (if m = c then 1 else 0) := by
    intro c r s
    have h1d : DifferentiableAt ℝ
        (fun q ↦ if r = s then Real.sqrt (1 - α ^ 2 * spatialNormSq q) else 0) k := by
      by_cases hrs : r = s <;> simp [hrs, hrad_d, differentiableAt_const]
    have h2d : DifferentiableAt ℝ
        (fun q ↦ α * ∑ m : Fin 3, leviCivita3 s r m * q m) k :=
      (DifferentiableAt.fun_sum fun m _ ↦ (hp_d m).const_mul _).const_mul α
    have h1 : partialCoord c
        (fun q ↦ if r = s then Real.sqrt (1 - α ^ 2 * spatialNormSq q) else 0) k =
        if r = s then -α ^ 2 * k c / Real.sqrt (1 - α ^ 2 * spatialNormSq k) else 0 := by
      by_cases hrs : r = s
      · simp only [hrs, ↓reduceIte]
        exact partialCoord_sqrt_one_sub hk c
      · simp [hrs]
    have h2 : partialCoord c (fun q ↦ α * ∑ m : Fin 3, leviCivita3 s r m * q m) k =
        α * ∑ m : Fin 3, leviCivita3 s r m * (if m = c then 1 else 0) := by
      have hsm : ∀ m : Fin 3,
          partialCoord c (fun q : Fin 3 → ℝ ↦ leviCivita3 s r m * q m) k =
            leviCivita3 s r m * (if m = c then 1 else 0) := fun m ↦ by
        rw [partialCoord_smul c _ (hp_d m), partialCoord_proj]
      rw [partialCoord_smul c α (DifferentiableAt.fun_sum fun m _ ↦ (hp_d m).const_mul _)]
      congr 1
      simp only [partialCoord_def, fderiv_fun_sum (fun m _ ↦ (hp_d m).const_mul _),
        sum_apply] at hsm ⊢
      exact Finset.sum_congr rfl fun m _ ↦ hsm m
    have heq : (fun q ↦ su2GammaTilde α q r s) =
        fun q ↦ (if r = s then Real.sqrt (1 - α ^ 2 * spatialNormSq q) else 0) -
          α * ∑ m : Fin 3, leviCivita3 s r m * q m := rfl
    rw [heq, partialCoord_sub c h1d h2d, h1, h2]
  simp only [hpart]
  simp only [Fin.sum_univ_three, su2GammaTilde, Matrix.of_apply, su2StructureConstants_c]
  have hsq_exp : Real.sqrt (1 - α ^ 2 * spatialNormSq k) ^ 2 =
      1 - α ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by
    simpa [spatialNormSq, Fin.sum_univ_three] using hsq
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    simp [leviCivita3_apply] <;> field_simp [hsqrt_ne] <;> nlinarith [hsq_exp]

private lemma su2GammaTilde_deriv_sqrt {α : ℝ} {k : Fin 3 → ℝ}
    (hk : α ^ 2 * spatialNormSq k < 1) (i : Fin 3) :
    (∑ a : Fin 3, su2GammaTilde α k i a *
      partialCoord a (fun q ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq q)) k) =
      -α ^ 2 * k i := by
  have hpos : 0 < 1 - α ^ 2 * spatialNormSq k := sub_pos.mpr hk
  have hsqrt_ne : Real.sqrt (1 - α ^ 2 * spatialNormSq k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [partialCoord_sqrt_one_sub hk]
  simp only [Fin.sum_univ_three, su2GammaTilde, Matrix.of_apply]
  fin_cases i <;> simp [leviCivita3_apply] <;> field_simp [hsqrt_ne] <;> ring

private lemma differentiableAt_sqrt_one_sub {α : ℝ} {k : Fin 3 → ℝ}
    (hk : α ^ 2 * spatialNormSq k < 1) :
    DifferentiableAt ℝ (fun q ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq q)) k := by
  have hpos : 0 < 1 - α ^ 2 * spatialNormSq k := sub_pos.mpr hk
  have hrad : HasFDerivAt (fun q : Fin 3 → ℝ ↦ 1 - α ^ 2 * spatialNormSq q)
      (-(α ^ 2) • ∑ i : Fin 3, (2 * k i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) k := by
    have heq : (fun q : Fin 3 → ℝ ↦ 1 - α ^ 2 * spatialNormSq q) =
        fun q ↦ 1 + (-α ^ 2) * spatialNormSq q := by ext q; ring
    rw [heq]
    exact ((hasFDerivAt_spatialNormSq k).const_mul (-α ^ 2)).const_add 1
  have hcomp : HasFDerivAt (fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq q))
      ((1 / (2 * Real.sqrt (1 - α ^ 2 * spatialNormSq k))) •
        (-(α ^ 2) • ∑ i : Fin 3, (2 * k i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)) k := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt k hrad
  exact hcomp.differentiableAt

/-- `su2PiTilde` satisfies the gauge-invariance PDE `\eqref{mepi1}` relative to `su2GammaTilde`
on `α^2 |k|^2 < 1` and `α^2 |A|^2 < 1` (Eq. `\eqref{pisu2}`). -/
theorem su2PiTilde_gauge_pde (α : ℝ) {k A : Fin 3 → ℝ}
    (hk : α ^ 2 * spatialNormSq k < 1) (hA : α ^ 2 * spatialNormSq A < 1) (i j : Fin 3) :
    (∑ a : Fin 3, su2GammaTilde α A i a * partialCoord a (fun B ↦ su2PiTilde α k B j) A) +
    (∑ a : Fin 3, su2GammaTilde α k i a * partialCoord a (fun q ↦ su2PiTilde α q A j) k) = 0 := by
  have hp_d : ∀ (x : Fin 3 → ℝ) (m : Fin 3), DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q m) x :=
    fun _ m ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).differentiableAt
  have hcross_dL : DifferentiableAt ℝ (fun B ↦ crossProduct B k j) A := by
    fin_cases j <;> simp only [crossProduct, LinearMap.mk₂_apply] <;>
      exact ((hp_d A _).mul (differentiableAt_const _)).sub
        ((hp_d A _).mul (differentiableAt_const _))
  have hcross_dR : DifferentiableAt ℝ (fun q ↦ crossProduct A q j) k := by
    fin_cases j <;> simp only [crossProduct, LinearMap.mk₂_apply] <;>
      exact ((hp_d k _).const_mul _).sub ((hp_d k _).const_mul _)
  have hpartA : ∀ a : Fin 3, partialCoord a (fun B ↦ su2PiTilde α k B j) A =
      partialCoord a (fun B ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq B)) A * k j -
      Real.sqrt (1 - α ^ 2 * spatialNormSq k) * (if j = a then 1 else 0) +
      α * crossProduct (fun b ↦ if b = a then 1 else 0) k j := by
    intro a
    let f1 : (Fin 3 → ℝ) → ℝ := fun B ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq B) * k j
    let f2 : (Fin 3 → ℝ) → ℝ := fun B ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq k) * B j
    let f3 : (Fin 3 → ℝ) → ℝ := fun B ↦ α * crossProduct B k j
    have heq : (fun B ↦ su2PiTilde α k B j) = fun B ↦ (f1 B - f2 B) + f3 B := by
      ext B; simp [su2PiTilde, f1, f2, f3]
    have hd1 : DifferentiableAt ℝ f1 A :=
      (differentiableAt_sqrt_one_sub hA).mul (differentiableAt_const _)
    have hd2 : DifferentiableAt ℝ f2 A := (hp_d A j).const_mul _
    have hd3 : DifferentiableAt ℝ f3 A := hcross_dL.const_mul α
    rw [heq, partialCoord_add a (hd1.fun_sub hd2) hd3, partialCoord_sub a hd1 hd2]
    simp only [f1, f2, f3, partialCoord_mul a (differentiableAt_sqrt_one_sub hA)
      (differentiableAt_const _), partialCoord_const, mul_zero, add_zero,
      partialCoord_smul a _ (hp_d A j), partialCoord_proj,
      partialCoord_smul a α hcross_dL, partialCoord_crossProduct_left (fun B ↦ B) k (hp_d A)]
  have hpartk : ∀ a : Fin 3, partialCoord a (fun q ↦ su2PiTilde α q A j) k =
      Real.sqrt (1 - α ^ 2 * spatialNormSq A) * (if j = a then 1 else 0) -
      partialCoord a (fun q ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq q)) k * A j +
      α * crossProduct A (fun b ↦ if b = a then 1 else 0) j := by
    intro a
    let f1 : (Fin 3 → ℝ) → ℝ := fun q ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq A) * q j
    let f2 : (Fin 3 → ℝ) → ℝ := fun q ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq q) * A j
    let f3 : (Fin 3 → ℝ) → ℝ := fun q ↦ α * crossProduct A q j
    have heq : (fun q ↦ su2PiTilde α q A j) = fun q ↦ (f1 q - f2 q) + f3 q := by
      ext q; simp [su2PiTilde, f1, f2, f3]
    have hd1 : DifferentiableAt ℝ f1 k := (hp_d k j).const_mul _
    have hd2 : DifferentiableAt ℝ f2 k :=
      (differentiableAt_sqrt_one_sub hk).mul (differentiableAt_const _)
    have hd3 : DifferentiableAt ℝ f3 k := hcross_dR.const_mul α
    rw [heq, partialCoord_add a (hd1.fun_sub hd2) hd3, partialCoord_sub a hd1 hd2]
    simp only [f1, f2, f3, partialCoord_smul a _ (hp_d k j), partialCoord_proj,
      partialCoord_mul a (differentiableAt_sqrt_one_sub hk) (differentiableAt_const _),
      partialCoord_const, mul_zero, add_zero,
      partialCoord_smul a α hcross_dR, partialCoord_crossProduct_right A (fun q ↦ q) (hp_d k)]
  have hsumA :
      (∑ a : Fin 3, su2GammaTilde α A i a * partialCoord a (fun B ↦ su2PiTilde α k B j) A) =
      (-α ^ 2 * A i) * k j -
      Real.sqrt (1 - α ^ 2 * spatialNormSq k) *
        ((if i = j then Real.sqrt (1 - α ^ 2 * spatialNormSq A) else 0) -
          α * ∑ m : Fin 3, leviCivita3 j i m * A m) +
      α * crossProduct (fun b ↦
        (if i = b then Real.sqrt (1 - α ^ 2 * spatialNormSq A) else 0) -
          α * ∑ m : Fin 3, leviCivita3 b i m * A m) k j := by
    have hcA := su2GammaTilde_deriv_sqrt hA i
    have hgamA : ∀ b : Fin 3,
        su2GammaTilde α A i b =
          (if i = b then Real.sqrt (1 - α ^ 2 * spatialNormSq A) else 0) -
          α * ∑ m : Fin 3, leviCivita3 b i m * A m := fun _ ↦ rfl
    have hgamA0 := hgamA 0
    have hgamA1 := hgamA 1
    have hgamA2 := hgamA 2
    simp only [hpartA, Fin.sum_univ_three] at hcA hgamA0 hgamA1 hgamA2 ⊢
    fin_cases j
    · simp only [Fin.zero_eta, crossProduct_zero, ↓reduceIte, zero_ne_one, Fin.reduceEq,
        mul_one, mul_zero]
      linear_combination k 0 * hcA +
        (-Real.sqrt (1 - α ^ 2 * spatialNormSq k)) * hgamA0 +
        (α * k 2) * hgamA1 +
        (-α * k 1) * hgamA2
    · simp only [Fin.mk_one, crossProduct_one, ↓reduceIte, one_ne_zero, Fin.reduceEq,
        mul_one, mul_zero]
      linear_combination k 1 * hcA +
        (-Real.sqrt (1 - α ^ 2 * spatialNormSq k)) * hgamA1 +
        (α * k 0) * hgamA2 +
        (-α * k 2) * hgamA0
    · simp only [Fin.reduceFinMk, crossProduct_two, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero]
      linear_combination k 2 * hcA +
        (-Real.sqrt (1 - α ^ 2 * spatialNormSq k)) * hgamA2 +
        (α * k 1) * hgamA0 +
        (-α * k 0) * hgamA1
  have hsumk :
      (∑ a : Fin 3, su2GammaTilde α k i a * partialCoord a (fun q ↦ su2PiTilde α q A j) k) =
      Real.sqrt (1 - α ^ 2 * spatialNormSq A) *
        ((if i = j then Real.sqrt (1 - α ^ 2 * spatialNormSq k) else 0) -
          α * ∑ m : Fin 3, leviCivita3 j i m * k m) -
      (-α ^ 2 * k i) * A j +
      α * crossProduct A (fun b ↦
        (if i = b then Real.sqrt (1 - α ^ 2 * spatialNormSq k) else 0) -
          α * ∑ m : Fin 3, leviCivita3 b i m * k m) j := by
    have hck := su2GammaTilde_deriv_sqrt hk i
    have hgamk : ∀ b : Fin 3,
        su2GammaTilde α k i b =
          (if i = b then Real.sqrt (1 - α ^ 2 * spatialNormSq k) else 0) -
          α * ∑ m : Fin 3, leviCivita3 b i m * k m := fun _ ↦ rfl
    have hgamk0 := hgamk 0
    have hgamk1 := hgamk 1
    have hgamk2 := hgamk 2
    simp only [hpartk, Fin.sum_univ_three] at hck hgamk0 hgamk1 hgamk2 ⊢
    fin_cases j
    · simp only [Fin.zero_eta, crossProduct_zero, ↓reduceIte, zero_ne_one, Fin.reduceEq,
        mul_one, mul_zero, zero_sub]
      linear_combination (-A 0) * hck +
        (Real.sqrt (1 - α ^ 2 * spatialNormSq A)) * hgamk0 +
        (-α * A 2) * hgamk1 +
        (α * A 1) * hgamk2
    · simp only [Fin.mk_one, crossProduct_one, ↓reduceIte, one_ne_zero, Fin.reduceEq,
        mul_one, mul_zero, zero_sub]
      linear_combination (-A 1) * hck +
        (Real.sqrt (1 - α ^ 2 * spatialNormSq A)) * hgamk1 +
        (-α * A 0) * hgamk2 +
        (α * A 2) * hgamk0
    · simp only [Fin.reduceFinMk, crossProduct_two, ↓reduceIte, Fin.reduceEq,
        mul_one, mul_zero, zero_sub]
      linear_combination (-A 2) * hck +
        (Real.sqrt (1 - α ^ 2 * spatialNormSq A)) * hgamk2 +
        (-α * A 1) * hgamk0 +
        (α * A 0) * hgamk1
  rw [hsumA, hsumk]
  exact su2_bilinear_gauge_cancel α
    (Real.sqrt (1 - α ^ 2 * spatialNormSq k))
    (Real.sqrt (1 - α ^ 2 * spatialNormSq A))
    k A i j

/-- Counterexample showing that reversing the cross-product sign to `+ α • crossProduct k A`
(as printed in Eq. (3.23)) violates the gauge-invariance PDE `\eqref{mepi1}` for every `α ≠ 0`. -/
theorem su2_eq323_sign_counterexample {α : ℝ} (hα : α ≠ 0) :
    let r : ℝ := 1 / (2 * (|α| + 1))
    let k : Fin 3 → ℝ := fun m ↦ if m = 0 then r else 0
    let piEq323 : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ := fun p A ↦
      Real.sqrt (1 - α ^ 2 * spatialNormSq A) • p -
      Real.sqrt (1 - α ^ 2 * spatialNormSq p) • A +
      α • crossProduct p A
    (∑ a : Fin 3, su2GammaTilde α 0 2 a * partialCoord a (fun B ↦ piEq323 k B 1) 0) +
    (∑ a : Fin 3, su2GammaTilde α k 2 a * partialCoord a (fun q ↦ piEq323 q 0 1) k) ≠ 0 := by
  intro r k piEq323
  have hr_pos : 0 < r := by
    have : 0 < |α| + 1 := by positivity
    positivity
  have h0_lt : α ^ 2 * spatialNormSq (0 : Fin 3 → ℝ) < 1 := by
    simp [spatialNormSq]
  have hk_lt : α ^ 2 * spatialNormSq k < 1 := by
    have hnorm : spatialNormSq k = r ^ 2 := by
      simp [spatialNormSq, k]
    rw [hnorm]
    have h1 : |α| < |α| + 1 := lt_add_one |α|
    have h2 : |α| * r < 1 := by
      calc |α| * r < (|α| + 1) * (1 / (2 * (|α| + 1))) :=
            mul_lt_mul_of_pos_right h1 hr_pos
        _ = 1 / 2 := by field_simp [(by positivity : |α| + 1 ≠ 0)]
        _ < 1 := by norm_num
    have h3 : (|α| * r) ^ 2 < 1 ^ 2 := sq_lt_sq' (by nlinarith [abs_nonneg α]) h2
    nlinarith [sq_abs α]
  have hp_d : ∀ (x : Fin 3 → ℝ) (m : Fin 3), DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q m) x :=
    fun _ m ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).differentiableAt
  have hpi_dA : DifferentiableAt ℝ (fun B ↦ su2PiTilde α k B 1) 0 := by
    have heq : (fun B ↦ su2PiTilde α k B 1) =
        fun B ↦ Real.sqrt (1 - α ^ 2 * spatialNormSq B) * k 1 -
          Real.sqrt (1 - α ^ 2 * spatialNormSq k) * B 1 +
          α * (B 2 * k 0 - B 0 * k 2) := by
      ext B
      simp [su2PiTilde, crossProduct, LinearMap.mk₂_apply]
    rw [heq]
    exact (((differentiableAt_sqrt_one_sub h0_lt).mul (differentiableAt_const _)).sub
      ((hp_d 0 1).const_mul _)).add
      ((((hp_d 0 2).mul (differentiableAt_const _)).sub
        ((hp_d 0 0).mul (differentiableAt_const _))).const_mul α)
  have hdiff_dA : DifferentiableAt ℝ (fun B : Fin 3 → ℝ ↦ (-2 * α * r) * B 2) 0 :=
    (hp_d 0 2).const_mul _
  have hcA : ∀ a : Fin 3, partialCoord a (fun B ↦ piEq323 k B 1) 0 =
      partialCoord a (fun B ↦ su2PiTilde α k B 1) 0 +
      (-2 * α * r) * (if 2 = a then 1 else 0) := by
    intro a
    have heq : (fun B ↦ piEq323 k B 1) =
        fun B ↦ su2PiTilde α k B 1 + (-2 * α * r) * B 2 := by
      ext B
      simp [piEq323, su2PiTilde, crossProduct, LinearMap.mk₂_apply,
        Matrix.vecHead, Matrix.vecTail, k]
      ring
    rw [heq, partialCoord_add a hpi_dA hdiff_dA, partialCoord_smul a _ (hp_d 0 2),
      partialCoord_proj]
  have hcp : ∀ a : Fin 3, partialCoord a (fun q ↦ piEq323 q 0 1) k =
      partialCoord a (fun q ↦ su2PiTilde α q 0 1) k := by
    intro a
    have heq : (fun q ↦ piEq323 q 0 1) = fun q ↦ su2PiTilde α q 0 1 := by
      ext q
      simp [piEq323, su2PiTilde, crossProduct, LinearMap.mk₂_apply,
        Matrix.vecHead, Matrix.vecTail]
    rw [heq]
  have hpde := su2PiTilde_gauge_pde α hk_lt h0_lt 2 1
  simp only [hcA, hcp]
  have hval :
      (∑ a : Fin 3, su2GammaTilde α 0 2 a *
        (partialCoord a (fun B ↦ su2PiTilde α k B 1) 0 +
          (-2 * α * r) * (if 2 = a then 1 else 0))) +
      (∑ a : Fin 3, su2GammaTilde α k 2 a * partialCoord a (fun q ↦ su2PiTilde α q 0 1) k) =
      ((∑ a : Fin 3, su2GammaTilde α 0 2 a * partialCoord a (fun B ↦ su2PiTilde α k B 1) 0) +
       (∑ a : Fin 3, su2GammaTilde α k 2 a * partialCoord a (fun q ↦ su2PiTilde α q 0 1) k)) +
      (-2 * α * r) := by
    simp only [Fin.sum_univ_three, su2GammaTilde, Matrix.of_apply, spatialNormSq]
    simp [leviCivita3_apply]
    ring
  rw [hval, hpde, zero_add]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hα) hr_pos.ne'

/-- Non-relativistic `su(2)`-deformed Hamiltonian in the `(x, k)` variables
`H(x, k) = 1 / (α^2 m) - √(1 - α^2 |π̃(k, A(x))|^2) / (α^2 m) + A_0(x)`
(Eq. `\eqref{su2NewHam}`, line 990). -/
noncomputable def su2KeplerHamiltonian (α m : ℝ)
    (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (A0 : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  1 / (α ^ 2 * m) -
  Real.sqrt (1 - α ^ 2 * spatialNormSq (su2PiTilde α z.2 (A z.1))) / (α ^ 2 * m) +
  A0 z.1

theorem su2KeplerHamiltonian_def (α m : ℝ)
    (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (A0 : (Fin 3 → ℝ) → ℝ) (x k : Fin 3 → ℝ) :
    su2KeplerHamiltonian α m A A0 (x, k) =
      1 / (α ^ 2 * m) -
      Real.sqrt (1 - α ^ 2 * spatialNormSq (su2PiTilde α k (A x))) / (α ^ 2 * m) +
      A0 x := rfl

end Papers.arxiv_2412_10247
