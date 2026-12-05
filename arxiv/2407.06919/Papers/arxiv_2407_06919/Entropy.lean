module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maren Hantke, Siegfried Müller, Aleksey
   Sikstel, Ferdinand Thein, "A survey on isothermal and isentropic Baer-Nunziato-type models",
   arXiv:2407.06919 (v1), https://arxiv.org/abs/2407.06919v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06919.Model
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mathematical Entropy–Entropy Flux Pairs and Quasi-Conservative Compatibility

Formalizes the physical conservative domain, isothermal, general barotropic, and isentropic
mathematical entropy–entropy flux pairs, and their Fréchet-derivative compatibility with the
conservative flux and non-conservative spatial operator from Section 4 of Hantke, Müller,
Sikstel, and Thein (`arXiv:2407.06919v1`)
under standard Lean axioms. Entropy convexity is formalized in
`EntropyConvexity.lean`, and interfacial/relaxation entropy production in
`EntropyProduction.lean`.

## Main declarations

* `physicalConservativeDomain`, `convex_physicalConservativeDomain`,
  `isOpen_physicalConservativeDomain`: the convex open domain of saturated conservative states
  with positive phasic masses.
* `consVecRho`, `consVecVel`, `consVecAlphaInitFDeriv`, `hasFDerivAt_consVecRho`: phasic state
  recoveries and coordinate Fréchet derivatives on `ConservativeVec K d`.
* `isothermalSpecificFreeEnergy`, `isothermalMathEntropy`, `isothermalMathEntropyFlux`,
  `barotropicMathEntropy`, `barotropicMathEntropyFlux`, `isentropicMathEntropy`,
  `isentropicMathEntropyFlux`, `baerNunziatoFlux`, `baerNunziatoNonCons`: mathematical
  entropy–entropy flux pairs $U(\mathbf{u})$ and $F_i(\mathbf{u})$ and spatial operators.
* `hasFDerivAt_barotropicMathEntropy`, `hasFDerivAt_isothermalMathEntropy`,
  `hasFDerivAt_isentropicMathEntropy`: exact entropy gradients on `physicalConservativeDomain`.
* `barotropicEntropy_flux_fderiv_eq`, `isothermalEntropy_flux_fderiv_eq`,
  `isentropicEntropy_flux_fderiv_eq`, `barotropicEntropy_nonCons_fderiv_eq`,
  `isothermalEntropy_nonCons_fderiv_eq`, `isentropicEntropy_nonCons_fderiv_eq`: exact Fréchet
  action of the entropy gradient on the flux Jacobian and non-conservative operator.
* `barotropicEntropy_flux_compatibility_phasic`, `isothermalEntropy_flux_compatibility_phasic`,
  `isentropicEntropy_flux_compatibility_phasic`, `barotropicEntropy_flux_compatibility`,
  `isothermalEntropy_flux_compatibility`, `isentropicEntropy_flux_compatibility`: compatibility
  for fixed-$\boldsymbol{\alpha}$ variations and for the full quasi-conservative operator
  $\mathbf{A}_i + \mathbf{G}_i$ under the entropy-conserving interfacial closure.
* `not_isothermalEntropy_pure_flux_compatibility`,
  `not_isentropicEntropy_pure_flux_compatibility`: concrete counterexamples showing pure-flux
  compatibility fails on volume-fraction variations.

## Formalization Notes

* In `\eqref{sec:eep-3}` and lines 1878 and 2433 of `baer-nunziato-barotrop-arXiv-v1.tex`
  (`arXiv:2407.06919v1`), compatibility
  $\nabla_{\mathbf{u}} U(\mathbf{u})^T \mathbf{A}_i(\mathbf{u}) =
  \nabla_{\mathbf{u}} F_i(\mathbf{u})^T$
  is claimed for $\mathbf{A}_i(\mathbf{u}) = \frac{\partial \mathbf{f}_i}{\partial \mathbf{u}}$
  from `\eqref{eq:sa-model-vector-fluxes}`. Differentiating $\alpha_k p_k(\rho_k)$ with respect to
  $\alpha_l$ produces an extra term $\sum_k p_k(\rho_k) v_{k,i} \, d\alpha_k$
  (`isothermalEntropy_flux_fderiv_eq`, `not_isothermalEntropy_pure_flux_compatibility`,
  `not_isentropicEntropy_pure_flux_compatibility`), which cancels against
  $\nabla_{\mathbf{u}} U(\mathbf{u})^T \mathbf{G}_i(\mathbf{u})$ from the non-conservative matrix
  `\eqref{eq:sa-model-vector-nonconservative-products}` so compatibility holds for
  $\mathbf{A}_i + \mathbf{G}_i$ under the entropy-conserving interfacial closure
  (`isothermalEntropy_flux_compatibility`, `isentropicEntropy_flux_compatibility`) and on
  fixed-$\boldsymbol{\alpha}$ variations.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2407_06919

/-! ### Physical conservative domain and entropy–entropy flux pairs -/

section EntropyFluxPairs

/-- Physical domain of conservative state vectors: saturated volume fractions and strictly
positive phasic masses. -/
def physicalConservativeDomain {K d : ℕ} (hK : 2 ≤ K) : Set (ConservativeVec K d) :=
  {u | IsSaturated (consVecAlpha hK u) ∧ ∀ k, 0 < consVecMass u k}

theorem physicalConservativeDomain_def {K d : ℕ} (hK : 2 ≤ K) :
    physicalConservativeDomain (d := d) hK =
      {u | IsSaturated (consVecAlpha hK u) ∧ ∀ k, 0 < consVecMass u k} := by
  rw [physicalConservativeDomain]

@[simp, grind =]
theorem mem_physicalConservativeDomain_iff {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) :
    u ∈ physicalConservativeDomain hK ↔
      IsSaturated (consVecAlpha hK u) ∧ ∀ k, 0 < consVecMass u k := Iff.rfl

/-- Phasic density $\rho_k = (\alpha_k \rho_k) / \alpha_k$ recovered from a conservative vector. -/
def consVecRho {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) (k : Fin K) : ℝ :=
  consVecMass u k / consVecAlpha hK u k

theorem consVecRho_def {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) (k : Fin K) :
    consVecRho hK u k = consVecMass u k / consVecAlpha hK u k := by
  rw [consVecRho]

/-- Phasic velocity $\mathbf{v}_k = (\alpha_k \rho_k)^{-1} (\alpha_k \rho_k \mathbf{v}_k)$
recovered from a conservative vector. -/
def consVecVel {K d : ℕ} (u : ConservativeVec K d) (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  (consVecMass u k)⁻¹ • consVecMomentum u k

theorem consVecVel_def {K d : ℕ} (u : ConservativeVec K d) (k : Fin K) :
    consVecVel u k = (consVecMass u k)⁻¹ • consVecMomentum u k := by
  rw [consVecVel]

theorem consVecAlpha_eq_extendAlpha {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) :
    consVecAlpha hK u = extendAlpha hK u.1 :=
  funext (consVecAlpha_def hK u)

theorem consVecAlpha_pos_of_mem {K d : ℕ} {hK : 2 ≤ K} {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (k : Fin K) : 0 < consVecAlpha hK u k :=
  (hu.1.2 k).1

theorem consVecAlpha_lt_one_of_mem {K d : ℕ} {hK : 2 ≤ K} {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (k : Fin K) : consVecAlpha hK u k < 1 :=
  (hu.1.2 k).2

theorem consVecMass_pos_of_mem {K d : ℕ} {hK : 2 ≤ K} {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (k : Fin K) : 0 < consVecMass u k :=
  hu.2 k

theorem consVecRho_pos_of_mem {K d : ℕ} {hK : 2 ≤ K} {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (k : Fin K) : 0 < consVecRho hK u k :=
  div_pos (consVecMass_pos_of_mem hu k) (consVecAlpha_pos_of_mem hu k)

theorem consVecAlpha_mul_rho {K d : ℕ} {hK : 2 ≤ K} {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (k : Fin K) :
    consVecAlpha hK u k * consVecRho hK u k = consVecMass u k := by
  rw [consVecRho_def, mul_div_cancel₀ _ (consVecAlpha_pos_of_mem hu k).ne']

theorem consVecMass_smul_vel {K d : ℕ} {hK : 2 ≤ K} {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (k : Fin K) :
    consVecMass u k • consVecVel u k = consVecMomentum u k := by
  rw [consVecVel_def, smul_inv_smul₀ (consVecMass_pos_of_mem hu k).ne']

/-- Affine combination property of recovered volume fractions on `ConservativeVec K d`. -/
theorem consVecAlpha_combo {K d : ℕ} (hK : 2 ≤ K) (u v : ConservativeVec K d)
    {a b : ℝ} (hab : a + b = 1) (k : Fin K) :
    consVecAlpha hK (a • u + b • v) k = a * consVecAlpha hK u k + b * consVecAlpha hK v k := by
  rw [consVecAlpha_def, consVecAlpha_def, consVecAlpha_def]
  by_cases hk : k.val < K - 1
  · let l : Fin (K - 1) := ⟨k.val, hk⟩
    have hkeq : k = ⟨l.val, by omega⟩ := Fin.ext rfl
    rw [hkeq, extendAlpha_castSucc, extendAlpha_castSucc, extendAlpha_castSucc]
    simp [l]
  · have hkeq : k = ⟨K - 1, by omega⟩ := Fin.ext (show k.val = K - 1 by have := k.isLt; omega)
    rw [hkeq, extendAlpha_last, extendAlpha_last, extendAlpha_last]
    simp only [alphaLastFromInit_def, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination -hab

/-- The physical conservative domain is convex. -/
theorem convex_physicalConservativeDomain {K d : ℕ} (hK : 2 ≤ K) :
    Convex ℝ (physicalConservativeDomain (d := d) hK) := by
  rw [convex_iff_forall_pos]
  intro u hu v hv a b ha hb hab
  simp only [mem_physicalConservativeDomain_iff, consVecAlpha_eq_extendAlpha,
    isSaturated_extendAlpha_iff] at hu hv ⊢
  refine ⟨⟨fun l ↦ add_pos (mul_pos ha (hu.1.1 l)) (mul_pos hb (hv.1.1 l)), ?_⟩, fun k ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hu.1.2, hv.1.2]
  · simp only [consVecMass_def, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact add_pos (mul_pos ha (hu.2 k)) (mul_pos hb (hv.2 k))

/-- The physical conservative domain is open in the product normed topology. -/
theorem isOpen_physicalConservativeDomain {K d : ℕ} (hK : 2 ≤ K) :
    IsOpen (physicalConservativeDomain (d := d) hK) := by
  have heq : physicalConservativeDomain (d := d) hK =
      ((⋂ l : Fin (K - 1), {u : ConservativeVec K d | 0 < u.1 l}) ∩
        {u : ConservativeVec K d | ∑ l : Fin (K - 1), u.1 l < 1}) ∩
      (⋂ k : Fin K, {u : ConservativeVec K d | 0 < consVecMass u k}) := by
    ext u
    simp only [mem_physicalConservativeDomain_iff, consVecAlpha_eq_extendAlpha,
      isSaturated_extendAlpha_iff, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  have hsum : Continuous (fun u : ConservativeVec K d ↦ ∑ l : Fin (K - 1), u.1 l) := by
    have hL : (fun u : ConservativeVec K d ↦ ∑ l : Fin (K - 1), u.1 l) =
        (∑ l : Fin (K - 1), (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) l).comp
          (ContinuousLinearMap.fst ℝ (Fin (K - 1) → ℝ)
            (Fin K → ℝ × EuclideanSpace ℝ (Fin d)))) := by
      ext u; simp
    rw [hL]; exact ContinuousLinearMap.continuous _
  exact ((isOpen_iInter_of_finite fun l ↦
      isOpen_lt continuous_const ((continuous_apply l).comp continuous_fst)).inter
    (isOpen_lt hsum continuous_const)).inter
    (isOpen_iInter_of_finite fun k ↦
      isOpen_lt continuous_const (consVecMassFDeriv (K := K) (d := d) k).continuous)

/-- Specific Helmholtz free energy $f_k(\rho_k) = e_k(\rho_k) - T_{\mathrm{ref}} s_k(\rho_k)$
for an isothermal stiffened gas. -/
def isothermalSpecificFreeEnergy (sg : StiffenedGasParams) (ρ : ℝ) : ℝ :=
  isothermalInternalEnergy sg ρ - sg.Tref * isothermalEntropy sg ρ

theorem isothermalSpecificFreeEnergy_def (sg : StiffenedGasParams) (ρ : ℝ) :
    isothermalSpecificFreeEnergy sg ρ =
      isothermalInternalEnergy sg ρ - sg.Tref * isothermalEntropy sg ρ := by
  rw [isothermalSpecificFreeEnergy]

theorem isothermalSpecificFreeEnergy_eq (sg : StiffenedGasParams) {ρ : ℝ} (hρ : 0 < ρ) :
    isothermalSpecificFreeEnergy sg ρ =
      sg.pi / ρ + (sg.gamma - 1) * sg.cv * sg.Tref *
        Real.log ((isothermalPressure sg ρ + sg.pi) / (sg.pref + sg.pi)) -
      (sg.gamma - 1) * sg.cv * sg.Tref := by
  have h1 := isothermalInternalEnergy_sub_Tref_mul_entropy_add_pressure_div sg hρ
  rw [isothermalGibbsFreeEnergy_def] at h1
  rw [isothermalSpecificFreeEnergy_def]
  have hpdiv : isothermalPressure sg ρ / ρ = (sg.gamma - 1) * sg.cv * sg.Tref - sg.pi / ρ := by
    rw [isothermalPressure_def, sq_isothermalSoundSpeed]
    field_simp [hρ.ne']
  linarith

theorem hasDerivAt_isothermalSpecificFreeEnergy (sg : StiffenedGasParams) {ρ : ℝ}
    (hρ : 0 < ρ) :
    HasDerivAt (isothermalSpecificFreeEnergy sg) (isothermalPressure sg ρ / ρ ^ 2) ρ := by
  have hfun : EqOn (isothermalSpecificFreeEnergy sg)
      (fun r ↦ isothermalGibbsFreeEnergy sg r - isothermalPressure sg r / r) (Ioi 0) := by
    intro r hr; rw [isothermalSpecificFreeEnergy_def]
    linarith [isothermalInternalEnergy_sub_Tref_mul_entropy_add_pressure_div sg hr]
  have hp : HasDerivAt (isothermalPressure sg) (isothermalSoundSpeed sg ^ 2) ρ := by
    rw [show isothermalPressure sg = fun r ↦ isothermalSoundSpeed sg ^ 2 * r - sg.pi from
      funext (isothermalPressure_def sg)]
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id ρ).const_mul (isothermalSoundSpeed sg ^ 2)).sub_const sg.pi
  have hd := (hasDerivAt_isothermalGibbsFreeEnergy sg hρ).sub (hp.div (hasDerivAt_id ρ) hρ.ne')
  refine (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hρ) hfun)).congr_deriv ?_
  simp only [id_eq, isothermalPressure_def]; field_simp [hρ.ne']; ring

/-- Mathematical entropy $U(\mathbf{u}) = \sum_{k=1}^K \alpha_k \rho_k
(f_k + \frac{1}{2} \|\mathbf{v}_k\|^2)$ for an isothermal multi-component mixture. -/
def isothermalMathEntropy {K d : ℕ} (hK : 2 ≤ K) (sg : Fin K → StiffenedGasParams)
    (u : ConservativeVec K d) : ℝ :=
  ∑ k : Fin K, consVecMass u k *
    (isothermalSpecificFreeEnergy (sg k) (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)

theorem isothermalMathEntropy_def {K d : ℕ} (hK : 2 ≤ K) (sg : Fin K → StiffenedGasParams)
    (u : ConservativeVec K d) :
    isothermalMathEntropy hK sg u = ∑ k : Fin K, consVecMass u k *
      (isothermalSpecificFreeEnergy (sg k) (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2) := by
  rw [isothermalMathEntropy]

/-- Directional mathematical entropy flux $F_i(\mathbf{u}) = \sum_{k=1}^K \alpha_k \rho_k v_{k,i}
(g_k + \frac{1}{2} \|\mathbf{v}_k\|^2)$ for an isothermal multi-component mixture. -/
def isothermalMathEntropyFlux {K d : ℕ} (hK : 2 ≤ K) (sg : Fin K → StiffenedGasParams)
    (i : Fin d) (u : ConservativeVec K d) : ℝ :=
  ∑ k : Fin K, consVecMass u k * consVecVel u k i *
    (isothermalGibbsFreeEnergy (sg k) (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)

theorem isothermalMathEntropyFlux_def {K d : ℕ} (hK : 2 ≤ K) (sg : Fin K → StiffenedGasParams)
    (i : Fin d) (u : ConservativeVec K d) :
    isothermalMathEntropyFlux hK sg i u = ∑ k : Fin K, consVecMass u k * consVecVel u k i *
      (isothermalGibbsFreeEnergy (sg k) (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2) := by
  rw [isothermalMathEntropyFlux]

/-- Mathematical entropy $U(\mathbf{u}) = \sum_{k=1}^K \alpha_k \rho_k
(e_k + \frac{1}{2} \|\mathbf{v}_k\|^2)$ for a general barotropic multi-component mixture. -/
def barotropicMathEntropy {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (u : ConservativeVec K d) : ℝ :=
  ∑ k : Fin K, consVecMass u k *
    ((eos k).internalEnergy (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)

theorem barotropicMathEntropy_def {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (u : ConservativeVec K d) :
    barotropicMathEntropy hK eos u = ∑ k : Fin K, consVecMass u k *
      ((eos k).internalEnergy (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2) := by
  rw [barotropicMathEntropy]

/-- Directional mathematical entropy flux $F_i(\mathbf{u})$ for a general barotropic mixture. -/
def barotropicMathEntropyFlux {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (i : Fin d) (u : ConservativeVec K d) : ℝ :=
  ∑ k : Fin K, consVecMass u k * consVecVel u k i *
    ((eos k).enthalpy (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)

theorem barotropicMathEntropyFlux_def {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (i : Fin d) (u : ConservativeVec K d) :
    barotropicMathEntropyFlux hK eos i u = ∑ k : Fin K, consVecMass u k * consVecVel u k i *
      ((eos k).enthalpy (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2) := by
  rw [barotropicMathEntropyFlux]

/-- Mathematical entropy $U(\mathbf{u}) = \sum_{k=1}^K \alpha_k \rho_k
(e_k + \frac{1}{2} \|\mathbf{v}_k\|^2)$ for an isentropic stiffened-gas mixture. -/
def isentropicMathEntropy {K d : ℕ} (hK : 2 ≤ K) (sg : Fin K → StiffenedGasParams)
    (p0 T0 : Fin K → ℝ) (u : ConservativeVec K d) : ℝ :=
  ∑ k : Fin K, consVecMass u k *
    (isentropicInternalEnergy (sg k) (p0 k) (T0 k) (consVecRho hK u k) +
      ‖consVecVel u k‖ ^ 2 / 2)

theorem isentropicMathEntropy_def {K d : ℕ} (hK : 2 ≤ K) (sg : Fin K → StiffenedGasParams)
    (p0 T0 : Fin K → ℝ) (u : ConservativeVec K d) :
    isentropicMathEntropy hK sg p0 T0 u = ∑ k : Fin K, consVecMass u k *
      (isentropicInternalEnergy (sg k) (p0 k) (T0 k) (consVecRho hK u k) +
        ‖consVecVel u k‖ ^ 2 / 2) := by
  rw [isentropicMathEntropy]

/-- Directional mathematical entropy flux $F_i(\mathbf{u})$ for an isentropic stiffened-gas
mixture. -/
def isentropicMathEntropyFlux {K d : ℕ} (hK : 2 ≤ K) (sg : Fin K → StiffenedGasParams)
    (p0 T0 : Fin K → ℝ) (i : Fin d) (u : ConservativeVec K d) : ℝ :=
  ∑ k : Fin K, consVecMass u k * consVecVel u k i *
    (isentropicInternalEnergy (sg k) (p0 k) (T0 k) (consVecRho hK u k) +
      isentropicPressure (sg k) (p0 k) (T0 k) (consVecRho hK u k) / consVecRho hK u k +
      ‖consVecVel u k‖ ^ 2 / 2)

theorem isentropicMathEntropyFlux_def {K d : ℕ} (hK : 2 ≤ K) (sg : Fin K → StiffenedGasParams)
    (p0 T0 : Fin K → ℝ) (i : Fin d) (u : ConservativeVec K d) :
    isentropicMathEntropyFlux hK sg p0 T0 i u = ∑ k : Fin K, consVecMass u k * consVecVel u k i *
      (isentropicInternalEnergy (sg k) (p0 k) (T0 k) (consVecRho hK u k) +
        isentropicPressure (sg k) (p0 k) (T0 k) (consVecRho hK u k) / consVecRho hK u k +
        ‖consVecVel u k‖ ^ 2 / 2) := by
  rw [isentropicMathEntropyFlux]

/-- Conservative spatial flux $\mathbf{f}_i(\mathbf{u})$ in coordinate direction $i$ for the
barotropic Baer–Nunziato system. -/
def baerNunziatoFlux {K d : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ → ℝ) (i : Fin d)
    (u : ConservativeVec K d) : ConservativeVec K d :=
  (fun _ ↦ 0,
   fun k ↦ (consVecMomentum u k i,
     (consVecMomentum u k i / consVecMass u k) • consVecMomentum u k +
       (consVecAlpha hK u k * p k (consVecRho hK u k)) • EuclideanSpace.basisFun (Fin d) ℝ i))

theorem baerNunziatoFlux_def {K d : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ → ℝ) (i : Fin d)
    (u : ConservativeVec K d) :
    baerNunziatoFlux hK p i u =
      (fun _ ↦ 0,
       fun k ↦ (consVecMomentum u k i,
         (consVecMomentum u k i / consVecMass u k) • consVecMomentum u k +
           (consVecAlpha hK u k * p k (consVecRho hK u k)) •
             EuclideanSpace.basisFun (Fin d) ℝ i)) := by
  rw [baerNunziatoFlux]

/-- Projection continuous linear map onto the $l$-th independent volume fraction of a
`ConservativeVec K d`. -/
def consVecAlphaInitFDeriv {K d : ℕ} (l : Fin (K - 1)) : ConservativeVec K d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) l).comp
    (ContinuousLinearMap.fst ℝ (Fin (K - 1) → ℝ) (Fin K → ℝ × EuclideanSpace ℝ (Fin d)))

theorem consVecAlphaInitFDeriv_def {K d : ℕ} (l : Fin (K - 1)) :
    consVecAlphaInitFDeriv (K := K) (d := d) l =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) l).comp
        (ContinuousLinearMap.fst ℝ (Fin (K - 1) → ℝ) (Fin K → ℝ × EuclideanSpace ℝ (Fin d))) := by
  rw [consVecAlphaInitFDeriv]

@[simp, grind =]
theorem consVecAlphaInitFDeriv_apply {K d : ℕ} (l : Fin (K - 1)) (du : ConservativeVec K d) :
    consVecAlphaInitFDeriv l du = du.1 l := by
  rw [consVecAlphaInitFDeriv_def]; rfl

/-- Non-conservative spatial operator $\mathbf{G}_i(\mathbf{u})$ acting on spatial derivatives
$d\mathbf{u} = \partial_{x_i}\mathbf{u}$. -/
def baerNunziatoNonCons {K d : ℕ} (P : Fin K → Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ConservativeVec K d →L[ℝ] ConservativeVec K d :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun l ↦ VI i • consVecAlphaInitFDeriv l)
    (ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.prod 0
        ((∑ l ∈ Finset.univ.filter (· ≠ k),
            P k l • consVecAlphaFDeriv l).smulRight (EuclideanSpace.basisFun (Fin d) ℝ i)))

theorem baerNunziatoNonCons_def {K d : ℕ} (P : Fin K → Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    baerNunziatoNonCons P VI i =
      ContinuousLinearMap.prod
        (ContinuousLinearMap.pi fun l ↦ VI i • consVecAlphaInitFDeriv l)
        (ContinuousLinearMap.pi fun k ↦
          ContinuousLinearMap.prod 0
            ((∑ l ∈ Finset.univ.filter (· ≠ k),
                P k l • consVecAlphaFDeriv l).smulRight
              (EuclideanSpace.basisFun (Fin d) ℝ i))) := by
  rw [baerNunziatoNonCons]

@[simp, grind =]
theorem baerNunziatoNonCons_apply {K d : ℕ} (P : Fin K → Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d) (du : ConservativeVec K d) :
    baerNunziatoNonCons P VI i du =
      (fun l ↦ VI i * du.1 l,
       fun k ↦ (0, (∑ l ∈ Finset.univ.filter (· ≠ k),
         P k l * consVecAlphaFDeriv l du) • EuclideanSpace.basisFun (Fin d) ℝ i)) := by
  rw [baerNunziatoNonCons_def]
  apply Prod.ext
  · funext l
    simp
  · funext k
    apply Prod.ext
    · simp
    · simp

private def entropyGen {K d : ℕ} (hK : 2 ≤ K) (h : Fin K → ℝ → ℝ)
    (u : ConservativeVec K d) : ℝ :=
  ∑ k : Fin K, consVecMass u k * (h k (consVecRho hK u k) + ‖consVecVel u k‖ ^ 2 / 2)

private def entropyFluxGen {K d : ℕ} (hK : 2 ≤ K) (h p : Fin K → ℝ → ℝ)
    (i : Fin d) (u : ConservativeVec K d) : ℝ :=
  ∑ k : Fin K, consVecMass u k * consVecVel u k i *
    (h k (consVecRho hK u k) + p k (consVecRho hK u k) / consVecRho hK u k +
      ‖consVecVel u k‖ ^ 2 / 2)

private theorem hasFDerivAt_div_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    ((hasFDerivAt_inv hg0).comp x hg).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm])
  refine (hf.mul hinv).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp [hg0]; ring

/-- Fréchet derivative of the recovered phasic density $\rho_k = (\alpha_k \rho_k)/\alpha_k$
on the physical conservative domain. -/
theorem hasFDerivAt_consVecRho {K d : ℕ} (hK : 2 ≤ K) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (k : Fin K) :
    HasFDerivAt (fun x ↦ consVecRho hK x k)
      ((consVecAlpha hK u k)⁻¹ • consVecMassFDeriv k -
        (consVecRho hK u k / consVecAlpha hK u k) • consVecAlphaFDeriv k) u := by
  have hα : consVecAlpha hK u k ≠ 0 := (consVecAlpha_pos_of_mem hu k).ne'
  refine (hasFDerivAt_div_clm (hasFDerivAt_consVecMass u k)
    (hasFDerivAt_consVecAlpha hK u k) hα).congr_fderiv (ContinuousLinearMap.ext fun du ↦ ?_)
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    consVecRho_def]
  field_simp [hα]

private theorem hasFDerivAt_kinetic {K d : ℕ} {hK : 2 ≤ K} {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (k : Fin K) :
    HasFDerivAt (fun x ↦ consVecMass x k * (‖consVecVel x k‖ ^ 2 / 2))
      ((-(‖consVecVel u k‖ ^ 2 / 2)) • consVecMassFDeriv k +
        (innerSL ℝ (consVecVel u k)).comp (consVecMomentumFDeriv k)) u := by
  have hm : consVecMass u k ≠ 0 := (consVecMass_pos_of_mem hu k).ne'
  have heq : ∀ᶠ x in 𝓝 u,
      consVecMass x k * (‖consVecVel x k‖ ^ 2 / 2) =
        ‖consVecMomentum x k‖ ^ 2 / (2 * consVecMass x k) := by
    filter_upwards [(isOpen_physicalConservativeDomain hK).mem_nhds hu] with x hx
    have hmx : consVecMass x k ≠ 0 := (consVecMass_pos_of_mem hx k).ne'
    rw [consVecVel_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (consVecMass_pos_of_mem hx k)), mul_pow, inv_pow]
    field_simp [hmx]
  refine ((hasFDerivAt_div_clm (hasFDerivAt_consVecMomentum u k).norm_sq
    ((hasFDerivAt_consVecMass u k).const_mul 2) (by positivity)).congr_of_eventuallyEq
      heq).congr_fderiv (ContinuousLinearMap.ext fun du ↦ ?_)
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
    Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, consVecVel_def, consVecMassFDeriv_apply, consVecMomentumFDeriv_apply]
  rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (consVecMass_pos_of_mem hu k))]
  field_simp [hm]; ring

/-- Rewriting a weighted sum of volume-fraction differentials in terms of the $K - 1$
independent coordinates. -/
theorem sum_alphaFDeriv_mul {K d : ℕ} (hK : 2 ≤ K) (f : Fin K → ℝ)
    (du : ConservativeVec K d) :
    (∑ k : Fin K, f k * consVecAlphaFDeriv k du) =
      ∑ l : Fin (K - 1), (f ⟨l.val, by omega⟩ - f ⟨K - 1, by omega⟩) * du.1 l := by
  have heq : (∑ k : Fin K, f k * consVecAlphaFDeriv k du) =
      ∑ j : Fin ((K - 1) + 1),
        f (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)) j) *
          consVecAlphaFDeriv (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)) j) du :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel (by omega : 1 ≤ K)).symm) _ _ (fun _ ↦ rfl)
  rw [heq, Fin.sum_univ_castSucc]
  have hcast : ∀ l : Fin (K - 1),
      consVecAlphaFDeriv (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)) l.castSucc) du =
        du.1 l := fun l ↦ by
    rw [consVecAlphaFDeriv_apply, extendAlphaFDeriv_apply]; simp [l.isLt]
  have hlast : consVecAlphaFDeriv
      (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)) (Fin.last (K - 1))) du =
      - ∑ l : Fin (K - 1), du.1 l := by
    rw [consVecAlphaFDeriv_apply, extendAlphaFDeriv_apply]; simp
  simp_rw [hcast, hlast]
  have h1 : ∀ l : Fin (K - 1),
      f (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)) l.castSucc) = f ⟨l.val, by omega⟩ :=
    fun _ ↦ rfl
  have h2 : f (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)) (Fin.last (K - 1))) =
      f ⟨K - 1, by omega⟩ := rfl
  simp_rw [h1, h2, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, sub_mul]

/-- The volume-fraction differentials sum to zero across all $K$ components. -/
theorem sum_consVecAlphaFDeriv {K d : ℕ} (hK : 2 ≤ K) (du : ConservativeVec K d) :
    ∑ k : Fin K, consVecAlphaFDeriv k du = 0 := by
  have h := sum_alphaFDeriv_mul hK (fun _ ↦ (1 : ℝ)) du
  simpa using h

private theorem hasFDerivAt_entropyGen {K d : ℕ} (hK : 2 ≤ K) {h p : Fin K → ℝ → ℝ}
    (hh : ∀ k, ∀ ρ > 0, HasDerivAt (h k) (p k ρ / ρ ^ 2) ρ)
    {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK) :
    HasFDerivAt (entropyGen hK h)
      ((∑ l : Fin (K - 1),
        (-p ⟨l.val, by omega⟩ (consVecRho hK u ⟨l.val, by omega⟩) +
          p ⟨K - 1, by omega⟩ (consVecRho hK u ⟨K - 1, by omega⟩)) •
          consVecAlphaInitFDeriv l) +
       ∑ k : Fin K,
        ((h k (consVecRho hK u k) + p k (consVecRho hK u k) / consVecRho hK u k -
          ‖consVecVel u k‖ ^ 2 / 2) • consVecMassFDeriv k +
          (innerSL ℝ (consVecVel u k)).comp (consVecMomentumFDeriv k))) u := by
  have hterm : ∀ k : Fin K, HasFDerivAt
      (fun x ↦ consVecMass x k * (h k (consVecRho hK x k) + ‖consVecVel x k‖ ^ 2 / 2))
      ((-p k (consVecRho hK u k)) • consVecAlphaFDeriv k +
        (h k (consVecRho hK u k) + p k (consVecRho hK u k) / consVecRho hK u k -
          ‖consVecVel u k‖ ^ 2 / 2) • consVecMassFDeriv k +
        (innerSL ℝ (consVecVel u k)).comp (consVecMomentumFDeriv k)) u := by
    intro k
    have hρk := consVecRho_pos_of_mem hu k
    have hαk := consVecAlpha_pos_of_mem hu k
    have hcomp := (hh k (consVecRho hK u k) hρk).comp_hasFDerivAt u (hasFDerivAt_consVecRho hK hu k)
    refine (((hasFDerivAt_consVecMass u k).mul hcomp).add (hasFDerivAt_kinetic hu k)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun du ↦ ?_)
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
      Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      innerSL_apply_apply, consVecMassFDeriv_apply, consVecAlphaFDeriv_apply]
    rw [← consVecAlpha_mul_rho hu k]
    field_simp [hαk.ne', hρk.ne']; ring
  refine ((HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [entropyGen])).congr_fderiv
    (ContinuousLinearMap.ext fun du ↦ ?_)
  simp only [FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_comp, Function.comp_apply, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, consVecAlphaInitFDeriv_apply]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hαsum : (∑ k : Fin K, -p k (consVecRho hK u k) * consVecAlphaFDeriv k du) =
      ∑ l : Fin (K - 1), (-p ⟨l.val, by omega⟩ (consVecRho hK u ⟨l.val, by omega⟩) +
        p ⟨K - 1, by omega⟩ (consVecRho hK u ⟨K - 1, by omega⟩)) * du.1 l := by
    simpa [neg_add_eq_sub] using sum_alphaFDeriv_mul hK (fun k ↦ -p k (consVecRho hK u k)) du
  rw [hαsum, add_assoc, Finset.sum_add_distrib]

/-- Exact Fréchet derivative of the general barotropic mathematical entropy on the physical
conservative domain. -/
theorem hasFDerivAt_barotropicMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) :
    HasFDerivAt (barotropicMathEntropy hK eos)
      ((∑ l : Fin (K - 1),
        (-(eos ⟨l.val, by omega⟩).pressure (consVecRho hK u ⟨l.val, by omega⟩) +
          (eos ⟨K - 1, by omega⟩).pressure (consVecRho hK u ⟨K - 1, by omega⟩)) •
          consVecAlphaInitFDeriv l) +
       ∑ k : Fin K,
        (((eos k).internalEnergy (consVecRho hK u k) +
          (eos k).pressure (consVecRho hK u k) / consVecRho hK u k -
          ‖consVecVel u k‖ ^ 2 / 2) • consVecMassFDeriv k +
          (innerSL ℝ (consVecVel u k)).comp (consVecMomentumFDeriv k))) u :=
  hasFDerivAt_entropyGen hK (fun k ρ hρ ↦ (eos k).hasDerivAt_internalEnergy ρ hρ) hu

/-- Exact Fréchet derivative of the isothermal mathematical entropy on the physical conservative
domain. -/
theorem hasFDerivAt_isothermalMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) :
    HasFDerivAt (isothermalMathEntropy hK sg)
      ((∑ l : Fin (K - 1),
        (-isothermalPressure (sg ⟨l.val, by omega⟩) (consVecRho hK u ⟨l.val, by omega⟩) +
          isothermalPressure (sg ⟨K - 1, by omega⟩) (consVecRho hK u ⟨K - 1, by omega⟩)) •
          consVecAlphaInitFDeriv l) +
       ∑ k : Fin K,
        ((isothermalSpecificFreeEnergy (sg k) (consVecRho hK u k) +
          isothermalPressure (sg k) (consVecRho hK u k) / consVecRho hK u k -
          ‖consVecVel u k‖ ^ 2 / 2) • consVecMassFDeriv k +
          (innerSL ℝ (consVecVel u k)).comp (consVecMomentumFDeriv k))) u :=
  hasFDerivAt_entropyGen hK (fun k _ hρ ↦ hasDerivAt_isothermalSpecificFreeEnergy (sg k) hρ) hu

/-- Exact Fréchet derivative of the isentropic stiffened-gas mathematical entropy on the physical
conservative domain. -/
theorem hasFDerivAt_isentropicMathEntropy {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (p0 T0 : Fin K → ℝ)
    (hp0 : ∀ k, 0 < p0 k + (sg k).pi) (hT0 : ∀ k, 0 < T0 k)
    {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK) :
    HasFDerivAt (isentropicMathEntropy hK sg p0 T0)
      ((∑ l : Fin (K - 1),
        (-isentropicPressure (sg ⟨l.val, by omega⟩) (p0 ⟨l.val, by omega⟩) (T0 ⟨l.val, by omega⟩)
            (consVecRho hK u ⟨l.val, by omega⟩) +
          isentropicPressure (sg ⟨K - 1, by omega⟩) (p0 ⟨K - 1, by omega⟩) (T0 ⟨K - 1, by omega⟩)
            (consVecRho hK u ⟨K - 1, by omega⟩)) •
          consVecAlphaInitFDeriv l) +
       ∑ k : Fin K,
        ((isentropicInternalEnergy (sg k) (p0 k) (T0 k) (consVecRho hK u k) +
          isentropicPressure (sg k) (p0 k) (T0 k) (consVecRho hK u k) / consVecRho hK u k -
          ‖consVecVel u k‖ ^ 2 / 2) • consVecMassFDeriv k +
          (innerSL ℝ (consVecVel u k)).comp (consVecMomentumFDeriv k))) u :=
  hasFDerivAt_barotropicMathEntropy hK
    (fun k ↦ isentropicStiffenedGasEos (sg k) (p0 k) (T0 k) (hp0 k) (hT0 k)) hu

private theorem hasFDerivAt_momentumCoord {K d : ℕ} (u : ConservativeVec K d)
    (k : Fin K) (i : Fin d) :
    HasFDerivAt (fun x : ConservativeVec K d ↦ consVecMomentum x k i)
      ((innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).comp (consVecMomentumFDeriv k)) u := by
  have h1 : (fun x : ConservativeVec K d ↦ consVecMomentum x k i) =
      fun x ↦ inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) (consVecMomentum x k) := by
    ext x; rw [EuclideanSpace.basisFun_inner]
  rw [h1]
  exact (innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).hasFDerivAt.comp u
    (hasFDerivAt_consVecMomentum u k)

private theorem entropyGen_flux_fderiv_aux {K d : ℕ} (hK : 2 ≤ K) {h p p' : Fin K → ℝ → ℝ}
    (hh : ∀ k, ∀ ρ > 0, HasDerivAt (h k) (p k ρ / ρ ^ 2) ρ)
    (hp : ∀ k, ∀ ρ > 0, HasDerivAt (p k) (p' k ρ) ρ)
    (i : Fin d) {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK)
    (du : ConservativeVec K d) :
    fderiv ℝ (entropyGen hK h) u (fderiv ℝ (baerNunziatoFlux hK p i) u du) =
      fderiv ℝ (entropyFluxGen hK h p i) u du +
        ∑ k : Fin K, p k (consVecRho hK u k) * consVecVel u k i * consVecAlphaFDeriv k du := by
  have hU := hasFDerivAt_entropyGen hK hh hu
  let e := EuclideanSpace.basisFun (Fin d) ℝ i
  let Lqi : Fin K → ConservativeVec K d →L[ℝ] ℝ := fun k ↦
    (innerSL ℝ e).comp (consVecMomentumFDeriv k)
  let Lflux : Fin K → ConservativeVec K d →L[ℝ] EuclideanSpace ℝ (Fin d) := fun k ↦
    ((consVecMass u k)⁻¹ • Lqi k -
        (consVecVel u k i / consVecMass u k) • consVecMassFDeriv k).smulRight
        (consVecMomentum u k) +
      consVecVel u k i • consVecMomentumFDeriv k +
      ((p k (consVecRho hK u k) - consVecRho hK u k * p' k (consVecRho hK u k)) •
        consVecAlphaFDeriv k + p' k (consVecRho hK u k) • consVecMassFDeriv k).smulRight e
  have hflux_term : ∀ k : Fin K, HasFDerivAt
      (fun x ↦ (consVecMomentum x k i / consVecMass x k) • consVecMomentum x k +
        (consVecAlpha hK x k * p k (consVecRho hK x k)) • e) (Lflux k) u := by
    intro k
    have hm := consVecMass_pos_of_mem hu k
    have hα := consVecAlpha_pos_of_mem hu k
    have hρ := consVecRho_pos_of_mem hu k
    have hkin := (hasFDerivAt_div_clm (hasFDerivAt_momentumCoord u k i)
      (hasFDerivAt_consVecMass u k) hm.ne').smul (hasFDerivAt_consVecMomentum u k)
    have hpcomp := (hp k (consVecRho hK u k) hρ).comp_hasFDerivAt u (hasFDerivAt_consVecRho hK hu k)
    have hpres := ((hasFDerivAt_consVecAlpha hK u k).mul hpcomp).smul_const e
    refine (hkin.add hpres).congr_fderiv (ContinuousLinearMap.ext fun dv ↦ ?_)
    simp only [Lflux, Lqi, FunLike.coe_add, ContinuousLinearMap.smulRight_apply, FunLike.coe_sub,
      FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      consVecMassFDeriv_apply, consVecAlphaFDeriv_apply,
      consVecMomentumFDeriv_apply, consVecVel_def, consVecRho_def]
    have hvel_i : ((consVecMass u k)⁻¹ • consVecMomentum u k) i =
        consVecMomentum u k i / consVecMass u k := by
      simp [div_eq_inv_mul]
    rw [hvel_i, add_comm ((consVecMomentum u k i / consVecMass u k) • (dv.2 k).2) _]
    congr 1
    · congr 1
      · congr 1; field_simp [hm.ne']; ring
    · congr 1; field_simp [hα.ne']; ring
  have hflux : HasFDerivAt (baerNunziatoFlux hK p i)
      (ContinuousLinearMap.prod 0
        (ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.prod (Lqi k) (Lflux k))) u :=
    (hasFDerivAt_const _ u).prodMk
      (hasFDerivAt_pi.2 fun k ↦ (hasFDerivAt_momentumCoord u k i).prodMk (hflux_term k))
  let LF : Fin K → ConservativeVec K d →L[ℝ] ℝ := fun k ↦
    (-consVecVel u k i * consVecRho hK u k * p' k (consVecRho hK u k)) • consVecAlphaFDeriv k +
      (consVecVel u k i * (p' k (consVecRho hK u k) - ‖consVecVel u k‖ ^ 2)) •
        consVecMassFDeriv k +
      (h k (consVecRho hK u k) + p k (consVecRho hK u k) / consVecRho hK u k +
        ‖consVecVel u k‖ ^ 2 / 2) • Lqi k +
      consVecVel u k i • ((innerSL ℝ (consVecVel u k)).comp (consVecMomentumFDeriv k))
  have hF_term : ∀ k : Fin K, HasFDerivAt
      (fun x ↦ consVecMass x k * consVecVel x k i *
        (h k (consVecRho hK x k) + p k (consVecRho hK x k) / consVecRho hK x k +
          ‖consVecVel x k‖ ^ 2 / 2)) (LF k) u := by
    intro k
    have hm := consVecMass_pos_of_mem hu k
    have hα := consVecAlpha_pos_of_mem hu k
    have hρ := consVecRho_pos_of_mem hu k
    have heq : ∀ᶠ x in 𝓝 u,
        consVecMass x k * consVecVel x k i *
          (h k (consVecRho hK x k) + p k (consVecRho hK x k) / consVecRho hK x k +
            ‖consVecVel x k‖ ^ 2 / 2) =
          consVecMomentum x k i *
            (h k (consVecRho hK x k) + p k (consVecRho hK x k) / consVecRho hK x k) +
          consVecMomentum x k i * ‖consVecMomentum x k‖ ^ 2 / (2 * consVecMass x k ^ 2) := by
      filter_upwards [(isOpen_physicalConservativeDomain hK).mem_nhds hu] with x hx
      have hmx := consVecMass_pos_of_mem hx k
      have hvel : consVecMass x k * consVecVel x k i = consVecMomentum x k i := by
        rw [consVecVel_def]; simp [hmx.ne']
      have hnorm : ‖consVecVel x k‖ ^ 2 = ‖consVecMomentum x k‖ ^ 2 / consVecMass x k ^ 2 := by
        rw [consVecVel_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hmx),
          mul_pow, inv_pow]
        ring
      rw [hvel, hnorm]; ring
    have hg := ((hh k (consVecRho hK u k) hρ).add
      ((hp k (consVecRho hK u k) hρ).div (hasDerivAt_id _) hρ.ne')).comp_hasFDerivAt
      u (hasFDerivAt_consVecRho hK hu k)
    have h1 := (hasFDerivAt_momentumCoord u k i).mul hg
    have h2 := hasFDerivAt_div_clm
      ((hasFDerivAt_momentumCoord u k i).mul (hasFDerivAt_consVecMomentum u k).norm_sq)
      ((hasFDerivAt_consVecMass u k).pow 2 |>.const_mul 2) (by positivity)
    refine ((h1.add h2).congr_of_eventuallyEq heq).congr_fderiv
      (ContinuousLinearMap.ext fun dv ↦ ?_)
    simp only [LF, Lqi, e, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
      ContinuousLinearMap.coe_comp, Function.comp_apply, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply, Pi.div_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.basisFun_inner, consVecMassFDeriv_apply, consVecAlphaFDeriv_apply,
      consVecMomentumFDeriv_apply, consVecVel_def, consVecRho_def, id_eq]
    have hvel_i : ((consVecMass u k)⁻¹ • consVecMomentum u k) i =
        (consVecMass u k)⁻¹ * consVecMomentum u k i := by simp
    have hnorm : ‖(consVecMass u k)⁻¹ • consVecMomentum u k‖ ^ 2 =
        ‖consVecMomentum u k‖ ^ 2 / consVecMass u k ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm), mul_pow, inv_pow]; ring
    have hinner : inner ℝ ((consVecMass u k)⁻¹ • consVecMomentum u k) (dv.2 k).2 =
        (consVecMass u k)⁻¹ * inner ℝ (consVecMomentum u k) (dv.2 k).2 :=
      real_inner_smul_left _ _ _
    rw [hvel_i, hnorm, hinner]
    set ρk := consVecMass u k / consVecAlpha hK u k
    have hρk_ne : ρk ≠ 0 := hρ.ne'
    have hρm : ρk * consVecAlpha hK u k = consVecMass u k := div_mul_cancel₀ _ hα.ne'
    field_simp [hm.ne', hα.ne', hρk_ne]
    rw [← hρm]; ring
  have hF : HasFDerivAt (entropyFluxGen hK h p i) (∑ k : Fin K, LF k) u :=
    (HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ hF_term k).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [entropyFluxGen])
  rw [hU.fderiv, hflux.fderiv, hF.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, zero_apply,
    Function.comp_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    consVecAlphaInitFDeriv_apply, innerSL_apply_apply,
    consVecMassFDeriv_apply, consVecMomentumFDeriv_apply, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add]
  have hterm_eq : ∀ k : Fin K,
      (h k (consVecRho hK u k) + p k (consVecRho hK u k) / consVecRho hK u k -
          ‖consVecVel u k‖ ^ 2 / 2) * Lqi k du +
        inner ℝ (consVecVel u k) (Lflux k du) =
      LF k du + p k (consVecRho hK u k) * consVecVel u k i * consVecAlphaFDeriv k du := by
    intro k
    simp only [Lflux, Lqi, LF, e, FunLike.coe_add, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.basisFun_inner, consVecMassFDeriv_apply, consVecMomentumFDeriv_apply]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      EuclideanSpace.inner_basisFun_real]
    have hvm : inner ℝ (consVecVel u k) (consVecMomentum u k) =
        consVecMass u k * ‖consVecVel u k‖ ^ 2 := by
      rw [← consVecMass_smul_vel hu k, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hvm]; field_simp [(consVecMass_pos_of_mem hu k).ne']; ring
  simp_rw [hterm_eq, Finset.sum_add_distrib]

/-- Exact Fréchet-derivative flux identity for the isothermal entropy–entropy flux pair,
exhibiting the volume-fraction variation term $\sum_k p_k v_{k,i} \, d\alpha_k$. -/
theorem isothermalEntropy_flux_fderiv_eq {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (i : Fin d) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (du : ConservativeVec K d) :
    fderiv ℝ (isothermalMathEntropy hK sg) u
        (fderiv ℝ (baerNunziatoFlux hK (fun k ↦ isothermalPressure (sg k)) i) u du) =
      fderiv ℝ (isothermalMathEntropyFlux hK sg i) u du +
        ∑ k : Fin K, isothermalPressure (sg k) (consVecRho hK u k) *
          consVecVel u k i * consVecAlphaFDeriv k du := by
  have hU : isothermalMathEntropy (d := d) hK sg =
      entropyGen hK (fun k ↦ isothermalSpecificFreeEnergy (sg k)) := rfl
  have hF_ev : isothermalMathEntropyFlux hK sg i =ᶠ[𝓝 u]
      entropyFluxGen hK (fun k ↦ isothermalSpecificFreeEnergy (sg k))
        (fun k ↦ isothermalPressure (sg k)) i := by
    filter_upwards [(isOpen_physicalConservativeDomain hK).mem_nhds hu] with x hx
    simp only [isothermalMathEntropyFlux_def, entropyFluxGen]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [isothermalSpecificFreeEnergy_def,
      isothermalInternalEnergy_sub_Tref_mul_entropy_add_pressure_div
        (sg k) (consVecRho_pos_of_mem hx k)]
  have hp : ∀ k, ∀ ρ > 0,
      HasDerivAt (isothermalPressure (sg k)) (isothermalSoundSpeed (sg k) ^ 2) ρ := by
    intro k ρ _
    have hfun : isothermalPressure (sg k) =
        fun r ↦ isothermalSoundSpeed (sg k) ^ 2 * r - (sg k).pi :=
      funext (isothermalPressure_def (sg k))
    rw [hfun]
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id ρ).const_mul (isothermalSoundSpeed (sg k) ^ 2)).sub_const (sg k).pi
  rw [hU, hF_ev.fderiv_eq]
  exact entropyGen_flux_fderiv_aux hK
    (fun k _ hρ ↦ hasDerivAt_isothermalSpecificFreeEnergy (sg k) hρ) hp i hu du

/-- Exact Fréchet-derivative flux identity for a general barotropic entropy–entropy flux pair. -/
theorem barotropicEntropy_flux_fderiv_eq {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (i : Fin d) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (du : ConservativeVec K d) :
    fderiv ℝ (barotropicMathEntropy hK eos) u
        (fderiv ℝ (baerNunziatoFlux hK (fun k ↦ (eos k).pressure) i) u du) =
      fderiv ℝ (barotropicMathEntropyFlux hK eos i) u du +
        ∑ k : Fin K, (eos k).pressure (consVecRho hK u k) *
          consVecVel u k i * consVecAlphaFDeriv k du :=
  entropyGen_flux_fderiv_aux hK (fun k ρ hρ ↦ (eos k).hasDerivAt_internalEnergy ρ hρ)
    (fun k ρ hρ ↦ (eos k).hasDerivAt_pressure ρ hρ) i hu du

/-- Exact Fréchet-derivative flux identity for the isentropic stiffened-gas entropy–entropy flux
pair. -/
theorem isentropicEntropy_flux_fderiv_eq {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (p0 T0 : Fin K → ℝ)
    (hp0 : ∀ k, 0 < p0 k + (sg k).pi) (hT0 : ∀ k, 0 < T0 k)
    (i : Fin d) {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK)
    (du : ConservativeVec K d) :
    fderiv ℝ (isentropicMathEntropy hK sg p0 T0) u
        (fderiv ℝ (baerNunziatoFlux hK (fun k ↦ isentropicPressure (sg k) (p0 k) (T0 k)) i) u du) =
      fderiv ℝ (isentropicMathEntropyFlux hK sg p0 T0 i) u du +
        ∑ k : Fin K, isentropicPressure (sg k) (p0 k) (T0 k) (consVecRho hK u k) *
          consVecVel u k i * consVecAlphaFDeriv k du :=
  barotropicEntropy_flux_fderiv_eq hK
    (fun k ↦ isentropicStiffenedGasEos (sg k) (p0 k) (T0 k) (hp0 k) (hT0 k)) i hu du

/-! ### Phasic and full quasi-conservative entropy–entropy flux compatibility -/

/-- For fixed-volume-fraction variations (`du.1 = 0`), the general barotropic entropy satisfies
exact flux compatibility with the conservative flux Jacobian. -/
theorem barotropicEntropy_flux_compatibility_phasic {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (i : Fin d) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) {du : ConservativeVec K d} (hdu : du.1 = 0) :
    fderiv ℝ (barotropicMathEntropy hK eos) u
        (fderiv ℝ (baerNunziatoFlux hK (fun k ↦ (eos k).pressure) i) u du) =
      fderiv ℝ (barotropicMathEntropyFlux hK eos i) u du := by
  rw [barotropicEntropy_flux_fderiv_eq hK eos i hu du]
  have hzero : ∀ k : Fin K, consVecAlphaFDeriv k du = 0 := fun k ↦ by
    rw [consVecAlphaFDeriv_apply, hdu, map_zero]
  simp [hzero]

/-- For fixed-volume-fraction variations (`du.1 = 0`), the isothermal entropy satisfies exact flux
compatibility with the conservative flux Jacobian. -/
theorem isothermalEntropy_flux_compatibility_phasic {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (i : Fin d) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) {du : ConservativeVec K d} (hdu : du.1 = 0) :
    fderiv ℝ (isothermalMathEntropy hK sg) u
        (fderiv ℝ (baerNunziatoFlux hK (fun k ↦ isothermalPressure (sg k)) i) u du) =
      fderiv ℝ (isothermalMathEntropyFlux hK sg i) u du := by
  rw [isothermalEntropy_flux_fderiv_eq hK sg i hu du]
  have hzero : ∀ k : Fin K, consVecAlphaFDeriv k du = 0 := fun k ↦ by
    rw [consVecAlphaFDeriv_apply, hdu, map_zero]
  simp [hzero]

/-- For fixed-volume-fraction variations (`du.1 = 0`), the isentropic stiffened-gas entropy
satisfies exact flux compatibility with the conservative flux Jacobian. -/
theorem isentropicEntropy_flux_compatibility_phasic {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (p0 T0 : Fin K → ℝ)
    (hp0 : ∀ k, 0 < p0 k + (sg k).pi) (hT0 : ∀ k, 0 < T0 k)
    (i : Fin d) {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK)
    {du : ConservativeVec K d} (hdu : du.1 = 0) :
    fderiv ℝ (isentropicMathEntropy hK sg p0 T0) u
        (fderiv ℝ (baerNunziatoFlux hK (fun k ↦ isentropicPressure (sg k) (p0 k) (T0 k)) i) u du) =
      fderiv ℝ (isentropicMathEntropyFlux hK sg p0 T0 i) u du :=
  barotropicEntropy_flux_compatibility_phasic hK
    (fun k ↦ isentropicStiffenedGasEos (sg k) (p0 k) (T0 k) (hp0 k) (hT0 k)) i hu hdu

private theorem entropyGen_nonCons_fderiv_aux {K d : ℕ} (hK : 2 ≤ K) {h p : Fin K → ℝ → ℝ}
    (hh : ∀ k, ∀ ρ > 0, HasDerivAt (h k) (p k ρ / ρ ^ 2) ρ)
    (P : Fin K → Fin K → ℝ) (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK)
    (du : ConservativeVec K d) :
    fderiv ℝ (entropyGen hK h) u (baerNunziatoNonCons P VI i du) =
      -(∑ k : Fin K, p k (consVecRho hK u k) * VI i * consVecAlphaFDeriv k du) +
        ∑ k : Fin K, consVecVel u k i *
          ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * consVecAlphaFDeriv l du := by
  have hU := hasFDerivAt_entropyGen hK hh hu
  rw [hU.fderiv, baerNunziatoNonCons_apply]
  simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
    Function.comp_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    consVecAlphaInitFDeriv_apply, consVecMassFDeriv_apply, consVecMomentumFDeriv_apply,
    innerSL_apply_apply, mul_zero, zero_add, inner_smul_right, EuclideanSpace.inner_basisFun_real]
  congr 1
  · have hsum := sum_alphaFDeriv_mul hK (fun k ↦ -p k (consVecRho hK u k) * VI i) du
    have hlhs : -(∑ k : Fin K, p k (consVecRho hK u k) * VI i * consVecAlphaFDeriv k du) =
        ∑ k : Fin K, (-p k (consVecRho hK u k) * VI i) * consVecAlphaFDeriv k du := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlhs, hsum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  · refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact action of the barotropic entropy gradient on the non-conservative spatial operator
$\mathbf{G}_i(\mathbf{u}) \, d\mathbf{u}$. -/
theorem barotropicEntropy_nonCons_fderiv_eq {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (P : Fin K → Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (du : ConservativeVec K d) :
    fderiv ℝ (barotropicMathEntropy hK eos) u (baerNunziatoNonCons P VI i du) =
      -(∑ k : Fin K, (eos k).pressure (consVecRho hK u k) * VI i * consVecAlphaFDeriv k du) +
        ∑ k : Fin K, consVecVel u k i *
          ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * consVecAlphaFDeriv l du :=
  entropyGen_nonCons_fderiv_aux hK (fun k ρ hρ ↦ (eos k).hasDerivAt_internalEnergy ρ hρ)
    P VI i hu du

/-- Exact action of the isothermal entropy gradient on the non-conservative spatial operator
$\mathbf{G}_i(\mathbf{u}) \, d\mathbf{u}$. -/
theorem isothermalEntropy_nonCons_fderiv_eq {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (P : Fin K → Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK) (du : ConservativeVec K d) :
    fderiv ℝ (isothermalMathEntropy hK sg) u (baerNunziatoNonCons P VI i du) =
      -(∑ k : Fin K,
          isothermalPressure (sg k) (consVecRho hK u k) * VI i * consVecAlphaFDeriv k du) +
        ∑ k : Fin K, consVecVel u k i *
          ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * consVecAlphaFDeriv l du :=
  entropyGen_nonCons_fderiv_aux hK
    (fun k _ hρ ↦ hasDerivAt_isothermalSpecificFreeEnergy (sg k) hρ) P VI i hu du

/-- Exact action of the isentropic stiffened-gas entropy gradient on the non-conservative spatial
operator $\mathbf{G}_i(\mathbf{u}) \, d\mathbf{u}$. -/
theorem isentropicEntropy_nonCons_fderiv_eq {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (p0 T0 : Fin K → ℝ)
    (hp0 : ∀ k, 0 < p0 k + (sg k).pi) (hT0 : ∀ k, 0 < T0 k)
    (P : Fin K → Fin K → ℝ) (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    {u : ConservativeVec K d} (hu : u ∈ physicalConservativeDomain hK)
    (du : ConservativeVec K d) :
    fderiv ℝ (isentropicMathEntropy hK sg p0 T0) u (baerNunziatoNonCons P VI i du) =
      -(∑ k : Fin K, isentropicPressure (sg k) (p0 k) (T0 k) (consVecRho hK u k) *
          VI i * consVecAlphaFDeriv k du) +
        ∑ k : Fin K, consVecVel u k i *
          ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * consVecAlphaFDeriv l du :=
  barotropicEntropy_nonCons_fderiv_eq hK
    (fun k ↦ isentropicStiffenedGasEos (sg k) (p0 k) (T0 k) (hp0 k) (hT0 k)) P VI i hu du

private theorem nonCons_cancel_closure {K d : ℕ} (hK : 2 ≤ K)
    (p β : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hP : ∀ k l, l ≠ k → P k l = β k * p l + p k * (1 - β k))
    (hVI : VI = ∑ k : Fin K, β k • v k) (du : ConservativeVec K d) :
    -(∑ k : Fin K, p k * VI i * consVecAlphaFDeriv k du) +
        ∑ k : Fin K, v k i *
          ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * consVecAlphaFDeriv l du =
      -(∑ k : Fin K, p k * v k i * consVecAlphaFDeriv k du) := by
  have hsum_dα : ∑ l : Fin K, consVecAlphaFDeriv l du = 0 := sum_consVecAlphaFDeriv hK du
  have hinner : ∀ k : Fin K,
      ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * consVecAlphaFDeriv l du =
        β k * (∑ l : Fin K, p l * consVecAlphaFDeriv l du) - p k * consVecAlphaFDeriv k du := by
    intro k
    have hcongr : ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * consVecAlphaFDeriv l du =
        ∑ l ∈ Finset.univ.erase k,
          (β k * (p l * consVecAlphaFDeriv l du) + p k * (1 - β k) * consVecAlphaFDeriv l du) := by
      rw [← Finset.filter_ne']
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hP k l (Finset.mem_filter.1 hl).2]; ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_erase_eq_sub (Finset.mem_univ k),
      Finset.sum_erase_eq_sub (Finset.mem_univ k), hsum_dα]
    ring
  have hVI_i : VI i = ∑ k : Fin K, β k * v k i := by
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i) hVI
    simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
  have hterm1 : (∑ k : Fin K, v k i * (β k * ∑ l : Fin K, p l * consVecAlphaFDeriv l du)) =
      (∑ k : Fin K, β k * v k i) * ∑ l : Fin K, p l * consVecAlphaFDeriv l du := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm0 : (∑ k : Fin K, p k * VI i * consVecAlphaFDeriv k du) =
      VI i * ∑ l : Fin K, p l * consVecAlphaFDeriv l du := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm2 : (∑ k : Fin K, v k i * (p k * consVecAlphaFDeriv k du)) =
      ∑ k : Fin K, p k * v k i * consVecAlphaFDeriv k du :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hterm1, hterm0, hterm2, hVI_i]; ring

/-- Full quasi-conservative entropy–entropy flux compatibility for a general barotropic mixture
under the entropy-conserving interfacial pressure closure. -/
theorem barotropicEntropy_flux_compatibility {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (β : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK)
    (hP : ∀ k l, l ≠ k →
      P k l = β k * (eos l).pressure (consVecRho hK u l) +
        (eos k).pressure (consVecRho hK u k) * (1 - β k))
    (hVI : VI = ∑ k : Fin K, β k • consVecVel u k) (du : ConservativeVec K d) :
    fderiv ℝ (barotropicMathEntropy hK eos) u
        (fderiv ℝ (baerNunziatoFlux hK (fun k ↦ (eos k).pressure) i) u du +
          baerNunziatoNonCons P VI i du) =
      fderiv ℝ (barotropicMathEntropyFlux hK eos i) u du := by
  rw [map_add, barotropicEntropy_flux_fderiv_eq hK eos i hu du,
    barotropicEntropy_nonCons_fderiv_eq hK eos P VI i hu du,
    nonCons_cancel_closure hK (fun k ↦ (eos k).pressure (consVecRho hK u k)) β P
      (consVecVel u) VI i hP hVI du]
  ring

/-- Full quasi-conservative entropy–entropy flux compatibility for an isothermal stiffened-gas
mixture under the entropy-conserving interfacial pressure closure. -/
theorem isothermalEntropy_flux_compatibility {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (β : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK)
    (hP : ∀ k l, l ≠ k →
      P k l = β k * isothermalPressure (sg l) (consVecRho hK u l) +
        isothermalPressure (sg k) (consVecRho hK u k) * (1 - β k))
    (hVI : VI = ∑ k : Fin K, β k • consVecVel u k) (du : ConservativeVec K d) :
    fderiv ℝ (isothermalMathEntropy hK sg) u
        (fderiv ℝ (baerNunziatoFlux hK (fun k ↦ isothermalPressure (sg k)) i) u du +
          baerNunziatoNonCons P VI i du) =
      fderiv ℝ (isothermalMathEntropyFlux hK sg i) u du := by
  rw [map_add, isothermalEntropy_flux_fderiv_eq hK sg i hu du,
    isothermalEntropy_nonCons_fderiv_eq hK sg P VI i hu du,
    nonCons_cancel_closure hK (fun k ↦ isothermalPressure (sg k) (consVecRho hK u k)) β P
      (consVecVel u) VI i hP hVI du]
  ring

/-- Full quasi-conservative entropy–entropy flux compatibility for an isentropic stiffened-gas
mixture under the entropy-conserving interfacial pressure closure. -/
theorem isentropicEntropy_flux_compatibility {K d : ℕ} (hK : 2 ≤ K)
    (sg : Fin K → StiffenedGasParams) (p0 T0 : Fin K → ℝ)
    (hp0 : ∀ k, 0 < p0 k + (sg k).pi) (hT0 : ∀ k, 0 < T0 k)
    (β : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (i : Fin d) {u : ConservativeVec K d}
    (hu : u ∈ physicalConservativeDomain hK)
    (hP : ∀ k l, l ≠ k →
      P k l = β k * isentropicPressure (sg l) (p0 l) (T0 l) (consVecRho hK u l) +
        isentropicPressure (sg k) (p0 k) (T0 k) (consVecRho hK u k) * (1 - β k))
    (hVI : VI = ∑ k : Fin K, β k • consVecVel u k) (du : ConservativeVec K d) :
    fderiv ℝ (isentropicMathEntropy hK sg p0 T0) u
        (fderiv ℝ (baerNunziatoFlux hK (fun k ↦ isentropicPressure (sg k) (p0 k) (T0 k)) i) u du +
          baerNunziatoNonCons P VI i du) =
      fderiv ℝ (isentropicMathEntropyFlux hK sg p0 T0 i) u du :=
  barotropicEntropy_flux_compatibility hK
    (fun k ↦ isentropicStiffenedGasEos (sg k) (p0 k) (T0 k) (hp0 k) (hT0 k))
    β P VI i hu hP hVI du

/-! ### Pure-flux compatibility counterexamples on volume-fraction variations -/

/-- Counterexample showing that pure-flux compatibility fails for the isothermal entropy on a
non-trivial volume-fraction variation when the non-conservative operator is omitted. -/
theorem not_isothermalEntropy_pure_flux_compatibility :
    ∃ (sg : Fin 2 → StiffenedGasParams) (u du : ConservativeVec 2 1),
      u ∈ physicalConservativeDomain (by decide : 2 ≤ 2) ∧
      fderiv ℝ (isothermalMathEntropy (by decide : 2 ≤ 2) sg) u
        (fderiv ℝ (baerNunziatoFlux (by decide : 2 ≤ 2)
          (fun k ↦ isothermalPressure (sg k)) 0) u du) ≠
      fderiv ℝ (isothermalMathEntropyFlux (by decide : 2 ≤ 2) sg 0) u du := by
  let sg : Fin 2 → StiffenedGasParams := ![table1VaporParams, table1LiquidParams]
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let u : ConservativeVec 2 1 :=
    (fun _ ↦ (1 / 2 : ℝ), fun k ↦ if k.val = 0 then (1 / 2, e0) else (1 / 2, 0))
  let du : ConservativeVec 2 1 := (fun _ ↦ (1 : ℝ), fun _ ↦ (0, 0))
  have hu : u ∈ physicalConservativeDomain (by decide : 2 ≤ 2) := by
    rw [mem_physicalConservativeDomain_iff, consVecAlpha_eq_extendAlpha,
      isSaturated_extendAlpha_iff]
    refine ⟨⟨fun l ↦ by fin_cases l; norm_num, by simp [u]; norm_num⟩, fun k ↦ ?_⟩
    fin_cases k <;> simp [u, consVecMass_def]
  refine ⟨sg, u, du, hu, ?_⟩
  rw [isothermalEntropy_flux_fderiv_eq (by decide : 2 ≤ 2) sg 0 hu du]
  intro heq
  have hsum_zero : ∑ k : Fin 2, isothermalPressure (sg k) (consVecRho (by decide) u k) *
      consVecVel u k 0 * consVecAlphaFDeriv k du = 0 := by linarith
  have hα0 : consVecAlpha (by decide : 2 ≤ 2) u 0 = 1 / 2 := by
    rw [consVecAlpha_def]; simpa [u] using extendAlpha_castSucc (by decide : 2 ≤ 2) u.1 0
  have hρ0 : consVecRho (by decide : 2 ≤ 2) u 0 = 1 := by
    rw [consVecRho_def, hα0]; simp [u, consVecMass_def]
  have hv0 : consVecVel u 0 0 = 2 := by
    rw [consVecVel_def]; simp [u, e0, consVecMass_def, consVecMomentum_def]
  have hv1 : consVecVel u 1 0 = 0 := by
    rw [consVecVel_def]; simp [u, consVecMomentum_def]
  have hdα0 : consVecAlphaFDeriv (0 : Fin 2) du = 1 := by
    rw [consVecAlphaFDeriv_apply, extendAlphaFDeriv_apply]; simp [du]
  have hpi : table1VaporParams.pi = 0 := rfl
  have hp0 : isothermalPressure (sg 0) 1 = isothermalSoundSpeed table1VaporParams ^ 2 := by
    rw [show sg 0 = table1VaporParams from rfl, isothermalPressure_def, hpi]; ring
  rw [Fin.sum_univ_two, hρ0, hv0, hv1, hdα0, hp0] at hsum_zero
  have hc_pos : 0 < isothermalSoundSpeed table1VaporParams ^ 2 :=
    sq_pos_of_pos (isothermalSoundSpeed_pos table1VaporParams)
  linarith

/-- Counterexample showing that pure-flux compatibility fails for the isentropic stiffened-gas
entropy on a non-trivial volume-fraction variation when the non-conservative operator is
omitted. -/
theorem not_isentropicEntropy_pure_flux_compatibility :
    ∃ (sg : Fin 2 → StiffenedGasParams) (p0 T0 : Fin 2 → ℝ)
      (_ : ∀ k, 0 < p0 k + (sg k).pi) (_ : ∀ k, 0 < T0 k)
      (u du : ConservativeVec 2 1),
      u ∈ physicalConservativeDomain (by decide : 2 ≤ 2) ∧
      fderiv ℝ (isentropicMathEntropy (by decide : 2 ≤ 2) sg p0 T0) u
        (fderiv ℝ (baerNunziatoFlux (by decide : 2 ≤ 2)
          (fun k ↦ isentropicPressure (sg k) (p0 k) (T0 k)) 0) u du) ≠
      fderiv ℝ (isentropicMathEntropyFlux (by decide : 2 ≤ 2) sg p0 T0 0) u du := by
  let sg : Fin 2 → StiffenedGasParams := ![table1VaporParams, table1LiquidParams]
  let p0 : Fin 2 → ℝ := fun _ ↦ 70182.4
  let T0 : Fin 2 → ℝ := fun _ ↦ 363.15
  have hpi : table1VaporParams.pi = 0 := rfl
  have hp0 : ∀ k, 0 < p0 k + (sg k).pi := fun k ↦ by
    fin_cases k
    · change 0 < (70182.4 : ℝ) + table1VaporParams.pi
      rw [hpi]; norm_num
    · change 0 < (70182.4 : ℝ) + table1LiquidParams.pi
      linarith [table1LiquidParams.pi_nonneg]
  have hT0 : ∀ k, 0 < T0 k := fun _ ↦ by norm_num [T0]
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let u : ConservativeVec 2 1 :=
    (fun _ ↦ (1 / 2 : ℝ), fun k ↦ if k.val = 0 then (1 / 2, e0) else (1 / 2, 0))
  let du : ConservativeVec 2 1 := (fun _ ↦ (1 : ℝ), fun _ ↦ (0, 0))
  have hu : u ∈ physicalConservativeDomain (by decide : 2 ≤ 2) := by
    rw [mem_physicalConservativeDomain_iff, consVecAlpha_eq_extendAlpha,
      isSaturated_extendAlpha_iff]
    refine ⟨⟨fun l ↦ by fin_cases l; norm_num, by simp [u]; norm_num⟩, fun k ↦ ?_⟩
    fin_cases k <;> simp [u, consVecMass_def]
  refine ⟨sg, p0, T0, hp0, hT0, u, du, hu, ?_⟩
  rw [isentropicEntropy_flux_fderiv_eq (by decide : 2 ≤ 2) sg p0 T0 hp0 hT0 0 hu du]
  intro heq
  have hsum_zero : ∑ k : Fin 2,
      isentropicPressure (sg k) (p0 k) (T0 k) (consVecRho (by decide) u k) *
        consVecVel u k 0 * consVecAlphaFDeriv k du = 0 := by linarith
  have hα0 : consVecAlpha (by decide : 2 ≤ 2) u 0 = 1 / 2 := by
    rw [consVecAlpha_def]; simpa [u] using extendAlpha_castSucc (by decide : 2 ≤ 2) u.1 0
  have hρ0 : consVecRho (by decide : 2 ≤ 2) u 0 = 1 := by
    rw [consVecRho_def, hα0]; simp [u, consVecMass_def]
  have hv0 : consVecVel u 0 0 = 2 := by
    rw [consVecVel_def]; simp [u, e0, consVecMass_def, consVecMomentum_def]
  have hv1 : consVecVel u 1 0 = 0 := by
    rw [consVecVel_def]; simp [u, consVecMomentum_def]
  have hdα0 : consVecAlphaFDeriv (0 : Fin 2) du = 1 := by
    rw [consVecAlphaFDeriv_apply, extendAlphaFDeriv_apply]; simp [du]
  have hp_val : isentropicPressure (sg 0) (p0 0) (T0 0) 1 =
      isentropicCoeffA table1VaporParams 70182.4 363.15 := by
    rw [show sg 0 = table1VaporParams from rfl, show p0 0 = 70182.4 from rfl,
      show T0 0 = 363.15 from rfl, isentropicPressure_def, hpi, Real.one_rpow]; ring
  rw [Fin.sum_univ_two, hρ0, hv0, hv1, hdα0, hp_val] at hsum_zero
  have hA_pos : 0 < isentropicCoeffA table1VaporParams 70182.4 363.15 :=
    isentropicCoeffA_pos table1VaporParams (hp0 0) (hT0 0)
  linarith

end EntropyFluxPairs

end Papers.arxiv_2407_06919
