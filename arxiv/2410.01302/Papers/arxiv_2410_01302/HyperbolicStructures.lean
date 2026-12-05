module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01302.HyperbolicModuli
public import Papers.arxiv_2410_01302.VirasoroOrbitClassification
public import Papers.arxiv_2410_01302.VirasoroStabilisers
public import Papers.arxiv_2410_01302.VirasoroZoo

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Glued Hyperbolic Structures, Moduli Spaces $\mathcal{M}_{\sigma,n_0}(S)$, and Table 1 (§5.4–5.5)

Formalization of §5.4–§5.5, the Main Statement, and Table 1 (`tab:main_statement`,
`main.tex:4255–4557`) of Blau and Youmans (`arXiv:2410.01302v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **§5.4 (`main.tex:4255–4485`)**: Interior model geometries (`BulkModelKind`, `bulkModelConn`,
  `bulkModelGauge`, `bulkModelMap`, `pureGauge_bulkModelGauge`), gauge-theoretic bulk gluing data
  (`BulkGluingData`) covering all four §5.4 cases (standard orbits, degenerate $n$-fold branched
  covers, exotic orbits I including orientation-reversed cusps, and exotic orbits II), and explicit
  $n$-sheeted covering identities (`deg_covering_sheets`, `exoticHyp_covering_sheets`,
  `exoticPar_covering_sheets`, `exoticHyp_sheet_period`, `exoticPar_sheet_period`).
- **§5.5 (`sub:modp`, `main.tex:4491–4557`)**: Genuine glued hyperbolic-structure carrier
  (`HyperbolicStructureOnS`) with asymptotic $(\mathbb{H}, \mathrm{PSL}(2,\mathbb{R}))$-atlas,
  Fefferman–Graham metric, and boundary projective structure; global rigidity
  (`hyperbolicStructureSetoid_iff_potential_eq`); moduli spaces `HyperbolicModuliSpace`,
  `HyperbolicModuliSpaceOf`, and `HyperbolicModuliOfType`; canonical explicit equivalences
  `hyperbolicModuliEquivOrbit`, `hyperbolicModuliEquivFGMetrics`,
  `hyperbolicModuliEquivBoundaryProj`, `hyperbolicModuliEquivDiffQuot`,
  `hyperbolicModuliEquivLiftQuot`, and `hyperbolicModuliOfTypeEquivOrbit`.
- **Singularity classification, Main Statement, and Table 1**: `SingularityType`,
  `orbitSingularityType`, `orbitSingularityType_matches_bulkModel`,
  `main_statement_coadjoint_orbit_isomorphism`, `main_statement_orbitType`,
  `table_1_hyperbolic_moduli_summary`, and unconditional non-vacuity witness
  `nonvacuity_hyperbolicStructures_and_mainStatement`.
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open Matrix.SpecialLinearGroup (ellipticModel hyperbolicModel parabolicLowerModel swapConj mapGL)
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane

/-! ### Private Helpers -/

private noncomputable def hillBasisCastH {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂)
    (Ψ : ODE.HillBasis L₁) : ODE.HillBasis L₂ where
  ψ₁ := Ψ.ψ₁
  ψ₂ := Ψ.ψ₂
  contDiff_ψ₁ := Ψ.contDiff_ψ₁
  contDiff_ψ₂ := Ψ.contDiff_ψ₂
  hill_ψ₁ x := hL ▸ Ψ.hill_ψ₁ x
  hill_ψ₂ x := hL ▸ Ψ.hill_ψ₂ x
  wronskian_eq_one := Ψ.wronskian_eq_one

private lemma wronskianMatrix_hillBasisCastH {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂)
    (Ψ : ODE.HillBasis L₁) (x : ℝ) :
    ODE.wronskianMatrix (hillBasisCastH hL Ψ) x = ODE.wronskianMatrix Ψ x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ODE.wronskianMatrix_zero_zero, ODE.wronskianMatrix_zero_one,
      ODE.wronskianMatrix_one_zero, ODE.wronskianMatrix_one_one, hillBasisCastH]

private lemma monodromyMatrix_hillBasisCastH {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂)
    (Ψ : ODE.HillBasis L₁) (T : ℝ) :
    (hillBasisCastH hL Ψ).monodromyMatrix T = Ψ.monodromyMatrix T := by
  simp only [ODE.HillBasis.monodromyMatrix_def, wronskianMatrix_hillBasisCastH]

private lemma hillGaugeField_hillBasisCastH {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂)
    (Ψ : ODE.HillBasis L₁) (p : ℝ × ℝ) :
    hillGaugeField (hillBasisCastH hL Ψ) p = hillGaugeField Ψ p := by
  rw [hillGaugeField_def, hillGaugeField_def, wronskianMatrix_hillBasisCastH]

private lemma uniformisationMap_hillBasisCastH {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂)
    (Ψ : ODE.HillBasis L₁) (p : ℝ × ℝ) :
    uniformisationMap (hillBasisCastH hL Ψ) p = uniformisationMap Ψ p := by
  rw [uniformisationMap_def, uniformisationMap_def, hillGaugeField_hillBasisCastH]

private lemma psl_neg_one_pow_mul_H (n : ℕ) (M : SL(2, ℝ)) :
    (((-1 : SL(2, ℝ)) ^ n * M : SL(2, ℝ)) : PSL(2, ℝ)) = (M : PSL(2, ℝ)) := by
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, one_mul]
  · rw [ho.neg_one_pow, neg_one_mul, Matrix.ProjectiveSpecialLinearGroup.mk_neg]

private lemma differentiableAt_hillGaugeField_rho {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun r ↦ (hillGaugeField Ψ (r, p.2) : Matrix (Fin 2) (Fin 2) ℝ)) p.1 := by
  have he : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (r / 2)) p.1 :=
    ((hasDerivAt_id' p.1).div_const 2).exp.differentiableAt
  have hen : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (-(r / 2))) p.1 :=
    ((hasDerivAt_id' p.1).div_const 2).neg.exp.differentiableAt
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [hillGaugeField_00] using he.mul_const (Ψ.ψ₁ p.2)
  · simpa [hillGaugeField_01] using hen.mul_const (deriv Ψ.ψ₁ p.2)
  · simpa [hillGaugeField_10] using he.mul_const (Ψ.ψ₂ p.2)
  · simpa [hillGaugeField_11] using hen.mul_const (deriv Ψ.ψ₂ p.2)

private lemma differentiableAt_hillGaugeField_phi {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun φ ↦ (hillGaugeField Ψ (p.1, φ) : Matrix (Fin 2) (Fin 2) ℝ)) p.2 := by
  have h1 := (Ψ.contDiff_ψ₁.differentiable (by simp)).differentiableAt (x := p.2)
  have hd1 := ((contDiff_infty_iff_deriv.mp Ψ.contDiff_ψ₁).2.differentiable
    (by simp)).differentiableAt (x := p.2)
  have h2 := (Ψ.contDiff_ψ₂.differentiable (by simp)).differentiableAt (x := p.2)
  have hd2 := ((contDiff_infty_iff_deriv.mp Ψ.contDiff_ψ₂).2.differentiable
    (by simp)).differentiableAt (x := p.2)
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [hillGaugeField_00] using h1.const_mul (Real.exp (p.1 / 2))
  · simpa [hillGaugeField_01] using hd1.const_mul (Real.exp (-(p.1 / 2)))
  · simpa [hillGaugeField_10] using h2.const_mul (Real.exp (p.1 / 2))
  · simpa [hillGaugeField_11] using hd2.const_mul (Real.exp (-(p.1 / 2)))

private lemma differentiableAt_negCuspGaugeField_rho (p : ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun r ↦ (negCuspGaugeField (r, p.2) : Matrix (Fin 2) (Fin 2) ℝ)) p.1 := by
  have he : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (r / 2)) p.1 :=
    ((hasDerivAt_id' p.1).div_const 2).exp.differentiableAt
  have hen : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (-(r / 2))) p.1 :=
    ((hasDerivAt_id' p.1).div_const 2).neg.exp.differentiableAt
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [negCuspGaugeField_00] using he.const_mul (Real.sqrt (2 * Real.pi))
  · simp [negCuspGaugeField_01]
  · simpa [negCuspGaugeField_10] using he.const_mul (-p.2 / Real.sqrt (2 * Real.pi))
  · simpa [negCuspGaugeField_11] using hen.div_const (Real.sqrt (2 * Real.pi))

private lemma differentiableAt_negCuspGaugeField_phi (p : ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun φ ↦ (negCuspGaugeField (p.1, φ) : Matrix (Fin 2) (Fin 2) ℝ)) p.2 := by
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [negCuspGaugeField_00, negCuspGaugeField_01, negCuspGaugeField_11]
  simpa [negCuspGaugeField_10] using
    (((differentiableAt_id.neg).div_const (Real.sqrt (2 * Real.pi))).mul_const
      (Real.exp (p.1 / 2)))

private lemma negCuspGaugeField_add_period (p : ℝ × ℝ) :
    negCuspGaugeField (p.1, p.2 + 2 * Real.pi) =
      parabolicLowerModel (-1) * negCuspGaugeField p := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.two_pi_pos
  fin_cases i <;> fin_cases j <;>
    simp [negCuspGaugeField_00, negCuspGaugeField_01, negCuspGaugeField_10, negCuspGaugeField_11]
  field_simp [hsqrt]
  rw [show (Real.sqrt 2) ^ 2 = 2 by norm_num, Real.sq_sqrt Real.pi_pos.le]

private lemma contDiff_and_periodic_of_mem_coadjointOrbit {L L' : ℝ → ℝ}
    (hcd : ContDiff ℝ ∞ L) (hper : Function.Periodic L (2 * Real.pi))
    (hL' : L' ∈ coadjointOrbit L) :
    ContDiff ℝ ∞ L' ∧ Function.Periodic L' (2 * Real.pi) := by
  obtain ⟨f, rfl⟩ := mem_coadjointOrbit_iff.mp hL'
  exact ⟨(coadjointPullbackBasis (ODE.canonicalHillBasis L hcd) f).contDiff_potential,
    by rw [virasoroAct_def]; exact Dynamics.periodic_virasoroCoadjointAction (1 / 2) f hper⟩

private lemma exoticPar_neg_pi_mul_lt_one_H {s : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : s = 1 ∨ s = -1) :
    -(Real.pi * n) < s * 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases hs with rfl | rfl <;> nlinarith [Real.pi_gt_three]

private lemma exoticParPotDeformed_one_eq_H (s : ℝ) (n : ℕ) :
    exoticParPotDeformed s 1 n = exoticParPot s n :=
  funext fun φ ↦ by simp [exoticParPotDeformed_apply, exoticParPot_apply]

private noncomputable def orbitModelBasis : (τ : OrbitType) → ODE.HillBasis (orbitRep τ)
  | .deg n hn => hillBasisCastH (orbitRep_deg n hn).symm (degBasis n hn)
  | .ell α n₀ hα =>
      hillBasisCastH (orbitRep_ell α n₀ hα).symm
        (ellBasis α n₀ (add_pos_of_pos_of_nonneg hα.1 (Nat.cast_nonneg n₀)))
  | .hypStd ℓ hℓ => hillBasisCastH (orbitRep_hypStd ℓ hℓ).symm (hypStdBasis ℓ hℓ)
  | .hypExotic ℓ n hn hℓ =>
      hillBasisCastH (orbitRep_hypExotic ℓ n hn hℓ).symm (smoothExoticHypBasis ℓ n hn hℓ)
  | .parStd => hillBasisCastH orbitRep_parStd.symm parStdBasis
  | .parExotic s n hn hs =>
      hillBasisCastH ((exoticParPotDeformed_one_eq_H s n).trans (orbitRep_parExotic s n hn hs).symm)
        (exoticParBasis s 1 n hn (exoticPar_neg_pi_mul_lt_one_H hn hs))

/-! ### 1. Bulk Model Geometries & §5.4 Gauge-Theoretic Bulk Gluing -/

/-- Prototypical interior hyperbolic geometries used in the §5.4 bulk-gluing construction
(`main.tex:4255–4343`): the smooth hyperbolic disc ($L_0 = 1/4$), elliptic deficit cone
($L_0 = \alpha^2 / 4$, $\alpha \in (0, 1)$), standard hyperbolic funnel ($L_0 = -\ell^2 / 4$,
$\ell > 0$), standard parabolic cusp ($L_0 = 0$), and orientation-reversed cusp $A_-(0)$. -/
inductive BulkModelKind where
  | disc
  | cone (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
  | funnel (ℓ : ℝ) (hℓ : 0 < ℓ)
  | cusp
  | negCusp

/-- Flat interior $\mathrm{SL}(2,\mathbb{R})$ connection $A(L_0)$ (or $A_-(0)$ for `negCusp`)
associated to each `BulkModelKind` (`main.tex:4255–4321`). -/
noncomputable def bulkModelConn : BulkModelKind → ConnForm
  | .disc => fgConn (fun _ ↦ (1 : ℝ) / 4)
  | .cone α _ => fgConn (fun _ ↦ α ^ 2 / 4)
  | .funnel ℓ _ => fgConn (fun _ ↦ -(ℓ ^ 2 / 4))
  | .cusp => fgConn (fun _ ↦ 0)
  | .negCusp => fgNegCuspConn

@[simp] theorem bulkModelConn_disc :
    bulkModelConn .disc = fgConn (fun _ ↦ (1 : ℝ) / 4) := by rfl
@[simp] theorem bulkModelConn_cone (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    bulkModelConn (.cone α hα) = fgConn (fun _ ↦ α ^ 2 / 4) := by rfl
@[simp] theorem bulkModelConn_funnel (ℓ : ℝ) (hℓ : 0 < ℓ) :
    bulkModelConn (.funnel ℓ hℓ) = fgConn (fun _ ↦ -(ℓ ^ 2 / 4)) := by rfl
@[simp] theorem bulkModelConn_cusp : bulkModelConn .cusp = fgConn (fun _ ↦ 0) := by rfl
@[simp] theorem bulkModelConn_negCusp : bulkModelConn .negCusp = fgNegCuspConn := by rfl

/-- Pure-gauge $\mathrm{SL}(2,\mathbb{R})$ field $g_{L_0}$ (or $g_-(0)$ for `negCusp`) generating
`bulkModelConn m` (`main.tex:4255–4321`). -/
noncomputable def bulkModelGauge : BulkModelKind → (ℝ × ℝ → SL(2, ℝ))
  | .disc => hillGaugeField (degBasis 1 le_rfl)
  | .cone α hα => hillGaugeField (ellBasis α 0 (by simpa using hα.1))
  | .funnel ℓ hℓ => hillGaugeField (hypStdBasis ℓ hℓ)
  | .cusp => hillGaugeField parStdBasis
  | .negCusp => negCuspGaugeField

@[simp] theorem bulkModelGauge_disc :
    bulkModelGauge .disc = hillGaugeField (degBasis 1 le_rfl) := by rfl
@[simp] theorem bulkModelGauge_cone (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    bulkModelGauge (.cone α hα) = hillGaugeField (ellBasis α 0 (by simpa using hα.1)) := by rfl
@[simp] theorem bulkModelGauge_funnel (ℓ : ℝ) (hℓ : 0 < ℓ) :
    bulkModelGauge (.funnel ℓ hℓ) = hillGaugeField (hypStdBasis ℓ hℓ) := by rfl
@[simp] theorem bulkModelGauge_cusp : bulkModelGauge .cusp = hillGaugeField parStdBasis := by rfl
@[simp] theorem bulkModelGauge_negCusp : bulkModelGauge .negCusp = negCuspGaugeField := by rfl

/-- Interior developing map $z_{L_0}(\rho, \varphi) = \mathrm{swapConj}(g_{L_0}(\rho, \varphi))
\cdot i \in \mathbb{H}$ for each bulk model geometry (`main.tex:4403–4406`). -/
noncomputable def bulkModelMap (m : BulkModelKind) (p : ℝ × ℝ) : UpperHalfPlane :=
  swapConj (bulkModelGauge m p) • UpperHalfPlane.I

theorem bulkModelMap_def (m : BulkModelKind) :
    bulkModelMap m = fun p ↦ swapConj (bulkModelGauge m p) • UpperHalfPlane.I := by rfl

@[simp] theorem bulkModelMap_apply (m : BulkModelKind) (p : ℝ × ℝ) :
    bulkModelMap m p = swapConj (bulkModelGauge m p) • UpperHalfPlane.I := by rfl

/-- Every bulk model gauge field satisfies the Maurer–Cartan equation
$g_{L_0}^{-1} dg_{L_0} = A(L_0)$ (`main.tex:4255–4321`). -/
theorem pureGauge_bulkModelGauge (m : BulkModelKind) :
    ConnForm.pureGauge (bulkModelGauge m) = bulkModelConn m := by
  cases m with
  | disc => rw [bulkModelGauge_disc, pureGauge_hillGaugeField, bulkModelConn_disc]
            congr 1; funext _; norm_num
  | cone α hα => rw [bulkModelGauge_cone, pureGauge_hillGaugeField, bulkModelConn_cone]
                 congr 1; funext _; simp
  | funnel ℓ hℓ => exact pureGauge_hillGaugeField (hypStdBasis ℓ hℓ)
  | cusp => exact pureGauge_hillGaugeField parStdBasis
  | negCusp => exact pureGauge_negCuspGaugeField

/-- For the four standard Fefferman–Graham interior models (disc, cone, funnel, cusp),
`bulkModelMap` coincides identically with `uniformisationMap` of the canonical Hill basis. -/
theorem bulkModelMap_eq_uniformisationMap (p : ℝ × ℝ) :
    bulkModelMap .disc p = uniformisationMap (degBasis 1 le_rfl) p ∧
    (∀ (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1),
      bulkModelMap (.cone α hα) p =
        uniformisationMap (ellBasis α 0 (by simpa using hα.1)) p) ∧
    (∀ (ℓ : ℝ) (hℓ : 0 < ℓ),
      bulkModelMap (.funnel ℓ hℓ) p = uniformisationMap (hypStdBasis ℓ hℓ) p) ∧
    bulkModelMap .cusp p = uniformisationMap parStdBasis p :=
  ⟨by rw [bulkModelMap_apply, uniformisationMap_def, bulkModelGauge_disc],
   fun α hα ↦ by rw [bulkModelMap_apply, uniformisationMap_def, bulkModelGauge_cone],
   fun ℓ hℓ ↦ by rw [bulkModelMap_apply, uniformisationMap_def, bulkModelGauge_funnel],
   by rw [bulkModelMap_apply, uniformisationMap_def, bulkModelGauge_cusp]⟩

private noncomputable def bulkModelMonodromy : BulkModelKind → SL(2, ℝ)
  | .disc => -1
  | .cone α _ => ellipticModel α
  | .funnel ℓ _ => hyperbolicModel ℓ
  | .cusp => parabolicLowerModel 1
  | .negCusp => parabolicLowerModel (-1)

private lemma bulkModelGauge_add_period (m : BulkModelKind) (p : ℝ × ℝ) :
    bulkModelGauge m (p.1, p.2 + 2 * Real.pi) = bulkModelMonodromy m * bulkModelGauge m p := by
  cases m with
  | disc => rw [bulkModelGauge_disc, hillGaugeField_add_period _ (fun _ ↦ rfl),
              monodromyMatrix_degBasis, pow_one]; rfl
  | cone α hα => rw [bulkModelGauge_cone, hillGaugeField_add_period _ (fun _ ↦ rfl),
                   monodromyMatrix_ellBasis, pow_zero, one_mul]; rfl
  | funnel ℓ hℓ => rw [bulkModelGauge_funnel, hillGaugeField_add_period _ (fun _ ↦ rfl),
                     monodromyMatrix_hypStdBasis]; rfl
  | cusp => rw [bulkModelGauge_cusp, hillGaugeField_add_period _ (fun _ ↦ rfl),
              monodromyMatrix_parStdBasis]; rfl
  | negCusp => exact negCuspGaugeField_add_period p

private lemma differentiableAt_bulkModelGauge_rho (m : BulkModelKind) (p : ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun r ↦ (bulkModelGauge m (r, p.2) : Matrix (Fin 2) (Fin 2) ℝ)) p.1 := by
  cases m <;> first | exact differentiableAt_hillGaugeField_rho _ p
                    | exact differentiableAt_negCuspGaugeField_rho p

private lemma differentiableAt_bulkModelGauge_phi (m : BulkModelKind) (p : ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun φ ↦ (bulkModelGauge m (p.1, φ) : Matrix (Fin 2) (Fin 2) ℝ)) p.2 := by
  cases m <;> first | exact differentiableAt_hillGaugeField_phi _ p
                    | exact differentiableAt_negCuspGaugeField_phi p

/-- Interior model geometry assigned to each Virasoro orbit type `τ : OrbitType` in §5.4
(`main.tex:4255–4343`). -/
noncomputable def orbitBulkModel : OrbitType → BulkModelKind
  | .deg _ _ => .disc
  | .ell α _ hα => .cone α hα
  | .hypStd ℓ hℓ => .funnel ℓ hℓ
  | .hypExotic ℓ _ _ hℓ => .funnel ℓ hℓ
  | .parStd => .cusp
  | .parExotic s _ _ _ => by classical exact if s = 1 then .cusp else .negCusp

@[simp] theorem orbitBulkModel_deg (n : ℕ) (hn : 1 ≤ n) :
    orbitBulkModel (.deg n hn) = .disc := by rfl
@[simp] theorem orbitBulkModel_ell (α : ℝ) (n₀ : ℕ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    orbitBulkModel (.ell α n₀ hα) = .cone α hα := by rfl
@[simp] theorem orbitBulkModel_hypStd (ℓ : ℝ) (hℓ : 0 < ℓ) :
    orbitBulkModel (.hypStd ℓ hℓ) = .funnel ℓ hℓ := by rfl
@[simp] theorem orbitBulkModel_hypExotic (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    orbitBulkModel (.hypExotic ℓ n hn hℓ) = .funnel ℓ hℓ := by rfl
@[simp] theorem orbitBulkModel_parStd : orbitBulkModel .parStd = .cusp := by rfl
@[simp] theorem orbitBulkModel_parExotic_pos (n : ℕ) (hn : 1 ≤ n) :
    orbitBulkModel (.parExotic 1 n hn (Or.inl rfl)) = .cusp := by simp [orbitBulkModel]
@[simp] theorem orbitBulkModel_parExotic_neg (n : ℕ) (hn : 1 ≤ n) :
    orbitBulkModel (.parExotic (-1) n hn (Or.inr rfl)) = .negCusp := by
  simp [orbitBulkModel, show (-1 : ℝ) ≠ 1 by norm_num]

/-- Sheet multiplicity (covering degree) $d(\tau) \ge 1$ of the §5.4 bulk gluing for `τ`:
$1$ for standard zero-winding / vacuum orbits and $n$ for $n$-sheeted covers (`main.tex:4263–4343`).
-/
def orbitCoverDeg : OrbitType → ℕ
  | .deg n _ => n
  | .ell _ n₀ _ => if n₀ = 0 then 1 else n₀
  | .hypStd _ _ => 1
  | .hypExotic _ n _ _ => n
  | .parStd => 1
  | .parExotic _ n _ _ => n

theorem one_le_orbitCoverDeg (τ : OrbitType) : 1 ≤ orbitCoverDeg τ := by
  cases τ with
  | deg n hn => exact hn
  | ell _ n₀ _ => dsimp [orbitCoverDeg]; split_ifs <;> omega
  | hypStd _ _ => exact le_rfl
  | hypExotic _ n hn _ => exact hn
  | parStd => exact le_rfl
  | parExotic _ n hn _ => exact hn

theorem orbitCoverDeg_eq_max_winding (τ : OrbitType) :
    orbitCoverDeg τ = max 1 (orbitWindingNumber τ) := by
  cases τ with
  | deg n hn => simp [orbitCoverDeg, hn]
  | ell _ n₀ _ => simp only [orbitCoverDeg, orbitWindingNumber_ell]; split_ifs <;> omega
  | hypStd _ _ => simp [orbitCoverDeg]
  | hypExotic _ n hn _ => simp [orbitCoverDeg, hn]
  | parStd => simp [orbitCoverDeg]
  | parExotic _ n hn _ => simp [orbitCoverDeg, hn]

/-- Gauge-theoretic bulk gluing data extending an asymptotic Fefferman–Graham connection
$A(L)$ with Hill basis $\Psi$ into an interior model geometry `model` (`main.tex:4250–4408`,
eq. (5.23)). -/
structure BulkGluingData (L : ℝ → ℝ) (Ψ : ODE.HillBasis L) where
  /-- Interior model geometry (`disc`, `cone`, `funnel`, `cusp`, or `negCusp`). -/
  model : BulkModelKind
  /-- Covering degree (sheet multiplicity) $d \ge 1$ of the asymptotic gluing. -/
  coverDeg : ℕ
  /-- Value coupling of the covering degree to the Hill winding number. -/
  coverDeg_eq : coverDeg = max 1 (hillWindingNumber Ψ)
  /-- Gluing gauge transformation $h_{L_0 L} : \mathbb{R}^2 \to \mathrm{SL}(2,\mathbb{R})$. -/
  gluingGauge : ℝ × ℝ → SL(2, ℝ)
  /-- Exact connection gluing $A(L_0)^{h_{L_0 L}} = A(L)$. -/
  gaugeTransform_eq : (bulkModelConn model).gaugeTransform gluingGauge = fgConn L
  /-- Single-valuedness ($2\pi$-periodicity) of $h_{L_0 L}$ in $\mathrm{PSL}(2,\mathbb{R})$. -/
  psl_periodic : ∀ p : ℝ × ℝ,
    ((gluingGauge (p.1, p.2 + 2 * Real.pi) : SL(2, ℝ)) : PSL(2, ℝ)) =
      ((gluingGauge p : SL(2, ℝ)) : PSL(2, ℝ))
  /-- Chart transition identity $z_L = (g_{L_0} h_{L_0 L} g_{L_0}^{-1}) \cdot z_{L_0}$
  in $\mathrm{PSL}(2,\mathbb{R})$ (`main.tex:4404–4405`, eq. (5.23)). -/
  chart_transition : ∀ p : ℝ × ℝ,
    uniformisationMap Ψ p =
      ((swapConj (bulkModelGauge model p * gluingGauge p * (bulkModelGauge model p)⁻¹) :
        SL(2, ℝ)) : PSL(2, ℝ)) • bulkModelMap model p

theorem BulkGluingData.coverDeg_pos {L : ℝ → ℝ} {Ψ : ODE.HillBasis L}
    (g : BulkGluingData L Ψ) : 1 ≤ g.coverDeg :=
  g.coverDeg_eq ▸ le_max_left 1 _

private noncomputable def mkBulkGluingData (m : BulkModelKind)
    {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (hper : Function.Periodic L (2 * Real.pi))
    (hmon : (Ψ.monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
      (bulkModelMonodromy m : PSL(2, ℝ))) : BulkGluingData L Ψ where
  model := m
  coverDeg := max 1 (hillWindingNumber Ψ)
  coverDeg_eq := rfl
  gluingGauge p := (bulkModelGauge m p)⁻¹ * hillGaugeField Ψ p
  gaugeTransform_eq := by
    rw [← pureGauge_bulkModelGauge m, ← pureGauge_hillGaugeField Ψ]
    exact gaugeTransform_pureGauge_inv_mul (bulkModelGauge m) (hillGaugeField Ψ)
      (differentiableAt_bulkModelGauge_rho m) (differentiableAt_bulkModelGauge_phi m)
      (differentiableAt_hillGaugeField_rho Ψ) (differentiableAt_hillGaugeField_phi Ψ)
  psl_periodic p := by
    rw [bulkModelGauge_add_period m p, hillGaugeField_add_period Ψ hper p, _root_.mul_inv_rev]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmon, mul_assoc]
    rw [← mul_assoc ((bulkModelMonodromy m : PSL(2, ℝ))⁻¹), inv_mul_cancel, one_mul]
  chart_transition p := by
    rw [UpperHalfPlane.pslMk_smul, mul_inv_cancel_left, bulkModelMap_apply, ← mul_smul, ← map_mul,
      mul_assoc, inv_mul_cancel, mul_one, uniformisationMap_def]

private lemma psl_monodromyMatrix_orbitModelBasis_eq_bulkModel (τ : OrbitType) :
    ((orbitModelBasis τ).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
      (bulkModelMonodromy (orbitBulkModel τ) : PSL(2, ℝ)) := by
  cases τ with
  | deg n hn =>
      dsimp only [orbitModelBasis, orbitBulkModel, bulkModelMonodromy]
      rw [monodromyMatrix_hillBasisCastH, monodromyMatrix_degBasis]; simp
  | ell α n₀ hα =>
      dsimp only [orbitModelBasis, orbitBulkModel, bulkModelMonodromy]
      rw [monodromyMatrix_hillBasisCastH, monodromyMatrix_ellBasis, psl_neg_one_pow_mul_H]
  | hypStd ℓ hℓ =>
      dsimp only [orbitModelBasis, orbitBulkModel, bulkModelMonodromy]
      rw [monodromyMatrix_hillBasisCastH, monodromyMatrix_hypStdBasis]
  | hypExotic ℓ n hn hℓ =>
      dsimp only [orbitModelBasis, orbitBulkModel, bulkModelMonodromy]
      rw [monodromyMatrix_hillBasisCastH, psl_monodromyMatrix_smoothExoticHypBasis]
  | parStd =>
      dsimp only [orbitModelBasis, orbitBulkModel, bulkModelMonodromy]
      rw [monodromyMatrix_hillBasisCastH, monodromyMatrix_parStdBasis]
  | parExotic s n hn hs =>
      dsimp only [orbitModelBasis]
      rw [monodromyMatrix_hillBasisCastH, psl_monodromyMatrix_exoticParBasis, mul_one]
      rcases hs with rfl | rfl <;>
        simp [orbitBulkModel_parExotic_pos, orbitBulkModel_parExotic_neg, bulkModelMonodromy]

/-- Gauge-theoretic bulk gluing across all four §5.4 cases (`main.tex:4255–4343`): every potential
$L$ in the Virasoro coadjoint orbit of `orbitRep τ` admits a Hill basis $\Psi$ with matching
$\mathrm{PSL}(2,\mathbb{R})$ monodromy and an explicit `BulkGluingData L Ψ` gluing $A(L)$ to
`orbitBulkModel τ` with covering degree `orbitCoverDeg τ`. -/
theorem exists_basis_and_bulkGluingData_of_orbitType (τ : OrbitType) (L : ℝ → ℝ)
    (hL : L ∈ coadjointOrbit (orbitRep τ)) :
    ∃ (Ψ : ODE.HillBasis L) (g : BulkGluingData L Ψ),
      g.model = orbitBulkModel τ ∧ g.coverDeg = orbitCoverDeg τ := by
  obtain ⟨f, hf⟩ := mem_coadjointOrbit_iff.mp hL
  let Φ : ODE.HillBasis L := hillBasisCastH hf (coadjointPullbackBasis (orbitModelBasis τ) f)
  have hper : Function.Periodic L (2 * Real.pi) := by
    rw [← hf, virasoroAct_def]
    exact Dynamics.periodic_virasoroCoadjointAction (1 / 2) f (periodic_orbitRep τ)
  have hmon : (Φ.monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
      (bulkModelMonodromy (orbitBulkModel τ) : PSL(2, ℝ)) := by
    dsimp [Φ]
    rw [monodromyMatrix_hillBasisCastH,
      monodromyMatrix_coadjointPullbackBasis (orbitModelBasis τ) (periodic_orbitRep τ) f,
      psl_monodromyMatrix_orbitModelBasis_eq_bulkModel τ]
  refine ⟨Φ, mkBulkGluingData (orbitBulkModel τ) Φ hper hmon, rfl, ?_⟩
  have hw : hillWindingNumber Φ = orbitWindingNumber τ := by
    rw [hillWindingNumber_eq_of_mem_coadjointOrbit (periodic_orbitRep τ) hL (orbitBasis τ) Φ,
      hillWindingNumber_orbitBasis]
  change max 1 (hillWindingNumber Φ) = orbitCoverDeg τ
  rw [hw, ← orbitCoverDeg_eq_max_winding]

/-- Change-of-basis form of §5.4 bulk gluing (`main.tex:4258–4261`): for any Hill basis $\Psi$ of
$L \in \mathcal{O}_\tau$, there exists $S \in \mathrm{SL}(2,\mathbb{R})$ aligning the monodromy of
$S \cdot \Psi$ with the interior model so that $S \cdot \Psi$ admits `BulkGluingData`. -/
theorem exists_sl2_bulkGluingData_of_orbitType (τ : OrbitType) (L : ℝ → ℝ)
    (hL : L ∈ coadjointOrbit (orbitRep τ)) (Ψ : ODE.HillBasis L) :
    ∃ (S : SL(2, ℝ)) (g : BulkGluingData L (S • Ψ)),
      g.model = orbitBulkModel τ ∧ g.coverDeg = orbitCoverDeg τ := by
  obtain ⟨Φ, g, hm, hd⟩ := exists_basis_and_bulkGluingData_of_orbitType τ L hL
  obtain ⟨S, hS, -⟩ := ODE.existsUnique_smul_eq Ψ Φ
  cases hS
  exact ⟨S, g, hm, hd⟩

/-- Every smooth $2\pi$-periodic potential $L \in \mathfrak{vir}^*$ admits a Hill basis and
§5.4 gauge-theoretic bulk gluing data into an interior model geometry. -/
theorem exists_basis_and_bulkGluingData (L : VirDual) :
    ∃ Ψ : ODE.HillBasis L.1, Nonempty (BulkGluingData L.1 Ψ) := by
  obtain ⟨τ, hτ⟩ := virasoro_orbit_classification_complete L.1 L.2.1 L.2.2
  obtain ⟨Ψ, g, -, -⟩ := exists_basis_and_bulkGluingData_of_orbitType τ L.1 hτ
  exact ⟨Ψ, ⟨g⟩⟩

/-- Explicit $n$-sheeted covering gluing for degenerate orbits $(0, n)$ ($n \ge 1$) over the unit
disc $(0, 1)$ (`main.tex:4263–4290`, §5.4 Case 2): both the uniformisation map and the FG metric
descend via $(\rho, \varphi) \mapsto (\rho - \log n, n\varphi)$. -/
theorem deg_covering_sheets (n : ℕ) (hn : 1 ≤ n) (ρ φ : ℝ) :
    uniformisationMap (degBasis n hn) (ρ, φ) =
        uniformisationMap (degBasis 1 le_rfl) (ρ - Real.log n, (n : ℝ) * φ) ∧
      fgMetricGφφ (fun _ ↦ (n : ℝ) ^ 2 / 4) ρ φ =
        (n : ℝ) ^ 2 * fgMetricGφφ (fun _ ↦ 1 / 4) (ρ - Real.log n) ((n : ℝ) * φ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨UpperHalfPlane.ext ?_, ?_⟩
  · have h1 := coe_uniformisationMap_degBasis n hn (ρ - Real.log ((n : ℝ) / 2)) φ
    have h2 := coe_uniformisationMap_degBasis 1 le_rfl (ρ - Real.log ((n : ℝ) / 2)) ((n : ℝ) * φ)
    rw [sub_add_cancel] at h1
    have hshift : ρ - Real.log ((n : ℝ) / 2) + Real.log (((1 : ℕ) : ℝ) / 2) = ρ - Real.log n := by
      rw [Nat.cast_one, show ((n : ℝ) / 2) = n * (1 / 2) by ring,
        Real.log_mul hn0.ne' (by norm_num)]
      ring
    rw [hshift] at h2
    rw [h1, h2]
    simp only [Nat.cast_one, one_mul]
  · have hcov := fgMetricGφφ_covering n (by omega) (fun _ ↦ (1 : ℝ) / 4) ρ φ
    convert hcov using 2
    funext _; ring

/-- Explicit $2\pi / n$-sheet periodicity of the exotic hyperbolic FG metric $ds^2(L_{\ell,n})$
(`main.tex:4323–4343`, §5.4 Case 4). -/
theorem exoticHyp_sheet_period (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (ρ φ : ℝ) :
    fgMetricGφφ (smoothExoticHypPot ℓ n) ρ (φ + 2 * Real.pi / n) =
      fgMetricGφφ (smoothExoticHypPot ℓ n) ρ φ :=
  fgMetricGφφ_smoothExoticHypPot_periodic_div hℓ hn ρ φ

/-- Explicit $2\pi / n$-sheet periodicity of the exotic parabolic FG metric $ds^2(L_{s,n})$
(`main.tex:4323–4343`, §5.4 Case 4). -/
theorem exoticPar_sheet_period (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (ρ φ : ℝ) :
    fgMetricGφφ (exoticParPot s n) ρ (φ + 2 * Real.pi / n) =
      fgMetricGφφ (exoticParPot s n) ρ φ := by
  have heq : exoticParPot s n = exoticParPotDeformed s 1 n :=
    funext fun x ↦ by simp [exoticParPot_apply, exoticParPotDeformed_apply]
  rw [heq]
  exact fgMetricGφφ_exoticParPotDeformed_periodic_div s 1 hn ρ φ

private lemma hillAngleLift_add_period_hyp_H {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) {a : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmon : Ψ.monodromyMatrix (2 * Real.pi) = (-1 : SL(2, ℝ)) ^ m * hyperbolicModel a)
    (hzero : Ψ.ψ₁ (Real.pi / m) = 0) (hw : hillWindingNumber Ψ = m) :
    (∀ φ : ℝ, hillAngleLift Ψ (φ + 2 * Real.pi) =
        sl2AngleLift (hyperbolicModel a) (hillAngleLift Ψ φ) + (m : ℝ) * Real.pi) ∧
      Function.Surjective (hillAngleLift Ψ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨c, hc⟩ := hillAngleLift_add_period Ψ hper
  have hex : ∃ k₀ : ℤ, ∀ φ : ℝ, hillAngleLift Ψ (φ + 2 * Real.pi) =
      sl2AngleLift (hyperbolicModel a) (hillAngleLift Ψ φ) + (k₀ : ℝ) * Real.pi := by
    rcases Nat.even_or_odd m with he | ho
    · exact ⟨2 * c, fun φ ↦ by rw [hc φ, hmon, he.neg_one_pow, one_mul]; push_cast; ring⟩
    · obtain ⟨j, hj⟩ := sl2AngleLift_neg (hyperbolicModel a)
      exact ⟨1 + 2 * (j + c), fun φ ↦ by
        rw [hc φ, hmon, ho.neg_one_pow, neg_one_mul, hj]; push_cast; ring⟩
  obtain ⟨k₀, hadd⟩ := hex; set φ₀ := Real.pi / m
  have hcos : Real.cos (hillAngleLift Ψ φ₀) = 0 := by
    have h0 := hillBasis_ψ₁_eq_radius_mul_cos Ψ φ₀; rw [hzero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (hillRadius_pos Ψ φ₀).ne'
  obtain ⟨j, hj⟩ := Real.cos_eq_zero_iff.mp hcos
  have hfix : sl2AngleLift (hyperbolicModel a) (hillAngleLift Ψ φ₀) = hillAngleLift Ψ φ₀ := by
    rw [show hillAngleLift Ψ φ₀ = Real.pi / 2 + (j : ℝ) * Real.pi by linarith,
      sl2AngleLift_add_int_mul_pi, sl2AngleLift_hyperbolicModel_pi_div_two]
  have hstep (z : ℤ) : hillAngleLift Ψ (φ₀ + 2 * Real.pi * z) =
      hillAngleLift Ψ φ₀ + (z : ℝ) * ((k₀ : ℝ) * Real.pi) := by
    induction z using Int.induction_on with
    | zero => simp
    | succ r ih =>
        rw [show φ₀ + 2 * Real.pi * (((r : ℤ) + 1 : ℤ) : ℝ) =
            (φ₀ + 2 * Real.pi * (r : ℤ)) + 2 * Real.pi by push_cast; ring, hadd, ih]
        have h1 : hillAngleLift Ψ φ₀ + ((r : ℤ) : ℝ) * ((k₀ : ℝ) * Real.pi) =
            hillAngleLift Ψ φ₀ + (((r : ℤ) * k₀ : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [h1, sl2AngleLift_add_int_mul_pi, hfix]; push_cast; ring
    | pred r ih =>
        have h1 := hadd (φ₀ + 2 * Real.pi * ((-(r : ℤ) - 1 : ℤ) : ℝ))
        rw [show φ₀ + 2 * Real.pi * ((-(r : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi =
            φ₀ + 2 * Real.pi * (-(r : ℤ) : ℤ) by push_cast; ring, ih] at h1
        apply (strictMono_sl2AngleLift (hyperbolicModel a)).injective
        have h2 : hillAngleLift Ψ φ₀ + ((-(r : ℤ) - 1 : ℤ) : ℝ) * ((k₀ : ℝ) * Real.pi) =
            hillAngleLift Ψ φ₀ + (((-(r : ℤ) - 1) * k₀ : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [h2, sl2AngleLift_add_int_mul_pi, hfix]; push_cast at h1 ⊢; linarith
  have hlim (C : ℝ) : Tendsto (fun r : ℕ ↦ (C + (r : ℝ) * ((k₀ : ℝ) * Real.pi)) /
      ((r : ℝ) * Real.pi)) atTop (𝓝 (k₀ : ℝ)) := by
    have h0 : Tendsto (fun r : ℕ ↦ (C / Real.pi) / (r : ℝ) + (k₀ : ℝ)) atTop (𝓝 (0 + (k₀ : ℝ))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at h0; refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    field_simp [(Nat.cast_pos.mpr hr).ne', Real.pi_pos.ne']
  have hφ₀_le : φ₀ ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hm)
  have hrot : hillRotationNumber Ψ = (k₀ : ℝ) := by
    refine tendsto_nhds_unique (tendsto_hillRotationNumber_of_periodic Ψ hper)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (hlim (hillAngleLift Ψ φ₀ - hillAngleLift Ψ 0 - (k₀ : ℝ) * Real.pi))
        (hlim (hillAngleLift Ψ φ₀ - hillAngleLift Ψ 0)) ?_ ?_) <;>
      filter_upwards [eventually_ge_atTop 1] with r hr <;>
      refine div_le_div_of_nonneg_right ?_ (mul_pos (Nat.cast_pos.mpr hr) Real.pi_pos).le
    · have hle := (strictMono_hillAngleLift Ψ).monotone
        (show φ₀ + 2 * Real.pi * (((r - 1 : ℕ) : ℤ) : ℝ) ≤ 2 * Real.pi * r by
          rw [Int.cast_natCast, Nat.cast_sub hr, Nat.cast_one]; linarith [Real.pi_pos])
      rw [hstep (r - 1 : ℕ), Int.cast_natCast, Nat.cast_sub hr, Nat.cast_one] at hle; linarith
    · have hle := (strictMono_hillAngleLift Ψ).monotone
        (show 2 * Real.pi * r ≤ φ₀ + 2 * Real.pi * ((r : ℤ) : ℝ) by
          rw [Int.cast_natCast]; linarith [div_pos Real.pi_pos hm0])
      rw [hstep r, Int.cast_natCast] at hle; linarith
  have hk_eq : k₀ = (m : ℤ) := by
    have hnn : 0 ≤ (k₀ : ℝ) := hrot ▸ hillRotationNumber_nonneg_of_periodic Ψ hper
    have hfl : Nat.floor (k₀ : ℝ) = m := by rwa [← hrot, ← hillWindingNumber_def]
    rw [Nat.floor_eq_iff hnn] at hfl; norm_cast at hfl; omega
  subst hk_eq; refine ⟨by simpa using hadd, fun y ↦ ?_⟩
  have hmp : 0 < (m : ℝ) * Real.pi := mul_pos hm0 Real.pi_pos
  let z₁ : ℤ := ⌊(y - hillAngleLift Ψ φ₀) / ((m : ℝ) * Real.pi)⌋
  let z₂ : ℤ := ⌈(y - hillAngleLift Ψ φ₀) / ((m : ℝ) * Real.pi)⌉
  have h1 : (z₁ : ℝ) * ((m : ℝ) * Real.pi) ≤ y - hillAngleLift Ψ φ₀ :=
    (le_div_iff₀ hmp).mp (Int.floor_le _)
  have h2 : y - hillAngleLift Ψ φ₀ ≤ (z₂ : ℝ) * ((m : ℝ) * Real.pi) :=
    (div_le_iff₀ hmp).mp (Int.le_ceil _)
  have hz12 : (z₁ : ℝ) ≤ z₂ := by nlinarith
  exact intermediate_value_Icc
    (a := φ₀ + 2 * Real.pi * (z₁ : ℝ)) (b := φ₀ + 2 * Real.pi * (z₂ : ℝ))
    (by nlinarith [Real.pi_pos]) (contDiff_hillAngleLift Ψ).continuous.continuousOn
    ⟨by rw [hstep z₁]; norm_cast; linarith, by rw [hstep z₂]; norm_cast; linarith⟩ |>.imp
    fun _ hx ↦ hx.2

/-- Explicit $n$-fold covering gluing for exotic hyperbolic orbits $(\ell, n)$ ($n \ge 1$,
$\ell > 0$) over the $1$-sheeted exotic funnel $(\ell / n, 1)$ (`main.tex:4323–4343`, §5.4 Case 4):
the rescaled potential $n^2 L_{\ell/n, 1}^{\mathrm{sm}}(n\varphi)$ lies in the coadjoint orbit
$\mathcal{O}_{\ell, n}$, and both the uniformisation map and FG metric descend via
$(\rho, \varphi) \mapsto (\rho - \log n, n\varphi)$. -/
theorem exoticHyp_covering_sheets (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    let Φ₁ := smoothExoticHypBasis (ℓ / n) 1 le_rfl (div_pos hℓ (by positivity))
    let Φcov := coveringHillBasis n (by omega) Φ₁
    (fun φ ↦ (n : ℝ) ^ 2 * smoothExoticHypPot (ℓ / n) 1 ((n : ℝ) * φ)) ∈
        coadjointOrbit (smoothExoticHypPot ℓ n) ∧
      (∀ ρ φ : ℝ,
        uniformisationMap Φcov (ρ, φ) =
            uniformisationMap Φ₁ (ρ - Real.log n, (n : ℝ) * φ) ∧
          fgMetricGφφ (fun x ↦ (n : ℝ) ^ 2 * smoothExoticHypPot (ℓ / n) 1 ((n : ℝ) * x)) ρ φ =
            (n : ℝ) ^ 2 * fgMetricGφφ (smoothExoticHypPot (ℓ / n) 1)
              (ρ - Real.log n) ((n : ℝ) * φ)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hℓ' : 0 < ℓ / n := div_pos hℓ hn0
  set Φ₁ := smoothExoticHypBasis (ℓ / n) 1 le_rfl hℓ'
  set Φcov := coveringHillBasis n (by omega) Φ₁
  set Φₙ := smoothExoticHypBasis ℓ n hn hℓ
  refine ⟨?_, fun ρ φ ↦ ⟨uniformisationMap_coveringHillBasis n (by omega) Φ₁ ρ φ,
    fgMetricGφφ_covering n (by omega) (smoothExoticHypPot (ℓ / n) 1) ρ φ⟩⟩
  have ⟨hT₁, _⟩ :=
    hillAngleLift_add_period_hyp_H Φ₁ (periodic_smoothExoticHypPot (ℓ / n) le_rfl hℓ')
    le_rfl (monodromyMatrix_smoothExoticHypBasis (ℓ / n) 1 le_rfl hℓ')
    (smoothExoticHypBasis_ψ₁_pi_div (ℓ / n) 1 le_rfl hℓ')
    (hillWindingNumber_smoothExoticHypBasis (ℓ / n) 1 le_rfl hℓ')
  have ⟨hTₙ, hsurj⟩ := hillAngleLift_add_period_hyp_H Φₙ (periodic_smoothExoticHypPot ℓ hn hℓ) hn
    (monodromyMatrix_smoothExoticHypBasis ℓ n hn hℓ) (smoothExoticHypBasis_ψ₁_pi_div ℓ n hn hℓ)
    (hillWindingNumber_smoothExoticHypBasis ℓ n hn hℓ)
  have hhd (x : ℝ) : HasDerivAt (fun φ ↦ hillAngleLift Φcov φ - hillAngleLift Φ₁ ((n : ℝ) * φ))
      0 x := by
    refine ((hasDerivAt_hillAngleLift Φcov x).fun_sub
      ((hasDerivAt_hillAngleLift Φ₁ ((n : ℝ) * x)).comp
        x ((hasDerivAt_id' x).const_mul (n : ℝ)))).congr_deriv ?_
    simp only [Φcov, coveringHillBasis_ψ₁, coveringHillBasis_ψ₂, div_pow, Real.sq_sqrt hn0.le,
      ← add_div, inv_div]; ring
  have h0eq : hillAngleLift Φcov 0 = hillAngleLift Φ₁ 0 := by
    simp only [hillAngleLift_def, intervalIntegral.integral_same, add_zero, Φcov,
      coveringHillBasis_ψ₁, coveringHillBasis_ψ₂, mul_zero]
    have hmul : ((Φ₁.ψ₁ 0 / Real.sqrt n : ℝ) : ℂ) +
          Complex.I * ((Φ₁.ψ₂ 0 / Real.sqrt n : ℝ) : ℂ) =
        ((1 / Real.sqrt n : ℝ) : ℂ) * ((Φ₁.ψ₁ 0 : ℂ) + Complex.I * (Φ₁.ψ₂ 0 : ℂ)) := by
      push_cast; ring
    rw [hmul, Complex.arg_real_mul _ (div_pos one_pos (Real.sqrt_pos.mpr hn0))]
  have hcov (φ : ℝ) : hillAngleLift Φcov φ = hillAngleLift Φ₁ ((n : ℝ) * φ) := by
    have hc := is_const_of_deriv_eq_zero (fun x ↦ (hhd x).differentiableAt)
      (fun x ↦ (hhd x).deriv) φ 0
    simp only [mul_zero] at hc; linarith
  have hiter (r : ℕ) (x : ℝ) : hillAngleLift Φ₁ (x + 2 * Real.pi * r) =
      sl2AngleLift (hyperbolicModel ((r : ℝ) * (ℓ / n))) (hillAngleLift Φ₁ x) +
        (r : ℝ) * Real.pi := by
    induction r with
    | zero => simp [Matrix.SpecialLinearGroup.hyperbolicModel_zero, sl2AngleLift_one]
    | succ r ih =>
        rw [show x + 2 * Real.pi * ((r + 1 : ℕ) : ℝ) = (x + 2 * Real.pi * r) + 2 * Real.pi by
          push_cast; ring, hT₁, ih, Nat.cast_one, one_mul,
          show (r : ℝ) * Real.pi = ((r : ℤ) : ℝ) * Real.pi by norm_cast,
          sl2AngleLift_add_int_mul_pi, ← sl2AngleLift_hyperbolicModel_add]
        have heq : ℓ / n + (r : ℝ) * (ℓ / n) = ((r + 1 : ℕ) : ℝ) * (ℓ / n) := by push_cast; ring
        rw [heq]; push_cast; ring
  refine mem_coadjointOrbit_of_hillAngleLift_period_eq Φₙ Φcov
    (fun x ↦ sl2AngleLift (hyperbolicModel ℓ) x + (n : ℝ) * Real.pi) hsurj hTₙ fun φ ↦ ?_
  rw [hcov, hcov, show (n : ℝ) * (φ + 2 * Real.pi) = (n : ℝ) * φ + 2 * Real.pi * n by ring,
    hiter n ((n : ℝ) * φ), mul_div_cancel₀ _ hn0.ne']

/-- Explicit $n$-fold covering gluing for exotic parabolic orbits $(\pm, n)$ ($n \ge 1$) over the
$1$-sheeted exotic cusp $(\pm, 1)$ (`main.tex:4323–4343`, §5.4 Case 4): the deformed $1$-sheeted
potential $L_{s, 1/n, 1}$ lies in $\mathcal{O}_{s, 1}$, and both the uniformisation map and FG
metric descend via $(\rho, \varphi) \mapsto (\rho - \log n, n\varphi)$. -/
theorem exoticPar_covering_sheets (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hs : s = 1 ∨ s = -1)
    (hst : -(Real.pi * n) < s * 1) (hst1 : -(Real.pi * (1 : ℕ)) < s * (1 / (n : ℝ))) :
    exoticParPotDeformed s (1 / (n : ℝ)) 1 ∈ coadjointOrbit (exoticParPot s 1) ∧
    (∀ ρ φ : ℝ,
      uniformisationMap (exoticParBasis s 1 n hn hst) (ρ, φ) =
          uniformisationMap (exoticParBasis s (1 / (n : ℝ)) 1 le_rfl hst1)
            (ρ - Real.log n, (n : ℝ) * φ) ∧
        fgMetricGφφ (exoticParPot s n) ρ φ =
          (n : ℝ) ^ 2 * fgMetricGφφ (exoticParPotDeformed s (1 / (n : ℝ)) 1)
            (ρ - Real.log n) ((n : ℝ) * φ)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨exoticParPotDeformed_mem_coadjointOrbit_exoticParPot le_rfl hs (by positivity) hst1, ?_⟩
  set Ψ₁ := exoticParBasis s (1 / (n : ℝ)) 1 le_rfl hst1
  set Ψcov := coveringHillBasis n (by omega) Ψ₁
  set Ψₙ := exoticParBasis s 1 n hn hst
  have hden (φ : ℝ) : Real.sqrt ((1 : ℝ) / 2 + s * (1 / n) / (2 * Real.pi) *
      Real.cos ((n : ℝ) * φ / 2) ^ 2) * Real.sqrt n =
      Real.sqrt ((n : ℝ) / 2 + s * 1 / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) := by
    have hp := exoticParDenom_pos le_rfl hst1 ((n : ℝ) * φ)
    rw [exoticParDenom_apply, Nat.cast_one, one_mul] at hp
    rw [← Real.sqrt_mul hp.le]; congr 1; field_simp [hn0.ne', Real.pi_pos.ne']
  have hψ₁ : Ψcov.ψ₁ = Ψₙ.ψ₁ := funext fun φ ↦ by
    simp only [Ψcov, Ψ₁, Ψₙ, coveringHillBasis_ψ₁, exoticParBasis_ψ₁, Nat.cast_one, one_mul,
      div_div, hden φ]
  have hψ₂ : Ψcov.ψ₂ = Ψₙ.ψ₂ := funext fun φ ↦ by
    simp only [Ψcov, Ψ₁, Ψₙ, coveringHillBasis_ψ₂, exoticParBasis_ψ₂, Nat.cast_one, one_mul,
      div_div, hden φ]
    congr 1; field_simp [hn0.ne', Real.pi_pos.ne']
  have hpot : (fun x ↦ (n : ℝ) ^ 2 * exoticParPotDeformed s (1 / (n : ℝ)) 1 ((n : ℝ) * x)) =
      exoticParPotDeformed s 1 n := funext fun φ ↦ by
    rw [Ψcov.potential_eq φ, hψ₁, hψ₂, ← Ψₙ.potential_eq φ]
  have hcast : hillBasisCastH hpot Ψcov = Ψₙ := ODE.HillBasis.ext hψ₁ hψ₂
  exact fun ρ φ ↦ ⟨by rw [← hcast, uniformisationMap_hillBasisCastH]
                      exact uniformisationMap_coveringHillBasis n (by omega) Ψ₁ ρ φ,
    by rw [← exoticParPotDeformed_one_eq_H, ← hpot]
       exact fgMetricGφφ_covering n (by omega) (exoticParPotDeformed s (1 / (n : ℝ)) 1) ρ φ⟩

/-! ### 2. Glued Hyperbolic Structures & Moduli Spaces $\mathcal{M}_{\sigma, n_0}(S)$ (§5.5) -/

/-- A glued $(\mathbb{H}, \mathrm{PSL}(2,\mathbb{R}))$-hyperbolic structure on the cylinder
$S = \mathbb{R} \times S^1$ (`main.tex:4394–4408, 4491–4515`): an asymptotic Fefferman–Graham
potential $L \in \mathfrak{vir}^*$, a Wronskian-normalized Hill basis $\Psi$ determining the
developing map $z_\Psi$ and $(\mathbb{H}, \mathrm{PSL}(2,\mathbb{R}))$-atlas, and §5.4 bulk
gluing data extending $A(L)$ into an interior hyperbolic model geometry. -/
structure HyperbolicStructureOnS where
  /-- Asymptotic Hill potential $L \in \mathfrak{vir}^* = C^\infty(S^1)$. -/
  potential : VirDual
  /-- Wronskian-normalized Hill basis $\Psi$ for $L$. -/
  basis : ODE.HillBasis potential.1
  /-- §5.4 gauge-theoretic bulk gluing data into an interior model geometry. -/
  gluing : BulkGluingData potential.1 basis

/-- Asymptotic $(\mathbb{H}, \mathrm{PSL}(2,\mathbb{R}))$-`ChartedSpace` structure on
$S_{\mathrm{asymp}}(L)$ induced by `H : HyperbolicStructureOnS`. -/
@[instance_reducible] noncomputable def HyperbolicStructureOnS.asymptoticChartedSpace
    (H : HyperbolicStructureOnS) :
    ChartedSpace UpperHalfPlane (hypAsymptoticSet H.potential.1) :=
  hypAsymptoticChartedSpace H.basis H.potential.2.2

/-- The asymptotic atlas of `H : HyperbolicStructureOnS` carries the hyperbolic
$\mathrm{PSL}(2,\mathbb{R})$-groupoid structure. -/
theorem HyperbolicStructureOnS.hasGroupoid_asymptotic (H : HyperbolicStructureOnS) :
    let _ := H.asymptoticChartedSpace
    HasGroupoid (hypAsymptoticSet H.potential.1) (TauCeti.smulGroupoid PSL(2, ℝ) UpperHalfPlane) :=
  hasGroupoid_hypAsymptoticChartedSpace H.basis H.potential.2.2

/-- Asymptotic Fefferman–Graham hyperbolic metric $ds^2(L)$ of `H : HyperbolicStructureOnS`. -/
noncomputable def HyperbolicStructureOnS.fgMetric (H : HyperbolicStructureOnS) :
    ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fgMetricTensor H.potential.1

/-- Boundary projective developing map $F_\Psi : \mathbb{R} \to \mathbb{R}P^1$ obtained as the
$\rho \to \infty$ ideal-boundary limit of the developing map $z_\Psi$ (`main.tex:4092–4125`). -/
noncomputable def HyperbolicStructureOnS.boundaryDevelopingMap (H : HyperbolicStructureOnS) :
    {F : ℝ → OnePoint ℝ // IsProjStructureMap F} :=
  ⟨hillPrepotentialProj H.basis, isProjStructureMap_hillPrepotentialProj H.basis H.potential.2.2⟩

/-- Global boundary convergence $\lim_{\rho \to \infty} z_\Psi(\rho, \varphi) = F_\Psi(\varphi)$
in `OnePoint ℂ` linking the bulk hyperbolic structure to `H.boundaryDevelopingMap`. -/
theorem HyperbolicStructureOnS.tendsto_boundaryDevelopingMap (H : HyperbolicStructureOnS)
    (φ : ℝ) :
    Tendsto (fun ρ ↦ (((uniformisationMap H.basis (ρ, φ) : UpperHalfPlane) : ℂ) : OnePoint ℂ))
      atTop (𝓝 (OnePoint.map Complex.ofRealHom (H.boundaryDevelopingMap.1 φ))) :=
  tendsto_uniformisationMap_onePoint H.basis φ

/-- The projective Schwarzian of `H.boundaryDevelopingMap` recovers `H.potential`. -/
theorem HyperbolicStructureOnS.projectiveSchwarzian_boundaryDevelopingMap
    (H : HyperbolicStructureOnS) (φ : ℝ) :
    projectiveSchwarzian H.boundaryDevelopingMap.1 φ = H.potential.1 φ :=
  projectiveSchwarzian_hillPrepotentialProj H.basis φ

/-- `H.boundaryDevelopingMap` agrees with the canonical Hill-basis developing map of
`H.potential` up to global $\mathrm{PSL}(2,\mathbb{R})$ action. -/
theorem HyperbolicStructureOnS.boundaryDevelopingMap_eq_smul_canonical
    (H : HyperbolicStructureOnS) :
    ∃ M : PSL(2, ℝ), ∀ φ : ℝ,
      H.boundaryDevelopingMap.1 φ =
        M • hillPrepotentialProj (ODE.canonicalHillBasis H.potential.1 H.potential.2.1) φ :=
  (hillPrepotentialProj_eq_smul_iff_potential_eq
    (ODE.canonicalHillBasis H.potential.1 H.potential.2.1) H.basis).mpr rfl

/-- Induced projective $(\mathbb{R}P^1, \mathrm{PSL}(2,\mathbb{R}))$-structure class on the ideal
boundary $\partial_\infty S \cong S^1$, obtained directly as the projective equivalence class of the
boundary developing map `H.boundaryDevelopingMap` (`main.tex:4494–4498`). -/
noncomputable def HyperbolicStructureOnS.boundaryProj (H : HyperbolicStructureOnS) :
    Quotient projStructureSetoid :=
  Quotient.mk projStructureSetoid H.boundaryDevelopingMap

private lemma onePoint_map_ofRealHom_injective :
    Function.Injective (OnePoint.map Complex.ofRealHom) := by
  intro x y h
  cases x with
  | infty => cases y with
    | infty => rfl
    | coe b => simp only [OnePoint.map_infty, OnePoint.map_some] at h
               exact absurd h.symm (OnePoint.coe_ne_infty _)
  | coe a => cases y with
    | infty => simp only [OnePoint.map_infty, OnePoint.map_some] at h
               exact absurd h (OnePoint.coe_ne_infty _)
    | coe b => simp only [OnePoint.map_some] at h
               exact congrArg OnePoint.some (Complex.ofReal_injective (OnePoint.coe_injective h))

private lemma hyperbolicRel_iff_potential_eq (H₁ H₂ : HyperbolicStructureOnS) :
    (∃ M : PSL(2, ℝ), ∀ ρ φ : ℝ,
      max (H₁.potential.1 φ) (H₂.potential.1 φ) < Real.exp (2 * ρ) →
        uniformisationMap H₂.basis (ρ, φ) = M • uniformisationMap H₁.basis (ρ, φ)) ↔
      H₁.potential = H₂.potential := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨S₀, rfl⟩ := QuotientGroup.mk_surjective M
    let S : SL(2, ℝ) := swapConj S₀
    have hsmul (ρ φ : ℝ) : ((S₀ : SL(2, ℝ)) : PSL(2, ℝ)) • uniformisationMap H₁.basis (ρ, φ) =
        uniformisationMap (S • H₁.basis) (ρ, φ) := by
      rw [uniformisationMap_smul, UpperHalfPlane.pslMk_smul,
        Matrix.SpecialLinearGroup.swapConj_swapConj]
    have hproj (φ : ℝ) : hillPrepotentialProj H₂.basis φ =
        ((S₀ : SL(2, ℝ)) : PSL(2, ℝ)) • hillPrepotentialProj H₁.basis φ := by
      have hexp : Tendsto (fun ρ : ℝ ↦ Real.exp (2 * ρ)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
      have hev : (fun ρ : ℝ ↦ (((uniformisationMap H₂.basis (ρ, φ) : UpperHalfPlane) : ℂ) :
            OnePoint ℂ)) =ᶠ[atTop] fun ρ : ℝ ↦
            (((uniformisationMap (S • H₁.basis) (ρ, φ) : UpperHalfPlane) : ℂ) : OnePoint ℂ) := by
        filter_upwards [hexp.eventually_gt_atTop (max (H₁.potential.1 φ) (H₂.potential.1 φ))]
          with ρ hρ
        rw [hM ρ φ hρ, hsmul ρ φ]
      have hpeq := onePoint_map_ofRealHom_injective <| tendsto_nhds_unique
        ((tendsto_uniformisationMap_onePoint H₂.basis φ).congr' hev)
        (tendsto_uniformisationMap_onePoint (S • H₁.basis) φ)
      rw [hpeq, hillPrepotentialProj_smul, Matrix.SpecialLinearGroup.swapConj_swapConj,
        OnePoint.pslMk_smul]; rfl
    exact Subtype.ext ((hillPrepotentialProj_eq_smul_iff_potential_eq H₁.basis H₂.basis).mp
      ⟨((S₀ : SL(2, ℝ)) : PSL(2, ℝ)), hproj⟩)
  · intro hpot
    have hL : H₁.potential.1 = H₂.potential.1 := congrArg Subtype.val hpot
    obtain ⟨S, hS, -⟩ := ODE.existsUnique_smul_eq (hillBasisCastH hL H₁.basis) H₂.basis
    refine ⟨((swapConj S : SL(2, ℝ)) : PSL(2, ℝ)), fun ρ φ _ ↦ ?_⟩
    rw [UpperHalfPlane.pslMk_smul, ← uniformisationMap_hillBasisCastH hL H₁.basis (ρ, φ),
      ← uniformisationMap_smul, hS]

/-- Geometric equivalence of glued hyperbolic structures on $S$: two structures are equivalent if
their developing uniformisation maps differ by a global $\mathrm{PSL}(2,\mathbb{R})$ isometry on
their common regular asymptotic region (`main.tex:4494–4515`). -/
def hyperbolicStructureSetoid : Setoid HyperbolicStructureOnS where
  r H₁ H₂ := ∃ M : PSL(2, ℝ), ∀ ρ φ : ℝ,
    max (H₁.potential.1 φ) (H₂.potential.1 φ) < Real.exp (2 * ρ) →
      uniformisationMap H₂.basis (ρ, φ) = M • uniformisationMap H₁.basis (ρ, φ)
  iseqv :=
    { refl := fun _ ↦ ⟨1, fun _ _ _ ↦ (one_smul _ _).symm⟩
      symm := fun h ↦ (hyperbolicRel_iff_potential_eq _ _).mpr
        ((hyperbolicRel_iff_potential_eq _ _).mp h).symm
      trans := fun h₁₂ h₂₃ ↦ (hyperbolicRel_iff_potential_eq _ _).mpr
        (((hyperbolicRel_iff_potential_eq _ _).mp h₁₂).trans
          ((hyperbolicRel_iff_potential_eq _ _).mp h₂₃)) }

/-- **Global Rigidity Theorem**: two glued hyperbolic structures on $S$ are
$\mathrm{PSL}(2,\mathbb{R})$-equivalent on their common asymptotic region if and only if they
induce the same Fefferman–Graham potential $L \in \mathfrak{vir}^*$. -/
theorem hyperbolicStructureSetoid_iff_potential_eq (H₁ H₂ : HyperbolicStructureOnS) :
    hyperbolicStructureSetoid.r H₁ H₂ ↔ H₁.potential = H₂.potential :=
  hyperbolicRel_iff_potential_eq H₁ H₂

/-- Equivalence of glued hyperbolic structures on $S$ is equivalent to
$\mathrm{PSL}(2,\mathbb{R})$-equivalence of their boundary projective developing maps. -/
theorem hyperbolicStructureSetoid_iff_boundaryDevelopingMap_equiv
    (H₁ H₂ : HyperbolicStructureOnS) :
    hyperbolicStructureSetoid.r H₁ H₂ ↔
      ∃ M : PSL(2, ℝ), ∀ φ : ℝ,
        H₂.boundaryDevelopingMap.1 φ = M • H₁.boundaryDevelopingMap.1 φ := by
  rw [hyperbolicStructureSetoid_iff_potential_eq, Subtype.ext_iff,
    ← hillPrepotentialProj_eq_smul_iff_potential_eq H₁.basis H₂.basis]
  rfl

/-- Total moduli space $\mathcal{M}(S)$ of glued hyperbolic structures on $S = \mathbb{R} \times
S^1$ modulo global $\mathrm{PSL}(2,\mathbb{R})$ equivalence. -/
abbrev HyperbolicModuliSpace : Type := Quotient hyperbolicStructureSetoid

/-- Canonical ideal-boundary map $\mathcal{M}(S) \to \mathrm{Proj}(S^1)$ sending a glued
hyperbolic structure to its induced boundary projective structure (`main.tex:4494–4498`). -/
noncomputable def boundaryProjMap : HyperbolicModuliSpace → Quotient projStructureSetoid :=
  Quotient.lift (fun H ↦ H.boundaryProj) fun H₁ H₂ h ↦ by
    have hpot : H₁.potential = H₂.potential :=
      (hyperbolicStructureSetoid_iff_potential_eq H₁ H₂).mp h
    apply projStructureQuotientEquivVirDual.injective
    apply Subtype.ext
    rw [HyperbolicStructureOnS.boundaryProj, HyperbolicStructureOnS.boundaryProj,
      projStructureQuotientEquivVirDual_mk, projStructureQuotientEquivVirDual_mk]
    funext φ
    rw [H₁.projectiveSchwarzian_boundaryDevelopingMap,
      H₂.projectiveSchwarzian_boundaryDevelopingMap, hpot]

@[simp] theorem boundaryProjMap_mk (H : HyperbolicStructureOnS) :
    boundaryProjMap ⟦H⟧ = H.boundaryProj := by rfl

theorem projStructureQuotientEquivVirDual_boundaryProjMap_mk (H : HyperbolicStructureOnS) :
    projStructureQuotientEquivVirDual (boundaryProjMap ⟦H⟧) = H.potential := by
  apply Subtype.ext
  rw [boundaryProjMap_mk, HyperbolicStructureOnS.boundaryProj, projStructureQuotientEquivVirDual_mk]
  exact funext H.projectiveSchwarzian_boundaryDevelopingMap

private noncomputable def hyperbolicStructureOfVirDual (L : VirDual) :
    HyperbolicStructureOnS :=
  let h := exists_basis_and_bulkGluingData L
  ⟨L, h.choose, Classical.choice h.choose_spec⟩

/-- Canonical bijection $\mathcal{M}(S) \simeq \mathrm{Proj}(S^1)$ whose forward map is
`boundaryProjMap` (`main.tex:4494–4515`). -/
noncomputable def hyperbolicModuliSpaceEquivProj :
    HyperbolicModuliSpace ≃ Quotient projStructureSetoid where
  toFun := boundaryProjMap
  invFun q := ⟦hyperbolicStructureOfVirDual (projStructureQuotientEquivVirDual q)⟧
  left_inv q := Quotient.inductionOn q fun H ↦ Quotient.sound <|
    (hyperbolicStructureSetoid_iff_potential_eq _ _).mpr <|
      (projStructureQuotientEquivVirDual_boundaryProjMap_mk H)
  right_inv q := projStructureQuotientEquivVirDual.injective <|
    projStructureQuotientEquivVirDual_boundaryProjMap_mk
      (hyperbolicStructureOfVirDual (projStructureQuotientEquivVirDual q))

@[simp] theorem hyperbolicModuliSpaceEquivProj_apply (q : HyperbolicModuliSpace) :
    hyperbolicModuliSpaceEquivProj q = boundaryProjMap q := by rfl

/-- Canonical bijection $\mathcal{M}(S) \simeq \mathfrak{vir}^*$ identifying the total moduli space
of glued hyperbolic structures with smooth $2\pi$-periodic Hill potentials. -/
noncomputable def hyperbolicModuliSpaceEquivVirDual : HyperbolicModuliSpace ≃ VirDual :=
  hyperbolicModuliSpaceEquivProj.trans projStructureQuotientEquivVirDual

theorem hyperbolicModuliSpaceEquivVirDual_apply (q : HyperbolicModuliSpace) :
    hyperbolicModuliSpaceEquivVirDual q = projStructureQuotientEquivVirDual (boundaryProjMap q) :=
  by rfl

@[simp] theorem hyperbolicModuliSpaceEquivVirDual_mk (H : HyperbolicStructureOnS) :
    hyperbolicModuliSpaceEquivVirDual ⟦H⟧ = H.potential :=
  projStructureQuotientEquivVirDual_boundaryProjMap_mk H

/-- Moduli space $\mathcal{M}_L(S)$ of glued hyperbolic structures on $S$ whose induced boundary
projective structure lies in the Virasoro coadjoint orbit $\mathcal{O}_L$ (`main.tex:4494–4515`).
-/
abbrev HyperbolicModuliSpaceOf (L : ℝ → ℝ) : Type :=
  { q : HyperbolicModuliSpace //
    (projStructureQuotientEquivVirDual (boundaryProjMap q)).1 ∈ coadjointOrbit L }

/-- Moduli space $\mathcal{M}_{\sigma, n_0}(S)$ of glued hyperbolic structures of type
`τ : OrbitType` (`main.tex:4494–4515`). -/
abbrev HyperbolicModuliOfType (τ : OrbitType) : Type :=
  HyperbolicModuliSpaceOf (orbitRep τ)

/-- Canonical isomorphism $\mathcal{M}_L(S) \simeq \mathcal{O}_L$
(`main.tex:4506–4514`, eq. (5.24)). -/
noncomputable def hyperbolicModuliEquivOrbit (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    HyperbolicModuliSpaceOf L ≃ coadjointOrbit L where
  toFun q := ⟨(projStructureQuotientEquivVirDual (boundaryProjMap q.1)).1, q.2⟩
  invFun L' :=
    let hL' := contDiff_and_periodic_of_mem_coadjointOrbit hcd hper L'.2
    ⟨hyperbolicModuliSpaceEquivVirDual.symm ⟨L'.1, hL'.1, hL'.2⟩, by
      change (hyperbolicModuliSpaceEquivVirDual
        (hyperbolicModuliSpaceEquivVirDual.symm ⟨L'.1, hL'.1, hL'.2⟩)).1 ∈ coadjointOrbit L
      rw [Equiv.apply_symm_apply]; exact L'.2⟩
  left_inv q := Subtype.ext <| by
    dsimp only
    exact hyperbolicModuliSpaceEquivVirDual.symm_apply_apply q.1
  right_inv L' := Subtype.ext <| by
    dsimp only
    change (hyperbolicModuliSpaceEquivVirDual
      (hyperbolicModuliSpaceEquivVirDual.symm ⟨L'.1, _⟩)).1 = L'.1
    rw [Equiv.apply_symm_apply]

theorem hyperbolicModuliEquivOrbit_apply (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) (q : HyperbolicModuliSpaceOf L) :
    (hyperbolicModuliEquivOrbit L hcd hper q).1 =
      (projStructureQuotientEquivVirDual (boundaryProjMap q.1)).1 := by rfl

theorem hyperbolicModuliEquivOrbit_symm_boundaryProj (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) (L' : coadjointOrbit L) :
    (projStructureQuotientEquivVirDual
      (boundaryProjMap ((hyperbolicModuliEquivOrbit L hcd hper).symm L').1)).1 = L'.1 := by
  exact congrArg Subtype.val ((hyperbolicModuliEquivOrbit L hcd hper).apply_symm_apply L')

/-- Canonical isomorphism $\mathcal{M}_L(S) \simeq \{ ds^2(L') \mid L' \in \mathcal{O}_L \}$
associating to each hyperbolic structure its asymptotic Fefferman–Graham metric
(`main.tex:4513–4514`). -/
noncomputable def hyperbolicModuliEquivFGMetrics (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    HyperbolicModuliSpaceOf L ≃
      { g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ // ∃ L' ∈ coadjointOrbit L, g = fgMetricTensor L' } :=
  (hyperbolicModuliEquivOrbit L hcd hper).trans
    { toFun := fun ⟨L', hL'⟩ ↦ ⟨fgMetricTensor L', ⟨L', hL', rfl⟩⟩
      invFun := fun ⟨_, hg⟩ ↦ ⟨hg.choose, hg.choose_spec.1⟩
      left_inv := fun ⟨L', hL'⟩ ↦ Subtype.ext <| fgMetricTensor_injective
        (Exists.choose_spec (⟨L', hL', rfl⟩ :
          ∃ L'' ∈ coadjointOrbit L, fgMetricTensor L' = fgMetricTensor L'')).2.symm
      right_inv := fun ⟨_, hg⟩ ↦ Subtype.ext hg.choose_spec.2.symm }

theorem hyperbolicModuliEquivFGMetrics_apply (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) (q : HyperbolicModuliSpaceOf L) :
    (hyperbolicModuliEquivFGMetrics L hcd hper q).1 =
      fgMetricTensor (hyperbolicModuliEquivOrbit L hcd hper q).1 := by rfl

/-- Canonical isomorphism identifying $\mathcal{M}_L(S)$ with the orbit of boundary projective
structures in $\mathrm{Proj}(S^1)$ (`main.tex:4494–4500`). -/
noncomputable def hyperbolicModuliEquivBoundaryProj (L : ℝ → ℝ) (_hcd : ContDiff ℝ ∞ L)
    (_hper : Function.Periodic L (2 * Real.pi)) :
    HyperbolicModuliSpaceOf L ≃
      { q : Quotient projStructureSetoid //
        (projStructureQuotientEquivVirDual q).1 ∈ coadjointOrbit L } :=
  Equiv.subtypeEquiv hyperbolicModuliSpaceEquivProj fun _ ↦ Iff.rfl

theorem hyperbolicModuliEquivBoundaryProj_apply (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) (q : HyperbolicModuliSpaceOf L) :
    (hyperbolicModuliEquivBoundaryProj L hcd hper q).1 = boundaryProjMap q.1 := by rfl

/-- Canonical isomorphism $\mathcal{M}_L(S) \simeq \mathrm{Diff}^+(S^1) / \mathrm{Stab}_{S^1}(L)$
(`main.tex:4506–4557`). -/
noncomputable def hyperbolicModuliEquivDiffQuot (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    HyperbolicModuliSpaceOf L ≃ (CircleDiff ⧸ virasoroStabCircle L) :=
  (hyperbolicModuliEquivOrbit L hcd hper).trans
    (coadjointOrbit_equiv_circleDiff_quotient L hper).symm

theorem hyperbolicModuliEquivDiffQuot_comm (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) (q : HyperbolicModuliSpaceOf L) :
    coadjointOrbit_equiv_circleDiff_quotient L hper
        (hyperbolicModuliEquivDiffQuot L hcd hper q) =
      hyperbolicModuliEquivOrbit L hcd hper q :=
  (coadjointOrbit_equiv_circleDiff_quotient L hper).apply_symm_apply _

/-- Canonical isomorphism $\mathcal{M}_L(S) \simeq \widetilde{\mathrm{Diff}}^+(S^1) /
\mathrm{Stab}(L)$ on universal-cover lifts. -/
noncomputable def hyperbolicModuliEquivLiftQuot (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    HyperbolicModuliSpaceOf L ≃ (Dynamics.CircleDiffLift (2 * Real.pi) ⧸ virasoroStab L) :=
  (hyperbolicModuliEquivOrbit L hcd hper).trans (coadjointOrbit_equiv_quotient L).symm

theorem hyperbolicModuliEquivLiftQuot_comm (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) (q : HyperbolicModuliSpaceOf L) :
    coadjointOrbit_equiv_quotient L (hyperbolicModuliEquivLiftQuot L hcd hper q) =
      hyperbolicModuliEquivOrbit L hcd hper q :=
  (coadjointOrbit_equiv_quotient L).apply_symm_apply _

/-- Canonical isomorphism $\mathcal{M}_{\sigma, n_0}(S) \simeq \mathcal{O}_{\sigma, n_0}$ for
every orbit parameter `τ : OrbitType` (`main.tex:4508`, eq. (5.24)). -/
noncomputable def hyperbolicModuliOfTypeEquivOrbit (τ : OrbitType) :
    HyperbolicModuliOfType τ ≃ coadjointOrbit (orbitRep τ) :=
  hyperbolicModuliEquivOrbit (orbitRep τ) (contDiff_orbitRep τ) (periodic_orbitRep τ)

/-! ### 3. Bulk Singularity Classification (Table 1 col. 3) -/

/-- Interior bulk singularity type of a glued hyperbolic structure on $S$
(`main.tex:4473–4479`, Table 1 col. 3): none (smooth), conical with total opening angle
$\theta > 0$, or cuspidal. -/
inductive SingularityType where
  | smooth
  | conical (openingAngle : ℝ)
  | cuspidal

/-- Bulk singularity type determined by the boundary orbit parameter `τ : OrbitType`
(`main.tex:4526–4565`, Table 1 col. 3). -/
noncomputable def orbitSingularityType : OrbitType → SingularityType
  | .deg n _ => if n = 1 then .smooth else .conical (2 * Real.pi * n)
  | .ell α n₀ _ => .conical (2 * Real.pi * (α + n₀))
  | .hypStd _ _ => .smooth
  | .hypExotic _ _ _ _ => .smooth
  | .parStd => .cuspidal
  | .parExotic _ _ _ _ => .cuspidal

@[simp] theorem orbitSingularityType_deg_one :
    orbitSingularityType (.deg 1 le_rfl) = .smooth := by simp [orbitSingularityType]
@[simp] theorem orbitSingularityType_deg_ge_two {n : ℕ} (hn : 2 ≤ n) :
    orbitSingularityType (.deg n (by omega)) = .conical (2 * Real.pi * n) := by
  simp [orbitSingularityType, show n ≠ 1 by omega]
@[simp] theorem orbitSingularityType_ell (α : ℝ) (n₀ : ℕ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    orbitSingularityType (.ell α n₀ hα) = .conical (2 * Real.pi * (α + n₀)) := by rfl
@[simp] theorem orbitSingularityType_hypStd (ℓ : ℝ) (hℓ : 0 < ℓ) :
    orbitSingularityType (.hypStd ℓ hℓ) = .smooth := by rfl
@[simp] theorem orbitSingularityType_hypExotic (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    orbitSingularityType (.hypExotic ℓ n hn hℓ) = .smooth := by rfl
@[simp] theorem orbitSingularityType_parStd : orbitSingularityType .parStd = .cuspidal := by rfl
@[simp] theorem orbitSingularityType_parExotic (s : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hs : s = 1 ∨ s = -1) : orbitSingularityType (.parExotic s n hn hs) = .cuspidal := by rfl

/-- Exact correspondence between the interior bulk singularity type `orbitSingularityType τ` and
the §5.4 interior model `(orbitBulkModel τ, orbitCoverDeg τ)` (`main.tex:4473–4479, 4558–4565`):
smooth iff single-sheeted disc or funnel; conical iff $n \ge 2$ branched disc cover or cone;
cuspidal iff standard or orientation-reversed cusp. -/
theorem orbitSingularityType_matches_bulkModel (τ : OrbitType) :
    (orbitSingularityType τ = .smooth ↔
      (orbitBulkModel τ = .disc ∧ orbitCoverDeg τ = 1) ∨
        ∃ (ℓ : ℝ) (hℓ : 0 < ℓ), orbitBulkModel τ = .funnel ℓ hℓ) ∧
    ((∃ θ : ℝ, orbitSingularityType τ = .conical θ) ↔
      (orbitBulkModel τ = .disc ∧ 2 ≤ orbitCoverDeg τ) ∨
        ∃ (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1), orbitBulkModel τ = .cone α hα) ∧
    (orbitSingularityType τ = .cuspidal ↔
      orbitBulkModel τ = .cusp ∨ orbitBulkModel τ = .negCusp) := by
  cases τ with
  | deg n hn =>
      by_cases h1 : n = 1
      · subst h1; simp [orbitSingularityType, orbitBulkModel, orbitCoverDeg]
      · simp [orbitSingularityType, orbitBulkModel, orbitCoverDeg, h1, show 2 ≤ n by omega]
  | ell α n₀ hα => simp [orbitSingularityType, orbitBulkModel, hα.1, hα.2]
  | hypStd ℓ hℓ => simp [orbitSingularityType, orbitBulkModel, hℓ]
  | hypExotic ℓ n hn hℓ => simp [orbitSingularityType, orbitBulkModel, hℓ]
  | parStd => simp [orbitSingularityType, orbitBulkModel]
  | parExotic s n hn hs =>
      rcases hs with rfl | rfl <;>
        simp [orbitSingularityType, orbitBulkModel_parExotic_pos, orbitBulkModel_parExotic_neg]

/-- Exact Fefferman–Graham metric characterization matching each `OrbitType` to its interior
model geometry (`main.tex:4473–4479`). -/
theorem orbitRep_metric_characterization (τ : OrbitType) :
    match τ with
    | .deg n _ =>
        ∀ ρ₀ φ : ℝ, fgMetricGφφ (orbitRep τ) (ρ₀ + Real.log ((n : ℝ) / 2)) φ =
          standardConeMetricGφφ n ρ₀
    | .ell α n₀ _ =>
        ∀ ρ₀ φ : ℝ, fgMetricGφφ (orbitRep τ) (ρ₀ + Real.log ((α + n₀) / 2)) φ =
          standardConeMetricGφφ (α + n₀) ρ₀
    | .hypStd ℓ _ =>
        ∀ ρ₀ φ : ℝ, fgMetricGφφ (orbitRep τ) (ρ₀ + Real.log (ℓ / 2)) φ =
          standardFunnelMetricGφφ ℓ ρ₀
    | .hypExotic _ n _ _ =>
        ∀ ρ φ : ℝ, fgMetricGφφ (orbitRep τ) ρ (φ + 2 * Real.pi / n) =
          fgMetricGφφ (orbitRep τ) ρ φ
    | .parStd =>
        ∀ ρ₀ φ : ℝ, fgMetricGφφ (orbitRep τ) ρ₀ φ = standardCuspMetricGφφ ρ₀
    | .parExotic _ n _ _ =>
        ∀ ρ φ : ℝ, fgMetricGφφ (orbitRep τ) ρ (φ + 2 * Real.pi / n) =
          fgMetricGφφ (orbitRep τ) ρ φ := by
  cases τ with
  | deg n hn => intro ρ₀ φ
                simpa [orbitRep_deg, standardConeMetricGφφ_def] using
                  fgMetricGφφ_shift_degenerate hn ρ₀ φ
  | ell α n₀ hα => intro ρ₀ φ; rw [orbitRep_ell]; exact fgMetricGφφ_shift_elliptic hα n₀ ρ₀ φ
  | hypStd ℓ hℓ => intro ρ₀ φ; rw [orbitRep_hypStd]; exact fgMetricGφφ_shift_funnel hℓ ρ₀ φ
  | hypExotic ℓ n hn hℓ => intro ρ φ; rw [orbitRep_hypExotic]
                           exact exoticHyp_sheet_period ℓ n hn hℓ ρ φ
  | parStd => intro ρ₀ φ; rw [orbitRep_parStd]; exact fgMetricGφφ_zero_eq_standardCusp ρ₀ φ
  | parExotic s n hn hs => intro ρ φ; rw [orbitRep_parExotic]
                           exact exoticPar_sheet_period s n hn ρ φ

/-! ### 4. Main Statement and Table 1 (`tab:main_statement`, `main.tex:4502–4557`) -/

/-- **Main Statement (`main.tex:4502–4515`, eq. (5.24))**: for every smooth $2\pi$-periodic Hill
potential $L$, the moduli space $\mathcal{M}_L(S)$ of glued hyperbolic structures on $S$ is
canonically isomorphic to the Virasoro coadjoint orbit $\mathcal{O}_L$, the space of asymptotic
Fefferman–Graham metrics $\{ ds^2(L') \mid L' \in \mathcal{O}_L \}$, the boundary projective
structure orbit in $\mathrm{Proj}(S^1)$, the circle-diffeomorphism quotient
$\mathrm{Diff}^+(S^1) / \mathrm{Stab}_{S^1}(L)$, and the universal-cover quotient
$\widetilde{\mathrm{Diff}}^+(S^1) / \mathrm{Stab}(L)$, and $L$ belongs to a unique
$(\sigma, n_0)$ orbit class. -/
theorem main_statement_coadjoint_orbit_isomorphism (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    Function.Bijective (hyperbolicModuliEquivOrbit L hcd hper) ∧
    (Function.Bijective (hyperbolicModuliEquivFGMetrics L hcd hper) ∧
      ∀ q, (hyperbolicModuliEquivFGMetrics L hcd hper q).1 =
        fgMetricTensor (hyperbolicModuliEquivOrbit L hcd hper q).1) ∧
    (Function.Bijective (hyperbolicModuliEquivBoundaryProj L hcd hper) ∧
      ∀ q, (hyperbolicModuliEquivBoundaryProj L hcd hper q).1 = boundaryProjMap q.1) ∧
    (Function.Bijective (hyperbolicModuliEquivDiffQuot L hcd hper) ∧
      ∀ q, coadjointOrbit_equiv_circleDiff_quotient L hper
        (hyperbolicModuliEquivDiffQuot L hcd hper q) =
        hyperbolicModuliEquivOrbit L hcd hper q) ∧
    (Function.Bijective (hyperbolicModuliEquivLiftQuot L hcd hper) ∧
      ∀ q, coadjointOrbit_equiv_quotient L
        (hyperbolicModuliEquivLiftQuot L hcd hper q) =
        hyperbolicModuliEquivOrbit L hcd hper q) ∧
    ∃! τ : OrbitType, L ∈ coadjointOrbit (orbitRep τ) :=
  ⟨(hyperbolicModuliEquivOrbit L hcd hper).bijective,
    ⟨(hyperbolicModuliEquivFGMetrics L hcd hper).bijective,
      hyperbolicModuliEquivFGMetrics_apply L hcd hper⟩,
    ⟨(hyperbolicModuliEquivBoundaryProj L hcd hper).bijective,
      hyperbolicModuliEquivBoundaryProj_apply L hcd hper⟩,
    ⟨(hyperbolicModuliEquivDiffQuot L hcd hper).bijective,
      hyperbolicModuliEquivDiffQuot_comm L hcd hper⟩,
    ⟨(hyperbolicModuliEquivLiftQuot L hcd hper).bijective,
      hyperbolicModuliEquivLiftQuot_comm L hcd hper⟩,
    virasoro_orbit_classification_existsUnique L hcd hper⟩

/-- Specialization of the Main Statement to each canonical orbit class `τ : OrbitType`:
$\mathcal{M}_{\sigma, n_0}(S) \simeq \mathcal{O}_{\sigma, n_0}$ together with all compatible
metric, projective, and diffeomorphism-quotient identifications. -/
theorem main_statement_orbitType (τ : OrbitType) :
    Function.Bijective (hyperbolicModuliOfTypeEquivOrbit τ) ∧
    (Function.Bijective
        (hyperbolicModuliEquivFGMetrics (orbitRep τ) (contDiff_orbitRep τ) (periodic_orbitRep τ)) ∧
      ∀ q, (hyperbolicModuliEquivFGMetrics (orbitRep τ) (contDiff_orbitRep τ)
          (periodic_orbitRep τ) q).1 =
        fgMetricTensor (hyperbolicModuliOfTypeEquivOrbit τ q).1) ∧
    (Function.Bijective
        (hyperbolicModuliEquivBoundaryProj (orbitRep τ) (contDiff_orbitRep τ)
          (periodic_orbitRep τ)) ∧
      ∀ q, (hyperbolicModuliEquivBoundaryProj (orbitRep τ) (contDiff_orbitRep τ)
          (periodic_orbitRep τ) q).1 = boundaryProjMap q.1) ∧
    (Function.Bijective
        (hyperbolicModuliEquivDiffQuot (orbitRep τ) (contDiff_orbitRep τ) (periodic_orbitRep τ)) ∧
      ∀ q, coadjointOrbit_equiv_circleDiff_quotient (orbitRep τ) (periodic_orbitRep τ)
        (hyperbolicModuliEquivDiffQuot (orbitRep τ) (contDiff_orbitRep τ) (periodic_orbitRep τ) q) =
        hyperbolicModuliOfTypeEquivOrbit τ q) ∧
    (Function.Bijective
        (hyperbolicModuliEquivLiftQuot (orbitRep τ) (contDiff_orbitRep τ) (periodic_orbitRep τ)) ∧
      ∀ q, coadjointOrbit_equiv_quotient (orbitRep τ)
        (hyperbolicModuliEquivLiftQuot (orbitRep τ) (contDiff_orbitRep τ) (periodic_orbitRep τ) q) =
        hyperbolicModuliOfTypeEquivOrbit τ q) ∧
    ∃! τ' : OrbitType, orbitRep τ ∈ coadjointOrbit (orbitRep τ') :=
  main_statement_coadjoint_orbit_isomorphism (orbitRep τ) (contDiff_orbitRep τ)
    (periodic_orbitRep τ)

/-- **Table 1 (`tab:main_statement`, `main.tex:4523–4557`)**: complete 8-row × 4-column summary of
the moduli spaces $\mathcal{M}_{\sigma, n_0}(S)$ (moduli bijection, topology/metric geometry,
bulk singularity type, and Virasoro orbit / circle stabiliser isomorphism) with explicit
bijections throughout. -/
theorem table_1_hyperbolic_moduli_summary :
    -- Row 1: M_{0,1} (unit disc D, smooth, Diff+(S^1)/PSL(2,R))
    (Function.Bijective (hyperbolicModuliOfTypeEquivOrbit (.deg 1 le_rfl)) ∧
      {w : Complex.UnitDisc | ∃ ρ₀ φ₀ : ℝ, 0 < ρ₀ ∧ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        discUniformisationMap (degBasis 1 le_rfl)
          (ρ₀ + Real.log (((1 : ℕ) : ℝ) / 2), φ₀) = w} = {w : Complex.UnitDisc | w ≠ 0} ∧
      (∀ ρ₀ φ : ℝ, fgMetricGφφ (fun _ ↦ 1 / 4) (ρ₀ + Real.log (1 / 2)) φ = Real.sinh ρ₀ ^ 2) ∧
      hillWindingNumber (degBasis 1 le_rfl) = 1 ∧
      (degBasis 1 le_rfl).monodromyMatrix (2 * Real.pi) = (-1 : SL(2, ℝ)) ∧
      ((degBasis 1 le_rfl).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) = 1 ∧
      orbitSingularityType (.deg 1 le_rfl) = .smooth ∧
      Function.Bijective virasoroStabCircle_deg_one_equiv ∧
      Function.Bijective (coadjointOrbit_equiv_circleDiff_quotient
        (orbitRep (.deg 1 le_rfl)) (periodic_orbitRep (.deg 1 le_rfl)))) ∧
    -- Row 2: M_{0,n} (n >= 2, n-fold branched cover D*_{0,n}, conical 2πn, Diff+(S^1)/PSL^(n))
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let hn1 : 1 ≤ n := by omega
      Function.Bijective (hyperbolicModuliOfTypeEquivOrbit (.deg n hn1)) ∧
      (∀ ρ φ : ℝ,
        uniformisationMap (degBasis n hn1) (ρ, φ) =
            uniformisationMap (degBasis 1 le_rfl) (ρ - Real.log n, (n : ℝ) * φ) ∧
          fgMetricGφφ (fun _ ↦ (n : ℝ) ^ 2 / 4) ρ φ =
            (n : ℝ) ^ 2 * fgMetricGφφ (fun _ ↦ 1 / 4) (ρ - Real.log n) ((n : ℝ) * φ)) ∧
      (∀ ρ₀ : ℝ, 0 < ρ₀ → ∀ φ₀ : ℝ,
        branchedDiscPullbackMetric n (branchedConeCoord n) (ρ₀, φ₀) =
          !![1, 0; 0, standardConeMetricGφφ n ρ₀]) ∧
      hillWindingNumber (degBasis n hn1) = n ∧
      (degBasis n hn1).monodromyMatrix (2 * Real.pi) = (-1 : SL(2, ℝ)) ^ n ∧
      ((degBasis n hn1).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) = 1 ∧
      orbitSingularityType (.deg n hn1) = .conical (2 * Real.pi * n) ∧
      Function.Bijective (virasoroStabCircle_deg_equiv n hn1) ∧
      Function.Surjective (pslCoverProj n hn1) ∧
      Function.Bijective (pslCoverProj_ker_equiv n hn1) ∧
      Function.Bijective (coadjointOrbit_equiv_circleDiff_quotient
        (orbitRep (.deg n hn1)) (periodic_orbitRep (.deg n hn1)))) ∧
    -- Row 3: M_{α,0} (deficit cone D*_α, conical 2πα, Diff+(S^1)/S^1)
    (∀ (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1),
      Function.Bijective (hyperbolicModuliOfTypeEquivOrbit (.ell α 0 hα)) ∧
      (∀ ρ₀ φ : ℝ, fgMetricGφφ (fun _ ↦ (α + (0 : ℕ)) ^ 2 / 4)
        (ρ₀ + Real.log ((α + (0 : ℕ)) / 2)) φ = standardConeMetricGφφ (α + (0 : ℕ)) ρ₀) ∧
      (∀ ρ₀ : ℝ, 0 < ρ₀ → ∀ φ₀ : ℝ,
        coneMetricPullback α (coneUniformCoord α) (ρ₀, φ₀) =
          !![1, 0; 0, standardConeMetricGφφ α ρ₀]) ∧
      (let w₀ : ℂ := (1 / 2 : ℂ) * Complex.exp (Complex.I * (Real.pi * (1 + α)));
        ‖w₀‖ < 1 ∧ ¬ ∃ ρ₀ φ₀ : ℝ, 0 ≤ ρ₀ ∧ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (discUniformisationMap (ellBasis α 0 (by simpa using hα.1))
            (ρ₀ + Real.log (α / 2), φ₀) : ℂ) = w₀) ∧
      hillWindingNumber (ellBasis α 0 (by simpa using hα.1)) = 0 ∧
      ((ellBasis α 0 (by simpa using hα.1)).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
        (ellipticModel α : PSL(2, ℝ)) ∧
      orbitSingularityType (.ell α 0 hα) = .conical (2 * Real.pi * α) ∧
      Function.Bijective (virasoroStabCircle_ell_equiv α 0 hα) ∧
      Function.Bijective (coadjointOrbit_equiv_circleDiff_quotient
        (orbitRep (.ell α 0 hα)) (periodic_orbitRep (.ell α 0 hα)))) ∧
    -- Row 4: M_{α,n} (excess cone D*_{1+α} / n-fold cover, conical 2π(α+n), Diff+(S^1)/S^1)
    (∀ (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (hn : 1 ≤ n),
      let hc : 0 < α + n := add_pos_of_pos_of_nonneg hα.1 (Nat.cast_nonneg n)
      let hc' : 0 < α / n + 1 := add_pos (div_pos hα.1 (Nat.cast_pos.mpr hn)) one_pos
      Function.Bijective (hyperbolicModuliOfTypeEquivOrbit (.ell α n hα)) ∧
      (∀ ρ₀ φ : ℝ, fgMetricGφφ (fun _ ↦ (α + n) ^ 2 / 4)
        (ρ₀ + Real.log ((α + n) / 2)) φ = standardConeMetricGφφ (α + n) ρ₀) ∧
      (∀ ρ φ : ℝ, uniformisationMap (ellBasis α n hc) (ρ, φ) =
        uniformisationMap (ellBasis (α / n) 1 (by simpa using hc'))
          (ρ - Real.log n, (n : ℝ) * φ)) ∧
      {w : Complex.UnitDisc | ∃ ρ₀ φ₀ : ℝ, 0 ≤ ρ₀ ∧ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        discUniformisationMap (ellBasis α n hc)
          (ρ₀ + Real.log ((α + n) / 2), φ₀) = w} = Set.univ ∧
      hillWindingNumber (ellBasis α n hc) = n ∧
      ((ellBasis α n hc).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
        (ellipticModel α : PSL(2, ℝ)) ∧
      orbitSingularityType (.ell α n hα) = .conical (2 * Real.pi * (α + n)) ∧
      Function.Bijective (virasoroStabCircle_ell_equiv α n hα) ∧
      Function.Bijective (coadjointOrbit_equiv_circleDiff_quotient
        (orbitRep (.ell α n hα)) (periodic_orbitRep (.ell α n hα)))) ∧
    -- Row 5: M_{ℓ,0} (funnel with geodesic throat of length 2πℓ, smooth, Diff+(S^1)/S^1)
    (∀ (ℓ : ℝ) (hℓ : 0 < ℓ),
      Function.Bijective (hyperbolicModuliOfTypeEquivOrbit (.hypStd ℓ hℓ)) ∧
      (∀ ρ₀ φ : ℝ, fgMetricGφφ (fun _ ↦ -(ℓ ^ 2 / 4)) (ρ₀ + Real.log (ℓ / 2)) φ =
        standardFunnelMetricGφφ ℓ ρ₀) ∧
      standardFunnelMetricGφφ ℓ 0 = ℓ ^ 2 ∧
      (∀ ρ₀ : ℝ, ρ₀ ≠ 0 → standardFunnelMetricGφφ ℓ 0 < standardFunnelMetricGφφ ℓ ρ₀) ∧
      (∀ ρ₀ φ₀ : ℝ, annulusMetricPullback ℓ
        (fun p ↦ annulusCoord ℓ (uniformisationMap (hypStdBasis ℓ hℓ)
          (p.1 + Real.log (ℓ / 2), p.2))) (ρ₀, φ₀) =
        !![1, 0; 0, standardFunnelMetricGφφ ℓ ρ₀]) ∧
      hillWindingNumber (hypStdBasis ℓ hℓ) = 0 ∧
      (hypStdBasis ℓ hℓ).monodromyMatrix (2 * Real.pi) = hyperbolicModel ℓ ∧
      orbitSingularityType (.hypStd ℓ hℓ) = .smooth ∧
      Function.Bijective (virasoroStabCircle_hypStd_equiv ℓ hℓ) ∧
      Function.Bijective (coadjointOrbit_equiv_circleDiff_quotient
        (orbitRep (.hypStd ℓ hℓ)) (periodic_orbitRep (.hypStd ℓ hℓ)))) ∧
    -- Row 6: M_{ℓ,n} (exotic funnel F_{ℓ,1} / n-fold cover, smooth, Diff+(S^1)/(R × Z_n))
    (∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (n : ℕ) (hn : 1 ≤ n),
      let Φ₁ := smoothExoticHypBasis (ℓ / n) 1 le_rfl (div_pos hℓ (by positivity))
      let Φcov := coveringHillBasis n (by omega) Φ₁
      Function.Bijective (hyperbolicModuliOfTypeEquivOrbit (.hypExotic ℓ n hn hℓ)) ∧
      (∀ ρ φ : ℝ, fgMetricGφφ (smoothExoticHypPot ℓ n) ρ (φ + 2 * Real.pi / n) =
        fgMetricGφφ (smoothExoticHypPot ℓ n) ρ φ) ∧
      ((fun φ ↦ (n : ℝ) ^ 2 * smoothExoticHypPot (ℓ / n) 1 ((n : ℝ) * φ)) ∈
          coadjointOrbit (smoothExoticHypPot ℓ n) ∧
        (∀ ρ φ : ℝ, uniformisationMap Φcov (ρ, φ) =
            uniformisationMap Φ₁ (ρ - Real.log n, (n : ℝ) * φ) ∧
          fgMetricGφφ (fun x ↦ (n : ℝ) ^ 2 * smoothExoticHypPot (ℓ / n) 1 ((n : ℝ) * x)) ρ φ =
            (n : ℝ) ^ 2 * fgMetricGφφ (smoothExoticHypPot (ℓ / n) 1)
              (ρ - Real.log n) ((n : ℝ) * φ))) ∧
      (∀ L₀ : ℝ, (fun _ ↦ L₀) ∉ coadjointOrbit (smoothExoticHypPot ℓ n)) ∧
      hillWindingNumber (smoothExoticHypBasis ℓ n hn hℓ) = n ∧
      ((smoothExoticHypBasis ℓ n hn hℓ).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
        (hyperbolicModel ℓ : PSL(2, ℝ)) ∧
      orbitSingularityType (.hypExotic ℓ n hn hℓ) = .smooth ∧
      Function.Bijective (virasoroStabCircle_exoticHyp_equiv ℓ n hn hℓ) ∧
      Function.Bijective (coadjointOrbit_equiv_circleDiff_quotient
        (orbitRep (.hypExotic ℓ n hn hℓ)) (periodic_orbitRep (.hypExotic ℓ n hn hℓ)))) ∧
    -- Row 7: M_{+,0} (standard cusp D*_0, cuspidal, Diff+(S^1)/S^1)
    (Function.Bijective (hyperbolicModuliOfTypeEquivOrbit .parStd) ∧
      (∀ ρ₀ φ : ℝ, fgMetricGφφ (fun _ ↦ 0) ρ₀ φ = standardCuspMetricGφφ ρ₀) ∧
      (∀ ρ₀ φ₀ : ℝ, cuspMetricPullback (fun p ↦ cuspCoord (uniformisationMap parStdBasis p))
        (ρ₀, φ₀) = !![1, 0; 0, standardCuspMetricGφφ ρ₀]) ∧
      (∀ φ₀ : ℝ, Tendsto (fun ρ₀ ↦ cuspCoord (uniformisationMap parStdBasis (ρ₀, φ₀)))
        atBot (𝓝 0)) ∧
      hillWindingNumber parStdBasis = 0 ∧
      (parStdBasis.monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
        (parabolicLowerModel 1 : PSL(2, ℝ)) ∧
      orbitSingularityType .parStd = .cuspidal ∧
      Function.Bijective virasoroStabCircle_parStd_equiv ∧
      Function.Bijective (coadjointOrbit_equiv_circleDiff_quotient
        (orbitRep .parStd) (periodic_orbitRep .parStd))) ∧
    -- Row 8: M_{±,n} (exotic cusps D*_{±,1} / n-fold cover, cuspidal, Diff+(S^1)/(R × Z_n))
    (∀ (s : ℝ) (hs : s = 1 ∨ s = -1) (n : ℕ) (hn : 1 ≤ n)
        (hst : -(Real.pi * n) < s * 1) (hst1 : -(Real.pi * (1 : ℕ)) < s * (1 / (n : ℝ))),
      Function.Bijective (hyperbolicModuliOfTypeEquivOrbit (.parExotic s n hn hs)) ∧
      (∀ ρ φ : ℝ, fgMetricGφφ (exoticParPot s n) ρ (φ + 2 * Real.pi / n) =
        fgMetricGφφ (exoticParPot s n) ρ φ) ∧
      (exoticParPotDeformed s (1 / (n : ℝ)) 1 ∈ coadjointOrbit (exoticParPot s 1) ∧
        (∀ ρ φ : ℝ, uniformisationMap (exoticParBasis s 1 n hn hst) (ρ, φ) =
            uniformisationMap (exoticParBasis s (1 / (n : ℝ)) 1 le_rfl hst1)
              (ρ - Real.log n, (n : ℝ) * φ) ∧
          fgMetricGφφ (exoticParPot s n) ρ φ =
            (n : ℝ) ^ 2 * fgMetricGφφ (exoticParPotDeformed s (1 / (n : ℝ)) 1)
              (ρ - Real.log n) ((n : ℝ) * φ))) ∧
      (∀ L₀ : ℝ, (fun _ ↦ L₀) ∉ coadjointOrbit (exoticParPot s n)) ∧
      hillWindingNumber (exoticParBasis s 1 n hn hst) = n ∧
      ((exoticParBasis s 1 n hn hst).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
        (parabolicLowerModel s : PSL(2, ℝ)) ∧
      orbitSingularityType (.parExotic s n hn hs) = .cuspidal ∧
      Function.Bijective (virasoroStabCircle_exoticPar_equiv s n hn hs) ∧
      Function.Bijective (coadjointOrbit_equiv_circleDiff_quotient
        (orbitRep (.parExotic s n hn hs)) (periodic_orbitRep (.parExotic s n hn hs)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(hyperbolicModuliOfTypeEquivOrbit (.deg 1 le_rfl)).bijective,
      range_discUniformisationMap_degBasis_pos 1 le_rfl, fgMetricGφφ_shift_disc,
      hillWindingNumber_degBasis 1 le_rfl, by rw [monodromyMatrix_degBasis, pow_one],
      by rw [monodromyMatrix_degBasis, pow_one]; simp, orbitSingularityType_deg_one,
      virasoroStabCircle_deg_one_equiv.bijective,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
  · intro n hn
    exact ⟨(hyperbolicModuliOfTypeEquivOrbit (.deg n (by omega))).bijective,
      deg_covering_sheets n (by omega),
      fun ρ₀ hρ φ₀ ↦ branchedDiscPullbackMetric_branchedConeCoord (by omega) hρ φ₀,
      hillWindingNumber_degBasis n (by omega), monodromyMatrix_degBasis n (by omega),
      by rw [monodromyMatrix_degBasis]; simp, orbitSingularityType_deg_ge_two hn,
      (virasoroStabCircle_deg_equiv n (by omega)).bijective, pslCoverProj_surjective n (by omega),
      (pslCoverProj_ker_equiv n (by omega)).bijective,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
  · intro α hα
    exact ⟨(hyperbolicModuliOfTypeEquivOrbit (.ell α 0 hα)).bijective,
      fgMetricGφφ_shift_elliptic hα 0,
        fun ρ₀ hρ φ₀ ↦ coneMetricPullback_coneUniformCoord hα.1 hρ φ₀,
      deficit_cone_not_surj hα, hillWindingNumber_ellBasis α 0 hα (by simpa using hα.1),
      by rw [monodromyMatrix_ellBasis, pow_zero, one_mul], by simp [orbitSingularityType_ell],
      (virasoroStabCircle_ell_equiv α 0 hα).bijective,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
  · intro α hα n hn
    exact ⟨(hyperbolicModuliOfTypeEquivOrbit (.ell α n hα)).bijective,
      fgMetricGφφ_shift_elliptic hα n,
      fun ρ φ ↦ uniformisationMap_ellBasis_excess α hn _
        (add_pos (div_pos hα.1 (Nat.cast_pos.mpr hn)) one_pos) ρ φ,
      range_discUniformisationMap_ellBasis_excess_nonneg hα.1 hn,
      hillWindingNumber_ellBasis α n hα _, by rw [monodromyMatrix_ellBasis, psl_neg_one_pow_mul_H],
      orbitSingularityType_ell α n hα, (virasoroStabCircle_ell_equiv α n hα).bijective,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
  · intro ℓ hℓ
    exact ⟨(hyperbolicModuliOfTypeEquivOrbit (.hypStd ℓ hℓ)).bijective,
      fgMetricGφφ_shift_funnel hℓ, standardFunnelMetricGφφ_zero ℓ,
      fun ρ₀ hρ ↦ standardFunnelMetricGφφ_gt_throat hℓ.ne' hρ,
      fun ρ₀ φ₀ ↦ annulusMetricPullback_funnel hℓ ρ₀ φ₀, hillWindingNumber_hypStdBasis ℓ hℓ,
      monodromyMatrix_hypStdBasis ℓ hℓ, orbitSingularityType_hypStd ℓ hℓ,
      (virasoroStabCircle_hypStd_equiv ℓ hℓ).bijective,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
  · intro ℓ hℓ n hn
    exact ⟨(hyperbolicModuliOfTypeEquivOrbit (.hypExotic ℓ n hn hℓ)).bijective,
      exoticHyp_sheet_period ℓ n hn hℓ, exoticHyp_covering_sheets ℓ n hn hℓ,
      smoothExoticHyp_not_const_in_coadjointOrbit hn hℓ,
      hillWindingNumber_smoothExoticHypBasis ℓ n hn hℓ,
      psl_monodromyMatrix_smoothExoticHypBasis ℓ n hn hℓ, orbitSingularityType_hypExotic ℓ n hn hℓ,
      (virasoroStabCircle_exoticHyp_equiv ℓ n hn hℓ).bijective,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
  · exact ⟨(hyperbolicModuliOfTypeEquivOrbit .parStd).bijective, fgMetricGφφ_zero_eq_standardCusp,
      cuspMetricPullback_cusp, tendsto_cuspCoord_parStdBasis_atBot, hillWindingNumber_parStdBasis,
      by rw [monodromyMatrix_parStdBasis], orbitSingularityType_parStd,
      virasoroStabCircle_parStd_equiv.bijective,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
  · intro s hs n hn hst hst1
    exact ⟨(hyperbolicModuliOfTypeEquivOrbit (.parExotic s n hn hs)).bijective,
      exoticPar_sheet_period s n hn, exoticPar_covering_sheets s n hn hs hst hst1,
      exoticPar_not_const_in_coadjointOrbit hn hs, hillWindingNumber_exoticParBasis s 1 n hn hst,
      by rw [psl_monodromyMatrix_exoticParBasis, mul_one], orbitSingularityType_parExotic s n hn hs,
      (virasoroStabCircle_exoticPar_equiv s n hn hs).bijective,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩

/-! ### 5. Unconditional Non-Degenerate Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness inhabiting `HyperbolicStructureOnS`,
`HyperbolicModuliOfType`, and `main_statement_coadjoint_orbit_isomorphism` across distinct
standard and exotic orbit classes, including the vacuum disc `(0, 1)`, the exotic hyperbolic
funnel `(1, 1)`, and the orientation-reversed exotic cusp `(-, 1)` (glued to
`BulkModelKind.negCusp`). -/
theorem nonvacuity_hyperbolicStructures_and_mainStatement :
    ∃ (Hdisc Hhyp HnegCusp : HyperbolicStructureOnS),
      Hdisc.gluing.model = .disc ∧
      Hhyp.gluing.model = .funnel 1 one_pos ∧
      HnegCusp.gluing.model = .negCusp ∧
      (⟦Hdisc⟧ : HyperbolicModuliSpace) ≠ ⟦Hhyp⟧ ∧
      (⟦Hdisc⟧ : HyperbolicModuliSpace) ≠ ⟦HnegCusp⟧ ∧
      (⟦Hhyp⟧ : HyperbolicModuliSpace) ≠ ⟦HnegCusp⟧ ∧
      (∃ q : HyperbolicModuliOfType (.deg 1 le_rfl), q.1 = ⟦Hdisc⟧) ∧
      (∃ q : HyperbolicModuliOfType (.hypExotic 1 1 le_rfl one_pos), q.1 = ⟦Hhyp⟧) ∧
      (∃ q : HyperbolicModuliOfType (.parExotic (-1) 1 le_rfl (Or.inr rfl)), q.1 = ⟦HnegCusp⟧) ∧
      Function.Bijective (hyperbolicModuliEquivOrbit (orbitRep (.hypExotic 1 1 le_rfl one_pos))
        (contDiff_orbitRep _) (periodic_orbitRep _)) ∧
      Function.Bijective (hyperbolicModuliEquivOrbit
        (orbitRep (.parExotic (-1) 1 le_rfl (Or.inr rfl)))
        (contDiff_orbitRep _) (periodic_orbitRep _)) := by
  let τ₁ : OrbitType := .deg 1 le_rfl
  let τ₂ : OrbitType := .hypExotic 1 1 le_rfl one_pos
  let τ₃ : OrbitType := .parExotic (-1) 1 le_rfl (Or.inr rfl)
  obtain ⟨Ψ₁, g₁, hm₁, -⟩ :=
    exists_basis_and_bulkGluingData_of_orbitType τ₁ (orbitRep τ₁) (mem_coadjointOrbit_self _)
  obtain ⟨Ψ₂, g₂, hm₂, -⟩ :=
    exists_basis_and_bulkGluingData_of_orbitType τ₂ (orbitRep τ₂) (mem_coadjointOrbit_self _)
  obtain ⟨Ψ₃, g₃, hm₃, -⟩ :=
    exists_basis_and_bulkGluingData_of_orbitType τ₃ (orbitRep τ₃) (mem_coadjointOrbit_self _)
  let H₁ : HyperbolicStructureOnS :=
    ⟨⟨orbitRep τ₁, contDiff_orbitRep _, periodic_orbitRep _⟩, Ψ₁, g₁⟩
  let H₂ : HyperbolicStructureOnS :=
    ⟨⟨orbitRep τ₂, contDiff_orbitRep _, periodic_orbitRep _⟩, Ψ₂, g₂⟩
  let H₃ : HyperbolicStructureOnS :=
    ⟨⟨orbitRep τ₃, contDiff_orbitRep _, periodic_orbitRep _⟩, Ψ₃, g₃⟩
  have hne : ∀ {A B : OrbitType}, A ≠ B →
      ∀ (HA HB : HyperbolicStructureOnS), HA.potential.1 = orbitRep A →
        HB.potential.1 = orbitRep B → (⟦HA⟧ : HyperbolicModuliSpace) ≠ ⟦HB⟧ := by
    intro A B hAB HA HB hA hB heq
    have hpot := (hyperbolicStructureSetoid_iff_potential_eq HA HB).mp (Quotient.exact heq)
    have hrep : orbitRep A = orbitRep B := hA.symm.trans ((congrArg Subtype.val hpot).trans hB)
    exact hAB (orbitRep_mem_coadjointOrbit_iff.mp (hrep ▸ mem_coadjointOrbit_self (orbitRep A)))
  have hmem (H : HyperbolicStructureOnS) :
      ∃ q : HyperbolicModuliSpaceOf H.potential.1, q.1 = ⟦H⟧ :=
    ⟨⟨⟦H⟧, by rw [projStructureQuotientEquivVirDual_boundaryProjMap_mk]
              exact mem_coadjointOrbit_self _⟩, rfl⟩
  refine ⟨H₁, H₂, H₃, hm₁, hm₂, by simpa [τ₃] using hm₃,
    hne (fun h ↦ by dsimp [τ₁, τ₂] at h; cases h) H₁ H₂ rfl rfl,
    hne (fun h ↦ by dsimp [τ₁, τ₃] at h; cases h) H₁ H₃ rfl rfl,
    hne (fun h ↦ by dsimp [τ₂, τ₃] at h; cases h) H₂ H₃ rfl rfl,
    hmem H₁, hmem H₂, hmem H₃,
    (main_statement_coadjoint_orbit_isomorphism _ (contDiff_orbitRep τ₂) (periodic_orbitRep τ₂)).1,
    (main_statement_coadjoint_orbit_isomorphism _ (contDiff_orbitRep τ₃) (periodic_orbitRep τ₃)).1⟩

end Papers.arxiv_2410_01302
