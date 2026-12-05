module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.LatticeJacobiTheta
public import PaperLib.NumberTheory.ModularMaassL.SiegelJacobiHilbertBianchi.Jacobi
public import Mathlib.NumberTheory.ModularForms.Basic

import PaperLib.NumberTheory.ModularForms.QuasiModular
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin

/-!
# Holomorphic Jacobi Forms and Rational Elliptic Specializations

This module formalizes unit-cusp-width holomorphic Jacobi forms (`IsJacobiFormUnitWidth`, refining
`JacobiModular.JacobiForm` with `CongruenceSubgroup.IsCongruenceSubgroup Γ` and
`HasUnitWidthFourierExpansion`), constructs the nonzero level-one benchmark Jacobi form
`e8JacobiForm` ($E_{4, 1}$) from the $E_8$ root lattice theta series `e8JacobiTheta`, refutes
the unnormalized exponential specialization printed in the source paper, and proves the repaired
Eichler–Zagier rational specialization theorem producing modular forms of weight `k` on the
congruence subgroup `Γ ⊓ Γ(lcm(den λ, den μ)^2)`.

## Main declarations

- `HasUnitWidthFourierExpansion`, `IsJacobiFormUnitWidth`: unit-cusp-width (`h = 1`) Fourier
  expansions and congruence-subgroup Jacobi forms refining `JacobiModular.JacobiForm`.
- `e8GramMatrix`, `e8JacobiTheta`, `e8JacobiForm`, `e8JacobiFormUnitWidth`,
  `e8JacobiTheta_I_half_I_ne_zero`: explicit nonzero weight-`4`, index-`1` Jacobi form
  on `SL(2, ℤ)` associated to `TauCeti.IntegralLattice.typeE₈RootLattice`.
- `not_exists_modularForm_e8JacobiTheta_missing_two_pi_I`,
  `not_forall_jacobi_specialization_missing_two_pi_I`: counterexample refuting the
  missing-$2\pi i$ prefactor in rational elliptic specializations.
- `jacobiSpecialization`, `jacobiSpecializationSubgroup`,
  `jacobiSpecializationModularForm`,
  `exists_modularForm_jacobiSpecialization`,
  `e8JacobiSpecializationModularForm`: repaired rational elliptic specialization of a
  `JacobiModular.JacobiForm` into a modular form of weight `k` on a finite-index congruence
  subgroup depending only on `Γ`, `λ`, and `μ`, together with its nonzero `Γ(4)` witness.

## Source correspondence

- `main.tex` (`arXiv:2409.20400v1`), Section 8, Definition 8.1
  (lines 606–625): `JacobiModular.JacobiForm`, `HasUnitWidthFourierExpansion`,
  `IsJacobiFormUnitWidth`.
- `main.tex`, Section 8, Theorem 8.2 (`\label{Taylor}`,
  lines 632–635): `jacobiSpecialization`, `jacobiSpecializationSubgroup`,
  `jacobiSpecializationModularForm`,
  `exists_modularForm_jacobiSpecialization`,
  `not_exists_modularForm_e8JacobiTheta_missing_two_pi_I`,
  `not_forall_jacobi_specialization_missing_two_pi_I`.

## Formalization notes

- **Section 8, Theorem 8.2 (`\label{Taylor}`, `main.tex` line 633)**: the source writes the
  elliptic specialization prefactor as $e^{m \lambda^2 \tau} \phi(\tau, \lambda \tau + \mu)$,
  omitting the factor $2\pi i$ in the exponent (cf. Eichler–Zagier, *The Theory of Jacobi Forms*,
  Theorem 1.3). Evaluating `e8JacobiTheta` ($E_{4, 1}$) at $\lambda = 1/2$, $\mu = 0$ shows that
  $e^{\tau / 4} E_{4, 1}(\tau, \tau / 2)$ fails slash invariance on every finite-index subgroup of
  $\mathrm{SL}_2(\mathbb{Z})$ (`not_exists_modularForm_e8JacobiTheta_missing_two_pi_I`,
  `not_forall_jacobi_specialization_missing_two_pi_I`). Restoring $2\pi i$ in
  `jacobiSpecialization` yields a genuine weight-$k$ modular form on
  $\Gamma \cap \Gamma(\mathrm{lcm}(\mathrm{den}\,\lambda, \mathrm{den}\,\mu)^2)$
  (`jacobiSpecializationModularForm`,
  `exists_modularForm_jacobiSpecialization`). In addition, `main.tex` line 621 writes
  $q = e^{2\pi i \tau}$ at every cusp; for general congruence subgroups $\Gamma$, cusp expansions
  require a cusp width $h \ge 1$ with $q_h = e^{2\pi i \tau / h}$ and $h r^2 \le 4 m n$
  (`JacobiModular.JacobiForm`), specializing to `IsJacobiFormUnitWidth` when $h = 1$.
-/

public noncomputable section

open Complex Filter Function OnePoint
open UpperHalfPlane hiding I
open scoped Manifold Matrix MatrixGroups ModularForm Real Topology UpperHalfPlane

namespace Papers.arxiv_2409_20400

open ModularForm

/-! ### 1. Unit-Cusp-Width Holomorphic Jacobi Forms on Congruence Subgroups -/

/-- A function `φ : ℍ × ℂ → ℂ` admits a unit-cusp-width (`h = 1`) Jacobi Fourier expansion of
weight `k` and index `m` if at every `γ : SL(2, ℤ)`, `JacobiModular.jacobiSlashInt k m γ φ`
expands as `∑ c(n, r) e^{2πi (n τ + r z)}` supported on `4 * m * n - r ^ 2 ≥ 0`. -/
def HasUnitWidthFourierExpansion (k : ℤ) (m : ℕ) (φ : ℍ × ℂ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), ∃ c : ℕ × ℤ → ℂ,
    (∀ nr : ℕ × ℤ, c nr ≠ 0 → (0 : ℤ) ≤ 4 * (m : ℤ) * (nr.1 : ℤ) - nr.2 ^ 2) ∧
    ∀ p : ℍ × ℂ,
      HasSum (fun nr : ℕ × ℤ ↦
        c nr * Complex.exp (2 * Real.pi * Complex.I *
          ((nr.1 : ℂ) * (p.1 : ℂ) + (nr.2 : ℂ) * p.2)))
        (JacobiModular.jacobiSlashInt k m γ φ p)

/-- Any function satisfying `HasUnitWidthFourierExpansion k m φ` satisfies
`JacobiModular.HasJacobiFourierExpansion k m φ false`. -/
theorem HasUnitWidthFourierExpansion.hasJacobiFourierExpansion {k : ℤ} {m : ℕ}
    {φ : ℍ × ℂ → ℂ} (hφ : HasUnitWidthFourierExpansion k m φ) :
    JacobiModular.HasJacobiFourierExpansion k m φ false := by
  rw [JacobiModular.hasJacobiFourierExpansion_def]
  intro δ
  obtain ⟨c, hsupp, hsum⟩ := hφ δ
  refine ⟨1, one_pos, c, fun nr hne ↦ ?_, fun p ↦ ?_⟩
  · simpa using hsupp nr hne
  · simpa using hsum p

/-- A unit-cusp-width (`h = 1`) holomorphic Jacobi form of weight `k` and index `m` on a
congruence subgroup `Γ ≤ SL(2, ℤ)`, extending `JacobiModular.JacobiForm k m Γ` with
`CongruenceSubgroup.IsCongruenceSubgroup Γ` and `HasUnitWidthFourierExpansion`. -/
structure IsJacobiFormUnitWidth (k : ℤ) (m : ℕ) (Γ : Subgroup SL(2, ℤ))
    extends JacobiModular.JacobiForm k m Γ where
  /-- The level subgroup `Γ` is a congruence subgroup of `SL(2, ℤ)`. -/
  isCongruence' : CongruenceSubgroup.IsCongruenceSubgroup Γ
  /-- Unit-cusp-width (`h = 1`) cusp Fourier expansion supported on `4 * m * n - r ^ 2 ≥ 0`. -/
  unit_fourier' : HasUnitWidthFourierExpansion k m toFun

/-- Coercion from `IsJacobiFormUnitWidth k m Γ` to functions `ℍ × ℂ → ℂ`. -/
instance {k : ℤ} {m : ℕ} {Γ : Subgroup SL(2, ℤ)} :
    FunLike (IsJacobiFormUnitWidth k m Γ) (ℍ × ℂ) ℂ where
  coe φ := φ.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Pointwise extensionality for `IsJacobiFormUnitWidth`. -/
@[ext]
theorem IsJacobiFormUnitWidth.ext {k : ℤ} {m : ℕ} {Γ : Subgroup SL(2, ℤ)}
    {φ₁ φ₂ : IsJacobiFormUnitWidth k m Γ} (h : ∀ p, φ₁ p = φ₂ p) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

/-- Coercion of `φ.toJacobiForm` agrees with coercion of `φ : IsJacobiFormUnitWidth k m Γ`. -/
theorem IsJacobiFormUnitWidth.coe_toJacobiForm {k : ℤ} {m : ℕ} {Γ : Subgroup SL(2, ℤ)}
    (φ : IsJacobiFormUnitWidth k m Γ) :
    (φ.toJacobiForm : ℍ × ℂ → ℂ) = ⇑φ := rfl

private lemma jacobiSlashInt_eq (k : ℤ) (m : ℕ) (γ : SL(2, ℤ)) (φ : ℍ × ℂ → ℂ)
    (τ : ℍ) (z : ℂ) :
    JacobiModular.jacobiSlashInt k m γ φ (τ, z) =
      UpperHalfPlane.denom γ τ ^ (-k) *
        cexp (-2 * π * I * ((m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom γ τ)) *
        φ (γ • τ, z / UpperHalfPlane.denom γ τ) := by
  rw [JacobiModular.jacobiSlashInt_apply, JacobiModular.jacobiSlash_apply]
  have hdenom : (((γ.map (Int.castRingHom ℝ) : SL(2, ℝ)) 1 0 : ℝ) : ℂ) * (τ : ℂ) +
      (((γ.map (Int.castRingHom ℝ) : SL(2, ℝ)) 1 1 : ℝ) : ℂ) = UpperHalfPlane.denom γ τ := by
    rw [ModularGroup.denom_apply]
    simp
  have hc : (((γ.map (Int.castRingHom ℝ) : SL(2, ℝ)) 1 0 : ℝ) : ℂ) = (γ 1 0 : ℂ) := by simp
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ (γ.map (Int.castRingHom ℝ)) • τ = γ • τ := rfl
  rw [hdenom, hc, hsmul]
  congr 2
  congr 2
  ring

/-! ### 2. The $E_8$ Benchmark Jacobi Form $E_{4, 1}$ on $\mathrm{SL}_2(\mathbb{Z})$ -/

/-- The `8 × 8` integer Gram matrix `CartanMatrix.E 8` of
`TauCeti.IntegralLattice.typeE₈RootLattice` in its simple-root basis. -/
def e8GramMatrix : Matrix (Fin 8) (Fin 8) ℤ :=
  CartanMatrix.E 8

/-- The `E₈` Gram matrix is symmetric, positive-definite over `ℝ`, and has even diagonal. -/
theorem isEvenPosDefGram_e8GramMatrix : IsEvenPosDefGram e8GramMatrix := by
  rw [isEvenPosDefGram_iff]
  unfold e8GramMatrix
  refine ⟨CartanMatrix.E_isSymm 8, ?_, fun i ↦ by rw [CartanMatrix.E_diag]; exact even_two⟩
  rw [show ((CartanMatrix.E 8).map (Int.cast : ℤ → ℝ)) =
      ((CartanMatrix.E 8).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) by ext; simp]
  exact (TauCeti.Matrix.posDef_map_ratCast_iff (K := ℝ)).mpr
    TauCeti.posDef_map_intCast_cartanMatrix_E8

/-- The determinant of `e8GramMatrix` equals `1`. -/
@[simp]
theorem det_e8GramMatrix : e8GramMatrix.det = 1 := by
  unfold e8GramMatrix
  exact CartanMatrix.E₈_det

@[simp]
private lemma e8GramMatrix_zero_zero : e8GramMatrix 0 0 = 2 := by
  unfold e8GramMatrix
  rw [CartanMatrix.E_diag]

/-- The level-one Jacobi theta series `E_{4, 1}(τ, z) = θ_{E_8}(τ, z e_0)` of weight `4` and index
`1`, obtained by specializing `ModularForm.latticeJacobiTheta` on `e8GramMatrix` along
the first simple root. -/
def e8JacobiTheta (τ : ℍ) (z : ℂ) : ℂ :=
  latticeJacobiTheta e8GramMatrix τ (Pi.single 0 z)

private def e8QuadInt (l : Fin 8 → ℤ) : ℤ :=
  ∑ i, ∑ j, l i * e8GramMatrix i j * l j

private def e8LinInt (l : Fin 8 → ℤ) : ℤ :=
  ∑ i, l i * e8GramMatrix i 0

private lemma gramBilin_e8_intCast (l : Fin 8 → ℤ) :
    gramBilin e8GramMatrix (fun i ↦ (l i : ℂ)) (fun i ↦ (l i : ℂ)) = (e8QuadInt l : ℂ) := by
  rw [gramBilin_def, e8QuadInt]; push_cast; rfl

private lemma gramBilin_e8_single_right (l : Fin 8 → ℤ) (z : ℂ) :
    gramBilin e8GramMatrix (fun i ↦ (l i : ℂ)) (Pi.single 0 z) = (e8LinInt l : ℂ) * z := by
  rw [gramBilin_eq_dotProduct_gramMulVec, e8LinInt]
  simp only [dotProduct, gramMulVec_single, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]

private lemma gramBilin_e8_single_single (u v : ℂ) :
    gramBilin e8GramMatrix (Pi.single 0 u) (Pi.single 0 v) = 2 * u * v := by
  rw [gramBilin_eq_dotProduct_gramMulVec]
  simp only [dotProduct, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, gramMulVec_single, e8GramMatrix_zero_zero, Int.cast_ofNat]
  ring

private lemma gramQuad_e8_single (z : ℂ) :
    gramQuad e8GramMatrix (Pi.single 0 z) = z ^ 2 := by
  have h := two_mul_gramQuad e8GramMatrix (Pi.single 0 z)
  rw [gramBilin_e8_single_single] at h
  linear_combination (1 / 2 : ℂ) * h

private lemma e8QuadInt_nonneg (l : Fin 8 → ℤ) : 0 ≤ e8QuadInt l := by
  have hpos := isEvenPosDefGram_e8GramMatrix.posDef
  have hreal : (0 : ℝ) ≤ (fun i ↦ (l i : ℝ)) ⬝ᵥ
      (e8GramMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (l i : ℝ)) := by
    by_cases hl : (fun i : Fin 8 ↦ (l i : ℝ)) = 0
    · simp [hl]
    · exact (hpos.dotProduct_mulVec_pos hl).le
  have heq : ((e8QuadInt l : ℤ) : ℝ) = (fun i ↦ (l i : ℝ)) ⬝ᵥ
      (e8GramMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (l i : ℝ)) := by
    simp [e8QuadInt, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  exact_mod_cast heq.symm ▸ hreal

private lemma e8LinInt_sq_le_two_mul_e8QuadInt (l : Fin 8 → ℤ) :
    e8LinInt l ^ 2 ≤ 2 * e8QuadInt l := by
  let v : Fin 8 → ℤ := fun i ↦ 2 * l i - e8LinInt l * if i = 0 then 1 else 0
  have hv_nonneg : 0 ≤ e8QuadInt v := e8QuadInt_nonneg v
  have hsymm := isEvenPosDefGram_e8GramMatrix.isSymm
  have hv_expand : e8QuadInt v = 4 * e8QuadInt l - 2 * e8LinInt l ^ 2 := by
    have h1 : (e8QuadInt v : ℂ) =
        gramBilin e8GramMatrix ((2 : ℂ) • (fun i ↦ (l i : ℂ)) - (e8LinInt l : ℂ) • Pi.single 0 1)
          ((2 : ℂ) • (fun i ↦ (l i : ℂ)) - (e8LinInt l : ℂ) • Pi.single 0 1) := by
      rw [← gramBilin_e8_intCast]
      congr 1 <;> (ext i; by_cases hi : i = 0 <;> simp [v, hi])
    have h2 : gramBilin e8GramMatrix
          ((2 : ℂ) • (fun i ↦ (l i : ℂ)) - (e8LinInt l : ℂ) • Pi.single 0 1)
          ((2 : ℂ) • (fun i ↦ (l i : ℂ)) - (e8LinInt l : ℂ) • Pi.single 0 1) =
        ((4 * e8QuadInt l - 2 * e8LinInt l ^ 2 : ℤ) : ℂ) := by
      rw [gramBilin_sub_left, gramBilin_sub_right, gramBilin_sub_right,
        gramBilin_smul_left, gramBilin_smul_right, gramBilin_smul_left, gramBilin_smul_right,
        gramBilin_smul_left, gramBilin_smul_right, gramBilin_smul_left, gramBilin_smul_right,
        gramBilin_comm hsymm (Pi.single 0 1) (fun i ↦ (l i : ℂ)),
        gramBilin_e8_intCast, gramBilin_e8_single_right, gramBilin_e8_single_single]
      push_cast; ring
    exact Int.cast_injective (h1.trans h2)
  linarith

private lemma latticeJacobiThetaTerm_e8_eq (l : Fin 8 → ℤ) (τ : ℍ) (z : ℂ) :
    latticeJacobiThetaTerm e8GramMatrix l τ (Pi.single 0 z) =
      cexp (π * I * (e8QuadInt l : ℂ) * (τ : ℂ) + 2 * π * I * (e8LinInt l : ℂ) * z) := by
  rw [latticeJacobiThetaTerm_def, gramBilin_e8_intCast, gramBilin_e8_single_right]; ring_nf

private lemma differentiableOn_e8JacobiTheta :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ e8JacobiTheta (UpperHalfPlane.ofComplex p.1) p.2)
      ({τ : ℂ | 0 < τ.im} ×ˢ Set.univ) := by
  intro p₀ hp₀
  have hτ₀ : 0 < p₀.1.im := hp₀.1
  set T : ℝ := p₀.1.im / 2
  have hT : 0 < T := half_pos hτ₀
  set S : ℝ := |p₀.2.im| + 1
  have hS : 0 < S := by positivity
  let U : Set (ℂ × ℂ) := {w : ℂ | T < w.im} ×ˢ {u : ℂ | |u.im| < S}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).prod
      (isOpen_lt (_root_.continuous_abs.comp Complex.continuous_im) continuous_const)
  have hUp : IsPreconnected U := by
    have hc1 : Convex ℝ {w : ℂ | T < w.im} := (convex_Ioi T).linear_preimage Complex.imLm
    have hc2 : Convex ℝ {u : ℂ | |u.im| < S} := by
      rw [show {u : ℂ | |u.im| < S} = Complex.imLm ⁻¹' Set.Ioo (-S) S by ext u; simp [abs_lt]]
      exact (convex_Ioo (-S) S).linear_preimage Complex.imLm
    exact (hc1.prod hc2).isPreconnected
  have hp₀U : p₀ ∈ U := ⟨by dsimp [T]; linarith, by dsimp [S]; linarith⟩
  let L_map : (Fin 8 → ℤ) → (ℂ × ℂ) →L[ℂ] ℂ := fun l ↦
    (π * I * (e8QuadInt l : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      (2 * π * I * (e8LinInt l : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hL_apply : ∀ (l : Fin 8 → ℤ) (p : ℂ × ℂ),
      L_map l p = π * I * (e8QuadInt l : ℂ) * p.1 + 2 * π * I * (e8LinInt l : ℂ) * p.2 :=
    fun _ _ ↦ rfl
  let g_term : (Fin 8 → ℤ) → ℂ × ℂ → ℂ := fun l p ↦ cexp (L_map l p)
  have hg_eq : ∀ l : Fin 8 → ℤ, ∀ p ∈ U,
      latticeJacobiThetaTerm e8GramMatrix l (ofComplex p.1) (Pi.single 0 p.2) = g_term l p := by
    intro l p hp
    rw [latticeJacobiThetaTerm_e8_eq, ofComplex_apply_of_im_pos (lt_trans hT hp.1),
      UpperHalfPlane.coe_mk]
    rfl
  have hfderiv : ∀ l : Fin 8 → ℤ, ∀ p ∈ U,
      HasFDerivAt (g_term l) (g_term l p • L_map l) p :=
    fun l p _ ↦ (L_map l).hasFDerivAt.cexp
  let τ_maj : ℍ := ⟨((T / 2 : ℝ) : ℂ) * I, by simp [hT]⟩
  have hu₀_sum : Summable (fun l : Fin 8 → ℤ ↦
      ‖latticeJacobiThetaTerm e8GramMatrix l τ_maj 0‖) :=
    (summable_latticeJacobiThetaTerm isEvenPosDefGram_e8GramMatrix.posDef τ_maj 0).norm
  have hu₀_eq : ∀ l : Fin 8 → ℤ, ‖latticeJacobiThetaTerm e8GramMatrix l τ_maj 0‖ =
      Real.exp (-π * (T / 2) * (e8QuadInt l : ℝ)) := by
    intro l
    rw [show (0 : Fin 8 → ℂ) = Pi.single 0 (0 : ℂ) by ext; simp, latticeJacobiThetaTerm_e8_eq]
    simp only [τ_maj, mul_zero, add_zero, Complex.norm_exp]
    congr 1
    rw [show π * I * (e8QuadInt l : ℂ) * (((T / 2 : ℝ) : ℂ) * I) =
      ((-π * (T / 2) * (e8QuadInt l : ℝ) : ℝ) : ℂ) by
        push_cast
        rw [show (π : ℂ) * I * (e8QuadInt l : ℂ) * ((T : ℂ) / 2 * I) =
          (π : ℂ) * ((T : ℂ) / 2) * (e8QuadInt l : ℂ) * I ^ 2 by ring, Complex.I_sq]; ring,
      Complex.ofReal_re]
  set C₁ : ℝ := 12 / T + 2 * π
  set C₂ : ℝ := 8 * π * S ^ 2 / T
  have hbound : ∀ l : Fin 8 → ℤ, ∀ p ∈ U,
      ‖g_term l p • L_map l‖ ≤
        (C₁ * Real.exp C₂) * ‖latticeJacobiThetaTerm e8GramMatrix l τ_maj 0‖ := by
    intro l p hp
    let qR : ℝ := (e8QuadInt l : ℝ)
    let rR : ℝ := (e8LinInt l : ℝ)
    have hq_nn : 0 ≤ qR := by dsimp [qR]; exact_mod_cast e8QuadInt_nonneg l
    have hr_sq : rR ^ 2 ≤ 2 * qR := by
      dsimp [qR, rR]; exact_mod_cast e8LinInt_sq_le_two_mul_e8QuadInt l
    have hr_abs : |rR| ≤ qR + 1 := by
      have hsq : |rR| ^ 2 ≤ (qR + 1) ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg rR]
    have hL_norm : ‖L_map l‖ ≤ C₁ * Real.exp (π * (T / 4) * qR) := by
      have hfst : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using norm_fst_le x
      have hsnd : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using norm_snd_le x
      have h1 : ‖L_map l‖ ≤ π * qR + 2 * π * |rR| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, show ‖(π * I * (e8QuadInt l : ℂ))‖ = π * qR by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
              norm_I, mul_one, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hq_nn]]
          exact mul_le_of_le_one_right (by positivity) hfst
        · rw [norm_smul, show ‖(2 * π * I * (e8LinInt l : ℂ))‖ = 2 * π * |rR| by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one, ← Complex.ofReal_intCast,
              Complex.norm_real, Real.norm_eq_abs]]
          exact mul_le_of_le_one_right (by positivity) hsnd
      have hexp1 : 1 + π * (T / 4) * qR ≤ Real.exp (π * (T / 4) * qR) := by
        linarith [Real.add_one_le_exp (π * (T / 4) * qR)]
      have hq_exp : qR ≤ (4 / (π * T)) * Real.exp (π * (T / 4) * qR) := by
        have hpt : 0 < π * T := mul_pos Real.pi_pos hT
        rw [div_mul_eq_mul_div, le_div_iff₀ hpt]
        nlinarith
      have h1_exp : (1 : ℝ) ≤ Real.exp (π * (T / 4) * qR) := Real.one_le_exp (by positivity)
      calc ‖L_map l‖
        _ ≤ π * qR + 2 * π * |rR| := h1
        _ ≤ 3 * π * qR + 2 * π * 1 := by nlinarith [Real.pi_pos, hr_abs]
        _ ≤ 3 * π * ((4 / (π * T)) * Real.exp (π * (T / 4) * qR)) +
              2 * π * Real.exp (π * (T / 4) * qR) :=
            add_le_add (mul_le_mul_of_nonneg_left hq_exp (by positivity))
              (mul_le_mul_of_nonneg_left h1_exp (by positivity))
        _ = C₁ * Real.exp (π * (T / 4) * qR) := by
            dsimp [C₁]; field_simp [Real.pi_pos.ne', hT.ne']; ring
    have hg_norm : ‖g_term l p‖ ≤ Real.exp (-π * (3 * T / 4) * qR + C₂) := by
      dsimp only [g_term]
      rw [hL_apply, Complex.norm_exp, Real.exp_le_exp]
      have hre : (π * I * (e8QuadInt l : ℂ) * p.1 + 2 * π * I * (e8LinInt l : ℂ) * p.2).re =
          -π * p.1.im * qR - 2 * π * rR * p.2.im := by
        rw [show π * I * (e8QuadInt l : ℂ) * p.1 = ((π * qR : ℝ) : ℂ) * p.1 * I by
            dsimp [qR]; push_cast; ring,
          show 2 * π * I * (e8LinInt l : ℂ) * p.2 = ((2 * π * rR : ℝ) : ℂ) * p.2 * I by
            dsimp [rR]; push_cast; ring,
          Complex.add_re, Complex.mul_I_re, Complex.mul_I_re, Complex.im_ofReal_mul,
          Complex.im_ofReal_mul]
        ring
      rw [hre]
      have hlin : -2 * π * rR * p.2.im ≤ 2 * π * S * |rR| := by
        have habs : -(rR * p.2.im) ≤ |rR * p.2.im| := neg_le_abs _
        rw [abs_mul] at habs
        have hmul : |rR| * |p.2.im| ≤ |rR| * S :=
          mul_le_mul_of_nonneg_left hp.2.le (abs_nonneg _)
        nlinarith [Real.pi_pos]
      have hamgm : 2 * π * S * |rR| ≤ π * (T / 8) * rR ^ 2 + C₂ := by
        dsimp [C₂]
        have hdiv : 0 ≤ π / (8 * T) * (T * |rR| - 8 * S) ^ 2 := by positivity
        rw [← sub_nonneg]
        convert hdiv using 1
        rw [← sq_abs rR]
        field_simp [hT.ne']; ring
      have hr2_bound : π * (T / 8) * rR ^ 2 ≤ π * (T / 4) * qR :=
        calc π * (T / 8) * rR ^ 2
          _ ≤ π * (T / 8) * (2 * qR) := mul_le_mul_of_nonneg_left hr_sq (by positivity)
          _ = π * (T / 4) * qR := by ring
      have hquad_part : π * T * qR ≤ π * p.1.im * qR :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.1.le Real.pi_pos.le) hq_nn
      have hcomb : -π * T * qR + π * (T / 4) * qR + C₂ = -π * (3 * T / 4) * qR + C₂ := by ring
      linarith
    rw [norm_smul, hu₀_eq l]
    calc
      ‖g_term l p‖ * ‖L_map l‖
        ≤ Real.exp (-π * (3 * T / 4) * qR + C₂) * (C₁ * Real.exp (π * (T / 4) * qR)) :=
          mul_le_mul hg_norm hL_norm (norm_nonneg _) (by positivity)
      _ = (C₁ * Real.exp C₂) * Real.exp (-π * (T / 2) * qR) := by
          rw [mul_left_comm _ C₁ _, ← Real.exp_add, show -π * (3 * T / 4) * qR + C₂ +
            π * (T / 4) * qR = C₂ + (-π * (T / 2) * qR) by ring, Real.exp_add]; ring
  have hsum_p₀ : Summable (fun l : Fin 8 → ℤ ↦ g_term l p₀) :=
    (summable_latticeJacobiThetaTerm isEvenPosDefGram_e8GramMatrix.posDef
      (ofComplex p₀.1) (Pi.single 0 p₀.2)).congr fun l ↦ hg_eq l p₀ hp₀U
  have htsum := hasFDerivAt_tsum_of_isPreconnected (hu₀_sum.mul_left (C₁ * Real.exp C₂))
    hUo hUp hfderiv hbound hp₀U hsum_p₀ hp₀U
  have hev : (fun p : ℂ × ℂ ↦ ∑' l : Fin 8 → ℤ, g_term l p) =ᶠ[𝓝 p₀]
      fun p : ℂ × ℂ ↦ e8JacobiTheta (ofComplex p.1) p.2 := by
    filter_upwards [hUo.mem_nhds hp₀U] with p hp
    unfold e8JacobiTheta
    rw [latticeJacobiTheta_def]
    exact tsum_congr fun l ↦ (hg_eq l p hp).symm
  exact (htsum.congr_of_eventuallyEq hev.symm).differentiableAt.differentiableWithinAt

private lemma denom_mul_SL2Z (g h : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom (↑(g * h) : GL (Fin 2) ℝ) τ =
      UpperHalfPlane.denom g ↑(h • τ) * UpperHalfPlane.denom h τ := by
  have hd : UpperHalfPlane.denom h τ ≠ 0 := UpperHalfPlane.denom_ne_zero h τ
  have hsmul : ((h • τ : ℍ) : ℂ) =
      ((h 0 0 : ℂ) * (τ : ℂ) + (h 0 1 : ℂ)) / UpperHalfPlane.denom h τ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.denom_apply]; simp
  rw [ModularGroup.denom_apply (g * h), ModularGroup.denom_apply g, hsmul]
  field_simp [hd]
  rw [ModularGroup.denom_apply h]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul]
  ring

private lemma e8JacobiTheta_modular_transform (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    e8JacobiTheta (γ • τ) (z / UpperHalfPlane.denom γ τ) =
      UpperHalfPlane.denom γ τ ^ (4 : ℤ) *
        cexp (2 * π * I * ((1 : ℂ) * (γ 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom γ τ)) *
        e8JacobiTheta τ z := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]; trivial
  induction hγ using Subgroup.closure_induction generalizing τ z with
  | one =>
    rw [one_smul, show UpperHalfPlane.denom (1 : SL(2, ℤ)) τ = 1 by simp,
      show ((1 : SL(2, ℤ)) 1 0 : ℂ) = 0 by simp]
    simp
  | mem g hg =>
    rcases hg with rfl | rfl
    · have hS10 : (ModularGroup.S 1 0 : ℂ) = 1 := by simp [ModularGroup.coe_S]
      have hSd : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := ModularGroup.denom_S τ
      unfold e8JacobiTheta
      rw [hSd, hS10,
        show (Pi.single (0 : Fin 8) (z / (τ : ℂ)) : Fin 8 → ℂ) =
          fun i : Fin 8 ↦ (Pi.single 0 z : Fin 8 → ℂ) i / (τ : ℂ) by
            ext i; by_cases hi : i = 0 <;> simp [hi],
        latticeJacobiTheta_S_smul isEvenPosDefGram_e8GramMatrix.isSymm
          isEvenPosDefGram_e8GramMatrix.posDef det_e8GramMatrix τ (Pi.single 0 z),
        gramQuad_e8_single]
      have hpow : ((τ : ℂ) / I) ^ (((8 : ℕ) : ℂ) / 2) = (τ : ℂ) ^ (4 : ℤ) := by
        rw [show (((8 : ℕ) : ℂ) / 2) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, div_pow,
          show I ^ 4 = (I ^ 2) ^ 2 by ring, Complex.I_sq]
        norm_num
      rw [hpow]; congr 2; congr 1; ring
    · have hT10 : (ModularGroup.T 1 0 : ℂ) = 0 := by simp [ModularGroup.coe_T]
      have hTd : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
        rw [ModularGroup.denom_apply]; simp [ModularGroup.coe_T]
      unfold e8JacobiTheta
      rw [hTd, hT10, div_one, one_zpow, one_mul, mul_zero, zero_mul, zero_div, mul_zero,
        Complex.exp_zero, one_mul]
      exact latticeJacobiTheta_T_smul isEvenPosDefGram_e8GramMatrix τ (Pi.single 0 z)
  | mul g h _ _ ihg ihh =>
    have hd_h : UpperHalfPlane.denom h τ ≠ 0 := UpperHalfPlane.denom_ne_zero h τ
    have hd_g : UpperHalfPlane.denom g ↑(h • τ) ≠ 0 := UpperHalfPlane.denom_ne_zero g (h • τ)
    have hdet : (h 0 0 : ℂ) * (h 1 1 : ℂ) - (h 0 1 : ℂ) * (h 1 0 : ℂ) = 1 := by
      exact_mod_cast Matrix.det_fin_two h.1 ▸ h.2
    have hdmul : UpperHalfPlane.denom (↑(g * h) : GL (Fin 2) ℝ) τ =
        UpperHalfPlane.denom g ↑(h • τ) * UpperHalfPlane.denom h τ := denom_mul_SL2Z g h τ
    rw [mul_smul, hdmul, ← div_div, div_right_comm, ihg (h • τ) (z / UpperHalfPlane.denom h τ),
      ihh τ z, mul_zpow]
    have hexp_eq :
        cexp (2 * π * I * (1 * (g 1 0 : ℂ) * (z / UpperHalfPlane.denom h τ) ^ 2 /
            UpperHalfPlane.denom g ↑(h • τ))) *
          cexp (2 * π * I * (1 * (h 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom h τ)) =
        cexp (2 * π * I * (1 * ((g * h) 1 0 : ℂ) * z ^ 2 /
            (UpperHalfPlane.denom g ↑(h • τ) * UpperHalfPlane.denom h τ))) := by
      rw [← Complex.exp_add]; congr 1
      have hcoc : (g 1 0 : ℂ) + (h 1 0 : ℂ) * UpperHalfPlane.denom h τ *
            UpperHalfPlane.denom g ↑(h • τ) =
          ((g * h) 1 0 : ℂ) * UpperHalfPlane.denom h τ := by
        rw [mul_assoc, mul_comm (UpperHalfPlane.denom h τ) _, ← hdmul,
          ModularGroup.denom_apply, ModularGroup.denom_apply]
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Int.cast_add, Int.cast_mul]
        linear_combination -(g 1 0 : ℂ) * hdet
      have hfrac : (g 1 0 : ℂ) * (z / UpperHalfPlane.denom h τ) ^ 2 /
            UpperHalfPlane.denom g ↑(h • τ) +
          (h 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom h τ =
          ((g * h) 1 0 : ℂ) * z ^ 2 /
            (UpperHalfPlane.denom g ↑(h • τ) * UpperHalfPlane.denom h τ) := by
        field_simp [hd_h, hd_g]
        linear_combination z ^ 2 * hcoc
      linear_combination 2 * π * I * hfrac
    linear_combination UpperHalfPlane.denom g ↑(h • τ) ^ (4 : ℤ) *
      UpperHalfPlane.denom h τ ^ (4 : ℤ) * e8JacobiTheta τ z * hexp_eq
  | inv g _ ihg =>
    let g' : SL(2, ℤ) := g⁻¹
    change e8JacobiTheta (g' • τ) (z / UpperHalfPlane.denom g' τ) =
      UpperHalfPlane.denom g' τ ^ (4 : ℤ) *
        cexp (2 * π * I * (1 * (g' 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom g' τ)) *
        e8JacobiTheta τ z
    have hd_inv : UpperHalfPlane.denom g' τ ≠ 0 := UpperHalfPlane.denom_ne_zero g' τ
    have hd_prod : UpperHalfPlane.denom g ↑(g' • τ) * UpperHalfPlane.denom g' τ = 1 := by
      have hm := denom_mul_SL2Z g g' τ
      rw [show g * g' = 1 from mul_inv_cancel g,
        show UpperHalfPlane.denom (↑(1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = 1 by simp] at hm
      exact hm.symm
    have hd_g : UpperHalfPlane.denom g ↑(g' • τ) ≠ 0 := UpperHalfPlane.denom_ne_zero g (g' • τ)
    have hc_inv : (g' 1 0 : ℂ) = -(g 1 0 : ℂ) := by
      simp [g', Matrix.SpecialLinearGroup.SL2_inv_expl]
    have hstep := ihg (g' • τ) (z / UpperHalfPlane.denom g' τ)
    rw [show g • g' • τ = τ from smul_inv_smul g τ, div_div,
      mul_comm (UpperHalfPlane.denom g' τ), hd_prod, div_one] at hstep
    have hpow : UpperHalfPlane.denom g' τ ^ (4 : ℤ) *
        UpperHalfPlane.denom g ↑(g' • τ) ^ (4 : ℤ) = 1 := by
      rw [← mul_zpow, mul_comm, hd_prod, one_zpow]
    set E₁ := cexp (2 * π * I * (1 * (g' 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom g' τ))
    set E₂ := cexp (2 * π * I * (1 * (g 1 0 : ℂ) * (z / UpperHalfPlane.denom g' τ) ^ 2 /
      UpperHalfPlane.denom g ↑(g' • τ)))
    have hexp : E₁ * E₂ = 1 := by
      dsimp only [E₁, E₂]
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2
      have hfrac : (g' 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom g' τ +
          (g 1 0 : ℂ) * (z / UpperHalfPlane.denom g' τ) ^ 2 /
            UpperHalfPlane.denom g ↑(g' • τ) = 0 := by
        rw [hc_inv]; field_simp [hd_inv, hd_g]
        linear_combination -(g 1 0 : ℂ) * z ^ 2 * hd_prod
      linear_combination 2 * π * I * hfrac
    calc
      e8JacobiTheta (g' • τ) (z / UpperHalfPlane.denom g' τ)
        = (UpperHalfPlane.denom g' τ ^ (4 : ℤ) * UpperHalfPlane.denom g ↑(g' • τ) ^ (4 : ℤ)) *
            (E₁ * E₂) * e8JacobiTheta (g' • τ) (z / UpperHalfPlane.denom g' τ) := by
              rw [hpow, hexp, one_mul, one_mul]
      _ = UpperHalfPlane.denom g' τ ^ (4 : ℤ) * E₁ *
            (UpperHalfPlane.denom g ↑(g' • τ) ^ (4 : ℤ) * E₂ *
              e8JacobiTheta (g' • τ) (z / UpperHalfPlane.denom g' τ)) := by ring
      _ = UpperHalfPlane.denom g' τ ^ (4 : ℤ) * E₁ * e8JacobiTheta τ z := by rw [← hstep]

private def e8IndexMap (l : Fin 8 → ℤ) : ℕ × ℤ :=
  ((e8QuadInt l).toNat / 2, e8LinInt l)

private lemma e8QuadInt_eq_two_mul_fst (l : Fin 8 → ℤ) :
    e8QuadInt l = 2 * ((e8IndexMap l).1 : ℤ) := by
  obtain ⟨k, hk⟩ := gramBilin_int_even isEvenPosDefGram_e8GramMatrix l
  have hq_nn : 0 ≤ e8QuadInt l := e8QuadInt_nonneg l
  change e8QuadInt l = 2 * (((e8QuadInt l).toNat / 2 : ℕ) : ℤ)
  have hk_eq : e8QuadInt l = 2 * k := by rw [e8QuadInt, hk]; ring
  omega

private lemma finite_fiber_e8IndexMap (p : ℕ × ℤ) :
    (e8IndexMap ⁻¹' {p}).Finite := by
  let L := TauCeti.IntegralLattice.typeE₈RootLattice
  have hmem : ∀ l : Fin 8 → ℤ, (fun j : Fin 8 ↦ (l j : ℚ)) ∈ L.carrier := fun l ↦
    (TauCeti.IntegralLattice.mem_typeE₈RootLattice_carrier_iff _).mpr fun i ↦ ⟨l i, rfl⟩
  let emb : (Fin 8 → ℤ) → L := fun l ↦ ⟨fun j ↦ (l j : ℚ), hmem l⟩
  have hemb_inj : Function.Injective emb := fun l₁ l₂ h ↦ by
    ext i
    have hval : (l₁ i : ℚ) = (l₂ i : ℚ) := congrFun (congrArg Subtype.val h) i
    exact Int.cast_injective hval
  have hshell : {x : L | L.norm x ≤ (2 * (p.1 : ℚ))}.Finite :=
    TauCeti.IntegralLattice.isPosDef_typeE₈RootLattice.finite_setOf_norm_le (2 * (p.1 : ℚ))
  refine (hshell.preimage hemb_inj.injOn).subset fun l hl ↦ ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hl
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, emb, L]
  rw [TauCeti.IntegralLattice.norm_typeE₈RootLattice_intCast]
  have hq : ((l ᵥ* CartanMatrix.E 8) ⬝ᵥ l : ℤ) = e8QuadInt l := by
    unfold e8QuadInt e8GramMatrix
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hq, e8QuadInt_eq_two_mul_fst l, hl]
  push_cast; exact le_rfl

private lemma jacobiSlashInt_e8JacobiTheta (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    JacobiModular.jacobiSlashInt 4 1 γ (fun q : ℍ × ℂ ↦ e8JacobiTheta q.1 q.2) (τ, z) =
      e8JacobiTheta τ z := by
  rw [jacobiSlashInt_eq, Nat.cast_one, e8JacobiTheta_modular_transform γ τ z]
  have hd_ne : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hp : UpperHalfPlane.denom γ τ ^ (-(4 : ℤ)) * UpperHalfPlane.denom γ τ ^ (4 : ℤ) = 1 := by
    rw [← zpow_add₀ hd_ne, neg_add_cancel, zpow_zero]
  have he : cexp (-2 * π * I * (1 * (γ 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom γ τ)) *
      cexp (2 * π * I * (1 * (γ 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom γ τ)) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  calc
    UpperHalfPlane.denom γ τ ^ (-(4 : ℤ)) *
        cexp (-2 * π * I * (1 * (γ 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom γ τ)) *
        (UpperHalfPlane.denom γ τ ^ (4 : ℤ) *
          cexp (2 * π * I * (1 * (γ 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom γ τ)) *
          e8JacobiTheta τ z)
      = (UpperHalfPlane.denom γ τ ^ (-(4 : ℤ)) * UpperHalfPlane.denom γ τ ^ (4 : ℤ)) *
          (cexp (-2 * π * I * (1 * (γ 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom γ τ)) *
            cexp (2 * π * I * (1 * (γ 1 0 : ℂ) * z ^ 2 / UpperHalfPlane.denom γ τ))) *
          e8JacobiTheta τ z := by ring
    _ = e8JacobiTheta τ z := by rw [hp, he, one_mul, one_mul]

private lemma heisenbergSlash_e8JacobiTheta (a b : ℤ) (τ : ℍ) (z : ℂ) :
    JacobiModular.heisenbergSlash 1 (a, b) (fun q : ℍ × ℂ ↦ e8JacobiTheta q.1 q.2) (τ, z) =
      e8JacobiTheta τ z := by
  simp only [JacobiModular.heisenbergSlash_apply, Complex.ofReal_intCast]
  unfold e8JacobiTheta
  rw [show (Pi.single (0 : Fin 8) (z + (a : ℂ) * (τ : ℂ) + (b : ℂ)) : Fin 8 → ℂ) =
      fun i : Fin 8 ↦ (Pi.single 0 z : Fin 8 → ℂ) i +
        ((Pi.single 0 a : Fin 8 → ℤ) i : ℂ) * (τ : ℂ) +
        ((Pi.single 0 b : Fin 8 → ℤ) i : ℂ) by
      ext i; by_cases hi : i = 0 <;> simp [hi],
    latticeJacobiTheta_add_lattice isEvenPosDefGram_e8GramMatrix.isSymm τ (Pi.single 0 z)
      (Pi.single 0 a) (Pi.single 0 b),
    show (fun i : Fin 8 ↦ ((Pi.single 0 a : Fin 8 → ℤ) i : ℂ)) = Pi.single 0 (a : ℂ) by
      ext i; by_cases hi : i = 0 <;> simp [hi],
    gramBilin_e8_single_single, gramBilin_e8_single_single, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  have hexp : 2 * π * I * ((1 : ℕ) : ℂ) * ((a : ℂ) ^ 2 * (τ : ℂ) + 2 * (a : ℂ) * z) +
      (-π * I * (τ : ℂ) * (2 * (a : ℂ) * (a : ℂ)) + -2 * π * I * (2 * z * (a : ℂ))) = 0 := by
    push_cast; ring
  rw [hexp, Complex.exp_zero, one_mul]

/-- `e8JacobiTheta` admits a unit-cusp-width (`h = 1`) Jacobi Fourier expansion of weight `4`
and index `1`. -/
theorem hasUnitWidthFourierExpansion_e8JacobiTheta :
    HasUnitWidthFourierExpansion 4 1 (fun p : ℍ × ℂ ↦ e8JacobiTheta p.1 p.2) := by
  intro γ
  let b : ℕ × ℤ → ℂ := fun nr ↦ (Nat.card (e8IndexMap ⁻¹' {nr}) : ℂ)
  refine ⟨b, fun nr hne ↦ ?_, fun ⟨τ, z⟩ ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hemp : IsEmpty (e8IndexMap ⁻¹' {nr}) := ⟨fun ⟨l, hl⟩ ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hl
      have hq := e8QuadInt_eq_two_mul_fst l
      have hr : e8LinInt l = nr.2 := congrArg Prod.snd hl
      have hn : ((e8IndexMap l).1 : ℤ) = (nr.1 : ℤ) := by rw [hl]
      have hle := e8LinInt_sq_le_two_mul_e8QuadInt l
      rw [hr, hq, hn] at hle
      omega⟩
    apply hne
    dsimp only [b]
    rw [@Nat.card_of_isEmpty _ hemp, Nat.cast_zero]
  · rw [jacobiSlashInt_e8JacobiTheta]
    unfold e8JacobiTheta
    rw [latticeJacobiTheta_def]
    have hfib := (summable_latticeJacobiThetaTerm isEvenPosDefGram_e8GramMatrix.posDef τ
      (Pi.single 0 z)).hasSum.tsum_fiberwise e8IndexMap
    refine hfib.congr_fun fun nr ↦ ?_
    have hfin_sub : Finite (e8IndexMap ⁻¹' {nr}) := (finite_fiber_e8IndexMap nr).to_subtype
    let _ : Fintype (e8IndexMap ⁻¹' {nr}) := Fintype.ofFinite _
    have hterm_eq : ∀ x : e8IndexMap ⁻¹' {nr},
        latticeJacobiThetaTerm e8GramMatrix x.1 τ (Pi.single 0 z) =
          cexp (2 * π * I * ((nr.1 : ℂ) * (τ : ℂ) + (nr.2 : ℂ) * z)) := by
      rintro ⟨l, hl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hl
      have hq : (e8QuadInt l : ℂ) = 2 * (nr.1 : ℂ) := by
        have := e8QuadInt_eq_two_mul_fst l; rw [hl] at this; exact_mod_cast this
      have hr : (e8LinInt l : ℂ) = (nr.2 : ℂ) := by rw [← congrArg Prod.snd hl]; rfl
      rw [latticeJacobiThetaTerm_e8_eq, hq, hr]
      congr 1; ring
    rw [tsum_fintype, Finset.sum_congr rfl fun x _ ↦ hterm_eq x, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- The level-one Jacobi form `E_{4, 1} : JacobiModular.JacobiForm 4 1 ⊤` constructed from
`e8JacobiTheta`. -/
def e8JacobiForm : JacobiModular.JacobiForm 4 1 ⊤ where
  toFun p := e8JacobiTheta p.1 p.2
  holo' := by
    rw [JacobiModular.isJacobiHolomorphic_def,
      show {p : ℂ × ℂ | 0 < p.1.im} = {τ : ℂ | 0 < τ.im} ×ˢ Set.univ by ext ⟨τ, z⟩; simp]
    exact differentiableOn_e8JacobiTheta
  modular_slash_eq' γ _ := by
    ext ⟨τ, z⟩
    exact jacobiSlashInt_e8JacobiTheta γ τ z
  heisenberg_slash_eq' a b := by
    ext ⟨τ, z⟩
    exact heisenbergSlash_e8JacobiTheta a b τ z
  fourier' := hasUnitWidthFourierExpansion_e8JacobiTheta.hasJacobiFourierExpansion

/-- Evaluation of `e8JacobiForm` at `(τ, z)` equals `e8JacobiTheta τ z`. -/
theorem e8JacobiForm_apply (τ : ℍ) (z : ℂ) : e8JacobiForm (τ, z) = e8JacobiTheta τ z := by rfl

/-- `e8JacobiForm` refined with congruence-subgroup level and unit-cusp-width (`h = 1`) Fourier
expansion on `⊤ = SL(2, ℤ)`. -/
def e8JacobiFormUnitWidth : IsJacobiFormUnitWidth 4 1 ⊤ where
  toJacobiForm := e8JacobiForm
  isCongruence' :=
    CongruenceSubgroup.isCongruenceSubgroup_trans (CongruenceSubgroup.Gamma 1) ⊤ le_top
      (CongruenceSubgroup.Gamma_is_cong_sub 1)
  unit_fourier' := hasUnitWidthFourierExpansion_e8JacobiTheta

/-- Evaluation of `e8JacobiFormUnitWidth` at `(τ, z)` equals `e8JacobiTheta τ z`. -/
theorem e8JacobiFormUnitWidth_apply (τ : ℍ) (z : ℂ) :
    e8JacobiFormUnitWidth (τ, z) = e8JacobiTheta τ z := by rfl

/-- Nonvanishing `e8JacobiTheta I (I / 2) ≠ 0` at the imaginary half-period `(I, I / 2)`. -/
theorem e8JacobiTheta_I_half_I_ne_zero :
    e8JacobiTheta UpperHalfPlane.I ((Complex.I : ℂ) / 2) ≠ 0 := by
  intro h0
  have hsum : Summable (fun l : Fin 8 → ℤ ↦
      latticeJacobiThetaTerm e8GramMatrix l UpperHalfPlane.I (Pi.single 0 (I / 2))) :=
    summable_latticeJacobiThetaTerm isEvenPosDefGram_e8GramMatrix.posDef UpperHalfPlane.I _
  have hre_term : ∀ l : Fin 8 → ℤ,
      (latticeJacobiThetaTerm e8GramMatrix l UpperHalfPlane.I (Pi.single 0 (I / 2))).re =
        Real.exp (-π * (e8QuadInt l : ℝ) - π * (e8LinInt l : ℝ)) := by
    intro l
    rw [latticeJacobiThetaTerm_e8_eq, UpperHalfPlane.coe_I,
      show π * I * (e8QuadInt l : ℂ) * I + 2 * π * I * (e8LinInt l : ℂ) * (I / 2) =
        ((-π * (e8QuadInt l : ℝ) - π * (e8LinInt l : ℝ) : ℝ) : ℂ) by
          push_cast
          rw [show (π : ℂ) * I * (e8QuadInt l : ℂ) * I +
              2 * (π : ℂ) * I * (e8LinInt l : ℂ) * (I / 2) =
            ((π : ℂ) * (e8QuadInt l : ℂ) + (π : ℂ) * (e8LinInt l : ℂ)) * I ^ 2 by ring,
            Complex.I_sq]; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hre_sum : Summable (fun l : Fin 8 → ℤ ↦
      (latticeJacobiThetaTerm e8GramMatrix l UpperHalfPlane.I (Pi.single 0 (I / 2))).re) :=
    Complex.reCLM.summable hsum
  have h1_le : (1 : ℝ) ≤ (e8JacobiTheta UpperHalfPlane.I (I / 2)).re := by
    unfold e8JacobiTheta
    rw [latticeJacobiTheta_def, Complex.re_tsum hsum]
    have hle := Summable.le_tsum hre_sum (0 : Fin 8 → ℤ) fun l _ ↦ by
      rw [hre_term]; exact (Real.exp_pos _).le
    rwa [latticeJacobiThetaTerm_zero, Complex.one_re] at hle
  rw [h0, Complex.zero_re] at h1_le
  linarith

/-! ### 3. Disproof of the Unnormalized Specialization Formula (Theorem 8.2) -/

/-- On every finite-index subgroup `Γ' ≤ SL(2, ℤ)`, the unnormalized specialization
`τ ↦ exp(1 * (1/2)^2 * τ) * e8JacobiTheta τ ((1/2) * τ + 0)` (omitting `2 π i` in the exponent) is
not the underlying function of any weight-`4` modular form on `Γ'`. -/
theorem not_exists_modularForm_e8JacobiTheta_missing_two_pi_I
    (Γ' : Subgroup SL(2, ℤ)) [Γ'.FiniteIndex] :
    ¬ ∃ F : ModularForm (Γ'.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4,
      ⇑F = fun τ : ℍ ↦
        Complex.exp ((1 : ℂ) * ((1 / 2 : ℚ) : ℂ) ^ 2 * (τ : ℂ)) *
          e8JacobiTheta τ (((1 / 2 : ℚ) : ℂ) * (τ : ℂ) + ((0 : ℚ) : ℂ)) := by
  rintro ⟨F, hF⟩
  obtain ⟨N, hN, hu, -⟩ := exists_transvection_mem_of_finiteIndex Γ'
  let u₀ : SL(2, ℤ) :=
    Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (N : ℤ)
  let γ : SL(2, ℤ) := u₀ ^ 2
  have hγ_mem : γ ∈ Γ' := Γ'.pow_mem hu 2
  have hγ_eq : γ = ModularGroup.T ^ (2 * (N : ℤ)) := by
    dsimp only [γ]; rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u₀, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
        ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hγ_denom : UpperHalfPlane.denom γ UpperHalfPlane.I = 1 := by
    rw [hγ_eq, ModularGroup.denom_apply]; simp [ModularGroup.coe_T_zpow]
  have hγ_smul : ((γ • UpperHalfPlane.I : ℍ) : ℂ) = I + 2 * (N : ℂ) := by
    rw [hγ_eq, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]
    push_cast; ring
  have hslash : (F : ℍ → ℂ) (γ • UpperHalfPlane.I) = F UpperHalfPlane.I := by
    have hs := congrFun (F.slash_action_eq' _ ⟨γ, hγ_mem, rfl⟩) UpperHalfPlane.I
    change ((F : ℍ → ℂ) ∣[(4 : ℤ)] γ) UpperHalfPlane.I = F UpperHalfPlane.I at hs
    rwa [SL_slash_apply, hγ_denom, one_zpow, mul_one] at hs
  rw [hF] at hslash
  dsimp only at hslash
  have htheta_inv : e8JacobiTheta (γ • UpperHalfPlane.I)
        (((1 / 2 : ℚ) : ℂ) * ↑(γ • UpperHalfPlane.I) + ((0 : ℚ) : ℂ)) =
      e8JacobiTheta UpperHalfPlane.I (I / 2) := by
    have hmod : JacobiModular.jacobiSlashInt 4 1 γ ⇑e8JacobiForm
          (UpperHalfPlane.I, I / 2 + (N : ℂ)) =
        e8JacobiForm (UpperHalfPlane.I, I / 2 + (N : ℂ)) :=
      congrFun (e8JacobiForm.modular_slash_eq' γ trivial) _
    rw [jacobiSlashInt_eq, e8JacobiForm_apply, e8JacobiForm_apply] at hmod
    have hc0 : (γ 1 0 : ℂ) = 0 := by rw [hγ_eq]; simp [ModularGroup.coe_T_zpow]
    simp only [hγ_denom, hc0, div_one, one_zpow, one_mul, mul_zero, zero_mul,
      Complex.exp_zero] at hmod
    have hz_eq : ((1 / 2 : ℚ) : ℂ) * ↑(γ • UpperHalfPlane.I) + ((0 : ℚ) : ℂ) =
        I / 2 + (N : ℂ) := by
      rw [hγ_smul]; push_cast; ring
    have hell : JacobiModular.heisenbergSlash 1 (((0 : ℤ) : ℝ), (((N : ℤ) : ℝ)))
          ⇑e8JacobiForm (UpperHalfPlane.I, I / 2) =
        e8JacobiForm (UpperHalfPlane.I, I / 2) :=
      congrFun (e8JacobiForm.heisenberg_slash_eq' 0 (N : ℤ)) _
    simp only [Int.cast_zero, Int.cast_natCast, JacobiModular.heisenbergSlash_apply, Nat.cast_one,
      mul_one, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      UpperHalfPlane.coe_I, zero_mul, mul_zero, add_zero, Complex.exp_zero,
      Complex.ofReal_natCast, e8JacobiForm_apply, one_mul] at hell
    rw [hz_eq, hmod, hell]
  have htheta_I : e8JacobiTheta UpperHalfPlane.I
        (((1 / 2 : ℚ) : ℂ) * (UpperHalfPlane.I : ℂ) + ((0 : ℚ) : ℂ)) =
      e8JacobiTheta UpperHalfPlane.I (I / 2) := by
    congr 1; rw [UpperHalfPlane.coe_I]; push_cast; ring
  rw [htheta_inv, htheta_I, hγ_smul, UpperHalfPlane.coe_I] at hslash
  have hexp_split : cexp (1 * ((1 / 2 : ℚ) : ℂ) ^ 2 * (I + 2 * (N : ℂ))) =
      cexp ((N : ℂ) / 2) * cexp (1 * ((1 / 2 : ℚ) : ℂ) ^ 2 * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_split] at hslash
  have hne : cexp (1 * ((1 / 2 : ℚ) : ℂ) ^ 2 * I) * e8JacobiTheta UpperHalfPlane.I (I / 2) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) e8JacobiTheta_I_half_I_ne_zero
  have hexp_one : cexp ((N : ℂ) / 2) = 1 :=
    mul_right_cancel₀ hne (by linear_combination hslash)
  have hnorm := congrArg norm hexp_one
  rw [Complex.norm_exp, norm_one, show ((N : ℂ) / 2).re = (N : ℝ) / 2 by simp,
    Real.exp_eq_one_iff] at hnorm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  linarith

/-- Disproof of the verbatim specialization claim omitting `2 π i`: it is false that for every
unit-cusp-width Jacobi form `φ` of weight `k` and index `m` on `Γ` and every `lam, mu : ℚ`, the
function `τ ↦ exp(m * lam^2 * τ) * φ (τ, lam * τ + mu)` defines a weight-`k` modular form on some
finite-index subgroup `Γ' ≤ Γ`. -/
theorem not_forall_jacobi_specialization_missing_two_pi_I :
    ¬ ∀ (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (m : ℕ) (φ : IsJacobiFormUnitWidth k m Γ)
      (lam mu : ℚ), ∃ Γ' : Subgroup SL(2, ℤ), Γ' ≤ Γ ∧ Γ'.FiniteIndex ∧
        ∃ F : ModularForm (Γ'.map (Matrix.SpecialLinearGroup.mapGL ℝ)) k,
          ⇑F = fun τ : ℍ ↦
            Complex.exp ((m : ℂ) * (lam : ℂ) ^ 2 * (τ : ℂ)) *
              φ (τ, (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) := by
  intro hall
  obtain ⟨Γ', -, hfi, F, hF⟩ := hall ⊤ 4 1 e8JacobiFormUnitWidth (1 / 2) 0
  let _ : Γ'.FiniteIndex := hfi
  exact not_exists_modularForm_e8JacobiTheta_missing_two_pi_I Γ' ⟨F, by
    simpa only [e8JacobiFormUnitWidth_apply, Nat.cast_one] using hF⟩

/-! ### 4. Repaired Rational Elliptic Specialization into Modular Forms -/

/-- The rational elliptic specialization
`f(τ) = exp(2 π i m λ^2 τ) φ(τ, λ τ + μ)` of a two-variable function `φ : ℍ × ℂ → ℂ` at index `m`
and rational characteristics `(lam, mu) : ℚ × ℚ`. -/
def jacobiSpecialization (m : ℕ) (lam mu : ℚ) (φ : ℍ × ℂ → ℂ) (τ : ℍ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (lam : ℂ) ^ 2 * (τ : ℂ)) *
    φ (τ, (lam : ℂ) * (τ : ℂ) + (mu : ℂ))

/-- Pointwise evaluation of `jacobiSpecialization`. -/
theorem jacobiSpecialization_apply (m : ℕ) (lam mu : ℚ) (φ : ℍ × ℂ → ℂ) (τ : ℍ) :
    jacobiSpecialization m lam mu φ τ =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (lam : ℂ) ^ 2 * (τ : ℂ)) *
        φ (τ, (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) := by rfl

/-- The level subgroup `Γ ⊓ Γ(lcm(den λ, den μ)^2)` of `SL(2, ℤ)` attached to `Γ` and rational
characteristics `(lam, mu)`, depending only on `Γ`, `lam`, and `mu`. -/
def jacobiSpecializationSubgroup (Γ : Subgroup SL(2, ℤ)) (lam mu : ℚ) : Subgroup SL(2, ℤ) :=
  Γ ⊓ CongruenceSubgroup.Gamma ((Nat.lcm lam.den mu.den) ^ 2)

/-- Membership criterion for `jacobiSpecializationSubgroup`. -/
theorem mem_jacobiSpecializationSubgroup_iff {Γ : Subgroup SL(2, ℤ)} {lam mu : ℚ}
    {γ : SL(2, ℤ)} :
    γ ∈ jacobiSpecializationSubgroup Γ lam mu ↔
      γ ∈ Γ ∧ γ ∈ CongruenceSubgroup.Gamma ((Nat.lcm lam.den mu.den) ^ 2) := Iff.rfl

/-- `jacobiSpecializationSubgroup Γ lam mu` is a subgroup of `Γ`. -/
theorem jacobiSpecializationSubgroup_le (Γ : Subgroup SL(2, ℤ)) (lam mu : ℚ) :
    jacobiSpecializationSubgroup Γ lam mu ≤ Γ := inf_le_left

private lemma lcm_den_sq_ne_zero (lam mu : ℚ) : (Nat.lcm lam.den mu.den) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (Nat.lcm_ne_zero lam.den_nz mu.den_nz)

private lemma gamma_le_of_dvd {M N : ℕ} (h : M ∣ N) :
    CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma M := by
  intro γ hγ
  rw [CongruenceSubgroup.Gamma_mem] at hγ ⊢
  let φ : ZMod N →+* ZMod M := ZMod.castHom h (ZMod M)
  have hcast : ∀ x : ℤ, φ (x : ZMod N) = (x : ZMod M) := fun x ↦ by simp [φ]
  exact ⟨by simpa [hcast] using congrArg φ hγ.1,
    by simpa [hcast] using congrArg φ hγ.2.1,
    by simpa [hcast] using congrArg φ hγ.2.2.1,
    by simpa [hcast] using congrArg φ hγ.2.2.2⟩

/-- Whenever `Γ` is a congruence subgroup of `SL(2, ℤ)`, so is
`jacobiSpecializationSubgroup Γ lam mu`. -/
theorem isCongruenceSubgroup_jacobiSpecializationSubgroup {Γ : Subgroup SL(2, ℤ)}
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (lam mu : ℚ) :
    CongruenceSubgroup.IsCongruenceSubgroup (jacobiSpecializationSubgroup Γ lam mu) := by
  obtain ⟨N, hN, hNle⟩ := hΓ
  set M := (Nat.lcm lam.den mu.den) ^ 2
  refine ⟨N * M, mul_ne_zero hN (lcm_den_sq_ne_zero lam mu), le_inf ?_ ?_⟩
  · exact (gamma_le_of_dvd (dvd_mul_right N M)).trans hNle
  · exact gamma_le_of_dvd (dvd_mul_left M N)

/-- Whenever `Γ` is a congruence subgroup of `SL(2, ℤ)`,
`jacobiSpecializationSubgroup Γ lam mu` has finite index in `SL(2, ℤ)`. -/
theorem finiteIndex_jacobiSpecializationSubgroup {Γ : Subgroup SL(2, ℤ)}
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (lam mu : ℚ) :
    (jacobiSpecializationSubgroup Γ lam mu).FiniteIndex :=
  (isCongruenceSubgroup_jacobiSpecializationSubgroup hΓ lam mu).finiteIndex

private def specLam (γ : SL(2, ℤ)) (lam mu : ℚ) : ℚ :=
  lam * (γ 0 0 : ℚ) + mu * (γ 1 0 : ℚ)

private def specMu (γ : SL(2, ℤ)) (lam mu : ℚ) : ℚ :=
  lam * (γ 0 1 : ℚ) + mu * (γ 1 1 : ℚ)

/-- Slash transformation identity relating `(jacobiSpecialization m lam mu φ ∣[k] γ) τ` to
`JacobiModular.jacobiSlashInt k m γ φ` at transformed characteristics
`(specLam γ lam mu, specMu γ lam mu)`. -/
private lemma jacobiSpecialization_slash_SL2Z (k : ℤ) (m : ℕ) (lam mu : ℚ) (φ : ℍ × ℂ → ℂ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    (jacobiSpecialization m lam mu φ ∣[k] γ) τ =
      cexp (2 * π * I * (m : ℂ) *
          ((specLam γ lam mu : ℂ) * (specMu γ lam mu : ℂ) - (lam : ℂ) * (mu : ℂ))) *
        cexp (2 * π * I * (m : ℂ) * (specLam γ lam mu : ℂ) ^ 2 * (τ : ℂ)) *
        JacobiModular.jacobiSlashInt k m γ φ
          (τ, (specLam γ lam mu : ℂ) * (τ : ℂ) + (specMu γ lam mu : ℂ)) := by
  have hd_ne : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    exact_mod_cast Matrix.det_fin_two γ.1 ▸ γ.2
  have hsmul : ((γ • τ : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / UpperHalfPlane.denom γ τ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.denom_apply]
    simp
  have hz'_div : (lam : ℂ) * ↑(γ • τ) + (mu : ℂ) =
      ((specLam γ lam mu : ℂ) * (τ : ℂ) + (specMu γ lam mu : ℂ)) / UpperHalfPlane.denom γ τ := by
    rw [hsmul]; field_simp [hd_ne]
    rw [ModularGroup.denom_apply, specLam, specMu]; push_cast; ring
  rw [SL_slash_apply, jacobiSpecialization_apply, jacobiSlashInt_eq, hz'_div]
  have hexp : cexp (2 * π * I * (m : ℂ) * (lam : ℂ) ^ 2 * ↑(γ • τ)) =
      cexp (2 * π * I * (m : ℂ) *
          ((specLam γ lam mu : ℂ) * (specMu γ lam mu : ℂ) - (lam : ℂ) * (mu : ℂ))) *
        cexp (2 * π * I * (m : ℂ) * (specLam γ lam mu : ℂ) ^ 2 * (τ : ℂ)) *
        cexp (-2 * π * I * ((m : ℂ) * (γ 1 0 : ℂ) *
          ((specLam γ lam mu : ℂ) * (τ : ℂ) + (specMu γ lam mu : ℂ)) ^ 2 /
            UpperHalfPlane.denom γ τ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hpoly : (lam : ℂ) ^ 2 * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
          UpperHalfPlane.denom γ τ) =
        ((specLam γ lam mu : ℂ) * (specMu γ lam mu : ℂ) - (lam : ℂ) * (mu : ℂ)) +
          (specLam γ lam mu : ℂ) ^ 2 * (τ : ℂ) -
          (γ 1 0 : ℂ) * ((specLam γ lam mu : ℂ) * (τ : ℂ) + (specMu γ lam mu : ℂ)) ^ 2 /
            UpperHalfPlane.denom γ τ := by
      field_simp [hd_ne]
      rw [ModularGroup.denom_apply, specLam, specMu]; push_cast
      linear_combination -(lam : ℂ) *
        (((lam : ℂ) * (γ 0 0 : ℂ) + (mu : ℂ) * (γ 1 0 : ℂ)) * (τ : ℂ) +
          ((lam : ℂ) * (γ 0 1 : ℂ) + (mu : ℂ) * (γ 1 1 : ℂ))) * hdet
    rw [hsmul]
    linear_combination 2 * π * I * (m : ℂ) * hpoly
  rw [hexp]; ring

private lemma mdifferentiable_jacobiSpecialization {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {m : ℕ}
    (φ : JacobiModular.JacobiForm k m Γ) (lam mu : ℚ) :
    MDiff (jacobiSpecialization m lam mu φ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hholo : JacobiModular.IsJacobiHolomorphic ⇑φ := φ.holo'
  rw [JacobiModular.isJacobiHolomorphic_def] at hholo
  let g : ℂ → ℂ × ℂ := fun w ↦ (w, (lam : ℂ) * w + (mu : ℂ))
  have hg : DifferentiableOn ℂ g {w : ℂ | 0 < w.im} :=
    (differentiable_id.prodMk
      ((differentiable_id.const_mul (lam : ℂ)).add_const (mu : ℂ))).differentiableOn
  have hmaps : Set.MapsTo g {w : ℂ | 0 < w.im} {p : ℂ × ℂ | 0 < p.1.im} :=
    fun _ hw ↦ hw
  have hφ_comp : DifferentiableOn ℂ
      (fun w : ℂ ↦ φ (ofComplex w, (lam : ℂ) * w + (mu : ℂ))) {w : ℂ | 0 < w.im} :=
    hholo.comp hg hmaps
  have hexp : DifferentiableOn ℂ
      (fun w : ℂ ↦ cexp (2 * π * I * (m : ℂ) * (lam : ℂ) ^ 2 * w)) {w : ℂ | 0 < w.im} :=
    ((differentiable_id.const_mul _).cexp).differentiableOn
  refine (hexp.mul hφ_comp).congr fun w hw ↦ ?_
  rw [Pi.mul_apply, Function.comp_apply, jacobiSpecialization_apply,
    ofComplex_apply_of_im_pos hw, UpperHalfPlane.coe_mk]

private lemma rat_mul_lcm_den_eq_intCast (q : ℚ) (M : ℕ) (hM : q.den ∣ M) :
    ∃ z : ℤ, (z : ℚ) = q * (M : ℚ) := by
  obtain ⟨d, rfl⟩ := hM
  refine ⟨q.num * (d : ℤ), ?_⟩
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hqd : q * (q.den : ℚ) = (q.num : ℚ) := by
    have hnd := Rat.num_div_den q
    rw [div_eq_iff hden] at hnd
    exact hnd.symm
  push_cast
  rw [← mul_assoc, hqd]

private lemma slash_invariant_jacobiSpecialization {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {m : ℕ}
    (φ : JacobiModular.JacobiForm k m Γ) (lam mu : ℚ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ jacobiSpecializationSubgroup Γ lam mu) :
    jacobiSpecialization m lam mu φ ∣[k] γ = jacobiSpecialization m lam mu φ := by
  ext τ
  obtain ⟨hγΓ, hγL⟩ := mem_jacobiSpecializationSubgroup_iff.mp hγ
  set L : ℕ := Nat.lcm lam.den mu.den
  obtain ⟨lamL, hlamL⟩ := rat_mul_lcm_den_eq_intCast lam L (Nat.dvd_lcm_left _ _)
  obtain ⟨muL, hmuL⟩ := rat_mul_lcm_den_eq_intCast mu L (Nat.dvd_lcm_right _ _)
  rw [CongruenceSubgroup.Gamma_mem] at hγL
  have hdvd00 : ((L ^ 2 : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hγL.1, sub_self]
  have hdvd01 : ((L ^ 2 : ℕ) : ℤ) ∣ γ 0 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγL.2.1
  have hdvd10 : ((L ^ 2 : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγL.2.2.1
  have hdvd11 : ((L ^ 2 : ℕ) : ℤ) ∣ (γ 1 1 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hγL.2.2.2, sub_self]
  obtain ⟨u00, hu00⟩ := hdvd00
  obtain ⟨u01, hu01⟩ := hdvd01
  obtain ⟨u10, hu10⟩ := hdvd10
  obtain ⟨u11, hu11⟩ := hdvd11
  let p₀ : ℤ := lamL * u00 + muL * u10
  let q₀ : ℤ := lamL * u01 + muL * u11
  let pInt : ℤ := (L : ℤ) * p₀
  let qInt : ℤ := (L : ℤ) * q₀
  have hp_eq : specLam γ lam mu = lam + (pInt : ℚ) := by
    have h00 : (γ 0 0 : ℚ) = 1 + (L : ℚ) ^ 2 * (u00 : ℚ) := by
      have : γ 0 0 = 1 + ((L ^ 2 : ℕ) : ℤ) * u00 := by omega
      exact_mod_cast this
    have h10 : (γ 1 0 : ℚ) = (L : ℚ) ^ 2 * (u10 : ℚ) := by exact_mod_cast hu10
    dsimp [specLam, pInt, p₀]; rw [h00, h10]; push_cast
    linear_combination (L : ℚ) * (u00 : ℚ) * hlamL.symm + (L : ℚ) * (u10 : ℚ) * hmuL.symm
  have hq_eq : specMu γ lam mu = mu + (qInt : ℚ) := by
    have h01 : (γ 0 1 : ℚ) = (L : ℚ) ^ 2 * (u01 : ℚ) := by exact_mod_cast hu01
    have h11 : (γ 1 1 : ℚ) = 1 + (L : ℚ) ^ 2 * (u11 : ℚ) := by
      have : γ 1 1 = 1 + ((L ^ 2 : ℕ) : ℤ) * u11 := by omega
      exact_mod_cast this
    dsimp [specMu, qInt, q₀]; rw [h01, h11]; push_cast
    linear_combination (L : ℚ) * (u01 : ℚ) * hlamL.symm + (L : ℚ) * (u11 : ℚ) * hmuL.symm
  rw [jacobiSpecialization_slash_SL2Z k m lam mu φ γ τ]
  set z' : ℂ := (specLam γ lam mu : ℂ) * (τ : ℂ) + (specMu γ lam mu : ℂ)
  have hmod_cancel : JacobiModular.jacobiSlashInt k m γ ⇑φ (τ, z') = ⇑φ (τ, z') :=
    congrFun (φ.modular_slash_eq' γ hγΓ) (τ, z')
  rw [hmod_cancel]
  have hz'_shift : z' = ((lam : ℂ) * (τ : ℂ) + (mu : ℂ)) + (pInt : ℂ) * (τ : ℂ) + (qInt : ℂ) := by
    dsimp [z']; rw [hp_eq, hq_eq]; push_cast; ring
  have hell : φ (τ, z') = cexp (-2 * π * I * (m : ℂ) *
      ((pInt : ℂ) ^ 2 * (τ : ℂ) + 2 * (pInt : ℂ) * ((lam : ℂ) * (τ : ℂ) + (mu : ℂ)))) *
      φ (τ, (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) := by
    have hraw : JacobiModular.heisenbergSlash m ((pInt : ℝ), (qInt : ℝ)) ⇑φ
          (τ, (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
        φ (τ, (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) :=
      congrFun (φ.heisenberg_slash_eq' pInt qInt) (τ, (lam : ℂ) * (τ : ℂ) + (mu : ℂ))
    simp only [JacobiModular.heisenbergSlash_apply, Complex.ofReal_intCast] at hraw
    rw [hz'_shift, ← hraw, ← mul_assoc, ← Complex.exp_add]
    have hzero : -2 * π * I * (m : ℂ) *
          ((pInt : ℂ) ^ 2 * (τ : ℂ) + 2 * (pInt : ℂ) * ((lam : ℂ) * (τ : ℂ) + (mu : ℂ))) +
        2 * π * I * (m : ℂ) *
          ((pInt : ℂ) ^ 2 * (τ : ℂ) + 2 * (pInt : ℂ) * ((lam : ℂ) * (τ : ℂ) + (mu : ℂ))) = 0 := by
      ring
    rw [hzero, Complex.exp_zero, one_mul]
  rw [hell, jacobiSpecialization_apply, ← mul_assoc]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add]
  let nInt : ℤ := (m : ℤ) * (lamL * q₀ - p₀ * muL + pInt * qInt)
  have hsplit :
      2 * π * I * (m : ℂ) *
          ((specLam γ lam mu : ℂ) * (specMu γ lam mu : ℂ) - (lam : ℂ) * (mu : ℂ)) +
          2 * π * I * (m : ℂ) * (specLam γ lam mu : ℂ) ^ 2 * (τ : ℂ) +
          -2 * π * I * (m : ℂ) *
            ((pInt : ℂ) ^ 2 * (τ : ℂ) + 2 * (pInt : ℂ) * ((lam : ℂ) * (τ : ℂ) + (mu : ℂ))) =
        2 * π * I * (m : ℂ) * (lam : ℂ) ^ 2 * (τ : ℂ) + (nInt : ℂ) * (2 * π * I) := by
    have hconst : specLam γ lam mu * specMu γ lam mu - lam * mu - 2 * (pInt : ℚ) * mu =
        (lamL * q₀ - p₀ * muL + pInt * qInt : ℤ) := by
      rw [hp_eq, hq_eq]; dsimp [pInt, qInt]; push_cast
      linear_combination -(q₀ : ℚ) * hlamL + (p₀ : ℚ) * hmuL
    have hconstC :
        (specLam γ lam mu : ℂ) * (specMu γ lam mu : ℂ) - (lam : ℂ) * (mu : ℂ) -
          2 * (pInt : ℂ) * (mu : ℂ) =
        ((lamL * q₀ - p₀ * muL + pInt * qInt : ℤ) : ℂ) := by exact_mod_cast hconst
    have hpC : (specLam γ lam mu : ℂ) = (lam : ℂ) + (pInt : ℂ) := by exact_mod_cast hp_eq
    dsimp [nInt]
    push_cast at hconstC ⊢
    rw [hpC] at hconstC ⊢
    linear_combination 2 * π * I * (m : ℂ) * hconstC
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma isBoundedAtImInfty_jacobiSpecialization_slash {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {m : ℕ} (φ : JacobiModular.JacobiForm k m Γ) (lam mu : ℚ) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (jacobiSpecialization m lam mu φ ∣[k] γ) := by
  have hfour : JacobiModular.HasJacobiFourierExpansion k m ⇑φ false := φ.fourier'
  rw [JacobiModular.hasJacobiFourierExpansion_def] at hfour
  obtain ⟨h, hh, b, hb0, hsum⟩ := hfour γ
  simp only [Bool.false_eq_true, ↓reduceIte] at hb0
  have hh_pos : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  let lam' : ℚ := specLam γ lam mu
  let mu' : ℚ := specMu γ lam mu
  let term₀ : ℕ × ℤ → ℂ := fun p ↦
    b p * cexp (2 * π * I * (((p.1 : ℂ) / (h : ℂ)) * (UpperHalfPlane.I : ℂ) +
      (p.2 : ℂ) * ((lam' : ℂ) * I)))
  have hsum₀ : Summable (fun p : ℕ × ℤ ↦ ‖term₀ p‖) :=
    (hsum (UpperHalfPlane.I, (lam' : ℂ) * I)).summable.norm
  let maj : ℕ × ℤ → ℝ := fun p ↦ Real.exp (-2 * π * (m : ℝ) * (lam' : ℝ) ^ 2) * ‖term₀ p‖
  have hmaj_sum : Summable maj := hsum₀.mul_left _
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨∑' p : ℕ × ℤ, maj p, 1, fun τ hτ ↦ ?_⟩
  rw [jacobiSpecialization_slash_SL2Z k m lam mu φ γ τ]
  set z' : ℂ := (lam' : ℂ) * (τ : ℂ) + (mu' : ℂ)
  have hphase_norm : ‖cexp (2 * π * I * (m : ℂ) *
      ((lam' : ℂ) * (mu' : ℂ) - (lam : ℂ) * (mu : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp, show (2 * π * I * (m : ℂ) *
        ((lam' : ℂ) * (mu' : ℂ) - (lam : ℂ) * (mu : ℂ))) =
        ((2 * π * (m : ℝ) * ((lam' : ℝ) * (mu' : ℝ) - (lam : ℝ) * (mu : ℝ)) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  let g_τ : ℕ × ℤ → ℂ := fun p ↦
    cexp (2 * π * I * (m : ℂ) * (lam' : ℂ) ^ 2 * (τ : ℂ)) *
      (b p * cexp (2 * π * I * (((p.1 : ℂ) / (h : ℂ)) * (τ : ℂ) + (p.2 : ℂ) * z')))
  have hg_hasSum : HasSum g_τ
      (cexp (2 * π * I * (m : ℂ) * (lam' : ℂ) ^ 2 * (τ : ℂ)) *
        JacobiModular.jacobiSlashInt k m γ ⇑φ (τ, z')) :=
    (hsum (τ, z')).mul_left _
  change ‖cexp (2 * π * I * (m : ℂ) * ((lam' : ℂ) * (mu' : ℂ) - (lam : ℂ) * (mu : ℂ))) *
      cexp (2 * π * I * (m : ℂ) * (lam' : ℂ) ^ 2 * (τ : ℂ)) *
      JacobiModular.jacobiSlashInt k m γ ⇑φ (τ, z')‖ ≤ ∑' p : ℕ × ℤ, maj p
  rw [mul_assoc, norm_mul, hphase_norm, one_mul, ← hg_hasSum.tsum_eq]
  have hnorm_le : ∀ p : ℕ × ℤ, ‖g_τ p‖ ≤ maj p := by
    rintro ⟨n, r⟩
    by_cases hbnr : b (n, r) = 0
    · simp [g_τ, maj, term₀, hbnr]
    · have hsupp : (h : ℤ) * r ^ 2 ≤ 4 * (m : ℤ) * (n : ℤ) := by
        have h0 := hb0 (n, r) hbnr
        dsimp only at h0
        linarith
      have hsuppR : (h : ℝ) * (r : ℝ) ^ 2 ≤ 4 * (m : ℝ) * (n : ℝ) := by exact_mod_cast hsupp
      let E : ℝ := (n : ℝ) / (h : ℝ) + (r : ℝ) * (lam' : ℝ) + (m : ℝ) * (lam' : ℝ) ^ 2
      have hE_nn : 0 ≤ E := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · rw [Nat.cast_zero, mul_zero, zero_mul] at hsuppR
          have hr2 : (r : ℝ) ^ 2 ≤ 0 := by nlinarith
          have hr0 : (r : ℝ) = 0 := sq_eq_zero_iff.mp (le_antisymm hr2 (sq_nonneg _))
          dsimp [E]; rw [Nat.cast_zero, hr0, zero_mul, zero_mul, add_zero, add_zero]; positivity
        · have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          have hexp_E : 4 * (m : ℝ) * (h : ℝ) * E =
              4 * (m : ℝ) * (n : ℝ) + 4 * (m : ℝ) * (h : ℝ) * (r : ℝ) * (lam' : ℝ) +
                4 * (m : ℝ) ^ 2 * (h : ℝ) * (lam' : ℝ) ^ 2 := by
            dsimp [E]; field_simp [hh_pos.ne']
          have hsq : 0 ≤ (h : ℝ) * ((r : ℝ) + 2 * (m : ℝ) * (lam' : ℝ)) ^ 2 := by positivity
          have h4mh : 0 < 4 * (m : ℝ) * (h : ℝ) := by positivity
          nlinarith
      have hnorm_g : ‖g_τ (n, r)‖ = ‖b (n, r)‖ * Real.exp (-2 * π * τ.im * E) := by
        dsimp only [g_τ, z']
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, mul_left_comm _ ‖b (n, r)‖,
          ← Real.exp_add]
        congr 2
        have hre1 : (2 * π * I * (m : ℂ) * (lam' : ℂ) ^ 2 * (τ : ℂ)).re =
            -2 * π * τ.im * ((m : ℝ) * (lam' : ℝ) ^ 2) := by
          rw [show 2 * π * I * (m : ℂ) * (lam' : ℂ) ^ 2 * (τ : ℂ) =
            ((2 * π * (m : ℝ) * (lam' : ℝ) ^ 2 : ℝ) : ℂ) * (τ : ℂ) * I by push_cast; ring,
            Complex.mul_I_re, Complex.im_ofReal_mul, UpperHalfPlane.coe_im]; ring
        have hre2 : (2 * π * I * (((n : ℂ) / (h : ℂ)) * (τ : ℂ) +
              (r : ℂ) * ((lam' : ℂ) * (τ : ℂ) + (mu' : ℂ)))).re =
            -2 * π * τ.im * ((n : ℝ) / (h : ℝ) + (r : ℝ) * (lam' : ℝ)) := by
          rw [show 2 * π * I * (((n : ℂ) / (h : ℂ)) * (τ : ℂ) +
                (r : ℂ) * ((lam' : ℂ) * (τ : ℂ) + (mu' : ℂ))) =
              ((2 * π * ((n : ℝ) / (h : ℝ) + (r : ℝ) * (lam' : ℝ)) : ℝ) : ℂ) * (τ : ℂ) * I +
                ((2 * π * ((r : ℝ) * (mu' : ℝ)) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.add_re, Complex.mul_I_re, Complex.mul_I_re, Complex.im_ofReal_mul,
            Complex.ofReal_im, UpperHalfPlane.coe_im]; ring
        rw [hre1, hre2]; dsimp [E]; ring
      have hnorm_maj : maj (n, r) = ‖b (n, r)‖ * Real.exp (-2 * π * E) := by
        dsimp only [maj, term₀]
        rw [norm_mul, Complex.norm_exp, mul_left_comm _ ‖b (n, r)‖, ← Real.exp_add,
          UpperHalfPlane.coe_I]
        congr 2
        have hre2 : (2 * π * I * (((n : ℂ) / (h : ℂ)) * I + (r : ℂ) * ((lam' : ℂ) * I))).re =
            -2 * π * ((n : ℝ) / (h : ℝ) + (r : ℝ) * (lam' : ℝ)) := by
          rw [show 2 * π * I * (((n : ℂ) / (h : ℂ)) * I + (r : ℂ) * ((lam' : ℂ) * I)) =
            ((-2 * π * ((n : ℝ) / (h : ℝ) + (r : ℝ) * (lam' : ℝ)) : ℝ) : ℂ) by
              push_cast
              rw [show 2 * (π : ℂ) * I * (((n : ℂ) / (h : ℂ)) * I + (r : ℂ) * ((lam' : ℂ) * I)) =
                2 * (π : ℂ) * ((n : ℂ) / (h : ℂ) + (r : ℂ) * (lam' : ℂ)) * I ^ 2 by ring,
                Complex.I_sq]; ring,
            Complex.ofReal_re]
        rw [hre2]; dsimp [E]; ring
      rw [hnorm_g, hnorm_maj]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hE_mul : E ≤ τ.im * E := le_mul_of_one_le_left hE_nn hτ
      nlinarith [Real.pi_pos]
  exact (norm_tsum_le_tsum_norm (hmaj_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le)).trans
    (Summable.tsum_le_tsum hnorm_le
      (hmaj_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le) hmaj_sum)

/-- Bundled weight-`k` modular form on `(jacobiSpecializationSubgroup Γ lam mu).map (mapGL ℝ)`
constructed from a Jacobi form `φ : JacobiModular.JacobiForm k m Γ` by specializing `z` to
`lam * τ + mu` with the repaired exponential factor `exp(2 π i m lam^2 τ)`. -/
def jacobiSpecializationModularForm {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {m : ℕ}
    (φ : JacobiModular.JacobiForm k m Γ) (lam mu : ℚ) :
    ModularForm
      ((jacobiSpecializationSubgroup Γ lam mu).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k where
  toFun := jacobiSpecialization m lam mu φ
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact slash_invariant_jacobiSpecialization φ lam mu hγ
  holo' := mdifferentiable_jacobiSpecialization φ lam mu
  bdd_at_cusps' {c} hc := by
    have hc_SL : IsCusp c 𝒮ℒ := hc.mono (by
      rintro _ ⟨γ, -, rfl⟩
      exact ⟨γ, rfl⟩)
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc_SL]
    intro γ _
    exact isBoundedAtImInfty_jacobiSpecialization_slash φ lam mu γ

/-- Coercion of `jacobiSpecializationModularForm` to `ℍ → ℂ` equals
`jacobiSpecialization m lam mu φ`. -/
@[simp]
theorem coe_jacobiSpecializationModularForm {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {m : ℕ}
    (φ : JacobiModular.JacobiForm k m Γ) (lam mu : ℚ) :
    ⇑(jacobiSpecializationModularForm φ lam mu) = jacobiSpecialization m lam mu φ := by rfl

/-- Pointwise evaluation of `jacobiSpecializationModularForm`. -/
theorem jacobiSpecializationModularForm_apply {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {m : ℕ}
    (φ : JacobiModular.JacobiForm k m Γ) (lam mu : ℚ) (τ : ℍ) :
    jacobiSpecializationModularForm φ lam mu τ = jacobiSpecialization m lam mu φ τ := by rfl

/-- For every congruence subgroup `Γ ≤ SL(2, ℤ)` and every pair of rational numbers `lam, mu : ℚ`,
there exists a finite-index congruence subgroup `Γ' ≤ Γ` depending only on `Γ`, `lam`, and `mu`
such that for every weight `k : ℤ`, index `m : ℕ`, and `φ : JacobiModular.JacobiForm k m Γ`,
the specialization `jacobiSpecialization m lam mu φ` is a weight-`k` modular form on `Γ'`. -/
theorem exists_modularForm_jacobiSpecialization {Γ : Subgroup SL(2, ℤ)}
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (lam mu : ℚ) :
    ∃ Γ' : Subgroup SL(2, ℤ), Γ' ≤ Γ ∧ Γ'.FiniteIndex ∧
      CongruenceSubgroup.IsCongruenceSubgroup Γ' ∧
      ∀ (k : ℤ) (m : ℕ) (φ : JacobiModular.JacobiForm k m Γ),
        ∃ F : ModularForm (Γ'.map (Matrix.SpecialLinearGroup.mapGL ℝ)) k,
          ⇑F = jacobiSpecialization m lam mu φ :=
  ⟨jacobiSpecializationSubgroup Γ lam mu,
    jacobiSpecializationSubgroup_le Γ lam mu,
    finiteIndex_jacobiSpecializationSubgroup hΓ lam mu,
    isCongruenceSubgroup_jacobiSpecializationSubgroup hΓ lam mu,
    fun _ _ φ ↦ ⟨jacobiSpecializationModularForm φ lam mu, rfl⟩⟩

/-! ### 5. Intended-Domain Non-Vacuity Witness on $\Gamma(4)$ -/

/-- At level `⊤ = SL(2, ℤ)` and characteristics `(1/2, 0)`, `jacobiSpecializationSubgroup` equals
the principal congruence subgroup `Γ(4)`. -/
theorem jacobiSpecializationSubgroup_top_half_zero :
    jacobiSpecializationSubgroup ⊤ (1 / 2) 0 = CongruenceSubgroup.Gamma 4 := by
  unfold jacobiSpecializationSubgroup
  rw [top_inf_eq]
  congr 1; norm_num

/-- Explicit weight-`4` modular form on `Γ(4)` obtained by specializing `e8JacobiForm` at
`lam = 1 / 2` and `mu = 0`. -/
def e8JacobiSpecializationModularForm :
    ModularForm ((CongruenceSubgroup.Gamma 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4 :=
  (jacobiSpecializationModularForm e8JacobiForm (1 / 2) 0).copy
    (jacobiSpecialization 1 (1 / 2) 0 e8JacobiForm) rfl
    (congrArg (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ))
      jacobiSpecializationSubgroup_top_half_zero.symm)

/-- Coercion of `e8JacobiSpecializationModularForm` to `ℍ → ℂ`. -/
@[simp]
theorem coe_e8JacobiSpecializationModularForm :
    ⇑e8JacobiSpecializationModularForm = jacobiSpecialization 1 (1 / 2) 0 e8JacobiForm := by rfl

/-- Non-vacuity witness: `jacobiSpecializationModularForm` applied to `e8JacobiForm` at
`lam = 1 / 2`, `mu = 0` is a nonzero weight-`4` modular form. -/
theorem jacobiSpecializationModularForm_e8JacobiForm_half_zero_ne_zero :
    jacobiSpecializationModularForm e8JacobiForm (1 / 2) 0 ≠ 0 := by
  intro h0
  have heval : jacobiSpecializationModularForm e8JacobiForm (1 / 2) 0 UpperHalfPlane.I = 0 := by
    rw [h0]; rfl
  rw [jacobiSpecializationModularForm_apply, jacobiSpecialization_apply, e8JacobiForm_apply,
    UpperHalfPlane.coe_I, show ((1 / 2 : ℚ) : ℂ) * I + ((0 : ℚ) : ℂ) = I / 2 by push_cast; ring]
    at heval
  exact mul_ne_zero (Complex.exp_ne_zero _) e8JacobiTheta_I_half_I_ne_zero heval

/-- Non-vacuity witness on `Γ(4)`: `e8JacobiSpecializationModularForm` is nonzero. -/
theorem e8JacobiSpecializationModularForm_ne_zero :
    e8JacobiSpecializationModularForm ≠ 0 := by
  intro h0
  apply jacobiSpecializationModularForm_e8JacobiForm_half_zero_ne_zero
  ext τ
  simpa [coe_e8JacobiSpecializationModularForm] using DFunLike.congr_fun h0 τ

end Papers.arxiv_2409_20400
