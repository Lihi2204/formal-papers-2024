module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chen Zhao, "Note on Dirac monopole
   theory and Berry geometric phase", arXiv:2409.02144 (v2), https://arxiv.org/abs/2409.02144.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Shared Definitions for Two-Mode Dirac Monopoles and Berry Geometric Phases

Core definitions and API lemmas for the parameter-space two-mode Hermitian Hamiltonian
$H(\mathbf{R}) = X \sigma_x + Y \sigma_y + Z \sigma_z$, its unnormalized eigenstates
$|V_\pm(\mathbf{R})\rangle$, Dirac string zero loci, phase-gradient vector potentials,
Berry connections, monopole magnetic fields, modified multi-monopole parameter maps,
and unit-sphere circuits.

## Main declarations

* `ParamVec`, `Spinor`, `paramRadius`: parameter space $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`),
  two-mode Hilbert space $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), and Euclidean radius
  $R = \|\mathbf{R}\|$.
* `diracHam`, `mappedDiracHam`, `eigenEnergyPos`, `eigenEnergyNeg`, `eigenStatePos`,
  `eigenStateNeg`, `altEigenStatePos`, `altEigenStateNeg`: Pauli two-mode Hamiltonian,
  eigenvalues $\pm R$, and unnormalized eigenstates.
* `diracStringPos`, `diracStringNeg`, `zAxis`, `doubleMonopoleMap`, `tripleMonopoleMap`:
  nodal-line Dirac strings and modified multi-monopole parameter maps.
* `phaseVectorPotential`, `phaseOneForm`: abstract phase-gradient vector potential on
  $\mathbb{C} \setminus \{0\}$.
* `complexBerryConn`, `complexBerryConnPosComp`, `complexBerryConnNegComp`, `berryConnPos`,
  `berryConnNeg`, `berryConnNegAlt`, `berryConnOneForm`, `monopoleField`: complex and physical
  real Berry connections and monopole field $\mu \mathbf{R} / R^3$.
* `unitSphereCircuit`, `circuitPhasePos`, `circuitPhaseNeg`, `degenRegularizedIntegral`:
  circuits on $S^2$, closed-circuit geometric phases, and regularized line integral through the
  degeneracy point.

## Source correspondence

Corresponds to `Dirac_and_Berry_MS.tex` (`arXiv:2409.02144v2`):
* Eq. (1) `\label{Hamiltonian}`: `diracHam`.
* Eq. (2) `\label{positiveV}`: `eigenEnergyPos`, `eigenEnergyNeg`, `eigenStatePos`, `eigenStateNeg`.
* Eq. (3) `\label{field}`: `phaseVectorPotential`, `phaseOneForm`.
* Eq. (5) `\label{eq15}`: `monopoleField`.
* Eqs. (7)–(9) `\label{timedep4}`: `complexBerryConn`, `complexBerryConnPosComp`, `berryConnPos`,
  `berryConnNeg`, `berryConnNegAlt`, `berryConnOneForm`.
* Sec. 4 & Figs. 1, 4 (`\label{Fig1}`, `\label{Fig3}`): `unitSphereCircuit`, `circuitPhasePos`,
  `circuitPhaseNeg`, `degenRegularizedIntegral`, `doubleMonopoleMap`, `tripleMonopoleMap`.

## Formalization notes

Shared definitions follow `Dirac_and_Berry_MS.tex` (`arXiv:2409.02144v2`); minor derivation and sign
notes are documented in `Papers/arxiv-2409.02144/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_02144

open Complex EuclideanSpace InnerProductSpace Matrix TauCeti
open scoped Manifold RealInnerProductSpace

/-! ### 1. Parameter Space, Two-Mode Hilbert Space, and Radius API -/

/-- Three-dimensional real parameter space $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`). -/
abbrev ParamVec : Type := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional complex Hilbert space $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`). -/
abbrev Spinor : Type := EuclideanSpace ℂ (Fin 2)

/-- Euclidean parameter radius $R(\mathbf{R}) = \|\mathbf{R}\| = \sqrt{X^2 + Y^2 + Z^2}$. -/
def paramRadius (R : ParamVec) : ℝ := ‖R‖

lemma paramRadius_def (R : ParamVec) : paramRadius R = ‖R‖ := (rfl)

@[simp, grind =] lemma paramRadius_apply (R : ParamVec) : paramRadius R = ‖R‖ := (rfl)

/-- Squared Euclidean parameter radius $\|\mathbf{R}\|^2 = X^2 + Y^2 + Z^2$. -/
theorem paramRadius_sq_eq (R : ParamVec) :
    paramRadius R ^ 2 = R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2 := by
  rw [paramRadius_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
  ring

/-- Explicit square-root formula $R = \sqrt{X^2 + Y^2 + Z^2}$. -/
theorem paramRadius_eq_sqrt (R : ParamVec) :
    paramRadius R = Real.sqrt (R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2) := by
  rw [← paramRadius_sq_eq R, paramRadius_def, Real.sqrt_sq (norm_nonneg R)]

/-- Coordinate bound $|R_i| \le \|\mathbf{R}\|$ on parameter coordinates. -/
theorem abs_coord_le_paramRadius (R : ParamVec) (i : Fin 3) : |R i| ≤ paramRadius R :=
  (PiLp.norm_apply_le R i).trans_eq (paramRadius_def R).symm

/-- Positivity of $R + Z$ whenever $\mathbf{R}$ avoids the negative $Z$-axis. -/
theorem paramRadius_add_z_pos {R : ParamVec} (h : ¬ (R 0 = 0 ∧ R 1 = 0 ∧ R 2 ≤ 0)) :
    0 < paramRadius R + R 2 := by
  have hnn : 0 ≤ paramRadius R := by rw [paramRadius_def]; exact norm_nonneg R
  have hsq : paramRadius R ^ 2 = R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2 := paramRadius_sq_eq R
  have hle : |R 2| ≤ paramRadius R := abs_coord_le_paramRadius R 2
  have hge : 0 ≤ paramRadius R + R 2 := by linarith [neg_abs_le (R 2)]
  refine lt_of_le_of_ne hge (fun heq ↦ h ?_)
  have hZ : R 2 = -paramRadius R := by linarith
  have hZ2 : R 2 ^ 2 = paramRadius R ^ 2 := by rw [hZ]; ring
  have hxy : R 0 ^ 2 + R 1 ^ 2 = 0 := by linarith
  have hx : R 0 = 0 := by nlinarith [sq_nonneg (R 0), sq_nonneg (R 1)]
  have hy : R 1 = 0 := by nlinarith [sq_nonneg (R 0), sq_nonneg (R 1)]
  exact ⟨hx, hy, by linarith⟩

/-- Positivity of $R - Z$ whenever $\mathbf{R}$ avoids the positive $Z$-axis. -/
theorem paramRadius_sub_z_pos {R : ParamVec} (h : ¬ (R 0 = 0 ∧ R 1 = 0 ∧ 0 ≤ R 2)) :
    0 < paramRadius R - R 2 := by
  have hnn : 0 ≤ paramRadius R := by rw [paramRadius_def]; exact norm_nonneg R
  have hsq : paramRadius R ^ 2 = R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2 := paramRadius_sq_eq R
  have hle : |R 2| ≤ paramRadius R := abs_coord_le_paramRadius R 2
  have hge : 0 ≤ paramRadius R - R 2 := by linarith [le_abs_self (R 2)]
  refine lt_of_le_of_ne hge (fun heq ↦ h ?_)
  have hZ : R 2 = paramRadius R := by linarith
  have hZ2 : R 2 ^ 2 = paramRadius R ^ 2 := by rw [hZ]
  have hxy : R 0 ^ 2 + R 1 ^ 2 = 0 := by linarith
  have hx : R 0 = 0 := by nlinarith [sq_nonneg (R 0), sq_nonneg (R 1)]
  have hy : R 1 = 0 := by nlinarith [sq_nonneg (R 0), sq_nonneg (R 1)]
  exact ⟨hx, hy, by linarith⟩

/-! ### 2. Two-Mode Hamiltonian, Eigenvalues, Eigenstates, and Dirac Strings -/

/-- Two-mode Hermitian Hamiltonian $H(\mathbf{R}) = X \sigma_x + Y \sigma_y + Z \sigma_z$
via the canonical Pauli map `TauCeti.pauli`. -/
def diracHam (R : ParamVec) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (WithLp.ofLp R)

lemma diracHam_def (R : ParamVec) : diracHam R = TauCeti.pauli (WithLp.ofLp R) := (rfl)

@[simp, grind =] lemma diracHam_apply (R : ParamVec) (i j : Fin 2) :
    diracHam R i j = TauCeti.pauli (WithLp.ofLp R) i j := (rfl)

/-- Generalized two-mode Pauli Hamiltonian $H_f(\mathbf{R}) = H(f(\mathbf{R}))$ for a parameter
map $f : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def mappedDiracHam (f : ParamVec → ParamVec) (R : ParamVec) : Matrix (Fin 2) (Fin 2) ℂ :=
  diracHam (f R)

lemma mappedDiracHam_def (f : ParamVec → ParamVec) (R : ParamVec) :
    mappedDiracHam f R = diracHam (f R) := (rfl)

@[simp, grind =] lemma mappedDiracHam_id (R : ParamVec) : mappedDiracHam id R = diracHam R := (rfl)

/-- Action of a $2 \times 2$ complex matrix on `Spinor`. -/
def actSpinor (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Spinor) : Spinor :=
  WithLp.toLp 2 (A *ᵥ WithLp.ofLp ψ)

lemma actSpinor_def (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Spinor) :
    actSpinor A ψ = WithLp.toLp 2 (A *ᵥ WithLp.ofLp ψ) := (rfl)

@[simp, grind =] lemma actSpinor_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Spinor) (i : Fin 2) :
    actSpinor A ψ i = (A *ᵥ WithLp.ofLp ψ) i := (rfl)

lemma actSpinor_smul (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (ψ : Spinor) :
    actSpinor A (c • ψ) = c • actSpinor A ψ := by
  ext i
  simp [actSpinor_apply, Matrix.mulVec_smul]

/-- Upper-branch energy eigenvalue $E_+(\mathbf{R}) = \|\mathbf{R}\|$. -/
def eigenEnergyPos (R : ParamVec) : ℝ := paramRadius R

lemma eigenEnergyPos_def (R : ParamVec) : eigenEnergyPos R = paramRadius R := (rfl)

@[simp, grind =] lemma eigenEnergyPos_apply (R : ParamVec) : eigenEnergyPos R = ‖R‖ := (rfl)

/-- Lower-branch energy eigenvalue $E_-(\mathbf{R}) = -\|\mathbf{R}\|$. -/
def eigenEnergyNeg (R : ParamVec) : ℝ := -paramRadius R

lemma eigenEnergyNeg_def (R : ParamVec) : eigenEnergyNeg R = -paramRadius R := (rfl)

@[simp, grind =] lemma eigenEnergyNeg_apply (R : ParamVec) : eigenEnergyNeg R = -‖R‖ := (rfl)

/-- Unnormalized upper-branch eigenstate
$|V_+(\mathbf{R})\rangle = (Z + R, X + i Y)^T$. -/
def eigenStatePos (R : ParamVec) : Spinor :=
  WithLp.toLp 2 ![((R 2 + ‖R‖ : ℝ) : ℂ), (R 0 : ℂ) + (R 1 : ℂ) * Complex.I]

lemma eigenStatePos_def (R : ParamVec) :
    eigenStatePos R =
      WithLp.toLp 2 ![((R 2 + ‖R‖ : ℝ) : ℂ), (R 0 : ℂ) + (R 1 : ℂ) * Complex.I] := (rfl)

@[simp, grind =] lemma eigenStatePos_zero (R : ParamVec) :
    eigenStatePos R 0 = ((R 2 + ‖R‖ : ℝ) : ℂ) := (rfl)

@[simp, grind =] lemma eigenStatePos_one (R : ParamVec) :
    eigenStatePos R 1 = (R 0 : ℂ) + (R 1 : ℂ) * Complex.I := (rfl)

/-- Unnormalized lower-branch eigenstate
$|V_-(\mathbf{R})\rangle = (Z - R, X + i Y)^T$. -/
def eigenStateNeg (R : ParamVec) : Spinor :=
  WithLp.toLp 2 ![((R 2 - ‖R‖ : ℝ) : ℂ), (R 0 : ℂ) + (R 1 : ℂ) * Complex.I]

lemma eigenStateNeg_def (R : ParamVec) :
    eigenStateNeg R =
      WithLp.toLp 2 ![((R 2 - ‖R‖ : ℝ) : ℂ), (R 0 : ℂ) + (R 1 : ℂ) * Complex.I] := (rfl)

@[simp, grind =] lemma eigenStateNeg_zero (R : ParamVec) :
    eigenStateNeg R 0 = ((R 2 - ‖R‖ : ℝ) : ℂ) := (rfl)

@[simp, grind =] lemma eigenStateNeg_one (R : ParamVec) :
    eigenStateNeg R 1 = (R 0 : ℂ) + (R 1 : ℂ) * Complex.I := (rfl)

/-- Alternative locally single-valued upper-branch eigenstate
$|W_+(\mathbf{R})\rangle = (X - i Y, R - Z)^T$ with Dirac string on $Z \ge 0$. -/
def altEigenStatePos (R : ParamVec) : Spinor :=
  WithLp.toLp 2 ![(R 0 : ℂ) - (R 1 : ℂ) * Complex.I, ((‖R‖ - R 2 : ℝ) : ℂ)]

lemma altEigenStatePos_def (R : ParamVec) :
    altEigenStatePos R =
      WithLp.toLp 2 ![(R 0 : ℂ) - (R 1 : ℂ) * Complex.I, ((‖R‖ - R 2 : ℝ) : ℂ)] := (rfl)

@[simp, grind =] lemma altEigenStatePos_zero (R : ParamVec) :
    altEigenStatePos R 0 = (R 0 : ℂ) - (R 1 : ℂ) * Complex.I := (rfl)

@[simp, grind =] lemma altEigenStatePos_one (R : ParamVec) :
    altEigenStatePos R 1 = ((‖R‖ - R 2 : ℝ) : ℂ) := (rfl)

/-- Alternative locally single-valued lower-branch eigenstate
$|W_-(\mathbf{R})\rangle = (-X + i Y, R + Z)^T$ with Dirac string on $Z \le 0$. -/
def altEigenStateNeg (R : ParamVec) : Spinor :=
  WithLp.toLp 2 ![-(R 0 : ℂ) + (R 1 : ℂ) * Complex.I, ((‖R‖ + R 2 : ℝ) : ℂ)]

lemma altEigenStateNeg_def (R : ParamVec) :
    altEigenStateNeg R =
      WithLp.toLp 2 ![-(R 0 : ℂ) + (R 1 : ℂ) * Complex.I, ((‖R‖ + R 2 : ℝ) : ℂ)] := (rfl)

@[simp, grind =] lemma altEigenStateNeg_zero (R : ParamVec) :
    altEigenStateNeg R 0 = -(R 0 : ℂ) + (R 1 : ℂ) * Complex.I := (rfl)

@[simp, grind =] lemma altEigenStateNeg_one (R : ParamVec) :
    altEigenStateNeg R 1 = ((‖R‖ + R 2 : ℝ) : ℂ) := (rfl)

/-- Nodal Dirac string of $|V_+\rangle$: the negative $Z$-axis $\{(0, 0, Z) \mid Z \le 0\}$. -/
def diracStringPos : Set ParamVec := {R | R 0 = 0 ∧ R 1 = 0 ∧ R 2 ≤ 0}

@[simp, grind =] lemma mem_diracStringPos_iff {R : ParamVec} :
    R ∈ diracStringPos ↔ R 0 = 0 ∧ R 1 = 0 ∧ R 2 ≤ 0 := Iff.rfl

/-- Nodal Dirac string of $|V_-\rangle$: the positive $Z$-axis $\{(0, 0, Z) \mid 0 \le Z\}$. -/
def diracStringNeg : Set ParamVec := {R | R 0 = 0 ∧ R 1 = 0 ∧ 0 ≤ R 2}

@[simp, grind =] lemma mem_diracStringNeg_iff {R : ParamVec} :
    R ∈ diracStringNeg ↔ R 0 = 0 ∧ R 1 = 0 ∧ 0 ≤ R 2 := Iff.rfl

/-- The full $Z$-axis $\{(0, 0, Z) \mid Z \in \mathbb{R}\}$. -/
def zAxis : Set ParamVec := {R | R 0 = 0 ∧ R 1 = 0}

@[simp, grind =] lemma mem_zAxis_iff {R : ParamVec} : R ∈ zAxis ↔ R 0 = 0 ∧ R 1 = 0 := Iff.rfl

/-- Parameter map $(X, Y, Z) \mapsto (X, Y, Z^2 - Z_0^2)$ generating two monopoles at
$(0, 0, \pm Z_0)$ connected by a finite Dirac string segment. -/
def doubleMonopoleMap (z₀ : ℝ) (R : ParamVec) : ParamVec :=
  WithLp.toLp 2 ![R 0, R 1, R 2 ^ 2 - z₀ ^ 2]

lemma doubleMonopoleMap_def (z₀ : ℝ) (R : ParamVec) :
    doubleMonopoleMap z₀ R = WithLp.toLp 2 ![R 0, R 1, R 2 ^ 2 - z₀ ^ 2] := (rfl)

@[simp, grind =] lemma doubleMonopoleMap_zero (z₀ : ℝ) (R : ParamVec) :
    doubleMonopoleMap z₀ R 0 = R 0 := (rfl)

@[simp, grind =] lemma doubleMonopoleMap_one (z₀ : ℝ) (R : ParamVec) :
    doubleMonopoleMap z₀ R 1 = R 1 := (rfl)

@[simp, grind =] lemma doubleMonopoleMap_two (z₀ : ℝ) (R : ParamVec) :
    doubleMonopoleMap z₀ R 2 = R 2 ^ 2 - z₀ ^ 2 := (rfl)

/-- Parameter map $(X, Y, Z) \mapsto ((X - X_1)(X - X_2)(X - X_3), Y, Z)$ generating three
monopoles at $(X_k, 0, 0)$ with vertical Dirac strings. -/
def tripleMonopoleMap (x₁ x₂ x₃ : ℝ) (R : ParamVec) : ParamVec :=
  WithLp.toLp 2 ![(R 0 - x₁) * (R 0 - x₂) * (R 0 - x₃), R 1, R 2]

lemma tripleMonopoleMap_def (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    tripleMonopoleMap x₁ x₂ x₃ R =
      WithLp.toLp 2 ![(R 0 - x₁) * (R 0 - x₂) * (R 0 - x₃), R 1, R 2] := (rfl)

@[simp, grind =] lemma tripleMonopoleMap_zero (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    tripleMonopoleMap x₁ x₂ x₃ R 0 = (R 0 - x₁) * (R 0 - x₂) * (R 0 - x₃) := (rfl)

@[simp, grind =] lemma tripleMonopoleMap_one (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    tripleMonopoleMap x₁ x₂ x₃ R 1 = R 1 := (rfl)

@[simp, grind =] lemma tripleMonopoleMap_two (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    tripleMonopoleMap x₁ x₂ x₃ R 2 = R 2 := (rfl)

/-! ### 3. Abstract Phase-Singularity Vector Potential -/

/-- Planar phase vector potential $\mathbf{A}(u, v) = (-v / (u^2 + v^2),\, u / (u^2 + v^2))$ in
the $(\mathrm{Re}\,\psi, \mathrm{Im}\,\psi)$ plane. -/
def phaseVectorPotential (w : ℂ) : ℝ × ℝ :=
  (-w.im / (w.re ^ 2 + w.im ^ 2), w.re / (w.re ^ 2 + w.im ^ 2))

lemma phaseVectorPotential_def (w : ℂ) :
    phaseVectorPotential w = (-w.im / (w.re ^ 2 + w.im ^ 2), w.re / (w.re ^ 2 + w.im ^ 2)) :=
  (rfl)

@[simp, grind =] lemma phaseVectorPotential_fst (w : ℂ) :
    (phaseVectorPotential w).1 = -w.im / (w.re ^ 2 + w.im ^ 2) := (rfl)

@[simp, grind =] lemma phaseVectorPotential_snd (w : ℂ) :
    (phaseVectorPotential w).2 = w.re / (w.re ^ 2 + w.im ^ 2) := (rfl)

/-- Real differential $1$-form $\frac{-v\,du + u\,dv}{u^2 + v^2}$ on $\mathbb{C}$ associated to
`phaseVectorPotential`. -/
def phaseOneForm : RoughForm 𝓘(ℝ, ℂ) ℂ ℝ 1 := fun w ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
    { toFun := fun v ↦ (phaseVectorPotential w).1 * v.re + (phaseVectorPotential w).2 * v.im
      map_add' := fun v₁ v₂ ↦ by simp only [Complex.add_re, Complex.add_im]; ring
      map_smul' := fun c v ↦ by
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, smul_eq_mul,
          RingHom.id_apply]
        ring
      cont := by
        refine (continuous_const.mul Complex.continuous_re).add
          (continuous_const.mul Complex.continuous_im) }

lemma phaseOneForm_def :
    phaseOneForm = fun w : ℂ ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
        { toFun := fun v ↦
            (phaseVectorPotential w).1 * v.re + (phaseVectorPotential w).2 * v.im
          map_add' := fun v₁ v₂ ↦ by simp only [Complex.add_re, Complex.add_im]; ring
          map_smul' := fun c v ↦ by
            simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, smul_eq_mul,
              RingHom.id_apply]
            ring
          cont := (continuous_const.mul Complex.continuous_re).add
            (continuous_const.mul Complex.continuous_im) } := (rfl)

@[simp, grind =] lemma phaseOneForm_apply (w v : ℂ) :
    phaseOneForm w ![v] =
      (-w.im * v.re + w.re * v.im) / (w.re ^ 2 + w.im ^ 2) := by
  rw [phaseOneForm_def]
  dsimp only
  erw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    phaseVectorPotential_fst, phaseVectorPotential_snd]
  ring

/-! ### 4. Berry Connections, Monopole Magnetic Field, and Circuits -/

/-- General complex Berry connection $1$-form
$\tilde{\mathbf{A}}_V(\mathbf{R})(\mathbf{v}) =
\frac{i \langle V(\mathbf{R}) \mid D_{\mathbf{v}} V(\mathbf{R}) \rangle}
{\langle V(\mathbf{R}) \mid V(\mathbf{R}) \rangle}$
for a parameter-dependent vector $V : \mathbb{R}^3 \to \mathbb{C}^2$. -/
def complexBerryConn (V : ParamVec → Spinor) (R : ParamVec) : ParamVec →L[ℝ] ℂ :=
  ((Complex.I / ((‖V R‖ ^ 2 : ℝ) : ℂ)) •
    (innerSL ℂ (V R)).restrictScalars ℝ).comp (fderiv ℝ V R)

lemma complexBerryConn_def (V : ParamVec → Spinor) (R : ParamVec) :
    complexBerryConn V R =
      ((Complex.I / ((‖V R‖ ^ 2 : ℝ) : ℂ)) •
        (innerSL ℂ (V R)).restrictScalars ℝ).comp (fderiv ℝ V R) := (rfl)

@[simp, grind =] lemma complexBerryConn_apply (V : ParamVec → Spinor) (R v : ParamVec) :
    complexBerryConn V R v =
      (Complex.I * ⟪V R, fderiv ℝ V R v⟫_ℂ) / ((‖V R‖ ^ 2 : ℝ) : ℂ) := by
  rw [complexBerryConn_def]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Explicit three components $(\tilde{A}_x, \tilde{A}_y, \tilde{A}_z)$ of the complex vector
potential for the $E_+$ branch. -/
def complexBerryConnPosComp (R : ParamVec) : Fin 3 → ℂ :=
  ![((R 1 / (2 * ‖R‖ * (‖R‖ + R 2)) : ℝ) : ℂ) +
      Complex.I * ((R 0 * (2 * ‖R‖ + R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ),
    ((-R 0 / (2 * ‖R‖ * (‖R‖ + R 2)) : ℝ) : ℂ) +
      Complex.I * ((R 1 * (2 * ‖R‖ + R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ),
    Complex.I * (((‖R‖ + R 2) ^ 2 / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ)]

lemma complexBerryConnPosComp_def (R : ParamVec) :
    complexBerryConnPosComp R =
      ![((R 1 / (2 * ‖R‖ * (‖R‖ + R 2)) : ℝ) : ℂ) +
          Complex.I * ((R 0 * (2 * ‖R‖ + R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ),
        ((-R 0 / (2 * ‖R‖ * (‖R‖ + R 2)) : ℝ) : ℂ) +
          Complex.I * ((R 1 * (2 * ‖R‖ + R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ),
        Complex.I * (((‖R‖ + R 2) ^ 2 / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ)] := (rfl)

@[simp, grind =] lemma complexBerryConnPosComp_zero (R : ParamVec) :
    complexBerryConnPosComp R 0 =
      ((R 1 / (2 * ‖R‖ * (‖R‖ + R 2)) : ℝ) : ℂ) +
        Complex.I * ((R 0 * (2 * ‖R‖ + R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ) := (rfl)

@[simp, grind =] lemma complexBerryConnPosComp_one (R : ParamVec) :
    complexBerryConnPosComp R 1 =
      ((-R 0 / (2 * ‖R‖ * (‖R‖ + R 2)) : ℝ) : ℂ) +
        Complex.I * ((R 1 * (2 * ‖R‖ + R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ) := (rfl)

@[simp, grind =] lemma complexBerryConnPosComp_two (R : ParamVec) :
    complexBerryConnPosComp R 2 =
      Complex.I * (((‖R‖ + R 2) ^ 2 / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ) := (rfl)

/-- Explicit three components of the complex vector potential for the $E_-$ branch. -/
def complexBerryConnNegComp (R : ParamVec) : Fin 3 → ℂ :=
  ![((R 1 / (2 * ‖R‖ * (‖R‖ - R 2)) : ℝ) : ℂ) +
      Complex.I * ((R 0 * (2 * ‖R‖ - R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ - R 2)) : ℝ) : ℂ),
    ((-R 0 / (2 * ‖R‖ * (‖R‖ - R 2)) : ℝ) : ℂ) +
      Complex.I * ((R 1 * (2 * ‖R‖ - R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ - R 2)) : ℝ) : ℂ),
    Complex.I * (-((‖R‖ - R 2) / (2 * ‖R‖ ^ 2) : ℝ) : ℂ)]

lemma complexBerryConnNegComp_def (R : ParamVec) :
    complexBerryConnNegComp R =
      ![((R 1 / (2 * ‖R‖ * (‖R‖ - R 2)) : ℝ) : ℂ) +
          Complex.I * ((R 0 * (2 * ‖R‖ - R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ - R 2)) : ℝ) : ℂ),
        ((-R 0 / (2 * ‖R‖ * (‖R‖ - R 2)) : ℝ) : ℂ) +
          Complex.I * ((R 1 * (2 * ‖R‖ - R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ - R 2)) : ℝ) : ℂ),
        Complex.I * (-((‖R‖ - R 2) / (2 * ‖R‖ ^ 2) : ℝ) : ℂ)] := (rfl)

@[simp, grind =] lemma complexBerryConnNegComp_zero (R : ParamVec) :
    complexBerryConnNegComp R 0 =
      ((R 1 / (2 * ‖R‖ * (‖R‖ - R 2)) : ℝ) : ℂ) +
        Complex.I * ((R 0 * (2 * ‖R‖ - R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ - R 2)) : ℝ) : ℂ) := (rfl)

@[simp, grind =] lemma complexBerryConnNegComp_one (R : ParamVec) :
    complexBerryConnNegComp R 1 =
      ((-R 0 / (2 * ‖R‖ * (‖R‖ - R 2)) : ℝ) : ℂ) +
        Complex.I * ((R 1 * (2 * ‖R‖ - R 2) / (2 * ‖R‖ ^ 2 * (‖R‖ - R 2)) : ℝ) : ℂ) := (rfl)

@[simp, grind =] lemma complexBerryConnNegComp_two (R : ParamVec) :
    complexBerryConnNegComp R 2 =
      Complex.I * (-((‖R‖ - R 2) / (2 * ‖R‖ ^ 2) : ℝ) : ℂ) := (rfl)

/-- Physical real Berry connection for the $E_+$ branch:
$\mathbf{A}_+(\mathbf{R}) = \frac{Y \mathbf{e}_X - X \mathbf{e}_Y}{2 R (R + Z)}$. -/
def berryConnPos (R : ParamVec) : ParamVec :=
  WithLp.toLp 2 ![R 1 / (2 * ‖R‖ * (‖R‖ + R 2)), -R 0 / (2 * ‖R‖ * (‖R‖ + R 2)), 0]

lemma berryConnPos_def (R : ParamVec) :
    berryConnPos R =
      WithLp.toLp 2 ![R 1 / (2 * ‖R‖ * (‖R‖ + R 2)), -R 0 / (2 * ‖R‖ * (‖R‖ + R 2)), 0] := (rfl)

@[simp, grind =] lemma berryConnPos_zero (R : ParamVec) :
    berryConnPos R 0 = R 1 / (2 * ‖R‖ * (‖R‖ + R 2)) := (rfl)

@[simp, grind =] lemma berryConnPos_one (R : ParamVec) :
    berryConnPos R 1 = -R 0 / (2 * ‖R‖ * (‖R‖ + R 2)) := (rfl)

@[simp, grind =] lemma berryConnPos_two (R : ParamVec) : berryConnPos R 2 = 0 := (rfl)

/-- Physical real Berry connection for the $E_-$ branch:
$\mathbf{A}_-(\mathbf{R}) = \frac{Y \mathbf{e}_X - X \mathbf{e}_Y}{2 R (R - Z)}$. -/
def berryConnNeg (R : ParamVec) : ParamVec :=
  WithLp.toLp 2 ![R 1 / (2 * ‖R‖ * (‖R‖ - R 2)), -R 0 / (2 * ‖R‖ * (‖R‖ - R 2)), 0]

lemma berryConnNeg_def (R : ParamVec) :
    berryConnNeg R =
      WithLp.toLp 2 ![R 1 / (2 * ‖R‖ * (‖R‖ - R 2)), -R 0 / (2 * ‖R‖ * (‖R‖ - R 2)), 0] := (rfl)

@[simp, grind =] lemma berryConnNeg_zero (R : ParamVec) :
    berryConnNeg R 0 = R 1 / (2 * ‖R‖ * (‖R‖ - R 2)) := (rfl)

@[simp, grind =] lemma berryConnNeg_one (R : ParamVec) :
    berryConnNeg R 1 = -R 0 / (2 * ‖R‖ * (‖R‖ - R 2)) := (rfl)

@[simp, grind =] lemma berryConnNeg_two (R : ParamVec) : berryConnNeg R 2 = 0 := (rfl)

/-- Physical real Berry connection for the alternative $E_-$ eigenstate $|W_-(\mathbf{R})\rangle$,
defined as the real part of its complex Berry connection along the coordinate basis. -/
def berryConnNegAlt (R : ParamVec) : ParamVec :=
  WithLp.toLp 2 fun k ↦ (complexBerryConn altEigenStateNeg R (EuclideanSpace.single k 1)).re

lemma berryConnNegAlt_def (R : ParamVec) :
    berryConnNegAlt R =
      WithLp.toLp 2 fun k ↦ (complexBerryConn altEigenStateNeg R (EuclideanSpace.single k 1)).re :=
  (rfl)

@[simp, grind =] lemma berryConnNegAlt_apply (R : ParamVec) (k : Fin 3) :
    berryConnNegAlt R k = (complexBerryConn altEigenStateNeg R (EuclideanSpace.single k 1)).re :=
  (rfl)

/-- Differential $1$-form on $\mathbb{R}^3$ associated with a vector field $\mathbf{A}$,
mapping $\mathbf{v} \mapsto \langle \mathbf{A}(\mathbf{R}), \mathbf{v} \rangle$. -/
def berryConnOneForm (A : ParamVec → ParamVec) : RoughForm 𝓘(ℝ, ParamVec) ParamVec ℝ 1 :=
  fun R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ParamVec ℝ (0 : Fin 1) (innerSL ℝ (A R))

lemma berryConnOneForm_def (A : ParamVec → ParamVec) :
    berryConnOneForm A = fun R ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ ParamVec ℝ (0 : Fin 1) (innerSL ℝ (A R)) := (rfl)

@[simp, grind =] lemma berryConnOneForm_apply (A : ParamVec → ParamVec) (R v : ParamVec) :
    berryConnOneForm A R ![v] = ⟪A R, v⟫_ℝ := by
  rw [berryConnOneForm_def]
  dsimp only
  erw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
    innerSL_apply_apply]

/-- Isotropic Dirac monopole magnetic field $\mathbf{B}_\mu(\mathbf{R}) = \mu \mathbf{R} / R^3$.
-/
def monopoleField (μ : ℝ) (R : ParamVec) : ParamVec :=
  (μ / ‖R‖ ^ 3) • R

lemma monopoleField_def (μ : ℝ) (R : ParamVec) :
    monopoleField μ R = (μ / ‖R‖ ^ 3) • R := (rfl)

@[simp, grind =] lemma monopoleField_apply (μ : ℝ) (R : ParamVec) (i : Fin 3) :
    monopoleField μ R i = (μ / ‖R‖ ^ 3) * R i := (rfl)

/-- Counterclockwise horizontal latitude circuit at height $z \in [-1, 1]$ on the unit sphere
$X^2 + Y^2 + Z^2 = 1$: $\theta \mapsto (\sqrt{1 - z^2} \cos\theta, \sqrt{1 - z^2} \sin\theta, z)$.
-/
def unitSphereCircuit (z θ : ℝ) : ParamVec :=
  WithLp.toLp 2 ![Real.sqrt (1 - z ^ 2) * Real.cos θ, Real.sqrt (1 - z ^ 2) * Real.sin θ, z]

lemma unitSphereCircuit_def (z θ : ℝ) :
    unitSphereCircuit z θ =
      WithLp.toLp 2
        ![Real.sqrt (1 - z ^ 2) * Real.cos θ, Real.sqrt (1 - z ^ 2) * Real.sin θ, z] := (rfl)

@[simp, grind =] lemma unitSphereCircuit_zero (z θ : ℝ) :
    unitSphereCircuit z θ 0 = Real.sqrt (1 - z ^ 2) * Real.cos θ := (rfl)

@[simp, grind =] lemma unitSphereCircuit_one (z θ : ℝ) :
    unitSphereCircuit z θ 1 = Real.sqrt (1 - z ^ 2) * Real.sin θ := (rfl)

@[simp, grind =] lemma unitSphereCircuit_two (z θ : ℝ) :
    unitSphereCircuit z θ 2 = z := (rfl)

/-- Closed-circuit geometric phase variation $\Delta \gamma_+(z)$ around `unitSphereCircuit z`
over $\theta \in [0, 2\pi]$. -/
def circuitPhasePos (z : ℝ) : ℝ :=
  TauCeti.pathIntegral (berryConnOneForm berryConnPos) (unitSphereCircuit z) 0 (2 * Real.pi)

lemma circuitPhasePos_def (z : ℝ) :
    circuitPhasePos z =
      TauCeti.pathIntegral (berryConnOneForm berryConnPos) (unitSphereCircuit z) 0
        (2 * Real.pi) := (rfl)

/-- Closed-circuit geometric phase variation $\Delta \gamma_-(z)$ around `unitSphereCircuit z`
over $\theta \in [0, 2\pi]$. -/
def circuitPhaseNeg (z : ℝ) : ℝ :=
  TauCeti.pathIntegral (berryConnOneForm berryConnNeg) (unitSphereCircuit z) 0 (2 * Real.pi)

lemma circuitPhaseNeg_def (z : ℝ) :
    circuitPhaseNeg z =
      TauCeti.pathIntegral (berryConnOneForm berryConnNeg) (unitSphereCircuit z) 0
        (2 * Real.pi) := (rfl)

/-- Regularized $E_+$ phase integral $\int_{-1}^1 \frac{Y}{2(X^2 + Y^2)}\,dX$ along the
shifted equatorial segment passing near the degeneracy point $(0, 0, 0)$. -/
def degenRegularizedIntegral (y : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, y / (2 * (x ^ 2 + y ^ 2))

lemma degenRegularizedIntegral_def (y : ℝ) :
    degenRegularizedIntegral y = ∫ x in (-1 : ℝ)..1, y / (2 * (x ^ 2 + y ^ 2)) := (rfl)

end Papers.arxiv_2409_02144
