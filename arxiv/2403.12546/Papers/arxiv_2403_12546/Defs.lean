module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Silvio Barandun, Erik Orvehed
   Hiltunen, Richard V. Craster, Habib Ammari, "A two-scale effective model for defect-induced
   localization transitions in non-Hermitian systems", arXiv:2403.12546 (v1),
   https://arxiv.org/abs/2403.12546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import PaperLib.Analysis.Fredholm.ToeplitzIndex

/-!
# Core Definitions for the Hatano-Nelson Defect Localization Model

Core definitions, operators, Toeplitz symbol, skin-effect region, modified standing modes,
long-scale effective envelope, and finite-lattice Dirichlet matrices for the non-Hermitian
Hatano-Nelson lattice model with a single on-site defect.

## Main declarations

- `Papers.arxiv_2403_12546.kroneckerDelta0`: Kronecker delta $\delta_{n,0}$ on $\mathbb{Z}$.
- `Papers.arxiv_2403_12546.defectPotential`: On-site potential $V_n = v + d\delta_{n,0}$.
- `Papers.arxiv_2403_12546.perturbedDefectPotential`: $\epsilon$-perturbed critical defect
  potential $V_n = v + s(2\sinh\gamma + \alpha\epsilon)\delta_{n,0}$.
- `Papers.arxiv_2403_12546.hatanoNelsonOp`: Infinite-lattice Hatano-Nelson operator
  $(H\psi)_n = V_n\psi_n + e^{-\gamma}\psi_{n-1} + e^{\gamma}\psi_{n+1}$.
- `Papers.arxiv_2403_12546.toeplitzSymbol`: Unperturbed Toeplitz symbol
  $f_H(s) = v - e^{\gamma}s - e^{-\gamma}s^{-1}$.
- `Papers.arxiv_2403_12546.toeplitzSymbolCircle`: Continuous symbol on `UnitAddCircle`.
- `Papers.arxiv_2403_12546.skinRegion`: Open elliptical skin-effect region $\mathbb{W}$.
- `Papers.arxiv_2403_12546.modifiedStandingModePlus`: Critical mode $U^+(n)$ for positive defect.
- `Papers.arxiv_2403_12546.modifiedStandingModeMinus`: Critical mode $U^-(n)$ for negative
  defect.
- `Papers.arxiv_2403_12546.effectiveEnvelope`: Long-scale envelope
  $f(\eta) = \exp\bigl(-\frac{\alpha}{2\cosh\gamma}\lvert\eta\rvert\bigr)$.
- `Papers.arxiv_2403_12546.hatanoNelsonMatrix`: Finite $N$-site Dirichlet Hatano-Nelson matrix.

## Source correspondence

- `combined_for_arXiv.tex:135-138`: `hatanoNelsonOp`.
- `combined_for_arXiv.tex:141-145`: `toeplitzSymbol`, `toeplitzSymbolCircle`, `skinRegion`.
- `combined_for_arXiv.tex:156-162`: `defectPotential`,
  `modifiedStandingModePlus`, `modifiedStandingModeMinus`.
- `combined_for_arXiv.tex:166-168`: `perturbedDefectPotential`.
- `combined_for_arXiv.tex:180-182`: `effectiveEnvelope`.
- `combined_for_arXiv.tex:188, 194`: `hatanoNelsonMatrix`.
-/

namespace Papers.arxiv_2403_12546

public section

/-- Kronecker delta $\delta_{n,0}$ on $\mathbb{Z}$ taking the value $1$ at $n = 0$ and $0$
otherwise. -/
def kroneckerDelta0 (n : ℤ) : ℝ :=
  if n = 0 then 1 else 0

theorem kroneckerDelta0_def (n : ℤ) : kroneckerDelta0 n = if n = 0 then 1 else 0 := by
  unfold kroneckerDelta0
  rfl

@[simp]
theorem kroneckerDelta0_zero : kroneckerDelta0 0 = 1 := by
  simp [kroneckerDelta0_def]

@[simp]
theorem kroneckerDelta0_of_ne {n : ℤ} (hn : n ≠ 0) : kroneckerDelta0 n = 0 := by
  simp [kroneckerDelta0_def, hn]

/-- On-site potential $V_n = v + d \delta_{n,0}$ with background value $v \in \mathbb{R}$ and
single defect of strength $d \in \mathbb{R}$ at $n = 0$. -/
def defectPotential (v d : ℝ) (n : ℤ) : ℝ :=
  v + d * kroneckerDelta0 n

theorem defectPotential_def (v d : ℝ) (n : ℤ) :
    defectPotential v d n = v + d * kroneckerDelta0 n := by
  unfold defectPotential
  rfl

@[simp]
theorem defectPotential_zero (v d : ℝ) : defectPotential v d 0 = v + d := by
  simp [defectPotential_def]

@[simp]
theorem defectPotential_of_ne (v d : ℝ) {n : ℤ} (hn : n ≠ 0) :
    defectPotential v d n = v := by
  simp [defectPotential_def, hn]

/-- $\epsilon$-perturbed critical defect potential
$V_n = v + s(2\sinh\gamma + \alpha\epsilon)\delta_{n,0}$, where $s \in \{1, -1\}$ selects
positive or negative defect and $\alpha \in \{1, -1\}$ selects the sign of perturbation. -/
noncomputable def perturbedDefectPotential (s v γ α ε : ℝ) (n : ℤ) : ℝ :=
  defectPotential v (s * (2 * Real.sinh γ + α * ε)) n

theorem perturbedDefectPotential_def (s v γ α ε : ℝ) (n : ℤ) :
    perturbedDefectPotential s v γ α ε n =
      defectPotential v (s * (2 * Real.sinh γ + α * ε)) n := by
  unfold perturbedDefectPotential
  rfl

@[simp]
theorem perturbedDefectPotential_zero (s v γ α ε : ℝ) :
    perturbedDefectPotential s v γ α ε 0 = v + s * (2 * Real.sinh γ + α * ε) := by
  simp [perturbedDefectPotential_def]

@[simp]
theorem perturbedDefectPotential_of_ne (s v γ α ε : ℝ) {n : ℤ} (hn : n ≠ 0) :
    perturbedDefectPotential s v γ α ε n = v := by
  simp [perturbedDefectPotential_def, hn]

/-- Real-valued Hatano-Nelson lattice Hamiltonian on $\mathbb{Z}$ with potential $V : \mathbb{Z}
\to \mathbb{R}$ and non-reciprocity parameter $\gamma \in \mathbb{R}$:
$(H\psi)_n = V_n\psi_n + e^{-\gamma}\psi_{n-1} + e^{\gamma}\psi_{n+1}$. -/
noncomputable def hatanoNelsonOp (V : ℤ → ℝ) (γ : ℝ) (ψ : ℤ → ℝ) (n : ℤ) : ℝ :=
  V n * ψ n + Real.exp (-γ) * ψ (n - 1) + Real.exp γ * ψ (n + 1)

theorem hatanoNelsonOp_def (V : ℤ → ℝ) (γ : ℝ) :
    hatanoNelsonOp V γ = fun ψ n ↦
      V n * ψ n + Real.exp (-γ) * ψ (n - 1) + Real.exp γ * ψ (n + 1) := by
  unfold hatanoNelsonOp
  rfl

@[simp]
theorem hatanoNelsonOp_apply (V : ℤ → ℝ) (γ : ℝ) (ψ : ℤ → ℝ) (n : ℤ) :
    hatanoNelsonOp V γ ψ n =
      V n * ψ n + Real.exp (-γ) * ψ (n - 1) + Real.exp γ * ψ (n + 1) := by
  unfold hatanoNelsonOp
  rfl

/-- Complex-valued Hatano-Nelson lattice Hamiltonian on $\mathbb{Z}$ with real potential $V$ and
non-reciprocity parameter $\gamma \in \mathbb{R}$. -/
noncomputable def hatanoNelsonOpC (V : ℤ → ℝ) (γ : ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  (V n : ℂ) * ψ n + (Real.exp (-γ) : ℂ) * ψ (n - 1) + (Real.exp γ : ℂ) * ψ (n + 1)

theorem hatanoNelsonOpC_def (V : ℤ → ℝ) (γ : ℝ) :
    hatanoNelsonOpC V γ = fun ψ n ↦
      (V n : ℂ) * ψ n + (Real.exp (-γ) : ℂ) * ψ (n - 1) + (Real.exp γ : ℂ) * ψ (n + 1) := by
  unfold hatanoNelsonOpC
  rfl

@[simp]
theorem hatanoNelsonOpC_apply (V : ℤ → ℝ) (γ : ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    hatanoNelsonOpC V γ ψ n =
      (V n : ℂ) * ψ n + (Real.exp (-γ) : ℂ) * ψ (n - 1) + (Real.exp γ : ℂ) * ψ (n + 1) := by
  unfold hatanoNelsonOpC
  rfl

/-- Unperturbed Toeplitz symbol $f_H(s) = v - e^{\gamma}s - e^{-\gamma}s^{-1}$ for
$s \in \mathbb{C}$. -/
noncomputable def toeplitzSymbol (v γ : ℝ) (s : ℂ) : ℂ :=
  (v : ℂ) - (Real.exp γ : ℂ) * s - (Real.exp (-γ) : ℂ) * s⁻¹

theorem toeplitzSymbol_def (v γ : ℝ) :
    toeplitzSymbol v γ = fun s ↦
      (v : ℂ) - (Real.exp γ : ℂ) * s - (Real.exp (-γ) : ℂ) * s⁻¹ := by
  unfold toeplitzSymbol
  rfl

@[simp]
theorem toeplitzSymbol_apply (v γ : ℝ) (s : ℂ) :
    toeplitzSymbol v γ s = (v : ℂ) - (Real.exp γ : ℂ) * s - (Real.exp (-γ) : ℂ) * s⁻¹ := by
  unfold toeplitzSymbol
  rfl

/-- Continuous Toeplitz symbol on `UnitAddCircle` corresponding to
$t \mapsto v - e^{\gamma}e^{2\pi i t} - e^{-\gamma}e^{-2\pi i t}$. -/
noncomputable def toeplitzSymbolCircle (v γ : ℝ) : C(UnitAddCircle, ℂ) :=
  ContinuousMap.const UnitAddCircle (v : ℂ) -
    (Real.exp γ : ℂ) • fourier (T := 1) 1 -
    (Real.exp (-γ) : ℂ) • fourier (T := 1) (-1)

theorem toeplitzSymbolCircle_def (v γ : ℝ) :
    toeplitzSymbolCircle v γ =
      ContinuousMap.const UnitAddCircle (v : ℂ) -
        (Real.exp γ : ℂ) • fourier (T := 1) 1 -
        (Real.exp (-γ) : ℂ) • fourier (T := 1) (-1) := by
  unfold toeplitzSymbolCircle
  rfl

@[simp]
theorem toeplitzSymbolCircle_apply (v γ : ℝ) (t : UnitAddCircle) :
    toeplitzSymbolCircle v γ t =
      (v : ℂ) - (Real.exp γ : ℂ) * fourier (T := 1) 1 t -
        (Real.exp (-γ) : ℂ) * fourier (T := 1) (-1) t := by
  simp [toeplitzSymbolCircle_def]

/-- Open elliptical skin-effect region $\mathbb{W} \subset \mathbb{C}$ enclosed by the image
of the unit circle under `toeplitzSymbol v γ`:
$\bigl(\frac{\mathrm{Re}\,z - v}{2\cosh\gamma}\bigr)^2 +
 \bigl(\frac{\mathrm{Im}\,z}{2\sinh\gamma}\bigr)^2 < 1$. -/
def skinRegion (v γ : ℝ) : Set ℂ :=
  {z : ℂ |
    ((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2 < 1}

theorem skinRegion_def (v γ : ℝ) :
    skinRegion v γ =
      {z : ℂ |
        ((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2 < 1} := by
  unfold skinRegion
  rfl

@[simp]
theorem mem_skinRegion_iff (v γ : ℝ) (z : ℂ) :
    z ∈ skinRegion v γ ↔
      ((z.re - v) / (2 * Real.cosh γ)) ^ 2 + (z.im / (2 * Real.sinh γ)) ^ 2 < 1 := by
  rw [skinRegion_def]
  rfl

/-- Modified standing mode $U^+(n)$ at the positive critical defect $d = 2\sinh\gamma$:
$U^+(n) = 1$ for $n \le 0$ and $U^+(n) = (e^{-2\gamma})^n$ for $n > 0$. -/
noncomputable def modifiedStandingModePlus (γ : ℝ) (n : ℤ) : ℝ :=
  if n ≤ 0 then 1 else (Real.exp (-2 * γ)) ^ n

theorem modifiedStandingModePlus_def (γ : ℝ) :
    modifiedStandingModePlus γ = fun n ↦ if n ≤ 0 then 1 else (Real.exp (-2 * γ)) ^ n := by
  unfold modifiedStandingModePlus
  rfl

@[simp]
theorem modifiedStandingModePlus_of_nonpos (γ : ℝ) {n : ℤ} (hn : n ≤ 0) :
    modifiedStandingModePlus γ n = 1 := by
  simp [modifiedStandingModePlus_def, hn]

@[simp]
theorem modifiedStandingModePlus_of_pos (γ : ℝ) {n : ℤ} (hn : 0 < n) :
    modifiedStandingModePlus γ n = (Real.exp (-2 * γ)) ^ n := by
  simp [modifiedStandingModePlus_def, not_le.mpr hn]

theorem modifiedStandingModePlus_of_nonneg (γ : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    modifiedStandingModePlus γ n = (Real.exp (-2 * γ)) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hpos
  · simp
  · exact modifiedStandingModePlus_of_pos γ hpos

/-- Modified standing mode $U^-(n)$ at the negative critical defect $d = -2\sinh\gamma$:
$U^-(n) = (-1)^n$ for $n \le 0$ and $U^-(n) = (-e^{-2\gamma})^n$ for $n > 0$. -/
noncomputable def modifiedStandingModeMinus (γ : ℝ) (n : ℤ) : ℝ :=
  if n ≤ 0 then (-1 : ℝ) ^ n else (-Real.exp (-2 * γ)) ^ n

theorem modifiedStandingModeMinus_def (γ : ℝ) :
    modifiedStandingModeMinus γ = fun n ↦
      if n ≤ 0 then (-1 : ℝ) ^ n else (-Real.exp (-2 * γ)) ^ n := by
  unfold modifiedStandingModeMinus
  rfl

@[simp]
theorem modifiedStandingModeMinus_of_nonpos (γ : ℝ) {n : ℤ} (hn : n ≤ 0) :
    modifiedStandingModeMinus γ n = (-1 : ℝ) ^ n := by
  simp [modifiedStandingModeMinus_def, hn]

@[simp]
theorem modifiedStandingModeMinus_of_pos (γ : ℝ) {n : ℤ} (hn : 0 < n) :
    modifiedStandingModeMinus γ n = (-Real.exp (-2 * γ)) ^ n := by
  simp [modifiedStandingModeMinus_def, not_le.mpr hn]

theorem modifiedStandingModeMinus_of_nonneg (γ : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    modifiedStandingModeMinus γ n = (-Real.exp (-2 * γ)) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hpos
  · simp
  · exact modifiedStandingModeMinus_of_pos γ hpos

/-- Long-scale amplitude modulation envelope
$f(\eta) = \exp\bigl(-\frac{\alpha}{2\cosh\gamma}\lvert\eta\rvert\bigr)$ solving the
effective $\delta$-potential Schrödinger model. -/
noncomputable def effectiveEnvelope (γ α η : ℝ) : ℝ :=
  Real.exp (-(α / (2 * Real.cosh γ)) * |η|)

theorem effectiveEnvelope_def (γ α : ℝ) :
    effectiveEnvelope γ α = fun η ↦ Real.exp (-(α / (2 * Real.cosh γ)) * |η|) := by
  unfold effectiveEnvelope
  rfl

@[simp]
theorem effectiveEnvelope_apply (γ α η : ℝ) :
    effectiveEnvelope γ α η = Real.exp (-(α / (2 * Real.cosh γ)) * |η|) := by
  unfold effectiveEnvelope
  rfl

theorem effectiveEnvelope_zero (γ α : ℝ) : effectiveEnvelope γ α 0 = 1 := by
  simp

theorem effectiveEnvelope_pos (γ α η : ℝ) : 0 < effectiveEnvelope γ α η := by
  rw [effectiveEnvelope_apply]
  exact Real.exp_pos _

/-- Real sign function $\mathrm{sgn}(x)$ taking $1$ for $x > 0$, $-1$ for $x < 0$, and $0$ at
$x = 0$. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSign_def :
    realSign = fun x ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := by
  unfold realSign
  rfl

@[simp]
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign_def, hx]

@[simp]
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign_def, not_lt.mpr hx.le, hx]

@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign_def]

/-- Finite $N$-site Hatano-Nelson tridiagonal matrix with Dirichlet boundary conditions,
on-site potential $V : \mathrm{Fin}\,N \to \mathbb{R}$, and non-reciprocity $\gamma$. -/
noncomputable def hatanoNelsonMatrix (N : ℕ) (V : Fin N → ℝ) (γ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if (i : ℕ) = (j : ℕ) then V i
    else if (i : ℕ) + 1 = (j : ℕ) then Real.exp γ
    else if (j : ℕ) + 1 = (i : ℕ) then Real.exp (-γ)
    else 0

theorem hatanoNelsonMatrix_def (N : ℕ) (V : Fin N → ℝ) (γ : ℝ) :
    hatanoNelsonMatrix N V γ =
      Matrix.of fun i j : Fin N ↦
        if (i : ℕ) = (j : ℕ) then V i
        else if (i : ℕ) + 1 = (j : ℕ) then Real.exp γ
        else if (j : ℕ) + 1 = (i : ℕ) then Real.exp (-γ)
        else 0 := by
  unfold hatanoNelsonMatrix
  rfl

@[simp]
theorem hatanoNelsonMatrix_apply (N : ℕ) (V : Fin N → ℝ) (γ : ℝ) (i j : Fin N) :
    hatanoNelsonMatrix N V γ i j =
      if (i : ℕ) = (j : ℕ) then V i
      else if (i : ℕ) + 1 = (j : ℕ) then Real.exp γ
      else if (j : ℕ) + 1 = (i : ℕ) then Real.exp (-γ)
      else 0 := by
  simp [hatanoNelsonMatrix_def]

/-- Gauge-transformed symmetric tridiagonal matrix $J^{(N)}$ with diagonal $V$ and unit
off-diagonals, similar to `hatanoNelsonMatrix N V γ` via $\mathrm{diag}(e^{-\gamma j})$. -/
def symmetricTridiagonalMatrix (N : ℕ) (V : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if (i : ℕ) = (j : ℕ) then V i
    else if (i : ℕ) + 1 = (j : ℕ) then 1
    else if (j : ℕ) + 1 = (i : ℕ) then 1
    else 0

theorem symmetricTridiagonalMatrix_def (N : ℕ) (V : Fin N → ℝ) :
    symmetricTridiagonalMatrix N V =
      Matrix.of fun i j : Fin N ↦
        if (i : ℕ) = (j : ℕ) then V i
        else if (i : ℕ) + 1 = (j : ℕ) then 1
        else if (j : ℕ) + 1 = (i : ℕ) then 1
        else 0 := by
  unfold symmetricTridiagonalMatrix
  rfl

@[simp]
theorem symmetricTridiagonalMatrix_apply (N : ℕ) (V : Fin N → ℝ) (i j : Fin N) :
    symmetricTridiagonalMatrix N V i j =
      if (i : ℕ) = (j : ℕ) then V i
      else if (i : ℕ) + 1 = (j : ℕ) then 1
      else if (j : ℕ) + 1 = (i : ℕ) then 1
      else 0 := by
  simp [symmetricTridiagonalMatrix_def]

/-! ### Elementary Hyperbolic Identities -/

/-- For every $\gamma \in \mathbb{R}$, $\sinh\gamma < \cosh\gamma$. -/
theorem sinh_lt_cosh (γ : ℝ) : Real.sinh γ < Real.cosh γ := by
  rw [Real.sinh_eq, Real.cosh_eq]
  have hexp : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  linarith

/-- Identity $2\cosh\gamma = e^{\gamma} + e^{-\gamma}$. -/
theorem two_mul_cosh (γ : ℝ) : 2 * Real.cosh γ = Real.exp γ + Real.exp (-γ) := by
  rw [Real.cosh_eq]
  ring

/-- Identity $2\sinh\gamma = e^{\gamma} - e^{-\gamma}$. -/
theorem two_mul_sinh (γ : ℝ) : 2 * Real.sinh γ = Real.exp γ - Real.exp (-γ) := by
  rw [Real.sinh_eq]
  ring

/-- Identity $1 - \tanh^2\gamma = (\cosh\gamma)^{-2}$. -/
theorem one_sub_tanh_sq (γ : ℝ) : 1 - (Real.tanh γ) ^ 2 = (Real.cosh γ)⁻¹ ^ 2 := by
  have hc : Real.cosh γ ≠ 0 := (Real.cosh_pos γ).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  have h1 : Real.cosh γ ^ 2 - Real.sinh γ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq γ
  field_simp [hc]
  linarith

end

end Papers.arxiv_2403_12546
