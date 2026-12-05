module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v1),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.UnboundedOperator.HarmonicOscillator1D
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2404_12286.OperatorCalculus
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Harmonic Oscillator Spaces and Operators on $L^2(\mathbb{R})$ and $\ell^2(\mathbb{N})$

Canonical Hilbert spaces, orthonormal Hermite/number bases, the Wiener–Itô unitary equivalence,
shift and diagonal operators, ladder and phase operators, and position/momentum/number operators
for Fumio Hiroshima and Noriaki Teranishi, *Conjugate Operators of 1D-harmonic Oscillator*
(`arXiv:2404.12286v1`).

## Main declarations

- `L2R`, `ell2`, `xi`, `vacuum`, `ell2Fin`, `ell2Even`, `ell2Odd`, `l2Even`, `l2Odd`, `wienerItoU`:
  $L^2(\mathbb{R})$, $\ell^2(\mathbb{N})$, basis $\{\xi_n\}$, finite-particle and parity
  subspaces, and the Wiener–Itô unitary equivalence $U : L^2(\mathbb{R}) \simeq \ell^2$.
- `diagOp`, `numberOp`, `leftShift`, `rightShift`, `projEven`, `projGe2`, `annihOp`, `creatOp`,
  `creatInvOp`, `phaseOp`, `phiOp`: shift, diagonal, ladder, and phase operators on $\ell^2$.
- `posOp`, `posInvOp`, `momOp`, `numberOpL2`, `annihOpL2`, `creatOpL2`, `expItN`: operators on
  $L^2(\mathbb{R})$ and the unitary time-evolution group $e^{itN}$ on $\ell^2$.

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v1`):
Sections 2.2–2.3 (`\label{unitary}`, `\label{LL}`), `\label{phase}`, and Section 4.1.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Canonical Spaces $L^2(\mathbb{R})$, $\ell^2(\mathbb{N})$, and Wiener–Itô Equivalence -/

/-- The Hilbert space $L^2(\mathbb{R}; \mathbb{C})$. -/
abbrev L2R : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- The sequence Hilbert space $\ell^2(\mathbb{N}; \mathbb{C})$. -/
abbrev ell2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The standard orthonormal basis vector `ξ_n = lp.single 2 n 1` in `ℓ²(ℕ)`. -/
def xi (n : ℕ) : ell2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)

theorem xi_def (n : ℕ) : xi n = lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := rfl

/-- The vacuum vector `Ω = ξ_0 = (1, 0, 0, ...)` in `ℓ²(ℕ)`. -/
def vacuum : ell2 := xi 0

@[simp]
theorem xi_apply (n k : ℕ) : xi n k = if k = n then 1 else 0 := by
  simp only [xi, lp.single_apply, Pi.single_apply]

@[simp]
theorem vacuum_eq_xi_zero : vacuum = xi 0 := rfl

@[simp]
theorem norm_xi (n : ℕ) : ‖xi n‖ = 1 := by
  simp [xi, lp.norm_single]

@[simp]
theorem inner_xi_apply (n : ℕ) (φ : ell2) : ⟪xi n, φ⟫_ℂ = φ n := by
  rw [lp.inner_eq_tsum, tsum_eq_single n]
  · simp [xi_apply]
  · intro k hk; simp [xi_apply, hk]

@[simp]
theorem inner_apply_xi (φ : ell2) (n : ℕ) : ⟪φ, xi n⟫_ℂ = conj (φ n) := by
  rw [← inner_conj_symm, inner_xi_apply]

theorem ell2_norm_sq_eq_tsum (φ : ell2) : ‖φ‖ ^ 2 = ∑' n : ℕ, ‖φ n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) φ
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

theorem ell2_summable_norm_sq (φ : ell2) : Summable fun n : ℕ ↦ ‖φ n‖ ^ 2 := by
  have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp φ)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Construct an element of `ℓ²(ℕ)` from a square-summable sequence. -/
def mkEll2 (f : ℕ → ℂ) (hf : Summable fun n : ℕ ↦ ‖f n‖ ^ 2) : ell2 :=
  ⟨f, by
    change Memℓp f 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf⟩

@[simp]
theorem mkEll2_apply (f : ℕ → ℂ) (hf : Summable fun n : ℕ ↦ ‖f n‖ ^ 2) (n : ℕ) :
    mkEll2 f hf n = f n :=
  rfl

/-- The Wiener–Itô unitary equivalence `U : L²(ℝ) ≃ₗᵢ[ℂ] ℓ²(ℕ)` sending the `n`-th Hermite
function `v_n = TauCeti.hermiteFunctionLp ℂ n` to `ξ_n` (eq. `\label{unitary}`). -/
def wienerItoU : L2R ≃ₗᵢ[ℂ] ell2 :=
  (TauCeti.hermiteHilbertBasis ℂ).repr

@[simp]
theorem wienerItoU_hermiteFunctionLp (n : ℕ) :
    wienerItoU (TauCeti.hermiteFunctionLp ℂ n) = xi n :=
  TauCeti.hermiteHilbertBasis_repr_self (𝕜 := ℂ) n

theorem wienerItoU_apply (f : L2R) (n : ℕ) :
    wienerItoU f n = ⟪TauCeti.hermiteFunctionLp ℂ n, f⟫_ℂ :=
  TauCeti.hermiteHilbertBasis_repr_apply (𝕜 := ℂ) f n

/-- The finite-particle subspace `ℓ²_fin = span {ξ_n | n ∈ ℕ}`. -/
def ell2Fin : Submodule ℂ ell2 :=
  Submodule.span ℂ (Set.range xi)

/-- The closed even subspace `ℓ²_e = {φ ∈ ℓ² | ∀ n, φ (2n + 1) = 0}`. -/
def ell2Even : Submodule ℂ ell2 where
  carrier := {φ : ell2 | ∀ n : ℕ, φ (2 * n + 1) = 0}
  zero_mem' := fun _ ↦ rfl
  add_mem' := fun hf hg n ↦ by simp [hf n, hg n]
  smul_mem' := fun c _ hf n ↦ by simp [lp.coeFn_smul, hf n]

/-- The closed odd subspace `ℓ²_o = {φ ∈ ℓ² | ∀ n, φ (2n) = 0}`. -/
def ell2Odd : Submodule ℂ ell2 where
  carrier := {φ : ell2 | ∀ n : ℕ, φ (2 * n) = 0}
  zero_mem' := fun _ ↦ rfl
  add_mem' := fun hf hg n ↦ by simp [hf n, hg n]
  smul_mem' := fun c _ hf n ↦ by simp [lp.coeFn_smul, hf n]

@[simp]
theorem mem_ell2Even_iff {φ : ell2} : φ ∈ ell2Even ↔ ∀ n : ℕ, φ (2 * n + 1) = 0 :=
  Iff.rfl

@[simp]
theorem mem_ell2Odd_iff {φ : ell2} : φ ∈ ell2Odd ↔ ∀ n : ℕ, φ (2 * n) = 0 :=
  Iff.rfl

theorem isClosed_ell2Even : IsClosed (ell2Even : Set ell2) := by
  have heq : (ell2Even : Set ell2) = ⋂ n : ℕ, (fun φ : ell2 ↦ φ (2 * n + 1)) ⁻¹' {0} := by
    ext φ; simp
  rw [heq]
  exact isClosed_iInter fun n ↦
    isClosed_singleton.preimage ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (2 * n + 1)).continuous)

theorem isClosed_ell2Odd : IsClosed (ell2Odd : Set ell2) := by
  have heq : (ell2Odd : Set ell2) = ⋂ n : ℕ, (fun φ : ell2 ↦ φ (2 * n)) ⁻¹' {0} := by
    ext φ; simp
  rw [heq]
  exact isClosed_iInter fun n ↦
    isClosed_singleton.preimage ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (2 * n)).continuous)

/-- Even functions in `L²(ℝ)`: `L²_e(ℝ) = {f ∈ L²(ℝ) | l2Reflect f = f}`. -/
def l2Even : Submodule ℂ L2R where
  carrier := {f : L2R | TauCeti.l2Reflect f = f}
  zero_mem' := by simp
  add_mem' := fun hf hg ↦ by change TauCeti.l2Reflect (_ + _) = _ + _; rw [map_add, hf, hg]
  smul_mem' := fun c _ hf ↦ by change TauCeti.l2Reflect (c • _) = c • _; rw [map_smul, hf]

/-- Odd functions in `L²(ℝ)`: `L²_o(ℝ) = {f ∈ L²(ℝ) | l2Reflect f = -f}`. -/
def l2Odd : Submodule ℂ L2R where
  carrier := {f : L2R | TauCeti.l2Reflect f = -f}
  zero_mem' := by simp
  add_mem' := fun hf hg ↦ by
    change TauCeti.l2Reflect (_ + _) = -(_ + _); rw [map_add, hf, hg, neg_add]
  smul_mem' := fun c _ hf ↦ by
    change TauCeti.l2Reflect (c • _) = -(c • _); rw [map_smul, hf, smul_neg]

/-! ### 2. Shift Operators `L`, `L*`, Diagonal Operators, and Ladder Operators on `ℓ²` -/

/-- A diagonal operator `f_N = f(N)` on `ℓ²(ℕ)` via `MeasureTheory.lpDiagonalOp`. -/
abbrev diagOp (f : ℕ → ℂ) : ell2 →ₗ.[ℂ] ell2 :=
  MeasureTheory.lpDiagonalOp f

/-- The particle number operator `N` on `ℓ²(ℕ)`: `(N φ)_n = n * φ_n`. -/
def numberOp : ell2 →ₗ.[ℂ] ell2 :=
  diagOp (fun n : ℕ ↦ (n : ℂ))

theorem numberOp_def : numberOp = MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ)) :=
  rfl

theorem isSelfAdjoint_numberOp : IsSelfAdjoint numberOp :=
  MeasureTheory.isSelfAdjoint_lpDiagonalOp_nat

/-- The left shift operator `L : ℓ² →L[ℂ] ℓ²`, `(L φ)_n = φ_{n + 1}` (Section 2.3). -/
def leftShift : ell2 →L[ℂ] ell2 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        mkEll2 (fun n ↦ φ (n + 1)) ((summable_nat_add_iff 1).mpr (ell2_summable_norm_sq φ))
      map_add' := fun φ ψ ↦ by ext n; simp
      map_smul' := fun c φ ↦ by ext n; simp [lp.coeFn_smul] }
    1
    (fun φ ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
      have hφ := ell2_summable_norm_sq φ
      have hshift : (∑' n : ℕ, ‖φ (n + 1)‖ ^ 2) + ‖φ 0‖ ^ 2 = ∑' n : ℕ, ‖φ n‖ ^ 2 := by
        rw [hφ.tsum_eq_zero_add, add_comm]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, mkEll2_apply]
      linarith [sq_nonneg ‖φ 0‖])

@[simp]
theorem leftShift_apply (φ : ell2) (n : ℕ) : leftShift φ n = φ (n + 1) :=
  rfl

/-- The right shift operator `L* : ℓ² →L[ℂ] ℓ²`, `(L* φ)_0 = 0`, `(L* φ)_{n + 1} = φ_n`. -/
def rightShift : ell2 →L[ℂ] ell2 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        mkEll2 (fun n ↦ match n with | 0 => 0 | k + 1 => φ k)
          ((summable_nat_add_iff 1).mp (by simpa using ell2_summable_norm_sq φ))
      map_add' := fun φ ψ ↦ by ext n; cases n <;> simp
      map_smul' := fun c φ ↦ by ext n; cases n <;> simp [lp.coeFn_smul] }
    1
    (fun φ ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
      have hs : Summable fun n : ℕ ↦ ‖(match n with | 0 => (0 : ℂ) | k + 1 => φ k)‖ ^ 2 :=
        (summable_nat_add_iff 1).mp (by simpa using ell2_summable_norm_sq φ)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, mkEll2_apply]
      rw [hs.tsum_eq_zero_add]
      simp)

@[simp]
theorem rightShift_apply_zero (φ : ell2) : rightShift φ 0 = 0 :=
  rfl

@[simp]
theorem rightShift_apply_succ (φ : ell2) (n : ℕ) : rightShift φ (n + 1) = φ n :=
  rfl

@[simp]
theorem leftShift_pow_apply (k : ℕ) (φ : ell2) (n : ℕ) : (leftShift ^ k) φ n = φ (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, leftShift_apply, ih]
    exact congrArg (φ ·) (by omega)

@[simp]
theorem rightShift_pow_apply (k : ℕ) (φ : ell2) (n : ℕ) :
    (rightShift ^ k) φ n = if k ≤ n then φ (n - k) else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases n with
    | zero => simp
    | succ m =>
      rw [rightShift_apply_succ, ih]
      by_cases h : k ≤ m
      · simp [h]
      · have h' : ¬(k + 1 ≤ m + 1) := by omega
        simp [h, h']

@[simp]
theorem leftShift_xi_zero : leftShift (xi 0) = 0 := by
  ext n; simp

@[simp]
theorem leftShift_xi_succ (n : ℕ) : leftShift (xi (n + 1)) = xi n := by
  ext k; simp [xi_apply]

@[simp]
theorem rightShift_xi (n : ℕ) : rightShift (xi n) = xi (n + 1) := by
  ext k
  cases k with
  | zero => simp [xi_apply]
  | succ m => simp [xi_apply]

theorem leftShift_adjoint : ContinuousLinearMap.adjoint leftShift = rightShift := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro φ ψ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable fun n : ℕ ↦ ⟪rightShift φ n, ψ n⟫_ℂ :=
    lp.summable_inner (rightShift φ) ψ
  rw [hsum.tsum_eq_zero_add]
  simp only [rightShift_apply_zero, inner_zero_left, zero_add, rightShift_apply_succ,
    leftShift_apply]

theorem rightShift_adjoint : ContinuousLinearMap.adjoint rightShift = leftShift := by
  rw [← leftShift_adjoint, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem leftShift_comp_rightShift : leftShift.comp rightShift = ContinuousLinearMap.id ℂ ell2 := by
  ext φ n; simp

theorem norm_rightShift_apply (φ : ell2) : ‖rightShift φ‖ = ‖φ‖ := by
  have hsq : ‖rightShift φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
    have hs : Summable fun n : ℕ ↦ ‖rightShift φ n‖ ^ 2 := ell2_summable_norm_sq (rightShift φ)
    rw [hs.tsum_eq_zero_add]
    simp
  nlinarith [norm_nonneg (rightShift φ), norm_nonneg φ]

theorem norm_leftShift_le : ‖leftShift‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_leftShift : ‖leftShift‖ = 1 := by
  refine le_antisymm norm_leftShift_le ?_
  have h := leftShift.le_opNorm (xi 1)
  rw [leftShift_xi_succ, norm_xi, norm_xi, mul_one] at h
  exact h

theorem norm_rightShift : ‖rightShift‖ = 1 := by
  rw [← leftShift_adjoint, ContinuousLinearMap.adjoint.norm_map, norm_leftShift]

/-- Orthogonal projection `P_0` onto `ℓ²_e = span {ξ_{2n}}`. -/
def projEven : ell2 →L[ℂ] ell2 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        mkEll2 (fun n ↦ if Even n then φ n else 0)
          ((ell2_summable_norm_sq φ).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by
            split_ifs <;> simp)
      map_add' := fun φ ψ ↦ by
        ext n
        simp only [mkEll2_apply, lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c φ ↦ by
        ext n
        simp only [mkEll2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
    1
    (fun φ ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
      have hφ := ell2_summable_norm_sq φ
      have hs : Summable fun n : ℕ ↦ ‖(if Even n then φ n else 0)‖ ^ 2 :=
        hφ.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by split_ifs <;> simp
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, mkEll2_apply]
      exact hs.tsum_le_tsum (fun n ↦ by split_ifs <;> simp) hφ)

@[simp]
theorem projEven_apply (φ : ell2) (n : ℕ) : projEven φ n = if Even n then φ n else 0 :=
  rfl

/-- Orthogonal projection `P_{≥ 2}` onto `span {ξ_n | n ≥ 2}`, equal to `(L*)^2 L^2`. -/
def projGe2 : ell2 →L[ℂ] ell2 :=
  (rightShift ^ 2).comp (leftShift ^ 2)

@[simp]
theorem projGe2_apply (φ : ell2) (n : ℕ) : projGe2 φ n = if 2 ≤ n then φ n else 0 := by
  simp only [projGe2, ContinuousLinearMap.comp_apply, rightShift_pow_apply, leftShift_pow_apply]
  split_ifs with h
  · exact congrArg (φ ·) (by omega)
  · rfl

/-- The annihilation operator `a` on `ℓ²(ℕ)`: `(a φ)_n = √(n + 1) φ_{n + 1}` (maximal domain). -/
def annihOp : ell2 →ₗ.[ℂ] ell2 :=
  opComp (diagOp (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ) : ℂ))) (leftShift.toLinearMap.toPMap ⊤)

theorem annihOp_def :
    annihOp = opComp (diagOp (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ) : ℂ)))
      (leftShift.toLinearMap.toPMap ⊤) := rfl

/-- The creation operator `a*` on `ℓ²(ℕ)`: `(a* φ)_0 = 0`, `(a* φ)_{n + 1} = √(n + 1) φ_n`. -/
def creatOp : ell2 →ₗ.[ℂ] ell2 :=
  opComp (rightShift.toLinearMap.toPMap ⊤) (diagOp (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ) : ℂ)))

theorem creatOp_def :
    creatOp = opComp (rightShift.toLinearMap.toPMap ⊤)
      (diagOp (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ) : ℂ))) := rfl

/-- The inverse of the creation operator `(a*)⁻¹` on `ℓ²(ℕ)` (Section 4.1):
`D((a*)⁻¹) = {φ ∈ ℓ² | φ_0 = 0}`, `((a*)⁻¹ φ)_n = (√(n + 1))⁻¹ φ_{n + 1}`. -/
def creatInvOp : ell2 →ₗ.[ℂ] ell2 where
  domain :=
    { carrier := {φ : ell2 | φ 0 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} hf hg ↦ by
        change a 0 = 0 at hf
        change b 0 = 0 at hg
        change (a + b : ell2) 0 = 0
        simp [hf, hg]
      smul_mem' := fun c a hf ↦ by
        change a 0 = 0 at hf
        change (c • a : ell2) 0 = 0
        simp [lp.coeFn_smul, hf] }
  toFun :=
    { toFun := fun φ ↦
        mkEll2 (fun n ↦ (((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : ℂ) * φ.1 (n + 1))
          (((summable_nat_add_iff 1).mpr (ell2_summable_norm_sq φ.1)).of_nonneg_of_le
            (fun _ ↦ sq_nonneg _) fun n ↦ by
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
              have h1 : |(Real.sqrt (n + 1 : ℝ))⁻¹| ^ 2 ≤ 1 := by
                rw [sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
                exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              nlinarith [sq_nonneg ‖φ.1 (n + 1)‖])
      map_add' := fun φ ψ ↦ by ext n; simp [mul_add]
      map_smul' := fun c φ ↦ by ext n; simp [lp.coeFn_smul]; ring }

@[simp]
theorem mem_creatInvOp_domain_iff {φ : ell2} : φ ∈ creatInvOp.domain ↔ φ 0 = 0 :=
  Iff.rfl

@[simp]
theorem creatInvOp_apply (φ : creatInvOp.domain) (n : ℕ) :
    creatInvOp φ n = (((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : ℂ) * φ.1 (n + 1) :=
  rfl

/-- The phase operator `ρ = -(i/2) (log a - log a*)` on `ℓ²(ℕ)` (eq. `\label{phase}`). -/
def phaseOp : ell2 →ₗ.[ℂ] ell2 :=
  (-(Complex.I / 2)) • (opLog annihOp - opLog creatOp)

/-- The operator `φ = (a + a*) / √2` on `ℓ²(ℕ)` (unitary image of position `q`). -/
def phiOp : ell2 →ₗ.[ℂ] ell2 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (annihOp + creatOp)

/-! ### 3. Position, Momentum, and Number Operators on $L^2(\mathbb{R})$ -/

/-- The position operator `q = M_x` on `L²(ℝ)`. -/
def posOp : L2R →ₗ.[ℂ] L2R :=
  MeasureTheory.l2MultOp volume (fun x : ℝ ↦ (x : ℂ))

theorem posOp_def : posOp = MeasureTheory.l2MultOp volume (fun x : ℝ ↦ (x : ℂ)) := rfl

/-- The inverse position operator `q⁻¹ = M_{1/x}` on `L²(ℝ)`. -/
def posInvOp : L2R →ₗ.[ℂ] L2R :=
  MeasureTheory.l2MultOp volume (fun x : ℝ ↦ ((x : ℂ)⁻¹))

theorem posInvOp_def : posInvOp = MeasureTheory.l2MultOp volume (fun x : ℝ ↦ ((x : ℂ)⁻¹)) := rfl

/-- The self-adjoint momentum operator `p = -i d/dx = ℱ⁻¹ M_ξ ℱ` on `L²(ℝ)`. -/
def momOp : L2R →ₗ.[ℂ] L2R :=
  LinearPMap.unitaryConj (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm
    (MeasureTheory.l2MultOp volume (fun ξ : ℝ ↦ (ξ : ℂ)))

theorem momOp_def :
    momOp = LinearPMap.unitaryConj (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm
      (MeasureTheory.l2MultOp volume (fun ξ : ℝ ↦ (ξ : ℂ))) := rfl

/-- The number operator `N` on `L²(ℝ)`, unitarily equivalent to `numberOp` via `wienerItoU`. -/
def numberOpL2 : L2R →ₗ.[ℂ] L2R :=
  LinearPMap.unitaryConj wienerItoU.symm numberOp

theorem numberOpL2_def : numberOpL2 = LinearPMap.unitaryConj wienerItoU.symm numberOp := rfl

/-- The annihilation operator `a` on `L²(ℝ)`, unitarily equivalent to `annihOp`. -/
def annihOpL2 : L2R →ₗ.[ℂ] L2R :=
  LinearPMap.unitaryConj wienerItoU.symm annihOp

/-- The creation operator `a*` on `L²(ℝ)`, unitarily equivalent to `creatOp`. -/
def creatOpL2 : L2R →ₗ.[ℂ] L2R :=
  LinearPMap.unitaryConj wienerItoU.symm creatOp

theorem isSelfAdjoint_posOp : IsSelfAdjoint posOp :=
  MeasureTheory.isSelfAdjoint_l2MultOp_position_real

theorem isSelfAdjoint_momOp : IsSelfAdjoint momOp :=
  LinearPMap.isSelfAdjoint_unitaryConj MeasureTheory.isSelfAdjoint_l2MultOp_position_real

theorem isSelfAdjoint_numberOpL2 : IsSelfAdjoint numberOpL2 :=
  LinearPMap.isSelfAdjoint_unitaryConj isSelfAdjoint_numberOp

/-- Linear map `e^{i t N} : ℓ² →ₗ[ℂ] ℓ²` sending `(φ_n)` to `(e^{i t n} φ_n)`. -/
def expItNLinear (t : ℝ) : ell2 →ₗ[ℂ] ell2 where
  toFun := fun φ ↦
    mkEll2 (fun n ↦ Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * φ n)
      ((ell2_summable_norm_sq φ).congr fun n ↦ by
        have hnorm : ‖Complex.exp (Complex.I * (t : ℂ) * (n : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        simp [hnorm])
  map_add' := fun φ ψ ↦ by ext n; simp [mul_add]
  map_smul' := fun c φ ↦ by ext n; simp [lp.coeFn_smul]; ring

/-- The unitary time-evolution group `e^{i t N}` on `ℓ²(ℕ)`: `(e^{i t N} φ)_n = e^{i t n} φ_n`. -/
def expItN (t : ℝ) : ell2 ≃ₗᵢ[ℂ] ell2 where
  toLinearEquiv := LinearEquiv.ofLinearMap (expItNLinear t) (expItNLinear (-t))
    (by
      ext φ n
      change Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) *
        (Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (n : ℂ)) * φ n) = φ n
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : Complex.I * (t : ℂ) * (n : ℂ) + Complex.I * ((-t : ℝ) : ℂ) * (n : ℂ) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul])
    (by
      ext φ n
      change Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (n : ℂ)) *
        (Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * φ n) = φ n
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : Complex.I * ((-t : ℝ) : ℂ) * (n : ℂ) + Complex.I * (t : ℂ) * (n : ℂ) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul])
  norm_map' := fun φ ↦ by
    change ‖expItNLinear t φ‖ = ‖φ‖
    have hsq : ‖expItNLinear t φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      change ‖Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * φ n‖ ^ 2 = ‖φ n‖ ^ 2
      have hnorm : ‖Complex.exp (Complex.I * (t : ℂ) * (n : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      simp [hnorm]
    nlinarith [norm_nonneg (expItNLinear t φ), norm_nonneg φ]

@[simp]
theorem expItN_apply (t : ℝ) (φ : ell2) (n : ℕ) :
    expItN t φ n = Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * φ n :=
  rfl

@[simp]
theorem expItN_symm_apply (t : ℝ) (φ : ell2) (n : ℕ) :
    (expItN t).symm φ n = Complex.exp (-(Complex.I * (t : ℂ) * (n : ℂ))) * φ n := by
  change Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (n : ℂ)) * φ n = _
  congr 2; push_cast; ring

theorem expItN_symm_eq (t : ℝ) : (expItN t).symm = expItN (-t) := by
  ext φ n
  simp only [expItN_symm_apply, expItN_apply]
  congr 2; push_cast; ring

end Papers.arxiv_2404_12286

end
