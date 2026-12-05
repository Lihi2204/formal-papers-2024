module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Vaszary, "Carleman Linearization of
   Partial Differential Equations", arXiv:2412.00014 (v1), https://arxiv.org/abs/2412.00014v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Nilpotent.Exp
public import Papers.arxiv_2412_00014.PdeOperators

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncated PDE Carleman System, Nilpotency, and Analytical Solutions

This module formalizes the finite-level truncation of the PDE Carleman linear system, its
exact truncation residual, nilpotent block-exponential formula when $F_0 = 0$ and $F_1 = 0$,
and variation-of-constants existence and uniqueness on Banach spaces, following Section 3.2 and
Section 4.1 of Tamás Á. Vaszary, *Carleman Linearization of Partial Differential Equations*
(`arXiv:2412.00014v1`).

## Main declarations

- `PdeCarlemanState`, `pdeCarlemanOp`, `pdeCarlemanForce`, `pdeCarlemanInit`,
  `pdeCarlemanLastBlock`: state space, block-tridiagonal operator $\mathcal{A}_N$, forcing
  $b_N$, and initial state $\mathbf{z}_0$ of the truncated PDE Carleman system.
- `pdeCarlemanOp_apply_add_force` and `pde_carleman_truncation_residual`: blockwise formula for
  $\mathcal{A}_N \mathbf{z} + b_N$ and exact truncation residual for continuous Kronecker powers.
- `iteratedSuperOp`, `pdeCarlemanOp_nilpotent_of_eq_zero`, `pdeCarlemanNilpotentExp_apply_block`,
  `pdeCarlemanNilpotentExp_apply`, `pdeCarlemanNilpotentSol_hasDerivAt`: nilpotency, explicit
  upper-triangular block exponential matrix, and exact polynomial-in-time solution when
  $F_0 = 0$ and $F_1 = 0$.
- `pdeCarlemanBoundedSol`, `pdeCarlemanBoundedSol_hasDerivAt`, `pdeCarlemanBoundedSol_unique`,
  `pdeCarlemanBoundedSol_eq_opIntegral`: variation-of-constants solution on Banach spaces.

## Source correspondence

- Truncation of the infinite tridiagonal PDE Carleman system, block matrix $\mathcal{A}_N$,
  forcing $b_N$, and analytical solution formula: Section 3.2 (`sec:truncation_pde`,
  eqs. (18)–(21)) of `arxiv.tex`.
- Nilpotent upper-triangular block exponential formula when $F_0 = 0, F_1 = 0$: Section 4.1
  (eqs. (27)–(28)) of `arxiv.tex`.

## Formalization Notes

- In `sec:truncation_pde` of `arXiv:2412.00014v1`, the truncated state $\mathbf{z}(\mathbfcal{X}_N)$
  is typed with spatial domain $\mathbb{R}^{m \cdot n}$ instead of $\mathbb{R}^{m \cdot N}$ (for
  $N$ copies of the $m$-dimensional coordinate vector); `PdeCarlemanState` indexes each block $m$
  by `Fin (m.1 + 1) → X` ($m + 1$ copies up to $N$).
-/

@[expose] public section

namespace Papers.arxiv_2412_00014

open scoped BigOperators Nat

/-! ### Truncated PDE Carleman System and Residual -/

/-- State space of the `N`-level truncated PDE Carleman system, storing blocks
$\mathbf{z}_1, \dots, \mathbf{z}_N$ where block `m : Fin N` (representing order `m.1 + 1`) is a
function `(Fin (m.1 + 1) → X) → (Fin (m.1 + 1) → Fin n) → ℝ`. -/
abbrev PdeCarlemanState (X : Type*) (n N : ℕ) :=
  ∀ m : Fin N, (Fin (m.1 + 1) → X) → (Fin (m.1 + 1) → Fin n) → ℝ

/-- Block-wise evaluation of the truncated PDE Carleman operator at block index `k < N`. -/
protected noncomputable def pdeCarlemanBlock {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₀ : X → Fin n → ℝ)
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ)))
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (z : PdeCarlemanState X n N) :
    ∀ k : ℕ, k < N → (Fin (k + 1) → X) → (Fin (k + 1) → Fin n) → ℝ
  | 0, hk =>
      pdeDiagOp F₁ 0 (z ⟨0, hk⟩) +
        if h1 : 1 < N then pdeSuperOp F₂ 0 (z ⟨1, h1⟩) else 0
  | r + 1, hk =>
      pdeSubOp F₀ (r + 1) (z ⟨r, Nat.lt_of_succ_lt hk⟩) +
        pdeDiagOp F₁ (r + 1) (z ⟨r + 1, hk⟩) +
        if h2 : r + 2 < N then pdeSuperOp F₂ (r + 1) (z ⟨r + 2, h2⟩) else 0

/-- Additivity of the block-wise truncated PDE Carleman operator. -/
protected theorem pdeCarlemanBlock_add {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₀ : X → Fin n → ℝ)
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ)))
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (z₁ z₂ : PdeCarlemanState X n N) :
    ∀ (k : ℕ) (hk : k < N),
      Papers.arxiv_2412_00014.pdeCarlemanBlock F₀ F₁ F₂ N (z₁ + z₂) k hk =
        Papers.arxiv_2412_00014.pdeCarlemanBlock F₀ F₁ F₂ N z₁ k hk +
          Papers.arxiv_2412_00014.pdeCarlemanBlock F₀ F₁ F₂ N z₂ k hk
  | 0, hk => by
      simp only [Papers.arxiv_2412_00014.pdeCarlemanBlock, Pi.add_apply,
        pdeDiagOp_add, pdeSuperOp_add]
      split_ifs <;> abel
  | r + 1, hk => by
      simp only [Papers.arxiv_2412_00014.pdeCarlemanBlock, Pi.add_apply,
        pdeSubOp_add, pdeDiagOp_add, pdeSuperOp_add]
      split_ifs <;> abel

/-- Homogeneity of the block-wise truncated PDE Carleman operator. -/
protected theorem pdeCarlemanBlock_smul {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₀ : X → Fin n → ℝ)
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ)))
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (c : ℝ) (z : PdeCarlemanState X n N) :
    ∀ (k : ℕ) (hk : k < N),
      Papers.arxiv_2412_00014.pdeCarlemanBlock F₀ F₁ F₂ N (c • z) k hk =
        c • Papers.arxiv_2412_00014.pdeCarlemanBlock F₀ F₁ F₂ N z k hk
  | 0, hk => by
      simp only [Papers.arxiv_2412_00014.pdeCarlemanBlock, Pi.smul_apply,
        pdeDiagOp_smul, pdeSuperOp_smul, smul_add]
      split_ifs <;> simp
  | r + 1, hk => by
      simp only [Papers.arxiv_2412_00014.pdeCarlemanBlock, Pi.smul_apply,
        pdeSubOp_smul, pdeDiagOp_smul, pdeSuperOp_smul, smul_add]
      split_ifs <;> simp

/-- Truncated PDE Carleman block-tridiagonal linear operator $\mathcal{A}_N(\mathbfcal{X}_N)$
acting on `PdeCarlemanState X n N`. -/
noncomputable def pdeCarlemanOp {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₀ : X → Fin n → ℝ)
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ)))
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) : Module.End ℝ (PdeCarlemanState X n N) where
  toFun z m := Papers.arxiv_2412_00014.pdeCarlemanBlock F₀ F₁ F₂ N z m.1 m.2
  map_add' z₁ z₂ := funext fun m ↦
    Papers.arxiv_2412_00014.pdeCarlemanBlock_add F₀ F₁ F₂ N z₁ z₂ m.1 m.2
  map_smul' c z := funext fun m ↦
    Papers.arxiv_2412_00014.pdeCarlemanBlock_smul F₀ F₁ F₂ N c z m.1 m.2

/-- Block-wise forcing term of the truncated PDE Carleman system at block index `k`. -/
protected def pdeCarlemanForceBlock {X : Type*} {n : ℕ} (F₀ : X → Fin n → ℝ) :
    ∀ k : ℕ, (Fin (k + 1) → X) → (Fin (k + 1) → Fin n) → ℝ
  | 0 => fun χ α ↦ F₀ (χ 0) (α 0)
  | _ + 1 => 0

/-- Inhomogeneous forcing state $b_N(\mathbfcal{X}_1) = [F_0(\mathbf{x}_1)^\mathsf{T}, 0, \dots,
0]^\mathsf{T}$ of the truncated PDE Carleman system. -/
def pdeCarlemanForce {X : Type*} {n : ℕ} (F₀ : X → Fin n → ℝ) (N : ℕ) :
    PdeCarlemanState X n N :=
  fun m ↦ Papers.arxiv_2412_00014.pdeCarlemanForceBlock F₀ m.1

/-- Truncated initial state $\mathbf{z}_0(\mathbfcal{X}_N) = [\mathbf{u}_0(\mathbf{x}_1), \dots,
\mathbf{u}_0(\mathbf{x}_1) \otimes \dots \otimes \mathbf{u}_0(\mathbf{x}_N)]$ formed from the
first `N` continuous Kronecker powers of `u₀`. -/
def pdeCarlemanInit {X : Type*} {n : ℕ} (u₀ : X → Fin n → ℝ) (N : ℕ) :
    PdeCarlemanState X n N :=
  fun m ↦ contKroneckerPower n u₀ (m.1 + 1)

/-- Embed a level-`N + 1` function into the terminal block of `PdeCarlemanState X n (N + 1)`, with
zeros in all lower blocks. -/
def pdeCarlemanLastBlock {X : Type*} {n : ℕ} (N : ℕ)
    (w : (Fin (N + 1) → X) → (Fin (N + 1) → Fin n) → ℝ) : PdeCarlemanState X n (N + 1) :=
  fun m χ α ↦ if hm : m.1 = N then w (χ ∘ Fin.cast (by rw [hm])) (α ∘ Fin.cast (by rw [hm]))
    else 0

@[simp]
theorem pdeCarlemanInit_apply {X : Type*} {n : ℕ} (u₀ : X → Fin n → ℝ) (N : ℕ) (m : Fin N) :
    pdeCarlemanInit u₀ N m = contKroneckerPower n u₀ (m.1 + 1) := rfl

@[simp]
theorem pdeCarlemanForce_zero_coeff {X : Type*} {n : ℕ} (N : ℕ) :
    pdeCarlemanForce (0 : X → Fin n → ℝ) N = 0 := by
  ext m χ α
  rcases m with ⟨_ | r, hm⟩ <;>
    simp [pdeCarlemanForce, Papers.arxiv_2412_00014.pdeCarlemanForceBlock]

@[simp]
theorem pdeCarlemanLastBlock_of_lt {X : Type*} {n : ℕ} (N : ℕ)
    (w : (Fin (N + 1) → X) → (Fin (N + 1) → Fin n) → ℝ) (m : Fin (N + 1)) (hm : m.1 < N) :
    pdeCarlemanLastBlock N w m = 0 := by
  ext χ α; simp [pdeCarlemanLastBlock, Nat.ne_of_lt hm]

@[simp]
theorem pdeCarlemanLastBlock_last {X : Type*} {n : ℕ} (N : ℕ)
    (w : (Fin (N + 1) → X) → (Fin (N + 1) → Fin n) → ℝ) :
    pdeCarlemanLastBlock N w (Fin.last N) = w := by
  ext χ α; simp [pdeCarlemanLastBlock]

/-- Explicit block-wise evaluation of $\mathcal{A}_N(\mathbfcal{X}_N)\mathbf{z} +
b_N(\mathbfcal{X}_1)$ matching all cases of the truncated PDE Carleman system (`N = 1` at `m = 0`,
`N ≥ 2` at `m = 0`, interior blocks `0 < m < N - 1`, and top block `m = N - 1` for `N ≥ 2`). -/
theorem pdeCarlemanOp_apply_add_force {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₀ : X → Fin n → ℝ)
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ)))
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (z : PdeCarlemanState X n N) :
    (∀ (hN : N = 1) (χ : Fin 1 → X) (α : Fin 1 → Fin n),
      (pdeCarlemanOp F₀ F₁ F₂ N z + pdeCarlemanForce F₀ N) ⟨0, by omega⟩ χ α =
        F₀ (χ 0) (α 0) + pdeDiagOp F₁ 0 (z ⟨0, by omega⟩) χ α) ∧
    (∀ (hN : 2 ≤ N) (χ : Fin 1 → X) (α : Fin 1 → Fin n),
      (pdeCarlemanOp F₀ F₁ F₂ N z + pdeCarlemanForce F₀ N) ⟨0, by omega⟩ χ α =
        F₀ (χ 0) (α 0) + pdeDiagOp F₁ 0 (z ⟨0, by omega⟩) χ α +
          pdeSuperOp F₂ 0 (z ⟨1, by omega⟩) χ α) ∧
    (∀ (r : ℕ) (hr : r + 2 < N)
      (χ : Fin (r + 2) → X) (α : Fin (r + 2) → Fin n),
      (pdeCarlemanOp F₀ F₁ F₂ N z + pdeCarlemanForce F₀ N) ⟨r + 1, by omega⟩ χ α =
        pdeSubOp F₀ (r + 1) (z ⟨r, by omega⟩) χ α +
          pdeDiagOp F₁ (r + 1) (z ⟨r + 1, by omega⟩) χ α +
          pdeSuperOp F₂ (r + 1) (z ⟨r + 2, hr⟩) χ α) ∧
    (∀ (_hN : 2 ≤ N) (r : ℕ) (hr : r + 2 = N)
      (χ : Fin (r + 2) → X) (α : Fin (r + 2) → Fin n),
      (pdeCarlemanOp F₀ F₁ F₂ N z + pdeCarlemanForce F₀ N) ⟨r + 1, by omega⟩ χ α =
        pdeSubOp F₀ (r + 1) (z ⟨r, by omega⟩) χ α +
          pdeDiagOp F₁ (r + 1) (z ⟨r + 1, by omega⟩) χ α) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hN χ α
    subst hN
    simp [pdeCarlemanOp, Papers.arxiv_2412_00014.pdeCarlemanBlock,
      pdeCarlemanForce, Papers.arxiv_2412_00014.pdeCarlemanForceBlock, add_comm]
  · intro hN χ α
    have h1 : 1 < N := by omega
    simp [pdeCarlemanOp, Papers.arxiv_2412_00014.pdeCarlemanBlock,
      pdeCarlemanForce, Papers.arxiv_2412_00014.pdeCarlemanForceBlock, h1]
    ring
  · intro r hr χ α
    simp [pdeCarlemanOp, Papers.arxiv_2412_00014.pdeCarlemanBlock,
      pdeCarlemanForce, Papers.arxiv_2412_00014.pdeCarlemanForceBlock, hr]
  · intro _hN r hr χ α
    have h2 : ¬ (r + 2 < N) := by omega
    simp [pdeCarlemanOp, Papers.arxiv_2412_00014.pdeCarlemanBlock,
      pdeCarlemanForce, Papers.arxiv_2412_00014.pdeCarlemanForceBlock, h2]

private theorem pdeSubOp_level_one {X : Type*} (n : ℕ) (F₀ : X → Fin n → ℝ)
    (u : X → Fin n → ℝ) (χ : Fin 1 → X) (α : Fin 1 → Fin n) :
    pdeSubOp F₀ 0 (contKroneckerPower n u 0) χ α = F₀ (χ 0) (α 0) := by
  rw [pdeSubOp_contKroneckerPower]; simp

/-- Truncation residual theorem for the PDE Carleman system: at truncation order `N + 1 ≥ 1`,
for any solution `u` of the quadratic PDE at time `t`, the exact truncated continuous Kronecker
state `fun s ↦ pdeCarlemanInit (fun x ↦ u x s) (N + 1)` has time derivative matching
$\mathcal{A}_{N+1} \mathbf{z}_{\mathrm{exact}}(t) + b_{N+1}$ in all blocks $m < N$, plus the
unclosed superdiagonal coupling $A_{N+2}^{N+1} \mathbf{y}_{N+2}$ in block $N$. -/
theorem pde_carleman_truncation_residual {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    (hV₂ : ∀ f ∈ V₁, ∀ g ∈ V₁, (fun p : X × X ↦ f p.1 * g p.2) ∈ V₂)
    (F₀ : X → Fin n → ℝ)
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ)))
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (u : X → ℝ → Fin n → ℝ) (ut : X → Fin n → ℝ) (t : ℝ)
    (hu_mem : ∀ a, (fun x ↦ u x t a) ∈ V₁)
    (hu_deriv : ∀ x a, HasDerivAt (fun s ↦ u x s a) (ut x a) t)
    (hpde : ∀ x a,
      ut x a = F₀ x a +
        ∑ b : Fin n, F₁ a b ⟨fun y ↦ u y t b, hu_mem b⟩ x +
        ∑ b : Fin n, ∑ c : Fin n,
          F₂ a (b, c) ⟨fun p : X × X ↦ u p.1 t b * u p.2 t c,
            hV₂ _ (hu_mem b) _ (hu_mem c)⟩ x)
    (N : ℕ) (m : Fin (N + 1))
    (χ : Fin (m.1 + 1) → X) (α : Fin (m.1 + 1) → Fin n) :
    HasDerivAt (fun s ↦ pdeCarlemanInit (fun x ↦ u x s) (N + 1) m χ α)
      ((pdeCarlemanOp F₀ F₁ F₂ (N + 1) (pdeCarlemanInit (fun x ↦ u x t) (N + 1)) +
        pdeCarlemanForce F₀ (N + 1) +
        pdeCarlemanLastBlock N
          (pdeSuperOp F₂ N (contKroneckerPower n (fun x ↦ u x t) (N + 2)))) m χ α) t := by
  have hinf := pde_carleman_infinite_system hV₂ F₀ F₁ F₂ u ut t hu_mem hu_deriv hpde m.1 χ α
  have hfun : (fun s ↦ pdeCarlemanInit (fun x ↦ u x s) (N + 1) m χ α) =
      fun s ↦ contKroneckerPowerT n u (m.1 + 1) χ s α := rfl
  rw [hfun]
  convert hinf using 1
  simp only [Pi.add_apply]
  have hblock := pdeCarlemanOp_apply_add_force F₀ F₁ F₂ (N + 1)
    (pdeCarlemanInit (fun x ↦ u x t) (N + 1))
  rcases m with ⟨k, hk⟩
  cases k with
  | zero =>
    cases N with
    | zero =>
      have h0 := hblock.1 rfl χ α
      have hlast : pdeCarlemanLastBlock 0
          (pdeSuperOp F₂ 0 (contKroneckerPower n (fun x ↦ u x t) 2)) ⟨0, hk⟩ χ α =
          pdeSuperOp F₂ 0 (contKroneckerPower n (fun x ↦ u x t) 2) χ α := by
        change pdeCarlemanLastBlock 0 _ (Fin.last 0) χ α = _
        rw [pdeCarlemanLastBlock_last]
      simp only [Pi.add_apply] at h0
      rw [h0, hlast, pdeSubOp_level_one]
      simp only [pdeCarlemanInit_apply]
    | succ N' =>
      have hN2 : 2 ≤ N' + 2 := by omega
      have h0 := hblock.2.1 hN2 χ α
      have hlast : pdeCarlemanLastBlock (N' + 1)
          (pdeSuperOp F₂ (N' + 1) (contKroneckerPower n (fun x ↦ u x t) (N' + 3)))
          ⟨0, hk⟩ χ α = 0 := by
        rw [pdeCarlemanLastBlock_of_lt (N' + 1) _ ⟨0, hk⟩ (Nat.zero_lt_succ N')]
        rfl
      simp only [Pi.add_apply] at h0
      rw [h0, hlast, add_zero, pdeSubOp_level_one]
      simp only [pdeCarlemanInit_apply]
  | succ r =>
    by_cases hr : r + 2 < N + 1
    · have hi := hblock.2.2.1 r hr χ α
      have hlt : (⟨r + 1, hk⟩ : Fin (N + 1)).1 < N := Nat.lt_of_succ_lt_succ hr
      have hlast : pdeCarlemanLastBlock N
          (pdeSuperOp F₂ N (contKroneckerPower n (fun x ↦ u x t) (N + 2)))
          ⟨r + 1, hk⟩ χ α = 0 := by
        rw [pdeCarlemanLastBlock_of_lt N _ ⟨r + 1, hk⟩ hlt]; rfl
      simp only [Pi.add_apply] at hi
      rw [hi, hlast, add_zero]
      simp only [pdeCarlemanInit_apply]
    · have hN2 : 2 ≤ N + 1 := by omega
      have heq : r + 2 = N + 1 := by omega
      have hNeq : r + 1 = N := by omega
      have hi := hblock.2.2.2 hN2 r heq χ α
      subst hNeq
      have hlast : pdeCarlemanLastBlock (r + 1)
          (pdeSuperOp F₂ (r + 1) (contKroneckerPower n (fun x ↦ u x t) (r + 3)))
          ⟨r + 1, hk⟩ χ α =
          pdeSuperOp F₂ (r + 1) (contKroneckerPower n (fun x ↦ u x t) (r + 3)) χ α := by
        change pdeCarlemanLastBlock (r + 1) _ (Fin.last (r + 1)) χ α = _
        rw [pdeCarlemanLastBlock_last]
      simp only [Pi.add_apply] at hi
      rw [hi, hlast]
      simp only [pdeCarlemanInit_apply]

/-! ### Nilpotency and Explicit Block Exponential for $F_0 = 0, F_1 = 0$ -/

/-- `d`-fold composition of superdiagonal operators $A_{r+1}^r \cdots A_{r+d}^{r+d-1}$ mapping
level `r + d + 1` down to level `r + 1`. -/
noncomputable def iteratedSuperOp {X : Type*} {n : ℕ} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ))) :
    ∀ (r d : ℕ),
      ((Fin (r + d + 1) → X) → (Fin (r + d + 1) → Fin n) → ℝ) →
      ((Fin (r + 1) → X) → (Fin (r + 1) → Fin n) → ℝ)
  | _, 0, Φ => Φ
  | r, d + 1, Φ => iteratedSuperOp F₂ r d (pdeSuperOp F₂ (r + d) Φ)

private theorem iteratedSuperOp_zero {X : Type*} {n : ℕ} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ))) (r : ℕ) :
    ∀ d : ℕ,
      iteratedSuperOp F₂ r d (0 : (Fin (r + d + 1) → X) → (Fin (r + d + 1) → Fin n) → ℝ) = 0
  | 0 => rfl
  | d + 1 => by
      simp [iteratedSuperOp, iteratedSuperOp_zero F₂ r d]

private theorem pdeCarlemanOp_apply_of_eq_zero {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    {F₀ : X → Fin n → ℝ}
    {F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (h₀ : F₀ = 0) (h₁ : F₁ = 0)
    (z : PdeCarlemanState X n N) (i : Fin N) :
    (pdeCarlemanOp F₀ F₁ F₂ N z) i =
      if hi : i.1 + 1 < N then pdeSuperOp F₂ i.1 (z ⟨i.1 + 1, hi⟩) else 0 := by
  subst h₀ h₁
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
      ext χ α
      simp [pdeCarlemanOp, Papers.arxiv_2412_00014.pdeCarlemanBlock]
  | succ r =>
      ext χ α
      simp [pdeCarlemanOp, Papers.arxiv_2412_00014.pdeCarlemanBlock]

private theorem pdeCarlemanOp_pow_apply_of_eq_zero {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    {F₀ : X → Fin n → ℝ}
    {F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (h₀ : F₀ = 0) (h₁ : F₁ = 0) :
    ∀ (k : ℕ) (z : PdeCarlemanState X n N) (i : Fin N),
      ((pdeCarlemanOp F₀ F₁ F₂ N ^ k) z) i =
        if hik : i.1 + k < N then
          iteratedSuperOp F₂ i.1 k (z ⟨i.1 + k, hik⟩)
        else 0
  | 0, z, i => by
      simp [i.isLt, iteratedSuperOp]
  | k + 1, z, i => by
      rw [pow_succ]
      change (pdeCarlemanOp F₀ F₁ F₂ N ^ k) ((pdeCarlemanOp F₀ F₁ F₂ N) z) i = _
      rw [pdeCarlemanOp_pow_apply_of_eq_zero F₂ N h₀ h₁ k (pdeCarlemanOp F₀ F₁ F₂ N z) i]
      split_ifs with hik hik1 hik1
      · rw [pdeCarlemanOp_apply_of_eq_zero F₂ N h₀ h₁ z ⟨i.1 + k, hik⟩]
        have hik' : (⟨i.1 + k, hik⟩ : Fin N).1 + 1 < N := by simpa [Nat.add_assoc] using hik1
        simp only [hik', ↓reduceDIte]
        rfl
      · rw [pdeCarlemanOp_apply_of_eq_zero F₂ N h₀ h₁ z ⟨i.1 + k, hik⟩]
        have hik' : ¬ ((⟨i.1 + k, hik⟩ : Fin N).1 + 1 < N) := by
          simpa [Nat.add_assoc] using hik1
        simp only [hik', ↓reduceDIte, iteratedSuperOp_zero]
      · omega
      · rfl

/-- When `F₀ = 0` and `F₁ = 0`, the `N`-th power of `pdeCarlemanOp F₀ F₁ F₂ N` vanishes. -/
theorem pdeCarlemanOp_pow_eq_zero_of_eq_zero {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    {F₀ : X → Fin n → ℝ}
    {F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (h₀ : F₀ = 0) (h₁ : F₁ = 0) :
    pdeCarlemanOp F₀ F₁ F₂ N ^ N = 0 := by
  refine LinearMap.ext fun z ↦ funext fun i ↦ ?_
  rw [pdeCarlemanOp_pow_apply_of_eq_zero F₂ N h₀ h₁ N z i]
  have hiN : ¬ (i.1 + N < N) := by omega
  simp only [hiN, ↓reduceDIte]
  rfl

/-- Nilpotency of the truncated PDE Carleman operator when `F₀ = 0` and `F₁ = 0`. -/
theorem pdeCarlemanOp_nilpotent_of_eq_zero {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    {F₀ : X → Fin n → ℝ}
    {F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (h₀ : F₀ = 0) (h₁ : F₁ = 0) :
    IsNilpotent (pdeCarlemanOp F₀ F₁ F₂ N) :=
  ⟨N, pdeCarlemanOp_pow_eq_zero_of_eq_zero F₂ N h₀ h₁⟩

/-- State in `PdeCarlemanState X n N` supported solely on block `j : Fin N` with value `v`. -/
def pdeSingleBlockState {X : Type*} {n N : ℕ} (j : Fin N)
    (v : (Fin (j.1 + 1) → X) → (Fin (j.1 + 1) → Fin n) → ℝ) :
    PdeCarlemanState X n N :=
  fun m ↦ if h : m = j then h ▸ v else 0

@[simp]
theorem pdeSingleBlockState_self {X : Type*} {n N : ℕ} (j : Fin N)
    (v : (Fin (j.1 + 1) → X) → (Fin (j.1 + 1) → Fin n) → ℝ) :
    pdeSingleBlockState j v j = v := by
  simp [pdeSingleBlockState]

@[simp]
theorem pdeSingleBlockState_of_ne {X : Type*} {n N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (v : (Fin (j.1 + 1) → X) → (Fin (j.1 + 1) → Fin n) → ℝ) :
    pdeSingleBlockState j v i = 0 := by
  simp [pdeSingleBlockState, hij]

private theorem smul_pdeCarlemanOp_pow_eq_zero {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    {F₀ : X → Fin n → ℝ}
    {F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (h₀ : F₀ = 0) (h₁ : F₁ = 0) (t : ℝ) :
    (t • pdeCarlemanOp F₀ F₁ F₂ N) ^ N = 0 := by
  rw [smul_pow, pdeCarlemanOp_pow_eq_zero_of_eq_zero F₂ N h₀ h₁, smul_zero]

private theorem iteratedSuperOp_zero_cast {X : Type*} {n : ℕ} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ))) (r d : ℕ) (hd : d = 0)
    (h : r + 1 = r + d + 1)
    (Φ : (Fin (r + 1) → X) → (Fin (r + 1) → Fin n) → ℝ) :
    iteratedSuperOp F₂ r d (fun χ α ↦ Φ (χ ∘ Fin.cast h) (α ∘ Fin.cast h)) = Φ := by
  subst hd
  rfl

private theorem pdeCarlemanOp_pow_singleBlock {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    {F₀ : X → Fin n → ℝ}
    {F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (h₀ : F₀ = 0) (h₁ : F₁ = 0)
    (z : PdeCarlemanState X n N) (i j : Fin N) (k : ℕ) :
    ((pdeCarlemanOp F₀ F₁ F₂ N ^ k) (pdeSingleBlockState j (z j))) i =
      if hjk : i.1 + k = j.1 then
        iteratedSuperOp F₂ i.1 k
          (fun χ α ↦ z j (χ ∘ Fin.cast (show j.1 + 1 = i.1 + k + 1 by omega))
            (α ∘ Fin.cast (show j.1 + 1 = i.1 + k + 1 by omega)))
      else 0 := by
  rw [pdeCarlemanOp_pow_apply_of_eq_zero F₂ N h₀ h₁ k (pdeSingleBlockState j (z j)) i]
  split_ifs with hik hjk hjk
  · have hidx : (⟨i.1 + k, hik⟩ : Fin N) = j := Fin.ext hjk
    subst hidx
    simp
  · have hne : (⟨i.1 + k, hik⟩ : Fin N) ≠ j := fun h ↦ hjk (congrArg Fin.val h)
    rw [pdeSingleBlockState_of_ne hne, iteratedSuperOp_zero]
  · omega
  · rfl

/-- Explicit upper-triangular block exponential formula when `F₀ = 0` and `F₁ = 0`: for any
`t : ℝ` and block indices `i j : Fin N`, the `(i, j)` block of $\exp(\mathcal{A}_N t)$ acting
on `z` vanishes for `j < i`, equals `z i` for `j = i`, and equals
$\frac{t^{j-i}}{(j-i)!} A_{i+1}^i \cdots A_j^{j-1} \mathbf{z}_j$ for `i < j`. -/
theorem pdeCarlemanNilpotentExp_apply_block {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    {F₀ : X → Fin n → ℝ}
    {F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (h₀ : F₀ = 0) (h₁ : F₁ = 0) (t : ℝ)
    (z : PdeCarlemanState X n N) (i j : Fin N) :
    (IsNilpotent.exp (t • pdeCarlemanOp F₀ F₁ F₂ N)
      (pdeSingleBlockState j (z j))) i =
      if hlt : j.1 < i.1 then 0
      else if _heq : j.1 = i.1 then z i
      else (t ^ (j.1 - i.1) / ((j.1 - i.1).factorial : ℝ)) •
        iteratedSuperOp F₂ i.1 (j.1 - i.1)
          (fun χ α ↦ z j (χ ∘ Fin.cast (show j.1 + 1 = i.1 + (j.1 - i.1) + 1 by omega))
            (α ∘ Fin.cast (show j.1 + 1 = i.1 + (j.1 - i.1) + 1 by omega))) := by
  rw [IsNilpotent.exp_eq_sum (smul_pdeCarlemanOp_pow_eq_zero F₂ N h₀ h₁ t)]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_pow]
  by_cases hlt : j.1 < i.1
  · simp only [hlt, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [pdeCarlemanOp_pow_singleBlock F₂ N h₀ h₁ z i j k]
    have hne : ¬ (i.1 + k = j.1) := by omega
    simp [hne]
  · simp only [hlt, ↓reduceDIte]
    have hij_le : i.1 ≤ j.1 := Nat.le_of_not_lt hlt
    have hd_mem : j.1 - i.1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (j.1 - i.1)]
    · rw [pdeCarlemanOp_pow_singleBlock F₂ N h₀ h₁ z i j (j.1 - i.1)]
      have hjk : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij_le
      simp only [hjk, ↓reduceDIte]
      by_cases heq : j.1 = i.1
      · simp only [heq, ↓reduceDIte]
        have hji : j = i := Fin.ext heq
        subst hji
        rw [iteratedSuperOp_zero_cast F₂ j.1 (j.1 - j.1) (Nat.sub_self j.1) _ (z j)]
        simp
      · simp only [heq, ↓reduceDIte]
        ext χ α
        simp [Rat.smul_def]
        ring
    · intro k _ _
      rw [pdeCarlemanOp_pow_singleBlock F₂ N h₀ h₁ z i j k]
      have hjk : ¬ (i.1 + k = j.1) := by omega
      simp [hjk]
    · intro habs
      exact False.elim (habs hd_mem)

/-- Full row expansion of `IsNilpotent.exp (t • pdeCarlemanOp F₀ F₁ F₂ N) z` at block `i`
when `F₀ = 0` and `F₁ = 0`. -/
theorem pdeCarlemanNilpotentExp_apply {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    {F₀ : X → Fin n → ℝ}
    {F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (h₀ : F₀ = 0) (h₁ : F₁ = 0) (t : ℝ)
    (z : PdeCarlemanState X n N) (i : Fin N) :
    (IsNilpotent.exp (t • pdeCarlemanOp F₀ F₁ F₂ N) z) i =
      ∑ j : Fin N,
        if hlt : j.1 < i.1 then 0
        else if _heq : j.1 = i.1 then z i
        else (t ^ (j.1 - i.1) / ((j.1 - i.1).factorial : ℝ)) •
          iteratedSuperOp F₂ i.1 (j.1 - i.1)
            (fun χ α ↦ z j (χ ∘ Fin.cast (show j.1 + 1 = i.1 + (j.1 - i.1) + 1 by omega))
              (α ∘ Fin.cast (show j.1 + 1 = i.1 + (j.1 - i.1) + 1 by omega))) := by
  have hz_sum : z = ∑ j : Fin N, pdeSingleBlockState j (z j) := by
    ext m χ α
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single m]
    · rw [pdeSingleBlockState_self]
    · intro j _ hjm
      rw [pdeSingleBlockState_of_ne (Ne.symm hjm)]
      rfl
    · intro hm
      exact False.elim (hm (Finset.mem_univ m))
  conv_lhs => rw [hz_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact pdeCarlemanNilpotentExp_apply_block F₂ N h₀ h₁ t z i j

/-- Time derivative of the nilpotent exponential trajectory
$\mathbf{z}(t) = \exp(\mathcal{A}_N t)\mathbf{z}_0$ when `F₀ = 0` and `F₁ = 0`. -/
theorem pdeCarlemanNilpotentSol_hasDerivAt {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    {F₀ : X → Fin n → ℝ}
    {F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (N : ℕ) (h₀ : F₀ = 0) (h₁ : F₁ = 0)
    (z₀ : PdeCarlemanState X n N) (t : ℝ) (m : Fin N)
    (χ : Fin (m.1 + 1) → X) (α : Fin (m.1 + 1) → Fin n) :
    HasDerivAt
      (fun s : ℝ ↦ (IsNilpotent.exp (s • pdeCarlemanOp F₀ F₁ F₂ N) z₀) m χ α)
      ((pdeCarlemanOp F₀ F₁ F₂ N
        (IsNilpotent.exp (t • pdeCarlemanOp F₀ F₁ F₂ N) z₀)) m χ α) t := by
  set 𝒜 := pdeCarlemanOp F₀ F₁ F₂ N
  have hpow : 𝒜 ^ N = 0 := pdeCarlemanOp_pow_eq_zero_of_eq_zero F₂ N h₀ h₁
  have hN_pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le m.1) m.isLt
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN_pos)
  have hexp_eval : ∀ s : ℝ,
      (IsNilpotent.exp (s • 𝒜) z₀) m χ α =
        ∑ k ∈ Finset.range (K + 1),
          (s ^ k / (k.factorial : ℝ)) * (((𝒜 ^ k) z₀) m χ α) := by
    intro s
    have hspow : (s • 𝒜) ^ (K + 1) = 0 := by
      rw [smul_pow, hpow, smul_zero]
    rw [IsNilpotent.exp_eq_sum hspow]
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_pow, Rat.smul_def, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hderiv_sum :
      HasDerivAt
        (fun s : ℝ ↦
          ∑ k ∈ Finset.range (K + 1),
            (s ^ k / (k.factorial : ℝ)) * (((𝒜 ^ k) z₀) m χ α))
        (∑ k ∈ Finset.range K,
          (t ^ k / (k.factorial : ℝ)) * (((𝒜 ^ (k + 1)) z₀) m χ α)) t := by
    have hfun :
        (fun s : ℝ ↦
          ∑ k ∈ Finset.range (K + 1),
            (s ^ k / (k.factorial : ℝ)) * (((𝒜 ^ k) z₀) m χ α)) =
          (fun s : ℝ ↦
            (((𝒜 ^ 0) z₀) m χ α) +
              ∑ k ∈ Finset.range K,
                (s ^ (k + 1) / ((k + 1).factorial : ℝ)) *
                  (((𝒜 ^ (k + 1)) z₀) m χ α)) := by
      ext s
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hfun]
    have hterm : ∀ k ∈ Finset.range K,
        HasDerivAt
          (fun s : ℝ ↦
            (s ^ (k + 1) / ((k + 1).factorial : ℝ)) * (((𝒜 ^ (k + 1)) z₀) m χ α))
          ((t ^ k / (k.factorial : ℝ)) * (((𝒜 ^ (k + 1)) z₀) m χ α)) t := by
      intro k _
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hpow_d := (_root_.hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)
      simp only [Nat.add_sub_cancel] at hpow_d
      have hcoeff :
          (((k + 1 : ℕ) : ℝ) * t ^ k) / ((k + 1).factorial : ℝ) =
            t ^ k / (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp
      rw [hcoeff] at hpow_d
      simpa using hpow_d.mul_const (((𝒜 ^ (k + 1)) z₀) m χ α)
    have hsum :
        HasDerivAt
          (fun s : ℝ ↦
            ∑ k ∈ Finset.range K,
              (s ^ (k + 1) / ((k + 1).factorial : ℝ)) *
                (((𝒜 ^ (k + 1)) z₀) m χ α))
          (∑ k ∈ Finset.range K,
            (t ^ k / (k.factorial : ℝ)) * (((𝒜 ^ (k + 1)) z₀) m χ α)) t := by
      convert HasDerivAt.sum hterm using 1
      ext s
      simp
    simpa using hsum.const_add (((𝒜 ^ 0) z₀) m χ α)
  have hrhs :
      (𝒜 (IsNilpotent.exp (t • 𝒜) z₀)) m χ α =
        ∑ k ∈ Finset.range K,
          (t ^ k / (k.factorial : ℝ)) * (((𝒜 ^ (k + 1)) z₀) m χ α) := by
    have htpow : (t • 𝒜) ^ (K + 1) = 0 := by
      rw [smul_pow, hpow, smul_zero]
    rw [IsNilpotent.exp_eq_sum htpow, Finset.sum_range_succ, LinearMap.add_apply, map_add]
    simp only [Pi.add_apply, smul_pow]
    have hK1 : (𝒜 (((K.factorial : ℚ)⁻¹ • (t ^ K • (𝒜 ^ K))) z₀)) m χ α = 0 := by
      have hsmul : (((K.factorial : ℚ)⁻¹ • (t ^ K • (𝒜 ^ K))) z₀) =
          ((K.factorial : ℝ)⁻¹ * t ^ K) • ((𝒜 ^ K) z₀) := by
        ext p a b
        simp [Rat.smul_def, mul_assoc]
      rw [hsmul, map_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
      have hAK : 𝒜 ((𝒜 ^ K) z₀) = 0 := by
        change (𝒜 * 𝒜 ^ K) z₀ = 0
        rw [← pow_succ', hpow]
        rfl
      rw [hAK]
      simp
    rw [hK1, add_zero, LinearMap.sum_apply, map_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsmul : (((k.factorial : ℚ)⁻¹ • (t ^ k • (𝒜 ^ k))) z₀) =
        ((k.factorial : ℝ)⁻¹ * t ^ k) • ((𝒜 ^ k) z₀) := by
      ext p a b
      simp [Rat.smul_def, mul_assoc]
    rw [hsmul, map_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    have hsucc : 𝒜 ((𝒜 ^ k) z₀) = (𝒜 ^ (k + 1)) z₀ := by
      change (𝒜 * 𝒜 ^ k) z₀ = (𝒜 ^ (k + 1)) z₀
      rw [← pow_succ']
    rw [hsucc]
    ring
  simp_rw [hexp_eval, hrhs]
  exact hderiv_sum

/-! ### Bounded Operator Analytical Solution on Banach Spaces -/

/-- Variation-of-constants solution of the inhomogeneous linear evolution equation
$\frac{\mathrm{d}\mathbf{z}}{\mathrm{d}t} = \mathcal{A}\mathbf{z} + \mathbf{b}$ on a normed
space `W`:
$$\mathbf{z}(t) = \exp(\mathcal{A} t)\mathbf{z}_0
  + \int_0^t \exp(\mathcal{A} s)\mathbf{b}\,\mathrm{d}s.$$ -/
noncomputable def pdeCarlemanBoundedSol {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (𝒜 : W →L[ℝ] W) (b z₀ : W) (t : ℝ) : W :=
  NormedSpace.exp (t • 𝒜) z₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • 𝒜) b

@[simp]
theorem pdeCarlemanBoundedSol_zero {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (𝒜 : W →L[ℝ] W) (b z₀ : W) :
    pdeCarlemanBoundedSol 𝒜 b z₀ 0 = z₀ := by
  simp [pdeCarlemanBoundedSol]

/-- Operator-valued integral form of the Duhamel term:
$\left(\int_0^t \exp(\mathcal{A} s)\,\mathrm{d}s\right)\mathbf{b} =
\int_0^t \exp(\mathcal{A} s)\mathbf{b}\,\mathrm{d}s$. -/
theorem pdeCarlemanBoundedSol_eq_opIntegral {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (𝒜 : W →L[ℝ] W) (b z₀ : W) (t : ℝ) :
    NormedSpace.exp (t • 𝒜) z₀ + (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • 𝒜)) b =
      pdeCarlemanBoundedSol 𝒜 b z₀ t := by
  have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • 𝒜)) :=
    (_root_.differentiable_exp_smul_const ℝ 𝒜).continuous
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 t) b]
  rfl

/-- The variation-of-constants trajectory `pdeCarlemanBoundedSol 𝒜 b z₀` is everywhere
differentiable and solves $\frac{\mathrm{d}\mathbf{z}}{\mathrm{d}t} = \mathcal{A}\mathbf{z} +
\mathbf{b}$. -/
theorem pdeCarlemanBoundedSol_hasDerivAt {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (𝒜 : W →L[ℝ] W) (b z₀ : W) (t : ℝ) :
    HasDerivAt (pdeCarlemanBoundedSol 𝒜 b z₀) (𝒜 (pdeCarlemanBoundedSol 𝒜 b z₀ t) + b) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • 𝒜) z₀)
      (𝒜 (NormedSpace.exp (t • 𝒜) z₀)) t := by
    have h := (_root_.hasDerivAt_exp_smul_const' 𝒜 t).clm_apply (hasDerivAt_const t z₀)
    simpa using h
  have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • 𝒜) b) :=
    (_root_.differentiable_exp_smul_const ℝ 𝒜).continuous.clm_apply continuous_const
  have h2 : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, NormedSpace.exp (s • 𝒜) b)
      (NormedSpace.exp (t • 𝒜) b) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _)
      hcont.continuousAt
  have hftc :
      𝒜 (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • 𝒜) b) =
        NormedSpace.exp (t • 𝒜) b - b := by
    rw [← 𝒜.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 t)]
    have hderiv_s : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • 𝒜) b)
          (𝒜 (NormedSpace.exp (s • 𝒜) b)) s := fun s _ ↦ by
      have h := (_root_.hasDerivAt_exp_smul_const' 𝒜 s).clm_apply (hasDerivAt_const s b)
      simpa using h
    have hint_s : IntervalIntegrable
        (fun s : ℝ ↦ 𝒜 (NormedSpace.exp (s • 𝒜) b)) MeasureTheory.volume 0 t :=
      (𝒜.continuous.comp hcont).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hint_s]
    simp
  have hrhs :
      𝒜 (NormedSpace.exp (t • 𝒜) z₀) + NormedSpace.exp (t • 𝒜) b =
        𝒜 (pdeCarlemanBoundedSol 𝒜 b z₀ t) + b := by
    simp only [pdeCarlemanBoundedSol, map_add, hftc]
    abel
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦
          NormedSpace.exp (s • 𝒜) z₀ + ∫ u in (0 : ℝ)..s, NormedSpace.exp (u • 𝒜) b)
        (𝒜 (NormedSpace.exp (t • 𝒜) z₀) + NormedSpace.exp (t • 𝒜) b) t :=
    h1.add h2
  rw [hrhs] at hsum
  exact hsum

/-- Global uniqueness of solutions to $\frac{\mathrm{d}\mathbf{w}}{\mathrm{d}t} =
\mathcal{A}\mathbf{w} + \mathbf{b}$ with $\mathbf{w}(0) = \mathbf{z}_0$ on a Banach space. -/
theorem pdeCarlemanBoundedSol_unique {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (𝒜 : W →L[ℝ] W) (b z₀ : W)
    (w : ℝ → W) (hw0 : w 0 = z₀) (hw : ∀ t : ℝ, HasDerivAt w (𝒜 (w t) + b) t)
    (t : ℝ) :
    w t = pdeCarlemanBoundedSol 𝒜 b z₀ t := by
  let z := pdeCarlemanBoundedSol 𝒜 b z₀
  let d : ℝ → W := fun s ↦ w s - z s
  have hd0 : d 0 = 0 := by
    simp [d, z, hw0]
  have hd : ∀ s : ℝ, HasDerivAt d (𝒜 (d s)) s := by
    intro s
    have hsub : HasDerivAt (fun u ↦ w u - z u) ((𝒜 (w s) + b) - (𝒜 (z s) + b)) s :=
      (hw s).sub (pdeCarlemanBoundedSol_hasDerivAt 𝒜 b z₀ s)
    have hrhs : (𝒜 (w s) + b) - (𝒜 (z s) + b) = 𝒜 (d s) := by
      simp [d, z, map_sub]
    rw [hrhs] at hsub
    exact hsub
  let g : ℝ → W := fun s ↦ NormedSpace.exp (-s • 𝒜) (d s)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hexp_neg :
        HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • 𝒜))
          (-(NormedSpace.exp (-s • 𝒜) * 𝒜)) s := by
      have h := _root_.hasDerivAt_exp_smul_const (-𝒜) s
      simpa [smul_neg, neg_smul] using h
    have hclm := hexp_neg.clm_apply (hd s)
    have hzero :
        (-(NormedSpace.exp (-s • 𝒜) * 𝒜)) (d s) +
          NormedSpace.exp (-s • 𝒜) (𝒜 (d s)) = 0 :=
      neg_add_cancel _
    rw [hzero] at hclm
    exact hclm
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hgt0 : NormedSpace.exp (-t • 𝒜) (d t) = 0 := by
    simpa [g, hd0] using hg_const
  have hcomm : Commute (t • 𝒜) (-t • 𝒜) :=
    (Commute.refl 𝒜).smul_left t |>.smul_right (-t)
  have hmul : NormedSpace.exp (t • 𝒜) * NormedSpace.exp (-t • 𝒜) = 1 := by
    rw [← @NormedSpace.exp_add_of_commute (W →L[ℝ] W) _
      (NormedAlgebra.restrictScalars ℚ ℝ (W →L[ℝ] W)) _ (t • 𝒜) (-t • 𝒜) hcomm]
    simp
  have hdt : d t = 0 := by
    calc d t = (1 : W →L[ℝ] W) (d t) := rfl
      _ = (NormedSpace.exp (t • 𝒜) * NormedSpace.exp (-t • 𝒜)) (d t) := by rw [hmul]
      _ = NormedSpace.exp (t • 𝒜) (NormedSpace.exp (-t • 𝒜) (d t)) := rfl
      _ = NormedSpace.exp (t • 𝒜) 0 := by rw [hgt0]
      _ = 0 := map_zero _
  exact sub_eq_zero.mp hdt

end Papers.arxiv_2412_00014
