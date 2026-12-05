module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Lo Giudice, Lorenzo Leone, Fedele
   Lizzi, "From classical probability densities to quantum states: quantization of Gaussians for
   arbitrary orderings", arXiv:2411.14043 (v1), https://arxiv.org/abs/2411.14043. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.PositiveTrace
public import PaperLib.Analysis.SymmetricFock.Basic
public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import PaperLib.Analysis.SymmetricFock.NumberOperator
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Fock Basis, Ladder Operators, and Quantum States

This module develops the single-mode bosonic Fock basis `fockKet` and `fockBasis` on
`SymmetricFock.SymFock ℂ`, the position and momentum operators `qHat` and `pHat` with their
canonical commutation relations and second moments, and Fock-diagonal operators `fockDiagOp`
together with the trace-one positive predicate `IsQuantumState`, verified under standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_14043

open Complex Filter MeasureTheory PaperLib
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap lp NNReal Topology

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-! ### 1. Orthonormal Fock Basis -/

/-- The `n`-th normalized Fock basis vector `|n⟩` in `SymmetricFock.SymFock ℂ`. -/
def fockKet (n : ℕ) : SymmetricFock.SymFock ℂ :=
  SymmetricFock.sectorIncl n (SymmetricFock.symPow n (1 : ℂ))

/-- Unfolding lemma for `fockKet`. -/
theorem fockKet_def (n : ℕ) :
    fockKet n = SymmetricFock.sectorIncl n (SymmetricFock.symPow n (1 : ℂ)) := by rfl

/-- The `0`-particle Fock ket equals the Fock vacuum. -/
theorem fockKet_zero : fockKet 0 = SymmetricFock.vacuum := by
  rw [fockKet_def, SymmetricFock.vacuum_def, SymmetricFock.symPow_zero_eq_const (1 : ℂ) 0]

/-- Sector `n` of `fockKet n` is `symPow n 1`. -/
@[simp] theorem fockKet_apply_same (n : ℕ) :
    fockKet n n = SymmetricFock.symPow n (1 : ℂ) :=
  SymmetricFock.sectorIncl_apply_same n _

/-- Off-diagonal sectors of `fockKet n` vanish. -/
theorem fockKet_apply_ne {n m : ℕ} (h : m ≠ n) : fockKet n m = 0 :=
  SymmetricFock.sectorIncl_apply_of_ne h _

/-- Orthonormality inner product of Fock kets. -/
@[simp] theorem inner_fockKet (n m : ℕ) :
    ⟪fockKet n, fockKet m⟫_ℂ = if n = m then 1 else 0 := by
  rw [fockKet_def, SymmetricFock.inner_sectorIncl_left]
  split_ifs with h
  · subst h; rw [fockKet_apply_same, SymmetricFock.inner_symPow]; simp
  · rw [fockKet_apply_ne h, inner_zero_right]

/-- Every Fock ket has unit norm. -/
@[simp] theorem norm_fockKet (n : ℕ) : ‖fockKet n‖ = 1 := by
  rw [fockKet_def, SymmetricFock.norm_sectorIncl, SymmetricFock.norm_symPow, norm_one, one_pow]

/-- The family `fockKet` is orthonormal in `SymmetricFock.SymFock ℂ`. -/
theorem orthonormal_fockKet : Orthonormal ℂ fockKet :=
  orthonormal_iff_ite.mpr fun n m ↦ inner_fockKet n m

/-- Overlap of `fockKet n` with the exponential coherent vector `expVec ξ`. -/
theorem inner_fockKet_expVec (n : ℕ) (ξ : ℂ) :
    ⟪fockKet n, SymmetricFock.expVec ξ⟫_ℂ = ξ ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  rw [fockKet_def, SymmetricFock.inner_sectorIncl_left, SymmetricFock.expVec_apply,
    inner_smul_right, SymmetricFock.inner_symPow]
  simp [div_eq_inv_mul, mul_comm]

/-- Totality of the Fock kets in `SymmetricFock.SymFock ℂ`. -/
theorem eq_zero_of_forall_inner_fockKet_eq_zero {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : ∀ n : ℕ, ⟪fockKet n, Ψ⟫_ℂ = 0) : Ψ = 0 := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [lp.coeFn_zero, Pi.zero_apply]
  refine SymmetricFock.eq_of_inner_symPow_right fun c ↦ ?_
  have h1 : SymmetricFock.symPow n c = (c ^ n) • SymmetricFock.symPow n (1 : ℂ) := by
    simpa only [smul_eq_mul, mul_one] using SymmetricFock.symPow_smul n c (1 : ℂ)
  have h2 : ⟪Ψ n, SymmetricFock.symPow n (1 : ℂ)⟫_ℂ = 0 := by
    have h0 := hΨ n
    rw [fockKet_def, SymmetricFock.inner_sectorIncl_left] at h0
    rw [← inner_conj_symm, h0, map_zero]
  rw [h1, inner_smul_right, h2, mul_zero, inner_zero_left]

/-- Orthonormal Hilbert basis `{|n⟩}_{n : ℕ}` of `SymmetricFock.SymFock ℂ`. -/
def fockBasis : HilbertBasis ℕ ℂ (SymmetricFock.SymFock ℂ) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_fockKet <| by
    rw [Submodule.eq_bot_iff]
    intro Ψ hΨ
    refine eq_zero_of_forall_inner_fockKet_eq_zero fun n ↦ ?_
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ Ψ).mp hΨ (fockKet n)
      (Submodule.subset_span ⟨n, rfl⟩))

/-- Unfolding lemma for `fockBasis`. -/
theorem fockBasis_def :
    fockBasis = HilbertBasis.mkOfOrthogonalEqBot orthonormal_fockKet (by
      rw [Submodule.eq_bot_iff]
      intro Ψ hΨ
      refine eq_zero_of_forall_inner_fockKet_eq_zero fun n ↦ ?_
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ Ψ).mp hΨ (fockKet n)
        (Submodule.subset_span ⟨n, rfl⟩))) := by rfl

/-- Evaluation of `fockBasis` at `n` yields `fockKet n`. -/
@[simp] theorem fockBasis_apply (n : ℕ) : fockBasis n = fockKet n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_fockKet _) n

/-- Coordinate representation in `fockBasis` extracts the overlap with `fockKet n`. -/
@[simp] theorem fockBasis_repr_apply (Ψ : SymmetricFock.SymFock ℂ) (n : ℕ) :
    fockBasis.repr Ψ n = ⟪fockKet n, Ψ⟫_ℂ := by
  rw [HilbertBasis.repr_apply_apply, fockBasis_apply]

/-- Every Fock ket belongs to the domain of the number operator `N`. -/
theorem fockKet_mem_numberOp_domain (n : ℕ) :
    fockKet n ∈ (SymmetricFock.numberOp (H := ℂ)).domain := by
  rw [SymmetricFock.numberOp_def, SymmetricFock.fockWeightOp_domain]
  exact SymmetricFock.sectorIncl_mem_fockWeightDomain _ n _

/-- Every Fock ket belongs to the domain of `N^{1/2}`. -/
theorem fockKet_mem_numberOpSqrt_domain (n : ℕ) :
    fockKet n ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
  SymmetricFock.numberOp_domain_le_numberOpSqrt_domain (fockKet_mem_numberOp_domain n)

/-- Eigenvalue equation `N |n⟩ = n • |n⟩`. -/
theorem numberOp_fockKet (n : ℕ) :
    SymmetricFock.numberOp ⟨fockKet n, fockKet_mem_numberOp_domain n⟩ = (n : ℂ) • fockKet n := by
  simpa [SymmetricFock.numberOp_def, fockKet_def] using
    SymmetricFock.fockWeightOp_sectorIncl (fun k : ℕ ↦ (k : ℂ)) n
      (SymmetricFock.symPow n (1 : ℂ))

/-! ### 2. Ladder, Position/Momentum Operators, and CCR -/

private lemma annihilOp_one_apply (Ψ : (SymmetricFock.annihilOp (1 : ℂ)).domain) (k : ℕ) :
    SymmetricFock.annihilOp (1 : ℂ) Ψ k =
      SymmetricFock.annihilSector k (1 : ℂ) ((Ψ : SymmetricFock.SymFock ℂ) (k + 1)) := by
  have hΨ : (Ψ : SymmetricFock.SymFock ℂ) ∈
      (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
    rw [← SymmetricFock.annihilOp_domain (1 : ℂ)]
    exact Ψ.2
  exact SymmetricFock.annihilOp_apply (1 : ℂ) ⟨Ψ.1, hΨ⟩ k

private lemma createOp_one_apply_zero (Ψ : (SymmetricFock.createOp (1 : ℂ)).domain) :
    SymmetricFock.createOp (1 : ℂ) Ψ 0 = 0 := by
  have hΨ : (Ψ : SymmetricFock.SymFock ℂ) ∈
      (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
    rw [← SymmetricFock.createOp_domain (1 : ℂ)]
    exact Ψ.2
  exact SymmetricFock.createOp_apply_zero (1 : ℂ) ⟨Ψ.1, hΨ⟩

private lemma createOp_one_apply_succ (Ψ : (SymmetricFock.createOp (1 : ℂ)).domain) (m : ℕ) :
    SymmetricFock.createOp (1 : ℂ) Ψ (m + 1) =
      SymmetricFock.createSector m (1 : ℂ) ((Ψ : SymmetricFock.SymFock ℂ) m) := by
  have hΨ : (Ψ : SymmetricFock.SymFock ℂ) ∈
      (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
    rw [← SymmetricFock.createOp_domain (1 : ℂ)]
    exact Ψ.2
  exact SymmetricFock.createOp_apply_succ (1 : ℂ) ⟨Ψ.1, hΨ⟩ m

private lemma fieldOp_one_apply {Ψ : SymmetricFock.SymFock ℂ}
    (h1 : Ψ ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain)
    (h2 : Ψ ∈ (SymmetricFock.createOp (1 : ℂ)).domain)
    (h3 : Ψ ∈ (SymmetricFock.annihilOp (1 : ℂ)).domain) :
    SymmetricFock.fieldOp (1 : ℂ) ⟨Ψ, h1⟩ =
      SymmetricFock.createOp (1 : ℂ) ⟨Ψ, h2⟩ +
        SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, h3⟩ := by
  have hns : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
    rw [← SymmetricFock.fieldOp_domain (1 : ℂ)]
    exact h1
  exact SymmetricFock.fieldOp_apply (1 : ℂ) ⟨Ψ, hns⟩

private lemma antiFieldOp_one_apply {Ψ : SymmetricFock.SymFock ℂ}
    (h1 : Ψ ∈ (SymmetricFock.antiFieldOp (1 : ℂ)).domain)
    (h2 : Ψ ∈ (SymmetricFock.createOp (1 : ℂ)).domain)
    (h3 : Ψ ∈ (SymmetricFock.annihilOp (1 : ℂ)).domain) :
    SymmetricFock.antiFieldOp (1 : ℂ) ⟨Ψ, h1⟩ =
      SymmetricFock.createOp (1 : ℂ) ⟨Ψ, h2⟩ -
        SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, h3⟩ := by
  have hns : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
    rw [← SymmetricFock.antiFieldOp_domain (1 : ℂ)]
    exact h1
  exact SymmetricFock.antiFieldOp_apply (1 : ℂ) ⟨Ψ, hns⟩

private lemma inner_antiFieldOp_one_left
    (Ψ Φ : (SymmetricFock.antiFieldOp (1 : ℂ)).domain) :
    ⟪SymmetricFock.antiFieldOp (1 : ℂ) Ψ, (Φ : SymmetricFock.SymFock ℂ)⟫_ℂ =
      -⟪(Ψ : SymmetricFock.SymFock ℂ), SymmetricFock.antiFieldOp (1 : ℂ) Φ⟫_ℂ := by
  have hΨ : Ψ.1 ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
    rw [← SymmetricFock.antiFieldOp_domain (1 : ℂ)]
    exact Ψ.2
  have hΦ : Φ.1 ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
    rw [← SymmetricFock.antiFieldOp_domain (1 : ℂ)]
    exact Φ.2
  exact SymmetricFock.inner_antiFieldOp_left (1 : ℂ) ⟨Ψ.1, hΨ⟩ ⟨Φ.1, hΦ⟩

/-- Annihilation operator kills the `0`-particle ket. -/
theorem annihilOp_fockKet_zero :
    SymmetricFock.annihilOp (1 : ℂ) ⟨fockKet 0, fockKet_mem_numberOpSqrt_domain 0⟩ = 0 := by
  have h : (⟨fockKet 0, fockKet_mem_numberOpSqrt_domain 0⟩ :
      (SymmetricFock.annihilOp (1 : ℂ)).domain) =
      ⟨SymmetricFock.vacuum, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩ :=
    Subtype.ext fockKet_zero
  rw [h, SymmetricFock.annihilOp_vacuum]

/-- Ladder lowering formula `a |n + 1⟩ = √(n + 1) |n⟩`. -/
theorem annihilOp_fockKet_succ (n : ℕ) :
    SymmetricFock.annihilOp (1 : ℂ)
        ⟨fockKet (n + 1), fockKet_mem_numberOpSqrt_domain (n + 1)⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockKet n := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [annihilOp_one_apply, lp.coeFn_smul, Pi.smul_apply]
  rcases eq_or_ne k n with rfl | hkn
  · simp [fockKet_apply_same, SymmetricFock.annihilSector_symPow]
  · have hk1 : k + 1 ≠ n + 1 := fun h ↦ hkn (Nat.succ.inj h)
    rw [fockKet_apply_ne hk1, fockKet_apply_ne hkn, map_zero, smul_zero]

/-- Ladder raising formula `a† |n⟩ = √(n + 1) |n + 1⟩`. -/
theorem createOp_fockKet (n : ℕ) :
    SymmetricFock.createOp (1 : ℂ) ⟨fockKet n, fockKet_mem_numberOpSqrt_domain n⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockKet (n + 1) := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [lp.coeFn_smul, Pi.smul_apply]
  cases k with
  | zero =>
    rw [createOp_one_apply_zero, fockKet_apply_ne (Nat.zero_ne_add_one n), smul_zero]
  | succ m =>
    rw [createOp_one_apply_succ]
    rcases eq_or_ne m n with rfl | hmn
    · simp [fockKet_apply_same, SymmetricFock.createSector_symPow_self]
    · have hm1 : m + 1 ≠ n + 1 := fun h ↦ hmn (Nat.succ.inj h)
      rw [fockKet_apply_ne hmn, fockKet_apply_ne hm1, map_zero, smul_zero]

/-- Quantum position operator `q̂ = (a + a†) / √2` on `SymFock ℂ`. -/
def qHat : SymmetricFock.SymFock ℂ →ₗ.[ℂ] SymmetricFock.SymFock ℂ :=
  (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • SymmetricFock.fieldOp (1 : ℂ)

/-- Unfolding lemma for `qHat`. -/
theorem qHat_def :
    qHat = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • SymmetricFock.fieldOp (1 : ℂ) := by rfl

/-- Domain of `qHat` equals `numberOpSqrt.domain`. -/
@[simp] theorem qHat_domain : qHat.domain = (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
  rfl

/-- Pointwise action of `qHat`. -/
@[simp] theorem qHat_apply (Ψ : qHat.domain) :
    qHat Ψ = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) •
      SymmetricFock.fieldOp (1 : ℂ) ⟨Ψ, qHat_domain ▸ Ψ.2⟩ := by rfl

private lemma qHat_apply_coe {Ψ : SymmetricFock.SymFock ℂ} (h1 : Ψ ∈ qHat.domain)
    (h2 : Ψ ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain) :
    qHat ⟨Ψ, h1⟩ = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) •
      SymmetricFock.fieldOp (1 : ℂ) ⟨Ψ, h2⟩ := by rfl

/-- Quantum momentum operator `p̂ = (a - a†) / (i√2) = (i / √2) (a† - a)` on `SymFock ℂ`. -/
def pHat : SymmetricFock.SymFock ℂ →ₗ.[ℂ] SymmetricFock.SymFock ℂ :=
  (Complex.I / (Real.sqrt 2 : ℝ)) • SymmetricFock.antiFieldOp (1 : ℂ)

/-- Unfolding lemma for `pHat`. -/
theorem pHat_def :
    pHat = (Complex.I / (Real.sqrt 2 : ℝ)) • SymmetricFock.antiFieldOp (1 : ℂ) := by rfl

/-- Domain of `pHat` equals `numberOpSqrt.domain`. -/
@[simp] theorem pHat_domain : pHat.domain = (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
  rfl

/-- Pointwise action of `pHat`. -/
@[simp] theorem pHat_apply (Ψ : pHat.domain) :
    pHat Ψ = (Complex.I / (Real.sqrt 2 : ℝ)) •
      SymmetricFock.antiFieldOp (1 : ℂ) ⟨Ψ, pHat_domain ▸ Ψ.2⟩ := by rfl

private lemma pHat_apply_coe {Ψ : SymmetricFock.SymFock ℂ} (h1 : Ψ ∈ pHat.domain)
    (h2 : Ψ ∈ (SymmetricFock.antiFieldOp (1 : ℂ)).domain) :
    pHat ⟨Ψ, h1⟩ = (Complex.I / (Real.sqrt 2 : ℝ)) •
      SymmetricFock.antiFieldOp (1 : ℂ) ⟨Ψ, h2⟩ := by rfl

/-- Position action `q̂ |0⟩ = (1 / √2) |1⟩`. -/
theorem qHat_fockKet_zero :
    qHat ⟨fockKet 0, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain 0⟩ =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • fockKet 1 := by
  have h1 : fockKet 0 ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.fieldOp_domain]
    exact fockKet_mem_numberOpSqrt_domain 0
  rw [qHat_apply_coe _ h1, fieldOp_one_apply h1 (fockKet_mem_numberOpSqrt_domain 0)
    (fockKet_mem_numberOpSqrt_domain 0), createOp_fockKet, annihilOp_fockKet_zero, add_zero]
  simp

/-- Position ladder action `q̂ |n + 1⟩ = (1 / √2) (√(n + 2) |n + 2⟩ + √(n + 1) |n⟩)`. -/
theorem qHat_fockKet_succ (n : ℕ) :
    qHat ⟨fockKet (n + 1), qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain (n + 1)⟩ =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) •
        (((Real.sqrt ((n : ℝ) + 2) : ℝ) : ℂ) • fockKet (n + 2) +
          ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • fockKet n) := by
  have h1 : fockKet (n + 1) ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.fieldOp_domain]
    exact fockKet_mem_numberOpSqrt_domain (n + 1)
  rw [qHat_apply_coe _ h1, fieldOp_one_apply h1 (fockKet_mem_numberOpSqrt_domain (n + 1))
    (fockKet_mem_numberOpSqrt_domain (n + 1)), createOp_fockKet, annihilOp_fockKet_succ]
  push_cast
  ring_nf

/-- Momentum action `p̂ |0⟩ = (i / √2) |1⟩`. -/
theorem pHat_fockKet_zero :
    pHat ⟨fockKet 0, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain 0⟩ =
      (Complex.I / (Real.sqrt 2 : ℝ)) • fockKet 1 := by
  have h1 : fockKet 0 ∈ (SymmetricFock.antiFieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.antiFieldOp_domain]
    exact fockKet_mem_numberOpSqrt_domain 0
  rw [pHat_apply_coe _ h1, antiFieldOp_one_apply h1 (fockKet_mem_numberOpSqrt_domain 0)
    (fockKet_mem_numberOpSqrt_domain 0), createOp_fockKet, annihilOp_fockKet_zero, sub_zero]
  simp

/-- Momentum ladder action `p̂ |n + 1⟩ = (i / √2) (√(n + 2) |n + 2⟩ - √(n + 1) |n⟩)`. -/
theorem pHat_fockKet_succ (n : ℕ) :
    pHat ⟨fockKet (n + 1), pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain (n + 1)⟩ =
      (Complex.I / (Real.sqrt 2 : ℝ)) •
        (((Real.sqrt ((n : ℝ) + 2) : ℝ) : ℂ) • fockKet (n + 2) -
          ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • fockKet n) := by
  have h1 : fockKet (n + 1) ∈ (SymmetricFock.antiFieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.antiFieldOp_domain]
    exact fockKet_mem_numberOpSqrt_domain (n + 1)
  rw [pHat_apply_coe _ h1, antiFieldOp_one_apply h1 (fockKet_mem_numberOpSqrt_domain (n + 1))
    (fockKet_mem_numberOpSqrt_domain (n + 1)), createOp_fockKet, annihilOp_fockKet_succ]
  push_cast
  ring_nf

/-- Ladder lowering formula in terms of position and momentum:
`((q̂ + i p̂) / √2) Ψ = a Ψ` on `numberOpSqrt.domain` (`submission.tex:248`). -/
theorem qHat_add_I_smul_pHat_eq_annihilOp {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain) :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) •
        (qHat ⟨Ψ, qHat_domain.symm ▸ hΨ⟩ + Complex.I • pHat ⟨Ψ, pHat_domain.symm ▸ hΨ⟩) =
      SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, (SymmetricFock.annihilOp_domain (1 : ℂ)).symm ▸ hΨ⟩ := by
  have hq : Ψ ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain :=
    (SymmetricFock.fieldOp_domain (1 : ℂ)).symm ▸ hΨ
  have hp : Ψ ∈ (SymmetricFock.antiFieldOp (1 : ℂ)).domain :=
    (SymmetricFock.antiFieldOp_domain (1 : ℂ)).symm ▸ hΨ
  have hc : Ψ ∈ (SymmetricFock.createOp (1 : ℂ)).domain :=
    (SymmetricFock.createOp_domain (1 : ℂ)).symm ▸ hΨ
  have ha : Ψ ∈ (SymmetricFock.annihilOp (1 : ℂ)).domain :=
    (SymmetricFock.annihilOp_domain (1 : ℂ)).symm ▸ hΨ
  rw [qHat_apply_coe _ hq, pHat_apply_coe _ hp, fieldOp_one_apply hq hc ha,
    antiFieldOp_one_apply hp hc ha]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt zero_le_two
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← mul_inv, h2, one_div]
  have hI : Complex.I * (Complex.I / (Real.sqrt 2 : ℝ)) = -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
    rw [mul_div_assoc', Complex.I_mul_I, neg_div, one_div]
  simp only [smul_add, smul_sub, smul_smul, hI]
  match_scalars
  · ring
  · linear_combination 2 * hsq

/-- Ladder raising formula in terms of position and momentum:
`((q̂ - i p̂) / √2) Ψ = a† Ψ` on `numberOpSqrt.domain` (`submission.tex:248`). -/
theorem qHat_sub_I_smul_pHat_eq_createOp {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain) :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) •
        (qHat ⟨Ψ, qHat_domain.symm ▸ hΨ⟩ - Complex.I • pHat ⟨Ψ, pHat_domain.symm ▸ hΨ⟩) =
      SymmetricFock.createOp (1 : ℂ) ⟨Ψ, (SymmetricFock.createOp_domain (1 : ℂ)).symm ▸ hΨ⟩ := by
  have hq : Ψ ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain :=
    (SymmetricFock.fieldOp_domain (1 : ℂ)).symm ▸ hΨ
  have hp : Ψ ∈ (SymmetricFock.antiFieldOp (1 : ℂ)).domain :=
    (SymmetricFock.antiFieldOp_domain (1 : ℂ)).symm ▸ hΨ
  have hc : Ψ ∈ (SymmetricFock.createOp (1 : ℂ)).domain :=
    (SymmetricFock.createOp_domain (1 : ℂ)).symm ▸ hΨ
  have ha : Ψ ∈ (SymmetricFock.annihilOp (1 : ℂ)).domain :=
    (SymmetricFock.annihilOp_domain (1 : ℂ)).symm ▸ hΨ
  rw [qHat_apply_coe _ hq, pHat_apply_coe _ hp, fieldOp_one_apply hq hc ha,
    antiFieldOp_one_apply hp hc ha]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt zero_le_two
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← mul_inv, h2, one_div]
  have hI : Complex.I * (Complex.I / (Real.sqrt 2 : ℝ)) = -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
    rw [mul_div_assoc', Complex.I_mul_I, neg_div, one_div]
  simp only [smul_sub, smul_add, smul_smul, hI]
  match_scalars
  · linear_combination 2 * hsq
  · ring

/-- `qHat` is formally self-adjoint (symmetric) on `numberOpSqrt.domain`. -/
theorem qHat_isSymmetric : qHat.IsFormalAdjoint qHat := by
  intro Ψ Φ
  rcases Ψ with ⟨Ψ, hΨq⟩
  rcases Φ with ⟨Φ, hΦq⟩
  have hΨ : Ψ ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.fieldOp_domain, ← qHat_domain]
    exact hΨq
  have hΦ : Φ ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.fieldOp_domain, ← qHat_domain]
    exact hΦq
  rw [qHat_apply_coe hΨq hΨ, qHat_apply_coe hΦq hΦ, inner_smul_left, inner_smul_right,
    SymmetricFock.fieldOp_isSymmetric (1 : ℂ) ⟨Ψ, hΨ⟩ ⟨Φ, hΦ⟩]
  congr 1
  simp

/-- `pHat` is formally self-adjoint (symmetric) on `numberOpSqrt.domain`. -/
theorem pHat_isSymmetric : pHat.IsFormalAdjoint pHat := by
  intro Ψ Φ
  rcases Ψ with ⟨Ψ, hΨp⟩
  rcases Φ with ⟨Φ, hΦp⟩
  have hΨ : Ψ ∈ (SymmetricFock.antiFieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.antiFieldOp_domain, ← pHat_domain]
    exact hΨp
  have hΦ : Φ ∈ (SymmetricFock.antiFieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.antiFieldOp_domain, ← pHat_domain]
    exact hΦp
  rw [pHat_apply_coe hΨp hΨ, pHat_apply_coe hΦp hΦ, inner_smul_left, inner_smul_right,
    inner_antiFieldOp_one_left ⟨Ψ, hΨ⟩ ⟨Φ, hΦ⟩, mul_neg, ← neg_mul]
  congr 1
  rw [map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div, neg_neg]

/-- `qHat` maps `numberOp.domain` into `pHat.domain`. -/
theorem qHat_mem_pHat_domain {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : Ψ ∈ (SymmetricFock.numberOp (H := ℂ)).domain) :
    qHat ⟨Ψ, qHat_domain.symm ▸ SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      pHat.domain := by
  rw [qHat_apply, pHat_domain]
  exact (SymmetricFock.numberOpSqrt (H := ℂ)).domain.smul_mem _
    (SymmetricFock.fieldOp_mem_numberOpSqrt_domain 1 hΨ)

/-- `pHat` maps `numberOp.domain` into `qHat.domain`. -/
theorem pHat_mem_qHat_domain {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : Ψ ∈ (SymmetricFock.numberOp (H := ℂ)).domain) :
    pHat ⟨Ψ, pHat_domain.symm ▸ SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      qHat.domain := by
  rw [pHat_apply, qHat_domain]
  exact (SymmetricFock.numberOpSqrt (H := ℂ)).domain.smul_mem _
    (SymmetricFock.antiFieldOp_mem_numberOpSqrt_domain 1 hΨ)

/-- Exact position-momentum CCR `[q̂, p̂] Ψ = i Ψ` on `numberOp.domain`. -/
theorem qHat_pHat_comm {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : Ψ ∈ (SymmetricFock.numberOp (H := ℂ)).domain) :
    qHat ⟨pHat ⟨Ψ, pHat_domain.symm ▸ SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        pHat_mem_qHat_domain hΨ⟩ -
      pHat ⟨qHat ⟨Ψ, qHat_domain.symm ▸ SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        qHat_mem_pHat_domain hΨ⟩ =
      Complex.I • Ψ := by
  let c₁ : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let c₂ : ℂ := Complex.I / (Real.sqrt 2 : ℝ)
  have hΨ_ns : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ
  have hΨ_f : Ψ ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.fieldOp_domain]; exact hΨ_ns
  have hΨ_af : Ψ ∈ (SymmetricFock.antiFieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.antiFieldOp_domain]; exact hΨ_ns
  have h_af_mem_f : SymmetricFock.antiFieldOp (1 : ℂ) ⟨Ψ, hΨ_af⟩ ∈
      (SymmetricFock.fieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.fieldOp_domain]
    exact SymmetricFock.antiFieldOp_mem_numberOpSqrt_domain 1 hΨ
  have h_f_mem_af : SymmetricFock.fieldOp (1 : ℂ) ⟨Ψ, hΨ_f⟩ ∈
      (SymmetricFock.antiFieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.antiFieldOp_domain]
    exact SymmetricFock.fieldOp_mem_numberOpSqrt_domain 1 hΨ
  have hp_mem_f : pHat ⟨Ψ, pHat_domain.symm ▸ hΨ_ns⟩ ∈
      (SymmetricFock.fieldOp (1 : ℂ)).domain := by
    have h := pHat_mem_qHat_domain hΨ
    rw [qHat_domain] at h
    rw [SymmetricFock.fieldOp_domain]
    exact h
  have hq_mem_af : qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩ ∈
      (SymmetricFock.antiFieldOp (1 : ℂ)).domain := by
    have h := qHat_mem_pHat_domain hΨ
    rw [pHat_domain] at h
    rw [SymmetricFock.antiFieldOp_domain]
    exact h
  have h1 : qHat ⟨pHat ⟨Ψ, pHat_domain.symm ▸ hΨ_ns⟩, pHat_mem_qHat_domain hΨ⟩ =
      (c₁ * c₂) • SymmetricFock.fieldOp (1 : ℂ)
        ⟨SymmetricFock.antiFieldOp (1 : ℂ) ⟨Ψ, hΨ_af⟩, h_af_mem_f⟩ := by
    rw [qHat_apply_coe (pHat_mem_qHat_domain hΨ) hp_mem_f]
    have hsub : (⟨pHat ⟨Ψ, pHat_domain.symm ▸ hΨ_ns⟩, hp_mem_f⟩ :
        (SymmetricFock.fieldOp (1 : ℂ)).domain) =
        c₂ • ⟨SymmetricFock.antiFieldOp (1 : ℂ) ⟨Ψ, hΨ_af⟩, h_af_mem_f⟩ :=
      Subtype.ext (pHat_apply_coe _ hΨ_af)
    rw [hsub, (SymmetricFock.fieldOp (1 : ℂ)).map_smul, smul_smul]
  have h2 : pHat ⟨qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩, qHat_mem_pHat_domain hΨ⟩ =
      (c₁ * c₂) • SymmetricFock.antiFieldOp (1 : ℂ)
        ⟨SymmetricFock.fieldOp (1 : ℂ) ⟨Ψ, hΨ_f⟩, h_f_mem_af⟩ := by
    rw [pHat_apply_coe (qHat_mem_pHat_domain hΨ) hq_mem_af]
    have hsub : (⟨qHat ⟨Ψ, qHat_domain.symm ▸ hΨ_ns⟩, hq_mem_af⟩ :
        (SymmetricFock.antiFieldOp (1 : ℂ)).domain) =
        c₁ • ⟨SymmetricFock.fieldOp (1 : ℂ) ⟨Ψ, hΨ_f⟩, h_f_mem_af⟩ :=
      Subtype.ext (qHat_apply_coe _ hΨ_f)
    rw [hsub, (SymmetricFock.antiFieldOp (1 : ℂ)).map_smul, smul_smul, mul_comm c₂ c₁]
  have hccr :
      SymmetricFock.fieldOp (1 : ℂ)
          ⟨SymmetricFock.antiFieldOp (1 : ℂ) ⟨Ψ, hΨ_af⟩, h_af_mem_f⟩ -
        SymmetricFock.antiFieldOp (1 : ℂ)
          ⟨SymmetricFock.fieldOp (1 : ℂ) ⟨Ψ, hΨ_f⟩, h_f_mem_af⟩ =
        ((2 * (⟪(1 : ℂ), (1 : ℂ)⟫_ℂ).re : ℝ) : ℂ) • Ψ :=
    SymmetricFock.fieldOp_antiFieldOp_sub_antiFieldOp_fieldOp 1 1 hΨ
  rw [h1, h2, ← smul_sub, hccr, smul_smul]
  congr 1
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt zero_le_two
  dsimp [c₁, c₂]
  simp only [map_one, mul_one, Complex.one_re, Complex.ofReal_ofNat]
  calc
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I / (Real.sqrt 2 : ℝ)) * 2
      = Complex.I * (2 / (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))) := by ring
    _ = Complex.I := by rw [hsq, div_self (by norm_num), mul_one]

/-- Second moment `‖q̂ |n⟩‖² = (2n + 1) / 2` in the `n`-th Fock ket. -/
theorem norm_sq_qHat_fockKet (n : ℕ) :
    ‖qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩‖ ^ 2 =
      (2 * (n : ℝ) + 1) / 2 := by
  have h1 : fockKet n ∈ (SymmetricFock.fieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.fieldOp_domain]
    exact fockKet_mem_numberOpSqrt_domain n
  rw [qHat_apply_coe _ h1,
    fieldOp_one_apply h1 (fockKet_mem_numberOpSqrt_domain n) (fockKet_mem_numberOpSqrt_domain n),
    norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
  have hsq : ‖SymmetricFock.createOp (1 : ℂ)
      ⟨fockKet n, fockKet_mem_numberOpSqrt_domain n⟩ +
      SymmetricFock.annihilOp (1 : ℂ)
      ⟨fockKet n, fockKet_mem_numberOpSqrt_domain n⟩‖ ^ 2 = 2 * (n : ℝ) + 1 := by
    cases n with
    | zero =>
      rw [createOp_fockKet, annihilOp_fockKet_zero, add_zero, norm_smul, norm_fockKet, mul_one]
      norm_num
    | succ m =>
      rw [createOp_fockKet, annihilOp_fockKet_succ]
      have horth : ⟪((Real.sqrt ((m + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) • fockKet (m + 1 + 1),
          ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) • fockKet m⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, inner_fockKet,
          ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero]
      have horth' : ⟪((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) • fockKet m,
          ((Real.sqrt ((m + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) • fockKet (m + 1 + 1)⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      rw [← Complex.ofReal_inj, ← inner_self_eq_ofReal_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, horth, horth', add_zero, zero_add, inner_self_eq_ofReal_norm_sq,
        inner_self_eq_ofReal_norm_sq, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        norm_fockKet, norm_fockKet, mul_one, mul_one, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      push_cast; ring
  rw [hsq]; ring

/-- Second moment `‖p̂ |n⟩‖² = (2n + 1) / 2` in the `n`-th Fock ket. -/
theorem norm_sq_pHat_fockKet (n : ℕ) :
    ‖pHat ⟨fockKet n, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩‖ ^ 2 =
      (2 * (n : ℝ) + 1) / 2 := by
  have h1 : fockKet n ∈ (SymmetricFock.antiFieldOp (1 : ℂ)).domain := by
    rw [SymmetricFock.antiFieldOp_domain]
    exact fockKet_mem_numberOpSqrt_domain n
  rw [pHat_apply_coe _ h1,
    antiFieldOp_one_apply h1 (fockKet_mem_numberOpSqrt_domain n)
      (fockKet_mem_numberOpSqrt_domain n),
    norm_smul, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div, mul_pow, inv_pow,
    Real.sq_sqrt zero_le_two]
  have hsq : ‖SymmetricFock.createOp (1 : ℂ)
      ⟨fockKet n, fockKet_mem_numberOpSqrt_domain n⟩ -
      SymmetricFock.annihilOp (1 : ℂ)
      ⟨fockKet n, fockKet_mem_numberOpSqrt_domain n⟩‖ ^ 2 = 2 * (n : ℝ) + 1 := by
    cases n with
    | zero =>
      rw [createOp_fockKet, annihilOp_fockKet_zero, sub_zero, norm_smul, norm_fockKet, mul_one]
      norm_num
    | succ m =>
      rw [createOp_fockKet, annihilOp_fockKet_succ]
      have horth : ⟪((Real.sqrt ((m + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) • fockKet (m + 1 + 1),
          ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) • fockKet m⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, inner_fockKet,
          ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero]
      have horth' : ⟪((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) • fockKet m,
          ((Real.sqrt ((m + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) • fockKet (m + 1 + 1)⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      rw [← Complex.ofReal_inj, ← inner_self_eq_ofReal_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right, horth, horth', sub_zero, zero_sub, sub_neg_eq_add,
        inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq, norm_smul, norm_smul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_fockKet, norm_fockKet, mul_one, mul_one,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; ring
  rw [hsq]; ring

/-! ### 3. Diagonal Fock Operators and Quantum States -/

/-- Construct an `ℓ^∞(ℕ, ℂ)` sequence from a uniform norm bound. -/
def mkLInfty (d : ℕ → ℂ) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) : ℓ^∞(ℕ, ℂ) :=
  ⟨d, memℓp_infty (by obtain ⟨C, hC⟩ := hd; exact ⟨C, Set.forall_mem_range.mpr hC⟩)⟩

/-- Coordinate evaluation of `mkLInfty`. -/
@[simp] theorem mkLInfty_apply (d : ℕ → ℂ) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (n : ℕ) :
    mkLInfty d hd n = d n := by rfl

/-- Bounded operator diagonal in the Fock basis with eigenvalues `d : ℓ^∞(ℕ, ℂ)`. -/
def fockDiagOp (d : ℓ^∞(ℕ, ℂ)) :
    SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ :=
  (fockBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((lp.diagonalCLM (p := 2) d).comp
      fockBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Unfolding lemma for `fockDiagOp`. -/
theorem fockDiagOp_def (d : ℓ^∞(ℕ, ℂ)) :
    fockDiagOp d =
      (fockBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((lp.diagonalCLM (p := 2) d).comp
          fockBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

/-- Action of `fockDiagOp d` in Fock coordinates. -/
theorem fockBasis_repr_fockDiagOp (d : ℓ^∞(ℕ, ℂ))
    (Ψ : SymmetricFock.SymFock ℂ) (n : ℕ) :
    fockBasis.repr (fockDiagOp d Ψ) n = d n * fockBasis.repr Ψ n := by
  change (fockBasis.repr (fockBasis.repr.symm
    (lp.diagonalCLM (p := 2) d (fockBasis.repr Ψ)))) n = _
  rw [fockBasis.repr.apply_symm_apply, lp.diagonalCLM_apply]

/-- `fockDiagOp d` acts diagonally on the Fock basis kets. -/
@[simp] theorem fockDiagOp_fockKet (d : ℓ^∞(ℕ, ℂ)) (n : ℕ) :
    fockDiagOp d (fockKet n) = d n • fockKet n := by
  apply fockBasis.repr.injective
  ext k
  rw [fockBasis_repr_fockDiagOp, map_smul, lp.coeFn_smul, Pi.smul_apply]
  rcases eq_or_ne k n with rfl | hkn
  · simp [fockBasis_repr_apply]
  · simp [fockBasis_repr_apply, hkn]

/-- Matrix element `⟨n | fockDiagOp d | m⟩`. -/
theorem inner_fockKet_fockDiagOp (d : ℓ^∞(ℕ, ℂ)) (n m : ℕ) :
    ⟪fockKet n, fockDiagOp d (fockKet m)⟫_ℂ = if n = m then d n else 0 := by
  rw [fockDiagOp_fockKet, inner_smul_right, inner_fockKet]
  split_ifs with h <;> simp [h]

private lemma inner_fockDiagOp_eq_tsum (d : ℓ^∞(ℕ, ℂ))
    (Ψ Φ : SymmetricFock.SymFock ℂ) :
    ⟪Ψ, fockDiagOp d Φ⟫_ℂ =
      ∑' n : ℕ, star (fockBasis.repr Ψ n) * (d n * fockBasis.repr Φ n) := by
  rw [← fockBasis.repr.inner_map_map Ψ (fockDiagOp d Φ), lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [fockBasis_repr_fockDiagOp, RCLike.inner_apply, starRingEnd_apply, mul_comm]

/-- `fockDiagOp d` is self-adjoint iff all eigenvalues `d n` are real. -/
theorem isSelfAdjoint_fockDiagOp_iff (d : ℓ^∞(ℕ, ℂ)) :
    IsSelfAdjoint (fockDiagOp d) ↔ ∀ n, (d n).im = 0 := by
  constructor
  · intro h n
    have hadj : (fockDiagOp d).adjoint = fockDiagOp d := h.adjoint_eq
    have heq := congrArg (fun T : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ ↦
      ⟪fockKet n, T (fockKet n)⟫_ℂ) hadj
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      inner_fockKet_fockDiagOp] at heq
    simp only [↓reduceIte] at heq
    exact Complex.conj_eq_iff_im.mp heq
  · intro h
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun Φ ↦ ext_inner_left ℂ fun Ψ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_fockDiagOp_eq_tsum,
      ← inner_conj_symm, inner_fockDiagOp_eq_tsum]
    have hterm : ∀ n : ℕ, star (star (fockBasis.repr Φ n) * (d n * fockBasis.repr Ψ n)) =
        star (fockBasis.repr Ψ n) * (d n * fockBasis.repr Φ n) := fun n ↦ by
      have hd : star (d n) = d n := Complex.conj_eq_iff_im.mpr (h n)
      simp only [star_mul', star_star, hd]; ring
    rw [Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [starRingEnd_apply, hterm n]

/-- `fockDiagOp d` is positive iff every eigenvalue `d n` is real and nonnegative. -/
theorem isPositive_fockDiagOp_iff (d : ℓ^∞(ℕ, ℂ)) :
    (fockDiagOp d).IsPositive ↔ ∀ n, (d n).im = 0 ∧ 0 ≤ (d n).re := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  constructor
  · intro h n
    obtain ⟨him, hre⟩ := h (fockKet n)
    have hval : ⟪fockDiagOp d (fockKet n), fockKet n⟫_ℂ = star (d n) := by
      rw [← inner_conj_symm, inner_fockKet_fockDiagOp]; simp
    rw [hval] at him hre
    have him0 : (d n).im = 0 := by
      have him_im := congrArg Complex.im him
      simp only [RCLike.re_to_complex, Complex.ofReal_im, Complex.star_def, Complex.conj_im,
        zero_eq_neg] at him_im
      exact him_im
    exact ⟨him0, by simpa using hre⟩
  · intro h Ψ
    have hterm : ∀ n : ℕ, star (fockBasis.repr (fockDiagOp d Ψ) n) * fockBasis.repr Ψ n =
        (((d n).re * ‖fockBasis.repr Ψ n‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
      have hds : star (d n) = d n := Complex.conj_eq_iff_im.mpr (h n).1
      have hd_re : d n = ((d n).re : ℂ) := Complex.ext rfl (by simp [(h n).1])
      have hsq : star (fockBasis.repr Ψ n) * fockBasis.repr Ψ n =
          ((‖fockBasis.repr Ψ n‖ ^ 2 : ℝ) : ℂ) := by
        rw [← starRingEnd_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [fockBasis_repr_fockDiagOp, star_mul', hds, mul_assoc, hsq]
      conv_lhs => rw [hd_re, ← Complex.ofReal_mul]
    have hval : ⟪fockDiagOp d Ψ, Ψ⟫_ℂ =
        ∑' n : ℕ, (((d n).re * ‖fockBasis.repr Ψ n‖ ^ 2 : ℝ) : ℂ) := by
      rw [← fockBasis.repr.inner_map_map (fockDiagOp d Ψ) Ψ, lp.inner_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [RCLike.inner_apply, starRingEnd_apply, mul_comm, hterm n]
    rw [hval, ← Complex.ofReal_tsum (fun n : ℕ ↦ (d n).re * ‖fockBasis.repr Ψ n‖ ^ 2),
      RCLike.re_to_complex, Complex.ofReal_re]
    exact ⟨rfl, tsum_nonneg fun n ↦ mul_nonneg (h n).2 (sq_nonneg _)⟩

/-- `fockDiagOp d` is trace-class iff `∑' n, ‖d n‖ < ∞`. -/
theorem mem_traceClass_fockDiagOp_iff (d : ℓ^∞(ℕ, ℂ)) :
    fockDiagOp d ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule ↔
      Summable (fun n ↦ ‖d n‖) := by
  constructor
  · intro hT
    have hs := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hT fockBasis
    refine hs.congr fun n ↦ ?_
    rw [fockBasis_apply, inner_fockKet_fockDiagOp]; simp
  · intro hd
    rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff]
    have hpair : Pairwise fun n m : ℕ ↦
        ⟪fockDiagOp d (fockBasis n), fockDiagOp d (fockBasis m)⟫_ℂ = 0 := by
      intro n m hnm
      rw [fockBasis_apply, fockBasis_apply, fockDiagOp_fockKet, fockDiagOp_fockKet,
        inner_smul_left, inner_smul_right, inner_fockKet, ite_eq_right hnm,
        mul_zero, mul_zero]
    have hsing : (fun k : ℕ ↦ ((fockDiagOp d).singularValue k : ℝ)) =
        TauCeti.decreasingRearrangement (fun n : ℕ ↦ ‖d n‖) := by
      ext k
      rw [fockBasis.singularValue_eq_decreasingRearrangement hpair k]
      congr 1; funext n
      rw [fockBasis_apply, fockDiagOp_fockKet, norm_smul, norm_fockKet, mul_one]
    rw [← NNReal.summable_coe, hsing]
    exact (TauCeti.summable_decreasingRearrangement_iff (fun _ ↦ norm_nonneg _)
      (hd.tendsto_cofinite_zero)).mpr hd

/-- Trace of a trace-class Fock-diagonal operator equals the series of its eigenvalues. -/
theorem operatorTrace_fockDiagOp {d : ℓ^∞(ℕ, ℂ)} (hd : Summable (fun n ↦ ‖d n‖)) :
    (fockDiagOp d).operatorTrace = ∑' n : ℕ, d n := by
  have hT := (mem_traceClass_fockDiagOp_iff d).mpr hd
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT fockBasis]
  refine tsum_congr fun n ↦ ?_
  rw [fockBasis_apply, inner_fockKet_fockDiagOp]; simp

/-- Diagonal Fock operators have vanishing first position matrix element
`⟨q̂ |n⟩, fockDiagOp d |n⟩⟩`. -/
theorem inner_qHat_fockDiagOp_fockKet_eq_zero (d : ℓ^∞(ℕ, ℂ)) (n : ℕ) :
    ⟪qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        fockDiagOp d (fockKet n)⟫_ℂ = 0 := by
  rw [fockDiagOp_fockKet, inner_smul_right]
  cases n with
  | zero =>
    rw [qHat_fockKet_zero, inner_smul_left, inner_fockKet, ite_eq_right_iff.mpr (by omega),
      mul_zero, mul_zero]
  | succ m =>
    rw [qHat_fockKet_succ, inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_fockKet, inner_fockKet, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
    simp

/-- Diagonal Fock operators have vanishing first momentum matrix element
`⟨p̂ |n⟩, fockDiagOp d |n⟩⟩`. -/
theorem inner_pHat_fockDiagOp_fockKet_eq_zero (d : ℓ^∞(ℕ, ℂ)) (n : ℕ) :
    ⟪pHat ⟨fockKet n, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        fockDiagOp d (fockKet n)⟫_ℂ = 0 := by
  rw [fockDiagOp_fockKet, inner_smul_right]
  cases n with
  | zero =>
    rw [pHat_fockKet_zero, inner_smul_left, inner_fockKet, ite_eq_right_iff.mpr (by omega),
      mul_zero, mul_zero]
  | succ m =>
    rw [pHat_fockKet_succ, inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_fockKet, inner_fockKet, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
    simp

private lemma tsum_shift_fockDiagOp_secondMoment (d : ℓ^∞(ℕ, ℂ))
    (hd : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖d n‖))
    (term : ℕ → ℂ)
    (hterm0 : term 0 = (1 / 2 : ℂ) * d 1)
    (hterm_succ : ∀ m : ℕ, term (m + 1) =
      (((m : ℝ) + 2) / 2 : ℂ) * d (m + 2) + (((m : ℝ) + 1) / 2 : ℂ) * d m) :
    (∑' n : ℕ, term n) = ∑' n : ℕ, (((2 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) * d n := by
  let a : ℕ → ℂ := fun k ↦ (((k : ℝ) / 2 : ℝ) : ℂ) * d k
  let b : ℕ → ℂ := fun k ↦ ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) * d k
  have ha_sum : Summable a := by
    refine Summable.of_norm_bounded hd fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hb_sum : Summable b := by
    refine Summable.of_norm_bounded hd fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) (norm_nonneg _)
  have ha_shift : Summable (fun m : ℕ ↦ a (m + 2)) := (summable_nat_add_iff 2).mpr ha_sum
  have hterm_sum : Summable term := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun m : ℕ ↦ term (m + 1)) = fun m : ℕ ↦ a (m + 2) + b m := by
      ext m
      rw [hterm_succ m]
      simp [a, b]
    rw [heq]
    exact ha_shift.add hb_sum
  rw [hterm_sum.tsum_eq_zero_add, hterm0]
  have hsplit : (∑' m : ℕ, term (m + 1)) = (∑' m : ℕ, a (m + 2)) + ∑' m : ℕ, b m := by
    have heq : (fun m : ℕ ↦ term (m + 1)) = fun m : ℕ ↦ a (m + 2) + b m := by
      ext m
      rw [hterm_succ m]
      simp [a, b]
    rw [heq]
    exact ha_shift.tsum_add hb_sum
  have ha1 : (∑' k : ℕ, a k) = a 1 + ∑' m : ℕ, a (m + 2) := by
    have h1 := ha_sum.tsum_eq_zero_add
    have h2 := ((summable_nat_add_iff 1).mpr ha_sum).tsum_eq_zero_add
    have ha0 : a 0 = 0 := by simp [a]
    rw [ha0, zero_add] at h1
    rw [h1, h2]
  have ha1_val : a 1 = (1 / 2 : ℂ) * d 1 := by simp [a]
  rw [hsplit, ← add_assoc, ← ha1_val, ← ha1, ← ha_sum.tsum_add hb_sum]
  refine tsum_congr fun k ↦ ?_
  dsimp [a, b]
  push_cast
  ring

/-- Position second-moment trace `∑' n, ⟨q̂ |n⟩, fockDiagOp d (q̂ |n⟩)⟩` equals
`∑' n, ((2n + 1) / 2) * d n`. -/
theorem tsum_inner_qHat_fockDiagOp_qHat (d : ℓ^∞(ℕ, ℂ))
    (hd : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖d n‖)) :
    (∑' n : ℕ, ⟪qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        fockDiagOp d (qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩)⟫_ℂ) =
      ∑' n : ℕ, (((2 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) * d n := by
  refine tsum_shift_fockDiagOp_secondMoment d hd _ ?_ ?_
  · rw [qHat_fockKet_zero, map_smul, fockDiagOp_fockKet, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_fockKet, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    have hc : starRingEnd ℂ (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) =
        (1 / 2 : ℂ) := by
      simp only [map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, h2, one_div]
    rw [mul_one, ← mul_assoc, hc]
  · intro m
    rw [qHat_fockKet_succ, map_smul, map_add, map_smul, map_smul, fockDiagOp_fockKet,
      fockDiagOp_fockKet]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    have hc : starRingEnd ℂ (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) =
        (1 / 2 : ℂ) := by
      simp only [map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, h2, one_div]
    have hm2 : ((Real.sqrt (2 + (m : ℝ)) : ℝ) : ℂ) ^ 2 = ((2 + (m : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 + (m : ℝ))
    have hm1 : ((Real.sqrt (1 + (m : ℝ)) : ℝ) : ℂ) ^ 2 = ((1 + (m : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 1 + (m : ℝ))
    have hne1 : m ≠ m + 2 := by omega
    have hne2 : m + 2 ≠ m := by omega
    rw [inner_smul_left, inner_smul_right, ← mul_assoc _ (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)), hc]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_fockKet,
      hne1, hne2, ↓reduceIte, Complex.conj_ofReal, mul_zero, mul_one]
    ring_nf
    rw [hm2, hm1]
    push_cast
    ring

/-- Momentum second-moment trace `∑' n, ⟨p̂ |n⟩, fockDiagOp d (p̂ |n⟩)⟩` equals
`∑' n, ((2n + 1) / 2) * d n`. -/
theorem tsum_inner_pHat_fockDiagOp_pHat (d : ℓ^∞(ℕ, ℂ))
    (hd : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖d n‖)) :
    (∑' n : ℕ, ⟪pHat ⟨fockKet n, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        fockDiagOp d (pHat ⟨fockKet n, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩)⟫_ℂ) =
      ∑' n : ℕ, (((2 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) * d n := by
  refine tsum_shift_fockDiagOp_secondMoment d hd _ ?_ ?_
  · rw [pHat_fockKet_zero, map_smul, fockDiagOp_fockKet, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_fockKet, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    have hc : starRingEnd ℂ (Complex.I / (Real.sqrt 2 : ℝ)) * (Complex.I / (Real.sqrt 2 : ℝ)) =
        (1 / 2 : ℂ) := by
      rw [map_div₀, Complex.conj_I, Complex.conj_ofReal, div_mul_div_comm,
        neg_mul, Complex.I_mul_I, neg_neg, h2]
    rw [mul_one, ← mul_assoc, hc]
  · intro m
    rw [pHat_fockKet_succ, map_smul, map_sub, map_smul, map_smul, fockDiagOp_fockKet,
      fockDiagOp_fockKet]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    have hc : starRingEnd ℂ (Complex.I / (Real.sqrt 2 : ℝ)) * (Complex.I / (Real.sqrt 2 : ℝ)) =
        (1 / 2 : ℂ) := by
      rw [map_div₀, Complex.conj_I, Complex.conj_ofReal, div_mul_div_comm,
        neg_mul, Complex.I_mul_I, neg_neg, h2]
    have hm2 : ((Real.sqrt (2 + (m : ℝ)) : ℝ) : ℂ) ^ 2 = ((2 + (m : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 + (m : ℝ))
    have hm1 : ((Real.sqrt (1 + (m : ℝ)) : ℝ) : ℂ) ^ 2 = ((1 + (m : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 1 + (m : ℝ))
    have hne1 : m ≠ m + 2 := by omega
    have hne2 : m + 2 ≠ m := by omega
    rw [inner_smul_left, inner_smul_right, ← mul_assoc _ (Complex.I / (Real.sqrt 2 : ℝ)), hc]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_fockKet,
      hne1, hne2, ↓reduceIte, Complex.conj_ofReal, mul_zero, mul_one]
    ring_nf
    rw [hm2, hm1]
    push_cast
    ring

/-- A quantum state (density operator) on `SymmetricFock.SymFock ℂ`: positive, trace-class, with
unit trace. -/
structure IsQuantumState
    (ρ : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ) : Prop where
  isPositive : ρ.IsPositive
  traceClass :
    ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule
  trace_eq_one : ρ.operatorTrace = 1

/-- Every rank-one projector onto a unit vector is a quantum state. -/
theorem isQuantumState_rankOne_unit {Ψ : SymmetricFock.SymFock ℂ} (hΨ : ‖Ψ‖ = 1) :
    IsQuantumState (InnerProductSpace.rankOne ℂ Ψ Ψ) where
  isPositive := InnerProductSpace.isPositive_rankOne_self Ψ
  traceClass := ContinuousLinearMap.rankOne_mem_traceClass Ψ Ψ
  trace_eq_one := by
    rw [ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_ofReal_norm_sq, hΨ, one_pow,
      Complex.ofReal_one]

/-- The vacuum projector `|0⟩⟨0|` is a quantum state. -/
theorem isQuantumState_vacuumProj :
    IsQuantumState (InnerProductSpace.rankOne ℂ SymmetricFock.vacuum SymmetricFock.vacuum) :=
  isQuantumState_rankOne_unit SymmetricFock.norm_vacuum

/-- Any quantum state is self-adjoint. -/
theorem IsQuantumState.isSelfAdjoint
    {ρ : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (hρ : IsQuantumState ρ) : IsSelfAdjoint ρ :=
  hρ.isPositive.isSelfAdjoint

/-- Expectation values of a quantum state are nonnegative. -/
theorem IsQuantumState.re_inner_self_nonneg
    {ρ : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (hρ : IsQuantumState ρ) (u : SymmetricFock.SymFock ℂ) :
    0 ≤ (⟪u, ρ u⟫_ℂ).re :=
  hρ.isPositive.re_inner_self_nonneg u

/-- Expectation values of a quantum state on unit vectors are bounded above by `1`. -/
theorem IsQuantumState.re_inner_self_le_one
    {ρ : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (hρ : IsQuantumState ρ) {u : SymmetricFock.SymFock ℂ} (hu : ‖u‖ = 1) :
    (⟪u, ρ u⟫_ℂ).re ≤ 1 := by
  have h0 : 0 ≤ ρ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hρ.isPositive
  have hHS := hρ.isPositive.isHilbertSchmidt_posSqrt hρ.traceClass
  have hEn : ρ.posSqrt.hilbertSchmidtEnergy fockBasis ≠ ∞ :=
    (ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top
      ρ.posSqrt fockBasis).mp hHS
  have hop := ContinuousLinearMap.norm_le_hilbertSchmidtNorm ρ.posSqrt fockBasis hEn
  have hsq_hs : ρ.posSqrt.hilbertSchmidtNorm ^ 2 = 1 := by
    rw [hρ.isPositive.hilbertSchmidtNorm_posSqrt_sq hρ.traceClass, hρ.trace_eq_one]
    simp
  have hre : (⟪u, ρ u⟫_ℂ).re = (⟪ρ u, u⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hsq_u := ContinuousLinearMap.norm_posSqrt_apply_sq h0 u
  rw [RCLike.re_to_complex] at hsq_u
  rw [hre, ← hsq_u]
  calc
    ‖ρ.posSqrt u‖ ^ 2 ≤ (‖ρ.posSqrt‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (ρ.posSqrt.le_opNorm u) 2
    _ = ‖ρ.posSqrt‖ ^ 2 := by rw [hu, mul_one]
    _ ≤ ρ.posSqrt.hilbertSchmidtNorm ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = 1 := hsq_hs

/-- Diagonal Fock expectation sum of any quantum state equals `1`. -/
theorem IsQuantumState.tsum_fockKet_re_inner_eq_one
    {ρ : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (hρ : IsQuantumState ρ) :
    (∑' n : ℕ, (⟪fockKet n, ρ (fockKet n)⟫_ℂ).re) = 1 := by
  have h := hρ.isPositive.tsum_re_inner_eq_re_operatorTrace fockBasis
  simp only [fockBasis_apply, RCLike.re_to_complex, hρ.trace_eq_one, Complex.one_re] at h
  exact h

/-- Unitary conjugation preserves operator positivity. -/
theorem isPositive_conj_linearIsometryEquiv_iff
    {T : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (U : SymmetricFock.SymFock ℂ ≃ₗᵢ[ℂ] SymmetricFock.SymFock ℂ) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap).IsPositive ↔
      T.IsPositive := by
  let Uclm := U.toContinuousLinearEquiv.toContinuousLinearMap
  let Vclm := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  rw [ContinuousLinearMap.isPositive_iff_complex, ContinuousLinearMap.isPositive_iff_complex]
  constructor
  · intro h x
    have hinner : ⟪T x, x⟫_ℂ = ⟪(Uclm ∘L T ∘L Vclm) (U x), U x⟫_ℂ := by
      change ⟪T x, x⟫_ℂ = ⟪U (T (U.symm (U x))), U x⟫_ℂ
      rw [U.symm_apply_apply, U.inner_map_map]
    rw [hinner]
    exact h (U x)
  · intro h x
    have hinner : ⟪(Uclm ∘L T ∘L Vclm) x, x⟫_ℂ = ⟪T (U.symm x), U.symm x⟫_ℂ := by
      change ⟪U (T (U.symm x)), x⟫_ℂ = _
      exact U.inner_map_eq_flip (T (U.symm x)) x
    rw [hinner]
    exact h (U.symm x)

/-- Unitary conjugation preserves trace-class membership. -/
theorem mem_traceClass_conj_linearIsometryEquiv
    {T : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule)
    (U : SymmetricFock.SymFock ℂ ≃ₗᵢ[ℂ] SymmetricFock.SymFock ℂ) :
    U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule := by
  let Uclm := U.toContinuousLinearEquiv.toContinuousLinearMap
  let Vclm := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hnu : T.nuclearENorm < ∞ := by
    have h := hT
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at h
  have hmem_right : T ∘L Vclm ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule :=
    ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hnu Vclm
  have hnu_right : (T ∘L Vclm).nuclearENorm < ∞ := by
    have h := hmem_right
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at h
  exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hnu_right Uclm

/-- Unitary conjugation preserves trace-class membership (equivalence). -/
theorem mem_traceClass_conj_linearIsometryEquiv_iff
    {T : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (U : SymmetricFock.SymFock ℂ ≃ₗᵢ[ℂ] SymmetricFock.SymFock ℂ) :
    U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule ↔
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule := by
  constructor
  · intro h
    have hback := mem_traceClass_conj_linearIsometryEquiv h U.symm
    have heq : U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        U.symm.symm.toContinuousLinearEquiv.toContinuousLinearMap = T := by
      ext x
      simp
    rwa [heq] at hback
  · intro hT
    exact mem_traceClass_conj_linearIsometryEquiv hT U

/-- Unitary conjugation preserves `operatorTrace` for trace-class operators. -/
theorem operatorTrace_conj_linearIsometryEquiv
    {T : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule)
    (U : SymmetricFock.SymFock ℂ ≃ₗᵢ[ℂ] SymmetricFock.SymFock ℂ) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap).operatorTrace =
      T.operatorTrace := by
  let Uclm := U.toContinuousLinearEquiv.toContinuousLinearMap
  let Vclm := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hnu : T.nuclearENorm < ∞ := by
    have h := hT
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at h
  have hmem_right : T ∘L Vclm ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule :=
    ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hnu Vclm
  change (Uclm ∘L (T ∘L Vclm)).operatorTrace = T.operatorTrace
  rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hmem_right Uclm,
    ContinuousLinearMap.comp_assoc]
  have hvu : Vclm ∘L Uclm = ContinuousLinearMap.id ℂ (SymmetricFock.SymFock ℂ) := by
    ext x; simp [Uclm, Vclm]
  rw [hvu, ContinuousLinearMap.comp_id]

/-- Unitary conjugation preserves `IsQuantumState` (equivalence). -/
theorem isQuantumState_conj_linearIsometryEquiv_iff
    {ρ : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (U : SymmetricFock.SymFock ℂ ≃ₗᵢ[ℂ] SymmetricFock.SymFock ℂ) :
    IsQuantumState
      (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L ρ ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap) ↔
      IsQuantumState ρ := by
  constructor
  · intro h
    refine ⟨(isPositive_conj_linearIsometryEquiv_iff U).mp h.isPositive, ?_, ?_⟩
    · exact (mem_traceClass_conj_linearIsometryEquiv_iff U).mp h.traceClass
    · have htr := operatorTrace_conj_linearIsometryEquiv
        ((mem_traceClass_conj_linearIsometryEquiv_iff U).mp h.traceClass) U
      exact htr.symm.trans h.trace_eq_one
  · intro hρ
    refine ⟨(isPositive_conj_linearIsometryEquiv_iff U).mpr hρ.isPositive,
      mem_traceClass_conj_linearIsometryEquiv hρ.traceClass U, ?_⟩
    rw [operatorTrace_conj_linearIsometryEquiv hρ.traceClass U, hρ.trace_eq_one]

/-- Unitary conjugation preserves quantum states. -/
theorem IsQuantumState.conj_linearIsometryEquiv
    {ρ : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (hρ : IsQuantumState ρ)
    (U : SymmetricFock.SymFock ℂ ≃ₗᵢ[ℂ] SymmetricFock.SymFock ℂ) :
    IsQuantumState
      (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L ρ ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
  (isQuantumState_conj_linearIsometryEquiv_iff U).mpr hρ

private lemma eq_rankOne_of_convexCombo {ψ : SymmetricFock.SymFock ℂ} (hψ : ‖ψ‖ = 1)
    {ρ₁ ρ₂ : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (h₁ : IsQuantumState ρ₁) (h₂ : IsQuantumState ρ₂)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (heq : InnerProductSpace.rankOne ℂ ψ ψ = (α : ℂ) • ρ₁ + (1 - α : ℂ) • ρ₂) :
    ρ₁ = InnerProductSpace.rankOne ℂ ψ ψ := by
  have h1_ge0 : ∀ y : SymmetricFock.SymFock ℂ, ⟪ψ, y⟫_ℂ = 0 → ρ₁ y = 0 := by
    intro y hy
    have hrank : ⟪y, InnerProductSpace.rankOne ℂ ψ ψ y⟫_ℂ = 0 := by
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, hy, zero_mul]
    have hsum : α * (⟪y, ρ₁ y⟫_ℂ).re + (1 - α) * (⟪y, ρ₂ y⟫_ℂ).re = 0 := by
      have hre := congrArg (fun T : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ ↦
        (⟪y, T y⟫_ℂ).re) heq
      rw [hrank, show ((α : ℂ) • ρ₁ + (1 - (α : ℂ)) • ρ₂) y =
          (α : ℂ) • ρ₁ y + (1 - (α : ℂ)) • ρ₂ y from rfl,
        inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re,
        Complex.zero_re] at hre
      have h1r : ((α : ℂ) * ⟪y, ρ₁ y⟫_ℂ).re = α * (⟪y, ρ₁ y⟫_ℂ).re := by
        rw [Complex.re_ofReal_mul]
      have h2r : (((1 - α : ℝ) : ℂ) * ⟪y, ρ₂ y⟫_ℂ).re = (1 - α) * (⟪y, ρ₂ y⟫_ℂ).re := by
        rw [Complex.re_ofReal_mul]
      have hcast : ((1 - α : ℝ) : ℂ) = (1 - (α : ℂ)) := by push_cast; rfl
      rw [← hcast] at hre
      rw [h1r, h2r] at hre
      exact hre.symm
    have hy1 : (⟪y, ρ₁ y⟫_ℂ).re = 0 := by
      have hn1 := h₁.re_inner_self_nonneg y
      have hn2 := h₂.re_inner_self_nonneg y
      nlinarith
    have h0 : 0 ≤ ρ₁ := ContinuousLinearMap.nonneg_iff_isPositive.mpr h₁.isPositive
    have hsq := ContinuousLinearMap.norm_posSqrt_apply_sq h0 y
    rw [RCLike.re_to_complex, ← inner_conj_symm, Complex.conj_re, hy1] at hsq
    have hsqrt : ρ₁.posSqrt y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [← ContinuousLinearMap.posSqrt_posSqrt_apply h0 y, hsqrt, map_zero]
  have hψ1 : (⟪ψ, ρ₁ ψ⟫_ℂ).re = 1 := by
    have hrank : (⟪ψ, InnerProductSpace.rankOne ℂ ψ ψ ψ⟫_ℂ).re = 1 := by
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_self_eq_ofReal_norm_sq, hψ]
      simp
    have hre := congrArg (fun T : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ ↦
      (⟪ψ, T ψ⟫_ℂ).re) heq
    rw [hrank, show ((α : ℂ) • ρ₁ + (1 - (α : ℂ)) • ρ₂) ψ =
        (α : ℂ) • ρ₁ ψ + (1 - (α : ℂ)) • ρ₂ ψ from rfl,
      inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re] at hre
    have h1r : ((α : ℂ) * ⟪ψ, ρ₁ ψ⟫_ℂ).re = α * (⟪ψ, ρ₁ ψ⟫_ℂ).re := Complex.re_ofReal_mul _ _
    have h2r : (((1 - α : ℝ) : ℂ) * ⟪ψ, ρ₂ ψ⟫_ℂ).re = (1 - α) * (⟪ψ, ρ₂ ψ⟫_ℂ).re :=
      Complex.re_ofReal_mul _ _
    have hcast : ((1 - α : ℝ) : ℂ) = (1 - (α : ℂ)) := by push_cast; rfl
    rw [← hcast] at hre
    rw [h1r, h2r] at hre
    have hle1 := h₁.re_inner_self_le_one hψ
    have hle2 := h₂.re_inner_self_le_one hψ
    nlinarith
  have hψ_im : (⟪ψ, ρ₁ ψ⟫_ℂ).im = 0 := by
    have hp := (ContinuousLinearMap.isPositive_iff_complex _).mp h₁.isPositive ψ
    have him := congrArg Complex.im hp.1
    simp only [RCLike.re_to_complex, Complex.ofReal_im] at him
    rw [← inner_conj_symm, Complex.conj_im] at him
    linarith
  have hψ_val : ⟪ψ, ρ₁ ψ⟫_ℂ = 1 := Complex.ext hψ1 hψ_im
  have hρ₁ψ : ρ₁ ψ = ψ := by
    let z : SymmetricFock.SymFock ℂ := ρ₁ ψ - ψ
    have hz_orth : ⟪ψ, z⟫_ℂ = 0 := by
      dsimp [z]
      rw [inner_sub_right, hψ_val, inner_self_eq_ofReal_norm_sq, hψ]
      simp
    have hzz : ⟪z, ρ₁ ψ⟫_ℂ = 0 := by
      have h0 : ⟪ψ, ρ₁ z⟫_ℂ = 0 := by rw [h1_ge0 z hz_orth, inner_zero_right]
      have hsa : (ρ₁ : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ).adjoint = ρ₁ :=
        h₁.isSelfAdjoint.adjoint_eq
      rw [← ContinuousLinearMap.adjoint_inner_left, hsa] at h0
      exact inner_eq_zero_symm.mp h0
    have hz_sq : ⟪z, z⟫_ℂ = 0 := by
      calc
        ⟪z, z⟫_ℂ = ⟪z, ρ₁ ψ⟫_ℂ - ⟪z, ψ⟫_ℂ := inner_sub_right _ _ _
        _ = 0 - 0 := by rw [hzz, inner_eq_zero_symm.mpr hz_orth]
        _ = 0 := sub_zero 0
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz_sq)
  refine ContinuousLinearMap.ext fun x ↦ ?_
  let y : SymmetricFock.SymFock ℂ := x - ⟪ψ, x⟫_ℂ • ψ
  have hy_orth : ⟪ψ, y⟫_ℂ = 0 := by
    dsimp [y]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_ofReal_norm_sq, hψ]
    simp
  have hx_eq : x = ⟪ψ, x⟫_ℂ • ψ + y := by dsimp [y]; abel
  rw [hx_eq, map_add, map_smul, h1_ge0 y hy_orth, add_zero, hρ₁ψ,
    InnerProductSpace.rankOne_apply]
  rw [← hx_eq]

/-- Pure quantum states `|ψ⟩⟨ψ|` (`‖ψ‖ = 1`) are extreme: they cannot be written as nontrivial
convex combinations of distinct quantum states (`submission.tex:218`). -/
theorem not_exists_convexCombo_rankOne_unit
    {ψ : SymmetricFock.SymFock ℂ} (hψ : ‖ψ‖ = 1)
    {ρ₁ ρ₂ : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    (h₁ : IsQuantumState ρ₁) (h₂ : IsQuantumState ρ₂)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (heq : InnerProductSpace.rankOne ℂ ψ ψ = (α : ℂ) • ρ₁ + (1 - α : ℂ) • ρ₂) :
    ρ₁ = ρ₂ := by
  have h1 := eq_rankOne_of_convexCombo hψ h₁ h₂ hα0 hα1 heq
  have heq' : InnerProductSpace.rankOne ℂ ψ ψ =
      ((1 - α : ℝ) : ℂ) • ρ₂ + (1 - ((1 - α : ℝ) : ℂ)) • ρ₁ := by
    rw [heq]
    have hcast : ((1 - α : ℝ) : ℂ) = (1 - (α : ℂ)) := by push_cast; rfl
    rw [hcast, sub_sub_cancel, add_comm]
  have h2 := eq_rankOne_of_convexCombo hψ h₂ h₁ (sub_pos.mpr hα1) (by linarith) heq'
  exact h1.trans h2.symm

end Papers.arxiv_2411_14043
