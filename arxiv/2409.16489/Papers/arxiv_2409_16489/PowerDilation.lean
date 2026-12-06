module

/-
Source paper attribution (adapted work):
This file is an AI-generated Lean 4 formalization adapted from "Forward Operator Monoids"
by Christopher Felder, arXiv:2409.16489 (v1), https://arxiv.org/abs/2409.16489.
Copyright (c) 2024 Christopher Felder. Source paper licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/; legal code:
https://creativecommons.org/licenses/by/4.0/legalcode, including the Section 5 disclaimer of
warranties). Modifications: translated and adapted into Lean 4 definitions and machine-checked
proofs; no endorsement by the author is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.Basic
public import Papers.arxiv_2409_16489.ForwardMonoid

/-!
# Nikolskii's Power Dilation Monoid on $H^2_0(\mathbb{D})$

Formalization of Subsection 5.1 (*The PDCP and Nikolskii's Shadow*) of C. Felder,
*Forward Operator Monoids* (`arXiv:2409.16489v1`).

Following Nikolskii's Hardy-space formulation of the Beurling–Wintner Periodic Dilation
Completeness Problem (PDCP), we construct the closed origin-vanishing Hardy Hilbert space
$$H^2_0(\mathbb{D}) := \{f \in H^2(\mathbb{D}) : f(0) = 0\}$$
with canonical Hilbert basis $(z^n)_{n \in \mathbb{N}_+}$ (`hardyZeroBasis`), restrict the
isometric power dilation operators $(T_n f)(z) = f(z^n)$ ($n \in \mathbb{N}_+$) to
$H^2_0(\mathbb{D})$ (`powerDilationZero`), and prove that
$\mathcal{T} = \{T_n : n \in \mathbb{N}_+\}$ (`powerDilationMonoid`) is a multiplicative forward
operator monoid on $H^2_0(\mathbb{D})$. We then establish:
- **Unique aleph vector**: $u(z) = z$ (`hardyZeroBasis 1`) is an aleph vector for $\mathcal{T}$,
  and every $\mathcal{T}$-aleph vector is a nonzero scalar multiple of $z$.
- **Nikolskii's binomial example**: for $d \ge 1$ and $\lambda \in \mathbb{C}$,
  $f_\lambda(z) = z(\lambda - z^d)$ is $\mathcal{T}$-cyclic if and only if $|\lambda| \ge 1$.
- **Pairwise-coprime inner series**: for any sequence $(p_j)_{j \ge 1}$ of pairwise coprime
  integers $p_j > 1$ and any nonzero $a \in \ell^2(\mathbb{N}_+)$, the series
  $f(z) = \sum_{j \ge 1} a_j z^{p_j} \in H^2_0(\mathbb{D})$ is $\mathcal{T}$-inner.

## Main declarations

All declarations live in the namespace `Papers.arxiv_2409_16489`:

- `hardyZeroSubmodule`, `HardyZeroSpace`, `hardyZeroBasis`: the closed subspace
  $H^2_0 \subseteq H^2$ of functions vanishing at $0$ and its $\mathbb{N}_+$-indexed
  Fourier/Taylor Hilbert basis.
- `powerDilationZero`, `powerDilationMonoid`, `isForwardOperatorMonoid_powerDilationMonoid`:
  Nikolskii's multiplicative power dilation forward operator monoid $\mathcal{T}$ on $H^2_0$.
- `isAlephFor_powerDilationMonoid_hardyZeroBasis_one`,
  `exists_ne_zero_smul_eq_of_isAlephFor_powerDilationMonoid`, `isAlephFor_powerDilationMonoid_iff`:
  uniqueness of the aleph vector $u(z) = z$ up to a nonzero scalar multiple.
- `nikolskiiBinomial`, `isCyclicFor_powerDilationMonoid_nikolskiiBinomial_iff`: cyclicity
  criterion $|\lambda| \ge 1$ for $f_\lambda(z) = z(\lambda - z^d)$ ($d \ge 1$).
- `coprimePowerSeries`, `inner_powerDilationZero_coprimePowerSeries_eq_zero`,
  `isInnerFor_powerDilationMonoid_coprimePowerSeries`: $\mathcal{T}$-innerness of
  $\sum_{j \ge 1} a_j z^{p_j}$ for pairwise coprime exponents $p_j > 1$.

## Source correspondence

- `arXiv:2409.16489v1`, Subsection 5.1 (lines 630–731):
  - $H^2_0$ and $\mathcal{T} = (T_n)_{n \ge 1}$ (lines 640–646): `hardyZeroSubmodule`,
    `HardyZeroSpace`, `hardyZeroBasis`, `powerDilationZero`, `powerDilationMonoid`,
    `isForwardOperatorMonoid_powerDilationMonoid`.
  - Proposition 5.2 (lines 657–669): `isCyclicFor_powerDilationMonoid_hardyZeroBasis_one`,
    `isInnerFor_powerDilationMonoid_hardyZeroBasis_one`,
    `isAlephFor_powerDilationMonoid_hardyZeroBasis_one`,
    `exists_ne_zero_smul_eq_of_isAlephFor_powerDilationMonoid`,
    `isAlephFor_powerDilationMonoid_iff`.
  - Proposition 5.3 (lines 676–702): `nikolskiiBinomial`, `diskFunction_nikolskiiBinomial`,
    `isCyclicFor_powerDilationMonoid_nikolskiiBinomial_iff`.
  - Proposition 5.4 (lines 714–728): `injective_of_gt_one_pairwise_coprime`, `coprimePowerSeries`,
    `hasSum_diskFunction_coprimePowerSeries`, `inner_powerDilationZero_coprimePowerSeries_eq_zero`,
    `isInnerFor_powerDilationMonoid_coprimePowerSeries`,
    `exists_coprimePowerSeries_isInnerFor_powerDilationMonoid`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Metric Set Submodule Topology
open TauCeti TauCeti.HardySpace PaperLib.HardySpace
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2409_16489

/-! ### The origin-vanishing Hardy Hilbert space $H^2_0$ -/

section HardyZeroSpace

/-- The closed submodule $H^2_0 = \{f \in H^2 : f(0) = 0\}$ of `TauCeti.HardySpace`, defined as
the orthogonal complement of the constant-mode line `ℂ ∙ hardyBasis 0`. -/
def hardyZeroSubmodule : Submodule ℂ HardySpace :=
  (ℂ ∙ hardyBasis 0)ᗮ

/-- Explicit definition of `hardyZeroSubmodule`. -/
theorem hardyZeroSubmodule_def : hardyZeroSubmodule = (ℂ ∙ hardyBasis 0)ᗮ := (rfl)

/-- Orthogonal-complement characterization of `hardyZeroSubmodule`. -/
theorem hardyZeroSubmodule_eq_orthogonal : hardyZeroSubmodule = (ℂ ∙ hardyBasis 0)ᗮ := (rfl)

/-- `hardyZeroSubmodule` is a closed subspace of `TauCeti.HardySpace`. -/
theorem isClosed_hardyZeroSubmodule : IsClosed (hardyZeroSubmodule : Set HardySpace) :=
  Submodule.isClosed_orthogonal _

/-- Characterization of `hardyZeroSubmodule` by vanishing of the `0`-th Hardy basis coordinate. -/
theorem mem_hardyZeroSubmodule_iff_repr_zero (f : HardySpace) :
    f ∈ hardyZeroSubmodule ↔ hardyBasis.repr f 0 = 0 := by
  rw [hardyZeroSubmodule_def, Submodule.mem_orthogonal_singleton_iff_inner_left,
    inner_eq_zero_symm, ← HilbertBasis.repr_apply_apply]

/-- Characterization of `hardyZeroSubmodule` by vanishing of its disk function at `0`. -/
@[simp, grind =]
theorem mem_hardyZeroSubmodule_iff (f : HardySpace) :
    f ∈ hardyZeroSubmodule ↔ f.diskFunction 0 = 0 := by
  rw [mem_hardyZeroSubmodule_iff_repr_zero, diskFunction_zero_eq_repr]

/-- The origin-vanishing Hardy Hilbert space $H^2_0(\mathbb{D}) = \{f \in H^2 : f(0) = 0\}$. -/
abbrev HardyZeroSpace : Type := ↥hardyZeroSubmodule

/-- `HardyZeroSpace` is a complete Hilbert space. -/
scoped instance instCompleteSpaceHardyZeroSpace : CompleteSpace HardyZeroSpace :=
  isClosed_hardyZeroSubmodule.completeSpace_coe

private lemma hardyBasis_mem_hardyZeroSubmodule_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    hardyBasis n ∈ hardyZeroSubmodule := by
  rw [mem_hardyZeroSubmodule_iff_repr_zero, HilbertBasis.repr_self, lp.single_apply,
    Pi.single_eq_of_ne hn.symm]

private def hardyZeroMode (n : ℕ+) : HardyZeroSpace :=
  ⟨hardyBasis (n : ℕ), hardyBasis_mem_hardyZeroSubmodule_of_ne_zero n.ne_zero⟩

private lemma orthonormal_hardyZeroMode : Orthonormal ℂ hardyZeroMode :=
  (hardyZeroSubmodule.subtypeₗᵢ.orthonormal_comp_iff).mp
    (hardyBasis.orthonormal.comp (fun n : ℕ+ ↦ (n : ℕ)) PNat.coe_injective)

/-- The `ℕ+`-indexed Fourier/Taylor Hilbert basis $(z^n)_{n \in \mathbb{N}_+}$ of
`HardyZeroSpace`. -/
def hardyZeroBasis : HilbertBasis ℕ+ ℂ HardyZeroSpace :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hardyZeroMode <| by
    refine le_antisymm ?_ bot_le
    intro x hx
    refine (Submodule.mem_bot ℂ).mpr <| Subtype.ext <| hardyBasis.repr.injective <| by
      ext k
      simp only [Submodule.coe_zero, map_zero, lp.coeFn_zero, Pi.zero_apply]
      rcases k with _ | m
      · exact (mem_hardyZeroSubmodule_iff_repr_zero x.1).mp x.2
      · let n : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
        have horth : ⟪hardyZeroMode n, x⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ x).mp hx (hardyZeroMode n)
            (Submodule.subset_span ⟨n, rfl⟩)
        rw [HilbertBasis.repr_apply_apply]
        exact horth

@[simp, grind =]
theorem coe_hardyZeroBasis (n : ℕ+) :
    ((hardyZeroBasis n : HardyZeroSpace) : HardySpace) = hardyBasis (n : ℕ) := by
  change (HilbertBasis.mkOfOrthogonalEqBot orthonormal_hardyZeroMode _ n : HardySpace) = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

@[simp, grind =]
theorem hardyZeroBasis_repr_apply (f : HardyZeroSpace) (n : ℕ+) :
    hardyZeroBasis.repr f n = hardyBasis.repr (f : HardySpace) (n : ℕ) := by
  rw [HilbertBasis.repr_apply_apply, ← hardyZeroSubmodule.subtypeₗᵢ.inner_map_map,
    Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, coe_hardyZeroBasis,
    ← HilbertBasis.repr_apply_apply]
  rfl

/-- `HardyZeroSpace` is nontrivial (witnessed by `hardyZeroBasis 1`). -/
scoped instance instNontrivialHardyZeroSpace : Nontrivial HardyZeroSpace :=
  ⟨⟨hardyZeroBasis 1, 0,
    norm_ne_zero_iff.mp (by rw [hardyZeroBasis.orthonormal.1 1]; exact one_ne_zero)⟩⟩

/-- `HardyZeroSpace` is a separable Hilbert space. -/
scoped instance instSeparableSpaceHardyZeroSpace :
    TopologicalSpace.SeparableSpace HardyZeroSpace := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hS : TopologicalSpace.IsSeparable
      (⋃ n : ℕ+, Set.range (fun c : ℂ ↦ c • hardyZeroBasis n)) :=
    .iUnion fun n ↦ TopologicalSpace.isSeparable_range (continuous_id.smul continuous_const)
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (hardyZeroBasis.hasSum_repr f) (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨n, _, rfl⟩)

/-- `HardyZeroSpace` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_hardyZeroSpace : ¬ FiniteDimensional ℂ HardyZeroSpace :=
  fun _ ↦ Infinite.not_finite hardyZeroBasis.orthonormal.linearIndependent.finite

private lemma inner_hardyZeroBasis (m n : ℕ+) :
    ⟪hardyZeroBasis m, hardyZeroBasis n⟫_ℂ = if m = n then 1 else 0 :=
  orthonormal_iff_ite.mp hardyZeroBasis.orthonormal m n

end HardyZeroSpace

/-! ### Nikolskii's power dilation forward operator monoid $\mathcal{T}$ on $H^2_0$ -/

section PowerDilationZero

/-- Every power dilation operator `powerDilation n` preserves `hardyZeroSubmodule`. -/
theorem powerDilation_mem_hardyZeroSubmodule (n : ℕ+) {f : HardySpace}
    (hf : f ∈ hardyZeroSubmodule) : powerDilation n f ∈ hardyZeroSubmodule := by
  rw [mem_hardyZeroSubmodule_iff_repr_zero] at hf ⊢
  simp [hf]

/-- Restriction of the $n$-th power dilation operator $(T_n f)(z) = f(z^n)$ ($n \in \mathbb{N}_+$)
to the origin-vanishing Hardy space `HardyZeroSpace`. -/
def powerDilationZero (n : ℕ+) : HardyZeroSpace →L[ℂ] HardyZeroSpace where
  toLinearMap :=
    ((powerDilation n).comp hardyZeroSubmodule.subtypeL).toLinearMap.codRestrict
      hardyZeroSubmodule fun f ↦ powerDilation_mem_hardyZeroSubmodule n f.2
  cont := ((powerDilation n).continuous.comp continuous_subtype_val).subtype_mk _

/-- Explicit subtype formula for `powerDilationZero`. -/
theorem powerDilationZero_def (n : ℕ+) (f : HardyZeroSpace) :
    powerDilationZero n f =
      ⟨powerDilation n (f : HardySpace), powerDilation_mem_hardyZeroSubmodule n f.2⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_powerDilationZero_apply (n : ℕ+) (f : HardyZeroSpace) :
    ((powerDilationZero n f : HardyZeroSpace) : HardySpace) = powerDilation n (f : HardySpace) :=
  (rfl)

@[simp, grind =]
theorem powerDilationZero_hardyZeroBasis (n m : ℕ+) :
    powerDilationZero n (hardyZeroBasis m) = hardyZeroBasis (n * m) := by
  apply Subtype.ext
  simp [PNat.mul_coe]

/-- On the open unit disc, `powerDilationZero n` acts by composing the disk function with
$z \mapsto z^n$. -/
theorem diskFunction_powerDilationZero (n : ℕ+) (f : HardyZeroSpace) {z : ℂ} (hz : ‖z‖ < 1) :
    ((powerDilationZero n f : HardyZeroSpace) : HardySpace).diskFunction z =
      (f : HardySpace).diskFunction (z ^ (n : ℕ)) := by
  rw [coe_powerDilationZero_apply, diskFunction_powerDilation n (f : HardySpace) hz]

/-- Every restricted power dilation `powerDilationZero n` preserves the `HardyZeroSpace` norm. -/
theorem norm_powerDilationZero_apply (n : ℕ+) (f : HardyZeroSpace) :
    ‖powerDilationZero n f‖ = ‖f‖ := by
  rw [← Submodule.norm_coe, coe_powerDilationZero_apply, norm_powerDilation_apply,
    Submodule.norm_coe]

@[simp]
theorem powerDilationZero_one :
    powerDilationZero 1 = (1 : HardyZeroSpace →L[ℂ] HardyZeroSpace) :=
  ContinuousLinearMap.ext fun f ↦ Subtype.ext (by simp)

/-- Multiplicative monoid law `T_{mn} = T_m T_n` for `powerDilationZero`. -/
theorem powerDilationZero_mul (m n : ℕ+) :
    powerDilationZero (m * n) = powerDilationZero m * powerDilationZero n :=
  ContinuousLinearMap.ext fun f ↦ Subtype.ext (by simp [powerDilation_mul])

/-- The family `n ↦ powerDilationZero n` on `ℕ+` is injective. -/
theorem powerDilationZero_injective : Function.Injective powerDilationZero := by
  intro m n hmn
  have h1 := DFunLike.congr_fun hmn (hardyZeroBasis 1)
  rw [powerDilationZero_hardyZeroBasis, powerDilationZero_hardyZeroBasis, mul_one, mul_one] at h1
  exact hardyZeroBasis.orthonormal.linearIndependent.injective h1

/-- Nikolskii's multiplicative power dilation operator monoid
$\mathcal{T} = \{T_n : n \in \mathbb{N}_+\}$ on `HardyZeroSpace`. -/
def powerDilationMonoid : Set (HardyZeroSpace →L[ℂ] HardyZeroSpace) :=
  Set.range powerDilationZero

/-- Explicit range formula for `powerDilationMonoid`. -/
theorem powerDilationMonoid_def : powerDilationMonoid = Set.range powerDilationZero := (rfl)

/-- `powerDilationMonoid` is a forward operator monoid on `HardyZeroSpace`. -/
theorem isForwardOperatorMonoid_powerDilationMonoid :
    IsForwardOperatorMonoid powerDilationMonoid :=
  isForwardOperatorMonoid_range_pnat
    powerDilationZero_one powerDilationZero_mul powerDilationZero_injective

end PowerDilationZero

/-! ### Unique aleph vector $u(z) = z$ for $\mathcal{T}$ on $H^2_0$ -/

section AlephVector

/-- The disk function of `hardyZeroBasis 1` is the coordinate function $u(z) = z$. -/
theorem diskFunction_hardyZeroBasis_one (z : ℂ) :
    ((hardyZeroBasis 1 : HardyZeroSpace) : HardySpace).diskFunction z = z := by
  simp

/-- The identity monomial `hardyZeroBasis 1` ($u(z) = z$) is cyclic for `powerDilationMonoid`. -/
theorem isCyclicFor_powerDilationMonoid_hardyZeroBasis_one :
    IsCyclicFor powerDilationMonoid (hardyZeroBasis 1) := by
  rw [isCyclicFor_iff_invariantSubspace_eq_top]
  refine top_unique ?_
  rw [← hardyZeroBasis.dense_span]
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_invariantSubspace _ _)
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  have hn : hardyZeroBasis n = powerDilationZero n (hardyZeroBasis 1) := by simp
  rw [hn]
  exact mem_invariantSubspace_apply
    (⟨n, rfl⟩ : powerDilationZero n ∈ powerDilationMonoid) (hardyZeroBasis 1)

/-- The identity monomial `hardyZeroBasis 1` ($u(z) = z$) is inner for `powerDilationMonoid`. -/
theorem isInnerFor_powerDilationMonoid_hardyZeroBasis_one :
    IsInnerFor powerDilationMonoid (hardyZeroBasis 1) := by
  have h1_ne : hardyZeroBasis 1 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hardyZeroBasis.orthonormal.1 1]; exact one_ne_zero)
  refine isInnerFor_iff.mpr ⟨h1_ne, ?_⟩
  rintro _ ⟨n, rfl⟩ hn1
  have hne : n ≠ 1 := fun h ↦ hn1 (by rw [h, powerDilationZero_one])
  rw [powerDilationZero_hardyZeroBasis, mul_one]
  exact hardyZeroBasis.orthonormal.2 hne

/-- The identity monomial `hardyZeroBasis 1` ($u(z) = z$) is an aleph vector for
`powerDilationMonoid`. -/
theorem isAlephFor_powerDilationMonoid_hardyZeroBasis_one :
    IsAlephFor powerDilationMonoid (hardyZeroBasis 1) :=
  isAlephFor_iff.mpr
    ⟨isCyclicFor_powerDilationMonoid_hardyZeroBasis_one,
     isInnerFor_powerDilationMonoid_hardyZeroBasis_one⟩

/-- Up to a nonzero complex scalar multiple, `hardyZeroBasis 1` ($u(z) = z$) is the unique aleph
vector for `powerDilationMonoid` on `HardyZeroSpace`. -/
theorem exists_ne_zero_smul_eq_of_isAlephFor_powerDilationMonoid {u : HardyZeroSpace}
    (hu : IsAlephFor powerDilationMonoid u) :
    ∃ c : ℂ, c ≠ 0 ∧ u = c • hardyZeroBasis 1 :=
  isForwardOperatorMonoid_powerDilationMonoid.exists_ne_zero_smul_eq_of_isAlephFor
    hu isAlephFor_powerDilationMonoid_hardyZeroBasis_one

/-- Complete characterization of aleph vectors for `powerDilationMonoid`: a vector in
`HardyZeroSpace` is $\mathcal{T}$-aleph if and only if it is a nonzero scalar multiple of
`hardyZeroBasis 1`. -/
theorem isAlephFor_powerDilationMonoid_iff {u : HardyZeroSpace} :
    IsAlephFor powerDilationMonoid u ↔
      ∃ c : ℂ, c ≠ 0 ∧ u = c • hardyZeroBasis 1 := by
  refine ⟨exists_ne_zero_smul_eq_of_isAlephFor_powerDilationMonoid, ?_⟩
  rintro ⟨c, hc, rfl⟩
  have he1 := isAlephFor_powerDilationMonoid_hardyZeroBasis_one
  refine isAlephFor_iff.mpr ⟨?_, ?_⟩
  · rw [isCyclicFor_iff_invariantSubspace_eq_top]
    refine top_unique ?_
    rw [← he1.isCyclicFor.invariantSubspace_eq_top]
    refine invariantSubspace_le_of_mem isForwardOperatorMonoid_powerDilationMonoid ?_
    have hmem0 : c • hardyZeroBasis 1 ∈
        invariantSubspace powerDilationMonoid (c • hardyZeroBasis 1) :=
      mem_invariantSubspace_self
        isForwardOperatorMonoid_powerDilationMonoid.one_mem (c • hardyZeroBasis 1)
    have hc_mem := Submodule.smul_mem _ c⁻¹ hmem0
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hc_mem
  · refine isInnerFor_iff.mpr ⟨smul_ne_zero hc he1.ne_zero, fun T hT hT1 ↦ ?_⟩
    rw [map_smul, inner_smul_left, inner_smul_right, he1.isInnerFor.inner_left_eq_zero hT hT1,
      mul_zero, mul_zero]

end AlephVector

/-! ### Nikolskii's binomial example $f_\lambda(z) = z(\lambda - z^d)$ -/

section NikolskiiBinomial

/-- Nikolskii's binomial vector $f_\lambda(z) = \lambda z - z^{d+1} = z(\lambda - z^d)$ in
`HardyZeroSpace`. -/
def nikolskiiBinomial (d : ℕ) (lam : ℂ) : HardyZeroSpace :=
  lam • hardyZeroBasis 1 - hardyZeroBasis (show ℕ+ from ⟨d + 1, Nat.succ_pos d⟩)

/-- Explicit formula for `nikolskiiBinomial`. -/
theorem nikolskiiBinomial_def (d : ℕ) (lam : ℂ) :
    nikolskiiBinomial d lam =
      lam • hardyZeroBasis 1 - hardyZeroBasis (show ℕ+ from ⟨d + 1, Nat.succ_pos d⟩) :=
  (rfl)

/-- On the open unit disc, the disk function of `nikolskiiBinomial d lam` is
$z(\lambda - z^d)$. -/
theorem diskFunction_nikolskiiBinomial (d : ℕ) (lam : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ((nikolskiiBinomial d lam : HardyZeroSpace) : HardySpace).diskFunction z =
      z * (lam - z ^ d) := by
  let q : ℕ+ := ⟨d + 1, Nat.succ_pos d⟩
  have hcoe : ((nikolskiiBinomial d lam : HardyZeroSpace) : HardySpace) =
      lam • hardyBasis 1 + (-1 : ℂ) • hardyBasis (d + 1) := by
    change ((lam • hardyZeroBasis 1 - hardyZeroBasis q : HardyZeroSpace) : HardySpace) = _
    rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, coe_hardyZeroBasis, coe_hardyZeroBasis,
      sub_eq_add_neg, neg_one_smul]
    rfl
  rw [hcoe, diskFunction_add _ _ hz, diskFunction_smul, diskFunction_smul,
    diskFunction_hardyBasis, diskFunction_hardyBasis, pow_one, pow_succ]
  ring

private lemma inner_powerDilationZero_nikolskiiBinomial (d : ℕ) (lam : ℂ) (j : ℕ+)
    (g : HardyZeroSpace) :
    ⟪powerDilationZero j (nikolskiiBinomial d lam), g⟫_ℂ =
      starRingEnd ℂ lam * hardyZeroBasis.repr g j -
        hardyZeroBasis.repr g ((show ℕ+ from ⟨d + 1, Nat.succ_pos d⟩) * j) := by
  let q : ℕ+ := ⟨d + 1, Nat.succ_pos d⟩
  change ⟪powerDilationZero j (lam • hardyZeroBasis 1 - hardyZeroBasis q), g⟫_ℂ =
    starRingEnd ℂ lam * hardyZeroBasis.repr g j - hardyZeroBasis.repr g (q * j)
  rw [map_sub, map_smul, powerDilationZero_hardyZeroBasis,
    powerDilationZero_hardyZeroBasis, mul_one, mul_comm j q,
    inner_sub_left, inner_smul_left, ← HilbertBasis.repr_apply_apply,
    ← HilbertBasis.repr_apply_apply]

/-- For every integer $d \ge 1$ and scalar $\lambda \in \mathbb{C}$, Nikolskii's binomial
$f_\lambda(z) = z(\lambda - z^d)$ is cyclic for `powerDilationMonoid` if and only if
$1 \le \|\lambda\|$. -/
theorem isCyclicFor_powerDilationMonoid_nikolskiiBinomial_iff {d : ℕ} (hd : 1 ≤ d) (lam : ℂ) :
    IsCyclicFor powerDilationMonoid (nikolskiiBinomial d lam) ↔
      1 ≤ ‖lam‖ := by
  let q : ℕ+ := ⟨d + 1, Nat.succ_pos d⟩
  have hq2 : 2 ≤ (q : ℕ) := by change 2 ≤ d + 1; omega
  constructor
  · intro hcyc
    by_contra hlt
    push Not at hlt
    let pm : ℕ → ℕ+ := fun m ↦ q ^ m
    have hpm_inj : Function.Injective pm := fun m₁ m₂ h ↦ by
      have h' : ((q ^ m₁ : ℕ+) : ℕ) = ((q ^ m₂ : ℕ+) : ℕ) := congrArg Subtype.val h
      rw [PNat.pow_coe, PNat.pow_coe] at h'
      exact Nat.pow_right_injective hq2 h'
    have hsum_norm : Summable (fun m : ℕ ↦
        ‖((starRingEnd ℂ lam) ^ m) • hardyZeroBasis (pm m)‖) := by
      have hgeom : Summable (fun m : ℕ ↦ ‖lam‖ ^ m) :=
        summable_geometric_of_lt_one (norm_nonneg lam) hlt
      refine hgeom.congr fun m ↦ ?_
      rw [norm_smul, norm_pow, Complex.norm_conj, hardyZeroBasis.orthonormal.1 (pm m), mul_one]
    have hsum : Summable (fun m : ℕ ↦ ((starRingEnd ℂ lam) ^ m) • hardyZeroBasis (pm m)) :=
      hsum_norm.of_norm
    let g : HardyZeroSpace := ∑' m : ℕ, ((starRingEnd ℂ lam) ^ m) • hardyZeroBasis (pm m)
    have hg_repr (k : ℕ+) : hardyZeroBasis.repr g k =
        ∑' m : ℕ, (starRingEnd ℂ lam) ^ m * (if k = pm m then (1 : ℂ) else 0) := by
      rw [HilbertBasis.repr_apply_apply]
      have hmap := ((innerSL ℂ (hardyZeroBasis k)).map_tsum hsum)
      dsimp only [innerSL_apply_apply] at hmap
      rw [hmap]
      refine tsum_congr fun m ↦ ?_
      rw [inner_smul_right, inner_hardyZeroBasis]
    have hg_ne : g ≠ 0 := by
      intro hg0
      have h1 : hardyZeroBasis.repr g (pm 0) = 0 := by rw [hg0, map_zero, lp.coeFn_zero]; rfl
      rw [hg_repr (pm 0), tsum_eq_single 0] at h1
      · simp at h1
      · intro m hm0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (hpm_inj h.symm) hm0, mul_zero]
    have horth_all (j : ℕ+) : ⟪powerDilationZero j (nikolskiiBinomial d lam), g⟫_ℂ = 0 := by
      rw [inner_powerDilationZero_nikolskiiBinomial]
      change starRingEnd ℂ lam * hardyZeroBasis.repr g j - hardyZeroBasis.repr g (q * j) = 0
      by_cases hj : ∃ r : ℕ, j = pm r
      · obtain ⟨r, rfl⟩ := hj
        have hqr : q * pm r = pm (r + 1) := by
          dsimp only [pm]; rw [pow_succ']
        have hr1 : hardyZeroBasis.repr g (pm r) = (starRingEnd ℂ lam) ^ r := by
          rw [hg_repr, tsum_eq_single r]
          · simp
          · intro m hmr
            rw [ite_eq_right_iff.mpr fun h ↦ absurd (hpm_inj h).symm hmr, mul_zero]
        have hr2 : hardyZeroBasis.repr g (pm (r + 1)) = (starRingEnd ℂ lam) ^ (r + 1) := by
          rw [hg_repr, tsum_eq_single (r + 1)]
          · simp
          · intro m hmr
            rw [ite_eq_right_iff.mpr fun h ↦ absurd (hpm_inj h).symm hmr, mul_zero]
        rw [hqr, hr1, hr2, pow_succ']
        ring
      · push Not at hj
        have hqj : ∀ m : ℕ, q * j ≠ pm m := by
          intro m heq
          rcases m with _ | r
          · have hq1 : q = 1 := (mul_eq_one_iff_of_isStrictCommMonoid.mp heq).1
            have hq1_val : (q : ℕ) = 1 := congrArg Subtype.val hq1
            omega
          · have hjr : j = pm r := mul_left_cancel (heq.trans (pow_succ' q r))
            exact hj r hjr
        have hr1 : hardyZeroBasis.repr g j = 0 := by
          rw [hg_repr]
          refine (tsum_congr fun m ↦ ?_).trans tsum_zero
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hj m), mul_zero]
        have hr2 : hardyZeroBasis.repr g (q * j) = 0 := by
          rw [hg_repr]
          refine (tsum_congr fun m ↦ ?_).trans tsum_zero
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hqj m), mul_zero]
        rw [hr1, hr2, mul_zero, sub_zero]
    let φ : HardyZeroSpace →L[ℂ] ℂ := innerSL ℂ g
    have hle : invariantSubspace powerDilationMonoid (nikolskiiBinomial d lam) ≤ φ.ker := by
      rw [invariantSubspace_def]
      refine Submodule.topologicalClosure_minimal _ ?_ φ.isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact inner_eq_zero_symm.mp (horth_all j)
    have hg_ker : g ∈ φ.ker := by
      rw [hcyc.invariantSubspace_eq_top] at hle
      exact hle trivial
    exact hg_ne (inner_self_eq_zero.mp hg_ker)
  · intro hlam
    rw [isCyclicFor_iff_invariantSubspace_eq_top]
    set M := invariantSubspace powerDilationMonoid (nikolskiiBinomial d lam)
    suffices h_orth : Mᗮ = ⊥ by
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hs := Submodule.starProjection_add_starProjection_orthogonal (K := M) x
      have h0 : Mᗮ.starProjection x = 0 := by
        have hm : Mᗮ.starProjection x ∈ (⊥ : Submodule ℂ HardyZeroSpace) :=
          h_orth ▸ Submodule.starProjection_apply_mem Mᗮ x
        exact (Submodule.mem_bot ℂ).mp hm
      rw [h0, add_zero] at hs
      exact hs ▸ Submodule.starProjection_apply_mem M x
    refine eq_bot_iff.mpr fun g hg ↦ (Submodule.mem_bot ℂ).mpr ?_
    have hrec (j : ℕ+) :
        hardyZeroBasis.repr g (q * j) = starRingEnd ℂ lam * hardyZeroBasis.repr g j := by
      have hmem : powerDilationZero j (nikolskiiBinomial d lam) ∈ M :=
        mem_invariantSubspace_apply
          (⟨j, rfl⟩ : powerDilationZero j ∈ powerDilationMonoid) _
      have horth : ⟪powerDilationZero j (nikolskiiBinomial d lam), g⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal M g).mp hg _ hmem
      rw [inner_powerDilationZero_nikolskiiBinomial] at horth
      exact (sub_eq_zero.mp horth).symm
    have hpow_rec (j : ℕ+) : ∀ m : ℕ,
        hardyZeroBasis.repr g (q ^ m * j) =
          (starRingEnd ℂ lam) ^ m * hardyZeroBasis.repr g j :=
      Nat.rec (by simp) fun m ih ↦ by
        rw [pow_succ', mul_assoc, hrec (q ^ m * j), ih, pow_succ', mul_assoc]
    have hsum_all : Summable (fun k : ℕ+ ↦ ‖hardyZeroBasis.repr g k‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (hardyZeroBasis.repr g)).summable (by norm_num)
    refine hardyZeroBasis.repr.injective <| by
      ext j
      simp only [map_zero, lp.coeFn_zero, Pi.zero_apply]
      have hinj : Function.Injective (fun m : ℕ ↦ q ^ m * j) := fun m₁ m₂ h ↦ by
        have hpow_eq : q ^ m₁ = q ^ m₂ := mul_right_cancel h
        have h' : ((q ^ m₁ : ℕ+) : ℕ) = ((q ^ m₂ : ℕ+) : ℕ) := congrArg Subtype.val hpow_eq
        rw [PNat.pow_coe, PNat.pow_coe] at h'
        exact Nat.pow_right_injective hq2 h'
      have hsub_sum : Summable (fun m : ℕ ↦ ‖hardyZeroBasis.repr g (q ^ m * j)‖ ^ 2) :=
        hsum_all.comp_injective hinj
      have htend := hsub_sum.tendsto_atTop_zero
      have hle_m (m : ℕ) :
          ‖hardyZeroBasis.repr g j‖ ^ 2 ≤ ‖hardyZeroBasis.repr g (q ^ m * j)‖ ^ 2 := by
        rw [hpow_rec j m, norm_mul, norm_pow, Complex.norm_conj, mul_pow]
        have h1 : 1 ≤ (‖lam‖ ^ 2) ^ m := one_le_pow₀ (by nlinarith)
        rw [← pow_mul, mul_comm 2 m, pow_mul] at h1
        nlinarith [sq_nonneg ‖hardyZeroBasis.repr g j‖]
      have hsq0 : ‖hardyZeroBasis.repr g j‖ ^ 2 ≤ 0 :=
        ge_of_tendsto' htend hle_m
      have hn0 : ‖hardyZeroBasis.repr g j‖ = 0 := by
        nlinarith [sq_nonneg ‖hardyZeroBasis.repr g j‖, norm_nonneg (hardyZeroBasis.repr g j)]
      exact norm_eq_zero.mp hn0

end NikolskiiBinomial

/-! ### Pairwise-coprime inner power series $\sum_{j \ge 1} a_j z^{p_j}$ -/

section CoprimePowerSeries

/-- Any sequence `p : ℕ+ → ℕ` of pairwise coprime integers strictly greater than `1` is
injective. -/
theorem injective_of_gt_one_pairwise_coprime {p : ℕ+ → ℕ}
    (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k))) :
    Function.Injective p := by
  intro j k hjk
  by_contra hne
  have hcop : Nat.Coprime (p j) (p k) := hp_coprime hne
  rw [← hjk, Nat.coprime_self] at hcop
  have hgt := hp_gt j
  omega

private def coprimePnat (p : ℕ+ → ℕ) (hp_gt : ∀ j : ℕ+, 1 < p j) (j : ℕ+) : ℕ+ :=
  ⟨p j, lt_trans zero_lt_one (hp_gt j)⟩

private lemma coprimePnat_injective {p : ℕ+ → ℕ} (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k))) :
    Function.Injective (coprimePnat p hp_gt) := fun _ _ h ↦
  injective_of_gt_one_pairwise_coprime hp_gt hp_coprime (congrArg Subtype.val h)

private def coprimeCoeffFn (p : ℕ+ → ℕ) (hp_gt : ∀ j : ℕ+, 1 < p j)
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) (k : ℕ+) : ℂ := by
  classical
  exact if h : ∃ j : ℕ+, coprimePnat p hp_gt j = k then a h.choose else 0

private lemma coprimeCoeffFn_apply_coprimePnat {p : ℕ+ → ℕ} (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) (j : ℕ+) :
    coprimeCoeffFn p hp_gt a (coprimePnat p hp_gt j) = a j := by
  classical
  unfold coprimeCoeffFn
  split_ifs with h
  · exact congrArg (fun i ↦ a i) (coprimePnat_injective hp_gt hp_coprime h.choose_spec)
  · exact absurd ⟨j, rfl⟩ h

private lemma coprimeCoeffFn_eq_zero_of_forall_ne {p : ℕ+ → ℕ} (hp_gt : ∀ j : ℕ+, 1 < p j)
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) {k : ℕ+} (hk : ∀ j : ℕ+, coprimePnat p hp_gt j ≠ k) :
    coprimeCoeffFn p hp_gt a k = 0 := by
  classical
  unfold coprimeCoeffFn
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact absurd hj (hk j)
  · rfl

private lemma hasSum_coprimeCoeffFn_norm_sq {p : ℕ+ → ℕ} (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    HasSum (fun k : ℕ+ ↦ ‖coprimeCoeffFn p hp_gt a k‖ ^ (2 : ℝ)) (‖a‖ ^ (2 : ℝ)) := by
  have ha : HasSum (fun j : ℕ+ ↦ ‖a j‖ ^ (2 : ℝ)) (‖a‖ ^ (2 : ℝ)) := by
    have hsum := (lp.memℓp a).summable (by norm_num)
    have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) a
    simp only [ENNReal.toReal_ofNat] at hsum hnorm
    rw [hnorm]
    exact hsum.hasSum
  refine ((coprimePnat_injective hp_gt hp_coprime).hasSum_iff ?_).mp ?_
  · intro k hk
    rw [coprimeCoeffFn_eq_zero_of_forall_ne hp_gt a fun j hj ↦ hk ⟨j, hj⟩]
    simp
  · refine ha.congr_fun fun j ↦ ?_
    simp [Function.comp_apply, coprimeCoeffFn_apply_coprimePnat hp_gt hp_coprime a j]

private def coprimeCoeffLp (p : ℕ+ → ℕ) (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) : lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  ⟨coprimeCoeffFn p hp_gt a,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat] using
      (hasSum_coprimeCoeffFn_norm_sq hp_gt hp_coprime a).summable)⟩

/-- The Hardy-space power series $f(z) = \sum_{j \ge 1} a_j z^{p_j} \in H^2_0(\mathbb{D})$
associated to a pairwise-coprime sequence `p : ℕ+ → ℕ` with `1 < p j` and an $\ell^2$ coefficient
sequence `a : lp (fun _ : ℕ+ ↦ ℂ) 2`. -/
def coprimePowerSeries (p : ℕ+ → ℕ) (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) : HardyZeroSpace :=
  hardyZeroBasis.repr.symm (coprimeCoeffLp p hp_gt hp_coprime a)

/-- Unconditional series convergence of $\sum_{j \ge 1} a_j e_{p_j}$ to `coprimePowerSeries` in
`HardyZeroSpace`. -/
theorem hasSum_coprimePowerSeries {p : ℕ+ → ℕ} (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    HasSum (fun j : ℕ+ ↦ a j • hardyZeroBasis (⟨p j, lt_trans zero_lt_one (hp_gt j)⟩ : ℕ+))
      (coprimePowerSeries p hp_gt hp_coprime a) := by
  have hfull := hardyZeroBasis.hasSum_repr_symm (coprimeCoeffLp p hp_gt hp_coprime a)
  have hcomp := ((coprimePnat_injective hp_gt hp_coprime).hasSum_iff ?_).mpr hfull
  · refine hcomp.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply, coprimeCoeffLp]
    rw [coprimeCoeffFn_apply_coprimePnat hp_gt hp_coprime a j]
    rfl
  · intro k hk
    have h0 : (coprimeCoeffLp p hp_gt hp_coprime a) k = 0 :=
      coprimeCoeffFn_eq_zero_of_forall_ne hp_gt a fun j hj ↦ hk ⟨j, hj⟩
    rw [h0, zero_smul]

/-- Explicit `tsum` formula for `coprimePowerSeries`. -/
theorem coprimePowerSeries_eq_tsum (p : ℕ+ → ℕ) (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    coprimePowerSeries p hp_gt hp_coprime a =
      ∑' j : ℕ+, a j • hardyZeroBasis (⟨p j, lt_trans zero_lt_one (hp_gt j)⟩ : ℕ+) :=
  (hasSum_coprimePowerSeries hp_gt hp_coprime a).tsum_eq.symm

/-- Isometric norm identity `‖coprimePowerSeries p hp_gt hp_coprime a‖ = ‖a‖`. -/
theorem norm_coprimePowerSeries (p : ℕ+ → ℕ) (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    ‖coprimePowerSeries p hp_gt hp_coprime a‖ = ‖a‖ := by
  rw [coprimePowerSeries, LinearIsometryEquiv.norm_map]
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (coprimeCoeffLp p hp_gt hp_coprime a)
  simp only [ENNReal.toReal_ofNat, coprimeCoeffLp] at h1
  rw [(hasSum_coprimeCoeffFn_norm_sq hp_gt hp_coprime a).tsum_eq] at h1
  exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℝ) ≠ 0)).mp h1

/-- On the open unit disc, the disk function of `coprimePowerSeries` has power series expansion
$\sum_{j \ge 1} a_j z^{p_j}$. -/
theorem hasSum_diskFunction_coprimePowerSeries {p : ℕ+ → ℕ} (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ+ ↦ a j * z ^ p j)
      (((coprimePowerSeries p hp_gt hp_coprime a : HardyZeroSpace) :
        HardySpace).diskFunction z) := by
  set f := coprimePowerSeries p hp_gt hp_coprime a
  have hf_sum := (f : HardySpace).hasSum_diskFunction hz
  have hinj : Function.Injective p := injective_of_gt_one_pairwise_coprime hp_gt hp_coprime
  have hcomp := (hinj.hasSum_iff ?_).mpr hf_sum
  · refine hcomp.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← hardyBasis_repr]
    have hcoeff : hardyBasis.repr (f : HardySpace) (p j) = a j := by
      change hardyBasis.repr (f : HardySpace) ((coprimePnat p hp_gt j : ℕ+) : ℕ) = a j
      rw [← hardyZeroBasis_repr_apply,
        show hardyZeroBasis.repr f = coprimeCoeffLp p hp_gt hp_coprime a
          from hardyZeroBasis.repr.apply_symm_apply _]
      exact coprimeCoeffFn_apply_coprimePnat hp_gt hp_coprime a j
    rw [hcoeff]
  · intro m hm
    rw [← hardyBasis_repr]
    rcases m with _ | n
    · rw [(mem_hardyZeroSubmodule_iff_repr_zero (f : HardySpace)).mp f.2, zero_mul]
    · let k : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      change hardyBasis.repr (f : HardySpace) (k : ℕ) * z ^ (n + 1) = 0
      rw [← hardyZeroBasis_repr_apply,
        show hardyZeroBasis.repr f = coprimeCoeffLp p hp_gt hp_coprime a
          from hardyZeroBasis.repr.apply_symm_apply _]
      have h0 : (coprimeCoeffLp p hp_gt hp_coprime a) k = 0 :=
        coprimeCoeffFn_eq_zero_of_forall_ne hp_gt a fun j hj ↦
          hm ⟨j, congrArg Subtype.val hj⟩
      rw [h0, zero_mul]

/-- Orthogonality of `powerDilationZero n` translates (`n ≠ 1`) of `coprimePowerSeries` due to
disjoint Fourier supports of pairwise coprime exponents `p j > 1`. -/
theorem inner_powerDilationZero_coprimePowerSeries_eq_zero {p : ℕ+ → ℕ}
    (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) {n : ℕ+} (hn : n ≠ 1) :
    ⟪powerDilationZero n (coprimePowerSeries p hp_gt hp_coprime a),
      coprimePowerSeries p hp_gt hp_coprime a⟫_ℂ = 0 := by
  set f := coprimePowerSeries p hp_gt hp_coprime a
  have hTn_sum := (hasSum_coprimePowerSeries hp_gt hp_coprime a).mapL (powerDilationZero n)
  have hinner_sum := hTn_sum.mapL (innerSL ℂ f)
  have hzero : HasSum (fun _ : ℕ+ ↦ (0 : ℂ)) ⟪f, powerDilationZero n f⟫_ℂ := by
    refine (hinner_sum.congr_fun fun j ↦ ?_)
    let pj : ℕ+ := ⟨p j, lt_trans zero_lt_one (hp_gt j)⟩
    symm
    change ⟪f, powerDilationZero n (a j • hardyZeroBasis pj)⟫_ℂ = 0
    rw [map_smul, powerDilationZero_hardyZeroBasis, inner_smul_right, ← inner_conj_symm,
      ← HilbertBasis.repr_apply_apply,
      show hardyZeroBasis.repr f = coprimeCoeffLp p hp_gt hp_coprime a
        from hardyZeroBasis.repr.apply_symm_apply _]
    have h0 : (coprimeCoeffLp p hp_gt hp_coprime a) (n * pj) = 0 := by
      refine coprimeCoeffFn_eq_zero_of_forall_ne hp_gt a fun k hk ↦ ?_
      have hval : p k = (n : ℕ) * p j := congrArg Subtype.val hk
      by_cases hkj : k = j
      · subst hkj
        have hn1 : (n : ℕ) = 1 := by
          have hpj : 0 < p k := lt_trans zero_lt_one (hp_gt k)
          nlinarith
        exact hn (PNat.eq hn1)
      · have hdvd : p j ∣ p k := ⟨(n : ℕ), hval.trans (mul_comm _ _)⟩
        have hgcd : Nat.gcd (p j) (p k) = p j := Nat.gcd_eq_left hdvd
        have hcop : Nat.gcd (p j) (p k) = 1 := hp_coprime (Ne.symm hkj)
        have hgt := hp_gt j
        omega
    rw [h0, map_zero, mul_zero]
  exact inner_eq_zero_symm.mp (hzero.unique hasSum_zero)

/-- For any pairwise-coprime sequence `p : ℕ+ → ℕ` with `1 < p j` and any nonzero coefficient
sequence `a : lp (fun _ : ℕ+ ↦ ℂ) 2`, `coprimePowerSeries p hp_gt hp_coprime a` is inner for
`powerDilationMonoid` on `HardyZeroSpace`. -/
theorem isInnerFor_powerDilationMonoid_coprimePowerSeries {p : ℕ+ → ℕ}
    (hp_gt : ∀ j : ℕ+, 1 < p j)
    (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
    {a : lp (fun _ : ℕ+ ↦ ℂ) 2} (ha : a ≠ 0) :
    IsInnerFor powerDilationMonoid (coprimePowerSeries p hp_gt hp_coprime a) := by
  have hf_ne : coprimePowerSeries p hp_gt hp_coprime a ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_coprimePowerSeries, norm_ne_zero_iff]
    exact ha
  refine isInnerFor_iff.mpr ⟨hf_ne, ?_⟩
  rintro _ ⟨n, rfl⟩ hn1
  have hne : n ≠ 1 := fun h ↦ hn1 (by rw [h, powerDilationZero_one])
  exact inner_powerDilationZero_coprimePowerSeries_eq_zero hp_gt hp_coprime a hne

private def fermatExponent (j : ℕ+) : ℕ :=
  2 ^ (2 ^ (j : ℕ)) + 1

private lemma one_lt_fermatExponent (j : ℕ+) : 1 < fermatExponent j := by
  have h1 : 1 ≤ 2 ^ (2 ^ (j : ℕ)) := Nat.one_le_pow _ 2 (by decide)
  dsimp [fermatExponent]
  omega

private lemma pairwise_coprime_fermatExponent :
    Pairwise (fun j k : ℕ+ ↦ Nat.Coprime (fermatExponent j) (fermatExponent k)) := by
  have hlt_cop : ∀ {j k : ℕ+}, (j : ℕ) < (k : ℕ) →
      Nat.Coprime (fermatExponent j) (fermatExponent k) := by
    intro j k hjk
    have hx_ge : 1 ≤ 2 ^ (2 ^ (j : ℕ)) := Nat.one_le_pow _ 2 (by decide)
    let y : ℕ := 2 ^ (2 ^ (j : ℕ)) - 1
    have hy : 2 ^ (2 ^ (j : ℕ)) = y + 1 := (Nat.sub_add_cancel hx_ge).symm
    have hstep : ∀ r : ℕ, ∃ q : ℕ, ((y + 1) ^ 2) ^ r = (y + 2) * q + 1 :=
      Nat.rec ⟨0, by simp⟩ fun r ⟨q, hq⟩ ↦
        ⟨(y + 1) ^ 2 * q + y, by rw [pow_succ', hq]; ring⟩
    let m : ℕ := (k : ℕ) - ((j : ℕ) + 1)
    have hpow_k : 2 ^ (2 ^ (k : ℕ)) = ((y + 1) ^ 2) ^ (2 ^ m) := by
      have hexp : 2 ^ (k : ℕ) = 2 ^ (j : ℕ) * (2 * 2 ^ m) := by
        have hk : (k : ℕ) = (j : ℕ) + 1 + m := by omega
        rw [hk, pow_add, pow_succ, mul_assoc]
      rw [hexp, pow_mul, pow_mul, hy]
    obtain ⟨q, hq⟩ := hstep (2 ^ m)
    have hfk : fermatExponent k = fermatExponent j * q + 2 := by
      dsimp only [fermatExponent]
      rw [hpow_k, hq, hy]
    have hfj_odd : fermatExponent j = 2 * 2 ^ (2 ^ (j : ℕ) - 1) + 1 := by
      have h2j_pos : 1 ≤ 2 ^ (j : ℕ) := Nat.one_le_pow (j : ℕ) 2 (by decide)
      dsimp only [fermatExponent]
      conv_lhs => rw [← Nat.sub_add_cancel h2j_pos, pow_succ']
    rw [Nat.Coprime, hfk, Nat.gcd_mul_left_add_right, hfj_odd, Nat.gcd_mul_left_add_left]
    exact Nat.gcd_one_left 2
  intro j k hne
  rcases lt_or_gt_of_ne (fun h : (j : ℕ) = (k : ℕ) ↦ hne (PNat.eq h)) with hlt | hgt
  · exact hlt_cop hlt
  · exact (hlt_cop hgt).symm

/-- Non-vacuity witness: Fermat exponents $p_j = 2^{2^j} + 1$ and a nonzero $\ell^2(\mathbb{N}_+)$
sequence inhabit `coprimePowerSeries` and produce a $\mathcal{T}$-inner vector in
`HardyZeroSpace`. -/
theorem exists_coprimePowerSeries_isInnerFor_powerDilationMonoid :
    ∃ (p : ℕ+ → ℕ) (hp_gt : ∀ j : ℕ+, 1 < p j)
      (hp_coprime : Pairwise (fun j k ↦ Nat.Coprime (p j) (p k)))
      (a : lp (fun _ : ℕ+ ↦ ℂ) 2),
      a ≠ 0 ∧ IsInnerFor powerDilationMonoid
        (coprimePowerSeries p hp_gt hp_coprime a) := by
  let a : lp (fun _ : ℕ+ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  have ha : a ≠ 0 := by
    intro h0
    have h1 : a 1 = 0 := by rw [h0]; rfl
    simp [a] at h1
  exact ⟨fermatExponent, one_lt_fermatExponent, pairwise_coprime_fermatExponent, a, ha,
    isInnerFor_powerDilationMonoid_coprimePowerSeries
      one_lt_fermatExponent pairwise_coprime_fermatExponent ha⟩

end CoprimePowerSeries

end Papers.arxiv_2409_16489
