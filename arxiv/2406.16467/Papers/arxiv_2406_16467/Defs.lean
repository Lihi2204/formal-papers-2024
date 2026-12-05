module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "Almost Auerbach,
   Markushevich and Schauder bases in Hilbert and Banach spaces", arXiv:2406.16467,
   https://arxiv.org/abs/2406.16467v1, DOI: https://doi.org/10.1016/j.jfa.2025.110895. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Module.Bases.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Foundational Basis Predicates, Basis Constants, and Sequence Reductions

This module formalizes under standard Lean axioms the foundational Banach- and Hilbert-space
basis notions, basis-constant characterizations, and divergent-series preparation reductions from
Anton Tselishchev, *Almost Auerbach, Markushevich and Schauder bases in Hilbert and Banach spaces*
(`arXiv:2406.16467`).

## Main declarations

- `Papers.arxiv_2406_16467.eq_of_isFundamental_of_isBiorthogonal`,
  `Papers.arxiv_2406_16467.existsUnique_isBiorthogonal_of_isFundamental_of_isMinimalFamily`
- `Papers.arxiv_2406_16467.IsBoundedMarkushevichBasis`,
  `Papers.arxiv_2406_16467.IsOneAddBoundedBiorthogonal`,
  `Papers.arxiv_2406_16467.IsOneAddBoundedMarkushevichBasis`,
  `Papers.arxiv_2406_16467.IsAlmostAuerbachMarkushevichBasis`,
  `Papers.arxiv_2406_16467.IsStrongMarkushevichBasis`,
  `Papers.arxiv_2406_16467.IsPermutedSchauderBasis`
- `Papers.arxiv_2406_16467.isLeast_schauderBasis_nnnormProjBound`,
  `Papers.arxiv_2406_16467.schauderBasis_norm_mul_norm_coord_le`,
  `Papers.arxiv_2406_16467.schauderBasis_isBoundedMarkushevichBasis`,
  `Papers.arxiv_2406_16467.exists_schauderBasis_eq_iff_tendsto_partialSums`,
  `Papers.arxiv_2406_16467.isStrongMarkushevichBasis_of_isPermutedSchauderBasis`,
  `Papers.arxiv_2406_16467.not_isPermutedSchauderBasis_of_not_isStrongMarkushevichBasis`,
  `Papers.arxiv_2406_16467.exists_hilbertBasis_of_isAuerbach_of_isMarkushevichBasis`
- `Papers.arxiv_2406_16467.finitePartialSumProj`,
  `Papers.arxiv_2406_16467.finiteBasisConstant`,
  `Papers.arxiv_2406_16467.isLeast_finiteBasisConstant`,
  `Papers.arxiv_2406_16467.eq_of_isBiorthogonal_of_finrank_eq`
- `Papers.arxiv_2406_16467.not_summable_of_not_summable_sq`,
  `Papers.arxiv_2406_16467.not_summable_nat_add`,
  `Papers.arxiv_2406_16467.infinite_posSupport_of_not_summable`,
  `Papers.arxiv_2406_16467.shrunkSeq`,
  `Papers.arxiv_2406_16467.exists_antitone_perm_of_pos_tendsto_zero`,
  `Papers.arxiv_2406_16467.exists_injective_pos_antitone_le_of_not_summable`,
  `Papers.arxiv_2406_16467.tselishchevSeq`,
  `Papers.arxiv_2406_16467.not_summable_tselishchevSeq_even`,
  `Papers.arxiv_2406_16467.not_summable_tselishchevSeq_odd`

## Source correspondence

- Section 1.1 (`main.tex` lines 55–80): uniqueness of biorthogonal functionals for complete minimal
  systems, Schauder basis expansion and basis constant, bounded Markushevich bases, Auerbach and
  almost Auerbach `(1 + ε_n)`-bounded Markushevich bases, strong Markushevich bases, and the
  obstruction from non-strong Markushevich bases to permuted Schauder bases.
- Section 1.2 (`main.tex` lines 83–116): characterization of Auerbach Markushevich bases in Hilbert
  spaces as orthonormal Hilbert bases, finite-dimensional basis constant for finite biorthogonal
  systems, tail divergence under index shifts, and divergence of `∑ ε_n` from `∑ ε_n^2 = ∞`.
- Section 2 (`main.tex` lines 124–152): reduction of nonnegative divergent sequences `(ε_n)` to
  strictly positive antitone null-convergent divergent majorized subsequences, and definition and
  parity-subseries divergence of the recursive sequence `c_n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16467

open Filter Set Topology

/-! ### Uniqueness of biorthogonal functionals and basis predicates -/

/-- If a primal family `x : ι → X` has dense linear span, its continuous biorthogonal dual family
is unique whenever it exists. -/
theorem eq_of_isFundamental_of_isBiorthogonal
    {𝕜 X ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {x : ι → X} {f g : ι → StrongDual 𝕜 X}
    (hx : NormedSpace.IsFundamental 𝕜 x) (hf : NormedSpace.IsBiorthogonal x f)
    (hg : NormedSpace.IsBiorthogonal x g) : f = g := by
  ext i v
  let L : StrongDual 𝕜 X := f i - g i
  have hle : Submodule.span 𝕜 (Set.range x) ≤ LinearMap.ker (L : X →ₗ[𝕜] 𝕜) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change f i (x j) - g i (x j) = 0
    by_cases hij : i = j
    · subst hij
      rw [hf.apply_same, hg.apply_same, sub_self]
    · rw [hf.apply_ne hij, hg.apply_ne hij, sub_self]
  have htop : (⊤ : Submodule 𝕜 X) ≤ LinearMap.ker (L : X →ₗ[𝕜] 𝕜) := by
    rw [← NormedSpace.isFundamental_iff.mp hx]
    exact Submodule.topologicalClosure_minimal _ hle L.isClosed_ker
  exact sub_eq_zero.mp (htop trivial)

/-- Over `ℝ` or `ℂ`, every fundamental minimal family in a normed space admits a unique continuous
biorthogonal dual family. -/
theorem existsUnique_isBiorthogonal_of_isFundamental_of_isMinimalFamily
    {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : ι → X}
    (hfund : NormedSpace.IsFundamental 𝕜 x) (hmin : NormedSpace.IsMinimalFamily 𝕜 x) :
    ∃! f : ι → StrongDual 𝕜 X, NormedSpace.IsBiorthogonal x f := by
  obtain ⟨f, hf, _⟩ := hmin.exists_isBiorthogonal_norm_eq
  exact ⟨f, hf, fun g hg ↦ eq_of_isFundamental_of_isBiorthogonal hfund hg hf⟩

section BiorthogonalPredicates

variable {𝕜 X ι κ : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A Markushevich basis `(x, f)` is `C`-bounded if `‖x i‖ * ‖f i‖ ≤ C` for every index `i`. -/
def IsBoundedMarkushevichBasis (C : ℝ) (x : ι → X) (f : ι → StrongDual 𝕜 X) : Prop :=
  NormedSpace.IsMarkushevichBasis x f ∧ ∀ i, ‖x i‖ * ‖f i‖ ≤ C

/-- Definitional unfolding of `IsBoundedMarkushevichBasis`. -/
theorem isBoundedMarkushevichBasis_def (C : ℝ) (x : ι → X) (f : ι → StrongDual 𝕜 X) :
    IsBoundedMarkushevichBasis C x f =
      (NormedSpace.IsMarkushevichBasis x f ∧ ∀ i, ‖x i‖ * ‖f i‖ ≤ C) := by rfl

/-- Characterization of `IsBoundedMarkushevichBasis`. -/
@[simp, grind =]
theorem isBoundedMarkushevichBasis_iff {C : ℝ} {x : ι → X} {f : ι → StrongDual 𝕜 X} :
    IsBoundedMarkushevichBasis C x f ↔
      NormedSpace.IsMarkushevichBasis x f ∧ ∀ i, ‖x i‖ * ‖f i‖ ≤ C := by rfl

/-- Underlying Markushevich basis of a `C`-bounded Markushevich basis. -/
theorem IsBoundedMarkushevichBasis.isMarkushevichBasis {C : ℝ} {x : ι → X}
    {f : ι → StrongDual 𝕜 X} (h : IsBoundedMarkushevichBasis C x f) :
    NormedSpace.IsMarkushevichBasis x f := h.1

/-- Pointwise norm-product bound `‖x i‖ * ‖f i‖ ≤ C` of a `C`-bounded Markushevich basis. -/
theorem IsBoundedMarkushevichBasis.norm_mul_le {C : ℝ} {x : ι → X}
    {f : ι → StrongDual 𝕜 X} (h : IsBoundedMarkushevichBasis C x f) (i : ι) :
    ‖x i‖ * ‖f i‖ ≤ C := h.2 i

/-- A continuous biorthogonal system `(x, f)` is `(1 + ε)`-bounded if `‖x i‖ * ‖f i‖ ≤ 1 + ε i`
for every index `i`. -/
def IsOneAddBoundedBiorthogonal (ε : ι → ℝ) (x : ι → X) (f : ι → StrongDual 𝕜 X) : Prop :=
  NormedSpace.IsBiorthogonal x f ∧ ∀ i, ‖x i‖ * ‖f i‖ ≤ 1 + ε i

/-- Definitional unfolding of `IsOneAddBoundedBiorthogonal`. -/
theorem isOneAddBoundedBiorthogonal_def (ε : ι → ℝ) (x : ι → X) (f : ι → StrongDual 𝕜 X) :
    IsOneAddBoundedBiorthogonal ε x f =
      (NormedSpace.IsBiorthogonal x f ∧ ∀ i, ‖x i‖ * ‖f i‖ ≤ 1 + ε i) := by rfl

/-- Characterization of `IsOneAddBoundedBiorthogonal`. -/
@[simp, grind =]
theorem isOneAddBoundedBiorthogonal_iff {ε : ι → ℝ} {x : ι → X} {f : ι → StrongDual 𝕜 X} :
    IsOneAddBoundedBiorthogonal ε x f ↔
      NormedSpace.IsBiorthogonal x f ∧ ∀ i, ‖x i‖ * ‖f i‖ ≤ 1 + ε i := by rfl

/-- Underlying continuous biorthogonality of a `(1 + ε)`-bounded biorthogonal system. -/
theorem IsOneAddBoundedBiorthogonal.isBiorthogonal {ε : ι → ℝ} {x : ι → X}
    {f : ι → StrongDual 𝕜 X} (h : IsOneAddBoundedBiorthogonal ε x f) :
    NormedSpace.IsBiorthogonal x f := h.1

/-- Pointwise norm-product bound `‖x i‖ * ‖f i‖ ≤ 1 + ε i` of a `(1 + ε)`-bounded biorthogonal
system. -/
theorem IsOneAddBoundedBiorthogonal.norm_mul_le {ε : ι → ℝ} {x : ι → X}
    {f : ι → StrongDual 𝕜 X} (h : IsOneAddBoundedBiorthogonal ε x f) (i : ι) :
    ‖x i‖ * ‖f i‖ ≤ 1 + ε i := h.2 i

/-- A Markushevich basis `(x, f)` is `(1 + ε)`-bounded if `‖x i‖ * ‖f i‖ ≤ 1 + ε i` for every
index `i`. -/
def IsOneAddBoundedMarkushevichBasis (ε : ι → ℝ) (x : ι → X) (f : ι → StrongDual 𝕜 X) : Prop :=
  NormedSpace.IsMarkushevichBasis x f ∧ ∀ i, ‖x i‖ * ‖f i‖ ≤ 1 + ε i

/-- Definitional unfolding of `IsOneAddBoundedMarkushevichBasis`. -/
theorem isOneAddBoundedMarkushevichBasis_def (ε : ι → ℝ) (x : ι → X) (f : ι → StrongDual 𝕜 X) :
    IsOneAddBoundedMarkushevichBasis ε x f =
      (NormedSpace.IsMarkushevichBasis x f ∧ ∀ i, ‖x i‖ * ‖f i‖ ≤ 1 + ε i) := by rfl

/-- Characterization of `IsOneAddBoundedMarkushevichBasis`. -/
@[simp, grind =]
theorem isOneAddBoundedMarkushevichBasis_iff {ε : ι → ℝ} {x : ι → X} {f : ι → StrongDual 𝕜 X} :
    IsOneAddBoundedMarkushevichBasis ε x f ↔
      NormedSpace.IsMarkushevichBasis x f ∧ ∀ i, ‖x i‖ * ‖f i‖ ≤ 1 + ε i := by rfl

/-- Underlying Markushevich basis of a `(1 + ε)`-bounded Markushevich basis. -/
theorem IsOneAddBoundedMarkushevichBasis.isMarkushevichBasis {ε : ι → ℝ} {x : ι → X}
    {f : ι → StrongDual 𝕜 X} (h : IsOneAddBoundedMarkushevichBasis ε x f) :
    NormedSpace.IsMarkushevichBasis x f := h.1

/-- Underlying `(1 + ε)`-bounded biorthogonal system of a `(1 + ε)`-bounded Markushevich basis. -/
theorem IsOneAddBoundedMarkushevichBasis.isOneAddBoundedBiorthogonal {ε : ι → ℝ} {x : ι → X}
    {f : ι → StrongDual 𝕜 X} (h : IsOneAddBoundedMarkushevichBasis ε x f) :
    IsOneAddBoundedBiorthogonal ε x f :=
  ⟨h.1.isBiorthogonal, h.2⟩

/-- Pointwise norm-product bound `‖x i‖ * ‖f i‖ ≤ 1 + ε i` of a `(1 + ε)`-bounded Markushevich
basis. -/
theorem IsOneAddBoundedMarkushevichBasis.norm_mul_le {ε : ι → ℝ} {x : ι → X}
    {f : ι → StrongDual 𝕜 X} (h : IsOneAddBoundedMarkushevichBasis ε x f) (i : ι) :
    ‖x i‖ * ‖f i‖ ≤ 1 + ε i := h.2 i

/-- A sequential Markushevich basis `(x, f)` is **almost Auerbach** if there exists a nonnegative
sequence `ε : ℕ → ℝ` tending to `0` along `atTop` such that `(x, f)` is `(1 + ε)`-bounded. -/
def IsAlmostAuerbachMarkushevichBasis (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    IsOneAddBoundedMarkushevichBasis ε x f

/-- Definitional unfolding of `IsAlmostAuerbachMarkushevichBasis`. -/
theorem isAlmostAuerbachMarkushevichBasis_def (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X) :
    IsAlmostAuerbachMarkushevichBasis x f =
      (∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        IsOneAddBoundedMarkushevichBasis ε x f) := by rfl

/-- Characterization of `IsAlmostAuerbachMarkushevichBasis`. -/
@[simp, grind =]
theorem isAlmostAuerbachMarkushevichBasis_iff {x : ℕ → X} {f : ℕ → StrongDual 𝕜 X} :
    IsAlmostAuerbachMarkushevichBasis x f ↔
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        IsOneAddBoundedMarkushevichBasis ε x f := by rfl

/-- A sequential Markushevich basis `(x, f)` is almost Auerbach if and only if `(x, f)` is a
Markushevich basis satisfying `‖x n‖ * ‖f n‖ → 1` as `n → ∞`. -/
theorem isAlmostAuerbachMarkushevichBasis_iff_tendsto {x : ℕ → X} {f : ℕ → StrongDual 𝕜 X} :
    IsAlmostAuerbachMarkushevichBasis x f ↔
      NormedSpace.IsMarkushevichBasis x f ∧
        Filter.Tendsto (fun n ↦ ‖x n‖ * ‖f n‖) Filter.atTop (nhds 1) := by
  constructor
  · rintro ⟨ε, _, hε0, hM, hbound⟩
    refine ⟨hM, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n ↦ ?_) hbound⟩
    · simpa using tendsto_const_nhds.add hε0
    · rw [mul_comm]
      exact hM.isBiorthogonal.one_le_norm_mul_norm n
  · rintro ⟨hM, htend⟩
    refine ⟨fun n ↦ ‖x n‖ * ‖f n‖ - 1, fun n ↦ ?_, ?_, hM, fun n ↦ by linarith⟩
    · have h1 := hM.isBiorthogonal.one_le_norm_mul_norm n
      linarith
    · simpa using htend.sub_const 1

/-- A Markushevich basis `(x, f)` is **strong** (hereditarily complete in Hilbert spaces) if every
vector `v : X` belongs to the closure of the `𝕜`-linear span of `{f i v • x i : i ∈ ι}`. -/
def IsStrongMarkushevichBasis (x : ι → X) (f : ι → StrongDual 𝕜 X) : Prop :=
  NormedSpace.IsMarkushevichBasis x f ∧
    ∀ v : X, v ∈ (Submodule.span 𝕜 (Set.range fun i ↦ f i v • x i)).topologicalClosure

/-- Definitional unfolding of `IsStrongMarkushevichBasis`. -/
theorem isStrongMarkushevichBasis_def (x : ι → X) (f : ι → StrongDual 𝕜 X) :
    IsStrongMarkushevichBasis x f =
      (NormedSpace.IsMarkushevichBasis x f ∧
        ∀ v : X, v ∈ (Submodule.span 𝕜 (Set.range fun i ↦ f i v • x i)).topologicalClosure) := by
  rfl

/-- Characterization of `IsStrongMarkushevichBasis`. -/
@[simp, grind =]
theorem isStrongMarkushevichBasis_iff {x : ι → X} {f : ι → StrongDual 𝕜 X} :
    IsStrongMarkushevichBasis x f ↔
      NormedSpace.IsMarkushevichBasis x f ∧
        ∀ v : X, v ∈ (Submodule.span 𝕜 (Set.range fun i ↦ f i v • x i)).topologicalClosure := by
  rfl

/-- Underlying Markushevich basis of a strong Markushevich basis. -/
theorem IsStrongMarkushevichBasis.isMarkushevichBasis {x : ι → X} {f : ι → StrongDual 𝕜 X}
    (h : IsStrongMarkushevichBasis x f) : NormedSpace.IsMarkushevichBasis x f := h.1

private lemma range_comp_equiv {α : Type*} (g : ι → α) (e : κ ≃ ι) :
    Set.range (g ∘ e) = Set.range g := by
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]

/-- Reindexing a Markushevich basis along an equivalence preserves the Markushevich basis
property. -/
theorem isMarkushevichBasis_comp_equiv {x : ι → X} {f : ι → StrongDual 𝕜 X}
    (h : NormedSpace.IsMarkushevichBasis x f) (e : κ ≃ ι) :
    NormedSpace.IsMarkushevichBasis (x ∘ e) (f ∘ e) := by
  rw [NormedSpace.isMarkushevichBasis_iff]
  refine ⟨h.isBiorthogonal.comp_injective e.injective, ?_, NormedSpace.isTotalDual_iff.mpr ?_⟩
  · rw [NormedSpace.isFundamental_iff, range_comp_equiv]
    exact NormedSpace.isFundamental_iff.mp h.isFundamental
  · intro v hv
    exact NormedSpace.isTotalDual_iff.mp h.isTotalDual v fun i ↦ by simpa using hv (e.symm i)

/-- Reindexing a strong Markushevich basis along an equivalence `e : κ ≃ ι` preserves the strong
Markushevich basis property. -/
theorem IsStrongMarkushevichBasis.comp_equiv {x : ι → X} {f : ι → StrongDual 𝕜 X}
    (h : IsStrongMarkushevichBasis x f) (e : κ ≃ ι) :
    IsStrongMarkushevichBasis (x ∘ e) (f ∘ e) := by
  refine ⟨isMarkushevichBasis_comp_equiv h.1 e, fun v ↦ ?_⟩
  have hrange : (Set.range fun k ↦ (f ∘ e) k v • (x ∘ e) k) =
      Set.range fun i ↦ f i v • x i :=
    range_comp_equiv (fun i ↦ f i v • x i) e
  rw [hrange]
  exact h.2 v

end BiorthogonalPredicates

/-- A sequence `x : ℕ → X` is a **permuted Schauder basis** over `𝕜` if there exist a permutation
`π : Equiv.Perm ℕ` and a classical `SchauderBasis 𝕜 X` whose underlying vector sequence is
`x ∘ π`. -/
def IsPermutedSchauderBasis (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : ℕ → X) : Prop :=
  ∃ (π : Equiv.Perm ℕ) (b : SchauderBasis 𝕜 X), ⇑b = x ∘ π

/-- Definitional unfolding of `IsPermutedSchauderBasis`. -/
theorem isPermutedSchauderBasis_def (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : ℕ → X) :
    IsPermutedSchauderBasis 𝕜 x = ∃ (π : Equiv.Perm ℕ) (b : SchauderBasis 𝕜 X), ⇑b = x ∘ π := by
  rfl

/-- Characterization of `IsPermutedSchauderBasis`. -/
@[simp, grind =]
theorem isPermutedSchauderBasis_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : ℕ → X} :
    IsPermutedSchauderBasis 𝕜 x ↔ ∃ (π : Equiv.Perm ℕ) (b : SchauderBasis 𝕜 X), ⇑b = x ∘ π := by
  rfl

/-! ### Schauder basis constants, strong M-basis obstruction, and Hilbert Auerbach bases -/

section SchauderBridges

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- In a Banach space, the basis constant `(b.nnnormProjBound : ℝ)` of a `SchauderBasis` `b` is
the least constant `C : ℝ` bounding all nonempty initial partial sums
`‖∑ n ∈ Finset.range N, b.coord n v • b n‖ ≤ C * ‖v‖` (`N > 0`). -/
theorem isLeast_schauderBasis_nnnormProjBound [CompleteSpace X] (b : SchauderBasis 𝕜 X) :
    IsLeast {C : ℝ | ∀ N > 0, ∀ v : X, ‖∑ n ∈ Finset.range N, b.coord n v • b n‖ ≤ C * ‖v‖}
      (b.nnNormProjBound : ℝ) := by
  refine ⟨fun N _ v ↦ ?_, fun C hC ↦ ?_⟩
  · rw [← b.proj_apply N v]
    exact ((b.proj N).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound N) (norm_nonneg v))
  · have hb0_pos : 0 < ‖b 0‖ := b.isBiorthogonal.norm_pos_left 0
    have h1 : ‖b 0‖ ≤ C * ‖b 0‖ := by
      have hproj1 : ∑ n ∈ Finset.range 1, b.coord n (b 0) • b n = b 0 := by
        rw [← b.proj_apply 1 (b 0), b.proj_apply_basis_mem 1 0, ite_eq_left zero_lt_one]
      have hC1 : ‖∑ n ∈ Finset.range 1, b.coord n (b 0) • b n‖ ≤ C * ‖b 0‖ :=
        hC 1 zero_lt_one (b 0)
      rwa [hproj1] at hC1
    have hC_nonneg : 0 ≤ C := by
      have hpos : 0 < C * ‖b 0‖ := hb0_pos.trans_le h1
      exact le_of_lt (pos_of_mul_pos_left hpos hb0_pos.le)
    let Cnn : NNReal := ⟨C, hC_nonneg⟩
    change (b.nnNormProjBound : ℝ) ≤ (Cnn : ℝ)
    exact NNReal.coe_le_coe.mpr <| ciSup_le fun N ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [SchauderBasis.proj_zero]
      · refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun v ↦ ?_
        rw [b.proj_apply N v]
        exact hC N hN v

/-- Every basis vector and coordinate functional of a `SchauderBasis` in a Banach space satisfies
`‖b n‖ * ‖b.coord n‖ ≤ 2 * (b.nnnormProjBound : ℝ)`. -/
theorem schauderBasis_norm_mul_norm_coord_le [CompleteSpace X] (b : SchauderBasis 𝕜 X) (n : ℕ) :
    ‖b n‖ * ‖b.coord n‖ ≤ 2 * (b.nnNormProjBound : ℝ) := by
  have hbn_pos : 0 < ‖b n‖ := b.isBiorthogonal.norm_pos_left n
  have hcoord_le : ‖b.coord n‖ ≤ (2 * (b.nnNormProjBound : ℝ)) / ‖b n‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hbn_pos]
    have hdiff : b.coord n v • b n = b.proj (n + 1) v - b.proj n v := by
      rw [b.proj_apply, b.proj_apply, Finset.sum_range_succ, add_sub_cancel_left]
    calc
      ‖b.coord n v‖ * ‖b n‖ = ‖b.coord n v • b n‖ := (norm_smul _ _).symm
      _ = ‖b.proj (n + 1) v - b.proj n v‖ := by rw [hdiff]
      _ ≤ ‖b.proj (n + 1) v‖ + ‖b.proj n v‖ := norm_sub_le _ _
      _ ≤ (b.nnNormProjBound : ℝ) * ‖v‖ + (b.nnNormProjBound : ℝ) * ‖v‖ := by
        gcongr
        · exact ((b.proj (n + 1)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound (n + 1)) (norm_nonneg v))
        · exact ((b.proj n).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound n) (norm_nonneg v))
      _ = 2 * (b.nnNormProjBound : ℝ) * ‖v‖ := by ring
  calc
    ‖b n‖ * ‖b.coord n‖ = ‖b.coord n‖ * ‖b n‖ := mul_comm _ _
    _ ≤ ((2 * (b.nnNormProjBound : ℝ)) / ‖b n‖) * ‖b n‖ :=
      mul_le_mul_of_nonneg_right hcoord_le hbn_pos.le
    _ = 2 * (b.nnNormProjBound : ℝ) := div_mul_cancel₀ _ hbn_pos.ne'

/-- Every `SchauderBasis` in a Banach space is a `(2 * b.nnnormProjBound)`-bounded Markushevich
basis. -/
theorem schauderBasis_isBoundedMarkushevichBasis [CompleteSpace X] (b : SchauderBasis 𝕜 X) :
    IsBoundedMarkushevichBasis (2 * (b.nnNormProjBound : ℝ)) b b.coord :=
  ⟨b.isMarkushevichBasis, schauderBasis_norm_mul_norm_coord_le b⟩

/-- Given a fundamental sequence `x : ℕ → X` and a continuous biorthogonal dual sequence
`f : ℕ → StrongDual 𝕜 X`, `x` is the underlying vector sequence of a `SchauderBasis` if and only
if the partial sums `∑ n ∈ Finset.range N, f n v • x n` converge to `v` for every `v : X`. -/
theorem exists_schauderBasis_eq_iff_tendsto_partialSums {x : ℕ → X} {f : ℕ → StrongDual 𝕜 X}
    (hfund : NormedSpace.IsFundamental 𝕜 x) (hbio : NormedSpace.IsBiorthogonal x f) :
    (∃ b : SchauderBasis 𝕜 X, ⇑b = x) ↔
      ∀ v : X,
        Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n v • x n) Filter.atTop (nhds v) := by
  constructor
  · rintro ⟨b, hb⟩ v
    have hb_bio : NormedSpace.IsBiorthogonal x b.coord := hb ▸ b.isBiorthogonal
    have hcoord : b.coord = f := eq_of_isFundamental_of_isBiorthogonal hfund hb_bio hbio
    have ht := b.tendsto_proj v
    simpa only [b.proj_apply, hcoord, hb] using ht
  · intro htend
    refine ⟨{
      basis := x
      coord := f
      ortho := fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          simp [hbio.apply_same]
        · simp [hij, hbio.apply_ne hij]
      expansion := fun v ↦ by
        rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
        exact htend v
    }, rfl⟩

/-- Every Markushevich basis whose primal sequence is a permuted Schauder basis is a strong
Markushevich basis. -/
theorem isStrongMarkushevichBasis_of_isPermutedSchauderBasis {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} (hM : NormedSpace.IsMarkushevichBasis x f)
    (hperm : IsPermutedSchauderBasis 𝕜 x) : IsStrongMarkushevichBasis x f := by
  obtain ⟨π, b, hb⟩ := hperm
  have hM_perm : NormedSpace.IsMarkushevichBasis (x ∘ π) (f ∘ π) :=
    isMarkushevichBasis_comp_equiv hM π
  have hb_bio : NormedSpace.IsBiorthogonal (x ∘ π) b.coord := hb ▸ b.isBiorthogonal
  have hcoord : b.coord = f ∘ π :=
    eq_of_isFundamental_of_isBiorthogonal hM_perm.isFundamental hb_bio hM_perm.isBiorthogonal
  refine ⟨hM, fun v ↦ ?_⟩
  let S : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range fun n ↦ f n v • x n)
  refine S.isClosed_topologicalClosure.mem_of_tendsto (b.tendsto_proj v)
    (Eventually.of_forall fun N ↦ Submodule.le_topologicalClosure S ?_)
  rw [b.proj_apply]
  refine Submodule.sum_mem S fun k _ ↦ ?_
  have hterm : b.coord k v • b k = f (π k) v • x (π k) := by
    rw [hcoord, hb]
    rfl
  rw [hterm]
  exact Submodule.subset_span ⟨π k, rfl⟩

/-- If `(x, f)` is a Markushevich basis that is not strong, then `x` is not a Schauder basis after
any permutation of its elements. -/
theorem not_isPermutedSchauderBasis_of_not_isStrongMarkushevichBasis {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} (hM : NormedSpace.IsMarkushevichBasis x f)
    (hnot : ¬ IsStrongMarkushevichBasis x f) : ¬ IsPermutedSchauderBasis 𝕜 x :=
  fun hperm ↦ hnot (isStrongMarkushevichBasis_of_isPermutedSchauderBasis hM hperm)

/-- If `(x, f)` is a Markushevich basis that is not strong, then `x` cannot be the underlying
sequence of an unconditional Schauder basis indexed by `ℕ`. -/
theorem not_exists_unconditionalSchauderBasis_of_not_isStrongMarkushevichBasis {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} (hM : NormedSpace.IsMarkushevichBasis x f)
    (hnot : ¬ IsStrongMarkushevichBasis x f) :
    ¬ ∃ b : UnconditionalSchauderBasis ℕ 𝕜 X, ⇑b = x := by
  rintro ⟨b, rfl⟩
  refine not_isPermutedSchauderBasis_of_not_isStrongMarkushevichBasis hM hnot
    ⟨Equiv.refl ℕ, b.toSchauderBasis, ?_⟩
  ext n
  simp

end SchauderBridges

/-- In a Hilbert space over `ℝ` or `ℂ`, every Auerbach Markushevich basis is orthonormal and
arises from a `HilbertBasis`. -/
theorem exists_hilbertBasis_of_isAuerbach_of_isMarkushevichBasis
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {x : ι → H} {f : ι → StrongDual 𝕜 H}
    (hA : NormedSpace.IsAuerbach x f) (hM : NormedSpace.IsMarkushevichBasis x f) :
    Orthonormal 𝕜 x ∧ ∃ b : HilbertBasis ι 𝕜 H, ⇑b = x := by
  obtain ⟨hA_bio, hx_norm_all, hf_norm_all⟩ := NormedSpace.isAuerbach_iff.mp hA
  let y : ι → H := fun i ↦ (InnerProductSpace.toDual 𝕜 H).symm (f i)
  have hy_eq : ∀ i, y i = x i := fun i ↦ by
    have hy_norm : ‖y i‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, hf_norm_all i]
    have hx_norm : ‖x i‖ = 1 := hx_norm_all i
    have hyx_inner : inner 𝕜 (y i) (x i) = 1 := by
      rw [InnerProductSpace.toDual_symm_apply, hA_bio.apply_same i]
    have hsq : ‖y i - x i‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hy_norm, hx_norm, hyx_inner]
      simp
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hortho : Orthonormal 𝕜 x := by
    refine ⟨hx_norm_all, fun {i j} hij ↦ ?_⟩
    change inner 𝕜 (x i) (x j) = 0
    rw [← hy_eq i, InnerProductSpace.toDual_symm_apply]
    exact hA_bio.apply_ne hij
  have hsp : ⊤ ≤ (Submodule.span 𝕜 (Set.range x)).topologicalClosure := by
    rw [NormedSpace.isFundamental_iff.mp hM.isFundamental]
  exact ⟨hortho, HilbertBasis.mk hortho hsp, HilbertBasis.coe_mk hortho hsp⟩

/-! ### Finite-dimensional partial-sum projections and basis constant -/

section FiniteBasisConstant

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The `m`-th initial partial-sum operator of a finite indexed pair `(x, f)` on `Fin N`, mapping
`z ↦ ∑ k < m, f k z • x k`. -/
def finitePartialSumProj {N : ℕ} (x : Fin N → X) (f : Fin N → StrongDual 𝕜 X) (m : ℕ) :
    X →L[𝕜] X :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < m), (f k).smulRight (x k)

/-- Definitional unfolding of `finitePartialSumProj`. -/
theorem finitePartialSumProj_def {N : ℕ} (x : Fin N → X) (f : Fin N → StrongDual 𝕜 X) (m : ℕ) :
    finitePartialSumProj x f m =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < m), (f k).smulRight (x k) := by rfl

/-- Pointwise evaluation of `finitePartialSumProj`. -/
@[simp, grind =]
theorem finitePartialSumProj_apply {N : ℕ} (x : Fin N → X) (f : Fin N → StrongDual 𝕜 X)
    (m : ℕ) (z : X) :
    finitePartialSumProj x f m z =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < m), f k z • x k := by
  simp [finitePartialSumProj, ContinuousLinearMap.smulRight_apply]

/-- The basis constant of a finite indexed pair `(x, f)` on `Fin N`, defined as the maximum
operator norm of `finitePartialSumProj x f m` over `1 ≤ m ≤ N`. -/
noncomputable def finiteBasisConstant {N : ℕ} (x : Fin N → X) (f : Fin N → StrongDual 𝕜 X) :
    ℝ :=
  (((Finset.Icc 1 N).sup fun m ↦ ‖finitePartialSumProj x f m‖₊ : NNReal) : ℝ)

/-- Definitional unfolding of `finiteBasisConstant`. -/
theorem finiteBasisConstant_def {N : ℕ} (x : Fin N → X) (f : Fin N → StrongDual 𝕜 X) :
    finiteBasisConstant x f =
      (((Finset.Icc 1 N).sup fun m ↦ ‖finitePartialSumProj x f m‖₊ : NNReal) : ℝ) := by rfl

/-- The finite basis constant is nonnegative. -/
theorem finiteBasisConstant_nonneg {N : ℕ} (x : Fin N → X) (f : Fin N → StrongDual 𝕜 X) :
    0 ≤ finiteBasisConstant x f :=
  NNReal.coe_nonneg _

/-- For `1 ≤ m ≤ N`, the operator norm of `finitePartialSumProj x f m` is bounded by
`finiteBasisConstant x f`. -/
theorem opNorm_finitePartialSumProj_le_finiteBasisConstant {N : ℕ} (x : Fin N → X)
    (f : Fin N → StrongDual 𝕜 X) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ‖finitePartialSumProj x f m‖ ≤ finiteBasisConstant x f := by
  rw [finiteBasisConstant_def, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun k ↦ ‖finitePartialSumProj x f k‖₊) (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)

/-- For `1 ≤ m ≤ N` and any `z : X`, the partial sum `finitePartialSumProj x f m z` has norm at
most `finiteBasisConstant x f * ‖z‖`. -/
theorem norm_finitePartialSumProj_le_finiteBasisConstant {N : ℕ} (x : Fin N → X)
    (f : Fin N → StrongDual 𝕜 X) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (z : X) :
    ‖finitePartialSumProj x f m z‖ ≤ finiteBasisConstant x f * ‖z‖ :=
  ((finitePartialSumProj x f m).le_opNorm z).trans <|
    mul_le_mul_of_nonneg_right
      (opNorm_finitePartialSumProj_le_finiteBasisConstant x f hm1 hmN) (norm_nonneg z)

/-- Characterization of upper bounds `C ≥ 0` on `finiteBasisConstant x f` via partial-sum bounds
over `1 ≤ m ≤ N`. -/
theorem finiteBasisConstant_le_iff {N : ℕ} {x : Fin N → X} {f : Fin N → StrongDual 𝕜 X}
    {C : ℝ} (hC : 0 ≤ C) :
    finiteBasisConstant x f ≤ C ↔
      ∀ m, 1 ≤ m → m ≤ N → ∀ z : X, ‖finitePartialSumProj x f m z‖ ≤ C * ‖z‖ := by
  constructor
  · intro hle m hm1 hmN z
    exact (norm_finitePartialSumProj_le_finiteBasisConstant x f hm1 hmN z).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg z))
  · intro hbound
    let Cnn : NNReal := ⟨C, hC⟩
    change (((Finset.Icc 1 N).sup fun m ↦ ‖finitePartialSumProj x f m‖₊ : NNReal) : ℝ) ≤ (Cnn : ℝ)
    rw [NNReal.coe_le_coe]
    refine Finset.sup_le fun m hm ↦ ?_
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact ContinuousLinearMap.opNorm_le_bound _ hC (hbound m hm1 hmN)

/-- Pointwise lower-bound certificate for `finiteBasisConstant x f`: if a nonzero vector `z` and an
index `1 ≤ m ≤ N` satisfy `C * ‖z‖ ≤ ‖finitePartialSumProj x f m z‖`, then
`C ≤ finiteBasisConstant x f`. -/
theorem le_finiteBasisConstant_of_le_norm {N : ℕ} {x : Fin N → X} {f : Fin N → StrongDual 𝕜 X}
    {m : ℕ} {z : X} {C : ℝ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (hz : z ≠ 0)
    (hle : C * ‖z‖ ≤ ‖finitePartialSumProj x f m z‖) :
    C ≤ finiteBasisConstant x f := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  exact le_of_mul_le_mul_right
    (hle.trans (norm_finitePartialSumProj_le_finiteBasisConstant x f hm1 hmN z)) hz_pos

/-- For `1 ≤ N` and any continuous biorthogonal system `(x, f)` indexed by `Fin N`,
`finiteBasisConstant x f` is the least constant `C : ℝ` bounding all partial sums
`‖finitePartialSumProj x f m z‖ ≤ C * ‖z‖` for `1 ≤ m ≤ N`. -/
theorem isLeast_finiteBasisConstant {N : ℕ} {x : Fin N → X} {f : Fin N → StrongDual 𝕜 X}
    (hN : 1 ≤ N) (hbio : NormedSpace.IsBiorthogonal x f) :
    IsLeast {C : ℝ | ∀ m, 1 ≤ m → m ≤ N → ∀ z : X, ‖finitePartialSumProj x f m z‖ ≤ C * ‖z‖}
      (finiteBasisConstant x f) := by
  refine ⟨fun m hm1 hmN z ↦ norm_finitePartialSumProj_le_finiteBasisConstant x f hm1 hmN z,
    fun C hC ↦ ?_⟩
  let i₀ : Fin N := ⟨0, hN⟩
  have hproj1 : finitePartialSumProj x f 1 (x i₀) = x i₀ := by
    rw [finitePartialSumProj_apply]
    have hfilt : Finset.univ.filter (fun k : Fin N ↦ k.1 < 1) = {i₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        i₀]
      omega
    rw [hfilt, Finset.sum_singleton, hbio.apply_same i₀, one_smul]
  have hx_pos : 0 < ‖x i₀‖ := hbio.norm_pos_left i₀
  have h1 : ‖x i₀‖ ≤ C * ‖x i₀‖ := by
    simpa [hproj1] using hC 1 le_rfl hN (x i₀)
  have hC_nonneg : 0 ≤ C :=
    le_of_lt (pos_of_mul_pos_left (hx_pos.trans_le h1) hx_pos.le)
  exact (finiteBasisConstant_le_iff hC_nonneg).mpr hC

/-- In a finite-dimensional normed space of dimension `N`, any `Fin N`-indexed continuous
biorthogonal system spans `X`, and its biorthogonal dual family is unique. -/
theorem eq_of_isBiorthogonal_of_finrank_eq [FiniteDimensional 𝕜 X] {N : ℕ}
    {x : Fin N → X} {f g : Fin N → StrongDual 𝕜 X} (hdim : Module.finrank 𝕜 X = N)
    (hf : NormedSpace.IsBiorthogonal x f) (hg : NormedSpace.IsBiorthogonal x g) :
    f = g ∧ Submodule.span 𝕜 (Set.range x) = ⊤ := by
  have hspan_rank : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range x)) = Module.finrank 𝕜 X := by
    rw [finrank_span_eq_card hf.toModule.linearIndependent_left, Fintype.card_fin, hdim]
  have hspan : Submodule.span 𝕜 (Set.range x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hspan_rank
  have hfund : NormedSpace.IsFundamental 𝕜 x := by
    rw [NormedSpace.isFundamental_iff, hspan, eq_top_iff]
    exact Submodule.le_topologicalClosure ⊤
  exact ⟨eq_of_isFundamental_of_isBiorthogonal hfund hf hg, hspan⟩

end FiniteBasisConstant

/-! ### Divergent-series preparation and Tselishchev's recursive sequence -/

section SequencePreparation

/-- If `ε : ℕ → ℝ` is nonnegative and `∑ (ε n)^2` diverges, then `∑ ε n` also diverges. -/
theorem not_summable_of_not_summable_sq {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hsq : ¬ Summable (fun n : ℕ ↦ (ε n) ^ 2)) : ¬ Summable ε := by
  intro hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero 1 zero_lt_one
  have htail_le : ∀ k : ℕ, (ε (k + N)) ^ 2 ≤ ε (k + N) := fun k ↦ by
    have hk_lt : ε (k + N) < 1 := by
      have hd := hN (k + N) (Nat.le_add_left N k)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε (k + N))] at hd
      exact hd
    nlinarith [hε (k + N)]
  have htail_sq : Summable (fun k : ℕ ↦ (ε (k + N)) ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) htail_le ((summable_nat_add_iff N).mpr hs)
  exact hsq ((summable_nat_add_iff N).mp htail_sq)

/-- Shifting a divergent series `ε : ℕ → ℝ` by `K` indices preserves divergence. -/
theorem not_summable_nat_add {ε : ℕ → ℝ} (hns : ¬ Summable ε) (K : ℕ) :
    ¬ Summable (fun n ↦ ε (n + K)) :=
  fun h ↦ hns ((summable_nat_add_iff K).mp h)

/-- Every nonnegative divergent sequence `ε : ℕ → ℝ` has infinitely many strictly positive
entries. -/
theorem infinite_posSupport_of_not_summable {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hns : ¬ Summable ε) : {n : ℕ | 0 < ε n}.Infinite := by
  intro hfin
  refine hns (summable_of_ne_finset_zero (s := hfin.toFinset) fun n hn ↦ ?_)
  have hn_not_pos : ¬ 0 < ε n := fun hp ↦ hn (hfin.mem_toFinset.mpr hp)
  linarith [hε n]

/-- Bounded-numerator square-root normalization of a sequence `ε : ℕ → ℝ`, used to force
convergence to `0` while preserving positivity, pointwise majorization by `ε`, and divergence. -/
noncomputable def shrunkSeq (ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  min (ε n) 1 / Real.sqrt (1 + ∑ j ∈ Finset.range (n + 1), min (ε j) 1)

/-- Definitional unfolding of `shrunkSeq`. -/
theorem shrunkSeq_def (ε : ℕ → ℝ) (n : ℕ) :
    shrunkSeq ε n = min (ε n) 1 / Real.sqrt (1 + ∑ j ∈ Finset.range (n + 1), min (ε j) 1) := by
  rfl

private lemma not_summable_min_one {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hns : ¬ Summable ε) :
    ¬ Summable (fun j : ℕ ↦ min (ε j) 1) := by
  intro hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero 1 zero_lt_one
  have heq : (fun k : ℕ ↦ ε (k + N)) = fun k : ℕ ↦ min (ε (k + N)) 1 := by
    ext k
    have hk : min (ε (k + N)) 1 < 1 := by
      have hd := hN (k + N) (Nat.le_add_left N k)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (hε (k + N)) zero_le_one)] at hd
      exact hd
    have hlt : ε (k + N) < 1 := by
      by_contra hge
      have hmin : min (ε (k + N)) 1 = 1 := min_eq_right (not_lt.mp hge)
      linarith
    exact (min_eq_left hlt.le).symm
  have hs_tail : Summable (fun k : ℕ ↦ ε (k + N)) := by
    rw [heq]
    exact (summable_nat_add_iff N).mpr hs
  exact hns ((summable_nat_add_iff N).mp hs_tail)

private lemma exists_partialSum_gt_of_not_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hns : ¬ Summable a) (B : ℝ) :
    ∃ M : ℕ, ∀ n ≥ M, B < ∑ j ∈ Finset.range (n + 1), a j := by
  have hex : ∃ M : ℕ, B < ∑ j ∈ Finset.range M, a j := by
    by_contra hall
    push Not at hall
    exact hns (summable_of_sum_range_le ha hall)
  obtain ⟨M, hM⟩ := hex
  refine ⟨M, fun n hn ↦ hM.trans_le ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ ↦ ha j

/-- If `ε` is strictly positive everywhere, then `shrunkSeq ε` is strictly positive everywhere. -/
theorem shrunkSeq_pos {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n : ℕ) : 0 < shrunkSeq ε n := by
  rw [shrunkSeq_def]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (n + 1), min (ε j) 1 :=
    Finset.sum_nonneg fun j _ ↦ le_min (hε j).le zero_le_one
  exact div_pos (lt_min (hε n) zero_lt_one) (Real.sqrt_pos.mpr (by linarith))

/-- For any positive sequence `ε`, `shrunkSeq ε n ≤ ε n` for all `n`. -/
theorem shrunkSeq_le {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n : ℕ) : shrunkSeq ε n ≤ ε n := by
  rw [shrunkSeq_def]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (n + 1), min (ε j) 1 :=
    Finset.sum_nonneg fun j _ ↦ le_min (hε j).le zero_le_one
  have hsqrt_ge_one : 1 ≤ Real.sqrt (1 + ∑ j ∈ Finset.range (n + 1), min (ε j) 1) := by
    rw [Real.le_sqrt zero_le_one (by linarith)]
    linarith
  exact (div_le_self (le_min (hε n).le zero_le_one) hsqrt_ge_one).trans (min_le_left _ _)

/-- For any strictly positive divergent sequence `ε`, `shrunkSeq ε` tends to `0` as `n → ∞`. -/
theorem tendsto_shrunkSeq_zero {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hns : ¬ Summable ε) :
    Filter.Tendsto (shrunkSeq ε) Filter.atTop (nhds 0) := by
  have ha_nonneg : ∀ j, 0 ≤ min (ε j) 1 := fun j ↦ le_min (hε j).le zero_le_one
  have ha_ns : ¬ Summable (fun j : ℕ ↦ min (ε j) 1) :=
    not_summable_min_one (fun n ↦ (hε n).le) hns
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, hM⟩ := exists_partialSum_gt_of_not_summable ha_nonneg ha_ns ((δ⁻¹) ^ 2)
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (shrunkSeq_pos hε n), shrunkSeq_def]
  have hSn : (δ⁻¹) ^ 2 < ∑ j ∈ Finset.range (n + 1), min (ε j) 1 := hM n hn
  have hsqrt_gt : δ⁻¹ < Real.sqrt (1 + ∑ j ∈ Finset.range (n + 1), min (ε j) 1) := by
    have h1 : Real.sqrt ((δ⁻¹) ^ 2) < Real.sqrt (1 + ∑ j ∈ Finset.range (n + 1), min (ε j) 1) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    rwa [Real.sqrt_sq (inv_nonneg.mpr hδ.le)] at h1
  have hsqrt_pos : 0 < Real.sqrt (1 + ∑ j ∈ Finset.range (n + 1), min (ε j) 1) :=
    (inv_pos.mpr hδ).trans hsqrt_gt
  calc
    min (ε n) 1 / Real.sqrt (1 + ∑ j ∈ Finset.range (n + 1), min (ε j) 1)
      ≤ 1 / Real.sqrt (1 + ∑ j ∈ Finset.range (n + 1), min (ε j) 1) :=
        div_le_div_of_nonneg_right (min_le_right _ _) hsqrt_pos.le
    _ < 1 / δ⁻¹ := one_div_lt_one_div_of_lt (inv_pos.mpr hδ) hsqrt_gt
    _ = δ := by rw [one_div, inv_inv]

/-- For any strictly positive divergent sequence `ε`, `shrunkSeq ε` remains non-summable. -/
theorem not_summable_shrunkSeq {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hns : ¬ Summable ε) :
    ¬ Summable (shrunkSeq ε) := by
  intro hs
  let a : ℕ → ℝ := fun j ↦ min (ε j) 1
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ le_min (hε j).le zero_le_one
  have ha_ns : ¬ Summable a := not_summable_min_one (fun n ↦ (hε n).le) hns
  let T : ℝ := ∑' k, shrunkSeq ε k
  let M : ℝ := max T 1
  obtain ⟨N, hN⟩ := exists_partialSum_gt_of_not_summable ha_nonneg ha_ns (2 * M ^ 2)
  let SN : ℝ := ∑ j ∈ Finset.range (N + 1), a j
  have hSN_gt : 2 * M ^ 2 < SN := hN N le_rfl
  have hM_ge_one : 1 ≤ M := le_max_right T 1
  have hSN_pos : 0 < SN := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 + SN) := Real.sqrt_pos.mpr (by linarith)
  have hlower : SN / Real.sqrt (1 + SN) ≤ ∑ k ∈ Finset.range (N + 1), shrunkSeq ε k := by
    change (∑ k ∈ Finset.range (N + 1), a k) / Real.sqrt (1 + SN) ≤
      ∑ k ∈ Finset.range (N + 1), shrunkSeq ε k
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [shrunkSeq_def]
    have hk_le : ∑ j ∈ Finset.range (k + 1), a j ≤ SN :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
        fun j _ _ ↦ ha_nonneg j
    have hsk_nonneg : 0 ≤ ∑ j ∈ Finset.range (k + 1), a j :=
      Finset.sum_nonneg fun j _ ↦ ha_nonneg j
    have hsk_pos : 0 < Real.sqrt (1 + ∑ j ∈ Finset.range (k + 1), a j) :=
      Real.sqrt_pos.mpr (by linarith)
    exact div_le_div_of_nonneg_left (ha_nonneg k) hsk_pos
      (Real.sqrt_le_sqrt (by linarith))
  have hupper : ∑ k ∈ Finset.range (N + 1), shrunkSeq ε k ≤ M :=
    (hs.sum_le_tsum (Finset.range (N + 1)) fun k _ ↦ (shrunkSeq_pos hε k).le).trans
      (le_max_left T 1)
  have hle_mul : SN ≤ M * Real.sqrt (1 + SN) :=
    (div_le_iff₀ hsqrt_pos).mp (hlower.trans hupper)
  have hsq_le : SN ^ 2 ≤ M ^ 2 * (1 + SN) := by
    have hprod_nonneg : 0 ≤ M * Real.sqrt (1 + SN) := by positivity
    calc
      SN ^ 2 ≤ (M * Real.sqrt (1 + SN)) ^ 2 := sq_le_sq' (by linarith) hle_mul
      _ = M ^ 2 * (Real.sqrt (1 + SN)) ^ 2 := mul_pow _ _ 2
      _ = M ^ 2 * (1 + SN) := by rw [Real.sq_sqrt (by linarith)]
  have hM2_ge_one : 1 ≤ M ^ 2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right hSN_gt hSN_pos]

private lemma finite_ge_of_tendsto_zero {ε : ℕ → ℝ} (hpos : ∀ n, 0 < ε n)
    (htend : Filter.Tendsto ε Filter.atTop (nhds 0)) {c : ℝ} (hc : 0 < c) :
    {k : ℕ | c ≤ ε k}.Finite := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend c hc
  refine (Finset.range M).finite_toSet.subset fun k hk ↦ ?_
  have hck : c ≤ ε k := hk
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hkM
  have hd := hM k (not_lt.mp hkM)
  rw [Real.dist_eq, sub_zero, abs_of_pos (hpos k)] at hd
  linarith

private lemma exists_max_outside {ε : ℕ → ℝ} (hpos : ∀ n, 0 < ε n)
    (htend : Filter.Tendsto ε Filter.atTop (nhds 0)) (s : Finset ℕ) :
    ∃ k : ℕ, k ∉ s ∧ ∀ j : ℕ, j ∉ s → ε j ≤ ε k := by
  obtain ⟨k₀, hk₀⟩ := Infinite.exists_notMem_finset s
  have hfin : {k : ℕ | k ∉ s ∧ ε k₀ ≤ ε k}.Finite :=
    (finite_ge_of_tendsto_zero hpos htend (hpos k₀)).subset fun _ hk ↦ hk.2
  have hne : hfin.toFinset.Nonempty := ⟨k₀, hfin.mem_toFinset.mpr ⟨hk₀, le_rfl⟩⟩
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image hfin.toFinset ε hne
  obtain ⟨hk_not_s, hk_ge_k₀⟩ := hfin.mem_toFinset.mp hk_mem
  refine ⟨k, hk_not_s, fun j hj ↦ ?_⟩
  by_cases hj_ge : ε k₀ ≤ ε j
  · exact hk_max j (hfin.mem_toFinset.mpr ⟨hj, hj_ge⟩)
  · linarith

private noncomputable def maxOutsideIdx (ε : ℕ → ℝ) (hpos : ∀ n, 0 < ε n)
    (htend : Filter.Tendsto ε Filter.atTop (nhds 0)) (s : Finset ℕ) : ℕ :=
  (exists_max_outside hpos htend s).choose

private lemma maxOutsideIdx_spec {ε : ℕ → ℝ} (hpos : ∀ n, 0 < ε n)
    (htend : Filter.Tendsto ε Filter.atTop (nhds 0)) (s : Finset ℕ) :
    maxOutsideIdx ε hpos htend s ∉ s ∧
      ∀ j : ℕ, j ∉ s → ε j ≤ ε (maxOutsideIdx ε hpos htend s) :=
  (exists_max_outside hpos htend s).choose_spec

private noncomputable def greedyUsedSet (ε : ℕ → ℝ) (hpos : ∀ n, 0 < ε n)
    (htend : Filter.Tendsto ε Filter.atTop (nhds 0)) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
      let s := greedyUsedSet ε hpos htend n
      insert (maxOutsideIdx ε hpos htend s) s

private lemma mem_greedyUsedSet_iff {ε : ℕ → ℝ} (hpos : ∀ n, 0 < ε n)
    (htend : Filter.Tendsto ε Filter.atTop (nhds 0)) (n k : ℕ) :
    k ∈ greedyUsedSet ε hpos htend n ↔
      ∃ i < n, maxOutsideIdx ε hpos htend (greedyUsedSet ε hpos htend i) = k := by
  induction n with
  | zero => simp [greedyUsedSet]
  | succ n ih =>
    simp only [greedyUsedSet, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inr ⟨i, hlt, rfl⟩
      · exact Or.inl rfl

/-- Any strictly positive sequence `ε : ℕ → ℝ` converging to `0` admits a permutation
`σ : Equiv.Perm ℕ` such that `ε ∘ σ` is antitone (non-increasing). -/
theorem exists_antitone_perm_of_pos_tendsto_zero {ε : ℕ → ℝ} (hpos : ∀ n, 0 < ε n)
    (htend : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∃ σ : Equiv.Perm ℕ, Antitone (ε ∘ σ) := by
  let f : ℕ → ℕ := fun n ↦ maxOutsideIdx ε hpos htend (greedyUsedSet ε hpos htend n)
  have hf_not_mem : ∀ n, f n ∉ greedyUsedSet ε hpos htend n :=
    fun n ↦ (maxOutsideIdx_spec hpos htend _).1
  have hf_max : ∀ n j, j ∉ greedyUsedSet ε hpos htend n → ε j ≤ ε (f n) :=
    fun n j hj ↦ (maxOutsideIdx_spec hpos htend _).2 j hj
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      exact hf_not_mem j ((mem_greedyUsedSet_iff hpos htend j (f j)).mpr ⟨i, hlt, hij⟩)
    · rfl
    · exfalso
      exact hf_not_mem i ((mem_greedyUsedSet_iff hpos htend i (f i)).mpr ⟨j, hgt, hij.symm⟩)
  have hsurj : Function.Surjective f := by
    intro m
    by_contra hm
    push Not at hm
    have hm_not_used : ∀ n, m ∉ greedyUsedSet ε hpos htend n := by
      intro n hmem
      obtain ⟨i, _, hi⟩ := (mem_greedyUsedSet_iff hpos htend n m).mp hmem
      exact hm i hi
    have hrange_sub : Set.range f ⊆ {k : ℕ | ε m ≤ ε k} := by
      rintro _ ⟨n, rfl⟩
      exact hf_max n m (hm_not_used n)
    exact (Set.infinite_range_of_injective hinj).not_finite
      ((finite_ge_of_tendsto_zero hpos htend (hpos m)).subset hrange_sub)
  have hanti : Antitone (ε ∘ f) := by
    refine antitone_nat_of_succ_le fun n ↦ hf_max n (f (n + 1)) ?_
    intro hmem
    obtain ⟨i, hi, hi_eq⟩ := (mem_greedyUsedSet_iff hpos htend n (f (n + 1))).mp hmem
    exact hf_not_mem (n + 1)
      ((mem_greedyUsedSet_iff hpos htend (n + 1) (f (n + 1))).mpr ⟨i, Nat.lt_succ_of_lt hi, hi_eq⟩)
  let σ : Equiv.Perm ℕ := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hσ : (⇑σ : ℕ → ℕ) = f := rfl
  exact ⟨σ, hσ ▸ hanti⟩

private lemma tendsto_atTop_of_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  classical
  let t : Finset ℕ := (Finset.range b).preimage f hf.injOn
  refine ⟨t.sup id + 1, fun n hn ↦ ?_⟩
  by_contra hlt
  have hmem : n ∈ t := Finset.mem_preimage.mpr (Finset.mem_range.mpr (not_le.mp hlt))
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Every nonnegative divergent sequence `ε : ℕ → ℝ` admits an injective index map `g : ℕ → ℕ` and
a strictly positive, antitone, null-convergent, non-summable sequence `η : ℕ → ℝ` satisfying
`η m ≤ ε (g m)` for all `m`. -/
theorem exists_injective_pos_antitone_le_of_not_summable {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hns : ¬ Summable ε) :
    ∃ (g : ℕ → ℕ) (η : ℕ → ℝ),
      Function.Injective g ∧ (∀ m, 0 < η m) ∧ Antitone η ∧
        Filter.Tendsto η Filter.atTop (nhds 0) ∧ ¬ Summable η ∧ ∀ m, η m ≤ ε (g m) := by
  have hinf : {n : ℕ | 0 < ε n}.Infinite := infinite_posSupport_of_not_summable hε hns
  let p : ℕ → Prop := fun n ↦ 0 < ε n
  have hp_inf : (Set.ofPred p).Infinite := hinf
  let e : ℕ → ℕ := Nat.nth p
  have he_inj : Function.Injective e := Nat.nth_injective hp_inf
  have he_pos : ∀ k, 0 < ε (e k) := Nat.nth_mem_of_infinite hp_inf
  have he_range : Set.range e = {n : ℕ | 0 < ε n} := Nat.range_nth_of_infinite hp_inf
  have he_ns : ¬ Summable (fun k ↦ ε (e k)) := by
    intro hs
    refine hns (summable_of_sum_le (c := ∑' k, ε (e k)) hε fun s ↦ ?_)
    classical
    let t : Finset ℕ := s.preimage e he_inj.injOn
    have hsum_eq : ∑ n ∈ s, ε n = ∑ k ∈ t, ε (e k) := by
      have hsub : s.filter (fun n ↦ ε n ≠ 0) ⊆ t.image e := by
        intro n hn
        obtain ⟨hns_mem, hne0⟩ := Finset.mem_filter.mp hn
        have hn_pos : 0 < ε n := lt_of_le_of_ne (hε n) hne0.symm
        obtain ⟨k, rfl⟩ : n ∈ Set.range e := he_range.symm ▸ hn_pos
        exact Finset.mem_image_of_mem e (Finset.mem_preimage.mpr hns_mem)
      calc
        ∑ n ∈ s, ε n = ∑ n ∈ s.filter (fun n ↦ ε n ≠ 0), ε n :=
          (Finset.sum_filter_ne_zero s).symm
        _ = ∑ n ∈ t.image e, ε n := by
          refine Finset.sum_subset hsub fun n hn_im hn_filt ↦ ?_
          obtain ⟨k, hk_t, rfl⟩ := Finset.mem_image.mp hn_im
          have hk_s : e k ∈ s := Finset.mem_preimage.mp hk_t
          by_contra hne0
          exact hn_filt (Finset.mem_filter.mpr ⟨hk_s, hne0⟩)
        _ = ∑ k ∈ t, ε (e k) := Finset.sum_image fun _ _ _ _ h ↦ he_inj h
    exact hsum_eq.trans_le (hs.sum_le_tsum t fun k _ ↦ (he_pos k).le)
  let ε₂ : ℕ → ℝ := shrunkSeq (fun k ↦ ε (e k))
  have hε₂_pos : ∀ k, 0 < ε₂ k := shrunkSeq_pos he_pos
  have hε₂_le : ∀ k, ε₂ k ≤ ε (e k) := shrunkSeq_le he_pos
  have hε₂_tend : Filter.Tendsto ε₂ Filter.atTop (nhds 0) := tendsto_shrunkSeq_zero he_pos he_ns
  have hε₂_ns : ¬ Summable ε₂ := not_summable_shrunkSeq he_pos he_ns
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm_of_pos_tendsto_zero hε₂_pos hε₂_tend
  have hσ_atTop : Filter.Tendsto (⇑σ : ℕ → ℕ) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_injective σ.injective
  refine ⟨e ∘ σ, ε₂ ∘ σ, he_inj.comp σ.injective, fun m ↦ hε₂_pos (σ m), hσ_anti,
    hε₂_tend.comp hσ_atTop, ?_, fun m ↦ hε₂_le (σ m)⟩
  exact fun hs ↦ hε₂_ns (σ.summable_iff.mp hs)

private noncomputable def tselishchevPartialSum (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      let S := tselishchevPartialSum ε n
      S + ε n / (1 + S)

/-- Tselishchev's recursive sequence `c_n` associated to `ε : ℕ → ℝ`, satisfying
`c_0 = ε_0` and `c_n = ε_n / (1 + ∑_{j < n} c_j)` for all `n : ℕ`. -/
noncomputable def tselishchevSeq (ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  ε n / (1 + tselishchevPartialSum ε n)

private lemma tselishchevPartialSum_eq_sum (ε : ℕ → ℝ) (n : ℕ) :
    tselishchevPartialSum ε n = ∑ j ∈ Finset.range n, tselishchevSeq ε j := by
  induction n with
  | zero => simp [tselishchevPartialSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-- Defining recurrence `tselishchevSeq ε n = ε n / (1 + ∑ j ∈ Finset.range n, tselishchevSeq ε j)`
for every `n : ℕ`. -/
theorem tselishchevSeq_eq (ε : ℕ → ℝ) (n : ℕ) :
    tselishchevSeq ε n = ε n / (1 + ∑ j ∈ Finset.range n, tselishchevSeq ε j) := by
  rw [tselishchevSeq, tselishchevPartialSum_eq_sum]

/-- Alias for `tselishchevSeq_eq` providing the canonical `_def` unfolding equation. -/
theorem tselishchevSeq_def (ε : ℕ → ℝ) (n : ℕ) :
    tselishchevSeq ε n = ε n / (1 + ∑ j ∈ Finset.range n, tselishchevSeq ε j) :=
  tselishchevSeq_eq ε n

/-- Initial value `tselishchevSeq ε 0 = ε 0`. -/
@[simp]
theorem tselishchevSeq_zero (ε : ℕ → ℝ) : tselishchevSeq ε 0 = ε 0 := by
  rw [tselishchevSeq_eq]
  simp

private lemma tselishchevSeq_nonneg {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) :
    ∀ n, 0 ≤ tselishchevSeq ε n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [tselishchevSeq_eq]
    have hsum : 0 ≤ ∑ j ∈ Finset.range n, tselishchevSeq ε j :=
      Finset.sum_nonneg fun j hj ↦ ih j (Finset.mem_range.mp hj)
    exact div_nonneg (hε n) (by linarith)

/-- If `ε` is strictly positive everywhere, then `tselishchevSeq ε` is strictly positive
everywhere. -/
theorem tselishchevSeq_pos {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n : ℕ) :
    0 < tselishchevSeq ε n := by
  rw [tselishchevSeq_eq]
  have hsum : 0 ≤ ∑ j ∈ Finset.range n, tselishchevSeq ε j :=
    Finset.sum_nonneg fun j _ ↦ tselishchevSeq_nonneg (fun k ↦ (hε k).le) j
  exact div_pos (hε n) (by linarith)

/-- Exact norm-budget identity `tselishchevSeq ε n * (1 + ∑_{j < n} tselishchevSeq ε j) = ε n` for
nonnegative `ε`. -/
theorem tselishchevSeq_mul_one_add_sum {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (n : ℕ) :
    tselishchevSeq ε n * (1 + ∑ j ∈ Finset.range n, tselishchevSeq ε j) = ε n := by
  have hsum : 0 ≤ ∑ j ∈ Finset.range n, tselishchevSeq ε j :=
    Finset.sum_nonneg fun j _ ↦ tselishchevSeq_nonneg hε j
  have hden : 1 + ∑ j ∈ Finset.range n, tselishchevSeq ε j ≠ 0 := by linarith
  rw [tselishchevSeq_eq]
  exact div_mul_cancel₀ (ε n) hden

/-- If `ε` is strictly positive and non-summable, then `tselishchevSeq ε` is non-summable. -/
theorem not_summable_tselishchevSeq {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hns : ¬ Summable ε) :
    ¬ Summable (tselishchevSeq ε) := by
  intro hs
  have hc_nonneg : ∀ n, 0 ≤ tselishchevSeq ε n := fun n ↦ (tselishchevSeq_pos hε n).le
  let A : ℝ := ∑' j, tselishchevSeq ε j
  have hle : ∀ n, ε n ≤ (1 + A) * tselishchevSeq ε n := fun n ↦ by
    have hsum_le : ∑ j ∈ Finset.range n, tselishchevSeq ε j ≤ A :=
      hs.sum_le_tsum (Finset.range n) fun j _ ↦ hc_nonneg j
    calc
      ε n = tselishchevSeq ε n * (1 + ∑ j ∈ Finset.range n, tselishchevSeq ε j) :=
        (tselishchevSeq_mul_one_add_sum (fun k ↦ (hε k).le) n).symm
      _ ≤ tselishchevSeq ε n * (1 + A) :=
        mul_le_mul_of_nonneg_left (by linarith) (hc_nonneg n)
      _ = (1 + A) * tselishchevSeq ε n := mul_comm _ _
  exact hns (Summable.of_nonneg_of_le (fun n ↦ (hε n).le) hle (hs.mul_left (1 + A)))

/-- If `ε` is strictly positive and antitone, then `tselishchevSeq ε` is antitone. -/
theorem antitone_tselishchevSeq {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hanti : Antitone ε) :
    Antitone (tselishchevSeq ε) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hc_nonneg : ∀ j, 0 ≤ tselishchevSeq ε j := fun j ↦ (tselishchevSeq_pos hε j).le
  have hSn_nonneg : 0 ≤ ∑ j ∈ Finset.range n, tselishchevSeq ε j :=
    Finset.sum_nonneg fun j _ ↦ hc_nonneg j
  have hden_le :
      1 + ∑ j ∈ Finset.range n, tselishchevSeq ε j ≤
        1 + ∑ j ∈ Finset.range (n + 1), tselishchevSeq ε j := by
    rw [Finset.sum_range_succ]
    linarith [hc_nonneg n]
  rw [tselishchevSeq_eq, tselishchevSeq_eq]
  calc
    ε (n + 1) / (1 + ∑ j ∈ Finset.range (n + 1), tselishchevSeq ε j)
      ≤ ε n / (1 + ∑ j ∈ Finset.range (n + 1), tselishchevSeq ε j) :=
        div_le_div_of_nonneg_right (hanti (Nat.le_succ n)) (by linarith)
    _ ≤ ε n / (1 + ∑ j ∈ Finset.range n, tselishchevSeq ε j) :=
        div_le_div_of_nonneg_left (hε n).le (by linarith) hden_le

private lemma sum_range_two_mul (c : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N), c n = ∑ k ∈ Finset.range N, (c (2 * k) + c (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

/-- For any strictly positive, antitone, non-summable sequence `ε`, the even-index subseries
`∑ k, tselishchevSeq ε (2 * k)` diverges. -/
theorem not_summable_tselishchevSeq_even {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hanti : Antitone ε)
    (hns : ¬ Summable ε) : ¬ Summable (fun k ↦ tselishchevSeq ε (2 * k)) := by
  intro hs_even
  let c : ℕ → ℝ := tselishchevSeq ε
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ (tselishchevSeq_pos hε n).le
  have hc_anti : Antitone c := antitone_tselishchevSeq hε hanti
  have hs_odd : Summable (fun k ↦ c (2 * k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ hc_nonneg _) (fun k ↦ hc_anti (Nat.le_succ (2 * k))) hs_even
  have hs_pair : Summable (fun k ↦ c (2 * k) + c (2 * k + 1)) := hs_even.add hs_odd
  refine not_summable_tselishchevSeq hε hns
    (summable_of_sum_range_le (c := ∑' k, (c (2 * k) + c (2 * k + 1))) hc_nonneg fun M ↦ ?_)
  calc
    ∑ n ∈ Finset.range M, c n ≤ ∑ n ∈ Finset.range (2 * M), c n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun n _ _ ↦ hc_nonneg n
    _ = ∑ k ∈ Finset.range M, (c (2 * k) + c (2 * k + 1)) := sum_range_two_mul c M
    _ ≤ ∑' k, (c (2 * k) + c (2 * k + 1)) :=
      hs_pair.sum_le_tsum (Finset.range M) fun k _ ↦ add_nonneg (hc_nonneg _) (hc_nonneg _)

/-- For any strictly positive, antitone, non-summable sequence `ε`, the odd-index subseries
`∑ k, tselishchevSeq ε (2 * k + 1)` diverges. -/
theorem not_summable_tselishchevSeq_odd {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hanti : Antitone ε)
    (hns : ¬ Summable ε) : ¬ Summable (fun k ↦ tselishchevSeq ε (2 * k + 1)) := by
  intro hs_odd
  let c : ℕ → ℝ := tselishchevSeq ε
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ (tselishchevSeq_pos hε n).le
  have hc_anti : Antitone c := antitone_tselishchevSeq hε hanti
  have hs_even_shift : Summable (fun k ↦ c (2 * (k + 1))) :=
    Summable.of_nonneg_of_le (fun k ↦ hc_nonneg _)
      (fun k ↦ hc_anti (by omega : 2 * k + 1 ≤ 2 * (k + 1))) hs_odd
  have hs_even : Summable (fun k ↦ c (2 * k)) :=
    (summable_nat_add_iff (f := fun k ↦ c (2 * k)) 1).mp hs_even_shift
  exact not_summable_tselishchevSeq_even hε hanti hns hs_even

end SequencePreparation

end Papers.arxiv_2406_16467
