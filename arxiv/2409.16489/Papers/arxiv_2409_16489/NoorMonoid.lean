module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Felder, "Forward operator
   monoids", arXiv:2409.16489 (v1), https://arxiv.org/abs/2409.16489. Original paper copyright (c)
   2024 Christopher Felder, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.BaezDuarteNoor
public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.Basic
public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.NoorLog
public import Papers.arxiv_2409_16489.OptimalApproximants

/-!
# Noor's Weighted Composition Monoid and Gram-System Reformulation of the Riemann Hypothesis

Formalization of Subsection 5.2 (*Noor's Monoid*) of C. Felder, *Forward Operator Monoids*
(`arXiv:2409.16489v1`), on `TauCeti.HardySpace` ($H^2(\mathbb{T}) \cong H^2(\mathbb{D})$).

We assemble Noor's weighted composition operators
$$(W_n f)(z) = \frac{1 - z^n}{1 - z} f(z^n) \qquad (n \in \mathbb{N}_+)$$
into the multiplicative forward operator monoid $\mathcal{W} = \{W_n : n \in \mathbb{N}_+\}$
(`Papers.arxiv_2409_16489.noorMonoid`) and establish:
- **Noor's equivalence**: equivalence between existence of a $\mathcal{W}$-cyclic vector in
  $\mathrm{cl}_{H^2}(\mathcal{N})$, completeness $\mathrm{cl}_{H^2}(\mathcal{N}) = H^2$, and
  `RiemannHypothesis` (`Papers.arxiv_2409_16489.noor_riemannHypothesis_tfae`), together with
  $\mathcal{W}$-cyclicity and non-innerness of the constant function $1$.
- **Unique aleph vector**: $u(z) = 1 - z$ (`PaperLib.HardySpace.oneSubShiftVec`) is an aleph vector
  for $\mathcal{W}$, unique up to a nonzero complex scalar multiple
  (`Papers.arxiv_2409_16489.isAlephFor_noorMonoid_iff`), with unit-norm representative
  $(1 - z) / \sqrt{2}$ (`Papers.arxiv_2409_16489.normalizedNoorAleph`).
- **Derivative obstruction to cyclicity**: if $f(0) = f'(0)$, then
  $\mathrm{dist}^2(1 - z, [f]_{\mathcal{W}}) = 2$ and $f$ is not $\mathcal{W}$-cyclic.
- **Gram-system reformulation of the Riemann Hypothesis**: `RiemannHypothesis` holds if and only
  if there exists $f \in \mathrm{cl}_{H^2}(\mathcal{N})$ with $f(0) \ne f'(0)$ such that the first
  coordinate $c_1^{(N)}$ of the $N \times N$ Gram system
  $\bigl(\langle W_j f, W_k f \rangle_{H^2}\bigr) c^{(N)} =
  \frac{1}{\sqrt{2}}(\overline{f(0) - f'(0)}, 0, \dots, 0)^T$ converges to
  $\frac{\sqrt{2}}{\overline{f(0) - f'(0)}}$ as $N \to \infty$
  (`Papers.arxiv_2409_16489.riemannHypothesis_iff_exists_noorSpan_closure_gram_tendsto_conj`).

## Main declarations

- `Papers.arxiv_2409_16489.noorMonoid`,
  `Papers.arxiv_2409_16489.isForwardOperatorMonoid_noorMonoid`,
  `Papers.arxiv_2409_16489.isForwardEnumeration_noorMonoid`: Noor's multiplicative forward operator
  monoid $\mathcal{W}$ and its canonical enumeration starting at $n_0 = 1$.
- `Papers.arxiv_2409_16489.exists_mem_topologicalClosure_noorSpan_isCyclicFor_iff`,
  `Papers.arxiv_2409_16489.riemannHypothesis_of_exists_mem_topologicalClosure_noorSpan_isCyclicFor`,
  `Papers.arxiv_2409_16489.noor_riemannHypothesis_tfae`: Noor's three-way equivalence for
  `RiemannHypothesis` in the `IsCyclicFor` language.
- `Papers.arxiv_2409_16489.isAlephFor_noorMonoid_oneSubShiftVec`,
  `Papers.arxiv_2409_16489.exists_ne_zero_smul_eq_of_isAlephFor_noorMonoid`,
  `Papers.arxiv_2409_16489.normalizedNoorAleph`: uniqueness and normalization of the
  $\mathcal{W}$-aleph vector $1 - z$.
- `Papers.arxiv_2409_16489.infDist_oneSubShiftVec_invariantSubspace_noorMonoid_sq`,
  `Papers.arxiv_2409_16489.not_isCyclicFor_noorMonoid_of_diskFunction_zero_eq_deriv`: squared
  distance $2$ from $1 - z$ to $[f]_{\mathcal{W}}$ and non-cyclicity whenever $f(0) = f'(0)$.
- `Papers.arxiv_2409_16489.noorGramMatrix`, `Papers.arxiv_2409_16489.noorGramRhs`,
  `Papers.arxiv_2409_16489.isCyclicFor_noorMonoid_iff_tendsto_noorGram_sol`,
  `Papers.arxiv_2409_16489.riemannHypothesis_iff_exists_noorSpan_closure_gram_tendsto_conj`,
  `Papers.arxiv_2409_16489.riemannHypothesis_iff_exists_noorSpan_closure_gram_tendsto`,
  `Papers.arxiv_2409_16489.noorLog_two_mem_and_diskFunction_zero_ne_deriv_and_existsUnique_gram`:
  Gram-system cyclicity criterion, reformulation of `RiemannHypothesis`, and unconditional
  well-posedness witness on $h_2$.

## Source correspondence

Source items from `arXiv:2409.16489v1`, Subsection 5.2 (lines 736–895):
- Noor's monoid $\mathcal{W}$ (lines 737–744): `Papers.arxiv_2409_16489.noorMonoid`,
  `Papers.arxiv_2409_16489.isForwardOperatorMonoid_noorMonoid`,
  `Papers.arxiv_2409_16489.isForwardEnumeration_noorMonoid`.
- Theorem 5.5 (`\label{SWNoor}`, lines 746–773):
  `Papers.arxiv_2409_16489.exists_mem_topologicalClosure_noorSpan_isCyclicFor_iff`,
  `Papers.arxiv_2409_16489.riemannHypothesis_of_exists_mem_topologicalClosure_noorSpan_isCyclicFor`,
  `Papers.arxiv_2409_16489.noor_riemannHypothesis_tfae`,
  `Papers.arxiv_2409_16489.isCyclicFor_noorMonoid_hardyBasis_zero`,
  `Papers.arxiv_2409_16489.not_isInnerFor_noorMonoid_hardyBasis_zero`,
  `Papers.arxiv_2409_16489.not_isAlephFor_noorMonoid_hardyBasis_zero`.
- Proposition 5.6 (`\label{W-aleph}`, lines 778–825):
  `Papers.arxiv_2409_16489.isCyclicFor_noorMonoid_oneSubShiftVec`,
  `Papers.arxiv_2409_16489.isInnerFor_noorMonoid_oneSubShiftVec`,
  `Papers.arxiv_2409_16489.isAlephFor_noorMonoid_oneSubShiftVec`,
  `Papers.arxiv_2409_16489.exists_ne_zero_smul_eq_of_isAlephFor_noorMonoid`,
  `Papers.arxiv_2409_16489.isAlephFor_noorMonoid_iff`,
  `Papers.arxiv_2409_16489.normalizedNoorAleph`.
- Corollary 5.7 (lines 828–853):
  `Papers.arxiv_2409_16489.infDist_oneSubShiftVec_invariantSubspace_noorMonoid_sq`,
  `Papers.arxiv_2409_16489.not_isCyclicFor_noorMonoid_of_diskFunction_zero_eq_deriv`.
- Theorem 5.8 (`\label{RH-reform}`, lines 857–894):
  `Papers.arxiv_2409_16489.noorGramMatrix`,
  `Papers.arxiv_2409_16489.isHermitian_noorGramMatrix`,
  `Papers.arxiv_2409_16489.isUnit_noorGramMatrix`,
  `Papers.arxiv_2409_16489.noorGramRhs`,
  `Papers.arxiv_2409_16489.noorGramMatrix_mulVec_eq_noorGramRhs_iff`,
  `Papers.arxiv_2409_16489.isCyclicFor_noorMonoid_iff_tendsto_noorGram_sol`,
  `Papers.arxiv_2409_16489.riemannHypothesis_iff_exists_noorSpan_closure_gram_tendsto_conj`,
  `Papers.arxiv_2409_16489.riemannHypothesis_iff_exists_noorSpan_closure_gram_tendsto`,
  `Papers.arxiv_2409_16489.noorLog_two_mem_and_diskFunction_zero_ne_deriv_and_existsUnique_gram`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Metric Set Submodule Topology
open TauCeti TauCeti.HardySpace PaperLib.HardySpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_16489

/-- `TauCeti.HardySpace` is nontrivial (witnessed by `oneSubShiftVec`). -/
private local instance instNontrivialHardySpace : Nontrivial HardySpace :=
  ⟨⟨oneSubShiftVec, 0, oneSubShiftVec_ne_zero⟩⟩

/-! ### Noor's weighted composition forward operator monoid $\mathcal{W}$ -/

section NoorMonoid

/-- Noor's multiplicative weighted composition monoid $\mathcal{W} = \{W_n : n \in \mathbb{N}_+\}$
on `TauCeti.HardySpace`. -/
def noorMonoid : Set (HardySpace →L[ℂ] HardySpace) :=
  Set.range noorOp

/-- Explicit range definition of `Papers.arxiv_2409_16489.noorMonoid`. -/
theorem noorMonoid_def : noorMonoid = Set.range noorOp := (rfl)

@[simp, grind =]
theorem mem_noorMonoid_iff {T : HardySpace →L[ℂ] HardySpace} :
    T ∈ noorMonoid ↔ ∃ n : ℕ+, noorOp n = T :=
  Iff.rfl

/-- `noorMonoid` is a forward operator monoid on `TauCeti.HardySpace`. -/
theorem isForwardOperatorMonoid_noorMonoid :
    IsForwardOperatorMonoid noorMonoid :=
  isForwardOperatorMonoid_range_pnat
    noorOp_one noorOp_mul noorOp_injective

/-- `extendFromOne noorOp` is a forward enumeration of `noorMonoid` starting at base index `1`. -/
theorem isForwardEnumeration_noorMonoid :
    IsForwardEnumeration noorMonoid 1 (extendFromOne noorOp) :=
  isForwardEnumeration_range_pnat noorOp_one noorOp_injective

/-- The `noorMonoid`-invariant subspace generated by `f` coincides with the closed span of
`{noorOp n f : n ∈ ℕ+}`. -/
theorem invariantSubspace_noorMonoid_eq (f : HardySpace) :
    invariantSubspace noorMonoid f =
      (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n f)).topologicalClosure := by
  rw [invariantSubspace_def, noorMonoid_def, ← Set.range_comp]
  rfl

end NoorMonoid

/-! ### Noor's completeness theorem and the unit constant vector -/

section NoorCompleteness

/-- Existence of a `noorMonoid`-cyclic vector in `noorSpan.topologicalClosure` is equivalent to
`noorSpan.topologicalClosure = ⊤` (proved under standard Lean axioms). -/
theorem exists_mem_topologicalClosure_noorSpan_isCyclicFor_iff :
    (∃ f ∈ noorSpan.topologicalClosure, IsCyclicFor noorMonoid f) ↔
      noorSpan.topologicalClosure = ⊤ := by
  simp_rw [isCyclicFor_iff_invariantSubspace_eq_top, invariantSubspace_noorMonoid_eq]
  exact exists_mem_topologicalClosure_noorSpan_cyclic_iff

/-- Unconditional necessity: if `noorSpan.topologicalClosure` contains a `noorMonoid`-cyclic
vector, then `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_exists_mem_topologicalClosure_noorSpan_isCyclicFor
    (h : ∃ f ∈ noorSpan.topologicalClosure, IsCyclicFor noorMonoid f) :
    RiemannHypothesis :=
  riemannHypothesis_of_noorSpan_topologicalClosure_eq_top
    (exists_mem_topologicalClosure_noorSpan_isCyclicFor_iff.mp h)

/-- Noor's three-way equivalence (`List.TFAE`) between (1) existence of a `noorMonoid`-cyclic
vector in `noorSpan.topologicalClosure`, (2) `noorSpan.topologicalClosure = ⊤`, and
(3) `RiemannHypothesis`. -/
theorem noor_riemannHypothesis_tfae :
    List.TFAE
      [∃ f ∈ noorSpan.topologicalClosure, IsCyclicFor noorMonoid f,
       noorSpan.topologicalClosure = ⊤,
       RiemannHypothesis] := by
  tfae_have 1 ↔ 2 := exists_mem_topologicalClosure_noorSpan_isCyclicFor_iff
  tfae_have 2 ↔ 3 := noorSpan_topologicalClosure_eq_top_iff_riemannHypothesis
  tfae_finish

/-- The constant unit vector `hardyBasis 0` ($1$) is cyclic for `noorMonoid`. -/
theorem isCyclicFor_noorMonoid_hardyBasis_zero :
    IsCyclicFor noorMonoid (hardyBasis 0) := by
  rw [isCyclicFor_iff_invariantSubspace_eq_top, invariantSubspace_noorMonoid_eq]
  exact topologicalClosure_span_noorOp_hardyBasis_zero

/-- The constant unit vector `hardyBasis 0` ($1$) is not inner for `noorMonoid`. -/
theorem not_isInnerFor_noorMonoid_hardyBasis_zero :
    ¬ IsInnerFor noorMonoid (hardyBasis 0) := by
  intro hinner
  have h2_ne : noorOp 2 ≠ 1 := fun h ↦ by
    have heq : (2 : ℕ+) = 1 := noorOp_injective (h.trans noorOp_one.symm)
    exact absurd (congrArg Subtype.val heq) (by decide)
  have horth := hinner.inner_right_eq_zero (mem_noorMonoid_iff.mpr ⟨2, rfl⟩) h2_ne
  rw [inner_hardyBasis_zero_noorOp_hardyBasis_zero 2] at horth
  exact one_ne_zero horth

/-- The constant unit vector `hardyBasis 0` ($1$) is not an aleph vector for `noorMonoid`. -/
theorem not_isAlephFor_noorMonoid_hardyBasis_zero :
    ¬ IsAlephFor noorMonoid (hardyBasis 0) :=
  fun ha ↦ not_isInnerFor_noorMonoid_hardyBasis_zero ha.isInnerFor

end NoorCompleteness

/-! ### Unique aleph vector $u(z) = 1 - z$ and derivative obstruction to cyclicity -/

section NoorAleph

/-- The linear polynomial vector `oneSubShiftVec` ($1 - z$) is cyclic for `noorMonoid`. -/
theorem isCyclicFor_noorMonoid_oneSubShiftVec :
    IsCyclicFor noorMonoid oneSubShiftVec := by
  rw [isCyclicFor_iff_invariantSubspace_eq_top, invariantSubspace_noorMonoid_eq]
  exact topologicalClosure_span_noorOp_oneSubShiftVec

/-- The linear polynomial vector `oneSubShiftVec` ($1 - z$) is inner for `noorMonoid`. -/
theorem isInnerFor_noorMonoid_oneSubShiftVec :
    IsInnerFor noorMonoid oneSubShiftVec := by
  rw [isInnerFor_iff_inner_right]
  refine ⟨oneSubShiftVec_ne_zero, ?_⟩
  rintro _ ⟨n, rfl⟩ hn1
  have hne : n ≠ 1 := fun h ↦ hn1 (by rw [h, noorOp_one]; rfl)
  exact inner_oneSubShiftVec_noorOp_oneSubShiftVec_of_ne_one hne

/-- `oneSubShiftVec` ($1 - z$) is an aleph vector for `noorMonoid`. -/
theorem isAlephFor_noorMonoid_oneSubShiftVec :
    IsAlephFor noorMonoid oneSubShiftVec :=
  isAlephFor_iff.mpr
    ⟨isCyclicFor_noorMonoid_oneSubShiftVec, isInnerFor_noorMonoid_oneSubShiftVec⟩

/-- Up to a nonzero complex scalar multiple, `oneSubShiftVec` ($1 - z$) is the unique aleph vector
for `noorMonoid` on `TauCeti.HardySpace`. -/
theorem exists_ne_zero_smul_eq_of_isAlephFor_noorMonoid {u : HardySpace}
    (hu : IsAlephFor noorMonoid u) :
    ∃ c : ℂ, c ≠ 0 ∧ u = c • oneSubShiftVec :=
  isForwardOperatorMonoid_noorMonoid.exists_ne_zero_smul_eq_of_isAlephFor
    hu isAlephFor_noorMonoid_oneSubShiftVec

/-- Complete characterization of aleph vectors for `noorMonoid`: a vector in `TauCeti.HardySpace`
is $\mathcal{W}$-aleph if and only if it is a nonzero scalar multiple of `oneSubShiftVec`. -/
theorem isAlephFor_noorMonoid_iff {u : HardySpace} :
    IsAlephFor noorMonoid u ↔
      ∃ c : ℂ, c ≠ 0 ∧ u = c • oneSubShiftVec := by
  refine ⟨exists_ne_zero_smul_eq_of_isAlephFor_noorMonoid, ?_⟩
  rintro ⟨c, hc, rfl⟩
  have hu0 := isAlephFor_noorMonoid_oneSubShiftVec
  refine isAlephFor_iff.mpr ⟨?_, ?_⟩
  · rw [isCyclicFor_iff_invariantSubspace_eq_top]
    refine top_unique ?_
    rw [← hu0.isCyclicFor.invariantSubspace_eq_top]
    refine invariantSubspace_le_of_mem isForwardOperatorMonoid_noorMonoid ?_
    have hmem0 : c • oneSubShiftVec ∈
        invariantSubspace noorMonoid (c • oneSubShiftVec) :=
      mem_invariantSubspace_self
        isForwardOperatorMonoid_noorMonoid.one_mem (c • oneSubShiftVec)
    have hc_mem := Submodule.smul_mem _ c⁻¹ hmem0
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hc_mem
  · refine isInnerFor_iff.mpr ⟨smul_ne_zero hc hu0.ne_zero, fun T hT hT1 ↦ ?_⟩
    rw [map_smul, inner_smul_left, inner_smul_right, hu0.isInnerFor.inner_left_eq_zero hT hT1,
      mul_zero, mul_zero]

/-- The unit-norm aleph vector $(1 - z) / \sqrt{2}$ for `noorMonoid`. -/
def normalizedNoorAleph : HardySpace :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • oneSubShiftVec

/-- Explicit scalar-multiple formula for `Papers.arxiv_2409_16489.normalizedNoorAleph`. -/
theorem normalizedNoorAleph_def :
    normalizedNoorAleph = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • oneSubShiftVec := (rfl)

/-- `normalizedNoorAleph` has Hardy norm `1`. -/
theorem norm_normalizedNoorAleph : ‖normalizedNoorAleph‖ = 1 := by
  rw [normalizedNoorAleph_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), norm_oneSubShiftVec,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)]

/-- `normalizedNoorAleph` is an aleph vector for `noorMonoid`. -/
theorem isAlephFor_noorMonoid_normalizedNoorAleph :
    IsAlephFor noorMonoid normalizedNoorAleph :=
  isAlephFor_noorMonoid_iff.mpr
    ⟨((Real.sqrt 2 : ℝ)⁻¹ : ℂ),
     inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)),
     rfl⟩

/-- If `f : HardySpace` satisfies `f.diskFunction 0 = deriv f.diskFunction 0`, then the squared
distance from `oneSubShiftVec` ($1 - z$) to `invariantSubspace noorMonoid f` equals `2`. -/
theorem infDist_oneSubShiftVec_invariantSubspace_noorMonoid_sq {f : HardySpace}
    (hf : f.diskFunction 0 = deriv f.diskFunction 0) :
    Metric.infDist oneSubShiftVec
      (invariantSubspace noorMonoid f : Set HardySpace) ^ 2 = 2 := by
  set M := invariantSubspace noorMonoid f
  have horth : oneSubShiftVec ∈ Mᗮ := by
    let φ : HardySpace →L[ℂ] ℂ := innerSL ℂ oneSubShiftVec
    have hle : M ≤ φ.ker := by
      dsimp only [M]
      rw [invariantSubspace_noorMonoid_eq]
      refine Submodule.topologicalClosure_minimal _ ?_ φ.isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      change ⟪oneSubShiftVec, noorOp n f⟫_ℂ = 0
      by_cases hn1 : n = 1
      · subst hn1
        rw [noorOp_one, ContinuousLinearMap.id_apply, inner_oneSubShiftVec_left, hf, sub_self]
      · have hne1 : noorOp n ≠ 1 := fun h ↦
          hn1 (noorOp_injective (h.trans noorOp_one.symm))
        exact isForwardOperatorMonoid_noorMonoid.inner_apply_eq_zero_of_isAlephFor
          isAlephFor_noorMonoid_oneSubShiftVec f (mem_noorMonoid_iff.mpr ⟨n, rfl⟩) hne1
    exact (Submodule.mem_orthogonal M oneSubShiftVec).mpr fun w hw ↦
      inner_eq_zero_symm.mp (hle hw)
  have hproj0 : M.starProjection oneSubShiftVec = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff M).mpr horth
  rw [← Submodule.dist_starProjection_eq_infDist, hproj0, dist_zero_right,
    norm_sq_oneSubShiftVec]

/-- Any `f : HardySpace` satisfying `f.diskFunction 0 = deriv f.diskFunction 0` is not cyclic for
`noorMonoid`. -/
theorem not_isCyclicFor_noorMonoid_of_diskFunction_zero_eq_deriv {f : HardySpace}
    (hf : f.diskFunction 0 = deriv f.diskFunction 0) :
    ¬ IsCyclicFor noorMonoid f := by
  intro hcyc
  have hd := infDist_oneSubShiftVec_invariantSubspace_noorMonoid_sq hf
  have h0 : Metric.infDist oneSubShiftVec (Set.univ : Set HardySpace) = 0 :=
    le_antisymm ((Metric.infDist_le_dist_of_mem (Set.mem_univ oneSubShiftVec)).trans_eq
      (dist_self _)) Metric.infDist_nonneg
  rw [hcyc.invariantSubspace_eq_top, Submodule.top_coe, h0] at hd
  norm_num at hd

end NoorAleph

/-! ### Gram-system reformulation of the Riemann Hypothesis -/

section GramReformulation

/-- The $N \times N$ Gram matrix $\bigl(\langle W_{j+1} f, W_{k+1} f \rangle_{H^2}\bigr)$
(`⟪noorOp (k + 1) f, noorOp (j + 1) f⟫_ℂ`) of Noor's translates of `f`. -/
def noorGramMatrix (N : ℕ) (f : HardySpace) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    ⟪noorOp (show ℕ+ from ⟨k.1 + 1, Nat.succ_pos _⟩) f,
     noorOp (show ℕ+ from ⟨j.1 + 1, Nat.succ_pos _⟩) f⟫_ℂ

/-- Explicit `Matrix.of` formula for `Papers.arxiv_2409_16489.noorGramMatrix`. -/
theorem noorGramMatrix_def (N : ℕ) (f : HardySpace) :
    noorGramMatrix N f = Matrix.of fun j k ↦
      ⟪noorOp (show ℕ+ from ⟨k.1 + 1, Nat.succ_pos _⟩) f,
       noorOp (show ℕ+ from ⟨j.1 + 1, Nat.succ_pos _⟩) f⟫_ℂ := (rfl)

@[simp]
theorem noorGramMatrix_apply (N : ℕ) (f : HardySpace) (j k : Fin N) :
    noorGramMatrix N f j k =
      ⟪noorOp (show ℕ+ from ⟨k.1 + 1, Nat.succ_pos _⟩) f,
       noorOp (show ℕ+ from ⟨j.1 + 1, Nat.succ_pos _⟩) f⟫_ℂ := (rfl)

/-- `noorGramMatrix N f` is Hermitian for every `N : ℕ` and `f : HardySpace`. -/
theorem isHermitian_noorGramMatrix (N : ℕ) (f : HardySpace) :
    (noorGramMatrix N f).IsHermitian := by
  ext j k
  simp [Matrix.conjTranspose_apply, noorGramMatrix_apply, inner_conj_symm]

/-- For every nonzero `f : HardySpace` and `N : ℕ`, `noorGramMatrix N f` is invertible. -/
theorem isUnit_noorGramMatrix (N : ℕ) {f : HardySpace} (hf : f ≠ 0) :
    IsUnit (noorGramMatrix N f) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro c₁ c₂ heq
  have hd0 : noorGramMatrix N f *ᵥ (c₁ - c₂) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  set d := c₁ - c₂
  let v : Fin N → HardySpace := fun j ↦ noorOp (show ℕ+ from ⟨j.1 + 1, Nat.succ_pos _⟩) f
  let w : HardySpace := ∑ k : Fin N, starRingEnd ℂ (d k) • v k
  have hrow (j : Fin N) : ⟪w, v j⟫_ℂ = 0 := by
    have hj := congrFun hd0 j
    simp only [Matrix.mulVec, dotProduct, noorGramMatrix_apply, Pi.zero_apply] at hj
    dsimp only [w]
    rw [sum_inner]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hj
    rw [inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hww : ⟪w, w⟫_ℂ = 0 := by
    change ⟪w, ∑ j : Fin N, starRingEnd ℂ (d j) • v j⟫_ℂ = 0
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_right, hrow j, mul_zero]
  have hw0 : w = 0 := inner_self_eq_zero.mp hww
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_noorOp_of_ne_zero hf N)
    (fun k ↦ starRingEnd ℂ (d k)) hw0
  ext k
  exact sub_eq_zero.mp ((starRingEnd ℂ).injective ((hlin k).trans (map_zero _).symm))

/-- Right-hand side vector $\frac{1}{\sqrt{2}}\bigl(\overline{f(0) - f'(0)}, 0, \dots, 0\bigr)^T$
of the Noor Gram system for `normalizedNoorAleph`. -/
def noorGramRhs (N : ℕ) (f : HardySpace) : Fin N → ℂ :=
  fun j ↦ if (j : ℕ) = 0 then
    (Real.sqrt 2 : ℂ)⁻¹ * star (f.diskFunction 0 - deriv f.diskFunction 0)
  else 0

/-- Explicit formula for `Papers.arxiv_2409_16489.noorGramRhs`. -/
theorem noorGramRhs_def (N : ℕ) (f : HardySpace) :
    noorGramRhs N f = fun j : Fin N ↦ if (j : ℕ) = 0 then
      (Real.sqrt 2 : ℂ)⁻¹ * star (f.diskFunction 0 - deriv f.diskFunction 0)
    else 0 := (rfl)

@[simp]
theorem noorGramRhs_apply (N : ℕ) (f : HardySpace) (j : Fin N) :
    noorGramRhs N f j = if (j : ℕ) = 0 then
      (Real.sqrt 2 : ℂ)⁻¹ * star (f.diskFunction 0 - deriv f.diskFunction 0)
    else 0 := (rfl)

/-- For `f ≠ 0`, `noorGramMatrix N f *ᵥ c = noorGramRhs N f` has the unique solution
`c = (noorGramMatrix N f)⁻¹ *ᵥ noorGramRhs N f`. -/
theorem noorGramMatrix_mulVec_eq_noorGramRhs_iff {N : ℕ} {f : HardySpace} (hf : f ≠ 0)
    (c : Fin N → ℂ) :
    noorGramMatrix N f *ᵥ c = noorGramRhs N f ↔
      c = (noorGramMatrix N f)⁻¹ *ᵥ noorGramRhs N f := by
  have hdet : IsUnit (noorGramMatrix N f).det :=
    (noorGramMatrix N f).isUnit_iff_isUnit_det.mp (isUnit_noorGramMatrix N hf)
  constructor
  · intro hc
    rw [← hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma noorGramRhs_eq_inner_normalizedNoorAleph (N : ℕ) (f : HardySpace)
    (j : Fin (N + 1)) :
    noorGramRhs (N + 1) f j =
      ⟪noorOp (show ℕ+ from ⟨j.1 + 1, Nat.succ_pos _⟩) f, normalizedNoorAleph⟫_ℂ := by
  rw [noorGramRhs_apply]
  split_ifs with hj0
  · have h1 : (show ℕ+ from ⟨j.1 + 1, Nat.succ_pos _⟩) = 1 := by
      apply PNat.eq; change j.1 + 1 = 1; omega
    rw [h1, noorOp_one, ContinuousLinearMap.id_apply, normalizedNoorAleph_def,
      inner_smul_right, inner_oneSubShiftVec_right]
  · have hne1 : (show ℕ+ from ⟨j.1 + 1, Nat.succ_pos _⟩) ≠ 1 := by
      intro h1
      have hv : j.1 + 1 = 1 := congrArg Subtype.val h1
      omega
    have hop_ne : noorOp (show ℕ+ from ⟨j.1 + 1, Nat.succ_pos _⟩) ≠ 1 := fun h ↦
      hne1 (noorOp_injective (h.trans noorOp_one.symm))
    symm
    exact isForwardOperatorMonoid_noorMonoid.inner_apply_left_eq_zero_of_isAlephFor
      isAlephFor_noorMonoid_normalizedNoorAleph f (mem_noorMonoid_iff.mpr ⟨_, rfl⟩) hop_ne

private lemma inner_normalizedNoorAleph_left (f : HardySpace) :
    ⟪normalizedNoorAleph, f⟫_ℂ =
      (Real.sqrt 2 : ℂ)⁻¹ * (f.diskFunction 0 - deriv f.diskFunction 0) := by
  rw [normalizedNoorAleph_def, inner_smul_left, inner_oneSubShiftVec_left,
    map_inv₀, Complex.conj_ofReal]

/-- Fundamental identity linking the initial coordinate `c 0` of any solution to
`noorGramMatrix (N + 1) f *ᵥ c = noorGramRhs (N + 1) f` (`f ≠ 0`) to the squared norm of the
`(N + 1)`-th optimal approximant to `normalizedNoorAleph`. -/
private lemma norm_optimalApproximant_normalizedNoorAleph_sq_eq {N : ℕ} {f : HardySpace}
    (hf : f ≠ 0) {c : Fin (N + 1) → ℂ}
    (hc : noorGramMatrix (N + 1) f *ᵥ c = noorGramRhs (N + 1) f) :
    ((‖optimalApproximant (extendFromOne noorOp)
        1 (N + 1) f normalizedNoorAleph‖ ^ 2 : ℝ) : ℂ) =
      c 0 * ((Real.sqrt 2 : ℂ)⁻¹ * (f.diskFunction 0 - deriv f.diskFunction 0)) := by
  have hc_inv : c = (noorGramMatrix (N + 1) f)⁻¹ *ᵥ noorGramRhs (N + 1) f :=
    (noorGramMatrix_mulVec_eq_noorGramRhs_iff hf c).mp hc
  let b : Fin (N + 1) → ℂ :=
    ((noorGramMatrix (N + 1) f).transpose)⁻¹ *ᵥ noorGramRhs (N + 1) f
  have hc0_eq_b0 : c 0 = b 0 := by
    rw [hc_inv]
    exact inv_mulVec_zero_eq_transpose_of_isHermitian
      (isHermitian_noorGramMatrix (N + 1) f) (isUnit_noorGramMatrix (N + 1) hf)
      fun i hi ↦ by
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [noorGramRhs_apply, hi0]
  have hdet_tr : IsUnit (noorGramMatrix (N + 1) f).transpose.det := by
    rw [Matrix.det_transpose]
    exact (noorGramMatrix (N + 1) f).isUnit_iff_isUnit_det.mp (isUnit_noorGramMatrix (N + 1) hf)
  have hb_sys : (noorGramMatrix (N + 1) f).transpose *ᵥ b = noorGramRhs (N + 1) f := by
    dsimp only [b]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_tr, Matrix.one_mulVec]
  let bNat : ℕ → ℂ := fun m ↦
    if hm : 1 ≤ m ∧ m ≤ N + 1 then b ⟨m - 1, by omega⟩ else 0
  have hbNat_one : bNat 1 = c 0 := by
    dsimp only [bNat]
    split_ifs with h1
    · exact hc0_eq_b0.symm
    · exact absurd ⟨le_rfl, Nat.le_add_left 1 N⟩ h1
  have hopt_eq : optimalApproximant (extendFromOne noorOp)
      1 (N + 1) f normalizedNoorAleph =
      ∑ m ∈ Finset.Icc 1 (N + 1), bNat m • extendFromOne noorOp m f := by
    symm
    refine (sum_mul_inner_eq_iff_eq_optimalApproximant
      (extendFromOne noorOp) 1 (N + 1) f normalizedNoorAleph bNat).mpr ?_
    intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    let kf : Fin (N + 1) := ⟨k - 1, by omega⟩
    have hrow := congrFun hb_sys kf
    rw [noorGramRhs_eq_inner_normalizedNoorAleph] at hrow
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, noorGramMatrix_apply] at hrow
    have hk_ext : extendFromOne noorOp k =
        noorOp (show ℕ+ from ⟨kf.1 + 1, Nat.succ_pos _⟩) := by
      rw [extendFromOne_of_one_le noorOp hk1]
      congr 1; apply PNat.eq; dsimp [kf]; omega
    rw [hk_ext, ← hrow]
    have hbij : ∑ m ∈ Finset.Icc 1 (N + 1),
        bNat m * ⟪noorOp (show ℕ+ from ⟨kf.1 + 1, Nat.succ_pos _⟩) f,
          extendFromOne noorOp m f⟫_ℂ =
        ∑ j : Fin (N + 1),
          ⟪noorOp (show ℕ+ from ⟨kf.1 + 1, Nat.succ_pos _⟩) f,
            noorOp (show ℕ+ from ⟨j.1 + 1, Nat.succ_pos _⟩) f⟫_ℂ * b j := by
      refine Finset.sum_bij (fun m hm ↦ (⟨m - 1, by
          have := Finset.mem_Icc.mp hm; omega⟩ : Fin (N + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by
          have h1 := Finset.mem_Icc.mp hm₁
          have h2 := Finset.mem_Icc.mp hm₂
          have hv : m₁ - 1 = m₂ - 1 := congrArg Fin.val h
          omega)
        (fun j _ ↦ ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩) ?_
      intro m hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
      have hb_m : bNat m = b ⟨m - 1, by omega⟩ := by
        dsimp only [bNat]
        split_ifs with hm'
        · rfl
        · exact absurd ⟨hm1, hmN⟩ hm'
      have hm_ext : extendFromOne noorOp m =
          noorOp (show ℕ+ from ⟨(m - 1) + 1, Nat.succ_pos _⟩) := by
        rw [extendFromOne_of_one_le noorOp hm1]
        congr 1; apply PNat.eq; dsimp; omega
      rw [hb_m, hm_ext, mul_comm]
    exact hbij
  rw [isForwardOperatorMonoid_noorMonoid.norm_optimalApproximant_aleph_sq
      isForwardEnumeration_noorMonoid isAlephFor_noorMonoid_normalizedNoorAleph
      (Nat.le_add_left 1 N) hopt_eq,
    hbNat_one, inner_normalizedNoorAleph_left]

/-- Per-function Gram-system characterization of `noorMonoid`-cyclicity: for `f : HardySpace` with
`f.diskFunction 0 ≠ deriv f.diskFunction 0` and Gram solutions
`noorGramMatrix (N + 1) f *ᵥ c N = noorGramRhs (N + 1) f`, `f` is `noorMonoid`-cyclic if and only
if `c N 0 → √2 / (f.diskFunction 0 - deriv f.diskFunction 0)` as `N → ∞`. -/
theorem isCyclicFor_noorMonoid_iff_tendsto_noorGram_sol {f : HardySpace}
    (hf : f.diskFunction 0 ≠ deriv f.diskFunction 0)
    {c : (N : ℕ) → Fin (N + 1) → ℂ}
    (hc : ∀ N : ℕ, noorGramMatrix (N + 1) f *ᵥ c N = noorGramRhs (N + 1) f) :
    IsCyclicFor noorMonoid f ↔
      Filter.Tendsto (fun N ↦ c N 0) Filter.atTop
        (𝓝 ((Real.sqrt 2 : ℂ) / (f.diskFunction 0 - deriv f.diskFunction 0))) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [diskFunction_zero_eq_repr, deriv_diskFunction_zero, map_zero] at hf
    exact hf rfl
  set w : ℂ := f.diskFunction 0 - deriv f.diskFunction 0
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hf
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  rw [isForwardOperatorMonoid_noorMonoid.isCyclicFor_iff_tendsto_norm_optimalApproximant
      isForwardEnumeration_noorMonoid isAlephFor_noorMonoid_normalizedNoorAleph.isCyclicFor,
    norm_normalizedNoorAleph, ← tendsto_add_atTop_iff_nat 1]
  let r : ℕ → ℝ := fun N ↦
    ‖optimalApproximant (extendFromOne noorOp) 1 (N + 1) f normalizedNoorAleph‖
  have hid (N : ℕ) : ((r N ^ 2 : ℝ) : ℂ) = c N 0 * ((Real.sqrt 2 : ℂ)⁻¹ * w) :=
    norm_optimalApproximant_normalizedNoorAleph_sq_eq hf0 (hc N)
  constructor
  · intro hr
    have hr2 : Tendsto (fun N ↦ ((r N ^ 2 : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have hp : Tendsto (fun N ↦ r N ^ 2) atTop (𝓝 1) := by
        have h := hr.pow 2; rwa [one_pow] at h
      exact (Complex.continuous_ofReal.tendsto 1).comp hp
    simp_rw [hid] at hr2
    have hmul := hr2.mul_const ((Real.sqrt 2 : ℂ) / w)
    rw [one_mul] at hmul
    refine hmul.congr fun N ↦ ?_
    field_simp [hw0, hsqrt2]
  · intro hc_tend
    have hmul := hc_tend.mul_const ((Real.sqrt 2 : ℂ)⁻¹ * w)
    have htarget : ((Real.sqrt 2 : ℂ) / w) * ((Real.sqrt 2 : ℂ)⁻¹ * w) = 1 := by
      field_simp [hw0, hsqrt2]
    rw [htarget] at hmul
    simp_rw [← hid] at hmul
    have hre0 : Tendsto (fun N ↦ (((r N ^ 2 : ℝ) : ℂ)).re) atTop (𝓝 (1 : ℂ).re) :=
      (Complex.continuous_re.tendsto 1).comp hmul
    have hre : Tendsto (fun N ↦ r N ^ 2) atTop (𝓝 1) := by
      simpa only [Complex.ofReal_re, Complex.one_re] using hre0
    have hsqrt : Tendsto (fun N ↦ √(r N ^ 2)) atTop (𝓝 √1) :=
      (Real.continuous_sqrt.tendsto 1).comp hre
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Gram-System Reformulation of the Riemann Hypothesis** (with conjugated denominator
$\overline{f(0) - f'(0)}$): `RiemannHypothesis` holds if and only if there exists
$f \in \mathrm{cl}_{H^2}(\mathcal{N})$ with $f(0) \ne f'(0)$ and solutions $c^{(N)}$ to
`noorGramMatrix (N + 1) f *ᵥ c N = noorGramRhs (N + 1) f` whose first entry converges to
$\sqrt{2} / \overline{f(0) - f'(0)}$. -/
theorem riemannHypothesis_iff_exists_noorSpan_closure_gram_tendsto_conj :
    RiemannHypothesis ↔
      ∃ f ∈ noorSpan.topologicalClosure,
        f.diskFunction 0 ≠ deriv f.diskFunction 0 ∧
        ∃ c : (N : ℕ) → Fin (N + 1) → ℂ,
          (∀ N : ℕ, noorGramMatrix (N + 1) f *ᵥ c N = noorGramRhs (N + 1) f) ∧
          Filter.Tendsto (fun N ↦ c N 0) Filter.atTop
            (𝓝 ((Real.sqrt 2 : ℂ) / star (f.diskFunction 0 - deriv f.diskFunction 0))) := by
  constructor
  · intro hRH
    have htop := baezDuarte_noor_completeness hRH
    have hw_eq : oneSubShiftVec.diskFunction 0 - deriv oneSubShiftVec.diskFunction 0 = 2 := by
      rw [← inner_oneSubShiftVec_left, inner_self_eq_norm_sq_to_K]
      have hsq : ((‖oneSubShiftVec‖ ^ 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast norm_sq_oneSubShiftVec
      simpa [Complex.ofReal_pow] using hsq
    have hne : oneSubShiftVec.diskFunction 0 ≠ deriv oneSubShiftVec.diskFunction 0 := by
      intro heq
      rw [heq, sub_self] at hw_eq
      norm_num at hw_eq
    let c : (N : ℕ) → Fin (N + 1) → ℂ := fun N ↦
      (noorGramMatrix (N + 1) oneSubShiftVec)⁻¹ *ᵥ noorGramRhs (N + 1) oneSubShiftVec
    have hc (N : ℕ) :
        noorGramMatrix (N + 1) oneSubShiftVec *ᵥ c N = noorGramRhs (N + 1) oneSubShiftVec :=
      (noorGramMatrix_mulVec_eq_noorGramRhs_iff oneSubShiftVec_ne_zero (c N)).mpr rfl
    have htend := (isCyclicFor_noorMonoid_iff_tendsto_noorGram_sol hne hc).mp
      isCyclicFor_noorMonoid_oneSubShiftVec
    refine ⟨oneSubShiftVec, by rw [htop]; trivial, hne, c, hc, ?_⟩
    rw [hw_eq] at htend ⊢
    simpa using htend
  · rintro ⟨f, hf_mem, hf_ne, c, hc, htend⟩
    have hf0 : f ≠ 0 := by
      rintro rfl
      rw [diskFunction_zero_eq_repr, deriv_diskFunction_zero, map_zero] at hf_ne
      exact hf_ne rfl
    set w : ℂ := f.diskFunction 0 - deriv f.diskFunction 0
    have hw0 : w ≠ 0 := sub_ne_zero.mpr hf_ne
    have hstar_w0 : star w ≠ 0 := star_ne_zero.mpr hw0
    have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
    let r : ℕ → ℝ := fun N ↦
      ‖optimalApproximant (extendFromOne noorOp) 1 (N + 1) f normalizedNoorAleph‖ ^ 2
    have hid (N : ℕ) : ((r N : ℝ) : ℂ) = c N 0 * ((Real.sqrt 2 : ℂ)⁻¹ * w) :=
      norm_optimalApproximant_normalizedNoorAleph_sq_eq hf0 (hc N)
    set z : ℂ := w / star w
    have hz_lim : Tendsto (fun N ↦ ((r N : ℝ) : ℂ)) atTop (𝓝 z) := by
      simp_rw [hid]
      have hm := htend.mul_const ((Real.sqrt 2 : ℂ)⁻¹ * w)
      have htarget : ((Real.sqrt 2 : ℂ) / star w) * ((Real.sqrt 2 : ℂ)⁻¹ * w) = z := by
        dsimp only [z]
        field_simp [hstar_w0, hsqrt2]
      rwa [htarget] at hm
    have hz_im : z.im = 0 := by
      have him : Tendsto (fun N ↦ (((r N : ℝ) : ℂ)).im) atTop (𝓝 z.im) :=
        (Complex.continuous_im.tendsto z).comp hz_lim
      simp only [Complex.ofReal_im] at him
      exact (tendsto_nhds_unique tendsto_const_nhds him).symm
    have hz_re_nonneg : 0 ≤ z.re := by
      have hre : Tendsto r atTop (𝓝 z.re) := by
        have h0 := (Complex.continuous_re.tendsto z).comp hz_lim
        simpa only [Function.comp_def, Complex.ofReal_re] using h0
      exact ge_of_tendsto' hre fun N ↦ sq_nonneg _
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]
      rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hw0)]
    have hz_eq_one : z = 1 := by
      have hz_real : (z.re : ℂ) = z := Complex.ext rfl hz_im.symm
      rw [← hz_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz_re_nonneg] at hz_norm
      rw [← hz_real, hz_norm, Complex.ofReal_one]
    have hstar_eq : star w = w := by
      dsimp only [z] at hz_eq_one
      exact ((div_eq_one_iff_eq hstar_w0).mp hz_eq_one).symm
    rw [hstar_eq] at htend
    have hf_cyc : IsCyclicFor noorMonoid f :=
      (isCyclicFor_noorMonoid_iff_tendsto_noorGram_sol hf_ne hc).mpr htend
    exact riemannHypothesis_of_exists_mem_topologicalClosure_noorSpan_isCyclicFor
      ⟨f, hf_mem, hf_cyc⟩

/-- Companion Gram-system reformulation of `RiemannHypothesis` with un-conjugated denominator
`f.diskFunction 0 - deriv f.diskFunction 0`. -/
theorem riemannHypothesis_iff_exists_noorSpan_closure_gram_tendsto :
    RiemannHypothesis ↔
      ∃ f ∈ noorSpan.topologicalClosure,
        f.diskFunction 0 ≠ deriv f.diskFunction 0 ∧
        ∃ c : (N : ℕ) → Fin (N + 1) → ℂ,
          (∀ N : ℕ, noorGramMatrix (N + 1) f *ᵥ c N = noorGramRhs (N + 1) f) ∧
          Filter.Tendsto (fun N ↦ c N 0) Filter.atTop
            (𝓝 ((Real.sqrt 2 : ℂ) / (f.diskFunction 0 - deriv f.diskFunction 0))) := by
  constructor
  · intro hRH
    have htop := baezDuarte_noor_completeness hRH
    have hw_eq : oneSubShiftVec.diskFunction 0 - deriv oneSubShiftVec.diskFunction 0 = 2 := by
      rw [← inner_oneSubShiftVec_left, inner_self_eq_norm_sq_to_K]
      have hsq : ((‖oneSubShiftVec‖ ^ 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast norm_sq_oneSubShiftVec
      simpa [Complex.ofReal_pow] using hsq
    have hne : oneSubShiftVec.diskFunction 0 ≠ deriv oneSubShiftVec.diskFunction 0 := by
      intro heq; rw [heq, sub_self] at hw_eq; norm_num at hw_eq
    let c : (N : ℕ) → Fin (N + 1) → ℂ := fun N ↦
      (noorGramMatrix (N + 1) oneSubShiftVec)⁻¹ *ᵥ noorGramRhs (N + 1) oneSubShiftVec
    have hc (N : ℕ) :
        noorGramMatrix (N + 1) oneSubShiftVec *ᵥ c N = noorGramRhs (N + 1) oneSubShiftVec :=
      (noorGramMatrix_mulVec_eq_noorGramRhs_iff oneSubShiftVec_ne_zero (c N)).mpr rfl
    exact ⟨oneSubShiftVec, by rw [htop]; trivial, hne, c, hc,
      (isCyclicFor_noorMonoid_iff_tendsto_noorGram_sol hne hc).mp
        isCyclicFor_noorMonoid_oneSubShiftVec⟩
  · rintro ⟨f, hf_mem, hf_ne, c, hc, htend⟩
    exact riemannHypothesis_of_exists_mem_topologicalClosure_noorSpan_isCyclicFor
      ⟨f, hf_mem, (isCyclicFor_noorMonoid_iff_tendsto_noorGram_sol hf_ne hc).mpr htend⟩

/-- Unconditional intended-domain non-vacuity witness on `noorLog 2`: $h_2$ lies in
`noorSpan.topologicalClosure`, satisfies $h_2(0) - h_2'(0) = -1 \ne 0$, and has a unique Gram
system solution at every truncation order $N + 1$. -/
theorem noorLog_two_mem_and_diskFunction_zero_ne_deriv_and_existsUnique_gram :
    noorLog 2 ∈ noorSpan.topologicalClosure ∧
    (noorLog 2).diskFunction 0 ≠ deriv (noorLog 2).diskFunction 0 ∧
    ∀ N : ℕ, ∃! c : Fin (N + 1) → ℂ,
      noorGramMatrix (N + 1) (noorLog 2) *ᵥ c = noorGramRhs (N + 1) (noorLog 2) := by
  have hmem : noorLog 2 ∈ noorSpan.topologicalClosure :=
    Submodule.le_topologicalClosure _ (noorLog_mem_noorSpan (by decide : 1 ≤ 2))
  have hne : (noorLog 2).diskFunction 0 ≠ deriv (noorLog 2).diskFunction 0 := by
    rw [diskFunction_zero_eq_repr, deriv_diskFunction_zero, hardyBasis_repr_noorLog,
      hardyBasis_repr_noorLog]
    intro heq
    have hreal : noorLogCoeff 2 0 = noorLogCoeff 2 1 := Complex.ofReal_injective heq
    rw [noorLogCoeff_zero_right (by decide : (2 : ℕ) ≠ 0),
      noorLogCoeff_of_ne_zero (by decide : (2 : ℕ) ≠ 0) 1] at hreal
    have hsum1 : ∑ m ∈ Finset.Icc (1 : ℕ) 1, (m : ℝ)⁻¹ = 1 := by simp
    have hsum0 : ∑ j ∈ Finset.Icc (1 : ℕ) (1 / 2), (j : ℝ)⁻¹ = 0 := by simp
    rw [hsum1, hsum0] at hreal
    linarith
  have h2_ne : noorLog 2 ≠ 0 := noorLog_ne_zero_of_two_le (by decide : 2 ≤ 2)
  refine ⟨hmem, hne, fun N ↦ ⟨(noorGramMatrix (N + 1) (noorLog 2))⁻¹ *ᵥ
    noorGramRhs (N + 1) (noorLog 2), ?_, ?_⟩⟩
  · exact (noorGramMatrix_mulVec_eq_noorGramRhs_iff h2_ne _).mpr rfl
  · intro c hc
    exact (noorGramMatrix_mulVec_eq_noorGramRhs_iff h2_ne c).mp hc

end GramReformulation

end Papers.arxiv_2409_16489
