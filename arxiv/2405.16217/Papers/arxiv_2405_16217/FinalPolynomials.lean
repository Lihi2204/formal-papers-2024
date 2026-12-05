module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Lundgaard and Andreas Bøgh Poulsen,
   "Gröbner bases and final polynomials", arXiv:2405.16217 (v1),
   https://arxiv.org/abs/2405.16217v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import TauCeti.RingTheory.Nullstellensatz

/-!
# Final Polynomials, Extended Final Polynomials, and Graph Ideals

This module formalizes the algebraic theory of final polynomials, extended final polynomials, their
associated graph and deformed graph ideals, explicit Bézout constructions, and their connection to
the weak Hilbert Nullstellensatz for multivariate polynomial systems, following Peter Lundgaard and
Andreas Bøgh Poulsen, *Gröbner bases and final polynomials* (`arXiv:2405.16217v1`).

Given a family `f : ι → MvPolynomial σ R` of polynomials in `R[x_s : s ∈ σ]`:

- `Papers.arxiv_2405_16217.finalEval f` substitutes `X (Sum.inl s) ↦ X s` and `X (Sum.inr i) ↦ f i`,
  while `Papers.arxiv_2405_16217.finalZeroEval` substitutes `X (Sum.inl s) ↦ X s` and
  `X (Sum.inr i) ↦ 0`.
- `Papers.arxiv_2405_16217.IsFinalPolynomial f p` states that `p ∈ R[x, y]` vanishes under
  `finalEval f` and specializes under `finalZeroEval` to a nonzero constant `C c` (`c ≠ 0`).
- `Papers.arxiv_2405_16217.finalGraphIdeal f` is the graph ideal `⟨y_i - f_i : i ∈ ι⟩`, which
  coincides over any commutative ring with the kernel of `finalEval f`.
- Adjoining a deformation variable `z` (`Option.none` in `Option (σ ⊕ ι)`),
  `Papers.arxiv_2405_16217.extendedFinalEval f` substitutes `y_i ↦ z * f_i` while keeping `z` and
  `x_s` fixed, and `Papers.arxiv_2405_16217.extendedFinalZeroEval` substitutes `y_i ↦ 0`.
- `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial f p` states that `p ∈ R[z, x, y]` vanishes
  under `extendedFinalEval f` and specializes under `extendedFinalZeroEval` to `C c * X none` for
  some `c ≠ 0`.
- `Papers.arxiv_2405_16217.extendedFinalGraphIdeal f` is the deformed graph ideal
  `⟨y_i - z * f_i : i ∈ ι⟩`, which coincides over any commutative ring with the kernel of
  `extendedFinalEval f`.

## Main declarations

- **Final polynomial evaluations and predicate**:
  - `Papers.arxiv_2405_16217.finalEval`, `Papers.arxiv_2405_16217.finalZeroEval`.
  - `Papers.arxiv_2405_16217.IsFinalPolynomial`, `Papers.arxiv_2405_16217.isFinalPolynomial_iff`,
    `Papers.arxiv_2405_16217.isFinalPolynomial_iff_aeval`,
    `Papers.arxiv_2405_16217.IsFinalPolynomial.ne_zero`,
    `Papers.arxiv_2405_16217.IsFinalPolynomial.setOf_forall_aeval_eq_zero_eq_empty`.
- **Graph ideal and Bézout final polynomials**:
  - `Papers.arxiv_2405_16217.finalGraphIdeal`,
    `Papers.arxiv_2405_16217.sub_rename_inl_finalEval_mem_finalGraphIdeal`,
    `Papers.arxiv_2405_16217.mem_finalGraphIdeal_iff`,
    `Papers.arxiv_2405_16217.IsFinalPolynomial.mem_finalGraphIdeal`,
    `Papers.arxiv_2405_16217.one_notMem_finalGraphIdeal`.
  - `Papers.arxiv_2405_16217.bezoutFinalPolynomial`,
    `Papers.arxiv_2405_16217.isFinalPolynomial_bezoutFinalPolynomial`,
    `Papers.arxiv_2405_16217.bezoutFinalPolynomialFinsupp`,
    `Papers.arxiv_2405_16217.isFinalPolynomial_bezoutFinalPolynomialFinsupp`.
- **Weak Nullstellensatz and final polynomial characterizations**:
  - `Papers.arxiv_2405_16217.zeroLocus_span_range`,
    `Papers.arxiv_2405_16217.IsFinalPolynomial.zeroLocus_eq_empty`,
    `Papers.arxiv_2405_16217.exists_isFinalPolynomial_iff_one_mem_span`.
  - `Papers.arxiv_2405_16217.zeroLocus_span_range_eq_empty_iff_one_mem`,
    `Papers.arxiv_2405_16217.setOf_forall_aeval_eq_zero_eq_empty_iff_one_mem_span`,
    `Papers.arxiv_2405_16217.exists_isFinalPolynomial_iff_zeroLocus_eq_empty`.
- **Extended final polynomials and deformed graph ideal**:
  - `Papers.arxiv_2405_16217.extendedFinalEval`, `Papers.arxiv_2405_16217.extendedFinalZeroEval`,
    `Papers.arxiv_2405_16217.aeval_optionElim_zero_X_extendedFinalEval_rename_some`.
  - `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial`,
    `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_iff`,
    `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_iff_aeval`,
    `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial.ne_zero`,
    `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial.isFinalPolynomial_aeval_one`.
  - `Papers.arxiv_2405_16217.extendedFinalGraphIdeal`,
    `Papers.arxiv_2405_16217.sub_rename_extendedFinalEval_mem_extendedFinalGraphIdeal`,
    `Papers.arxiv_2405_16217.mem_extendedFinalGraphIdeal_iff`,
    `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial.mem_extendedFinalGraphIdeal`,
    `Papers.arxiv_2405_16217.one_notMem_extendedFinalGraphIdeal`,
    `Papers.arxiv_2405_16217.X_none_notMem_extendedFinalGraphIdeal`.
  - `Papers.arxiv_2405_16217.bezoutExtendedFinalPolynomial`,
    `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_bezoutExtendedFinalPolynomial`,
    `Papers.arxiv_2405_16217.bezoutExtendedFinalPolynomialFinsupp`,
    `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_bezoutExtendedFinalPolynomialFinsupp`,
    `Papers.arxiv_2405_16217.exists_isExtendedFinalPolynomial_iff_one_mem_span`,
    `Papers.arxiv_2405_16217.exists_isExtendedFinalPolynomial_iff_zeroLocus_eq_empty`.

## Source correspondence

Coverage of `kort.tex` (`arXiv:2405.16217v1`):
- Section 1 (`kort.tex`, lines 124–146):
  - Unlabelled Definition 1.1 (`lines 130–136`, final polynomials):
    `Papers.arxiv_2405_16217.finalEval`, `Papers.arxiv_2405_16217.finalZeroEval`,
    `Papers.arxiv_2405_16217.IsFinalPolynomial`,
    `Papers.arxiv_2405_16217.isFinalPolynomial_iff_aeval`.
  - Weak Hilbert Nullstellensatz (`lines 138–140`):
    `Papers.arxiv_2405_16217.zeroLocus_span_range`,
    `Papers.arxiv_2405_16217.zeroLocus_span_range_eq_empty_iff_one_mem`,
    `Papers.arxiv_2405_16217.setOf_forall_aeval_eq_zero_eq_empty_iff_one_mem_span`.
  - Empty common zero locus and Bézout final polynomial (`lines 142–145`):
    `Papers.arxiv_2405_16217.IsFinalPolynomial.setOf_forall_aeval_eq_zero_eq_empty`,
    `Papers.arxiv_2405_16217.IsFinalPolynomial.zeroLocus_eq_empty`,
    `Papers.arxiv_2405_16217.bezoutFinalPolynomial`,
    `Papers.arxiv_2405_16217.isFinalPolynomial_bezoutFinalPolynomial`,
    `Papers.arxiv_2405_16217.bezoutFinalPolynomialFinsupp`,
    `Papers.arxiv_2405_16217.isFinalPolynomial_bezoutFinalPolynomialFinsupp`,
    `Papers.arxiv_2405_16217.exists_isFinalPolynomial_iff_one_mem_span`,
    `Papers.arxiv_2405_16217.exists_isFinalPolynomial_iff_zeroLocus_eq_empty`.
- Section 2 (`kort.tex`, line 161, graph ideal $I = \langle y_1 - f_1, \dots, y_k - f_k \rangle$):
  - `Papers.arxiv_2405_16217.finalGraphIdeal`,
    `Papers.arxiv_2405_16217.sub_rename_inl_finalEval_mem_finalGraphIdeal`,
    `Papers.arxiv_2405_16217.mem_finalGraphIdeal_iff`,
    `Papers.arxiv_2405_16217.IsFinalPolynomial.mem_finalGraphIdeal`,
    `Papers.arxiv_2405_16217.one_notMem_finalGraphIdeal`.
- Section 3 (`kort.tex`, lines 184–203):
  - Definition 3.1 (`lines 184–191`, extended final polynomials):
    `Papers.arxiv_2405_16217.extendedFinalEval`, `Papers.arxiv_2405_16217.extendedFinalZeroEval`,
    `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial`,
    `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_iff_aeval`.
  - Remark 3.2 (`lines 192–203`, specialization $z = 1$,
    Bézout extended final polynomial $z - \sum_i \lambda_i y_i$, and membership in $\widehat{I}$):
    `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial.isFinalPolynomial_aeval_one`,
    `Papers.arxiv_2405_16217.bezoutExtendedFinalPolynomial`,
    `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_bezoutExtendedFinalPolynomial`,
    `Papers.arxiv_2405_16217.bezoutExtendedFinalPolynomialFinsupp`,
    `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_bezoutExtendedFinalPolynomialFinsupp`,
    `Papers.arxiv_2405_16217.extendedFinalGraphIdeal`,
    `Papers.arxiv_2405_16217.sub_rename_extendedFinalEval_mem_extendedFinalGraphIdeal`,
    `Papers.arxiv_2405_16217.mem_extendedFinalGraphIdeal_iff`,
    `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial.mem_extendedFinalGraphIdeal`,
    `Papers.arxiv_2405_16217.one_notMem_extendedFinalGraphIdeal`,
    `Papers.arxiv_2405_16217.X_none_notMem_extendedFinalGraphIdeal`.
-/

@[expose] public section

namespace Papers.arxiv_2405_16217

open MvPolynomial

/-! ### Final Polynomials and Evaluation Maps -/

section FinalSemiring

variable {σ ι R : Type*} [CommSemiring R]

/-- Evaluation `R`-algebra homomorphism `R[x, y] →ₐ[R] R[x]` substituting `X (Sum.inl s) ↦ X s`
and `X (Sum.inr i) ↦ f i`. -/
noncomputable def finalEval (f : ι → MvPolynomial σ R) :
    MvPolynomial (σ ⊕ ι) R →ₐ[R] MvPolynomial σ R :=
  aeval (Sum.elim X f)

/-- Definitional expansion of `finalEval` as `aeval (Sum.elim X f)`. -/
theorem finalEval_def (f : ι → MvPolynomial σ R) :
    finalEval f = aeval (Sum.elim X f) :=
  rfl

/-- Pointwise expansion of `finalEval` as `aeval (Sum.elim X f) p`. -/
theorem finalEval_apply (f : ι → MvPolynomial σ R) (p : MvPolynomial (σ ⊕ ι) R) :
    finalEval f p = aeval (Sum.elim X f) p :=
  rfl

/-- Zero-specialization `R`-algebra homomorphism `R[x, y] →ₐ[R] R[x]` substituting
`X (Sum.inl s) ↦ X s` and `X (Sum.inr i) ↦ 0`. -/
noncomputable def finalZeroEval : MvPolynomial (σ ⊕ ι) R →ₐ[R] MvPolynomial σ R :=
  aeval (Sum.elim X 0)

/-- Definitional expansion of `finalZeroEval` as `aeval (Sum.elim X 0)`. -/
theorem finalZeroEval_def :
    (finalZeroEval : MvPolynomial (σ ⊕ ι) R →ₐ[R] MvPolynomial σ R) = aeval (Sum.elim X 0) :=
  rfl

/-- Pointwise expansion of `finalZeroEval` as `aeval (Sum.elim X 0) p`. -/
theorem finalZeroEval_apply (p : MvPolynomial (σ ⊕ ι) R) :
    finalZeroEval p = aeval (Sum.elim X 0) p :=
  rfl

@[simp, grind =]
theorem finalEval_zero : finalEval (0 : ι → MvPolynomial σ R) = finalZeroEval :=
  rfl

@[simp, grind =]
theorem finalEval_X_inl (f : ι → MvPolynomial σ R) (s : σ) :
    finalEval f (X (Sum.inl s)) = X s := by
  simp [finalEval_def]

@[simp, grind =]
theorem finalEval_X_inr (f : ι → MvPolynomial σ R) (i : ι) :
    finalEval f (X (Sum.inr i)) = f i := by
  simp [finalEval_def]

/-- Evaluating a scalar constant `C r` under `finalEval` returns `C r`. -/
@[grind =]
theorem finalEval_C (f : ι → MvPolynomial σ R) (r : R) :
    finalEval f (C r) = C r :=
  algHom_C (finalEval f) r

@[simp, grind =]
theorem finalEval_rename_inl (f : ι → MvPolynomial σ R) (q : MvPolynomial σ R) :
    finalEval f (rename Sum.inl q) = q := by
  rw [finalEval_apply, aeval_rename]
  exact aeval_X_left_apply q

@[simp, grind =]
theorem finalZeroEval_X_inl (s : σ) :
    finalZeroEval (X (Sum.inl s) : MvPolynomial (σ ⊕ ι) R) = X s := by
  simp [finalZeroEval_def]

@[simp, grind =]
theorem finalZeroEval_X_inr (i : ι) :
    finalZeroEval (X (Sum.inr i) : MvPolynomial (σ ⊕ ι) R) = 0 := by
  simp [finalZeroEval_def]

/-- Evaluating a scalar constant `C r` under `finalZeroEval` returns `C r`. -/
@[grind =]
theorem finalZeroEval_C (r : R) :
    finalZeroEval (C r : MvPolynomial (σ ⊕ ι) R) = C r :=
  algHom_C finalZeroEval r

@[simp, grind =]
theorem finalZeroEval_rename_inl (q : MvPolynomial σ R) :
    finalZeroEval (rename (Sum.inl : σ → σ ⊕ ι) q) = q :=
  finalEval_rename_inl 0 q

/-- A polynomial `p ∈ R[x, y]` is a **final polynomial** for `f : ι → MvPolynomial σ R` if
`p(x, f(x)) = 0` and `p(x, 0) = C c` for some nonzero scalar `c : R`. -/
def IsFinalPolynomial (f : ι → MvPolynomial σ R) (p : MvPolynomial (σ ⊕ ι) R) : Prop :=
  finalEval f p = 0 ∧ ∃ c : R, c ≠ 0 ∧ finalZeroEval p = C c

/-- Definitional expansion of `IsFinalPolynomial`. -/
theorem isFinalPolynomial_def (f : ι → MvPolynomial σ R) (p : MvPolynomial (σ ⊕ ι) R) :
    IsFinalPolynomial f p ↔ finalEval f p = 0 ∧ ∃ c : R, c ≠ 0 ∧ finalZeroEval p = C c :=
  Iff.rfl

@[simp, grind =]
theorem isFinalPolynomial_iff {f : ι → MvPolynomial σ R} {p : MvPolynomial (σ ⊕ ι) R} :
    IsFinalPolynomial f p ↔ finalEval f p = 0 ∧ ∃ c : R, c ≠ 0 ∧ finalZeroEval p = C c :=
  Iff.rfl

/-- Characterization of `IsFinalPolynomial` directly in terms of
`aeval (Sum.elim X f)` and `aeval (Sum.elim X 0)`. -/
theorem isFinalPolynomial_iff_aeval {f : ι → MvPolynomial σ R} {p : MvPolynomial (σ ⊕ ι) R} :
    IsFinalPolynomial f p ↔
      aeval (Sum.elim X f) p = 0 ∧ ∃ c : R, c ≠ 0 ∧ aeval (Sum.elim X 0) p = C c :=
  Iff.rfl

/-- Every final polynomial `p` for `f` vanishes under `finalEval f`. -/
theorem IsFinalPolynomial.finalEval_eq_zero {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (σ ⊕ ι) R} (hp : IsFinalPolynomial f p) :
    finalEval f p = 0 :=
  hp.1

/-- Every final polynomial `p` for `f` specializes under `finalZeroEval` to a nonzero scalar
constant `C c`. -/
theorem IsFinalPolynomial.exists_finalZeroEval_eq_C {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (σ ⊕ ι) R} (hp : IsFinalPolynomial f p) :
    ∃ c : R, c ≠ 0 ∧ finalZeroEval p = C c :=
  hp.2

/-- Every final polynomial over a commutative semiring is nonzero. -/
theorem IsFinalPolynomial.ne_zero {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (σ ⊕ ι) R} (hp : IsFinalPolynomial f p) :
    p ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc, h0⟩ := hp.2
  rw [map_zero] at h0
  exact hc (by simpa using congrArg constantCoeff h0.symm)

private lemma aeval_finalEval_eq_aeval_finalZeroEval_of_forall_eq_zero
    {A : Type*} [CommSemiring A] [Algebra R A]
    {f : ι → MvPolynomial σ R} {v : σ → A} (hv : ∀ i, aeval v (f i) = 0)
    (p : MvPolynomial (σ ⊕ ι) R) :
    aeval v (finalEval f p) = aeval v (finalZeroEval p) := by
  have hcomp : (aeval v).comp (finalEval f) = (aeval v).comp finalZeroEval := by
    ext x
    cases x with
    | inl s => simp
    | inr i => simp [hv i]
  exact DFunLike.congr_fun hcomp p

/-- Over any commutative semiring `R`, the existence of a final polynomial for `f` implies that
the polynomials `f i` have no common zero in `σ → R`. -/
theorem IsFinalPolynomial.setOf_forall_aeval_eq_zero_eq_empty {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (σ ⊕ ι) R} (hp : IsFinalPolynomial f p) :
    {v : σ → R | ∀ i, aeval v (f i) = 0} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨c, hc, hp0⟩ := hp.2
  have heq := aeval_finalEval_eq_aeval_finalZeroEval_of_forall_eq_zero hv p
  rw [hp.1, hp0, map_zero, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at heq
  exact hc heq.symm

end FinalSemiring

/-! ### Graph Ideal and Bézout Final Polynomials -/

section FinalCommRing

variable {σ ι R : Type*} [CommRing R]

/-- The **graph ideal** `⟨X (Sum.inr i) - rename Sum.inl (f i) : i ∈ ι⟩` in `R[x, y]`. -/
noncomputable def finalGraphIdeal (f : ι → MvPolynomial σ R) :
    Ideal (MvPolynomial (σ ⊕ ι) R) :=
  Ideal.span (Set.range fun i ↦ X (Sum.inr i) - rename Sum.inl (f i))

/-- Definitional expansion of `finalGraphIdeal`. -/
theorem finalGraphIdeal_def (f : ι → MvPolynomial σ R) :
    finalGraphIdeal f = Ideal.span (Set.range fun i ↦ X (Sum.inr i) - rename Sum.inl (f i)) :=
  rfl

/-- Each graph generator `X (Sum.inr i) - rename Sum.inl (f i)` belongs to `finalGraphIdeal f`. -/
theorem X_inr_sub_rename_inl_mem_finalGraphIdeal (f : ι → MvPolynomial σ R) (i : ι) :
    X (Sum.inr i) - rename Sum.inl (f i) ∈ finalGraphIdeal f :=
  Ideal.subset_span (Set.mem_range_self i)

/-- Every polynomial `p ∈ R[x, y]` is congruent modulo `finalGraphIdeal f` to the pullback
`rename Sum.inl (finalEval f p)` of its graph evaluation. -/
theorem sub_rename_inl_finalEval_mem_finalGraphIdeal (f : ι → MvPolynomial σ R)
    (p : MvPolynomial (σ ⊕ ι) R) :
    p - rename Sum.inl (finalEval f p) ∈ finalGraphIdeal f := by
  have hcomp :
      Ideal.Quotient.mkₐ R (finalGraphIdeal f) =
        ((Ideal.Quotient.mkₐ R (finalGraphIdeal f)).comp (rename Sum.inl)).comp (finalEval f) := by
    ext x
    cases x with
    | inl s => simp
    | inr i =>
      simpa only [AlgHom.comp_apply, finalEval_X_inr, Ideal.Quotient.mkₐ_eq_mk] using
        Ideal.Quotient.eq.mpr (X_inr_sub_rename_inl_mem_finalGraphIdeal f i)
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] using
    DFunLike.congr_fun hcomp p

@[simp, grind =]
theorem mem_finalGraphIdeal_iff {f : ι → MvPolynomial σ R} {p : MvPolynomial (σ ⊕ ι) R} :
    p ∈ finalGraphIdeal f ↔ finalEval f p = 0 := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · change p ∈ RingHom.ker (finalEval f).toRingHom
    refine Ideal.span_le.mpr ?_ hp
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  · simpa [hp] using sub_rename_inl_finalEval_mem_finalGraphIdeal f p

/-- Every final polynomial `p` for `f` belongs to the graph ideal `finalGraphIdeal f`. -/
theorem IsFinalPolynomial.mem_finalGraphIdeal {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (σ ⊕ ι) R} (hp : IsFinalPolynomial f p) :
    p ∈ finalGraphIdeal f :=
  mem_finalGraphIdeal_iff.mpr hp.finalEval_eq_zero

/-- Over a nontrivial commutative ring `R`, the unit polynomial `1` does not belong to
`finalGraphIdeal f`. -/
theorem one_notMem_finalGraphIdeal [Nontrivial R] (f : ι → MvPolynomial σ R) :
    (1 : MvPolynomial (σ ⊕ ι) R) ∉ finalGraphIdeal f := by
  rw [mem_finalGraphIdeal_iff, map_one]
  exact one_ne_zero

private lemma finalZeroEval_mem_span_range_of_mem_finalGraphIdeal {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (σ ⊕ ι) R} (hp : p ∈ finalGraphIdeal f) :
    finalZeroEval p ∈ Ideal.span (Set.range f) := by
  have hmem := Ideal.mem_map_of_mem finalZeroEval.toRingHom hp
  rw [finalGraphIdeal_def, Ideal.map_span] at hmem
  refine Ideal.span_le.mpr ?_ hmem
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    finalZeroEval_X_inr, finalZeroEval_rename_inl, zero_sub, neg_mem_iff]
  exact Ideal.subset_span (Set.mem_range_self i)

/-- Explicit Bézout candidate `1 - ∑ i, rename Sum.inl (lam i) * X (Sum.inr i)` in `R[x, y]` over
a finite index type `ι`. -/
noncomputable def bezoutFinalPolynomial [Fintype ι] (lam : ι → MvPolynomial σ R) :
    MvPolynomial (σ ⊕ ι) R :=
  1 - ∑ i, rename Sum.inl (lam i) * X (Sum.inr i)

/-- Definitional expansion of `bezoutFinalPolynomial`. -/
theorem bezoutFinalPolynomial_def [Fintype ι] (lam : ι → MvPolynomial σ R) :
    bezoutFinalPolynomial lam = 1 - ∑ i, rename Sum.inl (lam i) * X (Sum.inr i) :=
  rfl

@[simp, grind =]
theorem finalEval_bezoutFinalPolynomial [Fintype ι] (f lam : ι → MvPolynomial σ R) :
    finalEval f (bezoutFinalPolynomial lam) = 1 - ∑ i, lam i * f i := by
  simp [bezoutFinalPolynomial_def]

@[simp, grind =]
theorem finalZeroEval_bezoutFinalPolynomial [Fintype ι] (lam : ι → MvPolynomial σ R) :
    finalZeroEval (bezoutFinalPolynomial lam) = 1 := by
  simp [bezoutFinalPolynomial_def]

/-- Over a nontrivial commutative ring `R`, if `∑ i, lam i * f i = 1`, then
`bezoutFinalPolynomial lam` is a final polynomial for `f`. -/
theorem isFinalPolynomial_bezoutFinalPolynomial [Nontrivial R] [Fintype ι]
    {f lam : ι → MvPolynomial σ R} (h : ∑ i, lam i * f i = 1) :
    IsFinalPolynomial f (bezoutFinalPolynomial lam) :=
  ⟨by simp [h], 1, one_ne_zero, by simp⟩

/-- Finitely supported Bézout candidate `1 - lam.sum fun i q ↦ rename Sum.inl q * X (Sum.inr i)` in
`R[x, y]` for an arbitrary index type `ι`. -/
noncomputable def bezoutFinalPolynomialFinsupp (lam : ι →₀ MvPolynomial σ R) :
    MvPolynomial (σ ⊕ ι) R :=
  1 - lam.sum fun i q ↦ rename Sum.inl q * X (Sum.inr i)

/-- Definitional expansion of `bezoutFinalPolynomialFinsupp`. -/
theorem bezoutFinalPolynomialFinsupp_def (lam : ι →₀ MvPolynomial σ R) :
    bezoutFinalPolynomialFinsupp lam =
      1 - lam.sum fun i q ↦ rename Sum.inl q * X (Sum.inr i) :=
  rfl

@[simp, grind =]
theorem finalEval_bezoutFinalPolynomialFinsupp (f : ι → MvPolynomial σ R)
    (lam : ι →₀ MvPolynomial σ R) :
    finalEval f (bezoutFinalPolynomialFinsupp lam) = 1 - lam.sum fun i q ↦ q * f i := by
  rw [bezoutFinalPolynomialFinsupp_def, map_sub, map_one, map_finsuppSum]
  simp

@[simp, grind =]
theorem finalZeroEval_bezoutFinalPolynomialFinsupp (lam : ι →₀ MvPolynomial σ R) :
    finalZeroEval (bezoutFinalPolynomialFinsupp lam) = 1 := by
  rw [bezoutFinalPolynomialFinsupp_def, map_sub, map_one, map_finsuppSum]
  simp

/-- Over a nontrivial commutative ring `R`, if `lam.sum (fun i q ↦ q * f i) = 1`, then
`bezoutFinalPolynomialFinsupp lam` is a final polynomial for `f`. -/
theorem isFinalPolynomial_bezoutFinalPolynomialFinsupp [Nontrivial R]
    {f : ι → MvPolynomial σ R} {lam : ι →₀ MvPolynomial σ R}
    (h : lam.sum (fun i q ↦ q * f i) = 1) :
    IsFinalPolynomial f (bezoutFinalPolynomialFinsupp lam) :=
  ⟨by simp [h], 1, one_ne_zero, by simp⟩

end FinalCommRing

/-! ### Weak Nullstellensatz and Existence of Final Polynomials -/

section FinalField

variable {K σ ι : Type*} [Field K]

/-- Pointwise description of `zeroLocus K (Ideal.span (Set.range f))` as the common zero locus
`{v : σ → K | ∀ i, aeval v (f i) = 0}`. -/
theorem zeroLocus_span_range (f : ι → MvPolynomial σ K) :
    zeroLocus K (Ideal.span (Set.range f)) = {v : σ → K | ∀ i, aeval v (f i) = 0} := by
  rw [zeroLocus_span]
  ext v
  simp

/-- Over any field `K`, the existence of a final polynomial for `f` implies that the common zero
locus `zeroLocus K (Ideal.span (Set.range f))` is empty. -/
theorem IsFinalPolynomial.zeroLocus_eq_empty {f : ι → MvPolynomial σ K}
    {p : MvPolynomial (σ ⊕ ι) K} (hp : IsFinalPolynomial f p) :
    zeroLocus K (Ideal.span (Set.range f)) = ∅ := by
  rw [zeroLocus_span_range]
  exact hp.setOf_forall_aeval_eq_zero_eq_empty

/-- Over any field `K`, a final polynomial for `f` exists if and only if `1` belongs to the ideal
`Ideal.span (Set.range f)` generated by `f`. -/
theorem exists_isFinalPolynomial_iff_one_mem_span {f : ι → MvPolynomial σ K} :
    (∃ p, IsFinalPolynomial f p) ↔ (1 : MvPolynomial σ K) ∈ Ideal.span (Set.range f) := by
  refine ⟨?_, fun h1 ↦ ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨c, hc, hp0⟩ := hp.2
    have hmem : C c ∈ Ideal.span (Set.range f) :=
      hp0 ▸ finalZeroEval_mem_span_range_of_mem_finalGraphIdeal hp.mem_finalGraphIdeal
    have hmul : C c⁻¹ * C c ∈ Ideal.span (Set.range f) := Ideal.mul_mem_left _ (C c⁻¹) hmem
    rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at hmul
  · obtain ⟨lam, hlam⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
    refine ⟨bezoutFinalPolynomialFinsupp lam,
      isFinalPolynomial_bezoutFinalPolynomialFinsupp ?_⟩
    simpa [smul_eq_mul] using hlam

end FinalField

section FinalAlgClosed

variable {K σ ι : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- **Weak Hilbert Nullstellensatz for polynomial families**: over an algebraically closed field `K`
and a finite variable index type `σ`, `zeroLocus K (Ideal.span (Set.range f)) = ∅` holds if and
only if `(1 : MvPolynomial σ K) ∈ Ideal.span (Set.range f)`. -/
theorem zeroLocus_span_range_eq_empty_iff_one_mem {f : ι → MvPolynomial σ K} :
    zeroLocus K (Ideal.span (Set.range f)) = ∅ ↔
      (1 : MvPolynomial σ K) ∈ Ideal.span (Set.range f) := by
  rw [zeroLocus_eq_empty_iff, Ideal.eq_top_iff_one]

/-- **Pointwise weak Hilbert Nullstellensatz**: over an algebraically closed field `K` and a finite
variable index type `σ`, `{v : σ → K | ∀ i, aeval v (f i) = 0} = ∅` holds if and only if
`(1 : MvPolynomial σ K) ∈ Ideal.span (Set.range f)`. -/
theorem setOf_forall_aeval_eq_zero_eq_empty_iff_one_mem_span {f : ι → MvPolynomial σ K} :
    {v : σ → K | ∀ i, aeval v (f i) = 0} = ∅ ↔
      (1 : MvPolynomial σ K) ∈ Ideal.span (Set.range f) := by
  rw [← zeroLocus_span_range, zeroLocus_span_range_eq_empty_iff_one_mem]

/-- Over an algebraically closed field `K` and a finite variable index type `σ`, a final polynomial
for `f` exists if and only if `zeroLocus K (Ideal.span (Set.range f)) = ∅`. -/
theorem exists_isFinalPolynomial_iff_zeroLocus_eq_empty {f : ι → MvPolynomial σ K} :
    (∃ p, IsFinalPolynomial f p) ↔ zeroLocus K (Ideal.span (Set.range f)) = ∅ :=
  exists_isFinalPolynomial_iff_one_mem_span.trans zeroLocus_span_range_eq_empty_iff_one_mem.symm

end FinalAlgClosed

/-! ### Extended Final Polynomials and Deformed Evaluation Maps -/

section ExtendedSemiring

variable {σ ι R : Type*} [CommSemiring R]

/-- Deformed evaluation `R`-algebra homomorphism `R[z, x, y] →ₐ[R] R[z, x]` keeping `z` (`X none`)
and `x_s` (`X (some (Sum.inl s)) ↦ X (some s)`) fixed while substituting
`X (some (Sum.inr i)) ↦ X none * rename Option.some (f i)`. -/
noncomputable def extendedFinalEval (f : ι → MvPolynomial σ R) :
    MvPolynomial (Option (σ ⊕ ι)) R →ₐ[R] MvPolynomial (Option σ) R :=
  aeval (Option.elim' (X none)
    (Sum.elim (fun s ↦ X (some s)) (fun i ↦ X none * rename Option.some (f i))))

/-- Definitional expansion of `extendedFinalEval`. -/
theorem extendedFinalEval_def (f : ι → MvPolynomial σ R) :
    extendedFinalEval f =
      aeval (Option.elim' (X none)
        (Sum.elim (fun s ↦ X (some s)) (fun i ↦ X none * rename Option.some (f i)))) :=
  rfl

/-- Pointwise expansion of `extendedFinalEval`. -/
theorem extendedFinalEval_apply (f : ι → MvPolynomial σ R)
    (p : MvPolynomial (Option (σ ⊕ ι)) R) :
    extendedFinalEval f p =
      aeval (Option.elim' (X none)
        (Sum.elim (fun s ↦ X (some s)) (fun i ↦ X none * rename Option.some (f i)))) p :=
  rfl

/-- Zero-specialization `R`-algebra homomorphism `R[z, x, y] →ₐ[R] R[z, x]` keeping `z` (`X none`)
and `x_s` (`X (some (Sum.inl s)) ↦ X (some s)`) fixed while sending `X (some (Sum.inr i)) ↦ 0`. -/
noncomputable def extendedFinalZeroEval :
    MvPolynomial (Option (σ ⊕ ι)) R →ₐ[R] MvPolynomial (Option σ) R :=
  aeval (Option.elim' (X none) (Sum.elim (fun s ↦ X (some s)) 0))

/-- Definitional expansion of `extendedFinalZeroEval`. -/
theorem extendedFinalZeroEval_def :
    (extendedFinalZeroEval : MvPolynomial (Option (σ ⊕ ι)) R →ₐ[R] MvPolynomial (Option σ) R) =
      aeval (Option.elim' (X none) (Sum.elim (fun s ↦ X (some s)) 0)) :=
  rfl

/-- Pointwise expansion of `extendedFinalZeroEval`. -/
theorem extendedFinalZeroEval_apply (p : MvPolynomial (Option (σ ⊕ ι)) R) :
    extendedFinalZeroEval p =
      aeval (Option.elim' (X none) (Sum.elim (fun s ↦ X (some s)) 0)) p :=
  rfl

@[simp, grind =]
theorem extendedFinalEval_zero :
    extendedFinalEval (0 : ι → MvPolynomial σ R) = extendedFinalZeroEval := by
  ext o
  cases o with
  | none => simp [extendedFinalEval_def, extendedFinalZeroEval_def]
  | some y =>
    cases y <;> simp [extendedFinalEval_def, extendedFinalZeroEval_def]

@[simp, grind =]
theorem extendedFinalEval_X_none (f : ι → MvPolynomial σ R) :
    extendedFinalEval f (X none) = X none := by
  simp [extendedFinalEval_def]

@[simp, grind =]
theorem extendedFinalEval_X_some_inl (f : ι → MvPolynomial σ R) (s : σ) :
    extendedFinalEval f (X (some (Sum.inl s))) = X (some s) := by
  simp [extendedFinalEval_def]

@[simp, grind =]
theorem extendedFinalEval_X_some_inr (f : ι → MvPolynomial σ R) (i : ι) :
    extendedFinalEval f (X (some (Sum.inr i))) = X none * rename Option.some (f i) := by
  simp [extendedFinalEval_def]

/-- Evaluating a scalar constant `C r` under `extendedFinalEval` returns `C r`. -/
@[grind =]
theorem extendedFinalEval_C (f : ι → MvPolynomial σ R) (r : R) :
    extendedFinalEval f (C r) = C r :=
  algHom_C (extendedFinalEval f) r

@[simp, grind =]
theorem extendedFinalEval_rename_some_comp_inl (f : ι → MvPolynomial σ R)
    (q : MvPolynomial σ R) :
    extendedFinalEval f (rename (Option.some ∘ Sum.inl) q) = rename Option.some q := by
  have hcomp :
      (extendedFinalEval f).comp (rename (Option.some ∘ Sum.inl)) = rename Option.some := by
    ext s
    simp
  exact DFunLike.congr_fun hcomp q

@[simp, grind =]
theorem extendedFinalEval_rename_optionMap_inl (f : ι → MvPolynomial σ R)
    (q : MvPolynomial (Option σ) R) :
    extendedFinalEval f (rename (Option.map Sum.inl) q) = q := by
  have hcomp :
      (extendedFinalEval f).comp (rename (Option.map Sum.inl)) =
        AlgHom.id R (MvPolynomial (Option σ) R) := by
    ext o
    cases o <;> simp
  exact DFunLike.congr_fun hcomp q

@[simp, grind =]
theorem extendedFinalZeroEval_X_none :
    extendedFinalZeroEval (X none : MvPolynomial (Option (σ ⊕ ι)) R) = X none := by
  simp [extendedFinalZeroEval_def]

@[simp, grind =]
theorem extendedFinalZeroEval_X_some_inl (s : σ) :
    extendedFinalZeroEval (X (some (Sum.inl s)) : MvPolynomial (Option (σ ⊕ ι)) R) =
      X (some s) := by
  simp [extendedFinalZeroEval_def]

@[simp, grind =]
theorem extendedFinalZeroEval_X_some_inr (i : ι) :
    extendedFinalZeroEval (X (some (Sum.inr i)) : MvPolynomial (Option (σ ⊕ ι)) R) = 0 := by
  simp [extendedFinalZeroEval_def]

/-- Evaluating a scalar constant `C r` under `extendedFinalZeroEval` returns `C r`. -/
@[grind =]
theorem extendedFinalZeroEval_C (r : R) :
    extendedFinalZeroEval (C r : MvPolynomial (Option (σ ⊕ ι)) R) = C r :=
  algHom_C extendedFinalZeroEval r

@[simp, grind =]
theorem extendedFinalZeroEval_rename_some_comp_inl (q : MvPolynomial σ R) :
    extendedFinalZeroEval (rename (Option.some ∘ Sum.inl : σ → Option (σ ⊕ ι)) q) =
      rename Option.some q := by
  rw [← extendedFinalEval_zero]
  exact extendedFinalEval_rename_some_comp_inl 0 q

@[simp, grind =]
theorem extendedFinalZeroEval_rename_optionMap_inl (q : MvPolynomial (Option σ) R) :
    extendedFinalZeroEval (rename (Option.map (Sum.inl : σ → σ ⊕ ι)) q) = q := by
  rw [← extendedFinalEval_zero]
  exact extendedFinalEval_rename_optionMap_inl 0 q

@[simp, grind =]
theorem extendedFinalZeroEval_rename_some (q : MvPolynomial (σ ⊕ ι) R) :
    extendedFinalZeroEval (rename Option.some q) = rename Option.some (finalZeroEval q) := by
  have hcomp :
      (extendedFinalZeroEval (σ := σ) (ι := ι) (R := R)).comp (rename Option.some) =
        (rename Option.some).comp (finalZeroEval (σ := σ) (ι := ι) (R := R)) := by
    ext y
    cases y <;> simp
  exact DFunLike.congr_fun hcomp q

/-- Specializing `z ↦ 0` after applying `extendedFinalEval f` to a `z`-free polynomial
`rename Option.some q` recovers `finalZeroEval q`. -/
@[grind =]
theorem aeval_optionElim'_zero_X_extendedFinalEval_rename_some (f : ι → MvPolynomial σ R)
    (q : MvPolynomial (σ ⊕ ι) R) :
    aeval (Option.elim' (0 : MvPolynomial σ R) X) (extendedFinalEval f (rename Option.some q)) =
      finalZeroEval q := by
  have hcomp :
      ((aeval (Option.elim' (0 : MvPolynomial σ R) X)).comp (extendedFinalEval f)).comp
        (rename Option.some) = finalZeroEval :=
    algHom_ext fun y ↦ by cases y <;> simp
  exact DFunLike.congr_fun hcomp q

/-- Pointwise `Option.elim` variant of `aeval_optionElim'_zero_X_extendedFinalEval_rename_some`. -/
@[grind =]
theorem aeval_optionElim_zero_X_extendedFinalEval_rename_some (f : ι → MvPolynomial σ R)
    (q : MvPolynomial (σ ⊕ ι) R) :
    aeval (fun o ↦ o.elim (0 : MvPolynomial σ R) X)
        (extendedFinalEval f (rename Option.some q)) =
      finalZeroEval q := by
  have hfn : (fun o ↦ o.elim (0 : MvPolynomial σ R) X) = Option.elim' 0 X :=
    funext fun o ↦ (Option.elim'_eq_elim 0 X o).symm
  rw [hfn, aeval_optionElim'_zero_X_extendedFinalEval_rename_some]

/-- Commutation of `finalEval f` with the specialization `z ↦ 1` (`Option.elim' 1 X`). -/
@[grind =]
theorem finalEval_aeval_optionElim'_one_X (f : ι → MvPolynomial σ R)
    (p : MvPolynomial (Option (σ ⊕ ι)) R) :
    finalEval f (aeval (Option.elim' 1 X) p) =
      aeval (Option.elim' 1 X) (extendedFinalEval f p) := by
  have hcomp :
      (finalEval f).comp (aeval (Option.elim' (1 : MvPolynomial (σ ⊕ ι) R) X)) =
        (aeval (Option.elim' (1 : MvPolynomial σ R) X)).comp (extendedFinalEval f) :=
    algHom_ext fun o ↦ by
      cases o with
      | none => simp
      | some y =>
        cases y with
        | inl s => simp
        | inr i =>
          have hsome : Option.elim' (1 : MvPolynomial σ R) X ∘ Option.some = X :=
            funext fun _ ↦ rfl
          simp only [AlgHom.comp_apply, aeval_X, Option.elim'_some, finalEval_X_inr,
            extendedFinalEval_X_some_inr, map_mul, Option.elim'_none, one_mul, aeval_rename, hsome]
          exact (aeval_X_left_apply (f i)).symm
  exact DFunLike.congr_fun hcomp p

/-- Pointwise `Option.elim` variant of `finalEval_aeval_optionElim'_one_X`. -/
@[grind =]
theorem finalEval_aeval_optionElim_one_X (f : ι → MvPolynomial σ R)
    (p : MvPolynomial (Option (σ ⊕ ι)) R) :
    finalEval f (aeval (fun o ↦ o.elim 1 X) p) =
      aeval (fun o ↦ o.elim 1 X) (extendedFinalEval f p) := by
  have h1 : (fun o ↦ o.elim (1 : MvPolynomial (σ ⊕ ι) R) X) = Option.elim' 1 X :=
    funext fun o ↦ (Option.elim'_eq_elim 1 X o).symm
  have h2 : (fun o ↦ o.elim (1 : MvPolynomial σ R) X) = Option.elim' 1 X :=
    funext fun o ↦ (Option.elim'_eq_elim 1 X o).symm
  rw [h1, h2, finalEval_aeval_optionElim'_one_X]

/-- Commutation of `finalZeroEval` with the specialization `z ↦ 1` (`Option.elim' 1 X`). -/
@[grind =]
theorem finalZeroEval_aeval_optionElim'_one_X (p : MvPolynomial (Option (σ ⊕ ι)) R) :
    finalZeroEval (aeval (Option.elim' (1 : MvPolynomial (σ ⊕ ι) R) X) p) =
      aeval (Option.elim' (1 : MvPolynomial σ R) X) (extendedFinalZeroEval p) := by
  rw [← finalEval_zero, ← extendedFinalEval_zero]
  exact finalEval_aeval_optionElim'_one_X (0 : ι → MvPolynomial σ R) p

/-- Pointwise `Option.elim` variant of `finalZeroEval_aeval_optionElim'_one_X`. -/
@[grind =]
theorem finalZeroEval_aeval_optionElim_one_X (p : MvPolynomial (Option (σ ⊕ ι)) R) :
    finalZeroEval (aeval (fun o ↦ o.elim (1 : MvPolynomial (σ ⊕ ι) R) X) p) =
      aeval (fun o ↦ o.elim (1 : MvPolynomial σ R) X) (extendedFinalZeroEval p) := by
  rw [← finalEval_zero, ← extendedFinalEval_zero]
  exact finalEval_aeval_optionElim_one_X (0 : ι → MvPolynomial σ R) p

/-- A polynomial `p ∈ R[z, x, y]` is an **extended final polynomial** for `f : ι → MvPolynomial σ R`
if `p(z, x, z * f(x)) = 0` and `p(z, x, 0) = C c * X none` for some nonzero scalar `c : R`. -/
def IsExtendedFinalPolynomial (f : ι → MvPolynomial σ R)
    (p : MvPolynomial (Option (σ ⊕ ι)) R) : Prop :=
  extendedFinalEval f p = 0 ∧ ∃ c : R, c ≠ 0 ∧ extendedFinalZeroEval p = C c * X none

/-- Definitional expansion of `IsExtendedFinalPolynomial`. -/
theorem isExtendedFinalPolynomial_def (f : ι → MvPolynomial σ R)
    (p : MvPolynomial (Option (σ ⊕ ι)) R) :
    IsExtendedFinalPolynomial f p ↔
      extendedFinalEval f p = 0 ∧ ∃ c : R, c ≠ 0 ∧ extendedFinalZeroEval p = C c * X none :=
  Iff.rfl

@[simp, grind =]
theorem isExtendedFinalPolynomial_iff {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (Option (σ ⊕ ι)) R} :
    IsExtendedFinalPolynomial f p ↔
      extendedFinalEval f p = 0 ∧ ∃ c : R, c ≠ 0 ∧ extendedFinalZeroEval p = C c * X none :=
  Iff.rfl

/-- Characterization of `IsExtendedFinalPolynomial` directly in terms of `aeval`. -/
theorem isExtendedFinalPolynomial_iff_aeval {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (Option (σ ⊕ ι)) R} :
    IsExtendedFinalPolynomial f p ↔
      aeval (Option.elim' (X none)
        (Sum.elim (fun s ↦ X (some s)) (fun i ↦ X none * rename Option.some (f i)))) p = 0 ∧
      ∃ c : R, c ≠ 0 ∧
        aeval (Option.elim' (X none) (Sum.elim (fun s ↦ X (some s)) 0)) p = C c * X none :=
  Iff.rfl

/-- Every extended final polynomial `p` for `f` vanishes under `extendedFinalEval f`. -/
theorem IsExtendedFinalPolynomial.extendedFinalEval_eq_zero {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (Option (σ ⊕ ι)) R} (hp : IsExtendedFinalPolynomial f p) :
    extendedFinalEval f p = 0 :=
  hp.1

/-- Every extended final polynomial `p` for `f` specializes under `extendedFinalZeroEval` to a
nonzero scalar multiple `C c * X none` of `X none`. -/
theorem IsExtendedFinalPolynomial.exists_extendedFinalZeroEval_eq_C_mul_X
    {f : ι → MvPolynomial σ R} {p : MvPolynomial (Option (σ ⊕ ι)) R}
    (hp : IsExtendedFinalPolynomial f p) :
    ∃ c : R, c ≠ 0 ∧ extendedFinalZeroEval p = C c * X none :=
  hp.2

/-- Every extended final polynomial over a commutative semiring is nonzero. -/
theorem IsExtendedFinalPolynomial.ne_zero {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (Option (σ ⊕ ι)) R} (hp : IsExtendedFinalPolynomial f p) :
    p ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc, h0⟩ := hp.2
  rw [map_zero] at h0
  have heval := congrArg (aeval (Option.elim' (1 : R) 0)) h0.symm
  simp only [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, aeval_X,
    Option.elim'_none, mul_one, map_zero] at heval
  exact hc heval

/-- Specializing `z ↦ 1` sends any extended final polynomial `p` for `f` to a final polynomial
`aeval (Option.elim' 1 X) p` for `f`. -/
theorem IsExtendedFinalPolynomial.isFinalPolynomial_aeval_one
    {f : ι → MvPolynomial σ R} {p : MvPolynomial (Option (σ ⊕ ι)) R}
    (hp : IsExtendedFinalPolynomial f p) :
    IsFinalPolynomial f (aeval (Option.elim' 1 X) p) := by
  obtain ⟨c, hc, hp0⟩ := hp.2
  refine ⟨?_, c, hc, ?_⟩
  · rw [finalEval_aeval_optionElim'_one_X, hp.1, map_zero]
  · rw [finalZeroEval_aeval_optionElim'_one_X, hp0, map_mul, algHom_C, algebraMap_eq, aeval_X,
      Option.elim'_none, mul_one]

/-- Pointwise `Option.elim` variant of `IsExtendedFinalPolynomial.isFinalPolynomial_aeval_one`. -/
theorem IsExtendedFinalPolynomial.isFinalPolynomial_aeval_elim_one
    {f : ι → MvPolynomial σ R} {p : MvPolynomial (Option (σ ⊕ ι)) R}
    (hp : IsExtendedFinalPolynomial f p) :
    IsFinalPolynomial f (aeval (fun o ↦ o.elim 1 X) p) := by
  have hfn : (fun o ↦ o.elim (1 : MvPolynomial (σ ⊕ ι) R) X) = Option.elim' 1 X :=
    funext fun o ↦ (Option.elim'_eq_elim 1 X o).symm
  rw [hfn]
  exact hp.isFinalPolynomial_aeval_one

end ExtendedSemiring

/-! ### Deformed Graph Ideal and Bézout Extended Final Polynomials -/

section ExtendedCommRing

variable {σ ι R : Type*} [CommRing R]

/-- The **deformed graph ideal**
`⟨X (some (Sum.inr i)) - X none * rename (Option.some ∘ Sum.inl) (f i) : i ∈ ι⟩` in `R[z, x, y]`. -/
noncomputable def extendedFinalGraphIdeal (f : ι → MvPolynomial σ R) :
    Ideal (MvPolynomial (Option (σ ⊕ ι)) R) :=
  Ideal.span
    (Set.range fun i ↦ X (some (Sum.inr i)) - X none * rename (Option.some ∘ Sum.inl) (f i))

/-- Definitional expansion of `extendedFinalGraphIdeal`. -/
theorem extendedFinalGraphIdeal_def (f : ι → MvPolynomial σ R) :
    extendedFinalGraphIdeal f =
      Ideal.span
        (Set.range fun i ↦ X (some (Sum.inr i)) - X none * rename (Option.some ∘ Sum.inl) (f i)) :=
  rfl

/-- Each deformed graph generator
`X (some (Sum.inr i)) - X none * rename (Option.some ∘ Sum.inl) (f i)` belongs to
`extendedFinalGraphIdeal f`. -/
theorem X_some_inr_sub_mul_mem_extendedFinalGraphIdeal (f : ι → MvPolynomial σ R) (i : ι) :
    X (some (Sum.inr i)) - X none * rename (Option.some ∘ Sum.inl) (f i) ∈
      extendedFinalGraphIdeal f :=
  Ideal.subset_span (Set.mem_range_self i)

/-- Every polynomial `p ∈ R[z, x, y]` is congruent modulo `extendedFinalGraphIdeal f` to the
pullback `rename (Option.map Sum.inl) (extendedFinalEval f p)` of its deformed evaluation. -/
theorem sub_rename_extendedFinalEval_mem_extendedFinalGraphIdeal (f : ι → MvPolynomial σ R)
    (p : MvPolynomial (Option (σ ⊕ ι)) R) :
    p - rename (Option.map Sum.inl) (extendedFinalEval f p) ∈ extendedFinalGraphIdeal f := by
  have hcomp :
      Ideal.Quotient.mkₐ R (extendedFinalGraphIdeal f) =
        ((Ideal.Quotient.mkₐ R (extendedFinalGraphIdeal f)).comp
          (rename (Option.map Sum.inl))).comp (extendedFinalEval f) := by
    ext o
    cases o with
    | none => simp
    | some y =>
      cases y with
      | inl s => simp
      | inr i =>
        have hmap : (Option.map (Sum.inl : σ → σ ⊕ ι)) ∘ Option.some = Option.some ∘ Sum.inl := rfl
        simpa only [AlgHom.comp_apply, extendedFinalEval_X_some_inr, map_mul, rename_X,
          Option.map_none, rename_rename, hmap, Ideal.Quotient.mkₐ_eq_mk] using
          Ideal.Quotient.eq.mpr (X_some_inr_sub_mul_mem_extendedFinalGraphIdeal f i)
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] using
    DFunLike.congr_fun hcomp p

@[simp, grind =]
theorem mem_extendedFinalGraphIdeal_iff {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (Option (σ ⊕ ι)) R} :
    p ∈ extendedFinalGraphIdeal f ↔ extendedFinalEval f p = 0 := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · change p ∈ RingHom.ker (extendedFinalEval f).toRingHom
    refine Ideal.span_le.mpr ?_ hp
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  · simpa [hp] using sub_rename_extendedFinalEval_mem_extendedFinalGraphIdeal f p

/-- Every extended final polynomial `p` for `f` belongs to `extendedFinalGraphIdeal f`. -/
theorem IsExtendedFinalPolynomial.mem_extendedFinalGraphIdeal {f : ι → MvPolynomial σ R}
    {p : MvPolynomial (Option (σ ⊕ ι)) R} (hp : IsExtendedFinalPolynomial f p) :
    p ∈ extendedFinalGraphIdeal f :=
  mem_extendedFinalGraphIdeal_iff.mpr hp.extendedFinalEval_eq_zero

/-- Over a nontrivial commutative ring `R`, the unit polynomial `1` does not belong to
`extendedFinalGraphIdeal f`. -/
theorem one_notMem_extendedFinalGraphIdeal [Nontrivial R] (f : ι → MvPolynomial σ R) :
    (1 : MvPolynomial (Option (σ ⊕ ι)) R) ∉ extendedFinalGraphIdeal f := by
  rw [mem_extendedFinalGraphIdeal_iff, map_one]
  exact one_ne_zero

/-- Over a nontrivial commutative ring `R`, the deformation variable `X none` does not belong to
`extendedFinalGraphIdeal f`. -/
theorem X_none_notMem_extendedFinalGraphIdeal [Nontrivial R] (f : ι → MvPolynomial σ R) :
    (X none : MvPolynomial (Option (σ ⊕ ι)) R) ∉ extendedFinalGraphIdeal f := by
  rw [mem_extendedFinalGraphIdeal_iff, extendedFinalEval_X_none]
  intro h
  have heval := congrArg (aeval (Option.elim' (1 : R) 0)) h
  simp at heval

/-- Explicit Bézout extended candidate
`X none - ∑ i, rename (Option.some ∘ Sum.inl) (lam i) * X (some (Sum.inr i))` in `R[z, x, y]` over
a finite index type `ι`. -/
noncomputable def bezoutExtendedFinalPolynomial [Fintype ι] (lam : ι → MvPolynomial σ R) :
    MvPolynomial (Option (σ ⊕ ι)) R :=
  X none - ∑ i, rename (Option.some ∘ Sum.inl) (lam i) * X (some (Sum.inr i))

/-- Definitional expansion of `bezoutExtendedFinalPolynomial`. -/
theorem bezoutExtendedFinalPolynomial_def [Fintype ι] (lam : ι → MvPolynomial σ R) :
    bezoutExtendedFinalPolynomial lam =
      X none - ∑ i, rename (Option.some ∘ Sum.inl) (lam i) * X (some (Sum.inr i)) :=
  rfl

@[simp, grind =]
theorem extendedFinalEval_bezoutExtendedFinalPolynomial [Fintype ι]
    (f lam : ι → MvPolynomial σ R) :
    extendedFinalEval f (bezoutExtendedFinalPolynomial lam) =
      X none - X none * rename Option.some (∑ i, lam i * f i) := by
  rw [bezoutExtendedFinalPolynomial_def, map_sub, extendedFinalEval_X_none, map_sum, map_sum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, extendedFinalEval_rename_some_comp_inl, extendedFinalEval_X_some_inr]
  ring

@[simp, grind =]
theorem extendedFinalZeroEval_bezoutExtendedFinalPolynomial [Fintype ι]
    (lam : ι → MvPolynomial σ R) :
    extendedFinalZeroEval (bezoutExtendedFinalPolynomial lam) = X none := by
  simp [bezoutExtendedFinalPolynomial_def]

/-- Specializing `z ↦ 1` (`Option.elim' 1 X`) sends `bezoutExtendedFinalPolynomial lam` to
`bezoutFinalPolynomial lam`. -/
@[grind =]
theorem aeval_optionElim'_one_X_bezoutExtendedFinalPolynomial [Fintype ι]
    (lam : ι → MvPolynomial σ R) :
    aeval (Option.elim' 1 X) (bezoutExtendedFinalPolynomial lam) = bezoutFinalPolynomial lam := by
  rw [bezoutExtendedFinalPolynomial_def, bezoutFinalPolynomial_def, map_sub, aeval_X,
    Option.elim'_none, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfn : Option.elim' (1 : MvPolynomial (σ ⊕ ι) R) X ∘ (Option.some ∘ Sum.inl) =
      X ∘ Sum.inl := funext fun _ ↦ rfl
  rw [map_mul, aeval_rename, hfn, ← rename_eq_aeval, aeval_X, Option.elim'_some]

/-- Over a nontrivial commutative ring `R`, if `∑ i, lam i * f i = 1`, then
`bezoutExtendedFinalPolynomial lam` is an extended final polynomial for `f`. -/
theorem isExtendedFinalPolynomial_bezoutExtendedFinalPolynomial [Nontrivial R] [Fintype ι]
    {f lam : ι → MvPolynomial σ R} (h : ∑ i, lam i * f i = 1) :
    IsExtendedFinalPolynomial f (bezoutExtendedFinalPolynomial lam) :=
  ⟨by simp [h], 1, one_ne_zero, by simp⟩

/-- Finitely supported Bézout extended candidate
`X none - lam.sum fun i q ↦ rename (Option.some ∘ Sum.inl) q * X (some (Sum.inr i))` in
`R[z, x, y]` for an arbitrary index type `ι`. -/
noncomputable def bezoutExtendedFinalPolynomialFinsupp (lam : ι →₀ MvPolynomial σ R) :
    MvPolynomial (Option (σ ⊕ ι)) R :=
  X none - lam.sum fun i q ↦ rename (Option.some ∘ Sum.inl) q * X (some (Sum.inr i))

/-- Definitional expansion of `bezoutExtendedFinalPolynomialFinsupp`. -/
theorem bezoutExtendedFinalPolynomialFinsupp_def (lam : ι →₀ MvPolynomial σ R) :
    bezoutExtendedFinalPolynomialFinsupp lam =
      X none - lam.sum fun i q ↦ rename (Option.some ∘ Sum.inl) q * X (some (Sum.inr i)) :=
  rfl

@[simp, grind =]
theorem extendedFinalEval_bezoutExtendedFinalPolynomialFinsupp (f : ι → MvPolynomial σ R)
    (lam : ι →₀ MvPolynomial σ R) :
    extendedFinalEval f (bezoutExtendedFinalPolynomialFinsupp lam) =
      X none - X none * rename Option.some (lam.sum fun i q ↦ q * f i) := by
  rw [bezoutExtendedFinalPolynomialFinsupp_def, map_sub, extendedFinalEval_X_none, map_finsuppSum,
    map_finsuppSum, Finsupp.mul_sum]
  congr 1
  refine Finsupp.sum_congr fun i _ ↦ ?_
  simp only [map_mul, extendedFinalEval_rename_some_comp_inl, extendedFinalEval_X_some_inr]
  ring

@[simp, grind =]
theorem extendedFinalZeroEval_bezoutExtendedFinalPolynomialFinsupp
    (lam : ι →₀ MvPolynomial σ R) :
    extendedFinalZeroEval (bezoutExtendedFinalPolynomialFinsupp lam) = X none := by
  rw [bezoutExtendedFinalPolynomialFinsupp_def, map_sub, extendedFinalZeroEval_X_none,
    map_finsuppSum]
  simp

/-- Specializing `z ↦ 1` (`Option.elim' 1 X`) sends `bezoutExtendedFinalPolynomialFinsupp lam` to
`bezoutFinalPolynomialFinsupp lam`. -/
@[grind =]
theorem aeval_optionElim'_one_X_bezoutExtendedFinalPolynomialFinsupp
    (lam : ι →₀ MvPolynomial σ R) :
    aeval (Option.elim' 1 X) (bezoutExtendedFinalPolynomialFinsupp lam) =
      bezoutFinalPolynomialFinsupp lam := by
  rw [bezoutExtendedFinalPolynomialFinsupp_def, bezoutFinalPolynomialFinsupp_def, map_sub,
    aeval_X, Option.elim'_none, map_finsuppSum]
  congr 1
  refine Finsupp.sum_congr fun i _ ↦ ?_
  have hfn : Option.elim' (1 : MvPolynomial (σ ⊕ ι) R) X ∘ (Option.some ∘ Sum.inl) =
      X ∘ Sum.inl := funext fun _ ↦ rfl
  rw [map_mul, aeval_rename, hfn, ← rename_eq_aeval, aeval_X, Option.elim'_some]

/-- Over a nontrivial commutative ring `R`, if `lam.sum (fun i q ↦ q * f i) = 1`, then
`bezoutExtendedFinalPolynomialFinsupp lam` is an extended final polynomial for `f`. -/
theorem isExtendedFinalPolynomial_bezoutExtendedFinalPolynomialFinsupp [Nontrivial R]
    {f : ι → MvPolynomial σ R} {lam : ι →₀ MvPolynomial σ R}
    (h : lam.sum (fun i q ↦ q * f i) = 1) :
    IsExtendedFinalPolynomial f (bezoutExtendedFinalPolynomialFinsupp lam) :=
  ⟨by simp [h], 1, one_ne_zero, by simp⟩

end ExtendedCommRing

section ExtendedField

variable {K σ ι : Type*} [Field K]

/-- Over any field `K`, an extended final polynomial for `f` exists if and only if `1` belongs to
the ideal `Ideal.span (Set.range f)` generated by `f`. -/
theorem exists_isExtendedFinalPolynomial_iff_one_mem_span {f : ι → MvPolynomial σ K} :
    (∃ p, IsExtendedFinalPolynomial f p) ↔ (1 : MvPolynomial σ K) ∈ Ideal.span (Set.range f) := by
  refine ⟨fun ⟨p, hp⟩ ↦ exists_isFinalPolynomial_iff_one_mem_span.mp
    ⟨aeval (Option.elim' 1 X) p, hp.isFinalPolynomial_aeval_one⟩, fun h1 ↦ ?_⟩
  obtain ⟨lam, hlam⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨bezoutExtendedFinalPolynomialFinsupp lam,
    isExtendedFinalPolynomial_bezoutExtendedFinalPolynomialFinsupp ?_⟩
  simpa [smul_eq_mul] using hlam

end ExtendedField

section ExtendedAlgClosed

variable {K σ ι : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- Over an algebraically closed field `K` and a finite variable index type `σ`, an extended final
polynomial for `f` exists if and only if `zeroLocus K (Ideal.span (Set.range f)) = ∅`. -/
theorem exists_isExtendedFinalPolynomial_iff_zeroLocus_eq_empty {f : ι → MvPolynomial σ K} :
    (∃ p, IsExtendedFinalPolynomial f p) ↔ zeroLocus K (Ideal.span (Set.range f)) = ∅ :=
  exists_isExtendedFinalPolynomial_iff_one_mem_span.trans
    zeroLocus_span_range_eq_empty_iff_one_mem.symm

end ExtendedAlgClosed

end Papers.arxiv_2405_16217
