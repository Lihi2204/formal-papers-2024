module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumi Basu, Bedanta Bose, "Zero-Set
   Intersection Graph On C+(X)", arXiv:2407.08235, https://arxiv.org/abs/2407.08235. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.GammaSemiring
public import PaperLib.Topology.ContinuousMap.ZeroSetGraph.Rigidity

import Papers.arxiv_2407_08235.GraphIsomorphism

/-!
# $\Gamma$-Semiring Equivalence for $C_-(X)$ and Seven-Way Realcompact Rigidity

This module formalizes the concluding $C_-(X)$ remark and the final seven-way equivalence theorem
of Section 4 of Soumi Basu and Bedanta Bose, *Zero-Set Intersection Graph On $C_+(X)$*
(`arXiv:2407.08235`), in Lean with standard axioms:

1. **The commutative binary $\Gamma$-semiring $C_-(X)$**: the negated subsemiring
   `NegSubsemiring (ContinuousMap.nonnegSubsemiring X)` of nonpositive continuous real-valued
   functions on $X$ with pointwise addition and triple product $(a, \alpha, b) \mapsto a \alpha b$,
   together with its canonical additive isomorphism `nnrealAddEquivNonpos X : C(X, ℝ≥0) ≃+ C_-(X)`
   preserving zero sets and nonunits.
2. **Induced subgraph $\Gamma(C_-(X))$ and isomorphism $\Gamma(C_+(X)) \simeq_{\mathrm{g}}
   \Gamma(C_-(X))$**: `nonposZeroSetGraph X` on nonunit functions in $C_-(X)$, its induced graph
   embedding `nonposToRealGraphEmb X : nonposZeroSetGraph X ↪g ContinuousMap.zeroSetGraph X`, and
   the canonical graph isomorphism `nnrealZeroSetGraphIsoNonpos X` induced by $f \mapsto -f$,
   yielding `nonempty_nonposZeroSetGraph_iso_iff_nonempty_nnrealZeroSetGraph_iso` for arbitrary
   topological spaces $X$ and $Y$.
3. **Semiring vs. $\Gamma$-semiring equivalence**: explicit bidirectional constructions
   `gammaSemiringEquivOfNNRealRingEquiv` and `nnrealRingEquivOfGammaSemiringEquiv` establishing
   $C_+(X) \simeq+* C_+(Y) \iff C_-(X) \simeq_\Gamma C_-(Y)$
   (`nonempty_nnrealRingEquiv_iff_nonempty_gammaSemiringEquiv`), as well as the induced graph
   isomorphism `nonposZeroSetGraphIso_of_gammaSemiringEquiv`.
4. **Seven-way realcompact equivalence and concrete witnesses**: `tfae_realcompact_full` proving the
   full seven-way equivalence for realcompact spaces $X$ and $Y$, accompanied by non-identity
   automorphism witnesses on $\mathbb{R}$ (`witness_real_realcompact_tfae`) and separation of
   $\mathbb{R}$ from $[0, 1]$ across all seven invariants (`not_equiv_real_Icc_seven`).

## Main declarations

- `Papers.«arxiv-2407.08235».mem_neg_nonnegSubsemiring_iff_nonpos`
- `Papers.«arxiv-2407.08235».nonpos_val_le_zero`
- `Papers.«arxiv-2407.08235».nnrealAddEquivNonpos`
- `Papers.«arxiv-2407.08235».zeroSet_val_nnrealAddEquivNonpos`
- `Papers.«arxiv-2407.08235».isUnit_val_nnrealAddEquivNonpos_iff`
- `Papers.«arxiv-2407.08235».nonposZeroSetGraph`
- `Papers.«arxiv-2407.08235».nonposToRealGraphEmb`
- `Papers.«arxiv-2407.08235».range_nonposToRealGraphEmb`
- `Papers.«arxiv-2407.08235».nonposZeroSetGraph_eq_comap`
- `Papers.«arxiv-2407.08235».nnrealZeroSetGraphIsoNonpos`
- `Papers.«arxiv-2407.08235».nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso`
- `Papers.«arxiv-2407.08235».nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso`
- `Papers.«arxiv-2407.08235».nonempty_nonposZeroSetGraph_iso_iff_nonempty_nnrealZeroSetGraph_iso`
- `Papers.«arxiv-2407.08235».gammaSemiringEquivOfNNRealRingEquiv`
- `Papers.«arxiv-2407.08235».nnrealRingEquivOfGammaSemiringEquiv`
- `Papers.«arxiv-2407.08235».nonempty_nnrealRingEquiv_iff_nonempty_gammaSemiringEquiv`
- `Papers.«arxiv-2407.08235».nonposZeroSetGraphIso_of_gammaSemiringEquiv`
- `Papers.«arxiv-2407.08235».tfae_realcompact_full`
- `Papers.«arxiv-2407.08235».witness_real_realcompact_tfae`
- `Papers.«arxiv-2407.08235».not_equiv_real_Icc_seven`

## Source correspondence

- `main.tex` (Section 4, lines 550--566):
  - Concluding $C_-(X)$ Remark (lines 550--552): `mem_neg_nonnegSubsemiring_iff_nonpos`,
    `nonpos_val_le_zero`, `nnrealAddEquivNonpos`, `nonposZeroSetGraph`, `nonposToRealGraphEmb`,
    `range_nonposToRealGraphEmb`, `nonposZeroSetGraph_eq_comap`, `nnrealZeroSetGraphIsoNonpos`,
    `nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso`,
    `nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso`,
    `nonempty_nonposZeroSetGraph_iso_iff_nonempty_nnrealZeroSetGraph_iso`,
    `gammaSemiringEquivOfNNRealRingEquiv`, `nnrealRingEquivOfGammaSemiringEquiv`,
    `nonempty_nnrealRingEquiv_iff_nonempty_gammaSemiringEquiv`,
    `nonposZeroSetGraphIso_of_gammaSemiringEquiv`.
  - Theorem 4.13 (final seven-way equivalence, lines 554--566): `tfae_realcompact_full`,
    `witness_real_realcompact_tfae`, `not_equiv_real_Icc_seven`.
-/

@[expose] public section

open Set Topology
open scoped NNReal

namespace Papers.arxiv_2407_08235

/-! ### 1. $C_-(X)$ as a self-parameterized commutative binary $\Gamma$-semiring -/

section NonposGammaSemiring

variable {X : Type*} [TopologicalSpace X]

/-- A continuous function $f \in C(X, \mathbb{R})$ has `-f ∈ ContinuousMap.nonnegSubsemiring X`
if and only if $f(x) \le 0$ for every $x \in X$. -/
theorem mem_neg_nonnegSubsemiring_iff_nonpos (f : C(X, ℝ)) :
    -f ∈ ContinuousMap.nonnegSubsemiring X ↔ ∀ x : X, f x ≤ 0 := by
  rw [ContinuousMap.mem_nonnegSubsemiring_iff]
  simp only [ContinuousMap.neg_apply, neg_nonneg]

/-- Every element of `NegSubsemiring (ContinuousMap.nonnegSubsemiring X)` is pointwise
nonpositive on $X$. -/
theorem nonpos_val_le_zero (f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X)) (x : X) :
    f.val x ≤ 0 :=
  (mem_neg_nonnegSubsemiring_iff_nonpos f.val).mp f.neg_mem x

variable (X) in
/-- Canonical additive equivalence $C(X, \mathbb{R}_{\ge 0}) \simeq_+ C_-(X)$ sending
$f \mapsto -f$. -/
def nnrealAddEquivNonpos :
    C(X, ℝ≥0) ≃+ NegSubsemiring (ContinuousMap.nonnegSubsemiring X) :=
  (ContinuousMap.nnrealRingEquivNonnegSubsemiring X).toAddEquiv.trans
    (NegSubsemiring.negEquiv (ContinuousMap.nonnegSubsemiring X))

variable (X) in
/-- Definitional unfolding of `nnrealAddEquivNonpos`. -/
lemma nnrealAddEquivNonpos_def :
    nnrealAddEquivNonpos X =
      (ContinuousMap.nnrealRingEquivNonnegSubsemiring X).toAddEquiv.trans
        (NegSubsemiring.negEquiv (ContinuousMap.nonnegSubsemiring X)) :=
  rfl

/-- Pointwise evaluation of `nnrealAddEquivNonpos X f` is $-(f(x) : \mathbb{R})$. -/
@[simp, grind =]
theorem val_nnrealAddEquivNonpos (f : C(X, ℝ≥0)) (x : X) :
    (nnrealAddEquivNonpos X f).val x = -(f x : ℝ) :=
  rfl

/-- Pointwise evaluation of `(nnrealAddEquivNonpos X).symm f` is $-f(x)$. -/
@[simp, grind =]
theorem val_nnrealAddEquivNonpos_symm
    (f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X)) (x : X) :
    ((nnrealAddEquivNonpos X).symm f x : ℝ) = -f.val x :=
  rfl

/-- Negation preserves zero sets: $Z(-f) = Z_+(f)$ for every $f \in C(X, \mathbb{R}_{\ge 0})$. -/
@[simp, grind =]
theorem zeroSet_val_nnrealAddEquivNonpos (f : C(X, ℝ≥0)) :
    (nnrealAddEquivNonpos X f).val.zeroSet = f.nnrealZeroSet := by
  ext x
  simp [ContinuousMap.mem_zeroSet_iff, NNReal.coe_eq_zero]

/-- Zero set of `(nnrealAddEquivNonpos X).symm f` coincides with $Z(f)$ for every
$f \in C_-(X)$. -/
@[simp, grind =]
theorem nnrealZeroSet_nnrealAddEquivNonpos_symm
    (f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X)) :
    ((nnrealAddEquivNonpos X).symm f).nnrealZeroSet = f.val.zeroSet := by
  have h := zeroSet_val_nnrealAddEquivNonpos ((nnrealAddEquivNonpos X).symm f)
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

/-- A function $f \in C(X, \mathbb{R}_{\ge 0})$ is a unit if and only if `-f` is a unit in
$C(X, \mathbb{R})$. -/
theorem isUnit_val_nnrealAddEquivNonpos_iff (f : C(X, ℝ≥0)) :
    IsUnit (nnrealAddEquivNonpos X f).val ↔ IsUnit f := by
  rw [ContinuousMap.isUnit_iff_zeroSet_eq_empty, zeroSet_val_nnrealAddEquivNonpos,
    ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty]

/-- An element $f \in C_-(X)$ is a unit in $C(X, \mathbb{R})$ if and only if
`(nnrealAddEquivNonpos X).symm f` is a unit in $C(X, \mathbb{R}_{\ge 0})$. -/
theorem isUnit_nnrealAddEquivNonpos_symm_iff
    (f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X)) :
    IsUnit ((nnrealAddEquivNonpos X).symm f) ↔ IsUnit f.val := by
  rw [← isUnit_val_nnrealAddEquivNonpos_iff, AddEquiv.apply_symm_apply]

end NonposGammaSemiring

/-! ### 2. Zero-set intersection graph $\Gamma(C_-(X))$ and $\Gamma(C_+(X)) \simeq_{\mathrm{g}}
$\Gamma(C_-(X))$ -/

section NonposZeroSetGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- The **nonpositive zero-set intersection graph** $\Gamma(C_-(X))$ on nonunit functions in
$C_-(X)$, where distinct vertices $u \neq v$ are adjacent iff $Z(u) \cap Z(v) \neq \emptyset$. -/
def nonposZeroSetGraph :
    SimpleGraph {f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X) // ¬ IsUnit f.val} where
  Adj u v := u ≠ v ∧ (u.1.val.zeroSet ∩ v.1.val.zeroSet).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `nonposZeroSetGraph`. -/
lemma nonposZeroSetGraph_def
    (u v : {f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X) // ¬ IsUnit f.val}) :
    (nonposZeroSetGraph X).Adj u v = (u ≠ v ∧ (u.1.val.zeroSet ∩ v.1.val.zeroSet).Nonempty) :=
  rfl

/-- Adjacency characterization in `nonposZeroSetGraph`. -/
@[simp, grind =]
theorem nonposZeroSetGraph_adj
    (u v : {f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X) // ¬ IsUnit f.val}) :
    (nonposZeroSetGraph X).Adj u v ↔ u ≠ v ∧ (u.1.val.zeroSet ∩ v.1.val.zeroSet).Nonempty :=
  Iff.rfl

variable (X) in
/-- The canonical induced graph embedding $\Gamma(C_-(X)) \hookrightarrow_{\mathrm{g}}
\Gamma(C(X))$ forgetting nonpositivity. -/
def nonposToRealGraphEmb : nonposZeroSetGraph X ↪g ContinuousMap.zeroSetGraph X where
  toFun u := ⟨u.1.val, u.2⟩
  inj' u v h := Subtype.ext (NegSubsemiring.ext (congrArg Subtype.val h))
  map_rel_iff' {u v} := by
    rw [ContinuousMap.zeroSetGraph_adj, nonposZeroSetGraph_adj]
    refine and_congr_left' (not_congr ?_)
    exact ⟨fun h ↦ Subtype.ext (NegSubsemiring.ext (congrArg Subtype.val h)),
      fun h ↦ by subst h; rfl⟩

/-- Evaluation of `nonposToRealGraphEmb`. -/
@[simp, grind =]
theorem nonposToRealGraphEmb_apply
    (u : {f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X) // ¬ IsUnit f.val}) :
    (nonposToRealGraphEmb X u).1 = u.1.val :=
  rfl

/-- The image of `nonposToRealGraphEmb X` in $\Gamma(C(X))$ is precisely the set of nonunit
continuous functions $u$ satisfying $u(x) \le 0$ for all $x \in X$. -/
theorem range_nonposToRealGraphEmb :
    Set.range (nonposToRealGraphEmb X) =
      {u : {f : C(X, ℝ) // ¬ IsUnit f} | ∀ x : X, u.1 x ≤ 0} := by
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨v, rfl⟩ x
    exact nonpos_val_le_zero v.1 x
  · have hmem : -u.1 ∈ ContinuousMap.nonnegSubsemiring X :=
      (mem_neg_nonnegSubsemiring_iff_nonpos u.1).mpr hu
    exact ⟨⟨⟨u.1, hmem⟩, u.2⟩, rfl⟩

/-- The graph $\Gamma(C_-(X))$ equals the induced subgraph of $\Gamma(C(X))$ pulled back along
`nonposToRealGraphEmb X`. -/
theorem nonposZeroSetGraph_eq_comap :
    nonposZeroSetGraph X = (ContinuousMap.zeroSetGraph X).comap (nonposToRealGraphEmb X) := by
  ext u v
  exact (nonposToRealGraphEmb X).map_rel_iff.symm

variable (X) in
/-- Canonical graph isomorphism $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_-(X))$ induced by
$f \mapsto -f$. -/
def nnrealZeroSetGraphIsoNonpos :
    ContinuousMap.nnrealZeroSetGraph X ≃g nonposZeroSetGraph X where
  toFun u := ⟨nnrealAddEquivNonpos X u.1, (isUnit_val_nnrealAddEquivNonpos_iff u.1).not.mpr u.2⟩
  invFun v := ⟨(nnrealAddEquivNonpos X).symm v.1,
    (isUnit_nnrealAddEquivNonpos_symm_iff v.1).not.mpr v.2⟩
  left_inv u := Subtype.ext ((nnrealAddEquivNonpos X).symm_apply_apply u.1)
  right_inv v := Subtype.ext ((nnrealAddEquivNonpos X).apply_symm_apply v.1)
  map_rel_iff' {u v} := by
    rw [nonposZeroSetGraph_adj, ContinuousMap.nnrealZeroSetGraph_adj]
    change (⟨nnrealAddEquivNonpos X u.1,
          (isUnit_val_nnrealAddEquivNonpos_iff u.1).not.mpr u.2⟩ :
          {f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X) // ¬ IsUnit f.val}) ≠
        ⟨nnrealAddEquivNonpos X v.1,
          (isUnit_val_nnrealAddEquivNonpos_iff v.1).not.mpr v.2⟩ ∧
        ((nnrealAddEquivNonpos X u.1).val.zeroSet ∩
          (nnrealAddEquivNonpos X v.1).val.zeroSet).Nonempty ↔
      u ≠ v ∧ (u.1.nnrealZeroSet ∩ v.1.nnrealZeroSet).Nonempty
    rw [zeroSet_val_nnrealAddEquivNonpos, zeroSet_val_nnrealAddEquivNonpos]
    refine and_congr_left' (not_congr ?_)
    exact ⟨fun h ↦ Subtype.ext ((nnrealAddEquivNonpos X).injective (congrArg Subtype.val h)),
      fun h ↦ by subst h; rfl⟩

variable (X) in
/-- Definitional unfolding of `nnrealZeroSetGraphIsoNonpos`. -/
lemma nnrealZeroSetGraphIsoNonpos_def :
    nnrealZeroSetGraphIsoNonpos X =
      { toFun := fun u ↦ ⟨nnrealAddEquivNonpos X u.1,
          (isUnit_val_nnrealAddEquivNonpos_iff u.1).not.mpr u.2⟩
        invFun := fun v ↦ ⟨(nnrealAddEquivNonpos X).symm v.1,
          (isUnit_nnrealAddEquivNonpos_symm_iff v.1).not.mpr v.2⟩
        left_inv := fun u ↦ Subtype.ext ((nnrealAddEquivNonpos X).symm_apply_apply u.1)
        right_inv := fun v ↦ Subtype.ext ((nnrealAddEquivNonpos X).apply_symm_apply v.1)
        map_rel_iff' := (nnrealZeroSetGraphIsoNonpos X).map_rel_iff' } :=
  rfl

/-- Evaluation of `nnrealZeroSetGraphIsoNonpos`. -/
@[simp, grind =]
theorem nnrealZeroSetGraphIsoNonpos_apply (u : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (nnrealZeroSetGraphIsoNonpos X u).1 = nnrealAddEquivNonpos X u.1 :=
  rfl

/-- Evaluation of `(nnrealZeroSetGraphIsoNonpos X).symm`. -/
@[simp, grind =]
theorem nnrealZeroSetGraphIsoNonpos_symm_apply
    (v : {f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X) // ¬ IsUnit f.val}) :
    ((nnrealZeroSetGraphIsoNonpos X).symm v).1 = (nnrealAddEquivNonpos X).symm v.1 :=
  rfl

/-- Lift a graph isomorphism $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$ to a graph
isomorphism $\Gamma(C_-(X)) \simeq_{\mathrm{g}} \Gamma(C_-(Y))$. -/
def nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y) :
    nonposZeroSetGraph X ≃g nonposZeroSetGraph Y :=
  ((nnrealZeroSetGraphIsoNonpos X).symm.trans φ).trans (nnrealZeroSetGraphIsoNonpos Y)

/-- Definitional unfolding of `nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso`. -/
lemma nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso_def
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y) :
    nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso φ =
      ((nnrealZeroSetGraphIsoNonpos X).symm.trans φ).trans (nnrealZeroSetGraphIsoNonpos Y) :=
  rfl

/-- Evaluation of `nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso`. -/
@[simp, grind =]
theorem nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso_apply
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (u : {f : NegSubsemiring (ContinuousMap.nonnegSubsemiring X) // ¬ IsUnit f.val}) :
    (nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso φ u).1 =
      nnrealAddEquivNonpos Y (φ ((nnrealZeroSetGraphIsoNonpos X).symm u)).1 :=
  rfl

/-- Evaluation of `(nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso φ).symm`. -/
@[simp, grind =]
theorem nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso_symm_apply
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (v : {f : NegSubsemiring (ContinuousMap.nonnegSubsemiring Y) // ¬ IsUnit f.val}) :
    ((nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso φ).symm v).1 =
      nnrealAddEquivNonpos X (φ.symm ((nnrealZeroSetGraphIsoNonpos Y).symm v)).1 :=
  rfl

/-- Restrict a graph isomorphism $\Gamma(C_-(X)) \simeq_{\mathrm{g}} \Gamma(C_-(Y))$ to a graph
isomorphism $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$. -/
def nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso
    (ψ : nonposZeroSetGraph X ≃g nonposZeroSetGraph Y) :
    ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y :=
  ((nnrealZeroSetGraphIsoNonpos X).trans ψ).trans (nnrealZeroSetGraphIsoNonpos Y).symm

/-- Definitional unfolding of `nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso`. -/
lemma nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso_def
    (ψ : nonposZeroSetGraph X ≃g nonposZeroSetGraph Y) :
    nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso ψ =
      ((nnrealZeroSetGraphIsoNonpos X).trans ψ).trans (nnrealZeroSetGraphIsoNonpos Y).symm :=
  rfl

/-- Evaluation of `nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso`. -/
@[simp, grind =]
theorem nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso_apply
    (ψ : nonposZeroSetGraph X ≃g nonposZeroSetGraph Y) (u : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso ψ u).1 =
      (nnrealAddEquivNonpos Y).symm (ψ (nnrealZeroSetGraphIsoNonpos X u)).1 :=
  rfl

/-- Evaluation of `(nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso ψ).symm`. -/
@[simp, grind =]
theorem nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso_symm_apply
    (ψ : nonposZeroSetGraph X ≃g nonposZeroSetGraph Y) (v : {g : C(Y, ℝ≥0) // ¬ IsUnit g}) :
    ((nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso ψ).symm v).1 =
      (nnrealAddEquivNonpos X).symm (ψ.symm (nnrealZeroSetGraphIsoNonpos Y v)).1 :=
  rfl

/-- For arbitrary topological spaces $X$ and $Y$, $\Gamma(C_-(X)) \simeq_{\mathrm{g}}
\Gamma(C_-(Y))$ if and only if $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$. -/
theorem nonempty_nonposZeroSetGraph_iso_iff_nonempty_nnrealZeroSetGraph_iso :
    Nonempty (nonposZeroSetGraph X ≃g nonposZeroSetGraph Y) ↔
      Nonempty (ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y) :=
  ⟨fun ⟨ψ⟩ ↦ ⟨nnrealZeroSetGraphIso_of_nonposZeroSetGraphIso ψ⟩,
    fun ⟨φ⟩ ↦ ⟨nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso φ⟩⟩

end NonposZeroSetGraph

/-! ### 3. Semiring isomorphisms of $C_+(X)$ iff $\Gamma$-semiring isomorphisms of $C_-(X)$ -/

section GammaSemiringEquivalenceSection

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Forward construction: any semiring isomorphism $\psi : C(X, \mathbb{R}_{\ge 0}) \simeq+*
C(Y, \mathbb{R}_{\ge 0})$ induces a binary $\Gamma$-semiring isomorphism
$C_-(X) \simeq_\Gamma C_-(Y)$. -/
def gammaSemiringEquivOfNNRealRingEquiv (ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) :
    GammaSemiringEquiv
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y)) :=
  NegSubsemiring.negSubsemiringGammaEquivOfRingEquiv
    ((ContinuousMap.nnrealRingEquivNonnegSubsemiring X).symm.trans
      (ψ.trans (ContinuousMap.nnrealRingEquivNonnegSubsemiring Y)))

/-- Definitional unfolding of `gammaSemiringEquivOfNNRealRingEquiv`. -/
lemma gammaSemiringEquivOfNNRealRingEquiv_def (ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) :
    gammaSemiringEquivOfNNRealRingEquiv ψ =
      NegSubsemiring.negSubsemiringGammaEquivOfRingEquiv
        ((ContinuousMap.nnrealRingEquivNonnegSubsemiring X).symm.trans
          (ψ.trans (ContinuousMap.nnrealRingEquivNonnegSubsemiring Y))) :=
  rfl

/-- Pointwise evaluation of `gammaSemiringEquivOfNNRealRingEquiv`. -/
@[simp, grind =]
theorem val_gammaSemiringEquivOfNNRealRingEquiv (ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0))
    (a : NegSubsemiring (ContinuousMap.nonnegSubsemiring X)) (y : Y) :
    (gammaSemiringEquivOfNNRealRingEquiv ψ a).val y =
      -(ψ ((nnrealAddEquivNonpos X).symm a) y : ℝ) :=
  rfl

/-- Parameter evaluation of `gammaSemiringEquivOfNNRealRingEquiv`. -/
@[simp, grind =]
theorem val_toParamEquiv_gammaSemiringEquivOfNNRealRingEquiv (ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0))
    (α : NegSubsemiring (ContinuousMap.nonnegSubsemiring X)) (y : Y) :
    ((gammaSemiringEquivOfNNRealRingEquiv ψ).toParamEquiv α).val y =
      -(ψ ((nnrealAddEquivNonpos X).symm α) y : ℝ) :=
  rfl

/-- `gammaSemiringEquivOfNNRealRingEquiv ψ` intertwines `nnrealAddEquivNonpos` with `ψ`. -/
@[simp, grind =]
theorem gammaSemiringEquivOfNNRealRingEquiv_nnrealAddEquivNonpos (ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0))
    (f : C(X, ℝ≥0)) :
    gammaSemiringEquivOfNNRealRingEquiv ψ (nnrealAddEquivNonpos X f) =
      nnrealAddEquivNonpos Y (ψ f) := by
  ext y
  simp

/-- Reverse construction: any binary $\Gamma$-semiring isomorphism
$\Phi : C_-(X) \simeq_\Gamma C_-(Y)$ induces a semiring isomorphism
$C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$. -/
def nnrealRingEquivOfGammaSemiringEquiv
    (Φ : GammaSemiringEquiv
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))) :
    C(X, ℝ≥0) ≃+* C(Y, ℝ≥0) :=
  (ContinuousMap.nnrealRingEquivNonnegSubsemiring X).trans
    ((NegSubsemiring.ringEquivOfNegSubsemiringGammaEquiv Φ).trans
      (ContinuousMap.nnrealRingEquivNonnegSubsemiring Y).symm)

/-- Definitional unfolding of `nnrealRingEquivOfGammaSemiringEquiv`. -/
lemma nnrealRingEquivOfGammaSemiringEquiv_def
    (Φ : GammaSemiringEquiv
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))) :
    nnrealRingEquivOfGammaSemiringEquiv Φ =
      (ContinuousMap.nnrealRingEquivNonnegSubsemiring X).trans
        ((NegSubsemiring.ringEquivOfNegSubsemiringGammaEquiv Φ).trans
          (ContinuousMap.nnrealRingEquivNonnegSubsemiring Y).symm) :=
  rfl

/-- Pointwise evaluation of `nnrealRingEquivOfGammaSemiringEquiv` inside $\mathbb{R}$. -/
@[simp, grind =]
theorem coe_nnrealRingEquivOfGammaSemiringEquiv
    (Φ : GammaSemiringEquiv
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y)))
    (f : C(X, ℝ≥0)) (y : Y) :
    (nnrealRingEquivOfGammaSemiringEquiv Φ f y : ℝ) =
      (-(Φ (nnrealAddEquivNonpos X f)).val y) *
        (-(Φ.toParamEquiv (NegSubsemiring.negOne (ContinuousMap.nonnegSubsemiring X))).val y) :=
  rfl

/-- For arbitrary topological spaces $X$ and $Y$, $C(X, \mathbb{R}_{\ge 0}) \simeq+*
C(Y, \mathbb{R}_{\ge 0})$ if and only if $C_-(X) \simeq_\Gamma C_-(Y)$. -/
theorem nonempty_nnrealRingEquiv_iff_nonempty_gammaSemiringEquiv :
    Nonempty (C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) ↔
      Nonempty (GammaSemiringEquiv
        (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
        (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
        (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))
        (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))) :=
  ⟨fun ⟨ψ⟩ ↦ ⟨gammaSemiringEquivOfNNRealRingEquiv ψ⟩,
    fun ⟨Φ⟩ ↦ ⟨nnrealRingEquivOfGammaSemiringEquiv Φ⟩⟩

/-- Constructive graph isomorphism $\Gamma(C_-(X)) \simeq_{\mathrm{g}} \Gamma(C_-(Y))$ induced
by a $\Gamma$-semiring isomorphism $\Phi : C_-(X) \simeq_\Gamma C_-(Y)$. -/
def nonposZeroSetGraphIso_of_gammaSemiringEquiv
    (Φ : GammaSemiringEquiv
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))) :
    nonposZeroSetGraph X ≃g nonposZeroSetGraph Y :=
  nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso
    (nnrealRingEquivOfGammaSemiringEquiv Φ).nnrealZeroSetGraphIso

/-- Definitional unfolding of `nonposZeroSetGraphIso_of_gammaSemiringEquiv`. -/
lemma nonposZeroSetGraphIso_of_gammaSemiringEquiv_def
    (Φ : GammaSemiringEquiv
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))
      (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))) :
    nonposZeroSetGraphIso_of_gammaSemiringEquiv Φ =
      nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso
        (nnrealRingEquivOfGammaSemiringEquiv Φ).nnrealZeroSetGraphIso :=
  rfl

end GammaSemiringEquivalenceSection

/-! ### 4. Full seven-way equivalence theorem for realcompact spaces -/

section SevenWayEquivalence

/-- Combined seven-way equivalence for realcompact spaces $X$ and $Y$: homeomorphism of spaces,
$\Gamma$-semiring isomorphism of $C_-(X)$ and $C_-(Y)$, graph isomorphism of $\Gamma(C_-(X))$ and
$\Gamma(C_-(Y))$, semiring isomorphism of $C_+(X)$ and $C_+(Y)$, graph isomorphism of
$\Gamma(C_+(X))$ and $\Gamma(C_+(Y))$, graph isomorphism of $\Gamma(C(X))$ and $\Gamma(C(Y))$,
and ring isomorphism of $C(X)$ and $C(Y)$ are all equivalent. -/
theorem tfae_realcompact_full {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : TopologicalSpace.IsRealcompactSpace X)
    (hY : TopologicalSpace.IsRealcompactSpace Y) :
    [ Nonempty (X ≃ₜ Y),
      Nonempty (GammaSemiringEquiv
        (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
        (NegSubsemiring (ContinuousMap.nonnegSubsemiring X))
        (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))
        (NegSubsemiring (ContinuousMap.nonnegSubsemiring Y))),
      Nonempty (nonposZeroSetGraph X ≃g nonposZeroSetGraph Y),
      Nonempty (C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)),
      Nonempty (ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y),
      Nonempty (ContinuousMap.zeroSetGraph X ≃g ContinuousMap.zeroSetGraph Y),
      Nonempty (C(X, ℝ) ≃+* C(Y, ℝ)) ].TFAE := by
  tfae_have 1 → 4 :=
    (ContinuousMap.nonempty_homeomorph_iff_nonempty_nnrealRingEquiv hX hY).mp
  tfae_have 4 → 2 :=
    nonempty_nnrealRingEquiv_iff_nonempty_gammaSemiringEquiv.mp
  tfae_have 2 → 3 := fun ⟨Φ⟩ ↦ ⟨nonposZeroSetGraphIso_of_gammaSemiringEquiv Φ⟩
  tfae_have 3 → 5 :=
    nonempty_nonposZeroSetGraph_iso_iff_nonempty_nnrealZeroSetGraph_iso.mp
  tfae_have 5 → 6 :=
    nonempty_zeroSetGraph_iso_of_nonempty_nnrealZeroSetGraph_iso
  tfae_have 6 → 7 :=
    (ContinuousMap.nonempty_zeroSetGraph_iso_iff_nonempty_realRingEquiv hX hY).mp
  tfae_have 7 → 1 :=
    (ContinuousMap.nonempty_homeomorph_iff_nonempty_realRingEquiv hX hY).mpr
  tfae_finish

end SevenWayEquivalence

/-! ### 5. Realcompact non-vacuity and separation witnesses (`ℝ` vs `[0, 1]`) -/

section Witnesses

/-- Non-vacuity witness on the realcompact space $\mathbb{R}$: translation $x \mapsto x + 1$
exhibits non-identity equivalences across all seven structures of the realcompact equivalence
theorem. -/
theorem witness_real_realcompact_tfae :
    TopologicalSpace.IsRealcompactSpace ℝ ∧
      (∃ h : ℝ ≃ₜ ℝ, h ≠ Homeomorph.refl ℝ) ∧
      (∃ γ : GammaSemiringEquiv
          (NegSubsemiring (ContinuousMap.nonnegSubsemiring ℝ))
          (NegSubsemiring (ContinuousMap.nonnegSubsemiring ℝ))
          (NegSubsemiring (ContinuousMap.nonnegSubsemiring ℝ))
          (NegSubsemiring (ContinuousMap.nonnegSubsemiring ℝ)),
        γ ≠ GammaSemiringEquiv.refl _ _) ∧
      (∃ gNeg : nonposZeroSetGraph ℝ ≃g nonposZeroSetGraph ℝ,
        gNeg ≠ SimpleGraph.Iso.refl) ∧
      (∃ ψ : C(ℝ, ℝ≥0) ≃+* C(ℝ, ℝ≥0), ψ ≠ RingEquiv.refl _) ∧
      (∃ gPos : ContinuousMap.nnrealZeroSetGraph ℝ ≃g ContinuousMap.nnrealZeroSetGraph ℝ,
        gPos ≠ SimpleGraph.Iso.refl) ∧
      (∃ gReal : ContinuousMap.zeroSetGraph ℝ ≃g ContinuousMap.zeroSetGraph ℝ,
        gReal ≠ SimpleGraph.Iso.refl) ∧
      (∃ e : C(ℝ, ℝ) ≃+* C(ℝ, ℝ), e ≠ RingEquiv.refl _) := by
  let h : ℝ ≃ₜ ℝ := Homeomorph.addRight (1 : ℝ)
  let ψ : C(ℝ, ℝ≥0) ≃+* C(ℝ, ℝ≥0) := h.continuousMapRingEquiv ℝ≥0
  let γ := gammaSemiringEquivOfNNRealRingEquiv ψ
  let gPos := nnrealZeroSetGraphIso_of_ringEquiv ψ
  let gNeg := nonposZeroSetGraphIso_of_gammaSemiringEquiv γ
  let e : C(ℝ, ℝ) ≃+* C(ℝ, ℝ) := h.continuousMapRingEquiv ℝ
  let fPos : C(ℝ, ℝ≥0) := ⟨Real.toNNReal, continuous_real_toNNReal⟩
  have hfPos_nu : ¬ IsUnit fPos := by
    rw [isUnit_nnreal_iff_forall_ne_zero]
    intro hall
    exact hall 0 (by simp [fPos])
  let uPos : {f : C(ℝ, ℝ≥0) // ¬ IsUnit f} := ⟨fPos, hfPos_nu⟩
  have hh : h ≠ Homeomorph.refl ℝ := fun heq ↦ by
    have h0 := congrArg (fun k : ℝ ≃ₜ ℝ ↦ k 0) heq
    change (0 : ℝ) + 1 = 0 at h0
    norm_num at h0
  have hψ : ψ ≠ RingEquiv.refl _ := fun heq ↦ by
    have h1 := DFunLike.congr_fun (congrArg (fun k : C(ℝ, ℝ≥0) ≃+* C(ℝ, ℝ≥0) ↦ k fPos) heq) 1
    change ψ fPos 1 = fPos 1 at h1
    have hL : ψ fPos 1 = 0 := by
      change fPos (h.symm 1) = 0
      change Real.toNNReal (1 + (-1 : ℝ)) = 0
      simp
    have hR : fPos 1 = 1 := by simp [fPos]
    rw [hL, hR] at h1
    exact zero_ne_one h1
  have hγ : γ ≠ GammaSemiringEquiv.refl _ _ := fun heq ↦ by
    let a := nnrealAddEquivNonpos ℝ fPos
    have h1 := DFunLike.congr_fun
      (congrArg (fun k ↦ (k a).val) heq) (1 : ℝ)
    change (γ a).val 1 = a.val 1 at h1
    have hL : (γ a).val 1 = 0 := by
      simp only [γ, a, gammaSemiringEquivOfNNRealRingEquiv_nnrealAddEquivNonpos,
        val_nnrealAddEquivNonpos]
      change -((fPos (h.symm 1) : ℝ≥0) : ℝ) = 0
      change -(Real.toNNReal (1 + (-1 : ℝ)) : ℝ) = 0
      simp
    have hR : a.val 1 = -1 := by
      simp [a, fPos]
    rw [hL, hR] at h1
    norm_num at h1
  have hgPos : gPos ≠ SimpleGraph.Iso.refl := fun heq ↦ by
    have h1 := DFunLike.congr_fun
      (congrArg (fun k : ContinuousMap.nnrealZeroSetGraph ℝ ≃g
        ContinuousMap.nnrealZeroSetGraph ℝ ↦ (k uPos).1) heq) 1
    change (gPos uPos).1 1 = uPos.1 1 at h1
    have hL : (gPos uPos).1 1 = 0 := by
      change ψ fPos 1 = 0
      change Real.toNNReal (1 + (-1 : ℝ)) = 0
      simp
    have hR : uPos.1 1 = 1 := by simp [uPos, fPos]
    rw [hL, hR] at h1
    exact zero_ne_one h1
  have hgNeg : gNeg ≠ SimpleGraph.Iso.refl := fun heq ↦ by
    let uNeg := nnrealZeroSetGraphIsoNonpos ℝ uPos
    have h1 := DFunLike.congr_fun
      (congrArg (fun k : nonposZeroSetGraph ℝ ≃g nonposZeroSetGraph ℝ ↦ (k uNeg).1.val) heq) 1
    change (gNeg uNeg).1.val 1 = uNeg.1.val 1 at h1
    have hL : (gNeg uNeg).1.val 1 = 0 := by
      simp only [gNeg, uNeg, nonposZeroSetGraphIso_of_gammaSemiringEquiv,
        nonposZeroSetGraphIso_of_nnrealZeroSetGraphIso_apply,
        RelIso.symm_apply_apply, val_nnrealAddEquivNonpos,
        neg_eq_zero, NNReal.coe_eq_zero]
      change (nnrealRingEquivOfGammaSemiringEquiv γ) uPos.1 1 = 0
      rw [← NNReal.coe_eq_zero, coe_nnrealRingEquivOfGammaSemiringEquiv]
      have hz : (γ (nnrealAddEquivNonpos ℝ uPos.1)).val 1 = 0 := by
        simp only [γ, gammaSemiringEquivOfNNRealRingEquiv_nnrealAddEquivNonpos,
          val_nnrealAddEquivNonpos, neg_eq_zero, NNReal.coe_eq_zero]
        change ψ fPos 1 = 0
        change Real.toNNReal (1 + (-1 : ℝ)) = 0
        simp
      rw [hz, neg_zero, zero_mul]
    have hR : uNeg.1.val 1 = -1 := by
      simp [uNeg, uPos, fPos]
    rw [hL, hR] at h1
    norm_num at h1
  have he : e ≠ RingEquiv.refl _ := fun heq ↦ by
    have h0 := DFunLike.congr_fun
      (congrArg (fun k : C(ℝ, ℝ) ≃+* C(ℝ, ℝ) ↦ k (ContinuousMap.id ℝ)) heq) 0
    change (0 : ℝ) + (-1 : ℝ) = 0 at h0
    norm_num at h0
  exact ⟨TopologicalSpace.isRealcompactSpace_real, ⟨h, hh⟩, ⟨γ, hγ⟩, ⟨gNeg, hgNeg⟩,
    ⟨ψ, hψ⟩, ⟨gPos, hgPos⟩, ContinuousMap.exists_ne_refl_zeroSetGraph_iso_real, ⟨e, he⟩⟩

/-- Separation witness across all seven equivalences: $\mathbb{R}$ and $[0, 1]$ are both
realcompact, yet none of the seven equivalences holds between them. -/
theorem not_equiv_real_Icc_seven :
    TopologicalSpace.IsRealcompactSpace ℝ ∧
      TopologicalSpace.IsRealcompactSpace (Set.Icc (0 : ℝ) 1) ∧
      ¬ Nonempty (ℝ ≃ₜ Set.Icc (0 : ℝ) 1) ∧
      ¬ Nonempty (GammaSemiringEquiv
          (NegSubsemiring (ContinuousMap.nonnegSubsemiring ℝ))
          (NegSubsemiring (ContinuousMap.nonnegSubsemiring ℝ))
          (NegSubsemiring (ContinuousMap.nonnegSubsemiring (Set.Icc (0 : ℝ) 1)))
          (NegSubsemiring (ContinuousMap.nonnegSubsemiring (Set.Icc (0 : ℝ) 1)))) ∧
      ¬ Nonempty (nonposZeroSetGraph ℝ ≃g nonposZeroSetGraph (Set.Icc (0 : ℝ) 1)) ∧
      ¬ Nonempty (C(ℝ, ℝ≥0) ≃+* C(Set.Icc (0 : ℝ) 1, ℝ≥0)) ∧
      ¬ Nonempty (ContinuousMap.nnrealZeroSetGraph ℝ ≃g
          ContinuousMap.nnrealZeroSetGraph (Set.Icc (0 : ℝ) 1)) ∧
      ¬ Nonempty (ContinuousMap.zeroSetGraph ℝ ≃g
          ContinuousMap.zeroSetGraph (Set.Icc (0 : ℝ) 1)) ∧
      ¬ Nonempty (C(ℝ, ℝ) ≃+* C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  have hR : TopologicalSpace.IsRealcompactSpace ℝ := TopologicalSpace.isRealcompactSpace_real
  have hIcc : TopologicalSpace.IsRealcompactSpace (Set.Icc (0 : ℝ) 1) :=
    TopologicalSpace.IsRealcompactSpace.of_compactSpace
  have htfae := tfae_realcompact_full hR hIcc
  have h6 : ¬ Nonempty (ContinuousMap.zeroSetGraph ℝ ≃g
      ContinuousMap.zeroSetGraph (Set.Icc (0 : ℝ) 1)) :=
    ContinuousMap.not_nonempty_zeroSetGraph_iso_real_Icc
  refine ⟨hR, hIcc, ?_, ?_, ?_, ?_, ?_, h6, ?_⟩
  · exact mt (htfae.out 1 6).mp h6
  · exact mt (htfae.out 2 6).mp h6
  · exact mt (htfae.out 3 6).mp h6
  · exact mt (htfae.out 4 6).mp h6
  · exact mt (htfae.out 5 6).mp h6
  · exact mt (htfae.out 7 6).mp h6

end Witnesses

end Papers.arxiv_2407_08235
