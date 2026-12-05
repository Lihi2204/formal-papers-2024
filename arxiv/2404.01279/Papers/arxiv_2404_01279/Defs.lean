module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ellison, "Lower bounds and
   integrality gaps in simplicial decomposition", arXiv:2404.01279,
   https://arxiv.org/abs/2404.01279v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Orientability
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Admissible Simplicial Complexes, Simplicial Decomposition Volumes, and Cone Decompositions

Foundational definitions and cone-homotopy existence results from Section 1 and Section 5 of
Matthew Ellison, *Lower bounds and integrality gaps in simplicial decomposition*
(`arXiv:2404.01279v1`):

1. **Simplicial chains and oriented simplices on a vertex set**: `SimplexCell V n` (as
   `AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n`),
   `VertexChain V R n` (as `TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R n`),
   oriented simplices `OrientedSimplex V n`, explicit sorted-vertex cells
   (`mkCell0`, `mkCell1`, `mkCell2`, `mkCell3`), and the alternating boundary operator
   `simplexBoundary R n`.
2. **Admissible $d$-complexes**: `AdmissibleComplex V d` packaging a finite pure $d$-dimensional
   (`d ≥ 1`) `AbstractSimplicialComplex V` together with a boundaryless integral orientation chain
   on its $d$-facets (`IsBoundaryless V ℤ chain`), plus a bridge from closed orientable weak
   $d$-pseudomanifolds (`AbstractSimplicialComplex.IsOrientablePseudomanifold`).
3. **$\ell^1$-norm and decomposition volumes $V_\mathbb{Z}$, $V_\mathbb{Q}$, $V_\mathbb{R}$**:
   `l1Norm`, `IsDecomp`, `volZ`, `volQ`, and `volR`.
4. **Cone operator $w \wedge \alpha$**: `coneCell` and `coneChain`, proving the chain homotopy
   identity `∂(w ∧ α) + w ∧ (∂α) = α` for `n ≥ 1`, which yields unconditional integral and
   rational decompositions of every boundaryless chain.

## Main declarations

- `SimplexCell`, `VertexChain`, `simplexBoundary`, `IsBoundaryless`, `OrientedSimplex`,
  `mkCell0`, `mkCell1`, `mkCell2`, `mkCell3`.
- `AdmissibleComplex`, `AdmissibleComplex.ofIsOrientablePseudomanifold`,
  `BundledAdmissibleComplex`.
- `l1Norm`, `IsDecomp`, `volZ`, `volQ`, `volR`.
- `coneCell`, `coneChain`, `boundary_coneChain_add_coneChain_boundary`,
  `exists_isDecomp_of_boundary_eq_zero`, `AdmissibleComplex.exists_isDecomp_Z`.

## Source correspondence

- Section 1 (`main.tex`, lines 43–48):
  `AdmissibleComplex`, `VertexChain`, `l1Norm`, `IsDecomp`, `volZ`, `volQ`.
- Section 5 (`main.tex`, lines 227–237):
  `coneCell`, `coneChain`, `boundary_coneChain_add_coneChain_boundary`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Finsupp

namespace Papers.arxiv_2404_01279

/-! ### Simplicial cells, chains, and oriented simplices on a vertex set -/

section Chains

variable (V : Type*)

/-- An unoriented `n`-simplex on vertex type `V`, realized as an `n`-cell of the full abstract
simplicial complex `⊤` on `V` (i.e. a subset of `V` of cardinality `n + 1`). -/
abbrev SimplexCell (n : ℕ) :=
  AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n

/-- Fintype instance on `SimplexCell V n` when `V` is finite. -/
noncomputable instance instFintypeSimplexCell [Fintype V] {n : ℕ} : Fintype (SimplexCell V n) :=
  Fintype.ofInjective (fun c : SimplexCell V n ↦ c.1.1) fun a b h ↦ by
    ext1
    ext1
    exact h

/-- Simplicial `n`-chains on vertex type `V` with coefficients in `R`. -/
abbrev VertexChain (R : Type*) [Semiring R] (n : ℕ) :=
  TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R n

/-- An oriented `n`-simplex on vertex type `V`, represented by an unoriented `n`-cell together
with an orientation sign (`true` for the increasing vertex enumeration, `false` for its
opposite). -/
abbrev OrientedSimplex (n : ℕ) := SimplexCell V n × Bool

namespace OrientedSimplex

variable {V} {n : ℕ}

/-- Reversal of orientation of an oriented `n`-simplex. -/
def rev (T : OrientedSimplex V n) : OrientedSimplex V n := (T.1, !T.2)

theorem rev_def (T : OrientedSimplex V n) : T.rev = (T.1, !T.2) := rfl

@[simp, grind =]
theorem rev_fst (T : OrientedSimplex V n) : T.rev.1 = T.1 := rfl

@[simp, grind =]
theorem rev_snd (T : OrientedSimplex V n) : T.rev.2 = !T.2 := rfl

@[simp]
theorem rev_true (c : SimplexCell V n) :
    OrientedSimplex.rev ((c, true) : OrientedSimplex V n) = (c, false) := rfl

@[simp]
theorem rev_false (c : SimplexCell V n) :
    OrientedSimplex.rev ((c, false) : OrientedSimplex V n) = (c, true) := rfl

@[simp, grind =]
theorem rev_rev (T : OrientedSimplex V n) : T.rev.rev = T := by
  ext <;> simp [rev]

theorem rev_ne (T : OrientedSimplex V n) : T.rev ≠ T := by
  intro h
  have := congrArg Prod.snd h
  cases hb : T.2 <;> simp [rev, hb] at this

/-- The signed basis chain corresponding to an oriented `n`-simplex. -/
noncomputable def toChain (R : Type*) [Ring R] (T : OrientedSimplex V n) : VertexChain V R n :=
  (if T.2 then (1 : R) else -1) • single T.1 1

theorem toChain_def (R : Type*) [Ring R] (T : OrientedSimplex V n) :
    T.toChain R = (if T.2 then (1 : R) else -1) • single T.1 1 := rfl

@[simp]
theorem toChain_true (R : Type*) [Ring R] (c : SimplexCell V n) :
    OrientedSimplex.toChain R ((c, true) : OrientedSimplex V n) = single c 1 := by
  simp [toChain]

@[simp]
theorem toChain_false (R : Type*) [Ring R] (c : SimplexCell V n) :
    OrientedSimplex.toChain R ((c, false) : OrientedSimplex V n) = -single c 1 := by
  simp [toChain]

@[simp]
theorem toChain_rev (R : Type*) [Ring R] (T : OrientedSimplex V n) :
    T.rev.toChain R = -T.toChain R := by
  cases hb : T.2 <;> simp [toChain, rev, hb]

/-- Construct an oriented `n`-simplex from an injective `(n + 1)`-tuple of vertices using the
parity of the sorting permutation. -/
noncomputable def ofTuple [LinearOrder V] {g : Fin (n + 1) → V} (hg : Function.Injective g) :
    OrientedSimplex V n :=
  let c : SimplexCell V n :=
    ⟨⟨Finset.univ.image g, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      (Finset.univ_nonempty.image g)⟩, by simp [Finset.card_image_of_injective _ hg]⟩
  (c, Equiv.Perm.sign (Tuple.sort g) == 1)

end OrientedSimplex

/-- Mapping coefficients of a chain along a ring homomorphism. -/
noncomputable def mapChain {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {n : ℕ}
    (α : VertexChain V R n) : VertexChain V S n :=
  Finsupp.mapRange f f.map_zero α

theorem mapChain_def {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {n : ℕ}
    (α : VertexChain V R n) :
    mapChain V f α = Finsupp.mapRange f f.map_zero α := rfl

@[simp, grind =]
theorem mapChain_apply {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {n : ℕ}
    (α : VertexChain V R n) (c : SimplexCell V n) :
    mapChain V f α c = f (α c) :=
  Finsupp.mapRange_apply

@[simp]
theorem mapChain_zero {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    mapChain V f (0 : VertexChain V R n) = 0 := by
  ext c; simp [mapChain]

@[simp]
theorem mapChain_single {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {n : ℕ}
    (c : SimplexCell V n) (a : R) :
    mapChain V f (single c a) = single c (f a) :=
  Finsupp.mapRange_single

variable [LinearOrder V]

/-- The alternating simplicial boundary operator `C_{n + 1}(V; R) →ₗ[R] C_n(V; R)`. -/
noncomputable def simplexBoundary (R : Type*) [Ring R] (n : ℕ) :
    VertexChain V R (n + 1) →ₗ[R] VertexChain V R n :=
  TauCeti.OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex V)) R n

theorem simplexBoundary_def (R : Type*) [Ring R] (n : ℕ) :
    simplexBoundary V R n =
      TauCeti.OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex V)) R n := rfl

@[simp]
theorem simplexBoundary_single (R : Type*) [Ring R] {n : ℕ}
    (c : SimplexCell V (n + 1)) (a : R) :
    simplexBoundary V R n (single c a) =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • single (c.face j) a :=
  TauCeti.OrderedSimplicialChain.boundary_single R c a

theorem simplexBoundary_comp_simplexBoundary (R : Type*) [Ring R] (n : ℕ) :
    simplexBoundary V R n ∘ₗ simplexBoundary V R (n + 1) = 0 :=
  TauCeti.OrderedSimplicialChain.boundary_boundary R n

theorem simplexBoundary_simplexBoundary (R : Type*) [Ring R] {n : ℕ}
    (α : VertexChain V R (n + 2)) :
    simplexBoundary V R n (simplexBoundary V R (n + 1) α) = 0 :=
  LinearMap.congr_fun (simplexBoundary_comp_simplexBoundary V R n) α

/-- Predicate that a `d`-chain is boundaryless with respect to the canonical outgoing boundary
`(⊤ : AbstractSimplicialComplex V).outBoundary R d`. -/
def IsBoundaryless (R : Type*) [Ring R] {d : ℕ} (κ : VertexChain V R d) : Prop :=
  (⊤ : AbstractSimplicialComplex V).outBoundary R d κ = 0

theorem isBoundaryless_def (R : Type*) [Ring R] {d : ℕ} (κ : VertexChain V R d) :
    IsBoundaryless V R κ ↔ (⊤ : AbstractSimplicialComplex V).outBoundary R d κ = 0 := Iff.rfl

@[simp, grind =]
theorem isBoundaryless_succ_iff (R : Type*) [Ring R] {n : ℕ} (κ : VertexChain V R (n + 1)) :
    IsBoundaryless V R κ ↔ simplexBoundary V R n κ = 0 := by
  rw [isBoundaryless_def, AbstractSimplicialComplex.outBoundary_succ, simplexBoundary_def]

theorem mapChain_simplexBoundary {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {n : ℕ}
    (α : VertexChain V R (n + 1)) :
    mapChain V f (simplexBoundary V R n α) = simplexBoundary V S n (mapChain V f α) := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => simp [mapChain]
  | add x y hx hy =>
    have hxy : mapChain V f (x + y) = mapChain V f x + mapChain V f y := by
      ext c; simp
    rw [map_add, hxy, map_add, ← hx, ← hy]
    ext τ
    simp
  | single c a =>
    ext τ
    simp only [mapChain_single, simplexBoundary_single, mapChain_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, map_sum, map_mul, map_pow, map_neg,
      map_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp

end Chains

/-! ### Admissible `d`-complexes -/

section Admissible

/-- Embed a `d`-cell of a subcomplex `K : AbstractSimplicialComplex V` into `SimplexCell V d`. -/
def embedCell {V : Type*} {d : ℕ} {K : AbstractSimplicialComplex V}
    (c : AbstractSimplicialComplex.RealizationCell K d) : SimplexCell V d :=
  ⟨⟨c.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by omega))⟩, c.2⟩

/-- Injectivity of `embedCell`. -/
theorem embedCell_injective {V : Type*} {d : ℕ} {K : AbstractSimplicialComplex V} :
    Function.Injective (embedCell (K := K) (d := d)) := by
  intro a b h
  ext1
  ext1
  exact congrArg (fun x ↦ x.1.1) h

variable (V : Type*) [Fintype V] [LinearOrder V]

/-- An *admissible `d`-complex* on vertex type `V` (`d ≥ 1`): a pure `d`-dimensional abstract
simplicial complex `complex` equipped with an orientation sign `±1` on each `d`-facet
(represented by the integral `d`-chain `chain`) such that `chain` is boundaryless. -/
structure AdmissibleComplex (d : ℕ) where
  /-- Positive dimension `d ≥ 1` so facets carry two opposite orientations and `(d - 1)`-ridges. -/
  one_le_dim : 1 ≤ d
  /-- The underlying abstract simplicial complex on `V`. -/
  complex : AbstractSimplicialComplex V
  /-- Purity of dimension `d`. -/
  isPure : complex.toPreAbstractSimplicialComplex.IsPure d
  /-- The oriented facet `d`-chain `∑ F_i`. -/
  chain : VertexChain V ℤ d
  /-- Every `d`-face of `complex` appears in `chain` with coefficient `1` or `-1`. -/
  coeff_facet : ∀ c : SimplexCell V d, c.1.1 ∈ complex → chain c = 1 ∨ chain c = -1
  /-- Every `d`-simplex outside `complex` has coefficient `0` in `chain`. -/
  coeff_outside : ∀ c : SimplexCell V d, c.1.1 ∉ complex → chain c = 0
  /-- The boundarylessness condition `∂(∑ F_i) = 0`. -/
  boundaryless : IsBoundaryless V ℤ chain

namespace AdmissibleComplex

variable {V}

/-- Recover the `Fintype V` instance packaged inside `AdmissibleComplex V d`. -/
@[instance_reducible]
def fintype {d : ℕ} (_ : AdmissibleComplex V d) : Fintype V := inferInstance

omit [Fintype V] in
/-- In positive degree `n + 1`, the facet chain of an admissible complex has zero boundary. -/
theorem simplexBoundary_chain {n : ℕ} (K : AdmissibleComplex V (n + 1)) :
    simplexBoundary V ℤ n K.chain = 0 :=
  (isBoundaryless_succ_iff V ℤ K.chain).mp K.boundaryless

/-- Every closed orientable weak `(n + 1)`-pseudomanifold with an integral fundamental chain
forms an admissible `(n + 1)`-complex. -/
noncomputable def ofIsOrientablePseudomanifold {K : AbstractSimplicialComplex V} {n : ℕ}
    (hclosed : K.IsClosedWeakPseudomanifold (n + 1))
    (c : TauCeti.OrderedSimplicialChain K ℤ (n + 1))
    (hc : K.IsFundamentalChain (n + 1) c) : AdmissibleComplex V (n + 1) where
  one_le_dim := Nat.succ_pos n
  complex := K
  isPure := (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
    (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
      (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hclosed).1)).1
  chain := Finsupp.embDomain ⟨@embedCell V (n + 1) K, @embedCell_injective V (n + 1) K⟩ c
  coeff_facet σ hσ := by
    let σ' : AbstractSimplicialComplex.RealizationCell K (n + 1) := ⟨⟨σ.1.1, hσ⟩, σ.2⟩
    have heq : @embedCell V (n + 1) K σ' = σ := by ext; rfl
    rw [← heq]
    simp only [Finsupp.embDomain_apply, Function.Embedding.coeFn_mk]
    split_ifs with hex
    · have hinj : hex.choose = σ' := @embedCell_injective V (n + 1) K hex.choose σ' hex.choose_spec
      rw [hinj]
      exact (K.isFundamentalChain_iff.mp hc).1 σ'
    · exact absurd ⟨σ', rfl⟩ hex
  coeff_outside σ hσ := by
    refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
    rintro ⟨σ', h'⟩
    have : σ'.1.1 = σ.1.1 := congrArg (fun x ↦ x.1.1) h'
    exact hσ (this ▸ σ'.1.2)
  boundaryless := by
    rw [isBoundaryless_succ_iff]
    have hbd0 : K.outBoundary ℤ (n + 1) c = 0 :=
      ((K.isFundamentalChain_iff_outBoundary_eq_zero (by omega) hclosed).mp hc).2
    rw [AbstractSimplicialComplex.outBoundary_succ] at hbd0
    have hmap : ∀ (z : TauCeti.OrderedSimplicialChain K ℤ (n + 1)) (τ : SimplexCell V n),
        simplexBoundary V ℤ n
            (Finsupp.embDomain ⟨@embedCell V (n + 1) K, @embedCell_injective V (n + 1) K⟩ z) τ =
          z.sum fun x a ↦ a *
            TauCeti.OrderedSimplicialChain.boundaryCell ℤ (@embedCell V (n + 1) K x) τ := by
      intro z τ
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [Finsupp.embDomain_add, map_add, Finsupp.add_apply, hx, hy,
          Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      | single x a =>
        rw [Finsupp.embDomain_single, Function.Embedding.coeFn_mk, simplexBoundary_single,
          Finsupp.sum_single_index (by simp)]
        simp only [TauCeti.OrderedSimplicialChain.boundaryCell_def, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
    ext τ
    rw [hmap c τ, Finsupp.zero_apply]
    by_cases hτ : τ.1.1 ∈ K
    · let τ' : AbstractSimplicialComplex.RealizationCell K n := ⟨⟨τ.1.1, hτ⟩, τ.2⟩
      have hτeq : @embedCell V n K τ' = τ := by ext; rfl
      have hbd_eq : ∀ z : TauCeti.OrderedSimplicialChain K ℤ (n + 1),
          TauCeti.OrderedSimplicialChain.boundary ℤ n z τ' =
            z.sum fun x a ↦ a *
              TauCeti.OrderedSimplicialChain.boundaryCell ℤ (@embedCell V (n + 1) K x)
                (@embedCell V n K τ') := by
        intro z
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy =>
          rw [map_add, Finsupp.add_apply, hx, hy,
            Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
        | single x a =>
          rw [TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.sum_single_index (by simp)]
          simp only [TauCeti.OrderedSimplicialChain.boundaryCell_def, Finsupp.finsetSum_apply,
            Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hface : @embedCell V n K (x.face j) = (@embedCell V (n + 1) K x).face j := by
            apply AbstractSimplicialComplex.RealizationCell.ext
            simp only [embedCell, AbstractSimplicialComplex.RealizationCell.face_val]
            have h1 : OrderEmbedding.ofStrictMono x.vertexEmbedding x.strictMono_vertexEmbedding =
                x.1.1.orderEmbOfFin x.2 :=
              Finset.orderEmbOfFin_unique' x.2 (fun i ↦ x.vertexEmbedding_mem i)
            have h2 : OrderEmbedding.ofStrictMono (@embedCell V (n + 1) K x).vertexEmbedding
                (@embedCell V (n + 1) K x).strictMono_vertexEmbedding =
                x.1.1.orderEmbOfFin x.2 :=
              Finset.orderEmbOfFin_unique' x.2
                (fun i ↦ (@embedCell V (n + 1) K x).vertexEmbedding_mem i)
            have hv : (x.vertexEmbedding : Fin (n + 1 + 1) → V) =
                ((@embedCell V (n + 1) K x).vertexEmbedding : Fin (n + 1 + 1) → V) :=
              congrArg (fun f : Fin (n + 1 + 1) ↪o V ↦ (f : Fin (n + 1 + 1) → V))
                (h1.trans h2.symm)
            rw [congrFun hv j]
            rfl
          have hiff : x.face j = τ' ↔ (@embedCell V (n + 1) K x).face j = @embedCell V n K τ' := by
            rw [← hface]
            exact embedCell_injective.eq_iff.symm
          simp only [hiff]
          split_ifs <;> ring
      have h0 := congrFun (congrArg DFunLike.coe hbd0) τ'
      rw [hbd_eq c, hτeq, Finsupp.zero_apply] at h0
      exact h0
    · rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnot : ¬ τ.1.1 ⊆ (@embedCell V (n + 1) K x).1.1 := fun hsub ↦
        hτ ((K.isRelLowerSet_faces x.1.2).2 hsub (Finset.card_pos.mp (by omega)))
      rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ
        (@embedCell V (n + 1) K x) τ hnot, mul_zero]

end AdmissibleComplex

end Admissible

/-- Bundled admissible `d`-complex carrying its finite linearly ordered vertex type, used to
iterate disjoint unions cleanly. -/
structure BundledAdmissibleComplex (d : ℕ) where
  /-- Underlying vertex type. -/
  V : Type*
  /-- Finiteness of `V`. -/
  [fintypeV : Fintype V]
  /-- Linear order on `V`. -/
  [linearOrderV : LinearOrder V]
  /-- Underlying admissible `d`-complex on `V`. -/
  admissible : AdmissibleComplex V d

attribute [instance] BundledAdmissibleComplex.fintypeV BundledAdmissibleComplex.linearOrderV

/-! ### $\ell^1$-norm, decompositions, and volumes $V_\mathbb{Z}$, $V_\mathbb{Q}$, $V_\mathbb{R}$ -/

section Volume

variable {V : Type*}

/-- The $\ell^1$-norm `|α|_1 = ∑_c |α(c)|` of a simplicial chain. -/
noncomputable def l1Norm {R : Type*} [Ring R] [LinearOrder R] {n : ℕ}
    (α : VertexChain V R n) : R :=
  α.sum fun _ x ↦ |x|

theorem l1Norm_def {R : Type*} [Ring R] [LinearOrder R] {n : ℕ}
    (α : VertexChain V R n) :
    l1Norm α = α.sum fun _ x ↦ |x| := rfl

theorem l1Norm_nonneg {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (α : VertexChain V R n) :
    0 ≤ l1Norm α :=
  Finsupp.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem l1Norm_zero (R : Type*) [Ring R] [LinearOrder R] (n : ℕ) :
    l1Norm (0 : VertexChain V R n) = 0 := by
  simp [l1Norm]

theorem l1Norm_add_le {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (α β : VertexChain V R n) :
    l1Norm (α + β) ≤ l1Norm α + l1Norm β := by
  classical
  let s := α.support ∪ β.support
  have h1 : l1Norm (α + β) = ∑ c ∈ s, |(α + β) c| :=
    Finsupp.sum_of_support_subset (α + β) Finsupp.support_add (fun _ x ↦ |x|)
      (fun _ _ ↦ abs_zero)
  have h2 : l1Norm α = ∑ c ∈ s, |α c| :=
    Finsupp.sum_of_support_subset α Finset.subset_union_left (fun _ x ↦ |x|)
      (fun _ _ ↦ abs_zero)
  have h3 : l1Norm β = ∑ c ∈ s, |β c| :=
    Finsupp.sum_of_support_subset β Finset.subset_union_right (fun _ x ↦ |x|)
      (fun _ _ ↦ abs_zero)
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ ↦ abs_add_le (α c) (β c)

theorem l1Norm_smul {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (a : R) (α : VertexChain V R n) :
    l1Norm (a • α) = |a| * l1Norm α := by
  classical
  have h1 : l1Norm (a • α) = ∑ c ∈ α.support, |(a • α) c| :=
    Finsupp.sum_of_support_subset (a • α) Finsupp.support_smul (fun _ x ↦ |x|)
      (fun _ _ ↦ abs_zero)
  rw [h1, l1Norm, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [abs_mul]

@[simp]
theorem l1Norm_single {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (c : SimplexCell V n) (a : R) :
    l1Norm (single c a) = |a| := by
  rw [l1Norm, Finsupp.sum_single_index abs_zero]

variable [LinearOrder V]

/-- Predicate that a `(d + 1)`-chain `α` decomposes a `d`-chain `κ` (`∂α = κ`). -/
def IsDecomp (R : Type*) [Ring R] {d : ℕ} (κ : VertexChain V R d)
    (α : VertexChain V R (d + 1)) : Prop :=
  simplexBoundary V R d α = κ

theorem isDecomp_def (R : Type*) [Ring R] {d : ℕ} (κ : VertexChain V R d)
    (α : VertexChain V R (d + 1)) :
    IsDecomp R κ α = (simplexBoundary V R d α = κ) := rfl

@[simp, grind =]
theorem isDecomp_iff (R : Type*) [Ring R] {d : ℕ} {κ : VertexChain V R d}
    {α : VertexChain V R (d + 1)} :
    IsDecomp R κ α ↔ simplexBoundary V R d α = κ := Iff.rfl

/-- The minimum number of integral `(d + 1)`-simplices decomposing a `d`-chain `κ`
(`0` if no integral decomposition exists). -/
noncomputable def volZ {d : ℕ} (κ : VertexChain V ℤ d) : ℕ :=
  sInf { m : ℕ | ∃ α : VertexChain V ℤ (d + 1), IsDecomp ℤ κ α ∧ l1Norm α = (m : ℤ) }

/-- Predicate that a rational `(d + 1)`-chain `α` is an optimal decomposition of `κ`. -/
def IsOptimalQDecomp {d : ℕ} (κ : VertexChain V ℚ d) (α : VertexChain V ℚ (d + 1)) : Prop :=
  IsDecomp ℚ κ α ∧ ∀ β : VertexChain V ℚ (d + 1), IsDecomp ℚ κ β → l1Norm α ≤ l1Norm β

/-- The rational simplicial decomposition volume `V_ℚ(κ)` (`0` if unfeasible). -/
noncomputable def volQ {d : ℕ} (κ : VertexChain V ℚ d) : ℚ :=
  by
    classical
    exact if h : ∃ α : VertexChain V ℚ (d + 1), IsOptimalQDecomp κ α then
      l1Norm (Classical.choose h)
    else 0

/-- The real simplicial decomposition volume `V_ℝ(κ)` defined via `sInf` of $\ell^1$-norms. -/
noncomputable def volR {d : ℕ} (κ : VertexChain V ℝ d) : ℝ :=
  sInf { r : ℝ | ∃ α : VertexChain V ℝ (d + 1), IsDecomp ℝ κ α ∧ l1Norm α = r }

theorem volR_def {d : ℕ} (κ : VertexChain V ℝ d) :
    volR κ = sInf { r : ℝ | ∃ α : VertexChain V ℝ (d + 1), IsDecomp ℝ κ α ∧ l1Norm α = r } := rfl

theorem volZ_eq_of_isOptimal {d : ℕ} {κ : VertexChain V ℤ d} {α : VertexChain V ℤ (d + 1)}
    (hα : IsDecomp ℤ κ α)
    (hmin : ∀ β : VertexChain V ℤ (d + 1), IsDecomp ℤ κ β → l1Norm α ≤ l1Norm β) :
    (volZ κ : ℤ) = l1Norm α := by
  have hnonneg : 0 ≤ l1Norm α := l1Norm_nonneg α
  lift l1Norm α to ℕ using hnonneg with m hm
  have hmem :
      m ∈ { k : ℕ | ∃ β : VertexChain V ℤ (d + 1), IsDecomp ℤ κ β ∧ l1Norm β = (k : ℤ) } :=
    ⟨α, hα, hm.symm⟩
  have hle : volZ κ ≤ m := Nat.sInf_le hmem
  have hge : m ≤ volZ κ := by
    refine le_csInf ⟨m, hmem⟩ ?_
    rintro k ⟨β, hβ, hk⟩
    have := hmin β hβ
    omega
  omega

theorem exists_isDecomp_volZ {d : ℕ} {κ : VertexChain V ℤ d}
    (hfeas : ∃ α : VertexChain V ℤ (d + 1), IsDecomp ℤ κ α) :
    ∃ α : VertexChain V ℤ (d + 1), IsDecomp ℤ κ α ∧ l1Norm α = (volZ κ : ℤ) := by
  obtain ⟨α₀, hα₀⟩ := hfeas
  obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le (l1Norm_nonneg α₀)
  have hne :
      { m : ℕ | ∃ α : VertexChain V ℤ (d + 1), IsDecomp ℤ κ α ∧ l1Norm α = (m : ℤ) }.Nonempty :=
    ⟨m₀, α₀, hα₀, hm₀⟩
  exact Nat.sInf_mem hne

theorem volZ_le_of_isDecomp {d : ℕ} {κ : VertexChain V ℤ d} {α : VertexChain V ℤ (d + 1)}
    (hα : IsDecomp ℤ κ α) :
    (volZ κ : ℤ) ≤ l1Norm α := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (l1Norm_nonneg α)
  have hle : volZ κ ≤ m := Nat.sInf_le ⟨α, hα, hm⟩
  omega

theorem le_volZ_of_forall_isDecomp {d : ℕ} {κ : VertexChain V ℤ d} {m : ℕ}
    (hfeas : ∃ α : VertexChain V ℤ (d + 1), IsDecomp ℤ κ α)
    (hbound : ∀ α : VertexChain V ℤ (d + 1), IsDecomp ℤ κ α → (m : ℤ) ≤ l1Norm α) :
    m ≤ volZ κ := by
  obtain ⟨α, hα, heq⟩ := exists_isDecomp_volZ hfeas
  have := hbound α hα
  omega

theorem volQ_eq_of_isOptimal {d : ℕ} {κ : VertexChain V ℚ d} {α : VertexChain V ℚ (d + 1)}
    (hopt : IsOptimalQDecomp κ α) :
    volQ κ = l1Norm α := by
  classical
  have hex : ∃ β : VertexChain V ℚ (d + 1), IsOptimalQDecomp κ β := ⟨α, hopt⟩
  unfold volQ
  split_ifs
  have hspec := Classical.choose_spec hex
  exact le_antisymm (hspec.2 α hopt.1) (hopt.2 _ hspec.1)

theorem volQ_le_of_isOptimal_exists {d : ℕ} {κ : VertexChain V ℚ d}
    (hex : ∃ β : VertexChain V ℚ (d + 1), IsOptimalQDecomp κ β)
    {α : VertexChain V ℚ (d + 1)} (hα : IsDecomp ℚ κ α) :
    volQ κ ≤ l1Norm α := by
  obtain ⟨β, hβ⟩ := hex
  rw [volQ_eq_of_isOptimal hβ]
  exact hβ.2 α hα

theorem le_volQ_of_forall_isDecomp {d : ℕ} {κ : VertexChain V ℚ d} {q : ℚ}
    (hex : ∃ β : VertexChain V ℚ (d + 1), IsOptimalQDecomp κ β)
    (hbound : ∀ α : VertexChain V ℚ (d + 1), IsDecomp ℚ κ α → q ≤ l1Norm α) :
    q ≤ volQ κ := by
  obtain ⟨β, hβ⟩ := hex
  rw [volQ_eq_of_isOptimal hβ]
  exact hbound β hβ.1

end Volume

/-! ### Cone operator `w ∧ α` and chain homotopy identity -/

section Cone

variable {V : Type*} [LinearOrder V]

/-- Coning a single `n`-cell `c` with vertex `w`: returns `0` if `w ∈ c`, and otherwise
`(-1)^k • single (c ∪ {w}) 1` where `k` is the number of vertices of `c` strictly less than `w`. -/
noncomputable def coneCell (R : Type*) [Ring R] (w : V) {n : ℕ} (c : SimplexCell V n) :
    VertexChain V R (n + 1) := by
  classical
  exact if hw : w ∈ c.1.1 then 0 else
    let k := (c.1.1.filter (· < w)).card
    let cw : SimplexCell V (n + 1) :=
      ⟨⟨insert w c.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (Finset.insert_nonempty w c.1.1)⟩, by
        rw [Finset.card_insert_of_notMem hw, c.2]⟩
    (-1 : R) ^ k • single cw 1

theorem coneCell_of_mem (R : Type*) [Ring R] (w : V) {n : ℕ} (c : SimplexCell V n)
    (hw : w ∈ c.1.1) :
    coneCell R w c = 0 := by
  classical
  unfold coneCell
  split_ifs
  rfl

theorem coneCell_of_notMem (R : Type*) [Ring R] (w : V) {n : ℕ} (c : SimplexCell V n)
    (hw : w ∉ c.1.1) :
    coneCell R w c =
      (-1 : R) ^ (c.1.1.filter (· < w)).card •
        single ⟨⟨insert w c.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
          (Finset.insert_nonempty w c.1.1)⟩, by
          rw [Finset.card_insert_of_notMem hw, c.2]⟩ 1 := by
  classical
  unfold coneCell
  split_ifs
  rfl

/-- Linear extension of `coneCell` to `n`-chains. -/
noncomputable def coneChain (R : Type*) [Ring R] (w : V) (n : ℕ) :
    VertexChain V R n →ₗ[R] VertexChain V R (n + 1) :=
  Finsupp.linearCombination R (coneCell R w)

@[simp]
theorem coneChain_single (R : Type*) [Ring R] (w : V) {n : ℕ} (c : SimplexCell V n) (a : R) :
    coneChain R w n (single c a) = a • coneCell R w c := by
  rw [coneChain, Finsupp.linearCombination_single]

private lemma card_filter_lt_erase_of_lt {s : Finset V} {w x : V} (hxw : x < w) (hx : x ∈ s) :
    ((s.erase x).filter (· < w)).card + 1 = (s.filter (· < w)).card := by
  have hfilt : (s.erase x).filter (· < w) = (s.filter (· < w)).erase x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hx, hxw⟩)]

private lemma card_filter_lt_erase_of_gt {s : Finset V} {w x : V} (hwx : w < x) :
    ((s.erase x).filter (· < w)).card = (s.filter (· < w)).card := by
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hys⟩, hyw⟩ ↦ ⟨hys, hyw⟩,
    fun ⟨hys, hyw⟩ ↦ ⟨⟨ne_of_lt (lt_trans hyw hwx), hys⟩, hyw⟩⟩

private lemma insert_erase_eq_of_mem {s : Finset V} {w x : V} (_hx : x ∈ s) (hxw : x ≠ w) :
    insert w (s.erase x) = (insert w s).erase x := by
  ext y
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨hyx, hys⟩)
    · exact ⟨hxw.symm, Or.inl rfl⟩
    · exact ⟨hyx, Or.inr hys⟩
  · rintro ⟨hyx, rfl | hys⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hyx, hys⟩

/-- On any `(n + 1)`-cell `c`, `∂(w ∧ c) + w ∧ (∂c) = [c]`. -/
theorem boundary_coneCell_add_coneChain_boundary (R : Type*) [Ring R] (w : V) {n : ℕ}
    (c : SimplexCell V (n + 1)) :
    simplexBoundary V R (n + 1) (coneCell R w c) +
      coneChain R w n (simplexBoundary V R n (single c 1)) = single c 1 := by
  classical
  by_cases hw : w ∈ c.1.1
  · rw [coneCell_of_mem R w c hw, map_zero, zero_add, simplexBoundary_single, map_sum]
    have hw_img : w ∈ Finset.univ.image c.vertexEmbedding := by
      rw [c.image_vertexEmbedding]; exact hw
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hw_img
    rw [Finset.sum_eq_single k]
    · have hw_not_face : w ∉ (c.face k).1.1 := by
        rw [c.face_val, ← hk]; exact Finset.notMem_erase _ _
      have hsingle_k : (-1 : R) ^ (k : ℕ) • single (c.face k) (1 : R) =
          single (c.face k) ((-1 : R) ^ (k : ℕ)) := by simp
      rw [hsingle_k, coneChain_single, coneCell_of_notMem R w (c.face k) hw_not_face,
        smul_smul, ← pow_add]
      have hins :
          (⟨⟨insert w (c.face k).1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
            (Finset.insert_nonempty w _)⟩, by
            rw [Finset.card_insert_of_notMem hw_not_face, (c.face k).2]⟩ :
            SimplexCell V (n + 1)) = c := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        simp only [c.face_val, ← hk]
        exact Finset.insert_erase (c.vertexEmbedding_mem k)
      have hcard_lt : ((c.face k).1.1.filter (· < w)).card = (k : ℕ) := by
        have hset : (c.face k).1.1.filter (· < w) =
            (Finset.Iio k).image c.vertexEmbedding := by
          ext y
          simp only [c.face_val, Finset.mem_filter, Finset.mem_erase, Finset.mem_image,
            Finset.mem_Iio]
          constructor
          · rintro ⟨⟨_, hyc⟩, hylt⟩
            rw [← c.image_vertexEmbedding, Finset.mem_image] at hyc
            obtain ⟨j, -, rfl⟩ := hyc
            exact ⟨j, c.strictMono_vertexEmbedding.lt_iff_lt.mp (hk ▸ hylt), rfl⟩
          · rintro ⟨j, hjk, rfl⟩
            refine ⟨⟨?_, c.vertexEmbedding_mem j⟩, ?_⟩
            · exact c.strictMono_vertexEmbedding.injective.ne (ne_of_lt hjk)
            · rw [← hk]
              exact c.strictMono_vertexEmbedding hjk
        rw [hset, Finset.card_image_of_injective _ c.vertexEmbedding.injective, Fin.card_Iio]
      rw [hins, hcard_lt, ← two_mul]
      have heven : (-1 : R) ^ (2 * (k : ℕ)) = 1 := by
        rw [pow_mul]; norm_num
      rw [heven, one_smul]
    · intro j _ hjk
      have hw_face : w ∈ (c.face j).1.1 := by
        rw [c.face_val]
        refine Finset.mem_erase.mpr ⟨?_, hw⟩
        intro h
        exact hjk (c.vertexEmbedding.injective (h.symm.trans hk.symm))
      have hsingle_j : (-1 : R) ^ (j : ℕ) • single (c.face j) (1 : R) =
          single (c.face j) ((-1 : R) ^ (j : ℕ)) := by simp
      rw [hsingle_j, coneChain_single, coneCell_of_mem R w (c.face j) hw_face, smul_zero]
    · intro hk_univ
      exact absurd (Finset.mem_univ k) hk_univ
  · let k := (c.1.1.filter (· < w)).card
    let cw : SimplexCell V (n + 1 + 1) :=
      ⟨⟨insert w c.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (Finset.insert_nonempty w c.1.1)⟩, by
        rw [Finset.card_insert_of_notMem hw, c.2]⟩
    have hcone_c : coneCell R w c = (-1 : R) ^ k • single cw 1 :=
      coneCell_of_notMem R w c hw
    simp only [hcone_c, map_smul, simplexBoundary_single, map_sum]
    have hk_le : k ≤ n + 2 := by
      have hsub : c.1.1.filter (· < w) ⊆ c.1.1 := Finset.filter_subset _ _
      have hle : (c.1.1.filter (· < w)).card ≤ c.1.1.card := Finset.card_le_card hsub
      have hc2 : c.1.1.card = n + 1 + 1 := c.2
      dsimp [k]
      omega
    let kFin : Fin (n + 3) := ⟨k, by omega⟩
    have hcw_k : cw.vertexEmbedding kFin = w := by
      have hmem_cw : w ∈ cw.1.1 := Finset.mem_insert_self w c.1.1
      rw [← cw.image_vertexEmbedding, Finset.mem_image] at hmem_cw
      obtain ⟨j, -, hj⟩ := hmem_cw
      have hjk : j = kFin := by
        ext
        have hfilt : cw.1.1.filter (· < w) =
            (Finset.Iio j).image cw.vertexEmbedding := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
          constructor
          · rintro ⟨hycw, hylt⟩
            rw [← cw.image_vertexEmbedding, Finset.mem_image] at hycw
            obtain ⟨m, -, rfl⟩ := hycw
            exact ⟨m, cw.strictMono_vertexEmbedding.lt_iff_lt.mp (hj ▸ hylt), rfl⟩
          · rintro ⟨m, hmj, rfl⟩
            exact ⟨cw.vertexEmbedding_mem m, hj ▸ cw.strictMono_vertexEmbedding hmj⟩
        have hcard1 : (cw.1.1.filter (· < w)).card = (j : ℕ) := by
          rw [hfilt, Finset.card_image_of_injective _ cw.vertexEmbedding.injective, Fin.card_Iio]
        have hcard2 : cw.1.1.filter (· < w) = c.1.1.filter (· < w) := by
          ext y
          simp only [cw, Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (ne_of_lt h2), h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
        rw [hcard2] at hcard1
        exact hcard1.symm
      exact hjk ▸ hj
    have hcw_succAbove : ∀ i : Fin (n + 2),
        cw.vertexEmbedding (kFin.succAbove i) = c.vertexEmbedding i := by
      intro i
      let emb : Fin (n + 1 + 1) ↪o V :=
        OrderEmbedding.ofStrictMono (fun j ↦ cw.vertexEmbedding (kFin.succAbove j))
          (cw.strictMono_vertexEmbedding.comp (Fin.strictMono_succAbove kFin))
      have hf_mem : ∀ j : Fin (n + 1 + 1), emb j ∈ c.1.1 := by
        intro j
        have hmem := cw.vertexEmbedding_mem (kFin.succAbove j)
        have hne : cw.vertexEmbedding (kFin.succAbove j) ≠ w := by
          rw [← hcw_k]
          exact cw.vertexEmbedding.injective.ne (Fin.succAbove_ne kFin j)
        exact (Finset.mem_insert.mp hmem).resolve_left hne
      have huniq1 : emb = c.1.1.orderEmbOfFin c.2 :=
        Finset.orderEmbOfFin_unique' c.2 hf_mem
      have huniq2 : OrderEmbedding.ofStrictMono c.vertexEmbedding c.strictMono_vertexEmbedding =
          c.1.1.orderEmbOfFin c.2 :=
        Finset.orderEmbOfFin_unique' c.2 (fun j ↦ c.vertexEmbedding_mem j)
      exact congrFun (congrArg DFunLike.coe (huniq1.trans huniq2.symm)) i
    rw [Fin.sum_univ_succAbove _ kFin, smul_add, add_assoc]
    have hfirst :
        (-1 : R) ^ k • ((-1 : R) ^ (kFin : ℕ) • single (cw.face kFin) (1 : R)) = single c 1 := by
      have hface_k : cw.face kFin = c := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        simp only [cw.face_val, hcw_k, cw, Finset.erase_insert hw]
      rw [hface_k, smul_smul, ← pow_add]
      have hpow : (-1 : R) ^ (k + (kFin : ℕ)) = 1 := by
        have : k + (kFin : ℕ) = 2 * k := by dsimp [kFin]; omega
        rw [this, pow_mul]; norm_num
      rw [hpow, one_smul]
    have hrest :
        (-1 : R) ^ k • ∑ i : Fin (n + 2),
            (-1 : R) ^ (kFin.succAbove i : ℕ) • single (cw.face (kFin.succAbove i)) (1 : R) +
          ∑ i : Fin (n + 2),
            (-1 : R) ^ (i : ℕ) • coneChain R w n (single (c.face i) (1 : R)) = 0 := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hw_face_i : w ∉ (c.face i).1.1 := by
        rw [c.face_val]
        exact fun hmem ↦ hw (Finset.erase_subset _ _ hmem)
      have hcell_eq : cw.face (kFin.succAbove i) =
          ⟨⟨insert w (c.face i).1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
            (Finset.insert_nonempty w _)⟩, by
            rw [Finset.card_insert_of_notMem hw_face_i, (c.face i).2]⟩ := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        simp only [cw.face_val, hcw_succAbove i, c.face_val]
        refine (insert_erase_eq_of_mem (c.vertexEmbedding_mem i) ?_).symm
        intro h
        have hmem_c := c.vertexEmbedding_mem i
        rw [h] at hmem_c
        exact hw hmem_c
      rw [coneChain_single, coneCell_of_notMem R w (c.face i) hw_face_i,
        ← hcell_eq, smul_smul, one_smul, smul_smul, ← pow_add, ← pow_add, ← add_smul]
      suffices hcoeff0 :
          (-1 : R) ^ (k + (kFin.succAbove i : ℕ)) +
            (-1 : R) ^ ((i : ℕ) + ((c.face i).1.1.filter (· < w)).card) = 0 by
        rw [hcoeff0, zero_smul]
      by_cases hik : (i : ℕ) < k
      · have hsucc_fin : kFin.succAbove i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt kFin i (Fin.lt_def.mpr hik)
        have hsucc : (kFin.succAbove i : ℕ) = i := by simp [hsucc_fin]
        have hlt_w : c.vertexEmbedding i < w := by
          rw [← hcw_k, ← hcw_succAbove i]
          exact cw.strictMono_vertexEmbedding (hsucc_fin ▸ Fin.lt_def.mpr hik)
        have hcard_face : ((c.face i).1.1.filter (· < w)).card + 1 = k := by
          rw [c.face_val]
          exact card_filter_lt_erase_of_lt hlt_w (c.vertexEmbedding_mem i)
        have hexp : k + (kFin.succAbove i : ℕ) =
            (i : ℕ) + ((c.face i).1.1.filter (· < w)).card + 1 := by omega
        rw [hexp, pow_succ, mul_neg_one, neg_add_cancel]
      · have hki : k ≤ (i : ℕ) := Nat.not_lt.mp hik
        have hsucc_fin : kFin.succAbove i = i.succ :=
          Fin.succAbove_of_le_castSucc kFin i (Fin.le_def.mpr hki)
        have hsucc : (kFin.succAbove i : ℕ) = (i : ℕ) + 1 := by simp [hsucc_fin]
        have hw_lt : w < c.vertexEmbedding i := by
          rw [← hcw_k, ← hcw_succAbove i]
          exact cw.strictMono_vertexEmbedding
            (hsucc_fin ▸ Fin.lt_def.mpr (Nat.lt_succ_of_le hki))
        have hcard_face : ((c.face i).1.1.filter (· < w)).card = k := by
          rw [c.face_val]
          exact card_filter_lt_erase_of_gt hw_lt
        have hexp : k + (kFin.succAbove i : ℕ) =
            (i : ℕ) + ((c.face i).1.1.filter (· < w)).card + 1 := by omega
        rw [hexp, pow_succ, mul_neg_one, neg_add_cancel]
    rw [hfirst, hrest, add_zero]

/-- Chain homotopy identity for the cone operator `w ∧ (-)` on `(n + 1)`-chains:
`∂(w ∧ α) + w ∧ (∂α) = α`. -/
theorem boundary_coneChain_add_coneChain_boundary (R : Type*) [Ring R] (w : V) (n : ℕ)
    (α : VertexChain V R (n + 1)) :
    simplexBoundary V R (n + 1) (coneChain R w (n + 1) α) +
      coneChain R w n (simplexBoundary V R n α) = α := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    calc
      simplexBoundary V R (n + 1) (coneChain R w (n + 1) x) +
          simplexBoundary V R (n + 1) (coneChain R w (n + 1) y) +
          (coneChain R w n (simplexBoundary V R n x) +
            coneChain R w n (simplexBoundary V R n y))
        = (simplexBoundary V R (n + 1) (coneChain R w (n + 1) x) +
            coneChain R w n (simplexBoundary V R n x)) +
          (simplexBoundary V R (n + 1) (coneChain R w (n + 1) y) +
            coneChain R w n (simplexBoundary V R n y)) := add_add_add_comm _ _ _ _
      _ = x + y := by rw [hx, hy]
  | single c a =>
    have hcell := boundary_coneCell_add_coneChain_boundary R w c
    have hsingle : single c a = a • single c (1 : R) := by simp
    rw [hsingle, map_smul, map_smul, map_smul, map_smul, coneChain_single, one_smul,
      ← smul_add, hcell]

/-- Every boundaryless `(d + 1)`-chain (`d ≥ 0`) on a nonempty vertex type `V` admits an explicit
decomposition `∂(w ∧ κ) = κ` over any ring `R`. -/
theorem exists_isDecomp_of_boundary_eq_zero [Nonempty V] (R : Type*) [Ring R] {d : ℕ}
    {κ : VertexChain V R (d + 1)} (hκ : simplexBoundary V R d κ = 0) :
    ∃ α : VertexChain V R (d + 2), IsDecomp R κ α := by
  obtain ⟨w⟩ := ‹Nonempty V›
  refine ⟨coneChain R w (d + 1) κ, ?_⟩
  have h := boundary_coneChain_add_coneChain_boundary R w d κ
  rw [hκ, map_zero, add_zero] at h
  exact h

/-- Every boundaryless `(d + 1)`-chain (`d ≥ 0`) admits an explicit decomposition over any
ring `R`. -/
theorem exists_isDecomp_of_boundary_eq_zero' (R : Type*) [Ring R] {d : ℕ}
    {κ : VertexChain V R (d + 1)} (hκ : simplexBoundary V R d κ = 0) :
    ∃ α : VertexChain V R (d + 2), IsDecomp R κ α := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hκ0 : κ = 0 := by
      ext c
      exact False.elim (hV.false (c.vertexEmbedding 0))
    exact ⟨0, by simp [IsDecomp, hκ0]⟩
  · exact exists_isDecomp_of_boundary_eq_zero R hκ

/-- Every admissible `(d + 1)`-complex (`d ≥ 0`) admits an integral decomposition. -/
theorem AdmissibleComplex.exists_isDecomp_Z {d : ℕ}
    (K : AdmissibleComplex V (d + 1)) :
    ∃ α : VertexChain V ℤ (d + 2), IsDecomp ℤ K.chain α :=
  exists_isDecomp_of_boundary_eq_zero' ℤ K.simplexBoundary_chain

/-- Every admissible `d`-complex (`d : ℕ`) admits an integral decomposition. -/
theorem AdmissibleComplex.exists_isDecomp_Z_all {d : ℕ}
    (K : AdmissibleComplex V d) :
    ∃ α : VertexChain V ℤ (d + 1), IsDecomp ℤ K.chain α := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp K.one_le_dim)
  exact K.exists_isDecomp_Z

end Cone

/-! ### Explicit sorted-vertex cells in dimensions `0`, `1`, `2`, `3` -/

section ExplicitCells

variable {V : Type*}

/-- Construct the `0`-cell `{a}` on `V`. -/
def mkCell0 (a : V) : SimplexCell V 0 :=
  ⟨⟨{a}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.singleton_nonempty a)⟩,
    Finset.card_singleton a⟩

@[simp]
theorem mkCell0_val (a : V) : (mkCell0 a).1.1 = ({a} : Finset V) := rfl

@[simp]
theorem mkCell0_eq_iff {a₁ a₂ : V} : mkCell0 a₁ = mkCell0 a₂ ↔ a₁ = a₂ := by
  constructor
  · intro h
    have hset : ({a₁} : Finset V) = {a₂} := congrArg (fun x ↦ x.1.1) h
    exact Finset.singleton_injective hset
  · rintro rfl; rfl

variable [LinearOrder V]

private lemma vertexEmbedding_eq_of_strictMono {n : ℕ} (c : SimplexCell V n)
    {g : Fin (n + 1) → V} (hg : StrictMono g) (hmem : ∀ i, g i ∈ c.1.1) (i : Fin (n + 1)) :
    c.vertexEmbedding i = g i := by
  have h1 : OrderEmbedding.ofStrictMono c.vertexEmbedding c.strictMono_vertexEmbedding =
      c.1.1.orderEmbOfFin c.2 :=
    Finset.orderEmbOfFin_unique' c.2 (fun k ↦ c.vertexEmbedding_mem k)
  have h2 : OrderEmbedding.ofStrictMono g hg = c.1.1.orderEmbOfFin c.2 :=
    Finset.orderEmbOfFin_unique' c.2 hmem
  exact DFunLike.congr_fun (h1.trans h2.symm) i

/-- Construct the `1`-cell `{a, b}` from `a < b`. -/
def mkCell1 {a b : V} (hab : a < b) : SimplexCell V 1 :=
  ⟨⟨{a, b}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty a {b})⟩,
    Finset.card_pair hab.ne⟩

@[simp]
theorem mkCell1_val {a b : V} (hab : a < b) : (mkCell1 hab).1.1 = ({a, b} : Finset V) := rfl

/-- Cardinality of a strictly ordered triple `{a, b, c}`. -/
theorem card_triple_of_lt {a b c : V} (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset V).card = 3 := by
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab.ne, (hab.trans hbc).ne]
  rw [Finset.card_insert_of_notMem ha, Finset.card_pair hbc.ne]

/-- Construct the `2`-cell `{a, b, c}` from `a < b` and `b < c`. -/
def mkCell2 {a b c : V} (hab : a < b) (hbc : b < c) : SimplexCell V 2 :=
  ⟨⟨{a, b, c}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.insert_nonempty a {b, c})⟩, card_triple_of_lt hab hbc⟩

@[simp]
theorem mkCell2_val {a b c : V} (hab : a < b) (hbc : b < c) :
    (mkCell2 hab hbc).1.1 = ({a, b, c} : Finset V) := rfl

/-- Cardinality of a strictly ordered quadruple `{a, b, c, d}`. -/
theorem card_quad_of_lt {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset V).card = 4 := by
  have ha : a ∉ ({b, c, d} : Finset V) := by
    simp [hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne]
  rw [Finset.card_insert_of_notMem ha, card_triple_of_lt hbc hcd]

/-- Construct the `3`-cell `{a, b, c, d}` from `a < b`, `b < c`, and `c < d`. -/
def mkCell3 {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) : SimplexCell V 3 :=
  ⟨⟨{a, b, c, d}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.insert_nonempty a {b, c, d})⟩, card_quad_of_lt hab hbc hcd⟩

@[simp]
theorem mkCell3_val {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (mkCell3 hab hbc hcd).1.1 = ({a, b, c, d} : Finset V) := rfl

private lemma mkCell1_vertexEmbedding {a b : V} (hab : a < b) :
    (mkCell1 hab).vertexEmbedding 0 = a ∧ (mkCell1 hab).vertexEmbedding 1 = b := by
  let g : Fin 2 → V := ![a, b]
  have hg : StrictMono g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hab
  have hm : ∀ i, g i ∈ (mkCell1 hab).1.1 := fun i ↦ by fin_cases i <;> simp [g]
  exact ⟨vertexEmbedding_eq_of_strictMono _ hg hm 0,
    vertexEmbedding_eq_of_strictMono _ hg hm 1⟩

@[simp]
theorem mkCell1_face_zero {a b : V} (hab : a < b) :
    (mkCell1 hab).face 0 = mkCell0 b := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val, (mkCell1_vertexEmbedding hab).1,
    mkCell1_val, mkCell0_val]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hxa, h⟩ ↦ h.resolve_left hxa, fun hxb ↦ ⟨hxb ▸ hab.ne', Or.inr hxb⟩⟩

@[simp]
theorem mkCell1_face_one {a b : V} (hab : a < b) :
    (mkCell1 hab).face 1 = mkCell0 a := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val, (mkCell1_vertexEmbedding hab).2,
    mkCell1_val, mkCell0_val]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hxb, h⟩ ↦ h.resolve_right hxb, fun hxa ↦ ⟨hxa ▸ hab.ne, Or.inl hxa⟩⟩

private lemma mkCell2_vertexEmbedding {a b c : V} (hab : a < b) (hbc : b < c) :
    (mkCell2 hab hbc).vertexEmbedding 0 = a ∧
      (mkCell2 hab hbc).vertexEmbedding 1 = b ∧
      (mkCell2 hab hbc).vertexEmbedding 2 = c := by
  let g : Fin 3 → V := ![a, b, c]
  have hg : StrictMono g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact hab | exact hbc | exact hab.trans hbc
  have hm : ∀ i, g i ∈ (mkCell2 hab hbc).1.1 := fun i ↦ by fin_cases i <;> simp [g]
  exact ⟨vertexEmbedding_eq_of_strictMono _ hg hm 0,
    vertexEmbedding_eq_of_strictMono _ hg hm 1,
    vertexEmbedding_eq_of_strictMono _ hg hm 2⟩

@[simp]
theorem mkCell2_face_zero {a b c : V} (hab : a < b) (hbc : b < c) :
    (mkCell2 hab hbc).face 0 = mkCell1 hbc := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val, (mkCell2_vertexEmbedding hab hbc).1,
    mkCell2_val, mkCell1_val]
  have hab' := hab.ne'
  have hac' := (hab.trans hbc).ne'
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxa, rfl | rfl | rfl⟩
    · exact absurd rfl hxa
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hab', Or.inr (Or.inl rfl)⟩
    · exact ⟨hac', Or.inr (Or.inr rfl)⟩

@[simp]
theorem mkCell2_face_one {a b c : V} (hab : a < b) (hbc : b < c) :
    (mkCell2 hab hbc).face 1 = mkCell1 (hab.trans hbc) := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val, (mkCell2_vertexEmbedding hab hbc).2.1,
    mkCell2_val, mkCell1_val]
  have hab_ne := hab.ne
  have hbc_ne := hbc.ne'
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxb, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact absurd rfl hxb
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hab_ne, Or.inl rfl⟩
    · exact ⟨hbc_ne, Or.inr (Or.inr rfl)⟩

@[simp]
theorem mkCell2_face_two {a b c : V} (hab : a < b) (hbc : b < c) :
    (mkCell2 hab hbc).face 2 = mkCell1 hab := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val, (mkCell2_vertexEmbedding hab hbc).2.2,
    mkCell2_val, mkCell1_val]
  have hac_ne := (hab.trans hbc).ne
  have hbc_ne := hbc.ne
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxc, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hxc
  · rintro (rfl | rfl)
    · exact ⟨hac_ne, Or.inl rfl⟩
    · exact ⟨hbc_ne, Or.inr (Or.inl rfl)⟩

private lemma mkCell3_vertexEmbedding {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (mkCell3 hab hbc hcd).vertexEmbedding 0 = a ∧
      (mkCell3 hab hbc hcd).vertexEmbedding 1 = b ∧
      (mkCell3 hab hbc hcd).vertexEmbedding 2 = c ∧
      (mkCell3 hab hbc hcd).vertexEmbedding 3 = d := by
  let g : Fin 4 → V := ![a, b, c, d]
  have hg : StrictMono g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact hab
      | exact hbc
      | exact hcd
      | exact hab.trans hbc
      | exact hbc.trans hcd
      | exact (hab.trans hbc).trans hcd
  have hm : ∀ i, g i ∈ (mkCell3 hab hbc hcd).1.1 := fun i ↦ by fin_cases i <;> simp [g]
  exact ⟨vertexEmbedding_eq_of_strictMono _ hg hm 0,
    vertexEmbedding_eq_of_strictMono _ hg hm 1,
    vertexEmbedding_eq_of_strictMono _ hg hm 2,
    vertexEmbedding_eq_of_strictMono _ hg hm 3⟩

@[simp]
theorem mkCell3_face_zero {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (mkCell3 hab hbc hcd).face 0 = mkCell2 hbc hcd := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    (mkCell3_vertexEmbedding hab hbc hcd).1, mkCell3_val, mkCell2_val]
  have hba := hab.ne'
  have hca := (hab.trans hbc).ne'
  have hda := ((hab.trans hbc).trans hcd).ne'
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxa, rfl | rfl | rfl | rfl⟩
    · exact absurd rfl hxa
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨hba, Or.inr (Or.inl rfl)⟩
    · exact ⟨hca, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨hda, Or.inr (Or.inr (Or.inr rfl))⟩

@[simp]
theorem mkCell3_face_one {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (mkCell3 hab hbc hcd).face 1 = mkCell2 (hab.trans hbc) hcd := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    (mkCell3_vertexEmbedding hab hbc hcd).2.1, mkCell3_val, mkCell2_val]
  have hab_ne := hab.ne
  have hcb := hbc.ne'
  have hdb := (hbc.trans hcd).ne'
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxb, rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact absurd rfl hxb
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨hab_ne, Or.inl rfl⟩
    · exact ⟨hcb, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨hdb, Or.inr (Or.inr (Or.inr rfl))⟩

@[simp]
theorem mkCell3_face_two {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (mkCell3 hab hbc hcd).face 2 = mkCell2 hab (hbc.trans hcd) := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    (mkCell3_vertexEmbedding hab hbc hcd).2.2.1, mkCell3_val, mkCell2_val]
  have hac := (hab.trans hbc).ne
  have hbc_ne := hbc.ne
  have hdc := hcd.ne'
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxc, rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl hxc
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨hac, Or.inl rfl⟩
    · exact ⟨hbc_ne, Or.inr (Or.inl rfl)⟩
    · exact ⟨hdc, Or.inr (Or.inr (Or.inr rfl))⟩

@[simp]
theorem mkCell3_face_three {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (mkCell3 hab hbc hcd).face 3 = mkCell2 hab hbc := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    (mkCell3_vertexEmbedding hab hbc hcd).2.2.2, mkCell3_val, mkCell2_val]
  have had := ((hab.trans hbc).trans hcd).ne
  have hbd := (hbc.trans hcd).ne
  have hcd_ne := hcd.ne
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxd, rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd rfl hxd
  · rintro (rfl | rfl | rfl)
    · exact ⟨had, Or.inl rfl⟩
    · exact ⟨hbd, Or.inr (Or.inl rfl)⟩
    · exact ⟨hcd_ne, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Boundary formula for `mkCell1`: `∂({a, b}, r) = [b]·r - [a]·r`. -/
theorem simplexBoundary_mkCell1_single (R : Type*) [Ring R] {a b : V} (hab : a < b) (r : R) :
    simplexBoundary V R 0 (single (mkCell1 hab) r) =
      single (mkCell0 b) r - single (mkCell0 a) r := by
  rw [simplexBoundary_single, Fin.sum_univ_two, mkCell1_face_zero, mkCell1_face_one]
  simp [sub_eq_add_neg]

/-- Boundary formula for `mkCell2`: `∂({a, b, c}, r) = {b, c}·r - {a, c}·r + {a, b}·r`. -/
theorem simplexBoundary_mkCell2_single (R : Type*) [Ring R] {a b c : V}
    (hab : a < b) (hbc : b < c) (r : R) :
    simplexBoundary V R 1 (single (mkCell2 hab hbc) r) =
      single (mkCell1 hbc) r - single (mkCell1 (hab.trans hbc)) r + single (mkCell1 hab) r := by
  rw [simplexBoundary_single, Fin.sum_univ_three, mkCell2_face_zero, mkCell2_face_one,
    mkCell2_face_two]
  simp [sub_eq_add_neg, add_assoc]

/-- Boundary formula for `mkCell3`:
`∂({a, b, c, d}, r) = {b, c, d}·r - {a, c, d}·r + {a, b, d}·r - {a, b, c}·r`. -/
theorem simplexBoundary_mkCell3_single (R : Type*) [Ring R] {a b c d : V}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (r : R) :
    simplexBoundary V R 2 (single (mkCell3 hab hbc hcd) r) =
      single (mkCell2 hbc hcd) r - single (mkCell2 (hab.trans hbc) hcd) r +
        single (mkCell2 hab (hbc.trans hcd)) r - single (mkCell2 hab hbc) r := by
  rw [simplexBoundary_single, Fin.sum_univ_four, mkCell3_face_zero, mkCell3_face_one,
    mkCell3_face_two, mkCell3_face_three]
  have h2 : (-1 : R) ^ (2 : ℕ) = 1 := by norm_num
  have h3 : (-1 : R) ^ (3 : ℕ) = -1 := by norm_num
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Fin.val_two, h2, show ((3 : Fin 4) : ℕ) = 3 from rfl, h3]
  abel

/-- Every `1`-cell on `V` is of the form `mkCell1 hab` for unique `a < b`. -/
theorem exists_eq_mkCell1 (c : SimplexCell V 1) :
    ∃ (a b : V) (hab : a < b), c = mkCell1 hab := by
  refine ⟨c.vertexEmbedding 0, c.vertexEmbedding 1,
    c.strictMono_vertexEmbedding (by decide), ?_⟩
  apply AbstractSimplicialComplex.RealizationCell.ext
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [mkCell1_val, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact c.vertexEmbedding_mem _
  · rw [c.2, mkCell1_val, Finset.card_pair]
    exact (c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne

/-- Every `2`-cell on `V` is of the form `mkCell2 hab hbc` for unique `a < b < c`. -/
theorem exists_eq_mkCell2 (c : SimplexCell V 2) :
    ∃ (a b d : V) (hab : a < b) (hbd : b < d), c = mkCell2 hab hbd := by
  have h01 : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide)
  have h12 : c.vertexEmbedding 1 < c.vertexEmbedding 2 :=
    c.strictMono_vertexEmbedding (by decide)
  refine ⟨c.vertexEmbedding 0, c.vertexEmbedding 1, c.vertexEmbedding 2, h01, h12, ?_⟩
  apply AbstractSimplicialComplex.RealizationCell.ext
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [mkCell2_val, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact c.vertexEmbedding_mem _
  · rw [c.2, mkCell2_val, card_triple_of_lt h01 h12]

/-- Every `3`-cell on `V` is of the form `mkCell3 hab hbc hcd` for unique `a < b < c < d`. -/
theorem exists_eq_mkCell3 (c : SimplexCell V 3) :
    ∃ (a b d e : V) (hab : a < b) (hbd : b < d) (hde : d < e), c = mkCell3 hab hbd hde := by
  have h01 : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide)
  have h12 : c.vertexEmbedding 1 < c.vertexEmbedding 2 :=
    c.strictMono_vertexEmbedding (by decide)
  have h23 : c.vertexEmbedding 2 < c.vertexEmbedding 3 :=
    c.strictMono_vertexEmbedding (by decide)
  refine ⟨c.vertexEmbedding 0, c.vertexEmbedding 1, c.vertexEmbedding 2, c.vertexEmbedding 3,
    h01, h12, h23, ?_⟩
  apply AbstractSimplicialComplex.RealizationCell.ext
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [mkCell3_val, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact c.vertexEmbedding_mem _
  · rw [c.2, mkCell3_val, card_quad_of_lt h01 h12 h23]

@[simp]
theorem mkCell1_eq_iff {a₁ b₁ a₂ b₂ : V} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    mkCell1 h₁ = mkCell1 h₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    exact ⟨by simpa [(mkCell1_vertexEmbedding h₁).1, (mkCell1_vertexEmbedding h₂).1] using
        congrArg (fun c : SimplexCell V 1 ↦ c.vertexEmbedding 0) h,
      by simpa [(mkCell1_vertexEmbedding h₁).2, (mkCell1_vertexEmbedding h₂).2] using
        congrArg (fun c : SimplexCell V 1 ↦ c.vertexEmbedding 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp]
theorem mkCell2_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (h₁ : a₁ < b₁) (h₁' : b₁ < c₁) (h₂ : a₂ < b₂) (h₂' : b₂ < c₂) :
    mkCell2 h₁ h₁' = mkCell2 h₂ h₂' ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    exact ⟨by simpa [(mkCell2_vertexEmbedding h₁ h₁').1, (mkCell2_vertexEmbedding h₂ h₂').1] using
        congrArg (fun c : SimplexCell V 2 ↦ c.vertexEmbedding 0) h,
      by simpa [(mkCell2_vertexEmbedding h₁ h₁').2.1, (mkCell2_vertexEmbedding h₂ h₂').2.1] using
        congrArg (fun c : SimplexCell V 2 ↦ c.vertexEmbedding 1) h,
      by simpa [(mkCell2_vertexEmbedding h₁ h₁').2.2, (mkCell2_vertexEmbedding h₂ h₂').2.2] using
        congrArg (fun c : SimplexCell V 2 ↦ c.vertexEmbedding 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

@[simp]
theorem mkCell3_eq_iff {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : V}
    (h₁ : a₁ < b₁) (h₁' : b₁ < c₁) (h₁'' : c₁ < d₁)
    (h₂ : a₂ < b₂) (h₂' : b₂ < c₂) (h₂'' : c₂ < d₂) :
    mkCell3 h₁ h₁' h₁'' = mkCell3 h₂ h₂' h₂'' ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    exact ⟨by simpa [(mkCell3_vertexEmbedding h₁ h₁' h₁'').1,
          (mkCell3_vertexEmbedding h₂ h₂' h₂'').1] using
        congrArg (fun c : SimplexCell V 3 ↦ c.vertexEmbedding 0) h,
      by simpa [(mkCell3_vertexEmbedding h₁ h₁' h₁'').2.1,
          (mkCell3_vertexEmbedding h₂ h₂' h₂'').2.1] using
        congrArg (fun c : SimplexCell V 3 ↦ c.vertexEmbedding 1) h,
      by simpa [(mkCell3_vertexEmbedding h₁ h₁' h₁'').2.2.1,
          (mkCell3_vertexEmbedding h₂ h₂' h₂'').2.2.1] using
        congrArg (fun c : SimplexCell V 3 ↦ c.vertexEmbedding 2) h,
      by simpa [(mkCell3_vertexEmbedding h₁ h₁' h₁'').2.2.2,
          (mkCell3_vertexEmbedding h₂ h₂' h₂'').2.2.2] using
        congrArg (fun c : SimplexCell V 3 ↦ c.vertexEmbedding 3) h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

end ExplicitCells

end Papers.arxiv_2404_01279
