module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import Papers.arxiv_2412_20028.Bialgebra
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# $\mathbb{Z}$-Graded Algebras and Affinization of Anti-Leibniz Algebras

This module formalizes the $\mathbb{Z}$-graded algebraic foundations and the affinization theorem
for anti-Leibniz algebras from Section 4 of Bo Hou and Zhanpeng Cui,
*Quasi-triangular, triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter
equation* (`arXiv:2412.20028`), under standard Lean axioms:

- $\mathbb{Z}$-graded vector spaces with finite-dimensional homogeneous pieces (`ZGradedSpace`),
  degree-zero grading on finite-dimensional spaces (`degreeZeroGrading`), graded multiplication
  (`IsGradedMul`), $\mathbb{Z}$-graded commutative algebras (`ZGradedCommAlgebra`), and
  $\mathbb{Z}$-graded anti-Leibniz algebras (`IsZGradedAntiLeibnizAlgebra`,
  `ZGradedAntiLeibnizAlgebra`).
- Canonical $\mathbb{Z}$-grading on the Laurent polynomial algebra (`laurentGrading`,
  `laurentZGradedCommAlgebra`), together with a proof that `LaurentPolynomial k` is
  infinite-dimensional (`not_finiteDimensional_laurentPolynomial`).
- Affine tensor-product algebras $A \otimes_k C$ (`tensorMulBil`, `AffineAlg`, `affineTmul`,
  `affineMap`, `affineGrading`) and the affinization characterization for anti-Leibniz algebras
  (`affineZGradedAntiLeibnizAlgebra`, `isAntiLeibniz_affine_laurent_iff`,
  `isZGradedAntiLeibnizAlgebra_affine_laurent_iff`).

## Main declarations

- `ZGradedSpace`, `degreeZeroPiece`, `degreeZeroGrading`, `IsGradedMul`, `ZGradedCommAlgebra`,
  `IsZGradedAntiLeibnizAlgebra`, `ZGradedAntiLeibnizAlgebra`.
- `laurentPiece`, `laurentPieceEquiv`, `laurentGrading`, `laurentZGradedCommAlgebra`,
  `not_finiteDimensional_laurentPolynomial`.
- `tensorMulBil`, `AffineAlg`, `affineTmul`, `affineMap`, `affinePiece`, `affinePieceEquiv`,
  `affineGrading`, `not_finiteDimensional_affine_laurent`, `affineZGradedAntiLeibnizAlgebra`,
  `isAntiLeibniz_affine_laurent_iff`, `isZGradedAntiLeibnizAlgebra_affine_laurent_iff`.

## Source correspondence

- `\label{def:zgrad-alg}` (`antLeib.tex`, lines 2443–2453): `ZGradedSpace`, `IsGradedMul`,
  `ZGradedCommAlgebra`, `IsZGradedAntiLeibnizAlgebra`, `ZGradedAntiLeibnizAlgebra`,
  `laurentZGradedCommAlgebra`.
- `\label{lem:aff-anL}` (`antLeib.tex`, lines 2455–2473): `AffineAlg`, `affineGrading`,
  `affineZGradedAntiLeibnizAlgebra`, `isAntiLeibniz_affine_laurent_iff`,
  `isZGradedAntiLeibnizAlgebra_affine_laurent_iff`.
-/

@[expose] public section

open scoped TensorProduct DirectSum

namespace Papers.arxiv_2412_20028

/-! ### $\mathbb{Z}$-graded vector spaces, commutative algebras, and anti-Leibniz algebras -/

/-- A $\mathbb{Z}$-graded vector space over a field $k$ with finite-dimensional homogeneous pieces
$V_i$ ($i \in \mathbb{Z}$) and an explicit $k$-linear direct-sum decomposition
$V \simeq_k \bigoplus_{i \in \mathbb{Z}} V_i$. -/
structure ZGradedSpace (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  /-- Homogeneous subspace $V_i \subseteq V$ of degree $i \in \mathbb{Z}$. -/
  piece : ℤ → Submodule k V
  /-- Linear isomorphism $V \simeq_k \bigoplus_{i \in \mathbb{Z}} V_i$. -/
  decomp : V ≃ₗ[k] ⨁ i : ℤ, piece i
  /-- Compatibility of `decomp` with submodule inclusions. -/
  decomp_of_mem : ∀ (i : ℤ) (x : piece i), decomp x.1 = DirectSum.lof k ℤ (fun j ↦ piece j) i x
  /-- Finite-dimensionality of every homogeneous piece $V_i$. -/
  finite_piece : ∀ i : ℤ, FiniteDimensional k (piece i)

namespace ZGradedSpace

section Basic
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Automatic `FiniteDimensional` instance on every homogeneous piece `G.piece i`. -/
instance instFiniteDimensionalPiece (G : ZGradedSpace k V) (i : ℤ) :
    FiniteDimensional k (G.piece i) :=
  G.finite_piece i

/-- The inverse of `G.decomp` agrees with `DirectSum.coeLinearMap G.piece`. -/
theorem decomp_symm_eq_coeLinearMap (G : ZGradedSpace k V) :
    G.decomp.symm.toLinearMap = DirectSum.coeLinearMap G.piece := by
  refine DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
  exact G.decomp.injective (by simp [G.decomp_of_mem])

/-- Every `ZGradedSpace` satisfies `DirectSum.IsInternal G.piece`. -/
theorem isInternal (G : ZGradedSpace k V) : DirectSum.IsInternal G.piece := by
  have h : (DirectSum.coeLinearMap G.piece : (⨁ i : ℤ, G.piece i) → V) = G.decomp.symm :=
    congrArg DFunLike.coe G.decomp_symm_eq_coeLinearMap.symm
  change Function.Bijective (DirectSum.coeLinearMap G.piece : (⨁ i : ℤ, G.piece i) → V)
  rw [h]; exact G.decomp.symm.bijective

/-- Construct a `ZGradedSpace` from `DirectSum.IsInternal piece` and finite-dimensional pieces. -/
noncomputable def ofIsInternal (piece : ℤ → Submodule k V) (hInt : DirectSum.IsInternal piece)
    (hFin : ∀ i : ℤ, FiniteDimensional k (piece i)) : ZGradedSpace k V where
  piece := piece
  decomp := (LinearEquiv.ofBijective (DirectSum.coeLinearMap piece) hInt).symm
  decomp_of_mem i x := by
    apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap piece) hInt).injective
    rw [LinearEquiv.apply_symm_apply]; exact (DirectSum.coeLinearMap_lof piece i x).symm
  finite_piece := hFin

/-- Equivalence between the existence of a `ZGradedSpace` structure with given pieces and
`DirectSum.IsInternal` with finite-dimensional pieces. -/
theorem nonempty_iff_isInternal (piece : ℤ → Submodule k V) :
    (∃ G : ZGradedSpace k V, G.piece = piece) ↔
      DirectSum.IsInternal piece ∧ ∀ i : ℤ, FiniteDimensional k (piece i) :=
  ⟨fun ⟨G, hG⟩ ↦ hG ▸ ⟨G.isInternal, G.finite_piece⟩,
   fun ⟨hInt, hFin⟩ ↦ ⟨ofIsInternal piece hInt hFin, rfl⟩⟩

/-- Canonical $k$-linear projection $\pi_i : V \to_k V_i$ onto the degree-$i$ piece. -/
def proj (G : ZGradedSpace k V) (i : ℤ) : V →ₗ[k] G.piece i :=
  (LinearMap.proj i).comp ((DirectSum.coeFnLinearMap k).comp G.decomp.toLinearMap)

/-- Evaluation of `ZGradedSpace.proj`. -/
theorem proj_apply (G : ZGradedSpace k V) (i : ℤ) (v : V) :
    G.proj i v = G.decomp v i := rfl

/-- Projection onto degree $i$ restricts to the identity on $V_i$. -/
@[simp] theorem proj_coe_same (G : ZGradedSpace k V) (i : ℤ) (x : G.piece i) :
    G.proj i x.1 = x := by
  rw [proj_apply, G.decomp_of_mem i x, DirectSum.lof_eq_of, DirectSum.of_eq_same]

/-- Composition `G.proj i ∘ₗ (G.piece i).subtype` is the identity linear map on `G.piece i`. -/
@[simp] theorem proj_comp_subtype_same (G : ZGradedSpace k V) (i : ℤ) :
    (G.proj i).comp (G.piece i).subtype = LinearMap.id :=
  LinearMap.ext (G.proj_coe_same i)

/-- Projection onto degree $j \neq i$ vanishes on $V_i$. -/
theorem proj_coe_ne (G : ZGradedSpace k V) {i j : ℤ} (hij : i ≠ j) (x : G.piece i) :
    G.proj j x.1 = 0 := by
  rw [proj_apply, G.decomp_of_mem i x, DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne (β := fun l ↦ G.piece l) i j x hij.symm

/-- Composition `G.proj j ∘ₗ (G.piece i).subtype` vanishes for $i \neq j$. -/
theorem proj_comp_subtype_ne (G : ZGradedSpace k V) {i j : ℤ} (hij : i ≠ j) :
    (G.proj j).comp (G.piece i).subtype = 0 :=
  LinearMap.ext (G.proj_coe_ne hij)

/-- Two vectors in a $\mathbb{Z}$-graded space are equal iff all homogeneous projections agree. -/
theorem ext_proj {G : ZGradedSpace k V} {u v : V} (h : ∀ i : ℤ, G.proj i u = G.proj i v) :
    u = v :=
  G.decomp.injective (DirectSum.ext h)

/-- Homogeneous induction principle for any `ZGradedSpace`. -/
theorem induction_on (G : ZGradedSpace k V) {P : V → Prop} (v : V) (h0 : P 0)
    (hhom : ∀ (i : ℤ) (x : G.piece i), P x.1)
    (hadd : ∀ x y : V, P x → P y → P (x + y)) : P v := by
  rw [← G.decomp.symm_apply_apply v]
  refine DirectSum.induction_on (G.decomp v) (by simpa using h0) (fun i x ↦ ?_)
    (fun x y hx hy ↦ by rw [map_add]; exact hadd _ _ hx hy)
  have hsymm : G.decomp.symm (DirectSum.of (fun j ↦ G.piece j) i x) = x.1 := by
    change G.decomp.symm.toLinearMap (DirectSum.lof k ℤ (fun j ↦ G.piece j) i x) = x.1
    rw [G.decomp_symm_eq_coeLinearMap, DirectSum.coeLinearMap_lof]
  rw [hsymm]; exact hhom i x

/-- Two linear maps out of a `ZGradedSpace` agree iff they agree on every homogeneous piece. -/
theorem lhom_ext {W : Type*} [AddCommGroup W] [Module k W] (G : ZGradedSpace k V)
    {f g : V →ₗ[k] W} (h : ∀ i : ℤ, f.comp (G.piece i).subtype = g.comp (G.piece i).subtype) :
    f = g := by
  refine LinearMap.ext fun v ↦ G.induction_on (P := fun v ↦ f v = g v) v (by simp)
    (fun i x ↦ LinearMap.congr_fun (h i) x) (fun x y hx hy ↦ by simp [hx, hy])

/-- Every vector in a `ZGradedSpace` has only finitely many nonzero homogeneous projections. -/
theorem finite_support_proj (G : ZGradedSpace k V) (v : V) :
    Set.Finite {i : ℤ | G.proj i v ≠ 0} := by
  classical
  exact (G.decomp v).support.finite_toSet.subset fun i hi ↦
    (DFinsupp.mem_support_toFun (G.decomp v) i).mpr hi

/-- Finite-sum reconstruction $v = \sum_{i \in S} \pi_i(v)$ over any finite set $S$ containing the
homogeneous support of $v$. -/
theorem sum_proj_eq (G : ZGradedSpace k V) (v : V) {S : Finset ℤ}
    (hS : ∀ i : ℤ, G.proj i v ≠ 0 → i ∈ S) :
    ∑ i ∈ S, (G.proj i v : V) = v := by
  refine G.ext_proj fun j ↦ ?_
  rw [map_sum]
  by_cases hj : j ∈ S
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ G.proj_coe_ne hij (G.proj i v))
      (fun hnot ↦ absurd hj hnot)]
    exact G.proj_coe_same j (G.proj j v)
  · rw [Finset.sum_eq_zero fun i hi ↦
      G.proj_coe_ne (fun (h : i = j) ↦ hj (h ▸ hi)) (G.proj i v)]
    by_contra hne; exact hj (hS j (Ne.symm hne))

/-- A `ZGradedSpace` is finite-dimensional if and only if only finitely many of its homogeneous
pieces are nonzero. -/
theorem finiteDimensional_iff_finite_nonzero_pieces (G : ZGradedSpace k V) :
    FiniteDimensional k V ↔ Set.Finite {i : ℤ | G.piece i ≠ ⊥} := by
  refine ⟨fun _ ↦ ?_, fun hFin ↦ ?_⟩
  · by_contra hInf
    obtain ⟨S, hSsub, hScard⟩ :=
      Set.Infinite.exists_subset_card_eq hInf (Module.finrank k V + 1)
    have hex : ∀ i : S, ∃ v : V, v ∈ G.piece i.1 ∧ v ≠ 0 := fun i ↦
      Submodule.exists_mem_ne_zero_of_ne_bot (hSsub i.2)
    choose f hf_mem hf_ne using hex
    have hind : iSupIndep (fun i : S ↦ G.piece i.1) :=
      G.isInternal.submodule_iSupIndep.comp Subtype.val_injective
    have hle := (hind.linearIndependent _ hf_mem hf_ne).fintype_card_le_finrank
    rw [Fintype.card_coe, hScard] at hle; omega
  · classical
    let S : Finset ℤ := hFin.toFinset
    let φ : (∀ i : S, G.piece i.1) →ₗ[k] V :=
      ∑ i : S, (G.piece i.1).subtype.comp (LinearMap.proj i)
    refine Module.Finite.of_surjective φ fun v ↦ ⟨fun i ↦ G.proj i.1 v, ?_⟩
    have hv : ∀ i : ℤ, G.proj i v ≠ 0 → i ∈ S := fun i hi ↦
      hFin.mem_toFinset.mpr fun hbot ↦ hi <| Subtype.ext <|
        (Submodule.mem_bot k).mp (hbot ▸ (G.proj i v).2)
    simp only [φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.coe_subtype]
    exact (S.sum_attach (fun i ↦ (G.proj i v : V))).trans (G.sum_proj_eq v hv)

end Basic

end ZGradedSpace

/-- Degree-zero piece family $V_0 = \top$, $V_i = \bot$ ($i \neq 0$) on a $k$-vector space $V$. -/
def degreeZeroPiece (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (i : ℤ) :
    Submodule k V :=
  if i = 0 then ⊤ else ⊥

/-- Direct-sum inclusion $V \to_k \bigoplus_{i \in \mathbb{Z}} V_i$ for `degreeZeroPiece`. -/
def degreeZeroDecompLin (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    V →ₗ[k] ⨁ i : ℤ, degreeZeroPiece k V i :=
  (DirectSum.lof k ℤ (fun i ↦ degreeZeroPiece k V i) 0).comp
    (LinearEquiv.ofTop (degreeZeroPiece k V 0) (by simp [degreeZeroPiece])).symm.toLinearMap

/-- Linear equivalence $V \simeq_k \bigoplus_{i \in \mathbb{Z}} V_i$ for `degreeZeroPiece`. -/
def degreeZeroDecomp (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    V ≃ₗ[k] ⨁ i : ℤ, degreeZeroPiece k V i where
  toFun := degreeZeroDecompLin k V
  invFun := DirectSum.coeLinearMap (degreeZeroPiece k V)
  left_inv v := by simp [degreeZeroDecompLin]
  right_inv x := by
    have hcomp : (degreeZeroDecompLin k V).comp (DirectSum.coeLinearMap (degreeZeroPiece k V)) =
        LinearMap.id := DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      by_cases hi : i = 0
      · subst hi; rfl
      · have hy0 : y = 0 := Subtype.ext <| by
          have hm : y.1 ∈ degreeZeroPiece k V i := y.2
          simp only [degreeZeroPiece, hi, ↓reduceIte, Submodule.mem_bot] at hm; exact hm
        subst hy0; simp
    exact LinearMap.congr_fun hcomp x
  map_add' := map_add _
  map_smul' := map_smul _

/-- Concentration of a finite-dimensional $k$-vector space $V$ in degree $0$ ($V_0 = V$,
$V_i = 0$ for $i \neq 0$). -/
def degreeZeroGrading (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : ZGradedSpace k V where
  piece := degreeZeroPiece k V
  decomp := degreeZeroDecomp k V
  decomp_of_mem i x := by
    by_cases hi : i = 0
    · subst hi
      change degreeZeroDecompLin k V x.1 = _
      rfl
    · have hx0 : x = 0 := Subtype.ext <| by
        have hm : x.1 ∈ degreeZeroPiece k V i := x.2
        simp only [degreeZeroPiece, hi, ↓reduceIte, Submodule.mem_bot] at hm; exact hm
      subst hx0
      change degreeZeroDecompLin k V (0 : V) =
        DirectSum.lof k ℤ (fun j ↦ degreeZeroPiece k V j) i (0 : degreeZeroPiece k V i)
      rw [map_zero, map_zero]
  finite_piece i := by unfold degreeZeroPiece; split_ifs <;> infer_instance

/-- Piece unfolding for `degreeZeroGrading`. -/
theorem degreeZeroGrading_piece (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (i : ℤ) :
    (degreeZeroGrading k V).piece i = degreeZeroPiece k V i := rfl

/-- Degree-$0$ projection under `degreeZeroGrading`. -/
@[simp] theorem degreeZeroGrading_proj_zero_coe (k V : Type*) [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (v : V) :
    ((degreeZeroGrading k V).proj 0 v : V) = v :=
  congrArg Subtype.val
    ((degreeZeroGrading k V).proj_coe_same 0
      ⟨v, by simp [degreeZeroGrading_piece, degreeZeroPiece]⟩)

/-- Predicate that multiplication respects a $\mathbb{Z}$-grading:
$A_i \cdot A_j \subseteq A_{i + j}$ for all $i, j \in \mathbb{Z}$. -/
def IsGradedMul {k A : Type*} [Field k] [NonUnitalNonAssocRing A] [Module k A]
    (GA : ZGradedSpace k A) : Prop :=
  ∀ ⦃i j : ℤ⦄ ⦃x y : A⦄, x ∈ GA.piece i → y ∈ GA.piece j → x * y ∈ GA.piece (i + j)

/-- Equational characterization of `IsGradedMul`. -/
@[simp, grind =] theorem isGradedMul_iff {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] (GA : ZGradedSpace k A) :
    IsGradedMul GA ↔
      ∀ ⦃i j : ℤ⦄ ⦃x y : A⦄, x ∈ GA.piece i → y ∈ GA.piece j → x * y ∈ GA.piece (i + j) :=
  Iff.rfl

/-- Graded multiplication holds automatically for `degreeZeroGrading`. -/
theorem isGradedMul_degreeZeroGrading (k A : Type*) [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [FiniteDimensional k A] :
    IsGradedMul (degreeZeroGrading k A)
  | i, j, x, y, hx, hy => by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi; subst hj; simp [degreeZeroGrading_piece, degreeZeroPiece]
      · have hy0 : y = 0 := by simpa [degreeZeroGrading_piece, degreeZeroPiece, hj] using hy
        rw [hy0, mul_zero]; exact Submodule.zero_mem _
    · have hx0 : x = 0 := by simpa [degreeZeroGrading_piece, degreeZeroPiece, hi] using hx
      rw [hx0, zero_mul]; exact Submodule.zero_mem _

/-- A $\mathbb{Z}$-graded commutative associative algebra over a field $k$, with finite-dimensional
homogeneous pieces satisfying $C_i \cdot C_j \subseteq C_{i + j}$. -/
structure ZGradedCommAlgebra (k C : Type*) [Field k] [NonUnitalCommRing C] [Module k C]
    [IsScalarTower k C C] [SMulCommClass k C C] extends ZGradedSpace k C where
  /-- Graded multiplication $C_i \cdot C_j \subseteq C_{i + j}$. -/
  mul_mem : IsGradedMul toZGradedSpace

/-- Predicate that a non-unital non-associative $k$-algebra equipped with a `ZGradedSpace`
structure is a $\mathbb{Z}$-graded anti-Leibniz algebra. -/
def IsZGradedAntiLeibnizAlgebra {k A : Type*} [Field k] [NonUnitalNonAssocRing A] [Module k A]
    (GA : ZGradedSpace k A) : Prop :=
  IsAntiLeibniz A ∧ IsGradedMul GA

/-- Equational characterization of `IsZGradedAntiLeibnizAlgebra`. -/
@[simp, grind =] theorem isZGradedAntiLeibnizAlgebra_iff {k A : Type*} [Field k]
    [NonUnitalNonAssocRing A] [Module k A] (GA : ZGradedSpace k A) :
    IsZGradedAntiLeibnizAlgebra GA ↔ IsAntiLeibniz A ∧ IsGradedMul GA := Iff.rfl

/-- A $\mathbb{Z}$-graded anti-Leibniz algebra over a field $k$, combining a `ZGradedSpace`
decomposition into finite-dimensional pieces with `IsAntiLeibniz` and $A_i \cdot A_j \subseteq
A_{i + j}$. -/
structure ZGradedAntiLeibnizAlgebra (k A : Type*) [Field k] [NonUnitalNonAssocRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] extends ZGradedSpace k A where
  /-- Left anti-Leibniz identity on $A$. -/
  isAntiLeibniz : IsAntiLeibniz A
  /-- Graded multiplication $A_i \cdot A_j \subseteq A_{i + j}$. -/
  mul_mem : IsGradedMul toZGradedSpace

/-! ### Laurent polynomial $\mathbb{Z}$-grading and affine anti-Leibniz algebras -/

/-- Homogeneous piece $k \cdot \mathbb{t}^i \subseteq k[\mathbb{t}, \mathbb{t}^{-1}]$ of degree
$i \in \mathbb{Z}$. -/
noncomputable def laurentPiece (k : Type*) [Field k] (i : ℤ) :
    Submodule k (LaurentPolynomial k) :=
  Submodule.span k {LaurentPolynomial.T i}

/-- Linear isomorphism $(k \cdot \mathbb{t}^i) \simeq_k k$ sending $p \in k \cdot \mathbb{t}^i$
to its $i$-th Laurent coefficient. -/
noncomputable def laurentPieceEquiv (k : Type*) [Field k] (i : ℤ) : laurentPiece k i ≃ₗ[k] k where
  toFun x := x.1.coeff i
  invFun c := ⟨c • LaurentPolynomial.T i,
    Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hcoeff : x.1.coeff i = c := by
      rw [← hc, LaurentPolynomial.smul_eq_C_mul, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [hcoeff, hc]
  right_inv c := by
    dsimp only
    rw [LaurentPolynomial.smul_eq_C_mul, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  map_add' x y := by change (x.1 + y.1).coeff i = x.1.coeff i + y.1.coeff i; simp
  map_smul' c x := by change (c • x.1).coeff i = c • x.1.coeff i; simp

/-- Evaluation of `laurentPieceEquiv`. -/
@[simp, grind =] theorem laurentPieceEquiv_apply {k : Type*} [Field k] (i : ℤ)
    (x : laurentPiece k i) : laurentPieceEquiv k i x = x.1.coeff i := rfl

/-- Linear decomposition map `LaurentPolynomial k →ₗ[k] ⨁ i : ℤ, laurentPiece k i`. -/
noncomputable def laurentDecompLin (k : Type*) [Field k] :
    LaurentPolynomial k →ₗ[k] ⨁ i : ℤ, laurentPiece k i :=
  (Finsupp.lsum k fun i : ℤ ↦
      (DirectSum.lof k ℤ (fun j ↦ laurentPiece k j) i).comp
        (laurentPieceEquiv k i).symm.toLinearMap).comp
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem laurentSingle_eq_smul_T {k : Type*} [Field k] (i : ℤ) (c : k) :
    AddMonoidAlgebra.single i c = c • (LaurentPolynomial.T i : LaurentPolynomial k) := by
  rw [LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.single_eq_C_mul_T]

private theorem laurentDecompLin_single {k : Type*} [Field k] (i : ℤ) (c : k) :
    laurentDecompLin k (AddMonoidAlgebra.single i c) =
      DirectSum.lof k ℤ (fun j ↦ laurentPiece k j) i ((laurentPieceEquiv k i).symm c) := by
  have h1 : (AddMonoidAlgebra.coeffLinearEquiv k) (AddMonoidAlgebra.single i c) =
      Finsupp.single i c := rfl
  unfold laurentDecompLin
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1, Finsupp.lsum_apply]
  exact Finsupp.sum_single_index (by simp)

/-- Linear equivalence `LaurentPolynomial k ≃ₗ[k] ⨁ i : ℤ, laurentPiece k i`. -/
noncomputable def laurentDecomp (k : Type*) [Field k] :
    LaurentPolynomial k ≃ₗ[k] ⨁ i : ℤ, laurentPiece k i where
  toFun := laurentDecompLin k
  invFun := DirectSum.coeLinearMap (laurentPiece k)
  left_inv p := by
    refine LaurentPolynomial.induction_on' p (fun f g hf hg ↦ ?_) (fun i c ↦ ?_)
    · rw [map_add, map_add, hf, hg]
    · rw [← LaurentPolynomial.single_eq_C_mul_T]
      rw [laurentDecompLin_single, DirectSum.coeLinearMap_lof]
      exact (laurentSingle_eq_smul_T i c).symm
  right_inv x := by
    have hcomp : (laurentDecompLin k).comp (DirectSum.coeLinearMap (laurentPiece k)) =
        LinearMap.id := DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      have hy : y.1 = AddMonoidAlgebra.single i (laurentPieceEquiv k i y) :=
        (congrArg Subtype.val ((laurentPieceEquiv k i).left_inv y).symm).trans
          (laurentSingle_eq_smul_T i (laurentPieceEquiv k i y)).symm
      rw [hy, laurentDecompLin_single, LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun hcomp x
  map_add' := map_add _
  map_smul' := map_smul _

/-- Canonical $\mathbb{Z}$-grading on the Laurent polynomial algebra `LaurentPolynomial k` with
degree-$i$ piece spanned by `LaurentPolynomial.T i`. -/
noncomputable def laurentGrading (k : Type*) [Field k] : ZGradedSpace k (LaurentPolynomial k) where
  piece := laurentPiece k
  decomp := laurentDecomp k
  decomp_of_mem i x := by
    have hx : x.1 = AddMonoidAlgebra.single i (laurentPieceEquiv k i x) :=
      (congrArg Subtype.val ((laurentPieceEquiv k i).left_inv x).symm).trans
        (laurentSingle_eq_smul_T i (laurentPieceEquiv k i x)).symm
    change laurentDecompLin k x.1 = DirectSum.lof k ℤ (fun j ↦ laurentPiece k j) i x
    rw [hx, laurentDecompLin_single]
    exact congrArg (DirectSum.lof k ℤ (fun j ↦ laurentPiece k j) i)
      ((laurentPieceEquiv k i).left_inv x)
  finite_piece i := (laurentPieceEquiv k i).symm.finiteDimensional

/-- Piece unfolding for `laurentGrading`. -/
theorem laurentGrading_piece (k : Type*) [Field k] (i : ℤ) :
    (laurentGrading k).piece i = laurentPiece k i := rfl

/-- Linear isomorphism $(k[\mathbb{t}, \mathbb{t}^{-1}])_i \simeq_k k$ on
`(laurentGrading k).piece i`. -/
noncomputable def laurentGradingPieceEquiv (k : Type*) [Field k] (i : ℤ) :
    (laurentGrading k).piece i ≃ₗ[k] k :=
  laurentPieceEquiv k i

/-- Evaluation of `laurentGradingPieceEquiv`. -/
@[simp, grind =] theorem laurentGradingPieceEquiv_apply {k : Type*} [Field k] (i : ℤ)
    (x : (laurentGrading k).piece i) : laurentGradingPieceEquiv k i x = x.1.coeff i := rfl

/-- Every homogeneous piece of `laurentGrading k` is $1$-dimensional over $k$. -/
@[simp] theorem finrank_laurentPiece (k : Type*) [Field k] (i : ℤ) :
    Module.finrank k ((laurentGrading k).piece i) = 1 := by
  rw [laurentGrading_piece, (laurentPieceEquiv k i).finrank_eq, Module.finrank_self]

/-- Membership of `LaurentPolynomial.T i` in `(laurentGrading k).piece i`. -/
theorem mem_laurentPiece_T (k : Type*) [Field k] (i : ℤ) :
    LaurentPolynomial.T i ∈ (laurentGrading k).piece i := by
  rw [laurentGrading_piece]
  exact Submodule.subset_span (Set.mem_singleton (LaurentPolynomial.T i))

/-- Membership characterization in `(laurentGrading k).piece i`. -/
theorem mem_laurentPiece_iff {k : Type*} [Field k] {i : ℤ} {p : LaurentPolynomial k} :
    p ∈ (laurentGrading k).piece i ↔ ∃ c : k, c • LaurentPolynomial.T i = p := by
  rw [laurentGrading_piece]
  exact Submodule.mem_span_singleton

/-- Homogeneous projection of a Laurent polynomial onto degree $i$. -/
@[simp] theorem laurentGrading_proj_coe (k : Type*) [Field k] (i : ℤ) (p : LaurentPolynomial k) :
    ((laurentGrading k).proj i p : LaurentPolynomial k) = p.coeff i • LaurentPolynomial.T i := by
  refine LaurentPolynomial.induction_on' p (fun f g hf hg ↦ ?_) (fun j c ↦ ?_)
  · simp only [map_add, Submodule.coe_add, hf, hg, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
      Pi.add_apply, add_smul]
  · rw [← LaurentPolynomial.smul_eq_C_mul]
    have hmem : c • (LaurentPolynomial.T j : LaurentPolynomial k) ∈ (laurentGrading k).piece j :=
      Submodule.smul_mem _ c (mem_laurentPiece_T k j)
    by_cases hji : j = i
    · subst hji
      have hsame : ((laurentGrading k).proj j (c • LaurentPolynomial.T j) : LaurentPolynomial k) =
          c • LaurentPolynomial.T j :=
        congrArg Subtype.val ((laurentGrading k).proj_coe_same j ⟨c • LaurentPolynomial.T j, hmem⟩)
      have hcoeff : (c • (LaurentPolynomial.T j : LaurentPolynomial k)).coeff j = c := by
        rw [← laurentSingle_eq_smul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      rw [hsame, hcoeff]
    · have hne : ((laurentGrading k).proj i (c • LaurentPolynomial.T j) : LaurentPolynomial k) =
          0 :=
        congrArg Subtype.val ((laurentGrading k).proj_coe_ne hji ⟨c • LaurentPolynomial.T j, hmem⟩)
      have hcoeff : (c • (LaurentPolynomial.T j : LaurentPolynomial k)).coeff i = 0 := by
        rw [← laurentSingle_eq_smul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (Ne.symm hji)]
      rw [hne, hcoeff, zero_smul]

/-- The Laurent polynomial algebra `LaurentPolynomial k` is infinite-dimensional over $k$. -/
theorem not_finiteDimensional_laurentPolynomial (k : Type*) [Field k] :
    ¬ FiniteDimensional k (LaurentPolynomial k) := by
  rw [(laurentGrading k).finiteDimensional_iff_finite_nonzero_pieces]
  have huniv : {i : ℤ | (laurentGrading k).piece i ≠ ⊥} = Set.univ :=
    Set.eq_univ_of_forall fun i hbot ↦ by
      have hm : LaurentPolynomial.T i ∈ (⊥ : Submodule k (LaurentPolynomial k)) :=
        hbot ▸ mem_laurentPiece_T k i
      have h0 : (LaurentPolynomial.T i : LaurentPolynomial k) = 0 := (Submodule.mem_bot k).mp hm
      have h1 := congrArg (fun p : LaurentPolynomial k ↦ p.coeff i) h0
      simp at h1
  rw [huniv]; exact Set.infinite_univ

/-- The Laurent polynomial algebra `LaurentPolynomial k` as a $\mathbb{Z}$-graded commutative
algebra over $k$. -/
noncomputable def laurentZGradedCommAlgebra (k : Type*) [Field k] :
    ZGradedCommAlgebra k (LaurentPolynomial k) where
  toZGradedSpace := laurentGrading k
  mul_mem {i j x y} hx hy := by
    obtain ⟨c₁, rfl⟩ := mem_laurentPiece_iff.mp hx
    obtain ⟨c₂, rfl⟩ := mem_laurentPiece_iff.mp hy
    rw [smul_mul_smul_comm, ← LaurentPolynomial.T_add]
    exact Submodule.smul_mem _ (c₁ * c₂) (mem_laurentPiece_T k (i + j))

/-- Piece unfolding for `laurentZGradedCommAlgebra`. -/
@[simp] theorem laurentZGradedCommAlgebra_toZGradedSpace (k : Type*) [Field k] :
    (laurentZGradedCommAlgebra k).toZGradedSpace = laurentGrading k := rfl

/-- Tensor-product bilinear multiplication $(a_1 \otimes b_1) \diamond (a_2 \otimes b_2) =
(a_1 a_2) \otimes (b_1 b_2)$ on $A \otimes_R B$ for any two non-unital non-associative
$R$-algebras $A$ and $B$. -/
def tensorMulBil (R A B : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] :
    (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a₁ b₁ ↦ TensorProduct.map (leftMul R A a₁) (leftMul R B b₁))
    (fun _ _ _ ↦ LinearMap.ext fun t ↦ TensorProduct.inductionOn t
      (fun _ _ ↦ by simp [TensorProduct.add_tmul])
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]))
    (fun _ _ _ ↦ LinearMap.ext fun t ↦ TensorProduct.inductionOn t
      (fun _ _ ↦ by simp [TensorProduct.smul_tmul'])
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.smul_apply] at hx hy ⊢; rw [hx, hy]))
    (fun _ _ _ ↦ LinearMap.ext fun t ↦ TensorProduct.inductionOn t
      (fun _ _ ↦ by simp [TensorProduct.tmul_add])
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]))
    (fun _ _ _ ↦ LinearMap.ext fun t ↦ TensorProduct.inductionOn t
      (fun _ _ ↦ by simp [TensorProduct.tmul_smul])
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.smul_apply] at hx hy ⊢; rw [hx, hy]))

/-- Evaluation of `tensorMulBil` on pure tensors. -/
@[simp, grind =] theorem tensorMulBil_tmul {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (a₁ a₂ : A) (b₁ b₂ : B) :
    tensorMulBil R A B (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) = (a₁ * a₂) ⊗ₜ[R] (b₁ * b₂) := by
  simp [tensorMulBil]

/-- The affine algebra $A \otimes_R C$ equipped with $(a_1 \otimes c_1) \diamond
(a_2 \otimes c_2) = (a_1 a_2) \otimes (c_1 c_2)$. -/
abbrev AffineAlg (R A C : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] : Type _ :=
  BilAlg (tensorMulBil R A C)

/-- Pure tensor $a \otimes c$ viewed as an element of `AffineAlg R A C`. -/
def affineTmul (R : Type*) {A C : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (a : A) (c : C) : AffineAlg R A C :=
  BilAlg.ofVal (tensorMulBil R A C) (a ⊗ₜ[R] c)

/-- Definitional unfolding of `affineTmul`. -/
theorem affineTmul_def (R : Type*) {A C : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C]
    [Module R C] [IsScalarTower R C C] [SMulCommClass R C C] (a : A) (c : C) :
    affineTmul R a c = BilAlg.ofVal (tensorMulBil R A C) (a ⊗ₜ[R] c) := rfl

/-- Multiplication of pure tensors in `AffineAlg R A C`. -/
@[simp, grind =] theorem affineTmul_mul {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (a₁ a₂ : A) (c₁ c₂ : C) :
    affineTmul R a₁ c₁ * affineTmul R a₂ c₂ = affineTmul R (a₁ * a₂) (c₁ * c₂) := by
  change BilAlg.ofVal _ (tensorMulBil R A C (a₁ ⊗ₜ[R] c₁) (a₂ ⊗ₜ[R] c₂)) = _
  rw [tensorMulBil_tmul]; rfl

/-- Left linearity of `affineTmul`. -/
@[simp] theorem affineTmul_add_left {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (a₁ a₂ : A) (c : C) :
    affineTmul R (a₁ + a₂) c = affineTmul R a₁ c + affineTmul R a₂ c := by
  unfold affineTmul; rw [TensorProduct.add_tmul, map_add]

/-- Right linearity of `affineTmul`. -/
@[simp] theorem affineTmul_add_right {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (a : A) (c₁ c₂ : C) :
    affineTmul R a (c₁ + c₂) = affineTmul R a c₁ + affineTmul R a c₂ := by
  unfold affineTmul; rw [TensorProduct.tmul_add, map_add]

/-- Scalar-left compatibility of `affineTmul`. -/
@[simp] theorem affineTmul_smul_left {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (r : R) (a : A) (c : C) :
    affineTmul R (r • a) c = r • affineTmul R a c := by
  unfold affineTmul
  rw [← TensorProduct.smul_tmul', map_smul]

/-- Scalar-right compatibility of `affineTmul`. -/
@[simp] theorem affineTmul_smul_right {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (r : R) (a : A) (c : C) :
    affineTmul R a (r • c) = r • affineTmul R a c := by
  unfold affineTmul; simp [TensorProduct.tmul_smul]

/-- Zero-left absorption of `affineTmul`. -/
@[simp] theorem affineTmul_zero_left {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (c : C) :
    affineTmul R (0 : A) c = 0 := by
  unfold affineTmul; simp

/-- Zero-right absorption of `affineTmul`. -/
@[simp] theorem affineTmul_zero_right {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (a : A) :
    affineTmul R a (0 : C) = 0 := by
  unfold affineTmul; simp

/-- Tensor-product endomorphism $\varphi \otimes \psi$ on `AffineAlg R A C`. -/
def affineMap {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (φ : A →ₗ[R] A) (ψ : C →ₗ[R] C) :
    AffineAlg R A C →ₗ[R] AffineAlg R A C :=
  (BilAlg.ofVal (tensorMulBil R A C)).toLinearMap.comp
    ((TensorProduct.map φ ψ).comp (BilAlg.toVal (tensorMulBil R A C)).toLinearMap)

/-- Evaluation of `affineMap` on `affineTmul`. -/
@[simp, grind =] theorem affineMap_affineTmul {R A C : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalNonAssocRing C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C]
    (φ : A →ₗ[R] A) (ψ : C →ₗ[R] C) (a : A) (c : C) :
    affineMap φ ψ (affineTmul R a c) = affineTmul R (φ a) (ψ c) := rfl

/-- Left multiplication by `affineTmul R a c` equals `affineMap (leftMul R A a) (leftMul R C c)`. -/
theorem leftMul_affineTmul_eq {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (a : A) (c : C) :
    leftMul R (AffineAlg R A C) (affineTmul R a c) =
      affineMap (leftMul R A a) (leftMul R C c) := by
  refine LinearMap.ext fun z ↦ ?_
  let t : A ⊗[R] C := BilAlg.toVal (tensorMulBil R A C) z
  change leftMul R (AffineAlg R A C) (affineTmul R a c) (BilAlg.ofVal _ t) =
    affineMap (leftMul R A a) (leftMul R C c) (BilAlg.ofVal _ t)
  refine TensorProduct.inductionOn t (fun b d ↦ ?_) (fun u v hu hv ↦ ?_)
  · change affineTmul R a c * affineTmul R b d = affineTmul R (a * b) (c * d)
    exact affineTmul_mul a b c d
  · rw [map_add, map_add, map_add, hu, hv]

/-- Right multiplication by `affineTmul R a c` equals
`affineMap (rightMul R A a) (rightMul R C c)`. -/
theorem rightMul_affineTmul_eq {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (a : A) (c : C) :
    rightMul R (AffineAlg R A C) (affineTmul R a c) =
      affineMap (rightMul R A a) (rightMul R C c) := by
  refine LinearMap.ext fun z ↦ ?_
  let t : A ⊗[R] C := BilAlg.toVal (tensorMulBil R A C) z
  change rightMul R (AffineAlg R A C) (affineTmul R a c) (BilAlg.ofVal _ t) =
    affineMap (rightMul R A a) (rightMul R C c) (BilAlg.ofVal _ t)
  refine TensorProduct.inductionOn t (fun b d ↦ ?_) (fun u v hu hv ↦ ?_)
  · change affineTmul R b d * affineTmul R a c = affineTmul R (b * a) (d * c)
    exact affineTmul_mul b a d c
  · rw [map_add, map_add, map_add, hu, hv]

/-- Induction principle for elements of `AffineAlg R A C`. -/
theorem affineAlg_inductionOn {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] {P : AffineAlg R A C → Prop}
    (z : AffineAlg R A C) (htmul : ∀ (a : A) (c : C), P (affineTmul R a c))
    (hadd : ∀ x y : AffineAlg R A C, P x → P y → P (x + y)) : P z := by
  let t : A ⊗[R] C := BilAlg.toVal (tensorMulBil R A C) z
  change P (BilAlg.ofVal (tensorMulBil R A C) t)
  refine TensorProduct.inductionOn t htmul fun u v hu hv ↦ ?_
  rw [map_add]
  exact hadd _ _ hu hv

section AffineGrading
variable {k : Type*} [Field k] (A : Type*) [NonUnitalNonAssocRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] {C : Type*} [NonUnitalNonAssocRing C] [Module k C]
  [IsScalarTower k C C] [SMulCommClass k C C] (GC : ZGradedSpace k C)

/-- Homogeneous piece $A \otimes_k C_i \subseteq A \otimes_k C$ of degree $i \in \mathbb{Z}$. -/
def affinePiece (i : ℤ) : Submodule k (AffineAlg k A C) :=
  LinearMap.range ((BilAlg.ofVal (tensorMulBil k A C)).toLinearMap.comp
    ((GC.piece i).subtype.lTensor A))

/-- Explicit $k$-linear isomorphism $A \otimes_k C_i \simeq_k (A \otimes_k C)_i$. -/
def affinePieceEquiv (i : ℤ) : A ⊗[k] GC.piece i ≃ₗ[k] affinePiece A GC i where
  toFun := ((BilAlg.ofVal (tensorMulBil k A C)).toLinearMap.comp
    ((GC.piece i).subtype.lTensor A)).rangeRestrict
  invFun z := (GC.proj i).lTensor A (BilAlg.toVal (tensorMulBil k A C) z.1)
  left_inv t := by
    change ((GC.proj i).lTensor A) (((GC.piece i).subtype.lTensor A) t) = t
    rw [← LinearMap.lTensor_comp_apply, GC.proj_comp_subtype_same, LinearMap.lTensor_id,
      LinearMap.id_apply]
  right_inv z := Subtype.ext <| by
    rcases z.2 with ⟨t, ht⟩
    have hval : z.1 =
        (BilAlg.ofVal (tensorMulBil k A C)) (((GC.piece i).subtype.lTensor A) t) := ht.symm
    have hin : ((GC.proj i).lTensor A) (((GC.piece i).subtype.lTensor A) t) = t := by
      rw [← LinearMap.lTensor_comp_apply, GC.proj_comp_subtype_same, LinearMap.lTensor_id,
        LinearMap.id_apply]
    change (BilAlg.ofVal (tensorMulBil k A C)) (((GC.piece i).subtype.lTensor A)
      (((GC.proj i).lTensor A) (BilAlg.toVal (tensorMulBil k A C) z.1))) = z.1
    rw [hval, BilAlg.toVal_ofVal, hin]
  map_add' := map_add _
  map_smul' := map_smul _

/-- Evaluation of `affinePieceEquiv` on pure tensors. -/
@[simp, grind =] theorem affinePieceEquiv_coe_tmul (i : ℤ) (a : A) (x : GC.piece i) :
    (affinePieceEquiv A GC i (a ⊗ₜ[k] x) : AffineAlg k A C) = affineTmul k a x.1 := rfl

/-- Evaluation of `(affinePieceEquiv A GC i).symm` on `affineTmul`. -/
@[simp] theorem affinePieceEquiv_symm_affineTmul {i : ℤ} (a : A) {c : C} (hc : c ∈ GC.piece i) :
    (affinePieceEquiv A GC i).symm ⟨affineTmul k a c, ⟨a ⊗ₜ[k] ⟨c, hc⟩, rfl⟩⟩ =
      a ⊗ₜ[k] ⟨c, hc⟩ := by
  change ((GC.proj i).lTensor A) (a ⊗ₜ[k] c) = a ⊗ₜ[k] ⟨c, hc⟩
  rw [LinearMap.lTensor_tmul, GC.proj_coe_same i ⟨c, hc⟩]

/-- Linear direct-sum decomposition of `AffineAlg k A C`. -/
noncomputable def affineDecomp : AffineAlg k A C ≃ₗ[k] ⨁ i : ℤ, affinePiece A GC i :=
  (BilAlg.toVal (tensorMulBil k A C)).trans <|
    (GC.decomp.lTensor A).trans <|
      (TensorProduct.directSumRight k k A (fun i : ℤ ↦ GC.piece i)).trans <|
        DirectSum.congrLinearEquiv (affinePieceEquiv A GC)

/-- Canonical $\mathbb{Z}$-grading on `AffineAlg k A C` when $A$ is finite-dimensional over $k$
and $C$ is a `ZGradedSpace`. -/
noncomputable def affineGrading [FiniteDimensional k A] : ZGradedSpace k (AffineAlg k A C) where
  piece := affinePiece A GC
  decomp := affineDecomp A GC
  decomp_of_mem i x := by
    obtain ⟨t, rfl⟩ := (affinePieceEquiv A GC i).surjective x
    refine TensorProduct.inductionOn t (fun a y ↦ ?_) (fun u v hu hv ↦ ?_)
    · change DirectSum.congrLinearEquiv (affinePieceEquiv A GC)
        (TensorProduct.directSumRight k k A (fun j : ℤ ↦ GC.piece j)
          (a ⊗ₜ[k] GC.decomp y.1)) = _
      rw [GC.decomp_of_mem i y]; simp [DirectSum.coe_congrLinearEquiv]
    · have hadd : affinePieceEquiv A GC i (u + v) =
          affinePieceEquiv A GC i u + affinePieceEquiv A GC i v := map_add _ u v
      rw [hadd, Submodule.coe_add, map_add, map_add, hu, hv]
  finite_piece i := by
    have : FiniteDimensional k (A ⊗[k] GC.piece i) :=
      Module.Finite.of_basis ((Module.finBasis k A).tensorProduct (Module.finBasis k (GC.piece i)))
    exact (affinePieceEquiv A GC i).finiteDimensional

/-- Piece unfolding for `affineGrading`. -/
theorem affineGrading_piece [FiniteDimensional k A] (i : ℤ) :
    (affineGrading A GC).piece i = affinePiece A GC i := rfl

/-- Canonical $k$-linear isomorphism $A \otimes_k C_i \simeq_k (A \otimes_k C)_i$ onto
`(affineGrading A GC).piece i`. -/
noncomputable def affineGradingPieceEquiv [FiniteDimensional k A] (i : ℤ) :
    A ⊗[k] GC.piece i ≃ₗ[k] (affineGrading A GC).piece i :=
  affinePieceEquiv A GC i

/-- Evaluation of `affineGradingPieceEquiv` on pure tensors. -/
@[simp, grind =] theorem affineGradingPieceEquiv_coe_tmul [FiniteDimensional k A] (i : ℤ)
    (a : A) (x : GC.piece i) :
    (affineGradingPieceEquiv A GC i (a ⊗ₜ[k] x) : AffineAlg k A C) = affineTmul k a x.1 := rfl

/-- Homogeneous projection of `affineTmul k a c` under `affineGrading A GC`. -/
@[simp] theorem affineGrading_proj_affineTmul [FiniteDimensional k A] (i : ℤ) (a : A) (c : C) :
    (affineGrading A GC).proj i (affineTmul k a c) =
      affinePieceEquiv A GC i (a ⊗ₜ[k] GC.proj i c) := by
  induction c using GC.induction_on with
  | h0 =>
    refine Subtype.ext ?_
    rw [affineTmul_zero_right, map_zero, map_zero, TensorProduct.tmul_zero, map_zero]; rfl
  | hhom j y =>
    by_cases hji : j = i
    · subst hji; rw [GC.proj_coe_same j y]
      exact (affineGrading A GC).proj_coe_same j ⟨affineTmul k a y.1, ⟨a ⊗ₜ[k] y, rfl⟩⟩
    · rw [GC.proj_coe_ne hji y, TensorProduct.tmul_zero, map_zero]
      exact (affineGrading A GC).proj_coe_ne hji ⟨affineTmul k a y.1, ⟨a ⊗ₜ[k] y, rfl⟩⟩
  | hadd x y hx hy =>
    refine Subtype.ext ?_
    rw [affineTmul_add_right, map_add, Submodule.coe_add, congrArg Subtype.val hx,
      congrArg Subtype.val hy, map_add, TensorProduct.tmul_add, map_add, Submodule.coe_add]

/-- Graded multiplication on `AffineAlg k A C` whenever $C$ has graded multiplication. -/
theorem isGradedMul_affineGrading [FiniteDimensional k A] (hC : IsGradedMul GC) :
    IsGradedMul (affineGrading A GC) := by
  intro i j x y hx hy
  obtain ⟨t₁, ht₁⟩ := (affinePieceEquiv A GC i).surjective ⟨x, hx⟩
  obtain ⟨t₂, ht₂⟩ := (affinePieceEquiv A GC j).surjective ⟨y, hy⟩
  have hx' : x = (affinePieceEquiv A GC i t₁).1 := (congrArg Subtype.val ht₁).symm
  have hy' : y = (affinePieceEquiv A GC j t₂).1 := (congrArg Subtype.val ht₂).symm
  rw [hx', hy']
  refine TensorProduct.inductionOn t₁ (fun a₁ c₁ ↦ ?_) (fun _ _ hu₁ hv₁ ↦ ?_)
  · refine TensorProduct.inductionOn t₂ (fun a₂ c₂ ↦ ?_) (fun _ _ hu₂ hv₂ ↦ ?_)
    · exact ⟨(a₁ * a₂) ⊗ₜ[k] ⟨c₁.1 * c₂.1, hC c₁.2 c₂.2⟩, rfl⟩
    · rw [map_add, Submodule.coe_add, mul_add]; exact Submodule.add_mem _ hu₂ hv₂
  · rw [map_add, Submodule.coe_add, add_mul]; exact Submodule.add_mem _ hu₁ hv₁

end AffineGrading

/-- If $A$ is nontrivial and finite-dimensional over $k$, then `AffineAlg k A (LaurentPolynomial k)`
is infinite-dimensional over $k$. -/
theorem not_finiteDimensional_affine_laurent {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] [FiniteDimensional k A]
    [Nontrivial A] :
    ¬ FiniteDimensional k (AffineAlg k A (LaurentPolynomial k)) := by
  rw [(affineGrading A (laurentGrading k)).finiteDimensional_iff_finite_nonzero_pieces]
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have huniv : {i : ℤ | (affineGrading A (laurentGrading k)).piece i ≠ ⊥} = Set.univ :=
    Set.eq_univ_of_forall fun i hbot ↦ ha <| by
      have hm : affineTmul k a (LaurentPolynomial.T i) ∈
          (⊥ : Submodule k (AffineAlg k A (LaurentPolynomial k))) :=
        hbot ▸ ⟨a ⊗ₜ[k] ⟨LaurentPolynomial.T i, mem_laurentPiece_T k i⟩, rfl⟩
      have h0 : affineTmul k a (LaurentPolynomial.T i) = 0 := (Submodule.mem_bot k).mp hm
      let π : AffineAlg k A (LaurentPolynomial k) →ₗ[k] A :=
        (TensorProduct.rid k A).toLinearMap.comp
          ((((Finsupp.lapply (R := k) i).comp
            (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap).lTensor A).comp
            (BilAlg.toVal _).toLinearMap)
      simpa [π, affineTmul] using congrArg π h0
  rw [huniv]; exact Set.infinite_univ

/-- If $A$ is an anti-Leibniz algebra and $C$ is a commutative associative algebra over $R$, then
`AffineAlg R A C` satisfies `IsAntiLeibniz`. -/
instance instIsAntiLeibnizAffineAlg {R A C : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsAntiLeibniz A]
    [NonUnitalCommRing C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C] :
    IsAntiLeibniz (AffineAlg R A C) where
  anti_leibniz x y z := by
    induction x using affineAlg_inductionOn with
    | hadd u₁ v₁ hu₁ hv₁ =>
      calc (u₁ + v₁) * (y * z) + ((u₁ + v₁) * y) * z + y * ((u₁ + v₁) * z)
          = (u₁ * (y * z) + (u₁ * y) * z + y * (u₁ * z)) +
            (v₁ * (y * z) + (v₁ * y) * z + y * (v₁ * z)) := by simp only [add_mul, mul_add]; abel
        _ = 0 := by rw [hu₁, hv₁, add_zero]
    | htmul a₁ c₁ =>
      induction y using affineAlg_inductionOn with
      | hadd u₂ v₂ hu₂ hv₂ =>
        calc affineTmul R a₁ c₁ * ((u₂ + v₂) * z) + (affineTmul R a₁ c₁ * (u₂ + v₂)) * z +
              (u₂ + v₂) * (affineTmul R a₁ c₁ * z)
            = (affineTmul R a₁ c₁ * (u₂ * z) + (affineTmul R a₁ c₁ * u₂) * z +
                u₂ * (affineTmul R a₁ c₁ * z)) +
              (affineTmul R a₁ c₁ * (v₂ * z) + (affineTmul R a₁ c₁ * v₂) * z +
                v₂ * (affineTmul R a₁ c₁ * z)) := by simp only [add_mul, mul_add]; abel
          _ = 0 := by rw [hu₂, hv₂, add_zero]
      | htmul a₂ c₂ =>
        induction z using affineAlg_inductionOn with
        | hadd u₃ v₃ hu₃ hv₃ =>
          calc affineTmul R a₁ c₁ * (affineTmul R a₂ c₂ * (u₃ + v₃)) +
                  (affineTmul R a₁ c₁ * affineTmul R a₂ c₂) * (u₃ + v₃) +
                  affineTmul R a₂ c₂ * (affineTmul R a₁ c₁ * (u₃ + v₃))
                = (affineTmul R a₁ c₁ * (affineTmul R a₂ c₂ * u₃) +
                    (affineTmul R a₁ c₁ * affineTmul R a₂ c₂) * u₃ +
                    affineTmul R a₂ c₂ * (affineTmul R a₁ c₁ * u₃)) +
                  (affineTmul R a₁ c₁ * (affineTmul R a₂ c₂ * v₃) +
                    (affineTmul R a₁ c₁ * affineTmul R a₂ c₂) * v₃ +
                    affineTmul R a₂ c₂ * (affineTmul R a₁ c₁ * v₃)) := by
                    simp only [mul_add]; abel
              _ = 0 := by rw [hu₃, hv₃, add_zero]
        | htmul a₃ c₃ =>
          simp only [affineTmul_mul]
          have hc1 : c₁ * (c₂ * c₃) = c₁ * c₂ * c₃ := (mul_assoc c₁ c₂ c₃).symm
          have hc2 : c₂ * (c₁ * c₃) = c₁ * c₂ * c₃ := by rw [← mul_assoc, mul_comm c₂ c₁]
          rw [hc1, hc2, ← affineTmul_add_left, ← affineTmul_add_left,
            IsAntiLeibniz.anti_leibniz a₁ a₂ a₃, affineTmul_zero_left]

/-- Affinization of a finite-dimensional anti-Leibniz algebra $A$ by a $\mathbb{Z}$-graded
commutative algebra $C$ produces a $\mathbb{Z}$-graded anti-Leibniz algebra. -/
noncomputable def affineZGradedAntiLeibnizAlgebra {k A C : Type*} [Field k] [AntiLeibnizRing A]
    [AntiLeibnizAlgebra k A] [FiniteDimensional k A] [NonUnitalCommRing C] [Module k C]
    [IsScalarTower k C C] [SMulCommClass k C C] (GC : ZGradedCommAlgebra k C) :
    ZGradedAntiLeibnizAlgebra k (AffineAlg k A C) where
  toZGradedSpace := affineGrading A GC.toZGradedSpace
  isAntiLeibniz := inferInstance
  mul_mem := isGradedMul_affineGrading A GC.toZGradedSpace GC.mul_mem

/-- Constant-term $k$-linear functional $p \mapsto p_0$ on `LaurentPolynomial k`. -/
noncomputable def laurentCoeffZeroLin (k : Type*) [Semiring k] : LaurentPolynomial k →ₗ[k] k :=
  (Finsupp.lapply (R := k) (0 : ℤ)).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- Evaluation of `laurentCoeffZeroLin`. -/
@[simp, grind =] theorem laurentCoeffZeroLin_apply {k : Type*} [Semiring k]
    (p : LaurentPolynomial k) : laurentCoeffZeroLin k p = p.coeff 0 := rfl

/-- Over `LaurentPolynomial k`, $A \otimes_k k[\mathbb{t}, \mathbb{t}^{-1}]$ is an anti-Leibniz
algebra if and only if $A$ is an anti-Leibniz algebra. -/
theorem isAntiLeibniz_affine_laurent_iff {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] :
    IsAntiLeibniz (AffineAlg k A (LaurentPolynomial k)) ↔ IsAntiLeibniz A := by
  refine ⟨fun h ↦ ⟨fun a₁ a₂ a₃ ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have h1 := h.anti_leibniz (affineTmul k a₁ 1) (affineTmul k a₂ 1) (affineTmul k a₃ 1)
  simp only [affineTmul_mul, mul_one, ← affineTmul_add_left] at h1
  let π : AffineAlg k A (LaurentPolynomial k) →ₗ[k] A :=
    (TensorProduct.rid k A).toLinearMap.comp
      (((laurentCoeffZeroLin k).lTensor A).comp (BilAlg.toVal _).toLinearMap)
  simpa [π, affineTmul, ← LaurentPolynomial.T_zero] using congrArg π h1

/-- Over `LaurentPolynomial k`, a finite-dimensional non-unital non-associative $k$-algebra $A$
makes `AffineAlg k A (LaurentPolynomial k)` a $\mathbb{Z}$-graded anti-Leibniz algebra if and only
if $A$ is an anti-Leibniz algebra. -/
theorem isZGradedAntiLeibnizAlgebra_affine_laurent_iff {k A : Type*} [Field k]
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    [FiniteDimensional k A] :
    IsZGradedAntiLeibnizAlgebra (affineGrading A (laurentGrading k)) ↔ IsAntiLeibniz A :=
  ⟨fun h ↦ isAntiLeibniz_affine_laurent_iff.mp h.1,
   fun h ↦ ⟨isAntiLeibniz_affine_laurent_iff.mpr h,
     isGradedMul_affineGrading A (laurentGrading k) (laurentZGradedCommAlgebra k).mul_mem⟩⟩

end Papers.arxiv_2412_20028
