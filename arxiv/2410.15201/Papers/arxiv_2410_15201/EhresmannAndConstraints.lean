module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyue Wang, Anthony Bloch, "Learning
   Nonholonomic Dynamics with Constraint Discovery", arXiv:2410.15201 (v1),
   https://arxiv.org/abs/2410.15201. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Ehresmann Connections, Block Projectors, and Nonholonomic Constraints

This module formalizes the geometric setup of Sections 2 and 3.1–3.2 of Baiyue Wang and Anthony
Bloch, *Learning Nonholonomic Dynamics with Constraint Discovery* (`arXiv:2410.15201`):

* Linear velocity constraints and nonholonomic (non-integrable) constraints (`def:nhc-constraint`).
* Non-integrability of the rolling disk velocity constraint (`eq:constraint`) when `R ≠ 0`, proved
  both for arbitrary `C¹` candidate first integrals on open sets and via non-involutivity of the
  constraint distribution in `TauCeti.IsInvolutiveDistributionOn`, together with integrability when
  `R = 0`.
* Ehresmann connections on smooth manifolds as vertical-valued tangent projections
  (`IsEhresmannConnection`), their complementary horizontal lifts (`horizontalLiftMap`), the
  horizontal-vertical splitting `T_q Q = H_q ⊕ V_q`, and instantiation on product manifolds
  `Q_r × Q_s`.
* Block-matrix Ehresmann connections `connectionBlockMatrix` and `horizontalBlockMatrix`, proving
  idempotence, mutual kernel annihilation, column-space representation of `H_q`, and uniqueness of
  the normalized reduced row echelon form under an invertible vertical block (`prop:Ahor`).

## Main declarations

* `Papers.«arxiv-2410.15201».IsEhresmannConnection`: Ehresmann connection on a bundle projection.
* `Papers.«arxiv-2410.15201».horizontalLiftMap`: the horizontal lift projection `id - A`.
* `Papers.«arxiv-2410.15201».prodEhresmannConnection`: coordinate Ehresmann connection on
  `Q_r × Q_s`.
* `Papers.«arxiv-2410.15201».connectionBlockMatrix`,
  `Papers.«arxiv-2410.15201».horizontalBlockMatrix`: block-matrix connection and horizontal lift.
* `Papers.«arxiv-2410.15201».unique_rref_block_of_same_ker`: uniqueness of the normalized block
  form (`prop:Ahor`).
* `Papers.«arxiv-2410.15201».rollingDiskConstraint`: the rolling disk constraint matrix.
* `Papers.«arxiv-2410.15201».not_isIntegrableConstraintAt_rollingDisk`: non-integrability for
  `R ≠ 0`.
* `Papers.«arxiv-2410.15201».not_isInvolutiveDistributionOn_rollingDisk`: non-involutivity of the
  rolling disk distribution for `R ≠ 0`.

## Source correspondence

* `main.tex:78-86` (`def:nhc-constraint`): linear velocity constraints and non-integrability.
* `main.tex:89-99` (`eq:constraint`): rolling disk constraint matrix and non-integrability.
* `main.tex:111-138` (`eq:A(vq)`, `eq:hor`): Ehresmann connections and horizontal lifts.
* `main.tex:143-188` (`eq:Hq`, `prop:Ahor`): block-matrix representation and uniqueness.

## Formalization notes

Routine non-degeneracy assumptions such as `R ≠ 0` for non-integrability and invertibility of the
vertical block in `prop:Ahor` (3) are made explicit.
-/

@[expose] public section

namespace Papers.arxiv_2410_15201

open Bundle ContinuousLinearMap Manifold Matrix Set TauCeti VectorField
open scoped ContDiff Manifold Topology

/-! ### Ehresmann Connections on Manifolds -/

section Ehresmann

variable {EB HB Q EB' HB' B : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IQ : ModelWithCorners ℝ EB HB} [TopologicalSpace Q] [ChartedSpace HB Q]
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  {IB : ModelWithCorners ℝ EB' HB'} [TopologicalSpace B] [ChartedSpace HB' B]

/-- The vertical tangent space at `q : Q` of a map `p : Q → B`, defined as `ker (dp_q)`. -/
noncomputable def verticalSpace (IQ : ModelWithCorners ℝ EB HB)
    (IB : ModelWithCorners ℝ EB' HB') (p : Q → B) (q : Q) :
    Submodule ℝ (TangentSpace IQ q) :=
  (mfderiv IQ IB p q).ker

theorem verticalSpace_def (p : Q → B) (q : Q) :
    verticalSpace IQ IB p q = (mfderiv IQ IB p q).ker :=
  rfl

@[simp]
theorem mem_verticalSpace_iff {p : Q → B} {q : Q} {v : TangentSpace IQ q} :
    v ∈ verticalSpace IQ IB p q ↔ mfderiv IQ IB p q v = 0 :=
  Iff.rfl

/-- An **Ehresmann connection** on a map `p : Q → B` is a family of continuous linear endomorphisms
`A q : T_q Q →L[ℝ] T_q Q` taking values in the vertical space `V_q = ker (dp_q)` and acting as
the identity on `V_q`. -/
structure IsEhresmannConnection (IQ : ModelWithCorners ℝ EB HB)
    (IB : ModelWithCorners ℝ EB' HB') (p : Q → B)
    (A : ∀ q : Q, TangentSpace IQ q →L[ℝ] TangentSpace IQ q) : Prop where
  /-- `A q` maps every tangent vector into the vertical space `ker (dp_q)`. -/
  mem_vertical : ∀ (q : Q) (v : TangentSpace IQ q), A q v ∈ verticalSpace IQ IB p q
  /-- `A q` restricts to the identity on the vertical space `ker (dp_q)`. -/
  apply_eq_self : ∀ (q : Q) {v : TangentSpace IQ q}, v ∈ verticalSpace IQ IB p q → A q v = v

/-- The **horizontal lift projection** `hor_q = id - A_q` associated with a connection `A`. -/
noncomputable def horizontalLiftMap
    (A : ∀ q : Q, TangentSpace IQ q →L[ℝ] TangentSpace IQ q) (q : Q) :
    TangentSpace IQ q →L[ℝ] TangentSpace IQ q :=
  ContinuousLinearMap.id ℝ (TangentSpace IQ q) - A q

theorem horizontalLiftMap_apply
    (A : ∀ q : Q, TangentSpace IQ q →L[ℝ] TangentSpace IQ q) (q : Q)
    (v : TangentSpace IQ q) :
    horizontalLiftMap A q v = v - A q v :=
  rfl

/-- The **horizontal space** `H_q = ker (A_q)` of an Ehresmann connection. -/
noncomputable def horizontalSpace
    (A : ∀ q : Q, TangentSpace IQ q →L[ℝ] TangentSpace IQ q) (q : Q) :
    Submodule ℝ (TangentSpace IQ q) :=
  (A q).ker

@[simp]
theorem mem_horizontalSpace_iff
    {A : ∀ q : Q, TangentSpace IQ q →L[ℝ] TangentSpace IQ q} {q : Q}
    {v : TangentSpace IQ q} :
    v ∈ horizontalSpace A q ↔ A q v = 0 :=
  Iff.rfl

namespace IsEhresmannConnection

variable {p : Q → B} {A : ∀ q : Q, TangentSpace IQ q →L[ℝ] TangentSpace IQ q}

/-- Every Ehresmann connection is idempotent: `A_q ∘ A_q = A_q`. -/
theorem comp_self (hA : IsEhresmannConnection IQ IB p A) (q : Q) :
    (A q).comp (A q) = A q := by
  ext v
  exact hA.apply_eq_self q (hA.mem_vertical q v)

/-- Pointwise idempotence: `A_q (A_q v) = A_q v`. -/
theorem apply_apply (hA : IsEhresmannConnection IQ IB p A) (q : Q)
    (v : TangentSpace IQ q) :
    A q (A q v) = A q v :=
  DFunLike.congr_fun (hA.comp_self q) v

/-- The horizontal lift map `hor_q = id - A_q` is idempotent: `hor_q ∘ hor_q = hor_q`. -/
theorem horizontalLiftMap_comp_self (hA : IsEhresmannConnection IQ IB p A) (q : Q) :
    (horizontalLiftMap A q).comp (horizontalLiftMap A q) = horizontalLiftMap A q := by
  ext v
  simp [horizontalLiftMap_apply, hA.apply_apply q v]

/-- `A_q` annihilates the image of `hor_q`: `A_q ∘ hor_q = 0`. -/
theorem comp_horizontalLiftMap (hA : IsEhresmannConnection IQ IB p A) (q : Q) :
    (A q).comp (horizontalLiftMap A q) = 0 := by
  ext v
  simp [horizontalLiftMap_apply, hA.apply_apply q v]

/-- `hor_q` annihilates the image of `A_q`: `hor_q ∘ A_q = 0`. -/
theorem horizontalLiftMap_comp (hA : IsEhresmannConnection IQ IB p A) (q : Q) :
    (horizontalLiftMap A q).comp (A q) = 0 := by
  ext v
  simp [horizontalLiftMap_apply, hA.apply_apply q v]

/-- The image of `A_q` is the vertical space `ker (dp_q)`. -/
theorem range_eq_vertical (hA : IsEhresmannConnection IQ IB p A) (q : Q) :
    LinearMap.range (A q).toLinearMap = verticalSpace IQ IB p q := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact hA.mem_vertical q v
  · intro v hv
    exact ⟨v, hA.apply_eq_self q hv⟩

/-- The image of `hor_q` is the horizontal space `ker (A_q)`. -/
theorem range_horizontalLiftMap_eq_horizontal (hA : IsEhresmannConnection IQ IB p A) (q : Q) :
    LinearMap.range (horizontalLiftMap A q).toLinearMap = horizontalSpace A q := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [mem_horizontalSpace_iff]
    exact DFunLike.congr_fun (hA.comp_horizontalLiftMap q) v
  · intro v hv
    refine ⟨v, ?_⟩
    rw [mem_horizontalSpace_iff] at hv
    simp [horizontalLiftMap_apply, hv]

/-- The kernel of `hor_q` is the vertical space `ker (dp_q)`. -/
theorem ker_horizontalLiftMap_eq_vertical (hA : IsEhresmannConnection IQ IB p A) (q : Q) :
    (horizontalLiftMap A q).ker = verticalSpace IQ IB p q := by
  ext v
  change horizontalLiftMap A q v = 0 ↔ v ∈ verticalSpace IQ IB p q
  rw [horizontalLiftMap_apply, sub_eq_zero]
  constructor
  · intro hv
    rw [hv]
    exact hA.mem_vertical q v
  · intro hv
    exact (hA.apply_eq_self q hv).symm

/-- `T_q Q` splits as the direct sum `H_q ⊕ V_q` of the horizontal and vertical spaces. -/
theorem isCompl_horizontal_vertical (hA : IsEhresmannConnection IQ IB p A) (q : Q) :
    IsCompl (horizontalSpace A q) (verticalSpace IQ IB p q) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, mem_horizontalSpace_iff, Submodule.mem_bot]
    constructor
    · rintro ⟨hvH, hvV⟩
      have hself := hA.apply_eq_self q hvV
      rw [hvH] at hself
      exact hself.symm
    · rintro rfl
      simp
  · rw [codisjoint_iff]
    ext v
    simp only [Submodule.mem_top, iff_true, Submodule.mem_sup]
    refine ⟨horizontalLiftMap A q v, ?_, A q v, hA.mem_vertical q v, ?_⟩
    · rw [mem_horizontalSpace_iff]
      exact DFunLike.congr_fun (hA.comp_horizontalLiftMap q) v
    · simp [horizontalLiftMap_apply]

/-- For a vertical vector `v ∈ V_q`, `dp_q v = 0`, while `dp_q (hor_q v) = dp_q v`. -/
@[simp]
theorem mfderiv_horizontalLiftMap (hA : IsEhresmannConnection IQ IB p A) (q : Q)
    (v : TangentSpace IQ q) :
    mfderiv IQ IB p q (horizontalLiftMap A q v) = mfderiv IQ IB p q v := by
  rw [horizontalLiftMap_apply, map_sub]
  have hv : mfderiv IQ IB p q (A q v) = 0 := hA.mem_vertical q v
  rw [hv, sub_zero]

end IsEhresmannConnection

/-! #### Product-manifold Ehresmann connection (`Q = Q_r × Q_s`, `eq:A(vq)` and `eq:hor`) -/

section ProductConnection

variable {Er Hr Qr Es Hs Qs : Type*}
  [NormedAddCommGroup Er] [NormedSpace ℝ Er] [TopologicalSpace Hr]
  {Ir : ModelWithCorners ℝ Er Hr} [TopologicalSpace Qr] [ChartedSpace Hr Qr]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es] [TopologicalSpace Hs]
  {Is : ModelWithCorners ℝ Es Hs} [TopologicalSpace Qs] [ChartedSpace Hs Qs]

/-- Local coordinate form of an Ehresmann connection on a product manifold `Q_r × Q_s` over
`Q_r`, induced by a fiberwise linear map `𝒜 q : T_r Q_r →L[ℝ] T_s Q_s`:
`A_q (ṙ, ṡ) = (0, ṡ + 𝒜_q ṙ)` (`eq:A(vq)`). -/
noncomputable def prodEhresmannConnection
    (𝒜 : ∀ q : Qr × Qs, TangentSpace Ir q.1 →L[ℝ] TangentSpace Is q.2)
    (q : Qr × Qs) :
    TangentSpace (Ir.prod Is) q →L[ℝ] TangentSpace (Ir.prod Is) q :=
  ((0 : TangentSpace Ir q.1 × TangentSpace Is q.2 →L[ℝ] TangentSpace Ir q.1)).prod
    ((ContinuousLinearMap.snd ℝ (TangentSpace Ir q.1) (TangentSpace Is q.2)) +
      (𝒜 q).comp
        (ContinuousLinearMap.fst ℝ (TangentSpace Ir q.1) (TangentSpace Is q.2)))

@[simp]
theorem prodEhresmannConnection_apply
    (𝒜 : ∀ q : Qr × Qs, TangentSpace Ir q.1 →L[ℝ] TangentSpace Is q.2)
    (q : Qr × Qs) (v : TangentSpace Ir q.1 × TangentSpace Is q.2) :
    prodEhresmannConnection (Ir := Ir) (Is := Is) 𝒜 q v =
      (0, v.2 + 𝒜 q v.1) :=
  rfl

/-- On `Q_r × Q_s`, the coordinate map `prodEhresmannConnection 𝒜` is an Ehresmann connection for
the base projection `Prod.fst : Q_r × Qs → Q_r`. -/
theorem isEhresmannConnection_prodEhresmannConnection
    (𝒜 : ∀ q : Qr × Qs, TangentSpace Ir q.1 →L[ℝ] TangentSpace Is q.2) :
    IsEhresmannConnection (Ir.prod Is) Ir (@Prod.fst Qr Qs)
      (prodEhresmannConnection (Ir := Ir) (Is := Is) 𝒜) where
  mem_vertical q v := by
    rw [mem_verticalSpace_iff, mfderiv_fst]
    rfl
  apply_eq_self q v hv := by
    rw [mem_verticalSpace_iff, mfderiv_fst] at hv
    let w : TangentSpace Ir q.1 × TangentSpace Is q.2 := v
    have hv1 : w.1 = 0 := hv
    change (0, w.2 + 𝒜 q w.1) = w
    rw [hv1, map_zero, add_zero]
    exact Prod.ext hv1.symm rfl

/-- The horizontal lift of `(ṙ, ṡ)` under `prodEhresmannConnection 𝒜` is `(ṙ, -𝒜_q ṙ)`
(`eq:hor`). -/
@[simp]
theorem horizontalLiftMap_prodEhresmannConnection
    (𝒜 : ∀ q : Qr × Qs, TangentSpace Ir q.1 →L[ℝ] TangentSpace Is q.2)
    (q : Qr × Qs) (v : TangentSpace Ir q.1 × TangentSpace Is q.2) :
    horizontalLiftMap (prodEhresmannConnection (Ir := Ir) (Is := Is) 𝒜) q v =
      (v.1, -𝒜 q v.1) := by
  change v - (0, v.2 + 𝒜 q v.1) = (v.1, -𝒜 q v.1)
  ext <;> simp [Prod.fst_sub, Prod.snd_sub]

end ProductConnection

end Ehresmann

/-! ### Block-Matrix Connections and `prop:Ahor` (`main.tex:143-188`) -/

section MatrixRepresentation

variable {ιs ιr R : Type*}

section Defs

variable [DecidableEq ιs] [Ring R]

/-- Block-matrix representation of an Ehresmann connection (`main.tex:144`):
`A = [[I_s, 𝒜], [0, 0]]`. -/
def connectionBlockMatrix (𝒜 : Matrix ιs ιr R) : Matrix (ιs ⊕ ιr) (ιs ⊕ ιr) R :=
  Matrix.fromBlocks 1 𝒜 0 0

/-- Block-matrix representation of the horizontal lift map (`main.tex:158`):
`hor = I - A = [[0, -𝒜], [0, I_r]]`. -/
def horizontalBlockMatrix [DecidableEq ιr] (𝒜 : Matrix ιs ιr R) :
    Matrix (ιs ⊕ ιr) (ιs ⊕ ιr) R :=
  1 - connectionBlockMatrix 𝒜

theorem connectionBlockMatrix_def (𝒜 : Matrix ιs ιr R) :
    connectionBlockMatrix 𝒜 = Matrix.fromBlocks 1 𝒜 0 0 :=
  rfl

theorem horizontalBlockMatrix_def [DecidableEq ιr] (𝒜 : Matrix ιs ιr R) :
    horizontalBlockMatrix 𝒜 = 1 - connectionBlockMatrix 𝒜 :=
  rfl

/-- Explicit block form of `hor = [[0, -𝒜], [0, I_r]]`. -/
theorem horizontalBlockMatrix_eq_fromBlocks [DecidableEq ιr] (𝒜 : Matrix ιs ιr R) :
    horizontalBlockMatrix 𝒜 = Matrix.fromBlocks 0 (-𝒜) 0 1 := by
  ext (i | j) (k | l) <;>
    simp [horizontalBlockMatrix_def, connectionBlockMatrix_def, Matrix.fromBlocks,
      Matrix.one_apply]

end Defs

section RingBlock

variable [DecidableEq ιs] [Ring R] [Fintype ιs] [Fintype ιr]

/-- `prop:Ahor` (1a): `A * A = A`. -/
@[simp]
theorem connectionBlockMatrix_mul_self (𝒜 : Matrix ιs ιr R) :
    connectionBlockMatrix 𝒜 * connectionBlockMatrix 𝒜 = connectionBlockMatrix 𝒜 := by
  simp [connectionBlockMatrix_def, Matrix.fromBlocks_multiply]

/-- `prop:Ahor` (1b): `hor * hor = hor`. -/
@[simp]
theorem horizontalBlockMatrix_mul_self [DecidableEq ιr] (𝒜 : Matrix ιs ιr R) :
    horizontalBlockMatrix 𝒜 * horizontalBlockMatrix 𝒜 = horizontalBlockMatrix 𝒜 := by
  simp [horizontalBlockMatrix_eq_fromBlocks, Matrix.fromBlocks_multiply]

/-- `prop:Ahor` (2a): `A * hor = 0`. -/
@[simp]
theorem connectionBlockMatrix_mul_horizontalBlockMatrix [DecidableEq ιr] (𝒜 : Matrix ιs ιr R) :
    connectionBlockMatrix 𝒜 * horizontalBlockMatrix 𝒜 = 0 := by
  simp [connectionBlockMatrix_def, horizontalBlockMatrix_eq_fromBlocks, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_zero]

/-- `prop:Ahor` (2b): `hor * A = 0`. -/
@[simp]
theorem horizontalBlockMatrix_mul_connectionBlockMatrix [DecidableEq ιr] (𝒜 : Matrix ιs ιr R) :
    horizontalBlockMatrix 𝒜 * connectionBlockMatrix 𝒜 = 0 := by
  simp [connectionBlockMatrix_def, horizontalBlockMatrix_eq_fromBlocks, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_zero]

/-- Action of `A` on a block velocity `[ds, dr]^T` (`main.tex:151`):
`A *ᵥ [ds, dr] = [ds + 𝒜 *ᵥ dr, 0]`. -/
theorem connectionBlockMatrix_mulVec (𝒜 : Matrix ιs ιr R) (ds : ιs → R) (dr : ιr → R) :
    connectionBlockMatrix 𝒜 *ᵥ Sum.elim ds dr = Sum.elim (ds + 𝒜 *ᵥ dr) 0 := by
  ext x
  cases x with
  | inl i => simp [connectionBlockMatrix_def, Matrix.fromBlocks_mulVec]
  | inr j => simp [connectionBlockMatrix_def, Matrix.fromBlocks_mulVec]

/-- Action of `hor` on a block velocity `[ds, dr]^T` (`main.tex:165`):
`hor *ᵥ [ds, dr] = [-𝒜 *ᵥ dr, dr]`. -/
theorem horizontalBlockMatrix_mulVec [DecidableEq ιr] (𝒜 : Matrix ιs ιr R)
    (ds : ιs → R) (dr : ιr → R) :
    horizontalBlockMatrix 𝒜 *ᵥ Sum.elim ds dr = Sum.elim (-(𝒜 *ᵥ dr)) dr := by
  ext x
  cases x with
  | inl i => simp [horizontalBlockMatrix_eq_fromBlocks, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
  | inr j => simp [horizontalBlockMatrix_eq_fromBlocks, Matrix.fromBlocks_mulVec]

/-- Characterization of `H_q = ker A = Col [[-𝒜], [I_r]]` (`eq:Hq`, `main.tex:176`). -/
theorem connectionBlockMatrix_mulVec_eq_zero_iff (𝒜 : Matrix ιs ιr R) (v : ιs ⊕ ιr → R) :
    connectionBlockMatrix 𝒜 *ᵥ v = 0 ↔
      ∃ dr : ιr → R, v = Sum.elim (-(𝒜 *ᵥ dr)) dr := by
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    ext x; cases x <;> rfl
  constructor
  · intro h
    refine ⟨v ∘ Sum.inr, ?_⟩
    rw [hv, connectionBlockMatrix_mulVec] at h
    have hfst : v ∘ Sum.inl + 𝒜 *ᵥ (v ∘ Sum.inr) = 0 := by
      ext i
      simpa using congr_fun h (Sum.inl i)
    have hneg : v ∘ Sum.inl = -(𝒜 *ᵥ (v ∘ Sum.inr)) := eq_neg_of_add_eq_zero_left hfst
    ext x
    cases x with
    | inl i => exact congr_fun hneg i
    | inr j => rfl
  · rintro ⟨dr, rfl⟩
    rw [connectionBlockMatrix_mulVec]
    ext x
    cases x with
    | inl i => simp
    | inr j => rfl

/-- The horizontal matrix `hor` maps onto `ker A`, equivalently `v ∈ ker A ↔ ∃ w, hor *ᵥ w = v`. -/
theorem mem_ker_connectionBlockMatrix_iff_mem_range_horizontal [DecidableEq ιr]
    (𝒜 : Matrix ιs ιr R) (v : ιs ⊕ ιr → R) :
    connectionBlockMatrix 𝒜 *ᵥ v = 0 ↔ ∃ w : ιs ⊕ ιr → R, horizontalBlockMatrix 𝒜 *ᵥ w = v := by
  rw [connectionBlockMatrix_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨dr, rfl⟩
    refine ⟨Sum.elim 0 dr, ?_⟩
    exact horizontalBlockMatrix_mulVec 𝒜 0 dr
  · rintro ⟨w, rfl⟩
    refine ⟨w ∘ Sum.inr, ?_⟩
    have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      ext x; cases x <;> rfl
    conv_lhs => rw [hw, horizontalBlockMatrix_mulVec]

end RingBlock

section RREFUniqueness

/-- Horizontal concatenation `[B | C]` of an `s × s` block `B` and an `s × r` block `C`. -/
def blockRowMatrix (B : Matrix ιs ιs R) (C : Matrix ιs ιr R) : Matrix ιs (ιs ⊕ ιr) R :=
  Matrix.of fun i ↦ Sum.elim (B i) (C i)

theorem blockRowMatrix_def (B : Matrix ιs ιs R) (C : Matrix ιs ιr R) :
    blockRowMatrix B C = Matrix.of fun i ↦ Sum.elim (B i) (C i) :=
  rfl

/-- Left multiplication of `[B | C]` by `B⁻¹` yields the normalized constraint matrix
`[I_s | B⁻¹ * C]`. -/
theorem inv_mul_blockRowMatrix_eq [DecidableEq ιs] [Fintype ιs] [CommRing R]
    (B : Matrix ιs ιs R) (C : Matrix ιs ιr R) (hB : IsUnit B.det) :
    B⁻¹ * blockRowMatrix B C = blockRowMatrix 1 (B⁻¹ * C) := by
  ext i x
  cases x with
  | inl k =>
    have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
    simpa [blockRowMatrix_def, Matrix.mul_apply] using congr_fun (congr_fun hinv i) k
  | inr k =>
    simp [blockRowMatrix_def, Matrix.mul_apply]

/-- `prop:Ahor` (3), kernel equivalence: if the vertical `s × s` block `B` of `a = [B | C]` is
invertible, then the constraint `a *ᵥ v = 0` cuts out the same horizontal subspace `H_q` as the
canonical connection `connectionBlockMatrix (B⁻¹ * C)`. -/
theorem blockRowMatrix_mulVec_eq_zero_iff [DecidableEq ιs] [Fintype ιs] [Fintype ιr] [CommRing R]
    (B : Matrix ιs ιs R) (C : Matrix ιs ιr R)
    (hB : IsUnit B.det) (v : ιs ⊕ ιr → R) :
    blockRowMatrix B C *ᵥ v = 0 ↔
      connectionBlockMatrix (B⁻¹ * C) *ᵥ v = 0 := by
  have h1 : blockRowMatrix B C *ᵥ v = 0 ↔
      blockRowMatrix (1 : Matrix ιs ιs R) (B⁻¹ * C) *ᵥ v = 0 := by
    constructor
    · intro h
      rw [← inv_mul_blockRowMatrix_eq B C hB, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    · intro h
      have hmul : B * (B⁻¹ * blockRowMatrix B C) = blockRowMatrix B C := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB, Matrix.one_mul]
      rw [← hmul, inv_mul_blockRowMatrix_eq B C hB, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [h1]
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext x; cases x <;> rfl
  conv_lhs => rw [hv]
  conv_rhs => rw [hv, connectionBlockMatrix_mulVec]
  have hL : blockRowMatrix (1 : Matrix ιs ιs R) (B⁻¹ * C) *ᵥ
      Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) =
      v ∘ Sum.inl + (B⁻¹ * C) *ᵥ (v ∘ Sum.inr) := by
    ext i
    simp [blockRowMatrix_def, Matrix.mulVec, dotProduct, Matrix.one_apply, Fintype.sum_sum_type]
  rw [hL]
  constructor
  · intro h
    ext x
    cases x with
    | inl i => exact congr_fun h i
    | inr j => rfl
  · intro h
    ext i
    exact congr_fun h (Sum.inl i)

/-- `prop:Ahor` (3), uniqueness of normalized block form: if two normalized block constraints
`[I_s | 𝒜₁]` and `[I_s | 𝒜₂]` define the same horizontal kernel `H_q`, then `𝒜₁ = 𝒜₂` (and hence
the connection matrix `A` and horizontal lift matrix `hor` are uniquely determined). -/
theorem unique_rref_block_of_same_ker [DecidableEq ιs] [Fintype ιs] [Fintype ιr] [CommRing R]
    {𝒜₁ 𝒜₂ : Matrix ιs ιr R}
    (hker : ∀ v : ιs ⊕ ιr → R,
      connectionBlockMatrix 𝒜₁ *ᵥ v = 0 ↔ connectionBlockMatrix 𝒜₂ *ᵥ v = 0) :
    𝒜₁ = 𝒜₂ := by
  classical
  ext i j
  let ej : ιr → R := Pi.single j 1
  let v : ιs ⊕ ιr → R := Sum.elim (-(𝒜₁ *ᵥ ej)) ej
  have hv1 : connectionBlockMatrix 𝒜₁ *ᵥ v = 0 := by
    rw [connectionBlockMatrix_mulVec_eq_zero_iff]
    exact ⟨ej, rfl⟩
  have hv2 : connectionBlockMatrix 𝒜₂ *ᵥ v = 0 := (hker v).mp hv1
  rw [connectionBlockMatrix_mulVec] at hv2
  have hsum := congr_fun hv2 (Sum.inl i)
  simp only [Sum.elim_inl, Pi.add_apply, Pi.zero_apply] at hsum
  have hcol : ∀ (M : Matrix ιs ιr R), (M *ᵥ ej) i = M i j := by
    intro M
    simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hneg : (-(𝒜₁ *ᵥ ej)) i = -(𝒜₁ i j) := by
    rw [Pi.neg_apply, hcol 𝒜₁]
  rw [hneg, hcol 𝒜₂] at hsum
  exact eq_of_neg_add_eq_zero hsum

/-- Invertibility of the vertical `s × s` block is necessary for the `[I_s | 𝒜]` block form:
for `a = [0 | 1]` on `Fin 1 ⊕ Fin 1`, no `𝒜 : Matrix (Fin 1) (Fin 1) ℝ` satisfies
`ker a = ker (connectionBlockMatrix 𝒜)`. -/
theorem not_exists_connectionBlockMatrix_of_singular_vertical :
    ¬ ∃ 𝒜 : Matrix (Fin 1) (Fin 1) ℝ,
      ∀ v : Fin 1 ⊕ Fin 1 → ℝ,
        blockRowMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = 0 ↔
          connectionBlockMatrix 𝒜 *ᵥ v = 0 := by
  rintro ⟨𝒜, h𝒜⟩
  have h0 : blockRowMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
      Sum.elim (1 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = 0 := by
    ext i
    simp [blockRowMatrix_def, Matrix.mulVec, dotProduct]
  have h1 := (h𝒜 (Sum.elim 1 0)).mp h0
  rw [connectionBlockMatrix_mulVec] at h1
  have hcontra := congr_fun h1 (Sum.inl 0)
  simp at hcontra

end RREFUniqueness

end MatrixRepresentation

/-! ### Nonholonomic Constraints and Rolling Disk (`def:nhc-constraint`, `eq:constraint`) -/

section NonholonomicConstraints

/-- A linear velocity constraint `a(q) q̇ = 0` on `U ⊆ Fin n → ℝ` is **integrable (holonomic)**
on `U` if there exists a `C¹` function `h : (Fin n → ℝ) → ℝ` on `U` with nonvanishing differential
somewhere on `U` whose differential annihilates `ker (a q)` at every `q ∈ U` (`def:nhc-constraint`,
`main.tex:78-86`). -/
def IsIntegrableConstraintOn (n m : ℕ) (U : Set (Fin n → ℝ))
    (a : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ h : (Fin n → ℝ) → ℝ,
    ContDiffOn ℝ 1 h U ∧
    (∃ q ∈ U, fderiv ℝ h q ≠ 0) ∧
    ∀ q ∈ U, ∀ v : Fin n → ℝ, a q *ᵥ v = 0 → fderiv ℝ h q v = 0

/-- A linear velocity constraint `a(q) q̇ = 0` is **nonholonomic (non-integrable)** on `U` when it
is not integrable on `U`. -/
def IsNonholonomicConstraintOn (n m : ℕ) (U : Set (Fin n → ℝ))
    (a : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ¬ IsIntegrableConstraintOn n m U a

theorem isNonholonomicConstraintOn_iff (n m : ℕ) (U : Set (Fin n → ℝ))
    (a : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) :
    IsNonholonomicConstraintOn n m U a ↔ ¬ IsIntegrableConstraintOn n m U a :=
  Iff.rfl

/-- Rolling disk velocity constraint matrix `a(q)` (`eq:constraint`, `main.tex:91-94`) on
coordinates `q = (θ, φ, x, y) : Fin 4 → ℝ`:
`[[-R cos φ, 0, 1, 0], [-R sin φ, 0, 0, 1]]`. -/
noncomputable def rollingDiskConstraint (R : ℝ) (q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -R * Real.cos (q 1)
    | 0, 1 => 0
    | 0, 2 => 1
    | 0, 3 => 0
    | 1, 0 => -R * Real.sin (q 1)
    | 1, 1 => 0
    | 1, 2 => 0
    | 1, 3 => 1

/-- The rolling disk horizontal lift vector field `u₁(q) = ∂_θ + R cos φ ∂_x + R sin φ ∂_y`
(`appendices.tex:103`). -/
noncomputable def rollingDiskHorizontalVec (R : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, 0, R * Real.cos (q 1), R * Real.sin (q 1)]

theorem rollingDiskHorizontalVec_def (R : ℝ) (q : Fin 4 → ℝ) :
    rollingDiskHorizontalVec R q = ![1, 0, R * Real.cos (q 1), R * Real.sin (q 1)] :=
  rfl

/-- The rolling disk heading direction vector field `u_φ = ∂_φ`. -/
def rollingDiskHeadingVec (_q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 1, 0, 0]

theorem rollingDiskConstraint_mulVec_horizontalVec (R : ℝ) (q : Fin 4 → ℝ) :
    rollingDiskConstraint R q *ᵥ rollingDiskHorizontalVec R q = 0 := by
  ext i
  fin_cases i <;>
    simp [rollingDiskConstraint, rollingDiskHorizontalVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

theorem rollingDiskConstraint_mulVec_headingVec (R : ℝ) (q : Fin 4 → ℝ) :
    rollingDiskConstraint R q *ᵥ rollingDiskHeadingVec q = 0 := by
  ext i
  fin_cases i <;>
    simp [rollingDiskConstraint, rollingDiskHeadingVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

/-- Characterization of `ker (rollingDiskConstraint R q)`: a velocity `(θ̇, φ̇, ẋ, ẏ)` satisfies
the rolling disk constraint iff `ẋ = R cos φ · θ̇` and `ẏ = R sin φ · θ̇`. -/
theorem rollingDiskConstraint_mulVec_eq_zero_iff (R : ℝ) (q v : Fin 4 → ℝ) :
    rollingDiskConstraint R q *ᵥ v = 0 ↔
      v 2 = R * Real.cos (q 1) * v 0 ∧ v 3 = R * Real.sin (q 1) * v 0 := by
  constructor
  · intro hv
    have h0 := congr_fun hv 0
    have h1 := congr_fun hv 1
    simp only [rollingDiskConstraint, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_four, Fin.isValue, Pi.zero_apply] at h0 h1
    constructor <;> linarith
  · rintro ⟨hv2, hv3⟩
    ext i
    fin_cases i <;>
      simp [rollingDiskConstraint, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2, hv3]

private def coordBasisVec (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1

private theorem fderiv_apply_eq_sum_partials (f : (Fin 4 → ℝ) → ℝ) (q v : Fin 4 → ℝ) :
    fderiv ℝ f q v = ∑ i : Fin 4, v i * fderiv ℝ f q (coordBasisVec i) := by
  have hv : v = ∑ i : Fin 4, v i • coordBasisVec i := by
    ext j
    simp [coordBasisVec, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private theorem hasDerivAt_coordShift (f : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) (i : Fin 4)
    {t : ℝ} (hf : DifferentiableAt ℝ f (q + t • coordBasisVec i)) :
    HasDerivAt (fun s : ℝ ↦ f (q + s • coordBasisVec i))
      (fderiv ℝ f (q + t • coordBasisVec i) (coordBasisVec i)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ q + s • coordBasisVec i) (coordBasisVec i) t := by
    simpa using (hasDerivAt_id t).smul_const (coordBasisVec i) |>.const_add q
  exact hf.hasFDerivAt.comp_hasDerivAt t hlin

/-- If `f : (Fin 4 → ℝ) → ℝ` is `C¹` on an open set `U` and its differential annihilates the
rolling disk constraint kernel on `U`, and `R ≠ 0`, then `fderiv ℝ f q = 0` at every `q ∈ U`. -/
theorem fderiv_eq_zero_of_annihilates_rollingDisk {R : ℝ} (hR : R ≠ 0)
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hann : ∀ q ∈ U, ∀ v : Fin 4 → ℝ,
      rollingDiskConstraint R q *ᵥ v = 0 → fderiv ℝ f q v = 0)
    {q : Fin 4 → ℝ} (hq : q ∈ U) :
    fderiv ℝ f q = 0 := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU q hq
  -- Choose `δ ∈ (0, min r (π / 2))` so `q + s • e₁ ∈ U` for `|s| ≤ δ`, with `sin δ ≠ 0`.
  set δ : ℝ := min (r / 2) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by positivity)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_lt_pi : δ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hball : ∀ s : ℝ, |s| ≤ δ → q + s • coordBasisVec 1 ∈ U := by
    intro s hs
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hnorm : ‖coordBasisVec 1‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp [coordBasisVec]
    calc
      |s| * ‖coordBasisVec 1‖ ≤ δ * 1 := mul_le_mul hs hnorm (norm_nonneg _) hδ_pos.le
      _ = δ := mul_one δ
      _ < r := hδ_lt_r
  have hdiffAt : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  -- On `[-δ, δ]`, `s ↦ f (y + s • e₁)` has zero derivative, so `f` is locally independent of `φ`.
  have hshift_eq : ∀ s : ℝ, |s| ≤ δ → ∀ y ∈ Metric.ball q (r / 2),
      f (y + s • coordBasisVec 1) = f y := by
    intro s hs y hy
    have hseg : ∀ t ∈ Set.Icc (min 0 s) (max 0 s), y + t • coordBasisVec 1 ∈ U := by
      intro t ht
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm]
      have hnorm : ‖coordBasisVec 1‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
        fin_cases i <;> simp [coordBasisVec]
      have ht_abs : |t| ≤ δ := by
        rw [abs_le]
        have h1 : -δ ≤ min 0 s := le_min (neg_nonpos.mpr hδ_pos.le) (abs_le.mp hs).1
        have h2 : max 0 s ≤ δ := max_le hδ_pos.le (abs_le.mp hs).2
        exact ⟨h1.trans ht.1, ht.2.trans h2⟩
      calc
        ‖(y + t • coordBasisVec 1) - q‖ = ‖(y - q) + t • coordBasisVec 1‖ := by ring_nf
        _ ≤ ‖y - q‖ + ‖t • coordBasisVec 1‖ := norm_add_le _ _
        _ < r / 2 + δ := by
          refine add_lt_add_of_lt_of_le (Metric.mem_ball.mp hy) ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul ht_abs hnorm (norm_nonneg _) hδ_pos.le).trans_eq (mul_one δ)
        _ ≤ r / 2 + r / 2 := add_le_add_right (min_le_left _ _) _
        _ = r := add_halves r
    have hderiv0 : ∀ t ∈ Set.Icc (min 0 s) (max 0 s),
        HasDerivAt (fun u : ℝ ↦ f (y + u • coordBasisVec 1)) 0 t := by
      intro t ht
      have hmem := hseg t ht
      have hd := hasDerivAt_coordShift f y 1 (hdiffAt _ hmem)
      have he1_eq : coordBasisVec 1 = rollingDiskHeadingVec (y + t • coordBasisVec 1) := by
        ext i; fin_cases i <;> simp [coordBasisVec, rollingDiskHeadingVec]
      have he1_ker : rollingDiskConstraint R (y + t • coordBasisVec 1) *ᵥ coordBasisVec 1 = 0 := by
        rw [he1_eq]
        exact rollingDiskConstraint_mulVec_headingVec R _
      have hzero := hann _ hmem _ he1_ker
      rwa [hzero] at hd
    have hc : ContinuousOn (fun u : ℝ ↦ f (y + u • coordBasisVec 1))
        (Set.Icc (min 0 s) (max 0 s)) :=
      fun t ht ↦ (hderiv0 t ht).continuousAt.continuousWithinAt
    have hd_on : ∀ t ∈ Set.Ioo (min 0 s) (max 0 s),
        HasDerivAt (fun u : ℝ ↦ f (y + u • coordBasisVec 1)) 0 t :=
      fun t ht ↦ hderiv0 t (Set.Ioo_subset_Icc_self ht)
    have hconst_ab : ∀ a b : ℝ, a ≤ b →
        ContinuousOn (fun u : ℝ ↦ f (y + u • coordBasisVec 1)) (Set.Icc a b) →
        (∀ t ∈ Set.Ioo a b, HasDerivAt (fun u : ℝ ↦ f (y + u • coordBasisVec 1)) 0 t) →
        f (y + b • coordBasisVec 1) = f (y + a • coordBasisVec 1) := by
      intro a b hab hcab hdab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun u : ℝ ↦ f (y + u • coordBasisVec 1)) (fun _ ↦ 0) hlt hcab hdab
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
        have hdiff0 : f (y + b • coordBasisVec 1) - f (y + a • coordBasisVec 1) = 0 := by
          exact (div_eq_zero_iff.mp hslope.symm).resolve_right hba
        exact sub_eq_zero.mp hdiff0
    have hval := hconst_ab (min 0 s) (max 0 s) (min_le_max) hc hd_on
    by_cases hs0 : 0 ≤ s
    · have hmin : min 0 s = 0 := min_eq_left hs0
      have hmax : max 0 s = s := max_eq_right hs0
      rw [hmin, hmax] at hval
      simpa using hval
    · have hs0' : s ≤ 0 := le_of_not_ge hs0
      have hmin : min 0 s = s := min_eq_right hs0'
      have hmax : max 0 s = 0 := max_eq_left hs0'
      rw [hmin, hmax] at hval
      simpa using hval.symm
  -- Hence at `q + s • e₁` (`|s| ≤ δ`), `fderiv ℝ f (q + s • e₁) = fderiv ℝ f q` on `i ≠ 1`!
  have hfderiv_shift : ∀ s : ℝ, |s| ≤ δ → ∀ v : Fin 4 → ℝ, v 1 = 0 →
      fderiv ℝ f (q + s • coordBasisVec 1) v = fderiv ℝ f q v := by
    intro s hs v hv1
    have hev : (fun y : Fin 4 → ℝ ↦ f (y + s • coordBasisVec 1)) =ᶠ[𝓝 q] f := by
      filter_upwards [Metric.ball_mem_nhds q (half_pos hr_pos)] with y hy
      exact hshift_eq s hs y hy
    have hq_mem : q ∈ U := hq
    have hqs_mem : q + s • coordBasisVec 1 ∈ U := hball s hs
    have hL : HasFDerivAt (fun y : Fin 4 → ℝ ↦ f (y + s • coordBasisVec 1))
        (fderiv ℝ f (q + s • coordBasisVec 1)) q := by
      have htrans : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y + s • coordBasisVec 1)
          (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) q :=
        (hasFDerivAt_id q).add_const (s • coordBasisVec 1)
      have hc := (hdiffAt _ hqs_mem).hasFDerivAt.comp q htrans
      rwa [ContinuousLinearMap.comp_id] at hc
    have hR' : HasFDerivAt f (fderiv ℝ f q) q := (hdiffAt _ hq_mem).hasFDerivAt
    have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR'
    exact DFunLike.congr_fun heq v
  -- Evaluate `hann` on `u₁(q + s • e₁)` at `s = 0, δ, -δ`.
  have heq_trig : ∀ s : ℝ, |s| ≤ δ →
      fderiv ℝ f q (coordBasisVec 0) +
        R * Real.cos (q 1 + s) * fderiv ℝ f q (coordBasisVec 2) +
        R * Real.sin (q 1 + s) * fderiv ℝ f q (coordBasisVec 3) = 0 := by
    intro s hs
    have hmem := hball s hs
    have hu := hann (q + s • coordBasisVec 1) hmem
      (rollingDiskHorizontalVec R (q + s • coordBasisVec 1))
      (rollingDiskConstraint_mulVec_horizontalVec R (q + s • coordBasisVec 1))
    have hu1 : (rollingDiskHorizontalVec R (q + s • coordBasisVec 1)) 1 = 0 := rfl
    rw [hfderiv_shift s hs _ hu1, fderiv_apply_eq_sum_partials f q _] at hu
    have hq1 : (q + s • coordBasisVec 1) 1 = q 1 + s := by
      simp [coordBasisVec]
    simp only [rollingDiskHorizontalVec, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, one_mul, zero_mul, add_zero, hq1] at hu
    linarith
  have h0 := heq_trig 0 (by simpa using hδ_pos.le)
  have hp := heq_trig δ (by rw [abs_of_pos hδ_pos])
  have hm := heq_trig (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])
  set p0 := fderiv ℝ f q (coordBasisVec 0)
  set p2 := fderiv ℝ f q (coordBasisVec 2)
  set p3 := fderiv ℝ f q (coordBasisVec 3)
  have hsin_ne : Real.sin δ ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hδ_pos (hδ_lt_pi.trans (by linarith [Real.pi_pos])))
  have hcos_lt : Real.cos δ < 1 := by
    have hcos_pos : 0 < δ := hδ_pos
    have hle : δ < Real.pi := hδ_lt_pi.trans (by linarith [Real.pi_pos])
    exact (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hcos_pos.le, hle.le⟩ hcos_pos).trans_eq
      Real.cos_zero
  have hcos_ne : Real.cos δ - 1 ≠ 0 := sub_ne_zero.mpr hcos_lt.ne
  -- From `hp - hm`: `2 * R * sin δ * (-sin φ * p2 + cos φ * p3) = 0`.
  have hcomb1 : R * (-Real.sin (q 1) * p2 + Real.cos (q 1) * p3) = 0 := by
    have hsub : (p0 + R * Real.cos (q 1 + δ) * p2 + R * Real.sin (q 1 + δ) * p3) -
        (p0 + R * Real.cos (q 1 + -δ) * p2 + R * Real.sin (q 1 + -δ) * p3) = 0 := by
      linarith
    have htrig : (p0 + R * Real.cos (q 1 + δ) * p2 + R * Real.sin (q 1 + δ) * p3) -
        (p0 + R * Real.cos (q 1 + -δ) * p2 + R * Real.sin (q 1 + -δ) * p3) =
        2 * Real.sin δ * (R * (-Real.sin (q 1) * p2 + Real.cos (q 1) * p3)) := by
      rw [Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add, Real.cos_neg, Real.sin_neg]
      ring
    rw [htrig] at hsub
    exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero hsin_ne)
  -- From `hp + hm - 2 * h0`: `2 * (cos δ - 1) * R * (cos φ * p2 + sin φ * p3) = 0`.
  have hcomb2 : R * (Real.cos (q 1) * p2 + Real.sin (q 1) * p3) = 0 := by
    have hsum : (p0 + R * Real.cos (q 1 + δ) * p2 + R * Real.sin (q 1 + δ) * p3) +
        (p0 + R * Real.cos (q 1 + -δ) * p2 + R * Real.sin (q 1 + -δ) * p3) -
        2 * (p0 + R * Real.cos (q 1 + 0) * p2 + R * Real.sin (q 1 + 0) * p3) = 0 := by
      linarith
    have htrig : (p0 + R * Real.cos (q 1 + δ) * p2 + R * Real.sin (q 1 + δ) * p3) +
        (p0 + R * Real.cos (q 1 + -δ) * p2 + R * Real.sin (q 1 + -δ) * p3) -
        2 * (p0 + R * Real.cos (q 1 + 0) * p2 + R * Real.sin (q 1 + 0) * p3) =
        2 * (Real.cos δ - 1) * (R * (Real.cos (q 1) * p2 + Real.sin (q 1) * p3)) := by
      rw [Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add, Real.cos_neg, Real.sin_neg,
        add_zero]
      ring
    rw [htrig] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero hcos_ne)
  have hrot1 : -Real.sin (q 1) * p2 + Real.cos (q 1) * p3 = 0 :=
    (mul_eq_zero.mp hcomb1).resolve_left hR
  have hrot2 : Real.cos (q 1) * p2 + Real.sin (q 1) * p3 = 0 :=
    (mul_eq_zero.mp hcomb2).resolve_left hR
  have hp2 : p2 = 0 := by
    have hsq := Real.cos_sq_add_sin_sq (q 1)
    have hlin : (Real.cos (q 1) ^ 2 + Real.sin (q 1) ^ 2) * p2 =
        Real.cos (q 1) * (Real.cos (q 1) * p2 + Real.sin (q 1) * p3) -
          Real.sin (q 1) * (-Real.sin (q 1) * p2 + Real.cos (q 1) * p3) := by ring
    rw [hsq, hrot1, hrot2, one_mul, mul_zero, mul_zero, sub_zero] at hlin
    exact hlin
  have hp3 : p3 = 0 := by
    have hsq := Real.cos_sq_add_sin_sq (q 1)
    have hlin : (Real.cos (q 1) ^ 2 + Real.sin (q 1) ^ 2) * p3 =
        Real.sin (q 1) * (Real.cos (q 1) * p2 + Real.sin (q 1) * p3) +
          Real.cos (q 1) * (-Real.sin (q 1) * p2 + Real.cos (q 1) * p3) := by ring
    rw [hsq, hrot1, hrot2, one_mul, mul_zero, mul_zero, add_zero] at hlin
    exact hlin
  have hp0 : p0 = 0 := by
    change p0 + R * Real.cos (q 1 + 0) * p2 + R * Real.sin (q 1 + 0) * p3 = 0 at h0
    rw [add_zero, hp2, hp3] at h0
    linarith
  have hp1 : fderiv ℝ f q (coordBasisVec 1) = 0 := by
    have he1_eq : coordBasisVec 1 = rollingDiskHeadingVec q := by
      ext i; fin_cases i <;> simp [coordBasisVec, rollingDiskHeadingVec]
    have he1_ker : rollingDiskConstraint R q *ᵥ coordBasisVec 1 = 0 := by
      rw [he1_eq]
      exact rollingDiskConstraint_mulVec_headingVec R q
    exact hann q hq _ he1_ker
  ext v
  rw [fderiv_apply_eq_sum_partials f q v]
  simp only [Fin.sum_univ_four, Fin.isValue, zero_apply]
  have hp0' : fderiv ℝ f q (coordBasisVec 0) = 0 := hp0
  have hp2' : fderiv ℝ f q (coordBasisVec 2) = 0 := hp2
  have hp3' : fderiv ℝ f q (coordBasisVec 3) = 0 := hp3
  rw [hp0', hp1, hp2', hp3']
  ring

/-- `eq:constraint` (`main.tex:89-99`): for `R ≠ 0`, the rolling disk constraint is nonholonomic
(non-integrable) on every nonempty open set `U ⊆ Fin 4 → ℝ`. -/
theorem not_isIntegrableConstraintAt_rollingDisk {R : ℝ} (hR : R ≠ 0)
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) :
    IsNonholonomicConstraintOn 4 2 U (rollingDiskConstraint R) := by
  rintro ⟨h, hh_cd, ⟨q, hqU, hq_ne⟩, hann⟩
  exact hq_ne (fderiv_eq_zero_of_annihilates_rollingDisk hR hU hh_cd hann hqU)

/-- Sharpness: when `R = 0`, the constraint reduces to `ẋ = 0, ẏ = 0`, which is holonomic
(`h(θ, φ, x, y) = x`) on every nonempty open set `U ⊆ Fin 4 → ℝ`. -/
theorem isIntegrableConstraintOn_rollingDisk_zero {U : Set (Fin 4 → ℝ)} (hUne : U.Nonempty) :
    IsIntegrableConstraintOn 4 2 U (rollingDiskConstraint 0) := by
  let π₂ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2
  have hπ₂ : ∀ x : Fin 4 → ℝ, fderiv ℝ (fun q : Fin 4 → ℝ ↦ q 2) x = π₂ := fun _ ↦
    π₂.hasFDerivAt.fderiv
  refine ⟨fun q ↦ q 2, (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (2 : Fin 4)).contDiffOn, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hUne
    refine ⟨q, hq, ?_⟩
    rw [hπ₂ q]
    intro hzero
    have h1 := DFunLike.congr_fun hzero (Pi.single 2 1)
    simp [π₂] at h1
  · intro q _ v hv
    have hv23 := (rollingDiskConstraint_mulVec_eq_zero_iff 0 q v).mp hv
    have hv2 : v 2 = 0 := by simpa using hv23.1
    rw [hπ₂ q]
    simpa [π₂] using hv2

/-! #### TauCeti Manifold Distribution & Frobenius Non-Involutivity (`eq:constraint`,
`appendices.tex:121`) -/

/-- The rolling disk constraint distribution `D_q = ker (a(q)) ⊆ T_q ℝ⁴` as a tangent distribution
on the manifold `Fin 4 → ℝ` (`TauCeti.Geometry.Manifold.Distribution`). -/
def rollingDiskDistribution (R : ℝ) (q : Fin 4 → ℝ) : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {v : Fin 4 → ℝ | rollingDiskConstraint R q *ᵥ v = 0}
  add_mem' {u v} hu hv := by
    change rollingDiskConstraint R q *ᵥ (u + v) = 0
    rw [Matrix.mulVec_add, hu, hv, add_zero]
  zero_mem' := by
    change rollingDiskConstraint R q *ᵥ 0 = 0
    exact Matrix.mulVec_zero _
  smul_mem' c v hv := by
    change rollingDiskConstraint R q *ᵥ (c • v) = 0
    rw [Matrix.mulVec_smul, hv, smul_zero]

@[simp]
theorem mem_rollingDiskDistribution_iff (R : ℝ) (q v : Fin 4 → ℝ) :
    v ∈ rollingDiskDistribution R q ↔ rollingDiskConstraint R q *ᵥ v = 0 :=
  Iff.rfl

/-- Global `C^∞` frame `(u₁, u_φ)` of the rolling disk constraint distribution
(`appendices.tex:121`). -/
noncomputable def rollingDiskFrame (R : ℝ) :
    Fin 2 → Π q : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q
  | 0 => fun q ↦ rollingDiskHorizontalVec R q
  | 1 => fun q ↦ rollingDiskHeadingVec q

@[simp]
theorem rollingDiskFrame_zero (R : ℝ) (q : Fin 4 → ℝ) :
    rollingDiskFrame R 0 q = rollingDiskHorizontalVec R q :=
  rfl

@[simp]
theorem rollingDiskFrame_one (R : ℝ) (q : Fin 4 → ℝ) :
    rollingDiskFrame R 1 q = rollingDiskHeadingVec q :=
  rfl

private theorem contDiff_rollingDiskHorizontalVec (R : ℝ) :
    ContDiff ℝ ∞ (rollingDiskHorizontalVec R) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · simpa [rollingDiskHorizontalVec] using contDiff_const (c := (1 : ℝ))
  · simpa [rollingDiskHorizontalVec] using contDiff_const (c := (0 : ℝ))
  · simpa [rollingDiskHorizontalVec] using
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1))
  · simpa [rollingDiskHorizontalVec] using
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1))

/-- The two vector fields `u₁` and `u_φ` form a global `C^∞` frame of the rolling disk
constraint distribution (`appendices.tex:121`). -/
theorem isDistributionFrameOn_rollingDisk (R : ℝ) :
    IsDistributionFrameOn 𝓘(ℝ, Fin 4 → ℝ) ∞ (rollingDiskDistribution R)
      (rollingDiskFrame R) univ where
  contMDiffOn i := by
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    fin_cases i
    · exact (contDiff_rollingDiskHorizontalVec R).contDiffOn
    · exact contDiff_const.contDiffOn
  linearIndependent {q} _ := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have hg' : g 0 • rollingDiskHorizontalVec R q + g 1 • rollingDiskHeadingVec q = 0 := by
      rw [Fin.sum_univ_two] at hg
      exact hg
    have h0 : g 0 = 0 := by
      have := congr_fun hg' 0
      simpa [rollingDiskHorizontalVec, rollingDiskHeadingVec] using this
    have h1 : g 1 = 0 := by
      have := congr_fun hg' 1
      simpa [rollingDiskHorizontalVec, rollingDiskHeadingVec] using this
    intro i
    fin_cases i
    · exact h0
    · exact h1
  span_eq {q} _ := by
    apply le_antisymm
    · intro w hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [Fin.sum_univ_two]
      change rollingDiskConstraint R q *ᵥ
        (c 0 • rollingDiskHorizontalVec R q + c 1 • rollingDiskHeadingVec q) = 0
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        rollingDiskConstraint_mulVec_horizontalVec, rollingDiskConstraint_mulVec_headingVec,
        smul_zero, smul_zero, add_zero]
    · intro (v : Fin 4 → ℝ) hv
      have hv' : rollingDiskConstraint R q *ᵥ v = 0 := hv
      rw [rollingDiskConstraint_mulVec_eq_zero_iff] at hv'
      have hdecomp : (v : Fin 4 → ℝ) =
          v 0 • rollingDiskHorizontalVec R q + v 1 • rollingDiskHeadingVec q := by
        ext i
        fin_cases i <;>
          simp [rollingDiskHorizontalVec, rollingDiskHeadingVec, hv'.1, hv'.2, mul_comm]
      have hdecomp' : v = v 0 • rollingDiskFrame R 0 q + v 1 • rollingDiskFrame R 1 q := hdecomp
      rw [hdecomp']
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- The rolling disk constraint distribution is a smooth distribution of rank `2`. -/
theorem isContMDiffDistribution_rollingDisk (R : ℝ) :
    IsContMDiffDistribution 𝓘(ℝ, Fin 4 → ℝ) ∞ 2 (rollingDiskDistribution R) :=
  (isDistributionFrameOn_rollingDisk R).isContMDiffDistribution

/-- Lie bracket `[u₁, u_φ] = ![0, 0, R sin φ, -R cos φ]`. -/
theorem mlieBracket_rollingDiskFrame (R : ℝ) (q : Fin 4 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (rollingDiskFrame R 0) (rollingDiskFrame R 1) q =
      ![0, 0, R * Real.sin (q 1), -(R * Real.cos (q 1))] := by
  rw [mlieBracket_eq_lieBracket]
  change lieBracket ℝ (rollingDiskHorizontalVec R) rollingDiskHeadingVec q = _
  rw [lieBracket_eq]
  have h1 : HasFDerivAt rollingDiskHeadingVec 0 q :=
    hasFDerivAt_const (𝕜 := ℝ) (![0, 1, 0, 0] : Fin 4 → ℝ) q
  have h0_fderiv : fderiv ℝ (rollingDiskHorizontalVec R) q (rollingDiskHeadingVec q) =
      ![0, 0, -(R * Real.sin (q 1)), R * Real.cos (q 1)] := by
    let proj1 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)
    let c2 : ℝ := -R * Real.sin (q 1)
    let c3 : ℝ := R * Real.cos (q 1)
    let rowDeriv : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ
      | 0 => 0
      | 1 => 0
      | 2 => c2 • proj1
      | 3 => c3 • proj1
    have hcomp : ∀ i : Fin 4,
        HasFDerivAt (fun x : Fin 4 → ℝ ↦ rollingDiskHorizontalVec R x i) (rowDeriv i) q := by
      intro i
      fin_cases i
      · exact hasFDerivAt_const _ q
      · exact hasFDerivAt_const _ q
      · have hcos := (Real.hasDerivAt_cos (q 1)).comp_hasFDerivAt q proj1.hasFDerivAt
        exact (hcos.const_mul R).congr_fderiv (by ext v; simp [rowDeriv, proj1, c2]; ring)
      · have hsin := (Real.hasDerivAt_sin (q 1)).comp_hasFDerivAt q proj1.hasFDerivAt
        exact (hsin.const_mul R).congr_fderiv (by ext v; simp [rowDeriv, proj1, c3]; ring)
    have hpi : HasFDerivAt (rollingDiskHorizontalVec R) (ContinuousLinearMap.pi rowDeriv) q :=
      hasFDerivAt_pi.mpr hcomp
    rw [hpi.fderiv]
    ext i
    fin_cases i <;>
      simp [rowDeriv, proj1, c2, c3, rollingDiskHeadingVec]
  dsimp only
  rw [h1.fderiv, zero_apply, zero_sub, h0_fderiv]
  ext i
  fin_cases i <;> simp

/-- For `R ≠ 0`, the rolling disk constraint distribution is not involutive on any nonempty open
subset `U ⊆ ℝ⁴` (Frobenius non-integrability). -/
theorem not_isInvolutiveDistributionOn_rollingDisk {R : ℝ} (hR : R ≠ 0)
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ¬ IsInvolutiveDistributionOn 𝓘(ℝ, Fin 4 → ℝ) (rollingDiskDistribution R) U := by
  intro hinv
  obtain ⟨q, hq⟩ := hUne
  have hframe := isDistributionFrameOn_rollingDisk R
  have hmem :
      rollingDiskConstraint R q *ᵥ
        (mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (rollingDiskFrame R 0) (rollingDiskFrame R 1) q :
          Fin 4 → ℝ) = 0 :=
    hinv.mlieBracket_mem hU subset_rfl
      (((hframe.contMDiffOn 0).mono (subset_univ _)).mdifferentiableOn (by simp))
      (((hframe.contMDiffOn 1).mono (subset_univ _)).mdifferentiableOn (by simp))
      (fun x _ ↦ hframe.isSubbundleFrameOn.apply_mem 0 (mem_univ x))
      (fun x _ ↦ hframe.isSubbundleFrameOn.apply_mem 1 (mem_univ x))
      hq
  rw [mlieBracket_rollingDiskFrame, rollingDiskConstraint_mulVec_eq_zero_iff] at hmem
  have hsin : R * Real.sin (q 1) = 0 := by simpa using hmem.1
  have hcos : -(R * Real.cos (q 1)) = 0 := by simpa using hmem.2
  have hsq : R ^ 2 = (R * Real.sin (q 1)) ^ 2 + (-(R * Real.cos (q 1))) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (q 1)
    nlinarith
  rw [hsin, hcos] at hsq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
  exact hR (sq_eq_zero_iff.mp hsq)

/-- Sharpness: when `R = 0`, the rolling disk distribution is constant (`ẋ = ẏ = 0`) and hence
involutive everywhere on `ℝ⁴`. -/
theorem isInvolutiveDistribution_rollingDisk_zero :
    IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ) (rollingDiskDistribution 0) := by
  let S2 : Submodule ℝ (Fin 4 → ℝ) :=
    LinearMap.ker (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).toLinearMap
  let S3 : Submodule ℝ (Fin 4 → ℝ) :=
    LinearMap.ker (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).toLinearMap
  have hconst : rollingDiskDistribution 0 = fun _ : Fin 4 → ℝ ↦ S2 ⊓ S3 := by
    funext q
    ext (v : Fin 4 → ℝ)
    simp [S2, S3, mem_rollingDiskDistribution_iff, rollingDiskConstraint_mulVec_eq_zero_iff]
  rw [hconst]
  exact isInvolutiveDistribution_const
    ((Submodule.isClosed_of_finiteDimensional S2).inter (Submodule.isClosed_of_finiteDimensional
      S3))

end NonholonomicConstraints

end Papers.arxiv_2410_15201
