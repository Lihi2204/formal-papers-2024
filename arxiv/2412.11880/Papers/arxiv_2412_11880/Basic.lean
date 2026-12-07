module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heinz H. Bauschke, Walaa M. Moursi, and Shambhavi Singh,
"Eckstein-Ferris-Pennanen-Robinson duality revisited: paramonotonicity, total Fenchel-Rockafellar
duality, and the Chambolle-Pock operator", arXiv:2412.11880v3 (arxivFinal.tex, Oct 28, 2025;
Optimization, 1-23 (2025), DOI 10.1080/02331934.2025.2577413), https://arxiv.org/abs/2412.11880.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 and
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick
public import PaperLib.Optimization.MonotoneOperator.Perturbation

/-!
# Primal-Dual Traversal, Saddle Points, and Common Zeros in EFPR Duality

Foundational operators, solution sets, traversal multifunctions, saddle-point geometry, and
common-zero characterizations for Eckstein–Ferris–Pennanen–Robinson (EFPR) composite monotone
inclusion duality on real Hilbert spaces.

Given real Hilbert spaces $X$ and $Y$, set-valued operators $A : X \to \mathcal{P}(X)$ and
$B : Y \to \mathcal{P}(Y)$, and a continuous linear operator $L : X \to_L Y$, the primal problem
asks for $x \in X$ with $0 \in A x + L^* B L x$ and the dual problem asks for $y \in Y$ with
$0 \in B^{-1} y - L A^{-1}(-L^* y)$, induced by the involutive duality operation
$(A, L, B)^* := (B^{-1}, -L^*, A^{-1})$.

## Main declarations

All declarations live in `Papers.arxiv_2412_11880`:

- **Primal/dual operators, solution sets, saddle set, and biduality**:
  `primalOp`, `dualOp`, `primalSol`, `dualSol`, `saddleSet`, `dualOp_dual`, `primalSol_dual`,
  `dualSol_dual`, `saddleSet_dual`.
- **Primal-dual traversal multifunctions**:
  `traverseK`, `traverseZ`, `traverseK_dual`, `traverseZ_dual`, `mem_traverseK_iff_mem_traverseZ`,
  `image_adjoint_traverseK`, `image_traverseZ`, `nonempty_traverseK_iff`, `nonempty_traverseZ_iff`,
  `traverseK_subset_dualSol`, `traverseZ_subset_primalSol`, `isClosed_traverseK`,
  `convex_traverseK`, `isClosed_traverseZ`, `convex_traverseZ`, `effectiveDomain_traverseK`,
  `operatorRange_traverseK`, `biUnion_traverseK`, `effectiveDomain_traverseZ`,
  `operatorRange_traverseZ`, `biUnion_traverseZ`, `inner_sub_traverseK_eq_zero`.
- **BCLN skew/monotone block operator and saddle-point convexity**:
  `bclnSkewOp`, `bclnA`, `isMaximalMonotone_bclnA`, `mem_zeroSet_bclnA_iff`, `isClosed_saddleSet`,
  `convex_saddleSet`, `saddleSet_eq_graph_traverseK`, `graph_traverseK_eq_swap_graph_traverseZ`,
  `saddleSet_subset_prod`, `convex_primalSol`, `convex_dualSol`.
- **Eckstein–Ferris planar rotation counterexample**:
  `opInv_ofFun_rot90Fun`, `opInv_ofFun_neg_rot90Fun`, `isMaximalMonotone_ofFun_neg_rot90Fun`,
  `primalSol_rot90Fun`, `dualSol_rot90Fun`, `saddleSet_rot90Fun`, `saddleSet_rot90Fun_ssubset`.
- **Common-zero characterizations and orthogonal-projection separation example**:
  `nonempty_zeroSet_inter_iff_dualSol_inter_ker`, `zeroSet_preimage_adjoint`,
  `nonempty_zeroSet_preimage_inter_iff_zero_mem_dualSol`, `isMaximalMonotone_ofFun_starProjection`,
  `isMaximalMonotone_ofFun_const`, `primalSol_starProjection_const`,
  `dualSol_starProjection_const`, `zero_notMem_dualSol_starProjection_const`,
  `zeroSet_preimage_inter_starProjection_const_eq_empty`,
  `nonempty_dualSol_inter_ker_starProjection_const`,
  `zeroSet_inter_starProjection_const_eq`, `exists_common_zeros_separation`,
  `exists_common_zeros_separation_fin2`.

## Source correspondence

Formalizes Sections 1–4 of `arXiv:2412.11880v3` (`arxivFinal.tex`, October 28, 2025):
- Section 1: `primalOp`, `dualOp`, `primalSol`, `dualSol`,
  `saddleSet`, biduality identities, and the planar rotation strict-inclusion example.
- Section 2: `traverseK`, `traverseZ`, traversal properties,
  domain/range identities, and orthogonality of primal-dual differences.
- Section 3: `bclnSkewOp`, `bclnA`, closedness and convexity of `saddleSet`, graph
  identities, and convexity of `primalSol` and `dualSol`.
- Section 4: common-zero characterizations and the orthogonal-projection
  example separating `prop:commonzeros` from `prop:commonzeros2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11880

open MonotoneOperator Set
open scoped InnerProductSpace Pointwise

/-! ### Section 1: Primal/Dual Operators, Solution Sets, Saddle Set, and Biduality -/

section PrimalDualDefs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The primal composite set-valued operator $x \mapsto A x + L^*(B(L x))$ associated with the
triple $(A, L, B)$. -/
noncomputable def primalOp (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) : X → Set X :=
  opAdd A (fun x ↦ L.adjoint '' B (L x))

theorem primalOp_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    primalOp A L B = opAdd A (fun x ↦ L.adjoint '' B (L x)) := rfl

@[simp, grind =]
theorem mem_primalOp_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {x w : X} :
    w ∈ primalOp A L B x ↔ ∃ u ∈ A x, ∃ y ∈ B (L x), u + L.adjoint y = w := by
  simp only [primalOp_def, mem_opAdd_iff, mem_image]
  exact ⟨fun ⟨u, hu, _, ⟨y, hy, rfl⟩, hw⟩ ↦ ⟨u, hu, y, hy, hw⟩,
    fun ⟨u, hu, y, hy, hw⟩ ↦ ⟨u, hu, L.adjoint y, ⟨y, hy, rfl⟩, hw⟩⟩

/-- Pointwise set-sum expression $A x + L^*(B(L x))$ for `primalOp A L B x`. -/
theorem primalOp_apply (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (x : X) :
    primalOp A L B x = A x + L.adjoint '' B (L x) := by
  ext w
  simp only [mem_primalOp_iff, mem_add, mem_image]
  exact ⟨fun ⟨u, hu, y, hy, hw⟩ ↦ ⟨u, hu, L.adjoint y, ⟨y, hy, rfl⟩, hw⟩,
    fun ⟨u, hu, _, ⟨y, hy, rfl⟩, hw⟩ ↦ ⟨u, hu, y, hy, hw⟩⟩

/-- The EFPR dual operator associated with $(A, L, B)$, defined as the primal operator of the dual
triple $(B^{-1}, -L^*, A^{-1})$, so $y \mapsto B^{-1} y - L(A^{-1}(-L^* y))$. -/
noncomputable def dualOp (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) : Y → Set Y :=
  primalOp (opInv B) (-L.adjoint) (opInv A)

theorem dualOp_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    dualOp A L B = primalOp (opInv B) (-L.adjoint) (opInv A) := rfl

/-- Pointwise set-difference expression $B^{-1} y - L(A^{-1}(-L^* y))$ for `dualOp A L B y`. -/
theorem dualOp_apply (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (y : Y) :
    dualOp A L B y = opInv B y - L '' opInv A (-L.adjoint y) := by
  ext w
  simp only [dualOp_def, mem_primalOp_iff, neg_apply, map_neg,
    ContinuousLinearMap.adjoint_adjoint, mem_sub, mem_image, mem_opInv_iff]
  refine ⟨fun ⟨z, hz, x, hx, hw⟩ ↦ ⟨z, hz, L x, ⟨x, hx, rfl⟩, ?_⟩,
    fun ⟨z, hz, _, ⟨x, hx, rfl⟩, hw⟩ ↦ ⟨z, hz, x, hx, ?_⟩⟩
  · simpa [sub_eq_add_neg] using hw
  · simpa [sub_eq_add_neg] using hw

@[simp, grind =]
theorem mem_dualOp_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {y w : Y} :
    w ∈ dualOp A L B y ↔ w ∈ opInv B y - L '' opInv A (-L.adjoint y) := by
  rw [dualOp_apply]

/-- Explicit existential characterization of membership in `dualOp A L B y`. -/
theorem mem_dualOp_iff_exists {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {y w : Y} :
    w ∈ dualOp A L B y ↔ ∃ z ∈ opInv B y, ∃ x ∈ opInv A (-L.adjoint y), z - L x = w := by
  rw [dualOp_apply, mem_sub]
  simp only [mem_image]
  exact ⟨fun ⟨z, hz, _, ⟨x, hx, rfl⟩, hw⟩ ↦ ⟨z, hz, x, hx, hw⟩,
    fun ⟨z, hz, x, hx, hw⟩ ↦ ⟨z, hz, L x, ⟨x, hx, rfl⟩, hw⟩⟩

/-- **EFPR operator biduality**: the dual operator of $(B^{-1}, -L^*, A^{-1})$ recovers the primal
operator of $(A, L, B)$. -/
@[simp, grind =]
theorem dualOp_dual (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    dualOp (opInv B) (-L.adjoint) (opInv A) = primalOp A L B := by
  simp only [dualOp_def, opInv_opInv, map_neg, ContinuousLinearMap.adjoint_adjoint, neg_neg]

/-- The set $Z := \mathrm{sol}(A, L, B) = \{x \in X \mid 0 \in A x + L^* B L x\}$ of primal
solutions. -/
noncomputable def primalSol (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) : Set X :=
  zeroSet (primalOp A L B)

theorem primalSol_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    primalSol A L B = zeroSet (primalOp A L B) := rfl

@[simp, grind =]
theorem mem_primalSol_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {x : X} :
    x ∈ primalSol A L B ↔ ∃ y ∈ B (L x), -L.adjoint y ∈ A x := by
  simp only [primalSol_def, mem_zeroSet_iff, mem_primalOp_iff]
  refine ⟨fun ⟨u, hu, y, hy, h0⟩ ↦ ⟨y, hy, ?_⟩,
    fun ⟨y, hy, hu⟩ ↦ ⟨-L.adjoint y, hu, y, hy, neg_add_cancel _⟩⟩
  have heq : u = -L.adjoint y := eq_neg_of_add_eq_zero_left h0
  exact heq ▸ hu

/-- Inclusion form $x \in Z \iff 0 \in A x + L^*(B(L x))$ of primal solvability. -/
theorem mem_primalSol_iff_zero_mem {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {x : X} :
    x ∈ primalSol A L B ↔ (0 : X) ∈ A x + L.adjoint '' B (L x) := by
  rw [← primalOp_apply, ← mem_zeroSet_iff, ← primalSol_def]

/-- The set $K := \mathrm{sol}(A, L, B)^* = \{y \in Y \mid 0 \in B^{-1} y - L A^{-1}(-L^* y)\}$ of
dual solutions. -/
noncomputable def dualSol (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) : Set Y :=
  zeroSet (dualOp A L B)

theorem dualSol_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    dualSol A L B = zeroSet (dualOp A L B) := rfl

/-- Inclusion form $y \in K \iff 0 \in B^{-1} y - L(A^{-1}(-L^* y))$ of dual solvability. -/
theorem mem_dualSol_iff_zero_mem {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {y : Y} :
    y ∈ dualSol A L B ↔ (0 : Y) ∈ opInv B y - L '' opInv A (-L.adjoint y) := by
  rw [dualSol_def, mem_zeroSet_iff, mem_dualOp_iff]

@[simp, grind =]
theorem mem_dualSol_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {y : Y} :
    y ∈ dualSol A L B ↔ ∃ x : X, -L.adjoint y ∈ A x ∧ L x ∈ opInv B y := by
  rw [dualSol_def, mem_zeroSet_iff, mem_dualOp_iff_exists]
  refine ⟨fun ⟨z, hz, x, hx, h0⟩ ↦ ⟨x, hx, (sub_eq_zero.mp h0) ▸ hz⟩,
    fun ⟨x, hx, hLx⟩ ↦ ⟨L x, hLx, x, hx, sub_self _⟩⟩

/-- The primal solution set of the dual triple $(B^{-1}, -L^*, A^{-1})$ is the dual solution set of
$(A, L, B)$. -/
@[simp, grind =]
theorem primalSol_dual (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    primalSol (opInv B) (-L.adjoint) (opInv A) = dualSol A L B := rfl

/-- **EFPR solution-set biduality**: the dual solution set of $(B^{-1}, -L^*, A^{-1})$ recovers the
primal solution set of $(A, L, B)$. -/
@[simp, grind =]
theorem dualSol_dual (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    dualSol (opInv B) (-L.adjoint) (opInv A) = primalSol A L B := by
  rw [dualSol_def, dualOp_dual, primalSol_def]

/-- The set $\mathbf{S} := \{(x, y) \in X \times Y \mid -L^* y \in A x \land L x \in B^{-1} y\}$
of saddle points (or primal-dual solutions) for $(A, L, B)$. -/
def saddleSet (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) : Set (X × Y) :=
  {p | -L.adjoint p.2 ∈ A p.1 ∧ L p.1 ∈ opInv B p.2}

theorem saddleSet_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    saddleSet A L B = {p | -L.adjoint p.2 ∈ A p.1 ∧ L p.1 ∈ opInv B p.2} := rfl

@[simp, grind =]
theorem mem_saddleSet_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {p : X × Y} :
    p ∈ saddleSet A L B ↔ -L.adjoint p.2 ∈ A p.1 ∧ p.2 ∈ B (L p.1) := Iff.rfl

/-- Membership in `saddleSet` of the dual triple $(B^{-1}, -L^*, A^{-1})$ swaps coordinates. -/
theorem mem_saddleSet_dual_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {q : Y × X} :
    q ∈ saddleSet (opInv B) (-L.adjoint) (opInv A) ↔ q.swap ∈ saddleSet A L B := by
  simp only [mem_saddleSet_iff, map_neg, ContinuousLinearMap.adjoint_adjoint,
    neg_apply, neg_neg, mem_opInv_iff, Prod.fst_swap, Prod.snd_swap, and_comm]

/-- **EFPR saddle-set duality**: the saddle set of $(B^{-1}, -L^*, A^{-1})$ is the coordinate swap
of `saddleSet A L B`. -/
theorem saddleSet_dual (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    saddleSet (opInv B) (-L.adjoint) (opInv A) = Prod.swap '' saddleSet A L B := by
  ext ⟨y, x⟩
  simp only [mem_saddleSet_dual_iff, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨x, y, h, rfl, rfl⟩, fun ⟨_, _, h, rfl, rfl⟩ ↦ h⟩

end PrimalDualDefs

/-! ### Section 2: Traversing Between Primal and Dual Solutions -/

section Traversal

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal-to-dual traversal multifunction $\mathbf{K} : X \rightrightarrows Y$ defined by
$K_x := (-L^{-*} A x) \cap (B L x)$. -/
noncomputable def traverseK (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (x : X) : Set Y :=
  -(L.adjoint ⁻¹' A x) ∩ B (L x)

theorem traverseK_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (x : X) :
    traverseK A L B x = -(L.adjoint ⁻¹' A x) ∩ B (L x) := rfl

@[simp, grind =]
theorem mem_traverseK_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {x : X} {y : Y} :
    y ∈ traverseK A L B x ↔ -L.adjoint y ∈ A x ∧ y ∈ B (L x) := by
  simp only [traverseK_def, mem_inter_iff, mem_neg, mem_preimage, map_neg]

/-- Dual-to-primal traversal multifunction $\mathbf{Z} : Y \rightrightarrows X$ defined by
$Z_y := (L^{-1} B^{-1} y) \cap A^{-1}(-L^* y)$. -/
noncomputable def traverseZ (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (y : Y) : Set X :=
  L ⁻¹' opInv B y ∩ opInv A (-L.adjoint y)

theorem traverseZ_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (y : Y) :
    traverseZ A L B y = L ⁻¹' opInv B y ∩ opInv A (-L.adjoint y) := rfl

@[simp, grind =]
theorem mem_traverseZ_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {y : Y} {x : X} :
    x ∈ traverseZ A L B y ↔ y ∈ B (L x) ∧ -L.adjoint y ∈ A x := by
  simp only [traverseZ_def, mem_inter_iff, mem_preimage, mem_opInv_iff]

/-- Under EFPR duality, `traverseK` of $(B^{-1}, -L^*, A^{-1})$ equals `traverseZ A L B`. -/
@[simp, grind =]
theorem traverseK_dual (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    traverseK (opInv B) (-L.adjoint) (opInv A) = traverseZ A L B := by
  funext y; ext x
  simp only [mem_traverseK_iff, mem_traverseZ_iff, map_neg, ContinuousLinearMap.adjoint_adjoint,
    neg_apply, neg_neg, mem_opInv_iff]

/-- Under EFPR duality, `traverseZ` of $(B^{-1}, -L^*, A^{-1})$ equals `traverseK A L B`. -/
@[simp, grind =]
theorem traverseZ_dual (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    traverseZ (opInv B) (-L.adjoint) (opInv A) = traverseK A L B := by
  rw [← traverseK_dual, opInv_opInv, opInv_opInv, map_neg, ContinuousLinearMap.adjoint_adjoint,
    neg_neg]

/-- Equivalence $y \in K_x \iff x \in Z_y$ between primal-to-dual and dual-to-primal traversal. -/
theorem mem_traverseK_iff_mem_traverseZ {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    {x : X} {y : Y} : y ∈ traverseK A L B x ↔ x ∈ traverseZ A L B y := by
  rw [mem_traverseK_iff, mem_traverseZ_iff, and_comm]

/-- Relational-inverse identity $\mathbf{K} = \mathbf{Z}^{-1}$. -/
theorem traverseK_eq_opInv_traverseZ (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    traverseK A L B = opInv (traverseZ A L B) := by
  funext x; ext y; exact mem_traverseK_iff_mem_traverseZ

/-- Relational-inverse identity $\mathbf{Z} = \mathbf{K}^{-1}$. -/
theorem traverseZ_eq_opInv_traverseK (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    traverseZ A L B = opInv (traverseK A L B) := by
  funext y; ext x; exact mem_traverseK_iff_mem_traverseZ.symm

/-- Adjoint image identity $L^*(K_x) = (-A x) \cap L^*(B(L x))$. -/
theorem image_adjoint_traverseK (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (x : X) :
    L.adjoint '' traverseK A L B x = -A x ∩ L.adjoint '' B (L x) := by
  ext u
  simp only [mem_image, mem_traverseK_iff, mem_inter_iff, mem_neg]
  refine ⟨fun ⟨v, ⟨hA, hB⟩, huv⟩ ↦ ⟨huv ▸ hA, v, hB, huv⟩, ?_⟩
  rintro ⟨huA, v, hvB, rfl⟩
  exact ⟨v, ⟨huA, hvB⟩, rfl⟩

/-- Forward linear image identity $L(Z_y) = B^{-1} y \cap L(A^{-1}(-L^* y))$. -/
theorem image_traverseZ (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (y : Y) :
    L '' traverseZ A L B y = opInv B y ∩ L '' opInv A (-L.adjoint y) := by
  ext w
  simp only [mem_image, mem_traverseZ_iff, mem_inter_iff, mem_opInv_iff]
  refine ⟨fun ⟨x, ⟨hB, hA⟩, hxw⟩ ↦ ⟨hxw ▸ hB, x, hA, hxw⟩, ?_⟩
  rintro ⟨hwB, x, hxA, rfl⟩
  exact ⟨x, ⟨hwB, hxA⟩, rfl⟩

/-- Nonemptiness of $K_x$ characterizes primal solutions: $K_x \neq \varnothing \iff x \in Z$. -/
theorem nonempty_traverseK_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {x : X} :
    (traverseK A L B x).Nonempty ↔ x ∈ primalSol A L B := by
  simp only [Set.Nonempty, mem_traverseK_iff, mem_primalSol_iff]
  exact ⟨fun ⟨y, hA, hB⟩ ↦ ⟨y, hB, hA⟩, fun ⟨y, hB, hA⟩ ↦ ⟨y, hA, hB⟩⟩

/-- Nonemptiness of $Z_y$ characterizes dual solutions: $Z_y \neq \varnothing \iff y \in K$. -/
theorem nonempty_traverseZ_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} {y : Y} :
    (traverseZ A L B y).Nonempty ↔ y ∈ dualSol A L B := by
  rw [← traverseK_dual, nonempty_traverseK_iff, primalSol_dual]

/-- Every traversal fiber $K_x$ is contained in the dual solution set $K$. -/
theorem traverseK_subset_dualSol (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (x : X) :
    traverseK A L B x ⊆ dualSol A L B := fun _ hy ↦
  let ⟨hA, hB⟩ := mem_traverseK_iff.mp hy
  mem_dualSol_iff.mpr ⟨x, hA, hB⟩

/-- Every traversal fiber $Z_y$ is contained in the primal solution set $Z$. -/
theorem traverseZ_subset_primalSol (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) (y : Y) :
    traverseZ A L B y ⊆ primalSol A L B := by
  rw [← traverseK_dual, ← dualSol_dual]
  exact traverseK_subset_dualSol (opInv B) (-L.adjoint) (opInv A) y

/-- For maximally monotone $A$ and $B$, every fiber $K_x$ is closed. -/
theorem isClosed_traverseK {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (x : X) :
    IsClosed (traverseK A L B x) := by
  have heq : traverseK A L B x = (-L.adjoint) ⁻¹' A x ∩ B (L x) := by
    ext y; simp [mem_traverseK_iff]
  rw [heq]
  exact ((hA.isClosed_apply x).preimage (-L.adjoint).continuous).inter (hB.isClosed_apply (L x))

/-- For maximally monotone $A$ and $B$, every fiber $K_x$ is convex. -/
theorem convex_traverseK {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (x : X) :
    Convex ℝ (traverseK A L B x) := by
  have heq : traverseK A L B x = (-L.adjoint) ⁻¹' A x ∩ B (L x) := by
    ext y; simp [mem_traverseK_iff]
  rw [heq]
  exact ((hA.convex_apply x).linear_preimage (-L.adjoint).toLinearMap).inter
    (hB.convex_apply (L x))

/-- For maximally monotone $A$ and $B$, every fiber $Z_y$ is closed. -/
theorem isClosed_traverseZ {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (y : Y) :
    IsClosed (traverseZ A L B y) := by
  rw [← traverseK_dual]
  exact isClosed_traverseK (-L.adjoint) hB.opInv hA.opInv y

/-- For maximally monotone $A$ and $B$, every fiber $Z_y$ is convex. -/
theorem convex_traverseZ {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (y : Y) :
    Convex ℝ (traverseZ A L B y) := by
  rw [← traverseK_dual]
  exact convex_traverseK (-L.adjoint) hB.opInv hA.opInv y

/-- Effective domain identity $\mathrm{dom}\,\mathbf{K} = Z$. -/
@[simp, grind =]
theorem effectiveDomain_traverseK (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    effectiveDomain (traverseK A L B) = primalSol A L B :=
  Set.ext fun _ ↦ nonempty_traverseK_iff

/-- Operator range identity $\mathrm{ran}\,\mathbf{K} = K$. -/
@[simp, grind =]
theorem operatorRange_traverseK (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    operatorRange (traverseK A L B) = dualSol A L B := by
  ext y
  simp only [mem_operatorRange_iff, mem_traverseK_iff, mem_dualSol_iff, mem_opInv_iff]

/-- Indexed-union decomposition $\bigcup_{z \in Z} K_z = K$. -/
theorem biUnion_traverseK (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    ⋃ z ∈ primalSol A L B, traverseK A L B z = dualSol A L B := by
  refine Subset.antisymm (iUnion₂_subset fun z _ ↦ traverseK_subset_dualSol A L B z) fun y hy ↦ ?_
  obtain ⟨z, hz⟩ := nonempty_traverseZ_iff.mpr hy
  exact mem_biUnion (traverseZ_subset_primalSol A L B y hz)
    (mem_traverseK_iff_mem_traverseZ.mpr hz)

/-- Effective domain identity $\mathrm{dom}\,\mathbf{Z} = K$. -/
@[simp, grind =]
theorem effectiveDomain_traverseZ (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    effectiveDomain (traverseZ A L B) = dualSol A L B :=
  Set.ext fun _ ↦ nonempty_traverseZ_iff

/-- Operator range identity $\mathrm{ran}\,\mathbf{Z} = Z$. -/
@[simp, grind =]
theorem operatorRange_traverseZ (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    operatorRange (traverseZ A L B) = primalSol A L B := by
  rw [← traverseK_dual, operatorRange_traverseK, dualSol_dual]

/-- Indexed-union decomposition $\bigcup_{k \in K} Z_k = Z$. -/
theorem biUnion_traverseZ (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    ⋃ k ∈ dualSol A L B, traverseZ A L B k = primalSol A L B := by
  calc ⋃ k ∈ dualSol A L B, traverseZ A L B k
      = ⋃ k ∈ primalSol (opInv B) (-L.adjoint) (opInv A),
          traverseK (opInv B) (-L.adjoint) (opInv A) k := by
        rw [primalSol_dual, traverseK_dual]
    _ = dualSol (opInv B) (-L.adjoint) (opInv A) :=
        biUnion_traverseK (opInv B) (-L.adjoint) (opInv A)
    _ = primalSol A L B := dualSol_dual A L B

/-- **Orthogonality of primal-dual differences** (`L Z` and `L^* K` are skew): if $A$ and $B$ are
monotone, $k_0 \in K_{z_0}$, and $k_1 \in K_{z_1}$, then
$\langle L z_0 - L z_1, k_0 - k_1 \rangle = \langle z_0 - z_1, L^* k_0 - L^* k_1 \rangle = 0$. -/
theorem inner_sub_traverseK_eq_zero {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsSetMonotone A) (hB : IsSetMonotone B) {z₀ z₁ : X} {k₀ k₁ : Y}
    (hk₀ : k₀ ∈ traverseK A L B z₀) (hk₁ : k₁ ∈ traverseK A L B z₁) :
    ⟪L z₀ - L z₁, k₀ - k₁⟫_ℝ = ⟪z₀ - z₁, L.adjoint k₀ - L.adjoint k₁⟫_ℝ ∧
      ⟪z₀ - z₁, L.adjoint k₀ - L.adjoint k₁⟫_ℝ = 0 := by
  have hadj : ⟪L z₀ - L z₁, k₀ - k₁⟫_ℝ = ⟪z₀ - z₁, L.adjoint k₀ - L.adjoint k₁⟫_ℝ := by
    rw [← map_sub, ← map_sub, ContinuousLinearMap.adjoint_inner_right L (z₀ - z₁) (k₀ - k₁)]
  refine ⟨hadj, ?_⟩
  obtain ⟨hA₀, hB₀⟩ := mem_traverseK_iff.mp hk₀
  obtain ⟨hA₁, hB₁⟩ := mem_traverseK_iff.mp hk₁
  have h1 : 0 ≤ ⟪z₀ - z₁, -L.adjoint k₀ - -L.adjoint k₁⟫_ℝ := hA hA₀ hA₁
  have h2 : 0 ≤ ⟪L z₀ - L z₁, k₀ - k₁⟫_ℝ := hB hB₀ hB₁
  rw [show -L.adjoint k₀ - -L.adjoint k₁ = -(L.adjoint k₀ - L.adjoint k₁) by abel,
    inner_neg_right, neg_nonneg] at h1
  rw [hadj] at h2
  exact le_antisymm h1 h2

/-- First inner-product vanishing $\langle L z_0 - L z_1, k_0 - k_1 \rangle = 0$ for
$k_i \in K_{z_i}$ under monotone $A$ and $B$. -/
theorem inner_L_sub_eq_zero_of_mem_traverseK {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsSetMonotone A) (hB : IsSetMonotone B) {z₀ z₁ : X} {k₀ k₁ : Y}
    (hk₀ : k₀ ∈ traverseK A L B z₀) (hk₁ : k₁ ∈ traverseK A L B z₁) :
    ⟪L z₀ - L z₁, k₀ - k₁⟫_ℝ = 0 := by
  obtain ⟨h₁, h₂⟩ := inner_sub_traverseK_eq_zero hA hB hk₀ hk₁
  exact h₁.trans h₂

/-- Second inner-product vanishing $\langle z_0 - z_1, L^* k_0 - L^* k_1 \rangle = 0$ for
$k_i \in K_{z_i}$ under monotone $A$ and $B$. -/
theorem inner_adjoint_sub_eq_zero_of_mem_traverseK {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsSetMonotone A) (hB : IsSetMonotone B) {z₀ z₁ : X} {k₀ k₁ : Y}
    (hk₀ : k₀ ∈ traverseK A L B z₀) (hk₁ : k₁ ∈ traverseK A L B z₁) :
    ⟪z₀ - z₁, L.adjoint k₀ - L.adjoint k₁⟫_ℝ = 0 :=
  (inner_sub_traverseK_eq_zero hA hB hk₀ hk₁).2

end Traversal

/-! ### Section 3: Saddle Points and the BCLN Block Monotone Operator -/

section SaddlePoints

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Skew-adjoint bounded block linear operator $(x, y) \mapsto (L^* y, -L x)$ on
`WithLp 2 (X × Y)`. -/
noncomputable def bclnSkewOp (L : X →L[ℝ] Y) : WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
  ContinuousLinearMap.blockOp 0 L.adjoint (-L) 0

theorem bclnSkewOp_def (L : X →L[ℝ] Y) :
    bclnSkewOp L = ContinuousLinearMap.blockOp 0 L.adjoint (-L) 0 := rfl

@[simp, grind =]
theorem bclnSkewOp_apply (L : X →L[ℝ] Y) (p : WithLp 2 (X × Y)) :
    bclnSkewOp L p = WithLp.toLp 2 (L.adjoint p.snd, -L p.fst) := by
  simp [bclnSkewOp_def]

/-- Skew-symmetry $\langle p, \mathrm{bclnSkewOp}(L) p \rangle = 0$ on `WithLp 2 (X × Y)`. -/
@[grind =]
theorem inner_bclnSkewOp_self (L : X →L[ℝ] Y) (p : WithLp 2 (X × Y)) :
    ⟪p, bclnSkewOp L p⟫_ℝ = 0 := by
  rw [bclnSkewOp_def, ContinuousLinearMap.inner_blockOp_apply]
  simp only [zero_apply, neg_apply, inner_zero_right, inner_neg_right, zero_add, add_zero,
    ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm]
  exact sub_self _

/-- Skew-adjointness $(\mathrm{bclnSkewOp}\,L)^* = -\mathrm{bclnSkewOp}\,L$. -/
@[simp, grind =]
theorem adjoint_bclnSkewOp (L : X →L[ℝ] Y) :
    (bclnSkewOp L).adjoint = -bclnSkewOp L := by
  rw [bclnSkewOp_def, ContinuousLinearMap.adjoint_blockOp, ← ContinuousLinearMap.blockOp_neg]
  simp

/-- The Bredies–Chenchene–Lorenz–Naldi / Eckstein–Ferris primal-dual operator
$\mathbf{A}(x, y) = (A x \times B^{-1} y) + (L^* y, -L x)$ on `WithLp 2 (X × Y)`. -/
noncomputable def bclnA (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    WithLp 2 (X × Y) → Set (WithLp 2 (X × Y)) :=
  opAdd (prodPairOp A (opInv B)) (ofFun (bclnSkewOp L))

theorem bclnA_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    bclnA A L B = opAdd (prodPairOp A (opInv B)) (ofFun (bclnSkewOp L)) := rfl

@[simp, grind =]
theorem mem_bclnA_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    {p w : WithLp 2 (X × Y)} :
    w ∈ bclnA A L B p ↔ w.fst - L.adjoint p.snd ∈ A p.fst ∧ p.snd ∈ B (w.snd + L p.fst) := by
  simp only [bclnA_def, mem_opAdd_iff, mem_prodPairOp_iff, mem_ofFun_iff, mem_opInv_iff]
  constructor
  · rintro ⟨u, ⟨hu₁, hu₂⟩, _, rfl, rfl⟩
    simp only [WithLp.add_fst, WithLp.add_snd, bclnSkewOp_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    refine ⟨?_, ?_⟩
    · simpa [WithLp.ofLp_fst] using hu₁
    · simpa [WithLp.ofLp_snd, sub_eq_add_neg] using hu₂
  · rintro ⟨h₁, h₂⟩
    refine ⟨w - bclnSkewOp L p, ⟨?_, ?_⟩, bclnSkewOp L p, rfl, sub_add_cancel _ _⟩
    · simpa [WithLp.ofLp_fst] using h₁
    · simpa [WithLp.ofLp_snd, sub_eq_add_neg] using h₂

/-- When $A$ and $B$ are maximally monotone on real Hilbert spaces $X$ and $Y$, the primal-dual
operator `bclnA A L B` is maximally monotone on `WithLp 2 (X × Y)`. -/
theorem isMaximalMonotone_bclnA {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) :
    IsMaximalMonotone (bclnA A L B) :=
  (hA.prodPairOp hB.opInv).add_continuousLinearMap fun p ↦ (inner_bclnSkewOp_self L p).ge

/-- Zeros of `bclnA A L B` correspond under `WithLp.ofLp` to points of `saddleSet A L B`. -/
@[grind =]
theorem mem_zeroSet_bclnA_iff {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    {p : WithLp 2 (X × Y)} :
    p ∈ zeroSet (bclnA A L B) ↔ p.ofLp ∈ saddleSet A L B := by
  rw [mem_zeroSet_iff, mem_bclnA_iff]
  simp [mem_saddleSet_iff]

/-- Set-level identity `zeroSet (bclnA A L B) = WithLp.ofLp ⁻¹' saddleSet A L B`. -/
theorem zeroSet_bclnA (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    zeroSet (bclnA A L B) = WithLp.ofLp ⁻¹' saddleSet A L B :=
  Set.ext fun _ ↦ mem_zeroSet_bclnA_iff

/-- For maximally monotone $A$ and $B$, the saddle set $\mathbf{S}$ is closed in $X \times Y$. -/
theorem isClosed_saddleSet {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) :
    IsClosed (saddleSet A L B) := by
  have heq : saddleSet A L B = (WithLp.toLp 2) ⁻¹' zeroSet (bclnA A L B) := by
    ext p; simp
  rw [heq]
  exact (isMaximalMonotone_bclnA L hA hB).isClosed_zeroSet.preimage
    (WithLp.prod_continuous_toLp 2 X Y)

/-- For maximally monotone $A$ and $B$, the saddle set $\mathbf{S}$ is convex in $X \times Y$. -/
theorem convex_saddleSet {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) :
    Convex ℝ (saddleSet A L B) := by
  have heq : saddleSet A L B =
      (WithLp.linearEquiv 2 ℝ (X × Y)).symm.toLinearMap ⁻¹' zeroSet (bclnA A L B) := by
    ext p; simp
  rw [heq]
  exact (isMaximalMonotone_bclnA L hA hB).convex_zeroSet.linear_preimage _

/-- Graph identity $\mathbf{S} = \mathrm{gra}\,\mathbf{K}$. -/
theorem saddleSet_eq_graph_traverseK (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    saddleSet A L B = graph (traverseK A L B) := by
  ext p; simp [mem_saddleSet_iff, mem_traverseK_iff]

/-- Graph-transpose identity $\mathrm{gra}\,\mathbf{K} = \{(x, y) \mid (y, x) \in
\mathrm{gra}\,\mathbf{Z}\}$. -/
theorem graph_traverseK_eq_swap_graph_traverseZ (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    graph (traverseK A L B) = {p : X × Y | (p.2, p.1) ∈ graph (traverseZ A L B)} := by
  ext ⟨x, y⟩; exact mem_traverseK_iff_mem_traverseZ

/-- Graph identity $\mathbf{S} = \mathrm{gra}(\mathbf{Z}^{-1})$. -/
theorem saddleSet_eq_graph_opInv_traverseZ (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    saddleSet A L B = graph (opInv (traverseZ A L B)) := by
  rw [saddleSet_eq_graph_traverseK, traverseK_eq_opInv_traverseZ]

/-- Universal rectangle inclusion $\mathbf{S} \subseteq Z \times K$. -/
theorem saddleSet_subset_prod (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    saddleSet A L B ⊆ primalSol A L B ×ˢ dualSol A L B := fun ⟨x, y⟩ hp ↦ by
  rw [saddleSet_eq_graph_traverseK, mem_graph_iff] at hp
  exact ⟨nonempty_traverseK_iff.mp ⟨y, hp⟩, traverseK_subset_dualSol A L B x hp⟩

/-- Projecting $\mathbf{S}$ onto the first coordinate yields the primal solution set $Z$. -/
theorem fst_image_saddleSet (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    Prod.fst '' saddleSet A L B = primalSol A L B := by
  ext x
  simp only [mem_image, Prod.exists, saddleSet_eq_graph_traverseK, mem_graph_iff,
    exists_and_right, exists_eq_right, ← nonempty_traverseK_iff, Set.Nonempty]

/-- Projecting $\mathbf{S}$ onto the second coordinate yields the dual solution set $K$. -/
theorem snd_image_saddleSet (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y) :
    Prod.snd '' saddleSet A L B = dualSol A L B := by
  ext y
  simp only [mem_image, Prod.exists, saddleSet_eq_graph_traverseK, mem_graph_iff, exists_eq_right,
    ← mem_operatorRange_iff, operatorRange_traverseK]

/-- **Convexity of the primal solution set**: for maximally monotone $A$ and $B$, $Z$ is convex
even without assuming maximal monotonicity of $A + L^* B L$. -/
theorem convex_primalSol {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) :
    Convex ℝ (primalSol A L B) := by
  rw [← fst_image_saddleSet A L B]
  exact (convex_saddleSet L hA hB).linear_image (LinearMap.fst ℝ X Y)

/-- **Convexity of the dual solution set**: for maximally monotone $A$ and $B$, $K$ is convex
even without assuming maximal monotonicity of $B^{-1} - L A^{-1}(-L^*)$. -/
theorem convex_dualSol {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) :
    Convex ℝ (dualSol A L B) := by
  rw [← snd_image_saddleSet A L B]
  exact (convex_saddleSet L hA hB).linear_image (LinearMap.snd ℝ X Y)

end SaddlePoints

/-! ### Example from Section 1: Strict Inclusion `S ⊂ Z × K` for Planar Skew Rotations -/

section SkewRotationExample

private lemma rot90Fun_rot90Fun (x : EuclideanSpace ℝ (Fin 2)) :
    rot90Fun (rot90Fun x) = -x := by
  ext i; fin_cases i <;> simp [rot90Fun_apply_zero, rot90Fun_apply_one]

/-- For the planar $\pi/2$ rotation $A = \mathrm{rot}_{90}$ on $\mathbb{R}^2$,
$A^{-1} = -\mathrm{rot}_{90}$. -/
@[simp, grind =]
theorem opInv_ofFun_rot90Fun : opInv (ofFun rot90Fun) = ofFun (-rot90Fun) := by
  funext y; ext x
  simp only [mem_opInv_iff, mem_ofFun_iff, Pi.neg_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; exact (neg_eq_iff_eq_neg.mpr (rot90Fun_rot90Fun x)).symm
  · subst h; ext i; fin_cases i <;> simp [rot90Fun_apply_zero, rot90Fun_apply_one]

/-- For $B = -\mathrm{rot}_{90}$ on $\mathbb{R}^2$, $B^{-1} = \mathrm{rot}_{90}$. -/
@[simp, grind =]
theorem opInv_ofFun_neg_rot90Fun : opInv (ofFun (-rot90Fun)) = ofFun rot90Fun := by
  rw [← opInv_ofFun_rot90Fun, opInv_opInv]

/-- The clockwise $\pi/2$ rotation $-\mathrm{rot}_{90}$ is maximally monotone on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isMaximalMonotone_ofFun_neg_rot90Fun : IsMaximalMonotone (ofFun (-rot90Fun)) := by
  rw [← opInv_ofFun_rot90Fun]
  exact isMaximalMonotone_ofFun_rot90Fun.opInv

/-- For $A = \mathrm{rot}_{90}$, $L = \mathrm{Id}$, and $B = -\mathrm{rot}_{90}$ on $\mathbb{R}^2$,
every vector is a primal solution: $Z = \mathbb{R}^2$. -/
@[simp]
theorem primalSol_rot90Fun :
    primalSol (ofFun rot90Fun) (.id ℝ (EuclideanSpace ℝ (Fin 2))) (ofFun (-rot90Fun)) = univ := by
  ext x
  simp only [mem_primalSol_iff, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
    mem_ofFun_iff, Pi.neg_apply, mem_univ, iff_true]
  exact ⟨-rot90Fun x, rfl, neg_neg _⟩

/-- For $A = \mathrm{rot}_{90}$, $L = \mathrm{Id}$, and $B = -\mathrm{rot}_{90}$ on $\mathbb{R}^2$,
every vector is a dual solution: $K = \mathbb{R}^2$. -/
@[simp]
theorem dualSol_rot90Fun :
    dualSol (ofFun rot90Fun) (.id ℝ (EuclideanSpace ℝ (Fin 2))) (ofFun (-rot90Fun)) = univ := by
  ext y
  simp only [mem_dualSol_iff, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    mem_ofFun_iff, mem_opInv_iff, Pi.neg_apply, mem_univ, iff_true]
  refine ⟨rot90Fun y, (rot90Fun_rot90Fun y).symm, ?_⟩
  rw [rot90Fun_rot90Fun, neg_neg]

/-- For $A = \mathrm{rot}_{90}$, $L = \mathrm{Id}$, and $B = -\mathrm{rot}_{90}$ on $\mathbb{R}^2$,
the saddle set equals $\mathrm{gra}(B) = \mathrm{gra}(-\mathrm{rot}_{90})$. -/
theorem saddleSet_rot90Fun :
    saddleSet (ofFun rot90Fun) (.id ℝ (EuclideanSpace ℝ (Fin 2))) (ofFun (-rot90Fun)) =
      graph (ofFun (-rot90Fun)) := by
  ext ⟨x, y⟩
  simp only [mem_saddleSet_iff, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    mem_ofFun_iff, Pi.neg_apply, mem_graph_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, neg_neg], h⟩⟩

/-- **Eckstein–Ferris strict-inclusion counterexample**: for $A = \mathrm{rot}_{90}$,
$L = \mathrm{Id}$, and $B = -\mathrm{rot}_{90}$ on $\mathbb{R}^2$,
$\mathbf{S} = \mathrm{gra}(-A) \subsetneq \mathbb{R}^2 \times \mathbb{R}^2 = Z \times K$. -/
theorem saddleSet_rot90Fun_ssubset :
    saddleSet (ofFun rot90Fun) (.id ℝ (EuclideanSpace ℝ (Fin 2))) (ofFun (-rot90Fun)) ⊂
      primalSol (ofFun rot90Fun) (.id ℝ (EuclideanSpace ℝ (Fin 2))) (ofFun (-rot90Fun)) ×ˢ
        dualSol (ofFun rot90Fun) (.id ℝ (EuclideanSpace ℝ (Fin 2))) (ofFun (-rot90Fun)) := by
  refine ssubset_iff_subset_ne.mpr ⟨saddleSet_subset_prod _ _ _, fun heq ↦ ?_⟩
  let p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (0, WithLp.toLp 2 ![1, 0])
  have hp_rhs : p ∈ primalSol (ofFun rot90Fun) (.id ℝ _) (ofFun (-rot90Fun)) ×ˢ
      dualSol (ofFun rot90Fun) (.id ℝ _) (ofFun (-rot90Fun)) := by
    simp
  rw [← heq, saddleSet_rot90Fun, mem_graph_iff, mem_ofFun_iff] at hp_rhs
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hp_rhs
  simp [p, rot90Fun_apply_zero] at h0

end SkewRotationExample

/-! ### Section 4: Common Zeros and Orthogonal-Projection Separation Example -/

section CommonZeros

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Characterization of common zeros**:
$\mathrm{zer}\,A \cap \mathrm{zer}(L^* B L) \neq \varnothing \iff K \cap \ker L^* \neq \varnothing$.
-/
theorem nonempty_zeroSet_inter_iff_dualSol_inter_ker
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} :
    (zeroSet A ∩ zeroSet (fun x ↦ L.adjoint '' B (L x))).Nonempty ↔
      (dualSol A L B ∩ (LinearMap.ker L.adjoint.toLinearMap : Set Y)).Nonempty := by
  constructor
  · rintro ⟨z, hzA, hzB⟩
    rw [mem_zeroSet_iff] at hzA
    obtain ⟨y, hyB, hy0⟩ := hzB
    refine ⟨y, traverseK_subset_dualSol A L B z (mem_traverseK_iff.mpr ⟨?_, hyB⟩), hy0⟩
    simpa [hy0] using hzA
  · rintro ⟨k, hkK, hk_ker⟩
    have hk0 : L.adjoint k = 0 := hk_ker
    obtain ⟨z, hzA, hzB⟩ := mem_dualSol_iff.mp hkK
    rw [hk0, neg_zero] at hzA
    exact ⟨z, hzA, k, hzB, hk0⟩

/-- Preimage zero-set simplification $\mathrm{zer}(L^{-*} A) = \mathrm{zer}\,A$. -/
theorem zeroSet_preimage_adjoint (A : X → Set X) (L : X →L[ℝ] Y) :
    zeroSet (fun x ↦ L.adjoint ⁻¹' A x) = zeroSet A := by
  ext x; simp [mem_zeroSet_iff]

/-- **Characterization of $0$ as a dual solution**:
$\mathrm{zer}(L^{-*} A) \cap \mathrm{zer}(B L) \neq \varnothing \iff 0 \in K$. -/
theorem nonempty_zeroSet_preimage_inter_iff_zero_mem_dualSol
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} :
    (zeroSet (fun x ↦ L.adjoint ⁻¹' A x) ∩ zeroSet (fun x ↦ B (L x))).Nonempty ↔
      (0 : Y) ∈ dualSol A L B := by
  simp only [Set.Nonempty, mem_inter_iff, mem_zeroSet_iff, mem_preimage, map_zero,
    mem_dualSol_iff, mem_opInv_iff, neg_zero]

/-- Equivalent form $\mathrm{zer}\,A \cap \mathrm{zer}(B L) \neq \varnothing \iff 0 \in K$. -/
theorem nonempty_zeroSet_inter_zeroSet_comp_iff_zero_mem_dualSol
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y} :
    (zeroSet A ∩ zeroSet (fun x ↦ B (L x))).Nonempty ↔ (0 : Y) ∈ dualSol A L B := by
  rw [← zeroSet_preimage_adjoint A L]
  exact nonempty_zeroSet_preimage_inter_iff_zero_mem_dualSol

end CommonZeros

section OrthogonalProjectionExample

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma hasOrthogonalProjection_of_isClosed {U : Submodule ℝ X} (hU : IsClosed (U : Set X)) :
    U.HasOrthogonalProjection := by
  have : CompleteSpace U := hU.completeSpace_coe
  infer_instance

private lemma exists_mem_orthogonal_ne_zero {U : Submodule ℝ X} (hU_closed : IsClosed (U : Set X))
    (hU_ne_top : U ≠ ⊤) : ∃ uPerp ∈ Uᗮ, uPerp ≠ 0 := by
  have : U.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hU_closed
  obtain ⟨x, hxU⟩ : ∃ x : X, x ∉ U := by
    by_contra hall
    push Not at hall
    exact hU_ne_top (Submodule.eq_top_iff'.mpr hall)
  refine ⟨x - U.starProjection x, U.sub_starProjection_mem_orthogonal x, fun hsub ↦ hxU ?_⟩
  rw [sub_eq_zero.mp hsub]
  exact U.starProjection_apply_mem x

omit [CompleteSpace X] in
/-- The orthogonal projection `ofFun ⇑U.starProjection` onto an orthogonal-projection subspace $U$
is maximally monotone on $X$. -/
theorem isMaximalMonotone_ofFun_starProjection (U : Submodule ℝ X) [U.HasOrthogonalProjection] :
    IsMaximalMonotone (ofFun (U.starProjection : X → X)) :=
  isMaximalMonotone_ofFun_continuousLinearMap (S := U.starProjection) fun x ↦ by
    have horth := U.starProjection_inner_eq_zero x (U.starProjection x)
      (U.starProjection_apply_mem x)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at horth
    rw [horth]
    exact sq_nonneg _

omit [CompleteSpace X] in
/-- Any constant single-valued operator `ofFun (fun _ ↦ c)` is maximally monotone on $X$. -/
theorem isMaximalMonotone_ofFun_const (c : X) :
    IsMaximalMonotone (ofFun (fun _ : X ↦ c)) :=
  isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const

/-- Orthogonal projections are self-adjoint: `(U.starProjection).adjoint = U.starProjection`. -/
@[simp, grind =]
theorem adjoint_starProjection (U : Submodule ℝ X) [U.HasOrthogonalProjection] :
    (U.starProjection).adjoint = U.starProjection := by
  refine ((ContinuousLinearMap.eq_adjoint_iff U.starProjection U.starProjection).mpr fun x y ↦ ?_)
    |>.symm
  exact Submodule.inner_starProjection_left_eq_right U x y

/-- For $A = P_U$, $L = P_U$, and $B \equiv u^\perp$ with $u^\perp \in U^\perp$, the primal
solution set is $Z = U^\perp$. -/
theorem primalSol_starProjection_const (U : Submodule ℝ X) [U.HasOrthogonalProjection]
    {uPerp : X} (hu : uPerp ∈ Uᗮ) :
    primalSol (ofFun (U.starProjection : X → X)) U.starProjection (ofFun fun _ : X ↦ uPerp) =
      (Uᗮ : Set X) := by
  have hPu : U.starProjection uPerp = 0 := by
    rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hu
  ext x
  simp only [mem_primalSol_iff, adjoint_starProjection, mem_ofFun_iff]
  refine ⟨fun ⟨y, hy, hx⟩ ↦ ?_, fun hx ↦ ⟨uPerp, rfl, ?_⟩⟩
  · subst hy
    rw [hPu, neg_zero, eq_comm, Submodule.starProjection_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff] at hx
    exact hx
  · rw [hPu, neg_zero, eq_comm, Submodule.starProjection_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact hx

/-- For $A = P_U$, $L = P_U$, and $B \equiv u^\perp$ with $u^\perp \in U^\perp$ and $U \neq \top$
(or any $z \in U^\perp$, such as $0 \in U^\perp$), the dual solution set is $K = \{u^\perp\}$. -/
theorem dualSol_starProjection_const (U : Submodule ℝ X) [U.HasOrthogonalProjection]
    {uPerp : X} (hu : uPerp ∈ Uᗮ) :
    dualSol (ofFun (U.starProjection : X → X)) U.starProjection (ofFun fun _ : X ↦ uPerp) =
      {uPerp} := by
  have hPu : U.starProjection uPerp = 0 := by
    rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hu
  ext y
  simp only [mem_dualSol_iff, adjoint_starProjection, mem_ofFun_iff, mem_opInv_iff,
    mem_singleton_iff]
  refine ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨0, ?_, hy⟩⟩
  subst hy
  simp [hPu]

/-- When $u^\perp \in U^\perp \setminus \{0\}$, $0$ is not a dual solution ($0 \notin K$). -/
theorem zero_notMem_dualSol_starProjection_const (U : Submodule ℝ X) [U.HasOrthogonalProjection]
    {uPerp : X} (hu : uPerp ∈ Uᗮ) (hne : uPerp ≠ 0) :
    (0 : X) ∉
      dualSol (ofFun (U.starProjection : X → X)) U.starProjection (ofFun fun _ : X ↦ uPerp) := by
  rw [dualSol_starProjection_const U hu, mem_singleton_iff]
  exact hne.symm

/-- When $u^\perp \in U^\perp \setminus \{0\}$,
$\mathrm{zer}(L^{-*} A) \cap \mathrm{zer}(B L) = \varnothing$. -/
theorem zeroSet_preimage_inter_starProjection_const_eq_empty (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {uPerp : X} (hu : uPerp ∈ Uᗮ) (hne : uPerp ≠ 0) :
    zeroSet (fun x ↦ U.starProjection.adjoint ⁻¹' ofFun (U.starProjection : X → X) x) ∩
      zeroSet (fun x ↦ (ofFun fun _ : X ↦ uPerp) (U.starProjection x)) = ∅ := by
  rw [← not_nonempty_iff_eq_empty, nonempty_zeroSet_preimage_inter_iff_zero_mem_dualSol]
  exact zero_notMem_dualSol_starProjection_const U hu hne

/-- For $A = P_U$, $L = P_U$, and $B \equiv u^\perp$ with $u^\perp \in U^\perp$, the intersection
$K \cap \ker L^* = \{u^\perp\}$ is nonempty. -/
theorem nonempty_dualSol_inter_ker_starProjection_const (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {uPerp : X} (hu : uPerp ∈ Uᗮ) :
    dualSol (ofFun (U.starProjection : X → X)) U.starProjection (ofFun fun _ : X ↦ uPerp) ∩
        (LinearMap.ker U.starProjection.adjoint.toLinearMap : Set X) = {uPerp} ∧
      (dualSol (ofFun (U.starProjection : X → X)) U.starProjection (ofFun fun _ : X ↦ uPerp) ∩
        (LinearMap.ker U.starProjection.adjoint.toLinearMap : Set X)).Nonempty := by
  have hker : uPerp ∈ (LinearMap.ker U.starProjection.adjoint.toLinearMap : Set X) := by
    rw [adjoint_starProjection]
    change uPerp ∈ U.starProjection.ker
    rwa [Submodule.ker_starProjection]
  have hinter :
      dualSol (ofFun (U.starProjection : X → X)) U.starProjection (ofFun fun _ : X ↦ uPerp) ∩
        (LinearMap.ker U.starProjection.adjoint.toLinearMap : Set X) = {uPerp} := by
    rw [dualSol_starProjection_const U hu, Set.singleton_inter_of_mem hker]
  exact ⟨hinter, hinter ▸ singleton_nonempty uPerp⟩

/-- For $A = P_U$, $L = P_U$, and $B \equiv u^\perp$ with $u^\perp \in U^\perp$, the common-zero
set satisfies $\mathrm{zer}\,A \cap \mathrm{zer}(L^* B L) = U^\perp$. -/
theorem zeroSet_inter_starProjection_const_eq (U : Submodule ℝ X) [U.HasOrthogonalProjection]
    {uPerp : X} (hu : uPerp ∈ Uᗮ) :
    zeroSet (ofFun (U.starProjection : X → X)) ∩
      zeroSet (fun x ↦ U.starProjection.adjoint ''
        (ofFun fun _ : X ↦ uPerp) (U.starProjection x)) = (Uᗮ : Set X) := by
  have hPu : U.starProjection uPerp = 0 := by
    rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hu
  ext x
  simp only [mem_inter_iff, zeroSet_ofFun, Set.mem_ofPred_eq, mem_zeroSet_iff,
    adjoint_starProjection, ofFun_def, image_singleton, hPu, mem_singleton_iff, and_true,
    Submodule.starProjection_apply, Submodule.coe_eq_zero,
    Submodule.orthogonalProjectionOnto_eq_zero_iff, SetLike.mem_coe]

/-- For any proper closed linear subspace $U \neq \top$ of a real Hilbert space $X$, there exists
$u^\perp \in U^\perp \setminus \{0\}$ such that $(A, L, B) = (P_U, P_U, \text{const } u^\perp)$
has common zeros $\mathrm{zer}\,A \cap \mathrm{zer}(L^* B L) = U^\perp \neq \varnothing$ and
$K \cap \ker L^* = \{u^\perp\} \neq \varnothing$, while $0 \notin K$ and
$\mathrm{zer}(L^{-*} A) \cap \mathrm{zer}(B L) = \varnothing$. -/
theorem exists_common_zeros_separation {U : Submodule ℝ X}
    (hU_closed : IsClosed (U : Set X)) (hU_ne_top : U ≠ ⊤) :
    ∃ (_ : U.HasOrthogonalProjection) (uPerp : X),
      uPerp ∈ Uᗮ ∧ uPerp ≠ 0 ∧
        (zeroSet (ofFun (U.starProjection : X → X)) ∩
          zeroSet (fun x ↦ U.starProjection.adjoint ''
            (ofFun fun _ : X ↦ uPerp) (U.starProjection x))).Nonempty ∧
        (0 : X) ∉ dualSol (ofFun (U.starProjection : X → X))
          U.starProjection (ofFun fun _ : X ↦ uPerp) ∧
        zeroSet (fun x ↦ U.starProjection.adjoint ⁻¹' ofFun (U.starProjection : X → X) x) ∩
          zeroSet (fun x ↦ (ofFun fun _ : X ↦ uPerp) (U.starProjection x)) = ∅ := by
  have hProj : U.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hU_closed
  obtain ⟨uPerp, hu, hne⟩ := exists_mem_orthogonal_ne_zero hU_closed hU_ne_top
  refine ⟨hProj, uPerp, hu, hne, ?_, zero_notMem_dualSol_starProjection_const U hu hne,
    zeroSet_preimage_inter_starProjection_const_eq_empty U hu hne⟩
  rw [zeroSet_inter_starProjection_const_eq U hu]
  exact ⟨uPerp, hu⟩

/-- Concrete intended-domain witness on `EuclideanSpace ℝ (Fin 2)` separating the two common-zero
propositions: $U = \mathbb{R} e_0$ is a proper closed subspace and $u^\perp = e_1 \in U^\perp
\setminus \{0\}$ yields $\mathrm{zer}\,A \cap \mathrm{zer}(L^* B L) = U^\perp \neq \varnothing$
while $0 \notin K = \{e_1\}$ and $\mathrm{zer}(L^{-*} A) \cap \mathrm{zer}(B L) = \varnothing$. -/
theorem exists_common_zeros_separation_fin2 :
    ∃ (U : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (_ : U.HasOrthogonalProjection)
      (uPerp : EuclideanSpace ℝ (Fin 2)),
      IsClosed (U : Set (EuclideanSpace ℝ (Fin 2))) ∧ U ≠ ⊤ ∧ uPerp ∈ Uᗮ ∧ uPerp ≠ 0 ∧
        (zeroSet (ofFun (U.starProjection : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) ∩
          zeroSet (fun x ↦ U.starProjection.adjoint ''
            (ofFun fun _ : EuclideanSpace ℝ (Fin 2) ↦ uPerp) (U.starProjection x))).Nonempty ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∉ dualSol
          (ofFun (U.starProjection : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
          U.starProjection (ofFun fun _ : EuclideanSpace ℝ (Fin 2) ↦ uPerp) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  have hU_closed : IsClosed (U : Set (EuclideanSpace ℝ (Fin 2))) := U.isClosed_of_finiteDimensional
  have hProj : U.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hU_closed
  have he₁_orth : e₁ ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀, e₁]
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    simp [e₁] at h1
  have hU_ne_top : U ≠ ⊤ := by
    intro htop
    rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at he₁_orth
    exact he₁_ne he₁_orth
  refine ⟨U, hProj, e₁, hU_closed, hU_ne_top, he₁_orth, he₁_ne, ?_,
    zero_notMem_dualSol_starProjection_const U he₁_orth he₁_ne⟩
  rw [zeroSet_inter_starProjection_const_eq U he₁_orth]
  exact ⟨e₁, he₁_orth⟩

end OrthogonalProjectionExample

end Papers.arxiv_2412_11880
