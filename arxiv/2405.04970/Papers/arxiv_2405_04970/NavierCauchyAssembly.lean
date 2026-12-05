module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Strniša, Mitja Jančič, Gregor Kosec,
   "Numerical analysis of small-strain elasto-plastic deformation using local Radial Basis
   Function approximation with Picard iteration", arXiv:2405.04970 (v1),
   https://arxiv.org/abs/2405.04970v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04970.RbfFdDiscretization

/-!
# Global Navier–Cauchy Sparse Block Assembly and Cubic-PHS Stencil Witnesses

This module formalizes the global $2N \times 2N$ Navier–Cauchy sparse block assembly and
explicit cubic-unisolvent stencil witnesses from Section 3 of Strniša, Jančič, and Kosec
(`arXiv:2405.04970v1`), building on `Papers.arxiv_2405_04970.RbfFdDiscretization`:

1. **Global $2N \times 2N$ Navier–Cauchy sparse block system assembly**: node classification
   `NodeKind` covering interior, traction, essential, and roller-symmetry boundary nodes, local
   stencil scatter `scatterStencilWeights`, assembled block matrix `navierCauchyGlobalMatrix`,
   row sparsity bounds ($\le 2n$ nonzeros per row and $\le 1$ on essential rows), exact discrete
   operator action, global polynomial consistency and exact nodal reproduction, and the global
   discrete error equation.
2. **Active cubic-unisolvent witnesses ($k = 3, m = 3, n = 20$)**: explicit 10-node triangular
   lattice witness `tenPointStencilFinTwo`, invariance of unisolvency under stencil extension
   (`isPolyUnisolventOn_of_comp`), and a 20-node cubic-unisolvent cubic-PHS invertible saddle
   witness `twentyPointStencilFinTwo`.

## Main declarations

* `Papers.arxiv_2405_04970.NodeKind`,
  `Papers.arxiv_2405_04970.scatterStencilWeights`,
  `Papers.arxiv_2405_04970.navierCauchyGlobalMatrix`,
  `Papers.arxiv_2405_04970.card_row_support_navierCauchyGlobalMatrix_le`,
  `Papers.arxiv_2405_04970.navierCauchyGlobalMatrix_mulVec_of_mem_euclideanPolySubspace`,
  `Papers.arxiv_2405_04970.navierCauchyGlobalMatrix_mulVec_solError_eq`,
  `Papers.arxiv_2405_04970.solError_eq_inv_mulVec_navierCauchyTruncationError`.
* `Papers.arxiv_2405_04970.tenPointStencilFinTwo`,
  `Papers.arxiv_2405_04970.isUnit_phsSaddleMatrix_tenPoint_fin_two_deg_three`,
  `Papers.arxiv_2405_04970.isPolyUnisolventOn_of_comp`,
  `Papers.arxiv_2405_04970.twentyPointStencilFinTwo`,
  `Papers.arxiv_2405_04970.isUnit_phsSaddleMatrix_twentyPoint_fin_two_deg_three`.

## Source correspondence

`paper_plasticity_2d.tex` (Sections 3.3–3.4 & 4,
`arXiv:2405.04970v1`):
* Section 3.3 & Section 4: `NodeKind`, `scatterStencilWeights`,
  `navierCauchyBlock11`, `navierCauchyBlock12`, `navierCauchyBlock21`,
  `navierCauchyBlock22`, `navierCauchyGlobalMatrix`, `navierCauchyOp1`, `navierCauchyOp2`,
  `elasticTraction1`, `elasticTraction2`, `navierCauchyExactRhs`,
  `card_row_support_navierCauchyGlobalMatrix_le`,
  `navierCauchyGlobalMatrix_mulVec_of_mem_euclideanPolySubspace`,
  `navierCauchyGlobalMatrix_mulVec_solError_eq`.
* Section 3.2 & 3.4: `tenPointStencilFinTwo`,
  `isUnit_phsSaddleMatrix_tenPoint_fin_two_deg_three`, `isPolyUnisolventOn_of_comp`,
  `twentyPointStencilFinTwo`, `isUnit_phsSaddleMatrix_twentyPoint_fin_two_deg_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04970

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

/-! ### 1. Global 2N × 2N Navier–Cauchy Sparse Block System Assembly -/

section GlobalAssembly

/-- Boundary and interior node classification for the planar Navier–Cauchy collocation system,
including mixed roller-symmetry boundary walls (`x = 0` and `y = 0`). -/
inductive NodeKind : Type where
  /-- Interior domain node enforcing the Navier–Cauchy equilibrium equations in both components. -/
  | InteriorNode
  /-- Neumann traction boundary node with outward unit normal `n`, enforcing `σ n = t₀`. -/
  | TractionNode (n : EuclideanSpace ℝ (Fin 2))
  /-- Essential Dirichlet boundary node prescribing both displacement components `uₓ, u_y`. -/
  | EssentialNode
  /-- Left roller-symmetry wall (`x = 0`, outward normal `(-1, 0)`): `uₓ` essential in row 1
  and shear traction `(σ n)_y` in row 2. -/
  | RollerXFixedNode
  /-- Bottom roller-symmetry wall (`y = 0`, outward normal `(0, -1)`): shear traction `(σ n)ₓ`
  in row 1 and `u_y` essential in row 2. -/
  | RollerYFixedNode

/-- Embed a local `Fin n` stencil weight vector `w` into the global `κ`-indexed row via
`stencil : Fin n → κ` (summing over preimages so the contraction identity holds unconditionally,
even before assuming stencil injectivity). -/
def scatterStencilWeights {κ : Type*} [DecidableEq κ] {n : ℕ}
    (stencil : Fin n → κ) (w : Fin n → ℝ) (j : κ) : ℝ :=
  ∑ k : Fin n, if stencil k = j then w k else 0

/-- Definitional formula for `scatterStencilWeights`. -/
theorem scatterStencilWeights_def {κ : Type*} [DecidableEq κ] {n : ℕ}
    (stencil : Fin n → κ) (w : Fin n → ℝ) (j : κ) :
    scatterStencilWeights stencil w j = ∑ k : Fin n, if stencil k = j then w k else 0 := rfl

/-- Unconditional contraction of `scatterStencilWeights` against any nodal vector `f`. -/
theorem sum_scatterStencilWeights_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (stencil : Fin n → κ) (w : Fin n → ℝ) (f : κ → ℝ) :
    ∑ j : κ, scatterStencilWeights stencil w j * f j = ∑ k : Fin n, w k * f (stencil k) := by
  simp only [scatterStencilWeights_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [ite_mul, zero_mul]

/-- The nonzero support of `scatterStencilWeights stencil w` lies inside the image of `stencil`
and therefore has cardinality at most `n`. -/
theorem card_support_scatterStencilWeights_le {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (stencil : Fin n → κ) (w : Fin n → ℝ) :
    (Finset.univ.filter fun j ↦ scatterStencilWeights stencil w j ≠ 0).card ≤ n := by
  have hsub : (Finset.univ.filter fun j ↦ scatterStencilWeights stencil w j ≠ 0) ⊆
      Finset.univ.image stencil := by
    intro j hj
    have hne : scatterStencilWeights stencil w j ≠ 0 := (Finset.mem_filter.mp hj).2
    by_contra hnot
    apply hne
    rw [scatterStencilWeights_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : stencil k ≠ j := fun h ↦ hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h⟩)
    simp [hk]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- On an injective stencil, `scatterStencilWeights` evaluates to `w k` at `stencil k`. -/
@[simp]
theorem scatterStencilWeights_apply_of_injective {κ : Type*} [DecidableEq κ] {n : ℕ}
    {stencil : Fin n → κ} (hs : Function.Injective stencil) (w : Fin n → ℝ) (k : Fin n) :
    scatterStencilWeights stencil w (stencil k) = w k := by
  rw [scatterStencilWeights_def]; simp [hs.eq_iff]

/-- Off the stencil range, `scatterStencilWeights` vanishes identically. -/
theorem scatterStencilWeights_of_notMem {κ : Type*} [DecidableEq κ] {n : ℕ}
    (stencil : Fin n → κ) (w : Fin n → ℝ) {j : κ} (hj : j ∉ Set.range stencil) :
    scatterStencilWeights stencil w j = 0 := by
  rw [scatterStencilWeights_def]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [show stencil k ≠ j from fun h ↦ hj ⟨k, h⟩]

/-- Local stencil weights for `uₓ` in row 1 of a traction node with normal `nv`. -/
noncomputable def tractionWeights11 (lam mu : ℝ) (ℓ deg : ℕ) {n : ℕ}
    (xLoc : Fin n → EuclideanSpace ℝ (Fin 2)) (xc nv : EuclideanSpace ℝ (Fin 2))
    (k : Fin n) : ℝ :=
  mu * nv 1 * phsDyWeights ℓ deg xLoc xc k +
    (2 * mu + lam) * nv 0 * phsDxWeights ℓ deg xLoc xc k

/-- Local stencil weights for `u_y` in row 1 of a traction node with normal `nv`. -/
noncomputable def tractionWeights12 (lam mu : ℝ) (ℓ deg : ℕ) {n : ℕ}
    (xLoc : Fin n → EuclideanSpace ℝ (Fin 2)) (xc nv : EuclideanSpace ℝ (Fin 2))
    (k : Fin n) : ℝ :=
  lam * nv 0 * phsDyWeights ℓ deg xLoc xc k + mu * nv 1 * phsDxWeights ℓ deg xLoc xc k

/-- Local stencil weights for `uₓ` in row 2 of a traction node with normal `nv`. -/
noncomputable def tractionWeights21 (lam mu : ℝ) (ℓ deg : ℕ) {n : ℕ}
    (xLoc : Fin n → EuclideanSpace ℝ (Fin 2)) (xc nv : EuclideanSpace ℝ (Fin 2))
    (k : Fin n) : ℝ :=
  mu * nv 0 * phsDyWeights ℓ deg xLoc xc k + lam * nv 1 * phsDxWeights ℓ deg xLoc xc k

/-- Local stencil weights for `u_y` in row 2 of a traction node with normal `nv`. -/
noncomputable def tractionWeights22 (lam mu : ℝ) (ℓ deg : ℕ) {n : ℕ}
    (xLoc : Fin n → EuclideanSpace ℝ (Fin 2)) (xc nv : EuclideanSpace ℝ (Fin 2))
    (k : Fin n) : ℝ :=
  mu * nv 0 * phsDxWeights ℓ deg xLoc xc k +
    (2 * mu + lam) * nv 1 * phsDyWeights ℓ deg xLoc xc k

/-- Global sparse block `W₁₁` acting on the `uₓ` component in the first equilibrium/BC row. -/
noncomputable def navierCauchyBlock11 {κ : Type*} [DecidableEq κ] {n : ℕ}
    (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    let xLoc := fun k ↦ nodes (stencil i k)
    let xc := nodes i
    match kind i with
    | .InteriorNode => scatterStencilWeights (stencil i)
        (fun k ↦ (lam + 2 * mu) * phsDxxWeights ℓ deg xLoc xc k +
          mu * phsDyyWeights ℓ deg xLoc xc k) j
    | .TractionNode nv => scatterStencilWeights (stencil i)
        (tractionWeights11 lam mu ℓ deg xLoc xc nv) j
    | .EssentialNode => if i = j then 1 else 0
    | .RollerXFixedNode => if i = j then 1 else 0
    | .RollerYFixedNode => scatterStencilWeights (stencil i)
        (tractionWeights11 lam mu ℓ deg xLoc xc !₂[0, -1]) j

/-- Global sparse block `W₁₂` acting on the `u_y` component in the first equilibrium/BC row. -/
noncomputable def navierCauchyBlock12 {κ : Type*} [DecidableEq κ] {n : ℕ}
    (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    let xLoc := fun k ↦ nodes (stencil i k)
    let xc := nodes i
    match kind i with
    | .InteriorNode => scatterStencilWeights (stencil i)
        (fun k ↦ (lam + mu) * phsDxyWeights ℓ deg xLoc xc k) j
    | .TractionNode nv => scatterStencilWeights (stencil i)
        (tractionWeights12 lam mu ℓ deg xLoc xc nv) j
    | .EssentialNode => 0
    | .RollerXFixedNode => 0
    | .RollerYFixedNode => scatterStencilWeights (stencil i)
        (tractionWeights12 lam mu ℓ deg xLoc xc !₂[0, -1]) j

/-- Global sparse block `W₂₁` acting on the `uₓ` component in the second equilibrium/BC row. -/
noncomputable def navierCauchyBlock21 {κ : Type*} [DecidableEq κ] {n : ℕ}
    (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    let xLoc := fun k ↦ nodes (stencil i k)
    let xc := nodes i
    match kind i with
    | .InteriorNode => scatterStencilWeights (stencil i)
        (fun k ↦ (lam + mu) * phsDxyWeights ℓ deg xLoc xc k) j
    | .TractionNode nv => scatterStencilWeights (stencil i)
        (tractionWeights21 lam mu ℓ deg xLoc xc nv) j
    | .EssentialNode => 0
    | .RollerXFixedNode => scatterStencilWeights (stencil i)
        (tractionWeights21 lam mu ℓ deg xLoc xc !₂[-1, 0]) j
    | .RollerYFixedNode => 0

/-- Global sparse block `W₂₂` acting on the `u_y` component in the second equilibrium/BC row. -/
noncomputable def navierCauchyBlock22 {κ : Type*} [DecidableEq κ] {n : ℕ}
    (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    let xLoc := fun k ↦ nodes (stencil i k)
    let xc := nodes i
    match kind i with
    | .InteriorNode => scatterStencilWeights (stencil i)
        (fun k ↦ mu * phsDxxWeights ℓ deg xLoc xc k +
          (lam + 2 * mu) * phsDyyWeights ℓ deg xLoc xc k) j
    | .TractionNode nv => scatterStencilWeights (stencil i)
        (tractionWeights22 lam mu ℓ deg xLoc xc nv) j
    | .EssentialNode => if i = j then 1 else 0
    | .RollerXFixedNode => scatterStencilWeights (stencil i)
        (tractionWeights22 lam mu ℓ deg xLoc xc !₂[-1, 0]) j
    | .RollerYFixedNode => if i = j then 1 else 0

/-- The assembled global $2N \times 2N$ Navier–Cauchy block system matrix
`Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂`. -/
noncomputable def navierCauchyGlobalMatrix {κ : Type*} [DecidableEq κ] {n : ℕ}
    (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
  Matrix.fromBlocks
    (navierCauchyBlock11 lam mu ℓ deg nodes stencil kind)
    (navierCauchyBlock12 lam mu ℓ deg nodes stencil kind)
    (navierCauchyBlock21 lam mu ℓ deg nodes stencil kind)
    (navierCauchyBlock22 lam mu ℓ deg nodes stencil kind)

/-- Definitional formula for `navierCauchyGlobalMatrix`. -/
theorem navierCauchyGlobalMatrix_def {κ : Type*} [DecidableEq κ] {n : ℕ}
    (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind) :
    navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind =
      Matrix.fromBlocks
        (navierCauchyBlock11 lam mu ℓ deg nodes stencil kind)
        (navierCauchyBlock12 lam mu ℓ deg nodes stencil kind)
        (navierCauchyBlock21 lam mu ℓ deg nodes stencil kind)
        (navierCauchyBlock22 lam mu ℓ deg nodes stencil kind) := rfl

private lemma card_sum_elim_le {κ : Type*} [Fintype κ] (f g : κ → ℝ) {a b : ℕ}
    (ha : (Finset.univ.filter fun j ↦ f j ≠ 0).card ≤ a)
    (hb : (Finset.univ.filter fun j ↦ g j ≠ 0).card ≤ b) :
    (Finset.univ.filter fun c : κ ⊕ κ ↦ Sum.elim f g c ≠ 0).card ≤ a + b := by
  classical
  let s1 : Finset (κ ⊕ κ) := (Finset.univ.filter fun j ↦ f j ≠ 0).image Sum.inl
  let s2 : Finset (κ ⊕ κ) := (Finset.univ.filter fun j ↦ g j ≠ 0).image Sum.inr
  have hsub : (Finset.univ.filter fun c : κ ⊕ κ ↦ Sum.elim f g c ≠ 0) ⊆ s1 ∪ s2 := by
    intro c hc
    have hne := (Finset.mem_filter.mp hc).2
    cases c with
    | inl j =>
      exact Finset.mem_union_left s2
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩, rfl⟩)
    | inr j =>
      exact Finset.mem_union_right s1
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩, rfl⟩)
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le s1 s2)).trans
    (Nat.add_le_add (Finset.card_image_le.trans ha) (Finset.card_image_le.trans hb))

private lemma card_filter_ite_eq_one_le {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) :
    (Finset.univ.filter fun j : κ ↦ (if i = j then (1 : ℝ) else 0) ≠ 0).card ≤ 1 := by
  have hsub : (Finset.univ.filter fun j : κ ↦ (if i = j then (1 : ℝ) else 0) ≠ 0) ⊆ {i} := by
    intro j hj
    have hne := (Finset.mem_filter.mp hj).2
    by_cases hij : i = j
    · subst hij; exact Finset.mem_singleton_self i
    · simp [hij] at hne
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma card_sum_elim_scatter_le {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (st : Fin n → κ) (w₁ w₂ : Fin n → ℝ) :
    (Finset.univ.filter fun c : κ ⊕ κ ↦
        Sum.elim (scatterStencilWeights st w₁) (scatterStencilWeights st w₂) c ≠ 0).card ≤
      2 * n := by
  rw [two_mul]
  exact card_sum_elim_le _ _ (card_support_scatterStencilWeights_le st w₁)
    (card_support_scatterStencilWeights_le st w₂)

/-- **Row sparsity bound for `navierCauchyGlobalMatrix`**: every row has at most `max (2 * n) 1`
nonzero entries (and at most `2 * n` when `1 ≤ n`), with at most `1` nonzero entry on essential
Dirichlet rows (`EssentialNode`, row 1 of `RollerXFixedNode`, and row 2 of `RollerYFixedNode`). -/
theorem card_row_support_navierCauchyGlobalMatrix_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind) (r : κ ⊕ κ) :
    (Finset.univ.filter fun c : κ ⊕ κ ↦
        navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind r c ≠ 0).card ≤
      max (2 * n) 1 ∧
      (∀ i, r = Sum.inl i → kind i = .EssentialNode ∨ kind i = .RollerXFixedNode →
        (Finset.univ.filter fun c : κ ⊕ κ ↦
          navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind r c ≠ 0).card ≤ 1) ∧
      (∀ i, r = Sum.inr i → kind i = .EssentialNode ∨ kind i = .RollerYFixedNode →
        (Finset.univ.filter fun c : κ ⊕ κ ↦
          navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind r c ≠ 0).card ≤ 1) := by
  classical
  cases r with
  | inl i =>
    have heq : (fun c : κ ⊕ κ ↦ navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind
        (Sum.inl i) c) = Sum.elim
          (navierCauchyBlock11 lam mu ℓ deg nodes stencil kind i)
          (navierCauchyBlock12 lam mu ℓ deg nodes stencil kind i) := by
      ext c; cases c <;> rfl
    simp_rw [heq]
    have hsc : ∀ w₁ w₂ : Fin n → ℝ,
        navierCauchyBlock11 lam mu ℓ deg nodes stencil kind i =
          scatterStencilWeights (stencil i) w₁ →
        navierCauchyBlock12 lam mu ℓ deg nodes stencil kind i =
          scatterStencilWeights (stencil i) w₂ →
        (Finset.univ.filter fun c : κ ⊕ κ ↦ Sum.elim
          (navierCauchyBlock11 lam mu ℓ deg nodes stencil kind i)
          (navierCauchyBlock12 lam mu ℓ deg nodes stencil kind i) c ≠ 0).card ≤ 2 * n := by
      intro w₁ w₂ h1 h2; rw [h1, h2]; exact card_sum_elim_scatter_le (stencil i) w₁ w₂
    have hess : kind i = .EssentialNode ∨ kind i = .RollerXFixedNode →
        (Finset.univ.filter fun c : κ ⊕ κ ↦ Sum.elim
          (navierCauchyBlock11 lam mu ℓ deg nodes stencil kind i)
          (navierCauchyBlock12 lam mu ℓ deg nodes stencil kind i) c ≠ 0).card ≤ 1 := by
      intro hkind
      have h1 : navierCauchyBlock11 lam mu ℓ deg nodes stencil kind i =
          fun j ↦ if i = j then 1 else 0 := by
        ext j; rcases hkind with hk | hk <;> simp [navierCauchyBlock11, hk]
      have h2 : navierCauchyBlock12 lam mu ℓ deg nodes stencil kind i = 0 := by
        ext j; rcases hkind with hk | hk <;> simp [navierCauchyBlock12, hk]
      rw [h1, h2]
      exact card_sum_elim_le (fun j ↦ if i = j then (1 : ℝ) else 0) (0 : κ → ℝ)
        (card_filter_ite_eq_one_le i)
        (by simp : (Finset.univ.filter fun j : κ ↦ (0 : κ → ℝ) j ≠ 0).card ≤ 0)
    have hmain : (Finset.univ.filter fun c : κ ⊕ κ ↦ Sum.elim
        (navierCauchyBlock11 lam mu ℓ deg nodes stencil kind i)
        (navierCauchyBlock12 lam mu ℓ deg nodes stencil kind i) c ≠ 0).card ≤ max (2 * n) 1 := by
      let xLoc := fun k ↦ nodes (stencil i k)
      let xc := nodes i
      cases hk : kind i with
      | InteriorNode =>
        exact (hsc (fun k ↦ (lam + 2 * mu) * phsDxxWeights ℓ deg xLoc xc k +
            mu * phsDyyWeights ℓ deg xLoc xc k)
          (fun k ↦ (lam + mu) * phsDxyWeights ℓ deg xLoc xc k)
          (by ext j; simp [navierCauchyBlock11, hk, xLoc, xc])
          (by ext j; simp [navierCauchyBlock12, hk, xLoc, xc])).trans (le_max_left _ _)
      | TractionNode nv =>
        exact (hsc (tractionWeights11 lam mu ℓ deg xLoc xc nv)
          (tractionWeights12 lam mu ℓ deg xLoc xc nv)
          (by ext j; simp [navierCauchyBlock11, hk, xLoc, xc])
          (by ext j; simp [navierCauchyBlock12, hk, xLoc, xc])).trans (le_max_left _ _)
      | EssentialNode => exact (hess (Or.inl hk)).trans (le_max_right _ _)
      | RollerXFixedNode => exact (hess (Or.inr hk)).trans (le_max_right _ _)
      | RollerYFixedNode =>
        exact (hsc (tractionWeights11 lam mu ℓ deg xLoc xc !₂[0, -1])
          (tractionWeights12 lam mu ℓ deg xLoc xc !₂[0, -1])
          (by ext j; simp [navierCauchyBlock11, hk, xLoc, xc])
          (by ext j; simp [navierCauchyBlock12, hk, xLoc, xc])).trans (le_max_left _ _)
    refine ⟨hmain, fun i' hi' hkind ↦ ?_, fun _ hcon _ ↦ (Sum.inl_ne_inr hcon).elim⟩
    cases Sum.inl.inj hi'; exact hess hkind
  | inr i =>
    have heq : (fun c : κ ⊕ κ ↦ navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind
        (Sum.inr i) c) = Sum.elim
          (navierCauchyBlock21 lam mu ℓ deg nodes stencil kind i)
          (navierCauchyBlock22 lam mu ℓ deg nodes stencil kind i) := by
      ext c; cases c <;> rfl
    simp_rw [heq]
    have hsc : ∀ w₁ w₂ : Fin n → ℝ,
        navierCauchyBlock21 lam mu ℓ deg nodes stencil kind i =
          scatterStencilWeights (stencil i) w₁ →
        navierCauchyBlock22 lam mu ℓ deg nodes stencil kind i =
          scatterStencilWeights (stencil i) w₂ →
        (Finset.univ.filter fun c : κ ⊕ κ ↦ Sum.elim
          (navierCauchyBlock21 lam mu ℓ deg nodes stencil kind i)
          (navierCauchyBlock22 lam mu ℓ deg nodes stencil kind i) c ≠ 0).card ≤ 2 * n := by
      intro w₁ w₂ h1 h2; rw [h1, h2]; exact card_sum_elim_scatter_le (stencil i) w₁ w₂
    have hess : kind i = .EssentialNode ∨ kind i = .RollerYFixedNode →
        (Finset.univ.filter fun c : κ ⊕ κ ↦ Sum.elim
          (navierCauchyBlock21 lam mu ℓ deg nodes stencil kind i)
          (navierCauchyBlock22 lam mu ℓ deg nodes stencil kind i) c ≠ 0).card ≤ 1 := by
      intro hkind
      have h1 : navierCauchyBlock21 lam mu ℓ deg nodes stencil kind i = 0 := by
        ext j; rcases hkind with hk | hk <;> simp [navierCauchyBlock21, hk]
      have h2 : navierCauchyBlock22 lam mu ℓ deg nodes stencil kind i =
          fun j ↦ if i = j then 1 else 0 := by
        ext j; rcases hkind with hk | hk <;> simp [navierCauchyBlock22, hk]
      rw [h1, h2]
      exact card_sum_elim_le (0 : κ → ℝ) (fun j ↦ if i = j then (1 : ℝ) else 0)
        (by simp : (Finset.univ.filter fun j : κ ↦ (0 : κ → ℝ) j ≠ 0).card ≤ 0)
        (card_filter_ite_eq_one_le i)
    have hmain : (Finset.univ.filter fun c : κ ⊕ κ ↦ Sum.elim
        (navierCauchyBlock21 lam mu ℓ deg nodes stencil kind i)
        (navierCauchyBlock22 lam mu ℓ deg nodes stencil kind i) c ≠ 0).card ≤ max (2 * n) 1 := by
      let xLoc := fun k ↦ nodes (stencil i k)
      let xc := nodes i
      cases hk : kind i with
      | InteriorNode =>
        exact (hsc (fun k ↦ (lam + mu) * phsDxyWeights ℓ deg xLoc xc k)
          (fun k ↦ mu * phsDxxWeights ℓ deg xLoc xc k +
            (lam + 2 * mu) * phsDyyWeights ℓ deg xLoc xc k)
          (by ext j; simp [navierCauchyBlock21, hk, xLoc, xc])
          (by ext j; simp [navierCauchyBlock22, hk, xLoc, xc])).trans (le_max_left _ _)
      | TractionNode nv =>
        exact (hsc (tractionWeights21 lam mu ℓ deg xLoc xc nv)
          (tractionWeights22 lam mu ℓ deg xLoc xc nv)
          (by ext j; simp [navierCauchyBlock21, hk, xLoc, xc])
          (by ext j; simp [navierCauchyBlock22, hk, xLoc, xc])).trans (le_max_left _ _)
      | EssentialNode => exact (hess (Or.inl hk)).trans (le_max_right _ _)
      | RollerXFixedNode =>
        exact (hsc (tractionWeights21 lam mu ℓ deg xLoc xc !₂[-1, 0])
          (tractionWeights22 lam mu ℓ deg xLoc xc !₂[-1, 0])
          (by ext j; simp [navierCauchyBlock21, hk, xLoc, xc])
          (by ext j; simp [navierCauchyBlock22, hk, xLoc, xc])).trans (le_max_left _ _)
      | RollerYFixedNode => exact (hess (Or.inr hk)).trans (le_max_right _ _)
    refine ⟨hmain, fun _ hcon _ ↦ (Sum.inr_ne_inl hcon).elim, fun i' hi' hkind ↦ ?_⟩
    cases Sum.inr.inj hi'; exact hess hkind

/-- Continuous first-component Navier–Cauchy differential operator at `x`:
`(λ + 2μ) ∂_{xx} uₓ + μ ∂_{yy} uₓ + (λ + μ) ∂_x ∂_y u_y`. -/
noncomputable def navierCauchyOp1 (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lam + 2 * mu) * TauCeti.PDE.partialDeriv 0 (TauCeti.PDE.partialDeriv 0 (fun z ↦ u z 0)) x +
    mu * TauCeti.PDE.partialDeriv 1 (TauCeti.PDE.partialDeriv 1 (fun z ↦ u z 0)) x +
    (lam + mu) * TauCeti.PDE.partialDeriv 0 (TauCeti.PDE.partialDeriv 1 (fun z ↦ u z 1)) x

/-- Continuous second-component Navier–Cauchy differential operator at `x`:
`(λ + μ) ∂_x ∂_y uₓ + μ ∂_{xx} u_y + (λ + 2μ) ∂_{yy} u_y`. -/
noncomputable def navierCauchyOp2 (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lam + mu) * TauCeti.PDE.partialDeriv 0 (TauCeti.PDE.partialDeriv 1 (fun z ↦ u z 0)) x +
    mu * TauCeti.PDE.partialDeriv 0 (TauCeti.PDE.partialDeriv 0 (fun z ↦ u z 1)) x +
    (lam + 2 * mu) * TauCeti.PDE.partialDeriv 1 (TauCeti.PDE.partialDeriv 1 (fun z ↦ u z 1)) x

private lemma partialDeriv_spatialDiv_fin_two
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) (a : Fin 2) :
    TauCeti.PDE.partialDeriv a (TauCeti.PDE.spatialDiv u) x =
      TauCeti.PDE.partialDeriv a (TauCeti.PDE.partialDeriv 0 (fun w ↦ u w 0)) x +
        TauCeti.PDE.partialDeriv a (TauCeti.PDE.partialDeriv 1 (fun w ↦ u w 1)) x := by
  have hu0 : ContDiffAt ℝ 2 (fun z ↦ u z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp x hu
  have hu1 : ContDiffAt ℝ 2 (fun z ↦ u z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp x hu
  have hdiv : TauCeti.PDE.spatialDiv u =ᶠ[𝓝 x]
      fun z ↦ TauCeti.PDE.partialDeriv 0 (fun w ↦ u w 0) z +
        TauCeti.PDE.partialDeriv 1 (fun w ↦ u w 1) z :=
    Filter.Eventually.of_forall fun z ↦ by rw [TauCeti.PDE.spatialDiv_apply, Fin.sum_univ_two]
  rw [TauCeti.PDE.partialDeriv_congr_nhds a hdiv]
  exact TauCeti.PDE.partialDeriv_add a
    ((PaperLib.Analysis.PDE.ContDiffAt.partialDeriv hu0 (m := 1)
      (by norm_num) 0).differentiableAt (by norm_num))
    ((PaperLib.Analysis.PDE.ContDiffAt.partialDeriv hu1 (m := 1)
      (by norm_num) 1).differentiableAt (by norm_num))

/-- Equivalence of `navierCauchyOp1` with `(λ + μ) ∂_x(∇·u) + μ Δuₓ` for `C²` fields. -/
theorem navierCauchyOp1_eq_grad_div_add_laplacian (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) :
    navierCauchyOp1 lam mu u x =
      (lam + mu) * TauCeti.PDE.partialDeriv 0 (TauCeti.PDE.spatialDiv u) x +
        mu * Δ (fun z ↦ u z 0) x := by
  have hu0 : ContDiffAt ℝ 2 (fun z ↦ u z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp x hu
  rw [partialDeriv_spatialDiv_fin_two hu 0,
    TauCeti.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu0, Fin.sum_univ_two]
  unfold navierCauchyOp1; ring

/-- Equivalence of `navierCauchyOp2` with `(λ + μ) ∂_y(∇·u) + μ Δu_y` for `C²` fields. -/
theorem navierCauchyOp2_eq_grad_div_add_laplacian (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) :
    navierCauchyOp2 lam mu u x =
      (lam + mu) * TauCeti.PDE.partialDeriv 1 (TauCeti.PDE.spatialDiv u) x +
        mu * Δ (fun z ↦ u z 1) x := by
  have hu0 : ContDiffAt ℝ 2 (fun z ↦ u z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp x hu
  have hu1 : ContDiffAt ℝ 2 (fun z ↦ u z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp x hu
  rw [partialDeriv_spatialDiv_fin_two hu 1, TauCeti.PDE.partialDeriv_comm hu0 1 0,
    TauCeti.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hu1, Fin.sum_univ_two]
  unfold navierCauchyOp2; ring

/-- Continuous first component `(σ(u) n)ₓ` of the boundary traction vector at `x`. -/
noncomputable def elasticTraction1 (lam mu : ℝ) (nv : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mu * nv 1 * TauCeti.PDE.partialDeriv 1 (fun z ↦ u z 0) x +
    (2 * mu + lam) * nv 0 * TauCeti.PDE.partialDeriv 0 (fun z ↦ u z 0) x +
    lam * nv 0 * TauCeti.PDE.partialDeriv 1 (fun z ↦ u z 1) x +
    mu * nv 1 * TauCeti.PDE.partialDeriv 0 (fun z ↦ u z 1) x

/-- Continuous second component `(σ(u) n)_y` of the boundary traction vector at `x`. -/
noncomputable def elasticTraction2 (lam mu : ℝ) (nv : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mu * nv 0 * TauCeti.PDE.partialDeriv 1 (fun z ↦ u z 0) x +
    lam * nv 1 * TauCeti.PDE.partialDeriv 0 (fun z ↦ u z 0) x +
    mu * nv 0 * TauCeti.PDE.partialDeriv 0 (fun z ↦ u z 1) x +
    (2 * mu + lam) * nv 1 * TauCeti.PDE.partialDeriv 1 (fun z ↦ u z 1) x

/-- Continuous Navier–Cauchy BVP evaluation vector for a displacement field `u` at all nodes. -/
noncomputable def navierCauchyExactRhs {κ : Type*} (lam mu : ℝ)
    (nodes : κ → EuclideanSpace ℝ (Fin 2)) (kind : κ → NodeKind)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : κ ⊕ κ → ℝ :=
  Sum.elim
    (fun i ↦ match kind i with
      | .InteriorNode => navierCauchyOp1 lam mu u (nodes i)
      | .TractionNode nv => elasticTraction1 lam mu nv u (nodes i)
      | .EssentialNode => u (nodes i) 0
      | .RollerXFixedNode => u (nodes i) 0
      | .RollerYFixedNode => elasticTraction1 lam mu !₂[0, -1] u (nodes i))
    (fun i ↦ match kind i with
      | .InteriorNode => navierCauchyOp2 lam mu u (nodes i)
      | .TractionNode nv => elasticTraction2 lam mu nv u (nodes i)
      | .EssentialNode => u (nodes i) 1
      | .RollerXFixedNode => elasticTraction2 lam mu !₂[-1, 0] u (nodes i)
      | .RollerYFixedNode => u (nodes i) 1)

/-- Discrete local evaluation on row 1 (`Sum.inl i`) of `navierCauchyGlobalMatrix`. -/
theorem navierCauchyGlobalMatrix_mulVec_apply_inl {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind) (uVec vVec : κ → ℝ) (i : κ) :
    (navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind *ᵥ Sum.elim uVec vVec)
        (Sum.inl i) =
      let xLoc := fun k ↦ nodes (stencil i k)
      let xc := nodes i
      match kind i with
      | .InteriorNode =>
        (lam + 2 * mu) * ∑ k, phsDxxWeights ℓ deg xLoc xc k * uVec (stencil i k) +
          mu * ∑ k, phsDyyWeights ℓ deg xLoc xc k * uVec (stencil i k) +
          (lam + mu) * ∑ k, phsDxyWeights ℓ deg xLoc xc k * vVec (stencil i k)
      | .TractionNode nv =>
        mu * nv 1 * ∑ k, phsDyWeights ℓ deg xLoc xc k * uVec (stencil i k) +
          (2 * mu + lam) * nv 0 * ∑ k, phsDxWeights ℓ deg xLoc xc k * uVec (stencil i k) +
          lam * nv 0 * ∑ k, phsDyWeights ℓ deg xLoc xc k * vVec (stencil i k) +
          mu * nv 1 * ∑ k, phsDxWeights ℓ deg xLoc xc k * vVec (stencil i k)
      | .EssentialNode => uVec i
      | .RollerXFixedNode => uVec i
      | .RollerYFixedNode =>
        -(mu * ∑ k, phsDyWeights ℓ deg xLoc xc k * uVec (stencil i k)) -
          mu * ∑ k, phsDxWeights ℓ deg xLoc xc k * vVec (stencil i k) := by
  rw [navierCauchyGlobalMatrix_def, Matrix.fromBlocks_mulVec]
  have hL : (Sum.elim uVec vVec) ∘ Sum.inl = uVec := rfl
  have hR : (Sum.elim uVec vVec) ∘ Sum.inr = vVec := rfl
  rw [hL, hR]
  change (navierCauchyBlock11 lam mu ℓ deg nodes stencil kind *ᵥ uVec +
    navierCauchyBlock12 lam mu ℓ deg nodes stencil kind *ᵥ vVec) i = _
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, navierCauchyBlock11, navierCauchyBlock12,
    Matrix.of_apply]
  cases hk : kind i with
  | InteriorNode =>
    simp only [sum_scatterStencilWeights_mul, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      mul_assoc]
  | TractionNode nv =>
    simp only [tractionWeights11, tractionWeights12, sum_scatterStencilWeights_mul, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    ring
  | EssentialNode => simp [ite_mul]
  | RollerXFixedNode => simp [ite_mul]
  | RollerYFixedNode =>
    simp only [tractionWeights11, tractionWeights12, sum_scatterStencilWeights_mul, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    simp; ring

/-- Discrete local evaluation on row 2 (`Sum.inr i`) of `navierCauchyGlobalMatrix`. -/
theorem navierCauchyGlobalMatrix_mulVec_apply_inr {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind) (uVec vVec : κ → ℝ) (i : κ) :
    (navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind *ᵥ Sum.elim uVec vVec)
        (Sum.inr i) =
      let xLoc := fun k ↦ nodes (stencil i k)
      let xc := nodes i
      match kind i with
      | .InteriorNode =>
        (lam + mu) * ∑ k, phsDxyWeights ℓ deg xLoc xc k * uVec (stencil i k) +
          mu * ∑ k, phsDxxWeights ℓ deg xLoc xc k * vVec (stencil i k) +
          (lam + 2 * mu) * ∑ k, phsDyyWeights ℓ deg xLoc xc k * vVec (stencil i k)
      | .TractionNode nv =>
        mu * nv 0 * ∑ k, phsDyWeights ℓ deg xLoc xc k * uVec (stencil i k) +
          lam * nv 1 * ∑ k, phsDxWeights ℓ deg xLoc xc k * uVec (stencil i k) +
          mu * nv 0 * ∑ k, phsDxWeights ℓ deg xLoc xc k * vVec (stencil i k) +
          (2 * mu + lam) * nv 1 * ∑ k, phsDyWeights ℓ deg xLoc xc k * vVec (stencil i k)
      | .EssentialNode => vVec i
      | .RollerXFixedNode =>
        -(mu * ∑ k, phsDyWeights ℓ deg xLoc xc k * uVec (stencil i k)) -
          mu * ∑ k, phsDxWeights ℓ deg xLoc xc k * vVec (stencil i k)
      | .RollerYFixedNode => vVec i := by
  rw [navierCauchyGlobalMatrix_def, Matrix.fromBlocks_mulVec]
  have hL : (Sum.elim uVec vVec) ∘ Sum.inl = uVec := rfl
  have hR : (Sum.elim uVec vVec) ∘ Sum.inr = vVec := rfl
  rw [hL, hR]
  change (navierCauchyBlock21 lam mu ℓ deg nodes stencil kind *ᵥ uVec +
    navierCauchyBlock22 lam mu ℓ deg nodes stencil kind *ᵥ vVec) i = _
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, navierCauchyBlock21, navierCauchyBlock22,
    Matrix.of_apply]
  cases hk : kind i with
  | InteriorNode =>
    simp only [sum_scatterStencilWeights_mul, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      mul_assoc]
    ring
  | TractionNode nv =>
    simp only [tractionWeights21, tractionWeights22, sum_scatterStencilWeights_mul, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    ring
  | EssentialNode => simp [ite_mul]
  | RollerXFixedNode =>
    simp only [tractionWeights21, tractionWeights22, sum_scatterStencilWeights_mul, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    simp; ring
  | RollerYFixedNode => simp [ite_mul]

/-- **Global polynomial consistency of the cubic PHS Navier–Cauchy assembly**: whenever every
local stencil saddle-point matrix `phsSaddleMatrix 2 3 deg` is invertible and both components of
`u` belong to `RadialBasis.euclideanPolySubspace 2 deg`, the assembled matrix reproduces
`navierCauchyExactRhs` identically at all interior, traction, essential, and roller nodes. -/
theorem navierCauchyGlobalMatrix_mulVec_of_mem_euclideanPolySubspace {κ : Type*} [Fintype κ]
    [DecidableEq κ] {n : ℕ} (lam mu : ℝ) (deg : ℕ)
    (nodes : κ → EuclideanSpace ℝ (Fin 2)) (stencil : κ → Fin n → κ) (kind : κ → NodeKind)
    (huni : ∀ i, IsUnit (RadialBasis.phsSaddleMatrix 2 3 deg (fun k ↦ nodes (stencil i k))))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu0 : (fun z ↦ u z 0) ∈ RadialBasis.euclideanPolySubspace 2 deg)
    (hu1 : (fun z ↦ u z 1) ∈ RadialBasis.euclideanPolySubspace 2 deg) :
    navierCauchyGlobalMatrix lam mu 3 deg nodes stencil kind *ᵥ
        Sum.elim (fun i ↦ u (nodes i) 0) (fun i ↦ u (nodes i) 1) =
      navierCauchyExactRhs lam mu nodes kind u := by
  ext r
  cases r with
  | inl i =>
    rw [navierCauchyGlobalMatrix_mulVec_apply_inl]
    have hdx0 := sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 0 (huni i)
      (nodes i) hu0
    have hdy0 := sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 1 (huni i)
      (nodes i) hu0
    have hdx1 := sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 0 (huni i)
      (nodes i) hu1
    have hdy1 := sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 1 (huni i)
      (nodes i) hu1
    have hdxx0 := sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 0 0
      (huni i) (nodes i) hu0
    have hdyy0 := sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 1 1
      (huni i) (nodes i) hu0
    have hdxy1 := sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 0 1
      (huni i) (nodes i) hu1
    simp only [phsDxWeights_def, phsDyWeights_def, phsDxxWeights_def, phsDyyWeights_def,
      phsDxyWeights_def]
    cases hk : kind i with
    | InteriorNode => rw [hdxx0, hdyy0, hdxy1]; simp [navierCauchyExactRhs, hk]; rfl
    | TractionNode nv => rw [hdy0, hdx0, hdy1, hdx1]; simp [navierCauchyExactRhs, hk]; rfl
    | EssentialNode => simp [navierCauchyExactRhs, hk]
    | RollerXFixedNode => simp [navierCauchyExactRhs, hk]
    | RollerYFixedNode =>
      rw [hdy0, hdx1]
      simp [navierCauchyExactRhs, hk, elasticTraction1]; ring
  | inr i =>
    rw [navierCauchyGlobalMatrix_mulVec_apply_inr]
    have hdx0 := sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 0 (huni i)
      (nodes i) hu0
    have hdy0 := sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 1 (huni i)
      (nodes i) hu0
    have hdx1 := sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 0 (huni i)
      (nodes i) hu1
    have hdy1 := sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 1 (huni i)
      (nodes i) hu1
    have hdxy0 := sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 0 1
      (huni i) (nodes i) hu0
    have hdxx1 := sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 0 0
      (huni i) (nodes i) hu1
    have hdyy1 := sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace 1 1
      (huni i) (nodes i) hu1
    simp only [phsDxWeights_def, phsDyWeights_def, phsDxxWeights_def, phsDyyWeights_def,
      phsDxyWeights_def]
    cases hk : kind i with
    | InteriorNode => rw [hdxy0, hdxx1, hdyy1]; simp [navierCauchyExactRhs, hk]; rfl
    | TractionNode nv => rw [hdy0, hdx0, hdx1, hdy1]; simp [navierCauchyExactRhs, hk]; rfl
    | EssentialNode => simp [navierCauchyExactRhs, hk]
    | RollerXFixedNode =>
      rw [hdy0, hdx1]
      simp [navierCauchyExactRhs, hk, elasticTraction2]; ring
    | RollerYFixedNode => simp [navierCauchyExactRhs, hk]

/-- The local truncation error vector `W *ᵥ u_exact - navierCauchyExactRhs` for the global
Navier–Cauchy collocation system. -/
noncomputable def navierCauchyTruncationError {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : κ ⊕ κ → ℝ :=
  navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind *ᵥ
      Sum.elim (fun i ↦ u (nodes i) 0) (fun i ↦ u (nodes i) 1) -
    navierCauchyExactRhs lam mu nodes kind u

/-- **Global discrete Navier–Cauchy error equation** `W (u_exact - u_hat) = e_op`: whenever
`W *ᵥ uvHat = navierCauchyExactRhs lam mu nodes kind u`, the nodal error vector satisfies
`W *ᵥ (uvExact - uvHat) = navierCauchyTruncationError`. -/
theorem navierCauchyGlobalMatrix_mulVec_solError_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (uvHat : κ ⊕ κ → ℝ)
    (hsol : navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind *ᵥ uvHat =
      navierCauchyExactRhs lam mu nodes kind u) :
    navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind *ᵥ
        (Sum.elim (fun i ↦ u (nodes i) 0) (fun i ↦ u (nodes i) 1) - uvHat) =
      navierCauchyTruncationError lam mu ℓ deg nodes stencil kind u := by
  rw [Matrix.mulVec_sub, hsol, navierCauchyTruncationError]

/-- Inverse error representation `u_exact - u_hat = W⁻¹ *ᵥ e_op` when the global collocation
matrix is invertible. -/
theorem solError_eq_inv_mulVec_navierCauchyTruncationError {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} (lam mu : ℝ) (ℓ deg : ℕ) (nodes : κ → EuclideanSpace ℝ (Fin 2))
    (stencil : κ → Fin n → κ) (kind : κ → NodeKind)
    (hW : IsUnit (navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (uvHat : κ ⊕ κ → ℝ)
    (hsol : navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind *ᵥ uvHat =
      navierCauchyExactRhs lam mu nodes kind u) :
    Sum.elim (fun i ↦ u (nodes i) 0) (fun i ↦ u (nodes i) 1) - uvHat =
      (navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind)⁻¹ *ᵥ
        navierCauchyTruncationError lam mu ℓ deg nodes stencil kind u := by
  have heq := navierCauchyGlobalMatrix_mulVec_solError_eq lam mu ℓ deg nodes stencil kind u uvHat
    hsol
  have hmul := congrArg
    ((navierCauchyGlobalMatrix lam mu ℓ deg nodes stencil kind)⁻¹ *ᵥ ·) heq
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hW), Matrix.one_mulVec] at hmul
  exact hmul

end GlobalAssembly

/-! ### 2. Active Cubic-Unisolvent Witnesses (`k = 3, m = 3, n = 20`) -/

section StencilWitnesses

/-- Unisolvent 10-point triangular lattice stencil of degree 3 in $\mathbb{R}^2$:
`{(a, b) : a + b ≤ 3}` indexed by `Fin 10`. -/
def tenPointStencilFinTwo : Fin 10 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => !₂[0, 0]
  | ⟨1, _⟩ => !₂[1, 0]
  | ⟨2, _⟩ => !₂[2, 0]
  | ⟨3, _⟩ => !₂[3, 0]
  | ⟨4, _⟩ => !₂[0, 1]
  | ⟨5, _⟩ => !₂[1, 1]
  | ⟨6, _⟩ => !₂[2, 1]
  | ⟨7, _⟩ => !₂[0, 2]
  | ⟨8, _⟩ => !₂[1, 2]
  | ⟨9, _⟩ => !₂[0, 3]

/-- Injectivity of `tenPointStencilFinTwo`. -/
theorem injective_tenPointStencilFinTwo : Function.Injective tenPointStencilFinTwo := by
  intro i j h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  fin_cases i <;> fin_cases j <;> simp_all [tenPointStencilFinTwo]

private lemma mem_cubicPoly2D_iff (p : EuclideanSpace ℝ (Fin 2) → ℝ) :
    p ∈ RadialBasis.euclideanPolySubspace 2 3 ↔
      ∃ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        p x = a₀ + a₁ * x 0 + a₂ * x 0 ^ 2 + a₃ * x 0 ^ 3 +
          (a₄ + a₅ * x 0 + a₆ * x 0 ^ 2) * x 1 +
          (a₇ + a₈ * x 0) * x 1 ^ 2 + a₉ * x 1 ^ 3 := by
  constructor
  · intro hp
    rw [RadialBasis.euclideanPolySubspace_def] at hp
    induction hp using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨α, rfl⟩
      have hdeg : α.1 0 + α.1 1 ≤ 3 := by simpa [Fin.sum_univ_two] using α.2
      have h0le : α.1 0 ≤ 3 := by omega
      have h1le : α.1 1 ≤ 3 := by omega
      have hmon : ∀ x : EuclideanSpace ℝ (Fin 2),
          RadialBasis.euclideanMonomial 2 α.1 x = x 0 ^ α.1 0 * x 1 ^ α.1 1 := fun x ↦ by
        simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two]
      interval_cases α.1 0 <;> interval_cases α.1 1 <;> (try omega)
      · exact ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun x ↦ by simp [hmon x]⟩
      · exact ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, fun x ↦ by simp [hmon x]⟩
      · exact ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, fun x ↦ by simp [hmon x]⟩
      · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, fun x ↦ by simp [hmon x]⟩
      · exact ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, fun x ↦ by simp [hmon x]⟩
      · exact ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, fun x ↦ by simp [hmon x]⟩
      · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, fun x ↦ by simp [hmon x]⟩
      · exact ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, fun x ↦ by simp [hmon x]⟩
      · exact ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, fun x ↦ by simp [hmon x]⟩
      · exact ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, fun x ↦ by simp [hmon x]⟩
    | zero =>
      exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ ↦ by simp⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, hu⟩
      rcases hv with ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, hv⟩
      refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃, a₄ + b₄, a₅ + b₅, a₆ + b₆,
        a₇ + b₇, a₈ + b₈, a₉ + b₉, fun x ↦ ?_⟩
      simp [hu x, hv x]; ring
    | smul c u _ hu =>
      rcases hu with ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, hu⟩
      refine ⟨c * a₀, c * a₁, c * a₂, c * a₃, c * a₄, c * a₅, c * a₆,
        c * a₇, c * a₈, c * a₉, fun x ↦ ?_⟩
      simp [hu x]; ring
  · rintro ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, h⟩
    have hm : ∀ i j : ℕ, i + j ≤ 3 →
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ i * x 1 ^ j) ∈
          RadialBasis.euclideanPolySubspace 2 3 := fun i j hij ↦ by
      have hα : ∑ k : Fin 2, (![i, j] : Fin 2 → ℕ) k ≤ 3 := by simpa [Fin.sum_univ_two] using hij
      have hmem := RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (d := 2) (deg := 3)
        (α := ![i, j]) hα
      have heq : RadialBasis.euclideanMonomial 2 ![i, j] =
          fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ i * x 1 ^ j := by
        ext x; simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two]
      rwa [heq] at hmem
    have hp_eq : p =
        a₀ • (fun x ↦ x 0 ^ 0 * x 1 ^ 0) + a₁ • (fun x ↦ x 0 ^ 1 * x 1 ^ 0) +
        a₂ • (fun x ↦ x 0 ^ 2 * x 1 ^ 0) + a₃ • (fun x ↦ x 0 ^ 3 * x 1 ^ 0) +
        a₄ • (fun x ↦ x 0 ^ 0 * x 1 ^ 1) + a₅ • (fun x ↦ x 0 ^ 1 * x 1 ^ 1) +
        a₆ • (fun x ↦ x 0 ^ 2 * x 1 ^ 1) + a₇ • (fun x ↦ x 0 ^ 0 * x 1 ^ 2) +
        a₈ • (fun x ↦ x 0 ^ 1 * x 1 ^ 2) + a₉ • (fun x ↦ x 0 ^ 0 * x 1 ^ 3) := by
      ext x; simp [h x]; ring
    rw [hp_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        ((RadialBasis.euclideanPolySubspace 2 3).smul_mem a₀ (hm 0 0 (by norm_num)))
        ((RadialBasis.euclideanPolySubspace 2 3).smul_mem a₁ (hm 1 0 (by norm_num))))
        ((RadialBasis.euclideanPolySubspace 2 3).smul_mem a₂ (hm 2 0 (by norm_num))))
        ((RadialBasis.euclideanPolySubspace 2 3).smul_mem a₃ (hm 3 0 (by norm_num))))
        ((RadialBasis.euclideanPolySubspace 2 3).smul_mem a₄ (hm 0 1 (by norm_num))))
        ((RadialBasis.euclideanPolySubspace 2 3).smul_mem a₅ (hm 1 1 (by norm_num))))
        ((RadialBasis.euclideanPolySubspace 2 3).smul_mem a₆ (hm 2 1 (by norm_num))))
        ((RadialBasis.euclideanPolySubspace 2 3).smul_mem a₇ (hm 0 2 (by norm_num))))
        ((RadialBasis.euclideanPolySubspace 2 3).smul_mem a₈ (hm 1 2 (by norm_num))))
        ((RadialBasis.euclideanPolySubspace 2 3).smul_mem a₉ (hm 0 3 (by norm_num)))

/-- The 10-point triangular lattice stencil `tenPointStencilFinTwo` is cubic-unisolvent in
$\mathbb{R}^2$. -/
theorem isPolyUnisolventOn_tenPoint_fin_two_deg_three :
    RadialBasis.IsPolyUnisolventOn 2 3 tenPointStencilFinTwo := by
  intro p hp hvan
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, hpc⟩ :=
    (mem_cubicPoly2D_iff p).mp hp
  have hv : ∀ i : Fin 10, p (tenPointStencilFinTwo i) = 0 := hvan
  have e0 := hv 0; have e1 := hv 1; have e2 := hv 2; have e3 := hv 3
  have e4 := hv 4; have e5 := hv 5; have e6 := hv 6; have e7 := hv 7
  have e8 := hv 8; have e9 := hv 9
  simp only [tenPointStencilFinTwo, hpc, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have ha0 : a₀ = 0 := by linarith
  have ha1 : a₁ = 0 := by linarith
  have ha2 : a₂ = 0 := by linarith
  have ha3 : a₃ = 0 := by linarith
  have ha4 : a₄ = 0 := by linarith
  have ha5 : a₅ = 0 := by linarith
  have ha6 : a₆ = 0 := by linarith
  have ha7 : a₇ = 0 := by linarith
  have ha8 : a₈ = 0 := by linarith
  have ha9 : a₉ = 0 := by linarith
  ext x
  simp [hpc x, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9]

/-- Active witness: the cubic PHS saddle-point matrix (`ℓ = 3, deg = 3`) on the 10-point
triangular lattice stencil in $\mathbb{R}^2$ is invertible. -/
theorem isUnit_phsSaddleMatrix_tenPoint_fin_two_deg_three :
    IsUnit (RadialBasis.phsSaddleMatrix 2 3 3 tenPointStencilFinTwo) :=
  (isUnit_phsSaddleMatrix_two_three_three_iff injective_tenPointStencilFinTwo).mpr
    isPolyUnisolventOn_tenPoint_fin_two_deg_three

/-- Adding nodes preserves polynomial unisolvency: if `x : ι → ℝᵈ` is `deg`-unisolvent and
`x = y ∘ φ` for some embedding `φ : ι → κ`, then `y : κ → ℝᵈ` is `deg`-unisolvent. -/
theorem isPolyUnisolventOn_of_comp {d deg : ℕ} {ι κ : Type*}
    {x : ι → EuclideanSpace ℝ (Fin d)} {y : κ → EuclideanSpace ℝ (Fin d)} (φ : ι → κ)
    (hcomp : ∀ i, y (φ i) = x i) (hx : RadialBasis.IsPolyUnisolventOn d deg x) :
    RadialBasis.IsPolyUnisolventOn d deg y :=
  fun p hp hvan ↦ hx p hp fun i ↦ by rw [← hcomp i]; exact hvan (φ i)

/-- Active 20-node cubic-unisolvent planar stencil matching the paper's stencil size `n = 20`
(extending `tenPointStencilFinTwo` with 10 additional lattice nodes `{a + b = 4} ∪ {a + b = 5}`
on the integer grid in $\mathbb{R}^2$). -/
def twentyPointStencilFinTwo (i : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  ![ !₂[0, 0], !₂[1, 0], !₂[2, 0], !₂[3, 0], !₂[0, 1],
     !₂[1, 1], !₂[2, 1], !₂[0, 2], !₂[1, 2], !₂[0, 3],
     !₂[4, 0], !₂[3, 1], !₂[2, 2], !₂[1, 3], !₂[0, 4],
     !₂[5, 0], !₂[4, 1], !₂[3, 2], !₂[2, 3], !₂[1, 4] ] i

/-- Injectivity of the 20-node planar stencil `twentyPointStencilFinTwo`. -/
theorem injective_twentyPointStencilFinTwo : Function.Injective twentyPointStencilFinTwo := by
  intro i j h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  fin_cases i <;> fin_cases j <;> simp_all [twentyPointStencilFinTwo]

/-- The 20-node planar stencil `twentyPointStencilFinTwo` extends `tenPointStencilFinTwo` on
the first 10 indices and is therefore cubic-unisolvent in $\mathbb{R}^2$. -/
theorem isPolyUnisolventOn_twentyPoint_fin_two_deg_three :
    RadialBasis.IsPolyUnisolventOn 2 3 twentyPointStencilFinTwo :=
  isPolyUnisolventOn_of_comp (Fin.castAdd 10)
    (fun i ↦ by fin_cases i <;> rfl) isPolyUnisolventOn_tenPoint_fin_two_deg_three

/-- **Paper parameter witness (`d = 2, k = 3, m = 3, n = 20`)**: the cubic PHS saddle-point
matrix on the 20-node planar stencil `twentyPointStencilFinTwo` is invertible, so the first
and second partial derivative weights reproduce cubic polynomials exactly at every center. -/
theorem isUnit_phsSaddleMatrix_twentyPoint_fin_two_deg_three :
    IsUnit (RadialBasis.phsSaddleMatrix 2 3 3 twentyPointStencilFinTwo) :=
  (isUnit_phsSaddleMatrix_two_three_three_iff injective_twentyPointStencilFinTwo).mpr
    isPolyUnisolventOn_twentyPoint_fin_two_deg_three

end StencilWitnesses

end Papers.arxiv_2405_04970
