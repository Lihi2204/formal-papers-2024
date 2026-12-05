module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Yumeng Zhang, Bruno
   Clerckx, "Channel Estimation and Beamforming for Beyond Diagonal Reconfigurable Intelligent
   Surfaces", arXiv:2403.18087 (v1), https://arxiv.org/abs/2403.18087v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Beyond Diagonal RIS Channel Model and Tile-Based Construction

Formalizes the system model, vectorization identities, group-connected scattering matrices,
uplink/downlink cascaded channels, TDD reciprocity, tile-based channel construction, and
overhead/complexity metrics from Section II and Table I of Li, Shen, Zhang, and Clerckx
(`arXiv:2403.18087v1`).

## Main declarations
* `Papers.arxiv_2403_18087.vec_mul_mul`:
  `Matrix.vec (A * X * B) = (Bᵀ ⊗ₖ A) *ᵥ Matrix.vec X`, paired with canonical `Matrix.unvecCol`
  from `PaperLib.Optimization.LinearProgramming.RobustDuality`.
* `Papers.arxiv_2403_18087.groupScatteringMatrix`: block-diagonal matrix
  $\bar{\mathbf{\Phi}} = \mathrm{blkdiag}(\bar{\mathbf{\Phi}}_1, \ldots)$.
* `Papers.arxiv_2403_18087.IsGroupUnitary`: unitary block constraint
  $\bar{\mathbf{\Phi}}_g^H \bar{\mathbf{\Phi}}_g = \mathbf{I}_{\bar{M}}$ for all $g$.
* `Papers.arxiv_2403_18087.uplinkCascadedMatrix`: group-level cascaded channel
  $\bar{\mathbf{Q}}_g = \mathbf{H}_g^T \otimes \mathbf{G}_g$.
* `Papers.arxiv_2403_18087.uplinkChannel_eq_unvec_sum`: vectorized uplink channel identity.
* `Papers.arxiv_2403_18087.downlinkChannel_eq_transpose_unvec_sum`: vectorized downlink channel
  identity and TDD reciprocity specialization.
* `Papers.arxiv_2403_18087.tileScatteringMatrix` and
  `Papers.arxiv_2403_18087.tileCascadedMatrix`: tile-based scattering matrix
  $\mathrm{blkdiag}(\mathbf{I}_{\bar{G}} \otimes \mathbf{\Phi}_i)$ and combined tile channel
  $\mathbf{Q}_i = \sum_j \bar{\mathbf{Q}}_{(i,j)}$.
* `Papers.arxiv_2403_18087.uplinkTileChannel_eq_unvec_sum` and
  `Papers.arxiv_2403_18087.downlinkTileChannel_eq_transpose_unvec_sum`: reduced-dimension
  uplink and downlink channel representations.
* `Papers.arxiv_2403_18087.trainingOverhead` and `Papers.arxiv_2403_18087.circuitComplexity`:
  training duration $T_1 = K \bar{M}^2 G_2$ and impedance count $C = (\bar{M}+1)M/2$.

## Source correspondence
* `V10.tex` (`sec:syst_mod`, Eqs. `(1)`–`(8)`, Table I).

## Formalization Notes
None in this section.
-/

public section

namespace Papers.arxiv_2403_18087

open scoped Kronecker Matrix

section Vectorization

variable {l m n p R : Type*}

private theorem unvecCol_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → n × m → R) :
    Matrix.unvecCol (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.unvecCol (f i) := by
  ext i j
  simp [Matrix.unvecCol_apply, Matrix.sum_apply, Finset.sum_apply]

/-- Vectorization of a triple matrix product:
$\mathrm{vec}(\mathbf{A}\mathbf{X}\mathbf{B}) =
(\mathbf{B}^T \otimes \mathbf{A})\mathrm{vec}(\mathbf{X})$. -/
theorem vec_mul_mul [NonUnitalCommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix l m R) (X : Matrix m n R) (B : Matrix n p R) :
    Matrix.vec (A * X * B) = (Bᵀ ⊗ₖ A) *ᵥ Matrix.vec X := by
  simpa [Matrix.transpose_transpose] using (Matrix.kronecker_mulVec_vec A X Bᵀ).symm

/-- Unvectorized triple matrix product:
$\mathbf{A}\mathbf{X}\mathbf{B} =
\mathrm{unvec}((\mathbf{B}^T \otimes \mathbf{A})\mathrm{vec}(\mathbf{X}))$. -/
theorem mul_mul_eq_unvecCol [NonUnitalCommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix l m R) (X : Matrix m n R) (B : Matrix n p R) :
    A * X * B = Matrix.unvecCol ((Bᵀ ⊗ₖ A) *ᵥ Matrix.vec X) := by
  rw [← vec_mul_mul, ← Matrix.vecCol_eq_vec, Matrix.unvecCol_vecCol]

/-- Transposed unvectorized form used for the downlink channel:
$\mathbf{H}' \mathbf{\Theta} \mathbf{G}' =
\mathrm{unvec}^T((\mathbf{H}' \otimes \mathbf{G}'^T)\mathrm{vec}(\mathbf{\Theta}^T))$. -/
theorem mul_mul_eq_transpose_unvecCol [CommSemiring R] [Fintype m] [Fintype n]
    (H' : Matrix p n R) (Θ : Matrix n m R) (G' : Matrix m l R) :
    H' * Θ * G' = (Matrix.unvecCol ((H' ⊗ₖ G'ᵀ) *ᵥ Matrix.vec Θᵀ))ᵀ := by
  have h : G'ᵀ * Θᵀ * H'ᵀ = Matrix.unvecCol ((H' ⊗ₖ G'ᵀ) *ᵥ Matrix.vec Θᵀ) := by
    simpa [Matrix.transpose_transpose] using mul_mul_eq_unvecCol G'ᵀ Θᵀ H'ᵀ
  rw [← h, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Frobenius inner product identity
$\mathrm{tr}(\mathbf{A}\mathbf{A}^H) = \mathrm{vec}(\mathbf{A})^T \mathrm{vec}(\mathbf{A})^*$. -/
theorem trace_mul_conjTranspose_eq_vec_dot_star [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    (A * Aᴴ).trace = Matrix.vec A ⬝ᵥ star (Matrix.vec A) := by
  have h1 : (Aᴴ * A).trace = star (Matrix.vec A) ⬝ᵥ Matrix.vec A :=
    (Matrix.star_vec_dotProduct_vec A A).symm
  rw [Matrix.trace_mul_comm, h1, dotProduct_comm]

end Vectorization

section GroupConnectedChannel

variable {N K Mbar G₁ : Type*}

/-- Block-diagonal scattering matrix
$\bar{\mathbf{\Phi}} =
\mathrm{blkdiag}(\bar{\mathbf{\Phi}}_1, \ldots, \bar{\mathbf{\Phi}}_{G_1})$
of a group-connected BD-RIS. -/
def groupScatteringMatrix [DecidableEq G₁] (Φbar : G₁ → Matrix Mbar Mbar ℂ) :
    Matrix (Mbar × G₁) (Mbar × G₁) ℂ :=
  Matrix.blockDiagonal Φbar

theorem groupScatteringMatrix_def [DecidableEq G₁] (Φbar : G₁ → Matrix Mbar Mbar ℂ) :
    groupScatteringMatrix Φbar = Matrix.blockDiagonal Φbar := by
  rfl

@[simp]
theorem groupScatteringMatrix_apply_same [DecidableEq G₁] (Φbar : G₁ → Matrix Mbar Mbar ℂ)
    (i j : Mbar) (g : G₁) :
    groupScatteringMatrix Φbar (i, g) (j, g) = Φbar g i j := by
  simp [groupScatteringMatrix]

@[simp]
theorem groupScatteringMatrix_apply_of_ne [DecidableEq G₁] (Φbar : G₁ → Matrix Mbar Mbar ℂ)
    (i j : Mbar) {g g' : G₁} (h : g ≠ g') :
    groupScatteringMatrix Φbar (i, g) (j, g') = 0 := by
  simp [groupScatteringMatrix, Matrix.blockDiagonal_apply, h]

/-- Unitary constraint on each group block of a group-connected BD-RIS:
$\bar{\mathbf{\Phi}}_g^H \bar{\mathbf{\Phi}}_g = \mathbf{I}_{\bar{M}}$ for all
$g \in \mathcal{G}_1$. -/
def IsGroupUnitary [Fintype Mbar] [DecidableEq Mbar] (Φbar : G₁ → Matrix Mbar Mbar ℂ) : Prop :=
  ∀ g : G₁, (Φbar g)ᴴ * Φbar g = 1

theorem isGroupUnitary_iff [Fintype Mbar] [DecidableEq Mbar] (Φbar : G₁ → Matrix Mbar Mbar ℂ) :
    IsGroupUnitary Φbar ↔ ∀ g : G₁, (Φbar g)ᴴ * Φbar g = 1 :=
  Iff.rfl

/-- A group-connected scattering matrix is unitary on $\mathbb{C}^M$ if and only if each group
block $\bar{\mathbf{\Phi}}_g$ is unitary. -/
theorem groupScatteringMatrix_conjTranspose_mul_self_iff
    [Fintype Mbar] [Fintype G₁] [DecidableEq G₁] [DecidableEq Mbar]
    (Φbar : G₁ → Matrix Mbar Mbar ℂ) :
    (groupScatteringMatrix Φbar)ᴴ * groupScatteringMatrix Φbar = 1 ↔ IsGroupUnitary Φbar := by
  rw [groupScatteringMatrix_def, Matrix.blockDiagonal_conjTranspose]
  constructor
  · intro h g
    ext a b
    have hij := congr_fun (congr_fun h (a, g)) (b, g)
    simpa [Matrix.mul_apply, Matrix.blockDiagonal_apply, Matrix.one_apply, Prod.mk.injEq,
      Fintype.sum_prod_type] using hij
  · intro h
    rw [← Matrix.blockDiagonal_mul]
    have hfun : (fun g ↦ (Φbar g)ᴴ * Φbar g) = 1 := funext h
    rw [hfun, Matrix.blockDiagonal_one]

/-- A group-connected scattering block tuple satisfies `IsGroupUnitary` iff every block lies in
Mathlib's canonical `Matrix.unitaryGroup`. -/
theorem isGroupUnitary_iff_mem_unitaryGroup [Fintype Mbar] [DecidableEq Mbar]
    (Φbar : G₁ → Matrix Mbar Mbar ℂ) :
    IsGroupUnitary Φbar ↔ ∀ g : G₁, Φbar g ∈ Matrix.unitaryGroup Mbar ℂ := by
  simp only [isGroupUnitary_iff, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]

/-- The full block-diagonal scattering matrix lies in `Matrix.unitaryGroup (Mbar × G₁) ℂ` iff
`IsGroupUnitary Φbar` holds. -/
theorem groupScatteringMatrix_mem_unitaryGroup_iff
    [Fintype Mbar] [Fintype G₁] [DecidableEq G₁] [DecidableEq Mbar]
    (Φbar : G₁ → Matrix Mbar Mbar ℂ) :
    groupScatteringMatrix Φbar ∈ Matrix.unitaryGroup (Mbar × G₁) ℂ ↔ IsGroupUnitary Φbar := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    groupScatteringMatrix_conjTranspose_mul_self_iff]

/-- Uplink cascaded channel block
$\bar{\mathbf{Q}}_g = \mathbf{H}_g^T \otimes \mathbf{G}_g \in
\mathbb{C}^{NK \times \bar{M}^2}$ for group $g$. -/
def uplinkCascadedMatrix (G : G₁ → Matrix N Mbar ℂ) (H : G₁ → Matrix Mbar K ℂ) (g : G₁) :
    Matrix (K × N) (Mbar × Mbar) ℂ :=
  (H g)ᵀ ⊗ₖ G g

theorem uplinkCascadedMatrix_def (G : G₁ → Matrix N Mbar ℂ) (H : G₁ → Matrix Mbar K ℂ) (g : G₁) :
    uplinkCascadedMatrix G H g = (H g)ᵀ ⊗ₖ G g := by
  rfl

@[simp]
theorem uplinkCascadedMatrix_apply (G : G₁ → Matrix N Mbar ℂ) (H : G₁ → Matrix Mbar K ℂ)
    (g : G₁) (kn : K × N) (ab : Mbar × Mbar) :
    uplinkCascadedMatrix G H g kn ab = (H g)ᵀ kn.1 ab.1 * G g kn.2 ab.2 := by
  rfl

/-- Group-partitioned uplink user-RIS-BS channel
$\mathbf{H}_\mathrm{u} =
\sum_{g \in \mathcal{G}_1} \mathbf{G}_g \bar{\mathbf{\Phi}}_g \mathbf{H}_g$. -/
def uplinkChannel [Fintype Mbar] [Fintype G₁]
    (G : G₁ → Matrix N Mbar ℂ) (Φbar : G₁ → Matrix Mbar Mbar ℂ)
    (H : G₁ → Matrix Mbar K ℂ) : Matrix N K ℂ :=
  ∑ g : G₁, G g * Φbar g * H g

theorem uplinkChannel_def [Fintype Mbar] [Fintype G₁]
    (G : G₁ → Matrix N Mbar ℂ) (Φbar : G₁ → Matrix Mbar Mbar ℂ)
    (H : G₁ → Matrix Mbar K ℂ) :
    uplinkChannel G Φbar H = ∑ g : G₁, G g * Φbar g * H g := by
  rfl

/-- Equivalence between the full block-matrix product $\mathbf{G}\bar{\mathbf{\Phi}}\mathbf{H}$
and the sum over groups $\sum_g \mathbf{G}_g \bar{\mathbf{\Phi}}_g \mathbf{H}_g$. -/
theorem full_uplinkChannel_eq_sum [Fintype Mbar] [Fintype G₁] [DecidableEq G₁]
    (Gfull : Matrix N (Mbar × G₁) ℂ) (Φbar : G₁ → Matrix Mbar Mbar ℂ)
    (Hfull : Matrix (Mbar × G₁) K ℂ) :
    Gfull * groupScatteringMatrix Φbar * Hfull =
      uplinkChannel (fun g ↦ Gfull.submatrix id fun i ↦ (i, g)) Φbar
        (fun g ↦ Hfull.submatrix (fun i ↦ (i, g)) id) := by
  ext n k
  simp only [uplinkChannel_def, Matrix.sum_apply, Matrix.mul_apply, groupScatteringMatrix_def,
    Matrix.blockDiagonal_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  calc
    ∑ x : Mbar, (∑ x_1 : Mbar, ∑ x_2 : G₁,
        Gfull n (x_1, x_2) * if x_2 = g then Φbar x_2 x_1 x else 0) * Hfull (x, g) k
      = ∑ x : Mbar, (∑ x_1 : Mbar, Gfull n (x_1, g) * Φbar g x_1 x) * Hfull (x, g) k := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
          simp
    _ = ∑ x : Mbar, ∑ x_1 : Mbar, Gfull n (x_1, g) * Φbar g x_1 x * Hfull (x, g) k := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_mul ..
    _ = ∑ x_1 : Mbar, ∑ x : Mbar, Gfull n (x_1, g) * Φbar g x_1 x * Hfull (x, g) k :=
          Finset.sum_comm
    _ = ∑ j : Mbar, (∑ j_1 : Mbar, Gfull n (j_1, g) * Φbar g j_1 j) * Hfull (j, g) k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm

/-- Vectorized uplink channel expression:
$\mathbf{H}_\mathrm{u} =
\mathrm{unvec}(\sum_g \bar{\mathbf{Q}}_g \mathrm{vec}(\bar{\mathbf{\Phi}}_g))$. -/
theorem uplinkChannel_eq_unvec_sum [Fintype Mbar] [Fintype G₁]
    (G : G₁ → Matrix N Mbar ℂ) (Φbar : G₁ → Matrix Mbar Mbar ℂ)
    (H : G₁ → Matrix Mbar K ℂ) :
    uplinkChannel G Φbar H =
      Matrix.unvecCol (∑ g : G₁, uplinkCascadedMatrix G H g *ᵥ Matrix.vec (Φbar g)) := by
  rw [uplinkChannel_def, unvecCol_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [uplinkCascadedMatrix_def, ← mul_mul_eq_unvecCol]

/-- Group-partitioned downlink BS-RIS-user channel
$\mathbf{H}_\mathrm{d} =
\sum_{g \in \mathcal{G}_1} \mathbf{H}_g' \bar{\mathbf{\Theta}}_g \mathbf{G}_g'$. -/
def downlinkChannel [Fintype Mbar] [Fintype G₁]
    (H' : G₁ → Matrix K Mbar ℂ) (Θbar : G₁ → Matrix Mbar Mbar ℂ)
    (G' : G₁ → Matrix Mbar N ℂ) : Matrix K N ℂ :=
  ∑ g : G₁, H' g * Θbar g * G' g

theorem downlinkChannel_def [Fintype Mbar] [Fintype G₁]
    (H' : G₁ → Matrix K Mbar ℂ) (Θbar : G₁ → Matrix Mbar Mbar ℂ)
    (G' : G₁ → Matrix Mbar N ℂ) :
    downlinkChannel H' Θbar G' = ∑ g : G₁, H' g * Θbar g * G' g := by
  rfl

/-- Equivalence between the full block-matrix product $\mathbf{H}'\bar{\mathbf{\Theta}}\mathbf{G}'$
and the sum over groups $\sum_g \mathbf{H}'_g \bar{\mathbf{\Theta}}_g \mathbf{G}'_g$
(Eq. `(3)`). -/
theorem full_downlinkChannel_eq_sum [Fintype Mbar] [Fintype G₁] [DecidableEq G₁]
    (H'full : Matrix K (Mbar × G₁) ℂ) (Θbar : G₁ → Matrix Mbar Mbar ℂ)
    (G'full : Matrix (Mbar × G₁) N ℂ) :
    H'full * groupScatteringMatrix Θbar * G'full =
      downlinkChannel (fun g ↦ H'full.submatrix id fun i ↦ (i, g)) Θbar
        (fun g ↦ G'full.submatrix (fun i ↦ (i, g)) id) := by
  ext k n
  simp only [downlinkChannel_def, Matrix.sum_apply, Matrix.mul_apply, groupScatteringMatrix_def,
    Matrix.blockDiagonal_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  calc
    ∑ x : Mbar, (∑ x_1 : Mbar, ∑ x_2 : G₁,
        H'full k (x_1, x_2) * if x_2 = g then Θbar x_2 x_1 x else 0) * G'full (x, g) n
      = ∑ x : Mbar, (∑ x_1 : Mbar, H'full k (x_1, g) * Θbar g x_1 x) * G'full (x, g) n := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
          simp
    _ = ∑ x : Mbar, ∑ x_1 : Mbar, H'full k (x_1, g) * Θbar g x_1 x * G'full (x, g) n := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_mul ..
    _ = ∑ x_1 : Mbar, ∑ x : Mbar, H'full k (x_1, g) * Θbar g x_1 x * G'full (x, g) n :=
          Finset.sum_comm
    _ = ∑ j : Mbar, (∑ j_1 : Mbar, H'full k (j_1, g) * Θbar g j_1 j) * G'full (j, g) n := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm

/-- Vectorized downlink channel expression:
$\mathbf{H}_\mathrm{d} = \mathrm{unvec}^T(\sum_g (\mathbf{H}_g' \otimes \mathbf{G}_g'^T)
\mathrm{vec}(\bar{\mathbf{\Theta}}_g^T))$. -/
theorem downlinkChannel_eq_transpose_unvec_sum [Fintype Mbar] [Fintype G₁]
    (H' : G₁ → Matrix K Mbar ℂ)
    (Θbar : G₁ → Matrix Mbar Mbar ℂ) (G' : G₁ → Matrix Mbar N ℂ) :
    downlinkChannel H' Θbar G' =
      (Matrix.unvecCol (∑ g : G₁, ((H' g) ⊗ₖ (G' g)ᵀ) *ᵥ Matrix.vec (Θbar g)ᵀ))ᵀ := by
  rw [downlinkChannel_def, unvecCol_sum, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [mul_mul_eq_transpose_unvecCol]

/-- Under TDD channel reciprocity ($\mathbf{H}'_g = \mathbf{H}_g^T$ and
$\mathbf{G}'_g = \mathbf{G}_g^T$), the downlink channel uses the same cascaded matrices
$\bar{\mathbf{Q}}_g$ as the uplink channel. -/
theorem downlinkChannel_tdd_reciprocity [Fintype Mbar] [Fintype G₁]
    (G : G₁ → Matrix N Mbar ℂ)
    (Θbar : G₁ → Matrix Mbar Mbar ℂ) (H : G₁ → Matrix Mbar K ℂ) :
    downlinkChannel (fun g ↦ (H g)ᵀ) Θbar (fun g ↦ (G g)ᵀ) =
      (Matrix.unvecCol (∑ g : G₁, uplinkCascadedMatrix G H g *ᵥ Matrix.vec (Θbar g)ᵀ))ᵀ := by
  rw [downlinkChannel_eq_transpose_unvec_sum]
  refine congr_arg Matrix.transpose (congr_arg Matrix.unvecCol ?_)
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [uplinkCascadedMatrix_def, Matrix.transpose_transpose]

end GroupConnectedChannel

section TileConstruction

variable {N K Mbar G₂ Gbar : Type*}

/-- Tile-structured BD-RIS scattering matrix where all $\bar{G}$ groups inside tile $i$ share
the common pattern $\mathbf{\Phi}_i$:
$\bar{\mathbf{\Phi}} =
\mathrm{blkdiag}(\mathbf{I}_{\bar{G}} \otimes \mathbf{\Phi}_1, \ldots)$. -/
def tileScatteringMatrix [DecidableEq G₂] [DecidableEq Gbar]
    (Φ : G₂ → Matrix Mbar Mbar ℂ) :
    Matrix ((Gbar × Mbar) × G₂) ((Gbar × Mbar) × G₂) ℂ :=
  Matrix.blockDiagonal fun i : G₂ ↦ (1 : Matrix Gbar Gbar ℂ) ⊗ₖ Φ i

theorem tileScatteringMatrix_def [DecidableEq G₂] [DecidableEq Gbar]
    (Φ : G₂ → Matrix Mbar Mbar ℂ) :
    tileScatteringMatrix Φ =
      Matrix.blockDiagonal fun i : G₂ ↦ (1 : Matrix Gbar Gbar ℂ) ⊗ₖ Φ i := by
  rfl

/-- Tile-structured BD-RIS scattering matrix is unitary iff every tile pattern $\mathbf{\Phi}_i$
is unitary. -/
theorem tileScatteringMatrix_conjTranspose_mul_self_iff
    [Fintype Mbar] [Fintype G₂] [Fintype Gbar]
    [DecidableEq G₂] [DecidableEq Gbar] [DecidableEq Mbar] [Nonempty Gbar]
    (Φ : G₂ → Matrix Mbar Mbar ℂ) :
    (tileScatteringMatrix (Gbar := Gbar) Φ)ᴴ * tileScatteringMatrix (Gbar := Gbar) Φ = 1 ↔
      IsGroupUnitary Φ := by
  constructor
  · intro h i
    obtain ⟨j₀⟩ := ‹Nonempty Gbar›
    ext a b
    have hij := congr_fun (congr_fun h ((j₀, a), i)) ((j₀, b), i)
    simpa [tileScatteringMatrix_def, Matrix.mul_apply, Matrix.blockDiagonal_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type] using hij
  · intro h
    rw [← Matrix.ext_iff]
    rintro ⟨⟨j₁, a₁⟩, i₁⟩ ⟨⟨j₂, a₂⟩, i₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      by_cases hj : j₁ = j₂
      · subst hj
        have ha := congr_fun (congr_fun (h i₁) a₁) a₂
        simp only [Matrix.mul_apply, Matrix.one_apply] at ha
        simpa [tileScatteringMatrix_def, Matrix.mul_apply, Matrix.blockDiagonal_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type] using ha
      · simp [tileScatteringMatrix_def, Matrix.mul_apply, Matrix.blockDiagonal_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, hj, Ne.symm hj]
    · simp [tileScatteringMatrix_def, Matrix.mul_apply, Matrix.blockDiagonal_apply,
        Matrix.one_apply, Fintype.sum_prod_type, hi]

/-- Combined cascaded channel matrix for tile $i$:
$\mathbf{Q}_i = \sum_{j=1}^{\bar{G}} \bar{\mathbf{Q}}_{(i,j)}$. -/
def tileCascadedMatrix [Fintype Gbar]
    (Qbar : G₂ × Gbar → Matrix (K × N) (Mbar × Mbar) ℂ) (i : G₂) :
    Matrix (K × N) (Mbar × Mbar) ℂ :=
  ∑ j : Gbar, Qbar (i, j)

theorem tileCascadedMatrix_def [Fintype Gbar]
    (Qbar : G₂ × Gbar → Matrix (K × N) (Mbar × Mbar) ℂ) (i : G₂) :
    tileCascadedMatrix Qbar i = ∑ j : Gbar, Qbar (i, j) := by
  rfl

/-- Uplink channel under tile-based shared patterns $\bar{\mathbf{\Phi}}_{(i,j)} = \mathbf{\Phi}_i$:
$\mathbf{H}_\mathrm{u} =
\mathrm{unvec}(\sum_{i \in \mathcal{G}_2} \mathbf{Q}_i \mathrm{vec}(\mathbf{\Phi}_i))$. -/
theorem uplinkTileChannel_eq_unvec_sum [Fintype Mbar] [Fintype G₂] [Fintype Gbar]
    (G : G₂ × Gbar → Matrix N Mbar ℂ) (H : G₂ × Gbar → Matrix Mbar K ℂ)
    (Φ : G₂ → Matrix Mbar Mbar ℂ) :
    uplinkChannel G (fun ij ↦ Φ ij.1) H =
      Matrix.unvecCol
        (∑ i : G₂, tileCascadedMatrix (uplinkCascadedMatrix G H) i *ᵥ Matrix.vec (Φ i)) := by
  rw [uplinkChannel_eq_unvec_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tileCascadedMatrix_def, Matrix.sum_mulVec]

/-- Downlink channel under tile-based shared patterns
$\bar{\mathbf{\Theta}}_{(i,j)} = \mathbf{\Theta}_i$ and TDD reciprocity:
$\mathbf{H}_\mathrm{d} =
\mathrm{unvec}^T(\sum_{i \in \mathcal{G}_2} \mathbf{Q}_i \mathrm{vec}(\mathbf{\Theta}_i^T))$. -/
theorem downlinkTileChannel_eq_transpose_unvec_sum [Fintype Mbar] [Fintype G₂] [Fintype Gbar]
    (G : G₂ × Gbar → Matrix N Mbar ℂ) (H : G₂ × Gbar → Matrix Mbar K ℂ)
    (Θ : G₂ → Matrix Mbar Mbar ℂ) :
    downlinkChannel (fun ij ↦ (H ij)ᵀ) (fun ij ↦ Θ ij.1) (fun ij ↦ (G ij)ᵀ) =
      (Matrix.unvecCol (∑ i : G₂,
        tileCascadedMatrix (uplinkCascadedMatrix G H) i *ᵥ Matrix.vec (Θ i)ᵀ))ᵀ := by
  rw [downlinkChannel_tdd_reciprocity]
  refine congr_arg Matrix.transpose (congr_arg Matrix.unvecCol ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tileCascadedMatrix_def, Matrix.sum_mulVec]

/-- Equivalence between the full tile-structured uplink product
$\mathbf{G}\bar{\mathbf{\Phi}}\mathbf{H}$ with
$\bar{\mathbf{\Phi}} = \mathrm{blkdiag}(\mathbf{I}_{\bar{G}} \otimes \mathbf{\Phi}_1, \ldots)$
and the reduced tile channel $\mathrm{unvec}(\sum_i \mathbf{Q}_i \mathrm{vec}(\mathbf{\Phi}_i))$
(Eqs. `(5)`–`(6)`). -/
theorem full_uplinkTileChannel_eq_sum [Fintype Mbar] [Fintype G₂] [Fintype Gbar]
    [DecidableEq G₂] [DecidableEq Gbar]
    (Gfull : Matrix N ((Gbar × Mbar) × G₂) ℂ) (Φ : G₂ → Matrix Mbar Mbar ℂ)
    (Hfull : Matrix ((Gbar × Mbar) × G₂) K ℂ) :
    let G : G₂ × Gbar → Matrix N Mbar ℂ :=
      fun ij ↦ Gfull.submatrix id fun a ↦ ((ij.2, a), ij.1)
    let H : G₂ × Gbar → Matrix Mbar K ℂ :=
      fun ij ↦ Hfull.submatrix (fun a ↦ ((ij.2, a), ij.1)) id
    Gfull * tileScatteringMatrix Φ * Hfull =
      Matrix.unvecCol
        (∑ i : G₂, tileCascadedMatrix (uplinkCascadedMatrix G H) i *ᵥ Matrix.vec (Φ i)) := by
  intro G H
  rw [← uplinkTileChannel_eq_unvec_sum]
  have hrow : ∀ (n : N) (j : Gbar) (a : Mbar) (i : G₂),
      (Gfull * tileScatteringMatrix (Gbar := Gbar) Φ) n ((j, a), i) =
        ∑ b : Mbar, Gfull n ((j, b), i) * Φ i b a := by
    intro n j a i
    simp only [Matrix.mul_apply, tileScatteringMatrix_def, Matrix.blockDiagonal_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp
  ext n k
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [uplinkChannel_def, Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hrow, Matrix.mul_apply, G, H, Matrix.submatrix_apply, id_eq]

/-- Equivalence between the full tile-structured downlink product
$\mathbf{H}'\bar{\mathbf{\Theta}}\mathbf{G}'$ with
$\bar{\mathbf{\Theta}} = \mathrm{blkdiag}(\mathbf{I}_{\bar{G}} \otimes \mathbf{\Theta}_1, \ldots)$
and the reduced TDD tile channel
$\mathrm{unvec}^T(\sum_i \mathbf{Q}_i \mathrm{vec}(\mathbf{\Theta}_i^T))$ (Eqs. `(7)`–`(8)`). -/
theorem full_downlinkTileChannel_eq_sum [Fintype Mbar] [Fintype G₂] [Fintype Gbar]
    [DecidableEq G₂] [DecidableEq Gbar]
    (G : G₂ × Gbar → Matrix N Mbar ℂ) (H : G₂ × Gbar → Matrix Mbar K ℂ)
    (Θ : G₂ → Matrix Mbar Mbar ℂ) :
    let H'full : Matrix K ((Gbar × Mbar) × G₂) ℂ :=
      Matrix.of fun k jmi ↦ H (jmi.2, jmi.1.1) jmi.1.2 k
    let G'full : Matrix ((Gbar × Mbar) × G₂) N ℂ :=
      Matrix.of fun jmi n ↦ G (jmi.2, jmi.1.1) n jmi.1.2
    H'full * tileScatteringMatrix Θ * G'full =
      (Matrix.unvecCol (∑ i : G₂,
        tileCascadedMatrix (uplinkCascadedMatrix G H) i *ᵥ Matrix.vec (Θ i)ᵀ))ᵀ := by
  intro H'full G'full
  rw [← downlinkTileChannel_eq_transpose_unvec_sum]
  have hrow : ∀ (k : K) (j : Gbar) (a : Mbar) (i : G₂),
      (H'full * tileScatteringMatrix (Gbar := Gbar) Θ) k ((j, a), i) =
        ∑ b : Mbar, H (i, j) b k * Θ i b a := by
    intro k j a i
    simp only [Matrix.mul_apply, tileScatteringMatrix_def, Matrix.blockDiagonal_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply, H'full]
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp
  ext k n
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [downlinkChannel_def, Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hrow, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, G'full]

end TileConstruction

section OverheadAndComplexity

/-- Minimum pilot training overhead $T_1 = K \bar{M}^2 G_2$ for tile-based BD-RIS channel
estimation. -/
def trainingOverhead (K Mbar G₂ : ℕ) : ℕ :=
  K * Mbar ^ 2 * G₂

theorem trainingOverhead_def (K Mbar G₂ : ℕ) :
    trainingOverhead K Mbar G₂ = K * Mbar ^ 2 * G₂ := by
  rfl

/-- Equivalent expression $T_1 \bar{G} = K M \bar{M}$ relating training overhead, antenna count
$M = G_1 \bar{M}$, group count $G_1 = G_2 \bar{G}$, and tile size $\bar{G}$ (Table I). -/
theorem trainingOverhead_mul_tileSize {K M Mbar G₁ G₂ Gbar : ℕ}
    (hM : M = G₁ * Mbar) (hG : G₁ = G₂ * Gbar) :
    trainingOverhead K Mbar G₂ * Gbar = K * M * Mbar := by
  rw [trainingOverhead_def, hM, hG]
  ring

/-- Circuit complexity $C = (\bar{M} + 1) M / 2$ of a group-connected BD-RIS with $M$ ports and
group size $\bar{M}$ (Table I). -/
def circuitComplexity (M Mbar : ℕ) : ℕ :=
  (Mbar + 1) * M / 2

theorem circuitComplexity_def (M Mbar : ℕ) :
    circuitComplexity M Mbar = (Mbar + 1) * M / 2 := by
  rfl

/-- When $M = G_1 \bar{M}$, $(\bar{M} + 1) M$ is always even so $2 C = (\bar{M} + 1) M$. -/
theorem two_mul_circuitComplexity {M Mbar G₁ : ℕ} (hM : M = G₁ * Mbar) :
    2 * circuitComplexity M Mbar = (Mbar + 1) * M := by
  rw [circuitComplexity_def, hM]
  have heven : Even ((Mbar + 1) * (G₁ * Mbar)) := by
    rcases Nat.even_or_odd Mbar with h | h
    · exact (h.mul_left G₁).mul_left (Mbar + 1)
    · exact (h.add_one).mul_right (G₁ * Mbar)
  exact Nat.two_mul_div_two_of_even heven

/-- Table I scaling property: for fixed user antenna count $K$ and tile count $G_2$, the training
overhead $T_1 = K \bar{M}^2 G_2$ is non-decreasing in the group size $\bar{M}$. -/
theorem trainingOverhead_mono_Mbar {K Mbar₁ Mbar₂ G₂ : ℕ} (hM : Mbar₁ ≤ Mbar₂) :
    trainingOverhead K Mbar₁ G₂ ≤ trainingOverhead K Mbar₂ G₂ := by
  simp only [trainingOverhead_def]
  gcongr

/-- Table I scaling property: for fixed $K$, $M$, and tile size $\bar{G} > 0$, the training
overhead $T_1 = K M \bar{M} \bar{G}^{-1}$ is non-decreasing in the group size $\bar{M}$. -/
theorem trainingOverhead_mono_Mbar_of_fixed_M {K M Mbar₁ Mbar₂ G₁₁ G₁₂ G₂₁ G₂₂ Gbar : ℕ}
    (hM₁ : M = G₁₁ * Mbar₁) (hG₁ : G₁₁ = G₂₁ * Gbar)
    (hM₂ : M = G₁₂ * Mbar₂) (hG₂ : G₁₂ = G₂₂ * Gbar)
    (hGbar_pos : 0 < Gbar) (hMbar : Mbar₁ ≤ Mbar₂) :
    trainingOverhead K Mbar₁ G₂₁ ≤ trainingOverhead K Mbar₂ G₂₂ := by
  have h1 : trainingOverhead K Mbar₁ G₂₁ * Gbar ≤ trainingOverhead K Mbar₂ G₂₂ * Gbar := by
    rw [trainingOverhead_mul_tileSize hM₁ hG₁, trainingOverhead_mul_tileSize hM₂ hG₂]
    exact Nat.mul_le_mul_left (K * M) hMbar
  exact Nat.le_of_mul_le_mul_right h1 hGbar_pos

/-- Table I scaling property: for fixed $K, M, \bar{M}$, increasing the tile size $\bar{G}$
never increases the training overhead $T_1 = K \bar{M}^2 G_2$
(since $T_1 \bar{G} = K M \bar{M}$). -/
theorem trainingOverhead_antitone_tileSize {K M Mbar G₁₁ G₁₂ G₂₁ G₂₂ Gbar₁ Gbar₂ : ℕ}
    (hM₁ : M = G₁₁ * Mbar) (hG₁ : G₁₁ = G₂₁ * Gbar₁)
    (hM₂ : M = G₁₂ * Mbar) (hG₂ : G₁₂ = G₂₂ * Gbar₂)
    (hGbar_pos : 0 < Gbar₁) (hGbar : Gbar₁ ≤ Gbar₂) :
    trainingOverhead K Mbar G₂₂ ≤ trainingOverhead K Mbar G₂₁ := by
  have h1 : trainingOverhead K Mbar G₂₂ * Gbar₁ ≤ trainingOverhead K Mbar G₂₁ * Gbar₁ := by
    calc
      trainingOverhead K Mbar G₂₂ * Gbar₁
        ≤ trainingOverhead K Mbar G₂₂ * Gbar₂ := Nat.mul_le_mul_left _ hGbar
      _ = K * M * Mbar := trainingOverhead_mul_tileSize hM₂ hG₂
      _ = trainingOverhead K Mbar G₂₁ * Gbar₁ := (trainingOverhead_mul_tileSize hM₁ hG₁).symm
  exact Nat.le_of_mul_le_mul_right h1 hGbar_pos

/-- Table I scaling property: for fixed BD-RIS antenna count $M$, circuit complexity
$C = (\bar{M} + 1) M / 2$ is non-decreasing in the group size $\bar{M}$. -/
theorem circuitComplexity_mono_Mbar {M Mbar₁ Mbar₂ : ℕ} (hM : Mbar₁ ≤ Mbar₂) :
    circuitComplexity M Mbar₁ ≤ circuitComplexity M Mbar₂ := by
  simp only [circuitComplexity_def]
  exact Nat.div_le_div_right (by gcongr)

end OverheadAndComplexity

end Papers.arxiv_2403_18087
