module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Perelli, Carola-Bibiane
   Schonlieb, Matthias J. Ehrhardt, "Stochastic Multiresolution Image Sketching for Inverse
   Imaging Problems", arXiv:2412.10249, https://arxiv.org/abs/2412.10249. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt,
"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems",
arXiv:2412.10249 (v1), https://arxiv.org/abs/2412.10249.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2412_10249/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multiresolution Image Sketching Operators

This module formalizes the deterministic multiresolution image-domain sketching operators from
`arXiv:2412.10249v1` in `namespace Papers.arxiv_2412_10249`.

Vectorized `N × N` images in `EuclideanSpace ℝ (Fin (N * N))` are identified isometrically with
square arrays in `EuclideanSpace ℝ (Fin N × Fin N)` via `imageMatricize`. On dyadic grids of side
length `2 ^ q`, `decimateOp` performs `2 ^ i × 2 ^ i` block averaging onto the coarse grid of side
length `2 ^ (q - i)`, while `replicateUpsampleOp` performs unweighted piecewise-constant block
replication. Under the unweighted Euclidean inner products on fine and coarse grids, the
Hilbert-space adjoint of `decimateOp` carries the coarse cell-area factor `2 ^ (-2 * i)`, so
`lowResSketchOp = (decimateOp)† ∘L decimateOp` is `2 ^ (-2 * i)` times the orthogonal projection
`blockAvgProjOp = replicateUpsampleOp ∘L decimateOp` onto block-constant images. Appending the
full-resolution residual operator `residualSketchOp` produces a self-adjoint,
expectation-unbiased sketch family `multiresSketchFamily` and the induced sketched forward
operators `multiresForwardFamily`.

## Main declarations

* `imageMatricize`: linear isometry equivalence reshaping `Fin (N * N)` vectors into
  `Fin N × Fin N` square images.
* `decimateOp`, `replicateUpsampleOp`: `2 ^ i × 2 ^ i` block-averaging decimation operator and
  unweighted block-replication upsampling operator.
* `adjoint_decimateOp`, `mul_inner_decimateOp_eq_inner_replicateUpsampleOp`: Euclidean adjoint
  identity `(decimateOp q i hi)† = ((2 : ℝ) ^ (2 * i))⁻¹ • replicateUpsampleOp q i hi` and
  cell-area-weighted inner-product duality.
* `inner_decimateOp_ne_inner_replicateUpsampleOp`,
  `adjoint_decimateOp_ne_replicateUpsampleOp`: concrete `4 × 4 → 2 × 2` (`q = 2`, `i = 1`) witness
  separating the unweighted Euclidean adjoint from `replicateUpsampleOp`.
* `blockAvgProjOp`, `lowResSketchOp`, `lowResSketchOp_eq_smul_blockAvgProjOp`: orthogonal
  block-average projection `P_i` and coarse sketch `S_i = T_i† ∘L T_i = 2 ^ (-2 * i) • P_i`.
* `residualSketchOp`, `multiresProbFamily`, `multiresSketchFamily`, `multiresForwardFamily`:
  full-resolution residual sketch `S_r`, probability vector, unbiased self-adjoint sketch family,
  and sketched forward operators `K_i = K ∘L S_i` with coarse factorization
  `K_i = (K ∘L T_i†) ∘L T_i`.

## Source correspondence

Read against `arXiv:2412.10249v1`:

* `Sec2_ImaSk_Algorithm.tex`, `\label{eq:si}` (lines 6–10, 72–76):
  `sum_multiresProbFamily`, `sum_smul_multiresSketchFamily`, `sum_smul_multiresForwardFamily`.
* `Sec4_Simulations_Results.tex`, `\label{sec:sketches}` (lines 8–16):
  `imageMatricize`, `decimateOp`, `replicateUpsampleOp`, `adjoint_decimateOp`,
  `mul_inner_decimateOp_eq_inner_replicateUpsampleOp`, `blockAvgProjOp`, `lowResSketchOp`,
  `decimateOp_comp_replicateUpsampleOp`, `blockAvgProjOp_comp_self`, `adjoint_blockAvgProjOp`,
  `norm_blockAvgProjOp_le`, `lowResSketchOp_eq_smul_blockAvgProjOp`, `adjoint_lowResSketchOp`.
* `Sec4_Simulations_Results.tex`, `\label{eq:CT_sketches}` (lines 18–31):
  `residualSketchOp`, `multiresProbFamily`, `multiresSketchFamily`, `multiresForwardFamily`,
  `multiresForwardFamily_castSucc_eq_comp_decimateOp`, `adjoint_residualSketchOp`,
  `adjoint_multiresSketchFamily`.

## Formalization Notes

* `Sec4_Simulations_Results.tex`, lines 11–16 (`arXiv:2412.10249v1`): Line 11 defines the
  `2 ^ i × 2 ^ i` block-averaging decimation operator `T_i` with the normalization factor
  `2 ^ (-2 * i)`, while line 14 writes `T_i^*` as unweighted block replication `U_i`. Under the
  standard unweighted Euclidean inner products on `ℝ^d` and `ℝ^{d_i}`, unweighted replication
  satisfies `2 ^ (2 * i) * ⟪T_i x, u⟫_ℝ = ⟪x, U_i u⟫_ℝ`
  (`mul_inner_decimateOp_eq_inner_replicateUpsampleOp`), so the Euclidean adjoint is
  `T_i† = 2 ^ (-2 * i) • U_i` (`adjoint_decimateOp`) rather than `U_i`
  (`adjoint_decimateOp_ne_replicateUpsampleOp` and
  `inner_decimateOp_ne_inner_replicateUpsampleOp` at `q = 2, i = 1`). With the Euclidean adjoint,
  `S_i = T_i† ∘L T_i = 2 ^ (-2 * i) • P_i` (`lowResSketchOp_eq_smul_blockAvgProjOp`), consistent
  with line 16 noting that `S_i` is proportional to the projection `P_i = U_i ∘L T_i` onto
  piecewise-constant images.
-/

public section

noncomputable section

open Set
open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_2412_10249

/-! ### Square image matricization -/

/-- Reshapes a vectorized `N × N` image in `EuclideanSpace ℝ (Fin (N * N))` into a square `N × N`
array in `EuclideanSpace ℝ (Fin N × Fin N)` isometrically via `finProdFinEquiv`. -/
def imageMatricize (N : ℕ) :
    EuclideanSpace ℝ (Fin (N * N)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv.symm

/-- Defining formula for `imageMatricize`. -/
theorem imageMatricize_def (N : ℕ) :
    imageMatricize N = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv.symm := by
  rfl

@[simp, grind =]
theorem imageMatricize_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin (N * N)))
    (p : Fin N × Fin N) :
    imageMatricize N x p = x (finProdFinEquiv p) := by
  simp [imageMatricize, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

@[simp, grind =]
theorem imageMatricize_symm_apply (N : ℕ) (y : EuclideanSpace ℝ (Fin N × Fin N))
    (idx : Fin (N * N)) :
    (imageMatricize N).symm y idx = y (finProdFinEquiv.symm idx) := by
  simp [imageMatricize, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-! ### Dyadic block decimation, replication upsampling, Euclidean adjoint, and projection -/

/-- Fine-grid coordinate bound `2 ^ i * j + s < 2 ^ q` for a coarse block index `j < 2 ^ (q - i)`
and intra-block offset `s < 2 ^ i` when `i ≤ q`. -/
theorem two_pow_mul_add_lt {q i : ℕ} (hi : i ≤ q) (j : Fin (2 ^ (q - i))) (s : Fin (2 ^ i)) :
    2 ^ i * j.val + s.val < 2 ^ q := by
  have hpow : 2 ^ i * 2 ^ (q - i) = 2 ^ q := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  calc 2 ^ i * j.val + s.val
      < 2 ^ i * j.val + 2 ^ i := Nat.add_lt_add_left s.isLt _
    _ = 2 ^ i * (j.val + 1) := by ring
    _ ≤ 2 ^ i * 2 ^ (q - i) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt j.isLt)
    _ = 2 ^ q := hpow

/-- Coarse-grid coordinate bound `j / 2 ^ i < 2 ^ (q - i)` for a fine pixel index `j < 2 ^ q` when
`i ≤ q`. -/
theorem div_two_pow_lt {q i : ℕ} (hi : i ≤ q) (j : Fin (2 ^ q)) :
    j.val / 2 ^ i < 2 ^ (q - i) := by
  have hpow : 2 ^ (q - i) * 2 ^ i = 2 ^ q := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hj : j.val < 2 ^ (q - i) * 2 ^ i := hpow.symm ▸ j.isLt
  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hj)

private def blockIndexEquiv {q i : ℕ} (hi : i ≤ q) :
    Fin (2 ^ (q - i)) × Fin (2 ^ i) ≃ Fin (2 ^ q) where
  toFun p := ⟨2 ^ i * p.1.val + p.2.val, two_pow_mul_add_lt hi p.1 p.2⟩
  invFun idx := (⟨idx.val / 2 ^ i, div_two_pow_lt hi idx⟩,
    ⟨idx.val % 2 ^ i, Nat.mod_lt _ (by positivity)⟩)
  left_inv := by
    rintro ⟨j, s⟩
    ext
    · dsimp
      rw [mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt s.isLt, zero_add]
    · dsimp
      rw [mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
  right_inv idx := by
    ext
    dsimp
    exact Nat.div_add_mod idx.val (2 ^ i)

private def decimateMatLinear (q i : ℕ) (hi : i ≤ q) :
    EuclideanSpace ℝ (Fin (2 ^ q) × Fin (2 ^ q)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2 ^ (q - i)) × Fin (2 ^ (q - i))) where
  toFun X := WithLp.toLp 2 fun p ↦
    ((2 : ℝ) ^ (2 * i))⁻¹ * ∑ s : Fin (2 ^ i), ∑ t : Fin (2 ^ i),
      X (⟨2 ^ i * p.1.val + s.val, two_pow_mul_add_lt hi p.1 s⟩,
        ⟨2 ^ i * p.2.val + t.val, two_pow_mul_add_lt hi p.2 t⟩)
  map_add' X Y := by
    ext p
    simp only [PiLp.add_apply]
    simp_rw [Finset.sum_add_distrib]
    ring
  map_smul' c X := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [← Finset.mul_sum]
    ring

private def replicateMatLinear (q i : ℕ) (hi : i ≤ q) :
    EuclideanSpace ℝ (Fin (2 ^ (q - i)) × Fin (2 ^ (q - i))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2 ^ q) × Fin (2 ^ q)) where
  toFun Y := WithLp.toLp 2 fun p ↦
    Y (⟨p.1.val / 2 ^ i, div_two_pow_lt hi p.1⟩, ⟨p.2.val / 2 ^ i, div_two_pow_lt hi p.2⟩)
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl

/-- The `2 ^ i × 2 ^ i` block-averaging decimation operator mapping a vectorized `2 ^ q × 2 ^ q`
image to a `2 ^ (q - i) × 2 ^ (q - i)` coarse image by averaging each `2 ^ i × 2 ^ i` pixel
block. -/
def decimateOp (q i : ℕ) (hi : i ≤ q) :
    EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 ^ (q - i) * 2 ^ (q - i))) :=
  (imageMatricize (2 ^ (q - i))).symm.toContinuousLinearMap.comp
    ((decimateMatLinear q i hi).toContinuousLinearMap.comp
      (imageMatricize (2 ^ q)).toContinuousLinearMap)

/-- Matricized pixel formula for `decimateOp`: each coarse pixel `(j, k)` is the arithmetic mean of
the corresponding `2 ^ i × 2 ^ i` fine block. -/
theorem imageMatricize_decimateOp_apply {q i : ℕ} (hi : i ≤ q)
    (x : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)))
    (p : Fin (2 ^ (q - i)) × Fin (2 ^ (q - i))) :
    imageMatricize (2 ^ (q - i)) (decimateOp q i hi x) p =
      ((2 : ℝ) ^ (2 * i))⁻¹ * ∑ s : Fin (2 ^ i), ∑ t : Fin (2 ^ i),
        imageMatricize (2 ^ q) x
          (⟨2 ^ i * p.1.val + s.val, two_pow_mul_add_lt hi p.1 s⟩,
            ⟨2 ^ i * p.2.val + t.val, two_pow_mul_add_lt hi p.2 t⟩) := by
  simp [decimateOp, decimateMatLinear]

@[simp, grind =]
theorem decimateOp_apply {q i : ℕ} (hi : i ≤ q)
    (x : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)))
    (idx : Fin (2 ^ (q - i) * 2 ^ (q - i))) :
    decimateOp q i hi x idx =
      ((2 : ℝ) ^ (2 * i))⁻¹ * ∑ s : Fin (2 ^ i), ∑ t : Fin (2 ^ i),
        x (finProdFinEquiv
          (⟨2 ^ i * (finProdFinEquiv.symm idx).1.val + s.val,
            two_pow_mul_add_lt hi (finProdFinEquiv.symm idx).1 s⟩,
            ⟨2 ^ i * (finProdFinEquiv.symm idx).2.val + t.val,
              two_pow_mul_add_lt hi (finProdFinEquiv.symm idx).2 t⟩)) := by
  simp [decimateOp, decimateMatLinear]

/-- The unweighted `2 ^ i × 2 ^ i` block-replication upsampling operator mapping a coarse
`2 ^ (q - i) × 2 ^ (q - i)` image to a fine `2 ^ q × 2 ^ q` image that is constant on each
`2 ^ i × 2 ^ i` block. -/
def replicateUpsampleOp (q i : ℕ) (hi : i ≤ q) :
    EuclideanSpace ℝ (Fin (2 ^ (q - i) * 2 ^ (q - i))) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) :=
  (imageMatricize (2 ^ q)).symm.toContinuousLinearMap.comp
    ((replicateMatLinear q i hi).toContinuousLinearMap.comp
      (imageMatricize (2 ^ (q - i))).toContinuousLinearMap)

/-- Matricized pixel formula for `replicateUpsampleOp`: each fine pixel `(j, k)` evaluates the
coarse image at `(j / 2 ^ i, k / 2 ^ i)`. -/
theorem imageMatricize_replicateUpsampleOp_apply {q i : ℕ} (hi : i ≤ q)
    (y : EuclideanSpace ℝ (Fin (2 ^ (q - i) * 2 ^ (q - i))))
    (p : Fin (2 ^ q) × Fin (2 ^ q)) :
    imageMatricize (2 ^ q) (replicateUpsampleOp q i hi y) p =
      imageMatricize (2 ^ (q - i)) y
        (⟨p.1.val / 2 ^ i, div_two_pow_lt hi p.1⟩,
          ⟨p.2.val / 2 ^ i, div_two_pow_lt hi p.2⟩) := by
  simp [replicateUpsampleOp, replicateMatLinear]

@[simp, grind =]
theorem replicateUpsampleOp_apply {q i : ℕ} (hi : i ≤ q)
    (y : EuclideanSpace ℝ (Fin (2 ^ (q - i) * 2 ^ (q - i))))
    (idx : Fin (2 ^ q * 2 ^ q)) :
    replicateUpsampleOp q i hi y idx =
      y (finProdFinEquiv
        (⟨(finProdFinEquiv.symm idx).1.val / 2 ^ i,
          div_two_pow_lt hi (finProdFinEquiv.symm idx).1⟩,
          ⟨(finProdFinEquiv.symm idx).2.val / 2 ^ i,
            div_two_pow_lt hi (finProdFinEquiv.symm idx).2⟩)) := by
  simp [replicateUpsampleOp, replicateMatLinear]

/-- Cell-area-weighted `L²` duality between block-averaging decimation and unweighted block
replication: scaling the coarse Euclidean inner product by the block area `2 ^ (2 * i)` makes
`replicateUpsampleOp` dual to `decimateOp`. -/
theorem mul_inner_decimateOp_eq_inner_replicateUpsampleOp {q i : ℕ} (hi : i ≤ q)
    (x : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)))
    (u : EuclideanSpace ℝ (Fin (2 ^ (q - i) * 2 ^ (q - i)))) :
    (2 : ℝ) ^ (2 * i) * ⟪decimateOp q i hi x, u⟫_ℝ =
      ⟪x, replicateUpsampleOp q i hi u⟫_ℝ := by
  rw [← (imageMatricize (2 ^ (q - i))).inner_map_map (decimateOp q i hi x) u,
    ← (imageMatricize (2 ^ q)).inner_map_map x (replicateUpsampleOp q i hi u)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  let eBlock : (Fin (2 ^ (q - i)) × Fin (2 ^ (q - i))) × (Fin (2 ^ i) × Fin (2 ^ i)) ≃
      Fin (2 ^ q) × Fin (2 ^ q) :=
    (Equiv.prodProdProdComm _ _ _ _).trans
      ((blockIndexEquiv hi).prodCongr (blockIndexEquiv hi))
  conv_rhs =>
    rw [← eBlock.sum_comp (fun r ↦
      imageMatricize (2 ^ q) (replicateUpsampleOp q i hi u) r * imageMatricize (2 ^ q) x r)]
  have hrhs : ∑ z : (Fin (2 ^ (q - i)) × Fin (2 ^ (q - i))) × (Fin (2 ^ i) × Fin (2 ^ i)),
      imageMatricize (2 ^ q) (replicateUpsampleOp q i hi u) (eBlock z) *
        imageMatricize (2 ^ q) x (eBlock z) =
      ∑ p : Fin (2 ^ (q - i)) × Fin (2 ^ (q - i)), ∑ st : Fin (2 ^ i) × Fin (2 ^ i),
        imageMatricize (2 ^ q) (replicateUpsampleOp q i hi u) (eBlock (p, st)) *
          imageMatricize (2 ^ q) x (eBlock (p, st)) := Fintype.sum_prod_type _
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hrhs_inner : ∑ st : Fin (2 ^ i) × Fin (2 ^ i),
      imageMatricize (2 ^ q) (replicateUpsampleOp q i hi u) (eBlock (p, st)) *
        imageMatricize (2 ^ q) x (eBlock (p, st)) =
      ∑ s : Fin (2 ^ i), ∑ t : Fin (2 ^ i),
        imageMatricize (2 ^ q) (replicateUpsampleOp q i hi u) (eBlock (p, (s, t))) *
          imageMatricize (2 ^ q) x (eBlock (p, (s, t))) := Fintype.sum_prod_type _
  rw [hrhs_inner, imageMatricize_decimateOp_apply]
  have hcancel : (2 : ℝ) ^ (2 * i) *
      (imageMatricize (2 ^ (q - i)) u p *
        (((2 : ℝ) ^ (2 * i))⁻¹ * ∑ s : Fin (2 ^ i), ∑ t : Fin (2 ^ i),
          imageMatricize (2 ^ q) x
            (⟨2 ^ i * p.1.val + s.val, two_pow_mul_add_lt hi p.1 s⟩,
              ⟨2 ^ i * p.2.val + t.val, two_pow_mul_add_lt hi p.2 t⟩))) =
      imageMatricize (2 ^ (q - i)) u p *
        ∑ s : Fin (2 ^ i), ∑ t : Fin (2 ^ i),
          imageMatricize (2 ^ q) x
            (⟨2 ^ i * p.1.val + s.val, two_pow_mul_add_lt hi p.1 s⟩,
              ⟨2 ^ i * p.2.val + t.val, two_pow_mul_add_lt hi p.2 t⟩) := by
    have hpow_ne : (2 : ℝ) ^ (2 * i) ≠ 0 := by positivity
    calc (2 : ℝ) ^ (2 * i) * (imageMatricize (2 ^ (q - i)) u p *
          (((2 : ℝ) ^ (2 * i))⁻¹ * ∑ s : Fin (2 ^ i), ∑ t : Fin (2 ^ i),
            imageMatricize (2 ^ q) x
              (⟨2 ^ i * p.1.val + s.val, two_pow_mul_add_lt hi p.1 s⟩,
                ⟨2 ^ i * p.2.val + t.val, two_pow_mul_add_lt hi p.2 t⟩)))
        = ((2 : ℝ) ^ (2 * i) * ((2 : ℝ) ^ (2 * i))⁻¹) *
            (imageMatricize (2 ^ (q - i)) u p *
              ∑ s : Fin (2 ^ i), ∑ t : Fin (2 ^ i),
                imageMatricize (2 ^ q) x
                  (⟨2 ^ i * p.1.val + s.val, two_pow_mul_add_lt hi p.1 s⟩,
                    ⟨2 ^ i * p.2.val + t.val, two_pow_mul_add_lt hi p.2 t⟩)) := by ring
      _ = imageMatricize (2 ^ (q - i)) u p *
            ∑ s : Fin (2 ^ i), ∑ t : Fin (2 ^ i),
              imageMatricize (2 ^ q) x
                (⟨2 ^ i * p.1.val + s.val, two_pow_mul_add_lt hi p.1 s⟩,
                  ⟨2 ^ i * p.2.val + t.val, two_pow_mul_add_lt hi p.2 t⟩) := by
            rw [mul_inv_cancel₀ hpow_ne, one_mul]
  rw [hcancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hrep : imageMatricize (2 ^ q) (replicateUpsampleOp q i hi u) (eBlock (p, (s, t))) =
      imageMatricize (2 ^ (q - i)) u p := by
    rw [imageMatricize_replicateUpsampleOp_apply]
    apply congrArg (imageMatricize (2 ^ (q - i)) u)
    have h1 := (blockIndexEquiv hi).left_inv (p.1, s)
    have h2 := (blockIndexEquiv hi).left_inv (p.2, t)
    ext
    · exact congrArg (fun z ↦ z.1.val) h1
    · exact congrArg (fun z ↦ z.1.val) h2
  rw [hrep]
  rfl

/-- Under the unweighted Euclidean inner products on `ℝ^d` and `ℝ^{d_i}`, the Hilbert-space adjoint
of `decimateOp q i hi` is `((2 : ℝ) ^ (2 * i))⁻¹ • replicateUpsampleOp q i hi`. -/
theorem adjoint_decimateOp {q i : ℕ} (hi : i ≤ q) :
    (decimateOp q i hi)† = ((2 : ℝ) ^ (2 * i))⁻¹ • replicateUpsampleOp q i hi := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u x
  rw [smul_apply, real_inner_smul_left,
    real_inner_comm x (replicateUpsampleOp q i hi u),
    ← mul_inner_decimateOp_eq_inner_replicateUpsampleOp hi x u,
    real_inner_comm (decimateOp q i hi x) u]
  have hpow_ne : (2 : ℝ) ^ (2 * i) ≠ 0 := by positivity
  calc ((2 : ℝ) ^ (2 * i))⁻¹ * ((2 : ℝ) ^ (2 * i) * ⟪decimateOp q i hi x, u⟫_ℝ)
      = (((2 : ℝ) ^ (2 * i))⁻¹ * (2 : ℝ) ^ (2 * i)) * ⟪decimateOp q i hi x, u⟫_ℝ := by ring
    _ = ⟪decimateOp q i hi x, u⟫_ℝ := by rw [inv_mul_cancel₀ hpow_ne, one_mul]

/-- Decimation is a left inverse to unweighted block replication: averaging each `2 ^ i × 2 ^ i`
constant block recovers the coarse image identically. -/
theorem decimateOp_comp_replicateUpsampleOp {q i : ℕ} (hi : i ≤ q) :
    (decimateOp q i hi).comp (replicateUpsampleOp q i hi) = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro u
  apply (imageMatricize (2 ^ (q - i))).injective
  ext p
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    imageMatricize_decimateOp_apply]
  have hterm : ∀ (s : Fin (2 ^ i)) (t : Fin (2 ^ i)),
      imageMatricize (2 ^ q) (replicateUpsampleOp q i hi u)
        (⟨2 ^ i * p.1.val + s.val, two_pow_mul_add_lt hi p.1 s⟩,
          ⟨2 ^ i * p.2.val + t.val, two_pow_mul_add_lt hi p.2 t⟩) =
        imageMatricize (2 ^ (q - i)) u p := by
    intro s t
    rw [imageMatricize_replicateUpsampleOp_apply]
    apply congrArg (imageMatricize (2 ^ (q - i)) u)
    have h1 := (blockIndexEquiv hi).left_inv (p.1, s)
    have h2 := (blockIndexEquiv hi).left_inv (p.2, t)
    ext
    · exact congrArg (fun z ↦ z.1.val) h1
    · exact congrArg (fun z ↦ z.1.val) h2
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : ((2 ^ i : ℕ) : ℝ) * ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ (2 * i) := by
    push_cast
    rw [← pow_add, two_mul]
  have hpow_ne : (2 : ℝ) ^ (2 * i) ≠ 0 := by positivity
  calc ((2 : ℝ) ^ (2 * i))⁻¹ * (((2 ^ i : ℕ) : ℝ) * (((2 ^ i : ℕ) : ℝ) *
        imageMatricize (2 ^ (q - i)) u p))
      = (((2 : ℝ) ^ (2 * i))⁻¹ * (((2 ^ i : ℕ) : ℝ) * ((2 ^ i : ℕ) : ℝ))) *
          imageMatricize (2 ^ (q - i)) u p := by ring
    _ = imageMatricize (2 ^ (q - i)) u p := by rw [hpow, inv_mul_cancel₀ hpow_ne, one_mul]

@[simp, grind =]
theorem decimateOp_replicateUpsampleOp_apply {q i : ℕ} (hi : i ≤ q)
    (u : EuclideanSpace ℝ (Fin (2 ^ (q - i) * 2 ^ (q - i)))) :
    decimateOp q i hi (replicateUpsampleOp q i hi u) = u := by
  simpa using DFunLike.congr_fun (decimateOp_comp_replicateUpsampleOp hi) u

/-- Concrete `4 × 4 → 2 × 2` (`q = 2, i = 1`) vectors witnessing that unweighted block replication
does not satisfy the unweighted Euclidean adjoint identity for `decimateOp 2 1`. -/
theorem inner_decimateOp_ne_inner_replicateUpsampleOp :
    let u : EuclideanSpace ℝ (Fin (2 ^ (2 - 1) * 2 ^ (2 - 1))) :=
      EuclideanSpace.single 0 (1 : ℝ)
    let x : EuclideanSpace ℝ (Fin (2 ^ 2 * 2 ^ 2)) :=
      replicateUpsampleOp 2 1 (Nat.le_succ 1) u
    ⟪decimateOp 2 1 (Nat.le_succ 1) x, u⟫_ℝ ≠
      ⟪x, replicateUpsampleOp 2 1 (Nat.le_succ 1) u⟫_ℝ := by
  dsimp only
  intro heq
  set u : EuclideanSpace ℝ (Fin (2 ^ (2 - 1) * 2 ^ (2 - 1))) := EuclideanSpace.single 0 (1 : ℝ)
  have hscaled := mul_inner_decimateOp_eq_inner_replicateUpsampleOp (q := 2) (i := 1)
    (Nat.le_succ 1) (replicateUpsampleOp 2 1 (Nat.le_succ 1) u) u
  rw [decimateOp_replicateUpsampleOp_apply] at heq hscaled
  have hu_norm : ⟪u, u⟫_ℝ = 1 := by
    simp [u]
  rw [← heq, hu_norm] at hscaled
  norm_num at hscaled

/-- Existence form of the `4 × 4 → 2 × 2` (`q = 2, i = 1`) inner-product discrepancy between
`decimateOp 2 1` and unweighted `replicateUpsampleOp 2 1`. -/
theorem exists_inner_decimateOp_ne_inner_replicateUpsampleOp :
    ∃ (x : EuclideanSpace ℝ (Fin (2 ^ 2 * 2 ^ 2)))
      (u : EuclideanSpace ℝ (Fin (2 ^ (2 - 1) * 2 ^ (2 - 1)))),
      ⟪decimateOp 2 1 (Nat.le_succ 1) x, u⟫_ℝ ≠
        ⟪x, replicateUpsampleOp 2 1 (Nat.le_succ 1) u⟫_ℝ :=
  ⟨_, _, inner_decimateOp_ne_inner_replicateUpsampleOp⟩

/-- On a `4 × 4` image (`q = 2`) with `2 × 2` block averaging (`i = 1`), the Euclidean adjoint
`(decimateOp 2 1 _)†` is distinct from the unweighted replication operator
`replicateUpsampleOp 2 1 _`. -/
theorem adjoint_decimateOp_ne_replicateUpsampleOp :
    (decimateOp 2 1 (Nat.le_succ 1))† ≠ replicateUpsampleOp 2 1 (Nat.le_succ 1) := by
  intro hadj
  obtain ⟨x, u, hne⟩ := exists_inner_decimateOp_ne_inner_replicateUpsampleOp
  apply hne
  rw [← hadj, ContinuousLinearMap.adjoint_inner_right]

/-- The orthogonal projection `P_i = U_i ∘L T_i` onto the subspace of `2 ^ i × 2 ^ i`
block-constant images in `EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q))`. -/
def blockAvgProjOp (q i : ℕ) (hi : i ≤ q) :
    EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ] EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) :=
  (replicateUpsampleOp q i hi).comp (decimateOp q i hi)

/-- Defining composition formula for `blockAvgProjOp`. -/
theorem blockAvgProjOp_def (q i : ℕ) (hi : i ≤ q) :
    blockAvgProjOp q i hi = (replicateUpsampleOp q i hi).comp (decimateOp q i hi) := by
  unfold blockAvgProjOp
  rfl

@[simp, grind =]
theorem blockAvgProjOp_apply {q i : ℕ} (hi : i ≤ q)
    (x : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q))) :
    blockAvgProjOp q i hi x = replicateUpsampleOp q i hi (decimateOp q i hi x) := by
  unfold blockAvgProjOp
  rfl

/-- The coarse-resolution image-domain sketch operator `S_i = T_i† ∘L T_i` formed from `decimateOp`
and its Euclidean adjoint. -/
def lowResSketchOp (q i : ℕ) (hi : i ≤ q) :
    EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ] EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) :=
  ((decimateOp q i hi)†).comp (decimateOp q i hi)

/-- Defining Gram composition formula for `lowResSketchOp`. -/
theorem lowResSketchOp_def (q i : ℕ) (hi : i ≤ q) :
    lowResSketchOp q i hi = ((decimateOp q i hi)†).comp (decimateOp q i hi) := by
  unfold lowResSketchOp
  rfl

@[simp, grind =]
theorem lowResSketchOp_apply {q i : ℕ} (hi : i ≤ q)
    (x : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q))) :
    lowResSketchOp q i hi x = ((decimateOp q i hi)†) (decimateOp q i hi x) := by
  unfold lowResSketchOp
  rfl

/-- The coarse sketch `lowResSketchOp` is `((2 : ℝ) ^ (2 * i))⁻¹` times the block-constant
projection `blockAvgProjOp`. -/
theorem lowResSketchOp_eq_smul_blockAvgProjOp {q i : ℕ} (hi : i ≤ q) :
    lowResSketchOp q i hi = ((2 : ℝ) ^ (2 * i))⁻¹ • blockAvgProjOp q i hi := by
  rw [lowResSketchOp_def, adjoint_decimateOp, ContinuousLinearMap.smul_comp, blockAvgProjOp_def]

/-- The block-constant averaging operator `blockAvgProjOp` is idempotent. -/
theorem blockAvgProjOp_comp_self {q i : ℕ} (hi : i ≤ q) :
    (blockAvgProjOp q i hi).comp (blockAvgProjOp q i hi) = blockAvgProjOp q i hi := by
  rw [blockAvgProjOp_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (decimateOp q i hi),
    decimateOp_comp_replicateUpsampleOp, ContinuousLinearMap.id_comp]

/-- The coarse Gram sketch `lowResSketchOp` equals its Euclidean adjoint. -/
theorem adjoint_lowResSketchOp {q i : ℕ} (hi : i ≤ q) :
    (lowResSketchOp q i hi)† = lowResSketchOp q i hi := by
  rw [lowResSketchOp_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- The block-constant projection `blockAvgProjOp` equals its Euclidean adjoint. -/
theorem adjoint_blockAvgProjOp {q i : ℕ} (hi : i ≤ q) :
    (blockAvgProjOp q i hi)† = blockAvgProjOp q i hi := by
  have hpow_ne : (2 : ℝ) ^ (2 * i) ≠ 0 := by positivity
  have heq : blockAvgProjOp q i hi = (2 : ℝ) ^ (2 * i) • lowResSketchOp q i hi := by
    rw [lowResSketchOp_eq_smul_blockAvgProjOp, smul_smul, mul_inv_cancel₀ hpow_ne, one_smul]
  rw [heq, map_smul, adjoint_lowResSketchOp]

/-- Orthogonal projection nonexpansiveness: `blockAvgProjOp` never increases the Euclidean norm of
an image. -/
theorem norm_blockAvgProjOp_le {q i : ℕ} (hi : i ≤ q)
    (x : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q))) :
    ‖blockAvgProjOp q i hi x‖ ≤ ‖x‖ := by
  set y := blockAvgProjOp q i hi x
  rcases eq_or_lt_of_le (norm_nonneg y) with hy | hy
  · rw [← hy]
    exact norm_nonneg x
  have hsq : ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
    have hidem : blockAvgProjOp q i hi y = y :=
      DFunLike.congr_fun (blockAvgProjOp_comp_self hi) x
    calc ‖y‖ * ‖y‖
        = ‖y‖ ^ 2 := (sq ‖y‖).symm
      _ = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
      _ = ⟪blockAvgProjOp q i hi x, y⟫_ℝ := rfl
      _ = ⟪x, ((blockAvgProjOp q i hi)†) y⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right _ x y).symm
      _ = ⟪x, y⟫_ℝ := by rw [adjoint_blockAvgProjOp, hidem]
      _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  exact le_of_mul_le_mul_right hsq hy

/-! ### Residual full-resolution sketch and unbiased multiresolution family -/

/-- Full-resolution residual sketch operator
`S_r = p_r⁻¹ • (I - ∑_{s} p_s • S_{levels s})` with `p_r = 1 - ∑_{s} p_s`, compensating coarse
blurring so that the weighted expectation equals the identity operator. -/
def residualSketchOp (q : ℕ) {r_low : ℕ} (levels : Fin r_low → ℕ) (hlev : ∀ s, levels s ≤ q)
    (pLow : Fin r_low → ℝ) :
    EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ] EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) :=
  (1 - ∑ s : Fin r_low, pLow s)⁻¹ •
    (ContinuousLinearMap.id ℝ _ -
      ∑ s : Fin r_low, pLow s • lowResSketchOp q (levels s) (hlev s))

/-- Defining formula for `residualSketchOp`. -/
theorem residualSketchOp_def (q : ℕ) {r_low : ℕ} (levels : Fin r_low → ℕ)
    (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ) :
    residualSketchOp q levels hlev pLow =
      (1 - ∑ s : Fin r_low, pLow s)⁻¹ •
        (ContinuousLinearMap.id ℝ _ -
          ∑ s : Fin r_low, pLow s • lowResSketchOp q (levels s) (hlev s)) := by
  unfold residualSketchOp
  rfl

/-- The full-resolution residual sketch `residualSketchOp` equals its Euclidean adjoint. -/
theorem adjoint_residualSketchOp (q : ℕ) {r_low : ℕ} (levels : Fin r_low → ℕ)
    (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ) :
    (residualSketchOp q levels hlev pLow)† = residualSketchOp q levels hlev pLow := by
  rw [residualSketchOp_def, map_smul, map_sub, ContinuousLinearMap.adjoint_id, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, adjoint_lowResSketchOp]

/-- Multiresolution selection probability vector on `Fin (r_low + 1)`, appending the residual
full-resolution probability `1 - ∑ s, pLow s` to `pLow`. -/
def multiresProbFamily {r_low : ℕ} (pLow : Fin r_low → ℝ) : Fin (r_low + 1) → ℝ :=
  Fin.snoc pLow (1 - ∑ s : Fin r_low, pLow s)

/-- Defining `Fin.snoc` formula for `multiresProbFamily`. -/
theorem multiresProbFamily_def {r_low : ℕ} (pLow : Fin r_low → ℝ) :
    multiresProbFamily pLow = Fin.snoc pLow (1 - ∑ s : Fin r_low, pLow s) := by
  unfold multiresProbFamily
  rfl

@[simp, grind =]
theorem multiresProbFamily_castSucc {r_low : ℕ} (pLow : Fin r_low → ℝ) (s : Fin r_low) :
    multiresProbFamily pLow (Fin.castSucc s) = pLow s := by
  simp [multiresProbFamily]

@[simp, grind =]
theorem multiresProbFamily_last {r_low : ℕ} (pLow : Fin r_low → ℝ) :
    multiresProbFamily pLow (Fin.last r_low) = 1 - ∑ s : Fin r_low, pLow s := by
  simp [multiresProbFamily]

/-- The multiresolution probabilities `multiresProbFamily pLow` always sum to `1`. -/
theorem sum_multiresProbFamily {r_low : ℕ} (pLow : Fin r_low → ℝ) :
    ∑ idx : Fin (r_low + 1), multiresProbFamily pLow idx = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- When every coarse probability is positive and their sum is strictly below `1`, every entry of
`multiresProbFamily pLow` is strictly positive. -/
theorem multiresProbFamily_pos {r_low : ℕ} {pLow : Fin r_low → ℝ} (hp : ∀ s, 0 < pLow s)
    (hsum : ∑ s : Fin r_low, pLow s < 1) (idx : Fin (r_low + 1)) :
    0 < multiresProbFamily pLow idx := by
  refine Fin.lastCases ?_ ?_ idx
  · simp [sub_pos, hsum]
  · intro s
    simp [hp s]

/-- Multiresolution image-domain sketch family `S : Fin (r_low + 1) → (ℝ^d →L[ℝ] ℝ^d)` consisting
of the `r_low` coarse sketches `lowResSketchOp` followed by `residualSketchOp`. -/
def multiresSketchFamily (q : ℕ) {r_low : ℕ} (levels : Fin r_low → ℕ) (hlev : ∀ s, levels s ≤ q)
    (pLow : Fin r_low → ℝ) :
    Fin (r_low + 1) →
      EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ] EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) :=
  Fin.snoc (fun s ↦ lowResSketchOp q (levels s) (hlev s)) (residualSketchOp q levels hlev pLow)

/-- Defining `Fin.snoc` formula for `multiresSketchFamily`. -/
theorem multiresSketchFamily_def (q : ℕ) {r_low : ℕ} (levels : Fin r_low → ℕ)
    (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ) :
    multiresSketchFamily q levels hlev pLow =
      Fin.snoc (fun s ↦ lowResSketchOp q (levels s) (hlev s))
        (residualSketchOp q levels hlev pLow) := by
  unfold multiresSketchFamily
  rfl

@[simp, grind =]
theorem multiresSketchFamily_castSucc (q : ℕ) {r_low : ℕ} (levels : Fin r_low → ℕ)
    (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ) (s : Fin r_low) :
    multiresSketchFamily q levels hlev pLow (Fin.castSucc s) =
      lowResSketchOp q (levels s) (hlev s) := by
  simp [multiresSketchFamily]

@[simp, grind =]
theorem multiresSketchFamily_last (q : ℕ) {r_low : ℕ} (levels : Fin r_low → ℕ)
    (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ) :
    multiresSketchFamily q levels hlev pLow (Fin.last r_low) =
      residualSketchOp q levels hlev pLow := by
  simp [multiresSketchFamily]

/-- Every sketch operator in `multiresSketchFamily` equals its Euclidean adjoint. -/
theorem adjoint_multiresSketchFamily (q : ℕ) {r_low : ℕ} (levels : Fin r_low → ℕ)
    (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ) (idx : Fin (r_low + 1)) :
    (multiresSketchFamily q levels hlev pLow idx)† =
      multiresSketchFamily q levels hlev pLow idx := by
  refine Fin.lastCases ?_ ?_ idx
  · simp [adjoint_residualSketchOp]
  · intro s
    simp [adjoint_lowResSketchOp]

/-- Every sketch operator in `multiresSketchFamily` is self-adjoint in the `Star` algebra of
continuous linear endomorphisms. -/
theorem isSelfAdjoint_multiresSketchFamily (q : ℕ) {r_low : ℕ} (levels : Fin r_low → ℕ)
    (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ) (idx : Fin (r_low + 1)) :
    IsSelfAdjoint (multiresSketchFamily q levels hlev pLow idx) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    (adjoint_multiresSketchFamily q levels hlev pLow idx)

/-- Unbiasedness of the multiresolution sketch family: whenever the residual full-resolution
weight `1 - ∑ s, pLow s` is nonzero, the probability-weighted sum of `multiresSketchFamily` equals
the identity operator. -/
theorem sum_smul_multiresSketchFamily (q : ℕ) {r_low : ℕ} (levels : Fin r_low → ℕ)
    (hlev : ∀ s, levels s ≤ q) {pLow : Fin r_low → ℝ}
    (hp : 1 - ∑ s : Fin r_low, pLow s ≠ 0) :
    ∑ idx : Fin (r_low + 1),
        multiresProbFamily pLow idx • multiresSketchFamily q levels hlev pLow idx =
      ContinuousLinearMap.id ℝ _ := by
  rw [Fin.sum_univ_castSucc]
  simp only [multiresProbFamily_castSucc, multiresSketchFamily_castSucc,
    multiresProbFamily_last, multiresSketchFamily_last, residualSketchOp_def]
  rw [smul_smul, mul_inv_cancel₀ hp, one_smul, add_sub_cancel]

/-- Sketched forward operator family `K_idx = K ∘L S_idx` obtained by pre-composing a bounded
linear forward model `K` with `multiresSketchFamily`. -/
def multiresForwardFamily (q : ℕ) {m r_low : ℕ}
    (K : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (levels : Fin r_low → ℕ) (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ)
    (idx : Fin (r_low + 1)) :
    EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  K.comp (multiresSketchFamily q levels hlev pLow idx)

/-- Defining composition formula for `multiresForwardFamily`. -/
theorem multiresForwardFamily_def (q : ℕ) {m r_low : ℕ}
    (K : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (levels : Fin r_low → ℕ) (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ)
    (idx : Fin (r_low + 1)) :
    multiresForwardFamily q K levels hlev pLow idx =
      K.comp (multiresSketchFamily q levels hlev pLow idx) := by
  unfold multiresForwardFamily
  rfl

@[simp, grind =]
theorem multiresForwardFamily_apply (q : ℕ) {m r_low : ℕ}
    (K : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (levels : Fin r_low → ℕ) (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ)
    (idx : Fin (r_low + 1)) (x : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q))) :
    multiresForwardFamily q K levels hlev pLow idx x =
      K (multiresSketchFamily q levels hlev pLow idx x) := by
  unfold multiresForwardFamily
  rfl

/-- Coarse-level factorization `K_{castSucc s} = (K ∘L T_s†) ∘L T_s`: evaluating a coarse forward
sketch factors through decimation to the low-resolution grid followed by the reduced forward
operator `R_s = K ∘L T_s†`. -/
theorem multiresForwardFamily_castSucc_eq_comp_decimateOp (q : ℕ) {m r_low : ℕ}
    (K : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (levels : Fin r_low → ℕ) (hlev : ∀ s, levels s ≤ q) (pLow : Fin r_low → ℝ)
    (s : Fin r_low) :
    multiresForwardFamily q K levels hlev pLow (Fin.castSucc s) =
      (K.comp ((decimateOp q (levels s) (hlev s))†)).comp
        (decimateOp q (levels s) (hlev s)) := by
  rw [multiresForwardFamily_def, multiresSketchFamily_castSucc, lowResSketchOp_def,
    ContinuousLinearMap.comp_assoc]

/-- Exact forward-operator decomposition: whenever `1 - ∑ s, pLow s ≠ 0`, the probability-weighted
expectation of `multiresForwardFamily` equals the full-resolution forward operator `K`. -/
theorem sum_smul_multiresForwardFamily (q : ℕ) {m r_low : ℕ}
    (K : EuclideanSpace ℝ (Fin (2 ^ q * 2 ^ q)) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (levels : Fin r_low → ℕ) (hlev : ∀ s, levels s ≤ q) {pLow : Fin r_low → ℝ}
    (hp : 1 - ∑ s : Fin r_low, pLow s ≠ 0) :
    ∑ idx : Fin (r_low + 1),
        multiresProbFamily pLow idx • multiresForwardFamily q K levels hlev pLow idx = K := by
  apply ContinuousLinearMap.ext
  intro x
  have hid := DFunLike.congr_fun (sum_smul_multiresSketchFamily q levels hlev hp) x
  simp only [sum_apply, smul_apply, ContinuousLinearMap.id_apply] at hid ⊢
  simp_rw [multiresForwardFamily_apply, ← map_smul K, ← map_sum K, hid]

end Papers.arxiv_2412_10249

end

end
