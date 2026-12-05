module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Nemeth, Kurt Nihei, Alex Loddoch,
   Anusha Sekar, Ken Bube, John Washbourne, Luke Decker, Sam Kaplan, Chunling Wu, Andrey
   Shabelansky, Milad Bader, Ovidiu Cristea, Ziyi Yin, "Superstep wavefield propagation",
   arXiv:2406.05154 (v1), https://arxiv.org/abs/2406.05154v1, DOI:
   https://doi.org/10.1016/j.wavemoti.2024.103489. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2406_05154.FirstOrder
public import Papers.arxiv_2406_05154.SecondOrder

/-!
# Propagator Matrix Decomposition, Superstepping Algorithms, Causal Diamonds, and Truncation

Formalizes Section 3 (`eq:gf1`–`eq:gf8`, `alg:alg1`–`alg:alg3`, `fig:num2`), Section 4.1
(`fig:num4`, `fig:num5a`), and Section 5 (`lines 1066–1088`) of Nemeth et al., *Superstep wavefield
propagation* (`arXiv:2406.05154v1`).

## Main declarations

* `Papers.arxiv_2406_05154.propBlockRowSupport`, `cutWavefieldSegment`, `pmRowDot`,
  `pmRowDot_eq_mulVec`: sparse propagator row support, local wavefield segment cropping, and
  row-wise dot-product equivalence (`eq:gf4`, `eq:gf5`, `eq:gf8`).
* `Papers.arxiv_2406_05154.blockMat_mulVec_inl`, `blockMat_mulVec_inr`,
  `firstOrderStepMatrix_pow_mulVec_inl`, `secondOrderStepMatrix_pow_mulVec_inl`,
  `secondOrderStepMatrix_pow_mulVec_inr`: $2\times 2$ block propagator decomposition for first- and
  second-order superstep systems (`eq:gf1`–`eq:gf3`).
* `Papers.arxiv_2406_05154.mulVec_single_one`, `huygens_superposition`,
  `transpose_pow_apply`, `isSymm_mul_pow_of_isSymm`: unit-impulse Green's function columns, Huygens
  superposition (`eq:gf5`, lines 1066–1077), and Wapenaar reciprocity (`line 720`).
* `Papers.arxiv_2406_05154.superstepAcousticStep`, `superstepAcousticRun`,
  `superstepGeneralStep`, `superstepGeneralRun`, `superstepMultiSurveyStep`,
  `superstepMultiSurveyRun`: Algorithms 1, 2, and 3 (`alg:alg1`–`alg:alg3`) and exact equivalence
  to matrix-power propagation.
* `Papers.arxiv_2406_05154.gridL1Dist`, `causalDiamond`, `gridL1Dist_pow_le_of_step_le`,
  `propBlockRowSupport_pow_subset_causalDiamond`: finite-speed $\ell^1$ causal diamond compact
  support bound (`fig:num2`, `fig:num4`).
* `Papers.arxiv_2406_05154.truncatePMToDomain`, `IsSommerfeldNonReentry`,
  `truncatePMToDomain_pow_eq_of_sommerfeld`, `pow_two_sub_truncatePMToDomain_pow_two`:
  virtual-boundary PM truncation, Sommerfeld non-reentry equivalence, and reflecting-boundary
  discrepancy (`fig:num5a`, lines 1079–1088).

## Source correspondence

* Section 3 (`Superstepping_main.tex`, lines 597–888, `eq:gf1`–`eq:gf8`, `alg:alg1`–`alg:alg3`,
  `fig:num2`).
* Section 4.1 (`Superstepping_main.tex`, lines 897–950, `fig:num4`, `fig:num5a`).
* Section 5 (`Superstepping_main.tex`, lines 1066–1088, Huygens principle and virtual-boundary
  PM truncation).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2406_05154

/-! ### 1. Sparse Propagator Row Support, Wavefield Cropping, and Block Decomposition -/

section SparseSupport

variable {LocOut LocIn R : Type*}

/-- Nonzero column support `{j | M i j ≠ 0}` of row `i` of a propagator matrix block
(`eq:gf5`, `eq:gf8`). -/
noncomputable def propBlockRowSupport [Fintype LocIn] [Zero R]
    (M : Matrix LocOut LocIn R) (i : LocOut) : Finset LocIn :=
  @Finset.filter LocIn (fun j ↦ M i j ≠ 0) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `propBlockRowSupport`. -/
theorem propBlockRowSupport_def [Fintype LocIn] [Zero R] (M : Matrix LocOut LocIn R) (i : LocOut) :
    propBlockRowSupport M i =
      @Finset.filter LocIn (fun j ↦ M i j ≠ 0) (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_propBlockRowSupport [Fintype LocIn] [Zero R]
    {M : Matrix LocOut LocIn R} {i : LocOut} {j : LocIn} :
    j ∈ propBlockRowSupport M i ↔ M i j ≠ 0 := by
  simp [propBlockRowSupport_def]

/-- Characterization of when a finite stencil `S` contains the nonzero support of row `i`. -/
theorem propBlockRowSupport_subset_iff [Fintype LocIn] [Zero R]
    {M : Matrix LocOut LocIn R} {i : LocOut} {S : Finset LocIn} :
    propBlockRowSupport M i ⊆ S ↔ ∀ j : LocIn, M i j ≠ 0 → j ∈ S := by
  simp [Finset.subset_iff]

/-- At `k = 0` (identity matrix), the nonzero row support at `i` is contained in `{i}`
(`lines 712–713`). -/
theorem propBlockRowSupport_one_subset {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    [Zero R] [One R] (i : Loc) :
    propBlockRowSupport (1 : Matrix Loc Loc R) i ⊆ {i} := by
  intro j hj
  rw [mem_propBlockRowSupport, Matrix.one_apply] at hj
  simp only [Finset.mem_singleton]
  by_contra hne
  exact hj (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)

/-- Crop a wavefield `w : LocIn → R` to the spatial index set `S : Finset LocIn`
(`CutWavefieldSegment`, `eq:gf8`, `alg:alg1`–`alg:alg3`). -/
def cutWavefieldSegment (S : Finset LocIn) (w : LocIn → R) : S → R := fun j ↦ w j.1

/-- Definitional expansion of `cutWavefieldSegment`. -/
theorem cutWavefieldSegment_def (S : Finset LocIn) (w : LocIn → R) :
    cutWavefieldSegment S w = fun j : S ↦ w j.1 := by rfl

@[simp]
theorem cutWavefieldSegment_apply (S : Finset LocIn) (w : LocIn → R) (j : S) :
    cutWavefieldSegment S w j = w j.1 := by rfl

/-- Local dot product `G_i(k) · \tilde{u}_i(n)` between row `i` of propagator block `M` and the
cropped wavefield segment on `S` (`eq:gf8`). -/
def pmRowDot [AddCommMonoid R] [Mul R]
    (M : Matrix LocOut LocIn R) (i : LocOut) (S : Finset LocIn) (w : LocIn → R) : R :=
  ∑ j ∈ S, M i j * w j

/-- Definitional expansion of `pmRowDot`. -/
theorem pmRowDot_def [AddCommMonoid R] [Mul R]
    (M : Matrix LocOut LocIn R) (i : LocOut) (S : Finset LocIn) (w : LocIn → R) :
    pmRowDot M i S w = ∑ j ∈ S, M i j * w j := by rfl

/-- `pmRowDot` written explicitly over the subtype `S` using `cutWavefieldSegment` (`eq:gf8`). -/
theorem pmRowDot_eq_sum_cutWavefieldSegment [AddCommMonoid R] [Mul R]
    (M : Matrix LocOut LocIn R) (i : LocOut) (S : Finset LocIn) (w : LocIn → R) :
    pmRowDot M i S w = ∑ j : S, M i j.1 * cutWavefieldSegment S w j := by
  rw [pmRowDot_def, ← Finset.sum_coe_sort]; rfl

/-- Exact equivalence of the local cropped dot product `pmRowDot M i S w` and the full
matrix-vector entry `(M *ᵥ w) i` whenever `S` covers `propBlockRowSupport M i` (`eq:gf8`). -/
theorem pmRowDot_eq_mulVec [Fintype LocIn] [NonAssocSemiring R]
    {M : Matrix LocOut LocIn R} {i : LocOut} {S : Finset LocIn}
    (hS : propBlockRowSupport M i ⊆ S) (w : LocIn → R) :
    pmRowDot M i S w = (M *ᵥ w) i := by
  rw [pmRowDot_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
  have hzero : M i j = 0 := by
    by_contra hne
    exact hjS (hS (mem_propBlockRowSupport.mpr hne))
  simp [hzero]

/-- Evaluating `pmRowDot` on `propBlockRowSupport M i` yields `(M *ᵥ w) i`. -/
theorem pmRowDot_propBlockRowSupport_eq_mulVec [Fintype LocIn] [NonAssocSemiring R]
    (M : Matrix LocOut LocIn R) (i : LocOut) (w : LocIn → R) :
    pmRowDot M i (propBlockRowSupport M i) w = (M *ᵥ w) i :=
  pmRowDot_eq_mulVec (Finset.Subset.refl _) w

end SparseSupport

section BlockDecomposition

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [NonAssocSemiring R]

/-- Top-block decomposition of `P *ᵥ (u, v)` (`eq:gf3`, `eq:gf4`). -/
theorem blockMat_mulVec_inl (P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)
    (u : ι₁ → R) (v : ι₂ → R) (i : ι₁) :
    (P *ᵥ Sum.elim u v) (Sum.inl i) = (P.toBlocks₁₁ *ᵥ u) i + (P.toBlocks₁₂ *ᵥ v) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]

/-- Bottom-block decomposition of `P *ᵥ (u, v)` (`eq:gf3`). -/
theorem blockMat_mulVec_inr (P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)
    (u : ι₁ → R) (v : ι₂ → R) (i : ι₂) :
    (P *ᵥ Sum.elim u v) (Sum.inr i) = (P.toBlocks₂₁ *ᵥ u) i + (P.toBlocks₂₂ *ᵥ v) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- Local PM dot-product formula for the top component of `P *ᵥ (u, v)` (`eq:gf8`, `alg:alg1`). -/
theorem blockMat_mulVec_inl_eq_pmRowDot {P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R} {i : ι₁}
    {S₁₁ : Finset ι₁} {S₁₂ : Finset ι₂}
    (h₁₁ : propBlockRowSupport P.toBlocks₁₁ i ⊆ S₁₁)
    (h₁₂ : propBlockRowSupport P.toBlocks₁₂ i ⊆ S₁₂) (u : ι₁ → R) (v : ι₂ → R) :
    (P *ᵥ Sum.elim u v) (Sum.inl i) =
      pmRowDot P.toBlocks₁₁ i S₁₁ u + pmRowDot P.toBlocks₁₂ i S₁₂ v := by
  rw [blockMat_mulVec_inl, pmRowDot_eq_mulVec h₁₁, pmRowDot_eq_mulVec h₁₂]

/-- Local PM dot-product formula for the bottom component of `P *ᵥ (u, v)`
(`eq:gf8`, `alg:alg1`). -/
theorem blockMat_mulVec_inr_eq_pmRowDot {P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R} {i : ι₂}
    {S₂₁ : Finset ι₁} {S₂₂ : Finset ι₂}
    (h₂₁ : propBlockRowSupport P.toBlocks₂₁ i ⊆ S₂₁)
    (h₂₂ : propBlockRowSupport P.toBlocks₂₂ i ⊆ S₂₂) (u : ι₁ → R) (v : ι₂ → R) :
    (P *ᵥ Sum.elim u v) (Sum.inr i) =
      pmRowDot P.toBlocks₂₁ i S₂₁ u + pmRowDot P.toBlocks₂₂ i S₂₂ v := by
  rw [blockMat_mulVec_inr, pmRowDot_eq_mulVec h₂₁, pmRowDot_eq_mulVec h₂₂]

/-- First-order superstep block decomposition (`eq:gf1`, `eq:gf4`): `u_{n+k}` splits into
`S_{11}(k) *ᵥ u_n + S_{12}(k) *ᵥ v_n`. -/
theorem firstOrderStepMatrix_pow_mulVec_inl {R' : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    [Semiring R'] (A : Matrix ι₁ ι₂ R') (B : Matrix ι₂ ι₁ R') (k : ℕ)
    (u : ι₁ → R') (v : ι₂ → R') (i : ι₁) :
    ((firstOrderStepMatrix A B ^ k) *ᵥ Sum.elim u v) (Sum.inl i) =
      ((firstOrderStepMatrix A B ^ k).toBlocks₁₁ *ᵥ u) i +
        ((firstOrderStepMatrix A B ^ k).toBlocks₁₂ *ᵥ v) i :=
  blockMat_mulVec_inl (firstOrderStepMatrix A B ^ k) u v i

/-- First-order superstep block decomposition (`eq:gf1`): `v_{n+k}` splits into
`S_{21}(k) *ᵥ u_n + S_{22}(k) *ᵥ v_n`. -/
theorem firstOrderStepMatrix_pow_mulVec_inr {R' : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    [Semiring R'] (A : Matrix ι₁ ι₂ R') (B : Matrix ι₂ ι₁ R') (k : ℕ)
    (u : ι₁ → R') (v : ι₂ → R') (i : ι₂) :
    ((firstOrderStepMatrix A B ^ k) *ᵥ Sum.elim u v) (Sum.inr i) =
      ((firstOrderStepMatrix A B ^ k).toBlocks₂₁ *ᵥ u) i +
        ((firstOrderStepMatrix A B ^ k).toBlocks₂₂ *ᵥ v) i :=
  blockMat_mulVec_inr (firstOrderStepMatrix A B ^ k) u v i

/-- Second-order superstep top-block decomposition (`eq:gf2`) expressing `v_{n+k-1}` in terms of
Chebyshev propagator blocks `-G_{k-2}` and `G_{k-1}`. -/
theorem secondOrderStepMatrix_pow_mulVec_inl {ι R' : Type*} [Fintype ι] [DecidableEq ι] [Ring R']
    (G : Matrix ι ι R') (k : ℕ) (v₀ v₁ : ι → R') (i : ι) :
    ((secondOrderStepMatrix G ^ k) *ᵥ Sum.elim v₀ v₁) (Sum.inl i) =
      ((-secondOrderPropOp G (k - 2)) *ᵥ v₀) i + (secondOrderPropOp G (k - 1) *ᵥ v₁) i := by
  rw [blockMat_mulVec_inl, secondOrderStepMatrix_pow, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂]

/-- Second-order superstep bottom-block decomposition (`eq:gf2`) expressing `v_{n+k}` in terms of
Chebyshev propagator blocks `-G_{k-1}` and `G_k`. -/
theorem secondOrderStepMatrix_pow_mulVec_inr {ι R' : Type*} [Fintype ι] [DecidableEq ι] [Ring R']
    (G : Matrix ι ι R') (k : ℕ) (v₀ v₁ : ι → R') (i : ι) :
    ((secondOrderStepMatrix G ^ k) *ᵥ Sum.elim v₀ v₁) (Sum.inr i) =
      ((-secondOrderPropOp G (k - 1)) *ᵥ v₀) i + (secondOrderPropOp G k *ᵥ v₁) i := by
  rw [blockMat_mulVec_inr, secondOrderStepMatrix_pow, Matrix.toBlocks_fromBlocks₂₁,
    Matrix.toBlocks_fromBlocks₂₂]

end BlockDecomposition

section ImpulseHuygensReciprocity

/-- Unit-impulse response (`eq:gf5`, `lines 716–717`): applying a propagator matrix `P` to a
point-source impulse `Pi.single j 1` at location `j` yields the `j`-th column of `P`. -/
theorem mulVec_single_one {LocOut LocIn R : Type*} [Fintype LocIn] [DecidableEq LocIn]
    [NonAssocSemiring R] (P : Matrix LocOut LocIn R) (j : LocIn) :
    P *ᵥ Pi.single j (1 : R) = fun i ↦ P i j := by
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Huygens superposition (`lines 1066–1068`): propagating any wavefield `w` equals summing the
point-source responses `P *ᵥ Pi.single j 1` weighted by the source amplitudes `w j`. -/
theorem huygens_superposition {LocOut LocIn R : Type*} [Fintype LocIn] [DecidableEq LocIn]
    [CommSemiring R] (P : Matrix LocOut LocIn R) (w : LocIn → R) :
    P *ᵥ w = ∑ j : LocIn, w j • (P *ᵥ Pi.single j (1 : R)) := by
  ext i
  simp_rw [mulVec_single_one]
  simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]

/-- Wavefront tangency / zero-lag gathering criterion (`lines 1071–1077`): if `w` vanishes on the
entire nonzero row support `propBlockRowSupport P i`, then `(P *ᵥ w) i = 0`. -/
theorem mulVec_apply_eq_zero_of_disjoint_support {LocOut LocIn R : Type*}
    [Fintype LocIn] [NonAssocSemiring R] {P : Matrix LocOut LocIn R} {i : LocOut} {w : LocIn → R}
    (hw : ∀ j ∈ propBlockRowSupport P i, w j = 0) :
    (P *ᵥ w) i = 0 := by
  rw [← pmRowDot_propBlockRowSupport_eq_mulVec, pmRowDot_def]
  exact Finset.sum_eq_zero fun j hj ↦ by simp [hw j hj]

/-- Wapenaar input-output reciprocity (`line 720`): the `(i, j)` entry of `Mᵀ ^ k` equals the
`(j, i)` entry of `M ^ k`, so column Green's functions of `Mᵀ` give row PMs of `M`. -/
theorem transpose_pow_apply {Loc R : Type*} [Fintype Loc] [DecidableEq Loc] [CommSemiring R]
    (M : Matrix Loc Loc R) (k : ℕ) (i j : Loc) :
    (Mᵀ ^ k) i j = (M ^ k) j i := by
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]

/-- Weighted reciprocity (`line 720`): if `W` is symmetric and `W * M` is symmetric, then
`W * M ^ k` is symmetric for every superstep size `k`. -/
theorem isSymm_mul_pow_of_isSymm {Loc R : Type*} [Fintype Loc] [DecidableEq Loc] [CommSemiring R]
    {W M : Matrix Loc Loc R} (hW : W.IsSymm) (hWM : (W * M).IsSymm) (k : ℕ) :
    (W * M ^ k).IsSymm := by
  have hstep : Mᵀ * W = W * M := by rw [← hWM, Matrix.transpose_mul, hW]
  induction k with
  | zero => simpa using hW
  | succ k ih =>
    rw [Matrix.IsSymm, pow_succ, ← Matrix.mul_assoc, Matrix.transpose_mul, ih,
      ← Matrix.mul_assoc, hstep, Matrix.mul_assoc, ← pow_succ', pow_succ, Matrix.mul_assoc]

end ImpulseHuygensReciprocity

/-! ### 2. Superstepping Algorithms (`alg:alg1`–`alg:alg3`) -/

section Algorithms

section AcousticAlg

variable {ι₁ ι₂ R : Type*}

/-- Single superstep update for the 2-variable acoustic system (`alg:alg1`, lines 783–788) using
location-dependent compact supports `suppUU, suppUV, suppVU, suppVV`. -/
def superstepAcousticStep [AddCommMonoid R] [Mul R]
    (P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)
    (suppUU : ι₁ → Finset ι₁) (suppUV : ι₁ → Finset ι₂)
    (suppVU : ι₂ → Finset ι₁) (suppVV : ι₂ → Finset ι₂)
    (u : ι₁ → R) (v : ι₂ → R) : (ι₁ → R) × (ι₂ → R) :=
  (fun i ↦ pmRowDot P.toBlocks₁₁ i (suppUU i) u + pmRowDot P.toBlocks₁₂ i (suppUV i) v,
   fun i ↦ pmRowDot P.toBlocks₂₁ i (suppVU i) u + pmRowDot P.toBlocks₂₂ i (suppVV i) v)

/-- Definitional expansion of `superstepAcousticStep`. -/
theorem superstepAcousticStep_def [AddCommMonoid R] [Mul R]
    (P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)
    (suppUU : ι₁ → Finset ι₁) (suppUV : ι₁ → Finset ι₂)
    (suppVU : ι₂ → Finset ι₁) (suppVV : ι₂ → Finset ι₂) (u : ι₁ → R) (v : ι₂ → R) :
    superstepAcousticStep P suppUU suppUV suppVU suppVV u v =
      (fun i ↦ pmRowDot P.toBlocks₁₁ i (suppUU i) u + pmRowDot P.toBlocks₁₂ i (suppUV i) v,
       fun i ↦ pmRowDot P.toBlocks₂₁ i (suppVU i) u + pmRowDot P.toBlocks₂₂ i (suppVV i) v) := by
  rfl

/-- Iterated `r`-superstep execution of Algorithm 1 (`alg:alg1`). -/
def superstepAcousticRun [AddCommMonoid R] [Mul R]
    (P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)
    (suppUU : ι₁ → Finset ι₁) (suppUV : ι₁ → Finset ι₂)
    (suppVU : ι₂ → Finset ι₁) (suppVV : ι₂ → Finset ι₂)
    (u₀ : ι₁ → R) (v₀ : ι₂ → R) : ℕ → (ι₁ → R) × (ι₂ → R)
  | 0 => (u₀, v₀)
  | r + 1 =>
    let cur := superstepAcousticRun P suppUU suppUV suppVU suppVV u₀ v₀ r
    superstepAcousticStep P suppUU suppUV suppVU suppVV cur.1 cur.2

@[simp]
theorem superstepAcousticRun_zero [AddCommMonoid R] [Mul R]
    (P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)
    (suppUU : ι₁ → Finset ι₁) (suppUV : ι₁ → Finset ι₂)
    (suppVU : ι₂ → Finset ι₁) (suppVV : ι₂ → Finset ι₂) (u₀ : ι₁ → R) (v₀ : ι₂ → R) :
    superstepAcousticRun P suppUU suppUV suppVU suppVV u₀ v₀ 0 = (u₀, v₀) := by rfl

@[simp]
theorem superstepAcousticRun_succ [AddCommMonoid R] [Mul R]
    (P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R)
    (suppUU : ι₁ → Finset ι₁) (suppUV : ι₁ → Finset ι₂)
    (suppVU : ι₂ → Finset ι₁) (suppVV : ι₂ → Finset ι₂) (u₀ : ι₁ → R) (v₀ : ι₂ → R) (r : ℕ) :
    superstepAcousticRun P suppUU suppUV suppVU suppVV u₀ v₀ (r + 1) =
      let cur := superstepAcousticRun P suppUU suppUV suppVU suppVV u₀ v₀ r
      superstepAcousticStep P suppUU suppUV suppVU suppVV cur.1 cur.2 := by rfl

/-- Single superstep of Algorithm 1 equals matrix-vector multiplication by `P` (`alg:alg1`). -/
theorem superstepAcousticStep_eq_mulVec [Fintype ι₁] [Fintype ι₂] [NonAssocSemiring R]
    {P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R}
    {suppUU : ι₁ → Finset ι₁} {suppUV : ι₁ → Finset ι₂}
    {suppVU : ι₂ → Finset ι₁} {suppVV : ι₂ → Finset ι₂}
    (hUU : ∀ i, propBlockRowSupport P.toBlocks₁₁ i ⊆ suppUU i)
    (hUV : ∀ i, propBlockRowSupport P.toBlocks₁₂ i ⊆ suppUV i)
    (hVU : ∀ i, propBlockRowSupport P.toBlocks₂₁ i ⊆ suppVU i)
    (hVV : ∀ i, propBlockRowSupport P.toBlocks₂₂ i ⊆ suppVV i) (u : ι₁ → R) (v : ι₂ → R) :
    let res := superstepAcousticStep P suppUU suppUV suppVU suppVV u v
    Sum.elim res.1 res.2 = P *ᵥ Sum.elim u v := by
  ext x
  cases x with
  | inl i => exact (blockMat_mulVec_inl_eq_pmRowDot (hUU i) (hUV i) u v).symm
  | inr i => exact (blockMat_mulVec_inr_eq_pmRowDot (hVU i) (hVV i) u v).symm

/-- `r` outer supersteps of Algorithm 1 equal applying `P ^ r` (`alg:alg1`). -/
theorem superstepAcousticRun_eq_pow_mulVec [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [Semiring R] {P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R}
    {suppUU : ι₁ → Finset ι₁} {suppUV : ι₁ → Finset ι₂}
    {suppVU : ι₂ → Finset ι₁} {suppVV : ι₂ → Finset ι₂}
    (hUU : ∀ i, propBlockRowSupport P.toBlocks₁₁ i ⊆ suppUU i)
    (hUV : ∀ i, propBlockRowSupport P.toBlocks₁₂ i ⊆ suppUV i)
    (hVU : ∀ i, propBlockRowSupport P.toBlocks₂₁ i ⊆ suppVU i)
    (hVV : ∀ i, propBlockRowSupport P.toBlocks₂₂ i ⊆ suppVV i)
    (u₀ : ι₁ → R) (v₀ : ι₂ → R) (r : ℕ) :
    let res := superstepAcousticRun P suppUU suppUV suppVU suppVV u₀ v₀ r
    Sum.elim res.1 res.2 = (P ^ r) *ᵥ Sum.elim u₀ v₀ := by
  dsimp only
  induction r with
  | zero => simp
  | succ r ih =>
    rw [superstepAcousticRun_succ, superstepAcousticStep_eq_mulVec hUU hUV hVU hVV, ih,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- Algorithm 1 with `P = firstOrderStepMatrix A B ^ k` advances `(u₀, v₀)` by `r * k` fine
symplectic-Euler steps (`eq:gf1`, `alg:alg1`). -/
theorem superstepAcousticRun_firstOrder_eq_symplecticEulerTraj
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [Ring R]
    (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) (k : ℕ)
    {suppUU : ι₁ → Finset ι₁} {suppUV : ι₁ → Finset ι₂}
    {suppVU : ι₂ → Finset ι₁} {suppVV : ι₂ → Finset ι₂}
    (hUU : ∀ i, propBlockRowSupport (firstOrderStepMatrix A B ^ k).toBlocks₁₁ i ⊆ suppUU i)
    (hUV : ∀ i, propBlockRowSupport (firstOrderStepMatrix A B ^ k).toBlocks₁₂ i ⊆ suppUV i)
    (hVU : ∀ i, propBlockRowSupport (firstOrderStepMatrix A B ^ k).toBlocks₂₁ i ⊆ suppVU i)
    (hVV : ∀ i, propBlockRowSupport (firstOrderStepMatrix A B ^ k).toBlocks₂₂ i ⊆ suppVV i)
    (u₀ : ι₁ → R) (v₀ : ι₂ → R) (r : ℕ) :
    let res := superstepAcousticRun (firstOrderStepMatrix A B ^ k)
      suppUU suppUV suppVU suppVV u₀ v₀ r
    Sum.elim res.1 res.2 =
      Sum.elim (symplecticEulerTraj A B u₀ v₀ (r * k)).1
        (symplecticEulerTraj A B u₀ v₀ (r * k)).2 := by
  dsimp only
  rw [superstepAcousticRun_eq_pow_mulVec hUU hUV hVU hVV, ← pow_mul, mul_comm k r]
  have htraj := isSymplecticEulerTraj_symplecticEulerTraj A B u₀ v₀
  simpa using firstOrderStepMatrix_pow_mulVec_eq_of_traj htraj 0 (r * k)

end AcousticAlg

section GeneralMultiSurveyAlg

variable {Comp : Type*} {Loc : Comp → Type*} {Survey R : Type*} [Fintype Comp]

/-- Single superstep update for general `N_c`-component heterogeneous wave systems (`alg:alg2`,
lines 840–849) on `Σ α : Comp, Loc α`. -/
def superstepGeneralStep [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β))
    (w : (Σ α : Comp, Loc α) → R) : (Σ α : Comp, Loc α) → R :=
  fun i ↦ ∑ β : Comp, ∑ y ∈ supp i β, P i ⟨β, y⟩ * w ⟨β, y⟩

/-- Definitional expansion of `superstepGeneralStep`. -/
theorem superstepGeneralStep_def [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β)) (w : (Σ α : Comp, Loc α) → R) :
    superstepGeneralStep P supp w =
      fun i ↦ ∑ β : Comp, ∑ y ∈ supp i β, P i ⟨β, y⟩ * w ⟨β, y⟩ := by rfl

/-- Iterated `r`-superstep execution of Algorithm 2 (`alg:alg2`). -/
def superstepGeneralRun [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β))
    (w₀ : (Σ α : Comp, Loc α) → R) : ℕ → (Σ α : Comp, Loc α) → R
  | 0 => w₀
  | r + 1 => superstepGeneralStep P supp (superstepGeneralRun P supp w₀ r)

@[simp]
theorem superstepGeneralRun_zero [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β)) (w₀ : (Σ α : Comp, Loc α) → R) :
    superstepGeneralRun P supp w₀ 0 = w₀ := by rfl

@[simp]
theorem superstepGeneralRun_succ [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β))
    (w₀ : (Σ α : Comp, Loc α) → R) (r : ℕ) :
    superstepGeneralRun P supp w₀ (r + 1) =
      superstepGeneralStep P supp (superstepGeneralRun P supp w₀ r) := by rfl

/-- Single superstep of Algorithm 2 equals `P *ᵥ w` (`alg:alg2`). -/
theorem superstepGeneralStep_eq_mulVec [∀ β, Fintype (Loc β)] [NonAssocSemiring R]
    {P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R}
    {supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β)}
    (hsupp : ∀ i β y, P i ⟨β, y⟩ ≠ 0 → y ∈ supp i β) (w : (Σ α : Comp, Loc α) → R) :
    superstepGeneralStep P supp w = P *ᵥ w := by
  ext i
  rw [superstepGeneralStep_def, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
  have hzero : P i ⟨β, y⟩ = 0 := by by_contra hne; exact hy (hsupp i β y hne)
  simp [hzero]

/-- `r` outer supersteps of Algorithm 2 equal `(P ^ r) *ᵥ w₀` (`alg:alg2`). -/
theorem superstepGeneralRun_eq_pow_mulVec
    [DecidableEq Comp] [∀ β, Fintype (Loc β)] [∀ β, DecidableEq (Loc β)] [Semiring R]
    {P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R}
    {supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β)}
    (hsupp : ∀ i β y, P i ⟨β, y⟩ ≠ 0 → y ∈ supp i β)
    (w₀ : (Σ α : Comp, Loc α) → R) (r : ℕ) :
    superstepGeneralRun P supp w₀ r = (P ^ r) *ᵥ w₀ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [superstepGeneralRun_succ, superstepGeneralStep_eq_mulVec hsupp, ih,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- Single multi-survey superstep update (`alg:alg3`, lines 864–875) advancing all surveys
`j : Survey` simultaneously with survey-independent propagator matrices (`line 881`). -/
def superstepMultiSurveyStep [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β))
    (W : Matrix (Σ α : Comp, Loc α) Survey R) : Matrix (Σ α : Comp, Loc α) Survey R :=
  fun i j ↦ ∑ β : Comp, ∑ y ∈ supp i β, P i ⟨β, y⟩ * W ⟨β, y⟩ j

/-- Definitional expansion of `superstepMultiSurveyStep`. -/
theorem superstepMultiSurveyStep_def [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β))
    (W : Matrix (Σ α : Comp, Loc α) Survey R) :
    superstepMultiSurveyStep P supp W =
      fun i j ↦ ∑ β : Comp, ∑ y ∈ supp i β, P i ⟨β, y⟩ * W ⟨β, y⟩ j := by rfl

/-- Iterated `r`-superstep execution of Algorithm 3 (`alg:alg3`). -/
def superstepMultiSurveyRun [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β))
    (W₀ : Matrix (Σ α : Comp, Loc α) Survey R) : ℕ → Matrix (Σ α : Comp, Loc α) Survey R
  | 0 => W₀
  | r + 1 => superstepMultiSurveyStep P supp (superstepMultiSurveyRun P supp W₀ r)

@[simp]
theorem superstepMultiSurveyRun_zero [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β))
    (W₀ : Matrix (Σ α : Comp, Loc α) Survey R) :
    superstepMultiSurveyRun P supp W₀ 0 = W₀ := by rfl

@[simp]
theorem superstepMultiSurveyRun_succ [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β))
    (W₀ : Matrix (Σ α : Comp, Loc α) Survey R) (r : ℕ) :
    superstepMultiSurveyRun P supp W₀ (r + 1) =
      superstepMultiSurveyStep P supp (superstepMultiSurveyRun P supp W₀ r) := by rfl

/-- Each survey column `j` in Algorithm 3 evolves identically to Algorithm 2 (`alg:alg3`). -/
theorem superstepMultiSurveyStep_col_eq [AddCommMonoid R] [Mul R]
    (P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R)
    (supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β))
    (W : Matrix (Σ α : Comp, Loc α) Survey R) (j : Survey) :
    (fun i ↦ superstepMultiSurveyStep P supp W i j) =
      superstepGeneralStep P supp (fun i ↦ W i j) := by rfl

/-- Single multi-survey superstep equals the matrix product `P * W` (`alg:alg3`). -/
theorem superstepMultiSurveyStep_eq_mul [∀ β, Fintype (Loc β)] [NonAssocSemiring R]
    {P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R}
    {supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β)}
    (hsupp : ∀ i β y, P i ⟨β, y⟩ ≠ 0 → y ∈ supp i β) (W : Matrix (Σ α : Comp, Loc α) Survey R) :
    superstepMultiSurveyStep P supp W = P * W := by
  ext i j
  change superstepGeneralStep P supp (fun idx ↦ W idx j) i = (P * W) i j
  rw [superstepGeneralStep_eq_mulVec hsupp]; rfl

/-- `r` outer supersteps of Algorithm 3 equal `(P ^ r) * W₀` (`alg:alg3`). -/
theorem superstepMultiSurveyRun_eq_pow_mul
    [DecidableEq Comp] [∀ β, Fintype (Loc β)] [∀ β, DecidableEq (Loc β)] [Semiring R]
    {P : Matrix (Σ α : Comp, Loc α) (Σ α : Comp, Loc α) R}
    {supp : (Σ α : Comp, Loc α) → (β : Comp) → Finset (Loc β)}
    (hsupp : ∀ i β y, P i ⟨β, y⟩ ≠ 0 → y ∈ supp i β)
    (W₀ : Matrix (Σ α : Comp, Loc α) Survey R) (r : ℕ) :
    superstepMultiSurveyRun P supp W₀ r = (P ^ r) * W₀ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [superstepMultiSurveyRun_succ, superstepMultiSurveyStep_eq_mul hsupp, ih,
      ← Matrix.mul_assoc, ← pow_succ']

end GeneralMultiSurveyAlg

end Algorithms

/-! ### 3. Causal $\ell^1$ Diamond Compact Support (`fig:num2`, `fig:num4`) -/

section CausalDiamond

/-- Graph / stencil causal cone bound: if a single step `M` only couples points at distance
`dist x y ≤ r`, then `k` steps only couple points at distance `dist x y ≤ k * r` (`fig:num4`). -/
theorem dist_pow_le_of_step_le {Loc R : Type*} [Fintype Loc] [DecidableEq Loc] [Semiring R]
    (dist : Loc → Loc → ℕ) (hrefl : ∀ x : Loc, dist x x = 0)
    (htri : ∀ x y z : Loc, dist x z ≤ dist x y + dist y z) {M : Matrix Loc Loc R} {r : ℕ}
    (hstep : ∀ x y : Loc, M x y ≠ 0 → dist x y ≤ r) (k : ℕ) {x y : Loc} (hne : (M ^ k) x y ≠ 0) :
    dist x y ≤ k * r := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hne
    have hxy : x = y := by by_contra h; exact hne (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
    subst hxy; simp [hrefl]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    calc
      dist x y ≤ dist x z + dist z y := htri x z y
      _ ≤ k * r + r := Nat.add_le_add (ih (left_ne_zero_of_mul hz))
          (hstep z y (right_ne_zero_of_mul hz))
      _ = (k + 1) * r := by ring

/-- Manhattan ($\ell^1$) lattice distance on a `d`-dimensional Cartesian grid `Fin d → ℤ`. -/
def gridL1Dist {d : ℕ} (x y : Fin d → ℤ) : ℕ := ∑ a : Fin d, (x a - y a).natAbs

/-- Definitional expansion of `gridL1Dist`. -/
theorem gridL1Dist_def {d : ℕ} (x y : Fin d → ℤ) :
    gridL1Dist x y = ∑ a : Fin d, (x a - y a).natAbs := by rfl

@[simp]
theorem gridL1Dist_self {d : ℕ} (x : Fin d → ℤ) : gridL1Dist x x = 0 := by simp [gridL1Dist_def]

theorem gridL1Dist_triangle {d : ℕ} (x y z : Fin d → ℤ) :
    gridL1Dist x z ≤ gridL1Dist x y + gridL1Dist y z := by
  simp only [gridL1Dist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [show x a - z a = (x a - y a) + (y a - z a) by ring]
  exact Int.natAbs_add_le (x a - y a) (y a - z a)

/-- Causal $\ell^1$ diamond `{y ∈ S | gridL1Dist x y ≤ Rmax}` around location `x` (`fig:num4`a). -/
def causalDiamond {d : ℕ} (S : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (Rmax : ℕ) :
    Finset (Fin d → ℤ) := S.filter fun y ↦ gridL1Dist x y ≤ Rmax

/-- Definitional expansion of `causalDiamond`. -/
theorem causalDiamond_def {d : ℕ} (S : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (Rmax : ℕ) :
    causalDiamond S x Rmax = S.filter fun y ↦ gridL1Dist x y ≤ Rmax := by rfl

@[simp]
theorem mem_causalDiamond {d : ℕ} {S : Finset (Fin d → ℤ)} {x y : Fin d → ℤ} {Rmax : ℕ} :
    y ∈ causalDiamond S x Rmax ↔ y ∈ S ∧ gridL1Dist x y ≤ Rmax := by simp [causalDiamond_def]

/-- Cartesian lattice finite-speed propagation bound (`fig:num2`, `fig:num4`a): if `M` has
$\ell^1$ stencil radius `r`, then `(M ^ k) x y ≠ 0` implies `gridL1Dist x y ≤ k * r`. -/
theorem gridL1Dist_pow_le_of_step_le {d : ℕ} {R : Type*} [Semiring R]
    (S : Finset (Fin d → ℤ)) {M : Matrix S S R} {r : ℕ}
    (hstep : ∀ x y : S, M x y ≠ 0 → gridL1Dist x.1 y.1 ≤ r) (k : ℕ) {x y : S}
    (hne : (M ^ k) x y ≠ 0) : gridL1Dist x.1 y.1 ≤ k * r :=
  dist_pow_le_of_step_le (fun u v : S ↦ gridL1Dist u.1 v.1)
    (fun u ↦ gridL1Dist_self u.1) (fun u v w ↦ gridL1Dist_triangle u.1 v.1 w.1) hstep k hne

/-- Compact support containment inside the $\ell^1$ causal diamond (`fig:num4`a). -/
theorem propBlockRowSupport_pow_subset_causalDiamond {d : ℕ} {R : Type*} [Semiring R]
    (S : Finset (Fin d → ℤ)) {M : Matrix S S R} {r : ℕ}
    (hstep : ∀ x y : S, M x y ≠ 0 → gridL1Dist x.1 y.1 ≤ r) (k : ℕ) (x : S) :
    propBlockRowSupport (M ^ k) x ⊆ Finset.univ.filter fun y : S ↦ gridL1Dist x.1 y.1 ≤ k * r := by
  intro y hy
  simp [gridL1Dist_pow_le_of_step_le S hstep k (mem_propBlockRowSupport.mp hy)]

/-- Trimming a `k`-step propagator row sum to the causal $\ell^1$ diamond of radius `k * r`
preserves the matrix-vector product `((M ^ k) *ᵥ w) x` identically (`lines 914–921`). -/
theorem pmRowDot_causalDiamond_eq_mulVec {d : ℕ} {R : Type*} [Semiring R]
    (S : Finset (Fin d → ℤ)) {M : Matrix S S R} {r : ℕ}
    (hstep : ∀ x y : S, M x y ≠ 0 → gridL1Dist x.1 y.1 ≤ r) (k : ℕ) (x : S) (w : S → R) :
    pmRowDot (M ^ k) x (Finset.univ.filter fun y : S ↦ gridL1Dist x.1 y.1 ≤ k * r) w =
      ((M ^ k) *ᵥ w) x :=
  pmRowDot_eq_mulVec (propBlockRowSupport_pow_subset_causalDiamond S hstep k x) w

end CausalDiamond

/-! ### 4. Virtual-Boundary PM Truncation and Sommerfeld Non-Reentry (`fig:num5a`) -/

section VirtualBoundaryTruncation

variable {Loc R : Type*}

/-- Truncate a propagator matrix `P` to a subdomain `Ω : Set Loc` by zeroing entries outside
`Ω × Ω` (`fig:num5a` (b), `lines 1079–1082`). -/
noncomputable def truncatePMToDomain [Zero R] (Ω : Set Loc) (P : Matrix Loc Loc R) :
    Matrix Loc Loc R := fun i j ↦ @ite _ (i ∈ Ω ∧ j ∈ Ω) (Classical.dec _) (P i j) 0

/-- Definitional expansion of `truncatePMToDomain`. -/
theorem truncatePMToDomain_def [Zero R] (Ω : Set Loc) (P : Matrix Loc Loc R) :
    truncatePMToDomain Ω P =
      fun i j ↦ @ite _ (i ∈ Ω ∧ j ∈ Ω) (Classical.dec _) (P i j) 0 := by rfl

@[simp]
theorem truncatePMToDomain_apply_of_mem [Zero R] (Ω : Set Loc) (P : Matrix Loc Loc R)
    {i j : Loc} (hi : i ∈ Ω) (hj : j ∈ Ω) :
    truncatePMToDomain Ω P i j = P i j := by simp [truncatePMToDomain_def, hi, hj]

theorem truncatePMToDomain_apply_of_not_mem [Zero R] (Ω : Set Loc) (P : Matrix Loc Loc R)
    {i j : Loc} (h : ¬(i ∈ Ω ∧ j ∈ Ω)) :
    truncatePMToDomain Ω P i j = 0 := by simp [truncatePMToDomain_def, h]

/-- Single-superstep virtual-boundary equivalence (`lines 1081–1082`): when `w` vanishes outside
`Ω`, `truncatePMToDomain Ω P *ᵥ w` equals `Ω.indicator (P *ᵥ w)`. -/
theorem truncatePMToDomain_mulVec_eq_indicator [Fintype Loc] [NonAssocSemiring R]
    (Ω : Set Loc) (P : Matrix Loc Loc R) {w : Loc → R} (hw : ∀ j ∉ Ω, w j = 0) :
    truncatePMToDomain Ω P *ᵥ w = Ω.indicator (P *ᵥ w) := by
  ext i
  by_cases hi : i ∈ Ω
  · rw [Set.indicator_of_mem hi, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ Ω
    · rw [truncatePMToDomain_apply_of_mem Ω P hi hj]
    · rw [truncatePMToDomain_apply_of_not_mem Ω P (fun h ↦ hj h.2), hw j hj, zero_mul, mul_zero]
  · rw [Set.indicator_of_notMem hi, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [truncatePMToDomain_apply_of_not_mem Ω P (fun h ↦ hi h.1), zero_mul]

/-- Any positive power of `truncatePMToDomain Ω M` vanishes whenever an endpoint lies outside
`Ω`. -/
theorem truncatePMToDomain_pow_eq_zero_of_not_mem [Fintype Loc] [DecidableEq Loc] [Semiring R]
    (Ω : Set Loc) (M : Matrix Loc Loc R) :
    ∀ (k : ℕ) {i j : Loc}, ¬(i ∈ Ω ∧ j ∈ Ω) → (truncatePMToDomain Ω M ^ (k + 1)) i j = 0
  | 0, i, j, h => by rw [zero_add, pow_one]; exact truncatePMToDomain_apply_of_not_mem Ω M h
  | k + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hi : i ∈ Ω
    · have hj : j ∉ Ω := fun hj ↦ h ⟨hi, hj⟩
      rw [truncatePMToDomain_apply_of_not_mem Ω M (fun h' ↦ hj h'.2), mul_zero]
    · rw [truncatePMToDomain_pow_eq_zero_of_not_mem Ω M k (fun h' ↦ hi h'.1), zero_mul]

/-- Sommerfeld non-reentry (no external back-scattering) condition on `Ω` up to `k` steps
(`lines 1083–1088`). -/
def IsSommerfeldNonReentry [Fintype Loc] [DecidableEq Loc] [Semiring R]
    (M : Matrix Loc Loc R) (Ω : Set Loc) (k : ℕ) : Prop :=
  ∀ (p q : ℕ), p + q + 2 ≤ k → ∀ (a z b : Loc),
    a ∈ Ω → z ∉ Ω → b ∈ Ω → (M ^ (p + 1)) a z * (M ^ (q + 1)) z b = 0

/-- Definitional expansion of `IsSommerfeldNonReentry`. -/
theorem isSommerfeldNonReentry_def [Fintype Loc] [DecidableEq Loc] [Semiring R]
    (M : Matrix Loc Loc R) (Ω : Set Loc) (k : ℕ) :
    IsSommerfeldNonReentry M Ω k =
      (∀ (p q : ℕ), p + q + 2 ≤ k → ∀ (a z b : Loc),
        a ∈ Ω → z ∉ Ω → b ∈ Ω → (M ^ (p + 1)) a z * (M ^ (q + 1)) z b = 0) := by rfl

/-- Multi-step unbounded-medium equivalence inside `Ω` (`fig:num5a` (b), `lines 1083–1086`):
under `IsSommerfeldNonReentry M Ω k`, `(truncatePMToDomain Ω M) ^ k` coincides entrywise on
`Ω × Ω` with `M ^ k`. -/
theorem truncatePMToDomain_pow_eq_of_sommerfeld [Fintype Loc] [DecidableEq Loc] [Semiring R]
    {M : Matrix Loc Loc R} {Ω : Set Loc} :
    ∀ {k : ℕ}, IsSommerfeldNonReentry M Ω k →
      ∀ {i j : Loc}, i ∈ Ω → j ∈ Ω → (truncatePMToDomain Ω M ^ k) i j = (M ^ k) i j
  | 0, _, i, j, _, _ => by simp
  | 1, _, i, j, hi, hj => by rw [pow_one, pow_one]; exact truncatePMToDomain_apply_of_mem Ω M hi hj
  | m + 2, hS, i, j, hi, hj => by
    have hS' : IsSommerfeldNonReentry M Ω (m + 1) :=
      fun p q hpq a z b ha hz hb ↦ hS p q (by omega) a z b ha hz hb
    rw [pow_succ (truncatePMToDomain Ω M) (m + 1), pow_succ M (m + 1),
      Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : z ∈ Ω
    · rw [truncatePMToDomain_pow_eq_of_sommerfeld hS' hi hz,
        truncatePMToDomain_apply_of_mem Ω M hz hj]
    · rw [truncatePMToDomain_apply_of_not_mem Ω M (fun h ↦ hz h.1), mul_zero]
      simpa [pow_one] using (hS m 0 (by omega) i z j hi hz hj).symm

/-- Multi-step wavefield equivalence inside `Ω` under Sommerfeld non-reentry (`lines 1083–1086`). -/
theorem truncatePMToDomain_pow_mulVec_eq_indicator [Fintype Loc] [DecidableEq Loc] [Semiring R]
    {M : Matrix Loc Loc R} {Ω : Set Loc} {k : ℕ}
    (hk : 1 ≤ k) (hS : IsSommerfeldNonReentry M Ω k) {w : Loc → R} (hw : ∀ j ∉ Ω, w j = 0) :
    (truncatePMToDomain Ω M ^ k) *ᵥ w = Ω.indicator ((M ^ k) *ᵥ w) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  ext i
  by_cases hi : i ∈ Ω
  · rw [Set.indicator_of_mem hi, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ Ω
    · rw [truncatePMToDomain_pow_eq_of_sommerfeld hS hi hj]
    · rw [truncatePMToDomain_pow_eq_zero_of_not_mem Ω M m (fun h ↦ hj h.2), hw j hj,
        zero_mul, mul_zero]
  · rw [Set.indicator_of_notMem hi, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [truncatePMToDomain_pow_eq_zero_of_not_mem Ω M m (fun h ↦ hi h.1), zero_mul]

/-- Exact 2-step boundary-reflection discrepancy inside `Ω` (`fig:num5a` (c), `lines 937–939`,
`1087–1088`): `(M ^ 2 - (truncatePMToDomain Ω M) ^ 2) i j` sums exterior back-scattering paths
`i → z → j` through `z ∉ Ω`. -/
theorem pow_two_sub_truncatePMToDomain_pow_two [Fintype Loc] [DecidableEq Loc] [Ring R]
    (Ω : Set Loc) (M : Matrix Loc Loc R) {i j : Loc} (hi : i ∈ Ω) (hj : j ∈ Ω) :
    (M ^ 2) i j - (truncatePMToDomain Ω M ^ 2) i j =
      ∑ z : Loc, @ite _ (z ∈ Ω) (Classical.dec _) 0 (M i z * M z j) := by
  rw [sq, sq, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : z ∈ Ω
  · rw [truncatePMToDomain_apply_of_mem Ω M hi hz, truncatePMToDomain_apply_of_mem Ω M hz hj,
      sub_self]
    simp [hz]
  · rw [truncatePMToDomain_apply_of_not_mem Ω M (fun h ↦ hz h.2), zero_mul, sub_zero]
    simp [hz]

end VirtualBoundaryTruncation

end Papers.arxiv_2406_05154
