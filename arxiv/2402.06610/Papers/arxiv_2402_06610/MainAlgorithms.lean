module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06610.Defs
public import Papers.arxiv_2402_06610.GenericCurves
public import Papers.arxiv_2402_06610.EquivariantSection
public import Papers.arxiv_2402_06610.SylvesterBezout
public import Papers.arxiv_2402_06610.MuBasis
public import Papers.arxiv_2402_06610.MatrixCompletion

/-!
# Explicit Equi-Affine Minimal-Degree Moving Frame Algorithms

Formalization of the six explicit algorithms of Section 5 (`sect-mdeamf`) of Hong and Kogan
(`arXiv:2402.06610v2`), together with their soundness, equivariance, minimal-degree, and
unbundled existence theorems, under standard Lean axioms only.

## Main declarations

- `algMMC_raw`, `algMMC`, `algMMC_isMinDegMatrixCompletion`,
  `algMMC_isMinDegMatrixCompletionMap`: explicit minimal-degree matrix-completion algorithm
  `MMC` (`alg-mmc`) via Sylvester minimal-degree Bézout vectors, `μ`-bases, and determinant
  normalization.
- `algES1`, `algES2`, `algES`, `algES_eq_sectionProd`, `algES_isEquivSection`: explicit
  equivariant section algorithms `ES1`, `ES2`, and `ES`.
- `algEMCM`, `algEMCM_eq_equivariantize`, `algEMCM_spec`: explicit equivariant minimal-degree
  matrix-completion algorithm `EMCM`.
- `algEAMFM`, `algEAMFM_spec`: explicit equi-affine minimal-degree moving frame algorithm `EAMFM`.
- `exists_equivariantMinDegMatrixCompletionMap`, `exists_equiAffineMinDegMovingFrameMap`:
  unbundled existence corollaries for equivariant minimal-degree matrix-completion maps and
  equi-affine minimal-degree moving frame maps.

## Source correspondence

Corresponds to `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`), Section 5 (`\label{sect-mdeamf}`):
Algorithms `EAMFM`, `EMCM`, `ES`, `ES1`, `ES2`, and `MMC` (`\label{alg-mmc}`).

-/

public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section AlgorithmMMC

variable {K : Type*} [Field K]

/-- Unnormalized matrix `M' = [v, u_0, …, u_{n-2}]` constructed in steps 1–3 of `MMC` (`alg-mmc`),
from a Sylvester minimal-degree Bézout vector `b` of `v` and a Sylvester `μ`-basis `u` of `b`. -/
def algMMC_raw {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    Matrix (Fin n) (Fin n) K[X] :=
  let b := minBezoutVec v.1 (vecDeg v.1)
  let u := sylvesterMuBasis b (vecDeg b)
  adjoinCol v.1 u

theorem algMMC_raw_def {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    algMMC_raw v =
      adjoinCol v.1
        (sylvesterMuBasis (minBezoutVec v.1 (vecDeg v.1))
          (vecDeg (minBezoutVec v.1 (vecDeg v.1)))) := by
  unfold algMMC_raw
  rfl

/-- Explicit minimal-degree matrix-completion algorithm `MMC` (`alg-mmc`), normalizing the last
column of `algMMC_raw v` by the nonzero constant determinant `(algMMC_raw v).det.coeff 0`. -/
def algMMC {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    Matrix (Fin n) (Fin n) K[X] :=
  scaleLastCol (algMMC_raw v) ((algMMC_raw v).det.coeff 0)⁻¹

theorem algMMC_def {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    algMMC v = scaleLastCol (algMMC_raw v) ((algMMC_raw v).det.coeff 0)⁻¹ := by
  unfold algMMC
  rfl

/-- The unnormalized matrix `algMMC_raw v` has nonzero constant determinant. -/
theorem algMMC_raw_det_eq_C {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    ∃ lam : K, lam ≠ 0 ∧ (algMMC_raw v).det = C lam := by
  have hgcd : vecGcd v.1 = 1 := ((isRegularPolyVec_def v.1).mp v.2).1
  have hn : 1 < n := one_lt_of_regular v
  let b := minBezoutVec v.1 (vecDeg v.1)
  have hb_bez : IsBezoutVector v.1 b := (thm_bez (n := n) (v := v.1) rfl hgcd).2.1.isBezoutVector
  have hgcd_b : vecGcd b = 1 := vecGcd_eq_one_of_isBezoutVector hgcd hb_bez
  have hu : IsMuBasis b (sylvesterMuBasis b (vecDeg b)) :=
    (thm_mu (n := n) (v := b) hn rfl hgcd_b).1
  rw [algMMC_raw_def]
  exact (rem_norm hgcd hb_bez hu).1

/-- Soundness and minimal-degree optimality of `algMMC v` (`alg-mmc`). -/
theorem algMMC_isMinDegMatrixCompletion {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    IsMinDegMatrixCompletion v.1 (algMMC v) := by
  have hgcd : vecGcd v.1 = 1 := ((isRegularPolyVec_def v.1).mp v.2).1
  have hn : 1 < n := one_lt_of_regular v
  let b := minBezoutVec v.1 (vecDeg v.1)
  have hbez := thm_bez (n := n) (v := v.1) rfl hgcd
  have hb_bez : IsBezoutVector v.1 b := hbez.2.1.isBezoutVector
  have hb_min : IsMinDegBezoutVector v.1 b := hbez.2.2
  have hgcd_b : vecGcd b = 1 := vecGcd_eq_one_of_isBezoutVector hgcd hb_bez
  have hu : IsMuBasis b (sylvesterMuBasis b (vecDeg b)) :=
    (thm_mu (n := n) (v := b) hn rfl hgcd_b).1
  rw [algMMC_def, algMMC_raw_def]
  exact (rem_norm hgcd hb_bez hu).2.2.2.2 hb_min

/-- `algMMC` is a matrix completion of `v.1`. -/
theorem algMMC_isMatrixCompletion {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    IsMatrixCompletion v.1 (algMMC v) :=
  ((isMinDegMatrixCompletion_def v.1 (algMMC v)).mp (algMMC_isMinDegMatrixCompletion v)).1

/-- Exact matrix degree of `algMMC v`: `matDeg (algMMC v) = vecDeg v.1 + minBezoutDeg v.1`. -/
theorem algMMC_matDeg {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    matDeg (algMMC v) = vecDeg v.1 + minBezoutDeg v.1 :=
  (cor_mmc (algMMC_isMatrixCompletion v)).mp (algMMC_isMinDegMatrixCompletion v)

/-- `algMMC` defines a minimal-degree matrix-completion map on `RegularPolyVec K n`. -/
theorem algMMC_isMinDegMatrixCompletionMap {n : ℕ} [NeZero n] :
    IsMinDegMatrixCompletionMap (algMMC (K := K) (n := n)) := by
  rw [isMinDegMatrixCompletionMap_def]
  exact algMMC_isMinDegMatrixCompletion

/-- `algMMC` defines a matrix-completion map on `RegularPolyVec K n`. -/
theorem algMMC_isMatrixCompletionMap {n : ℕ} [NeZero n] :
    IsMatrixCompletionMap (algMMC (K := K) (n := n)) := by
  rw [isMatrixCompletionMap_def]
  exact algMMC_isMatrixCompletion

end AlgorithmMMC

section AlgorithmsES

variable {K : Type*} [Field K]

/-- Explicit `SL_n(K)` equivariant section algorithm `ES1`. -/
def algES1 {n : ℕ} (v : RegularPolyVec K n) : Matrix.SpecialLinearGroup (Fin n) K :=
  sectionSL v

theorem algES1_def {n : ℕ} (v : RegularPolyVec K n) :
    algES1 v = sectionSL v := by
  unfold algES1
  rfl

/-- `algES1` is an `SL_n(K)`-equivariant section. -/
theorem algES1_isEquivSection {n : ℕ} :
    IsEquivSection slActReg (algES1 (K := K) (n := n)) := by
  have h : (algES1 (K := K) (n := n)) = sectionSL := funext algES1_def
  rw [h]
  exact sectionSL_isEquivSection

/-- Explicit parameter-shift equivariant section algorithm `ES2`. -/
def algES2 {n : ℕ} (v : RegularPolyVec K n) : Multiplicative K :=
  sectionShift v

theorem algES2_def {n : ℕ} (v : RegularPolyVec K n) :
    algES2 v = sectionShift v := by
  unfold algES2
  rfl

/-- `algES2` is a `K`-equivariant section. -/
theorem algES2_isEquivSection {n : ℕ} [CharZero K] :
    IsEquivSection shiftActReg (algES2 (K := K) (n := n)) := by
  have h : (algES2 (K := K) (n := n)) = sectionShift := funext algES2_def
  rw [h]
  exact sectionShift_isEquivSection

/-- `algES2` is `SL_n(K)`-invariant. -/
theorem algES2_isInvariant_slActReg {n : ℕ} :
    IsInvariant slActReg (algES2 (K := K) (n := n)) := by
  have h : (algES2 (K := K) (n := n)) = sectionShift := funext algES2_def
  rw [h]
  exact sectionShift_isInvariant_slActReg

/-- Explicit `SL_n(K) × K` equivariant section algorithm `ES`:
first compute `s ← ES2(v)`, then `L ← ES1(s⁻¹ · v)`, returning `(L, s)`. -/
def algES {n : ℕ} (v : RegularPolyVec K n) :
    Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K :=
  (algES1 (shiftActReg (algES2 v)⁻¹ v), algES2 v)

theorem algES_def {n : ℕ} (v : RegularPolyVec K n) :
    algES v = (algES1 (shiftActReg (algES2 v)⁻¹ v), algES2 v) := by
  unfold algES
  rfl

/-- `algES` coincides with `sectionProd`. -/
theorem algES_eq_sectionProd {n : ℕ} (v : RegularPolyVec K n) :
    algES v = sectionProd v := by
  rw [algES_def, algES1_def, algES2_def, sectionProd_def, canonMap_apply]

/-- `algES` is an `SL_n(K) × K`-equivariant section on `RegularPolyVec K n`. -/
theorem algES_isEquivSection {n : ℕ} [CharZero K] :
    IsEquivSection lsActReg (algES (K := K) (n := n)) := by
  have h : (algES (K := K) (n := n)) = sectionProd := funext algES_eq_sectionProd
  rw [h]
  exact sectionProd_isEquivSection

/-- The canonical map associated to `algES` is `SL_n(K) × K`-invariant. -/
theorem canonMap_algES_invariant {n : ℕ} [CharZero K] :
    IsInvariant lsActReg (canonMap lsActReg (algES (K := K) (n := n))) :=
  canonMap_invariant isGroupAction_lsActReg algES_isEquivSection

end AlgorithmsES

section AlgorithmEMCM

variable {K : Type*} [Field K]

/-- Explicit equivariant minimal-degree matrix-completion algorithm `EMCM`:
compute `g ← ES(v)`, form `M̄ ← MMC(g⁻¹ · v)`, and return `g · M̄`. -/
def algEMCM {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    Matrix (Fin n) (Fin n) K[X] :=
  let g := algES v
  lsActMat g (algMMC (lsActReg g⁻¹ v))

theorem algEMCM_def {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    algEMCM v = let g := algES v; lsActMat g (algMMC (lsActReg g⁻¹ v)) := by
  unfold algEMCM
  rfl

/-- `algEMCM` is the equivariantization of `algMMC` along `sectionProd`. -/
theorem algEMCM_eq_equivariantize {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    algEMCM v = equivariantize lsActReg lsActMat sectionProd algMMC v := by
  rw [algEMCM_def, equivariantize_apply, canonMap_apply, algES_eq_sectionProd]

/-- `algEMCM` is an `SL_n(K) × K`-equivariant minimal-degree matrix-completion map. -/
theorem algEMCM_spec {n : ℕ} [NeZero n] [CharZero K] :
    IsEquivariantMatrixCompletionMap (algEMCM (K := K) (n := n)) ∧
    IsMinDegMatrixCompletionMap (algEMCM (K := K) (n := n)) := by
  have h : (algEMCM (K := K) (n := n)) =
      equivariantize lsActReg lsActMat sectionProd (algMMC (K := K) (n := n)) :=
    funext algEMCM_eq_equivariantize
  rw [h]
  exact thm_min_deg_inv (algMMC (K := K) (n := n)) algMMC_isMinDegMatrixCompletionMap
    sectionProd sectionProd_isEquivSection

/-- `algEMCM v` is a matrix completion of `v.1`. -/
theorem algEMCM_isMatrixCompletion {n : ℕ} [NeZero n] [CharZero K] (v : RegularPolyVec K n) :
    IsMatrixCompletion v.1 (algEMCM v) :=
  ((isMatrixCompletionMap_def _).mp
    ((isEquivariantMatrixCompletionMap_def _).mp (algEMCM_spec (K := K) (n := n)).1).1) v

/-- `algEMCM` is `SL_n(K) × K`-equivariant. -/
theorem algEMCM_isEquivariant {n : ℕ} [NeZero n] [CharZero K] :
    IsEquivariant lsActReg lsActMat (algEMCM (K := K) (n := n)) :=
  ((isEquivariantMatrixCompletionMap_def _).mp (algEMCM_spec (K := K) (n := n)).1).2

/-- `algEMCM v` has the same matrix degree as `algMMC v` (`eq-deg-mc`). -/
theorem algEMCM_matDeg_eq_algMMC {n : ℕ} [NeZero n] [CharZero K] (v : RegularPolyVec K n) :
    matDeg (algEMCM v) = matDeg (algMMC v) := by
  have hmin := (isMinDegMatrixCompletionMap_def _).mp (algEMCM_spec (K := K) (n := n)).2 v
  rw [(cor_mmc (algEMCM_isMatrixCompletion v)).mp hmin, algMMC_matDeg]

end AlgorithmEMCM

section AlgorithmEAMFM

variable {K : Type*} [Field K]

/-- Explicit equi-affine minimal-degree moving frame algorithm `EAMFM`:
differentiate `v ← c'` and return `EMCM(v)`. -/
def algEAMFM {n : ℕ} [NeZero n] [CharZero K] (c : GenericCurve K n) :
    Matrix (Fin n) (Fin n) K[X] :=
  algEMCM (curveDeriv c)

theorem algEAMFM_def {n : ℕ} [NeZero n] [CharZero K] (c : GenericCurve K n) :
    algEAMFM c = algEMCM (curveDeriv c) := by
  unfold algEAMFM
  rfl

/-- `algEAMFM` is an equi-affine minimal-degree moving frame map on `GenericCurve K n`. -/
theorem algEAMFM_spec {n : ℕ} [NeZero n] [CharZero K] :
    IsEquiAffineMovingFrameMap (algEAMFM (K := K) (n := n)) ∧
    IsMinDegMovingFrameMap (algEAMFM (K := K) (n := n)) := by
  have h : (algEAMFM (K := K) (n := n)) = fun c : GenericCurve K n ↦
      equivariantize lsActReg lsActMat sectionProd (algMMC (K := K) (n := n))
        (curveDeriv c) := by
    funext c
    rw [algEAMFM_def, algEMCM_eq_equivariantize]
  rw [h]
  exact thm_mdeamf (algMMC (K := K) (n := n)) algMMC_isMinDegMatrixCompletionMap
    sectionProd sectionProd_isEquivSection

/-- `algEAMFM c` is a moving frame of `c.1`. -/
theorem algEAMFM_isMovingFrame {n : ℕ} [NeZero n] [CharZero K] (c : GenericCurve K n) :
    IsMovingFrame c.1 (algEAMFM c) :=
  ((isMovingFrameMap_def _).mp
    ((isEquiAffineMovingFrameMap_def _).mp (algEAMFM_spec (K := K) (n := n)).1).1) c

/-- `algEAMFM c` is a minimal-degree moving frame of `c.1`. -/
theorem algEAMFM_isMinDegMovingFrame {n : ℕ} [NeZero n] [CharZero K] (c : GenericCurve K n) :
    IsMinDegMovingFrame c.1 (algEAMFM c) :=
  (isMinDegMovingFrameMap_def _).mp (algEAMFM_spec (K := K) (n := n)).2 c

/-- Equivariance of `algEAMFM` under the special affine group `SA_n(K)`. -/
theorem algEAMFM_sa_equivariant {n : ℕ} [NeZero n] [CharZero K]
    (c : GenericCurve K n) (L : Matrix.SpecialLinearGroup (Fin n) K)
    (a : Multiplicative (Fin n → K)) :
    algEAMFM (allActCurve (⟨a, L⟩, 1) c) = slActMat L (algEAMFM c) :=
  ((isEquiAffineMovingFrameMap_def _).mp (algEAMFM_spec (K := K) (n := n)).1).2.1 c L a

/-- Equivariance of `algEAMFM` under parameter shifts `K`. -/
theorem algEAMFM_shift_equivariant {n : ℕ} [NeZero n] [CharZero K]
    (c : GenericCurve K n) (s : Multiplicative K) :
    algEAMFM (allActCurve (1, s) c) = shiftActMat s (algEAMFM c) :=
  ((isEquiAffineMovingFrameMap_def _).mp (algEAMFM_spec (K := K) (n := n)).1).2.2 c s

/-- Exact degree of the moving frame produced by `algEAMFM c`. -/
theorem algEAMFM_matDeg {n : ℕ} [NeZero n] [CharZero K] (c : GenericCurve K n) :
    matDeg (algEAMFM c) = vecDeg (vecDeriv c.1) + minBezoutDeg (vecDeriv c.1) := by
  rw [algEAMFM_def]
  have hmin := (isMinDegMatrixCompletionMap_def _).mp (algEMCM_spec (K := K) (n := n)).2
    (curveDeriv c)
  rw [(cor_mmc (algEMCM_isMatrixCompletion (curveDeriv c))).mp hmin, curveDeriv_coe]

/-- Unbundled existence of an equivariant minimal-degree matrix-completion map. -/
theorem exists_equivariantMinDegMatrixCompletionMap {n : ℕ} [NeZero n] [CharZero K] :
    ∃ M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X],
      IsEquivariantMatrixCompletionMap M ∧ IsMinDegMatrixCompletionMap M :=
  ⟨algEMCM, algEMCM_spec⟩

/-- Unbundled existence of an equi-affine minimal-degree moving frame map. -/
theorem exists_equiAffineMinDegMovingFrameMap {n : ℕ} [NeZero n] [CharZero K] :
    ∃ F : GenericCurve K n → Matrix (Fin n) (Fin n) K[X],
      IsEquiAffineMovingFrameMap F ∧ IsMinDegMovingFrameMap F :=
  ⟨algEAMFM, algEAMFM_spec⟩

end AlgorithmEAMFM

end

end Papers.arxiv_2402_06610
