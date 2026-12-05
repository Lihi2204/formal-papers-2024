module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.Defs
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Integer LP Feasibility via Fixed-Point Khachiyan Ellipsoid

This module formalizes polynomial-time linear-programming feasibility (`A *ᵥ x ≤ b` for integer
systems `A ∈ ℤ^{m × n}`, `b ∈ ℤ^m`) via a fixed-point `2^p`-scaled Khachiyan ellipsoid algorithm
on multi-tape Turing machines (`ComputableInPolyTime`), using only standard Lean axioms.

## Main definitions

* `Papers.arxiv_2409_03681.IntLPIneq`: encodable integer inequality system `A *ᵥ x ≤ b`.
* `Papers.arxiv_2409_03681.lpFeasible`: fixed-point `2^p`-scaled Khachiyan feasibility decider.

## Main results

* `Papers.arxiv_2409_03681.posDef_inv_sub_posSemidef` and `posDef_det_le_of_posSemidef_sub`:
  elementary Loewner monotonicity of inverse and determinant for positive definite real matrices.
* `Papers.arxiv_2409_03681.perturbedPolytope_nonempty_iff` and `perturbedPolytope_balls`:
  exact perturbation equivalence and inner/outer Euclidean ball sandwich for integer LP feasibility.
* `Papers.arxiv_2409_03681.khachiyanInv_init` and `intSeparate_spec`:
  initial loop invariant and integer separation oracle correctness for fixed-point Khachiyan.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix MeasureTheory Turing.MultiTapeTM ComputableInPolyTime

section LoewnerMonotonicity

/-- **Loewner antitonicity of matrix inverse**: for positive definite real matrices `A ⪯ B`,
`B⁻¹ ⪯ A⁻¹`, proved purely algebraically via
`A⁻¹ - B⁻¹ = (B⁻¹)ᴴ (B - A) B⁻¹ + (A⁻¹ - B⁻¹)ᴴ A (A⁻¹ - B⁻¹)`. -/
theorem posDef_inv_sub_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBA : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hBinv_symm : (B⁻¹)ᴴ = B⁻¹ := hB.inv.isHermitian.eq
  have hD_symm : (A⁻¹ - B⁻¹)ᴴ = A⁻¹ - B⁻¹ := (hA.inv.isHermitian.sub hB.inv.isHermitian).eq
  have hBinv_mul : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)
  have hAinv_mul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hA_mul_inv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hid : A⁻¹ - B⁻¹ =
      (B⁻¹)ᴴ * (B - A) * B⁻¹ + (A⁻¹ - B⁻¹)ᴴ * A * (A⁻¹ - B⁻¹) := by
    rw [hBinv_symm, hD_symm, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
      hBinv_mul, Matrix.one_mul, hAinv_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hA_mul_inv, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [hid]
  exact (hBA.conjTranspose_mul_mul_same B⁻¹).add
    (hA.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹))

/-- **Loewner monotonicity of determinant**: for positive definite real matrices `A ⪯ B`,
`A.det ≤ B.det`, derived directly from ellipsoid inclusion and `Matrix.volume_ellipsoid`. -/
theorem posDef_det_le_of_posSemidef_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBA : (B - A).PosSemidef) :
    A.det ≤ B.det := by
  have hinv := posDef_inv_sub_posSemidef hA hB hBA
  have hsub : Matrix.ellipsoid A 0 ⊆ Matrix.ellipsoid B 0 := by
    intro x hx
    rw [Matrix.mem_ellipsoid, sub_zero] at hx ⊢
    have hnonneg : 0 ≤ x ⬝ᵥ ((A⁻¹ - B⁻¹) *ᵥ x) := by
      simpa [star_trivial] using hinv.dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg
    linarith
  have hvol : volume (Matrix.ellipsoid A 0) ≤ volume (Matrix.ellipsoid B 0) :=
    MeasureTheory.measure_mono hsub
  rw [Matrix.volume_ellipsoid hA 0, Matrix.volume_ellipsoid hB 0] at hvol
  have hle_enn : ENNReal.ofReal √A.det ≤ ENNReal.ofReal √B.det :=
    (ENNReal.mul_le_mul_iff_left Matrix.volume_ellipsoid_one_zero_pos.ne'
      Matrix.volume_ellipsoid_one_zero_lt_top.ne).mp hvol
  have hsqrt : √A.det ≤ √B.det :=
    (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hle_enn
  exact (Real.sqrt_le_sqrt_iff hB.det_pos.le).mp hsqrt

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma dotProduct_sq_le {n : ℕ} (a v : Fin n → ℝ) :
    (a ⬝ᵥ v) ^ 2 ≤ (a ⬝ᵥ a) * (v ⬝ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hvv : 0 < v ⬝ᵥ v := dotProduct_self_pos hv
    set t : ℝ := (a ⬝ᵥ v) / (v ⬝ᵥ v)
    have hnn : 0 ≤ (a - t • v) ⬝ᵥ (a - t • v) := dotProduct_self_nonneg _
    have hexp : (a - t • v) ⬝ᵥ (a - t • v) =
        a ⬝ᵥ a - 2 * t * (a ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ v) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm v a]
      ring
    rw [hexp] at hnn
    have hmul : 0 ≤ (a ⬝ᵥ a - 2 * t * (a ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ v)) * (v ⬝ᵥ v) :=
      mul_nonneg hnn hvv.le
    have hsimp : (a ⬝ᵥ a - 2 * t * (a ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ v)) * (v ⬝ᵥ v) =
        (a ⬝ᵥ a) * (v ⬝ᵥ v) - (a ⬝ᵥ v) ^ 2 := by
      dsimp only [t]; field_simp; ring
    linarith

/-- Any Hermitian real matrix `M` with `|M i j| ≤ ε` satisfies `|vᵀ M v| ≤ n * ε * (vᵀ v)`. -/
theorem abs_dotProduct_mulVec_le_of_abs_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (habs : ∀ i j, |M i j| ≤ ε) (v : Fin n → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ (n : ℝ) * ε * (v ⬝ᵥ v) := by
  have h1 : |v ⬝ᵥ (M *ᵥ v)| ≤ ε * (∑ i : Fin n, |v i|) ^ 2 := by
    rw [dotProduct]
    calc |∑ i : Fin n, v i * (M *ᵥ v) i|
        ≤ ∑ i : Fin n, |v i * (M *ᵥ v) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |v i| * |∑ j : Fin n, M i j * v j| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, mulVec, dotProduct]
      _ ≤ ∑ i : Fin n, |v i| * (∑ j : Fin n, ε * |v j|) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |∑ j : Fin n, M i j * v j|
              ≤ ∑ j : Fin n, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin n, |M i j| * |v j| := by
                refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
            _ ≤ ∑ j : Fin n, ε * |v j| :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (habs i j) (abs_nonneg _)
      _ = ε * (∑ i : Fin n, |v i|) ^ 2 := by
          have hinner : ∑ j : Fin n, ε * |v j| = ε * ∑ j : Fin n, |v j| := by
            rw [← Finset.mul_sum]
          simp_rw [hinner, ← Finset.sum_mul, sq]
          ring
  have hcs : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * (v ⬝ᵥ v) := by
    have h := dotProduct_sq_le (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ |v i|)
    have h11 : (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = (n : ℝ) := by
      simp [dotProduct]
    have hvv : (fun i : Fin n ↦ |v i|) ⬝ᵥ (fun i ↦ |v i|) = v ⬝ᵥ v := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sq, sq_abs, sq]
    have h1v : (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (fun i ↦ |v i|) = ∑ i : Fin n, |v i| := by
      simp [dotProduct]
    simpa [h11, hvv, h1v] using h
  calc |v ⬝ᵥ (M *ᵥ v)| ≤ ε * (∑ i : Fin n, |v i|) ^ 2 := h1
    _ ≤ ε * ((n : ℝ) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hcs hε
    _ = (n : ℝ) * ε * (v ⬝ᵥ v) := by ring

/-- Any real scalar multiple of the identity matrix is Hermitian. -/
private lemma isHermitian_smul_one {n : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- Positive scalar multiple of the identity matrix is positive definite. -/
theorem posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_smul_one c) fun v hv ↦ ?_
  have h1 : 0 < v ⬝ᵥ v := dotProduct_self_pos hv
  simpa [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using
    mul_pos hc h1

/-- Entrywise bound `|M i j| ≤ ε` on a symmetric matrix implies `-(n ε) • 1 ⪯ M ⪯ (n ε) • 1`. -/
theorem posSemidef_of_entry_abs_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε) (habs : ∀ i j, |M i j| ≤ ε) :
    (((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef ∧
    (M + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have h1H := isHermitian_smul_one (n := n) ((n : ℝ) * ε)
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1H.sub hM, fun v ↦ ?_⟩
    have h := (abs_le.mp (abs_dotProduct_mulVec_le_of_abs_le hε habs v)).2
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM.add h1H, fun v ↦ ?_⟩
    have h := (abs_le.mp (abs_dotProduct_mulVec_le_of_abs_le hε habs v)).1
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith

/-- If `l • 1 ⪯ E` with `0 < l`, then `E` is positive definite. -/
theorem posDef_of_lower_smul_one {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {l : ℝ}
    (hl : 0 < l) (hE : (E - l • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    E.PosDef := by
  have h1H := isHermitian_smul_one (n := n) l
  have hEH : E.IsHermitian := by
    have : E = (E - l • (1 : Matrix (Fin n) (Fin n) ℝ)) + l • 1 := by abel
    rw [this]
    exact hE.isHermitian.add h1H
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hEH fun v hv ↦ ?_
  have h1 : 0 < v ⬝ᵥ v := dotProduct_self_pos hv
  have h2 : 0 ≤ v ⬝ᵥ ((E - l • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) := by
    simpa [star_trivial] using hE.dotProduct_mulVec_nonneg v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h2
  have hl1 : 0 < l * (v ⬝ᵥ v) := mul_pos hl h1
  simpa [star_trivial] using (show 0 < v ⬝ᵥ (E *ᵥ v) by linarith)

/-- Nonnegative scalar multiple of a positive semidefinite real matrix is positive semidefinite. -/
theorem posSemidef_smul_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM : M.PosSemidef) : (c • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    have h := congrFun (congrFun hM.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply, Matrix.smul_apply] using congrArg (c * ·) h
  · have h := hM.dotProduct_mulVec_nonneg v
    simpa [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_nonneg hc h

/-- Rank-one outer product `u uᵀ` over `ℝ` is positive semidefinite. -/
theorem posSemidef_vecMulVec_self {n : ℕ} (u : Fin n → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · rw [star_trivial, Matrix.vecMulVec_mulVec, dotProduct_smul]
    simp [dotProduct_comm v u, mul_self_nonneg]

/-- Inverse of a nonzero scalar multiple of the identity matrix. -/
private lemma inv_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • 1 := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]

/-- Quadratic-form Loewner sandwich for `Matrix.centralCutShape E a`:
if `l • 1 ⪯ E` with `0 < l` and `a ≠ 0`, then
`(l / 5) • 1 ⪯ centralCutShape E a ⪯ (4 / 3) • E`. -/
theorem centralCutShape_loewner_bounds {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {l : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    (hE_lo : (E - l • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    let E' := Matrix.centralCutShape E a
    (E' - (l / 5) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    ((4 / 3 : ℝ) • E - E').PosSemidef := by
  intro E'
  have hE : E.PosDef := posDef_of_lower_smul_one hl hE_lo
  have hE' : E'.PosDef := hE.centralCutShape ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact ha (Subsingleton.elim a 0)
  have hEinv_ub : (l⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - E⁻¹).PosSemidef := by
    have h := posDef_inv_sub_posSemidef (posDef_smul_one hl) hE hE_lo
    rwa [inv_smul_one hl.ne'] at h
  have ha_sq_pos : 0 < a ⬝ᵥ a := dotProduct_self_pos ha
  have hs_ge : l * (a ⬝ᵥ a) ≤ a ⬝ᵥ (E *ᵥ a) := by
    have h := hE_lo.dotProduct_mulVec_nonneg a
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
    linarith
  have hs_pos : 0 < a ⬝ᵥ (E *ᵥ a) := lt_of_lt_of_le (mul_pos hl ha_sq_pos) hs_ge
  have hlo : (E' - (l / 5) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have hinv_le : ((5 / l) • (1 : Matrix (Fin n) (Fin n) ℝ) - E'⁻¹).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(isHermitian_smul_one (5 / l)).sub hE'.inv.isHermitian, fun v ↦ ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [Matrix.inv_centralCutShape hE ha, Fintype.card_fin]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      have hv_Einv : v ⬝ᵥ (E⁻¹ *ᵥ v) ≤ l⁻¹ * (v ⬝ᵥ v) := by
        have h := hEinv_ub.dotProduct_mulVec_nonneg v
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
        linarith
      have hvv_nonneg : 0 ≤ v ⬝ᵥ v := dotProduct_self_nonneg v
      have hcs : (a ⬝ᵥ v) ^ 2 ≤ (a ⬝ᵥ a) * (v ⬝ᵥ v) := dotProduct_sq_le a v
      have hvec : v ⬝ᵥ (Matrix.vecMulVec a a *ᵥ v) = (a ⬝ᵥ v) ^ 2 := by
        rw [Matrix.vecMulVec_mulVec, dotProduct_smul]
        simp [dotProduct_comm v a, sq]
      rw [hvec]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hc1_nonneg : 0 ≤ ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 :=
        div_nonneg (by nlinarith) (sq_nonneg _)
      have hc1_le : ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hc2_le : 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hterm1 : (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) * (v ⬝ᵥ (E⁻¹ *ᵥ v)) ≤
          l⁻¹ * (v ⬝ᵥ v) := by
        calc (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) * (v ⬝ᵥ (E⁻¹ *ᵥ v))
            ≤ (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) * (l⁻¹ * (v ⬝ᵥ v)) :=
              mul_le_mul_of_nonneg_left hv_Einv hc1_nonneg
          _ ≤ 1 * (l⁻¹ * (v ⬝ᵥ v)) :=
              mul_le_mul_of_nonneg_right hc1_le (by positivity)
          _ = l⁻¹ * (v ⬝ᵥ v) := one_mul _
      have hterm2 : (2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (a ⬝ᵥ (E *ᵥ a)))) * (a ⬝ᵥ v) ^ 2 ≤
          4 * l⁻¹ * (v ⬝ᵥ v) := by
        have hdiv : (a ⬝ᵥ v) ^ 2 / (a ⬝ᵥ (E *ᵥ a)) ≤ l⁻¹ * (v ⬝ᵥ v) := by
          rw [div_le_iff₀ hs_pos]
          calc (a ⬝ᵥ v) ^ 2 ≤ (a ⬝ᵥ a) * (v ⬝ᵥ v) := hcs
            _ = (l⁻¹ * (v ⬝ᵥ v)) * (l * (a ⬝ᵥ a)) := by field_simp
            _ ≤ (l⁻¹ * (v ⬝ᵥ v)) * (a ⬝ᵥ (E *ᵥ a)) :=
                mul_le_mul_of_nonneg_left hs_ge (by positivity)
        have hrew : (2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (a ⬝ᵥ (E *ᵥ a)))) * (a ⬝ᵥ v) ^ 2 =
            (2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2) * ((a ⬝ᵥ v) ^ 2 / (a ⬝ᵥ (E *ᵥ a))) := by
          ring
        rw [hrew]
        calc (2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2) * ((a ⬝ᵥ v) ^ 2 / (a ⬝ᵥ (E *ᵥ a)))
            ≤ (2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2) * (l⁻¹ * (v ⬝ᵥ v)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ ≤ 4 * (l⁻¹ * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_right hc2_le (by positivity)
          _ = 4 * l⁻¹ * (v ⬝ᵥ v) := by ring
      have h5 : 5 / l * (v ⬝ᵥ v) = l⁻¹ * (v ⬝ᵥ v) + 4 * l⁻¹ * (v ⬝ᵥ v) := by
        field_simp; ring
      linarith
    have hpd5 : ((5 / l) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
      posDef_smul_one (by positivity)
    have hres := posDef_inv_sub_posSemidef hE'.inv hpd5 hinv_le
    have hinvE : (E'⁻¹)⁻¹ = E' := Matrix.nonsing_inv_nonsing_inv E'
      ((Matrix.isUnit_iff_isUnit_det E').mp hE'.isUnit)
    have hinv5 : ((5 / l) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (l / 5) • 1 := by
      rw [inv_smul_one (by positivity), inv_div]
    rwa [hinvE, hinv5] at hres
  have hub : ((4 / 3 : ℝ) • E - E').PosSemidef := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with h1 | h2
    · have hcard : Fintype.card (Fin n) = 1 := by rw [Fintype.card_fin]; omega
      have hE'eq : E' = (1 / 4 : ℝ) • E := Matrix.centralCutShape_of_card_eq_one hE ha hcard
      have hsub : (4 / 3 : ℝ) • E - E' = (13 / 12 : ℝ) • E := by
        rw [hE'eq, ← sub_smul]; norm_num
      rw [hsub]
      exact posSemidef_smul_real (by norm_num) hE.posSemidef
    · have hcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
      have hE'eq := Matrix.centralCutShape_of_two_le_card E a hcard
      rw [Fintype.card_fin] at hE'eq
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hden : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
      have hc_le : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
        nlinarith
      have hdiff_nonneg : 0 ≤ 4 / 3 - (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := sub_nonneg.mpr hc_le
      have hvv_psd : (Matrix.vecMulVec (Matrix.centralCutDir E a)
          (Matrix.centralCutDir E a)).PosSemidef :=
        posSemidef_vecMulVec_self (Matrix.centralCutDir E a)
      have hrew : (4 / 3 : ℝ) • E - E' =
          (4 / 3 - (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) • E +
          (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (2 / ((n : ℝ) + 1))) •
            Matrix.vecMulVec (Matrix.centralCutDir E a) (Matrix.centralCutDir E a) := by
        dsimp only [E']
        rw [hE'eq, smul_sub, sub_sub_eq_add_sub, add_sub_right_comm, ← sub_smul, smul_smul]
      rw [hrew]
      exact (posSemidef_smul_real hdiff_nonneg hE.posSemidef).add
        (posSemidef_smul_real (by positivity) hvv_psd)
  exact ⟨hlo, hub⟩

end LoewnerMonotonicity

section IntLPIneqCarrier

/-- Encodable integer inequality system `A *ᵥ x ≤ b` with `m` rows and `n` columns. -/
structure IntLPIneq where
  /-- Number of inequalities `m`. -/
  numRows : ℕ
  /-- Number of variables `n`. -/
  numCols : ℕ
  /-- Coefficient rows of `A ∈ ℤ^{m × n}`, padded or truncated to `numRows × numCols`. -/
  rows : List (List ℤ)
  /-- Right-hand side `b ∈ ℤ^m`, padded or truncated to `numRows`. -/
  rhs : List ℤ
  deriving DecidableEq, Repr

namespace IntLPIneq

/-- Canonical binary encoding of `IntLPIneq` (unary dimensions, signed-binary entries). -/
enc_structure enc : IntLPIneq where
  numRows : encUnary, numCols : encUnary, rows : (encList (encList encIntBin)),
  rhs : (encList encIntBin)

/-- Matrix view `A ∈ ℤ^{m × n}` of an `IntLPIneq`. -/
@[expose] def toMatrix (P : IntLPIneq) : Matrix (Fin P.numRows) (Fin P.numCols) ℤ :=
  fun i j ↦ (P.rows.getD i.val []).getD j.val 0

/-- Entrywise evaluation of `P.toMatrix`. -/
theorem toMatrix_apply (P : IntLPIneq) (i : Fin P.numRows) (j : Fin P.numCols) :
    P.toMatrix i j = (P.rows.getD i.val []).getD j.val 0 := rfl

/-- Right-hand side vector `b ∈ ℤ^m` of an `IntLPIneq`. -/
@[expose] def toRhs (P : IntLPIneq) : Fin P.numRows → ℤ :=
  fun i ↦ P.rhs.getD i.val 0

/-- Entrywise evaluation of `P.toRhs`. -/
theorem toRhs_apply (P : IntLPIneq) (i : Fin P.numRows) :
    P.toRhs i = P.rhs.getD i.val 0 := rfl

/-- Maximum absolute value of entries in a list of integers. -/
@[expose] def maxAbsList (l : List ℤ) : ℕ :=
  l.foldl (fun acc z ↦ max acc z.natAbs) 0

/-- Maximum absolute value of entries in a list of integer rows. -/
@[expose] def maxAbsRows (rows : List (List ℤ)) : ℕ :=
  rows.foldl (fun acc r ↦ max acc (maxAbsList r)) 0

/-- Upper bound on `max_{i,j} |A i j|` and `max_i |b i|`. -/
@[expose] def maxAbs (P : IntLPIneq) : ℕ :=
  max (maxAbsRows P.rows) (maxAbsList P.rhs)

private lemma le_foldl_max_nat {α : Type*} (f : α → ℕ) (l : List α) (acc : ℕ) :
    acc ≤ l.foldl (fun a x ↦ max a (f x)) acc ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun a x ↦ max a (f x)) acc := by
  induction l generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons hd tl ih =>
    obtain ⟨h1, h2⟩ := ih (max acc (f hd))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x htl

private lemma foldl_max_nat_le {α : Type*} (f : α → ℕ) (l : List α) (acc B : ℕ)
    (hacc : acc ≤ B) (hl : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun a x ↦ max a (f x)) acc ≤ B := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    exact ih (max acc (f hd)) (max_le hacc (hl hd (List.mem_cons_self ..)))
      (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))

theorem abs_toMatrix_le_maxAbs (P : IntLPIneq) (i : Fin P.numRows) (j : Fin P.numCols) :
    |P.toMatrix i j| ≤ (P.maxAbs : ℤ) := by
  unfold toMatrix maxAbs maxAbsRows maxAbsList
  have hmem_getD : ∀ (l : List ℤ) (k : ℕ), (l.getD k 0).natAbs ≤ maxAbsList l := by
    intro l k
    rw [List.getD_eq_getElem?_getD]
    cases h : l[k]? with
    | none => simp
    | some z =>
      simp only [Option.getD_some]
      exact (le_foldl_max_nat Int.natAbs l 0).2 z (List.mem_of_getElem? h)
  have hrow : maxAbsList (P.rows.getD i.val []) ≤ maxAbsRows P.rows := by
    rw [List.getD_eq_getElem?_getD]
    cases h : P.rows[i.val]? with
    | none => simp [maxAbsList]
    | some r =>
      simp only [Option.getD_some]
      exact (le_foldl_max_nat maxAbsList P.rows 0).2 r (List.mem_of_getElem? h)
  have hnat : ((P.rows.getD i.val []).getD j.val 0).natAbs ≤
      max (maxAbsRows P.rows) (maxAbsList P.rhs) :=
    le_trans (le_trans (hmem_getD _ _) hrow) (le_max_left _ _)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hnat

theorem abs_toRhs_le_maxAbs (P : IntLPIneq) (i : Fin P.numRows) :
    |P.toRhs i| ≤ (P.maxAbs : ℤ) := by
  unfold toRhs maxAbs maxAbsList
  have hnat : (P.rhs.getD i.val 0).natAbs ≤ maxAbsList P.rhs := by
    rw [List.getD_eq_getElem?_getD]
    cases h : P.rhs[i.val]? with
    | none => simp
    | some z =>
      simp only [Option.getD_some]
      exact (le_foldl_max_nat Int.natAbs P.rhs 0).2 z (List.mem_of_getElem? h)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le_trans hnat (le_max_right _ _)

theorem maxAbs_lt_two_pow_enc (P : IntLPIneq) :
    P.maxAbs < 2 ^ (IntLPIneq.enc P).length := by
  set L := (IntLPIneq.enc P).length
  have hlist : ∀ l : List ℤ, (encList encIntBin l).length ≤ L → maxAbsList l < 2 ^ L := by
    intro l hl
    have hbd : ∀ z ∈ l, z.natAbs ≤ 2 ^ L - 1 := by
      intro z hz
      have h1 := length_le_encList_of_mem encIntBin hz
      rw [length_encIntBin] at h1
      have hlt : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
      have hpow : 2 ^ z.natAbs.size ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hle := foldl_max_nat_le Int.natAbs l 0 (2 ^ L - 1) (Nat.zero_le _) hbd
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    unfold maxAbsList
    omega
  have hrhs : maxAbsList P.rhs < 2 ^ L := hlist P.rhs (IntLPIneq.enc_rhs_length_le P)
  have hrows : maxAbsRows P.rows < 2 ^ L := by
    have hbd : ∀ r ∈ P.rows, maxAbsList r ≤ 2 ^ L - 1 := by
      intro r hr
      have h1 := length_le_encList_of_mem (encList encIntBin) hr
      have h2 := IntLPIneq.enc_rows_length_le P
      have hlt := hlist r (le_trans h1 h2)
      omega
    have hle := foldl_max_nat_le maxAbsList P.rows 0 (2 ^ L - 1) (Nat.zero_le _) hbd
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    unfold maxAbsRows
    omega
  unfold maxAbs
  exact max_lt hrows hrhs

theorem size_maxAbs_le_enc (P : IntLPIneq) : P.maxAbs.size ≤ (IntLPIneq.enc P).length :=
  Nat.size_le.mpr (maxAbs_lt_two_pow_enc P)

end IntLPIneq

end IntLPIneqCarrier

section PerturbationAndParams

private lemma factorial_le_succ_pow (k : ℕ) : k.factorial ≤ (k + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) (le_trans ih (Nat.pow_le_pow_left (by omega) k))

/-- Unary bit-precision parameters for fixed-point Khachiyan feasibility on `(m, n, B)`. -/
structure EllipParams where
  /-- Number of inequalities `m`. -/
  m : ℕ
  /-- Number of variables `n`. -/
  n : ℕ
  /-- Vertex/Farkas bounding-box bit exponent `K_bit` (`D = 2 ^ K_bit`). -/
  kBit : ℕ
  /-- Perturbation bit exponent `epsBit` (`ε = 2 ^ (-epsBit)`). -/
  epsBit : ℕ
  /-- Outer ball radius exponent `rOutBit` (`R = 2 ^ rOutBit`). -/
  rOutBit : ℕ
  /-- Inner ball radius inverse exponent `rInBit` (`r = 2 ^ (-rInBit)`). -/
  rInBit : ℕ
  /-- Total Khachiyan iterations `numIters`. -/
  numIters : ℕ
  /-- Fixed-point scaling exponent `precBit` (`Q = 2 ^ precBit`). -/
  precBit : ℕ
  deriving DecidableEq, Repr

/-- Explicit polynomial-size Khachiyan parameters computed in unary from `(m, n, B)`. -/
@[expose] def mkEllipParams (m n B : ℕ) : EllipParams :=
  let lB := (B + 2).size
  let k := 2 * n + m
  let kBit := (k + 1) * (2 * lB + 2 * (k + 2).size + 4) + 8
  let mBit := (m + 1).size + 1
  let epsBit := mBit + kBit
  let rOutBit := (n + 1).size + kBit + 2
  let rInBit := epsBit + (n + 1).size + lB + 2
  let numIters := 4 * (n + 1) * n * (rOutBit + rInBit) + 16 * (n + 1)
  let precBit := 5 * numIters + 6 * rOutBit + 6 * n + 40 + epsBit
  ⟨m, n, kBit, epsBit, rOutBit, rInBit, numIters, precBit⟩

private lemma kBit_bounds (m n B : ℕ) :
    let ep := mkEllipParams m n B
    (2 * n + m).factorial * (m * (B + 1) ^ 2 + 1) ^ (2 * n + m) < 2 ^ ep.kBit ∧
    m.factorial * ((n + 1) * (B + 1) ^ 2 + 1) ^ m < 2 ^ ep.kBit := by
  intro ep
  set lB := (B + 2).size
  set k := 2 * n + m
  set sK := (k + 2).size
  have hB_lt : B + 2 < 2 ^ lB := Nat.lt_size_self _
  have hk_lt : k + 2 < 2 ^ sK := Nat.lt_size_self _
  have h1 : (2 * n + m).factorial * (m * (B + 1) ^ 2 + 1) ^ (2 * n + m) < 2 ^ ep.kBit := by
    have hbase : (k + 1) * (m * (B + 1) ^ 2 + 1) < 2 ^ (2 * sK + 2 * lB) := by
      have hm_le : m * (B + 1) ^ 2 + 1 ≤ (k + 1) * (B + 2) ^ 2 := by
        have h1 : (B + 1) ^ 2 + 1 ≤ (B + 2) ^ 2 := by nlinarith
        have h2 : m * (B + 1) ^ 2 ≤ k * (B + 2) ^ 2 := by
          refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
        have h3 : (k + 1) * (B + 2) ^ 2 = k * (B + 2) ^ 2 + (B + 2) ^ 2 := by ring
        omega
      have hlt1 : k + 1 < 2 ^ sK := lt_of_le_of_lt (by omega) hk_lt
      have hlt2 : (B + 2) ^ 2 < 2 ^ (2 * lB) := by
        calc (B + 2) ^ 2 < (2 ^ lB) ^ 2 := Nat.pow_lt_pow_left hB_lt (by norm_num)
          _ = 2 ^ (2 * lB) := by rw [← pow_mul, mul_comm]
      calc (k + 1) * (m * (B + 1) ^ 2 + 1)
          ≤ (k + 1) * ((k + 1) * (B + 2) ^ 2) := Nat.mul_le_mul_left _ hm_le
        _ < 2 ^ sK * (2 ^ sK * 2 ^ (2 * lB)) :=
            Nat.mul_lt_mul'' hlt1 (Nat.mul_lt_mul'' hlt1 hlt2)
        _ = 2 ^ (2 * sK + 2 * lB) := by rw [← pow_add, ← pow_add]; congr 1; omega
    calc k.factorial * (m * (B + 1) ^ 2 + 1) ^ k
        ≤ (k + 1) ^ k * (m * (B + 1) ^ 2 + 1) ^ k :=
          Nat.mul_le_mul_right _ (factorial_le_succ_pow k)
      _ = ((k + 1) * (m * (B + 1) ^ 2 + 1)) ^ k := (Nat.mul_pow _ _ _).symm
      _ ≤ (2 ^ (2 * sK + 2 * lB)) ^ k := Nat.pow_le_pow_left hbase.le k
      _ = 2 ^ ((2 * sK + 2 * lB) * k) := (pow_mul _ _ _).symm
      _ < 2 ^ ep.kBit := by
          refine Nat.pow_lt_pow_right (by norm_num) ?_
          have heq : ep.kBit = (k + 1) * (2 * lB + 2 * sK + 4) + 8 := rfl
          have hle1 : (2 * sK + 2 * lB) * k ≤ k * (2 * lB + 2 * sK + 4) := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k (by omega)
          have hle2 : k * (2 * lB + 2 * sK + 4) ≤ (k + 1) * (2 * lB + 2 * sK + 4) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
  have h2 : m.factorial * ((n + 1) * (B + 1) ^ 2 + 1) ^ m < 2 ^ ep.kBit := by
    have hbase : (m + 1) * ((n + 1) * (B + 1) ^ 2 + 1) < 2 ^ (2 * sK + 2 * lB) := by
      have hm_le : (n + 1) * (B + 1) ^ 2 + 1 ≤ (n + 2) * (B + 2) ^ 2 := by
        have hsq : (B + 1) ^ 2 ≤ (B + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have : (n + 1) * (B + 1) ^ 2 ≤ (n + 1) * (B + 2) ^ 2 := Nat.mul_le_mul_left _ hsq
        have : 1 ≤ (B + 2) ^ 2 := Nat.one_le_pow 2 (B + 2) (by omega)
        have : (n + 2) * (B + 2) ^ 2 = (n + 1) * (B + 2) ^ 2 + (B + 2) ^ 2 := by ring
        omega
      have hlt1 : m + 1 < 2 ^ sK := lt_of_le_of_lt (by omega) hk_lt
      have hlt2 : n + 2 < 2 ^ sK := lt_of_le_of_lt (by omega) hk_lt
      have hlt3 : (B + 2) ^ 2 < 2 ^ (2 * lB) := by
        calc (B + 2) ^ 2 < (2 ^ lB) ^ 2 := Nat.pow_lt_pow_left hB_lt (by norm_num)
          _ = 2 ^ (2 * lB) := by rw [← pow_mul, mul_comm]
      calc (m + 1) * ((n + 1) * (B + 1) ^ 2 + 1)
          ≤ (m + 1) * ((n + 2) * (B + 2) ^ 2) := Nat.mul_le_mul_left _ hm_le
        _ < 2 ^ sK * (2 ^ sK * 2 ^ (2 * lB)) :=
            Nat.mul_lt_mul'' hlt1 (Nat.mul_lt_mul'' hlt2 hlt3)
        _ = 2 ^ (2 * sK + 2 * lB) := by rw [← pow_add, ← pow_add]; congr 1; omega
    calc m.factorial * ((n + 1) * (B + 1) ^ 2 + 1) ^ m
        ≤ (m + 1) ^ m * ((n + 1) * (B + 1) ^ 2 + 1) ^ m :=
          Nat.mul_le_mul_right _ (factorial_le_succ_pow m)
      _ = ((m + 1) * ((n + 1) * (B + 1) ^ 2 + 1)) ^ m := (Nat.mul_pow _ _ _).symm
      _ ≤ (2 ^ (2 * sK + 2 * lB)) ^ m := Nat.pow_le_pow_left hbase.le m
      _ = 2 ^ ((2 * sK + 2 * lB) * m) := (pow_mul _ _ _).symm
      _ < 2 ^ ep.kBit := by
          refine Nat.pow_lt_pow_right (by norm_num) ?_
          have heq : ep.kBit = (k + 1) * (2 * lB + 2 * sK + 4) + 8 := rfl
          have hle1 : (2 * sK + 2 * lB) * m ≤ (2 * lB + 2 * sK + 4) * k :=
            Nat.mul_le_mul (by omega) (by omega)
          have hle2 : (2 * lB + 2 * sK + 4) * k = k * (2 * lB + 2 * sK + 4) := Nat.mul_comm _ _
          have hle3 : k * (2 * lB + 2 * sK + 4) ≤ (k + 1) * (2 * lB + 2 * sK + 4) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
  exact ⟨h1, h2⟩

/-- The perturbed bounded polytope `P_ε = { x : A x ≤ b + ε · 1, |x_j| ≤ D + 1 }` in `ℝ^n`. -/
@[expose] noncomputable def perturbedPolytope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (ep : EllipParams) : Set (Fin n → ℝ) :=
  let D : ℝ := ((2 ^ ep.kBit : ℕ) : ℝ)
  let eps : ℝ := (1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ)
  {x | (∀ i : Fin m, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (b i : ℝ) + eps) ∧
       (∀ j : Fin n, |x j| ≤ D + 1)}

/-- Feasibility of `A x ≤ b` over `ℚ` is equivalent to feasibility over `ℝ`, and equivalent to
nonemptiness of the perturbed polytope `perturbedPolytope A b (mkEllipParams m n B)`. -/
theorem perturbedPolytope_nonempty_iff {m n B : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B) :
    let ep := mkEllipParams m n B
    (perturbedPolytope A b ep).Nonempty ↔
      ∃ x : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i ↦ (b i : ℚ) := by
  intro ep
  obtain ⟨hNsol, hNfark⟩ := kBit_bounds m n B
  constructor
  · rintro ⟨x, hxA, _⟩
    by_contra hno
    obtain ⟨y, hy0, hyA, hyb, hy_bd⟩ := Matrix.exists_int_farkas_certificate hA hb hno
    rw [Fintype.card_fin, Fintype.card_fin] at hy_bd
    have hyb_le : y ⬝ᵥ b ≤ -1 := by omega
    have hsum_zero : (fun i ↦ (y i : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) = 0 := by
      rw [Matrix.dotProduct_mulVec]
      have hvec : (fun i ↦ (y i : ℝ)) ᵥ* A.map (Int.cast : ℤ → ℝ) = 0 := by
        ext j
        have hj := congrFun hyA j
        simp only [vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj ⊢
        exact_mod_cast hj
      rw [hvec, zero_dotProduct]
    have hsum_le : (fun i ↦ (y i : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) ≤
        ((y ⬝ᵥ b : ℤ) : ℝ) +
          ((1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ)) * (∑ i : Fin m, (y i : ℝ)) := by
      have h1 : (fun i ↦ (y i : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) ≤
          ∑ i : Fin m, (y i : ℝ) * ((b i : ℝ) + (1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ)) := by
        rw [dotProduct]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hxA i) (by exact_mod_cast hy0 i)
      calc (fun i ↦ (y i : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)
          ≤ ∑ i : Fin m, (y i : ℝ) * ((b i : ℝ) + (1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ)) := h1
        _ = (∑ i : Fin m, (y i : ℝ) * (b i : ℝ)) +
              ((1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ)) * (∑ i : Fin m, (y i : ℝ)) := by
            rw [Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _, Finset.sum_add_distrib,
              ← Finset.sum_mul, mul_comm (∑ i : Fin m, (y i : ℝ))]
        _ = ((y ⬝ᵥ b : ℤ) : ℝ) +
              ((1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ)) * (∑ i : Fin m, (y i : ℝ)) := by
            congr 1; simp only [dotProduct, Int.cast_sum, Int.cast_mul]
    have hy_sum_lt : (∑ i : Fin m, (y i : ℝ)) ≤ (m : ℝ) * ((2 ^ ep.kBit : ℕ) : ℝ) := by
      calc (∑ i : Fin m, (y i : ℝ))
          ≤ ∑ _i : Fin m, ((2 ^ ep.kBit : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : y i ≤ (2 ^ ep.kBit : ℕ) := le_trans (hy_bd i) (by exact_mod_cast hNfark.le)
            exact_mod_cast hi
        _ = (m : ℝ) * ((2 ^ ep.kBit : ℕ) : ℝ) := by simp
    have hterm_lt : ((1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ)) * (∑ i : Fin m, (y i : ℝ)) < 1 := by
      have hm_lt : (m : ℝ) < (2 ^ ((m + 1).size + 1) : ℕ) := by
        have h1 : m + 1 < 2 ^ (m + 1).size := Nat.lt_size_self _
        have h2 : 2 ^ (m + 1).size ≤ 2 ^ ((m + 1).size + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast (show m < 2 ^ ((m + 1).size + 1) by omega)
      have heps_eq : ((2 ^ ep.epsBit : ℕ) : ℝ) =
          ((2 ^ ((m + 1).size + 1) : ℕ) : ℝ) * ((2 ^ ep.kBit : ℕ) : ℝ) := by
        dsimp only [ep, mkEllipParams]
        rw [pow_add]
        push_cast
        rfl
      calc ((1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ)) * (∑ i : Fin m, (y i : ℝ))
          ≤ ((1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ)) * ((m : ℝ) * ((2 ^ ep.kBit : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hy_sum_lt (by positivity)
        _ = (m : ℝ) / ((2 ^ ((m + 1).size + 1) : ℕ) : ℝ) := by
            rw [heps_eq]; field_simp
        _ < 1 := (div_lt_one (by positivity)).mpr hm_lt
    have hyb_r : ((y ⬝ᵥ b : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hyb_le
    linarith
  · rintro ⟨x, hx⟩
    obtain ⟨d, p, hd, hAp, hd_bd, hp_bd⟩ := Matrix.exists_int_mulVec_le hA hb hx
    rw [Fintype.card_fin, Fintype.card_fin] at hd_bd hp_bd
    let z : Fin n → ℝ := fun j ↦ (p j : ℝ) / (d : ℝ)
    refine ⟨z, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h1 : (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i ≤ (b i : ℝ) := by
        have hi := hAp i
        have hmul : (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i =
            (((A *ᵥ p) i : ℤ) : ℝ) / (d : ℝ) := by
          simp only [mulVec, dotProduct, Matrix.map_apply, z, Int.cast_sum, Int.cast_mul,
            Finset.sum_div, mul_div_assoc]
        rw [hmul, div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ))]
        have hi_r : (((A *ᵥ p) i : ℤ) : ℝ) ≤ ((d * b i : ℤ) : ℝ) := by
          simpa [Pi.smul_apply, smul_eq_mul] using (Int.cast_le (R := ℝ)).mpr hi
        simpa [Int.cast_mul, mul_comm] using hi_r
      linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ) by positivity]
    · have hpj : |p j| ≤ (2 ^ ep.kBit : ℕ) := le_trans (hp_bd j) (by exact_mod_cast hNsol.le)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hzj : |z j| ≤ ((2 ^ ep.kBit : ℕ) : ℝ) := by
        dsimp only [z]
        rw [abs_div, abs_of_pos (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ))]
        calc |(p j : ℝ)| / (d : ℝ) ≤ |(p j : ℝ)| / 1 :=
              div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hd1
          _ = |(p j : ℝ)| := div_one _
          _ ≤ ((2 ^ ep.kBit : ℕ) : ℝ) := by exact_mod_cast hpj
      linarith

/-- Outer and inner Euclidean ball enclosures for `perturbedPolytope A b (mkEllipParams m n B)`. -/
theorem perturbedPolytope_balls {m n B : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B) :
    let ep := mkEllipParams m n B
    let R : ℝ := ((2 ^ ep.rOutBit : ℕ) : ℝ)
    let r : ℝ := (1 : ℝ) / ((2 ^ ep.rInBit : ℕ) : ℝ)
    perturbedPolytope A b ep ⊆ Matrix.ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 ∧
    ((∃ x : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i ↦ (b i : ℚ)) →
      ∃ z : Fin n → ℝ,
        Matrix.ellipsoid ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) z ⊆
          perturbedPolytope A b ep) := by
  intro ep R r
  obtain ⟨hNsol, _⟩ := kBit_bounds m n B
  have hR_pos : (0 : ℝ) < R := by positivity
  have hr_pos : (0 : ℝ) < r := by positivity
  constructor
  · intro x hx
    rw [Matrix.ellipsoid_sq_smul_one hR_pos.ne' 0]
    simp only [Set.mem_ofPred_eq, sub_zero]
    have hD1 : ((2 ^ ep.kBit : ℕ) : ℝ) + 1 ≤ 2 * ((2 ^ ep.kBit : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((2 ^ ep.kBit : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      linarith
    have hxx : x ⬝ᵥ x ≤ (n : ℝ) * (2 * ((2 ^ ep.kBit : ℕ) : ℝ)) ^ 2 := by
      rw [dotProduct]
      calc ∑ j : Fin n, x j * x j
          ≤ ∑ _j : Fin n, (2 * ((2 ^ ep.kBit : ℕ) : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj : |x j| ≤ 2 * ((2 ^ ep.kBit : ℕ) : ℝ) := le_trans (hx.2 j) hD1
            rw [← sq, ← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (x j)]) hj
        _ = (n : ℝ) * (2 * ((2 ^ ep.kBit : ℕ) : ℝ)) ^ 2 := by simp
    have hR_ge : (n : ℝ) * (2 * ((2 ^ ep.kBit : ℕ) : ℝ)) ^ 2 ≤ R ^ 2 := by
      have hn_lt : n < 2 ^ (n + 1).size := lt_of_le_of_lt (by omega) (Nat.lt_size_self (n + 1))
      have hpow : 4 * 2 ^ (n + 1).size * (2 ^ ep.kBit) ^ 2 ≤ (2 ^ ep.rOutBit) ^ 2 := by
        have hrOut : ep.rOutBit = (n + 1).size + ep.kBit + 2 := rfl
        rw [hrOut]
        have h1 : 4 * 2 ^ (n + 1).size * (2 ^ ep.kBit) ^ 2 =
            2 ^ ((n + 1).size + 2 * ep.kBit + 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
          congr 1; omega
        have h2 : (2 ^ ((n + 1).size + ep.kBit + 2)) ^ 2 =
            2 ^ (2 * (n + 1).size + 2 * ep.kBit + 4) := by
          rw [← pow_mul]; congr 1; omega
        rw [h1, h2]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnat : n * (2 * 2 ^ ep.kBit) ^ 2 ≤ (2 ^ ep.rOutBit) ^ 2 := by
        calc n * (2 * 2 ^ ep.kBit) ^ 2 = 4 * n * (2 ^ ep.kBit) ^ 2 := by ring
          _ ≤ 4 * 2 ^ (n + 1).size * (2 ^ ep.kBit) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hn_lt.le)
          _ ≤ (2 ^ ep.rOutBit) ^ 2 := hpow
      dsimp only [R]
      exact_mod_cast hnat
    exact le_trans hxx hR_ge
  · rintro ⟨x, hx⟩
    obtain ⟨d, p, hd, hAp, hd_bd, hp_bd⟩ := Matrix.exists_int_mulVec_le hA hb hx
    rw [Fintype.card_fin, Fintype.card_fin] at hd_bd hp_bd
    let z : Fin n → ℝ := fun j ↦ (p j : ℝ) / (d : ℝ)
    refine ⟨z, fun y hy ↦ ?_⟩
    rw [Matrix.ellipsoid_sq_smul_one hr_pos.ne' z] at hy
    simp only [Set.mem_ofPred_eq] at hy
    have hdiff : ∀ j : Fin n, |y j - z j| ≤ r := by
      intro j
      have hsq : (y j - z j) ^ 2 ≤ (y - z) ⬝ᵥ (y - z) := by
        rw [dotProduct]
        simpa [sq] using Finset.single_le_sum
          (f := fun k : Fin n ↦ (y k - z k) * (y k - z k))
          (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
      have hle : (y j - z j) ^ 2 ≤ r ^ 2 := le_trans hsq hy
      exact abs_le_of_sq_le_sq hle hr_pos.le
    have hAz : ∀ i : Fin m, (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i ≤ (b i : ℝ) := by
      intro i
      have hi := hAp i
      have hmul : (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i = (((A *ᵥ p) i : ℤ) : ℝ) / (d : ℝ) := by
        simp only [mulVec, dotProduct, Matrix.map_apply, z, Int.cast_sum, Int.cast_mul,
          Finset.sum_div, mul_div_assoc]
      rw [hmul, div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ))]
      have hi_r : (((A *ᵥ p) i : ℤ) : ℝ) ≤ ((d * b i : ℤ) : ℝ) := by
        simpa [Pi.smul_apply, smul_eq_mul] using (Int.cast_le (R := ℝ)).mpr hi
      simpa [Int.cast_mul, mul_comm] using hi_r
    have hz_bd : ∀ j : Fin n, |z j| ≤ ((2 ^ ep.kBit : ℕ) : ℝ) := by
      intro j
      have hpj : |p j| ≤ (2 ^ ep.kBit : ℕ) := le_trans (hp_bd j) (by exact_mod_cast hNsol.le)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp only [z]
      rw [abs_div, abs_of_pos (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ))]
      calc |(p j : ℝ)| / (d : ℝ) ≤ |(p j : ℝ)| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hd1
        _ = |(p j : ℝ)| := div_one _
        _ ≤ ((2 ^ ep.kBit : ℕ) : ℝ) := by exact_mod_cast hpj
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hAy : (A.map (Int.cast : ℤ → ℝ) *ᵥ y) i =
          (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i + (A.map (Int.cast : ℤ → ℝ) *ᵥ (y - z)) i := by
        have hvec : A.map (Int.cast : ℤ → ℝ) *ᵥ y =
            A.map (Int.cast : ℤ → ℝ) *ᵥ z + A.map (Int.cast : ℤ → ℝ) *ᵥ (y - z) := by
          rw [← Matrix.mulVec_add, add_sub_cancel]
        exact congrFun hvec i
      have hpert : (A.map (Int.cast : ℤ → ℝ) *ᵥ (y - z)) i ≤
          (1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ) := by
        have h1 : (A.map (Int.cast : ℤ → ℝ) *ᵥ (y - z)) i ≤ (n : ℝ) * (B : ℝ) * r := by
          rw [mulVec, dotProduct]
          calc ∑ j : Fin n, (A i j : ℝ) * (y j - z j)
              ≤ ∑ j : Fin n, |(A i j : ℝ) * (y j - z j)| :=
                Finset.sum_le_sum fun j _ ↦ le_abs_self _
            _ = ∑ j : Fin n, |(A i j : ℝ)| * |y j - z j| := by
                refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
            _ ≤ ∑ _j : Fin n, (B : ℝ) * r := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                exact mul_le_mul (by exact_mod_cast hA i j) (hdiff j) (abs_nonneg _)
                  (Nat.cast_nonneg B)
            _ = (n : ℝ) * (B : ℝ) * r := by simp [mul_assoc]
        have h2 : (n : ℝ) * (B : ℝ) * r ≤ (1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ) := by
          dsimp only [r]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have hnat : n * B * 2 ^ ep.epsBit ≤ 2 ^ ep.rInBit := by
            have hn_lt : n < 2 ^ (n + 1).size :=
              lt_of_le_of_lt (by omega) (Nat.lt_size_self (n + 1))
            have hB_lt : B < 2 ^ (B + 2).size :=
              lt_of_le_of_lt (by omega) (Nat.lt_size_self (B + 2))
            calc n * B * 2 ^ ep.epsBit
                ≤ 2 ^ (n + 1).size * 2 ^ (B + 2).size * 2 ^ ep.epsBit :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul hn_lt.le hB_lt.le)
              _ = 2 ^ ((n + 1).size + (B + 2).size + ep.epsBit) := by
                  rw [← pow_add, ← pow_add]
              _ ≤ 2 ^ ep.rInBit := by
                  dsimp only [ep, mkEllipParams]
                  exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast hnat
        exact le_trans h1 h2
      linarith [hAz i]
    · have hr1 : r ≤ 1 := by
        dsimp only [r]
        exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
      have htri : |y j| ≤ |z j| + |y j - z j| := by
        calc |y j| = |z j + (y j - z j)| := by ring_nf
          _ ≤ |z j| + |y j - z j| := abs_add_le _ _
      linarith [hz_bd j, hdiff j]

end PerturbationAndParams

section FixedPointKhachiyan

/-- Integer fixed-point state `(E_int, c_int, found)` representing `E = Q⁻¹ • E_int` and
`c = Q⁻¹ • c_int` for `Q = 2 ^ precBit`. -/
structure EllipIntState where
  /-- Scaled symmetric matrix `E_int` (as an `n × n` list of lists of integers). -/
  mat : List (List ℤ)
  /-- Scaled center vector `c_int` (as a length-`n` list of integers). -/
  center : List ℤ
  /-- Flag set to `true` once a point in `P_ε` has been found. -/
  found : Bool
  deriving DecidableEq, Repr

namespace EllipIntState

/-- Canonical binary encoding of `EllipIntState`. -/
enc_structure enc : EllipIntState where
  mat : (encList (encList encIntBin)), center : (encList encIntBin), found : encBool

end EllipIntState

/-- Precomputed integer parameters carried across fixed-point Khachiyan iterations. -/
structure KhachiyanCtx where
  /-- Underlying integer LP `A x ≤ b`. -/
  prog : IntLPIneq
  /-- Scaling denominator `Q = 2 ^ precBit`. -/
  scaleQ : ℕ
  /-- Scaled perturbation `Q_eps = 2 ^ (precBit - epsBit)`. -/
  scaleEps : ℕ
  /-- Scaled box bound `Q * (D + 1)`. -/
  boxBound : ℕ
  /-- Initial diagonal entry `R² * Q`. -/
  initDiag : ℕ
  deriving DecidableEq, Repr

namespace KhachiyanCtx

/-- Canonical binary encoding of `KhachiyanCtx`. -/
enc_structure enc : KhachiyanCtx where
  prog : IntLPIneq.enc, scaleQ : encNat, scaleEps : encNat, boxBound : encNat, initDiag : encNat

end KhachiyanCtx

/-- Unary power-of-two `2 ^ k` computed by iterated doubling. -/
def twoPowUnary (k : ℕ) : ℕ :=
  Nat.iterate (· * 2) k 1

theorem twoPowUnary_eq (k : ℕ) : twoPowUnary k = 2 ^ k := by
  unfold twoPowUnary
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]

/-- Build the `KhachiyanCtx` for an integer LP `P`. -/
@[expose] def mkKhachiyanCtx (P : IntLPIneq) : KhachiyanCtx :=
  let ep := mkEllipParams P.numRows P.numCols P.maxAbs
  let Q := twoPowUnary ep.precBit
  let Q_eps := twoPowUnary (ep.precBit - ep.epsBit)
  let D := twoPowUnary ep.kBit
  let R := twoPowUnary ep.rOutBit
  ⟨P, Q, Q_eps, Q * (D + 1), R * R * Q⟩

/-- The underlying LP of `mkKhachiyanCtx P` is `P`. -/
theorem mkKhachiyanCtx_prog (P : IntLPIneq) : (mkKhachiyanCtx P).prog = P := rfl

/-- Integer dot product of two length-`n` integer lists. -/
@[expose] def intDotList (n : ℕ) (u v : List ℤ) : ℤ :=
  ((List.range n).map fun j ↦ u.getD j 0 * v.getD j 0).sum

theorem intDotList_eq {n : ℕ} (u v : List ℤ) :
    intDotList n u v = (fun j : Fin n ↦ u.getD j.val 0) ⬝ᵥ (fun j : Fin n ↦ v.getD j.val 0) := by
  unfold intDotList
  have hofFn : ((List.range n).map fun j ↦ u.getD j 0 * v.getD j 0) =
      List.ofFn (fun j : Fin n ↦ u.getD j.val 0 * v.getD j.val 0) := by
    apply List.ext_getElem <;> simp
  rw [hofFn, List.sum_ofFn, dotProduct]

/-- Matrix-vector product `M *ᵥ v` for an `n × n` list matrix `M` and length-`n` list `v`. -/
@[expose] def intMatVecList (n : ℕ) (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  (List.range n).map fun i ↦ intDotList n (M.getD i []) v

/-- Entrywise evaluation of `intMatVecList n M v` at index `i : Fin n`. -/
theorem intMatVecList_getD {n : ℕ} (M : List (List ℤ)) (v : List ℤ) (i : Fin n) :
    (intMatVecList n M v).getD i.val 0 = intDotList n (M.getD i.val []) v := by
  simp [intMatVecList, List.getD_eq_getElem?_getD, i.isLt]

/-- Exact integer separation oracle for `P_ε` at scaled center `c_int`:
returns `none` if `c ∈ P_ε`, `some []` if a zero row violates `0 ≤ b_i + ε` (proving `P_ε = ∅`),
or `some a` with nonzero integer cut vector `a` separating `c` from `P_ε`. -/
@[expose] def intSeparate (ctx : KhachiyanCtx) (cInt : List ℤ) : Option (List ℤ) :=
  let m := ctx.prog.numRows
  let n := ctx.prog.numCols
  let Q : ℤ := (ctx.scaleQ : ℤ)
  let Qeps : ℤ := (ctx.scaleEps : ℤ)
  let Bbox : ℤ := (ctx.boxBound : ℤ)
  match (List.range m).find? fun i ↦
      decide (Q * ctx.prog.rhs.getD i 0 + Qeps < intDotList n (ctx.prog.rows.getD i []) cInt) with
  | some i =>
    let row := (List.range n).map fun j ↦ (ctx.prog.rows.getD i []).getD j 0
    if row.all fun z ↦ decide (z = 0) then some [] else some row
  | none =>
    match (List.range n).find? fun j ↦ decide (Bbox < cInt.getD j 0) with
    | some j => some ((List.range n).map fun k ↦ if k = j then (1 : ℤ) else 0)
    | none =>
      match (List.range n).find? fun j ↦ decide (cInt.getD j 0 < -Bbox) with
      | some j => some ((List.range n).map fun k ↦ if k = j then (-1 : ℤ) else 0)
      | none => none

/-- Initial fixed-point Khachiyan state: `E_int = (R² * Q) • I_n`, `c_int = 0`, `found = false`. -/
@[expose] def khachiyanInit (ctx : KhachiyanCtx) : EllipIntState :=
  let n := ctx.prog.numCols
  let d : ℤ := (ctx.initDiag : ℤ)
  let mat := (List.range n).map fun i ↦
    (List.range n).map fun j ↦ if i = j then d else 0
  let center := List.replicate n (0 : ℤ)
  ⟨mat, center, false⟩

/-- When `ctx.prog.numCols = 0`, the initial Khachiyan matrix is empty. -/
theorem khachiyanInit_mat_of_numCols_zero {ctx : KhachiyanCtx} (h : ctx.prog.numCols = 0) :
    (khachiyanInit ctx).mat = [] := by
  simp [khachiyanInit, h]

/-- When `ctx.prog.numCols = 0`, the initial Khachiyan center is empty. -/
theorem khachiyanInit_center_of_numCols_zero {ctx : KhachiyanCtx} (h : ctx.prog.numCols = 0) :
    (khachiyanInit ctx).center = [] := by
  simp [khachiyanInit, h]

/-- One fixed-point `2^p`-scaled Khachiyan ellipsoid iteration. -/
@[expose] def khachiyanStep (ctx : KhachiyanCtx) (st : EllipIntState) : EllipIntState :=
  if st.found then st
  else
    let n := ctx.prog.numCols
    match intSeparate ctx st.center with
    | none => { st with found := true }
    | some a =>
      if a.isEmpty then st
      else
        let gInt := intMatVecList n st.mat a
        let sInt := intDotList n a gInt
        if sInt ≤ 0 then st
        else
          let rInt : ℤ := ((sInt.toNat * ctx.scaleQ).sqrt : ℤ)
          if rInt ≤ 0 then st
          else
            let Q : ℤ := (ctx.scaleQ : ℤ)
            let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * rInt
            let cNext := (List.range n).map fun j ↦
              st.center.getD j 0 - (Q * gInt.getD j 0) / cDen
            let mNext :=
              if n = 1 then
                [[(9 * (st.mat.getD 0 []).getD 0 0) / 32]]
              else
                let nZ : ℤ := (n : ℤ)
                let cNum : ℤ := (4 * nZ * (nZ + 1) + 1) * nZ
                let den : ℤ := 4 * (nZ + 1) * (nZ * nZ - 1) * (nZ + 1) * sInt
                (List.range n).map fun i ↦
                  (List.range n).map fun j ↦
                    let entry := (st.mat.getD i []).getD j 0
                    let numer := cNum * ((nZ + 1) * sInt * entry -
                      2 * gInt.getD i 0 * gInt.getD j 0)
                    numer / den
            ⟨mNext, cNext, false⟩

/-- `khachiyanStep` leaves a state with `st.found = true` unchanged. -/
theorem khachiyanStep_of_found_true {ctx : KhachiyanCtx} {st : EllipIntState}
    (hf : st.found = true) : khachiyanStep ctx st = st := by
  simp [khachiyanStep, hf]

/-- `khachiyanStep` when `st.found = false` and separation finds no violated inequality. -/
theorem khachiyanStep_of_sep_none {ctx : KhachiyanCtx} {st : EllipIntState}
    (hf : st.found = false) (hsep : intSeparate ctx st.center = none) :
    khachiyanStep ctx st = { st with found := true } := by
  simp [khachiyanStep, hf, hsep]

/-- `khachiyanStep` when `st.found = false` and separation returns a cut vector `some a`. -/
theorem khachiyanStep_of_sep_some {ctx : KhachiyanCtx} {st : EllipIntState} {a : List ℤ}
    (hf : st.found = false) (hsep : intSeparate ctx st.center = some a) :
    khachiyanStep ctx st =
      if a.isEmpty then st
      else
        let n := ctx.prog.numCols
        let gInt := intMatVecList n st.mat a
        let sInt := intDotList n a gInt
        if sInt ≤ 0 then st
        else
          let rInt : ℤ := ((sInt.toNat * ctx.scaleQ).sqrt : ℤ)
          if rInt ≤ 0 then st
          else
            let Q : ℤ := (ctx.scaleQ : ℤ)
            let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * rInt
            let cNext := (List.range n).map fun j ↦
              st.center.getD j 0 - (Q * gInt.getD j 0) / cDen
            let mNext :=
              if n = 1 then
                [[(9 * (st.mat.getD 0 []).getD 0 0) / 32]]
              else
                let nZ : ℤ := (n : ℤ)
                let cNum : ℤ := (4 * nZ * (nZ + 1) + 1) * nZ
                let den : ℤ := 4 * (nZ + 1) * (nZ * nZ - 1) * (nZ + 1) * sInt
                (List.range n).map fun i ↦
                  (List.range n).map fun j ↦
                    let entry := (st.mat.getD i []).getD j 0
                    let numer := cNum * ((nZ + 1) * sInt * entry -
                      2 * gInt.getD i 0 * gInt.getD j 0)
                    numer / den
            ⟨mNext, cNext, false⟩ := by
  simp [khachiyanStep, hf, hsep]

/-- Fixed-point `2^p`-scaled Khachiyan feasibility decider for integer LP `A x ≤ b`. -/
@[expose] def lpFeasible (P : IntLPIneq) : Bool :=
  if P.numCols = 0 then
    (List.range P.numRows).all fun i ↦ decide (0 ≤ P.rhs.getD i 0)
  else
    let ep := mkEllipParams P.numRows P.numCols P.maxAbs
    let ctx := mkKhachiyanCtx P
    ((khachiyanStep ctx)^[ep.numIters] (khachiyanInit ctx)).found

/-- Evaluation of `lpFeasible` when `P.numCols = 0`. -/
theorem lpFeasible_of_numCols_eq_zero {P : IntLPIneq} (h : P.numCols = 0) :
    lpFeasible P = (List.range P.numRows).all fun i ↦ decide (0 ≤ P.rhs.getD i 0) := by
  simp [lpFeasible, h]

/-- Evaluation of `lpFeasible` when `P.numCols ≠ 0`. -/
theorem lpFeasible_of_numCols_ne_zero {P : IntLPIneq} (h : P.numCols ≠ 0) :
    lpFeasible P =
      ((khachiyanStep (mkKhachiyanCtx P))^[
        (mkEllipParams P.numRows P.numCols P.maxAbs).numIters]
        (khachiyanInit (mkKhachiyanCtx P))).found := by
  simp [lpFeasible, h]

/-- Matrix view of `st.mat` scaled by `Q⁻¹` in `ℝ^{n × n}`. -/
@[expose] noncomputable def stateMat (n Q : ℕ) (st : EllipIntState) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (((st.mat.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (Q : ℝ)

/-- Entrywise evaluation of `stateMat n Q st`. -/
theorem stateMat_apply (n Q : ℕ) (st : EllipIntState) (i j : Fin n) :
    stateMat n Q st i j = (((st.mat.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (Q : ℝ) := rfl

/-- Vector view of `st.center` scaled by `Q⁻¹` in `ℝ^n`. -/
@[expose] noncomputable def stateCenter (n Q : ℕ) (st : EllipIntState) : Fin n → ℝ :=
  fun j ↦ ((st.center.getD j.val 0 : ℤ) : ℝ) / (Q : ℝ)

/-- Entrywise evaluation of `stateCenter n Q st`. -/
theorem stateCenter_apply (n Q : ℕ) (st : EllipIntState) (j : Fin n) :
    stateCenter n Q st j = ((st.center.getD j.val 0 : ℤ) : ℝ) / (Q : ℝ) := rfl

/-- Euclidean integer division differs from exact real division by at most `1`. -/
theorem abs_ediv_sub_div_le_one (a d : ℤ) (hd : 0 < d) :
    |((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h0 : 0 ≤ a % d := Int.emod_nonneg a hd.ne'
  have hlt : a % d < d := Int.emod_lt_of_pos a hd
  have hdiff : ((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ) = -((a % d : ℤ) : ℝ) / (d : ℝ) := by
    have hEq : (a : ℝ) = (d : ℝ) * ((a / d : ℤ) : ℝ) + ((a % d : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod a d).symm
    field_simp
    linarith
  rw [hdiff, abs_div, abs_neg, abs_of_pos hd_r, abs_of_nonneg (by exact_mod_cast h0)]
  exact (div_le_one hd_r).mpr (by exact_mod_cast hlt.le)

/-- Elementary bound `n + 1 ≤ 2 ^ n`. -/
theorem nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    omega

/-- Geometric and bit-size invariant maintained by `khachiyanStep` across all `t ≤ ep.numIters`. -/
@[expose] def KhachiyanInv (P : IntLPIneq) (t : ℕ) (st : EllipIntState) : Prop :=
  let ep := mkEllipParams P.numRows P.numCols P.maxAbs
  let Q := 2 ^ ep.precBit
  let R : ℝ := ((2 ^ ep.rOutBit : ℕ) : ℝ)
  let E := stateMat P.numCols Q st
  let c := stateCenter P.numCols Q st
  st.mat.length = P.numCols ∧
  (∀ row ∈ st.mat, row.length = P.numCols) ∧
  st.center.length = P.numCols ∧
  (∀ i j : Fin P.numCols, (st.mat.getD i.val []).getD j.val 0 =
    (st.mat.getD j.val []).getD i.val 0) ∧
  (∀ i j : Fin P.numCols, ((st.mat.getD i.val []).getD j.val 0).natAbs ≤
    2 ^ (ep.precBit + 2 * ep.rOutBit + 2 * t)) ∧
  (∀ j : Fin P.numCols, (st.center.getD j.val 0).natAbs ≤
    2 ^ (ep.precBit + ep.rOutBit + t + 3)) ∧
  (st.found = true → (perturbedPolytope P.toMatrix P.toRhs ep).Nonempty) ∧
  (st.found = false →
    perturbedPolytope P.toMatrix P.toRhs ep ⊆ Matrix.ellipsoid E c ∧
    (E - (R ^ 2 / (8 : ℝ) ^ t) • (1 : Matrix (Fin P.numCols) (Fin P.numCols) ℝ)).PosSemidef ∧
    ((R ^ 2 * (4 : ℝ) ^ t) • (1 : Matrix (Fin P.numCols) (Fin P.numCols) ℝ) - E).PosSemidef ∧
    ((perturbedPolytope P.toMatrix P.toRhs ep).Nonempty →
      volume (Matrix.ellipsoid E c) ≤
        ENNReal.ofReal (Real.exp (-(t : ℝ) / (4 * ((P.numCols : ℝ) + 1)))) *
          volume (Matrix.ellipsoid ((R ^ 2) •
            (1 : Matrix (Fin P.numCols) (Fin P.numCols) ℝ)) 0)))

/-- Initial state `khachiyanInit` satisfies `KhachiyanInv P 0`. -/
theorem khachiyanInv_init (P : IntLPIneq) :
    KhachiyanInv P 0 (khachiyanInit (mkKhachiyanCtx P)) := by
  unfold KhachiyanInv
  dsimp only
  set ep := mkEllipParams P.numRows P.numCols P.maxAbs
  set Q := 2 ^ ep.precBit
  set R : ℝ := ((2 ^ ep.rOutBit : ℕ) : ℝ)
  set ctx := mkKhachiyanCtx P
  have hctx_p : ctx.prog = P := rfl
  have hQ_eq : ctx.scaleQ = Q := twoPowUnary_eq ep.precBit
  have hdiag_eq : ctx.initDiag = (2 ^ ep.rOutBit) ^ 2 * Q := by
    dsimp only [ctx, mkKhachiyanCtx]
    rw [twoPowUnary_eq, twoPowUnary_eq, sq]
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hmat_entry : ∀ i j : Fin P.numCols,
      ((khachiyanInit ctx).mat.getD i.val []).getD j.val 0 =
        if i = j then (ctx.initDiag : ℤ) else 0 := by
    intro i j
    simp only [khachiyanInit, hctx_p, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
      List.getElem?_range j.isLt]
    by_cases hij : i.val = j.val
    · have : i = j := Fin.ext hij
      simp [this]
    · have : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
      simp [this, hij]
  have hE_eq : stateMat P.numCols Q (khachiyanInit ctx) =
      (R ^ 2) • (1 : Matrix (Fin P.numCols) (Fin P.numCols) ℝ) := by
    ext i j
    simp only [stateMat, hmat_entry i j, hdiag_eq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, R]
      push_cast
      field_simp
    · simp [hij]
  have hc_eq : stateCenter P.numCols Q (khachiyanInit ctx) = 0 := by
    ext j
    simp only [stateCenter, khachiyanInit, hctx_p, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, j.isLt, ↓reduceIte, Option.getD_some, Int.cast_zero, zero_div,
      Pi.zero_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [khachiyanInit, hctx_p]
  · intro row hrow
    simp only [khachiyanInit, hctx_p, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨_, _, rfl⟩
    simp
  · simp [khachiyanInit, hctx_p]
  · intro i j
    rw [hmat_entry i j, hmat_entry j i]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  · intro i j
    rw [hmat_entry i j]
    split_ifs
    · rw [Int.natAbs_natCast, hdiag_eq]
      have : (2 ^ ep.rOutBit) ^ 2 * 2 ^ ep.precBit = 2 ^ (ep.precBit + 2 * ep.rOutBit + 2 * 0) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [this]
    · simp
  · intro j
    simp [khachiyanInit, hctx_p, List.getD_eq_getElem?_getD, j.isLt]
  · intro h; simp [khachiyanInit] at h
  · intro _
    rw [hE_eq, hc_eq]
    refine ⟨(perturbedPolytope_balls P.abs_toMatrix_le_maxAbs P.abs_toRhs_le_maxAbs).1, ?_, ?_, ?_⟩
    · simp only [pow_zero, div_one, sub_self]
      exact Matrix.PosSemidef.zero
    · simp only [pow_zero, mul_one, sub_self]
      exact Matrix.PosSemidef.zero
    · intro _; simp

/-- Exact geometric meaning of `intSeparate ctx st.center`. -/
theorem intSeparate_spec (P : IntLPIneq) (st : EllipIntState) :
    let ep := mkEllipParams P.numRows P.numCols P.maxAbs
    let ctx := mkKhachiyanCtx P
    let Q := 2 ^ ep.precBit
    let c := stateCenter P.numCols Q st
    match intSeparate ctx st.center with
    | none => c ∈ perturbedPolytope P.toMatrix P.toRhs ep
    | some a =>
      if a.isEmpty then perturbedPolytope P.toMatrix P.toRhs ep = ∅
      else
        a.length = P.numCols ∧
        let av : Fin P.numCols → ℝ := fun j ↦ (a.getD j.val 0 : ℝ)
        av ≠ 0 ∧ (∀ j : Fin P.numCols, |a.getD j.val 0| ≤ (max P.maxAbs 1 : ℤ)) ∧
        ∀ x ∈ perturbedPolytope P.toMatrix P.toRhs ep, av ⬝ᵥ x < av ⬝ᵥ c := by
  intro ep ctx Q c
  have hctx_p : ctx.prog = P := rfl
  have hQ_eq : ctx.scaleQ = Q := twoPowUnary_eq ep.precBit
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQeps_eq : (ctx.scaleEps : ℝ) / (Q : ℝ) = (1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ) := by
    have hle : ep.epsBit ≤ ep.precBit := by
      dsimp only [ep, mkEllipParams]; omega
    dsimp only [ctx, mkKhachiyanCtx]
    rw [twoPowUnary_eq]
    have hsplit : 2 ^ ep.precBit = 2 ^ (ep.precBit - ep.epsBit) * 2 ^ ep.epsBit := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hsplit_r : (Q : ℝ) = ((2 ^ (ep.precBit - ep.epsBit) : ℕ) : ℝ) *
        ((2 ^ ep.epsBit : ℕ) : ℝ) := by exact_mod_cast hsplit
    rw [hsplit_r]
    dsimp only [ep]
    field_simp
  have hBbox_eq : (ctx.boxBound : ℝ) / (Q : ℝ) = ((2 ^ ep.kBit : ℕ) : ℝ) + 1 := by
    dsimp only [ctx, mkKhachiyanCtx, Q]
    rw [twoPowUnary_eq, twoPowUnary_eq]
    dsimp only [ep]
    push_cast
    field_simp
  have hrow_lt_iff : ∀ i : Fin P.numRows,
      (ctx.scaleQ : ℤ) * P.rhs.getD i.val 0 + (ctx.scaleEps : ℤ) <
        intDotList P.numCols (P.rows.getD i.val []) st.center ↔
      (P.toRhs i : ℝ) + (1 : ℝ) / ((2 ^ ep.epsBit : ℕ) : ℝ) <
        (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ c) i := by
    intro i
    have hdot : (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ c) i =
        ((intDotList P.numCols (P.rows.getD i.val []) st.center : ℤ) : ℝ) / (Q : ℝ) := by
      rw [intDotList_eq, mulVec, dotProduct, dotProduct]
      simp only [IntLPIneq.toMatrix, Matrix.map_apply, c, stateCenter, Int.cast_sum, Int.cast_mul,
        Finset.sum_div, mul_div_assoc]
    rw [hdot, ← hQeps_eq, ← mul_div_cancel_right₀ (P.toRhs i : ℝ) hQ_pos.ne',
      ← add_div, div_lt_div_iff_of_pos_right hQ_pos, hQ_eq]
    have : ((P.toRhs i : ℝ) * (Q : ℝ) + (ctx.scaleEps : ℝ)) =
        (((Q : ℤ) * P.rhs.getD i.val 0 + (ctx.scaleEps : ℤ) : ℤ) : ℝ) := by
      simp [IntLPIneq.toRhs, mul_comm]
    rw [this, Int.cast_lt]
  have hbox_hi_iff : ∀ j : Fin P.numCols,
      (ctx.boxBound : ℤ) < st.center.getD j.val 0 ↔
      ((2 ^ ep.kBit : ℕ) : ℝ) + 1 < c j := by
    intro j
    rw [← hBbox_eq]
    dsimp only [c, stateCenter]
    rw [div_lt_div_iff_of_pos_right hQ_pos]
    exact_mod_cast Iff.rfl
  have hbox_lo_iff : ∀ j : Fin P.numCols,
      st.center.getD j.val 0 < -(ctx.boxBound : ℤ) ↔
      c j < -(((2 ^ ep.kBit : ℕ) : ℝ) + 1) := by
    intro j
    rw [← hBbox_eq, ← neg_div]
    dsimp only [c, stateCenter]
    rw [div_lt_div_iff_of_pos_right hQ_pos]
    exact_mod_cast Iff.rfl
  unfold intSeparate
  simp only [hctx_p]
  cases h1 : (List.range P.numRows).find? fun i ↦
      decide ((ctx.scaleQ : ℤ) * P.rhs.getD i 0 + (ctx.scaleEps : ℤ) <
        intDotList P.numCols (P.rows.getD i []) st.center) with
  | some i =>
    have hi_mem := List.mem_of_find?_eq_some h1
    have hi_lt : i < P.numRows := List.mem_range.mp hi_mem
    have hi_sat : (ctx.scaleQ : ℤ) * P.rhs.getD i 0 + (ctx.scaleEps : ℤ) <
        intDotList P.numCols (P.rows.getD i []) st.center := by
      simpa using List.find?_some h1
    have hi_real := (hrow_lt_iff ⟨i, hi_lt⟩).mp hi_sat
    dsimp only
    set row := (List.range P.numCols).map fun j ↦ (P.rows.getD i []).getD j 0
    have hrow_getD : ∀ j : Fin P.numCols, row.getD j.val 0 = P.toMatrix ⟨i, hi_lt⟩ j := by
      intro j
      simp [row, IntLPIneq.toMatrix, List.getD_eq_getElem?_getD, j.isLt]
    by_cases hall : (row.all fun z ↦ decide (z = 0)) = true
    · simp only [hall, ↓reduceIte, List.isEmpty_nil]
      have hzero : ∀ j : Fin P.numCols, P.toMatrix ⟨i, hi_lt⟩ j = 0 := by
        intro j
        rw [← hrow_getD j]
        have hmem : row.getD j.val 0 ∈ row := by
          rw [hrow_getD j]
          exact List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
        simpa using List.all_eq_true.mp hall _ hmem
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx_i := hx.1 ⟨i, hi_lt⟩
      have hAx0 : (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) ⟨i, hi_lt⟩ = 0 := by
        simp [mulVec, dotProduct, hzero]
      have hAc0 : (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ c) ⟨i, hi_lt⟩ = 0 := by
        simp [mulVec, dotProduct, hzero]
      linarith
    · have hne_empty : row.isEmpty = false := by
        cases hrow_eq : row with
        | nil => simp [hrow_eq] at hall
        | cons _ _ => rfl
      simp only [hall, Bool.false_eq_true, ↓reduceIte, hne_empty]
      refine ⟨by simp [row], ?_, ?_, ?_⟩
      · intro h0
        apply hall
        rw [List.all_eq_true]
        intro z hz
        simp only [row, List.mem_map, List.mem_range] at hz
        rcases hz with ⟨j, hj, rfl⟩
        have hcj := congrFun h0 ⟨j, hj⟩
        simp only [Pi.zero_apply, hrow_getD ⟨j, hj⟩, IntLPIneq.toMatrix, Int.cast_eq_zero] at hcj
        exact decide_eq_true hcj
      · intro j
        rw [hrow_getD j]
        exact le_trans (P.abs_toMatrix_le_maxAbs ⟨i, hi_lt⟩ j) (by exact_mod_cast le_max_left _ _)
      · intro x hx
        have hdot_x : (fun j : Fin P.numCols ↦ (row.getD j.val 0 : ℝ)) ⬝ᵥ x =
            (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) ⟨i, hi_lt⟩ := by
          simp only [mulVec, dotProduct, Matrix.map_apply, hrow_getD]
        have hdot_c : (fun j : Fin P.numCols ↦ (row.getD j.val 0 : ℝ)) ⬝ᵥ c =
            (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ c) ⟨i, hi_lt⟩ := by
          simp only [mulVec, dotProduct, Matrix.map_apply, hrow_getD]
        rw [hdot_x, hdot_c]
        exact lt_of_le_of_lt (hx.1 ⟨i, hi_lt⟩) hi_real
  | none =>
    dsimp only
    cases h2 : (List.range P.numCols).find? fun j ↦
        decide ((ctx.boxBound : ℤ) < st.center.getD j 0) with
    | some j =>
      have hj_lt : j < P.numCols := List.mem_range.mp (List.mem_of_find?_eq_some h2)
      have hj_sat : (ctx.boxBound : ℤ) < st.center.getD j 0 := by simpa using List.find?_some h2
      have hj_real := (hbox_hi_iff ⟨j, hj_lt⟩).mp hj_sat
      dsimp only
      set ej := (List.range P.numCols).map fun k ↦ if k = j then (1 : ℤ) else 0
      have hne : ej.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        exact ⟨1, List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, by simp⟩⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hej : ∀ k : Fin P.numCols, ej.getD k.val 0 = if k = ⟨j, hj_lt⟩ then (1 : ℤ) else 0 := by
        intro k
        simp only [ej, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range k.isLt, Option.map_some, Option.getD_some]
        by_cases hkj : k.val = j
        · have : k = ⟨j, hj_lt⟩ := Fin.ext hkj
          simp [this]
        · have : k ≠ ⟨j, hj_lt⟩ := fun h ↦ hkj (congrArg Fin.val h)
          simp [this, hkj]
      refine ⟨by simp [ej], ?_, ?_, ?_⟩
      · intro h0
        have := congrFun h0 ⟨j, hj_lt⟩
        simp only [Pi.zero_apply, hej ⟨j, hj_lt⟩, ↓reduceIte, Int.cast_one, one_ne_zero] at this
      · intro k
        rw [hej k]
        split_ifs
        · exact_mod_cast le_max_right P.maxAbs 1
        · positivity
      · intro x hx
        have hdot : ∀ v : Fin P.numCols → ℝ,
            (fun k : Fin P.numCols ↦ (ej.getD k.val 0 : ℝ)) ⬝ᵥ v = v ⟨j, hj_lt⟩ := by
          intro v
          simp only [dotProduct, hej]
          simp
        rw [hdot x, hdot c]
        exact lt_of_le_of_lt ((abs_le.mp (hx.2 ⟨j, hj_lt⟩)).2) hj_real
    | none =>
      dsimp only
      cases h3 : (List.range P.numCols).find? fun j ↦
          decide (st.center.getD j 0 < -(ctx.boxBound : ℤ)) with
      | some j =>
        have hj_lt : j < P.numCols := List.mem_range.mp (List.mem_of_find?_eq_some h3)
        have hj_sat : st.center.getD j 0 < -(ctx.boxBound : ℤ) := by
          simpa using List.find?_some h3
        have hj_real := (hbox_lo_iff ⟨j, hj_lt⟩).mp hj_sat
        dsimp only
        set ej := (List.range P.numCols).map fun k ↦ if k = j then (-1 : ℤ) else 0
        have hne : ej.isEmpty = false := by
          rw [List.isEmpty_eq_false_iff_exists_mem]
          exact ⟨-1, List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, by simp⟩⟩
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hej : ∀ k : Fin P.numCols,
            ej.getD k.val 0 = if k = ⟨j, hj_lt⟩ then (-1 : ℤ) else 0 := by
          intro k
          simp only [ej, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range k.isLt, Option.map_some, Option.getD_some]
          by_cases hkj : k.val = j
          · have : k = ⟨j, hj_lt⟩ := Fin.ext hkj
            simp [this]
          · have : k ≠ ⟨j, hj_lt⟩ := fun h ↦ hkj (congrArg Fin.val h)
            simp [this, hkj]
        refine ⟨by simp [ej], ?_, ?_, ?_⟩
        · intro h0
          have := congrFun h0 ⟨j, hj_lt⟩
          simp only [Pi.zero_apply, hej ⟨j, hj_lt⟩, ↓reduceIte, Int.cast_neg, Int.cast_one,
            neg_eq_zero, one_ne_zero] at this
        · intro k
          rw [hej k]
          split_ifs
          · simp
          · positivity
        · intro x hx
          have hdot : ∀ v : Fin P.numCols → ℝ,
              (fun k : Fin P.numCols ↦ (ej.getD k.val 0 : ℝ)) ⬝ᵥ v = -v ⟨j, hj_lt⟩ := by
            intro v
            simp only [dotProduct, hej]
            simp
          rw [hdot x, hdot c]
          linarith [(abs_le.mp (hx.2 ⟨j, hj_lt⟩)).1]
      | none =>
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · have hi := List.find?_eq_none.mp h1 i.val (List.mem_range.mpr i.isLt)
          have hle : ¬ ((ctx.scaleQ : ℤ) * P.rhs.getD i.val 0 + (ctx.scaleEps : ℤ) <
              intDotList P.numCols (P.rows.getD i.val []) st.center) := by
            simpa using hi
          exact not_lt.mp (mt (hrow_lt_iff i).mpr hle)
        · have hj1 := List.find?_eq_none.mp h2 j.val (List.mem_range.mpr j.isLt)
          have hj2 := List.find?_eq_none.mp h3 j.val (List.mem_range.mpr j.isLt)
          have hhi : ¬ ((ctx.boxBound : ℤ) < st.center.getD j.val 0) := by simpa using hj1
          have hlo : ¬ (st.center.getD j.val 0 < -(ctx.boxBound : ℤ)) := by simpa using hj2
          rw [abs_le]
          exact ⟨not_lt.mp (mt (hbox_lo_iff j).mpr hlo), not_lt.mp (mt (hbox_hi_iff j).mpr hhi)⟩

end FixedPointKhachiyan

end Papers.arxiv_2409_03681
