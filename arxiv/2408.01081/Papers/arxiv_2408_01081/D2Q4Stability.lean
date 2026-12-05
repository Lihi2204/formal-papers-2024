module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Boolakee, Martin Geier, Laura De
   Lorenzis, "Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet
   boundary conditions", arXiv:2408.01081, https://arxiv.org/abs/2408.01081, DOI:
   https://doi.org/10.1016/j.cma.2024.117469. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Prestability
public import Papers.arxiv_2408_01081.VectorialLBM

/-!
# Stability of the D2Q4⁵ Vectorial Lattice Boltzmann Method

standard Lean axioms formalization of Section 5 (`\label{sec:stability}`) of Oliver Boolakee,
Martin Geier, and Laura De Lorenzis, *Lattice Boltzmann for linear elastodynamics: periodic problems
and Dirichlet boundary conditions* (`arXiv:2408.01081`) for homogeneous periodic and Dirichlet
evolution.

## Main declarations

- Matrix collision operators and symmetrizer (`Elastodynamics`): `d2q4EquilBlock`,
  `d2q4EquilMatrix`, `d2q4CollisionMatrix`, `d2q4Symmetrizer`, `isSymm_d2q4EquilBlock`,
  `isHermitian_d2q4EquilBlock`, `sum_d2q4EquilBlock_eq_one`, `d2q4EquilMatrix_mul_self`,
  `spectrum_d2q4EquilMatrix`, `spectrum_d2q4CollisionMatrix`,
  `d2q4EquilBlock_toEuclideanLin_eq_equilPop`, `d2q4CollisionStep_eq_elastoCollision`, and
  `bcReflectMat_conj_d2q4EquilBlock`.
- Sub-characteristic CFL equivalence and pre-stability (`Elastodynamics`):
  `forall_posDef_d2q4EquilBlock_iff`, `d2q4_exists_prestability_weight`,
  `d2q4_isPrestable_of_cfl`, `posDef_d2q4Symmetrizer`, `isSymm_d2q4Symmetrizer_mul_equilMatrix`,
  `d2q4Symmetrizer_mul_collisionMatrix`, and `d2q4_parity_congruence`.
- Periodic and homogeneous Dirichlet stability (`Elastodynamics`): `periodicShift`,
  `periodicStreamEquiv`, `periodicStream`, `periodicElastoStep`,
  `periodicElastoStep_weightedGridNorm_le`, `periodicElastoStep_weightedGridNorm_eq`,
  `dbcBoxStream`, `dbcElastoHomogStep`, `dbcElastoForcedStep`, `dbcElastoForcedStep_zero_zero`,
  `dbcElastoHomogStep_weightedGridNorm_le`, and `dbcElastoHomogStep_weightedGridNorm_eq`.

## Source correspondence

- `main.tex`, Section `\label{sec:stability}`:
  - `\label{eq:collision_vector}`, `\label{eq:stability_linear}`: `d2q4EquilBlock`,
    `d2q4EquilMatrix`, `d2q4CollisionMatrix`, `isSymm_d2q4EquilBlock`, `sum_d2q4EquilBlock_eq_one`,
    `d2q4EquilMatrix_mul_self`, `spectrum_d2q4EquilMatrix`, `spectrum_d2q4CollisionMatrix`,
    `d2q4EquilBlock_toEuclideanLin_eq_equilPop`, `d2q4CollisionStep_eq_elastoCollision`.
  - `\label{def:prestability}`, `\label{def:grid_norm}`, `\label{lem:1}`,
    `\label{eq:def_symmetrizer}`, `\label{eq:stab_cond}`: `d2q4Symmetrizer`,
    `forall_posDef_d2q4EquilBlock_iff`, `d2q4_exists_prestability_weight`,
    `d2q4_isPrestable_of_cfl`, `posDef_d2q4Symmetrizer`,
    `isSymm_d2q4Symmetrizer_mul_equilMatrix`, `d2q4Symmetrizer_mul_collisionMatrix`.
  - `\label{prop:stab_periodic}`: `periodicShift`, `periodicStreamEquiv`, `periodicStream`,
    `periodicElastoStep`, `periodicElastoStep_weightedGridNorm_le`,
    `periodicElastoStep_weightedGridNorm_eq`.
  - `\label{prop:stability_dbc}`: `bcReflectMat_conj_d2q4EquilBlock`, `d2q4_parity_congruence`,
    `dbcBoxStream`, `dbcElastoHomogStep`, `dbcElastoForcedStep`,
    `dbcElastoHomogStep_weightedGridNorm_le`, `dbcElastoHomogStep_weightedGridNorm_eq`.

## Formalization notes

- Weighted `L^2` grid norms depend only on the Gram product `Pᵀ * P = d2q4Symmetrizer cK cMu c`;
  existence of an invertible pre-stability factor `P` with `Pᵀ * P = d2q4Symmetrizer cK cMu c`
  is supplied by `d2q4_exists_prestability_weight`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01081.Elastodynamics

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. D2Q4⁵ Matrix Collision Operators and Symmetrizer -/

noncomputable section CollisionOperators

/-- Direction-indexed `5 × 5` equilibrium block matrix
`g_d = (1 / 4) I_5 + (1 / (2 c)) (i A_x + j A_y)` of the D2Q4⁵ scheme. -/
def d2q4EquilBlock (cK cMu c : ℝ) (d : VelDir) : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 4 : ℝ) • 1 +
    (1 / (2 * c)) • ((d.ix : ℝ) • fluxMatX cK cMu + (d.jy : ℝ) • fluxMatY cK cMu)

/-- Unfolded definition of `d2q4EquilBlock`. -/
theorem d2q4EquilBlock_def (cK cMu c : ℝ) (d : VelDir) :
    d2q4EquilBlock cK cMu c d = (1 / 4 : ℝ) • 1 +
      (1 / (2 * c)) • ((d.ix : ℝ) • fluxMatX cK cMu + (d.jy : ℝ) • fluxMatY cK cMu) := rfl

@[simp, grind =]
theorem d2q4EquilBlock_apply (cK cMu c : ℝ) (d : VelDir) (i j : Fin 5) :
    d2q4EquilBlock cK cMu c d i j = (1 / 4 : ℝ) * (if i = j then 1 else 0) +
      (1 / (2 * c)) * ((d.ix : ℝ) * fluxMatX cK cMu i j + (d.jy : ℝ) * fluxMatY cK cMu i j) := by
  simp [d2q4EquilBlock_def, Matrix.one_apply]; ring

/-- Full `20 × 20` equilibrium projector matrix `G = equilProj (d2q4EquilBlock cK cMu c)`. -/
def d2q4EquilMatrix (cK cMu c : ℝ) : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ :=
  Matrix.equilProj (d2q4EquilBlock cK cMu c)

/-- Unfolded definition of `d2q4EquilMatrix`. -/
theorem d2q4EquilMatrix_def (cK cMu c : ℝ) :
    d2q4EquilMatrix cK cMu c = Matrix.equilProj (d2q4EquilBlock cK cMu c) := rfl

@[simp, grind =]
theorem d2q4EquilMatrix_apply (cK cMu c : ℝ) (p q : Fin 5 × VelDir) :
    d2q4EquilMatrix cK cMu c p q = d2q4EquilBlock cK cMu c p.2 p.1 q.1 := by
  rw [d2q4EquilMatrix_def, Matrix.equilProj_apply]

/-- Homogeneous BGK collision matrix `J = ω (G - I_20)` for the D2Q4⁵ scheme. -/
def d2q4CollisionMatrix (cK cMu c ω : ℝ) : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ :=
  ω • (d2q4EquilMatrix cK cMu c - 1)

/-- Unfolded definition of `d2q4CollisionMatrix`. -/
theorem d2q4CollisionMatrix_def (cK cMu c ω : ℝ) :
    d2q4CollisionMatrix cK cMu c ω = ω • (d2q4EquilMatrix cK cMu c - 1) := rfl

@[simp, grind =]
theorem d2q4CollisionMatrix_apply (cK cMu c ω : ℝ) (p q : Fin 5 × VelDir) :
    d2q4CollisionMatrix cK cMu c ω p q =
      ω * (d2q4EquilBlock cK cMu c p.2 p.1 q.1 - if p = q then 1 else 0) := by
  simp [d2q4CollisionMatrix_def, Matrix.one_apply]

/-- Block-diagonal symmetrizer `K = blockDiagonal (fun d ↦ (d2q4EquilBlock cK cMu c d)⁻¹)`. -/
def d2q4Symmetrizer (cK cMu c : ℝ) : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ :=
  Matrix.blockDiagonal fun d ↦ (d2q4EquilBlock cK cMu c d)⁻¹

/-- Unfolded definition of `d2q4Symmetrizer`. -/
theorem d2q4Symmetrizer_def (cK cMu c : ℝ) :
    d2q4Symmetrizer cK cMu c = Matrix.blockDiagonal fun d ↦ (d2q4EquilBlock cK cMu c d)⁻¹ := rfl

@[simp, grind =]
theorem d2q4Symmetrizer_apply (cK cMu c : ℝ) (p q : Fin 5 × VelDir) :
    d2q4Symmetrizer cK cMu c p q =
      if p.2 = q.2 then (d2q4EquilBlock cK cMu c p.2)⁻¹ p.1 q.1 else 0 := by
  rw [d2q4Symmetrizer_def]
  exact Matrix.blockDiagonal_apply (fun d ↦ (d2q4EquilBlock cK cMu c d)⁻¹) p q

/-- Symmetry of each `5 × 5` equilibrium block `d2q4EquilBlock`. -/
theorem isSymm_d2q4EquilBlock (cK cMu c : ℝ) (d : VelDir) :
    (d2q4EquilBlock cK cMu c d).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, d2q4EquilBlock_apply, eq_comm]
  rw [(isSymm_fluxMatX cK cMu).apply i j, (isSymm_fluxMatY cK cMu).apply i j]

/-- Real Hermiticity of each `5 × 5` equilibrium block `d2q4EquilBlock`. -/
theorem isHermitian_d2q4EquilBlock (cK cMu c : ℝ) (d : VelDir) :
    (d2q4EquilBlock cK cMu c d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_d2q4EquilBlock cK cMu c d)

/-- Zeroth-order moment consistency: the four equilibrium blocks sum to the identity `I_5`. -/
theorem sum_d2q4EquilBlock_eq_one (cK cMu c : ℝ) :
    ∑ d : VelDir, d2q4EquilBlock cK cMu c d = 1 := by
  rw [sum_velDir]
  ext i j
  simp only [Matrix.add_apply, d2q4EquilBlock_apply, Matrix.one_apply,
    VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY,
    VelDir.jy_posX, VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY,
    Int.cast_one, Int.cast_zero, Int.cast_neg]
  ring

/-- Idempotence `G * G = G` of `d2q4EquilMatrix`. -/
theorem d2q4EquilMatrix_mul_self (cK cMu c : ℝ) :
    d2q4EquilMatrix cK cMu c * d2q4EquilMatrix cK cMu c = d2q4EquilMatrix cK cMu c := by
  rw [d2q4EquilMatrix_def]
  exact Matrix.equilProj_mul_equilProj_of_sum_eq_one (sum_d2q4EquilBlock_eq_one cK cMu c)

private lemma not_isUnit_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {v : ι → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = 0) : ¬ IsUnit A := by
  intro hA
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hv0 : v = 0 := by
    calc v = (A⁻¹ * A) *ᵥ v := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v A⁻¹ A).symm
      _ = 0 := by rw [hAv, Matrix.mulVec_zero]
  exact hv hv0

/-- Real spectrum of the equilibrium projector matrix: `spec(G) = {0, 1}`. -/
theorem spectrum_d2q4EquilMatrix (cK cMu c : ℝ) :
    spectrum ℝ (d2q4EquilMatrix cK cMu c) = {0, 1} := by
  let G := d2q4EquilMatrix cK cMu c
  have hG : G * G = G := d2q4EquilMatrix_mul_self cK cMu c
  ext μ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hnot
    by_contra hne
    push Not at hne
    rcases hne with ⟨h0, h1⟩
    let a : ℝ := μ⁻¹
    let b : ℝ := (μ * (μ - 1))⁻¹
    let X : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ := μ • 1 - G
    let Y : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ := a • 1 + b • G
    have hma : μ * a = 1 := mul_inv_cancel₀ h0
    have hmb : μ * b = a + b := by
      dsimp only [a, b]; have := sub_ne_zero.mpr h1; field_simp; ring
    have hXY : X * Y = 1 := by
      calc X * Y = μ • (a • 1 + b • G) - (a • G + b • (G * G)) := by
            simp only [X, Y]; rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
              Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
        _ = (μ * a) • 1 + (μ * b) • G - (a • G + b • G) := by
            rw [smul_add, smul_smul, smul_smul, hG]
        _ = 1 := by rw [hma, one_smul, hmb, add_smul]; abel
    have hYX : Y * X = 1 := by
      calc Y * X = a • (μ • 1 - G) + b • (μ • G - G * G) := by
            simp only [X, Y]; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
              Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        _ = (a * μ) • 1 - a • G + ((b * μ) • G - b • G) := by
            rw [smul_sub, smul_sub, smul_smul, smul_smul, hG]
        _ = 1 := by
            rw [mul_comm a μ, hma, one_smul, mul_comm b μ, hmb, add_smul]; abel
    exact hnot ⟨⟨X, Y, hXY, hYX⟩, rfl⟩
  · rintro (rfl | rfl)
    · let w : Fin 5 × VelDir → ℝ := fun kd ↦ if kd.1 = 0 then (kd.2.ix : ℝ) else 0
      have hw_ne : w ≠ 0 := fun h0 ↦ by have h := congrFun h0 (0, .posX); simp [w] at h
      have hw0 : ((0 : ℝ) • (1 : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ) - G) *ᵥ w = 0 := by
        rw [zero_smul, zero_sub, Matrix.neg_mulVec, neg_eq_zero]; ext ⟨i, d⟩
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, G,
          d2q4EquilMatrix_apply, Fin.sum_univ_five, sum_velDir, Pi.zero_apply, w, ↓reduceIte,
          Fin.reduceEq, VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY,
          Int.cast_one, Int.cast_zero, Int.cast_neg]
        ring
      exact not_isUnit_of_mulVec_eq_zero hw_ne hw0
    · let v : Fin 5 × VelDir → ℝ := fun kd ↦ d2q4EquilBlock cK cMu c kd.2 kd.1 0
      have hsum_v : ∀ i' : Fin 5, ∑ d' : VelDir, v (i', d') = if i' = 0 then 1 else 0 :=
        fun i' ↦ by
          simpa [Matrix.sum_apply, Matrix.one_apply, v] using
            congrFun (congrFun (sum_d2q4EquilBlock_eq_one cK cMu c) i') 0
      have hv_ne : v ≠ 0 := fun h0 ↦ by have h := hsum_v 0; simp [h0] at h
      have hv0 : ((1 : ℝ) • (1 : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ) - G) *ᵥ v = 0 := by
        rw [one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]; ext ⟨i, d⟩
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, G, d2q4EquilMatrix_apply]
        have hfac : (∑ i' : Fin 5, ∑ d' : VelDir, d2q4EquilBlock cK cMu c d i i' * v (i', d')) =
            ∑ i' : Fin 5, d2q4EquilBlock cK cMu c d i i' * (if i' = 0 then 1 else 0) := by
          refine Finset.sum_congr rfl fun i' _ ↦ ?_; rw [← Finset.mul_sum, hsum_v i']
        rw [hfac, Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb]) (by simp)]; simp [v]
      exact not_isUnit_of_mulVec_eq_zero hv_ne hv0

/-- Real spectrum of the BGK collision matrix: `spec(J) = {-ω, 0}`. -/
theorem spectrum_d2q4CollisionMatrix (cK cMu c ω : ℝ) :
    spectrum ℝ (d2q4CollisionMatrix cK cMu c ω) = {-ω, 0} := by
  by_cases hω : ω = 0
  · subst hω; ext μ
    simp only [d2q4CollisionMatrix_def, zero_smul, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      sub_zero, neg_zero, Set.mem_insert_iff, Set.mem_singleton_iff, or_self]
    constructor
    · intro hnot; by_contra hne
      let X : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ := μ • 1
      let Y : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ := μ⁻¹ • 1
      have h1 : X * Y = 1 := by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hne, one_smul]
      have h2 : Y * X = 1 := by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]
      exact hnot ⟨⟨X, Y, h1, h2⟩, rfl⟩
    · rintro rfl
      refine not_isUnit_of_mulVec_eq_zero (v := fun _ ↦ 1) (fun h0 ↦ by
        have h := congrFun h0 (0, .posX); simp at h) (by rw [zero_smul, Matrix.zero_mulVec])
  · ext μ
    let M : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ :=
      (μ / ω + 1) • (1 : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ) - d2q4EquilMatrix cK cMu c
    let W : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ := ω • 1
    let Winv : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ := ω⁻¹ • 1
    have hW1 : Winv * W = 1 := by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hω, one_smul]
    have hW2 : W * Winv = 1 := by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hω, one_smul]
    have hWunit : IsUnit W := ⟨⟨W, Winv, hW2, hW1⟩, rfl⟩
    have hWinvUnit : IsUnit Winv := ⟨⟨Winv, W, hW1, hW2⟩, rfl⟩
    have heq : μ • (1 : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ) -
          d2q4CollisionMatrix cK cMu c ω = W * M := by
      rw [Matrix.smul_mul, Matrix.one_mul]
      ext ⟨i, d⟩ ⟨i', d'⟩
      simp only [d2q4CollisionMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, M]
      by_cases h : (i, d) = (i', d') <;> simp [h] <;> field_simp <;> ring
    have hunit : IsUnit (μ • (1 : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ) -
          d2q4CollisionMatrix cK cMu c ω) ↔ IsUnit M := by
      rw [heq]
      exact ⟨fun hu ↦ by simpa [← Matrix.mul_assoc, hW1] using hWinvUnit.mul hu,
        fun hu ↦ hWunit.mul hu⟩
    have hmem : μ ∈ spectrum ℝ (d2q4CollisionMatrix cK cMu c ω) ↔
        μ / ω + 1 ∈ spectrum ℝ (d2q4EquilMatrix cK cMu c) := by
      rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, not_congr hunit]
    rw [hmem, spectrum_d2q4EquilMatrix, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (h | h)
    · have := congrArg (ω * ·) h; rw [mul_add, mul_div_cancel₀ _ hω, mul_one, mul_zero] at this
      exact Or.inl (by linarith)
    · have := congrArg (ω * ·) h; rw [mul_add, mul_div_cancel₀ _ hω, mul_one] at this
      exact Or.inr (by linarith)
    · left; subst h; simp [neg_div, div_self hω]
    · right; subst h; simp

/-- Action of `d2q4EquilBlock` on `EuclideanSpace ℝ (Fin 5)` equals `equilPop`. -/
theorem d2q4EquilBlock_toEuclideanLin_eq_equilPop (cK cMu c : ℝ) (U : EuclideanSpace ℝ (Fin 5))
    (d : VelDir) :
    (d2q4EquilBlock cK cMu c d).toEuclideanLin U = equilPop cK cMu c U d := by
  ext k
  have hfx := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) (fluxX_eq_toEuclideanLin cK cMu U)
  have hfy := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) (fluxY_eq_toEuclideanLin cK cMu U)
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at hfx hfy ⊢
  rw [equilPop_apply, hfx, hfy]
  fin_cases k <;>
    simp [d2q4EquilBlock_apply, fluxMatX_apply, fluxMatY_apply] <;>
    ring

/-- Matrix-vector collision `(1 + J) (blockVec f)` matches componentwise `elastoCollision` with
zero forcing `B = 0`. -/
theorem d2q4CollisionStep_eq_elastoCollision (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) :
    (1 + d2q4CollisionMatrix cK cMu c ω).toEuclideanLin (Matrix.blockVec f) =
      Matrix.blockVec (elastoCollision cK cMu c ω dt W f 0) := by
  have heq : ∀ d k,
      ∑ d' : VelDir, ∑ i' : Fin 5, d2q4EquilBlock cK cMu c d k i' * f d' i' =
        equilPop cK cMu c (∑ d' : VelDir, f d') d k := fun d k ↦ by
    rw [← d2q4EquilBlock_toEuclideanLin_eq_equilPop, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [d2q4CollisionMatrix_def, map_add, map_smul, map_sub, Matrix.toLpLin_one,
    LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.sub_apply]
  ext ⟨k, d⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, LinearMap.id_apply,
    Matrix.blockVec_apply, elastoCollision_apply, numState_def, smul_zero, add_zero,
    PiLp.zero_apply, mul_zero]
  have hG : (d2q4EquilMatrix cK cMu c).toEuclideanLin (Matrix.blockVec f) (k, d) =
      equilPop cK cMu c (∑ d' : VelDir, f d') d k := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right,
      d2q4EquilMatrix_apply, Matrix.blockVec_apply]
    exact heq d k
  rw [hG]
  ring

/-- Parity conjugation of equilibrium blocks by the boundary reflection matrix `bcReflectMat`:
`D * g_d * D = g_{d.opp}`. -/
theorem bcReflectMat_conj_d2q4EquilBlock (cK cMu c : ℝ) (d : VelDir) :
    bcReflectMat * d2q4EquilBlock cK cMu c d * bcReflectMat =
      d2q4EquilBlock cK cMu c d.opp := by
  rw [d2q4EquilBlock_def, d2q4EquilBlock_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    bcReflectMat_mul_self, bcReflectMat_mul_fluxMatX_mul_bcReflectMat,
    bcReflectMat_mul_fluxMatY_mul_bcReflectMat, VelDir.ix_opp, VelDir.jy_opp, Int.cast_neg,
    neg_smul, smul_neg]

end CollisionOperators

/-! ### 2. Sub-Characteristic CFL Equivalence, Pre-Stability, and Parity Congruence -/

noncomputable section CFLAndPrestability

private lemma fluxMatX_dotProduct_mulVec_sq_add (cK cMu : ℝ) (x : Fin 5 → ℝ) :
    let r := Real.sqrt (cK ^ 2 + cMu ^ 2)
    r * (r * (x ⬝ᵥ x) + x ⬝ᵥ fluxMatX cK cMu *ᵥ x) =
      (r * x 0 + (cK * x 2 + cMu * x 3)) ^ 2 + (cK * x 3 - cMu * x 2) ^ 2 +
        (r * x 1 + cMu * x 4) ^ 2 + (cK * x 4) ^ 2 := by
  intro r
  have hr : r ^ 2 = cK ^ 2 + cMu ^ 2 := Real.sq_sqrt (by positivity)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, fluxMatX_apply]
  linear_combination (x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) * hr

private lemma fluxMatX_dotProduct_mulVec_sq_sub (cK cMu : ℝ) (x : Fin 5 → ℝ) :
    let r := Real.sqrt (cK ^ 2 + cMu ^ 2)
    r * (r * (x ⬝ᵥ x) - x ⬝ᵥ fluxMatX cK cMu *ᵥ x) =
      (r * x 0 - (cK * x 2 + cMu * x 3)) ^ 2 + (cK * x 3 - cMu * x 2) ^ 2 +
        (r * x 1 - cMu * x 4) ^ 2 + (cK * x 4) ^ 2 := by
  intro r
  have hr : r ^ 2 = cK ^ 2 + cMu ^ 2 := Real.sq_sqrt (by positivity)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, fluxMatX_apply]
  linear_combination (x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) * hr

private lemma fluxMatY_dotProduct_mulVec_sq_add (cK cMu : ℝ) (x : Fin 5 → ℝ) :
    let r := Real.sqrt (cK ^ 2 + cMu ^ 2)
    r * (r * (x ⬝ᵥ x) + x ⬝ᵥ fluxMatY cK cMu *ᵥ x) =
      (r * x 1 + (cK * x 2 - cMu * x 3)) ^ 2 + (cK * x 3 + cMu * x 2) ^ 2 +
        (r * x 0 + cMu * x 4) ^ 2 + (cK * x 4) ^ 2 := by
  intro r
  have hr : r ^ 2 = cK ^ 2 + cMu ^ 2 := Real.sq_sqrt (by positivity)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, fluxMatY_apply]
  linear_combination (x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) * hr

private lemma fluxMatY_dotProduct_mulVec_sq_sub (cK cMu : ℝ) (x : Fin 5 → ℝ) :
    let r := Real.sqrt (cK ^ 2 + cMu ^ 2)
    r * (r * (x ⬝ᵥ x) - x ⬝ᵥ fluxMatY cK cMu *ᵥ x) =
      (r * x 1 - (cK * x 2 - cMu * x 3)) ^ 2 + (cK * x 3 + cMu * x 2) ^ 2 +
        (r * x 0 - cMu * x 4) ^ 2 + (cK * x 4) ^ 2 := by
  intro r
  have hr : r ^ 2 = cK ^ 2 + cMu ^ 2 := Real.sq_sqrt (by positivity)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, fluxMatY_apply]
  linear_combination (x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) * hr

private lemma abs_dotProduct_mulVec_flux_le (cK cMu : ℝ) (x : Fin 5 → ℝ) :
    |x ⬝ᵥ fluxMatX cK cMu *ᵥ x| ≤ Real.sqrt (cK ^ 2 + cMu ^ 2) * (x ⬝ᵥ x) ∧
      |x ⬝ᵥ fluxMatY cK cMu *ᵥ x| ≤ Real.sqrt (cK ^ 2 + cMu ^ 2) * (x ⬝ᵥ x) := by
  set r := Real.sqrt (cK ^ 2 + cMu ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (cK ^ 2 + cMu ^ 2)) with hr0 | hrpos
  · have hsum0 : cK ^ 2 + cMu ^ 2 = 0 := by
      have h := congrArg (· ^ 2) hr0.symm
      rw [Real.sq_sqrt (by positivity)] at h
      linarith
    have hcK : cK = 0 := by nlinarith [sq_nonneg cK, sq_nonneg cMu]
    have hcMu : cMu = 0 := by nlinarith [sq_nonneg cK, sq_nonneg cMu]
    simp [r, hcK, hcMu, dotProduct, Matrix.mulVec, Fin.sum_univ_five,
      fluxMatX_apply, fluxMatY_apply]
  · have hx_add : 0 ≤ r * (x ⬝ᵥ x) + x ⬝ᵥ fluxMatX cK cMu *ᵥ x :=
      nonneg_of_mul_nonneg_right
        (by rw [fluxMatX_dotProduct_mulVec_sq_add]; positivity) hrpos
    have hx_sub : 0 ≤ r * (x ⬝ᵥ x) - x ⬝ᵥ fluxMatX cK cMu *ᵥ x :=
      nonneg_of_mul_nonneg_right
        (by rw [fluxMatX_dotProduct_mulVec_sq_sub]; positivity) hrpos
    have hy_add : 0 ≤ r * (x ⬝ᵥ x) + x ⬝ᵥ fluxMatY cK cMu *ᵥ x :=
      nonneg_of_mul_nonneg_right
        (by rw [fluxMatY_dotProduct_mulVec_sq_add]; positivity) hrpos
    have hy_sub : 0 ≤ r * (x ⬝ᵥ x) - x ⬝ᵥ fluxMatY cK cMu *ᵥ x :=
      nonneg_of_mul_nonneg_right
        (by rw [fluxMatY_dotProduct_mulVec_sq_sub]; positivity) hrpos
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **Exact sub-characteristic CFL equivalence**: for `0 < c`, all four equilibrium blocks
`d2q4EquilBlock cK cMu c d` are positive definite if and only if
`2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c`. -/
theorem forall_posDef_d2q4EquilBlock_iff (cK cMu : ℝ) {c : ℝ} (hc : 0 < c) :
    (∀ d : VelDir, (d2q4EquilBlock cK cMu c d).PosDef) ↔
      2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c := by
  set r := Real.sqrt (cK ^ 2 + cMu ^ 2)
  constructor
  · intro hpd
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (cK ^ 2 + cMu ^ 2)) with hr0 | hrpos
    · dsimp only [r]; rw [← hr0, mul_zero]; exact hc
    · let v : Fin 5 → ℝ := ![-r, 0, cK, cMu, 0]
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have h := congrFun h0 0
        simp only [v, Matrix.cons_val_zero, Pi.zero_apply, neg_eq_zero] at h
        exact hrpos.ne' h
      have hpos := (hpd .posX).dotProduct_mulVec_pos hv_ne
      rw [star_trivial] at hpos
      have hr2 : r ^ 2 = cK ^ 2 + cMu ^ 2 := Real.sq_sqrt (by positivity)
      have hv0 : v 0 = -r := rfl
      have hv1 : v 1 = 0 := rfl
      have hv2 : v 2 = cK := rfl
      have hv3 : v 3 = cMu := rfl
      have hv4 : v 4 = 0 := rfl
      have hquad : v ⬝ᵥ d2q4EquilBlock cK cMu c .posX *ᵥ v =
          (r ^ 2 / (2 * c)) * (c - 2 * r) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4,
          d2q4EquilBlock_apply, fluxMatX_apply, fluxMatY_apply, VelDir.ix_posX, VelDir.jy_posX]
        simp only [Fin.reduceEq, ite_true, ite_false, Int.cast_one, Int.cast_zero]
        have hc0 : c ≠ 0 := hc.ne'
        field_simp
        linear_combination (8 * r - 2 * c) * hr2
      rw [hquad] at hpos
      have hfac : 0 < r ^ 2 / (2 * c) := div_pos (sq_pos_of_pos hrpos) (by positivity)
      have hdiff : 0 < c - 2 * r := (mul_pos_iff_of_pos_left hfac).mp hpos
      linarith
  · intro hcfl d
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_d2q4EquilBlock cK cMu c d)
      fun x hx ↦ ?_
    rw [star_trivial]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    obtain ⟨hbx, hby⟩ := abs_dotProduct_mulVec_flux_le cK cMu x
    have h4c : 4 * c * (x ⬝ᵥ d2q4EquilBlock cK cMu c d *ᵥ x) =
        c * (x ⬝ᵥ x) + 2 * ((d.ix : ℝ) * (x ⬝ᵥ fluxMatX cK cMu *ᵥ x) +
          (d.jy : ℝ) * (x ⬝ᵥ fluxMatY cK cMu *ᵥ x)) := by
      have hc0 : c ≠ 0 := hc.ne'
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, d2q4EquilBlock_apply,
        Fin.reduceEq, ite_true, ite_false]
      field_simp
      ring
    have hge : 0 < 4 * c * (x ⬝ᵥ d2q4EquilBlock cK cMu c d *ᵥ x) := by
      rw [h4c]
      cases d <;> simp only [VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY,
        VelDir.jy_posX, VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY, Int.cast_one,
        Int.cast_zero, Int.cast_neg] <;>
        nlinarith [(abs_le.mp hbx).1, (abs_le.mp hbx).2, (abs_le.mp hby).1, (abs_le.mp hby).2]
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hge

/-- Explicit pre-stability realization `(P, lam)` under the sub-characteristic CFL condition
`0 < c` and `2 * √(cK² + cMu²) < c`. -/
theorem d2q4_exists_prestability_weight (cK cMu ω : ℝ) {c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) :
    ∃ (P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ) (lam : Fin 5 × VelDir → ℝ),
      IsUnit P ∧ P * d2q4CollisionMatrix cK cMu c ω = -(Matrix.diagonal lam * P) ∧
        Pᵀ * P = d2q4Symmetrizer cK cMu c ∧ ∀ i, lam i = 0 ∨ lam i = ω := by
  rw [d2q4CollisionMatrix_def, d2q4EquilMatrix_def, d2q4Symmetrizer_def]
  exact Matrix.exists_prestability_equilProj (sum_d2q4EquilBlock_eq_one cK cMu c)
    ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl) ω

/-- `d2q4CollisionMatrix cK cMu c ω` admits a pre-stability structure under the CFL condition
`0 < c` and `2 * √(cK² + cMu²) < c`. -/
theorem d2q4_isPrestable_of_cfl (cK cMu ω : ℝ) {c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) :
    (d2q4CollisionMatrix cK cMu c ω).IsPrestable := by
  obtain ⟨P, lam, hP, hPJ, hPtP, _⟩ := d2q4_exists_prestability_weight cK cMu ω hc hcfl
  rw [d2q4Symmetrizer_def] at hPtP
  exact ⟨P, lam, fun d ↦ (d2q4EquilBlock cK cMu c d)⁻¹, hP, hPJ, hPtP,
    fun d ↦ ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl d).inv⟩

/-- Positive definiteness of `d2q4Symmetrizer cK cMu c` under the CFL condition. -/
theorem posDef_d2q4Symmetrizer (cK cMu : ℝ) {c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) :
    (d2q4Symmetrizer cK cMu c).PosDef := by
  rw [d2q4Symmetrizer_def]
  exact Matrix.PosDef.blockDiagonal fun d ↦
    ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl d).inv

/-- Symmetry of `K * G` under the sub-characteristic CFL condition. -/
theorem isSymm_d2q4Symmetrizer_mul_equilMatrix (cK cMu : ℝ) {c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) :
    (d2q4Symmetrizer cK cMu c * d2q4EquilMatrix cK cMu c).IsSymm := by
  rw [d2q4Symmetrizer_def, d2q4EquilMatrix_def]
  exact Matrix.isSymm_blockDiagonal_inv_mul_equilProj fun d ↦
    ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl d).isUnit

/-- Symmetrizer identity `K * J = Jᵀ * K` for `d2q4Symmetrizer` and `d2q4CollisionMatrix` under
the sub-characteristic CFL condition. -/
theorem d2q4Symmetrizer_mul_collisionMatrix (cK cMu ω : ℝ) {c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) :
    d2q4Symmetrizer cK cMu c * d2q4CollisionMatrix cK cMu c ω =
      (d2q4CollisionMatrix cK cMu c ω)ᵀ * d2q4Symmetrizer cK cMu c := by
  have hKG_eq : d2q4Symmetrizer cK cMu c * d2q4EquilMatrix cK cMu c =
      (d2q4EquilMatrix cK cMu c)ᵀ * d2q4Symmetrizer cK cMu c := by
    rw [d2q4Symmetrizer_def, d2q4EquilMatrix_def]
    exact Matrix.blockDiagonal_inv_mul_equilProj_eq_transpose_mul
      ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl)
  rw [d2q4CollisionMatrix_def, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hKG_eq,
    Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.one_mul]

/-- Parity congruence for inverse equilibrium blocks under the Dirichlet reflection matrix:
`bcReflectMatᵀ * (d2q4EquilBlock cK cMu c d.opp)⁻¹ * bcReflectMat = (d2q4EquilBlock cK cMu c d)⁻¹`.
-/
theorem d2q4_parity_congruence (cK cMu : ℝ) {c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) (d : VelDir) :
    bcReflectMatᵀ * (d2q4EquilBlock cK cMu c d.opp)⁻¹ * bcReflectMat =
      (d2q4EquilBlock cK cMu c d)⁻¹ :=
  Matrix.transpose_mul_inv_mul_eq_inv_of_involutive isSymm_bcReflectMat.eq
    bcReflectMat_mul_self ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl d).isUnit
    (bcReflectMat_conj_d2q4EquilBlock cK cMu c d)

end CFLAndPrestability

/-! ### 3. Periodic and Homogeneous Dirichlet Stability -/

section PeriodicGridMaps

/-- Modular periodic shift on the `Nx × Ny` grid along velocity direction `d`. -/
def periodicShift (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (p : Fin Nx × Fin Ny) (d : VelDir) :
    Fin Nx × Fin Ny :=
  match d with
  | .posX => (p.1 + 1, p.2)
  | .posY => (p.1, p.2 + 1)
  | .negX => (p.1 - 1, p.2)
  | .negY => (p.1, p.2 - 1)

/-- Unfolded definition of `periodicShift`. -/
theorem periodicShift_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (p : Fin Nx × Fin Ny)
    (d : VelDir) : periodicShift Nx Ny p d = match d with
      | .posX => (p.1 + 1, p.2)
      | .posY => (p.1, p.2 + 1)
      | .negX => (p.1 - 1, p.2)
      | .negY => (p.1, p.2 - 1) := rfl

@[simp, grind =]
theorem periodicShift_posX (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (p : Fin Nx × Fin Ny) :
    periodicShift Nx Ny p .posX = (p.1 + 1, p.2) := rfl
@[simp, grind =]
theorem periodicShift_posY (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (p : Fin Nx × Fin Ny) :
    periodicShift Nx Ny p .posY = (p.1, p.2 + 1) := rfl
@[simp, grind =]
theorem periodicShift_negX (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (p : Fin Nx × Fin Ny) :
    periodicShift Nx Ny p .negX = (p.1 - 1, p.2) := rfl
@[simp, grind =]
theorem periodicShift_negY (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (p : Fin Nx × Fin Ny) :
    periodicShift Nx Ny p .negY = (p.1, p.2 - 1) := rfl

@[simp, grind =]
theorem periodicShift_opp (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (p : Fin Nx × Fin Ny)
    (d : VelDir) : periodicShift Nx Ny (periodicShift Nx Ny p d) d.opp = p := by
  cases d <;> simp

@[simp, grind =]
theorem periodicShift_opp_left (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (p : Fin Nx × Fin Ny)
    (d : VelDir) : periodicShift Nx Ny (periodicShift Nx Ny p d.opp) d = p := by
  simpa only [VelDir.opp_opp] using periodicShift_opp Nx Ny p d.opp

/-- Periodic streaming slot bijection `(p, d) ↦ (periodicShift Nx Ny p d, d)`. -/
def periodicStreamEquiv (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] :
    (Fin Nx × Fin Ny) × VelDir ≃ (Fin Nx × Fin Ny) × VelDir where
  toFun s := (periodicShift Nx Ny s.1 s.2, s.2)
  invFun t := (periodicShift Nx Ny t.1 t.2.opp, t.2)
  left_inv s := Prod.ext (periodicShift_opp Nx Ny s.1 s.2) rfl
  right_inv t := Prod.ext (periodicShift_opp_left Nx Ny t.1 t.2) rfl

@[simp, grind =]
theorem periodicStreamEquiv_apply (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (s : (Fin Nx × Fin Ny) × VelDir) :
    periodicStreamEquiv Nx Ny s = (periodicShift Nx Ny s.1 s.2, s.2) := rfl

@[simp, grind =]
theorem periodicStreamEquiv_symm_apply (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (t : (Fin Nx × Fin Ny) × VelDir) :
    (periodicStreamEquiv Nx Ny).symm t = (periodicShift Nx Ny t.1 t.2.opp, t.2) := rfl

end PeriodicGridMaps

noncomputable section StabilitySteps

private lemma weightedGridNorm_eq_of_transpose_mul_self_eq {G n q : Type*} [Fintype G]
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    {P₁ P₂ : Matrix (n × q) (n × q) ℝ} {K : Matrix (n × q) (n × q) ℝ}
    (h₁ : P₁ᵀ * P₁ = K) (h₂ : P₂ᵀ * P₂ = K) (f : G → EuclideanSpace ℝ (n × q)) :
    Matrix.weightedGridNorm P₁ f = Matrix.weightedGridNorm P₂ f := by
  rw [Matrix.weightedGridNorm_def, Matrix.weightedGridNorm_def]
  refine congrArg Real.sqrt ?_
  rw [Matrix.weightedGridNormSq_def, Matrix.weightedGridNormSq_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Matrix.weightedNorm_eq_norm_toEuclideanLin h₁,
    ← Matrix.weightedNorm_eq_norm_toEuclideanLin h₂]

/-- Periodic streaming operator on an `Nx × Ny` grid. -/
def periodicStream (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (fStar : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) : EuclideanSpace ℝ (Fin 5 × VelDir) :=
  Matrix.blockVec fun d ↦ Matrix.blockSlice (fStar (periodicShift Nx Ny p d.opp)) d

/-- Unfolded definition of `periodicStream`. -/
theorem periodicStream_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (fStar : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) :
    periodicStream Nx Ny fStar p =
      Matrix.blockVec fun d ↦ Matrix.blockSlice (fStar (periodicShift Nx Ny p d.opp)) d := rfl

@[simp, grind =]
theorem periodicStream_apply (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (fStar : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) (kd : Fin 5 × VelDir) :
    periodicStream Nx Ny fStar p kd = fStar (periodicShift Nx Ny p kd.2.opp) kd := rfl

@[simp, grind =]
theorem blockSlice_periodicStream (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (fStar : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) (d : VelDir) :
    Matrix.blockSlice (periodicStream Nx Ny fStar p) d =
      Matrix.blockSlice (fStar (periodicShift Nx Ny p d.opp)) d := by
  ext i; rfl

/-- Single homogeneous collision-streaming step on a periodic `Nx × Ny` grid. -/
def periodicElastoStep (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (cK cMu c ω : ℝ)
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir) :=
  periodicStream Nx Ny fun p ↦ (1 + d2q4CollisionMatrix cK cMu c ω).toEuclideanLin (f p)

/-- Unfolded definition of `periodicElastoStep`. -/
theorem periodicElastoStep_def (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (cK cMu c ω : ℝ)
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    periodicElastoStep Nx Ny cK cMu c ω f =
      periodicStream Nx Ny fun p ↦
        (1 + d2q4CollisionMatrix cK cMu c ω).toEuclideanLin (f p) := rfl

@[simp, grind =]
theorem periodicElastoStep_apply (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (cK cMu c ω : ℝ)
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) (kd : Fin 5 × VelDir) :
    periodicElastoStep Nx Ny cK cMu c ω f p kd =
      (1 + d2q4CollisionMatrix cK cMu c ω).toEuclideanLin
        (f (periodicShift Nx Ny p kd.2.opp)) kd := rfl

/-- **Periodic stability** for `ω ∈ [0, 2]` and `2 √(cK² + cMu²) < c`:
`weightedGridNorm P (step^[m] f₀) ≤ weightedGridNorm P f₀`. -/
theorem periodicElastoStep_weightedGridNorm_le (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {cK cMu c ω : ℝ} (hc : 0 < c) (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c)
    (hω : ω ∈ Set.Icc 0 2) {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ) :
    Matrix.weightedGridNorm P ((periodicElastoStep Nx Ny cK cMu c ω)^[m] f₀) ≤
      Matrix.weightedGridNorm P f₀ := by
  obtain ⟨P₀, lam, _, hPJ, hP₀, hlam_pair⟩ := d2q4_exists_prestability_weight cK cMu ω hc hcfl
  have hlam : ∀ i, lam i ∈ Set.Icc 0 2 := fun i ↦ by
    rcases hlam_pair i with h0 | hω_eq
    · rw [h0]; exact ⟨le_rfl, by norm_num⟩
    · rw [hω_eq]; exact hω
  have hk_psd : ∀ d : VelDir, (d2q4EquilBlock cK cMu c d)⁻¹.PosSemidef := fun d ↦
    ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl d).inv.posSemidef
  rw [weightedGridNorm_eq_of_transpose_mul_self_eq hPtP hP₀,
    weightedGridNorm_eq_of_transpose_mul_self_eq hPtP hP₀]
  rw [d2q4Symmetrizer_def] at hP₀
  refine Matrix.weightedGridNorm_iterate_streaming_le hPJ hP₀ hk_psd hlam
    (periodicStreamEquiv Nx Ny) (fun _ ↦ rfl) (periodicStream Nx Ny) (fun fStar ⟨p, d⟩ ↦ ?_)
    f₀ m
  simp

/-- **Periodic exact conservation** at `ω = 2` under `2 √(cK² + cMu²) < c`:
`weightedGridNorm P (step^[m] f₀) = weightedGridNorm P f₀`. -/
theorem periodicElastoStep_weightedGridNorm_eq (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {cK cMu c : ℝ} (hc : 0 < c) (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ) :
    Matrix.weightedGridNorm P ((periodicElastoStep Nx Ny cK cMu c 2)^[m] f₀) =
      Matrix.weightedGridNorm P f₀ := by
  obtain ⟨P₀, lam, _, hPJ, hP₀, hlam_pair⟩ := d2q4_exists_prestability_weight cK cMu 2 hc hcfl
  have hk_psd : ∀ d : VelDir, (d2q4EquilBlock cK cMu c d)⁻¹.PosSemidef := fun d ↦
    ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl d).inv.posSemidef
  rw [weightedGridNorm_eq_of_transpose_mul_self_eq hPtP hP₀,
    weightedGridNorm_eq_of_transpose_mul_self_eq hPtP hP₀]
  rw [d2q4Symmetrizer_def] at hP₀
  refine Matrix.weightedGridNorm_iterate_streaming_eq hPJ hP₀ hk_psd hlam_pair
    (periodicStreamEquiv Nx Ny) (fun _ ↦ rfl) (periodicStream Nx Ny) (fun fStar ⟨p, d⟩ ↦ ?_)
    f₀ m
  simp

/-- Dirichlet box streaming and boundary-reflection operator on an `Nx × Ny` grid with boundary
source `S`. -/
def dbcBoxStream (Nx Ny : ℕ) (S : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 5))
    (fStar : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) : EuclideanSpace ℝ (Fin 5 × VelDir) :=
  Matrix.blockVec fun d ↦
    match inBoxStep Nx Ny p d.opp with
    | some q => Matrix.blockSlice (fStar q) d
    | none => bcReflectMat.toEuclideanLin (Matrix.blockSlice (fStar p) d.opp) + S p d

/-- Unfolded definition of `dbcBoxStream`. -/
theorem dbcBoxStream_def (Nx Ny : ℕ)
    (S : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 5))
    (fStar : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) :
    dbcBoxStream Nx Ny S fStar p = Matrix.blockVec fun d ↦
      match inBoxStep Nx Ny p d.opp with
      | some q => Matrix.blockSlice (fStar q) d
      | none => bcReflectMat.toEuclideanLin (Matrix.blockSlice (fStar p) d.opp) + S p d := rfl

@[simp, grind =]
theorem blockSlice_dbcBoxStream (Nx Ny : ℕ)
    (S : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 5))
    (fStar : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) (d : VelDir) :
    Matrix.blockSlice (dbcBoxStream Nx Ny S fStar p) d =
      match inBoxStep Nx Ny p d.opp with
      | some q => Matrix.blockSlice (fStar q) d
      | none => bcReflectMat.toEuclideanLin (Matrix.blockSlice (fStar p) d.opp) + S p d := by
  ext i
  rw [Matrix.blockSlice_apply, dbcBoxStream_def, Matrix.blockVec_apply]

@[simp, grind =]
theorem dbcBoxStream_apply (Nx Ny : ℕ)
    (S : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 5))
    (fStar : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) (kd : Fin 5 × VelDir) :
    dbcBoxStream Nx Ny S fStar p kd =
      match inBoxStep Nx Ny p kd.2.opp with
      | some q => fStar q kd
      | none => bcReflectMat.toEuclideanLin (Matrix.blockSlice (fStar p) kd.2.opp) kd.1 +
          S p kd.2 kd.1 := by
  rw [dbcBoxStream_def, Matrix.blockVec_apply]
  cases inBoxStep Nx Ny p kd.2.opp <;> simp

private lemma inBoxStep_eq_some_iff_opp (Nx Ny : ℕ) (p q : Fin Nx × Fin Ny) (d : VelDir) :
    inBoxStep Nx Ny p d = some q ↔ inBoxStep Nx Ny q d.opp = some p := by
  have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
  cases d <;> simp only [inBoxStep_posX, inBoxStep_posY, inBoxStep_negX, inBoxStep_negY,
    VelDir.opp_posX, VelDir.opp_posY, VelDir.opp_negX, VelDir.opp_negY]
  · split_ifs with h1 h2
    · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
    · constructor <;> intro h <;> cases h; simp_all
    · constructor <;> intro h <;> cases h; simp_all; omega
    · simp
  · split_ifs with h1 h2
    · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
    · constructor <;> intro h <;> cases h; simp_all
    · constructor <;> intro h <;> cases h; simp_all; omega
    · simp
  · split_ifs with h1 h2
    · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
    · constructor <;> intro h <;> cases h; simp_all; omega
    · constructor <;> intro h <;> cases h; simp_all
    · simp
  · split_ifs with h1 h2
    · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
    · constructor <;> intro h <;> cases h; simp_all; omega
    · constructor <;> intro h <;> cases h; simp_all
    · simp

/-- Interior block-slice streaming identity for homogeneous `dbcBoxStream`. -/
theorem blockSlice_dbcBoxStream_zero_interior (Nx Ny : ℕ)
    (fStar : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (s : {s : (Fin Nx × Fin Ny) × VelDir // ¬ isOutgoingBoundary Nx Ny s.1 s.2}) :
    Matrix.blockSlice (dbcBoxStream Nx Ny 0 fStar (boxInteriorStreamEquiv Nx Ny s).1.1)
      (boxInteriorStreamEquiv Nx Ny s).1.2 = Matrix.blockSlice (fStar s.1.1) s.1.2 := by
  have hstep := boxInteriorStreamEquiv_step Nx Ny s
  rw [boxInteriorStreamEquiv_dir, blockSlice_dbcBoxStream,
    (inBoxStep_eq_some_iff_opp Nx Ny s.1.1 _ s.1.2).mp hstep]

/-- Boundary block-slice reflection identity for homogeneous `dbcBoxStream`. -/
theorem blockSlice_dbcBoxStream_zero_boundary (Nx Ny : ℕ)
    (fStar : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (s : {s : (Fin Nx × Fin Ny) × VelDir // isOutgoingBoundary Nx Ny s.1 s.2}) :
    Matrix.blockSlice (dbcBoxStream Nx Ny 0 fStar (boxBoundaryReflectEquiv Nx Ny s).1.1)
      (boxBoundaryReflectEquiv Nx Ny s).1.2 =
      bcReflectMat.toEuclideanLin (Matrix.blockSlice (fStar s.1.1) s.1.2) := by
  have hs : inBoxStep Nx Ny s.1.1 s.1.2 = none := (isOutgoingBoundary_def _ _ _ _).mp s.2
  rw [boxBoundaryReflectEquiv_apply, blockSlice_dbcBoxStream, VelDir.opp_opp, hs]
  simp

/-- Homogeneous Dirichlet collision-streaming step (`S = 0`, `B = 0`) on an `Nx × Ny` box. -/
def dbcElastoHomogStep (Nx Ny : ℕ) (cK cMu c ω : ℝ)
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir) :=
  dbcBoxStream Nx Ny 0 fun p ↦ (1 + d2q4CollisionMatrix cK cMu c ω).toEuclideanLin (f p)

/-- Unfolded definition of `dbcElastoHomogStep`. -/
theorem dbcElastoHomogStep_def (Nx Ny : ℕ) (cK cMu c ω : ℝ)
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    dbcElastoHomogStep Nx Ny cK cMu c ω f =
      dbcBoxStream Nx Ny 0 fun p ↦
        (1 + d2q4CollisionMatrix cK cMu c ω).toEuclideanLin (f p) := rfl

@[simp, grind =]
theorem dbcElastoHomogStep_apply (Nx Ny : ℕ) (cK cMu c ω : ℝ)
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) (kd : Fin 5 × VelDir) :
    dbcElastoHomogStep Nx Ny cK cMu c ω f p kd =
      dbcBoxStream Nx Ny 0
        (fun q ↦ (1 + d2q4CollisionMatrix cK cMu c ω).toEuclideanLin (f q)) p kd := rfl

/-- Full inhomogeneous Dirichlet collision-streaming step on an `Nx × Ny` box with body force `B`
and boundary source `S`. -/
def dbcElastoForcedStep (Nx Ny : ℕ) (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
    (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (S : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 5))
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir) :=
  dbcBoxStream Nx Ny S fun p ↦
    Matrix.blockVec (elastoCollision cK cMu c ω dt W (Matrix.blockSlice (f p)) (B p))

/-- Unfolded definition of `dbcElastoForcedStep`. -/
theorem dbcElastoForcedStep_def (Nx Ny : ℕ) (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
    (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (S : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 5))
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) :
    dbcElastoForcedStep Nx Ny cK cMu c ω dt W B S f =
      dbcBoxStream Nx Ny S fun p ↦
        Matrix.blockVec (elastoCollision cK cMu c ω dt W (Matrix.blockSlice (f p)) (B p)) := rfl

@[simp, grind =]
theorem dbcElastoForcedStep_apply (Nx Ny : ℕ) (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
    (B : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5))
    (S : (Fin Nx × Fin Ny) → VelDir → EuclideanSpace ℝ (Fin 5))
    (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir))
    (p : Fin Nx × Fin Ny) (kd : Fin 5 × VelDir) :
    dbcElastoForcedStep Nx Ny cK cMu c ω dt W B S f p kd =
      dbcBoxStream Nx Ny S
        (fun q ↦ Matrix.blockVec (elastoCollision cK cMu c ω dt W (Matrix.blockSlice (f q)) (B q)))
        p kd := rfl

/-- When `B = 0` and `S = 0`, `dbcElastoForcedStep` reduces identically to `dbcElastoHomogStep`.
-/
theorem dbcElastoForcedStep_zero_zero (Nx Ny : ℕ) (cK cMu c ω dt : ℝ) (W : VelDir → ℝ) :
    dbcElastoForcedStep Nx Ny cK cMu c ω dt W 0 0 =
      dbcElastoHomogStep Nx Ny cK cMu c ω := by
  funext f
  rw [dbcElastoForcedStep_def, dbcElastoHomogStep_def]
  congr 1
  funext p
  rw [Pi.zero_apply, ← d2q4CollisionStep_eq_elastoCollision cK cMu c ω dt W,
    Matrix.blockVec_blockSlice]

/-- **Homogeneous Dirichlet stability** for `ω ∈ [0, 2]` and `2 √(cK² + cMu²) < c`:
`weightedGridNorm P (step^[m] f₀) ≤ weightedGridNorm P f₀`. -/
theorem dbcElastoHomogStep_weightedGridNorm_le (Nx Ny : ℕ) {cK cMu c ω : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) (hω : ω ∈ Set.Icc 0 2)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ) :
    Matrix.weightedGridNorm P ((dbcElastoHomogStep Nx Ny cK cMu c ω)^[m] f₀) ≤
      Matrix.weightedGridNorm P f₀ := by
  obtain ⟨P₀, _, hP₀, hres⟩ := Matrix.weightedGridNorm_iterate_equilProj_reflection_le
    (G := Fin Nx × Fin Ny) (sum_d2q4EquilBlock_eq_one cK cMu c)
    ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl) hω VelDir.opp bcReflectMat
    isSymm_bcReflectMat.eq bcReflectMat_mul_self (bcReflectMat_conj_d2q4EquilBlock cK cMu c)
    (fun s ↦ isOutgoingBoundary Nx Ny s.1 s.2) (fun t ↦ isIncomingBoundary Nx Ny t.1 t.2)
    (boxInteriorStreamEquiv Nx Ny) (boxBoundaryReflectEquiv Nx Ny)
    (boxInteriorStreamEquiv_dir Nx Ny) (fun s ↦ by simp) (dbcBoxStream Nx Ny 0)
    (blockSlice_dbcBoxStream_zero_interior Nx Ny) (blockSlice_dbcBoxStream_zero_boundary Nx Ny)
  rw [← d2q4Symmetrizer_def] at hP₀
  rw [weightedGridNorm_eq_of_transpose_mul_self_eq hPtP hP₀,
    weightedGridNorm_eq_of_transpose_mul_self_eq hPtP hP₀]
  have hstep_eq : dbcElastoHomogStep Nx Ny cK cMu c ω = fun f ↦ dbcBoxStream Nx Ny 0
      fun p ↦ (1 + ω • (Matrix.equilProj (d2q4EquilBlock cK cMu c) - 1)).toEuclideanLin
        (f p) := by
    funext f
    rw [dbcElastoHomogStep_def, d2q4CollisionMatrix_def, d2q4EquilMatrix_def]
  rw [hstep_eq]
  exact hres f₀ m

/-- **Homogeneous Dirichlet exact conservation** at `ω = 2` under `2 √(cK² + cMu²) < c`:
`weightedGridNorm P (step^[m] f₀) = weightedGridNorm P f₀`. -/
theorem dbcElastoHomogStep_weightedGridNorm_eq (Nx Ny : ℕ) {cK cMu c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c)
    (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ) :
    Matrix.weightedGridNorm P ((dbcElastoHomogStep Nx Ny cK cMu c 2)^[m] f₀) =
      Matrix.weightedGridNorm P f₀ := by
  obtain ⟨P₀, _, hP₀, hres⟩ := Matrix.weightedGridNorm_iterate_equilProj_reflection_eq
    (G := Fin Nx × Fin Ny) (sum_d2q4EquilBlock_eq_one cK cMu c)
    ((forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl) VelDir.opp bcReflectMat
    isSymm_bcReflectMat.eq bcReflectMat_mul_self (bcReflectMat_conj_d2q4EquilBlock cK cMu c)
    (fun s ↦ isOutgoingBoundary Nx Ny s.1 s.2) (fun t ↦ isIncomingBoundary Nx Ny t.1 t.2)
    (boxInteriorStreamEquiv Nx Ny) (boxBoundaryReflectEquiv Nx Ny)
    (boxInteriorStreamEquiv_dir Nx Ny) (fun s ↦ by simp) (dbcBoxStream Nx Ny 0)
    (blockSlice_dbcBoxStream_zero_interior Nx Ny) (blockSlice_dbcBoxStream_zero_boundary Nx Ny)
  rw [← d2q4Symmetrizer_def] at hP₀
  rw [weightedGridNorm_eq_of_transpose_mul_self_eq hPtP hP₀,
    weightedGridNorm_eq_of_transpose_mul_self_eq hPtP hP₀]
  have hstep_eq : dbcElastoHomogStep Nx Ny cK cMu c 2 = fun f ↦ dbcBoxStream Nx Ny 0
      fun p ↦ (1 + (2 : ℝ) • (Matrix.equilProj (d2q4EquilBlock cK cMu c) - 1)).toEuclideanLin
        (f p) := by
    funext f
    rw [dbcElastoHomogStep_def, d2q4CollisionMatrix_def, d2q4EquilMatrix_def]
  rw [hstep_eq]
  exact hres f₀ m

end StabilitySteps

end Papers.arxiv_2408_01081.Elastodynamics

end
