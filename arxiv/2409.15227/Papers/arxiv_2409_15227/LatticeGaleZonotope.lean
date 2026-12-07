module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleon Bach, Matthias Beck, Sophie Rehberg,
   "Acyclotopes and Tocyclotopes", arXiv:2409.15227, https://arxiv.org/abs/2409.15227. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.ZonotopeEhrhart
public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Combinatorics.LatticePolytope.Unimodular
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Lattice Gale Zonotopes and Arithmetic Matroid Duality

Formalization of Section 5 (*Lattice Gale zonotopes*) of Eleon Bach, Matthias Beck, and Sophie
Rehberg, *Acyclotopes and Tocyclotopes* (`arXiv:2409.15227v2`, lines 440–446 and 873–1075) under
standard Lean axioms:

- **Lattice Gale duals**: `IsLatticeGaleDual`, `exists_latticeGaleDual`,
  `IsLatticeGaleDual.ker_map_eq_range_map`,
  `isLatticeGaleDual_of_mul_eq_zero_of_minorGcd_transpose_eq_one`.
- **Smith normal form & lattice indices**: `colSubgroup`, `satColSubgroup`, `minorGcd_transpose`,
  `natCard_quotient_satColSubgroup_eq_prod_snf`, `natCard_quotient_colSubgroup_of_fullRowRank`,
  `natCard_quotient_satColSubgroup_of_fullColRank`, `IsLatticeGaleDual.minorGcd_transpose_eq_one`.
- **Gale duality for lattices & minor gcds**: `latticeGaleQuotientEquiv`, `spanningMinorGcd`,
  `submatrix_compl_span_eq_top_of_linearIndependent_rows`, `submatrixMinorGcd_dual_mul`,
  `submatrixMinorGcd_dual_eq_div`.
- **Ehrhart polynomial of lattice Gale zonotopes**: `spanningColSubsets`,
  `dual_vectorMatroid_eq_vectorMatroid_transpose`, `ehrCount_latticeGaleZonotope`,
  `zonotopeEhrPoly_latticeGaleDual`, `isRegular_of_isTotallyUnimodular`,
  `ehrCount_latticeGaleZonotope_of_isTotallyUnimodular`.
- **Double lattice Gale duality**: `double_latticeGaleDual_factor`, `double_latticeGaleDual`,
  `double_latticeGaleDual_counterexample` (sharpness of $\gcd(A) = 1$), and
  `latticeGaleZonotope_witness`.

## Formalization Notes

In Section 5, Remark (`arXiv:2409.15227v2`, lines 913–915), the source states that applying the
lattice Gale dual construction twice to any full-rank integer matrix $\mathbf{A}$ yields a matrix
unimodularly equivalent to $\mathbf{A}$. In fact, `double_latticeGaleDual_factor` shows
$\mathbf{A} = \mathbf{B}\mathbf{E}^T$ with $\lvert\det \mathbf{B}\rvert = g(\mathbf{A})$, so
unimodular equivalence holds if and only if $g(\mathbf{A}) = 1$ (`double_latticeGaleDual`), as
witnessed on $A = \begin{pmatrix} 2 & 0 \end{pmatrix}$ by `double_latticeGaleDual_counterexample`.
See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix
open scoped Matrix Polynomial

namespace Papers.arxiv_2409_15227

private lemma map_mul_intCast {R : Type*} [Ring R] {n m k : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) (B : Matrix (Fin m) (Fin k) ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

private lemma map_mul_eq_zero {R : Type*} [Ring R] {n m k : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {B : Matrix (Fin m) (Fin k) ℤ} (h : A * B = 0) :
    A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) = 0 := by
  rw [← map_mul_intCast, h]; ext; simp

private lemma map_rectDiagonal {n m r : ℕ} (d : Fin r → ℤ) :
    (Matrix.rectDiagonal n m d).map (Int.cast : ℤ → ℝ) =
      Matrix.rectDiagonal n m (fun i ↦ (d i : ℝ)) := by
  ext i j; simp only [Matrix.map_apply, Matrix.rectDiagonal_def, Matrix.of_apply]
  split_ifs <;> simp

/-! ### 1. Lattice Gale duals and existence via Smith normal form -/

section LatticeGaleDual

/-- `IsLatticeGaleDual A D` holds when the columns of $D \in \mathbb{Z}^{m \times (m - n)}$
form a $\mathbb{Z}$-basis of $\ker(A) \cap \mathbb{Z}^m$. -/
def IsLatticeGaleDual {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (D : Matrix (Fin m) (Fin (m - n)) ℤ) : Prop :=
  Function.Injective D.mulVec ∧
    ∀ x : Fin m → ℤ, A *ᵥ x = 0 ↔ ∃ u : Fin (m - n) → ℤ, D *ᵥ u = x

/-- Definitional characterization of `IsLatticeGaleDual`. -/
theorem isLatticeGaleDual_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (D : Matrix (Fin m) (Fin (m - n)) ℤ) :
    IsLatticeGaleDual A D = (Function.Injective D.mulVec ∧
      ∀ x : Fin m → ℤ, A *ᵥ x = 0 ↔ ∃ u : Fin (m - n) → ℤ, D *ᵥ u = x) := rfl

/-- Characterization of `IsLatticeGaleDual`. -/
@[simp] theorem isLatticeGaleDual_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (D : Matrix (Fin m) (Fin (m - n)) ℤ) :
    IsLatticeGaleDual A D ↔ Function.Injective D.mulVec ∧
      ∀ x : Fin m → ℤ, A *ᵥ x = 0 ↔ ∃ u : Fin (m - n) → ℤ, D *ᵥ u = x := Iff.rfl

theorem IsLatticeGaleDual.mulVec_injective {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) :
    Function.Injective D.mulVec := hD.1

theorem IsLatticeGaleDual.mem_ker_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) (x : Fin m → ℤ) :
    A *ᵥ x = 0 ↔ ∃ u : Fin (m - n) → ℤ, D *ᵥ u = x := hD.2 x

/-- The orthogonality identity $A D = 0$ for a lattice Gale dual $D$ of $A$. -/
theorem IsLatticeGaleDual.mul_eq_zero {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) : A * D = 0 := by
  ext i j; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
    congrFun ((hD.mem_ker_iff (D.col j)).mpr ⟨Pi.single j 1, by simp⟩) i

private lemma isUnit_det_map_gl {k : ℕ} (U : GL (Fin k) ℤ) :
    IsUnit ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.cast : ℤ → ℝ)).det := by
  rw [show ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.cast : ℤ → ℝ)).det =
    ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) _).symm]
  exact (Matrix.isUnits_det_units U).map (Int.castRingHom ℝ)

private lemma rank_le_of_rect_snf {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {U : GL (Fin n) ℤ} {V : GL (Fin m) ℤ} {d : Fin r → ℤ}
    (hSNF : (U : Matrix (Fin n) (Fin n) ℤ) * A * (V : Matrix (Fin m) (Fin m) ℤ) =
      Matrix.rectDiagonal n m d) : (A.map (Int.cast : ℤ → ℝ)).rank ≤ r := by
  let U_R : Matrix (Fin n) (Fin n) ℝ := (U : Matrix (Fin n) (Fin n) ℤ).map Int.cast
  let V_R : Matrix (Fin m) (Fin m) ℝ := (V : Matrix (Fin m) (Fin m) ℤ).map Int.cast
  let A_R : Matrix (Fin n) (Fin m) ℝ := A.map Int.cast
  have hSNF_R : U_R * A_R * V_R = Matrix.rectDiagonal n m (fun i ↦ (d i : ℝ)) := by
    rw [← map_mul_intCast, ← map_mul_intCast, hSNF, map_rectDiagonal]
  have hfac : Matrix.rectDiagonal n m (fun i ↦ (d i : ℝ)) =
      Matrix.rectDiagonal n r (fun i ↦ (d i : ℝ)) *
        Matrix.rectDiagonal r m (fun _ : Fin r ↦ (1 : ℝ)) := by
    simpa using (Matrix.rectDiagonal_mul_rectDiagonal n r m (fun i ↦ (d i : ℝ))
      (fun _ : Fin r ↦ (1 : ℝ))).symm
  have hrk : A_R.rank = (Matrix.rectDiagonal n m (fun i ↦ (d i : ℝ))).rank :=
    (Matrix.rank_mul_eq_right_of_isUnit_det U_R A_R (isUnit_det_map_gl U)).symm.trans
      ((Matrix.rank_mul_eq_left_of_isUnit_det V_R (U_R * A_R) (isUnit_det_map_gl V)).symm.trans
        (congrArg Matrix.rank hSNF_R))
  rw [show (A.map (Int.cast : ℤ → ℝ)).rank = A_R.rank from rfl, hrk, hfac]
  exact (Matrix.rank_mul_le_right _ _).trans
    ((Matrix.rank_le_card_height _).trans (Fintype.card_fin r).le)

/-- The columns of a lattice Gale dual $D$ are linearly independent over $\mathbb{Z}$. -/
theorem IsLatticeGaleDual.linearIndependent_int_cols {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) :
    LinearIndependent ℤ D.col := by
  rw [linearIndependent_iff']; intro s c hc j hj
  have hmul : D *ᵥ (fun k ↦ if k ∈ s then c k else 0) = D *ᵥ 0 := by
    rw [mulVec_zero]; ext i
    calc ∑ k : Fin (m - n), D i k * (if k ∈ s then c k else 0)
        = ∑ k : Fin (m - n), if k ∈ s then c k * D i k else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      _ = (∑ k ∈ s, c k • D.col k) i := by simp [Finset.sum_ite_mem, Finset.sum_apply]
      _ = 0 := by rw [hc, Pi.zero_apply]
  simpa [hj] using congrFun (hD.mulVec_injective hmul) j

/-- The columns of a lattice Gale dual $D$ are linearly independent over $\mathbb{R}$. -/
theorem IsLatticeGaleDual.linearIndependent_cols {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) :
    LinearIndependent ℝ (D.map (Int.cast : ℤ → ℝ)).col := by
  have hZ : LinearIndependent ℤ Dᵀ.row := hD.linearIndependent_int_cols
  exact (Matrix.linearIndependent_map_algebraMap_row_iff (S := ℝ) (A := Dᵀ)).mpr hZ

/-- Every lattice Gale dual $D \in \mathbb{Z}^{m \times (m - n)}$ has real rank $m - n$. -/
theorem IsLatticeGaleDual.rank_eq {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) :
    (D.map (Int.cast : ℤ → ℝ)).rank = m - n := by
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hD.linearIndependent_cols
  rw [Fintype.card_fin, Set.finrank] at hcard; rw [Matrix.rank_eq_finrank_span_cols, ← hcard]

/-- The transpose $D^T$ of a lattice Gale dual has real rank $m - n$. -/
theorem IsLatticeGaleDual.rank_transpose_eq {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) :
    (Dᵀ.map (Int.cast : ℤ → ℝ)).rank = m - n := by
  rw [show Dᵀ.map (Int.cast : ℤ → ℝ) = (D.map (Int.cast : ℤ → ℝ))ᵀ from rfl,
    Matrix.rank_transpose, hD.rank_eq]

/-- Over $\mathbb{R}$, the column range of a lattice Gale dual $D$ equals the kernel of $A$. -/
theorem IsLatticeGaleDual.ker_map_eq_range_map {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) :
    LinearMap.ker (A.map (Int.cast : ℤ → ℝ)).mulVecLin =
      LinearMap.range (D.map (Int.cast : ℤ → ℝ)).mulVecLin := by
  let A_Q : Matrix (Fin n) (Fin m) ℚ := A.map Int.cast
  let D_Q : Matrix (Fin m) (Fin (m - n)) ℚ := D.map Int.cast
  let A_R : Matrix (Fin n) (Fin m) ℝ := A.map Int.cast
  let D_R : Matrix (Fin m) (Fin (m - n)) ℝ := D.map Int.cast
  have hker_Q : LinearMap.ker A_Q.mulVecLin = LinearMap.range D_Q.mulVecLin := by
    refine le_antisymm ?_ (by rintro y ⟨u, rfl⟩; rw [LinearMap.mem_ker, mulVecLin_apply,
      mulVecLin_apply, mulVec_mulVec, map_mul_eq_zero hD.mul_eq_zero, zero_mulVec])
    intro x hx; let N : ℕ := ∏ j : Fin m, (x j).den
    have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (x j).pos).ne'
    let z : Fin m → ℤ := fun j ↦ (x j).num * ↑(N / (x j).den)
    have hz_eq : (fun j : Fin m ↦ (z j : ℚ)) = (N : ℚ) • x := by
      ext j; have hdvd : (x j).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hden : ((x j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x j).pos.ne'
      simp only [z, Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
      rw [Nat.cast_div hdvd hden, ← Rat.mul_den_eq_num, mul_assoc, mul_div_cancel₀ _ hden, mul_comm]
    obtain ⟨u, hu⟩ := (hD.mem_ker_iff z).mp (by
      have hAz_Q : A_Q *ᵥ (fun j ↦ (z j : ℚ)) = 0 := by
        rw [hz_eq, mulVec_smul, show A_Q *ᵥ x = 0 from hx, smul_zero]
      ext i; exact Int.cast_injective (α := ℚ)
        (by simpa [A_Q, Matrix.mulVec, dotProduct] using congrFun hAz_Q i))
    refine ⟨((N : ℚ)⁻¹) • (fun k ↦ (u k : ℚ)), ?_⟩
    have hDu : D_Q *ᵥ (fun k ↦ (u k : ℚ)) = (N : ℚ) • x := by
      rw [← hz_eq, ← hu]; ext i; simp [D_Q, Matrix.mulVec, dotProduct]
    rw [mulVecLin_apply, mulVec_smul, hDu, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
  have hQ_dim := LinearMap.finrank_range_add_finrank_ker A_Q.mulVecLin
  have hR_dim := LinearMap.finrank_range_add_finrank_ker A_R.mulVecLin
  have hA_rk : A_R.rank = A_Q.rank := by
    rw [show A_R = A_Q.map (algebraMap ℚ ℝ) by ext; simp [A_R, A_Q], Matrix.rank_map]
  have hD_rk : D_R.rank = D_Q.rank := by
    rw [show D_R = D_Q.map (algebraMap ℚ ℝ) by ext; simp [D_R, D_Q], Matrix.rank_map]
  rw [hker_Q, ← Matrix.rank, ← Matrix.rank, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hQ_dim
  rw [← Matrix.rank, hA_rk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hR_dim
  change LinearMap.ker A_R.mulVecLin = LinearMap.range D_R.mulVecLin
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro y ⟨u, rfl⟩; rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      map_mul_eq_zero hD.mul_eq_zero, zero_mulVec]
  · rw [← Matrix.rank, hD_rk]; omega

/-- **Existence of a lattice Gale dual**: every $n \times m$ integer matrix $A$ of real rank $n$
admits a lattice Gale dual $D \in \mathbb{Z}^{m \times (m - n)}$, formed from the last $m - n$
columns of the right unimodular factor in a rectangular integer Smith normal form. -/
theorem exists_latticeGaleDual {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    ∃ D : Matrix (Fin m) (Fin (m - n)) ℤ, IsLatticeGaleDual A D := by
  obtain ⟨r, hrn, hrm, U, V, d, hd_pos, _, hSNF⟩ := Matrix.exists_rect_smith_normal_form A
  have hr_eq : r = n := le_antisymm hrn (hrank ▸ rank_le_of_rect_snf hSNF)
  subst hr_eq
  let D : Matrix (Fin m) (Fin (m - r)) ℤ :=
    Matrix.of fun i k ↦ (V : Matrix (Fin m) (Fin m) ℤ) i ⟨r + k.1, by omega⟩
  let extU (u : Fin (m - r) → ℤ) : Fin m → ℤ :=
    fun j ↦ if h : r ≤ (j : ℕ) then u ⟨(j : ℕ) - r, by omega⟩ else 0
  have hD_mulVec (u : Fin (m - r) → ℤ) : D *ᵥ u = (V : Matrix (Fin m) (Fin m) ℤ) *ᵥ extU u := by
    ext i; simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply]; symm
    refine Finset.sum_bij_ne_zero
      (fun j _ hj ↦ ⟨(j : ℕ) - r, by
        have h1 : r ≤ (j : ℕ) := by_contra fun h ↦ hj (by simp [extU, h])
        have hjt := j.isLt; omega⟩) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ hj₁ j₂ _ hj₂ heq ↦ by
        have h1 : r ≤ (j₁ : ℕ) := by_contra fun h ↦ hj₁ (by simp [extU, h])
        have h2 : r ≤ (j₂ : ℕ) := by_contra fun h ↦ hj₂ (by simp [extU, h])
        exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      (fun k _ hk ↦ ⟨⟨r + k.1, by omega⟩, Finset.mem_univ _, by
        have hsub : (⟨(r + k.1) - r, by omega⟩ : Fin (m - r)) = k := Fin.ext (by dsimp; omega)
        simpa [extU, hsub] using hk, Fin.ext (by dsimp; omega)⟩)
      (fun j _ hj ↦ by
        have h1 : r ≤ (j : ℕ) := by_contra fun h ↦ hj (by simp [extU, h])
        have hjt := j.isLt; simp only [extU, h1, ↓reduceDIte]
        rw [show (⟨r + ((j : ℕ) - r), by omega⟩ : Fin m) = j from Fin.ext (by dsimp; omega)])
  have hV_inj : Function.Injective ((V : Matrix (Fin m) (Fin m) ℤ).mulVec) := fun _ _ hy ↦ by
    simpa [Matrix.mulVec_mulVec] using congrArg (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ).mulVec hy
  refine ⟨D, fun _ _ hu ↦ ?_, fun x ↦ ?_⟩
  · rw [hD_mulVec, hD_mulVec] at hu; ext k
    simpa [extU] using congrFun (hV_inj hu) ⟨r + k.1, by omega⟩
  · let y : Fin m → ℤ := (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) *ᵥ x
    have hx_eq : x = (V : Matrix (Fin m) (Fin m) ℤ) *ᵥ y := by simp [y, Matrix.mulVec_mulVec]
    have hAx_iff : A *ᵥ x = 0 ↔ Matrix.rectDiagonal r m d *ᵥ y = 0 := by
      rw [show Matrix.rectDiagonal r m d *ᵥ y = (U : Matrix (Fin r) (Fin r) ℤ) *ᵥ (A *ᵥ x) by
        simp [← hSNF, y, Matrix.mulVec_mulVec, Matrix.mul_assoc]]
      exact ⟨fun h ↦ by rw [h, Matrix.mulVec_zero], fun h ↦ by
        simpa [Matrix.mulVec_mulVec] using congrArg (↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ).mulVec h⟩
    rw [hAx_iff]; refine ⟨fun hrect ↦ ⟨fun k ↦ y ⟨r + k.1, by omega⟩, ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    · rw [hD_mulVec, hx_eq]; congr 1; ext j
      by_cases hj : r ≤ (j : ℕ)
      · have hjt := j.isLt; simp [extU, hj]
      · simp only [extU, hj, ↓reduceDIte]; have hjlt : (j : ℕ) < r := Nat.lt_of_not_ge hj
        have hi := congrFun hrect ⟨(j : ℕ), hjlt⟩
        rw [Matrix.rectDiagonal_mulVec_apply, dite_eq_left ⟨hjlt, lt_of_lt_of_le hjlt hrm⟩] at hi
        exact ((mul_eq_zero.mp hi).resolve_left (hd_pos ⟨(j : ℕ), hjlt⟩).ne').symm
    · rw [hD_mulVec, hx_eq] at hu; ext i
      rw [Matrix.rectDiagonal_mulVec_apply, dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hrm⟩,
        Pi.zero_apply, show y ⟨i.1, lt_of_lt_of_le i.isLt hrm⟩ = 0 by
          rw [← hV_inj hu]; simp [extU, Nat.not_le.mpr i.isLt], mul_zero]

end LatticeGaleDual

/-! ### 2. Smith normal form and lattice index -/

section SmithNormalFormIndex

/-- The additive subgroup $\mathrm{span}_{\mathbb{Z}}(A) \le \mathbb{Z}^\iota$ generated by the
columns of an integer matrix $A : \mathrm{Matrix}\,\iota\,\kappa\,\mathbb{Z}$. -/
def colSubgroup {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) : AddSubgroup (ι → ℤ) :=
  (LinearMap.range A.mulVecLin).toAddSubgroup

/-- Definitional characterization of `colSubgroup`. -/
theorem colSubgroup_def {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) :
    colSubgroup A = (LinearMap.range A.mulVecLin).toAddSubgroup := rfl

/-- Membership criterion for `colSubgroup`. -/
@[simp]
theorem mem_colSubgroup_iff {ι κ : Type*} [Fintype κ] {A : Matrix ι κ ℤ} {v : ι → ℤ} :
    v ∈ colSubgroup A ↔ ∃ x : κ → ℤ, A *ᵥ x = v := Iff.rfl

/-- For square integer matrices, `colSubgroup A` coincides with `Matrix.intLatticeSubgroup A`. -/
theorem colSubgroup_eq_intLatticeSubgroup {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) :
    colSubgroup A = Matrix.intLatticeSubgroup A := rfl

/-- Restricting columns shrinks the integer column subgroup. -/
theorem colSubgroup_submatrix_le {ι κ κ₀ : Type*} [Fintype κ] [Fintype κ₀]
    (A : Matrix ι κ ℤ) (c : κ₀ → κ) : colSubgroup (A.submatrix id c) ≤ colSubgroup A := by
  let _ : DecidableEq κ := Classical.decEq κ
  rintro v ⟨w, rfl⟩; refine ⟨fun j ↦ ∑ k : κ₀, if c k = j then w k else 0, ?_⟩
  ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Finset.mul_sum, id_eq]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The saturation $\mathrm{span}_{\mathbb{R}}(A) \cap \mathbb{Z}^\iota$ of the integer column
lattice of $A : \mathrm{Matrix}\,\iota\,\kappa\,\mathbb{Z}$ inside $\mathbb{Z}^\iota$. -/
def satColSubgroup {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) :
    AddSubgroup (ι → ℤ) where
  carrier := {v : ι → ℤ |
    (fun i ↦ (v i : ℝ)) ∈ LinearMap.range (A.map (Int.cast : ℤ → ℝ)).mulVecLin}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, show (fun i : ι ↦ ((0 : ι → ℤ) i : ℝ)) = 0 from by ext; simp]
    exact Submodule.zero_mem _
  add_mem' := fun {a b} ha hb ↦ by
    rw [Set.mem_ofPred_eq,
      show (fun i ↦ ((a + b) i : ℝ)) = (fun i ↦ (a i : ℝ)) + fun i ↦ (b i : ℝ) from by
        ext i; simp]
    exact (LinearMap.range (A.map (Int.cast : ℤ → ℝ)).mulVecLin).add_mem ha hb
  neg_mem' := fun {a} ha ↦ by
    rw [Set.mem_ofPred_eq,
      show (fun i ↦ ((-a) i : ℝ)) = -(fun i ↦ (a i : ℝ)) from by ext i; simp]
    exact (LinearMap.range (A.map (Int.cast : ℤ → ℝ)).mulVecLin).neg_mem ha

/-- Definitional characterization of `satColSubgroup`. -/
theorem satColSubgroup_def {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) :
    (satColSubgroup A : Set (ι → ℤ)) =
      {v : ι → ℤ |
        (fun i ↦ (v i : ℝ)) ∈ LinearMap.range (A.map (Int.cast : ℤ → ℝ)).mulVecLin} := rfl

/-- Membership criterion for `satColSubgroup`. -/
@[simp]
theorem mem_satColSubgroup_iff {ι κ : Type*} [Fintype κ]
    {A : Matrix ι κ ℤ} {v : ι → ℤ} :
    v ∈ satColSubgroup A ↔
      ∃ x : κ → ℝ, (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i ↦ (v i : ℝ) := Iff.rfl

/-- The integer column subgroup is contained in its saturation. -/
theorem colSubgroup_le_satColSubgroup {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℤ) : colSubgroup A ≤ satColSubgroup A := by
  intro v hv; obtain ⟨x, rfl⟩ := mem_colSubgroup_iff.mp hv
  refine ⟨fun j ↦ (x j : ℝ), ?_⟩; ext i; simp [Matrix.mulVec, dotProduct]

private lemma minorGcd_submatrix_equiv_left' {α β γ R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [CommRing R] [NormalizedGCDMonoid R] (e : α ≃ β)
    (M : Matrix β γ R) : (M.submatrix e id).minorGcd = M.minorGcd :=
  dvd_antisymm_of_normalize_eq (Matrix.normalize_minorGcd _) (Matrix.normalize_minorGcd _)
    (Matrix.dvd_minorGcd_iff.mpr fun f ↦ by
      have hd := Matrix.minorGcd_dvd (M.submatrix e id) (e.toEmbedding.trans f)
      rwa [← (by ext b₁ b₂; simp : ((M.submatrix e id).submatrix id
        (e.toEmbedding.trans f)).submatrix e.symm e.symm = M.submatrix id f),
        Matrix.det_submatrix_equiv_self])
    (Matrix.dvd_minorGcd_iff.mpr fun g ↦ by
      have hd := Matrix.minorGcd_dvd M (e.symm.toEmbedding.trans g)
      rwa [← (by ext a₁ a₂; simp : (M.submatrix id (e.symm.toEmbedding.trans g)).submatrix e e =
        (M.submatrix e id).submatrix id g), Matrix.det_submatrix_equiv_self])

private lemma minorGcd_submatrix_equiv_right' {α β γ R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [Fintype γ] [CommRing R] [NormalizedGCDMonoid R] (e : β ≃ γ) (M : Matrix α γ R) :
    (M.submatrix id e).minorGcd = M.minorGcd :=
  dvd_antisymm_of_normalize_eq (Matrix.normalize_minorGcd _) (Matrix.normalize_minorGcd _)
    (Matrix.dvd_minorGcd_iff.mpr fun f ↦ by
      have hd := Matrix.minorGcd_dvd (M.submatrix id e) (f.trans e.symm.toEmbedding)
      rwa [show (M.submatrix id e).submatrix id (f.trans e.symm.toEmbedding) = M.submatrix id f
        from by ext a b; simp] at hd)
    (Matrix.dvd_minorGcd_iff.mpr fun g ↦ by
      have hd := Matrix.minorGcd_dvd M (g.trans e.toEmbedding)
      rwa [show M.submatrix id (g.trans e.toEmbedding) = (M.submatrix id e).submatrix id g
        from by ext a b; simp] at hd)

private lemma minorGcd_dvd_transpose {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [CommRing R] [NormalizedGCDMonoid R] (hc : Fintype.card α = Fintype.card β)
    (M : Matrix α β R) : M.minorGcd ∣ Mᵀ.minorGcd := by
  rw [Matrix.dvd_minorGcd_iff]; intro e
  let σ : β ≃ α := Equiv.ofBijective e
    ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, hc.symm⟩)
  rw [← Matrix.det_transpose, show (Mᵀ.submatrix id e)ᵀ =
    (M.submatrix id σ.symm.toEmbedding).submatrix σ σ from by ext b₁ b₂; simp [σ],
    Matrix.det_submatrix_equiv_self]
  exact Matrix.minorGcd_dvd M σ.symm.toEmbedding

/-- Transposing a square matrix over a commutative normalized GCD monoid preserves `minorGcd`. -/
theorem minorGcd_transpose {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] [NormalizedGCDMonoid R] (hcard : Fintype.card ι = Fintype.card κ)
    (A : Matrix ι κ R) : Aᵀ.minorGcd = A.minorGcd :=
  dvd_antisymm_of_normalize_eq (Matrix.normalize_minorGcd _) (Matrix.normalize_minorGcd _)
    (minorGcd_dvd_transpose hcard.symm Aᵀ) (minorGcd_dvd_transpose hcard A)

/-- For a rectangular matrix `A : Matrix ι κ R`, the maximal-minor gcd (over `min |ι| |κ|` minors)
is invariant under transposition (`g(A) = g(Aᵀ)` in Remark `\ref{remark:mofs2}`). -/
theorem minorGcd_transpose_rect {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [CommRing R] [NormalizedGCDMonoid R] (A : Matrix ι κ R) :
    (if Fintype.card ι ≤ Fintype.card κ then A.minorGcd else Aᵀ.minorGcd) =
      if Fintype.card κ ≤ Fintype.card ι then Aᵀ.minorGcd else A.minorGcd := by
  rcases lt_trichotomy (Fintype.card ι) (Fintype.card κ) with h | h | h
  · simp [h.le, not_le.mpr h]
  · simp [h, minorGcd_transpose h A]
  · simp [h.le, not_le.mpr h]

/-- For `D : Matrix (Fin m) (Fin r) ℤ` and row subset `F : Finset (Fin m)`,
`Dᵀ.submatrixMinorGcd F` equals the row-maximal `minorGcd` of `D.submatrix Subtype.val id`. -/
theorem submatrixMinorGcd_transpose {m r : ℕ} (D : Matrix (Fin m) (Fin r) ℤ)
    (F : Finset (Fin m)) :
    Dᵀ.submatrixMinorGcd F = (D.submatrix (Subtype.val : F → Fin m) id).minorGcd.natAbs := rfl

private lemma mem_colSubgroup_rectDiagonal_iff {n m r : ℕ} (hrn : r ≤ n) (hrm : r ≤ m)
    {d : Fin r → ℤ} {v : Fin n → ℤ} : v ∈ colSubgroup (Matrix.rectDiagonal n m d) ↔
      (∀ i : Fin r, d i ∣ v (Fin.castLE hrn i)) ∧ (∀ i : Fin n, r ≤ (i : ℕ) → v i = 0) := by
  rw [mem_colSubgroup_iff]; refine ⟨fun ⟨x, hx⟩ ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hd, hz⟩ ↦ ?_⟩
  · rw [← hx, Matrix.rectDiagonal_mulVec_apply, dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hrm⟩]
    exact dvd_mul_right _ _
  · rw [← hx, Matrix.rectDiagonal_mulVec_apply]; simp [Nat.not_lt.mpr hi]
  · refine ⟨fun j ↦ if hj : (j : ℕ) < r then v ⟨j, lt_of_lt_of_le hj hrn⟩ / d ⟨j, hj⟩ else 0, ?_⟩
    ext i; rw [Matrix.rectDiagonal_mulVec_apply]
    by_cases hi : (i : ℕ) < r
    · rw [dite_eq_left ⟨hi, lt_of_lt_of_le hi hrm⟩]; simp only [hi, ↓reduceDIte]
      exact Int.mul_ediv_cancel' (hd ⟨i, hi⟩)
    · rw [dite_eq_right (fun h ↦ hi h.1)]; exact (hz i (Nat.le_of_not_lt hi)).symm

private lemma mem_satColSubgroup_rectDiagonal_iff {n m r : ℕ} (hrn : r ≤ n) (hrm : r ≤ m)
    {d : Fin r → ℤ} (hd : ∀ i : Fin r, d i ≠ 0) {v : Fin n → ℤ} :
    v ∈ satColSubgroup (Matrix.rectDiagonal n m d) ↔ ∀ i : Fin n, r ≤ (i : ℕ) → v i = 0 := by
  rw [mem_satColSubgroup_iff]; refine ⟨fun ⟨x, hx⟩ i hi ↦ ?_, fun hz ↦ ?_⟩
  · have hiR := congrFun hx i
    rw [map_rectDiagonal, Matrix.rectDiagonal_mulVec_apply] at hiR
    simp only [Nat.not_lt.mpr hi, false_and, ↓reduceDIte] at hiR
    exact Int.cast_injective (by simpa using hiR.symm : ((v i : ℝ) : ℝ) = ((0 : ℤ) : ℝ))
  · refine ⟨fun j ↦ if hj : (j : ℕ) < r then
      (v ⟨j, lt_of_lt_of_le hj hrn⟩ : ℝ) / (d ⟨j, hj⟩ : ℝ) else 0, ?_⟩
    ext i; rw [map_rectDiagonal, Matrix.rectDiagonal_mulVec_apply]
    by_cases hi : (i : ℕ) < r
    · rw [dite_eq_left ⟨hi, lt_of_lt_of_le hi hrm⟩]; simp only [hi, ↓reduceDIte]
      exact mul_div_cancel₀ _ (Int.cast_ne_zero.mpr (hd ⟨i, hi⟩))
    · rw [dite_eq_right (fun h ↦ hi h.1), hz i (Nat.le_of_not_lt hi), Int.cast_zero]

/-- **Smith normal form lattice index**:
$|\mathrm{sat}(A) / \mathrm{span}_{\mathbb{Z}}(A)| = \prod_i |d_i|$ for an integer SNF
$U A V = \mathrm{rectDiagonal}(n, m, d)$ with nonzero diagonal entries $d$. -/
theorem natCard_quotient_satColSubgroup_eq_prod_snf {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hrn : r ≤ n) (hrm : r ≤ m) {U : GL (Fin n) ℤ} {V : GL (Fin m) ℤ} {d : Fin r → ℤ}
    (hd : ∀ i : Fin r, d i ≠ 0) (hSNF : (U : Matrix (Fin n) (Fin n) ℤ) * A *
      (V : Matrix (Fin m) (Fin m) ℤ) = Matrix.rectDiagonal n m d) :
    Nat.card (satColSubgroup A ⧸ (colSubgroup A).addSubgroupOf (satColSubgroup A)) =
      ∏ i : Fin r, (d i).natAbs := by
  let S : Matrix (Fin n) (Fin m) ℤ := Matrix.rectDiagonal n m d
  let U_M : Matrix (Fin n) (Fin n) ℤ := U
  let Uinv_M : Matrix (Fin n) (Fin n) ℤ := ↑U⁻¹
  let eU : (Fin n → ℤ) ≃+ (Fin n → ℤ) :=
    { toFun := U_M.mulVec, invFun := Uinv_M.mulVec
      left_inv := fun x ↦ by simp [U_M, Uinv_M, Matrix.mulVec_mulVec]
      right_inv := fun x ↦ by simp [U_M, Uinv_M, Matrix.mulVec_mulVec]
      map_add' := fun _ _ ↦ mulVec_add _ _ _ }
  have hmap_col : (colSubgroup A).map (eU : (Fin n → ℤ) →+ (Fin n → ℤ)) = colSubgroup S := by
    ext v; simp only [AddSubgroup.mem_map, mem_colSubgroup_iff, eU]; constructor
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩; refine ⟨(↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) *ᵥ x, ?_⟩
      change S *ᵥ ((↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) *ᵥ x) = U_M *ᵥ (A *ᵥ x)
      simp [S, ← hSNF, U_M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · rintro ⟨y, rfl⟩; refine ⟨A *ᵥ ((V : Matrix (Fin m) (Fin m) ℤ) *ᵥ y), ⟨_, rfl⟩, ?_⟩
      change U_M *ᵥ (A *ᵥ ((V : Matrix (Fin m) (Fin m) ℤ) *ᵥ y)) = S *ᵥ y
      simp [S, ← hSNF, U_M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hmap_sat : (satColSubgroup A).map (eU : (Fin n → ℤ) →+ (Fin n → ℤ)) = satColSubgroup S := by
    let U_R : Matrix (Fin n) (Fin n) ℝ := U_M.map Int.cast
    let Uinv_R : Matrix (Fin n) (Fin n) ℝ := Uinv_M.map Int.cast
    let V_R : Matrix (Fin m) (Fin m) ℝ := (V : Matrix (Fin m) (Fin m) ℤ).map Int.cast
    let Vinv_R : Matrix (Fin m) (Fin m) ℝ := (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ).map Int.cast
    have hSNF_R : S.map Int.cast = U_R * A.map Int.cast * V_R := by
      rw [← map_mul_intCast, ← map_mul_intCast, hSNF]
    have hV_inv : V_R * Vinv_R = 1 := by
      rw [← map_mul_intCast, Units.mul_inv]; ext i j
      simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    have hU_inv : Uinv_R * U_R = 1 := by
      rw [← map_mul_intCast, Units.inv_mul]; ext i j
      simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    ext v; simp only [AddSubgroup.mem_map, mem_satColSubgroup_iff, eU]; constructor
    · rintro ⟨w, ⟨x, hx⟩, rfl⟩; refine ⟨Vinv_R *ᵥ x, ?_⟩
      change S.map Int.cast *ᵥ (Vinv_R *ᵥ x) = fun i ↦ ((U_M *ᵥ w) i : ℝ)
      rw [hSNF_R, Matrix.mulVec_mulVec, Matrix.mul_assoc, hV_inv, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hx]; ext i; simp [U_R, Matrix.mulVec, dotProduct]
    · rintro ⟨y, hy⟩
      refine ⟨Uinv_M *ᵥ v, ⟨V_R *ᵥ y, ?_⟩, by simp [U_M, Uinv_M, Matrix.mulVec_mulVec]⟩
      have lhs_eq : A.map (Int.cast : ℤ → ℝ) *ᵥ (V_R *ᵥ y) = Uinv_R *ᵥ (S.map Int.cast *ᵥ y) := by
        calc A.map Int.cast *ᵥ (V_R *ᵥ y)
            = (Uinv_R * U_R) *ᵥ (A.map Int.cast *ᵥ (V_R *ᵥ y)) := by rw [hU_inv, Matrix.one_mulVec]
          _ = Uinv_R *ᵥ ((U_R * A.map Int.cast * V_R) *ᵥ y) := by
                simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = Uinv_R *ᵥ (S.map Int.cast *ᵥ y) := by rw [← hSNF_R]
      rw [lhs_eq, hy]; ext i; simp [Uinv_R, Matrix.mulVec, dotProduct]
  have hrel : Nat.card (satColSubgroup A ⧸ (colSubgroup A).addSubgroupOf (satColSubgroup A)) =
      Nat.card (satColSubgroup S ⧸ (colSubgroup S).addSubgroupOf (satColSubgroup S)) := by
    rw [← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card]
    change (colSubgroup A).relIndex (satColSubgroup A) = (colSubgroup S).relIndex (satColSubgroup S)
    rw [← hmap_col, ← hmap_sat]
    exact (AddSubgroup.relIndex_map_map_of_injective _ _ eU.injective).symm
  rw [hrel]
  let φ : satColSubgroup S →+ (∀ i : Fin r, ZMod (d i).natAbs) :=
    { toFun := fun v i ↦ (v.1 (Fin.castLE hrn i) : ZMod (d i).natAbs)
      map_zero' := by ext i; simp, map_add' := fun u v ↦ by ext i; simp }
  have hφ_surj : Function.Surjective φ := fun α ↦ by
    choose z hz using fun i : Fin r ↦ ZMod.intCast_surjective (α i)
    let v : Fin n → ℤ := fun j ↦ if hj : (j : ℕ) < r then z ⟨j, hj⟩ else 0
    exact ⟨⟨v, (mem_satColSubgroup_rectDiagonal_iff hrn hrm hd).mpr fun j hj ↦ by
      simp [v, Nat.not_lt.mpr hj]⟩, funext fun i ↦ by simp [φ, v, i.isLt, hz i]⟩
  have hφ_ker : φ.ker = (colSubgroup S).addSubgroupOf (satColSubgroup S) := by
    ext ⟨v, hv⟩; rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf,
      mem_colSubgroup_rectDiagonal_iff hrn hrm,
      and_iff_left ((mem_satColSubgroup_rectDiagonal_iff hrn hrm hd).mp hv), funext_iff]
    refine forall_congr' fun i ↦ ?_
    change (v (Fin.castLE hrn i) : ZMod (d i).natAbs) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
  let _ : ∀ i : Fin r, NeZero (d i).natAbs := fun i ↦ ⟨Int.natAbs_ne_zero.mpr (hd i)⟩
  rw [Nat.card_congr ((QuotientAddGroup.quotientAddEquivOfEq hφ_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (d i).natAbs

/-- When `A : Matrix ι κ ℤ` has full row rank `Fintype.card ι`, `satColSubgroup A = ⊤`. -/
theorem satColSubgroup_eq_top_of_fullRowRank {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℤ} (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ι) :
    satColSubgroup A = ⊤ := by
  rw [eq_top_iff]; intro v _
  change (fun i ↦ (v i : ℝ)) ∈ LinearMap.range (A.map (Int.cast : ℤ → ℝ)).mulVecLin
  rw [Submodule.eq_top_of_finrank_eq
    (hrank.trans (Module.finrank_fintype_fun_eq_card ℝ (η := ι)).symm)]; exact Submodule.mem_top

/-- For a full-row-rank integer matrix `A : Matrix ι κ ℤ`,
`Nat.card ((ι → ℤ) ⧸ colSubgroup A) = A.minorGcd.natAbs`. -/
theorem natCard_quotient_colSubgroup_of_fullRowRank {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {A : Matrix ι κ ℤ} (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ι) :
    Nat.card ((ι → ℤ) ⧸ colSubgroup A) = A.minorGcd.natAbs := by
  let k : ℕ := Fintype.card ι
  let e₁ : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let e₂ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let A' : Matrix (Fin k) (Fin (Fintype.card κ)) ℤ := A.submatrix e₁ e₂
  have hrank' : (A'.map (Int.cast : ℤ → ℝ)).rank = k := by
    rw [show A'.map (Int.cast : ℤ → ℝ) = (A.map (Int.cast : ℤ → ℝ)).submatrix e₁ e₂ from rfl,
      Matrix.rank_submatrix, hrank]
  have hgcd' : A'.minorGcd = A.minorGcd := by
    change ((A.submatrix id e₂).submatrix e₁ id).minorGcd = A.minorGcd
    rw [minorGcd_submatrix_equiv_left', minorGcd_submatrix_equiv_right']
  let ePi : (Fin k → ℤ) ≃+ (ι → ℤ) :=
    { toFun := fun w i ↦ w (e₁.symm i), invFun := fun v j ↦ v (e₁ j)
      left_inv := fun w ↦ by ext j; simp, right_inv := fun v ↦ by ext i; simp
      map_add' := fun _ _ ↦ rfl }
  have hmap_col : (colSubgroup A').map (ePi : (Fin k → ℤ) →+ (ι → ℤ)) = colSubgroup A := by
    ext v; simp only [AddSubgroup.mem_map, mem_colSubgroup_iff, ePi]; constructor
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩; refine ⟨fun j ↦ x (e₂.symm j), ?_⟩; ext i
      simpa [A', Matrix.mulVec, dotProduct] using (Fintype.sum_equiv e₂
        (fun s ↦ A i (e₂ s) * x s) (fun j ↦ A i j * x (e₂.symm j)) fun s ↦ by simp).symm
    · rintro ⟨y, rfl⟩; refine ⟨A' *ᵥ (fun s ↦ y (e₂ s)), ⟨_, rfl⟩, ?_⟩; ext i
      simpa [A', Matrix.mulVec, dotProduct] using Fintype.sum_equiv e₂
        (fun s ↦ A i (e₂ s) * y (e₂ s)) (fun j ↦ A i j * y j) fun _ ↦ rfl
  rw [show Nat.card ((ι → ℤ) ⧸ colSubgroup A) = Nat.card ((Fin k → ℤ) ⧸ colSubgroup A') from by
    rw [← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card, ← hmap_col,
      AddSubgroup.index_map_equiv], ← hgcd']
  obtain ⟨r, hrn, hrm, U, V, d, hd_pos, _, hSNF⟩ := Matrix.exists_rect_smith_normal_form A'
  have hr_eq : r = k := le_antisymm hrn (hrank' ▸ rank_le_of_rect_snf hSNF)
  subst hr_eq
  have htop : satColSubgroup A' = ⊤ :=
    satColSubgroup_eq_top_of_fullRowRank (hrank'.trans (Fintype.card_fin k).symm)
  have hrel : Nat.card ((Fin k → ℤ) ⧸ colSubgroup A') =
      Nat.card (satColSubgroup A' ⧸ (colSubgroup A').addSubgroupOf (satColSubgroup A')) := by
    rw [← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card]
    change (colSubgroup A').index = (colSubgroup A').relIndex (satColSubgroup A')
    rw [htop, AddSubgroup.relIndex_top_right]
  rw [hrel, natCard_quotient_satColSubgroup_eq_prod_snf le_rfl hrm (fun i ↦ (hd_pos i).ne') hSNF,
    Matrix.minorGcd_eq_prod_of_rect_smith_normal_form hrm (fun i ↦ (hd_pos i).le) hSNF,
    ← Int.natCast_inj]
  push_cast; rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hd_pos i).le)]
  exact Finset.prod_congr rfl fun i _ ↦ abs_of_nonneg (hd_pos i).le

/-- For a full-column-rank integer matrix `A : Matrix (Fin n) (Fin m) ℤ` (`rank A = m`), the
quotient of `satColSubgroup A` by `colSubgroup A` has cardinality `Aᵀ.minorGcd.natAbs`. -/
theorem natCard_quotient_satColSubgroup_of_fullColRank {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = m) :
    Nat.card (satColSubgroup A ⧸ (colSubgroup A).addSubgroupOf (satColSubgroup A)) =
      Aᵀ.minorGcd.natAbs := by
  obtain ⟨r, hrn, hrm, U, V, d, hd_pos, _, hSNF⟩ := Matrix.exists_rect_smith_normal_form A
  have hr_eq : r = m := le_antisymm hrm (hrank ▸ rank_le_of_rect_snf hSNF)
  subst hr_eq
  have hSNF_T : (LatticePolytope.transposeGL V : Matrix (Fin r) (Fin r) ℤ) * Aᵀ *
      (LatticePolytope.transposeGL U : Matrix (Fin n) (Fin n) ℤ) = Matrix.rectDiagonal r n d := by
    rw [LatticePolytope.coe_transposeGL, LatticePolytope.coe_transposeGL,
      ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc, hSNF,
      Matrix.rectDiagonal_transpose]
  rw [natCard_quotient_satColSubgroup_eq_prod_snf hrn le_rfl (fun i ↦ (hd_pos i).ne') hSNF,
    Matrix.minorGcd_eq_prod_of_rect_smith_normal_form hrn (fun i ↦ (hd_pos i).le) hSNF_T,
    ← Int.natCast_inj]
  push_cast; rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hd_pos i).le)]
  exact Finset.prod_congr rfl fun i _ ↦ abs_of_nonneg (hd_pos i).le

/-- Every lattice Gale dual `D` of `A` has `Dᵀ.minorGcd = 1`. -/
theorem IsLatticeGaleDual.minorGcd_transpose_eq_one {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) : Dᵀ.minorGcd = 1 := by
  have hsat : satColSubgroup D = colSubgroup D := by
    refine le_antisymm ?_ (colSubgroup_le_satColSubgroup D)
    intro v hv
    obtain ⟨y, hy⟩ := mem_satColSubgroup_iff.mp hv
    have hAv_R : (A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (v j : ℝ)) = 0 := by
      rw [← hy, Matrix.mulVec_mulVec, map_mul_eq_zero hD.mul_eq_zero, zero_mulVec]
    exact (hD.mem_ker_iff v).mp (funext fun i ↦ Int.cast_injective (α := ℝ)
      (by simpa [Matrix.mulVec, dotProduct] using congrFun hAv_R i))
  have hcard :
      Nat.card (satColSubgroup D ⧸ (colSubgroup D).addSubgroupOf (satColSubgroup D)) = 1 := by
    rw [← AddSubgroup.index_eq_card, hsat, AddSubgroup.addSubgroupOf_self, AddSubgroup.index_top]
  rw [natCard_quotient_satColSubgroup_of_fullColRank hD.rank_eq] at hcard
  rw [← Int.natAbs_of_nonneg (Matrix.minorGcd_nonneg Dᵀ), hcard]; rfl

/-- **Sufficient criterion for a lattice Gale dual** (Remark `\ref{remark:mofs2}`): if `A` has full
row rank `n`, `A * D = 0`, and `Dᵀ.minorGcd = 1`, then `IsLatticeGaleDual A D`. -/
theorem isLatticeGaleDual_of_mul_eq_zero_of_minorGcd_transpose_eq_one {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n) (hAD : A * D = 0)
    (hminor : Dᵀ.minorGcd = 1) : IsLatticeGaleDual A D := by
  have hZ : LinearIndependent ℤ Dᵀ.row :=
    Matrix.minorGcd_ne_zero_iff.mp (by rw [hminor]; decide)
  have hinj : Function.Injective D.mulVec := fun u₁ u₂ hu ↦ by
    have hsum : ∑ k : Fin (m - n), (u₁ k - u₂ k) • Dᵀ.row k = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using
        congrFun (by rw [mulVec_sub, hu, sub_self] : D *ᵥ (u₁ - u₂) = 0) i
    ext k; exact sub_eq_zero.mp (linearIndependent_iff'.mp hZ Finset.univ
      (fun k ↦ u₁ k - u₂ k) hsum k (Finset.mem_univ k))
  have hD_rk : (D.map (Int.cast : ℤ → ℝ)).rank = m - n := by
    have hR := (Matrix.linearIndependent_map_algebraMap_row_iff (S := ℝ) (A := Dᵀ)).mpr hZ
    rw [← Matrix.rank_transpose, show (D.map (Int.cast : ℤ → ℝ))ᵀ = Dᵀ.map (algebraMap ℤ ℝ)
      from by ext i j; rfl, hR.rank_matrix, Fintype.card_fin]
  have hnm : n ≤ m := hrank ▸ Matrix.rank_le_width (A.map (Int.cast : ℤ → ℝ))
  let A_R : Matrix (Fin n) (Fin m) ℝ := A.map Int.cast
  let D_R : Matrix (Fin m) (Fin (m - n)) ℝ := D.map Int.cast
  have hker_eq : LinearMap.range D_R.mulVecLin = LinearMap.ker A_R.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro y ⟨u, rfl⟩; rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
        map_mul_eq_zero hAD, zero_mulVec]
    · have hdim := LinearMap.finrank_range_add_finrank_ker A_R.mulVecLin
      rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
      rw [← Matrix.rank, hD_rk]; omega
  have htop : (colSubgroup D).addSubgroupOf (satColSubgroup D) = ⊤ := by
    rw [← AddSubgroup.index_eq_one, AddSubgroup.index_eq_card,
      natCard_quotient_satColSubgroup_of_fullColRank hD_rk, hminor]; rfl
  refine ⟨hinj, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨u, hu⟩ ↦ by
    rw [← hu, Matrix.mulVec_mulVec, hAD, zero_mulVec]⟩⟩
  have hx_sat : x ∈ satColSubgroup D := by
    change (fun j : Fin m ↦ (x j : ℝ)) ∈ LinearMap.range D_R.mulVecLin; rw [hker_eq,
      LinearMap.mem_ker, mulVecLin_apply]; ext i
    simpa [A_R, Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℝ) (congrFun hx i)
  exact AddSubgroup.mem_addSubgroupOf.mp
    (htop ▸ AddSubgroup.mem_top (⟨x, hx_sat⟩ : satColSubgroup D))

end SmithNormalFormIndex

/-! ### 3. Lemma: Gale duality for lattices -/

section LatticeGaleLemma

private lemma range_submatrix_rows_eq_top {m r : ℕ} {J : Type*} [Finite J]
    {D : Matrix (Fin m) (Fin r) ℤ} {f : J → Fin m}
    (hf : LinearIndependent ℝ (fun j : J ↦ (D.map (Int.cast : ℤ → ℝ)).row (f j))) :
    LinearMap.range ((D.submatrix f id).map (Int.cast : ℤ → ℝ)).mulVecLin = ⊤ := by
  let _ := Fintype.ofFinite J
  let D_J_R : Matrix J (Fin r) ℝ := (D.submatrix f id).map Int.cast
  have hcol : D_J_Rᵀ.col = fun j : J ↦ (D.map (Int.cast : ℤ → ℝ)).row (f j) := rfl
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hf
  rw [Set.finrank, ← hcol] at hcard
  have hrk : D_J_R.rank = Fintype.card J := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, ← hcard]
  exact Submodule.eq_top_of_finrank_eq (hrk.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)

private lemma mulVec_ite_split {α R : Type*} {m : ℕ} [CommSemiring R]
    (A : Matrix α (Fin m) R) (S : Finset (Fin m)) (v : S → R)
    (w : (Finset.univ \ S : Finset (Fin m)) → R) :
    A *ᵥ (fun j : Fin m ↦
      if h : j ∈ S then v ⟨j, h⟩ else w ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩) =
      A.submatrix id (Subtype.val : S → Fin m) *ᵥ v +
        A.submatrix id (Subtype.val : (Finset.univ \ S : Finset (Fin m)) → Fin m) *ᵥ w := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]; congr 1
  · rw [Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun j ↦ A i j * _)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  · rw [Finset.sum_subtype (Finset.univ \ S) (fun _ ↦ Iff.rfl) (fun j ↦ A i j * _)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [(Finset.mem_sdiff.mp j.2).2]

private lemma mulVec_submatrix_eq_of_compl_zero {α R : Type*} {m : ℕ} [CommSemiring R]
    (A : Matrix α (Fin m) R) (S : Finset (Fin m)) (x : Fin m → R)
    (hx : ∀ j ∈ Finset.univ \ S, x j = 0) :
    A.submatrix id (Subtype.val : S → Fin m) *ᵥ (fun j : S ↦ x j.1) = A *ᵥ x := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]; symm
  rw [← Finset.sum_sdiff (Finset.subset_univ S),
    Finset.sum_eq_zero (fun j hj ↦ by rw [hx j hj, mul_zero]), zero_add]
  exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun j ↦ A i j * x j)

/-- If the rows of `D` indexed by `ρc` are $\mathbb{R}$-linearly independent and `A` has full row
rank `n`, then the columns of `A` indexed by `ρ := Finset.univ \ ρc` span $\mathbb{R}^n$. -/
theorem submatrix_compl_span_eq_top_of_linearIndependent_rows {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n) (hD : IsLatticeGaleDual A D)
    {ρc : Finset (Fin m)}
    (hρc : LinearIndependent ℝ (fun i : ρc ↦ (D.map (Int.cast : ℤ → ℝ)).row i.1)) :
    LinearMap.range ((A.submatrix id
      (Subtype.val : (Finset.univ \ ρc : Finset (Fin m)) → Fin m)).map
      (Int.cast : ℤ → ℝ)).mulVecLin = ⊤ := by
  rw [eq_top_iff]; intro y _
  let A_R : Matrix (Fin n) (Fin m) ℝ := A.map Int.cast
  let D_R : Matrix (Fin m) (Fin (m - n)) ℝ := D.map Int.cast
  have hA_surj : LinearMap.range A_R.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrank.trans (by simp [Module.finrank_fintype_fun_eq_card]))
  obtain ⟨x, hx⟩ := hA_surj ▸ Submodule.mem_top (R := ℝ) (x := y)
  obtain ⟨u, hu⟩ := (range_submatrix_rows_eq_top hρc) ▸ Submodule.mem_top (x := fun i : ρc ↦ x i.1)
  let x' : Fin m → ℝ := x - D_R *ᵥ u
  have hx'_zero : ∀ i ∈ ρc, x' i = 0 := fun i hi ↦ by
    have hiu := congrFun hu ⟨i, hi⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.submatrix_apply, id_eq] at hiu
    simp [x', show (D_R *ᵥ u) i = x i from hiu]
  refine ⟨fun j : (Finset.univ \ ρc : Finset (Fin m)) ↦ x' j.1, ?_⟩
  rw [← (by rw [mulVec_sub, show A_R *ᵥ x = y from hx, mulVec_mulVec,
    map_mul_eq_zero hD.mul_eq_zero, zero_mulVec, sub_zero] : A_R *ᵥ x' = y)]
  exact mulVec_submatrix_eq_of_compl_zero A_R (Finset.univ \ ρc) x' fun j hj ↦
    hx'_zero j (by simpa using hj)

/-- Under the hypotheses of `submatrix_compl_span_eq_top_of_linearIndependent_rows`, `A_ρ` has full
row rank `n`. -/
theorem rank_submatrix_compl_eq_of_linearIndependent_rows {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n) (hD : IsLatticeGaleDual A D)
    {ρc : Finset (Fin m)}
    (hρc : LinearIndependent ℝ (fun i : ρc ↦ (D.map (Int.cast : ℤ → ℝ)).row i.1)) :
    ((A.submatrix id (Subtype.val : (Finset.univ \ ρc : Finset (Fin m)) → Fin m)).map
      (Int.cast : ℤ → ℝ)).rank = n := by
  rw [Matrix.rank, submatrix_compl_span_eq_top_of_linearIndependent_rows hrank hD hρc, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Under the hypotheses of `submatrix_compl_span_eq_top_of_linearIndependent_rows`, the columns
of `A` indexed by `Finset.univ \ ρc` contain an $\mathbb{R}$-basis of $\mathbb{R}^n$. -/
theorem exists_basis_subset_compl_of_linearIndependent_rows {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n) (hD : IsLatticeGaleDual A D)
    {ρc : Finset (Fin m)}
    (hρc : LinearIndependent ℝ (fun i : ρc ↦ (D.map (Int.cast : ℤ → ℝ)).row i.1)) :
    ∃ B : Finset (Fin m), B ⊆ Finset.univ \ ρc ∧ B.card = n ∧
      LinearIndependent ℝ (fun j : B ↦ (fun i : Fin n ↦ (A i j.1 : ℝ))) := by
  classical
  let ρ := (Finset.univ \ ρc : Finset (Fin m))
  let A_ρ_R : Matrix (Fin n) ρ ℝ := (A.submatrix id (Subtype.val : ρ → Fin m)).map Int.cast
  have hArank := rank_submatrix_compl_eq_of_linearIndependent_rows hrank hD hρc
  have hrow : LinearIndependent ℝ A_ρ_R.row := by
    rw [Matrix.rank_eq_finrank_span_row] at hArank
    exact linearIndependent_iff_card_eq_finrank_span.mpr
      (by rw [Fintype.card_fin, Set.finrank, hArank])
  obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hrow
  let B : Finset (Fin m) := Finset.univ.image (fun k : Fin n ↦ (e k).1)
  have hinj : Function.Injective (fun k : Fin n ↦ (e k).1) :=
    fun k₁ k₂ h ↦ e.injective (Subtype.ext h)
  let eB : Fin n ≃ B :=
    Equiv.ofBijective (fun k : Fin n ↦ ⟨(e k).1, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun k₁ k₂ h ↦ e.injective (Subtype.ext (congrArg (Subtype.val : B → Fin m) h)),
        fun ⟨j, hj⟩ ↦ by rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩⟩
  refine ⟨B, fun j hj ↦ by rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩; exact (e k).2,
    by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], ?_⟩
  have hcol_e := Matrix.linearIndependent_cols_of_det_ne_zero he
  rw [← (funext fun k ↦ funext fun i ↦ rfl :
    (fun j : B ↦ (fun i : Fin n ↦ (A i j.1 : ℝ))) ∘ eB = (A_ρ_R.submatrix id e).col)] at hcol_e
  exact (linearIndependent_equiv eB).mp hcol_e

/-- **Gale duality for lattices**: `[v] ↦ [A_ρc *ᵥ v]` is an
additive isomorphism
`(ρc → ℤ) ⧸ colSubgroup D_ρc ≃+ colSubgroup A ⧸ (colSubgroup A_ρ).addSubgroupOf (colSubgroup A)`.
-/
noncomputable def latticeGaleQuotientEquiv {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    (hD : IsLatticeGaleDual A D) (ρc : Finset (Fin m)) :
    ((ρc → ℤ) ⧸ colSubgroup (D.submatrix (Subtype.val : ρc → Fin m) id)) ≃+
      (colSubgroup A ⧸
        (colSubgroup (A.submatrix id
          (Subtype.val : (Finset.univ \ ρc : Finset (Fin m)) → Fin m))).addSubgroupOf
          (colSubgroup A)) :=
  let ρ : Finset (Fin m) := Finset.univ \ ρc
  let A_ρc : Matrix (Fin n) ρc ℤ := A.submatrix id (Subtype.val : ρc → Fin m)
  let A_ρ : Matrix (Fin n) ρ ℤ := A.submatrix id (Subtype.val : ρ → Fin m)
  let D_ρc : Matrix ρc (Fin (m - n)) ℤ := D.submatrix (Subtype.val : ρc → Fin m) id
  let N : AddSubgroup (colSubgroup A) := (colSubgroup A_ρ).addSubgroupOf (colSubgroup A)
  let f : (ρc → ℤ) →+ colSubgroup A :=
    { toFun := fun v ↦ ⟨A_ρc *ᵥ v, colSubgroup_submatrix_le A Subtype.val ⟨v, rfl⟩⟩
      map_zero' := Subtype.ext (mulVec_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (mulVec_add _ _ _) }
  let φ : (ρc → ℤ) →+ (colSubgroup A ⧸ N) := (QuotientAddGroup.mk' N).comp f
  have hsurj : Function.Surjective φ := fun q ↦ by
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      rcases y with ⟨y, x, rfl⟩; let v : ρc → ℤ := fun j ↦ x j.1; let w : ρ → ℤ := fun j ↦ x j.1
      have hx : A *ᵥ x = A_ρc *ᵥ v + A_ρ *ᵥ w := by
        rw [← mulVec_ite_split A ρc v w]; congr 1; ext j; by_cases hj : j ∈ ρc <;> simp [v, w, hj]
      refine ⟨v, ?_⟩
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, N,
        AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add, AddSubgroup.coe_neg, f]
      change -(A_ρc *ᵥ v) + A *ᵥ x ∈ colSubgroup A_ρ
      rw [hx, neg_add_cancel_left]; exact ⟨w, rfl⟩
  have hker : φ.ker = colSubgroup D_ρc := by
    ext v; simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, N, AddSubgroup.mem_addSubgroupOf, f]
    change A_ρc *ᵥ v ∈ colSubgroup A_ρ ↔ ∃ u : Fin (m - n) → ℤ, D_ρc *ᵥ u = v
    constructor
    · rintro ⟨w, hw⟩
      let x : Fin m → ℤ := fun j ↦
        if h : j ∈ ρc then v ⟨j, h⟩ else (-w) ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩
      have hAx : A *ᵥ x = 0 := by
        rw [show A *ᵥ x = A_ρc *ᵥ v + A_ρ *ᵥ (-w) from mulVec_ite_split A ρc v (-w),
          mulVec_neg, show A_ρ *ᵥ w = A_ρc *ᵥ v from hw, add_neg_cancel]
      obtain ⟨u, hu⟩ := (hD.mem_ker_iff x).mp hAx
      refine ⟨u, ?_⟩; ext j; simpa [D_ρc, Matrix.mulVec, dotProduct, x, j.2] using congrFun hu j.1
    · rintro ⟨u, rfl⟩; let x : Fin m → ℤ := D *ᵥ u
      have hAx : A *ᵥ x = 0 := (hD.mem_ker_iff x).mpr ⟨u, rfl⟩
      let w : ρ → ℤ := fun j ↦ -x j.1
      have hsplit_u : A *ᵥ x = A_ρc *ᵥ (D_ρc *ᵥ u) + A_ρ *ᵥ (-w) := by
        rw [← mulVec_ite_split A ρc (D_ρc *ᵥ u) (-w)]; congr 1; ext j
        by_cases hj : j ∈ ρc <;> simp [D_ρc, Matrix.mulVec, dotProduct, x, w, hj]
      rw [hAx, mulVec_neg] at hsplit_u; refine ⟨w, ?_⟩; rw [Matrix.mulVecLin_apply]; ext i
      have hi := congrFun hsplit_u i; dsimp at hi; omega
  (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Evaluation of `latticeGaleQuotientEquiv` on cosets. -/
theorem latticeGaleQuotientEquiv_apply_mk {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    (hD : IsLatticeGaleDual A D) (ρc : Finset (Fin m)) (v : ρc → ℤ) :
    latticeGaleQuotientEquiv hD ρc (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk ⟨(A.submatrix id (Subtype.val : ρc → Fin m)) *ᵥ v,
        colSubgroup_submatrix_le A Subtype.val ⟨v, rfl⟩⟩ := rfl

end LatticeGaleLemma

/-! ### 4. Minor-gcd duality -/

section MinorGcdDuality

private lemma linearIndependent_int_row_of_rank_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℤ} (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ι) :
    LinearIndependent ℤ A.row := by
  rw [Matrix.rank_eq_finrank_span_row] at hrank
  change Module.finrank ℝ
    ↥(Submodule.span ℝ (Set.range (A.map (algebraMap ℤ ℝ)).row)) = Fintype.card ι at hrank
  exact (Matrix.linearIndependent_map_algebraMap_row_iff (S := ℝ) (A := A)).mp
    (linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank, hrank]))

private lemma minorGcd_natAbs_pos_of_rank_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {A : Matrix ι κ ℤ} (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ι) :
    0 < A.minorGcd.natAbs :=
  Int.natAbs_pos.mpr (Matrix.minorGcd_ne_zero_iff.mpr (linearIndependent_int_row_of_rank_eq hrank))

/-- For an $n \times m$ integer matrix `A` and column subset `S : Finset (Fin m)`,
`spanningMinorGcd A S` is the greatest common divisor (as a natural number) of all $n \times n$
minors of the column submatrix $A_S \in \mathbb{Z}^{n \times |S|}$. -/
noncomputable def spanningMinorGcd {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (S : Finset (Fin m)) : ℕ :=
  (A.submatrix id (Subtype.val : S → Fin m)).minorGcd.natAbs

/-- Definitional characterization of `spanningMinorGcd`. -/
theorem spanningMinorGcd_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (S : Finset (Fin m)) :
    spanningMinorGcd A S = (A.submatrix id (Subtype.val : S → Fin m)).minorGcd.natAbs := rfl

/-- On `Finset.univ`, `spanningMinorGcd A Finset.univ` equals `A.minorGcd.natAbs`. -/
@[simp]
theorem spanningMinorGcd_univ {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    spanningMinorGcd A Finset.univ = A.minorGcd.natAbs := by
  let e : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
    ⟨Subtype.val, fun j ↦ ⟨j, Finset.mem_univ j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact congrArg Int.natAbs (minorGcd_submatrix_equiv_right' e A)

/-- When `S.card = n`, `spanningMinorGcd A S` coincides with `A.submatrixMinorGcd S`. -/
theorem spanningMinorGcd_eq_submatrixMinorGcd_of_card_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    {S : Finset (Fin m)} (hcard : S.card = n) :
    spanningMinorGcd A S = A.submatrixMinorGcd S := by
  rw [spanningMinorGcd_def, Matrix.submatrixMinorGcd_def]
  exact congrArg Int.natAbs (minorGcd_transpose
    (by rw [Fintype.card_fin, Fintype.card_coe, hcard])
    (A.submatrix id (Subtype.val : S → Fin m))).symm

/-- **Minor-gcd duality**: if `A` has rank `n`, `D` is a lattice Gale dual of `A`, and the rows of
`D` indexed by `ρc` are $\mathbb{R}$-linearly independent, then
`Dᵀ.submatrixMinorGcd ρc * A.minorGcd.natAbs = spanningMinorGcd A (Finset.univ \ ρc)`. -/
theorem submatrixMinorGcd_dual_mul {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hD : IsLatticeGaleDual A D) {ρc : Finset (Fin m)}
    (hρc : LinearIndependent ℝ (fun i : ρc ↦ (D.map (Int.cast : ℤ → ℝ)).row i.1)) :
    Dᵀ.submatrixMinorGcd ρc * A.minorGcd.natAbs = spanningMinorGcd A (Finset.univ \ ρc) := by
  let D_ρc : Matrix ρc (Fin (m - n)) ℤ := D.submatrix (Subtype.val : ρc → Fin m) id
  let A_ρ : Matrix (Fin n) (Finset.univ \ ρc : Finset (Fin m)) ℤ :=
    A.submatrix id (Subtype.val : (Finset.univ \ ρc : Finset (Fin m)) → Fin m)
  have hD_rk : (D_ρc.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ρc := by
    rw [Matrix.rank, range_submatrix_rows_eq_top hρc, finrank_top,
      Module.finrank_fintype_fun_eq_card]
  have hD_card : Nat.card ((ρc → ℤ) ⧸ colSubgroup D_ρc) = Dᵀ.submatrixMinorGcd ρc := by
    rw [natCard_quotient_colSubgroup_of_fullRowRank hD_rk, submatrixMinorGcd_transpose]
  have hAρ_rk := rank_submatrix_compl_eq_of_linearIndependent_rows hrank hD hρc
  have hA_card : Nat.card ((Fin n → ℤ) ⧸ colSubgroup A) = A.minorGcd.natAbs :=
    natCard_quotient_colSubgroup_of_fullRowRank (by simpa [Fintype.card_fin] using hrank)
  have hAρ_card : Nat.card ((Fin n → ℤ) ⧸ colSubgroup A_ρ) = A_ρ.minorGcd.natAbs :=
    natCard_quotient_colSubgroup_of_fullRowRank (by simpa [Fintype.card_fin] using hAρ_rk)
  have htower := AddSubgroup.relIndex_mul_index (colSubgroup_submatrix_le A Subtype.val :
    colSubgroup A_ρ ≤ colSubgroup A)
  have hrel : (colSubgroup A_ρ).relIndex (colSubgroup A) = Dᵀ.submatrixMinorGcd ρc := by
    rw [← hD_card, Nat.card_congr (latticeGaleQuotientEquiv hD ρc).toEquiv]
    exact (AddSubgroup.index_eq_card _).symm
  rw [hrel, AddSubgroup.index_eq_card, AddSubgroup.index_eq_card, hA_card, hAρ_card] at htower
  exact htower

/-- Divisibility `A.minorGcd.natAbs ∣ spanningMinorGcd A (Finset.univ \ ρc)`. -/
theorem minorGcd_dvd_submatrix_of_compl_indep {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hD : IsLatticeGaleDual A D) {ρc : Finset (Fin m)}
    (hρc : LinearIndependent ℝ (fun i : ρc ↦ (D.map (Int.cast : ℤ → ℝ)).row i.1)) :
    A.minorGcd.natAbs ∣ spanningMinorGcd A (Finset.univ \ ρc) :=
  ⟨Dᵀ.submatrixMinorGcd ρc, by rw [mul_comm, submatrixMinorGcd_dual_mul hrank hD hρc]⟩

/-- Natural-number division form of minor-gcd duality. -/
theorem submatrixMinorGcd_dual_eq_nat_div {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hD : IsLatticeGaleDual A D) {ρc : Finset (Fin m)}
    (hρc : LinearIndependent ℝ (fun i : ρc ↦ (D.map (Int.cast : ℤ → ℝ)).row i.1)) :
    Dᵀ.submatrixMinorGcd ρc = spanningMinorGcd A (Finset.univ \ ρc) / A.minorGcd.natAbs := by
  have hpos : 0 < A.minorGcd.natAbs :=
    minorGcd_natAbs_pos_of_rank_eq (by simpa [Fintype.card_fin] using hrank)
  exact Nat.eq_div_of_mul_eq_left hpos.ne' (submatrixMinorGcd_dual_mul hrank hD hρc)

/-- Rational division form of minor-gcd duality. -/
theorem submatrixMinorGcd_dual_eq_div {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hD : IsLatticeGaleDual A D) {ρc : Finset (Fin m)}
    (hρc : LinearIndependent ℝ (fun i : ρc ↦ (D.map (Int.cast : ℤ → ℝ)).row i.1)) :
    (Dᵀ.submatrixMinorGcd ρc : ℚ) =
      (spanningMinorGcd A (Finset.univ \ ρc) : ℚ) / (A.minorGcd.natAbs : ℚ) := by
  have hpos : 0 < A.minorGcd.natAbs :=
    minorGcd_natAbs_pos_of_rank_eq (by simpa [Fintype.card_fin] using hrank)
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hpos.ne')]
  exact_mod_cast submatrixMinorGcd_dual_mul hrank hD hρc

end MinorGcdDuality

/-! ### 5. Ehrhart polynomial of lattice Gale zonotopes -/

section GaleZonotopeEhrhart

/-- The finset of spanning column subsets $S \subseteq \mathrm{Fin}\,m$ in the real vector
matroid represented by the columns of `A`. -/
noncomputable def spanningColSubsets {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter fun S : Finset (Fin m) ↦
    (Matroid.vectorMatroid ℝ (fun j : Fin m ↦ fun i : Fin n ↦ (A i j : ℝ)) Set.univ).Spanning
      (S : Set (Fin m))

/-- Definitional characterization of `spanningColSubsets`. -/
theorem spanningColSubsets_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    spanningColSubsets A = @Finset.filter (Finset (Fin m))
      (fun S : Finset (Fin m) ↦ (Matroid.vectorMatroid ℝ
        (fun j : Fin m ↦ fun i : Fin n ↦ (A i j : ℝ)) Set.univ).Spanning (S : Set (Fin m)))
      (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

/-- Membership criterion for `spanningColSubsets`. -/
@[simp]
theorem mem_spanningColSubsets_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (S : Finset (Fin m)) : S ∈ spanningColSubsets A ↔
      (Matroid.vectorMatroid ℝ (fun j : Fin m ↦ fun i : Fin n ↦ (A i j : ℝ)) Set.univ).Spanning
        (S : Set (Fin m)) := by
  classical simp [spanningColSubsets]

/-- Span characterization of `spanningColSubsets`. -/
theorem mem_spanningColSubsets_iff_span_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (S : Finset (Fin m)) : S ∈ spanningColSubsets A ↔
      Submodule.span ℝ (Set.range fun j : S ↦ (fun i : Fin n ↦ (A i j.1 : ℝ))) =
        Submodule.span ℝ (Set.range (A.map (Int.cast : ℤ → ℝ)).col) := by
  let v : Fin m → (Fin n → ℝ) := fun j i ↦ (A i j : ℝ)
  rw [mem_spanningColSubsets_iff, Matroid.spanning_iff_closure_eq (Set.subset_univ _),
    Matroid.vectorMatroid_closure_eq, show Set.range (fun j : S ↦ v j.1) = v '' (S : Set (Fin m))
    from by ext x; simp, show (A.map (Int.cast : ℤ → ℝ)).col = v from by ext j i; rfl]
  refine ⟨fun h ↦ le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_,
    fun h ↦ Set.eq_univ_iff_forall.mpr fun j ↦ ⟨Set.mem_univ j, by
      rw [Set.inter_univ, h]; exact Submodule.subset_span (Set.mem_range_self j)⟩⟩
  rw [Submodule.span_le]; rintro x ⟨j, rfl⟩
  have hj := (Set.mem_sep_iff.mp (h.symm.subset (Set.mem_univ j))).2
  rwa [Set.inter_univ] at hj

/-- When `A` has full row rank `n`, `S ∈ spanningColSubsets A` iff the columns of `A` in `S` span
all of $\mathbb{R}^n$. -/
theorem mem_spanningColSubsets_iff_span_eq_top {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n) (S : Finset (Fin m)) :
    S ∈ spanningColSubsets A ↔
      Submodule.span ℝ (Set.range fun j : S ↦ (fun i : Fin n ↦ (A i j.1 : ℝ))) = ⊤ := by
  rw [mem_spanningColSubsets_iff_span_eq,
    show Submodule.span ℝ (Set.range (A.map (Int.cast : ℤ → ℝ)).col) = ⊤ from by
      rw [← Matrix.range_mulVecLin]; exact Submodule.eq_top_of_finrank_eq
        (hrank.trans (by simp [Module.finrank_fintype_fun_eq_card]))]

/-- Base-containment characterization of `spanningColSubsets`. -/
theorem mem_spanningColSubsets_iff_exists_basis {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (S : Finset (Fin m)) : S ∈ spanningColSubsets A ↔ ∃ B : Finset (Fin m), B ⊆ S ∧
      (Matroid.vectorMatroid ℝ (fun j : Fin m ↦ fun i : Fin n ↦ (A i j : ℝ)) Set.univ).IsBase
        (B : Set (Fin m)) := by
  classical
  rw [mem_spanningColSubsets_iff, Matroid.spanning_iff_exists_isBase_subset (Set.subset_univ _)]
  refine ⟨fun ⟨B, hB, hBS⟩ ↦ ⟨(Set.toFinite B).toFinset, fun x hx ↦
    Finset.mem_coe.mp (hBS ((Set.Finite.mem_toFinset _).mp hx)),
    by simpa [Set.Finite.coe_toFinset] using hB⟩, fun ⟨B, hBS, hB⟩ ↦ ⟨B, hB, fun x hx ↦ hBS hx⟩⟩

/-- **Dual representation of lattice Gale dual**: the dual of the real vector matroid of `A`
equals the real vector matroid of `Dᵀ`. -/
theorem dual_vectorMatroid_eq_vectorMatroid_transpose {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) :
    (Matroid.vectorMatroid ℝ (fun j : Fin m ↦ fun i : Fin n ↦ (A i j : ℝ)) Set.univ)✶ =
      Matroid.vectorMatroid ℝ (fun j : Fin m ↦ fun i : Fin (m - n) ↦ (D j i : ℝ)) Set.univ := by
  classical
  let A_R : Matrix (Fin n) (Fin m) ℝ := A.map Int.cast
  let D_R : Matrix (Fin m) (Fin (m - n)) ℝ := D.map Int.cast
  have hker := hD.ker_map_eq_range_map
  refine Matroid.ext_indep rfl fun J hJE ↦ ?_
  rw [Matroid.dual_ground, Matroid.vectorMatroid_ground] at hJE
  rw [← Matroid.coindep_def, Matroid.coindep_iff_closure_compl_eq_ground hJE,
    Matroid.vectorMatroid_ground, Matroid.vectorMatroid_closure_eq,
    Matroid.vectorMatroid_indep_iff, and_iff_right hJE]
  simp only [Set.inter_univ, Set.eq_univ_iff_forall, Set.mem_univ, true_and]
  let J_fin : Finset (Fin m) := (Set.toFinite J).toFinset
  let Jc : Finset (Fin m) := Finset.univ \ J_fin
  have hspan_range : Submodule.span ℝ ((fun j i ↦ (A i j : ℝ)) '' (Set.univ \ J)) =
      LinearMap.range (A_R.submatrix id (Subtype.val : Jc → Fin m)).mulVecLin := by
    rw [Matrix.range_mulVecLin, ← (by ext e; simp [Jc, J_fin] : (Jc : Set (Fin m)) = Set.univ \ J)]
    congr 1; ext x; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
    exact exists_congr fun _ ↦ ⟨fun ⟨ha, hx⟩ ↦ ⟨ha, hx⟩, fun ⟨ha, hx⟩ ↦ ⟨ha, hx⟩⟩
  constructor
  · intro hspan; rw [linearIndependent_iff']; intro s c hc j₀ hj₀
    let c_ext : Fin m → ℝ := ∑ j ∈ s, c j • Pi.single j.1 (1 : ℝ)
    have hdot (v : Fin m → ℝ) : dotProduct c_ext v = ∑ j ∈ s, c j * v j.1 := by
      simp only [c_ext, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j.1 (fun e _ he ↦ by simp [Pi.single_eq_of_ne he])
        (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]; simp
    have hcdot (u : Fin (m - n) → ℝ) : dotProduct c_ext (D_R *ᵥ u) = 0 := by
      rw [hdot]
      calc ∑ j ∈ s, c j * (D_R *ᵥ u) j.1
          = ∑ k : Fin (m - n), (∑ j ∈ s, c j * D_R j.1 k) * u k := by
              simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun k _ ↦ by
            have hk := congrFun hc k
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
            change (∑ j ∈ s, c j * (D j.1 k : ℝ)) * u k = 0; rw [hk, zero_mul]
    have hj₀_span : A_R.col j₀.1 ∈
        Submodule.span ℝ ((fun j i ↦ (A i j : ℝ)) '' (Set.univ \ J)) := hspan j₀.1
    rw [hspan_range] at hj₀_span; obtain ⟨w, hw⟩ := hj₀_span
    let z : Fin m → ℝ := fun e ↦ if h : e ∈ Jc then w ⟨e, h⟩ else 0
    have hAz : A_R *ᵥ z = A_R.col j₀.1 := by
      rw [← hw, ← mulVec_submatrix_eq_of_compl_zero A_R Jc z fun e he ↦ by
        simp [z, (Finset.mem_sdiff.mp he).2]]; congr 1; ext e; simp [z, e.2]
    obtain ⟨u, hu⟩ := hker ▸ (by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hAz,
        show A_R *ᵥ Pi.single j₀.1 (1 : ℝ) = A_R.col j₀.1 by simp, sub_self] :
      Pi.single j₀.1 (1 : ℝ) - z ∈ LinearMap.ker A_R.mulVecLin)
    have hdot_single : dotProduct c_ext (Pi.single j₀.1 (1 : ℝ)) = c j₀ := by
      rw [hdot, Finset.sum_eq_single j₀ (fun j _ hj ↦ by
        simp [Pi.single_eq_of_ne fun h ↦ hj (Subtype.ext h)])
        (fun hm ↦ False.elim (hm hj₀))]; simp
    have hdot_z : dotProduct c_ext z = 0 := by
      rw [hdot]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [z, show j.1 ∉ Jc by simp [Jc, J_fin, j.2]]
    have h0 := hcdot u
    rw [show D_R *ᵥ u = Pi.single j₀.1 (1 : ℝ) - z from hu, dotProduct_sub, hdot_single, hdot_z,
      sub_zero] at h0; exact h0
  · intro hli e; change A_R.col e ∈ Submodule.span ℝ ((fun j i ↦ (A i j : ℝ)) '' (Set.univ \ J))
    rw [hspan_range]; let e_vec : Fin m → ℝ := Pi.single e 1
    have hmem_top : (fun j : J ↦ e_vec j.1) ∈
        LinearMap.range ((D.submatrix (Subtype.val : J → Fin m) id).map
          (Int.cast : ℤ → ℝ)).mulVecLin := by
      rw [range_submatrix_rows_eq_top hli]; exact Submodule.mem_top
    obtain ⟨u, hu⟩ := hmem_top; let x : Fin m → ℝ := e_vec - D_R *ᵥ u
    have hx_zero : ∀ j : Fin m, j ∈ J → x j = 0 := fun j hj ↦ by
      have hju := congrFun hu ⟨j, hj⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.submatrix_apply, id_eq] at hju
      simp [x, show (D_R *ᵥ u) j = e_vec j from hju]
    have hAx : A_R *ᵥ x = A_R.col e := by
      rw [mulVec_sub, show A_R *ᵥ e_vec = A_R.col e by simp [e_vec],
        mulVec_mulVec, map_mul_eq_zero hD.mul_eq_zero, zero_mulVec, sub_zero]
    refine ⟨fun j : Jc ↦ x j.1, ?_⟩
    rw [← hAx]; exact mulVec_submatrix_eq_of_compl_zero A_R Jc x fun j hj ↦
      hx_zero j (by simpa [Jc, J_fin] using (Finset.mem_sdiff.mp hj).2)

/-- Bijection between independent column subsets of `Dᵀ` and spanning column subsets of `A`. -/
theorem mem_indepColSubsets_transpose_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hD : IsLatticeGaleDual A D) (J : Finset (Fin m)) :
    J ∈ Dᵀ.indepColSubsets ↔ (Finset.univ \ J) ∈ spanningColSubsets A := by
  rw [Matrix.mem_indepColSubsets_iff, mem_spanningColSubsets_iff]
  have h1 : LinearIndependent ℝ (fun j : J ↦ (fun i : Fin (m - n) ↦ (Dᵀ i j.1 : ℝ))) ↔
      (Matroid.vectorMatroid ℝ (fun j : Fin m ↦ fun i : Fin (m - n) ↦ (D j i : ℝ))
        Set.univ).Indep (J : Set (Fin m)) := by
    rw [Matroid.vectorMatroid_indep_iff]; exact (and_iff_right (Set.subset_univ _)).symm
  rw [h1, ← dual_vectorMatroid_eq_vectorMatroid_transpose hD, ← Matroid.coindep_def,
    Matroid.coindep_iff_compl_spanning (Set.subset_univ _), Matroid.vectorMatroid_ground,
    ← (by ext x; simp : ((Finset.univ \ J : Finset (Fin m)) : Set (Fin m)) = Set.univ \ J)]

private lemma sum_indepColSubsets_compl_eq {n m : ℕ} {M : Type*} [AddCommMonoid M]
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    (hD : IsLatticeGaleDual A D) (f g : Finset (Fin m) → M)
    (hfg : ∀ J ∈ Dᵀ.indepColSubsets, f J = g (Finset.univ \ J)) :
    ∑ J ∈ Dᵀ.indepColSubsets, f J = ∑ S ∈ spanningColSubsets A, g S :=
  Finset.sum_bij (fun J _ ↦ Finset.univ \ J)
    (fun J hJ ↦ (mem_indepColSubsets_transpose_iff hD J).mp hJ)
    (fun J₁ _ J₂ _ h ↦ by
      rw [← (by ext x; simp : Finset.univ \ (Finset.univ \ J₁) = J₁), h,
        (by ext x; simp : Finset.univ \ (Finset.univ \ J₂) = J₂)])
    (fun S hS ↦ ⟨Finset.univ \ S, (mem_indepColSubsets_transpose_iff hD _).mpr
      (by simpa [show Finset.univ \ (Finset.univ \ S) = S by ext x; simp] using hS),
      by ext x; simp⟩) hfg

private lemma card_sdiff_eq_of_subset_univ {m : ℕ} (J : Finset (Fin m)) :
    J.card = m - (Finset.univ \ J).card := by
  have hs : (Finset.univ \ J).card = m - J.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
  have hle : J.card ≤ m := (Finset.card_le_univ J).trans_eq (Fintype.card_fin m)
  omega

/-- **Ehrhart lattice-point count of a lattice Gale zonotope**:
$\mathrm{ehr}_{Z(D^T)}(t) = \sum_{S} \frac{\gcd(A_S)}{\gcd(A)} t^{m - |S|}$, summed over all
spanning column subsets $S \subseteq \mathrm{Fin}\,m$ of $A$. -/
theorem ehrCount_latticeGaleZonotope {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hD : IsLatticeGaleDual A D) (t : ℕ) :
    LatticePolytope.ehrCount (Matrix.zonotope (Dᵀ.map Int.cast)) t =
      ∑ S ∈ spanningColSubsets A,
        (spanningMinorGcd A S / A.minorGcd.natAbs) * t ^ (m - S.card) := by
  rw [LatticePolytope.ehrCount_zonotope_eq_sum]
  refine sum_indepColSubsets_compl_eq hD _ _ fun J hJ ↦ ?_
  rw [Matrix.mem_indepColSubsets_iff] at hJ
  rw [submatrixMinorGcd_dual_eq_nat_div hrank hD hJ, card_sdiff_eq_of_subset_univ J]

/-- Polynomial formulation of the Ehrhart polynomial of a lattice Gale zonotope. -/
theorem zonotopeEhrPoly_latticeGaleDual {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin (m - n)) ℤ} (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hD : IsLatticeGaleDual A D) :
    Dᵀ.zonotopeEhrPoly = ∑ S ∈ spanningColSubsets A,
      ((spanningMinorGcd A S : ℝ) / (A.minorGcd.natAbs : ℝ)) •
        Polynomial.X ^ (m - S.card) := by
  rw [Matrix.zonotopeEhrPoly_def]
  have hpos : 0 < A.minorGcd.natAbs :=
    minorGcd_natAbs_pos_of_rank_eq (by simpa [Fintype.card_fin] using hrank)
  have hne : (A.minorGcd.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  refine sum_indepColSubsets_compl_eq hD _ _ fun J hJ ↦ ?_
  rw [Matrix.mem_indepColSubsets_iff] at hJ
  have hmul : (Dᵀ.submatrixMinorGcd J : ℝ) * (A.minorGcd.natAbs : ℝ) =
      (spanningMinorGcd A (Finset.univ \ J) : ℝ) := by
    exact_mod_cast submatrixMinorGcd_dual_mul hrank hD hJ
  rw [(eq_div_iff hne).mpr hmul, card_sdiff_eq_of_subset_univ J]

end GaleZonotopeEhrhart

/-! ### 6. Totally unimodular and regular specialization -/

section TotallyUnimodularCase

/-- The finset of spanning column subsets of cardinality `k` in the matroid represented by `A`. -/
noncomputable def spanningColSubsetsOfCard {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (k : ℕ) : Finset (Finset (Fin m)) :=
  (spanningColSubsets A).filter (fun S ↦ S.card = k)

/-- Definitional characterization of `spanningColSubsetsOfCard`. -/
theorem spanningColSubsetsOfCard_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) :
    spanningColSubsetsOfCard A k = (spanningColSubsets A).filter (fun S ↦ S.card = k) := rfl

/-- Membership criterion for `spanningColSubsetsOfCard`. -/
@[simp]
theorem mem_spanningColSubsetsOfCard_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ)
    (S : Finset (Fin m)) :
    S ∈ spanningColSubsetsOfCard A k ↔ S ∈ spanningColSubsets A ∧ S.card = k := by
  simp [spanningColSubsetsOfCard]

/-- Every spanning column subset of a full-row-rank $n \times m$ matrix satisfies `n ≤ S.card ≤ m`.
-/
theorem card_mem_spanningColSubsets_bounds {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n) {S : Finset (Fin m)}
    (hS : S ∈ spanningColSubsets A) : n ≤ S.card ∧ S.card ≤ m := by
  refine ⟨?_, (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)⟩
  rw [mem_spanningColSubsets_iff_span_eq_top hrank] at hS
  let A_S_R : Matrix (Fin n) S ℝ := (A.submatrix id (Subtype.val : S → Fin m)).map Int.cast
  have hAS_rk : A_S_R.rank = n := by
    rw [Matrix.rank, Matrix.range_mulVecLin, show Set.range A_S_R.col =
      Set.range (fun j : S ↦ (fun i : Fin n ↦ (A i j.1 : ℝ))) from rfl, hS, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact (hAS_rk ▸ A_S_R.rank_le_card_width).trans_eq (Fintype.card_coe S)

/-- Every totally unimodular integer matrix represents a regular matroid. -/
theorem isRegular_of_isTotallyUnimodular {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hTU : A.IsTotallyUnimodular) :
    (Matroid.vectorMatroid ℝ (fun j : Fin m ↦ fun i : Fin n ↦ (A i j : ℝ)) Set.univ).IsRegular := by
  rw [← Matroid.vectorMatroid_int_eq_of_isTotallyUnimodular hTU Set.univ ℝ]
  exact Matroid.isRegular_vectorMatroid_of_isTotallyUnimodular hTU Set.univ

/-- Any totally unimodular integer matrix of full row rank has `minorGcd.natAbs = 1`. -/
theorem minorGcd_natAbs_eq_one_of_isTotallyUnimodular {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {A : Matrix ι κ ℤ} (hTU : A.IsTotallyUnimodular)
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ι) : A.minorGcd.natAbs = 1 := by
  obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
    (linearIndependent_int_row_of_rank_eq hrank)
  obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff A).mp hTU (Fintype.card ι)
    (Fintype.equivFin ι).symm (e ∘ (Fintype.equivFin ι).symm)
  have hsub_det : (A.submatrix id e).det.natAbs =
      (A.submatrix (Fintype.equivFin ι).symm (e ∘ (Fintype.equivFin ι).symm)).det.natAbs := by
    rw [show A.submatrix (Fintype.equivFin ι).symm (e ∘ (Fintype.equivFin ι).symm) =
      (A.submatrix id e).submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm from rfl,
      Matrix.det_submatrix_equiv_self]
  have hdet1 : (A.submatrix id e).det.natAbs = 1 := by
    rw [hsub_det, ← hs]; cases s with
    | zero => exact False.elim (he (by rw [← Int.natAbs_eq_zero, hsub_det, ← hs]; rfl))
    | pos => rfl
    | neg => rfl
  exact Nat.eq_one_of_dvd_one (hdet1 ▸ Int.natAbs_dvd_natAbs.mpr (Matrix.minorGcd_dvd A e))

private lemma spanningMinorGcd_eq_one_of_mem_spanning {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hTU : A.IsTotallyUnimodular) (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {S : Finset (Fin m)} (hS : S ∈ spanningColSubsets A) : spanningMinorGcd A S = 1 := by
  let A_S := A.submatrix id (Subtype.val : S → Fin m)
  have hAS_rk : (A_S.map (Int.cast : ℤ → ℝ)).rank = n := by
    rw [mem_spanningColSubsets_iff_span_eq_top hrank] at hS
    rw [Matrix.rank, Matrix.range_mulVecLin, show Set.range (A_S.map (Int.cast : ℤ → ℝ)).col =
      Set.range (fun j : S ↦ (fun i : Fin n ↦ (A i j.1 : ℝ))) from rfl, hS, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact minorGcd_natAbs_eq_one_of_isTotallyUnimodular (hTU.submatrix id Subtype.val)
    (by simpa [Fintype.card_fin] using hAS_rk)

/-- **Totally unimodular specialization of lattice Gale zonotope Ehrhart count**. -/
theorem ehrCount_latticeGaleZonotope_of_isTotallyUnimodular {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    (hTU : A.IsTotallyUnimodular) (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hD : IsLatticeGaleDual A D) (t : ℕ) :
    LatticePolytope.ehrCount (Matrix.zonotope (Dᵀ.map Int.cast)) t =
        ∑ S ∈ spanningColSubsets A, t ^ (m - S.card) ∧
      ∑ S ∈ spanningColSubsets A, t ^ (m - S.card) =
        ∑ k ∈ Finset.Icc n m, (spanningColSubsetsOfCard A k).card * t ^ (m - k) := by
  have hA1 : A.minorGcd.natAbs = 1 :=
    minorGcd_natAbs_eq_one_of_isTotallyUnimodular hTU (by simpa [Fintype.card_fin] using hrank)
  refine ⟨by
    rw [ehrCount_latticeGaleZonotope hrank hD t]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [spanningMinorGcd_eq_one_of_mem_spanning hTU hrank hS, hA1, Nat.div_one, one_mul], ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun S hS ↦ Finset.mem_Icc.mpr (card_mem_spanningColSubsets_bounds hrank hS))
    (fun S : Finset (Fin m) ↦ t ^ (m - S.card))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc ∑ S ∈ (spanningColSubsets A).filter (fun S ↦ S.card = k), t ^ (m - S.card)
      = ∑ S ∈ spanningColSubsetsOfCard A k, t ^ (m - k) :=
        Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
    _ = (spanningColSubsetsOfCard A k).card * t ^ (m - k) := by rw [Finset.sum_const, smul_eq_mul]

/-- Polynomial formulation of the totally unimodular specialization. -/
theorem zonotopeEhrPoly_latticeGaleDual_of_isTotallyUnimodular {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    (hTU : A.IsTotallyUnimodular) (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hD : IsLatticeGaleDual A D) :
    Dᵀ.zonotopeEhrPoly = ∑ S ∈ spanningColSubsets A, Polynomial.X ^ (m - S.card) := by
  have hA1 : A.minorGcd.natAbs = 1 :=
    minorGcd_natAbs_eq_one_of_isTotallyUnimodular hTU (by simpa [Fintype.card_fin] using hrank)
  rw [zonotopeEhrPoly_latticeGaleDual hrank hD]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [spanningMinorGcd_eq_one_of_mem_spanning hTU hrank hS, hA1, Nat.cast_one, div_one,
    one_smul]

end TotallyUnimodularCase

/-! ### 7. Double lattice Gale duality, erratum counterexample, and witness -/

section DoubleLatticeGaleDual

/-- **Unconditional double lattice Gale dual factorization**: if `A` has full row rank `n`,
`D` is a lattice Gale dual of `A`, and `E` is a lattice Gale dual of `Dᵀ`, then `A = B * Eᵀ` (up
to `n = m - (m - n)`) for a square matrix `B` with `|det B| = A.minorGcd.natAbs`. -/
theorem double_latticeGaleDual_factor {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    {E : Matrix (Fin m) (Fin (m - (m - n))) ℤ}
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hD : IsLatticeGaleDual A D) (hE : IsLatticeGaleDual Dᵀ E) :
    ∃ (B : Matrix (Fin n) (Fin n) ℤ) (h : n = m - (m - n)),
      B.det.natAbs = A.minorGcd.natAbs ∧ A = B * Eᵀ.submatrix (Fin.cast h) id := by
  have hnm : n ≤ m := hrank ▸ Matrix.rank_le_width (A.map (Int.cast : ℤ → ℝ))
  have hdim : n = m - (m - n) := by omega
  obtain ⟨B, A', hA'_gcd, hfac, hker⟩ :=
    Matrix.exists_same_shape_minorGcd_eq_one_of_linearIndependent_row
      (linearIndependent_int_row_of_rank_eq (by simpa [Fintype.card_fin] using hrank))
  have hA'D : IsLatticeGaleDual A' D :=
    ⟨hD.mulVec_injective, fun x ↦ (hker x).trans (hD.mem_ker_iff x)⟩
  have hDT_row : ∀ i : Fin n, Dᵀ *ᵥ A'.row i = 0 := fun i ↦ by
    ext k; have hik : (A' * D) i k = 0 := by rw [hA'D.mul_eq_zero]; rfl
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hik
  choose w hw using fun i : Fin n ↦ (hE.mem_ker_iff (A'.row i)).mp (hDT_row i)
  let V₀ : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k ↦ w i (Fin.cast hdim k)
  let E' : Matrix (Fin n) (Fin m) ℤ := Eᵀ.submatrix (Fin.cast hdim) id
  have hA'_eq : A' = V₀ * E' := by
    ext i j; rw [Matrix.mul_apply]
    exact ((Fintype.sum_equiv (Fin.castOrderIso hdim).toEquiv (fun k ↦ V₀ i k * E' k j)
      (fun t ↦ E j t * w i t) (fun k ↦ by simp [V₀, E', mul_comm])).trans
      (by simpa [Matrix.mulVec, dotProduct] using congrFun (hw i) j)).symm
  have hV_unit : IsUnit V₀.det := (normalize_associated V₀.det).isUnit_iff.mp
    (isUnit_iff_exists_inv.mpr ⟨_, by rw [← hA'_gcd, hA'_eq, Matrix.minorGcd_mul_left]⟩)
  let V : GL (Fin n) ℤ := ((Matrix.isUnit_iff_isUnit_det V₀).mpr hV_unit).unit
  have hB_nat : B.det.natAbs = A.minorGcd.natAbs := by
    rw [show A.minorGcd = normalize B.det by rw [hfac, Matrix.minorGcd_mul_left, hA'_gcd, mul_one]]
    rcases Int.associated_iff.mp (normalize_associated B.det) with h | h <;> simp [h]
  refine ⟨B * (V : Matrix (Fin n) (Fin n) ℤ), hdim, ?_, ?_⟩
  · rw [Matrix.det_mul, Int.natAbs_mul, show (V : Matrix (Fin n) (Fin n) ℤ) = V₀ from rfl,
      Int.natAbs_eq_iff.mpr (Int.isUnit_iff.mp hV_unit), Nat.mul_one, hB_nat]
  · rw [hfac, hA'_eq, show V₀ = (V : Matrix (Fin n) (Fin n) ℤ) from rfl, Matrix.mul_assoc]

/-- **Double lattice Gale duality (sharp unimodular criterion)**: when `A` has full row rank `n`
and `A.minorGcd = 1` (is primitive), applying the lattice Gale dual construction twice returns a
matrix unimodularly equivalent to `A`. -/
theorem double_latticeGaleDual {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    {E : Matrix (Fin m) (Fin (m - (m - n))) ℤ}
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n) (hminor : A.minorGcd = 1)
    (hD : IsLatticeGaleDual A D) (hE : IsLatticeGaleDual Dᵀ E) :
    ∃ (U : GL (Fin n) ℤ) (h : n = m - (m - n)),
      Eᵀ.submatrix (Fin.cast h) id = (U : Matrix (Fin n) (Fin n) ℤ) * A := by
  obtain ⟨B, hdim, hdet, hfac⟩ := double_latticeGaleDual_factor hrank hD hE
  let B_gl : GL (Fin n) ℤ := ((Matrix.isUnit_iff_isUnit_det B).mpr
    (Int.isUnit_iff.mpr (Int.natAbs_eq_iff.mp (by rw [hdet, hminor]; rfl)))).unit
  refine ⟨B_gl⁻¹, hdim, ?_⟩
  calc Eᵀ.submatrix (Fin.cast hdim) id
      = (↑B_gl⁻¹ : Matrix (Fin n) (Fin n) ℤ) *
          ((B_gl : Matrix (Fin n) (Fin n) ℤ) * Eᵀ.submatrix (Fin.cast hdim) id) := by
        simp [← Matrix.mul_assoc]
    _ = (↑B_gl⁻¹ : Matrix (Fin n) (Fin n) ℤ) * A := by
        rw [show (B_gl : Matrix (Fin n) (Fin n) ℤ) = B from rfl, ← hfac]

/-- **Double lattice Gale duality for totally unimodular matrices**. -/
theorem double_latticeGaleDual_of_isTotallyUnimodular {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - n)) ℤ}
    {E : Matrix (Fin m) (Fin (m - (m - n))) ℤ}
    (hTU : A.IsTotallyUnimodular) (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hD : IsLatticeGaleDual A D) (hE : IsLatticeGaleDual Dᵀ E) :
    ∃ (U : GL (Fin n) ℤ) (h : n = m - (m - n)),
      Eᵀ.submatrix (Fin.cast h) id = (U : Matrix (Fin n) (Fin n) ℤ) * A := by
  have hminor : A.minorGcd = 1 := by
    rw [← Int.natAbs_of_nonneg (Matrix.minorGcd_nonneg A),
      minorGcd_natAbs_eq_one_of_isTotallyUnimodular hTU (by simpa [Fintype.card_fin] using hrank)]
    rfl
  exact double_latticeGaleDual hrank hminor hD hE

private lemma rank_eq_of_submatrix_det_ne_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (e : Fin n → Fin m) (hdet : (A.submatrix id e).det ≠ 0) :
    (A.map (Int.cast : ℤ → ℝ)).rank = n := by
  refine le_antisymm (Matrix.rank_le_height _) ?_
  have hdetR : ((A.map (Int.cast : ℤ → ℝ)).submatrix id e).det ≠ 0 := by
    rw [show (A.map (Int.cast : ℤ → ℝ)).submatrix id e =
      (A.submatrix id e).map (Int.cast : ℤ → ℝ) from rfl,
      show ((A.submatrix id e).map (Int.cast : ℤ → ℝ)).det = ((A.submatrix id e).det : ℝ) from
        (RingHom.map_det (Int.castRingHom ℝ) _).symm]
    exact Int.cast_ne_zero.mpr hdet
  calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ = ((A.map (Int.cast : ℤ → ℝ)).submatrix id e).rank := (Matrix.rank_of_det_ne_zero hdetR).symm
    _ ≤ (A.map (Int.cast : ℤ → ℝ)).rank := Matrix.rank_submatrix_le _ id _

/-- **Counterexample to unguarded double lattice Gale duality** (`arXiv:2409.15227v2`, Remark,
lines 913–915): $A = \begin{pmatrix} 2 & 0 \end{pmatrix}$ has successive lattice Gale duals
$D = (0, 1)^T$ and $E = (1, 0)^T$, yet $E^T$ is not unimodularly equivalent to $A$. -/
theorem double_latticeGaleDual_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of ![![2, 0]]
    let D : Matrix (Fin 2) (Fin (2 - 1)) ℤ := Matrix.of ![![0], ![1]]
    let E : Matrix (Fin 2) (Fin (2 - (2 - 1))) ℤ := Matrix.of ![![1], ![0]]
    (A.map (Int.cast : ℤ → ℝ)).rank = 1 ∧ IsLatticeGaleDual A D ∧ IsLatticeGaleDual Dᵀ E ∧
      ¬ ∃ (U : GL (Fin 1) ℤ) (V : GL (Fin 2) ℤ),
          Eᵀ = (U : Matrix (Fin 1) (Fin 1) ℤ) * A * (V : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro A D E
  refine ⟨rank_eq_of_submatrix_det_ne_zero A (fun _ ↦ 0) (by rw [Matrix.det_unique]; decide),
    ⟨fun _ _ h ↦ by ext i; fin_cases i; simpa [D, Matrix.mulVec, dotProduct] using congrFun h 1,
      fun x ↦ ⟨fun hx ↦ ⟨fun _ ↦ x 1, by
        have h0 : 2 * x 0 = 0 := by
          simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
        ext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, show x 0 = 0 by omega]⟩,
      fun ⟨_, hu⟩ ↦ by subst hu; ext i; fin_cases i; simp [A, D, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]⟩⟩,
    ⟨fun _ _ h ↦ by ext i; fin_cases i; simpa [E, Matrix.mulVec, dotProduct] using congrFun h 0,
      fun x ↦ ⟨fun hx ↦ ⟨fun _ ↦ x 0, by
        have hx1 : x 1 = 0 := by
          simpa [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
        ext i; fin_cases i <;> simp [E, Matrix.mulVec, dotProduct, hx1]⟩,
      fun ⟨_, hw⟩ ↦ by subst hw; ext i; fin_cases i; simp [D, E, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]⟩⟩,
    fun ⟨U, V, hUV⟩ ↦ ?_⟩
  have hgcd := congrArg Matrix.minorGcd hUV; rw [Matrix.minorGcd_unit_mul_unit] at hgcd
  let e0 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Fin.ext (by omega)⟩
  let e0' : Fin (2 - (2 - 1)) ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Fin.ext (by omega)⟩
  have hE1 : Eᵀ.minorGcd = 1 := Int.eq_one_of_dvd_one (Matrix.minorGcd_nonneg _) (by
    have hd := Matrix.minorGcd_dvd Eᵀ e0'
    rwa [show (Eᵀ.submatrix id e0').det = 1 by
      rw [show Eᵀ.submatrix id e0' = 1 from by ext i j; fin_cases i; fin_cases j; rfl,
        Matrix.det_one]] at hd)
  have hA2 : A.minorGcd = 2 := by
    refine dvd_antisymm_of_normalize_eq (Matrix.normalize_minorGcd _) (by decide) ?_ ?_
    · have hd := Matrix.minorGcd_dvd A e0
      rwa [show (A.submatrix id e0).det = 2 from by rw [Matrix.det_unique]; rfl] at hd
    · rw [Matrix.dvd_minorGcd_iff]; intro e; rw [Matrix.det_unique]
      change (2 : ℤ) ∣ A 0 (e default); generalize e default = j; fin_cases j <;> decide
  rw [hE1, hA2] at hgcd; omega

/-- Concrete non-unimodular $2 \times 3$ witness verifying `IsLatticeGaleDual` and
`ehrCount (Matrix.zonotope (Dᵀ.map Int.cast)) t = 4 * t + 1`:
$A = \begin{pmatrix} 2 & 2 & 0 \\ 0 & 2 & 1 \end{pmatrix}$ ($\gcd(A) = 2$),
$D = (-1, 1, -2)^T$. -/
theorem latticeGaleZonotope_witness (t : ℕ) :
    let A : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![![2, 2, 0], ![0, 2, 1]]
    let D : Matrix (Fin 3) (Fin (3 - 2)) ℤ := Matrix.of ![![-1], ![1], ![-2]]
    (A.map (Int.cast : ℤ → ℝ)).rank = 2 ∧ A.minorGcd = 2 ∧ IsLatticeGaleDual A D ∧
      LatticePolytope.ehrCount (Matrix.zonotope (Dᵀ.map Int.cast)) t = 4 * t + 1 := by
  intro A D
  have hrank := rank_eq_of_submatrix_det_ne_zero A ![0, 2] (by rw [Matrix.det_fin_two]; simp [A])
  let e02 : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
  have hA2 : A.minorGcd = 2 := by
    refine dvd_antisymm_of_normalize_eq (Matrix.normalize_minorGcd _) (by decide) ?_ ?_
    · have hd := Matrix.minorGcd_dvd A e02
      rwa [show (A.submatrix id e02).det = 2 by rw [Matrix.det_fin_two]; simp [A, e02]] at hd
    · rw [Matrix.dvd_minorGcd_iff]; intro e; rw [Matrix.det_fin_two]
      change (2 : ℤ) ∣ A 0 (e 0) * A 1 (e 1) - A 0 (e 1) * A 1 (e 0)
      generalize e 0 = j₀; generalize e 1 = j₁; fin_cases j₀ <;> fin_cases j₁ <;> decide
  have hAD : IsLatticeGaleDual A D := by
    refine ⟨fun _ _ h ↦ by
        ext i; fin_cases i; simpa [D, Matrix.mulVec, dotProduct] using congrFun h 1,
      fun x ↦ ⟨fun hx ↦ ⟨fun _ ↦ x 1, ?_⟩, fun ⟨_, hu⟩ ↦ by
        subst hu; ext i
        fin_cases i <;> simp [A, D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩⟩
    have h0 : 2 * x 0 + 2 * x 1 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 0
    have h1 : 2 * x 1 + x 2 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 1
    let k0 : Fin (3 - 2) := ⟨0, by decide⟩
    have huniv : (Finset.univ : Finset (Fin (3 - 2))) = {k0} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
    ext i; rw [Matrix.mulVec, dotProduct, huniv, Finset.sum_singleton]
    fin_cases i <;> simp [D, k0] <;> omega
  have hehr : LatticePolytope.ehrCount (Matrix.zonotope (Dᵀ.map Int.cast)) t = 4 * t + 1 := by
    rw [LatticePolytope.ehrCount_zonotope_eq_sum]
    have hli_sing (a : Fin 3) (ha : (fun i : Fin (3 - 2) ↦ (Dᵀ i a : ℝ)) ≠ 0) :
        LinearIndependent ℝ
          (fun j : ({a} : Finset (Fin 3)) ↦ (fun i : Fin (3 - 2) ↦ (Dᵀ i j.1 : ℝ))) := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      rw [Finset.sum_eq_single j (fun x _ hx ↦ False.elim (hx (Subtype.ext
        ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp j.2).symm))))
        (fun hm ↦ False.elim (hm (Finset.mem_univ _)))] at hc
      exact (smul_eq_zero.mp hc).resolve_right
        (by simpa [(Finset.mem_singleton.mp j.2).symm] using ha)
    have hindep : Dᵀ.indepColSubsets = {∅, {0}, {1}, {2}} := by
      ext F; rw [Matrix.mem_indepColSubsets_iff, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hF; have hcard : F.card ≤ 1 := by simpa [Fintype.card_coe,
          Module.finrank_fintype_fun_eq_card] using hF.fintype_card_le_finrank
        rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨a, ha⟩
        rcases Finset.subset_singleton_iff.mp ha with rfl | rfl
        · exact Or.inl rfl
        · fin_cases a <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact linearIndependent_empty_type
        · exact hli_sing 0 (fun h ↦ by have := congrFun h 0; simp [D] at this)
        · exact hli_sing 1 (fun h ↦ by have := congrFun h 0; simp [D] at this)
        · exact hli_sing 2 (fun h ↦ by have := congrFun h 0; simp [D] at this)
    rw [hindep, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Matrix.submatrixMinorGcd_empty,
      show Dᵀ.submatrixMinorGcd {0} = 1 by rw [Matrix.submatrixMinorGcd_singleton]; simp [D],
      show Dᵀ.submatrixMinorGcd {1} = 1 by rw [Matrix.submatrixMinorGcd_singleton]; simp [D],
      show Dᵀ.submatrixMinorGcd {2} = 2 by rw [Matrix.submatrixMinorGcd_singleton]; simp [D]]
    simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]; ring
  exact ⟨hrank, hA2, hAD, hehr⟩

end DoubleLatticeGaleDual

end Papers.arxiv_2409_15227
