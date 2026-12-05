module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04330.GECPStructure

/-!
# GECP LDU Decomposition and Faddeev–Faddeeva Bounds (`arXiv:2405.04330`)

Formalizes the LDU decomposition of a GECP partial LU factorization and the resulting Frobenius
interpolative bounds (`eq.interpbdrightcomplete`) and inverse norm bound (`4^k / min |diag(D)|`)
from Section 5.1 of Anil Damle, Silke Glas, Alex Townsend, and Annan Yu, *"How to reveal the rank
of a matrix?"* (`arXiv:2405.04330`).

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### GECP LDU Factorization and Interpolative Frobenius Bounds (`§5.1`) -/

section GECPLDU

private lemma l2OpNorm_diagonal_le_gecp {n : ℕ} (d : Fin n → ℝ) (B : ℝ)
    (hB : ∀ i, |d i| ≤ B) (hB0 : 0 ≤ B) : l2OpNorm (Matrix.diagonal d) ≤ B := by
  rw [l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin (Matrix.diagonal d)) x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have happ : ((Matrix.toEuclideanLin (Matrix.diagonal d)) x).ofLp i = d i * x.ofLp i := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, happ, sq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hB i)).1 (abs_le.mp (hB i)).2)
      (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg x))).mp hsq

private lemma schur_telescope_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {F : PartialLU A k} (hG : IsGECPPivot F) (p0 : Fin m) (q0 : Fin n)
    (r : ℕ) (hrk : r ≤ k) (hrp : r ≤ p0.1) (hrq : r ≤ q0.1) :
    (hG.prefixLU (Nat.zero_le k)).schur ⟨p0.1, by omega⟩ ⟨q0.1, by omega⟩ =
      (∑ t ∈ Finset.range r,
        if ht : t < k then
          let Ft := hG.prefixLU ht.le
          let i0 : Fin (m - t) := ⟨0, by have := F.hk_m; omega⟩
          let j0 : Fin (n - t) := ⟨0, by have := F.hk_n; omega⟩
          (Ft.schur ⟨p0.1 - t, by have := F.hk_m; have := p0.2; omega⟩ j0 / Ft.schur i0 j0) *
            Ft.schur i0 ⟨q0.1 - t, by have := F.hk_n; have := q0.2; omega⟩
        else 0) +
        (hG.prefixLU hrk).schur ⟨p0.1 - r, by omega⟩ ⟨q0.1 - r, by omega⟩ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrk' : r ≤ k := Nat.le_of_succ_le hrk
    have hrp' : r ≤ p0.1 := Nat.le_of_succ_le hrp
    have hrq' : r ≤ q0.1 := Nat.le_of_succ_le hrq
    have hih := ih hrk' hrp' hrq'
    rw [hih, Finset.sum_range_succ, dite_eq_left (show r < k from hrk), add_assoc]
    congr 1
    obtain ⟨_, hstep⟩ := schur_step_eq hG hrk
    let a : Fin (m - (r + 1)) := ⟨p0.1 - (r + 1), by omega⟩
    let b : Fin (n - (r + 1)) := ⟨q0.1 - (r + 1), by omega⟩
    have hst := hstep a b
    have ha' : (⟨a.1 + 1, by omega⟩ : Fin (m - r)) = ⟨p0.1 - r, by omega⟩ := by
      ext; dsimp [a]; omega
    have hb' : (⟨b.1 + 1, by omega⟩ : Fin (n - r)) = ⟨q0.1 - r, by omega⟩ := by
      ext; dsimp [b]; omega
    rw [ha', hb'] at hst
    rw [hst]
    ring

/-- **GECP LDU and interpolative Frobenius bounds (`§5.1`, `eq.interpbdrightcomplete`)**:
if `F : PartialLU A k` is a GECP pivot, then `F.A11 = L * diagonal d * U`,
`F.A12 = L * diagonal d * U₁₂`, and `F.A21 = L₂₁ * diagonal d * U` where `d t = S_t(0, 0) ≠ 0`,
`L, U` are unit triangular with entries in `[-1, 1]`, `‖F.A11⁻¹ * F.A12‖_F ≤ 2^k √(k(n-k))`,
`‖F.A21 * F.A11⁻¹‖_F ≤ 2^k √(k(m-k))`, and for `t0` minimizing `|d t|`,
`‖F.A11⁻¹‖₂ ≤ 4^k / |d t0|`. -/
theorem partialLU_gecp_ldu_bounds {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) (hG : IsGECPPivot F) :
    ∃ (d : Fin k → ℝ),
      (∀ t : Fin k,
        let Ft := hG.prefixLU t.2.le
        d t = Ft.schur ⟨0, by have := F.hk_m; have := t.2; omega⟩
          ⟨0, by have := F.hk_n; have := t.2; omega⟩ ∧ d t ≠ 0) ∧
      frobNorm (F.A11⁻¹ * F.A12) ≤ 2 ^ k * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) ∧
      frobNorm (F.A21 * F.A11⁻¹) ≤ 2 ^ k * Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ)) ∧
      (∀ t0 : Fin k, (∀ t : Fin k, |d t0| ≤ |d t|) →
        l2OpNorm F.A11⁻¹ ≤ 4 ^ k / |d t0|) := by
  let S_diag (t : Fin k) : ℝ :=
    let Ft := hG.prefixLU t.2.le
    Ft.schur ⟨0, by have := F.hk_m; have := t.2; omega⟩
      ⟨0, by have := F.hk_n; have := t.2; omega⟩
  have hS_ne0 : ∀ t : Fin k, S_diag t ≠ 0 := fun t ↦ (schur_step_eq hG t.2).1
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i t ↦
    if hti : t.1 ≤ i.1 then
      let Ft := hG.prefixLU t.2.le
      Ft.schur ⟨i.1 - t.1, by have := F.hk_m; have := i.2; omega⟩
        ⟨0, by have := F.hk_n; have := t.2; omega⟩ / S_diag t
    else 0
  let U : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun t j ↦
    if htj : t.1 ≤ j.1 then
      let Ft := hG.prefixLU t.2.le
      Ft.schur ⟨0, by have := F.hk_m; have := t.2; omega⟩
        ⟨j.1 - t.1, by have := F.hk_n; have := j.2; omega⟩ / S_diag t
    else 0
  let L21 : Matrix (Fin (m - k)) (Fin k) ℝ := Matrix.of fun i' t ↦
    let Ft := hG.prefixLU t.2.le
    Ft.schur ⟨k - t.1 + i'.1, by have := F.hk_m; have := t.2; have := i'.2; omega⟩
      ⟨0, by have := F.hk_n; have := t.2; omega⟩ / S_diag t
  let U12 : Matrix (Fin k) (Fin (n - k)) ℝ := Matrix.of fun t j' ↦
    let Ft := hG.prefixLU t.2.le
    Ft.schur ⟨0, by have := F.hk_m; have := t.2; omega⟩
      ⟨k - t.1 + j'.1, by have := F.hk_n; have := t.2; have := j'.2; omega⟩ / S_diag t
  have hL_zero : ∀ i t : Fin k, ¬ t.1 ≤ i.1 → L i t = 0 := fun i t hnot ↦ by
    dsimp only [L]
    rw [Matrix.of_apply, dite_eq_right_iff]
    exact fun hti ↦ absurd hti hnot
  have hU_zero : ∀ t j : Fin k, ¬ t.1 ≤ j.1 → U t j = 0 := fun t j hnot ↦ by
    dsimp only [U]
    rw [Matrix.of_apply, dite_eq_right_iff]
    exact fun htj ↦ absurd htj hnot
  have hL_tri : L.IsUnitLowerTriangular := by
    rw [Matrix.isUnitLowerTriangular_def]
    refine ⟨fun i j hij ↦ hL_zero i j (not_le.mpr hij), fun i ↦ ?_⟩
    simp only [L, Matrix.of_apply, le_refl, ↓reduceDIte, Nat.sub_self]
    exact div_self (hS_ne0 i)
  have hU_tri : U.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ hU_zero i j (not_le.mpr hij), fun i ↦ ?_⟩
    simp only [U, Matrix.of_apply, le_refl, ↓reduceDIte, Nat.sub_self]
    exact div_self (hS_ne0 i)
  have hL_bd : ∀ i j, |L i j| ≤ 1 := fun i j ↦ by
    dsimp only [L, Matrix.of_apply]
    by_cases hji : j.1 ≤ i.1
    · simp only [hji, ↓reduceDIte]
      have hpiv := hG.hpivot j.1 j.2 ⟨i.1 - j.1, by have := F.hk_m; omega⟩
        ⟨0, by have := F.hk_n; omega⟩
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr (hS_ne0 j))).mpr hpiv
    · simp [hji]
  have hU_bd : ∀ i j, |U i j| ≤ 1 := fun i j ↦ by
    dsimp only [U, Matrix.of_apply]
    by_cases hij : i.1 ≤ j.1
    · simp only [hij, ↓reduceDIte]
      have hpiv := hG.hpivot i.1 i.2 ⟨0, by have := F.hk_m; omega⟩
        ⟨j.1 - i.1, by have := F.hk_n; omega⟩
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr (hS_ne0 i))).mpr hpiv
    · simp [hij]
  have hL21_bd : Matrix.entryMaxNorm L21 ≤ 1 := by
    rw [Matrix.entryMaxNorm_le_iff]
    refine ⟨zero_le_one, fun i' t ↦ ?_⟩
    dsimp only [L21, Matrix.of_apply]
    have hpiv := hG.hpivot t.1 t.2 ⟨k - t.1 + i'.1, by have := F.hk_m; omega⟩
      ⟨0, by have := F.hk_n; omega⟩
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr (hS_ne0 t))).mpr hpiv
  have hU12_bd : Matrix.entryMaxNorm U12 ≤ 1 := by
    rw [Matrix.entryMaxNorm_le_iff]
    refine ⟨zero_le_one, fun t j' ↦ ?_⟩
    dsimp only [U12, Matrix.of_apply]
    have hpiv := hG.hpivot t.1 t.2 ⟨0, by have := F.hk_m; omega⟩
      ⟨k - t.1 + j'.1, by have := F.hk_n; omega⟩
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr (hS_ne0 t))).mpr hpiv
  have hterm_simp : ∀ (t : Fin k) (p0 : Fin m) (q0 : Fin n) (htp : t.1 ≤ p0.1) (htq : t.1 ≤ q0.1),
      let Ft := hG.prefixLU t.2.le
      let i0 : Fin (m - t.1) := ⟨0, by have := Ft.hk_m; omega⟩
      let j0 : Fin (n - t.1) := ⟨0, by have := Ft.hk_n; omega⟩
      (Ft.schur ⟨p0.1 - t.1, by omega⟩ j0 / Ft.schur i0 j0) *
          Ft.schur i0 ⟨q0.1 - t.1, by omega⟩ =
        (Ft.schur ⟨p0.1 - t.1, by omega⟩ j0 / S_diag t) * S_diag t *
          (Ft.schur i0 ⟨q0.1 - t.1, by omega⟩ / S_diag t) := fun t p0 q0 _ _ ↦ by
    change (hG.prefixLU t.2.le).schur _ _ / S_diag t * _ = _
    have hne : S_diag t ≠ 0 := hS_ne0 t
    field_simp [hne]
  have hF0_eq : ∀ (a : Fin m) (b : Fin n),
      F.permuted a b = (hG.prefixLU (Nat.zero_le k)).schur ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ :=
    fun a b ↦ by rw [partialLU_schur_apply_zero]; rfl
  have hA11_ldu : F.A11 = L * Matrix.diagonal S_diag * U := by
    ext i j
    rw [PartialLU.A11_def, Matrix.submatrix_apply, hF0_eq]
    let r := min i.1 j.1
    have hrk : r ≤ k := (min_le_left i.1 j.1).trans i.2.le
    have htel := schur_telescope_eq hG (headEmb F.hk_m i) (headEmb F.hk_n j) r hrk
      (min_le_left _ _) (min_le_right _ _)
    rw [htel]
    simp only [headEmb_apply, Fin.val_castLE]
    have hlhs : (L * Matrix.diagonal S_diag * U) i j =
        ∑ t : Fin k, L i t * S_diag t * U t j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single t]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs]
    have hsum_eq : (∑ t ∈ Finset.range r, if ht : t < k then
        let Ft := hG.prefixLU ht.le
        let i0 : Fin (m - t) := ⟨0, by have := F.hk_m; omega⟩
        let j0 : Fin (n - t) := ⟨0, by have := F.hk_n; omega⟩
        (Ft.schur ⟨i.1 - t, by have := F.hk_m; have := i.2; omega⟩ j0 / Ft.schur i0 j0) *
          Ft.schur i0 ⟨j.1 - t, by have := F.hk_n; have := j.2; omega⟩ else 0) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < r), L i t * S_diag t * U t j := by
      refine Finset.sum_bij (fun t _ ↦ ⟨t, by have := Finset.mem_range.mp ‹_›; omega⟩)
        ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro t ht; exact ⟨t.1, Finset.mem_range.mpr (Finset.mem_filter.mp ht).2, rfl⟩
      · intro t ht
        have htr : t < r := Finset.mem_range.mp ht
        have htk : t < k := lt_of_lt_of_le htr hrk
        have hti : t ≤ i.1 := htr.le.trans (min_le_left _ _)
        have htj : t ≤ j.1 := htr.le.trans (min_le_right _ _)
        rw [dite_eq_left htk]
        simp only [L, U, Matrix.of_apply, dite_eq_left hti, dite_eq_left htj]
        exact hterm_simp ⟨t, htk⟩ (headEmb F.hk_m i) (headEmb F.hk_n j) hti htj
    have hrk_lt : r < k := lt_of_le_of_lt (min_le_left i.1 j.1) i.2
    let rFin : Fin k := ⟨r, hrk_lt⟩
    have hsplit : (∑ t : Fin k, L i t * S_diag t * U t j) =
        (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < r), L i t * S_diag t * U t j) +
          L i rFin * S_diag rFin * U rFin j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin k ↦ t.1 ≤ r)]
      have hgt0 : ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ ¬ t.1 ≤ r),
          L i t * S_diag t * U t j = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have hnot : r < t.1 := not_le.mp (Finset.mem_filter.mp ht).2
        rcases min_cases i.1 j.1 with ⟨hm1, _⟩ | ⟨hm2, _⟩
        · simp [hL_zero i t (by omega)]
        · simp [hU_zero t j (by omega)]
      rw [hgt0, add_zero]
      have hle_eq : Finset.univ.filter (fun t : Fin k ↦ t.1 ≤ r) =
          insert rFin (Finset.univ.filter (fun t : Fin k ↦ t.1 < r)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, rFin]; omega
      rw [hle_eq, Finset.sum_insert (by simp [rFin]), add_comm]
    have hlast : (hG.prefixLU hrk).schur
        ⟨i.1 - r, by have := F.hk_m; have := i.2; omega⟩
        ⟨j.1 - r, by have := F.hk_n; have := j.2; omega⟩ =
        L i rFin * S_diag rFin * U rFin j := by
      have hri : r ≤ i.1 := min_le_left _ _
      have hrj : r ≤ j.1 := min_le_right _ _
      simp only [L, U, Matrix.of_apply, dite_eq_left hri, dite_eq_left hrj, rFin]
      rcases le_or_gt i.1 j.1 with hij | hji
      · have hreq : r = i.1 := min_eq_left hij
        have hsub0 : i.1 - r = 0 := by omega
        simp_rw [hsub0]
        change (hG.prefixLU hrk).schur ⟨0, _⟩ ⟨j.1 - r, _⟩ =
          ((hG.prefixLU hrk).schur ⟨0, _⟩ ⟨0, _⟩ / S_diag rFin) * S_diag rFin *
            ((hG.prefixLU hrk).schur ⟨0, _⟩ ⟨j.1 - r, _⟩ / S_diag rFin)
        have hne : S_diag rFin ≠ 0 := hS_ne0 rFin
        have hdiag : (hG.prefixLU hrk).schur ⟨0, by have := F.hk_m; omega⟩
            ⟨0, by have := F.hk_n; omega⟩ = S_diag rFin := rfl
        rw [hdiag, div_self hne, one_mul, mul_div_cancel₀ _ hne]
      · have hreq : r = j.1 := min_eq_right hji.le
        have hsub0 : j.1 - r = 0 := by omega
        simp_rw [hsub0]
        change (hG.prefixLU hrk).schur ⟨i.1 - r, _⟩ ⟨0, _⟩ =
          ((hG.prefixLU hrk).schur ⟨i.1 - r, _⟩ ⟨0, _⟩ / S_diag rFin) * S_diag rFin *
            ((hG.prefixLU hrk).schur ⟨0, _⟩ ⟨0, _⟩ / S_diag rFin)
        have hne : S_diag rFin ≠ 0 := hS_ne0 rFin
        have hdiag : (hG.prefixLU hrk).schur ⟨0, by have := F.hk_m; omega⟩
            ⟨0, by have := F.hk_n; omega⟩ = S_diag rFin := rfl
        rw [hdiag, div_self hne, mul_one, div_mul_cancel₀ _ hne]
    rw [hsum_eq, hlast, ← hsplit]
  have hA12_ldu : F.A12 = L * Matrix.diagonal S_diag * U12 := by
    ext i j'
    rw [PartialLU.A12_def, Matrix.submatrix_apply, hF0_eq]
    have htel := schur_telescope_eq hG (headEmb F.hk_m i) (tailEmb F.hk_n j') i.1 i.2.le
      le_rfl (by simp; omega)
    rw [htel]
    simp only [headEmb_apply, Fin.val_castLE]
    have hlhs : (L * Matrix.diagonal S_diag * U12) i j' =
        ∑ t : Fin k, L i t * S_diag t * U12 t j' := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single t]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs]
    have hsum_eq : (∑ t ∈ Finset.range i.1, if ht : t < k then
        let Ft := hG.prefixLU ht.le
        let i0 : Fin (m - t) := ⟨0, by have := F.hk_m; omega⟩
        let j0 : Fin (n - t) := ⟨0, by have := F.hk_n; omega⟩
        (Ft.schur ⟨i.1 - t, by have := F.hk_m; have := i.2; omega⟩ j0 / Ft.schur i0 j0) *
          Ft.schur i0 ⟨(tailEmb F.hk_n j').1 - t,
            by have := F.hk_n; have := (tailEmb F.hk_n j').2; omega⟩ else 0) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < i.1), L i t * S_diag t * U12 t j' := by
      refine Finset.sum_bij (fun t _ ↦ ⟨t, by have := Finset.mem_range.mp ‹_›; omega⟩)
        ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro t ht; exact ⟨t.1, Finset.mem_range.mpr (Finset.mem_filter.mp ht).2, rfl⟩
      · intro t ht
        have hti : t < i.1 := Finset.mem_range.mp ht
        have htk : t < k := lt_trans hti i.2
        have htq : t ≤ (tailEmb F.hk_n j').1 := by simp; omega
        rw [dite_eq_left htk]
        have hsub : k - t + j'.1 = (tailEmb F.hk_n j').1 - t := by simp; omega
        simp only [L, U12, Matrix.of_apply, dite_eq_left hti.le, hsub]
        exact hterm_simp ⟨t, htk⟩ (headEmb F.hk_m i) (tailEmb F.hk_n j') hti.le htq
    have hsplit : (∑ t : Fin k, L i t * S_diag t * U12 t j') =
        (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < i.1), L i t * S_diag t * U12 t j') +
          L i i * S_diag i * U12 i j' := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin k ↦ t.1 ≤ i.1)]
      have hgt0 : ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ ¬ t.1 ≤ i.1),
          L i t * S_diag t * U12 t j' = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        simp [hL_zero i t (Finset.mem_filter.mp ht).2]
      rw [hgt0, add_zero]
      have hle_eq : Finset.univ.filter (fun t : Fin k ↦ t.1 ≤ i.1) =
          insert i (Finset.univ.filter (fun t : Fin k ↦ t.1 < i.1)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hle_eq, Finset.sum_insert (by simp), add_comm]
    have hlast : (hG.prefixLU i.2.le).schur
        ⟨i.1 - i.1, by have := F.hk_m; have := i.2; omega⟩
        ⟨(tailEmb F.hk_n j').1 - i.1,
          by have := (tailEmb F.hk_n j').2; have := F.hk_n; have := i.2; omega⟩ =
        L i i * S_diag i * U12 i j' := by
      have hLii : L i i = 1 := hL_tri.2 i
      have hne : S_diag i ≠ 0 := hS_ne0 i
      have hsub1 : i.1 - i.1 = 0 := Nat.sub_self i.1
      have hsub2 : (tailEmb F.hk_n j').1 - i.1 = k - i.1 + j'.1 := by simp; omega
      simp_rw [hsub1, hsub2]
      rw [hLii, one_mul]
      dsimp only [U12, Matrix.of_apply]
      rw [mul_div_cancel₀ _ hne]
    rw [hsum_eq, hlast, ← hsplit]
  have hA21_ldu : F.A21 = L21 * Matrix.diagonal S_diag * U := by
    ext i' j
    rw [PartialLU.A21_def, Matrix.submatrix_apply, hF0_eq]
    have htel := schur_telescope_eq hG (tailEmb F.hk_m i') (headEmb F.hk_n j) j.1 j.2.le
      (by simp; omega) le_rfl
    rw [htel]
    simp only [headEmb_apply, Fin.val_castLE]
    have hlhs : (L21 * Matrix.diagonal S_diag * U) i' j =
        ∑ t : Fin k, L21 i' t * S_diag t * U t j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single t]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs]
    have hsum_eq : (∑ t ∈ Finset.range j.1, if ht : t < k then
        let Ft := hG.prefixLU ht.le
        let i0 : Fin (m - t) := ⟨0, by have := F.hk_m; omega⟩
        let j0 : Fin (n - t) := ⟨0, by have := F.hk_n; omega⟩
        (Ft.schur ⟨(tailEmb F.hk_m i').1 - t,
            by have := F.hk_m; have := (tailEmb F.hk_m i').2; omega⟩ j0 / Ft.schur i0 j0) *
          Ft.schur i0 ⟨j.1 - t, by have := F.hk_n; have := j.2; omega⟩ else 0) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < j.1), L21 i' t * S_diag t * U t j := by
      refine Finset.sum_bij (fun t _ ↦ ⟨t, by have := Finset.mem_range.mp ‹_›; omega⟩)
        ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro t ht; exact ⟨t.1, Finset.mem_range.mpr (Finset.mem_filter.mp ht).2, rfl⟩
      · intro t ht
        have htj : t < j.1 := Finset.mem_range.mp ht
        have htk : t < k := lt_trans htj j.2
        have htp : t ≤ (tailEmb F.hk_m i').1 := by simp; omega
        rw [dite_eq_left htk]
        have hsub : k - t + i'.1 = (tailEmb F.hk_m i').1 - t := by simp; omega
        simp only [L21, U, Matrix.of_apply, dite_eq_left htj.le, hsub]
        exact hterm_simp ⟨t, htk⟩ (tailEmb F.hk_m i') (headEmb F.hk_n j) htp htj.le
    have hsplit : (∑ t : Fin k, L21 i' t * S_diag t * U t j) =
        (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < j.1), L21 i' t * S_diag t * U t j) +
          L21 i' j * S_diag j * U j j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin k ↦ t.1 ≤ j.1)]
      have hgt0 : ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ ¬ t.1 ≤ j.1),
          L21 i' t * S_diag t * U t j = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        simp [hU_zero t j (Finset.mem_filter.mp ht).2]
      rw [hgt0, add_zero]
      have hle_eq : Finset.univ.filter (fun t : Fin k ↦ t.1 ≤ j.1) =
          insert j (Finset.univ.filter (fun t : Fin k ↦ t.1 < j.1)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hle_eq, Finset.sum_insert (by simp), add_comm]
    have hlast : (hG.prefixLU j.2.le).schur
        ⟨(tailEmb F.hk_m i').1 - j.1,
          by have := (tailEmb F.hk_m i').2; have := F.hk_m; have := j.2; omega⟩
        ⟨j.1 - j.1, by have := F.hk_n; have := j.2; omega⟩ =
        L21 i' j * S_diag j * U j j := by
      have hUjj : U j j = 1 := hU_tri.apply_diag j
      have hne : S_diag j ≠ 0 := hS_ne0 j
      have hsub1 : (tailEmb F.hk_m i').1 - j.1 = k - j.1 + i'.1 := by simp; omega
      have hsub2 : j.1 - j.1 = 0 := Nat.sub_self j.1
      simp_rw [hsub1, hsub2]
      rw [hUjj, mul_one]
      dsimp only [L21, Matrix.of_apply]
      rw [div_mul_cancel₀ _ hne]
    rw [hsum_eq, hlast, ← hsplit]
  let Dinv := Matrix.diagonal fun t : Fin k ↦ (S_diag t)⁻¹
  have hD_inv : Matrix.diagonal S_diag * Dinv = 1 := by
    have hfun : (fun i ↦ S_diag i * (S_diag i)⁻¹) = fun _ ↦ 1 :=
      funext fun i ↦ mul_inv_cancel₀ (hS_ne0 i)
    rw [Matrix.diagonal_mul_diagonal, hfun, Matrix.diagonal_one]
  have hinv_D : Dinv * Matrix.diagonal S_diag = 1 := by
    have hfun : (fun i ↦ (S_diag i)⁻¹ * S_diag i) = fun _ ↦ 1 :=
      funext fun i ↦ inv_mul_cancel₀ (hS_ne0 i)
    rw [Matrix.diagonal_mul_diagonal, hfun, Matrix.diagonal_one]
  have hL_tri' : Lᵀ.IsUpperTriangular := fun i j hij ↦
    hL_tri.1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  have hL_det : IsUnit L.det := by
    rw [← Matrix.det_transpose L, Matrix.det_of_isUpperTriangular hL_tri']
    simp [hL_tri.2]
  have hA11_inv : F.A11⁻¹ = U⁻¹ * Dinv * L⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hA11_ldu]
    calc (U⁻¹ * Dinv * L⁻¹) * (L * Matrix.diagonal S_diag * U)
        = U⁻¹ * Dinv * (L⁻¹ * L) * Matrix.diagonal S_diag * U := by
          simp only [Matrix.mul_assoc]
      _ = U⁻¹ * (Dinv * Matrix.diagonal S_diag) * U := by
          rw [Matrix.nonsing_inv_mul L hL_det, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U⁻¹ * U := by rw [hinv_D, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul U hU_tri.isUnit_det
  have hA11A12 : F.A11⁻¹ * F.A12 = U⁻¹ * U12 := by
    rw [hA11_inv, hA12_ldu]
    calc (U⁻¹ * Dinv * L⁻¹) * (L * Matrix.diagonal S_diag * U12)
        = U⁻¹ * Dinv * (L⁻¹ * L) * Matrix.diagonal S_diag * U12 := by
          simp only [Matrix.mul_assoc]
      _ = U⁻¹ * (Dinv * Matrix.diagonal S_diag) * U12 := by
          rw [Matrix.nonsing_inv_mul L hL_det, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U⁻¹ * U12 := by rw [hinv_D, Matrix.mul_one]
  have hA21A11 : F.A21 * F.A11⁻¹ = L21 * L⁻¹ := by
    rw [hA21_ldu, hA11_inv]
    calc (L21 * Matrix.diagonal S_diag * U) * (U⁻¹ * Dinv * L⁻¹)
        = L21 * Matrix.diagonal S_diag * (U * U⁻¹) * Dinv * L⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = L21 * (Matrix.diagonal S_diag * Dinv) * L⁻¹ := by
          rw [Matrix.mul_nonsing_inv U hU_tri.isUnit_det, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = L21 * L⁻¹ := by rw [hD_inv, Matrix.mul_one]
  have hfrob_Uinv : frobNorm U⁻¹ ≤ 2 ^ k := by
    refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
    rw [frobNorm_sq,
      show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Matrix.sum_sq_inv_le_four_pow_of_isUpperUnitriangular hU_tri hU_bd
  have hfrob_Linv : frobNorm L⁻¹ ≤ 2 ^ k := by
    refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
    rw [frobNorm_sq,
      show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Matrix.sum_sq_inv_le_four_pow_of_isUnitLowerTriangular hL_tri hL_bd
  refine ⟨S_diag, fun t ↦ ⟨rfl, hS_ne0 t⟩, ?_, ?_, fun t0 ht0 ↦ ?_⟩
  · rw [hA11A12]
    have hU12_f : frobNorm U12 ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
      have h0 := frobNorm_le_sqrt_mul_entryMaxNorm U12
      exact h0.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hU12_bd)
    exact (frobNorm_mul_le U⁻¹ U12).trans
      (mul_le_mul hfrob_Uinv hU12_f (frobNorm_nonneg _) (by positivity))
  · rw [hA21A11]
    have hL21_f : frobNorm L21 ≤ Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ)) := by
      have h0 := frobNorm_le_sqrt_mul_entryMaxNorm L21
      rw [mul_comm (((m - k : ℕ) : ℝ)) (k : ℝ)] at h0
      exact h0.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hL21_bd)
    refine (frobNorm_mul_le L21 L⁻¹).trans ?_
    rw [mul_comm (2 ^ k : ℝ)]
    exact mul_le_mul hL21_f hfrob_Linv (frobNorm_nonneg _) (Real.sqrt_nonneg _)
  · rw [hA11_inv]
    have hD_norm : l2OpNorm Dinv ≤ 1 / |S_diag t0| := by
      refine l2OpNorm_diagonal_le_gecp _ (1 / |S_diag t0|) (fun t ↦ ?_) (by positivity)
      rw [abs_inv, one_div]
      exact inv_anti₀ (abs_pos.mpr (hS_ne0 t0)) (ht0 t)
    have h1 := (l2OpNorm_mul_le (U⁻¹ * Dinv) L⁻¹).trans
      (mul_le_mul_of_nonneg_right (l2OpNorm_mul_le U⁻¹ Dinv) (l2OpNorm_nonneg _))
    have h2 : l2OpNorm U⁻¹ ≤ 2 ^ k := (l2OpNorm_le_frobNorm _).trans hfrob_Uinv
    have h3 : l2OpNorm L⁻¹ ≤ 2 ^ k := (l2OpNorm_le_frobNorm _).trans hfrob_Linv
    calc l2OpNorm (U⁻¹ * Dinv * L⁻¹)
        ≤ l2OpNorm U⁻¹ * l2OpNorm Dinv * l2OpNorm L⁻¹ := h1
      _ ≤ 2 ^ k * (1 / |S_diag t0|) * 2 ^ k :=
          mul_le_mul (mul_le_mul h2 hD_norm (l2OpNorm_nonneg _) (by positivity)) h3
            (l2OpNorm_nonneg _) (by positivity)
      _ = 4 ^ k / |S_diag t0| := by
          rw [show (2 : ℝ) ^ k * (1 / |S_diag t0|) * 2 ^ k = ((2 : ℝ) ^ k * 2 ^ k) / |S_diag t0|
            by ring, ← mul_pow]
          norm_num

end GECPLDU

end Papers.arxiv_2405_04330
