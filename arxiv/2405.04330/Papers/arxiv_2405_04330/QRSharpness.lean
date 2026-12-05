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

public import Papers.arxiv_2405_04330.QRFactorization

import Papers.arxiv_2405_04330.GESharpness

/-!
# Sharpness Example for Local Maximum Volume QR (`arXiv:2405.04330`)

Formalizes the Section 4.1 sharpness example from Anil Damle, Silke Glas, Alex Townsend, and
Annan Yu, *"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`):

- The `(k + 1) × n` family `qrSharpMat n k` (`k ≥ 2`, `k + 1 ≤ n`) satisfying
  `Aᵀ A = geSharpMat n n k`.
- `qr_sharpness_witness`: `qrSharpMat n k` admits a `PartialQR` with `colPerm = 1` selecting a
  local maximum volume column subset `A[:, 0..k)`, yet
  `σ_0(A - A_k) ≥ √((k + 2)(n - k) / 4) * σ_k(A)`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### Sharpness Example for Local Maximum Volume QR (`§4.1`) -/

private lemma qr_telescope_sum (k : ℕ) :
    ∀ t : ℕ, t ≤ k →
      (∑ r ∈ Finset.range t, (1 : ℝ) / (((k - r + 1 : ℕ) : ℝ) * ((k - r + 2 : ℕ) : ℝ))) =
        1 / ((k - t + 2 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro htk
    have h1 := ih (Nat.le_of_succ_le htk)
    rw [Finset.sum_range_succ, h1]
    have ha : ((k - t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast1 : ((k - (t + 1) + 2 : ℕ) : ℝ) = ((k - t + 1 : ℕ) : ℝ) := by
      norm_cast; omega
    have hcast2 : ((k - t + 2 : ℕ) : ℝ) = ((k - t + 1 : ℕ) : ℝ) + 1 := by
      norm_cast
    rw [hcast1, hcast2]
    field_simp [ha]
    ring

/-- Explicit `(k + 1) × n` QR sharpness matrix (`§4.1`) whose Gram matrix equals
`geSharpMat n n k`. -/
def qrSharpMat (n k : ℕ) : Matrix (Fin (k + 1)) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    Real.sqrt ((k : ℝ) + 2) *
      if r.1 < k then
        if r.1 = c.1 then Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) / ((k - r.1 + 2 : ℕ) : ℝ))
        else if r.1 < c.1 then
          -1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))
        else 0
      else if k ≤ c.1 then 1 / Real.sqrt 2 else 0

private lemma qrSharpMat_transpose_mul_self {n k : ℕ} (_hk : 2 ≤ k) (_hn : k + 1 ≤ n) :
    (qrSharpMat n k)ᵀ * qrSharpMat n k = geSharpMat n n k := by
  have hk2_nn : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  have hsq_k2 : Real.sqrt ((k : ℝ) + 2) ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt hk2_nn
  have hcol_le : ∀ (c₁ c₂ : Fin n), c₁.1 ≤ c₂.1 →
      ((qrSharpMat n k)ᵀ * qrSharpMat n k) c₁ c₂ = geSharpMat n n k c₁ c₂ := by
    intro c₁ c₂ hle
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rw [Fin.sum_univ_castSucc]
    have hprod_simp : ∀ r : Fin k,
        qrSharpMat n k r.castSucc c₁ * qrSharpMat n k r.castSucc c₂ =
          ((k : ℝ) + 2) *
            ((if r.1 = c₁.1 then Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) / ((k - r.1 + 2 : ℕ) : ℝ))
              else if r.1 < c₁.1 then
                -1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))
              else 0) *
             (if r.1 = c₂.1 then Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) / ((k - r.1 + 2 : ℕ) : ℝ))
              else if r.1 < c₂.1 then
                -1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))
              else 0)) := fun r ↦ by
      simp only [qrSharpMat, Matrix.of_apply, Fin.val_castSucc, r.2, ↓reduceIte]
      rw [mul_mul_mul_comm, ← sq, hsq_k2]
    simp_rw [hprod_simp]
    rw [← Finset.mul_sum]
    have hterm_lt : ∀ r : Fin k, r.1 < c₁.1 →
        (if r.1 = c₁.1 then Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) / ((k - r.1 + 2 : ℕ) : ℝ))
          else if r.1 < c₁.1 then
            -1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))
          else 0) *
        (if r.1 = c₂.1 then Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) / ((k - r.1 + 2 : ℕ) : ℝ))
          else if r.1 < c₂.1 then
            -1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))
          else 0) =
        1 / (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ)) := by
      intro r hr
      have hr2 : r.1 < c₂.1 := lt_of_lt_of_le hr hle
      simp only [hr.ne, hr, hr2.ne, hr2, ↓reduceIte]
      have ha : (0 : ℝ) ≤ ((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ) := by positivity
      calc (-1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))) *
            (-1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ)))
          = 1 / (Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ)) ^ 2) := by ring
        _ = 1 / (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ)) := by
            rw [Real.sq_sqrt ha]
    by_cases hc₁ : c₁.1 < k
    · have hlast : qrSharpMat n k (Fin.last k) c₁ * qrSharpMat n k (Fin.last k) c₂ = 0 := by
        simp [qrSharpMat, not_le.mpr hc₁]
      rw [hlast, add_zero]
      let c1k : Fin k := ⟨c₁.1, hc₁⟩
      let term : Fin k → ℝ := fun r ↦
        (if r.1 = c₁.1 then Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) / ((k - r.1 + 2 : ℕ) : ℝ))
          else if r.1 < c₁.1 then
            -1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))
          else 0) *
        (if r.1 = c₂.1 then Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) / ((k - r.1 + 2 : ℕ) : ℝ))
          else if r.1 < c₂.1 then
            -1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))
          else 0)
      change ((k : ℝ) + 2) * (∑ r : Fin k, term r) = _
      have hsplit : (∑ r : Fin k, term r) =
          (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < c₁.1), term r) + term c1k := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k ↦ r.1 ≤ c₁.1)]
        have hgt0 : ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ ¬ r.1 ≤ c₁.1), term r = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hnot : ¬ r.1 ≤ c₁.1 := (Finset.mem_filter.mp hr).2
          simp [term, Nat.ne_of_gt (not_le.mp hnot), not_lt_of_ge (not_lt.mp (fun h ↦ hnot h.le))]
        rw [hgt0, add_zero]
        have hle_split : Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ c₁.1) =
            insert c1k (Finset.univ.filter (fun r : Fin k ↦ r.1 < c₁.1)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, c1k]; omega
        rw [hle_split, Finset.sum_insert (by simp [c1k]), add_comm]
      rw [hsplit]
      have hprefix : (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < c₁.1), term r) =
          1 / ((k - c₁.1 + 2 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
        have hsum_congr : (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < c₁.1), term r) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < c₁.1),
              (1 : ℝ) / (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun r hr ↦ hterm_lt r (Finset.mem_filter.mp hr).2
        rw [hsum_congr]
        have hbij : (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < c₁.1),
            (1 : ℝ) / (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))) =
            ∑ r ∈ Finset.range c₁.1,
              (1 : ℝ) / (((k - r + 1 : ℕ) : ℝ) * ((k - r + 2 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun r _ ↦ r.1) ?_ ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm
            have hm' : m < c₁.1 := Finset.mem_range.mp hm
            exact ⟨⟨m, lt_trans hm' hc₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
          · intro _ _; rfl
        rw [hbij]
        exact qr_telescope_sum k c₁.1 hc₁.le
      rw [hprefix]
      have hden2 : ((k - c₁.1 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      by_cases heq : c₁.1 = c₂.1
      · have hc₂ : c₂.1 < k := heq ▸ hc₁
        dsimp only [term]
        simp only [c1k, heq, ↓reduceIte, geSharpMat_apply, hc₂, and_self]
        rw [← sq, Real.sq_sqrt (by positivity)]
        have hcast : ((k - c₂.1 + 2 : ℕ) : ℝ) = ((k - c₂.1 + 1 : ℕ) : ℝ) + 1 := by
          norm_cast
        have hk2_cast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by norm_cast
        have hc_eq : ((k - c₂.1 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hk2_cast, mul_add]
        field_simp [hc_eq]
        rw [hcast]; ring
      · have hlt : c₁.1 < c₂.1 := lt_of_le_of_ne hle heq
        dsimp only [term]
        simp only [c1k, hlt, hlt.ne, ↓reduceIte]
        have ha : (0 : ℝ) ≤ ((k - c₁.1 + 1 : ℕ) : ℝ) := by positivity
        have hb : (0 : ℝ) ≤ ((k - c₁.1 + 2 : ℕ) : ℝ) := by positivity
        have hsq_term :
            Real.sqrt (((k - c₁.1 + 1 : ℕ) : ℝ) / ((k - c₁.1 + 2 : ℕ) : ℝ)) *
              (-1 / Real.sqrt (((k - c₁.1 + 1 : ℕ) : ℝ) * ((k - c₁.1 + 2 : ℕ) : ℝ))) =
            -1 / ((k - c₁.1 + 2 : ℕ) : ℝ) := by
          rw [Real.sqrt_div ha, Real.sqrt_mul ha]
          have hs1 : Real.sqrt ((k - c₁.1 + 1 : ℕ) : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          have hs2 : Real.sqrt ((k - c₁.1 + 2 : ℕ) : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          calc (Real.sqrt ((k - c₁.1 + 1 : ℕ) : ℝ) / Real.sqrt ((k - c₁.1 + 2 : ℕ) : ℝ)) *
                (-1 / (Real.sqrt ((k - c₁.1 + 1 : ℕ) : ℝ) * Real.sqrt ((k - c₁.1 + 2 : ℕ) : ℝ)))
              = -1 / (Real.sqrt ((k - c₁.1 + 2 : ℕ) : ℝ) ^ 2) := by
                field_simp [hs1, hs2]
            _ = -1 / ((k - c₁.1 + 2 : ℕ) : ℝ) := by rw [Real.sq_sqrt hb]
        rw [hsq_term]
        have hk2_cast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by norm_cast
        have hge_rhs : geSharpMat n n k c₁ c₂ = -1 := by
          by_cases hc₂ : c₂.1 < k
          · simp [geSharpMat_apply, hc₁, hc₂, hlt.ne]
          · simp [geSharpMat_apply, hc₁, hc₂, not_le.mpr hc₁]
        rw [hk2_cast, hge_rhs]
        field_simp [hden2]
        ring
    · push Not at hc₁
      have hc₂ : k ≤ c₂.1 := hc₁.trans hle
      have hlast : qrSharpMat n k (Fin.last k) c₁ * qrSharpMat n k (Fin.last k) c₂ =
          ((k : ℝ) + 2) / 2 := by
        simp only [qrSharpMat, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte,
          hc₁, hc₂]
        calc (Real.sqrt ((k : ℝ) + 2) * (1 / Real.sqrt 2)) *
              (Real.sqrt ((k : ℝ) + 2) * (1 / Real.sqrt 2))
            = Real.sqrt ((k : ℝ) + 2) ^ 2 * (1 / Real.sqrt 2 ^ 2) := by ring
          _ = ((k : ℝ) + 2) / 2 := by rw [hsq_k2, Real.sq_sqrt zero_le_two]; ring
      have hsum_full : (∑ r : Fin k,
          ((if r.1 = c₁.1 then Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) / ((k - r.1 + 2 : ℕ) : ℝ))
            else if r.1 < c₁.1 then
              -1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))
            else 0) *
           (if r.1 = c₂.1 then Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) / ((k - r.1 + 2 : ℕ) : ℝ))
            else if r.1 < c₂.1 then
              -1 / Real.sqrt (((k - r.1 + 1 : ℕ) : ℝ) * ((k - r.1 + 2 : ℕ) : ℝ))
            else 0))) =
          1 / (2 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
        have hcongr := Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ ↦
          hterm_lt r (lt_of_lt_of_le r.2 hc₁)
        rw [hcongr, Fin.sum_univ_eq_sum_range (fun r ↦
          (1 : ℝ) / (((k - r + 1 : ℕ) : ℝ) * ((k - r + 2 : ℕ) : ℝ)))]
        simpa using qr_telescope_sum k k le_rfl
      rw [hlast, hsum_full]
      have hge_rhs : geSharpMat n n k c₁ c₂ = (k : ℝ) + 1 := by
        simp [geSharpMat_apply, not_lt.mpr hc₁, hc₁, hc₂]
      have hk2_cast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by norm_cast
      rw [hk2_cast, hge_rhs]
      have hdenk : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hdenk]
      ring
  ext c₁ c₂
  rcases le_total c₁.1 c₂.1 with hle | hle
  · exact hcol_le c₁ c₂ hle
  · have hsym_L : ((qrSharpMat n k)ᵀ * qrSharpMat n k) c₁ c₂ =
        ((qrSharpMat n k)ᵀ * qrSharpMat n k) c₂ c₁ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hsym_R : geSharpMat n n k c₁ c₂ = geSharpMat n n k c₂ c₁ := by
      simp only [geSharpMat_apply]
      by_cases h1 : c₁.1 < k <;> by_cases h2 : c₂.1 < k
      · simp [h1, h2, eq_comm]
      · simp [h1, h2, not_lt.mp h2, not_le.mpr h1]
      · simp [h1, h2, not_lt.mp h1, not_le.mpr h2]
      · simp [h1, h2, not_lt.mp h1, not_lt.mp h2]
    rw [hsym_L, hsym_R]
    exact hcol_le c₂ c₁ hle

/-- **Sharpness witness for local maximum volume QR (`§4.1`)**: for `k ≥ 2` and `k + 1 ≤ n`,
`qrSharpMat n k` admits a `PartialQR` with `colPerm = 1` selecting a local maximum volume
column submatrix `A[:, 0..k)`, yet `σ_0(A - A_k) ≥ √((k + 2)(n - k) / 4) * σ_k(A)`. -/
theorem qr_sharpness_witness {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    let A := qrSharpMat n k
    let hn' : k ≤ n := by omega
    let u0 : SubmatrixNode (k + 1) n (k + 1) k :=
      nodeOfEmb (Function.Embedding.refl (Fin (k + 1))) (headEmb hn')
    ∃ F : PartialQR A k,
      F.colPerm = 1 ∧
      IsLocalMaxVolSubmatrix A u0 ∧
      Real.sqrt (((k : ℝ) + 2) * ((n - k : ℕ) : ℝ) / 4) * Matrix.matrixSingularValue A k ≤
        Matrix.matrixSingularValue (A - F.approx) 0 := by
  intro A hn' u0
  have hgram : Aᵀ * A = geSharpMat n n k := qrSharpMat_transpose_mul_self hk hn
  obtain ⟨F_LU, hF_LU1, hF_LU2, hmax_gram, hschur_eq⟩ := geSharpMat_leading_factor hn' hn'
  have hF_LU_perm : F_LU.permuted = geSharpMat n n k := by
    rw [PartialLU.permuted_def, hF_LU1, hF_LU2, Matrix.permMatrix_one, Matrix.one_mul,
      Matrix.mul_one]
  have hB_gram : (A.submatrix id (headEmb hn'))ᵀ * (A.submatrix id (headEmb hn')) = F_LU.A11 := by
    ext i j
    have hij := congrFun (congrFun hgram (headEmb hn' i)) (headEmb hn' j)
    rw [PartialLU.A11_def, hF_LU_perm, Matrix.submatrix_apply, ← hij, Matrix.mul_apply,
      Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  have hB_rank : (A.submatrix id (headEmb hn')).rank = k := by
    have hA11_rank : F_LU.A11.rank = k := by
      have hpos : 0 < Matrix.matrixVolume F_LU.A11 := by
        rw [Matrix.matrixVolume_eq_abs_det]
        exact abs_pos.mpr F_LU.hA11_det.ne_zero
      rwa [Matrix.matrixVolume_pos_iff_rank, min_self] at hpos
    have h1 : k ≤ (A.submatrix id (headEmb hn')).rank := calc
      k = F_LU.A11.rank := hA11_rank.symm
      _ = ((A.submatrix id (headEmb hn'))ᵀ * (A.submatrix id (headEmb hn'))).rank := by
          rw [hB_gram]
      _ ≤ (A.submatrix id (headEmb hn')).rank := Matrix.rank_mul_le_right _ _
    have h2 : (A.submatrix id (headEmb hn')).rank ≤ k := by
      simpa using (A.submatrix id (headEmb hn')).rank_le_card_width
    omega
  have hk_min : k ≤ min (k + 1) n := le_min (Nat.le_succ k) hn'
  have hrank_one : ((A * (1 : Equiv.Perm (Fin n)).permMatrix ℝ).submatrix id
      (headEmb (hk_min.trans (min_le_right (k + 1) n)))).rank = k := by
    simpa [Matrix.permMatrix_one] using hB_rank
  obtain ⟨F, hF_col⟩ := exists_partialQR_of_rank_cols A hk_min 1 hrank_one
  have hmaxvol : IsLocalMaxVolSubmatrix A u0 := by
    have hu_row : u0.1.1 = Finset.univ := by ext x; simp [u0, nodeOfEmb_fst_val]
    have hpos : 0 < Matrix.matrixVolume (submatrixOf A u0) := by
      rw [matrixVolume_submatrixOf_nodeOfEmb, Matrix.matrixVolume_pos_iff_rank,
        Function.Embedding.coe_refl, hB_rank, min_eq_right (Nat.le_succ k)]
    rw [isLocalMaxVolSubmatrix_iff]
    refine ⟨hpos, fun v _ hvc ↦ ?_⟩
    let v_gram : SubmatrixNode n n k k := (v.2, v.2)
    let u_gram : SubmatrixNode n n k k := nodeOfEmb (headEmb hn') (headEmb hn')
    have hv_gram : submatrixOf (geSharpMat n n k) v_gram =
        (submatrixOf A v)ᵀ * submatrixOf A v := by
      rw [← hgram]
      have hvr : v.1.1 = Finset.univ := Finset.eq_univ_of_card v.1.1 (by simpa using v.1.2)
      rw [submatrixOf_univ_rows A v hvr]
      ext a b
      simp only [submatrixOf_def, v_gram, Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.transpose_apply, id_eq]
    have hu_gram : submatrixOf (geSharpMat n n k) u_gram =
        (submatrixOf A u0)ᵀ * submatrixOf A u0 := by
      rw [← hgram, submatrixOf_univ_rows A u0 hu_row]
      ext a b
      simp only [submatrixOf_def, u_gram, Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.transpose_apply, id_eq]
      rfl
    have hle_gram := hmax_gram.2 v_gram (by simpa [u_gram, u0, nodeOfEmb_snd_val] using hvc)
      (by simpa [u_gram, u0, nodeOfEmb_snd_val] using hvc)
    rw [hv_gram, hu_gram, Matrix.matrixVolume_transpose_mul_self (Nat.le_succ k),
      Matrix.matrixVolume_transpose_mul_self (Nat.le_succ k), one_mul] at hle_gram
    exact (sq_le_sq₀ (Matrix.matrixVolume_nonneg _) (Matrix.matrixVolume_nonneg _)).mp hle_gram
  obtain ⟨_, _, hChol, _, hres_sv, _⟩ := F.partialCholesky_eq
  let R := packBlocks F.hk_min F.hk_n F.R11 F.R12 0 F.R22
  have hRR : Rᵀ * R = geSharpMat n n k := by
    have h1 := hChol
    rw [hF_col, Matrix.permMatrix_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      hgram] at h1
    exact h1.symm
  have hRR_blocks : Rᵀ * R =
      packBlocks F.hk_n F.hk_n (F.R11ᵀ * F.R11) (F.R11ᵀ * F.R12) (F.R12ᵀ * F.R11)
        (F.R12ᵀ * F.R12 + F.R22ᵀ * F.R22) := by
    dsimp only [R]
    rw [packBlocks_transpose, packBlocks_mul_packBlocks]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have h11_eq : F.R11ᵀ * F.R11 = F_LU.A11 := by
    have h1 := congrArg (·.submatrix (headEmb F.hk_n) (headEmb F.hk_n)) hRR
    rw [hRR_blocks, packBlocks_submatrix_head_head] at h1
    simpa [PartialLU.A11_def, hF_LU_perm] using h1
  have h12_eq : F.R11ᵀ * F.R12 = F_LU.A12 := by
    have h1 := congrArg (·.submatrix (headEmb F.hk_n) (tailEmb F.hk_n)) hRR
    rw [hRR_blocks, packBlocks_submatrix_head_tail] at h1
    simpa [PartialLU.A12_def, hF_LU_perm] using h1
  have h21_eq : F.R12ᵀ * F.R11 = F_LU.A21 := by
    have h1 := congrArg (·.submatrix (tailEmb F.hk_n) (headEmb F.hk_n)) hRR
    rw [hRR_blocks, packBlocks_submatrix_tail_head] at h1
    simpa [PartialLU.A21_def, hF_LU_perm] using h1
  have h22_eq : F.R12ᵀ * F.R12 + F.R22ᵀ * F.R22 = F_LU.A22 := by
    have h1 := congrArg (·.submatrix (tailEmb F.hk_n) (tailEmb F.hk_n)) hRR
    rw [hRR_blocks, packBlocks_submatrix_tail_tail] at h1
    simpa [PartialLU.A22_def, hF_LU_perm] using h1
  have hR22_gram : F.R22ᵀ * F.R22 = F_LU.schur := by
    have hR11T : IsUnit F.R11ᵀ.det := by simpa only [Matrix.det_transpose] using F.hR11_det
    have hsch : F_LU.A21 * F_LU.A11⁻¹ * F_LU.A12 = F.R12ᵀ * F.R12 := by
      rw [← h21_eq, ← h11_eq, ← h12_eq, Matrix.mul_inv_rev]
      calc (F.R12ᵀ * F.R11) * (F.R11⁻¹ * (F.R11ᵀ)⁻¹) * (F.R11ᵀ * F.R12)
          = F.R12ᵀ * (F.R11 * F.R11⁻¹) * ((F.R11ᵀ)⁻¹ * F.R11ᵀ) * F.R12 := by
            simp only [Matrix.mul_assoc]
        _ = F.R12ᵀ * F.R12 := by
            rw [Matrix.mul_nonsing_inv F.R11 F.hR11_det, Matrix.nonsing_inv_mul F.R11ᵀ hR11T,
              Matrix.mul_one, Matrix.mul_one]
    rw [PartialLU.schur_def, hsch, ← h22_eq]
    abel
  have hres_sq : Matrix.matrixSingularValue (A - F.approx) 0 ^ 2 =
      ((k : ℝ) + 2) / 2 * ((n - k : ℕ) : ℝ) := by
    rw [hres_sv 0, ← Matrix.matrixSingularValue_transpose_mul_self F.R22 0, hR22_gram,
      ← l2OpNorm_eq_matrixSingularValue_zero]
    have hn_pos : 0 < n - k := by omega
    have hSeq : F_LU.schur =
        Matrix.of fun (_ : Fin (n - k)) (_ : Fin (n - k)) ↦ ((k : ℝ) + 2) / 2 := by
      ext j t; exact hschur_eq j t
    rw [hSeq, geSharp_schur_l2OpNorm hn_pos hn_pos (((k : ℝ) + 2) / 2) (by positivity)]
    have hsq : Real.sqrt (((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) = ((n - k : ℕ) : ℝ) := by
      rw [← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [hsq]
  have hσk_sq : Matrix.matrixSingularValue A k ^ 2 ≤ 2 := by
    rw [← Matrix.matrixSingularValue_transpose_mul_self A k, hgram]
    exact geSharpMat_sv_k_le hk hn' hn'
  have hfinal_sq : (Real.sqrt (((k : ℝ) + 2) * ((n - k : ℕ) : ℝ) / 4) *
      Matrix.matrixSingularValue A k) ^ 2 ≤
      Matrix.matrixSingularValue (A - F.approx) 0 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hres_sq]
    calc ((k : ℝ) + 2) * ((n - k : ℕ) : ℝ) / 4 * Matrix.matrixSingularValue A k ^ 2
        ≤ ((k : ℝ) + 2) * ((n - k : ℕ) : ℝ) / 4 * 2 :=
          mul_le_mul_of_nonneg_left hσk_sq (by positivity)
      _ = ((k : ℝ) + 2) / 2 * ((n - k : ℕ) : ℝ) := by ring
  refine ⟨F, hF_col, hmaxvol, ?_⟩
  have h_nn : 0 ≤ Real.sqrt (((k : ℝ) + 2) * ((n - k : ℕ) : ℝ) / 4) *
      Matrix.matrixSingularValue A k :=
    mul_nonneg (Real.sqrt_nonneg _) (Matrix.matrixSingularValue_nonneg _ _)
  exact (sq_le_sq₀ h_nn (Matrix.matrixSingularValue_nonneg _ _)).mp hfinal_sq

end Papers.arxiv_2405_04330
