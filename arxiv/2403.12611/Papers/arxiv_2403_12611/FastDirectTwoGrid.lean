module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v2), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12611.FastDirectSubgrids

/-!
# Remark 3.7(1): Every-Second-Row/Column $4 \times 4$ Block Decoupling

Formalization of Remark 3.7 item 1 for the every-second-row/every-second-column subsampling
pattern $2\Lambda_{N/2}$ (`twoGridSubgrid N` when $4 \mid N$):

1. **Coset indexing and equivalence**: `alg4TwoGridCoset`, no-wrap coordinate characterization
   `coe_alg4TwoGridCoset`, and the bijection `alg4TwoGridEquiv`.
2. **Block decoupling and solver**: `conjTranspose_centeredDFT2D_mul_twoGrid_mul_centeredDFT2D`,
   `senseNormalMatrix_twoGrid_apply`, the $N_c \times 4$ coset sensitivity matrix
   `alg4TwoGridMatrixG`, the $4 \times 4$ diagonal block matrix `alg4TwoGridBlockMatrix`
   (with $\beta = 0$ Gram factorization `alg4TwoGridBlockMatrix_zero_eq_conjTranspose_mul`),
   `alg4TwoGridBlockRHS`, `alg4TwoGridSolve`, and unique solvability
   `alg4TwoGridSolve_solves_riesig`.

## Main declarations

- `Papers.«arxiv-2403.12611».alg4TwoGridCoset`,
  `Papers.«arxiv-2403.12611».coe_alg4TwoGridCoset`,
  `Papers.«arxiv-2403.12611».alg4TwoGridEquiv`.
- `Papers.«arxiv-2403.12611».conjTranspose_centeredDFT2D_mul_twoGrid_mul_centeredDFT2D`,
  `Papers.«arxiv-2403.12611».senseNormalMatrix_twoGrid_apply`.
- `Papers.«arxiv-2403.12611».alg4TwoGridMatrixG`,
  `Papers.«arxiv-2403.12611».alg4TwoGridBlockMatrix`,
  `Papers.«arxiv-2403.12611».alg4TwoGridBlockMatrix_zero_eq_conjTranspose_mul`,
  `Papers.«arxiv-2403.12611».alg4TwoGridBlockRHS`,
  `Papers.«arxiv-2403.12611».alg4TwoGridSolve`,
  `Papers.«arxiv-2403.12611».alg4TwoGridSolve_solves_riesig`,
  `Papers.«arxiv-2403.12611».exists_twoGrid_union_acs_not_blockDiagonal`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 3.3.2 (`\label{sec:incompletefast}`): Remark 3.7 item 1.
- `Parallel-MRItrig_new.tex` Section 4.3 (`\label{sec:ana3}`): $4 \times 4$ coset decoupling
  for $2\Lambda_{N/2}$ and coset matrices $\mathbf{G}_n$.
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2403_12611

/-! ### 1. Remark 3.7(1): Every-Second-Row/Column $4 \times 4$ Block Decoupling -/

section RemarkTwoGrid

/-- Coset pixel index for Remark 3.7(1) (`twoGridSubgrid N` when $4 \mid N$): maps
`n = (k₀, l₀) ∈ Grid2D (N / 2)` and `t : Fin 4` to
$(k_0 - N/4, \ell_0 - N/4), (k_0 - N/4, \ell_0 + N/4), (k_0 + N/4, \ell_0 - N/4),
(k_0 + N/4, \ell_0 + N/4)$. -/
def alg4TwoGridCoset (N : ℕ) [NeZero N] (n : Grid2D (N / 2)) (t : Fin 4) : Grid2D N :=
  (toGrid1D N ((n.1 : ℤ) + (2 * ((t.1 / 2 : ℕ) : ℤ) - 1) * (N / 4 : ℤ)),
   toGrid1D N ((n.2 : ℤ) + (2 * ((t.1 % 2 : ℕ) : ℤ) - 1) * (N / 4 : ℤ)))

lemma alg4TwoGridCoset_def (N : ℕ) [NeZero N] (n : Grid2D (N / 2)) (t : Fin 4) :
    alg4TwoGridCoset N n t =
      (toGrid1D N ((n.1 : ℤ) + (2 * ((t.1 / 2 : ℕ) : ℤ) - 1) * (N / 4 : ℤ)),
       toGrid1D N ((n.2 : ℤ) + (2 * ((t.1 % 2 : ℕ) : ℤ) - 1) * (N / 4 : ℤ))) := by rfl

/-- When $4 \mid N$, `alg4TwoGridCoset` exhibits no modular wrap modulo $N$. -/
theorem coe_alg4TwoGridCoset {N : ℕ} [NeZero N] (hN4 : 4 ∣ N) (n : Grid2D (N / 2))
    (t : Fin 4) :
    ((alg4TwoGridCoset N n t).1 : ℤ) =
        (n.1 : ℤ) + (2 * ((t.1 / 2 : ℕ) : ℤ) - 1) * (N / 4 : ℤ) ∧
      ((alg4TwoGridCoset N n t).2 : ℤ) =
        (n.2 : ℤ) + (2 * ((t.1 % 2 : ℕ) : ℤ) - 1) * (N / 4 : ℤ) := by
  rcases hN4 with ⟨q, rfl⟩
  have hn1 := mem_centeredGrid1D.mp n.1.2
  have hn2 := mem_centeredGrid1D.mp n.2.2
  have h4 : ((4 * q : ℕ) / 4 : ℤ) = (q : ℤ) := by omega
  have ht : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
  have h1 : (n.1 : ℤ) + (2 * ((t.1 / 2 : ℕ) : ℤ) - 1) * ((4 * q : ℕ) / 4 : ℤ) ∈
      centeredGrid1D (4 * q) := by
    rw [mem_centeredGrid1D, h4]
    rcases ht with h | h | h | h <;> simp [h] <;> omega
  have h2 : (n.2 : ℤ) + (2 * ((t.1 % 2 : ℕ) : ℤ) - 1) * ((4 * q : ℕ) / 4 : ℤ) ∈
      centeredGrid1D (4 * q) := by
    rw [mem_centeredGrid1D, h4]
    rcases ht with h | h | h | h <;> simp [h] <;> omega
  rw [alg4TwoGridCoset_def, coe_toGrid1D, coe_toGrid1D]
  exact ⟨modCenteredInt_eq_of_mem h1, modCenteredInt_eq_of_mem h2⟩

/-- Coset-decoupling equivalence `Grid2D (N / 2) × Fin 4 ≃ Grid2D N` for `4 ∣ N`. -/
def alg4TwoGridEquiv (N : ℕ) [NeZero N] (hN4 : 4 ∣ N) :
    Grid2D (N / 2) × Fin 4 ≃ Grid2D N where
  toFun q := alg4TwoGridCoset N q.1 q.2
  invFun p :=
    let q := (N : ℤ) / 4
    let u₁ := (p.1 : ℤ) + 2 * q
    let u₂ := (p.2 : ℤ) + 2 * q
    let a := (u₁ / (2 * q)).toNat
    let b := (u₂ / (2 * q)).toNat
    have hab : 2 * a + b < 4 := by
      rcases hN4 with ⟨q₀, hq₀⟩
      have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
      have hp1 := mem_centeredGrid1D.mp p.1.2
      have hp2 := mem_centeredGrid1D.mp p.2.2
      have ha_lt : u₁ / (2 * q) < 2 := Int.ediv_lt_of_lt_mul (by omega) (by omega)
      have hb_lt : u₂ / (2 * q) < 2 := Int.ediv_lt_of_lt_mul (by omega) (by omega)
      have ha0 : 0 ≤ u₁ / (2 * q) := Int.ediv_nonneg (by omega) (by omega)
      have hb0 : 0 ≤ u₂ / (2 * q) := Int.ediv_nonneg (by omega) (by omega)
      dsimp only [a, b]; omega
    have hk₀ : u₁ % (2 * q) - q ∈ centeredGrid1D (N / 2) := by
      rcases hN4 with ⟨q₀, hq₀⟩
      have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
      have h2q_pos : 0 < 2 * q := by omega
      have h0 : 0 ≤ u₁ % (2 * q) := Int.emod_nonneg _ h2q_pos.ne'
      have h1 : u₁ % (2 * q) < 2 * q := Int.emod_lt_of_pos _ h2q_pos
      rw [mem_centeredGrid1D]; omega
    have hl₀ : u₂ % (2 * q) - q ∈ centeredGrid1D (N / 2) := by
      rcases hN4 with ⟨q₀, hq₀⟩
      have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
      have h2q_pos : 0 < 2 * q := by omega
      have h0 : 0 ≤ u₂ % (2 * q) := Int.emod_nonneg _ h2q_pos.ne'
      have h1 : u₂ % (2 * q) < 2 * q := Int.emod_lt_of_pos _ h2q_pos
      rw [mem_centeredGrid1D]; omega
    ((⟨u₁ % (2 * q) - q, hk₀⟩, ⟨u₂ % (2 * q) - q, hl₀⟩), ⟨2 * a + b, hab⟩)
  left_inv q := by
    rcases q with ⟨⟨k₀, l₀⟩, t⟩
    have hcoe := coe_alg4TwoGridCoset hN4 (k₀, l₀) t
    rcases hN4 with ⟨q₀, hq₀⟩
    have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
    have hk₀ := mem_centeredGrid1D.mp k₀.2
    have hl₀ := mem_centeredGrid1D.mp l₀.2
    have h2q_pos : 0 < 2 * ((N : ℤ) / 4) := by omega
    have hu1 : ((alg4TwoGridCoset N (k₀, l₀) t).1 : ℤ) + 2 * ((N : ℤ) / 4) =
        ((k₀ : ℤ) + (N : ℤ) / 4) + ((t.1 / 2 : ℕ) : ℤ) * (2 * ((N : ℤ) / 4)) := by
      rw [hcoe.1]; dsimp only; ring
    have hu2 : ((alg4TwoGridCoset N (k₀, l₀) t).2 : ℤ) + 2 * ((N : ℤ) / 4) =
        ((l₀ : ℤ) + (N : ℤ) / 4) + ((t.1 % 2 : ℕ) : ℤ) * (2 * ((N : ℤ) / 4)) := by
      rw [hcoe.2]; dsimp only; ring
    have hk0 : 0 ≤ (k₀ : ℤ) + (N : ℤ) / 4 := by omega
    have hk1 : (k₀ : ℤ) + (N : ℤ) / 4 < 2 * ((N : ℤ) / 4) := by omega
    have hl0 : 0 ≤ (l₀ : ℤ) + (N : ℤ) / 4 := by omega
    have hl1 : (l₀ : ℤ) + (N : ℤ) / 4 < 2 * ((N : ℤ) / 4) := by omega
    have hdiv1 : (((alg4TwoGridCoset N (k₀, l₀) t).1 : ℤ) + 2 * ((N : ℤ) / 4)) /
        (2 * ((N : ℤ) / 4)) = ((t.1 / 2 : ℕ) : ℤ) := by
      rw [hu1, Int.add_mul_ediv_right _ _ h2q_pos.ne', Int.ediv_eq_zero_of_lt hk0 hk1, zero_add]
    have hdiv2 : (((alg4TwoGridCoset N (k₀, l₀) t).2 : ℤ) + 2 * ((N : ℤ) / 4)) /
        (2 * ((N : ℤ) / 4)) = ((t.1 % 2 : ℕ) : ℤ) := by
      rw [hu2, Int.add_mul_ediv_right _ _ h2q_pos.ne', Int.ediv_eq_zero_of_lt hl0 hl1, zero_add]
    have hmod1 : (((alg4TwoGridCoset N (k₀, l₀) t).1 : ℤ) + 2 * ((N : ℤ) / 4)) %
        (2 * ((N : ℤ) / 4)) = (k₀ : ℤ) + (N : ℤ) / 4 := by
      rw [hu1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hk0 hk1]
    have hmod2 : (((alg4TwoGridCoset N (k₀, l₀) t).2 : ℤ) + 2 * ((N : ℤ) / 4)) %
        (2 * ((N : ℤ) / 4)) = (l₀ : ℤ) + (N : ℤ) / 4 := by
      rw [hu2, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hl0 hl1]
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext; dsimp only; rw [hmod1]; ring
      · apply Subtype.ext; dsimp only; rw [hmod2]; ring
    · apply Fin.ext; dsimp only; rw [hdiv1, hdiv2, Int.toNat_natCast, Int.toNat_natCast]; omega
  right_inv p := by
    rcases hN4 with ⟨q₀, hq₀⟩
    have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
    have hq : (N : ℤ) / 4 = (q₀ : ℤ) := by omega
    have hp1 := mem_centeredGrid1D.mp p.1.2
    have hp2 := mem_centeredGrid1D.mp p.2.2
    have h2q_pos : 0 < 2 * ((N : ℤ) / 4) := by omega
    have ha0 : 0 ≤ ((p.1 : ℤ) + 2 * ((N : ℤ) / 4)) / (2 * ((N : ℤ) / 4)) :=
      Int.ediv_nonneg (by omega) h2q_pos.le
    have hb0 : 0 ≤ ((p.2 : ℤ) + 2 * ((N : ℤ) / 4)) / (2 * ((N : ℤ) / 4)) :=
      Int.ediv_nonneg (by omega) h2q_pos.le
    have ha_lt : ((p.1 : ℤ) + 2 * ((N : ℤ) / 4)) / (2 * ((N : ℤ) / 4)) < 2 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    have hb_lt : ((p.2 : ℤ) + 2 * ((N : ℤ) / 4)) / (2 * ((N : ℤ) / 4)) < 2 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    have hrem1 := Int.emod_add_mul_ediv ((p.1 : ℤ) + 2 * ((N : ℤ) / 4)) (2 * ((N : ℤ) / 4))
    have hrem2 := Int.emod_add_mul_ediv ((p.2 : ℤ) + 2 * ((N : ℤ) / 4)) (2 * ((N : ℤ) / 4))
    apply Prod.ext <;> apply Subtype.ext
    · rw [(coe_alg4TwoGridCoset ⟨q₀, hq₀⟩ _ _).1]; dsimp only
      have hdiv : (2 * (((p.1 : ℤ) + 2 * ((N : ℤ) / 4)) / (2 * ((N : ℤ) / 4))).toNat +
          (((p.2 : ℤ) + 2 * ((N : ℤ) / 4)) / (2 * ((N : ℤ) / 4))).toNat) / 2 =
          (((p.1 : ℤ) + 2 * ((N : ℤ) / 4)) / (2 * ((N : ℤ) / 4))).toNat := by omega
      rw [hdiv, Int.toNat_of_nonneg ha0, hq]
      rw [hq] at hrem1
      linear_combination hrem1
    · rw [(coe_alg4TwoGridCoset ⟨q₀, hq₀⟩ _ _).2]; dsimp only
      have hmod : (2 * (((p.1 : ℤ) + 2 * ((N : ℤ) / 4)) / (2 * ((N : ℤ) / 4))).toNat +
          (((p.2 : ℤ) + 2 * ((N : ℤ) / 4)) / (2 * ((N : ℤ) / 4))).toNat) % 2 =
          (((p.2 : ℤ) + 2 * ((N : ℤ) / 4)) / (2 * ((N : ℤ) / 4))).toNat := by omega
      rw [hmod, Int.toNat_of_nonneg hb0, hq]
      rw [hq] at hrem2
      linear_combination hrem2

lemma alg4TwoGridEquiv_apply (N : ℕ) [NeZero N] (hN4 : 4 ∣ N) (q : Grid2D (N / 2) × Fin 4) :
    alg4TwoGridEquiv N hN4 q = alg4TwoGridCoset N q.1 q.2 := by rfl

private lemma dvd_sub_alg4TwoGridCoset_iff {N : ℕ} [NeZero N] (hN4 : 4 ∣ N)
    (n n' : Grid2D (N / 2)) (t t' : Fin 4) :
    (((N / 2 : ℕ) : ℤ) ∣ (((alg4TwoGridCoset N n' t').1 : ℤ) - ((alg4TwoGridCoset N n t).1 : ℤ)) ∧
      ((N / 2 : ℕ) : ℤ) ∣
        (((alg4TwoGridCoset N n' t').2 : ℤ) - ((alg4TwoGridCoset N n t).2 : ℤ))) ↔
      n' = n := by
  have hcoe := coe_alg4TwoGridCoset hN4 n t
  have hcoe' := coe_alg4TwoGridCoset hN4 n' t'
  rcases hN4 with ⟨q₀, hq₀⟩
  have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
  have hn1 := mem_centeredGrid1D.mp n.1.2
  have hn2 := mem_centeredGrid1D.mp n.2.2
  have hn1' := mem_centeredGrid1D.mp n'.1.2
  have hn2' := mem_centeredGrid1D.mp n'.2.2
  have hN2 : ((N / 2 : ℕ) : ℤ) = 2 * (q₀ : ℤ) := by omega
  have hN4z : (N : ℤ) / 4 = (q₀ : ℤ) := by omega
  rw [hcoe.1, hcoe.2, hcoe'.1, hcoe'.2, hN2, hN4z]
  constructor
  · rintro ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
    have hd1 : 2 * (q₀ : ℤ) ∣ (n'.1 : ℤ) - (n.1 : ℤ) :=
      ⟨m₁ - (((t'.1 / 2 : ℕ) : ℤ) - ((t.1 / 2 : ℕ) : ℤ)), by linarith⟩
    have hd2 : 2 * (q₀ : ℤ) ∣ (n'.2 : ℤ) - (n.2 : ℤ) :=
      ⟨m₂ - (((t'.1 % 2 : ℕ) : ℤ) - ((t.1 % 2 : ℕ) : ℤ)), by linarith⟩
    have h1 := eq_of_dvd_of_abs_lt (by omega) hd1 (by omega) (by omega)
    have h2 := eq_of_dvd_of_abs_lt (by omega) hd2 (by omega) (by omega)
    exact Prod.ext (Subtype.ext (by omega)) (Subtype.ext (by omega))
  · rintro rfl
    refine ⟨⟨((t'.1 / 2 : ℕ) : ℤ) - ((t.1 / 2 : ℕ) : ℤ), ?_⟩,
      ⟨((t'.1 % 2 : ℕ) : ℤ) - ((t.1 % 2 : ℕ) : ℤ), ?_⟩⟩ <;> ring

/-- Entrywise formula for `(centeredDFT2D N)ᴴ * samplingProj (twoGridSubgrid N) * centeredDFT2D N`
when $4 \mid N$. -/
theorem conjTranspose_centeredDFT2D_mul_twoGrid_mul_centeredDFT2D {N : ℕ} (hN4 : 4 ∣ N)
    (hN : 0 < N) (p q : Grid2D N) :
    ((centeredDFT2D N)ᴴ * samplingProj (twoGridSubgrid N) * centeredDFT2D N) p q =
      if ((N / 2 : ℕ) : ℤ) ∣ ((q.1 : ℤ) - (p.1 : ℤ)) ∧
          ((N / 2 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ)) then (N : ℂ) ^ 2 / 4 else 0 := by
  rw [centeredDFT2D_eq_kronecker, samplingProj_twoGrid_eq_kronecker,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.kroneckerMap_apply,
    conjTranspose_centeredDFT1D_mul_colTwoProj1D_mul_centeredDFT1D hN4 hN,
    conjTranspose_centeredDFT1D_mul_colTwoProj1D_mul_centeredDFT1D hN4 hN]
  have hsq : (N : ℂ) / 2 * ((N : ℂ) / 2) = (N : ℂ) ^ 2 / 4 := by ring
  by_cases h1 : ((N / 2 : ℕ) : ℤ) ∣ ((q.1 : ℤ) - (p.1 : ℤ)) <;>
    by_cases h2 : ((N / 2 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ))
  · simp only [h1, h2, and_self, ↓reduceIte, hsq]
  · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
  · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]
  · simp only [h1, h2, and_self, ↓reduceIte, zero_mul]

/-- Entrywise formula for `senseNormalMatrix (twoGridSubgrid N) sTil` when $4 \mid N$. -/
theorem senseNormalMatrix_twoGrid_apply {N Nc : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N)
    (sTil : Fin Nc → Grid2D N → ℂ) (p q : Grid2D N) :
    senseNormalMatrix (twoGridSubgrid N) sTil p q =
      if ((N / 2 : ℕ) : ℤ) ∣ ((q.1 : ℤ) - (p.1 : ℤ)) ∧
          ((N / 2 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ)) then
        ((N : ℂ) ^ 2 / 4) * ∑ j : Fin Nc, star (sTil j p) * sTil j q
      else 0 := by
  rw [senseNormalMatrix_apply_eq, conjTranspose_centeredDFT2D_mul_twoGrid_mul_centeredDFT2D hN4 hN]
  by_cases hcond : ((N / 2 : ℕ) : ℤ) ∣ ((q.1 : ℤ) - (p.1 : ℤ)) ∧
      ((N / 2 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ))
  · simp only [hcond, and_self, ↓reduceIte]
  · simp only [hcond, ↓reduceIte, zero_mul]

/-- $N_c \times 4$ coset sensitivity matrix $\mathbf{G}_n$ at $n \in \Lambda_{N/2}$ in Remark 3.7(1)
and Corollary 4.1. -/
noncomputable def alg4TwoGridMatrixG (N : ℕ) [NeZero N] {Nc : ℕ}
    (sTil : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) : Matrix (Fin Nc) (Fin 4) ℂ :=
  Matrix.of fun j t ↦ sTil j (alg4TwoGridCoset N n t)

lemma alg4TwoGridMatrixG_def (N : ℕ) [NeZero N] {Nc : ℕ}
    (sTil : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) :
    alg4TwoGridMatrixG N sTil n = Matrix.of fun j t ↦ sTil j (alg4TwoGridCoset N n t) := by rfl

@[simp, grind =] lemma alg4TwoGridMatrixG_apply (N : ℕ) [NeZero N] {Nc : ℕ}
    (sTil : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) (j : Fin Nc) (t : Fin 4) :
    alg4TwoGridMatrixG N sTil n j t = sTil j (alg4TwoGridCoset N n t) := by rfl

/-- $4 \times 4$ diagonal block matrix in Remark 3.7(1) for `twoGridSubgrid N`. -/
noncomputable def alg4TwoGridBlockMatrix (N : ℕ) [NeZero N] {Nc : ℕ} (β : ℝ)
    (sTil : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((4 * β / (N : ℝ) ^ 2 : ℝ) : ℂ) • 1 +
    Matrix.of fun a b ↦ ∑ j : Fin Nc,
      star (sTil j (alg4TwoGridCoset N n a)) * sTil j (alg4TwoGridCoset N n b)

lemma alg4TwoGridBlockMatrix_def (N : ℕ) [NeZero N] {Nc : ℕ} (β : ℝ)
    (sTil : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) :
    alg4TwoGridBlockMatrix N β sTil n =
      ((4 * β / (N : ℝ) ^ 2 : ℝ) : ℂ) • 1 +
        Matrix.of fun a b ↦ ∑ j : Fin Nc,
          star (sTil j (alg4TwoGridCoset N n a)) * sTil j (alg4TwoGridCoset N n b) := by rfl

/-- Exact Gram factorization: at $\beta = 0$, `alg4TwoGridBlockMatrix N 0 sTil n` equals
$\mathbf{G}_n^* \mathbf{G}_n$. -/
theorem alg4TwoGridBlockMatrix_zero_eq_conjTranspose_mul (N : ℕ) [NeZero N] {Nc : ℕ}
    (sTil : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) :
    alg4TwoGridBlockMatrix N 0 sTil n =
      (alg4TwoGridMatrixG N sTil n)ᴴ * alg4TwoGridMatrixG N sTil n := by
  ext a b
  rw [alg4TwoGridBlockMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  simp [alg4TwoGridMatrixG_def]

/-- $4$-component right-hand side vector for Remark 3.7(1) (`twoGridSubgrid N`). -/
noncomputable def alg4TwoGridBlockRHS (N : ℕ) [NeZero N] {Nc : ℕ}
    (sTil yP : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) : Fin 4 → ℂ :=
  fun t ↦ 4 * (∑ j : Fin Nc,
    star (sTil j) * (centeredIDFT2D N *ᵥ (samplingProj (twoGridSubgrid N) *ᵥ yP j)))
      (alg4TwoGridCoset N n t)

lemma alg4TwoGridBlockRHS_def (N : ℕ) [NeZero N] {Nc : ℕ}
    (sTil yP : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) :
    alg4TwoGridBlockRHS N sTil yP n = fun t ↦ 4 * (∑ j : Fin Nc,
      star (sTil j) * (centeredIDFT2D N *ᵥ (samplingProj (twoGridSubgrid N) *ᵥ yP j)))
        (alg4TwoGridCoset N n t) := by rfl

/-- Direct fast $4 \times 4$-blockwise solver from Remark 3.7(1) for `twoGridSubgrid N`
($4 \mid N$). -/
noncomputable def alg4TwoGridSolve (N : ℕ) [NeZero N] {Nc : ℕ} (hN4 : 4 ∣ N) (β : ℝ)
    (sTil yP : Fin Nc → Grid2D N → ℂ) : Grid2D N → ℂ :=
  fun p ↦
    let q := (alg4TwoGridEquiv N hN4).symm p
    ((alg4TwoGridBlockMatrix N β sTil q.1)⁻¹ *ᵥ alg4TwoGridBlockRHS N sTil yP q.1) q.2

lemma alg4TwoGridSolve_def (N : ℕ) [NeZero N] {Nc : ℕ} (hN4 : 4 ∣ N) (β : ℝ)
    (sTil yP : Fin Nc → Grid2D N → ℂ) :
    alg4TwoGridSolve N hN4 β sTil yP = fun p ↦
      let q := (alg4TwoGridEquiv N hN4).symm p
      ((alg4TwoGridBlockMatrix N β sTil q.1)⁻¹ *ᵥ alg4TwoGridBlockRHS N sTil yP q.1) q.2 := by
  rfl

private lemma alg4TwoGridBlockMatrix_eq_submatrix_senseRegMatrix {N Nc : ℕ} [NeZero N]
    (hN4 : 4 ∣ N) (β : ℝ) (sTil : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) (a b : Fin 4) :
    ((N : ℂ) ^ 2 / 4) * alg4TwoGridBlockMatrix N β sTil n a b =
      senseRegMatrix β (twoGridSubgrid N) sTil
        (alg4TwoGridCoset N n a) (alg4TwoGridCoset N n b) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [alg4TwoGridBlockMatrix_def, senseRegMatrix_def, Matrix.add_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    senseNormalMatrix_twoGrid_apply hN4 (NeZero.pos N)]
  have hcond : ((N / 2 : ℕ) : ℤ) ∣
      (((alg4TwoGridCoset N n b).1 : ℤ) - ((alg4TwoGridCoset N n a).1 : ℤ)) ∧
      ((N / 2 : ℕ) : ℤ) ∣
        (((alg4TwoGridCoset N n b).2 : ℤ) - ((alg4TwoGridCoset N n a).2 : ℤ)) :=
    (dvd_sub_alg4TwoGridCoset_iff hN4 n n a b).mpr rfl
  have hidx_eq : alg4TwoGridCoset N n a = alg4TwoGridCoset N n b ↔ a = b := by
    constructor
    · intro h
      have h' := congrArg (alg4TwoGridEquiv N hN4).symm h
      rw [← alg4TwoGridEquiv_apply N hN4 (n, a), ← alg4TwoGridEquiv_apply N hN4 (n, b),
        Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
      exact congrArg Prod.snd h'
    · rintro rfl; rfl
  simp only [hcond, Matrix.of_apply, and_self, ↓reduceIte]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.one_apply_eq, mul_one, mul_add]
    congr 1; push_cast; field_simp [hN_ne]
  · have hij : alg4TwoGridCoset N n a ≠ alg4TwoGridCoset N n b := mt hidx_eq.mp hab
    simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne hij]

private lemma senseRegMatrix_twoGrid_off_block {N Nc : ℕ} [NeZero N] (hN4 : 4 ∣ N)
    (β : ℝ) (sTil : Fin Nc → Grid2D N → ℂ) {n n' : Grid2D (N / 2)} (hne : n ≠ n')
    (a b : Fin 4) :
    senseRegMatrix β (twoGridSubgrid N) sTil
      (alg4TwoGridCoset N n a) (alg4TwoGridCoset N n' b) = 0 := by
  have hpq : alg4TwoGridCoset N n a ≠ alg4TwoGridCoset N n' b := by
    intro heq
    have h' := congrArg (alg4TwoGridEquiv N hN4).symm heq
    rw [← alg4TwoGridEquiv_apply N hN4 (n, a), ← alg4TwoGridEquiv_apply N hN4 (n', b),
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
    exact hne (congrArg Prod.fst h')
  rw [senseRegMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne hpq, mul_zero, zero_add,
    senseNormalMatrix_twoGrid_apply hN4 (NeZero.pos N)]
  have hcond : ¬ (((N / 2 : ℕ) : ℤ) ∣
        (((alg4TwoGridCoset N n' b).1 : ℤ) - ((alg4TwoGridCoset N n a).1 : ℤ)) ∧
      ((N / 2 : ℕ) : ℤ) ∣
        (((alg4TwoGridCoset N n' b).2 : ℤ) - ((alg4TwoGridCoset N n a).2 : ℤ))) := by
    intro h; exact hne ((dvd_sub_alg4TwoGridCoset_iff hN4 n n' a b).mp h).symm
  simp only [hcond, ↓reduceIte]

private lemma mul_alg4TwoGridBlockRHS_eq_senseRHS {N Nc : ℕ} [NeZero N]
    (sTil yP : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) (t : Fin 4) :
    ((N : ℂ) ^ 2 / 4) * alg4TwoGridBlockRHS N sTil yP n t =
      senseRHS (twoGridSubgrid N) sTil yP (alg4TwoGridCoset N n t) := by
  rw [alg4TwoGridBlockRHS_def, senseRHS_eq_smul_sum_idft, Pi.smul_apply, smul_eq_mul]
  dsimp only; ring

/-- Remark 3.7(1): `alg4TwoGridSolve` yields the unique solution to the regularized SENSE normal
system `senseRegMatrix β (twoGridSubgrid N) sTil *ᵥ m = senseRHS (twoGridSubgrid N) sTil yP`
whenever $4 \mid N$ and every $4 \times 4$ coset block matrix is invertible. -/
theorem alg4TwoGridSolve_solves_riesig {N Nc : ℕ} [NeZero N] (hN4 : 4 ∣ N) (β : ℝ)
    (sTil yP : Fin Nc → Grid2D N → ℂ)
    (hunit : ∀ n : Grid2D (N / 2), IsUnit (alg4TwoGridBlockMatrix N β sTil n)) :
    IsUnit (senseRegMatrix β (twoGridSubgrid N) sTil) ∧
      senseRegMatrix β (twoGridSubgrid N) sTil *ᵥ alg4TwoGridSolve N hN4 β sTil yP =
        senseRHS (twoGridSubgrid N) sTil yP ∧
      ∀ w : Grid2D N → ℂ,
        senseRegMatrix β (twoGridSubgrid N) sTil *ᵥ w = senseRHS (twoGridSubgrid N) sTil yP →
          w = alg4TwoGridSolve N hN4 β sTil yP := by
  have hN2_ne : (N : ℂ) ^ 2 / 4 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))) (by norm_num)
  have hblock_mul : ∀ (w : Grid2D N → ℂ) (n : Grid2D (N / 2)) (a : Fin 4),
      (senseRegMatrix β (twoGridSubgrid N) sTil *ᵥ w) (alg4TwoGridCoset N n a) =
        ((N : ℂ) ^ 2 / 4) *
          (alg4TwoGridBlockMatrix N β sTil n *ᵥ (fun b ↦ w (alg4TwoGridCoset N n b))) a := by
    intro w n a
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (alg4TwoGridEquiv N hN4)]
    simp_rw [alg4TwoGridEquiv_apply]
    rw [Fintype.sum_prod_type]
    have hsplit : (∑ n' : Grid2D (N / 2), ∑ b : Fin 4,
        senseRegMatrix β (twoGridSubgrid N) sTil
          (alg4TwoGridCoset N n a) (alg4TwoGridCoset N n' b) *
          w (alg4TwoGridCoset N n' b)) =
        ∑ b : Fin 4,
          senseRegMatrix β (twoGridSubgrid N) sTil
            (alg4TwoGridCoset N n a) (alg4TwoGridCoset N n b) *
            w (alg4TwoGridCoset N n b) := by
      refine Finset.sum_eq_single n ?_ (fun h ↦ False.elim (h (Finset.mem_univ _)))
      intro n' _ hn'
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [senseRegMatrix_twoGrid_off_block hN4 β sTil hn'.symm, zero_mul]
    rw [hsplit, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_assoc, alg4TwoGridBlockMatrix_eq_submatrix_senseRegMatrix hN4]
  have hA_unit : IsUnit (senseRegMatrix β (twoGridSubgrid N) sTil) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    have hdiff : senseRegMatrix β (twoGridSubgrid N) sTil *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    funext p
    obtain ⟨⟨n, a⟩, rfl⟩ := (alg4TwoGridEquiv N hN4).surjective p
    have hrow : (alg4TwoGridBlockMatrix N β sTil n *ᵥ
        fun b ↦ (u - v) (alg4TwoGridCoset N n b)) = 0 := by
      funext a'
      have h0 := congrFun hdiff (alg4TwoGridCoset N n a')
      rw [Pi.zero_apply, hblock_mul] at h0
      exact mul_left_cancel₀ hN2_ne (h0.trans (mul_zero _).symm)
    have hker := (Matrix.mulVec_injective_iff_isUnit.mpr (hunit n))
      (hrow.trans (Matrix.mulVec_zero _).symm)
    exact sub_eq_zero.mp (congrFun hker a)
  have hsol : senseRegMatrix β (twoGridSubgrid N) sTil *ᵥ alg4TwoGridSolve N hN4 β sTil yP =
      senseRHS (twoGridSubgrid N) sTil yP := by
    funext p
    obtain ⟨⟨n, a⟩, rfl⟩ := (alg4TwoGridEquiv N hN4).surjective p
    rw [alg4TwoGridEquiv_apply, hblock_mul]
    have hblk : (fun b ↦ alg4TwoGridSolve N hN4 β sTil yP (alg4TwoGridCoset N n b)) =
        (alg4TwoGridBlockMatrix N β sTil n)⁻¹ *ᵥ alg4TwoGridBlockRHS N sTil yP n := by
      funext b; rw [alg4TwoGridSolve_def]; dsimp only
      rw [← alg4TwoGridEquiv_apply N hN4 (n, b), Equiv.symm_apply_apply]
    have hdet : IsUnit (alg4TwoGridBlockMatrix N β sTil n).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hunit n)
    rw [hblk, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      mul_alg4TwoGridBlockRHS_eq_senseRHS]
  refine ⟨hA_unit, hsol, fun w hw ↦ ?_⟩
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hA_unit) (hw.trans hsol.symm)

end RemarkTwoGrid

/-! ### 2. Statement Discrepancy Counterexample (`twoGridSubgrid 8 ∪ acsSubgrid 8 5`) -/

section TwoGridCounterexample

/-- Statement discrepancy counterexample for Remark 3.7(1) (`Parallel-MRItrig_new.tex:697`):
on $N = 8$, $N_c = 4$, $M = 3$, $L = 3$ ($M \ge L$, $2L < N$, $\Lambda_{M+L-1} = \Lambda_5$),
normalized trigonometric coil sensitivities $\tilde{s}^{(j)}_n = 2^{-1} \omega_8^{-r_j \cdot n}$
for $r_0, r_1, r_2, r_3 \in \{(0,0), (1,0), (0,1), (1,1)\}$ ($\sum_j |\tilde{s}_n^{(j)}|^2 = 1$),
and $k$-space data $\mathbf{y}^{(j)} = \mathcal{F}(m \circ \mathbf{s}^{(j)})$:
1. Every $4 \times 4$ coset block matrix `alg4TwoGridBlockMatrix 8 β sTil n` is invertible
   (`IsUnit`) for both $\beta = 0$ (where it equals $\mathbf{I}_4$) and $\beta = 1$;
2. Under the literal printed inclusion $\Lambda_{\mathcal P} \subset 2\Lambda_4 \cup \Lambda_5$,
   the ACS subgrid $\Lambda_{\mathrm{ACS}} = \Lambda_5$ satisfies
   $\Lambda_5 \subseteq \Lambda_{\mathrm{ACS}} \subset 2\Lambda_4 \cup \Lambda_5 \subsetneq
     \Lambda_8$,
   yet `senseNormalMatrix ΛACS sTil` is not invertible and `alg4TwoGridSolve 8 _ 1 sTil yPACS`
   fails to solve the $\beta = 1$ regularized normal system on $\Lambda_{\mathrm{ACS}}$;
3. On $\Lambda_{\mathcal P} = 2\Lambda_4 \cup \Lambda_5$, `senseNormalMatrix ΛP sTil` is invertible,
   pixels $p = (0, 0)$ and $q = (0, 1)$ lie in distinct $2\Lambda_4$ cosets
   (`senseNormalMatrix (twoGridSubgrid 8) sTil p q = 0`), yet `senseNormalMatrix ΛP sTil p q ≠ 0`
   and `alg4TwoGridSolve 8 _ 1 sTil yP` (which is nonzero and solves `twoGridSubgrid 8`) fails to
   solve the union system on $\Lambda_{\mathcal P}$. -/
theorem exists_twoGrid_union_acs_not_blockDiagonal :
    let ΛACS : Finset (Grid2D 8) := acsSubgrid 8 (3 + 3 - 1)
    let ΛP : Finset (Grid2D 8) := twoGridSubgrid 8 ∪ ΛACS
    let x0 : Grid1D 3 := ⟨0, zero_mem_centeredGrid1D (by decide)⟩
    let x1 : Grid1D 3 := ⟨1, by rw [mem_centeredGrid1D]; omega⟩
    let freq : Fin 4 → Grid2D 3 := ![(x0, x0), (x1, x0), (x0, x1), (x1, x1)]
    let c : Fin 4 → Grid2D 3 → ℂ := fun j r ↦ if r = freq j then 1 else 0
    let s : Fin 4 → Grid2D 8 → ℂ := fun j ↦ coilSensitivity (N := 8) (c j)
    let sTil : Fin 4 → Grid2D 8 → ℂ := normCoilSensitivity 0 s
    let m : Grid2D 8 → ℂ := fun n ↦ (1 + (dftOmega 8) ^ (-(n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹
    let y : Fin 4 → Grid2D 8 → ℂ := fun j ↦ kSpaceData m (s j)
    let yPACS : Fin 4 → Grid2D 8 → ℂ := fun j ↦ samplingProj ΛACS *ᵥ y j
    let yP : Fin 4 → Grid2D 8 → ℂ := fun j ↦ samplingProj ΛP *ᵥ y j
    let p : Grid2D 8 :=
      (⟨0, zero_mem_centeredGrid1D (by decide)⟩, ⟨0, zero_mem_centeredGrid1D (by decide)⟩)
    let q : Grid2D 8 :=
      (⟨0, zero_mem_centeredGrid1D (by decide)⟩, ⟨1, by rw [mem_centeredGrid1D]; omega⟩)
    (3 : ℕ) ≤ 3 ∧ acsSubgrid 8 (3 + 3 - 1) ⊆ ΛACS ∧ ΛACS ⊂ ΛP ∧ ΛP ≠ Finset.univ ∧
      (∀ n : Grid2D 8, coilSumSq sTil n = 1) ∧
      (∀ n : Grid2D (8 / 2), IsUnit (alg4TwoGridBlockMatrix 8 0 sTil n)) ∧
      (∀ n : Grid2D (8 / 2), IsUnit (alg4TwoGridBlockMatrix 8 1 sTil n)) ∧
      ¬ IsUnit (senseNormalMatrix ΛACS sTil) ∧
      IsUnit (senseNormalMatrix ΛP sTil) ∧
      IsUnit (senseRegMatrix 1 ΛACS sTil) ∧
      IsUnit (senseRegMatrix 1 ΛP sTil) ∧
      ¬ (((8 / 2 : ℕ) : ℤ) ∣ ((q.1 : ℤ) - (p.1 : ℤ)) ∧
          ((8 / 2 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ))) ∧
      senseNormalMatrix (twoGridSubgrid 8) sTil p q = 0 ∧
      senseNormalMatrix ΛP sTil p q ≠ 0 ∧
      alg4TwoGridSolve 8 (by decide) 1 sTil yP ≠ 0 ∧
      senseRegMatrix 1 (twoGridSubgrid 8) sTil *ᵥ
          alg4TwoGridSolve 8 (by decide) 1 sTil yP =
        senseRHS (twoGridSubgrid 8) sTil yP ∧
      senseRegMatrix 1 ΛACS sTil *ᵥ alg4TwoGridSolve 8 (by decide) 1 sTil yPACS ≠
        senseRHS ΛACS sTil yPACS ∧
      senseRegMatrix 1 ΛP sTil *ᵥ alg4TwoGridSolve 8 (by decide) 1 sTil yP ≠
        senseRHS ΛP sTil yP := by
  have : NeZero 8 := ⟨by decide⟩
  intro ΛACS ΛP x0 x1 freq c s sTil m y yPACS yP p q
  have hf0 : freq 0 = (x0, x0) := rfl
  have hf1 : freq 1 = (x1, x0) := rfl
  have hf2 : freq 2 = (x0, x1) := rfl
  have hf3 : freq 3 = (x1, x1) := rfl
  have hsub_acs : ΛACS ⊂ ΛP := by
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_right]
    let corner : Grid2D 8 :=
      (⟨-4, by rw [mem_centeredGrid1D]; omega⟩, ⟨-4, by rw [mem_centeredGrid1D]; omega⟩)
    refine ⟨corner, Finset.mem_union_left _ ?_, ?_⟩
    · rw [mem_twoGridSubgrid]; exact ⟨⟨-2, by decide⟩, ⟨-2, by decide⟩⟩
    · simp only [ΛACS, show 3 + 3 - 1 = 5 by decide, mem_acsSubgrid, mem_centeredGrid2D,
        mem_centeredGrid1D, corner]
      omega
  have hne_univ : ΛP ≠ Finset.univ := by
    let out : Grid2D 8 :=
      (⟨-4, by rw [mem_centeredGrid1D]; omega⟩, ⟨3, by rw [mem_centeredGrid1D]; omega⟩)
    intro h
    have hout : out ∈ ΛP := h ▸ Finset.mem_univ out
    simp only [ΛP, ΛACS, show 3 + 3 - 1 = 5 by decide, Finset.mem_union, mem_twoGridSubgrid,
      mem_acsSubgrid, mem_centeredGrid2D, mem_centeredGrid1D, out] at hout
    omega
  have hs_eval : ∀ (j : Fin 4) (ν : Grid2D 8),
      s j ν = (dftOmega 8) ^ (-(((freq j).1 : ℤ) * (ν.1 : ℤ) + ((freq j).2 : ℤ) * (ν.2 : ℤ))) :=
    fun j ν ↦ by simp [s, c, coilSensitivity_apply]
  have hnorm_s : ∀ (j : Fin 4) (n : Grid2D 8), ‖s j n‖ = 1 := fun j n ↦ by
    rw [hs_eval, norm_zpow, norm_dftOmega, one_zpow]
  have hcs_four : ∀ n : Grid2D 8, coilSumSq s n = 4 := fun n ↦ by
    simp [coilSumSq_def, hnorm_s]
  have hsTil_norm : ∀ n : Grid2D 8, coilSumSq sTil n = 1 := fun n ↦
    coilSumSq_normCoilSensitivity_of_lt le_rfl (by rw [hcs_four n]; norm_num)
  have hsqrt4 : (Real.sqrt 4 : ℂ) = 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; push_cast; rfl
  have hsTil_eq : ∀ (j : Fin 4) (n : Grid2D 8), sTil j n = (2 : ℂ)⁻¹ * s j n := fun j n ↦ by
    simp [sTil, hcs_four n, hsqrt4]
  have hdft4 : (dftOmega 8) ^ (4 : ℤ) = -1 := by
    rw [dftOmega_def, ← Complex.exp_int_mul]
    have harg : (4 : ℤ) * (-2 * (Real.pi : ℂ) * Complex.I / ((8 : ℕ) : ℂ)) =
        -(Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hdftN4 : (dftOmega 8) ^ (-4 : ℤ) = -1 := by rw [zpow_neg, hdft4]; norm_num
  have hG_gram : ∀ n : Grid2D (8 / 2),
      (alg4TwoGridMatrixG 8 s n)ᴴ * alg4TwoGridMatrixG 8 s n =
        (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    intro n
    let G := alg4TwoGridMatrixG 8 s n
    ext a b
    change (Gᴴ * G) a b = ((4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) a b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hterm : ∀ j : Fin 4, Gᴴ a j * G j b = (dftOmega 8) ^
        (((freq j).1 : ℤ) *
            (((alg4TwoGridCoset 8 n a).1 : ℤ) - ((alg4TwoGridCoset 8 n b).1 : ℤ)) +
          ((freq j).2 : ℤ) *
            (((alg4TwoGridCoset 8 n a).2 : ℤ) - ((alg4TwoGridCoset 8 n b).2 : ℤ))) :=
      fun j ↦ by
        simp only [G, Matrix.conjTranspose_apply, alg4TwoGridMatrixG_apply, hs_eval,
          star_dftOmega_zpow, ← zpow_add₀ (dftOmega_ne_zero 8)]
        congr 1; ring
    have ha := coe_alg4TwoGridCoset (N := 8) (by decide : 4 ∣ 8) n a
    have hb := coe_alg4TwoGridCoset (N := 8) (by decide : 4 ∣ 8) n b
    have h1 : ((alg4TwoGridCoset 8 n a).1 : ℤ) - ((alg4TwoGridCoset 8 n b).1 : ℤ) =
        ((2 * ((a.1 / 2 : ℕ) : ℤ) - 1) - (2 * ((b.1 / 2 : ℕ) : ℤ) - 1)) * 2 := by
      rw [ha.1, hb.1]; norm_num; ring
    have h2 : ((alg4TwoGridCoset 8 n a).2 : ℤ) - ((alg4TwoGridCoset 8 n b).2 : ℤ) =
        ((2 * ((a.1 % 2 : ℕ) : ℤ) - 1) - (2 * ((b.1 % 2 : ℕ) : ℤ) - 1)) * 2 := by
      rw [ha.2, hb.2]; norm_num; ring
    simp_rw [hterm, h1, h2]
    rw [Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      simp [freq, x0, x1, hdft4, hdftN4] <;> norm_num
  have hblock0_eq : ∀ n : Grid2D (8 / 2), alg4TwoGridBlockMatrix 8 0 sTil n = 1 := fun n ↦ by
    ext a b
    rw [alg4TwoGridBlockMatrix_zero_eq_conjTranspose_mul, Matrix.mul_apply]
    have hstar2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
    have hsum : (∑ j : Fin 4,
        (alg4TwoGridMatrixG 8 sTil n)ᴴ a j * alg4TwoGridMatrixG 8 sTil n j b) =
        (4 : ℂ)⁻¹ * ((alg4TwoGridMatrixG 8 s n)ᴴ * alg4TwoGridMatrixG 8 s n) a b := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, alg4TwoGridMatrixG_apply, hsTil_eq, star_mul, hstar2]
      ring
    rw [hsum, hG_gram n, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b <;> simp [hab]
  have hblock0_unit : ∀ n : Grid2D (8 / 2), IsUnit (alg4TwoGridBlockMatrix 8 0 sTil n) :=
    fun n ↦ by rw [hblock0_eq n]; exact isUnit_one
  have hblock1_eq : ∀ n : Grid2D (8 / 2),
      alg4TwoGridBlockMatrix 8 1 sTil n = ((17 / 16 : ℂ)) • 1 := fun n ↦ by
    have h0 := hblock0_eq n
    rw [alg4TwoGridBlockMatrix_def] at h0 ⊢
    simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_smul, zero_add] at h0
    ext a b
    simp only [Matrix.add_apply, h0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b <;> simp [hab]; norm_num
  have hblock1_unit : ∀ n : Grid2D (8 / 2), IsUnit (alg4TwoGridBlockMatrix 8 1 sTil n) :=
    fun n ↦ by
      rw [hblock1_eq n]
      exact ⟨⟨(17 / 16 : ℂ) • 1, (16 / 17 : ℂ) • 1,
        by simp [smul_smul], by simp [smul_smul]⟩, rfl⟩
  have hnot_unit_acs : ¬ IsUnit (senseNormalMatrix ΛACS sTil) := by
    intro hunit
    let g : Grid2D 8 → ℂ := fun n ↦ (dftOmega 8) ^ (4 * (n.1 : ℤ))
    have hg_ne : g ≠ 0 := fun h0 ↦ by
      have hp0 := congrFun h0 p
      simp only [g, p, Pi.zero_apply, mul_zero, zpow_zero] at hp0
      exact one_ne_zero hp0
    have hdft_acs : ∀ (j : Fin 4) (ν : Grid2D 8), ν ∈ ΛACS →
        (centeredDFT2D 8 *ᵥ (sTil j * g)) ν = 0 := by
      intro j ν hν
      have hν1 := mem_centeredGrid1D.mp
        (mem_centeredGrid2D.mp (mem_acsSubgrid.mp hν)).1
      have hfj1 : 0 ≤ ((freq j).1 : ℤ) ∧ ((freq j).1 : ℤ) ≤ 1 := by
        fin_cases j <;> simp [hf0, hf1, hf2, hf3, x0, x1]
      have hndvd : ¬ (8 : ℤ) ∣ ((ν.1 : ℤ) + 4 - ((freq j).1 : ℤ)) := by
        rw [show (3 + 3 - 1 : ℕ) = 5 by decide] at hν1
        rintro ⟨t, ht⟩; omega
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ n : Grid2D 8, centeredDFT2D 8 ν n * (sTil j * g) n =
          (2 : ℂ)⁻¹ *
            ((dftOmega 8) ^ (((ν.1 : ℤ) + 4 - ((freq j).1 : ℤ)) * (n.1 : ℤ)) *
              (dftOmega 8) ^ (((ν.2 : ℤ) - ((freq j).2 : ℤ)) * (n.2 : ℤ))) := fun n ↦ by
        simp only [Pi.mul_apply, hsTil_eq, hs_eval, g, centeredDFT2D_apply]
        have hz : (dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
            ((dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) + ((freq j).2 : ℤ) * (n.2 : ℤ))) *
              (dftOmega 8) ^ (4 * (n.1 : ℤ))) =
            (dftOmega 8) ^ (((ν.1 : ℤ) + 4 - ((freq j).1 : ℤ)) * (n.1 : ℤ)) *
              (dftOmega 8) ^ (((ν.2 : ℤ) - ((freq j).2 : ℤ)) * (n.2 : ℤ)) := by
          rw [← zpow_add₀ (dftOmega_ne_zero 8), ← zpow_add₀ (dftOmega_ne_zero 8),
            ← zpow_add₀ (dftOmega_ne_zero 8)]
          congr 1; ring
        calc (dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
              ((2 : ℂ)⁻¹ *
                (dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) + ((freq j).2 : ℤ) * (n.2 : ℤ))) *
                (dftOmega 8) ^ (4 * (n.1 : ℤ)))
          _ = (2 : ℂ)⁻¹ * ((dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
                ((dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) +
                  ((freq j).2 : ℤ) * (n.2 : ℤ))) * (dftOmega 8) ^ (4 * (n.1 : ℤ)))) := by ring
          _ = (2 : ℂ)⁻¹ *
                ((dftOmega 8) ^ (((ν.1 : ℤ) + 4 - ((freq j).1 : ℤ)) * (n.1 : ℤ)) *
                  (dftOmega 8) ^ (((ν.2 : ℤ) - ((freq j).2 : ℤ)) * (n.2 : ℤ))) := by rw [hz]
      simp_rw [hterm]
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, sum_dftOmega_zpow_mul (N := 8) ((ν.1 : ℤ) + 4 - ((freq j).1 : ℤ))]
      simp [hndvd]
    have hnorm0 : senseNormalMatrix ΛACS sTil *ᵥ g = 0 := by
      rw [senseNormalMatrix_mulVec_eq_zero_iff]
      intro j; funext ν
      rw [senseCoilMatrix_mulVec, samplingProj_mulVec_apply]
      by_cases hν : ν ∈ ΛACS
      · simp [hν, hdft_acs j ν hν]
      · simp [hν]
    exact hg_ne ((Matrix.mulVec_injective_iff_isUnit.mpr hunit)
      (hnorm0.trans (Matrix.mulVec_zero _).symm))
  have hunit_two : IsUnit (senseNormalMatrix (twoGridSubgrid 8) sTil) := by
    have h0 := (alg4TwoGridSolve_solves_riesig (by decide : 4 ∣ 8) 0 sTil
      (fun _ _ ↦ 0) hblock0_unit).1
    simpa [senseRegMatrix_zero] using h0
  have hunit_P : IsUnit (senseNormalMatrix ΛP sTil) :=
    isUnit_senseNormalMatrix_of_subset Finset.subset_union_left hunit_two
  have hreg_acs : IsUnit (senseRegMatrix 1 ΛACS sTil) :=
    isUnit_senseRegMatrix (by norm_num) ΛACS sTil
  have hreg_P : IsUnit (senseRegMatrix 1 ΛP sTil) :=
    isUnit_senseRegMatrix (by norm_num) ΛP sTil
  have hnotdvd : ¬ (((8 / 2 : ℕ) : ℤ) ∣ ((q.1 : ℤ) - (p.1 : ℤ)) ∧
      ((8 / 2 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ))) := by
    dsimp only [p, q]; norm_num
  have htwo0 : senseNormalMatrix (twoGridSubgrid 8) sTil p q = 0 := by
    rw [senseNormalMatrix_twoGrid_apply (by decide) (by decide)]
    simp only [hnotdvd, ↓reduceIte]
  have hinner_pq : (∑ j : Fin 4, star (sTil j p) * sTil j q) =
      (2 : ℂ)⁻¹ * (1 + (dftOmega 8) ^ (-1 : ℤ)) := by
    have hstar2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
    simp only [hsTil_eq, hs_eval, Fin.sum_univ_four, star_mul, hstar2, star_dftOmega_zpow,
      hf0, hf1, hf2, hf3, x0, x1, p, q]
    norm_num; ring
  have h1_dft : (dftOmega 8) ^ (1 : ℤ) =
      (Real.cos (Real.pi / 4) : ℂ) - (Real.sin (Real.pi / 4) : ℂ) * Complex.I := by
    have harg : (-2 * (Real.pi : ℂ) * Complex.I / ((8 : ℕ) : ℂ)) =
        ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [zpow_one, dftOmega_def, harg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hneg1_dft : (dftOmega 8) ^ (-1 : ℤ) =
      (Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * Complex.I := by
    have harg : -(-2 * (Real.pi : ℂ) * Complex.I / ((8 : ℕ) : ℂ)) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [zpow_neg_one, dftOmega_def, ← Complex.exp_neg, harg, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hinner_pq_ne : (∑ j : Fin 4, star (sTil j p) * sTil j q) ≠ 0 := by
    rw [hinner_pq]
    refine mul_ne_zero (by norm_num) fun h0 ↦ ?_
    rw [hneg1_dft] at h0
    have hre := congrArg Complex.re h0
    have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hpos : 0 < 1 + Real.sqrt 2 / 2 := by positivity
    simp only [Complex.zero_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre
    rw [hcos] at hre; linarith
  have hsum_entry : ∀ S : Finset (Grid2D 8),
      senseNormalMatrix S sTil p q =
        (∑ ν ∈ S, (dftOmega 8) ^ (ν.2 : ℤ)) * ∑ j : Fin 4, star (sTil j p) * sTil j q := by
    intro S
    rw [senseNormalMatrix_apply_eq, Matrix.mul_apply]
    congr 1
    have hsub_term : ∀ ν : Grid2D 8,
        ((centeredDFT2D 8)ᴴ * samplingProj S) p ν * centeredDFT2D 8 ν q =
          if ν ∈ S then (dftOmega 8) ^ (ν.2 : ℤ) else 0 := fun ν ↦ by
      rw [samplingProj_def, Matrix.mul_diagonal, Matrix.conjTranspose_apply, centeredDFT2D_apply,
        centeredDFT2D_apply]
      by_cases hν : ν ∈ S
      · simp only [hν, ↓reduceIte, mul_one, star_dftOmega_zpow,
          ← zpow_add₀ (dftOmega_ne_zero 8)]
        congr 1; dsimp only [p, q]; ring
      · simp [hν]
    simp_rw [hsub_term, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have htwo_sum : (∑ ν ∈ twoGridSubgrid 8, (dftOmega 8) ^ (ν.2 : ℤ)) = 0 := by
    have h0 := (hsum_entry (twoGridSubgrid 8)).symm.trans htwo0
    exact (mul_eq_zero.mp h0).resolve_right hinner_pq_ne
  let xN2 : Grid1D 8 := ⟨-2, by rw [mem_centeredGrid1D]; omega⟩
  let xN1 : Grid1D 8 := ⟨-1, by rw [mem_centeredGrid1D]; omega⟩
  let x8_0 : Grid1D 8 := ⟨0, zero_mem_centeredGrid1D (by decide)⟩
  let x8_1 : Grid1D 8 := ⟨1, by rw [mem_centeredGrid1D]; omega⟩
  let x8_2 : Grid1D 8 := ⟨2, by rw [mem_centeredGrid1D]; omega⟩
  let row5 : Finset (Grid1D 8) := {xN2, xN1, x8_0, x8_1, x8_2}
  let row3 : Finset (Grid1D 8) := {xN2, x8_0, x8_2}
  have hn2_n1 : xN2 ≠ xN1 := Subtype.ext_iff.ne.mpr (by decide)
  have hn2_0 : xN2 ≠ x8_0 := Subtype.ext_iff.ne.mpr (by decide)
  have hn2_1 : xN2 ≠ x8_1 := Subtype.ext_iff.ne.mpr (by decide)
  have hn2_2 : xN2 ≠ x8_2 := Subtype.ext_iff.ne.mpr (by decide)
  have hn1_0 : xN1 ≠ x8_0 := Subtype.ext_iff.ne.mpr (by decide)
  have hn1_1 : xN1 ≠ x8_1 := Subtype.ext_iff.ne.mpr (by decide)
  have hn1_2 : xN1 ≠ x8_2 := Subtype.ext_iff.ne.mpr (by decide)
  have h0_1 : x8_0 ≠ x8_1 := Subtype.ext_iff.ne.mpr (by decide)
  have h0_2 : x8_0 ≠ x8_2 := Subtype.ext_iff.ne.mpr (by decide)
  have h1_2 : x8_1 ≠ x8_2 := Subtype.ext_iff.ne.mpr (by decide)
  have hacs_eq : ΛACS = row5 ×ˢ row5 := by
    ext ⟨a, b⟩
    simp only [ΛACS, show 3 + 3 - 1 = 5 by decide, mem_acsSubgrid, mem_centeredGrid2D,
      mem_centeredGrid1D, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff, row5, xN2, xN1, x8_0, x8_1, x8_2]
    omega
  have hcard_row5 : row5.card = 5 := by
    simp only [row5]
    rw [Finset.card_insert_of_notMem (by simp [hn2_n1, hn2_0, hn2_1, hn2_2]),
      Finset.card_insert_of_notMem (by simp [hn1_0, hn1_1, hn1_2]),
      Finset.card_insert_of_notMem (by simp [h0_1, h0_2]), Finset.card_pair h1_2]
  have hinter_eq : ΛACS ∩ twoGridSubgrid 8 = row3 ×ˢ row3 := by
    ext ⟨a, b⟩
    simp only [ΛACS, show 3 + 3 - 1 = 5 by decide, Finset.mem_inter, mem_acsSubgrid,
      mem_centeredGrid2D, mem_centeredGrid1D, mem_twoGridSubgrid, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, row3, xN2, x8_0, x8_2]
    constructor
    · rintro ⟨⟨ha, hb⟩, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨ha, hb⟩
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · rcases ha with h | h | h <;> rw [h] <;> decide
      · rcases hb with h | h | h <;> rw [h] <;> decide
  have hcos_sum1 : (dftOmega 8) ^ (-1 : ℤ) + (dftOmega 8) ^ (1 : ℤ) = (Real.sqrt 2 : ℂ) := by
    rw [hneg1_dft, h1_dft]
    have hadd : ((Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * Complex.I) +
        ((Real.cos (Real.pi / 4) : ℂ) - (Real.sin (Real.pi / 4) : ℂ) * Complex.I) =
        (2 : ℂ) * (Real.cos (Real.pi / 4) : ℂ) := by ring
    rw [hadd, Real.cos_pi_div_four]; push_cast; ring
  have hcos_sum2 : (dftOmega 8) ^ (-2 : ℤ) + (dftOmega 8) ^ (2 : ℤ) = 0 := by
    have h2 : (dftOmega 8) ^ (2 : ℤ) = -Complex.I := by
      rw [dftOmega_def, ← Complex.exp_int_mul]
      have harg : (2 : ℤ) * (-2 * (Real.pi : ℂ) * Complex.I / ((8 : ℕ) : ℂ)) =
          -(Real.pi / 2 * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]; norm_num
    have hneg2 : (dftOmega 8) ^ (-2 : ℤ) = Complex.I := by rw [zpow_neg, h2]; norm_num
    rw [hneg2, h2]; ring
  have hacs_sum : (∑ ν ∈ ΛACS, (dftOmega 8) ^ (ν.2 : ℤ)) = 5 * ((Real.sqrt 2 : ℂ) + 1) := by
    rw [hacs_eq, Finset.sum_product]; dsimp only
    have hinner : (∑ b ∈ row5, (dftOmega 8) ^ (b : ℤ)) = (Real.sqrt 2 : ℂ) + 1 := by
      simp only [row5]
      rw [Finset.sum_insert (by simp [hn2_n1, hn2_0, hn2_1, hn2_2]),
        Finset.sum_insert (by simp [hn1_0, hn1_1, hn1_2]),
        Finset.sum_insert (by simp [h0_1, h0_2]), Finset.sum_pair h1_2]
      calc (dftOmega 8) ^ (xN2 : ℤ) + ((dftOmega 8) ^ (xN1 : ℤ) +
            ((dftOmega 8) ^ (x8_0 : ℤ) + ((dftOmega 8) ^ (x8_1 : ℤ) +
              (dftOmega 8) ^ (x8_2 : ℤ))))
        _ = ((dftOmega 8) ^ (-2 : ℤ) + (dftOmega 8) ^ (2 : ℤ)) +
            ((dftOmega 8) ^ (-1 : ℤ) + (dftOmega 8) ^ (1 : ℤ)) + (dftOmega 8) ^ (0 : ℤ) := by
            simp only [xN2, xN1, x8_0, x8_1, x8_2]; ring
        _ = (Real.sqrt 2 : ℂ) + 1 := by rw [hcos_sum2, hcos_sum1, zpow_zero, zero_add]
    simp_rw [hinner, Finset.sum_const, hcard_row5, nsmul_eq_mul]; norm_num
  have hinter_sum : (∑ ν ∈ ΛACS ∩ twoGridSubgrid 8, (dftOmega 8) ^ (ν.2 : ℤ)) = 3 := by
    rw [hinter_eq, Finset.sum_product]; dsimp only
    have hinner : (∑ b ∈ row3, (dftOmega 8) ^ (b : ℤ)) = 1 := by
      simp only [row3]
      rw [Finset.sum_insert (by simp [hn2_0, hn2_2]), Finset.sum_pair h0_2]
      calc (dftOmega 8) ^ (xN2 : ℤ) + ((dftOmega 8) ^ (x8_0 : ℤ) + (dftOmega 8) ^ (x8_2 : ℤ))
        _ = ((dftOmega 8) ^ (-2 : ℤ) + (dftOmega 8) ^ (2 : ℤ)) + (dftOmega 8) ^ (0 : ℤ) := by
            simp only [xN2, x8_0, x8_2]; ring
        _ = 1 := by rw [hcos_sum2, zpow_zero, zero_add]
    simp_rw [hinner, Finset.sum_const]
    have hcard : row3.card = 3 := by
      simp only [row3]
      rw [Finset.card_insert_of_notMem (by simp [hn2_0, hn2_2]), Finset.card_pair h0_2]
    rw [hcard, nsmul_eq_mul]; norm_num
  have hdiff_sum : (∑ ν ∈ ΛACS \ twoGridSubgrid 8, (dftOmega 8) ^ (ν.2 : ℤ)) =
      5 * (Real.sqrt 2 : ℂ) + 2 := by
    have hsplit : (∑ ν ∈ ΛACS \ twoGridSubgrid 8, (dftOmega 8) ^ (ν.2 : ℤ)) +
        (∑ ν ∈ ΛACS ∩ twoGridSubgrid 8, (dftOmega 8) ^ (ν.2 : ℤ)) =
        ∑ ν ∈ ΛACS, (dftOmega 8) ^ (ν.2 : ℤ) := by
      have hdisj_si : Disjoint (ΛACS \ twoGridSubgrid 8) (ΛACS ∩ twoGridSubgrid 8) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.sum_union hdisj_si, Finset.sdiff_union_inter]
    rw [hacs_sum, hinter_sum] at hsplit
    linear_combination hsplit
  have hsdiff : ΛP = twoGridSubgrid 8 ∪ (ΛACS \ twoGridSubgrid 8) := by
    dsimp only [ΛP]; rw [Finset.union_sdiff_self_eq_union]
  have hdisj : Disjoint (twoGridSubgrid 8) (ΛACS \ twoGridSubgrid 8) := disjoint_sdiff_self_right
  have hunion_ne : senseNormalMatrix ΛP sTil p q ≠ 0 := by
    rw [hsum_entry ΛP, hsdiff, Finset.sum_union hdisj, htwo_sum, zero_add, hdiff_sum]
    refine mul_ne_zero (fun h0 ↦ ?_) hinner_pq_ne
    have hre := congrArg Complex.re h0
    have hpos : 0 < 5 * Real.sqrt 2 + 2 := by positivity
    simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at hre
    linarith
  have hmode : ∀ (a b : ℤ), 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 → ∀ ν : Grid2D 8,
      (∑ n : Grid2D 8, centeredDFT2D 8 ν n *
        ((dftOmega 8) ^ (-(a * (n.1 : ℤ) + b * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)) =
        if (ν.1 : ℤ) = a ∧ (ν.2 : ℤ) = b then 1 else 0 := by
    intro a b ha0 ha2 hb0 hb2 ν
    have hterm : ∀ n : Grid2D 8, centeredDFT2D 8 ν n *
        ((dftOmega 8) ^ (-(a * (n.1 : ℤ) + b * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹) =
        ((8 : ℂ) ^ 2)⁻¹ * ((dftOmega 8) ^ (((ν.1 : ℤ) - a) * (n.1 : ℤ)) *
          (dftOmega 8) ^ (((ν.2 : ℤ) - b) * (n.2 : ℤ))) := fun n ↦ by
      rw [centeredDFT2D_apply]
      have hz : (dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
          (dftOmega 8) ^ (-(a * (n.1 : ℤ) + b * (n.2 : ℤ))) =
          (dftOmega 8) ^ (((ν.1 : ℤ) - a) * (n.1 : ℤ)) *
            (dftOmega 8) ^ (((ν.2 : ℤ) - b) * (n.2 : ℤ)) := by
        rw [← zpow_add₀ (dftOmega_ne_zero 8), ← zpow_add₀ (dftOmega_ne_zero 8)]
        congr 1; ring
      calc (dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
            ((dftOmega 8) ^ (-(a * (n.1 : ℤ) + b * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)
        _ = ((8 : ℂ) ^ 2)⁻¹ *
              ((dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
                (dftOmega 8) ^ (-(a * (n.1 : ℤ) + b * (n.2 : ℤ)))) := by ring
        _ = ((8 : ℂ) ^ 2)⁻¹ * ((dftOmega 8) ^ (((ν.1 : ℤ) - a) * (n.1 : ℤ)) *
              (dftOmega 8) ^ (((ν.2 : ℤ) - b) * (n.2 : ℤ))) := by rw [hz]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_dftOmega_zpow_mul, sum_dftOmega_zpow_mul]
    have hν1 := mem_centeredGrid1D.mp ν.1.2
    have hν2 := mem_centeredGrid1D.mp ν.2.2
    have hd1 : (8 : ℤ) ∣ ((ν.1 : ℤ) - a) ↔ (ν.1 : ℤ) = a :=
      ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ by rw [h, sub_self]; exact dvd_zero _⟩
    have hd2 : (8 : ℤ) ∣ ((ν.2 : ℤ) - b) ↔ (ν.2 : ℤ) = b :=
      ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ by rw [h, sub_self]; exact dvd_zero _⟩
    by_cases h1 : (ν.1 : ℤ) = a <;> by_cases h2 : (ν.2 : ℤ) = b
    · simp [h1, h2]; norm_num
    · have hnd2 : ¬ (8 : ℤ) ∣ ((ν.2 : ℤ) - b) := fun h ↦ h2 (hd2.mp h)
      simp [h1, h2, hnd2]
    · have hnd1 : ¬ (8 : ℤ) ∣ ((ν.1 : ℤ) - a) := fun h ↦ h1 (hd1.mp h)
      simp [h1, h2, hnd1]
    · have hnd1 : ¬ (8 : ℤ) ∣ ((ν.1 : ℤ) - a) := fun h ↦ h1 (hd1.mp h)
      simp [h1, h2, hnd1]
  have hy_val : ∀ (j : Fin 4) (ν : Grid2D 8),
      y j ν = (if (ν.1 : ℤ) = ((freq j).1 : ℤ) ∧ (ν.2 : ℤ) = ((freq j).2 : ℤ) then 1 else 0) +
        (if (ν.1 : ℤ) = ((freq j).1 : ℤ) ∧
            (ν.2 : ℤ) = ((freq j).2 : ℤ) + 1 then 1 else 0) := by
    intro j ν
    dsimp only [y]; rw [kSpaceData_apply, Matrix.mulVec, dotProduct]
    have hsplit : (∑ n : Grid2D 8, centeredDFT2D 8 ν n * (m * s j) n) =
        (∑ n : Grid2D 8, centeredDFT2D 8 ν n *
          ((dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) +
            ((freq j).2 : ℤ) * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)) +
        (∑ n : Grid2D 8, centeredDFT2D 8 ν n *
          ((dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) +
            (((freq j).2 : ℤ) + 1) * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Pi.mul_apply, hs_eval, m]
      have hz : (dftOmega 8) ^ (-(n.2 : ℤ)) *
          (dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) + ((freq j).2 : ℤ) * (n.2 : ℤ))) =
          (dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) +
            (((freq j).2 : ℤ) + 1) * (n.2 : ℤ))) := by
        rw [← zpow_add₀ (dftOmega_ne_zero 8)]; congr 1; ring
      calc centeredDFT2D 8 ν n * ((1 + (dftOmega 8) ^ (-(n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹ *
            (dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) + ((freq j).2 : ℤ) * (n.2 : ℤ))))
        _ = centeredDFT2D 8 ν n *
              ((dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) +
                ((freq j).2 : ℤ) * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹) +
            centeredDFT2D 8 ν n *
              (((dftOmega 8) ^ (-(n.2 : ℤ)) * (dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) +
                ((freq j).2 : ℤ) * (n.2 : ℤ)))) * ((8 : ℂ) ^ 2)⁻¹) := by ring
        _ = centeredDFT2D 8 ν n *
              ((dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) +
                ((freq j).2 : ℤ) * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹) +
            centeredDFT2D 8 ν n *
              ((dftOmega 8) ^ (-(((freq j).1 : ℤ) * (n.1 : ℤ) +
                (((freq j).2 : ℤ) + 1) * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹) := by rw [hz]
    have hf1_bd : 0 ≤ ((freq j).1 : ℤ) ∧ ((freq j).1 : ℤ) ≤ 2 := by
      fin_cases j <;> simp [hf0, hf1, hf2, hf3, x0, x1]
    have hf2_bd : 0 ≤ ((freq j).2 : ℤ) ∧ ((freq j).2 : ℤ) ≤ 1 := by
      fin_cases j <;> simp [hf0, hf1, hf2, hf3, x0, x1]
    rw [hsplit, hmode _ _ hf1_bd.1 hf1_bd.2 hf2_bd.1 (by omega),
      hmode _ _ hf1_bd.1 hf1_bd.2 (by omega) (by omega)]
  have hy_supp : ∀ (j : Fin 4) (ν : Grid2D 8), ν ∉ ΛACS → y j ν = 0 := by
    intro j ν hν
    rw [hy_val]
    have hbd1 : 0 ≤ ((freq j).1 : ℤ) ∧ ((freq j).1 : ℤ) ≤ 1 := by
      fin_cases j <;> simp [hf0, hf1, hf2, hf3, x0, x1]
    have hbd2 : 0 ≤ ((freq j).2 : ℤ) ∧ ((freq j).2 : ℤ) ≤ 1 := by
      fin_cases j <;> simp [hf0, hf1, hf2, hf3, x0, x1]
    have hc1 : ¬ ((ν.1 : ℤ) = ((freq j).1 : ℤ) ∧ (ν.2 : ℤ) = ((freq j).2 : ℤ)) := by
      rintro ⟨h1, h2⟩
      exact hν (by
        rw [show ΛACS = acsSubgrid 8 (3 + 3 - 1) from rfl, show 3 + 3 - 1 = 5 by decide,
          mem_acsSubgrid, mem_centeredGrid2D, mem_centeredGrid1D, mem_centeredGrid1D]
        omega)
    have hc2 : ¬ ((ν.1 : ℤ) = ((freq j).1 : ℤ) ∧ (ν.2 : ℤ) = ((freq j).2 : ℤ) + 1) := by
      rintro ⟨h1, h2⟩
      exact hν (by
        rw [show ΛACS = acsSubgrid 8 (3 + 3 - 1) from rfl, show 3 + 3 - 1 = 5 by decide,
          mem_acsSubgrid, mem_centeredGrid2D, mem_centeredGrid1D, mem_centeredGrid1D]
        omega)
    simp [hc1, hc2]
  have hproj_eq_y : ∀ {S : Finset (Grid2D 8)}, ΛACS ⊆ S →
      ∀ j : Fin 4, samplingProj S *ᵥ y j = y j := by
    intro S hS j; funext ν; rw [samplingProj_mulVec_apply]
    by_cases hν : ν ∈ S
    · simp [hν]
    · simp [hν, hy_supp j ν (fun h ↦ hν (hS h))]
  let q02 : Grid2D 8 := (x8_0, x8_2)
  have halg_formula : ∀ {S : Finset (Grid2D 8)}, ΛACS ⊆ S →
      let yS : Fin 4 → Grid2D 8 → ℂ := fun j ↦ samplingProj S *ᵥ y j
      alg4TwoGridSolve 8 (by decide) 1 sTil yS = (32 / 17 : ℂ) • m := by
    intro S hS yS
    have hyS_eq : ∀ j : Fin 4, yS j = y j := fun j ↦ hproj_eq_y hS j
    have hpy0 : samplingProj (twoGridSubgrid 8) *ᵥ yS 0 = fun ν ↦ if ν = p then 1 else 0 := by
      funext ν; rw [hyS_eq 0, samplingProj_mulVec_apply, hy_val]
      simp only [hf0, x0, mem_twoGridSubgrid]
      by_cases hν : ν = p
      · subst hν; simp [p]
      · have h01 : ¬ ((2 : ℤ) ∣ (ν.1 : ℤ) ∧ (2 : ℤ) ∣ (ν.2 : ℤ) ∧
            (ν.1 : ℤ) = 0 ∧ (ν.2 : ℤ) = 1) := fun ⟨_, hd, _, hv2⟩ ↦ by rw [hv2] at hd; omega
        have h00 : (ν.1 : ℤ) = 0 ∧ (ν.2 : ℤ) = 0 ↔ ν = p := by
          rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
        by_cases h2 : (2 : ℤ) ∣ (ν.1 : ℤ) ∧ (2 : ℤ) ∣ (ν.2 : ℤ)
        · have hv2 : ¬ ((ν.1 : ℤ) = 0 ∧ (ν.2 : ℤ) = 1) :=
            fun ⟨a, b⟩ ↦ h01 ⟨h2.1, h2.2, a, b⟩
          simp [h2, hν, h00.not.mpr hν, hv2]
        · simp [h2, hν]
    have hpy1 : samplingProj (twoGridSubgrid 8) *ᵥ yS 1 = 0 := by
      funext ν; rw [hyS_eq 1, samplingProj_mulVec_apply, hy_val, Pi.zero_apply]
      simp only [hf1, x0, x1, mem_twoGridSubgrid]
      by_cases h2 : (2 : ℤ) ∣ (ν.1 : ℤ) ∧ (2 : ℤ) ∣ (ν.2 : ℤ)
      · have h1 : (ν.1 : ℤ) ≠ 1 := fun hx ↦ by rw [hx] at h2; omega
        simp [h2, h1]
      · simp [h2]
    have hpy2 : samplingProj (twoGridSubgrid 8) *ᵥ yS 2 = fun ν ↦ if ν = q02 then 1 else 0 := by
      funext ν; rw [hyS_eq 2, samplingProj_mulVec_apply, hy_val]
      simp only [hf2, x0, x1, mem_twoGridSubgrid]
      by_cases hν : ν = q02
      · subst hν; simp [q02, x8_0, x8_2]
      · have h02 : (ν.1 : ℤ) = 0 ∧ (ν.2 : ℤ) = 2 ↔ ν = q02 := by
          rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
        by_cases h2 : (2 : ℤ) ∣ (ν.1 : ℤ) ∧ (2 : ℤ) ∣ (ν.2 : ℤ)
        · have hne1 : ¬ ((ν.1 : ℤ) = 0 ∧ (ν.2 : ℤ) = 1) :=
            fun ⟨_, b⟩ ↦ by rw [b] at h2; omega
          simp [h2, hν, h02.not.mpr hν, hne1]
        · simp [h2, hν]
    have hpy3 : samplingProj (twoGridSubgrid 8) *ᵥ yS 3 = 0 := by
      funext ν; rw [hyS_eq 3, samplingProj_mulVec_apply, hy_val, Pi.zero_apply]
      simp only [hf3, x1, mem_twoGridSubgrid]
      by_cases h2 : (2 : ℤ) ∣ (ν.1 : ℤ) ∧ (2 : ℤ) ∣ (ν.2 : ℤ)
      · have h1 : (ν.1 : ℤ) ≠ 1 := fun hx ↦ by rw [hx] at h2; omega
        simp [h2, h1]
      · simp [h2]
    have hrhs_eq : ∀ (n : Grid2D (8 / 2)) (t : Fin 4),
        alg4TwoGridBlockRHS 8 sTil yS n t = 2 * m (alg4TwoGridCoset 8 n t) := by
      intro n t
      rw [alg4TwoGridBlockRHS_def]; dsimp only
      let r := alg4TwoGridCoset 8 n t
      have hi0 : (centeredIDFT2D 8 *ᵥ (samplingProj (twoGridSubgrid 8) *ᵥ yS 0)) r =
          ((8 : ℂ) ^ 2)⁻¹ := by
        rw [hpy0, Matrix.mulVec, dotProduct, Finset.sum_eq_single p
          (fun ν _ hν ↦ by simp [hν]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [centeredIDFT2D_apply, p]
      have hi2 : (centeredIDFT2D 8 *ᵥ (samplingProj (twoGridSubgrid 8) *ᵥ yS 2)) r =
          ((8 : ℂ) ^ 2)⁻¹ * (dftOmega 8) ^ (-(2 * (r.2 : ℤ))) := by
        rw [hpy2, Matrix.mulVec, dotProduct, Finset.sum_eq_single q02
          (fun ν _ hν ↦ by simp [hν]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp only [↓reduceIte, mul_one, centeredIDFT2D_apply, q02, x8_0, x8_2]
        congr 2; ring
      have hstar2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
      have ht0 : star (sTil 0 r) *
          (centeredIDFT2D 8 *ᵥ (samplingProj (twoGridSubgrid 8) *ᵥ yS 0)) r =
          (2 : ℂ)⁻¹ * ((8 : ℂ) ^ 2)⁻¹ := by
        rw [hi0, hsTil_eq, hs_eval]
        simp [hf0, x0, hstar2]
      have ht2 : star (sTil 2 r) *
          (centeredIDFT2D 8 *ᵥ (samplingProj (twoGridSubgrid 8) *ᵥ yS 2)) r =
          (2 : ℂ)⁻¹ * ((8 : ℂ) ^ 2)⁻¹ * (dftOmega 8) ^ (-(r.2 : ℤ)) := by
        rw [hi2, hsTil_eq, hs_eval]
        simp only [hf2, x0, x1, zero_mul, zero_add, one_mul, star_mul, hstar2,
          star_dftOmega_zpow, neg_neg]
        have hz : (dftOmega 8) ^ (r.2 : ℤ) * (dftOmega 8) ^ (-(2 * (r.2 : ℤ))) =
            (dftOmega 8) ^ (-(r.2 : ℤ)) := by
          rw [← zpow_add₀ (dftOmega_ne_zero 8)]; congr 1; ring
        calc (dftOmega 8) ^ (r.2 : ℤ) * (2 : ℂ)⁻¹ *
              (((8 : ℂ) ^ 2)⁻¹ * (dftOmega 8) ^ (-(2 * (r.2 : ℤ))))
          _ = (2 : ℂ)⁻¹ * ((8 : ℂ) ^ 2)⁻¹ *
                ((dftOmega 8) ^ (r.2 : ℤ) * (dftOmega 8) ^ (-(2 * (r.2 : ℤ)))) := by ring
          _ = (2 : ℂ)⁻¹ * ((8 : ℂ) ^ 2)⁻¹ * (dftOmega 8) ^ (-(r.2 : ℤ)) := by rw [hz]
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.star_apply, Fin.sum_univ_four,
        hpy1, hpy3, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero]
      change 4 * (star (sTil 0 r) *
          (centeredIDFT2D 8 *ᵥ (samplingProj (twoGridSubgrid 8) *ᵥ yS 0)) r +
        star (sTil 2 r) *
          (centeredIDFT2D 8 *ᵥ (samplingProj (twoGridSubgrid 8) *ᵥ yS 2)) r) = 2 * m r
      rw [ht0, ht2]
      dsimp only [m]; ring
    funext r
    rw [alg4TwoGridSolve_def, Pi.smul_apply, smul_eq_mul]; dsimp only
    let n := ((alg4TwoGridEquiv 8 (by decide)).symm r).1
    let t := ((alg4TwoGridEquiv 8 (by decide)).symm r).2
    have hblk_eq : (alg4TwoGridBlockMatrix 8 1 sTil n *ᵥ
        fun b ↦ (32 / 17 : ℂ) * m (alg4TwoGridCoset 8 n b)) =
        alg4TwoGridBlockRHS 8 sTil yS n := by
      funext a
      rw [hblock1_eq n, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        hrhs_eq n a]
      ring
    have hdet : IsUnit (alg4TwoGridBlockMatrix 8 1 sTil n).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hblock1_unit n)
    have hinv : (alg4TwoGridBlockMatrix 8 1 sTil n)⁻¹ *ᵥ alg4TwoGridBlockRHS 8 sTil yS n =
        fun b ↦ (32 / 17 : ℂ) * m (alg4TwoGridCoset 8 n b) := by
      rw [← hblk_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hcos : alg4TwoGridCoset 8 n t = r := by
      change (alg4TwoGridEquiv 8 (by decide)) ((alg4TwoGridEquiv 8 (by decide)).symm r) = r
      exact Equiv.apply_symm_apply _ r
    rw [congrFun hinv t, hcos]
  have halg_ne : alg4TwoGridSolve 8 (by decide) 1 sTil yP ≠ 0 := by
    rw [halg_formula (Finset.subset_union_right : ΛACS ⊆ ΛP)]
    intro h0
    have hp0 := congrFun h0 p
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, m, p, neg_zero, zpow_zero] at hp0
    norm_num at hp0
  have hsolves : senseRegMatrix 1 (twoGridSubgrid 8) sTil *ᵥ
      alg4TwoGridSolve 8 (by decide) 1 sTil yP = senseRHS (twoGridSubgrid 8) sTil yP :=
    (alg4TwoGridSolve_solves_riesig (by decide : 4 ∣ 8) 1 sTil yP hblock1_unit).2.1
  have hfail_set : ∀ {S : Finset (Grid2D 8)}, ΛACS ⊆ S →
      let yS : Fin 4 → Grid2D 8 → ℂ := fun j ↦ samplingProj S *ᵥ y j
      senseRegMatrix 1 S sTil *ᵥ alg4TwoGridSolve 8 (by decide) 1 sTil yS ≠
        senseRHS S sTil yS := by
    intro S hS yS
    have hyS_eq : ∀ j : Fin 4, yS j = y j := fun j ↦ hproj_eq_y hS j
    have halg_eq : alg4TwoGridSolve 8 (by decide) 1 sTil yS = (32 / 17 : ℂ) • m :=
      halg_formula hS
    have hnorm_mul : senseNormalMatrix S sTil *ᵥ alg4TwoGridSolve 8 (by decide) 1 sTil yS =
        (16 / 17 : ℂ) • senseRHS S sTil yS := by
      rw [halg_eq, senseNormalMatrix_mulVec, senseRHS_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoil : senseCoilMatrix S (sTil j) *ᵥ ((32 / 17 : ℂ) • m) =
          (16 / 17 : ℂ) • (samplingProj S *ᵥ yS j) := by
        rw [senseCoilMatrix_mulVec]
        have hsj : sTil j * ((32 / 17 : ℂ) • m) = (16 / 17 : ℂ) • (m * s j) := by
          funext n; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hsTil_eq]; ring
        rw [hsj, Matrix.mulVec_smul, Matrix.mulVec_smul, ← kSpaceData_def]
        change (16 / 17 : ℂ) • (samplingProj S *ᵥ y j) = (16 / 17 : ℂ) • (samplingProj S *ᵥ yS j)
        rw [hyS_eq j]
      rw [hcoil, Matrix.mulVec_smul]
    have hrhs_val : senseRHS S sTil yS = (128 : ℂ) • m := by
      rw [senseRHS_eq_smul_sum_idft]
      have hidft : ∀ j : Fin 4,
          star (sTil j) * (centeredIDFT2D 8 *ᵥ (samplingProj S *ᵥ yS j)) =
            (2 : ℂ)⁻¹ • m := fun j ↦ by
        rw [hyS_eq j, hproj_eq_y hS j, centeredIDFT2D_kSpaceData]
        funext n
        simp only [Pi.mul_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, hsTil_eq,
          hs_eval, star_mul, star_dftOmega_zpow, neg_neg]
        have hstar2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
        have hss : (dftOmega 8) ^
              (((freq j).1 : ℤ) * (n.1 : ℤ) + ((freq j).2 : ℤ) * (n.2 : ℤ)) *
            (dftOmega 8) ^
              (-(((freq j).1 : ℤ) * (n.1 : ℤ) + ((freq j).2 : ℤ) * (n.2 : ℤ))) = 1 := by
          rw [← zpow_add₀ (dftOmega_ne_zero 8), add_neg_cancel, zpow_zero]
        rw [hstar2]
        calc (dftOmega 8) ^ (((freq j).1 : ℤ) * (n.1 : ℤ) + ((freq j).2 : ℤ) * (n.2 : ℤ)) *
              (2 : ℂ)⁻¹ * (m n * (dftOmega 8) ^
                (-(((freq j).1 : ℤ) * (n.1 : ℤ) + ((freq j).2 : ℤ) * (n.2 : ℤ))))
          _ = (2 : ℂ)⁻¹ * m n * ((dftOmega 8) ^
                (((freq j).1 : ℤ) * (n.1 : ℤ) + ((freq j).2 : ℤ) * (n.2 : ℤ)) *
                (dftOmega 8) ^
                  (-(((freq j).1 : ℤ) * (n.1 : ℤ) + ((freq j).2 : ℤ) * (n.2 : ℤ)))) := by ring
          _ = (2 : ℂ)⁻¹ * m n := by rw [hss, mul_one]
      simp_rw [hidft, Finset.sum_const, Finset.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ 4, smul_smul, smul_smul]
      norm_num
    intro heq
    have hp := congrFun heq p
    rw [senseRegMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hnorm_mul, halg_eq, hrhs_val] at hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m, p, neg_zero, zpow_zero,
      Complex.ofReal_one, one_mul] at hp
    norm_num at hp
  exact ⟨le_rfl, le_rfl, hsub_acs, hne_univ, hsTil_norm, hblock0_unit, hblock1_unit,
    hnot_unit_acs, hunit_P, hreg_acs, hreg_P, hnotdvd, htwo0, hunion_ne, halg_ne, hsolves,
    hfail_set le_rfl, hfail_set (Finset.subset_union_right : ΛACS ⊆ ΛP)⟩

end TwoGridCounterexample

end Papers.arxiv_2403_12611
