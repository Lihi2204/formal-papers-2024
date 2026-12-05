module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03423.GaborZak

/-!
# Zak-Transform Characterization of Multi-window Gabor Frames

Formalization of Theorem 2 and the frame part of the Section 3 Remark from Khachiaa
(`arXiv:2409.03423`).

## Main declarations

- `re_dotProduct_star_sum_conjTranspose_mul_self`: quadratic-form identity
  `Re ⟨(∑_l Z_{g_l}(j, θ)^* Z_{g_l}(j, θ)) x, x⟩ = ∑_l ∑_r ‖(Z_{g_l}(j, θ) x)_r‖^2`.
- `zakGramian_sandwich_fin_div_iff_fin`: periodicity equivalence `(2) ↔ (3)` of Theorem 2
  between `j ∈ Fin (M / q)` and `j ∈ Fin M`.
- `isHilbertFrame_gaborSystem_iff`: **Theorem 2** (`khachiaa.tex` `\label{prop3.6}`),
  characterizing when `𝒢(g, L, M, N)` is a frame for `ℓ²(𝕊)` with bounds `0 < A ≤ B` by the
  operator sandwich `(A / M) 𝒦(j) ≤ ∑_l Z_{g_l}(j, θ)^* Z_{g_l}(j, θ) ≤ (B / M) 𝒦(j)` for all
  `j ∈ Fin (M / q)` and a.e. `θ ∈ [0, 1)` (equivalently for all `j ∈ Fin M` and a.e.
  `θ ∈ [0, 1)`).
- `isHilbertFrame_gaborSystem_univ_iff`: specialization of Theorem 2 to `𝕊 = ℤ`
  (Section 3 Remark, lines 568–577), where `𝒦(j) = I_p`.

## Source correspondence

From `khachiaa.tex`:
- Section 3, Theorem 2 / `\label{prop3.6}` (lines 376–565): `isHilbertFrame_gaborSystem_iff`.
- Section 3, unlabelled Remark (lines 568–577): `isHilbertFrame_gaborSystem_univ_iff`.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix lp

namespace Papers.arxiv_2409_03423

/-- Quadratic-form identity for the Zak Gramian:
`Re ⟨(∑_l Z_{g_l}(j, θ)^* Z_{g_l}(j, θ)) x, x⟩ = ∑_l ∑_r ‖(Z_{g_l}(j, θ) x)_r‖^2`. -/
theorem re_dotProduct_star_sum_conjTranspose_mul_self {L M N p q : ℕ} (hM : 0 < M) (hp : 0 < p)
    (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) (θ : ℝ) (x : Fin p → ℂ) :
    ((star x) ⬝ᵥ
      (∑ l : Fin L, (zakMatrixF M N p q hM hp (g l) j θ)ᴴ *
        zakMatrixF M N p q hM hp (g l) j θ).mulVec x).re =
      ∑ l : Fin L, ∑ r : Fin q, ‖(zakMatrixF M N p q hM hp (g l) j θ).mulVec x r‖ ^ 2 := by
  have hterm : ∀ l : Fin L,
      ((star x) ⬝ᵥ ((zakMatrixF M N p q hM hp (g l) j θ)ᴴ *
        zakMatrixF M N p q hM hp (g l) j θ).mulVec x) =
      ∑ r : Fin q,
        (((zakMatrixF M N p q hM hp (g l) j θ).mulVec x r) *
          star ((zakMatrixF M N p q hM hp (g l) j θ).mulVec x r)) := by
    intro l
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext k₁
      rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs =>
      arg 2
      ext r
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [star_mul, Pi.star_apply]
    ring
  simp_rw [Matrix.sum_mulVec, dotProduct_sum, hterm, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Equivalence of the Zak Gramian operator sandwich over `j ∈ Fin (M / q)` and over
`j ∈ Fin M` (`khachiaa.tex` Theorem 2 `(2) ↔ (3)`). -/
theorem zakGramian_sandwich_fin_div_iff_fin {L M N p q : ℕ} (hM : 0 < M)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (A B : ℝ) :
    (∀ j : Fin (M / q),
      ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        ∀ x : Fin p → ℂ,
          (A / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re ≤
            ∑ l : Fin L, ∑ r : Fin q,
              ‖(zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec x r‖ ^ 2 ∧
          ∑ l : Fin L, ∑ r : Fin q,
            ‖(zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec x r‖ ^ 2 ≤
            (B / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re) ↔
    (∀ j : Fin M,
      ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        ∀ x : Fin p → ℂ,
          (A / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re ≤
            ∑ l : Fin L, ∑ r : Fin q,
              ‖(zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec x r‖ ^ 2 ∧
          ∑ l : Fin L, ∑ r : Fin q,
            ‖(zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec x r‖ ^ 2 ≤
            (B / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re) := by
  refine ⟨fun h2 j ↦ ?_, fun h3 (j : Fin (M / q)) ↦ ?_⟩
  · obtain ⟨⟨j', r', k', ℓ'⟩, hj_eq, _⟩ :=
      existsUnique_decomp_param hM hp hq hcop hratio (j : ℤ)
    dsimp only at hj_eq
    have hpM_z : ((p * M : ℕ) : ℤ) = (q : ℤ) * (N : ℤ) :=
      by exact_mod_cast (show p * M = q * N by linarith)
    let σ : Equiv.Perm (Fin p) :=
      { toFun := fun k ↦ ⟨(k.1 + k'.1) % p, Nat.mod_lt _ hp⟩
        invFun := fun k ↦ ⟨(k.1 + p - k'.1) % p, Nat.mod_lt _ hp⟩
        left_inv := fun k ↦ by
          ext; dsimp only
          have h1 := k.isLt; have h2' := k'.isLt
          by_cases hk : k.1 + k'.1 < p
          · have hsub : k.1 + k'.1 + p - k'.1 = k.1 + p := by omega
            rw [Nat.mod_eq_of_lt hk, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
          · have hge : p ≤ k.1 + k'.1 := Nat.not_lt.mp hk
            have hmod : (k.1 + k'.1) % p = k.1 + k'.1 - p := by
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
            have hsub : k.1 + k'.1 - p + p - k'.1 = k.1 := by omega
            rw [hmod, hsub, Nat.mod_eq_of_lt h1]
        right_inv := fun k ↦ by
          ext; dsimp only
          have h1 := k.isLt; have h2' := k'.isLt
          by_cases hk : k'.1 ≤ k.1
          · have hmod : (k.1 + p - k'.1) % p = k.1 - k'.1 := by
              have hsub : k.1 + p - k'.1 = (k.1 - k'.1) + p := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsub2 : k.1 - k'.1 + k'.1 = k.1 := by omega
            rw [hmod, hsub2, Nat.mod_eq_of_lt h1]
          · have hlt : k.1 < k'.1 := Nat.not_le.mp hk
            have hmod : (k.1 + p - k'.1) % p = k.1 + p - k'.1 := Nat.mod_eq_of_lt (by omega)
            have hsub : k.1 + p - k'.1 + k'.1 = k.1 + p := by omega
            rw [hmod, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt h1] }
    let τ : Equiv.Perm (Fin q) :=
      { toFun := fun r ↦ ⟨(r.1 + r'.1) % q, Nat.mod_lt _ hq⟩
        invFun := fun r ↦ ⟨(r.1 + q - r'.1) % q, Nat.mod_lt _ hq⟩
        left_inv := fun r ↦ by
          ext; dsimp only
          have h1 := r.isLt; have h2' := r'.isLt
          by_cases hr : r.1 + r'.1 < q
          · have hsub : r.1 + r'.1 + q - r'.1 = r.1 + q := by omega
            rw [Nat.mod_eq_of_lt hr, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
          · have hge : q ≤ r.1 + r'.1 := Nat.not_lt.mp hr
            have hmod : (r.1 + r'.1) % q = r.1 + r'.1 - q := by
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
            have hsub : r.1 + r'.1 - q + q - r'.1 = r.1 := by omega
            rw [hmod, hsub, Nat.mod_eq_of_lt h1]
        right_inv := fun r ↦ by
          ext; dsimp only
          have h1 := r.isLt; have h2' := r'.isLt
          by_cases hr : r'.1 ≤ r.1
          · have hmod : (r.1 + q - r'.1) % q = r.1 - r'.1 := by
              have hsub : r.1 + q - r'.1 = (r.1 - r'.1) + q := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsub2 : r.1 - r'.1 + r'.1 = r.1 := by omega
            rw [hmod, hsub2, Nat.mod_eq_of_lt h1]
          · have hlt : r.1 < r'.1 := Nat.not_le.mp hr
            have hmod : (r.1 + q - r'.1) % q = r.1 + q - r'.1 := Nat.mod_eq_of_lt (by omega)
            have hsub : r.1 + q - r'.1 + r'.1 = r.1 + q := by omega
            rw [hmod, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt h1] }
    filter_upwards [h2 j'] with θ hθ x
    let y : Fin p → ℂ := fun t ↦
      unitExp (-((((σ.symm t).1 + k'.1) / p : ℕ) : ℝ) * θ) * x (σ.symm t)
    have hK_eq : (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re =
        (star y ⬝ᵥ (projMatrixK S M p (j' : ℤ)).mulVec y).re := by
      rw [re_dotProduct_star_projMatrixK_self, re_dotProduct_star_projMatrixK_self]
      have hk_iff : ∀ k : Fin p, σ k ∈ indexSetK S M p (j' : ℤ) ↔ k ∈ indexSetK S M p (j : ℤ) := by
        intro k
        rw [mem_indexSetK_iff, mem_indexSetK_iff]
        let qk : ℤ := (((k.1 + k'.1) / p : ℕ) : ℤ)
        have hk_div : (k : ℤ) + (k' : ℤ) = (σ k : ℤ) + qk * (p : ℤ) := by
          have h := Nat.mod_add_div (k.1 + k'.1) p
          have hz : (((k.1 + k'.1) % p : ℕ) : ℤ) + (p : ℤ) * (((k.1 + k'.1) / p : ℕ) : ℤ) =
              ((k.1 : ℕ) : ℤ) + ((k'.1 : ℕ) : ℤ) := by exact_mod_cast h
          change ((k.1 : ℕ) : ℤ) + ((k'.1 : ℕ) : ℤ) =
            (((k.1 + k'.1) % p : ℕ) : ℤ) + (((k.1 + k'.1) / p : ℕ) : ℤ) * (p : ℤ)
          linarith
        have hrel : (j : ℤ) + (k : ℤ) * (M : ℤ) =
            ((j' : ℤ) + (σ k : ℤ) * (M : ℤ)) + (-(r' : ℤ) + (ℓ' + qk) * (q : ℤ)) * (N : ℤ) := by
          calc (j : ℤ) + (k : ℤ) * (M : ℤ)
              = (j' : ℤ) + ((k : ℤ) + (k' : ℤ)) * (M : ℤ) - (r' : ℤ) * (N : ℤ) +
                  ℓ' * (q : ℤ) * (N : ℤ) := by rw [hj_eq]; ring
            _ = (j' : ℤ) + ((σ k : ℤ) + qk * (p : ℤ)) * (M : ℤ) - (r' : ℤ) * (N : ℤ) +
                  ℓ' * (q : ℤ) * (N : ℤ) := by rw [hk_div]
            _ = ((j' : ℤ) + (σ k : ℤ) * (M : ℤ)) + qk * ((p * M : ℕ) : ℤ) +
                  (-(r' : ℤ) + ℓ' * (q : ℤ)) * (N : ℤ) := by push_cast; ring
            _ = ((j' : ℤ) + (σ k : ℤ) * (M : ℤ)) +
                  (-(r' : ℤ) + (ℓ' + qk) * (q : ℤ)) * (N : ℤ) := by rw [hpM_z]; ring
        rw [hrel]
        exact (hS.mem_add_int_mul_iff _ _).symm
      refine Finset.sum_bij (fun k _ ↦ σ k) (fun k hk ↦ (hk_iff k).mpr hk)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun k' hk' ↦ ⟨σ.symm k', (hk_iff (σ.symm k')).mp (by simpa using hk'), by simp⟩)
        (fun k _ ↦ ?_)
      dsimp only [y]
      rw [σ.symm_apply_apply, norm_mul, norm_unitExp, one_mul]
    have hZ_eq : (∑ l : Fin L, ∑ r : Fin q,
          ‖(zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec x r‖ ^ 2) =
        ∑ l : Fin L, ∑ r : Fin q,
          ‖(zakMatrixF M N p q hM hp (g l) (j' : ℤ) θ).mulVec y r‖ ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Equiv.sum_comp τ (fun r ↦
        ‖(zakMatrixF M N p q hM hp (g l) (j' : ℤ) θ).mulVec y r‖ ^ 2)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      let qr : ℤ := (((r.1 + r'.1) / q : ℕ) : ℤ)
      have hr_div : (r : ℤ) + (r' : ℤ) = (τ r : ℤ) + qr * (q : ℤ) := by
        have h := Nat.mod_add_div (r.1 + r'.1) q
        have hz : (((r.1 + r'.1) % q : ℕ) : ℤ) + (q : ℤ) * (((r.1 + r'.1) / q : ℕ) : ℤ) =
            ((r.1 : ℕ) : ℤ) + ((r'.1 : ℕ) : ℤ) := by exact_mod_cast h
        change ((r.1 : ℕ) : ℤ) + ((r'.1 : ℕ) : ℤ) =
          (((r.1 + r'.1) % q : ℕ) : ℤ) + (((r.1 + r'.1) / q : ℕ) : ℤ) * (q : ℤ)
        linarith
      have hvec_r : (zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec x r =
          unitExp (-((ℓ' - qr : ℤ) : ℝ) * θ) *
            (zakMatrixF M N p q hM hp (g l) (j' : ℤ) θ).mulVec y (τ r) := by
        simp only [Matrix.mulVec, dotProduct, zakMatrixF_apply, Finset.mul_sum]
        rw [← Equiv.sum_comp σ (fun k ↦
          unitExp (-((ℓ' - qr : ℤ) : ℝ) * θ) *
            (zakFun (p * M) (mul_pos hp hM) (g l)
              ((j' : ℤ) + (k : ℤ) * (M : ℤ) - (τ r : ℤ) * (N : ℤ)) θ * y k))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        let qk : ℤ := (((k.1 + k'.1) / p : ℕ) : ℤ)
        have hk_div : (k : ℤ) + (k' : ℤ) = (σ k : ℤ) + qk * (p : ℤ) := by
          have h := Nat.mod_add_div (k.1 + k'.1) p
          have hz : (((k.1 + k'.1) % p : ℕ) : ℤ) + (p : ℤ) * (((k.1 + k'.1) / p : ℕ) : ℤ) =
              ((k.1 : ℕ) : ℤ) + ((k'.1 : ℕ) : ℤ) := by exact_mod_cast h
          change ((k.1 : ℕ) : ℤ) + ((k'.1 : ℕ) : ℤ) =
            (((k.1 + k'.1) % p : ℕ) : ℤ) + (((k.1 + k'.1) / p : ℕ) : ℤ) * (p : ℤ)
          linarith
        have harg : (j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ) =
            ((j' : ℤ) + (σ k : ℤ) * (M : ℤ) - (τ r : ℤ) * (N : ℤ)) +
              (ℓ' - qr + qk) * ((p * M : ℕ) : ℤ) := by
          calc (j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)
              = (j' : ℤ) + ((k : ℤ) + (k' : ℤ)) * (M : ℤ) - ((r : ℤ) + (r' : ℤ)) * (N : ℤ) +
                  ℓ' * (q : ℤ) * (N : ℤ) := by rw [hj_eq]; ring
            _ = (j' : ℤ) + ((σ k : ℤ) + qk * (p : ℤ)) * (M : ℤ) -
                  ((τ r : ℤ) + qr * (q : ℤ)) * (N : ℤ) + ℓ' * (q : ℤ) * (N : ℤ) := by
                rw [hk_div, hr_div]
            _ = ((j' : ℤ) + (σ k : ℤ) * (M : ℤ) - (τ r : ℤ) * (N : ℤ)) +
                  qk * ((p * M : ℕ) : ℤ) + (ℓ' - qr) * ((q : ℤ) * (N : ℤ)) := by
                push_cast; ring
            _ = ((j' : ℤ) + (σ k : ℤ) * (M : ℤ) - (τ r : ℤ) * (N : ℤ)) +
                  (ℓ' - qr + qk) * ((p * M : ℕ) : ℤ) := by rw [← hpM_z]; ring
        rw [harg, zakFun_quasiPeriodic]
        dsimp only [y]
        rw [σ.symm_apply_apply]
        calc unitExp (-((ℓ' - qr + qk : ℤ) : ℝ) * θ) *
              zakFun (p * M) (mul_pos hp hM) (g l)
                ((j' : ℤ) + (σ k : ℤ) * (M : ℤ) - (τ r : ℤ) * (N : ℤ)) θ * x k
            = (unitExp (-((ℓ' - qr : ℤ) : ℝ) * θ) *
                unitExp (-((((k.1 + k'.1) / p : ℕ) : ℝ)) * θ)) *
              (zakFun (p * M) (mul_pos hp hM) (g l)
                ((j' : ℤ) + (σ k : ℤ) * (M : ℤ) - (τ r : ℤ) * (N : ℤ)) θ * x k) := by
              have hexp : -((ℓ' - qr + qk : ℤ) : ℝ) * θ =
                  -((ℓ' - qr : ℤ) : ℝ) * θ + -((((k.1 + k'.1) / p : ℕ) : ℝ)) * θ := by
                have hqk : (qk : ℝ) = (((k.1 + k'.1) / p : ℕ) : ℝ) := rfl
                rw [Int.cast_add, Int.cast_sub, hqk]
                ring
              rw [← unitExp_add, hexp, mul_assoc]
          _ = unitExp (-((ℓ' - qr : ℤ) : ℝ) * θ) *
              (zakFun (p * M) (mul_pos hp hM) (g l)
                ((j' : ℤ) + (σ k : ℤ) * (M : ℤ) - (τ r : ℤ) * (N : ℤ)) θ *
                (unitExp (-((((k.1 + k'.1) / p : ℕ) : ℝ)) * θ) * x k)) := by
              rw [mul_assoc]
              congr 1
              rw [← mul_assoc, mul_comm (unitExp _), mul_assoc]
      rw [hvec_r, norm_mul, norm_unitExp, one_mul]
    rw [hK_eq, hZ_eq]
    exact hθ y
  · exact h3 ⟨j.1, lt_of_lt_of_le j.isLt (Nat.div_le_self M q)⟩

/-- **Theorem 2** (`khachiaa.tex` Theorem 2 / `\label{prop3.6}`):
For `g : Fin L → ℓ²(𝕊)` (with `N * q = p * M` and `gcd(p, q) = 1`) and `A, B : ℝ`, the multi-window
Gabor system `𝒢(g, L, M, N)` is a frame for `ℓ²(𝕊)` with frame bounds `0 < A ≤ B` if and only if
`(A / M) 𝒦(j) ≤ ∑_l Z_{g_l}(j, θ)^* Z_{g_l}(j, θ) ≤ (B / M) 𝒦(j)` in quadratic form for all
`j ∈ Fin (M / q)` and a.e. `θ ∈ [0, 1)`, equivalently for all `j ∈ Fin M` and a.e. `θ ∈ [0, 1)`. -/
theorem isHilbertFrame_gaborSystem_iff {L M N p q : ℕ} (hM : 0 < M)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) (g : Fin L → l2Subspace S) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hS) A B ↔
      (0 < A ∧ A ≤ B ∧
        ∀ j : Fin (M / q),
          ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
            ∀ x : Fin p → ℂ,
              (A / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re ≤
                ∑ l : Fin L, ∑ r : Fin q,
                  ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 ∧
              ∑ l : Fin L, ∑ r : Fin q,
                ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 ≤
                (B / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re) ∧
      (0 < A ∧ A ≤ B ∧
        ∀ j : Fin M,
          ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
            ∀ x : Fin p → ℂ,
              (A / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re ≤
                ∑ l : Fin L, ∑ r : Fin q,
                  ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 ∧
              ∑ l : Fin L, ∑ r : Fin q,
                ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 ≤
                (B / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re) := by
  have h23 := zakGramian_sandwich_fin_div_iff_fin hM hp hq hcop hratio hS (fun l ↦ (g l).1) A B
  refine ⟨fun hframe ↦ ?_, fun ⟨⟨hA, hAB, h2⟩, _⟩ ↦ ?_⟩
  · rw [isHilbertFrame_gaborSystem_iff_integral_boundedZak hM hp hq hratio hS g A B] at hframe
    obtain ⟨hA, hAB, hΔ⟩ := hframe
    have h3 : ∀ j : Fin M,
        ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          ∀ x : Fin p → ℂ,
            (A / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re ≤
              ∑ l : Fin L, ∑ r : Fin q,
                ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 ∧
            ∑ l : Fin L, ∑ r : Fin q,
              ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 ≤
              (B / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re := by
      intro j
      have hfixed : ∀ x : Fin p → ℂ,
          ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
            (A / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re ≤
              ∑ l : Fin L, ∑ r : Fin q,
                ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 ∧
            ∑ l : Fin L, ∑ r : Fin q,
              ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 ≤
              (B / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re := by
        intro x
        let φ : ℝ → ℝ := fun θ ↦ ∑ l : Fin L, ∑ r : Fin q,
          ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2
        let c₁ : ℝ := (A / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re
        let c₂ : ℝ := (B / (M : ℝ)) * (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re
        have hpM_pos : 0 < p * M := mul_pos hp hM
        have hφ_meas : Measurable φ := by
          refine Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _ fun r _ ↦ ?_
          refine (continuous_norm.measurable.comp ?_).pow_const 2
          change Measurable fun θ : ℝ ↦ ∑ k : Fin p,
            zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ r k * x k
          exact Finset.measurable_sum _ fun k _ ↦
            (measurable_zakFun (p * M) hpM_pos (g l).1 _).mul measurable_const
        have hφ_int : IntegrableOn φ (Set.Ico (0 : ℝ) 1) volume := by
          refine integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun r _ ↦ ?_
          have hvec_mem : MemLp (fun θ : ℝ ↦
              (zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r) 2
              ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
            change MemLp (fun θ : ℝ ↦ ∑ k : Fin p,
              zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ r k * x k) 2
              ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
            refine Finset.induction_on Finset.univ (by simp) fun k s _ ih ↦ ?_
            simp_rw [Finset.sum_insert ‹k ∉ s›]
            refine MemLp.add ?_ ih
            have hg_mem := memLp_lift_circleLp
              (zakSlice (p * M) hpM_pos (g l).1
                ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)))
            have hg_fun : MemLp (fun θ : ℝ ↦
                zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ r k) 2
                ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
              refine hg_mem.ae_eq ?_
              filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos (g l).1
                ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ))] with θ hθ
              simp only [zakMatrixF_apply, hθ]
            simpa [smul_eq_mul, mul_comm] using hg_fun.const_mul (x k)
          have h2' : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
          have hi := hvec_mem.integrable_norm_rpow (by norm_num) (by norm_num)
          rw [h2'] at hi
          exact hi.congr (ae_of_all _ fun θ ↦ Real.rpow_two _)
        have hset_int : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ico (0 : ℝ) 1 →
            c₁ * (volume E).toReal ≤ (∫ θ in E, φ θ) ∧
              (∫ θ in E, φ θ) ≤ c₂ * (volume E).toReal := by
          intro E hE hEsub
          let Ψ : Fin (p * M) → ℝ → ℂ := fun s θ ↦
            if hmod : (s : ℕ) % M = (j : ℕ) then
              if ((⟨(s : ℕ) / M, (Nat.div_lt_iff_lt_mul hM).mpr
                  (by simpa [Nat.mul_comm] using s.isLt)⟩ : Fin p) ∈
                  indexSetK S M p (j : ℤ)) then
                star (x ⟨(s : ℕ) / M, (Nat.div_lt_iff_lt_mul hM).mpr
                  (by simpa [Nat.mul_comm] using s.isLt)⟩) *
                  star (E.indicator (1 : ℝ → ℂ) θ)
              else 0
            else 0
          have hΨm : ∀ s : Fin (p * M), Measurable (Ψ s) := by
            intro s
            dsimp only [Ψ]
            split_ifs
            · exact Measurable.const_mul
                (continuous_star.measurable.comp (measurable_const.indicator hE)) _
            · exact measurable_const
            · exact measurable_const
          have hΨL2 : ∀ s : Fin (p * M),
              MemLp (Ψ s) 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
            intro s
            refine MemLp.of_bound (hΨm s).aestronglyMeasurable
              ‖x ⟨(s : ℕ) / M, (Nat.div_lt_iff_lt_mul hM).mpr
                (by simpa [Nat.mul_comm] using s.isLt)⟩‖
              (ae_of_all _ fun θ ↦ ?_)
            dsimp only [Ψ]
            split_ifs
            · rw [norm_mul, norm_star, norm_star]
              have h1 : ‖E.indicator (1 : ℝ → ℂ) θ‖ ≤ 1 := by
                by_cases hθ : θ ∈ E <;> simp [hθ]
              exact mul_le_of_le_one_right (norm_nonneg _) h1
            · simp
            · simp
          have hΨS : ∀ s : Fin (p * M), s ∉ periodSection (p * M) S →
              ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), Ψ s θ = 0 := by
            intro s hs_not
            refine ae_of_all _ fun θ ↦ ?_
            dsimp only [Ψ]
            split_ifs with hmod hk
            · exfalso
              rw [mem_periodSection_iff] at hs_not
              apply hs_not
              rw [mem_indexSetK_iff] at hk
              have hs_decomp : (s : ℤ) = (j : ℤ) +
                  (((s : ℕ) / M : ℕ) : ℤ) * (M : ℤ) := by
                have hdiv := Nat.mod_add_div (s : ℕ) M
                have hz : (((s : ℕ) % M : ℕ) : ℤ) + (M : ℤ) * (((s : ℕ) / M : ℕ) : ℤ) =
                    (s : ℤ) := by exact_mod_cast hdiv
                rw [hmod] at hz
                linarith
              rw [hs_decomp]
              exact hk
            · rfl
            · rfl
          obtain ⟨f, hf, _⟩ := exists_unique_l2Subspace_of_zakData hpM_pos
            (hS.of_dvd ⟨q, hratio.symm⟩) Ψ hΨm hΨL2 hΨS
          have hf_bdd : isBoundedZak M p hM hp f.1 :=
            ⟨∑ k : Fin p, ‖x k‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun s ↦ by
              filter_upwards [hf s] with θ hfs
              rw [hfs]
              dsimp only [Ψ]
              split_ifs
              · rw [norm_mul, norm_star, norm_star]
                have h1 : ‖E.indicator (1 : ℝ → ℂ) θ‖ ≤ 1 := by
                  by_cases hθ : θ ∈ E <;> simp [hθ]
                refine (mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_
                exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
              · simp [Finset.sum_nonneg fun _ _ ↦ norm_nonneg _]
              · simp [Finset.sum_nonneg fun _ _ ↦ norm_nonneg _]⟩
          obtain ⟨hlow, hup⟩ := hΔ f hf_bdd
          have hcol_eval : ∀ (j' : Fin M),
              ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
                zakColVec M p hM hp f.1 (j' : ℤ) θ =
                  if j' = j then
                    fun k : Fin p ↦
                      (if k ∈ indexSetK S M p (j : ℤ) then x k else 0) *
                        E.indicator (1 : ℝ → ℂ) θ
                  else 0 := by
            intro j'
            have hall_k : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
                ∀ k : Fin p, zakColVec M p hM hp f.1 (j' : ℤ) θ k =
                  if j' = j then
                    (if k ∈ indexSetK S M p (j : ℤ) then x k else 0) *
                      E.indicator (1 : ℝ → ℂ) θ
                  else 0 := by
              rw [ae_all_iff]
              intro k
              let s : Fin (p * M) := ⟨(j' : ℕ) + (k : ℕ) * M, by
                have hj' := j'.isLt
                have hk : (k : ℕ) + 1 ≤ p := k.isLt
                have hmul : ((k : ℕ) + 1) * M ≤ p * M := Nat.mul_le_mul_right M hk
                linarith⟩
              filter_upwards [hf s] with θ hfs
              rw [zakColVec_apply]
              have hs_val : (s : ℤ) = (j' : ℤ) + (k : ℤ) * (M : ℤ) := by
                dsimp only [s]; push_cast; ring
              rw [← hs_val, hfs]
              have hs_mod : (s : ℕ) % M = (j' : ℕ) := by
                dsimp only [s]
                rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.isLt]
              have hs_div : (s : ℕ) / M = (k : ℕ) := by
                dsimp only [s]
                rw [Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt j'.isLt, zero_add]
              dsimp only [Ψ]
              by_cases hj' : j' = j
              · subst hj'
                simp only [hs_mod, ↓reduceDIte, ↓reduceIte]
                have hk_eq : (⟨(s : ℕ) / M, (Nat.div_lt_iff_lt_mul hM).mpr
                    (by simpa [Nat.mul_comm] using s.isLt)⟩ : Fin p) = k := Fin.ext hs_div
                rw [hk_eq]
                split_ifs with hk
                · simp
                · simp
              · have hmod_ne : (s : ℕ) % M ≠ (j : ℕ) := fun h ↦
                  hj' (Fin.ext (hs_mod.symm.trans h))
                simp [hmod_ne, hj']
            filter_upwards [hall_k] with θ hθ
            ext k
            rw [hθ k]
            split_ifs with h1 h2
            · simp [h2]
            · simp [h2]
            · simp
          have hnorm_f : (∑ j' : Fin M,
              ∫ θ in Set.Ico (0 : ℝ) 1, ∑ k : Fin p, ‖zakColVec M p hM hp f.1 j' θ k‖ ^ 2) =
              (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re * (volume E).toReal := by
            rw [Finset.sum_eq_single j]
            · have hint_congr : (∫ θ in Set.Ico (0 : ℝ) 1,
                  ∑ k : Fin p, ‖zakColVec M p hM hp f.1 (j : ℤ) θ k‖ ^ 2) =
                  ∫ θ in Set.Ico (0 : ℝ) 1,
                    (star x ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec x).re *
                      E.indicator (1 : ℝ → ℝ) θ := by
                refine integral_congr_ae ?_
                filter_upwards [hcol_eval j] with θ hθ
                rw [hθ]
                simp only [↓reduceIte, re_dotProduct_star_projMatrixK_self]
                by_cases hθE : θ ∈ E
                · simp only [hθE, Set.indicator_of_mem, Pi.one_apply, mul_one]
                  rw [← Finset.sum_subset (Finset.subset_univ _)]
                  · refine Finset.sum_congr rfl fun k hk ↦ ?_
                    simp [hk]
                  · intro k _ hk
                    simp [hk]
                · simp [hθE]
              rw [hint_congr, integral_const_mul, integral_indicator_one hE, Measure.real,
                Measure.restrict_apply' measurableSet_Ico, Set.inter_eq_left.mpr hEsub]
            · intro j' _ hne
              refine integral_eq_zero_of_ae ?_
              filter_upwards [hcol_eval j'] with θ hθ
              rw [hθ]
              simp [hne]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ j))
          have hzak_g : (∑ l : Fin L, ∑ j' : Fin M,
              ∫ θ in Set.Ico (0 : ℝ) 1,
                ∑ r : Fin q, ‖(zakMatrixF M N p q hM hp (g l).1 (j' : ℤ) θ).mulVec
                  (zakColVec M p hM hp f.1 (j' : ℤ) θ) r‖ ^ 2) =
              ∫ θ in E, φ θ := by
            have hsum_j : ∀ l : Fin L, (∑ j' : Fin M,
                ∫ θ in Set.Ico (0 : ℝ) 1,
                  ∑ r : Fin q, ‖(zakMatrixF M N p q hM hp (g l).1 (j' : ℤ) θ).mulVec
                    (zakColVec M p hM hp f.1 (j' : ℤ) θ) r‖ ^ 2) =
                ∫ θ in E, ∑ r : Fin q,
                  ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 := by
              intro l
              rw [Finset.sum_eq_single j]
              · have hcongr : (fun θ : ℝ ↦ ∑ r : Fin q,
                    ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
                      (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2) =ᵐ[
                    (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)]
                    E.indicator (fun θ : ℝ ↦ ∑ r : Fin q,
                      ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2) := by
                  filter_upwards [hcol_eval j] with θ hθ
                  rw [hθ]
                  simp only [↓reduceIte]
                  by_cases hθE : θ ∈ E
                  · simp only [hθE, Set.indicator_of_mem, Pi.one_apply, mul_one]
                    have hmul_eq : (zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
                        (fun k : Fin p ↦ if k ∈ indexSetK S M p (j : ℤ) then x k else 0) =
                        (zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x := by
                      have hproj :
                          (fun k : Fin p ↦ if k ∈ indexSetK S M p (j : ℤ) then x k else 0) =
                          (projMatrixK S M p (j : ℤ)).mulVec x := by
                        ext k
                        simp only [Matrix.mulVec, dotProduct, projMatrixK_apply]
                        by_cases hk : k ∈ indexSetK S M p (j : ℤ)
                        · rw [Finset.sum_eq_single k]
                          · simp [hk]
                          · intro k' _ hne; simp [Ne.symm hne]
                          · intro hm; exact False.elim (hm (Finset.mem_univ k))
                        · rw [Finset.sum_eq_zero]
                          · simp [hk]
                          · intro k' _
                            by_cases hkk' : k' = k
                            · subst hkk'; simp [hk]
                            · simp [Ne.symm hkk']
                      rw [hproj, Matrix.mulVec_mulVec,
                        zakMatrixF_mul_projMatrixK hM hp hratio hS (g l) (j : ℤ) θ]
                    rw [hmul_eq]
                  · simp only [hθE, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
                    change ∑ r : Fin q,
                      ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec 0 r‖ ^ 2 = 0
                    simp [Matrix.mulVec_zero]
                rw [integral_congr_ae hcongr, integral_indicator hE,
                  Measure.restrict_restrict hE, Set.inter_eq_left.mpr hEsub]
              · intro j' _ hne
                refine integral_eq_zero_of_ae ?_
                filter_upwards [hcol_eval j'] with θ hθ
                rw [hθ]
                simp [hne]
              · intro hmem
                exact False.elim (hmem (Finset.mem_univ j))
            simp_rw [hsum_j]
            rw [← integral_finsetSum]
            intro l _
            refine integrable_finsetSum _ fun r _ ↦ ?_
            have h2' : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
            have hvec_mem : MemLp (fun θ : ℝ ↦
                (zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r) 2
                ((volume : Measure ℝ).restrict E) := by
              change MemLp (fun θ : ℝ ↦ ∑ k : Fin p,
                zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ r k * x k) 2
                ((volume : Measure ℝ).restrict E)
              refine Finset.induction_on Finset.univ (by simp) fun k s _ ih ↦ ?_
              simp_rw [Finset.sum_insert ‹k ∉ s›]
              refine MemLp.add ?_ ih
              have hg_mem := memLp_lift_circleLp
                (zakSlice (p * M) hpM_pos (g l).1
                  ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)))
              have hg_fun : MemLp (fun θ : ℝ ↦
                  zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ r k) 2
                  ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
                refine hg_mem.ae_eq ?_
                filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos (g l).1
                  ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ))] with θ hθ
                simp only [zakMatrixF_apply, hθ]
              have hg_E := hg_fun.mono_measure (Measure.restrict_mono hEsub le_rfl)
              simpa [smul_eq_mul, mul_comm] using hg_E.const_mul (x k)
            have hi := hvec_mem.integrable_norm_rpow (by norm_num) (by norm_num)
            rw [h2'] at hi
            exact hi.congr (ae_of_all _ fun θ ↦ Real.rpow_two _)
          rw [hnorm_f, hzak_g] at hlow hup
          dsimp only [c₁, c₂]
          exact ⟨by linarith, by linarith⟩
        rw [eventually_and]
        refine ⟨?_, ?_⟩
        · by_contra hnot
          rw [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hnot
          have hsub : {θ : ℝ | ¬ c₁ ≤ φ θ} ∩ Set.Ico (0 : ℝ) 1 ⊆
              ⋃ n : ℕ, {θ ∈ Set.Ico (0 : ℝ) 1 | φ θ ≤ c₁ - 1 / ((n : ℝ) + 1)} := by
            intro θ ⟨hlt, hico⟩
            push Not at hlt
            rw [Set.mem_iUnion]
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            refine ⟨n, hico, ?_⟩
            linarith
          have hex : ∃ n : ℕ,
              volume {θ ∈ Set.Ico (0 : ℝ) 1 | φ θ ≤ c₁ - 1 / ((n : ℝ) + 1)} ≠ 0 := by
            by_contra hall0
            push Not at hall0
            exact hnot (measure_mono_null hsub (measure_iUnion_null hall0))
          obtain ⟨n, hn_ne⟩ := hex
          let E : Set ℝ := {θ ∈ Set.Ico (0 : ℝ) 1 | φ θ ≤ c₁ - 1 / ((n : ℝ) + 1)}
          have hE_meas : MeasurableSet E :=
            measurableSet_Ico.inter (measurableSet_le hφ_meas measurable_const)
          have hE_sub : E ⊆ Set.Ico (0 : ℝ) 1 := fun _ h ↦ h.1
          have hE_fin : volume E < ⊤ :=
            (measure_mono hE_sub).trans_lt (by rw [Real.volume_Ico]; norm_num)
          have hE_pos : 0 < (volume E).toReal :=
            ENNReal.toReal_pos hn_ne hE_fin.ne
          have hlow := (hset_int E hE_meas hE_sub).1
          have hint_le : ∫ θ in E, φ θ ≤ (c₁ - 1 / ((n : ℝ) + 1)) * (volume E).toReal := by
            have h1 := setIntegral_mono_on (hφ_int.mono_set hE_sub)
              (integrableOn_const hE_fin.ne) hE_meas (fun θ hθ ↦ hθ.2)
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at h1
            exact h1
          have hstep : 0 < (1 / ((n : ℝ) + 1)) * (volume E).toReal := by positivity
          linarith
        · by_contra hnot
          rw [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hnot
          have hsub : {θ : ℝ | ¬ φ θ ≤ c₂} ∩ Set.Ico (0 : ℝ) 1 ⊆
              ⋃ n : ℕ, {θ ∈ Set.Ico (0 : ℝ) 1 | c₂ + 1 / ((n : ℝ) + 1) ≤ φ θ} := by
            intro θ ⟨hgt, hico⟩
            push Not at hgt
            rw [Set.mem_iUnion]
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
            refine ⟨n, hico, ?_⟩
            linarith
          have hex : ∃ n : ℕ,
              volume {θ ∈ Set.Ico (0 : ℝ) 1 | c₂ + 1 / ((n : ℝ) + 1) ≤ φ θ} ≠ 0 := by
            by_contra hall0
            push Not at hall0
            exact hnot (measure_mono_null hsub (measure_iUnion_null hall0))
          obtain ⟨n, hn_ne⟩ := hex
          let E : Set ℝ := {θ ∈ Set.Ico (0 : ℝ) 1 | c₂ + 1 / ((n : ℝ) + 1) ≤ φ θ}
          have hE_meas : MeasurableSet E :=
            measurableSet_Ico.inter (measurableSet_le measurable_const hφ_meas)
          have hE_sub : E ⊆ Set.Ico (0 : ℝ) 1 := fun _ h ↦ h.1
          have hE_fin : volume E < ⊤ :=
            (measure_mono hE_sub).trans_lt (by rw [Real.volume_Ico]; norm_num)
          have hE_pos : 0 < (volume E).toReal :=
            ENNReal.toReal_pos hn_ne hE_fin.ne
          have hup := (hset_int E hE_meas hE_sub).2
          have hint_ge : (c₂ + 1 / ((n : ℝ) + 1)) * (volume E).toReal ≤ ∫ θ in E, φ θ := by
            have h1 := setIntegral_mono_on (integrableOn_const hE_fin.ne)
              (hφ_int.mono_set hE_sub) hE_meas (fun θ hθ ↦ hθ.2)
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at h1
            exact h1
          have hstep : 0 < (1 / ((n : ℝ) + 1)) * (volume E).toReal := by positivity
          linarith
      obtain ⟨uSeq, huDense⟩ := TopologicalSpace.exists_dense_seq (Fin p → ℂ)
      filter_upwards [ae_all_iff.mpr fun n ↦ hfixed (uSeq n)] with θ hθ x
      let lhsF : (Fin p → ℂ) → ℝ := fun y ↦
        (A / (M : ℝ)) * (star y ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec y).re
      let midF : (Fin p → ℂ) → ℝ := fun y ↦
        ∑ l : Fin L, ∑ r : Fin q,
          ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec y r‖ ^ 2
      let rhsF : (Fin p → ℂ) → ℝ := fun y ↦
        (B / (M : ℝ)) * (star y ⬝ᵥ (projMatrixK S M p (j : ℤ)).mulVec y).re
      have hlhs_cont : Continuous lhsF := by
        dsimp only [lhsF, dotProduct, Matrix.mulVec]
        fun_prop
      have hmid_cont : Continuous midF := by
        dsimp only [midF, dotProduct, Matrix.mulVec]
        fun_prop
      have hrhs_cont : Continuous rhsF := by
        dsimp only [rhsF, dotProduct, Matrix.mulVec]
        fun_prop
      have h1 : lhsF x ≤ midF x :=
        isClosed_le hlhs_cont hmid_cont |>.closure_subset_iff.mpr
          (Set.range_subset_iff.mpr fun n ↦ (hθ n).1) (huDense x)
      have h2' : midF x ≤ rhsF x :=
        isClosed_le hmid_cont hrhs_cont |>.closure_subset_iff.mpr
          (Set.range_subset_iff.mpr fun n ↦ (hθ n).2) (huDense x)
      exact ⟨h1, h2'⟩
    exact ⟨⟨hA, hAB, h23.mpr h3⟩, ⟨hA, hAB, h3⟩⟩
  · have h3 := h23.mp h2
    rw [isHilbertFrame_gaborSystem_iff_integral_boundedZak hM hp hq hratio hS g A B]
    refine ⟨hA, hAB, fun f _ ↦ ?_⟩
    have hstep : ∀ j : Fin M,
        (A / (M : ℝ)) * (∫ θ in Set.Ico (0 : ℝ) 1,
          ∑ k : Fin p, ‖zakColVec M p hM hp f.1 (j : ℤ) θ k‖ ^ 2) ≤
        (∑ l : Fin L, ∫ θ in Set.Ico (0 : ℝ) 1,
          ∑ r : Fin q, ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
            (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2) ∧
        (∑ l : Fin L, ∫ θ in Set.Ico (0 : ℝ) 1,
          ∑ r : Fin q, ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
            (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2) ≤
        (B / (M : ℝ)) * (∫ θ in Set.Ico (0 : ℝ) 1,
          ∑ k : Fin p, ‖zakColVec M p hM hp f.1 (j : ℤ) θ k‖ ^ 2) := by
      intro j
      have hpM_pos : 0 < p * M := mul_pos hp hM
      have hint_F : IntegrableOn (fun θ : ℝ ↦
          ∑ k : Fin p, ‖zakColVec M p hM hp f.1 (j : ℤ) θ k‖ ^ 2)
          (Set.Ico (0 : ℝ) 1) volume := by
        refine integrable_finsetSum _ fun k _ ↦ ?_
        have hmem := memLp_lift_circleLp
          (zakSlice (p * M) hpM_pos f.1 ((j : ℤ) + (k : ℤ) * (M : ℤ)))
        have h2' : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        have hi := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [h2'] at hi
        refine hi.congr ?_
        filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos f.1
          ((j : ℤ) + (k : ℤ) * (M : ℤ))] with θ hθ
        simp only [zakColVec_apply, hθ, norm_star, Real.rpow_two]
      have hae_ineq : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          (A / (M : ℝ)) * (∑ k : Fin p, ‖zakColVec M p hM hp f.1 (j : ℤ) θ k‖ ^ 2) ≤
            (∑ l : Fin L, ∑ r : Fin q,
              ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
                (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2) ∧
          (∑ l : Fin L, ∑ r : Fin q,
            ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2) ≤
            (B / (M : ℝ)) * (∑ k : Fin p, ‖zakColVec M p hM hp f.1 (j : ℤ) θ k‖ ^ 2) := by
        filter_upwards [h3 j] with θ hθ
        have hx := hθ (zakColVec M p hM hp f.1 (j : ℤ) θ)
        have hproj : (star (zakColVec M p hM hp f.1 (j : ℤ) θ) ⬝ᵥ
            (projMatrixK S M p (j : ℤ)).mulVec (zakColVec M p hM hp f.1 (j : ℤ) θ)).re =
            ∑ k : Fin p, ‖zakColVec M p hM hp f.1 (j : ℤ) θ k‖ ^ 2 := by
          rw [projMatrixK_mulVec_zakColVec hM hp hratio hS f (j : ℤ) θ]
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hproj] at hx
        exact hx
      have hint_mid : IntegrableOn (fun θ : ℝ ↦
          ∑ l : Fin L, ∑ r : Fin q,
            ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2)
          (Set.Ico (0 : ℝ) 1) volume := by
        have hmeas : Measurable fun θ : ℝ ↦
            ∑ l : Fin L, ∑ r : Fin q,
              ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
                (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2 := by
          refine Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _ fun r _ ↦ ?_
          refine (continuous_norm.measurable.comp ?_).pow_const 2
          change Measurable fun θ : ℝ ↦ ∑ k : Fin p,
            zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ r k *
              zakColVec M p hM hp f.1 (j : ℤ) θ k
          refine Finset.measurable_sum _ fun k _ ↦
            (measurable_zakFun (p * M) hpM_pos (g l).1 _).mul ?_
          exact continuous_star.measurable.comp (measurable_zakFun (p * M) hpM_pos f.1 _)
        refine (hint_F.const_mul (B / (M : ℝ))).mono' hmeas.aestronglyMeasurable ?_
        filter_upwards [hae_ineq] with θ ⟨_, hup⟩
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact hup
      have hint_term : ∀ l : Fin L, IntegrableOn (fun θ : ℝ ↦
          ∑ r : Fin q, ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
            (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2)
          (Set.Ico (0 : ℝ) 1) volume := by
        intro l
        have hmeas : Measurable fun θ : ℝ ↦
            ∑ r : Fin q, ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2 := by
          refine Finset.measurable_sum _ fun r _ ↦ ?_
          refine (continuous_norm.measurable.comp ?_).pow_const 2
          change Measurable fun θ : ℝ ↦ ∑ k : Fin p,
            zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ r k *
              zakColVec M p hM hp f.1 (j : ℤ) θ k
          refine Finset.measurable_sum _ fun k _ ↦
            (measurable_zakFun (p * M) hpM_pos (g l).1 _).mul ?_
          exact continuous_star.measurable.comp (measurable_zakFun (p * M) hpM_pos f.1 _)
        refine hint_mid.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.single_le_sum
          (f := fun l' : Fin L ↦ ∑ r : Fin q,
            ‖(zakMatrixF M N p q hM hp (g l').1 (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ l)
      rw [← integral_finsetSum _ fun l _ ↦ hint_term l]
      refine ⟨?_, ?_⟩
      · rw [← integral_const_mul]
        exact integral_mono_ae (hint_F.const_mul _) hint_mid
          (hae_ineq.mono fun _ h ↦ h.1)
      · rw [← integral_const_mul]
        exact integral_mono_ae hint_mid (hint_F.const_mul _)
          (hae_ineq.mono fun _ h ↦ h.2)
    have hlow_sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hstep j).1
    have hup_sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hstep j).2
    rw [← Finset.mul_sum] at hlow_sum hup_sum
    rw [Finset.sum_comm] at hlow_sum hup_sum
    exact ⟨hlow_sum, hup_sum⟩

/-- **Section 3 Remark (frame)** (`khachiaa.tex` Section 3 Remark, lines 568–577):
When `𝕊 = ℤ`, `𝒦(j) = I_p`, so `𝒢(g, L, M, N)` is a frame for `ℓ²(ℤ)` with frame bounds
`0 < A ≤ B` if and only if `(A / M) I_p ≤ ∑_l Z_{g_l}(j, θ)^* Z_{g_l}(j, θ) ≤ (B / M) I_p` for all
`j ∈ Fin (M / q)` and a.e. `θ ∈ [0, 1)`. -/
theorem isHilbertFrame_gaborSystem_univ_iff {L M N p q : ℕ} (hM : 0 < M)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    (g : Fin L → l2Subspace (Set.univ : Set ℤ)) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ
        (gaborSystem g M N
          (⟨Set.univ_nonempty, fun _ _ _ ↦ trivial⟩ : IsPeriodicSet N Set.univ)) A B ↔
      0 < A ∧ A ≤ B ∧
        ∀ j : Fin (M / q),
          ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
            ∀ x : Fin p → ℂ,
              (A / (M : ℝ)) * (star x ⬝ᵥ x).re ≤
                ∑ l : Fin L, ∑ r : Fin q,
                  ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 ∧
              ∑ l : Fin L, ∑ r : Fin q,
                ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec x r‖ ^ 2 ≤
                (B / (M : ℝ)) * (star x ⬝ᵥ x).re := by
  have hproj_univ : ∀ (j : ℤ) (x : Fin p → ℂ),
      (star x ⬝ᵥ (projMatrixK Set.univ M p j).mulVec x).re = (star x ⬝ᵥ x).re := by
    intro j x
    have hK1 : projMatrixK Set.univ M p j = 1 := by
      ext k₁ k₂
      simp [Matrix.one_apply]
    rw [hK1, Matrix.one_mulVec]
  have hUniv : IsPeriodicSet N Set.univ := ⟨Set.univ_nonempty, fun _ _ _ ↦ trivial⟩
  have h23 := zakGramian_sandwich_fin_div_iff_fin hM hp hq hcop hratio hUniv
    (fun l ↦ (g l).1) A B
  simp only [hproj_univ] at h23
  rw [isHilbertFrame_gaborSystem_iff hM hp hq hcop hratio hUniv]
  simp only [hproj_univ]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, h.2.1, h23.mp h.2.2⟩⟩

end Papers.arxiv_2409_03423
