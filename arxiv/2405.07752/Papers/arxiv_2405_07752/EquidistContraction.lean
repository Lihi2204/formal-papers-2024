module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_07752.EquidistMatrix

/-!
# Equi-Distributed General-`N` Eigenbasis Contraction for `M_N^N`

This module proves that for every `N ≥ 2`, `R > 0`, and `ν > 0`, for sufficiently large
`β > ν`, the `N`-th power `equidistJacobianM N hN R β ν ^ N` of the firing-map Jacobian is
a strict contraction in the rescaled eigenbasis norm `v ↦ ‖P_β⁻¹ v‖`, generalizing
Lemma 4.5(ii) of `arXiv:2405.07752v1` to all `N ≥ 2` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_07752

/-! ### Operator-Norm Estimates and Eigenbasis Contraction for `M_N^N` -/

private def MatBound {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : Fin N → ℝ, ‖A.mulVec v‖ ≤ B * ‖v‖

private theorem matBound_zero (N : ℕ) : MatBound (0 : Matrix (Fin N) (Fin N) ℝ) 0 :=
  ⟨le_rfl, fun _ ↦ by simp⟩

private theorem matBound_mono {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B₁ B₂ : ℝ}
    (h : MatBound A B₁) (hle : B₁ ≤ B₂) : MatBound A B₂ :=
  ⟨h.1.trans hle, fun v ↦ (h.2 v).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg v))⟩

private theorem matBound_add {N : ℕ} {A₁ A₂ : Matrix (Fin N) (Fin N) ℝ} {B₁ B₂ : ℝ}
    (h1 : MatBound A₁ B₁) (h2 : MatBound A₂ B₂) : MatBound (A₁ + A₂) (B₁ + B₂) :=
  ⟨add_nonneg h1.1 h2.1, fun v ↦ by
    rw [Matrix.add_mulVec, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h1.2 v) (h2.2 v))⟩

private theorem matBound_smul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B : ℝ} (c : ℝ)
    (h : MatBound A B) : MatBound (c • A) (|c| * B) :=
  ⟨mul_nonneg (abs_nonneg c) h.1, fun v ↦ by
    rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 v) (abs_nonneg c)⟩

private theorem matBound_mul {N : ℕ} {A₁ A₂ : Matrix (Fin N) (Fin N) ℝ} {B₁ B₂ : ℝ}
    (h1 : MatBound A₁ B₁) (h2 : MatBound A₂ B₂) : MatBound (A₁ * A₂) (B₁ * B₂) :=
  ⟨mul_nonneg h1.1 h2.1, fun v ↦ by
    rw [← Matrix.mulVec_mulVec, mul_assoc]
    exact (h1.2 (A₂.mulVec v)).trans (mul_le_mul_of_nonneg_left (h2.2 v) h1.1)⟩

private theorem matBound_pow {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B : ℝ}
    (h : MatBound A B) : ∀ k : ℕ, MatBound (A ^ k) (B ^ k)
  | 0 => ⟨by positivity, fun _ ↦ by simp⟩
  | k + 1 => by rw [pow_succ, pow_succ]; exact matBound_mul (matBound_pow h k) h

private theorem matBound_sum_range {N : ℕ} (f : ℕ → Matrix (Fin N) (Fin N) ℝ) {B : ℝ}
    (hB : 0 ≤ B) : ∀ m : ℕ, (∀ k < m, MatBound (f k) B) →
      MatBound (∑ k ∈ Finset.range m, f k) ((m : ℝ) * B)
  | 0, _ => by simpa using matBound_zero N
  | m + 1, hf => by
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_one_mul]
    exact matBound_add (matBound_sum_range f hB m fun k hk ↦ hf k (by omega))
      (hf m (Nat.lt_succ_self m))

private theorem matBound_of_entry_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hA : ∀ r c : Fin N, |A r c| ≤ b) : MatBound A ((N : ℝ) * b) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg N) hb, fun v ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r ↦ ?_
  simp only [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc
    |∑ c : Fin N, A r c * v c| ≤ ∑ c : Fin N, |A r c * v c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin N, b * ‖v‖ := Finset.sum_le_sum fun c _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hA r c) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v c)
        (abs_nonneg _) hb
    _ = (N : ℝ) * b * ‖v‖ := by simp [mul_assoc]

private theorem matBound_diagonal {N : ℕ} (d : Fin N → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hd : ∀ i : Fin N, |d i| ≤ b) : MatBound (Matrix.diagonal d) b := by
  refine ⟨hb, fun v ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hb (norm_nonneg v))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec_diagonal, abs_mul]
  exact mul_le_mul (hd i) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
    (abs_nonneg _) hb

private noncomputable def pertBoundConst (BU BV CE : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let BS := (n : ℝ) * (BU ^ n * BV * BU ^ n)
    BU ^ n * CE + BS * BV + BS * CE + pertBoundConst BU BV CE n * (BU + BV + CE)

private theorem pertBoundConst_nonneg {BU BV CE : ℝ} (hBU : 1 ≤ BU) (hBV : 0 ≤ BV)
    (hCE : 0 ≤ CE) : ∀ n : ℕ, 0 ≤ pertBoundConst BU BV CE n
  | 0 => le_rfl
  | n + 1 => by have := pertBoundConst_nonneg hBU hBV hCE n; simp only [pertBoundConst]; positivity

private theorem matBound_pow_perturbation {N : ℕ} {U V E : Matrix (Fin N) (Fin N) ℝ}
    {BU BV CE β : ℝ} (hBU : 1 ≤ BU) (hBV : 0 ≤ BV) (hCE : 0 ≤ CE) (hβ1 : 1 ≤ β)
    (hU : MatBound U BU) (hV : MatBound V BV) (hE : MatBound E (CE / β ^ 2)) :
    ∀ n : ℕ, MatBound
      ((U + ((1 / β) • V + E)) ^ n -
        (U ^ n + (1 / β) • ∑ k ∈ Finset.range n, U ^ k * V * U ^ (n - 1 - k)))
      (pertBoundConst BU BV CE n / β ^ 2)
  | 0 => by
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, smul_zero, add_zero, sub_self,
      pertBoundConst, zero_div]
    exact matBound_zero N
  | n + 1 => by
    have hβ_pos : 0 < β := by linarith
    have hβ_inv_le : 1 / β ≤ 1 := div_le_one_of_le₀ hβ1 hβ_pos.le
    have hβ2_ge : 1 ≤ β ^ 2 := by nlinarith
    have ih := matBound_pow_perturbation hBU hBV hCE hβ1 hU hV hE n
    let M := U + ((1 / β) • V + E)
    let Sn := ∑ k ∈ Finset.range n, U ^ k * V * U ^ (n - 1 - k)
    let Ssucc := ∑ k ∈ Finset.range (n + 1), U ^ k * V * U ^ (n - k)
    let Rn := M ^ n - (U ^ n + (1 / β) • Sn)
    have hSsucc : Ssucc = Sn * U + U ^ n * V := by
      dsimp [Ssucc, Sn]
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.mul_one, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]
      simp only [mul_assoc]
    have hrec : M ^ (n + 1) - (U ^ (n + 1) + (1 / β) • Ssucc) =
        U ^ n * E + (1 / β ^ 2) • (Sn * V) + (1 / β) • (Sn * E) + Rn * M := by
      have hMn : M ^ n = U ^ n + (1 / β) • Sn + Rn := by dsimp [Rn]; abel
      rw [pow_succ, hMn, hSsucc]; dsimp [M]; ext r c
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]
      ring
    have hgoal : M ^ (n + 1) - (U ^ (n + 1) + (1 / β) • ∑ k ∈ Finset.range (n + 1),
        U ^ k * V * U ^ (n + 1 - 1 - k)) =
        U ^ n * E + (1 / β ^ 2) • (Sn * V) + (1 / β) • (Sn * E) + Rn * M := by
      simpa only [Nat.add_sub_cancel] using hrec
    change MatBound (M ^ (n + 1) - (U ^ (n + 1) + (1 / β) • ∑ k ∈ Finset.range (n + 1),
        U ^ k * V * U ^ (n + 1 - 1 - k))) _
    rw [hgoal]
    let BS := (n : ℝ) * (BU ^ n * BV * BU ^ n)
    have hSn : MatBound Sn BS := by
      refine matBound_sum_range _ (by positivity) n fun k hk ↦ ?_
      have hk1 : BU ^ k ≤ BU ^ n := pow_le_pow_right₀ hBU (by omega)
      have hk2 : BU ^ (n - 1 - k) ≤ BU ^ n := pow_le_pow_right₀ hBU (by omega)
      exact matBound_mono
        (matBound_mul (matBound_mul (matBound_pow hU k) hV) (matBound_pow hU (n - 1 - k)))
        (mul_le_mul (mul_le_mul_of_nonneg_right hk1 hBV) hk2 (by positivity) (by positivity))
    have hM : MatBound M (BU + BV + CE) := by
      have hVE : MatBound ((1 / β) • V + E) (BV + CE) := by
        refine matBound_add (matBound_mono (matBound_smul (1 / β) hV) ?_)
          (matBound_mono hE (div_le_self hCE hβ2_ge))
        rw [abs_of_pos (by positivity)]
        exact mul_le_of_le_one_left hBV hβ_inv_le
      have hBVCE : MatBound (U + ((1 / β) • V + E)) (BU + (BV + CE)) := matBound_add hU hVE
      exact matBound_mono hBVCE (by linarith)
    have ht1 : MatBound (U ^ n * E) (BU ^ n * CE / β ^ 2) := by
      simpa [mul_div_assoc] using matBound_mul (matBound_pow hU n) hE
    have ht2 : MatBound ((1 / β ^ 2) • (Sn * V)) (BS * BV / β ^ 2) := by
      have h := matBound_smul (1 / β ^ 2) (matBound_mul hSn hV)
      rwa [abs_of_pos (by positivity), one_div_mul_eq_div] at h
    have ht3 : MatBound ((1 / β) • (Sn * E)) (BS * CE / β ^ 2) := by
      refine matBound_mono (matBound_smul (1 / β) (matBound_mul hSn hE)) ?_
      have hBS0 : 0 ≤ BS := by dsimp [BS]; positivity
      rw [abs_of_pos (by positivity), mul_div_assoc]
      exact mul_le_of_le_one_left (by positivity) hβ_inv_le
    have ht4 : MatBound (Rn * M) (pertBoundConst BU BV CE n * (BU + BV + CE) / β ^ 2) :=
      matBound_mono (matBound_mul ih hM) (by rw [div_mul_eq_mul_div])
    refine matBound_mono (matBound_add (matBound_add (matBound_add ht1 ht2) ht3) ht4) ?_
    simp only [pertBoundConst]
    have hsum : BU ^ n * CE / β ^ 2 + BS * BV / β ^ 2 + BS * CE / β ^ 2 +
        pertBoundConst BU BV CE n * (BU + BV + CE) / β ^ 2 =
        (BU ^ n * CE + BS * BV + BS * CE + pertBoundConst BU BV CE n * (BU + BV + CE)) /
          β ^ 2 := by ring
    exact le_of_eq hsum

/-- For every `N ≥ 2`, `R > 0`, and `ν > 0`, there exists `β_N > ν` such that for all `β > β_N`,
`equidistJacobianM N hN R β ν ^ N` is a strict contraction in the rescaled eigenbasis norm
`v ↦ ‖P_β⁻¹ v‖` with contraction factor `γ ∈ (0, 1)` (generalizing Lemma 4.5(ii) to all `N ≥ 2`).
-/
theorem exists_beta_equidistJacobian_pow_contraction {N : ℕ} (hN : 2 ≤ N)
    {R ν : ℝ} (hR : 0 < R) (hν : 0 < ν) :
    ∃ β_N > ν, ∀ β > β_N, ∃ (P PInv : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ),
      P * PInv = 1 ∧ PInv * P = 1 ∧ 0 < γ ∧ γ < 1 ∧
      ∀ v : Fin N → ℝ,
        ‖(PInv * (equidistJacobianM N hN R β ν ^ N) * P).mulVec v‖ ≤ γ * ‖v‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  let BU : ℝ := (N : ℝ) * (ν + 1)
  let CE : ℝ := (N : ℝ) * ((4 * R + 2) * (27 * ((N : ℝ) / R) ^ 3))
  let BPInv : ℝ := (N : ℝ) * (2 + 1 / ν + 2 * (N : ℝ) * ν)
  have hBU1 : 1 ≤ BU := by dsimp [BU]; nlinarith
  have hBU0 : 0 ≤ BU := by linarith
  have hCE0 : 0 ≤ CE := by dsimp [CE]; positivity
  have hBPInv0 : 0 ≤ BPInv := by dsimp [BPInv]; positivity
  let CR : ℝ := pertBoundConst BU BU CE N
  have hCR0 : 0 ≤ CR := pertBoundConst_nonneg hBU1 hBU0 hCE0 N
  let K : ℝ := BPInv * CR * BU
  let β_N : ℝ := max (max (2 * ν) 1) (2 * K / ν)
  refine ⟨β_N, lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro β hβ_gt
  have hβ2ν : 2 * ν ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_gt.le
  have hβ1 : 1 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_gt.le
  have hβK : 2 * K / ν < β := lt_of_le_of_lt (le_max_right _ _) hβ_gt
  have hβ_pos : 0 < β := by linarith
  have hνβ : ν < β := by linarith
  have hβν_pos : 0 < β - ν := by linarith
  let U := equidistMatU N hN ν
  let V := equidistMatV N hN ν
  let M := equidistJacobianM N hN R β ν
  let E := M - (U + (1 / β) • V)
  let P := equidistEigenbasisP N hN β ν
  let PInv := equidistEigenbasisPInv N hN β ν
  let γ : ℝ := 1 - ν / (2 * β)
  refine ⟨P, PInv, γ, equidistEigenbasisP_mul_inv hN hβ_pos.ne' hνβ.ne',
    equidistEigenbasisPInv_mul_self hN hβ_pos.ne' hνβ.ne', ?_, ?_, ?_⟩
  · linarith [(div_lt_one (by positivity : (0 : ℝ) < 2 * β)).mpr (by linarith : ν < 2 * β)]
  · linarith [show 0 < ν / (2 * β) by positivity]
  · have hU_bnd : MatBound U BU := matBound_of_entry_le (by positivity) fun r c ↦ by
      simp only [U, equidistMatU_apply]; split_ifs <;> simp [abs_of_pos hν] <;> linarith
    have hV_bnd : MatBound V BU := by
      refine matBound_of_entry_le (by positivity) fun r c ↦ ?_
      simp only [V, equidistMatV_apply]
      have h1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN1 hNpos.le
      have h2 : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hNpos.le
      have h3 : ν / (N : ℝ) ≤ ν := div_le_self hν.le hN1
      split_ifs
      · rw [abs_of_pos (by positivity)]; linarith
      · rw [show -((N : ℝ) - 1) / (N : ℝ) = -(((N : ℝ) - 1) / (N : ℝ)) by ring, abs_neg,
          abs_of_nonneg (div_nonneg (by linarith) hNpos.le)]; linarith
      · rw [abs_of_pos (by positivity)]; linarith
      · simp; linarith
    have hE_bnd : MatBound E (CE / β ^ 2) := by
      obtain ⟨hA_pos, _, hβA_le, hRνA_le, heβ_3⟩ := equidistActivatorFP_large_beta hN hR hν hβ2ν
      let A := equidistActivatorFP N R β ν
      let eβ := Real.exp (-β * ((R + ν * A) / (N : ℝ)))
      have heβ_pos : 0 < eβ := Real.exp_pos _
      have heβ_le : eβ ≤ 27 * ((N : ℝ) / R) ^ 3 / β ^ 2 :=
        heβ_3.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
      have hentry : MatBound E
          ((N : ℝ) * (((4 * R + 2) * (27 * ((N : ℝ) / R) ^ 3)) / β ^ 2)) := by
        refine matBound_of_entry_le (by positivity) fun r c ↦ ?_
        have hinv_βN : 1 / (β * (N : ℝ)) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
        have hinv_β : 1 / β ≤ 1 := div_le_one_of_le₀ hβ1 hβ_pos.le
        change |M r c - (U r c + 1 / β * V r c)| ≤ _
        have hM_def : M r c = equidistJacobianM N hN R β ν r c := rfl
        rw [hM_def, equidistJacobianM_apply]; dsimp only
        have heβ' : Real.exp (-β * ((R + ν * A) / (N : ℝ))) = eβ := rfl
        have hscale : ∀ {q : ℝ}, |q| ≤ 4 * R + 2 →
            |q * eβ| ≤ ((4 * R + 2) * (27 * ((N : ℝ) / R) ^ 3)) / β ^ 2 := fun {q} hq ↦ by
          rw [abs_mul, abs_of_pos heβ_pos]
          exact (mul_le_mul hq heβ_le heβ_pos.le (by positivity)).trans_eq
            (mul_div_assoc _ _ _).symm
        by_cases hr_lt : (r : ℕ) < N - 1
        · have hr_ne : (r : ℕ) ≠ N - 1 := by omega
          simp only [hr_lt, V, equidistMatV_apply, hr_ne, ↓reduceIte, mul_zero, add_zero]
          rw [sub_self, abs_zero]; positivity
        · have hr_eq : (r : ℕ) = N - 1 := by have := r.isLt; omega
          have hUr : U r c = 0 := by
            have hr0 : (r : ℕ) ≠ 0 := by omega
            simp only [U, equidistMatU_apply, hr0, hr_lt, ↓reduceIte]
          have hVr : V r c = if (c : ℕ) < N - 2 then 1 / (N : ℝ)
              else if (c : ℕ) = N - 2 then -((N : ℝ) - 1) / (N : ℝ) else ν / (N : ℝ) := by
            simp only [V, equidistMatV_apply, hr_eq, ↓reduceIte]
          have hMr : (if (r : ℕ) < N - 1 then equidistMatU N hN ν r c
              else if (c : ℕ) < N - 2 then
                (1 - Real.exp (-β * ((R + ν * equidistActivatorFP N R β ν) / (N : ℝ)))) /
                  (β * (N : ℝ))
              else if (c : ℕ) = N - 2 then
                ((((N : ℝ) + 1) * (R + ν * equidistActivatorFP N R β ν)) / (2 * (N : ℝ)) +
                    1 / β - β * equidistActivatorFP N R β ν) *
                  Real.exp (-β * ((R + ν * equidistActivatorFP N R β ν) / (N : ℝ))) -
                  1 / β +
                  (1 - Real.exp (-β * ((R + ν * equidistActivatorFP N R β ν) / (N : ℝ)))) /
                    (β * (N : ℝ))
              else
                Real.exp (-β * ((R + ν * equidistActivatorFP N R β ν) / (N : ℝ))) +
                  ν * (1 - Real.exp (-β * ((R + ν * equidistActivatorFP N R β ν) / (N : ℝ)))) /
                    (β * (N : ℝ))) =
              if (c : ℕ) < N - 2 then (1 - eβ) / (β * (N : ℝ))
              else if (c : ℕ) = N - 2 then
                ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) + 1 / β - β * A) * eβ -
                  1 / β + (1 - eβ) / (β * (N : ℝ))
              else eβ + ν * (1 - eβ) / (β * (N : ℝ)) := by
            simp only [hr_lt, ↓reduceIte]; rfl
          rw [hUr, zero_add, hVr, hMr]
          by_cases hc1 : (c : ℕ) < N - 2
          · simp only [hc1, ↓reduceIte]
            have halg : (1 - eβ) / (β * (N : ℝ)) - 1 / β * (1 / (N : ℝ)) =
                (-(1 / (β * (N : ℝ)))) * eβ := by
              field_simp [hβ_pos.ne', hNpos.ne']; ring
            rw [halg]; refine hscale ?_
            rw [abs_neg, abs_of_pos (by positivity)]; linarith
          · by_cases hc2 : (c : ℕ) = N - 2
            · simp only [hc2, Nat.lt_irrefl, ↓reduceIte]
              have halg :
                  ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) + 1 / β - β * A) * eβ -
                      1 / β + (1 - eβ) / (β * (N : ℝ)) -
                    1 / β * (-((N : ℝ) - 1) / (N : ℝ)) =
                  ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) + 1 / β - β * A -
                    1 / (β * (N : ℝ))) * eβ := by
                field_simp [hβ_pos.ne', hNpos.ne']; ring
              calc
                |_ - _| = |((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) + 1 / β - β * A -
                    1 / (β * (N : ℝ))) * eβ| := congrArg abs halg
                _ ≤ ((4 * R + 2) * (27 * ((N : ℝ) / R) ^ 3)) / β ^ 2 := by
                  refine hscale (abs_le.mpr ?_)
                  have hfrac2 : ((N : ℝ) + 1) / (2 * (N : ℝ)) ≤ 1 :=
                    (div_le_one (by positivity)).mpr (by linarith)
                  have hmid_le : (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) ≤ 2 * R := by
                    rw [show (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) =
                        (((N : ℝ) + 1) / (2 * (N : ℝ))) * (R + ν * A) by ring]
                    exact (mul_le_of_le_one_left (by positivity) hfrac2).trans hRνA_le
                  have hmid_nn : 0 ≤ (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) := by positivity
                  have hβA_nn : 0 ≤ β * A := by positivity
                  have h1nn : 0 ≤ 1 / β := by positivity
                  have h2nn : 0 ≤ 1 / (β * (N : ℝ)) := by positivity
                  exact ⟨by linarith, by linarith⟩
            · simp only [hc1, hc2, ↓reduceIte]
              have halg : eβ + ν * (1 - eβ) / (β * (N : ℝ)) - 1 / β * (ν / (N : ℝ)) =
                  (1 - ν / (β * (N : ℝ))) * eβ := by
                field_simp [hβ_pos.ne', hNpos.ne']; ring
              rw [halg]
              have hq1 : 0 < ν / (β * (N : ℝ)) := by positivity
              have hq2 : ν / (β * (N : ℝ)) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
              exact hscale (abs_le.mpr ⟨by linarith, by linarith⟩)
      simpa [CE, mul_div_assoc] using hentry
    have hP_bnd : MatBound P BU := by
      refine matBound_of_entry_le (by positivity) fun r c ↦ ?_
      simp only [P, equidistEigenbasisP_apply]
      have h1 : 0 < ν / ((N : ℝ) * β) := by positivity
      have h2 : ν / ((N : ℝ) * β) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      have h3 : 1 / ((N : ℝ) * β) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      split_ifs
      · rw [abs_of_pos hν]; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_pos (by positivity)]; linarith
      · norm_num; linarith
    have hPInv_bnd : MatBound PInv BPInv := by
      refine matBound_of_entry_le (by positivity) fun r c ↦ ?_
      simp only [PInv, equidistEigenbasisPInv_apply]
      have hdiv2 : β / (β - ν) ≤ 2 := (div_le_iff₀ hβν_pos).mpr (by linarith)
      have hdiv_inv : 1 / ((N : ℝ) * (β - ν)) ≤ 1 / ν :=
        one_div_le_one_div_of_le hν (by nlinarith)
      have hdiv_ν : ν / ((N : ℝ) * (β - ν)) ≤ 1 :=
        div_le_one_of_le₀ (by nlinarith) (by positivity)
      have hdiv_Nβ : ((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν)) ≤ 2 :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      have hNβ_pos : 0 < (N : ℝ) * β - ν := by nlinarith
      have h1ν : 0 < 1 / ν := by positivity
      have hb_inv : |1 / ((N : ℝ) * (β - ν))| ≤ 1 / ν := by
        rw [abs_of_pos (by positivity)]; exact hdiv_inv
      have hb_Nβ : |((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν))| ≤ 2 := by
        rw [abs_of_pos (div_pos hNβ_pos (by positivity))]; exact hdiv_Nβ
      have hb_ν : |ν / ((N : ℝ) * (β - ν))| ≤ 1 := by
        rw [abs_of_pos (by positivity)]; exact hdiv_ν
      have hb_2 : |β / (β - ν)| ≤ 2 := by
        rw [abs_of_pos (div_pos hβ_pos hβν_pos)]; exact hdiv2
      have hle_1ν : 1 / ν ≤ 2 + 1 / ν + 2 * (N : ℝ) * ν := by
        have : 0 ≤ 2 + 2 * (N : ℝ) * ν := by positivity
        linarith
      have hle_2 : 2 ≤ 2 + 1 / ν + 2 * (N : ℝ) * ν := by
        have : 0 ≤ 1 / ν + 2 * (N : ℝ) * ν := by positivity
        linarith
      have hle_1 : 1 ≤ 2 + 1 / ν + 2 * (N : ℝ) * ν := by linarith
      have hle_1p1 : 1 + 1 ≤ 2 + 1 / ν + 2 * (N : ℝ) * ν := by linarith
      by_cases hr0 : (r : ℕ) = 0
      · simp only [hr0, ↓reduceIte]
        by_cases hc : (c : ℕ) < N - 1
        · simp only [hc, ↓reduceIte, show -1 / ((N : ℝ) * (β - ν)) =
            -(1 / ((N : ℝ) * (β - ν))) by ring, abs_neg]
          exact hb_inv.trans hle_1ν
        · simp only [hc, ↓reduceIte]; exact hb_Nβ.trans hle_2
      · by_cases hr_lt : (r : ℕ) < N - 1
        · simp only [hr0, hr_lt, ↓reduceIte]
          by_cases hc : (c : ℕ) < N - 1
          · simp only [hc, ↓reduceIte]
            by_cases hrc : r = c
            · simp only [hrc, ↓reduceIte]
              have hpos : 0 < ν / ((N : ℝ) * (β - ν)) := by positivity
              rw [show -1 - ν / ((N : ℝ) * (β - ν)) =
                  -(1 + ν / ((N : ℝ) * (β - ν))) by ring,
                abs_neg, abs_of_pos (by linarith)]
              exact (add_le_add le_rfl hdiv_ν).trans hle_1p1
            · simp only [hrc, ↓reduceIte, zero_sub, abs_neg]; exact hb_ν.trans hle_1
          · simp only [hc, ↓reduceIte]
            rw [abs_of_pos (div_pos (mul_pos hν hNβ_pos) (mul_pos hNpos hβν_pos)),
              show ν * ((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν)) =
                ν * (((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν))) by ring]
            have hmul : ν * (((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν))) ≤ ν * 2 :=
              mul_le_mul_of_nonneg_left hdiv_Nβ hν.le
            have h2ν_le : ν * 2 ≤ 2 + 1 / ν + 2 * (N : ℝ) * ν := by
              have hN2ν : 2 * ν ≤ 2 * (N : ℝ) * ν := by
                have h2ν0 : 0 ≤ 2 * ν := mul_nonneg (by norm_num) hν.le
                have h1leN : 1 ≤ (N : ℝ) := hN1
                calc
                  2 * ν = 1 * (2 * ν) := (one_mul _).symm
                  _ ≤ (N : ℝ) * (2 * ν) := mul_le_mul_of_nonneg_right h1leN h2ν0
                  _ = 2 * (N : ℝ) * ν := by ring
              have h0 : 0 ≤ 2 + 1 / ν := add_nonneg (by norm_num) h1ν.le
              linarith
            exact hmul.trans h2ν_le
        · simp only [hr0, hr_lt, ↓reduceIte]
          by_cases hc : (c : ℕ) < N - 1
          · simp only [hc, ↓reduceIte]; exact hb_2.trans hle_2
          · simp only [hc, ↓reduceIte]
            rw [show -((N : ℝ) - 1) * ν * β / (β - ν) =
                -(((N : ℝ) - 1) * ν * (β / (β - ν))) by ring, abs_neg,
              abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hν.le)
                (div_nonneg hβ_pos.le hβν_pos.le))]
            have hmul : ((N : ℝ) - 1) * ν * (β / (β - ν)) ≤ (N : ℝ) * ν * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hν.le) hdiv2
                (div_nonneg hβ_pos.le hβν_pos.le) (mul_nonneg hNpos.le hν.le)
            have hN2ν_le : (N : ℝ) * ν * 2 ≤ 2 + 1 / ν + 2 * (N : ℝ) * ν := by
              have : 0 ≤ 2 + 1 / ν := add_nonneg (by norm_num) h1ν.le
              linarith
            exact hmul.trans hN2ν_le
    have hM_eq : M = U + ((1 / β) • V + E) := by dsimp [E]; abel
    let W := equidistMatWFormula N hN β ν
    have hRN : MatBound (M ^ N - W) (CR / β ^ 2) := by
      rw [hM_eq]
      change MatBound ((U + ((1 / β) • V + E)) ^ N - equidistMatWFormula N hN β ν) (CR / β ^ 2)
      rw [← equidistMatW_eq_formula hN β ν]
      exact matBound_pow_perturbation hBU1 hBU0 hCE0 hβ1 hU_bnd hV_bnd hE_bnd N
    let D := Matrix.diagonal (fun c : Fin N ↦ if (c : ℕ) = 0 then (0 : ℝ) else 1 - ν / β)
    have hD_bnd : MatBound D (1 - ν / β) := by
      have h1νβ : 0 ≤ 1 - ν / β := sub_nonneg.mpr (div_le_one_of_le₀ hνβ.le hβ_pos.le)
      refine matBound_diagonal _ h1νβ fun i ↦ ?_
      by_cases hi : (i : ℕ) = 0 <;> simp [hi, abs_of_nonneg h1νβ, h1νβ]
    have hconj_W : PInv * W * P = D := equidistEigenbasis_conj_WFormula hN hβ_pos.ne' hνβ.ne'
    have hconj : PInv * (M ^ N) * P = D + PInv * (M ^ N - W) * P := by
      rw [← hconj_W]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hrem_bnd : MatBound (PInv * (M ^ N - W) * P) (K / β ^ 2) :=
      matBound_mono (matBound_mul (matBound_mul hPInv_bnd hRN) hP_bnd)
        (le_of_eq (by dsimp [K]; ring))
    have hK_le : K / β ^ 2 ≤ ν / (2 * β) := by
      have h2K : 2 * K < β * ν := (div_lt_iff₀ hν).mp hβK
      rw [div_le_div_iff₀ (sq_pos_of_pos hβ_pos) (mul_pos (by norm_num) hβ_pos)]
      nlinarith
    have htot : MatBound (PInv * (M ^ N) * P) γ := by
      rw [hconj]
      refine matBound_mono (matBound_add hD_bnd hrem_bnd) ?_
      have : 1 - ν / β + ν / (2 * β) = γ := by dsimp [γ]; field_simp [hβ_pos.ne']; ring
      linarith
    exact htot.2

end Papers.arxiv_2405_07752
