/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Monkman, J. Sirker, "Hidden zero modes
   and topology of multiband non-Hermitian systems", arXiv:2405.09728 (v4),
   https://arxiv.org/abs/2405.09728v4, DOI: https://doi.org/10.1103/PhysRevLett.134.056601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09728.AppendixLoschmidt

/-!
# SSH Chain Generalized Loschmidt Echo Comparisons (`arXiv:2405.09728v4`, App. B)

Formalizes the non-Hermitian Su--Schrieffer--Heeger (SSH) chain generalized Loschmidt echo
comparisons in Appendix B (`hidden_arxiv_v4.tex`, line 318, `Fig_Loschmidt` lower panel):
1. Normalized truncated right SSH zero mode `sshNormalizedRightVec` and uniform operator-norm and
   boundary-leakage bounds (`norm_blockFiniteSection_ssh_le`,
   `norm_blockFiniteSection_sshNormalizedRightVec_le`).
2. Linear-in-chain-length metastability plateau `ssh_loschmidt_linear_plateau` on `0 ≤ t ≤ L / g`
   for `0 < |t₁ + γ / 2| < 1`.
3. Non-hidden-zero-mode proofs for the uniform state (`ssh_uniform_state_not_hiddenZeroMode`)
   and detuned hopping (`ssh_detuned_not_hiddenZeroMode` at `t₁ = -0.1, γ = 4 / 3`).

## Source correspondence

Monkman and Sirker (`arXiv:2405.09728v4`, `hidden_arxiv_v4.tex`):
Appendix B, line 318, and Fig. 5 (`supFig2lower.pdf`). All results rely solely on standard Lean
axioms.
-/

public section

noncomputable section

open PaperLib PaperLib.BlockToeplitz Filter MeasureTheory TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_09728

section SSHLoschmidt

private lemma blochFourierCoeff_sshSymbol_local (t₁ γ : ℝ) (j : ℤ) :
    blochFourierCoeff (sshSymbol t₁ γ) j =
      if j = 0 then !![0, ((t₁ + γ / 2 : ℝ) : ℂ); ((t₁ - γ / 2 : ℝ) : ℂ), 0]
      else if j = 1 then !![0, (1 : ℂ); 0, 0]
      else if j = -1 then !![0, 0; (1 : ℂ), 0]
      else 0 := by
  ext a b
  rw [blochFourierCoeff_entry]
  have hint : ∀ c : C(UnitAddCircle, ℂ),
      Integrable (c : UnitAddCircle → ℂ) AddCircle.haarAddCircle := fun c ↦
    c.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : ∀ (c : ℂ) (k m : ℤ),
      fourierCoeff (c • (fourier (T := 1) k : UnitAddCircle → ℂ)) m =
        if m = k then c else 0 := fun c k m ↦ by
    rw [fourierCoeff.const_smul, fourierCoeff_fourier_eq_ite, smul_eq_mul]
    split_ifs <;> simp
  have h0_const : ∀ (c : ℂ) (m : ℤ),
      fourierCoeff (fun _ : UnitAddCircle ↦ c) m = if m = 0 then c else 0 := fun c m ↦ by
    rw [show (fun _ : UnitAddCircle ↦ c) = c • (fourier (T := 1) 0 : UnitAddCircle → ℂ) from
      funext fun _ ↦ by simp]
    exact hf c 0 m
  fin_cases a <;> fin_cases b
  · change fourierCoeff (continuousMatrixEntry (sshSymbol t₁ γ) 0 0 : UnitAddCircle → ℂ) (-j) =
      (if j = 0 then !![0, ((t₁ + γ / 2 : ℝ) : ℂ); ((t₁ - γ / 2 : ℝ) : ℂ), 0]
      else if j = 1 then !![0, (1 : ℂ); 0, 0]
      else if j = -1 then !![0, 0; (1 : ℂ), 0]
      else 0) 0 0
    have h00 : (continuousMatrixEntry (sshSymbol t₁ γ) 0 0 : UnitAddCircle → ℂ) = fun _ ↦ 0 :=
      funext fun t ↦ by simp
    rw [h00, h0_const]
    split_ifs <;> simp
  · change fourierCoeff (continuousMatrixEntry (sshSymbol t₁ γ) 0 1 : UnitAddCircle → ℂ) (-j) =
      (if j = 0 then !![0, ((t₁ + γ / 2 : ℝ) : ℂ); ((t₁ - γ / 2 : ℝ) : ℂ), 0]
      else if j = 1 then !![0, (1 : ℂ); 0, 0]
      else if j = -1 then !![0, 0; (1 : ℂ), 0]
      else 0) 0 1
    let f0 : C(UnitAddCircle, ℂ) := ((t₁ + γ / 2 : ℝ) : ℂ) • fourier (T := 1) 0
    let f1 : C(UnitAddCircle, ℂ) := (1 : ℂ) • fourier (T := 1) (-1)
    have h01 : (continuousMatrixEntry (sshSymbol t₁ γ) 0 1 : UnitAddCircle → ℂ) =
        (f0 : UnitAddCircle → ℂ) + (f1 : UnitAddCircle → ℂ) := funext fun t ↦ by simp [f0, f1]
    rw [h01, congrFun (fourierCoeff.add (hint f0) (hint f1)) (-j), Pi.add_apply]
    change fourierCoeff (((t₁ + γ / 2 : ℝ) : ℂ) • (fourier (T := 1) 0 : UnitAddCircle → ℂ)) (-j) +
      fourierCoeff ((1 : ℂ) • (fourier (T := 1) (-1) : UnitAddCircle → ℂ)) (-j) = _
    rw [hf, hf]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rcases eq_or_ne j 1 with rfl | hj1
      · simp
      · rcases eq_or_ne j (-1) with rfl | hjm1
        · simp
        · simp [hj0, hj1, hjm1, show -j ≠ 0 by omega, show -j ≠ -1 by omega]
  · change fourierCoeff (continuousMatrixEntry (sshSymbol t₁ γ) 1 0 : UnitAddCircle → ℂ) (-j) =
      (if j = 0 then !![0, ((t₁ + γ / 2 : ℝ) : ℂ); ((t₁ - γ / 2 : ℝ) : ℂ), 0]
      else if j = 1 then !![0, (1 : ℂ); 0, 0]
      else if j = -1 then !![0, 0; (1 : ℂ), 0]
      else 0) 1 0
    let f0 : C(UnitAddCircle, ℂ) := ((t₁ - γ / 2 : ℝ) : ℂ) • fourier (T := 1) 0
    let f1 : C(UnitAddCircle, ℂ) := (1 : ℂ) • fourier (T := 1) 1
    have h10 : (continuousMatrixEntry (sshSymbol t₁ γ) 1 0 : UnitAddCircle → ℂ) =
        (f0 : UnitAddCircle → ℂ) + (f1 : UnitAddCircle → ℂ) := funext fun t ↦ by simp [f0, f1]
    rw [h10, congrFun (fourierCoeff.add (hint f0) (hint f1)) (-j), Pi.add_apply]
    change fourierCoeff (((t₁ - γ / 2 : ℝ) : ℂ) • (fourier (T := 1) 0 : UnitAddCircle → ℂ)) (-j) +
      fourierCoeff ((1 : ℂ) • (fourier (T := 1) 1 : UnitAddCircle → ℂ)) (-j) = _
    rw [hf, hf]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rcases eq_or_ne j 1 with rfl | hj1
      · simp
      · rcases eq_or_ne j (-1) with rfl | hjm1
        · simp
        · simp [hj0, hj1, hjm1, show -j ≠ 0 by omega, show -j ≠ 1 by omega]
  · change fourierCoeff (continuousMatrixEntry (sshSymbol t₁ γ) 1 1 : UnitAddCircle → ℂ) (-j) =
      (if j = 0 then !![0, ((t₁ + γ / 2 : ℝ) : ℂ); ((t₁ - γ / 2 : ℝ) : ℂ), 0]
      else if j = 1 then !![0, (1 : ℂ); 0, 0]
      else if j = -1 then !![0, 0; (1 : ℂ), 0]
      else 0) 1 1
    have h11 : (continuousMatrixEntry (sshSymbol t₁ γ) 1 1 : UnitAddCircle → ℂ) = fun _ ↦ 0 :=
      funext fun t ↦ by simp
    rw [h11, h0_const]
    split_ifs <;> simp

/-- Normalized truncated right SSH zero mode `v_m / ‖v_m‖` (Eq. (264), line 318). -/
def sshNormalizedRightVec (t₁ γ : ℝ) (m : ℕ) : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) :=
  ‖sshTruncatedRightVec t₁ γ m‖⁻¹ • sshTruncatedRightVec t₁ γ m

theorem sshNormalizedRightVec_def (t₁ γ : ℝ) (m : ℕ) :
    sshNormalizedRightVec t₁ γ m =
      ‖sshTruncatedRightVec t₁ γ m‖⁻¹ • sshTruncatedRightVec t₁ γ m := by
  simp only [sshNormalizedRightVec]

private lemma norm_sq_sshTruncatedRightVec {t₁ γ : ℝ} (h : |t₁ + γ / 2| < 1) (m : ℕ) :
    ‖sshTruncatedRightVec t₁ γ m‖ ^ 2 = 1 - ((t₁ + γ / 2) ^ 2) ^ (m + 1) := by
  have hu2 : (t₁ + γ / 2) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (t₁ + γ / 2)]
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  have hterm : ∀ r : Fin (m + 1),
      ∑ b : Fin 2, ‖sshTruncatedRightVec t₁ γ m (r, b)‖ ^ 2 =
        (1 - (t₁ + γ / 2) ^ 2) * ((t₁ + γ / 2) ^ 2) ^ (r : ℕ) := by
    intro r
    have hsq1 : ‖((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (r : ℕ) : ℝ) : ℂ)‖ ^ 2 =
        (1 - (t₁ + γ / 2) ^ 2) * ((t₁ + γ / 2) ^ 2) ^ (r : ℕ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by linarith), ← pow_mul, mul_comm (r : ℕ) 2, pow_mul, neg_sq]
    rw [Fin.sum_univ_two, sshTruncatedRightVec_apply, sshTruncatedRightVec_apply]
    dsimp only
    have h0 : (if (0 : Fin 2) = 0 then (0 : ℂ) else
        ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (r : ℕ) : ℝ) : ℂ)) = 0 := by
      simp
    have h1 : (if (1 : Fin 2) = 0 then (0 : ℂ) else
        ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (r : ℕ) : ℝ) : ℂ)) =
        ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (r : ℕ) : ℝ) : ℂ) := by
      simp
    rw [h0, h1, norm_zero, zero_pow (by decide), zero_add]
    exact hsq1
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hgeom := geom_sum_mul ((t₁ + γ / 2) ^ 2) (m + 1)
  linarith

private lemma norm_sshTruncatedRightVec_ge {t₁ γ : ℝ} (h : |t₁ + γ / 2| < 1) (m : ℕ) :
    Real.sqrt (1 - (t₁ + γ / 2) ^ 2) ≤ ‖sshTruncatedRightVec t₁ γ m‖ := by
  have hu2 : (t₁ + γ / 2) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (t₁ + γ / 2)]
  have hsq : (Real.sqrt (1 - (t₁ + γ / 2) ^ 2)) ^ 2 ≤ ‖sshTruncatedRightVec t₁ γ m‖ ^ 2 := by
    rw [norm_sq_sshTruncatedRightVec h m, Real.sq_sqrt (by linarith)]
    have hpow : ((t₁ + γ / 2) ^ 2) ^ (m + 1) ≤ (t₁ + γ / 2) ^ 2 :=
      pow_le_of_le_one (sq_nonneg _) hu2.le (Nat.succ_ne_zero m)
    linarith
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_sshTruncatedRightVec_le_one {t₁ γ : ℝ} (h : |t₁ + γ / 2| < 1) (m : ℕ) :
    ‖sshTruncatedRightVec t₁ γ m‖ ≤ 1 := by
  have hsq : ‖sshTruncatedRightVec t₁ γ m‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_sshTruncatedRightVec h m]
    have hpow : 0 ≤ ((t₁ + γ / 2) ^ 2) ^ (m + 1) := by positivity
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem norm_sshNormalizedRightVec {t₁ γ : ℝ} (h : |t₁ + γ / 2| < 1) (m : ℕ) :
    ‖sshNormalizedRightVec t₁ γ m‖ = 1 := by
  have hspos : 0 < Real.sqrt (1 - (t₁ + γ / 2) ^ 2) :=
    Real.sqrt_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg (t₁ + γ / 2)])
  have hpos : 0 < ‖sshTruncatedRightVec t₁ γ m‖ :=
    lt_of_lt_of_le hspos (norm_sshTruncatedRightVec_ge h m)
  rw [sshNormalizedRightVec_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Uniform operator norm bound `‖H_m(t₁, γ)‖ ≤ |t₁ + γ / 2| + |t₁ - γ / 2| + 2` for the finite
SSH sections. -/
theorem norm_blockFiniteSection_ssh_le (t₁ γ : ℝ) (m : ℕ) :
    ‖blockFiniteSection (sshSymbol t₁ γ) m‖ ≤ |t₁ + γ / 2| + |t₁ - γ / 2| + 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let u : ℝ := t₁ + γ / 2
  let w : ℝ := t₁ - γ / 2
  have hcoord : ∀ (r : Fin (m + 1)) (a : Fin 2),
      blockFiniteSection (sshSymbol t₁ γ) m x (r, a) =
        if a = 0 then
          (u : ℂ) * x (r, 1) +
            (if _ : (r : ℕ) < m then x (⟨(r : ℕ) + 1, by omega⟩, 1) else 0)
        else
          (if _ : 0 < (r : ℕ) then x (⟨(r : ℕ) - 1, by omega⟩, 0) else 0) +
            (w : ℂ) * x (r, 0) := by
    intro r a
    rw [blockFiniteSection_apply_coord]
    have hsum : (∑ c : Fin (m + 1), ∑ b : Fin 2,
        blochFourierCoeff (sshSymbol t₁ γ) ((c : ℤ) - (r : ℤ)) a b * x (c, b)) =
        ∑ c : Fin (m + 1),
          ((if c = r then
              if a = 0 then (u : ℂ) * x (r, 1) else (w : ℂ) * x (r, 0)
            else 0) +
           (if (c : ℕ) = (r : ℕ) + 1 then
              if a = 0 then x (c, 1) else 0
            else 0) +
           (if (c : ℕ) + 1 = (r : ℕ) then
              if a = 0 then 0 else x (c, 0)
            else 0)) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fin.sum_univ_two, blochFourierCoeff_sshSymbol_local]
      by_cases hcr : c = r
      · subst hcr
        fin_cases a <;> simp [u, w]
      · by_cases hcr1 : (c : ℕ) = (r : ℕ) + 1
        · have hsub1 : (c : ℤ) - (r : ℤ) = 1 := by omega
          have hsub0 : (c : ℤ) - (r : ℤ) ≠ 0 := by omega
          simp only [eq_false hsub0, eq_true hsub1, ↓reduceIte]
          fin_cases a <;> simp [hcr, hcr1, show (r : ℕ) + 1 + 1 ≠ (r : ℕ) by omega]
        · by_cases hcrm1 : (c : ℕ) + 1 = (r : ℕ)
          · have hsubm1 : (c : ℤ) - (r : ℤ) = -1 := by omega
            have hsub0 : (c : ℤ) - (r : ℤ) ≠ 0 := by omega
            have hsub1 : (c : ℤ) - (r : ℤ) ≠ 1 := by omega
            simp only [eq_false hsub0, eq_false hsub1, eq_true hsubm1, ↓reduceIte]
            fin_cases a <;> simp [hcr, hcr1, hcrm1]
          · have hsub0 : (c : ℤ) - (r : ℤ) ≠ 0 := fun h ↦ hcr (Fin.ext (by omega))
            have hsub1 : (c : ℤ) - (r : ℤ) ≠ 1 := by omega
            have hsubm1 : (c : ℤ) - (r : ℤ) ≠ -1 := by omega
            simp only [eq_false hsub0, eq_false hsub1, eq_false hsubm1, ↓reduceIte]
            fin_cases a <;> simp [hcr, hcr1, hcrm1]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hS1 : (∑ c : Fin (m + 1), if (c : ℕ) = (r : ℕ) + 1 then
        (if a = 0 then x (c, 1) else 0) else 0) =
        if _ : (r : ℕ) < m then
          if a = 0 then x (⟨(r : ℕ) + 1, by omega⟩, 1) else 0
        else 0 := by
      by_cases hrm : (r : ℕ) < m
      · simp only [hrm, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 1))]
        · simp
        · intro c _ hc
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hc
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hrm, ↓reduceDIte]
        exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := Fin.isLt c; omega
    have hS2 : (∑ c : Fin (m + 1), if (c : ℕ) + 1 = (r : ℕ) then
        (if a = 0 then 0 else x (c, 0)) else 0) =
        if _ : 0 < (r : ℕ) then
          if a = 0 then 0 else x (⟨(r : ℕ) - 1, by omega⟩, 0)
        else 0 := by
      by_cases hr0 : 0 < (r : ℕ)
      · simp only [hr0, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨(r : ℕ) - 1, by omega⟩ : Fin (m + 1))]
        · simp [show (r : ℕ) - 1 + 1 = (r : ℕ) by omega]
        · intro c _ hc
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hc
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hr0, ↓reduceDIte]
        exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hS1, hS2]
    fin_cases a <;> simp [add_comm]
  let y₀ : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) := WithLp.toLp 2 fun p ↦
    if p.2 = 0 then (u : ℂ) * x (p.1, 1) else (w : ℂ) * x (p.1, 0)
  let y₁ : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) := WithLp.toLp 2 fun p ↦
    if p.2 = 0 then
      (if _ : (p.1 : ℕ) < m then x (⟨(p.1 : ℕ) + 1, by omega⟩, 1) else 0)
    else
      (if _ : 0 < (p.1 : ℕ) then x (⟨(p.1 : ℕ) - 1, by omega⟩, 0) else 0)
  have heq : blockFiniteSection (sshSymbol t₁ γ) m x = y₀ + y₁ := by
    ext ⟨r, a⟩
    rw [PiLp.add_apply, hcoord r a]
    fin_cases a <;> simp [y₀, y₁, add_comm]
  have hx_split : ‖x‖ ^ 2 =
      (∑ r : Fin (m + 1), ‖x (r, 0)‖ ^ 2) + (∑ r : Fin (m + 1), ‖x (r, 1)‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two, Finset.sum_add_distrib]
  have hy₀_norm : ‖y₀‖ ≤ (|u| + |w|) * ‖x‖ := by
    have hsq : ‖y₀‖ ^ 2 ≤ ((|u| + |w|) * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two, Finset.sum_add_distrib]
      have h0 : ∑ r : Fin (m + 1), ‖y₀ (r, 0)‖ ^ 2 =
          u ^ 2 * ∑ r : Fin (m + 1), ‖x (r, 1)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [y₀, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      have h1 : ∑ r : Fin (m + 1), ‖y₀ (r, 1)‖ ^ 2 =
          w ^ 2 * ∑ r : Fin (m + 1), ‖x (r, 0)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [y₀, Fin.reduceEq, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      have hle0 : u ^ 2 * ∑ r : Fin (m + 1), ‖x (r, 1)‖ ^ 2 ≤ u ^ 2 * ‖x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have : 0 ≤ ∑ r : Fin (m + 1), ‖x (r, 0)‖ ^ 2 := by positivity
        linarith
      have hle1 : w ^ 2 * ∑ r : Fin (m + 1), ‖x (r, 0)‖ ^ 2 ≤ w ^ 2 * ‖x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have : 0 ≤ ∑ r : Fin (m + 1), ‖x (r, 1)‖ ^ 2 := by positivity
        linarith
      have h2 : 0 ≤ 2 * |u| * |w| * ‖x‖ ^ 2 := by positivity
      calc
        (∑ r : Fin (m + 1), ‖y₀ (r, 0)‖ ^ 2) + (∑ r : Fin (m + 1), ‖y₀ (r, 1)‖ ^ 2)
            = u ^ 2 * ∑ r : Fin (m + 1), ‖x (r, 1)‖ ^ 2 +
                w ^ 2 * ∑ r : Fin (m + 1), ‖x (r, 0)‖ ^ 2 := by rw [h0, h1]
        _ ≤ u ^ 2 * ‖x‖ ^ 2 + w ^ 2 * ‖x‖ ^ 2 := add_le_add hle0 hle1
        _ ≤ u ^ 2 * ‖x‖ ^ 2 + w ^ 2 * ‖x‖ ^ 2 + 2 * |u| * |w| * ‖x‖ ^ 2 := le_add_of_nonneg_right h2
        _ = ((|u| + |w|) * ‖x‖) ^ 2 := by
            dsimp only [u, w]
            have h1 : (|t₁ + γ / 2| + |t₁ - γ / 2|) ^ 2 =
                (t₁ + γ / 2) ^ 2 + 2 * |t₁ + γ / 2| * |t₁ - γ / 2| + (t₁ - γ / 2) ^ 2 := by
              nlinarith [sq_abs (t₁ + γ / 2), sq_abs (t₁ - γ / 2)]
            rw [mul_pow, h1]
            ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hy₁_norm : ‖y₁‖ ≤ ‖x‖ := by
    have hsq : ‖y₁‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two, Finset.sum_add_distrib]
      have h0 : ∑ r : Fin (m + 1), ‖y₁ (r, 0)‖ ^ 2 ≤ ∑ r : Fin (m + 1), ‖x (r, 1)‖ ^ 2 := by
        have hterm : ∀ r : Fin (m + 1),
            ‖y₁ (r, 0)‖ ^ 2 =
              if h : (r : ℕ) < m then ‖x (⟨(r : ℕ) + 1, by omega⟩, 1)‖ ^ 2 else 0 := by
          intro r
          by_cases hrm : (r : ℕ) < m <;> simp [y₁, hrm]
        simp_rw [hterm]
        have hcongr_rhs : ∑ r : Fin (m + 1), ‖x (r, 1)‖ ^ 2 =
            ∑ k ∈ Finset.range (m + 1),
              if h : k < m + 1 then ‖x (⟨k, h⟩, 1)‖ ^ 2 else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [r.isLt]
        rw [Fin.sum_univ_eq_sum_range
            (fun k : ℕ ↦ if h : k < m then ‖x (⟨k + 1, by omega⟩, 1)‖ ^ 2 else 0) (m + 1),
          Finset.sum_range_succ, dite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m)), add_zero,
          hcongr_rhs, Finset.sum_range_succ']
        have hshift : (∑ k ∈ Finset.range m,
            if h : k < m then ‖x (⟨k + 1, by omega⟩, 1)‖ ^ 2 else 0) =
            ∑ k ∈ Finset.range m,
            if h : k + 1 < m + 1 then ‖x (⟨k + 1, h⟩, 1)‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k < m := Finset.mem_range.mp hk
          simp [hkm]
        rw [hshift]
        have h0nn : 0 ≤ if h : 0 < m + 1 then ‖x (⟨0, h⟩, 1)‖ ^ 2 else 0 := by
          split_ifs <;> positivity
        linarith
      have h1 : ∑ r : Fin (m + 1), ‖y₁ (r, 1)‖ ^ 2 ≤ ∑ r : Fin (m + 1), ‖x (r, 0)‖ ^ 2 := by
        have hterm : ∀ r : Fin (m + 1),
            ‖y₁ (r, 1)‖ ^ 2 =
              if h : 0 < (r : ℕ) then ‖x (⟨(r : ℕ) - 1, by omega⟩, 0)‖ ^ 2 else 0 := by
          intro r
          by_cases hr0 : 0 < (r : ℕ) <;> simp [y₁, hr0]
        simp_rw [hterm]
        have hcongr_lhs : ∑ r : Fin (m + 1),
            (if h : 0 < (r : ℕ) then ‖x (⟨(r : ℕ) - 1, by omega⟩, 0)‖ ^ 2 else 0) =
            ∑ k ∈ Finset.range (m + 1),
              if h : 0 < k ∧ k < m + 1 then ‖x (⟨k - 1, by omega⟩, 0)‖ ^ 2 else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr0 : 0 < (r : ℕ)
          · simp [hr0, r.isLt]
          · simp [hr0]
        have hcongr_rhs : ∑ r : Fin (m + 1), ‖x (r, 0)‖ ^ 2 =
            ∑ k ∈ Finset.range (m + 1),
              if h : k < m + 1 then ‖x (⟨k, h⟩, 0)‖ ^ 2 else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [r.isLt]
        rw [hcongr_lhs, Finset.sum_range_succ',
          dite_eq_right_iff.mpr (fun h ↦ absurd h.1 (lt_irrefl 0)), add_zero,
          hcongr_rhs, Finset.sum_range_succ]
        have hshift : (∑ k ∈ Finset.range m,
            if h : 0 < k + 1 ∧ k + 1 < m + 1 then ‖x (⟨k + 1 - 1, by omega⟩, 0)‖ ^ 2 else 0) =
            ∑ k ∈ Finset.range m,
            if h : k < m + 1 then ‖x (⟨k, h⟩, 0)‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k < m := Finset.mem_range.mp hk
          simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, true_and,
            show k + 1 < m + 1 ↔ k < m from Nat.add_lt_add_iff_right, hkm, ↓reduceDIte,
            show k < m + 1 from by omega]
        rw [hshift]
        have hmnn : 0 ≤ if h : m < m + 1 then ‖x (⟨m, h⟩, 0)‖ ^ 2 else 0 := by
          split_ifs <;> positivity
        linarith
      linarith [add_le_add h0 h1]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  calc
    ‖blockFiniteSection (sshSymbol t₁ γ) m x‖ = ‖y₀ + y₁‖ := by rw [heq]
    _ ≤ ‖y₀‖ + ‖y₁‖ := norm_add_le y₀ y₁
    _ ≤ (|u| + |w|) * ‖x‖ + ‖x‖ := add_le_add hy₀_norm hy₁_norm
    _ ≤ (|t₁ + γ / 2| + |t₁ - γ / 2| + 2) * ‖x‖ := by
        dsimp [u, w]
        nlinarith [norm_nonneg x]

private lemma norm_blockFiniteSection_sshTruncatedRightVec_eq
    {t₁ γ : ℝ} (_h : |t₁ + γ / 2| < 1) (m : ℕ) :
    ‖blockFiniteSection (sshSymbol t₁ γ) m (sshTruncatedRightVec t₁ γ m)‖ =
      Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * |t₁ + γ / 2| ^ (m + 1) := by
  have himg : blockFiniteSection (sshSymbol t₁ γ) m (sshTruncatedRightVec t₁ γ m) =
      -((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (m + 1) : ℝ) : ℂ) •
        PiLp.single 2 (⟨m, Nat.lt_succ_self m⟩, (0 : Fin 2)) (1 : ℂ) := by
    ext ⟨r, a⟩
    rw [blockFiniteSection_apply_coord, PiLp.smul_apply, smul_eq_mul]
    simp only [PiLp.single_apply, Prod.mk.injEq]
    fin_cases a
    · change (∑ c : Fin (m + 1), ∑ b : Fin 2,
          blochFourierCoeff (sshSymbol t₁ γ) ((c : ℤ) - (r : ℤ)) 0 b *
            sshTruncatedRightVec t₁ γ m (c, b)) =
        -((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (m + 1) : ℝ) : ℂ) *
          if r = ⟨m, Nat.lt_succ_self m⟩ ∧ (0 : Fin 2) = 0 then 1 else 0
      have hsum : (∑ c : Fin (m + 1), ∑ b : Fin 2,
          blochFourierCoeff (sshSymbol t₁ γ) ((c : ℤ) - (r : ℤ)) 0 b *
            sshTruncatedRightVec t₁ γ m (c, b)) =
          ∑ c : Fin (m + 1),
            ((if c = r then
                (((t₁ + γ / 2 : ℝ) *
                  (Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (c : ℕ)) : ℝ) : ℂ)
              else 0) +
             (if (c : ℕ) = (r : ℕ) + 1 then
                ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (c : ℕ) : ℝ) : ℂ)
              else 0)) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Fin.sum_univ_two, blochFourierCoeff_sshSymbol_local, sshTruncatedRightVec_apply,
          sshTruncatedRightVec_apply]
        by_cases hcr : c = r
        · subst hcr
          simp
        · by_cases hcr1 : (c : ℕ) = (r : ℕ) + 1
          · have hsub1 : (c : ℤ) - (r : ℤ) = 1 := by omega
            have hsub0 : (c : ℤ) - (r : ℤ) ≠ 0 := by omega
            simp [hcr, hcr1]
          · have hsub0 : (c : ℤ) - (r : ℤ) ≠ 0 := fun h0 ↦ hcr (Fin.ext (by omega))
            have hsub1 : (c : ℤ) - (r : ℤ) ≠ 1 := by omega
            simp [hcr, hcr1, hsub0, hsub1]
            split_ifs <;> simp
      rw [hsum, Finset.sum_add_distrib]
      have hS0 : (∑ c : Fin (m + 1), if c = r then
          (((t₁ + γ / 2 : ℝ) *
            (Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (c : ℕ)) : ℝ) : ℂ)
          else 0) =
          (((t₁ + γ / 2 : ℝ) *
            (Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (r : ℕ)) : ℝ) : ℂ) := by
        simp
      by_cases hrm : (r : ℕ) < m
      · have hne : r ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h0 ↦ by subst h0; simp at hrm
        have hS1 : (∑ c : Fin (m + 1), if (c : ℕ) = (r : ℕ) + 1 then
            ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (c : ℕ) : ℝ) : ℂ)
            else 0) =
            ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ ((r : ℕ) + 1) : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single (⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 1))]
          · simp
          · intro c _ hc
            exact ite_eq_right_iff.mpr fun h0 ↦ absurd (Fin.ext (by dsimp; omega)) hc
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hS0, hS1]
        simp only [hne, false_and, ↓reduceIte, mul_zero]
        push_cast
        rw [pow_succ']
        ring
      · have hrm_eq : (r : ℕ) = m := by have := r.isLt; omega
        have heq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hrm_eq
        have hS1 : (∑ c : Fin (m + 1), if (c : ℕ) = (r : ℕ) + 1 then
            ((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (c : ℕ) : ℝ) : ℂ)
            else 0) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h0 ↦ by
            have := Fin.isLt c; omega
        rw [hS0, hS1, add_zero]
        simp only [heq, and_self, ↓reduceIte, mul_one]
        push_cast
        rw [pow_succ']
        ring
    · change (∑ c : Fin (m + 1), ∑ b : Fin 2,
          blochFourierCoeff (sshSymbol t₁ γ) ((c : ℤ) - (r : ℤ)) 1 b *
            sshTruncatedRightVec t₁ γ m (c, b)) =
        -((Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * (-(t₁ + γ / 2)) ^ (m + 1) : ℝ) : ℂ) *
          if r = ⟨m, Nat.lt_succ_self m⟩ ∧ (1 : Fin 2) = 0 then 1 else 0
      have hsum : (∑ c : Fin (m + 1), ∑ b : Fin 2,
          blochFourierCoeff (sshSymbol t₁ γ) ((c : ℤ) - (r : ℤ)) 1 b *
            sshTruncatedRightVec t₁ γ m (c, b)) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [Fin.sum_univ_two, blochFourierCoeff_sshSymbol_local, sshTruncatedRightVec_apply,
          sshTruncatedRightVec_apply]
        dsimp only
        simp
        split_ifs <;> simp
      rw [hsum]
      simp
  rw [himg, norm_smul, PiLp.norm_single, norm_one, mul_one, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_blockFiniteSection_sshNormalizedRightVec_le
    {t₁ γ : ℝ} (hpos : 0 < |t₁ + γ / 2|) (hlt : |t₁ + γ / 2| < 1) (m : ℕ) :
    ‖blockFiniteSection (sshSymbol t₁ γ) m (sshNormalizedRightVec t₁ γ m)‖ ≤
      |t₁ + γ / 2| * |t₁ + γ / 2| ^ m := by
  have hspos : 0 < Real.sqrt (1 - (t₁ + γ / 2) ^ 2) :=
    Real.sqrt_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg (t₁ + γ / 2)])
  have hnorm_pos : 0 < ‖sshTruncatedRightVec t₁ γ m‖ :=
    lt_of_lt_of_le hspos (norm_sshTruncatedRightVec_ge hlt m)
  have hsm : blockFiniteSection (sshSymbol t₁ γ) m (sshNormalizedRightVec t₁ γ m) =
      ‖sshTruncatedRightVec t₁ γ m‖⁻¹ •
        blockFiniteSection (sshSymbol t₁ γ) m (sshTruncatedRightVec t₁ γ m) := by
    rw [sshNormalizedRightVec_def]
    change (blockFiniteSection (sshSymbol t₁ γ) m).restrictScalars ℝ
      (‖sshTruncatedRightVec t₁ γ m‖⁻¹ • sshTruncatedRightVec t₁ γ m) =
      ‖sshTruncatedRightVec t₁ γ m‖⁻¹ •
        (blockFiniteSection (sshSymbol t₁ γ) m).restrictScalars ℝ (sshTruncatedRightVec t₁ γ m)
    exact map_smul _ _ _
  rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
    norm_blockFiniteSection_sshTruncatedRightVec_eq hlt m]
  have hinv : ‖sshTruncatedRightVec t₁ γ m‖⁻¹ ≤ (Real.sqrt (1 - (t₁ + γ / 2) ^ 2))⁻¹ :=
    inv_anti₀ hspos (norm_sshTruncatedRightVec_ge hlt m)
  calc
    ‖sshTruncatedRightVec t₁ γ m‖⁻¹ *
        (Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * |t₁ + γ / 2| ^ (m + 1))
        ≤ (Real.sqrt (1 - (t₁ + γ / 2) ^ 2))⁻¹ *
            (Real.sqrt (1 - (t₁ + γ / 2) ^ 2) * |t₁ + γ / 2| ^ (m + 1)) :=
      mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = |t₁ + γ / 2| * |t₁ + γ / 2| ^ m := by
      rw [← mul_assoc, inv_mul_cancel₀ hspos.ne', one_mul, pow_succ']

/-- Non-Hermitian SSH linear-in-`L` Loschmidt echo plateau (Appendix B, line 318, Fig. 5 lower
panel): for `0 < |t₁ + γ / 2| < 1` and effective velocity
`g > (|t₁ + γ / 2| + |t₁ - γ / 2| + 2) / (-Real.log |t₁ + γ / 2|)` (e.g., `t₁ = -0.2, γ = 4 / 3`),
`sshNormalizedRightVec t₁ γ` maintains `Re[ℒ(t)] ≈ 1` uniformly on `0 ≤ t ≤ (m + 1) / g`. -/
theorem ssh_loschmidt_linear_plateau {t₁ γ g : ℝ}
    (hpos : 0 < |t₁ + γ / 2|) (hlt : |t₁ + γ / 2| < 1)
    (hg : (|t₁ + γ / 2| + |t₁ - γ / 2| + 2) / (-Real.log |t₁ + γ / 2|) < g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (m : ℕ) in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (((m : ℝ) + 1) / g),
      ‖loschmidtEcho (blockFiniteSection (sshSymbol t₁ γ) m)
          (sshNormalizedRightVec t₁ γ m) t - 1‖ < ε ∧
        |(loschmidtEcho (blockFiniteSection (sshSymbol t₁ γ) m)
          (sshNormalizedRightVec t₁ γ m) t).re - 1| < ε := by
  have hneglog : 0 < -Real.log |t₁ + γ / 2| := neg_pos.mpr (Real.log_neg hpos hlt)
  have hgpos : 0 < g := lt_of_le_of_lt (by positivity) hg
  have hvel : (|t₁ + γ / 2| + |t₁ - γ / 2| + 2) / g < -Real.log |t₁ + γ / 2| :=
    (div_lt_iff₀ hgpos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hneglog).mp hg)
  exact loschmidtEcho_hiddenZeroMode_linear_timescale
    (fun m ↦ blockFiniteSection (sshSymbol t₁ γ) m) (sshNormalizedRightVec t₁ γ)
    (by positivity) (abs_nonneg _) hpos hlt hgpos
    (norm_blockFiniteSection_ssh_le t₁ γ) (norm_sshNormalizedRightVec hlt)
    (norm_blockFiniteSection_sshNormalizedRightVec_le hpos hlt) hvel hε

/-- Normalized uniform state on the 2-band SSH chain of `m + 1` unit cells (`2(m + 1)` sites,
line 318). -/
def sshUniformVec (m : ℕ) : EuclideanSpace ℂ (Fin (m + 1) × Fin 2) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (2 * ((m : ℝ) + 1)))⁻¹ : ℝ) : ℂ)

theorem sshUniformVec_def (m : ℕ) :
    sshUniformVec m =
      WithLp.toLp 2 fun _ : Fin (m + 1) × Fin 2 ↦
        (((Real.sqrt (2 * ((m : ℝ) + 1)))⁻¹ : ℝ) : ℂ) := by
  simp only [sshUniformVec]

@[simp]
theorem sshUniformVec_apply (m : ℕ) (p : Fin (m + 1) × Fin 2) :
    sshUniformVec m p = (((Real.sqrt (2 * ((m : ℝ) + 1)))⁻¹ : ℝ) : ℂ) := by
  simp only [sshUniformVec, WithLp.ofLp_toLp]

theorem norm_sshUniformVec (m : ℕ) : ‖sshUniformVec m‖ = 1 := by
  have hsq : ‖sshUniformVec m‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp only [sshUniformVec_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1)), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hne : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
    calc
      (m + 1 : ℝ) * (2 * (2 * ((m : ℝ) + 1))⁻¹) =
          (2 * ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1))⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hne
  nlinarith [norm_nonneg (sshUniformVec m)]

/-- The uniform state on the non-Hermitian SSH chain (`t_1 = -0.2`, `γ = 4 / 3`) fails to be a
hidden zero mode (line 318, Fig. 5 lower panel). -/
theorem ssh_uniform_state_not_hiddenZeroMode :
    ¬IsHiddenZeroModeSeq (fun m ↦ blockFiniteSection (sshSymbol (-1 / 5) (4 / 3)) m)
      sshUniformVec := by
  rw [isHiddenZeroModeSeq_iff]
  rintro ⟨_, _, hlim⟩
  have hlb : ∀ᶠ m in atTop,
      (1 : ℝ) ≤ ‖blockFiniteSection (sshSymbol (-1 / 5) (4 / 3)) m (sshUniformVec m)‖ := by
    rw [eventually_atTop]
    refine ⟨14, fun m hm ↦ ?_⟩
    have hsq : (1 : ℝ) ^ 2 ≤
        ‖blockFiniteSection (sshSymbol (-1 / 5) (4 / 3)) m (sshUniformVec m)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      have hterm : ∀ r : Fin (m + 1), (r : ℕ) < m →
          ‖(blockFiniteSection (sshSymbol (-1 / 5) (4 / 3)) m (sshUniformVec m)).ofLp (r, 0)‖ ^ 2 =
            (22 / 15 : ℝ) ^ 2 / (2 * ((m : ℝ) + 1)) := by
        intro r hrm
        rw [blockFiniteSection_apply_coord]
        have hr1_ne : (⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 1)) ≠ r :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase (Finset.univ.erase r) _
            (Finset.mem_erase.mpr ⟨hr1_ne, Finset.mem_univ _⟩)]
        have hzero_rest : ∑ c ∈ (Finset.univ.erase r).erase ⟨(r : ℕ) + 1, by omega⟩,
            ∑ b : Fin 2,
              blochFourierCoeff (sshSymbol (-1 / 5) (4 / 3)) ((c : ℤ) - (r : ℤ)) 0 b *
                sshUniformVec m (c, b) = 0 := by
          refine Finset.sum_eq_zero fun c hc ↦ ?_
          have hc1 := (Finset.mem_erase.mp hc).1
          have hc0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          have hcn1 : (c : ℕ) ≠ (r : ℕ) + 1 := fun h ↦ hc1 (Fin.ext h)
          have hcn0 : (c : ℕ) ≠ (r : ℕ) := fun h ↦ hc0 (Fin.ext h)
          rw [Fin.sum_univ_two, blochFourierCoeff_sshSymbol_local]
          simp [show (c : ℤ) - (r : ℤ) ≠ 0 by omega,
            show (c : ℤ) - (r : ℤ) ≠ 1 by omega]
          split_ifs <;> simp
        rw [hzero_rest, add_zero, Fin.sum_univ_two, Fin.sum_univ_two, sub_self,
          show ((⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 1)) : ℤ) - (r : ℤ) = 1 by dsimp; ring,
          blochFourierCoeff_sshSymbol_local, blochFourierCoeff_sshSymbol_local]
        have hsum : (if (0 : ℤ) = 0 then !![(0 : ℂ), ((-1 / 5 + (4 / 3 : ℝ) / 2 : ℝ) : ℂ);
              ((-1 / 5 - (4 / 3 : ℝ) / 2 : ℝ) : ℂ), 0]
            else if (0 : ℤ) = 1 then !![0, 1; 0, 0] else if (0 : ℤ) = -1 then !![0, 0; 1, 0] else 0)
            0 0 * sshUniformVec m (r, 0) +
          (if (0 : ℤ) = 0 then !![(0 : ℂ), ((-1 / 5 + (4 / 3 : ℝ) / 2 : ℝ) : ℂ);
              ((-1 / 5 - (4 / 3 : ℝ) / 2 : ℝ) : ℂ), 0]
            else if (0 : ℤ) = 1 then !![0, 1; 0, 0] else if (0 : ℤ) = -1 then !![0, 0; 1, 0] else 0)
            0 1 * sshUniformVec m (r, 1) +
          ((if (1 : ℤ) = 0 then !![(0 : ℂ), ((-1 / 5 + (4 / 3 : ℝ) / 2 : ℝ) : ℂ);
              ((-1 / 5 - (4 / 3 : ℝ) / 2 : ℝ) : ℂ), 0]
            else if (1 : ℤ) = 1 then !![0, 1; 0, 0] else if (1 : ℤ) = -1 then !![0, 0; 1, 0] else 0)
            0 0 * sshUniformVec m (⟨(r : ℕ) + 1, by omega⟩, 0) +
          (if (1 : ℤ) = 0 then !![(0 : ℂ), ((-1 / 5 + (4 / 3 : ℝ) / 2 : ℝ) : ℂ);
              ((-1 / 5 - (4 / 3 : ℝ) / 2 : ℝ) : ℂ), 0]
            else if (1 : ℤ) = 1 then !![0, 1; 0, 0] else if (1 : ℤ) = -1 then !![0, 0; 1, 0] else 0)
            0 1 * sshUniformVec m (⟨(r : ℕ) + 1, by omega⟩, 1)) =
            (((22 / 15 : ℝ) * (Real.sqrt (2 * ((m : ℝ) + 1)))⁻¹ : ℝ) : ℂ) := by
          simp [sshUniformVec_apply]
          ring
        rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))]
        ring
      have hge : (∑ r : Fin (m + 1),
          if (r : ℕ) < m then (22 / 15 : ℝ) ^ 2 / (2 * ((m : ℝ) + 1)) else 0) ≤
          ∑ r : Fin (m + 1), ∑ b : Fin 2,
            ‖(blockFiniteSection (sshSymbol (-1 / 5) (4 / 3)) m (sshUniformVec m)).ofLp (r,
              b)‖ ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [Fin.sum_univ_two]
        have hb1 : 0 ≤
            ‖(blockFiniteSection (sshSymbol (-1 / 5) (4 / 3)) m
              (sshUniformVec m)).ofLp (r, 1)‖ ^ 2 :=
          sq_nonneg _
        by_cases hrm : (r : ℕ) < m
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrm h), hterm r hrm]
          exact le_add_of_nonneg_right hb1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrm)]
          exact add_nonneg (sq_nonneg _) hb1
      have hsum_val : (∑ r : Fin (m + 1),
          if (r : ℕ) < m then (22 / 15 : ℝ) ^ 2 / (2 * ((m : ℝ) + 1)) else 0) =
          (22 / 15 : ℝ) ^ 2 * (m : ℝ) / (2 * ((m : ℝ) + 1)) := by
        rw [Fin.sum_univ_eq_sum_range
            (fun k : ℕ ↦ if k < m then (22 / 15 : ℝ) ^ 2 / (2 * ((m : ℝ) + 1)) else 0) (m + 1),
          Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m)), add_zero]
        have hcongr : (∑ k ∈ Finset.range m,
            if k < m then (22 / 15 : ℝ) ^ 2 / (2 * ((m : ℝ) + 1)) else 0) =
            ∑ _ ∈ Finset.range m, (22 / 15 : ℝ) ^ 2 / (2 * ((m : ℝ) + 1)) :=
          Finset.sum_congr rfl fun k hk ↦
            ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hk) h)
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      have hm14 : (14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hfrac : (1 : ℝ) ^ 2 ≤ (22 / 15 : ℝ) ^ 2 * (m : ℝ) / (2 * ((m : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hsq
  have hge1 : (1 : ℝ) ≤ (0 : ℝ) := ge_of_tendsto hlim hlb
  norm_num at hge1

/-- Under the detuned SSH Hamiltonian (`t_1 = -0.1`, `γ = 4 / 3`), the `t_1 = -0.2` hidden zero
mode `sshNormalizedRightVec (-1 / 5) (4 / 3)` fails to be a hidden zero mode (line 318, Fig. 5
lower panel). -/
theorem ssh_detuned_not_hiddenZeroMode :
    ¬IsHiddenZeroModeSeq (fun m ↦ blockFiniteSection (sshSymbol (-1 / 10) (4 / 3)) m)
      (sshNormalizedRightVec (-1 / 5) (4 / 3)) := by
  rw [isHiddenZeroModeSeq_iff]
  rintro ⟨_, _, hlim⟩
  have hsub : |(-1 / 5 : ℝ) + (4 / 3 : ℝ) / 2| < 1 := by norm_num
  have hspos : 0 < Real.sqrt (1 - (-1 / 5 + (4 / 3 : ℝ) / 2) ^ 2) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hlb : ∀ᶠ m in atTop,
      (1 / 20 : ℝ) ≤ ‖blockFiniteSection (sshSymbol (-1 / 10) (4 / 3)) m
        (sshNormalizedRightVec (-1 / 5) (4 / 3) m)‖ := by
    rw [eventually_atTop]
    refine ⟨1, fun m hm ↦ ?_⟩
    have hcoord0 : blockFiniteSection (sshSymbol (-1 / 10) (4 / 3)) m
        (sshNormalizedRightVec (-1 / 5) (4 / 3) m) (0, 0) =
        ((‖sshTruncatedRightVec (-1 / 5) (4 / 3) m‖⁻¹ *
          ((1 / 10 : ℝ) * Real.sqrt (1 - (-1 / 5 + (4 / 3 : ℝ) / 2) ^ 2)) : ℝ) : ℂ) := by
      rw [blockFiniteSection_apply_coord]
      have h01 : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
        ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (m + 1))) _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ c ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase ⟨1, by omega⟩,
          ∑ b : Fin 2,
            blochFourierCoeff (sshSymbol (-1 / 10) (4 / 3))
              ((c : ℤ) - ((0 : Fin (m + 1)) : ℤ)) 0 b *
              sshNormalizedRightVec (-1 / 5) (4 / 3) m (c, b) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hc1 : c ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hc).1
        have hc0 : c ≠ (0 : Fin (m + 1)) := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hcn1 : (c : ℕ) ≠ 1 := fun h ↦ hc1 (Fin.ext h)
        rw [Fin.sum_univ_two, blochFourierCoeff_sshSymbol_local]
        simp [hc0, show (c : ℤ) ≠ 1 by omega, show (c : ℤ) ≠ -1 by omega]
      rw [hrest, add_zero, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [sshNormalizedRightVec_def, Complex.real_smul, blochFourierCoeff_sshSymbol_local]
      ring
    have hnorm0 : (1 / 20 : ℝ) ≤ ‖blockFiniteSection (sshSymbol (-1 / 10) (4 / 3)) m
        (sshNormalizedRightVec (-1 / 5) (4 / 3) m) (0, 0)‖ := by
      rw [hcoord0, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        abs_of_nonneg (by positivity)]
      have hinv1 : (1 : ℝ) ≤ ‖sshTruncatedRightVec (-1 / 5) (4 / 3) m‖⁻¹ :=
        (one_le_inv₀ (lt_of_lt_of_le hspos (norm_sshTruncatedRightVec_ge hsub m))).mpr
          (norm_sshTruncatedRightVec_le_one hsub m)
      have hsq_val : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (-1 / 5 + (4 / 3 : ℝ) / 2) ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      calc
        (1 / 20 : ℝ) ≤ 1 * ((1 / 10 : ℝ) * (1 / 2)) := by norm_num
        _ ≤ ‖sshTruncatedRightVec (-1 / 5) (4 / 3) m‖⁻¹ *
              ((1 / 10 : ℝ) * Real.sqrt (1 - (-1 / 5 + (4 / 3 : ℝ) / 2) ^ 2)) := by
            refine mul_le_mul hinv1 ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hsq_val (by norm_num)
    exact hnorm0.trans (PiLp.norm_apply_le _ (0, 0))
  have hge : (1 / 20 : ℝ) ≤ (0 : ℝ) := ge_of_tendsto hlim hlb
  norm_num at hge

end SSHLoschmidt

end Papers.arxiv_2405_09728

end
end
