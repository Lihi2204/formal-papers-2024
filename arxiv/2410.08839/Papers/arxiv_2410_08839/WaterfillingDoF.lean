module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Agustin, Xavier Mestre, "Exploiting
   Multiple Polarizations in Extra Large Holographic MIMO", arXiv:2410.08839 (v1),
   https://arxiv.org/abs/2410.08839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08839.Defs
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.Analysis.Matrix.Fischer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Waterfilling Optimality, Degrees of Freedom, Continuity, and High-SNR Asymptotics

Formalizes Section III and spectral/high-SNR capacity results of Section IV from
Adrian Agustin and Xavier Mestre, *"Exploiting Multiple Polarizations in Extra Large Holographic
MIMO"* (`arXiv:2410.08839v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_08839

open Filter InformationTheory PaperLib.InformationTheory
open scoped BigOperators Matrix ComplexOrder Topology

private lemma posSemidef_ofReal_smul {n : Type*} {c : ℝ} {A : Matrix n n ℂ}
    (hc : 0 ≤ c) (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  rw [← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul]; exact hA.smul hc

private lemma diag_nonneg_of_self_mul_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) : 0 ≤ ((A * Aᴴ) i i).re ∧ 0 = ((A * Aᴴ) i i).im :=
  Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose A).diag_nonneg

private lemma diagonal_ofReal_conjTranspose {n : ℕ} (f : Fin n → ℝ) :
    (Matrix.diagonal (fun i ↦ (f i : ℂ)))ᴴ = Matrix.diagonal (fun i ↦ (f i : ℂ)) := by
  ext a b; by_cases hab : a = b <;> simp [hab, Ne.symm]

private lemma eigenvalues_congr {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues = hB.eigenvalues := by subst hAB; rfl

private lemma eigenvalues₀_congr {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst hAB; rfl

/-! ### 1. Gramian Positivity and SNR Normalization (`sec:NumStreams`) -/

section GramiansAndSNR

/-- The unnormalized channel Gramian `H * Hᴴ` is positive semidefinite. -/
theorem channelGramian_posSemidef {r c : Type*} [Finite r] [Fintype c] (H : Matrix r c ℂ) :
    (channelGramian H).PosSemidef :=
  channelGramian_def H ▸ Matrix.posSemidef_self_mul_conjTranspose H

/-- The radiative-approximation Gramian `\mathcal{W}` is positive semidefinite. -/
theorem radiativeGramian_posSemidef (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) :
    (radiativeGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi).PosSemidef :=
  radiativeGramian_def K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi ▸ Matrix.posSemidef_sum _ fun _ _ ↦
    posSemidef_ofReal_smul (div_nonneg (sq_nonneg _) (by rw [distSq_def]; positivity))
      (Matrix.posSemidef_self_mul_conjTranspose _)

/-- The normalized radiative Gramian `W` is positive semidefinite. -/
theorem normGramian_posSemidef (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ : ℝ) : (normGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀).PosSemidef :=
  normGramian_def K M tPol rPol ht hr Δ_T x₀ y₀ z₀ ▸ Matrix.posSemidef_sum _ fun _ _ ↦
    posSemidef_ofReal_smul (by rw [distSq_def]; positivity)
      (Matrix.posSemidef_self_mul_conjTranspose _)

/-- The radiative Gramian equals a scalar multiple of `normGramian` when `centerDist ≠ 0`. -/
theorem normGramian_eq_smul_radiativeGramian (K M tPol rPol : ℕ) (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) (hD : centerDist x₀ y₀ z₀ ≠ 0) :
    radiativeGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi =
      ((((‖xi‖ / lam) ^ 2 * (((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ)) /
        centerDist x₀ y₀ z₀ ^ 2 : ℝ)) : ℂ) •
        normGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀ := by
  have hDsq : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 ≠ 0 := by rwa [← centerDist_sq, ne_eq, sq_eq_zero_iff]
  have hN : (((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [radiativeGramian_def, normGramian_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun km _ ↦ ?_
  rw [smul_smul, ← Complex.ofReal_mul]; congr 2; rw [centerDist_sq]
  by_cases hr2 : distSq Δ_T x₀ y₀ z₀ km.1.1 km.2.1 = 0 <;> [simp [hr2]; field_simp]

/-- Reference SNR factorizes as the scaled per-chain transmit SNR times the Gramian factor. -/
theorem snr0_eq_scaledTxPower_mul (Pbar σSq : ℝ) (K M tPol : ℕ) (xi : ℂ) (lam D : ℝ) :
    snr0 Pbar σSq tPol xi lam D = (scaledTxPower Pbar K M tPol / σSq) *
      ((‖xi‖ / lam) ^ 2 * (((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ)) / D ^ 2) := by
  rw [snr0_def, scaledTxPower_def]
  have hKM : (((2 * M + 1 : ℕ) : ℝ) * ((2 * K + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  by_cases ht : (tPol : ℝ) = 0; · simp [ht]
  by_cases hσ : σSq = 0; · simp [hσ]
  by_cases hD : D = 0 <;> [simp [hD]; field_simp]

end GramiansAndSNR

/-! ### 2. Equivalence Invariance, Sorted Eigenvalues, and Scaling -/

section WaterfillingInvariance

/-- Reindexing subchannels by an equivalence preserves the waterfilling waterlevel. -/
theorem waterfillLevel_equiv {M N : ℕ} (e : Fin M ≃ Fin N) (g : Fin N → ℝ) (snr : ℝ) :
    waterfillLevel (g ∘ e) snr = waterfillLevel g snr := by
  by_cases hsnr : 0 < snr; swap
  · push Not at hsnr; rw [waterfillLevel_of_nonpos _ hsnr, waterfillLevel_of_nonpos _ hsnr]
  by_cases hg : ∃ i, 0 < g i; swap
  · push Not at hg; rw [waterfillLevel_eq_zero_of_nonpos_gains (g := g ∘ e)
      (fun i ↦ hg (e i)) snr, waterfillLevel_eq_zero_of_nonpos_gains hg snr]
  exact waterfillLevel_unique _ hsnr (by
    rw [waterfillTotalPower_def]; simp_rw [Function.comp_apply]
    rw [Equiv.sum_comp e (fun i ↦ waterfillPower (waterfillLevel g snr) (g i)),
      ← waterfillTotalPower_def, waterfillTotalPower_waterfillLevel g hg hsnr])

/-- Reindexing subchannels by an equivalence preserves the waterfilling capacity. -/
theorem waterfillCapacity_equiv {M N : ℕ} (e : Fin M ≃ Fin N) (g : Fin N → ℝ) (snr : ℝ) :
    waterfillCapacity (g ∘ e) snr = waterfillCapacity g snr := by
  rw [waterfillCapacity_def, waterfillCapacity_def, waterfillLevel_equiv]
  exact Equiv.sum_comp e fun i ↦
    Real.logb 2 (1 + waterfillPower (waterfillLevel g snr) (g i) * g i)

/-- Permuting subchannels preserves the waterfilling waterlevel. -/
theorem waterfillLevel_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : Fin N → ℝ) (snr : ℝ) :
    waterfillLevel (g ∘ σ) snr = waterfillLevel g snr := waterfillLevel_equiv σ g snr

/-- Permuting subchannels preserves the waterfilling capacity. -/
theorem waterfillCapacity_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : Fin N → ℝ) (snr : ℝ) :
    waterfillCapacity (g ∘ σ) snr = waterfillCapacity g snr := waterfillCapacity_equiv σ g snr

/-- Waterfilling capacity of `eigenvalues₀` equals that of Mathlib's `eigenvalues`. -/
theorem waterfillCapacity_eigenvalues₀_eq_eigenvalues {r : ℕ} {W : Matrix (Fin r) (Fin r) ℂ}
    (hW : W.IsHermitian) (snr : ℝ) :
    waterfillCapacity hW.eigenvalues₀ snr = waterfillCapacity hW.eigenvalues snr :=
  (show hW.eigenvalues₀ = hW.eigenvalues ∘ Fintype.equivOfCardEq (Fintype.card_fin _) from
    funext fun i ↦ (hW.eigenvalues_apply_equivOfCardEq i).symm) ▸ waterfillCapacity_equiv _ _ snr

/-- For a square `N × N` channel `H`, `waterfillCapacity` matches `mimoWaterfillCapacity`. -/
theorem waterfillCapacity_eigenvalues₀_eq_mimoWaterfillCapacity {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (snr : ℝ) :
    waterfillCapacity (channelGramian_posSemidef H).isHermitian.eigenvalues₀ snr =
      mimoWaterfillCapacity H snr := by
  rw [waterfillCapacity_eigenvalues₀_eq_eigenvalues, mimoWaterfillCapacity_def, gramEigenvalues_def]
  exact congrArg (waterfillCapacity · snr) (eigenvalues_congr (channelGramian_def H) _ _)

/-- Scaling a Hermitian matrix by a real scalar `c ≥ 0` scales all `eigenvalues₀` by `c`. -/
theorem eigenvalues₀_smul_of_nonneg {r : ℕ} {W : Matrix (Fin r) (Fin r) ℂ}
    (hW : W.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hcW : ((c : ℂ) • W).IsHermitian) :
    hcW.eigenvalues₀ = fun i ↦ c * hW.eigenvalues₀ i := by
  let U : Matrix (Fin r) (Fin r) ℂ := hW.eigenvectorUnitary
  let g : Fin (Fintype.card (Fin r)) → ℝ := fun i ↦ c * hW.eigenvalues₀ i
  have hchar : ((c : ℂ) • W).charpoly =
      ∏ i : Fin (Fintype.card (Fin r)), (Polynomial.X - Polynomial.C (g i : ℂ)) := by
    rw [show (c : ℂ) • W =
        U * Matrix.diagonal (fun i ↦ ((c * hW.eigenvalues i : ℝ) : ℂ)) * star U by
        conv_lhs => rw [show W = U * Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) * star U
          from by simpa [U, Unitary.conjStarAlgAut_apply] using hW.spectral_theorem,
          ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp
        hW.eigenvectorUnitary.prop, Matrix.one_mul, Matrix.charpoly_diagonal]
    exact (Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _)) _).symm.trans
      (Finset.prod_congr rfl fun i _ ↦ by rw [hW.eigenvalues_apply_equivOfCardEq])
  rw [← List.ofFn_inj, ← hcW.sort_roots_charpoly_eq_eigenvalues₀, hchar, Polynomial.roots_prod]
  · simp_rw [Polynomial.roots_X_sub_C]
    rw [Multiset.bind_singleton, Fin.univ_val_map, Multiset.map_coe, Multiset.coe_sort,
      List.map_ofFn, show (RCLike.re ∘ fun i ↦ (g i : ℂ)) = g from funext fun _ ↦ by simp]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact (hW.eigenvalues₀_antitone.const_mul hc).sortedGE_ofFn)
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- Scaling subchannel gains by `c > 0` transfers `c` from gains to the SNR budget. -/
theorem waterfillCapacity_smul_eq {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    waterfillCapacity (fun i ↦ c * γ i) p = waterfillCapacity γ (c * p) := by
  have hpow (ν g : ℝ) : waterfillPower (ν / c) (c * g) = c⁻¹ * waterfillPower ν g := by
    by_cases hg : 0 < g
    · simp only [waterfillPower_apply, hg, mul_pos hc hg, ↓reduceIte,
        mul_max_of_nonneg _ _ (inv_pos.mpr hc).le, mul_zero]; congr 1; field_simp
    · simp [waterfillPower_apply, hg, (mul_pos_iff_of_pos_left hc).not.mpr hg]
  by_cases hcase : 0 < p ∧ ∃ i, 0 < γ i
  · rw [waterfillCapacity_def, waterfillCapacity_def, show waterfillLevel (fun i ↦ c * γ i) p =
        waterfillLevel γ (c * p) / c from waterfillLevel_unique _ hcase.1 (by
      rw [waterfillTotalPower_def]; simp_rw [hpow, ← Finset.mul_sum, ← waterfillTotalPower_def,
        waterfillTotalPower_waterfillLevel γ hcase.2 (mul_pos hc hcase.1)]; field_simp)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hpow]; congr 2; field_simp
  · by_cases hp0 : p = 0; · simp [hp0]
    simp [waterfillCapacity_def, funext fun i ↦ le_antisymm
      (not_lt.mp fun h ↦ hcase ⟨lt_of_le_of_ne hp (Ne.symm hp0), i, h⟩) (hγ i)]

/-- Equivalence of `radiativeGramian` and `normGramian` capacities (`eq:capacity_normalized`). -/
theorem waterfillCapacity_radiative_eq_normGramian (K M tPol rPol : ℕ) (ht : tPol ≤ 3)
    (hr : rPol ≤ 3) (Δ_T x₀ y₀ z₀ lam Pbar σSq : ℝ) (xi : ℂ) (hlam : 0 < lam)
    (hxi : xi ≠ 0) (hD : 0 < centerDist x₀ y₀ z₀) (hP : 0 ≤ Pbar) (hσ : 0 < σSq)
    (htPol : 0 < tPol) :
    waterfillCapacity (radiativeGramian_posSemidef K M tPol rPol ht hr
        Δ_T x₀ y₀ z₀ lam xi).isHermitian.eigenvalues₀ (scaledTxPower Pbar K M tPol / σSq) =
      waterfillCapacity (normGramian_posSemidef K M tPol rPol ht hr
          Δ_T x₀ y₀ z₀).isHermitian.eigenvalues₀
        (snr0 Pbar σSq tPol xi lam (centerDist x₀ y₀ z₀)) := by
  let c : ℝ := (‖xi‖ / lam) ^ 2 * (((2 * K + 1 : ℕ) : ℝ) * ((2 * M + 1 : ℕ) : ℝ)) /
    centerDist x₀ y₀ z₀ ^ 2
  have hc : 0 < c := by have := norm_pos_iff.mpr hxi; positivity
  have hgram :=
    normGramian_eq_smul_radiativeGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi hD.ne'
  have hnorm := normGramian_posSemidef K M tPol rPol ht hr Δ_T x₀ y₀ z₀
  have hcW : ((c : ℂ) • normGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀).IsHermitian := hgram ▸
    (radiativeGramian_posSemidef K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi).isHermitian
  rw [(eigenvalues₀_congr hgram _ hcW).trans
      (eigenvalues₀_smul_of_nonneg hnorm.isHermitian hc.le hcW),
    waterfillCapacity_smul_eq hnorm.eigenvalues₀_nonneg hc
      (by rw [scaledTxPower_def]; positivity), mul_comm c _, ← snr0_eq_scaledTxPower_mul]

end WaterfillingInvariance

/-! ### 3. Waterfilling Optimality and Optimal Precoder Construction (`sec:NumStreams`) -/

section OptimalityAndAchievability

private lemma gram_spectral_factor {r c : ℕ} (H : Matrix (Fin r) (Fin c) ℂ) :
    let hH := (channelGramian_posSemidef H).isHermitian
    ∃ V : Matrix (Fin r) (Fin c) ℂ,
      Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ)) * V =
        (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ * H ∧
      V * Vᴴ = Matrix.diagonal (fun i ↦ if 0 < hH.eigenvalues i then (1 : ℂ) else 0) ∧
      (V * Vᴴ) * V = V := by
  set hH := (channelGramian_posSemidef H).isHermitian; set γ := hH.eigenvalues
  set U : Matrix (Fin r) (Fin r) ℂ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hAA : (Uᴴ * H) * (Uᴴ * H)ᴴ = Matrix.diagonal (fun i ↦ (γ i : ℂ)) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Uᴴ,
      ← Matrix.mul_assoc H, show H * Hᴴ = U * Matrix.diagonal (RCLike.ofReal ∘ γ) * star U by
        simpa [U, γ, channelGramian_def, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem,
      ← Matrix.star_eq_conjTranspose, Matrix.mul_assoc (U * _), hU1, Matrix.mul_one,
      ← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]; rfl
  let Dinv := Matrix.diagonal fun i ↦ ((if 0 < γ i then (Real.sqrt (γ i))⁻¹ else 0 : ℝ) : ℂ)
  let V : Matrix (Fin r) (Fin c) ℂ := Dinv * (Uᴴ * H)
  have hVV : V * Vᴴ = Matrix.diagonal (fun i ↦ if 0 < γ i then (1 : ℂ) else 0) := by
    rw [show V * Vᴴ = Dinv * ((Uᴴ * H) * (Uᴴ * H)ᴴ) * Dinv by
        simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [diagonal_ofReal_conjTranspose],
      hAA, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs with hi
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; norm_cast
      rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hi.le, inv_mul_cancel₀ hi.ne']
    · simp
  refine ⟨V, ?_, hVV, by
    rw [hVV, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]; congr 2; ext i; split_ifs <;> simp⟩
  ext i j; rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : 0 < γ i
  · simp only [hi, ↓reduceIte, ← Complex.ofReal_mul]; dsimp only [γ]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hi).ne', Complex.ofReal_one, one_mul]
  · simp only [hi, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul]
    have h0 := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ (M i i).re) hAA
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, Matrix.diagonal_apply_eq,
      le_antisymm (not_lt.mp hi) ((channelGramian_posSemidef H).eigenvalues_nonneg i)] at h0
    exact (norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp h0 j (Finset.mem_univ j)))).symm

private lemma trace_re_mul_normalized_le {r c : ℕ} (V : Matrix (Fin r) (Fin c) ℂ)
    (hVVV : (V * Vᴴ) * V = V) (F : Matrix (Fin c) (Fin r) ℂ) :
    (V * (F * Fᴴ) * Vᴴ).trace.re ≤ (F * Fᴴ).trace.re := by
  let Q : Matrix (Fin c) (Fin c) ℂ := 1 - Vᴴ * V
  have hQ : Q * Qᴴ = Q := by
    rw [show Qᴴ = Q by simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc V Vᴴ V, hVVV]; abel
  have hdiff :
      (F * Fᴴ).trace - (V * (F * Fᴴ) * Vᴴ).trace = ((Fᴴ * Q) * (Fᴴ * Q)ᴴ).trace := by
    rw [show (V * (F * Fᴴ) * Vᴴ).trace = (F * Fᴴ * (Vᴴ * V)).trace by
      rw [Matrix.mul_assoc V, Matrix.trace_mul_comm, Matrix.mul_assoc]]
    conv_rhs => rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc Fᴴ Q, ← Matrix.mul_assoc Q Qᴴ F, hQ, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.trace_mul_comm Q]
    rw [show Q = 1 - Vᴴ * V from rfl, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  linarith [(Complex.sub_re _ _).symm.trans (congrArg Complex.re hdiff), show 0 ≤
    ((Fᴴ * Q) * (Fᴴ * Q)ᴴ).trace.re by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦ (diag_nonneg_of_self_mul_conjTranspose (Fᴴ * Q) i).1]

private lemma exists_pos_eigenvalue_of_ne_zero {r c : ℕ} {H : Matrix (Fin r) (Fin c) ℂ}
    (hHne : H ≠ 0) :
    ∃ i : Fin r, 0 < (channelGramian_posSemidef H).isHermitian.eigenvalues i := by
  by_contra hnone; push Not at hnone
  have h0 : ∑ i : Fin r, ∑ j : Fin c, ‖H i j‖ ^ 2 = 0 := by
    simpa [channelGramian_def, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] using
      show (channelGramian H).trace.re = 0 by
        rw [(channelGramian_posSemidef H).isHermitian.trace_eq_sum_eigenvalues]
        simp [fun i ↦ le_antisymm (hnone i) ((channelGramian_posSemidef H).eigenvalues_nonneg i)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _] at h0
  exact hHne (Matrix.ext fun i j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h0 i (Finset.mem_univ i)) j (Finset.mem_univ j))))

private lemma mimoRate_eq_logb_det_conj {r c : ℕ} (H : Matrix (Fin r) (Fin c) ℂ)
    (F : Matrix (Fin c) (Fin r) ℂ) (σSq : ℝ) :
    let U : Matrix (Fin r) (Fin r) ℂ :=
      (channelGramian_posSemidef H).isHermitian.eigenvectorUnitary
    mimoRate H F σSq = Real.logb 2 (Complex.re ((1 : Matrix (Fin r) (Fin r) ℂ) +
      (σSq⁻¹ : ℂ) • ((Uᴴ * H) * F * Fᴴ * (Uᴴ * H)ᴴ)).det) := by
  intro U; have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp
    (channelGramian_posSemidef H).isHermitian.eigenvectorUnitary.prop
  rw [mimoRate_def, mimoInstCapacity_def,
    show ((1 : Matrix (Fin r) (Fin r) ℂ) + (σSq⁻¹ : ℂ) • (H * F * Fᴴ * Hᴴ)).det =
        (star U * ((1 : Matrix (Fin r) (Fin r) ℂ) + (σSq⁻¹ : ℂ) • (H * F * Fᴴ * Hᴴ)) * U).det
      by rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm (star U).det, ← Matrix.det_mul,
        hU1, Matrix.det_one, one_mul]]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, star_star, hU1]

/-- Waterfilling capacity upper bound (`sec:NumStreams`) on unordered `eigenvalues`. -/
theorem mimoRate_le_waterfillCapacity_eigenvalues {r c : ℕ} (H : Matrix (Fin r) (Fin c) ℂ)
    (F : Matrix (Fin c) (Fin r) ℂ) {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P)
    (hF : (F * Fᴴ).trace.re ≤ P) :
    mimoRate H F σSq ≤
      waterfillCapacity (channelGramian_posSemidef H).isHermitian.eigenvalues (P / σSq) := by
  obtain ⟨V, hDV, _, hVVV⟩ := gram_spectral_factor H
  set hH := (channelGramian_posSemidef H).isHermitian; set γ := hH.eigenvalues
  have hγ_nn := (channelGramian_posSemidef H).eigenvalues_nonneg
  set U : Matrix (Fin r) (Fin r) ℂ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  let Q := V * F; let p : Fin r → ℝ := fun i ↦ ((Q * Qᴴ) i i).re
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (diag_nonneg_of_self_mul_conjTranspose Q i).1
  have hsmul_psd : ((σSq⁻¹ : ℂ) • ((Uᴴ * H) * F * Fᴴ * (Uᴴ * H)ᴴ)).PosSemidef := by
    rw [← Complex.ofReal_inv]; refine posSemidef_ofReal_smul (inv_pos.mpr hσ).le ?_
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      Matrix.posSemidef_self_mul_conjTranspose ((Uᴴ * H) * F)
  have hM_diag (i : Fin r) : ((1 : Matrix (Fin r) (Fin r) ℂ) +
      (σSq⁻¹ : ℂ) • ((Uᴴ * H) * F * Fᴴ * (Uᴴ * H)ᴴ)) i i =
      ((1 + (p i / σSq) * γ i : ℝ) : ℂ) := by
    let D := Matrix.diagonal fun i ↦ (Real.sqrt (γ i) : ℂ)
    rw [show (Uᴴ * H) * F * Fᴴ * (Uᴴ * H)ᴴ = D * (Q * Qᴴ) * D by
      rw [show Uᴴ * H = D * V from hDV.symm]; simp only [Q, Matrix.conjTranspose_mul,
        Matrix.mul_assoc, show Dᴴ = D from diagonal_ofReal_conjTranspose _]]
    have hreal : (Q * Qᴴ) i i = (p i : ℂ) :=
      Complex.ext rfl (diag_nonneg_of_self_mul_conjTranspose Q i).2.symm
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, D,
      Matrix.mul_diagonal, Matrix.diagonal_mul, hreal]
    norm_cast; rw [mul_assoc, mul_left_comm (Real.sqrt (γ i)), Real.mul_self_sqrt (hγ_nn i)]; ring
  have hre := RCLike.re_le_re (Matrix.PosSemidef.one.add hsmul_psd).det_le_prod_diag_of_fischer
  simp only [hM_diag, ← Complex.ofReal_prod, RCLike.re_eq_complex_re, Complex.ofReal_re] at hre
  rw [mimoRate_eq_logb_det_conj H F σSq]
  refine (Real.logb_le_logb_of_le one_lt_two
    (zero_lt_one.trans_le (one_le_re_det_one_add hsmul_psd)) hre).trans ?_
  rw [Real.logb_prod Finset.univ _ fun i _ ↦ by have := hγ_nn i; have := hp_nn i; positivity]
  refine sum_logb_le_waterfillCapacity hγ_nn (div_nonneg hP hσ.le)
    (fun i ↦ div_nonneg (hp_nn i) hσ.le) ?_
  rw [← Finset.sum_div, show ∑ i : Fin r, p i = (V * (F * Fᴴ) * Vᴴ).trace.re by
    simp [p, Q, Matrix.trace, Complex.re_sum, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  exact div_le_div_of_nonneg_right ((trace_re_mul_normalized_le V hVVV F).trans hF) hσ.le

/-- Waterfilling capacity upper bound (`sec:NumStreams`) on `eigenvalues₀`. -/
theorem mimoRate_le_waterfillCapacity {r c : ℕ} (H : Matrix (Fin r) (Fin c) ℂ)
    (F : Matrix (Fin c) (Fin r) ℂ) {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P)
    (hF : (F * Fᴴ).trace.re ≤ P) :
    mimoRate H F σSq ≤
      waterfillCapacity (channelGramian_posSemidef H).isHermitian.eigenvalues₀ (P / σSq) :=
  (waterfillCapacity_eigenvalues₀_eq_eigenvalues _ _).symm ▸
    mimoRate_le_waterfillCapacity_eigenvalues H F hσ hP hF

/-- Square `N × N` waterfilling capacity upper bound in terms of `mimoWaterfillCapacity`. -/
theorem mimoRate_le_mimoWaterfillCapacity {N : ℕ} (H F : Matrix (Fin N) (Fin N) ℂ)
    {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P) (hF : (F * Fᴴ).trace.re ≤ P) :
    mimoRate H F σSq ≤ mimoWaterfillCapacity H (P / σSq) :=
  waterfillCapacity_eigenvalues₀_eq_mimoWaterfillCapacity H (P / σSq) ▸
    mimoRate_le_waterfillCapacity H F hσ hP hF

/-- Existence of a waterfilling-optimal precoder (`sec:NumStreams`) on unordered `eigenvalues`. -/
theorem exists_precoder_mimoRate_eq_waterfillCapacity_eigenvalues {r c : ℕ}
    (H : Matrix (Fin r) (Fin c) ℂ) {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P) :
    ∃ F : Matrix (Fin c) (Fin r) ℂ,
      (F * Fᴴ).trace.re ≤ P ∧ (H ≠ 0 → (F * Fᴴ).trace.re = P) ∧
        mimoRate H F σSq =
          waterfillCapacity (channelGramian_posSemidef H).isHermitian.eigenvalues (P / σSq) := by
  obtain ⟨V, hDV, hVV, _⟩ := gram_spectral_factor H
  set hH := (channelGramian_posSemidef H).isHermitian; set γ := hH.eigenvalues
  set U : Matrix (Fin r) (Fin r) ℂ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  have hγ_nn := (channelGramian_posSemidef H).eigenvalues_nonneg
  let ν := waterfillLevel γ (P / σSq); let w : Fin r → ℝ := fun i ↦ waterfillPower ν (γ i)
  let p : Fin r → ℝ := fun i ↦ σSq * w i
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ mul_nonneg hσ.le (waterfillPower_nonneg ν (γ i))
  let Psqrt := Matrix.diagonal fun i ↦ (Real.sqrt (p i) : ℂ); let F := Vᴴ * Psqrt
  have hFF : Fᴴ * F = Matrix.diagonal (fun i ↦ (p i : ℂ)) := by
    rw [show Fᴴ * F = Psqrt * (V * Vᴴ) * Psqrt by
        simp only [F, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]; rw [diagonal_ofReal_conjTranspose],
      hVV, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext a; split_ifs with ha
    · rw [mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn a)]
    · simp [p, w, le_antisymm (not_lt.mp ha) (hγ_nn a)]
  have htrace_w : (F * Fᴴ).trace.re = σSq * ∑ i : Fin r, w i := by
    rw [Matrix.trace_mul_comm, hFF, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re, p, ← Finset.mul_sum]
  have hsum_w : ∑ i : Fin r, w i = if 0 < P / σSq ∧ ∃ i, 0 < γ i then P / σSq else 0 := by
    split_ifs with hcase; · exact waterfillTotalPower_waterfillLevel γ hcase.2 hcase.1
    have hν0 : ν = 0 := by dsimp only [ν]; rw [waterfillLevel_def]; split_ifs; rfl
    simp only [w, hν0, waterfillPower_of_nonpos_level le_rfl, Finset.sum_const_zero]
  refine ⟨F, by rw [htrace_w, hsum_w]; split_ifs <;>
    [exact (mul_div_cancel₀ _ hσ.ne').le; simp [hP]], fun hHne ↦ ?_, ?_⟩
  · rw [htrace_w, hsum_w]; split_ifs with hc; · exact mul_div_cancel₀ P hσ.ne'
    by_cases hP0 : P = 0; · simp [hP0]
    exact False.elim (hc ⟨div_pos (lt_of_le_of_ne hP (Ne.symm hP0)) hσ,
      exists_pos_eigenvalue_of_ne_zero hHne⟩)
  · have hW0 : (Uᴴ * H) * F =
        Matrix.diagonal (fun i ↦ ((Real.sqrt (γ i) * Real.sqrt (p i) : ℝ) : ℂ)) := by
      rw [← hDV, show F = Vᴴ * Psqrt from rfl, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ Psqrt,
        hVV, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext a; split_ifs with ha <;>
        [simp [← Complex.ofReal_mul]; simp [le_antisymm (not_lt.mp ha) (hγ_nn a)]]
    have hdiag : (1 : Matrix (Fin r) (Fin r) ℂ) +
        (σSq⁻¹ : ℂ) • ((Uᴴ * H) * F * Fᴴ * (Uᴴ * H)ᴴ) =
        Matrix.diagonal (fun i ↦ ((1 + w i * γ i : ℝ) : ℂ)) := by
      rw [show (Uᴴ * H) * F * Fᴴ * (Uᴴ * H)ᴴ = ((Uᴴ * H) * F) * ((Uᴴ * H) * F)ᴴ by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
        hW0, diagonal_ofReal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext a b; by_cases hab : a = b
      · subst hab; simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          smul_eq_mul, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
        norm_cast; dsimp only [p]; rw [mul_mul_mul_comm, Real.mul_self_sqrt (hγ_nn a),
          Real.mul_self_sqrt (hp_nn a)]; field_simp; ring
      · simp [hab]
    rw [mimoRate_eq_logb_det_conj H F σSq, hdiag, Matrix.det_diagonal, ← Complex.ofReal_prod,
      Complex.ofReal_re, waterfillCapacity_def]
    exact Real.logb_prod Finset.univ _ fun i _ ↦ (by
      have := waterfillPower_nonneg ν (γ i); have := hγ_nn i
      positivity : (1 + w i * γ i : ℝ) ≠ 0)

/-- Existence of a waterfilling-optimal precoder (`sec:NumStreams`) on `eigenvalues₀`. -/
theorem exists_precoder_mimoRate_eq_waterfillCapacity {r c : ℕ}
    (H : Matrix (Fin r) (Fin c) ℂ) {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P) :
    ∃ F : Matrix (Fin c) (Fin r) ℂ,
      (F * Fᴴ).trace.re ≤ P ∧ (H ≠ 0 → (F * Fᴴ).trace.re = P) ∧
        mimoRate H F σSq =
          waterfillCapacity (channelGramian_posSemidef H).isHermitian.eigenvalues₀ (P / σSq) :=
  (waterfillCapacity_eigenvalues₀_eq_eigenvalues _ _).symm ▸
    exists_precoder_mimoRate_eq_waterfillCapacity_eigenvalues H hσ hP

/-- Existence of a waterfilling-optimal precoder `F` achieving `mimoWaterfillCapacity`. -/
theorem exists_precoder_mimoRate_eq_mimoWaterfillCapacity {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P) :
    ∃ F : Matrix (Fin N) (Fin N) ℂ,
      (F * Fᴴ).trace.re ≤ P ∧ (H ≠ 0 → (F * Fᴴ).trace.re = P) ∧
        mimoRate H F σSq = mimoWaterfillCapacity H (P / σSq) :=
  waterfillCapacity_eigenvalues₀_eq_mimoWaterfillCapacity H (P / σSq) ▸
    exists_precoder_mimoRate_eq_waterfillCapacity H hσ hP

end OptimalityAndAchievability

/-! ### 4. Degrees of Freedom and Active Stream Thresholds (`sec:NumStreams`) -/

section DoFAndActiveStreams

private lemma eventually_waterfillCapacity_eq_sum_logb {N : ℕ} {γ : Fin N → ℝ}
    (hpos : ∃ i, 0 < γ i) :
    ∀ᶠ snr : ℝ in atTop, waterfillCapacity γ snr =
      ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ 0 < γ i, Real.logb 2
        (((snr + ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ 0 < γ j, (γ j)⁻¹) /
          ((Finset.univ.filter fun i : Fin N ↦ 0 < γ i).card : ℝ)) * γ i) := by
  let A := Finset.univ.filter fun i : Fin N ↦ 0 < γ i
  have hA_ne : A.Nonempty :=
    ⟨hpos.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.choose_spec⟩⟩
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  refine Filter.eventually_atTop.mpr
    ⟨max 1 ((A.card : ℝ) * (A.inf' hA_ne γ)⁻¹ - ∑ i ∈ A, (γ i)⁻¹), fun snr hsnr ↦ ?_⟩
  let ν := (snr + ∑ j ∈ A, (γ j)⁻¹) / (A.card : ℝ)
  have hν_ge : ∀ i ∈ A, (γ i)⁻¹ ≤ ν := fun i hi ↦ (inv_anti₀
    ((Finset.lt_inf'_iff hA_ne).mpr fun _ hj ↦ (Finset.mem_filter.mp hj).2)
    (Finset.inf'_le γ hi)).trans (by
      dsimp only [ν]; rw [le_div_iff₀ hA_pos, mul_comm]; linarith [(le_max_right _ _).trans hsnr])
  have hpow (i : Fin N) : waterfillPower ν (γ i) = if i ∈ A then ν - (γ i)⁻¹ else 0 := by
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte, waterfillPower_apply, (Finset.mem_filter.mp hi).2,
        max_eq_left (sub_nonneg.mpr (hν_ge i hi))]
    · simp only [hi, ↓reduceIte, waterfillPower_eq_zero_of_nonpos
        (not_lt.mp fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))]
  have hlev : waterfillLevel γ snr = ν := waterfillLevel_unique γ
      (zero_lt_one.trans_le ((le_max_left _ _).trans hsnr)) (by
    rw [waterfillTotalPower_def]; simp_rw [hpow, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; dsimp only [ν]
    field_simp [hA_pos.ne']; ring)
  rw [waterfillCapacity_def, hlev]
  simp_rw [show ∀ i : Fin N, Real.logb 2 (1 + waterfillPower ν (γ i) * γ i) =
      if i ∈ A then Real.logb 2 (ν * γ i) else 0 from fun i ↦ by
    rw [hpow]; split_ifs with hi
    · have hgi : 0 < γ i := (Finset.mem_filter.mp hi).2; congr 1; field_simp; ring
    · simp, Finset.sum_ite_mem, Finset.univ_inter]; rfl

/-- High-SNR Degrees-of-Freedom limit (`eq:dof`):
`waterfillCapacity γ snr / log₂ snr → #{0 < γ}`. -/
theorem tendsto_waterfillCapacity_div_logb {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    Tendsto (fun snr ↦ waterfillCapacity γ snr / Real.logb 2 snr) atTop
      (𝓝 (((Finset.univ.filter fun i : Fin N ↦ 0 < γ i).card : ℕ) : ℝ)) := by
  by_cases hpos : ∃ i, 0 < γ i
  · let A := Finset.univ.filter fun i : Fin N ↦ 0 < γ i; let Sinv := ∑ i ∈ A, (γ i)⁻¹
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr
      (Finset.Nonempty.card_pos ⟨hpos.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hpos.choose_spec⟩⟩)
    have hS : 0 ≤ Sinv :=
      Finset.sum_nonneg fun j hj ↦ (inv_pos.mpr (Finset.mem_filter.mp hj).2).le
    have hsum := tendsto_finsetSum A fun i hi ↦ show Tendsto (fun snr ↦
        Real.logb 2 (((snr + Sinv) / (A.card : ℝ)) * γ i) / Real.logb 2 snr) atTop (𝓝 1) from by
      have hgi : 0 < γ i := (Finset.mem_filter.mp hi).2
      have h1 : Tendsto (fun snr : ℝ ↦ (1 + Sinv / snr) * (γ i / (A.card : ℝ))) atTop
          (𝓝 (1 * (γ i / (A.card : ℝ)))) := (add_zero (1 : ℝ) ▸ (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_id))).mul_const _
      refine (add_zero (1 : ℝ) ▸ tendsto_const_nhds.add (((h1.log (by positivity)).div_const
        (Real.log 2)).div_atTop (Real.tendsto_log_atTop.atTop_div_const
          (Real.log_pos one_lt_two)))).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 1] with snr hs1
      have hsnr : 0 < snr := zero_lt_one.trans hs1
      rw [show ((snr + Sinv) / (A.card : ℝ)) * γ i =
            snr * ((1 + Sinv / snr) * (γ i / (A.card : ℝ))) by field_simp,
        Real.logb_mul hsnr.ne' (by positivity), add_div,
        div_self (Real.logb_pos one_lt_two hs1).ne']; simp only [Real.logb]
    simp_rw [← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum.congr' ((eventually_waterfillCapacity_eq_sum_logb hpos).mono fun _ h ↦ by
      dsimp only [A, Sinv]; rw [h])
  · push Not at hpos; simp [waterfillCapacity_def, fun i ↦ le_antisymm (hpos i) (hγ i)]

/-- Degrees of Freedom of a positive-semidefinite Gram matrix `W` equal `W.rank`. -/
theorem tendsto_posSemidef_waterfillCapacity_div_logb {r : ℕ} {W : Matrix (Fin r) (Fin r) ℂ}
    (hW : W.PosSemidef) :
    Tendsto (fun snr ↦ waterfillCapacity hW.isHermitian.eigenvalues₀ snr / Real.logb 2 snr)
      atTop (𝓝 (W.rank : ℝ)) := by
  rw [hW.isHermitian.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
  simpa only [Finset.card_filter, lt_iff_le_and_ne, hW.eigenvalues₀_nonneg, ne_comm,
    true_and] using tendsto_waterfillCapacity_div_logb hW.eigenvalues₀_nonneg

/-- Degrees of Freedom of a rectangular MIMO channel `H` equal `H.rank` (`eq:dof`). -/
theorem tendsto_channelGramian_waterfillCapacity_div_logb {r c : ℕ}
    (H : Matrix (Fin r) (Fin c) ℂ) :
    Tendsto (fun snr ↦ waterfillCapacity (channelGramian_posSemidef H).isHermitian.eigenvalues₀
        snr / Real.logb 2 snr) atTop (𝓝 (H.rank : ℝ)) := by
  simpa only [channelGramian_def, Matrix.rank_self_mul_conjTranspose] using
    tendsto_posSemidef_waterfillCapacity_div_logb (channelGramian_posSemidef H)

/-- Degrees of Freedom for `mimoWaterfillCapacity H` on a square channel equal `H.rank`. -/
theorem tendsto_mimoWaterfillCapacity_div_logb {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    Tendsto (fun snr ↦ mimoWaterfillCapacity H snr / Real.logb 2 snr) atTop (𝓝 (H.rank : ℝ)) := by
  simp_rw [← waterfillCapacity_eigenvalues₀_eq_mimoWaterfillCapacity]
  exact tendsto_channelGramian_waterfillCapacity_div_logb H

/-- First active-stream threshold `SNR_th^(1) = ρ₂⁻¹ - ρ₁⁻¹` is nonnegative if `0 < ρ₂ ≤ ρ₁`. -/
theorem snrTh1_nonneg {ρ₁ ρ₂ : ℝ} (h₂ : 0 < ρ₂) (h₁₂ : ρ₂ ≤ ρ₁) : 0 ≤ snrTh1 ρ₁ ρ₂ :=
  snrTh1_def ρ₁ ρ₂ ▸ sub_nonneg.mpr (inv_anti₀ h₂ h₁₂)

/-- Active-stream thresholds are ordered: `SNR_th^(1) ≤ SNR_th^(2)` if `0 < ρ₃ ≤ ρ₂`. -/
theorem snrTh1_le_snrTh2 {ρ₁ ρ₂ ρ₃ : ℝ} (h₃ : 0 < ρ₃) (h₂₃ : ρ₃ ≤ ρ₂) :
    snrTh1 ρ₁ ρ₂ ≤ snrTh2 ρ₁ ρ₂ ρ₃ := by
  rw [snrTh1_def, snrTh2_def]; linarith [inv_anti₀ h₃ h₂₃]

private lemma waterfillLevel_fin3_branch {ρ : Fin 3 → ℝ} (h01 : ρ 1 ≤ ρ 0) (h12 : ρ 2 ≤ ρ 1)
    (h2 : 0 < ρ 2) {snr : ℝ} (hsnr : 0 < snr) :
    (snr ≤ snrTh1 (ρ 0) (ρ 1) → waterfillLevel ρ snr = snr + (ρ 0)⁻¹) ∧
    (snrTh1 (ρ 0) (ρ 1) ≤ snr → snr ≤ snrTh2 (ρ 0) (ρ 1) (ρ 2) →
      waterfillLevel ρ snr = (snr + (ρ 0)⁻¹ + (ρ 1)⁻¹) / 2) ∧
    (snrTh2 (ρ 0) (ρ 1) (ρ 2) ≤ snr →
      waterfillLevel ρ snr = (snr + (ρ 0)⁻¹ + (ρ 1)⁻¹ + (ρ 2)⁻¹) / 3) := by
  have h1 : 0 < ρ 1 := h2.trans_le h12; have h0 : 0 < ρ 0 := h1.trans_le h01
  have := inv_anti₀ h1 h01; have := inv_anti₀ h2 h12; rw [snrTh1_def, snrTh2_def]
  refine ⟨fun _ ↦ waterfillLevel_unique ρ hsnr ?_, fun _ _ ↦ waterfillLevel_unique ρ hsnr ?_,
    fun _ ↦ waterfillLevel_unique ρ hsnr ?_⟩ <;> rw [waterfillTotalPower_def,
      Fin.sum_univ_three] <;> simp only [waterfillPower_apply, h0, h1, h2, ↓reduceIte]
  · rw [add_sub_cancel_right, max_eq_left hsnr.le, max_eq_right (by linarith),
      max_eq_right (by linarith), add_zero, add_zero]
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring

private lemma ite_card_fin3 {P : Fin 3 → Prop} [DecidablePred P] (c1 c2 : Prop)
    [Decidable c1] [Decidable c2] (h1 : c1 → P 0 ∧ ¬ P 1 ∧ ¬ P 2)
    (h2 : ¬ c1 → c2 → P 0 ∧ P 1 ∧ ¬ P 2) (h3 : ¬ c1 → ¬ c2 → P 0 ∧ P 1 ∧ P 2) :
    (Finset.univ.filter P).card = if c1 then 1 else if c2 then 2 else 3 := by
  rw [Finset.card_filter, Fin.sum_univ_three]
  by_cases hc1 : c1; · simp [hc1, h1 hc1]
  by_cases hc2 : c2 <;> [simp [hc1, hc2, h2 hc1 hc2]; simp [hc1, hc2, h3 hc1 hc2]]

/-- Three-stream characterization (`sec:NumStreams`): counts `(ρ i)⁻¹ ≤ waterfillLevel ρ snr`. -/
theorem card_inv_le_waterfillLevel_eq_activeStreams3 {ρ : Fin 3 → ℝ} (h01 : ρ 1 ≤ ρ 0)
    (h12 : ρ 2 ≤ ρ 1) (h2 : 0 < ρ 2) {snr : ℝ} (hsnr : 0 < snr) :
    (Finset.univ.filter fun i : Fin 3 ↦ (ρ i)⁻¹ ≤ waterfillLevel ρ snr).card =
      activeStreams3 ρ snr := by
  have := inv_anti₀ (h2.trans_le h12) h01; have := inv_anti₀ h2 h12
  obtain ⟨hb1, hb2, hb3⟩ := waterfillLevel_fin3_branch h01 h12 h2 hsnr
  rw [activeStreams3_def]; simp only [snrTh1_def, snrTh2_def] at hb1 hb2 hb3 ⊢
  exact ite_card_fin3 _ _ (fun h ↦ by refine ⟨?_, ?_, ?_⟩ <;> linarith [hb1 h.le])
    (fun h1 h2 ↦ by refine ⟨?_, ?_, ?_⟩ <;> linarith [hb2 (not_lt.mp h1) h2.le])
    (fun _ h2 ↦ by refine ⟨?_, ?_, ?_⟩ <;> linarith [hb3 (not_lt.mp h2)])

/-- Exact count of modes receiving strictly positive allocated power for all `0 < snr`. -/
theorem card_pos_waterfillPower_eq {ρ : Fin 3 → ℝ} (h01 : ρ 1 ≤ ρ 0) (h12 : ρ 2 ≤ ρ 1)
    (h2 : 0 < ρ 2) {snr : ℝ} (hsnr : 0 < snr) :
    (Finset.univ.filter fun i : Fin 3 ↦ 0 < waterfillPower (waterfillLevel ρ snr) (ρ i)).card =
      if snr ≤ snrTh1 (ρ 0) (ρ 1) then 1
      else if snr ≤ snrTh2 (ρ 0) (ρ 1) (ρ 2) then 2 else 3 := by
  have h1 : 0 < ρ 1 := h2.trans_le h12; have h0 : 0 < ρ 0 := h1.trans_le h01
  have := inv_anti₀ h1 h01; have := inv_anti₀ h2 h12
  simp_rw [waterfillPower_pos_iff,
    show ∀ i : Fin 3, 0 < ρ i from fun i ↦ by fin_cases i <;> assumption, true_and]
  obtain ⟨hb1, hb2, hb3⟩ := waterfillLevel_fin3_branch h01 h12 h2 hsnr
  simp only [snrTh1_def, snrTh2_def] at hb1 hb2 hb3 ⊢
  exact ite_card_fin3 _ _ (fun h ↦ by refine ⟨?_, ?_, ?_⟩ <;> linarith [hb1 h])
    (fun h1 h2 ↦ by refine ⟨?_, ?_, ?_⟩ <;> linarith [hb2 (not_le.mp h1).le h2])
    (fun _ h2 ↦ by refine ⟨?_, ?_, ?_⟩ <;> linarith [hb3 (not_le.mp h2).le])

/-- Away from `snrTh1` and `snrTh2`, strictly positive powers match `activeStreams3`. -/
theorem activeStreams3_eq_card_pos {ρ : Fin 3 → ℝ} (h01 : ρ 1 ≤ ρ 0) (h12 : ρ 2 ≤ ρ 1)
    (h2 : 0 < ρ 2) {snr : ℝ} (hsnr : 0 < snr) (hne1 : snr ≠ snrTh1 (ρ 0) (ρ 1))
    (hne2 : snr ≠ snrTh2 (ρ 0) (ρ 1) (ρ 2)) :
    (Finset.univ.filter fun i : Fin 3 ↦ 0 < waterfillPower (waterfillLevel ρ snr) (ρ i)).card =
      activeStreams3 ρ snr := by
  rw [card_pos_waterfillPower_eq h01 h12 h2 hsnr, activeStreams3_def]
  simp only [le_iff_lt_or_eq, hne1, hne2, or_false]

/-- At `snr = snrTh1 (ρ 0) (ρ 1)` (`ρ 0 > ρ 1 > ρ 2 > 0`), 1 stream gets power while
`activeStreams3 = 2`. -/
theorem card_pos_waterfillPower_ne_activeStreams3_at_snrTh1 {ρ : Fin 3 → ℝ}
    (h01 : ρ 1 < ρ 0) (h12 : ρ 2 < ρ 1) (h2 : 0 < ρ 2) :
    (Finset.univ.filter fun i : Fin 3 ↦
        0 < waterfillPower (waterfillLevel ρ (snrTh1 (ρ 0) (ρ 1))) (ρ i)).card = 1 ∧
      activeStreams3 ρ (snrTh1 (ρ 0) (ρ 1)) = 2 := by
  have hsnr : 0 < snrTh1 (ρ 0) (ρ 1) :=
    snrTh1_def _ _ ▸ sub_pos.mpr (inv_strictAnti₀ (h2.trans h12) h01)
  have hlt12 : snrTh1 (ρ 0) (ρ 1) < snrTh2 (ρ 0) (ρ 1) (ρ 2) := by
    rw [snrTh1_def, snrTh2_def]; linarith [inv_strictAnti₀ h2 h12]
  exact ⟨by rw [card_pos_waterfillPower_eq h01.le h12.le h2 hsnr]; simp,
    by rw [activeStreams3_def]; simp [hlt12]⟩

end DoFAndActiveStreams

/-! ### 5. Spectral and Capacity Continuity (`prop:ULA3x3`, `prop:UPA3x3`) -/

section Continuity

/-- Convergence of Hermitian matrices implies convergence of `eigenvalues₀`. -/
theorem tendsto_eigenvalues₀_of_tendsto_matrix {α : Type*} {l : Filter α} {r : ℕ}
    {W : α → Matrix (Fin r) (Fin r) ℂ} {Wbar : Matrix (Fin r) (Fin r) ℂ}
    (hW : ∀ a, (W a).IsHermitian) (hWbar : Wbar.IsHermitian) (htend : Tendsto W l (𝓝 Wbar)) :
    Tendsto (fun a ↦ (hW a).eigenvalues₀) l (𝓝 hWbar.eigenvalues₀) := by
  refine tendsto_pi_nhds.mpr fun k ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ := ε / (2 * ((r : ℝ) + 1)); have hδ : 0 < δ := by positivity
  refine (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ((Metric.tendsto_nhds.mp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i) j) δ hδ).mono fun a h ↦
      (dist_eq_norm (W a i j) (Wbar i j)).symm ▸ h.le)).mono fun a ha ↦ ?_
  rw [Real.dist_eq]
  refine ((hW a).abs_eigenvalues₀_sub_le_of_entry_le hWbar ha k).trans_lt ?_
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_right (by linarith : (r : ℝ) ≤ (r : ℝ) + 1) hδ.le).trans_lt
    ((show ((r : ℝ) + 1) * δ = ε / 2 by dsimp only [δ]; field_simp) ▸ half_lt_self hε)

private lemma tendsto_waterfillPower_const {α : Type*} {l : Filter α} {g : α → ℝ} {gbar : ℝ}
    (htend : Tendsto g l (𝓝 gbar)) (ν : ℝ) :
    Tendsto (fun a ↦ waterfillPower ν (g a)) l (𝓝 (waterfillPower ν gbar)) := by
  rcases lt_trichotomy gbar 0 with hg | rfl | hg
  · simp only [waterfillPower_apply, hg.not_gt, ↓reduceIte]
    exact tendsto_const_nhds.congr'
      ((htend.eventually (Iio_mem_nhds hg)).mono fun _ ha ↦ by simp [not_lt.mpr ha.le])
  · simp only [waterfillPower_apply, lt_irrefl, ↓reduceIte]
    by_cases hν : ν ≤ 0
    · exact tendsto_const_nhds.congr'
        (Eventually.of_forall fun _ ↦ (waterfillPower_of_nonpos_level hν _).symm)
    · refine tendsto_const_nhds.congr'
        ((htend.eventually (Iio_mem_nhds (inv_pos.mpr (not_le.mp hν)))).mono fun a ha ↦ ?_)
      by_cases hga : 0 < g a <;>
        [simp [hga, max_eq_right (sub_nonpos.mpr ((lt_inv_comm₀ hga (not_le.mp hν)).mp ha).le)];
         simp [hga]]
  · simp only [waterfillPower_apply, hg, ↓reduceIte]
    exact ((tendsto_const_nhds.sub (htend.inv₀ hg.ne')).max tendsto_const_nhds).congr'
      ((htend.eventually (Ioi_mem_nhds hg)).mono fun _ ha ↦ by simp [ha])

private lemma waterfillTotalPower_strictMono_pos {N : ℕ} (g : Fin N → ℝ)
    {ν₁ ν₂ : ℝ} (hpos : 0 < waterfillTotalPower g ν₁) (hν : ν₁ < ν₂) :
    waterfillTotalPower g ν₁ < waterfillTotalPower g ν₂ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, 0 < waterfillPower ν₁ (g i₀) := by
    by_contra h; push Not at h; exact not_lt_of_ge (Finset.sum_nonpos fun i _ ↦ h i) hpos
  obtain ⟨hg₀, hinv₀⟩ := waterfillPower_pos_iff.mp hi₀
  rw [waterfillTotalPower_def, waterfillTotalPower_def]
  refine Finset.sum_lt_sum (fun i _ ↦ monotone_waterfillPower (g i) hν.le)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  simp only [waterfillPower_apply, hg₀, ↓reduceIte, max_eq_left (sub_pos.mpr hinv₀).le,
    max_eq_left (sub_pos.mpr (hinv₀.trans hν)).le]; exact sub_lt_sub_right hν (g i₀)⁻¹

private lemma tendsto_waterfillLevel_of_tendsto_gains {α : Type*} {l : Filter α} {N : ℕ}
    {g : α → Fin N → ℝ} {gbar : Fin N → ℝ} (htend : Tendsto g l (𝓝 gbar)) {snr : ℝ}
    (hsnr : 0 < snr) (hpos : ∃ i₀, 0 < gbar i₀) :
    Tendsto (fun a ↦ waterfillLevel (g a) snr) l (𝓝 (waterfillLevel gbar snr)) := by
  have htot_tend (ν : ℝ) : Tendsto (fun a ↦ waterfillTotalPower (g a) ν) l
      (𝓝 (waterfillTotalPower gbar ν)) := by
    simp_rw [waterfillTotalPower_apply]; exact tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_waterfillPower_const ((continuous_apply i).continuousAt.tendsto.comp htend) ν
  set νbar := waterfillLevel gbar snr
  have htot := waterfillTotalPower_waterfillLevel gbar hpos hsnr
  have hlo {ε : ℝ} (hε : 0 < ε) : waterfillTotalPower gbar (νbar - ε) < snr := by
    by_cases h0 : 0 < waterfillTotalPower gbar (νbar - ε)
    · exact (waterfillTotalPower_strictMono_pos gbar h0 (sub_lt_self νbar hε)).trans_eq htot
    · exact (le_antisymm (not_lt.mp h0) (waterfillTotalPower_nonneg gbar _)).trans_lt hsnr
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨i₀, hi₀⟩ := hpos
  have hhi : snr < waterfillTotalPower gbar (νbar + ε) := htot.symm.trans_lt
    (waterfillTotalPower_strictMono_pos gbar (htot.symm ▸ hsnr) (lt_add_of_pos_right νbar hε))
  filter_upwards [((continuous_apply i₀).continuousAt.tendsto.comp htend).eventually
      (Ioi_mem_nhds hi₀), (htot_tend (νbar - ε)).eventually (Iio_mem_nhds (hlo hε)),
      (htot_tend (νbar + ε)).eventually (Ioi_mem_nhds hhi)] with a ha_i₀ ha_lo ha_hi
  have ha_tot := waterfillTotalPower_waterfillLevel (g a) ⟨i₀, ha_i₀⟩ hsnr
  rw [Real.dist_eq, abs_lt]; refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hle ↦ ?_⟩
  · have : waterfillLevel (g a) snr ≤ νbar - ε := by linarith
    linarith [monotone_waterfillTotalPower (g a) this]
  · have : νbar + ε ≤ waterfillLevel (g a) snr := by linarith
    linarith [monotone_waterfillTotalPower (g a) this]

private lemma tendsto_waterfillPower_mul_self_of_nonpos {α : Type*} {l : Filter α} {N : ℕ}
    (g : α → Fin N → ℝ) (i : Fin N) {gbar_i snr : ℝ} (hsnr : 0 < snr) (hg_le : gbar_i ≤ 0)
    (hgi_tend : Tendsto (fun a ↦ g a i) l (𝓝 gbar_i)) :
    Tendsto (fun a ↦ waterfillPower (waterfillLevel (g a) snr) (g a i) * g a i) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa [max_eq_right hg_le] using
        (tendsto_const_nhds (x := snr)).mul (hgi_tend.max (tendsto_const_nhds (x := (0 : ℝ)))))
    (fun a ↦ by
      by_cases hga : 0 < g a i
      · exact mul_nonneg (waterfillPower_nonneg _ _) hga.le
      · simp [hga])
    fun a ↦ ?_
  by_cases hga : 0 < g a i
  · have htot : waterfillTotalPower (g a) (waterfillLevel (g a) snr) ≤ snr := by
      by_cases hex : ∃ j, 0 < g a j
      · exact (waterfillTotalPower_waterfillLevel (g a) hex hsnr).le
      · push Not at hex; rw [waterfillLevel_eq_zero_of_nonpos_gains hex,
          waterfillTotalPower_of_nonpos _ le_rfl]; exact hsnr.le
    rw [max_eq_left hga.le]; exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum
      (fun j _ ↦ waterfillPower_nonneg _ _) (Finset.mem_univ i)).trans htot) hga.le
  · simp [waterfillPower_apply, hga, mul_nonneg hsnr.le (le_max_right _ _)]

/-- Continuity of `waterfillCapacity` in the gain vector `g : Fin N → ℝ` for fixed `snr`. -/
theorem tendsto_waterfillCapacity_of_tendsto_gains {α : Type*} {l : Filter α} {N : ℕ}
    {g : α → Fin N → ℝ} {gbar : Fin N → ℝ} (htend : Tendsto g l (𝓝 gbar)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (g a) snr) l (𝓝 (waterfillCapacity gbar snr)) := by
  by_cases hsnr : snr ≤ 0
  · simp_rw [waterfillCapacity_of_nonpos _ hsnr]; exact tendsto_const_nhds
  have hsnr_pos : 0 < snr := not_le.mp hsnr
  rw [waterfillCapacity_def]; simp_rw [waterfillCapacity_def]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have hgi_tend : Tendsto (fun a ↦ g a i) l (𝓝 (gbar i)) :=
    (continuous_apply i).continuousAt.tendsto.comp htend
  by_cases hi_pos : 0 < gbar i
  · have hν_tend := tendsto_waterfillLevel_of_tendsto_gains htend hsnr_pos ⟨i, hi_pos⟩
    have hprod : Tendsto (fun a ↦ waterfillPower (waterfillLevel (g a) snr) (g a i) * g a i)
        l (𝓝 (waterfillPower (waterfillLevel gbar snr) (gbar i) * gbar i)) := by
      simp only [waterfillPower_apply, hi_pos, ↓reduceIte]
      exact (((hν_tend.sub (hgi_tend.inv₀ hi_pos.ne')).max tendsto_const_nhds).mul
        hgi_tend).congr' ((hgi_tend.eventually (Ioi_mem_nhds hi_pos)).mono fun _ ha ↦ by simp [ha])
    exact ((tendsto_const_nhds.add hprod).log (by
      have := waterfillPower_nonneg (waterfillLevel gbar snr) (gbar i); positivity)).div_const _
  · have hprod := tendsto_waterfillPower_mul_self_of_nonpos g i hsnr_pos (not_lt.mp hi_pos) hgi_tend
    rw [waterfillPower_eq_zero_of_nonpos (not_lt.mp hi_pos), zero_mul, add_zero, Real.logb_one]
    simpa [Real.logb] using (((tendsto_const_nhds (x := (1 : ℝ))).add hprod).log
      (by positivity : (1 + 0 : ℝ) ≠ 0)).div_const (Real.log 2)

/-- Continuity of waterfilling capacity under Hermitian matrix convergence (`prop:ULA3x3`). -/
theorem tendsto_waterfillCapacity_of_tendsto_matrix {α : Type*} {l : Filter α} {r : ℕ}
    {W : α → Matrix (Fin r) (Fin r) ℂ} {Wbar : Matrix (Fin r) (Fin r) ℂ}
    (hW : ∀ a, (W a).IsHermitian) (hWbar : Wbar.IsHermitian)
    (htend : Tendsto W l (𝓝 Wbar)) (snr : ℝ) :
    Tendsto (fun a ↦ waterfillCapacity (hW a).eigenvalues₀ snr) l
      (𝓝 (waterfillCapacity hWbar.eigenvalues₀ snr)) :=
  tendsto_waterfillCapacity_of_tendsto_gains
    (tendsto_eigenvalues₀_of_tendsto_matrix hW hWbar htend) snr

end Continuity

/-! ### 6. High-SNR Capacity Asymptotic Expansion (`prop:ULA3x3`, `prop:UPA3x3`) -/

section HighSNRAsymptotics

private lemma re_det_eq_prod_eigenvalues₀ {r : ℕ} {Wbar : Matrix (Fin r) (Fin r) ℂ}
    (hW : Wbar.IsHermitian) :
    Complex.re Wbar.det = ∏ i : Fin (Fintype.card (Fin r)), hW.eigenvalues₀ i := by
  rw [hW.det_eq_prod_eigenvalues, (Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _))
    fun i ↦ (RCLike.ofReal (hW.eigenvalues i) : ℂ)).symm]
  simp only [hW.eigenvalues_apply_equivOfCardEq, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Sharp high-SNR expansion (`r ≥ 1`): `waterfillCapacity - log₂((snr/r)^r Re det) → 0`. -/
theorem tendsto_waterfillCapacity_sub_highSNR {r : ℕ} (hr : 1 ≤ r)
    {Wbar : Matrix (Fin r) (Fin r) ℂ} (hW : Wbar.PosDef) :
    Tendsto (fun snr ↦ waterfillCapacity hW.isHermitian.eigenvalues₀ snr -
        Real.logb 2 ((snr / (r : ℝ)) ^ r * Complex.re Wbar.det)) atTop (𝓝 0) := by
  let γ := hW.isHermitian.eigenvalues₀; have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hγ_pos : ∀ i, 0 < γ i := fun i ↦ by
    dsimp only [γ]; exact (hW.isHermitian.eigenvalues_apply_equivOfCardEq i).symm ▸
      hW.eigenvalues_pos _
  have hdet_eq := re_det_eq_prod_eigenvalues₀ hW.isHermitian
  have hdet_pos : 0 < Complex.re Wbar.det := hdet_eq ▸ Finset.prod_pos fun i _ ↦ hγ_pos i
  have hA : (Finset.univ.filter fun i : Fin (Fintype.card (Fin r)) ↦ 0 < γ i) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ hγ_pos i
  let i₀ : Fin (Fintype.card (Fin r)) := ⟨0, by rw [Fintype.card_fin]; exact hr⟩
  refine (show Tendsto (fun snr : ℝ ↦ (r : ℝ) * Real.logb 2 (1 + (∑ i, (γ i)⁻¹) / snr))
      atTop (𝓝 0) from by
    simpa [Real.logb] using (tendsto_const_nhds (x := (r : ℝ))).mul
      ((((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)).log
        (by norm_num)).div_const (Real.log 2))).congr' ?_
  filter_upwards [eventually_waterfillCapacity_eq_sum_logb ⟨i₀, hγ_pos i₀⟩,
    Filter.eventually_gt_atTop 0] with snr hcap hsnr
  have hS : 0 ≤ ∑ i, (γ i)⁻¹ := Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hγ_pos i)).le
  have hcard : (Finset.univ : Finset (Fin (Fintype.card (Fin r)))).card = r := by simp
  rw [hcap, hA, hcard,
    ← Real.logb_prod Finset.univ _ (fun i _ ↦ by have := hγ_pos i; positivity),
    Finset.prod_mul_distrib, ← hdet_eq, Finset.prod_const, hcard,
    ← Real.logb_div (by positivity) (by positivity),
    show (((snr + ∑ i, (γ i)⁻¹) / (r : ℝ)) ^ r * Complex.re Wbar.det) /
        ((snr / (r : ℝ)) ^ r * Complex.re Wbar.det) = (1 + (∑ i, (γ i)⁻¹) / snr) ^ r by
      rw [mul_div_mul_right _ _ hdet_pos.ne', ← div_pow]; congr 1; field_simp,
    Real.logb_pow]

/-- Little-o high-SNR expansion matching `\overline{C} = \log_2 \det(\mathsf{SNR}_0 \overline{W})
+ o(\log \mathsf{SNR}_0)` (`sec:channel_rank`). -/
theorem tendsto_waterfillCapacity_sub_logb_det_div_log {r : ℕ} (hr : 1 ≤ r)
    {Wbar : Matrix (Fin r) (Fin r) ℂ} (hW : Wbar.PosDef) :
    Tendsto (fun snr ↦ (waterfillCapacity hW.isHermitian.eigenvalues₀ snr -
        Real.logb 2 (snr ^ r * Complex.re Wbar.det)) / Real.log snr) atTop (𝓝 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hdet_pos : 0 < Complex.re Wbar.det := (re_det_eq_prod_eigenvalues₀ hW.isHermitian) ▸
    Finset.prod_pos fun i _ ↦ (hW.isHermitian.eigenvalues_apply_equivOfCardEq i).symm ▸
      hW.eigenvalues_pos _
  refine (sub_zero (0 : ℝ) ▸ (((tendsto_waterfillCapacity_sub_highSNR hr hW).div_atTop
    Real.tendsto_log_atTop).sub ((tendsto_const_nhds (x := (r : ℝ) * Real.logb 2 (r : ℝ))).div_atTop
      Real.tendsto_log_atTop))).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with snr hsnr
  have hsnr_pos : 0 < snr := zero_lt_one.trans hsnr
  rw [← show Real.logb 2 (snr ^ r * Complex.re Wbar.det) -
      Real.logb 2 ((snr / (r : ℝ)) ^ r * Complex.re Wbar.det) = (r : ℝ) * Real.logb 2 (r : ℝ) by
    rw [← Real.logb_div (by positivity) (by positivity),
      show (snr ^ r * Complex.re Wbar.det) / ((snr / (r : ℝ)) ^ r * Complex.re Wbar.det) =
        (r : ℝ) ^ r by rw [mul_div_mul_right _ _ hdet_pos.ne', ← div_pow]; congr 1; field_simp,
      Real.logb_pow]]; ring

/-- Matrix determinant form: `(waterfillCapacity - log₂ Re det(snr • Wbar)) / log snr → 0`. -/
theorem tendsto_waterfillCapacity_sub_logb_det_smul_div_log {r : ℕ} (hr : 1 ≤ r)
    {Wbar : Matrix (Fin r) (Fin r) ℂ} (hW : Wbar.PosDef) :
    Tendsto (fun snr ↦ (waterfillCapacity hW.isHermitian.eigenvalues₀ snr -
        Real.logb 2 (Complex.re ((snr : ℂ) • Wbar).det)) / Real.log snr) atTop (𝓝 0) := by
  simpa only [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul] using tendsto_waterfillCapacity_sub_logb_det_div_log hr hW

end HighSNRAsymptotics

end Papers.arxiv_2410_08839

end
