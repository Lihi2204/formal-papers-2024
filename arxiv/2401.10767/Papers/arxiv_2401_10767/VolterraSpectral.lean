module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing and hyperbolicity for linear delay difference equations", arXiv:2401.10767v2,
   https://arxiv.org/abs/2401.10767v1, DOI: https://doi.org/10.1017/prm.2024.124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10767.VolterraDefs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Spectral Theory of the Volterra Solution Operator

Characterization of the spectrum of the shift-evolution operator `volterraOp` (`T`) in the
region `|λ| > e^{-γ}` via the characteristic matrix `charMatrix` (`Δ(λ)`) in Section 3 of
Backes, Dragičević, and Pituk (`arXiv:2401.10767`).

## Main declarations

* `Papers.«arxiv-2401.10767».summable_charMatrix_zpow`: convergence of the characteristic series
  `∑' j, λ^{-j} A(j)` for `|λ| > e^{-γ}`.
* `Papers.«arxiv-2401.10767».toEuclideanLin_charMatrix_apply`: action of `Δ(λ)` on `ℂ^d`.
* `Papers.«arxiv-2401.10767».mem_resolventSet_volterraOp_of_det_ne_zero`: explicit bounded
  resolvent showing `λ ∈ resolventSet ℂ T` when `|λ| > e^{-γ}` and `det Δ(λ) ≠ 0`.
* `Papers.«arxiv-2401.10767».det_charMatrix_eq_zero_iff_mem_spectrum`: spectral characterization
  `det Δ(λ) = 0 ↔ λ ∈ spectrum ℂ T` for `|λ| > e^{-γ}`.

## Source correspondence

* `main.tex` (Section 3, `\label{veid}`):
  - Eq. `\eqref{charfunc}`, `\eqref{tdef}`: `summable_charMatrix_zpow`,
    `toEuclideanLin_charMatrix_apply`.
  - Spectral identity `Σ = {λ : |λ| > e^{-γ}, det Δ(λ) = 0}`:
    `mem_resolventSet_volterraOp_of_det_ne_zero`, `det_charMatrix_eq_zero_iff_mem_spectrum`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2401_10767

section VolterraSpectral

variable {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (γ : ℝ)
  (hA : HasExponentialKernelDecay A γ)

private lemma norm_matrix_entry_le_matOpNorm (M : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) : ‖M i j‖ ≤ matOpNorm M := by
  let ej : VolterraVec d := PiLp.single 2 j (1 : ℂ)
  have hej_norm : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
  have hval : Matrix.toEuclideanLin M ej i = M i j := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, ej, Pi.single_apply]
  calc ‖M i j‖ = ‖Matrix.toEuclideanLin M ej i‖ := by rw [hval]
    _ ≤ ‖Matrix.toEuclideanLin M ej‖ := PiLp.norm_apply_le _ i
    _ ≤ matOpNorm M * ‖ej‖ := norm_toEuclideanLin_apply_le M ej
    _ = matOpNorm M := by rw [hej_norm, mul_one]

private lemma norm_zpow_neg_le_exp {γ : ℝ} {z : ℂ} (hz : Real.exp (-γ) < ‖z‖) (j : ℕ) :
    ‖z ^ (-(j : ℤ))‖ ≤ Real.exp (γ * (j : ℝ)) := by
  have hinv : ‖z‖⁻¹ ≤ Real.exp γ := by
    have h := inv_anti₀ (Real.exp_pos (-γ)) hz.le
    rwa [Real.exp_neg, inv_inv] at h
  rw [norm_zpow, zpow_neg, zpow_natCast, ← inv_pow, mul_comm γ (j : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) hinv j

private lemma toEuclideanLin_one_apply (v : VolterraVec d) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℂ) v = v := by
  ext i
  change (∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℂ) i j * v.ofLp j) = v.ofLp i
  simp [Matrix.one_apply]

private lemma toEuclideanLin_mul_apply (B C : Matrix (Fin d) (Fin d) ℂ)
    (v : VolterraVec d) :
    Matrix.toEuclideanLin (B * C) v =
      Matrix.toEuclideanLin B (Matrix.toEuclideanLin C v) := by
  ext i
  change ((B * C) *ᵥ v.ofLp) i = (B *ᵥ (C *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

include hA in
/-- Convergence of the characteristic series `∑' j, z^{-j} • A(j)` for `|z| > e^{-γ}`. -/
theorem summable_charMatrix_zpow {z : ℂ} (hz : Real.exp (-γ) < ‖z‖) :
    Summable (fun j : ℕ => z ^ (-(j : ℤ)) • A j) := by
  refine Pi.summable.mpr fun i => Pi.summable.mpr fun k => ?_
  refine Summable.of_norm_bounded hA.summable fun j => ?_
  change ‖z ^ (-(j : ℤ)) * A j i k‖ ≤ matOpNorm (A j) * Real.exp (γ * (j : ℝ))
  rw [norm_mul, mul_comm (matOpNorm (A j))]
  exact mul_le_mul (norm_zpow_neg_le_exp hz j) (norm_matrix_entry_le_matOpNorm (A j) i k)
    (norm_nonneg _) (Real.exp_pos _).le

include hA in
/-- Action of the characteristic matrix `Δ(z)` on `ℂ^d` for `|z| > e^{-γ}`. -/
theorem toEuclideanLin_charMatrix_apply {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (v : VolterraVec d) :
    Matrix.toEuclideanLin (charMatrix A z) v =
      z • v - ∑' j : ℕ, z ^ (-(j : ℤ)) • Matrix.toEuclideanLin (A j) v := by
  let evalLM : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] VolterraVec d :=
    { toFun := fun M => Matrix.toEuclideanLin M v
      map_add' := fun M N => by simp [map_add]
      map_smul' := fun c M => by simp [map_smul] }
  let evalCLM : Matrix (Fin d) (Fin d) ℂ →L[ℂ] VolterraVec d :=
    ⟨evalLM, LinearMap.continuous_of_finiteDimensional evalLM⟩
  have hmap := evalCLM.map_tsum (summable_charMatrix_zpow A γ hA hz)
  have htsum : Matrix.toEuclideanLin (∑' j : ℕ, z ^ (-(j : ℤ)) • A j) v =
      ∑' j : ℕ, z ^ (-(j : ℤ)) • Matrix.toEuclideanLin (A j) v := by
    simpa [evalCLM, evalLM, map_smul] using hmap
  rw [charMatrix_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, htsum]

include hA in
private lemma summable_zpow_toEuclideanLin {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (v : VolterraVec d) :
    Summable (fun j : ℕ => z ^ (-(j : ℤ)) • Matrix.toEuclideanLin (A j) v) := by
  refine Summable.of_norm_bounded (hA.summable.mul_right ‖v‖) fun j => ?_
  rw [norm_smul]
  calc ‖z ^ (-(j : ℤ))‖ * ‖Matrix.toEuclideanLin (A j) v‖
      ≤ Real.exp (γ * (j : ℝ)) * (matOpNorm (A j) * ‖v‖) :=
        mul_le_mul (norm_zpow_neg_le_exp hz j) (norm_toEuclideanLin_apply_le _ _)
          (norm_nonneg _) (Real.exp_pos _).le
    _ = matOpNorm (A j) * Real.exp (γ * (j : ℝ)) * ‖v‖ := by ring

private noncomputable def volterraTail (γ : ℝ) (z : ℂ)
    (ψ : VolterraPhaseSpace d γ) (k : ℕ) : VolterraVec d :=
  ∑ m ∈ Finset.range k,
    z ^ (-((k - m : ℕ) : ℤ)) • VolterraPhaseSpace.evalNeg γ ψ (m + 1)

private lemma volterraTail_zero (γ : ℝ) (z : ℂ) (ψ : VolterraPhaseSpace d γ) :
    volterraTail γ z ψ 0 = 0 := by
  simp [volterraTail]

private lemma volterraTail_add (γ : ℝ) (z : ℂ) (ψ₁ ψ₂ : VolterraPhaseSpace d γ) (k : ℕ) :
    volterraTail γ z (ψ₁ + ψ₂) k = volterraTail γ z ψ₁ k + volterraTail γ z ψ₂ k := by
  simp [volterraTail, smul_add, Finset.sum_add_distrib]

private lemma volterraTail_smul (γ : ℝ) (z c : ℂ) (ψ : VolterraPhaseSpace d γ) (k : ℕ) :
    volterraTail γ z (c • ψ) k = c • volterraTail γ z ψ k := by
  simp only [volterraTail, VolterraPhaseSpace.evalNeg_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact smul_comm _ c _

private lemma volterraTail_step (γ : ℝ) {z : ℂ} (hz_ne : z ≠ 0)
    (ψ : VolterraPhaseSpace d γ) (k : ℕ) :
    z • volterraTail γ z ψ (k + 1) - volterraTail γ z ψ k =
      VolterraPhaseSpace.evalNeg γ ψ (k + 1) := by
  rw [volterraTail, Finset.sum_range_succ, smul_add, Finset.smul_sum]
  have hlast :
      z • (z ^ (-((k + 1 - k : ℕ) : ℤ)) • VolterraPhaseSpace.evalNeg γ ψ (k + 1)) =
        VolterraPhaseSpace.evalNeg γ ψ (k + 1) := by
    have hsub : k + 1 - k = 1 := by omega
    rw [hsub, Nat.cast_one, smul_smul, zpow_neg, zpow_one, mul_inv_cancel₀ hz_ne, one_smul]
  have hsum : ∑ m ∈ Finset.range k,
      z • (z ^ (-((k + 1 - m : ℕ) : ℤ)) • VolterraPhaseSpace.evalNeg γ ψ (m + 1)) =
      volterraTail γ z ψ k := by
    rw [volterraTail]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m < k := Finset.mem_range.mp hm
    have hpow : z * z ^ (-((k + 1 - m : ℕ) : ℤ)) = z ^ (-((k - m : ℕ) : ℤ)) := by
      rw [← zpow_one_add₀ hz_ne]
      congr 1
      omega
    rw [smul_smul, hpow]
  rw [hsum, hlast, add_sub_cancel_left]

private noncomputable def tailBoundConst (γ : ℝ) (z : ℂ) : ℝ :=
  Real.exp γ * (Real.exp (-γ) / ‖z‖) / (1 - Real.exp (-γ) / ‖z‖)

private lemma tailBoundConst_nonneg {γ : ℝ} {z : ℂ} (hz : Real.exp (-γ) < ‖z‖) :
    0 ≤ tailBoundConst γ z := by
  have hz_pos : 0 < ‖z‖ := (Real.exp_pos (-γ)).trans hz
  have h1q : 0 < 1 - Real.exp (-γ) / ‖z‖ := sub_pos.mpr ((div_lt_one hz_pos).mpr hz)
  dsimp only [tailBoundConst]
  positivity

private lemma norm_volterraTail_le (γ : ℝ) {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (ψ : VolterraPhaseSpace d γ) (k : ℕ) :
    ‖volterraTail γ z ψ k‖ ≤
      tailBoundConst γ z * Real.exp (γ * (k : ℝ)) * ‖ψ‖ := by
  let q : ℝ := Real.exp (-γ) / ‖z‖
  have hz_pos : 0 < ‖z‖ := (Real.exp_pos (-γ)).trans hz
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 := (div_lt_one hz_pos).mpr hz
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hterm : ∀ m ∈ Finset.range k,
      ‖z ^ (-((k - m : ℕ) : ℤ)) • VolterraPhaseSpace.evalNeg γ ψ (m + 1)‖ ≤
        (Real.exp γ * Real.exp (γ * (k : ℝ)) * ‖ψ‖) * q ^ (k - m) := by
    intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    rw [norm_smul, norm_zpow, zpow_neg, zpow_natCast, ← inv_pow]
    have hle := mul_le_mul_of_nonneg_left (VolterraPhaseSpace.norm_evalNeg_le γ ψ (m + 1))
      (by positivity : 0 ≤ (‖z‖⁻¹) ^ (k - m))
    refine hle.trans_eq ?_
    have hexp_eq : Real.exp γ * Real.exp (γ * (k : ℝ)) * (Real.exp (-γ)) ^ (k - m) =
        Real.exp (γ * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [Nat.cast_sub hmk.le]
      push_cast
      ring
    calc (‖z‖⁻¹) ^ (k - m) * (‖ψ‖ * Real.exp (γ * ((m + 1 : ℕ) : ℝ)))
        = (‖z‖⁻¹) ^ (k - m) *
            (‖ψ‖ * (Real.exp γ * Real.exp (γ * (k : ℝ)) * (Real.exp (-γ)) ^ (k - m))) := by
          rw [hexp_eq]
      _ = (Real.exp γ * Real.exp (γ * (k : ℝ)) * ‖ψ‖) * (Real.exp (-γ) / ‖z‖) ^ (k - m) := by
          rw [div_eq_mul_inv, mul_pow]
          ring
  have hgeom_sum : ∑ m ∈ Finset.range k, q ^ (k - m) ≤ q / (1 - q) := by
    have hrefl : ∑ m ∈ Finset.range k, q ^ (k - m) =
        q * ∑ j ∈ Finset.range k, q ^ j := by
      rw [← Finset.sum_range_reflect (fun m => q ^ (k - m)) k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k - (k - 1 - j) = j + 1 := by omega
      rw [hsub, pow_succ']
    have hgs : ∑ j ∈ Finset.range k, q ^ j ≤ 1 / (1 - q) := by
      rw [le_div_iff₀ h1q_pos, geom_sum_mul_neg]
      linarith [pow_nonneg hq_nonneg k]
    calc ∑ m ∈ Finset.range k, q ^ (k - m)
        = q * ∑ j ∈ Finset.range k, q ^ j := hrefl
      _ ≤ q * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgs hq_nonneg
      _ = q / (1 - q) := by ring
  calc ‖volterraTail γ z ψ k‖
      ≤ ∑ m ∈ Finset.range k,
          ‖z ^ (-((k - m : ℕ) : ℤ)) • VolterraPhaseSpace.evalNeg γ ψ (m + 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range k, (Real.exp γ * Real.exp (γ * (k : ℝ)) * ‖ψ‖) * q ^ (k - m) :=
        Finset.sum_le_sum hterm
    _ = (Real.exp γ * Real.exp (γ * (k : ℝ)) * ‖ψ‖) * ∑ m ∈ Finset.range k, q ^ (k - m) := by
        rw [← Finset.mul_sum]
    _ ≤ (Real.exp γ * Real.exp (γ * (k : ℝ)) * ‖ψ‖) * (q / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
    _ = tailBoundConst γ z * Real.exp (γ * (k : ℝ)) * ‖ψ‖ := by
        dsimp only [tailBoundConst, q]
        ring

private noncomputable def volterraTailSum (z : ℂ) (ψ : VolterraPhaseSpace d γ) :
    VolterraVec d :=
  ∑' j : ℕ, Matrix.toEuclideanLin (A j) (volterraTail γ z ψ j)

include hA in
private lemma summable_volterraTailSum {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (ψ : VolterraPhaseSpace d γ) :
    Summable (fun j : ℕ => Matrix.toEuclideanLin (A j) (volterraTail γ z ψ j)) := by
  let C : ℝ := tailBoundConst γ z * ‖ψ‖
  refine Summable.of_norm_bounded (hA.summable.mul_left C) fun j => ?_
  calc ‖Matrix.toEuclideanLin (A j) (volterraTail γ z ψ j)‖
      ≤ matOpNorm (A j) * ‖volterraTail γ z ψ j‖ := norm_toEuclideanLin_apply_le _ _
    _ ≤ matOpNorm (A j) * (tailBoundConst γ z * Real.exp (γ * (j : ℝ)) * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (norm_volterraTail_le γ hz ψ j) (matOpNorm_nonneg _)
    _ = C * (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) := by
        dsimp only [C]
        ring

include hA in
private lemma volterraTailSum_add {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (ψ₁ ψ₂ : VolterraPhaseSpace d γ) :
    volterraTailSum A γ z (ψ₁ + ψ₂) = volterraTailSum A γ z ψ₁ + volterraTailSum A γ z ψ₂ := by
  unfold volterraTailSum
  have hpt : (fun j : ℕ => Matrix.toEuclideanLin (A j) (volterraTail γ z (ψ₁ + ψ₂) j)) =
      (fun j : ℕ => Matrix.toEuclideanLin (A j) (volterraTail γ z ψ₁ j) +
        Matrix.toEuclideanLin (A j) (volterraTail γ z ψ₂ j)) := by
    ext j : 1
    rw [volterraTail_add, map_add]
  rw [hpt]
  exact (summable_volterraTailSum A γ hA hz ψ₁).tsum_add
    (summable_volterraTailSum A γ hA hz ψ₂)

include hA in
private lemma volterraTailSum_smul {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (c : ℂ) (ψ : VolterraPhaseSpace d γ) :
    volterraTailSum A γ z (c • ψ) = c • volterraTailSum A γ z ψ := by
  unfold volterraTailSum
  have hpt : (fun j : ℕ => Matrix.toEuclideanLin (A j) (volterraTail γ z (c • ψ) j)) =
      (fun j : ℕ => c • Matrix.toEuclideanLin (A j) (volterraTail γ z ψ j)) := by
    ext j : 1
    rw [volterraTail_smul, map_smul]
  rw [hpt]
  exact (summable_volterraTailSum A γ hA hz ψ).tsum_const_smul c

include hA in
private lemma norm_volterraTailSum_le {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (ψ : VolterraPhaseSpace d γ) :
    ‖volterraTailSum A γ z ψ‖ ≤
      (tailBoundConst γ z * ∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ))) * ‖ψ‖ := by
  have hterm : ∀ j : ℕ,
      ‖Matrix.toEuclideanLin (A j) (volterraTail γ z ψ j)‖ ≤
        (tailBoundConst γ z * ‖ψ‖) * (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) := by
    intro j
    calc ‖Matrix.toEuclideanLin (A j) (volterraTail γ z ψ j)‖
        ≤ matOpNorm (A j) * ‖volterraTail γ z ψ j‖ := norm_toEuclideanLin_apply_le _ _
      _ ≤ matOpNorm (A j) * (tailBoundConst γ z * Real.exp (γ * (j : ℝ)) * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left (norm_volterraTail_le γ hz ψ j) (matOpNorm_nonneg _)
      _ = (tailBoundConst γ z * ‖ψ‖) * (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) := by ring
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
    (hA.summable.mul_left (tailBoundConst γ z * ‖ψ‖))
  calc ‖volterraTailSum A γ z ψ‖
      ≤ ∑' j : ℕ, ‖Matrix.toEuclideanLin (A j) (volterraTail γ z ψ j)‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j : ℕ, (tailBoundConst γ z * ‖ψ‖) * (matOpNorm (A j) * Real.exp (γ * (j : ℝ))) :=
        Summable.tsum_le_tsum hterm hs (hA.summable.mul_left (tailBoundConst γ z * ‖ψ‖))
    _ = (tailBoundConst γ z * ‖ψ‖) *
          ∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ)) := tsum_mul_left
    _ = (tailBoundConst γ z * ∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ))) * ‖ψ‖ := by
        ring

private noncomputable def resolventPhi0 (z : ℂ) (ψ : VolterraPhaseSpace d γ) : VolterraVec d :=
  Matrix.toEuclideanLin (charMatrix A z)⁻¹
    (VolterraPhaseSpace.evalNeg γ ψ 0 + volterraTailSum A γ z ψ)

private noncomputable def resolventSeq (z : ℂ) (ψ : VolterraPhaseSpace d γ) (k : ℕ) :
    VolterraVec d :=
  z ^ (-(k : ℤ)) • resolventPhi0 A γ z ψ + volterraTail γ z ψ k

include hA in
private lemma resolventPhi0_add {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (ψ₁ ψ₂ : VolterraPhaseSpace d γ) :
    resolventPhi0 A γ z (ψ₁ + ψ₂) = resolventPhi0 A γ z ψ₁ + resolventPhi0 A γ z ψ₂ := by
  simp only [resolventPhi0, VolterraPhaseSpace.evalNeg_add, volterraTailSum_add A γ hA hz]
  rw [add_add_add_comm, map_add]

include hA in
private lemma resolventPhi0_smul {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (c : ℂ) (ψ : VolterraPhaseSpace d γ) :
    resolventPhi0 A γ z (c • ψ) = c • resolventPhi0 A γ z ψ := by
  simp only [resolventPhi0, VolterraPhaseSpace.evalNeg_smul, volterraTailSum_smul A γ hA hz]
  rw [← smul_add, map_smul]

private noncomputable def resolventBoundConst (z : ℂ) : ℝ :=
  matOpNorm (charMatrix A z)⁻¹ *
    (1 + tailBoundConst γ z * ∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ))) +
    tailBoundConst γ z

private lemma resolventBoundConst_nonneg {z : ℂ} (hz : Real.exp (-γ) < ‖z‖) :
    0 ≤ resolventBoundConst A γ z := by
  have htail : 0 ≤ tailBoundConst γ z := tailBoundConst_nonneg hz
  have hsum : 0 ≤ ∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ)) :=
    tsum_nonneg fun j => mul_nonneg (matOpNorm_nonneg _) (Real.exp_pos _).le
  dsimp only [resolventBoundConst]
  exact add_nonneg (mul_nonneg (matOpNorm_nonneg _) (by positivity)) htail

include hA in
private lemma resolventSeq_norm_bound {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (ψ : VolterraPhaseSpace d γ) (k : ℕ) :
    ‖resolventSeq A γ z ψ k‖ * Real.exp (-γ * (k : ℝ)) ≤
      resolventBoundConst A γ z * ‖ψ‖ := by
  let C_tail : ℝ := tailBoundConst γ z
  let C_sum : ℝ := C_tail * ∑' j : ℕ, matOpNorm (A j) * Real.exp (γ * (j : ℝ))
  have hphi0_norm : ‖resolventPhi0 A γ z ψ‖ ≤
      matOpNorm (charMatrix A z)⁻¹ * (1 + C_sum) * ‖ψ‖ := by
    have hev0 : ‖VolterraPhaseSpace.evalNeg γ ψ 0‖ ≤ ‖ψ‖ := by
      rw [VolterraPhaseSpace.evalNeg_zero]
      exact BoundedContinuousFunction.norm_coe_le_norm ψ 0
    calc ‖resolventPhi0 A γ z ψ‖
        ≤ matOpNorm (charMatrix A z)⁻¹ *
            ‖VolterraPhaseSpace.evalNeg γ ψ 0 + volterraTailSum A γ z ψ‖ :=
          norm_toEuclideanLin_apply_le _ _
      _ ≤ matOpNorm (charMatrix A z)⁻¹ *
            (‖VolterraPhaseSpace.evalNeg γ ψ 0‖ + ‖volterraTailSum A γ z ψ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (matOpNorm_nonneg _)
      _ ≤ matOpNorm (charMatrix A z)⁻¹ * (‖ψ‖ + C_sum * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hev0 (norm_volterraTailSum_le A γ hA hz ψ)) (matOpNorm_nonneg _)
      _ = matOpNorm (charMatrix A z)⁻¹ * (1 + C_sum) * ‖ψ‖ := by ring
  have hz_exp : ‖z ^ (-(k : ℤ))‖ * Real.exp (-γ * (k : ℝ)) ≤ 1 := by
    calc ‖z ^ (-(k : ℤ))‖ * Real.exp (-γ * (k : ℝ))
        ≤ Real.exp (γ * (k : ℝ)) * Real.exp (-γ * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (norm_zpow_neg_le_exp hz k) (Real.exp_nonneg _)
      _ = 1 := by
          rw [← Real.exp_add]
          have h0 : γ * (k : ℝ) + -γ * (k : ℝ) = 0 := by ring
          rw [h0, Real.exp_zero]
  have htail_exp : ‖volterraTail γ z ψ k‖ * Real.exp (-γ * (k : ℝ)) ≤ C_tail * ‖ψ‖ := by
    calc ‖volterraTail γ z ψ k‖ * Real.exp (-γ * (k : ℝ))
        ≤ (C_tail * Real.exp (γ * (k : ℝ)) * ‖ψ‖) * Real.exp (-γ * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (norm_volterraTail_le γ hz ψ k) (Real.exp_nonneg _)
      _ = C_tail * ‖ψ‖ * (Real.exp (γ * (k : ℝ)) * Real.exp (-γ * (k : ℝ))) := by ring
      _ = C_tail * ‖ψ‖ := by
          rw [← Real.exp_add]
          have h0 : γ * (k : ℝ) + -γ * (k : ℝ) = 0 := by ring
          rw [h0, Real.exp_zero, mul_one]
  calc ‖resolventSeq A γ z ψ k‖ * Real.exp (-γ * (k : ℝ))
      ≤ (‖z ^ (-(k : ℤ)) • resolventPhi0 A γ z ψ‖ + ‖volterraTail γ z ψ k‖) *
          Real.exp (-γ * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_nonneg _)
    _ = (‖z ^ (-(k : ℤ))‖ * Real.exp (-γ * (k : ℝ))) * ‖resolventPhi0 A γ z ψ‖ +
          ‖volterraTail γ z ψ k‖ * Real.exp (-γ * (k : ℝ)) := by
        rw [norm_smul]
        ring
    _ ≤ 1 * (matOpNorm (charMatrix A z)⁻¹ * (1 + C_sum) * ‖ψ‖) + C_tail * ‖ψ‖ :=
        add_le_add
          (mul_le_mul hz_exp hphi0_norm (norm_nonneg _) zero_le_one)
          htail_exp
    _ = resolventBoundConst A γ z * ‖ψ‖ := by
        dsimp only [resolventBoundConst, C_sum, C_tail]
        ring

include hA in
private lemma resolventSeq_bddAbove {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (ψ : VolterraPhaseSpace d γ) :
    BddAbove (Set.range fun k : ℕ => ‖resolventSeq A γ z ψ k‖ * Real.exp (-γ * (k : ℝ))) :=
  ⟨_, by rintro _ ⟨k, rfl⟩; exact resolventSeq_norm_bound A γ hA hz ψ k⟩

private lemma resolvent_sub_eq_zero {z : ℂ} (hz : Real.exp (-γ) < ‖z‖)
    (hdet : (charMatrix A z).det ≠ 0) (φ : VolterraPhaseSpace d γ)
    (hφ : (z • (1 : VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ) -
      volterraOp A γ hA) φ = 0) : φ = 0 := by
  have hzeq : z • φ = volterraOp A γ hA φ := by
    have h0 : z • φ - volterraOp A γ hA φ = 0 := by
      simpa [sub_apply, smul_apply, one_apply_eq_self] using hφ
    exact sub_eq_zero.mp h0
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos (-γ)).trans hz)
  have hrec : ∀ k : ℕ, VolterraPhaseSpace.evalNeg γ φ k =
      z ^ (-(k : ℤ)) • VolterraPhaseSpace.evalNeg γ φ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : z • VolterraPhaseSpace.evalNeg γ φ (k + 1) =
          VolterraPhaseSpace.evalNeg γ φ k := by
        have h := congrArg (fun η => VolterraPhaseSpace.evalNeg γ η (k + 1)) hzeq
        rwa [VolterraPhaseSpace.evalNeg_smul, volterraOp_evalNeg_succ] at h
      have hk' := congrArg (fun v : VolterraVec d => z⁻¹ • v) hk
      rw [smul_smul, inv_mul_cancel₀ hz_ne, one_smul, ih, smul_smul] at hk'
      rw [hk']
      congr 1
      have hpow : z⁻¹ * z ^ (-(k : ℤ)) = z ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [show z⁻¹ = z ^ (-1 : ℤ) from by simp, ← zpow_add₀ hz_ne]
        congr 1
        omega
      exact hpow
  have hker : Matrix.toEuclideanLin (charMatrix A z) (VolterraPhaseSpace.evalNeg γ φ 0) = 0 := by
    rw [toEuclideanLin_charMatrix_apply A γ hA hz, sub_eq_zero]
    have h0 : z • VolterraPhaseSpace.evalNeg γ φ 0 = volterraFunctional A γ hA φ := by
      have h := congrArg (fun η => VolterraPhaseSpace.evalNeg γ η 0) hzeq
      rwa [VolterraPhaseSpace.evalNeg_smul, volterraOp_evalNeg_zero] at h
    rw [h0, volterraFunctional_apply]
    refine tsum_congr fun j => ?_
    rw [hrec j, map_smul]
  have hphi0 : VolterraPhaseSpace.evalNeg γ φ 0 = 0 := by
    have hmul : (charMatrix A z)⁻¹ * charMatrix A z = 1 :=
      Matrix.nonsing_inv_mul _ hdet.isUnit
    calc VolterraPhaseSpace.evalNeg γ φ 0
        = Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℂ)
            (VolterraPhaseSpace.evalNeg γ φ 0) := (toEuclideanLin_one_apply _).symm
      _ = Matrix.toEuclideanLin ((charMatrix A z)⁻¹ * charMatrix A z)
            (VolterraPhaseSpace.evalNeg γ φ 0) := by rw [hmul]
      _ = Matrix.toEuclideanLin (charMatrix A z)⁻¹
            (Matrix.toEuclideanLin (charMatrix A z) (VolterraPhaseSpace.evalNeg γ φ 0)) :=
          toEuclideanLin_mul_apply _ _ _
      _ = 0 := by rw [hker, map_zero]
  apply VolterraPhaseSpace.ext_evalNeg γ
  intro k
  rw [hrec k, hphi0, smul_zero, VolterraPhaseSpace.evalNeg_zero_vec]

/-- For `|z| > e^{-γ}`, if `det Δ(z) ≠ 0`, then `z` lies in the resolvent set of `volterraOp`. -/
theorem mem_resolventSet_volterraOp_of_det_ne_zero {z : ℂ}
    (hz : Real.exp (-γ) < ‖z‖) (hdet : (charMatrix A z).det ≠ 0) :
    z ∈ _root_.resolventSet ℂ (volterraOp A γ hA) := by
  have hz_pos : 0 < ‖z‖ := (Real.exp_pos (-γ)).trans hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hCR_nonneg : 0 ≤ resolventBoundConst A γ z := resolventBoundConst_nonneg A γ hz
  let R : VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ :=
    LinearMap.mkContinuous
      { toFun := fun ψ =>
          VolterraPhaseSpace.ofSeq γ (resolventSeq A γ z ψ) (resolventSeq_bddAbove A γ hA hz ψ)
        map_add' := fun ψ₁ ψ₂ => by
          apply VolterraPhaseSpace.ext_evalNeg γ
          intro k
          simp only [VolterraPhaseSpace.evalNeg_ofSeq, VolterraPhaseSpace.evalNeg_add,
            resolventSeq, resolventPhi0_add A γ hA hz, volterraTail_add, smul_add]
          abel
        map_smul' := fun c ψ => by
          apply VolterraPhaseSpace.ext_evalNeg γ
          intro k
          simp only [RingHom.id_apply, VolterraPhaseSpace.evalNeg_ofSeq,
            VolterraPhaseSpace.evalNeg_smul, resolventSeq, resolventPhi0_smul A γ hA hz,
            volterraTail_smul, smul_add]
          rw [smul_comm] }
      (resolventBoundConst A γ z)
      (fun ψ => VolterraPhaseSpace.norm_le_of_forall γ (mul_nonneg hCR_nonneg (norm_nonneg ψ))
        (fun k => by
          rw [LinearMap.coe_mk, AddHom.coe_mk, VolterraPhaseSpace.evalNeg_ofSeq]
          exact resolventSeq_norm_bound A γ hA hz ψ k))
  let S : VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ :=
    z • (1 : VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ) - volterraOp A γ hA
  have hSR : S * R = 1 := by
    ext ψ : 1
    change S (R ψ) = ψ
    apply VolterraPhaseSpace.ext_evalNeg γ
    intro k
    cases k with
    | zero =>
      have hR0 : VolterraPhaseSpace.evalNeg γ (R ψ) 0 = resolventPhi0 A γ z ψ := by
        dsimp only [R]
        rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          VolterraPhaseSpace.evalNeg_ofSeq, resolventSeq, volterraTail_zero, add_zero,
          Nat.cast_zero, neg_zero, zpow_zero, one_smul]
      have hfunc : volterraFunctional A γ hA (R ψ) =
          (∑' j : ℕ, z ^ (-(j : ℤ)) • Matrix.toEuclideanLin (A j) (resolventPhi0 A γ z ψ)) +
            volterraTailSum A γ z ψ := by
        rw [volterraFunctional_apply]
        have hpt : (fun j : ℕ =>
            Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ (R ψ) j)) =
            (fun j : ℕ =>
              z ^ (-(j : ℤ)) • Matrix.toEuclideanLin (A j) (resolventPhi0 A γ z ψ) +
                Matrix.toEuclideanLin (A j) (volterraTail γ z ψ j)) := by
          ext j : 1
          simp [R, resolventSeq, map_add, map_smul]
        rw [hpt]
        exact (summable_zpow_toEuclideanLin A γ hA hz _).tsum_add
          (summable_volterraTailSum A γ hA hz ψ)
      have hmul : charMatrix A z * (charMatrix A z)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ hdet.isUnit
      have hchar : Matrix.toEuclideanLin (charMatrix A z) (resolventPhi0 A γ z ψ) =
          VolterraPhaseSpace.evalNeg γ ψ 0 + volterraTailSum A γ z ψ := by
        dsimp only [resolventPhi0]
        rw [← toEuclideanLin_mul_apply, hmul, toEuclideanLin_one_apply]
      have hS0 : VolterraPhaseSpace.evalNeg γ (S (R ψ)) 0 =
          z • VolterraPhaseSpace.evalNeg γ (R ψ) 0 - volterraFunctional A γ hA (R ψ) := by
        dsimp only [S]
        rw [sub_apply, smul_apply, one_apply_eq_self, VolterraPhaseSpace.evalNeg_sub,
          VolterraPhaseSpace.evalNeg_smul, volterraOp_evalNeg_zero]
      calc VolterraPhaseSpace.evalNeg γ (S (R ψ)) 0
          = z • VolterraPhaseSpace.evalNeg γ (R ψ) 0 - volterraFunctional A γ hA (R ψ) := hS0
        _ = (z • resolventPhi0 A γ z ψ -
              ∑' j : ℕ, z ^ (-(j : ℤ)) • Matrix.toEuclideanLin (A j) (resolventPhi0 A γ z ψ)) -
              volterraTailSum A γ z ψ := by
            rw [hR0, hfunc]
            abel
        _ = Matrix.toEuclideanLin (charMatrix A z) (resolventPhi0 A γ z ψ) -
              volterraTailSum A γ z ψ := by
            rw [toEuclideanLin_charMatrix_apply A γ hA hz]
        _ = VolterraPhaseSpace.evalNeg γ ψ 0 := by
            rw [hchar, add_sub_cancel_right]
    | succ k =>
      have hR_succ : VolterraPhaseSpace.evalNeg γ (R ψ) (k + 1) =
          resolventSeq A γ z ψ (k + 1) := by
        simp [R]
      have hR_k : VolterraPhaseSpace.evalNeg γ (R ψ) k = resolventSeq A γ z ψ k := by
        simp [R]
      have hcancel : z • (z ^ (-((k + 1 : ℕ) : ℤ)) • resolventPhi0 A γ z ψ) -
          z ^ (-(k : ℤ)) • resolventPhi0 A γ z ψ = 0 := by
        have hpow : z * z ^ (-((k + 1 : ℕ) : ℤ)) = z ^ (-(k : ℤ)) := by
          rw [← zpow_one_add₀ hz_ne]
          congr 1
          omega
        rw [smul_smul, hpow, sub_self]
      have hS_succ : VolterraPhaseSpace.evalNeg γ (S (R ψ)) (k + 1) =
          z • VolterraPhaseSpace.evalNeg γ (R ψ) (k + 1) -
            VolterraPhaseSpace.evalNeg γ (R ψ) k := by
        dsimp only [S]
        rw [sub_apply, smul_apply, one_apply_eq_self, VolterraPhaseSpace.evalNeg_sub,
          VolterraPhaseSpace.evalNeg_smul, volterraOp_evalNeg_succ]
      calc VolterraPhaseSpace.evalNeg γ (S (R ψ)) (k + 1)
          = z • VolterraPhaseSpace.evalNeg γ (R ψ) (k + 1) -
              VolterraPhaseSpace.evalNeg γ (R ψ) k := hS_succ
        _ = (z • (z ^ (-((k + 1 : ℕ) : ℤ)) • resolventPhi0 A γ z ψ) -
              z ^ (-(k : ℤ)) • resolventPhi0 A γ z ψ) +
              (z • volterraTail γ z ψ (k + 1) - volterraTail γ z ψ k) := by
            rw [hR_succ, hR_k]
            dsimp only [resolventSeq]
            rw [smul_add]
            abel
        _ = VolterraPhaseSpace.evalNeg γ ψ (k + 1) := by
            rw [hcancel, zero_add, volterraTail_step γ hz_ne ψ k]
  have hRS : R * S = 1 := by
    have hzero : S * (R * S - 1) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hSR, one_mul, sub_self]
    ext φ : 1
    have h0 : S ((R * S - 1) φ) = 0 := by
      change (S * (R * S - 1)) φ = 0
      rw [hzero]
      rfl
    have hdiff0 : (R * S - 1) φ = 0 := resolvent_sub_eq_zero A γ hA hz hdet _ h0
    exact sub_eq_zero.mp hdiff0
  have hright : (algebraMap ℂ (VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ) z -
      volterraOp A γ hA) * R = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact hSR
  have hleft : R * (algebraMap ℂ (VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ) z -
      volterraOp A γ hA) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact hRS
  exact _root_.spectrum.mem_resolventSet_of_left_right_inverse hright hleft

/-- Spectral characterization for `|z| > e^{-γ}`:
`det Δ(z) = 0 ↔ z ∈ spectrum ℂ (volterraOp)`. -/
theorem det_charMatrix_eq_zero_iff_mem_spectrum {z : ℂ} (hz : Real.exp (-γ) < ‖z‖) :
    (charMatrix A z).det = 0 ↔ z ∈ spectrum ℂ (volterraOp A γ hA) := by
  constructor
  · intro hdet
    by_contra hz_not
    have hz_unit : IsUnit (algebraMap ℂ (VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ) z -
        volterraOp A γ hA) :=
      _root_.spectrum.notMem_iff.mp hz_not
    obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let v : VolterraVec d := WithLp.toLp 2 v₀
    have hv_ne : v ≠ 0 := fun hv0 => hv₀_ne (congrArg WithLp.ofLp hv0)
    have hv_ker : Matrix.toEuclideanLin (charMatrix A z) v = 0 := by
      ext i
      exact congrFun hv₀_ker i
    have heigen_v : z • v = ∑' j : ℕ, z ^ (-(j : ℤ)) • Matrix.toEuclideanLin (A j) v := by
      have h0 := hv_ker
      rw [toEuclideanLin_charMatrix_apply A γ hA hz v, sub_eq_zero] at h0
      exact h0
    have hφ_bdd :
        BddAbove (Set.range fun k : ℕ => ‖z ^ (-(k : ℤ)) • v‖ * Real.exp (-γ * (k : ℝ))) := by
      refine ⟨‖v‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [norm_smul]
      calc ‖z ^ (-(k : ℤ))‖ * ‖v‖ * Real.exp (-γ * (k : ℝ))
          ≤ Real.exp (γ * (k : ℝ)) * ‖v‖ * Real.exp (-γ * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_zpow_neg_le_exp hz k) (norm_nonneg v))
              (Real.exp_nonneg _)
        _ = ‖v‖ * (Real.exp (γ * (k : ℝ)) * Real.exp (-γ * (k : ℝ))) := by ring
        _ = ‖v‖ := by
            rw [← Real.exp_add]
            have h0 : γ * (k : ℝ) + -γ * (k : ℝ) = 0 := by ring
            rw [h0, Real.exp_zero, mul_one]
    let φ : VolterraPhaseSpace d γ :=
      VolterraPhaseSpace.ofSeq γ (fun k : ℕ => z ^ (-(k : ℤ)) • v) hφ_bdd
    have hφ_ne : φ ≠ 0 := by
      intro hφ0
      apply hv_ne
      have h0 := congrArg (fun η => VolterraPhaseSpace.evalNeg γ η 0) hφ0
      rw [VolterraPhaseSpace.evalNeg_ofSeq, VolterraPhaseSpace.evalNeg_zero_vec] at h0
      simp only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] at h0
      exact h0
    have hz_ne : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos (-γ)).trans hz)
    have hTφ : volterraOp A γ hA φ = z • φ := by
      apply VolterraPhaseSpace.ext_evalNeg γ
      intro k
      cases k with
      | zero =>
        rw [volterraOp_evalNeg_zero, VolterraPhaseSpace.evalNeg_smul,
          VolterraPhaseSpace.evalNeg_ofSeq, Nat.cast_zero, neg_zero, zpow_zero, one_smul,
          volterraFunctional_apply]
        have hpt : (fun j : ℕ =>
            Matrix.toEuclideanLin (A j) (VolterraPhaseSpace.evalNeg γ φ j)) =
            (fun j : ℕ => z ^ (-(j : ℤ)) • Matrix.toEuclideanLin (A j) v) := by
          ext j : 1
          simp [φ, map_smul]
        rw [hpt, ← heigen_v]
      | succ k =>
        rw [volterraOp_evalNeg_succ, VolterraPhaseSpace.evalNeg_smul,
          VolterraPhaseSpace.evalNeg_ofSeq, VolterraPhaseSpace.evalNeg_ofSeq]
        have hpow : z * z ^ (-((k + 1 : ℕ) : ℤ)) = z ^ (-(k : ℤ)) := by
          rw [← zpow_one_add₀ hz_ne]
          congr 1
          omega
        rw [smul_smul, hpow]
    have hker_φ : (algebraMap ℂ (VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ) z -
        volterraOp A γ hA) φ = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, hTφ, sub_self]
    obtain ⟨u, hu⟩ := hz_unit
    have hφ0 : φ = 0 := by
      calc φ = (1 : VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ) φ := rfl
        _ = ((↑u⁻¹ * ↑u : VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ)) φ := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = (↑u⁻¹ : VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ)
              ((algebraMap ℂ (VolterraPhaseSpace d γ →L[ℂ] VolterraPhaseSpace d γ) z -
                volterraOp A γ hA) φ) := by
            rw [hu]
            rfl
        _ = 0 := by rw [hker_φ, map_zero]
    exact hφ_ne hφ0
  · intro hz_spec
    by_contra hdet
    have hres := mem_resolventSet_volterraOp_of_det_ne_zero A γ hA hz hdet
    rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff] at hres
    exact hres hz_spec

end VolterraSpectral

end Papers.arxiv_2401_10767
