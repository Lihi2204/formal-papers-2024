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

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Papers.arxiv_2405_07752.PartSyncFiringMap
public import Papers.arxiv_2405_07752.EquidistMatrix

/-!
# Equi-Distributed Firing-Map Jacobian Bridge (Section 4.5)

This module proves that at `τ = 0`, the packed `N`-cluster equi-distributed state
`equidistStateFP` is a fixed point of the single-step firing map `firingStepMap` for the uniform
singleton cluster distribution, and that the Fréchet derivatives of `firingStepMap` and its
`N`-fold iterate `(firingStepMap ... 0)^[N]` (= `returnPhi ... 0`) at `equidistStateFP` agree
identically with `equidistJacobianM` and `equidistJacobianM ^ N` from `EquidistMatrix.lean`, for
Section 4.5 (`TWOCLUST`) of Bastien Fernandez and Matteo Tanzi, *Feedback-delay dependence of the
stability of cluster periodic orbits in populations of degrade-and-fire oscillators with common
activator* (`arXiv:2405.07752v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.equidistStateFP`: packed `N`-cluster equi-distributed fixed-point
  state at `τ = 0`.
* `Papers.arxiv_2405_07752.firingStepMap_equidist_fixed`: single-step fixed-point invariance.
* `Papers.arxiv_2405_07752.matToCLM`: continuous linear map `(Fin N → ℝ) →L[ℝ] (Fin N → ℝ)`
  associated with an `N × N` real matrix.
* `Papers.arxiv_2405_07752.hasFDerivAt_firingStepMap_equidist`,
  `Papers.arxiv_2405_07752.fderiv_firingStepMap_equidist`: exact single-step Jacobian bridge
  to `equidistJacobianM`.
* `Papers.arxiv_2405_07752.hasFDerivAt_iter_firingStepMap_equidist`,
  `Papers.arxiv_2405_07752.fderiv_iter_firingStepMap_equidist`,
  `Papers.arxiv_2405_07752.fderiv_returnPhi_equidist_mulVec`: exact full-period Jacobian bridge
  to `equidistJacobianM ^ N`.

## Source correspondence

* Section 4.5 (`TWOCLUST`, lines 740–770): exact firing-map derivative `M_N` and return-map
  derivative `M_N^N` at the equi-distributed fixed point.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### Equi-Distributed Fixed Point and Jacobian Bridge to `equidistJacobianM` -/

/-- Packed `N`-cluster equi-distributed fixed-point state at `τ = 0`. -/
noncomputable def equidistStateFP (N : ℕ) (hN : 0 < N) (R β ν : ℝ) : Fin N → ℝ :=
  packClusterState hN
    (fun k ↦ (((N : ℝ) - 1 - (k.1 : ℝ)) / (N : ℝ)) * (R + ν * equidistActivatorFP N R β ν))
    (equidistActivatorFP N R β ν)

theorem equidistStateFP_def (N : ℕ) (hN : 0 < N) (R β ν : ℝ) :
    equidistStateFP N hN R β ν =
      packClusterState hN
        (fun k ↦ (((N : ℝ) - 1 - (k.1 : ℝ)) / (N : ℝ)) * (R + ν * equidistActivatorFP N R β ν))
        (equidistActivatorFP N R β ν) := by rfl

@[simp]
theorem equidistStateFP_apply (N : ℕ) (hN : 0 < N) (R β ν : ℝ) (k : Fin N) :
    equidistStateFP N hN R β ν k =
      if k.1 < N - 1 then
        (((N : ℝ) - 1 - (k.1 : ℝ)) / (N : ℝ)) * (R + ν * equidistActivatorFP N R β ν)
      else equidistActivatorFP N R β ν := by
  rw [equidistStateFP_def, packClusterState_apply]

@[simp]
theorem unpackClusterA_equidistStateFP (N : ℕ) (hN : 0 < N) (R β ν : ℝ) :
    unpackClusterA hN (equidistStateFP N hN R β ν) = equidistActivatorFP N R β ν := by
  simp [unpackClusterA_def]

theorem unpackClusterY_equidistStateFP (N : ℕ) (hN : 0 < N) (R β ν : ℝ) (k : Fin N) :
    unpackClusterY (equidistStateFP N hN R β ν) k =
      if k.1 < N - 1 then
        (((N : ℝ) - 1 - (k.1 : ℝ)) / (N : ℝ)) * (R + ν * equidistActivatorFP N R β ν)
      else 0 := by
  by_cases hk : k.1 < N - 1 <;> simp [hk]

private theorem sum_nat_sub_lt (N : ℕ) (hN : 1 ≤ N) :
    (∑ k : Fin N, if k.1 < N - 1 then ((N : ℝ) - 1 - (k.1 : ℝ)) else 0) =
      ((N : ℝ) - 1) * (N : ℝ) / 2 := by
  have hsum_all : (∑ k : Fin N, ((N : ℝ) - 1 - (k.1 : ℝ))) = ((N : ℝ) - 1) * (N : ℝ) / 2 := by
    have hnat : 2 * (∑ k : Fin N, (N - 1 - k.1)) = (N - 1) * N := by
      have h1 : ∑ k : Fin N, (N - 1 - k.1) = ∑ k ∈ Finset.range N, k := by
        rw [← Fin.sum_univ_eq_sum_range]
        let e : Fin N ≃ Fin N :=
          { toFun := fun k ↦ ⟨N - 1 - k.1, by omega⟩
            invFun := fun k ↦ ⟨N - 1 - k.1, by omega⟩
            left_inv := fun k ↦ Fin.ext (by dsimp; omega)
            right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
        exact Equiv.sum_comp e (fun k : Fin N ↦ k.1)
      rw [h1, mul_comm, Finset.sum_range_id_mul_two, mul_comm]
    have hcast : (∑ k : Fin N, ((N : ℝ) - 1 - (k.1 : ℝ))) =
        ((∑ k : Fin N, (N - 1 - k.1) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_sub (by omega), Nat.cast_sub hN, Nat.cast_one]
    have hcast2 : (2 : ℝ) * ((∑ k : Fin N, (N - 1 - k.1) : ℕ) : ℝ) = ((N : ℝ) - 1) * (N : ℝ) := by
      have := congrArg (fun n : ℕ ↦ (n : ℝ)) hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hN, Nat.cast_one] at this
      exact this
    linarith
  rw [← hsum_all]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 < N - 1
  · simp [hk]
  · have hkeq : k.1 = N - 1 := by omega
    simp only [hk, ↓reduceIte]; rw [hkeq, Nat.cast_sub hN, Nat.cast_one]; ring

private theorem equidist_prefixMean_and_mFwd {N : ℕ} (hN : 2 ≤ N) (hN_pos : 0 < N)
    {c : ClusterDist N N} (hc : ∀ k, c.sizes k = 1) (R β ν : ℝ) :
    let uFP := equidistStateFP N hN_pos R β ν
    let A_FP := equidistActivatorFP N R β ν
    clusterPrefixMean hN_pos c uFP = ((N : ℝ) - 1) * (R + ν * A_FP) / (2 * (N : ℝ)) ∧
      clusterPrefixMean hN_pos c uFP +
        (c.sizes ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ : ℝ) / (N : ℝ) * (R + ν * A_FP) =
        (((N : ℝ) + 1) * (R + ν * A_FP)) / (2 * (N : ℝ)) := by
  intro uFP A_FP
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hm0 : clusterPrefixMean hN_pos c uFP = ((N : ℝ) - 1) * (R + ν * A_FP) / (2 * (N : ℝ)) := by
    rw [clusterPrefixMean_def]
    have hsum : (∑ k : Fin N, if k.1 < N - 1 then (c.sizes k : ℝ) * uFP k else 0) =
        (∑ k : Fin N, if k.1 < N - 1 then ((N : ℝ) - 1 - (k.1 : ℝ)) else 0) *
          ((R + ν * A_FP) / (N : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.1 < N - 1
      · simp only [hk, ↓reduceIte, hc k, Nat.cast_one, one_mul, uFP, equidistStateFP,
          packClusterState_apply, A_FP]; ring
      · simp [hk]
    rw [hsum, sum_nat_sub_lt N (by omega)]; field_simp [hN0]
  refine ⟨hm0, ?_⟩
  rw [hm0, hc, Nat.cast_one]; field_simp [hN0]; ring

/-- The `N`-cluster equi-distributed state `equidistStateFP` is a fixed point of the single
firing map `firingStepMap` at `τ = 0`. -/
theorem firingStepMap_equidist_fixed {N : ℕ} (hN : 2 ≤ N) (hN_pos : 0 < N)
    {c : ClusterDist N N} (hc : ∀ k, c.sizes k = 1) {R β ν : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) :
    firingStepMap hN_pos c R β ν 0 (equidistStateFP N hN_pos R β ν) =
      equidistStateFP N hN_pos R β ν := by
  set uFP := equidistStateFP N hN_pos R β ν
  set A_FP := equidistActivatorFP N R β ν
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hmFwd := (equidist_prefixMean_and_mFwd hN hN_pos hc R β ν).2
  have hA_val : uFP ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ = A_FP := by
    simp [uFP, equidistStateFP, A_FP]
  have hΔ : uFP ⟨N - 2, by omega⟩ = (R + ν * A_FP) / (N : ℝ) := by
    have hk2 : N - 2 < N - 1 := by omega
    simp only [uFP, equidistStateFP, packClusterState_apply, hk2, ↓reduceIte, A_FP]
    rw [Nat.cast_sub hN, Nat.cast_ofNat]; field_simp [hN0]; ring
  ext r; rw [firingStepMap_apply]
  simp only [hN, ↓reduceDIte, bwdAffineEval_zero_tau, unpackClusterA_def, hA_val]
  by_cases hr0 : r.1 = 0
  · simp only [hr0, ↓reduceIte]
    have hlt0 : (0 : ℕ) < N - 1 := by omega
    rw [hΔ]
    simp only [uFP, equidistStateFP, packClusterState_apply, hr0, hlt0, ↓reduceIte,
      Nat.cast_zero, sub_zero, A_FP]
    field_simp [hN0]
  · by_cases hrl : r.1 < N - 1
    · simp only [hr0, hrl, ↓reduceIte, ↓reduceDIte]
      have hr1 : r.1 - 1 < N - 1 := by omega
      rw [hΔ]
      simp only [uFP, equidistStateFP, packClusterState_apply, hr1, hrl, ↓reduceIte, A_FP,
        Nat.cast_sub (by omega : 1 ≤ r.1), Nat.cast_one]
      field_simp [hN0]; ring
    · simp only [hr0, hrl, ↓reduceIte, ↓reduceDIte]
      have hreq : r = ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [hmFwd, hΔ, hreq, hA_val, ← phiFlow_affine_eq_fwdAffineEval hβ.ne',
        phiFlow_equidist_eq_self_iff (by omega) hβ.ne']
      exact equidistRootFun_equidistActivatorFP hN hR hν hνβ

private theorem hasFDerivAt_fwdAffineEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (hβ : β ≠ 0) {m t A : E → ℝ} {Lm Lt LA : E →L[ℝ] ℝ} {x : E}
    (hm : HasFDerivAt m Lm x) (ht : HasFDerivAt t Lt x) (hA : HasFDerivAt A LA x) :
    HasFDerivAt (fun y ↦ fwdAffineEval β (m y) (t y) (A y))
      (((1 - Real.exp (-β * t x)) / β) • Lm +
        ((m x + 1 / β - β * A x) * Real.exp (-β * t x) - 1 / β) • Lt +
        (Real.exp (-β * t x)) • LA) x := by
  have hexp : HasFDerivAt (fun y ↦ Real.exp (-β * t y))
      ((Real.exp (-β * t x) * (-β)) • Lt) x := by
    have h1 := (ht.const_mul (-β)).exp
    convert h1 using 1; ext v
    change (Real.exp (-β * t x) * (-β)) * Lt v = Real.exp (-β * t x) * ((-β) * Lt v)
    ring
  have hterm1 : HasFDerivAt (fun y ↦ A y * Real.exp (-β * t y))
      (A x • ((Real.exp (-β * t x) * (-β)) • Lt) + Real.exp (-β * t x) • LA) x :=
    hA.mul hexp
  have hm_lin : HasFDerivAt (fun y ↦ m y / β + 1 / β ^ 2) ((1 / β) • Lm) x := by
    have h1 := (hm.mul_const β⁻¹).add (hasFDerivAt_const (1 / β ^ 2) x)
    have heq : (fun y ↦ m y / β + 1 / β ^ 2) = fun y ↦ m y * β⁻¹ + 1 / β ^ 2 :=
      funext fun y ↦ by rw [div_eq_mul_inv]
    rw [heq]; convert h1 using 1; ext v; simp [one_div]
  have h1sub : HasFDerivAt (fun y ↦ 1 - Real.exp (-β * t y))
      ((-(Real.exp (-β * t x) * (-β))) • Lt) x := by
    have h1 := (hasFDerivAt_const (1 : ℝ) x).sub hexp
    convert h1 using 1; ext v
    change (-(Real.exp (-β * t x) * (-β))) * Lt v = 0 - (Real.exp (-β * t x) * (-β)) * Lt v
    ring
  have hterm2 : HasFDerivAt (fun y ↦ (m y / β + 1 / β ^ 2) * (1 - Real.exp (-β * t y)))
      ((m x / β + 1 / β ^ 2) • ((-(Real.exp (-β * t x) * (-β))) • Lt) +
        (1 - Real.exp (-β * t x)) • ((1 / β) • Lm)) x :=
    hm_lin.mul h1sub
  have hterm3 : HasFDerivAt (fun y ↦ t y / β) ((1 / β) • Lt) x := by
    have h1 := ht.mul_const β⁻¹
    have heq : (fun y ↦ t y / β) = fun y ↦ t y * β⁻¹ := funext fun y ↦ by rw [div_eq_mul_inv]
    rw [heq]; convert h1 using 1; ext v; simp [one_div]
  have htot := (hterm1.add hterm2).sub hterm3
  convert htot using 1
  · ext y; simp only [fwdAffineEval_def, Pi.add_apply, Pi.sub_apply]
  · ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    field_simp [hβ]; ring

/-- Continuous linear map `(Fin N → ℝ) →L[ℝ] (Fin N → ℝ)` induced by a matrix `M`. -/
noncomputable def matToCLM {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun r ↦ ∑ c : Fin N, M r c • ContinuousLinearMap.proj (R := ℝ) c

@[simp]
theorem matToCLM_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    matToCLM M v = M.mulVec v := by
  ext r; simp [matToCLM, Matrix.mulVec, dotProduct]

private theorem matToCLM_one {N : ℕ} :
    matToCLM (1 : Matrix (Fin N) (Fin N) ℝ) = ContinuousLinearMap.id ℝ (Fin N → ℝ) := by
  ext v r; simp

private theorem matToCLM_mul {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) :
    matToCLM (M₁ * M₂) = (matToCLM M₁).comp (matToCLM M₂) := by
  ext v r; simp [Matrix.mulVec_mulVec]

/-- Exact Fréchet derivative `HasFDerivAt` of `firingStepMap` at `equidistStateFP` (`τ = 0`)
equals `matToCLM (equidistJacobianM N hN R β ν)`. -/
theorem hasFDerivAt_firingStepMap_equidist {N : ℕ} (hN : 2 ≤ N) (hN_pos : 0 < N)
    {c : ClusterDist N N} (hc : ∀ k, c.sizes k = 1) (R β ν : ℝ) (hβ : β ≠ 0) :
    HasFDerivAt (firingStepMap hN_pos c R β ν 0)
      (matToCLM (equidistJacobianM N hN R β ν))
      (equidistStateFP N hN_pos R β ν) := by
  set uFP := equidistStateFP N hN_pos R β ν
  set A_FP := equidistActivatorFP N R β ν
  set xLast := (R + ν * A_FP) / (N : ℝ)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hmFwd_val := (equidist_prefixMean_and_mFwd hN hN_pos hc R β ν).2
  have hΔ_val : uFP ⟨N - 2, by omega⟩ = xLast := by
    have hk2 : N - 2 < N - 1 := by omega
    simp only [uFP, equidistStateFP, packClusterState_apply, hk2, ↓reduceIte, A_FP, xLast]
    rw [Nat.cast_sub hN, Nat.cast_ofNat]; field_simp [hN0]; ring
  have hA_val : unpackClusterA hN_pos uFP = A_FP := by
    simp [unpackClusterA_def, uFP, equidistStateFP, A_FP]
  have hproj : ∀ k : Fin N,
      HasFDerivAt (fun u : Fin N → ℝ ↦ u k) (ContinuousLinearMap.proj (R := ℝ) k) uFP :=
    fun k ↦ hasFDerivAt_apply k uFP
  have hm0_fd : HasFDerivAt (fun u : Fin N → ℝ ↦ clusterPrefixMean hN_pos c u)
      ((1 / (N : ℝ)) • ∑ k : Fin N,
        if k.1 < N - 1 then ContinuousLinearMap.proj (R := ℝ) k else 0) uFP := by
    have hsum : HasFDerivAt
        (fun u : Fin N → ℝ ↦ ∑ k : Fin N, if k.1 < N - 1 then (c.sizes k : ℝ) * u k else 0)
        (∑ k : Fin N, if k.1 < N - 1 then ContinuousLinearMap.proj (R := ℝ) k else 0) uFP := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      by_cases hk : k.1 < N - 1
      · simp only [hk, ↓reduceIte, hc k, Nat.cast_one, one_mul]; exact hproj k
      · simp only [hk, ↓reduceIte]; exact hasFDerivAt_const 0 uFP
    have hdiv := hsum.mul_const (N : ℝ)⁻¹
    have heq : (fun u : Fin N → ℝ ↦ clusterPrefixMean hN_pos c u) =
        fun u ↦ (∑ k : Fin N, if k.1 < N - 1 then (c.sizes k : ℝ) * u k else 0) * (N : ℝ)⁻¹ :=
      funext fun u ↦ by rw [clusterPrefixMean_def, div_eq_mul_inv]
    rw [heq]; convert hdiv using 1; ext v; simp [one_div]
  have hmFwd_fd : HasFDerivAt
      (fun u : Fin N → ℝ ↦ clusterPrefixMean hN_pos c u +
        (c.sizes ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ : ℝ) / (N : ℝ) *
          (R + ν * unpackClusterA hN_pos u))
      (((1 / (N : ℝ)) • ∑ k : Fin N,
          if k.1 < N - 1 then ContinuousLinearMap.proj (R := ℝ) k else 0) +
        (ν / (N : ℝ)) • ContinuousLinearMap.proj (R := ℝ) ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩)
      uFP := by
    have h2 : HasFDerivAt
        (fun u : Fin N → ℝ ↦ (c.sizes ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ : ℝ) / (N : ℝ) *
          (R + ν * unpackClusterA hN_pos u))
        ((ν / (N : ℝ)) • ContinuousLinearMap.proj (R := ℝ) ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩)
        uFP := by
      have h' := (((hasFDerivAt_const R uFP).add
        ((hproj ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩).const_mul ν)).const_mul
        ((c.sizes ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ : ℝ) / (N : ℝ)))
      have heq : (fun u : Fin N → ℝ ↦
            (c.sizes ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ : ℝ) / (N : ℝ) *
              (R + ν * unpackClusterA hN_pos u)) =
          fun u ↦ (c.sizes ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ : ℝ) / (N : ℝ) *
            (R + ν * u ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩) :=
        funext fun u ↦ by rw [unpackClusterA_def]
      rw [heq]; convert h' using 1; ext v
      simp [hc, div_eq_mul_inv]; ring
    exact hm0_fd.add h2
  refine hasFDerivAt_pi.mpr fun r ↦ ?_
  by_cases hr0 : r.1 = 0
  · have h0_lt : (0 : ℕ) < N - 1 := by omega
    have hf : (fun u : Fin N → ℝ ↦ firingStepMap hN_pos c R β ν 0 u r) =
        fun u ↦ (R + ν * u ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩) - u ⟨N - 2, by omega⟩ := by
      ext u; simp [firingStepMap_apply, hN, hr0, unpackClusterA_def]
    rw [hf]
    have hfd := ((hasFDerivAt_const R uFP).add
      ((hproj ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩).const_mul ν)).sub
      (hproj ⟨N - 2, by omega⟩)
    convert hfd using 1; ext v
    simp only [sum_apply, smul_apply, sub_apply, add_apply, zero_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, equidistJacobianM_apply, hr0, h0_lt, ↓reduceIte,
      equidistMatU_apply]
    have hsum : ∑ k : Fin N,
        (if k.1 = N - 2 then (-1 : ℝ) else if k.1 = N - 1 then ν else 0) * v k =
        ∑ k : Fin N,
          ((if k = ⟨N - 2, by omega⟩ then (-1 : ℝ) * v k else 0) +
           (if k = ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ then ν * v k else 0)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | ring
    rw [hsum, Finset.sum_add_distrib]; simp; ring
  · by_cases hrl : r.1 < N - 1
    · have hf : (fun u : Fin N → ℝ ↦ firingStepMap hN_pos c R β ν 0 u r) =
          fun u ↦ u ⟨r.1 - 1, by omega⟩ - u ⟨N - 2, by omega⟩ := by
        ext u; simp [firingStepMap_apply, hN, hr0, hrl]
      rw [hf]
      have hfd := (hproj ⟨r.1 - 1, by omega⟩).sub (hproj ⟨N - 2, by omega⟩)
      convert hfd using 1; ext v
      simp only [sum_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        equidistJacobianM_apply, hrl, ↓reduceIte, equidistMatU_apply, hr0]
      have hsum : ∑ k : Fin N,
          (if k.1 = r.1 - 1 then (1 : ℝ) else if k.1 = N - 2 then -1 else 0) * v k =
          ∑ k : Fin N,
            ((if k = ⟨r.1 - 1, by omega⟩ then v k else 0) +
             (if k = ⟨N - 2, by omega⟩ then -v k else 0)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.ext_iff]
        split_ifs <;> first | omega | ring
      rw [hsum, Finset.sum_add_distrib]; simp; ring
    · have hf : (fun u : Fin N → ℝ ↦ firingStepMap hN_pos c R β ν 0 u r) =
          fun u ↦ fwdAffineEval β
            (clusterPrefixMean hN_pos c u +
              (c.sizes ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ : ℝ) / (N : ℝ) *
                (R + ν * unpackClusterA hN_pos u))
            (u ⟨N - 2, by omega⟩) (unpackClusterA hN_pos u) := by
        ext u; simp [firingStepMap_apply, hN, hr0, hrl]
      rw [hf]
      have hA_fd : HasFDerivAt (unpackClusterA hN_pos)
          (ContinuousLinearMap.proj (R := ℝ) ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩) uFP := by
        rw [show unpackClusterA hN_pos = fun u : Fin N → ℝ ↦
            u ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ from funext (unpackClusterA_def hN_pos)]
        exact hproj ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩
      have hfd := hasFDerivAt_fwdAffineEval β hβ hmFwd_fd (hproj ⟨N - 2, by omega⟩) hA_fd
      convert hfd using 1; ext v
      simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        equidistJacobianM_apply, hrl, ↓reduceIte, hA_val, hΔ_val]
      have hsplit : ∑ k : Fin N,
          (if k.1 < N - 2 then (1 - Real.exp (-β * xLast)) / (β * (N : ℝ))
           else if k.1 = N - 2 then
             ((((N : ℝ) + 1) * (R + ν * A_FP)) / (2 * (N : ℝ)) + 1 / β - β * A_FP) *
               Real.exp (-β * xLast) - 1 / β + (1 - Real.exp (-β * xLast)) / (β * (N : ℝ))
           else Real.exp (-β * xLast) + ν * (1 - Real.exp (-β * xLast)) / (β * (N : ℝ))) * v k =
          ∑ k : Fin N,
            ((if k.1 < N - 1 then (1 - Real.exp (-β * xLast)) / (β * (N : ℝ)) * v k else 0) +
             (if k = ⟨N - 2, by omega⟩ then
               (((((N : ℝ) + 1) * (R + ν * A_FP)) / (2 * (N : ℝ)) + 1 / β - β * A_FP) *
                 Real.exp (-β * xLast) - 1 / β) * v k else 0) +
             (if k = ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ then
               (Real.exp (-β * xLast) + ν * (1 - Real.exp (-β * xLast)) / (β * (N : ℝ))) * v k
               else 0)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkN : k.1 < N := k.isLt
        simp only [Fin.ext_iff]
        split_ifs <;> first | omega | ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hfactor : (∑ k : Fin N,
          if k.1 < N - 1 then (1 - Real.exp (-β * xLast)) / (β * (N : ℝ)) * v k else 0) =
          (1 - Real.exp (-β * xLast)) / β *
            ((1 / (N : ℝ)) * ∑ k : Fin N,
              (if k.1 < N - 1 then ContinuousLinearMap.proj (R := ℝ) k else 0) v) := by
        rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k.1 < N - 1
        · simp only [hk, ↓reduceIte, ContinuousLinearMap.proj_apply]; ring
        · simp [hk]
      rw [hfactor, hmFwd_val]; dsimp [A_FP, xLast]; ring

/-- Entrywise Jacobian bridge: the Fréchet derivative of `firingStepMap` at `equidistStateFP`
(`τ = 0`) matches `equidistJacobianM N hN R β ν`. -/
theorem fderiv_firingStepMap_equidist {N : ℕ} (hN : 2 ≤ N) (hN_pos : 0 < N)
    {c : ClusterDist N N} (hc : ∀ k, c.sizes k = 1) (R β ν : ℝ) (hβ : β ≠ 0) (r c' : Fin N) :
    (fderiv ℝ (firingStepMap hN_pos c R β ν 0)
      (equidistStateFP N hN_pos R β ν) (Pi.single c' 1)) r =
      equidistJacobianM N hN R β ν r c' := by
  rw [(hasFDerivAt_firingStepMap_equidist hN hN_pos hc R β ν hβ).fderiv, matToCLM_apply,
    Matrix.mulVec_single_one, Matrix.col_apply]

/-- Exact Fréchet derivative of the `m`-th iterate `(firingStepMap ... 0)^[m]` at
`equidistStateFP` equals `matToCLM (equidistJacobianM N hN R β ν ^ m)`. -/
theorem hasFDerivAt_iter_firingStepMap_equidist {N : ℕ} (hN : 2 ≤ N) (hN_pos : 0 < N)
    {c : ClusterDist N N} (hc : ∀ k, c.sizes k = 1) {R β ν : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) (m : ℕ) :
    HasFDerivAt ((firingStepMap hN_pos c R β ν 0)^[m])
      (matToCLM (equidistJacobianM N hN R β ν ^ m))
      (equidistStateFP N hN_pos R β ν) := by
  have hfix := firingStepMap_equidist_fixed hN hN_pos hc hR hβ hν hνβ
  have hstep := hasFDerivAt_firingStepMap_equidist hN hN_pos hc R β ν hβ.ne'
  induction m with
  | zero =>
    rw [pow_zero, matToCLM_one]; exact hasFDerivAt_id _
  | succ m ih =>
    rw [Function.iterate_succ', pow_succ', matToCLM_mul]
    have hfix_m : (firingStepMap hN_pos c R β ν 0)^[m] (equidistStateFP N hN_pos R β ν) =
        equidistStateFP N hN_pos R β ν := Function.IsFixedPt.iterate hfix m
    exact (hfix_m.symm ▸ hstep).comp _ ih

/-- Entrywise Jacobian bridge for the full-period `N`-fold iterate of `firingStepMap` at
`equidistStateFP` (`τ = 0`): matches `(equidistJacobianM N hN R β ν ^ N) r c'`. -/
theorem fderiv_iter_firingStepMap_equidist {N : ℕ} (hN : 2 ≤ N) (hN_pos : 0 < N)
    {c : ClusterDist N N} (hc : ∀ k, c.sizes k = 1) {R β ν : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) (r c' : Fin N) :
    (fderiv ℝ ((firingStepMap hN_pos c R β ν 0)^[N])
      (equidistStateFP N hN_pos R β ν) (Pi.single c' 1)) r =
      (equidistJacobianM N hN R β ν ^ N) r c' := by
  rw [(hasFDerivAt_iter_firingStepMap_equidist hN hN_pos hc hR hβ hν hνβ N).fderiv,
    matToCLM_apply, Matrix.mulVec_single_one, Matrix.col_apply]

/-- Matrix-vector form of the full-period derivative at `equidistStateFP` (`τ = 0`) for
`returnPhi ... 0`. -/
theorem fderiv_returnPhi_equidist_mulVec {N : ℕ} (hN : 2 ≤ N) (hN_pos : 0 < N)
    {c : ClusterDist N N} (hc : ∀ k, c.sizes k = 1) {R β ν : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) (v : Fin N → ℝ) :
    fderiv ℝ (returnPhi hN_pos c R β ν 0) (equidistStateFP N hN_pos R β ν) v =
      (equidistJacobianM N hN R β ν ^ N).mulVec v := by
  have heq : returnPhi hN_pos c R β ν 0 = (firingStepMap hN_pos c R β ν 0)^[N] :=
    funext fun u ↦ returnPhi_uniform_eq_iterate hN_pos hc R β ν 0 u
  rw [heq, (hasFDerivAt_iter_firingStepMap_equidist hN hN_pos hc hR hβ hν hνβ N).fderiv,
    matToCLM_apply]

end Papers.arxiv_2405_07752
