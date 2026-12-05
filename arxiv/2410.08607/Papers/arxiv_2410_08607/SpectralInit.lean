module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Xiang, Haifeng Wang, Jiayi Lv, Yujie
   Wang, Yuxue Wang, Yuxuan Ma, Jinchi Chen, "Riemannian Gradient Descent Method to Joint Blind
   Super-Resolution and Demixing in ISAC", arXiv:2410.08607 (v1),
   https://arxiv.org/abs/2410.08607. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_08607.Assumptions
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Explicit Spectral Initialization and Spectral-to-Frobenius Retraction Bounds

This module defines the explicit spectral initialization
$\bm{Z}_{k,0} = \mathcal{P}_r(\mathcal{G}\mathcal{A}_k^*(\bm{D}\bm{y}))$ of
`arXiv:2410.08607v1` and establishes the spectral-to-Frobenius Eckart–Young error bounds:

1. **Explicit Spectral Initialization (`ExplicitSpectralInit`)**:
   - `spectralInitPre`: $\mathcal{G}\mathcal{A}_k^*\mathcal{A}\mathcal{G}^*(\bm{Z}_\natural)$.
   - `spectralInit`, `rank_spectralInit_le`: truncated-SVD retraction $\mathcal{P}_r$ applied to
     `spectralInitPre`, with rank at most $r$.
   - `spectralInitFromObs`, `spectralInitFromObs_jointMeasOp`: signal-only formula
     $\mathcal{P}_r(\mathcal{G}\mathcal{A}_k^*(\bm{D}\bm{y}))$ proved equal to `spectralInit`
     on noiseless observations $\bm{y} = \mathcal{A}(\bm{X}_\natural)$ when
     $\bm{Z}_{k,\natural} = \mathcal{H}(\bm{X}_{k,\natural})$.
2. **Spectral-to-Frobenius Eckart–Young Error Bounds (`SpectralEckartYoung`)**:
   - `l2_opNorm_sub_rgdRetract_le`: spectral optimality $\|\bm{M} - \mathcal{P}_r(\bm{M})\|_2 \le
     \|\bm{M} - \bm{B}\|_2$ for any $\mathrm{rank}(\bm{B}) \le r$.
   - `frobenius_norm_le_sqrt_rank_mul_l2_opNorm`: $\|\bm{E}\|_{\mathsf{F}} \le
     \sqrt{k}\,\|\bm{E}\|_2$ for $\mathrm{rank}(\bm{E}) \le k$.
   - `frobenius_norm_rgdRetract_sub_le_of_l2_opNorm`: $\|\mathcal{P}_r(\bm{M}) -
     \bm{Z}_\natural\|_{\mathsf{F}} \le 2\sqrt{2r}\,\|\bm{M} - \bm{Z}_\natural\|_2$ whenever
     $\mathrm{rank}(\bm{Z}_\natural) \le r$.
-/

public section

namespace Papers.arxiv_2410_08607

open Complex Matrix
open scoped BigOperators Matrix

/-! ### 1. Explicit Spectral Initialization Definitions -/

section ExplicitSpectralInit

/-- Pre-retraction spectral initialization matrix
$\mathcal{G}\mathcal{A}_k^*\mathcal{A}\mathcal{G}^*(\bm{Z}_\natural) \in
\mathbb{C}^{(n_1 \times s) \times n_2}$. -/
noncomputable def spectralInitPre {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) :
    Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  normHankelLift hn (measAdjoint (B k) (jointMeasOp B (fun l ↦ normHankelAdjoint n (Z_nat l))))

theorem spectralInitPre_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) :
    spectralInitPre hn B Z_nat k =
      normHankelLift hn
        (measAdjoint (B k) (jointMeasOp B (fun l ↦ normHankelAdjoint n (Z_nat l)))) := by
  rw [spectralInitPre]

/-- Explicit spectral initialization $\bm{Z}_{k,0} = \mathcal{P}_r(\mathcal{G}\mathcal{A}_k^*
\mathcal{A}\mathcal{G}^*(\bm{Z}_\natural))$ obtained by rank-$r$ SVD retraction. -/
noncomputable def spectralInit {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (r : ℕ) (k : Fin K) :
    Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  rgdRetract r (spectralInitPre hn B Z_nat k)

theorem spectralInit_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (r : ℕ) (k : Fin K) :
    spectralInit hn B Z_nat r k = rgdRetract r (spectralInitPre hn B Z_nat k) := by
  rw [spectralInit]

/-- Every component of `spectralInit` has matrix rank at most $r$. -/
theorem rank_spectralInit_le {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (r : ℕ) (k : Fin K) :
    (spectralInit hn B Z_nat r k).rank ≤ r :=
  rank_rgdRetract_le r (spectralInitPre hn B Z_nat k)

/-- Signal-only spectral initialization $\mathcal{P}_r(\mathcal{G}\mathcal{A}_k^*(\bm{D}\bm{y}))$
computed solely from the observed signal $\bm{y} \in \mathbb{C}^n$. -/
noncomputable def spectralInitFromObs {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (r : ℕ) (y : Fin n → ℂ) (k : Fin K) :
    Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  rgdRetract r (normHankelLift hn (measAdjoint (B k) (weightDiagMatrix n₁ n₂ n *ᵥ y)))

theorem spectralInitFromObs_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (r : ℕ) (y : Fin n → ℂ) (k : Fin K) :
    spectralInitFromObs hn B r y k =
      rgdRetract r
        (normHankelLift hn (measAdjoint (B k) (weightDiagMatrix n₁ n₂ n *ᵥ y))) := by
  rw [spectralInitFromObs]

/-- On noiseless observations $\bm{y} = \mathcal{A}(\bm{X}_\natural)$, the signal-only spectral
initialization `spectralInitFromObs` agrees identically with `spectralInit` on
$\bm{Z}_{k,\natural} = \mathcal{H}(\bm{X}_{k,\natural})$. -/
theorem spectralInitFromObs_jointMeasOp {K n s n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (r : ℕ)
    (X_nat : Fin K → Matrix (Fin s) (Fin n) ℂ) :
    spectralInitFromObs hn B r (jointMeasOp B X_nat) =
      spectralInit hn B (fun k ↦ vecHankelLift hn (X_nat k)) r := by
  ext k jp j₂
  have hadj : (fun l ↦ normHankelAdjoint n (vecHankelLift hn (X_nat l))) =
      fun l ↦ weightScaleOp n₁ n₂ (X_nat l) := by
    ext l p i
    rw [← normHankelLift_weightScaleOp hn₁ hn₂ hn (X_nat l),
      normHankelAdjoint_normHankelLift hn₁ hn₂ hn]
  rw [spectralInitFromObs_def, spectralInit_def, spectralInitPre_def, hadj,
    jointMeasOp_weightScaleOp]

end ExplicitSpectralInit

/-! ### 2. Spectral-to-Frobenius Eckart–Young Error Bounds -/

section SpectralEckartYoung

open scoped Matrix.Norms.L2Operator in
/-- Spectral Eckart–Young optimality of the rank-$r$ SVD retraction `rgdRetract r`: for any
$\bm{B}$ with $\mathrm{rank}(\bm{B}) \le r$,
$\|\bm{M} - \mathcal{P}_r(\bm{M})\|_2 \le \|\bm{M} - \bm{B}\|_2$. -/
theorem l2_opNorm_sub_rgdRetract_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {r : ℕ} (M B : Matrix m n ℂ) (hB : B.rank ≤ r) :
    ‖M - rgdRetract r M‖ ≤ ‖M - B‖ := by
  rw [l2_opNorm_sub_rgdRetract]
  let L := Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) M
  change L.singularValues r ≤ ‖M - B‖
  by_cases hdim : Module.finrank ℂ (EuclideanSpace ℂ n) ≤ r
  · rw [L.singularValues_of_finrank_le hdim]
    exact norm_nonneg _
  · have hlt : r < Module.finrank ℂ (EuclideanSpace ℂ n) := not_le.mp hdim
    let S₁ : Submodule ℂ (EuclideanSpace ℂ n) :=
      L.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ r}
    let S₂ : Submodule ℂ (EuclideanSpace ℂ n) :=
      LinearMap.ker (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) B)
    have hS₁ : Module.finrank ℂ S₁ = r + 1 := by
      rw [L.rightSingularBasis.finrank_spanIndices_set, ← Finset.coe_filter_univ,
        Set.ncard_coe_finset]
      have hinj : Finset.univ.filter
          (fun i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ↦ (i : ℕ) ≤ r) =
          (Finset.range (r + 1)).attach.map
            ⟨fun k ↦ ⟨k.1, (Finset.mem_range.mp k.2).trans_le hlt⟩, fun a b hab ↦ by
              ext; exact congrArg Fin.val hab⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi
          exact ⟨i.1, Nat.lt_succ_of_le hi, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact Nat.lt_succ_iff.mp hk
      rw [hinj, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hrange : Module.finrank ℂ (LinearMap.range
        (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) B)) ≤ r := by
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact hB
    have hker : Module.finrank ℂ (EuclideanSpace ℂ n) - r ≤ Module.finrank ℂ S₂ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker
        (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) B)
      change Module.finrank ℂ (LinearMap.range
          (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) B)) +
          Module.finrank ℂ S₂ = Module.finrank ℂ (EuclideanSpace ℂ n) at hrn
      omega
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    have hsup_le : Module.finrank ℂ ↥(S₁ ⊔ S₂) ≤ Module.finrank ℂ (EuclideanSpace ℂ n) :=
      Submodule.finrank_le (S₁ ⊔ S₂)
    have hinf_pos : 0 < Module.finrank ℂ ↥(S₁ ⊓ S₂) := by omega
    have hinf_ne : S₁ ⊓ S₂ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hinf_pos
      exact lt_irrefl 0 hinf_pos
    obtain ⟨x, hx, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hlower : L.singularValues r * ‖x‖ ≤ ‖L x‖ :=
      L.singularValues_mul_norm_le_norm_apply hx.1
    have hxB : Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) B x = 0 := hx.2
    have hLx : L x = Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) (M - B) x := by
      simp [L, map_sub, hxB]
    have hupper : ‖L x‖ ≤ ‖M - B‖ * ‖x‖ := by
      rw [hLx, Matrix.l2_opNorm_def]
      exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (M - B)).le_opNorm x
    exact le_of_mul_le_mul_right (hlower.trans hupper) hxnorm

/-- Frobenius-to-spectral bound via rank: for any matrix $\bm{E}$ with
$\mathrm{rank}(\bm{E}) \le k$, $\|\bm{E}\|_{\mathsf{F}} \le \sqrt{k}\,\|\bm{E}\|_2$. -/
theorem frobenius_norm_le_sqrt_rank_mul_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (E : Matrix m n ℂ) {k : ℕ} (hk : E.rank ≤ k) :
    (open scoped Matrix.Norms.Frobenius in ‖E‖) ≤
      Real.sqrt k * (open scoped Matrix.Norms.L2Operator in ‖E‖) := by
  let σ := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) E).singularValues
  have hFsq : (open scoped Matrix.Norms.Frobenius in ‖E‖) ^ 2 =
      ∑ j : Fin (min (Fintype.card n) (Fintype.card m)), (σ j) ^ 2 := by
    have h := frobenius_norm_sub_rgdRetract_sq 0 E
    rw [rgdRetract_zero, sub_zero] at h
    rw [h]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp
  have h0norm : σ 0 = (open scoped Matrix.Norms.L2Operator in ‖E‖) := by
    have h := l2_opNorm_sub_rgdRetract 0 E
    rw [rgdRetract_zero, sub_zero] at h
    exact h.symm
  have hterm : ∀ j : Fin (min (Fintype.card n) (Fintype.card m)),
      (σ j) ^ 2 ≤ if (j : ℕ) < E.rank then
        (open scoped Matrix.Norms.L2Operator in ‖E‖) ^ 2 else 0 := by
    intro j
    by_cases hj : (j : ℕ) < E.rank
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, ← h0norm]
      have hle : σ j ≤ σ 0 :=
        (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) E).singularValues_antitone (Nat.zero_le _)
      exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _) hle 2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      have hzero : σ j = 0 := by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← Matrix.rank_eq_finrank_range_toEuclideanLin]
        exact not_lt.mp hj
      rw [hzero, zero_pow two_ne_zero]
  have hsum : (open scoped Matrix.Norms.Frobenius in ‖E‖) ^ 2 ≤
      (k : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖E‖) ^ 2 := by
    calc (open scoped Matrix.Norms.Frobenius in ‖E‖) ^ 2
        = ∑ j : Fin (min (Fintype.card n) (Fintype.card m)), (σ j) ^ 2 := hFsq
      _ ≤ ∑ j : Fin (min (Fintype.card n) (Fintype.card m)),
            (if (j : ℕ) < E.rank then
              (open scoped Matrix.Norms.L2Operator in ‖E‖) ^ 2 else 0) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((Finset.univ.filter (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
            (j : ℕ) < E.rank)).card : ℝ) *
            (open scoped Matrix.Norms.L2Operator in ‖E‖) ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖E‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [Fin.card_filter_val_lt]
          exact_mod_cast (min_le_right _ E.rank).trans hk
  refine (sq_le_sq₀ (open scoped Matrix.Norms.Frobenius in norm_nonneg E)
    (mul_nonneg (Real.sqrt_nonneg _) (open scoped Matrix.Norms.L2Operator in norm_nonneg E))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  exact hsum

private lemma matrix_rank_sub_le {m n : Type*} [Finite m] [Fintype n]
    (A B : Matrix m n ℂ) :
    (A - B).rank ≤ A.rank + B.rank := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin,
    Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hle : LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) (A - B)) ≤
      LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) A) ⊔
        LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) B) := by
    rintro _ ⟨x, rfl⟩
    rw [map_sub, LinearMap.sub_apply]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) A))
    (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n) B))
  exact (Submodule.finrank_mono hle).trans (by omega)

/-- Spectral-to-Frobenius error bound for the rank-$r$ SVD retraction: whenever
$\mathrm{rank}(\bm{Z}_\natural) \le r$,
$\|\mathcal{P}_r(\bm{M}) - \bm{Z}_\natural\|_{\mathsf{F}} \le
2\sqrt{2r}\,\|\bm{M} - \bm{Z}_\natural\|_2$. -/
theorem frobenius_norm_rgdRetract_sub_le_of_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {r : ℕ} (M Z_nat : Matrix m n ℂ) (hZ : Z_nat.rank ≤ r) :
    (open scoped Matrix.Norms.Frobenius in ‖rgdRetract r M - Z_nat‖) ≤
      2 * Real.sqrt (2 * r) * (open scoped Matrix.Norms.L2Operator in ‖M - Z_nat‖) := by
  have hrank : (rgdRetract r M - Z_nat).rank ≤ 2 * r := by
    have h1 := matrix_rank_sub_le (rgdRetract r M) Z_nat
    have h2 := rank_rgdRetract_le r M
    omega
  have hfrob := frobenius_norm_le_sqrt_rank_mul_l2_opNorm (rgdRetract r M - Z_nat) hrank
  have hop : (open scoped Matrix.Norms.L2Operator in ‖rgdRetract r M - Z_nat‖) ≤
      2 * (open scoped Matrix.Norms.L2Operator in ‖M - Z_nat‖) := by
    open scoped Matrix.Norms.L2Operator in
    have htri := norm_sub_le_norm_sub_add_norm_sub (rgdRetract r M) M Z_nat
    have hEY := l2_opNorm_sub_rgdRetract_le M Z_nat hZ
    rw [norm_sub_rev (rgdRetract r M) M] at htri
    linarith
  have hsqrt : Real.sqrt ((2 * r : ℕ) : ℝ) = Real.sqrt (2 * (r : ℝ)) := by
    push_cast; rfl
  rw [hsqrt] at hfrob
  calc (open scoped Matrix.Norms.Frobenius in ‖rgdRetract r M - Z_nat‖)
      ≤ Real.sqrt (2 * (r : ℝ)) *
          (open scoped Matrix.Norms.L2Operator in ‖rgdRetract r M - Z_nat‖) := hfrob
    _ ≤ Real.sqrt (2 * (r : ℝ)) *
          (2 * (open scoped Matrix.Norms.L2Operator in ‖M - Z_nat‖)) :=
        mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (2 * r) * (open scoped Matrix.Norms.L2Operator in ‖M - Z_nat‖) := by ring

end SpectralEckartYoung


end Papers.arxiv_2410_08607
