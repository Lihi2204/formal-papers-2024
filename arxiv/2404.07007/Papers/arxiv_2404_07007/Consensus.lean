module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cicolani and Cristina Pignotti,
   "Opinion dynamics of two populations with time-delayed coupling", arXiv:2404.07007 (v1),
   https://arxiv.org/abs/2404.07007v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07007.Contraction

/-!
# Asymptotic Consensus (`arXiv:2404.07007`, Section 3)

Formalizes Section 3 of Chiara Cicolani and Cristina Pignotti, *Opinion dynamics of two populations
with time-delayed coupling* (`arXiv:2404.07007v1`), establishing monotonicity and convergence to
zero of the directional step diameter `D_n = M_n - m_n`, asymptotic consensus of global classical
solutions, and convergence of all individual agent trajectories to a common consensus vector in
`ℝ^d`.

## Main declarations

- `Papers.arxiv_2404_07007.projDiam`: directional step diameter `D_n = M_n - m_n` along a
  vector `v ∈ ℝ^d`.
- `Papers.arxiv_2404_07007.minProj_mono`,
  `Papers.arxiv_2404_07007.maxProj_anti`,
  `Papers.arxiv_2404_07007.antitone_projDiam`: monotonicity of `m_n`, antitonicity of `M_n`,
  and antitonicity of `D_n`.
- `Papers.arxiv_2404_07007.tendsto_projDiam_zero`: convergence `D_n → 0` as `n → ∞` along
  every direction `v ∈ ℝ^d`.
- `Papers.arxiv_2404_07007.convergesToConsensus_of_isGlobalSolution`: asymptotic consensus
  (`\label{main}`), proving `d(t) → 0` as `t → +∞` for every global classical solution with
  positive leader and follower counts in both populations.
- `Papers.arxiv_2404_07007.exists_consensus_limit`: convergence of all first- and
  second-population trajectories `x_i(t)` and `y_j(t)` to a common asymptotic consensus state
  `cLim ∈ ℝ^d`.

## Source correspondence

- Definition 3.1 (`\label{mn}`, `\label{Mn}`) and Theorem 3.2 (`\label{main}`) in
  `opinion_10_April_2024.tex:739–790`.
-/

@[expose] public section

open Set Filter Metric Real
open scoped Topology InnerProductSpace BigOperators

namespace Papers.arxiv_2404_07007

section DirectionalDiameter

variable {d N M k h : ℕ}

/-- Directional diameter `D_n = M_n - m_n` of the coupled opinion system along `v ∈ ℝ^d` at step
`n` (`\label{mn}`, `\label{Mn}`). -/
noncomputable def projDiam (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) : ℝ :=
  maxProj k h τ x y v n - minProj k h τ x y v n

lemma projDiam_def (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    projDiam k h τ x y v n = maxProj k h τ x y v n - minProj k h τ x y v n := rfl

/-- Nonnegativity `0 ≤ D_n` of the directional diameter at every step `n`. -/
lemma projDiam_nonneg (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (n : ℕ) :
    0 ≤ projDiam k h τ x y v n := by
  rw [projDiam_def]
  exact sub_nonneg.mpr (minProj_le_maxProj hN hτ hsol v n)

private lemma stepProjSet_subset_Icc_of_le (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) {m n : ℕ} (hmn : m ≤ n) :
    stepProjSet k h τ x y v n ⊆ Icc (minProj k h τ x y v m) (maxProj k h τ x y v m) := by
  have hmn_cast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hx := inner_x_mem_Icc_stepProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v m
  have hy := inner_y_mem_Icc_stepProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v m
  intro r hr
  rw [stepProjSet_def] at hr
  rcases hr with (((hxl | hxf) | hyl) | hyf)
  · rcases mem_iUnion.mp hxl with ⟨i, t, ht, rfl⟩
    rw [stepInterval_def] at ht
    exact hx.1 i.1 i.2 t (by nlinarith [ht.1])
  · rcases mem_iUnion.mp hxf with ⟨i, hr⟩
    rw [mem_singleton_iff] at hr
    rw [hr]
    exact hx.2 i.1 i.2 (6 * (n : ℝ) * τ) (by nlinarith)
  · rcases mem_iUnion.mp hyl with ⟨j, t, ht, rfl⟩
    rw [stepInterval_def] at ht
    exact hy.1 j.1 j.2 t (by nlinarith [ht.1])
  · rcases mem_iUnion.mp hyf with ⟨j, hr⟩
    rw [mem_singleton_iff] at hr
    rw [hr]
    exact hy.2 j.1 j.2 (6 * (n : ℝ) * τ) (by nlinarith)

/-- Monotonicity of the step-`n` directional minimum `m_n` (`\label{mn}`): for `m ≤ n`,
`m_m ≤ m_n`. -/
theorem minProj_mono (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) :
    Monotone (minProj k h τ x y v) := by
  intro m n hmn
  have hsub := stepProjSet_subset_Icc_of_le hN hM hkN hhM hτ hψ hψS hφ hφS hsol v hmn
  rw [minProj_def k h τ x y v n]
  exact le_csInf (stepProjSet_nonempty (by omega) hτ.le x y v n) fun r hr ↦ (hsub hr).1

/-- Antitonicity of the step-`n` directional maximum `M_n` (`\label{Mn}`): for `m ≤ n`,
`M_n ≤ M_m`. -/
theorem maxProj_anti (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) :
    Antitone (maxProj k h τ x y v) := by
  intro m n hmn
  have hsub := stepProjSet_subset_Icc_of_le hN hM hkN hhM hτ hψ hψS hφ hφS hsol v hmn
  rw [maxProj_def k h τ x y v n]
  exact csSup_le (stepProjSet_nonempty (by omega) hτ.le x y v n) fun r hr ↦ (hsub hr).2

/-- Antitonicity of the directional diameter `D_n = M_n - m_n`: for `m ≤ n`, `D_n ≤ D_m`. -/
theorem antitone_projDiam (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) :
    Antitone (projDiam k h τ x y v) := by
  intro m n hmn
  rw [projDiam_def, projDiam_def]
  exact sub_le_sub (maxProj_anti hN hM hkN hhM hτ hψ hψS hφ hφS hsol v hmn)
    (minProj_mono hN hM hkN hhM hτ hψ hψS hφ hφS hsol v hmn)

end DirectionalDiameter

section ConsensusConvergence

variable {d N M k h : ℕ}

private lemma continuous_stepSigma (τ Λ D₀ : ℝ) :
    Continuous (fun u ↦ stepSigma τ Λ D₀ u) := by
  simp only [stepSigma_def]
  fun_prop

private lemma continuous_contractionFactor (K : ℕ) (τ Γ Λ : ℝ) :
    Continuous (fun σ ↦ contractionFactor K τ Γ Λ σ) := by
  simp only [contractionFactor_def]
  fun_prop

/-- Directional diameter convergence: for every global classical solution with positive leader and
follower counts in both populations and every direction `v ∈ ℝ^d`, the step diameter
`D_n = M_n - m_n` tends to `0` as `n → ∞`. -/
theorem tendsto_projDiam_zero (hk : 0 < k) (hkN : k < N) (hh : 0 < h) (hhM : h < M)
    {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) :
    Tendsto (projDiam k h τ x y v) atTop (𝓝 0) := by
  have hN : 2 ≤ N := by omega
  have hM : 2 ≤ M := by omega
  set D : ℕ → ℝ := projDiam k h τ x y v
  have hanti : Antitone D := antitone_projDiam hN hM hkN hhM hτ hψ hψS hφ hφS hsol v
  have hnn : ∀ n, 0 ≤ D n := projDiam_nonneg (by omega) hτ.le hsol v
  have hbdd : BddBelow (range D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hnn n
  set D_inf : ℝ := ⨅ n, D n
  have htend : Tendsto D atTop (𝓝 D_inf) := tendsto_atTop_ciInf hanti hbdd
  have hD_inf_nn : 0 ≤ D_inf := ge_of_tendsto' htend hnn
  rcases hD_inf_nn.eq_or_lt with h0 | hpos
  · exact h0 ▸ htend
  · exfalso
    set Γ := minWeight ψ ψStar φ φStar (initNormBound k h τ x y)
    set Λ := maxWeight ψ ψStar φ φStar
    set D₀ := D 0
    let F : ℝ → ℝ := fun u ↦
      (1 - contractionFactor (max N M) τ Γ Λ (stepSigma τ Λ D₀ u)) * u
    have hF_cont : Continuous F :=
      (continuous_const.sub ((continuous_contractionFactor (max N M) τ Γ Λ).comp
        (continuous_stepSigma τ Λ D₀))).mul continuous_id
    have htend1 : Tendsto (fun n ↦ D (n + 1)) atTop (𝓝 D_inf) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    have htend2 : Tendsto (fun n ↦ D (n + 2)) atTop (𝓝 D_inf) :=
      (tendsto_add_atTop_iff_nat 2).mpr htend
    have hstep : ∀ n : ℕ, D (n + 2) ≤ F (D (n + 1)) := fun n ↦
      (step_contraction_uniform hk hkN hh hhM hτ hψ hψS hφ hφS hsol v (Nat.le_add_left 1 n)).2.2
    have hD_inf_le : D_inf ≤ F D_inf :=
      le_of_tendsto_of_tendsto' htend2 ((hF_cont.tendsto D_inf).comp htend1) hstep
    have hR_nn : 0 ≤ initNormBound k h τ x y := initNormBound_nonneg hsol
    have hΓ_pos : 0 < Γ := minWeight_pos hψ hψS hφ hφS hR_nn
    have hΓΛ : Γ ≤ Λ := minWeight_le_maxWeight hψ hR_nn
    have hΛ_pos : 0 < Λ := maxWeight_pos hψ
    have hD₀_nn : 0 ≤ D₀ := hnn 0
    have hσ_pos : 0 < stepSigma τ Λ D₀ D_inf := by
      rw [stepSigma_def]
      exact lt_min hτ (by positivity)
    have hcf_pos : 0 < contractionFactor (max N M) τ Γ Λ (stepSigma τ Λ D₀ D_inf) :=
      (contractionFactor_mem_Ioo (by omega) hτ hΓ_pos hΓΛ hσ_pos).1
    have hprod_pos : 0 < contractionFactor (max N M) τ Γ Λ (stepSigma τ Λ D₀ D_inf) * D_inf :=
      mul_pos hcf_pos hpos
    dsimp only [F] at hD_inf_le
    linarith

private lemma norm_sub_sum_smul_single_le (z : EuclideanVec d) (c : Fin d → ℝ) :
    ‖z - ∑ μ : Fin d, c μ • EuclideanSpace.single μ (1 : ℝ)‖ ≤
      ∑ μ : Fin d, |⟪z, EuclideanSpace.single μ (1 : ℝ)⟫_ℝ - c μ| := by
  have heq : z - ∑ μ : Fin d, c μ • EuclideanSpace.single μ (1 : ℝ) =
      ∑ μ : Fin d, (⟪z, EuclideanSpace.single μ (1 : ℝ)⟫_ℝ - c μ) •
        EuclideanSpace.single μ (1 : ℝ) := by
    ext ν
    simp [EuclideanSpace.inner_single_right, Pi.single_apply]
  rw [heq]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hnorm : ‖EuclideanSpace.single μ (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 μ
  rw [norm_smul, Real.norm_eq_abs, hnorm, mul_one]

private lemma norm_le_sum_abs_inner_single (z : EuclideanVec d) :
    ‖z‖ ≤ ∑ μ : Fin d, |⟪z, EuclideanSpace.single μ (1 : ℝ)⟫_ℝ| := by
  simpa using norm_sub_sum_smul_single_le z 0

private lemma inner_mem_Icc_stepProj_of_ge (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (n : ℕ) {t : ℝ} (ht : 6 * (n : ℝ) * τ ≤ t) :
    (∀ i : Fin N, ⟪x t i, v⟫_ℝ ∈ Icc (minProj k h τ x y v n) (maxProj k h τ x y v n)) ∧
    (∀ j : Fin M, ⟪y t j, v⟫_ℝ ∈ Icc (minProj k h τ x y v n) (maxProj k h τ x y v n)) := by
  have hx := inner_x_mem_Icc_stepProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v n
  have hy := inner_y_mem_Icc_stepProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v n
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hi : (i : ℕ) < k
    · exact hx.1 i hi t (by linarith)
    · exact hx.2 i (not_lt.mp hi) t ht
  · by_cases hj : (j : ℕ) < h
    · exact hy.1 j hj t (by linarith)
    · exact hy.2 j (not_lt.mp hj) t ht

private lemma abs_sub_le_of_mem_Icc {a b m M_val : ℝ}
    (ha : a ∈ Icc m M_val) (hb : b ∈ Icc m M_val) :
    |a - b| ≤ M_val - m :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private lemma tendsto_zero_of_step_bound (τ : ℝ) {g : ℝ → ℝ} {B : ℕ → ℝ}
    (hg_nn : ∀ t, 0 ≤ g t)
    (hbound : ∀ (n : ℕ) {t : ℝ}, 6 * (n : ℝ) * τ ≤ t → g t ≤ B n)
    (hB : Tendsto B atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hB ⊢
  intro ε hε
  obtain ⟨n, hn⟩ := hB ε hε
  refine ⟨6 * (n : ℝ) * τ, fun t ht ↦ ?_⟩
  have hBn : |B n| < ε := by simpa [Real.dist_eq] using hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn t)]
  exact (hbound n ht).trans_lt ((le_abs_self (B n)).trans_lt hBn)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ μ ∈ s, Tendsto (f μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ μ ∈ s, f μ n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun μ hμ ↦ hf μ (Finset.mem_insert_of_mem hμ)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_sum_projDiam_single_zero
    (hk : 0 < k) (hkN : k < N) (hh : 0 < h) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) :
    Tendsto
      (fun n ↦ ∑ μ : Fin d, projDiam k h τ x y (EuclideanSpace.single μ (1 : ℝ)) n)
      atTop (𝓝 0) :=
  tendsto_finset_sum_zero Finset.univ fun μ _ ↦
    tendsto_projDiam_zero hk hkN hh hhM hτ hψ hψS hφ hφS hsol
      (EuclideanSpace.single μ (1 : ℝ))

/-- Asymptotic consensus of the two-population time-delayed Hegselmann-Krause system
(`\label{main}`): every global classical solution with positive leader and follower counts in both
populations (`0 < k < N`, `0 < h < M`) and positive delay `τ > 0` converges to consensus
(`globalDiam x y t → 0` as `t → +∞`). -/
theorem convergesToConsensus_of_isGlobalSolution
    (hk : 0 < k) (hkN : k < N) (hh : 0 < h) (hhM : h < M)
    {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) :
    ConvergesToConsensus x y := by
  have hN : 2 ≤ N := by omega
  have hM : 2 ≤ M := by omega
  let e : Fin d → EuclideanVec d := fun μ ↦ EuclideanSpace.single μ (1 : ℝ)
  let B : ℕ → ℝ := fun n ↦ ∑ μ : Fin d, projDiam k h τ x y (e μ) n
  rw [convergesToConsensus_iff]
  refine tendsto_zero_of_step_bound τ (globalDiam_nonneg x y) (fun n {t} ht ↦ ?_)
    (tendsto_sum_projDiam_single_zero hk hkN hh hhM hτ hψ hψS hφ hφS hsol)
  have hB_nn : 0 ≤ B n :=
    Finset.sum_nonneg fun μ _ ↦ projDiam_nonneg (by omega) hτ.le hsol (e μ) n
  have hmem := fun μ : Fin d ↦
    inner_mem_Icc_stepProj_of_ge hN hM hkN hhM hτ hψ hψS hφ hφS hsol (e μ) n ht
  rw [globalDiam_le_iff hB_nn]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · refine (norm_le_sum_abs_inner_single (x t i - x t j)).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    rw [inner_sub_left, projDiam_def]
    exact abs_sub_le_of_mem_Icc ((hmem μ).1 i) ((hmem μ).1 j)
  · refine (norm_le_sum_abs_inner_single (y t i - y t j)).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    rw [inner_sub_left, projDiam_def]
    exact abs_sub_le_of_mem_Icc ((hmem μ).2 i) ((hmem μ).2 j)
  · refine (norm_le_sum_abs_inner_single (x t i - y t j)).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    rw [inner_sub_left, projDiam_def]
    exact abs_sub_le_of_mem_Icc ((hmem μ).1 i) ((hmem μ).2 j)

/-- Convergence of all agent trajectories to a common asymptotic consensus vector: for every global
classical solution with positive leader and follower counts in both populations (`0 < k < N`,
`0 < h < M`) and positive delay `τ > 0`, there exists `cLim ∈ ℝ^d` such that `x_i(t) → cLim` and
`y_j(t) → cLim` as `t → +∞` for all `i` and `j`. -/
theorem exists_consensus_limit
    (hk : 0 < k) (hkN : k < N) (hh : 0 < h) (hhM : h < M)
    {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) :
    ∃ cLim : EuclideanVec d,
      (∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 cLim)) ∧
      (∀ j : Fin M, Tendsto (fun t ↦ y t j) atTop (𝓝 cLim)) := by
  have hN : 2 ≤ N := by omega
  have hM : 2 ≤ M := by omega
  let e : Fin d → EuclideanVec d := fun μ ↦ EuclideanSpace.single μ (1 : ℝ)
  let c : Fin d → ℝ := fun μ ↦ ⨆ n, minProj k h τ x y (e μ) n
  let cLim : EuclideanVec d := ∑ μ : Fin d, c μ • e μ
  have hc_mem : ∀ (μ : Fin d) (n : ℕ),
      c μ ∈ Icc (minProj k h τ x y (e μ) n) (maxProj k h τ x y (e μ) n) := by
    intro μ n
    have hmono := minProj_mono hN hM hkN hhM hτ hψ hψS hφ hφS hsol (e μ)
    have hanti := maxProj_anti hN hM hkN hhM hτ hψ hψS hφ hφS hsol (e μ)
    have hbdd : BddAbove (range (minProj k h τ x y (e μ))) := by
      refine ⟨maxProj k h τ x y (e μ) 0, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact (minProj_le_maxProj (by omega) hτ.le hsol (e μ) m).trans (hanti (Nat.zero_le m))
    have htend : Tendsto (minProj k h τ x y (e μ)) atTop (𝓝 (c μ)) :=
      tendsto_atTop_ciSup hmono hbdd
    refine ⟨ge_of_tendsto htend (eventually_atTop.mpr ⟨n, fun m hm ↦ hmono hm⟩),
      le_of_tendsto htend (eventually_atTop.mpr ⟨n, fun m hm ↦
        (minProj_le_maxProj (by omega) hτ.le hsol (e μ) m).trans (hanti hm)⟩)⟩
  refine ⟨cLim, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_zero_of_step_bound τ (fun t ↦ norm_nonneg _) (fun n {t} ht ↦ ?_)
      (tendsto_sum_projDiam_single_zero hk hkN hh hhM hτ hψ hψS hφ hφS hsol)
    refine (norm_sub_sum_smul_single_le (x t i) c).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    have hx_mem :=
      (inner_mem_Icc_stepProj_of_ge hN hM hkN hhM hτ hψ hψS hφ hφS hsol (e μ) n ht).1 i
    rw [projDiam_def]
    exact abs_sub_le_of_mem_Icc hx_mem (hc_mem μ n)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_zero_of_step_bound τ (fun t ↦ norm_nonneg _) (fun n {t} ht ↦ ?_)
      (tendsto_sum_projDiam_single_zero hk hkN hh hhM hτ hψ hψS hφ hφS hsol)
    refine (norm_sub_sum_smul_single_le (y t j) c).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    have hy_mem :=
      (inner_mem_Icc_stepProj_of_ge hN hM hkN hhM hτ hψ hψS hφ hφS hsol (e μ) n ht).2 j
    rw [projDiam_def]
    exact abs_sub_le_of_mem_Icc hy_mem (hc_mem μ n)

end ConsensusConvergence

end Papers.arxiv_2404_07007
