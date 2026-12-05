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

public import Papers.arxiv_2404_07007.Consensus

/-!
# Concrete Influence Kernels, Closed-Form Solutions, and Sharpness (`arXiv:2404.07007`, Section 4)

Formalizes the concrete influence kernels from Section 4 (`(4.1)`) of Chiara Cicolani and Cristina
Pignotti, *Opinion dynamics of two populations with time-delayed coupling* (`arXiv:2404.07007v1`),
their asymptotic consensus corollary, a closed-form time-varying delayed global solution across all
intended-domain parameters (`0 < d`, `0 < k < N`, `0 < h < M`, `0 < τ`) that converges to
consensus, and a stationary counterexample showing that consensus fails whenever either population
has zero leaders (`k = 0 ∨ h = 0`).

## Main declarations

- `Papers.arxiv_2404_07007.shiftedGaussianKernel`,
  `Papers.arxiv_2404_07007.isInfluenceKernel_shiftedGaussianKernel`: the shifted-Gaussian
  influence kernel `(z₁, z₂) ↦ exp (-(‖z₁ - z₂‖ - 1) ^ 2)` from `(4.1)` and its verification as an
  `IsInfluenceKernel`.
- `Papers.arxiv_2404_07007.constKernel`,
  `Papers.arxiv_2404_07007.isInfluenceKernel_constKernel`,
  `Papers.arxiv_2404_07007.weightEps_constKernel`,
  `Papers.arxiv_2404_07007.weightEta_constKernel`,
  `Papers.arxiv_2404_07007.kernelSup_constKernel`: constant influence kernels modeling the
  inter-population couplings in `(4.1)` and their weight and supremum evaluations.
- `Papers.arxiv_2404_07007.convergesToConsensus_shiftedGaussian_const`: asymptotic consensus
  and existence of a common consensus limit for global classical solutions governed by the concrete
  Section 4 kernels `(4.1)`.
- `Papers.arxiv_2404_07007.exists_nontrivial_delayed_globalSolution`: explicit closed-form
  delayed global solution matching continuous time-varying initial histories, with strictly positive
  initial population and global diameters, that converges exponentially to consensus.
- `Papers.arxiv_2404_07007.exists_nonconsensus_solution_of_zero_leaders`: sharpness of the
  positive leader-count hypotheses `0 < k` and `0 < h`, exhibiting a global solution with constant
  global diameter `1` whenever `k = 0 ∨ h = 0`.

## Source correspondence

- Section 4 (`\label{num}`), equation `(4.1)` in `opinion_10_April_2024.tex:794–806`.
-/

@[expose] public section

open Set Filter Metric Real
open scoped Topology BigOperators

namespace Papers.arxiv_2404_07007

section ConcreteKernels

/-- Shifted-Gaussian influence kernel `(z₁, z₂) ↦ exp (-(‖z₁ - z₂‖ - 1) ^ 2)` on `ℝ^d × ℝ^d`,
generalizing the one-dimensional intra-population kernel `\tilde{ψ}(r) = e^{-(r - 1)^2}` in
`(4.1)`. -/
noncomputable def shiftedGaussianKernel (d : ℕ) (p : EuclideanVec d × EuclideanVec d) : ℝ :=
  exp (-(‖p.1 - p.2‖ - 1) ^ 2)

@[simp]
lemma shiftedGaussianKernel_apply (d : ℕ) (z₁ z₂ : EuclideanVec d) :
    shiftedGaussianKernel d (z₁, z₂) = exp (-(‖z₁ - z₂‖ - 1) ^ 2) := rfl

/-- The shifted-Gaussian function `shiftedGaussianKernel d` is a continuous, strictly positive,
uniformly bounded influence kernel on `ℝ^d × ℝ^d`. -/
theorem isInfluenceKernel_shiftedGaussianKernel (d : ℕ) :
    IsInfluenceKernel (shiftedGaussianKernel d) where
  continuous_kernel := by
    unfold shiftedGaussianKernel
    fun_prop
  pos _ := exp_pos _
  bddAbove_range := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨z₁, z₂⟩, rfl⟩
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

/-- Constant influence kernel `(z₁, z₂) ↦ K` on `ℝ^d × ℝ^d`, modeling the constant
cross-population leader couplings in `(4.1)`. -/
def constKernel (d : ℕ) (K : ℝ) : EuclideanVec d × EuclideanVec d → ℝ :=
  fun _ ↦ K

@[simp]
lemma constKernel_apply (d : ℕ) (K : ℝ) (p : EuclideanVec d × EuclideanVec d) :
    constKernel d K p = K := rfl

/-- For every positive constant `K > 0`, `constKernel d K` is a continuous, strictly positive,
uniformly bounded influence kernel on `ℝ^d × ℝ^d`. -/
theorem isInfluenceKernel_constKernel (d : ℕ) {K : ℝ} (hK : 0 < K) :
    IsInfluenceKernel (constKernel d K) where
  continuous_kernel := continuous_const
  pos _ := hK
  bddAbove_range := ⟨K, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- Under `constKernel d K₁`, the delayed cross-population weight `weightEps` evaluates to the
constant `((N + h - 1 : ℕ) : ℝ)⁻¹ * K₁` from `(4.1)`. -/
@[simp]
lemma weightEps_constKernel {d M : ℕ} (N h : ℕ) (τ K₁ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i : Fin N) (j : Fin M) :
    weightEps N h τ (constKernel d K₁) x y t i j = ((N + h - 1 : ℕ) : ℝ)⁻¹ * K₁ := by
  rw [weightEps_apply, constKernel_apply]

/-- Under `constKernel d K₂`, the delayed cross-population weight `weightEta` evaluates to the
constant `((M + k - 1 : ℕ) : ℝ)⁻¹ * K₂` from `(4.1)`. -/
@[simp]
lemma weightEta_constKernel {d N : ℕ} (M k : ℕ) (τ K₂ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i : Fin M) (j : Fin N) :
    weightEta M k τ (constKernel d K₂) x y t i j = ((M + k - 1 : ℕ) : ℝ)⁻¹ * K₂ := by
  rw [weightEta_apply, constKernel_apply]

/-- The uniform supremum `kernelSup (constKernel d K)` of a nonnegative constant kernel equals `K`.
-/
@[simp]
lemma kernelSup_constKernel (d : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    kernelSup (constKernel d K) = K := by
  rw [kernelSup_def]
  have hrange : (range fun p : EuclideanVec d × EuclideanVec d ↦ |constKernel d K p|) = {K} := by
    simp [abs_of_nonneg hK]
  rw [hrange, csSup_singleton]

/-- Every global classical solution of `(1.1)` governed by the concrete Section 4 shifted-Gaussian
intra-population kernels `(4.1)` and positive constant cross-population leader kernels (`0 < K₁`,
`0 < K₂`) with `0 < k < N`, `0 < h < M`, and `0 < τ` converges to consensus and admits a common
asymptotic consensus vector `cLim ∈ ℝ^d`. -/
theorem convergesToConsensus_shiftedGaussian_const
    {d N M k h : ℕ} (hk : 0 < k) (hkN : k < N) (hh : 0 < h) (hhM : h < M)
    {τ K₁ K₂ : ℝ} (hτ : 0 < τ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ
      (shiftedGaussianKernel d) (shiftedGaussianKernel d)
      (constKernel d K₁) (constKernel d K₂) x y) :
    ConvergesToConsensus x y ∧
      ∃ cLim : EuclideanVec d,
        (∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 cLim)) ∧
        (∀ j : Fin M, Tendsto (fun t ↦ y t j) atTop (𝓝 cLim)) :=
  ⟨convergesToConsensus_of_isGlobalSolution hk hkN hh hhM hτ
      (isInfluenceKernel_shiftedGaussianKernel d) (isInfluenceKernel_shiftedGaussianKernel d)
      (isInfluenceKernel_constKernel d hK₁) (isInfluenceKernel_constKernel d hK₂) hsol,
    exists_consensus_limit hk hkN hh hhM hτ
      (isInfluenceKernel_shiftedGaussianKernel d) (isInfluenceKernel_shiftedGaussianKernel d)
      (isInfluenceKernel_constKernel d hK₁) (isInfluenceKernel_constKernel d hK₂) hsol⟩

end ConcreteKernels

section ClosedFormWitness

private noncomputable def unitVec {d : ℕ} (hd : 0 < d) : EuclideanVec d :=
  EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

private lemma norm_unitVec {d : ℕ} (hd : 0 < d) : ‖unitVec hd‖ = 1 := by
  simp [unitVec]

private lemma card_filter_lt_fin {M h : ℕ} (hhM : h ≤ M) :
    ((Finset.univ : Finset (Fin M)).filter (fun j : Fin M ↦ (j : ℕ) < h)).card = h := by
  have hbij : ((Finset.univ : Finset (Fin M)).filter (fun j : Fin M ↦ (j : ℕ) < h)).card =
      (Finset.range h).card := by
    refine Finset.card_bij (fun (j : Fin M) _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ heq ↦ Fin.ext heq) ?_
    intro m hm
    have hm_lt : m < h := Finset.mem_range.mp hm
    refine ⟨⟨m, hm_lt.trans_le hhM⟩, ?_, rfl⟩
    simp [hm_lt]
  simpa using hbij

private lemma card_filter_not_lt_fin {N k : ℕ} (hkN : k ≤ N) :
    ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ ¬ (j : ℕ) < k)).card = N - k := by
  have hbij : ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ ¬ (j : ℕ) < k)).card =
      (Finset.range (N - k)).card := by
    refine Finset.card_bij (fun (j : Fin N) _ ↦ (j : ℕ) - k)
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) ?_
    · have hge : k ≤ (j : ℕ) := not_lt.mp (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    · have hge₁ : k ≤ (j₁ : ℕ) := not_lt.mp (Finset.mem_filter.mp hj₁).2
      have hge₂ : k ≤ (j₂ : ℕ) := not_lt.mp (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by omega)
    · intro m hm
      have hm_lt : m < N - k := Finset.mem_range.mp hm
      refine ⟨⟨k + m, by omega⟩, ?_, Nat.add_sub_cancel_left k m⟩
      simp
  simpa using hbij

private noncomputable def closedAlpha (N k : ℕ) : ℝ :=
  ((N - 1 : ℕ) : ℝ) / (k : ℝ)

private noncomputable def closedBeta (N k h : ℕ) (τ : ℝ) : ℝ :=
  (((N - k : ℕ) : ℝ) * closedAlpha N k + ((N + h - 1 : ℕ) : ℝ) / 2) /
    ((h : ℝ) * (exp (τ / 2) + 1))

private lemma closedAlpha_pos {N k : ℕ} (hk : 0 < k) (hkN : k < N) :
    0 < closedAlpha N k := by
  have hN1 : 0 < N - 1 := by omega
  exact div_pos (Nat.cast_pos.mpr hN1) (Nat.cast_pos.mpr hk)

private lemma closedBeta_pos {N k h : ℕ} (hk : 0 < k) (hkN : k < N) (hh : 0 < h) (τ : ℝ) :
    0 < closedBeta N k h τ := by
  have hNk : 0 < N - k := by omega
  have hNh1 : 0 < N + h - 1 := by omega
  have hα : 0 < closedAlpha N k := closedAlpha_pos hk hkN
  have hnum : 0 < ((N - k : ℕ) : ℝ) * closedAlpha N k + ((N + h - 1 : ℕ) : ℝ) / 2 := by
    positivity
  have hden : 0 < (h : ℝ) * (exp (τ / 2) + 1) := by positivity
  exact div_pos hnum hden

private noncomputable def closedTraj {d N : ℕ} (k : ℕ) (w : EuclideanVec d)
    (t : ℝ) (i : Fin N) : EuclideanVec d :=
  (if (i : ℕ) < k then (1 / 2 : ℝ) * exp (-t / 2) else exp (-t / 2)) • w

private lemma continuous_closedTraj {d N : ℕ} (k : ℕ) (w : EuclideanVec d) (i : Fin N) :
    Continuous (fun t ↦ closedTraj k w t i) := by
  unfold closedTraj
  by_cases hi : (i : ℕ) < k <;> simp only [hi, ↓reduceIte] <;> fun_prop

private lemma hasDerivAt_closedTraj_of_lt {d N : ℕ} {k : ℕ} (w : EuclideanVec d)
    (t : ℝ) {i : Fin N} (hi : (i : ℕ) < k) :
    HasDerivAt (fun s ↦ closedTraj k w s i) ((-1 / 4 * exp (-t / 2)) • w) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2) t := by
    simpa using (hasDerivAt_id t).neg.div_const 2
  have hexp : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * exp (-s / 2)) (-1 / 4 * exp (-t / 2)) t := by
    refine (hlin.exp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  simpa [closedTraj, hi] using hexp.smul_const w

private lemma hasDerivAt_closedTraj_of_ge {d N : ℕ} {k : ℕ} (w : EuclideanVec d)
    (t : ℝ) {i : Fin N} (hi : k ≤ (i : ℕ)) :
    HasDerivAt (fun s ↦ closedTraj k w s i) ((-1 / 2 * exp (-t / 2)) • w) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2) t := by
    simpa using (hasDerivAt_id t).neg.div_const 2
  have hexp : HasDerivAt (fun s : ℝ ↦ exp (-s / 2)) (-1 / 2 * exp (-t / 2)) t := by
    refine hlin.exp.congr_deriv ?_
    ring
  simpa [closedTraj, not_lt.mpr hi] using hexp.smul_const w

private lemma rhsX_closedTraj_of_ge {d N M k h : ℕ} (hk : 0 < k) (hkN : k < N)
    (τ : ℝ) (w : EuclideanVec d) (t : ℝ) {i : Fin N} (hi : k ≤ (i : ℕ)) :
    rhsX N M k h τ (constKernel d (closedAlpha N k)) (constKernel d (closedBeta N k h τ))
        (closedTraj k w) (closedTraj h (-w)) t i =
      (-1 / 2 * exp (-t / 2)) • w := by
  rw [rhsX_of_ge hi, Finset.sum_erase Finset.univ (by simp)]
  have hterm : ∀ j : Fin N,
      weightA N k h (constKernel d (closedAlpha N k)) (closedTraj k w) t i j •
        (closedTraj k w t j - closedTraj k w t i) =
      if (j : ℕ) < k then
        ((((N - 1 : ℕ) : ℝ)⁻¹ * closedAlpha N k * (-1 / 2 * exp (-t / 2))) • w)
      else 0 := by
    intro j
    rw [weightA_of_ge hi, constKernel_apply]
    by_cases hj : (j : ℕ) < k
    · simp only [closedTraj, hj, not_lt.mpr hi, ↓reduceIte, ← sub_smul, smul_smul]
      congr 1
      ring
    · simp [closedTraj, hj, not_lt.mpr hi]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_filter_lt_fin hkN.le, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold closedAlpha
  field_simp

private lemma rhsX_closedTraj_of_lt {d N M k h : ℕ} (hkN : k < N)
    (hh : 0 < h) (hhM : h < M) (τ : ℝ) (w : EuclideanVec d) (t : ℝ)
    {i : Fin N} (hi : (i : ℕ) < k) :
    rhsX N M k h τ (constKernel d (closedAlpha N k)) (constKernel d (closedBeta N k h τ))
        (closedTraj k w) (closedTraj h (-w)) t i =
      (-1 / 4 * exp (-t / 2)) • w := by
  rw [rhsX_of_lt hi, Finset.sum_erase Finset.univ (by simp)]
  have hterm₁ : ∀ j : Fin N,
      weightA N k h (constKernel d (closedAlpha N k)) (closedTraj k w) t i j •
        (closedTraj k w t j - closedTraj k w t i) =
      if (j : ℕ) < k then 0
      else ((((N + h - 1 : ℕ) : ℝ)⁻¹ * closedAlpha N k * (1 / 2 * exp (-t / 2))) • w) := by
    intro j
    rw [weightA_of_lt hi, constKernel_apply]
    by_cases hj : (j : ℕ) < k
    · simp [closedTraj, hj, hi]
    · simp only [closedTraj, hj, hi, ↓reduceIte, ← sub_smul, smul_smul]
      congr 1
      ring
  have hterm₂ : ∀ q ∈ (Finset.univ : Finset (Fin M)).filter (fun q : Fin M ↦ (q : ℕ) < h),
      weightEps N h τ (constKernel d (closedBeta N k h τ))
        (closedTraj k w) (closedTraj h (-w)) t i q •
        (closedTraj h (-w) (t - τ) q - closedTraj k w t i) =
      ((((N + h - 1 : ℕ) : ℝ)⁻¹ * closedBeta N k h τ *
        (-(1 / 2 : ℝ) * (exp (τ / 2) + 1) * exp (-t / 2))) • w) := by
    intro q hq
    have hq_lt : (q : ℕ) < h := (Finset.mem_filter.mp hq).2
    rw [weightEps_apply, constKernel_apply]
    have hexp_shift : exp (-(t - τ) / 2) = exp (-t / 2) * exp (τ / 2) := by
      rw [← exp_add]
      congr 1
      ring
    simp only [closedTraj, hq_lt, hi, ↓reduceIte, hexp_shift, smul_neg, ← neg_smul,
      ← sub_smul, smul_smul]
    congr 1
    ring
  simp_rw [hterm₁]
  rw [Finset.sum_congr rfl hterm₂, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, card_filter_not_lt_fin hkN.le, Finset.sum_const,
    card_filter_lt_fin hhM.le, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hNh1 : ((N + h - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp1 : exp (τ / 2) + 1 ≠ 0 := by positivity
  unfold closedBeta
  field_simp
  ring

private lemma hasDerivAt_closedTraj_rhsX {d N M k h : ℕ} (hk : 0 < k) (hkN : k < N)
    (hh : 0 < h) (hhM : h < M) (τ : ℝ) (w : EuclideanVec d) (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ closedTraj k w s i)
      (rhsX N M k h τ (constKernel d (closedAlpha N k)) (constKernel d (closedBeta N k h τ))
        (closedTraj k w) (closedTraj h (-w)) t i) t := by
  by_cases hi : (i : ℕ) < k
  · rw [rhsX_closedTraj_of_lt hkN hh hhM τ w t hi]
    exact hasDerivAt_closedTraj_of_lt w t hi
  · have hge : k ≤ (i : ℕ) := not_lt.mp hi
    rw [rhsX_closedTraj_of_ge hk hkN τ w t hge]
    exact hasDerivAt_closedTraj_of_ge w t hge

private lemma rhsY_eq_rhsX_swap {d N M k h : ℕ} (τ : ℝ)
    (ψStar φStar : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (j : Fin M) :
    rhsY N M k h τ ψStar φStar x y t j = rhsX M N h k τ ψStar φStar y x t j := by
  simp only [rhsY_def, rhsX_def, weightB_def, weightA_def, weightEta_apply, weightEps_apply]

private lemma norm_closedTraj_le {d N : ℕ} (k : ℕ) {w : EuclideanVec d} (hw : ‖w‖ = 1)
    (t : ℝ) (i : Fin N) :
    ‖closedTraj k w t i‖ ≤ exp (-t / 2) := by
  unfold closedTraj
  rw [norm_smul, hw, mul_one]
  by_cases hi : (i : ℕ) < k
  · simp only [hi, ↓reduceIte, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith [exp_pos (-t / 2)]
  · simp only [hi, ↓reduceIte, Real.norm_eq_abs]
    rw [abs_of_pos (exp_pos (-t / 2))]

private lemma convergesToConsensus_closedTraj {d N M : ℕ} (k h : ℕ)
    {w : EuclideanVec d} (hw : ‖w‖ = 1) :
    ConvergesToConsensus (closedTraj (N := N) k w) (closedTraj (N := M) h (-w)) := by
  rw [convergesToConsensus_iff]
  have hhw : ‖-w‖ = 1 := by rw [norm_neg, hw]
  have hbound : ∀ t : ℝ,
      globalDiam (closedTraj (N := N) k w) (closedTraj (N := M) h (-w)) t ≤
        2 * exp (-t / 2) := by
    intro t
    rw [globalDiam_le_iff (by positivity)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have htri := norm_sub_le (closedTraj k w t i) (closedTraj k w t j)
      linarith [norm_closedTraj_le k hw t i, norm_closedTraj_le k hw t j]
    · have htri := norm_sub_le (closedTraj h (-w) t i) (closedTraj h (-w) t j)
      linarith [norm_closedTraj_le h hhw t i, norm_closedTraj_le h hhw t j]
    · have htri := norm_sub_le (closedTraj k w t i) (closedTraj h (-w) t j)
      linarith [norm_closedTraj_le k hw t i, norm_closedTraj_le h hhw t j]
  have htend_arg : Tendsto (fun t : ℝ ↦ -t / 2) atTop atBot := by
    have hdiv : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    simpa [neg_div] using hdiv
  have htend_upper : Tendsto (fun t : ℝ ↦ 2 * exp (-t / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp htend_arg).const_mul 2
  exact squeeze_zero (fun t ↦ globalDiam_nonneg _ _ t) hbound htend_upper

/-- Across all intended-domain parameters (`0 < d`, `0 < k < N`, `0 < h < M`, `0 < τ`), there exist
influence kernels `ψ, ψStar, φ, φStar`, continuous leader histories on `[-τ, 0]`, initial follower
states, and a genuinely time-varying global solution `(x, y)` matching the initial data with
strictly positive initial diameters that converges to consensus. -/
theorem exists_nontrivial_delayed_globalSolution
    {d N M k h : ℕ} (hd : 0 < d) (hk : 0 < k) (hkN : k < N) (hh : 0 < h) (hhM : h < M)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ)
      (x0Hist : Fin k → ℝ → EuclideanVec d) (x0Init : Fin (N - k) → EuclideanVec d)
      (y0Hist : Fin h → ℝ → EuclideanVec d) (y0Init : Fin (M - h) → EuclideanVec d)
      (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d),
      (IsInfluenceKernel ψ ∧ IsInfluenceKernel ψStar ∧
        IsInfluenceKernel φ ∧ IsInfluenceKernel φStar) ∧
      ((∀ i, ContinuousOn (x0Hist i) (Icc (-τ) 0)) ∧
        (∀ j, ContinuousOn (y0Hist j) (Icc (-τ) 0))) ∧
      MatchesInitialData k h τ x0Hist x0Init y0Hist y0Init x y ∧
      IsGlobalSolution N M k h τ ψ ψStar φ φStar x y ∧
      (0 < popDiam x 0 ∧ 0 < popDiam y 0 ∧ 0 < crossDiam x y 0 ∧ 0 < globalDiam x y 0) ∧
      x (-τ) ⟨0, by omega⟩ ≠ x 0 ⟨0, by omega⟩ ∧
      ConvergesToConsensus x y := by
  let v₀ : EuclideanVec d := unitVec hd
  have hv₀ : ‖v₀‖ = 1 := norm_unitVec hd
  let ψ := constKernel d (closedAlpha N k)
  let ψStar := constKernel d (closedAlpha M h)
  let φ := constKernel d (closedBeta N k h τ)
  let φStar := constKernel d (closedBeta M h k τ)
  let x : ℝ → Fin N → EuclideanVec d := closedTraj k v₀
  let y : ℝ → Fin M → EuclideanVec d := closedTraj h (-v₀)
  let x0Hist : Fin k → ℝ → EuclideanVec d := fun i t ↦ x t ⟨i.1, i.2.trans hkN⟩
  let x0Init : Fin (N - k) → EuclideanVec d := fun i ↦ x 0 ⟨k + i.1, by omega⟩
  let y0Hist : Fin h → ℝ → EuclideanVec d := fun j t ↦ y t ⟨j.1, j.2.trans hhM⟩
  let y0Init : Fin (M - h) → EuclideanVec d := fun j ↦ y 0 ⟨h + j.1, by omega⟩
  refine ⟨ψ, ψStar, φ, φStar, x0Hist, x0Init, y0Hist, y0Init, x, y,
    ⟨isInfluenceKernel_constKernel d (closedAlpha_pos hk hkN),
      isInfluenceKernel_constKernel d (closedAlpha_pos hh hhM),
      isInfluenceKernel_constKernel d (closedBeta_pos hk hkN hh τ),
      isInfluenceKernel_constKernel d (closedBeta_pos hh hhM hk τ)⟩,
    ⟨fun i ↦ (continuous_closedTraj k v₀ _).continuousOn,
      fun j ↦ (continuous_closedTraj h (-v₀) _).continuousOn⟩,
    ?_, ?_, ?_, ?_, convergesToConsensus_closedTraj k h hv₀⟩
  · refine ⟨fun i hi t _ ↦ rfl, fun i hi ↦ ?_, fun j hj t _ ↦ rfl, fun j hj ↦ ?_⟩
    · dsimp only [x0Init]
      congr 1
      ext
      exact (Nat.add_sub_of_le hi).symm
    · dsimp only [y0Init]
      congr 1
      ext
      exact (Nat.add_sub_of_le hj).symm
  · refine
      { continuousOn_leader_x := fun i _ ↦ (continuous_closedTraj k v₀ i).continuousOn
        continuousOn_follower_x := fun i _ ↦ (continuous_closedTraj k v₀ i).continuousOn
        continuousOn_leader_y := fun j _ ↦ (continuous_closedTraj h (-v₀) j).continuousOn
        continuousOn_follower_y := fun j _ ↦ (continuous_closedTraj h (-v₀) j).continuousOn
        hasDerivAt_x := fun i t _ ↦ hasDerivAt_closedTraj_rhsX hk hkN hh hhM τ v₀ t i
        hasDerivAt_y := fun j t _ ↦ ?_ }
    rw [rhsY_eq_rhsX_swap]
    have hx_eq : x = closedTraj k (-(-v₀)) := by simp [x]
    rw [hx_eq]
    exact hasDerivAt_closedTraj_rhsX hh hhM hk hkN τ (-v₀) t j
  · let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨k, hkN⟩
    let j₀ : Fin M := ⟨0, by omega⟩
    let j₁ : Fin M := ⟨h, hhM⟩
    have hdx : ‖x 0 i₁ - x 0 i₀‖ = 1 / 2 := by
      have hi₀ : (i₀ : ℕ) < k := hk
      have hi₁ : ¬ (i₁ : ℕ) < k := Nat.lt_irrefl k
      simp only [x, closedTraj, hi₀, hi₁, ↓reduceIte, neg_zero, zero_div, exp_zero, mul_one,
        ← sub_smul, norm_smul, hv₀, Real.norm_eq_abs]
      norm_num
    have hdy : ‖y 0 j₁ - y 0 j₀‖ = 1 / 2 := by
      have hj₀ : (j₀ : ℕ) < h := hh
      have hj₁ : ¬ (j₁ : ℕ) < h := Nat.lt_irrefl h
      simp only [y, closedTraj, hj₀, hj₁, ↓reduceIte, neg_zero, zero_div, exp_zero, mul_one,
        ← sub_smul, norm_smul, norm_neg, hv₀, Real.norm_eq_abs]
      norm_num
    have hdxy : ‖x 0 i₁ - y 0 j₁‖ = 2 := by
      have hi₁ : ¬ (i₁ : ℕ) < k := Nat.lt_irrefl k
      have hj₁ : ¬ (j₁ : ℕ) < h := Nat.lt_irrefl h
      simp only [x, y, closedTraj, hi₁, hj₁, ↓reduceIte, neg_zero, zero_div, exp_zero, one_smul,
        sub_neg_eq_add, ← two_smul ℝ v₀, norm_smul, hv₀, mul_one, Real.norm_eq_abs]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [norm_sub_le_popDiam x 0 i₁ i₀]
    · linarith [norm_sub_le_popDiam y 0 j₁ j₀]
    · linarith [norm_sub_le_crossDiam x y 0 i₁ j₁]
    · linarith [norm_sub_xy_le_globalDiam x y 0 i₁ j₁]
  · intro heq
    have hnorm := congrArg norm heq
    have hi₀ : ((⟨0, by omega⟩ : Fin N) : ℕ) < k := hk
    simp only [x, closedTraj, hi₀, ↓reduceIte, neg_neg, neg_zero, zero_div, exp_zero, mul_one,
      norm_smul, hv₀, Real.norm_eq_abs] at hnorm
    rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)] at hnorm
    have hexp_gt : 1 < exp (τ / 2) := one_lt_exp_iff.mpr (by linarith)
    linarith

end ClosedFormWitness

section ZeroLeadersCounterexample

private lemma rhsX_const_of_zero_leaders {d N M k h : ℕ} (hzero : k = 0 ∨ h = 0)
    (τ : ℝ) (ψ φ : EuclideanVec d × EuclideanVec d → ℝ)
    (c : EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) (i : Fin N) :
    rhsX N M k h τ ψ φ (fun _ _ ↦ c) y t i = 0 := by
  rw [rhsX_def]
  have hsum₁ : ∑ j ∈ Finset.univ.erase i,
      weightA N k h ψ (fun _ _ ↦ c) t i j • (c - c) = 0 := by
    simp
  rw [hsum₁, zero_add]
  rcases hzero with rfl | rfl
  · simp
  · simp

/-- Sharpness of the positive leader-count hypotheses `0 < k` and `0 < h`: whenever `k = 0 ∨ h = 0`
(with `0 < d`, `2 ≤ N`, `2 ≤ M`, and arbitrary kernels `ψ, ψStar, φ, φStar`), there exists a
stationary global solution `(x, y)` whose global diameter equals `1` at every time `t` and which
therefore does not converge to consensus. -/
theorem exists_nonconsensus_solution_of_zero_leaders
    {d N M k h : ℕ} (hd : 0 < d) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hzero : k = 0 ∨ h = 0) (τ : ℝ)
    (ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ) :
    ∃ (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d),
      IsGlobalSolution N M k h τ ψ ψStar φ φStar x y ∧
      (∀ t : ℝ, globalDiam x y t = 1) ∧
      ¬ ConvergesToConsensus x y := by
  let v₀ : EuclideanVec d := unitVec hd
  have hv₀ : ‖v₀‖ = 1 := norm_unitVec hd
  let x : ℝ → Fin N → EuclideanVec d := fun _ _ ↦ v₀
  let y : ℝ → Fin M → EuclideanVec d := fun _ _ ↦ 0
  have hdiam : ∀ t : ℝ, globalDiam x y t = 1 := by
    intro t
    apply le_antisymm
    · rw [globalDiam_le_iff (by norm_num)]
      refine ⟨fun _ _ ↦ by simp [x], fun _ _ ↦ by simp [y], fun _ _ ↦ ?_⟩
      simp [x, y, hv₀]
    · let i₀ : Fin N := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hN⟩
      let j₀ : Fin M := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hM⟩
      have hle := norm_sub_xy_le_globalDiam x y t i₀ j₀
      simpa [x, y, hv₀] using hle
  refine ⟨x, y, ?_, hdiam, ?_⟩
  · refine
      { continuousOn_leader_x := fun _ _ ↦ continuousOn_const
        continuousOn_follower_x := fun _ _ ↦ continuousOn_const
        continuousOn_leader_y := fun _ _ ↦ continuousOn_const
        continuousOn_follower_y := fun _ _ ↦ continuousOn_const
        hasDerivAt_x := fun i t _ ↦ ?_
        hasDerivAt_y := fun j t _ ↦ ?_ }
    · rw [rhsX_const_of_zero_leaders hzero τ ψ φ v₀ y t i]
      exact hasDerivAt_const t v₀
    · rw [rhsY_eq_rhsX_swap, rhsX_const_of_zero_leaders hzero.symm τ ψStar φStar 0 x t j]
      exact hasDerivAt_const t 0
  · intro hc
    rw [convergesToConsensus_iff, funext hdiam] at hc
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hc
    norm_num at h10

end ZeroLeadersCounterexample

end Papers.arxiv_2404_07007
