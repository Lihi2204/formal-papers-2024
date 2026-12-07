module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serik Sagitov, Lotta Eriksson, and Marija Cvijovic, "A multitype Galton-Watson model for
rejuvenating cells", arXiv:2402.07111, https://arxiv.org/abs/2402.07111v2. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_07111.PerronGrowth

/-!
# Stable Biological Age Distribution and Average Biological Age

This module formalizes Section `\ref{PAA}` of `arXiv:2402.07111`: the normalized stable
biological age distribution $\boldsymbol{v} = (v_0, \ldots, v_{n-1})$ ($\sum_{i=0}^{n-1} v_i = 1$)
for the multitype Galton–Watson process in the `(m, α)`-case, its uniqueness and convergence along
expected population trajectories, the average biological age $a = \sum_{i=1}^{n-1} i v_i$, exact
closed-form strict monotonicity in $\alpha$ for $(n, m) = (2, 1)$, and an explicit supercritical
counterexample showing that $a(\alpha) > a(\alpha + \epsilon)$ does not hold for all $\alpha > 0$.

## Main declarations

* `Papers.arxiv_2402_07111.stableAgeDist`: the normalized left Perron–Frobenius distribution
  $\boldsymbol{v}$ over `{0, ..., n - 1}` satisfying `v ᵥ* M = r • v` and `∑ j, v j = 1`.
* `Papers.arxiv_2402_07111.stableAgeDist_pos`,
  `Papers.arxiv_2402_07111.sum_stableAgeDist`,
  `Papers.arxiv_2402_07111.stableAgeDist_vecMul`,
  `Papers.arxiv_2402_07111.stableAgeDist_eq_of_vecMul`,
  `Papers.arxiv_2402_07111.stableAgeDist_symm_prob`, and
  `Papers.arxiv_2402_07111.tendsto_stableAgeDist`: strict positivity, normalization, uniqueness,
  symmetry around $p = 1/2$, and asymptotic convergence of normalized expected type counts.
* `Papers.arxiv_2402_07111.avgBiologicalAge`,
  `Papers.arxiv_2402_07111.avgBiologicalAge_eq_sum_Icc`,
  `Papers.arxiv_2402_07111.avgBiologicalAge_pos`,
  `Papers.arxiv_2402_07111.avgBiologicalAge_lt`,
  `Papers.arxiv_2402_07111.avgBiologicalAge_symm_prob`,
  `Papers.arxiv_2402_07111.perronRateMA_mul_avgBiologicalAge`, and
  `Papers.arxiv_2402_07111.tendsto_expectedPopulationAge`: the average biological age
  $a = \sum_{i=1}^{n-1} i v_i$, bounds, symmetry, eigenvector moment identity, and convergence of
  expected population mean age along `gwProcess`.
* `Papers.arxiv_2402_07111.avgBiologicalAge_two_one` and
  `Papers.arxiv_2402_07111.avgBiologicalAge_two_one_strictAnti`: exact formula
  $a(\alpha) = 1 / (2 - 2^{-\alpha})$ and strict monotonicity for $(n, m) = (2, 1)$.
* `Papers.arxiv_2402_07111.counterexample_prop_aou`: concrete supercritical counterexample at
  $(n, m, p) = (5, 1, 1/2)$ comparing $\alpha = 13$ and $\alpha = 50$, showing
  $a(13) < 9933 / 10000 < 9934 / 10000 < a(50)$.

## Source correspondence

Formalizes Section `\ref{PAA}` (equations for $v_0 + \dots + v_{n-1} = 1$,
$a = \sum_{i=1}^{n-1} i v_i$, and Proposition `\ref{aou}`) of `arXiv:2402.07111`.

## Formalization Notes

* In Proposition `\ref{aou}` (Section `\ref{PAA}`, lines 425–427 of `arXiv:2402.07111v2`), the
  paper states that for a fixed triplet $(n, m, p)$, the average biological age $a = a(\alpha)$
  satisfies $a(\alpha) > a(\alpha + \epsilon)$ for every $\epsilon > 0$. While this holds for
  $(n, m) = (2, 1)$ (`avgBiologicalAge_two_one_strictAnti`) and for moderate $\alpha$, as
  $\alpha \to \infty$ boundary survival selection near age $n - 1$ causes $a(\alpha)$ to attain a
  strict minimum and then increase toward its $\alpha \to \infty$ limit. At
  $(n, m, p) = (5, 1, 1/2)$ (in the supercritical regime $r > 1$), `counterexample_prop_aou`
  proves $a(13) < a(50)$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Topology unitInterval

namespace Papers.arxiv_2402_07111

/-! ### 1. Normalized Stable Biological Age Distribution -/

section StableDistribution

/-- Existence of a strictly positive normalized left Perron eigenvector of `meanMatrixMA n m p α`
in the non-degenerate parameter regime. -/
lemma exists_stableAgeDist_vec {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    ∃ v : Fin n → ℝ,
      (∀ j : Fin n, 0 < v j) ∧
      (∑ j : Fin n, v j) = 1 ∧
      v ᵥ* meanMatrixMA n m p α = perronRateMA n m p α • v := by
  obtain ⟨_, _, _, v₀, _, _, _, _, _, _, _, _, _, _, hv₀_pos, _, _, hv₀M, _⟩ :=
    prop_linn_exists hm hmn hp₀ hp₁ hα
  have hsum_pos : 0 < ∑ j : Fin n, v₀ j :=
    Finset.sum_pos (fun j _ ↦ hv₀_pos j) ⟨⟨0, hm.trans hmn⟩, Finset.mem_univ _⟩
  let S : ℝ := ∑ j : Fin n, v₀ j
  refine ⟨fun j ↦ v₀ j / S, fun j ↦ div_pos (hv₀_pos j) hsum_pos, ?_, ?_⟩
  · simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hsum_pos.ne'
  · ext j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
    simp_rw [div_eq_mul_inv, mul_right_comm _ S⁻¹]
    rw [← Finset.sum_mul]
    have hrow := congrFun hv₀M j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    rw [hrow]
    ring

/-- Normalized stable biological age distribution `v = (v_0, ..., v_{n-1})` in the `(m, α)`-case,
defined as the unique entrywise positive left Perron–Frobenius eigenvector of `meanMatrixMA n m p α`
normalized so that `∑ j : Fin n, v j = 1` (and `0` outside the non-degenerate parameter domain). -/
noncomputable def stableAgeDist (n m : ℕ) (p : I) (α : ℝ) : Fin n → ℝ :=
  if h : 0 < m ∧ m < n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < α then
    (exists_stableAgeDist_vec h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else 0

theorem stableAgeDist_def (n m : ℕ) (p : I) (α : ℝ) :
    stableAgeDist n m p α =
      if h : 0 < m ∧ m < n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < α then
        (exists_stableAgeDist_vec h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
      else 0 :=
  rfl

/-- Every component of `stableAgeDist n m p α` is strictly positive in the non-degenerate regime. -/
theorem stableAgeDist_pos {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) (j : Fin n) :
    0 < stableAgeDist n m p α j := by
  have h : 0 < m ∧ m < n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < α := ⟨hm, hmn, hp₀, hp₁, hα⟩
  rw [stableAgeDist_def, dite_eq_left h]
  exact (exists_stableAgeDist_vec hm hmn hp₀ hp₁ hα).choose_spec.1 j

/-- Every component of `stableAgeDist n m p α` is nonnegative in the non-degenerate regime. -/
theorem stableAgeDist_nonneg {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) (j : Fin n) :
    0 ≤ stableAgeDist n m p α j :=
  (stableAgeDist_pos hm hmn hp₀ hp₁ hα j).le

/-- The components of `stableAgeDist n m p α` sum to `1`. -/
theorem sum_stableAgeDist {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    ∑ j : Fin n, stableAgeDist n m p α j = 1 := by
  have h : 0 < m ∧ m < n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < α := ⟨hm, hmn, hp₀, hp₁, hα⟩
  rw [stableAgeDist_def, dite_eq_left h]
  exact (exists_stableAgeDist_vec hm hmn hp₀ hp₁ hα).choose_spec.2.1

/-- `stableAgeDist n m p α` is a left eigenvector of `meanMatrixMA n m p α` with eigenvalue
`perronRateMA n m p α`. -/
theorem stableAgeDist_vecMul {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    stableAgeDist n m p α ᵥ* meanMatrixMA n m p α =
      perronRateMA n m p α • stableAgeDist n m p α := by
  have h : 0 < m ∧ m < n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < α := ⟨hm, hmn, hp₀, hp₁, hα⟩
  rw [stableAgeDist_def, dite_eq_left h]
  exact (exists_stableAgeDist_vec hm hmn hp₀ hp₁ hα).choose_spec.2.2

/-- Uniqueness of the normalized stable distribution: any vector `w : Fin n → ℝ` satisfying
`w ᵥ* meanMatrixMA n m p α = perronRateMA n m p α • w` and `∑ j : Fin n, w j = 1` equals
`stableAgeDist n m p α`. -/
theorem stableAgeDist_eq_of_vecMul {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α)
    {w : Fin n → ℝ}
    (hwM : w ᵥ* meanMatrixMA n m p α = perronRateMA n m p α • w)
    (hwSum : ∑ j : Fin n, w j = 1) :
    w = stableAgeDist n m p α := by
  have _ : Nonempty (Fin (n - m)) := ⟨⟨0, Nat.sub_pos_of_lt hmn⟩⟩
  let v := stableAgeDist n m p α
  have hvM := stableAgeDist_vecMul hm hmn hp₀ hp₁ hα
  have hvSum := sum_stableAgeDist hm hmn hp₀ hp₁ hα
  have hr : 0 < perronRateMA n m p α := perronRateMA_pos hm hmn hp₀ hp₁ hα
  let w_hat : Fin (n - m) → ℝ := fun i ↦ w (Fin.castLE (Nat.sub_le n m) i)
  let v_hat : Fin (n - m) → ℝ := fun i ↦ v (Fin.castLE (Nat.sub_le n m) i)
  have hvecMul_restrict (z : Fin n → ℝ) (j : Fin n) :
      (z ᵥ* meanMatrixMA n m p α) j =
        ∑ i : Fin (n - m),
          z (Fin.castLE (Nat.sub_le n m) i) *
            meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j := by
    simp only [Matrix.vecMul, dotProduct]
    rw [← Equiv.sum_comp (splitFinEquiv n m hmn.le), Fintype.sum_sum_type]
    have hbot :
        ∑ i : Fin m, z (splitFinEquiv n m hmn.le (.inr i)) *
          meanMatrixMA n m p α (splitFinEquiv n m hmn.le (.inr i)) j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [meanMatrixMA_of_ge p hα.le (by simp), mul_zero]
    rw [hbot, add_zero]
    rfl
  have hw_hat_eig : (hatMeanMatrixMA n m p α)ᵀ *ᵥ w_hat = perronRateMA n m p α • w_hat := by
    rw [Matrix.mulVec_transpose]
    ext j
    have h1 := congrFun hwM (Fin.castLE (Nat.sub_le n m) j)
    rw [hvecMul_restrict] at h1
    simpa [Matrix.vecMul, dotProduct, hatMeanMatrixMA_apply, w_hat] using h1
  have hv_hat_eig : (hatMeanMatrixMA n m p α)ᵀ *ᵥ v_hat = perronRateMA n m p α • v_hat := by
    rw [Matrix.mulVec_transpose]
    ext j
    have h1 := congrFun hvM (Fin.castLE (Nat.sub_le n m) j)
    rw [hvecMul_restrict] at h1
    simpa [Matrix.vecMul, dotProduct, hatMeanMatrixMA_apply, v_hat] using h1
  have hv_hat_pos : ∀ i : Fin (n - m), 0 < v_hat i := fun i ↦
    stableAgeDist_pos hm hmn hp₀ hp₁ hα _
  have hirr := (hatMeanMatrixMA_isIrreducible hm hmn hp₀ hp₁ hα).transpose
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hv_hat_pos hv_hat_eig hw_hat_eig
  have hw_eq_smul : ∀ j : Fin n, w j = c * v j := by
    intro j
    by_cases hj : j.1 < n - m
    · have hci := congrFun hc ⟨j.1, hj⟩
      simpa [w_hat, v_hat] using hci
    · have h1 := congrFun hwM j
      have h2 := congrFun hvM j
      rw [hvecMul_restrict] at h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      have hsum_eq :
          (∑ i : Fin (n - m),
            w (Fin.castLE (Nat.sub_le n m) i) *
              meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j) =
          c * ∑ i : Fin (n - m),
            v (Fin.castLE (Nat.sub_le n m) i) *
              meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hci := congrFun hc i
        simp only [w_hat, v_hat, Pi.smul_apply, smul_eq_mul] at hci
        rw [hci]
        ring
      have hprod : perronRateMA n m p α * w j = perronRateMA n m p α * (c * v j) := by
        calc
          perronRateMA n m p α * w j
            = ∑ i : Fin (n - m), w (Fin.castLE (Nat.sub_le n m) i) *
                meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j := h1.symm
          _ = c * ∑ i : Fin (n - m), v (Fin.castLE (Nat.sub_le n m) i) *
                meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j := hsum_eq
          _ = c * (perronRateMA n m p α * v j) := by rw [h2]
          _ = perronRateMA n m p α * (c * v j) := by ring
      exact mul_left_cancel₀ hr.ne' hprod
  have hc_one : c = 1 := by
    have hsum : ∑ j : Fin n, w j = c * ∑ j : Fin n, v j := by
      simp_rw [hw_eq_smul, ← Finset.mul_sum]
    rw [hwSum, hvSum, mul_one] at hsum
    exact hsum.symm
  ext j
  rw [hw_eq_smul j, hc_one, one_mul]

/-- Symmetry of the stable biological age distribution around `p = 1/2`. -/
theorem stableAgeDist_symm_prob {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    stableAgeDist n m (unitInterval.symm p) α = stableAgeDist n m p α := by
  have hp₀' : 0 < ((unitInterval.symm p : I) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; exact sub_pos.mpr hp₁
  have hp₁' : ((unitInterval.symm p : I) : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]; exact sub_lt_self _ hp₀
  refine (stableAgeDist_eq_of_vecMul hm hmn hp₀' hp₁' hα ?_
    (sum_stableAgeDist hm hmn hp₀ hp₁ hα)).symm
  rw [meanMatrixMA_symm_prob, perronRateMA_symm_prob]
  exact stableAgeDist_vecMul hm hmn hp₀ hp₁ hα

/-- Asymptotic convergence of the normalized `t`-step expected type distribution started from any
non-absorbing type `i < n - m` to `stableAgeDist n m p α`. -/
theorem tendsto_stableAgeDist {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α)
    (i : Fin (n - m)) (j : Fin n) :
    Tendsto
      (fun t : ℕ ↦
        ((meanMatrixMA n m p α ^ t) (Fin.castLE (Nat.sub_le n m) i) j) /
          (∑ k : Fin n, (meanMatrixMA n m p α ^ t) (Fin.castLE (Nat.sub_le n m) i) k))
      atTop (𝓝 (stableAgeDist n m p α j)) := by
  obtain ⟨_, _, u, v, hr, hu_hat, _, _, _, _, hu_lt, _, _, _, hv_pos, _, _, hvM, hlim⟩ :=
    prop_linn_exists hm hmn hp₀ hp₁ hα
  let r := perronRateMA n m p α
  let i₀ : Fin n := Fin.castLE (Nat.sub_le n m) i
  have hu_pos : 0 < u i₀ := by
    rw [hu_lt i₀ i.2]
    exact hu_hat ⟨i₀.1, i.2⟩
  have hv_sum_pos : 0 < ∑ k : Fin n, v k :=
    Finset.sum_pos (fun k _ ↦ hv_pos k) ⟨i₀, Finset.mem_univ i₀⟩
  have hlim_entry (k : Fin n) :
      Tendsto (fun t : ℕ ↦ r⁻¹ ^ t * (meanMatrixMA n m p α ^ t) i₀ k) atTop
        (𝓝 (u i₀ * v k)) := by
    have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i₀) k
    simpa [r, Matrix.vecMulVec_apply, smul_eq_mul] using h
  have hlim_sum :
      Tendsto (fun t : ℕ ↦ r⁻¹ ^ t * ∑ k : Fin n, (meanMatrixMA n m p α ^ t) i₀ k) atTop
        (𝓝 (u i₀ * ∑ k : Fin n, v k)) := by
    simp_rw [Finset.mul_sum]
    exact tendsto_finsetSum Finset.univ fun k _ ↦ hlim_entry k
  have hden_ne : u i₀ * ∑ k : Fin n, v k ≠ 0 :=
    mul_ne_zero hu_pos.ne' hv_sum_pos.ne'
  have hquot :
      Tendsto
        (fun t : ℕ ↦
          (r⁻¹ ^ t * (meanMatrixMA n m p α ^ t) i₀ j) /
            (r⁻¹ ^ t * ∑ k : Fin n, (meanMatrixMA n m p α ^ t) i₀ k))
        atTop (𝓝 ((u i₀ * v j) / (u i₀ * ∑ k : Fin n, v k))) :=
    (hlim_entry j).div hlim_sum hden_ne
  have hfn_eq :
      (fun t : ℕ ↦
        (r⁻¹ ^ t * (meanMatrixMA n m p α ^ t) i₀ j) /
          (r⁻¹ ^ t * ∑ k : Fin n, (meanMatrixMA n m p α ^ t) i₀ k)) =
      (fun t : ℕ ↦
        ((meanMatrixMA n m p α ^ t) i₀ j) /
          (∑ k : Fin n, (meanMatrixMA n m p α ^ t) i₀ k)) := by
    ext t
    exact mul_div_mul_left _ _ (pow_ne_zero t (inv_ne_zero hr.ne'))
  have hlim_val : (u i₀ * v j) / (u i₀ * ∑ k : Fin n, v k) = stableAgeDist n m p α j := by
    rw [mul_div_mul_left _ _ hu_pos.ne']
    have hv_norm : (fun k : Fin n ↦ v k / ∑ l : Fin n, v l) = stableAgeDist n m p α := by
      refine stableAgeDist_eq_of_vecMul hm hmn hp₀ hp₁ hα ?_ ?_
      · ext k
        simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
        simp_rw [div_eq_mul_inv, mul_right_comm _ (∑ l : Fin n, v l)⁻¹]
        rw [← Finset.sum_mul]
        have hk := congrFun hvM k
        simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
        rw [hk]
        ring
      · simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hv_sum_pos.ne'
    exact congrFun hv_norm j
  rw [hfn_eq, hlim_val] at hquot
  exact hquot

end StableDistribution

/-! ### 2. Average Biological Age Across the Stable Population -/

section AverageBiologicalAge

/-- Average biological age `a = ∑_{i=1}^{n-1} i v_i` across a cell population exhibiting the
stable biological age distribution `v = stableAgeDist n m p α` (Section `\ref{PAA}`). -/
noncomputable def avgBiologicalAge (n m : ℕ) (p : I) (α : ℝ) : ℝ :=
  ∑ j : Fin n, (j.1 : ℝ) * stableAgeDist n m p α j

theorem avgBiologicalAge_def (n m : ℕ) (p : I) (α : ℝ) :
    avgBiologicalAge n m p α = ∑ j : Fin n, (j.1 : ℝ) * stableAgeDist n m p α j :=
  rfl

/-- Equivalence between `avgBiologicalAge` and the `1`-indexed sum `∑ i ∈ Icc 1 (n - 1), i * v_i`
written in Section `\ref{PAA}` of `arXiv:2402.07111`. -/
theorem avgBiologicalAge_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (p : I) (α : ℝ) :
    avgBiologicalAge n m p α =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (j : ℝ) * if h : j < n then stableAgeDist n m p α ⟨j, h⟩ else 0 := by
  rw [avgBiologicalAge_def]
  trans (∑ j : Fin n, (j.1 : ℝ) * if h : j.1 < n then stableAgeDist n m p α ⟨j.1, h⟩ else 0)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.2]
  · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      (k : ℝ) * if h : k < n then stableAgeDist n m p α ⟨k, h⟩ else 0)]
    have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 (n - 1) := by simp
    rw [hrange, Finset.sum_insert h0]
    simp only [Nat.cast_zero, zero_mul, zero_add]

/-- In the non-degenerate regime `0 < m < n`, `0 < p < 1`, `0 < α`, the average biological age
is strictly positive (`0 < a`). -/
theorem avgBiologicalAge_pos {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    0 < avgBiologicalAge n m p α := by
  have hn2 : 2 ≤ n := by omega
  let j₁ : Fin n := ⟨1, by omega⟩
  rw [avgBiologicalAge_def]
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (Nat.cast_nonneg j.1) (stableAgeDist_nonneg hm hmn hp₀ hp₁ hα j))
    ⟨j₁, Finset.mem_univ j₁,
      mul_pos (show (0 : ℝ) < (j₁.1 : ℝ) by simp [j₁])
        (stableAgeDist_pos hm hmn hp₀ hp₁ hα j₁)⟩

/-- In the non-degenerate regime `0 < m < n`, `0 < p < 1`, `0 < α`, the average biological age
is strictly less than the maximum non-senescent age `n - 1`. -/
theorem avgBiologicalAge_lt {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    avgBiologicalAge n m p α < (n - 1 : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  let j₀ : Fin n := ⟨0, by omega⟩
  rw [avgBiologicalAge_def]
  have hlt :
      (∑ j : Fin n, (j.1 : ℝ) * stableAgeDist n m p α j) <
        ∑ j : Fin n, (n - 1 : ℝ) * stableAgeDist n m p α j := by
    refine Finset.sum_lt_sum ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · intro j _
      have hjle : (j.1 : ℝ) ≤ (n - 1 : ℝ) := by
        have h1 : ((j.1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show j.1 ≤ n - 1 by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
      exact mul_le_mul_of_nonneg_right hjle (stableAgeDist_nonneg hm hmn hp₀ hp₁ hα j)
    · have h0lt : (0 : ℝ) < (n - 1 : ℝ) := by
        have h1 : ((1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n - 1 by omega)
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
        linarith
      simpa [j₀] using mul_pos h0lt (stableAgeDist_pos hm hmn hp₀ hp₁ hα j₀)
  rwa [← Finset.mul_sum, sum_stableAgeDist hm hmn hp₀ hp₁ hα, mul_one] at hlt

/-- Symmetry of the average biological age around `p = 1/2`. -/
theorem avgBiologicalAge_symm_prob {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    avgBiologicalAge n m (unitInterval.symm p) α = avgBiologicalAge n m p α := by
  rw [avgBiologicalAge_def, avgBiologicalAge_def, stableAgeDist_symm_prob hm hmn hp₀ hp₁ hα]

/-- Moment identity relating the Perron growth rate `r`, the average biological age `a`, and the
surviving types `i < n - m`: `r * a = ∑_{i < n - m} v_i * (i + m)`. -/
theorem perronRateMA_mul_avgBiologicalAge {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    perronRateMA n m p α * avgBiologicalAge n m p α =
      ∑ i : Fin (n - m),
        stableAgeDist n m p α (Fin.castLE (Nat.sub_le n m) i) * ((i.1 + m : ℕ) : ℝ) := by
  let v := stableAgeDist n m p α
  have hvM := stableAgeDist_vecMul hm hmn hp₀ hp₁ hα
  have hrow_age (i : Fin (n - m)) :
      (∑ j : Fin n, meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j * (j.1 : ℝ)) =
        ((i.1 + m : ℕ) : ℝ) := by
    have hi_lt : (Fin.castLE (Nat.sub_le n m) i).1 < n - m := i.2
    have him_lt : i.1 + m < n := by omega
    simp_rw [meanMatrixMA_of_lt p hα.le hi_lt, Fin.val_castLE, add_mul, Finset.sum_add_distrib]
    have h1 :
        ∑ j : Fin n,
          (if j.1 = i.1 + m then (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α else 0) * (j.1 : ℝ) =
          (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α * ((i.1 + m : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single ⟨i.1 + m, him_lt⟩]
      · simp
      · intro j _ hj; exact mul_eq_zero_of_left (ite_eq_right fun h ↦ hj (Fin.ext h)) _
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hbw_age (q : ℝ) :
        ∑ j : Fin n, binomWeight (i.1 + m) j.1 q * (j.1 : ℝ) = ((i.1 + m : ℕ) : ℝ) * q := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ binomWeight (i.1 + m) k q * (k : ℝ)),
        ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt him_lt))]
      · simp_rw [mul_comm (binomWeight _ _ _)]
        exact sum_mul_binomWeight (i.1 + m) q
      · intro j _ hj
        have hgt : i.1 + m < j := by simp only [Finset.mem_range, not_lt] at hj; omega
        rw [binomWeight_of_gt hgt, zero_mul]
    have h2 :
        ∑ j : Fin n,
          (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) *
            (binomWeight (i.1 + m) j.1 (p : ℝ) + binomWeight (i.1 + m) j.1 (1 - (p : ℝ))) *
            (j.1 : ℝ) =
          (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) * ((i.1 + m : ℕ) : ℝ) := by
      have hfactor :
          ∑ j : Fin n,
            (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) *
              (binomWeight (i.1 + m) j.1 (p : ℝ) + binomWeight (i.1 + m) j.1 (1 - (p : ℝ))) *
              (j.1 : ℝ) =
            (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) *
              ((∑ j : Fin n, binomWeight (i.1 + m) j.1 (p : ℝ) * (j.1 : ℝ)) +
               (∑ j : Fin n, binomWeight (i.1 + m) j.1 (1 - (p : ℝ)) * (j.1 : ℝ))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hfactor, hbw_age, hbw_age]
      ring
    rw [h1, h2]
    ring
  calc
    perronRateMA n m p α * avgBiologicalAge n m p α
      = ∑ j : Fin n, (j.1 : ℝ) * (perronRateMA n m p α * v j) := by
          rw [avgBiologicalAge_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin n, (j.1 : ℝ) * (v ᵥ* meanMatrixMA n m p α) j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := congrFun hvM j
          simp only [Pi.smul_apply, smul_eq_mul] at hj
          rw [hj]
    _ = ∑ j : Fin n, ∑ i : Fin n, v i * meanMatrixMA n m p α i j * (j.1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, v i * ∑ j : Fin n, meanMatrixMA n m p α i j * (j.1 : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin (n - m),
          v (Fin.castLE (Nat.sub_le n m) i) *
            ∑ j : Fin n, meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j * (j.1 : ℝ) := by
          rw [← Equiv.sum_comp (splitFinEquiv n m hmn.le), Fintype.sum_sum_type]
          have hbot :
              ∑ i : Fin m, v (splitFinEquiv n m hmn.le (.inr i)) *
                ∑ j : Fin n,
                  meanMatrixMA n m p α (splitFinEquiv n m hmn.le (.inr i)) j * (j.1 : ℝ) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              have hzero :
                  (∑ j : Fin n,
                    meanMatrixMA n m p α (splitFinEquiv n m hmn.le (.inr i)) j * (j.1 : ℝ)) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by rw [meanMatrixMA_of_ge p hα.le (by simp), zero_mul]
              rw [hzero, mul_zero]
          rw [hbot, add_zero]
          rfl
    _ = ∑ i : Fin (n - m),
          stableAgeDist n m p α (Fin.castLE (Nat.sub_le n m) i) * ((i.1 + m : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hrow_age i]

/-- Convergence of the normalized expected population biological age along the multitype
Galton–Watson process `gwProcess` started from a single cell of non-absorbing age `i < n - m`. -/
theorem tendsto_expectedPopulationAge {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) (i : Fin (n - m)) :
    Tendsto
      (fun t : ℕ ↦
        (∑ j : Fin n, (j.1 : ℝ) *
          ∫ ω, (gwProcess n (Pi.single (Fin.castLE (Nat.sub_le n m) i) 1) t ω j : ℝ)
            ∂(gwMeasure n (PMF.pure m) p (divProbMAUnit n α))) /
        (∑ j : Fin n,
          ∫ ω, (gwProcess n (Pi.single (Fin.castLE (Nat.sub_le n m) i) 1) t ω j : ℝ)
            ∂(gwMeasure n (PMF.pure m) p (divProbMAUnit n α))))
      atTop (𝓝 (avgBiologicalAge n m p α)) := by
  let i₀ : Fin n := Fin.castLE (Nat.sub_le n m) i
  have hsingle (t : ℕ) (j : Fin n) :
      (∫ ω, (gwProcess n (Pi.single i₀ 1) t ω j : ℝ)
        ∂(gwMeasure n (PMF.pure m) p (divProbMAUnit n α))) =
      (meanMatrixMA n m p α ^ t) i₀ j := by
    rw [expectedPopulationSize_eq_pow, ← meanMatrixMA_def]
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hrew :
      (fun t : ℕ ↦
        (∑ j : Fin n, (j.1 : ℝ) *
          ∫ ω, (gwProcess n (Pi.single i₀ 1) t ω j : ℝ)
            ∂(gwMeasure n (PMF.pure m) p (divProbMAUnit n α))) /
        (∑ j : Fin n,
          ∫ ω, (gwProcess n (Pi.single i₀ 1) t ω j : ℝ)
            ∂(gwMeasure n (PMF.pure m) p (divProbMAUnit n α)))) =
      (fun t : ℕ ↦
        ∑ j : Fin n, (j.1 : ℝ) *
          (((meanMatrixMA n m p α ^ t) i₀ j) /
            (∑ k : Fin n, (meanMatrixMA n m p α ^ t) i₀ k))) := by
    ext t
    simp_rw [hsingle t, Finset.sum_div, mul_div_assoc]
  rw [hrew, avgBiologicalAge_def]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  exact tendsto_const_nhds.mul (tendsto_stableAgeDist hm hmn hp₀ hp₁ hα i j)

end AverageBiologicalAge

/-! ### 3. Exact Closed-Form Formula and Monotonicity for `(n, m) = (2, 1)` -/

section TwoStateExact

private lemma meanMatrixMA_two_one (p : I) {α : ℝ} (hα : 0 < α) :
    meanMatrixMA 2 1 p α =
      Matrix.of ![![1 - (1 / 2 : ℝ) ^ α, 1], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · rw [meanMatrixMA_of_lt p hα.le (by decide)]
    simp [binomWeight_of_le]
  · rw [meanMatrixMA_of_lt p hα.le (by decide)]
    simp [binomWeight_of_le]
  · rw [meanMatrixMA_of_ge p hα.le (by decide)]
    simp
  · rw [meanMatrixMA_of_ge p hα.le (by decide)]
    simp

/-- Exact Perron growth rate `r(α) = 1 - (1 / 2)^α` in the `(n, m) = (2, 1)` case. -/
theorem perronRateMA_two_one {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {α : ℝ} (hα : 0 < α) :
    perronRateMA 2 1 p α = 1 - (1 / 2 : ℝ) ^ α := by
  have hirr := hatMeanMatrixMA_isIrreducible (n := 2) (m := 1) (by decide) (by decide) hp₀ hp₁ hα
  have h12_pos : 0 < 1 - (1 / 2 : ℝ) ^ α :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  have heig : hatMeanMatrixMA 2 1 p α *ᵥ ![1] = (1 - (1 / 2 : ℝ) ^ α) • ![1] := by
    ext i
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, hatMeanMatrixMA_apply]
    rw [meanMatrixMA_two_one p hα]
    simp
  rw [perronRateMA_def]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr h12_pos.le
    (fun i ↦ by fin_cases i; exact zero_lt_one) heig

/-- Exact stable biological age distribution for `(n, m) = (2, 1)`:
`v₀ = (1 - 2^{-α}) / (2 - 2^{-α})` and `v₁ = 1 / (2 - 2^{-α})`. -/
theorem stableAgeDist_two_one {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {α : ℝ} (hα : 0 < α) :
    stableAgeDist 2 1 p α =
      ![(1 - (1 / 2 : ℝ) ^ α) / (2 - (1 / 2 : ℝ) ^ α), 1 / (2 - (1 / 2 : ℝ) ^ α)] := by
  have h12_lt : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hden_ne : 2 - (1 / 2 : ℝ) ^ α ≠ 0 := by linarith
  symm
  refine stableAgeDist_eq_of_vecMul (by decide) (by decide) hp₀ hp₁ hα ?_ ?_
  · rw [meanMatrixMA_two_one p hα, perronRateMA_two_one hp₀ hp₁ hα]
    ext j
    fin_cases j
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      field_simp [hden_ne]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      field_simp [hden_ne]
  · simp [Fin.sum_univ_two]
    field_simp [hden_ne]
    ring

/-- Exact closed-form average biological age `a(α) = 1 / (2 - (1 / 2)^α)` for `(n, m) = (2, 1)`. -/
theorem avgBiologicalAge_two_one {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {α : ℝ} (hα : 0 < α) :
    avgBiologicalAge 2 1 p α = 1 / (2 - (1 / 2 : ℝ) ^ α) := by
  rw [avgBiologicalAge_def, stableAgeDist_two_one hp₀ hp₁ hα]
  simp [Fin.sum_univ_two]

/-- For `(n, m) = (2, 1)` and any `0 < p < 1`, the average biological age `a(α)` is strictly
decreasing in `α`: `a(α + ε) < a(α)` for all `α > 0` and `ε > 0`. -/
theorem avgBiologicalAge_two_one_strictAnti {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    avgBiologicalAge 2 1 p (α + ε) < avgBiologicalAge 2 1 p α := by
  have hα' : 0 < α + ε := by linarith
  rw [avgBiologicalAge_two_one hp₀ hp₁ hα', avgBiologicalAge_two_one hp₀ hp₁ hα]
  have hpow_lt : (1 / 2 : ℝ) ^ (α + ε) < (1 / 2 : ℝ) ^ α :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
  have hpow_lt1 : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hden_pos : 0 < 2 - (1 / 2 : ℝ) ^ α := by linarith
  exact one_div_lt_one_div_of_lt hden_pos (by linarith)

end TwoStateExact

/-! ### 4. Counterexample Disproving Proposition `\ref{aou}` in General -/

section PropAouCounterexample

private noncomputable def fiveOneHalfMatrix (α : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let q1 : ℝ := (1 / 5 : ℝ) ^ α
  let q2 : ℝ := (2 / 5 : ℝ) ^ α
  let q3 : ℝ := (3 / 5 : ℝ) ^ α
  let q4 : ℝ := (4 / 5 : ℝ) ^ α
  Matrix.of
    ![ ![1 - q1, 1 - q1 + q1, 0, 0, 0],
       ![(1 / 2) * (1 - q2), 1 - q2, (1 / 2) * (1 - q2) + q2, 0, 0],
       ![(1 / 4) * (1 - q3), (3 / 4) * (1 - q3), (3 / 4) * (1 - q3),
         (1 / 4) * (1 - q3) + q3, 0],
       ![(1 / 8) * (1 - q4), (1 / 2) * (1 - q4), (3 / 4) * (1 - q4),
         (1 / 2) * (1 - q4), (1 / 8) * (1 - q4) + q4],
       ![0, 0, 0, 0, 0] ]

private lemma meanMatrixMA_five_one_half (α : ℕ) :
    meanMatrixMA 5 1 ⟨1 / 2, by constructor <;> norm_num⟩ (α : ℝ) = fiveOneHalfMatrix α := by
  let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
  change meanMatrixMA 5 1 pHalf (α : ℝ) = fiveOneHalfMatrix α
  have hp : (pHalf : ℝ) = 1 / 2 := rfl
  have hα : (0 : ℝ) ≤ (α : ℝ) := Nat.cast_nonneg α
  have hrpow (x : ℝ) : x ^ (α : ℝ) = x ^ α := Real.rpow_natCast x α
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | (rw [meanMatrixMA_of_ge pHalf hα (by decide)]; simp [fiveOneHalfMatrix])
    | (rw [meanMatrixMA_of_lt pHalf hα (by decide)]
       norm_num [fiveOneHalfMatrix, hp, hrpow, Matrix.of_apply, binomWeight_of_le, Nat.choose]
       first | done | ring)

private lemma perronRateMA_five_one_half_between {α : ℕ} (hα : 1 ≤ α)
    (w0 w1 w2 w3 : ℝ) (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    {rlo rhi : ℝ}
    (hlo0 : rlo * w0 ≤ (w0 * (1 - (1 / 5 : ℝ) ^ α) + w1 * ((1 / 2) * (1 - (2 / 5 : ℝ) ^ α)) +
      w2 * ((1 / 4) * (1 - (3 / 5 : ℝ) ^ α)) + w3 * ((1 / 8) * (1 - (4 / 5 : ℝ) ^ α))))
    (hlo1 : rlo * w1 ≤ (w0 * (1 - (1 / 5 : ℝ) ^ α + (1 / 5 : ℝ) ^ α) + w1 * (1 - (2 / 5 : ℝ) ^ α) +
      w2 * ((3 / 4) * (1 - (3 / 5 : ℝ) ^ α)) + w3 * ((1 / 2) * (1 - (4 / 5 : ℝ) ^ α))))
    (hlo2 : rlo * w2 ≤ (w1 * ((1 / 2) * (1 - (2 / 5 : ℝ) ^ α) + (2 / 5 : ℝ) ^ α) +
      w2 * ((3 / 4) * (1 - (3 / 5 : ℝ) ^ α)) + w3 * ((3 / 4) * (1 - (4 / 5 : ℝ) ^ α))))
    (hlo3 : rlo * w3 ≤ (w2 * ((1 / 4) * (1 - (3 / 5 : ℝ) ^ α) + (3 / 5 : ℝ) ^ α) +
      w3 * ((1 / 2) * (1 - (4 / 5 : ℝ) ^ α))))
    (hhi0 : (w0 * (1 - (1 / 5 : ℝ) ^ α) + w1 * ((1 / 2) * (1 - (2 / 5 : ℝ) ^ α)) +
      w2 * ((1 / 4) * (1 - (3 / 5 : ℝ) ^ α)) + w3 * ((1 / 8) * (1 - (4 / 5 : ℝ) ^ α))) ≤ rhi * w0)
    (hhi1 : (w0 * (1 - (1 / 5 : ℝ) ^ α + (1 / 5 : ℝ) ^ α) + w1 * (1 - (2 / 5 : ℝ) ^ α) +
      w2 * ((3 / 4) * (1 - (3 / 5 : ℝ) ^ α)) + w3 * ((1 / 2) * (1 - (4 / 5 : ℝ) ^ α))) ≤ rhi * w1)
    (hhi2 : (w1 * ((1 / 2) * (1 - (2 / 5 : ℝ) ^ α) + (2 / 5 : ℝ) ^ α) +
      w2 * ((3 / 4) * (1 - (3 / 5 : ℝ) ^ α)) + w3 * ((3 / 4) * (1 - (4 / 5 : ℝ) ^ α))) ≤ rhi * w2)
    (hhi3 : (w2 * ((1 / 4) * (1 - (3 / 5 : ℝ) ^ α) + (3 / 5 : ℝ) ^ α) +
      w3 * ((1 / 2) * (1 - (4 / 5 : ℝ) ^ α))) ≤ rhi * w3) :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    rlo ≤ perronRateMA 5 1 pHalf (α : ℝ) ∧ perronRateMA 5 1 pHalf (α : ℝ) ≤ rhi := by
  intro pHalf
  have hp₀ : 0 < (pHalf : ℝ) := show (0 : ℝ) < 1 / 2 by norm_num
  have hp₁ : (pHalf : ℝ) < 1 := show (1 / 2 : ℝ) < 1 by norm_num
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hirr := hatMeanMatrixMA_isIrreducible (n := 5) (m := 1) (by decide) (by decide)
    hp₀ hp₁ hα_pos
  let w : Fin 4 → ℝ := ![w0, w1, w2, w3]
  have hw_pos : ∀ j : Fin 4, 0 < w j := fun j ↦ by
    fin_cases j <;> simp [w, hw0, hw1, hw2, hw3]
  have hM : meanMatrixMA 5 1 pHalf (α : ℝ) = fiveOneHalfMatrix α := by
    simpa [pHalf] using meanMatrixMA_five_one_half α
  have hvecMul : ∀ j : Fin 4,
      (w ᵥ* hatMeanMatrixMA 5 1 pHalf (α : ℝ)) j =
        match j with
        | ⟨0, _⟩ => w0 * (1 - (1 / 5 : ℝ) ^ α) + w1 * ((1 / 2) * (1 - (2 / 5 : ℝ) ^ α)) +
            w2 * ((1 / 4) * (1 - (3 / 5 : ℝ) ^ α)) + w3 * ((1 / 8) * (1 - (4 / 5 : ℝ) ^ α))
        | ⟨1, _⟩ => w0 * (1 - (1 / 5 : ℝ) ^ α + (1 / 5 : ℝ) ^ α) +
            w1 * (1 - (2 / 5 : ℝ) ^ α) +
            w2 * ((3 / 4) * (1 - (3 / 5 : ℝ) ^ α)) + w3 * ((1 / 2) * (1 - (4 / 5 : ℝ) ^ α))
        | ⟨2, _⟩ => w1 * ((1 / 2) * (1 - (2 / 5 : ℝ) ^ α) + (2 / 5 : ℝ) ^ α) +
            w2 * ((3 / 4) * (1 - (3 / 5 : ℝ) ^ α)) + w3 * ((3 / 4) * (1 - (4 / 5 : ℝ) ^ α))
        | ⟨3, _⟩ => w2 * ((1 / 4) * (1 - (3 / 5 : ℝ) ^ α) + (3 / 5 : ℝ) ^ α) +
            w3 * ((1 / 2) * (1 - (4 / 5 : ℝ) ^ α)) := by
    intro j
    fin_cases j <;>
      · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, hatMeanMatrixMA_apply]
        rw [hM]
        simp [Fin.castLE, fiveOneHalfMatrix, w]
  refine ⟨?_, ?_⟩
  · rw [perronRateMA_def]
    refine le_trans ?_ (hirr.inf'_div_vecMul_le_perronRoot hw_pos)
    rw [Finset.le_inf'_iff]
    intro j _
    rw [le_div_iff₀ (hw_pos j)]
    fin_cases j
    · rw [hvecMul ⟨0, by decide⟩]; exact hlo0
    · rw [hvecMul ⟨1, by decide⟩]; exact hlo1
    · rw [hvecMul ⟨2, by decide⟩]; exact hlo2
    · rw [hvecMul ⟨3, by decide⟩]; exact hlo3
  · rw [perronRateMA_def]
    refine le_trans (hirr.perronRoot_le_sup'_div_vecMul hw_pos) ?_
    rw [Finset.sup'_le_iff]
    intro j _
    rw [div_le_iff₀ (hw_pos j)]
    fin_cases j
    · rw [hvecMul ⟨0, by decide⟩]; exact hhi0
    · rw [hvecMul ⟨1, by decide⟩]; exact hhi1
    · rw [hvecMul ⟨2, by decide⟩]; exact hhi2
    · rw [hvecMul ⟨3, by decide⟩]; exact hhi3

private lemma avgBiologicalAge_five_one_half_thirteen_lt :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    1 < perronRateMA 5 1 pHalf 13 ∧ avgBiologicalAge 5 1 pHalf 13 < 9933 / 10000 := by
  intro pHalf
  have hp₀ : 0 < (pHalf : ℝ) := show (0 : ℝ) < 1 / 2 by norm_num
  have hp₁ : (pHalf : ℝ) < 1 := show (1 / 2 : ℝ) < 1 by norm_num
  have h13 : ((13 : ℕ) : ℝ) = 13 := by norm_num
  have hr_bnd := perronRateMA_five_one_half_between (α := 13) (by decide)
    1000000 1601028 711056 117454 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rlo := 199191 / 100000) (rhi := 199193 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h13] at hr_bnd
  refine ⟨by linarith [hr_bnd.1], ?_⟩
  let v := stableAgeDist 5 1 pHalf 13
  have hv_pos : ∀ j : Fin 5, 0 < v j :=
    stableAgeDist_pos (by decide) (by decide) hp₀ hp₁ (by norm_num)
  have hv_sum : v 0 + v 1 + v 2 + v 3 + v 4 = 1 := by
    simpa [Fin.sum_univ_five] using
      sum_stableAgeDist (n := 5) (m := 1) (p := pHalf) (by decide) (by decide) hp₀ hp₁ (by norm_num)
  have hvM := stableAgeDist_vecMul (n := 5) (m := 1) (p := pHalf) (α := 13)
    (by decide) (by decide) hp₀ hp₁ (by norm_num)
  have hM := meanMatrixMA_five_one_half 13
  rw [h13] at hM
  have heq1 : (v ᵥ* meanMatrixMA 5 1 pHalf 13) 1 = perronRateMA 5 1 pHalf 13 * v 1 := by
    simpa using congrFun hvM 1
  have heq2 : (v ᵥ* meanMatrixMA 5 1 pHalf 13) 2 = perronRateMA 5 1 pHalf 13 * v 2 := by
    simpa using congrFun hvM 2
  have heq3 : (v ᵥ* meanMatrixMA 5 1 pHalf 13) 3 = perronRateMA 5 1 pHalf 13 * v 3 := by
    simpa using congrFun hvM 3
  have heq4 : (v ᵥ* meanMatrixMA 5 1 pHalf 13) 4 = perronRateMA 5 1 pHalf 13 * v 4 := by
    simpa using congrFun hvM 4
  rw [hM] at heq1 heq2 heq3 heq4
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_five, fiveOneHalfMatrix] at heq1 heq2 heq3 heq4
  norm_num [Matrix.of_apply] at heq1 heq2 heq3 heq4
  have hv0 := hv_pos 0; have hv1 := hv_pos 1; have hv2 := hv_pos 2
  have hv3 := hv_pos 3; have hv4 := hv_pos 4
  have hr1 : 199191 / 100000 ≤ perronRateMA 5 1 pHalf 13 := hr_bnd.1
  have hr2 : perronRateMA 5 1 pHalf 13 ≤ 199193 / 100000 := hr_bnd.2
  have hv3_lo : 16518 / 100000 * v 2 ≤ v 3 := by nlinarith only [heq3, hr1, hr2, hv2, hv3]
  have hv3_hi : v 3 ≤ 16519 / 100000 * v 2 := by nlinarith only [heq3, hr1, hr2, hv2, hv3]
  have hv2_lo : 44411 / 100000 * v 1 ≤ v 2 := by
    nlinarith only [heq2, hr1, hr2, hv1, hv2, hv3, hv3_lo, hv3_hi]
  have hv2_hi : v 2 ≤ 44413 / 100000 * v 1 := by
    nlinarith only [heq2, hr1, hr2, hv1, hv2, hv3, hv3_lo, hv3_hi]
  have hv1_lo : 160095 / 100000 * v 0 ≤ v 1 := by
    nlinarith only [heq1, hr1, hr2, hv0, hv1, hv2, hv3, hv2_lo, hv2_hi, hv3_lo, hv3_hi]
  have hv1_hi : v 1 ≤ 160106 / 100000 * v 0 := by
    nlinarith only [heq1, hr1, hr2, hv0, hv1, hv2, hv3, hv2_lo, hv2_hi, hv3_lo, hv3_hi]
  have hv4_lo : 1020 / 100000 * v 0 ≤ v 4 := by
    nlinarith only [heq4, hr1, hr2, hv3, hv4, hv3_lo, hv3_hi, hv2_lo, hv2_hi, hv1_lo, hv1_hi]
  have hv4_hi : v 4 ≤ 1021 / 100000 * v 0 := by
    nlinarith only [heq4, hr1, hr2, hv3, hv4, hv3_lo, hv3_hi, hv2_lo, hv2_hi, hv1_lo, hv1_hi]
  have hage : avgBiologicalAge 5 1 pHalf 13 = v 1 + 2 * v 2 + 3 * v 3 + 4 * v 4 := by
    rw [avgBiologicalAge_def, Fin.sum_univ_five]
    norm_num [v]
  rw [hage]
  linarith only [hv_sum, hv0, hv1_lo, hv1_hi, hv2_lo, hv2_hi, hv3_lo, hv3_hi, hv4_lo, hv4_hi]

private lemma avgBiologicalAge_five_one_half_fifty_gt :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    1 < perronRateMA 5 1 pHalf 50 ∧ 99333 / 100000 < avgBiologicalAge 5 1 pHalf 50 := by
  intro pHalf
  have hp₀ : 0 < (pHalf : ℝ) := show (0 : ℝ) < 1 / 2 by norm_num
  have hp₁ : (pHalf : ℝ) < 1 := show (1 / 2 : ℝ) < 1 by norm_num
  have h50 : ((50 : ℕ) : ℝ) = 50 := by norm_num
  have hr_bnd := perronRateMA_five_one_half_between (α := 50) (by decide)
    1000000 1603552 715686 119627 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rlo := 199565 / 100000) (rhi := 199566 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h50] at hr_bnd
  refine ⟨by linarith [hr_bnd.1], ?_⟩
  let v := stableAgeDist 5 1 pHalf 50
  have hv_pos : ∀ j : Fin 5, 0 < v j :=
    stableAgeDist_pos (by decide) (by decide) hp₀ hp₁ (by norm_num)
  have hv_sum : v 0 + v 1 + v 2 + v 3 + v 4 = 1 := by
    simpa [Fin.sum_univ_five] using
      sum_stableAgeDist (n := 5) (m := 1) (p := pHalf) (by decide) (by decide) hp₀ hp₁ (by norm_num)
  have hvM := stableAgeDist_vecMul (n := 5) (m := 1) (p := pHalf) (α := 50)
    (by decide) (by decide) hp₀ hp₁ (by norm_num)
  have hM := meanMatrixMA_five_one_half 50
  rw [h50] at hM
  have heq1 : (v ᵥ* meanMatrixMA 5 1 pHalf 50) 1 = perronRateMA 5 1 pHalf 50 * v 1 := by
    simpa using congrFun hvM 1
  have heq2 : (v ᵥ* meanMatrixMA 5 1 pHalf 50) 2 = perronRateMA 5 1 pHalf 50 * v 2 := by
    simpa using congrFun hvM 2
  have heq3 : (v ᵥ* meanMatrixMA 5 1 pHalf 50) 3 = perronRateMA 5 1 pHalf 50 * v 3 := by
    simpa using congrFun hvM 3
  have heq4 : (v ᵥ* meanMatrixMA 5 1 pHalf 50) 4 = perronRateMA 5 1 pHalf 50 * v 4 := by
    simpa using congrFun hvM 4
  rw [hM] at heq1 heq2 heq3 heq4
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_five, fiveOneHalfMatrix] at heq1 heq2 heq3 heq4
  norm_num [Matrix.of_apply] at heq1 heq2 heq3 heq4
  have hv0 := hv_pos 0; have hv1 := hv_pos 1; have hv2 := hv_pos 2
  have hv3 := hv_pos 3; have hv4 := hv_pos 4
  have hr1 : 199565 / 100000 ≤ perronRateMA 5 1 pHalf 50 := hr_bnd.1
  have hr2 : perronRateMA 5 1 pHalf 50 ≤ 199566 / 100000 := hr_bnd.2
  have hv3_lo : 16714 / 100000 * v 2 ≤ v 3 := by nlinarith only [heq3, hr1, hr2, hv2, hv3]
  have hv3_hi : v 3 ≤ 16716 / 100000 * v 2 := by nlinarith only [heq3, hr1, hr2, hv2, hv3]
  have hv2_lo : 44630 / 100000 * v 1 ≤ v 2 := by
    nlinarith only [heq2, hr1, hr2, hv1, hv2, hv3, hv3_lo, hv3_hi]
  have hv2_hi : v 2 ≤ 44632 / 100000 * v 1 := by
    nlinarith only [heq2, hr1, hr2, hv1, hv2, hv3, hv3_lo, hv3_hi]
  have hv1_lo : 160349 / 100000 * v 0 ≤ v 1 := by
    nlinarith only [heq1, hr1, hr2, hv0, hv1, hv2, hv3, hv2_lo, hv2_hi, hv3_lo, hv3_hi]
  have hv1_hi : v 1 ≤ 160358 / 100000 * v 0 := by
    nlinarith only [heq1, hr1, hr2, hv0, hv1, hv2, hv3, hv2_lo, hv2_hi, hv3_lo, hv3_hi]
  have hv4_lo : 749 / 100000 * v 0 ≤ v 4 := by
    nlinarith only [heq4, hr1, hr2, hv3, hv4, hv3_lo, hv3_hi, hv2_lo, hv2_hi, hv1_lo, hv1_hi]
  have hv4_hi : v 4 ≤ 750 / 100000 * v 0 := by
    nlinarith only [heq4, hr1, hr2, hv3, hv4, hv3_lo, hv3_hi, hv2_lo, hv2_hi, hv1_lo, hv1_hi]
  have hage : avgBiologicalAge 5 1 pHalf 50 = v 1 + 2 * v 2 + 3 * v 3 + 4 * v 4 := by
    rw [avgBiologicalAge_def, Fin.sum_univ_five]
    norm_num [v]
  rw [hage]
  linarith only [hv_sum, hv0, hv1_lo, hv1_hi, hv2_lo, hv2_hi, hv3_lo, hv3_hi, hv4_lo, hv4_hi]

/-- **Counterexample to Proposition `\ref{aou}`**: for `(n, m, p) = (5, 1, 1/2)` (in the
supercritical regime `r > 1` at both `α = 13` and `α + ε = 50` with `ε = 37 > 0`),
`avgBiologicalAge 5 1 pHalf 13 < 9933 / 10000 < 99333 / 100000 < avgBiologicalAge 5 1 pHalf 50`,
refuting the claim that `a(α) > a(α + ε)` for all `α > 0` and `ε > 0`. -/
theorem counterexample_prop_aou :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    1 < perronRateMA 5 1 pHalf 13 ∧
      1 < perronRateMA 5 1 pHalf 50 ∧
      avgBiologicalAge 5 1 pHalf 13 < 9933 / 10000 ∧
      99333 / 100000 < avgBiologicalAge 5 1 pHalf 50 ∧
      avgBiologicalAge 5 1 pHalf 13 < avgBiologicalAge 5 1 pHalf 50 := by
  intro pHalf
  obtain ⟨hr13, ha13⟩ := avgBiologicalAge_five_one_half_thirteen_lt
  obtain ⟨hr50, ha50⟩ := avgBiologicalAge_five_one_half_fifty_gt
  exact ⟨hr13, hr50, ha13, ha50, by linarith⟩

end PropAouCounterexample

end Papers.arxiv_2402_07111
