module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yinjun Wang, Haixiang Lan, and Yinyu Ye, "A Tuning-Free Primal-Dual Splitting Algorithm for
Large-Scale Semidefinite Programming", arXiv:2402.00311, https://arxiv.org/abs/2402.00311.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_00311.Convergence

/-!
# Adaptive PDHG Variants (B-PDR, A-LV, Linesearch) and Convergence (Theorem 2.2)

Formalization of the adaptive PDHG baseline algorithms and unified convergence analysis from
Section 2.2 and Appendix A.2 of Wang, Lan, and Ye,
*A Tuning-Free Primal-Dual Splitting Algorithm for Large-Scale Semidefinite Programming*
(`arXiv:2402.00311`):

1. **Geometric-damping step-size convergence**: `adaptive_damping_stepsize_bounds` proves uniform
   positivity and upper boundedness $\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$ ($0 <
   \alpha_{\min}$) and summable step variation $\sum_k \lvert \alpha_{k+1} - \alpha_k \rvert <
   \infty$ via `Real.exp` estimates from $\epsilon_k = \epsilon_0 \eta^k$.
2. **Balancing Primal and Dual Residuals (`bpdrIter`, `bpdrSeq`)**: Goldstein–Esser–Bresson
   adaptive primal-dual residual balancing.
3. **Aligning Local Variation of Gradient Directions (`alvIter`, `alvSeq`)**: cosine-alignment
   adaptive step rule supporting both primal residual formulas $p^{k+1}$ from Section 2.2.
4. **Unified convergence (`theorem_pdhg4sdp_bpdr`, `theorem_pdhg4sdp_alv`,
   `theorem_pdhg4sdp_balancing`)**: convergence of both B-PDR and A-LV to KKT pairs deduced from
   `theorem_pdhg4sdp`.
5. **Malitsky–Pock Linesearch (`lsTrialY`, `lsBacktrackStep`, `lsStep`)**: backtracking
   linesearch operator and finite termination guarantee `lsBacktrack_terminates`.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `Papers.arxiv_2402_00311`:

- `adaptive_damping_stepsize_bounds`.
- `bpdrNextParams`, `bpdrIter`, `bpdrSeq`, `bpdrAlpha`, `bpdrBeta`, `bpdrTheta`,
  `bpdrSeq_eq_pdhgSeq`, `theorem_pdhg4sdp_bpdr`.
- `alvPrimalResidual`, `alvCosine`, `alvNextParams`, `alvIter`, `alvSeq`, `alvAlpha`, `alvBeta`,
  `alvTheta`, `alvSeq_eq_pdhgSeq`, `theorem_pdhg4sdp_alv`, `theorem_pdhg4sdp_balancing`.
- `lsTrialY`, `lsAcceptCond`, `lsBacktrack_terminates`, `lsBacktrackStep`, `lsStep`, `lsSeq`.

## Source correspondence

- `Algm_Conv.tex`: Algorithm 2 (`\label{algm:pdhg_sdp_pdb}`, lines 94–116), Algorithm 3
  (`\label{algm:pdhg_sdp_aa}`, lines 118–140), Algorithm 4 (`\label{algm:pdhg_sdp_line_search}`,
  lines 142–159), and Theorem 2.2 (`\label{theorem_pdhg4sdp_balancing}`, lines 161–164).
- `Appendix.tex`: Proof of Theorem 2.2 (lines 218–238).

## Formalization Notes

- Algorithms 2 and 3 in `Algm_Conv.tex` (lines 100 and 124) print `- C` instead of `+ C` in the
  proximal update and omit `0 < α₀, 0 < β₀`; formalized here with the repaired `+ C` sign and
  explicit positivity hypotheses `0 < α₀`, `0 < β₀`. See `README.md#formalization-notes` and
  `Papers/arxiv_2402_00311/Errata.lean`.
- `Appendix.tex` (line 226) reverses the threshold inequality `k^* > k` when dividing by
  `log η < 0`; formalized here directly via explicit exponential bounds without that step.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_00311

section GeometricDamping

/-- Uniform positive bounds and summable total variation for any step-size sequence updated by
geometric-damping multiplicative/divisive factors `(1 - ε₀ η^k)⁻¹`, `1`, or `1 - ε₀ η^k`. -/
theorem adaptive_damping_stepsize_bounds {α : ℕ → ℝ} {ε₀ η : ℝ} (hα₀ : 0 < α 0)
    (hε₀ : ε₀ ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1)
    (hstep : ∀ k : ℕ,
      let ε := ε₀ * η ^ k
      α (k + 1) = α k / (1 - ε) ∨ α (k + 1) = α k ∨ α (k + 1) = α k * (1 - ε)) :
    ∃ αMin αMax : ℝ,
      0 < αMin ∧ (∀ k : ℕ, α k ∈ Set.Icc αMin αMax) ∧
        Summable (fun k : ℕ ↦ |α (k + 1) - α k|) := by
  let ε : ℕ → ℝ := fun k ↦ ε₀ * η ^ k
  let c : ℕ → ℝ := fun k ↦ ε k / (1 - ε₀)
  have h1mε₀ : 0 < 1 - ε₀ := sub_pos.mpr hε₀.2
  have h1mε₀_le : 1 - ε₀ ≤ 1 := sub_le_self _ hε₀.1.le
  have h1mη : 0 < 1 - η := sub_pos.mpr hη.2
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ mul_pos hε₀.1 (pow_pos hη.1 k)
  have hε_le : ∀ k : ℕ, ε k ≤ ε₀ := fun k ↦
    mul_le_of_le_one_right hε₀.1.le (pow_le_one₀ hη.1.le hη.2.le)
  have h1mε_ge : ∀ k : ℕ, 1 - ε₀ ≤ 1 - ε k := fun k ↦ sub_le_sub_left (hε_le k) 1
  have h1mε_pos : ∀ k : ℕ, 0 < 1 - ε k := fun k ↦ h1mε₀.trans_le (h1mε_ge k)
  have h1mε_lt : ∀ k : ℕ, 1 - ε k < 1 := fun k ↦ sub_lt_self 1 (hε_pos k)
  have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun k ↦ div_nonneg (hε_pos k).le h1mε₀.le
  have hinv_exp : ∀ k : ℕ, (1 - ε k)⁻¹ ≤ Real.exp (c k) := fun k ↦ by
    have h1 : (1 - ε k)⁻¹ = 1 + ε k / (1 - ε k) := by
      field_simp [(h1mε_pos k).ne']
      ring
    have h2 : ε k / (1 - ε k) ≤ c k :=
      div_le_div_of_nonneg_left (hε_pos k).le h1mε₀ (h1mε_ge k)
    calc (1 - ε k)⁻¹ = ε k / (1 - ε k) + 1 := by linarith
      _ ≤ c k + 1 := by linarith
      _ ≤ Real.exp (c k) := Real.add_one_le_exp (c k)
  have hexp_mul : ∀ k : ℕ, Real.exp (-c k) ≤ 1 - ε k := fun k ↦ by
    rw [Real.exp_neg]
    have h1 : 1 ≤ Real.exp (c k) * (1 - ε k) :=
      (inv_le_iff_one_le_mul₀ (h1mε_pos k)).mp (hinv_exp k)
    rw [mul_comm] at h1
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr h1
  have hbounds_sum : ∀ k : ℕ,
      α 0 * Real.exp (-(∑ i ∈ Finset.range k, c i)) ≤ α k ∧
        α k ≤ α 0 * Real.exp (∑ i ∈ Finset.range k, c i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hαk_pos : 0 < α k :=
        (mul_pos hα₀ (Real.exp_pos _)).trans_le ih.1
      have hS_add : ∑ i ∈ Finset.range (k + 1), c i =
          (∑ i ∈ Finset.range k, c i) + c k := Finset.sum_range_succ c k
      have hneg_add : -(∑ i ∈ Finset.range (k + 1), c i) =
          -(∑ i ∈ Finset.range k, c i) + -c k := by rw [hS_add]; ring
      have h_exp_ge1 : 1 ≤ Real.exp (c k) := Real.one_le_exp (hc_nn k)
      have h_exp_le1 : Real.exp (-c k) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hc_nn k))
      have h_inv_ge1 : 1 ≤ (1 - ε k)⁻¹ := (one_le_inv₀ (h1mε_pos k)).mpr (h1mε_lt k).le
      rcases hstep k with hk | hk | hk
      · rw [hk, div_eq_mul_inv]
        refine ⟨?_, ?_⟩
        · have hlo : α 0 * Real.exp (-(∑ i ∈ Finset.range (k + 1), c i)) ≤ α k := by
            calc α 0 * Real.exp (-(∑ i ∈ Finset.range (k + 1), c i))
                = α 0 * Real.exp (-(∑ i ∈ Finset.range k, c i)) * Real.exp (-c k) := by
                  rw [hneg_add, Real.exp_add]; ring
              _ ≤ α k * 1 := mul_le_mul ih.1 h_exp_le1 (Real.exp_pos _).le hαk_pos.le
              _ = α k := mul_one _
          exact hlo.trans (le_mul_of_one_le_right hαk_pos.le h_inv_ge1)
        · calc α k * (1 - ε k)⁻¹
              ≤ (α 0 * Real.exp (∑ i ∈ Finset.range k, c i)) * Real.exp (c k) :=
                mul_le_mul ih.2 (hinv_exp k) (inv_nonneg.mpr (h1mε_pos k).le)
                  (mul_pos hα₀ (Real.exp_pos _)).le
            _ = α 0 * Real.exp (∑ i ∈ Finset.range (k + 1), c i) := by
                rw [hS_add, Real.exp_add]; ring
      · rw [hk]
        refine ⟨?_, ?_⟩
        · calc α 0 * Real.exp (-(∑ i ∈ Finset.range (k + 1), c i))
              = α 0 * Real.exp (-(∑ i ∈ Finset.range k, c i)) * Real.exp (-c k) := by
                rw [hneg_add, Real.exp_add]; ring
            _ ≤ α k * 1 := mul_le_mul ih.1 h_exp_le1 (Real.exp_pos _).le hαk_pos.le
            _ = α k := mul_one _
        · calc α k = α k * 1 := (mul_one _).symm
            _ ≤ (α 0 * Real.exp (∑ i ∈ Finset.range k, c i)) * Real.exp (c k) :=
                mul_le_mul ih.2 h_exp_ge1 zero_le_one (mul_pos hα₀ (Real.exp_pos _)).le
            _ = α 0 * Real.exp (∑ i ∈ Finset.range (k + 1), c i) := by
                rw [hS_add, Real.exp_add]; ring
      · rw [hk]
        refine ⟨?_, ?_⟩
        · calc α 0 * Real.exp (-(∑ i ∈ Finset.range (k + 1), c i))
              = α 0 * Real.exp (-(∑ i ∈ Finset.range k, c i)) * Real.exp (-c k) := by
                rw [hneg_add, Real.exp_add]; ring
            _ ≤ α k * (1 - ε k) :=
                mul_le_mul ih.1 (hexp_mul k) (Real.exp_pos _).le hαk_pos.le
        · have hhi : α k * (1 - ε k) ≤ α k :=
            mul_le_of_le_one_right hαk_pos.le (h1mε_lt k).le
          refine hhi.trans ?_
          calc α k ≤ α 0 * Real.exp (∑ i ∈ Finset.range k, c i) := ih.2
            _ = (α 0 * Real.exp (∑ i ∈ Finset.range k, c i)) * 1 := (mul_one _).symm
            _ ≤ (α 0 * Real.exp (∑ i ∈ Finset.range k, c i)) * Real.exp (c k) :=
                mul_le_mul_of_nonneg_left h_exp_ge1 (mul_pos hα₀ (Real.exp_pos _)).le
            _ = α 0 * Real.exp (∑ i ∈ Finset.range (k + 1), c i) := by
                rw [hS_add, Real.exp_add]; ring
  let B : ℝ := ε₀ / ((1 - ε₀) * (1 - η))
  have hsum_le_B : ∀ k : ℕ, ∑ i ∈ Finset.range k, c i ≤ B := fun k ↦ by
    have hgeom : (1 - η) * ∑ i ∈ Finset.range k, η ^ i ≤ 1 := by
      have hmul : (∑ i ∈ Finset.range k, η ^ i) * (η - 1) = η ^ k - 1 := geom_sum_mul η k
      have hpow : 0 ≤ η ^ k := pow_nonneg hη.1.le k
      linarith
    have hgeom' : ∑ i ∈ Finset.range k, η ^ i ≤ (1 - η)⁻¹ := by
      rw [inv_eq_one_div]
      exact (le_div_iff₀' h1mη).mpr hgeom
    calc ∑ i ∈ Finset.range k, c i
        = (ε₀ / (1 - ε₀)) * ∑ i ∈ Finset.range k, η ^ i := by
          simp only [c, ε, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ (ε₀ / (1 - ε₀)) * (1 - η)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom' (div_nonneg hε₀.1.le h1mε₀.le)
      _ = B := by
          simp only [B, div_eq_mul_inv, mul_inv]
          ring
  let αMin : ℝ := α 0 * Real.exp (-B)
  let αMax : ℝ := α 0 * Real.exp B
  have hαMin_pos : 0 < αMin := mul_pos hα₀ (Real.exp_pos _)
  have hα_Icc : ∀ k : ℕ, α k ∈ Set.Icc αMin αMax := fun k ↦ by
    obtain ⟨hlo, hhi⟩ := hbounds_sum k
    have h1 : Real.exp (-B) ≤ Real.exp (-(∑ i ∈ Finset.range k, c i)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hsum_le_B k))
    have h2 : Real.exp (∑ i ∈ Finset.range k, c i) ≤ Real.exp B :=
      Real.exp_le_exp.mpr (hsum_le_B k)
    exact ⟨(mul_le_mul_of_nonneg_left h1 hα₀.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_left h2 hα₀.le)⟩
  have hgeom_summable : Summable (fun k : ℕ ↦ αMax * c k) := by
    have hη_sum : Summable (fun k : ℕ ↦ η ^ k) := summable_geometric_of_lt_one hη.1.le hη.2
    have h1 : Summable (fun k : ℕ ↦ ε₀ * η ^ k) := hη_sum.mul_left ε₀
    exact (h1.div_const (1 - ε₀)).mul_left αMax
  have hvar : Summable (fun k : ℕ ↦ |α (k + 1) - α k|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hgeom_summable
    have hαk_pos : 0 < α k := hαMin_pos.trans_le (hα_Icc k).1
    have hαk_le : α k ≤ αMax := (hα_Icc k).2
    rcases hstep k with hk | hk | hk
    · rw [hk, show α k / (1 - ε k) - α k = α k * (ε k / (1 - ε k)) by
        field_simp [(h1mε_pos k).ne']; ring,
        abs_of_nonneg (mul_nonneg hαk_pos.le (div_nonneg (hε_pos k).le (h1mε_pos k).le))]
      exact mul_le_mul hαk_le (div_le_div_of_nonneg_left (hε_pos k).le h1mε₀ (h1mε_ge k))
        (div_nonneg (hε_pos k).le (h1mε_pos k).le)
        (hαMin_pos.le.trans ((hα_Icc k).1.trans hαk_le))
    · rw [hk, sub_self, abs_zero]
      exact mul_nonneg (hαMin_pos.le.trans ((hα_Icc k).1.trans hαk_le)) (hc_nn k)
    · rw [hk, show α k * (1 - ε k) - α k = -(α k * ε k) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hαk_pos.le (hε_pos k).le)]
      have hε_div : ε k ≤ c k :=
        (le_div_iff₀ h1mε₀).mpr (mul_le_of_le_one_right (hε_pos k).le h1mε₀_le)
      exact mul_le_mul hαk_le hε_div (hε_pos k).le
        (hαMin_pos.le.trans ((hα_Icc k).1.trans hαk_le))
  exact ⟨αMin, αMax, hαMin_pos, hα_Icc, hvar⟩

end GeometricDamping

/-! ### Algorithm 2: Balancing Primal and Dual Residuals (B-PDR) -/

section Algorithm2BPDR

variable {n m : ℕ}

/-- Parameter update rule of Algorithm 2 (B-PDR) given residual norms `p, d`, imbalance threshold
`Δ`, damping parameter `ε`, and current `(α, β)`. Returns `(αNext, βNext, θNext)`. -/
noncomputable def bpdrNextParams (Δ ε p d α β : ℝ) : ℝ × ℝ × ℝ :=
  if p > 2 * d * Δ then
    (α / (1 - ε), β * (1 - ε), 1 / (1 - ε))
  else if d / 2 ≤ p ∧ p ≤ 2 * d then
    (α, β, 1)
  else
    (α * (1 - ε), β / (1 - ε), 1 - ε)

/-- Definitional formula for `bpdrNextParams`. -/
theorem bpdrNextParams_def (Δ ε p d α β : ℝ) :
    bpdrNextParams Δ ε p d α β =
      if p > 2 * d * Δ then
        (α / (1 - ε), β * (1 - ε), 1 / (1 - ε))
      else if d / 2 ≤ p ∧ p ≤ 2 * d then
        (α, β, 1)
      else
        (α * (1 - ε), β / (1 - ε), 1 - ε) := by
  unfold bpdrNextParams
  rfl

private lemma bpdrNextParams_alpha_spec (Δ ε p d α β : ℝ) :
    let nxt := bpdrNextParams Δ ε p d α β
    nxt.1 = α / (1 - ε) ∨ nxt.1 = α ∨ nxt.1 = α * (1 - ε) := by
  rw [bpdrNextParams_def]
  split_ifs <;> simp

private lemma bpdrNextParams_mul (Δ ε p d α β : ℝ) (hε : ε ≠ 1) :
    let nxt := bpdrNextParams Δ ε p d α β
    nxt.1 * nxt.2.1 = α * β := by
  have h1m : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  rw [bpdrNextParams_def]
  split_ifs
  · field_simp [h1m]
  · rfl
  · field_simp [h1m]

private lemma bpdrNextParams_theta (Δ ε p d α β : ℝ) (hα : α ≠ 0) (hε : ε ≠ 1) :
    let nxt := bpdrNextParams Δ ε p d α β
    nxt.2.2 = nxt.1 / α := by
  have h1m : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  rw [bpdrNextParams_def]
  split_ifs
  · field_simp [hα, h1m]
  · exact (div_self hα).symm
  · field_simp [hα]

private noncomputable def bpdrStep (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε : ℝ)
    (cur : (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ × ℝ) :
    (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ × ℝ :=
  let xy := cur.1
  let αk := cur.2.1
  let βk := cur.2.2.1
  let θk := cur.2.2.2
  let nxt := pdhgStep A b C αk βk θk xy.1 xy.2
  let pk := ‖pdhgPrimalResidual A αk xy.1 nxt.1 xy.2 nxt.2‖
  let dk := ‖pdhgDualResidual A βk xy.1 nxt.1 xy.2 nxt.2‖
  (nxt, bpdrNextParams Δ ε pk dk αk βk)

/-- Full state trajectory `(k ↦ ((X k, y k), α k, β k, θ k))` of Algorithm 2 (B-PDR) with the
repaired `+ C` proximal sign. -/
noncomputable def bpdrIter (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ × ℝ
  | 0 => ((X₀, y₀), α₀, β₀, θ₀)
  | k + 1 => bpdrStep A b C Δ (ε₀ * η ^ k) (bpdrIter A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k)

/-- Primal-dual iterate sequence `(X k, y k)` produced by Algorithm 2 (B-PDR). -/
noncomputable def bpdrSeq (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (bpdrIter A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k).1

/-- Primal step-size schedule `α k` produced by Algorithm 2 (B-PDR). -/
noncomputable def bpdrAlpha (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  (bpdrIter A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k).2.1

/-- Dual step-size schedule `β k` produced by Algorithm 2 (B-PDR). -/
noncomputable def bpdrBeta (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  (bpdrIter A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k).2.2.1

/-- Extrapolation schedule `θ k` produced by Algorithm 2 (B-PDR). -/
noncomputable def bpdrTheta (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  (bpdrIter A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k).2.2.2

@[simp, grind =]
theorem bpdrSeq_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    bpdrSeq A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ 0 = (X₀, y₀) := by
  unfold bpdrSeq bpdrIter
  rfl

@[simp, grind =]
theorem bpdrAlpha_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    bpdrAlpha A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ 0 = α₀ := by
  unfold bpdrAlpha bpdrIter
  rfl

@[simp, grind =]
theorem bpdrBeta_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    bpdrBeta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ 0 = β₀ := by
  unfold bpdrBeta bpdrIter
  rfl

@[simp, grind =]
theorem bpdrTheta_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    bpdrTheta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ 0 = θ₀ := by
  unfold bpdrTheta bpdrIter
  rfl

private lemma bpdrIter_succ (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    bpdrIter A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ (k + 1) =
      let cur := bpdrIter A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k
      let nxt := pdhgStep A b C cur.2.1 cur.2.2.1 cur.2.2.2 cur.1.1 cur.1.2
      let pk := ‖pdhgPrimalResidual A cur.2.1 cur.1.1 nxt.1 cur.1.2 nxt.2‖
      let dk := ‖pdhgDualResidual A cur.2.2.1 cur.1.1 nxt.1 cur.1.2 nxt.2‖
      (nxt, bpdrNextParams Δ (ε₀ * η ^ k) pk dk cur.2.1 cur.2.2.1) := by
  change bpdrStep A b C Δ (ε₀ * η ^ k) (bpdrIter A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k) = _
  rfl

/-- One-step update formula for `bpdrAlpha`. -/
theorem bpdrAlpha_succ (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    bpdrAlpha A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ (k + 1) =
      let xy := bpdrSeq A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k
      let αk := bpdrAlpha A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k
      let βk := bpdrBeta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k
      let θk := bpdrTheta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k
      let nxt := pdhgStep A b C αk βk θk xy.1 xy.2
      let pk := ‖pdhgPrimalResidual A αk xy.1 nxt.1 xy.2 nxt.2‖
      let dk := ‖pdhgDualResidual A βk xy.1 nxt.1 xy.2 nxt.2‖
      (bpdrNextParams Δ (ε₀ * η ^ k) pk dk αk βk).1 := by
  unfold bpdrAlpha bpdrSeq bpdrBeta bpdrTheta
  rw [bpdrIter_succ]

/-- One-step update formula for `bpdrBeta`. -/
theorem bpdrBeta_succ (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    bpdrBeta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ (k + 1) =
      let xy := bpdrSeq A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k
      let αk := bpdrAlpha A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k
      let βk := bpdrBeta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k
      let θk := bpdrTheta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k
      let nxt := pdhgStep A b C αk βk θk xy.1 xy.2
      let pk := ‖pdhgPrimalResidual A αk xy.1 nxt.1 xy.2 nxt.2‖
      let dk := ‖pdhgDualResidual A βk xy.1 nxt.1 xy.2 nxt.2‖
      (bpdrNextParams Δ (ε₀ * η ^ k) pk dk αk βk).2.1 := by
  unfold bpdrBeta bpdrSeq bpdrAlpha bpdrTheta
  rw [bpdrIter_succ]

/-- Algorithm 2 (B-PDR) is an instance of Generic Adaptive PDHG (`pdhgSeq`). -/
theorem bpdrSeq_eq_pdhgSeq (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    bpdrSeq A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k =
      pdhgSeq A b C
        (bpdrAlpha A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀)
        (bpdrBeta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀)
        (bpdrTheta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀)
        X₀ y₀ k := by
  induction k with
  | zero => rw [pdhgSeq_zero, bpdrSeq_zero]
  | succ k ih =>
    rw [pdhgSeq_succ, ← ih]
    unfold bpdrSeq bpdrAlpha bpdrBeta bpdrTheta
    rw [bpdrIter_succ]

end Algorithm2BPDR

/-! ### Algorithm 3: Aligning Local Variation of Gradient Directions (A-LV) -/

section Algorithm3ALV

variable {n m : ℕ}

/-- Primal residual $p^{k+1}$ used in Algorithm 3 (A-LV), supporting both variants in Section 2.2:
when `useDualDiff = true`, $p^{k+1} = \alpha_k^{-1}(X^k - X^{k+1}) - \mathcal{A}^T(y^k - y^{k+1})$;
when `useDualDiff = false`, $p^{k+1} = \alpha_k^{-1}(X^k - X^{k+1}) - \mathcal{A}^T(y^k)$. -/
noncomputable def alvPrimalResidual (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (α : ℝ) (XCurr XNext : Matrix.SymmFrobenius (Fin n))
    (yCurr yNext : EuclideanSpace ℝ (Fin m)) : Matrix.SymmFrobenius (Fin n) :=
  if useDualDiff then
    pdhgPrimalResidual A α XCurr XNext yCurr yNext
  else
    α⁻¹ • (XCurr - XNext) - sdpAdjointOp A yCurr

/-- Definitional formula for `alvPrimalResidual`. -/
theorem alvPrimalResidual_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (α : ℝ) (XCurr XNext : Matrix.SymmFrobenius (Fin n))
    (yCurr yNext : EuclideanSpace ℝ (Fin m)) :
    alvPrimalResidual A useDualDiff α XCurr XNext yCurr yNext =
      if useDualDiff then
        pdhgPrimalResidual A α XCurr XNext yCurr yNext
      else
        α⁻¹ • (XCurr - XNext) - sdpAdjointOp A yCurr := by
  unfold alvPrimalResidual
  rfl

/-- Alignment cosine $w_p^{k+1} = \langle X^k - X^{k+1}, p^{k+1} \rangle_F /
(\lVert X^k - X^{k+1} \rVert_F \lVert p^{k+1} \rVert_F)$ in Algorithm 3 (A-LV). -/
noncomputable def alvCosine (XCurr XNext p : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  inner ℝ (XCurr - XNext) p / (‖XCurr - XNext‖ * ‖p‖)

/-- Definitional formula for `alvCosine`. -/
theorem alvCosine_def (XCurr XNext p : Matrix.SymmFrobenius (Fin n)) :
    alvCosine XCurr XNext p = inner ℝ (XCurr - XNext) p / (‖XCurr - XNext‖ * ‖p‖) := by
  unfold alvCosine
  rfl

/-- Parameter update rule of Algorithm 3 (A-LV) given damping `ε`, alignment cosine `w`, and
current `(α, β)`. Returns `(αNext, βNext, θNext)`. -/
noncomputable def alvNextParams (ε w α β : ℝ) : ℝ × ℝ × ℝ :=
  if w > (99 / 100 : ℝ) then
    (α / (1 - ε), β * (1 - ε), 1 / (1 - ε))
  else if 0 ≤ w ∧ w ≤ (99 / 100 : ℝ) then
    (α, β, 1)
  else
    (α * (1 - ε), β / (1 - ε), 1 - ε)

/-- Definitional formula for `alvNextParams`. -/
theorem alvNextParams_def (ε w α β : ℝ) :
    alvNextParams ε w α β =
      if w > (99 / 100 : ℝ) then
        (α / (1 - ε), β * (1 - ε), 1 / (1 - ε))
      else if 0 ≤ w ∧ w ≤ (99 / 100 : ℝ) then
        (α, β, 1)
      else
        (α * (1 - ε), β / (1 - ε), 1 - ε) := by
  unfold alvNextParams
  rfl

private lemma alvNextParams_alpha_spec (ε w α β : ℝ) :
    let nxt := alvNextParams ε w α β
    nxt.1 = α / (1 - ε) ∨ nxt.1 = α ∨ nxt.1 = α * (1 - ε) := by
  rw [alvNextParams_def]
  split_ifs <;> simp

private lemma alvNextParams_mul (ε w α β : ℝ) (hε : ε ≠ 1) :
    let nxt := alvNextParams ε w α β
    nxt.1 * nxt.2.1 = α * β := by
  have h1m : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  rw [alvNextParams_def]
  split_ifs
  · field_simp [h1m]
  · rfl
  · field_simp [h1m]

private lemma alvNextParams_theta (ε w α β : ℝ) (hα : α ≠ 0) (hε : ε ≠ 1) :
    let nxt := alvNextParams ε w α β
    nxt.2.2 = nxt.1 / α := by
  have h1m : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  rw [alvNextParams_def]
  split_ifs
  · field_simp [hα, h1m]
  · exact (div_self hα).symm
  · field_simp [hα]

private noncomputable def alvStep (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε : ℝ)
    (cur : (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ × ℝ) :
    (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ × ℝ :=
  let xy := cur.1
  let αk := cur.2.1
  let βk := cur.2.2.1
  let θk := cur.2.2.2
  let nxt := pdhgStep A b C αk βk θk xy.1 xy.2
  let pk := alvPrimalResidual A useDualDiff αk xy.1 nxt.1 xy.2 nxt.2
  let wk := alvCosine xy.1 nxt.1 pk
  (nxt, alvNextParams ε wk αk βk)

/-- Full state trajectory `(k ↦ ((X k, y k), α k, β k, θ k))` of Algorithm 3 (A-LV) with the
repaired `+ C` proximal sign. -/
noncomputable def alvIter (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ × ℝ
  | 0 => ((X₀, y₀), α₀, β₀, θ₀)
  | k + 1 =>
    alvStep A b C useDualDiff (ε₀ * η ^ k)
      (alvIter A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k)

/-- Primal-dual iterate sequence `(X k, y k)` produced by Algorithm 3 (A-LV). -/
noncomputable def alvSeq (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (alvIter A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k).1

/-- Primal step-size schedule `α k` produced by Algorithm 3 (A-LV). -/
noncomputable def alvAlpha (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  (alvIter A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k).2.1

/-- Dual step-size schedule `β k` produced by Algorithm 3 (A-LV). -/
noncomputable def alvBeta (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  (alvIter A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k).2.2.1

/-- Extrapolation schedule `θ k` produced by Algorithm 3 (A-LV). -/
noncomputable def alvTheta (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  (alvIter A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k).2.2.2

@[simp, grind =]
theorem alvSeq_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    alvSeq A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ 0 = (X₀, y₀) := by
  unfold alvSeq alvIter
  rfl

@[simp, grind =]
theorem alvAlpha_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    alvAlpha A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ 0 = α₀ := by
  unfold alvAlpha alvIter
  rfl

@[simp, grind =]
theorem alvBeta_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    alvBeta A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ 0 = β₀ := by
  unfold alvBeta alvIter
  rfl

@[simp, grind =]
theorem alvTheta_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    alvTheta A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ 0 = θ₀ := by
  unfold alvTheta alvIter
  rfl

private lemma alvIter_succ (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    alvIter A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ (k + 1) =
      let cur := alvIter A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k
      let nxt := pdhgStep A b C cur.2.1 cur.2.2.1 cur.2.2.2 cur.1.1 cur.1.2
      let pk := alvPrimalResidual A useDualDiff cur.2.1 cur.1.1 nxt.1 cur.1.2 nxt.2
      let wk := alvCosine cur.1.1 nxt.1 pk
      (nxt, alvNextParams (ε₀ * η ^ k) wk cur.2.1 cur.2.2.1) := by
  change alvStep A b C useDualDiff (ε₀ * η ^ k)
    (alvIter A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k) = _
  rfl

/-- Algorithm 3 (A-LV) is an instance of Generic Adaptive PDHG (`pdhgSeq`). -/
theorem alvSeq_eq_pdhgSeq (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (useDualDiff : Bool) (ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    alvSeq A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k =
      pdhgSeq A b C
        (alvAlpha A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀)
        (alvBeta A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀)
        (alvTheta A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀)
        X₀ y₀ k := by
  induction k with
  | zero => rw [pdhgSeq_zero, alvSeq_zero]
  | succ k ih =>
    rw [pdhgSeq_succ, ← ih]
    unfold alvSeq alvAlpha alvBeta alvTheta
    rw [alvIter_succ]

end Algorithm3ALV

/-! ### Convergence of B-PDR and A-LV (Theorem 2.2) -/

section TheoremBalancing

variable {n m : ℕ}

private lemma eps_lt_one_of_Ioo {ε₀ η : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1)
    (k : ℕ) : ε₀ * η ^ k ≠ 1 := by
  have hle : ε₀ * η ^ k ≤ ε₀ := mul_le_of_le_one_right hε₀.1.le (pow_le_one₀ hη.1.le hη.2.le)
  exact (hle.trans_lt hε₀.2).ne

/-- Convergence of Algorithm 2 (B-PDR) with repaired `+ C` proximal update under `0 < α₀`,
`0 < β₀`, `(α₀ * β₀) * sdpOpNormSq A < 1`, `ε₀, η ∈ (0, 1)`, and KKT existence. -/
theorem theorem_pdhg4sdp_bpdr
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {Δ ε₀ η α₀ β₀ : ℝ} (θ₀ : ℝ)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hRA : (α₀ * β₀) * sdpOpNormSq A < 1)
    (hε₀ : ε₀ ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m))
    (hkkt_ex : ∃ XStar yStar, IsSdpKktPair A b C XStar yStar) :
    ∃ XStar : Matrix.SymmFrobenius (Fin n), ∃ yStar : EuclideanSpace ℝ (Fin m),
      IsSdpKktPair A b C XStar yStar ∧
      IsSdpSubdiffKkt A b C XStar ∧
      Tendsto (fun k ↦ (bpdrSeq A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k).1) atTop (𝓝 XStar) ∧
      Tendsto (fun k ↦ (bpdrSeq A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k).2) atTop (𝓝 yStar) := by
  set α := bpdrAlpha A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀
  set β := bpdrBeta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀
  set θ := bpdrTheta A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀
  have hstep : ∀ k : ℕ,
      let ε := ε₀ * η ^ k
      α (k + 1) = α k / (1 - ε) ∨ α (k + 1) = α k ∨ α (k + 1) = α k * (1 - ε) := fun k ↦ by
    dsimp only [α]
    unfold bpdrAlpha
    rw [bpdrIter_succ]
    exact bpdrNextParams_alpha_spec Δ (ε₀ * η ^ k) _ _ (α k) (β k)
  obtain ⟨αMin, αMax, hαMin, hα_Icc, hα_var⟩ :=
    adaptive_damping_stepsize_bounds (α := α) (by simpa [α] using hα₀) hε₀ hη hstep
  have hR_eq : ∀ k : ℕ, α k * β k = α₀ * β₀ := fun k ↦ by
    induction k with
    | zero => simp [α, β]
    | succ k ih =>
      have hmul : α (k + 1) * β (k + 1) = α k * β k := by
        dsimp only [α, β]
        unfold bpdrAlpha bpdrBeta
        rw [bpdrIter_succ]
        exact bpdrNextParams_mul Δ (ε₀ * η ^ k) _ _ (α k) (β k)
          (eps_lt_one_of_Ioo hε₀ hη k)
      exact hmul.trans ih
  have hθ_eq : ∀ k ≥ 1, θ k = α k / α (k - 1) := fun k hk ↦ by
    cases k with
    | zero => omega
    | succ k =>
      have hαk_pos : 0 < α k := hαMin.trans_le (hα_Icc k).1
      dsimp only [α, θ]
      unfold bpdrAlpha bpdrTheta
      rw [bpdrIter_succ]
      exact bpdrNextParams_theta Δ (ε₀ * η ^ k) _ _ (α k) (β k) hαk_pos.ne'
        (eps_lt_one_of_Ioo hε₀ hη k)
  obtain ⟨XStar, yStar, hkkt, hsub, hX, hy⟩ :=
    theorem_pdhg4sdp hαMin hα_Icc hα_var hθ_eq (mul_pos hα₀ hβ₀) hRA hR_eq X₀ y₀ hkkt_ex
  refine ⟨XStar, yStar, hkkt, hsub, ?_, ?_⟩
  · simpa only [bpdrSeq_eq_pdhgSeq] using hX
  · simpa only [bpdrSeq_eq_pdhgSeq] using hy

/-- Convergence of Algorithm 3 (A-LV) with repaired `+ C` proximal update under `0 < α₀`,
`0 < β₀`, `(α₀ * β₀) * sdpOpNormSq A < 1`, `ε₀, η ∈ (0, 1)`, and KKT existence. -/
theorem theorem_pdhg4sdp_alv
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} (useDualDiff : Bool) {ε₀ η α₀ β₀ : ℝ} (θ₀ : ℝ)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hRA : (α₀ * β₀) * sdpOpNormSq A < 1)
    (hε₀ : ε₀ ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m))
    (hkkt_ex : ∃ XStar yStar, IsSdpKktPair A b C XStar yStar) :
    ∃ XStar : Matrix.SymmFrobenius (Fin n), ∃ yStar : EuclideanSpace ℝ (Fin m),
      IsSdpKktPair A b C XStar yStar ∧
      IsSdpSubdiffKkt A b C XStar ∧
      Tendsto (fun k ↦ (alvSeq A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k).1) atTop (𝓝 XStar) ∧
      Tendsto (fun k ↦ (alvSeq A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k).2) atTop (𝓝 yStar) := by
  set α := alvAlpha A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀
  set β := alvBeta A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀
  set θ := alvTheta A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀
  have hstep : ∀ k : ℕ,
      let ε := ε₀ * η ^ k
      α (k + 1) = α k / (1 - ε) ∨ α (k + 1) = α k ∨ α (k + 1) = α k * (1 - ε) := fun k ↦ by
    dsimp only [α]
    unfold alvAlpha
    rw [alvIter_succ]
    exact alvNextParams_alpha_spec (ε₀ * η ^ k) _ (α k) (β k)
  obtain ⟨αMin, αMax, hαMin, hα_Icc, hα_var⟩ :=
    adaptive_damping_stepsize_bounds (α := α) (by simpa [α] using hα₀) hε₀ hη hstep
  have hR_eq : ∀ k : ℕ, α k * β k = α₀ * β₀ := fun k ↦ by
    induction k with
    | zero => simp [α, β]
    | succ k ih =>
      have hmul : α (k + 1) * β (k + 1) = α k * β k := by
        dsimp only [α, β]
        unfold alvAlpha alvBeta
        rw [alvIter_succ]
        exact alvNextParams_mul (ε₀ * η ^ k) _ (α k) (β k)
          (eps_lt_one_of_Ioo hε₀ hη k)
      exact hmul.trans ih
  have hθ_eq : ∀ k ≥ 1, θ k = α k / α (k - 1) := fun k hk ↦ by
    cases k with
    | zero => omega
    | succ k =>
      have hαk_pos : 0 < α k := hαMin.trans_le (hα_Icc k).1
      dsimp only [α, θ]
      unfold alvAlpha alvTheta
      rw [alvIter_succ]
      exact alvNextParams_theta (ε₀ * η ^ k) _ (α k) (β k) hαk_pos.ne'
        (eps_lt_one_of_Ioo hε₀ hη k)
  obtain ⟨XStar, yStar, hkkt, hsub, hX, hy⟩ :=
    theorem_pdhg4sdp hαMin hα_Icc hα_var hθ_eq (mul_pos hα₀ hβ₀) hRA hR_eq X₀ y₀ hkkt_ex
  refine ⟨XStar, yStar, hkkt, hsub, ?_, ?_⟩
  · simpa only [alvSeq_eq_pdhgSeq] using hX
  · simpa only [alvSeq_eq_pdhgSeq] using hy

/-- Unified convergence theorem: both Algorithm 2 (B-PDR)
and Algorithm 3 (A-LV) converge to primal–dual KKT pairs of the SDP under `0 < α₀`, `0 < β₀`,
`(α₀ * β₀) * sdpOpNormSq A < 1`, `ε₀, η ∈ (0, 1)`, and KKT existence. -/
theorem theorem_pdhg4sdp_balancing
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {Δ : ℝ} (useDualDiff : Bool) {ε₀ η α₀ β₀ : ℝ} (θ₀ : ℝ)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hRA : (α₀ * β₀) * sdpOpNormSq A < 1)
    (hε₀ : ε₀ ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m))
    (hkkt_ex : ∃ XStar yStar, IsSdpKktPair A b C XStar yStar) :
    (∃ XStar yStar, IsSdpKktPair A b C XStar yStar ∧ IsSdpSubdiffKkt A b C XStar ∧
      Tendsto (fun k ↦ (bpdrSeq A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k).1) atTop (𝓝 XStar) ∧
      Tendsto (fun k ↦ (bpdrSeq A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k).2) atTop (𝓝 yStar)) ∧
    (∃ XStar yStar, IsSdpKktPair A b C XStar yStar ∧ IsSdpSubdiffKkt A b C XStar ∧
      Tendsto (fun k ↦ (alvSeq A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k).1) atTop (𝓝 XStar) ∧
      Tendsto (fun k ↦ (alvSeq A b C useDualDiff ε₀ η α₀ β₀ θ₀ X₀ y₀ k).2) atTop (𝓝 yStar)) :=
  ⟨theorem_pdhg4sdp_bpdr θ₀ hα₀ hβ₀ hRA hε₀ hη X₀ y₀ hkkt_ex,
    theorem_pdhg4sdp_alv useDualDiff θ₀ hα₀ hβ₀ hRA hε₀ hη X₀ y₀ hkkt_ex⟩

end TheoremBalancing

/-! ### Algorithm 4: Malitsky–Pock Linesearch (LS) and Finite Termination -/

section Algorithm4Linesearch

variable {n m : ℕ}

/-- Trial dual iterate $y_{\mathrm{trial}}(\alpha) = y^k + (s\alpha)(\mathcal{A}(X^k +
\sigma (\alpha / \alpha_{k-1})(X^k - X^{k-1})) - b)$ in Algorithm 4 (LS), where `σ : ℝ`
captures both the Malitsky–Pock `+` sign (`σ = 1`) and the printed `-` sign (`σ = -1`) in
`Algm_Conv.tex` lines 150 and 153. -/
noncomputable def lsTrialY (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (s σ αPrev α : ℝ)
    (XPrev XCurr : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  yCurr + (s * α) • (sdpForwardOp A (XCurr + (σ * (α / αPrev)) • (XCurr - XPrev)) - b)

/-- Definitional formula for `lsTrialY`. -/
theorem lsTrialY_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (s σ αPrev α : ℝ)
    (XPrev XCurr : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    lsTrialY A b s σ αPrev α XPrev XCurr yCurr =
      yCurr + (s * α) •
        (sdpForwardOp A (XCurr + (σ * (α / αPrev)) • (XCurr - XPrev)) - b) := by
  unfold lsTrialY
  rfl

/-- Acceptance condition terminating the `while` loop of Algorithm 4 (LS):
`‖A^T(yNext) - A^T(yCurr)‖ ≤ (1 / (√s * α)) * ‖yNext - yCurr‖`. -/
def lsAcceptCond (A : Fin m → Matrix.SymmFrobenius (Fin n)) (s α : ℝ)
    (yCurr yNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  ‖sdpAdjointOp A yNext - sdpAdjointOp A yCurr‖ ≤ (1 / (Real.sqrt s * α)) * ‖yNext - yCurr‖

/-- Definitional unfolding of `lsAcceptCond`. -/
theorem lsAcceptCond_def (A : Fin m → Matrix.SymmFrobenius (Fin n)) (s α : ℝ)
    (yCurr yNext : EuclideanSpace ℝ (Fin m)) :
    lsAcceptCond A s α yCurr yNext =
      (‖sdpAdjointOp A yNext - sdpAdjointOp A yCurr‖ ≤
        (1 / (Real.sqrt s * α)) * ‖yNext - yCurr‖) := by
  unfold lsAcceptCond
  rfl

/-- Finite termination of the Algorithm 4 (LS) backtracking `while` loop: for any `0 < s`,
`0 < μ < 1`, and `0 < αInit`, there exists `j : ℕ` such that the shrunk step size
`αInit * μ ^ j` satisfies `lsAcceptCond`. -/
theorem lsBacktrack_terminates (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (σ αPrev : ℝ) {s μ αInit : ℝ}
    (hs : 0 < s) (hμ : μ ∈ Set.Ioo 0 1) (hαInit : 0 < αInit)
    (XPrev XCurr : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    ∃ j : ℕ,
      let αj := αInit * μ ^ j
      lsAcceptCond A s αj yCurr (lsTrialY A b s σ αPrev αj XPrev XCurr yCurr) := by
  have hbound_norm : ∃ j : ℕ,
      Real.sqrt (sdpOpNormSq A) * (Real.sqrt s * (αInit * μ ^ j)) ≤ 1 := by
    by_cases hA : sdpOpNormSq A = 0
    · refine ⟨0, ?_⟩
      simp [hA]
    · have hA_pos : 0 < sdpOpNormSq A :=
        lt_of_le_of_ne (sdpOpNormSq_nonneg A) (Ne.symm hA)
      have hcoeff_pos : 0 < Real.sqrt (sdpOpNormSq A) * Real.sqrt s * αInit :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_pos.mpr hs)) hαInit
      have htend : Tendsto (fun j : ℕ ↦ μ ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hμ.1.le hμ.2
      obtain ⟨j, hj⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2
        (1 / (Real.sqrt (sdpOpNormSq A) * Real.sqrt s * αInit))
        (one_div_pos.mpr hcoeff_pos))
      refine ⟨j, ?_⟩
      have hmul : Real.sqrt (sdpOpNormSq A) * (Real.sqrt s * (αInit * μ ^ j)) ≤
          Real.sqrt (sdpOpNormSq A) * Real.sqrt s * αInit *
            (1 / (Real.sqrt (sdpOpNormSq A) * Real.sqrt s * αInit)) := by
        calc Real.sqrt (sdpOpNormSq A) * (Real.sqrt s * (αInit * μ ^ j))
            = (Real.sqrt (sdpOpNormSq A) * Real.sqrt s * αInit) * μ ^ j := by ring
          _ ≤ (Real.sqrt (sdpOpNormSq A) * Real.sqrt s * αInit) *
                (1 / (Real.sqrt (sdpOpNormSq A) * Real.sqrt s * αInit)) :=
              mul_le_mul_of_nonneg_left (hj j le_rfl).le hcoeff_pos.le
      rwa [mul_one_div_cancel hcoeff_pos.ne'] at hmul
  obtain ⟨j, hj⟩ := hbound_norm
  refine ⟨j, ?_⟩
  set αj := αInit * μ ^ j
  set yNext := lsTrialY A b s σ αPrev αj XPrev XCurr yCurr
  have hαj_pos : 0 < αj := mul_pos hαInit (pow_pos hμ.1 j)
  have hden_pos : 0 < Real.sqrt s * αj := mul_pos (Real.sqrt_pos.mpr hs) hαj_pos
  have hle_inv : Real.sqrt (sdpOpNormSq A) ≤ 1 / (Real.sqrt s * αj) :=
    (le_div_iff₀ hden_pos).mpr hj
  have hnorm_adj : ‖sdpAdjointOp A yNext - sdpAdjointOp A yCurr‖ ≤
      Real.sqrt (sdpOpNormSq A) * ‖yNext - yCurr‖ := by
    rw [← map_sub]
    have hsq : ‖sdpAdjointOp A (yNext - yCurr)‖ ^ 2 ≤
        (Real.sqrt (sdpOpNormSq A) * ‖yNext - yCurr‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sdpOpNormSq_nonneg A)]
      exact norm_sdpAdjointOp_sq_le A (yNext - yCurr)
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq
  rw [lsAcceptCond_def]
  exact hnorm_adj.trans (mul_le_mul_of_nonneg_right hle_inv (norm_nonneg _))

/-- Accepted step size and dual iterate `(α_k, y^{k+1})` returned by the terminating backtracking
search of Algorithm 4 (LS). -/
noncomputable def lsBacktrackStep (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (σ αPrev s μ αInit : ℝ)
    (hs : 0 < s) (hμ : μ ∈ Set.Ioo 0 1) (hαInit : 0 < αInit)
    (XPrev XCurr : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    ℝ × EuclideanSpace ℝ (Fin m) :=
  let _ : DecidablePred (fun j : ℕ ↦
      lsAcceptCond A s (αInit * μ ^ j) yCurr
        (lsTrialY A b s σ αPrev (αInit * μ ^ j) XPrev XCurr yCurr)) :=
    Classical.decPred _
  let j := Nat.find (lsBacktrack_terminates A b σ αPrev hs hμ hαInit XPrev XCurr yCurr)
  let αk := αInit * μ ^ j
  (αk, lsTrialY A b s σ αPrev αk XPrev XCurr yCurr)

/-- Complete one-step state update `(X^k, y^{k+1}, α_k)` of Algorithm 4 (LS) for a chosen
expansion factor `ρ_k ∈ [1, √(1 + θ_{k-1})]` (`αInit = ρ_k * α_{k-1}`). -/
noncomputable def lsStep (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (σ αPrev s μ ρ : ℝ) (hs : 0 < s) (hμ : μ ∈ Set.Ioo 0 1)
    (hαPrev : 0 < αPrev) (hρ : 0 < ρ)
    (XPrev : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
  let XCurr := (ProperCone.psdCone (Fin n)).proj (XPrev - αPrev • (sdpAdjointOp A yCurr + C))
  let bt := lsBacktrackStep A b σ αPrev s μ (ρ * αPrev) hs hμ (mul_pos hρ hαPrev)
    XPrev XCurr yCurr
  (XCurr, bt.2, bt.1)

/-- The output of `lsBacktrackStep` always satisfies the acceptance condition `lsAcceptCond`. -/
theorem lsBacktrackStep_accepts (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (σ αPrev s μ αInit : ℝ)
    (hs : 0 < s) (hμ : μ ∈ Set.Ioo 0 1) (hαInit : 0 < αInit)
    (XPrev XCurr : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    let bt := lsBacktrackStep A b σ αPrev s μ αInit hs hμ hαInit XPrev XCurr yCurr
    lsAcceptCond A s bt.1 yCurr bt.2 := by
  classical
  dsimp only [lsBacktrackStep]
  exact Nat.find_spec (lsBacktrack_terminates A b σ αPrev hs hμ hαInit XPrev XCurr yCurr)

/-- Positivity of the step size returned by `lsBacktrackStep`. -/
theorem lsBacktrackStep_fst_pos (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (σ αPrev s μ αInit : ℝ)
    (hs : 0 < s) (hμ : μ ∈ Set.Ioo 0 1) (hαInit : 0 < αInit)
    (XPrev XCurr : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    0 < (lsBacktrackStep A b σ αPrev s μ αInit hs hμ hαInit XPrev XCurr yCurr).1 :=
  mul_pos hαInit (pow_pos hμ.1 _)

/-- Recursive trajectory `(X^{k}, y^{k+1}, α_k, θ_k)` generated by Algorithm 4 (LS). -/
noncomputable def lsSeq (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (σ α₀ θ₀ s μ : ℝ) (ρ : ℕ → ℝ) (hs : 0 < s) (hμ : μ ∈ Set.Ioo 0 1)
    (hα₀ : 0 < α₀) (hρ : ∀ k, 0 < ρ k)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    ℕ → { p : (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ // 0 < p.2.1 }
  | 0 => ⟨((X₀, y₁), α₀, θ₀), hα₀⟩
  | k + 1 =>
    let cur := lsSeq A b C σ α₀ θ₀ s μ ρ hs hμ hα₀ hρ X₀ y₁ k
    let XPrev := cur.1.1.1
    let yCurr := cur.1.1.2
    let αPrev := cur.1.2.1
    let XCurr := (ProperCone.psdCone (Fin n)).proj (XPrev - αPrev • (sdpAdjointOp A yCurr + C))
    let bt := lsBacktrackStep A b σ αPrev s μ (ρ k * αPrev) hs hμ (mul_pos (hρ k) cur.2)
      XPrev XCurr yCurr
    ⟨((XCurr, bt.2), bt.1, bt.1 / αPrev),
      lsBacktrackStep_fst_pos A b σ αPrev s μ (ρ k * αPrev) hs hμ (mul_pos (hρ k) cur.2)
        XPrev XCurr yCurr⟩

end Algorithm4Linesearch

end Papers.arxiv_2402_00311
