module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13564.Case1Contraction
public import Papers.arxiv_2407_13564.DistanceEstimates
public import Papers.arxiv_2407_13564.FixedPoint
public import Papers.arxiv_2407_13564.FixedPointConvergence
public import Papers.arxiv_2407_13564.QuadraticCase

/-!
# Main Linear Convergence Theorem of Gradient-Push (Theorem 1.2)

Formalizes Theorem 1.2 of
`Gradient_push_v33.tex` (`arXiv:2407.13564v1`), proving linear
convergence of the gradient-push iterates to an $O(\alpha)$-neighborhood of the unique minimizer
$x_*$ of the global objective $f(x) = \sum_{k=1}^n f_k(x)$ for constant stepsizes
$\alpha \in (0, \alpha_0]$ in both settings:

- **Equivalence of sum and average minimizers** (`isMinOn_sum_iff_isMinOn_avg`) and existence and
  uniqueness of $x_*$ (`existsUnique_isMinOn_sum_case1`, `existsUnique_isMinOn_sum_quad`).
- **Theorem 1.2 (Case 1 — strongly convex smooth local costs)**: linear convergence of `gpW`
  (`gpW_linear_convergence_case1`), `gpZ` (`gpZ_linear_convergence_case1`), and literal `(1.2)`
  iterates `gpZ12` (`gpZ12_linear_convergence_case1`) to an $O(\alpha)$-neighborhood of $x_*$ with
  explicit neighborhood constant independent of $\alpha$ and initial point, proving
  `IsAdmissibleGPStepBound W g xStar (case1StepBound hW.perronVec μ L)`
  (`case1StepBound_isAdmissible`).
- **Theorem 1.2 (Case 2 — convex quadratic local costs with strongly convex aggregate)**: linear
  convergence of `gpW` (`gpW_linear_convergence_case2`), `gpZ` (`gpZ_linear_convergence_case2`),
  and literal `(1.2)` iterates `gpZ12` (`gpZ12_linear_convergence_case2`), proving
  `IsAdmissibleGPStepBound W (fun k x ↦ quadGrad (A k) (b k) x) xStar
  (quadStepBound hW.perronVec A hA ε)` (`quadStepBound_isAdmissible`).

## Main declarations

- `Papers.arxiv_2407_13564.isMinOn_sum_iff_isMinOn_avg`,
  `Papers.arxiv_2407_13564.existsUnique_isMinOn_sum_case1`,
  `Papers.arxiv_2407_13564.existsUnique_isMinOn_sum_quad`
- `Papers.arxiv_2407_13564.gpW_linear_convergence_case1`,
  `Papers.arxiv_2407_13564.gpZ_linear_convergence_case1`,
  `Papers.arxiv_2407_13564.gpZ12_linear_convergence_case1`,
  `Papers.arxiv_2407_13564.case1StepBound_isAdmissible` (Theorem `\label{thm-1-2}` Case 1)
- `Papers.arxiv_2407_13564.gpW_linear_convergence_case2`,
  `Papers.arxiv_2407_13564.gpZ_linear_convergence_case2`,
  `Papers.arxiv_2407_13564.gpZ12_linear_convergence_case2`,
  `Papers.arxiv_2407_13564.quadStepBound_isAdmissible` (Theorem `\label{thm-1-2}` Case 2)

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 1 (Equation `\label{eq-1-1}`, Theorem `\label{thm-1-2}`, Definition 1 for $\alpha_{GP}$).
- Section 5 (proof of Theorem `\label{thm-1-2}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section MinimizerAndBridge

variable {n d : ℕ}

/-- Minimizing the sum objective $\sum_{i=1}^n f_i(x)$ on `Set.univ` is equivalent to
minimizing the normalized average $\frac{1}{n} \sum_{i=1}^n f_i(x)$ when $n \ge 1$. -/
theorem isMinOn_sum_iff_isMinOn_avg [NeZero n]
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun x ↦ ∑ i : Fin n, f i x) Set.univ xStar ↔
      IsMinOn (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x) Set.univ xStar := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  constructor
  · intro h x hx
    exact mul_le_mul_of_nonneg_left (h hx) hinv_pos.le
  · intro h x hx
    exact (mul_le_mul_iff_right₀ hinv_pos).mp (h hx)

/-- Existence and uniqueness of the global minimizer $x_*$ of $\sum_{i=1}^n f_i(x)$ under Case 1
hypotheses (`f k` strongly convex and smooth with `μ k > 0`, `L k ≥ 0`). -/
theorem existsUnique_isMinOn_sum_case1 [NeZero n]
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 ≤ L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k)) :
    ∃! xStar : EuclideanSpace ℝ (Fin d), IsMinOn (fun x ↦ ∑ i : Fin n, f i x) Set.univ xStar := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hμbar : 0 < (n : ℝ)⁻¹ * ∑ k : Fin n, μ k :=
    mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun k _ ↦ hμ k) Finset.univ_nonempty)
  obtain ⟨havg_sc, havg_sm⟩ := strongConvexOn_and_hasLipschitzGrad_avg hL hf_sc hf_sm
  obtain ⟨xStar, hxStar_min, hxStar_uniq⟩ :=
    existsUnique_isMinOn_of_strongConvexOn hμbar havg_sc havg_sm
  refine ⟨xStar, (isMinOn_sum_iff_isMinOn_avg f xStar).mpr hxStar_min, fun y hy ↦ ?_⟩
  exact hxStar_uniq y ((isMinOn_sum_iff_isMinOn_avg f y).mp hy)

/-- Existence and uniqueness of the global minimizer $x_*$ of the aggregate convex quadratic cost
under Case 2 hypotheses. -/
theorem existsUnique_isMinOn_sum_quad [NeZero n]
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x)) :
    ∃! xStar : EuclideanSpace ℝ (Fin d),
      IsMinOn (fun x ↦ ∑ i : Fin n, quadCost (A i) (b i) x) Set.univ xStar := by
  have havg_sm := hasLipschitzGrad_avg_quadCost hA b
  obtain ⟨xStar, hxStar_min, hxStar_uniq⟩ :=
    existsUnique_isMinOn_of_strongConvexOn hμ hf_sc havg_sm
  refine ⟨xStar, (isMinOn_sum_iff_isMinOn_avg (fun i x ↦ quadCost (A i) (b i) x) xStar).mpr
    hxStar_min, fun y hy ↦ ?_⟩
  exact hxStar_uniq y
    ((isMinOn_sum_iff_isMinOn_avg (fun i x ↦ quadCost (A i) (b i) x) y).mp hy)

/-- Bridge lemma converting linear convergence of `w t → wStar` in `piVecNorm π` and the
`O(α)`-neighborhood estimate for `wStar` into explicit agentwise linear convergence
`‖(gpY W t k)⁻¹ • w t k - xStar‖ ≤ K₁ * q ^ t + (((n : ℝ) * πmin)⁻¹ * neighConst) * α`,
where the neighborhood coefficient `K₂ = ((n : ℝ) * πmin)⁻¹ * neighConst` is independent of `α`
and the initial iterate. -/
private lemma linear_convergence_z_of_w_and_wStar [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {w : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)}
    {R α neighConst q_w K_w : ℝ}
    (hR : 0 ≤ R)
    (hqw0 : 0 < q_w) (hqw1 : q_w < 1) (hKw : 0 ≤ K_w)
    (hw_bd : ∀ t : ℕ, piVecNorm hW.perronVec (w t - wStar) ≤ K_w * q_w ^ t)
    (hwStar_norm : piVecNorm hW.perronVec wStar ≤ R)
    (hwStar_opt : piVecNorm hW.perronVec
      (wStar - kronVec (fun i ↦ (n : ℝ) * hW.perronVec i) xStar) ≤ α * neighConst) :
    let π := hW.perronVec
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      ∀ t : ℕ, ∀ k : Fin n,
        ‖(gpY W t k)⁻¹ • w t k - xStar‖ ≤ K₁ * q ^ t + (((n : ℝ) * πmin)⁻¹ * neighConst) * α := by
  intro π πmin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hsum : ∑ k : Fin n, π k = 1 := hW.sum_perronVec
  have hπmin_pos : 0 < πmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hπ k
  have hπ_le_one : ∀ k : Fin n, π k ≤ 1 := fun k ↦ by
    have h := Finset.single_le_sum (f := π) (fun j _ ↦ (hπ j).le) (Finset.mem_univ k)
    linarith [hsum]
  have hcoord_to_piVec : ∀ (u : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n),
      ‖u k‖ ≤ piVecNorm π u := fun u k ↦ by
    have hsq : ‖u k‖ ^ 2 ≤ (piVecNorm π u) ^ 2 := by
      rw [piVecNorm_sq hπ]
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ (1 / π j) * ‖u j‖ ^ 2)
        (fun j _ ↦ mul_nonneg (div_nonneg zero_le_one (hπ j).le) (sq_nonneg _))
        (Finset.mem_univ k)
      have h1le : 1 ≤ 1 / π k := (one_le_div (hπ k)).mpr (hπ_le_one k)
      have hmul : ‖u k‖ ^ 2 ≤ (1 / π k) * ‖u k‖ ^ 2 := by nlinarith [sq_nonneg ‖u k‖]
      exact hmul.trans hsingle
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (piVecNorm_nonneg π u)]
    exact Real.sqrt_le_sqrt hsq
  obtain ⟨a, ha_pos, hy_err⟩ := exists_inv_gpY_sub_le_mul_pow hW
  let ρ : ℝ := piOpNorm π (W - wInfty π)
  have hρ0 : 0 ≤ ρ := piOpNorm_nonneg _
  have hρ1 : ρ < 1 := piOpNorm_sub_wInfty_lt_one hW
  let q : ℝ := max q_w ρ
  have hq0 : 0 < q := lt_of_lt_of_le hqw0 (le_max_left _ _)
  have hq1 : q < 1 := max_lt hqw1 hρ1
  have hqw_le_q : q_w ≤ q := le_max_left _ _
  have hρ_le_q : ρ ≤ q := le_max_right _ _
  let K₁ : ℝ := a * (K_w + R) + ((n : ℝ) * πmin)⁻¹ * K_w
  have hK₁_nn : 0 ≤ K₁ := by positivity
  refine ⟨q, hq0, hq1, K₁, hK₁_nn, fun t k ↦ ?_⟩
  have hnπ_pos : 0 < (n : ℝ) * π k := mul_pos hn_pos (hπ k)
  have hnπmin_pos : 0 < (n : ℝ) * πmin := mul_pos hn_pos hπmin_pos
  have hnπ_inv_le : ((n : ℝ) * π k)⁻¹ ≤ ((n : ℝ) * πmin)⁻¹ := by
    refine inv_anti₀ hnπmin_pos ?_
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le π (Finset.mem_univ k)) hn_pos.le
  have hdecomp : (gpY W t k)⁻¹ • w t k - xStar =
      ((gpY W t k)⁻¹ - ((n : ℝ) * π k)⁻¹) • w t k +
        ((n : ℝ) * π k)⁻¹ • (w t k - wStar k) +
        ((n : ℝ) * π k)⁻¹ • (wStar k - ((n : ℝ) * π k) • xStar) := by
    rw [sub_smul, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hnπ_pos.ne', one_smul]
    abel
  have htri : ‖(gpY W t k)⁻¹ • w t k - xStar‖ ≤
      ‖((gpY W t k)⁻¹ - ((n : ℝ) * π k)⁻¹) • w t k‖ +
        ‖((n : ℝ) * π k)⁻¹ • (w t k - wStar k)‖ +
        ‖((n : ℝ) * π k)⁻¹ • (wStar k - ((n : ℝ) * π k) • xStar)‖ :=
    hdecomp ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hwt_bd : ‖w t k‖ ≤ K_w + R := by
    have hpi : piVecNorm π (w t) ≤ K_w + R := by
      have hpow : q_w ^ t ≤ 1 := pow_le_one₀ hqw0.le hqw1.le
      have h2 : piVecNorm π (w t - wStar) ≤ K_w :=
        (hw_bd t).trans (by nlinarith)
      calc piVecNorm π (w t)
          = piVecNorm π ((w t - wStar) + wStar) := by rw [sub_add_cancel]
        _ ≤ piVecNorm π (w t - wStar) + piVecNorm π wStar := piVecNorm_add_le hπ _ _
        _ ≤ K_w + R := add_le_add h2 hwStar_norm
    exact (hcoord_to_piVec (w t) k).trans hpi
  have ht1 : ‖((gpY W t k)⁻¹ - ((n : ℝ) * π k)⁻¹) • w t k‖ ≤ (a * (K_w + R)) * q ^ t := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := hy_err t k
    have h2 : a * ρ ^ t ≤ a * q ^ t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ_le_q t) ha_pos.le
    calc |(gpY W t k)⁻¹ - ((n : ℝ) * π k)⁻¹| * ‖w t k‖
        ≤ (a * q ^ t) * (K_w + R) := mul_le_mul (h1.trans h2) hwt_bd (norm_nonneg _)
            (mul_nonneg ha_pos.le (pow_nonneg hq0.le t))
      _ = (a * (K_w + R)) * q ^ t := by ring
  have ht2 : ‖((n : ℝ) * π k)⁻¹ • (w t k - wStar k)‖ ≤ (((n : ℝ) * πmin)⁻¹ * K_w) * q ^ t := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnπ_pos.le)]
    have h1 : ‖w t k - wStar k‖ ≤ K_w * q ^ t := by
      have h := (hcoord_to_piVec (w t - wStar) k).trans (hw_bd t)
      have hpow : q_w ^ t ≤ q ^ t := pow_le_pow_left₀ hqw0.le hqw_le_q t
      exact h.trans (mul_le_mul_of_nonneg_left hpow hKw)
    calc ((n : ℝ) * π k)⁻¹ * ‖w t k - wStar k‖
        ≤ ((n : ℝ) * πmin)⁻¹ * (K_w * q ^ t) :=
          mul_le_mul hnπ_inv_le h1 (norm_nonneg _) (inv_nonneg.mpr hnπmin_pos.le)
      _ = (((n : ℝ) * πmin)⁻¹ * K_w) * q ^ t := by ring
  have ht3 : ‖((n : ℝ) * π k)⁻¹ • (wStar k - ((n : ℝ) * π k) • xStar)‖ ≤
      (((n : ℝ) * πmin)⁻¹ * neighConst) * α := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnπ_pos.le)]
    have h1 : ‖wStar k - ((n : ℝ) * π k) • xStar‖ ≤ α * neighConst :=
      (hcoord_to_piVec (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) k).trans hwStar_opt
    calc ((n : ℝ) * π k)⁻¹ * ‖wStar k - ((n : ℝ) * π k) • xStar‖
        ≤ ((n : ℝ) * πmin)⁻¹ * (α * neighConst) :=
          mul_le_mul hnπ_inv_le h1 (norm_nonneg _) (inv_nonneg.mpr hnπmin_pos.le)
      _ = (((n : ℝ) * πmin)⁻¹ * neighConst) * α := by ring
  calc ‖(gpY W t k)⁻¹ • w t k - xStar‖
      ≤ ‖((gpY W t k)⁻¹ - ((n : ℝ) * π k)⁻¹) • w t k‖ +
          ‖((n : ℝ) * π k)⁻¹ • (w t k - wStar k)‖ +
          ‖((n : ℝ) * π k)⁻¹ • (wStar k - ((n : ℝ) * π k) • xStar)‖ := htri
    _ ≤ (a * (K_w + R)) * q ^ t + (((n : ℝ) * πmin)⁻¹ * K_w) * q ^ t +
          (((n : ℝ) * πmin)⁻¹ * neighConst) * α := add_le_add (add_le_add ht1 ht2) ht3
    _ = K₁ * q ^ t + (((n : ℝ) * πmin)⁻¹ * neighConst) * α := by
        dsimp only [K₁]
        ring

end MinimizerAndBridge

section MainTheoremCase1

variable {n d : ℕ}

/-- Linear convergence of weighted $w$-iterates (`gpW`) in the strongly convex smooth setting:
under `IsMixingMatrix W` and strongly convex smooth local costs (`μ k, L k > 0`), for every
stepsize $\alpha \in (0, \alpha_0]$ where $\alpha_0 = \min_k \frac{2 n \pi_k}{L_k + \mu_k}$ and
every initial point $w_0$, there exist a fixed point $w^\alpha$ of $T_\alpha$, a rate
$q \in (0, 1)$, and $K \ge 0$ such that $\|w_\alpha(t) - w^\alpha\|_{\pi \otimes \mathbf{1}_d}
\le K q^t$ and
$\|w_\alpha(t) - n \pi \otimes x_*\|_{\pi \otimes \mathbf{1}_d} \le K q^t + \alpha D_{\mathrm{c}}$
for all $t \in \mathbb{N}$. -/
theorem gpW_linear_convergence_case1 [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, f k x) Set.univ xStar)
    {α : ℝ} (hα : 0 < α) (hα_le : α ≤ case1StepBound hW.perronVec μ L)
    (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    let π := hW.perronVec
    let C := case1Rate π μ L
    let ρ := piOpNorm π (W - wInfty π)
    let Lmax := Finset.univ.sup' Finset.univ_nonempty L
    let μbar := (n : ℝ)⁻¹ * ∑ k : Fin n, μ k
    let Lbar := (n : ℝ)⁻¹ * ∑ k : Fin n, L k
    let γ := μbar * Lbar / (μbar + Lbar)
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
    let Q := piVecNorm π (fun j ↦ g j 0)
    let neighConst := (ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
        (Lmax * R / ((n : ℝ) * πmin) + Q)
    ∃ wStar : Fin n → EuclideanSpace ℝ (Fin d),
      gradPushOp W π g α wStar = wStar ∧
      piVecNorm π wStar ≤ R ∧
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ,
        piVecNorm π (gpW W g α w₀ t - wStar) ≤ K * q ^ t ∧
        piVecNorm π (gpW W g α w₀ t - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
          K * q ^ t + α * neighConst := by
  intro π C ρ Lmax μbar Lbar γ πmin R Q neighConst
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hWπ : W *ᵥ π = π := hW.mulVec_perronVec
  let α₀ : ℝ := case1StepBound π μ L
  have hα₀_pos : 0 < α₀ := case1StepBound_pos hπ hμ hL
  have hC_pos : 0 < C := case1Rate_pos hπ hμ hL
  have hCα₀ : C * α₀ < 1 :=
    (case1Rate_mul_le_half hπ hμ hL hα₀_pos.le le_rfl).trans_lt (by norm_num)
  have hCα_le : C * α ≤ 1 := case1Rate_mul_le_one hπ hμ hL hα.le hα_le
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ gradPushOp_contraction_case1 hW.mem_colStochastic hπ hWπ hμ hL hf_sc hf_sm hα.le
      hα_le w v
  obtain ⟨wStar, ⟨hwStar_fp, hwStar_norm⟩, _⟩ :=
    existsUnique_fixedPoint_and_norm_le hπ hC_pos hα hCα_le hT
  have hLmax_pos : 0 < Lmax := (hL 0).trans_le (Finset.le_sup' L (Finset.mem_univ 0))
  have hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖ := fun i x y ↦
    ((hf_sm i).lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' L (Finset.mem_univ i)) (norm_nonneg _))
  obtain ⟨a, ha_pos, hy_err⟩ := exists_inv_gpY_sub_le_mul_pow hW
  have hρ0 : 0 ≤ ρ := piOpNorm_nonneg _
  have hρ1 : ρ < 1 := piOpNorm_sub_wInfty_lt_one hW
  have hP : ∀ t w, piVecNorm π (pertOp W π g t w) ≤ a * Lmax * ρ ^ t * piVecNorm π w :=
    fun t w ↦ pertOp_piVecNorm_le hW.mem_colStochastic hπ hWπ hLmax_pos.le hg_lip ha_pos.le hρ0
      hy_err t w
  have hR_nn : 0 ≤ R := mul_nonneg (div_nonneg zero_le_one hC_pos.le) (piVecNorm_nonneg _ _)
  obtain ⟨q, hq0, hq1, K, hK_nn, hbd⟩ :=
    exists_linear_bound_gpW_sub_fixedPoint hπ hC_pos hα hα_le hCα₀
      (mul_nonneg ha_pos.le hLmax_pos.le) hR_nn hρ0 hρ1 hwStar_fp hwStar_norm hT hP w₀
  have hxStar_avg := (isMinOn_sum_iff_isMinOn_avg f xStar).mp hxStar_min
  have hwStar_opt : piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      α * neighConst :=
    piVecNorm_fixedPoint_sub_kronVec_opt_le_case1 hW hμ hL hf_sc hf_sm hα hα_le hwStar_fp
      hwStar_norm hxStar_avg
  refine ⟨wStar, hwStar_fp, hwStar_norm, q, hq0, hq1, K, hK_nn, fun t ↦ ?_⟩
  refine ⟨hbd t, ?_⟩
  have htri :=
    piVecNorm_sub_le_add hπ (gpW W g α w₀ t) wStar (kronVec (fun i ↦ (n : ℝ) * π i) xStar)
  exact htri.trans (add_le_add (hbd t) hwStar_opt)

private noncomputable def case1NeighConst [NeZero n] (π μ L : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let C := case1Rate π μ L
  let ρ := piOpNorm π (W - wInfty π)
  let Lmax := Finset.univ.sup' Finset.univ_nonempty L
  let μbar := (n : ℝ)⁻¹ * ∑ k : Fin n, μ k
  let Lbar := (n : ℝ)⁻¹ * ∑ k : Fin n, L k
  let γ := μbar * Lbar / (μbar + Lbar)
  let πmin := Finset.univ.inf' Finset.univ_nonempty π
  let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
  let Q := piVecNorm π (fun j ↦ g j 0)
  (ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
    (Lmax * R / ((n : ℝ) * πmin) + Q)

private lemma case1_z_convergence_aux [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, f k x) Set.univ xStar)
    (w : ℝ → (Fin n → EuclideanSpace ℝ (Fin d)) → ℕ → Fin n → EuclideanSpace ℝ (Fin d))
    (hw_bound : ∀ α : ℝ, 0 < α → α ≤ case1StepBound hW.perronVec μ L →
      ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
        ∃ wStar : Fin n → EuclideanSpace ℝ (Fin d),
          gradPushOp W hW.perronVec g α wStar = wStar ∧
          piVecNorm hW.perronVec wStar ≤
            (1 / case1Rate hW.perronVec μ L) * piVecNorm hW.perronVec (mixOp W (fun j ↦ g j 0)) ∧
          ∃ q_w : ℝ, 0 < q_w ∧ q_w < 1 ∧ ∃ K_w : ℝ, 0 ≤ K_w ∧
            ∀ t : ℕ, piVecNorm hW.perronVec (w α x₀ t - wStar) ≤ K_w * q_w ^ t) :
    let π := hW.perronVec
    let α₀ := case1StepBound π μ L
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
        ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
          ∀ t : ℕ, ∀ k : Fin n,
            ‖(gpY W t k)⁻¹ • w α x₀ t k - xStar‖ ≤ K₁ * q ^ t + K₂ * α := by
  intro π α₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hC_pos : 0 < case1Rate π μ L := case1Rate_pos hπ hμ hL
  have hR_nn : 0 ≤ (1 / case1Rate π μ L) * piVecNorm π (mixOp W (fun j ↦ g j 0)) :=
    mul_nonneg (div_nonneg zero_le_one hC_pos.le) (piVecNorm_nonneg _ _)
  have hρ0 : 0 ≤ piOpNorm π (W - wInfty π) := piOpNorm_nonneg _
  have hρ1 : piOpNorm π (W - wInfty π) < 1 := piOpNorm_sub_wInfty_lt_one hW
  have hμbar_pos : 0 < (n : ℝ)⁻¹ * ∑ k : Fin n, μ k :=
    mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun k _ ↦ hμ k) Finset.univ_nonempty)
  have hLbar_pos : 0 < (n : ℝ)⁻¹ * ∑ k : Fin n, L k :=
    mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun k _ ↦ hL k) Finset.univ_nonempty)
  have hγ_pos : 0 < ((n : ℝ)⁻¹ * ∑ k : Fin n, μ k) * ((n : ℝ)⁻¹ * ∑ k : Fin n, L k) /
      ((n : ℝ)⁻¹ * ∑ k : Fin n, μ k + (n : ℝ)⁻¹ * ∑ k : Fin n, L k) :=
    div_pos (mul_pos hμbar_pos hLbar_pos) (add_pos hμbar_pos hLbar_pos)
  have hLmax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty L :=
    (hL 0).trans_le (Finset.le_sup' L (Finset.mem_univ 0))
  have hπmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty π :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hπ k
  have hneigh_nn : 0 ≤ case1NeighConst π μ L W g := by
    unfold case1NeighConst
    refine mul_nonneg (mul_nonneg (div_nonneg hρ0 (sub_pos.mpr hρ1).le) (by positivity)) ?_
    exact add_nonneg (div_nonneg (mul_nonneg hLmax_pos.le hR_nn) (mul_pos hn_pos hπmin_pos).le)
      (piVecNorm_nonneg _ _)
  refine ⟨((n : ℝ) * Finset.univ.inf' Finset.univ_nonempty π)⁻¹ * case1NeighConst π μ L W g,
    mul_nonneg (inv_nonneg.mpr (mul_pos hn_pos hπmin_pos).le) hneigh_nn,
    fun α hα hα_le x₀ ↦ ?_⟩
  obtain ⟨wStar, hwStar_fp, hwStar_norm, q_w, hqw0, hqw1, K_w, hKw_nn, hw_bd⟩ :=
    hw_bound α hα hα_le x₀
  have hxStar_avg := (isMinOn_sum_iff_isMinOn_avg f xStar).mp hxStar_min
  have hwStar_opt : piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      α * case1NeighConst π μ L W g := by
    unfold case1NeighConst
    exact piVecNorm_fixedPoint_sub_kronVec_opt_le_case1 hW hμ hL hf_sc hf_sm hα hα_le
      hwStar_fp hwStar_norm hxStar_avg
  exact linear_convergence_z_of_w_and_wStar hW hR_nn hqw0 hqw1 hKw_nn
    hw_bd hwStar_norm hwStar_opt

/-- Linear convergence of normalized iterates `gpZ` in the strongly convex smooth setting:
there exists a neighborhood constant `K₂ ≥ 0` (independent of `α` and `w₀`) such that for every
$\alpha \in (0, \alpha_0]$ ($\alpha_0 = \min_k \frac{2 n \pi_k}{L_k + \mu_k}$) and every initial
`w₀`, the iterates `gpZ W g α w₀ t k` satisfy `‖z_k(t) - x_*‖ ≤ K₁ q^t + K₂ α` for some
`q ∈ (0, 1)` and `K₁ ≥ 0`. -/
theorem gpZ_linear_convergence_case1 [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, f k x) Set.univ xStar) :
    let π := hW.perronVec
    let α₀ := case1StepBound π μ L
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ w₀ : Fin n → EuclideanSpace ℝ (Fin d),
        ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
          ∀ t : ℕ, ∀ k : Fin n, ‖gpZ W g α w₀ t k - xStar‖ ≤ K₁ * q ^ t + K₂ * α :=
  case1_z_convergence_aux hW hμ hL hf_sc hf_sm hxStar_min (fun α w₀ t ↦ gpW W g α w₀ t)
    fun α hα hα_le w₀ ↦ by
      obtain ⟨wStar, hfp, hnorm, q, hq0, hq1, K, hK, hbd⟩ :=
        gpW_linear_convergence_case1 hW hμ hL hf_sc hf_sm hxStar_min hα hα_le w₀
      exact ⟨wStar, hfp, hnorm, q, hq0, hq1, K, hK, fun t ↦ (hbd t).1⟩

/-- Linear convergence of $x_0$-initialized gradient-push iterates `gpZ12` in the strongly
convex smooth setting: there exists a neighborhood constant `K₂ ≥ 0` (independent of `α` and `x₀`)
such that for every $\alpha \in (0, \alpha_0]$
($\alpha_0 = \min_k \frac{2 n \pi_k}{L_k + \mu_k}$) and every initial `x₀`, the iterates
`gpZ12 W g α x₀ t k` converge linearly to a `(K₂ * α)`-neighborhood of `xStar`. -/
theorem gpZ12_linear_convergence_case1 [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, f k x) Set.univ xStar) :
    let π := hW.perronVec
    let α₀ := case1StepBound π μ L
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
        ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
          ∀ t : ℕ, ∀ k : Fin n, ‖gpZ12 W g α x₀ t k - xStar‖ ≤ K₁ * q ^ t + K₂ * α := by
  refine case1_z_convergence_aux hW hμ hL hf_sc hf_sm hxStar_min (fun α x₀ t ↦ gpW12 W g α x₀ t)
    fun α hα hα_le x₀ ↦ ?_
  have hπ : ∀ k, 0 < hW.perronVec k := hW.perronVec_pos
  have hWπ : W *ᵥ hW.perronVec = hW.perronVec := hW.mulVec_perronVec
  let π := hW.perronVec
  let α₀ := case1StepBound π μ L
  let C := case1Rate π μ L
  let Lmax := Finset.univ.sup' Finset.univ_nonempty L
  let ρ := piOpNorm π (W - wInfty π)
  have hα₀_pos : 0 < α₀ := case1StepBound_pos hπ hμ hL
  have hC_pos : 0 < C := case1Rate_pos hπ hμ hL
  have hCα₀ : C * α₀ < 1 :=
    (case1Rate_mul_le_half hπ hμ hL hα₀_pos.le le_rfl).trans_lt (by norm_num)
  have hCα_le : C * α ≤ 1 := case1Rate_mul_le_one hπ hμ hL hα.le hα_le
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ gradPushOp_contraction_case1 hW.mem_colStochastic hπ hWπ hμ hL hf_sc hf_sm hα.le
      hα_le w v
  obtain ⟨wStar, ⟨hwStar_fp, hwStar_norm⟩, _⟩ :=
    existsUnique_fixedPoint_and_norm_le hπ hC_pos hα hCα_le hT
  have hLmax_pos : 0 < Lmax := (hL 0).trans_le (Finset.le_sup' L (Finset.mem_univ 0))
  have hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖ := fun i x y ↦
    ((hf_sm i).lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' L (Finset.mem_univ i)) (norm_nonneg _))
  obtain ⟨a, ha_pos, hy_err⟩ := exists_inv_gpY_sub_le_mul_pow hW
  have hρ0 : 0 ≤ ρ := piOpNorm_nonneg _
  have hρ1 : ρ < 1 := piOpNorm_sub_wInfty_lt_one hW
  have hP : ∀ t w, piVecNorm π (pertOp W π g t w) ≤ a * Lmax * ρ ^ t * piVecNorm π w :=
    fun t w ↦ pertOp_piVecNorm_le hW.mem_colStochastic hπ hWπ hLmax_pos.le hg_lip ha_pos.le hρ0
      hy_err t w
  have hR_nn : 0 ≤ (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0)) :=
    mul_nonneg (div_nonneg zero_le_one hC_pos.le) (piVecNorm_nonneg _ _)
  obtain ⟨q_w, hqw0, hqw1, K_w, hKw_nn, hw_bd⟩ :=
    exists_linear_bound_gpW12_sub_fixedPoint hπ hC_pos hα hα_le hCα₀
      (mul_nonneg ha_pos.le hLmax_pos.le) hR_nn hρ0 hρ1 hwStar_fp hwStar_norm hT hP x₀
  exact ⟨wStar, hwStar_fp, hwStar_norm, q_w, hqw0, hqw1, K_w, hKw_nn, hw_bd⟩

/-- Admissibility lower bound on $\alpha_{GP}$ in Case 1: `case1StepBound hW.perronVec μ L`
satisfies `IsAdmissibleGPStepBound W g xStar`. -/
theorem case1StepBound_isAdmissible [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, f k x) Set.univ xStar) :
    IsAdmissibleGPStepBound W g xStar (case1StepBound hW.perronVec μ L) :=
  ⟨case1StepBound_pos hW.perronVec_pos hμ hL,
    gpZ12_linear_convergence_case1 hW hμ hL hf_sc hf_sm hxStar_min⟩

end MainTheoremCase1

section MainTheoremCase2

variable {n d : ℕ}

/-- Linear convergence of weighted $w$-iterates (`gpW`) in the convex quadratic setting:
under `IsMixingMatrix W`, convex quadratic local costs
$f_k(x) = \frac{1}{2} \langle x, A_k x \rangle + \langle b_k, x \rangle$ with symmetric PSD
$A_k$, and $\mu$-strongly convex aggregate cost $\frac{1}{n} \sum_k f_k$ ($\mu > 0$), for any
$\varepsilon > 0$ and $\alpha_0 = \min_k \frac{2 n \pi_k}{\max \lambda(A_k) + \varepsilon}$, there
exists $\eta \in (0, 1)$ (depending only on $W, A, \varepsilon$) such that for all
$\alpha \in (0, \alpha_0]$ and initial $w_0$, `gpW` converges linearly to the fixed point
$w^\alpha$ and enters an explicit $O(\alpha)$-neighborhood of $n \pi \otimes x_*$. -/
theorem gpW_linear_convergence_case2 [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, quadCost (A k) (b k) x) Set.univ xStar) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    let g := fun k x ↦ quadGrad (A k) (b k) x
    let ρ := piOpNorm π (W - wInfty π)
    let Lbar := (n : ℝ)⁻¹ * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k)
    let Lmax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ quadHessianMaxEig (A k) (hA k))
    let γ := μ * Lbar / (μ + Lbar)
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let Q := piVecNorm π (fun j ↦ g j 0)
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      let C := (1 - η) / α₀
      let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
      let neighConst := (ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
          (Lmax * R / ((n : ℝ) * πmin) + Q)
      ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ w₀ : Fin n → EuclideanSpace ℝ (Fin d),
        ∃ wStar : Fin n → EuclideanSpace ℝ (Fin d),
          gradPushOp W π g α wStar = wStar ∧
          piVecNorm π wStar ≤ R ∧
          ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ,
            piVecNorm π (gpW W g α w₀ t - wStar) ≤ K * q ^ t ∧
            piVecNorm π (gpW W g α w₀ t - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
              K * q ^ t + α * neighConst := by
  intro π α₀ g ρ Lbar Lmax γ πmin Q
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hWπ : W *ᵥ π = π := hW.mulVec_perronVec
  have hα₀_pos : 0 < α₀ := quadStepBound_pos hπ A hA hε
  obtain ⟨η, hη0, hη1, hcontr⟩ := gradPushOp_contraction_case2 hW hA b hμ hf_sc hε
  refine ⟨η, hη0, hη1, fun α hα hα_le w₀ ↦ ?_⟩
  let C := (1 - η) / α₀
  let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
  let neighConst := (ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
      (Lmax * R / ((n : ℝ) * πmin) + Q)
  have hC_pos : 0 < C := div_pos (sub_pos.mpr hη1) hα₀_pos
  have hCα₀ : C * α₀ < 1 := by
    have h1 : C * α₀ = 1 - η := div_mul_cancel₀ _ hα₀_pos.ne'
    linarith
  have hCα_le : C * α ≤ 1 := (mul_le_mul_of_nonneg_left hα_le hC_pos.le).trans hCα₀.le
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ hcontr α hα.le hα_le w v
  obtain ⟨wStar, ⟨hwStar_fp, hwStar_norm⟩, _⟩ :=
    existsUnique_fixedPoint_and_norm_le hπ hC_pos hα hCα_le hT
  have hLmax_nn : 0 ≤ Lmax :=
    (quadHessianMaxEig_nonneg (hA 0)).trans
      (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ 0))
  have hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖ := fun i x y ↦
    ((convexOn_and_hasLipschitzGrad_quadCost (hA i) (b i)).2.lipschitz x y).trans
      (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ i))
        (norm_nonneg _))
  obtain ⟨a, ha_pos, hy_err⟩ := exists_inv_gpY_sub_le_mul_pow hW
  have hρ0 : 0 ≤ ρ := piOpNorm_nonneg _
  have hρ1 : ρ < 1 := piOpNorm_sub_wInfty_lt_one hW
  have hP : ∀ t w, piVecNorm π (pertOp W π g t w) ≤ a * Lmax * ρ ^ t * piVecNorm π w :=
    fun t w ↦ pertOp_piVecNorm_le hW.mem_colStochastic hπ hWπ hLmax_nn hg_lip ha_pos.le hρ0
      hy_err t w
  have hR_nn : 0 ≤ R := mul_nonneg (div_nonneg zero_le_one hC_pos.le) (piVecNorm_nonneg _ _)
  obtain ⟨q, hq0, hq1, K, hK_nn, hbd⟩ :=
    exists_linear_bound_gpW_sub_fixedPoint hπ hC_pos hα hα_le hCα₀
      (mul_nonneg ha_pos.le hLmax_nn) hR_nn hρ0 hρ1 hwStar_fp hwStar_norm hT hP w₀
  have hxStar_avg := (isMinOn_sum_iff_isMinOn_avg (fun k x ↦ quadCost (A k) (b k) x) xStar).mp
    hxStar_min
  have hwStar_opt : piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      α * neighConst :=
    piVecNorm_fixedPoint_sub_kronVec_opt_le_case2 hW hA b hμ hε hf_sc hα hα_le hwStar_fp
      hwStar_norm hxStar_avg
  refine ⟨wStar, hwStar_fp, hwStar_norm, q, hq0, hq1, K, hK_nn, fun t ↦ ?_⟩
  refine ⟨hbd t, ?_⟩
  have htri :=
    piVecNorm_sub_le_add hπ (gpW W g α w₀ t) wStar (kronVec (fun i ↦ (n : ℝ) * π i) xStar)
  exact htri.trans (add_le_add (hbd t) hwStar_opt)

private noncomputable def case2NeighConst [NeZero n] (π : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d)) (μ ε η : ℝ) : ℝ :=
  let α₀ := quadStepBound π A hA ε
  let g := fun k x ↦ quadGrad (A k) (b k) x
  let ρ := piOpNorm π (W - wInfty π)
  let Lbar := (n : ℝ)⁻¹ * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k)
  let Lmax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ quadHessianMaxEig (A k) (hA k))
  let γ := μ * Lbar / (μ + Lbar)
  let πmin := Finset.univ.inf' Finset.univ_nonempty π
  let Q := piVecNorm π (fun j ↦ g j 0)
  let C := (1 - η) / α₀
  let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
  (ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
    (Lmax * R / ((n : ℝ) * πmin) + Q)

private lemma case2_z_convergence_aux [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, quadCost (A k) (b k) x) Set.univ xStar)
    (w : ℝ → (Fin n → EuclideanSpace ℝ (Fin d)) → ℕ → Fin n → EuclideanSpace ℝ (Fin d))
    (hw_bound : ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ α : ℝ, 0 < α → α ≤ quadStepBound hW.perronVec A hA ε →
        ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
          ∃ wStar : Fin n → EuclideanSpace ℝ (Fin d),
            gradPushOp W hW.perronVec (fun k x ↦ quadGrad (A k) (b k) x) α wStar = wStar ∧
            piVecNorm hW.perronVec wStar ≤
              (1 / ((1 - η) / quadStepBound hW.perronVec A hA ε)) *
                piVecNorm hW.perronVec (mixOp W (fun j ↦ quadGrad (A j) (b j) 0)) ∧
            ∃ q_w : ℝ, 0 < q_w ∧ q_w < 1 ∧ ∃ K_w : ℝ, 0 ≤ K_w ∧
              ∀ t : ℕ, piVecNorm hW.perronVec (w α x₀ t - wStar) ≤ K_w * q_w ^ t) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
        ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
          ∀ t : ℕ, ∀ k : Fin n,
            ‖(gpY W t k)⁻¹ • w α x₀ t k - xStar‖ ≤ K₁ * q ^ t + K₂ * α := by
  intro π α₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hα₀_pos : 0 < α₀ := quadStepBound_pos hπ A hA hε
  obtain ⟨η, _, hη1, hw_conv⟩ := hw_bound
  have hC_pos : 0 < (1 - η) / α₀ := div_pos (sub_pos.mpr hη1) hα₀_pos
  have hR_nn : 0 ≤ (1 / ((1 - η) / α₀)) *
      piVecNorm π (mixOp W (fun j ↦ quadGrad (A j) (b j) 0)) :=
    mul_nonneg (div_nonneg zero_le_one hC_pos.le) (piVecNorm_nonneg _ _)
  have hρ0 : 0 ≤ piOpNorm π (W - wInfty π) := piOpNorm_nonneg _
  have hρ1 : piOpNorm π (W - wInfty π) < 1 := piOpNorm_sub_wInfty_lt_one hW
  have havg_sm := hasLipschitzGrad_avg_quadCost hA b
  have hLbar_pos : 0 < (n : ℝ)⁻¹ * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k) :=
    hμ.trans_le (hf_sc.le_of_hasLipschitzGrad havg_sm)
  have hγ_pos : 0 < μ * ((n : ℝ)⁻¹ * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k)) /
      (μ + (n : ℝ)⁻¹ * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k)) :=
    div_pos (mul_pos hμ hLbar_pos) (add_pos hμ hLbar_pos)
  have hLmax_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ quadHessianMaxEig (A k) (hA k)) :=
    (quadHessianMaxEig_nonneg (hA 0)).trans
      (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ 0))
  have hπmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty π :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hπ k
  have hneigh_nn : 0 ≤ case2NeighConst π W A hA b μ ε η := by
    unfold case2NeighConst
    refine mul_nonneg (mul_nonneg (div_nonneg hρ0 (sub_pos.mpr hρ1).le) (by positivity)) ?_
    exact add_nonneg (div_nonneg (mul_nonneg hLmax_nn hR_nn) (mul_pos hn_pos hπmin_pos).le)
      (piVecNorm_nonneg _ _)
  refine ⟨((n : ℝ) * Finset.univ.inf' Finset.univ_nonempty π)⁻¹ *
      case2NeighConst π W A hA b μ ε η,
    mul_nonneg (inv_nonneg.mpr (mul_pos hn_pos hπmin_pos).le) hneigh_nn,
    fun α hα hα_le x₀ ↦ ?_⟩
  obtain ⟨wStar, hwStar_fp, hwStar_norm, q_w, hqw0, hqw1, K_w, hKw_nn, hw_bd⟩ :=
    hw_conv α hα hα_le x₀
  have hxStar_avg := (isMinOn_sum_iff_isMinOn_avg (fun k x ↦ quadCost (A k) (b k) x) xStar).mp
    hxStar_min
  have hwStar_opt : piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      α * case2NeighConst π W A hA b μ ε η := by
    unfold case2NeighConst
    exact piVecNorm_fixedPoint_sub_kronVec_opt_le_case2 hW hA b hμ hε hf_sc hα hα_le
      hwStar_fp hwStar_norm hxStar_avg
  exact linear_convergence_z_of_w_and_wStar hW hR_nn hqw0 hqw1 hKw_nn
    hw_bd hwStar_norm hwStar_opt

/-- Linear convergence of normalized iterates `gpZ` in the convex quadratic setting:
there exists a neighborhood constant `K₂ ≥ 0` (independent of `α` and `w₀`) such that for every
$\alpha \in (0, \alpha_0]$ ($\alpha_0 = \min_k \frac{2 n \pi_k}{\max \lambda(A_k) + \varepsilon}$)
and every initial `w₀`, the iterates `gpZ W (fun k x ↦ quadGrad (A k) (b k) x) α w₀ t k` converge
linearly to a `(K₂ * α)`-neighborhood of `xStar`. -/
theorem gpZ_linear_convergence_case2 [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, quadCost (A k) (b k) x) Set.univ xStar) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    let g := fun k x ↦ quadGrad (A k) (b k) x
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ w₀ : Fin n → EuclideanSpace ℝ (Fin d),
        ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
          ∀ t : ℕ, ∀ k : Fin n, ‖gpZ W g α w₀ t k - xStar‖ ≤ K₁ * q ^ t + K₂ * α := by
  refine case2_z_convergence_aux hW hA b hμ hf_sc hε hxStar_min
    (fun α w₀ t ↦ gpW W (fun k x ↦ quadGrad (A k) (b k) x) α w₀ t) ?_
  obtain ⟨η, hη0, hη1, hw⟩ := gpW_linear_convergence_case2 hW hA b hμ hf_sc hε hxStar_min
  refine ⟨η, hη0, hη1, fun α hα hα_le w₀ ↦ ?_⟩
  obtain ⟨wStar, hfp, hnorm, q, hq0, hq1, K, hK, hbd⟩ := hw α hα hα_le w₀
  exact ⟨wStar, hfp, hnorm, q, hq0, hq1, K, hK, fun t ↦ (hbd t).1⟩

/-- Linear convergence of $x_0$-initialized gradient-push iterates `gpZ12` in the convex
quadratic setting: there exists a neighborhood constant `K₂ ≥ 0` (independent of `α` and `x₀`)
such that for every $\alpha \in (0, \alpha_0]$
($\alpha_0 = \min_k \frac{2 n \pi_k}{\max \lambda(A_k) + \varepsilon}$) and every initial `x₀`, the
iterates `gpZ12 W (fun k x ↦ quadGrad (A k) (b k) x) α x₀ t k` converge linearly to a
`(K₂ * α)`-neighborhood of `xStar`. -/
theorem gpZ12_linear_convergence_case2 [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, quadCost (A k) (b k) x) Set.univ xStar) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    let g := fun k x ↦ quadGrad (A k) (b k) x
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
        ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
          ∀ t : ℕ, ∀ k : Fin n, ‖gpZ12 W g α x₀ t k - xStar‖ ≤ K₁ * q ^ t + K₂ * α := by
  refine case2_z_convergence_aux hW hA b hμ hf_sc hε hxStar_min
    (fun α x₀ t ↦ gpW12 W (fun k x ↦ quadGrad (A k) (b k) x) α x₀ t) ?_
  have hπ : ∀ k, 0 < hW.perronVec k := hW.perronVec_pos
  have hWπ : W *ᵥ hW.perronVec = hW.perronVec := hW.mulVec_perronVec
  let π := hW.perronVec
  let α₀ := quadStepBound π A hA ε
  let g := fun k x ↦ quadGrad (A k) (b k) x
  have hα₀_pos : 0 < α₀ := quadStepBound_pos hπ A hA hε
  obtain ⟨η, hη0, hη1, hcontr⟩ := gradPushOp_contraction_case2 hW hA b hμ hf_sc hε
  refine ⟨η, hη0, hη1, fun α hα hα_le x₀ ↦ ?_⟩
  let C := (1 - η) / α₀
  let Lmax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ quadHessianMaxEig (A k) (hA k))
  let ρ := piOpNorm π (W - wInfty π)
  have hC_pos : 0 < C := div_pos (sub_pos.mpr hη1) hα₀_pos
  have hCα₀ : C * α₀ < 1 := by
    have h1 : C * α₀ = 1 - η := div_mul_cancel₀ _ hα₀_pos.ne'
    linarith
  have hCα_le : C * α ≤ 1 := (mul_le_mul_of_nonneg_left hα_le hC_pos.le).trans hCα₀.le
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ hcontr α hα.le hα_le w v
  obtain ⟨wStar, ⟨hwStar_fp, hwStar_norm⟩, _⟩ :=
    existsUnique_fixedPoint_and_norm_le hπ hC_pos hα hCα_le hT
  have hLmax_nn : 0 ≤ Lmax :=
    (quadHessianMaxEig_nonneg (hA 0)).trans
      (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ 0))
  have hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖ := fun i x y ↦
    ((convexOn_and_hasLipschitzGrad_quadCost (hA i) (b i)).2.lipschitz x y).trans
      (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ i))
        (norm_nonneg _))
  obtain ⟨a, ha_pos, hy_err⟩ := exists_inv_gpY_sub_le_mul_pow hW
  have hρ0 : 0 ≤ ρ := piOpNorm_nonneg _
  have hρ1 : ρ < 1 := piOpNorm_sub_wInfty_lt_one hW
  have hP : ∀ t w, piVecNorm π (pertOp W π g t w) ≤ a * Lmax * ρ ^ t * piVecNorm π w :=
    fun t w ↦ pertOp_piVecNorm_le hW.mem_colStochastic hπ hWπ hLmax_nn hg_lip ha_pos.le hρ0
      hy_err t w
  have hR_nn : 0 ≤ (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0)) :=
    mul_nonneg (div_nonneg zero_le_one hC_pos.le) (piVecNorm_nonneg _ _)
  obtain ⟨q_w, hqw0, hqw1, K_w, hKw_nn, hw_bd⟩ :=
    exists_linear_bound_gpW12_sub_fixedPoint hπ hC_pos hα hα_le hCα₀
      (mul_nonneg ha_pos.le hLmax_nn) hR_nn hρ0 hρ1 hwStar_fp hwStar_norm hT hP x₀
  exact ⟨wStar, hwStar_fp, hwStar_norm, q_w, hqw0, hqw1, K_w, hKw_nn, hw_bd⟩

/-- Admissibility lower bound on $\alpha_{GP}$ in Case 2: `quadStepBound hW.perronVec A hA ε`
satisfies `IsAdmissibleGPStepBound W (fun k x ↦ quadGrad (A k) (b k) x) xStar`. -/
theorem quadStepBound_isAdmissible [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, quadCost (A k) (b k) x) Set.univ xStar) :
    IsAdmissibleGPStepBound W (fun k x ↦ quadGrad (A k) (b k) x) xStar
      (quadStepBound hW.perronVec A hA ε) :=
  ⟨quadStepBound_pos hW.perronVec_pos A hA hε,
    gpZ12_linear_convergence_case2 hW hA b hμ hf_sc hε hxStar_min⟩

end MainTheoremCase2

end Papers.arxiv_2407_13564
