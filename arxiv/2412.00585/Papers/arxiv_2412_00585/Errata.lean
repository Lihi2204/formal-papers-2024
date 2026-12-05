module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Primal-dual proximal bundle
   and conditional gradient methods for convex problems", arXiv:2412.00585,
   https://arxiv.org/abs/2412.00585, DOI: https://doi.org/10.1007/s10107-025-02307-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00585.Basic
public import Papers.arxiv_2412_00585.CompositeSubgradientSpp
public import Papers.arxiv_2412_00585.ConditionalGradientDuality
public import Papers.arxiv_2412_00585.MatrixGameExactSolver
public import Papers.arxiv_2412_00585.PrimalDualProxBundle
public import Papers.arxiv_2412_00585.PrimalDualSubgradient
public import Papers.arxiv_2412_00585.SaddlePointBasic

/-!
# Counterexamples for Compiled-Source Discrepancies in `arXiv:2412.00585`

Provides compiling counterexamples on canonical carriers satisfying all standing paper assumptions
for each discrepancy documented in `README.md#formalization-notes`:

* `Papers.arxiv_2412_00585.errata_pbSpp_ippf_delta_half_counterexample` (Proposition 4.6): shows
  `\|x_1 - \tilde x_1\|^2 + \|y_1 - \tilde y_1\|^2 + 2 \lambda_1 \varepsilon_1 = 1 >
  \lambda_1 \bar\varepsilon / 2 = 1/2` when `t_1^x = t_1^y = \bar\varepsilon / 4 = 1/4`
  (`\lambda_1 = \bar\varepsilon = 1`), confirming `\delta_k = \lambda_k \bar\varepsilon`.
* `Papers.arxiv_2412_00585.errata_unrestricted_partial_conjugate_top` (Lemma C.3): shows that on
  the Section 5 Matching Pennies game over `\Delta_2 \times \Delta_2`, the unrestricted partial
  conjugate `f(\cdot, y_1)^*(s_1^x)` equals `\top`, whereas the domain-restricted conjugate
  `sppDomSliceX` is finite.
* `Papers.arxiv_2412_00585.errata_pdpb_noninteger_horizon_exceeds_ten_eps` (Proposition 2.7):
  shows that when `2 d_0^2 / (\lambda \bar\varepsilon) \in (1, 2)` is non-integer
  (`\lambda = 1001/1000`, `d_0 = 1`, `\bar\varepsilon = 1`), a genuine 3-step one-cut `IsPdcpRun`
  with `\tau_j = j / (j + 2)` couples via `IsPdpbRun.of_pdcpCycles` into a valid `IsPdpbRun`
  whose unique integer index `1 \le k \le 2 d_0^2 / (\lambda \bar\varepsilon)` (`k = 1`) has
  constrained primal-dual gap `1001/100 > 10 \bar\varepsilon` (while remaining
  `\le 19 \bar\varepsilon` per `pdpb_outer_complexity_floor`).
* `Papers.arxiv_2412_00585.errata_pds_zero_d0_leaves_ball` (Lemma B.4 / Theorem B.5): shows that
  when `\hat x_0 = x_0^*` (`d_0 = 0`, so `256 M^2 d_0^2 / \bar\varepsilon^2 = 0 < 1`) and
  `f'(\hat x_0) \ne 0`, the first PDS iterate `\hat x_1` leaves `Q = B(\hat x_0, 4 d_0)`.
* `Papers.arxiv_2412_00585.errata_cg_subproblem_nonunique_argmin` (Theorem 3.1): shows that for
  nonsmooth `f(x) = |x|`, the linear-composite CG subproblem
  `\min_z \{-\langle x_1, z \rangle + f^*(z)\}` at `x_1 = 0` has non-unique minimizers `[-1, 1]`,
  allowing a valid `IsCgRun` iterate `\bar z_1 = 1 \ne -1 = f'(x_1)`.
* `Papers.arxiv_2412_00585.errata_cg_converge_fails_without_zbar_bound` (Theorem 3.4): shows that
  without `\|\bar z_j\| \le M`, a valid `IsCgRun` with `\tau_j = j / (j + 2)` can violate
  `\label{ineq:CG-convergence}` at `j = 2` (`32 / 3 > 4`).
* `Papers.arxiv_2412_00585.errata_cg_adaptive_fails_without_zbar_bound` (Section 3.2): shows that
  without `\|\bar z_j\| \le M`, a valid adaptive `IsCgRun` with `\tau_j = \alpha_j` can violate
  `\label{ineq:CG-convergence}` at `j = 40` (`\ge 1 / 4 > 1 / 5`).
* `Papers.arxiv_2412_00585.errata_linf_subdiff_needs_sign_off_nonneg` (Section 5): shows that off
  the nonnegative orthant (`x = (-1, 0)`), omitting sign factors in `\partial \|x\|_\infty`
  violates the subgradient inequality.

## Source correspondence

Read against `main.tex` (`arXiv:2412.00585`) and
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Set
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00585

private lemma eq_top_of_forall_coe_le {x : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ x) : x = ⊤ := by
  cases x with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe a =>
    have ha := EReal.coe_le_coe_iff.mp (h (a + 1))
    linarith
  | top => rfl

private lemma isClosedConvex_charIndicator_Icc_one :
    IsClosedConvex (VariationalAnalysis.charIndicator (Icc (-1 : ℝ) 1)) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun x ↦ VariationalAnalysis.charIndicator_ne_bot _ x,
      ⟨0, by rw [VariationalAnalysis.charIndicator_of_mem (by norm_num)]; exact EReal.zero_ne_top⟩⟩,
    ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    have hp_mem : p.1 ∈ Icc (-1 : ℝ) 1 := by
      by_contra hnot
      rw [VariationalAnalysis.charIndicator_of_notMem hnot, top_le_iff] at hp
      exact EReal.coe_ne_top _ hp
    have hq_mem : q.1 ∈ Icc (-1 : ℝ) 1 := by
      by_contra hnot
      rw [VariationalAnalysis.charIndicator_of_notMem hnot, top_le_iff] at hq
      exact EReal.coe_ne_top _ hq
    rw [VariationalAnalysis.charIndicator_of_mem hp_mem] at hp
    rw [VariationalAnalysis.charIndicator_of_mem hq_mem] at hq
    have hcomb : a * p.1 + b * q.1 ∈ Icc (-1 : ℝ) 1 :=
      convex_Icc (-1 : ℝ) 1 hp_mem hq_mem ha hb hab
    rw [VariationalAnalysis.charIndicator_of_mem hcomb]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
    nlinarith
  · intro x y hy
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [VariationalAnalysis.charIndicator_of_mem hx] at hy
      exact Filter.Eventually.of_forall fun u ↦
        lt_of_lt_of_le hy (VariationalAnalysis.charIndicator_nonneg _ u)
    · rw [VariationalAnalysis.charIndicator_of_notMem hx] at hy
      filter_upwards [(isClosed_Icc (a := (-1 : ℝ)) (b := 1)).isOpen_compl.mem_nhds hx] with u hu
      rwa [VariationalAnalysis.charIndicator_of_notMem hu]

private lemma isClosedConvex_zero_real : IsClosedConvex (fun _ : ℝ ↦ (0 : EReal)) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩, ?_,
    continuous_const.lowerSemicontinuous⟩
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at hp hq ⊢
  nlinarith

private lemma isClosedConvex_abs_ereal :
    IsClosedConvex (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_,
    (EReal.continuous_coe_iff.mpr continuous_abs).lowerSemicontinuous⟩
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
  calc |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
    _ = a * |p.1| + b * |q.1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * p.2 + b * q.2 := by nlinarith

private lemma isCncoOracle_abs_neg_zero :
    let f : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
    let h : ℝ → EReal := fun _ ↦ 0
    let f' : ℝ → ℝ := fun x ↦ by classical exact if 0 < x then 1 else -1
    IsCncoOracle f h f' 1 := by
  intro f h f'
  rw [isCncoOracle_iff]
  refine ⟨isClosedConvex_abs_ereal, isClosedConvex_zero_real,
    fun _ _ ↦ EReal.coe_ne_top _, zero_lt_one, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun u ↦ ?_⟩
    simp only [f, f', innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    split_ifs with hx
    · rw [abs_of_pos hx]; linarith [le_abs_self u]
    · rw [abs_of_nonpos (not_lt.mp hx)]; linarith [neg_le_abs u]
  · simp only [f', Real.norm_eq_abs]; split_ifs <;> norm_num

/-- **Erratum 1 counterexample**:
On `H₁ = H₂ = ℝ` with `f = 0`, `h₁ = h₂ = I_{[-1, 1]}` (`IsSppOracle` with `M = 1`, `D = 4`),
`x_0 = y_0 = 0`, `\lambda_1 = 1`, `\bar\varepsilon = 1`, `\Gamma_1^x = -\Gamma_1^y = -1/8`,
`x_1 = y_1 = 0`, and `\tilde x_1 = \tilde y_1 = 1/2`, both inner termination bounds
`t_1^x \le \bar\varepsilon / 4` and `t_1^y \le \bar\varepsilon / 4` hold, yet `IsIppfStep` fails
at `\delta_1 = \lambda_1 \bar\varepsilon / 2` because `\|x_1 - \tilde x_1\|^2 + \|y_1 -
\tilde y_1\|^2 + 2 \lambda_1 \varepsilon_1 = 1 > 1/2`. -/
theorem errata_pbSpp_ippf_delta_half_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let h : ℝ → EReal := VariationalAnalysis.charIndicator (Icc (-1 : ℝ) 1)
    let Γ : ℝ → EReal := fun _ ↦ ((-1 / 8 : ℝ) : EReal)
    IsSppOracle f h h (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 4 ∧
      IsClosedConvex Γ ∧
      (∀ u, h u ≠ ⊤ → Γ u ≤ (f u 0 : EReal)) ∧
      (∀ v, h v ≠ ⊤ → Γ v ≤ (-f 0 v : EReal)) ∧
      (∀ u, Γ 0 + proxRegularizer h 1 0 0 ≤ Γ u + proxRegularizer h 1 0 u) ∧
      pbSppGapX f h Γ 1 0 0 (1 / 2) 0 ≤ (1 : ℝ) / 4 ∧
      pbSppGapY f h Γ 1 0 0 0 (1 / 2) ≤ (1 : ℝ) / 4 ∧
      ¬ IsIppfStep f h h 0 1
          (pbSppEpsX f h Γ 1 0 0 (1 / 2) 0 + pbSppEpsY f h Γ 1 0 0 0 (1 / 2))
          (1 * (1 : ℝ) / 2) 0 0 (1 / 2) 0 0 (1 / 2) := by
  intro f h Γ
  have hh := isClosedConvex_charIndicator_Icc_one
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h0_eq : h 0 = 0 := VariationalAnalysis.charIndicator_of_mem h0_mem
  have hhalf_eq : h (1 / 2) = 0 := VariationalAnalysis.charIndicator_of_mem hhalf_mem
  have h0_dom : h 0 ≠ ⊤ := by rw [h0_eq]; exact EReal.zero_ne_top
  have horacle : IsSppOracle f h h (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 4 := by
    rw [isSppOracle_iff]
    refine ⟨hh, hh, zero_lt_one, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _; exact convexOn_const 0 hh.convex_dom
    · intro _ _; exact concaveOn_const 0 hh.convex_dom
    · intro _ _ _ _
      refine ⟨fun _ _ ↦ by simp [sppLinX_def, f], fun _ _ ↦ by simp [sppLinY_def, f],
        by norm_num, by norm_num⟩
    · intro u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂
      have mem_of : ∀ w : ℝ, h w ≠ ⊤ → w ∈ Icc (-1 : ℝ) 1 := fun w hw ↦ by
        by_contra hnot
        dsimp only [h] at hw
        exact hw (VariationalAnalysis.charIndicator_of_notMem hnot)
      have m1 := mem_of u₁ hu₁; have m2 := mem_of u₂ hu₂
      have n1 := mem_of v₁ hv₁; have n2 := mem_of v₂ hv₂
      have hsq : ‖WithLp.toLp 2 (u₁, v₁) - WithLp.toLp 2 (u₂, v₂)‖ ^ 2 ≤ 4 ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hf : (WithLp.toLp 2 (u₁, v₁) - WithLp.toLp 2 (u₂, v₂)).fst = u₁ - u₂ := rfl
        have hs : (WithLp.toLp 2 (u₁, v₁) - WithLp.toLp 2 (u₂, v₂)).snd = v₁ - v₂ := rfl
        rw [hf, hs]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [m1.1, m1.2, m2.1, m2.2, n1.1, n1.2, n2.1, n2.2]
      nlinarith [norm_nonneg (WithLp.toLp 2 (u₁, v₁) - WithLp.toLp 2 (u₂, v₂))]
    · refine ⟨0, 0, h0_dom, h0_dom, fun u hu v hv ↦ ?_⟩
      have mu : u ∈ Icc (-1 : ℝ) 1 := by
        by_contra hnot; dsimp only [h] at hu
        exact hu (VariationalAnalysis.charIndicator_of_notMem hnot)
      have mv : v ∈ Icc (-1 : ℝ) 1 := by
        by_contra hnot; dsimp only [h] at hv
        exact hv (VariationalAnalysis.charIndicator_of_notMem hnot)
      simp [sppObj_def, f, h, VariationalAnalysis.charIndicator_of_mem mu,
        VariationalAnalysis.charIndicator_of_mem mv]
  have hΓ_cc : IsClosedConvex Γ := by
    rw [isClosedConvex_iff]
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_,
      continuous_const.lowerSemicontinuous⟩
    intro p hp q hq a b ha hb hab
    simp only [Γ, Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
      EReal.coe_le_coe_iff] at hp hq ⊢
    have h1 := mul_le_mul_of_nonneg_left hp ha
    have h2 := mul_le_mul_of_nonneg_left hq hb
    linarith
  have hΓ_le : ∀ u : ℝ, Γ u ≤ (0 : EReal) := fun _ ↦ by
    dsimp only [Γ]; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
  have hmin : ∀ u, Γ 0 + proxRegularizer h 1 0 0 ≤ Γ u + proxRegularizer h 1 0 u := fun u ↦ by
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · simp only [Γ, proxRegularizer_def, h0_eq, zero_add]
      have hu_eq : h u = 0 := VariationalAnalysis.charIndicator_of_mem hu
      rw [hu_eq, zero_add]
      simp only [sub_zero, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg u]
    · simp only [proxRegularizer_def]
      have hu_eq : h u = ⊤ := VariationalAnalysis.charIndicator_of_notMem hu
      rw [hu_eq, EReal.top_add_coe]
      dsimp only [Γ]
      rw [EReal.coe_add_top]
      exact le_top
  have hgapX : pbSppGapX f h Γ 1 0 0 (1 / 2) 0 = 1 / 4 := by
    rw [pbSppGapX_def, sppPartialPrimal_def, proxRegularizer_def, h0_eq, hhalf_eq]
    dsimp only [f, Γ]
    norm_num [← EReal.coe_add]
  have hgapY : pbSppGapY f h Γ 1 0 0 0 (1 / 2) = 1 / 4 := by
    rw [pbSppGapY_def, sppPartialDual_def, proxRegularizer_def, h0_eq, hhalf_eq]
    dsimp only [f, Γ]
    norm_num [← EReal.coe_add]
  have hnot_ippf : ¬ IsIppfStep f h h 0 1
      (pbSppEpsX f h Γ 1 0 0 (1 / 2) 0 + pbSppEpsY f h Γ 1 0 0 0 (1 / 2))
      (1 * (1 : ℝ) / 2) 0 0 (1 / 2) 0 0 (1 / 2) := by
    intro hippf
    rw [isIppfStep_iff] at hippf
    have hid := pbSpp_ippf_identity (f := f) (h₁ := h) (h₂ := h) (Γx := Γ) (negΓy := Γ)
      (x_prev := 0) (x_curr := 0) (tx := 1 / 2) (y_prev := 0) (y_curr := 0) (ty := 1 / 2)
      (by norm_num : (0 : ℝ) < 1)
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (hh.ne_bot 0) h0_dom
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (hh.ne_bot 0) h0_dom
    have hineq := hippf.2.2.2.2.2.2.2.2.2.2.2
    rw [hid, hgapX, hgapY] at hineq
    norm_num at hineq
  exact ⟨horacle, hΓ_cc, fun u _ ↦ by simpa [f] using hΓ_le u,
    fun v _ ↦ by simpa [f] using hΓ_le v, hmin, by linarith [hgapX], by linarith [hgapY],
    hnot_ippf⟩

/-- **Erratum 2 counterexample**:
On the unregularized (`\gamma_x = \gamma_y = 0`) Section 5 Matching Pennies game
`f(x, y) = y^\top A x` over `\Delta_2 \times \Delta_2` (satisfying `IsSppOracle` with `M = 2`,
`D = 2`), at `y_0 = (1/2, 1/2)` we have `s_1^x = f_x'(x_0, y_0) = 0`, while at
`y_1 = (1, 0) \in \Delta_2` the unrestricted Fenchel conjugate `f(\cdot, y_1)^*(s_1^x) = \top`
blows up (whereas the domain-restricted `sppDomSliceX` conjugate is finite). -/
theorem errata_unrestricted_partial_conjugate_top :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let f := regMatrixGameF A 0 0
    let h := simplexIndicator 2
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let s₁x := regMatrixGameFx' A 0 y₀ y₀
    IsSppOracle f h h (regMatrixGameFx' A 0) (regMatrixGameFy' A 0) 2 2 ∧
      h y₀ ≠ ⊤ ∧ h y₁ ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun u ↦ (f u y₁ : EReal)) s₁x = ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (sppDomSliceX f h y₁) s₁x ≠ ⊤ := by
  intro A f h y₀ y₁ s₁x
  have hMx : regMatrixGameMx A 0 ≤ 2 := by
    rw [regMatrixGameMx_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 2 ↦ ‖WithLp.toLp 2 (fun j : Fin 2 ↦ A i j)‖) ≤ 2 := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hsq : ‖WithLp.toLp 2 (fun j : Fin 2 ↦ A i j)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin 2 ↦ A i j))]
    linarith
  have hMy : regMatrixGameMy A 0 ≤ 2 := by
    rw [regMatrixGameMy_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 2 ↦ ‖WithLp.toLp 2 (fun i : Fin 2 ↦ A i j)‖) ≤ 2 := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ A i j)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        fin_cases j <;> simp [A, Fin.sum_univ_two] <;> norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 2 ↦ A i j))]
    linarith
  have horacle : IsSppOracle f h h (regMatrixGameFx' A 0) (regMatrixGameFy' A 0) 2 2 :=
    isSppOracle_regMatrixGame A (le_refl 0) (le_refl 0) (by norm_num) hMx hMy
  have hy₀_mem : y₀ ∈ Optimization.stdSimplex (Fin 2) := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [y₀], ?_⟩
    simp only [Fin.sum_univ_two, y₀]; norm_num
  have hy₁_mem : y₁ ∈ Optimization.stdSimplex (Fin 2) := by
    rw [Optimization.mem_stdSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp [y₁], by simp [y₁, Fin.sum_univ_two]⟩
  have hy₀_dom : h y₀ ≠ ⊤ := simplexIndicator_ne_top_iff.mpr hy₀_mem
  have hy₁_dom : h y₁ ≠ ⊤ := simplexIndicator_ne_top_iff.mpr hy₁_mem
  have hs₁x : s₁x = 0 := by
    ext j; fin_cases j <;>
      simp [s₁x, regMatrixGameFx'_def, matMulVecLp_apply, A, y₀, Fin.sum_univ_two]
  have htop : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun u ↦ (f u y₁ : EReal)) s₁x = ⊤ := by
    refine eq_top_of_forall_coe_le fun r ↦ ?_
    set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-r, 0]
    have hval : ((innerₗ (EuclideanSpace ℝ (Fin 2)) u s₁x : ℝ) : EReal) - (f u y₁ : EReal) =
        (r : EReal) := by
      rw [hs₁x]
      simp [f, regMatrixGameF_def, u, y₁, A, Fin.sum_univ_two]
    rw [← hval, TauCeti.fenchelConjugate_apply]
    exact le_iSup (fun w ↦ ((innerₗ _ w s₁x : ℝ) : EReal) - (f w y₁ : EReal)) u
  exact ⟨horacle, hy₀_dom, hy₁_dom, htop, fenchelConjugate_sppDomSliceX_ne_top horacle hy₁_dom s₁x⟩

/-- **Erratum 3 counterexample**:
On `H = ℝ` with `f(x) = \max(8 x, -10 x)` and `h = 0` (`IsCncoOracle` with `M = 10`),
`\hat x_0 = 1`, `x_0^* = 0` (`d_0 = 1`), `\bar\varepsilon = 1`, and `\lambda = 1001/1000 \le
2 d_0^2 / \bar\varepsilon`, every integer iteration count `1 \le k \le 2 d_0^2 / (\lambda
\bar\varepsilon)` satisfies `k = 1`, and a genuine 3-step one-cut `IsPdcpRun` with
`\tau_j = j / (j + 2)` (`pdcpWeight`) terminates at `l_1 = 3` (`s_3 = 2`, `x_3 = -1002/1000`,
`\tilde x_3 = -1/1000`, `t_3 = 1025001 / 2002000 \le 1`), coupling via `IsPdpbRun.of_pdcpCycles`
into a valid `IsPdpbRun` whose ball-constrained primal-dual gap at `k = 1` strictly exceeds
`10 \bar\varepsilon` (`1001/100 > 10`). -/
theorem errata_pdpb_noninteger_horizon_exceeds_ten_eps :
    let f : ℝ → EReal := fun x ↦ ((max (8 * x) (-10 * x) : ℝ) : EReal)
    let h : ℝ → EReal := fun _ ↦ (0 : EReal)
    let f' : ℝ → ℝ := fun x ↦ by classical exact if 0 < x then 8 else -10
    let lam : ℝ := 1001 / 1000
    IsCncoOracle f h f' 10 ∧
      lam ≤ 2 * (1 : ℝ) ^ 2 / 1 ∧
      (∀ u, h u ≠ ⊤ → (f 0 + h 0).toReal ≤ (f u + h u).toReal) ∧
      ‖(0 : ℝ) - 1‖ ≤ 1 ∧
      ∃ (Γ_in : ℕ → ℕ → ℝ → EReal) (x_in tx_in s_in : ℕ → ℕ → ℝ) (l : ℕ → ℕ)
        (Γ : ℕ → ℝ → EReal) (xhat tx s : ℕ → ℝ),
        IsPdpbRun f h lam 1 1 Γ xhat tx s ∧
        xhat 0 = 1 ∧
        (∀ k ≥ 1,
          IsPdcpRun f h f' lam (xhat (k - 1)) pdcpWeight (Γ_in k) (x_in k) (tx_in k) (s_in k) ∧
          1 ≤ l k ∧
          pdcpGap f h lam (xhat (k - 1)) (Γ_in k (l k)) (x_in k (l k)) (tx_in k (l k)) ≤ 1 ∧
          Γ k = Γ_in k (l k) ∧ xhat k = x_in k (l k) ∧ tx k = tx_in k (l k) ∧
          s k = s_in k (l k)) ∧
        l 1 = 3 ∧
        ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 2 * (1 : ℝ) ^ 2 / (lam * 1) →
          ((10 * (1 : ℝ) : ℝ) : EReal) <
            ballConstrainedObjective f h 1 (6 * 1) (avgIcc tx k) +
              TauCeti.fenchelConjugate (innerₗ ℝ) f (avgIcc s k) +
              TauCeti.fenchelConjugate (innerₗ ℝ) (ballConstrainedRegularizer h 1 (6 * 1))
                (-avgIcc s k) := by
  intro f h f' lam
  have hlam : 0 < lam := by norm_num [lam]
  have hf_cc : IsClosedConvex f := by
    rw [isClosedConvex_iff]
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_,
      (EReal.continuous_coe_iff.mpr
        ((continuous_const.mul continuous_id).max
          (continuous_const.mul continuous_id))).lowerSemicontinuous⟩
    intro p hp q hq a b ha hb _
    simp only [f, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    refine max_le ?_ ?_
    · nlinarith [le_max_left (8 * p.1) (-10 * p.1), le_max_left (8 * q.1) (-10 * q.1)]
    · nlinarith [le_max_right (8 * p.1) (-10 * p.1), le_max_right (8 * q.1) (-10 * q.1)]
  have horacle : IsCncoOracle f h f' 10 := by
    rw [isCncoOracle_iff]
    refine ⟨hf_cc, isClosedConvex_zero_real, fun _ _ ↦ EReal.coe_ne_top _, by norm_num,
      fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [TauCeti.mem_subdifferential_iff]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun u ↦ ?_⟩
      simp only [f, f', innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      split_ifs with hx
      · rw [max_eq_left (by linarith)]; linarith [le_max_left (8 * u) (-10 * u)]
      · rw [max_eq_right (by linarith)]; linarith [le_max_right (8 * u) (-10 * u)]
    · simp only [f', Real.norm_eq_abs]; split_ifs <;> norm_num
  have hopt : ∀ u, h u ≠ ⊤ → (f 0 + h 0).toReal ≤ (f u + h u).toReal := fun u _ ↦ by
    simp only [f, h, add_zero, mul_zero, max_self, EReal.coe_zero, EReal.toReal_zero,
      EReal.toReal_coe]
    rcases le_total 0 u with hu | hu
    · exact le_trans (by linarith) (le_max_left (8 * u) (-10 * u))
    · exact le_trans (by linarith) (le_max_right (8 * u) (-10 * u))
  -- General one-cut PDCP constructor on (f, h = 0) from any initial center y₀ : ℝ.
  have hbuild_oneCut : ∀ y₀ : ℝ,
      ∃ (Γc : ℕ → ℝ → EReal) (xc txc sc : ℕ → ℝ),
        IsPdcpRun f h f' lam y₀ pdcpWeight Γc xc txc sc ∧
        (∀ j ≥ 1, ∀ u : ℝ, Γc j u = ((sc j * u : ℝ) : EReal)) ∧
        sc 1 = f' y₀ ∧ xc 1 = y₀ - lam * sc 1 ∧ txc 1 = xc 1 ∧
        ∀ j ≥ 1,
          sc (j + 1) = pdcpWeight j * sc j + (1 - pdcpWeight j) * f' (xc j) ∧
          xc (j + 1) = y₀ - lam * sc (j + 1) ∧
          txc (j + 1) = pdcpWeight j * txc j + (1 - pdcpWeight j) * xc (j + 1) := by
    intro y₀
    let zSeq : ℕ → ℝ := Nat.rec (f' y₀) (fun m prev ↦
      if m = 0 then f' y₀
      else pdcpWeight m * prev + (1 - pdcpWeight m) * f' (y₀ - lam * prev))
    let xc : ℕ → ℝ := fun j ↦ y₀ - lam * zSeq j
    let txc : ℕ → ℝ := Nat.rec (xc 1)
      (fun m prev ↦ if m = 0 then xc 1 else pdcpWeight m * prev + (1 - pdcpWeight m) * xc (m + 1))
    let zbarc : ℕ → ℝ := fun j ↦ f' (xc j)
    have hz1 : zSeq 1 = f' y₀ := rfl
    have hz_succ : ∀ j ≥ 1,
        zSeq (j + 1) = pdcpWeight j * zSeq j + (1 - pdcpWeight j) * f' (xc j) := by
      intro j hj
      cases j with | zero => omega | succ m => simp [zSeq, xc]
    have hdual_eq : ∀ w : ℝ, dualGradNeg h lam y₀ w = y₀ - lam * w := fun w ↦ by
      symm
      rw [dualGradNeg_def,
        eq_proximalOp_iff_isMinOn_inner_add_proxRegularizer isClosedConvex_zero_real hlam]
      refine ⟨EReal.zero_ne_top, fun u ↦ ?_⟩
      simp only [proxRegularizer_def, zero_add, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hsq : 0 ≤ (u - (y₀ - lam * w)) ^ 2 / (2 * lam) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (u * w + (u - y₀) ^ 2 / (2 * lam)) -
          ((y₀ - lam * w) * w + ((y₀ - lam * w) - y₀) ^ 2 / (2 * lam)) =
          (u - (y₀ - lam * w)) ^ 2 / (2 * lam) := by
        field_simp [ne_of_gt hlam]; ring
      linarith
    have hlin_zero : ∀ u x : ℝ, linearization f f' x u = f' x * u := fun u x ↦ by
      rw [linearization_def]
      simp only [f, f', EReal.toReal_coe, RCLike.inner_apply, conj_trivial]
      split_ifs with hx
      · rw [max_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith)]; ring
    have hmod_eq : ∀ j ≥ 1, ∀ u : ℝ,
        oneCutModel f f' y₀ pdcpWeight xc j u = ((zSeq j * u : ℝ) : EReal) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        intro u
        rw [oneCutModel_one, erealLinearization_def, hlin_zero, hz1]
      | succ k hk ih =>
        intro u
        rw [oneCutModel_succ f f' y₀ pdcpWeight xc hk u, ih u, EReal.toReal_coe, hlin_zero,
          hz_succ k hk]
        exact EReal.coe_eq_coe_iff.mpr (by ring)
    have htx1 : txc 1 = xc 1 := rfl
    have htx_succ : ∀ j ≥ 1,
        txc (j + 1) = pdcpWeight j * txc j + (1 - pdcpWeight j) * xc (j + 1) := by
      intro j hj
      cases j with | zero => omega | succ m => simp [txc]
    have hdual := pdcp_oneCut_cg_duality (tau := pdcpWeight) (x := xc) (tx := txc) (s := zSeq)
      (z := zSeq) (zbar := zbarc) horacle hlam EReal.zero_ne_top (fun j _ ↦ pdcpWeight_mem_Icc j)
      hz1 (fun j _ ↦ by dsimp only [zbarc, xc]; rw [hdual_eq])
      (fun j hj ↦ by simpa only [zbarc, smul_eq_mul] using hz_succ j hj)
      (fun j hj u ↦ by
        rw [pdcpModelVal_def, pdcpModelVal_def, hmod_eq j hj (xc j), hmod_eq j hj u,
          proxRegularizer_def, proxRegularizer_def]
        simp only [h, zero_add, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hsq : 0 ≤ (u - xc j) ^ 2 / (2 * lam) := div_nonneg (sq_nonneg _) (by positivity)
        have hid : (zSeq j * u + (u - y₀) ^ 2 / (2 * lam)) -
            (zSeq j * xc j + (xc j - y₀) ^ 2 / (2 * lam)) = (u - xc j) ^ 2 / (2 * lam) := by
          dsimp only [xc]; field_simp [ne_of_gt hlam]; ring
        linarith)
      (fun j hj ↦ by
        rw [funext (hmod_eq j hj), TauCeti.mem_subdifferential_coe_iff]
        intro u; simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]; linarith)
      htx1 (fun j hj ↦ by simpa only [smul_eq_mul] using htx_succ j hj)
    exact ⟨oneCutModel f f' y₀ pdcpWeight xc, xc, txc, zSeq, hdual.2.1, hmod_eq, hz1, rfl, htx1,
      fun j hj ↦ ⟨hz_succ j hj, rfl, htx_succ j hj⟩⟩
  choose Γ_sol x_sol tx_sol s_sol hrun_sol hΓ_sol hs1_sol hx1_sol htx1_sol hrec_sol using
    hbuild_oneCut
  -- Compute exact values for cycle 1 starting at y₀ = 1.
  have hs1_1 : s_sol 1 1 = 8 := by rw [hs1_sol 1]; simp [f']
  have hx1_1 : x_sol 1 1 = 1 - 8 * lam := by rw [hx1_sol 1, hs1_1]; ring
  have htx1_1 : tx_sol 1 1 = 1 - 8 * lam := by rw [htx1_sol 1, hx1_1]
  have hf'_x1 : f' (x_sol 1 1) = -10 := by
    have hneg : ¬ (0 < x_sol 1 1) := by norm_num [hx1_1, lam]
    simp [f', hneg]
  have htau1 : pdcpWeight 1 = 1 / 3 := by rw [pdcpWeight_def]; norm_num
  have htau2 : pdcpWeight 2 = 1 / 2 := by rw [pdcpWeight_def]; norm_num
  have hs1_2 : s_sol 1 2 = -4 := by
    have h12 := (hrec_sol 1 1 le_rfl).1
    rw [htau1, hs1_1, hf'_x1] at h12; norm_num at h12; exact h12
  have hx1_2 : x_sol 1 2 = 1 + 4 * lam := by
    have h12 := (hrec_sol 1 1 le_rfl).2.1
    rw [hs1_2] at h12; linarith
  have htx1_2 : tx_sol 1 2 = 1 := by
    have h12 := (hrec_sol 1 1 le_rfl).2.2
    rw [htau1, htx1_1, hx1_2] at h12; linarith
  have hf'_x2 : f' (x_sol 1 2) = 8 := by
    have hpos : 0 < x_sol 1 2 := by norm_num [hx1_2, lam]
    simp [f', hpos]
  have hs1_3 : s_sol 1 3 = 2 := by
    have h23 := (hrec_sol 1 2 (by norm_num)).1
    rw [htau2, hs1_2, hf'_x2] at h23; norm_num at h23; exact h23
  have hx1_3 : x_sol 1 3 = 1 - 2 * lam := by
    have h23 := (hrec_sol 1 2 (by norm_num)).2.1
    rw [hs1_3] at h23; linarith
  have htx1_3 : tx_sol 1 3 = 1 - lam := by
    have h23 : tx_sol 1 3 = pdcpWeight 2 * tx_sol 1 2 + (1 - pdcpWeight 2) * x_sol 1 3 :=
      (hrec_sol 1 2 (by norm_num)).2.2
    rw [h23, htau2, htx1_2, hx1_3]; ring
  have hgap1_3 : pdcpGap f h lam 1 (Γ_sol 1 3) (x_sol 1 3) (tx_sol 1 3) ≤ 1 := by
    rw [pdcpGap_def, proxObjective_def, pdcpModelVal_def, proxRegularizer_def, proxRegularizer_def,
      hΓ_sol 1 3 (by norm_num) (x_sol 1 3), hs1_3, hx1_3, htx1_3]
    simp only [f, h, zero_add, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.toReal_coe]
    have hmax : max (8 * (1 - lam)) (-10 * (1 - lam)) = -10 * (1 - lam) :=
      max_eq_right (by norm_num [lam])
    rw [hmax]; norm_num [lam]
  -- Pick a stopping index `stopIdx y₀` for any center `y₀` (with `stopIdx 1 = 3` for cycle 1).
  have hex_stop : ∀ y₀ : ℝ, ∃ j : ℕ, 1 ≤ j ∧
      pdcpGap f h lam y₀ (Γ_sol y₀ j) (x_sol y₀ j) (tx_sol y₀ j) ≤ 1 := fun y₀ ↦ by
    obtain ⟨j, hj, _, hgap⟩ := exists_pdcp_iteration_complexity horacle (hrun_sol y₀) zero_lt_one
    exact ⟨j, hj, hgap⟩
  choose stopIdx hstop_ge hstop_gap using hex_stop
  -- Define the outer center sequence `xhat` recursively, forcing cycle 1 to stop at `l 1 = 3`.
  let xhat : ℕ → ℝ := Nat.rec 1 (fun k prev ↦
    if k = 0 then x_sol prev 3 else x_sol prev (stopIdx prev))
  let l : ℕ → ℕ := fun k ↦ if k = 1 then 3 else stopIdx (xhat (k - 1))
  let Γ_in : ℕ → ℕ → ℝ → EReal := fun k ↦ Γ_sol (xhat (k - 1))
  let x_in : ℕ → ℕ → ℝ := fun k ↦ x_sol (xhat (k - 1))
  let tx_in : ℕ → ℕ → ℝ := fun k ↦ tx_sol (xhat (k - 1))
  let s_in : ℕ → ℕ → ℝ := fun k ↦ s_sol (xhat (k - 1))
  let Γ : ℕ → ℝ → EReal := fun k ↦ Γ_in k (l k)
  let tx : ℕ → ℝ := fun k ↦ tx_in k (l k)
  let s : ℕ → ℝ := fun k ↦ s_in k (l k)
  have hxhat0 : xhat 0 = 1 := rfl
  have hxhat_eq : ∀ k ≥ 1, xhat k = x_in k (l k) := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp [xhat, x_in, l]
      | succ n => simp [xhat, x_in, l]
  have hcycles : ∀ k ≥ 1, 1 ≤ l k ∧
      IsPdcpRun f h f' lam (xhat (k - 1)) pdcpWeight (Γ_in k) (x_in k) (tx_in k) (s_in k) ∧
      pdcpGap f h lam (xhat (k - 1)) (Γ_in k (l k)) (x_in k (l k)) (tx_in k (l k)) ≤ 1 ∧
      Γ k = Γ_in k (l k) ∧ xhat k = x_in k (l k) ∧ tx k = tx_in k (l k) ∧ s k = s_in k (l k) := by
    intro k hk
    refine ⟨?_, hrun_sol (xhat (k - 1)), ?_, rfl, hxhat_eq k hk, rfl, rfl⟩
    · dsimp only [l]; split_ifs
      · norm_num
      · exact hstop_ge _
    · by_cases hk1 : k = 1
      · subst hk1; simpa [l, Γ_in, x_in, tx_in, hxhat0] using hgap1_3
      · simpa [l, hk1, Γ_in, x_in, tx_in] using hstop_gap (xhat (k - 1))
  have hpdpb : IsPdpbRun f h lam 1 1 Γ xhat tx s :=
    IsPdpbRun.of_pdcpCycles hlam zero_lt_one EReal.zero_ne_top hxhat0 hcycles
  refine ⟨horacle, by norm_num [lam], hopt, by norm_num,
    Γ_in, x_in, tx_in, s_in, l, Γ, xhat, tx, s, hpdpb, hxhat0,
    fun k hk ↦ ⟨(hcycles k hk).2.1, (hcycles k hk).1, (hcycles k hk).2.2.1, rfl, hxhat_eq k hk,
      rfl, rfl⟩,
    rfl, fun k hk1 hk_le ↦ ?_⟩
  have hk_eq : k = 1 := by
    have hk_lt : (k : ℝ) < 2 := by
      have : 2 * (1 : ℝ) ^ 2 / (lam * 1) < 2 := by norm_num [lam]
      linarith
    have hk_nat : k < 2 := by exact_mod_cast hk_lt
    omega
  subst hk_eq
  have htx1 : avgIcc tx 1 = 1 - lam := by
    rw [avgIcc_def]; simpa [tx, tx_in, l, hxhat0] using htx1_3
  have hs1 : avgIcc s 1 = 2 := by
    rw [avgIcc_def]; simpa [s, s_in, l, hxhat0] using hs1_3
  rw [htx1, hs1]
  have hball_mem : (1 - lam : ℝ) ∈ Metric.closedBall (1 : ℝ) (6 * 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs]; norm_num [lam]
  have hobj_val : ballConstrainedObjective f h 1 (6 * 1) (1 - lam) = ((1 / 100 : ℝ) : EReal) := by
    rw [ballConstrainedObjective_def, ballConstrainedRegularizer_def,
      VariationalAnalysis.charIndicator_of_mem hball_mem]
    simp only [f, h, add_zero]
    rw [EReal.coe_eq_coe_iff, max_eq_right (by norm_num [lam])]; norm_num [lam]
  have hfstar_ge : (0 : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) f 2 := by
    rw [TauCeti.fenchelConjugate_apply]
    have h0 : ((innerₗ ℝ (0 : ℝ) (2 : ℝ) : ℝ) : EReal) - f 0 = (0 : EReal) := by
      simp [f]
    rw [← h0]
    exact le_iSup (fun u : ℝ ↦ ((innerₗ ℝ u (2 : ℝ) : ℝ) : EReal) - f u) 0
  have hreg_ge : ((10 : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ ℝ) (ballConstrainedRegularizer h 1 (6 * 1)) (-2) := by
    rw [TauCeti.fenchelConjugate_apply]
    have hm5_mem : (-5 : ℝ) ∈ Metric.closedBall (1 : ℝ) (6 * 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs]; norm_num
    have hval : ((innerₗ ℝ (-5 : ℝ) (-2 : ℝ) : ℝ) : EReal) -
        ballConstrainedRegularizer h 1 (6 * 1) (-5) = ((10 : ℝ) : EReal) := by
      rw [ballConstrainedRegularizer_def, VariationalAnalysis.charIndicator_of_mem hm5_mem]
      simp only [h, add_zero, sub_zero, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      norm_num
    rw [← hval]
    exact le_iSup
      (fun u : ℝ ↦ ((innerₗ ℝ u (-2 : ℝ) : ℝ) : EReal) -
        ballConstrainedRegularizer h 1 (6 * 1) u) (-5)
  rw [hobj_val]
  calc ((10 * (1 : ℝ) : ℝ) : EReal)
      < ((1 / 100 : ℝ) : EReal) + (0 : EReal) + ((10 : ℝ) : EReal) := by
        rw [add_zero, ← EReal.coe_add, EReal.coe_lt_coe_iff]; norm_num
    _ ≤ ((1 / 100 : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ ℝ) f 2 +
          TauCeti.fenchelConjugate (innerₗ ℝ) (ballConstrainedRegularizer h 1 (6 * 1)) (-2) :=
        add_le_add (add_le_add le_rfl hfstar_ge) hreg_ge

/-- **Erratum 4 counterexample**:
On `H = ℝ` with `f(x) = |x|`, `h = 0`, `f'(0) = -1` (`IsCncoOracle` with `M = 1`), `\hat x_0 = 0 =
x_0^*` (`d_0 = 0`, so `256 M^2 d_0^2 / \bar\varepsilon^2 = 0 < 1`), and `\lambda = \bar\varepsilon /
(16 M^2) = 1/16`, the first PDS iterate `\hat x_1 = 1/16` leaves `Q = B(\hat x_0, 4 d_0) =
\{0\}`. -/
theorem errata_pds_zero_d0_leaves_ball :
    let f : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
    let h : ℝ → EReal := fun _ ↦ (0 : EReal)
    let f' : ℝ → ℝ := fun x ↦ by classical exact if 0 < x then 1 else -1
    let lam : ℝ := (1 : ℝ) / (16 * 1 ^ 2)
    IsCncoOracle f h f' 1 ∧
      (∀ u, h u ≠ ⊤ → (f 0 + h 0).toReal ≤ (f u + h u).toReal) ∧
      ‖(0 : ℝ) - 0‖ ≤ 0 ∧
      IsPdsStep f h f' lam 0 lam (-1) ∧
      lam ∉ Metric.closedBall (0 : ℝ) (4 * 0) := by
  intro f h f' lam
  have hopt : ∀ u, h u ≠ ⊤ → (f 0 + h 0).toReal ≤ (f u + h u).toReal := fun u _ ↦ by
    simp only [f, h, add_zero, abs_zero, EReal.coe_zero, EReal.toReal_zero, EReal.toReal_coe]
    exact abs_nonneg u
  have hstep : IsPdsStep f h f' lam 0 lam (-1) := by
    rw [isPdsStep_iff]
    refine ⟨by simp [f'], EReal.zero_ne_top, fun u ↦ ?_⟩
    simp only [erealLinearization_def, linearization_def, f, f', lt_irrefl, ↓reduceIte, abs_zero,
      EReal.coe_zero, EReal.toReal_zero, zero_add, sub_zero, RCLike.inner_apply, conj_trivial,
      proxRegularizer_def, h, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hid : (u * (-1) + u ^ 2 / (2 * lam)) - (lam * (-1) + lam ^ 2 / (2 * lam)) =
        (u - lam) ^ 2 / (2 * lam) := by
      field_simp [show lam ≠ 0 by norm_num [lam]]; ring
    have hsq : 0 ≤ (u - lam) ^ 2 / (2 * lam) := div_nonneg (sq_nonneg _) (by norm_num [lam])
    linarith
  have hnot_mem : lam ∉ Metric.closedBall (0 : ℝ) (4 * 0) := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    norm_num [lam]
  exact ⟨isCncoOracle_abs_neg_zero, hopt, by norm_num, hstep, hnot_mem⟩

/-- **Erratum 5 counterexample**:
On `H = ℝ` with nonsmooth `f(x) = |x|`, `h = 0`, `f'(0) = -1` (`IsCncoOracle` with `M = 1`),
`x_0 = 1`, `\lambda = 1`, and `z_1 = f'(1) = 1`, we have `x_1 = \nabla (h^\lambda)^*(-z_1) = 0`,
and choosing `\bar z_1 = 1` minimizes `z \mapsto -\langle x_1, z \rangle + f^*(z)` on `ℝ` and
initiates a valid constant `IsCgRun` (`z_j = 1`, `x_j = 0`), yet `f'(x_1) = -1 \ne 1 = \bar z_1`. -/
theorem errata_cg_subproblem_nonunique_argmin :
    let f : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
    let h : ℝ → EReal := fun _ ↦ (0 : EReal)
    let f' : ℝ → ℝ := fun x ↦ by classical exact if 0 < x then 1 else -1
    let z : ℕ → ℝ := fun _ ↦ 1
    let zbar : ℕ → ℝ := fun _ ↦ 1
    IsCncoOracle f h f' 1 ∧
      z 1 = f' 1 ∧
      dualGradNeg h 1 1 (z 1) = 0 ∧
      IsCgRun f h 1 1 (f' 1) (fun _ ↦ 0) z zbar ∧
      f' (dualGradNeg h 1 1 (z 1)) ≠ zbar 1 := by
  intro f h f' z zbar
  have hf_star_le_one : ∀ s : ℝ, |s| ≤ 1 → TauCeti.fenchelConjugate (innerₗ ℝ) f s = 0 := by
    intro s hs
    apply le_antisymm
    · rw [TauCeti.fenchelConjugate_apply]
      refine iSup_le fun u ↦ ?_
      simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hmul : u * s ≤ |u| * |s| := (le_abs_self (u * s)).trans_eq (abs_mul u s)
      nlinarith [abs_nonneg u]
    · rw [TauCeti.fenchelConjugate_apply]
      calc (0 : EReal) = ((innerₗ ℝ (0 : ℝ) s : ℝ) : EReal) - f 0 := by simp [f]
        _ ≤ _ := le_iSup (fun u : ℝ ↦ ((innerₗ ℝ u s : ℝ) : EReal) - f u) 0
  have hf_star_gt_one : ∀ s : ℝ, 1 < |s| → TauCeti.fenchelConjugate (innerₗ ℝ) f s = ⊤ := by
    intro s hs
    refine eq_top_of_forall_coe_le fun r ↦ ?_
    set sign_s : ℝ := if 0 ≤ s then 1 else -1
    have hsign_mul : sign_s * s = |s| := by
      dsimp only [sign_s]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
    have hsign_abs : |sign_s| = 1 := by dsimp only [sign_s]; split_ifs <;> norm_num
    set t : ℝ := max 1 ((max 0 r + 1) / (|s| - 1))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set u : ℝ := t * sign_s
    have hval : ((innerₗ ℝ u s : ℝ) : EReal) - f u = ((t * (|s| - 1) : ℝ) : EReal) := by
      simp only [u, f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, abs_mul,
        abs_of_pos ht_pos, hsign_abs, mul_one, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      calc s * (t * sign_s) - t = t * (sign_s * s) - t := by ring
        _ = t * |s| - t := by rw [hsign_mul]
        _ = t * (|s| - 1) := by ring
    have hge_r : r ≤ t * (|s| - 1) := by
      have hsub_pos : 0 < |s| - 1 := by linarith
      have hge : (max 0 r + 1) / (|s| - 1) ≤ t := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hge (le_of_lt hsub_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hsub_pos)] at hmul
      linarith [le_max_right (0 : ℝ) r]
    calc (r : EReal) ≤ ((t * (|s| - 1) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hge_r
      _ = ((innerₗ ℝ u s : ℝ) : EReal) - f u := hval.symm
      _ ≤ _ := by
          rw [TauCeti.fenchelConjugate_apply]
          exact le_iSup (fun w : ℝ ↦ ((innerₗ ℝ w s : ℝ) : EReal) - f w) u
  have hx0 : dualGradNeg h 1 1 1 = 0 := by
    symm
    rw [dualGradNeg_def,
      eq_proximalOp_iff_isMinOn_inner_add_proxRegularizer isClosedConvex_zero_real zero_lt_one]
    refine ⟨EReal.zero_ne_top, fun u ↦ ?_⟩
    simp only [proxRegularizer_def, RCLike.inner_apply, conj_trivial, mul_one, zero_add,
      Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg u]
  have hcg : IsCgRun f h 1 1 (f' 1) (fun _ ↦ 0) z zbar := by
    rw [isCgRun_def]
    have hf'1 : f' 1 = 1 := by simp [f']
    refine ⟨zero_lt_one, ?_, by simp [z, hf'1], fun j _ ↦ ⟨by norm_num, ?_, ?_, by simp [z, zbar]⟩⟩
    · rw [hf'1, hf_star_le_one 1 (by norm_num)]; exact EReal.zero_ne_top
    · dsimp only [zbar]; rw [hf_star_le_one 1 (by norm_num)]; exact EReal.zero_ne_top
    · intro w
      dsimp only [z, zbar]
      rw [hx0]
      rcases le_or_gt |w| 1 with hw1 | hw1
      · rw [hf_star_le_one 1 (by norm_num), hf_star_le_one w hw1]
        simp [RCLike.inner_apply]
      · rw [hf_star_gt_one w hw1, EReal.coe_add_top]; exact le_top
  refine ⟨isCncoOracle_abs_neg_zero, by simp [z, f'], hx0, hcg, ?_⟩
  dsimp only [z, zbar]
  rw [hx0]
  simp only [f', lt_irrefl, ↓reduceIte]
  norm_num

/-- **Erratum 5b counterexample**:
Without the norm bound `‖\bar z_j‖ ≤ M` (which is automatic when CG selects the oracle
`\bar z_j = f'(x_j)`, but can fail for an arbitrary `IsCgRun` argmin when `f` has steeper slope
outside `\mathrm{dom}\,h`), Theorem 3.4 fails at `j = 2`: on `H = ℝ`,
`f(x) = \max(-x, 10 x - 11)`, `h = I_{[-1, 1]}`, `f' \equiv -1` (`IsCncoOracle` with `M = 1`),
`x_0 = x^* = 1` (`d_0 = 0`), `\lambda = 1`, selecting `\bar z_1 = 10` (an exact CG minimizer at
`x_1 = 1`) and `\bar z_j = -1` for `j \ge 2` yields a valid `IsCgRun` with `\tau_j = j / (j + 2)`
whose primal-dual gap at `j = 2` equals `32 / 3 > 4`. -/
theorem errata_cg_converge_fails_without_zbar_bound :
    let f : ℝ → EReal := fun x ↦ ((max (-x) (10 * x - 11) : ℝ) : EReal)
    let h : ℝ → EReal := VariationalAnalysis.charIndicator (Icc (-1 : ℝ) 1)
    let f' : ℝ → ℝ := fun _ ↦ -1
    let zbar : ℕ → ℝ := fun j ↦ if j = 1 then 10 else -1
    let z : ℕ → ℝ := Nat.rec (-1)
      (fun m prev ↦ if m = 0 then -1 else pdcpWeight m * prev + (1 - pdcpWeight m) * zbar m)
    IsCncoOracle f h f' 1 ∧
      h 1 ≠ ⊤ ∧
      (∀ u, h u ≠ ⊤ → (f 1 + h 1).toReal ≤ (f u + h u).toReal) ∧
      ‖(1 : ℝ) - 1‖ ≤ 3 * 0 ∧
      IsCgRun f h 1 1 (f' 1) pdcpWeight z zbar ∧
      let x : ℕ → ℝ := fun i ↦ dualGradNeg h 1 1 (z i)
      let u : ℕ → ℝ := cgPrimalAux pdcpWeight x
      8 * 1 * (3 * 0 + 1 * 1) / ((2 : ℝ) * ((2 : ℝ) + 1)) + 8 * 1 * 1 ^ 2 / ((2 : ℝ) + 1) <
        (proxObjective f h 1 1 (u 2)).toReal + (dualObjective f h 1 1 (z 2)).toReal := by
  intro f h f' zbar z
  have hf_cc : IsClosedConvex f := by
    rw [isClosedConvex_iff]
    have hcont : Continuous (fun x : ℝ ↦ max (-x) (10 * x - 11)) :=
      continuous_neg.max ((continuous_const.mul continuous_id).sub continuous_const)
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_,
      (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous⟩
    intro p hp q hq a b ha hb hab
    simp only [f, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    refine max_le ?_ ?_
    · nlinarith [le_max_left (-p.1) (10 * p.1 - 11), le_max_left (-q.1) (10 * q.1 - 11)]
    · have h11 : 11 = a * 11 + b * 11 := by nlinarith
      nlinarith [le_max_right (-p.1) (10 * p.1 - 11), le_max_right (-q.1) (10 * q.1 - 11)]
  have horacle : IsCncoOracle f h f' 1 := by
    rw [isCncoOracle_iff]
    refine ⟨hf_cc, isClosedConvex_charIndicator_Icc_one, fun _ _ ↦ EReal.coe_ne_top _, zero_lt_one,
      fun x hx ↦ ?_, fun _ _ ↦ by norm_num [f']⟩
    have hx_mem : x ∈ Icc (-1 : ℝ) 1 := by
      dsimp only [h] at hx
      rwa [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hx
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun u ↦ ?_⟩
    simp only [f, f', innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    rw [max_eq_left (by linarith [hx_mem.2] : 10 * x - 11 ≤ -x)]
    linarith [le_max_left (-u) (10 * u - 11)]
  have h1_mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h1_dom : h 1 ≠ ⊤ := by
    dsimp only [h]; rw [VariationalAnalysis.charIndicator_of_mem h1_mem]; exact EReal.zero_ne_top
  have hopt : ∀ u, h u ≠ ⊤ → (f 1 + h 1).toReal ≤ (f u + h u).toReal := fun u hu ↦ by
    have hu_mem : u ∈ Icc (-1 : ℝ) 1 := by
      dsimp only [h] at hu
      rwa [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hu
    dsimp only [f, h]
    rw [VariationalAnalysis.charIndicator_of_mem h1_mem,
      VariationalAnalysis.charIndicator_of_mem hu_mem, add_zero, add_zero,
      max_eq_left (by norm_num : (10 * 1 - 11 : ℝ) ≤ -1),
      max_eq_left (by linarith [hu_mem.2] : 10 * u - 11 ≤ -u), EReal.toReal_coe, EReal.toReal_coe]
    linarith [hu_mem.2]
  have hfstar_Icc : ∀ s ∈ Icc (-1 : ℝ) 10,
      TauCeti.fenchelConjugate (innerₗ ℝ) f s = ((s + 1 : ℝ) : EReal) := by
    intro s hs
    apply le_antisymm
    · rw [TauCeti.fenchelConjugate_apply]
      refine iSup_le fun u ↦ ?_
      simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      rcases le_total u 1 with hu | hu
      · rw [max_eq_left (by linarith : 10 * u - 11 ≤ -u)]; nlinarith [hs.1]
      · rw [max_eq_right (by linarith : -u ≤ 10 * u - 11)]; nlinarith [hs.2]
    · rw [TauCeti.fenchelConjugate_apply]
      have hval : ((innerₗ ℝ (1 : ℝ) s : ℝ) : EReal) - f 1 = ((s + 1 : ℝ) : EReal) := by
        simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
          EReal.coe_eq_coe_iff]
        rw [max_eq_left (by norm_num : (10 * 1 - 11 : ℝ) ≤ -1)]; ring
      rw [← hval]
      exact le_iSup (fun u : ℝ ↦ ((innerₗ ℝ u s : ℝ) : EReal) - f u) 1
  have hfstar_ge : ∀ s : ℝ, ((s + 1 : ℝ) : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) f s := by
    intro s
    rw [TauCeti.fenchelConjugate_apply]
    have hval : ((innerₗ ℝ (1 : ℝ) s : ℝ) : EReal) - f 1 = ((s + 1 : ℝ) : EReal) := by
      simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff]
      rw [max_eq_left (by norm_num : (10 * 1 - 11 : ℝ) ≤ -1)]; ring
    rw [← hval]
    exact le_iSup (fun u : ℝ ↦ ((innerₗ ℝ u s : ℝ) : EReal) - f u) 1
  have hdual_grad : ∀ s : ℝ, s ≤ 0 → dualGradNeg h 1 1 s = 1 := fun s hs ↦ by
    symm
    rw [dualGradNeg_def,
      eq_proximalOp_iff_isMinOn_inner_add_proxRegularizer isClosedConvex_charIndicator_Icc_one
        zero_lt_one]
    refine ⟨h1_dom, fun u ↦ ?_⟩
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · rw [proxRegularizer_def, proxRegularizer_def]
      simp only [VariationalAnalysis.charIndicator_of_mem h1_mem,
        VariationalAnalysis.charIndicator_of_mem hu, zero_add, sub_self, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), zero_div, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [hu.2, sq_nonneg (u - 1)]
    · rw [proxRegularizer_def h 1 1 u]
      dsimp only [h]
      rw [VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_add_top]
      exact le_top
  have hdual_grad_ge2 : ∀ s : ℝ, 2 ≤ s → dualGradNeg h 1 1 s = -1 := fun s hs ↦ by
    symm
    have hm1_mem : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    rw [dualGradNeg_def,
      eq_proximalOp_iff_isMinOn_inner_add_proxRegularizer isClosedConvex_charIndicator_Icc_one
        zero_lt_one]
    refine ⟨by rw [VariationalAnalysis.charIndicator_of_mem hm1_mem]; exact EReal.zero_ne_top,
      fun u ↦ ?_⟩
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · rw [proxRegularizer_def, proxRegularizer_def]
      simp only [VariationalAnalysis.charIndicator_of_mem hm1_mem,
        VariationalAnalysis.charIndicator_of_mem hu, zero_add, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [hu.1, sq_nonneg (u + 1)]
    · rw [proxRegularizer_def h 1 1 u]
      dsimp only [h]
      rw [VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_add_top]
      exact le_top
  have hz1 : z 1 = -1 := rfl
  have hz2 : z 2 = 19 / 3 := by
    have hstep : z 2 = pdcpWeight 1 * z 1 + (1 - pdcpWeight 1) * zbar 1 := rfl
    rw [hstep, pdcpWeight_def, hz1]; norm_num [zbar]
  have hmin_at_1 : ∀ s ∈ Icc (-1 : ℝ) 10, ∀ w : ℝ,
      ((-⟪(1 : ℝ), s⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ ℝ) f s ≤
        ((-⟪(1 : ℝ), w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ ℝ) f w := by
    intro s hs w
    rw [hfstar_Icc s hs]
    calc ((-⟪(1 : ℝ), s⟫ : ℝ) : EReal) + ((s + 1 : ℝ) : EReal)
        = ((1 : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
          simp only [RCLike.inner_apply, conj_trivial]; ring
      _ = ((-⟪(1 : ℝ), w⟫ : ℝ) : EReal) + ((w + 1 : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
          simp only [RCLike.inner_apply, conj_trivial]; ring
      _ ≤ ((-⟪(1 : ℝ), w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ ℝ) f w :=
          add_le_add le_rfl (hfstar_ge w)
  have hmin_at_m1 : ∀ w : ℝ,
      ((-⟪(-1 : ℝ), (-1 : ℝ)⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ ℝ) f (-1) ≤
        ((-⟪(-1 : ℝ), w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ ℝ) f w := by
    intro w
    rw [hfstar_Icc (-1) (by norm_num)]
    have hw_ge : ((w * (-1) - 1 : ℝ) : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) f w := by
      rw [TauCeti.fenchelConjugate_apply]
      have hval : ((innerₗ ℝ (-1 : ℝ) w : ℝ) : EReal) - f (-1) = ((w * (-1) - 1 : ℝ) : EReal) := by
        simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
          EReal.coe_eq_coe_iff]
        rw [max_eq_left (by norm_num : (10 * (-1) - 11 : ℝ) ≤ -(-1))]; ring
      rw [← hval]
      exact le_iSup (fun u : ℝ ↦ ((innerₗ ℝ u w : ℝ) : EReal) - f u) (-1)
    calc ((-⟪(-1 : ℝ), (-1 : ℝ)⟫ : ℝ) : EReal) + ((-1 + 1 : ℝ) : EReal)
        = ((-1 : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
          simp only [RCLike.inner_apply, conj_trivial]; norm_num
      _ = ((-⟪(-1 : ℝ), w⟫ : ℝ) : EReal) + ((w * (-1) - 1 : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
          simp only [RCLike.inner_apply, conj_trivial]; ring
      _ ≤ ((-⟪(-1 : ℝ), w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ ℝ) f w :=
          add_le_add le_rfl hw_ge
  have hcg : IsCgRun f h 1 1 (f' 1) pdcpWeight z zbar := by
    rw [isCgRun_def]
    refine ⟨zero_lt_one, ?_, hz1, fun j hj ↦ ⟨pdcpWeight_mem_Icc j, ?_, ?_, ?_⟩⟩
    · dsimp only [f']; rw [hfstar_Icc (-1) (by norm_num)]; exact EReal.coe_ne_top _
    · dsimp only [zbar]; split_ifs
      · rw [hfstar_Icc 10 (by norm_num)]; exact EReal.coe_ne_top _
      · rw [hfstar_Icc (-1) (by norm_num)]; exact EReal.coe_ne_top _
    · intro w
      by_cases hj1 : j = 1
      · subst hj1
        rw [hz1, hdual_grad (-1) (by norm_num)]
        simpa [zbar] using hmin_at_1 10 (by norm_num) w
      · have hzb : zbar j = -1 := by simp [zbar, hj1]
        rw [hzb]
        have hdom_x : dualGradNeg h 1 1 (z j) ∈ Icc (-1 : ℝ) 1 := by
          have hne := h_dualGradNeg_ne_top isClosedConvex_charIndicator_Icc_one zero_lt_one 1 (z j)
          rwa [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hne
        have hsub : f' (dualGradNeg h 1 1 (z j)) ∈
            TauCeti.subdifferential (innerₗ ℝ) f (dualGradNeg h 1 1 (z j)) :=
          horacle.subgrad (by
            dsimp only [h]; rw [VariationalAnalysis.charIndicator_of_mem hdom_x]
            exact EReal.zero_ne_top)
        exact ((mem_subdifferential_iff_isMin_cgSubproblem hf_cc _ _).mp hsub).2 w
    · cases j with | zero => omega | succ m => simp [z, smul_eq_mul]
  refine ⟨horacle, h1_dom, hopt, by norm_num, hcg, ?_⟩
  intro x u
  have hx1 : x 1 = 1 := by dsimp only [x]; rw [hz1]; exact hdual_grad (-1) (by norm_num)
  have hu2 : u 2 = 1 := by
    dsimp only [u]; rw [cgPrimalAux_succ pdcpWeight x le_rfl, cgPrimalAux_one, hx1]
    simp only [smul_eq_mul]; ring
  have hprox2 : (proxObjective f h 1 1 (u 2)).toReal = -1 := by
    rw [hu2, proxObjective_def, proxRegularizer_def]
    dsimp only [f, h]
    rw [VariationalAnalysis.charIndicator_of_mem h1_mem, zero_add, sub_self, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_div, max_eq_left (by norm_num : (10 * 1 - 11 : ℝ) ≤ -1),
      EReal.coe_zero, add_zero, EReal.toReal_coe]
  have hdual2 : (dualObjective f h 1 1 (z 2)).toReal = 35 / 3 := by
    rw [toReal_dualObjective hf_cc isClosedConvex_charIndicator_Icc_one zero_lt_one 1 (z 2)
      (by rw [hz2, hfstar_Icc (19 / 3) (by norm_num)]; exact EReal.coe_ne_top _)]
    rw [hz2, hfstar_Icc (19 / 3) (by norm_num), EReal.toReal_coe]
    have hsm : dualSmoothPart h 1 1 (19 / 3) = 13 / 3 := by
      rw [dualSmoothPart_def]
      have hconj : TauCeti.fenchelConjugate (innerₗ ℝ) (proxRegularizer h 1 1) (-(19 / 3)) =
          ((13 / 3 : ℝ) : EReal) := by
        apply le_antisymm
        · rw [TauCeti.fenchelConjugate_apply]
          refine iSup_le fun w ↦ ?_
          by_cases hw : w ∈ Icc (-1 : ℝ) 1
          · rw [proxRegularizer_def]
            simp only [h, VariationalAnalysis.charIndicator_of_mem hw, zero_add, innerₗ_apply_apply,
              RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, ← EReal.coe_sub,
              EReal.coe_le_coe_iff]
            nlinarith [hw.1, sq_nonneg (w + 1)]
          · rw [proxRegularizer_def]
            dsimp only [h]
            rw [VariationalAnalysis.charIndicator_of_notMem hw,
              EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
            simp [EReal.sub_top]
        · rw [TauCeti.fenchelConjugate_apply]
          have hm1_mem : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
          have hval : ((innerₗ ℝ (-1 : ℝ) (-(19 / 3)) : ℝ) : EReal) -
              proxRegularizer h 1 1 (-1) = ((13 / 3 : ℝ) : EReal) := by
            rw [proxRegularizer_def]
            simp only [h, VariationalAnalysis.charIndicator_of_mem hm1_mem, zero_add,
              innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
              ← EReal.coe_sub, EReal.coe_eq_coe_iff]
            norm_num
          rw [← hval]
          exact le_iSup
            (fun w : ℝ ↦ ((innerₗ ℝ w (-(19 / 3)) : ℝ) : EReal) - proxRegularizer h 1 1 w) (-1)
      rw [hconj, EReal.toReal_coe]
    rw [hsm]; norm_num
  rw [hprox2, hdual2]; norm_num

/-- **Erratum 5c counterexample (Section 3.2 adaptive CG without `‖\bar z_j‖ ≤ M`)**:
Even with the adaptive step size `\tau_j = \alpha_j` (`cgAdaptiveStep`),
dropping `‖\bar z_j‖ ≤ M` breaks `\label{ineq:CG-convergence}`: on `H = ℝ`,
`f(x) = \max(-x, \max(0, 1000 (x - 1/2)))`, `h = I_{[-1, 1/2]}`, `f'(x) = -1` for `x \le 0` and
`0` for `x > 0` (`IsCncoOracle` with `M = 1`), `x_0 = x^* = 0` (`d_0 = 0`), `\lambda = 1`,
choosing `\bar z_j = 1000 \in \partial f(1/2)` for `1 \le j \le 40` and `\bar z_j = f'(x_j)` for
`j > 40` yields a valid adaptive `IsCgRun` with `x_j = u_j = 1/2` and `z_j \in [-1, -1/2]` for all
`1 \le j \le 40`, so at `j = 40` the primal-dual gap is `\ge 1/4 > 1/5`. -/
theorem errata_cg_adaptive_fails_without_zbar_bound :
    let f : ℝ → EReal := fun x ↦ ((max (-x) (max 0 (1000 * (x - 1 / 2))) : ℝ) : EReal)
    let h : ℝ → EReal := VariationalAnalysis.charIndicator (Icc (-1 : ℝ) (1 / 2))
    let f' : ℝ → ℝ := fun x ↦ by classical exact if x ≤ 0 then -1 else 0
    IsCncoOracle f h f' 1 ∧
      h 0 ≠ ⊤ ∧
      (∀ u, h u ≠ ⊤ → (f 0 + h 0).toReal ≤ (f u + h u).toReal) ∧
      ‖(0 : ℝ) - 0‖ ≤ 3 * 0 ∧
      ∃ (tau z zbar : ℕ → ℝ),
        IsCgRun f h 1 0 (f' 0) tau z zbar ∧
        (∀ j ≥ 1, tau j = cgAdaptiveStep f h 1 0 (z j) (zbar j)) ∧
        let x : ℕ → ℝ := fun i ↦ dualGradNeg h 1 0 (z i)
        let u : ℕ → ℝ := cgPrimalAux pdcpWeight x
        8 * 1 * (3 * 0 + 1 * 1) / ((40 : ℝ) * ((40 : ℝ) + 1)) + 8 * 1 * 1 ^ 2 / ((40 : ℝ) + 1) <
          (proxObjective f h 1 0 (u 40)).toReal + (dualObjective f h 1 0 (z 40)).toReal := by
  intro f h f'
  have hh_cc : IsClosedConvex h := by
    rw [isClosedConvex_iff]
    refine ⟨⟨fun _ ↦ VariationalAnalysis.charIndicator_ne_bot _ _,
        ⟨0, by
          dsimp only [h]
          rw [VariationalAnalysis.charIndicator_of_mem (by norm_num)]
          exact EReal.zero_ne_top⟩⟩,
      ?_, ?_⟩
    · intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hp hq ⊢
      have hp_mem : p.1 ∈ Icc (-1 : ℝ) (1 / 2) := by
        by_contra hnot; dsimp only [h] at hp
        rw [VariationalAnalysis.charIndicator_of_notMem hnot, top_le_iff] at hp
        exact EReal.coe_ne_top _ hp
      have hq_mem : q.1 ∈ Icc (-1 : ℝ) (1 / 2) := by
        by_contra hnot; dsimp only [h] at hq
        rw [VariationalAnalysis.charIndicator_of_notMem hnot, top_le_iff] at hq
        exact EReal.coe_ne_top _ hq
      dsimp only [h] at hp hq ⊢
      rw [VariationalAnalysis.charIndicator_of_mem hp_mem] at hp
      rw [VariationalAnalysis.charIndicator_of_mem hq_mem] at hq
      have hcomb : a * p.1 + b * q.1 ∈ Icc (-1 : ℝ) (1 / 2) :=
        convex_Icc (-1 : ℝ) (1 / 2) hp_mem hq_mem ha hb hab
      rw [VariationalAnalysis.charIndicator_of_mem hcomb]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢; nlinarith
    · intro x y hy
      by_cases hx : x ∈ Icc (-1 : ℝ) (1 / 2)
      · dsimp only [h] at hy ⊢; rw [VariationalAnalysis.charIndicator_of_mem hx] at hy
        exact Filter.Eventually.of_forall fun u ↦
          lt_of_lt_of_le hy (VariationalAnalysis.charIndicator_nonneg _ u)
      · dsimp only [h] at hy ⊢; rw [VariationalAnalysis.charIndicator_of_notMem hx] at hy
        filter_upwards [(isClosed_Icc (a := (-1 : ℝ)) (b := 1 / 2)).isOpen_compl.mem_nhds hx] with
          u hu
        rwa [VariationalAnalysis.charIndicator_of_notMem hu]
  have hf_cc : IsClosedConvex f := by
    rw [isClosedConvex_iff]
    have hcont : Continuous (fun x : ℝ ↦ max (-x) (max 0 (1000 * (x - 1 / 2)))) :=
      continuous_neg.max (continuous_const.max
        (continuous_const.mul (continuous_id.sub continuous_const)))
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_,
      (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous⟩
    intro p hp q hq a b ha hb hab
    simp only [f, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    refine max_le ?_ (max_le ?_ ?_)
    · nlinarith [le_max_left (-p.1) (max 0 (1000 * (p.1 - 1 / 2))),
        le_max_left (-q.1) (max 0 (1000 * (q.1 - 1 / 2)))]
    · have hp0 : 0 ≤ p.2 := (le_max_left 0 _).trans ((le_max_right _ _).trans hp)
      have hq0 : 0 ≤ q.2 := (le_max_left 0 _).trans ((le_max_right _ _).trans hq)
      nlinarith
    · have hp3 : 1000 * (p.1 - 1 / 2) ≤ p.2 :=
        (le_max_right 0 _).trans ((le_max_right _ _).trans hp)
      have hq3 : 1000 * (q.1 - 1 / 2) ≤ q.2 :=
        (le_max_right 0 _).trans ((le_max_right _ _).trans hq)
      have hhalf : (1 / 2 : ℝ) = a * (1 / 2) + b * (1 / 2) := by nlinarith
      nlinarith
  have horacle : IsCncoOracle f h f' 1 := by
    rw [isCncoOracle_iff]
    refine ⟨hf_cc, hh_cc, fun _ _ ↦ EReal.coe_ne_top _, zero_lt_one, fun x hx ↦ ?_, fun x _ ↦ by
      simp only [f', Real.norm_eq_abs]; split_ifs <;> norm_num⟩
    have hx_mem : x ∈ Icc (-1 : ℝ) (1 / 2) := by
      dsimp only [h] at hx
      rwa [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hx
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun u ↦ ?_⟩
    simp only [f, f', innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have h3 : 1000 * (x - 1 / 2) ≤ 0 := by linarith [hx_mem.2]
    rw [max_eq_left h3]
    split_ifs with hx0
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -x)]
      linarith [le_max_left (-u) (max 0 (1000 * (u - 1 / 2)))]
    · rw [max_eq_right (by linarith : -x ≤ 0)]
      have h0le : (0 : ℝ) ≤ max (-u) (max 0 (1000 * (u - 1 / 2))) :=
        (le_max_left 0 _).trans (le_max_right _ _)
      linarith
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) (1 / 2) := by norm_num
  have h0_dom : h 0 ≠ ⊤ := by
    dsimp only [h]; rw [VariationalAnalysis.charIndicator_of_mem h0_mem]; exact EReal.zero_ne_top
  have hopt : ∀ u, h u ≠ ⊤ → (f 0 + h 0).toReal ≤ (f u + h u).toReal := fun u hu ↦ by
    have hu_mem : u ∈ Icc (-1 : ℝ) (1 / 2) := by
      dsimp only [h] at hu
      rwa [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hu
    dsimp only [f, h]
    rw [VariationalAnalysis.charIndicator_of_mem h0_mem,
      VariationalAnalysis.charIndicator_of_mem hu_mem, add_zero, add_zero, EReal.toReal_coe,
      EReal.toReal_coe]
    have h0val : max (-(0 : ℝ)) (max 0 (1000 * (0 - 1 / 2))) = 0 := by norm_num
    rw [h0val]
    exact (le_max_left 0 _).trans (le_max_right _ _)
  have hfstar_neg : ∀ s ∈ Icc (-1 : ℝ) 0,
      TauCeti.fenchelConjugate (innerₗ ℝ) f s = (0 : EReal) := by
    intro s hs
    apply le_antisymm
    · rw [TauCeti.fenchelConjugate_apply]
      refine iSup_le fun u ↦ ?_
      simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      rcases le_total u 0 with hu | hu
      · have hle : -u ≤ max (-u) (max 0 (1000 * (u - 1 / 2))) := le_max_left _ _
        nlinarith [hs.1]
      · have hle : (0 : ℝ) ≤ max (-u) (max 0 (1000 * (u - 1 / 2))) :=
          (le_max_left 0 _).trans (le_max_right _ _)
        nlinarith [hs.2]
    · rw [TauCeti.fenchelConjugate_apply]
      have hval : ((innerₗ ℝ (0 : ℝ) s : ℝ) : EReal) - f 0 = (0 : EReal) := by
        simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
          ← EReal.coe_zero, EReal.coe_eq_coe_iff]
        norm_num
      rw [← hval]
      exact le_iSup (fun u : ℝ ↦ ((innerₗ ℝ u s : ℝ) : EReal) - f u) 0
  have hfstar_1000 : TauCeti.fenchelConjugate (innerₗ ℝ) f 1000 = ((500 : ℝ) : EReal) := by
    apply le_antisymm
    · rw [TauCeti.fenchelConjugate_apply]
      refine iSup_le fun u ↦ ?_
      simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hle : 1000 * (u - 1 / 2) ≤ max (-u) (max 0 (1000 * (u - 1 / 2))) :=
        (le_max_right 0 _).trans (le_max_right _ _)
      linarith
    · rw [TauCeti.fenchelConjugate_apply]
      have hval : ((innerₗ ℝ (1 / 2 : ℝ) 1000 : ℝ) : EReal) - f (1 / 2) = ((500 : ℝ) : EReal) := by
        simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
          EReal.coe_eq_coe_iff]
        norm_num
      rw [← hval]
      exact le_iSup (fun u : ℝ ↦ ((innerₗ ℝ u 1000 : ℝ) : EReal) - f u) (1 / 2)
  have hfstar_ge_half : ∀ w : ℝ,
      ((w / 2 : ℝ) : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) f w := by
    intro w
    rw [TauCeti.fenchelConjugate_apply]
    have hval : ((innerₗ ℝ (1 / 2 : ℝ) w : ℝ) : EReal) - f (1 / 2) = ((w / 2 : ℝ) : EReal) := by
      simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff]
      have h0 : max (-(1 / 2 : ℝ)) (max 0 (1000 * (1 / 2 - 1 / 2))) = 0 := by norm_num
      rw [h0]; ring
    rw [← hval]
    exact le_iSup (fun u : ℝ ↦ ((innerₗ ℝ u w : ℝ) : EReal) - f u) (1 / 2)
  have h1000_min_half : ∀ w : ℝ,
      ((-⟪(1 / 2 : ℝ), (1000 : ℝ)⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ ℝ) f 1000 ≤
        ((-⟪(1 / 2 : ℝ), w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ ℝ) f w := by
    intro w
    rw [hfstar_1000]
    calc ((-⟪(1 / 2 : ℝ), (1000 : ℝ)⟫ : ℝ) : EReal) + ((500 : ℝ) : EReal)
        = (0 : EReal) := by
          rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
          simp only [RCLike.inner_apply, conj_trivial]; norm_num
      _ = ((-⟪(1 / 2 : ℝ), w⟫ : ℝ) : EReal) + ((w / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
          simp only [RCLike.inner_apply, conj_trivial]; ring
      _ ≤ ((-⟪(1 / 2 : ℝ), w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ ℝ) f w :=
          add_le_add le_rfl (hfstar_ge_half w)
  have hdual_grad : ∀ s : ℝ, s ≤ -1 / 2 → dualGradNeg h 1 0 s = 1 / 2 := fun s hs ↦ by
    symm
    have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) (1 / 2) := by norm_num
    rw [dualGradNeg_def,
      eq_proximalOp_iff_isMinOn_inner_add_proxRegularizer hh_cc zero_lt_one]
    refine ⟨by
        dsimp only [h]; rw [VariationalAnalysis.charIndicator_of_mem hhalf_mem]
        exact EReal.zero_ne_top,
      fun u ↦ ?_⟩
    by_cases hu : u ∈ Icc (-1 : ℝ) (1 / 2)
    · rw [proxRegularizer_def, proxRegularizer_def]
      simp only [h, VariationalAnalysis.charIndicator_of_mem hhalf_mem,
        VariationalAnalysis.charIndicator_of_mem hu, zero_add, sub_zero, RCLike.inner_apply,
        conj_trivial, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [hu.2, sq_nonneg (u - 1 / 2)]
    · rw [proxRegularizer_def h 1 0 u]
      dsimp only [h]
      rw [VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_add_top]
      exact le_top
  have hsmooth_neg : ∀ s : ℝ, s ≤ -1 / 2 → dualSmoothPart h 1 0 s = -s / 2 - 1 / 8 := fun s hs ↦ by
    rw [dualSmoothPart_def]
    have hconj : TauCeti.fenchelConjugate (innerₗ ℝ) (proxRegularizer h 1 0) (-s) =
        ((-s / 2 - 1 / 8 : ℝ) : EReal) := by
      apply le_antisymm
      · rw [TauCeti.fenchelConjugate_apply]
        refine iSup_le fun w ↦ ?_
        by_cases hw : w ∈ Icc (-1 : ℝ) (1 / 2)
        · rw [proxRegularizer_def]
          simp only [h, VariationalAnalysis.charIndicator_of_mem hw, zero_add, sub_zero,
            innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
            ← EReal.coe_sub, EReal.coe_le_coe_iff]
          nlinarith [hw.2, sq_nonneg (w - 1 / 2)]
        · rw [proxRegularizer_def]
          dsimp only [h]
          rw [VariationalAnalysis.charIndicator_of_notMem hw,
            EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          simp [EReal.sub_top]
      · rw [TauCeti.fenchelConjugate_apply]
        have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) (1 / 2) := by norm_num
        have hval : ((innerₗ ℝ (1 / 2 : ℝ) (-s) : ℝ) : EReal) - proxRegularizer h 1 0 (1 / 2) =
            ((-s / 2 - 1 / 8 : ℝ) : EReal) := by
          rw [proxRegularizer_def]
          simp only [h, VariationalAnalysis.charIndicator_of_mem hhalf_mem, zero_add, sub_zero,
            innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
            ← EReal.coe_sub, EReal.coe_eq_coe_iff]
          ring
        rw [← hval]
        exact le_iSup
          (fun w : ℝ ↦ ((innerₗ ℝ w (-s) : ℝ) : EReal) - proxRegularizer h 1 0 w) (1 / 2)
    rw [hconj, EReal.toReal_coe]
  have hprox_half : (proxObjective f h 1 0 (1 / 2)).toReal = 1 / 8 := by
    rw [proxObjective_def, proxRegularizer_def]
    have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) (1 / 2) := by norm_num
    dsimp only [f, h]
    rw [VariationalAnalysis.charIndicator_of_mem hhalf_mem, zero_add, sub_zero,
      Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.toReal_coe]
    norm_num
  have hgap_neg : ∀ s ∈ Icc (-1 : ℝ) (-1 / 2),
      (dualWolfeGap f h 1 0 s).toReal = -s / 2 := fun s hs ↦ by
    have hne : TauCeti.fenchelConjugate (innerₗ ℝ) f s ≠ ⊤ := by
      rw [hfstar_neg s ⟨hs.1, by linarith [hs.2]⟩]; exact EReal.zero_ne_top
    rw [toReal_dualWolfeGap_eq_proxObjective_add_dualObjective horacle zero_lt_one hne,
      hdual_grad s hs.2, hprox_half, toReal_dualObjective hf_cc hh_cc zero_lt_one 0 s hne,
      hfstar_neg s ⟨hs.1, by linarith [hs.2]⟩, EReal.toReal_zero, add_zero,
      hsmooth_neg s hs.2]
    ring
  -- Build the adaptive CG trajectory recursively: for 1 ≤ m ≤ 40 choose zbar = 1000,
  -- for m > 40 choose zbar = f'(dualGradNeg h 1 0 z).
  let stepBar : ℕ → ℝ → ℝ := fun m s ↦ if m ≤ 40 then 1000 else f' (dualGradNeg h 1 0 s)
  let z : ℕ → ℝ := Nat.rec (-1) (fun m prev ↦
    if m = 0 then -1
    else
      let zb := stepBar m prev
      let α := cgAdaptiveStep f h 1 0 prev zb
      α * prev + (1 - α) * zb)
  let zbar : ℕ → ℝ := fun j ↦ stepBar j (z j)
  let tau : ℕ → ℝ := fun j ↦ cgAdaptiveStep f h 1 0 (z j) (zbar j)
  have hz1 : z 1 = -1 := rfl
  have hz_step : ∀ j ≥ 1, z (j + 1) = tau j * z j + (1 - tau j) * zbar j := fun j hj ↦ by
    cases j with | zero => omega | succ m => simp [z, tau, zbar]
  -- Prove by induction that for 1 ≤ j ≤ 40, -1 ≤ z j ≤ -1 + (j - 1) / 2000 ≤ -1/2.
  have hz_range : ∀ j : ℕ, 1 ≤ j → j ≤ 40 →
      -1 ≤ z j ∧ z j ≤ -1 + ((j : ℝ) - 1) / 2000 := by
    intro j hj1 hj40
    induction j, hj1 using Nat.le_induction with
    | base => rw [hz1]; norm_num
    | succ k hk ih =>
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      have hk40 : k ≤ 40 := by omega
      have hzk_le : z k ≤ -1 / 2 := by
        have hk_real : (k : ℝ) ≤ 40 := by exact_mod_cast hk40
        linarith
      have hzb : zbar k = 1000 := by simp [zbar, stepBar, hk40]
      have hgap_k : (dualWolfeGap f h 1 0 (z k)).toReal = -z k / 2 :=
        hgap_neg (z k) ⟨hlo, hzk_le⟩
      have hdist_pos : 0 < 1000 - z k := by linarith
      have hnorm_sq : ‖z k - zbar k‖ ^ 2 = (1000 - z k) ^ 2 := by
        rw [hzb, Real.norm_eq_abs, sq_abs]; ring
      have hα_pos : 0 ≤ 1 - (-z k / 2) / (1 * (1000 - z k) ^ 2) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        nlinarith
      have htau_eq : tau k = 1 - (-z k / 2) / (1000 - z k) ^ 2 := by
        dsimp only [tau]
        rw [cgAdaptiveStep_def, Optimization.adaptiveCgWeight_def, hgap_k, hnorm_sq,
          max_eq_right hα_pos, one_mul]
      have hstep_eq : z (k + 1) = z k + (-z k / 2) / (1000 - z k) := by
        rw [hz_step k hk, hzb, htau_eq]
        have hne : 1000 - z k ≠ 0 := ne_of_gt hdist_pos
        field_simp [hne]; ring
      have hinc_nn : 0 ≤ (-z k / 2) / (1000 - z k) := div_nonneg (by linarith) (le_of_lt hdist_pos)
      have hinc_le : (-z k / 2) / (1000 - z k) ≤ 1 / 2000 := by
        rw [div_le_div_iff₀ hdist_pos (by norm_num : (0 : ℝ) < 2000)]
        linarith
      constructor
      · linarith
      · push_cast; linarith
  have hcg : IsCgRun f h 1 0 (f' 0) tau z zbar := by
    rw [isCgRun_def]
    refine ⟨zero_lt_one, ?_, by rw [hz1]; simp [f'], fun j hj ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · have hf0 : f' 0 = -1 := by simp [f']
      rw [hf0, hfstar_neg (-1) (by norm_num)]; exact EReal.zero_ne_top
    · dsimp only [tau]; rw [cgAdaptiveStep_def]
      exact Optimization.adaptiveCgWeight_mem_Icc
        (by
          by_cases htop : TauCeti.fenchelConjugate (innerₗ ℝ) f (z j) = ⊤
          · rw [dualWolfeGap_def, Optimization.compositeWolfeGap_def, htop]
            apply EReal.toReal_nonneg
            rw [EReal.top_add_of_ne_bot]
            · exact le_top
            · intro hbot
              have hle : (((innerSL ℝ (-dualGradNeg h 1 0 (z j))) (z j - 0) : ℝ) : EReal) -
                  TauCeti.fenchelConjugate (innerₗ ℝ) f 0 ≤ ⊥ := by
                rw [← hbot]
                exact le_iSup (fun p : ℝ ↦
                  ((((innerSL ℝ (-dualGradNeg h 1 0 (z j))).toLinearMap (z j - p) : ℝ) : EReal) -
                    TauCeti.fenchelConjugate (innerₗ ℝ) f p)) (0 : ℝ)
              rw [hfstar_neg 0 (by norm_num), sub_zero] at hle
              exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
          · exact EReal.toReal_nonneg (by
              rw [dualWolfeGap_def]
              exact Optimization.compositeWolfeGap_nonneg
                (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ)
                  (show f 0 ≠ ⊤ from EReal.coe_ne_top _) (z j)) htop))
        zero_le_one (sq_nonneg _)
    · by_cases hj40 : j ≤ 40
      · have hzb : zbar j = 1000 := by simp [zbar, stepBar, hj40]
        rw [hzb, hfstar_1000]; exact EReal.coe_ne_top _
      · have hzb : zbar j = f' (dualGradNeg h 1 0 (z j)) := by simp [zbar, stepBar, hj40]
        rw [hzb]
        exact (f_subgrad_isMin_cgSubproblem horacle zero_lt_one (x₀ := 0) (z_j := z j)).1.1
    · intro w
      by_cases hj40 : j ≤ 40
      · have hzb : zbar j = 1000 := by simp [zbar, stepBar, hj40]
        have hzj := (hz_range j hj hj40).2
        have hzj_le : z j ≤ -1 / 2 := by
          have hj_real : (j : ℝ) ≤ 40 := by exact_mod_cast hj40
          linarith
        rw [hzb, hdual_grad (z j) hzj_le]
        exact h1000_min_half w
      · have hzb : zbar j = f' (dualGradNeg h 1 0 (z j)) := by simp [zbar, stepBar, hj40]
        rw [hzb]
        exact (f_subgrad_isMin_cgSubproblem horacle zero_lt_one (x₀ := 0) (z_j := z j)).1.2 w
    · simpa only [smul_eq_mul] using hz_step j hj
  refine ⟨horacle, h0_dom, hopt, by norm_num, tau, z, zbar, hcg, fun _ _ ↦ rfl, ?_⟩
  intro x u
  have hx_eq : ∀ j : ℕ, 1 ≤ j → j ≤ 40 → x j = 1 / 2 := fun j hj1 hj40 ↦ by
    dsimp only [x]
    have hzj := (hz_range j hj1 hj40).2
    have hj_real : (j : ℝ) ≤ 40 := by exact_mod_cast hj40
    exact hdual_grad (z j) (by linarith)
  have hu_eq : ∀ j : ℕ, 1 ≤ j → j ≤ 40 → u j = 1 / 2 := by
    intro j hj1 hj40
    induction j, hj1 using Nat.le_induction with
    | base => dsimp only [u]; rw [cgPrimalAux_one]; exact hx_eq 1 le_rfl (by omega)
    | succ k hk ih =>
      dsimp only [u] at ih ⊢
      rw [cgPrimalAux_succ pdcpWeight x hk, ih (by omega), hx_eq k hk (by omega)]
      simp only [smul_eq_mul]; ring
  have hz40 := hz_range 40 (by norm_num) le_rfl
  have hz40_le : z 40 ≤ -1 / 2 := by linarith [hz40.2]
  have hne40 : TauCeti.fenchelConjugate (innerₗ ℝ) f (z 40) ≠ ⊤ := by
    rw [hfstar_neg (z 40) ⟨hz40.1, by linarith⟩]; exact EReal.zero_ne_top
  rw [hu_eq 40 (by norm_num) le_rfl, hprox_half,
    toReal_dualObjective hf_cc hh_cc zero_lt_one 0 (z 40) hne40,
    hfstar_neg (z 40) ⟨hz40.1, by linarith⟩, EReal.toReal_zero, add_zero,
    hsmooth_neg (z 40) hz40_le]
  linarith

/-- **Erratum 6 counterexample**:
Off the nonnegative orthant at `x = (-1, 0) \in \mathbb{R}^2`, the active coordinate set is
`\mathcal{I}(x) = \{0\}` and the unsigned formula `\sum_{j \in \mathcal{I}(x)} \lambda_j e_j` gives
`g_x = (1, 0)`, which violates `\|x\|_\infty + \langle g_x, 0 - x \rangle \le \|0\|_\infty`. -/
theorem errata_linf_subdiff_needs_sign_off_nonneg :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    activeMaxCoords x = {0} ∧
      linfUniformSubgrad x = WithLp.toLp 2 ![1, 0] ∧
      ¬ (linfNorm x + ⟪linfUniformSubgrad x, (0 : EuclideanSpace ℝ (Fin 2)) - x⟫ ≤
          linfNorm (0 : EuclideanSpace ℝ (Fin 2))) := by
  intro x
  have hnorm_x : linfNorm x = 1 := by
    apply le_antisymm
    · rw [linfNorm_le_iff]; intro i; fin_cases i <;> simp [x]
    · have h0 := abs_apply_le_linfNorm x 0
      simpa [x] using h0
  have hnorm_zero : linfNorm (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    apply le_antisymm
    · rw [linfNorm_le_iff]; intro i; simp
    · exact linfNorm_nonneg 0
  have hact : activeMaxCoords x = {0} := by
    ext i
    simp only [mem_activeMaxCoords_iff, hnorm_x, Finset.mem_singleton]
    fin_cases i <;> simp [x]
  have hsubgrad : linfUniformSubgrad x = WithLp.toLp 2 ![1, 0] := by
    ext i
    simp only [linfUniformSubgrad_apply, hact, Finset.mem_singleton, Finset.card_singleton,
      Nat.cast_one, inv_one]
    fin_cases i <;> simp
  refine ⟨hact, hsubgrad, ?_⟩
  rw [hnorm_x, hnorm_zero, hsubgrad, PiLp.inner_apply]
  simp [x, Fin.sum_univ_two]

end Papers.arxiv_2412_00585
