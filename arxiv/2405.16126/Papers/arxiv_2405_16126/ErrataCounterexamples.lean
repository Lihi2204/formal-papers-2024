module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.LowerBoundsCC
public import Papers.arxiv_2405_16126.LowerBoundsCCComm
public import Papers.arxiv_2405_16126.LowerBoundsCCRounds

/-!
# Formalization Notes 4–6c (Convex-Concave) Counterexamples

Machine-checked counterexamples on canonical carriers for verified convex-concave lower-bound
edge-case discrepancies (Notes 4, 5, 6a-CC, 6b, 6c) in `main.tex`
(`arXiv:2405.16126`). Notes 1–3 live in `ErrataAlgorithmCounterexamples`, Notes 6a-SCSC and
7a–7c live in `ErrataSCSCCounterexamples`, Notes 6d–6e and 7d–7e live in `ErrataLowerBounds`,
and Note 7f lives in `ErrataSCSCAlgorithm`.

## Main declarations

- `Papers.arxiv_2405_16126.erratum4_upperBidiag_zero_gap_counterexample`: exhibits zero duality
  gap under the literal upper-bidiagonal orientation `upperBidiagMul`.
- `Papers.arxiv_2405_16126.erratum5_mod3_unbalanced_counterexample`: exhibits unbalanced
  $(\bmod\;3)$ group sizes at $n = 5$ (`main.tex` L1494).
- `Papers.arxiv_2405_16126.erratum6a_rowSplit_fails_componentwise_SS`,
  `Papers.arxiv_2405_16126.erratum6b_rowSplit_n2_collapses`,
  `Papers.arxiv_2405_16126.erratum6c_identical_nodes_no_n_lowerbound`: refute componentwise
  second-order similarity (CC), $n = 2$ communication bounds, and $\Omega(n)$ identical-node
  bounds.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`) and documented in
`Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`).

## Formalization notes

All statements verified on canonical carriers under standard Lean axioms.
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Convex-Concave Lower-Bound Counterexamples (Notes 4–6c) -/

/-- **Note 4 Counterexample** (Appendix E `\label{def:fcc}`–`\label{def:fcc3}`): for any $d \ge
4$, $c \in \mathbb{R}$, $R_x \ge 0$, and $R_y > 0$,
the literal upper-bidiagonal objective
$f_{\mathrm{lit}}(x, y) = c \langle x, A y \rangle - \frac{c R_y}{\sqrt{d}} \langle e_0, x \rangle$
on closed balls of diameter $R_x, R_y$ admits $(0, y_0)$ with
$y_0 = \frac{R_y}{\sqrt{d}} e_0 \in \mathcal{F}_1 \cap Y$ where `dualityGap = 0`. -/
theorem erratum4_upperBidiag_zero_gap_counterexample {d : ℕ} (hd : 4 ≤ d) {c Rx Ry : ℝ}
    (hRx : 0 ≤ Rx) (hRy : 0 < Ry) :
    let fLit : SaddleSpace (Vec d) (Vec d) → ℝ := fun z ↦
      c * inner ℝ z.fst (upperBidiagMul z.snd) -
      (c * Ry / Real.sqrt d) * inner ℝ (stdBasis0 d) z.fst
    let Xset : Set (Vec d) := Metric.closedBall 0 (Rx / 2)
    let Yset : Set (Vec d) := Metric.closedBall 0 (Ry / 2)
    let y₀ : Vec d := (Ry / Real.sqrt d) • stdBasis0 d
    (0 : Vec d) ∈ Xset ∧ y₀ ∈ Yset ∧ inZeroChain 1 (0 : Vec d) ∧ inZeroChain 1 y₀ ∧
    dualityGap Xset Yset fLit (mkZ 0 y₀) = 0 := by
  intro fLit Xset Yset y₀
  have hd0 : 0 < d := by omega
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd0)
  have he0_norm : ‖stdBasis0 d‖ = 1 := by
    have hsq : ‖stdBasis0 d‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, hd0⟩]
      · simp [stdBasis0_apply]
      · intro j _ hj; simp [stdBasis0_apply, show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg (stdBasis0 d)]
  have hy0_mem : y₀ ∈ Yset := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [y₀, norm_smul, he0_norm, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ Ry / Real.sqrt d)]
    have h2sd : (2 : ℝ) ≤ Real.sqrt d := by
      have h1 := Real.sqrt_le_sqrt (show (2 : ℝ) ^ 2 ≤ d by exact_mod_cast hd)
      rwa [Real.sqrt_sq (by norm_num)] at h1
    rw [div_le_div_iff₀ hsd_pos (by norm_num)]; nlinarith
  have hy0_chain : inZeroChain 1 y₀ := fun j hj ↦ by
    change (Ry / Real.sqrt d) * (stdBasis0 d).ofLp j = 0
    simp only [stdBasis0_apply, show j.val ≠ 0 by omega, ↓reduceIte, mul_zero]
  have hAy0 : upperBidiagMul y₀ = (Ry / Real.sqrt d) • stdBasis0 d := by
    apply WithLp.ofLp_injective 2; ext j
    simp only [upperBidiagMul_apply, y₀, PiLp.smul_apply, smul_eq_mul, stdBasis0_apply]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · by_cases hlt : j.val + 1 < d
      · simp [hj0, hlt]
      · simp [hj0, hlt]
  have hf_x : ∀ x' : Vec d, fLit (mkZ x' y₀) = 0 := fun x' ↦ by
    simp only [fLit, mkZ_fst, mkZ_snd, hAy0, inner_smul_right, real_inner_comm (stdBasis0 d) x']
    ring
  have hf_y : ∀ y' : Vec d, fLit (mkZ 0 y') = 0 := fun y' ↦ by
    simp only [fLit, mkZ_fst, mkZ_snd, inner_zero_left, inner_zero_right, mul_zero, sub_zero]
  have h0X : (0 : Vec d) ∈ Xset := Metric.mem_closedBall_self (by positivity)
  have h0Y : (0 : Vec d) ∈ Yset := Metric.mem_closedBall_self (by positivity)
  have hgap : dualityGap Xset Yset fLit (mkZ 0 y₀) = 0 := by
    rw [dualityGap_def, mkZ_fst, mkZ_snd]
    have hS1 : (fun y' ↦ fLit (mkZ 0 y')) '' Yset = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨y', _, hy'⟩ ↦ hy' ▸ hf_y y', fun hr ↦ ⟨0, h0Y, hr ▸ hf_y 0⟩⟩
    have hS2 : (fun x' ↦ fLit (mkZ x' y₀)) '' Xset = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨x', _, hx'⟩ ↦ hx' ▸ hf_x x', fun hr ↦ ⟨0, h0X, hr ▸ hf_x 0⟩⟩
    rw [hS1, hS2, csSup_singleton, csInf_singleton, sub_self]
  exact ⟨h0X, hy0_mem, inZeroChain_zero 1, hy0_chain, hgap⟩

/-- **Note 5 Counterexample** (Appendix E `\label{def:ficc}`, `main.tex` L1494): for $n = 5$,
$d = 3$, and any $\delta > 0$, the literal 1-indexed condition $i - 1 \equiv 1, 2 \pmod{3}$ assigns
$2$ clients ($i \in \{2, 5\}$) to $A_1$ and only $1$ client ($i = 3$) to $A_2$, so the average
$\frac{1}{5} \sum_{i=1}^5 f_i(x, y)$ strictly fails to equal the stated global objective. -/
theorem erratum5_mod3_unbalanced_counterexample {δ Ry : ℝ} (hδ : 0 < δ) :
    let fLit : Fin 5 → SaddleSpace (Vec 3) (Vec 3) → ℝ := fun i z ↦
      if i.val % 3 = 1 then
        (δ / 4) * inner ℝ z.fst (upperBidiagParMul 0 z.snd) -
        (δ * Ry / (2 * Real.sqrt 3)) * inner ℝ (stdBasis0 3) z.fst
      else if i.val % 3 = 2 then
        (δ / 4) * inner ℝ z.fst (upperBidiagParMul 1 z.snd)
      else 0
    let target : SaddleSpace (Vec 3) (Vec 3) → ℝ := fun z ↦
      (δ / 6) * inner ℝ z.fst (upperBidiagMul z.snd) -
      (δ * Ry / (6 * Real.sqrt 3)) * inner ℝ (stdBasis0 3) z.fst
    let x : Vec 3 := WithLp.toLp 2 ![0, 1, 0]
    let y : Vec 3 := WithLp.toLp 2 ![0, 0, 1]
    avgObjective fLit (mkZ x y) ≠ target (mkZ x y) := by
  intro fLit target x y hEq
  have hxAy0 : inner ℝ x (upperBidiagParMul 0 y) = -2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, upperBidiagParMul_apply]
    norm_num [x, y]
  have hxAy1 : inner ℝ x (upperBidiagParMul 1 y) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, upperBidiagParMul_apply]
    norm_num [x, y]
  have hxAy : inner ℝ x (upperBidiagMul y) = -1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, upperBidiagMul_apply]
    norm_num [x, y]
  have hxe0 : inner ℝ (stdBasis0 3) x = 0 := by
    rw [inner_stdBasis0 (by norm_num)]; norm_num [x]
  have hLHS : avgObjective fLit (mkZ x y) = -δ / 5 := by
    rw [avgObjective_def, Fin.sum_univ_five]
    dsimp only [fLit, mkZ_fst, mkZ_snd]
    have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, hxAy0, hxAy1, hxe0]
    norm_num; ring
  have hRHS : target (mkZ x y) = -δ / 6 := by
    dsimp only [target, mkZ_fst, mkZ_snd]; rw [hxAy, hxe0]; ring
  rw [hLHS, hRHS] at hEq; linarith

/-- **Note 6a Counterexample** (Appendix E `\label{def:ficc2}`): for $n = 100$, $d = 3$,
$\delta = 1$, $R_y = 1$, the row-split construction `ccCommLocalObj` scales local operators by
$\sqrt{n}\delta / 8 = 5/4$, violating componentwise `IsSecondOrderSimilar (ccCommLocalObj ...) δ` at
node `i = 1` with $z = (0, e_0)$ ($\|F_1(z) - F(z)\| > 1 = \delta \|z\|$). -/
theorem erratum6a_rowSplit_fails_componentwise_SS :
    ¬ IsSecondOrderSimilar (ccCommLocalObj (n := 100) (by norm_num : 2 ≤ 100) 3 1 1) 1 := by
  intro hss
  have hlip := lipschitz_sub_avgSaddleOp_of_secondOrderSimilar hss ⟨1, by norm_num⟩
    (mkZ 0 (stdBasis0 3)) 0
  have h100 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he0_norm : ‖stdBasis0 3‖ = 1 := by
    have hsq : ‖stdBasis0 3‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [stdBasis0_apply]
    nlinarith [norm_nonneg (stdBasis0 3)]
  have hz_norm : ‖mkZ (0 : Vec 3) (stdBasis0 3) - 0‖ = 1 := by
    have hsq : ‖mkZ (0 : Vec 3) (stdBasis0 3) - 0‖ ^ 2 = 1 := by
      rw [sub_zero, norm_mkZ_sq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
        he0_norm, one_pow]
    nlinarith [norm_nonneg (mkZ (0 : Vec 3) (stdBasis0 3) - 0)]
  have hrow0 : rowSplitLowerMul (by norm_num : 2 ≤ 100) ⟨1, by norm_num⟩ (stdBasis0 3) =
      stdBasis0 3 := by
    apply WithLp.ofLp_injective 2; ext j
    change (rowProj (by norm_num : 2 ≤ 100) ⟨1, by norm_num⟩
      (lowerBidiagMul (stdBasis0 3))).ofLp j = (stdBasis0 3).ofLp j
    rw [rowProj_apply]
    have hown0 : rowOwner (by norm_num : 2 ≤ 100) 0 = ⟨1, by norm_num⟩ :=
      Fin.ext (by rw [rowOwner_val])
    have hown1 : rowOwner (by norm_num : 2 ≤ 100) 1 = ⟨2, by norm_num⟩ :=
      Fin.ext (by rw [rowOwner_val])
    have hown2 : rowOwner (by norm_num : 2 ≤ 100) 2 = ⟨3, by norm_num⟩ :=
      Fin.ext (by rw [rowOwner_val])
    fin_cases j
    · simp [hown0, lowerBidiagMul_apply, stdBasis0_apply]
    · simp [hown1, stdBasis0_apply]
    · simp [hown2, stdBasis0_apply]
  have hlow0 : lowerBidiagMul (stdBasis0 3) = WithLp.toLp 2 ![1, -1, 0] := by
    apply WithLp.ofLp_injective 2; ext j
    fin_cases j <;> simp [lowerBidiagMul_apply, stdBasis0_apply]
  have hF1 : canonicalSaddleOp (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1 ⟨1, by norm_num⟩)
        (mkZ 0 (stdBasis0 3)) -
      canonicalSaddleOp (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1 ⟨1, by norm_num⟩) 0 =
      mkZ ((5 / 4 : ℝ) • stdBasis0 3) 0 := by
    have hadj := inner_ccCommOp (by norm_num : 2 ≤ 100) (1 : ℝ) ⟨1, by norm_num⟩ (d := 3)
    simp only [ccCommLocalObj_def, canonicalSaddleOp_bilinearObj _ _ _ hadj]
    apply saddleSpace_ext
    · change (ccCommOp (by norm_num : 2 ≤ 100) 3 1 ⟨1, by norm_num⟩ (stdBasis0 3) -
          ccCommShift (by norm_num : 2 ≤ 100) 3 1 1 ⟨1, by norm_num⟩) -
        (ccCommOp (by norm_num : 2 ≤ 100) 3 1 ⟨1, by norm_num⟩ 0 -
          ccCommShift (by norm_num : 2 ≤ 100) 3 1 1 ⟨1, by norm_num⟩) = _
      have hscale : Real.sqrt (100 : ℕ) * (1 : ℝ) / 8 = (5 / 4 : ℝ) := by
        rw [Nat.cast_ofNat, h100]; norm_num
      change (Real.sqrt (100 : ℕ) * (1 : ℝ) / 8) •
            rowSplitLowerCLM _ 3 ⟨1, by norm_num⟩ (stdBasis0 3) - _ -
        ((Real.sqrt (100 : ℕ) * (1 : ℝ) / 8) • rowSplitLowerCLM _ 3 ⟨1, by norm_num⟩ 0 - _) = _
      simp only [map_zero, sub_sub_sub_cancel_right, rowSplitLowerCLM_apply, hrow0, hscale,
        smul_zero, sub_zero, mkZ_fst]
    · change -ccCommOpAdj (by norm_num : 2 ≤ 100) 3 1 ⟨1, by norm_num⟩ 0 -
        -ccCommOpAdj (by norm_num : 2 ≤ 100) 3 1 ⟨1, by norm_num⟩ 0 = 0
      abel
  have havg_bi : avgObjective (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1) =
      bilinearObj (((1 : ℝ) / (8 * Real.sqrt (100 : ℕ))) • lowerBidiagCLM 3)
        ((((1 : ℝ) / (8 * Real.sqrt (100 : ℕ))) * 1 / Real.sqrt 3) • stdBasis0 3) := by
    funext z; rw [avgObjective_ccCommLocalObj (by norm_num : 2 ≤ 100) 1 1 z, bilinearObj_def]
    simp [inner_smul_right, inner_smul_left]
  have havg_adj : ∀ x y : Vec 3,
      inner ℝ x ((((1 : ℝ) / (8 * Real.sqrt (100 : ℕ))) • lowerBidiagCLM 3) y) =
      inner ℝ ((((1 : ℝ) / (8 * Real.sqrt (100 : ℕ))) • upperBidiagCLM 3) x) y := fun x y ↦ by
    simp [inner_smul_right, inner_smul_left, inner_lowerBidiagMul]
  have hFavg : canonicalSaddleOp (avgObjective (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1))
        (mkZ 0 (stdBasis0 3)) -
      canonicalSaddleOp (avgObjective (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1)) 0 =
      mkZ ((1 / 80 : ℝ) • lowerBidiagMul (stdBasis0 3)) 0 := by
    rw [havg_bi, canonicalSaddleOp_bilinearObj _ _ _ havg_adj,
      canonicalSaddleOp_bilinearObj _ _ _ havg_adj]
    apply saddleSpace_ext
    · change (((1 : ℝ) / (8 * Real.sqrt (100 : ℕ))) • lowerBidiagCLM 3 (stdBasis0 3) - _) -
        (((1 : ℝ) / (8 * Real.sqrt (100 : ℕ))) • lowerBidiagCLM 3 0 - _) = _
      simp only [map_zero, sub_sub_sub_cancel_right, lowerBidiagCLM_apply, smul_zero, sub_zero,
        mkZ_fst]
      rw [show (1 : ℝ) / (8 * Real.sqrt (100 : ℕ)) = (1 / 80 : ℝ) by
        rw [Nat.cast_ofNat, h100]; norm_num]
    · change -(((1 : ℝ) / (8 * Real.sqrt (100 : ℕ))) • upperBidiagCLM 3 0) -
        -(((1 : ℝ) / (8 * Real.sqrt (100 : ℕ))) • upperBidiagCLM 3 0) = 0
      abel
  let diffV : Vec 3 := WithLp.toLp 2 ![99 / 80, 1 / 80, 0]
  have hdiff_eq : (canonicalSaddleOp (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1 ⟨1, by norm_num⟩)
          (mkZ 0 (stdBasis0 3)) -
        canonicalSaddleOp (avgObjective (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1))
          (mkZ 0 (stdBasis0 3))) -
      (canonicalSaddleOp (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1 ⟨1, by norm_num⟩) 0 -
        canonicalSaddleOp (avgObjective (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1)) 0) =
      mkZ diffV 0 := by
    rw [show ∀ a b c d : SaddleSpace (Vec 3) (Vec 3), (a - b) - (c - d) = (a - c) - (b - d) by
        intros; abel,
      hF1, hFavg, hlow0, mkZ_sub, sub_zero]
    congr 1; apply WithLp.ofLp_injective 2; ext j
    fin_cases j <;> simp [diffV, stdBasis0_apply]; norm_num
  rw [hdiff_eq, hz_norm, one_mul] at hlip
  have hsq : 1 ^ 2 < ‖mkZ diffV (0 : Vec 3)‖ ^ 2 := by
    rw [norm_mkZ_sq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num [diffV]
  have hlt : (1 : ℝ) < ‖mkZ diffV (0 : Vec 3)‖ := by nlinarith [norm_nonneg (mkZ diffV (0 : Vec 3))]
  linarith

private lemma lowerBidiagMul_stdBasis {d k : ℕ} (hk : k + 1 < d) :
    lowerBidiagMul (EuclideanSpace.single (⟨k, by omega⟩ : Fin d) (1 : ℝ)) =
      EuclideanSpace.single (⟨k, by omega⟩ : Fin d) (1 : ℝ) -
      EuclideanSpace.single (⟨k + 1, hk⟩ : Fin d) (1 : ℝ) := by
  apply WithLp.ofLp_injective 2; ext j
  change (lowerBidiagMul (EuclideanSpace.single (⟨k, by omega⟩ : Fin d) (1 : ℝ))).ofLp j =
    (EuclideanSpace.single (⟨k, by omega⟩ : Fin d) (1 : ℝ)).ofLp j -
    (EuclideanSpace.single (⟨k + 1, hk⟩ : Fin d) (1 : ℝ)).ofLp j
  rw [lowerBidiagMul_apply]
  simp only [EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff]
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · by_cases hjk : j.val = k + 1
    · simp [hjk]
    · simp [hj0, hjk, show j.val - 1 ≠ k by omega]

private lemma upperBidiagMul_stdBasis {d k : ℕ} (hk : k < d) :
    upperBidiagMul (EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ)) =
      if hk0 : k = 0 then EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)
      else EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) -
        EuclideanSpace.single (⟨k - 1, by omega⟩ : Fin d) (1 : ℝ) := by
  apply WithLp.ofLp_injective 2; ext j
  change (upperBidiagMul (EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ))).ofLp j = _
  rw [upperBidiagMul_apply]
  by_cases hk0 : k = 0
  · subst hk0; simp only [↓reduceDIte, EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff]
    by_cases hlt : j.val + 1 < d
    · simp [hlt]
    · simp [hlt]
  · simp only [hk0, ↓reduceDIte, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply,
      Fin.ext_iff]
    by_cases hlt : j.val + 1 < d
    · simp only [hlt, ↓reduceDIte]
      by_cases hjk : j.val = k
      · simp [hjk, show k ≠ k - 1 by omega]
      · by_cases hj1 : j.val + 1 = k
        · have hj_eq : j.val = k - 1 := by omega
          simp [hj_eq, show k - 1 ≠ k by omega, show k - 1 + 1 = k by omega]
        · simp [hjk, hj1, show j.val ≠ k - 1 by omega]
    · simp [hlt, show j.val ≠ k - 1 by omega]

private lemma stdBasis0_eq_single {d : ℕ} (hd : 0 < d) :
    stdBasis0 d = EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
  apply WithLp.ofLp_injective 2; ext j
  simp [stdBasis0_apply, EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff]

private lemma span_single_chain {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (gradX gradY : Fin n → Vec d → Vec d → Vec d) (i : Fin n) (c shift : ℝ) (hc : c ≠ 0)
    (hX : ∀ y : Vec d, gradX i 0 y = c • lowerBidiagMul y - shift • stdBasis0 d)
    (hY : ∀ x : Vec d, gradY i x 0 = c • upperBidiagMul x)
    {M₀ : DFOMemory n d} {r₀ c₀ g₀ : ℕ} (htr₀ : DFOTrace hn gradX gradY M₀ r₀ c₀ g₀)
    (he0 : stdBasis0 d ∈ M₀.memX i) :
    ∀ m : ℕ, 1 ≤ m → (hmd : m ≤ d) → ∃ M : DFOMemory n d, ∃ g : ℕ,
      DFOTrace hn gradX gradY M r₀ c₀ g ∧ g ≤ g₀ + 2 * m - 1 ∧
      M₀.memX i ≤ M.memX i ∧ M₀.memY i ≤ M.memY i ∧
      (∀ k : ℕ, (hk : k < m) →
        EuclideanSpace.single (⟨k, by omega⟩ : Fin d) (1 : ℝ) ∈ M.memX i ∧
        EuclideanSpace.single (⟨k, by omega⟩ : Fin d) (1 : ℝ) ∈ M.memY i) := by
  intro m hm1 hmd
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have he0' : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈ M₀.memX i := by
        rwa [← stdBasis0_eq_single hd]
      let Mb := M₀.localGradCall gradX gradY i (EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1) 0
      have htrb : DFOTrace hn gradX gradY Mb r₀ c₀ (g₀ + 1) :=
        DFOTrace.localCall i _ 0 he0' (Submodule.zero_mem _) htr₀
      have hsubX : M₀.memX i ≤ Mb.memX i := by simp [Mb, DFOMemory.localGradCall_memX]
      have hsubY : M₀.memY i ≤ Mb.memY i := by simp [Mb, DFOMemory.localGradCall_memY]
      have h0Y : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈ Mb.memY i := by
        have hg : gradY i (EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1) 0 =
            c • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
          rw [hY, upperBidiagMul_stdBasis hd]; simp
        have hmem_g : gradY i (EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1) 0 ∈ Mb.memY i := by
          simp only [Mb, DFOMemory.localGradCall_memY, ↓reduceIte]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        rw [hg] at hmem_g
        simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hmem_g
      refine ⟨Mb, g₀ + 1, htrb, by omega, hsubX, hsubY, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨hsubX he0', h0Y⟩
    · obtain ⟨Ma, ga, htra, hga, hleX, hleY, hmem⟩ := ih hmpos (by omega)
      have hpredX := (hmem (m - 1) (by omega)).1
      have hpredY := (hmem (m - 1) (by omega)).2
      let Mb := Ma.localGradCall gradX gradY i 0 (EuclideanSpace.single ⟨m - 1, by omega⟩ 1)
      have htrb : DFOTrace hn gradX gradY Mb r₀ c₀ (ga + 1) :=
        DFOTrace.localCall i 0 _ (Submodule.zero_mem _) hpredY htra
      have hsubXb : Ma.memX i ≤ Mb.memX i := by simp [Mb, DFOMemory.localGradCall_memX]
      have hsubYb : Ma.memY i ≤ Mb.memY i := by simp [Mb, DFOMemory.localGradCall_memY]
      have hmX : EuclideanSpace.single (⟨m, by omega⟩ : Fin d) (1 : ℝ) ∈ Mb.memX i := by
        have hsucc_eq : (⟨(m - 1) + 1, by omega⟩ : Fin d) = ⟨m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hg : gradX i 0 (EuclideanSpace.single ⟨m - 1, by omega⟩ 1) =
            c • (EuclideanSpace.single ⟨m - 1, by omega⟩ 1 -
              EuclideanSpace.single (⟨m, by omega⟩ : Fin d) (1 : ℝ)) - shift • stdBasis0 d := by
          rw [hX, lowerBidiagMul_stdBasis (by omega : (m - 1) + 1 < d), hsucc_eq]
        have hmem_g : gradX i 0 (EuclideanSpace.single ⟨m - 1, by omega⟩ 1) ∈ Mb.memX i := by
          simp only [Mb, DFOMemory.localGradCall_memX, ↓reduceIte]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        rw [hg] at hmem_g
        have hsh : shift • stdBasis0 d ∈ Mb.memX i := Submodule.smul_mem _ _ (hsubXb (hleX he0))
        have hdiff0 : c • (EuclideanSpace.single ⟨m - 1, by omega⟩ 1 -
            EuclideanSpace.single (⟨m, by omega⟩ : Fin d) (1 : ℝ)) ∈ Mb.memX i := by
          simpa using Submodule.add_mem _ hmem_g hsh
        have hdiff : EuclideanSpace.single ⟨m - 1, by omega⟩ 1 -
            EuclideanSpace.single (⟨m, by omega⟩ : Fin d) (1 : ℝ) ∈ Mb.memX i := by
          simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hdiff0
        simpa using Submodule.sub_mem _ (hsubXb hpredX) hdiff
      let Mc := Mb.localGradCall gradX gradY i (EuclideanSpace.single ⟨m, by omega⟩ 1) 0
      have htrc : DFOTrace hn gradX gradY Mc r₀ c₀ (ga + 1 + 1) :=
        DFOTrace.localCall i _ 0 hmX (Submodule.zero_mem _) htrb
      have hsubXc : Mb.memX i ≤ Mc.memX i := by simp [Mc, DFOMemory.localGradCall_memX]
      have hsubYc : Mb.memY i ≤ Mc.memY i := by simp [Mc, DFOMemory.localGradCall_memY]
      have hmY : EuclideanSpace.single (⟨m, by omega⟩ : Fin d) (1 : ℝ) ∈ Mc.memY i := by
        have hm0 : m ≠ 0 := by omega
        have hg : gradY i (EuclideanSpace.single ⟨m, by omega⟩ 1) 0 =
            c • (EuclideanSpace.single ⟨m, by omega⟩ 1 -
              EuclideanSpace.single (⟨m - 1, by omega⟩ : Fin d) (1 : ℝ)) := by
          rw [hY, upperBidiagMul_stdBasis (by omega)]; simp [hm0]
        have hmem_g : gradY i (EuclideanSpace.single ⟨m, by omega⟩ 1) 0 ∈ Mc.memY i := by
          simp only [Mc, DFOMemory.localGradCall_memY, ↓reduceIte]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        rw [hg] at hmem_g
        have hdiff : EuclideanSpace.single ⟨m, by omega⟩ 1 -
            EuclideanSpace.single (⟨m - 1, by omega⟩ : Fin d) (1 : ℝ) ∈ Mc.memY i := by
          simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hmem_g
        simpa using Submodule.add_mem _ hdiff (hsubYc (hsubYb hpredY))
      refine ⟨Mc, ga + 1 + 1, htrc, by omega, le_trans hleX (le_trans hsubXb hsubXc),
        le_trans hleY (le_trans hsubYb hsubYc), fun k hk ↦ ?_⟩
      by_cases hkm : k < m
      · exact ⟨hsubXc (hsubXb (hmem k hkm).1), hsubYc (hsubYb (hmem k hkm).2)⟩
      · have heq : k = m := by omega
        subst heq; exact ⟨hsubXc hmX, hmY⟩

private lemma vec_mem_of_single_mem {d : ℕ} {S : Submodule ℝ (Vec d)}
    (hbas : ∀ k : ℕ, (hk : k < d) →
      EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈ S) (v : Vec d) : v ∈ S := by
  have hv : v = ∑ k : Fin d, (v.ofLp k) • EuclideanSpace.single k (1 : ℝ) := by
    apply WithLp.ofLp_injective 2; ext j
    have hsum : (∑ k : Fin d, (v.ofLp k) • EuclideanSpace.single k (1 : ℝ)).ofLp j =
        ∑ k : Fin d, ((v.ofLp k) • EuclideanSpace.single k (1 : ℝ)).ofLp j := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change ((v.ofLp a) • EuclideanSpace.single a (1 : ℝ)).ofLp j +
          (∑ k ∈ s, (v.ofLp k) • EuclideanSpace.single k (1 : ℝ)).ofLp j = _
        rw [ih]
    rw [hsum, Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro k _ hk; simp [EuclideanSpace.single, hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hv]; exact Submodule.sum_mem S fun k _ ↦ Submodule.smul_mem S (v.ofLp k) (hbas k.val k.isLt)

private lemma lowerBidiag_saddle_dualityGap_zero {d : ℕ} (hd : 0 < d) {c Rx Ry : ℝ}
    (hRx : 0 ≤ Rx) (hRy : 0 < Ry) {f : SaddleSpace (Vec d) (Vec d) → ℝ}
    (hf : ∀ z, f z = c * inner ℝ z.fst (lowerBidiagMul z.snd) -
      (c * Ry / Real.sqrt d) * inner ℝ (stdBasis0 d) z.fst) :
    let Xset : Set (Vec d) := Metric.closedBall 0 Rx
    let Yset : Set (Vec d) := Metric.closedBall 0 Ry
    let xStar : Vec d := 0
    let yStar : Vec d := WithLp.toLp 2 fun _ : Fin d ↦ Ry / Real.sqrt d
    xStar ∈ Xset ∧ yStar ∈ Yset ∧ dualityGap Xset Yset f (mkZ xStar yStar) = 0 := by
  intro Xset Yset xStar yStar
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hyStar_mem : yStar ∈ Yset := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖yStar‖ ^ 2 = Ry ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [yStar, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hdR.le]
      field_simp [hdR.ne']
    nlinarith [norm_nonneg yStar]
  have hBy : lowerBidiagMul yStar = (Ry / Real.sqrt d) • stdBasis0 d := by
    apply WithLp.ofLp_injective 2; ext j
    by_cases hj : j.val = 0 <;> simp [lowerBidiagMul_apply, yStar, stdBasis0_apply, hj]
  have hf_x : ∀ x' : Vec d, f (mkZ x' yStar) = 0 := fun x' ↦ by
    rw [hf]; simp only [mkZ_fst, mkZ_snd, hBy, inner_smul_right, real_inner_comm (stdBasis0 d) x']
    ring
  have hf_y : ∀ y' : Vec d, f (mkZ xStar y') = 0 := fun y' ↦ by
    rw [hf]; simp only [xStar, mkZ_fst, mkZ_snd, inner_zero_left, inner_zero_right, mul_zero,
      sub_zero]
  have h0X : (0 : Vec d) ∈ Xset := Metric.mem_closedBall_self hRx
  have h0Y : (0 : Vec d) ∈ Yset := Metric.mem_closedBall_self hRy.le
  have hgap : dualityGap Xset Yset f (mkZ xStar yStar) = 0 := by
    rw [dualityGap_def, mkZ_fst, mkZ_snd]
    have hS1 : (fun y' ↦ f (mkZ xStar y')) '' Yset = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨y', _, hy'⟩ ↦ hy' ▸ hf_y y', fun hr ↦ ⟨0, h0Y, hr ▸ hf_y 0⟩⟩
    have hS2 : (fun x' ↦ f (mkZ x' yStar)) '' Xset = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨x', _, hx'⟩ ↦ hx' ▸ hf_x x', fun hr ↦ ⟨0, h0X, hr ▸ hf_x 0⟩⟩
    rw [hS1, hS2, csSup_singleton, csInf_singleton, sub_self]
  exact ⟨h0X, hyStar_mem, hgap⟩

/-- **Note 6b Counterexample** (Theorem 4 at $n = 2$, `main.tex` `\label{def:ficc2}` and
`\label{thm:lowerboundVG1cc}`): when $n = 2$, client `1` owns every row (`rowOwner _ j = 1`),
so `rowSplitLowerMul hn2 ⟨1, _⟩ = lowerBidiagMul` and for every $d \ge 1$ there exists a `DFOTrace`
using only `rounds = 2` communication rounds (`comm = 2`) whose server memory contains the exact
saddle point $(0, \frac{R_y}{\sqrt{d}} \mathbf{1})$, achieving `dualityGap = 0`. -/
theorem erratum6b_rowSplit_n2_collapses {d : ℕ} (hd : 0 < d) {δ Rx Ry : ℝ}
    (hδ : 0 < δ) (hRx : 0 ≤ Rx) (hRy : 0 < Ry) :
    let hn2 : 2 ≤ 2 := le_rfl
    let Xset : Set (Vec d) := Metric.closedBall 0 Rx
    let Yset : Set (Vec d) := Metric.closedBall 0 Ry
    let xStar : Vec d := 0
    let yStar : Vec d := WithLp.toLp 2 fun _ : Fin d ↦ Ry / Real.sqrt d
    (∀ j : ℕ, rowOwner hn2 j = ⟨1, by omega⟩) ∧
    rowSplitLowerMul (d := d) hn2 ⟨1, by omega⟩ = lowerBidiagMul ∧
    (∃ (M : DFOMemory 2 d) (grads : ℕ),
      DFOTrace (by omega : 0 < 2) (ccCommGradX hn2 d δ Ry) (ccCommGradY hn2 d δ) M 2 2 grads ∧
      xStar ∈ Xset ∧ yStar ∈ Yset ∧ xStar ∈ M.memX ⟨0, by omega⟩ ∧
      yStar ∈ M.memY ⟨0, by omega⟩ ∧
      dualityGap Xset Yset (avgObjective (ccCommLocalObj hn2 d δ Ry)) (mkZ xStar yStar) = 0) := by
  intro hn2 Xset Yset xStar yStar
  have hown : ∀ j : ℕ, rowOwner hn2 j = ⟨1, by omega⟩ := fun j ↦
    Fin.ext (by simp [rowOwner_val, Nat.mod_one])
  have hsplit : rowSplitLowerMul (d := d) hn2 ⟨1, by omega⟩ = lowerBidiagMul := funext fun y ↦ by
    apply WithLp.ofLp_injective 2; ext j
    change (rowProj hn2 ⟨1, by omega⟩ (lowerBidiagMul y)).ofLp j = _
    rw [rowProj_apply]; simp [hown j.val]
  refine ⟨hown, hsplit, ?_⟩
  set sc : ℝ := Real.sqrt 2 * δ / 8
  have hsc : sc ≠ 0 := by positivity
  have hsc_shift : Real.sqrt 2 * δ * Ry / (8 * Real.sqrt d) ≠ 0 := by positivity
  let M0 := DFOMemory.init 2 d
  let M1 := M0.localGradCall (ccCommGradX hn2 d δ Ry) (ccCommGradY hn2 d δ) ⟨0, by omega⟩ 0 0
  have htr1 : DFOTrace (by omega : 0 < 2) (ccCommGradX hn2 d δ Ry) (ccCommGradY hn2 d δ)
      M1 0 0 1 := DFOTrace.localCall ⟨0, by omega⟩ 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
    DFOTrace.init
  let M2 := M1.commServerToClient (by omega : 0 < 2) {⟨1, by omega⟩}
  have htr2 : DFOTrace (by omega : 0 < 2) (ccCommGradX hn2 d δ Ry) (ccCommGradY hn2 d δ)
      M2 1 1 1 := by
    simpa only [Finset.card_singleton] using DFOTrace.serverToClient {⟨1, by omega⟩} htr1
  have he0_in_X : stdBasis0 d ∈ M2.memX ⟨1, by omega⟩ := by
    have hg0 : ccCommGradX hn2 d δ Ry ⟨0, by omega⟩ 0 0 =
        (-(Real.sqrt 2 * δ * Ry / (8 * Real.sqrt d))) • stdBasis0 d := by
      change (Real.sqrt (2 : ℕ) * δ / 8) • rowSplitLowerCLM hn2 d ⟨0, by omega⟩ 0 -
          (if (⟨0, by omega⟩ : Fin 2) = ⟨0, by omega⟩ then
            (Real.sqrt (2 : ℕ) * δ * Ry / (8 * Real.sqrt d)) • stdBasis0 d else 0) = _
      simp only [map_zero, smul_zero, ↓reduceIte, zero_sub, neg_smul, Nat.cast_ofNat]
    have hmem0 : ccCommGradX hn2 d δ Ry ⟨0, by omega⟩ 0 0 ∈ M1.memX ⟨0, by omega⟩ := by
      simp only [M1, DFOMemory.localGradCall_memX, ↓reduceIte]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    rw [hg0] at hmem0
    have he0_0 : stdBasis0 d ∈ M1.memX ⟨0, by omega⟩ := by
      have hsm := Submodule.smul_mem _ (-(Real.sqrt 2 * δ * Ry / (8 * Real.sqrt d)))⁻¹ hmem0
      rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hsc_shift), one_smul] at hsm
      exact hsm
    simp only [M2, DFOMemory.commServerToClient_memX, Finset.mem_singleton, ↓reduceIte]
    exact Submodule.mem_sup_right he0_0
  have hX1 : ∀ y : Vec d, ccCommGradX hn2 d δ Ry ⟨1, by omega⟩ 0 y =
      sc • lowerBidiagMul y - (0 : ℝ) • stdBasis0 d := fun y ↦ by
    change (Real.sqrt (2 : ℕ) * δ / 8) • rowSplitLowerCLM hn2 d ⟨1, by omega⟩ y -
        (if (⟨1, by omega⟩ : Fin 2) = ⟨0, by omega⟩ then
          (Real.sqrt (2 : ℕ) * δ * Ry / (8 * Real.sqrt d)) • stdBasis0 d else 0) = _
    have hne10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by simp
    simp only [rowSplitLowerCLM_apply, congrFun hsplit y, hne10, ↓reduceIte, zero_smul, sub_zero,
      Nat.cast_ofNat, sc]
  have hY1 : ∀ x : Vec d, ccCommGradY hn2 d δ ⟨1, by omega⟩ x 0 = sc • upperBidiagMul x :=
    fun x ↦ by
      have hsplitU : rowSplitUpperMul hn2 ⟨1, by omega⟩ x = upperBidiagMul x := by
        change upperBidiagMul (rowProj hn2 ⟨1, by omega⟩ x) = upperBidiagMul x
        congr 1; apply WithLp.ofLp_injective 2; ext j; rw [rowProj_apply]; simp [hown j.val]
      change (Real.sqrt (2 : ℕ) * δ / 8) • rowSplitUpperCLM hn2 d ⟨1, by omega⟩ x = _
      rw [rowSplitUpperCLM_apply, hsplitU, Nat.cast_ofNat]
  obtain ⟨M3, g3, htr3, _, _, _, hbas⟩ := span_single_chain (by omega : 0 < 2) hd
    (ccCommGradX hn2 d δ Ry) (ccCommGradY hn2 d δ) ⟨1, by omega⟩ sc 0 hsc hX1 hY1 htr2 he0_in_X
    d hd le_rfl
  let M4 := M3.commClientToServer (by omega : 0 < 2) {⟨1, by omega⟩}
  have htr4 : DFOTrace (by omega : 0 < 2) (ccCommGradX hn2 d δ Ry) (ccCommGradY hn2 d δ)
      M4 2 2 g3 := by
    simpa only [Finset.card_singleton] using DFOTrace.clientToServer {⟨1, by omega⟩} htr3
  have hyStar_memY : yStar ∈ M4.memY ⟨0, by omega⟩ := by
    have hbasY : ∀ k : ℕ, (hk : k < d) →
        EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈ M4.memY ⟨0, by omega⟩ := fun k hk ↦ by
      simp only [M4, DFOMemory.commClientToServer_memY, ↓reduceIte, Finset.sup_singleton]
      exact Submodule.mem_sup_right (hbas k hk).2
    exact vec_mem_of_single_mem hbasY yStar
  obtain ⟨hx_mem, hy_mem, hgap⟩ := lowerBidiag_saddle_dualityGap_zero hd hRx hRy
    (c := δ / (8 * Real.sqrt 2)) (avgObjective_ccCommLocalObj hn2 δ Ry)
  exact ⟨M4, g3, htr4, hx_mem, hy_mem, Submodule.zero_mem _, hyStar_memY, hgap⟩

/-- **Note 6c Counterexample** (Lemma 3 `\label{lem:lowerboundG2cc}`): on the identical-nodes
instance `ccIdenticalLocalObj`, for any $n \ge 1$ and $d \ge 1$, there exists a `DFOTrace` with
`rounds = 0` communication rounds (`comm = 0`) and `grads ≤ 2 * d` local gradient calls
(independent of $n$!) whose server memory contains the exact saddle point
$(0, \frac{R_y}{\sqrt{d}}\mathbf{1})$ where `dualityGap = 0`. -/
theorem erratum6c_identical_nodes_no_n_lowerbound {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {L Rx Ry : ℝ} (hL : 0 < L) (hRx : 0 ≤ Rx) (hRy : 0 < Ry) :
    let Xset : Set (Vec d) := Metric.closedBall 0 Rx
    let Yset : Set (Vec d) := Metric.closedBall 0 Ry
    let xStar : Vec d := 0
    let yStar : Vec d := WithLp.toLp 2 fun _ : Fin d ↦ Ry / Real.sqrt d
    ∃ (M : DFOMemory n d) (grads : ℕ),
      DFOTrace hn (ccIdenticalGradX n d L Ry) (ccIdenticalGradY n d L) M 0 0 grads ∧
      grads ≤ 2 * d ∧ xStar ∈ Xset ∧ yStar ∈ Yset ∧
      xStar ∈ M.memX ⟨0, hn⟩ ∧ yStar ∈ M.memY ⟨0, hn⟩ ∧
      dualityGap Xset Yset (avgObjective (ccIdenticalLocalObj n d L Ry)) (mkZ xStar yStar) = 0 := by
  intro Xset Yset xStar yStar
  set c : ℝ := L / 2
  have hc : c ≠ 0 := by positivity
  have hshift : L * Ry / (2 * Real.sqrt d) ≠ 0 := by positivity
  let M0 := DFOMemory.init n d
  let M1 := M0.localGradCall (ccIdenticalGradX n d L Ry) (ccIdenticalGradY n d L) ⟨0, hn⟩ 0 0
  have htr1 : DFOTrace hn (ccIdenticalGradX n d L Ry) (ccIdenticalGradY n d L) M1 0 0 1 :=
    DFOTrace.localCall ⟨0, hn⟩ 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _) DFOTrace.init
  have hX0 : ∀ y : Vec d, ccIdenticalGradX n d L Ry ⟨0, hn⟩ 0 y =
      c • lowerBidiagMul y - (L * Ry / (2 * Real.sqrt d)) • stdBasis0 d := fun _ ↦ rfl
  have hY0 : ∀ x : Vec d, ccIdenticalGradY n d L ⟨0, hn⟩ x 0 = c • upperBidiagMul x :=
    fun _ ↦ rfl
  have he0_in_X : stdBasis0 d ∈ M1.memX ⟨0, hn⟩ := by
    have hlow0 : lowerBidiagMul (0 : Vec d) = 0 := by
      apply WithLp.ofLp_injective 2; ext j; rw [lowerBidiagMul_apply]; split_ifs <;> simp
    have hg0 : ccIdenticalGradX n d L Ry ⟨0, hn⟩ 0 0 =
        (-(L * Ry / (2 * Real.sqrt d))) • stdBasis0 d := by
      rw [hX0, hlow0, smul_zero, zero_sub, neg_smul]
    have hmem0 : ccIdenticalGradX n d L Ry ⟨0, hn⟩ 0 0 ∈ M1.memX ⟨0, hn⟩ := by
      simp only [M1, DFOMemory.localGradCall_memX, ↓reduceIte]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    rw [hg0] at hmem0
    have hsm := Submodule.smul_mem (M1.memX ⟨0, hn⟩) (-(L * Ry / (2 * Real.sqrt d)))⁻¹ hmem0
    rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hshift), one_smul] at hsm
    exact hsm
  obtain ⟨Mf, gf, htrf, hgf, _, _, hbas⟩ := span_single_chain hn hd
    (ccIdenticalGradX n d L Ry) (ccIdenticalGradY n d L) ⟨0, hn⟩ c (L * Ry / (2 * Real.sqrt d)) hc
    hX0 hY0 htr1 he0_in_X d hd le_rfl
  obtain ⟨hx_mem, hy_mem, hgap⟩ := lowerBidiag_saddle_dualityGap_zero hd hRx hRy
    (c := L / 2) (avgObjective_ccIdenticalLocalObj hn L Ry)
  exact ⟨Mf, gf, htrf, by omega, hx_mem, hy_mem, Submodule.zero_mem _,
    vec_mem_of_single_mem (fun k hk ↦ (hbas k hk).2) yStar, hgap⟩

end Papers.arxiv_2405_16126
