module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanwei Zhang, Jamie Evans, Jingge Zhu,
   "Power Allocation for Compute-and-Forward over Fading Channels", arXiv:2411.09866 (v1),
   https://arxiv.org/abs/2411.09866v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09866.Defs

/-!
# Active-Set Properties, Existence, Unconditional Remark 2, and Bad-Set Analysis

Formalizes Section III-A1 (Remark 2 `\label{remark}` / `T_W_Com_v2.tex:223-231`, Lemma 1
`\label{lem_optimal_active_set}`, Lemma 2 `\label{lem_simple_prob}`, `T_W_Com_v2.tex:233-271`) and
Section III-A3 (`\label{eq_R_asm}`, `T_W_Com_v2.tex:435-441`) of Lanwei Zhang, Jamie Evans, and
Jingge Zhu, *Power Allocation for Compute-and-Forward over Fading Channels* (`arXiv:2411.09866v1`).

## Main declarations

- `div_one_add_lt_mul_div_one_add_mul`, `rawRate_smul_gt_of_one_lt`, `rawRateSym_mul_gt_of_one_lt`:
  ray-scaling strict monotonicity (Lemma 1 inequality `(a)`, `T_W_Com_v2.tex:240-245`).
- `rawRateSym_pos_of_mem_activeSetSym_of_isOptimalDP1Sym`, `trimPolicy`,
  `rawRate_pos_of_mem_activeSet_of_isOptimalDP1`, `rawRate_pos_of_mem_activeSet_trimPolicy`,
  `lemma1CounterexampleModel`, `lemma1_asymmetric_counterexample`: symmetric Lemma 1, asymmetric
  Lemma 1 under support compatibility or Pareto trimming, and $2 \times 2$ product counterexample.
- `eq_zero_of_notMem_activeSet`, `isOptimalDP2_of_isOptimalDP1`,
  `isOptimalDP2Sym_of_isOptimalDP1Sym`: Lemma 2 reducing $DP1$/$DP1^{(s)}$ to $DP2$/$DP2^{(s)}$.
- `exists_asymmetric_rawRate_pos_on_badSet`: bad-set asymmetric positive-rate witness.
- `exists_isOptimalDP1Sym`, `exists_isOptimalDP1`: Weierstrass compactness existence.
- `remark2WitnessPolicy`, `remark2_activeSet_ne_swap`, `exists_isOptimalDP1_remark2Model`,
  `remark2_exists_nonunique_optimal`, `remark2_exists_nonunique_optimal_activeSet`: unconditional
  Remark 2 non-uniqueness of optimal policies and active sets for $DP1$.
- `dp1SymObj_pos_of_exists_gt_zeroRatePower`: $\bar{P}/f_m > P_m^{(0)}$ positive-rate criterion.

## Formalization notes

In `arXiv:2411.09866v1`, Lemma 1 (`T_W_Com_v2.tex:238-250`) holds unconditionally for $DP1^{(s)}$
(`rawRateSym_pos_of_mem_activeSetSym_of_isOptimalDP1Sym`), while untrimmed asymmetric $DP1$ admits
an active state with $R_i < 0$ (`lemma1_asymmetric_counterexample`); it holds under support
compatibility or Pareto trimming (`trimPolicy`). See `Papers/arxiv_2411_09866/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2411_09866

open Real
open scoped InnerProductSpace BigOperators

section UnfoldingLemmas

variable {L M : ℕ}

theorem effChan_def (h p : Vec L) : effChan h p = hadamardProd (sqrtVec p) h := rfl
theorem rawRate_def (h a p : Vec L) :
    rawRate h a p = (1 / 2 : ℝ) * Real.logb 2
      ((‖a‖ ^ 2 - ⟪effChan h p, a⟫_ℝ ^ 2 / (1 + ‖effChan h p‖ ^ 2))⁻¹) := rfl
theorem dp1Obj_def (model : DiscreteFadingModel L M) (P : DiscretePolicy L M) :
    dp1Obj model P = ∑ m : Fin M, model.f m * compRate (model.h m) model.a (P m) := rfl
theorem dp2Obj_def (model : DiscreteFadingModel L M) (S : Finset (Fin M)) (P : DiscretePolicy L M) :
    dp2Obj model S P = ∑ m ∈ S, model.f m * rawRate (model.h m) model.a (P m) := rfl
theorem dp1SymObj_def (model : DiscreteFadingModel L M) (P : SymmetricPolicy M) :
    dp1SymObj model P = ∑ m : Fin M, model.f m * compRateSym (model.h m) model.a (P m) := rfl
theorem dp2SymObj_def (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (P : SymmetricPolicy M) :
    dp2SymObj model S P = ∑ m ∈ S, model.f m * rawRateSym (model.h m) model.a (P m) := rfl
private theorem rawRateSym_def (h a : Vec L) (P : ℝ) :
    rawRateSym h a P =
      (1 / 2 : ℝ) * Real.logb 2 ((1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a)) := rfl
private theorem productStateProb_def {numStates : Fin L → ℕ}
    (prob : ∀ i : Fin L, Fin (numStates i) → ℝ) (j : ∀ i : Fin L, Fin (numStates i)) :
    productStateProb prob j = ∏ i : Fin L, prob i (j i) := rfl

end UnfoldingLemmas

section RayScalingMonotonicity

variable {L : ℕ}

/-- Scalar fractional inequality `(a)` in Lemma 1 (`T_W_Com_v2.tex:245`):
for $x > 0$, $y \ge 0$, $\alpha > 1$, $x/(1+y) < \alpha x/(1+\alpha y)$. -/
theorem div_one_add_lt_mul_div_one_add_mul {x y α : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hα : 1 < α) : x / (1 + y) < (α * x) / (1 + α * y) := by
  have h1y : 0 < 1 + y := by linarith
  have h1αy : 0 < 1 + α * y := by nlinarith
  have hdiff : (α * x) / (1 + α * y) - x / (1 + y) = ((α - 1) * x) / ((1 + α * y) * (1 + y)) := by
    rw [div_sub_div _ _ (ne_of_gt h1αy) (ne_of_gt h1y)]; ring
  linarith [div_pos (mul_pos (by linarith : 0 < α - 1) hx) (mul_pos h1αy h1y)]

theorem inner_effChan_smul_sq {α : ℝ} (hα : 0 ≤ α) (h a p : Vec L) :
    ⟪effChan h (α • p), a⟫_ℝ ^ 2 = α * ⟪effChan h p, a⟫_ℝ ^ 2 := by
  rw [effChan_smul_right hα, real_inner_smul_left, mul_pow, Real.sq_sqrt hα]

theorem norm_effChan_smul_sq {α : ℝ} (hα : 0 ≤ α) (h p : Vec L) :
    ‖effChan h (α • p)‖ ^ 2 = α * ‖effChan h p‖ ^ 2 := by
  rw [effChan_smul_right hα, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hα]

/-- If $\|\mathbf{a}\|^2 \ge 1$ and $R_m(\mathbf{p}_m) > 0$, then
$(\sqrt{\mathbf{p}_m} \circ \mathbf{h}_m)^T \mathbf{a} \ne 0$ (`T_W_Com_v2.tex:241-245`). -/
theorem inner_effChan_ne_zero_of_rawRate_pos {h a p : Vec L}
    (ha : 1 ≤ ‖a‖ ^ 2) (hrate : 0 < rawRate h a p) : ⟪effChan h p, a⟫_ℝ ≠ 0 := by
  intro hzero
  have h_eq : rawRate h a p = rawRate h a 0 := by rw [rawRate_def, rawRate_zero_right]; simp [hzero]
  linarith [h_eq ▸ rawRate_zero_nonpos h ha]

/-- Ray-scaling strict monotonicity of $R_m$ (Lemma 1 `(a)`, `T_W_Com_v2.tex:240-245`):
for $\mathbf{a} \ne 0$, $\alpha > 1$, $(\sqrt{\mathbf{p}} \circ \mathbf{h})^T \mathbf{a} \ne 0$,
$R_m(\mathbf{p}) < R_m(\alpha \mathbf{p})$. -/
theorem rawRate_smul_gt_of_one_lt {h a p : Vec L} {α : ℝ}
    (ha : a ≠ 0) (hα : 1 < α) (hinner : ⟪effChan h p, a⟫_ℝ ≠ 0) :
    rawRate h a p < rawRate h a (α • p) := by
  have hα_nn : 0 ≤ α := by linarith
  have hfrac : ⟪effChan h p, a⟫_ℝ ^ 2 / (1 + ‖effChan h p‖ ^ 2) <
      ⟪effChan h (α • p), a⟫_ℝ ^ 2 / (1 + ‖effChan h (α • p)‖ ^ 2) := by
    rw [inner_effChan_smul_sq hα_nn, norm_effChan_smul_sq hα_nn]
    exact div_one_add_lt_mul_div_one_add_mul (sq_pos_of_ne_zero hinner) (sq_nonneg _) hα
  have hinv_lt : (‖a‖ ^ 2 - ⟪effChan h p, a⟫_ℝ ^ 2 / (1 + ‖effChan h p‖ ^ 2))⁻¹ <
      (‖a‖ ^ 2 - ⟪effChan h (α • p), a⟫_ℝ ^ 2 / (1 + ‖effChan h (α • p)‖ ^ 2))⁻¹ :=
    inv_strictAnti₀ (inv_pos.mp (rateArg_pos h ha (α • p))) (by linarith)
  rw [rawRate_def, rawRate_def]
  linarith [Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (rateArg_pos h ha p) hinv_lt]

/-- For $\|\mathbf{a}\|^2 \ge 1$, $\alpha > 1$, $R_m(\mathbf{p}) > 0$,
$R_m(\mathbf{p}) < R_m(\alpha \mathbf{p})$ (`T_W_Com_v2.tex:240-245`). -/
theorem rawRate_smul_gt_of_rawRate_pos {h a p : Vec L} {α : ℝ}
    (ha : 1 ≤ ‖a‖ ^ 2) (hα : 1 < α) (hrate : 0 < rawRate h a p) :
    rawRate h a p < rawRate h a (α • p) :=
  rawRate_smul_gt_of_one_lt (fun h0 ↦ by simp [h0] at ha; linarith) hα
    (inner_effChan_ne_zero_of_rawRate_pos ha hrate)

/-- Symmetric ray-scaling monotonicity (`T_W_Com_v2.tex:240-245, 274`): for $\mathbf{a} \ne 0$,
$P > 0$, $\alpha > 1$, $\mathbf{h}^T \mathbf{a} \ne 0$, $R_m(P) < R_m(\alpha P)$. -/
theorem rawRateSym_mul_gt_of_one_lt {h a : Vec L} {P α : ℝ}
    (ha : a ≠ 0) (hP : 0 < P) (hα : 1 < α) (hinner : ⟪h, a⟫_ℝ ≠ 0) :
    rawRateSym h a P < rawRateSym h a (α * P) := by
  have hP_nn : 0 ≤ P := le_of_lt hP
  rw [← rawRate_smul_onesVec_eq_rawRateSym h a hP_nn,
    ← rawRate_smul_onesVec_eq_rawRateSym h a (mul_nonneg (by linarith) hP_nn), mul_smul]
  refine rawRate_smul_gt_of_one_lt ha hα ?_
  rw [effChan_smul_onesVec, real_inner_smul_left]
  exact mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hP)) hinner

/-- If $\|\mathbf{a}\|^2 \ge 1$, $P \ge 0$, and $R_m(P) > 0$, then $P > 0$ and
$\mathbf{h}^T \mathbf{a} \ne 0$. -/
theorem pos_and_inner_ne_zero_of_rawRateSym_pos {h a : Vec L} {P : ℝ}
    (ha : 1 ≤ ‖a‖ ^ 2) (hP : 0 ≤ P) (hrate : 0 < rawRateSym h a P) :
    0 < P ∧ ⟪h, a⟫_ℝ ≠ 0 := by
  have hP_pos : 0 < P :=
    lt_of_le_of_ne hP (fun h0 ↦ by subst h0; linarith [rawRateSym_zero_nonpos h ha])
  have hinner := inner_effChan_ne_zero_of_rawRate_pos ha
    ((rawRate_smul_onesVec_eq_rawRateSym h a hP).symm ▸ hrate)
  rw [effChan_smul_onesVec, real_inner_smul_left] at hinner
  exact ⟨hP_pos, right_ne_zero_of_mul hinner⟩

/-- For $\|\mathbf{a}\|^2 \ge 1$, $P \ge 0$, $\alpha > 1$, $R_m(P) > 0$,
$R_m(P) < R_m(\alpha P)$. -/
theorem rawRateSym_mul_gt_of_rawRateSym_pos {h a : Vec L} {P α : ℝ}
    (ha : 1 ≤ ‖a‖ ^ 2) (hP : 0 ≤ P) (hα : 1 < α) (hrate : 0 < rawRateSym h a P) :
    rawRateSym h a P < rawRateSym h a (α * P) := by
  obtain ⟨hP_pos, hinner⟩ := pos_and_inner_ne_zero_of_rawRateSym_pos ha hP hrate
  exact rawRateSym_mul_gt_of_one_lt (fun h0 ↦ by simp [h0] at ha; linarith) hP_pos hα hinner

end RayScalingMonotonicity

section Lemma1OptimalActiveSet

variable {L M : ℕ}

private theorem sum_sub_eq_of_ne {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) {A B : ι → ℝ}
    (hAB : ∀ m, m ≠ i → m ≠ j → A m = B m) :
    (∑ m : ι, A m) - (∑ m : ι, B m) = (A i - B i) + (A j - B j) := by
  classical
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι)),
    Finset.sum_pair hij]
  intro m _ hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  rw [hAB m hm.1 hm.2, sub_self]

/-- Symmetric Lemma 1 (`\label{lem_optimal_active_set}`, `T_W_Com_v2.tex:235-250`): if $P^*$ is an
optimal solution of $DP1^{(s)}$ with positive optimal average rate, then every active channel state
$m \in \mathcal{A}_{P^*}$ has strictly positive unclipped rate $R_m(P_m^*) > 0$. -/
theorem rawRateSym_pos_of_mem_activeSetSym_of_isOptimalDP1Sym
    {model : DiscreteFadingModel L M} {Pstar : SymmetricPolicy M}
    (hOpt : IsOptimalDP1Sym model Pstar) (hObj : 0 < dp1SymObj model Pstar)
    {i : Fin M} (hi : i ∈ activeSetSym Pstar) : 0 < rawRateSym (model.h i) model.a (Pstar i) := by
  classical
  by_contra hnot
  have hri : rawRateSym (model.h i) model.a (Pstar i) ≤ 0 := not_lt.mp hnot
  have hPi : 0 < Pstar i := (mem_activeSetSym_iff Pstar i).mp hi
  have hex : ∃ j : Fin M, 0 < rawRateSym (model.h j) model.a (Pstar j) := by
    by_contra hno; push Not at hno
    have h0 : dp1SymObj model Pstar = 0 := by
      rw [dp1SymObj_def]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [compRateSym_def, posPart_eq_zero_iff.mpr (hno m), mul_zero]
    linarith
  obtain ⟨j, hrj⟩ := hex
  have hij : i ≠ j := by rintro rfl; linarith
  have hPj : 0 < Pstar j :=
    (pos_and_inner_ne_zero_of_rawRateSym_pos model.one_le_norm_a_sq (hOpt.1.nonneg j) hrj).1
  let α : ℝ := 1 + (model.f i * Pstar i) / (model.f j * Pstar j)
  have hα_gt : 1 < α :=
    lt_add_of_pos_right 1 (div_pos (mul_pos (model.f_pos i) hPi) (mul_pos (model.f_pos j) hPj))
  let P' : SymmetricPolicy M :=
    fun m ↦ if m = i then 0 else if m = j then α * Pstar j else Pstar m
  have hPi' : P' i = 0 := by simp [P']
  have hPj' : P' j = α * Pstar j := by simp [P', hij.symm]
  have hP'_other : ∀ m, m ≠ i → m ≠ j → P' m = Pstar m := fun m h1 h2 ↦ by simp [P', h1, h2]
  have hbal : model.f j * (α * Pstar j) - model.f j * Pstar j = model.f i * Pstar i := by
    have hfj0 : model.f j ≠ 0 := ne_of_gt (model.f_pos j)
    have hPj0 : Pstar j ≠ 0 := ne_of_gt hPj
    dsimp [α]; field_simp [hfj0, hPj0]; ring
  have hFeas' : IsFeasibleDP1Sym model P' :=
    ⟨fun m ↦ by dsimp [P']; split_ifs; exacts [le_rfl, mul_nonneg (by linarith) (hOpt.1.nonneg j),
        hOpt.1.nonneg m],
      by have hdiff := sum_sub_eq_of_ne hij (A := fun m ↦ model.f m * P' m)
           (B := fun m ↦ model.f m * Pstar m) (fun m h1 h2 ↦ by rw [hP'_other m h1 h2])
         rw [hPi', hPj', mul_zero, hbal] at hdiff; linarith [hOpt.1.avg_power_le]⟩
  have hObj_diff := sum_sub_eq_of_ne hij
    (A := fun m ↦ model.f m * compRateSym (model.h m) model.a (P' m))
    (B := fun m ↦ model.f m * compRateSym (model.h m) model.a (Pstar m))
    (fun m h1 h2 ↦ by rw [hP'_other m h1 h2])
  have hrj_lt :=
    rawRateSym_mul_gt_of_rawRateSym_pos model.one_le_norm_a_sq (hOpt.1.nonneg j) hα_gt hrj
  have hci : compRateSym (model.h i) model.a (Pstar i) = 0 := by
    rw [compRateSym_def, posPart_eq_zero_iff]; exact hri
  have hci' : 0 ≤ model.f i * compRateSym (model.h i) model.a (P' i) :=
    mul_nonneg (model.f_nonneg i) (compRateSym_nonneg _ _ _)
  have hcj : compRateSym (model.h j) model.a (Pstar j) = rawRateSym (model.h j) model.a (Pstar j) :=
    by rw [compRateSym_def, posPart_eq_self_iff]; exact le_of_lt hrj
  have hcj' : compRateSym (model.h j) model.a (P' j) =
      rawRateSym (model.h j) model.a (α * Pstar j) := by
    rw [hPj', compRateSym_def, posPart_eq_self_iff]; linarith
  rw [hci, mul_zero, sub_zero, hcj, hcj'] at hObj_diff
  have hfj_pos := model.f_pos j; have hle := hOpt.2 P' hFeas'
  rw [dp1SymObj_def, dp1SymObj_def] at hle; nlinarith

/-- Asymmetric Lemma 1 under support compatibility (`\label{lem_optimal_active_set}`,
`T_W_Com_v2.tex:235-250`): if $\mathbf{P}^*$ is an optimal solution of $DP1$, $i \in
\mathcal{A}_{\mathbf{P}^*}$, and there exists a state $j$ with $R_j(\mathbf{p}_j^*) > 0$ whose
active users are supported on state $i$ (so that $(\alpha - 1)\mathbf{p}_j^* \le (f_i / f_j)
\mathbf{p}_i^*$ holds for some $\alpha > 1$), then $R_i(\mathbf{p}_i^*) > 0$. -/
theorem rawRate_pos_of_mem_activeSet_of_isOptimalDP1
    {model : DiscreteFadingModel L M} {Pstar : DiscretePolicy L M}
    (hOpt : IsOptimalDP1 model Pstar) {i : Fin M} (hi : i ∈ activeSet Pstar)
    {j : Fin M} (hrj : 0 < rawRate (model.h j) model.a (Pstar j))
    (hsupp : ∀ l : Fin L, 0 < (Pstar j).ofLp l → 0 < (Pstar i).ofLp l) :
    0 < rawRate (model.h i) model.a (Pstar i) := by
  classical
  by_contra hnot
  have hri : rawRate (model.h i) model.a (Pstar i) ≤ 0 := not_lt.mp hnot
  have hij : i ≠ j := by rintro rfl; linarith
  have hL_ne : (Finset.univ : Finset (Fin L)).Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    apply (mem_activeSet_iff_ne_zero Pstar i).mp hi
    ext l; have hl := Finset.mem_univ l; rw [he] at hl; exact False.elim (Finset.notMem_empty l hl)
  let ratio : Fin L → ℝ := fun l ↦ if 0 < (Pstar j).ofLp l then
    (model.f i * (Pstar i).ofLp l) / (model.f j * (Pstar j).ofLp l) else 1
  let S := Finset.univ.image ratio; let δ : ℝ := S.min' (hL_ne.image ratio)
  have hδ_pos : 0 < δ := by
    rcases Finset.mem_image.mp (Finset.min'_mem S (hL_ne.image ratio)) with ⟨l, _, h_eq⟩
    change 0 < S.min' (hL_ne.image ratio); rw [← h_eq]; dsimp [ratio]; split_ifs with hpos
    · exact div_pos (mul_pos (model.f_pos i) (hsupp l hpos)) (mul_pos (model.f_pos j) hpos)
    · exact zero_lt_one
  have hδ_bound : ∀ l : Fin L,
      model.f j * (δ * (Pstar j).ofLp l) ≤ model.f i * (Pstar i).ofLp l := fun l ↦ by
    have hle := Finset.min'_le S (ratio l) (Finset.mem_image_of_mem ratio (Finset.mem_univ l))
    dsimp [ratio] at hle; split_ifs at hle with hpos
    · linarith [(le_div_iff₀ (mul_pos (model.f_pos j) hpos)).mp hle]
    · rw [le_antisymm (not_lt.mp hpos) (hOpt.1.nonneg j l), mul_zero, mul_zero]
      exact mul_nonneg (model.f_nonneg i) (hOpt.1.nonneg i l)
  let α : ℝ := 1 + δ; have hα_gt : 1 < α := by dsimp [α]; linarith
  let P' : DiscretePolicy L M :=
    fun m ↦ if m = i then 0 else if m = j then α • Pstar j else Pstar m
  have hPi' : P' i = 0 := by simp [P']
  have hPj' : P' j = α • Pstar j := by simp [P', hij.symm]
  have hP'_other : ∀ m, m ≠ i → m ≠ j → P' m = Pstar m := fun m h1 h2 ↦ by simp [P', h1, h2]
  have hFeas' : IsFeasibleDP1 model P' := by
    refine ⟨fun m l ↦ ?_, fun l ↦ ?_⟩
    · dsimp [P']; split_ifs
      · exact le_rfl
      · change 0 ≤ α * (Pstar j).ofLp l; exact mul_nonneg (by linarith) (hOpt.1.nonneg j l)
      · exact hOpt.1.nonneg m l
    · have hdiff := sum_sub_eq_of_ne hij (A := fun m ↦ model.f m * (P' m).ofLp l)
        (B := fun m ↦ model.f m * (Pstar m).ofLp l) (fun m h1 h2 ↦ by rw [hP'_other m h1 h2])
      rw [hPi', hPj'] at hdiff
      change (∑ m, model.f m * (P' m).ofLp l) - (∑ m, model.f m * (Pstar m).ofLp l) =
        (model.f i * 0 - model.f i * (Pstar i).ofLp l) +
          (model.f j * ((1 + δ) * (Pstar j).ofLp l) - model.f j * (Pstar j).ofLp l) at hdiff
      linarith [hδ_bound l, hOpt.1.avg_power_le l]
  have hObj_diff := sum_sub_eq_of_ne hij
    (A := fun m ↦ model.f m * compRate (model.h m) model.a (P' m))
    (B := fun m ↦ model.f m * compRate (model.h m) model.a (Pstar m))
    (fun m h1 h2 ↦ by rw [hP'_other m h1 h2])
  have hrj_lt := rawRate_smul_gt_of_rawRate_pos model.one_le_norm_a_sq hα_gt hrj
  have hci : compRate (model.h i) model.a (Pstar i) = 0 := by
    rw [compRate_eq_posPart_rawRate, posPart_eq_zero_iff]; exact hri
  have hci' : 0 ≤ model.f i * compRate (model.h i) model.a (P' i) :=
    mul_nonneg (model.f_nonneg i) (compRate_nonneg _ _ _)
  have hcj : compRate (model.h j) model.a (Pstar j) = rawRate (model.h j) model.a (Pstar j) := by
    rw [compRate_eq_posPart_rawRate, posPart_eq_self_iff]; exact le_of_lt hrj
  have hcj' : compRate (model.h j) model.a (P' j) = rawRate (model.h j) model.a (α • Pstar j) := by
    rw [hPj', compRate_eq_posPart_rawRate, posPart_eq_self_iff]; linarith
  rw [hci, mul_zero, sub_zero, hcj, hcj'] at hObj_diff
  have hfj_pos := model.f_pos j; have hle := hOpt.2 P' hFeas'
  rw [dp1Obj_def, dp1Obj_def] at hle; nlinarith

/-- Pareto-trimmed policy (`T_W_Com_v2.tex:233-239`): retains $\mathbf{p}_m$ when
$R_m(\mathbf{p}_m) > 0$ and sets power to zero when $R_m(\mathbf{p}_m) \le 0$. -/
noncomputable def trimPolicy (model : DiscreteFadingModel L M)
    (P : DiscretePolicy L M) : DiscretePolicy L M :=
  have := Classical.decPred (fun m : Fin M ↦ 0 < rawRate (model.h m) model.a (P m))
  fun m ↦ if 0 < rawRate (model.h m) model.a (P m) then P m else 0

theorem trimPolicy_of_pos (model : DiscreteFadingModel L M) (P : DiscretePolicy L M)
    {m : Fin M} (h : 0 < rawRate (model.h m) model.a (P m)) :
    trimPolicy model P m = P m := by unfold trimPolicy; split_ifs; rfl

theorem trimPolicy_of_not_pos (model : DiscreteFadingModel L M) (P : DiscretePolicy L M)
    {m : Fin M} (h : ¬ 0 < rawRate (model.h m) model.a (P m)) :
    trimPolicy model P m = 0 := by unfold trimPolicy; split_ifs; rfl

/-- Pareto trimming preserves feasibility for problem $DP1$. -/
theorem isFeasibleDP1_trimPolicy {model : DiscreteFadingModel L M} {P : DiscretePolicy L M}
    (hP : IsFeasibleDP1 model P) : IsFeasibleDP1 model (trimPolicy model P) := by
  refine ⟨fun m l ↦ ?_, fun l ↦ le_trans (Finset.sum_le_sum fun m _ ↦ ?_) (hP.avg_power_le l)⟩
  · by_cases h : 0 < rawRate (model.h m) model.a (P m)
    · rw [trimPolicy_of_pos model P h]; exact hP.nonneg m l
    · rw [trimPolicy_of_not_pos model P h]; exact le_rfl
  · by_cases h : 0 < rawRate (model.h m) model.a (P m)
    · rw [trimPolicy_of_pos model P h]
    · rw [trimPolicy_of_not_pos model P h]; simp only [PiLp.zero_apply, mul_zero]
      exact mul_nonneg (model.f_nonneg m) (hP.nonneg m l)

/-- Pareto trimming preserves the $DP1$ objective value (`T_W_Com_v2.tex:233-237`). -/
@[simp]
theorem dp1Obj_trimPolicy (model : DiscreteFadingModel L M) (P : DiscretePolicy L M) :
    dp1Obj model (trimPolicy model P) = dp1Obj model P := by
  rw [dp1Obj_def, dp1Obj_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : 0 < rawRate (model.h m) model.a (P m)
  · rw [trimPolicy_of_pos model P h]
  · rw [trimPolicy_of_not_pos model P h, compRate_zero_eq_zero (model.h m) model.one_le_norm_a_sq,
      compRate_eq_posPart_rawRate, posPart_eq_zero_iff.mpr (not_lt.mp h)]

/-- Pareto trimming preserves global optimality for problem $DP1$. -/
theorem isOptimalDP1_trimPolicy {model : DiscreteFadingModel L M} {Pstar : DiscretePolicy L M}
    (hOpt : IsOptimalDP1 model Pstar) : IsOptimalDP1 model (trimPolicy model Pstar) :=
  ⟨isFeasibleDP1_trimPolicy hOpt.1, fun P hP ↦ by rw [dp1Obj_trimPolicy]; exact hOpt.2 P hP⟩

/-- Every active state of `trimPolicy model P` has $R_m(\tilde{\mathbf{p}}_m) > 0$
(`\label{lem_optimal_active_set}`, `T_W_Com_v2.tex:235-237`). -/
theorem rawRate_pos_of_mem_activeSet_trimPolicy (model : DiscreteFadingModel L M)
    (P : DiscretePolicy L M) {m : Fin M} (hm : m ∈ activeSet (trimPolicy model P)) :
    0 < rawRate (model.h m) model.a (trimPolicy model P m) := by
  by_cases h : 0 < rawRate (model.h m) model.a (P m)
  · rwa [trimPolicy_of_pos model P h]
  · exact False.elim ((mem_activeSet_iff_ne_zero _ _).mp hm (trimPolicy_of_not_pos model P h))

private theorem effChan_apply (h p : Vec L) (l : Fin L) :
    (effChan h p).ofLp l = √(p.ofLp l) * h.ofLp l := rfl

private noncomputable def rateRatioVec2 (u0 u1 : ℝ) : ℝ :=
  (1 + u0 ^ 2 + u1 ^ 2) / (2 + (u0 - u1) ^ 2)

private theorem rateRatioVec2_pos (u0 u1 : ℝ) : 0 < rateRatioVec2 u0 u1 := by
  unfold rateRatioVec2; positivity

private theorem rateRatioVec2_symm (u0 u1 : ℝ) : rateRatioVec2 u0 u1 = rateRatioVec2 u1 u0 := by
  unfold rateRatioVec2; congr 1 <;> ring

private theorem rateRatioVec2_le_one_add_sq (u0 u1 : ℝ) : rateRatioVec2 u0 u1 ≤ 1 + u1 ^ 2 := by
  unfold rateRatioVec2; rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (u1 * u0 - (1 + u1 ^ 2))]

private noncomputable def r2 (h p : Vec 2) : ℝ :=
  rateRatioVec2 ((effChan h p).ofLp 0) ((effChan h p).ofLp 1)

private theorem r2_pos (h p : Vec 2) : 0 < r2 h p := rateRatioVec2_pos _ _

private theorem r2_zero (h : Vec 2) : r2 h 0 = 1 / 2 := by
  rw [r2, effChan_zero_right, PiLp.zero_apply, rateRatioVec2]; norm_num

private theorem rateRatio_vec2_onesVec (u : Vec 2) :
    (1 + ‖u‖ ^ 2) / (‖onesVec 2‖ ^ 2 + misalignment u (onesVec 2)) =
      rateRatioVec2 (u.ofLp 0) (u.ofLp 1) := by
  have hu : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by rw [norm_sq_eq_sum, Fin.sum_univ_two]
  have ha : ‖onesVec 2‖ ^ 2 = 2 := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two, onesVec_apply, onesVec_apply]; norm_num
  have hinner : ⟪u, onesVec 2⟫_ℝ = u.ofLp 0 + u.ofLp 1 := by
    rw [inner_eq_sum, Fin.sum_univ_two, onesVec_apply, onesVec_apply, mul_one, mul_one]
  rw [misalignment_def, hu, ha, hinner, rateRatioVec2]; congr 1 <;> ring

private theorem rawRate_vec2_le_zero_iff (h p : Vec 2) :
    rawRate h (onesVec 2) p ≤ 0 ↔ r2 h p ≤ 1 := by
  rw [rawRate_eq_half_logb_div, rateRatio_vec2_onesVec, ← r2]
  exact ⟨fun _ ↦ by
    by_contra hgt; linarith [Real.logb_pos (by norm_num : (1 : ℝ) < 2) (not_le.mp hgt)],
    fun hle ↦ by
      linarith [Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (le_of_lt (r2_pos h p)) hle]⟩

private theorem compRate_vec2_onesVec (h p : Vec 2) :
    compRate h (onesVec 2) p = (1 / 2 : ℝ) * Real.logb 2 (max 1 (r2 h p)) := by
  rw [compRate_eq_posPart_rawRate, rawRate_eq_half_logb_div, rateRatio_vec2_onesVec, ← r2,
    ← half_log2Pos_eq_posPart_half_logb, log2Pos_def]
  congr 1; rcases le_total 1 (r2 h p) with hle | hle
  · rw [max_eq_right hle, posPart_eq_self_iff]; exact Real.logb_nonneg (by norm_num) hle
  · rw [max_eq_left hle, posPart_eq_zero_iff.mpr
      (Real.logb_nonpos (by norm_num) (le_of_lt (r2_pos h p)) hle), Real.logb_one]

private theorem dp1Obj_eq_eighth_logb_prod_max_rateRatio
    {model : DiscreteFadingModel 2 4} (ha : model.a = onesVec 2)
    (hf : ∀ m : Fin 4, model.f m = 1 / 4) (P : DiscretePolicy 2 4) :
    dp1Obj model P = (1 / 8 : ℝ) * Real.logb 2 (∏ m : Fin 4, max 1 (r2 (model.h m) (P m))) := by
  have hprod := Real.logb_prod (b := 2) Finset.univ (fun m : Fin 4 ↦ max 1 (r2 (model.h m) (P m)))
    (fun m _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  rw [dp1Obj_def, hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [ha, hf m, compRate_vec2_onesVec]; ring

/-- User 1 gains $\{4, 1/8\}$ for the Lemma 1 product model (`T_W_Com_v2.tex:202`). -/
noncomputable def lemma1User1Val : Fin 2 → ℝ := ![(4 : ℝ), 1 / 8]

/-- User 1 PMF $\{1/2, 1/2\}$ for the Lemma 1 product model (`T_W_Com_v2.tex:202`). -/
noncomputable def lemma1User1Prob : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]

/-- User 2 gains $\{1, 1/8\}$ for the Lemma 1 product model (`T_W_Com_v2.tex:202`). -/
noncomputable def lemma1User2Val : Fin 2 → ℝ := ![(1 : ℝ), 1 / 8]

/-- User 2 PMF $\{1/2, 1/2\}$ for the Lemma 1 product model (`T_W_Com_v2.tex:202`). -/
noncomputable def lemma1User2Prob : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]

/-- Per-user gain table for the $2 \times 2$ Lemma 1 product model. -/
noncomputable def lemma1Val : ∀ _ : Fin 2, Fin 2 → ℝ := ![lemma1User1Val, lemma1User2Val]

/-- Per-user PMF table for the $2 \times 2$ Lemma 1 product model. -/
noncomputable def lemma1Prob : ∀ _ : Fin 2, Fin 2 → ℝ := ![lemma1User1Prob, lemma1User2Prob]

/-- Equivalence between `Fin 2 × Fin 2` and dependent pairs `∀ _ : Fin 2, Fin 2`. -/
def fin2ProdEquiv : (Fin 2 × Fin 2) ≃ (∀ _ : Fin 2, Fin 2) where
  toFun p := fun | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  invFun q := (q 0, q 1)
  left_inv _ := by ext <;> rfl
  right_inv q := by ext i; fin_cases i <;> rfl

private theorem lemma1_prodProb_eq (p : Fin 2 × Fin 2) :
    productStateProb lemma1Prob (fin2ProdEquiv p) = 1 / 4 := by
  rcases p with ⟨a, b⟩
  rw [productStateProb_def, Fin.prod_univ_two]
  fin_cases a <;> fin_cases b <;>
    norm_num [fin2ProdEquiv, lemma1Prob, lemma1User1Prob, lemma1User2Prob]

/-- Concrete $2 \times 2$ independent product discrete fading model (`T_W_Com_v2.tex:202`) for the
asymmetric Lemma 1 support-mismatch analysis, with user gains $\{4, 1/8\}$ and $\{1, 1/8\}$,
uniform independent PMFs $\{1/2, 1/2\}$, $\mathbf{a} = (1, 1)^T$, and $\bar{P} = 1$. -/
noncomputable def lemma1CounterexampleModel : DiscreteFadingModel 2 4 where
  h m := productStateVec lemma1Val (fin2ProdEquiv ((finProdFinEquiv (m := 2) (n := 2)).symm m))
  f m := productStateProb lemma1Prob (fin2ProdEquiv ((finProdFinEquiv (m := 2) (n := 2)).symm m))
  a := onesVec 2
  Pbar := 1
  f_pos _ := by rw [lemma1_prodProb_eq]; norm_num
  sum_f := by
    have h_eq : (∑ m : Fin 4, productStateProb lemma1Prob
        (fin2ProdEquiv ((finProdFinEquiv (m := 2) (n := 2)).symm m))) =
        ∑ j : (∀ _ : Fin 2, Fin 2), productStateProb lemma1Prob j := by
      rw [Equiv.sum_comp (finProdFinEquiv (m := 2) (n := 2)).symm
        (fun p ↦ productStateProb lemma1Prob (fin2ProdEquiv p))]
      exact Equiv.sum_comp fin2ProdEquiv (productStateProb lemma1Prob)
    rw [h_eq]; refine sum_productStateProb_eq_one lemma1Prob fun i ↦ ?_
    fin_cases i <;> (rw [Fin.sum_univ_two]; norm_num [lemma1Prob, lemma1User1Prob, lemma1User2Prob])
  one_le_norm_a_sq := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two, onesVec_apply, onesVec_apply]; norm_num
  Pbar_nonneg := by norm_num

/-- Optimal power allocation policy for `lemma1CounterexampleModel` with disjoint-support slack
power on state $3$: $\mathbf{p}_0^* = (25/64, 4)^T$, $\mathbf{p}_1^* = \mathbf{p}_2^* = \mathbf{0}$,
and $\mathbf{p}_3^* = (1, 0)^T$. -/
noncomputable def lemma1CounterexamplePolicy : DiscretePolicy 2 4
  | ⟨0, _⟩ => WithLp.toLp 2 ![25 / 64, 4]
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => WithLp.toLp 2 ![1, 0]

private theorem lemma1Model_f_eq (m : Fin 4) : lemma1CounterexampleModel.f m = 1 / 4 :=
  lemma1_prodProb_eq _

private theorem lemma1Model_h (m : Fin 4) (l : Fin 2) :
    (lemma1CounterexampleModel.h m).ofLp l =
      (![(WithLp.toLp 2 ![4, 1] : Vec 2), WithLp.toLp 2 ![4, 1 / 8],
        WithLp.toLp 2 ![1 / 8, 1], WithLp.toLp 2 ![1 / 8, 1 / 8]] m).ofLp l := by
  have hs0 : (finProdFinEquiv (m := 2) (n := 2)).symm 0 = (0, 0) := (Equiv.symm_apply_eq _).mpr rfl
  have hs1 : (finProdFinEquiv (m := 2) (n := 2)).symm 1 = (0, 1) := (Equiv.symm_apply_eq _).mpr rfl
  have hs2 : (finProdFinEquiv (m := 2) (n := 2)).symm 2 = (1, 0) := (Equiv.symm_apply_eq _).mpr rfl
  have hs3 : (finProdFinEquiv (m := 2) (n := 2)).symm 3 = (1, 1) := (Equiv.symm_apply_eq _).mpr rfl
  fin_cases m <;> fin_cases l <;>
    (dsimp [lemma1CounterexampleModel]; simp only [hs0, hs1, hs2, hs3]; rfl)

theorem isFeasibleDP1_lemma1CounterexamplePolicy :
    IsFeasibleDP1 lemma1CounterexampleModel lemma1CounterexamplePolicy where
  nonneg m l := by fin_cases m <;> fin_cases l <;> norm_num [lemma1CounterexamplePolicy]
  avg_power_le l := by
    change _ ≤ (1 : ℝ)
    fin_cases l <;>
    · rw [Fin.sum_univ_four]; simp only [lemma1Model_f_eq]; norm_num [lemma1CounterexamplePolicy]

private theorem lemma1_state01_bound (m : Fin 4) (hm : m = 0 ∨ m = 1) {p : Vec 2}
    (hp : IsNonnegVec p) :
    max 1 (r2 (lemma1CounterexampleModel.h m) p) ≤
      if m = 0 then 1 + p.ofLp 1 else (64 + p.ofLp 1) / 64 := by
  have hle : r2 (lemma1CounterexampleModel.h m) p ≤
      1 + ((effChan (lemma1CounterexampleModel.h m) p).ofLp 1) ^ 2 :=
    rateRatioVec2_le_one_add_sq _ _
  rcases hm with rfl | rfl
  · have hu1 : ((effChan (lemma1CounterexampleModel.h 0) p).ofLp 1) ^ 2 = p.ofLp 1 := by
      rw [effChan_apply, lemma1Model_h 0 1]; change (√(p.ofLp 1) * 1) ^ 2 = _
      rw [mul_one, Real.sq_sqrt (hp 1)]
    rw [hu1] at hle; simp only [↓reduceIte]; exact max_le (by linarith [hp 1]) hle
  · have hu1 : ((effChan (lemma1CounterexampleModel.h 1) p).ofLp 1) ^ 2 = p.ofLp 1 / 64 := by
      rw [effChan_apply, lemma1Model_h 1 1]; change (√(p.ofLp 1) * (1 / 8)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (hp 1)]; ring
    rw [hu1] at hle; simp only [Fin.reduceEq, ↓reduceIte]
    exact max_le (by linarith [hp 1]) (by linarith)

private theorem lemma1_state2_le_one {p : Vec 2} (hp0 : p.ofLp 0 ≤ 4) (hp1 : p.ofLp 1 ≤ 4) :
    r2 (lemma1CounterexampleModel.h 2) p ≤ 1 := by
  rw [r2, effChan_apply, effChan_apply, lemma1Model_h 2 0, lemma1Model_h 2 1]
  change rateRatioVec2 (√(p.ofLp 0) * (1 / 8)) (√(p.ofLp 1) * 1) ≤ 1
  rw [mul_one, rateRatioVec2, div_le_one (by positivity)]
  have hs0 : √(p.ofLp 0) ≤ 2 := (Real.sqrt_le_sqrt hp0).trans_eq
    (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hs1 : √(p.ofLp 1) ≤ 2 := (Real.sqrt_le_sqrt hp1).trans_eq
    (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have := mul_le_mul hs0 hs1 (Real.sqrt_nonneg _) (by norm_num)
  nlinarith [sq_nonneg (√(p.ofLp 0) * (1 / 8) - √(p.ofLp 1))]

private theorem lemma1_state3_lt_one {p : Vec 2} (hp : IsNonnegVec p)
    (hp0 : p.ofLp 0 ≤ 4) (hp1 : p.ofLp 1 ≤ 4) :
    r2 (lemma1CounterexampleModel.h 3) p < 1 := by
  rw [r2, effChan_apply, effChan_apply, lemma1Model_h 3 0, lemma1Model_h 3 1]
  change rateRatioVec2 (√(p.ofLp 0) * (1 / 8)) (√(p.ofLp 1) * (1 / 8)) < 1
  rw [rateRatioVec2, div_lt_one (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (hp 0), Real.sq_sqrt (hp 1)]
  nlinarith [sq_nonneg (√(p.ofLp 0) * (1 / 8) - √(p.ofLp 1) * (1 / 8))]

private theorem dp1Obj_lemma1CounterexamplePolicy :
    dp1Obj lemma1CounterexampleModel lemma1CounterexamplePolicy = (1 / 8 : ℝ) * Real.logb 2 5 := by
  rw [dp1Obj_eq_eighth_logb_prod_max_rateRatio rfl lemma1Model_f_eq, Fin.prod_univ_four]
  have h0_eq : r2 (lemma1CounterexampleModel.h 0) (lemma1CounterexamplePolicy 0) = 5 := by
    rw [r2, effChan_apply, effChan_apply, lemma1Model_h 0 0, lemma1Model_h 0 1]
    change rateRatioVec2 (√(25 / 64 : ℝ) * 4) (√(4 : ℝ) * 1) = 5
    rw [show (25 / 64 : ℝ) = (5 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), rateRatioVec2]; norm_num
  have h1_le : r2 (lemma1CounterexampleModel.h 1) (lemma1CounterexamplePolicy 1) ≤ 1 := by
    rw [show lemma1CounterexamplePolicy 1 = 0 from rfl, r2_zero]; norm_num
  have h2_le := lemma1_state2_le_one (p := lemma1CounterexamplePolicy 2)
    (by norm_num [lemma1CounterexamplePolicy]) (by norm_num [lemma1CounterexamplePolicy])
  have h3_le := le_of_lt (lemma1_state3_lt_one (isFeasibleDP1_lemma1CounterexamplePolicy.nonneg 3)
    (by norm_num [lemma1CounterexamplePolicy]) (by norm_num [lemma1CounterexamplePolicy]))
  rw [h0_eq, max_eq_right (by norm_num), max_eq_left h1_le, max_eq_left h2_le, max_eq_left h3_le]
  norm_num

/-- `lemma1CounterexamplePolicy` is globally optimal for `lemma1CounterexampleModel` in problem
$DP1$. -/
theorem isOptimalDP1_lemma1CounterexamplePolicy :
    IsOptimalDP1 lemma1CounterexampleModel lemma1CounterexamplePolicy := by
  refine ⟨isFeasibleDP1_lemma1CounterexamplePolicy, fun P hP ↦ ?_⟩
  rw [dp1Obj_lemma1CounterexamplePolicy,
    dp1Obj_eq_eighth_logb_prod_max_rateRatio rfl lemma1Model_f_eq]
  have hsum : ∀ l : Fin 2, (P 0).ofLp l + (P 1).ofLp l + (P 2).ofLp l + (P 3).ofLp l ≤ 4 := fun l ↦
    by have havg := hP.avg_power_le l; rw [Fin.sum_univ_four] at havg
       simp only [lemma1Model_f_eq] at havg; change _ ≤ (1 : ℝ) at havg; linarith
  have hb0 := lemma1_state01_bound 0 (Or.inl rfl) (hP.nonneg 0)
  simp only [↓reduceIte] at hb0
  have hb1 := lemma1_state01_bound 1 (Or.inr rfl) (hP.nonneg 1)
  simp only [Fin.reduceEq, ↓reduceIte] at hb1
  have hb2 : max 1 (r2 (lemma1CounterexampleModel.h 2) (P 2)) = 1 :=
    max_eq_left (lemma1_state2_le_one
      (by linarith [hsum 0, hP.nonneg 0 0, hP.nonneg 1 0, hP.nonneg 3 0])
      (by linarith [hsum 1, hP.nonneg 0 1, hP.nonneg 1 1, hP.nonneg 3 1]))
  have hb3 : max 1 (r2 (lemma1CounterexampleModel.h 3) (P 3)) = 1 :=
    max_eq_left (le_of_lt (lemma1_state3_lt_one (hP.nonneg 3)
      (by linarith [hsum 0, hP.nonneg 0 0, hP.nonneg 1 0, hP.nonneg 2 0])
      (by linarith [hsum 1, hP.nonneg 0 1, hP.nonneg 1 1, hP.nonneg 2 1])))
  have hquad : (1 + (P 0).ofLp 1) * ((64 + (P 1).ofLp 1) / 64) ≤ 5 := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [hsum 1, hP.nonneg 2 1, hP.nonneg 3 1] : 1 + (P 0).ofLp 1 ≤ 5 - (P 1).ofLp 1)
      (by linarith [hP.nonneg 1 1] : 0 ≤ (64 + (P 1).ofLp 1) / 64)
    refine hmul.trans ?_; rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; nlinarith [hP.nonneg 1 1]
  have hprod_le : (∏ m : Fin 4, max 1 (r2 (lemma1CounterexampleModel.h m) (P m))) ≤ 5 := by
    rw [Fin.prod_univ_four, hb2, hb3, mul_one, mul_one]
    exact (mul_le_mul hb0 hb1 (le_trans zero_le_one (le_max_left _ _))
      (by linarith [hP.nonneg 0 1])).trans hquad
  have hprod_pos : 0 < ∏ m : Fin 4, max 1 (r2 (lemma1CounterexampleModel.h m) (P m)) :=
    Finset.prod_pos fun m _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hprod_pos hprod_le]

/-- Counterexample to untrimmed asymmetric Lemma 1 (`T_W_Com_v2.tex:235-250`): in the
$2 \times 2$ independent product discrete model `lemma1CounterexampleModel`,
`lemma1CounterexamplePolicy` is an optimal solution of $DP1$ with strictly positive optimal
objective value, state $3$ belongs to its optimal active set $\mathcal{A}_{\mathbf{P}^*}$, yet
$R_3(\mathbf{p}_3^*) < 0$. -/
theorem lemma1_asymmetric_counterexample :
    IsOptimalDP1 lemma1CounterexampleModel lemma1CounterexamplePolicy ∧
      0 < dp1Obj lemma1CounterexampleModel lemma1CounterexamplePolicy ∧
      (3 : Fin 4) ∈ activeSet lemma1CounterexamplePolicy ∧
      rawRate (lemma1CounterexampleModel.h 3) lemma1CounterexampleModel.a
        (lemma1CounterexamplePolicy 3) < 0 := by
  refine ⟨isOptimalDP1_lemma1CounterexamplePolicy, ?_, ?_, ?_⟩
  · rw [dp1Obj_lemma1CounterexamplePolicy]
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
  · rw [mem_activeSet_iff_ne_zero]; intro hzero
    have h0 : (lemma1CounterexamplePolicy 3).ofLp 0 = 0 := by simp [hzero]
    change (1 : ℝ) = 0 at h0; norm_num at h0
  · rw [rawRate_eq_half_logb_div, show lemma1CounterexampleModel.a = onesVec 2 from rfl,
      rateRatio_vec2_onesVec, ← r2]
    have hlt := lemma1_state3_lt_one (isFeasibleDP1_lemma1CounterexamplePolicy.nonneg 3)
      (by norm_num [lemma1CounterexamplePolicy]) (by norm_num [lemma1CounterexamplePolicy])
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (r2_pos _ _) hlt
    rw [Real.logb_one] at hlog; linarith

end Lemma1OptimalActiveSet

section Lemma2ProblemSimplification

variable {L M : ℕ}

/-- First claim of Lemma 2 (`\label{lem_simple_prob}`, `T_W_Com_v2.tex:254-255`): for any power
allocation policy $\mathbf{P}$, every state outside its active set $\mathcal{A}_{\mathbf{P}}$ has
zero allocated power $\mathbf{p}_m = \mathbf{0}$. -/
theorem eq_zero_of_notMem_activeSet (P : DiscretePolicy L M) {m : Fin M}
    (hm : m ∉ activeSet P) : P m = 0 := (notMem_activeSet_iff P m).mp hm

/-- Symmetric first claim of Lemma 2 (`\label{lem_simple_prob}`, `T_W_Com_v2.tex:254-255, 282`):
for any non-negative symmetric policy $P$, every state outside $\mathcal{A}_P$ has $P_m = 0$. -/
theorem eq_zero_of_notMem_activeSetSym {P : SymmetricPolicy M}
    (hP : ∀ m : Fin M, 0 ≤ P m) {m : Fin M} (hm : m ∉ activeSetSym P) :
    P m = 0 := (notMem_activeSetSym_iff_eq_zero hP m).mp hm

/-- Lemma 2 (`\label{lem_simple_prob}`, `T_W_Com_v2.tex:254-270`): if $\mathbf{P}^*$ is an optimal
solution of $DP1$ whose active states have non-negative unclipped rate (which holds by Lemma 1
whenever active states have positive rate), then $\mathbf{p}_m^* = \mathbf{0}$ for all $m \notin
\mathcal{A}_{\mathbf{P}^*}$, $\mathbf{P}^*$ is an optimal solution of $DP2$ on support set
$\mathcal{S} = \mathcal{A}_{\mathbf{P}^*}$, and the optimal objective values of $DP1$ and $DP2$
coincide. -/
theorem isOptimalDP2_of_isOptimalDP1 {model : DiscreteFadingModel L M}
    {Pstar : DiscretePolicy L M} (hOpt : IsOptimalDP1 model Pstar)
    (hActiveRate : ∀ m ∈ activeSet Pstar, 0 ≤ rawRate (model.h m) model.a (Pstar m)) :
    (∀ m ∉ activeSet Pstar, Pstar m = 0) ∧ IsOptimalDP2 model (activeSet Pstar) Pstar ∧
      dp1Obj model Pstar = dp2Obj model (activeSet Pstar) Pstar := by
  classical
  have hzero : ∀ m ∉ activeSet Pstar, Pstar m = 0 := fun _ hm ↦ eq_zero_of_notMem_activeSet Pstar hm
  have hObj_eq : dp1Obj model Pstar = dp2Obj model (activeSet Pstar) Pstar := by
    rw [dp1Obj_def, dp2Obj_def, ← Finset.sum_subset (Finset.subset_univ (activeSet Pstar))]
    · exact Finset.sum_congr rfl fun m hm ↦ by
        rw [compRate_eq_posPart_rawRate, posPart_eq_self_iff.mpr (hActiveRate m hm)]
    · intro m _ hm
      rw [hzero m hm, compRate_zero_eq_zero (model.h m) model.one_le_norm_a_sq, mul_zero]
  have hFeas2 : IsFeasibleDP2 model (activeSet Pstar) Pstar :=
    ⟨fun m _ ↦ hOpt.1.nonneg m, fun l ↦ le_trans (Finset.sum_le_univ_sum_of_nonneg fun m ↦
      mul_nonneg (model.f_nonneg m) (hOpt.1.nonneg m l)) (hOpt.1.avg_power_le l)⟩
  refine ⟨hzero, ⟨hFeas2, fun P hP ↦ ?_⟩, hObj_eq⟩
  let Pext : DiscretePolicy L M := fun m ↦ if m ∈ activeSet Pstar then P m else 0
  have hPext_pos : ∀ m ∈ activeSet Pstar, Pext m = P m := fun m hm ↦ ite_eq_left_iff.mpr (by tauto)
  have hPext_neg : ∀ m ∉ activeSet Pstar, Pext m = 0 := fun m hm ↦ ite_eq_right_iff.mpr (by tauto)
  have hFeasExt : IsFeasibleDP1 model Pext :=
    ⟨fun m l ↦ by by_cases hm : m ∈ activeSet Pstar <;>
        [exact hPext_pos m hm ▸ hP.nonneg m hm l; exact hPext_neg m hm ▸ le_rfl],
      fun l ↦ by rw [← Finset.sum_subset (Finset.subset_univ (activeSet Pstar))]
                 · exact (Finset.sum_congr rfl fun m hm ↦ by rw [hPext_pos m hm]).trans_le
                     (hP.avg_power_le l)
                 · intro m _ hm; rw [hPext_neg m hm]; simp⟩
  have hdp2_le : dp2Obj model (activeSet Pstar) P ≤ dp1Obj model Pext := by
    rw [dp2Obj_def, dp1Obj_def, ← Finset.sum_subset (Finset.subset_univ (activeSet Pstar))]
    · exact Finset.sum_le_sum fun m hm ↦ by
        rw [hPext_pos m hm, compRate_eq_posPart_rawRate]
        exact mul_le_mul_of_nonneg_left (self_le_posPart _) (model.f_nonneg m)
    · intro m _ hm
      rw [hPext_neg m hm, compRate_zero_eq_zero (model.h m) model.one_le_norm_a_sq, mul_zero]
  linarith [hOpt.2 Pext hFeasExt]

/-- Unconditional Lemma 2 for the Pareto-trimmed optimal policy `trimPolicy model Pstar`: for any
optimal solution $\mathbf{P}^*$ of $DP1$, its trimmed policy $\tilde{\mathbf{P}}^*$ is optimal for
both $DP1$ and $DP2$ on $\mathcal{S} = \mathcal{A}_{\tilde{\mathbf{P}}^*}$, with matching optimal
objective values. -/
theorem isOptimalDP2_trimPolicy_of_isOptimalDP1 {model : DiscreteFadingModel L M}
    {Pstar : DiscretePolicy L M} (hOpt : IsOptimalDP1 model Pstar) :
    IsOptimalDP2 model (activeSet (trimPolicy model Pstar)) (trimPolicy model Pstar) ∧
      dp1Obj model Pstar =
        dp2Obj model (activeSet (trimPolicy model Pstar)) (trimPolicy model Pstar) := by
  obtain ⟨_, hOpt2, hObj⟩ := isOptimalDP2_of_isOptimalDP1 (isOptimalDP1_trimPolicy hOpt)
    (fun _ hm ↦ le_of_lt (rawRate_pos_of_mem_activeSet_trimPolicy model Pstar hm))
  rw [dp1Obj_trimPolicy] at hObj; exact ⟨hOpt2, hObj⟩

/-- Symmetric Lemma 2 (`\label{lem_simple_prob}`, Equation (8) `\label{convex_problem_discrete}`,
`T_W_Com_v2.tex:254-270, 282-291`): if $P^*$ is an optimal solution of $DP1^{(s)}$ with positive
optimal objective value, then $P_m^* = 0$ for all $m \notin \mathcal{A}_{P^*}$, $P^*$ is an optimal
solution of $DP2^{(s)}$ on support set $\mathcal{S} = \mathcal{A}_{P^*}$, and the optimal objective
values of $DP1^{(s)}$ and $DP2^{(s)}$ coincide (proved directly using symmetric Lemma 1 with zero
extra rate hypotheses). -/
theorem isOptimalDP2Sym_of_isOptimalDP1Sym {model : DiscreteFadingModel L M}
    {Pstar : SymmetricPolicy M} (hOpt : IsOptimalDP1Sym model Pstar)
    (hObj : 0 < dp1SymObj model Pstar) :
    (∀ m ∉ activeSetSym Pstar, Pstar m = 0) ∧ IsOptimalDP2Sym model (activeSetSym Pstar) Pstar ∧
      dp1SymObj model Pstar = dp2SymObj model (activeSetSym Pstar) Pstar := by
  classical
  have hzero : ∀ m ∉ activeSetSym Pstar, Pstar m = 0 :=
    fun _ hm ↦ eq_zero_of_notMem_activeSetSym hOpt.1.nonneg hm
  have hAct : ∀ m ∈ activeSetSym Pstar, 0 ≤ rawRateSym (model.h m) model.a (Pstar m) :=
    fun _ hm ↦ le_of_lt (rawRateSym_pos_of_mem_activeSetSym_of_isOptimalDP1Sym hOpt hObj hm)
  have hObj_eq : dp1SymObj model Pstar = dp2SymObj model (activeSetSym Pstar) Pstar := by
    rw [dp1SymObj_def, dp2SymObj_def, ← Finset.sum_subset (Finset.subset_univ (activeSetSym Pstar))]
    · exact Finset.sum_congr rfl fun m hm ↦ by
        rw [compRateSym_def, posPart_eq_self_iff.mpr (hAct m hm)]
    · intro m _ hm
      rw [hzero m hm, compRateSym_zero_eq_zero (model.h m) model.one_le_norm_a_sq, mul_zero]
  have hFeas2 : IsFeasibleDP2Sym model (activeSetSym Pstar) Pstar :=
    ⟨fun m _ ↦ hOpt.1.nonneg m, le_trans (Finset.sum_le_univ_sum_of_nonneg fun m ↦
      mul_nonneg (model.f_nonneg m) (hOpt.1.nonneg m)) hOpt.1.avg_power_le⟩
  refine ⟨hzero, ⟨hFeas2, fun P hP ↦ ?_⟩, hObj_eq⟩
  let Pext : SymmetricPolicy M := fun m ↦ if m ∈ activeSetSym Pstar then P m else 0
  have hPext_pos : ∀ m ∈ activeSetSym Pstar, Pext m = P m :=
    fun m hm ↦ ite_eq_left_iff.mpr (by tauto)
  have hPext_neg : ∀ m ∉ activeSetSym Pstar, Pext m = 0 :=
    fun m hm ↦ ite_eq_right_iff.mpr (by tauto)
  have hFeasExt : IsFeasibleDP1Sym model Pext :=
    ⟨fun m ↦ by by_cases hm : m ∈ activeSetSym Pstar <;>
        [exact hPext_pos m hm ▸ hP.nonneg m hm; exact hPext_neg m hm ▸ le_rfl],
      by rw [← Finset.sum_subset (Finset.subset_univ (activeSetSym Pstar))]
         · exact (Finset.sum_congr rfl fun m hm ↦ by rw [hPext_pos m hm]).trans_le hP.avg_power_le
         · intro m _ hm; rw [hPext_neg m hm, mul_zero]⟩
  have hdp2_le : dp2SymObj model (activeSetSym Pstar) P ≤ dp1SymObj model Pext := by
    rw [dp2SymObj_def, dp1SymObj_def, ← Finset.sum_subset (Finset.subset_univ (activeSetSym Pstar))]
    · exact Finset.sum_le_sum fun m hm ↦ by
        rw [hPext_pos m hm, compRateSym_def]
        exact mul_le_mul_of_nonneg_left (self_le_posPart _) (model.f_nonneg m)
    · intro m _ hm
      rw [hPext_neg m hm, compRateSym_zero_eq_zero (model.h m) model.one_le_norm_a_sq, mul_zero]
  linarith [hOpt.2 Pext hFeasExt]

end Lemma2ProblemSimplification

section AsymmetricBadSetAnalysis

/-- Concrete 2-user, 1-state discrete model for Section III-A3 (`T_W_Com_v2.tex:435-441`) with
positive channel gains $\mathbf{h}_0 = (2, 1)^T$ and integer decoding vector
$\mathbf{a} = (1, 3)^T$, for which state $0$ lies in the bad set $\mathcal{B}$
($\|\mathbf{h}_0\|^2 = 5 \le 25 = \epsilon(\mathbf{h}_0, \mathbf{a})$). -/
noncomputable def badSetAsymmetricModel : DiscreteFadingModel 2 1 where
  h _ := WithLp.toLp 2 ![2, 1]
  f _ := 1
  a := WithLp.toLp 2 ![1, 3]
  Pbar := 36
  f_pos _ := by norm_num
  sum_f := by simp
  one_le_norm_a_sq := by rw [norm_sq_eq_sum, Fin.sum_univ_two]; norm_num
  Pbar_nonneg := by norm_num

/-- Asymmetric power vector $\mathbf{p} = (1, 36)^T$ that aligns the effective channel
$\sqrt{\mathbf{p}} \circ \mathbf{h}_0 = (2, 6)^T = 2 \mathbf{a}$ with $\mathbf{a} = (1, 3)^T$,
eliminating the misalignment term
$\epsilon(\sqrt{\mathbf{p}} \circ \mathbf{h}_0, \mathbf{a}) = 0$. -/
noncomputable def badSetAligningPower : Vec 2 := WithLp.toLp 2 ![1, 36]

/-- Section III-A3 (`T_W_Com_v2.tex:440-441`): unlike the symmetric power policy scenario (where
states in the bad set $\mathcal{B}$ have non-positive rate for every scalar power $P \ge 0$), a
channel state in the bad set $\mathcal{B}$ can achieve strictly positive computation rate under an
asymmetric power allocation policy by aligning $\sqrt{\mathbf{p}_m} \circ \mathbf{h}_m$ with
$\mathbf{a}$. -/
theorem exists_asymmetric_rawRate_pos_on_badSet :
    ∃ (model : DiscreteFadingModel 2 1) (p : Vec 2),
      (0 : Fin 1) ∈ badSet model ∧ IsNonnegVec p ∧ 0 < rawRate (model.h 0) model.a p := by
  refine ⟨badSetAsymmetricModel, badSetAligningPower, ?_, ?_, ?_⟩
  · rw [mem_badSet_iff, misalignment_def, norm_sq_eq_sum, norm_sq_eq_sum, inner_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [badSetAsymmetricModel]
  · intro l; fin_cases l <;> norm_num [badSetAligningPower]
  · rw [rawRate_eq_half_logb_div, misalignment_def, norm_sq_eq_sum, norm_sq_eq_sum, inner_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hu0 : (effChan (badSetAsymmetricModel.h 0) badSetAligningPower).ofLp 0 = 2 := by
      change √(1 : ℝ) * 2 = 2; norm_num
    have hu1 : (effChan (badSetAsymmetricModel.h 0) badSetAligningPower).ofLp 1 = 6 := by
      change √(36 : ℝ) * 1 = 6
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hu0, hu1, show badSetAsymmetricModel.a.ofLp 0 = 1 from rfl,
      show badSetAsymmetricModel.a.ofLp 1 = 3 from rfl,
      show ((1 : ℝ) + (2 ^ 2 + 6 ^ 2)) /
        (1 ^ 2 + 3 ^ 2 + ((2 ^ 2 + 6 ^ 2) * (1 ^ 2 + 3 ^ 2) - (2 * 1 + 6 * 3) ^ 2)) =
        41 / 10 by norm_num]
    linarith [Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 41 / 10)]

end AsymmetricBadSetAnalysis

section ExistenceOfOptimalPolicies

variable {L M : ℕ}

private theorem continuousOn_compRateSym_Ici (h a : Vec L) (ha : a ≠ 0) :
    ContinuousOn (compRateSym h a) (Set.Ici (0 : ℝ)) := by
  have hden : ∀ x ∈ Set.Ici (0 : ℝ), 0 < ‖a‖ ^ 2 + x * misalignment h a := fun x hx ↦
    by linarith [sq_pos_of_pos (norm_pos_iff.mpr ha), mul_nonneg hx (misalignment_nonneg h a)]
  have hdiv : ContinuousOn
      (fun x : ℝ ↦ (1 + x * ‖h‖ ^ 2) / (‖a‖ ^ 2 + x * misalignment h a)) (Set.Ici (0 : ℝ)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.div
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
      fun x hx ↦ ne_of_gt (hden x hx)
  have hlog := hdiv.log fun x hx ↦
    ne_of_gt (div_pos (by linarith [mul_nonneg hx (sq_nonneg ‖h‖)]) (hden x hx))
  have hraw : ContinuousOn (rawRateSym h a) (Set.Ici (0 : ℝ)) := by
    rw [show rawRateSym h a = fun x : ℝ ↦
        (1 / 2 : ℝ) * (Real.log ((1 + x * ‖h‖ ^ 2) / (‖a‖ ^ 2 + x * misalignment h a)) /
          Real.log 2) from funext fun x ↦ by rw [rawRateSym_def, Real.logb]]
    exact continuousOn_const.mul (hlog.div_const _)
  exact (continuous_const.max continuous_id).continuousOn.comp hraw (Set.mapsTo_univ _ _)

/-- Existence of a globally optimal symmetric power allocation policy for $DP1^{(s)}$
(Equation (7), `T_W_Com_v2.tex:275-281`) via Weierstrass
compactness on the closed, bounded, nonempty feasible policy set. -/
theorem exists_isOptimalDP1Sym (model : DiscreteFadingModel L M) :
    ∃ Pstar : SymmetricPolicy M, IsOptimalDP1Sym model Pstar := by
  let S : Set (SymmetricPolicy M) := {P | IsFeasibleDP1Sym model P}
  let box : Set (SymmetricPolicy M) :=
    Set.pi Set.univ (fun m ↦ Set.Icc (0 : ℝ) (model.Pbar / model.f m))
  have h_sub : S ⊆ box := fun P hP m _ ↦ ⟨hP.nonneg m, (le_div_iff₀ (model.f_pos m)).mpr <| by
    have hle := Finset.single_le_sum (fun k _ ↦ mul_nonneg (model.f_nonneg k) (hP.nonneg k))
      (Finset.mem_univ m)
    linarith [hP.avg_power_le]⟩
  have hS_eq : S = (⋂ m : Fin M, {P : SymmetricPolicy M | 0 ≤ P m}) ∩
      {P : SymmetricPolicy M | (∑ m : Fin M, model.f m * P m) ≤ model.Pbar} := by
    ext P; exact ⟨fun h ↦ ⟨Set.mem_iInter.mpr h.1, h.2⟩, fun h ↦ ⟨Set.mem_iInter.mp h.1, h.2⟩⟩
  have h_closed : IsClosed S := by
    rw [hS_eq]
    exact (isClosed_iInter fun m ↦ isClosed_le continuous_const (continuous_apply m)).inter
      (isClosed_le (continuous_finsetSum Finset.univ fun m _ ↦
        continuous_const.mul (continuous_apply m)) continuous_const)
  have h_cont : ContinuousOn (dp1SymObj model) S := by
    rw [show dp1SymObj model = _ from funext (dp1SymObj_def model)]
    exact continuousOn_finsetSum Finset.univ fun m _ ↦ continuousOn_const.mul
      ((continuousOn_compRateSym_Ici (model.h m) model.a model.a_ne_zero).comp
        (continuous_apply m).continuousOn (fun _ hP ↦ hP.nonneg m))
  obtain ⟨Pstar, hmem, hmax⟩ := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    h_closed h_sub).exists_isMaxOn ⟨0, isFeasibleDP1Sym_zero model⟩ h_cont
  exact ⟨Pstar, hmem, fun P hP ↦ (isMaxOn_iff.mp hmax) P hP⟩

private theorem continuous_compRate_right (h : Vec L) {a : Vec L} (ha : a ≠ 0) :
    Continuous (fun p : Vec L ↦ compRate h a p) := by
  have heff : Continuous (effChan h) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦
    (Real.continuous_sqrt.comp ((continuous_apply l).comp (PiLp.continuous_ofLp 2 _))).mul
      continuous_const)
  have hmis : Continuous (fun p : Vec L ↦ misalignment (effChan h p) a) :=
    ((heff.norm.pow 2).mul continuous_const).sub ((heff.inner continuous_const).pow 2)
  have hdiv : Continuous (fun p : Vec L ↦
      (1 + ‖effChan h p‖ ^ 2) / (‖a‖ ^ 2 + misalignment (effChan h p) a)) :=
    (continuous_const.add (heff.norm.pow 2)).div (continuous_const.add hmis)
      fun p ↦ ne_of_gt (rateDenom_pos h ha p)
  have hlog := hdiv.log fun p ↦
    ne_of_gt (div_pos (by linarith [sq_nonneg ‖effChan h p‖]) (rateDenom_pos h ha p))
  have hraw : Continuous (rawRate h a) := by
    rw [show rawRate h a = fun p : Vec L ↦ (1 / 2 : ℝ) * (Real.log ((1 + ‖effChan h p‖ ^ 2) /
        (‖a‖ ^ 2 + misalignment (effChan h p) a)) / Real.log 2) from
      funext fun p ↦ by rw [rawRate_eq_half_logb_div, Real.logb]]
    exact continuous_const.mul (hlog.div_const _)
  rw [show (fun p : Vec L ↦ compRate h a p) = fun p ↦ max 0 (rawRate h a p) from
    funext fun p ↦ by rw [compRate_eq_posPart_rawRate, posPart_def]]
  exact (continuous_const.max continuous_id).comp hraw

/-- Existence of a globally optimal power allocation policy for the general asymmetric discrete
fading problem $DP1$ (Equation (5),
`T_W_Com_v2.tex:203-210`) via Weierstrass compactness on the closed, bounded, nonempty feasible
policy set. -/
theorem exists_isOptimalDP1 (model : DiscreteFadingModel L M) :
    ∃ Pstar : DiscretePolicy L M, IsOptimalDP1 model Pstar := by
  let S : Set (DiscretePolicy L M) := {P | IsFeasibleDP1 model P}
  let R : ℝ := ∑ m : Fin M, √(L : ℝ) * (model.Pbar / model.f m)
  let box : Set (DiscretePolicy L M) := Set.pi Set.univ (fun _ ↦ Metric.closedBall (0 : Vec L) R)
  have h_sub : S ⊆ box := fun P hP m _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ l : Fin L, (P m).ofLp l ≤ model.Pbar / model.f m := fun l ↦
      (le_div_iff₀ (model.f_pos m)).mpr <| by
        have hle := Finset.single_le_sum (fun k _ ↦ mul_nonneg (model.f_nonneg k) (hP.nonneg k l))
          (Finset.mem_univ m)
        linarith [hP.avg_power_le l]
    have hbm : 0 ≤ √(L : ℝ) * (model.Pbar / model.f m) :=
      mul_nonneg (Real.sqrt_nonneg _) (div_nonneg model.Pbar_nonneg (model.f_nonneg m))
    have hsq_le : ‖P m‖ ^ 2 ≤ (√(L : ℝ) * (model.Pbar / model.f m)) ^ 2 := by
      rw [norm_sq_eq_sum]
      refine (Finset.sum_le_sum fun l _ ↦ sq_le_sq'
        (by linarith [hP.nonneg m l, div_nonneg model.Pbar_nonneg (model.f_nonneg m)])
        (hcoord l)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg L)]
    have hnorm := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hbm] at hnorm
    exact hnorm.trans (Finset.single_le_sum (fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg model.Pbar_nonneg (model.f_nonneg k))) (Finset.mem_univ m))
  have hcoord_cont : ∀ m l, Continuous (fun P : DiscretePolicy L M ↦ (P m).ofLp l) :=
    fun m l ↦ (continuous_apply l).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply m))
  have hS_eq : S = (⋂ m : Fin M, ⋂ l : Fin L, {P : DiscretePolicy L M | 0 ≤ (P m).ofLp l}) ∩
      (⋂ l : Fin L, {P : DiscretePolicy L M | (∑ m : Fin M, model.f m * (P m).ofLp l) ≤
        model.Pbar}) := by
    ext P; exact ⟨fun h ↦ ⟨Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mpr fun l ↦ h.nonneg m l,
      Set.mem_iInter.mpr fun l ↦ h.avg_power_le l⟩, fun ⟨h1, h2⟩ ↦
      ⟨fun m l ↦ Set.mem_iInter.mp (Set.mem_iInter.mp h1 m) l, fun l ↦ Set.mem_iInter.mp h2 l⟩⟩
  have h_closed : IsClosed S := by
    rw [hS_eq]
    exact (isClosed_iInter fun m ↦ isClosed_iInter fun l ↦
      isClosed_le continuous_const (hcoord_cont m l)).inter
      (isClosed_iInter fun l ↦ isClosed_le (continuous_finsetSum Finset.univ fun m _ ↦
        continuous_const.mul (hcoord_cont m l)) continuous_const)
  have h_cont : Continuous (dp1Obj model) := by
    rw [show dp1Obj model = _ from funext (dp1Obj_def model)]
    exact continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul
      ((continuous_compRate_right (model.h m) model.a_ne_zero).comp (continuous_apply m))
  obtain ⟨Pstar, hmem, hmax⟩ :=
    ((isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R).of_isClosed_subset
      h_closed h_sub).exists_isMaxOn ⟨0, isFeasibleDP1_zero model⟩ h_cont.continuousOn
  exact ⟨Pstar, hmem, fun P hP ↦ (isMaxOn_iff.mp hmax) P hP⟩

end ExistenceOfOptimalPolicies

section Remark2UnconditionalNonUniqueness

/-- Explicit rational witness policy for `remark2Model` (`T_W_Com_v2.tex:223-231`):
$\mathbf{p}_0 = \mathbf{p}_1 = \mathbf{0}$, $\mathbf{p}_2 = ((201/125)^2, 4(921/1000)^2)^T$, and
$\mathbf{p}_3 = ((2326/1000)^2, (2146/1000)^2)^T$, achieving average computation rate strictly
exceeding $\frac{1}{8}\log_2(972/100) \approx 0.41012$. -/
noncomputable def remark2WitnessPolicy : DiscretePolicy 2 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => WithLp.toLp 2 ![(201 / 125 : ℝ) ^ 2, 4 * (921 / 1000 : ℝ) ^ 2]
  | ⟨3, _⟩ => WithLp.toLp 2 ![(2326 / 1000 : ℝ) ^ 2, (2146 / 1000 : ℝ) ^ 2]

private theorem remark2Model_f_eq (m : Fin 4) : remark2Model.f m = 1 / 4 := by
  change (0.25 : ℝ) = 1 / 4; norm_num

private theorem remark2Model_h (m : Fin 4) (l : Fin 2) :
    (remark2Model.h m).ofLp l =
      (![(WithLp.toLp 2 ![1 / 2, 1 / 2] : Vec 2), WithLp.toLp 2 ![1 / 2, 1],
        WithLp.toLp 2 ![1, 1 / 2], WithLp.toLp 2 ![1, 1]] m).ofLp l := by
  fin_cases m <;> fin_cases l <;> first | rfl | (change (0.5 : ℝ) = 1 / 2; norm_num)

theorem isFeasibleDP1_remark2WitnessPolicy :
    IsFeasibleDP1 remark2Model remark2WitnessPolicy where
  nonneg m l := by fin_cases m <;> fin_cases l <;> norm_num [remark2WitnessPolicy]
  avg_power_le l := by
    change _ ≤ (2 : ℝ)
    fin_cases l <;>
    · rw [Fin.sum_univ_four]; simp only [remark2Model_f_eq]; norm_num [remark2WitnessPolicy]

theorem dp1Obj_remark2WitnessPolicy_gt :
    dp1Obj remark2Model remark2WitnessPolicy > (1 / 8 : ℝ) * Real.logb 2 (972 / 100) := by
  rw [dp1Obj_eq_eighth_logb_prod_max_rateRatio rfl remark2Model_f_eq, Fin.prod_univ_four]
  have hr0 : r2 (remark2Model.h 0) (remark2WitnessPolicy 0) = 1 / 2 := r2_zero _
  have hr1 : r2 (remark2Model.h 1) (remark2WitnessPolicy 1) = 1 / 2 := r2_zero _
  have hr2 : r2 (remark2Model.h 2) (remark2WitnessPolicy 2) = 4433905 / 2471969 := by
    rw [r2, effChan_apply, effChan_apply, remark2Model_h 2 0, remark2Model_h 2 1]
    change rateRatioVec2 (√((201 / 125 : ℝ) ^ 2) * 1)
      (√(4 * (921 / 1000 : ℝ) ^ 2) * (1 / 2)) = _
    rw [Real.sqrt_sq (by norm_num),
      show (4 : ℝ) * (921 / 1000 : ℝ) ^ 2 = (2 * (921 / 1000 : ℝ)) ^ 2 by ring,
      Real.sqrt_sq (by norm_num), rateRatioVec2]; norm_num
  have hr3 : r2 (remark2Model.h 3) (remark2WitnessPolicy 3) = 1376949 / 254050 := by
    rw [r2, effChan_apply, effChan_apply, remark2Model_h 3 0, remark2Model_h 3 1]
    change rateRatioVec2 (√((2326 / 1000 : ℝ) ^ 2) * 1) (√((2146 / 1000 : ℝ) ^ 2) * 1) = _
    rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num), rateRatioVec2]; norm_num
  rw [hr0, hr1, hr2, hr3, max_eq_left (by norm_num), max_eq_right (by norm_num),
    max_eq_right (by norm_num)]
  linarith [Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
    (by norm_num : (972 / 100 : ℝ) < 1 * 1 * (4433905 / 2471969) * (1376949 / 254050))]

private theorem sos_poly_identity (u v : ℝ) :
    600 * ((31 / 50 + (5 / 6) * u ^ 2 + (5 / 24) * v ^ 2) * (2 + (u - v) ^ 2) -
        (1 + u ^ 2 + v ^ 2)) =
      (1 / 144 : ℝ) * (132 * u ^ 2 - 22 * u * v - 110 * v ^ 2 + 144) ^ 2 +
        (1 / 379 : ℝ) * (379 * u ^ 2 - (2879 / 6) * u * v + (605 / 6) * v ^ 2) ^ 2 +
        (3411 / 48250 : ℝ) * ((48250 / 3411) * u * v - (48250 / 3411) * v ^ 2) ^ 2 +
        (1 / 508 : ℝ) * (508 * u - 350 * v) ^ 2 + (436 / 508 : ℝ) * v ^ 2 := by ring

private theorem rateRatioVec2_le_sos (u v : ℝ) :
    rateRatioVec2 u v ≤ 31 / 50 + (5 / 24) * (4 * u ^ 2 + v ^ 2) := by
  have hsos := sos_poly_identity u v
  have hnn : 0 ≤ (1 / 144 : ℝ) * (132 * u ^ 2 - 22 * u * v - 110 * v ^ 2 + 144) ^ 2 +
      (1 / 379 : ℝ) * (379 * u ^ 2 - (2879 / 6) * u * v + (605 / 6) * v ^ 2) ^ 2 +
      (3411 / 48250 : ℝ) * ((48250 / 3411) * u * v - (48250 / 3411) * v ^ 2) ^ 2 +
      (1 / 508 : ℝ) * (508 * u - 350 * v) ^ 2 + (436 / 508 : ℝ) * v ^ 2 := by positivity
  unfold rateRatioVec2; rw [div_le_iff₀ (by positivity)]; linarith

private theorem remark2_diag_bound {h p : Vec 2} {c : ℝ} (h0 : h.ofLp 0 = c) (h1 : h.ofLp 1 = c)
    (hp : IsNonnegVec p) :
    max 1 (r2 h p) ≤ max 1 (1 / 2 + c ^ 2 * (p.ofLp 0 + p.ofLp 1) / 2) := by
  refine max_le_max_left 1 ?_
  rw [r2, effChan_apply, effChan_apply, h0, h1, rateRatioVec2,
    show 1 + (√(p.ofLp 0) * c) ^ 2 + (√(p.ofLp 1) * c) ^ 2 =
        1 + c ^ 2 * (p.ofLp 0 + p.ofLp 1) from by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hp 0), Real.sq_sqrt (hp 1)]; ring]
  have hden2 : (2 : ℝ) ≤ 2 + (√(p.ofLp 0) * c - √(p.ofLp 1) * c) ^ 2 := by
    linarith [sq_nonneg (√(p.ofLp 0) * c - √(p.ofLp 1) * c)]
  calc (1 + c ^ 2 * (p.ofLp 0 + p.ofLp 1)) / _ ≤ (1 + c ^ 2 * (p.ofLp 0 + p.ofLp 1)) / 2 :=
        div_le_div_of_nonneg_left (by nlinarith [hp 0, hp 1, sq_nonneg c]) (by norm_num) hden2
    _ = 1 / 2 + c ^ 2 * (p.ofLp 0 + p.ofLp 1) / 2 := by ring

private theorem remark2_state0_bound {p : Vec 2} (hp : IsNonnegVec p) :
    max 1 (r2 (remark2Model.h 0) p) ≤ max 1 (1 / 2 + (p.ofLp 0 + p.ofLp 1) / 8) := by
  have h := remark2_diag_bound (c := 1 / 2)
    (by rw [remark2Model_h 0 0]; rfl) (by rw [remark2Model_h 0 1]; rfl) hp
  convert h using 2; ring

private theorem remark2_state3_bound {p : Vec 2} (hp : IsNonnegVec p) :
    max 1 (r2 (remark2Model.h 3) p) ≤ max 1 (1 / 2 + (p.ofLp 0 + p.ofLp 1) / 2) := by
  have h := remark2_diag_bound (c := 1)
    (by rw [remark2Model_h 3 0]; rfl) (by rw [remark2Model_h 3 1]; rfl) hp
  convert h using 2; ring

private theorem remark2_state12_bound (m : Fin 4) (hm : m = 1 ∨ m = 2) {p : Vec 2}
    (hp : IsNonnegVec p) :
    r2 (remark2Model.h m) p ≤ 31 / 50 + (5 / 24) * (p.ofLp 0 + p.ofLp 1) := by
  rcases hm with rfl | rfl
  · rw [r2, effChan_apply, effChan_apply, remark2Model_h 1 0, remark2Model_h 1 1]
    change rateRatioVec2 (√(p.ofLp 0) * (1 / 2)) (√(p.ofLp 1) * 1) ≤ _
    have hle := rateRatioVec2_le_sos (√(p.ofLp 0) * (1 / 2)) (√(p.ofLp 1) * 1)
    rwa [show 4 * (√(p.ofLp 0) * (1 / 2)) ^ 2 + (√(p.ofLp 1) * 1) ^ 2 = p.ofLp 0 + p.ofLp 1 by
      rw [mul_pow, mul_one, Real.sq_sqrt (hp 0), Real.sq_sqrt (hp 1)]; ring] at hle
  · rw [r2, effChan_apply, effChan_apply, remark2Model_h 2 0, remark2Model_h 2 1,
      rateRatioVec2_symm]
    change rateRatioVec2 (√(p.ofLp 1) * (1 / 2)) (√(p.ofLp 0) * 1) ≤ _
    have hle := rateRatioVec2_le_sos (√(p.ofLp 1) * (1 / 2)) (√(p.ofLp 0) * 1)
    rwa [show 4 * (√(p.ofLp 1) * (1 / 2)) ^ 2 + (√(p.ofLp 0) * 1) ^ 2 = p.ofLp 0 + p.ofLp 1 by
      rw [mul_pow, mul_one, Real.sq_sqrt (hp 0), Real.sq_sqrt (hp 1)]; ring] at hle

private theorem remark2_state03_prod_bound {s0 s3 : ℝ}
    (hs0 : 0 ≤ s0) (hs3 : 0 ≤ s3) (hsum : s0 + s3 ≤ 16) :
    max 1 (1 / 2 + s0 / 8) * max 1 (1 / 2 + s3 / 2) ≤ max 1 (1 / 2 + (s0 + s3) / 2) := by
  rcases le_total (1 / 2 + s0 / 8) 1 with h0 | h0
  · rw [max_eq_left h0, one_mul]
    exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
  · rcases le_total (1 / 2 + s3 / 2) 1 with h3 | h3
    · rw [max_eq_left h3, mul_one]
      exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
    · rw [max_eq_right h0, max_eq_right h3]; refine le_trans ?_ (le_max_right _ _)
      have hquad : s0 * s3 ≤ 4 + 7 * s0 + 4 * s3 := by
        rcases le_total s3 7 with _ | _
        · nlinarith
        · have := mul_le_mul_of_nonpos_left (by linarith : s0 ≤ 16 - s3) (by linarith : 7 - s3 ≤ 0)
          nlinarith [sq_nonneg (s3 - 19 / 2)]
      nlinarith

private theorem remark2_cubic_bound {t : ℝ} (ht0 : 0 ≤ t) (ht16 : t ≤ 16) :
    max 1 (17 / 2 - t / 2) * (31 / 50 + (5 / 48) * t) ^ 2 < 972 / 100 := by
  rcases le_total (17 / 2 - t / 2) 1 with hle | hge
  · rw [max_eq_left hle, one_mul]
    linarith [sq_le_sq' (by linarith) (by linarith : 31 / 50 + (5 / 48 : ℝ) * t ≤ 343 / 150)]
  · rw [max_eq_right hge]
    have h1 : 0 ≤ (15625 : ℝ) * t * (t - 187 / 20) ^ 2 := by positivity
    have h2 : 0 ≤ (425125 / 2 : ℝ) * (t - 187 / 20 + 7651 / 6802000) ^ 2 := by positivity
    nlinarith [show 2880000 * (972 / 100 - (17 / 2 - t / 2) * (31 / 50 + (5 / 48) * t) ^ 2) =
      15625 * t * (t - 187 / 20) ^ 2 +
        (425125 / 2) * (t - 187 / 20 + 7651 / 6802000) ^ 2 + 1134819111599 / 217664000 by ring]

private theorem rateRatioVec2_lt_of_lt_left {u u' v : ℝ}
    (hu : 0 ≤ u) (hult : u < u') (hv : 0 ≤ v) (hub : u' * v ≤ 1 + v ^ 2) :
    rateRatioVec2 u v < rateRatioVec2 u' v := by
  unfold rateRatioVec2; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (1 + u' ^ 2 + v ^ 2) * (2 + (u - v) ^ 2) -
      (1 + u ^ 2 + v ^ 2) * (2 + (u' - v) ^ 2) =
      (u' - u) * ((u + v) * (1 + v ^ 2 - u' * v) + (u' + v) * (1 + v ^ 2 - u * v)) := by ring
  have h4 : 0 < 1 + v ^ 2 - u * v := by
    rcases eq_or_lt_of_le hv with rfl | hvp
    · norm_num
    · linarith [mul_lt_mul_of_pos_right hult hvp]
  have hpos : 0 < (u' - u) * ((u + v) * (1 + v ^ 2 - u' * v) + (u' + v) * (1 + v ^ 2 - u * v)) :=
    mul_pos (sub_pos.mpr hult)
      (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (mul_pos (by linarith) h4))
  linarith

private theorem remark2_compRate_lt_of_r2_lt {h p p' : Vec 2}
    (hr : 0 < rawRate h remark2Model.a p) (hlt : r2 h p < r2 h p') :
    compRate h remark2Model.a p < compRate h remark2Model.a p' := by
  have hraw : rawRate h remark2Model.a p < rawRate h remark2Model.a p' := by
    rw [rawRate_eq_half_logb_div, rawRate_eq_half_logb_div, show remark2Model.a = onesVec 2 from
      rfl, rateRatio_vec2_onesVec, rateRatio_vec2_onesVec, ← r2, ← r2]
    linarith [Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (r2_pos h p) hlt]
  rw [compRate_eq_posPart_rawRate, compRate_eq_posPart_rawRate,
    posPart_eq_self_iff.mpr (le_of_lt hr), posPart_eq_self_iff.mpr (le_of_lt (lt_trans hr hraw))]
  exact hraw

private theorem remark2_prod_gt_of_opt {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar) :
    (972 / 100 : ℝ) < ∏ m : Fin 4, max 1 (r2 (remark2Model.h m) (Pstar m)) := by
  have hlt := lt_of_lt_of_le dp1Obj_remark2WitnessPolicy_gt
    (hOpt.2 remark2WitnessPolicy isFeasibleDP1_remark2WitnessPolicy)
  rw [dp1Obj_eq_eighth_logb_prod_max_rateRatio rfl remark2Model_f_eq] at hlt
  by_contra hnot; push Not at hnot
  have hpos : 0 < ∏ m : Fin 4, max 1 (r2 (remark2Model.h m) (Pstar m)) :=
    Finset.prod_pos fun m _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hnot]

private theorem remark2_feasible_sum_le_sixteen {P : DiscretePolicy 2 4}
    (hP : IsFeasibleDP1 remark2Model P) :
    ((P 0).ofLp 0 + (P 0).ofLp 1) + ((P 1).ofLp 0 + (P 1).ofLp 1) +
      ((P 2).ofLp 0 + (P 2).ofLp 1) + ((P 3).ofLp 0 + (P 3).ofLp 1) ≤ 16 := by
  have h0 := hP.avg_power_le 0; have h1 := hP.avg_power_le 1
  rw [Fin.sum_univ_four] at h0 h1; simp only [remark2Model_f_eq] at h0 h1
  change _ ≤ (2 : ℝ) at h0 h1; linarith

private theorem remark2_state03_lt_of_states12_one {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar)
    (hmax1 : max 1 (r2 (remark2Model.h 1) (Pstar 1)) = 1)
    (hmax2 : max 1 (r2 (remark2Model.h 2) (Pstar 2)) = 1) : False := by
  have hprod_gt := remark2_prod_gt_of_opt hOpt
  have hsum16 := remark2_feasible_sum_le_sixteen hOpt.1
  let s : Fin 4 → ℝ := fun m ↦ (Pstar m).ofLp 0 + (Pstar m).ofLp 1
  have hs_nn : ∀ m, 0 ≤ s m := fun m ↦ add_nonneg (hOpt.1.nonneg m 0) (hOpt.1.nonneg m 1)
  have h03 : s 0 + s 3 ≤ 16 := by dsimp [s]; linarith [hs_nn 1, hs_nn 2]
  have h03_le : max 1 (1 / 2 + s 0 / 8) * max 1 (1 / 2 + s 3 / 2) ≤ 17 / 2 :=
    (remark2_state03_prod_bound (hs_nn 0) (hs_nn 3) h03).trans (max_le (by norm_num) (by linarith))
  rw [Fin.prod_univ_four, hmax1, hmax2, mul_one, mul_one] at hprod_gt
  have hm := mul_le_mul (remark2_state0_bound (hOpt.1.nonneg 0))
    (remark2_state3_bound (hOpt.1.nonneg 3))
    (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
  linarith [hm.trans h03_le]

private theorem remark2_state2_and_state3_rate_pos {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar)
    (hr1 : rawRate (remark2Model.h 1) remark2Model.a (Pstar 1) ≤ 0) :
    0 < rawRate (remark2Model.h 2) remark2Model.a (Pstar 2) ∧
      0 < rawRate (remark2Model.h 3) remark2Model.a (Pstar 3) := by
  have hmax1 : max 1 (r2 (remark2Model.h 1) (Pstar 1)) = 1 :=
    max_eq_left ((rawRate_vec2_le_zero_iff (remark2Model.h 1) (Pstar 1)).mp hr1)
  refine ⟨?_, ?_⟩
  · by_contra hr2; exact remark2_state03_lt_of_states12_one hOpt hmax1
      (max_eq_left ((rawRate_vec2_le_zero_iff (remark2Model.h 2) (Pstar 2)).mp (not_lt.mp hr2)))
  · by_contra hr3
    have hprod_gt := remark2_prod_gt_of_opt hOpt
    have hsum16 := remark2_feasible_sum_le_sixteen hOpt.1
    let s : Fin 4 → ℝ := fun m ↦ (Pstar m).ofLp 0 + (Pstar m).ofLp 1
    have hs_nn : ∀ m, 0 ≤ s m := fun m ↦ add_nonneg (hOpt.1.nonneg m 0) (hOpt.1.nonneg m 1)
    have hmax3 : max 1 (r2 (remark2Model.h 3) (Pstar 3)) = 1 :=
      max_eq_left ((rawRate_vec2_le_zero_iff (remark2Model.h 3) (Pstar 3)).mp (not_lt.mp hr3))
    rw [Fin.prod_univ_four, hmax1, hmax3, mul_one, mul_one] at hprod_gt
    have hsum02 : s 0 + s 2 ≤ 16 := by dsimp [s]; linarith [hs_nn 1, hs_nn 3]
    have h02_le : max 1 (1 / 2 + s 0 / 8) * max 1 (31 / 50 + (5 / 24) * s 2) ≤ 593 / 150 := by
      rcases le_total (1 / 2 + s 0 / 8) 1 with h0 | h0
      · rw [max_eq_left h0, one_mul]; exact max_le (by norm_num) (by linarith [hs_nn 0])
      · rcases le_total (31 / 50 + (5 / 24) * s 2) 1 with h2 | h2
        · rw [max_eq_left h2, mul_one]; exact max_le (by norm_num) (by linarith [hs_nn 2])
        · rw [max_eq_right h0, max_eq_right h2]
          nlinarith [sq_nonneg ((5 / 4 : ℝ) * (4 + s 0) - (93 / 25 + (5 / 4) * s 2))]
    have hm := mul_le_mul (remark2_state0_bound (hOpt.1.nonneg 0))
      (max_le_max_left (1 : ℝ) (remark2_state12_bound 2 (Or.inr rfl) (hOpt.1.nonneg 2)))
      (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
    linarith [hm.trans h02_le]

private theorem sq_ge_four_of_one_add_sq_le_mul {u v : ℝ}
    (hv : 0 ≤ v) (h : 1 + v ^ 2 ≤ u * v) : 4 ≤ u ^ 2 := by
  have hv_pos : 0 < v := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) hv] at h; norm_num at h
  have huv_sq : (1 + v ^ 2) ^ 2 ≤ (u * v) ^ 2 := sq_le_sq' (by linarith [sq_nonneg v]) h
  have hnn : 0 ≤ v ^ 2 * (u ^ 2 - 4) := by
    nlinarith [sq_nonneg (v ^ 2 - 1),
      show v ^ 2 * (u ^ 2 - 4) = ((u * v) ^ 2 - (1 + v ^ 2) ^ 2) + (v ^ 2 - 1) ^ 2 by ring]
  linarith [nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos hv_pos)]

private theorem remark2_transfer_improve {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar)
    (hr1 : rawRate (remark2Model.h 1) remark2Model.a (Pstar 1) ≤ 0)
    {m : Fin 4} (hm : m ≠ 1) (p1' pm' : Vec 2) (hp1' : IsNonnegVec p1') (hpm' : IsNonnegVec pm')
    (hbal : ∀ l : Fin 2, p1'.ofLp l + pm'.ofLp l = (Pstar 1).ofLp l + (Pstar m).ofLp l)
    (hcomp : compRate (remark2Model.h m) remark2Model.a (Pstar m) <
      compRate (remark2Model.h m) remark2Model.a pm') : False := by
  let P' : DiscretePolicy 2 4 := fun k ↦ if k = 1 then p1' else if k = m then pm' else Pstar k
  have hP1 : P' 1 = p1' := by simp [P']
  have hPm : P' m = pm' := by simp [P', hm]
  have hFeas' : IsFeasibleDP1 remark2Model P' := by
    refine ⟨fun k l ↦ by dsimp [P']; split_ifs; exacts [hp1' l, hpm' l, hOpt.1.nonneg k l],
      fun l ↦ ?_⟩
    have hdiff := sum_sub_eq_of_ne hm.symm (A := fun k ↦ remark2Model.f k * (P' k).ofLp l)
      (B := fun k ↦ remark2Model.f k * (Pstar k).ofLp l) (fun k h1 hm' ↦ by simp [P', h1, hm'])
    rw [hP1, hPm, remark2Model_f_eq 1, remark2Model_f_eq m] at hdiff
    linarith [hOpt.1.avg_power_le l, hbal l]
  have hobj := sum_sub_eq_of_ne hm.symm
    (A := fun k ↦ remark2Model.f k * compRate (remark2Model.h k) remark2Model.a (P' k))
    (B := fun k ↦ remark2Model.f k * compRate (remark2Model.h k) remark2Model.a (Pstar k))
    (fun k h1 hm' ↦ by simp [P', h1, hm'])
  change dp1Obj remark2Model P' - dp1Obj remark2Model Pstar = _ at hobj
  have hc1 : compRate (remark2Model.h 1) remark2Model.a (Pstar 1) = 0 := by
    rw [compRate_eq_posPart_rawRate, posPart_eq_zero_iff]; exact hr1
  have hc1' : 0 ≤ remark2Model.f 1 * compRate (remark2Model.h 1) remark2Model.a (P' 1) :=
    mul_nonneg (remark2Model.f_nonneg 1) (compRate_nonneg _ _ _)
  have hfm := remark2Model.f_pos m; have hle := hOpt.2 P' hFeas'
  rw [hPm, hc1, mul_zero, sub_zero] at hobj; nlinarith

private theorem remark2_reallocate_state1_left {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar)
    (hr1 : rawRate (remark2Model.h 1) remark2Model.a (Pstar 1) ≤ 0)
    (hp1 : 0 < (Pstar 1).ofLp 0) : False := by
  have hr23 := remark2_state2_and_state3_rate_pos hOpt hr1
  have hnot_both : ¬ (1 + ((effChan (remark2Model.h 2) (Pstar 2)).ofLp 1) ^ 2 ≤
      (effChan (remark2Model.h 2) (Pstar 2)).ofLp 0 *
        (effChan (remark2Model.h 2) (Pstar 2)).ofLp 1 ∧
      1 + ((effChan (remark2Model.h 3) (Pstar 3)).ofLp 1) ^ 2 ≤
      (effChan (remark2Model.h 3) (Pstar 3)).ofLp 0 *
        (effChan (remark2Model.h 3) (Pstar 3)).ofLp 1) := by
    rintro ⟨h2, h3⟩
    rw [effChan_apply, effChan_apply, remark2Model_h 2 0, remark2Model_h 2 1] at h2
    rw [effChan_apply, effChan_apply, remark2Model_h 3 0, remark2Model_h 3 1] at h3
    change 1 + (√((Pstar 2).ofLp 1) * (1 / 2)) ^ 2 ≤
      (√((Pstar 2).ofLp 0) * 1) * (√((Pstar 2).ofLp 1) * (1 / 2)) at h2
    change 1 + (√((Pstar 3).ofLp 1) * 1) ^ 2 ≤
      (√((Pstar 3).ofLp 0) * 1) * (√((Pstar 3).ofLp 1) * 1) at h3
    have hp2 : 4 ≤ (Pstar 2).ofLp 0 := by
      have hsq := sq_ge_four_of_one_add_sq_le_mul (by positivity) h2
      rwa [mul_one, Real.sq_sqrt (hOpt.1.nonneg 2 0)] at hsq
    have hp3 : 4 ≤ (Pstar 3).ofLp 0 := by
      have hsq := sq_ge_four_of_one_add_sq_le_mul (by positivity) h3
      rwa [mul_one, Real.sq_sqrt (hOpt.1.nonneg 3 0)] at hsq
    have havg0 := hOpt.1.avg_power_le 0; rw [Fin.sum_univ_four] at havg0
    simp only [remark2Model_f_eq] at havg0; change _ ≤ (2 : ℝ) at havg0
    linarith [hOpt.1.nonneg 0 0]
  have hex_m : ∃ m : Fin 4, (m = 2 ∨ m = 3) ∧
      0 < rawRate (remark2Model.h m) remark2Model.a (Pstar m) ∧ (remark2Model.h m).ofLp 0 = 1 ∧
      (effChan (remark2Model.h m) (Pstar m)).ofLp 0 *
          (effChan (remark2Model.h m) (Pstar m)).ofLp 1 <
        1 + ((effChan (remark2Model.h m) (Pstar m)).ofLp 1) ^ 2 := by
    rw [not_and_or] at hnot_both; rcases hnot_both with h2 | h3
    · exact ⟨2, Or.inl rfl, hr23.1, by rw [remark2Model_h 2 0]; rfl, lt_of_not_ge h2⟩
    · exact ⟨3, Or.inr rfl, hr23.2, by rw [remark2Model_h 3 0]; rfl, lt_of_not_ge h3⟩
  obtain ⟨m, hm23, hrm_pos, hhm0, huv_lt⟩ := hex_m
  let u : ℝ := (effChan (remark2Model.h m) (Pstar m)).ofLp 0
  let v : ℝ := (effChan (remark2Model.h m) (Pstar m)).ofLp 1
  have hu_eq : u = √((Pstar m).ofLp 0) := by dsimp [u]; rw [effChan_apply, hhm0, mul_one]
  have hu_nn : 0 ≤ u := by rw [hu_eq]; exact Real.sqrt_nonneg _
  have hv_nn : 0 ≤ v := by
    dsimp [v]; rw [effChan_apply]; rcases hm23 with rfl | rfl
    · rw [remark2Model_h 2 1]; change 0 ≤ √((Pstar 2).ofLp 1) * (1 / 2); positivity
    · rw [remark2Model_h 3 1]; change 0 ≤ √((Pstar 3).ofLp 1) * 1; positivity
  let pmNew : ℝ := if v = 0 then (Pstar m).ofLp 0 + (Pstar 1).ofLp 0
    else min ((Pstar m).ofLp 0 + (Pstar 1).ofLp 0) (((1 + v ^ 2) / v) ^ 2)
  have hpm_gt : (Pstar m).ofLp 0 < pmNew := by
    dsimp [pmNew]; split_ifs with hv0
    · linarith
    · have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
      have hbd : 0 < (1 + v ^ 2) / v := div_pos (by linarith [sq_nonneg v]) hv_pos
      have hsq : (Pstar m).ofLp 0 < ((1 + v ^ 2) / v) ^ 2 := by
        rw [← Real.sq_sqrt (hOpt.1.nonneg m 0), ← hu_eq]
        exact sq_lt_sq' (by linarith [hu_nn, hbd]) ((lt_div_iff₀ hv_pos).mpr huv_lt)
      exact lt_min (by linarith) hsq
  have hpm_le : pmNew ≤ (Pstar m).ofLp 0 + (Pstar 1).ofLp 0 := by
    dsimp [pmNew]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  let p1' : Vec 2 :=
    WithLp.toLp 2 ![(Pstar 1).ofLp 0 + (Pstar m).ofLp 0 - pmNew, (Pstar 1).ofLp 1]
  let pm' : Vec 2 := WithLp.toLp 2 ![pmNew, (Pstar m).ofLp 1]
  have hu'_eq : (effChan (remark2Model.h m) pm').ofLp 0 = √pmNew := by
    rw [effChan_apply, hhm0, mul_one]; rfl
  have hv'_eq : (effChan (remark2Model.h m) pm').ofLp 1 = v := by
    dsimp [v]; rw [effChan_apply, effChan_apply]; rfl
  have hub' : (effChan (remark2Model.h m) pm').ofLp 0 * v ≤ 1 + v ^ 2 := by
    rw [hu'_eq]; dsimp [pmNew]; split_ifs with hv0
    · rw [hv0, mul_zero]; positivity
    · exact (le_div_iff₀ (lt_of_le_of_ne hv_nn (Ne.symm hv0))).mp
        ((Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity)))
  have hratio_lt : r2 (remark2Model.h m) (Pstar m) < r2 (remark2Model.h m) pm' := by
    rw [r2, r2, hv'_eq]; refine rateRatioVec2_lt_of_lt_left hu_nn ?_ hv_nn hub'
    change u < _; rw [hu_eq, hu'_eq]; exact Real.sqrt_lt_sqrt (hOpt.1.nonneg m 0) hpm_gt
  refine remark2_transfer_improve hOpt hr1 (by rcases hm23 with rfl | rfl <;> decide) p1' pm'
    ?_ ?_ ?_ (remark2_compRate_lt_of_r2_lt hrm_pos hratio_lt)
  · intro l; fin_cases l <;> [change 0 ≤ (Pstar 1).ofLp 0 + (Pstar m).ofLp 0 - pmNew;
      exact hOpt.1.nonneg 1 1]; linarith
  · intro l; fin_cases l <;> [change 0 ≤ pmNew; exact hOpt.1.nonneg m 1]
    linarith [hOpt.1.nonneg m 0]
  · intro l; fin_cases l <;> [exact (by dsimp [p1', pm']; ring); rfl]

private theorem remark2_reallocate_state1_right {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar)
    (hr1 : rawRate (remark2Model.h 1) remark2Model.a (Pstar 1) ≤ 0)
    (hq1 : 0 < (Pstar 1).ofLp 1) : False := by
  have hr23 := remark2_state2_and_state3_rate_pos hOpt hr1
  let u : ℝ := (effChan (remark2Model.h 2) (Pstar 2)).ofLp 0
  let v : ℝ := (effChan (remark2Model.h 2) (Pstar 2)).ofLp 1
  have hu_nn : 0 ≤ u := by
    dsimp [u]; rw [effChan_apply, remark2Model_h 2 0]; change 0 ≤
      √((Pstar 2).ofLp 0) * 1; positivity
  have hv_eq : v = √((Pstar 2).ofLp 1) * (1 / 2) := by
    dsimp [v]; rw [effChan_apply, remark2Model_h 2 1]; rfl
  have hv_nn : 0 ≤ v := by rw [hv_eq]; positivity
  have hv_sq_le : v ^ 2 ≤ 2 := by
    have havg1 := hOpt.1.avg_power_le 1; rw [Fin.sum_univ_four] at havg1
    simp only [remark2Model_f_eq] at havg1; change _ ≤ (2 : ℝ) at havg1
    rw [hv_eq, mul_pow, Real.sq_sqrt (hOpt.1.nonneg 2 1)]
    linarith [hOpt.1.nonneg 0 1, hOpt.1.nonneg 1 1, hOpt.1.nonneg 3 1]
  have huv_lt : u * v < 1 + u ^ 2 := by
    linarith [sq_nonneg (2 * u - v),
      show 4 * (1 + u ^ 2 - u * v) = (2 * u - v) ^ 2 + (4 - v ^ 2) by ring]
  let q2New : ℝ := if u = 0 then (Pstar 2).ofLp 1 + (Pstar 1).ofLp 1
    else min ((Pstar 2).ofLp 1 + (Pstar 1).ofLp 1) (4 * ((1 + u ^ 2) / u) ^ 2)
  have hq2_gt : (Pstar 2).ofLp 1 < q2New := by
    dsimp [q2New]; split_ifs with hu0
    · linarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have hbd : 0 < (1 + u ^ 2) / u := div_pos (by linarith [sq_nonneg u]) hu_pos
      have hv2 : v ^ 2 < ((1 + u ^ 2) / u) ^ 2 :=
        sq_lt_sq' (by linarith [hv_nn, hbd]) ((lt_div_iff₀ hu_pos).mpr (by linarith))
      rw [hv_eq, mul_pow, Real.sq_sqrt (hOpt.1.nonneg 2 1)] at hv2
      exact lt_min (by linarith) (by linarith)
  have hq2_le : q2New ≤ (Pstar 2).ofLp 1 + (Pstar 1).ofLp 1 := by
    dsimp [q2New]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  let p1' : Vec 2 :=
    WithLp.toLp 2 ![(Pstar 1).ofLp 0, (Pstar 1).ofLp 1 + (Pstar 2).ofLp 1 - q2New]
  let p2' : Vec 2 := WithLp.toLp 2 ![(Pstar 2).ofLp 0, q2New]
  have hu'_eq : (effChan (remark2Model.h 2) p2').ofLp 0 = u := by
    dsimp [u]; rw [effChan_apply, effChan_apply]; rfl
  have hv'_eq : (effChan (remark2Model.h 2) p2').ofLp 1 = √q2New * (1 / 2) := by
    rw [effChan_apply, remark2Model_h 2 1]; rfl
  have hvb' : u * (effChan (remark2Model.h 2) p2').ofLp 1 ≤ 1 + u ^ 2 := by
    rw [hv'_eq]; dsimp [q2New]; split_ifs with hu0
    · rw [hu0, zero_mul]; positivity
    · have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have h1 : √(min ((Pstar 2).ofLp 1 + (Pstar 1).ofLp 1) (4 * ((1 + u ^ 2) / u) ^ 2)) ≤
          √((2 * ((1 + u ^ 2) / u)) ^ 2) :=
        Real.sqrt_le_sqrt (le_trans (min_le_right _ _) (by ring_nf; exact le_rfl))
      rw [Real.sqrt_sq (by positivity)] at h1; rw [mul_comm u]
      exact (le_div_iff₀ hu_pos).mp (by linarith)
  have hratio_lt : r2 (remark2Model.h 2) (Pstar 2) < r2 (remark2Model.h 2) p2' := by
    rw [r2, r2, hu'_eq, rateRatioVec2_symm u v, rateRatioVec2_symm u]
    refine rateRatioVec2_lt_of_lt_left hv_nn ?_ hu_nn (by rwa [mul_comm] at hvb')
    rw [hv_eq, hv'_eq]; linarith [Real.sqrt_lt_sqrt (hOpt.1.nonneg 2 1) hq2_gt]
  refine remark2_transfer_improve hOpt hr1 (by decide) p1' p2' ?_ ?_ ?_
    (remark2_compRate_lt_of_r2_lt hr23.1 hratio_lt)
  · intro l; fin_cases l <;> [exact hOpt.1.nonneg 1 0;
      change 0 ≤ (Pstar 1).ofLp 1 + (Pstar 2).ofLp 1 - q2New]; linarith
  · intro l; fin_cases l <;> [exact hOpt.1.nonneg 2 0; change 0 ≤ q2New]
    linarith [hOpt.1.nonneg 2 1]
  · intro l; fin_cases l <;> [rfl; exact (by dsimp [p1', p2']; ring)]

private theorem remark2_state1_rate_pos_of_mem_activeSet {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar) (h1 : (1 : Fin 4) ∈ activeSet Pstar) :
    0 < rawRate (remark2Model.h 1) remark2Model.a (Pstar 1) := by
  by_contra hle; push Not at hle
  have hex : 0 < (Pstar 1).ofLp 0 ∨ 0 < (Pstar 1).ofLp 1 := by
    by_contra hno; push Not at hno; apply (mem_activeSet_iff_ne_zero Pstar 1).mp h1
    ext l; fin_cases l <;> exact le_antisymm (by tauto) (hOpt.1.nonneg 1 _)
  rcases hex with hp1 | hq1
  · exact remark2_reallocate_state1_left hOpt hle hp1
  · exact remark2_reallocate_state1_right hOpt hle hq1

private theorem remark2_state2_rate_pos_of_mem_activeSet {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar) (h2 : (2 : Fin 4) ∈ activeSet Pstar) :
    0 < rawRate (remark2Model.h 2) remark2Model.a (Pstar 2) := by
  have h1 : (1 : Fin 4) ∈ activeSet (swapUsersPolicy Pstar) := by
    rw [mem_activeSet_iff, show swapUsersPolicy Pstar 1 = swapUsersVec (Pstar 2) from rfl,
      norm_swapUsersVec, ← mem_activeSet_iff]; exact h2
  have hr1 := remark2_state1_rate_pos_of_mem_activeSet (isOptimalDP1_swapUsersPolicy hOpt) h1
  have hu : effChan (swapUsersVec (remark2Model.h 2)) (swapUsersVec (Pstar 2)) =
      swapUsersVec (effChan (remark2Model.h 2) (Pstar 2)) := by ext l; fin_cases l <;> rfl
  have hs : remark2Model.h 1 = swapUsersVec (remark2Model.h 2) := remark2Model_h_swap 2
  have h_eq : rawRate (remark2Model.h 1) remark2Model.a (swapUsersPolicy Pstar 1) =
      rawRate (remark2Model.h 2) remark2Model.a (Pstar 2) := by
    rw [hs, show swapUsersPolicy Pstar 1 = swapUsersVec (Pstar 2) from rfl,
      rawRate_eq_half_logb_div, rawRate_eq_half_logb_div,
      show remark2Model.a = onesVec 2 from rfl, rateRatio_vec2_onesVec, rateRatio_vec2_onesVec, hu]
    change (1 / 2 : ℝ) * Real.logb 2 (rateRatioVec2
        ((effChan (remark2Model.h 2) (Pstar 2)).ofLp 1)
        ((effChan (remark2Model.h 2) (Pstar 2)).ofLp 0)) = _
    rw [rateRatioVec2_symm]
  rwa [h_eq] at hr1

/-- Unconditional Remark 2 active-set asymmetry (`T_W_Com_v2.tex:223-231`): no globally optimal
policy $\mathbf{P}^*$ of `remark2Model` can have a swap-invariant active set, i.e.,
$\mathcal{A}_{\mathbf{P}^*} \ne \mathcal{A}_{\sigma(\mathbf{P}^*)}$. -/
theorem remark2_activeSet_ne_swap {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar) :
    activeSet Pstar ≠ activeSet (swapUsersPolicy Pstar) := by
  intro hEq
  have h1_iff_2 : (1 : Fin 4) ∈ activeSet Pstar ↔ (2 : Fin 4) ∈ activeSet Pstar := by
    have hmem : (1 : Fin 4) ∈ activeSet Pstar ↔ (1 : Fin 4) ∈ activeSet (swapUsersPolicy Pstar) :=
      by rw [hEq]
    rw [mem_activeSet_iff, mem_activeSet_iff,
      show swapUsersPolicy Pstar 1 = swapUsersVec (Pstar 2) from rfl, norm_swapUsersVec,
      ← mem_activeSet_iff, ← mem_activeSet_iff] at hmem
    exact hmem
  by_cases h1 : (1 : Fin 4) ∈ activeSet Pstar
  · have h2 := h1_iff_2.mp h1; have hprod_gt := remark2_prod_gt_of_opt hOpt
    have hsum16 := remark2_feasible_sum_le_sixteen hOpt.1
    let s : Fin 4 → ℝ := fun m ↦ (Pstar m).ofLp 0 + (Pstar m).ofLp 1
    have hs_nn : ∀ m, 0 ≤ s m := fun m ↦ add_nonneg (hOpt.1.nonneg m 0) (hOpt.1.nonneg m 1)
    have hmax1 : max 1 (r2 (remark2Model.h 1) (Pstar 1)) ≤ 31 / 50 + (5 / 24) * s 1 := by
      have h1' := remark2_state1_rate_pos_of_mem_activeSet hOpt h1
      have hR1 : 1 ≤ r2 (remark2Model.h 1) (Pstar 1) := by
        by_contra hlt
        exact absurd h1' (not_lt.mpr
          ((rawRate_vec2_le_zero_iff (remark2Model.h 1) (Pstar 1)).mpr (le_of_lt (not_le.mp hlt))))
      rw [max_eq_right hR1]; exact remark2_state12_bound 1 (Or.inl rfl) (hOpt.1.nonneg 1)
    have hmax2 : max 1 (r2 (remark2Model.h 2) (Pstar 2)) ≤ 31 / 50 + (5 / 24) * s 2 := by
      have h2' := remark2_state2_rate_pos_of_mem_activeSet hOpt h2
      have hR2 : 1 ≤ r2 (remark2Model.h 2) (Pstar 2) := by
        by_contra hlt
        exact absurd h2' (not_lt.mpr
          ((rawRate_vec2_le_zero_iff (remark2Model.h 2) (Pstar 2)).mpr (le_of_lt (not_le.mp hlt))))
      rw [max_eq_right hR2]; exact remark2_state12_bound 2 (Or.inr rfl) (hOpt.1.nonneg 2)
    have h03_le : max 1 (1 / 2 + s 0 / 8) * max 1 (1 / 2 + s 3 / 2) ≤
        max 1 (17 / 2 - (s 1 + s 2) / 2) :=
      (remark2_state03_prod_bound (hs_nn 0) (hs_nn 3)
        (by dsimp [s]; linarith [hs_nn 1, hs_nn 2])).trans
        (max_le (le_max_left _ _) (le_trans (by dsimp [s]; linarith) (le_max_right _ _)))
    have h12_le : (31 / 50 + (5 / 24) * s 1) * (31 / 50 + (5 / 24) * s 2) ≤
        (31 / 50 + (5 / 48) * (s 1 + s 2)) ^ 2 := by
      nlinarith [sq_nonneg ((31 / 50 + (5 / 24) * s 1) - (31 / 50 + (5 / 24) * s 2))]
    have hpos_m : ∀ m, 0 ≤ max 1 (r2 (remark2Model.h m) (Pstar m)) :=
      fun _ ↦ le_trans zero_le_one (le_max_left _ _)
    have hprod_le := mul_le_mul ((mul_le_mul (remark2_state0_bound (hOpt.1.nonneg 0))
        (remark2_state3_bound (hOpt.1.nonneg 3)) (hpos_m 3)
        (le_trans zero_le_one (le_max_left _ _))).trans h03_le)
      ((mul_le_mul hmax1 hmax2 (hpos_m 2) (by linarith [hs_nn 1])).trans h12_le)
      (mul_nonneg (hpos_m 1) (hpos_m 2)) (le_trans zero_le_one (le_max_left _ _))
    have hcubic := remark2_cubic_bound (add_nonneg (hs_nn 1) (hs_nn 2))
      (by dsimp [s]; linarith [hs_nn 0, hs_nn 3])
    rw [Fin.prod_univ_four] at hprod_gt; linarith
  · have h2 : (2 : Fin 4) ∉ activeSet Pstar := fun h2 ↦ h1 (h1_iff_2.mpr h2)
    refine remark2_state03_lt_of_states12_one hOpt ?_ ?_
    · rw [(notMem_activeSet_iff Pstar 1).mp h1, r2_zero]; norm_num
    · rw [(notMem_activeSet_iff Pstar 2).mp h2, r2_zero]; norm_num

/-- Unconditional existence of a globally optimal power allocation policy for `remark2Model`. -/
theorem exists_isOptimalDP1_remark2Model :
    ∃ Pstar : DiscretePolicy 2 4, IsOptimalDP1 remark2Model Pstar :=
  exists_isOptimalDP1 remark2Model

/-- Unconditional Remark 2 (`T_W_Com_v2.tex:223-231`): `remark2Model` admits two distinct globally
optimal power allocation policies $\mathbf{P}_1 \ne \mathbf{P}_2$ with distinct active sets
$\mathcal{A}_{\mathbf{P}_1} \ne \mathcal{A}_{\mathbf{P}_2}$. -/
theorem remark2_exists_nonunique_optimal :
    ∃ P1 P2 : DiscretePolicy 2 4,
      IsOptimalDP1 remark2Model P1 ∧ IsOptimalDP1 remark2Model P2 ∧
        P1 ≠ P2 ∧ activeSet P1 ≠ activeSet P2 := by
  obtain ⟨Pstar, hOpt⟩ := exists_isOptimalDP1_remark2Model
  have hActNe := remark2_activeSet_ne_swap hOpt
  exact ⟨Pstar, swapUsersPolicy Pstar, hOpt, isOptimalDP1_swapUsersPolicy hOpt,
    fun h ↦ hActNe (congrArg activeSet h), hActNe⟩

/-- Unconditional Remark 2 (`T_W_Com_v2.tex:223-231`): `remark2Model` admits two distinct optimal
active sets $\mathcal{A}_1 \ne \mathcal{A}_2$. -/
theorem remark2_exists_nonunique_optimal_activeSet :
    ∃ A1 A2 : Finset (Fin 4),
      IsOptimalActiveSet remark2Model A1 ∧ IsOptimalActiveSet remark2Model A2 ∧ A1 ≠ A2 := by
  obtain ⟨Pstar, hOpt⟩ := exists_isOptimalDP1_remark2Model
  exact ⟨activeSet Pstar, activeSet (swapUsersPolicy Pstar), ⟨Pstar, hOpt, rfl⟩,
    ⟨swapUsersPolicy Pstar, isOptimalDP1_swapUsersPolicy hOpt, rfl⟩, remark2_activeSet_ne_swap hOpt⟩

end Remark2UnconditionalNonUniqueness

section PositiveObjectiveCriterion

variable {L M : ℕ}

/-- Positive optimal objective criterion for $DP1^{(s)}$ (`T_W_Com_v2.tex:275-281, 568-572`):
if at least one good-set channel state $m \in \mathcal{G}$ has $\bar{P} / f_m > P_m^{(0)}$, then
every optimal symmetric policy $P^*$ achieves strictly positive average computation rate. -/
theorem dp1SymObj_pos_of_exists_gt_zeroRatePower
    {model : DiscreteFadingModel L M} {Pstar : SymmetricPolicy M}
    (hOpt : IsOptimalDP1Sym model Pstar)
    (hex : ∃ m : Fin M, misalignment (model.h m) model.a < ‖model.h m‖ ^ 2 ∧
      (‖model.a‖ ^ 2 - 1) / (‖model.h m‖ ^ 2 - misalignment (model.h m) model.a) <
        model.Pbar / model.f m) :
    0 < dp1SymObj model Pstar := by
  classical
  obtain ⟨m₀, hmis, hpow⟩ := hex
  let P₀ : ℝ := model.Pbar / model.f m₀
  have hP₀_nn : 0 ≤ P₀ := div_nonneg model.Pbar_nonneg (model.f_nonneg m₀)
  let Psingle : SymmetricPolicy M := fun m ↦ if m = m₀ then P₀ else 0
  have hFeas : IsFeasibleDP1Sym model Psingle :=
    ⟨fun m ↦ by dsimp [Psingle]; split_ifs; exacts [hP₀_nn, le_rfl],
      by rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by simp [Psingle, hm])
           (fun hm ↦ False.elim (hm (Finset.mem_univ m₀)))]
         simp [Psingle, P₀, mul_div_cancel₀ _ (ne_of_gt (model.f_pos m₀))]⟩
  have hnum : ‖model.a‖ ^ 2 + P₀ * misalignment (model.h m₀) model.a < 1 + P₀ * ‖model.h m₀‖ ^ 2 :=
    by linarith [(div_lt_iff₀ (sub_pos.mpr hmis)).mp hpow]
  have hden : 0 < ‖model.a‖ ^ 2 + P₀ * misalignment (model.h m₀) model.a := by
    linarith [model.norm_a_sq_pos, mul_nonneg hP₀_nn (misalignment_nonneg (model.h m₀) model.a)]
  have hraw_pos : 0 < rawRateSym (model.h m₀) model.a P₀ := by
    rw [rawRateSym_def]
    linarith [Real.logb_pos (by norm_num : (1 : ℝ) < 2) ((one_lt_div hden).mpr hnum)]
  have hterm : 0 < model.f m₀ * compRateSym (model.h m₀) model.a (Psingle m₀) := by
    rw [show Psingle m₀ = P₀ by simp [Psingle]]
    exact mul_pos (model.f_pos m₀) (by rw [compRateSym_def, posPart_pos_iff]; exact hraw_pos)
  exact lt_of_lt_of_le (lt_of_lt_of_le hterm (Finset.single_le_sum
    (fun m _ ↦ mul_nonneg (model.f_nonneg m) (compRateSym_nonneg _ _ _)) (Finset.mem_univ m₀)))
    (hOpt.2 Psingle hFeas)

end PositiveObjectiveCriterion

end Papers.arxiv_2411_09866
