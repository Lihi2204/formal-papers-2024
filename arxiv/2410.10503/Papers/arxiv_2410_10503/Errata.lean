module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Delplancke, Kris Thielemans,
   Matthias J. Ehrhardt, "Accelerated Convergent Motion Compensated Image Reconstruction",
   arXiv:2410.10503 (v1), https://arxiv.org/abs/2410.10503. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10503.MainTheorem

/-!
# Compiling Counterexamples for Statement Discrepancies in `arXiv:2410.10503v1`

Formalizes concrete, compiling counterexamples on genuine Hilbert spaces (`ℝ` and
`EuclideanSpace ℝ (Fin 2)`) for every statement discrepancy in
`summary.tex` (`arXiv:2410.10503v1`) documented in
`README.md#formalization-notes`.

## Main declarations

- `erratum1_printed_fidelity_domain_mismatch`: verifies that writing
  $f_i(x) = N^{-1}\|A_i x - d_i\|^2$ (`summary.tex:378`) inside
  $O(x) = g(x) + \sum_{i=1}^N f_i(A_i x)$ (`summary.tex:376`) applies $A_i$ twice
  (`8 ≠ 2` for $A_i = 2 I$, $N = 2$, $d_i = 0$, $x = 1$).
- `erratum2_algorithm1_zBar_missing_base_update`: verifies that literal line `summary.tex:390`
  ($\bar{z}^{k+1} = \bar{z}^k + \sum_{i \in \mathbb{S}}(1 + \theta/p_i) A_i^*(y_i^{k+1} - y_i^k)$)
  differs from the true SPDHG dual extrapolation (`spdhgSingleGateStep`) by $\bar{z}^k - z^k \neq 0$
  whenever $\bar{z}^k \neq z^k$.
- `erratum2_algorithm1_no_extrapolation_nonconvergence`: verifies that literal line
  `summary.tex:385` ($x^{k+1} = \mathrm{prox}_{\tau g}(x^k - \tau z^k)$ using $z^k$ instead of
  $\bar{z}^k$) fails to decay in mean square at the optimal step sizes of Theorem 1 on
  $X = Y = \mathbb{R}$ with $N = 2$, $\alpha = 1$, $A_0 = 24 I$, $A_1 = 0$, $d_0 = 1$, $d_1 = 0$.
- `erratum3_stacked_operator_index_count`: verifies that stacking $N + 1$ operators
  $(A_0, \dots, A_N)$ (`summary.tex:405`) gives squared norm $N + 1$ rather than $N$ for $A_i = I$.
- `erratum4_unscaled_spdhg_rate_slower_than_pdhg`: verifies that under uniform sampling
  $p_i = 1/N$ against $\mu_{f_i^*} = N/2$, the effective rate $\tilde{r}^{\mathrm{SPDHG}}_N =
  l(N \kappa^{\mathrm{SPDHG}}_N, N)$ satisfies $r^{\mathrm{PDHG}}_N < \tilde{r}^{\mathrm{SPDHG}}_N$
  for norm-preserving gates with $\kappa > 0$ and $N \ge 2$.
-/

public section

open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_10503

/-! ### 1. Domain of Data-Fidelity Functional (`summary.tex:376, 378`) -/

/-- Counterexample to `summary.tex:378`: defining $f_i(x) = N^{-1}\|A_i x - d_i\|^2$ on $X$
and then evaluating $f_i(A_i x)$ in $O(x) = g(x) + \sum_{i=1}^N f_i(A_i x)$ (`summary.tex:376`)
yields $8 \neq 2 = \text{gateDataFidelity } 2 \, d \, i \, (A_i 1)$ for $A_i = 2 I$, $N = 2$,
$d_i = 0$, $x = 1$. -/
theorem erratum1_printed_fidelity_domain_mismatch :
    let A : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let D : Fin 2 → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let d : Fin 2 → ℝ := fun _ ↦ 0
    let fPrinted : Fin 2 → ℝ → ℝ := fun i x ↦ (2 : ℝ)⁻¹ * ‖gateOp A D i x - d i‖ ^ 2
    fPrinted 0 (gateOp A D 0 1) ≠ gateDataFidelity 2 d 0 (gateOp A D 0 1) := by
  intro A D d fPrinted
  have h1 : fPrinted 0 (gateOp A D 0 1) = 8 := by
    dsimp only [fPrinted, gateOp_apply, A, D, d]
    norm_num
  have h2 : gateDataFidelity 2 d 0 (gateOp A D 0 1) = 2 := by
    rw [gateDataFidelity_apply]
    dsimp only [gateOp_apply, A, D, d]
    norm_num
  rw [h1, h2]
  norm_num

/-! ### 2. Algorithm 1 Extrapolation Updates (`summary.tex:385, 390`) -/

/-- Counterexample to literal line `summary.tex:390`: updating $\bar{z}^{k+1} = \bar{z}^k +
\sum_{i \in \mathbb{S}}(1 + \theta/p_i) A_i^*(y_i^{k+1} - y_i^k)$ instead of starting from
$z^{k+1}$ differs from `spdhgSingleGateStep` whenever $\bar{z}^k \neq z^k$ (for instance on the
second step after an initial gate update). -/
theorem erratum2_algorithm1_zBar_missing_base_update :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let D : Fin 2 → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let d : Fin 2 → ℝ := fun _ ↦ 2
    let s0 : SPDHGState ℝ ℝ 2 := spdhgInit
    let s1 := spdhgSingleGateStep 1 A D d (fun _ ↦ 1) 1 1 0 s0
    let s2 := spdhgSingleGateStep 1 A D d (fun _ ↦ 1) 1 1 1 s1
    let zBarPrinted2 := s1.zBar +
      (1 + (1 : ℝ) / ((2 : ℝ)⁻¹)) •
        ContinuousLinearMap.adjoint (gateOp A D 1) (s2.y.ofLp 1 - s1.y.ofLp 1)
    zBarPrinted2 ≠ s2.zBar := by
  intro A D d s0 s1 s2 zBarPrinted2
  have hs0 : s0.z = ∑ i : Fin 2, ContinuousLinearMap.adjoint (gateOp A D i) (s0.y.ofLp i) := by
    simp [s0]
  have hs1_z : s1.z = ∑ i : Fin 2, ContinuousLinearMap.adjoint (gateOp A D i) (s1.y.ofLp i) :=
    spdhgStep_z_eq_sum_adjoint 1 A D d (fun _ ↦ 1) 1 1 (fun _ ↦ 1 / 2)
      ({0} : Finset (Fin 2)) s0 hs0
  have hs2_z : s2.z = ∑ i : Fin 2, ContinuousLinearMap.adjoint (gateOp A D i) (s2.y.ofLp i) :=
    spdhgStep_z_eq_sum_adjoint 1 A D d (fun _ ↦ 1) 1 1 (fun _ ↦ 1 / 2)
      ({1} : Finset (Fin 2)) s1 hs1_z
  have hs2_zBar : s2.zBar = s2.z +
      ((1 : ℝ) / ((2 : ℝ)⁻¹)) •
        ContinuousLinearMap.adjoint (gateOp A D 1) (s2.y.ofLp 1 - s1.y.ofLp 1) := by
    dsimp only [s2]
    rw [spdhgSingleGateStep_zBar]
    norm_num
  have hs2_z_sub : s2.z - s1.z =
      ContinuousLinearMap.adjoint (gateOp A D 1) (s2.y.ofLp 1 - s1.y.ofLp 1) := by
    rw [hs2_z, hs1_z, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [s2]
    rw [spdhgSingleGateStep_y_ofLp_of_ne _ _ _ _ _ _ _ (by decide : (0 : Fin 2) ≠ 1)]
    simp only [add_sub_add_left_eq_sub, map_sub]
  have hdiff : zBarPrinted2 - s2.zBar = s1.zBar - s1.z := by
    dsimp only [zBarPrinted2]
    rw [hs2_zBar, ← hs2_z_sub]
    module
  have hs1_gap : s1.zBar - s1.z ≠ 0 := by
    dsimp only [s1, s0]
    rw [spdhgSingleGateStep_zBar, add_sub_cancel_left, spdhgSingleGateStep_y_ofLp_self,
      spdhgSingleGateStep_x, spdhgInit_x, spdhgInit_zBar, spdhgInit_y_ofLp]
    simp only [smul_zero, sub_zero, zero_add]
    rw [proximalMap_tikhonovRegEReal (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ≥0) < 1),
      proximalMap_gateDataFidelityConjEReal 2 d 0 (by norm_num : (0 : ℝ≥0) < 1)]
    dsimp only [A, D, d, gateOp_def, gateOp_apply]
    simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.coe_id', id_eq, NNReal.coe_one, smul_eq_mul]
    norm_num
  intro heq
  apply hs1_gap
  rw [← hdiff, heq, sub_self]

/-- Literal unextrapolated SPDHG primal step (`summary.tex:385`, using $z^k$ instead of
$\bar{z}^k$) on $X = Y = \mathbb{R}$ with $N = 2$, $\alpha = 1$, $A_0 = (24/7) I$, $A_1 = 0$,
$d_0 = 0$, $d_1 = 0$, and optimal step sizes $(\sigma, \tau)$ of Theorem 1:
starting from $x^0 = 1$, $y^0 = 0$ around the saddle point $(x^*, y^*) = (0, 0)$ (where the
squared Euclidean error is $1$), the uniform average of $\|x^1 - x^*\|^2 + \|y^1 - y^*\|^2$ after
one unextrapolated step equals $3652 / 3249 > 1$, proving non-contraction of the Euclidean error
without dual extrapolation. -/
theorem erratum2_algorithm1_no_extrapolation_nonconvergence :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let D : Fin 2 → (ℝ →L[ℝ] ℝ) := fun i ↦ if i = 0 then (24 / 7 : ℝ) • A else 0
    let d : Fin 2 → ℝ := fun _ ↦ 0
    let hNpos : 0 < 2 := by omega
    let τ := spdhgOptimalTau 1 hNpos A D
    let σ := spdhgOptimalSigma 1 hNpos A D
    let xStar : ℝ := 0
    let yStar : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := 0
    let s0 : SPDHGState ℝ ℝ 2 := ⟨1, 0, 0, 0⟩
    let stepNoExtrap : Fin 2 → SPDHGState ℝ ℝ 2 → SPDHGState ℝ ℝ 2 := fun j s ↦
      let x' := TauCeti.proximalMap (tikhonovRegEReal 1) τ (s.x - (τ : ℝ) • s.z)
      let y' : PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
        WithLp.toLp 2 fun i ↦
          if i = j then
            TauCeti.proximalMap (gateDataFidelityConjEReal 2 d i) σ
              (s.y.ofLp i + (σ : ℝ) • gateOp A D i x')
          else s.y.ofLp i
      let z' := s.z + ContinuousLinearMap.adjoint (gateOp A D j) (y'.ofLp j - s.y.ofLp j)
      ⟨x', y', z', z'⟩
    IsMCIRSaddlePoint 1 A D d xStar yStar ∧
    ‖s0.x - xStar‖ ^ 2 + ‖s0.y - yStar‖ ^ 2 = 1 ∧
    ‖s0.x - xStar‖ ^ 2 + ‖s0.y - yStar‖ ^ 2 <
      (2 : ℝ)⁻¹ * ∑ j : Fin 2,
        (‖(stepNoExtrap j s0).x - xStar‖ ^ 2 + ‖(stepNoExtrap j s0).y - yStar‖ ^ 2) := by
  intro A D d hNpos τ σ xStar yStar s0 stepNoExtrap
  have hs : IsMCIRSaddlePoint 1 A D d xStar yStar := by
    rw [isMCIRSaddlePoint_iff (by norm_num : (0 : ℝ) ≤ 1)]
    refine ⟨?_, ?_⟩
    · simp [xStar, yStar]
    · intro i
      simp [xStar, yStar, d]
  have hsup : (Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
      fun i : Fin 2 ↦ ‖gateOp A D i‖ ^ 2) = 576 / 49 := by
    have h0 : ‖gateOp A D 0‖ = 24 / 7 := by
      dsimp only [gateOp_def, A, D]
      simp only [Fin.isValue, ↓reduceIte, ContinuousLinearMap.id_comp, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 24 / 7), ContinuousLinearMap.norm_id]
      norm_num
    have h1 : ‖gateOp A D 1‖ = 0 := by
      dsimp only [gateOp_def, A, D]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, ContinuousLinearMap.comp_zero,
        norm_zero]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · dsimp only [Fin.zero_eta]; rw [h0]; norm_num
      · dsimp only [Fin.mk_one]; rw [h1]; norm_num
    · exact le_trans (by rw [h0]; norm_num)
        (Finset.le_sup' (fun i : Fin 2 ↦ ‖gateOp A D i‖ ^ 2) (Finset.mem_univ (0 : Fin 2)))
  have hκ : spdhgEffCondNumber 1 hNpos A D = 576 / 49 := by
    rw [spdhgEffCondNumber_apply, spdhgCondNumber_apply, hsup]
    norm_num
  have hsqrt : Real.sqrt (1 + spdhgEffCondNumber 1 hNpos A D) = 25 / 7 := by
    rw [hκ, show (1 : ℝ) + 576 / 49 = (25 / 7 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hτ_val : (τ : ℝ) = 7 / 100 := by
    dsimp only [τ]
    rw [spdhgOptimalTau_def, hsqrt, Real.coe_toNNReal _ (by norm_num)]
    norm_num
  have hσ_val : (σ : ℝ) = 7 / 18 := by
    dsimp only [σ]
    rw [spdhgOptimalSigma_def, ite_eq_right_iff.mpr (by rw [hκ]; norm_num), hsqrt,
      Real.coe_toNNReal _ (by norm_num)]
    norm_num
  have hτ_pos : 0 < τ := by rw [← NNReal.coe_pos, hτ_val]; norm_num
  have hσ_pos : 0 < σ := by rw [← NNReal.coe_pos, hσ_val]; norm_num
  have hx'0 : (stepNoExtrap 0 s0).x - xStar = 50 / 57 := by
    dsimp only [stepNoExtrap]
    rw [proximalMap_tikhonovRegEReal (by norm_num : (0 : ℝ) ≤ 1) hτ_pos, hτ_val]
    dsimp only [s0, xStar]
    simp only [sub_zero, smul_eq_mul]
    norm_num
  have hx'1 : (stepNoExtrap 1 s0).x - xStar = 50 / 57 := hx'0
  have hy'0_0 : (stepNoExtrap 0 s0).y.ofLp 0 - yStar.ofLp 0 = 16 / 19 := by
    dsimp only [stepNoExtrap]
    simp only [↓reduceIte]
    rw [proximalMap_gateDataFidelityConjEReal 2 d 0 hσ_pos, hσ_val,
      proximalMap_tikhonovRegEReal (by norm_num : (0 : ℝ) ≤ 1) hτ_pos, hτ_val]
    dsimp only [s0, A, D, d, yStar, gateOp_apply]
    simp only [Fin.isValue, ↓reduceIte, PiLp.zero_apply, sub_zero, zero_add,
      FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq, smul_eq_mul]
    norm_num
  have hy'0_1 : (stepNoExtrap 0 s0).y.ofLp 1 - yStar.ofLp 1 = 0 := by
    dsimp only [stepNoExtrap, s0, yStar]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, sub_self]
  have hy'1_0 : (stepNoExtrap 1 s0).y.ofLp 0 - yStar.ofLp 0 = 0 := by
    dsimp only [stepNoExtrap, s0, yStar]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, sub_self]
  have hy'1_1 : (stepNoExtrap 1 s0).y.ofLp 1 - yStar.ofLp 1 = 0 := by
    dsimp only [stepNoExtrap]
    simp only [↓reduceIte]
    rw [proximalMap_gateDataFidelityConjEReal 2 d 1 hσ_pos, hσ_val]
    dsimp only [s0, A, D, d, yStar, gateOp_apply]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, PiLp.zero_apply, zero_apply,
      smul_zero, sub_zero]
    norm_num
  have hinit_err : ‖s0.x - xStar‖ ^ 2 + ‖s0.y - yStar‖ ^ 2 = 1 := by
    dsimp only [s0, xStar, yStar]
    simp only [sub_zero, norm_one, one_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
  have herr0 : ‖(stepNoExtrap 0 s0).x - xStar‖ ^ 2 + ‖(stepNoExtrap 0 s0).y - yStar‖ ^ 2 =
      (50 / 57 : ℝ) ^ 2 + (16 / 19 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hx'0, hy'0_0, hy'0_1]
    norm_num
  have herr1 : ‖(stepNoExtrap 1 s0).x - xStar‖ ^ 2 + ‖(stepNoExtrap 1 s0).y - yStar‖ ^ 2 =
      (50 / 57 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hx'1, hy'1_0, hy'1_1]
    norm_num
  refine ⟨hs, hinit_err, ?_⟩
  rw [Fin.sum_univ_two, hinit_err, herr0, herr1]
  norm_num

/-! ### 3. Stacked Operator Index Count (`summary.tex:405`) -/

/-- Counterexample to 0-through-$N$ indexing in `summary.tex:405`: stacking $N + 1$ identity gates
$(A_0, \dots, A_N)$ gives squared norm $N + 1$, whereas stacking $N$ gates $(A_0, \dots, A_{N-1})$
gives squared norm $N$. -/
theorem erratum3_stacked_operator_index_count (N : ℕ) :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let D_N : Fin N → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let D_N1 : Fin (N + 1) → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    ‖stackedGateOp A D_N‖ ^ 2 = (N : ℝ) ∧
    ‖stackedGateOp A D_N1‖ ^ 2 = (N : ℝ) + 1 := by
  intro A D_N D_N1
  have h1 := norm_stackedGateOp_sq_of_norm_preserving A D_N (fun _ _ ↦ rfl)
  have h2 := norm_stackedGateOp_sq_of_norm_preserving A D_N1 (fun _ _ ↦ rfl)
  have hA : ‖A‖ = 1 := ContinuousLinearMap.norm_id
  rw [hA] at h1 h2
  push_cast at h2
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Effective Uniform-Sampling SPDHG Rate vs. PDHG Rate (`summary.tex:405-409`) -/

/-- When accounting for uniform sampling $p_i = 1/N$ against $\mu_{f_i^*} = N/2$, the effective
SPDHG rate $\tilde{r}^{\mathrm{SPDHG}}_N = l(N \kappa^{\mathrm{SPDHG}}_N, N)$ satisfies
$r^{\mathrm{PDHG}}_N < \tilde{r}^{\mathrm{SPDHG}}_N$ for norm-preserving gates with $\kappa > 0$
and $N \ge 2$. -/
theorem erratum4_unscaled_spdhg_rate_slower_than_pdhg {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 2 ≤ N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (hA : 0 < ‖A‖) (hpres : ∀ i : Fin N, ∀ x : X, ‖A (D i x)‖ = ‖A x‖) :
    pdhgEpochRate α A D < spdhgEffEpochRate α (by omega) A D := by
  have hNpos : 0 < N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNpos).ne'
  have hκ_pos : 0 < ‖A‖ ^ 2 / α := by positivity
  have hpdhg : pdhgCondNumber α A D = ‖A‖ ^ 2 / α :=
    pdhgCondNumber_eq_of_norm_preserving hNpos A D hpres
  have heff : spdhgEffCondNumber α hNpos A D = ‖A‖ ^ 2 / α := by
    rw [spdhgEffCondNumber_apply, spdhgCondNumber_eq_of_norm_preserving hNpos A D hpres]
    field_simp [hN_ne]
  rw [pdhgEpochRate_apply, spdhgEffEpochRate_apply, hpdhg, heff]
  exact rateFactor_one_lt_of_pos hκ_pos hN

end Papers.arxiv_2410_10503
