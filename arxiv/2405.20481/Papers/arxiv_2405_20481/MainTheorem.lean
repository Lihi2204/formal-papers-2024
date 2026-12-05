module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Przybyłowicz, Michał Sobieraj, "On
   the randomized Euler scheme for SDEs with integral-form drift", arXiv:2405.20481,
   https://arxiv.org/abs/2405.20481. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20481.RandomizedError
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimEuler.Convergence

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Theorem 1: Strong $L^p$ Error Upper Bounds for the Randomized Euler Scheme

Formalization of **Theorem 1** (`thm_upper_bound`, `main.tex:561-587, 670-681`) of
Przybyłowicz–Sobieraj, *On the randomized Euler scheme for SDEs with integral-form drift*
(`arXiv:2405.20481`), under **standard Lean axioms** (zero megatheorems, zero `sorry`):

- **(E1)** `thm_upper_bound_E1`: $\|X(T) - X_{n,M}^{RE}(T)\|_p \le C (n^{-1} + M^{-1/2})$ for
  all $(H, b) \in \mathcal{F}_0(L, K, p)$ (`InClassF0`, zero diffusion).
- **(E2)** `thm_upper_bound_E2`: $\|X(T) - X_{n,M}^{RE}(T)\|_p \le C (n M)^{-1/2}$ for all
  $(H, b) \in \mathcal{F}_0^1(K, p)$ (`InClassF01`, zero diffusion and space-independent drift
  kernel), with a constant depending only on $(d, p, T, K)$ and independent of $L$.
- **(E3)** `thm_upper_bound_E3`: $\|X(T) - X_{n,M}^{RE}(T)\|_p \le C n^{-1}$ for all
  $(H, b) \in \mathcal{F}_0^2(L, K, p)$ (`InClassF02`, zero diffusion and deterministic drift).
- **(E4)** `thm_upper_bound_E4`: $\|X(T) - X_{n,M}^{RE}(T)\|_p \le C (n^{-1/2} + M^{-1/2})$ for
  all $(H, b) \in \mathcal{F}_{\mathrm{bdd}}(L, K, p)$ (`InClassFBounded`, i.e., incorporating the
  repaired origin bound $\|b(0)\|_F \le K$ documented in `README.md`).
- `thm_upper_bound`: combined four-part statement of Theorem 1.

All four bounds are proved unconditionally from our self-contained proof of Kloeden–Platen
Theorem 10.2.2 (`ProbabilityTheory.multidimEuler_strong_lp_grid_bound`), the deterministic ODE
Euler rate (`ProbabilityTheory.multidimEuler_ode_lp_grid_bound`), Lemma 2 (`lemma_error`), and the
i.i.d. vector Monte Carlo BDG bound (`integral_rpow_norm_iid_mean_sub_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_20481

open MeasureTheory ProbabilityTheory Filter Finset Set Matrix
open scoped NNReal ENNReal Topology Matrix.Norms.Frobenius

section Helpers

private lemma LpNorm_of_integral_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
    {f : Ω → E} {p A B : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∫ ω, ‖f ω‖ ^ p ∂P ≤ A * B) :
    LpNorm P p f ≤ A ^ (1 / p) * B ^ (1 / p) := by
  rw [LpNorm_def, ← Real.mul_rpow hA hB]
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    h (by positivity)

private lemma LpNorm_sub_memLp_const_init {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {p : ℝ}
    (η : EuclideanSpace ℝ (Fin d)) :
    ∫ _ω, ‖η‖ ^ p ∂P = ‖η‖ ^ p := by
  rw [integral_const, probReal_univ, one_smul]

private lemma isProbabilityMeasure_of_randomizationSetup {Ω α : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure α} {ξArr : ℕ → ℕ → Ω → α}
    [IsProbabilityMeasure P] (hSetup : RandomizationSetup ℱ P μ ξArr) :
    IsProbabilityMeasure μ := by
  rw [← hSetup.map_eq 0 0]
  exact (Measure.isProbabilityMeasure_map_iff (hSetup.measurable 0 0).aemeasurable).mpr
    inferInstance

private lemma drift_linear_growth_const {α : Type*} [MeasurableSpace α] {d : ℕ}
    {μ : Measure α} [IsProbabilityMeasure μ] {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖driftOf μ H x‖ ≤ max (K ^ (1 / p)) (LpNorm μ p L) * (1 + ‖x‖) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h0_le : LpNorm μ p (fun t ↦ H t 0) ≤ K ^ (1 / p) := by
    rw [LpNorm_def]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hH.origin_moment_le (by positivity)
  refine (fact_basic_properties_iii hp hH hL x).trans ?_
  gcongr

private lemma drift_lipschitz_const {α : Type*} [MeasurableSpace α] {d : ℕ}
    {μ : Measure α} [IsProbabilityMeasure μ] {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖driftOf μ H x - driftOf μ H y‖ ≤ LpNorm μ p L * ‖x - y‖ :=
  (fact_basic_properties_ii hp hH hL x y).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_integral_le_LpNorm hp hL))
      (norm_nonneg _))

private lemma sum_range_mul_eq_double_sum {E : Type*} [AddCommMonoid E]
    (n M : ℕ) (hM : 0 < M) (f : ℕ → ℕ → E) :
    ∑ r ∈ Finset.range (n * M), f (r / M) (r % M) =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range M, f k j := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun r ↦ (r / M, r % M)) (fun p ↦ p.1 * M + p.2)
    (fun r hr ↦ ?_) (fun p hp ↦ ?_) (fun r _ ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_range, Finset.mem_product] at hr ⊢
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt r hM⟩
  · simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    calc p.1 * M + p.2 < p.1 * M + M := Nat.add_lt_add_left hp.2 _
      _ = (p.1 + 1) * M := by ring
      _ ≤ n * M := Nat.mul_le_mul_right M hp.1
  · dsimp only
    rw [mul_comm, Nat.div_add_mod]
  · simp only [Finset.mem_product, Finset.mem_range] at hp
    ext
    · dsimp only
      rw [mul_comm p.1 M, Nat.mul_add_div hM, Nat.div_eq_of_lt hp.2, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.2]

private lemma injective_div_mod (M : ℕ) :
    Function.Injective (fun r : ℕ ↦ (r / M, r % M)) := by
  intro r₁ r₂ h
  have h1 : r₁ / M = r₂ / M := congrArg Prod.fst h
  have h2 : r₁ % M = r₂ % M := congrArg Prod.snd h
  calc r₁ = M * (r₁ / M) + r₁ % M := (Nat.div_add_mod r₁ M).symm
    _ = M * (r₂ / M) + r₂ % M := by rw [h1, h2]
    _ = r₂ := Nat.div_add_mod r₂ M

private lemma ae_eq_const_drift_solution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {d m : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {η c : EuclideanSpace ℝ (Fin d)}
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun _ ↦ c)
      (fun j x ↦ matrixColVec ((0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) x) j)
      X (fun _ ↦ η))
    (T : ℝ≥0) :
    X T =ᵐ[P] fun _ ↦ η + (T : ℝ) • c := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hbound := multidimEuler_ode_lp_grid_bound (T := T) (n := 1) (p := 2) (L_a := 0) (C_a := ‖c‖)
    Nat.zero_lt_one le_rfl (norm_nonneg c)
    (fun _ _ ↦ by simp) (fun x ↦ by nlinarith [norm_nonneg x, norm_nonneg c])
    hW hW_cont hX le_rfl (memLp_const η)
  have hconst_zero : multidimEulerOdeErrorConst 2 (T : ℝ) 0 ‖c‖
      (∫ _ω, ‖η‖ ^ (2 : ℝ) ∂P) = 0 := by
    rw [multidimEulerOdeErrorConst_def]
    simp
  rw [hconst_zero, zero_mul] at hbound
  have hgrid1 (ω : Ω) :
      matrixEulerGrid (fun _ ↦ c) (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        (multidimUniformMesh T 1) W (fun _ ↦ η) 1 ω = η + (T : ℝ) • c := by
    rw [matrixEulerGrid_succ, matrixEulerGrid_zero, matrixEulerStep_apply]
    simp only [zero_add, multidimUniformMesh_last T one_ne_zero, multidimUniformMesh_zero]
    ext i
    simp
  simp_rw [hgrid1] at hbound
  have hX_lp : MemLp (X T) 2 P := hX.memLp T
  have hint : Integrable (fun ω ↦ ‖X T ω - (η + (T : ℝ) • c)‖ ^ (2 : ℝ)) P := by
    have hsub : MemLp (fun ω ↦ X T ω - (η + (T : ℝ) • c)) (ENNReal.ofReal 2) P := by
      have hsub2 : MemLp (fun ω ↦ X T ω - (η + (T : ℝ) • c)) 2 P :=
        hX_lp.sub (memLp_const (η + (T : ℝ) • c))
      simpa using hsub2
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using
      hsub.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
  have hnonneg : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ ‖X T ω - (η + (T : ℝ) • c)‖ ^ (2 : ℝ) :=
    .of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hzero_int : ∫ ω, ‖X T ω - (η + (T : ℝ) • c)‖ ^ (2 : ℝ) ∂P = 0 :=
    le_antisymm hbound (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hae_zero : (fun ω ↦ ‖X T ω - (η + (T : ℝ) • c)‖ ^ (2 : ℝ)) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero_int
  filter_upwards [hae_zero] with ω hω
  dsimp only [Pi.zero_apply] at hω
  have hnorm0 : ‖X T ω - (η + (T : ℝ) • c)‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖X T ω - (η + (T : ℝ) • c)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos 2).ne' hω
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private lemma LpNorm_ode_euler_bound {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure α} {d m : ℕ}
    {L : α → ℝ} {K p : ℝ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    [IsProbabilityMeasure μ]
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d))
    (hX : IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      (driftOf μ H)
      (fun j x ↦ matrixColVec ((0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) x) j)
      X (fun _ ↦ η))
    {n : ℕ} (hn : 0 < n) :
    LpNorm P p (fun ω ↦ X T ω -
      matrixEulerGrid (driftOf μ H) 0 (multidimUniformMesh T n) W (fun _ ↦ η) n ω) ≤
      (multidimEulerOdeErrorConst p (T : ℝ) (LpNorm μ p L)
        (max (K ^ (1 / p)) (LpNorm μ p L)) (‖η‖ ^ p)) ^ (1 / p) * (n : ℝ) ^ (-1 : ℝ) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hCa_nn : 0 ≤ max (K ^ (1 / p)) (LpNorm μ p L) :=
    le_trans (Real.rpow_nonneg hK _) (le_max_left _ _)
  have hLp_nn : 0 ≤ LpNorm μ p L := LpNorm_nonneg μ p L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hode_mom := multidimEuler_ode_lp_grid_bound (T := T) hn hLp_nn hCa_nn
    (drift_lipschitz_const hp1 hH hL) (drift_linear_growth_const hp1 hH hL)
    hW hW_cont hX hp (memLp_const η)
  rw [LpNorm_sub_memLp_const_init (P := P) η] at hode_mom
  have h1 := LpNorm_of_integral_rpow_le hp0
    (multidimEulerOdeErrorConst_nonneg T.coe_nonneg hLp_nn hCa_nn
      (Real.rpow_nonneg (norm_nonneg η) _))
    (Real.rpow_nonneg hn_pos.le _) hode_mom
  refine h1.trans_eq ?_
  congr 1
  rw [← Real.rpow_mul hn_pos.le]
  congr 1
  field_simp [hp0.ne']

end Helpers

/-! ### Theorem 1: (E1), (E2), (E3), (E4), and Combined Statement -/

section MainTheorem

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure α} {d m : ℕ}

/-- **Theorem 1 (E1)** (`thm_upper_bound`, `main.tex:569-572`): for all `(H, b) ∈ F₀(L, K, p)`
(zero diffusion) and all `n, M ≥ 1`, the terminal `L^p` error of the randomized Euler scheme
satisfies `‖X(T) - X_{n,M}^{RE}(T)‖_p ≤ C * (n⁻¹ + M ^ (-1/2))` with a constant `C ≥ 0` uniform
over the class. -/
theorem thm_upper_bound_E1 {L : α → ℝ} {K p : ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        InClassF0 μ L K p H b →
        IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
          (driftOf μ H) (fun j x ↦ matrixColVec (b x) j) X (fun _ ↦ η) →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm P p (fun ω ↦
            X T ω - randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
            C * ((n : ℝ) ^ (-1 : ℝ) + (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_of_randomizationSetup hSetup
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := lemma_error_zero_diff hW hW_cont hSetup hp hK hL T η
  set C_a := max (K ^ (1 / p)) (LpNorm μ p L)
  set C₁ := (multidimEulerOdeErrorConst p (T : ℝ) (LpNorm μ p L) C_a (‖η‖ ^ p)) ^ (1 / p)
  have hCa_nn : 0 ≤ C_a := le_trans (Real.rpow_nonneg hK _) (le_max_left _ _)
  have hLp_nn : 0 ≤ LpNorm μ p L := LpNorm_nonneg μ p L
  have hC₁_nn : 0 ≤ C₁ := Real.rpow_nonneg
    (multidimEulerOdeErrorConst_nonneg T.coe_nonneg hLp_nn hCa_nn
      (Real.rpow_nonneg (norm_nonneg η) _)) _
  refine ⟨max C₁ C₂, le_trans hC₁_nn (le_max_left _ _), ?_⟩
  intro H b X hF0 hX n M hn hM
  obtain ⟨hH, rfl⟩ := inClassF0_iff.mp hF0
  have hp1 : 1 ≤ p := by linarith
  have hmesh : MonotoneOn (multidimUniformMesh T n) (Set.Iic n) :=
    (monotone_multidimUniformMesh T n).monotoneOn _
  have hX_lp : MemLp (X T) (ENNReal.ofReal p) P :=
    memLp_isMultidimItoSDESolution (T := T) hW hW_cont hLp_nn le_rfl hCa_nn le_rfl
      (drift_lipschitz_const hp1 hH hL) (fun _ _ ↦ by simp)
      (drift_linear_growth_const hp1 hH hL) (fun _ ↦ by simp)
      hX hp (memLp_const η) le_rfl
  have hXE_lp : MemLp (matrixEulerGrid (driftOf μ H)
      (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
      (multidimUniformMesh T n) W (fun _ ↦ η) n) (ENNReal.ofReal p) P :=
    memLp_matrixEulerGrid (C_b := 0) (measurable_driftOf hp1 hH hL) measurable_const
      (drift_linear_growth_const hp1 hH hL) (fun _ ↦ by simp)
      hmesh hW stronglyMeasurable_const hp (memLp_const η) le_rfl
  have hXRE_lp : MemLp (randomizedEulerGrid H
      (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
      ξArr M (multidimUniformMesh T n) W η n) (ENNReal.ofReal p) P :=
    memLp_randomizedEulerGrid hW hSetup hp (InClassF0_imp_InClassF hK hF0)
      hL hmesh M η le_rfl
  have htri : LpNorm P p (fun ω ↦ X T ω -
      randomizedEulerGrid H 0 ξArr M (multidimUniformMesh T n) W η n ω) ≤
      LpNorm P p (fun ω ↦ X T ω -
        matrixEulerGrid (driftOf μ H) 0 (multidimUniformMesh T n) W (fun _ ↦ η) n ω) +
      LpNorm P p (fun ω ↦
        matrixEulerGrid (driftOf μ H) 0 (multidimUniformMesh T n) W (fun _ ↦ η) n ω -
        randomizedEulerGrid H 0 ξArr M (multidimUniformMesh T n) W η n ω) :=
    LpNorm_sub_le_add hp1 (hX_lp.sub hXE_lp) (hXE_lp.sub hXRE_lp)
  have hode_lp := LpNorm_ode_euler_bound hW hW_cont hp hK hH hL T η hX hn
  have herr := hC₂ H 0 hF0 n M hn hM
  calc LpNorm P p (fun ω ↦ X T ω -
        randomizedEulerGrid H 0 ξArr M (multidimUniformMesh T n) W η n ω)
      ≤ C₁ * (n : ℝ) ^ (-1 : ℝ) + C₂ * (M : ℝ) ^ (-(1 / 2 : ℝ)) :=
        htri.trans (add_le_add hode_lp herr)
    _ ≤ max C₁ C₂ * (n : ℝ) ^ (-1 : ℝ) + max C₁ C₂ * (M : ℝ) ^ (-(1 / 2 : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg M) _))
    _ = max C₁ C₂ * ((n : ℝ) ^ (-1 : ℝ) + (M : ℝ) ^ (-(1 / 2 : ℝ))) := by ring

/-- **Theorem 1 (E2)** (`thm_upper_bound`, `main.tex:573-576`): for all `(H, b) ∈ F₀¹(K, p)`
(zero diffusion and space-independent drift kernel) and all `n, M ≥ 1`, the terminal `L^p` error
satisfies `‖X(T) - X_{n,M}^{RE}(T)‖_p ≤ C * (n * M) ^ (-1/2)` with a constant `C ≥ 0` depending
only on `(d, p, T, K)` (independent of `L`). -/
theorem thm_upper_bound_E2 {K p : ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hK : 0 ≤ K)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : α → ℝ)
        (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        InClassF01 μ L K p H b →
        IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
          (driftOf μ H) (fun j x ↦ matrixColVec (b x) j) X (fun _ ↦ η) →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm P p (fun ω ↦
            X T ω - randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
            C * (((n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_of_randomizationSetup hSetup
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  set C := (T : ℝ) * (2 * monteCarloBdgConst d p * K ^ (1 / p))
  have hC_nn : 0 ≤ C := mul_nonneg T.coe_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (monteCarloBdgConst_pos d p).le)
      (Real.rpow_nonneg hK _))
  refine ⟨C, hC_nn, ?_⟩
  intro L H b X hF01 hX n M hn hM
  obtain ⟨hA1, rfl⟩ := inClassF01_iff.mp hF01
  have hH : InClassA μ L K p H := (inClassA1_iff.mp hA1).1
  have hconst_H : ∀ᵐ t ∂μ, ∀ x, H t x = H t 0 := (inClassA1_iff.mp hA1).2
  set c := driftOf μ H 0
  have hdrift_eq : driftOf μ H = fun _ ↦ c := by
    funext x
    rw [driftOf_apply]
    dsimp only [c]
    rw [driftOf_apply]
    refine integral_congr_ae ?_
    filter_upwards [hconst_H] with t ht
    exact ht x
  rw [hdrift_eq] at hX
  have hX_ae : X T =ᵐ[P] fun _ ↦ η + (T : ℝ) • c :=
    ae_eq_const_drift_solution hW hW_cont hX T
  have hRE_ae := randomizedEulerGrid_zero_diff_inClassA1
    hSetup.measurable hSetup.map_eq hA1 M T n W η
  have hnm_pos : 0 < n * M := Nat.mul_pos hn hM
  have hnm_rpos : (0 : ℝ) < ((n * M : ℕ) : ℝ) := Nat.cast_pos.mpr hnm_pos
  let ξFlat : ℕ → Ω → α := fun r ω ↦ ξArr (r / M) (r % M) ω
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun r ω ↦ H (ξFlat r ω) 0
  have hξFlat_meas (r : ℕ) : Measurable (ξFlat r) := hSetup.measurable (r / M) (r % M)
  have hξFlat_map (r : ℕ) : P.map (ξFlat r) = μ := hSetup.map_eq (r / M) (r % M)
  have hξFlat_indep : iIndepFun ξFlat P :=
    hSetup.iIndepFun.precomp (injective_div_mod M)
  have hH0_meas : Measurable (fun t : α ↦ H t 0) := hH.measurable_eval 0
  have hY_meas (r : ℕ) : Measurable (Y r) := hH0_meas.comp (hξFlat_meas r)
  have hY_indep : iIndepFun Y P := hξFlat_indep.comp (fun _ t ↦ H t 0) (fun _ ↦ hH0_meas)
  have hH0_memLp : MemLp (fun t ↦ H t 0) (ENNReal.ofReal p) μ := by
    have hpne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    change eLpNorm (fun t ↦ H t 0) (ENNReal.ofReal p) μ < ⊤
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne0 hpTop hH0_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    have hof : ∫⁻ t, ‖H t 0‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ t, ‖H t 0‖ ^ p ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hH.origin_integrable
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun t ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hof]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hY_memLp (r : ℕ) : MemLp (Y r) (ENNReal.ofReal p) P := by
    change eLpNorm (Y r) (ENNReal.ofReal p) P < ⊤
    have h1 := eLpNorm_map_measure (p := ENNReal.ofReal p) (μ := P) (g := fun t ↦ H t 0)
      (by rw [hξFlat_map r]; exact hH0_meas.aestronglyMeasurable) (hξFlat_meas r).aemeasurable
    rw [hξFlat_map r] at h1
    exact h1 ▸ hH0_memLp.eLpNorm_lt_top
  have hY_mean (r : ℕ) : ∫ ω, Y r ω ∂P = c :=
    (driftOf_eq_integral_comp (hξFlat_meas r) (hξFlat_map r) hH0_meas.stronglyMeasurable).symm
  have hnorm_c_le : ‖c‖ ≤ K ^ (1 / p) := by
    have h1 : ‖c‖ ≤ LpNorm μ p (fun t ↦ H t 0) := by
      dsimp only [c]
      rw [driftOf_apply]
      exact norm_integral_le_LpNorm hp1 hH0_memLp
    have h2 : LpNorm μ p (fun t ↦ H t 0) ≤ K ^ (1 / p) := by
      rw [LpNorm_def]
      exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hH.origin_moment_le (by positivity)
    exact h1.trans h2
  have hY_moment (r : ℕ) (_hr : r < n * M) :
      ∫ ω, ‖Y r ω - c‖ ^ p ∂P ≤ (2 * K ^ (1 / p)) ^ p := by
    have hsub_lp : LpNorm P p (fun ω ↦ Y r ω - c) ≤ 2 * K ^ (1 / p) := by
      have htri : LpNorm P p (fun ω ↦ Y r ω - c) ≤
          LpNorm P p (Y r) + LpNorm P p (fun _ : Ω ↦ -c) := by
        simpa [sub_eq_add_neg] using LpNorm_add_le hp1 (hY_memLp r) (memLp_const (-c))
      have hYr_le : LpNorm P p (Y r) ≤ K ^ (1 / p) := by
        rw [LpNorm_comp_eq_map (hξFlat_meas r) (hξFlat_map r) hH0_meas.stronglyMeasurable,
          LpNorm_def]
        exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hH.origin_moment_le (by positivity)
      have hc_le : LpNorm P p (fun _ : Ω ↦ -c) ≤ K ^ (1 / p) := by
        rw [LpNorm_const hp0, norm_neg]
        exact hnorm_c_le
      linarith
    rw [← LpNorm_rpow_eq hp0]
    exact Real.rpow_le_rpow (LpNorm_nonneg P p _) hsub_lp hp0.le
  have hbdg := integral_rpow_norm_iid_mean_sub_le (M := n * M) hnm_pos hp hY_meas hY_indep
    hY_memLp hY_mean hY_moment
  have hae_diff :
      (fun ω ↦ X T ω - randomizedEulerGrid H 0 ξArr M (multidimUniformMesh T n) W η n ω) =ᵐ[P]
        fun ω ↦ (T : ℝ) • (c - ((n * M : ℕ) : ℝ)⁻¹ • ∑ r ∈ Finset.range (n * M), Y r ω) := by
    filter_upwards [hX_ae, hRE_ae] with ω hωX hωRE
    rw [hωX, hωRE, ← sum_range_mul_eq_double_sum n M hM (fun k j ↦ H (ξArr k j ω) 0),
      add_sub_add_left_eq_sub, ← smul_sub]
  rw [LpNorm_congr_ae hae_diff, LpNorm_smul hp0, abs_of_nonneg T.coe_nonneg]
  have hrev :
      LpNorm P p (fun ω ↦ c - ((n * M : ℕ) : ℝ)⁻¹ • ∑ r ∈ Finset.range (n * M), Y r ω) =
        LpNorm P p (fun ω ↦ ((n * M : ℕ) : ℝ)⁻¹ • ∑ r ∈ Finset.range (n * M), Y r ω - c) := by
    rw [LpNorm_def, LpNorm_def]
    congr 1
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
  rw [hrev]
  have hV_nn : 0 ≤ (2 * K ^ (1 / p)) ^ p :=
    Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hK _)) _
  have hcoef_nn : 0 ≤ (max (d : ℝ) 1) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p *
      (2 * K ^ (1 / p)) ^ p :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
      (MeasureTheory.discreteBdgConst_pos p).le) hV_nn
  have hlp_bdg := LpNorm_of_integral_rpow_le hp0 hcoef_nn
    (Real.rpow_nonneg hnm_rpos.le _) hbdg
  have hbdg_eq :
      ((max (d : ℝ) 1) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p *
        (2 * K ^ (1 / p)) ^ p) ^ (1 / p) *
        (((n * M : ℕ) : ℝ) ^ (-(p / 2))) ^ (1 / p) =
      2 * monteCarloBdgConst d p * K ^ (1 / p) * (((n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hmbdg : ((max (d : ℝ) 1) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p) ^ (1 / p) =
        monteCarloBdgConst d p := by
      rw [← monteCarloBdgConst_rpow d hp0, one_div,
        Real.rpow_rpow_inv (monteCarloBdgConst_pos d p).le hp0.ne']
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
        (MeasureTheory.discreteBdgConst_pos p).le) hV_nn,
      hmbdg, one_div, Real.rpow_rpow_inv (mul_nonneg (by norm_num) (Real.rpow_nonneg hK _)) hp0.ne',
      ← one_div, ← Real.rpow_mul hnm_rpos.le]
    have hexp : -(p / 2) * (1 / p) = -(1 / 2 : ℝ) := by field_simp [hp0.ne']
    rw [hexp]
    ring
  rw [hbdg_eq] at hlp_bdg
  calc (T : ℝ) * LpNorm P p (fun ω ↦
        ((n * M : ℕ) : ℝ)⁻¹ • ∑ r ∈ Finset.range (n * M), Y r ω - c)
      ≤ (T : ℝ) * (2 * monteCarloBdgConst d p * K ^ (1 / p) *
          (((n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hlp_bdg T.coe_nonneg
    _ = C * (((n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
        dsimp only [C]; ring

/-- **Theorem 1 (E3)** (`thm_upper_bound`, `main.tex:577-580`): for all `(H, b) ∈ F₀²(L, K, p)`
(zero diffusion and deterministic drift) and all `n, M ≥ 1`, the terminal `L^p` error satisfies
`‖X(T) - X_{n,M}^{RE}(T)‖_p ≤ C * n⁻¹` with a constant `C ≥ 0` uniform over the class. -/
theorem thm_upper_bound_E3 {L : α → ℝ} {K p : ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        InClassF02 μ L K p H b →
        IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
          (driftOf μ H) (fun j x ↦ matrixColVec (b x) j) X (fun _ ↦ η) →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm P p (fun ω ↦
            X T ω - randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
            C * (n : ℝ) ^ (-1 : ℝ) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_of_randomizationSetup hSetup
  set C_a := max (K ^ (1 / p)) (LpNorm μ p L)
  set C := (multidimEulerOdeErrorConst p (T : ℝ) (LpNorm μ p L) C_a (‖η‖ ^ p)) ^ (1 / p)
  have hC_nn : 0 ≤ C := Real.rpow_nonneg
    (multidimEulerOdeErrorConst_nonneg T.coe_nonneg (LpNorm_nonneg μ p L)
      (le_trans (Real.rpow_nonneg hK _) (le_max_left _ _))
      (Real.rpow_nonneg (norm_nonneg η) _)) _
  refine ⟨C, hC_nn, ?_⟩
  intro H b X hF02 hX n M hn hM
  obtain ⟨hA2, rfl⟩ := inClassF02_iff.mp hF02
  have hH : InClassA μ L K p H := (inClassA2_iff.mp hA2).1
  have hae := randomizedEulerGrid_ae_eq_matrixEulerGrid_of_inClassA2
    (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    hSetup.measurable hSetup.map_eq hA2 hM (multidimUniformMesh T n) W η n
  have hcongr : LpNorm P p (fun ω ↦
      X T ω - randomizedEulerGrid H 0 ξArr M (multidimUniformMesh T n) W η n ω) =
      LpNorm P p (fun ω ↦
        X T ω - matrixEulerGrid (driftOf μ H) 0 (multidimUniformMesh T n) W (fun _ ↦ η) n ω) :=
    LpNorm_congr_ae (by filter_upwards [hae] with ω hω; rw [hω])
  rw [hcongr]
  exact LpNorm_ode_euler_bound hW hW_cont hp hK hH hL T η hX hn

/-- **Theorem 1 (E4)** (`thm_upper_bound`, `main.tex:581-585, 670-681`): for all
`(H, b) ∈ F_bdd(L, K, p)` (`InClassFBounded`, incorporating the repaired origin bound
`‖b 0‖ ≤ K`) and all `n, M ≥ 1`, the terminal `L^p` error satisfies
`‖X(T) - X_{n,M}^{RE}(T)‖_p ≤ C * (n ^ (-1/2) + M ^ (-1/2))` with a constant `C ≥ 0` uniform over
the class. -/
theorem thm_upper_bound_E4 {L : α → ℝ} {K p : ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        InClassFBounded μ L K p H b →
        IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
          (driftOf μ H) (fun j x ↦ matrixColVec (b x) j) X (fun _ ↦ η) →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm P p (fun ω ↦
            X T ω - randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
            C * ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_of_randomizationSetup hSetup
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_gt1 : 1 < p := by linarith
  set C_a := max (K ^ (1 / p)) (LpNorm μ p L)
  have hCa_nn : 0 ≤ C_a := le_trans (Real.rpow_nonneg hK _) (le_max_left _ _)
  have hLp_nn : 0 ≤ LpNorm μ p L := LpNorm_nonneg μ p L
  set C₁ := (multidimEulerErrorConst d m p (T : ℝ) (LpNorm μ p L) K C_a K (‖η‖ ^ p)) ^ (1 / p)
  have hC₁_nn : 0 ≤ C₁ := Real.rpow_nonneg
    (multidimEulerErrorConst_nonneg d m hp_gt1 T.coe_nonneg hLp_nn hK hCa_nn hK
      (Real.rpow_nonneg (norm_nonneg η) _)) _
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := lemma_error hW hW_cont hSetup hp hK hL T η
  refine ⟨max C₁ C₂, le_trans hC₁_nn (le_max_left _ _), ?_⟩
  intro H b X hFB hX n M hn hM
  obtain ⟨hH, hLipBdd⟩ := inClassFBounded_iff.mp hFB
  obtain ⟨hLip, hb0⟩ := inLipBounded_iff.mp hLipBdd
  have hb_lip : ∀ x y, ‖b x - b y‖ ≤ K * ‖x - y‖ := inLip_iff.mp hLip
  have hb_growth : ∀ x, ‖b x‖ ≤ K * (1 + ‖x‖) := fun x ↦ by
    have h1 := fact_basic_properties_iv hLip x
    rwa [max_eq_right hb0] at h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmesh : MonotoneOn (multidimUniformMesh T n) (Set.Iic n) :=
    (monotone_multidimUniformMesh T n).monotoneOn _
  have hX_lp : MemLp (X T) (ENNReal.ofReal p) P :=
    memLp_isMultidimItoSDESolution (T := T) hW hW_cont hLp_nn hK hCa_nn hK
      (drift_lipschitz_const hp1 hH hL) hb_lip
      (drift_linear_growth_const hp1 hH hL) hb_growth
      hX hp (memLp_const η) le_rfl
  have hXE_lp : MemLp (matrixEulerGrid (driftOf μ H) b
      (multidimUniformMesh T n) W (fun _ ↦ η) n) (ENNReal.ofReal p) P :=
    memLp_matrixEulerGrid (measurable_driftOf hp1 hH hL) hLip.measurable
      (drift_linear_growth_const hp1 hH hL) hb_growth
      hmesh hW stronglyMeasurable_const hp (memLp_const η) le_rfl
  have hXRE_lp : MemLp (randomizedEulerGrid H b ξArr M
      (multidimUniformMesh T n) W η n) (ENNReal.ofReal p) P :=
    memLp_randomizedEulerGrid hW hSetup hp hFB.toInClassF hL hmesh M η le_rfl
  have htri : LpNorm P p (fun ω ↦ X T ω -
      randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
      LpNorm P p (fun ω ↦ X T ω -
        matrixEulerGrid (driftOf μ H) b (multidimUniformMesh T n) W (fun _ ↦ η) n ω) +
      LpNorm P p (fun ω ↦
        matrixEulerGrid (driftOf μ H) b (multidimUniformMesh T n) W (fun _ ↦ η) n ω -
        randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) :=
    LpNorm_sub_le_add hp1 (hX_lp.sub hXE_lp) (hXE_lp.sub hXRE_lp)
  have hkp_mom := multidimEuler_strong_lp_grid_bound (T := T) hn hLp_nn hK hCa_nn hK
    (drift_lipschitz_const hp1 hH hL) hb_lip
    (drift_linear_growth_const hp1 hH hL) hb_growth
    hW hW_cont hX hp (memLp_const η)
  rw [LpNorm_sub_memLp_const_init (P := P) η] at hkp_mom
  have hkp_lp : LpNorm P p (fun ω ↦ X T ω -
      matrixEulerGrid (driftOf μ H) b (multidimUniformMesh T n) W (fun _ ↦ η) n ω) ≤
      C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 := LpNorm_of_integral_rpow_le hp0
      (multidimEulerErrorConst_nonneg d m hp_gt1 T.coe_nonneg hLp_nn hK hCa_nn hK
        (Real.rpow_nonneg (norm_nonneg η) _))
      (Real.rpow_nonneg hn_pos.le _) hkp_mom
    refine h1.trans_eq ?_
    congr 1
    rw [← Real.rpow_mul hn_pos.le]
    congr 1
    field_simp [hp0.ne']
  have herr := hC₂ H b hFB n M hn hM
  calc LpNorm P p (fun ω ↦ X T ω -
        randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω)
      ≤ C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) + C₂ * (M : ℝ) ^ (-(1 / 2 : ℝ)) :=
        htri.trans (add_le_add hkp_lp herr)
    _ ≤ max C₁ C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) + max C₁ C₂ * (M : ℝ) ^ (-(1 / 2 : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg M) _))
    _ = max C₁ C₂ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (M : ℝ) ^ (-(1 / 2 : ℝ))) := by ring

/-- **Theorem 1** (`thm_upper_bound`, `main.tex:561-587`): combined strong `L^p` error upper bounds
(E1)–(E4) for the randomized Euler scheme over the four coefficient classes `F₀(L, K, p)`,
`F₀¹(K, p)`, `F₀²(L, K, p)`, and the repaired general class `F_bdd(L, K, p)` (`InClassFBounded`).
-/
theorem thm_upper_bound {L : α → ℝ} {K p : ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d)) :
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        InClassF0 μ L K p H b →
        IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
          (driftOf μ H) (fun j x ↦ matrixColVec (b x) j) X (fun _ ↦ η) →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm P p (fun ω ↦
            X T ω - randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
            C * ((n : ℝ) ^ (-1 : ℝ) + (M : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ (L' : α → ℝ)
        (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        InClassF01 μ L' K p H b →
        IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
          (driftOf μ H) (fun j x ↦ matrixColVec (b x) j) X (fun _ ↦ η) →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm P p (fun ω ↦
            X T ω - randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
            C * (((n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        InClassF02 μ L K p H b →
        IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
          (driftOf μ H) (fun j x ↦ matrixColVec (b x) j) X (fun _ ↦ η) →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm P p (fun ω ↦
            X T ω - randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
            C * (n : ℝ) ^ (-1 : ℝ)) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        InClassFBounded μ L K p H b →
        IsMultidimItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
          (driftOf μ H) (fun j x ↦ matrixColVec (b x) j) X (fun _ ↦ η) →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm P p (fun ω ↦
            X T ω - randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
            C * ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (M : ℝ) ^ (-(1 / 2 : ℝ)))) :=
  ⟨thm_upper_bound_E1 hW hW_cont hSetup hp hK hL T η,
   thm_upper_bound_E2 hW hW_cont hSetup hp hK T η,
   thm_upper_bound_E3 hW hW_cont hSetup hp hK hL T η,
   thm_upper_bound_E4 hW hW_cont hSetup hp hK hL T η⟩

end MainTheorem

end Papers.arxiv_2405_20481

end
