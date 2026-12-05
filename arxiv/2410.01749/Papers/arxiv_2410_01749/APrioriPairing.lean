module

public import Papers.arxiv_2410_01749.HomotopySystem

/-!
# FBS$\Delta$E A Priori Pairing Identity and Frozen Homotopy Adapters (`arXiv:2410.01749`)

Formalization of the discrete stochastic pairing inequality (`eq:3.171`–`eq:3.16`), Young-inequality
bootstrap, homotopy slice-$L^2$ bounds, and frozen-argument SDE/BSDE adapters supporting Lemma 3.2
in Section 3 of Zhipeng Niu, Qingxin Meng, Xun Li, and Maoning Tang,
*Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.pairing_ineq_of_perturbed`: discrete pairing estimate (`eq:3.16`)
  for two solutions of the perturbed homotopy FBS$\Delta$E (`eq:3.8`).
* `Papers.arxiv_2410_01749.young_close_estimate`: Young-inequality bootstrap closing the
  coupled $L^2$ norm bound.
* `Papers.arxiv_2410_01749.sliceL2_homotopy_dom_sq_le`,
  `Papers.arxiv_2410_01749.sliceL2_homotopy_lip1_sq_le`,
  `Papers.arxiv_2410_01749.sliceL2_homotopy_lip2_sq_le`: slice-$L^2$ step bounds for homotopy
  drivers.
* `Papers.arxiv_2410_01749.frozen_sde_lipschitz`, `Papers.arxiv_2410_01749.frozen_sde_sol`,
  `Papers.arxiv_2410_01749.frozen_bsde_lipschitz`, `Papers.arxiv_2410_01749.frozen_bsde_sol`:
  frozen-parameter SDE and BSDE driver/solution reductions used in Lemma 3.2 (`eq:3.13`–`eq:3.14`).

## Source correspondence & errata

`FBSDE2500801new.tex` (`arXiv:2410.01749`), Section 3 (`lem:3.2`,
`eq:3.13`–`eq:3.16`, lines 800–904). Source discrepancies: None.
-/

public section

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_01749

local notation "Vec" n:max => EuclideanSpace ℝ (Fin n)
local notation "Tri" n:max =>
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Algebraic, Slice-$L^2$, and Adjoint Helpers -/

section Helpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n : ℕ} {ℱ : Filtration (Fin N) mΩ}
  {P : Measure Ω}

/-- Young's inner-product inequality `⟪u, v⟫ ≤ (1 / (4 * ε)) * ‖u‖^2 + ε * ‖v‖^2`. -/
theorem inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (u v : E) :
    inner ℝ u v ≤ (1 / (4 * ε)) * ‖u‖ ^ 2 + ε * ‖v‖ ^ 2 := by
  have h1 : 4 * ε * inner ℝ u v ≤ ‖u‖ ^ 2 + 4 * ε ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [real_inner_le_norm u v, sq_nonneg (‖u‖ - 2 * ε * ‖v‖)]
  exact le_of_mul_le_mul_left (h1.trans_eq (by field_simp [hε.ne'])) (by positivity)

/-- Elementary bound `(a + b)^2 ≤ 2 * (a^2 + b^2)`. -/
private lemma two_mul_add_sq_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- Elementary bound `(a + b + c)^2 ≤ 3 * (a^2 + b^2 + c^2)`. -/
private lemma three_mul_add_sq_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Path norm-squared split separating the terminal slice `Fin.last N` from `castSucc` steps. -/
theorem dx_castSucc_sq_eq (x : AdaptedPathL2 ℱ P (Vec n)) :
    ‖x (Fin.last N)‖ ^ 2 + ∑ k : Fin N, ‖x k.castSucc‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_adaptedPathL2_sq, Fin.sum_univ_castSucc, add_comm]

/-- Path norm-squared split separating the initial slice `0` from `succ` steps. -/
theorem dy_succ_sq_eq (y : AdaptedPathL2 ℱ P (Vec n)) :
    ‖y 0‖ ^ 2 + ∑ k : Fin N, ‖y k.succ‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [norm_adaptedPathL2_sq, Fin.sum_univ_succ]

/-- Slice-$L^2$ squared-norm bound from a two-term a.e. pointwise norm inequality. -/
theorem norm_sliceL2_sq_le_two {k : Fin (N + 1)} {H₀ H₁ H₂ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (u : SliceL2 ℱ P k H₀) (v₁ : SliceL2 ℱ P k H₁) (v₂ : SliceL2 ℱ P k H₂) (c₁ c₂ : ℝ)
    (hae : ∀ᵐ ω ∂P, ‖((u : Lp H₀ 2 P) : Ω → H₀) ω‖ ≤
      c₁ * ‖((v₁ : Lp H₁ 2 P) : Ω → H₁) ω‖ + c₂ * ‖((v₂ : Lp H₂ 2 P) : Ω → H₂) ω‖) :
    ‖u‖ ^ 2 ≤ 2 * c₁ ^ 2 * ‖v₁‖ ^ 2 + 2 * c₂ ^ 2 * ‖v₂‖ ^ 2 := by
  have hi₀ := integrable_sq_of_ae u EventuallyEq.rfl
  have hi₁ := (integrable_sq_of_ae v₁ EventuallyEq.rfl).const_mul (2 * c₁ ^ 2)
  have hi₂ := (integrable_sq_of_ae v₂ EventuallyEq.rfl).const_mul (2 * c₂ ^ 2)
  rw [norm_sliceL2_sq u, norm_sliceL2_sq v₁, norm_sliceL2_sq v₂,
    ← integral_const_mul, ← integral_const_mul, ← integral_add hi₁ hi₂]
  refine integral_mono_ae hi₀ (hi₁.add hi₂) (hae.mono fun ω hω ↦ ?_)
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hω 2).trans (two_mul_add_sq_le _ _)
  simpa only [mul_pow, mul_add, ← mul_assoc] using hsq

/-- Slice-$L^2$ squared-norm bound from a three-term a.e. pointwise norm inequality. -/
theorem norm_sliceL2_sq_le_three {k : Fin (N + 1)} {H₀ H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [NormedAddCommGroup H₃] [NormedSpace ℝ H₃]
    (u : SliceL2 ℱ P k H₀) (v₁ : SliceL2 ℱ P k H₁) (v₂ : SliceL2 ℱ P k H₂)
    (v₃ : SliceL2 ℱ P k H₃) (c₁ c₂ c₃ : ℝ)
    (hae : ∀ᵐ ω ∂P, ‖((u : Lp H₀ 2 P) : Ω → H₀) ω‖ ≤
      c₁ * ‖((v₁ : Lp H₁ 2 P) : Ω → H₁) ω‖ + c₂ * ‖((v₂ : Lp H₂ 2 P) : Ω → H₂) ω‖ +
      c₃ * ‖((v₃ : Lp H₃ 2 P) : Ω → H₃) ω‖) :
    ‖u‖ ^ 2 ≤ 3 * c₁ ^ 2 * ‖v₁‖ ^ 2 + 3 * c₂ ^ 2 * ‖v₂‖ ^ 2 + 3 * c₃ ^ 2 * ‖v₃‖ ^ 2 := by
  have hi₀ := integrable_sq_of_ae u EventuallyEq.rfl
  have hi₁ := (integrable_sq_of_ae v₁ EventuallyEq.rfl).const_mul (3 * c₁ ^ 2)
  have hi₂ := (integrable_sq_of_ae v₂ EventuallyEq.rfl).const_mul (3 * c₂ ^ 2)
  have hi₃ := (integrable_sq_of_ae v₃ EventuallyEq.rfl).const_mul (3 * c₃ ^ 2)
  have hi12 : Integrable (fun ω ↦ 3 * c₁ ^ 2 * ‖((v₁ : Lp H₁ 2 P) : Ω → H₁) ω‖ ^ 2 +
      3 * c₂ ^ 2 * ‖((v₂ : Lp H₂ 2 P) : Ω → H₂) ω‖ ^ 2) P := hi₁.add hi₂
  rw [norm_sliceL2_sq u, norm_sliceL2_sq v₁, norm_sliceL2_sq v₂, norm_sliceL2_sq v₃,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hi₁ hi₂, ← integral_add hi12 hi₃]
  refine integral_mono_ae hi₀ (hi12.add hi₃) (hae.mono fun ω hω ↦ ?_)
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hω 2).trans (three_mul_add_sq_le _ _ _)
  simpa only [mul_pow, mul_add, ← mul_assoc] using hsq

/-- Transpose adjoint identity for `sliceL2EuclMul` on the left inner-product slot. -/
theorem inner_sliceL2EuclMul_transpose_left {l k : ℕ} {j : Fin (N + 1)}
    {M : Ω → Matrix (Fin l) (Fin k) ℝ}
    (hMm : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (hML : MemLp M ∞ P)
    (u : SliceL2 ℱ P j (Vec l)) (v : SliceL2 ℱ P j (Vec k)) :
    inner ℝ (sliceL2EuclMul (aesm_transpose hMm) (memLp_top_transpose hMm hML) u) v =
      inner ℝ u (sliceL2EuclMul hMm hML v) := by
  rw [inner_sliceL2_eq_integral, inner_sliceL2_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [coeFn_sliceL2EuclMul (aesm_transpose hMm) (memLp_top_transpose hMm hML) u,
    coeFn_sliceL2EuclMul hMm hML v] with ω h1 h2
  rw [h1, h2, real_inner_comm, ← inner_euclMul_left, real_inner_comm]

/-- Forward perturbation components bounded by full `PerturbationSpace` norm squared. -/
theorem dp_forward_sq_le (dp : PerturbationSpace ℱ P n) :
    ‖dp.fst‖ ^ 2 + (∑ k : Fin N, ‖dp.snd.snd.snd.fst k‖ ^ 2 +
      ∑ k : Fin N, ‖dp.snd.snd.snd.snd k‖ ^ 2) ≤ ‖dp‖ ^ 2 := by
  rw [norm_perturbationSpace_sq, norm_driverTupleL2_sq]
  have := sq_nonneg ‖dp.snd.fst‖
  have := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ sq_nonneg ‖dp.snd.snd.fst k‖; linarith

/-- Backward perturbation components bounded by full `PerturbationSpace` norm squared. -/
theorem dp_backward_sq_le (dp : PerturbationSpace ℱ P n) :
    ‖dp.snd.fst‖ ^ 2 + ∑ k : Fin N, ‖dp.snd.snd.fst k‖ ^ 2 ≤ ‖dp‖ ^ 2 := by
  rw [norm_perturbationSpace_sq, norm_driverTupleL2_sq]
  have := sq_nonneg ‖dp.fst‖
  have := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ sq_nonneg ‖dp.snd.snd.snd.fst k‖
  have := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ sq_nonneg ‖dp.snd.snd.snd.snd k‖; linarith
end Helpers

/-! ### 2. Discrete Pairing Inequality and Young-Inequality Bootstrap (`eq:3.16`) -/

section Pairing
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m_bar m_tilde m : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

private lemma pairing_lhs [IsProbabilityMeasure P] {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {μ ν α : ℝ} {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    (hα0 : 0 ≤ α)
    (hGm : AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P) (hGL : MemLp G ∞ P)
    (hΛm : ∀ y y_bar, inner ℝ (Λ y - Λ y_bar) (y - y_bar) ≤ -μ * ‖euclMul M (y - y_bar)‖ ^ 2)
    (hΦm : ∀ᵐ ω ∂P, ∀ x x_bar,
      ν * ‖euclMul (G ω) (x - x_bar)‖ ^ 2 ≤ inner ℝ (Φ ω x - Φ ω x_bar) (x - x_bar))
    {x0 x0_bar y0 y0_bar : SliceL2 ℱ P 0 (Vec n)}
    {xN xN_bar yN yN_bar η η_bar : TerminalL2 ℱ P (Vec n)} {ξ ξ_bar : Vec n}
    (hx0 : ((x0 : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
      homotopyΛ μ M Λ α ((y0 : Lp (Vec n) 2 P) ω) + ξ)
    (hx0_bar : ((x0_bar : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
      homotopyΛ μ M Λ α ((y0_bar : Lp (Vec n) 2 P) ω) + ξ_bar)
    (hyN : ((yN : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
      homotopyΦ ν G Φ α ω ((xN : Lp (Vec n) 2 P) ω) + ((η : Lp (Vec n) 2 P) ω))
    (hyN_bar : ((yN_bar : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
      homotopyΦ ν G Φ α ω ((xN_bar : Lp (Vec n) 2 P) ω) + ((η_bar : Lp (Vec n) 2 P) ω)) :
    ν * ‖sliceL2EuclMul hGm hGL (xN - xN_bar)‖ ^ 2 +
      μ * ‖euclMul M (sliceZeroIso ℱ P (y0 - y0_bar))‖ ^ 2 +
      inner ℝ (η - η_bar) (xN - xN_bar) - inner ℝ (ξ - ξ_bar) (sliceZeroIso ℱ P (y0 - y0_bar)) ≤
      inner ℝ (xN - xN_bar) (yN - yN_bar) - inner ℝ (x0 - x0_bar) (y0 - y0_bar) := by
  have hN : ν * ‖sliceL2EuclMul hGm hGL (xN - xN_bar)‖ ^ 2 ≤
      inner ℝ ((yN - yN_bar) - (η - η_bar)) (xN - xN_bar) := by
    rw [norm_sliceL2_sq, ← integral_const_mul, inner_sliceL2_eq_integral]
    refine integral_mono_ae ((integrable_sq_of_ae _ EventuallyEq.rfl).const_mul ν)
      (L2.integrable_inner _ _) ?_
    filter_upwards [hΦm, coeFn_sliceL2EuclMul hGm hGL (xN - xN_bar),
      sliceL2_sub_ae (u₁ := yN - yN_bar) (u₂ := η - η_bar) (sliceL2_sub_ae hyN hyN_bar)
        (sliceL2_sub_ae (u₁ := η) (u₂ := η_bar) EventuallyEq.rfl EventuallyEq.rfl),
      sliceL2_sub_ae (u₁ := xN) (u₂ := xN_bar) EventuallyEq.rfl EventuallyEq.rfl]
      with ω hΦω hGω hsub hdx
    rw [hsub, hGω, show homotopyΦ ν G Φ α ω ((xN : Lp (Vec n) 2 P) ω) + (η : Lp (Vec n) 2 P) ω -
        (homotopyΦ ν G Φ α ω ((xN_bar : Lp (Vec n) 2 P) ω) + (η_bar : Lp (Vec n) 2 P) ω) -
        ((η : Lp (Vec n) 2 P) ω - (η_bar : Lp (Vec n) 2 P) ω) =
        α • (Φ ω ((xN : Lp (Vec n) 2 P) ω) - Φ ω ((xN_bar : Lp (Vec n) 2 P) ω)) +
        ((1 - α) * ν) • euclMul ((G ω)ᵀ * G ω)
          (((xN - xN_bar : TerminalL2 ℱ P (Vec n)) : Lp (Vec n) 2 P) ω) by
      simp only [homotopyΦ_apply, hdx, euclMul_sub_right]; module]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_euclMul_transpose_mul_self]
    have hΦ1 := hΦω ((xN : Lp (Vec n) 2 P) ω) ((xN_bar : Lp (Vec n) 2 P) ω)
    rw [← hdx] at hΦ1; linarith [mul_le_mul_of_nonneg_left hΦ1 hα0]
  let c0 : Vec n := α • (Λ (sliceZeroIso ℱ P y0) - Λ (sliceZeroIso ℱ P y0_bar)) -
    ((1 - α) * μ) • euclMul (Mᵀ * M) (sliceZeroIso ℱ P (y0 - y0_bar)) + (ξ - ξ_bar)
  have hdx0 : x0 - x0_bar = constSliceL2 ℱ P 0 c0 := sliceL2_ext_ae.mpr <| by
    filter_upwards [sliceL2_sub_ae hx0 hx0_bar, coeFn_eq_sliceZeroIso ℱ P y0,
      coeFn_eq_sliceZeroIso ℱ P y0_bar, coeFn_constSliceL2 ℱ P 0 c0] with ω hsub h1 h2 hc
    rw [hsub, h1, h2, hc]; simp only [c0, map_sub, homotopyΛ_apply, euclMul_sub_right]; module
  have h0 : inner ℝ (x0 - x0_bar) (y0 - y0_bar) ≤
      -μ * ‖euclMul M (sliceZeroIso ℱ P (y0 - y0_bar))‖ ^ 2 +
        inner ℝ (ξ - ξ_bar) (sliceZeroIso ℱ P (y0 - y0_bar)) := by
    rw [hdx0, ← sliceZeroIso_symm_apply, ← (sliceZeroIso ℱ P).inner_map_map]
    simp only [LinearIsometryEquiv.apply_symm_apply, c0, inner_add_left, inner_sub_left,
      real_inner_smul_left, inner_euclMul_transpose_mul_self]
    have hΛ1 := hΛm (sliceZeroIso ℱ P y0) (sliceZeroIso ℱ P y0_bar)
    rw [← map_sub, inner_sub_left] at hΛ1; linarith [mul_le_mul_of_nonneg_left hΛ1 hα0]
  rw [inner_sub_left, real_inner_comm (xN - xN_bar) (yN - yN_bar)] at hN; linarith

private lemma pairing_rhs_step [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν α : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C) (hα0 : 0 ≤ α)
    (hAm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P)
    (hAL : ∀ k : Fin N, MemLp (A k) ∞ P)
    (hBm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (B k) P)
    (hBL : ∀ k : Fin N, MemLp (B k) ∞ P)
    (hCm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (C k) P)
    (hCL : ∀ k : Fin N, MemLp (C k) ∞ P)
    {p p_bar : PerturbationSpace ℱ P n} {x x_bar y y_bar : AdaptedPathL2 ℱ P (Vec n)}
    (hx : IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p x y)
    (hx_bar : IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p_bar x_bar y_bar)
    (k : Fin N) :
    let dx := x - x_bar; let dy := y - y_bar; let dp := p - p_bar
    let dy' := bsdeCondExp ℱ P dy k; let dz' := bsdeCondCov ℱ P hw dy k
    inner ℝ (dx k.succ) (dy k.succ) - inner ℝ (dx k.castSucc) (dy k.castSucc) ≤
      -ν * ‖sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)‖ ^ 2 -
      μ * ‖sliceL2EuclMul (hBm k) (hBL k) dy' + sliceL2EuclMul (hCm k) (hCL k) dz'‖ ^ 2 +
      inner ℝ (dp.snd.snd.snd.fst k) dy' + inner ℝ (dp.snd.snd.snd.snd k) dz' +
      inner ℝ (dx k.castSucc) (dp.snd.snd.fst k) := by
  rw [isFBSDECoeff_iff] at hcoeff; rcases hcoeff with ⟨hL, _, _, hgm', hg0', _, _, hgL⟩
  rw [isDominationMonotone_iff] at hdm; rcases hdm with ⟨_, _, _, _, _, _, _, _, _, hgm⟩
  rw [isPerturbedFBSDESolution_iff, isFBSDESolution_iff] at hx hx_bar
  let dxk := (x - x_bar) k.castSucc; let dy' := bsdeCondExp ℱ P (y - y_bar) k
  let dz' := bsdeCondCov ℱ P hw (y - y_bar) k
  let y' := condExpStepL2 ℱ P k (y k.succ); let y'_bar := condExpStepL2 ℱ P k (y_bar k.succ)
  let z' := mdsCondCovStepL2 ℱ P hw k (y k.succ)
  let z'_bar := mdsCondCovStepL2 ℱ P hw k (y_bar k.succ)
  have hf_meas : ∀ a c d, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (f k · a c d) P :=
    fun a c d ↦ (hgm' k a c d).1
  have hb_meas : ∀ a c d, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (b k · a c d) P :=
    fun a c d ↦ (hgm' k a c d).2.1
  have hσ_meas : ∀ a c d, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (σ k · a c d) P :=
    fun a c d ↦ (hgm' k a c d).2.2
  have hf_lip := (hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1
  have hb_lip := (hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1
  have hσ_lip := (hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2
  let fL := tripleLiftSliceL2 (f k) hf_meas (hg0' k).1 hL.le hf_lip
  let bL := tripleLiftSliceL2 (b k) hb_meas (hg0' k).2.1 hL.le hb_lip
  let σL := tripleLiftSliceL2 (σ k) hσ_meas (hg0' k).2.2 hL.le hσ_lip
  let df := fL (x k.castSucc) y' z' - fL (x_bar k.castSucc) y'_bar z'_bar
  let db := bL (x k.castSucc) y' z' - bL (x_bar k.castSucc) y'_bar z'_bar
  let dσ := σL (x k.castSucc) y' z' - σL (x_bar k.castSucc) y'_bar z'_bar
  let Q := sliceL2EuclMul (hBm k) (hBL k) dy' + sliceL2EuclMul (hCm k) (hCL k) dz'
  have hdx_ae : ((dxk : Lp (Vec n) 2 P) : Ω → Vec n) =ᵐ[P] fun ω ↦
      ((x k.castSucc : Lp (Vec n) 2 P) ω) - ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) :=
    sliceL2_sub_ae (u₁ := x k.castSucc) (u₂ := x_bar k.castSucc) EventuallyEq.rfl EventuallyEq.rfl
  have hdy'_eq : dy' = y' - y'_bar := by
    simp only [dy', bsdeCondExp_apply, PiLp.sub_apply, map_sub]; rfl
  have hdz'_eq : dz' = z' - z'_bar := by
    simp only [dz', bsdeCondCov_apply, PiLp.sub_apply, map_sub]; rfl
  have hdy'_ae :=
    hdy'_eq ▸ sliceL2_sub_ae (u₁ := y') (u₂ := y'_bar) EventuallyEq.rfl EventuallyEq.rfl
  have hdz'_ae :=
    hdz'_eq ▸ sliceL2_sub_ae (u₁ := z') (u₂ := z'_bar) EventuallyEq.rfl EventuallyEq.rfl
  have hQ_ae : ((Q : Lp (Vec m) 2 P) : Ω → Vec m) =ᵐ[P] fun ω ↦
      euclMul (B k ω) ((dy' : Lp (Vec n) 2 P) ω) + euclMul (C k ω) ((dz' : Lp (Vec n) 2 P) ω) :=
    sliceL2_add_ae (coeFn_sliceL2EuclMul (hBm k) (hBL k) dy')
      (coeFn_sliceL2EuclMul (hCm k) (hCL k) dz')
  let bS := α • db - ((1 - α) * μ) • sliceL2EuclMul (aesm_transpose (hBm k))
    (memLp_top_transpose (hBm k) (hBL k)) Q + (p - p_bar).snd.snd.snd.fst k
  let σS := α • dσ - ((1 - α) * μ) • sliceL2EuclMul (aesm_transpose (hCm k))
    (memLp_top_transpose (hCm k) (hCL k)) Q + (p - p_bar).snd.snd.snd.snd k
  have hdx1_eq : (x - x_bar) k.succ =
      castSliceL2 ℱ P k.castSucc_le_succ bS + mdsDiffusiveStepL2 ℱ P hw k σS :=
    sliceL2_ext_ae.mpr <| by
      have hq' : ((Q : Lp (Vec m) 2 P) : Ω → Vec m) =ᵐ[P] fun ω ↦
          euclMul (B k ω) ((y' : Lp (Vec n) 2 P) ω - (y'_bar : Lp (Vec n) 2 P) ω) +
          euclMul (C k ω) ((z' : Lp (Vec n) 2 P) ω - (z'_bar : Lp (Vec n) 2 P) ω) := by
        filter_upwards [hQ_ae, hdy'_ae, hdz'_ae] with ω ha h1 h2; rw [ha, h1, h2]
      have hb_ae := sliceL2_add_ae (u₂ := (p - p_bar).snd.snd.snd.fst k) (sliceL2_sub_ae
        (sliceL2_smul_ae α (sliceL2_sub_ae
          (coeFn_tripleLiftSliceL2 (b k) hb_meas (hg0' k).2.1 hL.le hb_lip (x k.castSucc) y' z')
          (coeFn_tripleLiftSliceL2 (b k) hb_meas (hg0' k).2.1 hL.le hb_lip
            (x_bar k.castSucc) y'_bar z'_bar)))
        (sliceL2_smul_ae ((1 - α) * μ) (coeFn_sliceL2EuclMul (aesm_transpose (hBm k))
          (memLp_top_transpose (hBm k) (hBL k)) Q))) EventuallyEq.rfl
      have hσ_ae := sliceL2_add_ae (u₂ := (p - p_bar).snd.snd.snd.snd k) (sliceL2_sub_ae
        (sliceL2_smul_ae α (sliceL2_sub_ae
          (coeFn_tripleLiftSliceL2 (σ k) hσ_meas (hg0' k).2.2 hL.le hσ_lip (x k.castSucc) y' z')
          (coeFn_tripleLiftSliceL2 (σ k) hσ_meas (hg0' k).2.2 hL.le hσ_lip
            (x_bar k.castSucc) y'_bar z'_bar)))
        (sliceL2_smul_ae ((1 - α) * μ) (coeFn_sliceL2EuclMul (aesm_transpose (hCm k))
          (memLp_top_transpose (hCm k) (hCL k)) Q))) EventuallyEq.rfl
      filter_upwards [sliceL2_sub_ae (u₁ := x k.succ) (u₂ := x_bar k.succ) (hx.2.2.1 k)
          (hx_bar.2.2.1 k),
        sliceL2_add_ae (u₁ := castSliceL2 ℱ P k.castSucc_le_succ bS) EventuallyEq.rfl
          (coeFn_mdsDiffusiveStepL2 ℱ P hw k σS),
        hb_ae, hσ_ae, hq', sliceL2_sub_ae (u₁ := p.snd.snd.snd.fst k)
          (u₂ := p_bar.snd.snd.snd.fst k) EventuallyEq.rfl EventuallyEq.rfl,
        sliceL2_sub_ae (u₁ := p.snd.snd.snd.snd k) (u₂ := p_bar.snd.snd.snd.snd k)
          EventuallyEq.rfl EventuallyEq.rfl,
        coeFn_condExpStepL2 ℱ P k (y k.succ), coeFn_condExpStepL2 ℱ P k (y_bar k.succ),
        coeFn_mdsCondCovStepL2 ℱ P hw k (y k.succ), coeFn_mdsCondCovStepL2 ℱ P hw k (y_bar k.succ)]
        with ω hsub hsum h1 h2 hq hp3 hp4 cy cyb cz czb
      rw [PiLp.sub_apply] at ⊢; rw [hsub, hsum, coe_castSliceL2, h1, h2, hq, ← cy, ← cyb,
        ← cz, ← czb, show (p - p_bar).snd.snd.snd.fst k = p.snd.snd.snd.fst k -
          p_bar.snd.snd.snd.fst k from rfl, show (p - p_bar).snd.snd.snd.snd k =
          p.snd.snd.snd.snd k - p_bar.snd.snd.snd.snd k from rfl, hp3, hp4]
      simp only [homotopyB_apply, homotopySigma_apply, smul_sub, smul_add, euclMul_add_right,
        euclMul_sub_right]; module
  have hsucc : inner ℝ ((x - x_bar) k.succ) ((y - y_bar) k.succ) =
      α * (inner ℝ db dy' + inner ℝ dσ dz') - ((1 - α) * μ) * ‖Q‖ ^ 2 +
      inner ℝ ((p - p_bar).snd.snd.snd.fst k) dy' +
      inner ℝ ((p - p_bar).snd.snd.snd.snd k) dz' := by
    rw [hdx1_eq, inner_add_left, inner_castSliceL2_left, inner_mdsDiffusiveStepL2_left]
    simp only [bS, σS, inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_sliceL2EuclMul_transpose_left (hBm k) (hBL k),
      inner_sliceL2EuclMul_transpose_left (hCm k) (hCL k)]
    rw [← bsdeCondExp_apply, ← bsdeCondCov_apply]
    have hq_sq : ((1 - α) * μ) * inner ℝ Q (sliceL2EuclMul (hBm k) (hBL k) dy') +
        ((1 - α) * μ) * inner ℝ Q (sliceL2EuclMul (hCm k) (hCL k) dz') =
        ((1 - α) * μ) * ‖Q‖ ^ 2 := by
      rw [← mul_add, ← inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  have hdyk_eq : (y - y_bar) k.castSucc = -(α • df - ((1 - α) * ν) • sliceL2EuclMul
      (aesm_transpose (hAm k)) (memLp_top_transpose (hAm k) (hAL k))
        (sliceL2EuclMul (hAm k) (hAL k) dxk) + (p - p_bar).snd.snd.fst k) :=
    sliceL2_ext_ae.mpr <| by
      have hrhs := sliceL2_neg_ae (sliceL2_add_ae (u₂ := (p - p_bar).snd.snd.fst k) (sliceL2_sub_ae
        (sliceL2_smul_ae α (sliceL2_sub_ae
          (coeFn_tripleLiftSliceL2 (f k) hf_meas (hg0' k).1 hL.le hf_lip (x k.castSucc) y' z')
          (coeFn_tripleLiftSliceL2 (f k) hf_meas (hg0' k).1 hL.le hf_lip
            (x_bar k.castSucc) y'_bar z'_bar)))
        (sliceL2_smul_ae ((1 - α) * ν) (coeFn_sliceL2EuclMul (aesm_transpose (hAm k))
          (memLp_top_transpose (hAm k) (hAL k)) (sliceL2EuclMul (hAm k) (hAL k) dxk))))
        EventuallyEq.rfl)
      filter_upwards [sliceL2_sub_ae (u₁ := y k.castSucc) (u₂ := y_bar k.castSucc) (hx.2.2.2 k)
          (hx_bar.2.2.2 k), hrhs, coeFn_sliceL2EuclMul (hAm k) (hAL k) dxk, hdx_ae,
        sliceL2_sub_ae (u₁ := p.snd.snd.fst k) (u₂ := p_bar.snd.snd.fst k)
          EventuallyEq.rfl EventuallyEq.rfl,
        coeFn_condExpStepL2 ℱ P k (y k.succ), coeFn_condExpStepL2 ℱ P k (y_bar k.succ),
        coeFn_mdsCondCovStepL2 ℱ P hw k (y k.succ), coeFn_mdsCondCovStepL2 ℱ P hw k (y_bar k.succ)]
        with ω hsub h1 hAω hdxω hp2 cy cyb cz czb
      rw [PiLp.sub_apply] at ⊢; rw [hsub, h1, hAω, hdxω, ← cy, ← cyb, ← cz, ← czb,
        show (p - p_bar).snd.snd.fst k = p.snd.snd.fst k - p_bar.snd.snd.fst k from rfl, hp2]
      simp only [homotopyF_apply, euclMul_mul, euclMul_sub_right]; module
  have hcur : inner ℝ dxk ((y - y_bar) k.castSucc) = -α * inner ℝ df dxk +
      ((1 - α) * ν) * ‖sliceL2EuclMul (hAm k) (hAL k) dxk‖ ^ 2 -
      inner ℝ dxk ((p - p_bar).snd.snd.fst k) := by
    rw [hdyk_eq, inner_neg_right, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, ← inner_sliceL2EuclMul_left (hAm k) (hAL k),
      real_inner_self_eq_norm_sq, real_inner_comm dxk df]; ring
  have hmono : inner ℝ df dxk + inner ℝ db dy' + inner ℝ dσ dz' ≤
      -ν * ‖sliceL2EuclMul (hAm k) (hAL k) dxk‖ ^ 2 - μ * ‖Q‖ ^ 2 := by
    have hi1 := L2.integrable_inner (𝕜 := ℝ) (df : Lp (Vec n) 2 P) (dxk : Lp (Vec n) 2 P)
    have hi2 := L2.integrable_inner (𝕜 := ℝ) (db : Lp (Vec n) 2 P) (dy' : Lp (Vec n) 2 P)
    have hi3 := L2.integrable_inner (𝕜 := ℝ) (dσ : Lp (Vec n) 2 P) (dz' : Lp (Vec n) 2 P)
    have hi12 : Integrable (fun ω ↦
        inner ℝ ((df : Lp (Vec n) 2 P) ω) ((dxk : Lp (Vec n) 2 P) ω) +
        inner ℝ ((db : Lp (Vec n) 2 P) ω) ((dy' : Lp (Vec n) 2 P) ω)) P := hi1.add hi2
    have hiA := (integrable_sq_of_ae (sliceL2EuclMul (hAm k) (hAL k) dxk)
      EventuallyEq.rfl).const_mul (-ν)
    have hiQ := (integrable_sq_of_ae Q EventuallyEq.rfl).const_mul μ
    rw [inner_sliceL2_eq_integral, inner_sliceL2_eq_integral, inner_sliceL2_eq_integral,
      ← integral_add hi1 hi2, ← integral_add hi12 hi3, norm_sliceL2_sq, norm_sliceL2_sq,
      ← integral_const_mul, ← integral_const_mul, ← integral_sub hiA hiQ]
    refine integral_mono_ae (hi12.add hi3) (hiA.sub hiQ) ?_
    filter_upwards [hgm k,
      sliceL2_sub_ae
        (coeFn_tripleLiftSliceL2 (f k) hf_meas (hg0' k).1 hL.le hf_lip (x k.castSucc) y' z')
        (coeFn_tripleLiftSliceL2 (f k) hf_meas (hg0' k).1 hL.le hf_lip
          (x_bar k.castSucc) y'_bar z'_bar),
      sliceL2_sub_ae
        (coeFn_tripleLiftSliceL2 (b k) hb_meas (hg0' k).2.1 hL.le hb_lip (x k.castSucc) y' z')
        (coeFn_tripleLiftSliceL2 (b k) hb_meas (hg0' k).2.1 hL.le hb_lip
          (x_bar k.castSucc) y'_bar z'_bar),
      sliceL2_sub_ae
        (coeFn_tripleLiftSliceL2 (σ k) hσ_meas (hg0' k).2.2 hL.le hσ_lip (x k.castSucc) y' z')
        (coeFn_tripleLiftSliceL2 (σ k) hσ_meas (hg0' k).2.2 hL.le hσ_lip
          (x_bar k.castSucc) y'_bar z'_bar),
      hdx_ae, hdy'_ae, hdz'_ae, coeFn_sliceL2EuclMul (hAm k) (hAL k) dxk, hQ_ae]
      with ω hω hfω hbω hσω hxω hyω hzω hAω hQω
    have h1 := hω
      ((x k.castSucc : Lp (Vec n) 2 P) ω, (y' : Lp (Vec n) 2 P) ω, (z' : Lp (Vec n) 2 P) ω)
      ((x_bar k.castSucc : Lp (Vec n) 2 P) ω, (y'_bar : Lp (Vec n) 2 P) ω,
        (z'_bar : Lp (Vec n) 2 P) ω)
    rw [driverInner_def] at h1; rw [hfω, hbω, hσω, hAω, hQω, hxω, hyω, hzω]
    simpa only [Prod.fst_sub, Prod.snd_sub] using h1
  dsimp only; linarith [mul_le_mul_of_nonneg_left hmono hα0]

/-- Discrete pairing inequality (`eq:3.16`) for two solutions of the perturbed homotopy
FBS$\Delta$E (`eq:3.8`). -/
theorem pairing_ineq_of_perturbed [IsProbabilityMeasure P]
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C)
    {α : ℝ} (hα0 : 0 ≤ α) {p p_bar : PerturbationSpace ℱ P n}
    {z z_bar : CoupledPathL2 ℱ P n}
    (hz : IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p z.fst z.snd)
    (hz_bar : IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p_bar z_bar.fst z_bar.snd)
    (hGm : AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P) (hGL : MemLp G ∞ P)
    (hAm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P)
    (hAL : ∀ k : Fin N, MemLp (A k) ∞ P)
    (hBm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (B k) P)
    (hBL : ∀ k : Fin N, MemLp (B k) ∞ P)
    (hCm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (C k) P)
    (hCL : ∀ k : Fin N, MemLp (C k) ∞ P) :
    let dx := z.fst - z_bar.fst; let dy := z.snd - z_bar.snd; let dp := p - p_bar
    let dy' := fun k ↦ bsdeCondExp ℱ P dy k; let dz' := fun k ↦ bsdeCondCov ℱ P hw dy k
    ν * ‖sliceL2EuclMul hGm hGL (dx (Fin.last N))‖ ^ 2 +
      μ * ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ ^ 2 +
      ν * ∑ k : Fin N, ‖sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)‖ ^ 2 +
      μ * ∑ k : Fin N, ‖sliceL2EuclMul (hBm k) (hBL k) (dy' k) +
        sliceL2EuclMul (hCm k) (hCL k) (dz' k)‖ ^ 2 ≤
      -inner ℝ dp.snd.fst (dx (Fin.last N)) + inner ℝ dp.fst (sliceZeroIso ℱ P (dy 0)) +
      ∑ k : Fin N, (inner ℝ (dp.snd.snd.snd.fst k) (dy' k) +
        inner ℝ (dp.snd.snd.snd.snd k) (dz' k) + inner ℝ (dx k.castSucc) (dp.snd.snd.fst k)) := by
  intro dx dy dp dy' dz'
  have hdm' := hdm; rw [isDominationMonotone_iff] at hdm
  rcases hdm with ⟨_, _, _, _, _, _, _, hΛm, hΦm, _⟩
  have hx := hz; rw [isPerturbedFBSDESolution_iff, isFBSDESolution_iff] at hx
  have hx_bar := hz_bar; rw [isPerturbedFBSDESolution_iff, isFBSDESolution_iff] at hx_bar
  have hLhs := pairing_lhs hα0 hGm hGL hΛm hΦm hx.1 hx_bar.1 hx.2.1 hx_bar.2.1
  have hRhs : inner ℝ (dx (Fin.last N)) (dy (Fin.last N)) - inner ℝ (dx 0) (dy 0) ≤
      ∑ k : Fin N, (-ν * ‖sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)‖ ^ 2 -
        μ * ‖sliceL2EuclMul (hBm k) (hBL k) (dy' k) +
          sliceL2EuclMul (hCm k) (hCL k) (dz' k)‖ ^ 2 +
        inner ℝ (dp.snd.snd.snd.fst k) (dy' k) + inner ℝ (dp.snd.snd.snd.snd k) (dz' k) +
        inner ℝ (dx k.castSucc) (dp.snd.snd.fst k)) := by
    rw [inner_adaptedPathL2_last_sub_zero dx dy]
    exact Finset.sum_le_sum fun k _ ↦
      pairing_rhs_step hw hcoeff hdm' hα0 hAm hAL hBm hBL hCm hCL hz hz_bar k
  have hcomb := hLhs.trans hRhs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcomb
  simp only [dx, dy, dp, dy', dz', WithLp.sub_fst, WithLp.sub_snd, PiLp.sub_apply,
    Finset.sum_add_distrib] at hcomb ⊢
  linarith

private lemma rhs_young_bound [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {ε : ℝ} (hε : 0 < ε) (dp : PerturbationSpace ℱ P n)
    (dx dy : AdaptedPathL2 ℱ P (Vec n)) :
    -inner ℝ dp.snd.fst (dx (Fin.last N)) + inner ℝ dp.fst (sliceZeroIso ℱ P (dy 0)) +
      ∑ k : Fin N, (inner ℝ (dp.snd.snd.snd.fst k) (bsdeCondExp ℱ P dy k) +
        inner ℝ (dp.snd.snd.snd.snd k) (bsdeCondCov ℱ P hw dy k) +
        inner ℝ (dx k.castSucc) (dp.snd.snd.fst k)) ≤
      (1 / (4 * ε)) * ‖dp‖ ^ 2 + 2 * ε * (‖dx‖ ^ 2 + ‖dy‖ ^ 2) := by
  have hN : -inner ℝ dp.snd.fst (dx (Fin.last N)) ≤
      (1 / (4 * ε)) * ‖dp.snd.fst‖ ^ 2 + ε * ‖dx (Fin.last N)‖ ^ 2 := by
    rw [← inner_neg_left]; simpa [norm_neg] using inner_le_young hε (-dp.snd.fst) (dx (Fin.last N))
  have h0 : inner ℝ dp.fst (sliceZeroIso ℱ P (dy 0)) ≤
      (1 / (4 * ε)) * ‖dp.fst‖ ^ 2 + ε * ‖dy 0‖ ^ 2 := by
    have h := inner_le_young hε dp.fst (sliceZeroIso ℱ P (dy 0))
    rwa [LinearIsometryEquiv.norm_map] at h
  have hk : ∀ k : Fin N, inner ℝ (dp.snd.snd.snd.fst k) (bsdeCondExp ℱ P dy k) +
        inner ℝ (dp.snd.snd.snd.snd k) (bsdeCondCov ℱ P hw dy k) +
        inner ℝ (dx k.castSucc) (dp.snd.snd.fst k) ≤
      (1 / (4 * ε)) * (‖dp.snd.snd.fst k‖ ^ 2 + ‖dp.snd.snd.snd.fst k‖ ^ 2 +
        ‖dp.snd.snd.snd.snd k‖ ^ 2) + ε * ‖dx k.castSucc‖ ^ 2 + 2 * ε * ‖dy k.succ‖ ^ 2 :=
    fun k ↦ by
      have h1 := inner_le_young hε (dp.snd.snd.snd.fst k) (bsdeCondExp ℱ P dy k)
      have h2 := inner_le_young hε (dp.snd.snd.snd.snd k) (bsdeCondCov ℱ P hw dy k)
      have h3 : inner ℝ (dx k.castSucc) (dp.snd.snd.fst k) ≤
          (1 / (4 * ε)) * ‖dp.snd.snd.fst k‖ ^ 2 + ε * ‖dx k.castSucc‖ ^ 2 := by
        rw [real_inner_comm]; exact inner_le_young hε (dp.snd.snd.fst k) (dx k.castSucc)
      have hce : ‖bsdeCondExp ℱ P dy k‖ ^ 2 ≤ ‖dy k.succ‖ ^ 2 := by
        rw [bsdeCondExp_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_condExpStepL2_le ℱ P k (dy k.succ)) 2
      have hcov : ‖bsdeCondCov ℱ P hw dy k‖ ^ 2 ≤ ‖dy k.succ‖ ^ 2 := by
        rw [bsdeCondCov_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_mdsCondCovStepL2_le ℱ P hw k (dy k.succ)) 2
      nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hk k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h1 : ε * ‖dx (Fin.last N)‖ ^ 2 + ε * ‖dy 0‖ ^ 2 + ε * ∑ k : Fin N, ‖dx k.castSucc‖ ^ 2 +
      2 * ε * ∑ k : Fin N, ‖dy k.succ‖ ^ 2 ≤ 2 * ε * (‖dx‖ ^ 2 + ‖dy‖ ^ 2) := by
    have hnn : 0 ≤ ‖dx (Fin.last N)‖ ^ 2 + ‖dy 0‖ ^ 2 + ∑ k : Fin N, ‖dx k.castSucc‖ ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc _ ≤ 2 * ε * (‖dx (Fin.last N)‖ ^ 2 + ∑ k : Fin N, ‖dx k.castSucc‖ ^ 2 +
          (‖dy 0‖ ^ 2 + ∑ k : Fin N, ‖dy k.succ‖ ^ 2)) := by nlinarith [mul_nonneg hε.le hnn]
      _ = 2 * ε * (‖dx‖ ^ 2 + ‖dy‖ ^ 2) := by rw [dx_castSucc_sq_eq, dy_succ_sq_eq]
  have h2 : (1 / (4 * ε)) * (‖dp.snd.fst‖ ^ 2 + ‖dp.fst‖ ^ 2 +
        (∑ k : Fin N, ‖dp.snd.snd.fst k‖ ^ 2 + ∑ k : Fin N, ‖dp.snd.snd.snd.fst k‖ ^ 2 +
          ∑ k : Fin N, ‖dp.snd.snd.snd.snd k‖ ^ 2)) = (1 / (4 * ε)) * ‖dp‖ ^ 2 := by
    rw [norm_perturbationSpace_sq, norm_driverTupleL2_sq]; ring
  simp only [Finset.sum_add_distrib]; nlinarith

/-- Young-inequality bootstrap closing the coupled path norm estimate from the pairing bound. -/
theorem young_close_estimate [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {s C₁ C₂ E : ℝ} (hs : 0 < s) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (dp : PerturbationSpace ℱ P n) (dx dy : AdaptedPathL2 ℱ P (Vec n))
    (hcomb : ‖dx‖ ^ 2 + ‖dy‖ ^ 2 ≤ C₁ * ‖dp‖ ^ 2 + C₂ * E)
    (hpair : s * E ≤ -inner ℝ dp.snd.fst (dx (Fin.last N)) +
      inner ℝ dp.fst (sliceZeroIso ℱ P (dy 0)) +
      ∑ k : Fin N, (inner ℝ (dp.snd.snd.snd.fst k) (bsdeCondExp ℱ P dy k) +
        inner ℝ (dp.snd.snd.snd.snd k) (bsdeCondCov ℱ P hw dy k) +
        inner ℝ (dx k.castSucc) (dp.snd.snd.fst k))) :
    let K0 := C₁ + C₂ / s; ‖dx‖ ^ 2 + ‖dy‖ ^ 2 ≤ 2 * K0 * (1 + K0) * ‖dp‖ ^ 2 := by
  intro K0; have hK0 : 0 < K0 := by positivity
  have hy := hpair.trans (rhs_young_bound hw (ε := 1 / (4 * K0)) (by positivity) dp dx dy)
  have hmul := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ C₂ / s)
  rw [show (C₂ / s) * (s * E) = C₂ * E by field_simp [hs.ne'],
    show 1 / (4 * (1 / (4 * K0))) = K0 by field_simp [hK0.ne'], mul_add, ← mul_assoc] at hmul
  have h3 : (C₂ / s) * (2 * (1 / (4 * K0))) * (‖dx‖ ^ 2 + ‖dy‖ ^ 2) ≤
      (1 / 2 : ℝ) * (‖dx‖ ^ 2 + ‖dy‖ ^ 2) := by
    have hc : C₂ / s ≤ K0 := by simp only [K0]; linarith
    have hnn : 0 ≤ ‖dx‖ ^ 2 + ‖dy‖ ^ 2 := by positivity
    calc _ ≤ K0 * (2 * (1 / (4 * K0))) * (‖dx‖ ^ 2 + ‖dy‖ ^ 2) := by gcongr
      _ = (1 / 2 : ℝ) * (‖dx‖ ^ 2 + ‖dy‖ ^ 2) := by field_simp [hK0.ne']; norm_num
  have hK : C₁ + (C₂ / s) * K0 ≤ K0 * (1 + K0) := by
    have hc1 : C₁ ≤ K0 := by simp only [K0]; linarith [show 0 ≤ C₂ / s by positivity]
    have hc2 : C₂ / s ≤ K0 := by simp only [K0]; linarith
    nlinarith [sq_nonneg K0]
  have hdp : 0 ≤ ‖dp‖ ^ 2 := sq_nonneg _; linarith [mul_le_mul_of_nonneg_right hK hdp]
end Pairing

/-! ### 3. Homotopy Slice Bounds and Frozen SDE/BSDE Adapters -/

section FrozenAdapters
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m_bar m_tilde m : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

/-- Pointwise norm bound for dominated homotopy combinations. -/
theorem homotopy_dom_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α μ C qnorm : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hμ : 0 < μ)
    {d v p : E} (hd : μ * ‖d‖ ≤ qnorm) (hv : ‖v‖ ≤ C * qnorm) :
    ‖α • d + ((1 - α) * μ) • v + p‖ ≤ (1 / μ + μ * C) * qnorm + ‖p‖ := by
  have h1 : ‖α • d‖ ≤ (1 / μ) * qnorm := by
    rw [norm_smul, Real.norm_of_nonneg hα0]
    exact (mul_le_mul_of_nonneg_right hα1 (norm_nonneg _)).trans
      (by rw [one_mul, one_div, inv_mul_eq_div, le_div_iff₀' hμ]; exact hd)
  have h2 : ‖((1 - α) * μ) • v‖ ≤ (μ * C) * qnorm := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) hμ.le)]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hμ.le (by linarith))
      (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left hv hμ.le).trans_eq (by ring))
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- Pointwise norm bound for Lipschitz homotopy combinations. -/
theorem homotopy_lip_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α r : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {d p : E} (hd : ‖d‖ ≤ r) :
    ‖α • d + p‖ ≤ r + ‖p‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, Real.norm_of_nonneg hα0]
  exact (mul_le_mul_of_nonneg_left hd hα0).trans
    (mul_le_of_le_one_left ((norm_nonneg d).trans hd) hα1)

/-- Slice-$L^2$ squared-norm bound for dominated homotopy expressions. -/
theorem sliceL2_homotopy_dom_sq_le {j : Fin (N + 1)} {l : ℕ} {α c CD : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hc : 0 < c) (s : ℝ) (hs : |s| ≤ 1) {D : Ω → Matrix (Fin l) (Fin n) ℝ}
    (d : Ω → Vec n) (u p_u : SliceL2 ℱ P j (Vec n)) (Q_u : SliceL2 ℱ P j (Vec l))
    (hd : ∀ᵐ ω ∂P, c * ‖d ω‖ ≤ ‖((Q_u : Lp (Vec l) 2 P) : Ω → Vec l) ω‖)
    (hD : ∀ᵐ ω ∂P, matrixFrobeniusNorm (D ω) ≤ CD)
    (hu : ∀ᵐ ω ∂P, ((u : Lp (Vec n) 2 P) : Ω → Vec n) ω = α • d ω +
      ((1 - α) * c) • (s • euclMul (D ω)ᵀ (((Q_u : Lp (Vec l) 2 P) : Ω → Vec l) ω)) +
      ((p_u : Lp (Vec n) 2 P) : Ω → Vec n) ω) :
    ‖u‖ ^ 2 ≤ 2 * (1 / c + c * CD) ^ 2 * ‖Q_u‖ ^ 2 + 2 * ‖p_u‖ ^ 2 := by
  refine (norm_sliceL2_sq_le_two u Q_u p_u (1 / c + c * CD) 1 ?_).trans_eq
    (by simp only [one_pow, mul_one])
  filter_upwards [hd, hD, hu] with ω hdω hDω huω
  rw [huω, one_mul]; refine homotopy_dom_norm_le hα0 hα1 hc hdω ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := (norm_euclMul_transpose_le (D ω) (((Q_u : Lp (Vec l) 2 P) : Ω → Vec l) ω)).trans
    (mul_le_mul_of_nonneg_right hDω (norm_nonneg _))
  exact (mul_le_mul hs h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Slice-$L^2$ squared-norm bound for single-argument Lipschitz homotopy expressions. -/
theorem sliceL2_homotopy_lip1_sq_le {j : Fin (N + 1)} {α L : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (d : Ω → Vec n) (u v p_u : SliceL2 ℱ P j (Vec n))
    (hd : ∀ᵐ ω ∂P, ‖d ω‖ ≤ L * ‖((v : Lp (Vec n) 2 P) : Ω → Vec n) ω‖)
    (hu : ∀ᵐ ω ∂P, ((u : Lp (Vec n) 2 P) : Ω → Vec n) ω =
      α • d ω + ((p_u : Lp (Vec n) 2 P) : Ω → Vec n) ω) :
    ‖u‖ ^ 2 ≤ 2 * L ^ 2 * ‖v‖ ^ 2 + 2 * ‖p_u‖ ^ 2 := by
  refine (norm_sliceL2_sq_le_two u v p_u L 1 ?_).trans_eq (by simp only [one_pow, mul_one])
  filter_upwards [hd, hu] with ω hdω huω; rw [huω, one_mul]; exact homotopy_lip_norm_le hα0 hα1 hdω

/-- Slice-$L^2$ squared-norm bound for two-argument Lipschitz homotopy expressions. -/
theorem sliceL2_homotopy_lip2_sq_le {j : Fin (N + 1)} {α L : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (d : Ω → Vec n) (u v₁ v₂ p_u : SliceL2 ℱ P j (Vec n))
    (hd : ∀ᵐ ω ∂P, ‖d ω‖ ≤ L * (‖((v₁ : Lp (Vec n) 2 P) : Ω → Vec n) ω‖ +
      ‖((v₂ : Lp (Vec n) 2 P) : Ω → Vec n) ω‖))
    (hu : ∀ᵐ ω ∂P, ((u : Lp (Vec n) 2 P) : Ω → Vec n) ω =
      α • d ω + ((p_u : Lp (Vec n) 2 P) : Ω → Vec n) ω) :
    ‖u‖ ^ 2 ≤ 3 * L ^ 2 * ‖v₁‖ ^ 2 + 3 * L ^ 2 * ‖v₂‖ ^ 2 + 3 * ‖p_u‖ ^ 2 := by
  refine (norm_sliceL2_sq_le_three u v₁ v₂ p_u L L 1 ?_).trans_eq (by simp only [one_pow, mul_one])
  filter_upwards [hd, hu] with ω hdω huω
  rw [huω, one_mul, ← mul_add]; exact homotopy_lip_norm_le hα0 hα1 hdω

private lemma frozen_sde_driver_reg {j : Fin (N + 1)} (g : Ω → Vec n → Vec n → Vec n → Vec n)
    (hg_meas : ∀ x y' z', AEStronglyMeasurable[shiftedFiltration ℱ j] (fun ω ↦ g ω x y' z') P)
    (hg_zero : MemLp (fun ω ↦ g ω 0 0 0) 2 P) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ ω ∂P, ∀ θ θ_bar : Tri n,
      ‖g ω θ.1 θ.2.1 θ.2.2 - g ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ L * tripleNorm (θ - θ_bar))
    (μ α : ℝ) {D B C : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hDm : AEStronglyMeasurable[shiftedFiltration ℱ j] D P) (hDL : MemLp D ∞ P)
    (hBm : AEStronglyMeasurable[shiftedFiltration ℱ j] B P) (hBL : MemLp B ∞ P)
    (hCm : AEStronglyMeasurable[shiftedFiltration ℱ j] C P) (hCL : MemLp C ∞ P)
    (y' z' p : SliceL2 ℱ P j (Vec n)) :
    (∀ x, AEStronglyMeasurable[shiftedFiltration ℱ j]
      (fun ω ↦ α • g ω x ((y' : Lp (Vec n) 2 P) ω) ((z' : Lp (Vec n) 2 P) ω) -
        ((1 - α) * μ) • euclMul (D ω)ᵀ (euclMul (B ω) ((y' : Lp (Vec n) 2 P) ω) +
          euclMul (C ω) ((z' : Lp (Vec n) 2 P) ω)) + ((p : Lp (Vec n) 2 P) ω)) P) ∧
    MemLp (fun ω ↦ α • g ω 0 ((y' : Lp (Vec n) 2 P) ω) ((z' : Lp (Vec n) 2 P) ω) -
      ((1 - α) * μ) • euclMul (D ω)ᵀ (euclMul (B ω) ((y' : Lp (Vec n) 2 P) ω) +
        euclMul (C ω) ((z' : Lp (Vec n) 2 P) ω)) + ((p : Lp (Vec n) 2 P) ω)) 2 P := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · have h1 : AEStronglyMeasurable[shiftedFiltration ℱ j]
        (fun ω ↦ g ω x ((y' : Lp (Vec n) 2 P) ω) ((z' : Lp (Vec n) 2 P) ω)) P :=
      aestronglyMeasurable_comp_of_lipschitz (L := 2 * L)
        (g := fun ω (yz : Vec n × Vec n) ↦ g ω x yz.1 yz.2) (fun yz ↦ hg_meas x yz.1 yz.2)
        (hg_lip.mono fun ω hω yz₁ yz₂ ↦ by
          have ha := tripleNorm_le_add_norm ((x, yz₁.1, yz₁.2) - (x, yz₂.1, yz₂.2))
          have hf := norm_fst_le (yz₁ - yz₂); have hs := norm_snd_le (yz₁ - yz₂)
          simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, zero_add] at ha
          exact (hω (x, yz₁.1, yz₁.2) (x, yz₂.1, yz₂.2)).trans
            ((mul_le_mul_of_nonneg_left (ha.trans (add_le_add hf hs)) hL).trans_eq (by ring)))
        ((lpMeas.aestronglyMeasurable y').prodMk (lpMeas.aestronglyMeasurable z'))
    have h2 : AEStronglyMeasurable[shiftedFiltration ℱ j]
        (fun ω ↦ euclMul (D ω)ᵀ (euclMul (B ω) ((y' : Lp (Vec n) 2 P) ω) +
          euclMul (C ω) ((z' : Lp (Vec n) 2 P) ω))) P :=
      continuous_euclMul.comp_aestronglyMeasurable ((aesm_transpose hDm).prodMk
        ((continuous_euclMul.comp_aestronglyMeasurable
            (hBm.prodMk (lpMeas.aestronglyMeasurable y'))).add
          (continuous_euclMul.comp_aestronglyMeasurable
            (hCm.prodMk (lpMeas.aestronglyMeasurable z')))))
    exact ((h1.const_smul α).sub (h2.const_smul ((1 - α) * μ))).add (lpMeas.aestronglyMeasurable p)
  · let gS := tripleLiftSliceL2 g hg_meas hg_zero hL hg_lip 0 y' z'
    let qS := sliceL2EuclMul hBm hBL y' + sliceL2EuclMul hCm hCL z'
    let DqS := sliceL2EuclMul (aesm_transpose hDm) (memLp_top_transpose hDm hDL) qS
    refine (Lp.memLp ((α • gS - ((1 - α) * μ) • DqS + p : SliceL2 ℱ P j (Vec n)) :
      Lp (Vec n) 2 P)).ae_eq ?_
    have hq := sliceL2_add_ae (coeFn_sliceL2EuclMul hBm hBL y') (coeFn_sliceL2EuclMul hCm hCL z')
    filter_upwards [sliceL2_add_ae (u₂ := p) (sliceL2_sub_ae
        (sliceL2_smul_ae α (coeFn_tripleLiftSliceL2 g hg_meas hg_zero hL hg_lip 0 y' z'))
        (sliceL2_smul_ae ((1 - α) * μ)
          (coeFn_sliceL2EuclMul (aesm_transpose hDm) (memLp_top_transpose hDm hDL) qS)))
        EventuallyEq.rfl, sliceL2_zero_ae (ℱ := ℱ) (P := P) (k := j) (H := Vec n), hq]
      with ω h1 h0 h2
    simp only [Pi.zero_apply] at h0; rw [h1, h0, h2]

/-- Freezing the backward path in the homotopy forward S$\Delta$E yields a Lipschitz SDE driver. -/
theorem frozen_sde_lipschitz [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ} (μ : ℝ)
    {B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ} (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hBm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (B k) P)
    (hBL : ∀ k : Fin N, MemLp (B k) ∞ P)
    (hCm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (C k) P)
    (hCL : ∀ k : Fin N, MemLp (C k) ∞ P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (y : AdaptedPathL2 ℱ P (Vec n)) (p : PerturbationSpace ℱ P n)
    (hw : IsMartingaleDiffSeq ℱ P w) :
    let y' := fun k ↦ bsdeCondExp ℱ P y k; let z' := fun k ↦ bsdeCondCov ℱ P hw y k
    let b_fr : Fin N → Ω → Vec n → Vec n := fun k ω x ↦
      homotopyB μ B C b α k ω x ((y' k : Lp _ 2 P) ω) ((z' k : Lp _ 2 P) ω) +
        ((p.snd.snd.snd.fst k : Lp _ 2 P) ω)
    let σ_fr : Fin N → Ω → Vec n → Vec n := fun k ω x ↦
      homotopySigma μ B C σ α k ω x ((y' k : Lp _ 2 P) ω) ((z' k : Lp _ 2 P) ω) +
        ((p.snd.snd.snd.snd k : Lp _ 2 P) ω)
    IsLipschitzSDEDriver ℱ P b_fr σ_fr L := by
  intro y' z' b_fr σ_fr
  rw [isFBSDECoeff_iff] at hcoeff; rcases hcoeff with ⟨hL, _, _, hgm', hg0', _, _, hgL⟩
  have hb_reg := fun k ↦ frozen_sde_driver_reg (b k) (fun a c d ↦ (hgm' k a c d).2.1)
    (hg0' k).2.1 hL.le ((hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1) μ α
    (hBm k) (hBL k) (hBm k) (hBL k) (hCm k) (hCL k) (y' k) (z' k) (p.snd.snd.snd.fst k)
  have hσ_reg := fun k ↦ frozen_sde_driver_reg (σ k) (fun a c d ↦ (hgm' k a c d).2.2)
    (hg0' k).2.2 hL.le ((hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2) μ α
    (hCm k) (hCL k) (hBm k) (hBL k) (hCm k) (hCL k) (y' k) (z' k) (p.snd.snd.snd.snd k)
  rw [isLipschitzSDEDriver_iff]
  refine ⟨hL, fun k x ↦ ⟨by simpa [b_fr, homotopyB_apply] using (hb_reg k).1 x,
      by simpa [σ_fr, homotopySigma_apply] using (hσ_reg k).1 x⟩,
    fun k ↦ ⟨by simpa [b_fr, homotopyB_apply] using (hb_reg k).2,
      by simpa [σ_fr, homotopySigma_apply] using (hσ_reg k).2⟩, fun k ↦ ?_⟩
  filter_upwards [hgL k] with ω hω x₁ x₂
  have h1 := hω (x₁, (y' k : Lp _ 2 P) ω, (z' k : Lp _ 2 P) ω)
    (x₂, (y' k : Lp _ 2 P) ω, (z' k : Lp _ 2 P) ω)
  have htri : tripleNorm ((x₁, (y' k : Lp _ 2 P) ω, (z' k : Lp _ 2 P) ω) -
      (x₂, (y' k : Lp _ 2 P) ω, (z' k : Lp _ 2 P) ω)) = ‖x₁ - x₂‖ := by
    simp [tripleNorm_def, sub_self, Real.sqrt_sq (norm_nonneg _)]
  rw [htri] at h1
  have hlip : ∀ {v d₁ d₂ : Vec n}, ‖d₁ - d₂‖ ≤ L * ‖x₁ - x₂‖ →
      ‖(α • d₁ - v) - (α • d₂ - v)‖ ≤ L * ‖x₁ - x₂‖ := fun {v d₁ d₂} hd ↦ by
    rw [show (α • d₁ - v) - (α • d₂ - v) = α • (d₁ - d₂) by module,
      norm_smul, Real.norm_of_nonneg hα0]
    exact (mul_le_mul_of_nonneg_left hd hα0).trans
      (mul_le_of_le_one_left (mul_nonneg hL.le (norm_nonneg _)) hα1)
  simp only [b_fr, σ_fr, homotopyB_apply, homotopySigma_apply, add_sub_add_right_eq_sub]
  exact ⟨hlip h1.2.1, hlip h1.2.2⟩

/-- A perturbed homotopy FBS$\Delta$E solution satisfies the frozen-backward forward S$\Delta$E. -/
theorem frozen_sde_sol [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    {α : ℝ} {p : PerturbationSpace ℱ P n} {x y : AdaptedPathL2 ℱ P (Vec n)}
    (hsol : IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p x y) :
    IsSDESolution ℱ P w
      (fun k ω u ↦ homotopyB μ B C b α k ω u ((bsdeCondExp ℱ P y k : Lp _ 2 P) ω)
        ((bsdeCondCov ℱ P hw y k : Lp _ 2 P) ω) + ((p.snd.snd.snd.fst k : Lp _ 2 P) ω))
      (fun k ω u ↦ homotopySigma μ B C σ α k ω u ((bsdeCondExp ℱ P y k : Lp _ 2 P) ω)
        ((bsdeCondCov ℱ P hw y k : Lp _ 2 P) ω) + ((p.snd.snd.snd.snd k : Lp _ 2 P) ω))
      (homotopyΛ μ M Λ α (sliceZeroIso ℱ P (y 0)) + p.fst) x := by
  rw [isPerturbedFBSDESolution_iff, isFBSDESolution_iff] at hsol
  rw [isSDESolution_iff]; refine ⟨?_, fun k ↦ ?_⟩
  · filter_upwards [hsol.1, coeFn_eq_sliceZeroIso ℱ P (y 0)] with ω h1 h2; rw [h1, h2]
  · filter_upwards [hsol.2.2.1 k, coeFn_bsdeCondExp y, coeFn_bsdeCondCov hw y] with ω hk h1 h2
    rw [h1, h2]; exact hk

/-- Freezing the forward path in the homotopy backward BS$\Delta$E yields a Lipschitz driver. -/
theorem frozen_bsde_lipschitz {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ} (ν : ℝ)
    {A : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ} (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hAm : ∀ k : Fin N, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P)
    (hAL : ∀ k : Fin N, MemLp (A k) ∞ P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x : AdaptedPathL2 ℱ P (Vec n)) (p : PerturbationSpace ℱ P n) :
    let f_fr : Fin N → Ω → Vec n → Vec n → Vec n := fun k ω y' z' ↦
      -(homotopyF ν A f α k ω ((x k.castSucc : Lp _ 2 P) ω) y' z' +
        ((p.snd.snd.fst k : Lp _ 2 P) ω))
    IsLipschitzBSDEDriver ℱ P f_fr L := by
  intro f_fr
  rw [isFBSDECoeff_iff] at hcoeff; rcases hcoeff with ⟨hL, _, _, hgm', hg0', _, _, hgL⟩
  rw [isLipschitzBSDEDriver_iff]; refine ⟨hL, fun k y' z' ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hf1 := aestronglyMeasurable_comp_of_lipschitz (g := fun ω x₀ ↦ f k ω x₀ y' z')
      (fun x₀ ↦ (hgm' k x₀ y' z').1) ((hgL k).mono fun ω hω x₁ x₂ ↦ by
        have htri : tripleNorm ((x₁, y', z') - (x₂, y', z')) = ‖x₁ - x₂‖ := by
          simp [tripleNorm_def, sub_self, Real.sqrt_sq (norm_nonneg _)]
        have h1 := (hω (x₁, y', z') (x₂, y', z')).1; rwa [htri] at h1)
      (lpMeas.aestronglyMeasurable (x k.castSucc))
    have hA2 : AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc]
        (fun ω ↦ euclMul ((A k ω)ᵀ * A k ω) ((x k.castSucc : Lp _ 2 P) ω)) P := by
      simp_rw [euclMul_mul]
      exact continuous_euclMul.comp_aestronglyMeasurable ((aesm_transpose (hAm k)).prodMk
        (continuous_euclMul.comp_aestronglyMeasurable
          ((hAm k).prodMk (lpMeas.aestronglyMeasurable (x k.castSucc)))))
    simp only [f_fr, homotopyF_apply]
    exact (((hf1.const_smul α).sub (hA2.const_smul ((1 - α) * ν))).add
      (lpMeas.aestronglyMeasurable (p.snd.snd.fst k))).neg
  · have hf_meas : ∀ a c d, AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (f k · a c d) P :=
      fun a c d ↦ (hgm' k a c d).1
    have hf_lip := (hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).1
    let fS := tripleLiftSliceL2 (f k) hf_meas (hg0' k).1 hL.le hf_lip (x k.castSucc) 0 0
    let AxS := sliceL2EuclMul (hAm k) (hAL k) (x k.castSucc)
    let AtAxS := sliceL2EuclMul (aesm_transpose (hAm k))
      (memLp_top_transpose (hAm k) (hAL k)) AxS
    refine (Lp.memLp ((-(α • fS - ((1 - α) * ν) • AtAxS + p.snd.snd.fst k) :
      SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P)).ae_eq ?_
    filter_upwards [sliceL2_neg_ae (sliceL2_add_ae (u₂ := p.snd.snd.fst k) (sliceL2_sub_ae
        (sliceL2_smul_ae α (coeFn_tripleLiftSliceL2 (f k) hf_meas (hg0' k).1 hL.le hf_lip
          (x k.castSucc) 0 0))
        (sliceL2_smul_ae ((1 - α) * ν) (coeFn_sliceL2EuclMul (aesm_transpose (hAm k))
          (memLp_top_transpose (hAm k) (hAL k)) AxS))) EventuallyEq.rfl),
      coeFn_sliceL2EuclMul (hAm k) (hAL k) (x k.castSucc),
      sliceL2_zero_ae (ℱ := ℱ) (P := P) (k := k.castSucc) (H := Vec n)] with ω h1 h2 h0
    simp only [Pi.zero_apply] at h0; rw [h1, h2, h0, ← euclMul_mul]
    simp only [f_fr, homotopyF_apply]
  · filter_upwards [hgL k] with ω hω y₁' y₂' z₁' z₂'
    have htri : tripleNorm (((x k.castSucc : Lp _ 2 P) ω, y₁', z₁') -
        ((x k.castSucc : Lp _ 2 P) ω, y₂', z₂')) ≤ ‖y₁' - y₂'‖ + ‖z₁' - z₂'‖ :=
      (tripleNorm_le_add_norm _).trans_eq
        (by simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, zero_add])
    have hf0 := (hω ((x k.castSucc : Lp _ 2 P) ω, y₁', z₁')
      ((x k.castSucc : Lp _ 2 P) ω, y₂', z₂')).1.trans (mul_le_mul_of_nonneg_left htri hL.le)
    simp only [f_fr, homotopyF_apply]
    rw [show -(α • f k ω ((x k.castSucc : Lp _ 2 P) ω) y₁' z₁' -
          ((1 - α) * ν) • euclMul ((A k ω)ᵀ * A k ω) ((x k.castSucc : Lp _ 2 P) ω) +
          ((p.snd.snd.fst k : Lp _ 2 P) ω)) -
        -(α • f k ω ((x k.castSucc : Lp _ 2 P) ω) y₂' z₂' -
          ((1 - α) * ν) • euclMul ((A k ω)ᵀ * A k ω) ((x k.castSucc : Lp _ 2 P) ω) +
          ((p.snd.snd.fst k : Lp _ 2 P) ω)) =
        -(α • (f k ω ((x k.castSucc : Lp _ 2 P) ω) y₁' z₁' -
          f k ω ((x k.castSucc : Lp _ 2 P) ω) y₂' z₂')) by module,
      norm_neg, norm_smul, Real.norm_of_nonneg hα0]
    exact (mul_le_mul_of_nonneg_left hf0 hα0).trans
      (mul_le_of_le_one_left (mul_nonneg hL.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) hα1)

/-- A perturbed homotopy FBS$\Delta$E solution satisfies the frozen-forward backward BS$\Delta$E. -/
theorem frozen_bsde_sol {w : Fin N → Ω → ℝ} {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ} (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hGm : AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P) (hGL : MemLp G ∞ P)
    {α : ℝ} {p : PerturbationSpace ℱ P n} {x y : AdaptedPathL2 ℱ P (Vec n)}
    (hsol : IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p x y) :
    let ξ : TerminalL2 ℱ P (Vec n) := α • terminalPhiSliceL2 hcoeff (x (Fin.last N)) +
      ((1 - α) * ν) • sliceL2EuclMul (aesm_transpose hGm) (memLp_top_transpose hGm hGL)
        (sliceL2EuclMul hGm hGL (x (Fin.last N))) + p.snd.fst
    IsBSDESolution ℱ P w (fun k ω y' z' ↦
      -(homotopyF ν A f α k ω ((x k.castSucc : Lp _ 2 P) ω) y' z' +
        ((p.snd.snd.fst k : Lp _ 2 P) ω))) ξ y := by
  intro ξ; rw [isPerturbedFBSDESolution_iff, isFBSDESolution_iff] at hsol
  rw [isBSDESolution_iff]; refine ⟨sliceL2_ext_ae.mpr ?_, hsol.2.2.2⟩
  have h1 := sliceL2_add_ae (u₂ := p.snd.fst) (sliceL2_add_ae
    (sliceL2_smul_ae α (coeFn_terminalPhiSliceL2 hcoeff (x (Fin.last N))))
    (sliceL2_smul_ae ((1 - α) * ν) (coeFn_sliceL2EuclMul (aesm_transpose hGm)
      (memLp_top_transpose hGm hGL) (sliceL2EuclMul hGm hGL (x (Fin.last N))))))
    EventuallyEq.rfl
  filter_upwards [hsol.2.1, h1, coeFn_sliceL2EuclMul hGm hGL (x (Fin.last N))] with ω hy hξ hGx
  rw [hy, hξ, hGx, ← euclMul_mul]; simp only [homotopyΦ_apply]

/-- Stepwise dominated slice-$L^2$ difference bound for Case 1 (`μ > 0, ν = 0`) forward drivers. -/
theorem frozen_sde_dom_step_sq_le {α μ CD : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hμ : 0 < μ)
    {D B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    {g : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {k : Fin N}
    (u u_bar p_u p_u_bar x_bar y z y_bar z_bar : SliceL2 ℱ P k.castSucc (Vec n))
    (hD : ∀ᵐ ω ∂P, matrixFrobeniusNorm (D k ω) ≤ CD)
    (hdom : ∀ᵐ ω ∂P, ∀ x y₀ z₀ y₀' z₀', μ * ‖g k ω x y₀ z₀ - g k ω x y₀' z₀'‖ ≤
      ‖euclMul (B k ω) (y₀ - y₀') + euclMul (C k ω) (z₀ - z₀')‖)
    (Q : SliceL2 ℱ P k.castSucc (Vec m))
    (hQ : ((Q : Lp (Vec m) 2 P) : Ω → Vec m) =ᵐ[P] fun ω ↦
      euclMul (B k ω) ((y : Lp (Vec n) 2 P) ω - (y_bar : Lp (Vec n) 2 P) ω) +
      euclMul (C k ω) ((z : Lp (Vec n) 2 P) ω - (z_bar : Lp (Vec n) 2 P) ω))
    (hu : ((u : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
      α • g k ω ((x_bar : Lp _ 2 P) ω) ((y : Lp _ 2 P) ω) ((z : Lp _ 2 P) ω) -
      ((1 - α) * μ) • euclMul (D k ω)ᵀ (euclMul (B k ω) ((y : Lp _ 2 P) ω) +
        euclMul (C k ω) ((z : Lp _ 2 P) ω)) + ((p_u : Lp _ 2 P) ω))
    (hu_bar : ((u_bar : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
      α • g k ω ((x_bar : Lp _ 2 P) ω) ((y_bar : Lp _ 2 P) ω) ((z_bar : Lp _ 2 P) ω) -
      ((1 - α) * μ) • euclMul (D k ω)ᵀ (euclMul (B k ω) ((y_bar : Lp _ 2 P) ω) +
        euclMul (C k ω) ((z_bar : Lp _ 2 P) ω)) + ((p_u_bar : Lp _ 2 P) ω)) :
    ‖u - u_bar‖ ^ 2 ≤ 2 * (1 / μ + μ * CD) ^ 2 * ‖Q‖ ^ 2 + 2 * ‖p_u - p_u_bar‖ ^ 2 := by
  refine sliceL2_homotopy_dom_sq_le hα0 hα1 hμ (-1) (by norm_num)
    (fun ω ↦ g k ω ((x_bar : Lp _ 2 P) ω) ((y : Lp _ 2 P) ω) ((z : Lp _ 2 P) ω) -
      g k ω ((x_bar : Lp _ 2 P) ω) ((y_bar : Lp _ 2 P) ω) ((z_bar : Lp _ 2 P) ω))
    (u - u_bar) (p_u - p_u_bar) Q
    (by filter_upwards [hdom, hQ] with ω hω hq; rw [hq]; exact hω _ _ _ _ _) hD ?_
  filter_upwards [sliceL2_sub_ae hu hu_bar, hQ,
    sliceL2_sub_ae (u₁ := p_u) (u₂ := p_u_bar) EventuallyEq.rfl EventuallyEq.rfl]
    with ω hsub hq hpω
  rw [hsub, hq, hpω]; simp only [euclMul_add_right, euclMul_sub_right, neg_smul, one_smul]; module

/-- Stepwise Lipschitz slice-$L^2$ difference bound for Case 2 (`μ = 0, ν > 0`) forward drivers. -/
theorem frozen_sde_lip_step_sq_le {α L : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hL : 0 ≤ L)
    {g : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {k : Fin N}
    (u u_bar p_u p_u_bar x_bar y z y_bar z_bar dy' dz' : SliceL2 ℱ P k.castSucc (Vec n))
    (hdy : ((dy' : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ (y : Lp (Vec n) 2 P) ω - (y_bar : Lp (Vec n) 2 P) ω)
    (hdz : ((dz' : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ (z : Lp (Vec n) 2 P) ω - (z_bar : Lp (Vec n) 2 P) ω)
    (hgL : ∀ᵐ ω ∂P, ∀ θ θ_bar : Tri n,
      ‖g k ω θ.1 θ.2.1 θ.2.2 - g k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ L * tripleNorm (θ - θ_bar))
    (hu : ((u : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
      α • g k ω ((x_bar : Lp _ 2 P) ω) ((y : Lp _ 2 P) ω) ((z : Lp _ 2 P) ω) +
        ((p_u : Lp _ 2 P) ω))
    (hu_bar : ((u_bar : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
      α • g k ω ((x_bar : Lp _ 2 P) ω) ((y_bar : Lp _ 2 P) ω) ((z_bar : Lp _ 2 P) ω) +
        ((p_u_bar : Lp _ 2 P) ω)) :
    ‖u - u_bar‖ ^ 2 ≤ 3 * L ^ 2 * ‖dy'‖ ^ 2 + 3 * L ^ 2 * ‖dz'‖ ^ 2 + 3 * ‖p_u - p_u_bar‖ ^ 2 := by
  refine sliceL2_homotopy_lip2_sq_le hα0 hα1
    (fun ω ↦ g k ω ((x_bar : Lp _ 2 P) ω) ((y : Lp _ 2 P) ω) ((z : Lp _ 2 P) ω) -
      g k ω ((x_bar : Lp _ 2 P) ω) ((y_bar : Lp _ 2 P) ω) ((z_bar : Lp _ 2 P) ω))
    (u - u_bar) dy' dz' (p_u - p_u_bar) ?_ ?_
  · filter_upwards [hgL, hdy, hdz] with ω hω hdyω hdzω
    let xω := (x_bar : Lp (Vec n) 2 P) ω
    let θ₁ : Tri n := (xω, (y : Lp (Vec n) 2 P) ω, (z : Lp (Vec n) 2 P) ω)
    let θ₂ : Tri n := (xω, (y_bar : Lp (Vec n) 2 P) ω, (z_bar : Lp (Vec n) 2 P) ω)
    have htri : tripleNorm (θ₁ - θ₂) ≤
        ‖((dy' : SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) ω‖ +
          ‖((dz' : SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) ω‖ := by
      refine (tripleNorm_le_add_norm _).trans_eq ?_
      simp only [θ₁, θ₂, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, zero_add, hdyω, hdzω]
    exact (hω θ₁ θ₂).trans (mul_le_mul_of_nonneg_left htri hL)
  · filter_upwards [sliceL2_sub_ae hu hu_bar,
      sliceL2_sub_ae (u₁ := p_u) (u₂ := p_u_bar) EventuallyEq.rfl EventuallyEq.rfl]
      with ω hsub hpω
    rw [hsub, hpω]; module
end FrozenAdapters

end Papers.arxiv_2410_01749
