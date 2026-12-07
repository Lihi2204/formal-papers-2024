module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao
   Yang, "Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex
   Functions", arXiv:2405.18577, https://arxiv.org/abs/2405.18577. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18577.DMaxCore

/-!
# Convergence of Single-Loop SMAG for DWC Optimization (Algorithm 2 & Corollary 1)

Non-asymptotic and asymptotic `O(ε⁻⁴)` convergence guarantees for Algorithm 2 (`\label{algo:2}` in
`SLDC_arxiv_v3.tex`), established under standard Lean axioms by
reducing `DWCAssumptions` and `smagDWCIter` to `DMaxAssumptions` and `dmax_telescoping_core` on
singleton dual domains `Y = Z = {0}`:

1. **DWC step-size and potential parameters** (`\label{cor:1_full}`, L1228--1245):
   `dwcAlpha`, `dwcTau`, and `dwcP0`, together with their `_def` unfolding lemmas.
2. **Reduction to DMax**:
   `dmaxPhi_const_singleton`, `smagIter_singleton_eq_smagDWCIter`,
   `dwcAssumptions_toDMaxAssumptions`, and `smagP0_singleton_eq_dwcP0`.
3. **Detailed Corollary 1 (`\label{cor:1_full}`, L1224--1249) and `L_F` invariance**:
   `cor1_full` using the repaired smoothness constant `smagLFRepaired`, and `cor1_full_paperLF`
   confirming exact invariance of `η₁` and the `T` threshold under the literal paper formula
   `smagLFPaper`.
4. **Asymptotic Corollary 1 (`\label{cor:1}`, L616--618)**:
   `cor1`, exhibiting explicit constants `τ, C_η, C_T` with `η₁ = C_η ε²`, `η₀ = τ η₁`, and
   `T ≥ C_T ε⁻⁴` yielding `IsNearlyEpsCritical` for both `x_ϕ^{\bar t}` and `x_ψ^{\bar t}`.

## Main declarations

- `dwcAlpha`, `dwcAlpha_def`, `dwcTau`, `dwcTau_def`, `dwcP0`, `dwcP0_def`
- `dmaxPhi_const_singleton`, `smagIter_singleton_eq_smagDWCIter`,
  `dwcAssumptions_toDMaxAssumptions`, `smagP0_singleton_eq_dwcP0`
- `cor1_full`, `cor1_full_paperLF`, `cor1`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`):
- Algorithm 2 (`\label{algo:2}`, L472--484): `smagDWCIter` and
  `smagIter_singleton_eq_smagDWCIter`.
- Detailed Corollary 1 (`\label{cor:1_full}`, L1224--1249): `cor1_full`, `cor1_full_paperLF`.
- Asymptotic Corollary 1 (`\label{cor:1}`, L616--618): `cor1`.

## Formalization Notes

Proposition 1 uses `min δ_ψ δ_ϕ` in `L_F`, which is refuted in
`Papers/arxiv_2405_18577/ErrataCounterexamples.lean`; `cor1_full_paperLF` proves that the branch
`1 / (2 * L_F * τ)` is inactive under `η₁ ≤ min {γ^2 (γ⁻¹ - δ_ϕ)/2, γ^2 (γ⁻¹ - δ_ψ)/2}`, so
both the repaired and literal `cor:1_full` bounds coincide.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### DWC Step-Size Parameters and Initial Potential -/

section DWCParameters

/-- Contraction parameter `α = min {(γ⁻¹ - δ_ϕ) / 2, (γ⁻¹ - δ_ψ) / 2}` for DWC SMAG. -/
@[expose] def dwcAlpha (γ : ℝ≥0) (δ_ϕ δ_ψ : ℝ) : ℝ :=
  min (((γ : ℝ)⁻¹ - δ_ϕ) / 2) (((γ : ℝ)⁻¹ - δ_ψ) / 2)

/-- Definitional unfolding of `dwcAlpha`. -/
theorem dwcAlpha_def (γ : ℝ≥0) (δ_ϕ δ_ψ : ℝ) :
    dwcAlpha γ δ_ϕ δ_ψ = min (((γ : ℝ)⁻¹ - δ_ϕ) / 2) (((γ : ℝ)⁻¹ - δ_ψ) / 2) := rfl

/-- Step-size ratio `τ = γ^2 α^2 / 4` for DWC SMAG. -/
@[expose] def dwcTau (γ : ℝ≥0) (α : ℝ) : ℝ := (γ : ℝ) ^ 2 * α ^ 2 / 4

/-- Definitional unfolding of `dwcTau`. -/
theorem dwcTau_def (γ : ℝ≥0) (α : ℝ) :
    dwcTau γ α = (γ : ℝ) ^ 2 * α ^ 2 / 4 := rfl

/-- Initial potential `P₀` for Algorithm 2 (`smagDWCIter`). -/
@[expose] def dwcP0 {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [MeasurableSpace Ω]
    (ϕ ψ : Hₓ → ℝ) (γ : ℝ≥0) (η₀ η₁ α : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ)
    (gPhi gPsi : Hₓ → Ξ → Hₓ) (P : Measure Ω) (ξ : ℕ → Ω → Ξ) : ℝ :=
  let pΦ := TauCeti.proximalMap (fun z ↦ (ϕ z : EReal)) γ
  let pΨ := TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ
  let s := smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ
  (2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α)) *
    ((∫ ω, ‖(s 1 ω).xPhi - pΦ (s 0 ω).x‖ ^ 2 ∂P) +
      (∫ ω, ‖(s 1 ω).xPsi - pΨ (s 0 ω).x‖ ^ 2 ∂P))

/-- Definitional unfolding of `dwcP0`. -/
theorem dwcP0_def {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [MeasurableSpace Ω]
    (ϕ ψ : Hₓ → ℝ) (γ : ℝ≥0) (η₀ η₁ α : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ)
    (gPhi gPsi : Hₓ → Ξ → Hₓ) (P : Measure Ω) (ξ : ℕ → Ω → Ξ) :
    dwcP0 ϕ ψ γ η₀ η₁ α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ =
      let pΦ := TauCeti.proximalMap (fun z ↦ (ϕ z : EReal)) γ
      let pΨ := TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ
      let s := smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ
      (2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α)) *
        ((∫ ω, ‖(s 1 ω).xPhi - pΦ (s 0 ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(s 1 ω).xPsi - pΨ (s 0 ω).x‖ ^ 2 ∂P)) := rfl

end DWCParameters

/-! ### Reduction from DWC to DMax on Singleton Dual Domains -/

section DWCReduction

private lemma inv_gamma_sub_pos_dwc {γ : ℝ≥0} {δ : ℝ} (hγ : 0 < γ)
    (hγδ : 0 < 1 - δ * (γ : ℝ)) : 0 < (γ : ℝ)⁻¹ - δ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  rw [show (γ : ℝ)⁻¹ - δ = (1 - δ * (γ : ℝ)) / (γ : ℝ) by field_simp [hγ'.ne']]
  exact div_pos hγδ hγ'

private lemma dwcAlpha_pos_and_bounds {γ : ℝ≥0} {δ_ϕ δ_ψ : ℝ}
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ)) :
    let α := dwcAlpha γ δ_ϕ δ_ψ
    0 < α ∧ 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ ∧ 2 * α ≤ (γ : ℝ)⁻¹ - δ_ψ := by
  have hc_ϕ := inv_gamma_sub_pos_dwc hγ hγϕ
  have hc_ψ := inv_gamma_sub_pos_dwc hγ hγψ
  rw [dwcAlpha_def]
  exact ⟨lt_min (by positivity) (by positivity),
    by linarith only [min_le_left (((γ : ℝ)⁻¹ - δ_ϕ) / 2) (((γ : ℝ)⁻¹ - δ_ψ) / 2)],
    by linarith only [min_le_right (((γ : ℝ)⁻¹ - δ_ϕ) / 2) (((γ : ℝ)⁻¹ - δ_ψ) / 2)]⟩

private lemma strongConcaveOn_singleton (μ c : ℝ) :
    StrongConcaveOn ({0} : Set ℝ) μ (fun _ : ℝ ↦ c) := by
  refine ⟨convex_singleton 0, fun x hx y hy a b _ _ hab ↦ ?_⟩
  rw [mem_singleton_iff] at hx hy
  subst hx hy
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, smul_eq_mul]
  rw [← add_mul, hab, one_mul]

private lemma metricProj_singleton (x : ℝ) :
    Optimization.metricProj ({0} : Set ℝ) x = 0 :=
  mem_singleton_iff.1
    (Optimization.metricProj_mem (singleton_nonempty 0) isClosed_singleton (convex_singleton 0) x)

private lemma uniqueArgmax_singleton (f : ℝ → ℝ) :
    uniqueArgmax ({0} : Set ℝ) f 0 = 0 := by
  rw [uniqueArgmax_def]
  split_ifs with h
  · exact mem_singleton_iff.1 (Classical.choose_spec h.exists).1
  · rfl

/-- Evaluating `dmaxPhi` over `{0}` on a dual-independent function recovers the original function.
-/
theorem dmaxPhi_const_singleton {Hₓ : Type*} (f : Hₓ → ℝ) :
    dmaxPhi (fun x (_ : ℝ) ↦ f x) ({0} : Set ℝ) = f := by
  ext x
  rw [dmaxPhi_def, Set.image_singleton, csSup_singleton]

/-- Trajectory equivalence between Algorithm 1 on singleton dual sets `{0}` with dual-independent
oracles and Algorithm 2 (`smagDWCIter`). -/
theorem smagIter_singleton_eq_smagDWCIter {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ)
    (gPhi gPsi : Hₓ → Ξ → Hₓ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    let sd := smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ t ω
    smagIter ({0} : Set ℝ) ({0} : Set ℝ) γ η₀ η₁ x₀ xPhi₀ xPsi₀ (0 : ℝ) (0 : ℝ)
        (fun x _ η ↦ gPhi x η) (fun _ _ _ ↦ (0 : ℝ))
        (fun x _ η ↦ gPsi x η) (fun _ _ _ ↦ (0 : ℝ)) ξ t ω =
      ⟨sd.x, sd.xPhi, sd.xPsi, 0, 0, sd.grad⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [smagIter_succ, smagDWCIter_succ, ih]
    set sd := smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ t ω
    set next := smagStep ({0} : Set ℝ) ({0} : Set ℝ) γ η₀ η₁
      (fun x _ η ↦ gPhi x η) (fun _ _ _ ↦ (0 : ℝ))
      (fun x _ η ↦ gPsi x η) (fun _ _ _ ↦ (0 : ℝ))
      ⟨sd.x, sd.xPhi, sd.xPsi, 0, 0, sd.grad⟩ (ξ t ω)
    set dNext := smagDWCStep γ η₀ η₁ gPhi gPsi sd (ξ t ω)
    have hxPhi : next.xPhi = dNext.xPhi := rfl
    have hxPsi : next.xPsi = dNext.xPsi := rfl
    have hy : next.y = 0 := metricProj_singleton _
    have hz : next.z = 0 := metricProj_singleton _
    have hgrad : next.grad = dNext.grad := by
      dsimp only [next]
      rw [smagStep_grad_eq]
      rfl
    have hx : next.x = dNext.x := by
      dsimp only [next]
      rw [smagStep_x, hgrad]
      rfl
    change (⟨next.x, next.xPhi, next.xPsi, next.y, next.z, next.grad⟩ : SMAGIterate Hₓ ℝ ℝ) =
      ⟨dNext.x, dNext.xPhi, dNext.xPsi, 0, 0, dNext.grad⟩
    rw [hx, hxPhi, hxPsi, hy, hz, hgrad]

/-- Embedding of `DWCAssumptions` into `DMaxAssumptions` over singleton dual sets `Y = Z = {0}`
with strong concavity parameter `α = dwcAlpha γ δ_ϕ δ_ψ` and zero cross-couplings. -/
theorem dwcAssumptions_toDMaxAssumptions {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ ψ : Hₓ → ℝ} {γ : ℝ≥0} {δ_ϕ δ_ψ F_star M : ℝ}
    {gPhi gPsi : Hₓ → Ξ → Hₓ} {P : Measure Ω} {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DWCAssumptions ϕ ψ γ δ_ϕ δ_ψ F_star M gPhi gPsi P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ)) :
    let α := dwcAlpha γ δ_ϕ δ_ψ
    DMaxAssumptions (fun x (_ : ℝ) ↦ ϕ x) (fun x (_ : ℝ) ↦ ψ x)
      ({0} : Set ℝ) ({0} : Set ℝ) γ δ_ϕ δ_ψ α α 0 0 F_star M
      (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ))
      (fun x _ η ↦ gPhi x η) (fun _ _ _ ↦ (0 : ℝ))
      (fun x _ η ↦ gPsi x η) (fun _ _ _ ↦ (0 : ℝ)) P ξ ν := by
  have hα_pos := (dwcAlpha_pos_and_bounds hγ hγϕ hγψ).1
  refine
    { hY_ne := singleton_nonempty 0
      hY_comp := isCompact_singleton
      hY_conv := convex_singleton 0
      hZ_ne := singleton_nonempty 0
      hZ_comp := isCompact_singleton
      hZ_conv := convex_singleton 0
      hδ_ϕ_nn := hAss.hδ_ϕ_nn
      hδ_ψ_nn := hAss.hδ_ψ_nn
      hμ_ϕ_pos := hα_pos
      hμ_ψ_pos := hα_pos
      hL_ϕyx_nn := le_rfl
      hL_ψzx_nn := le_rfl
      hM_nn := hAss.hM_nn
      hϕ_wc := fun _ _ ↦ hAss.hϕ_wc
      hψ_wc := fun _ _ ↦ hAss.hψ_wc
      hϕ_sc := fun x ↦ strongConcaveOn_singleton _ (ϕ x)
      hψ_sc := fun x ↦ strongConcaveOn_singleton _ (ψ x)
      hϕ_derivY := fun x y _ ↦ hasGradientAt_const y (ϕ x)
      hϕ_lipY := fun _ _ _ _ ↦ by simp
      hψ_derivZ := fun x z _ ↦ hasGradientAt_const z (ψ x)
      hψ_lipZ := fun _ _ _ _ ↦ by simp
      hF_lb := fun x ↦ by simpa only [dmaxPhi_const_singleton] using hAss.hF_lb x
      hξ_indep := hAss.hξ_indep
      hξ_law := hAss.hξ_law
      h_meas_gPhiX := hAss.h_meas_gPhi.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)
      h_meas_gPhiY := measurable_const
      h_meas_gPsiX := hAss.h_meas_gPsi.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)
      h_meas_gPsiZ := measurable_const
      h_unbiased_gPhiX := fun x _ _ ↦ hAss.h_unbiased_gPhi x
      h_unbiased_gPhiY := fun _ _ _ ↦ integral_zero Ξ ℝ
      h_unbiased_gPsiX := fun x _ _ ↦ hAss.h_unbiased_gPsi x
      h_unbiased_gPsiZ := fun _ _ _ ↦ integral_zero Ξ ℝ
      h_int_gPhiX := fun x _ _ ↦ hAss.h_int_gPhi x
      h_int_gPhiY := fun _ _ _ ↦ by simp
      h_int_gPsiX := fun x _ _ ↦ hAss.h_int_gPsi x
      h_int_gPsiZ := fun _ _ _ ↦ by simp
      h_bd_gPhiX := fun x _ _ ↦ hAss.h_bd_gPhi x
      h_bd_gPhiY := fun _ _ _ ↦ by simp [sq_nonneg M]
      h_bd_gPsiX := fun x _ _ ↦ hAss.h_bd_gPsi x
      h_bd_gPsiZ := fun _ _ _ ↦ by simp [sq_nonneg M] }

/-- Equality between the embedded `smagP0` potential and `dwcP0`. -/
theorem smagP0_singleton_eq_dwcP0 {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [MeasurableSpace Ω]
    (ϕ ψ : Hₓ → ℝ) (γ : ℝ≥0) (η₀ η₁ α : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ)
    (gPhi gPsi : Hₓ → Ξ → Hₓ) (P : Measure Ω) (ξ : ℕ → Ω → Ξ) :
    smagP0 (fun x (_ : ℝ) ↦ ϕ x) (fun x (_ : ℝ) ↦ ψ x) ({0} : Set ℝ) ({0} : Set ℝ)
        γ η₀ η₁ α x₀ xPhi₀ xPsi₀ (0 : ℝ) (0 : ℝ)
        (fun x _ η ↦ gPhi x η) (fun _ _ _ ↦ (0 : ℝ))
        (fun x _ η ↦ gPsi x η) (fun _ _ _ ↦ (0 : ℝ)) P ξ =
      dwcP0 ϕ ψ γ η₀ η₁ α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ := by
  rw [smagP0_def, dwcP0_def]
  dsimp only
  simp only [dmaxPhi_const_singleton, uniqueArgmax_singleton, smagIter_singleton_eq_smagDWCIter,
    sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
    add_zero]

end DWCReduction

/-! ### Corollary 1 (`cor:1_full` and `cor:1`) -/

section Corollary1

private lemma inv_min_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (min a b)⁻¹ = max a⁻¹ b⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h)]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h)]

private lemma min_div_two_eq (a b : ℝ) : min (a / 2) (b / 2) = min a b / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (by norm_num))]

private lemma min_one_sq_div_sq {γ : ℝ} (hγ : 0 < γ) :
    min 1 (γ ^ 2) / γ ^ 2 = min 1 (γ⁻¹ ^ 2) := by
  rcases le_total 1 (γ ^ 2) with h1 | h1
  · have hinv : γ⁻¹ ^ 2 ≤ 1 := by rw [inv_pow]; exact inv_le_one_of_one_le₀ h1
    rw [min_eq_left h1, min_eq_right hinv, div_eq_mul_inv, inv_pow, one_mul]
  · have hinv : 1 ≤ γ⁻¹ ^ 2 := by rw [inv_pow]; exact (one_le_inv₀ (sq_pos_of_pos hγ)).2 h1
    rw [min_eq_right h1, min_eq_left hinv, div_self (sq_pos_of_pos hγ).ne']

private lemma beta_eq_mul_min {η₁ α τ : ℝ} (hη₁ : 0 ≤ η₁) :
    min (η₁ * α / 2) (τ * η₁ / 2) = η₁ * min α τ / 2 := by
  rw [show η₁ * α / 2 = η₁ * (α / 2) by ring, show τ * η₁ / 2 = η₁ * (τ / 2) by ring,
    ← mul_min_of_nonneg _ _ hη₁, min_div_two_eq, mul_div_assoc]

private lemma dwc_noise_bound {γ : ℝ≥0} {α τ νbar η₀ η₁ M ε : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hτ : 0 < τ) (hν : 0 < νbar) (hη₁ : 0 < η₁)
    (hη₀ : η₀ = τ * η₁) (hε : 0 < ε)
    (hη₁_noise : M ≠ 0 → η₁ ≤ min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) *
      ε ^ 2) :
    48 * η₀ * η₁ * M ^ 2 / (νbar * min (η₁ * α / 2) (η₀ / 2) * (γ : ℝ) ^ 2 * α) ≤
      min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  by_cases hM0 : M = 0
  · simp only [hM0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
    positivity
  · have h_beta : min (η₁ * α / 2) (η₀ / 2) = η₁ * min α τ / 2 := by
      rw [hη₀]
      exact beta_eq_mul_min hη₁.le
    have h_eq : 48 * η₀ * η₁ * M ^ 2 / (νbar * min (η₁ * α / 2) (η₀ / 2) * (γ : ℝ) ^ 2 * α) =
        (96 * τ * M ^ 2 / (νbar * min α τ * (γ : ℝ) ^ 2 * α)) * η₁ := by
      rw [h_beta, hη₀]
      field_simp [hη₁.ne', hν.ne', (lt_min hα hτ).ne', hγ'.ne', hα.ne']
      ring
    rw [h_eq]
    have hmul := mul_le_mul_of_nonneg_left (hη₁_noise hM0)
      (by positivity : 0 ≤ 96 * τ * M ^ 2 / (νbar * min α τ * (γ : ℝ) ^ 2 * α))
    refine hmul.trans_eq ?_
    have hid : 96 * τ * M ^ 2 / (νbar * min α τ * (γ : ℝ) ^ 2 * α) *
        (min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) * ε ^ 2) =
        (min 1 ((γ : ℝ) ^ 2) / (γ : ℝ) ^ 2) * (ε ^ 2 / 8) := by
      field_simp [hν.ne', (lt_min hα hτ).ne', hγ'.ne', hα.ne', hτ.ne', hM0]
      ring
    rw [hid, min_one_sq_div_sq hγ']

private lemma dwc_telescoping_core {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ ψ : Hₓ → ℝ} {γ : ℝ≥0} {δ_ϕ δ_ψ F_star M : ℝ}
    {gPhi gPsi : Hₓ → Ξ → Hₓ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DWCAssumptions ϕ ψ γ δ_ϕ δ_ψ F_star M gPhi gPsi P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    {η₀ η₁ ε : ℝ} (hη₀_eq : η₀ = dwcTau γ (dwcAlpha γ δ_ϕ δ_ψ) * η₁) (hη₁_pos : 0 < η₁)
    (hη₁_phi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    (hη₁_psi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2)
    (hη₁_noise :
      let α := dwcAlpha γ δ_ϕ δ_ψ
      let τ := dwcTau γ α
      let νbar := smagNu γ α τ
      M ≠ 0 → η₁ ≤ min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) * ε ^ 2)
    (hε : 0 < ε) (x₀ xPhi₀ xPsi₀ : Hₓ) {T : ℕ} (hT_pos : 1 ≤ T)
    (h_init :
      let α := dwcAlpha γ δ_ϕ δ_ψ
      let τ := dwcTau γ α
      let νbar := smagNu γ α τ
      (moreauApprox γ ϕ ψ x₀ - F_star +
          dwcP0 ϕ ψ γ η₀ η₁ α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ) /
        (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8)) :
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, ‖(smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ (t + 1) ω).xPhi -
              TauCeti.proximalMap (fun z ↦ (ϕ z : EReal)) γ
                (smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ (t + 1) ω).xPsi -
              TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ
                (smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖moreauApproxGrad γ ϕ ψ
              (smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ t ω).x‖ ^ 2 ∂P))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      (∫ p : Ω × Fin T,
          (‖(smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ (p.2.1 + 1) p.1).xPhi -
              TauCeti.proximalMap (fun z ↦ (ϕ z : EReal)) γ
                (smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ p.2.1 p.1).x‖ ^ 2 +
            ‖(smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ (p.2.1 + 1) p.1).xPsi -
              TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ
                (smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ p.2.1 p.1).x‖ ^ 2 +
            ‖moreauApproxGrad γ ϕ ψ
                (smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ p.2.1 p.1).x‖ ^ 2)
          ∂(P.prod (unifFinMeasure T))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      IsNearlyEpsCritical (P.prod (unifFinMeasure T)) ϕ ψ ε
        (fun p ↦ (smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ (p.2.1 + 1) p.1).xPhi) ∧
      IsNearlyEpsCritical (P.prod (unifFinMeasure T)) ϕ ψ ε
        (fun p ↦ (smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ (p.2.1 + 1) p.1).xPsi) := by
  set α := dwcAlpha γ δ_ϕ δ_ψ
  set τ := dwcTau γ α
  set νbar := smagNu γ α τ
  obtain ⟨hα_pos, hα_phi, hα_psi⟩ := dwcAlpha_pos_and_bounds hγ hγϕ hγψ
  have hτ_pos : 0 < τ := by dsimp only [τ]; rw [dwcTau_def]; positivity
  have hν_pos : 0 < νbar := lt_min zero_lt_one (by positivity)
  have h_noise := dwc_noise_bound hγ hα_pos hτ_pos hν_pos hη₁_pos hη₀_eq hε hη₁_noise
  have h_init' :
      (moreauApprox γ (dmaxPhi (fun x (_ : ℝ) ↦ ϕ x) ({0} : Set ℝ))
            (dmaxPhi (fun x (_ : ℝ) ↦ ψ x) ({0} : Set ℝ)) x₀ - F_star +
          smagP0 (fun x (_ : ℝ) ↦ ϕ x) (fun x (_ : ℝ) ↦ ψ x) ({0} : Set ℝ) ({0} : Set ℝ)
            γ η₀ η₁ α x₀ xPhi₀ xPsi₀ (0 : ℝ) (0 : ℝ)
            (fun x _ η ↦ gPhi x η) (fun _ _ _ ↦ (0 : ℝ))
            (fun x _ η ↦ gPsi x η) (fun _ _ _ ↦ (0 : ℝ)) P ξ) /
        (smagNu γ α τ * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) := by
    rwa [dmaxPhi_const_singleton, dmaxPhi_const_singleton, smagP0_singleton_eq_dwcP0]
  have hcore := dmax_telescoping_core (dwcAssumptions_toDMaxAssumptions hAss hγ hγϕ hγψ)
    hγ hγϕ hγψ hα_pos hα_phi hα_psi le_rfl le_rfl hτ_pos le_rfl
    (fun h ↦ False.elim (lt_irrefl 0 h)) (fun h ↦ False.elim (lt_irrefl 0 h))
    hη₁_pos hη₁_phi hη₁_psi hη₀_eq hε x₀ xPhi₀ xPsi₀ (mem_singleton 0) (mem_singleton 0)
    hT_pos h_noise h_init'
  simp_rw [dmaxPhi_const_singleton, smagIter_singleton_eq_smagDWCIter] at hcore
  exact hcore

private lemma dwc_eta1_inv_eq {γ : ℝ≥0} {δ_ϕ δ_ψ α τ νbar L_F M ε : ℝ}
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (hα_pos : 0 < α) (hτ_pos : 0 < τ) (hν_pos : 0 < νbar) (hε : 0 < ε)
    (hη₁_eq :
      smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε =
        let etaNoise := if M = 0 then (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2
          else min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) * ε ^ 2
        min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
          (min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2) etaNoise)) :
    (smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε)⁻¹ =
      max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
        (max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ)))
          (if M = 0 then 0
           else 768 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α * ε ^ 2))) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hc_ϕ := inv_gamma_sub_pos_dwc hγ hγϕ
  have hc_ψ := inv_gamma_sub_pos_dwc hγ hγψ
  rw [hη₁_eq]
  dsimp only
  set a := (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2
  set b := (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have ha_inv : a⁻¹ = 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)) := by
    dsimp only [a]; field_simp [hγ'.ne', hc_ϕ.ne']
  have hb_inv : b⁻¹ = 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ)) := by
    dsimp only [b]; field_simp [hγ'.ne', hc_ψ.ne']
  by_cases hM0 : M = 0
  · simp only [hM0, ↓reduceIte]
    rw [min_left_comm a b a, min_self a, min_comm b a, inv_min_of_pos ha_pos hb_pos,
      ha_inv, hb_inv, max_eq_left (by positivity : 0 ≤ 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ)))]
  · simp only [hM0, ↓reduceIte]
    set d := min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) * ε ^ 2
    have hd_pos : 0 < d := by positivity
    rw [inv_min_of_pos ha_pos (lt_min hb_pos hd_pos), inv_min_of_pos hb_pos hd_pos,
      ha_inv, hb_inv]
    have hd_inv : d⁻¹ =
        768 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α * ε ^ 2) := by
      dsimp only [d]
      field_simp [hγ'.ne', (lt_min hα_pos hτ_pos).ne', hν_pos.ne', hα_pos.ne', hτ_pos.ne',
        hM0, hε.ne']
    rw [hd_inv]

/-- Detailed non-asymptotic convergence guarantee for Algorithm 2 (`smagDWCIter`) under
`DWCAssumptions`, using the repaired smoothness constant `smagLFRepaired γ δ_ϕ δ_ψ`. -/
theorem cor1_full {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ ψ : Hₓ → ℝ} {γ : ℝ≥0} {δ_ϕ δ_ψ F_star M : ℝ}
    {gPhi gPsi : Hₓ → Ξ → Hₓ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DWCAssumptions ϕ ψ γ δ_ϕ δ_ψ F_star M gPhi gPsi P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    {ε : ℝ} (hε : 0 < ε) (x₀ xPhi₀ xPsi₀ : Hₓ) {T : ℕ} (hT_pos : 1 ≤ T)
    (hT :
      let α := dwcAlpha γ δ_ϕ δ_ψ
      let τ := dwcTau γ α
      let νbar := smagNu γ α τ
      let L_F := smagLFRepaired γ δ_ϕ δ_ψ
      let η₁ := smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
      let η₀ := τ * η₁
      let P₀ := dwcP0 ϕ ψ γ η₀ η₁ α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ
      let F₀ := moreauApprox γ ϕ ψ x₀
      smagT γ δ_ϕ δ_ψ α τ νbar L_F F₀ F_star P₀ M ε ≤ (T : ℝ)) :
    let α := dwcAlpha γ δ_ϕ δ_ψ
    let τ := dwcTau γ α
    let νbar := smagNu γ α τ
    let L_F := smagLFRepaired γ δ_ϕ δ_ψ
    let η₁ := smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
    let η₀ := τ * η₁
    let pΦ := TauCeti.proximalMap (fun z ↦ (ϕ z : EReal)) γ
    let pΨ := TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ
    let s := smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ
    let μbar := P.prod (unifFinMeasure T)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖moreauApproxGrad γ ϕ ψ (s t ω).x‖ ^ 2 ∂P))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      (∫ p : Ω × Fin T,
          (‖(s (p.2.1 + 1) p.1).xPhi - pΦ (s p.2.1 p.1).x‖ ^ 2 +
            ‖(s (p.2.1 + 1) p.1).xPsi - pΨ (s p.2.1 p.1).x‖ ^ 2 +
            ‖moreauApproxGrad γ ϕ ψ (s p.2.1 p.1).x‖ ^ 2) ∂μbar) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      IsNearlyEpsCritical μbar ϕ ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPhi) ∧
      IsNearlyEpsCritical μbar ϕ ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPsi) := by
  dsimp only
  set α := dwcAlpha γ δ_ϕ δ_ψ
  set τ := dwcTau γ α
  set νbar := smagNu γ α τ
  set L_F := smagLFRepaired γ δ_ϕ δ_ψ
  set η₁ := smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
  set η₀ := τ * η₁
  set P₀ := dwcP0 ϕ ψ γ η₀ η₁ α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ
  set F₀ := moreauApprox γ ϕ ψ x₀
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  obtain ⟨hα_pos, hα_phi, hα_psi⟩ := dwcAlpha_pos_and_bounds hγ hγϕ hγψ
  change 0 < α at hα_pos
  have hc_ϕ := inv_gamma_sub_pos_dwc hγ hγϕ
  have hc_ψ := inv_gamma_sub_pos_dwc hγ hγψ
  have hτ_pos : 0 < τ := by dsimp only [τ]; rw [dwcTau_def]; positivity
  have hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4 := le_rfl
  have hν_pos : 0 < νbar := lt_min zero_lt_one (by positivity)
  have hLF_pos : 0 < L_F := smagLFRepaired_pos hγ hγϕ hγψ
  have hη₁_eq := smagEta1_eq_of_le_repaired (M := M) (ε := ε) (ν := νbar) hγ hAss.hδ_ϕ_nn
    hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi hτ_pos hτ_bd hLF_pos le_rfl
  have hη₁_pos : 0 < η₁ := by
    change 0 < smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
    rw [hη₁_eq]
    dsimp only
    refine lt_min (by positivity) (lt_min (by positivity) ?_)
    split_ifs <;> positivity
  have hη₁_phi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2 := by
    change smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε ≤ _
    rw [hη₁_eq]
    exact min_le_left _ _
  have hη₁_psi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2 := by
    change smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε ≤ _
    rw [hη₁_eq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hη₁_noise :
      M ≠ 0 → η₁ ≤ min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) * ε ^ 2 :=
    fun hM0 ↦ by
      change smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε ≤ _
      rw [hη₁_eq]
      dsimp only
      simp only [hM0, ↓reduceIte]
      exact (min_le_right _ _).trans (min_le_right _ _)
  have h_init :
      (F₀ - F_star + P₀) / (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) := by
    have hT_eq := smagT_eq_of_le_repaired (F₀ := F₀) (F_star := F_star) (P₀ := P₀) (M := M)
      (ε := ε) (ν := νbar) hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi hτ_pos
      hτ_bd hLF_pos le_rfl
    have h_inv_eta1 := dwc_eta1_inv_eq hγ hγϕ hγψ hα_pos hτ_pos hν_pos hε hη₁_eq
    have hT_rewrite :
        (16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2)) * η₁⁻¹ ≤
          (T : ℝ) := by
      have heq := hT_eq
      dsimp only at heq
      rw [← h_inv_eta1] at heq
      exact heq ▸ hT
    have h_beta_eq : min (η₁ * α / 2) (η₀ / 2) = η₁ * min α τ / 2 := by
      change min (η₁ * α / 2) (τ * η₁ / 2) = _
      exact beta_eq_mul_min hη₁_pos.le
    have hT_real : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
    have hβ_pos : 0 < min (η₁ * α / 2) (η₀ / 2) := by
      rw [h_beta_eq]
      exact div_pos (mul_pos hη₁_pos (lt_min hα_pos hτ_pos)) two_pos
    rw [div_le_iff₀ (mul_pos (mul_pos hν_pos hβ_pos) hT_real)]
    have hmul := mul_le_mul_of_nonneg_left hT_rewrite
      (by positivity : 0 ≤ min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16)
    have hid :
        min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16 *
          ((16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2)) *
            η₁⁻¹) = F₀ - F_star + P₀ := by
      field_simp [(lt_min zero_lt_one (sq_pos_of_pos (inv_pos.2 hγ'))).ne',
        (lt_min hα_pos hτ_pos).ne', hν_pos.ne', hε.ne', hη₁_pos.ne']
    have hid2 :
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) * (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) =
          (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16) * (T : ℝ) := by
      rw [h_beta_eq]
      ring
    calc F₀ - F_star + P₀
        = min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16 *
            ((16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2)) *
              η₁⁻¹) := hid.symm
      _ ≤ min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16 * (T : ℝ) := hmul
      _ = min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) *
            (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) := hid2.symm
  exact dwc_telescoping_core hAss hγ hγϕ hγψ rfl hη₁_pos hη₁_phi hη₁_psi hη₁_noise hε
    x₀ xPhi₀ xPsi₀ hT_pos h_init

/-- Smoothness-constant invariance for detailed Corollary 1: replacing `smagLFRepaired` with
`smagLFPaper γ δ_ϕ δ_ψ` leaves `η₁` and the `T` threshold identical and yields the exact same
convergence conclusion. -/
theorem cor1_full_paperLF {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ ψ : Hₓ → ℝ} {γ : ℝ≥0} {δ_ϕ δ_ψ F_star M : ℝ}
    {gPhi gPsi : Hₓ → Ξ → Hₓ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DWCAssumptions ϕ ψ γ δ_ϕ δ_ψ F_star M gPhi gPsi P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    {ε : ℝ} (hε : 0 < ε) (x₀ xPhi₀ xPsi₀ : Hₓ) {T : ℕ} (hT_pos : 1 ≤ T)
    (hT :
      let α := dwcAlpha γ δ_ϕ δ_ψ
      let τ := dwcTau γ α
      let νbar := smagNu γ α τ
      let L_F := smagLFPaper γ δ_ϕ δ_ψ
      let η₁ := smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
      let η₀ := τ * η₁
      let P₀ := dwcP0 ϕ ψ γ η₀ η₁ α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ
      let F₀ := moreauApprox γ ϕ ψ x₀
      smagT γ δ_ϕ δ_ψ α τ νbar L_F F₀ F_star P₀ M ε ≤ (T : ℝ)) :
    let α := dwcAlpha γ δ_ϕ δ_ψ
    let τ := dwcTau γ α
    let νbar := smagNu γ α τ
    let L_F := smagLFPaper γ δ_ϕ δ_ψ
    let η₁ := smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
    let η₀ := τ * η₁
    let pΦ := TauCeti.proximalMap (fun z ↦ (ϕ z : EReal)) γ
    let pΨ := TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ
    let s := smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ
    let μbar := P.prod (unifFinMeasure T)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖moreauApproxGrad γ ϕ ψ (s t ω).x‖ ^ 2 ∂P))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      (∫ p : Ω × Fin T,
          (‖(s (p.2.1 + 1) p.1).xPhi - pΦ (s p.2.1 p.1).x‖ ^ 2 +
            ‖(s (p.2.1 + 1) p.1).xPsi - pΨ (s p.2.1 p.1).x‖ ^ 2 +
            ‖moreauApproxGrad γ ϕ ψ (s p.2.1 p.1).x‖ ^ 2) ∂μbar) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      IsNearlyEpsCritical μbar ϕ ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPhi) ∧
      IsNearlyEpsCritical μbar ϕ ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPsi) := by
  dsimp only
  set α := dwcAlpha γ δ_ϕ δ_ψ
  set τ := dwcTau γ α
  set νbar := smagNu γ α τ
  obtain ⟨hα_pos, hα_phi, hα_psi⟩ := dwcAlpha_pos_and_bounds hγ hγϕ hγψ
  have hτ_pos : 0 < τ := by dsimp only [τ]; rw [dwcTau_def]; positivity
  have hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4 := le_rfl
  have hLF_rep_pos : 0 < smagLFRepaired γ δ_ϕ δ_ψ := smagLFRepaired_pos hγ hγϕ hγψ
  obtain ⟨hLF_pap_pos, hLF_pap_le⟩ := smagLFPaper_pos_and_le_repaired hγ hγϕ hγψ
  have h_eta_eq :
      smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFPaper γ δ_ϕ δ_ψ) M ε =
        smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFRepaired γ δ_ϕ δ_ψ) M ε := by
    rw [smagEta1_eq_of_le_repaired hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi
        hτ_pos hτ_bd hLF_pap_pos hLF_pap_le,
      smagEta1_eq_of_le_repaired hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi
        hτ_pos hτ_bd hLF_rep_pos le_rfl]
  have h_T_eq :
      smagT γ δ_ϕ δ_ψ α τ νbar (smagLFPaper γ δ_ϕ δ_ψ) (moreauApprox γ ϕ ψ x₀) F_star
          (dwcP0 ϕ ψ γ (τ * smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFPaper γ δ_ϕ δ_ψ) M ε)
            (smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFPaper γ δ_ϕ δ_ψ) M ε)
            α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ) M ε =
        smagT γ δ_ϕ δ_ψ α τ νbar (smagLFRepaired γ δ_ϕ δ_ψ) (moreauApprox γ ϕ ψ x₀) F_star
          (dwcP0 ϕ ψ γ (τ * smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFRepaired γ δ_ϕ δ_ψ) M ε)
            (smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFRepaired γ δ_ϕ δ_ψ) M ε)
            α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ) M ε := by
    rw [h_eta_eq,
      smagT_eq_of_le_repaired hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi
        hτ_pos hτ_bd hLF_pap_pos hLF_pap_le,
      smagT_eq_of_le_repaired hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi
        hτ_pos hτ_bd hLF_rep_pos le_rfl]
  rw [h_eta_eq]
  dsimp only at hT
  rw [h_T_eq] at hT
  exact cor1_full hAss hγ hγϕ hγψ hε x₀ xPhi₀ xPsi₀ hT_pos hT

private lemma dwc_p0_branch_bound {Hₓ Ξ Ω : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Ξ} {ξ : ℕ → Ω → Ξ}
    (hξ_law : HasLaw (ξ 0) ν P) {M : ℝ} (g : Hₓ → Ξ → Hₓ)
    (h_meas : Measurable (fun p : Hₓ × Ξ ↦ g p.1 p.2))
    (h_int : ∀ x, Integrable (fun η ↦ ‖g x η‖ ^ 2) ν)
    (h_bd : ∀ x, ∫ η, ‖g x η‖ ^ 2 ∂ν ≤ M ^ 2)
    {γ : ℝ≥0} (hγ : 0 < γ) {η₁ ηCap : ℝ} (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ ηCap)
    (x₀ u₀ uStar : Hₓ) :
    (∫ ω, ‖(u₀ - η₁ • (g u₀ (ξ 0 ω) + (γ : ℝ)⁻¹ • (u₀ - x₀))) - uStar‖ ^ 2 ∂P) ≤
      2 * ‖u₀ - uStar‖ ^ 2 + 4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2) := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw hξ_law
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hg0_meas : Measurable (fun η ↦ g u₀ η) :=
    h_meas.comp (measurable_const.prodMk measurable_id)
  let gfn : Ξ → ℝ := fun η ↦
    ‖(u₀ - η₁ • (g u₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))) - uStar‖ ^ 2
  have hcont : Continuous
      (fun z : Hₓ ↦ ‖(u₀ - η₁ • (z + (γ : ℝ)⁻¹ • (u₀ - x₀))) - uStar‖ ^ 2) :=
    ((continuous_const.sub (continuous_const.smul
      (continuous_id.add continuous_const))).sub continuous_const).norm.pow 2
  have hgfn_meas : Measurable gfn := hcont.measurable.comp hg0_meas
  have h_eq :
      (∫ ω, ‖(u₀ - η₁ • (g u₀ (ξ 0 ω) + (γ : ℝ)⁻¹ • (u₀ - x₀))) - uStar‖ ^ 2 ∂P) =
        ∫ η, gfn η ∂ν := by
    rw [← hξ_law.map_eq]
    exact (integral_map hξ_law.aemeasurable hgfn_meas.aestronglyMeasurable).symm
  have hpt : ∀ η, gfn η ≤ 2 * ‖u₀ - uStar‖ ^ 2 + 4 * η₁ ^ 2 * ‖g u₀ η‖ ^ 2 +
      4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2 := fun η ↦ by
    dsimp only [gfn]
    have hrew : (u₀ - η₁ • (g u₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))) - uStar =
        (u₀ - uStar) - η₁ • (g u₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀)) := by abel
    rw [hrew]
    have htri1 := norm_sub_le (u₀ - uStar) (η₁ • (g u₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀)))
    have h1 : ‖(u₀ - uStar) - η₁ • (g u₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))‖ ^ 2 ≤
        2 * ‖u₀ - uStar‖ ^ 2 +
          2 * ‖η₁ • (g u₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))‖ ^ 2 := by
      nlinarith only [htri1,
        sq_nonneg (‖u₀ - uStar‖ - ‖η₁ • (g u₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))‖),
        norm_nonneg ((u₀ - uStar) - η₁ • (g u₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀)))]
    have htri2 := norm_add_le (g u₀ η) ((γ : ℝ)⁻¹ • (u₀ - x₀))
    have h2 : ‖g u₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀)‖ ^ 2 ≤
        2 * ‖g u₀ η‖ ^ 2 + 2 * ‖(γ : ℝ)⁻¹ • (u₀ - x₀)‖ ^ 2 := by
      nlinarith only [htri2, sq_nonneg (‖g u₀ η‖ - ‖(γ : ℝ)⁻¹ • (u₀ - x₀)‖),
        norm_nonneg (g u₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))]
    rw [norm_smul, Real.norm_of_nonneg hη₁_pos.le, mul_pow] at h1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le), mul_pow] at h2
    nlinarith only [h1, h2, sq_nonneg η₁]
  have h_int1 : Integrable (fun _ : Ξ ↦ 2 * ‖u₀ - uStar‖ ^ 2) ν := integrable_const _
  have h_int2 : Integrable (fun η ↦ 4 * η₁ ^ 2 * ‖g u₀ η‖ ^ 2) ν :=
    (h_int u₀).const_mul _
  have h_int12 : Integrable (fun η ↦ 2 * ‖u₀ - uStar‖ ^ 2 +
      4 * η₁ ^ 2 * ‖g u₀ η‖ ^ 2) ν := h_int1.add h_int2
  have h_int3 : Integrable
      (fun _ : Ξ ↦ 4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2) ν := integrable_const _
  have hrhs_int : Integrable (fun η ↦ 2 * ‖u₀ - uStar‖ ^ 2 + 4 * η₁ ^ 2 * ‖g u₀ η‖ ^ 2 +
      4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2) ν := h_int12.add h_int3
  have hgfn_int : Integrable gfn ν := hrhs_int.mono' hgfn_meas.aestronglyMeasurable
    (Eventually.of_forall fun η ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt η)
  have hmono := integral_mono hgfn_int hrhs_int hpt
  have hrhs_split : ∫ η, (2 * ‖u₀ - uStar‖ ^ 2 + 4 * η₁ ^ 2 * ‖g u₀ η‖ ^ 2 +
        4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2) ∂ν =
      2 * ‖u₀ - uStar‖ ^ 2 + 4 * η₁ ^ 2 * (∫ η, ‖g u₀ η‖ ^ 2 ∂ν) +
        4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2 := by
    rw [integral_add h_int12 h_int3, integral_add h_int1 h_int2,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  have hbd_M := h_bd u₀
  have hη_sq : η₁ ^ 2 ≤ ηCap ^ 2 := pow_le_pow_left₀ hη₁_pos.le hη₁_le 2
  have h_nonneg : 0 ≤ M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2 := by positivity
  rw [h_eq]
  nlinarith only [hmono, hrhs_split, hbd_M, hη_sq, h_nonneg]

/-- Asymptotic `O(ε⁻⁴)` convergence guarantee for Algorithm 2 (`smagDWCIter`) under
`DWCAssumptions`: with `η₁ = C_η ε²` and `η₀ = τ η₁` (`0 < ε ≤ 1`), after `T ≥ C_T ε⁻⁴`
iterations both `x_ϕ^{\bar t}` and `x_ψ^{\bar t}` are nearly `ε`-critical points. -/
theorem cor1 {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ ψ : Hₓ → ℝ} {γ : ℝ≥0} {δ_ϕ δ_ψ F_star M : ℝ}
    {gPhi gPsi : Hₓ → Ξ → Hₓ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DWCAssumptions ϕ ψ γ δ_ϕ δ_ψ F_star M gPhi gPsi P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (x₀ xPhi₀ xPsi₀ : Hₓ) :
    ∃ τ C_η C_T : ℝ, 0 < τ ∧ 0 < C_η ∧ 1 ≤ C_T ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let η₁ := C_η * ε ^ 2
        let η₀ := τ * η₁
        ∀ T : ℕ, C_T * ε ^ (-4 : ℤ) ≤ (T : ℝ) →
          let s := smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ
          let μbar := P.prod (unifFinMeasure T)
          1 ≤ T ∧
            (∫ p : Ω × Fin T,
                (‖(s (p.2.1 + 1) p.1).xPhi -
                    TauCeti.proximalMap (fun z ↦ (ϕ z : EReal)) γ (s p.2.1 p.1).x‖ ^ 2 +
                  ‖(s (p.2.1 + 1) p.1).xPsi -
                    TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ (s p.2.1 p.1).x‖ ^ 2 +
                  ‖moreauApproxGrad γ ϕ ψ (s p.2.1 p.1).x‖ ^ 2) ∂μbar) ≤
              min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
            IsNearlyEpsCritical μbar ϕ ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPhi) ∧
            IsNearlyEpsCritical μbar ϕ ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPsi) := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw (hAss.hξ_law 0)
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set α := dwcAlpha γ δ_ϕ δ_ψ
  set τ := dwcTau γ α
  set νbar := smagNu γ α τ
  obtain ⟨hα_pos, hα_phi, hα_psi⟩ := dwcAlpha_pos_and_bounds hγ hγϕ hγψ
  have hc_ϕ := inv_gamma_sub_pos_dwc hγ hγϕ
  have hc_ψ := inv_gamma_sub_pos_dwc hγ hγψ
  have hτ_pos : 0 < τ := by dsimp only [τ]; rw [dwcTau_def]; positivity
  have hν_pos : 0 < νbar := lt_min zero_lt_one (by positivity)
  set ηCap : ℝ := min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2)
  have hηCap_pos : 0 < ηCap := lt_min (by positivity) (by positivity)
  set C_η : ℝ := if M = 0 then ηCap
    else min ηCap (min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2))
  have hC_η_pos : 0 < C_η := by
    dsimp only [C_η]
    split_ifs with hM0
    · exact hηCap_pos
    · exact lt_min hηCap_pos (by positivity)
  have hC_η_le : C_η ≤ ηCap := by
    dsimp only [C_η]
    split_ifs with hM0
    · exact le_rfl
    · exact min_le_left _ _
  set pΦ := TauCeti.proximalMap (fun z ↦ (ϕ z : EReal)) γ
  set pΨ := TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) γ
  set P0_max : ℝ := (2 * τ / ((γ : ℝ) ^ 2 * α)) *
    ((2 * ‖xPhi₀ - pΦ x₀‖ ^ 2 + 4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖xPhi₀ - x₀‖ ^ 2)) +
      (2 * ‖xPsi₀ - pΨ x₀‖ ^ 2 + 4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖xPsi₀ - x₀‖ ^ 2)))
  set F₀ := moreauApprox γ ϕ ψ x₀
  set C_T : ℝ := max 1 (16 * (F₀ - F_star + P0_max) /
    (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η))
  refine ⟨τ, C_η, C_T, hτ_pos, hC_η_pos, le_max_left _ _, fun ε hε hε1 T hT_bd ↦ ?_⟩
  have hε_neg4 : 1 ≤ ε ^ (-4 : ℤ) := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    exact (one_le_inv₀ (pow_pos hε 4)).2 (pow_le_one₀ hε.le hε1)
  have hT_real : 1 ≤ (T : ℝ) :=
    (le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε_neg4 zero_le_one)
      (mul_le_mul_of_nonneg_right (le_max_left 1 _) (by positivity))).trans hT_bd
  have hT_pos : 1 ≤ T := by exact_mod_cast hT_real
  set η₁ := C_η * ε ^ 2
  set η₀ := τ * η₁
  have hε_sq_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hη₁_pos : 0 < η₁ := mul_pos hC_η_pos (sq_pos_of_pos hε)
  have hη₁_le_cap : η₁ ≤ ηCap :=
    (mul_le_mul_of_nonneg_right hC_η_le (sq_nonneg ε)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε_sq_le1 hηCap_pos.le)
  have hη₁_phi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2 := hη₁_le_cap.trans (min_le_left _ _)
  have hη₁_psi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2 := hη₁_le_cap.trans (min_le_right _ _)
  have hη₁_noise :
      M ≠ 0 → η₁ ≤ min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) * ε ^ 2 :=
    fun hM0 ↦ by
      have hC_le : C_η ≤ min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) := by
        dsimp only [C_η]
        split_ifs with h0
        · exact absurd h0 hM0
        · exact min_le_right _ _
      exact mul_le_mul_of_nonneg_right hC_le (sq_nonneg ε)
  have hP0_le_max : dwcP0 ϕ ψ γ η₀ η₁ α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ ≤ P0_max := by
    have h_phi_b := dwc_p0_branch_bound (hAss.hξ_law 0) gPhi hAss.h_meas_gPhi
      hAss.h_int_gPhi hAss.h_bd_gPhi hγ hη₁_pos hη₁_le_cap x₀ xPhi₀ (pΦ x₀)
    have h_psi_b := dwc_p0_branch_bound (hAss.hξ_law 0) gPsi hAss.h_meas_gPsi
      hAss.h_int_gPsi hAss.h_bd_gPsi hγ hη₁_pos hη₁_le_cap x₀ xPsi₀ (pΨ x₀)
    rw [dwcP0_def]
    dsimp only
    have hcoeff_eq : 2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α) = 2 * τ / ((γ : ℝ) ^ 2 * α) := by
      change 2 * (τ * η₁) / (η₁ * (γ : ℝ) ^ 2 * α) = _
      field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne']
    rw [hcoeff_eq]
    have h_sum_le := add_le_add h_phi_b h_psi_b
    exact mul_le_mul_of_nonneg_left h_sum_le (by positivity)
  have h_init :
      (F₀ - F_star + dwcP0 ϕ ψ γ η₀ η₁ α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ) /
        (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) := by
    have h_beta_eq : min (η₁ * α / 2) (η₀ / 2) = η₁ * min α τ / 2 := by
      change min (η₁ * α / 2) (τ * η₁ / 2) = _
      exact beta_eq_mul_min hη₁_pos.le
    have hβ_pos : 0 < min (η₁ * α / 2) (η₀ / 2) := by
      rw [h_beta_eq]
      exact div_pos (mul_pos hη₁_pos (lt_min hα_pos hτ_pos)) two_pos
    have hCT_ge : 16 * (F₀ - F_star + P0_max) /
        (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η) ≤ C_T := le_max_right _ _
    have hT_ge_exp : (16 * (F₀ - F_star + P0_max) /
        (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η)) * ε ^ (-4 : ℤ) ≤ (T : ℝ) :=
      (mul_le_mul_of_nonneg_right hCT_ge (by positivity)).trans hT_bd
    have h_num_le : F₀ - F_star + dwcP0 ϕ ψ γ η₀ η₁ α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ ≤
        F₀ - F_star + P0_max := by linarith only [hP0_le_max]
    rw [div_le_iff₀ (mul_pos (mul_pos hν_pos hβ_pos) (zero_lt_one.trans_le hT_real))]
    have hden_pos : 0 < min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hT_ge_exp hden_pos.le
    have hε4 : ε ^ 4 * ε ^ (-4 : ℤ) = 1 := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_pos hε 4).ne']
    have hid1 : (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16) *
        ((16 * (F₀ - F_star + P0_max) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η)) *
          ε ^ (-4 : ℤ)) = F₀ - F_star + P0_max := by
      calc (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16) *
            ((16 * (F₀ - F_star + P0_max) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η)) *
              ε ^ (-4 : ℤ))
          = (F₀ - F_star + P0_max) *
              ((min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η /
                  (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η)) *
                (ε ^ 4 * ε ^ (-4 : ℤ))) := by ring
        _ = F₀ - F_star + P0_max := by
            rw [div_self (by positivity : min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η ≠ 0),
              hε4, mul_one, mul_one]
    have hid2 :
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) * (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) =
          (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16) * (T : ℝ) := by
      rw [h_beta_eq]
      change min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) *
          (νbar * ((C_η * ε ^ 2) * min α τ / 2) * (T : ℝ)) = _
      ring
    calc F₀ - F_star + dwcP0 ϕ ψ γ η₀ η₁ α x₀ xPhi₀ xPsi₀ gPhi gPsi P ξ
        ≤ F₀ - F_star + P0_max := h_num_le
      _ = (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16) *
            ((16 * (F₀ - F_star + P0_max) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η)) *
              ε ^ (-4 : ℤ)) := hid1.symm
      _ ≤ (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16) * (T : ℝ) := hmul
      _ = min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) * (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) :=
          hid2.symm
  have hcore := dwc_telescoping_core hAss hγ hγϕ hγψ rfl hη₁_pos hη₁_phi hη₁_psi hη₁_noise hε
    x₀ xPhi₀ xPsi₀ hT_pos h_init
  exact ⟨hT_pos, hcore.2.1, hcore.2.2.1, hcore.2.2.2⟩

end Corollary1

end Papers.arxiv_2405_18577

end
