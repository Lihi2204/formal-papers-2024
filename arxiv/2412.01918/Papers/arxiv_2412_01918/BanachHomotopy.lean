module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Banach Homotopy Continuation and Approximate Newton Existence

This module formalizes Section 2.1 of Joseph W. Jerome's paper
*Linear Reduction and Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex
Domains* (`arXiv:2412.01918v1`), establishing the existence of a homotopy solution curve
`u(λ)` in an open ball `B_r(u₀)` of a Banach space `X` via a partitioned
predictor–approximate-Newton method under standard Lean axioms.

## Main Definitions and Results

* `Papers.«arxiv-2412.01918».IsHomotopyAdmissible`: admissibility conditions (Definition 2.1) for a
  parameter-dependent nonlinear operator `F : X → ℝ → Z` on `closure U ×ˢ Λ`, including partial
  Fréchet differentiability, global Lipschitz continuity of the partial derivatives `F_w` and
  `F_mu` in operator norm, and existence of an approximate right inverse `H` satisfying the
  residual and uniform bound conditions.
* `Papers.«arxiv-2412.01918».quadratic_remainder_bound`: quadratic Taylor remainder bound
  (Remark 2.1) derived via the one-dimensional Fundamental Theorem of Calculus along line segments.
* `Papers.«arxiv-2412.01918».exists_homotopy_solution_curve_of_bound` and
  `Papers.«arxiv-2412.01918».exists_homotopy_solution_curve`: existence of a solution curve
  `u : ℝ → X` with `u λ ∈ Metric.ball u₀ r` and `F (u λ) λ = 0` for all `λ ∈ Set.Icc λ₀ λ₁`
  (Theorem 2.1).
-/

public section

namespace Papers.arxiv_2412_01918

section Admissibility

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Definition 2.1 (`\label{hypotheses}`, `\label{Lip}`, `\label{Inv}`, `\label{BInv}`):
Admissibility conditions for homotopy continuation of `F : X → ℝ → Z` on `closure U ×ˢ Λ`,
requiring open connected `U ⊆ X`, bounded connected closed `Λ ⊆ ℝ`, partial Fréchet
derivatives `F_w` and `F_mu` on `closure U ×ˢ Λ` with global Lipschitz constant `C ≥ 0`, and
an approximate right inverse `H` with uniform constant `M ≥ 0`. -/
@[expose]
def IsHomotopyAdmissible (U : Set X) (Λ : Set ℝ) (F : X → ℝ → Z)
    (F_w : X → ℝ → (X →L[ℝ] Z)) (F_mu : X → ℝ → (ℝ →L[ℝ] Z))
    (H : X → ℝ → Z → X) (C M : ℝ) : Prop :=
  IsOpen U ∧ IsConnected U ∧
  Bornology.IsBounded Λ ∧ IsConnected Λ ∧ IsClosed Λ ∧
  0 ≤ C ∧ 0 ≤ M ∧
  (∀ w ∈ closure U, ∀ mu ∈ Λ,
    HasFDerivWithinAt (fun v ↦ F v mu) (F_w w mu) (closure U) w) ∧
  (∀ w ∈ closure U, ∀ mu ∈ Λ,
    HasFDerivWithinAt (fun lam ↦ F w lam) (F_mu w mu) Λ mu) ∧
  (∀ v ∈ closure U, ∀ w ∈ closure U, ∀ lam ∈ Λ, ∀ mu ∈ Λ,
    ‖F_w v lam - F_w w mu‖ ≤ C * Real.sqrt (‖v - w‖ ^ 2 + |lam - mu| ^ 2)) ∧
  (∀ v ∈ closure U, ∀ w ∈ closure U, ∀ lam ∈ Λ, ∀ mu ∈ Λ,
    ‖F_mu v lam - F_mu w mu‖ ≤ C * Real.sqrt (‖v - w‖ ^ 2 + |lam - mu| ^ 2)) ∧
  (∀ w ∈ closure U, ∀ mu ∈ Λ, ∀ z : Z,
    ‖F_w w mu (H w mu z) - z‖ ≤ M * ‖F w mu‖ * ‖z‖ ∧ ‖H w mu z‖ ≤ M * ‖z‖)

/-- Unapplied definitional unfolding for `IsHomotopyAdmissible`. -/
theorem isHomotopyAdmissible_def :
    @IsHomotopyAdmissible X Z _ _ _ _ =
      fun U Λ F F_w F_mu H C M ↦
        IsOpen U ∧ IsConnected U ∧
        Bornology.IsBounded Λ ∧ IsConnected Λ ∧ IsClosed Λ ∧
        0 ≤ C ∧ 0 ≤ M ∧
        (∀ w ∈ closure U, ∀ mu ∈ Λ,
          HasFDerivWithinAt (fun v ↦ F v mu) (F_w w mu) (closure U) w) ∧
        (∀ w ∈ closure U, ∀ mu ∈ Λ,
          HasFDerivWithinAt (fun lam ↦ F w lam) (F_mu w mu) Λ mu) ∧
        (∀ v ∈ closure U, ∀ w ∈ closure U, ∀ lam ∈ Λ, ∀ mu ∈ Λ,
          ‖F_w v lam - F_w w mu‖ ≤ C * Real.sqrt (‖v - w‖ ^ 2 + |lam - mu| ^ 2)) ∧
        (∀ v ∈ closure U, ∀ w ∈ closure U, ∀ lam ∈ Λ, ∀ mu ∈ Λ,
          ‖F_mu v lam - F_mu w mu‖ ≤ C * Real.sqrt (‖v - w‖ ^ 2 + |lam - mu| ^ 2)) ∧
        (∀ w ∈ closure U, ∀ mu ∈ Λ, ∀ z : Z,
          ‖F_w w mu (H w mu z) - z‖ ≤ M * ‖F w mu‖ * ‖z‖ ∧ ‖H w mu z‖ ≤ M * ‖z‖) :=
  rfl

/-- Characterization of `IsHomotopyAdmissible`. -/
@[simp]
theorem isHomotopyAdmissible_iff (U : Set X) (Λ : Set ℝ) (F : X → ℝ → Z)
    (F_w : X → ℝ → (X →L[ℝ] Z)) (F_mu : X → ℝ → (ℝ →L[ℝ] Z))
    (H : X → ℝ → Z → X) (C M : ℝ) :
    IsHomotopyAdmissible U Λ F F_w F_mu H C M ↔
      IsOpen U ∧ IsConnected U ∧
      Bornology.IsBounded Λ ∧ IsConnected Λ ∧ IsClosed Λ ∧
      0 ≤ C ∧ 0 ≤ M ∧
      (∀ w ∈ closure U, ∀ mu ∈ Λ,
        HasFDerivWithinAt (fun v ↦ F v mu) (F_w w mu) (closure U) w) ∧
      (∀ w ∈ closure U, ∀ mu ∈ Λ,
        HasFDerivWithinAt (fun lam ↦ F w lam) (F_mu w mu) Λ mu) ∧
      (∀ v ∈ closure U, ∀ w ∈ closure U, ∀ lam ∈ Λ, ∀ mu ∈ Λ,
        ‖F_w v lam - F_w w mu‖ ≤ C * Real.sqrt (‖v - w‖ ^ 2 + |lam - mu| ^ 2)) ∧
      (∀ v ∈ closure U, ∀ w ∈ closure U, ∀ lam ∈ Λ, ∀ mu ∈ Λ,
        ‖F_mu v lam - F_mu w mu‖ ≤ C * Real.sqrt (‖v - w‖ ^ 2 + |lam - mu| ^ 2)) ∧
      (∀ w ∈ closure U, ∀ mu ∈ Λ, ∀ z : Z,
        ‖F_w w mu (H w mu z) - z‖ ≤ M * ‖F w mu‖ * ‖z‖ ∧ ‖H w mu z‖ ≤ M * ‖z‖) :=
  Iff.rfl

end Admissibility

section QuadraticRemainder

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

private lemma sqrt_sq_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg ha hb, ?_⟩
  nlinarith [mul_nonneg ha hb]

omit [CompleteSpace Z] in
private lemma segment_fderiv_continuousOn {U : Set X} {F_w : X → (X →L[ℝ] Z)}
    {C : ℝ} (hC : 0 ≤ C) {K : Set X} (hK : Convex ℝ K) (hKU : K ⊆ closure U)
    (hLip : ∀ x ∈ closure U, ∀ y ∈ closure U, ‖F_w x - F_w y‖ ≤ C * ‖x - y‖)
    {v w : X} (hv : v ∈ K) (hw : w ∈ K) :
    ContinuousOn (fun s : ℝ ↦ F_w (v + s • (w - v)) (w - v)) (Set.Icc 0 1) := by
  let γ : ℝ → X := fun s ↦ v + s • (w - v)
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ closure U := by
    intro s hs
    have hmem : (1 - s) • v + s • w ∈ K :=
      hK hv hw (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have heq : (1 - s) • v + s • w = γ s := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    exact hKU (heq ▸ hmem)
  rw [Metric.continuousOn_iff]
  intro s₁ hs₁ ε hε
  let L : ℝ := C * ‖w - v‖ ^ 2 + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun s₂ hs₂ hdist ↦ ?_⟩
  have hdiff : γ s₂ - γ s₁ = (s₂ - s₁) • (w - v) := by
    simp only [γ, sub_smul]
    abel
  have hnorm1 : ‖F_w (γ s₂) (w - v) - F_w (γ s₁) (w - v)‖ ≤
      ‖F_w (γ s₂) - F_w (γ s₁)‖ * ‖w - v‖ :=
    ContinuousLinearMap.le_opNorm (F_w (γ s₂) - F_w (γ s₁)) (w - v)
  have hnorm2 : ‖F_w (γ s₂) - F_w (γ s₁)‖ ≤ C * ‖γ s₂ - γ s₁‖ :=
    hLip (γ s₂) (hγ_mem s₂ hs₂) (γ s₁) (hγ_mem s₁ hs₁)
  have hnorm3 : ‖γ s₂ - γ s₁‖ = dist s₂ s₁ * ‖w - v‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, Real.dist_eq]
  have hbound : dist (F_w (γ s₂) (w - v)) (F_w (γ s₁) (w - v)) ≤ L * dist s₂ s₁ := by
    rw [dist_eq_norm]
    calc ‖F_w (γ s₂) (w - v) - F_w (γ s₁) (w - v)‖
        ≤ ‖F_w (γ s₂) - F_w (γ s₁)‖ * ‖w - v‖ := hnorm1
      _ ≤ (C * ‖γ s₂ - γ s₁‖) * ‖w - v‖ :=
          mul_le_mul_of_nonneg_right hnorm2 (norm_nonneg _)
      _ = (C * (dist s₂ s₁ * ‖w - v‖)) * ‖w - v‖ := by rw [hnorm3]
      _ = (C * ‖w - v‖ ^ 2) * dist s₂ s₁ := by ring
      _ ≤ L * dist s₂ s₁ :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  calc dist (F_w (γ s₂) (w - v)) (F_w (γ s₁) (w - v))
      ≤ L * dist s₂ s₁ := hbound
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

omit [CompleteSpace Z] in
private lemma param_fderiv_continuousOn {Λ : Set ℝ} {G_mu : ℝ → (ℝ →L[ℝ] Z)}
    {C : ℝ} (hC : 0 ≤ C) (hΛ : Convex ℝ Λ)
    (hLip : ∀ r₁ ∈ Λ, ∀ r₂ ∈ Λ, ‖G_mu r₁ - G_mu r₂‖ ≤ C * |r₁ - r₂|)
    {lam mu : ℝ} (hlam : lam ∈ Λ) (hmu : mu ∈ Λ) :
    ContinuousOn (fun t : ℝ ↦ G_mu (lam + t * (mu - lam)) (mu - lam)) (Set.Icc 0 1) := by
  let η : ℝ → ℝ := fun t ↦ lam + t * (mu - lam)
  have hη_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t ∈ Λ := by
    intro t ht
    have hmem : (1 - t) • lam + t • mu ∈ Λ :=
      hΛ hlam hmu (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • lam + t • mu = η t := by
      simp only [η, smul_eq_mul]
      ring
    exact heq ▸ hmem
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  let L : ℝ := C * |mu - lam| ^ 2 + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun t₂ ht₂ hdist ↦ ?_⟩
  have hdiff : η t₂ - η t₁ = (t₂ - t₁) * (mu - lam) := by
    simp only [η]
    ring
  have hnorm1 : ‖G_mu (η t₂) (mu - lam) - G_mu (η t₁) (mu - lam)‖ ≤
      ‖G_mu (η t₂) - G_mu (η t₁)‖ * ‖mu - lam‖ :=
    ContinuousLinearMap.le_opNorm (G_mu (η t₂) - G_mu (η t₁)) (mu - lam)
  have hnorm2 : ‖G_mu (η t₂) - G_mu (η t₁)‖ ≤ C * |η t₂ - η t₁| :=
    hLip (η t₂) (hη_mem t₂ ht₂) (η t₁) (hη_mem t₁ ht₁)
  have hnorm3 : |η t₂ - η t₁| = dist t₂ t₁ * |mu - lam| := by
    rw [hdiff, abs_mul, Real.dist_eq]
  have hbound : dist (G_mu (η t₂) (mu - lam)) (G_mu (η t₁) (mu - lam)) ≤ L * dist t₂ t₁ := by
    rw [Real.norm_eq_abs] at hnorm1
    rw [dist_eq_norm]
    calc ‖G_mu (η t₂) (mu - lam) - G_mu (η t₁) (mu - lam)‖
        ≤ ‖G_mu (η t₂) - G_mu (η t₁)‖ * |mu - lam| := hnorm1
      _ ≤ (C * |η t₂ - η t₁|) * |mu - lam| :=
          mul_le_mul_of_nonneg_right hnorm2 (abs_nonneg _)
      _ = (C * (dist t₂ t₁ * |mu - lam|)) * |mu - lam| := by rw [hnorm3]
      _ = (C * |mu - lam| ^ 2) * dist t₂ t₁ := by ring
      _ ≤ L * dist t₂ t₁ :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  calc dist (G_mu (η t₂) (mu - lam)) (G_mu (η t₁) (mu - lam))
      ≤ L * dist t₂ t₁ := hbound
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma intervalIntegral_fderiv_segment {U : Set X} {F : X → Z} {F_w : X → (X →L[ℝ] Z)}
    {C : ℝ} (hC : 0 ≤ C) {K : Set X} (hK : Convex ℝ K) (hKU : K ⊆ closure U)
    (hFw : ∀ x ∈ closure U, HasFDerivWithinAt F (F_w x) (closure U) x)
    (hLip : ∀ x ∈ closure U, ∀ y ∈ closure U, ‖F_w x - F_w y‖ ≤ C * ‖x - y‖)
    {v w : X} (hv : v ∈ K) (hw : w ∈ K) :
    ∫ s in (0 : ℝ)..1, F_w (v + s • (w - v)) (w - v) = F w - F v := by
  let γ : ℝ → X := fun s ↦ v + s • (w - v)
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ closure U := by
    intro s hs
    have hmem : (1 - s) • v + s • w ∈ K :=
      hK hv hw (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have heq : (1 - s) • v + s • w = γ s := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    exact hKU (heq ▸ hmem)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (w - v) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ ↦ t • (w - v)) ((1 : ℝ) • (w - v)) s :=
      (hasDerivAt_id s).smul_const (w - v)
    simpa [γ] using h1.const_add v
  have hcomp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ F (γ t)) (F_w (γ s) (w - v)) (Set.Icc 0 1) s := by
    intro s hs
    exact HasFDerivWithinAt.comp_hasDerivWithinAt s
      (hFw (γ s) (hγ_mem s hs)) (hγ_deriv s).hasDerivWithinAt (fun t ht ↦ hγ_mem t ht)
  have hcont : ContinuousOn (fun t ↦ F (γ t)) (Set.Icc 0 1) :=
    fun s hs ↦ (hcomp s hs).continuousWithinAt
  have hderiv_open : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ F (γ t)) (F_w (γ s) (w - v)) s := by
    intro s hs
    have hsub := (hcomp s (Set.Ioo_subset_Icc_self hs)).mono Set.Ioo_subset_Icc_self
    exact hsub.hasDerivAt (Ioo_mem_nhds hs.1 hs.2)
  have hg_cont : ContinuousOn (fun s ↦ F_w (γ s) (w - v)) (Set.uIcc 0 1) :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸
      segment_fderiv_continuousOn hC hK hKU hLip hv hw
  have hmem0 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩
  have hmem1 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin 1 (Set.Iio 1) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩⟩
  have htend0 : Filter.Tendsto (fun t ↦ F (γ t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F (γ 0))) :=
    (hcont 0 (Set.left_mem_Icc.mpr zero_le_one)).mono_left (nhdsWithin_le_of_mem hmem0)
  have htend1 : Filter.Tendsto (fun t ↦ F (γ t)) (nhdsWithin 1 (Set.Iio 1)) (nhds (F (γ 1))) :=
    (hcont 1 (Set.right_mem_Icc.mpr zero_le_one)).mono_left (nhdsWithin_le_of_mem hmem1)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one hderiv_open hg_cont.intervalIntegrable htend0 htend1
  simpa [γ] using hint

private lemma intervalIntegral_param_segment {Λ : Set ℝ} {G : ℝ → Z} {G_mu : ℝ → (ℝ →L[ℝ] Z)}
    {C : ℝ} (hC : 0 ≤ C) (hΛ : Convex ℝ Λ)
    (hGmu : ∀ mu ∈ Λ, HasFDerivWithinAt G (G_mu mu) Λ mu)
    (hLip : ∀ r₁ ∈ Λ, ∀ r₂ ∈ Λ, ‖G_mu r₁ - G_mu r₂‖ ≤ C * |r₁ - r₂|)
    {lam mu : ℝ} (hlam : lam ∈ Λ) (hmu : mu ∈ Λ) :
    ∫ t in (0 : ℝ)..1, G_mu (lam + t * (mu - lam)) (mu - lam) = G mu - G lam := by
  let η : ℝ → ℝ := fun t ↦ lam + t * (mu - lam)
  have hη_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t ∈ Λ := by
    intro t ht
    have hmem : (1 - t) • lam + t • mu ∈ Λ :=
      hΛ hlam hmu (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • lam + t • mu = η t := by
      simp only [η, smul_eq_mul]
      ring
    exact heq ▸ hmem
  have hη_deriv : ∀ t : ℝ, HasDerivAt η (mu - lam) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (mu - lam)) (1 * (mu - lam)) t :=
      (hasDerivAt_id t).mul_const (mu - lam)
    simpa [η] using h1.const_add lam
  have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ G (η s)) (G_mu (η t) (mu - lam)) (Set.Icc 0 1) t := by
    intro t ht
    exact HasFDerivWithinAt.comp_hasDerivWithinAt t
      (hGmu (η t) (hη_mem t ht)) (hη_deriv t).hasDerivWithinAt (fun s hs ↦ hη_mem s hs)
  have hcont : ContinuousOn (fun s ↦ G (η s)) (Set.Icc 0 1) :=
    fun t ht ↦ (hcomp t ht).continuousWithinAt
  have hderiv_open : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ G (η s)) (G_mu (η t) (mu - lam)) t := by
    intro t ht
    have hsub := (hcomp t (Set.Ioo_subset_Icc_self ht)).mono Set.Ioo_subset_Icc_self
    exact hsub.hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
  have hg_cont : ContinuousOn (fun t ↦ G_mu (η t) (mu - lam)) (Set.uIcc 0 1) :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸
      param_fderiv_continuousOn hC hΛ hLip hlam hmu
  have hmem0 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩
  have hmem1 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin 1 (Set.Iio 1) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩⟩
  have htend0 : Filter.Tendsto (fun s ↦ G (η s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G (η 0))) :=
    (hcont 0 (Set.left_mem_Icc.mpr zero_le_one)).mono_left (nhdsWithin_le_of_mem hmem0)
  have htend1 : Filter.Tendsto (fun s ↦ G (η s)) (nhdsWithin 1 (Set.Iio 1)) (nhds (G (η 1))) :=
    (hcont 1 (Set.right_mem_Icc.mpr zero_le_one)).mono_left (nhdsWithin_le_of_mem hmem1)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one hderiv_open hg_cont.intervalIntegrable htend0 htend1
  simpa [η] using hint

/-- Remark 2.1 (`\label{QR}`): Quadratic remainder bound for `F` on convex subsets
`K ⊆ closure U` and `Λ ⊆ ℝ` under `IsHomotopyAdmissible`. -/
theorem quadratic_remainder_bound {U : Set X} {Λ : Set ℝ} {F : X → ℝ → Z}
    {F_w : X → ℝ → (X →L[ℝ] Z)} {F_mu : X → ℝ → (ℝ →L[ℝ] Z)}
    {H : X → ℝ → Z → X} {C M : ℝ}
    (hadm : IsHomotopyAdmissible U Λ F F_w F_mu H C M)
    {K : Set X} (hK : Convex ℝ K) (hKU : K ⊆ closure U) (hΛ : Convex ℝ Λ)
    {v w : X} (hv : v ∈ K) (hw : w ∈ K) {lam mu : ℝ} (hlam : lam ∈ Λ) (hmu : mu ∈ Λ) :
    ‖F w mu - F v lam - F_w v lam (w - v) - F_mu v lam (mu - lam)‖ ≤
      C * (‖v - w‖ ^ 2 + (lam - mu) ^ 2) := by
  obtain ⟨_, _, _, _, _, hC, _, hFw, hFmu, hLipW, hLipMu, _⟩ := hadm
  have hLipW_lam : ∀ x ∈ closure U, ∀ y ∈ closure U,
      ‖F_w x lam - F_w y lam‖ ≤ C * ‖x - y‖ := by
    intro x hx y hy
    simpa [sub_self, abs_zero, Real.sqrt_sq (norm_nonneg (x - y))] using
      hLipW x hx y hy lam hlam lam hlam
  have hLipMu_w : ∀ r₁ ∈ Λ, ∀ r₂ ∈ Λ,
      ‖F_mu w r₁ - F_mu w r₂‖ ≤ C * |r₁ - r₂| := by
    intro r₁ hr₁ r₂ hr₂
    have h := hLipMu w (hKU hw) w (hKU hw) r₁ hr₁ r₂ hr₂
    simpa [sub_self, norm_zero, Real.sqrt_sq_eq_abs] using h
  have hftc1 : ∫ s in (0 : ℝ)..1, F_w (v + s • (w - v)) lam (w - v) = F w lam - F v lam :=
    intervalIntegral_fderiv_segment hC hK hKU (fun x hx ↦ hFw x hx lam hlam) hLipW_lam hv hw
  have hftc2 : ∫ t in (0 : ℝ)..1, F_mu w (lam + t * (mu - lam)) (mu - lam) = F w mu - F w lam :=
    intervalIntegral_param_segment hC hΛ (fun r hr ↦ hFmu w (hKU hw) r hr) hLipMu_w hlam hmu
  let g₁ : ℝ → Z := fun s ↦ (F_w (v + s • (w - v)) lam - F_w v lam) (w - v)
  let g₂ : ℝ → Z := fun t ↦ (F_mu w (lam + t * (mu - lam)) - F_mu v lam) (mu - lam)
  have hseg1_cont : ContinuousOn (fun s : ℝ ↦ F_w (v + s • (w - v)) lam (w - v)) (Set.uIcc 0 1) :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸
      segment_fderiv_continuousOn hC hK hKU hLipW_lam hv hw
  have hseg2_cont : ContinuousOn (fun t : ℝ ↦ F_mu w (lam + t * (mu - lam)) (mu - lam))
      (Set.uIcc 0 1) :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸
      param_fderiv_continuousOn hC hΛ hLipMu_w hlam hmu
  have hint1 : ∫ s in (0 : ℝ)..1, g₁ s = (F w lam - F v lam) - F_w v lam (w - v) := by
    have hsub := intervalIntegral.integral_sub
      hseg1_cont.intervalIntegrable
      ((continuous_const (y := F_w v lam (w - v))).intervalIntegrable
        (μ := MeasureTheory.volume) 0 1)
    rw [← hftc1]
    simpa [g₁] using hsub
  have hint2 : ∫ t in (0 : ℝ)..1, g₂ t = (F w mu - F w lam) - F_mu v lam (mu - lam) := by
    have hsub := intervalIntegral.integral_sub
      hseg2_cont.intervalIntegrable
      ((continuous_const (y := F_mu v lam (mu - lam))).intervalIntegrable
        (μ := MeasureTheory.volume) 0 1)
    rw [← hftc2]
    simpa [g₂] using hsub
  have hint_id : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
      intro s _
      simpa using (hasDerivAt_pow 2 s).div_const 2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id'.intervalIntegrable 0 1)
    linarith [show ((1 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) = 1 / 2 by norm_num]
  have hrem_eq : F w mu - F v lam - F_w v lam (w - v) - F_mu v lam (mu - lam) =
      (∫ s in (0 : ℝ)..1, g₁ s) + (∫ t in (0 : ℝ)..1, g₂ t) := by
    rw [hint1, hint2]
    abel
  have hbound1 : ‖∫ s in (0 : ℝ)..1, g₁ s‖ ≤ (C * ‖v - w‖ ^ 2) * (1 / 2) := by
    have hle : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖g₁ s‖ ≤ (C * ‖v - w‖ ^ 2) * s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hmem : v + s • (w - v) ∈ closure U := by
        have hm : (1 - s) • v + s • w ∈ K :=
          hK hv hw (sub_nonneg.mpr hs.2) hs0 (sub_add_cancel 1 s)
        have heq : (1 - s) • v + s • w = v + s • (w - v) := by
          simp only [sub_smul, one_smul, smul_sub]
          abel
        exact hKU (heq ▸ hm)
      have h1 : ‖g₁ s‖ ≤ ‖F_w (v + s • (w - v)) lam - F_w v lam‖ * ‖w - v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖F_w (v + s • (w - v)) lam - F_w v lam‖ ≤ C * ‖(v + s • (w - v)) - v‖ :=
        hLipW_lam (v + s • (w - v)) hmem v (hKU hv)
      have h3 : ‖(v + s • (w - v)) - v‖ = s * ‖v - w‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0, norm_sub_rev]
      calc ‖g₁ s‖
          ≤ ‖F_w (v + s • (w - v)) lam - F_w v lam‖ * ‖w - v‖ := h1
        _ ≤ (C * ‖(v + s • (w - v)) - v‖) * ‖w - v‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = (C * (s * ‖v - w‖)) * ‖w - v‖ := by rw [h3]
        _ = (C * ‖v - w‖ ^ 2) * s := by
            rw [norm_sub_rev w v]
            ring
    have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (C * ‖v - w‖ ^ 2) * s)
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id').intervalIntegrable 0 1
    calc ‖∫ s in (0 : ℝ)..1, g₁ s‖
        ≤ ∫ s in (0 : ℝ)..1, (C * ‖v - w‖ ^ 2) * s :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall hle) hint_rhs
      _ = (C * ‖v - w‖ ^ 2) * (∫ s in (0 : ℝ)..1, s) :=
          intervalIntegral.integral_const_mul _ _
      _ = (C * ‖v - w‖ ^ 2) * (1 / 2) := by
          rw [hint_id]
  have hbound2 : ‖∫ t in (0 : ℝ)..1, g₂ t‖ ≤
      C * ‖v - w‖ * |lam - mu| + (C * (lam - mu) ^ 2) * (1 / 2) := by
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖g₂ t‖ ≤ C * ‖v - w‖ * |lam - mu| + (C * (lam - mu) ^ 2) * t := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have hmem : lam + t * (mu - lam) ∈ Λ := by
        have hm : (1 - t) • lam + t • mu ∈ Λ :=
          hΛ hlam hmu (sub_nonneg.mpr ht.2) ht0 (sub_add_cancel 1 t)
        have heq : (1 - t) • lam + t • mu = lam + t * (mu - lam) := by
          simp only [smul_eq_mul]
          ring
        exact heq ▸ hm
      have h1 : ‖g₂ t‖ ≤ ‖F_mu w (lam + t * (mu - lam)) - F_mu v lam‖ * ‖mu - lam‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖F_mu w (lam + t * (mu - lam)) - F_mu v lam‖ ≤
          C * Real.sqrt (‖w - v‖ ^ 2 + |(lam + t * (mu - lam)) - lam| ^ 2) :=
        hLipMu w (hKU hw) v (hKU hv) (lam + t * (mu - lam)) hmem lam hlam
      have h3 : |(lam + t * (mu - lam)) - lam| = t * |lam - mu| := by
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht0, abs_sub_comm]
      have h4 : Real.sqrt (‖w - v‖ ^ 2 + |(lam + t * (mu - lam)) - lam| ^ 2) ≤
          ‖v - w‖ + t * |lam - mu| := by
        rw [h3, norm_sub_rev w v]
        exact sqrt_sq_add_sq_le (norm_nonneg _) (mul_nonneg ht0 (abs_nonneg _))
      have h5 : ‖F_mu w (lam + t * (mu - lam)) - F_mu v lam‖ ≤
          C * (‖v - w‖ + t * |lam - mu|) :=
        h2.trans (mul_le_mul_of_nonneg_left h4 hC)
      rw [Real.norm_eq_abs, abs_sub_comm mu lam] at h1
      calc ‖g₂ t‖
          ≤ (C * (‖v - w‖ + t * |lam - mu|)) * |lam - mu| :=
            h1.trans (mul_le_mul_of_nonneg_right h5 (abs_nonneg _))
        _ = C * ‖v - w‖ * |lam - mu| + (C * |lam - mu| ^ 2) * t := by ring
        _ = C * ‖v - w‖ * |lam - mu| + (C * (lam - mu) ^ 2) * t := by rw [sq_abs]
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ ↦ C * ‖v - w‖ * |lam - mu| + (C * (lam - mu) ^ 2) * t)
        MeasureTheory.volume 0 1 :=
      (continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable 0 1
    calc ‖∫ t in (0 : ℝ)..1, g₂ t‖
        ≤ ∫ t in (0 : ℝ)..1, (C * ‖v - w‖ * |lam - mu| + (C * (lam - mu) ^ 2) * t) :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall hle) hint_rhs
      _ = (∫ _ in (0 : ℝ)..1, C * ‖v - w‖ * |lam - mu|) +
            (∫ t in (0 : ℝ)..1, (C * (lam - mu) ^ 2) * t) :=
          intervalIntegral.integral_add
            ((continuous_const (y := C * ‖v - w‖ * |lam - mu|)).intervalIntegrable
              (μ := MeasureTheory.volume) 0 1)
            ((continuous_const.mul continuous_id').intervalIntegrable 0 1)
      _ = C * ‖v - w‖ * |lam - mu| + (C * (lam - mu) ^ 2) * (∫ t in (0 : ℝ)..1, t) := by
          rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
          simp
      _ = C * ‖v - w‖ * |lam - mu| + (C * (lam - mu) ^ 2) * (1 / 2) := by
          rw [hint_id]
  calc ‖F w mu - F v lam - F_w v lam (w - v) - F_mu v lam (mu - lam)‖
      = ‖(∫ s in (0 : ℝ)..1, g₁ s) + (∫ t in (0 : ℝ)..1, g₂ t)‖ := by rw [hrem_eq]
    _ ≤ ‖∫ s in (0 : ℝ)..1, g₁ s‖ + ‖∫ t in (0 : ℝ)..1, g₂ t‖ := norm_add_le _ _
    _ ≤ (C * ‖v - w‖ ^ 2) * (1 / 2) +
          (C * ‖v - w‖ * |lam - mu| + (C * (lam - mu) ^ 2) * (1 / 2)) :=
        add_le_add hbound1 hbound2
    _ ≤ C * (‖v - w‖ ^ 2 + (lam - mu) ^ 2) := by
        have hsq : 0 ≤ C * (‖v - w‖ - |lam - mu|) ^ 2 :=
          mul_nonneg hC (sq_nonneg _)
        have habs : |lam - mu| ^ 2 = (lam - mu) ^ 2 := sq_abs _
        nlinarith

end QuadraticRemainder

section HomotopyExistence

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

private lemma exists_approx_newton_zero {lam₀ lam₁ : ℝ} {u₀ : X} {r : ℝ}
    (hr : 0 < r) {F : X → ℝ → Z} {F_w : X → ℝ → (X →L[ℝ] Z)}
    {F_mu : X → ℝ → (ℝ →L[ℝ] Z)} {H : X → ℝ → Z → X} {C M : ℝ}
    (hadm : IsHomotopyAdmissible (Metric.ball u₀ r) (Set.Icc lam₀ lam₁) F F_w F_mu H C M)
    (hρ : 0 < max C M) {mu : ℝ} (hmu : mu ∈ Set.Icc lam₀ lam₁) {w₀ : X}
    (hw₀_ball : w₀ ∈ Metric.closedBall u₀ r)
    (hκ : max C M * (1 + max C M ^ 2) * ‖F w₀ mu‖ ≤ 1 / 2)
    (hdisp : dist w₀ u₀ + 2 * max C M * ‖F w₀ mu‖ < r) :
    ∃ u_star ∈ Metric.ball u₀ r, F u_star mu = 0 ∧ ‖u_star - w₀‖ ≤ 2 * max C M * ‖F w₀ mu‖ := by
  let ρ : ℝ := max C M
  let κ : ℝ := ρ * (1 + ρ ^ 2)
  have hC : 0 ≤ C := hadm.2.2.2.2.2.1
  have hM : 0 ≤ M := hadm.2.2.2.2.2.2.1
  have hCρ : C ≤ ρ := le_max_left C M
  have hMρ : M ≤ ρ := le_max_right C M
  have hInv := hadm.2.2.2.2.2.2.2.2.2.2.2
  have hcl : closure (Metric.ball u₀ r) = Metric.closedBall u₀ r := closure_ball u₀ hr.ne'
  let step : X → X := fun w ↦ w - H w mu (F w mu)
  let w : ℕ → X := fun m ↦ Nat.rec w₀ (fun _ prev ↦ step prev) m
  have hinv_iter : ∀ m : ℕ,
      w m ∈ Metric.closedBall u₀ r ∧
      ‖F (w m) mu‖ ≤ ‖F w₀ mu‖ * (1 / 2 : ℝ) ^ m ∧
      ‖w m - w₀‖ ≤ 2 * ρ * ‖F w₀ mu‖ * (1 - (1 / 2 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨hw₀_ball, by simp [w], by simp [w]⟩
    | succ m ih =>
      rcases ih with ⟨hm_ball, hm_res, hm_disp⟩
      have hm_cl : w m ∈ closure (Metric.ball u₀ r) := hcl ▸ hm_ball
      have hm_res_le : ‖F (w m) mu‖ ≤ ‖F w₀ mu‖ := by
        calc ‖F (w m) mu‖ ≤ ‖F w₀ mu‖ * (1 / 2 : ℝ) ^ m := hm_res
          _ ≤ ‖F w₀ mu‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg _)
          _ = ‖F w₀ mu‖ := mul_one _
      have hstep_diff : w (m + 1) - w m = - H (w m) mu (F (w m) mu) := by
        simp [w, step, sub_eq_add_neg]
      have hstep_norm : ‖w (m + 1) - w m‖ ≤ M * ‖F (w m) mu‖ := by
        rw [hstep_diff, norm_neg]
        exact (hInv (w m) hm_cl mu hmu (F (w m) mu)).2
      have hstep_geom : ‖w (m + 1) - w m‖ ≤ ρ * ‖F w₀ mu‖ * (1 / 2 : ℝ) ^ m := by
        calc ‖w (m + 1) - w m‖
            ≤ M * ‖F (w m) mu‖ := hstep_norm
          _ ≤ ρ * (‖F w₀ mu‖ * (1 / 2 : ℝ) ^ m) :=
              mul_le_mul hMρ hm_res (norm_nonneg _) hρ.le
          _ = ρ * ‖F w₀ mu‖ * (1 / 2 : ℝ) ^ m := by ring
      have hsucc_disp : ‖w (m + 1) - w₀‖ ≤ 2 * ρ * ‖F w₀ mu‖ * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
        calc ‖w (m + 1) - w₀‖
            = ‖(w (m + 1) - w m) + (w m - w₀)‖ := by abel_nf
          _ ≤ ‖w (m + 1) - w m‖ + ‖w m - w₀‖ := norm_add_le _ _
          _ ≤ ρ * ‖F w₀ mu‖ * (1 / 2 : ℝ) ^ m +
                2 * ρ * ‖F w₀ mu‖ * (1 - (1 / 2 : ℝ) ^ m) := add_le_add hstep_geom hm_disp
          _ = 2 * ρ * ‖F w₀ mu‖ * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
                rw [pow_succ]
                ring
      have hsucc_disp_tot : ‖w (m + 1) - w₀‖ ≤ 2 * ρ * ‖F w₀ mu‖ := by
        have h1 : 1 - (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
          linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (m + 1)]
        calc ‖w (m + 1) - w₀‖
            ≤ 2 * ρ * ‖F w₀ mu‖ * (1 - (1 / 2 : ℝ) ^ (m + 1)) := hsucc_disp
          _ ≤ 2 * ρ * ‖F w₀ mu‖ * 1 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * ρ * ‖F w₀ mu‖ := mul_one _
      have hsucc_ball : w (m + 1) ∈ Metric.closedBall u₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖w (m + 1) - u₀‖
            = ‖(w (m + 1) - w₀) + (w₀ - u₀)‖ := by abel_nf
          _ ≤ ‖w (m + 1) - w₀‖ + ‖w₀ - u₀‖ := norm_add_le _ _
          _ ≤ 2 * ρ * ‖F w₀ mu‖ + dist w₀ u₀ := by
              rw [dist_eq_norm]
              exact add_le_add_left hsucc_disp_tot _
          _ ≤ r := by linarith
      have hqr := quadratic_remainder_bound hadm (convex_closedBall u₀ r) (hcl ▸ Set.Subset.rfl)
        (convex_Icc lam₀ lam₁) hm_ball hsucc_ball hmu hmu
      have hrem_id : F (w (m + 1)) mu =
          (F (w (m + 1)) mu - F (w m) mu - F_w (w m) mu (w (m + 1) - w m) -
            F_mu (w m) mu (mu - mu)) -
          (F_w (w m) mu (H (w m) mu (F (w m) mu)) - F (w m) mu) := by
        rw [hstep_diff, map_neg, sub_self, map_zero]
        abel
      have hlin_bound : ‖F_w (w m) mu (H (w m) mu (F (w m) mu)) - F (w m) mu‖ ≤
          M * ‖F (w m) mu‖ * ‖F (w m) mu‖ :=
        (hInv (w m) hm_cl mu hmu (F (w m) mu)).1
      have hquad_bound : C * (‖w m - w (m + 1)‖ ^ 2 + (mu - mu) ^ 2) ≤
          (ρ * ρ ^ 2) * ‖F (w m) mu‖ * ‖F (w m) mu‖ := by
        rw [sub_self, sq 0, mul_zero, add_zero, norm_sub_rev]
        have hsq : ‖w (m + 1) - w m‖ ^ 2 ≤ (M * ‖F (w m) mu‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2
        calc C * ‖w (m + 1) - w m‖ ^ 2
            ≤ ρ * (M * ‖F (w m) mu‖) ^ 2 :=
              mul_le_mul hCρ hsq (sq_nonneg _) hρ.le
          _ ≤ ρ * (ρ * ‖F (w m) mu‖) ^ 2 := by
              have hMsq : (M * ‖F (w m) mu‖) ^ 2 ≤ (ρ * ‖F (w m) mu‖) ^ 2 :=
                pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right hMρ (norm_nonneg _)) 2
              exact mul_le_mul_of_nonneg_left hMsq hρ.le
          _ = (ρ * ρ ^ 2) * ‖F (w m) mu‖ * ‖F (w m) mu‖ := by ring
      have hκ_res : κ * ‖F (w m) mu‖ ≤ 1 / 2 := by
        have hκ_pos : 0 ≤ κ := by positivity
        calc κ * ‖F (w m) mu‖ ≤ κ * ‖F w₀ mu‖ := mul_le_mul_of_nonneg_left hm_res_le hκ_pos
          _ ≤ 1 / 2 := hκ
      have hsucc_res : ‖F (w (m + 1)) mu‖ ≤ ‖F w₀ mu‖ * (1 / 2 : ℝ) ^ (m + 1) := by
        have hlin_rho : M * ‖F (w m) mu‖ * ‖F (w m) mu‖ ≤
            ρ * ‖F (w m) mu‖ * ‖F (w m) mu‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMρ (norm_nonneg _))
            (norm_nonneg _)
        calc ‖F (w (m + 1)) mu‖
            = ‖(F (w (m + 1)) mu - F (w m) mu - F_w (w m) mu (w (m + 1) - w m) -
                  F_mu (w m) mu (mu - mu)) -
                (F_w (w m) mu (H (w m) mu (F (w m) mu)) - F (w m) mu)‖ :=
              congrArg norm hrem_id
          _ ≤ ‖F (w (m + 1)) mu - F (w m) mu - F_w (w m) mu (w (m + 1) - w m) -
                F_mu (w m) mu (mu - mu)‖ +
              ‖F_w (w m) mu (H (w m) mu (F (w m) mu)) - F (w m) mu‖ :=
              norm_sub_le _ _
          _ ≤ C * (‖w m - w (m + 1)‖ ^ 2 + (mu - mu) ^ 2) +
                M * ‖F (w m) mu‖ * ‖F (w m) mu‖ := add_le_add hqr hlin_bound
          _ ≤ (ρ * ρ ^ 2) * ‖F (w m) mu‖ * ‖F (w m) mu‖ +
                ρ * ‖F (w m) mu‖ * ‖F (w m) mu‖ := add_le_add hquad_bound hlin_rho
          _ = (κ * ‖F (w m) mu‖) * ‖F (w m) mu‖ := by
                simp only [κ]
                ring
          _ ≤ (1 / 2) * (‖F w₀ mu‖ * (1 / 2 : ℝ) ^ m) :=
                mul_le_mul hκ_res hm_res (norm_nonneg (F (w m) mu))
                  (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          _ = ‖F w₀ mu‖ * (1 / 2 : ℝ) ^ (m + 1) := by
                rw [pow_succ]
                ring
      exact ⟨hsucc_ball, hsucc_res, hsucc_disp⟩
  have hcauchy : CauchySeq w := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (ρ * ‖F w₀ mu‖) (by norm_num) (fun m ↦ ?_)
    rw [dist_comm, dist_eq_norm]
    have hstep_diff : w (m + 1) - w m = - H (w m) mu (F (w m) mu) := by
      simp [w, step, sub_eq_add_neg]
    have hm_cl : w m ∈ closure (Metric.ball u₀ r) := hcl ▸ (hinv_iter m).1
    calc ‖w (m + 1) - w m‖
        = ‖H (w m) mu (F (w m) mu)‖ := by rw [hstep_diff, norm_neg]
      _ ≤ M * ‖F (w m) mu‖ := (hInv (w m) hm_cl mu hmu (F (w m) mu)).2
      _ ≤ ρ * (‖F w₀ mu‖ * (1 / 2 : ℝ) ^ m) :=
          mul_le_mul hMρ (hinv_iter m).2.1 (norm_nonneg _) hρ.le
      _ = (ρ * ‖F w₀ mu‖) * (1 / 2 : ℝ) ^ m := by ring
  obtain ⟨u_star, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_disp : ‖u_star - w₀‖ ≤ 2 * ρ * ‖F w₀ mu‖ := by
    have hlim_norm : Filter.Tendsto (fun m ↦ ‖w m - w₀‖) Filter.atTop (nhds ‖u_star - w₀‖) :=
      (hu_lim.sub tendsto_const_nhds).norm
    refine le_of_tendsto' hlim_norm (fun m ↦ ?_)
    have h1 : 1 - (1 / 2 : ℝ) ^ m ≤ 1 := by
      linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) m]
    calc ‖w m - w₀‖
        ≤ 2 * ρ * ‖F w₀ mu‖ * (1 - (1 / 2 : ℝ) ^ m) := (hinv_iter m).2.2
      _ ≤ 2 * ρ * ‖F w₀ mu‖ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * ρ * ‖F w₀ mu‖ := mul_one _
  have hu_ball : u_star ∈ Metric.ball u₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖u_star - u₀‖
        = ‖(u_star - w₀) + (w₀ - u₀)‖ := by abel_nf
      _ ≤ ‖u_star - w₀‖ + ‖w₀ - u₀‖ := norm_add_le _ _
      _ ≤ 2 * ρ * ‖F w₀ mu‖ + dist w₀ u₀ := by
          rw [dist_eq_norm]
          exact add_le_add_left hu_disp _
      _ < r := by linarith
  have hu_cl : u_star ∈ closure (Metric.ball u₀ r) := subset_closure hu_ball
  have hF_cont : ContinuousWithinAt (fun v ↦ F v mu) (closure (Metric.ball u₀ r)) u_star :=
    (hadm.2.2.2.2.2.2.2.1 u_star hu_cl mu hmu).continuousWithinAt
  have hw_nhds : Filter.Tendsto w Filter.atTop (nhdsWithin u_star (closure (Metric.ball u₀ r))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hu_lim
      (Filter.Eventually.of_forall (fun m ↦ hcl ▸ (hinv_iter m).1))
  have hF_lim : Filter.Tendsto (fun m ↦ ‖F (w m) mu‖) Filter.atTop (nhds ‖F u_star mu‖) :=
    (hF_cont.tendsto.comp hw_nhds).norm
  have h0_lim : Filter.Tendsto (fun m : ℕ ↦ ‖F w₀ mu‖ * (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hF_zero : ‖F u_star mu‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' hF_lim h0_lim (fun m ↦ (hinv_iter m).2.1)
  have hF_eq : F u_star mu = 0 :=
    norm_le_zero_iff.mp hF_zero
  exact ⟨u_star, hu_ball, hF_eq, hu_disp⟩

private lemma exists_next_grid_solution {lam₀ lam₁ : ℝ} {u₀ : X} {r : ℝ}
    (hr : 0 < r) {F : X → ℝ → Z} {F_w : X → ℝ → (X →L[ℝ] Z)}
    {F_mu : X → ℝ → (ℝ →L[ℝ] Z)} {H : X → ℝ → Z → X} {C M K_mu : ℝ}
    (hadm : IsHomotopyAdmissible (Metric.ball u₀ r) (Set.Icc lam₀ lam₁) F F_w F_mu H C M)
    (hρ : 0 < max C M) (hK_mu : ∀ v ∈ Metric.closedBall u₀ r, ∀ lam ∈ Set.Icc lam₀ lam₁,
      ‖F_mu v lam‖ ≤ K_mu)
    {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Icc lam₀ lam₁) (hμ₁ : μ₁ ∈ Set.Icc lam₀ lam₁) (hstep : 0 ≤ μ₁ - μ₀)
    {u_prev : X} (hu_prev_ball : u_prev ∈ Metric.ball u₀ r) (hu_prev_zero : F u_prev μ₀ = 0)
    (hκ : max C M * (1 + max C M ^ 2) *
      (C * ((max C M * K_mu) ^ 2 + 1) * (μ₁ - μ₀) ^ 2) ≤ 1 / 2)
    (hdisp : dist u_prev u₀ + max C M * K_mu * (μ₁ - μ₀) +
      2 * max C M * (C * ((max C M * K_mu) ^ 2 + 1) * (μ₁ - μ₀) ^ 2) < r) :
    ∃ u_next ∈ Metric.ball u₀ r, F u_next μ₁ = 0 ∧
      dist u_next u₀ ≤ dist u_prev u₀ + max C M * K_mu * (μ₁ - μ₀) +
        2 * max C M * (C * ((max C M * K_mu) ^ 2 + 1) * (μ₁ - μ₀) ^ 2) := by
  let ρ : ℝ := max C M
  let h : ℝ := μ₁ - μ₀
  have hC : 0 ≤ C := hadm.2.2.2.2.2.1
  have hM : 0 ≤ M := hadm.2.2.2.2.2.2.1
  have hMρ : M ≤ ρ := le_max_right C M
  have hInv := hadm.2.2.2.2.2.2.2.2.2.2.2
  have hcl : closure (Metric.ball u₀ r) = Metric.closedBall u₀ r := closure_ball u₀ hr.ne'
  have hu_prev_cb : u_prev ∈ Metric.closedBall u₀ r := Metric.ball_subset_closedBall hu_prev_ball
  have hu_prev_cl : u_prev ∈ closure (Metric.ball u₀ r) := hcl ▸ hu_prev_cb
  have hK_nonneg : 0 ≤ K_mu := (norm_nonneg (F_mu u_prev μ₀)).trans (hK_mu u_prev hu_prev_cb μ₀ hμ₀)
  let w₀ : X := u_prev - h • H u_prev μ₀ (F_mu u_prev μ₀ 1)
  have hw₀_diff : w₀ - u_prev = - h • H u_prev μ₀ (F_mu u_prev μ₀ 1) := by
    simp [w₀, sub_eq_add_neg]
  have hw₀_norm : ‖w₀ - u_prev‖ ≤ ρ * K_mu * h := by
    rw [hw₀_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hstep]
    have h1 : ‖H u_prev μ₀ (F_mu u_prev μ₀ 1)‖ ≤ M * ‖F_mu u_prev μ₀ 1‖ :=
      (hInv u_prev hu_prev_cl μ₀ hμ₀ (F_mu u_prev μ₀ 1)).2
    have h2 : ‖F_mu u_prev μ₀ 1‖ ≤ K_mu := by
      simpa using (ContinuousLinearMap.le_opNorm (F_mu u_prev μ₀) (1 : ℝ)).trans
        (by simpa using hK_mu u_prev hu_prev_cb μ₀ hμ₀)
    calc h * ‖H u_prev μ₀ (F_mu u_prev μ₀ 1)‖
        ≤ h * (ρ * K_mu) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul hMρ h2 (norm_nonneg _) hρ.le)) hstep
      _ = ρ * K_mu * h := by ring
  have hw₀_disp : dist w₀ u₀ ≤ dist u_prev u₀ + ρ * K_mu * h := by
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖w₀ - u₀‖ = ‖(w₀ - u_prev) + (u_prev - u₀)‖ := by abel_nf
      _ ≤ ‖w₀ - u_prev‖ + ‖u_prev - u₀‖ := norm_add_le _ _
      _ ≤ ρ * K_mu * h + ‖u_prev - u₀‖ := by linarith [hw₀_norm]
      _ = ‖u_prev - u₀‖ + ρ * K_mu * h := add_comm _ _
  have hw₀_cb : w₀ ∈ Metric.closedBall u₀ r := by
    rw [Metric.mem_closedBall]
    have htail : 0 ≤ 2 * ρ * (C * ((ρ * K_mu) ^ 2 + 1) * h ^ 2) := by positivity
    linarith
  have hqr := quadratic_remainder_bound hadm (convex_closedBall u₀ r) (hcl ▸ Set.Subset.rfl)
    (convex_Icc lam₀ lam₁) hu_prev_cb hw₀_cb hμ₀ hμ₁
  have hlin_zero : F_w u_prev μ₀ (w₀ - u_prev) + F_mu u_prev μ₀ (μ₁ - μ₀) = 0 := by
    have hμ_id : F_mu u_prev μ₀ (μ₁ - μ₀) = h • F_mu u_prev μ₀ 1 := by
      have hsmul : (μ₁ - μ₀) = h • (1 : ℝ) := by simp [h]
      rw [hsmul, map_smul]
    have hinv_zero : F_w u_prev μ₀ (H u_prev μ₀ (F_mu u_prev μ₀ 1)) - F_mu u_prev μ₀ 1 = 0 := by
      rw [← norm_le_zero_iff]
      have hb := (hInv u_prev hu_prev_cl μ₀ hμ₀ (F_mu u_prev μ₀ 1)).1
      simpa [hu_prev_zero] using hb
    have hfw_id : F_w u_prev μ₀ (H u_prev μ₀ (F_mu u_prev μ₀ 1)) = F_mu u_prev μ₀ 1 :=
      sub_eq_zero.mp hinv_zero
    rw [hw₀_diff, map_smul, neg_smul, hfw_id, hμ_id]
    abel
  have hF_w₀_eq : F w₀ μ₁ =
      F w₀ μ₁ - F u_prev μ₀ - F_w u_prev μ₀ (w₀ - u_prev) - F_mu u_prev μ₀ (μ₁ - μ₀) := by
    rw [hu_prev_zero, sub_zero, sub_sub, hlin_zero, sub_zero]
  have hF_w₀_norm : ‖F w₀ μ₁‖ ≤ C * ((ρ * K_mu) ^ 2 + 1) * h ^ 2 := by
    rw [hF_w₀_eq]
    refine hqr.trans ?_
    have hmu_sq : (μ₀ - μ₁) ^ 2 = h ^ 2 := by
      simp only [h]
      ring
    rw [norm_sub_rev u_prev w₀, hmu_sq]
    have hsq1 : ‖w₀ - u_prev‖ ^ 2 ≤ (ρ * K_mu * h) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hw₀_norm 2
    calc C * (‖w₀ - u_prev‖ ^ 2 + h ^ 2)
        ≤ C * ((ρ * K_mu * h) ^ 2 + h ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hsq1]) hC
      _ = C * ((ρ * K_mu) ^ 2 + 1) * h ^ 2 := by ring
  have hκ_w₀ : ρ * (1 + ρ ^ 2) * ‖F w₀ μ₁‖ ≤ 1 / 2 := by
    have hκ_pos : 0 ≤ ρ * (1 + ρ ^ 2) := by positivity
    exact (mul_le_mul_of_nonneg_left hF_w₀_norm hκ_pos).trans hκ
  have hdisp_w₀ : dist w₀ u₀ + 2 * ρ * ‖F w₀ μ₁‖ < r := by
    calc dist w₀ u₀ + 2 * ρ * ‖F w₀ μ₁‖
        ≤ (dist u_prev u₀ + ρ * K_mu * h) + 2 * ρ * (C * ((ρ * K_mu) ^ 2 + 1) * h ^ 2) :=
          add_le_add hw₀_disp (mul_le_mul_of_nonneg_left hF_w₀_norm (by positivity))
      _ < r := hdisp
  obtain ⟨u_next, hu_next_ball, hu_next_zero, hu_next_disp⟩ :=
    exists_approx_newton_zero hr hadm hρ hμ₁ hw₀_cb hκ_w₀ hdisp_w₀
  refine ⟨u_next, hu_next_ball, hu_next_zero, ?_⟩
  calc dist u_next u₀
      ≤ ‖u_next - w₀‖ + dist w₀ u₀ := by
        rw [dist_eq_norm, dist_eq_norm]
        calc ‖u_next - u₀‖ = ‖(u_next - w₀) + (w₀ - u₀)‖ := by abel_nf
          _ ≤ ‖u_next - w₀‖ + ‖w₀ - u₀‖ := norm_add_le _ _
    _ ≤ 2 * ρ * ‖F w₀ μ₁‖ + (dist u_prev u₀ + ρ * K_mu * h) :=
        add_le_add hu_next_disp hw₀_disp
    _ ≤ dist u_prev u₀ + ρ * K_mu * h + 2 * ρ * (C * ((ρ * K_mu) ^ 2 + 1) * h ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hF_w₀_norm (show 0 ≤ 2 * ρ by positivity)
        linarith

/-- Theorem 2.1 (`\label{exisgen}`, `\label{bigr}`) with an explicit uniform bound `K_mu` on
`‖F_mu v lam‖` over `Metric.closedBall u₀ r ×ˢ Set.Icc lam₀ lam₁`. -/
theorem exists_homotopy_solution_curve_of_bound {lam₀ lam₁ : ℝ} (hlam : lam₀ ≤ lam₁)
    {u₀ : X} {r : ℝ} (hr : 0 < r) {F : X → ℝ → Z} {F_w : X → ℝ → (X →L[ℝ] Z)}
    {F_mu : X → ℝ → (ℝ →L[ℝ] Z)} {H : X → ℝ → Z → X} {C M K_mu : ℝ}
    (hadm : IsHomotopyAdmissible (Metric.ball u₀ r) (Set.Icc lam₀ lam₁) F F_w F_mu H C M)
    (hu₀ : F u₀ lam₀ = 0)
    (hK_mu : ∀ v ∈ Metric.closedBall u₀ r, ∀ lam ∈ Set.Icc lam₀ lam₁, ‖F_mu v lam‖ ≤ K_mu)
    (hr_bound : max C M * (lam₁ - lam₀) * (1 + K_mu) ≤ r) :
    ∃ u : ℝ → X, ∀ lam ∈ Set.Icc lam₀ lam₁, u lam ∈ Metric.ball u₀ r ∧ F (u lam) lam = 0 := by
  let ρ : ℝ := max C M
  have hC : 0 ≤ C := hadm.2.2.2.2.2.1
  have hM : 0 ≤ M := hadm.2.2.2.2.2.2.1
  have hρ_nonneg : 0 ≤ ρ := le_max_of_le_left hC
  have hK_nonneg : 0 ≤ K_mu :=
    (norm_nonneg (F_mu u₀ lam₀)).trans (hK_mu u₀ (Metric.mem_closedBall_self hr.le) lam₀
      (Set.left_mem_Icc.mpr hlam))
  have hcl : closure (Metric.ball u₀ r) = Metric.closedBall u₀ r := closure_ball u₀ hr.ne'
  have hpointwise : ∀ lam ∈ Set.Icc lam₀ lam₁, ∃ x ∈ Metric.ball u₀ r, F x lam = 0 := by
    intro lam hmu_mem
    rcases eq_or_lt_of_le hmu_mem.1 with rfl | hlam_gt
    · exact ⟨u₀, Metric.mem_ball_self hr, hu₀⟩
    rcases eq_or_lt_of_le hρ_nonneg with hρ_zero | hρ_pos
    · have hC0 : C = 0 := le_antisymm (hρ_zero ▸ le_max_left C M) hC
      have hM0 : M = 0 := le_antisymm (hρ_zero ▸ le_max_right C M) hM
      have hInv := hadm.2.2.2.2.2.2.2.2.2.2.2 u₀ (hcl ▸ Metric.mem_closedBall_self hr.le)
        lam hmu_mem (F u₀ lam)
      have hH0 : H u₀ lam (F u₀ lam) = 0 := norm_le_zero_iff.mp (by simpa [hM0] using hInv.2)
      have hF0 : F u₀ lam = 0 := by
        have h1 : ‖F_w u₀ lam (H u₀ lam (F u₀ lam)) - F u₀ lam‖ ≤ 0 := by
          simpa [hM0] using hInv.1
        rw [hH0, map_zero, zero_sub, norm_neg, norm_le_zero_iff] at h1
        exact h1
      exact ⟨u₀, Metric.mem_ball_self hr, hF0⟩
    · let δ : ℝ := lam - lam₀
      have hδ : 0 < δ := sub_pos.mpr hlam_gt
      have hδ_le : δ ≤ lam₁ - lam₀ := sub_le_sub_right hmu_mem.2 lam₀
      let κ : ℝ := ρ * (1 + ρ ^ 2)
      let B : ℝ := C * ((ρ * K_mu) ^ 2 + 1)
      have hκ_pos : 0 < κ := by positivity
      have hB_nonneg : 0 ≤ B := by positivity
      obtain ⟨N, hN_gt⟩ := exists_nat_gt ((2 * B + 2 * κ * B * δ + 1) * δ)
      have hN_pos : 0 < (N : ℝ) := lt_trans (by positivity) hN_gt
      let h : ℝ := δ / (N : ℝ)
      have hh_pos : 0 < h := div_pos hδ hN_pos
      have hN_ge_one : 1 ≤ N := by
        by_contra hlt
        have hN0 : N = 0 := by omega
        simp [hN0] at hN_pos
      have hh_le_δ : h ≤ δ := div_le_self hδ.le (by exact_mod_cast hN_ge_one)
      have hh_small : (2 * B + 2 * κ * B * δ + 1) * h < 1 := by
        have hmul : (2 * B + 2 * κ * B * δ + 1) * h =
            ((2 * B + 2 * κ * B * δ + 1) * δ) / (N : ℝ) := by
          simp only [h]
          ring
        rw [hmul, div_lt_iff₀ hN_pos, one_mul]
        exact hN_gt
      have h2Bh : 2 * B * h < 1 := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * κ * B * δ) hh_pos.le]
      have hκBh2 : κ * B * h ^ 2 ≤ 1 / 2 := by
        have h1 : 2 * κ * B * h ^ 2 ≤ 2 * κ * B * δ * h := by
          have : h ^ 2 ≤ δ * h := by nlinarith
          nlinarith [mul_nonneg hκ_pos.le hB_nonneg]
        have h2 : 2 * κ * B * δ * h < 1 := by
          nlinarith [mul_nonneg hB_nonneg hh_pos.le]
        linarith
      let inc : ℝ := ρ * K_mu * h + 2 * ρ * (B * h ^ 2)
      have hinc_nonneg : 0 ≤ inc := by positivity
      have hN_inc_lt : (N : ℝ) * inc < r := by
        have hNh : (N : ℝ) * h = δ := mul_div_cancel₀ δ hN_pos.ne'
        have hN_eq : (N : ℝ) * inc = ρ * K_mu * δ + ρ * δ * (2 * B * h) := by
          calc (N : ℝ) * inc
              = ρ * K_mu * ((N : ℝ) * h) + ρ * ((N : ℝ) * h) * (2 * B * h) := by
                simp only [inc]
                ring
            _ = ρ * K_mu * δ + ρ * δ * (2 * B * h) := by rw [hNh]
        rw [hN_eq]
        have hstrict : ρ * K_mu * δ + ρ * δ * (2 * B * h) < ρ * K_mu * δ + ρ * δ * 1 := by
          have hmul : ρ * δ * (2 * B * h) < ρ * δ * 1 :=
            mul_lt_mul_of_pos_left h2Bh (mul_pos hρ_pos hδ)
          linarith
        have hbound_r : ρ * K_mu * δ + ρ * δ * 1 ≤ r := by
          calc ρ * K_mu * δ + ρ * δ * 1
              = ρ * δ * (1 + K_mu) := by ring
            _ ≤ ρ * (lam₁ - lam₀) * (1 + K_mu) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hδ_le hρ_pos.le) (by linarith)
            _ ≤ r := hr_bound
        linarith
      let μ : ℕ → ℝ := fun k ↦ lam₀ + (k : ℝ) * h
      have hμ_mem : ∀ k : ℕ, k ≤ N → μ k ∈ Set.Icc lam₀ lam₁ := by
        intro k hk
        have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        refine ⟨?_, ?_⟩
        · simp only [μ]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        · simp only [μ]
          have hkh : (k : ℝ) * h ≤ δ := by
            calc (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
              _ = δ := mul_div_cancel₀ δ hN_pos.ne'
          linarith
      have hgrid : ∀ k : ℕ, k ≤ N →
          ∃ u_k ∈ Metric.ball u₀ r, F u_k (μ k) = 0 ∧ dist u_k u₀ ≤ (k : ℝ) * inc := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨u₀, Metric.mem_ball_self hr, ?_, by simp⟩
          simpa [μ] using hu₀
        | succ k ih =>
          intro hkN
          obtain ⟨u_k, hu_k_ball, hu_k_zero, hu_k_disp⟩ := ih (Nat.le_of_succ_le hkN)
          have hμ_diff : μ (k + 1) - μ k = h := by
            simp only [μ, Nat.cast_add, Nat.cast_one]
            ring
          have hk1_le : (k + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
          have hdisp_step : dist u_k u₀ + ρ * K_mu * (μ (k + 1) - μ k) +
              2 * ρ * (B * (μ (k + 1) - μ k) ^ 2) < r := by
            rw [hμ_diff]
            calc dist u_k u₀ + ρ * K_mu * h + 2 * ρ * (B * h ^ 2)
                ≤ (k : ℝ) * inc + inc := by
                  simp only [inc]
                  linarith
              _ = (k + 1 : ℝ) * inc := by ring
              _ ≤ (N : ℝ) * inc := mul_le_mul_of_nonneg_right hk1_le hinc_nonneg
              _ < r := hN_inc_lt
          have hκ_step : κ * (B * (μ (k + 1) - μ k) ^ 2) ≤ 1 / 2 := by
            rw [hμ_diff]
            linarith [hκBh2]
          obtain ⟨u_next, hu_next_ball, hu_next_zero, hu_next_disp⟩ :=
            exists_next_grid_solution hr hadm hρ_pos hK_mu
              (hμ_mem k (Nat.le_of_succ_le hkN)) (hμ_mem (k + 1) hkN)
              (hμ_diff ▸ hh_pos.le) hu_k_ball hu_k_zero hκ_step hdisp_step
          refine ⟨u_next, hu_next_ball, hu_next_zero, ?_⟩
          rw [hμ_diff] at hu_next_disp
          calc dist u_next u₀
              ≤ dist u_k u₀ + ρ * K_mu * h + 2 * ρ * (B * h ^ 2) := hu_next_disp
            _ ≤ (k : ℝ) * inc + inc := by
                simp only [inc]
                linarith
            _ = ((k + 1 : ℕ) : ℝ) * inc := by
                push_cast
                ring
      obtain ⟨u_N, hu_N_ball, hu_N_zero, _⟩ := hgrid N le_rfl
      have hμN : μ N = lam := by
        simp only [μ, h, δ]
        rw [mul_div_cancel₀ _ hN_pos.ne']
        ring
      exact ⟨u_N, hu_N_ball, hμN ▸ hu_N_zero⟩
  classical
  refine ⟨fun lam ↦ if hmu_mem : lam ∈ Set.Icc lam₀ lam₁ then
    (hpointwise lam hmu_mem).choose else u₀, ?_⟩
  intro lam hmu_mem
  dsimp only
  split_ifs
  exact (hpointwise lam hmu_mem).choose_spec

/-- Theorem 2.1 (`\label{exisgen}`, `\label{bigr}`): Existence of a homotopy solution curve
`u : ℝ → X` with `u λ ∈ Metric.ball u₀ r` and `F (u λ) λ = 0` for all `λ ∈ Set.Icc lam₀ lam₁`. -/
theorem exists_homotopy_solution_curve {lam₀ lam₁ : ℝ} (hlam : lam₀ ≤ lam₁) {u₀ : X} {r : ℝ}
    (hr : 0 < r) {F : X → ℝ → Z} {F_w : X → ℝ → (X →L[ℝ] Z)}
    {F_mu : X → ℝ → (ℝ →L[ℝ] Z)} {H : X → ℝ → Z → X} {C M : ℝ}
    (hadm : IsHomotopyAdmissible (Metric.ball u₀ r) (Set.Icc lam₀ lam₁) F F_w F_mu H C M)
    (hu₀ : F u₀ lam₀ = 0)
    (hr_bound : max C M * (lam₁ - lam₀) *
      (1 + sSup (Set.image2 (fun v lam ↦ ‖F_mu v lam‖)
        (Metric.closedBall u₀ r) (Set.Icc lam₀ lam₁))) ≤ r) :
    ∃ u : ℝ → X, ∀ lam ∈ Set.Icc lam₀ lam₁, u lam ∈ Metric.ball u₀ r ∧ F (u lam) lam = 0 := by
  have hC : 0 ≤ C := hadm.2.2.2.2.2.1
  have hLipMu := hadm.2.2.2.2.2.2.2.2.2.2.1
  have hcl : closure (Metric.ball u₀ r) = Metric.closedBall u₀ r := closure_ball u₀ hr.ne'
  let S : Set ℝ := Set.image2 (fun v lam ↦ ‖F_mu v lam‖)
    (Metric.closedBall u₀ r) (Set.Icc lam₀ lam₁)
  have hS_bdd : BddAbove S := by
    refine ⟨‖F_mu u₀ lam₀‖ + C * Real.sqrt (r ^ 2 + (lam₁ - lam₀) ^ 2), ?_⟩
    rintro _ ⟨v, hv, lam, hmu_mem, rfl⟩
    have hv_cl : v ∈ closure (Metric.ball u₀ r) := hcl ▸ hv
    have hu₀_cl : u₀ ∈ closure (Metric.ball u₀ r) := hcl ▸ Metric.mem_closedBall_self hr.le
    have h1 : ‖F_mu v lam‖ ≤ ‖F_mu v lam - F_mu u₀ lam₀‖ + ‖F_mu u₀ lam₀‖ := by
      calc ‖F_mu v lam‖ = ‖(F_mu v lam - F_mu u₀ lam₀) + F_mu u₀ lam₀‖ := by abel_nf
        _ ≤ ‖F_mu v lam - F_mu u₀ lam₀‖ + ‖F_mu u₀ lam₀‖ := norm_add_le _ _
    have h2 : ‖F_mu v lam - F_mu u₀ lam₀‖ ≤ C * Real.sqrt (‖v - u₀‖ ^ 2 + |lam - lam₀| ^ 2) :=
      hLipMu v hv_cl u₀ hu₀_cl lam hmu_mem lam₀ (Set.left_mem_Icc.mpr hlam)
    have hv_norm : ‖v - u₀‖ ≤ r := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hv
    have hlam_abs : |lam - lam₀| ≤ lam₁ - lam₀ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hmu_mem.1)]
      exact sub_le_sub_right hmu_mem.2 lam₀
    have hsq : ‖v - u₀‖ ^ 2 + |lam - lam₀| ^ 2 ≤ r ^ 2 + (lam₁ - lam₀) ^ 2 :=
      add_le_add (sq_le_sq' (by linarith [norm_nonneg (v - u₀)]) hv_norm)
        (sq_le_sq' (by linarith [abs_nonneg (lam - lam₀)]) hlam_abs)
    have hsqrt : Real.sqrt (‖v - u₀‖ ^ 2 + |lam - lam₀| ^ 2) ≤
        Real.sqrt (r ^ 2 + (lam₁ - lam₀) ^ 2) := Real.sqrt_le_sqrt hsq
    have h3 : ‖F_mu v lam - F_mu u₀ lam₀‖ ≤ C * Real.sqrt (r ^ 2 + (lam₁ - lam₀) ^ 2) :=
      h2.trans (mul_le_mul_of_nonneg_left hsqrt hC)
    linarith
  exact exists_homotopy_solution_curve_of_bound hlam hr hadm hu₀
    (fun v hv lam hmu_mem ↦ le_csSup hS_bdd ⟨v, hv, lam, hmu_mem, rfl⟩) hr_bound

end HomotopyExistence

end Papers.arxiv_2412_01918
