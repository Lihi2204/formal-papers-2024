module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Arabyani Neyshaburi, Ali Akbar
   Arefijamaal, Ghadir Sadeghi, "Topological structure of projective Hilbert spaces associated
   with phase retrieval vectors", arXiv:2408.05317, https://arxiv.org/abs/2408.05317. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05317.InitialTopology
public import TauCeti.Topology.Compactness.Paracompact
public import TauCeti.Topology.Compactness.SigmaCompact
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Finite-Dimensional Equivalence and Direct Limit Topology

This module formalizes Subsections 4.1 and 4.2 of Arabyani Neyshaburi, Arefijamaal, and
Sadeghi (`arXiv:2408.05317`):

- **Subsection 4.1** (Eq. `(4.1)`, Example 4.8, Theorem 4.9 `\label{mainfinite}`, Remark 4.10):
  equivalence $\tau_\Phi = \tau_w$ on $\hat{\mathcal{H}}$ for frames $\Phi$ in a
  finite-dimensional Hilbert space if and only if $\Phi$ does phase retrieval, together with the
  explicit $\mathbb{R}^2$ and $\mathbb{R}^3$ computations and counterexamples when phase retrieval
  fails or dimension is infinite.
- **Subsection 4.2** (Theorem 4.11 `\label{paracompact}`, Corollary 4.12 `\label{compact}`,
  Remark 4.13, direct limit metric $d_\infty$): the direct limit topology $\tau_\infty$ on
  $\hat{\mathcal{H}} = \bigcup_{n \in \mathbb{N}} \hat{B}_n$, paracompactness of
  $(\hat{\mathcal{H}}, \tau_\infty)$, $\sigma$-compactness of $(\hat{\mathcal{H}}, \tau_\Phi)$
  and $(\hat{\mathcal{H}}, \tau_w)$, coincidence of $\tau_\Phi$ and $\tau_w$ on each
  $\hat{B}_n$, non-compactness of the quotient unit sphere $\hat{B}$ in general, comparison
  $\tau_\Phi \subseteq \tau_w \subseteq \tau_\infty$, and the direct limit metric $d_\infty$.

## Main declarations

- `r2ThreeVecFrame`, `r2ThreeVecFrame_doesPhaseRetrieval`,
  `r2ThreeVecFrame_tendsto_tauW_of_tendsto_tauPhi`.
- `r3FiveVecFrame`, `r3_cross_elimination`, `r3FiveVecFrame_tauPhi_eq_tauW` (Example 4.8).
- `quotientBall`, `tauPhi_eq_tauW_iff_doesPhaseRetrieval` (Theorem 4.9).
- `tauAll_eq_of_finiteDimensional`, `r2OrthFrame_not_tauPhi_eq_tauW` (Remark 4.10).
- `quotientNatBall`, `tauInfty`, `paracompactSpace_tauInfty` (Theorem 4.11).
- `sigmaCompactSpace_tauW`, `sigmaCompactSpace_tauPhi`,
  `subtype_tauPhi_eq_subtype_tauW_quotientNatBall`, `not_isCompact_unitSphere_tauPhi`
  (Corollary 4.12 & sphere remark).
- `tauInfty_le_tauW`, `tauInfty_le_tauPhi`, `directLimitDist`, `directLimitMetricSpace`
  (Remark 4.13 & direct limit metric).

## Source correspondence

- Example 4.8: `r3FiveVecFrame`, `r3_cross_elimination`, `r3FiveVecFrame_tauPhi_eq_tauW`.
- Theorem : `tauPhi_eq_tauW_iff_doesPhaseRetrieval`.
- Remark 4.10: `tauAll_eq_of_finiteDimensional`, `r2OrthFrame_not_tauPhi_eq_tauW`.
- Theorem : `paracompactSpace_tauInfty`.
- Corollary : `sigmaCompactSpace_tauW`, `sigmaCompactSpace_tauPhi`,
  `subtype_tauPhi_eq_subtype_tauW_quotientNatBall`.
-/

@[expose] public section

open Filter Function Set Submodule Topology
open scoped ENNReal InnerProductSpace lp RealInnerProductSpace

namespace Papers.arxiv_2408_05317

open scoped Papers.arxiv_2408_05317

/-! ### Closed Balls in the Projective Quotient -/

section QuotientBalls

variable (𝕜 : Type*) (H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The image $\hat{B}_R = \{\hat{x} \in \hat{\mathcal{H}} : \|x\| \le R\}$ of the closed ball
$B_R \subseteq \mathcal{H}$ in the projective quotient $\hat{\mathcal{H}}$. -/
def quotientBall (R : ℝ) : Set (PhaseQuotient 𝕜 H) :=
  phaseMk (𝕜 := 𝕜) '' Metric.closedBall (0 : H) R

/-- The discrete filtration $\hat{B}_n = \{\hat{x} \in \hat{\mathcal{H}} : \|x\| \le n\}$ for
$n \in \mathbb{N}$ (Eq. ). -/
def quotientNatBall (n : ℕ) : Set (PhaseQuotient 𝕜 H) :=
  quotientBall 𝕜 H (n : ℝ)

variable {𝕜 H}

theorem phaseMk_mem_quotientBall {x : H} {R : ℝ} (hx : ‖x‖ ≤ R) :
    phaseMk (𝕜 := 𝕜) x ∈ quotientBall 𝕜 H R :=
  ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩

theorem mem_quotientBall_iff {p : PhaseQuotient 𝕜 H} {R : ℝ} :
    p ∈ quotientBall 𝕜 H R ↔ ∃ x : H, ‖x‖ ≤ R ∧ phaseMk (𝕜 := 𝕜) x = p := by
  simp [quotientBall, Metric.mem_closedBall, dist_zero_right]

theorem quotientBall_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    quotientBall 𝕜 H R₁ ⊆ quotientBall 𝕜 H R₂ := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, Metric.closedBall_subset_closedBall h hx, rfl⟩

theorem quotientNatBall_mono {m n : ℕ} (h : m ≤ n) :
    quotientNatBall 𝕜 H m ⊆ quotientNatBall 𝕜 H n :=
  quotientBall_mono (Nat.cast_le.mpr h)

theorem exists_mem_quotientNatBall (p : PhaseQuotient 𝕜 H) :
    ∃ n : ℕ, p ∈ quotientNatBall 𝕜 H n := by
  refine Quotient.inductionOn p fun x ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact ⟨n, phaseMk_mem_quotientBall hn⟩

theorem iUnion_quotientNatBall_eq_univ :
    (⋃ n : ℕ, quotientNatBall 𝕜 H n) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact exists_mem_quotientNatBall p

end QuotientBalls

/-! ### Subsection 4.1: Finite-Dimensional Equivalence of $\tau_\Phi$ and $\tau_w$ -/

section FiniteDimensionalEquivalence

/-- The canonical 3-vector phase retrieval frame $\Phi = \{e_1, e_2, \alpha e_1 + \beta e_2\}$
in $\mathbb{R}^2$ (Subsection 4.1, Eq. `(4.1)`). -/
noncomputable def r2ThreeVecFrame (α β : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1
  | 2 => α • EuclideanSpace.single 0 1 + β • EuclideanSpace.single 1 1

/-- For $\alpha \neq 0$ and $\beta \neq 0$, $\Phi = \{e_1, e_2, \alpha e_1 + \beta e_2\}$ does
phase retrieval in $\mathbb{R}^2$. -/
theorem r2ThreeVecFrame_doesPhaseRetrieval {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    DoesPhaseRetrieval ℝ (r2ThreeVecFrame α β) := by
  intro x y hxy
  have h0 : |x 0| = |y 0| := by
    simpa [r2ThreeVecFrame, EuclideanSpace.inner_single_right, Real.norm_eq_abs] using hxy 0
  have h1 : |x 1| = |y 1| := by
    simpa [r2ThreeVecFrame, EuclideanSpace.inner_single_right, Real.norm_eq_abs] using hxy 1
  have h2 : |α * x 0 + β * x 1| = |α * y 0 + β * y 1| := by
    simpa [r2ThreeVecFrame, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_single_right, Real.norm_eq_abs] using hxy 2
  have ha2 : x 0 ^ 2 = y 0 ^ 2 := by
    have := congrArg (fun t : ℝ ↦ t ^ 2) h0; simpa only [sq_abs] using this
  have hb2 : x 1 ^ 2 = y 1 ^ 2 := by
    have := congrArg (fun t : ℝ ↦ t ^ 2) h1; simpa only [sq_abs] using this
  have hab2 : (α * x 0 + β * x 1) ^ 2 = (α * y 0 + β * y 1) ^ 2 := by
    have := congrArg (fun t : ℝ ↦ t ^ 2) h2; simpa only [sq_abs] using this
  have hprod : x 0 * x 1 = y 0 * y 1 := by
    have h2αβ : 2 * (α * β) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hα hβ)
    have hx_exp : (α * x 0 + β * x 1) ^ 2 =
        α ^ 2 * x 0 ^ 2 + β ^ 2 * x 1 ^ 2 + 2 * (α * β) * (x 0 * x 1) := by ring
    have hy_exp : (α * y 0 + β * y 1) ^ 2 =
        α ^ 2 * y 0 ^ 2 + β ^ 2 * y 1 ^ 2 + 2 * (α * β) * (y 0 * y 1) := by ring
    have h_lin : 2 * (α * β) * (x 0 * x 1) = 2 * (α * β) * (y 0 * y 1) := by
      calc 2 * (α * β) * (x 0 * x 1)
          = (α * x 0 + β * x 1) ^ 2 - α ^ 2 * x 0 ^ 2 - β ^ 2 * x 1 ^ 2 := by linarith [hx_exp]
        _ = (α * y 0 + β * y 1) ^ 2 - α ^ 2 * y 0 ^ 2 - β ^ 2 * y 1 ^ 2 := by rw [hab2, ha2, hb2]
        _ = 2 * (α * β) * (y 0 * y 1) := by linarith [hy_exp]
    exact mul_left_cancel₀ h2αβ h_lin
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha2 with ha_eq | ha_neg
  · by_cases hy0 : y 0 = 0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2 with hb_eq | hb_neg
      · refine ⟨1, norm_one, ?_⟩
        ext i; fin_cases i <;> simp [ha_eq, hb_eq]
      · refine ⟨-1, by simp, ?_⟩
        ext i; fin_cases i <;> simp [ha_eq, hy0, hb_neg]
    · refine ⟨1, norm_one, ?_⟩
      ext i; fin_cases i
      · simp [ha_eq]
      · simp only [one_smul]
        have h_eq' : y 0 * x 1 = y 0 * y 1 := by
          calc y 0 * x 1 = x 0 * x 1 := by rw [ha_eq]
            _ = y 0 * y 1 := hprod
        exact mul_left_cancel₀ hy0 h_eq'
  · by_cases hy0 : y 0 = 0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2 with hb_eq | hb_neg
      · refine ⟨1, norm_one, ?_⟩
        ext i; fin_cases i <;> simp [ha_neg, hy0, hb_eq]
      · refine ⟨-1, by simp, ?_⟩
        ext i; fin_cases i <;> simp [ha_neg, hb_neg]
    · refine ⟨-1, by simp, ?_⟩
      ext i; fin_cases i
      · simp [ha_neg]
      · simp only [PiLp.neg_apply, neg_smul, one_smul]
        have hneg0 : -y 0 ≠ 0 := neg_ne_zero.mpr hy0
        have h_eq' : (-y 0) * x 1 = (-y 0) * (-y 1) := by
          calc (-y 0) * x 1 = x 0 * x 1 := by rw [ha_neg]
            _ = y 0 * y 1 := hprod
            _ = (-y 0) * (-y 1) := by ring
        exact mul_left_cancel₀ hneg0 h_eq'

/-- Direct sequence verification from Subsection 4.1 (Eq. `(4.1)`): if $\hat{x}_n \to \hat{x}$
in $\tau_\Phi$ for $\Phi = \{e_1, e_2, \alpha e_1 + \beta e_2\}$ ($\alpha, \beta \neq 0$), then
$x_{n,0} x_{n,1} \to x_0 x_1$ and $\hat{x}_n \to \hat{x}$ in $\tau_w$. -/
theorem r2ThreeVecFrame_tendsto_tauW_of_tendsto_tauPhi {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
    (hconv : @Tendsto ℕ (PhaseQuotient ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun n ↦ phaseMk (𝕜 := ℝ) (x n)) atTop
      (@nhds _ (tauPhi ℝ (r2ThreeVecFrame α β)) (phaseMk x₀))) :
    @Tendsto ℕ (PhaseQuotient ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun n ↦ phaseMk (𝕜 := ℝ) (x n)) atTop
      (@nhds _ (tauW ℝ (EuclideanSpace ℝ (Fin 2))) (phaseMk x₀)) := by
  rw [tendsto_tauPhi_iff] at hconv
  rw [tendsto_tauW_iff]
  have ha2 : Tendsto (fun n ↦ x n 0 ^ 2) atTop (nhds (x₀ 0 ^ 2)) := by
    have h0 := (hconv 0).pow 2
    simpa [r2ThreeVecFrame, EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs] using h0
  have hb2 : Tendsto (fun n ↦ x n 1 ^ 2) atTop (nhds (x₀ 1 ^ 2)) := by
    have h1 := (hconv 1).pow 2
    simpa [r2ThreeVecFrame, EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs] using h1
  have hab2 : Tendsto (fun n ↦ (α * x n 0 + β * x n 1) ^ 2) atTop
      (nhds ((α * x₀ 0 + β * x₀ 1) ^ 2)) := by
    have h2 := (hconv 2).pow 2
    simpa [r2ThreeVecFrame, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs] using h2
  have hprod : Tendsto (fun n ↦ x n 0 * x n 1) atTop (nhds (x₀ 0 * x₀ 1)) := by
    have h2αβ : 2 * α * β ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hα) hβ
    have hdiff : Tendsto (fun n ↦
        ((α * x n 0 + β * x n 1) ^ 2 - α ^ 2 * x n 0 ^ 2 - β ^ 2 * x n 1 ^ 2) / (2 * α * β))
        atTop (nhds (x₀ 0 * x₀ 1)) := by
      convert ((hab2.sub (tendsto_const_nhds.mul ha2)).sub (tendsto_const_nhds.mul hb2)).div_const
        (2 * α * β) using 2
      have h_id0 : (α * x₀ 0 + β * x₀ 1) ^ 2 - α ^ 2 * x₀ 0 ^ 2 - β ^ 2 * x₀ 1 ^ 2 =
          x₀ 0 * x₀ 1 * (2 * α * β) := by ring
      rw [h_id0, mul_div_cancel_right₀ _ h2αβ]
    refine hdiff.congr' (Eventually.of_forall fun n ↦ ?_)
    have h_id : (α * x n 0 + β * x n 1) ^ 2 - α ^ 2 * x n 0 ^ 2 - β ^ 2 * x n 1 ^ 2 =
        x n 0 * x n 1 * (2 * α * β) := by ring
    rw [h_id, mul_div_cancel_right₀ _ h2αβ]
  intro y
  have hsq_y : Tendsto (fun n ↦ (x n 0 * y 0 + x n 1 * y 1) ^ 2) atTop
      (nhds ((x₀ 0 * y 0 + x₀ 1 * y 1) ^ 2)) := by
    have hlin : Tendsto (fun n ↦
        y 0 ^ 2 * x n 0 ^ 2 + 2 * y 0 * y 1 * (x n 0 * x n 1) + y 1 ^ 2 * x n 1 ^ 2) atTop
        (nhds ((x₀ 0 * y 0 + x₀ 1 * y 1) ^ 2)) := by
      convert ((tendsto_const_nhds.mul ha2).add (tendsto_const_nhds.mul hprod)).add
        (tendsto_const_nhds.mul hb2) using 2
      ring
    exact hlin.congr' (Eventually.of_forall fun n ↦ by ring)
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hsq_y
  have hinner_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖⟪z, y⟫_ℝ‖ = Real.sqrt ((z 0 * y 0 + z 1 * y 1) ^ 2) := fun z ↦ by
    rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, mul_comm]
  simpa only [Function.comp_def, ← hinner_eq] using hsqrt

/-- The 5-vector family $\Phi = \{e_1, e_2, e_3, \phi_4, \phi_5\}$ in $\mathbb{R}^3$ from
Example 4.8. -/
noncomputable def r3FiveVecFrame (ϕ₄ ϕ₅ : EuclideanSpace ℝ (Fin 3)) :
    Fin 5 → EuclideanSpace ℝ (Fin 3)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1
  | 2 => EuclideanSpace.single 2 1
  | 3 => ϕ₄
  | 4 => ϕ₅

/-- Algebraic cross-elimination identities `(4.2)`–`(4.3)` in Example 4.8 for $\mathbb{R}^3$. -/
theorem r3_cross_elimination (a b c a₀ b₀ c₀ t₁ t₂ t₃ s₁ s₂ s₃ : ℝ) :
    s₂ * s₃ * ((a * b - a₀ * b₀) * (t₁ * t₂) + (a * c - a₀ * c₀) * (t₁ * t₃) +
        (b * c - b₀ * c₀) * (t₂ * t₃)) -
      t₂ * t₃ * ((a * b - a₀ * b₀) * (s₁ * s₂) + (a * c - a₀ * c₀) * (s₁ * s₃) +
        (b * c - b₀ * c₀) * (s₂ * s₃)) =
      (a * b - a₀ * b₀) * (t₂ * s₂ * (t₁ * s₃ - s₁ * t₃)) +
        (a * c - a₀ * c₀) * (t₃ * s₃ * (t₁ * s₂ - s₁ * t₂)) ∧
    s₁ * s₃ * ((a * b - a₀ * b₀) * (t₁ * t₂) + (a * c - a₀ * c₀) * (t₁ * t₃) +
        (b * c - b₀ * c₀) * (t₂ * t₃)) -
      t₁ * t₃ * ((a * b - a₀ * b₀) * (s₁ * s₂) + (a * c - a₀ * c₀) * (s₁ * s₃) +
        (b * c - b₀ * c₀) * (s₂ * s₃)) =
      (a * b - a₀ * b₀) * (t₁ * s₁ * (t₂ * s₃ - s₂ * t₃)) +
        (b * c - b₀ * c₀) * (t₃ * s₃ * (s₁ * t₂ - t₁ * s₂)) := by
  constructor <;> ring

/-- On any finite-dimensional Hilbert space $\mathcal{H}$, every closed ball $\hat{B}_R$ is
compact in $(\hat{\mathcal{H}}, \tau_w)$. -/
theorem isCompact_quotientBall_tauW_of_finiteDimensional {𝕜 : Type*} {H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] (R : ℝ) :
    @IsCompact (PhaseQuotient 𝕜 H) (tauW 𝕜 H) (quotientBall 𝕜 H R) := by
  have : ProperSpace H := FiniteDimensional.proper 𝕜 H
  have hcomp_ball : IsCompact (Metric.closedBall (0 : H) R) := isCompact_closedBall (0 : H) R
  have hcont_pi : @Continuous H (PhaseQuotient 𝕜 H) inferInstance (tauPi 𝕜 H)
      (phaseMk (𝕜 := 𝕜)) := by
    rw [tauPi_def]
    exact continuous_quotient_mk'
  have hid_cont : @Continuous (PhaseQuotient 𝕜 H) (PhaseQuotient 𝕜 H)
      (tauPi 𝕜 H) (tauW 𝕜 H) id :=
    @continuous_id_of_le _ (tauPi 𝕜 H) (tauW 𝕜 H) (tauPi_le_tauW (𝕜 := 𝕜) (H := H))
  have hcont_w : @Continuous H (PhaseQuotient 𝕜 H) inferInstance (tauW 𝕜 H)
      (phaseMk (𝕜 := 𝕜)) :=
    @Continuous.comp _ _ _ inferInstance (tauPi 𝕜 H) (tauW 𝕜 H) (phaseMk (𝕜 := 𝕜)) id
      hid_cont hcont_pi
  exact @IsCompact.image _ _ inferInstance (tauW 𝕜 H) (Metric.closedBall (0 : H) R)
    (phaseMk (𝕜 := 𝕜)) hcomp_ball hcont_w

/-- Helper: whenever `B` is compact in `(PhaseQuotient 𝕜 H, tauW 𝕜 H)` and `Φ` does phase
retrieval, the subspace topologies induced by `tauPhi 𝕜 Φ` and `tauW 𝕜 H` on `B` coincide. -/
private theorem subtype_tauPhi_eq_subtype_tauW_of_isCompact {𝕜 : Type*} {H : Type*} {ι : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {Φ : ι → H} (hPR : DoesPhaseRetrieval 𝕜 Φ) {B : Set (PhaseQuotient 𝕜 H)}
    (hB : @IsCompact (PhaseQuotient 𝕜 H) (tauW 𝕜 H) B) :
    @instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H) (· ∈ B) (tauPhi 𝕜 Φ) =
      @instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H) (· ∈ B) (tauW 𝕜 H) := by
  let tW := @instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H) (· ∈ B) (tauW 𝕜 H)
  let tPhi := @instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H) (· ∈ B) (tauPhi 𝕜 Φ)
  have hT2_Phi : @T2Space (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) :=
    (t2Space_tauPhi_iff_doesPhaseRetrieval (𝕜 := 𝕜) Φ).mp hPR
  refine le_antisymm ?_ (induced_mono (tauW_le_tauPhi (𝕜 := 𝕜) Φ))
  intro U hU
  have hUc_cl_tW : @IsClosed B tW Uᶜ := (@isClosed_compl_iff B tW U).mpr hU
  have hUc_comp_tW : @IsCompact B tW Uᶜ :=
    @IsClosed.isCompact B tW Uᶜ
      (@isCompact_iff_compactSpace _ (tauW 𝕜 H) B |>.mp hB) hUc_cl_tW
  have hval_cont_Phi : @Continuous B (PhaseQuotient 𝕜 H) tW (tauPhi 𝕜 Φ) Subtype.val :=
    @Continuous.comp _ _ _ tW (tauW 𝕜 H) (tauPhi 𝕜 Φ) Subtype.val id
      (@continuous_id_of_le _ (tauW 𝕜 H) (tauPhi 𝕜 Φ) (tauW_le_tauPhi (𝕜 := 𝕜) Φ))
      (@continuous_subtype_val (PhaseQuotient 𝕜 H) (tauW 𝕜 H) (· ∈ B))
  have himg_comp_Phi : @IsCompact (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) (Subtype.val '' Uᶜ) :=
    @IsCompact.image _ _ tW (tauPhi 𝕜 Φ) Uᶜ Subtype.val hUc_comp_tW hval_cont_Phi
  have himg_cl_Phi : @IsClosed (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) (Subtype.val '' Uᶜ) :=
    @IsCompact.isClosed _ (tauPhi 𝕜 Φ) hT2_Phi _ himg_comp_Phi
  have hpre : Subtype.val ⁻¹' (Subtype.val '' Uᶜ) = Uᶜ :=
    Set.preimage_image_eq Uᶜ Subtype.val_injective
  have hcl_pre : @IsClosed B tPhi (Subtype.val ⁻¹' (Subtype.val '' Uᶜ)) :=
    @IsClosed.preimage _ _ tPhi (tauPhi 𝕜 Φ) Subtype.val
      (@continuous_subtype_val (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) (· ∈ B))
      (Subtype.val '' Uᶜ) himg_cl_Phi
  rw [hpre] at hcl_pre
  exact (@isClosed_compl_iff B tPhi U).mp hcl_pre

/-- When $\Phi$ does phase retrieval on a finite-dimensional Hilbert space $\mathcal{H}$, the
subspace topologies induced by $\tau_\Phi$ and $\tau_w$ on $\hat{B}_R$ coincide for all $R$. -/
theorem subtype_tauPhi_eq_subtype_tauW_of_finiteDimensional {𝕜 : Type*} {H : Type*} {ι : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
    {Φ : ι → H} (hPR : DoesPhaseRetrieval 𝕜 Φ) (R : ℝ) :
    @instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H) (· ∈ quotientBall 𝕜 H R) (tauPhi 𝕜 Φ) =
      @instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H) (· ∈ quotientBall 𝕜 H R) (tauW 𝕜 H) :=
  subtype_tauPhi_eq_subtype_tauW_of_isCompact hPR
    (isCompact_quotientBall_tauW_of_finiteDimensional R)

/-- Theorem 4.9: Let $\Phi = \{\phi_i\}_{i \in I_m}$ be a frame for the
finite-dimensional Hilbert space $\mathcal{H}_n$. Then $\tau_\Phi$ and $\tau_w$ are equivalent
if and only if $\Phi$ does phase retrieval in $\mathcal{H}_n$. -/
theorem tauPhi_eq_tauW_iff_doesPhaseRetrieval {𝕜 : Type*} {H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
    {m : ℕ} {Φ : Fin m → H} {A B : ℝ} (hframe : IsFrame 𝕜 Φ A B) :
    tauPhi 𝕜 Φ = tauW 𝕜 H ↔ DoesPhaseRetrieval 𝕜 Φ := by
  constructor
  · intro heq
    rw [t2Space_tauPhi_iff_doesPhaseRetrieval (𝕜 := 𝕜) Φ, heq]
    exact t2Space_tauW
  · intro hPR
    refine le_antisymm ?_ (tauW_le_tauPhi (𝕜 := 𝕜) Φ)
    intro U hU
    rw [@isOpen_iff_mem_nhds _ (tauPhi 𝕜 Φ)]
    intro p hx
    revert hx
    refine Quotient.inductionOn p fun x₀ hx₀ ↦ ?_
    let S : ℝ := ∑ j : Fin m, (‖⟪x₀, Φ j⟫_𝕜‖ + 1) ^ 2
    let R : ℝ := Real.sqrt (S / A) + 1
    have hR_pos : 0 < R := by positivity
    let W : Set (PhaseQuotient 𝕜 H) :=
      ⋂ j : Fin m, phaseModulus (𝕜 := 𝕜) (Φ j) ⁻¹'
        Metric.ball (phaseModulus (𝕜 := 𝕜) (Φ j) (phaseMk x₀)) 1
    have hW_open : @IsOpen (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) W := by
      refine @isOpen_iInter_of_finite _ _ (tauPhi 𝕜 Φ) _ _ fun j ↦ ?_
      have hcont : @Continuous (PhaseQuotient 𝕜 H) ℝ (tauPhi 𝕜 Φ) inferInstance
          (phaseModulus (𝕜 := 𝕜) (Φ j)) :=
        (@continuous_iff_le_induced _ _ (t₁ := tauPhi 𝕜 Φ) (t₂ := inferInstance) _).mpr
          (iInf_le _ j)
      exact @Continuous.isOpen_preimage _ _ (tauPhi 𝕜 Φ) inferInstance
        (phaseModulus (𝕜 := 𝕜) (Φ j)) hcont _ Metric.isOpen_ball
    have hx₀_W : phaseMk (𝕜 := 𝕜) x₀ ∈ W := by
      simp [W]
    have hW_sub : W ⊆ quotientBall 𝕜 H R := by
      intro q hq
      revert hq
      refine Quotient.inductionOn q fun x hx ↦ ?_
      refine phaseMk_mem_quotientBall ?_
      have hcoord : ∀ j : Fin m, ‖⟪x, Φ j⟫_𝕜‖ ≤ ‖⟪x₀, Φ j⟫_𝕜‖ + 1 := fun j ↦ by
        have hm := Set.mem_iInter.mp hx j
        rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hm
        change |‖⟪x, Φ j⟫_𝕜‖ - ‖⟪x₀, Φ j⟫_𝕜‖| < 1 at hm
        rw [abs_sub_lt_iff] at hm
        linarith
      have hsum_le : ∑ j : Fin m, ‖⟪x, Φ j⟫_𝕜‖ ^ 2 ≤ S := by
        dsimp only [S]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        gcongr
        exact hcoord j
      have hframe_low : A * ‖x‖ ^ 2 ≤ ∑ j : Fin m, ‖⟪x, Φ j⟫_𝕜‖ ^ 2 := by
        have h2 := (hframe.2.2 x).2.1
        rwa [tsum_fintype] at h2
      have hnorm_sq : ‖x‖ ^ 2 ≤ S / A := by
        rw [le_div_iff₀' hframe.1]
        linarith
      calc ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm.le
        _ ≤ Real.sqrt (S / A) := Real.sqrt_le_sqrt hnorm_sq
        _ ≤ R := by dsimp only [R]; linarith
    have hsub_eq := subtype_tauPhi_eq_subtype_tauW_of_finiteDimensional (𝕜 := 𝕜) hPR R
    have hU_sub : @IsOpen (quotientBall 𝕜 H R)
        (@instTopologicalSpaceSubtype _ (· ∈ quotientBall 𝕜 H R) (tauW 𝕜 H))
        ((↑) ⁻¹' U) :=
      @Continuous.isOpen_preimage _ _
        (@instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H) (· ∈ quotientBall 𝕜 H R) (tauW 𝕜 H))
        (tauW 𝕜 H) Subtype.val
        (@continuous_subtype_val (PhaseQuotient 𝕜 H) (tauW 𝕜 H) (· ∈ quotientBall 𝕜 H R)) U hU
    rw [← hsub_eq, @isOpen_induced_iff _ _ (tauPhi 𝕜 Φ) _] at hU_sub
    obtain ⟨V, hV_open, hV_eq⟩ := hU_sub
    have hx₀_V : phaseMk (𝕜 := 𝕜) x₀ ∈ V := by
      have hx₀_ball : phaseMk (𝕜 := 𝕜) x₀ ∈ quotientBall 𝕜 H R := hW_sub hx₀_W
      have hmem : (⟨phaseMk (𝕜 := 𝕜) x₀, hx₀_ball⟩ : quotientBall 𝕜 H R) ∈
          (↑) ⁻¹' V := by
        rw [hV_eq]; exact hx₀
      exact hmem
    refine @Filter.mem_of_superset _ _ (V ∩ W) U ?_ ?_
    · exact @IsOpen.mem_nhds _ (tauPhi 𝕜 Φ) (phaseMk x₀) (V ∩ W)
        (@IsOpen.inter _ (tauPhi 𝕜 Φ) _ _ hV_open hW_open) ⟨hx₀_V, hx₀_W⟩
    · rintro q ⟨hqV, hqW⟩
      have hq_ball : q ∈ quotientBall 𝕜 H R := hW_sub hqW
      have hmem : (⟨q, hq_ball⟩ : quotientBall 𝕜 H R) ∈ (↑) ⁻¹' V := hqV
      rw [hV_eq] at hmem
      exact hmem

/-- Example 4.8: For any 5-vector phase retrieval family $\Phi = \{e_1, e_2, e_3, \phi_4, \phi_5\}$
in $\mathbb{R}^3$, $\tau_\Phi = \tau_w$. -/
theorem r3FiveVecFrame_tauPhi_eq_tauW {ϕ₄ ϕ₅ : EuclideanSpace ℝ (Fin 3)}
    (hPR : DoesPhaseRetrieval ℝ (r3FiveVecFrame ϕ₄ ϕ₅)) :
    tauPhi ℝ (r3FiveVecFrame ϕ₄ ϕ₅) = tauW ℝ (EuclideanSpace ℝ (Fin 3)) := by
  let B : ℝ := 3 + ‖ϕ₄‖ ^ 2 + ‖ϕ₅‖ ^ 2
  have hframe : IsFrame ℝ (r3FiveVecFrame ϕ₄ ϕ₅) 1 B := by
    refine ⟨zero_lt_one, ?_, fun f ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩
    · dsimp only [B]; nlinarith [sq_nonneg ‖ϕ₄‖, sq_nonneg ‖ϕ₅‖]
    · rw [tsum_fintype, Fin.sum_univ_five, one_mul, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [r3FiveVecFrame, Fin.isValue, EuclideanSpace.inner_single_right, one_mul,
        RCLike.conj_to_real, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ⟪f, ϕ₄⟫_ℝ, sq_nonneg ⟪f, ϕ₅⟫_ℝ]
    · rw [tsum_fintype, Fin.sum_univ_five]
      simp only [r3FiveVecFrame, Fin.isValue, EuclideanSpace.inner_single_right, one_mul,
        RCLike.conj_to_real, Real.norm_eq_abs, sq_abs]
      have h0 : f 0 ^ 2 ≤ ‖f‖ ^ 2 := by
        simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] using
          show f 0 ^ 2 ≤ f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 by nlinarith [sq_nonneg (f 1), sq_nonneg (f 2)]
      have h1 : f 1 ^ 2 ≤ ‖f‖ ^ 2 := by
        simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] using
          show f 1 ^ 2 ≤ f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 by nlinarith [sq_nonneg (f 0), sq_nonneg (f 2)]
      have h2 : f 2 ^ 2 ≤ ‖f‖ ^ 2 := by
        simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] using
          show f 2 ^ 2 ≤ f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 by nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
      have h3 : ⟪f, ϕ₄⟫_ℝ ^ 2 ≤ ‖ϕ₄‖ ^ 2 * ‖f‖ ^ 2 := by
        calc ⟪f, ϕ₄⟫_ℝ ^ 2 = |⟪f, ϕ₄⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (‖f‖ * ‖ϕ₄‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm f ϕ₄
          _ = ‖ϕ₄‖ ^ 2 * ‖f‖ ^ 2 := by ring
      have h4 : ⟪f, ϕ₅⟫_ℝ ^ 2 ≤ ‖ϕ₅‖ ^ 2 * ‖f‖ ^ 2 := by
        calc ⟪f, ϕ₅⟫_ℝ ^ 2 = |⟪f, ϕ₅⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (‖f‖ * ‖ϕ₅‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm f ϕ₅
          _ = ‖ϕ₅‖ ^ 2 * ‖f‖ ^ 2 := by ring
      dsimp only [B]
      nlinarith
  exact (tauPhi_eq_tauW_iff_doesPhaseRetrieval hframe).mpr hPR

/-- Remark 4.10(i): In a finite-dimensional Hilbert space, a frame $\Phi = \{\phi_i\}_{i \in I_m}$
induces the same topology via $\mathfrak{D}$ and the Bures–Wasserstein metric $D$. -/
theorem tauUniformD_eq_tauD_of_finiteDimensional {𝕜 : Type*} {H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {m : ℕ} {Φ : Fin m → H} {A B : ℝ} (hframe : IsFrame 𝕜 Φ A B) :
    (uniformFrameQuotientPseudoMetricSpace
        hframe.toIsBesselSequence.norm_le_sqrt).toUniformSpace.toTopologicalSpace =
      (buresWassersteinMetricSpace (𝕜 := 𝕜) (H := H)).toUniformSpace.toTopologicalSpace := by
  let pmspU := uniformFrameQuotientPseudoMetricSpace
    (𝕜 := 𝕜) hframe.toIsBesselSequence.norm_le_sqrt
  let mspD := buresWassersteinMetricSpace (𝕜 := 𝕜) (H := H)
  apply le_antisymm
  · rw [← @continuous_id_iff_le _ pmspU.toUniformSpace.toTopologicalSpace
      mspD.toUniformSpace.toTopologicalSpace]
    refine (@Metric.continuous_iff _ _ pmspU mspD.toPseudoMetricSpace id).mpr fun p ε hε ↦ ?_
    have hpos : 0 < Real.sqrt ((m : ℝ) / A) + 1 := by positivity
    refine ⟨ε / (Real.sqrt ((m : ℝ) / A) + 1), div_pos hε hpos, fun q hq ↦ ?_⟩
    change buresWassersteinDist q p < ε
    calc buresWassersteinDist q p
        ≤ Real.sqrt ((m : ℝ) / A) * uniformFrameQuotientDist Φ q p :=
          buresWassersteinDist_le_sqrt_div_mul_uniformFrameQuotientDist hframe q p
      _ ≤ (Real.sqrt ((m : ℝ) / A) + 1) * uniformFrameQuotientDist Φ q p := by
          gcongr
          · exact uniformFrameQuotientDist_nonneg Φ q p
          · linarith
      _ < (Real.sqrt ((m : ℝ) / A) + 1) * (ε / (Real.sqrt ((m : ℝ) / A) + 1)) :=
          mul_lt_mul_of_pos_left hq hpos
      _ = ε := mul_div_cancel₀ _ hpos.ne'
  · rw [← @continuous_id_iff_le _ mspD.toUniformSpace.toTopologicalSpace
      pmspU.toUniformSpace.toTopologicalSpace]
    refine (@Metric.continuous_iff _ _ mspD.toPseudoMetricSpace pmspU id).mpr fun p ε hε ↦ ?_
    have hpos : 0 < Real.sqrt B + 1 := by positivity
    refine ⟨ε / (Real.sqrt B + 1), div_pos hε hpos, fun q hq ↦ ?_⟩
    change uniformFrameQuotientDist Φ q p < ε
    calc uniformFrameQuotientDist Φ q p
        ≤ Real.sqrt B * buresWassersteinDist q p :=
          uniformFrameQuotientDist_le_sqrt_mul_buresWassersteinDist hframe.toIsBesselSequence q p
      _ ≤ (Real.sqrt B + 1) * buresWassersteinDist q p := by
          gcongr
          · exact buresWassersteinDist_nonneg q p
          · linarith
      _ < (Real.sqrt B + 1) * (ε / (Real.sqrt B + 1)) := mul_lt_mul_of_pos_left hq hpos
      _ = ε := mul_div_cancel₀ _ hpos.ne'

/-- Remark 4.10(i): In a finite-dimensional Hilbert space, a phase retrieval frame $\Phi$ induces
coinciding topologies $\tau_{d_\Phi} = \tau_\Phi = \tau_w$ and $\tau_\mathfrak{D} = \tau_D =
\tau_\pi$. -/
theorem tauAll_eq_of_finiteDimensional {𝕜 : Type*} {H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
    {m : ℕ} {Φ : Fin m → H} {A B : ℝ}
    (hframe : IsFrame 𝕜 Φ A B) (hPR : DoesPhaseRetrieval 𝕜 Φ) :
    (frameQuotientPseudoMetricSpace
        hframe.toIsBesselSequence.norm_le_sqrt).toUniformSpace.toTopologicalSpace =
      tauPhi 𝕜 Φ ∧
    tauPhi 𝕜 Φ = tauW 𝕜 H ∧
    (uniformFrameQuotientPseudoMetricSpace
        hframe.toIsBesselSequence.norm_le_sqrt).toUniformSpace.toTopologicalSpace =
      (buresWassersteinMetricSpace (𝕜 := 𝕜) (H := H)).toUniformSpace.toTopologicalSpace ∧
    (buresWassersteinMetricSpace (𝕜 := 𝕜) (H := H)).toUniformSpace.toTopologicalSpace =
      tauPi 𝕜 H :=
  ⟨(tauPhi_eq_tauDPhi_of_finiteDimensional hframe).symm,
   (tauPhi_eq_tauW_iff_doesPhaseRetrieval hframe).mpr hPR,
   tauUniformD_eq_tauD_of_finiteDimensional hframe,
   tauD_eq_tauPi⟩

/-- Remark 4.10(i) infinite-dimensional contrast: for $\Phi = \{e_i + e_j\}_{i < j}$ in
$\ell^2(\mathbb{N}, \mathbb{R})$, $\hat{e}_n \in \hat{B}_1$ and $d_\Phi(\hat{e}_n, \hat{0}) = 1$
for every $n$, whereas $\hat{e}_n \to \hat{0}$ in $\tau_\Phi$. -/
theorem pairSumFamily_stdBasisL2_mem_quotientNatBall (n : ℕ) :
    phaseMk (𝕜 := ℝ) (stdBasisL2 ℝ n) ∈ quotientNatBall ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
  phaseMk_mem_quotientBall (by rw [norm_stdBasisL2]; norm_num)

theorem pairSumFamily_frameQuotientDist_stdBasisL2 (n : ℕ) :
    frameQuotientDist pairSumFamily (phaseMk (𝕜 := ℝ) (stdBasisL2 ℝ n)) (phaseMk 0) = 1 := by
  rw [frameQuotientDist_eq_iSup_abs_sub]
  have hterm_le : ∀ p : PairIndex,
      |‖⟪stdBasisL2 ℝ n, pairSumFamily p⟫_ℝ‖ -
        ‖⟪(0 : lp (fun _ : ℕ ↦ ℝ) 2), pairSumFamily p⟫_ℝ‖| ≤ 1 := fun p ↦ by
    simp only [pairSumFamily_apply, inner_add_right, inner_stdBasisL2, inner_zero_left,
      stdBasisL2_apply, RCLike.conj_to_real, Real.norm_eq_abs]
    have hne : p.1.1 ≠ p.1.2 := p.2.ne
    split_ifs <;> simp_all
  have hbdd : BddAbove (Set.range fun p : PairIndex ↦
      |‖⟪stdBasisL2 ℝ n, pairSumFamily p⟫_ℝ‖ -
        ‖⟪(0 : lp (fun _ : ℕ ↦ ℝ) 2), pairSumFamily p⟫_ℝ‖|) :=
    ⟨1, by rintro _ ⟨p, rfl⟩; exact hterm_le p⟩
  have : Nonempty PairIndex := ⟨⟨(0, 1), Nat.zero_lt_one⟩⟩
  apply le_antisymm
  · exact ciSup_le hterm_le
  · let p_n : PairIndex := ⟨(n, n + 1), Nat.lt_succ_self n⟩
    have hp_n : |‖⟪stdBasisL2 ℝ n, pairSumFamily p_n⟫_ℝ‖ -
        ‖⟪(0 : lp (fun _ : ℕ ↦ ℝ) 2), pairSumFamily p_n⟫_ℝ‖| = 1 := by
      simp [pairSumFamily_apply, inner_add_right, inner_stdBasisL2, stdBasisL2_apply,
        norm_stdBasisL2, p_n]
    exact hp_n ▸ le_ciSup hbdd p_n

/-- Remark 4.10(ii): Necessity of phase retrieval in Theorem 4.9. For the orthonormal basis
$\Phi = \{(1, 0), (0, 1)\}$ in $\mathbb{R}^2$ and $x_k = ((-1)^k, (-1)^{k+1})$,
$\hat{x}_k \to \widehat{(1, 1)}$ in $\tau_\Phi$ while $\hat{x}_k$ does not converge to
$\widehat{(1, 1)}$ in $\tau_w$, so $\tau_\Phi \neq \tau_w$. -/
noncomputable def r2OrthFrame : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1

/-- The alternating sequence $x_k = ((-1)^k, (-1)^{k+1})$ in $\mathbb{R}^2$ from Remark 4.10(ii).
-/
noncomputable def r2AlternatingVec (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ((-1 : ℝ) ^ k) • EuclideanSpace.single 0 1 + ((-1 : ℝ) ^ (k + 1)) • EuclideanSpace.single 1 1

/-- The reference vector $(1, 1)$ in $\mathbb{R}^2$ from Remark 4.10(ii). -/
noncomputable def r2OnesVec : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

theorem r2AlternatingVec_tendsto_tauPhi :
    @Tendsto ℕ (PhaseQuotient ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun k ↦ phaseMk (𝕜 := ℝ) (r2AlternatingVec k)) atTop
      (@nhds _ (tauPhi ℝ r2OrthFrame) (phaseMk r2OnesVec)) := by
  rw [tendsto_tauPhi_iff]
  intro i
  fin_cases i <;>
    simp [r2OrthFrame, r2AlternatingVec, r2OnesVec, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_right]

theorem r2AlternatingVec_not_tendsto_tauW :
    ¬ @Tendsto ℕ (PhaseQuotient ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun k ↦ phaseMk (𝕜 := ℝ) (r2AlternatingVec k)) atTop
      (@nhds _ (tauW ℝ (EuclideanSpace ℝ (Fin 2))) (phaseMk r2OnesVec)) := by
  intro htend
  rw [tendsto_tauW_iff] at htend
  have hy := htend r2OnesVec
  have hconst : ∀ k : ℕ, ‖⟪r2AlternatingVec k, r2OnesVec⟫_ℝ‖ = 0 := fun k ↦ by
    simp only [r2AlternatingVec, r2OnesVec, inner_add_left, inner_add_right, inner_smul_left,
      EuclideanSpace.inner_single_right, Real.norm_eq_abs]
    simp [pow_succ]
  have hlim : ‖⟪r2OnesVec, r2OnesVec⟫_ℝ‖ = 2 := by
    simp only [r2OnesVec, inner_add_left, inner_add_right,
      EuclideanSpace.inner_single_right, Real.norm_eq_abs]
    norm_num
  simp_rw [hconst, hlim] at hy
  exact absurd (tendsto_nhds_unique hy tendsto_const_nhds) (by norm_num)

theorem r2OrthFrame_not_tauPhi_eq_tauW :
    tauPhi ℝ r2OrthFrame ≠ tauW ℝ (EuclideanSpace ℝ (Fin 2)) := by
  intro heq
  apply r2AlternatingVec_not_tendsto_tauW
  rw [← heq]
  exact r2AlternatingVec_tendsto_tauPhi

end FiniteDimensionalEquivalence

/-! ### Subsection 4.2: Direct Limit Topology $\tau_\infty$ and $\sigma$-Compactness -/

section DirectLimitTopology

variable {𝕜 : Type*} {H : Type*} {ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- Banach–Alaoglu compactness of $\hat{B}_R$ in $(\hat{\mathcal{H}}, \tau_w)$ for any Hilbert
space $\mathcal{H}$. -/
theorem isCompact_quotientBall_tauW [CompleteSpace H] (R : ℝ) :
    @IsCompact (PhaseQuotient 𝕜 H) (tauW 𝕜 H) (quotientBall 𝕜 H R) := by
  let ψ : WeakDual 𝕜 H → PhaseQuotient 𝕜 H := fun l ↦
    phaseMk (𝕜 := 𝕜) ((InnerProductSpace.toDual 𝕜 H).symm l)
  have hcont_ψ : @Continuous (WeakDual 𝕜 H) (PhaseQuotient 𝕜 H)
      (instTopologicalSpaceWeakDual 𝕜 H) (tauW 𝕜 H) ψ := by
    rw [tauW_def, continuous_iInf_rng]
    intro y
    rw [continuous_induced_rng]
    dsimp only [Function.comp_def, ψ]
    simp_rw [phaseModulus_mk]
    have heq : (fun l : WeakDual 𝕜 H ↦
        ‖⟪(InnerProductSpace.toDual 𝕜 H).symm l, y⟫_𝕜‖) =
        fun l : WeakDual 𝕜 H ↦ ‖l y‖ := by
      ext l
      have h1 := congrFun
        (congrArg DFunLike.coe ((InnerProductSpace.toDual 𝕜 H).apply_symm_apply l)) y
      simp only [InnerProductSpace.toDual_apply_apply] at h1
      exact congrArg norm h1
    rw [heq]
    exact continuous_norm.comp (WeakDual.eval_continuous y)
  have himg : ψ '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 H) R) =
      quotientBall 𝕜 H R := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      mem_quotientBall_iff, ψ]
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨(InnerProductSpace.toDual 𝕜 H).symm l, ?_, rfl⟩
      have hnorm_l : ‖(WeakDual.toStrongDual l : StrongDual 𝕜 H)‖ =
          ‖(InnerProductSpace.toDual 𝕜 H).symm (WeakDual.toStrongDual l)‖ :=
        ((InnerProductSpace.toDual 𝕜 H).symm.norm_map (WeakDual.toStrongDual l)).symm
      rw [hnorm_l] at hl
      exact hl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨InnerProductSpace.toDual 𝕜 H x, ?_, ?_⟩
      · have hnorm_x : ‖(WeakDual.toStrongDual (InnerProductSpace.toDual 𝕜 H x) :
            StrongDual 𝕜 H)‖ = ‖x‖ :=
          (InnerProductSpace.toDual 𝕜 H).norm_map x
        rw [hnorm_x]
        exact hx
      · simp only [LinearIsometryEquiv.symm_apply_apply]
  rw [← himg]
  exact @IsCompact.image _ _ (instTopologicalSpaceWeakDual 𝕜 H) (tauW 𝕜 H)
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 H) R) ψ
    (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 H) R) hcont_ψ

theorem isCompact_quotientNatBall_tauW [CompleteSpace H] (n : ℕ) :
    @IsCompact (PhaseQuotient 𝕜 H) (tauW 𝕜 H) (quotientNatBall 𝕜 H n) :=
  isCompact_quotientBall_tauW (n : ℝ)

/-- Corollary 4.12(ii): If $\Phi$ does phase retrieval in $\mathcal{H}$, then $\tau_w$ and
$\tau_\Phi$ coincide on $\hat{B}_n$ for every $n \in \mathbb{N}$. -/
theorem subtype_tauPhi_eq_subtype_tauW_quotientNatBall [CompleteSpace H]
    {Φ : ι → H} (hPR : DoesPhaseRetrieval 𝕜 Φ) (n : ℕ) :
    @instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H) (· ∈ quotientNatBall 𝕜 H n) (tauPhi 𝕜 Φ) =
      @instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H) (· ∈ quotientNatBall 𝕜 H n) (tauW 𝕜 H) :=
  subtype_tauPhi_eq_subtype_tauW_of_isCompact hPR (isCompact_quotientNatBall_tauW n)

/-- Corollary 4.12(i): $(\hat{\mathcal{H}}, \tau_w)$ is $\sigma$-compact. -/
theorem sigmaCompactSpace_tauW [CompleteSpace H] :
    @SigmaCompactSpace (PhaseQuotient 𝕜 H) (tauW 𝕜 H) :=
  @SigmaCompactSpace.mk _ (tauW 𝕜 H)
    ⟨quotientNatBall 𝕜 H, isCompact_quotientNatBall_tauW, iUnion_quotientNatBall_eq_univ⟩

/-- Corollary 4.12(i): $(\hat{\mathcal{H}}, \tau_\Phi)$ is $\sigma$-compact for every family
$\Phi$. -/
theorem sigmaCompactSpace_tauPhi [CompleteSpace H] (Φ : ι → H) :
    @SigmaCompactSpace (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) := by
  have hcomp : ∀ n : ℕ, @IsCompact (PhaseQuotient 𝕜 H) (tauPhi 𝕜 Φ) (quotientNatBall 𝕜 H n) := by
    intro n
    have hid_cont : @Continuous (PhaseQuotient 𝕜 H) (PhaseQuotient 𝕜 H)
        (tauW 𝕜 H) (tauPhi 𝕜 Φ) id :=
      @continuous_id_of_le _ (tauW 𝕜 H) (tauPhi 𝕜 Φ) (tauW_le_tauPhi (𝕜 := 𝕜) Φ)
    simpa only [Set.image_id] using
      @IsCompact.image _ _ (tauW 𝕜 H) (tauPhi 𝕜 Φ) (quotientNatBall 𝕜 H n) id
        (isCompact_quotientNatBall_tauW (𝕜 := 𝕜) (H := H) n) hid_cont
  exact @SigmaCompactSpace.mk _ (tauPhi 𝕜 Φ)
    ⟨quotientNatBall 𝕜 H, hcomp, iUnion_quotientNatBall_eq_univ⟩

/-- Remark following Corollary 4.12: In $\ell^2(\mathbb{N}, \mathbb{R})$ with
$\Phi = \{e_i + e_j\}_{i < j}$, the unit sphere quotient
$\hat{B} = \{\hat{x} : \|x\| = 1\}$ is not compact in $(\hat{\mathcal{H}}, \tau_\Phi)$. -/
theorem not_isCompact_unitSphere_tauPhi :
    ¬ @IsCompact (PhaseQuotient ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (tauPhi ℝ pairSumFamily)
      (phaseMk (𝕜 := ℝ) '' Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  intro hcomp
  have hT2 : @T2Space (PhaseQuotient ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (tauPhi ℝ pairSumFamily) :=
    (t2Space_tauPhi_iff_doesPhaseRetrieval (𝕜 := ℝ) pairSumFamily).mp
      pairSumFamily_doesPhaseRetrieval
  have hclosed : @IsClosed (PhaseQuotient ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (tauPhi ℝ pairSumFamily)
      (phaseMk (𝕜 := ℝ) '' Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
    @IsCompact.isClosed _ (tauPhi ℝ pairSumFamily) hT2 _ hcomp
  have hmem_seq : ∀ n : ℕ,
      phaseMk (𝕜 := ℝ) (stdBasisL2 ℝ n) ∈
        phaseMk (𝕜 := ℝ) '' Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := fun n ↦
    ⟨stdBasisL2 ℝ n, by simp [norm_stdBasisL2], rfl⟩
  have htend : @Tendsto ℕ (PhaseQuotient ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (fun n : ℕ ↦ phaseMk (𝕜 := ℝ) (stdBasisL2 ℝ n)) atTop
      (@nhds _ (tauPhi ℝ pairSumFamily)
        (phaseMk (𝕜 := ℝ) (0 : lp (fun _ : ℕ ↦ ℝ) 2))) := by
    rw [tendsto_tauPhi_iff]
    intro p
    have hevent : (fun n : ℕ ↦ ‖⟪stdBasisL2 ℝ n, pairSumFamily p⟫_ℝ‖) =ᶠ[atTop] fun _ ↦ 0 := by
      rw [Filter.EventuallyEq, eventually_atTop]
      refine ⟨max p.1.1 p.1.2 + 1, fun n hn ↦ ?_⟩
      simp only [pairSumFamily_apply, inner_add_right, inner_stdBasisL2,
        stdBasisL2_apply, RCLike.conj_to_real]
      have h1 : p.1.1 ≠ n := by omega
      have h2 : p.1.2 ≠ n := by omega
      simp [h1, h2]
    have hzero : ‖⟪(0 : lp (fun _ : ℕ ↦ ℝ) 2), pairSumFamily p⟫_ℝ‖ = 0 := by simp
    rw [hzero]
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr' hevent.symm
  have h0_in : phaseMk (𝕜 := ℝ) (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈
      phaseMk (𝕜 := ℝ) '' Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    let : TopologicalSpace (PhaseQuotient ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := tauPhi ℝ pairSumFamily
    exact hclosed.mem_of_tendsto htend (Eventually.of_forall hmem_seq)
  rcases h0_in with ⟨x, hx_sphere, hx_eq⟩
  obtain ⟨c, hc1, hc2⟩ := phaseMk_eq_iff.mp hx_eq
  have hx0 : x = 0 := by
    rcases smul_eq_zero.mp hc2 with rfl | h
    · simp at hc1
    · exact h
  simp [hx0] at hx_sphere

variable (𝕜 H)

/-- The direct limit topology $\tau_\infty$ on $\hat{\mathcal{H}} = \bigcup_{n \in \mathbb{N}}
\hat{B}_n$ (Subsection 4.2, Eq. `(4.4)`): $U \subseteq \hat{\mathcal{H}}$ is open in
$\tau_\infty$ if and only if $U \cap \hat{B}_n$ is open in $(\hat{B}_n, \tau_w|_{\hat{B}_n})$
(equivalently $(\hat{B}_n, \tau_\Phi|_{\hat{B}_n})$ for any phase retrieval family $\Phi$) for
every $n \in \mathbb{N}$. -/
@[instance_reducible]
def tauInfty :
    TopologicalSpace (PhaseQuotient 𝕜 H) where
  IsOpen U := ∀ n : ℕ, @IsOpen (quotientNatBall 𝕜 H n)
    (@instTopologicalSpaceSubtype _ (· ∈ quotientNatBall 𝕜 H n) (tauW 𝕜 H))
    ((↑) ⁻¹' U)
  isOpen_univ n := @isOpen_univ _
    (@instTopologicalSpaceSubtype _ (· ∈ quotientNatBall 𝕜 H n) (tauW 𝕜 H))
  isOpen_inter U V hU hV n := by
    rw [Set.preimage_inter]
    exact @IsOpen.inter _
      (@instTopologicalSpaceSubtype _ (· ∈ quotientNatBall 𝕜 H n) (tauW 𝕜 H)) _ _ (hU n) (hV n)
  isOpen_sUnion S hS n := by
    rw [Set.preimage_sUnion]
    refine @isOpen_biUnion _ _
      (@instTopologicalSpaceSubtype _ (· ∈ quotientNatBall 𝕜 H n) (tauW 𝕜 H)) _ _ fun U hU ↦ ?_
    exact hS U hU n

variable {𝕜 H}

theorem isOpen_tauInfty_iff {U : Set (PhaseQuotient 𝕜 H)} :
    @IsOpen (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) U ↔
      ∀ n : ℕ, @IsOpen (quotientNatBall 𝕜 H n)
        (@instTopologicalSpaceSubtype _ (· ∈ quotientNatBall 𝕜 H n) (tauW 𝕜 H))
        ((↑) ⁻¹' U) :=
  Iff.rfl

theorem isClosed_tauInfty_iff {F : Set (PhaseQuotient 𝕜 H)} :
    @IsClosed (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) F ↔
      ∀ n : ℕ, @IsClosed (quotientNatBall 𝕜 H n)
        (@instTopologicalSpaceSubtype _ (· ∈ quotientNatBall 𝕜 H n) (tauW 𝕜 H))
        ((↑) ⁻¹' F) := by
  rw [← @isOpen_compl_iff _ F (tauInfty 𝕜 H), isOpen_tauInfty_iff]
  refine forall_congr' fun n ↦ ?_
  rw [Set.preimage_compl, @isOpen_compl_iff _ ((↑) ⁻¹' F)
    (@instTopologicalSpaceSubtype _ (· ∈ quotientNatBall 𝕜 H n) (tauW 𝕜 H))]

/-- Remark 4.13: $\tau_\infty$ is finer than $\tau_w$ and $\tau_\Phi$
($\tau_\Phi \subseteq \tau_w \subseteq \tau_\infty$). -/
theorem tauInfty_le_tauW : tauInfty 𝕜 H ≤ tauW 𝕜 H := by
  intro U hU
  rw [isOpen_tauInfty_iff]
  intro n
  exact @Continuous.isOpen_preimage _ _
    (@instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H) (· ∈ quotientNatBall 𝕜 H n) (tauW 𝕜 H))
    (tauW 𝕜 H) Subtype.val
    (@continuous_subtype_val (PhaseQuotient 𝕜 H) (tauW 𝕜 H) (· ∈ quotientNatBall 𝕜 H n)) U hU

theorem tauInfty_le_tauPhi (Φ : ι → H) : tauInfty 𝕜 H ≤ tauPhi 𝕜 Φ :=
  (tauInfty_le_tauW (𝕜 := 𝕜) (H := H)).trans (tauW_le_tauPhi (𝕜 := 𝕜) Φ)

theorem t2Space_tauInfty : @T2Space (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) := by
  rw [@t2Space_iff _ (tauInfty 𝕜 H)]
  intro p q hpq
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := (@t2Space_iff _ (tauW 𝕜 H)).mp t2Space_tauW hpq
  exact ⟨U, V, tauInfty_le_tauW U hU, tauInfty_le_tauW V hV, hpU, hqV, hUV⟩

/-- Each $\hat{B}_n$ is compact in $(\hat{\mathcal{H}}, \tau_\infty)$. -/
theorem isCompact_quotientNatBall_tauInfty [CompleteSpace H] (n : ℕ) :
    @IsCompact (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) (quotientNatBall 𝕜 H n) := by
  rw [@isCompact_iff_compactSpace _ (tauInfty 𝕜 H)]
  have hsub_eq :
      @instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H)
        (· ∈ quotientNatBall 𝕜 H n) (tauInfty 𝕜 H) =
      @instTopologicalSpaceSubtype (PhaseQuotient 𝕜 H)
        (· ∈ quotientNatBall 𝕜 H n) (tauW 𝕜 H) := by
    apply le_antisymm
    · exact induced_mono (tauInfty_le_tauW (𝕜 := 𝕜) (H := H))
    · intro W hW
      rw [@isOpen_induced_iff (quotientNatBall 𝕜 H n) (PhaseQuotient 𝕜 H)
        (tauInfty 𝕜 H) W Subtype.val] at hW
      rw [@isOpen_induced_iff (quotientNatBall 𝕜 H n) (PhaseQuotient 𝕜 H)
        (tauW 𝕜 H) W Subtype.val]
      rcases hW with ⟨U, hU, hUW⟩
      have hUn := hU n
      rw [@isOpen_induced_iff (quotientNatBall 𝕜 H n) (PhaseQuotient 𝕜 H)
        (tauW 𝕜 H) (((↑) : quotientNatBall 𝕜 H n → PhaseQuotient 𝕜 H) ⁻¹' U)
        Subtype.val] at hUn
      rcases hUn with ⟨V, hV, hVU⟩
      exact ⟨V, hV, hVU.trans hUW⟩
  rw [hsub_eq]
  exact @isCompact_iff_compactSpace _ (tauW 𝕜 H) _ |>.mp
    (isCompact_quotientNatBall_tauW (𝕜 := 𝕜) (H := H) n)

/-- $(\hat{\mathcal{H}}, \tau_\infty)$ is $\sigma$-compact and hence Lindelöf. -/
theorem sigmaCompactSpace_tauInfty [CompleteSpace H] :
    @SigmaCompactSpace (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) :=
  @SigmaCompactSpace.mk _ (tauInfty 𝕜 H)
    ⟨quotientNatBall 𝕜 H, isCompact_quotientNatBall_tauInfty, iUnion_quotientNatBall_eq_univ⟩

theorem lindelofSpace_tauInfty [CompleteSpace H] :
    @LindelofSpace (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) :=
  @instLindelofSpaceOfSigmaCompactSpace _ (tauInfty 𝕜 H) sigmaCompactSpace_tauInfty

/-- $(\hat{\mathcal{H}}, \tau_\infty)$ is regular: any point $p_0 \notin F$ ($F$ closed in
$\tau_\infty$) is separated from $F$ by disjoint $\tau_\infty$-open neighborhoods constructed
inductively along the tower $\hat{B}_0 \subseteq \hat{B}_1 \subseteq \dots$ of compact Hausdorff
spaces. -/
theorem regularSpace_tauInfty [CompleteSpace H] :
    @RegularSpace (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) := by
  have hT2_infty : @T2Space (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) := t2Space_tauInfty
  rw [@regularSpace_iff _ (tauInfty 𝕜 H)]
  intro F p₀ hF hp₀
  obtain ⟨N₀, hp₀_N₀⟩ := exists_mem_quotientNatBall p₀
  let : TopologicalSpace (PhaseQuotient 𝕜 H) := tauW 𝕜 H
  have : T2Space (PhaseQuotient 𝕜 H) := t2Space_tauW
  have hB_compact : ∀ n : ℕ, IsCompact (quotientNatBall 𝕜 H n) :=
    isCompact_quotientNatBall_tauW
  have hB_closed_W : ∀ n : ℕ, IsClosed (quotientNatBall 𝕜 H n) :=
    fun n ↦ (hB_compact n).isClosed
  have hF_closed_B : ∀ n : ℕ, IsClosed (F ∩ quotientNatBall 𝕜 H n) := fun n ↦ by
    have hFn : IsClosed (((↑) : quotientNatBall 𝕜 H n → PhaseQuotient 𝕜 H) ⁻¹' F) :=
      (isClosed_tauInfty_iff.mp hF) n
    have h1 : IsClosed (Subtype.val '' (((↑) : quotientNatBall 𝕜 H n → PhaseQuotient 𝕜 H) ⁻¹' F)) :=
      (hB_closed_W n).isClosedEmbedding_subtypeVal.isClosedMap _ hFn
    rwa [Set.image_preimage_eq_inter_range, Subtype.range_val] at h1
  -- Inductive step: given disjoint `tauW`-closed subsets `K, L ⊆ B_{n+1}` with `K ∩ F = ∅`,
  -- separate `K` and `R_set = L ∪ (F ∩ B_{n+1})` in `(PhaseQuotient, tauW)` by disjoint open
  -- sets, restrict to `B_{n+1}`, and take `tauW`-closures inside `B_{n+1}`.
  have hstep : ∀ (n : ℕ) (K L : Set (PhaseQuotient 𝕜 H)),
      IsClosed K → IsClosed L →
      K ⊆ quotientNatBall 𝕜 H (n + 1) →
      L ⊆ quotientNatBall 𝕜 H (n + 1) →
      Disjoint K L → Disjoint K F →
      ∃ U' V' K' L' : Set (PhaseQuotient 𝕜 H),
        IsOpen (((↑) : quotientNatBall 𝕜 H (n + 1) → PhaseQuotient 𝕜 H) ⁻¹' U') ∧
        IsOpen (((↑) : quotientNatBall 𝕜 H (n + 1) → PhaseQuotient 𝕜 H) ⁻¹' V') ∧
        IsClosed K' ∧ IsClosed L' ∧
        U' ⊆ K' ∧ K' ⊆ quotientNatBall 𝕜 H (n + 1) ∧
        V' ⊆ L' ∧ L' ⊆ quotientNatBall 𝕜 H (n + 1) ∧
        K ⊆ U' ∧ (L ∪ (F ∩ quotientNatBall 𝕜 H (n + 1))) ⊆ V' ∧
        Disjoint K' L' ∧ Disjoint K' F := by
    intro n K L hK_cl hL_cl hK_sub hL_sub hKL hKF
    let R_set : Set (PhaseQuotient 𝕜 H) := L ∪ (F ∩ quotientNatBall 𝕜 H (n + 1))
    have hR_cl : IsClosed R_set := hL_cl.union (hF_closed_B (n + 1))
    have hR_sub : R_set ⊆ quotientNatBall 𝕜 H (n + 1) :=
      Set.union_subset hL_sub Set.inter_subset_right
    have hKR_disj : Disjoint K R_set := by
      rw [Set.disjoint_left]
      intro x hxK hxR
      rcases hxR with hxL | ⟨hxF, _⟩
      · exact Set.disjoint_left.mp hKL hxK hxL
      · exact Set.disjoint_left.mp hKF hxK hxF
    have hK_comp : IsCompact K := (hB_compact (n + 1)).of_isClosed_subset hK_cl hK_sub
    have hR_comp : IsCompact R_set := (hB_compact (n + 1)).of_isClosed_subset hR_cl hR_sub
    obtain ⟨U₀, W₀, hU₀_open, hW₀_open, hKU₀, hRW₀, hU₀W₀⟩ :=
      SeparatedNhds.of_isCompact_isCompact_isClosed hK_comp hR_comp hR_cl hKR_disj
    let K' : Set (PhaseQuotient 𝕜 H) := closure U₀ ∩ quotientNatBall 𝕜 H (n + 1)
    have hK'_cl : IsClosed K' := isClosed_closure.inter (hB_closed_W (n + 1))
    have hK'_comp : IsCompact K' :=
      (hB_compact (n + 1)).of_isClosed_subset hK'_cl Set.inter_subset_right
    have hK'W₀ : Disjoint K' W₀ := by
      rw [Set.disjoint_left]
      rintro x ⟨hx_cl, _⟩ hxW₀
      have hsub_cl : closure U₀ ⊆ W₀ᶜ :=
        hW₀_open.isClosed_compl.closure_subset_iff.mpr (Set.disjoint_left.mp hU₀W₀)
      exact hsub_cl hx_cl hxW₀
    have hK'R : Disjoint K' R_set := hK'W₀.mono_right hRW₀
    obtain ⟨V₀, W₁, hV₀_open, hW₁_open, hRV₀, hK'W₁, hV₀W₁⟩ :=
      SeparatedNhds.of_isCompact_isCompact_isClosed hR_comp hK'_comp hK'_cl hK'R.symm
    let U' : Set (PhaseQuotient 𝕜 H) := U₀ ∩ quotientNatBall 𝕜 H (n + 1)
    let V' : Set (PhaseQuotient 𝕜 H) := V₀ ∩ quotientNatBall 𝕜 H (n + 1)
    let L' : Set (PhaseQuotient 𝕜 H) := closure V₀ ∩ quotientNatBall 𝕜 H (n + 1)
    have hL'_cl : IsClosed L' := isClosed_closure.inter (hB_closed_W (n + 1))
    have hU'_open : IsOpen (((↑) : quotientNatBall 𝕜 H (n + 1) → PhaseQuotient 𝕜 H) ⁻¹' U') := by
      have hpre : ((↑) : quotientNatBall 𝕜 H (n + 1) → PhaseQuotient 𝕜 H) ⁻¹' U' =
          ((↑) : quotientNatBall 𝕜 H (n + 1) → PhaseQuotient 𝕜 H) ⁻¹' U₀ := by
        ext ⟨x, hx⟩; simp [U']
      rw [hpre]
      exact hU₀_open.preimage continuous_subtype_val
    have hV'_open : IsOpen (((↑) : quotientNatBall 𝕜 H (n + 1) → PhaseQuotient 𝕜 H) ⁻¹' V') := by
      have hpre : ((↑) : quotientNatBall 𝕜 H (n + 1) → PhaseQuotient 𝕜 H) ⁻¹' V' =
          ((↑) : quotientNatBall 𝕜 H (n + 1) → PhaseQuotient 𝕜 H) ⁻¹' V₀ := by
        ext ⟨x, hx⟩; simp [V']
      rw [hpre]
      exact hV₀_open.preimage continuous_subtype_val
    have hL'K' : Disjoint L' K' := by
      rw [Set.disjoint_left]
      rintro x ⟨hx_cl, _⟩ hxK'
      have hsub_cl : closure V₀ ⊆ W₁ᶜ :=
        hW₁_open.isClosed_compl.closure_subset_iff.mpr (Set.disjoint_left.mp hV₀W₁)
      exact hsub_cl hx_cl (hK'W₁ hxK')
    refine ⟨U', V', K', L', hU'_open, hV'_open, hK'_cl, hL'_cl,
      Set.inter_subset_inter_left _ subset_closure, Set.inter_subset_right,
      Set.inter_subset_inter_left _ subset_closure, Set.inter_subset_right,
      Set.subset_inter hKU₀ hK_sub, Set.subset_inter hRV₀ hR_sub, hL'K'.symm, ?_⟩
    rw [Set.disjoint_left]
    intro x hxK' hxF
    exact Set.disjoint_left.mp hK'R hxK' (Or.inr ⟨hxF, hxK'.2⟩)
  -- Base case at `N₀`: apply `hstep` to `K₀ = {p₀}` and `L₀ = ∅` inside `B_{N₀ + 1}`.
  have hK₀_sub : ({p₀} : Set (PhaseQuotient 𝕜 H)) ⊆ quotientNatBall 𝕜 H (N₀ + 1) :=
    Set.singleton_subset_iff.mpr (quotientNatBall_mono (Nat.le_succ N₀) hp₀_N₀)
  obtain ⟨U_base, V_base, K_base, L_base, hU_base, hV_base, hK_base_cl, hL_base_cl,
    hUK_base, hKB_base, hVL_base, hLB_base, hp₀_U_base, hR_V_base, hKL_base, hKF_base⟩ :=
    hstep N₀ {p₀} ∅ isClosed_singleton isClosed_empty hK₀_sub (Set.empty_subset _)
      (Set.disjoint_empty _) (Set.disjoint_singleton_left.mpr hp₀)
  -- Build the sequence `(U_k, V_k, K_k, L_k)` for `k ≥ 0` on `B_{N₀ + 1 + k}` via `Nat.rec`.
  let StepProp (k : ℕ) (Q : Set (PhaseQuotient 𝕜 H) × Set (PhaseQuotient 𝕜 H) ×
      Set (PhaseQuotient 𝕜 H) × Set (PhaseQuotient 𝕜 H)) : Prop :=
    IsOpen (((↑) : quotientNatBall 𝕜 H (N₀ + 1 + k) → PhaseQuotient 𝕜 H) ⁻¹' Q.1) ∧
    IsOpen (((↑) : quotientNatBall 𝕜 H (N₀ + 1 + k) → PhaseQuotient 𝕜 H) ⁻¹' Q.2.1) ∧
    IsClosed Q.2.2.1 ∧ IsClosed Q.2.2.2 ∧
    Q.1 ⊆ Q.2.2.1 ∧ Q.2.2.1 ⊆ quotientNatBall 𝕜 H (N₀ + 1 + k) ∧
    Q.2.1 ⊆ Q.2.2.2 ∧ Q.2.2.2 ⊆ quotientNatBall 𝕜 H (N₀ + 1 + k) ∧
    Disjoint Q.2.2.1 Q.2.2.2 ∧ Disjoint Q.2.2.1 F
  let seq : ∀ k : ℕ, Subtype (StepProp k) :=
    Nat.rec
      ⟨(U_base, V_base, K_base, L_base),
       hU_base, hV_base, hK_base_cl, hL_base_cl, hUK_base, hKB_base, hVL_base, hLB_base,
       hKL_base, hKF_base⟩
      fun k prev ↦
        have hK_next : prev.1.2.2.1 ⊆ quotientNatBall 𝕜 H (N₀ + 1 + k + 1) :=
          prev.2.2.2.2.2.2.1.trans (quotientNatBall_mono (Nat.le_succ _))
        have hL_next : prev.1.2.2.2 ⊆ quotientNatBall 𝕜 H (N₀ + 1 + k + 1) :=
          prev.2.2.2.2.2.2.2.2.1.trans (quotientNatBall_mono (Nat.le_succ _))
        have hex := hstep (N₀ + 1 + k) prev.1.2.2.1 prev.1.2.2.2
          prev.2.2.2.1 prev.2.2.2.2.1 hK_next hL_next
          prev.2.2.2.2.2.2.2.2.2.1 prev.2.2.2.2.2.2.2.2.2.2
        ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex),
          Classical.choose (Classical.choose_spec (Classical.choose_spec hex)),
          Classical.choose (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec hex)))),
          by
            have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
              (Classical.choose_spec hex)))
            exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
              hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
              hs.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  have hseq_mono : ∀ k : ℕ,
      (seq k).1.2.2.1 ⊆ (seq (k + 1)).1.1 ∧
      ((seq k).1.2.2.2 ∪ (F ∩ quotientNatBall 𝕜 H (N₀ + 1 + k + 1))) ⊆ (seq (k + 1)).1.2.1 := by
    intro k
    have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hstep (N₀ + 1 + k) (seq k).1.2.2.1 (seq k).1.2.2.2
        (seq k).2.2.2.1 (seq k).2.2.2.2.1
        ((seq k).2.2.2.2.2.2.1.trans (quotientNatBall_mono (Nat.le_succ _)))
        ((seq k).2.2.2.2.2.2.2.2.1.trans (quotientNatBall_mono (Nat.le_succ _)))
        (seq k).2.2.2.2.2.2.2.2.2.1 (seq k).2.2.2.2.2.2.2.2.2.2))))
    exact ⟨hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1⟩
  have hU_chain : ∀ a b : ℕ, a ≤ b → (seq a).1.1 ⊆ (seq b).1.1 := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih =>
        exact ih.trans ((seq m).2.2.2.2.2.1.trans (hseq_mono m).1)
  have hV_chain : ∀ a b : ℕ, a ≤ b → (seq a).1.2.1 ⊆ (seq b).1.2.1 := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih =>
        exact ih.trans ((seq m).2.2.2.2.2.2.2.1.trans
          (Set.subset_union_left.trans (hseq_mono m).2))
  have hK_chain : ∀ a b : ℕ, a ≤ b → (seq a).1.2.2.1 ⊆ (seq b).1.2.2.1 := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih =>
        exact ih.trans ((hseq_mono m).1.trans (seq (m + 1)).2.2.2.2.2.1)
  have hL_chain : ∀ a b : ℕ, a ≤ b → (seq a).1.2.2.2 ⊆ (seq b).1.2.2.2 := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih =>
        exact ih.trans (Set.subset_union_left.trans
          ((hseq_mono m).2.trans (seq (m + 1)).2.2.2.2.2.2.2.1))
  let U_tot : Set (PhaseQuotient 𝕜 H) := ⋃ k : ℕ, (seq k).1.1
  let V_tot : Set (PhaseQuotient 𝕜 H) := ⋃ k : ℕ, (seq k).1.2.1
  have hU_open : @IsOpen (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) U_tot := by
    rw [isOpen_tauInfty_iff]
    intro m
    let k₀ := m
    have h_eq : ((↑) : quotientNatBall 𝕜 H m → PhaseQuotient 𝕜 H) ⁻¹' U_tot =
        ⋃ k ∈ Set.Ici k₀, ((↑) : quotientNatBall 𝕜 H m → PhaseQuotient 𝕜 H) ⁻¹' (seq k).1.1 := by
      ext ⟨x, hx⟩
      simp only [U_tot, Set.mem_preimage, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨max k k₀, le_max_right _ _, hU_chain k (max k k₀) (le_max_left _ _) hk⟩
      · rintro ⟨k, _, hk⟩
        exact ⟨k, hk⟩
    rw [h_eq]
    refine isOpen_biUnion fun k hk ↦ ?_
    have hk' : k₀ ≤ k := hk
    have hm_le : m ≤ N₀ + 1 + k := by omega
    let emb : quotientNatBall 𝕜 H m → quotientNatBall 𝕜 H (N₀ + 1 + k) :=
      fun x ↦ ⟨x.1, quotientNatBall_mono hm_le x.2⟩
    have hemb_cont : Continuous emb := continuous_subtype_val.subtype_mk _
    exact hemb_cont.isOpen_preimage _ (seq k).2.1
  have hV_open : @IsOpen (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) V_tot := by
    rw [isOpen_tauInfty_iff]
    intro m
    let k₀ := m
    have h_eq : ((↑) : quotientNatBall 𝕜 H m → PhaseQuotient 𝕜 H) ⁻¹' V_tot =
        ⋃ k ∈ Set.Ici k₀,
          ((↑) : quotientNatBall 𝕜 H m → PhaseQuotient 𝕜 H) ⁻¹' (seq k).1.2.1 := by
      ext ⟨x, hx⟩
      simp only [V_tot, Set.mem_preimage, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨max k k₀, le_max_right _ _, hV_chain k (max k k₀) (le_max_left _ _) hk⟩
      · rintro ⟨k, _, hk⟩
        exact ⟨k, hk⟩
    rw [h_eq]
    refine isOpen_biUnion fun k hk ↦ ?_
    have hk' : k₀ ≤ k := hk
    have hm_le : m ≤ N₀ + 1 + k := by omega
    let emb : quotientNatBall 𝕜 H m → quotientNatBall 𝕜 H (N₀ + 1 + k) :=
      fun x ↦ ⟨x.1, quotientNatBall_mono hm_le x.2⟩
    have hemb_cont : Continuous emb := continuous_subtype_val.subtype_mk _
    exact hemb_cont.isOpen_preimage _ (seq k).2.2.1
  have hp₀_U : p₀ ∈ U_tot := Set.mem_iUnion.mpr ⟨0, hp₀_U_base (Set.mem_singleton p₀)⟩
  have hF_V : F ⊆ V_tot := by
    intro x hxF
    obtain ⟨m, hxm⟩ := exists_mem_quotientNatBall x
    by_cases hm : m ≤ N₀ + 1
    · have hx_in : x ∈ (∅ : Set (PhaseQuotient 𝕜 H)) ∪
          (F ∩ quotientNatBall 𝕜 H (N₀ + 1)) :=
        Or.inr ⟨hxF, quotientNatBall_mono hm hxm⟩
      exact Set.mem_iUnion.mpr ⟨0, hR_V_base hx_in⟩
    · push Not at hm
      let k := m - (N₀ + 1)
      have hmk : m = N₀ + 1 + k := by omega
      have hxm' : x ∈ quotientNatBall 𝕜 H (N₀ + 1 + k + 1) :=
        quotientNatBall_mono (Nat.le_succ _) (hmk ▸ hxm)
      exact Set.mem_iUnion.mpr ⟨k + 1, (hseq_mono k).2 (Or.inr ⟨hxF, hxm'⟩)⟩
  have hUV_disj : Disjoint U_tot V_tot := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hxU
    obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp hxV
    let c := max a b
    have hxK : x ∈ (seq c).1.2.2.1 :=
      hK_chain a c (le_max_left a b) ((seq a).2.2.2.2.2.1 hxa)
    have hxL : x ∈ (seq c).1.2.2.2 :=
      hL_chain b c (le_max_right a b) ((seq b).2.2.2.2.2.2.2.1 hxb)
    exact Set.disjoint_left.mp (seq c).2.2.2.2.2.2.2.2.2.1 hxK hxL
  have hU_mem : U_tot ∈ @nhds (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) p₀ :=
    @IsOpen.mem_nhds _ (tauInfty 𝕜 H) p₀ U_tot hU_open hp₀_U
  have hV_mem : V_tot ∈ @nhdsSet (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) F :=
    (@IsOpen.mem_nhdsSet (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) V_tot F hV_open).mpr hF_V
  exact Filter.disjoint_of_disjoint_of_mem hUV_disj.symm hV_mem hU_mem

/-- Theorem 4.11: The projective quotient $\hat{\mathcal{H}}$ endowed
with the direct limit topology $\tau_\infty$ is paracompact. -/
theorem paracompactSpace_tauInfty [CompleteSpace H] :
    @ParacompactSpace (PhaseQuotient 𝕜 H) (tauInfty 𝕜 H) :=
  @TauCeti.paracompactSpace_of_regularSpace_lindelofSpace _ (tauInfty 𝕜 H)
    regularSpace_tauInfty lindelofSpace_tauInfty

/-- The direct limit distance $d_\infty(\hat{x}, \hat{y}) = \inf \{d_k(\hat{x}, \hat{y}) :
k \in \mathbb{N}, \hat{x}, \hat{y} \in \hat{B}_k\}$ associated with a compatible metric $d$
(and its restrictions $d_k$ to $\hat{B}_k$, Subsection 4.2, Eq. `(4.5)`). -/
noncomputable def directLimitDist (msp : MetricSpace (PhaseQuotient 𝕜 H))
    (p q : PhaseQuotient 𝕜 H) : ℝ :=
  sInf {r : ℝ | ∃ k : ℕ, p ∈ quotientNatBall 𝕜 H k ∧ q ∈ quotientNatBall 𝕜 H k ∧
    r = @dist (PhaseQuotient 𝕜 H) msp.toDist p q}

theorem directLimitDist_eq_dist (msp : MetricSpace (PhaseQuotient 𝕜 H))
    (p q : PhaseQuotient 𝕜 H) :
    directLimitDist msp p q = @dist (PhaseQuotient 𝕜 H) msp.toDist p q := by
  obtain ⟨kp, hkp⟩ := exists_mem_quotientNatBall p
  obtain ⟨kq, hkq⟩ := exists_mem_quotientNatBall q
  let k := max kp kq
  have hmem : @dist (PhaseQuotient 𝕜 H) msp.toDist p q ∈
      {r : ℝ | ∃ n : ℕ, p ∈ quotientNatBall 𝕜 H n ∧ q ∈ quotientNatBall 𝕜 H n ∧
        r = @dist (PhaseQuotient 𝕜 H) msp.toDist p q} :=
    ⟨k, quotientNatBall_mono (le_max_left _ _) hkp,
     quotientNatBall_mono (le_max_right _ _) hkq, rfl⟩
  apply le_antisymm
  · exact csInf_le ⟨@dist _ msp.toDist p q, by rintro _ ⟨_, _, _, rfl⟩; exact le_rfl⟩ hmem
  · exact le_csInf ⟨_, hmem⟩ (by rintro _ ⟨_, _, _, rfl⟩; exact le_rfl)

/-- For a compatible metric $d$ on $(\hat{\mathcal{H}}, \tau_\Phi)$, $(\hat{\mathcal{H}}, d_\infty)$
is a metric space whose topology satisfies $\tau_{d_\infty} \subseteq \tau_w \subseteq \tau_\infty$.
-/
@[instance_reducible]
noncomputable def directLimitMetricSpace (msp : MetricSpace (PhaseQuotient 𝕜 H)) :
    MetricSpace (PhaseQuotient 𝕜 H) :=
  msp.replaceDist (directLimitDist msp)
    (funext fun p ↦ funext fun q ↦ directLimitDist_eq_dist msp p q)

theorem tauDirectLimit_le_tauW {Φ : ι → H} (msp : MetricSpace (PhaseQuotient 𝕜 H))
    (hcompat : msp.toUniformSpace.toTopologicalSpace = tauPhi 𝕜 Φ) :
    tauW 𝕜 H ≤ (directLimitMetricSpace msp).toUniformSpace.toTopologicalSpace := by
  have htop : (directLimitMetricSpace msp).toUniformSpace.toTopologicalSpace =
      msp.toUniformSpace.toTopologicalSpace := by
    ext U
    rw [@Metric.isOpen_iff _ (directLimitMetricSpace msp).toPseudoMetricSpace,
      @Metric.isOpen_iff _ msp.toPseudoMetricSpace]
    have hdist_eq : ∀ p q : PhaseQuotient 𝕜 H,
        @dist _ (directLimitMetricSpace msp).toDist p q = @dist _ msp.toDist p q :=
      fun p q ↦ directLimitDist_eq_dist msp p q
    simp only [Metric.mem_ball, Set.subset_def, hdist_eq]
  rw [htop, hcompat]
  exact tauW_le_tauPhi (𝕜 := 𝕜) Φ

end DirectLimitTopology

end Papers.arxiv_2408_05317
