module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heshan Fernando, Han Shen, Parikshit Ram,
   Yi Zhou, Horst Samulowitz, Nathalie Baracaldo, Tianyi Chen, "Understanding Forgetting in LLM
   Supervised Fine-Tuning and Preference Learning -- A Convex Optimization Perspective",
   arXiv:2410.15483 (v4), https://arxiv.org/abs/2410.15483. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2410_15483.Defs

/-!
# Adaptive Chebyshev Scalarization (`MAXRIGHT` and Memory-Efficient `MAXRIGHT`)

Weighted Chebyshev maximum suboptimality scalarization, Pareto-efficiency guarantees, adaptive
alternating updates (`MAXRIGHT`), and periodic stale-evaluation updates (Memory-Efficient
`MAXRIGHT`) for `arXiv:2410.15483v4`.

## Main declarations

- **Weighted Chebyshev suboptimality objective & Pareto optimality**: `maxSuboptObj`,
  `isWeaklyEfficient_of_isMinOn_maxSuboptObj`,
  `isWeaklyEfficient_of_isMinOn_maxSuboptObj_optVal`,
  `isEfficient_of_unique_isMinOn_maxSuboptObj`, `exists_isEfficient_isMinOn_maxSuboptObj`.
- **`MAXRIGHT` sampling space, probability measure & adaptive alternating optimization**:
  `MaxrightOutcome`, `maxrightStepPMF`, `maxrightPMF`, `maxrightMeasure`,
  `maxrightDpoGap`, `maxrightSftGap`, `maxrightStep`, `maxrightIterate`,
  `maxrightIterate_mem`, `maxrightOutput`.
- **Memory-Efficient `MAXRIGHT`**: `memEffMaxrightStep`, `memEffMaxrightIterate`,
  `memEffMaxrightIterate_fst_mem`, `memEffMaxrightOutput`,
  `memEffMaxrightIterate_one_fst_eq_maxrightIterate`,
  `memEffMaxrightOutput_one_eq_maxrightOutput`.

## Source correspondence

- `main.tex` (`arXiv:2410.15483v4`):
  - Section 4.2: Equation (12), Algorithm 2 (`MAXRIGHT`), Pareto optimality of Chebyshev
    scalarization (lines 574–576), and stale periodic evaluation formulas (lines 578–586).
  - Appendix C: Algorithm 3 (Memory-Efficient `MAXRIGHT`).
-/

public section

open Set MeasureTheory

namespace Papers.arxiv_2410_15483

section Maxright

variable {d N₁ N₂ : ℕ} {X Y : Type*}

/-- Weighted Chebyshev (maximum weighted suboptimality) objective
`f_{Max, λ}(θ) = max(λ (f₁(θ) - f₁^*), (1 - λ) (f₂(θ) - f₂^*))`. -/
def maxSuboptObj {E : Type*} (f₁ f₂ : E → ℝ) (f₁_star f₂_star lam : ℝ) (θ : E) : ℝ :=
  max (lam * (f₁ θ - f₁_star)) ((1 - lam) * (f₂ θ - f₂_star))

theorem maxSuboptObj_def {E : Type*} (f₁ f₂ : E → ℝ) (f₁_star f₂_star lam : ℝ) (θ : E) :
    maxSuboptObj f₁ f₂ f₁_star f₂_star lam θ =
      max (lam * (f₁ θ - f₁_star)) ((1 - lam) * (f₂ θ - f₂_star)) := by rfl

@[simp]
theorem maxSuboptObj_apply {E : Type*} (f₁ f₂ : E → ℝ) (f₁_star f₂_star lam : ℝ) (θ : E) :
    maxSuboptObj f₁ f₂ f₁_star f₂_star lam θ =
      max (lam * (f₁ θ - f₁_star)) ((1 - lam) * (f₂ θ - f₂_star)) := by rfl

/-- For `λ ∈ (0, 1)`, every minimizer of `f_{Max, λ}` on `Θ` is weakly Pareto optimal
(`Multiobjective.IsWeaklyEfficient`). -/
theorem isWeaklyEfficient_of_isMinOn_maxSuboptObj {E : Type*} {Θ : Set E} {f₁ f₂ : E → ℝ}
    {f₁_star f₂_star lam : ℝ} {θ_star : E} (hmem : θ_star ∈ Θ) (hlam₀ : 0 < lam)
    (hlam₁ : lam < 1) (hmin : IsMinOn (maxSuboptObj f₁ f₂ f₁_star f₂_star lam) Θ θ_star) :
    Multiobjective.IsWeaklyEfficient Θ (fun θ ↦ ![f₁ θ, f₂ θ]) θ_star := by
  rw [Multiobjective.isWeaklyEfficient_iff]
  refine ⟨hmem, fun u hu hdom ↦ ?_⟩
  have h0 : f₁ u < f₁ θ_star := by simpa using hdom 0
  have h1 : f₂ u < f₂ θ_star := by simpa using hdom 1
  have hm1 : lam * (f₁ u - f₁_star) < lam * (f₁ θ_star - f₁_star) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right h0 f₁_star) hlam₀
  have hm2 : (1 - lam) * (f₂ u - f₂_star) < (1 - lam) * (f₂ θ_star - f₂_star) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right h1 f₂_star) (by linarith)
  have hstrict : maxSuboptObj f₁ f₂ f₁_star f₂_star lam u <
      maxSuboptObj f₁ f₂ f₁_star f₂_star lam θ_star :=
    max_lt (hm1.trans_le (le_max_left _ _)) (hm2.trans_le (le_max_right _ _))
  exact not_le_of_gt hstrict (hmin hu)

/-- For `λ ∈ [0, 1]`, any minimizer on `Θ` of the ideal-point weighted Chebyshev objective
`maxSuboptObj f₁ f₂ (optVal Θ f₁) (optVal Θ f₂) lam` is weakly Pareto optimal
(`Multiobjective.IsWeaklyEfficient`), provided `f₁` and `f₂` are bounded below on `Θ`. -/
theorem isWeaklyEfficient_of_isMinOn_maxSuboptObj_optVal {E : Type*} {Θ : Set E}
    {f₁ f₂ : E → ℝ} {lam : ℝ} {θ_star : E} (hmem : θ_star ∈ Θ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hbdd₁ : BddBelow (f₁ '' Θ)) (hbdd₂ : BddBelow (f₂ '' Θ))
    (hmin : IsMinOn (maxSuboptObj f₁ f₂ (optVal Θ f₁) (optVal Θ f₂) lam) Θ θ_star) :
    Multiobjective.IsWeaklyEfficient Θ (fun θ ↦ ![f₁ θ, f₂ θ]) θ_star := by
  rcases eq_or_lt_of_le hlam₀ with rfl | h0
  · rw [Multiobjective.isWeaklyEfficient_iff]
    refine ⟨hmem, fun u hu hdom ↦ ?_⟩
    have h2 : f₂ u < f₂ θ_star := by simpa using hdom 1
    have hle2 : optVal Θ f₂ ≤ f₂ u := by
      rw [optVal_def]
      exact csInf_le hbdd₂ ⟨u, hu, rfl⟩
    have hstrict : maxSuboptObj f₁ f₂ (optVal Θ f₁) (optVal Θ f₂) 0 u <
        maxSuboptObj f₁ f₂ (optVal Θ f₁) (optVal Θ f₂) 0 θ_star := by
      simp only [maxSuboptObj_apply, zero_mul, sub_zero, one_mul]
      exact max_lt (lt_max_of_lt_right (by linarith)) (lt_max_of_lt_right (by linarith))
    exact not_le_of_gt hstrict (hmin hu)
  · rcases eq_or_lt_of_le hlam₁ with rfl | h1
    · rw [Multiobjective.isWeaklyEfficient_iff]
      refine ⟨hmem, fun u hu hdom ↦ ?_⟩
      have h1' : f₁ u < f₁ θ_star := by simpa using hdom 0
      have hle1 : optVal Θ f₁ ≤ f₁ u := by
        rw [optVal_def]
        exact csInf_le hbdd₁ ⟨u, hu, rfl⟩
      have hstrict : maxSuboptObj f₁ f₂ (optVal Θ f₁) (optVal Θ f₂) 1 u <
          maxSuboptObj f₁ f₂ (optVal Θ f₁) (optVal Θ f₂) 1 θ_star := by
        simp only [maxSuboptObj_apply, one_mul, sub_self, zero_mul]
        exact max_lt (lt_max_of_lt_left (by linarith)) (lt_max_of_lt_left (by linarith))
      exact not_le_of_gt hstrict (hmin hu)
    · exact isWeaklyEfficient_of_isMinOn_maxSuboptObj hmem h0 h1 hmin

/-- For `λ ∈ [0, 1]`, any unique minimizer of `f_{Max, λ}` on `Θ` is Pareto optimal
(`Multiobjective.IsEfficient`). -/
theorem isEfficient_of_unique_isMinOn_maxSuboptObj {E : Type*} {Θ : Set E} {f₁ f₂ : E → ℝ}
    {f₁_star f₂_star lam : ℝ} {θ_star : E} (hmem : θ_star ∈ Θ) (hlam₀ : 0 ≤ lam)
    (hlam₁ : lam ≤ 1) (hmin : IsMinOn (maxSuboptObj f₁ f₂ f₁_star f₂_star lam) Θ θ_star)
    (huniq : ∀ u ∈ Θ, IsMinOn (maxSuboptObj f₁ f₂ f₁_star f₂_star lam) Θ u → u = θ_star) :
    Multiobjective.IsEfficient Θ (fun θ ↦ ![f₁ θ, f₂ θ]) θ_star := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨hmem, fun u hu hle i hlt ↦ ?_⟩
  have h0 : f₁ u ≤ f₁ θ_star := by simpa using hle 0
  have h1 : f₂ u ≤ f₂ θ_star := by simpa using hle 1
  have hm_le : maxSuboptObj f₁ f₂ f₁_star f₂_star lam u ≤
      maxSuboptObj f₁ f₂ f₁_star f₂_star lam θ_star :=
    max_le
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right h0 f₁_star) hlam₀).trans (le_max_left _ _))
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right h1 f₂_star) (by linarith)).trans
        (le_max_right _ _))
  have hu_min : IsMinOn (maxSuboptObj f₁ f₂ f₁_star f₂_star lam) Θ u :=
    fun v hv ↦ hm_le.trans (hmin hv)
  have hu_eq : u = θ_star := huniq u hu hu_min
  subst hu_eq
  exact lt_irrefl _ hlt

/-- On any nonempty compact set `Θ` with continuous objectives `f₁, f₂`, for every `λ ∈ [0, 1]`
there exists a minimizer of `f_{Max, λ}` on `Θ` that is Pareto optimal
(`Multiobjective.IsEfficient`). -/
theorem exists_isEfficient_isMinOn_maxSuboptObj {E : Type*} [TopologicalSpace E] {Θ : Set E}
    (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ) {f₁ f₂ : E → ℝ}
    (hf₁ : ContinuousOn f₁ Θ) (hf₂ : ContinuousOn f₂ Θ)
    (f₁_star f₂_star : ℝ) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    ∃ θ_star ∈ Θ, IsMinOn (maxSuboptObj f₁ f₂ f₁_star f₂_star lam) Θ θ_star ∧
      Multiobjective.IsEfficient Θ (fun θ ↦ ![f₁ θ, f₂ θ]) θ_star := by
  let F := maxSuboptObj f₁ f₂ f₁_star f₂_star lam
  have hF_cont : ContinuousOn F Θ :=
    (continuousOn_const.mul (hf₁.sub continuousOn_const)).sup
      (continuousOn_const.mul (hf₂.sub continuousOn_const))
  obtain ⟨u₀, hu₀, hu₀_min⟩ := hΘ_comp.exists_isMinOn hΘ_ne hF_cont
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_comp
  let Ksub : Set Θ := (Θ.domRestrict F) ⁻¹' Iic (F u₀)
  have hKsub_closed : IsClosed Ksub :=
    isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hF_cont)
  have hM_comp : IsCompact (Subtype.val '' Ksub) :=
    hKsub_closed.isCompact.image continuous_subtype_val
  have hM_ne : (Subtype.val '' Ksub).Nonempty := ⟨u₀, ⟨u₀, hu₀⟩, le_rfl, rfl⟩
  obtain ⟨θ_star, hθ_star_M, hsum_min⟩ :=
    hM_comp.exists_isMinOn hM_ne ((hf₁.add hf₂).mono (by rintro _ ⟨x, _, rfl⟩; exact x.2))
  rcases hθ_star_M with ⟨⟨θ_star, hθ_star_Θ⟩, hθ_star_le, rfl⟩
  have hθ_star_min : IsMinOn F Θ θ_star := fun v hv ↦ hθ_star_le.trans (hu₀_min hv)
  refine ⟨θ_star, hθ_star_Θ, hθ_star_min, ?_⟩
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨hθ_star_Θ, fun v hv hle i hlt ↦ ?_⟩
  have hv0 : f₁ v ≤ f₁ θ_star := by simpa using hle 0
  have hv1 : f₂ v ≤ f₂ θ_star := by simpa using hle 1
  have hvF : F v ≤ F θ_star :=
    max_le
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right hv0 f₁_star) hlam₀).trans
        (le_max_left _ _))
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right hv1 f₂_star) (by linarith)).trans
        (le_max_right _ _))
  have hvM : v ∈ Subtype.val '' Ksub := ⟨⟨v, hv⟩, hvF.trans hθ_star_le, rfl⟩
  have hsum_le : f₁ θ_star + f₂ θ_star ≤ f₁ v + f₂ v := hsum_min hvM
  fin_cases i
  · have : f₁ v < f₁ θ_star := by simpa using hlt
    linarith
  · have : f₂ v < f₂ θ_star := by simpa using hlt
    linarith

/-- Sample space for `MAXRIGHT` and Memory-Efficient `MAXRIGHT` across `T - 1` steps, each
drawing independent uniform dataset indices `(u_t, v_t) ∈ Fin N₁ × Fin N₂`. -/
abbrev MaxrightOutcome (N₁ N₂ T : ℕ) : Type :=
  Fin (T - 1) → Fin N₁ × Fin N₂

/-- Single-step uniform independent product `PMF` over `Fin N₁ × Fin N₂`. -/
noncomputable def maxrightStepPMF (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    PMF (Fin N₁ × Fin N₂) :=
  (PMF.uniformFintype (Fin N₁)).bind fun u ↦
    (PMF.uniformFintype (Fin N₂)).map fun v ↦ (u, v)

/-- Uniform i.i.d. product `PMF` over `MaxrightOutcome N₁ N₂ T`. -/
noncomputable def maxrightPMF (N₁ N₂ T : ℕ) [NeZero N₁] [NeZero N₂] :
    PMF (MaxrightOutcome N₁ N₂ T) :=
  ProbabilityTheory.prodPMF fun _ : Fin (T - 1) ↦ maxrightStepPMF N₁ N₂

/-- Canonical uniform probability measure over `MaxrightOutcome N₁ N₂ T`. -/
noncomputable def maxrightMeasure (N₁ N₂ T : ℕ) [NeZero N₁] [NeZero N₂] :
    Measure (MaxrightOutcome N₁ N₂ T) :=
  (maxrightPMF N₁ N₂ T).toMeasure

theorem maxrightMeasure_def (N₁ N₂ T : ℕ) [NeZero N₁] [NeZero N₂] :
    maxrightMeasure N₁ N₂ T = (maxrightPMF N₁ N₂ T).toMeasure := by rfl

/-- `maxrightMeasure` is a genuine probability measure. -/
instance instIsProbabilityMeasureMaxrightMeasure (N₁ N₂ T : ℕ) [NeZero N₁] [NeZero N₂] :
    IsProbabilityMeasure (maxrightMeasure N₁ N₂ T) := by
  rw [maxrightMeasure_def]
  infer_instance

/-- Per-sample weighted DPO suboptimality gap
`f̄_{1, λ}(θ) = λ (f_DPO(θ; x, y_w, y_l) - f^*_DPO)`. -/
def maxrightDpoGap (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (f₁_star lam : ℝ) (s : X × Y × Y) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * (ℓ₁ s.1 s.2.1 s.2.2 θ - f₁_star)

/-- Per-sample weighted SFT suboptimality gap
`f̄_{2, λ}(θ) = (1 - λ) (f_SFT(θ; x, y) - f^*_SFT)`. -/
def maxrightSftGap (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (f₂_star lam : ℝ) (s : X × Y) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - lam) * (ℓ₂ s.1 s.2 θ - f₂_star)

/-- Single `MAXRIGHT` adaptive update step: updates along `g_DPO` when
`f̄_{1, λ}(θ_t) ≥ f̄_{2, λ}(θ_t)` and along `g_SFT` otherwise. -/
noncomputable def maxrightStep (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁_star f₂_star lam α : ℝ) (s₁ : X × Y × Y) (s₂ : X × Y)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if maxrightDpoGap ℓ₁ f₁_star lam s₁ θ ≥ maxrightSftGap ℓ₂ f₂_star lam s₂ θ then
    Optimization.projSubgradStep Θ α (g₁ s₁.1 s₁.2.1 s₁.2.2 θ) θ
  else
    Optimization.projSubgradStep Θ α (g₂ s₂.1 s₂.2 θ) θ

/-- 1-indexed iterate sequence `θ_t` (`1 ≤ t ≤ T`) generated by `MAXRIGHT`. -/
noncomputable def maxrightIterate (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (f₁_star f₂_star lam : ℝ) (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : Fin (T - 1) → Fin N₁ × Fin N₂) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ_init
  | 1 => θ_init
  | t + 2 =>
    let prev := maxrightIterate Θ ℓ₁ ℓ₂ g₁ g₂ D_DPO D_SFT f₁_star f₂_star lam α T θ_init ω (t + 1)
    if h : t < T - 1 then
      let idx := ω ⟨t, h⟩
      maxrightStep Θ ℓ₁ ℓ₂ g₁ g₂ f₁_star f₂_star lam (α (t + 1))
        (D_DPO idx.1) (D_SFT idx.2) prev
    else prev

/-- Every `MAXRIGHT` iterate lies in `Θ` when `θ_init ∈ Θ` and `Θ` is closed and convex. -/
theorem maxrightIterate_mem {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (f₁_star f₂_star lam : ℝ) (α : ℕ → ℝ) (T : ℕ) {θ_init : EuclideanSpace ℝ (Fin d)}
    (hinit : θ_init ∈ Θ) (ω : Fin (T - 1) → Fin N₁ × Fin N₂) (t : ℕ) :
    maxrightIterate Θ ℓ₁ ℓ₂ g₁ g₂ D_DPO D_SFT f₁_star f₂_star lam α T θ_init ω t ∈ Θ := by
  induction t with
  | zero => exact hinit
  | succ n ih =>
    cases n with
    | zero => exact hinit
    | succ m =>
      simp only [maxrightIterate]
      split_ifs with hm
      · simp only [maxrightStep]
        split_ifs <;> exact Optimization.projSubgradStep_mem ⟨θ_init, hinit⟩ hclosed hconv _ _ _
      · exact ih

/-- Final parameter `θ̂_MAX = θ_T` output by `MAXRIGHT`. -/
noncomputable def maxrightOutput (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (f₁_star f₂_star lam : ℝ) (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : Fin (T - 1) → Fin N₁ × Fin N₂) : EuclideanSpace ℝ (Fin d) :=
  maxrightIterate Θ ℓ₁ ℓ₂ g₁ g₂ D_DPO D_SFT f₁_star f₂_star lam α T θ_init ω T

/-- Single step of Memory-Efficient `MAXRIGHT` with evaluation period `k`, transforming the triple
`(θ_t, f̄^stale_1, f̄^stale_2)`. Simultaneous evaluation occurs when `t mod k = 0` or `t = 1`. -/
noncomputable def memEffMaxrightStep (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁_star f₂_star lam : ℝ) (k t : ℕ) (α : ℝ) (s₁ : X × Y × Y) (s₂ : X × Y)
    (cur : EuclideanSpace ℝ (Fin d) × ℝ × ℝ) : EuclideanSpace ℝ (Fin d) × ℝ × ℝ :=
  let stale : ℝ × ℝ :=
    if t % k = 0 ∨ t = 1 then
      (maxrightDpoGap ℓ₁ f₁_star lam s₁ cur.1, maxrightSftGap ℓ₂ f₂_star lam s₂ cur.1)
    else cur.2
  if stale.1 ≥ stale.2 then
    (Optimization.projSubgradStep Θ α (g₁ s₁.1 s₁.2.1 s₁.2.2 cur.1) cur.1,
      maxrightDpoGap ℓ₁ f₁_star lam s₁ cur.1, stale.2)
  else
    (Optimization.projSubgradStep Θ α (g₂ s₂.1 s₂.2 cur.1) cur.1,
      stale.1, maxrightSftGap ℓ₂ f₂_star lam s₂ cur.1)

/-- 1-indexed iterate sequence `(θ_t, f̄^stale_1, f̄^stale_2)` of Memory-Efficient `MAXRIGHT`. -/
noncomputable def memEffMaxrightIterate (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (f₁_star f₂_star lam : ℝ) (k : ℕ) (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : Fin (T - 1) → Fin N₁ × Fin N₂) : ℕ → EuclideanSpace ℝ (Fin d) × ℝ × ℝ
  | 0 => (θ_init, 0, 0)
  | 1 => (θ_init, 0, 0)
  | t + 2 =>
    let prev :=
      memEffMaxrightIterate Θ ℓ₁ ℓ₂ g₁ g₂ D_DPO D_SFT f₁_star f₂_star lam k α T θ_init ω (t + 1)
    if h : t < T - 1 then
      let idx := ω ⟨t, h⟩
      memEffMaxrightStep Θ ℓ₁ ℓ₂ g₁ g₂ f₁_star f₂_star lam k (t + 1) (α (t + 1))
        (D_DPO idx.1) (D_SFT idx.2) prev
    else prev

/-- Every Memory-Efficient `MAXRIGHT` parameter iterate lies in `Θ` when `θ_init ∈ Θ` and `Θ` is
closed and convex. -/
theorem memEffMaxrightIterate_fst_mem {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (f₁_star f₂_star lam : ℝ) (k : ℕ) (α : ℕ → ℝ) (T : ℕ) {θ_init : EuclideanSpace ℝ (Fin d)}
    (hinit : θ_init ∈ Θ) (ω : Fin (T - 1) → Fin N₁ × Fin N₂) (t : ℕ) :
    (memEffMaxrightIterate Θ ℓ₁ ℓ₂ g₁ g₂ D_DPO D_SFT f₁_star f₂_star lam k α T θ_init ω t).1 ∈
      Θ := by
  induction t with
  | zero => exact hinit
  | succ n ih =>
    cases n with
    | zero => exact hinit
    | succ m =>
      simp only [memEffMaxrightIterate]
      split_ifs with hm
      · simp only [memEffMaxrightStep]
        split_ifs <;> exact Optimization.projSubgradStep_mem ⟨θ_init, hinit⟩ hclosed hconv _ _ _
      · exact ih

/-- Final parameter output by Memory-Efficient `MAXRIGHT`. -/
noncomputable def memEffMaxrightOutput (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (f₁_star f₂_star lam : ℝ) (k : ℕ) (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : Fin (T - 1) → Fin N₁ × Fin N₂) : EuclideanSpace ℝ (Fin d) :=
  (memEffMaxrightIterate Θ ℓ₁ ℓ₂ g₁ g₂ D_DPO D_SFT f₁_star f₂_star lam k α T θ_init ω T).1

/-- With evaluation period `k = 1`, Memory-Efficient `MAXRIGHT` produces the exact same iterate
trajectory as full `MAXRIGHT` at every step `t`. -/
theorem memEffMaxrightIterate_one_fst_eq_maxrightIterate (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (f₁_star f₂_star lam : ℝ) (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : Fin (T - 1) → Fin N₁ × Fin N₂) (t : ℕ) :
    (memEffMaxrightIterate Θ ℓ₁ ℓ₂ g₁ g₂ D_DPO D_SFT f₁_star f₂_star lam 1 α T θ_init ω t).1 =
      maxrightIterate Θ ℓ₁ ℓ₂ g₁ g₂ D_DPO D_SFT f₁_star f₂_star lam α T θ_init ω t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [memEffMaxrightIterate, maxrightIterate]
      split_ifs with hm
      · simp only [memEffMaxrightStep, Nat.mod_one, true_or, ↓reduceIte, maxrightStep, ih]
        split_ifs <;> rfl
      · exact ih

/-- With evaluation period `k = 1`, Memory-Efficient `MAXRIGHT` outputs the exact same parameter as
`MAXRIGHT`. -/
theorem memEffMaxrightOutput_one_eq_maxrightOutput (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℓ₂ : X → Y → EuclideanSpace ℝ (Fin d) → ℝ)
    (g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    (f₁_star f₂_star lam : ℝ) (α : ℕ → ℝ) (T : ℕ) (θ_init : EuclideanSpace ℝ (Fin d))
    (ω : Fin (T - 1) → Fin N₁ × Fin N₂) :
    memEffMaxrightOutput Θ ℓ₁ ℓ₂ g₁ g₂ D_DPO D_SFT f₁_star f₂_star lam 1 α T θ_init ω =
      maxrightOutput Θ ℓ₁ ℓ₂ g₁ g₂ D_DPO D_SFT f₁_star f₂_star lam α T θ_init ω :=
  memEffMaxrightIterate_one_fst_eq_maxrightIterate _ _ _ _ _ _ _ _ _ _ _ _ _ _ T

end Maxright

end Papers.arxiv_2410_15483
