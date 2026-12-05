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

public import PaperLib.Optimization.FirstOrder.CompositeConditionalGradient
public import Papers.arxiv_2412_00585.Basic
public import Papers.arxiv_2412_00585.CuttingPlane
public import Papers.arxiv_2412_00585.ProxBundleSpp
public import Papers.arxiv_2412_00585.SaddlePointBasic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Jensen

/-!
# Optimal Complexity Bound for PB-SPP with Stronger Bundle Management

Formalizes the refined primal-dual cutting-plane (PDCP) analysis under the stronger generic bundle
management (GBM) condition `\Gamma_{j+1} \ge \max\{\bar\Gamma_j, \ell_f(\cdot; x_j)\}` with
`M`-Lipschitz bundle models, yielding the optimal `O((M D / \bar\varepsilon)^2)` iteration
complexity for PB-SPP.

## Main declarations

* `Papers.arxiv_2412_00585.IsStrongGbmStep`, `IsStrongGbmStep.isGbmStep`,
  `twoCut_satisfies_Gamma1_and_lip`, `multiCut_satisfies_Gamma1_and_lip`,
  `oneCut_not_satisfies_Gamma1`: stronger GBM condition, implication of
  standard GBM, verification for two-cuts and multi-cuts models,
  and strict failure of the one-cut scheme.
* `Papers.arxiv_2412_00585.strongConvex_minimizer_dist_le`,
  `strongConvex_minimizer_dist_le_lipschitzWith`, `proxComposite_minimizer_dist_le`: strongly
  convex and extended-real composite-proximal minimizer perturbation bounds.
* `Papers.arxiv_2412_00585.strongGbm_iterates_dist_le`: consecutive PDCP iterate distance bound
  `\|x_j - x_{j-1}\| \le 2 \lambda M`.
* `Papers.arxiv_2412_00585.improvedAuxIterate`, `improvedPdcpGap`, `improvedPdcpGap_two_le`,
  `improvedPdcpGap_le`: improved weighted iterate `\hat x_j`, gap `\hat t_j`, and refined
  `16 \lambda M^2 / (j + 1)` decay.
* `Papers.arxiv_2412_00585.pbSpp_improved_inner_gap_x_le`, `pbSpp_improved_inner_gap_y_le`,
  `pbSpp_improved_inner_sufficiency`: improved SPP inner cycle bounds.
* `Papers.arxiv_2412_00585.pbSpp_optimal_total_complexity`: optimal `O((M D / \bar\varepsilon)^2)`
  total iteration complexity of PB-SPP.

## Source correspondence

Read against `main.tex` (`arXiv:2412.00585`):
`\label{ineq:Gamma1}`, `\label{thm:pb-spp1}`.

## Formalization Notes

* In the proof of `\label{prop:tj-improved}`, the text writes `t_2` where `\hat t_2 =
  \phi^\lambda(x_2) - m_2` is actually needed for the exact identity `A_2 m_2 = -A_2 \hat t_2 +
  A_2 \phi^\lambda(x_2)` (since `t_2 = \phi^\lambda(\tilde x_2) - m_2` may strictly lie below
  `\hat t_2` when `\tilde x_2 \neq x_2`); `improvedPdcpGap_two_le` directly proves
  `\hat t_2 \le 4 \lambda M^2` using `f(x_2) - \Gamma_2(x_2) \le f(x_2) - \ell_f(x_2; x_1)`.
-/

public section

noncomputable section

open Set
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00585

private lemma coe_max_ereal (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) :=
  (EReal.coe_strictMono.monotone.map_max).symm

section StrongGbm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Stronger Generic Bundle Management step (`ineq:Gamma1`) requiring both the lower bound
`\Gamma_{j+1} \ge \max\{\bar\Gamma_j, \ell_f(\cdot; x_j)\}` and `M`-Lipschitz continuity of the
finite-valued updated bundle model `\Gamma_{j+1}` on `\mathrm{dom}\,h`. -/
def IsStrongGbmStep (f h : H → EReal) (f' : H → H) (M lam : ℝ) (x₀ x_j : H)
    (Γ_j Γ_next : H → EReal) : Prop :=
  0 < lam ∧ 0 < M ∧ IsClosedConvex Γ_j ∧ (∀ u, Γ_j u ≤ f u) ∧
    IsClosedConvex Γ_next ∧ (∀ u, Γ_next u ≤ f u) ∧
    (∀ u₁ u₂, h u₁ ≠ ⊤ → h u₂ ≠ ⊤ →
      |(Γ_next u₁).toReal - (Γ_next u₂).toReal| ≤ M * ‖u₁ - u₂‖) ∧
    (∀ u, Γ_next u ≠ ⊤) ∧
    ∃ Γbar : H → EReal, IsClosedConvex Γbar ∧ (∀ u, Γbar u ≤ f u) ∧
      Γbar x_j = Γ_j x_j ∧
      (∀ u, Γbar x_j + proxRegularizer h lam x₀ x_j ≤ Γbar u + proxRegularizer h lam x₀ u) ∧
      ∀ u, max (Γbar u) (erealLinearization f f' x_j u) ≤ Γ_next u

/-- Defining formula for `IsStrongGbmStep`. -/
theorem isStrongGbmStep_def (f h : H → EReal) (f' : H → H) (M lam : ℝ) (x₀ x_j : H)
    (Γ_j Γ_next : H → EReal) :
    IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next =
      (0 < lam ∧ 0 < M ∧ IsClosedConvex Γ_j ∧ (∀ u, Γ_j u ≤ f u) ∧
        IsClosedConvex Γ_next ∧ (∀ u, Γ_next u ≤ f u) ∧
        (∀ u₁ u₂, h u₁ ≠ ⊤ → h u₂ ≠ ⊤ →
          |(Γ_next u₁).toReal - (Γ_next u₂).toReal| ≤ M * ‖u₁ - u₂‖) ∧
        (∀ u, Γ_next u ≠ ⊤) ∧
        ∃ Γbar : H → EReal, IsClosedConvex Γbar ∧ (∀ u, Γbar u ≤ f u) ∧
          Γbar x_j = Γ_j x_j ∧
          (∀ u, Γbar x_j + proxRegularizer h lam x₀ x_j ≤ Γbar u + proxRegularizer h lam x₀ u) ∧
          ∀ u, max (Γbar u) (erealLinearization f f' x_j u) ≤ Γ_next u) := by
  rfl

section StrongGbmProjections

variable {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ x_j : H} {Γ_j Γ_next : H → EReal}

theorem IsStrongGbmStep.lam_pos (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next) :
    0 < lam := (isStrongGbmStep_def f h f' M lam x₀ x_j Γ_j Γ_next ▸ hg).1
theorem IsStrongGbmStep.M_pos (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next) :
    0 < M := (isStrongGbmStep_def f h f' M lam x₀ x_j Γ_j Γ_next ▸ hg).2.1
theorem IsStrongGbmStep.closedConvex_curr (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next) :
    IsClosedConvex Γ_j := (isStrongGbmStep_def f h f' M lam x₀ x_j Γ_j Γ_next ▸ hg).2.2.1
theorem IsStrongGbmStep.le_f_curr (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next) (u : H) :
    Γ_j u ≤ f u := (isStrongGbmStep_def f h f' M lam x₀ x_j Γ_j Γ_next ▸ hg).2.2.2.1 u
theorem IsStrongGbmStep.closedConvex_next (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next) :
    IsClosedConvex Γ_next := (isStrongGbmStep_def f h f' M lam x₀ x_j Γ_j Γ_next ▸ hg).2.2.2.2.1
theorem IsStrongGbmStep.le_f_next (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next) (u : H) :
    Γ_next u ≤ f u := (isStrongGbmStep_def f h f' M lam x₀ x_j Γ_j Γ_next ▸ hg).2.2.2.2.2.1 u
theorem IsStrongGbmStep.lipschitz_next (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next)
    {u₁ u₂ : H} (hu₁ : h u₁ ≠ ⊤) (hu₂ : h u₂ ≠ ⊤) :
    |(Γ_next u₁).toReal - (Γ_next u₂).toReal| ≤ M * ‖u₁ - u₂‖ :=
  (isStrongGbmStep_def f h f' M lam x₀ x_j Γ_j Γ_next ▸ hg).2.2.2.2.2.2.1 u₁ u₂ hu₁ hu₂
theorem IsStrongGbmStep.ne_top_next (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next) (u : H) :
    Γ_next u ≠ ⊤ := (isStrongGbmStep_def f h f' M lam x₀ x_j Γ_j Γ_next ▸ hg).2.2.2.2.2.2.2.1 u
theorem IsStrongGbmStep.exists_bar (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next) :
    ∃ Γbar : H → EReal, IsClosedConvex Γbar ∧ (∀ u, Γbar u ≤ f u) ∧
      Γbar x_j = Γ_j x_j ∧
      (∀ u, Γbar x_j + proxRegularizer h lam x₀ x_j ≤ Γbar u + proxRegularizer h lam x₀ u) ∧
      ∀ u, max (Γbar u) (erealLinearization f f' x_j u) ≤ Γ_next u :=
  (isStrongGbmStep_def f h f' M lam x₀ x_j Γ_j Γ_next ▸ hg).2.2.2.2.2.2.2.2

/-- Any strong GBM step satisfies `\ell_f(\cdot; x_j) \le \Gamma_{\mathrm{next}}`. -/
theorem IsStrongGbmStep.erealLinearization_le_next
    (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next) (u : H) :
    erealLinearization f f' x_j u ≤ Γ_next u := by
  obtain ⟨Γbar, _, _, _, _, hmax⟩ := hg.exists_bar
  exact (le_max_right (Γbar u) (erealLinearization f f' x_j u)).trans (hmax u)

/-- Any strong GBM step (`ineq:Gamma1`) satisfies standard GBM (`def:Gammaj`) for every
`\tau \in [0, 1]`. -/
theorem IsStrongGbmStep.isGbmStep (hg : IsStrongGbmStep f h f' M lam x₀ x_j Γ_j Γ_next)
    {tau : ℝ} (htau : tau ∈ Icc (0 : ℝ) 1) :
    IsGbmStep f h f' lam tau x₀ x_j Γ_j Γ_next := by
  obtain ⟨Γbar, hΓbar_cc, hΓbar_le, hΓbar_eq, hΓbar_min, hmax⟩ := hg.exists_bar
  rw [isGbmStep_def]
  refine ⟨hg.lam_pos, htau, hg.closedConvex_curr, hg.le_f_curr, hg.closedConvex_next, hg.le_f_next,
    Γbar, hΓbar_cc, hΓbar_le, hΓbar_eq, hΓbar_min, fun u ↦ ?_⟩
  have h1 : Γbar u ≤ Γ_next u := (le_max_left _ _).trans (hmax u)
  have h2 : erealLinearization f f' x_j u ≤ Γ_next u := (le_max_right _ _).trans (hmax u)
  have hΓbar_top : Γbar u ≠ ⊤ := ne_top_of_le_ne_top (hg.ne_top_next u) h1
  have h1r : (Γbar u).toReal ≤ (Γ_next u).toReal := by
    rwa [← EReal.coe_toReal hΓbar_top (hΓbar_cc.ne_bot u),
      ← EReal.coe_toReal (hg.ne_top_next u) (hg.closedConvex_next.ne_bot u),
      EReal.coe_le_coe_iff] at h1
  have h2r : linearization f f' x_j u ≤ (Γ_next u).toReal := by
    rwa [erealLinearization_def,
      ← EReal.coe_toReal (hg.ne_top_next u) (hg.closedConvex_next.ne_bot u),
      EReal.coe_le_coe_iff] at h2
  rw [← EReal.coe_toReal hΓbar_top (hΓbar_cc.ne_bot u), erealLinearization_def, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_toReal (hg.ne_top_next u) (hg.closedConvex_next.ne_bot u), EReal.coe_le_coe_iff]
  nlinarith [htau.1, htau.2]

end StrongGbmProjections

/-- The two-cuts bundle update `\Gamma_{\mathrm{next}}(u) = \max\{\bar\Gamma(u),
\ell_f(u; x_j)\}` (`eq:tc`) satisfies (`ineq:Gamma1`), is finite-valued, and is `M`-Lipschitz
whenever `\bar\Gamma` is finite-valued and `M`-Lipschitz and `\|f'(x_j)\| \le M`. -/
theorem twoCut_satisfies_Gamma1_and_lip {f : H → EReal} {f' : H → H} {M : ℝ} {x_j : H}
    {Γbar : H → EReal} (hΓbar_bot : ∀ u, Γbar u ≠ ⊥) (hΓbar_top : ∀ u, Γbar u ≠ ⊤)
    (hΓbar_lip : ∀ u₁ u₂, |(Γbar u₁).toReal - (Γbar u₂).toReal| ≤ M * ‖u₁ - u₂‖)
    (hf' : ‖f' x_j‖ ≤ M) :
    let Γ_next : H → EReal := fun u ↦ max (Γbar u) (erealLinearization f f' x_j u)
    (∀ u, max (Γbar u) (erealLinearization f f' x_j u) ≤ Γ_next u) ∧
      (∀ u, Γ_next u ≠ ⊤) ∧
      (∀ u₁ u₂, |(Γ_next u₁).toReal - (Γ_next u₂).toReal| ≤ M * ‖u₁ - u₂‖) := by
  intro Γ_next
  have hcoe : ∀ u, Γ_next u = ((max (Γbar u).toReal (linearization f f' x_j u) : ℝ) : EReal) := by
    intro u; change max (Γbar u) (erealLinearization f f' x_j u) = _
    conv_lhs => rw [← EReal.coe_toReal (hΓbar_top u) (hΓbar_bot u), erealLinearization_def]
    rw [← coe_max_ereal]
  refine ⟨fun _ ↦ le_rfl, fun u ↦ by rw [hcoe u]; exact EReal.coe_ne_top _, fun u₁ u₂ ↦ ?_⟩
  rw [hcoe u₁, hcoe u₂, EReal.toReal_coe, EReal.toReal_coe]
  have h1 := abs_le.mp (hΓbar_lip u₁ u₂)
  have h2 := abs_le.mp (abs_linearization_sub_le (f := f) hf' u₁ u₂)
  have hle_left : max (Γbar u₂).toReal (linearization f f' x_j u₂) -
      max (Γbar u₁).toReal (linearization f f' x_j u₁) ≤ M * ‖u₁ - u₂‖ :=
    sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left (Γbar u₁).toReal (linearization f f' x_j u₁)])
      (by linarith [le_max_right (Γbar u₁).toReal (linearization f f' x_j u₁)]))
  have hle_right : max (Γbar u₁).toReal (linearization f f' x_j u₁) -
      max (Γbar u₂).toReal (linearization f f' x_j u₂) ≤ M * ‖u₁ - u₂‖ :=
    sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left (Γbar u₂).toReal (linearization f f' x_j u₂)])
      (by linarith [le_max_right (Γbar u₂).toReal (linearization f f' x_j u₂)]))
  exact abs_le.mpr ⟨by linarith, hle_right⟩

/-- The multi-cuts bundle update `\Gamma_{\mathrm{next}}(u) = \max_{i \in I_{\mathrm{next}}}
\ell_f(u; x_i)` (`eq:mc`) with `I_{\mathrm{next}} = \bar I \cup \{j\}` satisfies (`ineq:Gamma1`),
is finite-valued, and is `M`-Lipschitz when `\|f'(x_i)\| \le M` for all `i \in I_{\mathrm{next}}`.
-/
theorem multiCut_satisfies_Gamma1_and_lip {f : H → EReal} {f' : H → H} {M : ℝ}
    {x : ℕ → H} {Ibar : Finset ℕ} (hIbar : Ibar.Nonempty) (j : ℕ)
    (hf' : ∀ i ∈ insert j Ibar, ‖f' (x i)‖ ≤ M) :
    let Inext : Finset ℕ := insert j Ibar
    let Γbar : H → EReal :=
      fun u ↦ ((Ibar.sup' hIbar (fun i ↦ linearization f f' (x i) u) : ℝ) : EReal)
    let Γ_next : H → EReal :=
      fun u ↦ ((Inext.sup' (Finset.insert_nonempty j Ibar)
        (fun i ↦ linearization f f' (x i) u) : ℝ) : EReal)
    (∀ u, max (Γbar u) (erealLinearization f f' (x j) u) ≤ Γ_next u) ∧
      (∀ u, Γ_next u ≠ ⊤) ∧
      (∀ u₁ u₂, |(Γ_next u₁).toReal - (Γ_next u₂).toReal| ≤ M * ‖u₁ - u₂‖) := by
  intro Inext Γbar Γ_next
  refine ⟨fun u ↦ ?_, fun _ ↦ EReal.coe_ne_top _, fun u₁ u₂ ↦ ?_⟩
  · change max ((Ibar.sup' hIbar (fun i ↦ linearization f f' (x i) u) : ℝ) : EReal)
        (erealLinearization f f' (x j) u) ≤ _
    rw [erealLinearization_def]
    exact max_le
      (EReal.coe_le_coe_iff.mpr (Finset.sup'_le hIbar _ fun i hi ↦
        Finset.le_sup' (f := fun k ↦ linearization f f' (x k) u) (Finset.mem_insert_of_mem hi)))
      (EReal.coe_le_coe_iff.mpr (Finset.le_sup' (f := fun k ↦ linearization f f' (x k) u)
        (Finset.mem_insert_self j Ibar)))
  · simp only [Γ_next, EReal.toReal_coe]
    have hsup_sub : ∀ a b : H,
        Inext.sup' (Finset.insert_nonempty j Ibar) (fun i ↦ linearization f f' (x i) a) -
          Inext.sup' (Finset.insert_nonempty j Ibar) (fun i ↦ linearization f f' (x i) b) ≤
          M * ‖a - b‖ := fun a b ↦ sub_le_iff_le_add.mpr <|
      Finset.sup'_le (Finset.insert_nonempty j Ibar) _ fun i hi ↦ by
        have hlip := (abs_le.mp (abs_linearization_sub_le (f := f) (hf' i hi) a b)).2
        linarith [Finset.le_sup' (f := fun k ↦ linearization f f' (x k) b) hi]
    have h2 := hsup_sub u₂ u₁; rw [norm_sub_rev u₂ u₁] at h2
    exact abs_le.mpr ⟨by linarith, hsup_sub u₁ u₂⟩

private lemma isClosedConvex_of_coe_convex_lipschitz {g : H → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hconv : ConvexOn ℝ Set.univ g) (hlip : ∀ u₁ u₂, |g u₁ - g u₂| ≤ M * ‖u₁ - u₂‖) :
    IsClosedConvex (fun u ↦ (g u : EReal)) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    have hle := hconv.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hle
    nlinarith
  · have hcont : Continuous g := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun u₁ u₂ ↦ ?_).continuous
      rw [Real.dist_eq, dist_eq_norm]
      exact hlip u₁ u₂
    exact (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous

/-- Full `IsStrongGbmStep` verification for the two-cuts bundle update (`eq:tc`, `ineq:Gamma1`). -/
theorem twoCut_isStrongGbmStep {f h Γ_j Γbar : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ x_j : H}
    (hlam : 0 < lam) (hM : 0 < M) (hΓ_cc : IsClosedConvex Γ_j) (hΓ_le : ∀ u, Γ_j u ≤ f u)
    (hΓbar_cc : IsClosedConvex Γbar) (hΓbar_le : ∀ u, Γbar u ≤ f u)
    (hΓbar_top : ∀ u, Γbar u ≠ ⊤)
    (hΓbar_lip : ∀ u₁ u₂, |(Γbar u₁).toReal - (Γbar u₂).toReal| ≤ M * ‖u₁ - u₂‖)
    (hΓbar_eq : Γbar x_j = Γ_j x_j)
    (hΓbar_min : ∀ u, Γbar x_j + proxRegularizer h lam x₀ x_j ≤ Γbar u + proxRegularizer h lam x₀ u)
    (hf_sub : f' x_j ∈ TauCeti.subdifferential (innerₗ H) f x_j) (hf' : ‖f' x_j‖ ≤ M) :
    IsStrongGbmStep f h f' M lam x₀ x_j Γ_j
      (fun u ↦ max (Γbar u) (erealLinearization f f' x_j u)) := by
  have hbasic := twoCut_satisfies_Gamma1_and_lip (f := f) hΓbar_cc.ne_bot hΓbar_top hΓbar_lip hf'
  let g : H → ℝ := fun u ↦ max (Γbar u).toReal (linearization f f' x_j u)
  have hcoe : ∀ u, max (Γbar u) (erealLinearization f f' x_j u) = (g u : EReal) := fun u ↦ by
    conv_lhs => rw [← EReal.coe_toReal (hΓbar_top u) (hΓbar_cc.ne_bot u), erealLinearization_def]
    rw [← coe_max_ereal]
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
    have h1 := hΓbar_cc.convexOn_toReal.2 (hΓbar_top u₁) (hΓbar_top u₂) ha hb hab
    have hlin_cc := isClosedConvex_erealLinearization f f' x_j
    have h2 := hlin_cc.convexOn_toReal.2 (erealLinearization_ne_top f f' x_j u₁)
      (erealLinearization_ne_top f f' x_j u₂) ha hb hab
    simp only [toReal_erealLinearization, smul_eq_mul] at h1 h2 ⊢
    refine max_le ?_ ?_
    · exact h1.trans (by
        nlinarith [le_max_left (Γbar u₁).toReal (linearization f f' x_j u₁),
          le_max_left (Γbar u₂).toReal (linearization f f' x_j u₂)])
    · exact h2.trans (by
        nlinarith [le_max_right (Γbar u₁).toReal (linearization f f' x_j u₁),
          le_max_right (Γbar u₂).toReal (linearization f f' x_j u₂)])
  have hnext_cc : IsClosedConvex (fun u ↦ max (Γbar u) (erealLinearization f f' x_j u)) := by
    rw [show (fun u ↦ max (Γbar u) (erealLinearization f f' x_j u)) = fun u ↦ (g u : EReal) from
      funext hcoe]
    exact isClosedConvex_of_coe_convex_lipschitz (le_of_lt hM) hg_conv fun u₁ u₂ ↦ by
      have hlip := hbasic.2.2 u₁ u₂
      dsimp only at hlip
      rwa [hcoe u₁, hcoe u₂, EReal.toReal_coe, EReal.toReal_coe] at hlip
  rw [isStrongGbmStep_def]
  exact ⟨hlam, hM, hΓ_cc, hΓ_le, hnext_cc,
    fun u ↦ max_le (hΓbar_le u) (erealLinearization_le hf_sub u),
    fun u₁ u₂ _ _ ↦ hbasic.2.2 u₁ u₂, hbasic.2.1,
    Γbar, hΓbar_cc, hΓbar_le, hΓbar_eq, hΓbar_min, hbasic.1⟩

/-- Full `IsStrongGbmStep` verification for the multi-cuts bundle update
(`eq:mc`, `ineq:Gamma1`). -/
theorem multiCut_isStrongGbmStep {f h Γ_j : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    {x : ℕ → H} {Ibar : Finset ℕ} (hIbar : Ibar.Nonempty) (j : ℕ)
    (hlam : 0 < lam) (hM : 0 < M) (hΓ_cc : IsClosedConvex Γ_j) (hΓ_le : ∀ u, Γ_j u ≤ f u)
    (hf_sub : ∀ i ∈ insert j Ibar, f' (x i) ∈ TauCeti.subdifferential (innerₗ H) f (x i))
    (hf' : ∀ i ∈ insert j Ibar, ‖f' (x i)‖ ≤ M)
    (hΓbar_eq : ((Ibar.sup' hIbar (fun i ↦ linearization f f' (x i) (x j)) : ℝ) : EReal) =
      Γ_j (x j))
    (hΓbar_min : ∀ u,
      ((Ibar.sup' hIbar (fun i ↦ linearization f f' (x i) (x j)) : ℝ) : EReal) +
          proxRegularizer h lam x₀ (x j) ≤
        ((Ibar.sup' hIbar (fun i ↦ linearization f f' (x i) u) : ℝ) : EReal) +
          proxRegularizer h lam x₀ u) :
    IsStrongGbmStep f h f' M lam x₀ (x j) Γ_j
      (fun u ↦ (((insert j Ibar).sup' (Finset.insert_nonempty j Ibar)
        (fun i ↦ linearization f f' (x i) u) : ℝ) : EReal)) := by
  have hbasic := multiCut_satisfies_Gamma1_and_lip (f := f) hIbar j hf'
  have hsup_cc : ∀ (S : Finset ℕ) (hS : S.Nonempty), (∀ i ∈ S, ‖f' (x i)‖ ≤ M) →
      IsClosedConvex (fun u ↦ ((S.sup' hS (fun i ↦ linearization f f' (x i) u) : ℝ) : EReal)) := by
    intro S hS hSM
    refine isClosedConvex_of_coe_convex_lipschitz (le_of_lt hM) ?_ ?_
    · refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      refine Finset.sup'_le hS _ fun i hi ↦ ?_
      have hlin_cc := isClosedConvex_erealLinearization f f' (x i)
      have h2 := hlin_cc.convexOn_toReal.2 (erealLinearization_ne_top f f' (x i) u₁)
        (erealLinearization_ne_top f f' (x i) u₂) ha hb hab
      simp only [toReal_erealLinearization, smul_eq_mul] at h2
      have hle1 := Finset.le_sup' (f := fun k ↦ linearization f f' (x k) u₁) hi
      have hle2 := Finset.le_sup' (f := fun k ↦ linearization f f' (x k) u₂) hi
      nlinarith
    · intro u₁ u₂
      have hsub : ∀ a b : H, S.sup' hS (fun i ↦ linearization f f' (x i) a) -
          S.sup' hS (fun i ↦ linearization f f' (x i) b) ≤ M * ‖a - b‖ := fun a b ↦
        sub_le_iff_le_add.mpr <| Finset.sup'_le hS _ fun i hi ↦ by
          have hlip := (abs_le.mp (abs_linearization_sub_le (f := f) (hSM i hi) a b)).2
          linarith [Finset.le_sup' (f := fun k ↦ linearization f f' (x k) b) hi]
      have h2 := hsub u₂ u₁; rw [norm_sub_rev u₂ u₁] at h2
      exact abs_le.mpr ⟨by linarith, hsub u₁ u₂⟩
  have hsup_le_f : ∀ (S : Finset ℕ) (hS : S.Nonempty),
      (∀ i ∈ S, f' (x i) ∈ TauCeti.subdifferential (innerₗ H) f (x i)) →
      ∀ u, ((S.sup' hS (fun i ↦ linearization f f' (x i) u) : ℝ) : EReal) ≤ f u := by
    intro S hS hSsub u
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hS (fun i ↦ linearization f f' (x i) u)
    rw [heq, ← erealLinearization_def]
    exact erealLinearization_le (hSsub i₀ hi₀) u
  rw [isStrongGbmStep_def]
  exact ⟨hlam, hM, hΓ_cc, hΓ_le,
    hsup_cc (insert j Ibar) (Finset.insert_nonempty j Ibar) hf',
    hsup_le_f (insert j Ibar) (Finset.insert_nonempty j Ibar) hf_sub,
    fun u₁ u₂ _ _ ↦ hbasic.2.2 u₁ u₂, hbasic.2.1,
    fun u ↦ ((Ibar.sup' hIbar (fun i ↦ linearization f f' (x i) u) : ℝ) : EReal),
    hsup_cc Ibar hIbar (fun i hi ↦ hf' i (Finset.mem_insert_of_mem hi)),
    hsup_le_f Ibar hIbar (fun i hi ↦ hf_sub i (Finset.mem_insert_of_mem hi)),
    hΓbar_eq, hΓbar_min, hbasic.1⟩

/-- The one-cut update (`eq:one-cut`) fails (`ineq:Gamma1`) whenever `\tau \in (0, 1)` and
`\bar\Gamma(u) \neq \ell_f(u; x_j)`. -/
theorem oneCut_not_satisfies_Gamma1 {f Γbar : H → EReal} {f' : H → H} {tau : ℝ} {x_j u : H}
    (htau : tau ∈ Ioo (0 : ℝ) 1) (hΓbar_bot : Γbar u ≠ ⊥) (hΓbar_top : Γbar u ≠ ⊤)
    (hne : Γbar u ≠ erealLinearization f f' x_j u) :
    ¬ (max (Γbar u) (erealLinearization f f' x_j u) ≤
      (tau : EReal) * Γbar u + ((1 - tau : ℝ) : EReal) * erealLinearization f f' x_j u) := by
  rw [← EReal.coe_toReal hΓbar_top hΓbar_bot, erealLinearization_def] at hne ⊢
  rw [← coe_max_ereal, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hne' : (Γbar u).toReal ≠ linearization f f' x_j u := fun h ↦ hne (congrArg _ h)
  intro hle
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have := le_max_right (Γbar u).toReal (linearization f f' x_j u); nlinarith [htau.1, htau.2]
  · have := le_max_left (Γbar u).toReal (linearization f f' x_j u); nlinarith [htau.1, htau.2]

end StrongGbm

/-! ### Strongly convex minimizer perturbation stability (`lem:dist`) -/

section MinimizerStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lemma `lem:dist`: if `F_1, F_2 : H → ℝ` are `\mu`-strongly convex on `H` (`\mu > 0`) with
global minimizers `x_1, x_2` and `F_1 - F_2` is `L`-Lipschitz (`L \ge 0`), then
`\|x_1 - x_2\| \le L / \mu`. -/
theorem strongConvex_minimizer_dist_le {F₁ F₂ : H → ℝ} {x₁ x₂ : H} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hF₁ : StrongConvexOn univ μ F₁) (hF₂ : StrongConvexOn univ μ F₂)
    (hmin₁ : IsMinOn F₁ univ x₁) (hmin₂ : IsMinOn F₂ univ x₂)
    (hlip : ∀ x y : H, |(F₁ x - F₂ x) - (F₁ y - F₂ y)| ≤ L * ‖x - y‖) :
    ‖x₁ - x₂‖ ≤ L / μ :=
  Optimization.norm_sub_le_div_of_strongConvexOn_univ hμ hL hF₁ hF₂ hmin₁ hmin₂ hlip

/-- `LipschitzWith` specialization of `lem:dist`. -/
theorem strongConvex_minimizer_dist_le_lipschitzWith {F₁ F₂ : H → ℝ} {x₁ x₂ : H} {μ : ℝ}
    {K : ℝ≥0} (hμ : 0 < μ) (hF₁ : StrongConvexOn univ μ F₁) (hF₂ : StrongConvexOn univ μ F₂)
    (hmin₁ : IsMinOn F₁ univ x₁) (hmin₂ : IsMinOn F₂ univ x₂)
    (hlip : LipschitzWith K (F₁ - F₂)) :
    ‖x₁ - x₂‖ ≤ (K : ℝ) / μ :=
  Optimization.norm_sub_le_div_of_strongConvexOn_lipschitzWith hμ hF₁ hF₂ hmin₁ hmin₂ hlip

/-- Extended-real composite-proximal variant of `lem:dist` on `\mathrm{dom}\,h`: if `\Gamma_1,
\Gamma_2 \in \overline{\mathrm{Conv}}(H)` are finite-valued and `M`-Lipschitz on `\mathrm{dom}\,h`
and `x_1, x_2 \in \mathrm{dom}\,h` minimize `\Gamma_i + h^\lambda`, then
`\|x_1 - x_2\| \le 2 \lambda M`. -/
theorem proxComposite_minimizer_dist_le {Γ₁ Γ₂ h : H → EReal} {x₀ x₁ x₂ : H} {lam M : ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M) (hh : IsClosedConvex h)
    (hΓ₁ : IsClosedConvex Γ₁) (hΓ₂ : IsClosedConvex Γ₂)
    (hΓ₁_top : ∀ u, h u ≠ ⊤ → Γ₁ u ≠ ⊤) (hΓ₂_top : ∀ u, h u ≠ ⊤ → Γ₂ u ≠ ⊤)
    (hx₁ : h x₁ ≠ ⊤) (hx₂ : h x₂ ≠ ⊤)
    (hmin₁ : ∀ u, pdcpModelVal Γ₁ h lam x₀ x₁ ≤ pdcpModelVal Γ₁ h lam x₀ u)
    (hmin₂ : ∀ u, pdcpModelVal Γ₂ h lam x₀ x₂ ≤ pdcpModelVal Γ₂ h lam x₀ u)
    (hlip₁ : ∀ u v, h u ≠ ⊤ → h v ≠ ⊤ → |(Γ₁ u).toReal - (Γ₁ v).toReal| ≤ M * ‖u - v‖)
    (hlip₂ : ∀ u v, h u ≠ ⊤ → h v ≠ ⊤ → |(Γ₂ u).toReal - (Γ₂ v).toReal| ≤ M * ‖u - v‖) :
    ‖x₁ - x₂‖ ≤ 2 * lam * M := by
  have hmin_rew : ∀ {Γ : H → EReal} {xStar : H}, IsClosedConvex Γ →
      (∀ u, h u ≠ ⊤ → Γ u ≠ ⊤) → h xStar ≠ ⊤ →
      (∀ u, pdcpModelVal Γ h lam x₀ xStar ≤ pdcpModelVal Γ h lam x₀ u) →
      ∀ u : H, (((Γ xStar).toReal + ‖xStar - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h xStar ≤
        (((Γ u).toReal + ‖u - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h u := by
    intro Γ xStar hΓ hΓ_top hxStar hmin u
    rcases eq_or_ne (h u) ⊤ with hu | hu
    · rw [hu, EReal.coe_add_top]; exact le_top
    · have hle := hmin u
      rw [pdcpModelVal_def, pdcpModelVal_def, proxRegularizer_def, proxRegularizer_def,
        ← EReal.coe_toReal (hΓ_top xStar hxStar) (hΓ.ne_bot xStar),
        ← EReal.coe_toReal (hΓ_top u hu) (hΓ.ne_bot u),
        ← EReal.coe_toReal hxStar (hh.ne_bot xStar), ← EReal.coe_toReal hu (hh.ne_bot u)] at hle
      rw [← EReal.coe_toReal hxStar (hh.ne_bot xStar), ← EReal.coe_toReal hu (hh.ne_bot u)]
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hle ⊢; linarith
  exact Optimization.norm_sub_le_two_mul_of_prox_ereal_lipschitz hlam hM hh.ne_bot
    hh.convex_epigraph (hΓ₁.convexOn_toReal.subset (fun _ hu ↦ hΓ₁_top _ hu) hh.convex_dom)
    (hΓ₂.convexOn_toReal.subset (fun _ hu ↦ hΓ₂_top _ hu) hh.convex_dom) hx₁ hx₂
    (hmin_rew hΓ₁ hΓ₁_top hx₁ hmin₁) (hmin_rew hΓ₂ hΓ₂_top hx₂ hmin₂) hlip₁ hlip₂

end MinimizerStability

/-! ### Consecutive iterate distance bound (`lem:xj`) -/

section IterateDistance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lemma `lem:xj`: along a PDCP run whose bundle updates satisfy the stronger `M`-Lipschitz GBM
condition (`ineq:Gamma1`) and with `\|f'(x_0)\| \le M`, consecutive iterates satisfy
`\|x_j - x_{j-1}\| \le 2 \lambda M` for every `j \ge 2`. -/
theorem strongGbm_iterates_dist_le {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    {tau : ℕ → ℝ} {Γ : ℕ → H → EReal} {x tx s : ℕ → H}
    (hh : IsClosedConvex h) (hM : 0 < M) (hf'₀ : ‖f' x₀‖ ≤ M)
    (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s)
    (hstrong : ∀ j ≥ 1, IsStrongGbmStep f h f' M lam x₀ (x j) (Γ j) (Γ (j + 1)))
    {j : ℕ} (hj : 2 ≤ j) :
    ‖x j - x (j - 1)‖ ≤ 2 * lam * M := by
  have hj1 : 1 ≤ j - 1 := by omega
  have hj_pos : 1 ≤ j := by omega
  have hstep_j : IsStrongGbmStep f h f' M lam x₀ (x (j - 1)) (Γ (j - 1)) (Γ j) := by
    simpa [show j - 1 + 1 = j by omega] using hstrong (j - 1) hj1
  have hprev_props : (∀ u, h u ≠ ⊤ → Γ (j - 1) u ≠ ⊤) ∧
      (∀ u v, h u ≠ ⊤ → h v ≠ ⊤ →
        |(Γ (j - 1) u).toReal - (Γ (j - 1) v).toReal| ≤ M * ‖u - v‖) := by
    by_cases hprev : j - 1 = 1
    · refine ⟨fun u _ ↦ by rw [hprev, hr.Γ_one]; exact erealLinearization_ne_top f f' x₀ u,
        fun u v _ _ ↦ by
          rw [hprev, hr.Γ_one, toReal_erealLinearization, toReal_erealLinearization]
          exact abs_linearization_sub_le (f := f) hf'₀ u v⟩
    · have hstep_prev : IsStrongGbmStep f h f' M lam x₀ (x (j - 2)) (Γ (j - 2)) (Γ (j - 1)) := by
        simpa [show j - 2 + 1 = j - 1 by omega] using hstrong (j - 2) (by omega)
      exact ⟨fun u _ ↦ hstep_prev.ne_top_next u, fun _ _ hu hv ↦ hstep_prev.lipschitz_next hu hv⟩
  exact proxComposite_minimizer_dist_le hr.lam_pos (le_of_lt hM) hh
    (hr.closedConvex_Γ hj_pos) (hr.closedConvex_Γ hj1) (fun u _ ↦ hstep_j.ne_top_next u)
    hprev_props.1 (hr.h_x_ne_top hj_pos) (hr.h_x_ne_top hj1) (hr.isMin_x hj_pos) (hr.isMin_x hj1)
    (fun _ _ hu hv ↦ hstep_j.lipschitz_next hu hv) hprev_props.2

end IterateDistance

/-! ### Improved auxiliary iterate and gap rate (`prop:tj-improved`) -/

section ImprovedPdcpGap

variable {H : Type*} [NormedAddCommGroup H]

/-- Improved primal-dual cutting-plane gap `\hat t_j = \phi^\lambda(\hat x_j) - m_j`
(`def:ht`). -/
def improvedPdcpGap (f h : H → EReal) (lam : ℝ) (x₀ : H) (Γ : H → EReal) (x xhat : H) : ℝ :=
  pdcpGap f h lam x₀ Γ x xhat

/-- Defining formula for `improvedPdcpGap`. -/
theorem improvedPdcpGap_def (f h : H → EReal) (lam : ℝ) (x₀ : H) (Γ : H → EReal) (x xhat : H) :
    improvedPdcpGap f h lam x₀ Γ x xhat = pdcpGap f h lam x₀ Γ x xhat := by rfl

variable [InnerProductSpace ℝ H]

/-- Improved weighted auxiliary iterate `\hat x_j` (`def:hx`):
`\hat x_2 = x_2` and `\hat x_j = A_j^{-1} (3 x_2 + \sum_{i=3}^j i x_i)` for `j \ge 3`. -/
def improvedAuxIterate (x : ℕ → H) (j : ℕ) : H :=
  if j ≤ 2 then x j
  else (triWeight j)⁻¹ • ((3 : ℝ) • x 2 + ∑ i ∈ Finset.Icc 3 j, (i : ℝ) • x i)

/-- Defining formula for `improvedAuxIterate`. -/
theorem improvedAuxIterate_def (x : ℕ → H) (j : ℕ) :
    improvedAuxIterate x j =
      if j ≤ 2 then x j
      else (triWeight j)⁻¹ • ((3 : ℝ) • x 2 + ∑ i ∈ Finset.Icc 3 j, (i : ℝ) • x i) := by rfl

@[simp] theorem improvedAuxIterate_two (x : ℕ → H) : improvedAuxIterate x 2 = x 2 := by
  simp [improvedAuxIterate_def]

/-- One-step convex combination identity for `\hat x_j`: for every `j \ge 2`,
`\hat x_{j+1} = (A_j / A_{j+1}) \hat x_j + ((j + 1) / A_{j+1}) x_{j+1}`. -/
theorem improvedAuxIterate_succ (x : ℕ → H) {j : ℕ} (hj : 2 ≤ j) :
    improvedAuxIterate x (j + 1) =
      pdcpWeight j • improvedAuxIterate x j + (1 - pdcpWeight j) • x (j + 1) := by
  have hj1_not : ¬ (j + 1 ≤ 2) := by omega
  have hAj1_ne : triWeight (j + 1) ≠ 0 := ne_of_gt (triWeight_pos (by omega))
  have hIcc : Finset.Icc 3 (j + 1) = insert (j + 1) (Finset.Icc 3 j) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hw2 : 1 - pdcpWeight j = ((j : ℝ) + 1) * (triWeight (j + 1))⁻¹ := by
    have h := triWeight_succ_mul_one_sub_pdcpWeight j; field_simp [hAj1_ne]; linarith
  have hw1 : pdcpWeight j = (triWeight j) * (triWeight (j + 1))⁻¹ := by
    rw [pdcpWeight_eq_triWeight_div, div_eq_mul_inv]
  rw [improvedAuxIterate_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hj1_not),
    hIcc, Finset.sum_insert (by simp : j + 1 ∉ Finset.Icc 3 j), hw2, hw1]
  by_cases hj2 : j = 2
  · subst hj2
    rw [show Finset.Icc 3 2 = ∅ by decide, Finset.sum_empty, add_zero, improvedAuxIterate_two,
      triWeight_two]
    push_cast; rw [smul_add, mul_comm (3 : ℝ), mul_smul, mul_comm ((2 : ℝ) + 1), mul_smul]; norm_num
  · have hAj_ne : triWeight j ≠ 0 := ne_of_gt (triWeight_pos (by omega))
    rw [improvedAuxIterate_def, ite_eq_right_iff.mpr (fun h ↦ by omega), smul_smul,
      show triWeight j * (triWeight (j + 1))⁻¹ * (triWeight j)⁻¹ = (triWeight (j + 1))⁻¹ by
        field_simp [hAj_ne, hAj1_ne]]
    push_cast; rw [smul_add, smul_add, smul_add, mul_comm ((j : ℝ) + 1), mul_smul]; abel

/-- Domain membership `\hat x_j \in \mathrm{dom}\,h` for every `j \ge 2`. -/
theorem improvedAuxIterate_mem_dom {h : H → EReal} (hh : IsClosedConvex h) {x : ℕ → H}
    {j : ℕ} (hj : 2 ≤ j) (hx : ∀ i ∈ Finset.Icc 2 j, h (x i) ≠ ⊤) :
    h (improvedAuxIterate x j) ≠ ⊤ := by
  induction j, hj using Nat.le_induction with
  | base => rw [improvedAuxIterate_two]; exact hx 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  | succ k hk ih =>
    have htau := pdcpWeight_mem_Icc k
    rw [improvedAuxIterate_succ x hk]
    exact hh.convex_dom (ih fun i hi ↦ hx i (Finset.Icc_subset_Icc_right (Nat.le_succ k) hi))
      (hx (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) htau.1 (by linarith [htau.2]) (by ring)

private lemma improvedPdcpGap_two_le_aux {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    {tau : ℕ → ℝ} {Γ : ℕ → H → EReal} {x tx s : ℕ → H}
    (hf_bot : ∀ u, f u ≠ ⊥) (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hh : IsClosedConvex h)
    (hM : 0 < M) (hf'₀ : ‖f' x₀‖ ≤ M)
    (hlin : ∀ u v, h u ≠ ⊤ → h v ≠ ⊤ → (f u).toReal - linearization f f' v u ≤ 2 * M * ‖u - v‖)
    (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s)
    (hstrong : ∀ j ≥ 1, IsStrongGbmStep f h f' M lam x₀ (x j) (Γ j) (Γ (j + 1))) :
    pdcpGap f h lam x₀ (Γ 2) (x 2) (x 2) ≤ 4 * lam * M ^ 2 := by
  have hx1 := hr.h_x_ne_top le_rfl; have hx2 := hr.h_x_ne_top (by omega : 1 ≤ 2)
  have hstep1 := hstrong 1 le_rfl
  have hlin_le : linearization f f' (x 1) (x 2) ≤ (Γ 2 (x 2)).toReal := by
    have h1 := hstep1.erealLinearization_le_next (x 2)
    rwa [erealLinearization_def,
      ← EReal.coe_toReal (hstep1.ne_top_next _) (hstep1.closedConvex_next.ne_bot _),
      EReal.coe_le_coe_iff] at h1
  have hobj : (proxObjective f h lam x₀ (x 2)).toReal =
      (f (x 2)).toReal + (proxRegularizer h lam x₀ (x 2)).toReal := by
    rw [proxObjective_def, EReal.toReal_add (hdom _ hx2) (hf_bot _)
      ((proxRegularizer_ne_top_iff (hh.ne_bot _) lam x₀).mpr hx2)
      (proxRegularizer_ne_bot (hh.ne_bot _) lam x₀)]
  have hmod := toReal_pdcpModelVal (hstep1.closedConvex_next.ne_bot _) (hstep1.ne_top_next _)
    (hh.ne_bot _) hx2 (lam := lam) (x₀ := x₀)
  rw [pdcpGap_def, hobj, hmod]
  nlinarith [strongGbm_iterates_dist_le hh hM hf'₀ hr hstrong le_rfl, hlin (x 2) (x 1) hx2 hx1]

private lemma improvedPdcpGap_le_aux {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    {Γ : ℕ → H → EReal} {x tx s : ℕ → H}
    (hf_bot : ∀ u, f u ≠ ⊥) (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hh : IsClosedConvex h)
    (hf_conv : ConvexOn ℝ {u : H | h u ≠ ⊤} (fun u ↦ (f u).toReal))
    (hM : 0 < M) (hf'₀ : ‖f' x₀‖ ≤ M)
    (hlin : ∀ u v, h u ≠ ⊤ → h v ≠ ⊤ → (f u).toReal - linearization f f' v u ≤ 2 * M * ‖u - v‖)
    (hr : IsPdcpRun f h f' lam x₀ pdcpWeight Γ x tx s)
    (hstrong : ∀ j ≥ 1, IsStrongGbmStep f h f' M lam x₀ (x j) (Γ j) (Γ (j + 1)))
    {j : ℕ} (hj : 2 ≤ j) :
    pdcpGap f h lam x₀ (Γ j) (x j) (improvedAuxIterate x j) ≤ 16 * lam * M ^ 2 / ((j : ℝ) + 1) := by
  have hlam : 0 < lam := hr.lam_pos
  have hobj_conv : ConvexOn ℝ {u : H | h u ≠ ⊤} (fun u ↦ (proxObjective f h lam x₀ u).toReal) := by
    have hsum := hf_conv.add
      ((strongConvexOn_toReal_proxRegularizer hh hlam x₀).convexOn fun _ ↦ by positivity)
    refine ⟨hh.convex_dom, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hmem := hh.convex_dom hu hv ha hb hab
    have hstep := hsum.2 hu hv ha hb hab
    simp only [Pi.add_apply, smul_eq_mul] at hstep ⊢
    rw [toReal_proxObjective (hf_bot _) (hdom _ hmem) (hh.ne_bot _) hmem,
      toReal_proxObjective (hf_bot _) (hdom _ hu) (hh.ne_bot _) hu,
      toReal_proxObjective (hf_bot _) (hdom _ hv) (hh.ne_bot _) hv]
    rw [toReal_proxRegularizer (hh.ne_bot _) hmem, toReal_proxRegularizer (hh.ne_bot _) hu,
      toReal_proxRegularizer (hh.ne_bot _) hv] at hstep; linarith
  have hstep : ∀ {k : ℕ}, 1 ≤ k →
      triWeight k * (pdcpModelVal (Γ k) h lam x₀ (x k)).toReal +
        ((k : ℝ) + 1) * (proxObjective f h lam x₀ (x (k + 1))).toReal - 8 * lam * M ^ 2 ≤
      triWeight (k + 1) * (pdcpModelVal (Γ (k + 1)) h lam x₀ (x (k + 1))).toReal := by
    intro k hk
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hx_k := hr.h_x_ne_top hk; have hx_next := hr.h_x_ne_top hk1
    have hf_next := hdom (x (k + 1)) hx_next
    obtain ⟨Γbar, hΓbar_cc, hΓbar_le, hcomb, _, hquad⟩ :=
      gbm_quad_growth hh hdom hx_k (hr.gbmStep hk)
    have hΓbar_top : Γbar (x (k + 1)) ≠ ⊤ := ne_top_of_le_ne_top hf_next (hΓbar_le _)
    have hΓ1_top : Γ (k + 1) (x (k + 1)) ≠ ⊤ := ne_top_of_le_ne_top hf_next (hr.Γ_le_f hk1 _)
    set pr := (proxRegularizer h lam x₀ (x (k + 1))).toReal
    set gb := (Γbar (x (k + 1))).toReal
    set ell := linearization f f' (x k) (x (k + 1))
    have hcomb_real : pdcpWeight k * gb + (1 - pdcpWeight k) * ell ≤
        (Γ (k + 1) (x (k + 1))).toReal := by
      have hc := hcomb (x (k + 1))
      rwa [← EReal.coe_toReal hΓbar_top (hΓbar_cc.ne_bot _), erealLinearization_def,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        ← EReal.coe_toReal hΓ1_top ((hr.closedConvex_Γ hk1).ne_bot _), EReal.coe_le_coe_iff] at hc
    have hm_next := toReal_pdcpModelVal ((hr.closedConvex_Γ hk1).ne_bot _) hΓ1_top
      (hh.ne_bot _) hx_next (lam := lam) (x₀ := x₀)
    have hbar_next : (Γbar (x (k + 1)) + proxRegularizer h lam x₀ (x (k + 1))).toReal = gb + pr :=
      EReal.toReal_add hΓbar_top (hΓbar_cc.ne_bot _)
        ((proxRegularizer_ne_top_iff (hh.ne_bot _) lam x₀).mpr hx_next)
        (proxRegularizer_ne_bot (hh.ne_bot _) lam x₀)
    have hlhs : triWeight (k + 1) * (pdcpWeight k * (gb + pr) + (1 - pdcpWeight k) * (ell + pr)) =
        triWeight k * (gb + pr) + ((k : ℝ) + 1) * (ell + pr) := by
      rw [mul_add, ← mul_assoc, triWeight_succ_mul_pdcpWeight, ← mul_assoc,
        triWeight_succ_mul_one_sub_pdcpWeight]
    have hscaled : triWeight k * (gb + pr) + ((k : ℝ) + 1) * (ell + pr) ≤
        triWeight (k + 1) * (pdcpModelVal (Γ (k + 1)) h lam x₀ (x (k + 1))).toReal := by
      linarith [mul_le_mul_of_nonneg_left
        (by linarith : pdcpWeight k * (gb + pr) + (1 - pdcpWeight k) * (ell + pr) ≤
          (pdcpModelVal (Γ (k + 1)) h lam x₀ (x (k + 1))).toReal) (le_of_lt (triWeight_pos hk1))]
    have hq := hquad (x (k + 1)) hx_next; rw [hbar_next] at hq
    have hq_mul : triWeight k * (pdcpModelVal (Γ k) h lam x₀ (x k)).toReal +
        triWeight k / (2 * lam) * ‖x (k + 1) - x k‖ ^ 2 ≤ triWeight k * (gb + pr) := by
      have : triWeight k * (‖x (k + 1) - x k‖ ^ 2 / (2 * lam)) =
          triWeight k / (2 * lam) * ‖x (k + 1) - x k‖ ^ 2 := by ring
      linarith [mul_le_mul_of_nonneg_left hq (le_of_lt (triWeight_pos hk))]
    have hlin_mul : ((k : ℝ) + 1) * (proxObjective f h lam x₀ (x (k + 1))).toReal -
        2 * ((k : ℝ) + 1) * M * ‖x (k + 1) - x k‖ ≤ ((k : ℝ) + 1) * (ell + pr) := by
      have hobj_eq : (proxObjective f h lam x₀ (x (k + 1))).toReal =
          (f (x (k + 1))).toReal + pr := by
        rw [proxObjective_def, EReal.toReal_add hf_next (hf_bot _)
          ((proxRegularizer_ne_top_iff (hh.ne_bot _) lam x₀).mpr hx_next)
          (proxRegularizer_ne_bot (hh.ne_bot _) lam x₀)]
      linarith [mul_le_mul_of_nonneg_left
        (by linarith [hlin (x (k + 1)) (x k) hx_next hx_k] :
          (proxObjective f h lam x₀ (x (k + 1))).toReal - 2 * M * ‖x (k + 1) - x k‖ ≤ ell + pr)
        (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have hAk_pos : 0 < triWeight k := triWeight_pos hk
    have hyoung := mul_sub_mul_sq_le (b := triWeight k / (2 * lam)) (by positivity)
      (2 * ((k : ℝ) + 1) * M) ‖x (k + 1) - x k‖
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hsimp : (2 * ((k : ℝ) + 1) * M) ^ 2 / (4 * (triWeight k / (2 * lam))) =
        4 * lam * M ^ 2 * (((k : ℝ) + 1) / (k : ℝ)) := by
      rw [triWeight_def]
      field_simp [ne_of_gt hk_pos, ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ) + 1), ne_of_gt hlam]
      ring
    have hratio : ((k : ℝ) + 1) / (k : ℝ) ≤ 2 :=
      (div_le_iff₀ hk_pos).mpr (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ (k : ℝ))])
    have hconst : (2 * ((k : ℝ) + 1) * M) ^ 2 / (4 * (triWeight k / (2 * lam))) ≤
        8 * lam * M ^ 2 := by rw [hsimp]; nlinarith [show 0 ≤ 4 * lam * M ^ 2 by positivity]
    linarith
  have htri : triWeight j * pdcpGap f h lam x₀ (Γ j) (x j) (improvedAuxIterate x j) ≤
      triWeight 2 * pdcpGap f h lam x₀ (Γ 2) (x 2) (x 2) + 8 * lam * M ^ 2 * ((j : ℝ) - 2) := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hxhat_dom : h (improvedAuxIterate x k) ≠ ⊤ :=
        improvedAuxIterate_mem_dom hh hk fun i hi ↦
          hr.h_x_ne_top (by have := (Finset.mem_Icc.mp hi).1; omega)
      have hx_next_dom : h (x (k + 1)) ≠ ⊤ := hr.h_x_ne_top (by omega)
      have htau := pdcpWeight_mem_Icc k
      have hconv_step : (proxObjective f h lam x₀ (improvedAuxIterate x (k + 1))).toReal ≤
          pdcpWeight k * (proxObjective f h lam x₀ (improvedAuxIterate x k)).toReal +
            (1 - pdcpWeight k) * (proxObjective f h lam x₀ (x (k + 1))).toReal := by
        rw [improvedAuxIterate_succ x hk]
        simpa [smul_eq_mul] using
          hobj_conv.2 hxhat_dom hx_next_dom htau.1 (by linarith [htau.2]) (by ring)
      have htx_step := mul_le_mul_of_nonneg_left hconv_step
        (le_of_lt (triWeight_pos (by omega : 1 ≤ k + 1)))
      have htx_rew : triWeight (k + 1) * (pdcpWeight k *
            (proxObjective f h lam x₀ (improvedAuxIterate x k)).toReal +
            (1 - pdcpWeight k) * (proxObjective f h lam x₀ (x (k + 1))).toReal) =
          triWeight k * (proxObjective f h lam x₀ (improvedAuxIterate x k)).toReal +
            ((k : ℝ) + 1) * (proxObjective f h lam x₀ (x (k + 1))).toReal := by
        rw [mul_add, ← mul_assoc, triWeight_succ_mul_pdcpWeight, ← mul_assoc,
          triWeight_succ_mul_one_sub_pdcpWeight]
      have hrec := hstep (by omega : 1 ≤ k)
      rw [pdcpGap_def, mul_sub]; rw [pdcpGap_def, mul_sub] at ih; push_cast; linarith
  have ht2 := improvedPdcpGap_two_le_aux hf_bot hdom hh hM hf'₀ hlin hr hstrong
  rw [triWeight_two] at htri
  have hle : triWeight j * pdcpGap f h lam x₀ (Γ j) (x j) (improvedAuxIterate x j) ≤
      8 * lam * M ^ 2 * (j : ℝ) := by nlinarith [show 0 ≤ lam * M ^ 2 by positivity]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
  have hdiv := (le_div_iff₀' (triWeight_pos (by omega : 1 ≤ j))).mpr hle
  have hrhs : 8 * lam * M ^ 2 * (j : ℝ) / triWeight j = 16 * lam * M ^ 2 / ((j : ℝ) + 1) := by
    rw [triWeight_def]
    field_simp [ne_of_gt hj_pos, ne_of_gt (by positivity : (0 : ℝ) < (j : ℝ) + 1)]; ring
  linarith

/-- Base bound `\hat t_2 = \phi^\lambda(x_2) - m_2 \le 4 \lambda M^2` (`prop:tj-improved`).

Note on source erratum: the proof of `\label{prop:tj-improved}` writes `t_2` where `\hat t_2 =
\phi^\lambda(x_2) - m_2` is needed for `A_2 m_2 = -A_2 \hat t_2 + A_2 \phi^\lambda(x_2)`. -/
theorem improvedPdcpGap_two_le {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    {tau : ℕ → ℝ} {Γ : ℕ → H → EReal} {x tx s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s)
    (hstrong : ∀ j ≥ 1, IsStrongGbmStep f h f' M lam x₀ (x j) (Γ j) (Γ (j + 1))) :
    improvedPdcpGap f h lam x₀ (Γ 2) (x 2) (improvedAuxIterate x 2) ≤ 4 * lam * M ^ 2 := by
  rw [improvedPdcpGap_def, improvedAuxIterate_two]
  exact improvedPdcpGap_two_le_aux ho.closedConvex_f.ne_bot (fun _ hu ↦ ho.dom_subset hu)
    ho.closedConvex_h ho.M_pos (ho.norm_subgrad_le hr.h_x₀_ne_top)
    (fun _ _ hu hv ↦ toReal_sub_linearization_le ho hu hv) hr hstrong

/-- Proposition `prop:tj-improved` (`ineq:ht`): under the stronger `M`-Lipschitz GBM condition,
`\hat t_j = \phi^\lambda(\hat x_j) - m_j \le 16 \lambda M^2 / (j + 1)` for every `j \ge 2`. -/
theorem improvedPdcpGap_le {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    {Γ : ℕ → H → EReal} {x tx s : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hr : IsPdcpRun f h f' lam x₀ pdcpWeight Γ x tx s)
    (hstrong : ∀ j ≥ 1, IsStrongGbmStep f h f' M lam x₀ (x j) (Γ j) (Γ (j + 1)))
    {j : ℕ} (hj : 2 ≤ j) :
    pdcpGap f h lam x₀ (Γ j) (x j) (improvedAuxIterate x j) ≤ 16 * lam * M ^ 2 / ((j : ℝ) + 1) :=
  improvedPdcpGap_le_aux ho.closedConvex_f.ne_bot (fun _ hu ↦ ho.dom_subset hu) ho.closedConvex_h
    (ho.closedConvex_f.convexOn_toReal.subset (fun _ hu ↦ ho.dom_subset hu)
      ho.closedConvex_h.convex_dom)
    ho.M_pos (ho.norm_subgrad_le hr.h_x₀_ne_top)
    (fun _ _ hu hv ↦ toReal_sub_linearization_le ho hu hv) hr hstrong hj

end ImprovedPdcpGap

/-! ### Improved SPP inner bounds and optimal `O((M D / \bar\varepsilon)^2)` complexity -/

section OptimalSppComplexity

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
variable {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂} {M D lam : ℝ}

/-- Improved primal SPP inner PDCP gap bound (`ineq:hat-tj`): under the stronger `M`-Lipschitz
GBM condition, `\hat t_k^x \le 16 \lambda M^2 / (l + 1)` for every `l \ge 2`. -/
theorem pbSpp_improved_inner_gap_x_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x_prev : H₁} {y_prev : H₂} (hy_prev : h₂ y_prev ≠ ⊤)
    {Γx : ℕ → H₁ → EReal} {xc txc sx : ℕ → H₁}
    (hr : IsPdcpRun (fun u ↦ (f u y_prev : EReal)) h₁ (fun u ↦ fx' u y_prev) lam x_prev
      pdcpWeight Γx xc txc sx)
    (hstrong : ∀ j ≥ 1, IsStrongGbmStep (fun u ↦ (f u y_prev : EReal)) h₁
      (fun u ↦ fx' u y_prev) M lam x_prev (xc j) (Γx j) (Γx (j + 1)))
    {l : ℕ} (hl : 2 ≤ l) :
    pbSppGapX f h₁ (Γx l) lam x_prev (xc l) (improvedAuxIterate xc l) y_prev ≤
      16 * lam * M ^ 2 / ((l : ℝ) + 1) := by
  have hh₁ := ho.closedConvex_h₁
  have hxhat : h₁ (improvedAuxIterate xc l) ≠ ⊤ :=
    improvedAuxIterate_mem_dom hh₁ hl fun i hi ↦
      hr.h_x_ne_top (by have := (Finset.mem_Icc.mp hi).1; omega)
  rw [pbSppGapX_def, toReal_sppPartialPrimal f y_prev (hh₁.ne_bot _) hxhat,
    ← EReal.toReal_coe (f (improvedAuxIterate xc l) y_prev),
    ← toReal_proxObjective (f := fun u ↦ (f u y_prev : EReal)) (h := h₁)
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (hh₁.ne_bot _) hxhat,
    ← pdcpModelVal_def, ← pdcpGap_def]
  exact improvedPdcpGap_le_aux (fun _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _) hh₁
    (by simpa only [EReal.toReal_coe] using ho.convexOn_x hy_prev) ho.M_pos
    (ho.norm_fx'_le hr.h_x₀_ne_top hy_prev)
    (fun _ _ hu hv ↦ by
      simpa only [linearization_def, EReal.toReal_coe, sppLinX_def] using
        spp_sub_linX_le ho hv hu hy_prev) hr hstrong hl

/-- Improved dual SPP inner PDCP gap bound (`ineq:hat-tj`): under the stronger `M`-Lipschitz
GBM condition, `\hat t_k^y \le 16 \lambda M^2 / (l + 1)` for every `l \ge 2`. -/
theorem pbSpp_improved_inner_gap_y_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x_prev : H₁} {y_prev : H₂} (hx_prev : h₁ x_prev ≠ ⊤)
    {negΓy : ℕ → H₂ → EReal} {yc tyc sy : ℕ → H₂}
    (hr : IsPdcpRun (fun v ↦ ((-f x_prev v : ℝ) : EReal)) h₂ (fun v ↦ -fy' x_prev v) lam y_prev
      pdcpWeight negΓy yc tyc sy)
    (hstrong : ∀ j ≥ 1, IsStrongGbmStep (fun v ↦ ((-f x_prev v : ℝ) : EReal)) h₂
      (fun v ↦ -fy' x_prev v) M lam y_prev (yc j) (negΓy j) (negΓy (j + 1)))
    {l : ℕ} (hl : 2 ≤ l) :
    pbSppGapY f h₂ (negΓy l) lam x_prev y_prev (yc l) (improvedAuxIterate yc l) ≤
      16 * lam * M ^ 2 / ((l : ℝ) + 1) := by
  have hh₂ := ho.closedConvex_h₂
  have hyhat : h₂ (improvedAuxIterate yc l) ≠ ⊤ :=
    improvedAuxIterate_mem_dom hh₂ hl fun i hi ↦
      hr.h_x_ne_top (by have := (Finset.mem_Icc.mp hi).1; omega)
  have hconv_neg : ConvexOn ℝ {v : H₂ | h₂ v ≠ ⊤} (fun v ↦ -f x_prev v) := by
    refine ⟨(ho.concaveOn_y hx_prev).1, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hstep := (ho.concaveOn_y hx_prev).2 hu hv ha hb hab
    simp only [smul_eq_mul] at hstep ⊢; linarith
  rw [pbSppGapY_def, toReal_sppPartialDual f x_prev (hh₂.ne_bot _) hyhat,
    ← EReal.toReal_coe (-f x_prev (improvedAuxIterate yc l)),
    ← toReal_proxObjective (f := fun v ↦ ((-f x_prev v : ℝ) : EReal)) (h := h₂)
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (hh₂.ne_bot _) hyhat,
    ← pdcpModelVal_def, ← pdcpGap_def]
  exact improvedPdcpGap_le_aux (fun _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _) hh₂
    (by simpa only [EReal.toReal_coe] using hconv_neg) ho.M_pos
    (by rw [norm_neg]; exact ho.norm_fy'_le hx_prev hr.h_x₀_ne_top)
    (fun _ _ hu hv ↦ by
      have hlin := spp_linY_sub_le ho hx_prev hv hu
      rw [sppLinY_def] at hlin; simp only [linearization_def, EReal.toReal_coe, inner_neg_left]
      linarith) hr hstrong hl

omit [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] in
/-- Sufficient inner cycle length under the stronger GBM condition: once
`l \ge 64 \lambda M^2 / \bar\varepsilon`, `16 \lambda M^2 / (l + 1) \le \bar\varepsilon / 4`
(`ineq:spp-accuracy1`). -/
theorem pbSpp_improved_inner_sufficiency {εbar : ℝ} (hεbar : 0 < εbar) {l : ℕ}
    (hl_ge : 64 * lam * M ^ 2 / εbar ≤ (l : ℝ)) :
    16 * lam * M ^ 2 / ((l : ℝ) + 1) ≤ εbar / 4 := by
  have hmul : 64 * lam * M ^ 2 ≤ (l : ℝ) * εbar := (div_le_iff₀ hεbar).mp hl_ge
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (l : ℝ) + 1)]; nlinarith

/-- Constructing an outer `IsPbSppRun` trace from coupled inner primal and dual `IsPdcpRun`
cycles satisfying the stronger `M`-Lipschitz GBM condition (`ineq:Gamma1`) and outputting the
improved auxiliary iterates `improvedAuxIterate` (`def:hx`, `ineq:spp-accuracy1`). -/
theorem IsPbSppRun.of_strongGbm_pdcpCycles {lam : ℕ → ℝ} {εbar : ℝ} {x₀ : H₁} {y₀ : H₂}
    {Γx : ℕ → H₁ → EReal} {negΓy : ℕ → H₂ → EReal}
    {x xhat : ℕ → H₁} {y yhat : ℕ → H₂}
    {Γx_in : ℕ → ℕ → H₁ → EReal} {negΓy_in : ℕ → ℕ → H₂ → EReal}
    {x_in tx_in sx_in : ℕ → ℕ → H₁} {y_in ty_in sy_in : ℕ → ℕ → H₂} {lx ly : ℕ → ℕ}
    (hh₁ : IsClosedConvex h₁) (hh₂ : IsClosedConvex h₂)
    (hεbar : 0 < εbar) (hx₀ : h₁ x₀ ≠ ⊤) (hy₀ : h₂ y₀ ≠ ⊤)
    (hx_zero : x 0 = x₀) (hy_zero : y 0 = y₀)
    (hcycles : ∀ k ≥ 1, 0 < lam k ∧ 2 ≤ lx k ∧ 2 ≤ ly k ∧
      IsPdcpRun (fun u ↦ (f u (y (k - 1)) : EReal)) h₁ (fun u ↦ fx' u (y (k - 1)))
        (lam k) (x (k - 1)) pdcpWeight (Γx_in k) (x_in k) (tx_in k) (sx_in k) ∧
      IsPdcpRun (fun v ↦ ((-f (x (k - 1)) v : ℝ) : EReal)) h₂ (fun v ↦ -fy' (x (k - 1)) v)
        (lam k) (y (k - 1)) pdcpWeight (negΓy_in k) (y_in k) (ty_in k) (sy_in k) ∧
      (∀ j ≥ 1, IsStrongGbmStep (fun u ↦ (f u (y (k - 1)) : EReal)) h₁
        (fun u ↦ fx' u (y (k - 1))) M (lam k) (x (k - 1)) (x_in k j)
        (Γx_in k j) (Γx_in k (j + 1))) ∧
      (∀ j ≥ 1, IsStrongGbmStep (fun v ↦ ((-f (x (k - 1)) v : ℝ) : EReal)) h₂
        (fun v ↦ -fy' (x (k - 1)) v) M (lam k) (y (k - 1)) (y_in k j)
        (negΓy_in k j) (negΓy_in k (j + 1))) ∧
      pbSppGapX f h₁ (Γx_in k (lx k)) (lam k) (x (k - 1)) (x_in k (lx k))
        (improvedAuxIterate (x_in k) (lx k)) (y (k - 1)) ≤ εbar / 4 ∧
      pbSppGapY f h₂ (negΓy_in k (ly k)) (lam k) (x (k - 1)) (y (k - 1)) (y_in k (ly k))
        (improvedAuxIterate (y_in k) (ly k)) ≤ εbar / 4 ∧
      Γx k = Γx_in k (lx k) ∧ negΓy k = negΓy_in k (ly k) ∧
      x k = x_in k (lx k) ∧ xhat k = improvedAuxIterate (x_in k) (lx k) ∧
      y k = y_in k (ly k) ∧ yhat k = improvedAuxIterate (y_in k) (ly k)) :
    IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x xhat y yhat := by
  rw [isPbSppRun_def]
  refine ⟨hεbar, hx₀, hy₀, hx_zero, hy_zero, fun k hk ↦ ?_⟩
  obtain ⟨hlamk, hlx2, hly2, hrx, hry, _, _, hgx, hgy, hΓx, hΓy, hxk, hxhat, hyk, hyhat⟩ :=
    hcycles k hk
  have hlx1 : 1 ≤ lx k := by omega
  have hly1 : 1 ≤ ly k := by omega
  rw [hΓx, hΓy, hxk, hxhat, hyk, hyhat]
  refine ⟨hlamk, hrx.closedConvex_Γ hlx1, hry.closedConvex_Γ hly1,
    fun u _ ↦ hrx.Γ_le_f hlx1 u, fun v _ ↦ hry.Γ_le_f hly1 v,
    hrx.h_x_ne_top hlx1, hry.h_x_ne_top hly1,
    improvedAuxIterate_mem_dom hh₁ hlx2 (fun i hi ↦ hrx.h_x_ne_top (by
      have := (Finset.mem_Icc.mp hi).1; omega)),
    improvedAuxIterate_mem_dom hh₂ hly2 (fun i hi ↦ hry.h_x_ne_top (by
      have := (Finset.mem_Icc.mp hi).1; omega)),
    fun u ↦ by simpa only [pdcpModelVal_def] using hrx.isMin_x hlx1 u,
    fun v ↦ by simpa only [pdcpModelVal_def] using hry.isMin_x hly1 v, hgx, hgy⟩

/-- Any inner primal/dual strong-GBM PDCP solver family parameterized by `(lam, x_prev, y_prev)`
induces a coupled sequence of terminating PB-SPP cycles using `improvedAuxIterate` with minimal
first-exit stopping indices `lx, ly ≥ 2` (`thm:pb-spp1`). -/
theorem exists_pbSpp_strongGbm_cycles {lam : ℕ → ℝ} {εbar : ℝ} {x₀ : H₁} {y₀ : H₂}
    {Γx_of : ℝ → H₁ → H₂ → ℕ → H₁ → EReal} {x_of tx_of sx_of : ℝ → H₁ → H₂ → ℕ → H₁}
    {negΓy_of : ℝ → H₁ → H₂ → ℕ → H₂ → EReal} {y_of ty_of sy_of : ℝ → H₁ → H₂ → ℕ → H₂}
    (ho : IsSppOracle f h₁ h₂ fx' fy' M D) (hεbar : 0 < εbar)
    (hlam_pos : ∀ k ≥ 1, 0 < lam k) (hx₀ : h₁ x₀ ≠ ⊤) (hy₀ : h₂ y₀ ≠ ⊤)
    (hx_solver : ∀ (l : ℝ) (xp : H₁) (yp : H₂), 0 < l → h₁ xp ≠ ⊤ → h₂ yp ≠ ⊤ →
      IsPdcpRun (fun u ↦ (f u yp : EReal)) h₁ (fun u ↦ fx' u yp) l xp pdcpWeight
        (Γx_of l xp yp) (x_of l xp yp) (tx_of l xp yp) (sx_of l xp yp) ∧
      ∀ j ≥ 1, IsStrongGbmStep (fun u ↦ (f u yp : EReal)) h₁ (fun u ↦ fx' u yp) M l xp
        (x_of l xp yp j) (Γx_of l xp yp j) (Γx_of l xp yp (j + 1)))
    (hy_solver : ∀ (l : ℝ) (xp : H₁) (yp : H₂), 0 < l → h₁ xp ≠ ⊤ → h₂ yp ≠ ⊤ →
      IsPdcpRun (fun v ↦ ((-f xp v : ℝ) : EReal)) h₂ (fun v ↦ -fy' xp v) l yp pdcpWeight
        (negΓy_of l xp yp) (y_of l xp yp) (ty_of l xp yp) (sy_of l xp yp) ∧
      ∀ j ≥ 1, IsStrongGbmStep (fun v ↦ ((-f xp v : ℝ) : EReal)) h₂ (fun v ↦ -fy' xp v) M l yp
        (y_of l xp yp j) (negΓy_of l xp yp j) (negΓy_of l xp yp (j + 1))) :
    ∃ (lx ly : ℕ → ℕ) (Γx : ℕ → H₁ → EReal) (negΓy : ℕ → H₂ → EReal)
        (x xhat : ℕ → H₁) (y yhat : ℕ → H₂), x 0 = x₀ ∧ y 0 = y₀ ∧
      ∀ k ≥ 1, 0 < lam k ∧ 2 ≤ lx k ∧ 2 ≤ ly k ∧
        IsPdcpRun (fun u ↦ (f u (y (k - 1)) : EReal)) h₁ (fun u ↦ fx' u (y (k - 1)))
          (lam k) (x (k - 1)) pdcpWeight
          (Γx_of (lam k) (x (k - 1)) (y (k - 1))) (x_of (lam k) (x (k - 1)) (y (k - 1)))
          (tx_of (lam k) (x (k - 1)) (y (k - 1))) (sx_of (lam k) (x (k - 1)) (y (k - 1))) ∧
        IsPdcpRun (fun v ↦ ((-f (x (k - 1)) v : ℝ) : EReal)) h₂ (fun v ↦ -fy' (x (k - 1)) v)
          (lam k) (y (k - 1)) pdcpWeight
          (negΓy_of (lam k) (x (k - 1)) (y (k - 1))) (y_of (lam k) (x (k - 1)) (y (k - 1)))
          (ty_of (lam k) (x (k - 1)) (y (k - 1))) (sy_of (lam k) (x (k - 1)) (y (k - 1))) ∧
        (∀ j ≥ 1, IsStrongGbmStep (fun u ↦ (f u (y (k - 1)) : EReal)) h₁
          (fun u ↦ fx' u (y (k - 1))) M (lam k) (x (k - 1))
          (x_of (lam k) (x (k - 1)) (y (k - 1)) j)
          (Γx_of (lam k) (x (k - 1)) (y (k - 1)) j)
          (Γx_of (lam k) (x (k - 1)) (y (k - 1)) (j + 1))) ∧
        (∀ j ≥ 1, IsStrongGbmStep (fun v ↦ ((-f (x (k - 1)) v : ℝ) : EReal)) h₂
          (fun v ↦ -fy' (x (k - 1)) v) M (lam k) (y (k - 1))
          (y_of (lam k) (x (k - 1)) (y (k - 1)) j)
          (negΓy_of (lam k) (x (k - 1)) (y (k - 1)) j)
          (negΓy_of (lam k) (x (k - 1)) (y (k - 1)) (j + 1))) ∧
        pbSppGapX f h₁ (Γx_of (lam k) (x (k - 1)) (y (k - 1)) (lx k)) (lam k) (x (k - 1))
          (x_of (lam k) (x (k - 1)) (y (k - 1)) (lx k))
          (improvedAuxIterate (x_of (lam k) (x (k - 1)) (y (k - 1))) (lx k)) (y (k - 1)) ≤
            εbar / 4 ∧
        pbSppGapY f h₂ (negΓy_of (lam k) (x (k - 1)) (y (k - 1)) (ly k)) (lam k) (x (k - 1))
          (y (k - 1)) (y_of (lam k) (x (k - 1)) (y (k - 1)) (ly k))
          (improvedAuxIterate (y_of (lam k) (x (k - 1)) (y (k - 1))) (ly k)) ≤ εbar / 4 ∧
        (∀ j, 2 ≤ j → j < lx k →
          εbar / 4 < pbSppGapX f h₁ (Γx_of (lam k) (x (k - 1)) (y (k - 1)) j) (lam k) (x (k - 1))
            (x_of (lam k) (x (k - 1)) (y (k - 1)) j)
            (improvedAuxIterate (x_of (lam k) (x (k - 1)) (y (k - 1))) j) (y (k - 1))) ∧
        (∀ j, 2 ≤ j → j < ly k →
          εbar / 4 < pbSppGapY f h₂ (negΓy_of (lam k) (x (k - 1)) (y (k - 1)) j) (lam k)
            (x (k - 1)) (y (k - 1)) (y_of (lam k) (x (k - 1)) (y (k - 1)) j)
            (improvedAuxIterate (y_of (lam k) (x (k - 1)) (y (k - 1))) j)) ∧
        Γx k = Γx_of (lam k) (x (k - 1)) (y (k - 1)) (lx k) ∧
        negΓy k = negΓy_of (lam k) (x (k - 1)) (y (k - 1)) (ly k) ∧
        x k = x_of (lam k) (x (k - 1)) (y (k - 1)) (lx k) ∧
        xhat k = improvedAuxIterate (x_of (lam k) (x (k - 1)) (y (k - 1))) (lx k) ∧
        y k = y_of (lam k) (x (k - 1)) (y (k - 1)) (ly k) ∧
        yhat k = improvedAuxIterate (y_of (lam k) (x (k - 1)) (y (k - 1))) (ly k) := by
  classical
  have hx_ex : ∀ (l : {r : ℝ // 0 < r}) (z : {p : H₁ × H₂ // h₁ p.1 ≠ ⊤ ∧ h₂ p.2 ≠ ⊤}),
      ∃ j : ℕ, 2 ≤ j ∧
        pbSppGapX f h₁ (Γx_of l.1 z.1.1 z.1.2 j) l.1 z.1.1 (x_of l.1 z.1.1 z.1.2 j)
          (improvedAuxIterate (x_of l.1 z.1.1 z.1.2) j) z.1.2 ≤ εbar / 4 := fun l z ↦ by
    set R := 64 * l.1 * M ^ 2 / εbar
    set N := max 2 ⌈R⌉₊
    have hN2 : 2 ≤ N := le_max_left _ _
    have hN_ge : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_max_right 2 ⌈R⌉₊)
    obtain ⟨hrx, hstx⟩ := hx_solver l.1 z.1.1 z.1.2 l.2 z.2.1 z.2.2
    exact ⟨N, hN2,
      (pbSpp_improved_inner_gap_x_le ho z.2.2 hrx hstx hN2).trans
        (pbSpp_improved_inner_sufficiency hεbar hN_ge)⟩
  have hy_ex : ∀ (l : {r : ℝ // 0 < r}) (z : {p : H₁ × H₂ // h₁ p.1 ≠ ⊤ ∧ h₂ p.2 ≠ ⊤}),
      ∃ j : ℕ, 2 ≤ j ∧
        pbSppGapY f h₂ (negΓy_of l.1 z.1.1 z.1.2 j) l.1 z.1.1 z.1.2 (y_of l.1 z.1.1 z.1.2 j)
          (improvedAuxIterate (y_of l.1 z.1.1 z.1.2) j) ≤ εbar / 4 := fun l z ↦ by
    set R := 64 * l.1 * M ^ 2 / εbar
    set N := max 2 ⌈R⌉₊
    have hN2 : 2 ≤ N := le_max_left _ _
    have hN_ge : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_max_right 2 ⌈R⌉₊)
    obtain ⟨hry, hsty⟩ := hy_solver l.1 z.1.1 z.1.2 l.2 z.2.1 z.2.2
    exact ⟨N, hN2,
      (pbSpp_improved_inner_gap_y_le ho z.2.1 hry hsty hN2).trans
        (pbSpp_improved_inner_sufficiency hεbar hN_ge)⟩
  let stopX (l : {r : ℝ // 0 < r}) (z : {p : H₁ × H₂ // h₁ p.1 ≠ ⊤ ∧ h₂ p.2 ≠ ⊤}) : ℕ :=
    Nat.find (hx_ex l z)
  let stopY (l : {r : ℝ // 0 < r}) (z : {p : H₁ × H₂ // h₁ p.1 ≠ ⊤ ∧ h₂ p.2 ≠ ⊤}) : ℕ :=
    Nat.find (hy_ex l z)
  have hstopX : ∀ l z, 2 ≤ stopX l z ∧
      pbSppGapX f h₁ (Γx_of l.1 z.1.1 z.1.2 (stopX l z)) l.1 z.1.1
        (x_of l.1 z.1.1 z.1.2 (stopX l z))
        (improvedAuxIterate (x_of l.1 z.1.1 z.1.2) (stopX l z)) z.1.2 ≤ εbar / 4 ∧
      ∀ j, 2 ≤ j → j < stopX l z →
        εbar / 4 < pbSppGapX f h₁ (Γx_of l.1 z.1.1 z.1.2 j) l.1 z.1.1
          (x_of l.1 z.1.1 z.1.2 j)
          (improvedAuxIterate (x_of l.1 z.1.1 z.1.2) j) z.1.2 := fun l z ↦ by
    obtain ⟨h1, h2⟩ := Nat.find_spec (hx_ex l z)
    refine ⟨h1, h2, fun j hj2 hjlt ↦ ?_⟩
    have hnot := Nat.find_min (hx_ex l z) hjlt; push Not at hnot; exact hnot hj2
  have hstopY : ∀ l z, 2 ≤ stopY l z ∧
      pbSppGapY f h₂ (negΓy_of l.1 z.1.1 z.1.2 (stopY l z)) l.1 z.1.1 z.1.2
        (y_of l.1 z.1.1 z.1.2 (stopY l z))
        (improvedAuxIterate (y_of l.1 z.1.1 z.1.2) (stopY l z)) ≤ εbar / 4 ∧
      ∀ j, 2 ≤ j → j < stopY l z →
        εbar / 4 < pbSppGapY f h₂ (negΓy_of l.1 z.1.1 z.1.2 j) l.1 z.1.1 z.1.2
          (y_of l.1 z.1.1 z.1.2 j)
          (improvedAuxIterate (y_of l.1 z.1.1 z.1.2) j) := fun l z ↦ by
    obtain ⟨h1, h2⟩ := Nat.find_spec (hy_ex l z)
    refine ⟨h1, h2, fun j hj2 hjlt ↦ ?_⟩
    have hnot := Nat.find_min (hy_ex l z) hjlt; push Not at hnot; exact hnot hj2
  let state : ℕ → {p : H₁ × H₂ // h₁ p.1 ≠ ⊤ ∧ h₂ p.2 ≠ ⊤} :=
    Nat.rec ⟨(x₀, y₀), hx₀, hy₀⟩ fun n prev ↦
      let ln : {r : ℝ // 0 < r} := ⟨lam (n + 1), hlam_pos (n + 1) (Nat.succ_pos n)⟩
      ⟨(x_of ln.1 prev.1.1 prev.1.2 (stopX ln prev), y_of ln.1 prev.1.1 prev.1.2 (stopY ln prev)),
        (hx_solver ln.1 prev.1.1 prev.1.2 ln.2 prev.2.1 prev.2.2).1.h_x_ne_top
          (by have := (hstopX ln prev).1; omega),
        (hy_solver ln.1 prev.1.1 prev.1.2 ln.2 prev.2.1 prev.2.2).1.h_x_ne_top
          (by have := (hstopY ln prev).1; omega)⟩
  let x : ℕ → H₁ := fun k ↦ (state k).1.1
  let y : ℕ → H₂ := fun k ↦ (state k).1.2
  let lx : ℕ → ℕ := fun k ↦
    if hk : 1 ≤ k then stopX ⟨lam k, hlam_pos k hk⟩ (state (k - 1)) else 0
  let ly : ℕ → ℕ := fun k ↦
    if hk : 1 ≤ k then stopY ⟨lam k, hlam_pos k hk⟩ (state (k - 1)) else 0
  refine ⟨lx, ly,
    fun k ↦ Γx_of (lam k) (x (k - 1)) (y (k - 1)) (lx k),
    fun k ↦ negΓy_of (lam k) (x (k - 1)) (y (k - 1)) (ly k),
    x, fun k ↦ improvedAuxIterate (x_of (lam k) (x (k - 1)) (y (k - 1))) (lx k),
    y, fun k ↦ improvedAuxIterate (y_of (lam k) (x (k - 1)) (y (k - 1))) (ly k),
    rfl, rfl, fun k hk ↦ ?_⟩
  cases k with
  | zero => omega
  | succ n =>
    let ln : {r : ℝ // 0 < r} := ⟨lam (n + 1), hlam_pos (n + 1) (Nat.succ_pos n)⟩
    have hlx_eq : lx (n + 1) = stopX ln (state n) := by simp [lx, ln]
    have hly_eq : ly (n + 1) = stopY ln (state n) := by simp [ly, ln]
    obtain ⟨hx1, hx2, hx3⟩ := hstopX ln (state n)
    obtain ⟨hy1, hy2, hy3⟩ := hstopY ln (state n)
    obtain ⟨hrx, hstx⟩ := hx_solver ln.1 (x n) (y n) ln.2 (state n).2.1 (state n).2.2
    obtain ⟨hry, hsty⟩ := hy_solver ln.1 (x n) (y n) ln.2 (state n).2.1 (state n).2.2
    refine ⟨ln.2, by rw [hlx_eq]; exact hx1, by rw [hly_eq]; exact hy1,
      hrx, hry, hstx, hsty,
      by simpa only [Nat.add_sub_cancel, hlx_eq] using hx2,
      by simpa only [Nat.add_sub_cancel, hly_eq] using hy2,
      fun j hj2 hjlt ↦ by
        rw [Nat.add_sub_cancel]; rw [hlx_eq] at hjlt; exact hx3 j hj2 hjlt,
      fun j hj2 hjlt ↦ by
        rw [Nat.add_sub_cancel]; rw [hly_eq] at hjlt; exact hy3 j hj2 hjlt,
      rfl, rfl,
      by change x_of ln.1 (state n).1.1 (state n).1.2 (stopX ln (state n)) = _
         simp [x, y, hlx_eq, ln],
      rfl,
      by change y_of ln.1 (state n).1.1 (state n).1.2 (stopY ln (state n)) = _
         simp [x, y, hly_eq, ln],
      rfl⟩

/-- Theorem `thm:pb-spp1`: optimal `O((M D / \bar\varepsilon)^2)` total iteration complexity of
PB-SPP with `\lambda_1 = D / (4 M)`, `\lambda_i = \lambda_1 / \sqrt{i}`, and inner PDCP using the
stronger `M`-Lipschitz GBM condition (`ineq:Gamma1`) and improved auxiliary iterates
`improvedAuxIterate` (`def:hx`, `ineq:spp-accuracy1`).

Given coupled inner primal and dual `IsPdcpRun` + `IsStrongGbmStep` cycles with minimal first-exit
stopping indices `lx i, ly i ≥ 2` for `\hat t_i^x, \hat t_i^y ≤ \bar\varepsilon / 4`, derives
`IsPbSppRun`, proves `IsEpsSaddlePoint` at `K = max 1 ⌈64 M^2 D^2 / \bar\varepsilon^2⌉₊`, and
bounds the actual inner iteration sums `∑ lx i` and `∑ ly i` (and their combined total) by
`O((M D / \bar\varepsilon)^2)`. -/
theorem pbSpp_optimal_total_complexity {lam : ℕ → ℝ} {εbar : ℝ} {x₀ : H₁} {y₀ : H₂}
    {Γx : ℕ → H₁ → EReal} {negΓy : ℕ → H₂ → EReal}
    {x xhat : ℕ → H₁} {y yhat : ℕ → H₂}
    {Γx_in : ℕ → ℕ → H₁ → EReal} {negΓy_in : ℕ → ℕ → H₂ → EReal}
    {x_in tx_in sx_in : ℕ → ℕ → H₁} {y_in ty_in sy_in : ℕ → ℕ → H₂} {lx ly : ℕ → ℕ}
    (ho : IsSppOracle f h₁ h₂ fx' fy' M D) (hεbar : 0 < εbar)
    (hx₀ : h₁ x₀ ≠ ⊤) (hy₀ : h₂ y₀ ≠ ⊤) (hx_zero : x 0 = x₀) (hy_zero : y 0 = y₀)
    (hlam : ∀ i ≥ 1, lam i = D / (4 * M) / Real.sqrt (i : ℝ))
    (hcycles : ∀ i ≥ 1, 2 ≤ lx i ∧ 2 ≤ ly i ∧
      IsPdcpRun (fun u ↦ (f u (y (i - 1)) : EReal)) h₁ (fun u ↦ fx' u (y (i - 1)))
        (lam i) (x (i - 1)) pdcpWeight (Γx_in i) (x_in i) (tx_in i) (sx_in i) ∧
      IsPdcpRun (fun v ↦ ((-f (x (i - 1)) v : ℝ) : EReal)) h₂ (fun v ↦ -fy' (x (i - 1)) v)
        (lam i) (y (i - 1)) pdcpWeight (negΓy_in i) (y_in i) (ty_in i) (sy_in i) ∧
      (∀ j ≥ 1, IsStrongGbmStep (fun u ↦ (f u (y (i - 1)) : EReal)) h₁
        (fun u ↦ fx' u (y (i - 1))) M (lam i) (x (i - 1)) (x_in i j)
        (Γx_in i j) (Γx_in i (j + 1))) ∧
      (∀ j ≥ 1, IsStrongGbmStep (fun v ↦ ((-f (x (i - 1)) v : ℝ) : EReal)) h₂
        (fun v ↦ -fy' (x (i - 1)) v) M (lam i) (y (i - 1)) (y_in i j)
        (negΓy_in i j) (negΓy_in i (j + 1))) ∧
      pbSppGapX f h₁ (Γx_in i (lx i)) (lam i) (x (i - 1)) (x_in i (lx i))
        (improvedAuxIterate (x_in i) (lx i)) (y (i - 1)) ≤ εbar / 4 ∧
      pbSppGapY f h₂ (negΓy_in i (ly i)) (lam i) (x (i - 1)) (y (i - 1)) (y_in i (ly i))
        (improvedAuxIterate (y_in i) (ly i)) ≤ εbar / 4 ∧
      (∀ j, 2 ≤ j → j < lx i →
        εbar / 4 < pbSppGapX f h₁ (Γx_in i j) (lam i) (x (i - 1)) (x_in i j)
          (improvedAuxIterate (x_in i) j) (y (i - 1))) ∧
      (∀ j, 2 ≤ j → j < ly i →
        εbar / 4 < pbSppGapY f h₂ (negΓy_in i j) (lam i) (x (i - 1)) (y (i - 1)) (y_in i j)
          (improvedAuxIterate (y_in i) j)) ∧
      Γx i = Γx_in i (lx i) ∧ negΓy i = negΓy_in i (ly i) ∧
      x i = x_in i (lx i) ∧ xhat i = improvedAuxIterate (x_in i) (lx i) ∧
      y i = y_in i (ly i) ∧ yhat i = improvedAuxIterate (y_in i) (ly i)) :
    let K : ℕ := max 1 ⌈64 * M ^ 2 * D ^ 2 / εbar ^ 2⌉₊
    let B : ℝ :=
      32 * M * D / εbar * Real.sqrt (64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1) +
        2 * (64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1)
    IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x xhat y yhat ∧
      IsEpsSaddlePoint f h₁ h₂ εbar (avgIcc xhat K) (avgIcc yhat K) ∧
      (∀ i ∈ Finset.Icc 1 K,
        (lx i : ℝ) ≤ 16 * M * D / (εbar * Real.sqrt (i : ℝ)) + 2 ∧
        (ly i : ℝ) ≤ 16 * M * D / (εbar * Real.sqrt (i : ℝ)) + 2) ∧
      ((∑ i ∈ Finset.Icc 1 K, lx i : ℕ) : ℝ) ≤ B ∧
      ((∑ i ∈ Finset.Icc 1 K, ly i : ℕ) : ℝ) ≤ B ∧
      (1 ≤ M * D / εbar →
        ((∑ i ∈ Finset.Icc 1 K, (lx i + ly i) : ℕ) : ℝ) ≤ 776 * (M ^ 2 * D ^ 2 / εbar ^ 2)) := by
  intro K B
  have hM := ho.M_pos; have hD := ho.D_pos
  have hlam_pos : ∀ i ≥ 1, 0 < lam i := fun i hi ↦ by
    rw [hlam i hi]
    have hsq : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hi)
    positivity
  have hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x xhat y yhat :=
    IsPbSppRun.of_strongGbm_pdcpCycles ho.closedConvex_h₁ ho.closedConvex_h₂
      hεbar hx₀ hy₀ hx_zero hy_zero fun i hi ↦ by
        obtain ⟨hlx, hly, hrx, hry, hstx, hsty, hgx, hgy, _, _, hΓx, hΓy, hxi, hxhat, hyi, hyhat⟩ :=
          hcycles i hi
        exact ⟨hlam_pos i hi, hlx, hly, hrx, hry, hstx, hsty, hgx, hgy, hΓx, hΓy, hxi, hxhat, hyi,
          hyhat⟩
  have hK_arg_pos : 0 < 64 * M ^ 2 * D ^ 2 / εbar ^ 2 := by positivity
  have hK_eq : K = ⌈64 * M ^ 2 * D ^ 2 / εbar ^ 2⌉₊ := max_eq_right (Nat.ceil_pos.mpr hK_arg_pos)
  have hK_ge : 64 * M ^ 2 * D ^ 2 / εbar ^ 2 ≤ (K : ℝ) := hK_eq ▸ Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1 :=
    hK_eq ▸ le_of_lt (Nat.ceil_lt_add_one (le_of_lt hK_arg_pos))
  have hl_bound : ∀ i ∈ Finset.Icc 1 K,
      (lx i : ℝ) ≤ 16 * M * D / (εbar * Real.sqrt (i : ℝ)) + 2 ∧
      (ly i : ℝ) ≤ 16 * M * D / (εbar * Real.sqrt (i : ℝ)) + 2 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    obtain ⟨_, _, hrx, hry, hstx, hsty, _, _, hmin_x, hmin_y, _⟩ := hcycles i hi1
    have hsqrt_i : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hi1)
    set Ri := 16 * M * D / (εbar * Real.sqrt (i : ℝ))
    set Ni := max 2 ⌈Ri⌉₊
    have hNi2 : 2 ≤ Ni := le_max_left _ _
    have heq : 64 * lam i * M ^ 2 / εbar = Ri := by
      rw [hlam i hi1]; simp only [Ri]
      field_simp [ne_of_gt hM, ne_of_gt hεbar, ne_of_gt hsqrt_i]; ring
    have hNi_ge : 64 * lam i * M ^ 2 / εbar ≤ (Ni : ℝ) := by
      rw [heq]; exact (Nat.le_ceil Ri).trans (by exact_mod_cast le_max_right 2 ⌈Ri⌉₊)
    have hsuff := pbSpp_improved_inner_sufficiency hεbar hNi_ge
    have hgx_N := (pbSpp_improved_inner_gap_x_le ho (hr.h₂_y_ne_top (i - 1)) hrx hstx hNi2).trans
      hsuff
    have hgy_N := (pbSpp_improved_inner_gap_y_le ho (hr.h₁_x_ne_top (i - 1)) hry hsty hNi2).trans
      hsuff
    have hlx_le : lx i ≤ Ni := by
      by_contra hgt; push Not at hgt; exact not_lt_of_ge hgx_N (hmin_x Ni hNi2 hgt)
    have hly_le : ly i ≤ Ni := by
      by_contra hgt; push Not at hgt; exact not_lt_of_ge hgy_N (hmin_y Ni hNi2 hgt)
    have hNi_le : (Ni : ℝ) ≤ Ri + 2 := by
      have hceil_le : (⌈Ri⌉₊ : ℝ) ≤ Ri + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
      rw [show (Ni : ℝ) = max (2 : ℝ) (⌈Ri⌉₊ : ℝ) by simp only [Ni, Nat.cast_max, Nat.cast_ofNat]]
      exact max_le (by linarith [show 0 ≤ Ri by positivity]) (by linarith)
    exact ⟨(Nat.cast_le.mpr hlx_le).trans hNi_le, (Nat.cast_le.mpr hly_le).trans hNi_le⟩
  have hsum_of_bound : ∀ (seq : ℕ → ℕ),
      (∀ i ∈ Finset.Icc 1 K, (seq i : ℝ) ≤ 16 * M * D / (εbar * Real.sqrt (i : ℝ)) + 2) →
      ((∑ i ∈ Finset.Icc 1 K, seq i : ℕ) : ℝ) ≤ B := by
    intro seq hseq
    rw [Nat.cast_sum]
    have hterm_le : ∀ i ∈ Finset.Icc 1 K,
        (seq i : ℝ) ≤ (16 * M * D / εbar) * ((1 : ℝ) / Real.sqrt (i : ℝ)) + 2 := by
      intro i hi
      have hrew : 16 * M * D / (εbar * Real.sqrt (i : ℝ)) =
          (16 * M * D / εbar) * ((1 : ℝ) / Real.sqrt (i : ℝ)) := by ring
      linarith [hseq i hi]
    have hsum1 := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum1
    have hinv := mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le K)
      (by positivity : 0 ≤ 16 * M * D / εbar)
    have hinv_rew : 16 * M * D / εbar * (2 * Real.sqrt (K : ℝ)) =
        32 * M * D / εbar * Real.sqrt (K : ℝ) := by ring
    have hprod1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK_le)
      (by positivity : 0 ≤ 32 * M * D / εbar)
    linarith
  have hsum_x : ((∑ i ∈ Finset.Icc 1 K, lx i : ℕ) : ℝ) ≤ B :=
    hsum_of_bound lx fun i hi ↦ (hl_bound i hi).1
  have hsum_y : ((∑ i ∈ Finset.Icc 1 K, ly i : ℕ) : ℝ) ≤ B :=
    hsum_of_bound ly fun i hi ↦ (hl_bound i hi).2
  refine ⟨hr, (pbSpp_outer_complexity ho hr hlam (le_max_left _ _)).2 hK_ge,
    hl_bound, hsum_x, hsum_y, ?_⟩
  intro ha_ge
  set a := M * D / εbar
  have h64 : 64 * M ^ 2 * D ^ 2 / εbar ^ 2 = 64 * a ^ 2 := by simp only [a]; ring
  have hK_quad : 64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1 ≤ 65 * a ^ 2 := by rw [h64]; nlinarith
  have hsqrt_le : Real.sqrt (64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1) ≤ 129 / 16 * a :=
    (Real.sqrt_sq (by positivity : 0 ≤ 129 / 16 * a)) ▸ Real.sqrt_le_sqrt
      (by rw [h64]; nlinarith : 64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1 ≤ (129 / 16 * a) ^ 2)
  have hp1 : 32 * M * D / εbar * Real.sqrt (64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1) ≤ 258 * a ^ 2 := by
    rw [show 32 * M * D / εbar = 32 * a by simp only [a]; ring]
    nlinarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 32 * a)]
  have hsum_xy : ((∑ i ∈ Finset.Icc 1 K, (lx i + ly i) : ℕ) : ℝ) =
      ((∑ i ∈ Finset.Icc 1 K, lx i : ℕ) : ℝ) + ((∑ i ∈ Finset.Icc 1 K, ly i : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, Nat.cast_add]
  rw [hsum_xy, show 776 * (M ^ 2 * D ^ 2 / εbar ^ 2) = 776 * a ^ 2 by simp only [a]; ring]
  linarith

end OptimalSppComplexity

end Papers.arxiv_2412_00585
