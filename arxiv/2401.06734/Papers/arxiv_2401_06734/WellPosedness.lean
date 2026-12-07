module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal and Nandadulal Bairagi,
"On the stability of fractional order Leslie-Gower type model with non-monotone functional
response of intermediate predator", arXiv:2401.06734 (v2), https://arxiv.org/abs/2401.06734.
Original paper copyright (c) 2024 Shuvojit Mondal and Nandadulal Bairagi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_06734.Defs
public import PaperLib.Analysis.ODE.CaputoODE.Comparison
public import PaperLib.Analysis.ODE.CaputoODE.WellPosedness

import Papers.arxiv_2401_06734.CaputoInequalities
import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Well-Posedness, Positivity, Boundedness, and Dissipativity for the Fractional Leslie–Gower System

Formalizes Section 2 (`Well-posedness`) and Subsection 2.1 (`Existence and uniqueness`) of Mondal
and Bairagi (`arXiv:2401.06734v2`), together with exact resolutions of the source's technical
discrepancies, proved entirely under standard Lean axioms.

## Main declarations

- Section 2 lemmas & refutations: `paper_lemma1_mvt`, `paper_lemma1_mvt_of_contDiffOn`,
  `paper_lemma1_gamma_m_counterexample`, `paper_corollary1_monotonicity`,
  `paper_corollary1_not_monotone_counterexample`, `paper_lemma2_linear_comparison_on`,
  `paper_lemma2_linear_comparison_Ici`, `paper_lemma3_local_existence`,
  `paper_lemma4_timeChange_one`, `paper_lemma4_not_timeChange_half`,
  `paper_lemma5_uniqueness_Ici`, `paper_lemma5_compact_trapping`.
- Theorem 1: `Params.IsPositive.nonneg_zero_of_isSolOn`,
  `nonneg_one_of_isSolOn`, `nonneg_two_of_isSolOn` (plus strict positivity and zero-invariance),
  `mem_nonnegOctant_of_isSolOn`, `mem_nonnegOctant_of_isSolIci`, `mem_posOctant_of_isSolOn`,
  `mem_posOctant_of_isSolIci`, and `DimParams.IsPositive` lifts.
- Theorem 2: `Params.V₁`, `Params.V₂`, `prey_sub_one_le_of_isSolOn`,
  `prey_le_one_of_le_one_of_isSolIci`, `prey_gt_one_of_isSolIci`,
  `mem_trappingRegion_of_isSolIci`, `prey_limsup_le_one_of_isSolIci`,
  `V₁_bddAbove_and_limsup_le_of_isSolIci`, `V₂_bddAbove_and_limsup_le_of_isSolIci`, and
  `DimParams.IsPositive` lifts.
- Subsection 2.1: `Params.safeDomain`, `Params.lipschitzConst`,
  `Params.IsPositive.l1_dist_vectorField_le_on_nonnegBox`, `locallyLipschitzOn_vectorField`,
  `existsUnique_isSolOn_local`, `eqOn_isSolOn_of_mem_safeDomain`,
  `eqOn_isSolIci_of_mem_safeDomain`, `eqOn_isSolIci_of_mem_nonnegOctant`,
  `existsUnique_isSolIci_of_prey_V1_le`, `existsUnique_isSolIci_of_mem_trappingRegion`,
  `exists_sol_prey_gt_one_forever`, and
  `DimParams.IsPositive.existsUnique_isSolIci_of_mem_trappingRegion`.

## Source correspondence & errata

- Source: `Paper_6_Arxiv_January_24.tex` (`arXiv:2401.06734v2`,
  Section 2, lines 126–375).
- Errata resolved: $\Gamma(m)$ vs $\Gamma(m + 1)$ in Lemma 1
  (`paper_lemma1_gamma_m_counterexample`); anchor vs global monotonicity in Corollary 1
  (`paper_corollary1_not_monotone_counterexample`); $M$ vs $N$ in Lemma 3; invalid nonlinear
  time-change in Lemma 4 (`paper_lemma4_not_timeChange_half`); omitted completeness/trapping in
  Lemma 5 (`paper_lemma5_compact_trapping`); $x(t_1^+) < 0$ in Theorem 1; unconditional
  $x(t) \le 1$ for $x_0 > 1$ (`exists_sol_prey_gt_one_forever`); $E_m(-w) = e^{-w}$ and unproved
  anchor shifts in Steps (ii-b)–(ii-c); omitted pole avoidance ($y \ne -d, -r$) and misprints
  $x + a$, $r(z - z^2)$ in Subsection 2.1.
-/

public section

namespace Papers.arxiv_2401_06734

open Filter MeasureTheory PaperLib PaperLib.MeasureTheory Set
open scoped ContDiff NNReal Real Topology

/-! ### 1. Section 2 Literature Lemmas and Source-Refutation Specializations -/

/-- **Paper Lemma 1 (corrected denominator $\Gamma(m + 1)$)**: generalized fractional MVT. -/
theorem paper_lemma1_mvt {m a b t : ℝ} {f g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioc a b) (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hcap : ∀ s ∈ Ioo a b, HasCaputoDerivAt m a f (g s) s) :
    ∃ ξ ∈ Ioc a t, f t = f a + g ξ * (t - a) ^ m / Real.Gamma (m + 1) :=
  CaputoInequalities.caputo_mvt hm0 hm1 ht hf_cont hg_cont hcap

/-- **Paper Lemma 1 ($C^1$ form with corrected denominator $\Gamma(m + 1)$)**. -/
theorem paper_lemma1_mvt_of_contDiffOn {m a b t : ℝ} {f : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo a b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∃ ξ ∈ Ioc a t,
      f t = f a + caputoRegularizedDeriv m a f ξ * (t - a) ^ m / Real.Gamma (m + 1) :=
  CaputoInequalities.caputo_mvt_of_contDiffOn hm0 hm1 ht hf

/-- **Refutation of Lemma 1 with $1 / \Gamma(m)$** at $m = 1 / 2$,
$f = \mathrm{id}$. -/
theorem paper_lemma1_gamma_m_counterexample :
    ContDiffOn ℝ 1 (id : ℝ → ℝ) (Icc 0 1) ∧
      ¬ ∃ ξ ∈ Icc (0 : ℝ) 1,
        (1 : ℝ) = (0 : ℝ) +
          caputoRegularizedDeriv (1 / 2) 0 (id : ℝ → ℝ) ξ *
            (1 - 0) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) :=
  CaputoInequalities.caputo_mvt_gamma_m_counterexample

/-- **Paper Corollary 1 (repaired anchor sign comparison)** on $[a, b]$. -/
theorem paper_corollary1_monotonicity {m a b : ℝ} {f g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hcap : ∀ s ∈ Ioo a b, HasCaputoDerivAt m a f (g s) s) :
    ((∀ s ∈ Ioo a b, 0 ≤ g s) → ∀ t ∈ Icc a b, f a ≤ f t) ∧
      ((∀ s ∈ Ioo a b, g s ≤ 0) → ∀ t ∈ Icc a b, f t ≤ f a) :=
  CaputoInequalities.caputo_anchor_sign_comparison hm0 hm1 hf_cont hg_cont hcap

/-- **Refutation of Corollary 1 global monotonicity** at $m = 1 / 2$,
$f(t) = t - \frac{3}{4} t^2$. -/
theorem paper_corollary1_not_monotone_counterexample :
    let f : ℝ → ℝ := fun t ↦ t - (3 / 4 : ℝ) * t ^ 2
    ContDiffOn ℝ 1 f (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < caputoRegularizedDeriv (1 / 2) 0 f t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < caputoDeriv (1 / 2) 0 f t) ∧
      f 1 < f (2 / 3) ∧
      ¬ MonotoneOn f (Icc 0 1) :=
  CaputoInequalities.caputo_not_monotone_counterexample

/-- **Paper Lemma 2 (`\label{MVT_1}`, compact-interval form)**: upper affine Mittag-Leffler
bound. -/
theorem paper_lemma2_linear_comparison_on {m t₀ T lam μ : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : lam ≠ 0)
    (hu_cont : ContinuousOn u (Icc t₀ T)) (hF_cont : ContinuousOn F (Icc t₀ T))
    (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, F t ≤ -lam * u t + μ) :
    ∀ t ∈ Icc t₀ T,
      u t ≤ (u t₀ - μ / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) + μ / lam :=
  ODE.caputo_linear_le_mittagLeffler_on hm0 hm1 hlam hu_cont hF_cont hcap hineq

/-- **Paper Lemma 2 (`\label{MVT_1}`, global ray form)**: upper affine Mittag-Leffler bound. -/
theorem paper_lemma2_linear_comparison_Ici {m t₀ lam μ : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : lam ≠ 0)
    (hu_cont : ContinuousOn u (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hcap : ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioi t₀, F t ≤ -lam * u t + μ) :
    ∀ t ∈ Ici t₀,
      u t ≤ (u t₀ - μ / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) + μ / lam :=
  ODE.caputo_linear_le_mittagLeffler_Ici hm0 hm1 hlam hu_cont hF_cont hcap hineq

/-- **Paper Lemma 3 (`\label{IVP_1}`, corrected bound constant $N$ in $\gamma$)**: Peano
existence. -/
theorem paper_lemma3_local_existence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m t₀ a b N γ : ℝ} {F : ℝ → E → E} {x₀ : E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hb : 0 < b) (hN : 0 < N) (hγ : 0 < γ)
    (hγ_a : γ ≤ a) (hγ_b : γ ≤ (b * Real.Gamma (m + 1) / N) ^ (1 / m))
    (hF_cont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Icc t₀ (t₀ + a) ×ˢ Metric.closedBall x₀ b))
    (hF_bound : ∀ t ∈ Icc t₀ (t₀ + a), ∀ x ∈ Metric.closedBall x₀ b, ‖F t x‖ ≤ N) :
    ∃ x : ℝ → E, ODE.IsCaputoIVPSolOn m F t₀ (t₀ + γ) x₀ x ∧
      ∀ t ∈ Icc t₀ (t₀ + γ), x t ∈ Metric.closedBall x₀ b :=
  ODE.exists_isCaputoIVPSolOn_of_continuousOn hm0 hm1 hb hN hγ hγ_a hγ_b hF_cont hF_bound

/-- **Paper Lemma 4 (`\label{IVP_2}`, valid $m = 1$ specialization)**. -/
theorem paper_lemma4_timeChange_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} {x_star : ℝ → E}
    (hsol : ODE.IsCaputoIVPSolIci 1 (fun _ x ↦ f x) 0 x₀ x_star) :
    ODE.IsCaputoIVPSolIci 1 (fun _ x ↦ f x) 0 x₀ (fun t ↦ x_star (t / Real.Gamma 2)) :=
  ODE.isCaputoIVPSolIci_timeChange_of_eq_one hsol

/-- **Refutation of Lemma 4 for $m = 1 / 2$** and $f(x) = x$. -/
theorem paper_lemma4_not_timeChange_half {T : ℝ} (hT : 0 < T) :
    ¬ ODE.IsCaputoIVPSolOn (1 / 2) (fun _ y ↦ y) 0 T 1
        (fun t ↦ Real.exp (2 * Real.sqrt t / Real.sqrt Real.pi)) :=
  ODE.not_isCaputoIVPSolOn_timeChange_exp_half hT

/-- **Paper Lemma 5 (`\label{Uniqueness}`, uniqueness half)** on $[t_0, \infty)$. -/
theorem paper_lemma5_uniqueness_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m t₀ : ℝ} {U : Set E} {F : ℝ → E → E} {x₀ : E} {x y : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hF_cont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Ici t₀ ×ˢ U))
    (hF_lip : ∀ T > t₀, ∀ z ∈ U, ∃ r > 0, ∃ L : ℝ≥0, Metric.closedBall z r ⊆ U ∧
      ∀ t ∈ Icc t₀ T, LipschitzOnWith L (F t) (Metric.closedBall z r))
    (hx_sol : ODE.IsCaputoIVPSolIci m F t₀ x₀ x)
    (hy_sol : ODE.IsCaputoIVPSolIci m F t₀ x₀ y)
    (hx_maps : MapsTo x (Ici t₀) U) (hy_maps : MapsTo y (Ici t₀) U) :
    EqOn x y (Ici t₀) :=
  ODE.eqOn_of_isCaputoIVPSolIci_of_locallyLipschitzOn hm0 hm1 hF_cont hF_lip hx_sol hy_sol
    hx_maps hy_maps

/-- **Paper Lemma 5 (repaired global continuation under compact trapping)**. -/
theorem paper_lemma5_compact_trapping {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m t₀ : ℝ} {U K : Set E} {F : ℝ → E → E} {x₀ : E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hK_compact : IsCompact K) (hKU : K ⊆ U) (hx₀K : x₀ ∈ K)
    (hF_cont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Ici t₀ ×ˢ U))
    (hF_lip : ∀ T > t₀, ∀ z ∈ U, ∃ r > 0, ∃ L : ℝ≥0, Metric.closedBall z r ⊆ U ∧
      ∀ t ∈ Icc t₀ T, LipschitzOnWith L (F t) (Metric.closedBall z r))
    (htrap : ∀ T₁ > t₀, ∀ x : ℝ → E, ODE.IsCaputoIVPSolOn m F t₀ T₁ x₀ x →
      MapsTo x (Icc t₀ T₁) U → ∀ t ∈ Icc t₀ T₁, x t ∈ K) :
    ∃ x : ℝ → E, ODE.IsCaputoIVPSolIci m F t₀ x₀ x ∧ (∀ t ∈ Ici t₀, x t ∈ K) ∧
      ∀ y : ℝ → E, ODE.IsCaputoIVPSolIci m F t₀ x₀ y → MapsTo y (Ici t₀) U → EqOn x y (Ici t₀) :=
  ODE.existsUnique_isCaputoIVPSolIci_of_compact_trapping hm0 hm1 hK_compact hKU hx₀K hF_cont
    hF_lip htrap

/-! ### 2. Theorem 1: Nonnegativity, Strict Positivity, and Invariance -/

private lemma forall_Icc_zero_of_lt {T : ℝ} (hT : T < 0) (P : ℝ → Prop) : ∀ t ∈ Icc 0 T, P t :=
  fun _ ht ↦ absurd (ht.1.trans ht.2) hT.not_ge

private lemma Params.IsSolOn.continuousOn_coord {P : Params} {m T : ℝ} {u₀ : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} (hu : P.IsSolOn m T u₀ u) (i : Fin 3) :
    ContinuousOn (fun s ↦ u s i) (Icc 0 T) :=
  (continuous_apply i).comp_continuousOn hu.continuousOn

private lemma Params.IsSolOn.hasCaputoDerivAt_coord {P : Params} {m T : ℝ} {u₀ : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} (hm1 : m ≤ 1) (hu : P.IsSolOn m T u₀ u) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    HasCaputoDerivAt m 0 (fun s ↦ u s i) (P.vectorField (u t) i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp_hasCaputoDerivAt
    hm1 hu.continuousOn ht (hu.hasCaputoDerivAt ht)

private lemma Params.IsSolIci.continuousOn_coord {P : Params} {m : ℝ} {u₀ : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} (hu : P.IsSolIci m u₀ u) (i : Fin 3) :
    ContinuousOn (fun s ↦ u s i) (Ici 0) :=
  (continuous_apply i).comp_continuousOn hu.continuousOn

private lemma Params.IsSolIci.hasCaputoDerivAt_coord {P : Params} {m : ℝ} {u₀ : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} (hm1 : m ≤ 1) (hu : P.IsSolIci m u₀ u) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Ioi 0) :
    HasCaputoDerivAt m 0 (fun s ↦ u s i) (P.vectorField (u t) i) t :=
  Params.IsSolOn.hasCaputoDerivAt_coord hm1 (hu.isCaputoIVPSolOn (t + 1)) i ⟨ht, by linarith⟩

private lemma Params.IsPositive.prey_mul_form {P : Params} (hP : P.IsPositive)
    {m T : ℝ} {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ} (hm1 : m ≤ 1) (hu : P.IsSolOn m T u₀ u) :
    let g : ℝ → ℝ := fun s ↦ 1 - u s 0 - P.s * u s 1 / (u s 0 ^ 2 + P.a)
    ContinuousOn g (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasCaputoDerivAt m 0 (fun s ↦ u s 0) (u t 0 * g t) t := by
  intro g
  have h0 := hu.continuousOn_coord 0; have h1 := hu.continuousOn_coord 1
  refine ⟨(continuousOn_const.sub h0).sub (((continuousOn_const.mul h1).div
    ((h0.pow 2).add continuousOn_const)) fun _ _ ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) hP.a_pos).ne'), fun t ht ↦ ?_⟩
  have hcap := hu.hasCaputoDerivAt_coord hm1 0 ht
  have heq : P.vectorField (u t) 0 = u t 0 * g t := by
    simp only [Params.vectorField_apply_zero, g]; ring
  rwa [heq] at hcap

/-- Nonnegativity of prey density $x(t)$ on $[0, T]$ when $0 \le u_0(0)$. -/
theorem Params.IsPositive.nonneg_zero_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hx0 : 0 ≤ u₀ 0) :
    ∀ t ∈ Icc 0 T, 0 ≤ u t 0 := by
  rcases lt_or_ge T 0 with hT | hT
  · exact forall_Icc_zero_of_lt hT _
  · obtain ⟨hg, hc⟩ := hP.prey_mul_form hm1 hu
    exact ODE.caputo_nonneg_of_mul_form_on hm0 hm1 hT (hu.continuousOn_coord 0) hg hc
      (by simpa [hu.init] using hx0)

/-- Strict positivity of prey density $x(t)$ on $[0, T]$ when $0 < u_0(0)$. -/
theorem Params.IsPositive.pos_zero_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hx0 : 0 < u₀ 0) :
    ∀ t ∈ Icc 0 T, 0 < u t 0 :=
  let ⟨hg, hc⟩ := hP.prey_mul_form hm1 hu
  ODE.caputo_pos_of_mul_form_on hm0 hm1 (hu.continuousOn_coord 0) hg hc
    (by simpa [hu.init] using hx0)

/-- Boundary invariance of prey extinction $x(t) = 0$ on $[0, T]$ when $u_0(0) = 0$. -/
theorem Params.IsPositive.eq_zero_zero_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hx0 : u₀ 0 = 0) :
    ∀ t ∈ Icc 0 T, u t 0 = 0 := by
  rcases lt_or_ge T 0 with hT | hT
  · exact forall_Icc_zero_of_lt hT _
  · obtain ⟨hg, hc⟩ := hP.prey_mul_form hm1 hu
    exact ODE.caputo_eq_zero_of_mul_form_on hm0 hm1 hT (hu.continuousOn_coord 0) hg hc
      (by simpa [hu.init] using hx0)

private lemma Params.IsPositive.pred1_mul_form {P : Params} (hP : P.IsPositive)
    {m T : ℝ} {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ} (hm1 : m ≤ 1) (hu : P.IsSolOn m T u₀ u) :
    let U : Set ℝ := Ioi (-P.d / 2)
    let g : ℝ → ℝ := fun s ↦ P.c * u s 0 / (u s 0 ^ 2 + P.a) - P.b - u s 2 / (u s 1 + P.d)
    IsOpen U ∧ Ici (0 : ℝ) ⊆ U ∧ ContinuousOn g (Icc 0 T ∩ (fun s ↦ u s 1) ⁻¹' U) ∧
      ∀ t ∈ Ioo 0 T, u t 1 ∈ U → HasCaputoDerivAt m 0 (fun s ↦ u s 1) (u t 1 * g t) t := by
  intro U g
  have hd := hP.d_pos; have ha := hP.a_pos
  have hsub : Icc 0 T ∩ (fun s ↦ u s 1) ⁻¹' U ⊆ Icc 0 T := inter_subset_left
  have h0 := (hu.continuousOn_coord 0).mono hsub
  have h1 := (hu.continuousOn_coord 1).mono hsub
  refine ⟨isOpen_Ioi, fun y (hy : 0 ≤ y) ↦ by change -P.d / 2 < y; linarith,
    (((continuousOn_const.mul h0).div ((h0.pow 2).add continuousOn_const) fun _ _ ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg _) ha).ne').sub continuousOn_const).sub
      (((hu.continuousOn_coord 2).mono hsub).div (h1.add continuousOn_const) fun s hs ↦ by
        have hmem : -P.d / 2 < u s 1 := hs.2; linarith),
    fun t ht htU ↦ ?_⟩
  have hcap := hu.hasCaputoDerivAt_coord hm1 1 ht
  have hyd_ne : u t 1 + P.d ≠ 0 := by have hmem : -P.d / 2 < u t 1 := htU; linarith
  have heq : P.vectorField (u t) 1 = u t 1 * g t := by
    simp only [Params.vectorField_apply_one, g]; field_simp [hyd_ne]
  rwa [heq] at hcap

/-- Nonnegativity of intermediate predator density $y(t)$ on $[0, T]$ when $0 \le u_0(1)$. -/
theorem Params.IsPositive.nonneg_one_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hy0 : 0 ≤ u₀ 1) :
    ∀ t ∈ Icc 0 T, 0 ≤ u t 1 := by
  rcases lt_or_ge T 0 with hT | hT
  · exact forall_Icc_zero_of_lt hT _
  · obtain ⟨hUo, hUn, hg, hc⟩ := hP.pred1_mul_form hm1 hu
    exact ODE.caputo_nonneg_of_mul_form_nhds hm0 hm1 hT (hu.continuousOn_coord 1) hUo hUn hg hc
      (by simpa [hu.init] using hy0)

/-- Strict positivity of intermediate predator density $y(t)$ on $[0, T]$ when $0 < u_0(1)$. -/
theorem Params.IsPositive.pos_one_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hy0 : 0 < u₀ 1) :
    ∀ t ∈ Icc 0 T, 0 < u t 1 :=
  let ⟨_, hUn, hg, hc⟩ := hP.pred1_mul_form hm1 hu
  ODE.caputo_pos_of_mul_form_nhds hm0 hm1 (hu.continuousOn_coord 1) hUn hg hc
    (by simpa [hu.init] using hy0)

/-- Boundary invariance $y(t) = 0$ on $[0, T]$ when $u_0(1) = 0$. -/
theorem Params.IsPositive.eq_zero_one_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hy0 : u₀ 1 = 0) :
    ∀ t ∈ Icc 0 T, u t 1 = 0 := by
  rcases lt_or_ge T 0 with hT | hT
  · exact forall_Icc_zero_of_lt hT _
  · obtain ⟨hUo, hUn, hg, hc⟩ := hP.pred1_mul_form hm1 hu
    exact ODE.caputo_eq_zero_of_mul_form_nhds hm0 hm1 hT (hu.continuousOn_coord 1) hUo hUn hg hc
      (by simpa [hu.init] using hy0)

private lemma Params.IsPositive.pred2_mul_form {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hy0 : 0 ≤ u₀ 1) :
    let g : ℝ → ℝ := fun s ↦ u s 2 * (P.p - P.q / (u s 1 + P.r))
    ContinuousOn g (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasCaputoDerivAt m 0 (fun s ↦ u s 2) (u t 2 * g t) t := by
  intro g
  have hy_nn := hP.nonneg_one_of_isSolOn hm0 hm1 hu hy0
  refine ⟨(hu.continuousOn_coord 2).mul (continuousOn_const.sub (continuousOn_const.div
      ((hu.continuousOn_coord 1).add continuousOn_const) fun s hs ↦
        (add_pos_of_nonneg_of_pos (hy_nn s hs) hP.r_pos).ne')), fun t ht ↦ ?_⟩
  have hcap := hu.hasCaputoDerivAt_coord hm1 2 ht
  have heq : P.vectorField (u t) 2 = u t 2 * g t := by
    simp only [Params.vectorField_apply_two, g]; ring
  rwa [heq] at hcap

/-- Nonnegativity of top predator density $z(t)$ on $[0, T]$ when $0 \le u_0(1)$ and
$0 \le u_0(2)$. -/
theorem Params.IsPositive.nonneg_two_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hy0 : 0 ≤ u₀ 1) (hz0 : 0 ≤ u₀ 2) :
    ∀ t ∈ Icc 0 T, 0 ≤ u t 2 := by
  rcases lt_or_ge T 0 with hT | hT
  · exact forall_Icc_zero_of_lt hT _
  · obtain ⟨hg, hc⟩ := hP.pred2_mul_form hm0 hm1 hu hy0
    exact ODE.caputo_nonneg_of_mul_form_on hm0 hm1 hT (hu.continuousOn_coord 2) hg hc
      (by simpa [hu.init] using hz0)

/-- Strict positivity of top predator density $z(t)$ on $[0, T]$ when $0 \le u_0(1)$ and
$0 < u_0(2)$. -/
theorem Params.IsPositive.pos_two_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hy0 : 0 ≤ u₀ 1) (hz0 : 0 < u₀ 2) :
    ∀ t ∈ Icc 0 T, 0 < u t 2 :=
  let ⟨hg, hc⟩ := hP.pred2_mul_form hm0 hm1 hu hy0
  ODE.caputo_pos_of_mul_form_on hm0 hm1 (hu.continuousOn_coord 2) hg hc
    (by simpa [hu.init] using hz0)

/-- Boundary invariance $z(t) = 0$ on $[0, T]$ when $0 \le u_0(1)$ and $u_0(2) = 0$. -/
theorem Params.IsPositive.eq_zero_two_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hy0 : 0 ≤ u₀ 1) (hz0 : u₀ 2 = 0) :
    ∀ t ∈ Icc 0 T, u t 2 = 0 := by
  rcases lt_or_ge T 0 with hT | hT
  · exact forall_Icc_zero_of_lt hT _
  · obtain ⟨hg, hc⟩ := hP.pred2_mul_form hm0 hm1 hu hy0
    exact ODE.caputo_eq_zero_of_mul_form_on hm0 hm1 hT (hu.continuousOn_coord 2) hg hc
      (by simpa [hu.init] using hz0)

/-- **Theorem 1 (`\label{Nonnegativity}`, compact horizon)**: any solution starting in
$\mathbb{R}^3_+$ remains in $\mathbb{R}^3_+$ on $[0, T]$. -/
theorem Params.IsPositive.mem_nonnegOctant_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hu₀ : u₀ ∈ nonnegOctant) :
    ∀ t ∈ Icc 0 T, u t ∈ nonnegOctant := fun t ht ↦
  ⟨hP.nonneg_zero_of_isSolOn hm0 hm1 hu hu₀.1 t ht,
   hP.nonneg_one_of_isSolOn hm0 hm1 hu hu₀.2.1 t ht,
   hP.nonneg_two_of_isSolOn hm0 hm1 hu hu₀.2.1 hu₀.2.2 t ht⟩

/-- **Theorem 1 (`\label{Nonnegativity}`, global ray)**: any solution starting in $\mathbb{R}^3_+$
remains in $\mathbb{R}^3_+$ on $[0, \infty)$. -/
theorem Params.IsPositive.mem_nonnegOctant_of_isSolIci {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolIci m u₀ u) (hu₀ : u₀ ∈ nonnegOctant) :
    ∀ t ∈ Ici 0, u t ∈ nonnegOctant := fun t (ht : 0 ≤ t) ↦
  hP.mem_nonnegOctant_of_isSolOn hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀ t ⟨ht, by linarith⟩

/-- Forward invariance of $\mathrm{Int}(\mathbb{R}^3_+)$ on $[0, T]$. -/
theorem Params.IsPositive.mem_posOctant_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hu₀ : u₀ ∈ posOctant) :
    ∀ t ∈ Icc 0 T, u t ∈ posOctant := fun t ht ↦
  ⟨hP.pos_zero_of_isSolOn hm0 hm1 hu hu₀.1 t ht,
   hP.pos_one_of_isSolOn hm0 hm1 hu hu₀.2.1 t ht,
   hP.pos_two_of_isSolOn hm0 hm1 hu hu₀.2.1.le hu₀.2.2 t ht⟩

/-- Forward invariance of $\mathrm{Int}(\mathbb{R}^3_+)$ on $[0, \infty)$. -/
theorem Params.IsPositive.mem_posOctant_of_isSolIci {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolIci m u₀ u) (hu₀ : u₀ ∈ posOctant) :
    ∀ t ∈ Ici 0, u t ∈ posOctant := fun t (ht : 0 ≤ t) ↦
  hP.mem_posOctant_of_isSolOn hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀ t ⟨ht, by linarith⟩

/-- State rescaling preserves membership in `nonnegOctant`. -/
theorem DimParams.IsPositive.scaleState_mem_nonnegOctant_iff {D : DimParams} (hD : D.IsPositive)
    {u : Fin 3 → ℝ} : D.scaleState u ∈ nonnegOctant ↔ u ∈ nonnegOctant := by
  have ha₀ := hD.a₀_pos; have hb₀ := hD.b₀_pos; have hv₀ := hD.v₀_pos; have hv₂ := hD.v₂_pos
  simp only [mem_nonnegOctant_iff, DimParams.scaleState_apply_zero,
    DimParams.scaleState_apply_one, DimParams.scaleState_apply_two,
    mul_nonneg_iff_right_nonneg_of_pos (by positivity : 0 < D.a₀ / D.b₀),
    mul_nonneg_iff_right_nonneg_of_pos (by positivity : 0 < D.a₀ ^ 2 / (D.b₀ * D.v₀)),
    mul_nonneg_iff_right_nonneg_of_pos (by positivity : 0 < D.a₀ ^ 3 / (D.b₀ * D.v₀ * D.v₂))]

/-- State rescaling preserves membership in `posOctant`. -/
theorem DimParams.IsPositive.scaleState_mem_posOctant_iff {D : DimParams} (hD : D.IsPositive)
    {u : Fin 3 → ℝ} : D.scaleState u ∈ posOctant ↔ u ∈ posOctant := by
  have ha₀ := hD.a₀_pos; have hb₀ := hD.b₀_pos; have hv₀ := hD.v₀_pos; have hv₂ := hD.v₂_pos
  simp only [mem_posOctant_iff, DimParams.scaleState_apply_zero,
    DimParams.scaleState_apply_one, DimParams.scaleState_apply_two,
    mul_pos_iff_of_pos_left (by positivity : 0 < D.a₀ / D.b₀),
    mul_pos_iff_of_pos_left (by positivity : 0 < D.a₀ ^ 2 / (D.b₀ * D.v₀)),
    mul_pos_iff_of_pos_left (by positivity : 0 < D.a₀ ^ 3 / (D.b₀ * D.v₀ * D.v₂))]

private lemma DimParams.scaleState_unscaleState_comp {D : DimParams} (hD : D.IsPositive)
    {c : ℝ} (hc : c ≠ 0) (U : ℝ → Fin 3 → ℝ) (s : ℝ) :
    D.scaleState (D.unscaleState (U (c⁻¹ * (c * s)))) = U s := by
  rw [inv_mul_cancel_left₀ hc s, D.scaleState_unscaleState hD]

private lemma DimParams.IsSolOn.toParams {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {U₀ : Fin 3 → ℝ}
    {U : ℝ → Fin 3 → ℝ} (hU : D.IsSolOn m T U₀ U) :
    let c : ℝ := D.a₀ ^ (1 / m)
    D.scaleState (D.unscaleState U₀) = U₀ ∧
      (∀ s : ℝ, D.scaleState (D.unscaleState (U (c⁻¹ * (c * s)))) = U s) ∧
      D.toParams.IsSolOn m (c * T) (D.unscaleState U₀) (fun τ ↦ D.unscaleState (U (c⁻¹ * τ))) := by
  intro c
  have hc : 0 < c := Real.rpow_pos_of_pos hD.a₀_pos _
  have hsu₀ := D.scaleState_unscaleState hD U₀
  have hsu := D.scaleState_unscaleState_comp hD hc.ne' U
  refine ⟨hsu₀, hsu, (D.isSolOn_iff_toParams_isSolOn hD hd hm0 hm1).mp ?_⟩
  rwa [hsu₀, show (fun s ↦ D.scaleState (D.unscaleState (U (c⁻¹ * (D.a₀ ^ (1 / m) * s))))) = U from
    funext hsu]

private lemma DimParams.IsSolIci.toParams {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {U₀ : Fin 3 → ℝ}
    {U : ℝ → Fin 3 → ℝ} (hU : D.IsSolIci m U₀ U) :
    let c : ℝ := D.a₀ ^ (1 / m)
    D.scaleState (D.unscaleState U₀) = U₀ ∧
      (∀ s : ℝ, D.scaleState (D.unscaleState (U (c⁻¹ * (c * s)))) = U s) ∧
      D.toParams.IsSolIci m (D.unscaleState U₀) (fun τ ↦ D.unscaleState (U (c⁻¹ * τ))) := by
  intro c
  have hc : 0 < c := Real.rpow_pos_of_pos hD.a₀_pos _
  have hsu₀ := D.scaleState_unscaleState hD U₀
  have hsu := D.scaleState_unscaleState_comp hD hc.ne' U
  refine ⟨hsu₀, hsu, (D.isSolIci_iff_toParams_isSolIci hD hd hm0 hm1).mp ?_⟩
  rwa [hsu₀, show (fun s ↦ D.scaleState (D.unscaleState (U (c⁻¹ * (D.a₀ ^ (1 / m) * s))))) = U from
    funext hsu]

/-- **Theorem 1 (`\label{Nonnegativity}`, dimensional compact horizon)** when $d_0 = d_1$. -/
theorem DimParams.IsPositive.mem_nonnegOctant_of_isSolOn {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {U₀ : Fin 3 → ℝ}
    {U : ℝ → Fin 3 → ℝ} (hU : D.IsSolOn m T U₀ U) (hU₀ : U₀ ∈ nonnegOctant) :
    ∀ t ∈ Icc 0 T, U t ∈ nonnegOctant := by
  obtain ⟨hsu₀, hsu, hu_sol⟩ := DimParams.IsSolOn.toParams hD hd hm0 hm1 hU
  have hc : 0 < D.a₀ ^ (1 / m) := Real.rpow_pos_of_pos hD.a₀_pos _
  intro t ht
  rw [← hsu t, hD.scaleState_mem_nonnegOctant_iff]
  exact hD.toParams.mem_nonnegOctant_of_isSolOn hm0 hm1 hu_sol
    (hD.scaleState_mem_nonnegOctant_iff.mp (hsu₀.symm ▸ hU₀)) _
    ⟨mul_nonneg hc.le ht.1, mul_le_mul_of_nonneg_left ht.2 hc.le⟩

/-- **Theorem 1 (`\label{Nonnegativity}`, dimensional global ray)** when $d_0 = d_1$. -/
theorem DimParams.IsPositive.mem_nonnegOctant_of_isSolIci {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {U₀ : Fin 3 → ℝ}
    {U : ℝ → Fin 3 → ℝ} (hU : D.IsSolIci m U₀ U) (hU₀ : U₀ ∈ nonnegOctant) :
    ∀ t ∈ Ici 0, U t ∈ nonnegOctant := fun t (ht : 0 ≤ t) ↦
  hD.mem_nonnegOctant_of_isSolOn hd hm0 hm1 (hU.isCaputoIVPSolOn (t + 1)) hU₀ t ⟨ht, by linarith⟩

/-- Forward invariance of $\mathrm{Int}(\mathbb{R}^3_+)$ on $[0, T]$ for the dimensional system
when $d_0 = d_1$. -/
theorem DimParams.IsPositive.mem_posOctant_of_isSolOn {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {U₀ : Fin 3 → ℝ}
    {U : ℝ → Fin 3 → ℝ} (hU : D.IsSolOn m T U₀ U) (hU₀ : U₀ ∈ posOctant) :
    ∀ t ∈ Icc 0 T, U t ∈ posOctant := by
  obtain ⟨hsu₀, hsu, hu_sol⟩ := DimParams.IsSolOn.toParams hD hd hm0 hm1 hU
  have hc : 0 < D.a₀ ^ (1 / m) := Real.rpow_pos_of_pos hD.a₀_pos _
  intro t ht
  rw [← hsu t, hD.scaleState_mem_posOctant_iff]
  exact hD.toParams.mem_posOctant_of_isSolOn hm0 hm1 hu_sol
    (hD.scaleState_mem_posOctant_iff.mp (hsu₀.symm ▸ hU₀)) _
    ⟨mul_nonneg hc.le ht.1, mul_le_mul_of_nonneg_left ht.2 hc.le⟩

/-- Forward invariance of $\mathrm{Int}(\mathbb{R}^3_+)$ on $[0, \infty)$ for the dimensional system
when $d_0 = d_1$. -/
theorem DimParams.IsPositive.mem_posOctant_of_isSolIci {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {U₀ : Fin 3 → ℝ}
    {U : ℝ → Fin 3 → ℝ} (hU : D.IsSolIci m U₀ U) (hU₀ : U₀ ∈ posOctant) :
    ∀ t ∈ Ici 0, U t ∈ posOctant := fun t (ht : 0 ≤ t) ↦
  hD.mem_posOctant_of_isSolOn hd hm0 hm1 (hU.isCaputoIVPSolOn (t + 1)) hU₀ t ⟨ht, by linarith⟩

/-! ### 3. Theorem 2: Trapping Invariance, Boundedness, and Dissipativity -/

/-- Auxiliary linear Lyapunov function $V_1(u) = x + y / \beta$ for Step (i-b) of Theorem 2. -/
@[expose] noncomputable def Params.V₁ (P : Params) (u : Fin 3 → ℝ) : ℝ := u 0 + u 1 / P.β

lemma Params.V₁_def (P : Params) (u : Fin 3 → ℝ) : P.V₁ u = u 0 + u 1 / P.β := rfl

@[simp] theorem Params.V₁_apply (P : Params) (u : Fin 3 → ℝ) : P.V₁ u = u 0 + u 1 / P.β := rfl

/-- Auxiliary linear Lyapunov function $V_2(u) = x + y / \beta + \alpha z$ for Step (i-c) of
Theorem 2. -/
@[expose] noncomputable def Params.V₂ (P : Params) (u : Fin 3 → ℝ) : ℝ :=
  u 0 + u 1 / P.β + P.α * u 2

lemma Params.V₂_def (P : Params) (u : Fin 3 → ℝ) : P.V₂ u = u 0 + u 1 / P.β + P.α * u 2 := rfl

@[simp] theorem Params.V₂_apply (P : Params) (u : Fin 3 → ℝ) :
    P.V₂ u = u 0 + u 1 / P.β + P.α * u 2 := rfl

private lemma Params.IsPositive.continuousOn_vectorField_comp {P : Params} (hP : P.IsPositive)
    {s : Set ℝ} {u : ℝ → Fin 3 → ℝ} (hu : ContinuousOn u s)
    (hnn : ∀ t ∈ s, u t ∈ nonnegOctant) (i : Fin 3) :
    ContinuousOn (fun t ↦ P.vectorField (u t) i) s := by
  have hvf : ContinuousOn P.vectorField nonnegOctant := fun v hv ↦
    (P.contDiffAt_vectorField hP.a_pos (by linarith [hv.2.1, hP.d_pos])
      (by linarith [hv.2.1, hP.r_pos])).continuousAt.continuousWithinAt
  exact (continuous_apply i).comp_continuousOn (hvf.comp hu hnn)

private lemma Params.IsPositive.prey_ineq_on {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hu₀ : u₀ ∈ nonnegOctant) :
    ContinuousOn (fun s ↦ P.vectorField (u s) 0) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, P.vectorField (u t) 0 ≤ u t 0 * (1 - u t 0) := by
  have hnn := hP.mem_nonnegOctant_of_isSolOn hm0 hm1 hu hu₀
  refine ⟨hP.continuousOn_vectorField_comp hu.continuousOn hnn 0, fun t ht ↦ ?_⟩
  obtain ⟨hx, hy, _⟩ := hnn t (Ioo_subset_Icc_self ht); have hs := hP.s_pos; have ha := hP.a_pos
  have hterm : 0 ≤ P.s * u t 0 * u t 1 / (u t 0 ^ 2 + P.a) := by positivity
  simp only [Params.vectorField_apply_zero]; linarith

/-- **Step (i-a) / general prey Mittag-Leffler upper comparison on $[0, T]$**:
$x(t) - 1 \le (x_0 - 1) E_m(-t^m)$ on $[0, T]$ for any solution starting in $\mathbb{R}^3_+$. -/
theorem Params.IsPositive.prey_sub_one_le_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hu₀ : u₀ ∈ nonnegOctant) :
    ∀ t ∈ Icc 0 T, u t 0 - 1 ≤ (u₀ 0 - 1) * Real.mittagLefflerOne m (-t ^ m) := by
  obtain ⟨hF_cont, hineq⟩ := hP.prey_ineq_on hm0 hm1 hu hu₀
  have hlog := (ODE.caputo_logistic_le_mittagLeffler hm0 hm1 (hu.continuousOn_coord 0) hF_cont
    (fun t ht ↦ hu.hasCaputoDerivAt_coord hm1 0 ht) hineq).1
  intro t ht; have ht0 := hlog t ht; simp only [sub_zero, congrFun hu.init 0] at ht0; linarith

/-- **Step (i-a) / general prey Mittag-Leffler upper comparison on $[0, \infty)$**. -/
theorem Params.IsPositive.prey_sub_one_le_of_isSolIci {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolIci m u₀ u) (hu₀ : u₀ ∈ nonnegOctant) :
    ∀ t ∈ Ici 0, u t 0 - 1 ≤ (u₀ 0 - 1) * Real.mittagLefflerOne m (-t ^ m) := fun t (ht : 0 ≤ t) ↦
  hP.prey_sub_one_le_of_isSolOn hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀ t ⟨ht, by linarith⟩

/-- Forward invariance of $x(t) \le 1$ on $[0, T]$ when $u_0 \in \mathbb{R}^3_+$ and $u_0(0) \le 1$.
-/
theorem Params.IsPositive.prey_le_one_of_le_one_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hu₀ : u₀ ∈ nonnegOctant) (hx0 : u₀ 0 ≤ 1) :
    ∀ t ∈ Icc 0 T, u t 0 ≤ 1 := fun t ht ↦ by
  have h1 := hP.prey_sub_one_le_of_isSolOn hm0 hm1 hu hu₀ t ht
  have hneg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx0)
    (Real.mittagLefflerOne_pos_all hm0 hm1 (-t ^ m)).le
  linarith

/-- Forward invariance of $x(t) \le 1$ on $[0, \infty)$ when $u_0 \in \mathbb{R}^3_+$ and
$u_0(0) \le 1$. -/
theorem Params.IsPositive.prey_le_one_of_le_one_of_isSolIci {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolIci m u₀ u) (hu₀ : u₀ ∈ nonnegOctant) (hx0 : u₀ 0 ≤ 1) :
    ∀ t ∈ Ici 0, u t 0 ≤ 1 := fun t (ht : 0 ≤ t) ↦
  hP.prey_le_one_of_le_one_of_isSolOn hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀ hx0 t
    ⟨ht, by linarith⟩

/-- **Refutation of unconditional $x(t) \le 1$ in Step (i-a) on $[0, T]$** when $u_0(0) > 1$ and
$u_0(1) = u_0(2) = 0$. -/
theorem Params.IsPositive.prey_gt_one_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hx0 : 1 < u₀ 0) (hy0 : u₀ 1 = 0) (hz0 : u₀ 2 = 0) :
    ∀ t ∈ Icc 0 T, u t 1 = 0 ∧ u t 2 = 0 ∧ 1 < u t 0 ∧ u t ∉ P.trappingRegion := by
  have hy_zero := hP.eq_zero_one_of_isSolOn hm0 hm1 hu hy0
  have hz_zero := hP.eq_zero_two_of_isSolOn hm0 hm1 hu hy0.ge hz0
  have hw_pos : ∀ t ∈ Icc 0 T, 0 < u t 0 - 1 := ODE.caputo_pos_of_mul_form_on hm0 hm1
    ((hu.continuousOn_coord 0).sub continuousOn_const) (hu.continuousOn_coord 0).neg
    (fun t ht ↦ by
      have hsub := (hu.hasCaputoDerivAt_coord hm1 0 ht).sub hm1 (hu.continuousOn_coord 0)
        continuousOn_const ht (hasCaputoDerivAt_const m 0 1 t)
      have hval : P.vectorField (u t) 0 - 0 = (u t 0 - 1) * (-u t 0) := by
        simp only [Params.vectorField_apply_zero, hy_zero t (Ioo_subset_Icc_self ht), mul_zero,
          zero_div, sub_zero]; ring
      exact (hval ▸ hsub).congr_of_eqOn_Icc ht fun _ _ ↦ rfl)
    (by simpa [congrFun hu.init 0] using sub_pos.mpr hx0)
  intro t ht; have hgt := sub_pos.mp (hw_pos t ht)
  exact ⟨hy_zero t ht, hz_zero t ht, hgt, fun hmem ↦ hgt.not_ge hmem.2.1⟩

/-- **Refutation of unconditional $x(t) \le 1$ on $[0, \infty)$**. -/
theorem Params.IsPositive.prey_gt_one_of_isSolIci {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolIci m u₀ u) (hx0 : 1 < u₀ 0) (hy0 : u₀ 1 = 0) (hz0 : u₀ 2 = 0) :
    ∀ t ∈ Ici 0, u t 1 = 0 ∧ u t 2 = 0 ∧ 1 < u t 0 ∧ u t ∉ P.trappingRegion := fun t (ht : 0 ≤ t) ↦
  hP.prey_gt_one_of_isSolOn hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hx0 hy0 hz0 t ⟨ht, by linarith⟩

private lemma Params.IsPositive.V₁_caputo_on {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hu₀ : u₀ ∈ nonnegOctant) :
    let F₁ : ℝ → ℝ := fun s ↦ P.vectorField (u s) 0 + P.vectorField (u s) 1 / P.β
    ContinuousOn (fun s ↦ P.V₁ (u s)) (Icc 0 T) ∧ ContinuousOn F₁ (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasCaputoDerivAt m 0 (fun s ↦ P.V₁ (u s)) (F₁ t) t) ∧
      ∀ t ∈ Icc 0 T, F₁ t ≤ -P.b * P.V₁ (u t) + (P.b + 1 / 4) + P.b * (u t 0 - 1) := by
  intro F₁
  have hnn := hP.mem_nonnegOctant_of_isSolOn hm0 hm1 hu hu₀
  have h0 := hu.continuousOn_coord 0; have h1 := hu.continuousOn_coord 1
  have ha := hP.a_pos; have hd := hP.d_pos; have hβ := hP.β_pos
  refine ⟨h0.add (h1.div_const P.β),
    (hP.continuousOn_vectorField_comp hu.continuousOn hnn 0).add
      ((hP.continuousOn_vectorField_comp hu.continuousOn hnn 1).div_const P.β),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hadd := (hu.hasCaputoDerivAt_coord hm1 0 ht).add hm1 h0 (h1.const_smul P.β⁻¹) ht
      ((hu.hasCaputoDerivAt_coord hm1 1 ht).const_smul P.β⁻¹)
    have hval : P.vectorField (u t) 0 + P.β⁻¹ • P.vectorField (u t) 1 = F₁ t := by
      simp only [F₁, smul_eq_mul, div_eq_inv_mul]
    exact (hval ▸ hadd).congr_of_eqOn_Icc ht fun _ _ ↦ by
      simp only [Params.V₁_apply, div_eq_inv_mul]; rfl
  · obtain ⟨_, hy, hz⟩ := hnn t ht
    have hxa : u t 0 ^ 2 + P.a ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) ha).ne'
    have hid : F₁ t = -P.b * P.V₁ (u t) + (P.b + 1 / 4) + P.b * (u t 0 - 1) -
        (u t 0 - 1 / 2) ^ 2 - u t 1 * u t 2 / (u t 1 + P.d) / P.β := by
      dsimp only [F₁]
      simp only [Params.vectorField_apply_zero, Params.vectorField_apply_one, Params.V₁_apply,
        P.c_eq_β_mul_s hP.s_pos.ne']
      rw [show (P.β * P.s * u t 0 * u t 1 / (u t 0 ^ 2 + P.a) - P.b * u t 1 -
          u t 1 * u t 2 / (u t 1 + P.d)) / P.β = P.s * u t 0 * u t 1 / (u t 0 ^ 2 + P.a) -
          P.b * (u t 1 / P.β) - u t 1 * u t 2 / (u t 1 + P.d) / P.β by field_simp [hβ.ne', hxa]]
      ring
    have hsq : 0 ≤ (u t 0 - 1 / 2) ^ 2 := sq_nonneg _
    have hpred : 0 ≤ u t 1 * u t 2 / (u t 1 + P.d) / P.β := by positivity
    linarith

/-- **Step (i-b) Mittag-Leffler upper bound on $[0, T]$** when $u_0 \in \mathbb{R}^3_+$ and
$u_0(0) \le 1$. -/
theorem Params.IsPositive.V₁_le_of_prey_le_one_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hu₀ : u₀ ∈ nonnegOctant) (hx0 : u₀ 0 ≤ 1) :
    ∀ t ∈ Icc 0 T,
      P.V₁ (u t) ≤ (P.V₁ u₀ - (1 + 1 / (4 * P.b))) * Real.mittagLefflerOne m (-P.b * t ^ m) +
        (1 + 1 / (4 * P.b)) := by
  obtain ⟨hV₁_cont, hF_cont, hcap, hF_bd⟩ := hP.V₁_caputo_on hm0 hm1 hu hu₀
  have hx_le := hP.prey_le_one_of_le_one_of_isSolOn hm0 hm1 hu hu₀ hx0
  have hb := hP.b_pos
  have hcomp := ODE.caputo_linear_le_mittagLeffler_on (μ := P.b + 1 / 4) hm0 hm1 hb.ne'
    hV₁_cont hF_cont hcap fun t ht ↦ by
      have h1 := hF_bd t (Ioo_subset_Icc_self ht)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hb.le
        (sub_nonpos.mpr (hx_le t (Ioo_subset_Icc_self ht)))
      linarith
  intro t ht
  have hmu : (P.b + 1 / 4) / P.b = 1 + 1 / (4 * P.b) := by field_simp [hb.ne']
  simpa only [sub_zero, hmu, hu.init] using hcomp t ht

/-- **Step (i-b) Mittag-Leffler upper bound on $[0, \infty)$**. -/
theorem Params.IsPositive.V₁_le_of_prey_le_one_of_isSolIci {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolIci m u₀ u) (hu₀ : u₀ ∈ nonnegOctant) (hx0 : u₀ 0 ≤ 1) :
    ∀ t ∈ Ici 0,
      P.V₁ (u t) ≤ (P.V₁ u₀ - (1 + 1 / (4 * P.b))) * Real.mittagLefflerOne m (-P.b * t ^ m) +
        (1 + 1 / (4 * P.b)) := fun t (ht : 0 ≤ t) ↦
  hP.V₁_le_of_prey_le_one_of_isSolOn hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀ hx0 t
    ⟨ht, by linarith⟩

/-- Forward invariance of $x(t) + y(t) / \beta \le 1 + \frac{1}{4 b}$ on $[0, T]$. -/
theorem Params.IsPositive.V₁_le_of_isSolOn {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hu₀ : u₀ ∈ nonnegOctant) (hx0 : u₀ 0 ≤ 1)
    (hV1 : P.V₁ u₀ ≤ 1 + 1 / (4 * P.b)) :
    ∀ t ∈ Icc 0 T, P.V₁ (u t) ≤ 1 + 1 / (4 * P.b) := fun t ht ↦ by
  have hbd := hP.V₁_le_of_prey_le_one_of_isSolOn hm0 hm1 hu hu₀ hx0 t ht
  have hneg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hV1)
    (Real.mittagLefflerOne_pos_all hm0 hm1 (-P.b * t ^ m)).le
  linarith

/-- Forward invariance of $x(t) + y(t) / \beta \le 1 + \frac{1}{4 b}$ on $[0, \infty)$. -/
theorem Params.IsPositive.V₁_le_of_isSolIci {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolIci m u₀ u) (hu₀ : u₀ ∈ nonnegOctant) (hx0 : u₀ 0 ≤ 1)
    (hV1 : P.V₁ u₀ ≤ 1 + 1 / (4 * P.b)) :
    ∀ t ∈ Ici 0, P.V₁ (u t) ≤ 1 + 1 / (4 * P.b) := fun t (ht : 0 ≤ t) ↦
  hP.V₁_le_of_isSolOn hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀ hx0 hV1 t ⟨ht, by linarith⟩

private lemma Params.IsPositive.quad_z_bound {P : Params} (hP : P.IsPositive) {Y : ℝ}
    (hY0 : 0 ≤ Y) (hY : Y + P.r < P.q / P.p) {y z : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ Y) :
    P.α * P.b * z + P.α * (P.p - P.q / (y + P.r)) * z ^ 2 ≤
      P.α * P.b ^ 2 / (4 * (P.q / (Y + P.r) - P.p)) := by
  have hp := hP.p_pos; have hq := hP.q_pos; have hr := hP.r_pos; have hα := hP.α_pos
  have hYr : 0 < Y + P.r := by linarith
  set A : ℝ := P.q / (Y + P.r) - P.p
  have hA : 0 < A :=
    sub_pos.mpr ((lt_div_iff₀ hYr).mpr (by simpa [mul_comm] using (lt_div_iff₀ hp).mp hY))
  have hmono : P.q / (Y + P.r) ≤ P.q / (y + P.r) :=
    div_le_div_of_nonneg_left hq.le (by linarith) (by linarith)
  have hquad1 : P.α * (P.p - P.q / (y + P.r)) * z ^ 2 ≤ -P.α * A * z ^ 2 := by
    have hcoeff : P.p - P.q / (y + P.r) ≤ -A := by dsimp only [A]; linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hα.le) (sq_nonneg z)
    linarith
  have hsq : P.α * P.b ^ 2 / (4 * A) - (P.α * P.b * z - P.α * A * z ^ 2) =
      P.α * A * (z - P.b / (2 * A)) ^ 2 := by field_simp [hA.ne']; ring
  have hnn : 0 ≤ P.α * A * (z - P.b / (2 * A)) ^ 2 := by positivity
  linarith

private lemma Params.IsPositive.quad_z_bound_trapping {P : Params} (hP : P.IsPositive)
    (hcond : P.β + P.β / (4 * P.b) + P.r < P.q / P.p) :
    P.α * P.b ^ 2 / (4 * (P.q / (P.β + P.β / (4 * P.b) + P.r) - P.p)) = P.M := by
  have hb := hP.b_pos; have hβ := hP.β_pos; have hr := hP.r_pos
  set S : ℝ := P.β + P.β / (4 * P.b) + P.r
  have hS : S ≠ 0 := by dsimp only [S]; positivity
  have hsub : P.q - S * P.p ≠ 0 := (sub_pos.mpr ((lt_div_iff₀ hP.p_pos).mp hcond)).ne'
  rw [Params.α_def, Params.M_def]
  change (1 / (P.b ^ 2 * S)) * P.b ^ 2 / (4 * (P.q / S - P.p)) = 1 / (4 * (P.q - S * P.p))
  rw [show P.q / S - P.p = (P.q - S * P.p) / S by field_simp [hS]]
  field_simp [hb.ne', hS, hsub]

private lemma Params.IsPositive.V₂_caputo_on {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hu₀ : u₀ ∈ nonnegOctant) :
    let F₂ : ℝ → ℝ := fun s ↦
      P.vectorField (u s) 0 + P.vectorField (u s) 1 / P.β + P.α * P.vectorField (u s) 2
    ContinuousOn (fun s ↦ P.V₂ (u s)) (Icc 0 T) ∧ ContinuousOn F₂ (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasCaputoDerivAt m 0 (fun s ↦ P.V₂ (u s)) (F₂ t) t) ∧
      ∀ t ∈ Icc 0 T, F₂ t ≤ -P.b * P.V₂ (u t) + (P.b + 1 / 4) + P.b * (u t 0 - 1) +
        (P.α * P.b * u t 2 + P.α * (P.p - P.q / (u t 1 + P.r)) * u t 2 ^ 2) := by
  intro F₂
  obtain ⟨hV₁_cont, hF₁_cont, hcap₁, hbd₁⟩ := hP.V₁_caputo_on hm0 hm1 hu hu₀
  have hnn := hP.mem_nonnegOctant_of_isSolOn hm0 hm1 hu hu₀
  have h2 := hu.continuousOn_coord 2
  refine ⟨hV₁_cont.add (continuousOn_const.mul h2),
    hF₁_cont.add (continuousOn_const.mul (hP.continuousOn_vectorField_comp hu.continuousOn hnn 2)),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hadd := (hcap₁ t ht).add hm1 hV₁_cont (h2.const_smul P.α) ht
      ((hu.hasCaputoDerivAt_coord hm1 2 ht).const_smul P.α)
    have hval : (P.vectorField (u t) 0 + P.vectorField (u t) 1 / P.β) +
        P.α • P.vectorField (u t) 2 = F₂ t := by simp only [F₂, smul_eq_mul]
    exact (hval ▸ hadd).congr_of_eqOn_Icc ht fun _ _ ↦ rfl
  · have h1t := hbd₁ t ht
    have hvf2 : P.vectorField (u t) 2 = (P.p - P.q / (u t 1 + P.r)) * u t 2 ^ 2 := by
      simp only [Params.vectorField_apply_two]; ring
    dsimp only [F₂]; rw [show P.V₂ (u t) = P.V₁ (u t) + P.α * u t 2 from rfl, hvf2]; linarith

/-- **Step (i-c) Mittag-Leffler upper bound on $[0, T]$** under
$\beta + \frac{\beta}{4 b} + r < \frac{q}{p}$. -/
theorem Params.IsPositive.V₂_le_of_trapping_of_isSolOn {P : Params} (hP : P.IsPositive)
    (hcond : P.β + P.β / (4 * P.b) + P.r < P.q / P.p) {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ} (hu : P.IsSolOn m T u₀ u)
    (hu₀ : u₀ ∈ nonnegOctant) (hx0 : u₀ 0 ≤ 1) (hV1 : P.V₁ u₀ ≤ 1 + 1 / (4 * P.b)) :
    ∀ t ∈ Icc 0 T,
      P.V₂ (u t) ≤ (P.V₂ u₀ - (1 + 1 / (4 * P.b) + P.M / P.b)) *
          Real.mittagLefflerOne m (-P.b * t ^ m) + (1 + 1 / (4 * P.b) + P.M / P.b) := by
  obtain ⟨hV₂_cont, hF_cont, hcap, hF_bd⟩ := hP.V₂_caputo_on hm0 hm1 hu hu₀
  have hnn := hP.mem_nonnegOctant_of_isSolOn hm0 hm1 hu hu₀
  have hx_le := hP.prey_le_one_of_le_one_of_isSolOn hm0 hm1 hu hu₀ hx0
  have hV1_le := hP.V₁_le_of_isSolOn hm0 hm1 hu hu₀ hx0 hV1
  have hb := hP.b_pos; have hβ := hP.β_pos
  let Y : ℝ := P.β + P.β / (4 * P.b)
  have hcomp := ODE.caputo_linear_le_mittagLeffler_on (μ := P.b + 1 / 4 + P.M) hm0 hm1 hb.ne'
    hV₂_cont hF_cont hcap fun t ht ↦ by
      have htm := Ioo_subset_Icc_self ht; have hmem := hnn t htm
      have hy_le : u t 1 ≤ Y := by
        have hV := hV1_le t htm; simp only [Params.V₁_apply] at hV
        have h1 := (div_le_iff₀ hβ).mp (by linarith [hmem.1] : u t 1 / P.β ≤ 1 + 1 / (4 * P.b))
        linarith [show (1 + 1 / (4 * P.b)) * P.β = Y by dsimp only [Y]; ring]
      have hquad := (hP.quad_z_bound (by positivity) hcond hmem.2.1 hy_le (z := u t 2)).trans_eq
        (hP.quad_z_bound_trapping hcond)
      have hbx := mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr (hx_le t htm))
      linarith [hF_bd t htm]
  intro t ht
  have hmu : (P.b + 1 / 4 + P.M) / P.b = 1 + 1 / (4 * P.b) + P.M / P.b := by field_simp [hb.ne']
  simpa only [sub_zero, hmu, hu.init] using hcomp t ht

/-- **Step (i-c) Mittag-Leffler upper bound on $[0, \infty)$**. -/
theorem Params.IsPositive.V₂_le_of_trapping_of_isSolIci {P : Params} (hP : P.IsPositive)
    (hcond : P.β + P.β / (4 * P.b) + P.r < P.q / P.p) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ} (hu : P.IsSolIci m u₀ u)
    (hu₀ : u₀ ∈ nonnegOctant) (hx0 : u₀ 0 ≤ 1) (hV1 : P.V₁ u₀ ≤ 1 + 1 / (4 * P.b)) :
    ∀ t ∈ Ici 0,
      P.V₂ (u t) ≤ (P.V₂ u₀ - (1 + 1 / (4 * P.b) + P.M / P.b)) *
          Real.mittagLefflerOne m (-P.b * t ^ m) + (1 + 1 / (4 * P.b) + P.M / P.b) :=
  fun t (ht : 0 ≤ t) ↦
    hP.V₂_le_of_trapping_of_isSolOn hcond hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀ hx0 hV1 t
      ⟨ht, by linarith⟩

/-- **Theorem 2 Part `(i)` (`\label{cond_1}`, compact horizon)**: forward invariance of $\Omega$
on $[0, T]$. -/
theorem Params.IsPositive.mem_trappingRegion_of_isSolOn {P : Params} (hP : P.IsPositive)
    (hcond : P.β + P.β / (4 * P.b) + P.r < P.q / P.p) {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ} (hu : P.IsSolOn m T u₀ u)
    (hu₀ : u₀ ∈ P.trappingRegion) :
    ∀ t ∈ Icc 0 T, u t ∈ P.trappingRegion := by
  obtain ⟨hu₀_nn, hx0, hxy0, hxyz0⟩ := (Params.mem_trappingRegion_iff).mp hu₀
  have hV2 := hP.V₂_le_of_trapping_of_isSolOn hcond hm0 hm1 hu hu₀_nn hx0 hxy0
  intro t ht; have hV2t := hV2 t ht; simp only [Params.V₂_apply] at hV2t
  refine (Params.mem_trappingRegion_iff).mpr
    ⟨hP.mem_nonnegOctant_of_isSolOn hm0 hm1 hu hu₀_nn t ht,
     hP.prey_le_one_of_le_one_of_isSolOn hm0 hm1 hu hu₀_nn hx0 t ht,
     hP.V₁_le_of_isSolOn hm0 hm1 hu hu₀_nn hx0 hxy0 t ht, ?_⟩
  have hneg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxyz0)
    (Real.mittagLefflerOne_pos_all hm0 hm1 (-P.b * t ^ m)).le
  exact hV2t.trans (by linarith)

/-- **Theorem 2 Part `(i)` (`\label{cond_1}`, global ray)**: forward invariance of $\Omega$ on
$[0, \infty)$. -/
theorem Params.IsPositive.mem_trappingRegion_of_isSolIci {P : Params} (hP : P.IsPositive)
    (hcond : P.β + P.β / (4 * P.b) + P.r < P.q / P.p) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ} (hu : P.IsSolIci m u₀ u)
    (hu₀ : u₀ ∈ P.trappingRegion) :
    ∀ t ∈ Ici 0, u t ∈ P.trappingRegion := fun t (ht : 0 ≤ t) ↦
  hP.mem_trappingRegion_of_isSolOn hcond hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀ t
    ⟨ht, by linarith⟩

/-- **Theorem 2 Part `(ii)`, Step (ii-a)**: uniform upper bound and $\limsup_{t \to +\infty} x(t)
\le 1$ on $[0, \infty)$. -/
theorem Params.IsPositive.prey_limsup_le_one_of_isSolIci {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolIci m u₀ u) (hu₀ : u₀ ∈ nonnegOctant) :
    (∃ B : ℝ, ∀ t ∈ Ici 0, u t 0 ≤ B) ∧
      Filter.limsup (fun t ↦ u t 0) atTop ≤ 1 ∧
      ∀ δ > 0, ∀ᶠ t in atTop, u t 0 ≤ 1 + δ := by
  have hnn := hP.mem_nonnegOctant_of_isSolIci hm0 hm1 hu hu₀
  obtain ⟨_, hmax, hev⟩ := ODE.caputo_logistic_le_mittagLeffler_Ici hm0 hm1
    (hu.continuousOn_coord 0) (hP.continuousOn_vectorField_comp hu.continuousOn hnn 0)
    (fun t ht ↦ hu.hasCaputoDerivAt_coord hm1 0 ht) fun t ht ↦ by
      obtain ⟨hx, hy, _⟩ := hnn t ht.le; have hs := hP.s_pos; have ha := hP.a_pos
      have hterm : 0 ≤ P.s * u t 0 * u t 1 / (u t 0 ^ 2 + P.a) := by positivity
      simp only [Params.vectorField_apply_zero]; linarith
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun t ↦ u t 0) :=
    ⟨0, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hnn t ht).1⟩
  refine ⟨⟨max 1 (u 0 0), hmax⟩,
    le_of_forall_pos_le_add fun δ hδ ↦ limsup_le_of_le hbdd.isCoboundedUnder_le (hev δ hδ), hev⟩

/-- **Theorem 2 Part `(ii)`, Step (ii-b)**: uniform upper bound and
$\limsup_{t \to +\infty} V_1(u(t)) \le 1 + \frac{1}{4 b}$ on $[0, \infty)$. -/
theorem Params.IsPositive.V₁_bddAbove_and_limsup_le_of_isSolIci {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolIci m u₀ u) (hu₀ : u₀ ∈ nonnegOctant) :
    (∃ B : ℝ, ∀ t ∈ Ici 0, P.V₁ (u t) ≤ B) ∧
      Filter.limsup (fun t ↦ P.V₁ (u t)) atTop ≤ 1 + 1 / (4 * P.b) ∧
      ∀ δ > 0, ∀ᶠ t in atTop, P.V₁ (u t) ≤ 1 + 1 / (4 * P.b) + δ := by
  have hnn := hP.mem_nonnegOctant_of_isSolIci hm0 hm1 hu hu₀
  have hb := hP.b_pos; have hβ := hP.β_pos
  have hV₁_cont : ContinuousOn (fun s ↦ P.V₁ (u s)) (Ici 0) :=
    (hu.continuousOn_coord 0).add ((hu.continuousOn_coord 1).div_const P.β)
  let F₁ : ℝ → ℝ := fun s ↦ P.vectorField (u s) 0 + P.vectorField (u s) 1 / P.β
  have hF_cont : ContinuousOn F₁ (Ici 0) :=
    (hP.continuousOn_vectorField_comp hu.continuousOn hnn 0).add
      ((hP.continuousOn_vectorField_comp hu.continuousOn hnn 1).div_const P.β)
  have hcap : ∀ t ∈ Ioi (0 : ℝ), HasCaputoDerivAt m 0 (fun s ↦ P.V₁ (u s)) (F₁ t) t :=
    fun t ht ↦ (hP.V₁_caputo_on hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀).2.2.1 t ⟨ht, by linarith⟩
  have h_asy : ∀ ε > 0, ∀ᶠ t in atTop, F₁ t ≤ -P.b * P.V₁ (u t) + (P.b + 1 / 4) + ε := by
    intro ε hε
    obtain ⟨_, _, hx_ev⟩ := hP.prey_limsup_le_one_of_isSolIci hm0 hm1 hu hu₀
    filter_upwards [eventually_ge_atTop (0 : ℝ), hx_ev (ε / P.b) (div_pos hε hb)] with t ht hxt
    have hbd := (hP.V₁_caputo_on hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀).2.2.2 t
      ⟨ht, by linarith⟩
    have hbx := (mul_le_mul_of_nonneg_left (by linarith : u t 0 - 1 ≤ ε / P.b) hb.le).trans_eq
      (mul_div_cancel₀ ε hb.ne')
    linarith
  have hlow : ∀ t ∈ Ici (0 : ℝ), (0 : ℝ) ≤ P.V₁ (u t) := fun t ht ↦ by
    obtain ⟨hx, hy, _⟩ := hnn t ht; simp only [Params.V₁_apply]; positivity
  obtain ⟨hB, hlim⟩ := ODE.caputo_bddAbove_and_limsup_le_of_vanishing_forcing_of_bddBelow
    hm0 hm1 hb hV₁_cont hF_cont hlow hcap h_asy
  obtain ⟨_, hev⟩ := ODE.caputo_bddAbove_and_eventually_le_of_vanishing_forcing
    hm0 hm1 hb hV₁_cont hF_cont hcap h_asy
  have hmu : (P.b + 1 / 4) / P.b = 1 + 1 / (4 * P.b) := by field_simp [hb.ne']
  rw [hmu] at hlim hev; exact ⟨hB, hlim, hev⟩

/-- **Theorem 2 Part `(ii)`, Step (ii-c)**: uniform boundedness, dissipativity
$\limsup_{t \to +\infty} V_2(u(t)) \le 1 + \frac{1}{4 b} + \frac{M}{b}$, and eventual entry
into every $\varepsilon$-neighborhood of $\Omega$. -/
theorem Params.IsPositive.V₂_bddAbove_and_limsup_le_of_isSolIci {P : Params} (hP : P.IsPositive)
    (hcond : P.β + P.β / (4 * P.b) + P.r < P.q / P.p) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ} (hu : P.IsSolIci m u₀ u) (hu₀ : u₀ ∈ nonnegOctant) :
    (∃ B : ℝ, ∀ t ∈ Ici 0, u t ∈ nonnegOctant ∧ u t 0 ≤ B ∧ u t 1 ≤ B ∧ u t 2 ≤ B) ∧
      Filter.limsup (fun t ↦ P.V₂ (u t)) atTop ≤ 1 + 1 / (4 * P.b) + P.M / P.b ∧
      ∀ ε > 0, ∀ᶠ t in atTop, u t ∈ nonnegOctant ∧ u t 0 ≤ 1 + ε ∧
        u t 0 + u t 1 / P.β ≤ 1 + 1 / (4 * P.b) + ε ∧
        u t 0 + u t 1 / P.β + P.α * u t 2 ≤ 1 + 1 / (4 * P.b) + P.M / P.b + ε := by
  have hnn := hP.mem_nonnegOctant_of_isSolIci hm0 hm1 hu hu₀
  have hb := hP.b_pos; have hβ := hP.β_pos; have hα := hP.α_pos
  have hp := hP.p_pos; have hq := hP.q_pos; have hr := hP.r_pos
  have hV₂_cont : ContinuousOn (fun s ↦ P.V₂ (u s)) (Ici 0) :=
    ((hu.continuousOn_coord 0).add ((hu.continuousOn_coord 1).div_const P.β)).add
      (continuousOn_const.mul (hu.continuousOn_coord 2))
  let F₂ : ℝ → ℝ := fun s ↦
    P.vectorField (u s) 0 + P.vectorField (u s) 1 / P.β + P.α * P.vectorField (u s) 2
  have hF_cont : ContinuousOn F₂ (Ici 0) :=
    ((hP.continuousOn_vectorField_comp hu.continuousOn hnn 0).add
      ((hP.continuousOn_vectorField_comp hu.continuousOn hnn 1).div_const P.β)).add
      (continuousOn_const.mul (hP.continuousOn_vectorField_comp hu.continuousOn hnn 2))
  have hcap : ∀ t ∈ Ioi (0 : ℝ), HasCaputoDerivAt m 0 (fun s ↦ P.V₂ (u s)) (F₂ t) t :=
    fun t ht ↦ (hP.V₂_caputo_on hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀).2.2.1 t ⟨ht, by linarith⟩
  obtain ⟨_, _, hx_ev⟩ := hP.prey_limsup_le_one_of_isSolIci hm0 hm1 hu hu₀
  obtain ⟨_, _, hV1_ev⟩ := hP.V₁_bddAbove_and_limsup_le_of_isSolIci hm0 hm1 hu hu₀
  have h_asy : ∀ ε > 0, ∀ᶠ t in atTop, F₂ t ≤ -P.b * P.V₂ (u t) + (P.b + 1 / 4 + P.M) + ε := by
    intro ε hε
    let Y : ℝ → ℝ := fun δ ↦ P.β * (1 + 1 / (4 * P.b) + δ)
    let Φ : ℝ → ℝ := fun δ ↦ P.α * P.b ^ 2 / (4 * (P.q / (Y δ + P.r) - P.p))
    have hY_cont : Continuous Y := continuous_const.mul (continuous_const.add continuous_id)
    have hY0 : Y 0 = P.β + P.β / (4 * P.b) := by dsimp only [Y]; ring
    have hYr0 : 0 < Y 0 + P.r := by rw [hY0]; positivity
    have hA0 : 0 < P.q / (Y 0 + P.r) - P.p := by
      rw [hY0]
      exact sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < P.β + P.β / (4 * P.b) + P.r)).mpr
        (by simpa [mul_comm] using (lt_div_iff₀ hp).mp hcond))
    have hΦ_cont : ContinuousAt Φ 0 := ContinuousAt.div continuousAt_const
      (continuousAt_const.mul ((continuousAt_const.div (hY_cont.continuousAt.add
        continuousAt_const) hYr0.ne').sub continuousAt_const))
      (mul_ne_zero (by norm_num) hA0.ne')
    have hΦ0 : Φ 0 = P.M := by dsimp only [Φ]; rw [hY0]; exact hP.quad_z_bound_trapping hcond
    have hY_lt : Y 0 + P.r < P.q / P.p := by rw [hY0]; exact hcond
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp
      (((hY_cont.continuousAt.add continuousAt_const).eventually (Iio_mem_nhds hY_lt)).and
        (hΦ_cont.eventually (Iio_mem_nhds (by linarith [hΦ0] : Φ 0 < P.M + ε / 2))))
    let δ₀ : ℝ := ρ / 2; have hδ₀_pos : 0 < δ₀ := half_pos hρ_pos
    obtain ⟨hY_δ₀, hΦ_δ₀⟩ := hρ_ball (show dist δ₀ 0 < ρ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]; exact half_lt_self hρ_pos)
    filter_upwards [eventually_ge_atTop (0 : ℝ), hx_ev (ε / (2 * P.b)) (by positivity),
      hV1_ev δ₀ hδ₀_pos] with t ht hxt hV1t
    have hmem := hnn t ht
    have hbd := (hP.V₂_caputo_on hm0 hm1 (hu.isCaputoIVPSolOn (t + 1)) hu₀).2.2.2 t
      ⟨ht, by linarith⟩
    have hy_le : u t 1 ≤ Y δ₀ := by
      simp only [Params.V₁_apply] at hV1t
      have h1 := (div_le_iff₀ hβ).mp (by linarith [hmem.1] : u t 1 / P.β ≤ 1 + 1 / (4 * P.b) + δ₀)
      exact h1.trans_eq (by dsimp only [Y]; ring)
    have hquad := (hP.quad_z_bound (by dsimp only [Y]; positivity) hY_δ₀ hmem.2.1 hy_le
      (z := u t 2)).trans hΦ_δ₀.le
    have hbx : P.b * (u t 0 - 1) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith : u t 0 - 1 ≤ ε / (2 * P.b)) hb.le).trans_eq
        (by field_simp [hb.ne'])
    dsimp only [F₂] at hbd ⊢; linarith
  have hlow : ∀ t ∈ Ici (0 : ℝ), (0 : ℝ) ≤ P.V₂ (u t) := fun t ht ↦ by
    obtain ⟨hx, hy, hz⟩ := hnn t ht; simp only [Params.V₂_apply]; positivity
  obtain ⟨⟨B₂, hB₂⟩, hlim⟩ := ODE.caputo_bddAbove_and_limsup_le_of_vanishing_forcing_of_bddBelow
    hm0 hm1 hb hV₂_cont hF_cont hlow hcap h_asy
  obtain ⟨_, hev⟩ := ODE.caputo_bddAbove_and_eventually_le_of_vanishing_forcing
    hm0 hm1 hb hV₂_cont hF_cont hcap h_asy
  have hmu : (P.b + 1 / 4 + P.M) / P.b = 1 + 1 / (4 * P.b) + P.M / P.b := by field_simp [hb.ne']
  rw [hmu] at hlim hev
  refine ⟨⟨max B₂ (max (P.β * B₂) (B₂ / P.α)), fun t ht ↦ ?_⟩, hlim, fun ε hε ↦ ?_⟩
  · obtain ⟨hx, hy, hz⟩ := hnn t ht
    have hV2t := hB₂ t ht; simp only [Params.V₂_apply] at hV2t
    have hy_div := div_nonneg hy hβ.le; have hz_mul := mul_nonneg hα.le hz
    have hy_le : u t 1 ≤ P.β * B₂ := by
      have := (div_le_iff₀ hβ).mp (by linarith : u t 1 / P.β ≤ B₂); linarith
    have hz_le : u t 2 ≤ B₂ / P.α := (le_div_iff₀' hα).mpr (by linarith)
    exact ⟨⟨hx, hy, hz⟩, (by linarith : u t 0 ≤ B₂).trans (le_max_left _ _),
      hy_le.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hz_le.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ), hx_ev ε hε, hV1_ev ε hε, hev ε hε] with
      t ht hxt hV1t hV2t
    exact ⟨hnn t ht, hxt, hV1t, hV2t⟩

/-- **Theorem 2 Part `(i)` (dimensional compact horizon)** when $d_0 = d_1$ and
$\beta + \frac{\beta}{4 b} + r < \frac{q}{p}$. -/
theorem DimParams.IsPositive.mem_trappingRegion_of_isSolOn {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁)
    (hcond : D.toParams.β + D.toParams.β / (4 * D.toParams.b) + D.toParams.r <
      D.toParams.q / D.toParams.p)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {U₀ : Fin 3 → ℝ} {U : ℝ → Fin 3 → ℝ}
    (hU : D.IsSolOn m T U₀ U) (hU₀ : D.unscaleState U₀ ∈ D.toParams.trappingRegion) :
    ∀ t ∈ Icc 0 T, D.unscaleState (U t) ∈ D.toParams.trappingRegion := by
  obtain ⟨_, _, hu_sol⟩ := DimParams.IsSolOn.toParams hD hd hm0 hm1 hU
  have hc : 0 < D.a₀ ^ (1 / m) := Real.rpow_pos_of_pos hD.a₀_pos _
  intro t ht
  have hmem := hD.toParams.mem_trappingRegion_of_isSolOn hcond hm0 hm1 hu_sol hU₀ _
    ⟨mul_nonneg hc.le ht.1, mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  rwa [inv_mul_cancel_left₀ hc.ne' t] at hmem

/-- **Theorem 2 Part `(i)` (dimensional global ray)** when $d_0 = d_1$ and
$\beta + \frac{\beta}{4 b} + r < \frac{q}{p}$. -/
theorem DimParams.IsPositive.mem_trappingRegion_of_isSolIci {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁)
    (hcond : D.toParams.β + D.toParams.β / (4 * D.toParams.b) + D.toParams.r <
      D.toParams.q / D.toParams.p)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {U₀ : Fin 3 → ℝ} {U : ℝ → Fin 3 → ℝ}
    (hU : D.IsSolIci m U₀ U) (hU₀ : D.unscaleState U₀ ∈ D.toParams.trappingRegion) :
    ∀ t ∈ Ici 0, D.unscaleState (U t) ∈ D.toParams.trappingRegion := fun t (ht : 0 ≤ t) ↦
  hD.mem_trappingRegion_of_isSolOn hd hcond hm0 hm1 (hU.isCaputoIVPSolOn (t + 1)) hU₀ t
    ⟨ht, by linarith⟩

/-- **Theorem 2 Part `(ii)` (dimensional uniform boundedness on $[0, \infty)$)** when $d_0 = d_1$
and $\beta + \frac{\beta}{4 b} + r < \frac{q}{p}$. -/
theorem DimParams.IsPositive.uniformBounded_of_isSolIci {D : DimParams} (hD : D.IsPositive)
    (hd : D.d₀ = D.d₁)
    (hcond : D.toParams.β + D.toParams.β / (4 * D.toParams.b) + D.toParams.r <
      D.toParams.q / D.toParams.p)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {U₀ : Fin 3 → ℝ} {U : ℝ → Fin 3 → ℝ}
    (hU : D.IsSolIci m U₀ U) (hU₀ : U₀ ∈ nonnegOctant) :
    ∃ B : ℝ, ∀ t ∈ Ici 0, U t ∈ nonnegOctant ∧ U t 0 ≤ B ∧ U t 1 ≤ B ∧ U t 2 ≤ B := by
  obtain ⟨hsu₀, hsu, hu_sol⟩ := DimParams.IsSolIci.toParams hD hd hm0 hm1 hU
  have hc : 0 < D.a₀ ^ (1 / m) := Real.rpow_pos_of_pos hD.a₀_pos _
  obtain ⟨⟨B₀, hB₀⟩, _, _⟩ := hD.toParams.V₂_bddAbove_and_limsup_le_of_isSolIci hcond
    hm0 hm1 hu_sol (hD.scaleState_mem_nonnegOctant_iff.mp (hsu₀.symm ▸ hU₀))
  have ha₀ := hD.a₀_pos; have hb₀ := hD.b₀_pos; have hv₀ := hD.v₀_pos; have hv₂ := hD.v₂_pos
  let k₀ := D.a₀ / D.b₀; let k₁ := D.a₀ ^ 2 / (D.b₀ * D.v₀)
  let k₂ := D.a₀ ^ 3 / (D.b₀ * D.v₀ * D.v₂)
  refine ⟨max (k₀ * B₀) (max (k₁ * B₀) (k₂ * B₀)), fun t (ht : 0 ≤ t) ↦ ?_⟩
  have hmem := hB₀ (D.a₀ ^ (1 / m) * t) (mul_nonneg hc.le ht)
  rw [← hsu t]
  refine ⟨hD.scaleState_mem_nonnegOctant_iff.mpr hmem.1, ?_, ?_, ?_⟩
  · simpa only [DimParams.scaleState_apply_zero, k₀] using
      (mul_le_mul_of_nonneg_left hmem.2.1 (by positivity)).trans (le_max_left _ _)
  · simpa only [DimParams.scaleState_apply_one, k₁] using
      (mul_le_mul_of_nonneg_left hmem.2.2.1 (by positivity)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · simpa only [DimParams.scaleState_apply_two, k₂] using
      (mul_le_mul_of_nonneg_left hmem.2.2.2 (by positivity)).trans
        ((le_max_right _ _).trans (le_max_right _ _))

/-! ### 4. Subsection 2.1: Lipschitz Bound, Local & Global Well-Posedness -/

/-- Pole-avoiding open domain $\{u \in \mathbb{R}^3 \mid -\min(d, r) / 2 < u_1\}$ where
$u_1 + d > 0$ and $u_1 + r > 0$. -/
@[expose] def Params.safeDomain (P : Params) : Set (Fin 3 → ℝ) := {u | -min P.d P.r / 2 < u 1}

lemma Params.safeDomain_def (P : Params) : P.safeDomain = {u | -min P.d P.r / 2 < u 1} := rfl

@[simp, grind =] theorem Params.mem_safeDomain_iff {P : Params} {u : Fin 3 → ℝ} :
    u ∈ P.safeDomain ↔ -min P.d P.r / 2 < u 1 := Iff.rfl

theorem Params.isOpen_safeDomain (P : Params) : IsOpen P.safeDomain :=
  isOpen_lt continuous_const (continuous_apply 1)

theorem Params.IsPositive.nonnegOctant_subset_safeDomain {P : Params} (hP : P.IsPositive) :
    nonnegOctant ⊆ P.safeDomain := fun u hu ↦ by
  have hd := hP.d_pos; have hr := hP.r_pos; have hmin : 0 < min P.d P.r := lt_min hd hr
  rw [Params.mem_safeDomain_iff]; linarith [hu.2.1]

theorem Params.IsPositive.trappingRegion_subset_safeDomain {P : Params} (hP : P.IsPositive) :
    P.trappingRegion ⊆ P.safeDomain :=
  P.trappingRegion_subset_nonnegOctant.trans hP.nonnegOctant_subset_safeDomain

theorem Params.IsPositive.contDiffOn_vectorField_safeDomain {P : Params} (hP : P.IsPositive) :
    ContDiffOn ℝ 1 P.vectorField P.safeDomain := fun u hu ↦ by
  have hyd : u 1 + P.d ≠ 0 := by
    have := hP.d_pos; linarith [P.mem_safeDomain_iff.mp hu, min_le_left P.d P.r]
  have hyr : u 1 + P.r ≠ 0 := by
    have := hP.r_pos; linarith [P.mem_safeDomain_iff.mp hu, min_le_right P.d P.r]
  exact (P.contDiffAt_vectorField hP.a_pos hyd hyr).contDiffWithinAt

theorem Params.IsPositive.continuousOn_vectorField_safeDomain {P : Params} (hP : P.IsPositive) :
    ContinuousOn P.vectorField P.safeDomain :=
  hP.contDiffOn_vectorField_safeDomain.continuousOn

private lemma Params.IsPositive.continuousOn_snd_vectorField {P : Params} (hP : P.IsPositive)
    {s : Set ℝ} :
    ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) ↦ P.vectorField p.2) (s ×ˢ P.safeDomain) :=
  hP.continuousOn_vectorField_safeDomain.comp continuousOn_snd fun _ hp ↦ hp.2

/-- Explicit $\ell^1$-Lipschitz constant $L = \max(L_x, L_y, L_z)$ from Subsection 2.1 on
$\{u \in \mathbb{R}^3_+ \mid \forall i,\, u_i \le M_1\}$. -/
@[expose] noncomputable def Params.lipschitzConst (P : Params) (M₁ : ℝ) : ℝ :=
  max (1 + 2 * M₁ + M₁ * (P.s + P.c) / P.a + M₁ ^ 3 * (P.s + P.c) / P.a ^ 2)
    (max (M₁ * ((P.s + P.c) / P.a + 1 / P.d) + P.b +
        M₁ ^ 2 * (M₁ * (P.s + P.c) / P.a ^ 2 + P.q / P.r ^ 2))
      (M₁ * (2 * P.p + 1 / P.d + 2 * P.q / P.r) + M₁ ^ 2 * (1 / P.d ^ 2 + 2 * P.q / P.r ^ 2)))

lemma Params.lipschitzConst_def (P : Params) (M₁ : ℝ) :
    P.lipschitzConst M₁ =
      max (1 + 2 * M₁ + M₁ * (P.s + P.c) / P.a + M₁ ^ 3 * (P.s + P.c) / P.a ^ 2)
        (max (M₁ * ((P.s + P.c) / P.a + 1 / P.d) + P.b +
            M₁ ^ 2 * (M₁ * (P.s + P.c) / P.a ^ 2 + P.q / P.r ^ 2))
          (M₁ * (2 * P.p + 1 / P.d + 2 * P.q / P.r) +
            M₁ ^ 2 * (1 / P.d ^ 2 + 2 * P.q / P.r ^ 2))) := rfl

theorem Params.IsPositive.lipschitzConst_pos {P : Params} (hP : P.IsPositive) {M₁ : ℝ}
    (hM₁ : 0 ≤ M₁) : 0 < P.lipschitzConst M₁ := by
  have ha := hP.a_pos; have hc := hP.c_pos; have hs := hP.s_pos
  exact (by positivity :
    0 < 1 + 2 * M₁ + M₁ * (P.s + P.c) / P.a + M₁ ^ 3 * (P.s + P.c) / P.a ^ 2).trans_le
    (le_max_left _ _)

private lemma abs_div_le_of_bounds {a b c d : ℝ} (hc0 : 0 < c) (hcd : c ≤ d) (hnum : |a| ≤ b) :
    |a / d| ≤ b / c := by
  have hd0 : 0 < d := hc0.trans_le hcd
  rw [abs_div, abs_of_pos hd0]
  exact (div_le_div_of_nonneg_right hnum hd0.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg a).trans hnum) hc0 hcd)

private lemma abs_mul_sub_mul_le {M a b a' b' : ℝ} (hb0 : 0 ≤ b) (hbM : b ≤ M)
    (ha'0 : 0 ≤ a') (ha'M : a' ≤ M) :
    |a * b - a' * b'| ≤ M * |a - a'| + M * |b - b'| := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg ha'0]
  linarith [mul_le_mul_of_nonneg_right hbM (abs_nonneg (a - a')),
    mul_le_mul_of_nonneg_right ha'M (abs_nonneg (b - b'))]

private lemma hol4_diff_le {a M₁ x y x' y' : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : 0 ≤ x') (hxM : x ≤ M₁) (hyM : y ≤ M₁) (hx'M : x' ≤ M₁) :
    |x * y / (x ^ 2 + a) - x' * y' / (x' ^ 2 + a)| ≤
      (M₁ / a + M₁ ^ 3 / a ^ 2) * (|x - x'| + |y - y'|) := by
  have hM₁ : 0 ≤ M₁ := hx.trans hxM
  have heq : x * y / (x ^ 2 + a) - x' * y' / (x' ^ 2 + a) =
      (a * (x * y - x' * y') + x * x' * (x' * y - y' * x)) / ((x ^ 2 + a) * (x' ^ 2 + a)) := by
    field_simp [(by positivity : x ^ 2 + a ≠ 0), (by positivity : x' ^ 2 + a ≠ 0)]; ring
  have h1 : |a * (x * y - x' * y')| ≤ a * (M₁ * |x - x'| + M₁ * |y - y'|) := by
    rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left
      (abs_mul_sub_mul_le hy hyM hx' hx'M) ha.le
  have h2 : |x * x' * (x' * y - y' * x)| ≤ M₁ ^ 2 * (M₁ * |x - x'| + M₁ * |y - y'|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hx']
    have hsub : |x' * y - y' * x| ≤ M₁ * |x - x'| + M₁ * |y - y'| := by
      simpa only [mul_comm x y', abs_sub_comm x' x] using
        abs_mul_sub_mul_le (a := x') (b' := y') hy hyM hx hxM
    exact mul_le_mul (by nlinarith) hsub (abs_nonneg _) (by positivity)
  have hnum : |a * (x * y - x' * y') + x * x' * (x' * y - y' * x)| ≤
      (a * M₁ + M₁ ^ 3) * (|x - x'| + |y - y'|) :=
    (abs_add_le _ _).trans (by linarith [add_le_add h1 h2])
  rw [heq]; exact (abs_div_le_of_bounds (sq_pos_of_pos ha) (by nlinarith) hnum).trans_eq
    (by field_simp [ha.ne'])

private lemma hol2_diff_le {d M₁ y z y' z' : ℝ} (hd : 0 < d) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hy' : 0 ≤ y') (hyM : y ≤ M₁) (hzM : z ≤ M₁) (hy'M : y' ≤ M₁) :
    |y * z / (y + d) - y' * z' / (y' + d)| ≤
      (M₁ / d) * |y - y'| + (M₁ / d + M₁ ^ 2 / d ^ 2) * |z - z'| := by
  have heq : y * z / (y + d) - y' * z' / (y' + d) =
      (d * (y * z - y' * z') + y * y' * (z - z')) / ((y + d) * (y' + d)) := by
    field_simp [(by linarith : y + d ≠ 0), (by linarith : y' + d ≠ 0)]; ring
  have h1 : |d * (y * z - y' * z')| ≤ d * (M₁ * |y - y'| + M₁ * |z - z'|) := by
    rw [abs_mul, abs_of_pos hd]; exact mul_le_mul_of_nonneg_left
      (abs_mul_sub_mul_le hz hzM hy' hy'M) hd.le
  have h2 : |y * y' * (z - z')| ≤ M₁ ^ 2 * |z - z'| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg hy']
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  have hnum : |d * (y * z - y' * z') + y * y' * (z - z')| ≤
      d * M₁ * |y - y'| + (d * M₁ + M₁ ^ 2) * |z - z'| :=
    (abs_add_le _ _).trans (by linarith [add_le_add h1 h2])
  rw [heq]; exact (abs_div_le_of_bounds (sq_pos_of_pos hd) (by nlinarith) hnum).trans_eq
    (by field_simp [hd.ne'])

private lemma top_diff_le {r M₁ y z y' z' : ℝ} (hr : 0 < r) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hy' : 0 ≤ y') (hz' : 0 ≤ z') (hzM : z ≤ M₁) (hy'M : y' ≤ M₁) (hz'M : z' ≤ M₁) :
    |z ^ 2 / (y + r) - z' ^ 2 / (y' + r)| ≤
      (M₁ ^ 2 / r ^ 2) * |y - y'| + (2 * M₁ / r + 2 * M₁ ^ 2 / r ^ 2) * |z - z'| := by
  have hM₁ : 0 ≤ M₁ := hz.trans hzM
  have heq : z ^ 2 / (y + r) - z' ^ 2 / (y' + r) =
      (r * ((z + z') * (z - z')) + y' * ((z + z') * (z - z')) + z' ^ 2 * (y' - y)) /
        ((y + r) * (y' + r)) := by
    field_simp [(by linarith : y + r ≠ 0), (by linarith : y' + r ≠ 0)]; ring
  have hzsq : |(z + z') * (z - z')| ≤ 2 * M₁ * |z - z'| := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hz hz')]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h1 : |r * ((z + z') * (z - z'))| ≤ r * (2 * M₁ * |z - z'|) := by
    rw [abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left hzsq hr.le
  have h2 : |y' * ((z + z') * (z - z'))| ≤ M₁ * (2 * M₁ * |z - z'|) := by
    rw [abs_mul, abs_of_nonneg hy']; exact mul_le_mul hy'M hzsq (abs_nonneg _) hM₁
  have h3 : |z' ^ 2 * (y' - y)| ≤ M₁ ^ 2 * |y - y'| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  have hnum : |r * ((z + z') * (z - z')) + y' * ((z + z') * (z - z')) + z' ^ 2 * (y' - y)| ≤
      M₁ ^ 2 * |y - y'| + (r * (2 * M₁) + 2 * M₁ ^ 2) * |z - z'| :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq
      (by ring)
  rw [heq]; exact (abs_div_le_of_bounds (sq_pos_of_pos hr) (by nlinarith) hnum).trans_eq
    (by field_simp [hr.ne'])

/-- **Explicit coordinatewise $\ell^1$-Lipschitz bound**: on the nonnegative
box $\{u \in \mathbb{R}^3_+ \mid \forall i,\, u_i \le M_1\}$, `P.vectorField` satisfies
$\sum_{i=0}^2 |F_i(u) - F_i(v)| \le L(P, M_1) \sum_{i=0}^2 |u_i - v_i|$. -/
theorem Params.IsPositive.l1_dist_vectorField_le_on_nonnegBox {P : Params} (hP : P.IsPositive)
    {M₁ : ℝ} {u v : Fin 3 → ℝ} (hu : u ∈ nonnegOctant) (hv : v ∈ nonnegOctant)
    (huM : ∀ i, u i ≤ M₁) (hvM : ∀ i, v i ≤ M₁) :
    |P.vectorField u 0 - P.vectorField v 0| + |P.vectorField u 1 - P.vectorField v 1| +
        |P.vectorField u 2 - P.vectorField v 2| ≤
      P.lipschitzConst M₁ * (|u 0 - v 0| + |u 1 - v 1| + |u 2 - v 2|) := by
  obtain ⟨ux, uy, uz⟩ := hu; obtain ⟨vx, vy, vz⟩ := hv
  have hb := hP.b_pos; have hc := hP.c_pos; have hp := hP.p_pos
  have hq := hP.q_pos; have hs := hP.s_pos
  have hhol4 := hol4_diff_le (y' := v 1) hP.a_pos ux uy vx (huM 0) (huM 1) (hvM 0)
  have hhol2 := hol2_diff_le (z' := v 2) hP.d_pos uy uz vy (huM 1) (huM 2) (hvM 1)
  have htop := top_diff_le hP.r_pos uy uz vy vz (huM 2) (hvM 1) (hvM 2)
  have hF0 : |P.vectorField u 0 - P.vectorField v 0| ≤ (1 + 2 * M₁) * |u 0 - v 0| +
      P.s * ((M₁ / P.a + M₁ ^ 3 / P.a ^ 2) * (|u 0 - v 0| + |u 1 - v 1|)) := by
    rw [Params.vectorField_apply_zero, Params.vectorField_apply_zero,
      show u 0 * (1 - u 0) - P.s * u 0 * u 1 / (u 0 ^ 2 + P.a) -
          (v 0 * (1 - v 0) - P.s * v 0 * v 1 / (v 0 ^ 2 + P.a)) =
        ((u 0 - v 0) - (u 0 + v 0) * (u 0 - v 0)) -
          P.s * (u 0 * u 1 / (u 0 ^ 2 + P.a) - v 0 * v 1 / (v 0 ^ 2 + P.a)) by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (add_nonneg ux vx)]
      linarith [mul_le_mul_of_nonneg_right (by linarith [huM 0, hvM 0] : u 0 + v 0 ≤ 2 * M₁)
        (abs_nonneg (u 0 - v 0))]
    · rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left hhol4 hs.le
  have hF1 : |P.vectorField u 1 - P.vectorField v 1| ≤
      P.c * ((M₁ / P.a + M₁ ^ 3 / P.a ^ 2) * (|u 0 - v 0| + |u 1 - v 1|)) + P.b * |u 1 - v 1| +
        ((M₁ / P.d) * |u 1 - v 1| + (M₁ / P.d + M₁ ^ 2 / P.d ^ 2) * |u 2 - v 2|) := by
    rw [Params.vectorField_apply_one, Params.vectorField_apply_one,
      show P.c * u 0 * u 1 / (u 0 ^ 2 + P.a) - P.b * u 1 - u 1 * u 2 / (u 1 + P.d) -
          (P.c * v 0 * v 1 / (v 0 ^ 2 + P.a) - P.b * v 1 - v 1 * v 2 / (v 1 + P.d)) =
        (P.c * (u 0 * u 1 / (u 0 ^ 2 + P.a) - v 0 * v 1 / (v 0 ^ 2 + P.a)) - P.b * (u 1 - v 1)) -
          (u 1 * u 2 / (u 1 + P.d) - v 1 * v 2 / (v 1 + P.d)) by ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) hhol2)
    · rw [abs_mul, abs_of_pos hc]; exact mul_le_mul_of_nonneg_left hhol4 hc.le
    · rw [abs_mul, abs_of_pos hb]
  have hF2 : |P.vectorField u 2 - P.vectorField v 2| ≤ P.p * (2 * M₁ * |u 2 - v 2|) +
      P.q * ((M₁ ^ 2 / P.r ^ 2) * |u 1 - v 1| +
        (2 * M₁ / P.r + 2 * M₁ ^ 2 / P.r ^ 2) * |u 2 - v 2|) := by
    rw [Params.vectorField_apply_two, Params.vectorField_apply_two,
      show P.p * u 2 ^ 2 - P.q * u 2 ^ 2 / (u 1 + P.r) -
          (P.p * v 2 ^ 2 - P.q * v 2 ^ 2 / (v 1 + P.r)) =
        P.p * ((u 2 + v 2) * (u 2 - v 2)) -
          P.q * (u 2 ^ 2 / (u 1 + P.r) - v 2 ^ 2 / (v 1 + P.r)) by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hp, abs_mul, abs_of_nonneg (add_nonneg uz vz)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith [huM 2, hvM 2]) (abs_nonneg _)) hp.le
    · rw [abs_mul, abs_of_pos hq]; exact mul_le_mul_of_nonneg_left htop hq.le
  set Lx := 1 + 2 * M₁ + M₁ * (P.s + P.c) / P.a + M₁ ^ 3 * (P.s + P.c) / P.a ^ 2
  set Ly := M₁ * ((P.s + P.c) / P.a + 1 / P.d) + P.b +
    M₁ ^ 2 * (M₁ * (P.s + P.c) / P.a ^ 2 + P.q / P.r ^ 2)
  set Lz := M₁ * (2 * P.p + 1 / P.d + 2 * P.q / P.r) + M₁ ^ 2 * (1 / P.d ^ 2 + 2 * P.q / P.r ^ 2)
  have hLx : Lx ≤ P.lipschitzConst M₁ := le_max_left _ _
  have hLy : Ly ≤ P.lipschitzConst M₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hLz : Lz ≤ P.lipschitzConst M₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hsum := ((add_le_add (add_le_add hF0 hF1) hF2).trans_eq (by ring :
    _ = Lx * |u 0 - v 0| + Ly * |u 1 - v 1| + Lz * |u 2 - v 2|))
  exact hsum.trans (by
    nlinarith [abs_nonneg (u 0 - v 0), abs_nonneg (u 1 - v 1), abs_nonneg (u 2 - v 2)])

/-- Local Lipschitz regularity of `P.vectorField` on closed balls inside `P.safeDomain`. -/
theorem Params.IsPositive.locallyLipschitzOn_vectorField {P : Params} (hP : P.IsPositive) :
    ∀ z ∈ P.safeDomain, ∃ r > 0, ∃ L : ℝ≥0, Metric.closedBall z r ⊆ P.safeDomain ∧
      LipschitzOnWith L P.vectorField (Metric.closedBall z r) := by
  intro z hz
  have hcd := (hP.contDiffOn_vectorField_safeDomain.contDiffAt
    (P.isOpen_safeDomain.mem_nhds hz)).of_le le_rfl
  set L : ℝ≥0 := ‖fderiv ℝ P.vectorField z‖₊ + 1
  obtain ⟨t, ht_nhds, hlip_t⟩ := hcd.exists_lipschitzOnWith_of_nnNorm_lt L (lt_add_one _)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ht_nhds (P.isOpen_safeDomain.mem_nhds hz))
  refine ⟨ε / 2, half_pos hε, L,
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans inter_subset_right),
    hlip_t.mono
      ((Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans inter_subset_left))⟩

private lemma Params.IsPositive.locallyLipschitzOn_snd_vectorField {P : Params} (hP : P.IsPositive)
    {s : Set ℝ} (z : Fin 3 → ℝ) (hz : z ∈ P.safeDomain) :
    ∃ r > 0, ∃ L : ℝ≥0, Metric.closedBall z r ⊆ P.safeDomain ∧
      ∀ _ ∈ s, LipschitzOnWith L P.vectorField (Metric.closedBall z r) :=
  let ⟨r, hr, L, hball, hlip⟩ := hP.locallyLipschitzOn_vectorField z hz
  ⟨r, hr, L, hball, fun _ _ ↦ hlip⟩

/-- Uniqueness of solutions on $[0, T]$ staying in `P.safeDomain`. -/
theorem Params.IsPositive.eqOn_isSolOn_of_mem_safeDomain {P : Params} (hP : P.IsPositive)
    {m T : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u v : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolOn m T u₀ u) (hv : P.IsSolOn m T u₀ v)
    (hu_safe : MapsTo u (Icc 0 T) P.safeDomain) (hv_safe : MapsTo v (Icc 0 T) P.safeDomain) :
    EqOn u v (Icc 0 T) :=
  ODE.eqOn_of_isCaputoIVPSolOn_of_locallyLipschitzOn hm0 hm1 hP.continuousOn_snd_vectorField
    (hP.locallyLipschitzOn_snd_vectorField) hu hv hu_safe hv_safe

/-- Uniqueness of global solutions on $[0, \infty)$ staying in `P.safeDomain`. -/
theorem Params.IsPositive.eqOn_isSolIci_of_mem_safeDomain {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} {u v : ℝ → Fin 3 → ℝ}
    (hu : P.IsSolIci m u₀ u) (hv : P.IsSolIci m u₀ v)
    (hu_safe : MapsTo u (Ici 0) P.safeDomain) (hv_safe : MapsTo v (Ici 0) P.safeDomain) :
    EqOn u v (Ici 0) :=
  ODE.eqOn_of_isCaputoIVPSolIci_of_locallyLipschitzOn hm0 hm1 hP.continuousOn_snd_vectorField
    (fun _ _ ↦ hP.locallyLipschitzOn_snd_vectorField) hu hv hu_safe hv_safe

/-- Uniqueness of any two global solutions starting in $\mathbb{R}^3_+$. -/
theorem Params.IsPositive.eqOn_isSolIci_of_mem_nonnegOctant {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ nonnegOctant)
    {u v : ℝ → Fin 3 → ℝ} (hu : P.IsSolIci m u₀ u) (hv : P.IsSolIci m u₀ v) :
    EqOn u v (Ici 0) :=
  hP.eqOn_isSolIci_of_mem_safeDomain hm0 hm1 hu hv
    (fun t ht ↦ hP.nonnegOctant_subset_safeDomain
      (hP.mem_nonnegOctant_of_isSolIci hm0 hm1 hu hu₀ t ht))
    (fun t ht ↦ hP.nonnegOctant_subset_safeDomain
      (hP.mem_nonnegOctant_of_isSolIci hm0 hm1 hv hu₀ t ht))

private lemma rpow_one_div_rpow {x m : ℝ} (hx : 0 ≤ x) (hm : m ≠ 0) :
    (x ^ (1 / m)) ^ m = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hm, Real.rpow_one]

/-- **Local existence and uniqueness**: for any $u_0 \in \mathrm{safeDomain}$,
there exists $\delta > 0$ such that the dimensionless Caputo IVP has a unique solution on
$[0, \delta]$ staying in `P.safeDomain`. -/
theorem Params.IsPositive.existsUnique_isSolOn_local {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ P.safeDomain) :
    ∃ δ > 0, ∃ r > 0, Metric.closedBall u₀ r ⊆ P.safeDomain ∧
      ∃ u : ℝ → Fin 3 → ℝ, P.IsSolOn m δ u₀ u ∧
        (∀ t ∈ Icc 0 δ, u t ∈ Metric.closedBall u₀ r) ∧
        ∀ v : ℝ → Fin 3 → ℝ, P.IsSolOn m δ u₀ v → MapsTo v (Icc 0 δ) P.safeDomain →
          EqOn u v (Icc 0 δ) := by
  obtain ⟨r, hr, L, hball, hlip⟩ := hP.locallyLipschitzOn_vectorField u₀ hu₀
  obtain ⟨B, hB⟩ := (isCompact_closedBall u₀ r).exists_bound_of_continuousOn
    (hP.continuousOn_vectorField_safeDomain.mono hball)
  let N : ℝ := max 1 B
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  let δ₁ := (r * Real.Gamma (m + 1) / N) ^ (1 / m)
  let δ₂ := (Real.Gamma (m + 1) / (2 * ((L : ℝ) + 1))) ^ (1 / m)
  let δ := min 1 (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min zero_lt_one
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
  have hδ_b : N * δ ^ m / Real.Gamma (m + 1) ≤ r := by
    have h1 := Real.rpow_le_rpow hδ.le ((min_le_right _ _).trans (min_le_left _ _)) hm0.le
    calc N * δ ^ m / Real.Gamma (m + 1) ≤ N * δ₁ ^ m / Real.Gamma (m + 1) := by gcongr
      _ = N * (r * Real.Gamma (m + 1) / N) / Real.Gamma (m + 1) := by
          rw [rpow_one_div_rpow (by positivity) hm0.ne']
      _ = r := by field_simp [hN.ne', hG1.ne']
  have hδ_L : (L : ℝ) * δ ^ m / Real.Gamma (m + 1) ≤ 1 / 2 := by
    have h1 := Real.rpow_le_rpow hδ.le ((min_le_right _ _).trans (min_le_right _ _)) hm0.le
    calc (L : ℝ) * δ ^ m / Real.Gamma (m + 1) ≤ ((L : ℝ) + 1) * δ₂ ^ m / Real.Gamma (m + 1) := by
          gcongr; linarith
      _ = ((L : ℝ) + 1) * (Real.Gamma (m + 1) / (2 * ((L : ℝ) + 1))) / Real.Gamma (m + 1) := by
          rw [rpow_one_div_rpow (by positivity) hm0.ne']
      _ = 1 / 2 := by field_simp [hG1.ne']
  obtain ⟨u, hu_sol, hu_ball, _⟩ := ODE.existsUnique_isCaputoIVPSolOn_of_lipschitzOn
    (t₀ := 0) (a := 1) (b := r) (N := N) (δ := δ) (L := L)
    hm0 hm1 hr hN hδ (min_le_left _ _) hδ_b hδ_L
    (hP.continuousOn_snd_vectorField.mono (prod_mono Subset.rfl hball))
    (fun _ _ x hx ↦ (hB x hx).trans (le_max_right _ _)) (fun _ _ ↦ hlip)
  rw [zero_add] at hu_sol hu_ball
  exact ⟨δ, hδ, r, hr, hball, u, hu_sol, hu_ball, fun v hv hv_safe ↦
    hP.eqOn_isSolOn_of_mem_safeDomain hm0 hm1 hu_sol hv (fun t ht ↦ hball (hu_ball t ht)) hv_safe⟩

private lemma isCompact_of_isClosed_subset_fin3_box {K : Set (Fin 3 → ℝ)} (B : Fin 3 → ℝ)
    (hK : IsClosed K) (hsub : ∀ u ∈ K, ∀ i, u i ∈ Icc 0 (B i)) : IsCompact K :=
  IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun i : Fin 3 ↦ isCompact_Icc (a := 0) (b := B i)) hK
    fun u hu ↦ fun i _ ↦ hsub u hu i

/-- **Global existence and uniqueness on $[0, \infty)$ for $x_0 \le 1$ and
$V_1(u_0) \le 1 + \frac{1}{4 b}$** (arbitrary $u_0(2) \ge 0$). -/
theorem Params.IsPositive.existsUnique_isSolIci_of_prey_V1_le {P : Params} (hP : P.IsPositive)
    (hcond : P.β + P.β / (4 * P.b) + P.r < P.q / P.p) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ nonnegOctant) (hx0 : u₀ 0 ≤ 1)
    (hV1 : P.V₁ u₀ ≤ 1 + 1 / (4 * P.b)) :
    ∃ u : ℝ → Fin 3 → ℝ, P.IsSolIci m u₀ u ∧ (∀ t ∈ Ici 0, u t ∈ nonnegOctant) ∧
      (∀ t ∈ Ici 0, u t 0 ≤ 1 ∧ P.V₁ (u t) ≤ 1 + 1 / (4 * P.b) ∧
        P.V₂ (u t) ≤ max (P.V₂ u₀) (1 + 1 / (4 * P.b) + P.M / P.b)) ∧
      ∀ v : ℝ → Fin 3 → ℝ, P.IsSolIci m u₀ v → EqOn u v (Ici 0) := by
  let B₂ := max (P.V₂ u₀) (1 + 1 / (4 * P.b) + P.M / P.b)
  let K : Set (Fin 3 → ℝ) :=
    {u | u ∈ nonnegOctant ∧ u 0 ≤ 1 ∧ P.V₁ u ≤ 1 + 1 / (4 * P.b) ∧ P.V₂ u ≤ B₂}
  have hc0 : Continuous fun u : Fin 3 → ℝ ↦ u 0 := continuous_apply 0
  have hc1 : Continuous fun u : Fin 3 → ℝ ↦ u 1 := continuous_apply 1
  have hc2 : Continuous fun u : Fin 3 → ℝ ↦ u 2 := continuous_apply 2
  have hK_compact : IsCompact K := isCompact_of_isClosed_subset_fin3_box
    ![1, P.β + P.β / (4 * P.b), max 0 (B₂ / P.α)]
    (isClosed_nonnegOctant.inter <| (isClosed_le hc0 continuous_const).inter <|
      (isClosed_le (hc0.add (hc1.div_const P.β)) continuous_const).inter
        (isClosed_le ((hc0.add (hc1.div_const P.β)).add (continuous_const.mul hc2))
          continuous_const))
    fun u ⟨⟨hu0, hu1, hu2⟩, hx1, hxy, hxyz⟩ ↦ by
      have hβ := hP.β_pos; have hα := hP.α_pos
      simp only [Params.V₁_apply] at hxy; simp only [Params.V₂_apply] at hxyz
      have hy : u 1 ≤ P.β + P.β / (4 * P.b) := by
        have h1 := (div_le_iff₀ hβ).mp (by linarith : u 1 / P.β ≤ 1 + 1 / (4 * P.b))
        linarith [show (1 + 1 / (4 * P.b)) * P.β = P.β + P.β / (4 * P.b) by ring]
      have hz : u 2 ≤ B₂ / P.α := (le_div_iff₀' hα).mpr (by
        have : 0 ≤ u 1 / P.β := div_nonneg hu1 hβ.le; linarith)
      exact forall_fin3 ⟨hu0, hx1⟩ ⟨hu1, hy⟩ ⟨hu2, hz.trans (le_max_right _ _)⟩
  have htrap : ∀ T₁ > 0, ∀ u : ℝ → Fin 3 → ℝ, P.IsSolOn m T₁ u₀ u →
      MapsTo u (Icc 0 T₁) P.safeDomain → ∀ t ∈ Icc 0 T₁, u t ∈ K := by
    intro T₁ _ u hu _ t ht
    refine ⟨hP.mem_nonnegOctant_of_isSolOn hm0 hm1 hu hu₀ t ht,
      hP.prey_le_one_of_le_one_of_isSolOn hm0 hm1 hu hu₀ hx0 t ht,
      hP.V₁_le_of_isSolOn hm0 hm1 hu hu₀ hx0 hV1 t ht, ?_⟩
    have hV2 := hP.V₂_le_of_trapping_of_isSolOn hcond hm0 hm1 hu hu₀ hx0 hV1 t ht
    have hml0 := (Real.mittagLefflerOne_pos_all hm0 hm1 (-P.b * t ^ m)).le
    have hml1 : Real.mittagLefflerOne m (-P.b * t ^ m) ≤ 1 := by
      simpa only [neg_mul] using ProbabilityTheory.mittagLefflerOne_neg_le_one ⟨hm0, hm1⟩
        (mul_nonneg hP.b_pos.le (Real.rpow_nonneg ht.1 m))
    set C₂ := 1 + 1 / (4 * P.b) + P.M / P.b
    have h1 : (P.V₂ u₀ - C₂) * Real.mittagLefflerOne m (-P.b * t ^ m) ≤ B₂ - C₂ :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_right (le_max_left _ _) C₂) hml0).trans
        ((mul_le_mul_of_nonneg_left hml1 (sub_nonneg.mpr (le_max_right _ _))).trans_eq (mul_one _))
    linarith
  obtain ⟨u, hu_sol, hu_K, hu_uniq⟩ := ODE.existsUnique_isCaputoIVPSolIci_of_compact_trapping
    hm0 hm1 hK_compact (fun _ hu ↦ hP.nonnegOctant_subset_safeDomain hu.1)
    ⟨hu₀, hx0, hV1, le_max_left _ _⟩ hP.continuousOn_snd_vectorField
    (fun _ _ ↦ hP.locallyLipschitzOn_snd_vectorField) htrap
  exact ⟨u, hu_sol, fun t ht ↦ (hu_K t ht).1, fun t ht ↦ (hu_K t ht).2, fun v hv ↦
    hu_uniq v hv fun t ht ↦ hP.nonnegOctant_subset_safeDomain
      (hP.mem_nonnegOctant_of_isSolIci hm0 hm1 hv hu₀ t ht)⟩

/-- **Global existence and uniqueness on $\Omega$ (`\label{Existence}`, Theorem 2 + Subsection
2.1)**: under $\beta + \frac{\beta}{4 b} + r < \frac{q}{p}$, every $u_0 \in \Omega$ admits a unique
global solution on $[0, \infty)$ remaining in $\Omega$. -/
theorem Params.IsPositive.existsUnique_isSolIci_of_mem_trappingRegion {P : Params}
    (hP : P.IsPositive) (hcond : P.β + P.β / (4 * P.b) + P.r < P.q / P.p)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ P.trappingRegion) :
    ∃ u : ℝ → Fin 3 → ℝ, P.IsSolIci m u₀ u ∧ (∀ t ∈ Ici 0, u t ∈ P.trappingRegion) ∧
      ∀ v : ℝ → Fin 3 → ℝ, P.IsSolIci m u₀ v → EqOn u v (Ici 0) := by
  obtain ⟨u, hu_sol, hu_K, hu_uniq⟩ := ODE.existsUnique_isCaputoIVPSolIci_of_compact_trapping
    hm0 hm1 hP.isCompact_trappingRegion hP.trappingRegion_subset_safeDomain hu₀
    hP.continuousOn_snd_vectorField (fun _ _ ↦ hP.locallyLipschitzOn_snd_vectorField)
    (fun _ _ _ hu _ ↦ hP.mem_trappingRegion_of_isSolOn hcond hm0 hm1 hu hu₀)
  exact ⟨u, hu_sol, hu_K, fun v hv ↦ hu_uniq v hv fun t ht ↦
    hP.nonnegOctant_subset_safeDomain (hP.mem_nonnegOctant_of_isSolIci hm0 hm1 hv hu₀.1 t ht)⟩

/-- **Global counterexample to unconditional $x(t) \le 1$ in Step (i-a)** starting from
$u_0 = (3 / 2, 0, 0) \in \mathbb{R}^3_+$. -/
theorem Params.IsPositive.exists_sol_prey_gt_one_forever {P : Params} (hP : P.IsPositive)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    ∃ u : ℝ → Fin 3 → ℝ, P.IsSolIci m ![3 / 2, 0, 0] u ∧
      ∀ t ∈ Ici 0, u t 1 = 0 ∧ u t 2 = 0 ∧ 1 < u t 0 ∧ u t ∉ P.trappingRegion := by
  let u₀ : Fin 3 → ℝ := ![3 / 2, 0, 0]
  have hu₀_nn : u₀ ∈ nonnegOctant := by simp [u₀]; norm_num
  let K₀ : Set (Fin 3 → ℝ) := {v | 0 ≤ v 0 ∧ v 0 ≤ 3 / 2 ∧ v 1 = 0 ∧ v 2 = 0}
  have hK₀_compact : IsCompact K₀ := isCompact_of_isClosed_subset_fin3_box ![3 / 2, 0, 0]
    ((isClosed_le continuous_const (continuous_apply 0)).inter <|
      (isClosed_le (continuous_apply 0) continuous_const).inter <|
        (isClosed_eq (continuous_apply 1) continuous_const).inter
          (isClosed_eq (continuous_apply 2) continuous_const))
    fun v ⟨h0, h0', h1, h2⟩ ↦ forall_fin3 ⟨h0, h0'⟩ ⟨h1.ge, h1.le⟩ ⟨h2.ge, h2.le⟩
  have htrap : ∀ T₁ > 0, ∀ u : ℝ → Fin 3 → ℝ, P.IsSolOn m T₁ u₀ u →
      MapsTo u (Icc 0 T₁) P.safeDomain → ∀ t ∈ Icc 0 T₁, u t ∈ K₀ := by
    intro T₁ _ u hu _ t ht
    have hx_sub := hP.prey_sub_one_le_of_isSolOn hm0 hm1 hu hu₀_nn t ht
    have hml := ProbabilityTheory.mittagLefflerOne_neg_le_one ⟨hm0, hm1⟩ (Real.rpow_nonneg ht.1 m)
    have hx_le : u t 0 ≤ 3 / 2 := by have : u₀ 0 = 3 / 2 := rfl; nlinarith
    exact ⟨hP.nonneg_zero_of_isSolOn hm0 hm1 hu hu₀_nn.1 t ht, hx_le,
      hP.eq_zero_one_of_isSolOn hm0 hm1 hu rfl t ht,
      hP.eq_zero_two_of_isSolOn hm0 hm1 hu le_rfl rfl t ht⟩
  obtain ⟨u, hu_sol, _, _⟩ := ODE.existsUnique_isCaputoIVPSolIci_of_compact_trapping
    hm0 hm1 hK₀_compact
    (fun v ⟨h0, _, h1, h2⟩ ↦ hP.nonnegOctant_subset_safeDomain ⟨h0, h1.ge, h2.ge⟩)
    (by dsimp only [K₀, u₀]; norm_num) hP.continuousOn_snd_vectorField
    (fun _ _ ↦ hP.locallyLipschitzOn_snd_vectorField) htrap
  exact ⟨u, hu_sol, hP.prey_gt_one_of_isSolIci hm0 hm1 hu_sol
    (by dsimp only [u₀]; norm_num) rfl rfl⟩

/-- **Dimensional global existence and uniqueness on the scaled trapping region** under
$d_0 = d_1$ and $\beta + \frac{\beta}{4 b} + r < \frac{q}{p}$. -/
theorem DimParams.IsPositive.existsUnique_isSolIci_of_mem_trappingRegion {D : DimParams}
    (hD : D.IsPositive) (hd : D.d₀ = D.d₁)
    (hcond : D.toParams.β + D.toParams.β / (4 * D.toParams.b) + D.toParams.r <
      D.toParams.q / D.toParams.p)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) {U₀ : Fin 3 → ℝ}
    (hU₀ : D.unscaleState U₀ ∈ D.toParams.trappingRegion) :
    ∃ U : ℝ → Fin 3 → ℝ, D.IsSolIci m U₀ U ∧
      (∀ t ∈ Ici 0, D.unscaleState (U t) ∈ D.toParams.trappingRegion) ∧
      ∀ V : ℝ → Fin 3 → ℝ, D.IsSolIci m U₀ V → EqOn U V (Ici 0) := by
  obtain ⟨u, hu_sol, hu_mem, hu_uniq⟩ :=
    hD.toParams.existsUnique_isSolIci_of_mem_trappingRegion hcond hm0 hm1 hU₀
  let c : ℝ := D.a₀ ^ (1 / m)
  have hc : 0 < c := Real.rpow_pos_of_pos hD.a₀_pos _
  let U : ℝ → Fin 3 → ℝ := fun s ↦ D.scaleState (u (c * s))
  have hU_sol : D.IsSolIci m U₀ U := by
    rw [← D.scaleState_unscaleState hD U₀]
    exact (D.isSolIci_iff_toParams_isSolIci hD hd hm0 hm1).mpr hu_sol
  refine ⟨U, hU_sol, fun s hs ↦ by
      dsimp only [U]; rw [D.unscaleState_scaleState hD]; exact hu_mem (c * s) (mul_nonneg hc.le hs),
    fun V hV s hs ↦ ?_⟩
  obtain ⟨_, hsv, hv_sol⟩ := DimParams.IsSolIci.toParams hD hd hm0 hm1 hV
  dsimp only [U]; rw [hu_uniq _ hv_sol (mul_nonneg hc.le hs), hsv s]

end Papers.arxiv_2401_06734

end
