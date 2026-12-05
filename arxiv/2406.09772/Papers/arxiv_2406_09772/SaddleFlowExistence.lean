module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.MonotoneAndSaddleFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Global IVP Existence, Uniqueness, and Unconditional Decay of Monotone and HB-Saddle Flows

Global Picard–Lindelöf initial value problem existence and uniqueness (on `[0, ∞)` and on `ℝ`) for
`IsMonotoneAccFlow`, `IsAGDFlowIci`, and `IsHBSaddleFlow` from Jingrong Wei and Long Chen,
*Accelerated Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
Generalization* (`arXiv:2406.09772`, staged revision `arXiv:2406.09772v2`, Section 3 and Appendices
G.1–G.2), together with unconditional Hilbert-space exponential decay theorems from arbitrary
initial states (Theorems G.1 and G.2) and a non-degenerate `EuclideanSpace ℝ (Fin 2)` witness,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Monotone accelerated flow & `IsAGDFlowIci`**: `lipschitzWith_monotoneAccFlowField`,
  `monotoneAccFlowSol`, `monotoneAccFlowSol_zero`, `monotoneAccFlowSol_hasDerivAt`,
  `monotoneAccFlowSol_isMonotoneAccFlow`, `monotoneAccFlowSol_continuous`,
  `eqOn_Ici_of_isMonotoneAccFlow`, `exists_isMonotoneAccFlow_and_unique_on_Ici`,
  `existsUnique_monotoneAccFlow_univ`, `exists_isAGDFlowIci_and_unique_on_Ici`.
- **Unconditional Theorem G.1**: `monotoneAccFlow_unconditional_exp_decay`,
  `monotoneAccFlow_unconditional_exp_decay_of_adjoint`.
- **HB-saddle flow IVP**: `lipschitzWith_hbSaddleFlowField`, `hbSaddleFlowSol`,
  `hbSaddleFlowSol_zero`, `hbSaddleFlowSol_hasDerivAt`, `hbSaddleFlowSol_isHBSaddleFlow`,
  `hbSaddleFlowSol_continuous`, `eqOn_Ici_of_isHBSaddleFlow`,
  `exists_isHBSaddleFlow_and_unique_on_Ici`, `existsUnique_hbSaddleFlow_univ`.
- **Unconditional Theorem G.2 & witness**: `hbSaddleFlow_unconditional_exp_decay`,
  `hbSaddleFlow_unconditional_exp_decay_adjoint`, `exists_nontrivial_hbSaddleFlow_witness`.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772v2`):
- Appendix G.1 (Eq. (52), Theorem G.1, lines 1640–1755):
  `monotoneAccFlowSol`, `exists_isMonotoneAccFlow_and_unique_on_Ici`,
  `existsUnique_monotoneAccFlow_univ`, `monotoneAccFlow_unconditional_exp_decay`,
  `monotoneAccFlow_unconditional_exp_decay_of_adjoint`.
- Section 3 & Appendix G.2 (Eq. (25), Theorem G.2, lines 560–606 and 1756–1812):
  `hbSaddleFlowSol`, `exists_isHBSaddleFlow_and_unique_on_Ici`,
  `existsUnique_hbSaddleFlow_univ`, `hbSaddleFlow_unconditional_exp_decay`,
  `hbSaddleFlow_unconditional_exp_decay_adjoint`, `exists_nontrivial_hbSaddleFlow_witness`.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09772

/-! ### Private Lipschitz and product-space ODE helpers -/

section PrivateHelpers

private def monotoneAccFlowProdField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ) (gradF N : E → E) (z : E × E) : E × E :=
  (z.2 - z.1, z.1 - z.2 - μ⁻¹ • (gradF z.1 + N z.2))

private lemma lipschitzWith_monotoneAccFlowProdField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : ℝ) {gradF N : E → E} {K_F K_N : ℝ≥0}
    (hF : LipschitzWith K_F gradF) (hN : LipschitzWith K_N N) :
    ∃ K' : ℝ≥0, LipschitzWith K' (monotoneAccFlowProdField μ gradF N) := by
  have h1 := (ContinuousLinearMap.fst ℝ E E).lipschitzWith
  have h2 := (ContinuousLinearMap.snd ℝ E E).lipschitzWith
  exact ⟨_, (h2.sub h1).prodMk ((h1.sub h2).sub
    ((μ⁻¹ • ContinuousLinearMap.id ℝ E).lipschitzWith.comp ((hF.comp h1).add (hN.comp h2))))⟩

private def hbSaddleFlowProdField {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (μf μg : ℝ) (gradf : U → U) (gradg : P → P)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (w : U × U × P × P) : U × U × P × P :=
  (w.2.1 - w.1, w.1 - w.2.1 - μf⁻¹ • (gradf w.1 + Bstar w.2.2.2), w.2.2.2 - w.2.2.1,
    w.2.2.1 - w.2.2.2 - μg⁻¹ • (gradg w.2.2.1 - B w.2.1))

private lemma lipschitzWith_hbSaddleFlowProdField {U P : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P] (μf μg : ℝ)
    {gradf : U → U} {gradg : P → P} {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf gradf)
    (hg : LipschitzWith Kg gradg) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) :
    ∃ K' : ℝ≥0, LipschitzWith K' (hbSaddleFlowProdField μf μg gradf gradg B Bstar) := by
  let π1 := ContinuousLinearMap.snd ℝ U (U × P × P)
  let π2 := (ContinuousLinearMap.snd ℝ U (P × P)).comp π1
  have hu := (ContinuousLinearMap.fst ℝ U (U × P × P)).lipschitzWith
  have hv := ((ContinuousLinearMap.fst ℝ U (P × P)).comp π1).lipschitzWith
  have hp := ((ContinuousLinearMap.fst ℝ P P).comp π2).lipschitzWith
  have hq := ((ContinuousLinearMap.snd ℝ P P).comp π2).lipschitzWith
  have hdv := (hu.sub hv).sub ((μf⁻¹ • ContinuousLinearMap.id ℝ U).lipschitzWith.comp
    ((hf.comp hu).add (Bstar.lipschitzWith.comp hq)))
  have hdq := (hp.sub hq).sub ((μg⁻¹ • ContinuousLinearMap.id ℝ P).lipschitzWith.comp
    ((hg.comp hp).sub (B.lipschitzWith.comp hv)))
  exact ⟨_, (hv.sub hu).prodMk (hdv.prodMk ((hq.sub hp).prodMk hdq))⟩

private lemma lipschitzWith_of_hasLipschitzGrad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {F : H → ℝ} {gradF : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) : LipschitzWith ⟨L, hsmooth.nonneg⟩ gradF :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hsmooth.lipschitz x y

private lemma hasFDerivAt_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (x : H) :
    HasFDerivAt (fun u : H ↦ (c / 2) * ‖u‖ ^ 2) (innerSL ℝ (c • x)) x :=
  (((hasFDerivAt_id x).norm_sq).const_smul (c / 2)).congr_fderiv (by
    ext dh; simp [innerSL_apply_apply]; ring)

private lemma hasLipschitzGrad_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad c (fun u : H ↦ (c / 2) * ‖u‖ ^ 2) (fun u : H ↦ c • u) :=
  ⟨hc, hasFDerivAt_half_mul_norm_sq c, fun x y ↦ by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]⟩

end PrivateHelpers

/-! ### 1. Monotone Operator Accelerated Flow (`IsMonotoneAccFlow`) & `IsAGDFlowIci` IVP -/

section MonotoneAccFlowIVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global Lipschitz continuity of `monotoneAccFlowField` on `WithLp 2 (E × E)` when `gradF`
and `N` are globally Lipschitz. -/
theorem lipschitzWith_monotoneAccFlowField (μ : ℝ) {gradF N : E → E} {K_F K_N : ℝ≥0}
    (hF : LipschitzWith K_F gradF) (hN : LipschitzWith K_N N) :
    ∃ K' : ℝ≥0, LipschitzWith K' (monotoneAccFlowField μ gradF N) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  obtain ⟨K, hprod⟩ := lipschitzWith_monotoneAccFlowProdField μ hF hN
  exact ⟨_, e.symm.toContinuousLinearMap.lipschitzWith.comp
    (hprod.comp e.toContinuousLinearMap.lipschitzWith)⟩

/-- Uniqueness on `[0, ∞)` for `IsMonotoneAccFlow` under globally Lipschitz `gradF` and `N`. -/
theorem eqOn_Ici_of_isMonotoneAccFlow {μ : ℝ} {gradF N : E → E} {K_F K_N : ℝ≥0}
    (hF : LipschitzWith K_F gradF) (hN : LipschitzWith K_N N) {x₁ y₁ x₂ y₂ : ℝ → E}
    (h₁ : IsMonotoneAccFlow μ gradF N x₁ y₁) (h₂ : IsMonotoneAccFlow μ gradF N x₂ y₂)
    (hx0 : x₁ 0 = x₂ 0) (hy0 : y₁ 0 = y₂ 0) :
    ∀ t ≥ (0 : ℝ), x₁ t = x₂ t ∧ y₁ t = y₂ t := by
  obtain ⟨K', hK'⟩ := lipschitzWith_monotoneAccFlowProdField μ hF hN
  intro t ht
  have heq : EqOn (fun s ↦ (x₁ s, y₁ s)) (fun s ↦ (x₂ s, y₂ s)) (Icc 0 t) :=
    ODE_solution_unique (v := fun _ z ↦ monotoneAccFlowProdField μ gradF N z) (fun _ ↦ hK')
      (fun s hs ↦ ((h₁ s hs.1).1.prodMk (h₁ s hs.1).2).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((h₁ s hs.1).1.prodMk (h₁ s hs.1).2).hasDerivWithinAt)
      (fun s hs ↦ ((h₂ s hs.1).1.prodMk (h₂ s hs.1).2).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((h₂ s hs.1).1.prodMk (h₂ s hs.1).2).hasDerivWithinAt)
      (Prod.ext hx0 hy0)
  have hpt := heq ⟨ht, le_rfl⟩
  exact ⟨congrArg Prod.fst hpt, congrArg Prod.snd hpt⟩

section CompleteMonotone

variable [CompleteSpace E]

/-- Global Picard–Lindelöf solution `(x, y)` of the unified monotone operator accelerated flow
starting at `(x₀, y₀)` on a real Banach space. -/
def monotoneAccFlowSol (μ : ℝ) {gradF N : E → E} {K_F K_N : ℝ≥0}
    (hF : LipschitzWith K_F gradF) (hN : LipschitzWith K_N N) (x₀ y₀ : E) :
    (ℝ → E) × (ℝ → E) :=
  let hK := lipschitzWith_monotoneAccFlowProdField μ hF hN
  let γ := ODE.globalSolution (monotoneAccFlowProdField μ gradF N) hK.choose_spec (x₀, y₀)
  (fun t ↦ (γ t).1, fun t ↦ (γ t).2)

/-- Initial value identity for `monotoneAccFlowSol`. -/
theorem monotoneAccFlowSol_zero (μ : ℝ) {gradF N : E → E} {K_F K_N : ℝ≥0}
    (hF : LipschitzWith K_F gradF) (hN : LipschitzWith K_N N) (x₀ y₀ : E) :
    let sol := monotoneAccFlowSol μ hF hN x₀ y₀
    sol.1 0 = x₀ ∧ sol.2 0 = y₀ := by
  have h0 := ODE.globalSolution_zero (monotoneAccFlowProdField μ gradF N)
    (lipschitzWith_monotoneAccFlowProdField μ hF hN).choose_spec (x₀, y₀)
  exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩

/-- Global-in-time derivative equations for `monotoneAccFlowSol` at every `t : ℝ`. -/
theorem monotoneAccFlowSol_hasDerivAt (μ : ℝ) {gradF N : E → E} {K_F K_N : ℝ≥0}
    (hF : LipschitzWith K_F gradF) (hN : LipschitzWith K_N N) (x₀ y₀ : E) (t : ℝ) :
    let sol := monotoneAccFlowSol μ hF hN x₀ y₀
    HasDerivAt sol.1 (sol.2 t - sol.1 t) t ∧
    HasDerivAt sol.2 (sol.1 t - sol.2 t - μ⁻¹ • (gradF (sol.1 t) + N (sol.2 t))) t := by
  have hd := ODE.hasDerivAt_globalSolution (monotoneAccFlowProdField μ gradF N)
    (lipschitzWith_monotoneAccFlowProdField μ hF hN).choose_spec (x₀, y₀) t
  exact ⟨((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv rfl,
    ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv rfl⟩

/-- `monotoneAccFlowSol` solves `IsMonotoneAccFlow` on `[0, ∞)`. -/
theorem monotoneAccFlowSol_isMonotoneAccFlow (μ : ℝ) {gradF N : E → E} {K_F K_N : ℝ≥0}
    (hF : LipschitzWith K_F gradF) (hN : LipschitzWith K_N N) (x₀ y₀ : E) :
    let sol := monotoneAccFlowSol μ hF hN x₀ y₀
    IsMonotoneAccFlow μ gradF N sol.1 sol.2 :=
  fun t _ ↦ monotoneAccFlowSol_hasDerivAt μ hF hN x₀ y₀ t

/-- Continuity of both components of `monotoneAccFlowSol`. -/
theorem monotoneAccFlowSol_continuous (μ : ℝ) {gradF N : E → E} {K_F K_N : ℝ≥0}
    (hF : LipschitzWith K_F gradF) (hN : LipschitzWith K_N N) (x₀ y₀ : E) :
    let sol := monotoneAccFlowSol μ hF hN x₀ y₀
    Continuous sol.1 ∧ Continuous sol.2 := by
  have hc := ODE.continuous_globalSolution_apply (monotoneAccFlowProdField μ gradF N)
    (lipschitzWith_monotoneAccFlowProdField μ hF hN).choose_spec (x₀, y₀)
  exact ⟨continuous_fst.comp hc, continuous_snd.comp hc⟩

/-- Global existence and `[0, ∞)` uniqueness for `IsMonotoneAccFlow` from arbitrary `(x₀, y₀)`. -/
theorem exists_isMonotoneAccFlow_and_unique_on_Ici {μ : ℝ} {gradF N : E → E} {K_F K_N : ℝ≥0}
    (hF : LipschitzWith K_F gradF) (hN : LipschitzWith K_N N) (x₀ y₀ : E) :
    ∃ x y : ℝ → E, x 0 = x₀ ∧ y 0 = y₀ ∧ IsMonotoneAccFlow μ gradF N x y ∧
      ∀ x' y' : ℝ → E, x' 0 = x₀ → y' 0 = y₀ → IsMonotoneAccFlow μ gradF N x' y' →
        ∀ t ≥ (0 : ℝ), x' t = x t ∧ y' t = y t := by
  let sol := monotoneAccFlowSol μ hF hN x₀ y₀
  have h0 := monotoneAccFlowSol_zero μ hF hN x₀ y₀
  have hflow := monotoneAccFlowSol_isMonotoneAccFlow μ hF hN x₀ y₀
  exact ⟨sol.1, sol.2, h0.1, h0.2, hflow, fun x' y' hx' hy' h' ↦
    eqOn_Ici_of_isMonotoneAccFlow hF hN h' hflow (hx'.trans h0.1.symm) (hy'.trans h0.2.symm)⟩

/-- Global `ℝ` existence and uniqueness for the monotone operator accelerated flow IVP. -/
theorem existsUnique_monotoneAccFlow_univ {μ : ℝ} {gradF N : E → E} {K_F K_N : ℝ≥0}
    (hF : LipschitzWith K_F gradF) (hN : LipschitzWith K_N N) (x₀ y₀ : E) :
    ∃! xy : (ℝ → E) × (ℝ → E), xy.1 0 = x₀ ∧ xy.2 0 = y₀ ∧
      ∀ t : ℝ, HasDerivAt xy.1 (xy.2 t - xy.1 t) t ∧
        HasDerivAt xy.2 (xy.1 t - xy.2 t - μ⁻¹ • (gradF (xy.1 t) + N (xy.2 t))) t := by
  have h0 := monotoneAccFlowSol_zero μ hF hN x₀ y₀
  refine ⟨monotoneAccFlowSol μ hF hN x₀ y₀,
    ⟨h0.1, h0.2, monotoneAccFlowSol_hasDerivAt μ hF hN x₀ y₀⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx0, hy0, hxy⟩
  let hK := lipschitzWith_monotoneAccFlowProdField μ hF hN
  have heq := ODE.eq_globalSolution (monotoneAccFlowProdField μ gradF N)
    hK.choose_spec (γ := fun t ↦ (x t, y t)) (fun t ↦ (hxy t).1.prodMk (hxy t).2)
  rw [show (x 0, y 0) = (x₀, y₀) from Prod.ext hx0 hy0] at heq
  exact Prod.ext (funext fun t ↦ congrArg (fun γ ↦ (γ t).1) heq)
    (funext fun t ↦ congrArg (fun γ ↦ (γ t).2) heq)

/-- Global existence and `[0, ∞)` uniqueness for `IsAGDFlowIci` from arbitrary `(x₀, y₀)`. -/
theorem exists_isAGDFlowIci_and_unique_on_Ici {μ : ℝ} {gradf : E → E} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f gradf) (x₀ y₀ : E) :
    ∃ x y : ℝ → E, x 0 = x₀ ∧ y 0 = y₀ ∧ IsAGDFlowIci μ gradf x y ∧
      ∀ x' y' : ℝ → E, x' 0 = x₀ → y' 0 = y₀ → IsAGDFlowIci μ gradf x' y' →
        ∀ t ≥ (0 : ℝ), x' t = x t ∧ y' t = y t := by
  obtain ⟨x, y, hx0, hy0, hflow, huniq⟩ :=
    exists_isMonotoneAccFlow_and_unique_on_Ici (μ := μ) hf (LipschitzWith.const (0 : E)) x₀ y₀
  exact ⟨x, y, hx0, hy0, (isMonotoneAccFlow_zero_iff μ gradf x y).mp hflow,
    fun x' y' hx' hy' h' ↦ huniq x' y' hx' hy' ((isMonotoneAccFlow_zero_iff μ gradf x' y').mpr h')⟩

end CompleteMonotone

end MonotoneAccFlowIVP

/-! ### 2. Unconditional Theorem G.1 Exponential Decay on Hilbert Spaces -/

section UnconditionalTheoremG1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Unconditional Theorem G.1**: on any real Hilbert space, for `μ`-strongly convex `L_F`-smooth
`F` and skew-symmetric `N`, there exists a unique zero `x*` of `gradF + N` and, from any initial
state `(x₀, y₀)`, a `[0, ∞)`-unique solution `(x, y)` of `IsMonotoneAccFlow` whose Lyapunov energy
and squared distance to `(x*, x*)` decay exponentially at rate `exp (-t)`. -/
theorem monotoneAccFlow_unconditional_exp_decay {μ L_F : ℝ} {F : H → ℝ} {gradF : H → H}
    (hμ : 0 < μ) (hF : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L_F F gradF)
    {N : H →L[ℝ] H} (hN : ∀ v : H, ⟪N v, v⟫_ℝ = 0) (x₀ y₀ : H) :
    ∃! xStar : H, monotoneOp gradF N xStar = 0 ∧
      ∃ x y : ℝ → H, x 0 = x₀ ∧ y 0 = y₀ ∧ IsMonotoneAccFlow μ gradF N x y ∧
        (∀ x' y' : ℝ → H, x' 0 = x₀ → y' 0 = y₀ → IsMonotoneAccFlow μ gradF N x' y' →
          ∀ t ≥ (0 : ℝ), x' t = x t ∧ y' t = y t) ∧
        ∀ t ≥ (0 : ℝ),
          monotoneLyapunov μ F xStar (x t) (y t) ≤
            Real.exp (-t) * monotoneLyapunov μ F xStar x₀ y₀ ∧
          (μ / 2) * (‖x t - xStar‖ ^ 2 + ‖y t - xStar‖ ^ 2) ≤
            Real.exp (-t) * monotoneLyapunov μ F xStar x₀ y₀ := by
  obtain ⟨xStar, hzero, huniqStar⟩ := existsUnique_monotoneOp_eq_zero hμ hF hsmooth hN
  obtain ⟨x, y, hx0, hy0, hflow, huniqFlow⟩ := exists_isMonotoneAccFlow_and_unique_on_Ici (μ := μ)
    (lipschitzWith_of_hasLipschitzGrad hsmooth) N.lipschitzWith x₀ y₀
  refine ⟨xStar, ⟨hzero, x, y, hx0, hy0, hflow, huniqFlow, fun t ht ↦ ?_⟩,
    fun z hz ↦ huniqStar z hz.1⟩
  have hdec : monotoneLyapunov μ F xStar (x t) (y t) ≤
      Real.exp (-t) * monotoneLyapunov μ F xStar x₀ y₀ := by
    simpa only [hx0, hy0] using
      monotoneAccFlow_exp_decay hμ hF hsmooth.hasFDerivAt hN hzero hflow t ht
  exact ⟨hdec, (monotoneLyapunov_ge_half_mul_norm_sq hF
    (hsmooth.hasFDerivAt xStar).differentiableAt (x t) (y t)).trans hdec⟩

/-- Hilbert-space specialization of `monotoneAccFlow_unconditional_exp_decay` with
`N.adjoint = -N`. -/
theorem monotoneAccFlow_unconditional_exp_decay_of_adjoint {μ L_F : ℝ} {F : H → ℝ} {gradF : H → H}
    (hμ : 0 < μ) (hF : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L_F F gradF)
    {N : H →L[ℝ] H} (hN : N.adjoint = -N) (x₀ y₀ : H) :
    ∃! xStar : H, monotoneOp gradF N xStar = 0 ∧
      ∃ x y : ℝ → H, x 0 = x₀ ∧ y 0 = y₀ ∧ IsMonotoneAccFlow μ gradF N x y ∧
        (∀ x' y' : ℝ → H, x' 0 = x₀ → y' 0 = y₀ → IsMonotoneAccFlow μ gradF N x' y' →
          ∀ t ≥ (0 : ℝ), x' t = x t ∧ y' t = y t) ∧
        ∀ t ≥ (0 : ℝ),
          monotoneLyapunov μ F xStar (x t) (y t) ≤
            Real.exp (-t) * monotoneLyapunov μ F xStar x₀ y₀ ∧
          (μ / 2) * (‖x t - xStar‖ ^ 2 + ‖y t - xStar‖ ^ 2) ≤
            Real.exp (-t) * monotoneLyapunov μ F xStar x₀ y₀ :=
  monotoneAccFlow_unconditional_exp_decay hμ hF hsmooth
    (inner_self_eq_zero_of_adjoint_eq_neg hN) x₀ y₀

end UnconditionalTheoremG1

/-! ### 3. HB-Saddle Flow (`IsHBSaddleFlow`) Global IVP -/

section HBSaddleFlowIVP

variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Global Lipschitz continuity of `hbSaddleFlowField` on
`WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P))`. -/
theorem lipschitzWith_hbSaddleFlowField (μf μg : ℝ) {gradf : U → U} {gradg : P → P}
    {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf gradf) (hg : LipschitzWith Kg gradg)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) :
    ∃ K' : ℝ≥0, LipschitzWith K' (hbSaddleFlowField μf μg gradf gradg B Bstar) := by
  let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ U P).symm.toContinuousLinearMap
  let e2 := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (U × P))
    (WithLp 2 (U × P))).symm.toContinuousLinearMap
  let fL := WithLp.fstL 2 ℝ (WithLp 2 (U × P)) (WithLp 2 (U × P))
  let sL := WithLp.sndL 2 ℝ (WithLp 2 (U × P)) (WithLp 2 (U × P))
  have hπu := ((WithLp.fstL 2 ℝ U P).comp fL).lipschitzWith
  have hπp := ((WithLp.sndL 2 ℝ U P).comp fL).lipschitzWith
  have hπv := ((WithLp.fstL 2 ℝ U P).comp sL).lipschitzWith
  have hπq := ((WithLp.sndL 2 ℝ U P).comp sL).lipschitzWith
  have hdv := (hπu.sub hπv).sub ((μf⁻¹ • ContinuousLinearMap.id ℝ U).lipschitzWith.comp
    ((hf.comp hπu).add (Bstar.lipschitzWith.comp hπq)))
  have hdq := (hπp.sub hπq).sub ((μg⁻¹ • ContinuousLinearMap.id ℝ P).lipschitzWith.comp
    ((hg.comp hπp).sub (B.lipschitzWith.comp hπv)))
  exact ⟨_, e2.lipschitzWith.comp
    ((e1.lipschitzWith.comp ((hπv.sub hπu).prodMk (hπq.sub hπp))).prodMk
      (e1.lipschitzWith.comp (hdv.prodMk hdq)))⟩

/-- Uniqueness on `[0, ∞)` for `IsHBSaddleFlow` under globally Lipschitz `gradf` and `gradg`. -/
theorem eqOn_Ici_of_isHBSaddleFlow {μf μg : ℝ} {gradf : U → U} {gradg : P → P}
    {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf gradf) (hg : LipschitzWith Kg gradg)
    {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    {u₁ v₁ u₂ v₂ : ℝ → U} {p₁ q₁ p₂ q₂ : ℝ → P}
    (h₁ : IsHBSaddleFlow μf μg gradf gradg B Bstar u₁ v₁ p₁ q₁)
    (h₂ : IsHBSaddleFlow μf μg gradf gradg B Bstar u₂ v₂ p₂ q₂)
    (hu0 : u₁ 0 = u₂ 0) (hv0 : v₁ 0 = v₂ 0) (hp0 : p₁ 0 = p₂ 0) (hq0 : q₁ 0 = q₂ 0) :
    ∀ t ≥ (0 : ℝ), u₁ t = u₂ t ∧ v₁ t = v₂ t ∧ p₁ t = p₂ t ∧ q₁ t = q₂ t := by
  obtain ⟨K', hK'⟩ := lipschitzWith_hbSaddleFlowProdField μf μg hf hg B Bstar
  intro t ht
  have hd₁ : ∀ s ≥ (0 : ℝ), HasDerivAt (fun r ↦ (u₁ r, v₁ r, p₁ r, q₁ r))
      (hbSaddleFlowProdField μf μg gradf gradg B Bstar (u₁ s, v₁ s, p₁ s, q₁ s)) s :=
    fun s hs ↦ (h₁ s hs).1.prodMk ((h₁ s hs).2.2.1.prodMk ((h₁ s hs).2.1.prodMk (h₁ s hs).2.2.2))
  have hd₂ : ∀ s ≥ (0 : ℝ), HasDerivAt (fun r ↦ (u₂ r, v₂ r, p₂ r, q₂ r))
      (hbSaddleFlowProdField μf μg gradf gradg B Bstar (u₂ s, v₂ s, p₂ s, q₂ s)) s :=
    fun s hs ↦ (h₂ s hs).1.prodMk ((h₂ s hs).2.2.1.prodMk ((h₂ s hs).2.1.prodMk (h₂ s hs).2.2.2))
  have heq := ODE_solution_unique (b := t)
    (v := fun _ w ↦ hbSaddleFlowProdField μf μg gradf gradg B Bstar w) (fun _ ↦ hK')
    (fun s hs ↦ (hd₁ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd₁ s hs.1).hasDerivWithinAt)
    (fun s hs ↦ (hd₂ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd₂ s hs.1).hasDerivWithinAt)
    (Prod.ext hu0 (Prod.ext hv0 (Prod.ext hp0 hq0)))
  have hpt := heq ⟨ht, le_rfl⟩
  exact ⟨congrArg Prod.fst hpt, congrArg (fun w ↦ w.2.1) hpt,
    congrArg (fun w ↦ w.2.2.1) hpt, congrArg (fun w ↦ w.2.2.2) hpt⟩

section CompleteSaddle

variable [CompleteSpace U] [CompleteSpace P]

/-- Global Picard–Lindelöf solution `(u, v, p, q)` of the HB-saddle flow starting at
`(u₀, v₀, p₀, q₀)` on arbitrary real Banach spaces. -/
def hbSaddleFlowSol (μf μg : ℝ) {gradf : U → U} {gradg : P → P} {Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf gradf) (hg : LipschitzWith Kg gradg)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u₀ v₀ : U) (p₀ q₀ : P) :
    (ℝ → U) × (ℝ → U) × (ℝ → P) × (ℝ → P) :=
  let hK := lipschitzWith_hbSaddleFlowProdField μf μg hf hg B Bstar
  let γ := ODE.globalSolution (hbSaddleFlowProdField μf μg gradf gradg B Bstar)
    hK.choose_spec (u₀, v₀, p₀, q₀)
  (fun t ↦ (γ t).1, fun t ↦ (γ t).2.1, fun t ↦ (γ t).2.2.1, fun t ↦ (γ t).2.2.2)

/-- Initial value identity for `hbSaddleFlowSol`. -/
theorem hbSaddleFlowSol_zero (μf μg : ℝ) {gradf : U → U} {gradg : P → P} {Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf gradf) (hg : LipschitzWith Kg gradg)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u₀ v₀ : U) (p₀ q₀ : P) :
    let sol := hbSaddleFlowSol μf μg hf hg B Bstar u₀ v₀ p₀ q₀
    sol.1 0 = u₀ ∧ sol.2.1 0 = v₀ ∧ sol.2.2.1 0 = p₀ ∧ sol.2.2.2 0 = q₀ := by
  let hK := lipschitzWith_hbSaddleFlowProdField μf μg hf hg B Bstar
  have h0 := ODE.globalSolution_zero (hbSaddleFlowProdField μf μg gradf gradg B Bstar)
    hK.choose_spec (u₀, v₀, p₀, q₀)
  exact ⟨congrArg Prod.fst h0, congrArg (fun w ↦ w.2.1) h0,
    congrArg (fun w ↦ w.2.2.1) h0, congrArg (fun w ↦ w.2.2.2) h0⟩

/-- Global-in-time derivative equations for `hbSaddleFlowSol` at every `t : ℝ`. -/
theorem hbSaddleFlowSol_hasDerivAt (μf μg : ℝ) {gradf : U → U} {gradg : P → P} {Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf gradf) (hg : LipschitzWith Kg gradg)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u₀ v₀ : U) (p₀ q₀ : P) (t : ℝ) :
    let sol := hbSaddleFlowSol μf μg hf hg B Bstar u₀ v₀ p₀ q₀
    HasDerivAt sol.1 (sol.2.1 t - sol.1 t) t ∧ HasDerivAt sol.2.2.1 (sol.2.2.2 t - sol.2.2.1 t) t ∧
    HasDerivAt sol.2.1 (sol.1 t - sol.2.1 t - μf⁻¹ • (gradf (sol.1 t) + Bstar (sol.2.2.2 t))) t ∧
    HasDerivAt sol.2.2.2
      (sol.2.2.1 t - sol.2.2.2 t - μg⁻¹ • (gradg (sol.2.2.1 t) - B (sol.2.1 t))) t := by
  let hK := lipschitzWith_hbSaddleFlowProdField μf μg hf hg B Bstar
  have hd := ODE.hasDerivAt_globalSolution (hbSaddleFlowProdField μf μg gradf gradg B Bstar)
    hK.choose_spec (u₀, v₀, p₀, q₀) t
  have h2 := (ContinuousLinearMap.snd ℝ U (U × P × P)).hasFDerivAt.comp_hasDerivAt t hd
  have h3 := (ContinuousLinearMap.snd ℝ U (P × P)).hasFDerivAt.comp_hasDerivAt t h2
  exact ⟨((ContinuousLinearMap.fst ℝ U (U × P × P)).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
      rfl,
    ((ContinuousLinearMap.fst ℝ P P).hasFDerivAt.comp_hasDerivAt t h3).congr_deriv rfl,
    ((ContinuousLinearMap.fst ℝ U (P × P)).hasFDerivAt.comp_hasDerivAt t h2).congr_deriv rfl,
    ((ContinuousLinearMap.snd ℝ P P).hasFDerivAt.comp_hasDerivAt t h3).congr_deriv rfl⟩

/-- `hbSaddleFlowSol` solves `IsHBSaddleFlow` on `[0, ∞)`. -/
theorem hbSaddleFlowSol_isHBSaddleFlow (μf μg : ℝ) {gradf : U → U} {gradg : P → P} {Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf gradf) (hg : LipschitzWith Kg gradg)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u₀ v₀ : U) (p₀ q₀ : P) :
    let sol := hbSaddleFlowSol μf μg hf hg B Bstar u₀ v₀ p₀ q₀
    IsHBSaddleFlow μf μg gradf gradg B Bstar sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 :=
  fun t _ ↦ hbSaddleFlowSol_hasDerivAt μf μg hf hg B Bstar u₀ v₀ p₀ q₀ t

/-- Continuity of all four components of `hbSaddleFlowSol`. -/
theorem hbSaddleFlowSol_continuous (μf μg : ℝ) {gradf : U → U} {gradg : P → P} {Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf gradf) (hg : LipschitzWith Kg gradg)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u₀ v₀ : U) (p₀ q₀ : P) :
    let sol := hbSaddleFlowSol μf μg hf hg B Bstar u₀ v₀ p₀ q₀
    Continuous sol.1 ∧ Continuous sol.2.1 ∧ Continuous sol.2.2.1 ∧ Continuous sol.2.2.2 := by
  have hc := ODE.continuous_globalSolution_apply (hbSaddleFlowProdField μf μg gradf gradg B Bstar)
    (lipschitzWith_hbSaddleFlowProdField μf μg hf hg B Bstar).choose_spec (u₀, v₀, p₀, q₀)
  exact ⟨continuous_fst.comp hc, (continuous_fst.comp continuous_snd).comp hc,
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp hc,
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp hc⟩

/-- Global existence and `[0, ∞)` uniqueness for `IsHBSaddleFlow` from arbitrary initial states. -/
theorem exists_isHBSaddleFlow_and_unique_on_Ici {μf μg : ℝ} {gradf : U → U} {gradg : P → P}
    {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf gradf) (hg : LipschitzWith Kg gradg)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u₀ v₀ : U) (p₀ q₀ : P) :
    ∃ (u v : ℝ → U) (p q : ℝ → P),
      u 0 = u₀ ∧ v 0 = v₀ ∧ p 0 = p₀ ∧ q 0 = q₀ ∧
      IsHBSaddleFlow μf μg gradf gradg B Bstar u v p q ∧
      ∀ (u' v' : ℝ → U) (p' q' : ℝ → P),
        u' 0 = u₀ → v' 0 = v₀ → p' 0 = p₀ → q' 0 = q₀ →
        IsHBSaddleFlow μf μg gradf gradg B Bstar u' v' p' q' →
        ∀ t ≥ (0 : ℝ), u' t = u t ∧ v' t = v t ∧ p' t = p t ∧ q' t = q t := by
  let sol := hbSaddleFlowSol μf μg hf hg B Bstar u₀ v₀ p₀ q₀
  have h0 := hbSaddleFlowSol_zero μf μg hf hg B Bstar u₀ v₀ p₀ q₀
  have hflow := hbSaddleFlowSol_isHBSaddleFlow μf μg hf hg B Bstar u₀ v₀ p₀ q₀
  exact ⟨sol.1, sol.2.1, sol.2.2.1, sol.2.2.2, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, hflow,
    fun u' v' p' q' hu' hv' hp' hq' h' ↦ eqOn_Ici_of_isHBSaddleFlow hf hg h' hflow
      (hu'.trans h0.1.symm) (hv'.trans h0.2.1.symm)
      (hp'.trans h0.2.2.1.symm) (hq'.trans h0.2.2.2.symm)⟩

/-- Global `ℝ` existence and uniqueness for the HB-saddle flow IVP. -/
theorem existsUnique_hbSaddleFlow_univ {μf μg : ℝ} {gradf : U → U} {gradg : P → P}
    {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf gradf) (hg : LipschitzWith Kg gradg)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u₀ v₀ : U) (p₀ q₀ : P) :
    ∃! w : (ℝ → U) × (ℝ → U) × (ℝ → P) × (ℝ → P),
      w.1 0 = u₀ ∧ w.2.1 0 = v₀ ∧ w.2.2.1 0 = p₀ ∧ w.2.2.2 0 = q₀ ∧
      ∀ t : ℝ, HasDerivAt w.1 (w.2.1 t - w.1 t) t ∧ HasDerivAt w.2.2.1 (w.2.2.2 t - w.2.2.1 t) t ∧
        HasDerivAt w.2.1 (w.1 t - w.2.1 t - μf⁻¹ • (gradf (w.1 t) + Bstar (w.2.2.2 t))) t ∧
        HasDerivAt w.2.2.2 (w.2.2.1 t - w.2.2.2 t - μg⁻¹ • (gradg (w.2.2.1 t) -
          B (w.2.1 t))) t := by
  have h0 := hbSaddleFlowSol_zero μf μg hf hg B Bstar u₀ v₀ p₀ q₀
  refine ⟨hbSaddleFlowSol μf μg hf hg B Bstar u₀ v₀ p₀ q₀,
    ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2,
      hbSaddleFlowSol_hasDerivAt μf μg hf hg B Bstar u₀ v₀ p₀ q₀⟩, ?_⟩
  rintro ⟨u, v, p, q⟩ ⟨hu0, hv0, hp0, hq0, hw⟩
  let hK := lipschitzWith_hbSaddleFlowProdField μf μg hf hg B Bstar
  have heq := ODE.eq_globalSolution (hbSaddleFlowProdField μf μg gradf gradg B Bstar)
    hK.choose_spec (γ := fun t ↦ (u t, v t, p t, q t))
    (fun t ↦ (hw t).1.prodMk ((hw t).2.2.1.prodMk ((hw t).2.1.prodMk (hw t).2.2.2)))
  rw [show (u 0, v 0, p 0, q 0) = (u₀, v₀, p₀, q₀) from
    Prod.ext hu0 (Prod.ext hv0 (Prod.ext hp0 hq0))] at heq
  exact Prod.ext (funext fun t ↦ congrArg (fun γ ↦ (γ t).1) heq)
    (Prod.ext (funext fun t ↦ congrArg (fun γ ↦ (γ t).2.1) heq)
      (Prod.ext (funext fun t ↦ congrArg (fun γ ↦ (γ t).2.2.1) heq)
        (funext fun t ↦ congrArg (fun γ ↦ (γ t).2.2.2) heq)))

end CompleteSaddle

end HBSaddleFlowIVP

/-! ### 4. Unconditional Theorem G.2 Exponential Decay on Hilbert Spaces -/

section UnconditionalTheoremG2

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- **Unconditional Theorem G.2**: on arbitrary real Hilbert spaces `U, P`, for strongly convex
smooth `f, g` and adjoint-paired bounded couplings `B, Bstar`, there exists a unique KKT saddle
point `(u*, p*)` and, from any initial state `(u₀, v₀, p₀, q₀)`, a `[0, ∞)`-unique solution of
`IsHBSaddleFlow` whose Lyapunov energy and weighted squared distance decay as `exp (-t)`. -/
theorem hbSaddleFlow_unconditional_exp_decay {μf μg Lf Lg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hμf : 0 < μf) (hμg : 0 < μg)
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg)
    {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U} (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ)
    (u₀ v₀ : U) (p₀ q₀ : P) :
    ∃! zStar : U × P, IsSaddleKKT gradf gradg B Bstar zStar.1 zStar.2 ∧
      ∃ (u v : ℝ → U) (p q : ℝ → P),
        u 0 = u₀ ∧ v 0 = v₀ ∧ p 0 = p₀ ∧ q 0 = q₀ ∧
        IsHBSaddleFlow μf μg gradf gradg B Bstar u v p q ∧
        (∀ (u' v' : ℝ → U) (p' q' : ℝ → P),
          u' 0 = u₀ → v' 0 = v₀ → p' 0 = p₀ → q' 0 = q₀ →
          IsHBSaddleFlow μf μg gradf gradg B Bstar u' v' p' q' →
          ∀ t ≥ (0 : ℝ), u' t = u t ∧ v' t = v t ∧ p' t = p t ∧ q' t = q t) ∧
        ∀ t ≥ (0 : ℝ),
          saddleLyapunov μf μg f g zStar.1 zStar.2 (u t) (v t) (p t) (q t) ≤
            Real.exp (-t) * saddleLyapunov μf μg f g zStar.1 zStar.2 u₀ v₀ p₀ q₀ ∧
          (μf / 2) * (‖u t - zStar.1‖ ^ 2 + ‖v t - zStar.1‖ ^ 2) +
              (μg / 2) * (‖p t - zStar.2‖ ^ 2 + ‖q t - zStar.2‖ ^ 2) ≤
            Real.exp (-t) * saddleLyapunov μf μg f g zStar.1 zStar.2 u₀ v₀ p₀ q₀ := by
  obtain ⟨zStar, hkkt, huniqStar⟩ :=
    existsUnique_isSaddleKKT_of_strongConvexOn hμf hμg hf hg hf_smooth hg_smooth hB
  obtain ⟨u, v, p, q, hu0, hv0, hp0, hq0, hflow, huniqFlow⟩ :=
    exists_isHBSaddleFlow_and_unique_on_Ici (μf := μf) (μg := μg)
      (lipschitzWith_of_hasLipschitzGrad hf_smooth)
      (lipschitzWith_of_hasLipschitzGrad hg_smooth) B Bstar u₀ v₀ p₀ q₀
  refine ⟨zStar, ⟨hkkt, u, v, p, q, hu0, hv0, hp0, hq0, hflow, huniqFlow, fun t ht ↦ ?_⟩,
    fun z hz ↦ huniqStar z hz.1⟩
  have hdec : saddleLyapunov μf μg f g zStar.1 zStar.2 (u t) (v t) (p t) (q t) ≤
      Real.exp (-t) * saddleLyapunov μf μg f g zStar.1 zStar.2 u₀ v₀ p₀ q₀ := by
    simpa only [hu0, hv0, hp0, hq0] using
      hbSaddleFlow_exp_decay hμf hμg hf hg hf_smooth.hasFDerivAt hg_smooth.hasFDerivAt
        hB hkkt hflow t ht
  exact ⟨hdec, (saddleLyapunov_ge_half_mul_norm_sq hf hg
    (hf_smooth.hasFDerivAt zStar.1).differentiableAt
    (hg_smooth.hasFDerivAt zStar.2).differentiableAt (u t) (v t) (p t) (q t)).trans hdec⟩

/-- Hilbert-space unconditional Theorem G.2 using `B.adjoint` and `IsSaddlePointOn`. -/
theorem hbSaddleFlow_unconditional_exp_decay_adjoint {μf μg Lf Lg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hμf : 0 < μf) (hμg : 0 < μg)
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg)
    (B : U →L[ℝ] P) (u₀ v₀ : U) (p₀ q₀ : P) :
    ∃! zStar : U × P, IsSaddlePointOn univ univ (saddleLagrangian f g B) zStar.1 zStar.2 ∧
      ∃ (u v : ℝ → U) (p q : ℝ → P),
        u 0 = u₀ ∧ v 0 = v₀ ∧ p 0 = p₀ ∧ q 0 = q₀ ∧
        IsHBSaddleFlow μf μg gradf gradg B B.adjoint u v p q ∧
        (∀ (u' v' : ℝ → U) (p' q' : ℝ → P),
          u' 0 = u₀ → v' 0 = v₀ → p' 0 = p₀ → q' 0 = q₀ →
          IsHBSaddleFlow μf μg gradf gradg B B.adjoint u' v' p' q' →
          ∀ t ≥ (0 : ℝ), u' t = u t ∧ v' t = v t ∧ p' t = p t ∧ q' t = q t) ∧
        ∀ t ≥ (0 : ℝ),
          saddleLyapunov μf μg f g zStar.1 zStar.2 (u t) (v t) (p t) (q t) ≤
            Real.exp (-t) * saddleLyapunov μf μg f g zStar.1 zStar.2 u₀ v₀ p₀ q₀ ∧
          (μf / 2) * (‖u t - zStar.1‖ ^ 2 + ‖v t - zStar.1‖ ^ 2) +
              (μg / 2) * (‖p t - zStar.2‖ ^ 2 + ‖q t - zStar.2‖ ^ 2) ≤
            Real.exp (-t) * saddleLyapunov μf μg f g zStar.1 zStar.2 u₀ v₀ p₀ q₀ := by
  obtain ⟨zStar, ⟨hsad, _⟩, huniqStar⟩ :=
    existsUnique_saddlePoint_of_strongConvexOn hμf hμg hf hg hf_smooth hg_smooth B
  obtain ⟨u, v, p, q, hu0, hv0, hp0, hq0, hflow, huniqFlow⟩ :=
    exists_isHBSaddleFlow_and_unique_on_Ici (μf := μf) (μg := μg)
      (lipschitzWith_of_hasLipschitzGrad hf_smooth)
      (lipschitzWith_of_hasLipschitzGrad hg_smooth) B B.adjoint u₀ v₀ p₀ q₀
  refine ⟨zStar, ⟨hsad, u, v, p, q, hu0, hv0, hp0, hq0, hflow, huniqFlow, fun t ht ↦ ?_⟩,
    fun z hz ↦ huniqStar z ⟨hz.1, (isSaddlePointOn_iff_isSaddleKKT_adjoint B
      (hf.convexOn (fun _ ↦ by positivity)) (hg.convexOn (fun _ ↦ by positivity))
      (hf_smooth.hasFDerivAt z.1) (hg_smooth.hasFDerivAt z.2)).mp hz.1⟩⟩
  have hdec : saddleLyapunov μf μg f g zStar.1 zStar.2 (u t) (v t) (p t) (q t) ≤
      Real.exp (-t) * saddleLyapunov μf μg f g zStar.1 zStar.2 u₀ v₀ p₀ q₀ := by
    simpa only [hu0, hv0, hp0, hq0] using
      hbSaddleFlow_exp_decay_adjoint hμf hμg hf hg hf_smooth.hasFDerivAt hg_smooth.hasFDerivAt
        B hsad hflow t ht
  exact ⟨hdec, (saddleLyapunov_ge_half_mul_norm_sq hf hg
    (hf_smooth.hasFDerivAt zStar.1).differentiableAt
    (hg_smooth.hasFDerivAt zStar.2).differentiableAt (u t) (v t) (p t) (q t)).trans hdec⟩

end UnconditionalTheoremG2

/-! ### 5. Non-Degenerate 2D `EuclideanSpace ℝ (Fin 2)` Witness for `IsHBSaddleFlow` -/

section NontrivialWitness

/-- Non-degenerate 2D `EuclideanSpace ℝ (Fin 2)` witness for `IsHBSaddleFlow` with genuinely
unequal moduli `μf = 1 ≠ 2 = μg`, quadratic potentials `f u = (1 / 2) * ‖u‖ ^ 2` and
`g p = ‖p‖ ^ 2`, non-zero coupling `B ≠ 0`, non-equilibrium initial state, strictly positive
initial Lyapunov energy, `[0, ∞)` uniqueness, and exponential decay for all `t ≥ 0`. -/
theorem exists_nontrivial_hbSaddleFlow_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (u₀ v₀ p₀ q₀ : EuclideanSpace ℝ (Fin 2))
      (u v p q : ℝ → EuclideanSpace ℝ (Fin 2)),
      B ≠ 0 ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ p 0 = p₀ ∧ q 0 = q₀ ∧
      IsSaddlePointOn univ univ
        (saddleLagrangian (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun p ↦ ‖p‖ ^ 2) B) 0 0 ∧
      IsHBSaddleFlow 1 2 id (fun p ↦ (2 : ℝ) • p) B B.adjoint u v p q ∧
      (∀ u' v' p' q' : ℝ → EuclideanSpace ℝ (Fin 2),
        u' 0 = u₀ → v' 0 = v₀ → p' 0 = p₀ → q' 0 = q₀ →
        IsHBSaddleFlow 1 2 id (fun p ↦ (2 : ℝ) • p) B B.adjoint u' v' p' q' →
        ∀ t ≥ (0 : ℝ), u' t = u t ∧ v' t = v t ∧ p' t = p t ∧ q' t = q t) ∧
      0 < saddleLyapunov 1 2 (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun p ↦ ‖p‖ ^ 2)
        0 0 u₀ v₀ p₀ q₀ ∧
      ∀ t ≥ (0 : ℝ),
        saddleLyapunov 1 2 (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun p ↦ ‖p‖ ^ 2)
          0 0 (u t) (v t) (p t) (q t) ≤
          Real.exp (-t) * saddleLyapunov 1 2 (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun p ↦ ‖p‖ ^ 2)
            0 0 u₀ v₀ p₀ q₀ := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let B : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2
  let f : E2 → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  let g : E2 → ℝ := fun p ↦ ‖p‖ ^ 2
  have hg_eq : g = fun p : E2 ↦ ((2 : ℝ) / 2) * ‖p‖ ^ 2 := by ext p; simp [g]
  have hf_sc : StrongConvexOn univ (1 : ℝ) f := TauCeti.strongConvexOn_half_mul_norm_sq 1
  have hg_sc : StrongConvexOn univ (2 : ℝ) g := by
    rw [hg_eq]; exact TauCeti.strongConvexOn_half_mul_norm_sq 2
  have hf_sm : TauCeti.HasLipschitzGrad (1 : ℝ) f id :=
    ⟨zero_le_one, fun x ↦ by simpa [f] using hasFDerivAt_half_mul_norm_sq (1 : ℝ) x,
      fun x y ↦ by simp⟩
  have hg_sm : TauCeti.HasLipschitzGrad (2 : ℝ) g (fun p : E2 ↦ (2 : ℝ) • p) := by
    rw [hg_eq]; exact hasLipschitzGrad_half_mul_norm_sq (H := E2) (c := 2) (by norm_num)
  let u₀ : E2 := EuclideanSpace.single 0 1
  let p₀ : E2 := EuclideanSpace.single 1 1
  obtain ⟨zStar, ⟨hsad, u, v, p, q, hu0, hv0, hp0, hq0, hflow, huniqFlow, hdec⟩, _⟩ :=
    hbSaddleFlow_unconditional_exp_decay_adjoint (by norm_num) (by norm_num)
      hf_sc hg_sc hf_sm hg_sm B u₀ 0 p₀ 0
  have hz0 : zStar = (0, 0) := by
    obtain ⟨_, _, huniq⟩ := existsUnique_isSaddlePointOn_of_strongConvexOn
      (by norm_num) (by norm_num) hf_sc hg_sc hf_sm hg_sm B
    exact (huniq zStar hsad).trans (huniq (0, 0)
      ((isSaddlePointOn_iff_isSaddleKKT_adjoint B (hf_sc.convexOn (fun _ ↦ by positivity))
        (hg_sc.convexOn (fun _ ↦ by positivity)) (hf_sm.hasFDerivAt 0) (hg_sm.hasFDerivAt 0)).mpr
        (by simp [isSaddleKKT_iff]))).symm
  rw [hz0] at hsad hdec
  have hu0_norm : ‖u₀‖ = 1 :=
    (PiLp.norm_single (p := 2) (β := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ)).trans norm_one
  have hp0_norm : ‖p₀‖ = 1 :=
    (PiLp.norm_single (p := 2) (β := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) (1 : ℝ)).trans norm_one
  have hBne : B ≠ 0 := fun h0 ↦ by
    have h1 : B u₀ = 0 := by rw [h0]; rfl
    have : (1 : ℝ) = 0 := by simpa [B, hu0_norm] using congrArg norm h1
    norm_num at this
  have hpos : 0 < saddleLyapunov 1 2 f g 0 0 u₀ 0 p₀ 0 := by
    have hlow := saddleLyapunov_ge_half_mul_norm_sq hf_sc hg_sc
      (hf_sm.hasFDerivAt 0).differentiableAt (hg_sm.hasFDerivAt 0).differentiableAt u₀ 0 p₀ 0
    simp only [sub_zero, hu0_norm, hp0_norm, norm_zero] at hlow; linarith
  exact ⟨B, u₀, 0, p₀, 0, u, v, p, q, hBne, hu0, hv0, hp0, hq0, hsad, hflow, huniqFlow, hpos,
    fun t ht ↦ (hdec t ht).1⟩

end NontrivialWitness

end Papers.arxiv_2406_09772
