module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.WeightedSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Reparametrized Gradient Flow, Euler Positivity, and Node–Edge Conjugate Duality

Formalizes Section 4.4 (`Main.tex:1527-1656`: $\sigma$-reparametrization chain rule, $\delta > 0$
regularization, explicit Euler positivity, and residual `\eqref{residual}`) and Section 5
(`Main.tex:1771-1809`: edge $q$-Rayleigh quotient, edge $q$-eigenpairs `\eqref{eig_eq_on_edges}`,
node–edge conjugate duality, and generalized edge weighted eigenvalue problem) of
Deidda–Segala–Putti (`arXiv:2405.07056`). For the edge generalized spectrum, Kato differentiability,
and edge spectral energy `\eqref{edge_energy_functions}`, see `EdgeSpectralEnergy.lean`.
Main declarations include `sigmaEdgeMap`, `sigmaNodeMap`, `hasDerivAt_sigmaMap_gradient_flow`,
`degenerateKer_add_const_eq_bot`, `eulerEdgeStep`, `eulerNodeStep`,
`eigenpairResidual_eq_zero_iff`, `edgeDiv`, `edgeQRayleigh`, `IsEdgeQEigenpair`,
`edgeQEigenpair_of_pLaplacianEigenpair`, `pLaplacianEigenpair_of_edgeQEigenpair`,
`edgeWeightedOperator`, `IsEdgeWeightedEigenpair`, `edgeQEigenpair_of_edgeKKT`.
Source discrepancies: None.
-/

public section

open SimpleGraph
open scoped Matrix
namespace Papers.arxiv_2405_07056
open WeightedGraph (signedPow signedPow_def signedPow_of_nonneg)
open ContinuousLinearMap (proj)
variable {V : Type*}

/-! ### 1. $\sigma$-Reparametrization and Gradient-Flow Chain Rule (`Main.tex:1527-1558`) -/
/-- Positivity-preserving edge reparametrization `μ(e) = (σ₁(e)^2)^((p - 2) / p)`. -/
noncomputable def sigmaEdgeMap {G : SimpleGraph V} (p : ℝ) (σ₁ : G.edgeSet → ℝ) : G.edgeSet → ℝ :=
  fun e ↦ (σ₁ e ^ 2) ^ ((p - 2) / p)
@[simp, grind =] lemma sigmaEdgeMap_apply {G : SimpleGraph V} (p : ℝ) (σ₁ : G.edgeSet → ℝ)
    (e : G.edgeSet) : sigmaEdgeMap p σ₁ e = (σ₁ e ^ 2) ^ ((p - 2) / p) := by rfl
/-- Positivity-preserving node reparametrization `ν(u) = (σ₂(u)^2)^((p - 2) / p)`. -/
noncomputable def sigmaNodeMap (B : Set V) (p : ℝ) (σ₂ : InternalNode B → ℝ) : InternalNode B → ℝ :=
  fun u ↦ (σ₂ u ^ 2) ^ ((p - 2) / p)
@[simp, grind =] lemma sigmaNodeMap_apply (B : Set V) (p : ℝ) (σ₂ : InternalNode B → ℝ)
    (u : InternalNode B) : sigmaNodeMap B p σ₂ u = (σ₂ u ^ 2) ^ ((p - 2) / p) := by rfl
theorem isNonnegEdgeMeasure_sigmaEdgeMap (G : SimpleGraph V) (p : ℝ) (σ₁ : G.edgeSet → ℝ) :
    IsNonnegEdgeMeasure G (sigmaEdgeMap p σ₁) :=
  (isNonnegEdgeMeasure_iff G _).mpr fun e ↦ Real.rpow_nonneg (sq_nonneg (σ₁ e)) _
theorem isNonnegNodeWeight_sigmaNodeMap (B : Set V) (p : ℝ) (σ₂ : InternalNode B → ℝ) :
    IsNonnegNodeWeight B (sigmaNodeMap B p σ₂) :=
  (isNonnegNodeWeight_iff B _).mpr fun u ↦ Real.rpow_nonneg (sq_nonneg (σ₂ u)) _
theorem isPosEdgeMeasure_sigmaEdgeMap {G : SimpleGraph V} (p : ℝ) {σ₁ : G.edgeSet → ℝ}
    (hσ₁ : ∀ e, σ₁ e ≠ 0) : IsPosEdgeMeasure G (sigmaEdgeMap p σ₁) :=
  (isPosEdgeMeasure_iff G _).mpr fun e ↦ Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hσ₁ e)) _
theorem isPosNodeWeight_sigmaNodeMap {B : Set V} (p : ℝ) {σ₂ : InternalNode B → ℝ}
    (hσ₂ : ∀ u, σ₂ u ≠ 0) : IsPosNodeWeight B (sigmaNodeMap B p σ₂) :=
  (isPosNodeWeight_iff B _).mpr fun u ↦ Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hσ₂ u)) _
private lemma hasDerivAt_sigmaScalar {p s : ℝ} (hp : p ≠ 0) (hs : s ≠ 0) : HasDerivAt (fun x : ℝ ↦
    (x ^ 2) ^ ((p - 2) / p)) ((2 * (p - 2) / p) * |s| ^ ((p - 4) / p) * Real.sign s) s := by
  refine (((hasDerivAt_id' s).pow 2).rpow_const (Or.inl (pow_ne_zero 2 hs))).congr_deriv ?_
  have habs := abs_pos.mpr hs; have hs_eq : |s| * Real.sign s = s := (lt_or_gt_of_ne hs).elim
    (fun h ↦ by rw [abs_of_neg h, Real.sign_of_neg h]; ring)
    (fun h ↦ by rw [abs_of_pos h, Real.sign_of_pos h]; ring)
  have hpow : (s ^ 2) ^ ((p - 2) / p - 1) * s = |s| ^ ((p - 4) / p) * Real.sign s := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul habs.le]; nth_rw 2 [← hs_eq]
    rw [← mul_assoc, ← Real.rpow_add_one habs.ne']; congr 2; field_simp [hp]; ring
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  linear_combination (2 * (p - 2) / p) * hpow
private lemma sigmaScalar_deriv_sq {p s : ℝ} (hp : 2 < p) (hs : s ≠ 0) :
    ((2 * (p - 2) / p) * |s| ^ ((p - 4) / p) * Real.sign s) ^ 2 =
      4 * ((p - 2) / p) ^ 2 * ((s ^ 2) ^ ((p - 2) / p)) ^ ((p - 4) / (p - 2)) := by
  have habs := abs_pos.mpr hs; have hsg : (Real.sign s) ^ 2 = 1 := (lt_or_gt_of_ne hs).elim
    (fun h ↦ by rw [Real.sign_of_neg h]; norm_num) (fun h ↦ by rw [Real.sign_of_pos h]; norm_num)
  rw [show ((s ^ 2) ^ ((p - 2) / p)) ^ ((p - 4) / (p - 2)) = (|s| ^ ((p - 4) / p)) ^ 2 by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul habs.le, ← Real.rpow_mul habs.le,
      ← Real.rpow_two, ← Real.rpow_mul habs.le]; congr 1
    field_simp [(by linarith : p ≠ 0), (by linarith : p - 2 ≠ 0)]]
  linear_combination (2 * (p - 2) / p) ^ 2 * (|s| ^ ((p - 4) / p)) ^ 2 * hsg
private lemma hasFDerivAt_sigmaPi {ι : Type*} [Finite ι] {p : ℝ} (hp : p ≠ 0) {σ : ι → ℝ}
    (hσ : ∀ i, σ i ≠ 0) : HasFDerivAt (fun x : ι → ℝ ↦ fun i ↦ (x i ^ 2) ^ ((p - 2) / p))
      (ContinuousLinearMap.pi fun i : ι ↦ ((2 * (p - 2) / p) * |σ i| ^ ((p - 4) / p) *
        Real.sign (σ i)) • proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) σ := by classical
  cases nonempty_fintype ι; exact hasFDerivAt_pi.mpr fun i ↦ by
    simpa [Function.comp_def] using (hasDerivAt_sigmaScalar hp (hσ i)).comp_hasFDerivAt σ
      (proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
private lemma clm_pi_proj_single {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (i : ι) :
    (ContinuousLinearMap.pi fun j : ι ↦ c j • proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
      (Pi.single i (1 : ℝ)) = c i • Pi.single i (1 : ℝ) := by
  ext j; simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]; split_ifs with h <;> subst_vars <;> ring
/-- Partial-derivative chain rule for `Φ ∘ (sigmaEdgeMap p, sigmaNodeMap B p)` (`Main.tex:1542`). -/
theorem fderiv_comp_sigmaMap_single [Finite V] [DecidableEq V] (G : SimpleGraph V) (B : Set V)
    {p : ℝ} (hp : p ≠ 0) {σ₁ : G.edgeSet → ℝ} {σ₂ : InternalNode B → ℝ} (hσ₁ : ∀ e, σ₁ e ≠ 0)
    (hσ₂ : ∀ u, σ₂ u ≠ 0) {Φ : (G.edgeSet → ℝ) × (InternalNode B → ℝ) → ℝ}
    (hΦ : DifferentiableAt ℝ Φ (sigmaEdgeMap p σ₁, sigmaNodeMap B p σ₂)) :
    let Ψ := Φ ∘ Prod.map (sigmaEdgeMap (G := G) p) (sigmaNodeMap B p)
    DifferentiableAt ℝ Ψ (σ₁, σ₂) ∧ (∀ e : G.edgeSet, fderiv ℝ Ψ (σ₁, σ₂) (Pi.single e 1, 0) =
      (2 * (p - 2) / p) * |σ₁ e| ^ ((p - 4) / p) * Real.sign (σ₁ e) *
        fderiv ℝ Φ (sigmaEdgeMap p σ₁, sigmaNodeMap B p σ₂) (Pi.single e 1, 0)) ∧
    (∀ u : InternalNode B, fderiv ℝ Ψ (σ₁, σ₂) (0, Pi.single u 1) =
      (2 * (p - 2) / p) * |σ₂ u| ^ ((p - 4) / p) * Real.sign (σ₂ u) *
        fderiv ℝ Φ (sigmaEdgeMap p σ₁, sigmaNodeMap B p σ₂) (0, Pi.single u 1)) := by classical
  cases nonempty_fintype G.edgeSet; cases nonempty_fintype (InternalNode B); intro Ψ
  have hd₁ := (show HasFDerivAt (sigmaEdgeMap (G := G) p) _ σ₁ from hasFDerivAt_sigmaPi hp hσ₁).comp
    (σ₁, σ₂) (hasFDerivAt_fst (𝕜 := ℝ))
  have hd₂ := (show HasFDerivAt (sigmaNodeMap B p) _ σ₂ from hasFDerivAt_sigmaPi hp hσ₂).comp
    (σ₁, σ₂) (hasFDerivAt_snd (𝕜 := ℝ))
  have hdΨ : HasFDerivAt Ψ _ (σ₁, σ₂) := hΦ.hasFDerivAt.comp (σ₁, σ₂) (hd₁.prodMk hd₂)
  refine ⟨hdΨ.differentiableAt, fun e ↦ ?_, fun u ↦ ?_⟩ <;> (
    rw [hdΨ.fderiv, ContinuousLinearMap.comp_apply]
    refine (congrArg (fderiv ℝ Φ _) ?_).trans (by rw [map_smul, smul_eq_mul])
    simp [ContinuousLinearMap.prod_apply, clm_pi_proj_single]; rfl)
/-- Induced `(μ, ν)` time derivatives under `(σ₁, σ₂)` gradient flow (`Main.tex:1539-1558`). -/
theorem hasDerivAt_sigmaMap_gradient_flow [Finite V] [DecidableEq V] (G : SimpleGraph V) (B : Set V)
    {p : ℝ} (hp : 2 < p) {σ₁ : ℝ → G.edgeSet → ℝ} {σ₂ : ℝ → InternalNode B → ℝ} {t : ℝ}
    (hσ₁ : ∀ e, σ₁ t e ≠ 0) (hσ₂ : ∀ u, σ₂ t u ≠ 0) {Φ : (G.edgeSet → ℝ) × (InternalNode B → ℝ) → ℝ}
    (hΦ : DifferentiableAt ℝ Φ (sigmaEdgeMap p (σ₁ t), sigmaNodeMap B p (σ₂ t)))
    (hflow₁ : ∀ e, HasDerivAt (fun s ↦ σ₁ s e) (-fderiv ℝ (Φ ∘ Prod.map (sigmaEdgeMap p)
      (sigmaNodeMap B p)) (σ₁ t, σ₂ t) (Pi.single e 1, 0)) t)
    (hflow₂ : ∀ u, HasDerivAt (fun s ↦ σ₂ s u) (fderiv ℝ (Φ ∘ Prod.map (sigmaEdgeMap p)
      (sigmaNodeMap B p)) (σ₁ t, σ₂ t) (0, Pi.single u 1)) t) :
    (∀ e, HasDerivAt (fun s ↦ sigmaEdgeMap p (σ₁ s) e) (-4 * ((p - 2) / p) ^ 2 *
      (sigmaEdgeMap p (σ₁ t) e) ^ ((p - 4) / (p - 2)) * fderiv ℝ Φ (sigmaEdgeMap p (σ₁ t),
      sigmaNodeMap B p (σ₂ t)) (Pi.single e 1, 0)) t) ∧
    (∀ u, HasDerivAt (fun s ↦ sigmaNodeMap B p (σ₂ s) u) (4 * ((p - 2) / p) ^ 2 *
      (sigmaNodeMap B p (σ₂ t) u) ^ ((p - 4) / (p - 2)) * fderiv ℝ Φ (sigmaEdgeMap p (σ₁ t),
      sigmaNodeMap B p (σ₂ t)) (0, Pi.single u 1)) t) := by
  have hp0 : p ≠ 0 := by linarith
  obtain ⟨_, hc₁, hc₂⟩ := fderiv_comp_sigmaMap_single G B hp0 hσ₁ hσ₂ hΦ
  let q₀ := (sigmaEdgeMap p (σ₁ t), sigmaNodeMap B p (σ₂ t))
  refine ⟨fun e ↦ (show HasDerivAt (fun s ↦ sigmaEdgeMap p (σ₁ s) e) _ t from HasDerivAt.comp t
      (hasDerivAt_sigmaScalar hp0 (hσ₁ e)) (hflow₁ e)).congr_deriv (by
    rw [hc₁ e, sigmaEdgeMap_apply]
    linear_combination -fderiv ℝ Φ q₀ (Pi.single e 1, 0) * sigmaScalar_deriv_sq hp (hσ₁ e)),
    fun u ↦ (show HasDerivAt (fun s ↦ sigmaNodeMap B p (σ₂ s) u) _ t from HasDerivAt.comp t
      (hasDerivAt_sigmaScalar hp0 (hσ₂ u)) (hflow₂ u)).congr_deriv (by
    rw [hc₂ u, sigmaNodeMap_apply]
    linear_combination fderiv ℝ Φ q₀ (0, Pi.single u 1) * sigmaScalar_deriv_sq hp (hσ₂ u))⟩
/-! ### 2. $\delta$-Regularization, Explicit Euler, and Residual (`Main.tex:1578-1656`) -/
private lemma euler_scalar_pos {w α τ a b : ℝ} (hw : 0 < w) (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < w + τ * (w ^ α * (a / b) - w) := by
  rw [show w + τ * (w ^ α * (a / b) - w) = (1 - τ) * w + τ * (w ^ α * (a / b)) by ring]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hτ₁) hw)
    (mul_nonneg hτ₀ (mul_nonneg (Real.rpow_nonneg hw.le α) (div_nonneg ha hb)))
private lemma euler_scalar_nonneg {w α τ a b : ℝ} (hw : 0 < w) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ w + τ * (w ^ α * (a / b) - w) := by
  rw [show w + τ * (w ^ α * (a / b) - w) = (1 - τ) * w + τ * (w ^ α * (a / b)) by ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hτ₁) hw.le)
    (mul_nonneg hτ₀ (mul_nonneg (Real.rpow_nonneg hw.le α) (div_nonneg ha hb)))
section EulerDefsAndPositivity
variable [Fintype V]
/-- Explicit Euler edge-measure update `μ^{n+1}` (`Main.tex:1608-1614`). -/
noncomputable def eulerEdgeStep (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (p τ : ℝ)
    (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (lam : ℝ) (f : InternalNode B → ℝ) :
    G.edgeSet → ℝ := fun e ↦ μ e + τ * ((μ e) ^ ((p - 4) / (p - 2)) *
      ((edgeGradAbs G B ω f e) ^ 2 / (lam ^ 2 * weightedNodeNormSq B ν f)) - μ e)
lemma eulerEdgeStep_def (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (p τ : ℝ)
    (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (lam : ℝ) (f : InternalNode B → ℝ)
    (e : G.edgeSet) : eulerEdgeStep G B ω p τ μ ν lam f e = μ e + τ * ((μ e) ^ ((p - 4) / (p - 2)) *
      ((edgeGradAbs G B ω f e) ^ 2 / (lam ^ 2 * weightedNodeNormSq B ν f)) - μ e) := by rfl
theorem isNonnegEdgeMeasure_eulerEdgeStep {G : SimpleGraph V} (B : Set V) (ω : V → V → ℝ) (p : ℝ)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) {μ} (hμ : IsPosEdgeMeasure G μ) {ν}
    (hν : IsPosNodeWeight B ν) (lam : ℝ) (f : InternalNode B → ℝ) :
    IsNonnegEdgeMeasure G (eulerEdgeStep G B ω p τ μ ν lam f) := (isNonnegEdgeMeasure_iff G _).mpr
  fun e ↦ euler_scalar_nonneg ((isPosEdgeMeasure_iff G μ).mp hμ e) hτ₀ hτ₁ (sq_nonneg _)
    (mul_nonneg (sq_nonneg lam) (weightedNodeNormSq_nonneg hν.isNonnegNodeWeight f))
/-- Explicit Euler edge step preserves strict positivity for `0 ≤ τ < 1` (`Main.tex:1626`). -/
theorem isPosEdgeMeasure_eulerEdgeStep {G : SimpleGraph V} (B : Set V) (ω : V → V → ℝ) (p : ℝ)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) {μ} (hμ : IsPosEdgeMeasure G μ) {ν}
    (hν : IsPosNodeWeight B ν) (lam : ℝ) (f : InternalNode B → ℝ) :
    IsPosEdgeMeasure G (eulerEdgeStep G B ω p τ μ ν lam f) := (isPosEdgeMeasure_iff G _).mpr
  fun e ↦ euler_scalar_pos ((isPosEdgeMeasure_iff G μ).mp hμ e) hτ₀ hτ₁ (sq_nonneg _)
    (mul_nonneg (sq_nonneg lam) (weightedNodeNormSq_nonneg hν.isNonnegNodeWeight f))
section DecidableAdj
variable (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ)
/-- Regularization by `δ > 0` eliminates pencil degeneracy (`Main.tex:1578-1584`). -/
theorem degenerateKer_add_const_eq_bot (μ : G.edgeSet → ℝ) {ν} (hν : IsNonnegNodeWeight B ν)
    {δ : ℝ} (hδ : 0 < δ) : degenerateKer G B ω (fun e ↦ μ e + δ) (fun u ↦ ν u + δ) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf; ext u
  exact (mul_eq_zero.mp (((mem_degenerateKer_iff G B ω _ _ f).mp hf).2 u)).resolve_left
    (add_pos_of_nonneg_of_pos ((isNonnegNodeWeight_iff B ν).mp hν u) hδ).ne'
theorem wellDefinedSubspace_add_const_eq_top [Fintype (InternalNode B)] (μ : G.edgeSet → ℝ) {ν}
    (hν : IsNonnegNodeWeight B ν) {δ : ℝ} (hδ : 0 < δ) :
    wellDefinedSubspace G B ω (fun e ↦ μ e + δ) (fun u ↦ ν u + δ) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ (mem_wellDefinedSubspace_iff ..).mpr fun z hz ↦ by
    rw [degenerateKer_add_const_eq_bot G B ω μ hν hδ, Submodule.mem_bot] at hz; simp [hz]
/-- Explicit Euler internal-node weight update `ν^{n+1}` (`Main.tex:1616-1621`). -/
noncomputable def eulerNodeStep (p τ : ℝ) (μ : G.edgeSet → ℝ) (ν f : InternalNode B → ℝ) :
    InternalNode B → ℝ := fun u ↦ ν u + τ * ((ν u) ^ ((p - 4) / (p - 2)) * ((f u) ^ 2 /
    weightedGradNormSq G B ω μ f) - ν u)
lemma eulerNodeStep_def (p τ : ℝ) (μ : G.edgeSet → ℝ) (ν f : InternalNode B → ℝ)
    (u : InternalNode B) : eulerNodeStep G B ω p τ μ ν f u = ν u + τ *
      ((ν u) ^ ((p - 4) / (p - 2)) * ((f u) ^ 2 / weightedGradNormSq G B ω μ f) - ν u) := by rfl
/-- Relative $\ell^2$ eigenpair residual `\eqref{residual}` (`Main.tex:1649-1656`). -/
noncomputable def eigenpairResidual (p lam : ℝ) (f : InternalNode B → ℝ) : ℝ := by
  classical exact Real.sqrt (∑ u : InternalNode B, (pLaplacian G B ω p f u - lam ^ (p / 2) *
    signedPow (p - 1) (f u)) ^ 2) / Real.sqrt (∑ u : InternalNode B, (lam ^ (p / 2) *
    signedPow (p - 1) (f u)) ^ 2)
lemma eigenpairResidual_def (p lam : ℝ) (f : InternalNode B → ℝ) : eigenpairResidual G B ω p lam f =
    by classical exact Real.sqrt (∑ u : InternalNode B, (pLaplacian G B ω p f u - lam ^ (p / 2) *
      signedPow (p - 1) (f u)) ^ 2) / Real.sqrt (∑ u : InternalNode B, (lam ^ (p / 2) *
      signedPow (p - 1) (f u)) ^ 2) := by rfl
/-- Relative residual `\eqref{residual}` vanishes iff `(lam ^ (p / 2), f)` is a $p$-eigenpair. -/
theorem eigenpairResidual_eq_zero_iff (p : ℝ) {lam : ℝ} (hlam : 0 < lam) {f : InternalNode B → ℝ}
    (hf : f ≠ 0) : eigenpairResidual G B ω p lam f = 0 ↔
      IsPLaplacianEigenpair G B ω p (lam ^ (p / 2)) f := by
  rw [eigenpairResidual_def]; classical
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hf
  have hsp : signedPow (p - 1) (f u₀) ≠ 0 := by
    rw [signedPow_def]; exact mul_ne_zero (Real.rpow_pos_of_pos (abs_pos.mpr hu₀) _).ne' hu₀
  have hb : 0 < ∑ u : InternalNode B, (lam ^ (p / 2) * signedPow (p - 1) (f u)) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨u₀, Finset.mem_univ u₀, sq_pos_of_ne_zero
      (mul_ne_zero (Real.rpow_pos_of_pos hlam _).ne' hsp)⟩
  rw [div_eq_zero_iff, or_iff_left (Real.sqrt_pos.mpr hb).ne', Real.sqrt_eq_zero (Finset.sum_nonneg
    fun _ _ ↦ sq_nonneg _), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    isPLaplacianEigenpair_iff, and_iff_right hf]
  exact ⟨fun h u ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h u (Finset.mem_univ u))),
    fun h u _ ↦ sq_eq_zero_iff.mpr (sub_eq_zero.mpr (h u))⟩
end DecidableAdj
theorem isNonnegNodeWeight_eulerNodeStep {G : SimpleGraph V} [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) {μ} (hμ : IsPosEdgeMeasure G μ)
    {ν} (hν : IsPosNodeWeight B ν) (f : InternalNode B → ℝ) :
    IsNonnegNodeWeight B (eulerNodeStep G B ω p τ μ ν f) :=
  (isNonnegNodeWeight_iff B _).mpr fun u ↦ euler_scalar_nonneg ((isPosNodeWeight_iff B ν).mp hν u)
    hτ₀ hτ₁ (sq_nonneg _) (weightedGradNormSq_nonneg B ω hμ.isNonnegEdgeMeasure f)
/-- Explicit Euler node step preserves strict positivity for `0 ≤ τ < 1` (`Main.tex:1626`). -/
theorem isPosNodeWeight_eulerNodeStep {G : SimpleGraph V} [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) {μ} (hμ : IsPosEdgeMeasure G μ)
    {ν} (hν : IsPosNodeWeight B ν) (f : InternalNode B → ℝ) :
    IsPosNodeWeight B (eulerNodeStep G B ω p τ μ ν f) :=
  (isPosNodeWeight_iff B _).mpr fun u ↦ euler_scalar_pos ((isPosNodeWeight_iff B ν).mp hν u)
    hτ₀ hτ₁ (sq_nonneg _) (weightedGradNormSq_nonneg B ω hμ.isNonnegEdgeMeasure f)
end EulerDefsAndPositivity
/-! ### 3. Edge Divergence, $q$-Rayleigh Quotient, and Edge $q$-Eigenpairs (`Main.tex:1772-1787`) -/
/-- Subtype `\tilde{E}` of oriented edges `{e : V × V // D.Adj e.1 e.2}` of `D : Digraph V`. -/
abbrev OrientedEdge (D : Digraph V) : Type _ := {e : V × V // D.Adj e.1 e.2}
private lemma orientedIncidence_smul (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V)
    (c : ℝ) (f : InternalNode B → ℝ) : orientedIncidence G B ω D (c • f) =
      c • orientedIncidence G B ω D f := by
  ext e; simp only [orientedIncidence_def, Pi.smul_apply, smul_eq_mul, extendZero_smul,
    fullIncidence_smul]; split_ifs <;> ring
private lemma mul_signedPow_sub_one_eq_rpow {q t : ℝ} (hq : 0 < q) :
    t * signedPow (q - 1) t = |t| ^ q := (eq_or_ne t 0).elim
  (fun h ↦ by simp [h, Real.zero_rpow hq.ne']) fun ht ↦ by
    rw [signedPow_def, mul_left_comm, ← sq, ← sq_abs, ← Real.rpow_two,
      ← Real.rpow_add (abs_pos.mpr ht)]; ring_nf
private lemma signedPow_mul_eq (β c t : ℝ) : signedPow β (c * t) = signedPow β c * signedPow β t :=
  by rw [signedPow_def, signedPow_def, signedPow_def, abs_mul, Real.mul_rpow (abs_nonneg c)
    (abs_nonneg t)]; ring
private lemma hasFDerivAt_abs_rpow_clm_edge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {q : ℝ} (hq : 1 < q) (F : E) :
    HasFDerivAt (fun H : E ↦ |L H| ^ q) ((q * signedPow (q - 1) (L F)) • L) F := by
  let hd := hasDerivAt_abs_rpow (L F) hq
  rw [show q * |L F| ^ (q - 2) * L F = q * signedPow (q - 1) (L F) by rw [signedPow_def]; ring_nf]
    at hd; exact hd.comp_hasFDerivAt F L.hasFDerivAt
section FiniteDigraph
variable [Fintype V]
/-- The $q$-th power of the discrete $\ell^q$-norm on oriented edges `∑ e, |F e| ^ q`. -/
noncomputable def edgeLpNormPow (D : Digraph V) [DecidableRel D.Adj] (q : ℝ)
    (F : OrientedEdge D → ℝ) : ℝ := ∑ e : OrientedEdge D, |F e| ^ q
lemma edgeLpNormPow_def (D : Digraph V) [DecidableRel D.Adj] (q : ℝ) (F : OrientedEdge D → ℝ) :
    edgeLpNormPow D q F = ∑ e : OrientedEdge D, |F e| ^ q := by rfl
lemma edgeLpNormPow_eq_zero_iff {D : Digraph V} [DecidableRel D.Adj] {q : ℝ} (hq : 0 < q)
    {F : OrientedEdge D → ℝ} : edgeLpNormPow D q F = 0 ↔ F = 0 := by
  rw [edgeLpNormPow_def, Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
    Real.rpow_nonneg (abs_nonneg (F e)) q]
  exact ⟨fun h ↦ by ext e; simpa [hq.ne'] using h e (Finset.mem_univ e),
    fun h e _ ↦ by simp [h, Real.zero_rpow hq.ne']⟩
lemma edgeLpNormPow_pos_iff {D : Digraph V} [DecidableRel D.Adj] {q : ℝ} (hq : 0 < q)
    {F : OrientedEdge D → ℝ} : 0 < edgeLpNormPow D q F ↔ F ≠ 0 := by
  have hnn : 0 ≤ edgeLpNormPow D q F :=
    Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (abs_nonneg (F e)) q
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, ne_eq, edgeLpNormPow_eq_zero_iff hq]
section ExplicitGBωD
variable (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj]
/-- Oriented edge divergence `∇ᵀ F` mapping arc functions to internal-node functions. -/
noncomputable def edgeDiv (F : OrientedEdge D → ℝ) : InternalNode B → ℝ :=
  (orientedIncidenceMatrix G B ω D)ᵀ *ᵥ F
lemma edgeDiv_def (F : OrientedEdge D → ℝ) : edgeDiv G B ω D F =
    (orientedIncidenceMatrix G B ω D)ᵀ *ᵥ F := by rfl
theorem dotProduct_orientedIncidence_eq_edgeDiv [Fintype (InternalNode B)] (F : OrientedEdge D → ℝ)
    (g : InternalNode B → ℝ) : F ⬝ᵥ orientedIncidence G B ω D g = edgeDiv G B ω D F ⬝ᵥ g := by
  simp only [← orientedIncidenceMatrix_mulVec_eq, edgeDiv_def, dotProduct, Matrix.mulVec,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- The edge $q$-Rayleigh quotient `ℛ_q^E(F) = ‖∇ᵀ F‖_q^q / ‖F‖_q^q` (`Main.tex:1775`). -/
noncomputable def edgeQRayleigh (q : ℝ) (F : OrientedEdge D → ℝ) : ℝ :=
  nodeLpNormPow B q (edgeDiv G B ω D F) / edgeLpNormPow D q F
lemma edgeQRayleigh_def (q : ℝ) (F : OrientedEdge D → ℝ) : edgeQRayleigh G B ω D q F =
    nodeLpNormPow B q (edgeDiv G B ω D F) / edgeLpNormPow D q F := by rfl
/-- Edge $q$-eigenpair predicate `\eqref{eig_eq_on_edges}` (`Main.tex:1782-1787`). -/
def IsEdgeQEigenpair (q eta : ℝ) (F : OrientedEdge D → ℝ) : Prop := F ≠ 0 ∧ ∀ e : OrientedEdge D,
    orientedIncidence G B ω D (fun u ↦ signedPow (q - 1) (edgeDiv G B ω D F u)) e = eta * signedPow
    (q - 1) (F e)
@[simp, grind =] lemma isEdgeQEigenpair_iff (q eta : ℝ) (F : OrientedEdge D → ℝ) : IsEdgeQEigenpair
    G B ω D q eta F ↔ (F ≠ 0 ∧ ∀ e : OrientedEdge D, orientedIncidence G B ω D (fun u ↦ signedPow
    (q - 1) (edgeDiv G B ω D F u)) e = eta * signedPow (q - 1) (F e)) := by rfl
/-- Explicit Fréchet derivative of `edgeQRayleigh G B ω D q` at `F ≠ 0` for `1 < q`. -/
theorem hasFDerivAt_edgeQRayleigh {q : ℝ} (hq : 1 < q) {F : OrientedEdge D → ℝ} (hF : F ≠ 0) :
    HasFDerivAt (edgeQRayleigh G B ω D q) ((edgeLpNormPow D q F)⁻¹ • ((∑ e : OrientedEdge D, (q *
    orientedIncidence G B ω D (fun u ↦ signedPow (q - 1) (edgeDiv G B ω D F u)) e) • proj (R := ℝ)
    (φ := fun _ : OrientedEdge D ↦ ℝ) e) - edgeQRayleigh G B ω D q F • ∑ e : OrientedEdge D,
    (q * signedPow (q - 1) (F e)) • proj (R := ℝ) (φ := fun _ : OrientedEdge D ↦ ℝ) e)) F := by
  classical
  let g : InternalNode B → ℝ := fun u ↦ signedPow (q - 1) (edgeDiv G B ω D F u)
  let Lu (u : InternalNode B) : (OrientedEdge D → ℝ) →L[ℝ] ℝ := ∑ e,
    (orientedIncidenceMatrix G B ω D e u) • proj (R := ℝ) (φ := fun _ : OrientedEdge D ↦ ℝ) e
  have hLu : ∀ u H, Lu u H = edgeDiv G B ω D H u := fun u H ↦ by
    simp only [Lu, FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, edgeDiv_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hnum : HasFDerivAt (fun H ↦ nodeLpNormPow B q (edgeDiv G B ω D H))
      (∑ e, (q * orientedIncidence G B ω D g e) • proj (R := ℝ) (φ := fun _ ↦ ℝ) e) F := by
    refine (show HasFDerivAt _ (∑ u, (q * signedPow (q - 1) (Lu u F)) • Lu u) F by
      simp_rw [nodeLpNormPow_eq_sum, ← hLu]; exact HasFDerivAt.fun_sum fun u _ ↦
        hasFDerivAt_abs_rpow_clm_edge (Lu u) hq F).congr_fderiv ?_
    ext H; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hLu]
    have hp := congrArg (q * ·) (dotProduct_orientedIncidence_eq_edgeDiv G B ω D H g).symm
    simp only [dotProduct, Finset.mul_sum] at hp
    exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
      (hp.trans (Finset.sum_congr rfl fun _ _ ↦ by ring))
  have hden := ((edgeLpNormPow_pos_iff (zero_lt_one.trans hq)).mpr hF).ne'
  change HasFDerivAt (fun H ↦ nodeLpNormPow B q (edgeDiv G B ω D H) / edgeLpNormPow D q H) _ F
  simp_rw [div_eq_mul_inv]; refine (hnum.fun_mul ((hasDerivAt_inv hden).comp_hasFDerivAt F
    (HasFDerivAt.fun_sum fun e _ ↦ hasFDerivAt_abs_rpow_clm_edge (proj (R := ℝ) e) hq
    F))).congr_fderiv ?_
  ext H; simp only [add_apply, smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply, edgeQRayleigh_def]
  field_simp [hden]; ring
/-- Critical points of `edgeQRayleigh` on `{F | F ≠ 0}` coincide with edge $q$-eigenpairs. -/
theorem edgeQRayleigh_critical_iff_isEdgeQEigenpair {q : ℝ} (hq : 1 < q) {F : OrientedEdge D → ℝ}
    (hF : F ≠ 0) : HasFDerivAt (edgeQRayleigh G B ω D q) (0 : (OrientedEdge D → ℝ) →L[ℝ] ℝ) F ↔
      IsEdgeQEigenpair G B ω D q (edgeQRayleigh G B ω D q F) F := by
  classical
  have hq0 := zero_lt_one.trans hq; have hden := (edgeLpNormPow_pos_iff hq0).mpr hF
  have hd := hasFDerivAt_edgeQRayleigh G B ω D hq hF
  let g : InternalNode B → ℝ := fun u ↦ signedPow (q - 1) (edgeDiv G B ω D F u)
  refine ⟨fun hzero ↦ ⟨hF, fun e ↦ ?_⟩, fun heig ↦ hd.congr_fderiv ?_⟩
  · have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L (Pi.single e 1)) (hd.unique hzero)
    simp only [smul_apply, sub_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (edgeLpNormPow D q F)⁻¹ * q *
      (orientedIncidence G B ω D g e - edgeQRayleigh G B ω D q F * signedPow (q - 1) (F e)) =
      0)).resolve_left (mul_ne_zero (inv_ne_zero hden.ne') hq0.ne'))
  · ext H; simp only [smul_apply, sub_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [show (∑ e, q * orientedIncidence G B ω D g e * H e) = edgeQRayleigh G B ω D q F *
      ∑ e, q * signedPow (q - 1) (F e) * H e by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by rw [heig.2 e]; ring]; ring
end ExplicitGBωD
theorem IsEdgeQEigenpair.edgeQRayleigh_eq {G : SimpleGraph V} {B : Set V} {ω : V → V → ℝ}
    {D : Digraph V} [DecidableRel D.Adj] {q : ℝ} (hq : 0 < q) {eta : ℝ} {F : OrientedEdge D → ℝ}
    (hF : IsEdgeQEigenpair G B ω D q eta F) : edgeQRayleigh G B ω D q F = eta := by
  classical
  let g : InternalNode B → ℝ := fun u ↦ signedPow (q - 1) (edgeDiv G B ω D F u)
  have h1 : F ⬝ᵥ orientedIncidence G B ω D g = nodeLpNormPow B q (edgeDiv G B ω D F) := by
    rw [dotProduct_orientedIncidence_eq_edgeDiv, dotProduct, nodeLpNormPow_eq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_signedPow_sub_one_eq_rpow hq
  have h2 : F ⬝ᵥ orientedIncidence G B ω D g = eta * edgeLpNormPow D q F := by
    rw [dotProduct, edgeLpNormPow_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hF.2 e, ← mul_assoc, mul_comm (F e) eta, mul_assoc, mul_signedPow_sub_one_eq_rpow hq]
  rw [edgeQRayleigh_def, ← h1, h2]
  exact mul_div_cancel_right₀ _ ((edgeLpNormPow_pos_iff hq).mpr hF.1).ne'
theorem IsEdgeQEigenpair.eigenvalue_nonneg {G : SimpleGraph V} {B : Set V} {ω : V → V → ℝ}
    {D : Digraph V} [DecidableRel D.Adj] {q : ℝ} (hq : 0 < q) {eta : ℝ} {F : OrientedEdge D → ℝ}
    (hF : IsEdgeQEigenpair G B ω D q eta F) : 0 ≤ eta := by
  rw [← hF.edgeQRayleigh_eq hq, edgeQRayleigh_def, edgeLpNormPow_def]; exact div_nonneg
    (nodeLpNormPow_nonneg B q _) (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
end FiniteDigraph
/-! ### 4. Exact Node–Edge Conjugate Duality (`Main.tex:1790-1793`) -/
private lemma conj_sub_one_mul {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    (p - 1) * (q - 1) = 1 := by
  field_simp [(by linarith : p ≠ 0), (by linarith : q ≠ 0)] at hpq; linarith
private lemma conj_div_eq_sub_one {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    q / p = q - 1 := by rw [div_eq_iff (by linarith : p ≠ 0)]; linarith [conj_sub_one_mul hp hq hpq]
private lemma signedPow_comp_of_mul_eq_one {α β : ℝ} (hαβ : α * β = 1) (t : ℝ) :
    signedPow β (signedPow α t) = t := (eq_or_ne t 0).elim (fun h ↦ by simp [h]) fun ht ↦ by
  have habs := abs_pos.mpr ht
  rw [signedPow_def, show |signedPow α t| = |t| ^ α by rw [signedPow_def, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos habs _), ← Real.rpow_add_one habs.ne', sub_add_cancel],
    ← Real.rpow_mul habs.le, signedPow_def, ← mul_assoc, ← Real.rpow_add habs,
    show α * (β - 1) + (α - 1) = α * β - 1 by ring, hαβ, sub_self, Real.rpow_zero, one_mul]
/-- Forward duality map sending `f` to `|∇ f|^{p-2} ∇ f` on oriented edges (`Main.tex:1792`). -/
noncomputable def dualEdgeFunction (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V)
    (p : ℝ) (f : InternalNode B → ℝ) (e : OrientedEdge D) : ℝ :=
  signedPow (p - 1) (orientedIncidence G B ω D f e)
@[simp, grind =] lemma dualEdgeFunction_apply (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (D : Digraph V) (p : ℝ) (f : InternalNode B → ℝ) (e : OrientedEdge D) :
    dualEdgeFunction G B ω D p f e = signedPow (p - 1) (orientedIncidence G B ω D f e) := by rfl
section FiniteDuality
variable [Fintype V]
/-- Reverse duality map sending `F` to `|∇ᵀ F|^{q-2} ∇ᵀ F` on internal nodes (`Main.tex:1792`). -/
noncomputable def dualNodeFunction (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V)
    [DecidableRel D.Adj] (q : ℝ) (F : OrientedEdge D → ℝ) (u : InternalNode B) : ℝ :=
  signedPow (q - 1) (edgeDiv G B ω D F u)
@[simp, grind =] lemma dualNodeFunction_apply (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (D : Digraph V) [DecidableRel D.Adj] (q : ℝ) (F : OrientedEdge D → ℝ) (u : InternalNode B) :
    dualNodeFunction G B ω D q F u = signedPow (q - 1) (edgeDiv G B ω D F u) := by rfl
theorem dualEdgeFunction_dualNodeFunction {G : SimpleGraph V} {B : Set V} {ω : V → V → ℝ}
    {D : Digraph V} [DecidableRel D.Adj] {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {eta : ℝ} {F : OrientedEdge D → ℝ}
    (hF : IsEdgeQEigenpair G B ω D q eta F) :
    dualEdgeFunction G B ω D p (dualNodeFunction G B ω D q F) = (eta ^ (p / q)) • F := by
  ext e; rw [dualEdgeFunction_apply]; unfold dualNodeFunction; rw [hF.2 e, signedPow_mul_eq,
    signedPow_of_nonneg (sub_pos.mpr hp) (hF.eigenvalue_nonneg (by linarith)),
    signedPow_comp_of_mul_eq_one (conj_sub_one_mul hq hp (by linarith)),
    conj_div_eq_sub_one hq hp (by linarith), Pi.smul_apply, smul_eq_mul]
section DecidableGraphDuality
variable {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V} {ω : V → V → ℝ}
  {D : Digraph V} [DecidableRel D.Adj]
theorem dualNodeFunction_dualEdgeFunction (hω : ∀ x y, ω x y = ω y x) (hD : D.IsOrientationOf G)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) {lam : ℝ}
    {f : InternalNode B → ℝ} (hf : IsPLaplacianEigenpair G B ω p lam f) :
    dualNodeFunction G B ω D q (dualEdgeFunction G B ω D p f) = (lam ^ (q / p)) • f := by
  ext u; rw [dualNodeFunction_apply, edgeDiv_def]; unfold dualEdgeFunction
  rw [← pLaplacian_eq_orientedIncidence G B hω hD p f u, hf.eq u, signedPow_mul_eq,
    signedPow_of_nonneg (sub_pos.mpr hq) (hf.eigenvalue_nonneg hω (by linarith)),
    signedPow_comp_of_mul_eq_one (conj_sub_one_mul hp hq hpq), conj_div_eq_sub_one hp hq hpq,
    Pi.smul_apply, smul_eq_mul]
/-- Forward node-to-edge conjugate duality (`Main.tex:1791-1792`). -/
theorem edgeQEigenpair_of_pLaplacianEigenpair (hω : ∀ x y, ω x y = ω y x)
    (hD : D.IsOrientationOf G) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {lam : ℝ} {f : InternalNode B → ℝ} (hf : IsPLaplacianEigenpair G B ω p lam f) (hlam : lam ≠ 0) :
    IsEdgeQEigenpair G B ω D q (lam ^ (q / p)) (dualEdgeFunction G B ω D p f) ∧
      lam ^ (q / p) ≠ 0 := by
  have hpow : lam ^ (q / p) ≠ 0 := (Real.rpow_pos_of_pos (lt_of_le_of_ne
    (hf.eigenvalue_nonneg hω (by linarith)) (Ne.symm hlam)) _).ne'
  have hrt := dualNodeFunction_dualEdgeFunction hω hD hp hq hpq hf
  refine ⟨⟨fun h0 ↦ hf.ne_zero ((smul_eq_zero.mp (hrt.symm.trans (by rw [h0]; ext; simp
    [dualNodeFunction_apply, edgeDiv_def]))).resolve_left hpow), fun e ↦ ?_⟩, hpow⟩
  change orientedIncidence G B ω D (dualNodeFunction G B ω D q (dualEdgeFunction G B ω D p f)) e = _
  rw [hrt, orientedIncidence_smul, Pi.smul_apply, smul_eq_mul, dualEdgeFunction_apply,
    signedPow_comp_of_mul_eq_one (conj_sub_one_mul hp hq hpq)]
/-- Reverse edge-to-node conjugate duality (`Main.tex:1792-1793`). -/
theorem pLaplacianEigenpair_of_edgeQEigenpair (hω : ∀ x y, ω x y = ω y x)
    (hD : D.IsOrientationOf G) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {eta : ℝ} {F : OrientedEdge D → ℝ} (hF : IsEdgeQEigenpair G B ω D q eta F) (heta : eta ≠ 0) :
    IsPLaplacianEigenpair G B ω p (eta ^ (p / q)) (dualNodeFunction G B ω D q F) ∧
      eta ^ (p / q) ≠ 0 := by
  have hqp : 1 / q + 1 / p = 1 := (by linarith)
  have hpow : eta ^ (p / q) ≠ 0 := (Real.rpow_pos_of_pos (lt_of_le_of_ne
    (hF.eigenvalue_nonneg (by linarith)) (Ne.symm heta)) _).ne'
  have hrt := dualEdgeFunction_dualNodeFunction hp hq hpq hF
  refine ⟨(isPLaplacianEigenpair_iff G B ω p _ _).mpr ⟨fun h0 ↦ hF.1 ((smul_eq_zero.mp
    (hrt.symm.trans (by rw [h0]; ext; simp [dualEdgeFunction_apply,
      orientedIncidence_def]))).resolve_left hpow), fun u ↦ ?_⟩, hpow⟩
  rw [pLaplacian_eq_orientedIncidence G B hω hD p]; change ((orientedIncidenceMatrix G B ω D)ᵀ *ᵥ
    dualEdgeFunction G B ω D p (dualNodeFunction G B ω D q F)) u = _
  rw [hrt, Matrix.mulVec_smul, ← edgeDiv_def, Pi.smul_apply, smul_eq_mul, dualNodeFunction_apply,
    signedPow_comp_of_mul_eq_one (conj_sub_one_mul hq hp hqp)]
/-- Conjugate spectral equivalence between positive node $p$- and edge $q$-eigenvalues. -/
theorem exists_isPLaplacianEigenpair_iff_exists_isEdgeQEigenpair (hω : ∀ x y, ω x y = ω y x)
    (hD : D.IsOrientationOf G) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {lam : ℝ} (hlam : 0 < lam) : (∃ f, IsPLaplacianEigenpair G B ω p lam f) ↔
      (∃ F, IsEdgeQEigenpair G B ω D q (lam ^ (q / p)) F) :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨_, (edgeQEigenpair_of_pLaplacianEigenpair hω hD hp hq hpq hf hlam.ne').1⟩,
    fun ⟨F, hF⟩ ↦ ⟨_, (by rw [← Real.rpow_mul hlam.le, show q / p * (p / q) = 1 by
      field_simp [(by linarith : p ≠ 0), (by linarith : q ≠ 0)], Real.rpow_one] :
      (lam ^ (q / p)) ^ (p / q) = lam) ▸ (pLaplacianEigenpair_of_edgeQEigenpair hω hD hp hq
        hpq hF (Real.rpow_pos_of_pos hlam _).ne').1⟩⟩
end DecidableGraphDuality
end FiniteDuality
/-! ### 5. Generalized Edge Eigenpairs and Edge Spectral Energy (`Main.tex:1794-1815`) -/
/-- Canonical bijection between `OrientedEdge D` and `G.edgeSet` when `D.IsOrientationOf G`. -/
noncomputable def arcEquivEdgeSet {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G) :
    OrientedEdge D ≃ G.edgeSet :=
  Equiv.ofBijective (fun e ↦ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr (hD.adj_of_adj e.2)⟩)
    ⟨fun e₁ e₂ heq ↦ (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim
      (fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2))
      (fun ⟨h1, h2⟩ ↦ absurd (h1 ▸ h2 ▸ e₂.2) (hD.isOriented.not_adj_symm e₁.2)),
    fun ⟨s, hs⟩ ↦ by induction s using Sym2.ind with | _ u v =>
      exact (hD.adj_or_adj_of_adj (G.mem_edgeSet.mp hs)).elim (fun h ↦ ⟨⟨(u, v), h⟩, rfl⟩)
        (fun h ↦ ⟨⟨(v, u), h⟩, Subtype.ext Sym2.eq_swap⟩)⟩
lemma arcEquivEdgeSet_apply {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G)
    (e : OrientedEdge D) : arcEquivEdgeSet hD e = ⟨s(e.1.1, e.1.2),
      G.mem_edgeSet.mpr (hD.adj_of_adj e.2)⟩ := by rfl
private lemma rpow_sub_two_mul_eq (q x : ℝ) : |x| ^ (q - 2) * x = signedPow (q - 1) x := by
  rw [signedPow_def, show q - 1 - 1 = q - 2 by ring]
/-- Induced edge measure `μ_F(s) = |F(s)|^{q - 2}` on `G.edgeSet` under an orientation `hD`. -/
noncomputable def inducedEdgeMeasureOfArc {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) (q : ℝ) (F : OrientedEdge D → ℝ) : G.edgeSet → ℝ :=
  fun s ↦ |F ((arcEquivEdgeSet hD).symm s)| ^ (q - 2)
@[simp, grind =] lemma inducedEdgeMeasureOfArc_arcEquivEdgeSet {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) (q : ℝ) (F : OrientedEdge D → ℝ) (e : OrientedEdge D) :
    inducedEdgeMeasureOfArc hD q F (arcEquivEdgeSet hD e) = |F e| ^ (q - 2) := by
  change |F ((arcEquivEdgeSet hD).symm (arcEquivEdgeSet hD e))| ^ (q - 2) = _; simp
private lemma kkt_power_solve {q w x D mult : ℝ} (hq : 2 < q) (hw : 0 ≤ w) (hD : 0 < D)
    (hm_nn : 0 ≤ mult) (hm_comp : mult * w = 0) (heq : w ^ (2 / (q - 2)) - x ^ 2 / D - mult = 0) :
    w = D ^ (-((q - 2) / 2)) * |x| ^ (q - 2) := by
  have hq2 : 0 < q - 2 := by linarith
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · rw [Real.zero_rpow (div_pos two_pos hq2).ne'] at heq
    simp [sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith [div_nonneg (sq_nonneg x) hD.le] :
      x ^ 2 / D = 0)).resolve_right hD.ne'), Real.zero_rpow hq2.ne']
  · have hm0 : mult = 0 := (mul_eq_zero.mp hm_comp).resolve_right hw_pos.ne'
    nth_rw 1 [show w = (w ^ (2 / (q - 2))) ^ ((q - 2) / 2) by rw [← Real.rpow_mul hw,
      show 2 / (q - 2) * ((q - 2) / 2) = 1 by field_simp [hq2.ne'], Real.rpow_one]]
    rw [show w ^ (2 / (q - 2)) = |x| ^ (2 : ℝ) * D⁻¹ by rw [show w ^ (2 / (q - 2)) = x ^ 2 / D by
        linarith, ← sq_abs, Real.rpow_two, div_eq_mul_inv], Real.mul_rpow (Real.rpow_nonneg
      (abs_nonneg x) _) (inv_nonneg.mpr hD.le), ← Real.rpow_mul (abs_nonneg x),
      Real.inv_rpow hD.le, ← Real.rpow_neg hD.le, mul_comm]; congr 2; ring
section FiniteEdgeOps
variable [Fintype V]
/-- Linear `ν`-weighted edge operator `∇ diag(ν) ∇ᵀ F` on oriented edges (`Main.tex:1807`). -/
noncomputable def edgeWeightedOperator (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (D : Digraph V) [DecidableRel D.Adj] (ν : InternalNode B → ℝ) (F : OrientedEdge D → ℝ) :
    OrientedEdge D → ℝ := orientedIncidence G B ω D (fun u ↦ ν u * edgeDiv G B ω D F u)
lemma edgeWeightedOperator_def (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V)
    [DecidableRel D.Adj] (ν : InternalNode B → ℝ) (F : OrientedEdge D → ℝ) :
    edgeWeightedOperator G B ω D ν F =
      orientedIncidence G B ω D (fun u ↦ ν u * edgeDiv G B ω D F u) := by rfl
lemma edgeDiv_add (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V)
    [DecidableRel D.Adj] (F₁ F₂ : OrientedEdge D → ℝ) :
    edgeDiv G B ω D (F₁ + F₂) = edgeDiv G B ω D F₁ + edgeDiv G B ω D F₂ := by
  simp [edgeDiv_def, Matrix.mulVec_add]
lemma edgeDiv_smul (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V)
    [DecidableRel D.Adj] (c : ℝ) (F : OrientedEdge D → ℝ) :
    edgeDiv G B ω D (c • F) = c • edgeDiv G B ω D F := by
  simp [edgeDiv_def, Matrix.mulVec_smul]
@[simp] lemma edgeDiv_zero (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V)
    [DecidableRel D.Adj] : edgeDiv G B ω D 0 = 0 := by simp [edgeDiv_def]
lemma edgeWeightedOperator_add (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V)
    [DecidableRel D.Adj] (ν : InternalNode B → ℝ) (F₁ F₂ : OrientedEdge D → ℝ) :
    edgeWeightedOperator G B ω D ν (F₁ + F₂) =
      edgeWeightedOperator G B ω D ν F₁ + edgeWeightedOperator G B ω D ν F₂ := by
  ext e
  have hf : (fun u ↦ ν u * edgeDiv G B ω D (F₁ + F₂) u) =
      (fun u ↦ ν u * edgeDiv G B ω D F₁ u) + (fun u ↦ ν u * edgeDiv G B ω D F₂ u) := by
    ext u; simp [edgeDiv_add, mul_add]
  simp only [edgeWeightedOperator_def, hf, orientedIncidence_def, Pi.add_apply,
    fullIncidence_def, extendZero_add]
  split_ifs <;> ring
lemma edgeWeightedOperator_smul (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V)
    [DecidableRel D.Adj] (ν : InternalNode B → ℝ) (c : ℝ) (F : OrientedEdge D → ℝ) :
    edgeWeightedOperator G B ω D ν (c • F) = c • edgeWeightedOperator G B ω D ν F := by
  ext e
  have hf : (fun u ↦ ν u * edgeDiv G B ω D (c • F) u) =
      c • (fun u ↦ ν u * edgeDiv G B ω D F u) := by
    ext u; simp [edgeDiv_smul, smul_eq_mul]; ring
  simp only [edgeWeightedOperator_def, hf, orientedIncidence_def, Pi.smul_apply, smul_eq_mul,
    fullIncidence_def, extendZero_smul]
  split_ifs <;> ring
@[simp] lemma edgeWeightedOperator_zero (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (D : Digraph V) [DecidableRel D.Adj] (ν : InternalNode B → ℝ) :
    edgeWeightedOperator G B ω D ν 0 = 0 := by
  simpa using edgeWeightedOperator_smul G B ω D ν 0 0
lemma dotProduct_edgeWeightedOperator_eq (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (D : Digraph V) [DecidableRel D.Adj] (ν : InternalNode B → ℝ) (H F : OrientedEdge D → ℝ) :
    H ⬝ᵥ edgeWeightedOperator G B ω D ν F =
      weightedNodeBilin B ν (edgeDiv G B ω D H) (edgeDiv G B ω D F) := by classical
  rw [edgeWeightedOperator_def, dotProduct_orientedIncidence_eq_edgeDiv, dotProduct,
    weightedNodeBilin_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Weighted squared $\ell^2$-seminorm `∑ e, μ(e) * F(e)^2` on oriented edges. -/
noncomputable def weightedArcNormSq (G : SimpleGraph V) [DecidableRel G.Adj] (D : Digraph V)
    [DecidableRel D.Adj] (μ : G.edgeSet → ℝ) (F : OrientedEdge D → ℝ) : ℝ := ∑ e : OrientedEdge D,
    if h : G.Adj e.1.1 e.1.2 then μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * (F e) ^ 2 else 0
lemma weightedArcNormSq_def (G : SimpleGraph V) [DecidableRel G.Adj] (D : Digraph V)
    [DecidableRel D.Adj] (μ : G.edgeSet → ℝ) (F : OrientedEdge D → ℝ) :
    weightedArcNormSq G D μ F = ∑ e : OrientedEdge D, if h : G.Adj e.1.1 e.1.2 then
      μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * (F e) ^ 2 else 0 := by rfl
/-- Generalized `(ν, μ)` edge eigenpair predicate `∇ diag(ν) ∇ᵀ F = eta * μ ⊙ F`. -/
def IsEdgeWeightedEigenpair (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ)
    (D : Digraph V) [DecidableRel D.Adj] (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ)
    (eta : ℝ) (F : OrientedEdge D → ℝ) : Prop := F ≠ 0 ∧ ∀ e : OrientedEdge D,
    edgeWeightedOperator G B ω D ν F e =
      if h : G.Adj e.1.1 e.1.2 then eta * μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * F e else 0
@[simp, grind =] lemma isEdgeWeightedEigenpair_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj] (ν : InternalNode B → ℝ)
    (μ : G.edgeSet → ℝ) (eta : ℝ) (F : OrientedEdge D → ℝ) :
    IsEdgeWeightedEigenpair G B ω D ν μ eta F ↔ (F ≠ 0 ∧ ∀ e : OrientedEdge D,
      edgeWeightedOperator G B ω D ν F e = if h : G.Adj e.1.1 e.1.2 then
        eta * μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * F e else 0) := by rfl
section DecidableGraphAndDigraph
variable {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V} {ω : V → V → ℝ}
  {D : Digraph V} [DecidableRel D.Adj]
lemma weightedArcNormSq_eq_sum (hD : D.IsOrientationOf G) (μ : G.edgeSet → ℝ)
    (F : OrientedEdge D → ℝ) : weightedArcNormSq G D μ F =
      ∑ e : OrientedEdge D, μ (arcEquivEdgeSet hD e) * (F e) ^ 2 := by
  rw [weightedArcNormSq_def]
  exact Finset.sum_congr rfl fun e _ ↦ by simp [arcEquivEdgeSet_apply, hD.adj_of_adj e.2]
lemma isEdgeWeightedEigenpair_iff_of_isOrientationOf (hD : D.IsOrientationOf G)
    (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ) (eta : ℝ) (F : OrientedEdge D → ℝ) :
    IsEdgeWeightedEigenpair G B ω D ν μ eta F ↔ F ≠ 0 ∧ ∀ e : OrientedEdge D,
      edgeWeightedOperator G B ω D ν F e = eta * μ (arcEquivEdgeSet hD e) * F e :=
  and_congr_right' (forall_congr' fun e ↦ by simp [arcEquivEdgeSet_apply, hD.adj_of_adj e.2])
lemma IsEdgeWeightedEigenpair.ne_zero {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ} {eta : ℝ}
    {F : OrientedEdge D → ℝ} (hF : IsEdgeWeightedEigenpair G B ω D ν μ eta F) : F ≠ 0 := hF.1
lemma IsEdgeWeightedEigenpair.eq {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ} {eta : ℝ}
    {F : OrientedEdge D → ℝ} (hF : IsEdgeWeightedEigenpair G B ω D ν μ eta F)
    (e : OrientedEdge D) : edgeWeightedOperator G B ω D ν F e =
      if h : G.Adj e.1.1 e.1.2 then eta * μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr h⟩ * F e else 0 :=
  hF.2 e
lemma IsEdgeWeightedEigenpair.smul {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ} {eta : ℝ}
    {F : OrientedEdge D → ℝ} (hF : IsEdgeWeightedEigenpair G B ω D ν μ eta F) {c : ℝ}
    (hc : c ≠ 0) : IsEdgeWeightedEigenpair G B ω D ν μ eta (c • F) := by
  refine ⟨smul_ne_zero hc hF.ne_zero, fun e ↦ ?_⟩
  rw [edgeWeightedOperator_smul, Pi.smul_apply, smul_eq_mul, hF.eq e]
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
  · simp
lemma IsEdgeWeightedEigenpair.weightedNodeNormSq_eq {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ}
    {eta : ℝ} {F : OrientedEdge D → ℝ} (hF : IsEdgeWeightedEigenpair G B ω D ν μ eta F) :
    weightedNodeNormSq B ν (edgeDiv G B ω D F) = eta * weightedArcNormSq G D μ F := by
  have h1 := dotProduct_edgeWeightedOperator_eq G B ω D ν F F; rw [weightedNodeBilin_self] at h1
  rw [← h1, dotProduct, weightedArcNormSq_def, Finset.mul_sum]; refine Finset.sum_congr rfl
    fun e _ ↦ ?_; rw [hF.2 e]; split_ifs <;> ring
/-- Constrained `(ν_F, μ_F)` edge generalized eigenvalue characterization of `IsEdgeQEigenpair`. -/
theorem isEdgeQEigenpair_iff_constrained_edgeWeightedEigenpair (hD : D.IsOrientationOf G) (q : ℝ)
    {eta : ℝ} {F : OrientedEdge D → ℝ} : IsEdgeQEigenpair G B ω D q eta F ↔
      ∃ ν μ, IsNonnegNodeWeight B ν ∧ IsNonnegEdgeMeasure G μ ∧
        IsEdgeWeightedEigenpair G B ω D ν μ eta F ∧
        ν = inducedNodeWeight B q (edgeDiv G B ω D F) ∧ μ = inducedEdgeMeasureOfArc hD q F := by
  have hfun : (fun u ↦ inducedNodeWeight B q (edgeDiv G B ω D F) u * edgeDiv G B ω D F u) =
      fun u ↦ signedPow (q - 1) (edgeDiv G B ω D F u) :=
    funext fun u ↦ by rw [inducedNodeWeight_def, rpow_sub_two_mul_eq]
  rw [isEdgeQEigenpair_iff]; refine ⟨fun ⟨hne, heq⟩ ↦ ⟨_, _,
    isNonnegNodeWeight_inducedNodeWeight B q _, (isNonnegEdgeMeasure_iff G _).mpr fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _, (isEdgeWeightedEigenpair_iff_of_isOrientationOf hD _ _ eta
      F).mpr ⟨hne, fun e ↦ by rw [edgeWeightedOperator_def, hfun, heq e, Equiv.symm_apply_apply,
      mul_assoc, rpow_sub_two_mul_eq]⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, hwig, rfl, rfl⟩; obtain ⟨hne, heq⟩ :=
    (isEdgeWeightedEigenpair_iff_of_isOrientationOf hD _ _ eta F).mp hwig
  exact ⟨hne, fun e ↦ by have he := heq e; rwa [edgeWeightedOperator_def, hfun,
    inducedEdgeMeasureOfArc_arcEquivEdgeSet, mul_assoc, rpow_sub_two_mul_eq] at he⟩
/-- Hellmann–Feynman directional derivative of `(eta t)⁻¹` (`Main.tex:698-712, 1798-1812`). -/
theorem hasDerivAt_inv_eigenvalue_of_edgeWeightedEigenpair [Fintype (InternalNode B)]
    (hD : D.IsOrientationOf G) {ν : ℝ → InternalNode B → ℝ} {ν' : InternalNode B → ℝ}
    {μ : ℝ → G.edgeSet → ℝ} {μ' : G.edgeSet → ℝ} {eta : ℝ → ℝ} {eta' : ℝ}
    {F : ℝ → OrientedEdge D → ℝ} {F' : OrientedEdge D → ℝ}
    (hν : ∀ u, HasDerivAt (fun t ↦ ν t u) (ν' u) 0) (hμ : ∀ s, HasDerivAt (fun t ↦ μ t s) (μ' s) 0)
    (heta : HasDerivAt eta eta' 0) (hF : ∀ e, HasDerivAt (fun t ↦ F t e) (F' e) 0)
    (heig : ∀ t, IsEdgeWeightedEigenpair G B ω D (ν t) (μ t) (eta t) (F t)) (heta₀ : 0 < eta 0)
    (harc₀ : 0 < weightedArcNormSq G D (μ 0) (F 0)) : HasDerivAt (fun t ↦ (eta t)⁻¹)
      (-(∑ u, ν' u * (edgeDiv G B ω D (F 0) u) ^ 2) / ((eta 0) ^ 2 * weightedArcNormSq G D (μ 0)
        (F 0)) + (∑ e, μ' (arcEquivEdgeSet hD e) * (F 0 e) ^ 2) /
        weightedNodeNormSq B (ν 0) (edgeDiv G B ω D (F 0))) 0 := by
  let dF := fun t ↦ edgeDiv G B ω D (F t); let dF' := edgeDiv G B ω D F'
  let φ := arcEquivEdgeSet hD
  have hdd : ∀ u, HasDerivAt (fun t ↦ dF t u) (dF' u) 0 := fun u ↦ by
    simp only [dF, dF', edgeDiv_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact HasDerivAt.fun_sum fun e _ ↦ (hF e).const_mul _
  have hlhs : HasDerivAt (fun t ↦ weightedNodeNormSq B (ν t) (dF t))
      (∑ u, (ν' u * (dF 0 u) ^ 2 + 2 * (ν 0 u * dF 0 u * dF' u))) 0 := by
    simp_rw [weightedNodeNormSq_eq_sum]
    exact HasDerivAt.fun_sum fun u _ ↦ ((hν u).mul ((hdd u).pow 2)).congr_deriv (by simp; ring)
  have harc : HasDerivAt (fun t ↦ weightedArcNormSq G D (μ t) (F t))
      (∑ e, (μ' (φ e) * (F 0 e) ^ 2 + 2 * (μ 0 (φ e) * F 0 e * F' e))) 0 := by
    simp_rw [weightedArcNormSq_eq_sum hD]
    exact HasDerivAt.fun_sum fun e _ ↦ ((hμ (φ e)).mul ((hF e).pow 2)).congr_deriv (by simp; ring)
  have hd_eq := ((funext fun t ↦ (heig t).weightedNodeNormSq_eq) ▸ hlhs).unique (heta.mul harc)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hd_eq
  have hcancel : (∑ u, ν 0 u * dF 0 u * dF' u) = eta 0 * ∑ e, μ 0 (φ e) * F 0 e * F' e := by
    have hp := dotProduct_edgeWeightedOperator_eq G B ω D (ν 0) F' (F 0)
    simp only [weightedNodeBilin_eq_sum, dotProduct, Finset.mul_sum,
      ((isEdgeWeightedEigenpair_iff_of_isOrientationOf hD _ _ _ _).mp (heig 0)).2] at hp ⊢
    exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
      (hp.symm.trans (Finset.sum_congr rfl fun _ _ ↦ by ring))
  refine (heta.inv heta₀.ne').congr_deriv ?_; rw [(heig 0).weightedNodeNormSq_eq]
  field_simp [harc₀.ne', heta₀.ne']; linarith
/-- Edge energy KKT solutions (`2 < q`) yield edge $q$-eigenpairs (`Main.tex:1798-1812`). -/
theorem edgeQEigenpair_of_edgeKKT (hD : D.IsOrientationOf G) {q : ℝ} (hq : 2 < q) {ν}
    (hν : IsNonnegNodeWeight B ν) {μ} (hμ : IsNonnegEdgeMeasure G μ) {eta : ℝ} (heta : 0 < eta) {F}
    (harc : 0 < weightedArcNormSq G D μ F) (heig : IsEdgeWeightedEigenpair G B ω D ν μ eta F)
    {c : InternalNode B → ℝ} (hc_nn : ∀ u, 0 ≤ c u) (hc_comp : ∀ u, c u * ν u = 0)
    (hc_eq : ∀ u, -((edgeDiv G B ω D F u) ^ 2 / (eta ^ 2 * weightedArcNormSq G D μ F)) +
      (ν u) ^ (2 / (q - 2)) - c u = 0) {s : G.edgeSet → ℝ} (hs_nn : ∀ e, 0 ≤ s e)
    (hs_comp : ∀ e, s e * μ e = 0) (hs_eq : ∀ e, (F e) ^ 2 /
      weightedNodeNormSq B ν (edgeDiv G B ω D F) - (μ (arcEquivEdgeSet hD e)) ^ (2 / (q - 2)) +
      s (arcEquivEdgeSet hD e) = 0) : IsEdgeQEigenpair G B ω D q (eta ^ (q / 2)) F := by
  let dF := edgeDiv G B ω D F; set A := weightedArcNormSq G D μ F
  set N := weightedNodeNormSq B ν dF
  have hN_eq : N = eta * A := heig.weightedNodeNormSq_eq; have hN_pos := hN_eq ▸ mul_pos heta harc
  have hDA := mul_pos (sq_pos_of_pos heta) harc
  have hν_eq : ∀ u, ν u = (eta ^ 2 * A) ^ (-((q - 2) / 2)) * |dF u| ^ (q - 2) := fun u ↦
    kkt_power_solve hq ((isNonnegNodeWeight_iff B ν).mp hν u) hDA (hc_nn u) (hc_comp u)
      (by linarith [hc_eq u])
  have hμ_eq : ∀ e, μ (arcEquivEdgeSet hD e) = N ^ (-((q - 2) / 2)) * |F e| ^ (q - 2) := fun e ↦
    kkt_power_solve hq ((isNonnegEdgeMeasure_iff G μ).mp hμ _) hN_pos (hs_nn _) (hs_comp _)
      (by linarith [hs_eq e])
  obtain ⟨hF_ne, hw_eq⟩ := (isEdgeWeightedEigenpair_iff_of_isOrientationOf hD ν μ eta F).mp heig
  refine ⟨hF_ne, fun e ↦ ?_⟩; have he := hw_eq e
  have hfun : (fun u ↦ ν u * dF u) = ((eta ^ 2 * A) ^ (-((q - 2) / 2))) •
      fun u ↦ signedPow (q - 1) (dF u) := funext fun u ↦ by
    rw [hν_eq u, Pi.smul_apply, smul_eq_mul, mul_assoc, rpow_sub_two_mul_eq]
  rw [edgeWeightedOperator_def, hfun, orientedIncidence_smul, Pi.smul_apply, smul_eq_mul, hμ_eq e,
    mul_assoc, mul_assoc, rpow_sub_two_mul_eq, ← mul_assoc] at he
  have hratio : eta * N ^ (-((q - 2) / 2)) / (eta ^ 2 * A) ^ (-((q - 2) / 2)) = eta ^ (q / 2) := by
    rw [hN_eq, Real.mul_rpow heta.le harc.le, Real.mul_rpow (sq_nonneg eta) harc.le, ← mul_assoc,
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos harc _).ne', ← Real.rpow_two eta,
      ← Real.rpow_mul heta.le]; nth_rw 1 [← Real.rpow_one eta]
    rw [← Real.rpow_add heta, ← Real.rpow_sub heta]; congr 1; ring
  rw [← hratio, div_mul_eq_mul_div, eq_div_iff (Real.rpow_pos_of_pos hDA _).ne']; linarith
end DecidableGraphAndDigraph
end FiniteEdgeOps
/-- Concrete non-vacuity witness on `Fin 2` (`B = {0}`, `p = 3 / 2`, `q = 3`). -/
theorem exists_fin_two_edgeKKT_and_duality :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (B : Set (Fin 2)) (ω : Fin 2 → Fin 2 → ℝ)
      (D : Digraph (Fin 2)) (_ : DecidableRel D.Adj) (ν : InternalNode B → ℝ) (μ : G.edgeSet → ℝ)
      (F : OrientedEdge D → ℝ), D.IsOrientationOf G ∧ IsEdgeWeightedEigenpair G B ω D ν μ 1 F ∧
      IsEdgeQEigenpair G B ω D 3 1 F ∧
      IsPLaplacianEigenpair G B ω (3 / 2 : ℝ) 1 (dualNodeFunction G B ω D 3 F) := by
  let G : SimpleGraph (Fin 2) := ⊤; let D : Digraph (Fin 2) := { Adj := (· < ·) }
  have hD : D.IsOrientationOf G := Digraph.isOrientationOf_iff.mpr ⟨fun _ _ ↦ lt_asymm, by
    ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, G, D]
    fin_cases u <;> fin_cases v <;> decide⟩
  let B : Set (Fin 2) := {0}; let ω : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let e₀ : OrientedEdge D := ⟨(0, 1), by decide⟩; let ν : InternalNode B → ℝ := fun _ ↦ 1
  let μ : G.edgeSet → ℝ := fun _ ↦ 1; let F : OrientedEdge D → ℝ := fun _ ↦ 1
  have he_eq : ∀ e : OrientedEdge D, e = e₀ := fun ⟨⟨a, b⟩, h⟩ ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  have hsum : ∀ f : OrientedEdge D → ℝ, ∑ e, f e = f e₀ := fun f ↦ Finset.sum_eq_single e₀
    (fun b _ hb ↦ absurd (he_eq b) hb) (fun h ↦ absurd (Finset.mem_univ e₀) h)
  have hdiv : ∀ u : InternalNode B, edgeDiv G B ω D F u = 1 := fun ⟨u, hu⟩ ↦ by
    rcases (by fin_cases u <;> simp_all [B] : u = 1) with rfl; simp [edgeDiv_def, Matrix.mulVec,
      dotProduct, hsum, e₀, Matrix.transpose_apply, orientedIncidenceMatrix_apply, G, ω, F]
  have hew : IsEdgeWeightedEigenpair G B ω D ν μ 1 F :=
    (isEdgeWeightedEigenpair_iff_of_isOrientationOf hD ν μ 1 F).mpr ⟨fun h ↦ by
      simpa [F] using congrFun h e₀, fun e ↦ by
      rw [he_eq e, edgeWeightedOperator_def, orientedIncidence_apply_of_isOrientationOf hD]
      dsimp only [e₀]
      rw [fullIncidence_apply, extendZero_apply_notMem _ (by simp [B] : (1 : Fin 2) ∉ B),
        extendZero_apply_mem _ (rfl : (0 : Fin 2) ∈ B), hdiv ⟨1, by simp [B]⟩]; simp [ω, ν, μ, F]⟩
  have hA : weightedArcNormSq G D μ F = 1 := by simp [weightedArcNormSq_eq_sum hD, hsum, μ, F]
  have hedge : IsEdgeQEigenpair G B ω D 3 1 F := by
    simpa using edgeQEigenpair_of_edgeKKT (q := 3) hD (by norm_num)
      ((isNonnegNodeWeight_iff B ν).mpr fun _ ↦ zero_le_one)
      ((isNonnegEdgeMeasure_iff G μ).mpr fun _ ↦ zero_le_one) zero_lt_one (hA ▸ zero_lt_one) hew
      (c := 0) (fun _ ↦ le_rfl) (fun _ ↦ zero_mul _) (fun u ↦ by rw [hdiv u, hA]; norm_num [ν])
      (s := 0) (fun _ ↦ le_rfl) (fun _ ↦ zero_mul _)
      (fun _ ↦ by rw [hew.weightedNodeNormSq_eq, hA]; norm_num [μ, F])
  exact ⟨G, inferInstance, B, ω, D, inferInstance, ν, μ, F, hD, hew, hedge, by simpa using
    (pLaplacianEigenpair_of_edgeQEigenpair (p := 3 / 2) (fun _ _ ↦ rfl) hD (by norm_num)
      (by norm_num) (by norm_num) hedge one_ne_zero).1⟩
end Papers.arxiv_2405_07056
