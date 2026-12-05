module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eilyan Bitar, "Distributionally Robust
   Regret Minimization", arXiv:2412.15406, https://arxiv.org/abs/2412.15406v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.WassersteinDRO.DualNorm
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2412_15406.Defs

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fin.VecNotation

/-!
# Tractable Reformulations for Distributionally Robust Regret Minimization

Formalization of Section 2.2 ("Complexity and Tractable Reformulation", Eqs. 11--13 and
Corollary 1 `\label{cor:infty}`) of Eilyan Bitar, *Distributionally Robust Regret Minimization*
(`arXiv:2412.15406v1`):

1. **Reduced nominal-plus-regularizer objective (`drroReducedObj`) and epigraph objective
   (`epigraphObj`)**:
   $\mathbb{E}_{P_0}[w^\top x] + r \sup_{v \in \mathcal{X}} \|x - v\|_*$ and its epigraph
   counterpart $\mathbb{E}_{P_0}[w^\top x] + r \lambda$.
2. **Convex-hull V-representation reformulation (`eq:Vrep_reform`)**:
   - Convexity of $v \mapsto \|x - v\|_*$ (`convexOn_dualNorm_sub`).
   - Exact finite maximum over generators (`supDualNormDist_convexHull_range`): for
     $\mathcal{X} = \mathrm{conv}\{v_1, \dots, v_m\}$ with $m > 0$,
     $\sup_{v \in \mathcal{X}} \|x - v\|_* = \max_{i} \|x - v_i\|_*$.
   - Epigraph reformulation (`vRepEpigraphSet`, `sInf_drroReducedObj_eq_sInf_vRepEpigraphSet`,
     `isMinOn_drroReducedObj_iff_isMinOn_vRepEpigraphSet`,
     `eq_supDualNormDist_of_isMinOn_vRepEpigraphSet`).
3. **`ℓ∞` dual norm and `ℓ¹`-Wasserstein support-function reformulation (`eq:reg_reform` and
   Corollary 1 `\label{cor:infty}`, `eq:support_reform`)**:
   - Operator-norm identification `dualNorm_eq_norm_coordDotFunctional` and
     `dualNorm_piLp_one_eq_norm_toLp_top`: for $W = \ell_1^n$, $\|x\|_* = \|x\|_\infty$.
   - Componentwise $\ell_\infty$ regularizer identity (`sup_norm_toLp_top_sub_eq_iSup`,
     `eq:reg_reform`):
     $\sup_{v \in \mathcal{X}} \|x - v\|_\infty = \max_{i} \max\{\sigma_{\mathcal{X}}(e_i) -
     e_i^\top x, \, \sigma_{\mathcal{X}}(-e_i) + e_i^\top x\}$.
   - Support-function epigraph reformulation (`supportEpigraphSet`,
     `sInf_drroReducedObj_eq_sInf_supportEpigraphSet`,
     `isMinOn_drroReducedObj_iff_isMinOn_supportEpigraphSet`, and specialized `PiLp 1`
     corollaries).
4. **Concrete two-dimensional witnesses**: explicit verification on $[0, 2]^2$ and the segment
   $\mathrm{conv}\{(0, 0), (2, 2)\}$ under $\ell_1$-Wasserstein ambiguity at $P_0 = \delta_0$,
   $r = 1$.

## Main declarations

- `Papers.arxiv_2412_15406.drroReducedObj`,
  `Papers.arxiv_2412_15406.vRepEpigraphSet`,
  `Papers.arxiv_2412_15406.epigraphObj`,
  `Papers.arxiv_2412_15406.supportEpigraphSet`.
- `Papers.arxiv_2412_15406.convexOn_dualNorm_sub`,
  `Papers.arxiv_2412_15406.supDualNormDist_convexHull_range`,
  `Papers.arxiv_2412_15406.sInf_drroReducedObj_eq_sInf_vRepEpigraphSet`,
  `Papers.arxiv_2412_15406.isMinOn_drroReducedObj_iff_isMinOn_vRepEpigraphSet`.
- `Papers.arxiv_2412_15406.dualNorm_eq_norm_coordDotFunctional`,
  `Papers.arxiv_2412_15406.dualNorm_piLp_one_eq_norm_toLp_top`,
  `Papers.arxiv_2412_15406.sup_norm_toLp_top_sub_eq_iSup`,
  `Papers.arxiv_2412_15406.sInf_drroReducedObj_eq_sInf_supportEpigraphSet`,
  `Papers.arxiv_2412_15406.isMinOn_drroReducedObj_iff_isMinOn_supportEpigraphSet`,
  `Papers.arxiv_2412_15406.sInf_drroReducedObj_piLp_one_eq_sInf_supportEpigraphSet`,
  `Papers.arxiv_2412_15406.isMinOn_drroReducedObj_piLp_one_iff_isMinOn_supportEpigraphSet`.

## Source correspondence

- `formulation.tex` (Section 2.1, Eq. 6 `eq:DRRO_reduction`): `drroReducedObj`.
- `formulation.tex` (Section 2.2, display before Eq. 11): `convexOn_dualNorm_sub`,
  `supDualNormDist_convexHull_range`.
- `formulation.tex` (Section 2.2, Eq. 11 `eq:Vrep_reform`): `vRepEpigraphSet`, `epigraphObj`,
  `sInf_drroReducedObj_eq_sInf_vRepEpigraphSet`,
  `isMinOn_drroReducedObj_iff_isMinOn_vRepEpigraphSet`.
- `formulation.tex` (Section 2.2, Eq. 12 `eq:reg_reform`): `dualNorm_piLp_one_eq_norm_toLp_top`,
  `sup_norm_toLp_top_sub_eq_iSup`.
- `formulation.tex` (Section 2.2, Corollary 1 `cor:infty`, Eq. 13 `eq:support_reform`):
  `supportEpigraphSet`, `sInf_drroReducedObj_eq_sInf_supportEpigraphSet`,
  `isMinOn_drroReducedObj_iff_isMinOn_supportEpigraphSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_15406

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Reduced Objective and Epigraph Formulations -/

section Objectives

variable {n m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The regularized nominal expected-cost objective
`𝔼_{P₀}[wᵀ x] + r * sup_{v ∈ X} ‖x - v‖_*` from the reduced problem (`formulation.tex`,
Eq. `eq:DRRO_reduction`). -/
@[expose] noncomputable def drroReducedObj [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    (P₀ : Measure W) (r : ℝ) (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  (∫ w, dotProduct (e w) x ∂P₀) + r * supDualNormDist e X x

/-- Unapplied definitional unfolding of `drroReducedObj`. -/
theorem drroReducedObj_def [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (P₀ : Measure W)
    (r : ℝ) (X : Set (Fin n → ℝ)) :
    drroReducedObj e P₀ r X = fun x ↦
      (∫ w, dotProduct (e w) x ∂P₀) + r * supDualNormDist e X x :=
  rfl

/-- Evaluation of `drroReducedObj`. -/
@[simp, grind =]
theorem drroReducedObj_apply [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (P₀ : Measure W)
    (r : ℝ) (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    drroReducedObj e P₀ r X x = (∫ w, dotProduct (e w) x ∂P₀) + r * supDualNormDist e X x :=
  rfl

/-- Epigraph objective `(x, λ) ↦ 𝔼_{P₀}[wᵀ x] + r * λ` shared by the V-representation and
support-function reformulations (`formulation.tex`, Eqs. `eq:Vrep_reform` and
`eq:support_reform`). -/
@[expose] noncomputable def epigraphObj [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    (P₀ : Measure W) (r : ℝ) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  (∫ w, dotProduct (e w) p.1 ∂P₀) + r * p.2

/-- Unapplied definitional unfolding of `epigraphObj`. -/
theorem epigraphObj_def [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (P₀ : Measure W)
    (r : ℝ) :
    epigraphObj e P₀ r = fun p ↦ (∫ w, dotProduct (e w) p.1 ∂P₀) + r * p.2 :=
  rfl

/-- Evaluation of `epigraphObj`. -/
@[simp, grind =]
theorem epigraphObj_apply [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (P₀ : Measure W)
    (r : ℝ) (p : (Fin n → ℝ) × ℝ) :
    epigraphObj e P₀ r p = (∫ w, dotProduct (e w) p.1 ∂P₀) + r * p.2 :=
  rfl

/-- Feasible set `{(x, λ) ∈ conv{v₁, …, v_m} × ℝ | ∀ i, ‖x - v_i‖_* ≤ λ}` of the
V-representation reformulation (`formulation.tex`, Eq. `eq:Vrep_reform`). -/
@[expose] def vRepEpigraphSet (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (v : Fin m → (Fin n → ℝ)) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ convexHull ℝ (Set.range v) ∧ ∀ i : Fin m, dualNorm e (p.1 - v i) ≤ p.2}

/-- Definitional unfolding of `vRepEpigraphSet`. -/
theorem vRepEpigraphSet_def (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (v : Fin m → (Fin n → ℝ)) :
    vRepEpigraphSet e v =
      {p | p.1 ∈ convexHull ℝ (Set.range v) ∧ ∀ i : Fin m, dualNorm e (p.1 - v i) ≤ p.2} :=
  rfl

/-- Membership characterization for `vRepEpigraphSet`. -/
@[simp, grind =]
theorem mem_vRepEpigraphSet_iff (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (v : Fin m → (Fin n → ℝ))
    (p : (Fin n → ℝ) × ℝ) :
    p ∈ vRepEpigraphSet e v ↔
      p.1 ∈ convexHull ℝ (Set.range v) ∧ ∀ i : Fin m, dualNorm e (p.1 - v i) ≤ p.2 :=
  Iff.rfl

/-- Feasible set `{(x, λ) ∈ X × ℝ | ∀ i, σ_X(e_i) - e_iᵀ x ≤ λ ∧ σ_X(-e_i) + e_iᵀ x ≤ λ}`
of Corollary 1 (`formulation.tex`, Eq. `eq:support_reform`). -/
@[expose] def supportEpigraphSet (X : Set (Fin n → ℝ)) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ X ∧ ∀ i : Fin n,
    supportFun X (Pi.single i 1) - dotProduct (Pi.single i 1) p.1 ≤ p.2 ∧
    supportFun X (-Pi.single i 1) + dotProduct (Pi.single i 1) p.1 ≤ p.2}

/-- Definitional unfolding of `supportEpigraphSet`. -/
theorem supportEpigraphSet_def (X : Set (Fin n → ℝ)) :
    supportEpigraphSet X =
      {p | p.1 ∈ X ∧ ∀ i : Fin n,
        supportFun X (Pi.single i 1) - dotProduct (Pi.single i 1) p.1 ≤ p.2 ∧
        supportFun X (-Pi.single i 1) + dotProduct (Pi.single i 1) p.1 ≤ p.2} :=
  rfl

/-- Membership characterization for `supportEpigraphSet`. -/
@[simp, grind =]
theorem mem_supportEpigraphSet_iff (X : Set (Fin n → ℝ)) (p : (Fin n → ℝ) × ℝ) :
    p ∈ supportEpigraphSet X ↔
      p.1 ∈ X ∧ ∀ i : Fin n,
        supportFun X (Pi.single i 1) - dotProduct (Pi.single i 1) p.1 ≤ p.2 ∧
        supportFun X (-Pi.single i 1) + dotProduct (Pi.single i 1) p.1 ≤ p.2 :=
  Iff.rfl

end Objectives

/-! ### 2. Convex-Hull V-Representation Reformulation (`eq:Vrep_reform`) -/

section VRepReformulation

variable {n m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private lemma sub_convex_comb (x y₁ y₂ : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    x - (a • y₁ + b • y₂) = a • (x - y₁) + b • (x - y₂) := by
  calc
    x - (a • y₁ + b • y₂) = (1 : ℝ) • x - (a • y₁ + b • y₂) := by rw [one_smul]
    _ = (a + b) • x - (a • y₁ + b • y₂) := by rw [hab]
    _ = a • x + b • x - (a • y₁ + b • y₂) := by rw [add_smul]
    _ = (a • x - a • y₁) + (b • x - b • y₂) := by abel
    _ = a • (x - y₁) + b • (x - y₂) := by rw [smul_sub, smul_sub]

/-- Convexity of `y ↦ dualNorm e (x - y)` on `Set.univ` (`formulation.tex`, Section 2.2). -/
theorem convexOn_dualNorm_sub (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun y : Fin n → ℝ ↦ dualNorm e (x - y)) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [sub_convex_comb x y₁ y₂ hab]
  calc
    dualNorm e (a • (x - y₁) + b • (x - y₂))
        ≤ dualNorm e (a • (x - y₁)) + dualNorm e (b • (x - y₂)) :=
          dualNorm_add_le e _ _
    _ = a * dualNorm e (x - y₁) + b * dualNorm e (x - y₂) := by
          rw [dualNorm_smul_of_nonneg e ha, dualNorm_smul_of_nonneg e hb]

/-- Maximum of the dual norm over a finite convex hull (`formulation.tex`, Section 2.2):
for `X = conv{v₁, …, v_m}` with `0 < m`,
`sup_{v ∈ X} ‖x - v‖_* = max_{i} ‖x - v_i‖_*`. -/
theorem supDualNormDist_convexHull_range (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (hm : 0 < m)
    (v : Fin m → (Fin n → ℝ)) (x : Fin n → ℝ) :
    supDualNormDist e (convexHull ℝ (Set.range v)) x =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ dualNorm e (x - v i)) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let M : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ dualNorm e (x - v i))
  have hle_M : ∀ y ∈ convexHull ℝ (Set.range v), dualNorm e (x - y) ≤ M := by
    have hsub : Set.range v ⊆ {y : Fin n → ℝ | dualNorm e (x - y) ≤ M} := by
      rintro _ ⟨i, rfl⟩
      exact Finset.le_sup' (fun j ↦ dualNorm e (x - v j)) (Finset.mem_univ i)
    have hconv : Convex ℝ {y : Fin n → ℝ | dualNorm e (x - y) ≤ M} := by
      simpa using (convexOn_dualNorm_sub e x).convex_le M
    exact convexHull_min hsub hconv
  have hne : ((fun y : Fin n → ℝ ↦ dualNorm e (x - y)) '' convexHull ℝ (Set.range v)).Nonempty :=
    ⟨dualNorm e (x - v i₀),
      ⟨v i₀, subset_convexHull ℝ (Set.range v) ⟨i₀, rfl⟩, rfl⟩⟩
  have hbdd :
      BddAbove ((fun y : Fin n → ℝ ↦ dualNorm e (x - y)) '' convexHull ℝ (Set.range v)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hle_M y hy
  rw [supDualNormDist_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hle_M y hy
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact le_csSup hbdd ⟨v i, subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩, rfl⟩

/-- Feasibility characterization for `vRepEpigraphSet`: for `0 < m` and `x ∈ conv{v_i}`,
`∀ i, ‖x - v_i‖_* ≤ λ` holds if and only if `sup_{v ∈ conv{v_i}} ‖x - v‖_* ≤ λ`. -/
theorem supDualNormDist_convexHull_le_iff (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (hm : 0 < m)
    (v : Fin m → (Fin n → ℝ)) (x : Fin n → ℝ) (lam : ℝ) :
    supDualNormDist e (convexHull ℝ (Set.range v)) x ≤ lam ↔
      ∀ i : Fin m, dualNorm e (x - v i) ≤ lam := by
  rw [supDualNormDist_convexHull_range e hm v x]
  refine ⟨fun h i ↦ (Finset.le_sup' (fun j ↦ dualNorm e (x - v j)) (Finset.mem_univ i)).trans h,
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

private lemma bddBelow_image_drroReducedObj [MeasurableSpace W] [OpensMeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) {P₀ : Measure W} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 1 P₀)
    (r : ℝ) {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) :
    BddBelow (drroReducedObj e P₀ r X '' X) := by
  let eCLM : W →L[ℝ] (Fin n → ℝ) :=
    { toLinearMap := e.toLinearMap
      cont := e.toLinearMap.continuous_of_finiteDimensional }
  have hnorm_int : Integrable (fun w : W ↦ ‖w‖) P₀ := (hP₀.memLp_id.integrable le_rfl).norm
  have he_int : Integrable e P₀ := by
    refine Integrable.mono' (hnorm_int.const_mul ‖eCLM‖)
      eCLM.continuous.aestronglyMeasurable ?_
    filter_upwards with w
    exact eCLM.le_opNorm w
  have hint_eq : ∀ x : Fin n → ℝ,
      (∫ w, dotProduct (e w) x ∂P₀) = dotProduct (∫ w, e w ∂P₀) x := by
    intro x
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      { toFun := fun u ↦ dotProduct u x
        map_add' := fun u₁ u₂ ↦ add_dotProduct u₁ u₂ x
        map_smul' := fun c u ↦ by simp [smul_dotProduct]
        cont := by
          change Continuous (fun u : Fin n → ℝ ↦ ∑ i : Fin n, u i * x i)
          fun_prop }
    exact L.integral_comp_comm he_int
  have hint_cont : Continuous (fun x : Fin n → ℝ ↦ ∫ w, dotProduct (e w) x ∂P₀) := by
    simp_rw [hint_eq]
    change Continuous (fun x : Fin n → ℝ ↦ ∑ i : Fin n, (∫ w, e w ∂P₀) i * x i)
    fun_prop
  have hsup_eq : supDualNormDist e X =
      fun x : Fin n → ℝ ↦ sSup ((fun v : Fin n → ℝ ↦ dualNorm e (x - v)) '' X) := by
    ext x
    exact supDualNormDist_def e X x
  have hsup_cont : Continuous (supDualNormDist e X) := by
    rw [hsup_eq]
    have hf_cont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ dualNorm e (p.1 - p.2)) :=
      (continuous_dualNorm e).comp (continuous_fst.sub continuous_snd)
    exact hX_comp.continuous_sSup hf_cont
  have hobj_cont : Continuous (drroReducedObj e P₀ r X) :=
    hint_cont.add (continuous_const.mul hsup_cont)
  exact (hX_comp.image hobj_cont).bddBelow

/-- Optimal value equality for the convex-hull V-representation reformulation
(`formulation.tex`, Eq. `eq:Vrep_reform`). -/
theorem sInf_drroReducedObj_eq_sInf_vRepEpigraphSet [MeasurableSpace W] [OpensMeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) {P₀ : Measure W} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 1 P₀)
    {r : ℝ} (hr : 0 ≤ r) (hm : 0 < m) (v : Fin m → (Fin n → ℝ)) :
    sInf (drroReducedObj e P₀ r (convexHull ℝ (Set.range v)) '' convexHull ℝ (Set.range v)) =
      sInf (epigraphObj e P₀ r '' vRepEpigraphSet e v) := by
  let X := convexHull ℝ (Set.range v)
  let i₀ : Fin m := ⟨0, hm⟩
  have hx₀ : v i₀ ∈ X := subset_convexHull ℝ (Set.range v) ⟨i₀, rfl⟩
  have hX_ne : X.Nonempty := ⟨v i₀, hx₀⟩
  have hX_comp : IsCompact X := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range v)
  have hbdd_drro : BddBelow (drroReducedObj e P₀ r X '' X) :=
    bddBelow_image_drroReducedObj e hP₀ r hX_comp
  have hp₀ : (v i₀, supDualNormDist e X (v i₀)) ∈ vRepEpigraphSet e v :=
    ⟨hx₀, (supDualNormDist_convexHull_le_iff e hm v (v i₀) _).mp le_rfl⟩
  have hepi_ne : (vRepEpigraphSet e v).Nonempty := ⟨(v i₀, supDualNormDist e X (v i₀)), hp₀⟩
  have hbdd_epi : BddBelow (epigraphObj e P₀ r '' vRepEpigraphSet e v) := by
    refine ⟨sInf (drroReducedObj e P₀ r X '' X), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hsup_le : supDualNormDist e X p.1 ≤ p.2 :=
      (supDualNormDist_convexHull_le_iff e hm v p.1 p.2).mpr hp.2
    calc
      sInf (drroReducedObj e P₀ r X '' X)
          ≤ drroReducedObj e P₀ r X p.1 := csInf_le hbdd_drro ⟨p.1, hp.1, rfl⟩
      _ ≤ epigraphObj e P₀ r p := by
          simp only [drroReducedObj_apply, epigraphObj_apply]
          gcongr
  refine le_antisymm ?_ ?_
  · refine le_csInf (hepi_ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hsup_le : supDualNormDist e X p.1 ≤ p.2 :=
      (supDualNormDist_convexHull_le_iff e hm v p.1 p.2).mpr hp.2
    calc
      sInf (drroReducedObj e P₀ r X '' X)
          ≤ drroReducedObj e P₀ r X p.1 := csInf_le hbdd_drro ⟨p.1, hp.1, rfl⟩
      _ ≤ epigraphObj e P₀ r p := by
          simp only [drroReducedObj_apply, epigraphObj_apply]
          gcongr
  · refine le_csInf (hX_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hp : (x, supDualNormDist e X x) ∈ vRepEpigraphSet e v :=
      ⟨hx, (supDualNormDist_convexHull_le_iff e hm v x _).mp le_rfl⟩
    have heq : drroReducedObj e P₀ r X x = epigraphObj e P₀ r (x, supDualNormDist e X x) := rfl
    rw [heq]
    exact csInf_le hbdd_epi ⟨(x, supDualNormDist e X x), hp, rfl⟩

/-- Optimal solution equivalence for the convex-hull V-representation reformulation
(`formulation.tex`, Eq. `eq:Vrep_reform`): for `0 ≤ r` and `0 < m`, `x` minimizes
`drroReducedObj` over `conv{v_i}` if and only if `(x, sup_{v ∈ conv{v_i}} ‖x - v‖_*)`
minimizes `epigraphObj` over `vRepEpigraphSet`. -/
theorem isMinOn_drroReducedObj_iff_isMinOn_vRepEpigraphSet [MeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (P₀ : Measure W) {r : ℝ} (hr : 0 ≤ r) (hm : 0 < m)
    (v : Fin m → (Fin n → ℝ)) (x : Fin n → ℝ) :
    IsMinOn (drroReducedObj e P₀ r (convexHull ℝ (Set.range v)))
        (convexHull ℝ (Set.range v)) x ↔
      IsMinOn (epigraphObj e P₀ r) (vRepEpigraphSet e v)
        (x, supDualNormDist e (convexHull ℝ (Set.range v)) x) := by
  let X := convexHull ℝ (Set.range v)
  refine ⟨fun hmin p hp ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have hsup_le : supDualNormDist e X p.1 ≤ p.2 :=
      (supDualNormDist_convexHull_le_iff e hm v p.1 p.2).mpr hp.2
    calc
      epigraphObj e P₀ r (x, supDualNormDist e X x)
          = drroReducedObj e P₀ r X x := rfl
      _ ≤ drroReducedObj e P₀ r X p.1 := hmin hp.1
      _ ≤ epigraphObj e P₀ r p := by
          simp only [drroReducedObj_apply, epigraphObj_apply]
          gcongr
  · have hp : (y, supDualNormDist e X y) ∈ vRepEpigraphSet e v :=
      ⟨hy, (supDualNormDist_convexHull_le_iff e hm v y _).mp le_rfl⟩
    exact hmin hp

/-- When `0 < r`, every optimal solution `(x, λ)` of the V-representation epigraph problem
satisfies `λ = sup_{v ∈ conv{v_i}} ‖x - v‖_*`. -/
theorem eq_supDualNormDist_of_isMinOn_vRepEpigraphSet [MeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (P₀ : Measure W) {r : ℝ} (hr : 0 < r) (hm : 0 < m)
    (v : Fin m → (Fin n → ℝ)) {p : (Fin n → ℝ) × ℝ}
    (hp : p ∈ vRepEpigraphSet e v) (hmin : IsMinOn (epigraphObj e P₀ r) (vRepEpigraphSet e v) p) :
    p.2 = supDualNormDist e (convexHull ℝ (Set.range v)) p.1 := by
  let X := convexHull ℝ (Set.range v)
  have hge : supDualNormDist e X p.1 ≤ p.2 :=
    (supDualNormDist_convexHull_le_iff e hm v p.1 p.2).mpr hp.2
  have hq : (p.1, supDualNormDist e X p.1) ∈ vRepEpigraphSet e v :=
    ⟨hp.1, (supDualNormDist_convexHull_le_iff e hm v p.1 _).mp le_rfl⟩
  have hle_obj : epigraphObj e P₀ r p ≤ epigraphObj e P₀ r (p.1, supDualNormDist e X p.1) :=
    hmin hq
  simp only [epigraphObj_apply] at hle_obj
  have hmul : r * p.2 ≤ r * supDualNormDist e X p.1 := by linarith
  exact le_antisymm (le_of_mul_le_mul_left hmul hr) hge

end VRepReformulation

/-! ### 3. `ℓ∞` Dual Norm and `ℓ¹`-Wasserstein Reformulation (`eq:reg_reform` & Corollary 1) -/

section LInfAndCorollaryOne

variable {n : ℕ}

/-- Identification of `dualNorm e x` with the operator norm `‖Optimization.coordDotFunctional e x‖`
on any finite-dimensional real normed space `W`. -/
theorem dualNorm_eq_norm_coordDotFunctional {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) :
    dualNorm e x = ‖Optimization.coordDotFunctional e x‖ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [dotProduct_comm]
    calc
      dotProduct x (e w) = Optimization.coordDotFunctional e x w := rfl
      _ ≤ |Optimization.coordDotFunctional e x w| := le_abs_self _
      _ ≤ ‖Optimization.coordDotFunctional e x‖ * ‖w‖ :=
            (Optimization.coordDotFunctional e x).le_opNorm w
      _ ≤ ‖Optimization.coordDotFunctional e x‖ * 1 :=
            mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall] using hw) (norm_nonneg _)
      _ = ‖Optimization.coordDotFunctional e x‖ := mul_one _
  · refine ContinuousLinearMap.opNorm_le_bound _ (dualNorm_nonneg e x) fun w ↦ ?_
    rw [Real.norm_eq_abs, Optimization.coordDotFunctional_apply, dotProduct_comm, mul_comm]
    exact abs_dotProduct_le_norm_mul_dualNorm e w x

/-- **Dual of `ℓ¹` is `ℓ∞`**: on `W = PiLp 1 (fun _ : Fin n ↦ ℝ)` with canonical coordinate
equivalence `WithLp.linearEquiv 1 ℝ (Fin n → ℝ)`, `dualNorm e x = ‖WithLp.toLp ⊤ x‖`. -/
theorem dualNorm_piLp_one_eq_norm_toLp_top (x : Fin n → ℝ) :
    dualNorm (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)) x = ‖WithLp.toLp ⊤ x‖ := by
  rw [dualNorm_eq_norm_coordDotFunctional]
  exact Optimization.norm_piLpDotFunctional_eq (p := 1) (q := ⊤) x

private lemma dotProduct_single_one_left (i : Fin n) (x : Fin n → ℝ) :
    dotProduct (Pi.single i (1 : ℝ)) x = x i := by
  simp [dotProduct, Pi.single_apply]

private lemma dotProduct_neg_single_one_left (i : Fin n) (x : Fin n → ℝ) :
    dotProduct (-Pi.single i (1 : ℝ)) x = -x i := by
  rw [neg_dotProduct, dotProduct_single_one_left]

private lemma abs_sub_le_max_supportFun {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (x : Fin n → ℝ) {v : Fin n → ℝ} (hv : v ∈ X) (i : Fin n) :
    |x i - v i| ≤
      max (supportFun X (Pi.single i 1) - dotProduct (Pi.single i 1) x)
        (supportFun X (-Pi.single i 1) + dotProduct (Pi.single i 1) x) := by
  have hcont_pos : Continuous (fun u : Fin n → ℝ ↦ dotProduct u (Pi.single i 1)) := by
    change Continuous (fun u : Fin n → ℝ ↦
      ∑ j : Fin n, u j * (Pi.single i (1 : ℝ) : Fin n → ℝ) j)
    fun_prop
  have hcont_neg : Continuous (fun u : Fin n → ℝ ↦ dotProduct u (-Pi.single i 1)) := by
    change Continuous (fun u : Fin n → ℝ ↦
      ∑ j : Fin n, u j * (-Pi.single i (1 : ℝ) : Fin n → ℝ) j)
    fun_prop
  have hbdd_pos : BddAbove ((fun u : Fin n → ℝ ↦ dotProduct u (Pi.single i 1)) '' X) :=
    (hX_comp.image hcont_pos).bddAbove
  have hbdd_neg : BddAbove ((fun u : Fin n → ℝ ↦ dotProduct u (-Pi.single i 1)) '' X) :=
    (hX_comp.image hcont_neg).bddAbove
  have h1 : dotProduct v (Pi.single i 1) ≤ supportFun X (Pi.single i 1) :=
    le_csSup hbdd_pos ⟨v, hv, rfl⟩
  have h2 : dotProduct v (-Pi.single i 1) ≤ supportFun X (-Pi.single i 1) :=
    le_csSup hbdd_neg ⟨v, hv, rfl⟩
  rw [dotProduct_comm v (Pi.single i 1), dotProduct_single_one_left] at h1
  rw [dotProduct_comm v (-Pi.single i 1), dotProduct_neg_single_one_left] at h2
  rw [dotProduct_single_one_left, abs_le]
  refine ⟨?_, ?_⟩
  · have hle : -(x i - v i) ≤ supportFun X (Pi.single i 1) - x i := by linarith
    exact neg_le.mp (hle.trans (le_max_left _ _))
  · have hle : x i - v i ≤ supportFun X (-Pi.single i 1) + x i := by linarith
    exact hle.trans (le_max_right _ _)

/-- **Componentwise `ℓ∞` regularizer formula (`formulation.tex`, Eq. `eq:reg_reform`)**:
for any nonempty compact set `X : Set (Fin n → ℝ)` and `x : Fin n → ℝ`,
`sup_{v ∈ X} ‖x - v‖_∞ = ⨆ i, max (σ_X(e_i) - e_iᵀ x) (σ_X(-e_i) + e_iᵀ x)`. -/
theorem sup_norm_toLp_top_sub_eq_iSup {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    sSup ((fun v : Fin n → ℝ ↦ ‖WithLp.toLp ⊤ (x - v)‖) '' X) =
      ⨆ i : Fin n,
        max (supportFun X (Pi.single i 1) - dotProduct (Pi.single i 1) x)
          (supportFun X (-Pi.single i 1) + dotProduct (Pi.single i 1) x) := by
  let g : Fin n → ℝ := fun i ↦
    max (supportFun X (Pi.single i 1) - dotProduct (Pi.single i 1) x)
      (supportFun X (-Pi.single i 1) + dotProduct (Pi.single i 1) x)
  have hcont_norm : Continuous (fun v : Fin n → ℝ ↦ ‖WithLp.toLp ⊤ (x - v)‖) := by
    have hlin : Continuous (fun v : Fin n → ℝ ↦ WithLp.toLp ⊤ (x - v)) :=
      (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_const.sub continuous_id)
    exact continuous_norm.comp hlin
  have hbdd_norm : BddAbove ((fun v : Fin n → ℝ ↦ ‖WithLp.toLp ⊤ (x - v)‖) '' X) :=
    (hX_comp.image hcont_norm).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le (hX_ne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [PiLp.norm_eq_ciSup]
    by_cases hn : Nonempty (Fin n)
    · refine ciSup_le fun i ↦ ?_
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      exact (abs_sub_le_max_supportFun hX_comp x hv i).trans
        (le_ciSup (Finite.bddAbove_range g) i)
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      simp
  · by_cases hn : Nonempty (Fin n)
    · refine ciSup_le fun i ↦ ?_
      rw [max_le_iff]
      refine ⟨?_, ?_⟩
      · have hcont_pos : Continuous (fun u : Fin n → ℝ ↦ dotProduct u (Pi.single i 1)) := by
          change Continuous (fun u : Fin n → ℝ ↦
            ∑ j : Fin n, u j * (Pi.single i (1 : ℝ) : Fin n → ℝ) j)
          fun_prop
        obtain ⟨v₁, hv₁, hmax₁⟩ := hX_comp.exists_isMaxOn hX_ne hcont_pos.continuousOn
        have hsupp₁ : supportFun X (Pi.single i 1) = v₁ i := by
          rw [supportFun_def]
          refine le_antisymm ?_ ?_
          · refine csSup_le (hX_ne.image _) ?_
            rintro _ ⟨u, hu, rfl⟩
            calc
              dotProduct u (Pi.single i 1) ≤ dotProduct v₁ (Pi.single i 1) := hmax₁ hu
              _ = v₁ i := by rw [dotProduct_comm, dotProduct_single_one_left]
          · have hle := le_csSup (hX_comp.image hcont_pos).bddAbove ⟨v₁, hv₁, rfl⟩
            dsimp only at hle
            rwa [dotProduct_comm, dotProduct_single_one_left] at hle
        rw [hsupp₁, dotProduct_single_one_left]
        have habs : v₁ i - x i ≤ ‖WithLp.toLp ⊤ (x - v₁)‖ := by
          have hi : |x i - v₁ i| ≤ ‖WithLp.toLp ⊤ (x - v₁)‖ := by
            rw [PiLp.norm_eq_ciSup]
            exact le_ciSup (Finite.bddAbove_range fun j ↦ ‖(WithLp.toLp ⊤ (x - v₁)) j‖) i
          linarith [neg_le_abs (x i - v₁ i)]
        exact habs.trans (le_csSup hbdd_norm ⟨v₁, hv₁, rfl⟩)
      · have hcont_neg : Continuous (fun u : Fin n → ℝ ↦ dotProduct u (-Pi.single i 1)) := by
          change Continuous (fun u : Fin n → ℝ ↦
            ∑ j : Fin n, u j * (-Pi.single i (1 : ℝ) : Fin n → ℝ) j)
          fun_prop
        obtain ⟨v₂, hv₂, hmax₂⟩ := hX_comp.exists_isMaxOn hX_ne hcont_neg.continuousOn
        have hsupp₂ : supportFun X (-Pi.single i 1) = -v₂ i := by
          rw [supportFun_def]
          refine le_antisymm ?_ ?_
          · refine csSup_le (hX_ne.image _) ?_
            rintro _ ⟨u, hu, rfl⟩
            calc
              dotProduct u (-Pi.single i 1) ≤ dotProduct v₂ (-Pi.single i 1) := hmax₂ hu
              _ = -v₂ i := by rw [dotProduct_comm, dotProduct_neg_single_one_left]
          · have hle := le_csSup (hX_comp.image hcont_neg).bddAbove ⟨v₂, hv₂, rfl⟩
            dsimp only at hle
            rwa [dotProduct_comm, dotProduct_neg_single_one_left] at hle
        rw [hsupp₂, dotProduct_single_one_left]
        have habs : -v₂ i + x i ≤ ‖WithLp.toLp ⊤ (x - v₂)‖ := by
          have hi : |x i - v₂ i| ≤ ‖WithLp.toLp ⊤ (x - v₂)‖ := by
            rw [PiLp.norm_eq_ciSup]
            exact le_ciSup (Finite.bddAbove_range fun j ↦ ‖(WithLp.toLp ⊤ (x - v₂)) j‖) i
          linarith [le_abs_self (x i - v₂ i)]
        exact habs.trans (le_csSup hbdd_norm ⟨v₂, hv₂, rfl⟩)
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      rw [iSup, Set.range_eq_empty, Real.sSup_empty]
      obtain ⟨v₀, hv₀⟩ := hX_ne
      exact (norm_nonneg _).trans (le_csSup hbdd_norm ⟨v₀, hv₀, rfl⟩)

/-- `Finset.sup'` form of `sup_norm_toLp_top_sub_eq_iSup` for `0 < n` (`formulation.tex`,
Eq. `eq:reg_reform`). -/
theorem sup_norm_toLp_top_sub_eq_sup' (hn : 0 < n) {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    sSup ((fun v : Fin n → ℝ ↦ ‖WithLp.toLp ⊤ (x - v)‖) '' X) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦
        max (supportFun X (Pi.single i 1) - dotProduct (Pi.single i 1) x)
          (supportFun X (-Pi.single i 1) + dotProduct (Pi.single i 1) x)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g : Fin n → ℝ := fun i ↦
    max (supportFun X (Pi.single i 1) - dotProduct (Pi.single i 1) x)
      (supportFun X (-Pi.single i 1) + dotProduct (Pi.single i 1) x)
  rw [sup_norm_toLp_top_sub_eq_iSup hX_ne hX_comp x]
  change (⨆ i : Fin n, g i) = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ g
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ ?_
    exact Finset.le_sup' g (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact le_ciSup (Finite.bddAbove_range g) i

/-- Feasibility characterization for `supportEpigraphSet`: for `0 < n`, nonempty compact `X`,
and any dual norm coinciding with `ℓ∞`, `sup_{v ∈ X} ‖x - v‖_* ≤ λ` holds if and only if
`σ_X(e_i) - e_iᵀ x ≤ λ` and `σ_X(-e_i) + e_iᵀ x ≤ λ` for all `i : Fin n`. -/
theorem supDualNormDist_le_iff_support_bounds {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (he : ∀ x : Fin n → ℝ, dualNorm e x = ‖WithLp.toLp ⊤ x‖)
    (hn : 0 < n) {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (x : Fin n → ℝ) (lam : ℝ) :
    supDualNormDist e X x ≤ lam ↔
      ∀ i : Fin n,
        supportFun X (Pi.single i 1) - dotProduct (Pi.single i 1) x ≤ lam ∧
        supportFun X (-Pi.single i 1) + dotProduct (Pi.single i 1) x ≤ lam := by
  have hsup_eq : supDualNormDist e X x =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦
        max (supportFun X (Pi.single i 1) - dotProduct (Pi.single i 1) x)
          (supportFun X (-Pi.single i 1) + dotProduct (Pi.single i 1) x)) := by
    rw [supDualNormDist_def]
    simp_rw [he]
    exact sup_norm_toLp_top_sub_eq_sup' hn hX_ne hX_comp x
  rw [hsup_eq]
  refine ⟨fun h i ↦ max_le_iff.mp ((Finset.le_sup' _ (Finset.mem_univ i)).trans h),
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ max_le_iff.mpr (h i)⟩

/-- **Corollary 1 (`cor:infty`, Eq. `eq:support_reform`), optimal value equality**:
for `0 ≤ r`, `0 < n`, nonempty compact `X`, and any norm whose dual norm is `ℓ∞`,
the optimal value of the reduced DRRO problem equals that of the support-function
epigraph program. -/
theorem sInf_drroReducedObj_eq_sInf_supportEpigraphSet {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [OpensMeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (he : ∀ x : Fin n → ℝ, dualNorm e x = ‖WithLp.toLp ⊤ x‖)
    {P₀ : Measure W} [IsProbabilityMeasure P₀] (hP₀ : TauCeti.HasFiniteMoment 1 P₀)
    {r : ℝ} (hr : 0 ≤ r) (hn : 0 < n) {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) :
    sInf (drroReducedObj e P₀ r X '' X) = sInf (epigraphObj e P₀ r '' supportEpigraphSet X) := by
  obtain ⟨x₀, hx₀⟩ := id hX_ne
  have hbdd_drro : BddBelow (drroReducedObj e P₀ r X '' X) :=
    bddBelow_image_drroReducedObj e hP₀ r hX_comp
  have hp₀ : (x₀, supDualNormDist e X x₀) ∈ supportEpigraphSet X :=
    ⟨hx₀, (supDualNormDist_le_iff_support_bounds e he hn hX_ne hX_comp x₀ _).mp le_rfl⟩
  have hepi_ne : (supportEpigraphSet X).Nonempty := ⟨(x₀, supDualNormDist e X x₀), hp₀⟩
  have hbdd_epi : BddBelow (epigraphObj e P₀ r '' supportEpigraphSet X) := by
    refine ⟨sInf (drroReducedObj e P₀ r X '' X), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hsup_le : supDualNormDist e X p.1 ≤ p.2 :=
      (supDualNormDist_le_iff_support_bounds e he hn hX_ne hX_comp p.1 p.2).mpr hp.2
    calc
      sInf (drroReducedObj e P₀ r X '' X)
          ≤ drroReducedObj e P₀ r X p.1 := csInf_le hbdd_drro ⟨p.1, hp.1, rfl⟩
      _ ≤ epigraphObj e P₀ r p := by
          simp only [drroReducedObj_apply, epigraphObj_apply]
          gcongr
  refine le_antisymm ?_ ?_
  · refine le_csInf (hepi_ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hsup_le : supDualNormDist e X p.1 ≤ p.2 :=
      (supDualNormDist_le_iff_support_bounds e he hn hX_ne hX_comp p.1 p.2).mpr hp.2
    calc
      sInf (drroReducedObj e P₀ r X '' X)
          ≤ drroReducedObj e P₀ r X p.1 := csInf_le hbdd_drro ⟨p.1, hp.1, rfl⟩
      _ ≤ epigraphObj e P₀ r p := by
          simp only [drroReducedObj_apply, epigraphObj_apply]
          gcongr
  · refine le_csInf (hX_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hp : (x, supDualNormDist e X x) ∈ supportEpigraphSet X :=
      ⟨hx, (supDualNormDist_le_iff_support_bounds e he hn hX_ne hX_comp x _).mp le_rfl⟩
    have heq : drroReducedObj e P₀ r X x = epigraphObj e P₀ r (x, supDualNormDist e X x) := rfl
    rw [heq]
    exact csInf_le hbdd_epi ⟨(x, supDualNormDist e X x), hp, rfl⟩

/-- **Corollary 1 (`cor:infty`, Eq. `eq:support_reform`), optimal solution equivalence**:
for `0 ≤ r`, `0 < n`, nonempty compact `X`, and any norm whose dual norm is `ℓ∞`, `x`
minimizes `drroReducedObj` over `X` if and only if `(x, sup_{v ∈ X} ‖x - v‖_*)` minimizes
`epigraphObj` over `supportEpigraphSet X`. -/
theorem isMinOn_drroReducedObj_iff_isMinOn_supportEpigraphSet {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [MeasurableSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (he : ∀ x : Fin n → ℝ, dualNorm e x = ‖WithLp.toLp ⊤ x‖)
    (P₀ : Measure W) {r : ℝ} (hr : 0 ≤ r) (hn : 0 < n) {X : Set (Fin n → ℝ)}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    IsMinOn (drroReducedObj e P₀ r X) X x ↔
      IsMinOn (epigraphObj e P₀ r) (supportEpigraphSet X) (x, supDualNormDist e X x) := by
  refine ⟨fun hmin p hp ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have hsup_le : supDualNormDist e X p.1 ≤ p.2 :=
      (supDualNormDist_le_iff_support_bounds e he hn hX_ne hX_comp p.1 p.2).mpr hp.2
    calc
      epigraphObj e P₀ r (x, supDualNormDist e X x)
          = drroReducedObj e P₀ r X x := rfl
      _ ≤ drroReducedObj e P₀ r X p.1 := hmin hp.1
      _ ≤ epigraphObj e P₀ r p := by
          simp only [drroReducedObj_apply, epigraphObj_apply]
          gcongr
  · have hp : (y, supDualNormDist e X y) ∈ supportEpigraphSet X :=
      ⟨hy, (supDualNormDist_le_iff_support_bounds e he hn hX_ne hX_comp y _).mp le_rfl⟩
    exact hmin hp

/-- Specialized Corollary 1 optimal value equality for the `ℓ¹` ground space
`W = PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
theorem sInf_drroReducedObj_piLp_one_eq_sInf_supportEpigraphSet
    {P₀ : Measure (PiLp 1 (fun _ : Fin n ↦ ℝ))} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 1 P₀)
    {r : ℝ} (hr : 0 ≤ r) (hn : 0 < n) {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) :
    sInf (drroReducedObj (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)) P₀ r X '' X) =
      sInf (epigraphObj (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)) P₀ r ''
        supportEpigraphSet X) :=
  sInf_drroReducedObj_eq_sInf_supportEpigraphSet
    (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)) dualNorm_piLp_one_eq_norm_toLp_top hP₀ hr hn hX_ne hX_comp

/-- Specialized Corollary 1 optimal solution equivalence for the `ℓ¹` ground space
`W = PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
theorem isMinOn_drroReducedObj_piLp_one_iff_isMinOn_supportEpigraphSet
    (P₀ : Measure (PiLp 1 (fun _ : Fin n ↦ ℝ)))
    {r : ℝ} (hr : 0 ≤ r) (hn : 0 < n) {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    IsMinOn (drroReducedObj (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)) P₀ r X) X x ↔
      IsMinOn (epigraphObj (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)) P₀ r) (supportEpigraphSet X)
        (x, supDualNormDist (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)) X x) :=
  isMinOn_drroReducedObj_iff_isMinOn_supportEpigraphSet
    (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)) dualNorm_piLp_one_eq_norm_toLp_top P₀ hr hn hX_ne hX_comp x

end LInfAndCorollaryOne

/-! ### 4. Concrete Two-Dimensional Non-Vacuity Witnesses -/

section ConcreteWitness

private lemma dualNorm_piLp_one_fin2_eq (x : Fin 2 → ℝ) :
    dualNorm (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) x = max |x 0| |x 1| := by
  rw [dualNorm_piLp_one_eq_norm_toLp_top, PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
  · fin_cases i <;> simp [Real.norm_eq_abs]
  · refine max_le ?_ ?_
    · have h0 := le_ciSup (Finite.bddAbove_range fun j : Fin 2 ↦ ‖(WithLp.toLp ⊤ x) j‖) 0
      simpa [Real.norm_eq_abs] using h0
    · have h1 := le_ciSup (Finite.bddAbove_range fun j : Fin 2 ↦ ‖(WithLp.toLp ⊤ x) j‖) 1
      simpa [Real.norm_eq_abs] using h1

/-- Concrete 2D box witness for Corollary 1 (`n = 2`, `X = Set.Icc ![0, 0] ![2, 2]`,
`P₀ = Measure.dirac 0`, `r = 1`): `supDualNormDist` at `![1, 1]` equals `1`, and `![1, 1]`
minimizes both `drroReducedObj` over `X` and `epigraphObj` over `supportEpigraphSet X`. -/
theorem witness_box2D_supDualNormDist_and_isMinOn :
    let e := WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)
    let X : Set (Fin 2 → ℝ) := Set.Icc (![0, 0] : Fin 2 → ℝ) ![2, 2]
    let x₀ : Fin 2 → ℝ := ![1, 1]
    let P₀ : Measure (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := Measure.dirac 0
    supDualNormDist e X x₀ = 1 ∧
      IsMinOn (drroReducedObj e P₀ 1 X) X x₀ ∧
      IsMinOn (epigraphObj e P₀ 1) (supportEpigraphSet X) (x₀, 1) := by
  dsimp only
  let e := WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)
  let X : Set (Fin 2 → ℝ) := Set.Icc (![0, 0] : Fin 2 → ℝ) ![2, 2]
  let x₀ : Fin 2 → ℝ := ![1, 1]
  let P₀ : Measure (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := Measure.dirac 0
  have h00_mem : (![0, 0] : Fin 2 → ℝ) ∈ X :=
    ⟨le_rfl, fun i ↦ by fin_cases i <;> norm_num⟩
  have h22_mem : (![2, 2] : Fin 2 → ℝ) ∈ X :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, le_rfl⟩
  have hx₀_mem : x₀ ∈ X :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], fun i ↦ by fin_cases i <;> norm_num [x₀]⟩
  have hX_ne : X.Nonempty := ⟨x₀, hx₀_mem⟩
  have hX_comp : IsCompact X := isCompact_Icc
  have hcont : Continuous (fun v : Fin 2 → ℝ ↦ dualNorm e (x₀ - v)) :=
    (continuous_dualNorm e).comp (continuous_const.sub continuous_id)
  have hbdd : BddAbove ((fun v : Fin 2 → ℝ ↦ dualNorm e (x₀ - v)) '' X) :=
    (hX_comp.image hcont).bddAbove
  have hsup_eq : supDualNormDist e X x₀ = 1 := by
    rw [supDualNormDist_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hX_ne.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [dualNorm_piLp_one_fin2_eq]
      have hv0_lo : (0 : ℝ) ≤ v 0 := hv.1 0
      have hv0_hi : v 0 ≤ 2 := hv.2 0
      have hv1_lo : (0 : ℝ) ≤ v 1 := hv.1 1
      have hv1_hi : v 1 ≤ 2 := hv.2 1
      simp only [Pi.sub_apply, x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_le_iff, abs_le, abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · have hval : dualNorm e (x₀ - (![0, 0] : Fin 2 → ℝ)) = 1 := by
        rw [dualNorm_piLp_one_fin2_eq]
        norm_num [x₀]
      rw [← hval]
      exact le_csSup hbdd ⟨![0, 0], h00_mem, rfl⟩
  have hmin_drro : IsMinOn (drroReducedObj e P₀ 1 X) X x₀ := by
    intro x _
    have hcont_x : Continuous (fun v : Fin 2 → ℝ ↦ dualNorm e (x - v)) :=
      (continuous_dualNorm e).comp (continuous_const.sub continuous_id)
    have hbdd_x : BddAbove ((fun v : Fin 2 → ℝ ↦ dualNorm e (x - v)) '' X) :=
      (hX_comp.image hcont_x).bddAbove
    have hle0 : dualNorm e (x - (![0, 0] : Fin 2 → ℝ)) ≤ supDualNormDist e X x :=
      le_csSup hbdd_x ⟨![0, 0], h00_mem, rfl⟩
    have hle2 : dualNorm e (x - (![2, 2] : Fin 2 → ℝ)) ≤ supDualNormDist e X x :=
      le_csSup hbdd_x ⟨![2, 2], h22_mem, rfl⟩
    rw [dualNorm_piLp_one_fin2_eq] at hle0 hle2
    simp only [Pi.sub_apply, Matrix.cons_val_zero, sub_zero] at hle0 hle2
    have hx0_abs : |x 0| ≤ supDualNormDist e X x := (le_max_left _ _).trans hle0
    have hx2_abs : |x 0 - 2| ≤ supDualNormDist e X x := (le_max_left _ _).trans hle2
    have hx0_hi : x 0 ≤ supDualNormDist e X x := (abs_le.mp hx0_abs).2
    have hx2_lo : -supDualNormDist e X x ≤ x 0 - 2 := (abs_le.mp hx2_abs).1
    have h1_le : 1 ≤ supDualNormDist e X x := by linarith
    simp only [drroReducedObj_apply, P₀, integral_dirac, map_zero, zero_dotProduct, zero_add,
      one_mul, hsup_eq]
    exact h1_le
  have hmin_epi := (isMinOn_drroReducedObj_piLp_one_iff_isMinOn_supportEpigraphSet
    P₀ zero_le_one (by decide : 0 < 2) hX_ne hX_comp x₀).mp hmin_drro
  rw [hsup_eq] at hmin_epi
  exact ⟨hsup_eq, hmin_drro, hmin_epi⟩

/-- Concrete 2D V-representation witness (`m = 2`, `v = ![![0, 0], ![2, 2]]`,
`P₀ = Measure.dirac 0`, `r = 1`): verifies `supDualNormDist_convexHull_range` and optimal
solution equivalence on `vRepEpigraphSet`. -/
theorem witness_vRep2D_supDualNormDist_and_isMinOn :
    let e := WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)
    let v : Fin 2 → (Fin 2 → ℝ) := ![ (![0, 0] : Fin 2 → ℝ), ![2, 2] ]
    let X : Set (Fin 2 → ℝ) := convexHull ℝ (Set.range v)
    let x₀ : Fin 2 → ℝ := ![1, 1]
    let P₀ : Measure (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := Measure.dirac 0
    supDualNormDist e X x₀ = 1 ∧
      IsMinOn (drroReducedObj e P₀ 1 X) X x₀ ∧
      IsMinOn (epigraphObj e P₀ 1) (vRepEpigraphSet e v) (x₀, 1) := by
  dsimp only
  let e := WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)
  let v : Fin 2 → (Fin 2 → ℝ) := ![ (![0, 0] : Fin 2 → ℝ), ![2, 2] ]
  let X : Set (Fin 2 → ℝ) := convexHull ℝ (Set.range v)
  let x₀ : Fin 2 → ℝ := ![1, 1]
  let P₀ : Measure (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := Measure.dirac 0
  have hv0_mem : (![0, 0] : Fin 2 → ℝ) ∈ X := subset_convexHull ℝ (Set.range v) ⟨0, rfl⟩
  have hv1_mem : (![2, 2] : Fin 2 → ℝ) ∈ X := subset_convexHull ℝ (Set.range v) ⟨1, rfl⟩
  have hsup_eq : supDualNormDist e X x₀ = 1 := by
    rw [supDualNormDist_convexHull_range e (by decide : 0 < 2) v x₀]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> (rw [dualNorm_piLp_one_fin2_eq]; norm_num [v, x₀])
    · have h0 := Finset.le_sup' (fun i : Fin 2 ↦ dualNorm e (x₀ - v i))
        (Finset.mem_univ (0 : Fin 2))
      have hval : dualNorm e (x₀ - v 0) = 1 := by
        rw [dualNorm_piLp_one_fin2_eq]; norm_num [v, x₀]
      linarith
  have hX_comp : IsCompact X := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range v)
  have hmin_drro : IsMinOn (drroReducedObj e P₀ 1 X) X x₀ := by
    intro x _
    have hcont_x : Continuous (fun u : Fin 2 → ℝ ↦ dualNorm e (x - u)) :=
      (continuous_dualNorm e).comp (continuous_const.sub continuous_id)
    have hbdd_x : BddAbove ((fun u : Fin 2 → ℝ ↦ dualNorm e (x - u)) '' X) :=
      (hX_comp.image hcont_x).bddAbove
    have hle0 : dualNorm e (x - (![0, 0] : Fin 2 → ℝ)) ≤ supDualNormDist e X x :=
      le_csSup hbdd_x ⟨![0, 0], hv0_mem, rfl⟩
    have hle2 : dualNorm e (x - (![2, 2] : Fin 2 → ℝ)) ≤ supDualNormDist e X x :=
      le_csSup hbdd_x ⟨![2, 2], hv1_mem, rfl⟩
    rw [dualNorm_piLp_one_fin2_eq] at hle0 hle2
    simp only [Pi.sub_apply, Matrix.cons_val_zero, sub_zero] at hle0 hle2
    have hx0_abs : |x 0| ≤ supDualNormDist e X x := (le_max_left _ _).trans hle0
    have hx2_abs : |x 0 - 2| ≤ supDualNormDist e X x := (le_max_left _ _).trans hle2
    have hx0_hi : x 0 ≤ supDualNormDist e X x := (abs_le.mp hx0_abs).2
    have hx2_lo : -supDualNormDist e X x ≤ x 0 - 2 := (abs_le.mp hx2_abs).1
    have h1_le : 1 ≤ supDualNormDist e X x := by linarith
    simp only [drroReducedObj_apply, P₀, integral_dirac, map_zero, zero_dotProduct, zero_add,
      one_mul, hsup_eq]
    exact h1_le
  have hmin_epi := (isMinOn_drroReducedObj_iff_isMinOn_vRepEpigraphSet
    e P₀ zero_le_one (by decide : 0 < 2) v x₀).mp hmin_drro
  rw [hsup_eq] at hmin_epi
  exact ⟨hsup_eq, hmin_drro, hmin_epi⟩

end ConcreteWitness

end Papers.arxiv_2412_15406
