module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiji Yang, Wanyi Chen, Huan Zhang, Yitian
   Xu, Lei Shi, Jianhua Zhao, "A Safe Screening Rule with Bi-level Optimization of $\nu$ Support
   Vector Machine", arXiv:2403.01769 (v1), https://arxiv.org/abs/2403.01769v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01769.ScreeningBounds

/-!
# SRBO-$\nu$-SVM, Reduced QPP Equivalence, Sequential Screening, and Bi-Level $\delta$-Subproblem

This module formalizes Section 3.4 (`The Proposed Safe Screening Rule with Bi-level Optimization
for \nu-SVM`) and Section 3.5 (`The Algorithm for SRBO-\nu-SVM`, Eq. `(27)` and Algorithm 1) of
Zhiji Yang et al., *A Safe Screening Rule with Bi-level Optimization of $\nu$ Support Vector
Machine* (`arXiv:2403.01769v1`):

1. **SRBO-$\nu$-SVM screening rule** (Corollary 3, Eqs. `(22)`–`(23)`):
   `srbo_nuSVM_screen_zero`, `srbo_nuSVM_screen_inv_card`, and their concrete instantiations
   `srbo_nuSVM_screen_zero_computable` and `srbo_nuSVM_screen_inv_card_computable` with
   `srboRhoUpper` and `srboRhoLower`.
2. **Reduced dual quadratic program equivalence** (Eq. `(24)`):
   `srboCombineAlpha`, `IsSRBOReducedDualFeasible`, `srboReducedDualObj`,
   `IsSRBOReducedDualOpt`, exact feasibility and objective decompositions, and
   `isNuSVMDualOpt_srboCombineAlpha_of_reducedOpt` proving that solving the reduced QPP over the
   active index set $S = D^c$ recovers a global dual optimum of the full $\nu$-SVM problem.
3. **Sequential SRBO-$\nu$-SVM & Algorithm 1 soundness** (Corollary 4,
   Eqs. `(25)`–`(26)`, and Algorithm 1 `\label{Algorithm1}`):
   `sequential_srbo_nuSVM_screen_zero`, `sequential_srbo_nuSVM_screen_inv_card`, and
   `algorithm1_sequential_soundness` proving inductive safety and reduced-QPP exactness across
   an entire monotone grid $\nu_0 \le \nu_1 \le \cdots \le \nu_K$.
4. **Bi-level partial-variable $\delta$-subproblem** (Eq. `(27)`):
   `srboCombineDelta`, `IsSRBOReducedDeltaFeasible`, and
   `srboCombineDelta_mem_nuSVMDeltaSet_of_reduced` proving feasibility preservation when
   re-optimizing only violated coordinates $\mathcal{N}$ of $\delta_k$.
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2403_01769

section SRBOScreeningRule

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- Corollary 3 (`\label{corollary3}`, SRBO-$\nu$-SVM, Eq. `(22)`): given $\nu_0 \le \nu_1$,
dual optimal solution $\alpha^0$ at $\nu_0$ with $w_0 = Z^\top \alpha^0$, KKT optimal solution
$(w_1, \xi_1, \rho_1^*, \alpha^1, \beta^1, \gamma^1)$ at $\nu_1$, any shift
$\delta \in \Delta(\alpha^0, \nu_1)$, $c = w_0 + \frac{1}{2} Z^\top \delta$,
$r = \|c\|^2 - \|w_0\|^2$, and any upper bound $\rho_1^* \le \rho_{\mathrm{upper}}$, if
$Z_i c - |r|^{1/2} \|Z_i\| > \rho_{\mathrm{upper}}$, then $\alpha_i^1 = 0$. -/
theorem srbo_nuSVM_screen_zero
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν₀ ν₁ : ℝ}
    {α₀ : ι → ℝ} {w₀ : H}
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ} {γ₁ : ℝ}
    {δ : ι → ℝ} {ρUpper : ℝ} {i : ι}
    (hν : ν₀ ≤ ν₁)
    (hopt₀ : IsNuSVMDualOpt Φ x y ν₀ α₀)
    (hw₀ : w₀ = nuSVMPrimalWeight Φ x y α₀)
    (hkkt₁ : IsNuSVMKKT Φ x y ν₁ w₁ ξ₁ ρ₁Star α₁ β₁ γ₁)
    (hδ : δ ∈ nuSVMDeltaSet α₀ ν₁)
    (hρ : ρ₁Star ≤ ρUpper)
    (hscreen :
      let c := srboCenter Φ x y w₀ δ
      let r := srboRadiusSq c w₀
      ρUpper < ⟪signedFeature Φ x y i, c⟫_ℝ - Real.sqrt |r| * ‖signedFeature Φ x y i‖) :
    α₁ i = 0 := by
  dsimp only at hscreen
  set c := srboCenter Φ x y w₀ δ
  set r := srboRadiusSq c w₀
  have hopt₁ := (isNuSVMPrimalOpt_and_dualOpt_of_kkt hkkt₁).2
  have hw₁_mem := (mem_srboWeightRegion_of_isNuSVMDualOpt hν hopt₀ hopt₁ hw₀
    hkkt₁.stationarity_w hδ).1
  refine alpha_eq_zero_of_forall_mem_gt_rhoUpper hkkt₁ hw₁_mem hρ fun w hw ↦ ?_
  have hlow := (signedFeature_inner_bounds_of_mem_srboWeightRegion (Φ := Φ) (x := x) (y := y)
    (i := i) hw).1
  linarith [mul_comm (‖signedFeature Φ x y i‖) (Real.sqrt |r|)]

/-- Corollary 3 (`\label{corollary3}`, SRBO-$\nu$-SVM, Eq. `(23)`): under the hypotheses of
`srbo_nuSVM_screen_zero` and any lower bound $\rho_{\mathrm{lower}} \le \rho_1^*$, if
$Z_j c + |r|^{1/2} \|Z_j\| < \rho_{\mathrm{lower}}$, then $\alpha_j^1 = 1/l$. -/
theorem srbo_nuSVM_screen_inv_card
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν₀ ν₁ : ℝ}
    {α₀ : ι → ℝ} {w₀ : H}
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ} {γ₁ : ℝ}
    {δ : ι → ℝ} {ρLower : ℝ} {j : ι}
    (hν : ν₀ ≤ ν₁)
    (hopt₀ : IsNuSVMDualOpt Φ x y ν₀ α₀)
    (hw₀ : w₀ = nuSVMPrimalWeight Φ x y α₀)
    (hkkt₁ : IsNuSVMKKT Φ x y ν₁ w₁ ξ₁ ρ₁Star α₁ β₁ γ₁)
    (hδ : δ ∈ nuSVMDeltaSet α₀ ν₁)
    (hρ : ρLower ≤ ρ₁Star)
    (hscreen :
      let c := srboCenter Φ x y w₀ δ
      let r := srboRadiusSq c w₀
      ⟪signedFeature Φ x y j, c⟫_ℝ + Real.sqrt |r| * ‖signedFeature Φ x y j‖ < ρLower) :
    α₁ j = 1 / (Fintype.card ι : ℝ) := by
  dsimp only at hscreen
  set c := srboCenter Φ x y w₀ δ
  set r := srboRadiusSq c w₀
  have hopt₁ := (isNuSVMPrimalOpt_and_dualOpt_of_kkt hkkt₁).2
  have hw₁_mem := (mem_srboWeightRegion_of_isNuSVMDualOpt hν hopt₀ hopt₁ hw₀
    hkkt₁.stationarity_w hδ).1
  refine alpha_eq_inv_card_of_forall_mem_lt_rhoLower hkkt₁ hw₁_mem hρ fun w hw ↦ ?_
  have hup := (signedFeature_inner_bounds_of_mem_srboWeightRegion (Φ := Φ) (x := x) (y := y)
    (i := j) hw).2
  linarith [mul_comm (‖signedFeature Φ x y j‖) (Real.sqrt |r|)]

/-- Corollary 3 instantiated directly with the computable upper bound
$\rho_{\mathrm{upper}}$ from Corollary 2 (`srboRhoUpper`). -/
theorem srbo_nuSVM_screen_zero_computable
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν₀ ν₁ : ℝ}
    (hν₁_nn : 0 ≤ ν₁) (hν : ν₀ ≤ ν₁)
    {α₀ : ι → ℝ} {w₀ : H}
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ} {γ₁ : ℝ}
    {δ : ι → ℝ} {σ : Fin (Fintype.card ι) ≃ ι} {kUp : Fin (Fintype.card ι)} {i : ι}
    (hopt₀ : IsNuSVMDualOpt Φ x y ν₀ α₀)
    (hw₀ : w₀ = nuSVMPrimalWeight Φ x y α₀)
    (hkkt₁ : IsNuSVMKKT Φ x y ν₁ w₁ ξ₁ ρ₁Star α₁ β₁ γ₁)
    (hδ : δ ∈ nuSVMDeltaSet α₀ ν₁)
    (hord : IsDescendingMarginOrder Φ x y w₁ σ)
    (hkUp : (kUp : ℕ) + 1 = Int.toNat ⌊(Fintype.card ι : ℝ) - ν₁ * (Fintype.card ι : ℝ)⌋)
    (hscreen :
      let c := srboCenter Φ x y w₀ δ
      let r := srboRadiusSq c w₀
      srboRhoUpper Φ x y c r (σ kUp) <
        ⟪signedFeature Φ x y i, c⟫_ℝ - Real.sqrt |r| * ‖signedFeature Φ x y i‖) :
    α₁ i = 0 := by
  have hopt₁ := (isNuSVMPrimalOpt_and_dualOpt_of_kkt hkkt₁).2
  have hw₁_mem := (mem_srboWeightRegion_of_isNuSVMDualOpt hν hopt₀ hopt₁ hw₀
    hkkt₁.stationarity_w hδ).1
  exact srbo_nuSVM_screen_zero hν hopt₀ hw₀ hkkt₁ hδ
    (rhoStar_le_srboRhoUpper hν₁_nn hkkt₁ hw₁_mem hord hkUp) hscreen

/-- Corollary 3 instantiated directly with the computable lower bound
$\rho_{\mathrm{lower}}$ from Corollary 2 (`srboRhoLower`). -/
theorem srbo_nuSVM_screen_inv_card_computable
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν₀ ν₁ : ℝ}
    (hν₁_nn : 0 ≤ ν₁) (hν : ν₀ ≤ ν₁)
    {α₀ : ι → ℝ} {w₀ : H}
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ} {γ₁ : ℝ}
    {δ : ι → ℝ} {σ : Fin (Fintype.card ι) ≃ ι} {kLow : Fin (Fintype.card ι)} {j : ι}
    (hopt₀ : IsNuSVMDualOpt Φ x y ν₀ α₀)
    (hw₀ : w₀ = nuSVMPrimalWeight Φ x y α₀)
    (hkkt₁ : IsNuSVMKKT Φ x y ν₁ w₁ ξ₁ ρ₁Star α₁ β₁ γ₁)
    (hδ : δ ∈ nuSVMDeltaSet α₀ ν₁)
    (hord : IsDescendingMarginOrder Φ x y w₁ σ)
    (hkLow : (kLow : ℕ) = Int.toNat ⌊(Fintype.card ι : ℝ) - ν₁ * (Fintype.card ι : ℝ)⌋)
    (hscreen :
      let c := srboCenter Φ x y w₀ δ
      let r := srboRadiusSq c w₀
      ⟪signedFeature Φ x y j, c⟫_ℝ + Real.sqrt |r| * ‖signedFeature Φ x y j‖ <
        srboRhoLower Φ x y c r (σ kLow)) :
    α₁ j = 1 / (Fintype.card ι : ℝ) := by
  have hopt₁ := (isNuSVMPrimalOpt_and_dualOpt_of_kkt hkkt₁).2
  have hw₁_mem := (mem_srboWeightRegion_of_isNuSVMDualOpt hν hopt₀ hopt₁ hw₀
    hkkt₁.stationarity_w hδ).1
  exact srbo_nuSVM_screen_inv_card hν hopt₀ hw₀ hkkt₁ hδ
    (srboRhoLower_le_rhoStar hν₁_nn hkkt₁ hw₁_mem hord hkLow) hscreen

/-- Index set $D_0$ of samples screened to $\alpha_i^1 = 0$ by SRBO-$\nu$-SVM `(22)`. -/
noncomputable def srboScreenedZeroSet (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (c : H) (r ρUpper : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦
    ρUpper < ⟪signedFeature Φ x y i, c⟫_ℝ - Real.sqrt |r| * ‖signedFeature Φ x y i‖

/-- Index set $D_1$ of samples screened to $\alpha_j^1 = 1/l$ by SRBO-$\nu$-SVM `(23)`. -/
noncomputable def srboScreenedUpperSet (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (c : H) (r ρLower : ℝ) : Finset ι :=
  Finset.univ.filter fun j ↦
    ⟪signedFeature Φ x y j, c⟫_ℝ + Real.sqrt |r| * ‖signedFeature Φ x y j‖ < ρLower

/-- Combined inactive sample index set $D = D_0 \cup D_1$ screened by SRBO-$\nu$-SVM. -/
noncomputable def srboScreenedSet [DecidableEq ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (c : H) (r ρLower ρUpper : ℝ) : Finset ι :=
  srboScreenedZeroSet Φ x y c r ρUpper ∪ srboScreenedUpperSet Φ x y c r ρLower

/-- Prescribed dual values $\alpha_D$ on the screened inactive set $D$: $0$ on $D_0$ and $1/l$
otherwise. -/
noncomputable def srboScreenedValues (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (c : H) (r ρUpper : ℝ) (i : ι) : ℝ := by
  classical
  exact if i ∈ srboScreenedZeroSet Φ x y c r ρUpper then 0 else 1 / (Fintype.card ι : ℝ)

/-- Every sample in $D = D_0 \cup D_1$ has $\alpha_i^1 = \mathrm{srboScreenedValues}(i)$ when
$\rho_{\mathrm{lower}} \le \rho_1^* \le \rho_{\mathrm{upper}}$. -/
theorem eq_srboScreenedValues_of_mem_srboScreenedSet [DecidableEq ι]
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν₀ ν₁ : ℝ}
    {α₀ : ι → ℝ} {w₀ : H}
    {w₁ : H} {ξ₁ : ι → ℝ} {ρ₁Star : ℝ} {α₁ β₁ : ι → ℝ} {γ₁ : ℝ}
    {δ : ι → ℝ} {ρLower ρUpper : ℝ} {i : ι}
    (hν : ν₀ ≤ ν₁)
    (hopt₀ : IsNuSVMDualOpt Φ x y ν₀ α₀)
    (hw₀ : w₀ = nuSVMPrimalWeight Φ x y α₀)
    (hkkt₁ : IsNuSVMKKT Φ x y ν₁ w₁ ξ₁ ρ₁Star α₁ β₁ γ₁)
    (hδ : δ ∈ nuSVMDeltaSet α₀ ν₁)
    (hρLow : ρLower ≤ ρ₁Star) (hρUp : ρ₁Star ≤ ρUpper)
    (hi : i ∈ srboScreenedSet Φ x y (srboCenter Φ x y w₀ δ)
      (srboRadiusSq (srboCenter Φ x y w₀ δ) w₀) ρLower ρUpper) :
    α₁ i = srboScreenedValues Φ x y (srboCenter Φ x y w₀ δ)
      (srboRadiusSq (srboCenter Φ x y w₀ δ) w₀) ρUpper i := by
  classical
  have : Nonempty ι := ⟨i⟩
  set c := srboCenter Φ x y w₀ δ
  set r := srboRadiusSq c w₀
  rw [srboScreenedSet, Finset.mem_union] at hi
  rcases hi with hi0 | hi1
  · simp only [srboScreenedValues, hi0, ↓reduceIte]
    rw [srboScreenedZeroSet, Finset.mem_filter] at hi0
    exact srbo_nuSVM_screen_zero hν hopt₀ hw₀ hkkt₁ hδ hρUp hi0.2
  · have hnot0 : i ∉ srboScreenedZeroSet Φ x y c r ρUpper := by
      intro hi0
      rw [srboScreenedZeroSet, Finset.mem_filter] at hi0
      have h0 := srbo_nuSVM_screen_zero hν hopt₀ hw₀ hkkt₁ hδ hρUp hi0.2
      rw [srboScreenedUpperSet, Finset.mem_filter] at hi1
      have h1 := srbo_nuSVM_screen_inv_card hν hopt₀ hw₀ hkkt₁ hδ hρLow hi1.2
      have hl_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      linarith [show (0 : ℝ) < 1 / (Fintype.card ι : ℝ) by positivity]
    simp only [srboScreenedValues, hnot0, ↓reduceIte]
    rw [srboScreenedUpperSet, Finset.mem_filter] at hi1
    exact srbo_nuSVM_screen_inv_card hν hopt₀ hw₀ hkkt₁ hδ hρLow hi1.2

end SRBOScreeningRule

section ReducedQPP

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sum_filter_eq_sum_subtype [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (g : ι → ℝ) :
    ∑ i ∈ Finset.univ.filter P, g i = ∑ s : {i : ι // P i}, g s.1 := by
  have himg :
      (Finset.univ : Finset {i : ι // P i}).map ⟨Subtype.val, Subtype.val_injective⟩ =
        Finset.univ.filter P := by
    ext i
    simp
  rw [← himg, Finset.sum_map]
  rfl

/-- Combine fixed dual variables $\alpha_D$ on screened indices $D$ with active dual variables
$\alpha_S$ on $S = \{i \in \iota \mid i \notin D\}$ (Step 4, line 507 of Algorithm 1). -/
def srboCombineAlpha [DecidableEq ι] (D : Finset ι) (αD : ι → ℝ)
    (αS : {i : ι // i ∉ D} → ℝ) (i : ι) : ℝ :=
  if hi : i ∈ D then αD i else αS ⟨i, hi⟩

lemma srboCombineAlpha_def [DecidableEq ι] (D : Finset ι) (αD : ι → ℝ)
    (αS : {i : ι // i ∉ D} → ℝ) (i : ι) :
    srboCombineAlpha D αD αS i = if hi : i ∈ D then αD i else αS ⟨i, hi⟩ := rfl

@[simp] lemma srboCombineAlpha_of_mem [DecidableEq ι] {D : Finset ι} {αD : ι → ℝ}
    {αS : {i : ι // i ∉ D} → ℝ} {i : ι} (hi : i ∈ D) :
    srboCombineAlpha D αD αS i = αD i := by
  simp [srboCombineAlpha, hi]

@[simp] lemma srboCombineAlpha_of_notMem [DecidableEq ι] {D : Finset ι} {αD : ι → ℝ}
    {αS : {i : ι // i ∉ D} → ℝ} {i : ι} (hi : i ∉ D) :
    srboCombineAlpha D αD αS i = αS ⟨i, hi⟩ := by
  simp [srboCombineAlpha, hi]

/-- Restrict a full dual vector $\alpha : \iota \to \mathbb{R}$ to the active subtype
$S = \{i \mid i \notin D\}$. -/
def srboRestrictActive (D : Finset ι) (α : ι → ℝ) (s : {i : ι // i ∉ D}) : ℝ :=
  α s.1

theorem srboCombineAlpha_restrictActive [DecidableEq ι] {D : Finset ι} {αD α : ι → ℝ}
    (hD : ∀ i ∈ D, α i = αD i) :
    srboCombineAlpha D αD (srboRestrictActive D α) = α := by
  ext i
  by_cases hi : i ∈ D
  · simp [hi, hD i hi]
  · simp [hi, srboRestrictActive]

/-- Reduced dual feasible set $\bar{\mathcal{A}}_{\nu_1}$ on the active variables
$S = \{i \mid i \notin D\}$ (Eq. `(24)`):
$\sum_{s \in S} \alpha_S(s) \ge \nu_1 - \sum_{i \in D} \alpha_D(i)$ and
$0 \le \alpha_S(s) \le 1/l$. -/
def IsSRBOReducedDualFeasible [Fintype ι] [DecidableEq ι]
    (D : Finset ι) (αD : ι → ℝ)
    (ν₁ : ℝ) (αS : {i : ι // i ∉ D} → ℝ) : Prop :=
  ν₁ - ∑ i ∈ D, αD i ≤ ∑ s : {i : ι // i ∉ D}, αS s ∧
    ∀ s : {i : ι // i ∉ D}, 0 ≤ αS s ∧ αS s ≤ 1 / (Fintype.card ι : ℝ)

lemma sum_srboCombineAlpha_eq [Fintype ι] [DecidableEq ι] (D : Finset ι) (αD : ι → ℝ)
    (αS : {i : ι // i ∉ D} → ℝ) :
    ∑ i : ι, srboCombineAlpha D αD αS i =
      (∑ i ∈ D, αD i) + ∑ s : {i : ι // i ∉ D}, αS s := by
  have hsplit :
      ∑ i : ι, srboCombineAlpha D αD αS i =
        (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ D), srboCombineAlpha D αD αS i) +
          ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ D), srboCombineAlpha D αD αS i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ D)
      (srboCombineAlpha D αD αS)).symm
  have hD_filter : Finset.univ.filter (fun i : ι ↦ i ∈ D) = D := by
    ext i; simp
  have hD_sum :
      ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ D), srboCombineAlpha D αD αS i =
        ∑ i ∈ D, αD i := by
    rw [hD_filter]
    exact Finset.sum_congr rfl fun i hi ↦ srboCombineAlpha_of_mem hi
  have hS_sum :
      ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ D), srboCombineAlpha D αD αS i =
        ∑ s : {i : ι // i ∉ D}, αS s := by
    rw [sum_filter_eq_sum_subtype]
    exact Finset.sum_congr rfl fun s _ ↦ srboCombineAlpha_of_notMem s.2
  rw [hsplit, hD_sum, hS_sum]

/-- Exact feasibility equivalence between the reduced problem $\bar{\mathcal{A}}_{\nu_1}$ and
the full dual problem $\mathcal{A}_{\nu_1}$ when $\alpha_D$ satisfies box bounds on $D$. -/
theorem isNuSVMDualFeasible_srboCombineAlpha_iff [Fintype ι] [DecidableEq ι]
    {D : Finset ι} {αD : ι → ℝ} {ν₁ : ℝ}
    (hD_box : ∀ i ∈ D, 0 ≤ αD i ∧ αD i ≤ 1 / (Fintype.card ι : ℝ))
    (αS : {i : ι // i ∉ D} → ℝ) :
    IsNuSVMDualFeasible ν₁ (srboCombineAlpha D αD αS) ↔
      IsSRBOReducedDualFeasible D αD ν₁ αS := by
  rw [isNuSVMDualFeasible_iff]
  simp only [IsSRBOReducedDualFeasible, sum_srboCombineAlpha_eq]
  refine ⟨fun ⟨hsum, hbox⟩ ↦ ⟨by linarith, fun s ↦ ?_⟩,
    fun ⟨hsum, hbox⟩ ↦ ⟨by linarith, fun i ↦ ?_⟩⟩
  · simpa [s.2] using hbox s.1
  · by_cases hi : i ∈ D
    · simp only [srboCombineAlpha_of_mem hi]
      exact hD_box i hi
    · simpa [hi] using hbox ⟨i, hi⟩

/-- Reduced dual objective $F_{\mathrm{reduced}}(\alpha_S) = \frac{1}{2}\alpha_S^\top Q_{S,S}
\alpha_S + (Q_{S,D} \alpha_D)^\top \alpha_S$ on active variables $S$ (Eq. `(24)`). -/
noncomputable def srboReducedDualObj [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (D : Finset ι) (αD : ι → ℝ) (αS : {i : ι // i ∉ D} → ℝ) : ℝ :=
  let Q := nuSVMGramMatrix Φ x y
  (1 / 2 : ℝ) * ∑ s₁ : {i : ι // i ∉ D}, ∑ s₂ : {i : ι // i ∉ D}, αS s₁ * Q s₁.1 s₂.1 * αS s₂ +
    ∑ s : {i : ι // i ∉ D}, (∑ j ∈ D, Q s.1 j * αD j) * αS s

/-- Constant screened quadratic term $\frac{1}{2} \alpha_D^\top Q_{D,D} \alpha_D$. -/
noncomputable def srboScreenedConstObj (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (D : Finset ι) (αD : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ D, ∑ j ∈ D, αD i * nuSVMGramMatrix Φ x y i j * αD j

/-- Exact decomposition $F(\mathrm{combine}(\alpha_S, \alpha_D)) = F_{\mathrm{reduced}}(\alpha_S)
+ \frac{1}{2} \alpha_D^\top Q_{D,D} \alpha_D$ (Eq. `(24)`). -/
theorem nuSVMDualObj_srboCombineAlpha_eq [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (D : Finset ι) (αD : ι → ℝ) (αS : {i : ι // i ∉ D} → ℝ) :
    nuSVMDualObj Φ x y (srboCombineAlpha D αD αS) =
      srboReducedDualObj Φ x y D αD αS + srboScreenedConstObj Φ x y D αD := by
  let Q : Matrix ι ι ℝ := nuSVMGramMatrix Φ x y
  let α : ι → ℝ := srboCombineAlpha D αD αS
  have hQ_sym : ∀ i j, Q i j = Q j i := fun i j ↦ by
    simpa [Q] using congrFun (congrFun (nuSVMGramMatrix_isSymm Φ x y) j) i
  have hD_filter : Finset.univ.filter (fun i : ι ↦ i ∈ D) = D := by
    ext i; simp
  have hquad :
      nuSVMDualObj Φ x y α = (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, α i * Q i j * α j := by
    rw [nuSVMDualObj_def]
    congr 1
    simp only [dotProduct, mulVec, Q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit_outer :
      ∑ i : ι, ∑ j : ι, α i * Q i j * α j =
        (∑ i ∈ D, ∑ j : ι, α i * Q i j * α j) +
          ∑ s : {i : ι // i ∉ D}, ∑ j : ι, α s.1 * Q s.1 j * α j := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ D)
      (fun i ↦ ∑ j : ι, α i * Q i j * α j)).symm
    rw [hD_filter] at h1
    rw [h1, sum_filter_eq_sum_subtype (fun i ↦ i ∉ D) (fun i ↦ ∑ j : ι, α i * Q i j * α j)]
  have hsplit_inner : ∀ i : ι,
      ∑ j : ι, α i * Q i j * α j =
        (∑ j ∈ D, α i * Q i j * α j) +
          ∑ s : {j : ι // j ∉ D}, α i * Q i s.1 * α s.1 := by
    intro i
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ D)
      (fun j ↦ α i * Q i j * α j)).symm
    rw [hD_filter] at h1
    rw [h1, sum_filter_eq_sum_subtype (fun j ↦ j ∉ D) (fun j ↦ α i * Q i j * α j)]
  have hcross_eq :
      ∑ i ∈ D, ∑ s : {j : ι // j ∉ D}, α i * Q i s.1 * α s.1 =
        ∑ s : {i : ι // i ∉ D}, ∑ j ∈ D, α s.1 * Q s.1 j * α j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hQ_sym i s.1]; ring
  rw [hquad, hsplit_outer]
  have hS_split :
      ∑ s : {i : ι // i ∉ D}, ∑ j : ι, α s.1 * Q s.1 j * α j =
        (∑ s : {i : ι // i ∉ D}, ∑ j ∈ D, α s.1 * Q s.1 j * α j) +
          ∑ s₁ : {i : ι // i ∉ D}, ∑ s₂ : {i : ι // i ∉ D}, α s₁.1 * Q s₁.1 s₂.1 * α s₂.1 := by
    simp only [hsplit_inner, Finset.sum_add_distrib]
  have hD_split :
      ∑ i ∈ D, ∑ j : ι, α i * Q i j * α j =
        (∑ i ∈ D, ∑ j ∈ D, α i * Q i j * α j) +
          ∑ s : {i : ι // i ∉ D}, ∑ j ∈ D, α s.1 * Q s.1 j * α j := by
    simp only [hsplit_inner, Finset.sum_add_distrib, hcross_eq]
  rw [hD_split, hS_split]
  have hDD :
      ∑ i ∈ D, ∑ j ∈ D, α i * Q i j * α j =
        ∑ i ∈ D, ∑ j ∈ D, αD i * Q i j * αD j :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      simp [α, hi, hj]
  have hSD :
      ∑ s : {i : ι // i ∉ D}, ∑ j ∈ D, α s.1 * Q s.1 j * α j =
        ∑ s : {i : ι // i ∉ D}, (∑ j ∈ D, Q s.1 j * αD j) * αS s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [α, srboCombineAlpha_of_notMem s.2, srboCombineAlpha_of_mem hj]
    ring
  have hSS :
      ∑ s₁ : {i : ι // i ∉ D}, ∑ s₂ : {i : ι // i ∉ D}, α s₁.1 * Q s₁.1 s₂.1 * α s₂.1 =
        ∑ s₁ : {i : ι // i ∉ D}, ∑ s₂ : {i : ι // i ∉ D}, αS s₁ * Q s₁.1 s₂.1 * αS s₂ :=
    Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by
      simp [α, s₁.2, s₂.2]
  rw [hDD, hSD, hSS]
  change (1 / 2 : ℝ) *
      (∑ i ∈ D, ∑ j ∈ D, αD i * Q i j * αD j +
        ∑ s : {i : ι // i ∉ D}, (∑ j ∈ D, Q s.1 j * αD j) * αS s +
        ((∑ s : {i : ι // i ∉ D}, (∑ j ∈ D, Q s.1 j * αD j) * αS s) +
          ∑ s₁ : {i : ι // i ∉ D}, ∑ s₂ : {i : ι // i ∉ D}, αS s₁ * Q s₁.1 s₂.1 * αS s₂)) =
      srboReducedDualObj Φ x y D αD αS + srboScreenedConstObj Φ x y D αD
  dsimp only [srboReducedDualObj, srboScreenedConstObj, Q]
  ring

/-- Global optimality for the reduced dual QPP `(24)` on active variables $S$. -/
def IsSRBOReducedDualOpt [Fintype ι] [DecidableEq ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (D : Finset ι) (αD : ι → ℝ) (ν₁ : ℝ) (αSStar : {i : ι // i ∉ D} → ℝ) : Prop :=
  IsSRBOReducedDualFeasible D αD ν₁ αSStar ∧
    ∀ αS, IsSRBOReducedDualFeasible D αD ν₁ αS →
      srboReducedDualObj Φ x y D αD αSStar ≤ srboReducedDualObj Φ x y D αD αS

/-- Safe Screening Exactness Theorem (`\eqref{L030}`): if $D$ is safely screened (i.e. there
exists a dual optimal $\alpha^*$ for $\nu_1$ with $\alpha_i^* = \alpha_D(i)$ for all $i \in D$),
then any optimal solution $\alpha_S^*$ of the reduced problem `IsSRBOReducedDualOpt` combines
with $\alpha_D$ to yield a global dual optimal solution `IsNuSVMDualOpt Φ x y ν₁` of the full
problem `(4)`. -/
theorem isNuSVMDualOpt_srboCombineAlpha_of_reducedOpt [Fintype ι] [DecidableEq ι]
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν₁ : ℝ}
    {D : Finset ι} {αD αStar : ι → ℝ} {αSStar : {i : ι // i ∉ D} → ℝ}
    (hopt : IsNuSVMDualOpt Φ x y ν₁ αStar)
    (hscreen : ∀ i ∈ D, αStar i = αD i)
    (hred : IsSRBOReducedDualOpt Φ x y D αD ν₁ αSStar) :
    IsNuSVMDualOpt Φ x y ν₁ (srboCombineAlpha D αD αSStar) := by
  have hD_box : ∀ i ∈ D, 0 ≤ αD i ∧ αD i ≤ 1 / (Fintype.card ι : ℝ) := fun i hi ↦ by
    rw [← hscreen i hi]; exact hopt.1.2 i
  have hfeas : IsNuSVMDualFeasible ν₁ (srboCombineAlpha D αD αSStar) :=
    (isNuSVMDualFeasible_srboCombineAlpha_iff hD_box αSStar).2 hred.1
  refine ⟨hfeas, fun α hα ↦ ?_⟩
  have hαStar_eq : srboCombineAlpha D αD (srboRestrictActive D αStar) = αStar :=
    srboCombineAlpha_restrictActive hscreen
  have hred_feas_star : IsSRBOReducedDualFeasible D αD ν₁ (srboRestrictActive D αStar) := by
    rw [← isNuSVMDualFeasible_srboCombineAlpha_iff hD_box, hαStar_eq]
    exact hopt.1
  have hle_star :
      nuSVMDualObj Φ x y (srboCombineAlpha D αD αSStar) ≤ nuSVMDualObj Φ x y αStar := by
    rw [← hαStar_eq, nuSVMDualObj_srboCombineAlpha_eq, nuSVMDualObj_srboCombineAlpha_eq]
    linarith [hred.2 _ hred_feas_star]
  exact le_trans hle_star (hopt.2 α hα)

end ReducedQPP

section SequentialAndBiLevel

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- Corollary 4 (`\label{cor-2}`, Sequential SRBO-$\nu$-SVM, Eq. `(25)`): for parameter
sequence $\nu_0 \le \nu_1 \le \cdots \le \nu_K$, given $(w_k, \alpha^k)$ at $\nu_k$, KKT solution
$(w_{k+1}, \xi_{k+1}, \rho_{k+1}^*, \alpha^{k+1}, \beta^{k+1}, \gamma^{k+1})$ at $\nu_{k+1}$,
and $\delta_k$ with $\alpha^k + \delta_k \in \mathcal{A}_{\nu_{k+1}}$,
$Z_i c_k - |r_k|^{1/2} \|Z_i\| > \rho_{\mathrm{upper}}^{(k+1)}$ implies $\alpha_i^{k+1} = 0$. -/
theorem sequential_srbo_nuSVM_screen_zero
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℕ → ℝ} {k : ℕ}
    {α : ℕ → ι → ℝ} {w : ℕ → H}
    {ξ_next : ι → ℝ} {ρ_next : ℝ} {β_next : ι → ℝ} {γ_next : ℝ}
    {δ_k : ι → ℝ} {ρUpper : ℝ} {i : ι}
    (hν : ν k ≤ ν (k + 1))
    (hopt_k : IsNuSVMDualOpt Φ x y (ν k) (α k))
    (hw_k : w k = nuSVMPrimalWeight Φ x y (α k))
    (hkkt_next : IsNuSVMKKT Φ x y (ν (k + 1)) (w (k + 1)) ξ_next ρ_next (α (k + 1)) β_next γ_next)
    (hδ : δ_k ∈ nuSVMDeltaSet (α k) (ν (k + 1)))
    (hρ : ρ_next ≤ ρUpper)
    (hscreen :
      let c_k := srboCenter Φ x y (w k) δ_k
      let r_k := srboRadiusSq c_k (w k)
      ρUpper < ⟪signedFeature Φ x y i, c_k⟫_ℝ - Real.sqrt |r_k| * ‖signedFeature Φ x y i‖) :
    α (k + 1) i = 0 :=
  srbo_nuSVM_screen_zero hν hopt_k hw_k hkkt_next hδ hρ hscreen

/-- Corollary 4 (`\label{cor-2}`, Sequential SRBO-$\nu$-SVM, Eq. `(26)`): under the hypotheses
of `sequential_srbo_nuSVM_screen_zero`,
$Z_j c_k + |r_k|^{1/2} \|Z_j\| < \rho_{\mathrm{lower}}^{(k+1)}$ implies
$\alpha_j^{k+1} = 1/l$. -/
theorem sequential_srbo_nuSVM_screen_inv_card
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℕ → ℝ} {k : ℕ}
    {α : ℕ → ι → ℝ} {w : ℕ → H}
    {ξ_next : ι → ℝ} {ρ_next : ℝ} {β_next : ι → ℝ} {γ_next : ℝ}
    {δ_k : ι → ℝ} {ρLower : ℝ} {j : ι}
    (hν : ν k ≤ ν (k + 1))
    (hopt_k : IsNuSVMDualOpt Φ x y (ν k) (α k))
    (hw_k : w k = nuSVMPrimalWeight Φ x y (α k))
    (hkkt_next : IsNuSVMKKT Φ x y (ν (k + 1)) (w (k + 1)) ξ_next ρ_next (α (k + 1)) β_next γ_next)
    (hδ : δ_k ∈ nuSVMDeltaSet (α k) (ν (k + 1)))
    (hρ : ρLower ≤ ρ_next)
    (hscreen :
      let c_k := srboCenter Φ x y (w k) δ_k
      let r_k := srboRadiusSq c_k (w k)
      ⟪signedFeature Φ x y j, c_k⟫_ℝ + Real.sqrt |r_k| * ‖signedFeature Φ x y j‖ < ρLower) :
    α (k + 1) j = 1 / (Fintype.card ι : ℝ) :=
  srbo_nuSVM_screen_inv_card hν hopt_k hw_k hkkt_next hδ hρ hscreen

/-- Algorithm 1 (`\label{Algorithm1}`, SRBO-$\nu$-SVM) multi-stage soundness theorem: along any
monotone parameter sequence $\nu_0 \le \nu_1 \le \cdots \le \nu_K$, if at every step $k < K$ we
have a valid shift $\delta_k \in \Delta(\alpha^k, \nu_{k+1})$ and valid threshold bounds
$\rho_{\mathrm{lower}}^{(k+1)} \le \rho_{k+1}^* \le \rho_{\mathrm{upper}}^{(k+1)}$, then at
every stage $k < K$ the screened coordinates $D_{k+1}$ match the true dual optimum
$\alpha^{k+1}$ and any reduced-QPP minimizer reconstructs a global dual optimum at $\nu_{k+1}$. -/
theorem algorithm1_sequential_soundness [DecidableEq ι]
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {K : ℕ} {ν : ℕ → ℝ}
    {α : ℕ → ι → ℝ} {w : ℕ → H}
    {ξ : ℕ → ι → ℝ} {ρ : ℕ → ℝ} {β : ℕ → ι → ℝ} {γ : ℕ → ℝ}
    {δ : ℕ → ι → ℝ} {ρLower ρUpper : ℕ → ℝ}
    (hν_mono : ∀ k < K, ν k ≤ ν (k + 1))
    (hkkt_all : ∀ k ≤ K, IsNuSVMKKT Φ x y (ν k) (w k) (ξ k) (ρ k) (α k) (β k) (γ k))
    (hδ_all : ∀ k < K, δ k ∈ nuSVMDeltaSet (α k) (ν (k + 1)))
    (hρ_all : ∀ k < K, ρLower (k + 1) ≤ ρ (k + 1) ∧ ρ (k + 1) ≤ ρUpper (k + 1)) :
    ∀ k < K,
      let c_k := srboCenter Φ x y (w k) (δ k)
      let r_k := srboRadiusSq c_k (w k)
      let D := srboScreenedSet Φ x y c_k r_k (ρLower (k + 1)) (ρUpper (k + 1))
      let αD := srboScreenedValues Φ x y c_k r_k (ρUpper (k + 1))
      (∀ i ∈ D, α (k + 1) i = αD i) ∧
        ∀ αSStar, IsSRBOReducedDualOpt Φ x y D αD (ν (k + 1)) αSStar →
          IsNuSVMDualOpt Φ x y (ν (k + 1)) (srboCombineAlpha D αD αSStar) := by
  intro k hk
  have hopt_k := (isNuSVMPrimalOpt_and_dualOpt_of_kkt (hkkt_all k (Nat.le_of_lt hk))).2
  have hopt_next := (isNuSVMPrimalOpt_and_dualOpt_of_kkt (hkkt_all (k + 1) hk)).2
  have hscreen :
      ∀ i ∈ srboScreenedSet Φ x y (srboCenter Φ x y (w k) (δ k))
        (srboRadiusSq (srboCenter Φ x y (w k) (δ k)) (w k)) (ρLower (k + 1)) (ρUpper (k + 1)),
        α (k + 1) i = srboScreenedValues Φ x y (srboCenter Φ x y (w k) (δ k))
          (srboRadiusSq (srboCenter Φ x y (w k) (δ k)) (w k)) (ρUpper (k + 1)) i :=
    fun i hi ↦ eq_srboScreenedValues_of_mem_srboScreenedSet (hν_mono k hk) hopt_k
      (hkkt_all k (Nat.le_of_lt hk)).stationarity_w (hkkt_all (k + 1) hk) (hδ_all k hk)
      (hρ_all k hk).1 (hρ_all k hk).2 hi
  exact ⟨hscreen, fun αSStar hred ↦
    isNuSVMDualOpt_srboCombineAlpha_of_reducedOpt hopt_next hscreen hred⟩

/-- Combine fixed feasible shift coordinates $\delta^{\bar{\mathcal{N}}}$ outside $\mathcal{N}$
with re-optimized coordinates $\delta^{\mathcal{N}}$ on $\mathcal{N}$ (Eq. `(27)`, line 486). -/
def srboCombineDelta [DecidableEq ι] (N : Finset ι) (δFixed : ι → ℝ)
    (δFree : {i : ι // i ∈ N} → ℝ) (i : ι) : ℝ :=
  if hi : i ∈ N then δFree ⟨i, hi⟩ else δFixed i

/-- Reduced shift feasibility $\bar{\Delta}_{k+1}$ for the bi-level partial-variable subproblem
`(27)`: keeping $\delta^{\bar{\mathcal{N}}}_k$ fixed outside $\mathcal{N}$ and optimizing
$\delta^{\mathcal{N}}_{k+1}$ over $\mathcal{N}$. -/
def IsSRBOReducedDeltaFeasible [DecidableEq ι]
    (N : Finset ι) (α_next δFixed : ι → ℝ) (ν_next : ℝ)
    (δFree : {i : ι // i ∈ N} → ℝ) : Prop :=
  ν_next - (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ N), (α_next i + δFixed i)) ≤
      ∑ s : {i : ι // i ∈ N}, (α_next s.1 + δFree s) ∧
    ∀ s : {i : ι // i ∈ N},
      0 ≤ α_next s.1 + δFree s ∧ α_next s.1 + δFree s ≤ 1 / (Fintype.card ι : ℝ)

/-- Feasibility preservation for the bi-level partial-variable subproblem `(27)`: if the
unchanged coordinates $\bar{\mathcal{N}}$ already satisfy the box constraints for $\alpha^{k+1}$,
then combining any $\delta'_{k+1} \in \bar{\Delta}_{k+1}$ on $\mathcal{N}$ with
$\delta^{\bar{\mathcal{N}}}_k$ yields a valid full shift
$\delta_{k+1} \in \Delta(\alpha^{k+1}, \nu_{k+2})$. -/
theorem srboCombineDelta_mem_nuSVMDeltaSet_of_reduced [DecidableEq ι]
    {N : Finset ι} {α_next δFixed : ι → ℝ} {ν_next : ℝ}
    (hFixed_box : ∀ i ∉ N, 0 ≤ α_next i + δFixed i ∧
      α_next i + δFixed i ≤ 1 / (Fintype.card ι : ℝ))
    {δFree : {i : ι // i ∈ N} → ℝ}
    (hFree : IsSRBOReducedDeltaFeasible N α_next δFixed ν_next δFree) :
    srboCombineDelta N δFixed δFree ∈ nuSVMDeltaSet α_next ν_next := by
  rw [mem_nuSVMDeltaSet_iff, isNuSVMDualFeasible_iff]
  have hsum_split :
      ∑ i : ι, (α_next i + srboCombineDelta N δFixed δFree i) =
        (∑ s : {i : ι // i ∈ N}, (α_next s.1 + δFree s)) +
          ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ N), (α_next i + δFixed i) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ N)
      (fun i ↦ α_next i + srboCombineDelta N δFixed δFree i)).symm
    have hN :
        ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ N),
            (α_next i + srboCombineDelta N δFixed δFree i) =
          ∑ s : {i : ι // i ∈ N}, (α_next s.1 + δFree s) := by
      have himg :
          (Finset.univ : Finset {i : ι // i ∈ N}).map ⟨Subtype.val, Subtype.val_injective⟩ =
            Finset.univ.filter (fun i ↦ i ∈ N) := by
        ext j; simp
      rw [← himg, Finset.sum_map]
      simp [srboCombineDelta]
    have hNbar :
        ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ N),
            (α_next i + srboCombineDelta N δFixed δFree i) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ N), (α_next i + δFixed i) := by
      refine Finset.sum_congr (by ext i; simp) fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp [srboCombineDelta, hi.2]
    rw [h1, hN]
    exact congrArg (_ + ·) hNbar
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply]
    linarith [hsum_split, hFree.1]
  · simp only [Pi.add_apply, srboCombineDelta]
    by_cases hi : i ∈ N
    · simp only [hi, ↓reduceDIte]
      exact hFree.2 ⟨i, hi⟩
    · simp only [hi, ↓reduceDIte]
      exact hFixed_box i hi

end SequentialAndBiLevel

end Papers.arxiv_2403_01769
