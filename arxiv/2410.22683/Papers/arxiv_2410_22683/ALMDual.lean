module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22683.QuadraticGrowth
public import Papers.arxiv_2410_22683.ProximalPoint
public import PaperLib.Optimization.Convex.FenchelRockafellar

/-!
# Augmented Lagrangian Methods for Dual Semidefinite Programs

This module formalizes Appendix E.3 (`appendix:ALMs-dual`, `main-SDP.tex:1521-1686`) of
Liao–Ding–Zheng (`arXiv:2410.22683v1`), establishing the proximal-point equivalence, asymptotic
convergence, and local linear convergence of the augmented Lagrangian method (ALM) applied to the
dual semidefinite program `(D)`:

1. **Dual ALM formulation (Erratum 5 repaired)**: `dualLagrangian` (`L_0(y, X) = ⟪-b, y⟫ -
   ⟪X, C - A*(y)⟫`), `dualALMNegDualObj` (`-g_0 + δ_{S^n_+}`), `dualAugLagrangian` (`L_r`),
   `dualAugDualFun` (`⨅ y, L_r(y, X)`), `dualALMNextDual` (`Π_{S^n_+}(X - r (C - A*(y)))`),
   `SatisfiesDualALMUpdates`, `SatisfiesDualALMStoppingA` (`A'_D`), and repaired
   `SatisfiesDualALMStoppingB` (`B'_D`, using `L_{r_k}(y_{k+1}, X_k)`).
2. **Moreau envelope, PPM–ALM bridge, and step bound**:
   `dualAugLagrangian_moreau_cone_identity`, `dualAugDualFun_eq_moreauEnvelope` (via
   `TauCeti.fenchelPrimalVal_eq_fenchelDualVal`), `dualALM_ppm_bridge`,
   `satisfiesPPMStoppingA_of_dualALM`, `satisfiesPPMStoppingB_of_dualALM`, and
   `dualALM_step_le_infDist`.
3. **Asymptotic and linear convergence (`prop:asymptotic-conic-alm-dual`, Theorem E.1
   `prop:KKT-residual-dual`, repaired (b))**: `dualALM_asymptotic_convergence` (convergence of
   `X_k` to `X_inf ∈ Ω_P`, dual feasibility/cost-gap convergence, and boundedness/cluster points of
   `{(y_k, Z_k)}` when `Ω_D` is nonempty and bounded) and `dualALM_linear_convergence` (uniform
   linear contraction of `dist(X_k, Ω_P)`, linear dual residual/cost-gap bounds via
   `primal_growth_and_errorBound_compact`, and repaired quadratic-error bound
   `dist((y_{k+1}, Z_{k+1}), Ω_D)^2 ≤ τ dist(X_k, Ω_P)` via
   `dual_growth_and_errorBound_compact`).
4. **Source discrepancy witnesses (Errata 5 & 6)**:
   `dualALM_printed_lagrangian_and_stopping_counterexample` refutes printed `L_0^print` and printed
   `(B'_D)` on a `Fin 1` SDP; `theorem4b_printed_dist_counterexample` refutes the printed swapped
   Theorem E.1(b) inequality `dist(y_{k+1}, Ω_P)^2 ≤ τ_k dist(X_k, Ω_D)`.

## Formalization Notes

1. **Erratum 5 (`appendix:ALMs-dual`)**: `main-SDP.tex` prints `L_0(y, X) = -⟪b, y⟫ + ⟪X, C -
   A*(y)⟫` (sign flip on the multiplier term, making `inf_y L_0(y, X) = -∞` at primal-feasible
   `X` when `b ≠ 0`) and prints `L_{r_k}(y_{k+1}, X_{k+1})` in `(B'_D)` instead of
   `L_{r_k}(y_{k+1}, X_k)`.
2. **Erratum 6 (`prop:KKT-residual-dual`(b))**: `main-SDP.tex` swaps `Ω_P` and `Ω_D` and omits
   the dual slack `Z_{k+1}` in `Dist^2(y_{k+1}, Ω_P) ≤ τ_k Dist(X_k, Ω_D)`; the repaired bound is
   `Dist^2((y_{k+1}, Z_{k+1}), Ω_D) ≤ τ Dist(X_k, Ω_P)`.
-/

@[expose] public section

namespace Papers.arxiv_2410_22683

open Filter Matrix Metric Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

/-! ### Private `EReal`, Convexity, and Cluster-Point Helpers -/

section Helpers

private lemma neg_iInf_ereal {ι : Sort*} (u : ι → EReal) : -(⨅ i, u i) = ⨆ i, (-u i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.neg_le_neg_iff.2 (iInf_le u i))
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact le_iInf fun i ↦ EReal.neg_le_neg_iff.1 (by rw [neg_neg]; exact le_iSup (fun j ↦ -u j) i)

private lemma eq_bot_of_forall_lt_coe {a : EReal} (h : ∀ M : ℝ, a < (M : EReal)) : a = ⊥ := by
  by_contra hne; rcases eq_or_ne a ⊤ with rfl | htop
  · exact absurd (h 0) (not_lt_of_ge le_top)
  · exact absurd (h a.toReal) (by rw [← EReal.coe_toReal htop hne]; exact lt_irrefl _)

private lemma eq_top_of_forall_coe_lt {a : EReal} (h : ∀ M : ℝ, (M : EReal) < a) : a = ⊤ := by
  by_contra hne; rcases eq_or_ne a ⊥ with rfl | hbot
  · exact absurd (h 0) (not_lt_of_ge bot_le)
  · exact absurd (h a.toReal) (by rw [← EReal.coe_toReal hne hbot]; exact lt_irrefl _)

private lemma convexOn_norm_sq_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : ProperCone ℝ E) : ConvexOn ℝ Set.univ (fun z : E ↦ ‖K.proj z‖ ^ 2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  set u := K.proj (a • z₁ + b • z₂)
  have hlin (z' : E) : 2 * inner ℝ u z' - ‖u‖ ^ 2 ≤ ‖K.proj z'‖ ^ 2 := by
    set p' := K.proj z'; set q' := K.polar.proj z'
    have hpol := ProperCone.mem_polar_iff.mp (K.polar.proj_mem z') u (K.proj_mem _)
    have hid : ‖p'‖ ^ 2 - (2 * inner ℝ u z' - ‖u‖ ^ 2) = ‖u - p'‖ ^ 2 - 2 * inner ℝ u q' := by
      conv_lhs => rw [← K.add_polar_proj_eq_self z']
      rw [inner_add_right, norm_sub_sq_real u p']; ring
    linarith only [hid, hpol, sq_nonneg ‖u - p'‖]
  have h_in : inner ℝ u (a • z₁ + b • z₂) = ‖u‖ ^ 2 := by
    conv_lhs => rw [← K.add_polar_proj_eq_self (a • z₁ + b • z₂)]
    rw [inner_add_right, K.inner_proj_polar_proj, add_zero, real_inner_self_eq_norm_sq]
  have hu_sq : ‖u‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖u‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  change ‖u‖ ^ 2 ≤ a * ‖K.proj z₁‖ ^ 2 + b * ‖K.proj z₂‖ ^ 2
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h_in
  nlinarith only [h_in, hu_sq, hlin z₁, hlin z₂, ha, hb]

private lemma convex_epigraph_dualAugLagrangian_aux {n : Type*} [Fintype n] {r : ℝ≥0}
    (hr : 0 < r) (X C : Matrix.SymmFrobenius n) :
    let ψ : Matrix.SymmFrobenius n → ℝ := fun W ↦
      (‖(ProperCone.psdCone n).proj (X - (r : ℝ) • (C - W))‖ ^ 2 - ‖X‖ ^ 2) / (2 * (r : ℝ))
    Convex ℝ {p : Matrix.SymmFrobenius n × ℝ | (ψ p.1 : EReal) ≤ p.2} := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  intro ψ p₁ hp₁ p₂ hp₂ a b₀ ha hb₀ hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have haff : X - (r : ℝ) • (C - (a • p₁.1 + b₀ • p₂.1)) =
      a • (X - (r : ℝ) • (C - p₁.1)) + b₀ • (X - (r : ℝ) • (C - p₂.1)) := by
    have hX : a • X + b₀ • X = X := by rw [← add_smul, hab, one_smul]
    have hC : a • C + b₀ • C = C := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [← hX, ← hC]
    simp only [smul_sub, smul_add, smul_comm (r : ℝ)]; abel
  have hconv := (convexOn_norm_sq_proj (ProperCone.psdCone n)).2
    (Set.mem_univ (X - (r : ℝ) • (C - p₁.1))) (Set.mem_univ (X - (r : ℝ) • (C - p₂.1))) ha hb₀ hab
  simp only [smul_eq_mul] at hconv; rw [← haff] at hconv
  have hX_split : ‖X‖ ^ 2 = a * ‖X‖ ^ 2 + b₀ * ‖X‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  have hψ_conv : ψ (a • p₁.1 + b₀ • p₂.1) ≤ a * ψ p₁.1 + b₀ * ψ p₂.1 := by
    simp only [ψ]; rw [div_le_iff₀ (by positivity)]
    have hcalc : (a * ((‖(ProperCone.psdCone n).proj (X - (r : ℝ) • (C - p₁.1))‖ ^ 2 -
            ‖X‖ ^ 2) / (2 * (r : ℝ))) +
          b₀ * ((‖(ProperCone.psdCone n).proj (X - (r : ℝ) • (C - p₂.1))‖ ^ 2 -
            ‖X‖ ^ 2) / (2 * (r : ℝ)))) * (2 * (r : ℝ)) =
        a * ‖(ProperCone.psdCone n).proj (X - (r : ℝ) • (C - p₁.1))‖ ^ 2 +
          b₀ * ‖(ProperCone.psdCone n).proj (X - (r : ℝ) • (C - p₂.1))‖ ^ 2 - ‖X‖ ^ 2 := by
      field_simp; linarith only [hX_split]
    linarith only [hconv, hcalc]
  nlinarith only [hp₁, hp₂, hψ_conv, ha, hb₀]

private lemma exists_forall_le_of_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ k : ℕ, u k ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  refine ⟨1 + ∑ j ∈ Finset.range N, |u j|, fun k ↦ ?_⟩
  by_cases hk : k < N
  · exact (le_abs_self _).trans <| (Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j))
      (Finset.mem_range.mpr hk)).trans (le_add_of_nonneg_left zero_le_one)
  · have hdist := hN k (not_lt.mp hk); rw [Real.dist_eq, sub_zero] at hdist
    have hnn : 0 ≤ ∑ j ∈ Finset.range N, |u j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith only [(abs_lt.mp hdist).2, hnn]

private lemma mapClusterPt_continuous_tendsto {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T2Space β] {x : α} {u : ℕ → α} (hx : MapClusterPt x atTop u)
    {g : α → β} (hg : Continuous g) {c : β} (hlim : Tendsto (fun k ↦ g (u k)) atTop (𝓝 c)) :
    g x = c :=
  tendsto_nhds_unique' (hx : (𝓝 x ⊓ Filter.map u atTop).NeBot)
    (hg.continuousAt.tendsto.mono_left inf_le_left)
    ((Filter.tendsto_map' (f := g) (g := u) hlim).mono_left inf_le_right)

private lemma mapClusterPt_continuous_le_zero {α : Type*} [TopologicalSpace α] {x : α} {u : ℕ → α}
    (hx : MapClusterPt x atTop u) {g : α → ℝ} (hg : Continuous g)
    (hlim : ∀ η > 0, ∀ᶠ k in atTop, g (u k) ≤ η) : g x ≤ 0 := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_; rw [zero_add]
  exact le_of_tendsto (hx := (hx : (𝓝 x ⊓ Filter.map u atTop).NeBot))
    (hg.continuousAt.tendsto.mono_left inf_le_left)
    (Filter.mem_inf_of_right (Filter.eventually_map.2 (hlim η hη)))

end Helpers

/-! ### Dual ALM Formulation (Erratum 5 Repaired) -/

section Definitions

section NegDualObj

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extended negative dual-of-dual objective `-g_0(X) + δ_{S^n_+}(X)` on `SymmFrobenius n`,
evaluating to `⟪C, X⟫` on primal-feasible `X ∈ S^n_+ ∩ {X | A X = b}` and `⊤` elsewhere. -/
noncomputable def dualALMNegDualObj (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C X : Matrix.SymmFrobenius n) : EReal :=
  @ite EReal (X ∈ ProperCone.psdCone n ∧ A X = b) (Classical.propDecidable _)
    (inner ℝ C X : EReal) ⊤

/-- Defining formula for `dualALMNegDualObj`. -/
theorem dualALMNegDualObj_def (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C X : Matrix.SymmFrobenius n) : dualALMNegDualObj A b C X =
      @ite EReal (X ∈ ProperCone.psdCone n ∧ A X = b) (Classical.propDecidable _)
        (inner ℝ C X : EReal) ⊤ := rfl

/-- On primal-feasible matrices `X ∈ S^n_+`, `A X = b`, `dualALMNegDualObj A b C X = ⟪C, X⟫`. -/
@[simp] theorem dualALMNegDualObj_of_mem {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X : Matrix.SymmFrobenius n} (hX : X ∈ ProperCone.psdCone n) (hAX : A X = b) :
    dualALMNegDualObj A b C X = (inner ℝ C X : EReal) :=
  by rw [dualALMNegDualObj_def, ite_eq_left ⟨hX, hAX⟩]

/-- Outside the primal feasible set, `dualALMNegDualObj A b C X = ⊤`. -/
theorem dualALMNegDualObj_of_notMem {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X : Matrix.SymmFrobenius n} (hnot : ¬ (X ∈ ProperCone.psdCone n ∧ A X = b)) :
    dualALMNegDualObj A b C X = ⊤ := by rw [dualALMNegDualObj_def, ite_eq_right hnot]

/-- Whenever `Ω_P` is nonempty, the global minimizer set of `dualALMNegDualObj A b C` equals
`primalSolSet A b C`. -/
theorem argmin_dualALMNegDualObj_eq_primalSolSet {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} (hne : (primalSolSet A b C).Nonempty) :
    {X : Matrix.SymmFrobenius n | IsMinOn (dualALMNegDualObj A b C) Set.univ X} =
      primalSolSet A b C := by
  obtain ⟨X₀, hX₀⟩ := hne; ext X
  simp only [Set.mem_ofPred_eq, isMinOn_univ_iff, mem_primalSolSet_iff,
    ProperCone.isPrimalOptimal_iff, ProperCone.mem_primalFeasible_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨⟨hXK, hAX⟩, hopt⟩ X' ↦ ?_⟩
  · have hle₀ := hmin X₀; rw [dualALMNegDualObj_of_mem hX₀.1.1 hX₀.1.2] at hle₀
    have hfeas : X ∈ ProperCone.psdCone n ∧ A X = b := by
      by_contra hnot
      rw [dualALMNegDualObj_of_notMem hnot, top_le_iff] at hle₀; exact EReal.coe_ne_top _ hle₀
    refine ⟨hfeas, fun X' hX' ↦ ?_⟩; have hle := hmin X'
    rwa [dualALMNegDualObj_of_mem hfeas.1 hfeas.2, dualALMNegDualObj_of_mem hX'.1 hX'.2,
      EReal.coe_le_coe_iff] at hle
  · rw [dualALMNegDualObj_of_mem hXK hAX]
    by_cases hfeas' : X' ∈ ProperCone.psdCone n ∧ A X' = b
    · rw [dualALMNegDualObj_of_mem hfeas'.1 hfeas'.2, EReal.coe_le_coe_iff]; exact hopt X' hfeas'
    · rw [dualALMNegDualObj_of_notMem hfeas']; exact le_top

/-- `dualALMNegDualObj A b C` is proper iff the primal feasible set is nonempty. -/
theorem isProper_dualALMNegDualObj_iff (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : TauCeti.IsProper (dualALMNegDualObj A b C) ↔
      ((ProperCone.psdCone n).primalFeasible A b).Nonempty := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun ⟨_, X₀, hX₀⟩ ↦ ?_, fun ⟨X₀, hX₀⟩ ↦ ⟨fun X ↦ ?_, X₀,
      by rw [dualALMNegDualObj_of_mem hX₀.1 hX₀.2]; exact EReal.coe_ne_top _⟩⟩
  · by_contra hnot; exact hX₀ (dualALMNegDualObj_of_notMem fun h ↦ hnot ⟨X₀, h⟩)
  · by_cases h : X ∈ ProperCone.psdCone n ∧ A X = b
    · rw [dualALMNegDualObj_of_mem h.1 h.2]; exact EReal.coe_ne_bot _
    · rw [dualALMNegDualObj_of_notMem h]; exact (by simp : (⊤ : EReal) ≠ ⊥)

/-- Properness of `dualALMNegDualObj A b C` under primal feasibility. -/
theorem isProper_dualALMNegDualObj (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (hP : ((ProperCone.psdCone n).primalFeasible A b).Nonempty) :
    TauCeti.IsProper (dualALMNegDualObj A b C) := (isProper_dualALMNegDualObj_iff A b C).2 hP

/-- `dualALMNegDualObj A b C` has a convex real epigraph. -/
theorem convex_epigraph_dualALMNegDualObj (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) :
    Convex ℝ {p : Matrix.SymmFrobenius n × ℝ | dualALMNegDualObj A b C p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b₀ ha hb₀ hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have ext_pt {p : Matrix.SymmFrobenius n × ℝ} (hp : dualALMNegDualObj A b C p.1 ≤ p.2) :
      (p.1 ∈ ProperCone.psdCone n ∧ A p.1 = b) ∧ inner ℝ C p.1 ≤ p.2 := by
    by_cases h : p.1 ∈ ProperCone.psdCone n ∧ A p.1 = b
    · rw [dualALMNegDualObj_of_mem h.1 h.2, EReal.coe_le_coe_iff] at hp; exact ⟨h, hp⟩
    · rw [dualALMNegDualObj_of_notMem h, top_le_iff] at hp; exact absurd hp (EReal.coe_ne_top _)
  obtain ⟨⟨hp₁K, hp₁A⟩, hp₁c⟩ := ext_pt hp₁; obtain ⟨⟨hp₂K, hp₂A⟩, hp₂c⟩ := ext_pt hp₂
  have hA : A (a • p₁.1 + b₀ • p₂.1) = b := by
    rw [map_add, map_smul, map_smul, hp₁A, hp₂A, ← add_smul, hab, one_smul]
  rw [dualALMNegDualObj_of_mem ((ProperCone.psdCone n).convex hp₁K hp₂K ha hb₀ hab) hA,
    EReal.coe_le_coe_iff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith only [hp₁c, hp₂c, ha, hb₀]

/-- `dualALMNegDualObj A b C` is lower semicontinuous. -/
theorem lowerSemicontinuous_dualALMNegDualObj (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : LowerSemicontinuous (dualALMNegDualObj A b C) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
  rcases eq_top_or_lt_top a with rfl | ha_top; · simp [isClosed_univ]
  rcases eq_bot_or_bot_lt a with rfl | ha_bot
  · have hemp : dualALMNegDualObj A b C ⁻¹' Set.Iic ⊥ = ∅ := by
      ext X; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      by_cases h : X ∈ ProperCone.psdCone n ∧ A X = b
      · rw [dualALMNegDualObj_of_mem h.1 h.2]; exact not_le_of_gt (EReal.bot_lt_coe _)
      · rw [dualALMNegDualObj_of_notMem h]; simp
    exact hemp ▸ isClosed_empty
  · lift a to ℝ using ⟨ha_top.ne, ha_bot.ne'⟩
    have hpre : dualALMNegDualObj A b C ⁻¹' Set.Iic (a : EReal) =
        (ProperCone.psdCone n).primalFeasible A b ∩
          {X : Matrix.SymmFrobenius n | inner ℝ C X ≤ a} := by
      ext X; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff,
        ProperCone.mem_primalFeasible_iff, Set.mem_ofPred_eq]
      by_cases h : X ∈ ProperCone.psdCone n ∧ A X = b
      · rw [dualALMNegDualObj_of_mem h.1 h.2, EReal.coe_le_coe_iff]
        exact ⟨fun hle ↦ ⟨h, hle⟩, fun hle ↦ hle.2⟩
      · rw [dualALMNegDualObj_of_notMem h]
        exact ⟨fun ht ↦ absurd (top_le_iff.1 ht) (EReal.coe_ne_top a), fun hle ↦ absurd hle.1 h⟩
    exact hpre ▸ ((ProperCone.psdCone n).isClosed_primalFeasible A b).inter
      (isClosed_Iic.preimage (innerSL ℝ C).continuous)

end NegDualObj

section AugLagrangian

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Ordinary Lagrangian `L_0(y, X) = ⟪-b, y⟫ - ⟪X, C - A*(y)⟫` (Erratum 5 repaired sign). -/
noncomputable def dualLagrangian (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (y : F) (X : Matrix.SymmFrobenius n) : ℝ :=
  inner ℝ (-b) y - inner ℝ X (C - A.adjoint y)

/-- Defining formula for `dualLagrangian`. -/
theorem dualLagrangian_def (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (y : F) (X : Matrix.SymmFrobenius n) :
    dualLagrangian A b C y X = inner ℝ (-b) y - inner ℝ X (C - A.adjoint y) := rfl

/-- Primal-residual expansion `L_0(y, X) = -⟪C, X⟫ + ⟪A X - b, y⟫`. -/
theorem dualLagrangian_eq_neg_inner_add (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (y : F) (X : Matrix.SymmFrobenius n) :
    dualLagrangian A b C y X = -inner ℝ C X + inner ℝ (A X - b) y := by
  rw [dualLagrangian_def, inner_sub_right, A.adjoint_inner_right, inner_neg_left, inner_sub_left,
    real_inner_comm X C]; ring

/-- For `X ∈ S^n_+`, negating `g_0(X) = ⨅ y, L_0(y, X)` recovers `dualALMNegDualObj`. -/
theorem neg_iInf_dualLagrangian_eq {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X : Matrix.SymmFrobenius n} (hX : X ∈ ProperCone.psdCone n) :
    -(⨅ y : F, (dualLagrangian A b C y X : EReal)) = dualALMNegDualObj A b C X := by
  by_cases hAX : A X = b
  · rw [dualALMNegDualObj_of_mem hX hAX]
    have hconst : (fun y : F ↦ (dualLagrangian A b C y X : EReal)) =
        fun _ ↦ ((-inner ℝ C X : ℝ) : EReal) :=
      funext fun y ↦ by
        rw [dualLagrangian_eq_neg_inner_add, hAX, sub_self, inner_zero_left, add_zero]
    rw [hconst, iInf_const, ← EReal.coe_neg, neg_neg]
  · rw [dualALMNegDualObj_of_notMem (fun h ↦ hAX h.2)]
    have hbot : (⨅ y : F, (dualLagrangian A b C y X : EReal)) = ⊥ := by
      refine eq_bot_of_forall_lt_coe fun M ↦ ?_
      have hne : ‖A X - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.2 hAX)
      let t : ℝ := (M - 1 + inner ℝ C X) / ‖A X - b‖ ^ 2
      have hval : dualLagrangian A b C (t • (A X - b)) X = M - 1 := by
        rw [dualLagrangian_eq_neg_inner_add, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hmul : t * ‖A X - b‖ ^ 2 = M - 1 + inner ℝ C X := by dsimp only [t]; field_simp [hne]
        linarith only [hmul]
      exact (hval ▸ iInf_le (fun y : F ↦ (dualLagrangian A b C y X : EReal))
        (t • (A X - b))).trans_lt (EReal.coe_lt_coe_iff.2 (sub_one_lt M))
    rw [hbot, EReal.neg_bot]

/-- Augmented Lagrangian `L_r(y, X)` for the dual SDP (`main-SDP.tex:1540`):
`⟪-b, y⟫ + (1 / (2 * r)) * (‖Π_{S^n_+}(X - r • (C - A*(y)))‖ ^ 2 - ‖X‖ ^ 2)`. -/
noncomputable def dualAugLagrangian (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ≥0) (y : F) (X : Matrix.SymmFrobenius n) : ℝ :=
  inner ℝ (-b) y + (1 / (2 * (r : ℝ))) *
    (‖(ProperCone.psdCone n).proj (X - (r : ℝ) • (C - A.adjoint y))‖ ^ 2 - ‖X‖ ^ 2)

/-- Defining formula for `dualAugLagrangian`. -/
theorem dualAugLagrangian_def (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ≥0) (y : F) (X : Matrix.SymmFrobenius n) :
    dualAugLagrangian A b C r y X = inner ℝ (-b) y + (1 / (2 * (r : ℝ))) *
      (‖(ProperCone.psdCone n).proj (X - (r : ℝ) • (C - A.adjoint y))‖ ^ 2 - ‖X‖ ^ 2) := rfl

/-- Augmented dual function `⨅ y, L_r(y, X)` in `EReal`. -/
noncomputable def dualAugDualFun (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ≥0) (X : Matrix.SymmFrobenius n) : EReal :=
  ⨅ y : F, (dualAugLagrangian A b C r y X : EReal)

/-- Defining formula for `dualAugDualFun`. -/
theorem dualAugDualFun_def (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ≥0) (X : Matrix.SymmFrobenius n) :
    dualAugDualFun A b C r X = ⨅ y : F, (dualAugLagrangian A b C r y X : EReal) := rfl

/-- Every `y : F` bounds `dualAugDualFun` from above. -/
theorem dualAugDualFun_le (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ≥0) (y : F) (X : Matrix.SymmFrobenius n) :
    dualAugDualFun A b C r X ≤ (dualAugLagrangian A b C r y X : EReal) :=
  iInf_le (fun y' : F ↦ (dualAugLagrangian A b C r y' X : EReal)) y

/-- Lower-bound characterization of `dualAugDualFun`. -/
theorem le_dualAugDualFun_iff {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X : Matrix.SymmFrobenius n} {r : ℝ≥0} {c : EReal} :
    c ≤ dualAugDualFun A b C r X ↔ ∀ y : F, c ≤ (dualAugLagrangian A b C r y X : EReal) :=
  le_iInf_iff

/-- Next dual multiplier `Π_{S^n_+}(X - r • (C - A*(y)))` (`eq:alm-dual-update-conic-b`). -/
noncomputable def dualALMNextDual (A : Matrix.SymmFrobenius n →L[ℝ] F) (C : Matrix.SymmFrobenius n)
    (r : ℝ≥0) (y : F) (X : Matrix.SymmFrobenius n) : Matrix.SymmFrobenius n :=
  (ProperCone.psdCone n).proj (X - (r : ℝ) • (C - A.adjoint y))

/-- Defining formula for `dualALMNextDual`. -/
theorem dualALMNextDual_def (A : Matrix.SymmFrobenius n →L[ℝ] F) (C : Matrix.SymmFrobenius n)
    (r : ℝ≥0) (y : F) (X : Matrix.SymmFrobenius n) : dualALMNextDual A C r y X =
      (ProperCone.psdCone n).proj (X - (r : ℝ) • (C - A.adjoint y)) := rfl

/-- `dualALMNextDual` always lies in `ProperCone.psdCone n`. -/
theorem dualALMNextDual_mem_psdCone (A : Matrix.SymmFrobenius n →L[ℝ] F)
    (C : Matrix.SymmFrobenius n) (r : ℝ≥0) (y : F) (X : Matrix.SymmFrobenius n) :
    dualALMNextDual A C r y X ∈ ProperCone.psdCone n := (ProperCone.psdCone n).proj_mem _

/-- Dual-multiplier update `X (k + 1) = Π_{S^n_+}(X k - r k • (C - A*(y (k + 1))))`. -/
def SatisfiesDualALMUpdates (A : Matrix.SymmFrobenius n →L[ℝ] F) (C : Matrix.SymmFrobenius n)
    (r : ℕ → ℝ≥0) (y : ℕ → F) (X : ℕ → Matrix.SymmFrobenius n) : Prop :=
  ∀ k, X (k + 1) = dualALMNextDual A C (r k) (y (k + 1)) (X k)

/-- Unfolding equivalence for `SatisfiesDualALMUpdates`. -/
@[simp] theorem satisfiesDualALMUpdates_iff {A : Matrix.SymmFrobenius n →L[ℝ] F}
    {C : Matrix.SymmFrobenius n} {r : ℕ → ℝ≥0} {y : ℕ → F} {X : ℕ → Matrix.SymmFrobenius n} :
    SatisfiesDualALMUpdates A C r y X ↔
      ∀ k, X (k + 1) = dualALMNextDual A C (r k) (y (k + 1)) (X k) := Iff.rfl

/-- Absolute subproblem stopping criterion (`A'_D`, `eq:stopping-alm-dual-conic-1`). -/
def SatisfiesDualALMStoppingA (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℕ → ℝ≥0) (y : ℕ → F) (X : ℕ → Matrix.SymmFrobenius n)
    (ε : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ ε k) ∧ Summable ε ∧ ∀ k, (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) : EReal) ≤
    dualAugDualFun A b C (r k) (X k) + ((ε k ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)

/-- Unfolding equivalence for `SatisfiesDualALMStoppingA`. -/
@[simp] theorem satisfiesDualALMStoppingA_iff {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {r : ℕ → ℝ≥0} {y : ℕ → F} {X : ℕ → Matrix.SymmFrobenius n}
    {ε : ℕ → ℝ} : SatisfiesDualALMStoppingA A b C r y X ε ↔ (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
      ∀ k, (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) : EReal) ≤
        dualAugDualFun A b C (r k) (X k) + ((ε k ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal) := Iff.rfl

/-- Relative stopping criterion (`B'_D`, repaired from `eq:stopping-alm-dual-conic-2`). -/
def SatisfiesDualALMStoppingB (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℕ → ℝ≥0) (y : ℕ → F) (X : ℕ → Matrix.SymmFrobenius n)
    (δ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ δ k) ∧ Summable δ ∧ ∀ k, (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) : EReal) ≤
    dualAugDualFun A b C (r k) (X k) +
      ((δ k ^ 2 * ‖X (k + 1) - X k‖ ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)

/-- Unfolding equivalence for `SatisfiesDualALMStoppingB`. -/
@[simp] theorem satisfiesDualALMStoppingB_iff {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {r : ℕ → ℝ≥0} {y : ℕ → F} {X : ℕ → Matrix.SymmFrobenius n}
    {δ : ℕ → ℝ} : SatisfiesDualALMStoppingB A b C r y X δ ↔ (∀ k, 0 ≤ δ k) ∧ Summable δ ∧
      ∀ k, (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) : EReal) ≤
        dualAugDualFun A b C (r k) (X k) +
          ((δ k ^ 2 * ‖X (k + 1) - X k‖ ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal) := Iff.rfl

end AugLagrangian

end Definitions

/-! ### Moreau Envelope, PPM–ALM Bridge, and Step Bound -/

section MoreauEnvelopeAndPPMBridge

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Exact Moreau-cone-decomposition identity for `dualAugLagrangian`: for `r > 0` and any
primal-feasible `U ∈ S^n_+` (`A U = b`),
`L_r(y, X) + ‖U - X‖^2 / (2r) - (-⟪C, U⟫) = ‖U - X^+‖^2 / (2r) - r⁻¹ ⟪U, Π_{(S^n_+)°}(W)⟫ ≥
‖U - X^+‖^2 / (2r)` where `W = X - r (C - A*(y))` and `X^+ = dualALMNextDual A C r y X`. -/
theorem dualAugLagrangian_moreau_cone_identity (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) {r : ℝ≥0} (hr : 0 < r) (y : F) (X : Matrix.SymmFrobenius n)
    {U : Matrix.SymmFrobenius n} (hUK : U ∈ ProperCone.psdCone n) (hAU : A U = b) :
    dualAugLagrangian A b C r y X + ‖U - X‖ ^ 2 / (2 * (r : ℝ)) - (-inner ℝ C U) =
        ‖U - dualALMNextDual A C r y X‖ ^ 2 / (2 * (r : ℝ)) -
          (1 / (r : ℝ)) *
            inner ℝ U ((ProperCone.psdCone n).polar.proj (X - (r : ℝ) • (C - A.adjoint y))) ∧
      ‖U - dualALMNextDual A C r y X‖ ^ 2 / (2 * (r : ℝ)) ≤
        dualAugLagrangian A b C r y X + ‖U - X‖ ^ 2 / (2 * (r : ℝ)) - (-inner ℝ C U) := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  let K := ProperCone.psdCone n
  set W := X - (r : ℝ) • (C - A.adjoint y); set XPlus := dualALMNextDual A C r y X
  set WPol := K.polar.proj W
  have hslack_eq : (r : ℝ) • (C - A.adjoint y) = X - XPlus - WPol := by
    have hW_decomp : XPlus + WPol = W := K.add_polar_proj_eq_self W
    calc (r : ℝ) • (C - A.adjoint y) = X - W := by dsimp only [W]; abel
      _ = X - (XPlus + WPol) := by rw [hW_decomp]
      _ = X - XPlus - WPol := by abel
  have hscaled : (r : ℝ) * (inner ℝ (-b) y + inner ℝ C U) =
      inner ℝ U X - inner ℝ U XPlus - inner ℝ U WPol := by
    have hpair : inner ℝ (-b) y + inner ℝ C U = inner ℝ U (C - A.adjoint y) := by
      rw [← hAU, inner_neg_left, ← A.adjoint_inner_right, inner_sub_right, real_inner_comm C U]
      ring
    rw [hpair, ← real_inner_smul_right, hslack_eq, inner_sub_right, inner_sub_right]
  have hid : dualAugLagrangian A b C r y X + ‖U - X‖ ^ 2 / (2 * (r : ℝ)) - (-inner ℝ C U) =
      ‖U - XPlus‖ ^ 2 / (2 * (r : ℝ)) - (1 / (r : ℝ)) * inner ℝ U WPol := by
    rw [dualAugLagrangian_def, ← dualALMNextDual_def, sub_neg_eq_add, norm_sub_sq_real U X,
      norm_sub_sq_real U XPlus]
    refine mul_left_cancel₀ (by positivity : (2 : ℝ) * (r : ℝ) ≠ 0) ?_
    have hL : 2 * (r : ℝ) * (inner ℝ (-b) y + (1 / (2 * (r : ℝ))) * (‖XPlus‖ ^ 2 - ‖X‖ ^ 2) +
          (‖U‖ ^ 2 - 2 * inner ℝ U X + ‖X‖ ^ 2) / (2 * (r : ℝ)) + inner ℝ C U) =
        2 * ((r : ℝ) * (inner ℝ (-b) y + inner ℝ C U)) + (‖XPlus‖ ^ 2 - ‖X‖ ^ 2) +
          (‖U‖ ^ 2 - 2 * inner ℝ U X + ‖X‖ ^ 2) := by field_simp; ring
    have hR : 2 * (r : ℝ) * ((‖U‖ ^ 2 - 2 * inner ℝ U XPlus + ‖XPlus‖ ^ 2) /
          (2 * (r : ℝ)) - (1 / (r : ℝ)) * inner ℝ U WPol) =
        (‖U‖ ^ 2 - 2 * inner ℝ U XPlus + ‖XPlus‖ ^ 2) - 2 * inner ℝ U WPol := by field_simp
    rw [hL, hR, hscaled]; ring
  have hpol_nonpos : inner ℝ U WPol ≤ 0 := ProperCone.mem_polar_iff.mp (K.polar.proj_mem W) U hUK
  have hnn : 0 ≤ -(1 / (r : ℝ) * inner ℝ U WPol) :=
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hpol_nonpos)
  exact ⟨hid, by linarith only [hid, hnn]⟩

/-- **Moreau-envelope representation of the augmented dual (`main-SDP.tex:1606`, Rockafellar
Thm 3.2)**: when the primal feasible set is nonempty and `r > 0`,
`⨅ y, L_r(y, X) = -moreauEnvelope (dualALMNegDualObj A b C) r X`. -/
theorem dualAugDualFun_eq_moreauEnvelope (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (hP : ((ProperCone.psdCone n).primalFeasible A b).Nonempty)
    {r : ℝ≥0} (hr : 0 < r) (X : Matrix.SymmFrobenius n) : dualAugDualFun A b C r X =
      -((TauCeti.moreauEnvelope (dualALMNegDualObj A b C) r X : ℝ) : EReal) := by
  classical
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  let f : F → EReal := fun y ↦ (inner ℝ (-b) y : EReal)
  let ψ : Matrix.SymmFrobenius n → ℝ := fun W ↦
    (‖(ProperCone.psdCone n).proj (X - (r : ℝ) • (C - W))‖ ^ 2 - ‖X‖ ^ 2) / (2 * (r : ℝ))
  let g : Matrix.SymmFrobenius n → EReal := fun W ↦ (ψ W : EReal)
  let L : F →L[ℝ] Matrix.SymmFrobenius n := A.adjoint
  have hf_conv : Convex ℝ {p : F × ℝ | f p.1 ≤ p.2} := fun p₁ hp₁ p₂ hp₂ a b₀ _ _ _ ↦ by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff, f] at hp₁ hp₂ ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; nlinarith
  have hψ_cont : Continuous ψ := ((((ProperCone.continuous_proj _).comp (continuous_const.sub
    ((continuous_const.sub continuous_id).const_smul (r : ℝ)))).norm.pow 2).sub
    continuous_const).div_const _
  have hq : TauCeti.HasFenchelQualification f g L := by
    rw [TauCeti.hasFenchelQualification_iff]
    exact ⟨fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ EReal.coe_ne_bot _, 0,
      ψ ⁻¹' Set.Iio (ψ (L 0) + 1), ψ (L 0) + 1,
      hψ_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _)),
      EReal.coe_ne_top _, fun _ hw ↦ EReal.coe_le_coe_iff.2 (le_of_lt hw)⟩
  have hstrong := TauCeti.fenchelPrimalVal_eq_fenchelDualVal hf_conv
    (convex_epigraph_dualAugLagrangian_aux hr X C) hq
  have hprimal : TauCeti.fenchelPrimalVal f g L = dualAugDualFun A b C r X := by
    rw [TauCeti.fenchelPrimalVal_def, dualAugDualFun_def]; exact iInf_congr fun y ↦ by
      simp only [f, g, ψ, L, dualAugLagrangian_def, ← EReal.coe_add, one_div_mul_eq_div]
  have hdual : TauCeti.fenchelDualVal f g L =
      -((TauCeti.moreauEnvelope (dualALMNegDualObj A b C) r X : ℝ) : EReal) := by
    rw [TauCeti.fenchelDualVal_def]
    have hf_conj (yStar : StrongDual ℝ (Matrix.SymmFrobenius n)) :
        let U := (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius n)).symm yStar;
        TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp L) =
          if A U = b then (0 : EReal) else ⊤ := by
      intro U; have hy (W : Matrix.SymmFrobenius n) : yStar W = inner ℝ U W :=
        (InnerProductSpace.toDual_symm_apply).symm
      by_cases hAU : A U = b
      · rw [ite_eq_left hAU]; refine le_antisymm (TauCeti.fenchelConjugate_le _ fun y ↦ ?_)
          ((TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f 0 _).trans_eq'
            (by simp [f]))
        simp only [TauCeti.strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply, L,
          hy, f, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        rw [A.adjoint_inner_right, hAU, inner_neg_left]; linarith only []
      · rw [ite_eq_right hAU]; refine eq_top_of_forall_coe_lt fun M ↦ ?_
        have hne : ‖b - A U‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.2 (.symm hAU))
        let y₀ : F := ((M + 1) / ‖b - A U‖ ^ 2) • (b - A U)
        have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f y₀ (-yStar.comp L)
        simp only [TauCeti.strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply, L,
          hy, f, ← EReal.coe_sub] at hsub
        have hval : -inner ℝ U (A.adjoint y₀) - inner ℝ (-b) y₀ = M + 1 := by
          rw [A.adjoint_inner_right, inner_neg_left, show -inner ℝ (A U) y₀ - -inner ℝ b y₀ =
            inner ℝ (b - A U) y₀ by rw [inner_sub_left]; ring]
          dsimp only [y₀]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hne]
        exact (EReal.coe_lt_coe_iff.2 (lt_add_one M)).trans_le (hval ▸ hsub)
    have hg_conj (yStar : StrongDual ℝ (Matrix.SymmFrobenius n)) :
        let U := (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius n)).symm yStar;
        TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar =
          if U ∈ ProperCone.psdCone n then
            ((inner ℝ C U + ‖U - X‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal) else ⊤ := by
      intro U; have hy (W : Matrix.SymmFrobenius n) : yStar W = inner ℝ U W :=
        (InnerProductSpace.toDual_symm_apply).symm
      by_cases hUK : U ∈ ProperCone.psdCone n
      · rw [ite_eq_left hUK]; refine le_antisymm (TauCeti.fenchelConjugate_le _ fun W ↦ ?_) ?_
        · simp only [TauCeti.strongDualPairing_apply, hy, g, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          set P := (ProperCone.psdCone n).proj (X - (r : ℝ) • (C - W))
          set Q := (ProperCone.psdCone n).polar.proj (X - (r : ℝ) • (C - W))
          have hrW : (r : ℝ) • W = P + Q - X + (r : ℝ) • C := by
            have hPQ := (ProperCone.psdCone n).add_polar_proj_eq_self (X - (r : ℝ) • (C - W))
            change P + Q = X - (r : ℝ) • (C - W) at hPQ
            calc (r : ℝ) • W = (X - (r : ℝ) • (C - W)) - X + (r : ℝ) • C := by
                  rw [smul_sub]; abel
              _ = P + Q - X + (r : ℝ) • C := by rw [← hPQ]
          have hpol : inner ℝ U Q ≤ 0 :=
            ProperCone.mem_polar_iff.mp ((ProperCone.psdCone n).polar.proj_mem _) U hUK
          have hmul_id : 2 * (r : ℝ) * (inner ℝ U W - ψ W) =
              2 * (r : ℝ) * inner ℝ C U + ‖U - X‖ ^ 2 - ‖U - P‖ ^ 2 + 2 * inner ℝ U Q := by
            have hrUW : (r : ℝ) * inner ℝ U W =
                inner ℝ U P + inner ℝ U Q - inner ℝ U X + (r : ℝ) * inner ℝ C U := by
              rw [← real_inner_smul_right, hrW, inner_add_right, inner_sub_right, inner_add_right,
                real_inner_smul_right, real_inner_comm U C]
            have hψ_mul : 2 * (r : ℝ) * ψ W = ‖P‖ ^ 2 - ‖X‖ ^ 2 := by dsimp only [ψ, P]; field_simp
            rw [mul_sub, show 2 * (r : ℝ) * inner ℝ U W = 2 * ((r : ℝ) * inner ℝ U W) by ring,
              hrUW, hψ_mul, norm_sub_sq_real U X, norm_sub_sq_real U P]; ring
          refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * (r : ℝ))
          rw [hmul_id, show 2 * (r : ℝ) * (inner ℝ C U + ‖U - X‖ ^ 2 / (2 * (r : ℝ))) =
            2 * (r : ℝ) * inner ℝ C U + ‖U - X‖ ^ 2 by field_simp]
          linarith only [hpol, sq_nonneg ‖U - P‖]
        · refine (TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g
            (C + (r : ℝ)⁻¹ • (U - X)) yStar).trans_eq' ?_
          simp only [TauCeti.strongDualPairing_apply, hy, g, ψ, ← EReal.coe_sub,
            EReal.coe_eq_coe_iff]
          have harg : X - (r : ℝ) • (C - (C + (r : ℝ)⁻¹ • (U - X))) = U := by
            rw [sub_add_cancel_left, smul_neg, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul,
              sub_neg_eq_add, add_sub_cancel]
          rw [harg, ProperCone.proj_of_mem hUK, inner_add_right, real_inner_smul_right,
            inner_sub_right, real_inner_comm U C, real_inner_self_eq_norm_sq,
            norm_sub_sq_real U X]; field_simp; ring
      · rw [ite_eq_right hUK]; refine eq_top_of_forall_coe_lt fun M ↦ ?_
        let D := (ProperCone.psdCone n).polar.proj U
        have hD_pol := (ProperCone.psdCone n).polar.proj_mem U
        have hsum := (ProperCone.psdCone n).add_polar_proj_eq_self U
        change (ProperCone.psdCone n).proj U + D = U at hsum
        have hD_ne : D ≠ 0 := fun hD0 ↦ hUK <| by
          rw [hD0, add_zero] at hsum; exact hsum ▸ (ProperCone.psdCone n).proj_mem U
        have hD_sq : 0 < ‖D‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hD_ne)
        have hUD : inner ℝ U D = ‖D‖ ^ 2 := by
          conv_lhs => rw [← hsum]
          rw [inner_add_left, (ProperCone.psdCone n).inner_proj_polar_proj U, zero_add,
            real_inner_self_eq_norm_sq]
        let c₀ := inner ℝ U (C - (r : ℝ)⁻¹ • X) + ‖X‖ ^ 2 / (2 * (r : ℝ))
        let t := max 0 ((M + 1 - c₀) * (r : ℝ) / ‖D‖ ^ 2)
        let W := C + (r : ℝ)⁻¹ • (t • D - X)
        have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g W yStar
        simp only [TauCeti.strongDualPairing_apply, hy, g, ψ, ← EReal.coe_sub] at hsub
        have harg : X - (r : ℝ) • (C - W) = t • D := by
          dsimp only [W]; rw [sub_add_cancel_left, smul_neg, smul_smul,
            mul_inv_cancel₀ hr_pos.ne', one_smul, sub_neg_eq_add, add_sub_cancel]
        have hproj0 : (ProperCone.psdCone n).proj (X - (r : ℝ) • (C - W)) = 0 :=
          (ProperCone.psdCone n).proj_eq_zero_iff.2 <|
            harg ▸ (ProperCone.psdCone n).polar.smul_mem hD_pol (le_max_left _ _)
        have hψW : ψ W = -(‖X‖ ^ 2 / (2 * (r : ℝ))) := by
          dsimp only [ψ]; rw [hproj0, norm_zero, zero_pow two_ne_zero, zero_sub]; ring
        have hval : inner ℝ U W - ψ W = c₀ + t * ((r : ℝ)⁻¹ * ‖D‖ ^ 2) := by
          have hW_eq : W = (C - (r : ℝ)⁻¹ • X) + (t * (r : ℝ)⁻¹) • D := by
            dsimp only [W]; rw [smul_sub, smul_smul, mul_comm (r : ℝ)⁻¹ t]; abel
          rw [hψW, hW_eq, inner_add_right, real_inner_smul_right, hUD]; dsimp only [c₀]; ring
        have hstep : M + 1 - c₀ ≤ t * ((r : ℝ)⁻¹ * ‖D‖ ^ 2) := by
          have hm := mul_le_mul_of_nonneg_right (le_max_right 0 ((M + 1 - c₀) * (r : ℝ) / ‖D‖ ^ 2))
            (by positivity : 0 ≤ (r : ℝ)⁻¹ * ‖D‖ ^ 2)
          rwa [show ((M + 1 - c₀) * (r : ℝ) / ‖D‖ ^ 2) * ((r : ℝ)⁻¹ * ‖D‖ ^ 2) = M + 1 - c₀ by
            field_simp] at hm
        rw [hval] at hsub; exact (EReal.coe_lt_coe_iff.2 (by linarith only [hstep])).trans_le hsub
    have hsup_eq : (⨆ yStar : StrongDual ℝ (Matrix.SymmFrobenius n),
        -(TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp L) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar)) =
        ⨆ U : Matrix.SymmFrobenius n,
          -(dualALMNegDualObj A b C U + ((dist X U ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal)) := by
      refine le_antisymm (iSup_le fun yStar ↦ ?_) (iSup_le fun U ↦ ?_)
      · set U := (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius n)).symm yStar
        by_cases hUK : U ∈ ProperCone.psdCone n
        · by_cases hAU : A U = b
          · rw [hf_conj yStar, hg_conj yStar, ite_eq_left hAU, ite_eq_left hUK, zero_add]
            refine (le_iSup (fun V : Matrix.SymmFrobenius n ↦ -(dualALMNegDualObj A b C V +
              ((dist X V ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal))) U).trans_eq' ?_
            rw [dualALMNegDualObj_of_mem hUK hAU, dist_eq_norm, norm_sub_rev X U, EReal.coe_add]
          · rw [hf_conj yStar, ite_eq_right hAU, EReal.top_add_of_ne_bot
              (TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (f := g) (x := 0)
                (EReal.coe_ne_top _) _), EReal.neg_top]; exact bot_le
        · rw [hg_conj yStar, ite_eq_right hUK, EReal.add_top_of_ne_bot
            (TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (f := f) (x := 0)
              (EReal.coe_ne_top _) _), EReal.neg_top]; exact bot_le
      · by_cases hU : U ∈ ProperCone.psdCone n ∧ A U = b
        · let yStar := InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius n) U
          refine (le_iSup (fun zStar : StrongDual ℝ (Matrix.SymmFrobenius n) ↦
            -(TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-zStar.comp L) +
              TauCeti.fenchelConjugate TauCeti.strongDualPairing g zStar)) yStar).trans_eq' ?_
          rw [hf_conj yStar, hg_conj yStar, (InnerProductSpace.toDual ℝ _).symm_apply_apply U,
            ite_eq_left hU.2, ite_eq_left hU.1, zero_add, dualALMNegDualObj_of_mem hU.1 hU.2,
            dist_eq_norm, norm_sub_rev X U, EReal.coe_add]
        · rw [dualALMNegDualObj_of_notMem hU, EReal.top_add_coe, EReal.neg_top]; exact bot_le
    rw [hsup_eq, ← neg_iInf_ereal, TauCeti.coe_moreauEnvelope_eq_moreauYosida
        (isProper_dualALMNegDualObj A b C hP) (convex_epigraph_dualALMNegDualObj A b C)
        (lowerSemicontinuous_dualALMNegDualObj A b C) hr X, TauCeti.moreauYosida_eq_iInf]
    simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hr]
  rw [← hprimal, ← hdual, hstrong]

/-- **PPM–ALM bridge (`prop:PPM-ALM`, Rockafellar Prop 6)**: for `r > 0` and nonempty primal
feasible set,
`‖dualALMNextDual A C r y X - prox_{r, φ}(X)‖^2 / (2r) ≤ L_r(y, X) - inf_{y'} L_r(y', X)`
where `φ = dualALMNegDualObj A b C`. -/
theorem dualALM_ppm_bridge (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (hP : ((ProperCone.psdCone n).primalFeasible A b).Nonempty)
    {r : ℝ≥0} (hr : 0 < r) (y : F) (X : Matrix.SymmFrobenius n) :
    ((‖dualALMNextDual A C r y X -
          TauCeti.proximalMap (dualALMNegDualObj A b C) r X‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal) ≤
      (dualAugLagrangian A b C r y X : EReal) - dualAugDualFun A b C r X := by
  let P := TauCeti.proximalMap (dualALMNegDualObj A b C) r X
  have hφ := isProper_dualALMNegDualObj A b C hP
  have hconv := convex_epigraph_dualALMNegDualObj A b C
  have hlsc := lowerSemicontinuous_dualALMNegDualObj A b C
  have hP_feas : P ∈ ProperCone.psdCone n ∧ A P = b := by
    by_contra hnot
    exact TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hr X (dualALMNegDualObj_of_notMem hnot)
  have henv_eq := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hr X
  rw [dualALMNegDualObj_of_mem hP_feas.1 hP_feas.2, EReal.toReal_coe, norm_sub_rev X P] at henv_eq
  have halg := (dualAugLagrangian_moreau_cone_identity A b C hr y X hP_feas.1 hP_feas.2).2
  rw [dualAugDualFun_eq_moreauEnvelope A b C hP hr X, ← EReal.coe_neg, ← EReal.coe_sub,
    sub_neg_eq_add, EReal.coe_le_coe_iff, norm_sub_rev (dualALMNextDual A C r y X) P]
  linarith only [henv_eq, halg]

private lemma norm_sub_proximalMap_le_of_dualALM_gap {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} (hP : ((ProperCone.psdCone n).primalFeasible A b).Nonempty)
    {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {y : ℕ → F} {X : ℕ → Matrix.SymmFrobenius n}
    (hupd : SatisfiesDualALMUpdates A C r y X) {k : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hgap : (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) : EReal) ≤
      dualAugDualFun A b C (r k) (X k) + ((η ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)) :
    ‖X (k + 1) - TauCeti.proximalMap (dualALMNegDualObj A b C) (r k) (X k)‖ ≤ η := by
  have hbridge := dualALM_ppm_bridge A b C hP (hr k) (y (k + 1)) (X k)
  rw [← hupd k, dualAugDualFun_eq_moreauEnvelope A b C hP (hr k) (X k), ← EReal.coe_neg,
    ← EReal.coe_sub, sub_neg_eq_add, EReal.coe_le_coe_iff] at hbridge
  rw [dualAugDualFun_eq_moreauEnvelope A b C hP (hr k) (X k), ← EReal.coe_neg, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hgap
  have h2r : (0 : ℝ) < 2 * (r k : ℝ) := mul_pos two_pos (NNReal.coe_pos.2 (hr k))
  have hsq : ‖X (k + 1) -
      TauCeti.proximalMap (dualALMNegDualObj A b C) (r k) (X k)‖ ^ 2 ≤ η ^ 2 := by
    rw [← div_le_div_iff_of_pos_right h2r]; linarith only [hbridge, hgap]
  exact (abs_le_of_sq_le_sq' (by linarith only [hsq, sq_nonneg η]) hη).2

/-- Stopping criterion `(A'_D)` for dual ALM implies `SatisfiesPPMStoppingA` on
`dualALMNegDualObj A b C`. -/
theorem satisfiesPPMStoppingA_of_dualALM {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} (hP : ((ProperCone.psdCone n).primalFeasible A b).Nonempty)
    {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {y : ℕ → F} {X : ℕ → Matrix.SymmFrobenius n}
    {ε : ℕ → ℝ} (hupd : SatisfiesDualALMUpdates A C r y X)
    (hA : SatisfiesDualALMStoppingA A b C r y X ε) :
    SatisfiesPPMStoppingA (dualALMNegDualObj A b C) r X ε :=
  ⟨hA.1, hA.2.1, fun k ↦ norm_sub_proximalMap_le_of_dualALM_gap hP hr hupd (hA.1 k) (hA.2.2 k)⟩

/-- Stopping criterion `(B'_D)` for dual ALM implies `SatisfiesPPMStoppingB` on
`dualALMNegDualObj A b C`. -/
theorem satisfiesPPMStoppingB_of_dualALM {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} (hP : ((ProperCone.psdCone n).primalFeasible A b).Nonempty)
    {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {y : ℕ → F} {X : ℕ → Matrix.SymmFrobenius n}
    {δ : ℕ → ℝ} (hupd : SatisfiesDualALMUpdates A C r y X)
    (hB : SatisfiesDualALMStoppingB A b C r y X δ) :
    SatisfiesPPMStoppingB (dualALMNegDualObj A b C) r X δ :=
  ⟨hB.1, hB.2.1, fun k ↦ norm_sub_proximalMap_le_of_dualALM_gap hP hr hupd
    (mul_nonneg (hB.1 k) (norm_nonneg _)) (by simpa only [mul_pow] using hB.2.2 k)⟩

/-- **Step-length bound (`eq:consequence-stopping-b-dual`)**: when `Ω_P ≠ ∅`, `0 < r k`,
`SatisfiesDualALMUpdates`, `SatisfiesDualALMStoppingB`, and `δ k < 1`,
`‖X (k + 1) - X k‖ ≤ (1 / (1 - δ k)) * Metric.infDist (X k) (primalSolSet A b C)`. -/
theorem dualALM_step_le_infDist {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} (hne : (primalSolSet A b C).Nonempty) {r : ℕ → ℝ≥0}
    (hr : ∀ k, 0 < r k) {y : ℕ → F} {X : ℕ → Matrix.SymmFrobenius n} {δ : ℕ → ℝ}
    (hupd : SatisfiesDualALMUpdates A C r y X)
    (hB : SatisfiesDualALMStoppingB A b C r y X δ) {k : ℕ} (hδ : δ k < 1) :
    ‖X (k + 1) - X k‖ ≤ (1 / (1 - δ k)) * Metric.infDist (X k) (primalSolSet A b C) := by
  obtain ⟨X₀, hX₀⟩ := hne
  have hP : ((ProperCone.psdCone n).primalFeasible A b).Nonempty := ⟨X₀, hX₀.1⟩
  have hS_eq := argmin_dualALMNegDualObj_eq_primalSolSet ⟨X₀, hX₀⟩
  have hstep := norm_sub_le_div_infDist_of_stoppingB (isProper_dualALMNegDualObj A b C hP)
    (convex_epigraph_dualALMNegDualObj A b C) (lowerSemicontinuous_dualALMNegDualObj A b C)
    (hS_eq ▸ ⟨X₀, hX₀⟩) hr (satisfiesPPMStoppingB_of_dualALM hP hr hupd hB) hδ
  rwa [hS_eq] at hstep

end MoreauEnvelopeAndPPMBridge

/-! ### Asymptotic and Local Linear Convergence (`prop:asymptotic-conic-alm-dual`,
Theorem E.1 `prop:KKT-residual-dual`) -/

section Convergence

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Dual feasibility residual bound (`prop:asymptotic-conic-alm-dual`(b))**:
`Metric.infDist (C - A*(y (k + 1))) (ProperCone.psdCone n) ≤ ‖X k - X (k + 1)‖ / r_k`. -/
theorem dualALM_infDist_dualSlack_le [CompleteSpace F] {A : Matrix.SymmFrobenius n →L[ℝ] F}
    {C : Matrix.SymmFrobenius n} {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {y : ℕ → F}
    {X : ℕ → Matrix.SymmFrobenius n} (hupd : SatisfiesDualALMUpdates A C r y X) (k : ℕ) :
    Metric.infDist (C - A.adjoint (y (k + 1))) (ProperCone.psdCone n : Set _) ≤
      ‖X k - X (k + 1)‖ / (r k : ℝ) := by
  have hr_pos : (0 : ℝ) < r k := NNReal.coe_pos.2 (hr k)
  let Zk1 := C - A.adjoint (y (k + 1)); let W := X k - (r k : ℝ) • Zk1
  have hpol_mem : -(ProperCone.psdCone n).polar.proj W ∈ ProperCone.psdCone n :=
    (ProperCone.mem_polar_psdCone_iff).mp ((ProperCone.psdCone n).polar.proj_mem W)
  have hpol_eq : -(ProperCone.psdCone n).polar.proj W =
      (r k : ℝ) • Zk1 + (X (k + 1) - X k) := by
    have hsum := (ProperCone.psdCone n).add_polar_proj_eq_self W
    rw [← dualALMNextDual_def, ← hupd k] at hsum
    calc -(ProperCone.psdCone n).polar.proj W
        = X (k + 1) - (X (k + 1) + (ProperCone.psdCone n).polar.proj W) := by abel
      _ = X (k + 1) - W := by rw [hsum]
      _ = (r k : ℝ) • Zk1 + (X (k + 1) - X k) := by dsimp only [W]; abel
  have hfeas : Zk1 + (r k : ℝ)⁻¹ • (X (k + 1) - X k) ∈ ProperCone.psdCone n := by
    have hsmul := (ProperCone.psdCone n).smul_mem hpol_mem (inv_nonneg.mpr hr_pos.le)
    rwa [hpol_eq, smul_add, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul] at hsmul
  refine (Metric.infDist_le_dist_of_mem hfeas).trans_eq ?_
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), norm_sub_rev, inv_mul_eq_div]

/-- **Dual cost-gap bound (`prop:asymptotic-conic-alm-dual`(b))**: under strong duality and
`Ω_P ≠ ∅`, `d★ - ⟪b, y_{k+1}⟫ ≤ (L_{r_k}(y_{k+1}, X_k) - inf_y L_{r_k}(y, X_k)) +
(‖X_k‖^2 - ‖X_{k+1}‖^2) / (2r_k)`. -/
theorem dualALM_dualCost_gap_le [CompleteSpace F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} (hsd : sdpStrongDuality A b C)
    (hne : (primalSolSet A b C).Nonempty) {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {y : ℕ → F}
    {X : ℕ → Matrix.SymmFrobenius n} (hupd : SatisfiesDualALMUpdates A C r y X) (k : ℕ) :
    ((ProperCone.psdCone n).dualOptVal A b C).toReal - inner ℝ b (y (k + 1)) ≤
      (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) -
          (dualAugDualFun A b C (r k) (X k)).toReal) +
        (‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2) / (2 * (r k : ℝ)) := by
  obtain ⟨X₀, hX₀⟩ := hne
  have hP : ((ProperCone.psdCone n).primalFeasible A b).Nonempty := ⟨X₀, hX₀.1⟩
  let P := TauCeti.proximalMap (dualALMNegDualObj A b C) (r k) (X k)
  have hφ := isProper_dualALMNegDualObj A b C hP
  have hconv := convex_epigraph_dualALMNegDualObj A b C
  have hlsc := lowerSemicontinuous_dualALMNegDualObj A b C
  have hP_feas : P ∈ ProperCone.psdCone n ∧ A P = b := by
    by_contra hnot
    exact TauCeti.apply_proximalMap_ne_top hφ hconv hlsc (hr k) (X k)
      (dualALMNegDualObj_of_notMem hnot)
  have henv_eq := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc (hr k) (X k)
  rw [dualALMNegDualObj_of_mem hP_feas.1 hP_feas.2, EReal.toReal_coe] at henv_eq
  have hd_eq : ((ProperCone.psdCone n).dualOptVal A b C).toReal = inner ℝ C X₀ := by
    rw [hsd.symm, (mem_primalSolSet_iff_val.mp hX₀).2.2, EReal.toReal_coe]
  have hd_le_CP : ((ProperCone.psdCone n).dualOptVal A b C).toReal ≤ inner ℝ C P :=
    hd_eq ▸ (mem_primalSolSet_iff.mp hX₀).2 P hP_feas
  have hnn : 0 ≤ ‖X k - P‖ ^ 2 / (2 * (r k : ℝ)) := by positivity
  have hd_le_env : ((ProperCone.psdCone n).dualOptVal A b C).toReal ≤
      TauCeti.moreauEnvelope (dualALMNegDualObj A b C) (r k) (X k) :=
    by linarith only [henv_eq, hd_le_CP, hnn]
  have hdualFun_eq : (dualAugDualFun A b C (r k) (X k)).toReal =
      -TauCeti.moreauEnvelope (dualALMNegDualObj A b C) (r k) (X k) := by
    rw [dualAugDualFun_eq_moreauEnvelope A b C hP (hr k) (X k), ← EReal.coe_neg, EReal.toReal_coe]
  have hL_eq : dualAugLagrangian A b C (r k) (y (k + 1)) (X k) =
      -inner ℝ b (y (k + 1)) - (‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2) / (2 * (r k : ℝ)) := by
    rw [dualAugLagrangian_def, inner_neg_left, ← dualALMNextDual_def, ← hupd k]; field_simp; ring
  rw [hdualFun_eq, hL_eq]; linarith only [hd_le_env]

/-- **Asymptotic convergence of dual ALM (`prop:asymptotic-conic-alm-dual`)**: under strong duality,
`Ω_P ≠ ∅`, `0 < r_inf ≤ r k`, `SatisfiesDualALMUpdates`, and `SatisfiesDualALMStoppingA`:
(a) the multiplier sequence `X_k` converges to some `X_inf ∈ Ω_P`;
(b) `dist(Z_{k+1}, S^n_+) ≤ ‖X_k - X_{k+1}‖ / r_k → 0` and the dual cost gap upper bound
converges to `0`;
(c) if `Ω_D` is nonempty and bounded, then `{(y_k, Z_k)}` is bounded and every cluster point lies
in `Ω_D`. -/
theorem dualALM_asymptotic_convergence [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hsd : sdpStrongDuality A b C) (hne : (primalSolSet A b C).Nonempty)
    {r : ℕ → ℝ≥0} {r_inf : ℝ≥0} (hr_pos : 0 < r_inf) (hr_lb : ∀ k, r_inf ≤ r k)
    {y : ℕ → F} {X : ℕ → Matrix.SymmFrobenius n} {ε : ℕ → ℝ}
    (hupd : SatisfiesDualALMUpdates A C r y X)
    (hA : SatisfiesDualALMStoppingA A b C r y X ε) :
    let Z : ℕ → Matrix.SymmFrobenius n := fun k ↦ C - A.adjoint (y k)
    let d_real : ℝ := ((ProperCone.psdCone n).dualOptVal A b C).toReal
    (∃ X_inf ∈ primalSolSet A b C, Tendsto X atTop (𝓝 X_inf)) ∧
      ((∀ k, Metric.infDist (Z (k + 1)) (ProperCone.psdCone n : Set _) ≤
          ‖X k - X (k + 1)‖ / (r k : ℝ)) ∧
        Tendsto (fun k ↦ ‖X k - X (k + 1)‖ / (r k : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ Metric.infDist (Z (k + 1)) (ProperCone.psdCone n : Set _))
          atTop (𝓝 0)) ∧
      ((∀ k, d_real - inner ℝ b (y (k + 1)) ≤
          (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) -
              (dualAugDualFun A b C (r k) (X k)).toReal) +
            (‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2) / (2 * (r k : ℝ))) ∧
        Tendsto (fun k ↦
          (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) -
              (dualAugDualFun A b C (r k) (X k)).toReal) +
            (‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2) / (2 * (r k : ℝ)))
          atTop (𝓝 0)) ∧
      ((dualSolSet A b C).Nonempty → Bornology.IsBounded (dualSolSet A b C) →
        Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (y k, Z k))) ∧
          ∀ w_inf, MapClusterPt w_inf atTop (fun k ↦ WithLp.toLp 2 (y k, Z k)) →
            w_inf ∈ dualSolSet A b C) := by
  intro Z d_real
  obtain ⟨X₀, hX₀⟩ := hne
  have hP : ((ProperCone.psdCone n).primalFeasible A b).Nonempty := ⟨X₀, hX₀.1⟩
  have hr (k : ℕ) : 0 < r k := lt_of_lt_of_le hr_pos (hr_lb k)
  have hr_inf_pos : (0 : ℝ) < r_inf := NNReal.coe_pos.2 hr_pos
  have hS_eq := argmin_dualALMNegDualObj_eq_primalSolSet ⟨X₀, hX₀⟩
  obtain ⟨X_inf, hX_inf_min, hX_lim⟩ := inexactPPM_asymptotic_convergence
    (isProper_dualALMNegDualObj A b C hP) (convex_epigraph_dualALMNegDualObj A b C)
    (lowerSemicontinuous_dualALMNegDualObj A b C) (hS_eq ▸ ⟨X₀, hX₀⟩) hr_pos hr_lb
    (satisfiesPPMStoppingA_of_dualALM hP hr hupd hA)
  have hX_inf_mem : X_inf ∈ primalSolSet A b C := hS_eq ▸ hX_inf_min
  have hX_diff_lim : Tendsto (fun k ↦ ‖X k - X (k + 1)‖) atTop (𝓝 0) := by
    have hsub := hX_lim.sub (hX_lim.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at hsub
    simpa only [Function.comp_apply, norm_zero] using hsub.norm
  have hstep_lim : Tendsto (fun k ↦ ‖X k - X (k + 1)‖ / (r k : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ div_nonneg (norm_nonneg _) (NNReal.coe_nonneg _))
      (fun k ↦ div_le_div_of_nonneg_left (norm_nonneg _) hr_inf_pos (NNReal.coe_le_coe.2 (hr_lb k)))
      (by simpa only [zero_div] using hX_diff_lim.div_const (r_inf : ℝ))
  have hinfDist_bd (k : ℕ) : Metric.infDist (Z (k + 1)) (ProperCone.psdCone n : Set _) ≤
      ‖X k - X (k + 1)‖ / (r k : ℝ) := dualALM_infDist_dualSlack_le hr hupd k
  have hinfDist_lim : Tendsto (fun k ↦ Metric.infDist (Z (k + 1)) (ProperCone.psdCone n : Set _))
      atTop (𝓝 0) := squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hinfDist_bd hstep_lim
  let gapRHS : ℕ → ℝ := fun k ↦ (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) -
      (dualAugDualFun A b C (r k) (X k)).toReal) + (‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2) / (2 * (r k : ℝ))
  have hgap_bd (k : ℕ) : d_real - inner ℝ b (y (k + 1)) ≤ gapRHS k :=
    dualALM_dualCost_gap_le hsd ⟨X₀, hX₀⟩ hr hupd k
  have hgap_lim : Tendsto gapRHS atTop (𝓝 0) := by
    have hlag_lim : Tendsto (fun k ↦ dualAugLagrangian A b C (r k) (y (k + 1)) (X k) -
        (dualAugDualFun A b C (r k) (X k)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_)
        (by simpa only [zero_pow two_ne_zero, zero_div] using
          (hA.2.1.tendsto_atTop_zero.pow 2).div_const (2 * (r_inf : ℝ)))
      · have hle := dualAugDualFun_le A b C (r k) (y (k + 1)) (X k)
        rw [dualAugDualFun_eq_moreauEnvelope A b C hP (hr k) (X k), ← EReal.coe_neg,
          EReal.coe_le_coe_iff] at hle
        rw [dualAugDualFun_eq_moreauEnvelope A b C hP (hr k) (X k), ← EReal.coe_neg,
          EReal.toReal_coe]; linarith only [hle]
      · have hstop := hA.2.2 k
        rw [dualAugDualFun_eq_moreauEnvelope A b C hP (hr k) (X k), ← EReal.coe_neg,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hstop
        rw [dualAugDualFun_eq_moreauEnvelope A b C hP (hr k) (X k), ← EReal.coe_neg,
          EReal.toReal_coe]
        have hdiv_le : ε k ^ 2 / (2 * (r k : ℝ)) ≤ ε k ^ 2 / (2 * (r_inf : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hr_lb k)) zero_le_two)
        linarith only [hstop, hdiv_le]
    have hnorm_lim : Tendsto (fun k ↦ (‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2) / (2 * (r k : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2) atTop (𝓝 0) := by
        have hs := (hX_lim.norm.pow 2).sub ((hX_lim.comp (tendsto_add_atTop_nat 1)).norm.pow 2)
        simpa only [Function.comp_apply, sub_self] using hs
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
        (by simpa only [abs_zero, zero_div] using h1.abs.div_const (2 * (r_inf : ℝ)))
      have hrk_pos : (0 : ℝ) < 2 * (r k : ℝ) := mul_pos two_pos (NNReal.coe_pos.2 (hr k))
      change |((‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2) / (2 * (r k : ℝ)))| ≤ _
      rw [abs_div, abs_of_pos hrk_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hr_lb k)) zero_le_two)
    simpa only [add_zero] using hlag_lim.add hnorm_lim
  refine ⟨⟨X_inf, hX_inf_mem, hX_lim⟩, ⟨hinfDist_bd, hstep_lim, hinfDist_lim⟩,
    ⟨hgap_bd, hgap_lim⟩, fun hw_ne hw_bdd ↦ ?_⟩
  let w : ℕ → WithLp 2 (F × Matrix.SymmFrobenius n) := fun k ↦ WithLp.toLp 2 (y k, Z k)
  have hres0 (k : ℕ) : C - A.adjoint (w k).fst - (w k).snd = 0 := by
    change C - A.adjoint (y k) - (C - A.adjoint (y k)) = 0; abel
  have hbdd_range : Bornology.IsBounded (Set.range w) := by
    obtain ⟨M₁, hM₁⟩ := exists_forall_le_of_tendsto_zero hgap_lim
    obtain ⟨M₂, hM₂⟩ := exists_forall_le_of_tendsto_zero hstep_lim
    refine ((isBounded_dualResidualSublevel_iff_isBounded_dualSolSet hw_ne).mp
      hw_bdd (max (d_real - inner ℝ b (y 0)) M₁)
      (max (Metric.infDist (Z 0) (ProperCone.psdCone n : Set _)) M₂) 0).subset ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨?_, ?_, by rw [hres0 k, norm_zero]⟩
    · rcases k with _ | m
      exacts [le_max_left _ _, (hgap_bd m).trans ((hM₁ m).trans (le_max_right _ _))]
    · rcases k with _ | m
      exacts [le_max_left _ _, (hinfDist_bd m).trans ((hM₂ m).trans (le_max_right _ _))]
  refine ⟨hbdd_range, fun w_inf hw_pt ↦ ?_⟩
  let fstL := WithLp.fstL 2 ℝ F (Matrix.SymmFrobenius n)
  let sndL := WithLp.sndL 2 ℝ F (Matrix.SymmFrobenius n)
  have haff_inf : A.adjoint w_inf.fst + w_inf.snd = C := by
    let g₁ : WithLp 2 (F × Matrix.SymmFrobenius n) → Matrix.SymmFrobenius n :=
      fun u ↦ C - A.adjoint (fstL u) - sndL u
    have hg₁_cont : Continuous g₁ :=
      (continuous_const.sub (A.adjoint.continuous.comp fstL.continuous)).sub sndL.continuous
    have hg₁_lim : Tendsto (fun k ↦ g₁ (w k)) atTop (𝓝 0) :=
      (funext fun k ↦ hres0 k : (fun k ↦ g₁ (w k)) = fun _ ↦ 0) ▸ tendsto_const_nhds
    have h0 : g₁ w_inf = 0 := mapClusterPt_continuous_tendsto hw_pt hg₁_cont hg₁_lim
    change C - A.adjoint w_inf.fst - w_inf.snd = 0 at h0
    calc A.adjoint w_inf.fst + w_inf.snd = C - (C - A.adjoint w_inf.fst - w_inf.snd) := by abel
      _ = C := by rw [h0, sub_zero]
  have hcone_inf : w_inf.snd ∈ ProperCone.psdCone n := by
    let g₂ : WithLp 2 (F × Matrix.SymmFrobenius n) → ℝ :=
      fun u ↦ Metric.infDist (sndL u) (ProperCone.psdCone n : Set _)
    have hg₂_cont : Continuous g₂ := by
      dsimp only [g₂]; exact (Metric.continuous_infDist_pt _).comp sndL.continuous
    have hsnd_w (k : ℕ) : sndL (w k) = Z k := rfl
    have hg₂_eq : (fun k ↦ g₂ (w k)) =
        fun k ↦ Metric.infDist (Z k) (ProperCone.psdCone n : Set _) :=
      funext fun k ↦ congrArg (fun t ↦ Metric.infDist t _) (hsnd_w k)
    have hg₂_lim : Tendsto (fun k ↦ g₂ (w k)) atTop (𝓝 0) :=
      hg₂_eq ▸ (tendsto_add_atTop_iff_nat 1).mp hinfDist_lim
    have hdist0 : g₂ w_inf = 0 := mapClusterPt_continuous_tendsto hw_pt hg₂_cont hg₂_lim
    exact (ProperCone.psdCone n).isClosed.closure_subset
      ((Metric.mem_closure_iff_infDist_zero ⟨0, (ProperCone.psdCone n).zero_mem⟩).mpr hdist0)
  have hd_le_inf : d_real ≤ inner ℝ b w_inf.fst := by
    let g₃ : WithLp 2 (F × Matrix.SymmFrobenius n) → ℝ := fun u ↦ d_real - inner ℝ b (fstL u)
    have hg₃_cont : Continuous g₃ :=
      continuous_const.sub ((innerSL ℝ b).continuous.comp fstL.continuous)
    have hnonpos : g₃ w_inf ≤ 0 := mapClusterPt_continuous_le_zero hw_pt hg₃_cont fun η hη ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hgap_lim.eventually (Iic_mem_nhds hη))
      refine eventually_atTop.2 ⟨N + 1, fun k hk ↦ ?_⟩
      change d_real - inner ℝ b (y k) ≤ η
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact (hgap_bd (k - 1)).trans (hN (k - 1) (by omega))
    change d_real - inner ℝ b w_inf.fst ≤ 0 at hnonpos; linarith only [hnonpos]
  have hdualFeas : w_inf.fst ∈ (ProperCone.psdCone n).dualFeasible A C := by
    rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff]
    rwa [sub_eq_of_eq_add' haff_inf.symm]
  have hdu_coe : (ProperCone.psdCone n).dualOptVal A b C = (inner ℝ C X₀ : EReal) :=
    hsd.symm.trans (mem_primalSolSet_iff_val.mp hX₀).2.2
  have hd_eq : d_real = inner ℝ C X₀ := by dsimp only [d_real]; rw [hdu_coe, EReal.toReal_coe]
  have hle_d : inner ℝ b w_inf.fst ≤ d_real :=
    EReal.coe_le_coe_iff.mp ((ProperCone.le_dualOptVal_of_mem hdualFeas).trans_eq
      (hdu_coe.trans (by rw [hd_eq])))
  rw [mem_dualSolSet_iff_val]
  exact ⟨hcone_inf, haff_inf,
    by rw [hdu_coe, ← hd_eq, EReal.coe_eq_coe_iff]; linarith only [hd_le_inf, hle_d]⟩

/-- **Theorem E.1 (`prop:KKT-residual-dual`, repaired (b))**: under strong duality, strict
complementarity, `0 < r_inf ≤ r k`, `SatisfiesDualALMUpdates`, `SatisfiesDualALMStoppingA`, and
`SatisfiesDualALMStoppingB`:
(a) there exist `kHat > 0` and uniform constants `0 < μ < 1`, `0 < μ'`, `0 < μ''` such that for all
`k ≥ kHat`, `dist(X_{k+1}, Ω_P) ≤ μ dist(X_k, Ω_P)`, `dist(Z_{k+1}, S^n_+) ≤ μ' dist(X_k, Ω_P)`,
and `d★ - ⟪b, y_{k+1}⟫ ≤ μ'' dist(X_k, Ω_P)`;
(b) if `Ω_D` is bounded, there exist `kHat > 0` and uniform `τ > 0` such that for all `k ≥ kHat`,
`dist((y_{k+1}, Z_{k+1}), Ω_D)^2 ≤ τ dist(X_k, Ω_P)`. -/
theorem dualALM_linear_convergence [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hsd : sdpStrongDuality A b C) (hSC : IsStrictComplementarity A b C)
    {r : ℕ → ℝ≥0} {r_inf : ℝ≥0} (hr_pos : 0 < r_inf) (hr_lb : ∀ k, r_inf ≤ r k)
    {y : ℕ → F} {X : ℕ → Matrix.SymmFrobenius n} {ε δ : ℕ → ℝ}
    (hupd : SatisfiesDualALMUpdates A C r y X)
    (hA : SatisfiesDualALMStoppingA A b C r y X ε)
    (hB : SatisfiesDualALMStoppingB A b C r y X δ) :
    let Z : ℕ → Matrix.SymmFrobenius n := fun k ↦ C - A.adjoint (y k)
    (∃ kHat > 0, ∃ μ μ' μ'' : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < μ' ∧ 0 < μ'' ∧ ∀ k ≥ kHat,
      Metric.infDist (X (k + 1)) (primalSolSet A b C) ≤
        μ * Metric.infDist (X k) (primalSolSet A b C) ∧
      Metric.infDist (Z (k + 1)) (ProperCone.psdCone n : Set _) ≤
        μ' * Metric.infDist (X k) (primalSolSet A b C) ∧
      ((ProperCone.psdCone n).dualOptVal A b C).toReal - inner ℝ b (y (k + 1)) ≤
        μ'' * Metric.infDist (X k) (primalSolSet A b C)) ∧
    (Bornology.IsBounded (dualSolSet A b C) → ∃ kHat > 0, ∃ τ > 0, ∀ k ≥ kHat,
      Metric.infDist (WithLp.toLp 2 (y (k + 1), Z (k + 1))) (dualSolSet A b C) ^ 2 ≤
        τ * Metric.infDist (X k) (primalSolSet A b C)) := by
  intro Z
  obtain ⟨Xbar, wbar, hSC⟩ := (isDualStrictComplementarity_iff_isStrictComplementarity hsd).mpr hSC
  have hr (k : ℕ) : 0 < r k := lt_of_lt_of_le hr_pos (hr_lb k)
  have hP : ((ProperCone.psdCone n).primalFeasible A b).Nonempty := ⟨Xbar, hSC.1.1⟩
  have hasymp := dualALM_asymptotic_convergence hsd ⟨Xbar, hSC.1⟩ hr_pos hr_lb hupd hA
  obtain ⟨X_inf, hX_inf_mem, hX_lim⟩ := hasymp.1
  let U : Set (Matrix.SymmFrobenius n) := Metric.closedBall X_inf 1
  obtain ⟨κ, hκ, γ, _, _, _, hInd_qg, _⟩ := primal_growth_and_errorBound_compact hsd hSC
    (ρ := wbar.snd.toMatrix.trace + 1) (lt_add_one _) (isCompact_closedBall X_inf 1)
    (Metric.mem_closedBall_self zero_le_one) hX_inf_mem
  have hS_eq := argmin_dualALMNegDualObj_eq_primalSolSet ⟨Xbar, hSC.1⟩
  let μq := 2 * κ
  have hμq : 0 < μq := by positivity
  have hQG : HasQuadraticGrowthOn (dualALMNegDualObj A b C) U μq := by
    refine ⟨hμq, fun X' hX' Xstar hXstar ↦ ?_⟩
    have hXstar_mem : Xstar ∈ primalSolSet A b C := hS_eq ▸ hXstar
    rw [dualALMNegDualObj_of_mem hXstar_mem.1.1 hXstar_mem.1.2,
      ← (mem_primalSolSet_iff_val.mp hXstar_mem).2.2]
    by_cases hfeas : X' ∈ ProperCone.psdCone n ∧ A X' = b
    · have h1 := hInd_qg X' hX'
      change (ProperCone.psdCone n).primalOptVal A b C + _ ≤ ((inner ℝ C X' : EReal) +
          MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _) X') +
          ((γ * ‖A X' - b‖ : ℝ) : EReal) at h1
      rw [MonotoneOperator.indicatorEReal_of_mem hfeas.1, add_zero, hfeas.2, sub_self, norm_zero,
        mul_zero, EReal.coe_zero, add_zero] at h1
      rwa [dualALMNegDualObj_of_mem hfeas.1 hfeas.2, hS_eq, show μq / 2 = κ by dsimp [μq]; ring]
    · rw [dualALMNegDualObj_of_notMem hfeas]; exact le_top
  obtain ⟨K₁, hK₁, hppm_lin⟩ := inexactPPM_linear_convergence_at_limit
    (isProper_dualALMNegDualObj A b C hP) (convex_epigraph_dualALMNegDualObj A b C)
    (lowerSemicontinuous_dualALMNegDualObj A b C) (hS_eq ▸ ⟨Xbar, hSC.1⟩) hr
    (satisfiesPPMStoppingA_of_dualALM hP hr hupd hA)
    (satisfiesPPMStoppingB_of_dualALM hP hr hupd hB) hX_lim
    (Metric.closedBall_mem_nhds X_inf zero_lt_one) hQG
  let θ₀ := 1 / Real.sqrt ((r_inf : ℝ) * μq + 1)
  have hr_inf_pos : (0 : ℝ) < r_inf := NNReal.coe_pos.2 hr_pos
  have hsqrt₀_gt : 1 < Real.sqrt ((r_inf : ℝ) * μq + 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith only [hr_inf_pos, hμq])
  have hθ₀_pos : 0 < θ₀ := one_div_pos.2 (zero_lt_one.trans hsqrt₀_gt)
  have hθ₀_lt : θ₀ < 1 := (div_lt_one (zero_lt_one.trans hsqrt₀_gt)).2 hsqrt₀_gt
  let μ : ℝ := (θ₀ + 1) / 2
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith only [hθ₀_pos]
  have hμ_lt : μ < 1 := by dsimp only [μ]; linarith only [hθ₀_lt]
  have hθ₀_lt_μ : θ₀ < μ := by dsimp only [μ]; linarith only [hθ₀_lt]
  have hrate_lim : Tendsto (fun k ↦ (θ₀ + 2 * δ k) / (1 - δ k)) atTop (𝓝 θ₀) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (θ₀ + 2 * t) / (1 - t)) 0 :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa only [Function.comp_def, mul_zero, add_zero, sub_zero, div_one] using
      hcont.tendsto.comp hB.2.1.tendsto_atTop_zero
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 (hrate_lim.eventually (Iio_mem_nhds hθ₀_lt_μ))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.1
    (hB.2.1.tendsto_atTop_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let M : ℝ := ‖X_inf‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨K₄, hK₄⟩ :=
    eventually_atTop.1 (hX_lim.norm.eventually (Iio_mem_nhds (lt_add_one ‖X_inf‖)))
  let kHat := max (max K₁ K₂) (max K₃ K₄)
  have hkHat : 0 < kHat := lt_of_lt_of_le hK₁ ((le_max_left K₁ K₂).trans (le_max_left _ _))
  let μ' : ℝ := 2 / (r_inf : ℝ)
  let μ'' : ℝ := (4 * M) / (r_inf : ℝ)
  have hμ'_pos : 0 < μ' := by positivity
  have hμ''_pos : 0 < μ'' := by positivity
  have hpartA : ∀ k ≥ kHat,
      Metric.infDist (X (k + 1)) (primalSolSet A b C) ≤
        μ * Metric.infDist (X k) (primalSolSet A b C) ∧
      Metric.infDist (Z (k + 1)) (ProperCone.psdCone n : Set _) ≤
        μ' * Metric.infDist (X k) (primalSolSet A b C) ∧
      ((ProperCone.psdCone n).dualOptVal A b C).toReal - inner ℝ b (y (k + 1)) ≤
        μ'' * Metric.infDist (X k) (primalSolSet A b C) := by
    intro k hk
    have hk_1 : K₁ ≤ k := ((le_max_left K₁ K₂).trans (le_max_left _ _)).trans hk
    have hk_2 : K₂ ≤ k := ((le_max_right K₁ K₂).trans (le_max_left _ _)).trans hk
    have hk_3 : K₃ ≤ k := ((le_max_left K₃ K₄).trans (le_max_right _ _)).trans hk
    have hk_4 : K₄ ≤ k := ((le_max_right K₃ K₄).trans (le_max_right _ _)).trans hk
    obtain ⟨hδ, hX_lin⟩ := hppm_lin k hk_1; rw [hS_eq] at hX_lin
    have hδ_half : δ k < 1 / 2 := hK₃ k hk_3
    have hδ_nn : 0 ≤ δ k := hB.1 k
    have h1δ_pos : 0 < 1 - δ k := sub_pos.mpr hδ
    have hXk_le : ‖X k‖ ≤ M := (hK₄ k hk_4).le
    have hXk1_le : ‖X (k + 1)‖ ≤ M := (hK₄ (k + 1) (hk_4.trans (Nat.le_succ k))).le
    have hrk_pos : (0 : ℝ) < r k := NNReal.coe_pos.2 (hr k)
    have hrk_ge : (r_inf : ℝ) ≤ r k := NNReal.coe_le_coe.2 (hr_lb k)
    have hθ_le : 1 / Real.sqrt ((r k : ℝ) * μq + 1) ≤ θ₀ :=
      one_div_le_one_div_of_le (zero_lt_one.trans hsqrt₀_gt)
        (Real.sqrt_le_sqrt (by nlinarith only [hrk_ge, hμq]))
    have hμ_k_le : (1 / Real.sqrt ((r k : ℝ) * μq + 1) + 2 * δ k) / (1 - δ k) ≤ μ :=
      ((div_le_div_of_nonneg_right (by linarith only [hθ_le]) h1δ_pos.le).trans_lt (hK₂ k hk_2)).le
    have hX_lin' : Metric.infDist (X (k + 1)) (primalSolSet A b C) ≤
        μ * Metric.infDist (X k) (primalSolSet A b C) :=
      hX_lin.trans (mul_le_mul_of_nonneg_right hμ_k_le Metric.infDist_nonneg)
    have hstep := dualALM_step_le_infDist ⟨Xbar, hSC.1⟩ hr hupd hB hδ
    have hden_lb : (1 / 2) * (r_inf : ℝ) ≤ (r k : ℝ) * (1 - δ k) := by
      nlinarith only [hδ_half, hr_inf_pos, hrk_ge]
    have hμ'_k_le : 1 / ((r k : ℝ) * (1 - δ k)) ≤ μ' :=
      (one_div_le_one_div_of_le (by positivity) hden_lb).trans_eq (by dsimp only [μ']; field_simp)
    have hZ_bd : Metric.infDist (Z (k + 1)) (ProperCone.psdCone n : Set _) ≤
        μ' * Metric.infDist (X k) (primalSolSet A b C) := by
      have h1 := hasymp.2.1.1 k; rw [norm_sub_rev (X k) (X (k + 1))] at h1
      have h2 : ‖X (k + 1) - X k‖ / (r k : ℝ) ≤
          (1 / ((r k : ℝ) * (1 - δ k))) * Metric.infDist (X k) (primalSolSet A b C) :=
        (div_le_div_of_nonneg_right hstep hrk_pos.le).trans_eq (by field_simp)
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hμ'_k_le Metric.infDist_nonneg)
    have hcost_bd : ((ProperCone.psdCone n).dualOptVal A b C).toReal - inner ℝ b (y (k + 1)) ≤
        μ'' * Metric.infDist (X k) (primalSolSet A b C) := by
      have hgap := hasymp.2.2.1.1 k
      rw [dualAugDualFun_eq_moreauEnvelope A b C hP (hr k) (X k), ← EReal.coe_neg,
        EReal.toReal_coe] at hgap
      have hB_stop := hB.2.2 k
      rw [dualAugDualFun_eq_moreauEnvelope A b C hP (hr k) (X k), ← EReal.coe_neg, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hB_stop
      have habs : ‖X k‖ - ‖X (k + 1)‖ ≤ ‖X (k + 1) - X k‖ := by
        rw [norm_sub_rev]; exact (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
      have hnorm_sq_diff : ‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2 ≤
          ‖X (k + 1) - X k‖ * (‖X k‖ + ‖X (k + 1)‖) := by
        rw [show ‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2 = (‖X k‖ - ‖X (k + 1)‖) * (‖X k‖ + ‖X (k + 1)‖) by
          ring]
        exact mul_le_mul_of_nonneg_right habs (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hdiff_2M : ‖X (k + 1) - X k‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith only [hXk_le, hXk1_le])
      have hδ_sq_le : δ k ^ 2 ≤ 1 := by nlinarith only [hδ_nn, hδ_half]
      have hfac_4M : δ k ^ 2 * ‖X (k + 1) - X k‖ + (‖X k‖ + ‖X (k + 1)‖) ≤ 4 * M := by
        have h1 : δ k ^ 2 * ‖X (k + 1) - X k‖ ≤ 1 * (2 * M) :=
          mul_le_mul hδ_sq_le hdiff_2M (norm_nonneg _) zero_le_one
        linarith only [h1, hXk_le, hXk1_le]
      have hnum_le : δ k ^ 2 * ‖X (k + 1) - X k‖ ^ 2 + (‖X k‖ ^ 2 - ‖X (k + 1)‖ ^ 2) ≤
          ‖X (k + 1) - X k‖ * (4 * M) := by
        have hmul := mul_le_mul_of_nonneg_left hfac_4M (norm_nonneg (X (k + 1) - X k))
        have hsplit : ‖X (k + 1) - X k‖ * (δ k ^ 2 * ‖X (k + 1) - X k‖ + (‖X k‖ + ‖X (k + 1)‖)) =
            δ k ^ 2 * ‖X (k + 1) - X k‖ ^ 2 + ‖X (k + 1) - X k‖ * (‖X k‖ + ‖X (k + 1)‖) := by ring
        linarith only [hnorm_sq_diff, hmul, hsplit]
      have hdiv := div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ 2 * (r k : ℝ))
      rw [add_div] at hdiv
      have h1 : ((ProperCone.psdCone n).dualOptVal A b C).toReal - inner ℝ b (y (k + 1)) ≤
          (‖X (k + 1) - X k‖ * (4 * M)) / (2 * (r k : ℝ)) := by linarith only [hgap, hB_stop, hdiv]
      have h3 : (‖X (k + 1) - X k‖ * (4 * M)) / (2 * (r k : ℝ)) ≤
          ((4 * M) / (2 * (r k : ℝ) * (1 - δ k))) * Metric.infDist (X k) (primalSolSet A b C) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hstep (by positivity))
          (by positivity : (0 : ℝ) ≤ 2 * (r k : ℝ))).trans_eq (by field_simp)
      have hμ''_k_le : (4 * M) / (2 * (r k : ℝ) * (1 - δ k)) ≤ μ'' := by
        dsimp only [μ'']
        exact div_le_div_of_nonneg_left (by positivity) hr_inf_pos
          (by nlinarith only [hδ_half, hr_inf_pos, hrk_ge])
      exact (h1.trans h3).trans (mul_le_mul_of_nonneg_right hμ''_k_le Metric.infDist_nonneg)
    exact ⟨hX_lin', hZ_bd, hcost_bd⟩
  refine ⟨⟨kHat, hkHat, μ, μ', μ'', hμ_pos, hμ_lt, hμ'_pos, hμ''_pos, hpartA⟩, fun hbdd ↦ ?_⟩
  let w : ℕ → WithLp 2 (F × Matrix.SymmFrobenius n) := fun k ↦ WithLp.toLp 2 (y k, Z k)
  let V := closure (Set.range w ∪ dualSolSet A b C)
  have hV_comp : IsCompact V := isCompact_of_isClosed_isBounded isClosed_closure
    ((hasymp.2.2.2 ⟨wbar, hSC.2.1⟩ hbdd).1.union hbdd).closure
  obtain ⟨κ₂, hκ₂, _, _, α, hα, _, _, hEB⟩ := dual_growth_and_errorBound_compact hsd hSC
    (ρ := Xbar.toMatrix.trace + 1) (lt_add_one _) hV_comp
    (subset_closure (Set.subset_union_right hSC.2.1)) hSC.2.1
  have hd_real : ((ProperCone.psdCone n).dualOptVal A b C).toReal = inner ℝ b wbar.fst := by
    rw [(mem_dualSolSet_iff_val.mp hSC.2.1).2.2, EReal.toReal_coe]
  let τ := (μ'' + α * μ') / κ₂
  refine ⟨kHat, hkHat, τ, div_pos (by nlinarith only [hμ''_pos, hμ'_pos, hα]) hκ₂, fun k hk ↦ ?_⟩
  obtain ⟨_, hZ_bd, hcost_bd⟩ := hpartA k hk
  have h_eb := hEB (w (k + 1)) (subset_closure (Set.subset_union_left ⟨k + 1, rfl⟩))
  have haff0 : C - A.adjoint (w (k + 1)).fst - (w (k + 1)).snd = 0 := by
    change C - A.adjoint (y (k + 1)) - (C - A.adjoint (y (k + 1))) = 0; abel
  rw [haff0, norm_zero, mul_zero, add_zero, ← hd_real] at h_eb
  change κ₂ * Metric.infDist (w (k + 1)) (dualSolSet A b C) ^ 2 ≤
    ((ProperCone.psdCone n).dualOptVal A b C).toReal - inner ℝ b (y (k + 1)) +
      α * Metric.infDist (Z (k + 1)) (ProperCone.psdCone n : Set _) at h_eb
  have hbound : κ₂ * Metric.infDist (w (k + 1)) (dualSolSet A b C) ^ 2 ≤
      (μ'' + α * μ') * Metric.infDist (X k) (primalSolSet A b C) := by
    have h1 := mul_le_mul_of_nonneg_left hZ_bd hα.le
    linarith only [h_eb, hcost_bd, h1]
  have hdiv := div_le_div_of_nonneg_right hbound hκ₂.le
  rw [mul_div_cancel_left₀ _ hκ₂.ne'] at hdiv
  exact hdiv.trans_eq (by dsimp only [τ]; ring)

end Convergence

/-! ### Source Discrepancy Witnesses (Errata 5 & 6) -/

section Counterexamples

private lemma symmFrobenius_fin_one_eq (M : Matrix.SymmFrobenius (Fin 1)) :
    M = (M.toMatrix 0 0) • Matrix.SymmFrobenius.symmSingle 0 0 := by
  apply Matrix.SymmFrobenius.toMatrix_injective; ext i j; fin_cases i; fin_cases j; simp

private lemma fin_one_E1_toMatrix :
    (Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0).toMatrix = 1 := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma fin_one_E1_posDef :
    (Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0).toMatrix.PosDef :=
  fin_one_E1_toMatrix ▸ Matrix.PosDef.one

private lemma fin_one_E1_inner : inner ℝ (Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0)
    (Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0) = 1 := by
  rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]; simp

private lemma fin_one_E1_norm : ‖Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [← real_inner_self_eq_norm_sq, fin_one_E1_inner, one_pow])

private lemma mem_psdCone_fin_one_iff (M : Matrix.SymmFrobenius (Fin 1)) :
    M ∈ ProperCone.psdCone (Fin 1) ↔ 0 ≤ M.toMatrix 0 0 := by
  rw [ProperCone.mem_psdCone_iff]
  refine ⟨fun h ↦ by simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using
      h.dotProduct_mulVec_nonneg (fun _ ↦ 1),
    fun h ↦ by rw [symmFrobenius_fin_one_eq M, map_smul]
               exact fin_one_E1_toMatrix ▸ Matrix.PosSemidef.one.smul h⟩

private lemma psdCone_proj_fin_one (M : Matrix.SymmFrobenius (Fin 1)) :
    (ProperCone.psdCone (Fin 1)).proj M =
      max (M.toMatrix 0 0) 0 • Matrix.SymmFrobenius.symmSingle 0 0 := by
  let E1 : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
  have hE1_00 : E1.toMatrix 0 0 = 1 := by simp [E1]
  symm; rw [ProperCone.eq_proj_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_psdCone_fin_one_iff, map_smul, Matrix.smul_apply, hE1_00, smul_eq_mul, mul_one]
    exact le_max_right _ _
  · conv_lhs => rw [symmFrobenius_fin_one_eq M]
    rw [← sub_smul, real_inner_smul_left, real_inner_smul_right, fin_one_E1_inner, mul_one,
      map_smul, Matrix.smul_apply, hE1_00, smul_eq_mul, mul_one]
    rcases le_total (M.toMatrix 0 0) 0 with h | h
    · rw [max_eq_right h, mul_zero]
    · rw [max_eq_left h, sub_self, zero_mul]
  · rw [ProperCone.mem_polar_psdCone_iff, mem_psdCone_fin_one_iff, map_neg, map_sub, map_smul,
      Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, hE1_00, smul_eq_mul, mul_one]
    linarith only [le_max_left (M.toMatrix 0 0) 0]

private lemma fin_one_id_adj (w : Matrix.SymmFrobenius (Fin 1)) :
    (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 1))).adjoint w = w :=
  ext_inner_left ℝ fun Z ↦ by rw [ContinuousLinearMap.adjoint_inner_right]; rfl

private lemma fin_one_id_slater_sd (c₀ : ℝ) (hc₀ : 0 < c₀) :
    let F := Matrix.SymmFrobenius (Fin 1)
    let E1 : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
    let A : Matrix.SymmFrobenius (Fin 1) →L[ℝ] F := ContinuousLinearMap.id ℝ F
    Function.Surjective A ∧ (ProperCone.psdCone (Fin 1)).HasPrimalSlater A E1 ∧
      (ProperCone.psdCone (Fin 1)).HasDualSlater A (c₀ • E1) ∧
      sdpStrongDuality A E1 (c₀ • E1) := by
  intro F E1 A
  have hD_sl : (ProperCone.psdCone (Fin 1)).HasDualSlater A (c₀ • E1) :=
    ProperCone.hasDualSlater_psdCone_iff.mpr ⟨0, by
      rw [fin_one_id_adj, sub_zero, map_smul]; exact fin_one_E1_posDef.smul hc₀⟩
  exact ⟨fun w ↦ ⟨w, rfl⟩,
    ProperCone.hasPrimalSlater_psdCone_iff.mpr ⟨E1, fin_one_E1_posDef, rfl⟩,
    hD_sl, (ProperCone.HasDualSlater.dualOptVal_eq_primalOptVal hD_sl).symm⟩

private lemma fin_one_dualAugLagrangian_id (c₀ : ℝ) (r₀ : ℝ≥0) (t c : ℝ) :
    let E1 : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
    dualAugLagrangian (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 1))) E1 (c₀ • E1)
      r₀ (t • E1) (c • E1) =
        -t + (max (c - (r₀ : ℝ) * (c₀ - t)) 0 ^ 2 - c ^ 2) / (2 * (r₀ : ℝ)) := by
  intro E1
  have harg : (c • E1 - (r₀ : ℝ) • (c₀ • E1 - t • E1)).toMatrix 0 0 = c - (r₀ : ℝ) * (c₀ - t) := by
    simp only [map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, E1,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; norm_num
  rw [dualAugLagrangian_def, fin_one_id_adj, inner_neg_left, real_inner_smul_right,
    fin_one_E1_inner, mul_one, psdCone_proj_fin_one, harg, norm_smul,
    Real.norm_of_nonneg (le_max_right _ _), fin_one_E1_norm, mul_one, norm_smul, Real.norm_eq_abs,
    fin_one_E1_norm, mul_one, sq_abs, one_div_mul_eq_div]

private lemma fin_one_dualAugDualFun_id (c₀ : ℝ) (r₀ : ℝ≥0) (c t₀ v : ℝ)
    (hv : -t₀ + (max (c - (r₀ : ℝ) * (c₀ - t₀)) 0 ^ 2 - c ^ 2) / (2 * (r₀ : ℝ)) = v)
    (hmin : ∀ t : ℝ, v ≤ -t + (max (c - (r₀ : ℝ) * (c₀ - t)) 0 ^ 2 - c ^ 2) / (2 * (r₀ : ℝ))) :
    let E1 : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
    dualAugDualFun (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 1))) E1 (c₀ • E1)
      r₀ (c • E1) = (v : EReal) := by
  intro E1
  refine le_antisymm ((iInf_le _ (t₀ • E1)).trans_eq ?_) (le_iInf fun w ↦ ?_)
  · rw [fin_one_dualAugLagrangian_id, hv]
  · rw [symmFrobenius_fin_one_eq w, fin_one_dualAugLagrangian_id, EReal.coe_le_coe_iff]
    exact hmin (w.toMatrix 0 0)

/-- **Erratum 5 counterexample (`appendix:ALMs-dual`)**: on the `Fin 1` SDP `(A = id, b = E₁,
C = E₁)` (`E₁ = symmSingle 0 0`), `X = E₁` gives `⨅ y, L_0^print(y, E₁) = -∞` for the printed
Lagrangian `L_0^print(y, X) = ⟪-b, y⟫ + ⟪X, C - A*(y)⟫` (whereas repaired `dualLagrangian` gives
`dualALMNegDualObj`). Starting from `X_0 = 0`, `r_k = 1`, exact ALM iterates `y_1 = 2 E₁`,
`X_1 = E₁` satisfy `SatisfiesDualALMUpdates`, `SatisfiesDualALMStoppingA`, and repaired
`SatisfiesDualALMStoppingB` with `ε_k = δ_k = 0`, while printed `(B'_D)` fails at `k = 0`:
`L_{r_0}(y_1, X_1) - inf_y L_{r_0}(y, X_0) = 1 > 0`. -/
theorem dualALM_printed_lagrangian_and_stopping_counterexample :
    let F := Matrix.SymmFrobenius (Fin 1)
    let E1 : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
    let A : Matrix.SymmFrobenius (Fin 1) →L[ℝ] F := ContinuousLinearMap.id ℝ F
    let b : F := E1; let C : Matrix.SymmFrobenius (Fin 1) := E1
    let printedL0 : F → Matrix.SymmFrobenius (Fin 1) → ℝ :=
      fun y X ↦ inner ℝ (-b) y + inner ℝ X (C - A.adjoint y)
    let r : ℕ → ℝ≥0 := fun _ ↦ 1
    let y : ℕ → F := fun k ↦ if k = 0 then 0 else if k = 1 then (2 : ℝ) • E1 else E1
    let X : ℕ → Matrix.SymmFrobenius (Fin 1) := fun k ↦ if k = 0 then 0 else E1
    let ε : ℕ → ℝ := fun _ ↦ 0; let δ : ℕ → ℝ := fun _ ↦ 0
    Function.Surjective A ∧ (ProperCone.psdCone (Fin 1)).HasPrimalSlater A b ∧
      (ProperCone.psdCone (Fin 1)).HasDualSlater A C ∧ sdpStrongDuality A b C ∧
      E1 ∈ (ProperCone.psdCone (Fin 1)).primalFeasible A b ∧
      (⨅ y' : F, (printedL0 y' E1 : EReal)) = ⊥ ∧
      -(⨅ y' : F, (dualLagrangian A b C y' E1 : EReal)) = dualALMNegDualObj A b C E1 ∧
      SatisfiesDualALMUpdates A C r y X ∧ SatisfiesDualALMStoppingA A b C r y X ε ∧
      SatisfiesDualALMStoppingB A b C r y X δ ∧
      X 0 = 0 ∧ y 1 = (2 : ℝ) • E1 ∧ X 1 = E1 ∧
      (dualAugLagrangian A b C (r 0) (y 1) (X 1) : EReal) - dualAugDualFun A b C (r 0) (X 0) =
        (1 : EReal) ∧
      ((δ 0 ^ 2 * ‖X 1 - X 0‖ ^ 2 / (2 * (r 0 : ℝ)) : ℝ) : EReal) <
        (dualAugLagrangian A b C (r 0) (y 1) (X 1) : EReal) -
          dualAugDualFun A b C (r 0) (X 0) := by
  intro F E1 A b C printedL0 r y X ε δ
  have hE1_psd : E1 ∈ ProperCone.psdCone (Fin 1) :=
    ProperCone.mem_psdCone_iff.mpr fin_one_E1_posDef.posSemidef
  obtain ⟨hSurj, hP_sl, hD_sl, hsd⟩ := by
    simpa only [one_smul] using fin_one_id_slater_sd 1 zero_lt_one
  have hprint_inf : (⨅ y' : F, (printedL0 y' E1 : EReal)) = ⊥ := by
    refine eq_bot_of_forall_lt_coe fun M ↦ ?_; let t : ℝ := (1 - M + 1) / 2
    have hval : printedL0 (t • E1) E1 = 1 - 2 * t := by
      dsimp only [printedL0, b, C]; rw [fin_one_id_adj, inner_neg_left, inner_sub_right,
        real_inner_smul_right, fin_one_E1_inner]; ring
    exact (hval ▸ iInf_le (fun y' : F ↦ (printedL0 y' E1 : EReal)) (t • E1)).trans_lt
      (EReal.coe_lt_coe_iff.2 (by dsimp only [t]; linarith only []))
  have hdual0 : dualAugDualFun A b C 1 0 = ((-3 / 2 : ℝ) : EReal) := by
    rw [show (0 : Matrix.SymmFrobenius (Fin 1)) = (0 : ℝ) • E1 by simp,
      show C = (1 : ℝ) • E1 by simp [C]]
    refine fin_one_dualAugDualFun_id 1 1 0 2 (-3 / 2) (by norm_num) fun t ↦ ?_
    rcases le_total (0 - ((1 : ℝ≥0) : ℝ) * (1 - t)) 0 with ht | ht
    · rw [max_eq_right ht]; norm_num at ht ⊢; linarith only [ht]
    · rw [max_eq_left ht]; norm_num; nlinarith only [sq_nonneg (t - 2)]
  have hdualE1 : dualAugDualFun A b C 1 E1 = (-1 : EReal) := by
    rw [show E1 = (1 : ℝ) • E1 by simp, show C = (1 : ℝ) • E1 by simp [C],
      show (-1 : EReal) = ((-1 : ℝ) : EReal) by norm_num]
    refine fin_one_dualAugDualFun_id 1 1 1 1 (-1) (by norm_num) fun t ↦ ?_
    rcases le_total (1 - ((1 : ℝ≥0) : ℝ) * (1 - t)) 0 with ht | ht
    · rw [max_eq_right ht]; norm_num at ht ⊢; linarith only [ht]
    · rw [max_eq_left ht]; norm_num; nlinarith only [sq_nonneg (t - 1)]
  have hupd : SatisfiesDualALMUpdates A C r y X := fun k ↦ by
    rw [dualALMNextDual_def, fin_one_id_adj, psdCone_proj_fin_one]
    rcases k with _ | k
    · rw [show (X 0 - (r 0 : ℝ) • (C - y 1)).toMatrix 0 0 = 1 by simp [X, y, r, C, E1]; norm_num]
      norm_num [X, E1]
    · rw [show (X (k + 1) - (r (k + 1) : ℝ) • (C - y (k + 2))).toMatrix 0 0 = 1 by
        simp [X, y, r, C, E1]]; norm_num [X, E1]
  have hmin (k : ℕ) : (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) : EReal) =
      dualAugDualFun A b C (r k) (X k) := by
    rcases k with _ | k
    · rw [show r 0 = 1 from rfl, show X 0 = 0 from rfl, hdual0, ← zero_smul ℝ E1,
        show y 1 = (2 : ℝ) • E1 from rfl, show C = (1 : ℝ) • E1 by simp [C],
        fin_one_dualAugLagrangian_id]; norm_num
    · rw [show r (k + 1) = 1 from rfl, show X (k + 1) = E1 by simp [X], hdualE1, ← one_smul ℝ E1,
        show y (k + 2) = (1 : ℝ) • E1 by simp [y], show C = (1 : ℝ) • E1 by simp [C],
        fin_one_dualAugLagrangian_id]; norm_num
  have hgap_print : (dualAugLagrangian A b C (r 0) (y 1) (X 1) : EReal) -
      dualAugDualFun A b C (r 0) (X 0) = (1 : EReal) := by
    rw [show r 0 = 1 from rfl, show X 0 = 0 from rfl, hdual0,
      show X 1 = (1 : ℝ) • E1 by simp [X], show y 1 = (2 : ℝ) • E1 from rfl,
      show C = (1 : ℝ) • E1 by simp [C], fin_one_dualAugLagrangian_id, ← EReal.coe_sub]; norm_num
  exact ⟨hSurj, hP_sl, hD_sl, hsd, ⟨hE1_psd, rfl⟩, hprint_inf,
    neg_iInf_dualLagrangian_eq hE1_psd, hupd,
    ⟨fun _ ↦ le_rfl, summable_zero, fun k ↦ by rw [hmin k]; simp [ε]⟩,
    ⟨fun _ ↦ le_rfl, summable_zero, fun k ↦ by rw [hmin k]; simp [δ]⟩,
    rfl, rfl, rfl, hgap_print, by
      rw [hgap_print]; simp only [δ, zero_pow two_ne_zero, zero_mul, zero_div]
      exact EReal.coe_lt_coe_iff.2 zero_lt_one⟩

/-- **Erratum 6 counterexample (`prop:KKT-residual-dual`(b))**: on the `Fin 1` SDP with
`A = id`, `b = E₁`, `C = 3 E₁`, starting from `X_0 = 3 E₁` with `r_k = 2`, exact ALM produces
`y_1 = 2 E₁`, `X_1 = E₁` (`y_{k+1} = 3 E₁`, `X_{k+1} = E₁` for `k ≥ 1`). Surjectivity, both
Slater conditions, strong duality, and strict complementarity at `(X★, (y★, 0)) = (E₁, (3 E₁, 0))`
all hold, yet at `k = 0`:
`dist(y_1, Ω_P)^2 = 1 > 0 = τ_0 * dist(X_0, {y★}) = τ_0 * dist((X_0, 0), Ω_D)` for every `τ_0`,
while repaired Theorem E.1(b) `dist((y_{k+1}, Z_{k+1}), Ω_D)^2 ≤ 1 * dist(X_k, Ω_P)` holds for all
`k`. -/
theorem theorem4b_printed_dist_counterexample :
    let F := Matrix.SymmFrobenius (Fin 1)
    let E1 : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
    let A : Matrix.SymmFrobenius (Fin 1) →L[ℝ] F := ContinuousLinearMap.id ℝ F
    let b : F := E1; let C : Matrix.SymmFrobenius (Fin 1) := (3 : ℝ) • E1
    let Xstar : Matrix.SymmFrobenius (Fin 1) := E1
    let wbar : WithLp 2 (F × Matrix.SymmFrobenius (Fin 1)) := WithLp.toLp 2 ((3 : ℝ) • E1, 0)
    let r : ℕ → ℝ≥0 := fun _ ↦ 2
    let X : ℕ → Matrix.SymmFrobenius (Fin 1) := fun k ↦ if k = 0 then (3 : ℝ) • E1 else E1
    let y : ℕ → F := fun k ↦ if k = 0 then 0 else if k = 1 then (2 : ℝ) • E1 else (3 : ℝ) • E1
    let ε : ℕ → ℝ := fun _ ↦ 0; let δ : ℕ → ℝ := fun _ ↦ 0
    Function.Surjective A ∧ (ProperCone.psdCone (Fin 1)).HasPrimalSlater A b ∧
      (ProperCone.psdCone (Fin 1)).HasDualSlater A C ∧ sdpStrongDuality A b C ∧
      IsDualStrictComplementarityTuple A b C Xstar wbar ∧
      IsStrictComplementarityTuple A b C Xstar wbar ∧
      primalSolSet A b C = {Xstar} ∧ dualSolSet A b C = {wbar} ∧
      SatisfiesDualALMUpdates A C r y X ∧ SatisfiesDualALMStoppingA A b C r y X ε ∧
      SatisfiesDualALMStoppingB A b C r y X δ ∧
      X 0 = (3 : ℝ) • E1 ∧ y 1 = (2 : ℝ) • E1 ∧ X 1 = E1 ∧
      Metric.infDist (y 1) (primalSolSet A b C) ^ 2 = 1 ∧ Metric.infDist (X 0) {wbar.fst} = 0 ∧
      Metric.infDist (WithLp.toLp 2 (X 0, (0 : Matrix.SymmFrobenius (Fin 1))))
        (dualSolSet A b C) = 0 ∧
      (∀ τ₀ : ℝ, τ₀ * Metric.infDist (X 0) {wbar.fst} <
        Metric.infDist (y 1) (primalSolSet A b C) ^ 2) ∧
      (∀ k, Metric.infDist (WithLp.toLp 2 (y (k + 1), C - A.adjoint (y (k + 1))))
        (dualSolSet A b C) ^ 2 ≤ 1 * Metric.infDist (X k) (primalSolSet A b C)) := by
  intro F E1 A b C Xstar wbar r X y ε δ
  have hE1_psd : E1 ∈ ProperCone.psdCone (Fin 1) :=
    ProperCone.mem_psdCone_iff.mpr fin_one_E1_posDef.posSemidef
  obtain ⟨hSurj, hP_sl, hD_sl, hsd⟩ := fin_one_id_slater_sd 3 (by norm_num)
  have hC_sub : C - A.adjoint ((3 : ℝ) • E1) = 0 := by
    rw [fin_one_id_adj]; change (3 : ℝ) • E1 - (3 : ℝ) • E1 = 0; exact sub_self _
  have hkkt := (ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff (A := A) (b := b)
    (C := C) (X := E1) (y := (3 : ℝ) • E1)).mpr ⟨fin_one_E1_posDef.posSemidef, rfl,
      by rw [hC_sub, map_zero]; exact Matrix.PosSemidef.zero,
      by rw [hC_sub, map_zero, Matrix.mul_zero]⟩
  have hCE1 : inner ℝ C E1 = 3 := by
    rw [show C = (3 : ℝ) • E1 from rfl, real_inner_smul_left, fin_one_E1_inner]; ring
  have hb3 : inner ℝ b ((3 : ℝ) • E1) = 3 := by
    rw [show b = E1 from rfl, real_inner_smul_right, fin_one_E1_inner]; ring
  have hp_val : (ProperCone.psdCone (Fin 1)).primalOptVal A b C = (3 : EReal) := by
    rw [(ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hkkt.1).2, hCE1]; norm_cast
  have hd_val : (ProperCone.psdCone (Fin 1)).dualOptVal A b C = (3 : EReal) := by
    rw [(ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hkkt.2.1).2, hb3]; norm_cast
  have hSC_alg : IsStrictComplementarityTuple A b C Xstar wbar :=
    ⟨hkkt.1, ⟨hkkt.2.1, by rw [fin_one_id_adj]; simp [wbar, C]⟩,
      by simpa [Xstar, wbar] using fin_one_E1_posDef⟩
  have hP_sol : primalSolSet A b C = {Xstar} := by
    ext Z; rw [mem_primalSolSet_iff_val, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hAZ, _⟩ ↦ hAZ, fun hZ ↦ ?_⟩
    subst hZ; refine ⟨hE1_psd, rfl, ?_⟩; rw [hp_val, hCE1]; norm_cast
  have hD_sol : dualSolSet A b C = {wbar} := by
    ext w; rw [mem_dualSolSet_iff_val, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, heq, hval⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have h1 := EReal.coe_injective (hval.symm.trans hd_val)
      have hbw : inner ℝ b w.fst = (w.fst).toMatrix 0 0 := by
        rw [show b = Matrix.SymmFrobenius.symmSingle 0 0 from rfl,
          Matrix.SymmFrobenius.inner_symmSingle_self_left]
      have hfst : w.fst = (3 : ℝ) • E1 := by
        rw [symmFrobenius_fin_one_eq w.fst, show (w.fst).toMatrix 0 0 = 3 from hbw ▸ h1]
      rw [hfst, fin_one_id_adj] at heq
      have hsnd : w.snd = 0 := by
        calc w.snd = C - (3 : ℝ) • E1 := eq_sub_of_add_eq' heq
          _ = 0 := by change (3 : ℝ) • E1 - (3 : ℝ) • E1 = 0; exact sub_self _
      exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
    · subst hw; refine ⟨(ProperCone.psdCone (Fin 1)).zero_mem,
        by rw [fin_one_id_adj]; simp [wbar, C], ?_⟩
      rw [hd_val, show wbar.fst = (3 : ℝ) • E1 from rfl, hb3]; norm_cast
  have hdual3 : dualAugDualFun A b C 2 ((3 : ℝ) • E1) = ((-4 : ℝ) : EReal) := by
    refine fin_one_dualAugDualFun_id 3 2 3 2 (-4) (by norm_num) fun t ↦ ?_
    rcases le_total (3 - ((2 : ℝ≥0) : ℝ) * (3 - t)) 0 with ht | ht
    · rw [max_eq_right ht]; norm_num at ht ⊢; linarith only [ht]
    · rw [max_eq_left ht]; norm_num; nlinarith only [sq_nonneg (t - 2)]
  have hdual1 : dualAugDualFun A b C 2 E1 = ((-3 : ℝ) : EReal) := by
    rw [show E1 = (1 : ℝ) • E1 by simp]
    refine fin_one_dualAugDualFun_id 3 2 1 3 (-3) (by norm_num) fun t ↦ ?_
    rcases le_total (1 - ((2 : ℝ≥0) : ℝ) * (3 - t)) 0 with ht | ht
    · rw [max_eq_right ht]; norm_num at ht ⊢; linarith only [ht]
    · rw [max_eq_left ht]; norm_num; nlinarith only [sq_nonneg (t - 3)]
  have hupd : SatisfiesDualALMUpdates A C r y X := fun k ↦ by
    rw [dualALMNextDual_def, fin_one_id_adj, psdCone_proj_fin_one]
    rcases k with _ | k
    · rw [show (X 0 - (r 0 : ℝ) • (C - y 1)).toMatrix 0 0 = 1 by simp [X, y, r, C, E1]; norm_num]
      norm_num [X, E1]
    · rw [show (X (k + 1) - (r (k + 1) : ℝ) • (C - y (k + 2))).toMatrix 0 0 = 1 by
        simp [X, y, r, C, E1]]; norm_num [X, E1]
  have hmin (k : ℕ) : (dualAugLagrangian A b C (r k) (y (k + 1)) (X k) : EReal) =
      dualAugDualFun A b C (r k) (X k) := by
    rcases k with _ | k
    · rw [show r 0 = 2 from rfl, show X 0 = (3 : ℝ) • E1 from rfl, hdual3,
        show y 1 = (2 : ℝ) • E1 from rfl, fin_one_dualAugLagrangian_id]; norm_num
    · rw [show r (k + 1) = 2 from rfl, show X (k + 1) = E1 by simp [X], hdual1, ← one_smul ℝ E1,
        show y (k + 2) = (3 : ℝ) • E1 by simp [y], fin_one_dualAugLagrangian_id]; norm_num
  have hdist_y1 : Metric.infDist (y 1) (primalSolSet A b C) ^ 2 = 1 := by
    rw [hP_sol, Metric.infDist_singleton, dist_eq_norm,
      show y 1 - Xstar = E1 by change (2 : ℝ) • E1 - E1 = E1; module, fin_one_E1_norm, one_pow]
  have hdist_X0 : Metric.infDist (X 0) {wbar.fst} = 0 := by
    rw [Metric.infDist_singleton, show X 0 = wbar.fst from rfl, dist_self]
  have hdist_w0 : Metric.infDist (WithLp.toLp 2 (X 0, (0 : Matrix.SymmFrobenius (Fin 1))))
      (dualSolSet A b C) = 0 := by
    rw [hD_sol, Metric.infDist_singleton,
      show WithLp.toLp 2 (X 0, (0 : Matrix.SymmFrobenius (Fin 1))) = wbar from rfl, dist_self]
  have hrep (k : ℕ) : Metric.infDist (WithLp.toLp 2 (y (k + 1), C - A.adjoint (y (k + 1))))
      (dualSolSet A b C) ^ 2 ≤ 1 * Metric.infDist (X k) (primalSolSet A b C) := by
    rw [hD_sol, hP_sol, Metric.infDist_singleton, Metric.infDist_singleton, dist_eq_norm,
      dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
    rcases k with _ | k
    · have hfst : (WithLp.toLp 2 (y 1, C - A.adjoint (y 1)) - wbar).fst = -E1 := by
        change (2 : ℝ) • E1 - (3 : ℝ) • E1 = -E1; module
      have hsnd : (WithLp.toLp 2 (y 1, C - A.adjoint (y 1)) - wbar).snd = E1 := by
        change C - A.adjoint ((2 : ℝ) • E1) - 0 = E1
        rw [fin_one_id_adj]; change (3 : ℝ) • E1 - (2 : ℝ) • E1 - 0 = E1; module
      have hX0_diff : X 0 - Xstar = (2 : ℝ) • E1 := by
        change (3 : ℝ) • E1 - E1 = (2 : ℝ) • E1; module
      change ‖(WithLp.toLp 2 (y 1, C - A.adjoint (y 1)) - wbar).fst‖ ^ 2 +
          ‖(WithLp.toLp 2 (y 1, C - A.adjoint (y 1)) - wbar).snd‖ ^ 2 ≤ 1 * ‖X 0 - Xstar‖
      rw [hfst, hsnd, hX0_diff, norm_neg, norm_smul, Real.norm_of_nonneg zero_le_two,
        fin_one_E1_norm]; norm_num
    · have hweq : WithLp.toLp 2 (y (k + 2), C - A.adjoint (y (k + 2))) = wbar :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp [y, wbar])
          (by rw [fin_one_id_adj]; simp [y, wbar, C]))
      have hXeq : X (k + 1) = Xstar := by simp [X, Xstar]
      simp [hweq, hXeq]
  exact ⟨hSurj, hP_sl, hD_sl, hsd,
    (isDualStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd).mpr hSC_alg, hSC_alg,
    hP_sol, hD_sol, hupd, ⟨fun _ ↦ le_rfl, summable_zero, fun k ↦ by rw [hmin k]; simp [ε]⟩,
    ⟨fun _ ↦ le_rfl, summable_zero, fun k ↦ by rw [hmin k]; simp [δ]⟩, rfl, rfl, rfl, hdist_y1,
    hdist_X0, hdist_w0, fun τ₀ ↦ by rw [hdist_y1, hdist_X0, mul_zero]; exact zero_lt_one, hrep⟩

end Counterexamples

end Papers.arxiv_2410_22683
