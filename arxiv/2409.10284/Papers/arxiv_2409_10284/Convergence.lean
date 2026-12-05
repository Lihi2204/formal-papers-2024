module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ting Du, Xianliang Xu, Wang Kong, Ye Li, and Zhongyi Huang, "Physics-Informed Tailored Finite
Point Operator Network for Parametric Interface Problems", arXiv:2409.10284 (2024-09-16),
https://arxiv.org/abs/2409.10284. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2409_10284.LocalBasis
public import Papers.arxiv_2409_10284.Stability

/-!
# Convergence Error Estimates for 1D PI-TFPONet (Theorems 1 and 2)

Formalizes the repaired a priori broken-$H^2$ and $\varepsilon$-uniform broken-$\varepsilon$-norm
convergence estimates for 1D PI-TFPONet (Theorems 1 and 2 of `anonymous-submission-latex-2025.tex`,
Eqs. `\eqref{eq4-1}` and `\eqref{eq4-5}`), connecting the Airy/exponential local basis
reconstruction (`LocalBasis.lean`) to the cellwise stability estimates (`Stability.lean`).

## Main declarations

* **Singular-perturbation physics-informed losses**: `singularLossC`, `singularLossJ`.
* **Repaired Theorem 1 (`\eqref{eq4-1}`)**: `convergence_pi_tfponet_1d`,
  `convergence_pi_tfponet_1d_zero_loss`, `convergence_pi_tfponet_1d_reconstructed`.
* **Repaired Theorem 2 (`\eqref{eq4-5}`)**: `uniform_convergence_pi_tfponet_1d`,
  `uniform_convergence_pi_tfponet_1d_zero_loss`.

Addresses the missing regularity/positivity hypotheses and the unscaled flux jump in
`\eqref{eq4-5}` documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2409_10284

/-! ### Singular-Perturbation Physics-Informed Losses -/

section SingularLosses

/-- Singular-perturbation continuity loss `ℒ_{C,ε}` over non-interface interior nodes `XC`,
penalizing `[u]` and `[ε u']`. -/
def singularLossC {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1)))
    (eps : ℝ) (u : BrokenH2 x) : ℝ :=
  ∑ i ∈ XC, (interiorJump hx u i ^ 2 + (eps * interiorDerivJump hx u i) ^ 2)

theorem singularLossC_def {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1)))
    (eps : ℝ) (u : BrokenH2 x) :
    singularLossC hx XC eps u =
      ∑ i ∈ XC, (interiorJump hx u i ^ 2 + (eps * interiorDerivJump hx u i) ^ 2) := rfl

theorem singularLossC_nonneg {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1)))
    (eps : ℝ) (u : BrokenH2 x) : 0 ≤ singularLossC hx XC eps u :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp] theorem singularLossC_one {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1)))
    (u : BrokenH2 x) :
    singularLossC hx XC 1 u = lossC hx XC u := by
  simp [singularLossC_def, lossC_def]

@[simp] theorem singularLossC_zero_sol {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1))) (eps : ℝ) :
    singularLossC hx XC eps (0 : BrokenH2 x) = 0 := by
  simp [singularLossC_def]

/-- For `0 ≤ eps ≤ 1`, `singularLossC hx XC eps u ≤ lossC hx XC u`. -/
theorem singularLossC_le_lossC {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1)))
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (u : BrokenH2 x) :
    singularLossC hx XC eps u ≤ lossC hx XC u := by
  rw [singularLossC_def, lossC_def]
  refine Finset.sum_le_sum fun i _ ↦ add_le_add le_rfl ?_
  rw [mul_pow]
  have hsq : eps ^ 2 ≤ 1 := by nlinarith
  exact mul_le_of_le_one_left (sq_nonneg _) hsq

/-- `singularLossC` vanishes if and only if `[u]` and `[ε u']` vanish at every `i ∈ XC`. -/
theorem singularLossC_eq_zero_iff {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (XC : Finset (Fin (M - 1)))
    (eps : ℝ) (u : BrokenH2 x) :
    singularLossC hx XC eps u = 0 ↔
      ∀ i ∈ XC, interiorJump hx u i = 0 ∧ eps * interiorDerivJump hx u i = 0 := by
  rw [singularLossC_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine forall₂_congr fun i _ ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- Singular-perturbation interface jump loss `ℒ_{J,ε}` over interface nodes `Γ`, penalizing
`[u] - g_D` and `[ε u'] - g_N` in accordance with Eq. `\eqref{eq4-4}`. -/
def singularLossJ {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (Γ : Finset (Fin (M - 1)))
    (eps : ℝ) (gD gN : ℝ → ℝ) (u : BrokenH2 x) : ℝ :=
  (∑ i ∈ Γ, (interiorJump hx u i - gD (interiorNode x i)) ^ 2) +
    (∑ i ∈ Γ, (eps * interiorDerivJump hx u i - gN (interiorNode x i)) ^ 2)

theorem singularLossJ_def {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (Γ : Finset (Fin (M - 1)))
    (eps : ℝ) (gD gN : ℝ → ℝ) (u : BrokenH2 x) :
    singularLossJ hx Γ eps gD gN u =
      (∑ i ∈ Γ, (interiorJump hx u i - gD (interiorNode x i)) ^ 2) +
        (∑ i ∈ Γ, (eps * interiorDerivJump hx u i - gN (interiorNode x i)) ^ 2) := rfl

theorem singularLossJ_nonneg {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (Γ : Finset (Fin (M - 1)))
    (eps : ℝ) (gD gN : ℝ → ℝ) (u : BrokenH2 x) : 0 ≤ singularLossJ hx Γ eps gD gN u :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] theorem singularLossJ_one {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (Γ : Finset (Fin (M - 1)))
    (gD gN : ℝ → ℝ) (u : BrokenH2 x) :
    singularLossJ hx Γ 1 gD gN u = lossJ hx Γ gD gN u := by
  simp [singularLossJ_def, lossJ_def]

/-- `singularLossJ` vanishes if and only if `[u] = g_D` and `[ε u'] = g_N` at every `i ∈ Γ`. -/
theorem singularLossJ_eq_zero_iff {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (Γ : Finset (Fin (M - 1)))
    (eps : ℝ) (gD gN : ℝ → ℝ) (u : BrokenH2 x) :
    singularLossJ hx Γ eps gD gN u = 0 ↔
      ∀ i ∈ Γ, interiorJump hx u i = gD (interiorNode x i) ∧
        eps * interiorDerivJump hx u i = gN (interiorNode x i) := by
  rw [singularLossJ_def, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2 i hi⟩,
    fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩⟩

end SingularLosses

/-! ### Error Equation, Residual Bounds, and Loss Decomposition -/

section ErrorAnalysis

private lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private lemma value_sub_ae {M : ℕ} {x : Fin (M + 1) → ℝ} (u v : BrokenH2 x) (j : Fin M) :
    (TauCeti.Wkp.value 2 (u j - v j) : ℝ → ℝ) =ᵐ[volume.restrict (cellInterval x j : Set ℝ)]
      fun t ↦ TauCeti.Wkp.value 2 (u j) t - TauCeti.Wkp.value 2 (v j) t := by
  rw [← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
  exact Lp.coeFn_sub (TauCeti.Wkp.value 2 (u j)) (TauCeti.Wkp.value 2 (v j))

private lemma iteratedGradient_one_sub_ae {M : ℕ} {x : Fin (M + 1) → ℝ}
    (u v : BrokenH2 x) (j : Fin M) :
    (fun t ↦ TauCeti.Wkp.iteratedGradient 1 (u j - v j) t 1) =ᵐ[
      volume.restrict (cellInterval x j : Set ℝ)]
      fun t ↦ TauCeti.Wkp.iteratedGradient 1 (u j) t 1 -
        TauCeti.Wkp.iteratedGradient 1 (v j) t 1 := by
  filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.iteratedGradient 1 (u j))
    (TauCeti.Wkp.iteratedGradient 1 (v j))] with t ht
  have hlin : TauCeti.Wkp.iteratedGradient 1 (u j - v j) =
      TauCeti.Wkp.iteratedGradient 1 (u j) - TauCeti.Wkp.iteratedGradient 1 (v j) := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply, map_sub,
      TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradientL_apply]
  rw [hlin, ht, Pi.sub_apply, sub_apply]

/-- Subtracting `-eps * uExact'' + c * uExact = f` from `-eps * uApprox'' + c_h * uApprox = f`
yields the error equation `-eps * (uApprox - uExact)'' + c_h * (uApprox - uExact) =
(c - c_h) * uExact` (`\eqref{eq4-2}`). -/
private lemma error_ode_1d {M : ℕ} {x : Fin (M + 1) → ℝ} {eps : ℝ} {c f : ℝ → ℝ}
    {uExact uApprox : BrokenH2 x}
    (hpdeExact : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1 +
        c t * TauCeti.Wkp.value 2 (uExact j) t = f t)
    (hpdeApprox : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1 +
        cellLinearCoeff x (fun _ ↦ c) j t * TauCeti.Wkp.value 2 (uApprox j) t = f t) :
    ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 ((uApprox - uExact) j) t 1 +
        cellLinearCoeff x (fun _ ↦ c) j t * TauCeti.Wkp.value 2 ((uApprox - uExact) j) t =
      (c t - cellLinearCoeff x (fun _ ↦ c) j t) * TauCeti.Wkp.value 2 (uExact j) t := by
  intro j
  simp only [Pi.sub_apply]
  filter_upwards [hpdeExact j, hpdeApprox j, value_sub_ae uApprox uExact j,
    iteratedGradient_one_sub_ae uApprox uExact j] with t hE hA hv hg
  rw [hv, hg]
  linear_combination hA - hE

/-- Piecewise-linear interpolant `c_h` extended to `ℝ` via closed-cell lookup. -/
private def piecewiseLinearCoeff {M : ℕ} (x : Fin (M + 1) → ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ j : Fin M, t ∈ Set.Icc (x j.castSucc) (x j.succ) then
    cellLinearCoeff x (fun _ ↦ c) h.choose t
  else c t

private lemma piecewiseLinearCoeff_eq_on_cell {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (c : ℝ → ℝ) (j : Fin M)
    {t : ℝ} (ht : t ∈ Set.Icc (x j.castSucc) (x j.succ)) :
    piecewiseLinearCoeff x c t = cellLinearCoeff x (fun _ ↦ c) j t := by
  classical
  have hex : ∃ k : Fin M, t ∈ Set.Icc (x k.castSucc) (x k.succ) := ⟨j, ht⟩
  dsimp only [piecewiseLinearCoeff]
  simp only [hex, ↓reduceDIte]
  set k := hex.choose
  have hk : t ∈ Set.Icc (x k.castSucc) (x k.succ) := hex.choose_spec
  by_cases hjk : k = j
  · subst hjk; rfl
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle_node : x k.succ ≤ x j.castSucc :=
        hx.isIntervalSubdivision.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
      have hteq : t = x j.castSucc := le_antisymm (hk.2.trans hle_node) ht.1
      have hteq' : t = x k.succ := le_antisymm hk.2 (hle_node.trans ht.1)
      have hx_eq : x k.succ = x j.castSucc := hteq'.symm.trans hteq
      rw [hteq', cellLinearCoeff_right hx, hx_eq, cellLinearCoeff_left]
    · have hle_node : x j.succ ≤ x k.castSucc :=
        hx.isIntervalSubdivision.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hgt))
      have hteq : t = x k.castSucc := le_antisymm (ht.2.trans hle_node) hk.1
      have hteq' : t = x j.succ := le_antisymm ht.2 (hle_node.trans hk.1)
      have hx_eq : x j.succ = x k.castSucc := hteq'.symm.trans hteq
      rw [hteq', cellLinearCoeff_right hx, hx_eq, cellLinearCoeff_left]

private lemma continuousOn_piecewiseLinearCoeff {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M) (c : ℝ → ℝ) :
    ContinuousOn (piecewiseLinearCoeff x c) (Set.Icc a b) := by
  have hclosed : ∀ (S : Finset (Fin M)),
      IsClosed (⋃ j ∈ S, Set.Icc (x j.castSucc) (x j.succ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S _ ih =>
      rw [Finset.set_biUnion_insert]
      exact isClosed_Icc.union ih
  have hfin : ∀ (S : Finset (Fin M)),
      ContinuousOn (piecewiseLinearCoeff x c)
        (⋃ j ∈ S, Set.Icc (x j.castSucc) (x j.succ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (((continuous_cellLinearCoeff x (fun _ ↦ c) a).continuousOn).congr
        fun _ ht ↦ piecewiseLinearCoeff_eq_on_cell hx c a ht).union_of_isClosed ih
        isClosed_Icc (hclosed S)
  have hcover : (⋃ j ∈ (Finset.univ : Finset (Fin M)), Set.Icc (x j.castSucc) (x j.succ)) =
      Set.Icc a b := by
    rw [← hx.isIntervalSubdivision.iUnion_Icc_castSucc_succ hM]
    ext t; simp
  rw [← hcover]
  exact hfin Finset.univ

private lemma piecewiseLinearCoeff_bounds {M : ℕ} {a b c₀ cMax : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M) {c : ℝ → ℝ}
    (hc_lb : ∀ t ∈ Set.Icc a b, c₀ ≤ c t) (hc_ub : ∀ t ∈ Set.Icc a b, c t ≤ cMax) :
    ∀ t ∈ Set.Icc a b, c₀ ≤ piecewiseLinearCoeff x c t ∧ piecewiseLinearCoeff x c t ≤ cMax := by
  intro t ht
  have ht_union : t ∈ ⋃ i : Fin M, Set.Icc (x i.castSucc) (x i.succ) := by
    rwa [hx.isIntervalSubdivision.iUnion_Icc_castSucc_succ hM]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht_union
  rw [piecewiseLinearCoeff_eq_on_cell hx c j hj]
  have hsub := cellIcc_subset_Icc hx j
  exact cellLinearCoeff_bounds (hx.apply_castSucc_lt_succ j)
    ⟨hc_lb _ (hsub (Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le)),
      hc_ub _ (hsub (Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le))⟩
    ⟨hc_lb _ (hsub (Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le)),
      hc_ub _ (hsub (Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le))⟩ t hj

/-- Disjoint-cell truncation residual `R_h(t) = (c(t) - c_h(t)) uExact(t)` defined on open cells
`(x_j, x_{j+1})`. -/
private def truncationResidual {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (c : ℝ → ℝ) (uExact : BrokenH2 x)
    (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ j : Fin M, t ∈ (cellInterval x j : Set ℝ) then
    (c t - cellLinearCoeff x (fun _ ↦ c) h.choose t) * cellRep hx uExact h.choose t
  else 0

private lemma truncationResidual_eq_on_cellInterval {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (c : ℝ → ℝ) (uExact : BrokenH2 x) (j : Fin M)
    {t : ℝ} (ht : t ∈ (cellInterval x j : Set ℝ)) :
    truncationResidual hx c uExact t =
      (c t - cellLinearCoeff x (fun _ ↦ c) j t) * cellRep hx uExact j t := by
  classical
  have hex : ∃ k : Fin M, t ∈ (cellInterval x k : Set ℝ) := ⟨j, ht⟩
  dsimp only [truncationResidual]
  simp only [hex, ↓reduceDIte]
  have hjk : hex.choose = j := by
    by_contra hne
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_cellInterval hx (Set.mem_univ hex.choose) (Set.mem_univ j) hne)
      hex.choose_spec ht
  rw [hjk]

private lemma truncationResidual_ae_eq_on_Ioc {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (c : ℝ → ℝ) (uExact : BrokenH2 x) (j : Fin M) :
    truncationResidual hx c uExact =ᵐ[volume.restrict (Set.Ioc (x j.castSucc) (x j.succ))]
      fun t ↦ (c t - cellLinearCoeff x (fun _ ↦ c) j t) * cellRep hx uExact j t := by
  rw [← restrict_Ioo_eq_restrict_Ioc, ← coe_cellInterval]
  filter_upwards [ae_restrict_mem (by rw [coe_cellInterval]; exact measurableSet_Ioo)] with t ht
  exact truncationResidual_eq_on_cellInterval hx c uExact j ht

private lemma intervalIntegrable_truncationResidual {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {c : ℝ → ℝ}
    (hcCont : ContinuousOn c (Set.Icc a b)) (uExact : BrokenH2 x) (j : Fin M) :
    IntervalIntegrable (truncationResidual hx c uExact) volume (x j.castSucc) (x j.succ) ∧
    IntervalIntegrable (fun t ↦ truncationResidual hx c uExact t ^ 2)
      volume (x j.castSucc) (x j.succ) := by
  have hlt := hx.apply_castSucc_lt_succ j
  have hsub := cellIcc_subset_Icc hx j
  let g : ℝ → ℝ := fun t ↦ (c t - cellLinearCoeff x (fun _ ↦ c) j t) * cellRep hx uExact j t
  have hgCont : ContinuousOn g (Set.Icc (x j.castSucc) (x j.succ)) :=
    ((hcCont.mono hsub).sub (continuous_cellLinearCoeff x (fun _ ↦ c) j).continuousOn).mul
      (continuous_cellRep hx uExact j).continuousOn
  have hgInt : IntervalIntegrable g volume (x j.castSucc) (x j.succ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]; exact hgCont.integrableOn_Icc
  have hg2Int : IntervalIntegrable (fun t ↦ g t ^ 2) volume (x j.castSucc) (x j.succ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
    exact (hgCont.pow 2).integrableOn_Icc
  have hae' : g =ᵐ[volume.restrict (Ι (x j.castSucc) (x j.succ))]
      truncationResidual hx c uExact := by
    rw [Set.uIoc_of_le hlt.le]
    exact (truncationResidual_ae_eq_on_Ioc hx c uExact j).symm
  refine ⟨hgInt.congr_ae hae', hg2Int.congr_ae ?_⟩
  filter_upwards [hae'] with t ht
  rw [ht]

/-- Quadratic piecewise-linear truncation residual bound `‖R_h‖_{L^2}^2 ≤
((K₂ / 8) h^2)^2 ‖uExact‖_{0,*}^2`. -/
private lemma truncationResidual_sq_le {M : ℕ} {a b K₂ : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    {c : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b)) (hK₂ : 0 ≤ K₂)
    (hcCell : ∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      ContDiffAt ℝ 2 c t ∧ |deriv (deriv c) t| ≤ K₂)
    (uExact : BrokenH2 x) :
    (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), truncationResidual hx c uExact t ^ 2) ≤
      ((K₂ / 8) * meshSize hM x ^ 2) ^ 2 * brokenL2NormSq uExact := by
  rw [brokenL2NormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlt := hx.apply_castSucc_lt_succ j
  have hsub := cellIcc_subset_Icc hx j
  have hw_le := cellWidth_le_meshSize hM x j
  have hw_nn := (cellWidth_pos hx j).le
  have hmesh_nn := (meshSize_pos hM hx).le
  have hdiff_bd : ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      |c t - cellLinearCoeff x (fun _ ↦ c) j t| ≤ (K₂ / 8) * meshSize hM x ^ 2 := by
    intro t ht
    have hlin := abs_sub_endpointLinearInterp_le hlt (hcCont.mono hsub)
      (fun s hs ↦
        let hcs := hcCell j s (Set.Ioo_subset_Icc_self hs)
        ⟨hcs.1.differentiableAt (by norm_num),
          ((hcs.1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
            (differentiableAt_const (1 : ℝ)),
          hcs.2⟩) t ht
    have hw_sq : cellWidth x j ^ 2 ≤ meshSize hM x ^ 2 := pow_le_pow_left₀ hw_nn hw_le 2
    exact hlin.trans (mul_le_mul_of_nonneg_left hw_sq (by positivity))
  have hsq_bd : ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      (c t - cellLinearCoeff x (fun _ ↦ c) j t) ^ 2 ≤ ((K₂ / 8) * meshSize hM x ^ 2) ^ 2 := by
    intro t ht
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_bd t ht) 2
  have hrew : ∫ t in (x j.castSucc)..(x j.succ), truncationResidual hx c uExact t ^ 2 =
      ∫ t in (x j.castSucc)..(x j.succ),
        (c t - cellLinearCoeff x (fun _ ↦ c) j t) ^ 2 * cellRep hx uExact j t ^ 2 := by
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
    refine integral_congr_ae ?_
    filter_upwards [truncationResidual_ae_eq_on_Ioc hx c uExact j] with t ht
    rw [ht, mul_pow]
  rw [hrew, ← cellRep_sq_eq_value_sq hx uExact j, ← intervalIntegral.integral_const_mul]
  have hc_sub_cont : ContinuousOn (fun t ↦ (c t - cellLinearCoeff x (fun _ ↦ c) j t) ^ 2)
      (Set.Icc (x j.castSucc) (x j.succ)) :=
    ((hcCont.mono hsub).sub (continuous_cellLinearCoeff x (fun _ ↦ c) j).continuousOn).pow 2
  have hi1 : IntervalIntegrable
      (fun t ↦ (c t - cellLinearCoeff x (fun _ ↦ c) j t) ^ 2 * cellRep hx uExact j t ^ 2)
      volume (x j.castSucc) (x j.succ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
    exact (hc_sub_cont.mul ((continuous_cellRep hx uExact j).pow 2).continuousOn).integrableOn_Icc
  refine intervalIntegral.integral_mono_on hlt.le hi1
    (((continuous_cellRep hx uExact j).pow 2).const_mul (((K₂ / 8) * meshSize hM x ^ 2) ^ 2)
      |>.intervalIntegrable _ _)
    fun t ht ↦ mul_le_mul_of_nonneg_right (hsq_bd t ht) (sq_nonneg _)

/-- Bounding the squared jumps and boundary traces of `e = uApprox - uExact` by the
singular-perturbation physics-informed loss `singularLossC + lossB + singularLossJ`. -/
private lemma error_singular_jumps_bdy_le_loss {M : ℕ} {a b eps : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC Γ : Finset (Fin (M - 1))) (hpart : ∀ i : Fin (M - 1), i ∈ XC ∨ i ∈ Γ)
    {gD gN : ℝ → ℝ} {uExact uApprox : BrokenH2 x}
    (hjmpXC : ∀ i ∈ XC, interiorJump hx uExact i = 0 ∧ eps * interiorDerivJump hx uExact i = 0)
    (hjmpΓ : ∀ i ∈ Γ, interiorJump hx uExact i = gD (interiorNode x i) ∧
      eps * interiorDerivJump hx uExact i = gN (interiorNode x i))
    (hL : leftBdyTrace hx hM uExact = 0) (hR : rightBdyTrace hx hM uExact = 0) :
    (∑ i : Fin (M - 1),
        (interiorJump hx (uApprox - uExact) i ^ 2 +
          (eps * interiorDerivJump hx (uApprox - uExact) i) ^ 2)) +
      leftBdyTrace hx hM (uApprox - uExact) ^ 2 + rightBdyTrace hx hM (uApprox - uExact) ^ 2 ≤
      singularLossC hx XC eps uApprox + lossB hx hM uApprox +
        singularLossJ hx Γ eps gD gN uApprox := by
  let e : BrokenH2 x := uApprox - uExact
  have hbdy : leftBdyTrace hx hM e ^ 2 + rightBdyTrace hx hM e ^ 2 = lossB hx hM uApprox := by
    dsimp only [e]
    rw [leftBdyTrace_sub, rightBdyTrace_sub, hL, hR, sub_zero, sub_zero, lossB_def]
  have hterm : ∀ i : Fin (M - 1),
      interiorJump hx e i ^ 2 + (eps * interiorDerivJump hx e i) ^ 2 ≤
        (if i ∈ XC then interiorJump hx uApprox i ^ 2 + (eps * interiorDerivJump hx uApprox i) ^ 2
          else 0) +
        (if i ∈ Γ then (interiorJump hx uApprox i - gD (interiorNode x i)) ^ 2 +
          (eps * interiorDerivJump hx uApprox i - gN (interiorNode x i)) ^ 2 else 0) := by
    intro i
    dsimp only [e]
    rw [interiorJump_sub, interiorDerivJump_sub, mul_sub]
    rcases hpart i with hiC | hiG
    · rw [(hjmpXC i hiC).1, (hjmpXC i hiC).2, sub_zero, sub_zero]
      simp only [hiC, ↓reduceIte]
      have hnonneg : 0 ≤ if i ∈ Γ then
          (interiorJump hx uApprox i - gD (interiorNode x i)) ^ 2 +
          (eps * interiorDerivJump hx uApprox i - gN (interiorNode x i)) ^ 2 else 0 := by
        split_ifs <;> positivity
      linarith
    · rw [(hjmpΓ i hiG).1, (hjmpΓ i hiG).2]
      simp only [hiG, ↓reduceIte]
      have hnonneg : 0 ≤ if i ∈ XC then
          interiorJump hx uApprox i ^ 2 + (eps * interiorDerivJump hx uApprox i) ^ 2 else 0 := by
        split_ifs <;> positivity
      linarith
  have hsum : ∑ i : Fin (M - 1),
        (interiorJump hx e i ^ 2 + (eps * interiorDerivJump hx e i) ^ 2) ≤
      singularLossC hx XC eps uApprox + singularLossJ hx Γ eps gD gN uApprox := by
    calc ∑ i : Fin (M - 1),
          (interiorJump hx e i ^ 2 + (eps * interiorDerivJump hx e i) ^ 2)
        ≤ ∑ i : Fin (M - 1),
            ((if i ∈ XC then
                interiorJump hx uApprox i ^ 2 + (eps * interiorDerivJump hx uApprox i) ^ 2
              else 0) +
              (if i ∈ Γ then
                (interiorJump hx uApprox i - gD (interiorNode x i)) ^ 2 +
                  (eps * interiorDerivJump hx uApprox i - gN (interiorNode x i)) ^ 2 else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin (M - 1), if i ∈ XC then
            interiorJump hx uApprox i ^ 2 + (eps * interiorDerivJump hx uApprox i) ^ 2 else 0) +
          (∑ i : Fin (M - 1), if i ∈ Γ then
            (interiorJump hx uApprox i - gD (interiorNode x i)) ^ 2 +
              (eps * interiorDerivJump hx uApprox i - gN (interiorNode x i)) ^ 2 else 0) :=
          Finset.sum_add_distrib
      _ = singularLossC hx XC eps uApprox + singularLossJ hx Γ eps gD gN uApprox := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            singularLossC_def, singularLossJ_def, Finset.sum_add_distrib,
            Finset.sum_add_distrib, add_assoc]
  linarith

/-- Bounding the squared exact interface jump data by `M * (‖gD‖_{∞,Γ}^2 + ‖gN‖_{∞,Γ}^2)`. -/
private lemma jump_data_sq_le_interfaceSupNorm {M : ℕ} (x : Fin (M + 1) → ℝ)
    (XC Γ : Finset (Fin (M - 1))) (hpart : ∀ i : Fin (M - 1), i ∈ XC ∨ i ∈ Γ)
    {gD gN : ℝ → ℝ} {aExact bExact : Fin (M - 1) → ℝ}
    (haXC : ∀ i ∈ XC, aExact i = 0 ∧ bExact i = 0)
    (haΓ : ∀ i ∈ Γ, aExact i = gD (interiorNode x i) ∧ bExact i = gN (interiorNode x i)) :
    (∑ i : Fin (M - 1), (aExact i ^ 2 + bExact i ^ 2)) ≤
      (M : ℝ) * (interfaceSupNorm x Γ gD ^ 2 + interfaceSupNorm x Γ gN ^ 2) := by
  have hterm : ∀ i : Fin (M - 1),
      aExact i ^ 2 + bExact i ^ 2 ≤ interfaceSupNorm x Γ gD ^ 2 + interfaceSupNorm x Γ gN ^ 2 := by
    intro i
    rcases hpart i with hiC | hiG
    · rw [(haXC i hiC).1, (haXC i hiC).2]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
    · rw [(haΓ i hiG).1, (haΓ i hiG).2]
      have hd : gD (interiorNode x i) ^ 2 ≤ interfaceSupNorm x Γ gD ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_interfaceSupNorm gD hiG) 2
      have hn : gN (interiorNode x i) ^ 2 ≤ interfaceSupNorm x Γ gN ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_interfaceSupNorm gN hiG) 2
      linarith
  calc ∑ i : Fin (M - 1), (aExact i ^ 2 + bExact i ^ 2)
      ≤ ∑ _i : Fin (M - 1), (interfaceSupNorm x Γ gD ^ 2 + interfaceSupNorm x Γ gN ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((M - 1 : ℕ) : ℝ) * (interfaceSupNorm x Γ gD ^ 2 + interfaceSupNorm x Γ gN ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (interfaceSupNorm x Γ gD ^ 2 + interfaceSupNorm x Γ gN ^ 2) := by
        have hm1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        exact mul_le_mul_of_nonneg_right hm1 (by positivity)

private lemma intervalIntegrable_cell_of_continuousOn {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {f : ℝ → ℝ}
    (hfCont : ContinuousOn f (Set.Icc a b)) :
    (∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ)) ∧
    (∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ)) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hx.apply_castSucc_lt_succ j).le]
    exact (hfCont.mono (cellIcc_subset_Icc hx j)).integrableOn_Icc
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hx.apply_castSucc_lt_succ j).le]
    exact ((hfCont.mono (cellIcc_subset_Icc hx j)).pow 2).integrableOn_Icc

end ErrorAnalysis

/-! ### Repaired Theorems 1 and 2 (`\eqref{eq4-1}` and `\eqref{eq4-5}`) -/

section ConvergenceTheorems

/-- **Repaired Theorem 1 (`anonymous-submission-latex-2025.tex:325-334`, Eq. `\eqref{eq4-1}`):
Broken-$H^2$ Error Estimate for 1D PI-TFPONet.**
On a strict interval subdivision `x : Fin (M + 1) → ℝ` of `[a, b]` (`0 < M`) partitioned at interior
nodes into continuity nodes `XC` and interface nodes `Γ` (`∀ i, i ∈ XC ∨ i ∈ Γ`), assume
`0 ≤ c(t) ≤ cMax` on `[a, b]` and `c` is cellwise `C^2` with `|c''(t)| ≤ K₂`.
Then there exists `C > 0` (independent of `f`, `gD`, `gN`, `uExact`, and `uApprox`) such that for
every exact interface solution `uExact : BrokenH2 x` of `-u'' + c u = f` and every piecewise local
basis solution `uApprox : BrokenH2 x` of `-u'' + c_h u = f`,
`brokenH2Norm (uApprox - uExact) ≤ C * h^2 * (‖f‖_{L^2} + ‖gD‖_{∞,Γ} + ‖gN‖_{∞,Γ}) +
  C * √(ℒ_C(uApprox) + ℒ_B(uApprox) + ℒ_J(uApprox))`. -/
theorem convergence_pi_tfponet_1d {M : ℕ} {a b cMax K₂ : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC Γ : Finset (Fin (M - 1))) (hpart : ∀ i : Fin (M - 1), i ∈ XC ∨ i ∈ Γ)
    {c : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hc_nn : ∀ t ∈ Set.Icc a b, 0 ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    (hK₂ : 0 ≤ K₂)
    (hcCell : ∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      ContDiffAt ℝ 2 c t ∧ |deriv (deriv c) t| ≤ K₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f gD gN : ℝ → ℝ) (_hfCont : ContinuousOn f (Set.Icc a b))
        (uExact uApprox : BrokenH2 x),
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -(TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1) +
            c t * TauCeti.Wkp.value 2 (uExact j) t = f t) →
        (∀ i ∈ XC, interiorJump hx uExact i = 0 ∧ interiorDerivJump hx uExact i = 0) →
        (∀ i ∈ Γ, interiorJump hx uExact i = gD (interiorNode x i) ∧
          interiorDerivJump hx uExact i = gN (interiorNode x i)) →
        leftBdyTrace hx hM uExact = 0 →
        rightBdyTrace hx hM uExact = 0 →
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -(TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1) +
            cellLinearCoeff x (fun _ ↦ c) j t * TauCeti.Wkp.value 2 (uApprox j) t = f t) →
        brokenH2Norm (uApprox - uExact) ≤
          C * meshSize hM x ^ 2 *
              (Real.sqrt (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
                interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) +
            C * Real.sqrt (lossC hx XC uApprox + lossB hx hM uApprox +
              lossJ hx Γ gD gN uApprox) := by
  have hch_cont := continuousOn_piecewiseLinearCoeff hx hM c
  have hch_bounds := piecewiseLinearCoeff_bounds hx hM hc_nn hc_le
  obtain ⟨Cstab, hCstab_pos, hstab⟩ := stability_estimate_1d hx hM hch_cont
    (fun t ht ↦ (hch_bounds t ht).1) (fun t ht ↦ (hch_bounds t ht).2)
  obtain ⟨Cex, hCex_pos, hstab_ex⟩ := stability_estimate_1d hx hM hcCont hc_nn hc_le
  let C : ℝ := Real.sqrt Cstab * ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ)) + 1)
  refine ⟨C, by positivity, fun f gD gN hfCont uExact uApprox hpdeE hjmpXC hjmpΓ hL hR hpdeA ↦ ?_⟩
  let e : BrokenH2 x := uApprox - uExact
  have hpdeE1 : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -(1 : ℝ) * TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1 +
        c t * TauCeti.Wkp.value 2 (uExact j) t = f t := fun j ↦ by
    filter_upwards [hpdeE j] with t ht; simpa only [neg_mul, one_mul] using ht
  have hpdeA1 : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -(1 : ℝ) * TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1 +
        cellLinearCoeff x (fun _ ↦ c) j t * TauCeti.Wkp.value 2 (uApprox j) t = f t := fun j ↦ by
    filter_upwards [hpdeA j] with t ht; simpa only [neg_mul, one_mul] using ht
  have he_ode0 := error_ode_1d hpdeE1 hpdeA1
  let Rh : ℝ → ℝ := truncationResidual hx c uExact
  have he_ode : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -(TauCeti.Wkp.iteratedGradient 1 (e j) t 1) +
        piecewiseLinearCoeff x c t * TauCeti.Wkp.value 2 (e j) t = Rh t := fun j ↦ by
    filter_upwards [he_ode0 j, cellRep_ae_eq_value hx uExact j,
      ae_restrict_mem (by rw [coe_cellInterval]; exact measurableSet_Ioo)] with t ht1 ht2 htI
    have hch_t := piecewiseLinearCoeff_eq_on_cell hx c j (Set.Ioo_subset_Icc_self htI)
    have hRh_t := truncationResidual_eq_on_cellInterval hx c uExact j htI
    dsimp only [e, Rh]
    rw [hch_t, hRh_t, ← ht2]
    simpa only [neg_mul, one_mul] using ht1
  have hRh_int := fun j ↦ (intervalIntegrable_truncationResidual hx hcCont uExact j).1
  have hRh_sq_int := fun j ↦ (intervalIntegrable_truncationResidual hx hcCont uExact j).2
  have he_stab := hstab Rh hRh_int hRh_sq_int (interiorJump hx e) (interiorDerivJump hx e)
    (leftBdyTrace hx hM e) (rightBdyTrace hx hM e) e he_ode (fun _ ↦ ⟨rfl, rfl⟩) rfl rfl
  have hRh_sq := truncationResidual_sq_le hx hM hcCont hK₂ hcCell uExact
  have hjmpXC1 : ∀ i ∈ XC, interiorJump hx uExact i = 0 ∧ 1 * interiorDerivJump hx uExact i = 0 :=
    fun i hi ↦ ⟨(hjmpXC i hi).1, by rw [one_mul]; exact (hjmpXC i hi).2⟩
  have hjmpΓ1 : ∀ i ∈ Γ, interiorJump hx uExact i = gD (interiorNode x i) ∧
      1 * interiorDerivJump hx uExact i = gN (interiorNode x i) :=
    fun i hi ↦ ⟨(hjmpΓ i hi).1, by rw [one_mul]; exact (hjmpΓ i hi).2⟩
  have hloss_bd := error_singular_jumps_bdy_le_loss hx hM XC Γ hpart
    (uApprox := uApprox) hjmpXC1 hjmpΓ1 hL hR
  simp only [one_mul, singularLossC_one, singularLossJ_one] at hloss_bd
  -- Bound `brokenL2NormSq uExact` using `stability_estimate_1d` on `uExact` itself:
  have hf_int := intervalIntegrable_cell_of_continuousOn hx hfCont
  have huEx_stab := hstab_ex f hf_int.1 hf_int.2 (interiorJump hx uExact)
    (interiorDerivJump hx uExact) 0 0 uExact hpdeE (fun _ ↦ ⟨rfl, rfl⟩) hL hR
  have hjump_ex := jump_data_sq_le_interfaceSupNorm x XC Γ hpart hjmpXC hjmpΓ
  let Fsq : ℝ := ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2
  let Gsq : ℝ := interfaceSupNorm x Γ gD ^ 2 + interfaceSupNorm x Γ gN ^ 2
  let Ltot : ℝ := lossC hx XC uApprox + lossB hx hM uApprox + lossJ hx Γ gD gN uApprox
  have hFsq_nn : 0 ≤ Fsq := Finset.sum_nonneg fun j _ ↦
    intervalIntegral.integral_nonneg (hx.apply_castSucc_lt_succ j).le fun t _ ↦ sq_nonneg _
  have hGsq_nn : 0 ≤ Gsq := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hLtot_nn : 0 ≤ Ltot :=
    add_nonneg (add_nonneg (lossC_nonneg hx XC uApprox) (lossB_nonneg hx hM uApprox))
      (lossJ_nonneg hx Γ gD gN uApprox)
  have huEx_l2 : brokenL2NormSq uExact ≤ Cex * (Fsq + (M : ℝ) * Gsq) := by
    have hl2_le : brokenL2NormSq uExact ≤ brokenH2NormSq uExact := by
      rw [brokenH2NormSq_def]
      linarith [brokenH1SemiNormSq_nonneg uExact, brokenH2SemiNormSq_nonneg uExact]
    have hrhs_le : Fsq + (∑ i : Fin (M - 1),
        (interiorJump hx uExact i ^ 2 + interiorDerivJump hx uExact i ^ 2)) + 0 ^ 2 + 0 ^ 2 ≤
        Fsq + (M : ℝ) * Gsq := by linarith
    exact hl2_le.trans (huEx_stab.trans (mul_le_mul_of_nonneg_left hrhs_le hCex_pos.le))
  have he_sq : brokenH2NormSq e ≤
      Cstab * (((K₂ / 8) * meshSize hM x ^ 2) ^ 2 * (Cex * (Fsq + (M : ℝ) * Gsq)) + Ltot) := by
    have h1 : (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), Rh t ^ 2) ≤
        ((K₂ / 8) * meshSize hM x ^ 2) ^ 2 * (Cex * (Fsq + (M : ℝ) * Gsq)) :=
      hRh_sq.trans (mul_le_mul_of_nonneg_left huEx_l2 (sq_nonneg _))
    exact he_stab.trans (mul_le_mul_of_nonneg_left (by linarith) hCstab_pos.le)
  have hsqrt_sum : Real.sqrt (Fsq + (M : ℝ) * Gsq) ≤
      (1 + Real.sqrt (M : ℝ)) *
        (Real.sqrt Fsq + interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) := by
    have h1 : Real.sqrt (Fsq + (M : ℝ) * Gsq) ≤ Real.sqrt Fsq + Real.sqrt ((M : ℝ) * Gsq) :=
      sqrt_add_le_add_sqrt hFsq_nn (mul_nonneg (Nat.cast_nonneg M) hGsq_nn)
    have h2 : Real.sqrt ((M : ℝ) * Gsq) ≤
        Real.sqrt (M : ℝ) * (interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg M)]
      exact mul_le_mul_of_nonneg_left
        ((sqrt_add_le_add_sqrt (sq_nonneg _) (sq_nonneg _)).trans_eq (by
          rw [Real.sqrt_sq (interfaceSupNorm_nonneg x Γ gD),
            Real.sqrt_sq (interfaceSupNorm_nonneg x Γ gN)]))
        (Real.sqrt_nonneg _)
    have h1' : Real.sqrt Fsq ≤
        Real.sqrt Fsq + interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN := by
      linarith [interfaceSupNorm_nonneg x Γ gD, interfaceSupNorm_nonneg x Γ gN]
    have h2' : Real.sqrt (M : ℝ) * (interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) ≤
        Real.sqrt (M : ℝ) *
          (Real.sqrt Fsq + interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg Fsq]) (Real.sqrt_nonneg _)
    nlinarith
  rw [brokenH2Norm_def]
  calc Real.sqrt (brokenH2NormSq e)
      ≤ Real.sqrt (Cstab *
          (((K₂ / 8) * meshSize hM x ^ 2) ^ 2 * (Cex * (Fsq + (M : ℝ) * Gsq)) + Ltot)) :=
        Real.sqrt_le_sqrt he_sq
    _ = Real.sqrt Cstab * Real.sqrt
          (((K₂ / 8) * meshSize hM x ^ 2) ^ 2 * (Cex * (Fsq + (M : ℝ) * Gsq)) + Ltot) :=
        Real.sqrt_mul hCstab_pos.le _
    _ ≤ Real.sqrt Cstab *
          (Real.sqrt (((K₂ / 8) * meshSize hM x ^ 2) ^ 2 * (Cex * (Fsq + (M : ℝ) * Gsq))) +
            Real.sqrt Ltot) :=
        mul_le_mul_of_nonneg_left (sqrt_add_le_add_sqrt (by positivity) hLtot_nn)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt Cstab *
          (((K₂ / 8) * meshSize hM x ^ 2) * (Real.sqrt Cex * Real.sqrt (Fsq + (M : ℝ) * Gsq)) +
            Real.sqrt Ltot) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
          Real.sqrt_mul hCex_pos.le]
    _ ≤ Real.sqrt Cstab *
          (((K₂ / 8) * meshSize hM x ^ 2) * (Real.sqrt Cex *
            ((1 + Real.sqrt (M : ℝ)) *
              (Real.sqrt Fsq + interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN))) +
            Real.sqrt Ltot) := by
        gcongr
    _ ≤ C * meshSize hM x ^ 2 *
          (Real.sqrt Fsq + interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) +
          C * Real.sqrt Ltot := by
        have hC_ge : Real.sqrt Cstab ≤ C := by
          dsimp only [C]
          have : 0 ≤ Real.sqrt Cstab * ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ))) := by
            positivity
          linarith [show C =
            Real.sqrt Cstab * ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ))) +
              Real.sqrt Cstab by dsimp only [C]; ring]
        have h1 : Real.sqrt Cstab *
              (((K₂ / 8) * meshSize hM x ^ 2) * (Real.sqrt Cex *
                ((1 + Real.sqrt (M : ℝ)) *
                  (Real.sqrt Fsq + interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN)))) =
            (Real.sqrt Cstab * ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ)))) *
              meshSize hM x ^ 2 *
              (Real.sqrt Fsq + interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) := by ring
        have h2 : (Real.sqrt Cstab * ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ)))) *
              meshSize hM x ^ 2 *
              (Real.sqrt Fsq + interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) ≤
            C * meshSize hM x ^ 2 *
              (Real.sqrt Fsq + interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
            (by linarith [Real.sqrt_nonneg Fsq, interfaceSupNorm_nonneg x Γ gD,
              interfaceSupNorm_nonneg x Γ gN])
          linarith [show C =
            Real.sqrt Cstab * ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ))) +
              Real.sqrt Cstab by dsimp only [C]; ring, Real.sqrt_nonneg Cstab]
        have h3 : Real.sqrt Cstab * Real.sqrt Ltot ≤ C * Real.sqrt Ltot :=
          mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _)
        linarith

/-- **Zero-loss specialization of Repaired Theorem 1**: when the unsupervised physics-informed
loss `ℒ_C + ℒ_B + ℒ_J` vanishes, the error is bounded purely by `C h^2 (‖f‖ + ‖g_D‖ + ‖g_N‖)`.
-/
theorem convergence_pi_tfponet_1d_zero_loss {M : ℕ} {a b cMax K₂ : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC Γ : Finset (Fin (M - 1))) (hpart : ∀ i : Fin (M - 1), i ∈ XC ∨ i ∈ Γ)
    {c : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hc_nn : ∀ t ∈ Set.Icc a b, 0 ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    (hK₂ : 0 ≤ K₂)
    (hcCell : ∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      ContDiffAt ℝ 2 c t ∧ |deriv (deriv c) t| ≤ K₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f gD gN : ℝ → ℝ) (_hfCont : ContinuousOn f (Set.Icc a b))
        (uExact uApprox : BrokenH2 x),
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -(TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1) +
            c t * TauCeti.Wkp.value 2 (uExact j) t = f t) →
        (∀ i ∈ XC, interiorJump hx uExact i = 0 ∧ interiorDerivJump hx uExact i = 0) →
        (∀ i ∈ Γ, interiorJump hx uExact i = gD (interiorNode x i) ∧
          interiorDerivJump hx uExact i = gN (interiorNode x i)) →
        leftBdyTrace hx hM uExact = 0 →
        rightBdyTrace hx hM uExact = 0 →
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -(TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1) +
            cellLinearCoeff x (fun _ ↦ c) j t * TauCeti.Wkp.value 2 (uApprox j) t = f t) →
        lossC hx XC uApprox + lossB hx hM uApprox + lossJ hx Γ gD gN uApprox = 0 →
        brokenH2Norm (uApprox - uExact) ≤
          C * meshSize hM x ^ 2 *
            (Real.sqrt (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
              interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) := by
  obtain ⟨C, hC, hthm⟩ := convergence_pi_tfponet_1d hx hM XC Γ hpart hcCont hc_nn hc_le hK₂ hcCell
  refine ⟨C, hC, fun f gD gN hfCont uExact uApprox hpdeE hjmpXC hjmpΓ hL hR hpdeA hloss ↦ ?_⟩
  have h := hthm f gD gN hfCont uExact uApprox hpdeE hjmpXC hjmpΓ hL hR hpdeA
  rw [hloss, Real.sqrt_zero, mul_zero, add_zero] at h
  exact h

/-- **End-to-End Local-Basis Convergence (`\eqref{eq3-3}`–`\eqref{eq3-4}` + `\eqref{eq4-1}`)**:
if `uApprox : BrokenH2 x` is constructed cellwise from `localReconstruct1D` using the piecewise
linear slope-intercept parameters `(p_j, q_j)` of `c_h` and FNN-predicted coefficients `(α_j, β_j)`,
then `uApprox` automatically satisfies `-uApprox'' + c_h uApprox = f` and obeys the error bound
of Repaired Theorem 1. -/
theorem convergence_pi_tfponet_1d_reconstructed {M : ℕ} {a b cMax K₂ : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC Γ : Finset (Fin (M - 1))) (hpart : ∀ i : Fin (M - 1), i ∈ XC ∨ i ∈ Γ)
    {c : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hc_nn : ∀ t ∈ Set.Icc a b, 0 ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    (hK₂ : 0 ≤ K₂)
    (hcCell : ∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      ContDiffAt ℝ 2 c t ∧ |deriv (deriv c) t| ≤ K₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f gD gN : ℝ → ℝ) (_hfCont : ContinuousOn f (Set.Icc a b))
        (α β : Fin M → ℝ) (uExact uApprox : BrokenH2 x),
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -(TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1) +
            c t * TauCeti.Wkp.value 2 (uExact j) t = f t) →
        (∀ i ∈ XC, interiorJump hx uExact i = 0 ∧ interiorDerivJump hx uExact i = 0) →
        (∀ i ∈ Γ, interiorJump hx uExact i = gD (interiorNode x i) ∧
          interiorDerivJump hx uExact i = gN (interiorNode x i)) →
        leftBdyTrace hx hM uExact = 0 →
        rightBdyTrace hx hM uExact = 0 →
        (∀ j : Fin M,
          let p := (c (x j.succ) - c (x j.castSucc)) / cellWidth x j
          let q := c (x j.castSucc) - p * x j.castSucc
          TauCeti.Wkp.value 2 (uApprox j) =ᵐ[volume.restrict (cellInterval x j : Set ℝ)]
            localReconstruct1D (x j.castSucc) (x j.succ) p q (α j) (β j) f ∧
          (fun t ↦ TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1) =ᵐ[
            volume.restrict (cellInterval x j : Set ℝ)]
            iteratedDeriv 2 (localReconstruct1D (x j.castSucc) (x j.succ) p q (α j) (β j) f)) →
        brokenH2Norm (uApprox - uExact) ≤
          C * meshSize hM x ^ 2 *
              (Real.sqrt (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
                interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) +
            C * Real.sqrt (lossC hx XC uApprox + lossB hx hM uApprox +
              lossJ hx Γ gD gN uApprox) := by
  obtain ⟨C, hC, hthm⟩ := convergence_pi_tfponet_1d hx hM XC Γ hpart hcCont hc_nn hc_le hK₂ hcCell
  refine ⟨C, hC, fun f gD gN hfCont α β uExact uApprox hpdeE hjmpXC hjmpΓ hL hR hrec ↦ ?_⟩
  have hpdeA : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -(TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1) +
        cellLinearCoeff x (fun _ ↦ c) j t * TauCeti.Wkp.value 2 (uApprox j) t = f t := by
    intro j
    have hlt := hx.apply_castSucc_lt_succ j
    have hw := cellWidth_pos hx j
    have hsub := cellIcc_subset_Icc hx j
    let p := (c (x j.succ) - c (x j.castSucc)) / cellWidth x j
    let q := c (x j.castSucc) - p * x j.castSucc
    have hlin_eq : ∀ t : ℝ, cellLinearCoeff x (fun _ ↦ c) j t = p * t + q := fun t ↦ by
      rw [cellLinearCoeff_def, Real.endpointLinearInterp_def]
      dsimp only [p, q]; rw [cellWidth_def]; field_simp [hw.ne']; ring
    have hc_pq : ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ), 0 ≤ p * t + q := by
      intro t ht
      rw [← hlin_eq t]
      exact (cellLinearCoeff_bounds hlt
        ⟨hc_nn _ (hsub (Set.left_mem_Icc.2 hlt.le)), hc_le _ (hsub (Set.left_mem_Icc.2 hlt.le))⟩
        ⟨hc_nn _ (hsub (Set.right_mem_Icc.2 hlt.le)), hc_le _ (hsub (Set.right_mem_Icc.2 hlt.le))⟩
        t ht).1
    have hode := ode_localReconstruct1D (α j) (β j) hlt hc_pq (hfCont.mono hsub)
    obtain ⟨hval, hgrad2⟩ := hrec j
    filter_upwards [hval, hgrad2,
      ae_restrict_mem (by rw [coe_cellInterval]; exact measurableSet_Ioo)] with t ht1 ht2 htI
    rw [ht1, ht2, hlin_eq t]
    have hd2_eq :
        iteratedDeriv 2 (localReconstruct1D (x j.castSucc) (x j.succ) p q (α j) (β j) f) t =
        deriv (deriv (localReconstruct1D (x j.castSucc) (x j.succ) p q (α j) (β j) f)) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hd2_eq]
    exact hode t htI
  exact hthm f gD gN hfCont uExact uApprox hpdeE hjmpXC hjmpΓ hL hR hpdeA

/-- **Repaired Theorem 2 (`anonymous-submission-latex-2025.tex:364-373`, Eq. `\eqref{eq4-5}`):
$\varepsilon$-Uniform Broken-$\varepsilon$-Norm Error Estimate for Singularly Perturbed 1D
PI-TFPONet.**
For `0 < eps ≤ 1` and `0 < c₀ ≤ c(t) ≤ cMax` on `[a, b]` with cellwise `C^2` bound `|c''(t)| ≤ K₂`,
there exists `C > 0` **completely independent of `eps ∈ (0, 1]`, `f`, `gD`, `gN`, `uExact`, and
`uApprox`** such that:
`brokenEpsNorm eps (uApprox - uExact) ≤
  C * h^2 * (‖f‖_{L^2} + eps^(-1/4) * (‖gD‖_{∞,Γ} + ‖gN‖_{∞,Γ})) +
  C * eps^(-1/4) * √(ℒ_{C,ε}(uApprox) + ℒ_B(uApprox) + ℒ_{J,ε}(uApprox))`.
In particular, the forcing-term coefficient `C * h^2` is completely independent of `eps`, and
when `gD = gN = 0` the entire discretization term is `C * h^2 * ‖f‖_{L^2}` uniformly in `eps`. -/
theorem uniform_convergence_pi_tfponet_1d {M : ℕ} {a b c₀ cMax K₂ : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC Γ : Finset (Fin (M - 1))) (hpart : ∀ i : Fin (M - 1), i ∈ XC ∨ i ∈ Γ)
    {c : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hc_pos : ∀ t ∈ Set.Icc a b, c₀ ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    (hc₀ : 0 < c₀) (hK₂ : 0 ≤ K₂)
    (hcCell : ∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      ContDiffAt ℝ 2 c t ∧ |deriv (deriv c) t| ≤ K₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (eps : ℝ) (_heps0 : 0 < eps) (_heps1 : eps ≤ 1)
        (f gD gN : ℝ → ℝ) (_hfCont : ContinuousOn f (Set.Icc a b))
        (uExact uApprox : BrokenH2 x),
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -eps * TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1 +
            c t * TauCeti.Wkp.value 2 (uExact j) t = f t) →
        (∀ i ∈ XC, interiorJump hx uExact i = 0 ∧ eps * interiorDerivJump hx uExact i = 0) →
        (∀ i ∈ Γ, interiorJump hx uExact i = gD (interiorNode x i) ∧
          eps * interiorDerivJump hx uExact i = gN (interiorNode x i)) →
        leftBdyTrace hx hM uExact = 0 →
        rightBdyTrace hx hM uExact = 0 →
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -eps * TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1 +
            cellLinearCoeff x (fun _ ↦ c) j t * TauCeti.Wkp.value 2 (uApprox j) t = f t) →
        brokenEpsNorm eps (uApprox - uExact) ≤
          C * meshSize hM x ^ 2 *
              (Real.sqrt (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
                (1 / Real.sqrt (Real.sqrt eps)) *
                  (interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN)) +
            C * (1 / Real.sqrt (Real.sqrt eps)) *
              Real.sqrt (singularLossC hx XC eps uApprox + lossB hx hM uApprox +
                singularLossJ hx Γ eps gD gN uApprox) := by
  have hch_cont := continuousOn_piecewiseLinearCoeff hx hM c
  have hch_bounds := piecewiseLinearCoeff_bounds hx hM hc_pos hc_le
  obtain ⟨Cstab, hCstab_pos, hstab⟩ := singular_stability_estimate_1d hx hM hch_cont
    (fun t ht ↦ (hch_bounds t ht).1) (fun t ht ↦ (hch_bounds t ht).2) hc₀
  obtain ⟨Cex, hCex_pos, hstab_ex⟩ := singular_stability_estimate_1d hx hM hcCont hc_pos hc_le hc₀
  let C : ℝ := Real.sqrt Cstab * ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ)) + 1)
  refine ⟨C, by positivity,
    fun eps heps0 heps1 f gD gN hfCont uExact uApprox hpdeE hjmpXC hjmpΓ hL hR hpdeA ↦ ?_⟩
  let e : BrokenH2 x := uApprox - uExact
  have he_ode0 := error_ode_1d hpdeE hpdeA
  let Rh : ℝ → ℝ := truncationResidual hx c uExact
  have he_ode : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (e j) t 1 +
        piecewiseLinearCoeff x c t * TauCeti.Wkp.value 2 (e j) t = Rh t := fun j ↦ by
    filter_upwards [he_ode0 j, cellRep_ae_eq_value hx uExact j,
      ae_restrict_mem (by rw [coe_cellInterval]; exact measurableSet_Ioo)] with t ht1 ht2 htI
    have hch_t := piecewiseLinearCoeff_eq_on_cell hx c j (Set.Ioo_subset_Icc_self htI)
    have hRh_t := truncationResidual_eq_on_cellInterval hx c uExact j htI
    dsimp only [e, Rh]
    rw [hch_t, hRh_t, ← ht2]
    exact ht1
  have hRh_int := fun j ↦ (intervalIntegrable_truncationResidual hx hcCont uExact j).1
  have hRh_sq_int := fun j ↦ (intervalIntegrable_truncationResidual hx hcCont uExact j).2
  have he_stab := hstab eps heps0 heps1 Rh hRh_int hRh_sq_int
    (interiorJump hx e) (fun i ↦ eps * interiorDerivJump hx e i)
    (leftBdyTrace hx hM e) (rightBdyTrace hx hM e) e he_ode (fun _ ↦ ⟨rfl, rfl⟩) rfl rfl
  have hRh_sq := truncationResidual_sq_le hx hM hcCont hK₂ hcCell uExact
  have hloss_bd := error_singular_jumps_bdy_le_loss hx hM XC Γ hpart
    (uApprox := uApprox) hjmpXC hjmpΓ hL hR
  have hf_int := intervalIntegrable_cell_of_continuousOn hx hfCont
  have huEx_stab := hstab_ex eps heps0 heps1 f hf_int.1 hf_int.2
    (interiorJump hx uExact) (fun i ↦ eps * interiorDerivJump hx uExact i)
    0 0 uExact hpdeE (fun _ ↦ ⟨rfl, rfl⟩) hL hR
  have hjump_ex := jump_data_sq_le_interfaceSupNorm x XC Γ hpart hjmpXC hjmpΓ
  let Fsq : ℝ := ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2
  let Gsq : ℝ := interfaceSupNorm x Γ gD ^ 2 + interfaceSupNorm x Γ gN ^ 2
  let Ltot : ℝ := singularLossC hx XC eps uApprox + lossB hx hM uApprox +
    singularLossJ hx Γ eps gD gN uApprox
  have hFsq_nn : 0 ≤ Fsq := Finset.sum_nonneg fun j _ ↦
    intervalIntegral.integral_nonneg (hx.apply_castSucc_lt_succ j).le fun t _ ↦ sq_nonneg _
  have hGsq_nn : 0 ≤ Gsq := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hLtot_nn : 0 ≤ Ltot :=
    add_nonneg (add_nonneg (singularLossC_nonneg hx XC eps uApprox) (lossB_nonneg hx hM uApprox))
      (singularLossJ_nonneg hx Γ eps gD gN uApprox)
  have huEx_l2 : brokenL2NormSq uExact ≤
      Cex * (Fsq + (1 / Real.sqrt eps) * ((M : ℝ) * Gsq)) := by
    have hl2_le : brokenL2NormSq uExact ≤ brokenEpsNormSq eps uExact :=
      brokenL2NormSq_le_brokenEpsNormSq heps0.le uExact
    have hm1 : (1 / Real.sqrt eps) *
        ((∑ i : Fin (M - 1),
          (interiorJump hx uExact i ^ 2 + (eps * interiorDerivJump hx uExact i) ^ 2)) +
          0 ^ 2 + 0 ^ 2) ≤
        (1 / Real.sqrt eps) * ((M : ℝ) * Gsq) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hl2_le.trans (huEx_stab.trans (mul_le_mul_of_nonneg_left (by linarith) hCex_pos.le))
  have hsqrt_ex : Real.sqrt (Fsq + (1 / Real.sqrt eps) * ((M : ℝ) * Gsq)) ≤
      (1 + Real.sqrt (M : ℝ)) *
        (Real.sqrt Fsq + (1 / Real.sqrt (Real.sqrt eps)) *
          (interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN)) := by
    let Gsum : ℝ := interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN
    let q : ℝ := 1 / Real.sqrt (Real.sqrt eps)
    have hq_nn : 0 ≤ q := by positivity
    have hq_sq : Real.sqrt (1 / Real.sqrt eps) = q := by
      dsimp only [q]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h1 : Real.sqrt (Fsq + (1 / Real.sqrt eps) * ((M : ℝ) * Gsq)) ≤
        Real.sqrt Fsq + Real.sqrt ((1 / Real.sqrt eps) * ((M : ℝ) * Gsq)) :=
      sqrt_add_le_add_sqrt hFsq_nn (by positivity)
    have h2 : Real.sqrt ((1 / Real.sqrt eps) * ((M : ℝ) * Gsq)) ≤
        q * (Real.sqrt (M : ℝ) * Gsum) := by
      rw [Real.sqrt_mul (by positivity), hq_sq, Real.sqrt_mul (Nat.cast_nonneg M)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hq_nn
      exact (sqrt_add_le_add_sqrt (sq_nonneg _) (sq_nonneg _)).trans_eq (by
        rw [Real.sqrt_sq (interfaceSupNorm_nonneg x Γ gD),
          Real.sqrt_sq (interfaceSupNorm_nonneg x Γ gN)])
    have hGsum_nn : 0 ≤ Gsum :=
      add_nonneg (interfaceSupNorm_nonneg x Γ gD) (interfaceSupNorm_nonneg x Γ gN)
    have h1' : Real.sqrt Fsq ≤ Real.sqrt Fsq + q * Gsum := by
      linarith [mul_nonneg hq_nn hGsum_nn]
    have h2' : q * (Real.sqrt (M : ℝ) * Gsum) ≤
        Real.sqrt (M : ℝ) * (Real.sqrt Fsq + q * Gsum) := by
      have hterm : Real.sqrt (M : ℝ) * (Real.sqrt Fsq + q * Gsum) =
          q * (Real.sqrt (M : ℝ) * Gsum) + Real.sqrt (M : ℝ) * Real.sqrt Fsq := by ring
      have hnn : 0 ≤ Real.sqrt (M : ℝ) * Real.sqrt Fsq := by positivity
      linarith
    calc Real.sqrt (Fsq + (1 / Real.sqrt eps) * ((M : ℝ) * Gsq))
        ≤ Real.sqrt Fsq + Real.sqrt ((1 / Real.sqrt eps) * ((M : ℝ) * Gsq)) := h1
      _ ≤ (Real.sqrt Fsq + q * Gsum) + Real.sqrt (M : ℝ) * (Real.sqrt Fsq + q * Gsum) := by
          linarith
      _ = (1 + Real.sqrt (M : ℝ)) * (Real.sqrt Fsq + q * Gsum) := by ring
  have he_sq : brokenEpsNormSq eps e ≤
      Cstab * (((K₂ / 8) * meshSize hM x ^ 2) ^ 2 *
          (Cex * (Fsq + (1 / Real.sqrt eps) * ((M : ℝ) * Gsq))) +
        (1 / Real.sqrt eps) * Ltot) := by
    have h1 : (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), Rh t ^ 2) ≤
        ((K₂ / 8) * meshSize hM x ^ 2) ^ 2 *
          (Cex * (Fsq + (1 / Real.sqrt eps) * ((M : ℝ) * Gsq))) :=
      hRh_sq.trans (mul_le_mul_of_nonneg_left huEx_l2 (sq_nonneg _))
    have h2 : (1 / Real.sqrt eps) *
        ((∑ i : Fin (M - 1),
          (interiorJump hx e i ^ 2 + (eps * interiorDerivJump hx e i) ^ 2)) +
          leftBdyTrace hx hM e ^ 2 + rightBdyTrace hx hM e ^ 2) ≤
        (1 / Real.sqrt eps) * Ltot :=
      mul_le_mul_of_nonneg_left hloss_bd (by positivity)
    exact he_stab.trans (mul_le_mul_of_nonneg_left (by linarith) hCstab_pos.le)
  have hqL : Real.sqrt ((1 / Real.sqrt eps) * Ltot) =
      (1 / Real.sqrt (Real.sqrt eps)) * Real.sqrt Ltot := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
  let RHS_sum : ℝ := Real.sqrt Fsq + (1 / Real.sqrt (Real.sqrt eps)) *
    (interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN)
  have hRHS_nn : 0 ≤ RHS_sum := by
    dsimp only [RHS_sum]
    linarith [Real.sqrt_nonneg Fsq, interfaceSupNorm_nonneg x Γ gD, interfaceSupNorm_nonneg x Γ gN,
      show 0 ≤ (1 / Real.sqrt (Real.sqrt eps)) *
        (interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN) by
        exact mul_nonneg (by positivity) (add_nonneg (interfaceSupNorm_nonneg x Γ gD)
          (interfaceSupNorm_nonneg x Γ gN))]
  rw [brokenEpsNorm_def]
  calc Real.sqrt (brokenEpsNormSq eps e)
      ≤ Real.sqrt (Cstab * (((K₂ / 8) * meshSize hM x ^ 2) ^ 2 *
          (Cex * (Fsq + (1 / Real.sqrt eps) * ((M : ℝ) * Gsq))) +
          (1 / Real.sqrt eps) * Ltot)) := Real.sqrt_le_sqrt he_sq
    _ = Real.sqrt Cstab * Real.sqrt (((K₂ / 8) * meshSize hM x ^ 2) ^ 2 *
          (Cex * (Fsq + (1 / Real.sqrt eps) * ((M : ℝ) * Gsq))) +
          (1 / Real.sqrt eps) * Ltot) := Real.sqrt_mul hCstab_pos.le _
    _ ≤ Real.sqrt Cstab *
          (Real.sqrt (((K₂ / 8) * meshSize hM x ^ 2) ^ 2 *
            (Cex * (Fsq + (1 / Real.sqrt eps) * ((M : ℝ) * Gsq)))) +
            Real.sqrt ((1 / Real.sqrt eps) * Ltot)) :=
        mul_le_mul_of_nonneg_left (sqrt_add_le_add_sqrt (by positivity) (by positivity))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt Cstab *
          (((K₂ / 8) * meshSize hM x ^ 2) *
            (Real.sqrt Cex * Real.sqrt (Fsq + (1 / Real.sqrt eps) * ((M : ℝ) * Gsq))) +
            (1 / Real.sqrt (Real.sqrt eps)) * Real.sqrt Ltot) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
          Real.sqrt_mul hCex_pos.le, hqL]
    _ ≤ Real.sqrt Cstab *
          (((K₂ / 8) * meshSize hM x ^ 2) *
            (Real.sqrt Cex * ((1 + Real.sqrt (M : ℝ)) * RHS_sum)) +
            (1 / Real.sqrt (Real.sqrt eps)) * Real.sqrt Ltot) := by
        gcongr
    _ ≤ C * meshSize hM x ^ 2 * RHS_sum +
          C * (1 / Real.sqrt (Real.sqrt eps)) * Real.sqrt Ltot := by
        have hC_ge : Real.sqrt Cstab ≤ C := by
          have hnonneg : 0 ≤ Real.sqrt Cstab *
              ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ))) := by positivity
          linarith [show C = Real.sqrt Cstab *
            ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ))) + Real.sqrt Cstab by
            dsimp only [C]; ring]
        have h1 : Real.sqrt Cstab *
              (((K₂ / 8) * meshSize hM x ^ 2) *
                (Real.sqrt Cex * ((1 + Real.sqrt (M : ℝ)) * RHS_sum))) =
            (Real.sqrt Cstab * ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ)))) *
              meshSize hM x ^ 2 * RHS_sum := by ring
        have h2 : (Real.sqrt Cstab * ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ)))) *
              meshSize hM x ^ 2 * RHS_sum ≤
            C * meshSize hM x ^ 2 * RHS_sum := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hRHS_nn
          linarith [show C = Real.sqrt Cstab *
            ((K₂ / 8) * Real.sqrt Cex * (1 + Real.sqrt (M : ℝ))) + Real.sqrt Cstab by
            dsimp only [C]; ring, Real.sqrt_nonneg Cstab]
        have h3 : Real.sqrt Cstab * ((1 / Real.sqrt (Real.sqrt eps)) * Real.sqrt Ltot) ≤
            C * (1 / Real.sqrt (Real.sqrt eps)) * Real.sqrt Ltot := by
          calc Real.sqrt Cstab * ((1 / Real.sqrt (Real.sqrt eps)) * Real.sqrt Ltot)
              = (Real.sqrt Cstab * (1 / Real.sqrt (Real.sqrt eps))) * Real.sqrt Ltot := by ring
            _ ≤ (C * (1 / Real.sqrt (Real.sqrt eps))) * Real.sqrt Ltot :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hC_ge (by positivity)) (Real.sqrt_nonneg _)
        linarith

/-- **Homogeneous-jump specialization of Repaired Theorem 2**: when `gD = 0` and `gN = 0`, the
discretization error term is `C * h^2 * ‖f‖_{L^2}` completely free of any inverse power of `eps`.
-/
theorem uniform_convergence_pi_tfponet_1d_homogeneous_jumps
    {M : ℕ} {a b c₀ cMax K₂ : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC Γ : Finset (Fin (M - 1))) (hpart : ∀ i : Fin (M - 1), i ∈ XC ∨ i ∈ Γ)
    {c : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hc_pos : ∀ t ∈ Set.Icc a b, c₀ ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    (hc₀ : 0 < c₀) (hK₂ : 0 ≤ K₂)
    (hcCell : ∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      ContDiffAt ℝ 2 c t ∧ |deriv (deriv c) t| ≤ K₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (eps : ℝ) (_heps0 : 0 < eps) (_heps1 : eps ≤ 1)
        (f : ℝ → ℝ) (_hfCont : ContinuousOn f (Set.Icc a b))
        (uExact uApprox : BrokenH2 x),
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -eps * TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1 +
            c t * TauCeti.Wkp.value 2 (uExact j) t = f t) →
        (∀ i : Fin (M - 1), interiorJump hx uExact i = 0 ∧
          eps * interiorDerivJump hx uExact i = 0) →
        leftBdyTrace hx hM uExact = 0 →
        rightBdyTrace hx hM uExact = 0 →
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -eps * TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1 +
            cellLinearCoeff x (fun _ ↦ c) j t * TauCeti.Wkp.value 2 (uApprox j) t = f t) →
        brokenEpsNorm eps (uApprox - uExact) ≤
          C * meshSize hM x ^ 2 *
              Real.sqrt (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
            C * (1 / Real.sqrt (Real.sqrt eps)) *
              Real.sqrt (singularLossC hx XC eps uApprox + lossB hx hM uApprox +
                singularLossJ hx Γ eps 0 0 uApprox) := by
  obtain ⟨C, hC, hthm⟩ := uniform_convergence_pi_tfponet_1d hx hM XC Γ hpart hcCont hc_pos hc_le
    hc₀ hK₂ hcCell
  refine ⟨C, hC, fun eps heps0 heps1 f hfCont uExact uApprox hpdeE hjmp hL hR hpdeA ↦ ?_⟩
  have h := hthm eps heps0 heps1 f 0 0 hfCont uExact uApprox hpdeE
    (fun i _ ↦ hjmp i) (fun i _ ↦ hjmp i) hL hR hpdeA
  have hsup0 : interfaceSupNorm x Γ 0 = 0 :=
    le_antisymm ((interfaceSupNorm_le_iff le_rfl).2 fun _ _ ↦ by simp)
      (interfaceSupNorm_nonneg x Γ 0)
  simp only [hsup0, add_zero, mul_zero] at h
  exact h

/-- **Zero-loss specialization of Repaired Theorem 2**: when the singular-perturbation
physics-informed loss `ℒ_{C,ε} + ℒ_B + ℒ_{J,ε}` vanishes, the broken-`ε` error is `O(h^2)`
uniformly in `eps` for `f` (and `O(h^2 eps^(-1/4))` for nonzero interface jumps). -/
theorem uniform_convergence_pi_tfponet_1d_zero_loss
    {M : ℕ} {a b c₀ cMax K₂ : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (XC Γ : Finset (Fin (M - 1))) (hpart : ∀ i : Fin (M - 1), i ∈ XC ∨ i ∈ Γ)
    {c : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hc_pos : ∀ t ∈ Set.Icc a b, c₀ ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    (hc₀ : 0 < c₀) (hK₂ : 0 ≤ K₂)
    (hcCell : ∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      ContDiffAt ℝ 2 c t ∧ |deriv (deriv c) t| ≤ K₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (eps : ℝ) (_heps0 : 0 < eps) (_heps1 : eps ≤ 1)
        (f gD gN : ℝ → ℝ) (_hfCont : ContinuousOn f (Set.Icc a b))
        (uExact uApprox : BrokenH2 x),
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -eps * TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1 +
            c t * TauCeti.Wkp.value 2 (uExact j) t = f t) →
        (∀ i ∈ XC, interiorJump hx uExact i = 0 ∧ eps * interiorDerivJump hx uExact i = 0) →
        (∀ i ∈ Γ, interiorJump hx uExact i = gD (interiorNode x i) ∧
          eps * interiorDerivJump hx uExact i = gN (interiorNode x i)) →
        leftBdyTrace hx hM uExact = 0 →
        rightBdyTrace hx hM uExact = 0 →
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -eps * TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1 +
            cellLinearCoeff x (fun _ ↦ c) j t * TauCeti.Wkp.value 2 (uApprox j) t = f t) →
        singularLossC hx XC eps uApprox + lossB hx hM uApprox +
            singularLossJ hx Γ eps gD gN uApprox = 0 →
        brokenEpsNorm eps (uApprox - uExact) ≤
          C * meshSize hM x ^ 2 *
            (Real.sqrt (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
              (1 / Real.sqrt (Real.sqrt eps)) *
                (interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN)) := by
  obtain ⟨C, hC, hthm⟩ := uniform_convergence_pi_tfponet_1d hx hM XC Γ hpart hcCont hc_pos hc_le
    hc₀ hK₂ hcCell
  refine ⟨C, hC, fun eps heps0 heps1 f gD gN hfCont uExact uApprox hpdeE hjmpXC hjmpΓ hL hR hpdeA
    hloss ↦ ?_⟩
  have h := hthm eps heps0 heps1 f gD gN hfCont uExact uApprox hpdeE hjmpXC hjmpΓ hL hR hpdeA
  rw [hloss, Real.sqrt_zero, mul_zero, add_zero] at h
  exact h

end ConvergenceTheorems

end Papers.arxiv_2409_10284

end
