module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ting Du, Xianliang Xu, Wang Kong, Ye Li, and Zhongyi Huang, "Physics-Informed Tailored Finite
Point Operator Network for Parametric Interface Problems", arXiv:2409.10284 (2024-09-16),
https://arxiv.org/abs/2409.10284. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2409_10284.Defs
public import Papers.arxiv_2409_10284.LocalBasis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Formalization Counterexamples for PI-TFPONet (`arXiv:2409.10284`)

Constructs explicit, compiling counterexamples on the paper's canonical broken Sobolev space
`BrokenH2`, 1D local reconstruction `localReconstruct1D`, and 2D local reconstruction
`localReconstruct2D` demonstrating the statement discrepancies in Lemmas 1–2 (`appendix.tex`)
and Theorems 1–2 (`anonymous-submission-latex-2025.tex`).

## Main declarations

* `erratum_lemma1_missing_c_nonneg`: Lemma 1 omits `c ≥ 0`
  (Dirichlet eigenfunction `sin (π t)` with `c ≡ -π²`).
* `erratum_lemma1_depends_on_c`: Lemma 1's constant `C` cannot be
  independent of `c > 0` (`sinh (k t) / sinh k` with `c ≡ k²`).
* `erratum_lemma1_depends_on_M`: Lemma 1's constant `C` cannot be
  independent of the cell count `M` (`u_j(t) = j - (M - 1) t`, `c ≡ 1`, `[u] = 1`).
* `erratum_thm1_depends_on_h`: Theorem 1's constant `C` in
  `\eqref{eq4-1}` cannot be independent of `h` when `ℒ_C` is nonzero (`lossC = 2 K - 2`,
  `brokenH2Norm ≥ 2 K - 2`).
* `erratum_thm1_2d_piecewise_const_fails_O_h2`: in 2D, cellwise constant
  approximation of smooth `F(z) = z 0` in Eq. `\eqref{eq3-5}` incurs a broken `H²` error at least
  `h / √108`, falsifying `O(h²)` convergence as `h → 0`.
* `erratum_lemma2_missing_c_pos`: Lemma 2 omits `c > 0`
  (`u(t) = t (1 - t) / (2 ε)` with `c ≡ 0`, `f ≡ 1`).
* `erratum_lemma2_depends_on_c_M`: Lemma 2's constant `C` cannot be
  independent of `c` or `M` (already at `ε = 1`).
* `erratum_lemma2_not_eps_uniform_flux_jump`: Lemma 2 is not
  `ε`-uniform under an `O(1)` flux jump `[ε u']|_{0.5} = 1`, where
  `brokenEpsNormSq ε u ≥ tanh (k / 2) / (2 √ε) → ∞` as `ε → 0⁺`.
* `erratum_thm2_unscaled_flux_jump_blowup`: Theorem 2's `\eqref{eq4-5}`
  fails as `ε → 0⁺` because the jump loss `lossJ` penalizes `[u'] - g_N` rather than
  `[ε u'] - g_N`, allowing `uApprox = ε • uExact` to achieve zero loss while
  `‖uApprox - uExact‖_{ε,Ω}^* → ∞`.

## Source correspondence

* `appendix.tex`:
  * `\label{lemma1}` (lines 75–90): `erratum_lemma1_missing_c_nonneg`,
    `erratum_lemma1_depends_on_c`, `erratum_lemma1_depends_on_M`.
  * `\label{lemma2}` (lines 183–198): `erratum_lemma2_missing_c_pos`,
    `erratum_lemma2_depends_on_c_M`, `erratum_lemma2_not_eps_uniform_flux_jump`.
* `anonymous-submission-latex-2025.tex`:
  * `\label{thm:convergence}` / `\eqref{eq4-1}` (lines 325–334):
    `erratum_thm1_depends_on_h`, `erratum_thm1_2d_piecewise_const_fails_O_h2`.
  * `\eqref{eq4-5}` (lines 364–373): `erratum_thm2_unscaled_flux_jump_blowup`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2409_10284

/-! ### Private Helpers for Subdivisions, Smooth `BrokenH2` Constructions, and Norms -/

private lemma strictSubdiv_two_zero_one :
    Order.IsStrictIntervalSubdivision (![0, 1] : Fin 2 → ℝ) 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun i j hij ↦ ?_, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma strictSubdiv_three_zero_half_one :
    Order.IsStrictIntervalSubdivision (![0, 1 / 2, 1] : Fin 3 → ℝ) 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun i j hij ↦ ?_, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num

private def uniformMesh (M : ℕ) (k : Fin (M + 1)) : ℝ := (k.val : ℝ) / (M : ℝ)

private lemma uniformMesh_apply (M : ℕ) (k : Fin (M + 1)) :
    uniformMesh M k = (k.val : ℝ) / (M : ℝ) := rfl

private lemma strictSubdiv_uniformMesh {M : ℕ} (hM : 0 < M) :
    Order.IsStrictIntervalSubdivision (uniformMesh M) 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨fun i j hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hMpos,
    by simp [uniformMesh_apply], by simp [uniformMesh_apply, div_self hMpos.ne']⟩

private lemma cellWidth_uniformMesh (M : ℕ) (j : Fin M) :
    cellWidth (uniformMesh M) j = 1 / (M : ℝ) := by
  rw [cellWidth_def, uniformMesh_apply, uniformMesh_apply, Fin.val_succ, Fin.val_castSucc]
  push_cast; ring

private lemma meshSize_uniformMesh {M : ℕ} (hM : 0 < M) :
    meshSize hM (uniformMesh M) = 1 / (M : ℝ) := by
  rw [meshSize_def]
  exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (cellWidth_uniformMesh M j).le)
    ((cellWidth_uniformMesh M ⟨0, hM⟩).symm.le.trans
      (Finset.le_sup' (cellWidth (uniformMesh M)) (Finset.mem_univ ⟨0, hM⟩)))

private lemma ae_restrict_Ioc_le_cell {M : ℕ} {x : Fin (M + 1) → ℝ} (j : Fin M) :
    volume.restrict (Set.Ioc (x j.castSucc) (x j.succ)) ≤
      volume.restrict (cellInterval x j : Set ℝ) := by
  rw [coe_cellInterval, restrict_Ioo_eq_restrict_Ioc]

private lemma ae_restrict_cell_le_Ioo {M : ℕ} {x : Fin (M + 1) → ℝ} (j : Fin M) :
    volume.restrict (cellInterval x j : Set ℝ) ≤
      volume.restrict (Set.Ioo (x j.castSucc) (x j.succ)) := by rw [coe_cellInterval]

private lemma brokenH1SemiNormSq_le_brokenH2NormSq {M : ℕ} {x : Fin (M + 1) → ℝ}
    (u : BrokenH2 x) : brokenH1SemiNormSq u ≤ brokenH2NormSq u := by
  rw [brokenH2NormSq_def]; linarith [brokenL2NormSq_nonneg u, brokenH2SemiNormSq_nonneg u]

private lemma brokenH1SemiNormSq_le_brokenEpsNormSq_one {M : ℕ} {x : Fin (M + 1) → ℝ}
    (u : BrokenH2 x) : brokenH1SemiNormSq u ≤ brokenEpsNormSq 1 u := by
  rw [brokenEpsNormSq_def, one_mul, brokenH1NormSq_def]; linarith [brokenL2NormSq_nonneg u]

private lemma intervalRep_eq_of_ae {a b : ℝ} (hab : a < b)
    (w : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hae : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] φ) :
    ∀ t ∈ Set.Icc a b,
      TauCeti.W1p.intervalRepresentativeL hab w (Set.projIcc a b hab.le t) = φ t := by
  intro t ht
  let wc : C(Set.Icc a b, ℝ) := ⟨fun s ↦ φ s.1, hφ.continuousOn.domRestrict⟩
  have hae' : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ wc (Set.projIcc a b hab.le s) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    rw [hs, Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hsI)]; rfl
  rw [(TauCeti.W1p.intervalRepresentativeL_eq_iff hab w wc).2 hae', Set.projIcc_of_mem hab.le ht]
  rfl

private lemma exists_brokenH2_of_hasDerivAt {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (g dg d2g : Fin M → ℝ → ℝ)
    (hg : ∀ j : Fin M, ContDiff ℝ 2 (g j))
    (hd1 : ∀ j : Fin M, ∀ t : ℝ, HasDerivAt (g j) (dg j t) t)
    (hd2 : ∀ j : Fin M, ∀ t : ℝ, HasDerivAt (dg j) (d2g j t) t) :
    ∃ u : BrokenH2 x,
      (∀ j : Fin M,
        TauCeti.Wkp.value 2 (u j) =ᵐ[volume.restrict (cellInterval x j : Set ℝ)] g j) ∧
      (∀ j : Fin M,
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) : ℝ → ℝ) =ᵐ[
          volume.restrict (cellInterval x j : Set ℝ)] dg j) ∧
      (∀ j : Fin M,
        (fun t ↦ TauCeti.Wkp.iteratedGradient 1 (u j) t 1) =ᵐ[
          volume.restrict (cellInterval x j : Set ℝ)] d2g j) ∧
      (∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ), cellRep hx u j t = g j t) ∧
      (∀ j : Fin M, leftTrace hx u j = g j (x j.castSucc)) ∧
      (∀ j : Fin M, rightTrace hx u j = g j (x j.succ)) ∧
      (∀ j : Fin M, leftDerivTrace hx u j = dg j (x j.castSucc)) ∧
      (∀ j : Fin M, rightDerivTrace hx u j = dg j (x j.succ)) ∧
      (∀ j : Fin M, ∀ t ∈ (cellInterval x j : Set ℝ),
        deriv (deriv (cellRep hx u j)) t = d2g j t) := by
  have hdg_eq : ∀ j : Fin M, deriv (g j) = dg j := fun j ↦ funext fun t ↦ (hd1 j t).deriv
  have hd2g_eq : ∀ j : Fin M, iteratedDeriv 2 (g j) = d2g j := fun j ↦ funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdg_eq j]; exact (hd2 j t).deriv
  have hdg_cont : ∀ j : Fin M, Continuous (dg j) := fun j ↦ by
    rw [← hdg_eq j]
    simpa only [iteratedDeriv_one] using (hg j).continuous_iteratedDeriv 1 (by norm_num)
  have hcell : ∀ j : Fin M, ∃ w : TauCeti.Wkp volume (cellInterval x j) 2 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (cellInterval x j : Set ℝ)] g j ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[
        volume.restrict (cellInterval x j : Set ℝ)] dg j ∧
      (fun t ↦ TauCeti.Wkp.iteratedGradient 1 w t 1) =ᵐ[
        volume.restrict (cellInterval x j : Set ℝ)] d2g j := by
    intro j
    have hmem : ∀ {φ : ℝ → ℝ}, Continuous φ →
        MemLp φ 2 (volume.restrict (Set.Ioo (x j.castSucc) (x j.succ))) := fun hφ ↦
      ContinuousOn.memLp_restrict_of_subset_isCompact hφ.continuousOn
        isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self 2
    have hderiv_cont : Continuous (deriv (g j)) := by rw [hdg_eq j]; exact hdg_cont j
    obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn
      (a := x j.castSucc) (b := x j.succ) (p := 2) (hg j).contDiffOn
      (hmem (hg j).continuous) (hmem hderiv_cont) (hmem ((hg j).continuous_iteratedDeriv' 2))
    exact ⟨w, hw0, (hw1.filter_mono (ae_mono (ae_restrict_cell_le_Ioo j))).trans
        (EventuallyEq.of_eq (hdg_eq j)),
      (hw2.filter_mono (ae_mono (ae_restrict_cell_le_Ioo j))).trans
        (EventuallyEq.of_eq (hd2g_eq j))⟩
  classical
  let u : BrokenH2 x := fun j ↦ (hcell j).choose
  have hspec := fun j ↦ (hcell j).choose_spec
  have hIoo_le : ∀ j : Fin M, volume.restrict (Set.Ioo (x j.castSucc) (x j.succ)) ≤
      volume.restrict (cellInterval x j : Set ℝ) := fun j ↦ by rw [coe_cellInterval]
  have hrep : ∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ), cellRep hx u j t = g j t := by
    intro j t ht; rw [cellRep_def]
    refine intervalRep_eq_of_ae (hx.apply_castSucc_lt_succ j) (TauCeti.Wkp.lowerOrder 1 (u j))
      (hg j).continuous ?_ t ht
    filter_upwards [(hspec j).1.filter_mono (ae_mono (hIoo_le j))] with s hs
    rw [TauCeti.Wkp.value_lowerOrder_one, hs]
  have hdrep : ∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      cellDerivRep hx u j t = dg j t := by
    intro j t ht; rw [cellDerivRep_def, TauCeti.Wkp.derivIntervalRepresentativeL_def]
    refine intervalRep_eq_of_ae (hx.apply_castSucc_lt_succ j)
      (TauCeti.Wkp.derivW1pL (x j.castSucc) (x j.succ) 2 (u j)) (hdg_cont j) ?_ t ht
    filter_upwards [(hspec j).2.1.filter_mono (ae_mono (hIoo_le j))] with s hs
    rw [TauCeti.Wkp.value_derivW1pL, hs]
  refine ⟨u, fun j ↦ (hspec j).1, fun j ↦ (hspec j).2.1, fun j ↦ (hspec j).2.2, hrep,
    fun j ↦ (cellRep_left hx u j).symm.trans
      (hrep j _ (Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le)),
    fun j ↦ (cellRep_right hx u j).symm.trans
      (hrep j _ (Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le)),
    fun j ↦ (cellDerivRep_left hx u j).symm.trans
      (hdrep j _ (Set.left_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le)),
    fun j ↦ (cellDerivRep_right hx u j).symm.trans
      (hdrep j _ (Set.right_mem_Icc.2 (hx.apply_castSucc_lt_succ j).le)),
    fun j t ht ↦ ?_⟩
  rw [coe_cellInterval] at ht
  have hnhds : cellRep hx u j =ᶠ[𝓝 t] g j := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hrep j s (Set.Ioo_subset_Icc_self hs)
  rw [hnhds.deriv.deriv_eq, hdg_eq j]; exact (hd2 j t).deriv

private lemma brokenH2_pde_of_contDiff {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    {hx : Order.IsStrictIntervalSubdivision x a b} {u : BrokenH2 x}
    {g d2g : Fin M → ℝ → ℝ} (eps : ℝ) (c f : ℝ → ℝ)
    (hval : ∀ j : Fin M,
      TauCeti.Wkp.value 2 (u j) =ᵐ[volume.restrict (cellInterval x j : Set ℝ)] g j)
    (hgrad2 : ∀ j : Fin M,
      (fun t ↦ TauCeti.Wkp.iteratedGradient 1 (u j) t 1) =ᵐ[
        volume.restrict (cellInterval x j : Set ℝ)] d2g j)
    (hrep : ∀ j : Fin M, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ), cellRep hx u j t = g j t)
    (hcrepd2 : ∀ j : Fin M, ∀ t ∈ (cellInterval x j : Set ℝ),
      deriv (deriv (cellRep hx u j)) t = d2g j t)
    (hpde : ∀ j : Fin M, ∀ t ∈ (cellInterval x j : Set ℝ),
      -eps * d2g j t + c t * g j t = f t) :
    (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
        c t * TauCeti.Wkp.value 2 (u j) t = f t) ∧
    (∀ j : Fin M, ∀ t ∈ (cellInterval x j : Set ℝ),
      -eps * deriv (deriv (cellRep hx u j)) t + c t * cellRep hx u j t = f t) := by
  refine ⟨fun j ↦ ?_, fun j t ht ↦ ?_⟩
  · filter_upwards [hval j, hgrad2 j,
      ae_restrict_mem (by rw [coe_cellInterval]; exact measurableSet_Ioo)] with t ht1 ht2 htI
    rw [ht1, ht2]; exact hpde j t htI
  · have htIoo : t ∈ Set.Ioo (x j.castSucc) (x j.succ) := by simpa only [coe_cellInterval] using ht
    rw [hcrepd2 j t ht, hrep j t (Set.Ioo_subset_Icc_self htIoo)]; exact hpde j t ht

private lemma brokenH1SemiNormSq_eq_sum_integral {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (dg : Fin M → ℝ → ℝ)
    (hdg : ∀ j : Fin M,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) : ℝ → ℝ) =ᵐ[
        volume.restrict (cellInterval x j : Set ℝ)] dg j) :
    brokenH1SemiNormSq u =
      ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), (dg j t) ^ 2 := by
  rw [brokenH1SemiNormSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_cell_gradient_sq_eq hx u j]
  have hle := (hx.apply_castSucc_lt_succ j).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  refine integral_congr_ae ?_
  filter_upwards [(hdg j).filter_mono (ae_mono (ae_restrict_Ioc_le_cell j))] with t ht; rw [ht]

/-! ### Section 1: Lemma 1 Statement Discrepancies (`appendix.tex:75-90`) -/

section Lemma1Errata

/-- **Statement discrepancy in Lemma 1 (`appendix.tex:75-90`) — missing `c ≥ 0` hypothesis:**
without requiring `c ≥ 0` on `Ω`, Lemma 1's stability estimate fails on `M = 1` cell
`x = ![0, 1]` with bounded `c ≡ -π² ∈ L^∞(0, 1)`, `f = 0`, and homogeneous boundary data
`p₀ = q₀ = 0`, via the nontrivial Dirichlet eigenfunction `u(t) = sin (π t)`. -/
theorem erratum_lemma1_missing_c_nonneg (C : ℝ) :
    ∃ (x : Fin 2 → ℝ) (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (c : ℝ → ℝ) (u : BrokenH2 x),
      x = ![0, 1] ∧
      c = (fun _ ↦ -(Real.pi ^ 2)) ∧
      MemLp c ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ j : Fin 1, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -(TauCeti.Wkp.iteratedGradient 1 (u j) t 1) + c t * TauCeti.Wkp.value 2 (u j) t = 0) ∧
      (∀ j : Fin 1, ∀ t ∈ (cellInterval x j : Set ℝ),
        -(deriv (deriv (cellRep hx u j)) t) + c t * cellRep hx u j t = 0) ∧
      leftBdyTrace hx Nat.one_pos u = 0 ∧
      rightBdyTrace hx Nat.one_pos u = 0 ∧
      C * (0 + (0 : ℝ) + 0 ^ 2 + 0 ^ 2) < brokenH2NormSq u := by
  let x : Fin 2 → ℝ := ![0, 1]
  have hx : Order.IsStrictIntervalSubdivision x 0 1 := strictSubdiv_two_zero_one
  let c : ℝ → ℝ := fun _ ↦ -(Real.pi ^ 2)
  let g : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.sin (Real.pi * t)
  let dg : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.pi * Real.cos (Real.pi * t)
  let d2g : Fin 1 → ℝ → ℝ := fun _ t ↦ -(Real.pi ^ 2) * Real.sin (Real.pi * t)
  have hd1 : ∀ j : Fin 1, ∀ t : ℝ, HasDerivAt (g j) (dg j t) t := fun _ t ↦
    ((Real.hasDerivAt_sin (Real.pi * t)).comp t
      (((hasDerivAt_id t).const_mul Real.pi).congr_deriv (mul_one _))).congr_deriv
      (by simp [dg, mul_comm])
  have hd2 : ∀ j : Fin 1, ∀ t : ℝ, HasDerivAt (dg j) (d2g j t) t := fun _ t ↦
    (((Real.hasDerivAt_cos (Real.pi * t)).comp t
      (((hasDerivAt_id t).const_mul Real.pi).congr_deriv (mul_one _))).const_mul Real.pi
      ).congr_deriv (by simp [d2g]; ring)
  obtain ⟨u, hval, _, hgrad2, hrep, hL, hR, _, _, hcrepd2⟩ :=
    exists_brokenH2_of_hasDerivAt hx g dg d2g
      (fun _ ↦ Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)) hd1 hd2
  have hpde := brokenH2_pde_of_contDiff (hx := hx) 1 c (fun _ ↦ 0) hval hgrad2 hrep hcrepd2
    fun j t _ ↦ by simp only [c, g, d2g]; ring
  have hpos : 0 < brokenH2NormSq u := by
    refine lt_of_le_of_ne (brokenH2NormSq_nonneg u) fun hzero ↦ ?_
    have hu0 : u = 0 := (brokenH2NormSq_eq_zero_iff u).mp hzero.symm
    have hhalf := hrep 0 (1 / 2) (by norm_num [x])
    have hsin : g 0 (1 / 2) = 1 := by
      dsimp only [g]; rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hu0, cellRep_zero, hsin] at hhalf
    norm_num at hhalf
  refine ⟨x, hx, c, u, rfl, rfl, memLp_const _,
    fun j ↦ by filter_upwards [hpde.1 j] with t ht; simpa only [neg_mul, one_mul] using ht,
    fun j t ht ↦ by simpa only [neg_mul, one_mul] using hpde.2 j t ht,
    by rw [leftBdyTrace_def, show (⟨0, Nat.one_pos⟩ : Fin 1) = 0 from rfl, hL 0]; simp [x, g],
    by rw [rightBdyTrace_def, show (⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ : Fin 1) = 0
        from rfl, hR 0]; simp [x, g],
    by simpa only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        using hpos⟩

private lemma exists_sinh_depends_on_c (C : ℝ) :
    ∃ (x : Fin 2 → ℝ) (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (K : ℝ) (c : ℝ → ℝ) (u : BrokenH2 x),
      x = ![0, 1] ∧
      0 < K ∧
      c = (fun _ ↦ K) ∧
      (∀ t, 0 < c t) ∧
      MemLp c ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ j : Fin 1, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -(TauCeti.Wkp.iteratedGradient 1 (u j) t 1) + c t * TauCeti.Wkp.value 2 (u j) t = 0) ∧
      (∀ j : Fin 1, ∀ t ∈ (cellInterval x j : Set ℝ),
        -(deriv (deriv (cellRep hx u j)) t) + c t * cellRep hx u j t = 0) ∧
      leftBdyTrace hx Nat.one_pos u = 0 ∧
      rightBdyTrace hx Nat.one_pos u = 1 ∧
      C * (0 + (0 : ℝ) + 0 ^ 2 + 1 ^ 2) < brokenH1SemiNormSq u := by
  let x : Fin 2 → ℝ := ![0, 1]
  have hx : Order.IsStrictIntervalSubdivision x 0 1 := strictSubdiv_two_zero_one
  let k : ℝ := max 1 (4 * max C 0 + 4)
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsinh_pos : 0 < Real.sinh k := Real.sinh_pos_iff.mpr hkpos
  let K : ℝ := k ^ 2; let c : ℝ → ℝ := fun _ ↦ K
  let g : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.sinh (k * t) / Real.sinh k
  let dg : Fin 1 → ℝ → ℝ := fun _ t ↦ k * Real.cosh (k * t) / Real.sinh k
  let d2g : Fin 1 → ℝ → ℝ := fun _ t ↦ K * Real.sinh (k * t) / Real.sinh k
  have hd1 : ∀ j : Fin 1, ∀ t : ℝ, HasDerivAt (g j) (dg j t) t := fun _ t ↦
    (((Real.hasDerivAt_sinh (k * t)).comp t
      (((hasDerivAt_id t).const_mul k).congr_deriv (mul_one k))).div_const (Real.sinh k)
      ).congr_deriv (by simp [dg]; ring)
  have hd2 : ∀ j : Fin 1, ∀ t : ℝ, HasDerivAt (dg j) (d2g j t) t := fun _ t ↦
    ((((Real.hasDerivAt_cosh (k * t)).comp t
      (((hasDerivAt_id t).const_mul k).congr_deriv (mul_one k))).const_mul k).div_const
      (Real.sinh k)).congr_deriv (by simp [d2g, K]; ring)
  obtain ⟨u, hval, hgrad1, hgrad2, hrep, hL, hR, _, _, hcrepd2⟩ :=
    exists_brokenH2_of_hasDerivAt hx g dg d2g
      (fun _ ↦ (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _) hd1 hd2
  have hpde := brokenH2_pde_of_contDiff (hx := hx) 1 c (fun _ ↦ 0) hval hgrad2 hrep hcrepd2
    fun j t _ ↦ by simp only [c, g, d2g]; ring
  have hbound_pt : ∀ t : ℝ, k * Real.exp (k * (t - 1)) ≤ dg 0 t := fun t ↦ by
    have hcosh : Real.exp (k * t) ≤ 2 * Real.cosh (k * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(k * t))]
    have hsinh : 2 * Real.sinh k ≤ Real.exp k := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-k)]
    have h1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcosh hkpos.le)
      (by positivity) hsinh
    have hexp_eq : k * Real.exp (k * t) / Real.exp k = k * Real.exp (k * (t - 1)) := by
      rw [mul_div_assoc, ← Real.exp_sub]; ring_nf
    have hrat_eq : k * (2 * Real.cosh (k * t)) / (2 * Real.sinh k) = dg 0 t := by
      dsimp only [dg]; field_simp [hsinh_pos.ne']
    linarith
  have hsq_pt : ∀ t : ℝ, k ^ 2 * Real.exp (2 * k * (t - 1)) ≤ (dg 0 t) ^ 2 := fun t ↦ by
    have h1 := pow_le_pow_left₀ (by positivity) (hbound_pt t) 2
    have h2 : (k * Real.exp (k * (t - 1))) ^ 2 = k ^ 2 * Real.exp (2 * k * (t - 1)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    linarith
  have hint_lb : k / 4 ≤ ∫ t in (0 : ℝ)..1, (dg 0 t) ^ 2 := by
    have hcont1 : Continuous (fun t : ℝ ↦ k ^ 2 * Real.exp (2 * k * (t - 1))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))
    have hcont2 : Continuous (fun t : ℝ ↦ (dg 0 t) ^ 2) :=
      ((continuous_const.mul (Real.continuous_cosh.comp
        (continuous_const.mul continuous_id))).div_const _).pow 2
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hcont1.intervalIntegrable (μ := volume) 0 1)
      (hcont2.intervalIntegrable (μ := volume) 0 1) fun t _ ↦ hsq_pt t
    have hanti : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (k / 2) * Real.exp (2 * k * (s - 1)))
        (k ^ 2 * Real.exp (2 * k * (t - 1))) t := fun t ↦
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * k * (s - 1)) (2 * k) t :=
        (((hasDerivAt_id t).sub_const 1).const_mul (2 * k)).congr_deriv (mul_one (2 * k))
      (((Real.hasDerivAt_exp (2 * k * (t - 1))).comp t hlin).const_mul (k / 2)).congr_deriv
        (by field_simp)
    have heval : ∫ t in (0 : ℝ)..1, k ^ 2 * Real.exp (2 * k * (t - 1)) =
        (k / 2) * (1 - Real.exp (-2 * k)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hanti t)
        (hcont1.intervalIntegrable (μ := volume) 0 1), sub_self, mul_zero, Real.exp_zero, mul_one,
        show 2 * k * ((0 : ℝ) - 1) = -2 * k by ring]; ring
    have hexp2 : Real.exp (-2 * k) ≤ 1 / 2 := by
      have hk1 : 1 ≤ k := le_max_left _ _
      have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hneg : Real.exp (-2 * k) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg] at hneg
      have hinv : (Real.exp 2)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 2)]; linarith
      linarith
    nlinarith
  have hsemi : k / 4 ≤ brokenH1SemiNormSq u := by
    rw [brokenH1SemiNormSq_eq_sum_integral hx u dg hgrad1, Fin.sum_univ_one]
    simpa [x] using hint_lb
  refine ⟨x, hx, K, c, u, rfl, sq_pos_of_pos hkpos, rfl, fun _ ↦ sq_pos_of_pos hkpos,
    memLp_const _,
    fun j ↦ by filter_upwards [hpde.1 j] with t ht; simpa only [neg_mul, one_mul] using ht,
    fun j t ht ↦ by simpa only [neg_mul, one_mul] using hpde.2 j t ht,
    by rw [leftBdyTrace_def, show (⟨0, Nat.one_pos⟩ : Fin 1) = 0 from rfl, hL 0]; simp [x, g],
    by rw [rightBdyTrace_def, show (⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ : Fin 1) = 0
        from rfl, hR 0]; simp [x, g, hsinh_pos.ne'],
    by have hk_ge : 4 * max C 0 + 4 ≤ k := le_max_right _ _
       have hC_le : C ≤ max C 0 := le_max_left _ _; linarith⟩

/-- **Statement discrepancy in Lemma 1 (`appendix.tex:75-90`) — dependence of `C` on `c`:**
even when `c > 0` is a strictly positive constant on `M = 1` cell `x = ![0, 1]`, no constant
`C` independent of `c` can bound `brokenH2NormSq u`, as shown by `u(t) = sinh (k t) / sinh k`
with `c ≡ k²` and `k → ∞`. -/
theorem erratum_lemma1_depends_on_c (C : ℝ) :
    ∃ (x : Fin 2 → ℝ) (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (K : ℝ) (c : ℝ → ℝ) (u : BrokenH2 x),
      x = ![0, 1] ∧
      0 < K ∧
      c = (fun _ ↦ K) ∧
      (∀ t, 0 < c t) ∧
      MemLp c ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ j : Fin 1, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -(TauCeti.Wkp.iteratedGradient 1 (u j) t 1) + c t * TauCeti.Wkp.value 2 (u j) t = 0) ∧
      (∀ j : Fin 1, ∀ t ∈ (cellInterval x j : Set ℝ),
        -(deriv (deriv (cellRep hx u j)) t) + c t * cellRep hx u j t = 0) ∧
      leftBdyTrace hx Nat.one_pos u = 0 ∧
      rightBdyTrace hx Nat.one_pos u = 1 ∧
      C * (0 + (0 : ℝ) + 0 ^ 2 + 1 ^ 2) < brokenH2NormSq u := by
  obtain ⟨x, hx, K, c, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_sinh_depends_on_c C
  exact ⟨x, hx, K, c, u, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    lt_of_lt_of_le h10 (brokenH1SemiNormSq_le_brokenH2NormSq u)⟩

private lemma exists_ramp_depends_on_M (C : ℝ) :
    ∃ (M : ℕ) (hM : 2 ≤ M) (x : Fin (M + 1) → ℝ)
      (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (c f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (aJump bJump : Fin (M - 1) → ℝ) (u : BrokenH2 x),
      c = (fun _ ↦ 1) ∧
      MemLp c ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      x = uniformMesh M ∧
      aJump = (fun _ ↦ 1) ∧
      bJump = (fun _ ↦ 0) ∧
      ‖hf.toLp f‖ ^ 2 ≤ 1 ∧
      (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -(TauCeti.Wkp.iteratedGradient 1 (u j) t 1) + c t * TauCeti.Wkp.value 2 (u j) t = f t) ∧
      (∀ j : Fin M, ∀ t ∈ (cellInterval x j : Set ℝ),
        -(deriv (deriv (cellRep hx u j)) t) + c t * cellRep hx u j t = f t) ∧
      (∀ i : Fin (M - 1), interiorJump hx u i = aJump i ∧ interiorDerivJump hx u i = bJump i) ∧
      leftBdyTrace hx (lt_of_lt_of_le Nat.zero_lt_two hM) u = 0 ∧
      rightBdyTrace hx (lt_of_lt_of_le Nat.zero_lt_two hM) u = 0 ∧
      C * (‖hf.toLp f‖ ^ 2 + ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2) + 0 ^ 2 + 0 ^ 2) <
        brokenH1SemiNormSq u := by
  let M : ℕ := Nat.ceil (max C 0) + 3
  have hM : 2 ≤ M := by omega
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_two hM
  let x : Fin (M + 1) → ℝ := uniformMesh M
  have hx : Order.IsStrictIntervalSubdivision x 0 1 := strictSubdiv_uniformMesh hMpos
  let c : ℝ → ℝ := fun _ ↦ 1
  let g : Fin M → ℝ → ℝ := fun j t ↦ (j.val : ℝ) - ((M : ℝ) - 1) * t
  let dg : Fin M → ℝ → ℝ := fun _ _ ↦ -((M : ℝ) - 1)
  let d2g : Fin M → ℝ → ℝ := fun _ _ ↦ 0
  have hd1 : ∀ j : Fin M, ∀ t : ℝ, HasDerivAt (g j) (dg j t) t := fun j t ↦
    ((hasDerivAt_const t (j.val : ℝ)).sub
      (((hasDerivAt_id t).const_mul ((M : ℝ) - 1)).congr_deriv (mul_one _))).congr_deriv
      (by simp [dg])
  have hd2 : ∀ j : Fin M, ∀ t : ℝ, HasDerivAt (dg j) (d2g j t) t := fun j t ↦
    (hasDerivAt_const t (-((M : ℝ) - 1)) : HasDerivAt (dg j) (d2g j t) t)
  obtain ⟨u, hval, hgrad1, hgrad2, hrep, hL, hR, hLd, hRd, hcrepd2⟩ :=
    exists_brokenH2_of_hasDerivAt hx g dg d2g
      (fun j ↦ contDiff_const.sub (contDiff_const.mul contDiff_id)) hd1 hd2
  let f : ℝ → ℝ := fun t ↦ ∑ j : Fin M, Set.indicator (cellInterval x j : Set ℝ) (g j) t
  have hf_cell : ∀ j : Fin M, ∀ t ∈ (cellInterval x j : Set ℝ), f t = g j t := fun j t ht ↦ by
    change ∑ k : Fin M, Set.indicator (cellInterval x k : Set ℝ) (g k) t = g j t
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (pairwiseDisjoint_cellInterval hx (Set.mem_univ k) (Set.mem_univ j)
        hkj).symm ht) (g k)) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    exact Set.indicator_of_mem ht (g j)
  have hf_meas : Measurable f := Finset.measurable_sum Finset.univ fun j _ ↦
    (continuous_const.sub (continuous_const.mul continuous_id)).measurable.indicator
      (by rw [coe_cellInterval]; exact measurableSet_Ioo)
  have hMreal : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hMpos).ne'
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hf_bd : ∀ t : ℝ, |f t| ≤ 1 := fun t ↦ by
    by_cases hex : ∃ j : Fin M, t ∈ (cellInterval x j : Set ℝ)
    · obtain ⟨j, hj⟩ := hex
      rw [hf_cell j t hj]; rw [coe_cellInterval] at hj; dsimp only [x] at hj
      rw [uniformMesh_apply, uniformMesh_apply, Fin.val_castSucc, Fin.val_succ] at hj
      have hM1 : 0 ≤ (M : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hMpos)
      have h1 : -((M : ℝ) - 1) * t ≤ -((M : ℝ) - 1) * ((j.val : ℝ) / (M : ℝ)) := by nlinarith [hj.1]
      have h2 : (j.val : ℝ) - ((M : ℝ) - 1) * ((j.val : ℝ) / (M : ℝ)) = (j.val : ℝ) / (M : ℝ) := by
        field_simp [hMposR.ne']; ring
      have h3 : (j.val : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMposR).mpr (by exact_mod_cast j.isLt.le)
      have h4 : -((M : ℝ) - 1) * (((j.val + 1 : ℕ) : ℝ) / (M : ℝ)) ≤ -((M : ℝ) - 1) * t := by
        nlinarith [hj.2]
      have h5 : (j.val : ℝ) - ((M : ℝ) - 1) * (((j.val + 1 : ℕ) : ℝ) / (M : ℝ)) =
          ((j.val : ℝ) + 1 - (M : ℝ)) / (M : ℝ) := by push_cast; field_simp [hMposR.ne']; ring
      have h6 : -1 ≤ ((j.val : ℝ) + 1 - (M : ℝ)) / (M : ℝ) := by
        rw [le_div_iff₀ hMposR]; linarith [(Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)]
      exact abs_le.mpr ⟨by dsimp only [g]; linarith, by dsimp only [g]; linarith⟩
    · push Not at hex
      rw [show f t = 0 from Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hex j) (g j),
        abs_zero]; exact zero_le_one
  have hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    MemLp.of_bound hf_meas.aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by simpa only [Real.norm_eq_abs] using hf_bd t)
  have hf_norm_le : ‖hf.toLp f‖ ^ 2 ≤ 1 := by
    have h1 := MemLp.norm_toLp_le_measureReal_rpow_mul (μ := volume) (s := Set.Ioo (0 : ℝ) 1)
      (p := 2) (by norm_num) (by simp) hf
      (ae_of_all _ fun t ↦ by simpa only [Real.norm_eq_abs] using hf_bd t)
    have hvol : (volume : Measure ℝ).real (Set.Ioo (0 : ℝ) 1) = 1 := by simp [measureReal_def]
    rw [hvol, Real.one_rpow, mul_one] at h1; nlinarith [norm_nonneg (hf.toLp f)]
  have hpde := brokenH2_pde_of_contDiff (hx := hx) 1 c f hval hgrad2 hrep hcrepd2
    fun j t ht ↦ by rw [hf_cell j t ht]; simp only [c, g, d2g]; ring
  let aJump : Fin (M - 1) → ℝ := fun _ ↦ 1
  let bJump : Fin (M - 1) → ℝ := fun _ ↦ 0
  have hsemi : brokenH1SemiNormSq u = ((M : ℝ) - 1) ^ 2 := by
    rw [brokenH1SemiNormSq_eq_sum_integral hx u dg hgrad1]
    have hterm : ∀ j : Fin M,
        ∫ t in (x j.castSucc)..(x j.succ), (dg j t) ^ 2 = ((M : ℝ) - 1) ^ 2 / (M : ℝ) := by
      intro j; simp only [dg, neg_sq, intervalIntegral.integral_const, smul_eq_mul]
      rw [show x j.succ - x j.castSucc = 1 / (M : ℝ) by
        rw [← cellWidth_def]; exact cellWidth_uniformMesh M j]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hMreal]
  refine ⟨M, hM, x, hx, c, f, hf, aJump, bJump, u, rfl, memLp_const _, rfl, rfl, rfl,
    hf_norm_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; filter_upwards [hpde.1 j] with t ht; simpa only [neg_mul, one_mul] using ht
  · intro j t ht; simpa only [neg_mul, one_mul] using hpde.2 j t ht
  · intro i; constructor
    · rw [interiorJump_def, hL (interiorRightCell i), hR (interiorLeftCell i)]
      change g (interiorRightCell i) (uniformMesh M (interiorRightCell i).castSucc) -
        g (interiorLeftCell i) (uniformMesh M (interiorLeftCell i).succ) = aJump i
      rw [interiorRightCell_castSucc, interiorLeftCell_succ, interiorRightCell_def,
        interiorLeftCell_def]; dsimp only [g, aJump]; push_cast; ring
    · rw [interiorDerivJump_def, hLd (interiorRightCell i), hRd (interiorLeftCell i)]
      simp [dg, bJump]
  · rw [leftBdyTrace_def, hL ⟨0, hMpos⟩]; simp [x, uniformMesh_apply, g]
  · rw [rightBdyTrace_def, hR ⟨M - 1, Nat.sub_lt hMpos Nat.one_pos⟩]
    change (Fin.val ⟨M - 1, _⟩ : ℝ) - ((M : ℝ) - 1) * (((M - 1 + 1 : ℕ) : ℝ) / (M : ℝ)) = 0
    rw [show M - 1 + 1 = M by omega, Fin.val_mk,
      Nat.cast_sub (Nat.one_le_of_lt hMpos), Nat.cast_one, div_self hMreal]; ring
  · have hsumJ : ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2) = (M : ℝ) - 1 := by
      simp only [aJump, bJump, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (Nat.one_le_of_lt hMpos), Nat.cast_one]
    rw [hsumJ, hsemi]
    have hsum_nn : 0 ≤ ‖hf.toLp f‖ ^ 2 + ((M : ℝ) - 1) + 0 ^ 2 + 0 ^ 2 := by
      have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
      nlinarith [sq_nonneg ‖hf.toLp f‖]
    have hrhs_le : C * (‖hf.toLp f‖ ^ 2 + ((M : ℝ) - 1) + 0 ^ 2 + 0 ^ 2) ≤ max C 0 * (M : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hsum_nn).trans
        (mul_le_mul_of_nonneg_left (by linarith) (le_max_right C 0))
    have hceil : max C 0 ≤ (M : ℝ) - 3 := by
      have := Nat.le_ceil (max C 0)
      have hMeq : (M : ℝ) = (Nat.ceil (max C 0) : ℝ) + 3 := by simp only [M]; push_cast; ring
      linarith
    have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
    nlinarith

/-- **Statement discrepancy in Lemma 1 (`appendix.tex:75-90`) — dependence of `C` on `M`:**
even with `c ≡ 1 > 0` fixed on `[0, 1]`, no constant `C` independent of the cell count `M` can
bound `brokenH2NormSq u`, as shown by the piecewise affine sawtooth `u_j(t) = j - (M - 1) t`
solving `-u'' + u = u` with `[u] = 1`, `[u'] = 0`, `‖f‖_{L²} ≤ 1`, and
`brokenH2NormSq u ≥ (M - 1)²`. -/
theorem erratum_lemma1_depends_on_M (C : ℝ) :
    ∃ (M : ℕ) (hM : 2 ≤ M) (x : Fin (M + 1) → ℝ)
      (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (c f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (aJump bJump : Fin (M - 1) → ℝ) (u : BrokenH2 x),
      c = (fun _ ↦ 1) ∧
      MemLp c ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ k : Fin (M + 1), x k = (k.val : ℝ) / (M : ℝ)) ∧
      aJump = (fun _ ↦ 1) ∧
      bJump = (fun _ ↦ 0) ∧
      ‖hf.toLp f‖ ^ 2 ≤ 1 ∧
      (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -(TauCeti.Wkp.iteratedGradient 1 (u j) t 1) + c t * TauCeti.Wkp.value 2 (u j) t = f t) ∧
      (∀ j : Fin M, ∀ t ∈ (cellInterval x j : Set ℝ),
        -(deriv (deriv (cellRep hx u j)) t) + c t * cellRep hx u j t = f t) ∧
      (∀ i : Fin (M - 1), interiorJump hx u i = aJump i ∧ interiorDerivJump hx u i = bJump i) ∧
      leftBdyTrace hx (lt_of_lt_of_le Nat.zero_lt_two hM) u = 0 ∧
      rightBdyTrace hx (lt_of_lt_of_le Nat.zero_lt_two hM) u = 0 ∧
      C * (‖hf.toLp f‖ ^ 2 + ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2) + 0 ^ 2 + 0 ^ 2) <
        brokenH2NormSq u := by
  obtain ⟨M, hM, x, hx, c, f, hf, aJump, bJump, u, hc, hcm, hx_eq, ha, hb, hfn, hpde1, hpde2,
    hjmp, hL, hR, hlt⟩ := exists_ramp_depends_on_M C
  exact ⟨M, hM, x, hx, c, f, hf, aJump, bJump, u, hc, hcm,
    fun k ↦ by rw [hx_eq, uniformMesh_apply], ha, hb, hfn, hpde1, hpde2, hjmp, hL, hR,
    lt_of_lt_of_le hlt (brokenH1SemiNormSq_le_brokenH2NormSq u)⟩

end Lemma1Errata

/-! ### Section 2: Theorem 1 Statement Discrepancies (`anonymous-submission-latex-2025.tex`) -/

section Theorem1Errata

private lemma localReconstruct1D_zero_zero_zero (y₀ y₁ α β y : ℝ) :
    localReconstruct1D y₀ y₁ 0 0 α β (fun _ ↦ 0) y = α + β * y := by
  rw [localReconstruct1D_def, localBasis1_zero_zero, localBasis2_zero_zero, localParticular_def]
  simp

/-- **Statement discrepancy in Theorem 1 (`anonymous-submission-latex-2025.tex:325-334`,
Eq. `\eqref{eq4-1}`) — constant `C` cannot be independent of `h`:**
with `M = 2 K` uniform cells of size `h = 1 / (2 K)`, interface `Γ` at `1/2`, `c = 0`, `f = 0`,
`gD = gN = 0`, and `uExact = 0`, a piecewise linear Eq. `\eqref{eq3-3}`–`\eqref{eq3-4}`
reconstruction `uApprox` satisfies `lossB = 0`, `lossJ = 0`, and `lossC = 2 K - 2`, while
`brokenH2Norm (uApprox - 0) ≥ 2 K - 2`, so `C √(lossC)` is eventually dominated by
`brokenH2Norm (uApprox - 0)` as `K → ∞`. -/
theorem erratum_thm1_depends_on_h (C : ℝ) :
    ∃ (K : ℕ), 2 ≤ K ∧ ∃ (hM : 0 < 2 * K) (x : Fin (2 * K + 1) → ℝ)
      (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (Γ XC : Finset (Fin (2 * K - 1))) (α β : Fin (2 * K) → ℝ)
      (uApprox : BrokenH2 x),
      meshSize hM x = 1 / ((2 * K : ℕ) : ℝ) ∧
      (∀ k : Fin (2 * K + 1), x k = (k.val : ℝ) / ((2 * K : ℕ) : ℝ)) ∧
      (∀ i ∈ Γ, interiorNode x i = 1 / 2) ∧
      XC = Finset.univ \ Γ ∧
      (∀ j : Fin (2 * K),
        TauCeti.Wkp.value 2 (uApprox j) =ᵐ[volume.restrict (cellInterval x j : Set ℝ)]
          localReconstruct1D (x j.castSucc) (x j.succ) 0 0 (α j) (β j) (fun _ ↦ 0)) ∧
      (∀ j : Fin (2 * K), ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
        cellRep hx uApprox j t =
          localReconstruct1D (x j.castSucc) (x j.succ) 0 0 (α j) (β j) (fun _ ↦ 0) t) ∧
      lossB hx hM uApprox = 0 ∧
      lossJ hx Γ (fun _ ↦ 0) (fun _ ↦ 0) uApprox = 0 ∧
      lossC hx XC uApprox = 2 * (K : ℝ) - 2 ∧
      C * (meshSize hM x ^ 2 *
          (0 + interfaceSupNorm x Γ (fun _ ↦ 0) + interfaceSupNorm x Γ (fun _ ↦ 0))) +
        C * Real.sqrt (lossC hx XC uApprox + lossB hx hM uApprox +
          lossJ hx Γ (fun _ ↦ 0) (fun _ ↦ 0) uApprox) <
        brokenH2Norm (uApprox - (0 : BrokenH2 x)) := by
  let K : ℕ := Nat.ceil ((max C 0) ^ 2) + 2
  have hK : 2 ≤ K := by omega
  let M : ℕ := 2 * K
  have hM : 0 < M := by omega
  let x : Fin (M + 1) → ℝ := uniformMesh M
  have hx : Order.IsStrictIntervalSubdivision x 0 1 := strictSubdiv_uniformMesh hM
  let mid : Fin (M - 1) := ⟨K - 1, by omega⟩
  let Γ : Finset (Fin (M - 1)) := {mid}
  let XC : Finset (Fin (M - 1)) := Finset.univ \ Γ
  let α : Fin M → ℝ := fun j ↦ if j.val < K then (j.val : ℝ) else (j.val : ℝ) - 1
  let β : Fin M → ℝ := fun _ ↦ -(2 * (K : ℝ) - 2)
  let g : Fin M → ℝ → ℝ := fun j t ↦
    localReconstruct1D (x j.castSucc) (x j.succ) 0 0 (α j) (β j) (fun _ ↦ 0) t
  have hg_eq : ∀ j : Fin M, ∀ t : ℝ, g j t = α j + β j * t :=
    fun j t ↦ localReconstruct1D_zero_zero_zero (x j.castSucc) (x j.succ) (α j) (β j) t
  have hg : ∀ j : Fin M, ContDiff ℝ 2 (g j) := fun j ↦ by
    rw [show g j = fun t ↦ α j + β j * t from funext (hg_eq j)]
    exact contDiff_const.add (contDiff_const.mul contDiff_id)
  have hd1 : ∀ j : Fin M, ∀ t : ℝ, HasDerivAt (g j) (β j) t := fun j t ↦ by
    rw [show g j = fun s ↦ α j + β j * s from funext (hg_eq j)]
    exact ((hasDerivAt_const t (α j)).add
      (((hasDerivAt_id t).const_mul (β j)).congr_deriv (mul_one _))).congr_deriv (by simp)
  obtain ⟨u, hval, hgrad1, _, hrep, hL, hR, hLd, hRd, _⟩ :=
    exists_brokenH2_of_hasDerivAt hx g (fun j _ ↦ β j) (fun _ _ ↦ 0) hg hd1
      (fun j t ↦ hasDerivAt_const t (β j))
  have hMreal : (M : ℝ) = 2 * (K : ℝ) := by simp only [M]; push_cast; ring
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmid_val : interiorNode x mid = 1 / 2 := by
    rw [interiorNode_def]
    change uniformMesh M ⟨mid.val + 1, _⟩ = 1 / 2
    rw [uniformMesh_apply, show (⟨mid.val + 1, _⟩ : Fin (M + 1)).val = K by dsimp [mid]; omega,
      hMreal]
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    field_simp [hKpos.ne']
  have hlossB : lossB hx hM u = 0 := by
    rw [lossB_eq_zero_iff]; constructor
    · rw [leftBdyTrace_def, hL ⟨0, hM⟩, hg_eq]; simp [x, uniformMesh_apply, α]
    · rw [rightBdyTrace_def, hR ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩, hg_eq]
      have hnot : ¬ (M - 1 < K) := by omega
      have hlast : x (⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ : Fin M).succ = 1 := by
        change uniformMesh M _ = 1; rw [uniformMesh_apply, Fin.val_succ]
        simp [show M - 1 + 1 = M by omega, hMpos.ne']
      have hm1 : ((M - 1 : ℕ) : ℝ) = 2 * (K : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_of_lt hM), Nat.cast_one, hMreal]
      dsimp only [α, β]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hlast, hm1]; ring
  have hlossJ : lossJ hx Γ (fun _ ↦ 0) (fun _ ↦ 0) u = 0 := by
    rw [lossJ_eq_zero_iff]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; constructor
    · rw [interiorJump_def, hL (interiorRightCell mid), hR (interiorLeftCell mid), hg_eq, hg_eq]
      have hnode_l : x (interiorLeftCell mid).succ = 1 / 2 := by
        simpa only [interiorLeftCell_succ, ← interiorNode_def] using hmid_val
      have hnode_r : x (interiorRightCell mid).castSucc = 1 / 2 := by
        simpa only [interiorRightCell_castSucc, ← interiorNode_def] using hmid_val
      have hl_val : (interiorLeftCell mid).val = K - 1 := by simp [interiorLeftCell_def, mid]
      have hr_val : (interiorRightCell mid).val = K := by simp [interiorRightCell_def, mid]; omega
      dsimp only [α, β]
      rw [hnode_l, hnode_r, hl_val, hr_val,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl K)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : K - 1 < K) h),
        Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring
    · rw [interiorDerivJump_def, hLd (interiorRightCell mid), hRd (interiorLeftCell mid)]
      simp [β]
  have hlossC : lossC hx XC u = 2 * (K : ℝ) - 2 := by
    rw [lossC_def]
    have hterm : ∀ i ∈ XC, interiorJump hx u i ^ 2 + interiorDerivJump hx u i ^ 2 = 1 := by
      intro i hi
      have hne : i ≠ mid := by
        simp only [XC, Finset.mem_sdiff, Finset.mem_univ, Γ, Finset.mem_singleton, true_and] at hi
        exact hi
      have hdj : interiorDerivJump hx u i = 0 := by
        rw [interiorDerivJump_def, hLd (interiorRightCell i), hRd (interiorLeftCell i)]; ring
      have hijmp : interiorJump hx u i = 1 := by
        rw [interiorJump_def, hL (interiorRightCell i), hR (interiorLeftCell i), hg_eq, hg_eq,
          show x (interiorRightCell i).castSucc = x (interiorLeftCell i).succ from rfl]
        have hlt_or_gt : i.val < K - 1 ∨ K - 1 < i.val := by
          have : i.val ≠ mid.val := fun h ↦ hne (Fin.ext h)
          dsimp [mid] at this; omega
        have hl_val : (interiorLeftCell i).val = i.val := by simp [interiorLeftCell_def]
        have hr_val : (interiorRightCell i).val = i.val + 1 := by simp [interiorRightCell_def]
        dsimp only [α, β]; rw [hl_val, hr_val]
        rcases hlt_or_gt with hlt | hgt
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i.val + 1 < K) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i.val < K) h)]; push_cast; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; push_cast; ring
      rw [hijmp, hdj]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : XC.card = 2 * K - 2 := by
      rw [show XC = Finset.univ \ {mid} from rfl, Finset.card_sdiff]
      simp only [Finset.inter_univ, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, M]
      omega
    rw [hcard, Nat.cast_sub (by omega : 2 ≤ 2 * K)]; push_cast; ring
  have hsemi : brokenH1SemiNormSq u = (2 * (K : ℝ) - 2) ^ 2 := by
    rw [brokenH1SemiNormSq_eq_sum_integral hx u (fun j _ ↦ β j) hgrad1]
    have hterm : ∀ j : Fin M,
        ∫ _ in (x j.castSucc)..(x j.succ), (β j) ^ 2 = (2 * (K : ℝ) - 2) ^ 2 / (M : ℝ) := by
      intro j; rw [intervalIntegral.integral_const, smul_eq_mul,
        show x j.succ - x j.castSucc = 1 / (M : ℝ) by
          rw [← cellWidth_def]; exact cellWidth_uniformMesh M j]; simp only [β]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hMpos.ne']
  have hnorm_lb : 2 * (K : ℝ) - 2 ≤ brokenH2Norm (u - (0 : BrokenH2 x)) := by
    rw [sub_zero, brokenH2Norm_def]
    exact Real.le_sqrt_of_sq_le (hsemi ▸ brokenH1SemiNormSq_le_brokenH2NormSq u)
  refine ⟨K, hK, hM, x, hx, Γ, XC, α, β, u, meshSize_uniformMesh hM, fun k ↦ uniformMesh_apply M k,
    fun i hi ↦ by rw [Finset.mem_singleton] at hi; rw [hi, hmid_val], rfl, hval, hrep,
    hlossB, hlossJ, hlossC, ?_⟩
  rw [hlossC, hlossB, hlossJ, add_zero, add_zero]
  have hsup0 : interfaceSupNorm x Γ (fun _ ↦ 0) = 0 := by simp [interfaceSupNorm_def, Γ]
  rw [hsup0, add_zero, add_zero, mul_zero, mul_zero, zero_add]
  have hK2pos : 0 < 2 * (K : ℝ) - 2 := by
    have h2K : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hsq_lt : (max C 0) ^ 2 < 2 * (K : ℝ) - 2 := by
    have := Nat.le_ceil ((max C 0) ^ 2)
    have hKe : (K : ℝ) = (Nat.ceil ((max C 0) ^ 2) : ℝ) + 2 := by simp only [K]; push_cast; ring
    linarith [sq_nonneg (max C 0)]
  have hsqrt_pos := Real.sqrt_pos.mpr hK2pos
  have hC_lt : C * Real.sqrt (2 * (K : ℝ) - 2) < 2 * (K : ℝ) - 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) hsqrt_pos.le).trans_lt
      ((mul_lt_mul_of_pos_right (Real.lt_sqrt_of_sq_lt hsq_lt) hsqrt_pos).trans_eq
        (Real.mul_self_sqrt hK2pos.le))
  linarith

private def twoDimSquareCell (N : ℕ) (j : Fin N × Fin N) : Set (EuclideanSpace ℝ (Fin 2)) :=
  let h : ℝ := 1 / (N : ℝ)
  {z | z 0 ∈ Set.Ioo ((j.1.val : ℝ) * h) (((j.1.val + 1 : ℕ) : ℝ) * h) ∧
       z 1 ∈ Set.Ioo ((j.2.val : ℝ) * h) (((j.2.val + 1 : ℕ) : ℝ) * h)}

private lemma isOpen_twoDimSquareCell (N : ℕ) (j : Fin N × Fin N) :
    IsOpen (twoDimSquareCell N j) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)

private lemma twoDimSquareCell_subset_closedBall {N : ℕ} (hN : 1 ≤ N) (j : Fin N × Fin N) :
    twoDimSquareCell N j ⊆ Metric.closedBall 0 2 := by
  intro z hz
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbound : ∀ (idx : Fin N) (w : ℝ),
      w ∈ Set.Ioo ((idx.val : ℝ) * (1 / (N : ℝ))) (((idx.val + 1 : ℕ) : ℝ) * (1 / (N : ℝ))) →
      0 < w ∧ w < 1 := fun idx w hw ↦
    ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hNpos.le)) hw.1,
      lt_of_lt_of_le hw.2 (by rw [mul_one_div, div_le_one hNpos]; exact_mod_cast idx.isLt)⟩
  obtain ⟨hz0_lb, hz0_ub⟩ := hbound j.1 (z 0) hz.1
  obtain ⟨hz1_lb, hz1_ub⟩ := hbound j.2 (z 1) hz.2
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖z‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith
  nlinarith [norm_nonneg z]

private lemma integral_twoDimSquareCell_sub_sq_ge {N : ℕ} (hN : 1 ≤ N)
    (j : Fin N × Fin N) (F₀ : ℝ) :
    (1 / (N : ℝ)) ^ 4 / 12 ≤ ∫ z in twoDimSquareCell N j, (F₀ - z 0) ^ 2 := by
  let h : ℝ := 1 / (N : ℝ)
  have hhpos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  let a₀ : ℝ := (j.1.val : ℝ) * h; let b₀ : ℝ := ((j.1.val + 1 : ℕ) : ℝ) * h
  let a₁ : ℝ := (j.2.val : ℝ) * h; let b₁ : ℝ := ((j.2.val + 1 : ℕ) : ℝ) * h
  have hb₀_eq : b₀ = a₀ + h := by dsimp [a₀, b₀]; push_cast; ring
  have hb₁_eq : b₁ = a₁ + h := by dsimp [a₁, b₁]; push_cast; ring
  have ha₀b₀ : a₀ ≤ b₀ := by rw [hb₀_eq]; linarith
  have ha₁b₁ : a₁ ≤ b₁ := by rw [hb₁_eq]; linarith
  let Φ : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hΦ_pre : Φ ⁻¹' (twoDimSquareCell N j) = Set.Ioo a₀ b₀ ×ˢ Set.Ioo a₁ b₁ := by
    ext p; simp only [Set.mem_preimage, Set.mem_prod, twoDimSquareCell, Set.mem_ofPred_eq, Φ,
      MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.finTwoArrow_symm_apply]; rfl
  have hint_eq : ∫ z in twoDimSquareCell N j, (F₀ - z 0) ^ 2 =
      ∫ p in (Set.Ioo a₀ b₀) ×ˢ (Set.Ioo a₁ b₁), (F₀ - p.1) ^ 2 * (1 : ℝ) := by
    rw [← hΦ_mp.setIntegral_preimage_emb Φ.measurableEmbedding (fun z ↦ (F₀ - z 0) ^ 2)
      (twoDimSquareCell N j), hΦ_pre]
    simp_rw [show ∀ p : ℝ × ℝ, Φ p 0 = p.1 from fun _ ↦ rfl, mul_one]
  rw [hint_eq, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x ↦ (F₀ - x) ^ 2) (fun _ ↦ (1 : ℝ))]
  have hI₁ : ∫ _ in Set.Ioo a₁ b₁, (1 : ℝ) = h := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le ha₁b₁, hb₁_eq]; ring
  have hI₀ : h ^ 3 / 12 ≤ ∫ x in Set.Ioo a₀ b₀, (F₀ - x) ^ 2 := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le ha₀b₀]
    have hcont : Continuous (fun x : ℝ ↦ (F₀ - x) ^ 2) := (continuous_const.sub continuous_id).pow 2
    have hanti : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ -((F₀ - s) ^ 3 / 3)) ((F₀ - x) ^ 2) x :=
      fun x ↦ (((hasDerivAt_id x).const_sub F₀).pow 3).div_const 3 |>.neg |>.congr_deriv
        (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hanti x)
      (hcont.intervalIntegrable a₀ b₀), hb₀_eq,
      show -((F₀ - (a₀ + h)) ^ 3 / 3) - -((F₀ - a₀) ^ 3 / 3) =
        h * (F₀ - a₀ - h / 2) ^ 2 + h ^ 3 / 12 by ring]
    nlinarith [sq_nonneg (F₀ - a₀ - h / 2)]
  rw [hI₁]
  exact (show h ^ 4 / 12 = (h ^ 3 / 12) * h by ring) ▸ mul_le_mul_of_nonneg_right hI₀ hhpos.le

/-- **Statement discrepancy in Theorem 1 (`anonymous-submission-latex-2025.tex:325-334`) —
2D piecewise-constant source approximation fails `O(h²)`:**
on the `N × N` uniform square subdivision `Δ_j` of `(0, 1)²` with `h = 1 / N`, `c ≡ 1`, and
smooth source `F(z) = z 0`, for ANY piecewise-constant cell parameters `F₀ j` and local
coefficients `c₁ j, c₂ j, c₃ j, c₄ j` in Eq. `\eqref{eq3-5}` and ANY `C²` / `H²(Δ_j)`
solution `u` of `-Δ u + u = F` on each cell `Δ_j`, the broken `H²` error satisfies
`∑ j, ∫ z in Δ_j, (|e_j z|² + ‖D² e_j z‖²) ≥ h² / 108`, contradicting `O(h²)` convergence
for large `N`. -/
theorem erratum_thm1_2d_piecewise_const_fails_O_h2 (C : ℝ) :
    ∃ (N : ℕ), 1 ≤ N ∧
      let h : ℝ := 1 / (N : ℝ)
      let Δ : Fin N × Fin N → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦
        {z | z 0 ∈ Set.Ioo ((j.1.val : ℝ) * h) (((j.1.val + 1 : ℕ) : ℝ) * h) ∧
             z 1 ∈ Set.Ioo ((j.2.val : ℝ) * h) (((j.2.val + 1 : ℕ) : ℝ) * h)}
      ∀ (F₀ c₁ c₂ c₃ c₄ : Fin N × Fin N → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ j : Fin N × Fin N, ContDiffOn ℝ 2 u (Δ j)) →
        (∀ j : Fin N × Fin N, ∀ z ∈ Δ j, -(Laplacian.laplacian u z) + u z = z 0) →
        (∀ j : Fin N × Fin N,
          IntegrableOn (fun z ↦ |u z| ^ 2 + ‖fderiv ℝ (fderiv ℝ u) z‖ ^ 2) (Δ j)) →
        let e : Fin N × Fin N → EuclideanSpace ℝ (Fin 2) → ℝ := fun j z ↦
          localReconstruct2D 1 (F₀ j) (c₁ j) (c₂ j) (c₃ j) (c₄ j) z - u z
        h ^ 2 / 108 ≤ ∑ j : Fin N × Fin N,
          ∫ z in Δ j, (|e j z| ^ 2 + ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ^ 2) ∧
        C ^ 2 * h ^ 4 < ∑ j : Fin N × Fin N,
          ∫ z in Δ j, (|e j z| ^ 2 + ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ^ 2) ∧
        C * h ^ 2 < Real.sqrt (∑ j : Fin N × Fin N,
          ∫ z in Δ j, (|e j z| ^ 2 + ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ^ 2)) := by
  let N : ℕ := Nat.ceil (12 * |C|) + 1
  have hN : 1 ≤ N := by omega
  refine ⟨N, hN, ?_⟩
  intro h Δ F₀ c₁ c₂ c₃ c₄ u hu_c2 hu_pde hu_int e
  have hΔ_eq : ∀ j : Fin N × Fin N, Δ j = twoDimSquareCell N j := fun _ ↦ rfl
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hhpos : 0 < h := one_div_pos.mpr hNpos
  have hcell_lb : ∀ j : Fin N × Fin N,
      h ^ 4 / 108 ≤ ∫ z in Δ j, (|e j z| ^ 2 + ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ^ 2) := by
    intro j; rw [hΔ_eq j]
    have hu_c2j : ContDiffOn ℝ 2 u (twoDimSquareCell N j) := hΔ_eq j ▸ hu_c2 j
    have hu_pdej : ∀ z ∈ twoDimSquareCell N j, -(Laplacian.laplacian u z) + u z = z 0 :=
      hΔ_eq j ▸ hu_pde j
    have hu_intj : IntegrableOn (fun z ↦ |u z| ^ 2 + ‖fderiv ℝ (fderiv ℝ u) z‖ ^ 2)
        (twoDimSquareCell N j) := hΔ_eq j ▸ hu_int j
    let cell := twoDimSquareCell N j
    have hcell_open : IsOpen cell := isOpen_twoDimSquareCell N j
    let v := localReconstruct2D 1 (F₀ j) (c₁ j) (c₂ j) (c₃ j) (c₄ j)
    have hv_c2 : ContDiff ℝ 2 v :=
      (contDiff_localReconstruct2D 1 (F₀ j) (c₁ j) (c₂ j) (c₃ j) (c₄ j)).of_le le_top
    have hfderiv_eq : ∀ z ∈ cell,
        fderiv ℝ (fderiv ℝ (e j)) z = fderiv ℝ (fderiv ℝ v) z - fderiv ℝ (fderiv ℝ u) z := by
      intro z hz
      have hu_at : ContDiffAt ℝ 2 u z := hu_c2j.contDiffAt (hcell_open.mem_nhds hz)
      have hv_at : ContDiffAt ℝ 2 v z := hv_c2.contDiffAt
      have he_nhds : fderiv ℝ (e j) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ v w - fderiv ℝ u w := by
        filter_upwards [hv_at.eventually (by simp), hu_at.eventually (by simp)] with w hvw huw
        exact fderiv_sub (hvw.differentiableAt (by simp)) (huw.differentiableAt (by simp))
      rw [he_nhds.fderiv_eq]
      exact fderiv_sub ((hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        ((hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have hpt_bd : ∀ z ∈ cell,
        (F₀ j - z 0) ^ 2 ≤ 9 * (|e j z| ^ 2 + ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ^ 2) := by
      intro z hz
      have hlap_sub : Laplacian.laplacian (e j) z =
          Laplacian.laplacian v z - Laplacian.laplacian u z :=
        hv_c2.contDiffAt.laplacian_sub (hu_c2j.contDiffAt (hcell_open.mem_nhds hz))
      have hvpde : -(Laplacian.laplacian v z) + 1 * v z = F₀ j :=
        laplacian_localReconstruct2D (by norm_num : (0 : ℝ) < 1)
          (F₀ j) (c₁ j) (c₂ j) (c₃ j) (c₄ j) z
      have hupde : -(Laplacian.laplacian u z) + u z = z 0 := hu_pdej z hz
      have hepde : F₀ j - z 0 = e j z - Laplacian.laplacian (e j) z := by
        have hez : e j z = v z - u z := rfl; linarith
      have hlap_le : |Laplacian.laplacian (e j) z| ≤ 2 * ‖fderiv ℝ (fderiv ℝ (e j)) z‖ := by
        have h1 := TauCeti.norm_laplacian_le (e j) z
        rw [finrank_euclideanSpace_fin, Real.norm_eq_abs] at h1; exact_mod_cast h1
      have habs : |F₀ j - z 0| ≤ |e j z| + 2 * ‖fderiv ℝ (fderiv ℝ (e j)) z‖ := by
        rw [hepde]; linarith [abs_sub (e j z) (Laplacian.laplacian (e j) z)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at hsq
      nlinarith [sq_nonneg (2 * |e j z| - ‖fderiv ℝ (fderiv ℝ (e j)) z‖)]
    have hcell_sub := twoDimSquareCell_subset_closedBall hN j
    have hF_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ (F₀ j - z 0) ^ 2) cell :=
      (((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).pow
        2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)).mono_set hcell_sub
    have hv_int : IntegrableOn (fun z ↦ |v z| ^ 2 + ‖fderiv ℝ (fderiv ℝ v) z‖ ^ 2) cell :=
      ((((hv_c2.continuous.abs).pow 2).add
        (((hv_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
          one_ne_zero).norm.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)).mono_set hcell_sub
    have he_int : IntegrableOn
        (fun z ↦ |e j z| ^ 2 + ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ^ 2) cell := by
      have he_c2 : ContDiffOn ℝ 2 (e j) cell := hv_c2.contDiffOn.sub hu_c2j
      have he_cont : ContinuousOn
          (fun z ↦ |e j z| ^ 2 + ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ^ 2) cell :=
        ((he_c2.continuousOn.abs).pow 2).add
          ((((he_c2.fderiv_of_isOpen hcell_open (by norm_num)).continuousOn_fderiv_of_isOpen
            hcell_open le_rfl).norm).pow 2)
      refine ((hv_int.const_mul 2).add (hu_intj.const_mul 2)).mono'
        (he_cont.aestronglyMeasurable hcell_open.measurableSet) ?_
      filter_upwards [ae_restrict_mem hcell_open.measurableSet] with z hz
      have h1 : |e j z| ^ 2 ≤ 2 * |v z| ^ 2 + 2 * |u z| ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_sub (v z) (u z)) 2
        change |e j z| ^ 2 ≤ (|v z| + |u z|) ^ 2 at hsq; nlinarith [sq_nonneg (|v z| - |u z|)]
      have h2 : ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ^ 2 ≤
          2 * ‖fderiv ℝ (fderiv ℝ v) z‖ ^ 2 + 2 * ‖fderiv ℝ (fderiv ℝ u) z‖ ^ 2 := by
        have hnorm : ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ≤
            ‖fderiv ℝ (fderiv ℝ v) z‖ + ‖fderiv ℝ (fderiv ℝ u) z‖ := by
          rw [hfderiv_eq z hz]; exact norm_sub_le _ _
        have := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        nlinarith [sq_nonneg (‖fderiv ℝ (fderiv ℝ v) z‖ - ‖fderiv ℝ (fderiv ℝ u) z‖)]
      rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      dsimp only [Pi.add_apply]; linarith
    have hint_mono :=
      setIntegral_mono_on hF_int (he_int.const_mul 9) hcell_open.measurableSet hpt_bd
    rw [integral_const_mul] at hint_mono
    have hlow := integral_twoDimSquareCell_sub_sq_ge hN j (F₀ j)
    change h ^ 4 / 12 ≤ ∫ z in cell, (F₀ j - z 0) ^ 2 at hlow; linarith
  have hsum_lb : h ^ 2 / 108 ≤ ∑ j : Fin N × Fin N,
      ∫ z in Δ j, (|e j z| ^ 2 + ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ^ 2) := by
    have hcard : (∑ _j : Fin N × Fin N, h ^ 4 / 108) = h ^ 2 / 108 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]; push_cast; rw [show h = 1 / (N : ℝ) from rfl]; field_simp [hNpos.ne']
    exact hcard.symm.le.trans (Finset.sum_le_sum fun j _ ↦ hcell_lb j)
  have hN_gt : 12 * |C| < (N : ℝ) := by
    have := Nat.le_ceil (12 * |C|)
    have : (N : ℝ) = (Nat.ceil (12 * |C|) : ℝ) + 1 := by simp only [N]; push_cast; ring
    linarith
  have hsq_strict : C ^ 2 * h ^ 4 < h ^ 2 / 108 := by
    have hN2 : 108 * C ^ 2 < (N : ℝ) ^ 2 := by
      have h144 : 144 * |C| ^ 2 < (N : ℝ) ^ 2 := by nlinarith [abs_nonneg C]
      rw [sq_abs] at h144; nlinarith [sq_nonneg C]
    have hh : (N : ℝ) ^ 2 * h ^ 2 = 1 := by
      rw [show h = 1 / (N : ℝ) from rfl]; field_simp [hNpos.ne']
    rw [show C ^ 2 * h ^ 4 = (108 * C ^ 2) * (h ^ 4 / 108) by ring]
    exact (mul_lt_mul_of_pos_right hN2 (by positivity)).trans_eq
      (by rw [show (N : ℝ) ^ 2 * (h ^ 4 / 108) = ((N : ℝ) ^ 2 * h ^ 2) * (h ^ 2 / 108) by ring,
        hh, one_mul])
  have hrt_strict : C * h ^ 2 < Real.sqrt (∑ j : Fin N × Fin N,
      ∫ z in Δ j, (|e j z| ^ 2 + ‖fderiv ℝ (fderiv ℝ (e j)) z‖ ^ 2)) := by
    have hsum_pos := lt_of_lt_of_le (by positivity) hsum_lb
    rcases le_or_gt C 0 with hC0 | hC0
    · exact (mul_nonpos_of_nonpos_of_nonneg hC0 (sq_nonneg h)).trans_lt (Real.sqrt_pos.mpr hsum_pos)
    · refine Real.lt_sqrt_of_sq_lt ?_
      rw [mul_pow, show (h ^ 2) ^ 2 = h ^ 4 by ring]; exact lt_of_lt_of_le hsq_strict hsum_lb
  exact ⟨hsum_lb, lt_of_lt_of_le hsq_strict hsum_lb, hrt_strict⟩

end Theorem1Errata

/-! ### Section 3: Lemma 2 Statement Discrepancies (`appendix.tex:183-198`) -/

section Lemma2Errata

/-- **Statement discrepancy in Lemma 2 (`appendix.tex:183-198`) — missing `c > 0` hypothesis:**
when `c ≡ 0`, Lemma 2's `ε`-uniform bound fails on `M = 1` cell `x = ![0, 1]` with `f ≡ 1` and
homogeneous boundary conditions `p₀ = q₀ = 0`, via `u(t) = t (1 - t) / (2 ε)`, for which
`brokenEpsNormSq ε u ≥ 1 / (12 ε) → ∞` as `ε → 0⁺`. -/
theorem erratum_lemma2_missing_c_pos (C : ℝ) :
    ∃ (eps : ℝ), eps ∈ Set.Ioc 0 1 ∧ ∃ (x : Fin 2 → ℝ)
      (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (c f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (u : BrokenH2 x),
      x = ![0, 1] ∧
      c = (fun _ ↦ 0) ∧
      f = (fun _ ↦ 1) ∧
      ‖hf.toLp f‖ ^ 2 = 1 ∧
      (∀ j : Fin 1, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 + c t * TauCeti.Wkp.value 2 (u j) t = f t) ∧
      (∀ j : Fin 1, ∀ t ∈ (cellInterval x j : Set ℝ),
        -eps * deriv (deriv (cellRep hx u j)) t + c t * cellRep hx u j t = f t) ∧
      leftBdyTrace hx Nat.one_pos u = 0 ∧
      rightBdyTrace hx Nat.one_pos u = 0 ∧
      C * (‖hf.toLp f‖ ^ 2 + (0 : ℝ) + 0 ^ 2 + 0 ^ 2) < brokenEpsNormSq eps u ∧
      C * 1 < brokenEpsNormSq eps u := by
  let eps : ℝ := 1 / (12 * max C 0 + 13)
  have hden_pos : 0 < 12 * max C 0 + 13 := by linarith [le_max_right C 0]
  have heps_pos : 0 < eps := one_div_pos.mpr hden_pos
  have heps_le : eps ≤ 1 := by rw [div_le_one hden_pos]; linarith [le_max_right C 0]
  let x : Fin 2 → ℝ := ![0, 1]
  have hx : Order.IsStrictIntervalSubdivision x 0 1 := strictSubdiv_two_zero_one
  let c : ℝ → ℝ := fun _ ↦ 0
  let f : ℝ → ℝ := fun _ ↦ 1
  have hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := memLp_const 1
  have hf_norm : ‖hf.toLp f‖ ^ 2 = 1 := by rw [MemLp.norm_toLp_sq hf]; simp [f]
  let g : Fin 1 → ℝ → ℝ := fun _ t ↦ t * (1 - t) / (2 * eps)
  let dg : Fin 1 → ℝ → ℝ := fun _ t ↦ (1 - 2 * t) / (2 * eps)
  let d2g : Fin 1 → ℝ → ℝ := fun _ _ ↦ -(1 / eps)
  have hd1 : ∀ j : Fin 1, ∀ t : ℝ, HasDerivAt (g j) (dg j t) t := fun _ t ↦
    (((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).div_const (2 * eps)).congr_deriv
      (by simp [dg]; ring)
  have hd2 : ∀ j : Fin 1, ∀ t : ℝ, HasDerivAt (dg j) (d2g j t) t := fun _ t ↦
    ((((hasDerivAt_id t).const_mul 2).const_sub 1).div_const (2 * eps)).congr_deriv
      (by simp [d2g]; field_simp [heps_pos.ne'])
  obtain ⟨u, hval, hgrad1, hgrad2, hrep, hL, hR, _, _, hcrepd2⟩ :=
    exists_brokenH2_of_hasDerivAt hx g dg d2g
      (fun _ ↦ (contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const _) hd1 hd2
  have hpde := brokenH2_pde_of_contDiff (hx := hx) eps c f hval hgrad2 hrep hcrepd2
    fun _ t _ ↦ by simp only [c, f, d2g, zero_mul, add_zero]; field_simp [heps_pos.ne']
  have hsemi : brokenH1SemiNormSq u = 1 / (12 * eps ^ 2) := by
    rw [brokenH1SemiNormSq_eq_sum_integral hx u dg hgrad1, Fin.sum_univ_one,
      show x (0 : Fin 1).castSucc = 0 from rfl, show x (0 : Fin 1).succ = 1 from rfl]
    have hanti : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ ↦ -((1 - 2 * s) ^ 3 / (24 * eps ^ 2))) ((dg 0 t) ^ 2) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub 1
      exact ((hlin.pow 3).div_const (24 * eps ^ 2)).neg.congr_deriv
        (by dsimp only [dg]; field_simp [heps_pos.ne']; ring)
    have hcont : Continuous (fun t : ℝ ↦ (dg 0 t) ^ 2) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).div_const _).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hanti t)
      (hcont.intervalIntegrable (μ := volume) 0 1)]
    field_simp [heps_pos.ne']; ring
  have hnorm_lb : 1 / (12 * eps) ≤ brokenEpsNormSq eps u := by
    have h1 : eps * brokenH1SemiNormSq u ≤ brokenEpsNormSq eps u := by
      rw [brokenEpsNormSq_def, brokenH1NormSq_def]; nlinarith [brokenL2NormSq_nonneg u]
    have h2 : eps * (1 / (12 * eps ^ 2)) = 1 / (12 * eps) := by field_simp [heps_pos.ne']
    rw [hsemi, h2] at h1; exact h1
  have hC_lt : C * 1 < 1 / (12 * eps) := by
    have hval_inv : 1 / (12 * eps) = max C 0 + 13 / 12 := by dsimp only [eps]; field_simp
    linarith [le_max_left C 0]
  exact ⟨eps, ⟨heps_pos, heps_le⟩, x, hx, c, f, hf, u, rfl, rfl, rfl, hf_norm, hpde.1, hpde.2,
    by rw [leftBdyTrace_def, show (⟨0, Nat.one_pos⟩ : Fin 1) = 0 from rfl, hL 0]; simp [x, g],
    by rw [rightBdyTrace_def, show (⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ : Fin 1) = 0
        from rfl, hR 0]; simp [x, g],
    by rw [hf_norm]; simpa using lt_of_lt_of_le hC_lt hnorm_lb,
    lt_of_lt_of_le hC_lt hnorm_lb⟩

/-- **Statement discrepancy in Lemma 2 (`appendix.tex:183-198`) — dependence on `c` and `M`:**
even at `ε = 1` with `c > 0`, no constant `C` independent of `c` or the cell count `M` can
bound `brokenEpsNormSq 1 u`. -/
theorem erratum_lemma2_depends_on_c_M (C : ℝ) :
    (∃ (x : Fin 2 → ℝ) (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (K : ℝ) (c : ℝ → ℝ) (u : BrokenH2 x),
      x = ![0, 1] ∧ 0 < K ∧ c = (fun _ ↦ K) ∧ (∀ t, 0 < c t) ∧
      MemLp c ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ j : Fin 1, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -(1 : ℝ) * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
          c t * TauCeti.Wkp.value 2 (u j) t = 0) ∧
      (∀ j : Fin 1, ∀ t ∈ (cellInterval x j : Set ℝ),
        -(1 : ℝ) * deriv (deriv (cellRep hx u j)) t + c t * cellRep hx u j t = 0) ∧
      leftBdyTrace hx Nat.one_pos u = 0 ∧
      rightBdyTrace hx Nat.one_pos u = 1 ∧
      C * (0 + (0 : ℝ) + 0 ^ 2 + 1 ^ 2) < brokenEpsNormSq 1 u) ∧
    (∃ (M : ℕ) (hM : 2 ≤ M) (x : Fin (M + 1) → ℝ)
      (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (c f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (aJump bJump : Fin (M - 1) → ℝ) (u : BrokenH2 x),
      c = (fun _ ↦ 1) ∧
      MemLp c ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ k : Fin (M + 1), x k = (k.val : ℝ) / (M : ℝ)) ∧
      aJump = (fun _ ↦ 1) ∧ bJump = (fun _ ↦ 0) ∧
      ‖hf.toLp f‖ ^ 2 ≤ 1 ∧
      (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -(1 : ℝ) * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
          c t * TauCeti.Wkp.value 2 (u j) t = f t) ∧
      (∀ j : Fin M, ∀ t ∈ (cellInterval x j : Set ℝ),
        -(1 : ℝ) * deriv (deriv (cellRep hx u j)) t + c t * cellRep hx u j t = f t) ∧
      (∀ i : Fin (M - 1),
        interiorJump hx u i = aJump i ∧ (1 : ℝ) * interiorDerivJump hx u i = bJump i) ∧
      leftBdyTrace hx (lt_of_lt_of_le Nat.zero_lt_two hM) u = 0 ∧
      rightBdyTrace hx (lt_of_lt_of_le Nat.zero_lt_two hM) u = 0 ∧
      C * (‖hf.toLp f‖ ^ 2 + ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2) + 0 ^ 2 + 0 ^ 2) <
        brokenEpsNormSq 1 u) :=
  let ⟨x, hx, K, c, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := exists_sinh_depends_on_c C
  let ⟨M, hM, xm, hxm, cm, f, hf, aJump, bJump, um, hc, hcm, hx_eq, ha, hb, hfn, hpde1,
      hpde2, hjmp, hL, hR, hlt⟩ := exists_ramp_depends_on_M C
  ⟨⟨x, hx, K, c, u, h1, h2, h3, h4, h5,
      fun j ↦ by filter_upwards [h6 j] with t ht; simpa only [neg_mul, one_mul] using ht,
      fun j t ht ↦ by simpa only [neg_mul, one_mul] using h7 j t ht, h8, h9,
      lt_of_lt_of_le h10 (brokenH1SemiNormSq_le_brokenEpsNormSq_one u)⟩,
    ⟨M, hM, xm, hxm, cm, f, hf, aJump, bJump, um, hc, hcm,
      fun k ↦ by rw [hx_eq, uniformMesh_apply], ha, hb, hfn,
      fun j ↦ by filter_upwards [hpde1 j] with t ht; simpa only [neg_mul, one_mul] using ht,
      fun j t ht ↦ by simpa only [neg_mul, one_mul] using hpde2 j t ht,
      fun i ↦ by simpa only [one_mul] using hjmp i, hL, hR,
      lt_of_lt_of_le hlt (brokenH1SemiNormSq_le_brokenEpsNormSq_one um)⟩⟩

private lemma exists_fluxJump_witness {k₀ : ℝ} (hk₀ : 1 ≤ k₀) :
    let eps : ℝ := 1 / (4 * k₀ ^ 2)
    let x : Fin 3 → ℝ := ![0, 1 / 2, 1]
    ∃ (hx : Order.IsStrictIntervalSubdivision x 0 1) (u : BrokenH2 x),
      eps ∈ Set.Ioc 0 1 ∧
      (∀ j : Fin 2, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
          TauCeti.Wkp.value 2 (u j) t = 0) ∧
      (∀ j : Fin 2, ∀ t ∈ (cellInterval x j : Set ℝ),
        -eps * deriv (deriv (cellRep hx u j)) t + cellRep hx u j t = 0) ∧
      interiorJump hx u 0 = 0 ∧
      eps * interiorDerivJump hx u 0 = 1 ∧
      leftBdyTrace hx Nat.zero_lt_two u = 0 ∧
      rightBdyTrace hx Nat.zero_lt_two u = 0 ∧
      (∀ j : Fin 2, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
        cellRep hx u j t = if j = 0 then
          -Real.sinh (2 * k₀ * t) / (4 * eps * k₀ * Real.cosh k₀)
        else
          -Real.sinh (2 * k₀ * (1 - t)) / (4 * eps * k₀ * Real.cosh k₀)) ∧
      (∀ j : Fin 2,
        TauCeti.Wkp.value 2 (u j) =ᵐ[volume.restrict (cellInterval x j : Set ℝ)]
          fun t ↦ if j = 0 then
            -Real.sinh (2 * k₀ * t) / (4 * eps * k₀ * Real.cosh k₀)
          else
            -Real.sinh (2 * k₀ * (1 - t)) / (4 * eps * k₀ * Real.cosh k₀)) ∧
      k₀ / 2 ≤ brokenEpsNormSq eps u := by
  let eps : ℝ := 1 / (4 * k₀ ^ 2)
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le zero_lt_one hk₀
  have heps_pos : 0 < eps := one_div_pos.mpr (by positivity)
  have heps_le : eps ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  let k : ℝ := 2 * k₀
  have hk_pos : 0 < k := by positivity
  have hcosh_pos : 0 < Real.cosh (k / 2) := Real.cosh_pos _
  have hsqrt_eps : Real.sqrt eps = 1 / k := by
    rw [show eps = (1 / k) ^ 2 by simp only [eps, k]; ring, Real.sqrt_sq (by positivity)]
  have heps_k2 : eps * k ^ 2 = 1 := by simp only [eps, k]; field_simp [hk₀_pos.ne']; ring
  let x : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hx : Order.IsStrictIntervalSubdivision x 0 1 := strictSubdiv_three_zero_half_one
  let D : ℝ := 2 * eps * k * Real.cosh (k / 2)
  have hD_pos : 0 < D := by positivity
  let g₀ : ℝ → ℝ := fun t ↦ -Real.sinh (k * t) / D
  let g₁ : ℝ → ℝ := fun t ↦ -Real.sinh (k * (1 - t)) / D
  let dg₀ : ℝ → ℝ := fun t ↦ -Real.cosh (k * t) / (2 * eps * Real.cosh (k / 2))
  let dg₁ : ℝ → ℝ := fun t ↦ Real.cosh (k * (1 - t)) / (2 * eps * Real.cosh (k / 2))
  let g : Fin 2 → ℝ → ℝ := fun j t ↦ if j = 0 then g₀ t else g₁ t
  let dg : Fin 2 → ℝ → ℝ := fun j t ↦ if j = 0 then dg₀ t else dg₁ t
  let d2g : Fin 2 → ℝ → ℝ := fun j t ↦ (1 / eps) * g j t
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  have hg0 : ∀ t, g 0 t = g₀ t := fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hg1 : ∀ t, g 1 t = g₁ t := fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h h1ne0
  have hdg0 : ∀ t, dg 0 t = dg₀ t := fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hdg1 : ∀ t, dg 1 t = dg₁ t := fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h h1ne0
  have hg : ∀ j : Fin 2, ContDiff ℝ 2 (g j) := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; rw [show g 0 = g₀ from funext hg0]
      exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).neg.div_const D
    · rw [show g j = g₁ from funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      exact (Real.contDiff_sinh.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id))).neg.div_const D
  have hd1 : ∀ j : Fin 2, ∀ t : ℝ, HasDerivAt (g j) (dg j t) t := fun j t ↦ by
    by_cases hj : j = 0
    · subst hj; rw [show g 0 = g₀ from funext hg0, hdg0]
      have harg : HasDerivAt (fun s : ℝ ↦ k * s) k t :=
        ((hasDerivAt_id t).const_mul k).congr_deriv (mul_one k)
      exact (((Real.hasDerivAt_sinh (k * t)).comp t harg).neg.div_const D).congr_deriv
        (by dsimp only [dg₀, D]; field_simp [heps_pos.ne', hk_pos.ne', hcosh_pos.ne'])
    · have hgj : g j = g₁ := funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
      have hdgj : dg j t = dg₁ t := ite_eq_right_iff.mpr fun h ↦ absurd h hj
      rw [hgj, hdgj]
      have harg : HasDerivAt (fun s : ℝ ↦ k * (1 - s)) (-k) t :=
        (((hasDerivAt_id t).const_sub 1).const_mul k).congr_deriv (mul_neg_one k)
      refine (((Real.hasDerivAt_sinh (k * (1 - t))).comp t harg).neg.div_const D).congr_deriv ?_
      dsimp only [dg₁, D]; field_simp [heps_pos.ne', hk_pos.ne', hcosh_pos.ne']
  have hd2 : ∀ j : Fin 2, ∀ t : ℝ, HasDerivAt (dg j) (d2g j t) t := fun j t ↦ by
    by_cases hj : j = 0
    · subst hj
      have hd2g0 : d2g 0 t = (1 / eps) * g₀ t := by dsimp only [d2g]; rw [hg0]
      rw [show dg 0 = dg₀ from funext hdg0, hd2g0]
      have harg : HasDerivAt (fun s : ℝ ↦ k * s) k t :=
        ((hasDerivAt_id t).const_mul k).congr_deriv (mul_one k)
      refine (((Real.hasDerivAt_cosh (k * t)).comp t harg).neg.div_const
        (2 * eps * Real.cosh (k / 2))).congr_deriv ?_
      dsimp only [g₀, D]; field_simp [heps_pos.ne', hk_pos.ne', hcosh_pos.ne']
      linear_combination -Real.sinh (k * t) * heps_k2
    · have hd2g1 : d2g j t = (1 / eps) * g₁ t := by
        dsimp only [d2g, g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      rw [show dg j = dg₁ from funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj, hd2g1]
      have harg : HasDerivAt (fun s : ℝ ↦ k * (1 - s)) (-k) t :=
        (((hasDerivAt_id t).const_sub 1).const_mul k).congr_deriv (mul_neg_one k)
      refine (((Real.hasDerivAt_cosh (k * (1 - t))).comp t harg).div_const
        (2 * eps * Real.cosh (k / 2))).congr_deriv ?_
      dsimp only [g₁, D]; field_simp [heps_pos.ne', hk_pos.ne', hcosh_pos.ne']
      linear_combination -Real.sinh (k * (1 - t)) * heps_k2
  obtain ⟨u, hval, _, hgrad2, hrep, hL, hR, hLd, hRd, hcrepd2⟩ :=
    exists_brokenH2_of_hasDerivAt hx g dg d2g hg hd1 hd2
  have hpde := brokenH2_pde_of_contDiff (hx := hx) eps (fun _ ↦ 1) (fun _ ↦ 0)
    hval hgrad2 hrep hcrepd2 fun j t _ ↦ by dsimp only [d2g]; field_simp [heps_pos.ne']; ring
  have hmid_val : g 0 (1 / 2) = -Real.tanh (k / 2) / (2 * eps * k) := by
    rw [hg0, Real.tanh_eq_sinh_div_cosh]; dsimp only [g₀, D]
    rw [show k * (1 / 2 : ℝ) = k / 2 by ring]; field_simp [heps_pos.ne', hk_pos.ne', hcosh_pos.ne']
  have hjmp0 : interiorJump hx u 0 = 0 := by
    rw [interiorJump_def, hL (interiorRightCell 0), hR (interiorLeftCell 0)]
    change g 1 (1 / 2) - g 0 (1 / 2) = 0
    rw [hg1, hg0]; dsimp only [g₁, g₀]; rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by ring, sub_self]
  have hdjmp0 : eps * interiorDerivJump hx u 0 = 1 := by
    rw [interiorDerivJump_def, hLd (interiorRightCell 0), hRd (interiorLeftCell 0)]
    change eps * (dg 1 (1 / 2) - dg 0 (1 / 2)) = 1
    rw [hdg1, hdg0]; dsimp only [dg₁, dg₀]
    rw [show k * (1 - 1 / 2 : ℝ) = k / 2 by ring, show k * (1 / 2 : ℝ) = k / 2 by ring]
    field_simp [heps_pos.ne', hcosh_pos.ne']; ring
  have hL0 : leftBdyTrace hx Nat.zero_lt_two u = 0 := by
    rw [leftBdyTrace_def, show (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 from rfl, hL 0, hg0]; simp [x, g₀]
  have hR0 : rightBdyTrace hx Nat.zero_lt_two u = 0 := by
    rw [rightBdyTrace_def, show (⟨2 - 1, Nat.sub_lt Nat.zero_lt_two Nat.one_pos⟩ : Fin 2) = 1
      from rfl, hR 1, hg1]; simp [x, g₁]
  have h_ibp : ∀ j : Fin 2, ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
        eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 =
      eps * (rightTrace hx u j * rightDerivTrace hx u j -
        leftTrace hx u j * leftDerivTrace hx u j) := by
    intro j; have hibp := integral_cellRep_mul_secondDeriv_eq_sub hx u u j
    have hle := (hx.apply_castSucc_lt_succ j).le
    have hcomm : ∫ t in (x j.castSucc)..(x j.succ),
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t * cellDerivRep hx u j t =
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
      rw [integral_cell_gradient_sq_eq hx u j, intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_of_le hle]
      refine integral_congr_ae ?_
      filter_upwards [(cellDerivRep_ae_eq_gradient hx u j).filter_mono
        (ae_mono (ae_restrict_Ioc_le_cell j))] with t ht; rw [← ht, sq]
    have hlhs : ∫ t in (x j.castSucc)..(x j.succ),
          cellRep hx u j t * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 =
        (1 / eps) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 := by
      rw [integral_cell_value_sq_eq hx u j, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      refine integral_congr_ae ?_
      filter_upwards [(cellRep_ae_eq_value hx u j).filter_mono
          (ae_mono (ae_restrict_Ioc_le_cell j)),
        (hval j).filter_mono (ae_mono (ae_restrict_Ioc_le_cell j)),
        (hgrad2 j).filter_mono (ae_mono (ae_restrict_Ioc_le_cell j))] with t ht1 ht2 ht3
      rw [← ht1, ht2, ht3]; dsimp only [d2g]; rw [← ht2, ht1]; ring
    rw [hlhs, hcomm] at hibp
    have heq : eps * ((1 / eps) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2) =
        eps * (rightTrace hx u j * rightDerivTrace hx u j -
          leftTrace hx u j * leftDerivTrace hx u j -
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2) := by rw [hibp]
    have hmul : eps * ((1 / eps) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2) =
        ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 := by field_simp [heps_pos.ne']
    rw [mul_sub] at heq; linarith
  have henergy : Real.tanh (k / 2) / (2 * Real.sqrt eps) ≤ brokenEpsNormSq eps u := by
    have hsum : brokenL2NormSq u + eps * brokenH1SemiNormSq u =
        Real.tanh (k / 2) / (2 * Real.sqrt eps) := by
      rw [brokenL2NormSq_def, brokenH1SemiNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib,
        Fin.sum_univ_two, h_ibp 0, h_ibp 1]
      have hl0 : leftTrace hx u 0 = 0 := by rw [leftBdyTrace_def] at hL0; exact hL0
      have hr1 : rightTrace hx u 1 = 0 := by rw [rightBdyTrace_def] at hR0; exact hR0
      have hr0 : rightTrace hx u 0 = g 0 (1 / 2) := hR 0
      have hl1 : leftTrace hx u 1 = g 0 (1 / 2) := by
        rw [hL 1]; change g 1 (1 / 2) = g 0 (1 / 2)
        rw [hg1, hg0]; dsimp only [g₁, g₀]; rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by ring]
      have hrd0 : rightDerivTrace hx u 0 = -1 / (2 * eps) := by
        rw [hRd 0]; change dg 0 (1 / 2) = -1 / (2 * eps); rw [hdg0]; dsimp only [dg₀]
        rw [show k * (1 / 2 : ℝ) = k / 2 by ring]; field_simp [heps_pos.ne', hcosh_pos.ne']
      have hld1 : leftDerivTrace hx u 1 = 1 / (2 * eps) := by
        rw [hLd 1]; change dg 1 (1 / 2) = 1 / (2 * eps); rw [hdg1]; dsimp only [dg₁]
        rw [show k * (1 - 1 / 2 : ℝ) = k / 2 by ring]; field_simp [heps_pos.ne', hcosh_pos.ne']
      rw [hl0, hr1, hr0, hl1, hrd0, hld1, hmid_val, hsqrt_eps]
      set th := Real.tanh (k / 2)
      calc eps * (-th / (2 * eps * k) * (-1 / (2 * eps)) - 0 * leftDerivTrace hx u 0) +
            eps * (0 * rightDerivTrace hx u 1 - -th / (2 * eps * k) * (1 / (2 * eps)))
          = (th / (2 * eps * k)) * 1 := by field_simp [heps_pos.ne', hk_pos.ne']; ring
        _ = (th / (2 * eps * k)) * (eps * k ^ 2) := by rw [heps_k2]
        _ = th / (2 * (1 / k)) := by field_simp [heps_pos.ne', hk_pos.ne']
    rw [brokenEpsNormSq_def, brokenH1NormSq_def]; nlinarith [brokenL2NormSq_nonneg u]
  have htanh_lb : (1 / 2 : ℝ) ≤ Real.tanh (k / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_pos := Real.exp_pos (k / 2)
    have hexp_ge : 3 ≤ Real.exp k := by
      have hk2 : (2 : ℝ) ≤ k := by dsimp [k]; linarith
      linarith [Real.add_one_le_exp k]
    have hsq : Real.exp (k / 2) * Real.exp (k / 2) = Real.exp k := by rw [← Real.exp_add]; ring_nf
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]; field_simp [hexp_pos.ne']; nlinarith [hsq]
  have hfinal_lb : k₀ / 2 ≤ brokenEpsNormSq eps u := by
    have h1 : k₀ / 2 ≤ Real.tanh (k / 2) / (2 * Real.sqrt eps) := by
      rw [hsqrt_eps, show k₀ / 2 = (1 / 2 : ℝ) / (2 * (1 / k)) by dsimp only [k]; field_simp]
      exact div_le_div_of_nonneg_right htanh_lb (by positivity)
    linarith
  have hg_rhs : ∀ (j : Fin 2) (t : ℝ), g j t = if j = 0 then
      -Real.sinh (2 * k₀ * t) / (4 * eps * k₀ * Real.cosh k₀) else
      -Real.sinh (2 * k₀ * (1 - t)) / (4 * eps * k₀ * Real.cosh k₀) := fun j t ↦ by
    have hk2 : k / 2 = k₀ := by dsimp only [k]; ring
    have hD : D = 4 * eps * k₀ * Real.cosh k₀ := by dsimp only [D, k]; rw [hk2]; ring
    dsimp only [g, g₀, g₁]; rw [hD, show k = 2 * k₀ from rfl]
  exact ⟨hx, u, ⟨heps_pos, heps_le⟩,
    fun j ↦ by filter_upwards [hpde.1 j] with t ht; simpa only [one_mul] using ht,
    fun j t ht ↦ by simpa only [one_mul] using hpde.2 j t ht, hjmp0, hdjmp0, hL0, hR0,
    fun j t ht ↦ by rw [hrep j t ht, hg_rhs j t],
    fun j ↦ by filter_upwards [hval j] with t ht; rw [ht, hg_rhs j t], hfinal_lb⟩

/-- **Statement discrepancy in Lemma 2 (`appendix.tex:183-198`) — non-uniformity in `ε` under
`O(1)` flux jump:**
on `M = 2` cells `x = ![0, 1 / 2, 1]` with `c ≡ 1`, `f = 0`, `[u]|_{0.5} = 0`,
`[ε u']|_{0.5} = 1`, and `u(0) = u(1) = 0`, the exact `BrokenH2` solution satisfies
`brokenEpsNormSq ε u ≥ tanh (k / 2) / (2 √ε) → ∞` as `ε → 0⁺`, violating any `ε`-independent
constant `C`. -/
theorem erratum_lemma2_not_eps_uniform_flux_jump (C : ℝ) :
    ∃ (eps : ℝ), eps ∈ Set.Ioc 0 1 ∧ ∃ (x : Fin 3 → ℝ)
      (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (c : ℝ → ℝ) (aJump bJump : Fin 1 → ℝ) (u : BrokenH2 x),
      x = ![0, 1 / 2, 1] ∧
      c = (fun _ ↦ 1) ∧
      aJump = (fun _ ↦ 0) ∧
      bJump = (fun _ ↦ 1) ∧
      (∀ j : Fin 2, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 + c t * TauCeti.Wkp.value 2 (u j) t = 0) ∧
      (∀ j : Fin 2, ∀ t ∈ (cellInterval x j : Set ℝ),
        -eps * deriv (deriv (cellRep hx u j)) t + c t * cellRep hx u j t = 0) ∧
      interiorJump hx u 0 = aJump 0 ∧
      eps * interiorDerivJump hx u 0 = bJump 0 ∧
      leftBdyTrace hx Nat.zero_lt_two u = 0 ∧
      rightBdyTrace hx Nat.zero_lt_two u = 0 ∧
      C * (0 + ∑ i : Fin 1, (aJump i ^ 2 + bJump i ^ 2) + 0 ^ 2 + 0 ^ 2) <
        brokenEpsNormSq eps u := by
  let k₀ : ℝ := 2 * max C 0 + 2
  have hk₀ : 1 ≤ k₀ := by linarith [le_max_right C 0]
  obtain ⟨hx, u, heps, hpde1, hpde2, hjmp, hdjmp, hL, hR, _, _, hlb⟩ :=
    exists_fluxJump_witness hk₀
  exact ⟨1 / (4 * k₀ ^ 2), heps, ![0, 1 / 2, 1], hx, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, u,
    rfl, rfl, rfl, rfl,
    fun j ↦ by filter_upwards [hpde1 j] with t ht; simpa only [one_mul] using ht,
    fun j t ht ↦ by simpa only [one_mul] using hpde2 j t ht, hjmp, hdjmp, hL, hR,
    by have hC_lt : C < k₀ / 2 := by dsimp only [k₀]; linarith [le_max_left C 0]
       simp only [Fin.sum_univ_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
         zero_pow, one_pow, zero_add, add_zero, mul_one]; linarith⟩

end Lemma2Errata

/-! ### Section 4: Theorem 2 Discrepancy (`anonymous-submission-latex-2025.tex:364-373`) -/

section Theorem2Errata

/-- **Statement discrepancy in Theorem 2 (`anonymous-submission-latex-2025.tex:364-373`,
Eq. `\eqref{eq4-5}`) — unscaled flux jump in `lossJ` causes `ε → 0⁺` blowup:**
on `M = 2` cells `x = ![0, 1 / 2, 1]` with `Γ = {0}`, `XC = ∅`, `c ≡ 1`, `f = 0`, `gD = 0`, and
`gN = 1`, let `uExact` solve the singularly perturbed problem `-ε u'' + u = 0`, `[u] = 0`,
`[ε u'] = 1`, `u(0) = u(1) = 0`. The genuine Eq. `\eqref{eq3-3}`–`\eqref{eq3-4}` reconstruction
`uApprox = ε • uExact` achieves `lossC = 0`, `lossB = 0`, and `lossJ = 0` (since `lossJ` omits
the factor `ε` on `[uApprox']`), yet `brokenEpsNorm ε (uApprox - uExact) → ∞` as `ε → 0⁺`. -/
theorem erratum_thm2_unscaled_flux_jump_blowup (C : ℝ) :
    ∃ (eps : ℝ), eps ∈ Set.Ioc 0 1 ∧ ∃ (x : Fin 3 → ℝ)
      (hx : Order.IsStrictIntervalSubdivision x 0 1)
      (Γ XC : Finset (Fin 1)) (gD gN : ℝ → ℝ) (α β : Fin 2 → ℝ)
      (uExact uApprox : BrokenH2 x),
      x = ![0, 1 / 2, 1] ∧
      Γ = {0} ∧
      XC = ∅ ∧
      gD = (fun _ ↦ 0) ∧
      gN = (fun _ ↦ 1) ∧
      uApprox = eps • uExact ∧
      (∀ j : Fin 2, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
        -eps * TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1 +
          TauCeti.Wkp.value 2 (uExact j) t = 0) ∧
      interiorJump hx uExact 0 = gD (interiorNode x 0) ∧
      eps * interiorDerivJump hx uExact 0 = gN (interiorNode x 0) ∧
      leftBdyTrace hx Nat.zero_lt_two uExact = 0 ∧
      rightBdyTrace hx Nat.zero_lt_two uExact = 0 ∧
      (∀ j : Fin 2,
        TauCeti.Wkp.value 2 (uApprox j) =ᵐ[volume.restrict (cellInterval x j : Set ℝ)]
          localReconstruct1D (x j.castSucc) (x j.succ) 0 (1 / eps) (α j) (β j) (fun _ ↦ 0)) ∧
      (∀ j : Fin 2, ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
        cellRep hx uApprox j t =
          localReconstruct1D (x j.castSucc) (x j.succ) 0 (1 / eps) (α j) (β j) (fun _ ↦ 0) t) ∧
      lossC hx XC uApprox = 0 ∧
      lossB hx Nat.zero_lt_two uApprox = 0 ∧
      lossJ hx Γ gD gN uApprox = 0 ∧
      C * (meshSize Nat.zero_lt_two x ^ 2 *
          (0 + interfaceSupNorm x Γ gD + interfaceSupNorm x Γ gN)) +
        C * Real.sqrt (lossC hx XC uApprox + lossB hx Nat.zero_lt_two uApprox +
          lossJ hx Γ gD gN uApprox) <
        brokenEpsNorm eps (uApprox - uExact) := by
  let m : ℝ := 2 * max C 0 + 2
  have hm : 1 ≤ m := by linarith [le_max_right C 0]
  let k₀ : ℝ := 4 * m ^ 2
  have hk₀ : 1 ≤ k₀ := by nlinarith
  let eps : ℝ := 1 / (4 * k₀ ^ 2)
  obtain ⟨hx, uExact, heps, hpde1, _, hjmp, hdjmp, hL, hR, hrep, hval, hlb⟩ :=
    exists_fluxJump_witness hk₀
  have heps_pos : 0 < eps := heps.1
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le zero_lt_one hk₀
  have h1_sub_eps : (1 / 2 : ℝ) ≤ 1 - eps := by
    have : eps ≤ 1 / 4 := by dsimp only [eps]; rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  let uApprox : BrokenH2 (![0, 1 / 2, 1] : Fin 3 → ℝ) := eps • uExact
  let d : ℝ := 8 * k₀ * Real.cosh k₀
  have hd_pos : 0 < d := by positivity
  let α : Fin 2 → ℝ := fun j ↦ if j = 0 then -(1 / d) else Real.exp (-(2 * k₀)) / d
  let β : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / d else -(Real.exp (2 * k₀) / d)
  have hsqrt_q : Real.sqrt (1 / eps) = 2 * k₀ := by
    rw [show 1 / eps = (2 * k₀) ^ 2 by simp only [eps, one_div, inv_inv]; ring,
      Real.sqrt_sq (by positivity)]
  have hrec_eq : ∀ j : Fin 2, ∀ t : ℝ,
      eps * (if j = 0 then -Real.sinh (2 * k₀ * t) / (4 * eps * k₀ * Real.cosh k₀)
        else -Real.sinh (2 * k₀ * (1 - t)) / (4 * eps * k₀ * Real.cosh k₀)) =
      localReconstruct1D ((![0, 1 / 2, 1] : Fin 3 → ℝ) j.castSucc)
        ((![0, 1 / 2, 1] : Fin 3 → ℝ) j.succ) 0 (1 / eps) (α j) (β j) (fun _ ↦ 0) t := by
    intro j t
    rw [localReconstruct1D_def, localBasis1_zero_pos (one_div_pos.mpr heps_pos),
      localBasis2_zero_pos (one_div_pos.mpr heps_pos), localParticular_def]
    simp only [zero_mul, intervalIntegral.integral_zero, add_zero, hsqrt_q]
    by_cases hj : j = 0
    · subst hj; simp only [α, β, ↓reduceIte, Real.sinh_eq]
      field_simp [heps_pos.ne', hd_pos.ne', hk₀_pos.ne', (Real.cosh_pos k₀).ne']; ring
    · have he1 : Real.exp (2 * k₀ * (1 - t)) =
          Real.exp (2 * k₀) * Real.exp (-(t * (2 * k₀))) := by rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(2 * k₀ * (1 - t))) =
          Real.exp (-(2 * k₀)) * Real.exp (t * (2 * k₀)) := by rw [← Real.exp_add]; ring_nf
      simp only [α, β, hj, ↓reduceIte, Real.sinh_eq, he1, he2]
      field_simp [heps_pos.ne', hd_pos.ne', hk₀_pos.ne', (Real.cosh_pos k₀).ne']; ring
  have hval_approx : ∀ j : Fin 2,
      TauCeti.Wkp.value 2 (uApprox j) =ᵐ[
        volume.restrict (cellInterval (![0, 1 / 2, 1] : Fin 3 → ℝ) j : Set ℝ)]
        localReconstruct1D ((![0, 1 / 2, 1] : Fin 3 → ℝ) j.castSucc)
          ((![0, 1 / 2, 1] : Fin 3 → ℝ) j.succ) 0 (1 / eps) (α j) (β j) (fun _ ↦ 0) := by
    intro j
    have hsm : (TauCeti.Wkp.value 2 (uApprox j) : ℝ → ℝ) =ᵐ[
        volume.restrict (cellInterval (![0, 1 / 2, 1] : Fin 3 → ℝ) j : Set ℝ)]
        fun t ↦ eps * TauCeti.Wkp.value 2 (uExact j) t := by
      change (TauCeti.Wkp.value 2 (eps • uExact j) : ℝ → ℝ) =ᵐ[_] _
      rw [← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply]
      exact Lp.coeFn_smul eps (TauCeti.Wkp.value 2 (uExact j))
    filter_upwards [hsm, hval j] with t ht1 ht2; rw [ht1, ht2, hrec_eq j t]
  have hrep_approx : ∀ j : Fin 2, ∀ t ∈ Set.Icc ((![0, 1 / 2, 1] : Fin 3 → ℝ) j.castSucc)
        ((![0, 1 / 2, 1] : Fin 3 → ℝ) j.succ),
      cellRep hx uApprox j t =
        localReconstruct1D ((![0, 1 / 2, 1] : Fin 3 → ℝ) j.castSucc)
          ((![0, 1 / 2, 1] : Fin 3 → ℝ) j.succ) 0 (1 / eps) (α j) (β j) (fun _ ↦ 0) t :=
    fun j t ht ↦ by rw [show uApprox = eps • uExact from rfl, cellRep_smul, hrep j t ht, hrec_eq]
  have hlossC : lossC hx (∅ : Finset (Fin 1)) uApprox = 0 := by rw [lossC_def, Finset.sum_empty]
  have hlossB : lossB hx Nat.zero_lt_two uApprox = 0 := by
    rw [lossB_eq_zero_iff]
    simp only [uApprox, leftBdyTrace_smul, rightBdyTrace_smul, hL, hR, mul_zero, and_self]
  have hlossJ : lossJ hx ({0} : Finset (Fin 1)) (fun _ ↦ 0) (fun _ ↦ 1) uApprox = 0 := by
    rw [lossJ_eq_zero_iff]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi
    exact ⟨by rw [interiorJump_smul, hjmp, mul_zero],
      by rw [interiorDerivJump_smul]; exact (hdjmp : eps * interiorDerivJump hx uExact 0 = 1)⟩
  have hnorm_lb : m / 2 ≤ brokenEpsNorm eps (uApprox - uExact) := by
    have hdiff : uApprox - uExact = (eps - 1) • uExact := by
      ext j; simp only [uApprox, Pi.sub_apply, Pi.smul_apply]; rw [sub_smul, one_smul]
    rw [hdiff, brokenEpsNorm_smul, abs_of_nonpos (by linarith [heps.2]), neg_sub,
      brokenEpsNorm_def]
    have hnorm_exact : m ≤ Real.sqrt (brokenEpsNormSq eps uExact) := by
      have hm2 : m ^ 2 ≤ k₀ / 2 := by dsimp only [k₀]; nlinarith
      exact Real.le_sqrt_of_sq_le (by linarith)
    nlinarith
  have hrhs_lt : C * (meshSize Nat.zero_lt_two (![0, 1 / 2, 1] : Fin 3 → ℝ) ^ 2 *
      (0 + interfaceSupNorm (![0, 1 / 2, 1] : Fin 3 → ℝ) {0} (fun _ ↦ 0) +
        interfaceSupNorm (![0, 1 / 2, 1] : Fin 3 → ℝ) {0} (fun _ ↦ 1))) +
      C * Real.sqrt (lossC hx ∅ uApprox + lossB hx Nat.zero_lt_two uApprox +
        lossJ hx {0} (fun _ ↦ 0) (fun _ ↦ 1) uApprox) < m / 2 := by
    have hmesh_le := meshSize_le_totalLength Nat.zero_lt_two hx
    have hmesh_nn := (meshSize_pos Nat.zero_lt_two hx).le
    rw [show (1 : ℝ) - 0 = 1 by ring] at hmesh_le
    rw [hlossC, hlossB, hlossJ]
    simp only [interfaceSupNorm_def, Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton,
      abs_zero, abs_one, add_zero, zero_add, Real.sqrt_zero, mul_zero, mul_one]
    have hsq_le : meshSize Nat.zero_lt_two (![0, 1 / 2, 1] : Fin 3 → ℝ) ^ 2 ≤ 1 := by nlinarith
    have hC_bd : C * meshSize Nat.zero_lt_two (![0, 1 / 2, 1] : Fin 3 → ℝ) ^ 2 ≤ max C 0 :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hsq_le (le_max_right C 0)).trans (mul_one _).le)
    linarith [show max C 0 < m / 2 by dsimp only [m]; linarith]
  exact ⟨eps, heps, ![0, 1 / 2, 1], hx, {0}, ∅, fun _ ↦ 0, fun _ ↦ 1, α, β, uExact, uApprox,
    rfl, rfl, rfl, rfl, rfl, rfl, hpde1, hjmp, hdjmp, hL, hR, hval_approx, hrep_approx,
    hlossC, hlossB, hlossJ, lt_of_lt_of_le hrhs_lt hnorm_lb⟩

end Theorem2Errata

end Papers.arxiv_2409_10284

end
