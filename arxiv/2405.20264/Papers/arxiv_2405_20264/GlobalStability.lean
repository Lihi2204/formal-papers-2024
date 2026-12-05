module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v1),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.LocalStability
public import PaperLib.Analysis.ODE.CompactExit

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.Compartmental
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive Invariance, Global Forward Well-Posedness, and Global DFE Stability (Theorem 2)

This module formalizes positive invariance, global forward ODE existence/uniqueness, dissipativity,
and Theorem 2 (`th:GAS_R0`, `main.tex:337-346, 1529-1625`) for:

  Clotilde Djuikem & Julien Arino, "Transmission of multiple pathogens across species",
  `arXiv:2405.20264v1`, DOI `10.1007/s11538-025-01469-3`.

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open Topology Filter
open scoped Matrix

public section

/-! ### 1. Positive Invariance, Global Well-Posedness, and Dissipativity -/

section GlobalWellPosedness

private def speciesOf {σ ν : Type*} : CompIdx σ ν → σ
  | CompIdx.S q => q
  | CompIdx.L q _ => q
  | CompIdx.I q _ => q
  | CompIdx.R q => q

/-- The biologically feasible domain `omegaSet p` is compact. -/
theorem isCompact_omegaSet {σ ν : Type*} [Fintype ν] (p : ModelParams σ ν) :
    IsCompact (omegaSet p) := by
  let box : Set (CompIdx σ ν → ℝ) :=
    Set.pi Set.univ (fun c : CompIdx σ ν ↦ Set.Icc 0 (S0 p (speciesOf c)))
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : omegaSet p ⊆ box := by
    intro x hx c _
    rw [mem_omegaSet_iff] at hx
    refine ⟨hx.1 c, ?_⟩
    cases c with
    | S q =>
        dsimp only [speciesOf]
        have hpop := hx.2 q
        rw [totalPop_apply] at hpop
        have hL : 0 ≤ ∑ v : ν, x (CompIdx.L q v) := Finset.sum_nonneg fun v _ ↦ hx.1 _
        have hI : 0 ≤ ∑ v : ν, x (CompIdx.I q v) := Finset.sum_nonneg fun v _ ↦ hx.1 _
        linarith [hx.1 (CompIdx.R q)]
    | L q v =>
        dsimp only [speciesOf]
        have hpop := hx.2 q
        rw [totalPop_apply] at hpop
        have hLv : x (CompIdx.L q v) ≤ ∑ w : ν, x (CompIdx.L q w) :=
          Finset.single_le_sum (fun w _ ↦ hx.1 _) (Finset.mem_univ v)
        have hI : 0 ≤ ∑ w : ν, x (CompIdx.I q w) := Finset.sum_nonneg fun w _ ↦ hx.1 _
        linarith [hx.1 (CompIdx.S q), hx.1 (CompIdx.R q)]
    | I q v =>
        dsimp only [speciesOf]
        have hpop := hx.2 q
        rw [totalPop_apply] at hpop
        have hL : 0 ≤ ∑ w : ν, x (CompIdx.L q w) := Finset.sum_nonneg fun w _ ↦ hx.1 _
        have hIv : x (CompIdx.I q v) ≤ ∑ w : ν, x (CompIdx.I q w) :=
          Finset.single_le_sum (fun w _ ↦ hx.1 _) (Finset.mem_univ v)
        linarith [hx.1 (CompIdx.S q), hx.1 (CompIdx.R q)]
    | R q =>
        dsimp only [speciesOf]
        have hpop := hx.2 q
        rw [totalPop_apply] at hpop
        have hL : 0 ≤ ∑ v : ν, x (CompIdx.L q v) := Finset.sum_nonneg fun v _ ↦ hx.1 _
        have hI : 0 ≤ ∑ v : ν, x (CompIdx.I q v) := Finset.sum_nonneg fun v _ ↦ hx.1 _
        linarith [hx.1 (CompIdx.S q)]
  have hclosed : IsClosed (omegaSet p) := by
    have heq : omegaSet p =
        (⋂ c : CompIdx σ ν, {x : CompIdx σ ν → ℝ | 0 ≤ x c}) ∩
          (⋂ q : σ, {x : CompIdx σ ν → ℝ | totalPop x q ≤ S0 p q}) := by
      ext x
      simp only [mem_omegaSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun c ↦ isClosed_le continuous_const (continuous_apply c))
      (isClosed_iInter fun q ↦ isClosed_le ?_ continuous_const)
    simp_rw [totalPop_def]
    exact (((continuous_apply (CompIdx.S q)).add
      (continuous_finsetSum _ fun v _ ↦ continuous_apply (CompIdx.L q v))).add
      (continuous_finsetSum _ fun v _ ↦ continuous_apply (CompIdx.I q v))).add
      (continuous_apply (CompIdx.R q))
  exact hbox_comp.of_isClosed_subset hclosed hsub

/-- The disease-free equilibrium `dfeState p` belongs to `omegaSet p`. -/
theorem dfeState_mem_omegaSet {σ ν : Type*} [Fintype ν] (p : ModelParams σ ν) :
    dfeState p ∈ omegaSet p := by
  rw [mem_omegaSet_iff]
  refine ⟨fun c ↦ ?_, fun q ↦ by simp⟩
  cases c with
  | S q => rw [dfeState_S]; exact (S0_pos p q).le
  | L _ _ => rw [dfeState_L]
  | I _ _ => rw [dfeState_I]
  | R _ => rw [dfeState_R]

/-- `slirVecField p` points inward on the boundary of the nonnegative orthant. -/
theorem slirVecField_inward_nonnegOrthant {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) {x : CompIdx σ ν → ℝ} (hx : ∀ j, 0 ≤ x j)
    (c : CompIdx σ ν) (hxc : x c = 0) :
    0 ≤ slirVecField p x c := by
  cases c with
  | S q =>
      simp only [slirVecField_S, hxc, mul_zero, sub_zero]
      exact (p.hb q).le
  | L q v =>
      simp only [slirVecField_L, hxc, mul_zero, sub_zero]
      exact mul_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (p.hβ q r v) (hx _)) (hx _)
  | I q v =>
      simp only [slirVecField_I, hxc, mul_zero, sub_zero]
      exact mul_nonneg (p.hε q v).le (hx _)
  | R q =>
      simp only [slirVecField_R, hxc, mul_zero, sub_zero]
      exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (p.hγ q v).le (hx _)

/-- Along any solution segment, total species size `totalPop (x t) q` solves
`N_q' = b_q - d_q * N_q`. -/
theorem totalPop_hasDerivWithinAt {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) {x : ℝ → CompIdx σ ν → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (slirVecField p (x t)) s t) (q : σ) :
    HasDerivWithinAt (fun τ ↦ totalPop (x τ) q) (p.b q - p.d q * totalPop (x t) q) s t := by
  have hcoord : ∀ c, HasDerivWithinAt (fun τ ↦ x τ c) (slirVecField p (x t) c) s t :=
    hasDerivWithinAt_pi.mp hx
  have htot : (fun τ ↦ totalPop (x τ) q) = fun τ ↦
      x τ (CompIdx.S q) + (∑ v : ν, x τ (CompIdx.L q v)) +
        (∑ v : ν, x τ (CompIdx.I q v)) + x τ (CompIdx.R q) :=
    funext fun τ ↦ totalPop_apply (x τ) q
  have hsum : HasDerivWithinAt (fun τ ↦ totalPop (x τ) q)
      (slirVecField p (x t) (CompIdx.S q) + (∑ v : ν, slirVecField p (x t) (CompIdx.L q v)) +
        (∑ v : ν, slirVecField p (x t) (CompIdx.I q v)) + slirVecField p (x t) (CompIdx.R q))
      s t := by
    rw [htot]
    exact (((hcoord (CompIdx.S q)).add
      (HasDerivWithinAt.fun_sum fun v _ ↦ hcoord (CompIdx.L q v))).add
      (HasDerivWithinAt.fun_sum fun v _ ↦ hcoord (CompIdx.I q v))).add (hcoord (CompIdx.R q))
  convert hsum using 1
  simp only [slirVecField_S, slirVecField_L, slirVecField_I, slirVecField_R, totalPop_apply,
    Finset.sum_sub_distrib, add_mul, mul_add]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  ring

private lemma nonneg_of_isLocalForwardODESol {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) {x : ℝ → CompIdx σ ν → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hx₀ : ∀ c, 0 ≤ x 0 c) (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt x (slirVecField p (x t)) t) :
    ∀ t ∈ Set.Icc 0 T, ∀ c, 0 ≤ x t c := by
  rcases hT.eq_or_lt with rfl | hTpos
  · intro t ht
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact hx₀
  · obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hx_cont.norm)
    let B : ℝ := max M 0
    have hB0 : 0 ≤ B := le_max_right _ _
    have hBound : ∀ t ∈ Set.Icc 0 T, ∀ c, |x t c| ≤ B := fun t ht c ↦ by
      have hnt : ‖x t‖ ≤ M := hM ⟨t, ht, rfl⟩
      have hct : |x t c| ≤ ‖x t‖ := norm_le_pi_norm (x t) c
      exact hct.trans (hnt.trans (le_max_left _ _))
    have hBB : -B ≤ B := by linarith
    let e := EuclideanSpace.equiv (CompIdx σ ν) ℝ
    let eSymm := e.symm.toContinuousLinearMap
    let eFwd := e.toContinuousLinearMap
    let y : ℝ → EuclideanSpace ℝ (CompIdx σ ν) := fun t ↦ e.symm (x t)
    have hy_cont : ContinuousOn y (Set.Icc 0 T) := e.symm.continuous.comp_continuousOn hx_cont
    have hy0 : y 0 ∈ ODE.nonnegOrthant (CompIdx σ ν) := fun c ↦ hx₀ c
    let v : ℝ → EuclideanSpace ℝ (CompIdx σ ν) → EuclideanSpace ℝ (CompIdx σ ν) :=
      fun _ z ↦ e.symm (slirVecField p (e (ODE.clampCube hBB z)))
    have hy_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y (v t (y t)) t := by
      intro t ht
      have hmem : y t ∈ ODE.boxCube (CompIdx σ ν) (-B) B := fun c ↦ by
        have hb := hBound t (Set.Ioo_subset_Icc_self ht) c
        exact abs_le.mp hb
      have hcl : ODE.clampCube hBB (y t) = y t := ODE.clampCube_eq_self hBB hmem
      have heq : v t (y t) = e.symm (slirVecField p (x t)) := by
        dsimp [v]; rw [hcl, e.apply_symm_apply]
      rw [heq]
      exact e.symm.hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)
    let K : Set (CompIdx σ ν → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-B) B)
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hloc : LocallyLipschitzOn Set.univ (slirVecField p) :=
      (contDiff_slirVecField p).locallyLipschitz.locallyLipschitzOn
    obtain ⟨Lf, hLf⟩ := (hloc.mono (Set.subset_univ K)).exists_lipschitzOnWith_of_compact hK_comp
    have hyK : ∀ z : EuclideanSpace ℝ (CompIdx σ ν), e (ODE.clampCube hBB z) ∈ K := fun z c _ ↦
      ODE.clampCube_mem_boxCube hBB z c
    let L : ℝ := ‖eSymm‖ * ((Lf : ℝ) * ‖eFwd‖)
    have hv_lip : ∀ t ∈ Set.Ioo 0 T, ∀ z₁ z₂, ‖v t z₁ - v t z₂‖ ≤ L * ‖z₁ - z₂‖ := by
      intro _ _ z₁ z₂
      have he1 : dist (eSymm (slirVecField p (e (ODE.clampCube hBB z₁))))
            (eSymm (slirVecField p (e (ODE.clampCube hBB z₂)))) ≤
          ‖eSymm‖ * dist (slirVecField p (e (ODE.clampCube hBB z₁)))
            (slirVecField p (e (ODE.clampCube hBB z₂))) := by
        simpa only [coe_nnNorm] using eSymm.lipschitzWith.dist_le_mul _ _
      have he2 : dist (eFwd (ODE.clampCube hBB z₁)) (eFwd (ODE.clampCube hBB z₂)) ≤
          ‖eFwd‖ * dist (ODE.clampCube hBB z₁) (ODE.clampCube hBB z₂) := by
        simpa only [coe_nnNorm] using eFwd.lipschitzWith.dist_le_mul _ _
      calc ‖v 0 z₁ - v 0 z₂‖
          = dist (eSymm (slirVecField p (e (ODE.clampCube hBB z₁))))
              (eSymm (slirVecField p (e (ODE.clampCube hBB z₂)))) := (dist_eq_norm _ _).symm
        _ ≤ ‖eSymm‖ * dist (slirVecField p (e (ODE.clampCube hBB z₁)))
              (slirVecField p (e (ODE.clampCube hBB z₂))) := he1
        _ ≤ ‖eSymm‖ * ((Lf : ℝ) * dist (eFwd (ODE.clampCube hBB z₁))
              (eFwd (ODE.clampCube hBB z₂))) := by
            gcongr
            exact hLf.dist_le_mul _ (hyK z₁) _ (hyK z₂)
        _ ≤ ‖eSymm‖ * ((Lf : ℝ) * (‖eFwd‖ *
              dist (ODE.clampCube hBB z₁) (ODE.clampCube hBB z₂))) := by
            gcongr
        _ ≤ ‖eSymm‖ * ((Lf : ℝ) * (‖eFwd‖ * (1 * dist z₁ z₂))) := by
            gcongr
            exact (ODE.lipschitzWith_one_clampCube hBB).dist_le_mul z₁ z₂
        _ = L * ‖z₁ - z₂‖ := by rw [dist_eq_norm]; ring
    have hv_inward : ∀ t ∈ Set.Ioo 0 T, ∀ z ∈ ODE.nonnegOrthant (CompIdx σ ν), ∀ c,
        z c = 0 → 0 ≤ v t z c := by
      intro _ _ z hz c hzc
      have hcl_nn : ∀ j, 0 ≤ (e (ODE.clampCube hBB z)) j := fun j ↦ by
        change 0 ≤ ODE.clampCube hBB z j
        rw [ODE.clampCube_apply, Set.coe_projIcc]
        exact le_max_of_le_right (le_min hB0 (hz j))
      have hcl_c : (e (ODE.clampCube hBB z)) c = 0 := by
        change ODE.clampCube hBB z c = 0
        rw [ODE.clampCube_apply, hzc]
        exact congrArg Subtype.val (Set.projIcc_of_mem hBB ⟨by linarith, hB0⟩)
      exact slirVecField_inward_nonnegOrthant p hcl_nn c hcl_c
    exact ODE.mem_nonnegOrthant_of_inward hy_cont hy_deriv hy0 hv_lip hv_inward

/-- Every local forward solution starting in `omegaSet p` remains in `omegaSet p` on `[0, T]`. -/
theorem mem_omegaSet_of_isLocalForwardODESol {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) {x₀ : CompIdx σ ν → ℝ} {T : ℝ} {x : ℝ → CompIdx σ ν → ℝ}
    (hx₀ : x₀ ∈ omegaSet p) (hx : ODE.IsLocalForwardODESol (slirVecField p) Set.univ x₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ omegaSet p := by
  rw [mem_omegaSet_iff] at hx₀
  have hx_nn : ∀ t ∈ Set.Icc 0 T, ∀ c, 0 ≤ x t c :=
    nonneg_of_isLocalForwardODESol p hx.nonneg (fun c ↦ hx.apply_zero ▸ hx₀.1 c)
      hx.continuousOn (fun t ht ↦ hx.hasDerivAt ht)
  have hx_pop : ∀ t ∈ Set.Icc 0 T, ∀ q, totalPop (x t) q ≤ S0 p q := by
    intro t ht q
    rcases hx.nonneg.eq_or_lt with rfl | hTpos
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      rw [hx.apply_zero]
      exact hx₀.2 q
    · let y : ℝ → ℝ := fun τ ↦ totalPop (x τ) q
      have hy_cont : ContinuousOn y (Set.Icc 0 T) := by
        dsimp only [y]
        simp_rw [totalPop_def]
        have hcoord : ∀ c, ContinuousOn (fun τ ↦ x τ c) (Set.Icc 0 T) :=
          fun c ↦ (continuous_apply c).comp_continuousOn hx.continuousOn
        exact (((hcoord _).add (continuousOn_finsetSum _ fun v _ ↦ hcoord _)).add
          (continuousOn_finsetSum _ fun v _ ↦ hcoord _)).add (hcoord _)
      have hy_Ico : ∀ s ∈ Set.Ico 0 T, y s ≤ S0 p q :=
        ODE.le_of_hasDerivWithinAt_nonpos_of_gt (hy_cont.mono Set.Ico_subset_Icc_self)
          (fun s hs ↦ totalPop_hasDerivWithinAt p (hx.hasDerivWithinAt_Ici hs) q)
          (by simpa [y, hx.apply_zero] using hx₀.2 q)
          (fun s _ hgt ↦ by
            have hS0 : p.b q = p.d q * S0 p q := by
              rw [S0_apply]; field_simp [(p.hd q).ne']
            linarith [mul_lt_mul_of_pos_left hgt (p.hd q)])
      have hclosed : IsClosed {s ∈ Set.Icc 0 T | y s ≤ S0 p q} :=
        hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hsub : Set.Ico 0 T ⊆ {s ∈ Set.Icc 0 T | y s ≤ S0 p q} :=
        fun s hs ↦ ⟨Set.Ico_subset_Icc_self hs, hy_Ico s hs⟩
      have hTmem : t ∈ closure (Set.Ico 0 T) := by
        rw [closure_Ico hTpos.ne]
        exact ht
      exact (hclosed.closure_subset_iff.mpr hsub hTmem).2
  intro t ht
  rw [mem_omegaSet_iff]
  exact ⟨hx_nn t ht, hx_pop t ht⟩

/-- The feasible set `omegaSet p` is positively invariant under `slirVecField p`. -/
theorem isPositivelyInvariant_omegaSet {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) :
    ODE.IsPositivelyInvariant (slirVecField p) (omegaSet p) := by
  rw [ODE.isPositivelyInvariant_iff]
  intro x hx hx₀ t ht
  exact mem_omegaSet_of_isLocalForwardODESol p hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Every initial state `x₀ ∈ omegaSet p` admits a unique global forward solution in
`omegaSet p`. -/
theorem existsUnique_globalForwardODESol_omegaSet {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) {x₀ : CompIdx σ ν → ℝ} (hx₀ : x₀ ∈ omegaSet p) :
    ∃ x : ℝ → CompIdx σ ν → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) (omegaSet p) x₀ x ∧
        ∀ y : ℝ → CompIdx σ ν → ℝ,
          ODE.IsGlobalForwardODESol (slirVecField p) (omegaSet p) x₀ y →
            Set.EqOn y x (Set.Ici 0) := by
  have hv_lip : LocallyLipschitzOn Set.univ (slirVecField p) :=
    (contDiff_slirVecField p).locallyLipschitz.locallyLipschitzOn
  obtain ⟨x, hx, hx_trap, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ hv_lip (isCompact_omegaSet p) (Set.subset_univ _) hx₀
    (fun T _ y hy ↦ mem_omegaSet_of_isLocalForwardODESol p hx₀ hy)
  refine ⟨x, ?_, fun y hy ↦ huniq y (hy.mono_domain (Set.subset_univ _))⟩
  exact ⟨hx.apply_zero, fun t ht ↦ hx_trap t ht, fun t ht ↦ hx.hasDerivWithinAt ht⟩

/-- Dissipativity of System `(1)`: every global forward solution with nonnegative initial state
remains nonnegative and eventually enters `Ω_δ` (`totalPop ≤ b_q / d_q + δ`) for every `δ > 0`. -/
theorem omegaSet_dissipative {σ ν : Type*} [Fintype σ] [Fintype ν]
    (p : ModelParams σ ν) {x₀ : CompIdx σ ν → ℝ} (hx₀ : ∀ c, 0 ≤ x₀ c)
    {x : ℝ → CompIdx σ ν → ℝ} (hx : ODE.IsGlobalForwardODESol (slirVecField p) Set.univ x₀ x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T, (∀ c, 0 ≤ x t c) ∧ ∀ q, totalPop (x t) q ≤ S0 p q + δ := by
  have hx_nn : ∀ t ≥ (0 : ℝ), ∀ c, 0 ≤ x t c := fun t ht ↦
    nonneg_of_isLocalForwardODESol p ht (fun c ↦ hx.apply_zero ▸ hx₀ c)
      (hx.restrict_Icc ht).continuousOn (fun s hs ↦ (hx.restrict_Icc ht).hasDerivAt hs) t
      ⟨ht, le_rfl⟩
  have hlim : ∀ q : σ, Filter.Tendsto (fun t ↦ totalPop (x t) q - S0 p q) Filter.atTop (𝓝 0) := by
    intro q
    let y : ℝ → ℝ := fun t ↦ totalPop (x t) q - S0 p q
    have hy : ∀ t ≥ (0 : ℝ), HasDerivWithinAt y (-p.d q * y t) (Set.Ici 0) t := fun t ht ↦ by
      have hd := (totalPop_hasDerivWithinAt p (hx.hasDerivWithinAt ht) q).sub_const (S0 p q)
      convert hd using 1
      have hS0 : p.b q = p.d q * S0 p q := by rw [S0_apply]; field_simp [(p.hd q).ne']
      dsimp [y]; rw [hS0]; ring
    exact ODE.tendsto_zero_of_hasDerivWithinAt_mul_neg (neg_neg_iff_pos.mpr (p.hd q)) hy
  have hev : ∀ᶠ t : ℝ in Filter.atTop, ∀ q : σ, totalPop (x t) q - S0 p q ≤ δ :=
    Filter.eventually_all.mpr fun q ↦
      (hlim q).eventually (Iio_mem_nhds hδ) |>.mono fun _ h ↦ h.le
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max T₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  exact ⟨hx_nn t ((le_max_right _ _).trans ht),
    fun q ↦ by linarith [hT₀ t ((le_max_left _ _).trans ht) q]⟩

end GlobalWellPosedness

/-! ### 2. Global Asymptotic Stability of the DFE (Theorem 2) -/

section Theorem2GAS

private lemma exists_pos_left_weight_G_sub_W {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (hR0 : R0 p < 1) :
    ∃ (ℓ : InfIdx σ ν → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < ℓ i) ∧
      ∀ i, ((GMatrix p - WMatrix p)ᵀ *ᵥ ℓ) i ≤ -c * ℓ i := by
  by_cases hne : Nonempty (InfIdx σ ν)
  · have : Nonempty (InfIdx σ ν) := hne
    let ℓ := posLeftWeight p
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun i : InfIdx σ ν ↦ -((GMatrix p - WMatrix p)ᵀ *ᵥ ℓ) i / ℓ i)
    have hc_pos : 0 < c := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact div_pos (neg_pos.mpr (G_sub_W_transpose_mulVec_posLeftWeight_neg p hR0 i))
        (posLeftWeight_pos p hR0 i)
    refine ⟨ℓ, c, hc_pos, posLeftWeight_pos p hR0, fun i ↦ ?_⟩
    have hci : c ≤ -((GMatrix p - WMatrix p)ᵀ *ᵥ ℓ) i / ℓ i :=
      Finset.inf'_le (fun j : InfIdx σ ν ↦ -((GMatrix p - WMatrix p)ᵀ *ᵥ ℓ) j / ℓ j)
        (Finset.mem_univ i)
    have hℓ := posLeftWeight_pos p hR0 i
    have hmul := (le_div_iff₀ hℓ).mp hci
    linarith
  · have h_empty : IsEmpty (InfIdx σ ν) := not_nonempty_iff.mp hne
    exact ⟨posLeftWeight p, 1, zero_lt_one,
      fun i ↦ False.elim (h_empty.false i), fun i ↦ False.elim (h_empty.false i)⟩

/-- Exponential affine comparison: if `y' = -μ y + g` with `μ > 0` and `g → 0`, then `y → 0`. -/
lemma tendsto_zero_of_hasDerivWithinAt_affine_tendsto_zero
    {y y' g : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hy_cont : ContinuousOn y (Set.Ici 0))
    (hy_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt y (y' t) (Set.Ici t) t)
    (hy_eq : ∀ t ≥ (0 : ℝ), y' t = -μ * y t + g t)
    (hg : Filter.Tendsto g Filter.atTop (𝓝 0)) :
    Filter.Tendsto y Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg (μ * ε / 2) (by positivity)
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hsub : Set.Ici T ⊆ Set.Ici 0 := Set.Ici_subset_Ici.mpr hT_nn
  have hg_bd : ∀ s ≥ T, |g s| ≤ μ * ε / 2 := fun s hs ↦ by
    have h := hT₀ s ((le_max_left _ _).trans hs)
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have hpos_bd : ∀ t ≥ T,
      y t ≤ y T * Real.exp (-μ * (t - T)) +
        ((μ * ε / 2) / μ) * (1 - Real.exp (-μ * (t - T))) :=
    fun t ht ↦ ODE.le_affine_exp_of_hasDerivWithinAt_le hμ (hy_cont.mono hsub)
      (fun s hs ↦ hy_deriv s (hsub hs))
      (fun s hs ↦ by linarith [hy_eq s (hsub hs), (abs_le.mp (hg_bd s hs)).2]) ht
  have hneg_bd : ∀ t ≥ T,
      -y t ≤ (-y T) * Real.exp (-μ * (t - T)) +
        ((μ * ε / 2) / μ) * (1 - Real.exp (-μ * (t - T))) :=
    fun t ht ↦ ODE.le_affine_exp_of_hasDerivWithinAt_le hμ (hy_cont.mono hsub).neg
      (fun s hs ↦ (hy_deriv s (hsub hs)).neg)
      (fun s hs ↦ by
        change -y' s ≤ -μ * (-y s) + μ * ε / 2
        linarith [hy_eq s (hsub hs), (abs_le.mp (hg_bd s hs)).1]) ht
  have hlim_exp :
      Filter.Tendsto (fun t ↦ |y T| * Real.exp (-μ * (t - T))) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun t ↦ (-μ) * (t - T)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hμ)
        (Filter.tendsto_atTop_add_const_right _ (-T) Filter.tendsto_id)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hpow).const_mul |y T|
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim_exp (ε / 2) (by positivity)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  have hexp_pos : 0 < Real.exp (-μ * (t - T)) := Real.exp_pos _
  have hexp_le : Real.exp (-μ * (t - T)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hμ_cancel : (μ * ε / 2) / μ = ε / 2 := by field_simp [hμ.ne']
  have htail : ((μ * ε / 2) / μ) * (1 - Real.exp (-μ * (t - T))) ≤ ε / 2 := by
    rw [hμ_cancel]
    nlinarith
  have hhead : |y T| * Real.exp (-μ * (t - T)) < ε / 2 := by
    have h := hT₁ t htT₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) hexp_pos.le)] at h
    exact h
  have hy_abs : |y t| ≤ |y T| * Real.exp (-μ * (t - T)) + ε / 2 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := hneg_bd t htT
      have h2 : (-y T) * Real.exp (-μ * (t - T)) ≤ |y T| * Real.exp (-μ * (t - T)) :=
        mul_le_mul_of_nonneg_right (neg_le_abs (y T)) hexp_pos.le
      linarith
    · have h1 := hpos_bd t htT
      have h2 : y T * Real.exp (-μ * (t - T)) ≤ |y T| * Real.exp (-μ * (t - T)) :=
        mul_le_mul_of_nonneg_right (le_abs_self (y T)) hexp_pos.le
      linarith
  rw [Real.dist_eq, sub_zero]
  linarith

/-- **Theorem 2 (`th:GAS_R0`)**: if `R0 p < 1`, then the disease-free equilibrium `dfeState p` is
globally asymptotically stable in `omegaSet p`. -/
theorem theorem2_gas_R0 {σ ν : Type*} [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (hR0 : R0 p < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (slirVecField p) (omegaSet p) (dfeState p) := by
  rw [ODE.isGloballyAsymptoticallyStableIn_iff]
  refine ⟨dfeState_mem_omegaSet p,
    (dfe_isLocallyAsymptoticallyStable_of_R0_lt_one p hR0).isLyapunovStable, ?_⟩
  intro x hx hx₀
  have hx_omega : ∀ t ≥ (0 : ℝ), x t ∈ omegaSet p :=
    fun t ht ↦ isPositivelyInvariant_omegaSet p x hx hx₀ t ht
  have hx_nn : ∀ t ≥ (0 : ℝ), ∀ c, 0 ≤ x t c :=
    fun t ht ↦ ((mem_omegaSet_iff p _).mp (hx_omega t ht)).1
  have hx_S_le : ∀ t ≥ (0 : ℝ), ∀ q, x t (CompIdx.S q) ≤ S0 p q := fun t ht q ↦ by
    have hpop := ((mem_omegaSet_iff p _).mp (hx_omega t ht)).2 q
    rw [totalPop_apply] at hpop
    have hL : 0 ≤ ∑ v : ν, x t (CompIdx.L q v) := Finset.sum_nonneg fun v _ ↦ hx_nn t ht _
    have hI : 0 ≤ ∑ v : ν, x t (CompIdx.I q v) := Finset.sum_nonneg fun v _ ↦ hx_nn t ht _
    linarith [hx_nn t ht (CompIdx.R q)]
  obtain ⟨ℓ, c, hc_pos, hℓ_pos, hℓ_ineq⟩ := exists_pos_left_weight_G_sub_W p hR0
  let xInf : ℝ → InfIdx σ ν → ℝ := fun t ↦
    Sum.elim (fun qv ↦ x t (CompIdx.L qv.1 qv.2)) (fun qv ↦ x t (CompIdx.I qv.1 qv.2))
  let V : ℝ → ℝ := fun t ↦ ∑ i : InfIdx σ ν, ℓ i * xInf t i
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t ht ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hℓ_pos i).le
      (by rcases i with ⟨q, v⟩ | ⟨q, v⟩ <;> exact hx_nn t ht _)
  have hcoord_cont : ∀ j, ContinuousOn (fun t ↦ x t j) (Set.Ici 0) :=
    fun j ↦ (continuous_apply j).comp_continuousOn hx.continuousOn
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul
      (by rcases i with ⟨q, v⟩ | ⟨q, v⟩ <;> exact hcoord_cont _)
  let V' : ℝ → ℝ := fun t ↦
    (∑ q : σ, ∑ v : ν, ℓ (Sum.inl (q, v)) * slirVecField p (x t) (CompIdx.L q v)) +
      (∑ q : σ, ∑ v : ν, ℓ (Sum.inr (q, v)) * slirVecField p (x t) (CompIdx.I q v))
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt V (V' t) (Set.Ici t) t := fun t ht ↦ by
    have hc_deriv : ∀ j,
        HasDerivWithinAt (fun τ ↦ x τ j) (slirVecField p (x t) j) (Set.Ici t) t :=
      hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt_Ici ht)
    have hV_eq : V = fun τ ↦
        (∑ q : σ, ∑ v : ν, ℓ (Sum.inl (q, v)) * x τ (CompIdx.L q v)) +
          (∑ q : σ, ∑ v : ν, ℓ (Sum.inr (q, v)) * x τ (CompIdx.I q v)) := by
      ext τ; dsimp [V]; rw [sum_infIdx]; rfl
    rw [hV_eq]
    exact (HasDerivWithinAt.fun_sum fun q _ ↦ HasDerivWithinAt.fun_sum fun v _ ↦
      (hc_deriv (CompIdx.L q v)).const_mul _).add
      (HasDerivWithinAt.fun_sum fun q _ ↦ HasDerivWithinAt.fun_sum fun v _ ↦
        (hc_deriv (CompIdx.I q v)).const_mul _)
  have hV'_le : ∀ t ≥ (0 : ℝ), V' t ≤ -c * V t := fun t ht ↦ by
    have hS_replace : ∀ q v,
        ℓ (Sum.inl (q, v)) * ((∑ r : σ, p.β q r v * x t (CompIdx.I r v)) * x t (CompIdx.S q)) ≤
          ℓ (Sum.inl (q, v)) * ((∑ r : σ, p.β q r v * x t (CompIdx.I r v)) * S0 p q) := by
      intro q v
      have hsum_nn : 0 ≤ ∑ r : σ, p.β q r v * x t (CompIdx.I r v) :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (p.hβ q r v) (hx_nn t ht _)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hx_S_le t ht q) hsum_nn) (hℓ_pos _).le
    have hV'_bound : V' t ≤ ℓ ⬝ᵥ ((GMatrix p - WMatrix p) *ᵥ xInf t) := by
      have hdot : ℓ ⬝ᵥ ((GMatrix p - WMatrix p) *ᵥ xInf t) =
          (∑ q : σ, ∑ v : ν, ℓ (Sum.inl (q, v)) *
            ((∑ r : σ, S0 p q * p.β q r v * x t (CompIdx.I r v)) -
              (p.ε q v + p.d q) * x t (CompIdx.L q v))) +
            (∑ q : σ, ∑ v : ν, ℓ (Sum.inr (q, v)) *
              (p.ε q v * x t (CompIdx.L q v) - (p.γ q v + p.d q) * x t (CompIdx.I q v))) := by
        rw [dotProduct, sum_infIdx]
        congr 1
        · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          congr 1
          rw [Matrix.sub_mulVec, Pi.sub_apply]
          simp only [Matrix.mulVec, dotProduct]
          rw [sum_infIdx, sum_infIdx]
          simp only [GMatrix_inl_inl, zero_mul, Finset.sum_const_zero, zero_add, GMatrix_inl_inr,
            G12Matrix_apply, WMatrix_inl_inl, W11Matrix_apply, Prod.mk.injEq, WMatrix_inl_inr,
            add_zero]
          have hG : (∑ r : σ, ∑ w : ν, (if v = w then S0 p q * p.β q r v else 0) *
              xInf t (Sum.inr (r, w))) = ∑ r : σ, S0 p q * p.β q r v * x t (CompIdx.I r v) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_eq_single v]
            · simp [xInf]
            · intro w _ hvw; simp [Ne.symm hvw]
            · intro hv; exact absurd (Finset.mem_univ v) hv
          have hW : (∑ r : σ, ∑ w : ν, (if q = r ∧ v = w then p.ε q v + p.d q else 0) *
              xInf t (Sum.inl (r, w))) = (p.ε q v + p.d q) * x t (CompIdx.L q v) := by
            rw [Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single v]
              · simp [xInf]
              · intro w _ hvw; simp [Ne.symm hvw]
              · intro hv; exact absurd (Finset.mem_univ v) hv
            · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
            · intro hq; exact absurd (Finset.mem_univ q) hq
          rw [hG, hW]
        · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          congr 1
          rw [Matrix.sub_mulVec, Pi.sub_apply]
          simp only [Matrix.mulVec, dotProduct]
          rw [sum_infIdx, sum_infIdx]
          simp only [GMatrix_inr_inl, zero_mul, Finset.sum_const_zero, GMatrix_inr_inr, add_zero,
            WMatrix_inr_inl, W21Matrix_apply, Prod.mk.injEq, neg_mul, WMatrix_inr_inr,
            W22Matrix_apply, zero_sub]
          have hL : (∑ r : σ, ∑ w : ν, -((if q = r ∧ v = w then p.ε q v else 0) *
              xInf t (Sum.inl (r, w)))) = -(p.ε q v * x t (CompIdx.L q v)) := by
            rw [Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single v]
              · simp [xInf]
              · intro w _ hvw; simp [Ne.symm hvw]
              · intro hv; exact absurd (Finset.mem_univ v) hv
            · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
            · intro hq; exact absurd (Finset.mem_univ q) hq
          have hI : (∑ r : σ, ∑ w : ν, (if q = r ∧ v = w then p.γ q v + p.d q else 0) *
              xInf t (Sum.inr (r, w))) = (p.γ q v + p.d q) * x t (CompIdx.I q v) := by
            rw [Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single v]
              · simp [xInf]
              · intro w _ hvw; simp [Ne.symm hvw]
              · intro hv; exact absurd (Finset.mem_univ v) hv
            · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
            · intro hq; exact absurd (Finset.mem_univ q) hq
          rw [hL, hI]
          ring
      rw [hdot]
      dsimp [V']
      simp only [slirVecField_L, slirVecField_I, mul_sub]
      refine add_le_add (Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun v _ ↦ ?_) le_rfl
      have heq : (∑ r : σ, S0 p q * p.β q r v * x t (CompIdx.I r v)) =
          (∑ r : σ, p.β q r v * x t (CompIdx.I r v)) * S0 p q := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [heq]
      exact sub_le_sub_right (hS_replace q v) _
    have hdot_le : ℓ ⬝ᵥ ((GMatrix p - WMatrix p) *ᵥ xInf t) ≤ -c * V t := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      calc ((GMatrix p - WMatrix p)ᵀ *ᵥ ℓ) ⬝ᵥ xInf t
          = ∑ i : InfIdx σ ν, ((GMatrix p - WMatrix p)ᵀ *ᵥ ℓ) i * xInf t i := rfl
        _ ≤ ∑ i : InfIdx σ ν, (-c * ℓ i) * xInf t i := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hℓ_ineq i) ?_
            rcases i with ⟨q, v⟩ | ⟨q, v⟩ <;> exact hx_nn t ht _
        _ = -c * V t := by
            dsimp [V]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact hV'_bound.trans hdot_le
  have hV_exp : ∀ t ≥ (0 : ℝ), V t ≤ V 0 * Real.exp (-c * t) := fun t ht ↦ by
    simpa only [sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont
      (fun s hs ↦ hV_deriv s hs) (fun s hs ↦ hV'_le s hs) ht
  have hV_lim : Filter.Tendsto V Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun t : ℝ ↦ (-c) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hc_pos) Filter.tendsto_id
    have htop : Filter.Tendsto (fun t ↦ V 0 * Real.exp (-c * t)) Filter.atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hpow).const_mul (V 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Filter.eventually_atTop.mpr ⟨0, hV_nn⟩) (Filter.eventually_atTop.mpr ⟨0, hV_exp⟩)
  have hInf_lim : ∀ i : InfIdx σ ν, Filter.Tendsto (fun t ↦ xInf t i) Filter.atTop (𝓝 0) := by
    intro i
    have hle : ∀ t ≥ (0 : ℝ), xInf t i ≤ (ℓ i)⁻¹ * V t := fun t ht ↦ by
      have hterm : ℓ i * xInf t i ≤ V t :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hℓ_pos j).le
          (by rcases j with ⟨q, v⟩ | ⟨q, v⟩ <;> exact hx_nn t ht _)) (Finset.mem_univ i)
      exact (le_inv_mul_iff₀ (hℓ_pos i)).mpr hterm
    have hnn : ∀ t ≥ (0 : ℝ), 0 ≤ xInf t i := fun t ht ↦ by
      rcases i with ⟨q, v⟩ | ⟨q, v⟩ <;> exact hx_nn t ht _
    have hlim_top : Filter.Tendsto (fun t ↦ (ℓ i)⁻¹ * V t) Filter.atTop (𝓝 0) := by
      simpa [mul_zero] using hV_lim.const_mul (ℓ i)⁻¹
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top
      (Filter.eventually_atTop.mpr ⟨0, hnn⟩) (Filter.eventually_atTop.mpr ⟨0, hle⟩)
  have hI_lim : ∀ q v, Filter.Tendsto (fun t ↦ x t (CompIdx.I q v)) Filter.atTop (𝓝 0) :=
    fun q v ↦ hInf_lim (Sum.inr (q, v))
  have hL_lim : ∀ q v, Filter.Tendsto (fun t ↦ x t (CompIdx.L q v)) Filter.atTop (𝓝 0) :=
    fun q v ↦ hInf_lim (Sum.inl (q, v))
  rw [tendsto_pi_nhds]
  intro comp
  cases comp with
  | L q v => simpa using hL_lim q v
  | I q v => simpa using hI_lim q v
  | R q =>
      have hg : Filter.Tendsto (fun t ↦ ∑ v : ν, p.γ q v * x t (CompIdx.I q v))
          Filter.atTop (𝓝 0) := by
        simpa only [mul_zero, Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ fun v _ ↦ (hI_lim q v).const_mul (p.γ q v)
      simpa only [dfeState_R] using tendsto_zero_of_hasDerivWithinAt_affine_tendsto_zero (p.hd q)
        (hcoord_cont (CompIdx.R q))
        (fun t ht ↦ (hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt_Ici ht) (CompIdx.R q)))
        (fun t _ ↦ by simp only [slirVecField_R]; ring) hg
  | S q =>
      let y : ℝ → ℝ := fun t ↦ x t (CompIdx.S q) - S0 p q
      let g : ℝ → ℝ := fun t ↦
        -((∑ r : σ, ∑ v : ν, p.β q r v * x t (CompIdx.I r v)) * x t (CompIdx.S q))
      have hlam_lim : Filter.Tendsto
          (fun t ↦ ∑ r : σ, ∑ v : ν, p.β q r v * x t (CompIdx.I r v)) Filter.atTop (𝓝 0) := by
        simpa only [mul_zero, Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ fun r _ ↦
            tendsto_finsetSum Finset.univ fun v _ ↦ (hI_lim r v).const_mul (p.β q r v)
      have hg_lim : Filter.Tendsto g Filter.atTop (𝓝 0) := by
        have htop : Filter.Tendsto
            (fun t ↦ S0 p q * (∑ r : σ, ∑ v : ν, p.β q r v * x t (CompIdx.I r v)))
            Filter.atTop (𝓝 0) := by simpa [mul_zero] using hlam_lim.const_mul (S0 p q)
        have hbot : Filter.Tendsto
            (fun t ↦ -(S0 p q * (∑ r : σ, ∑ v : ν, p.β q r v * x t (CompIdx.I r v))))
            Filter.atTop (𝓝 0) := by simpa [neg_zero] using htop.neg
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot htop
          (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
            have hsum_nn : 0 ≤ ∑ r : σ, ∑ v : ν, p.β q r v * x t (CompIdx.I r v) :=
              Finset.sum_nonneg fun r _ ↦
                Finset.sum_nonneg fun v _ ↦ mul_nonneg (p.hβ q r v) (hx_nn t ht _)
            dsimp [g]
            nlinarith [hx_S_le t ht q]⟩)
          (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
            have hsum_nn : 0 ≤ ∑ r : σ, ∑ v : ν, p.β q r v * x t (CompIdx.I r v) :=
              Finset.sum_nonneg fun r _ ↦
                Finset.sum_nonneg fun v _ ↦ mul_nonneg (p.hβ q r v) (hx_nn t ht _)
            have hS_nn := hx_nn t ht (CompIdx.S q)
            dsimp [g]
            nlinarith [S0_pos p q]⟩)
      have hy_lim : Filter.Tendsto y Filter.atTop (𝓝 0) :=
        tendsto_zero_of_hasDerivWithinAt_affine_tendsto_zero (p.hd q)
          ((hcoord_cont (CompIdx.S q)).sub continuousOn_const)
          (fun t ht ↦ (hasDerivWithinAt_pi.mp
            (hx.hasDerivWithinAt_Ici ht) (CompIdx.S q)).sub_const _)
          (fun t _ ↦ by
            have hS0 : p.b q = p.d q * S0 p q := by rw [S0_apply]; field_simp [(p.hd q).ne']
            dsimp [y, g]
            simp only [slirVecField_S]
            rw [hS0]
            ring)
          hg_lim
      simpa only [dfeState_S, zero_add] using
        (hy_lim.add_const (S0 p q)).congr (fun t ↦ by dsimp [y]; ring)

end Theorem2GAS

end

end Papers.arxiv_2405_20264
