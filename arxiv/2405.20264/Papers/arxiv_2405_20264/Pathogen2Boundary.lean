module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v2),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.TwoSpeciesTwoPathogens
public import Papers.arxiv_2405_20264.GlobalStability

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pathogen-2 Boundary Stability at `R_0^2 ≤ 1`: Instability & Case A (`arXiv:2405.20264v2`)

This module provides differential comparison helpers, the unconstrained `ℝ⁴` DFE instability
witness at `R₀ = 1` (`dfe_not_isLyapunovStable_at_R0_eq_one_witness`), the `2 × 2` spectral bounds
`R0v_one_le_one_bounds`, and the irreducible boundary analysis (`p2CaseA_stable_and_tendsto` for
`0 < β₀₁₁` and `0 < β₁₀₁`). Case B/C (reducible couplings) and the restricted subsystem extension
live in `Papers.arxiv_2405_20264.Pathogen2BoundaryReducible`.

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms only.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open Topology Filter
open scoped Matrix

public section

/-! ### 1. Differential Comparison Helpers on `[a, b]` and `omegaSet` Bounds -/

section ComparisonHelpers

/-- In `omegaSet p`, each susceptible coordinate `y (CompIdx.S q)` is bounded above by `S0 p q`. -/
lemma omegaSet_S_le {σ ν : Type*} [Fintype ν] {p : ModelParams σ ν}
    {y : CompIdx σ ν → ℝ} (hy : y ∈ omegaSet p) (q : σ) : y (CompIdx.S q) ≤ S0 p q := by
  rw [mem_omegaSet_iff] at hy
  have hpop := hy.2 q
  rw [totalPop_apply] at hpop
  have hL := Finset.sum_nonneg (s := Finset.univ) fun (v : ν) _ ↦ hy.1 (CompIdx.L q v)
  have hI := Finset.sum_nonneg (s := Finset.univ) fun (v : ν) _ ↦ hy.1 (CompIdx.I q v)
  linarith [hy.1 (CompIdx.R q)]

/-- In `omegaSet p` for `P = V = 2`, `S_q + L_{q1} + I_{q1} ≤ S_q^0`. -/
lemma omegaSet_S_add_LI_le {p : ModelParams (Fin 2) (Fin 2)}
    {y : CompIdx (Fin 2) (Fin 2) → ℝ} (hy : y ∈ omegaSet p) (q : Fin 2) :
    y (CompIdx.S q) + y (CompIdx.L q 1) + y (CompIdx.I q 1) ≤ S0 p q := by
  rw [mem_omegaSet_iff] at hy
  have hpop := hy.2 q
  rw [totalPop_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hpop
  linarith [hy.1 (CompIdx.L q 0), hy.1 (CompIdx.I q 0), hy.1 (CompIdx.R q)]

/-- Coordinate right-derivative along a local forward SLIR solution on `[0, T]`. -/
lemma slir_coord_deriv_local {σ ν : Type*} [Fintype σ] [Fintype ν]
    {p : ModelParams σ ν} {x : ℝ → CompIdx σ ν → ℝ} {x₀ : CompIdx σ ν → ℝ} {T : ℝ}
    (hx : ODE.IsLocalForwardODESol (slirVecField p) Set.univ x₀ T x)
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) (c : CompIdx σ ν) :
    HasDerivWithinAt (fun τ ↦ x τ c) (slirVecField p (x s) c) (Set.Ici s) s :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CompIdx σ ν ↦ ℝ)
    c).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs)

/-- Coordinate right-derivative along a global forward SLIR solution on `[0, ∞)`. -/
lemma slir_coord_deriv_global {σ ν : Type*} [Fintype σ] [Fintype ν]
    {p : ModelParams σ ν} {x : ℝ → CompIdx σ ν → ℝ} {x₀ : CompIdx σ ν → ℝ}
    (hx : ODE.IsGlobalForwardODESol (slirVecField p) Set.univ x₀ x)
    {s : ℝ} (hs : 0 ≤ s) (c : CompIdx σ ν) :
    HasDerivWithinAt (fun τ ↦ x τ c) (slirVecField p (x s) c) (Set.Ici s) s :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CompIdx σ ν ↦ ℝ)
    c).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs)

/-- A function on `[a, b]` with nonpositive right-derivative on `[a, b)` satisfies `g t ≤ g a`. -/
lemma antitone_Icc_of_hasDerivWithinAt_nonpos {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hgd : ∀ s ∈ Set.Ico a b, HasDerivWithinAt g (g' s) (Set.Ici s) s)
    (hle : ∀ s ∈ Set.Ico a b, g' s ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    g t ≤ g a := by
  have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hg hgd
    (fun s hs ↦ by simpa using hle s hs) ht
  simpa using h

/-- If `g' ≤ -Δ` on `[a, b)`, then `g b ≤ g a - Δ * (b - a)`. -/
lemma sub_le_of_hasDerivWithinAt_le_neg_const {g g' : ℝ → ℝ} {a b Δ : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b))
    (hgd : ∀ s ∈ Set.Ico a b, HasDerivWithinAt g (g' s) (Set.Ici s) s)
    (hle : ∀ s ∈ Set.Ico a b, g' s ≤ -Δ) :
    g b ≤ g a - Δ * (b - a) := by
  let h : ℝ → ℝ := fun s ↦ g s + Δ * s
  have hh_cont : ContinuousOn h (Set.Icc a b) := hg.add (continuousOn_const.mul continuousOn_id)
  have hh_deriv : ∀ s ∈ Set.Ico a b, HasDerivWithinAt h (g' s + Δ) (Set.Ici s) s := fun s hs ↦
    ((hgd s hs).fun_add ((hasDerivWithinAt_id s (Set.Ici s)).const_mul Δ)).congr_deriv (by ring)
  have hh_le := antitone_Icc_of_hasDerivWithinAt_nonpos hh_cont hh_deriv
    (fun s hs ↦ by linarith [hle s hs]) ⟨hab, le_rfl⟩
  dsimp [h] at hh_le
  linarith

/-- Lower affine exponential comparison on `[a, b]`. -/
lemma ge_affine_exp_Icc_of_hasDerivWithinAt_ge {y y' : ℝ → ℝ} {a b μ c : ℝ}
    (hμ : 0 < μ) (hy : ContinuousOn y (Set.Icc a b))
    (hyd : ∀ s ∈ Set.Ico a b, HasDerivWithinAt y (y' s) (Set.Ici s) s)
    (hge : ∀ s ∈ Set.Ico a b, c - μ * y s ≤ y' s) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    y a * Real.exp (-μ * (t - a)) + (c / μ) * (1 - Real.exp (-μ * (t - a))) ≤ y t := by
  let w : ℝ → ℝ := fun s ↦ c / μ - y s
  have hw_cont : ContinuousOn w (Set.Icc a b) := continuousOn_const.sub hy
  have hw_deriv : ∀ s ∈ Set.Ico a b, HasDerivWithinAt w (-y' s) (Set.Ici s) s :=
    fun s hs ↦ (hyd s hs).const_sub (c / μ)
  have hw_le : ∀ s ∈ Set.Ico a b, -y' s ≤ -μ * w s := fun s hs ↦ by
    have hcm : μ * (c / μ) = c := mul_div_cancel₀ c hμ.ne'
    dsimp [w]
    linarith [hge s hs]
  have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hw_cont hw_deriv hw_le ht
  rw [← neg_mul] at hbd
  have hcm : μ * (c / μ) = c := mul_div_cancel₀ c hμ.ne'
  dsimp [w] at hbd
  linarith

/-- Lower exponential comparison from `c - μ * y ≤ y'` on `[a + τ, b]` when `0 ≤ y a`. -/
lemma ge_const_exp_Icc_of_nonneg {y y' : ℝ → ℝ} {a b τ μ c : ℝ}
    (hμ : 0 < μ) (hc : 0 ≤ c) (hτ : 0 ≤ τ) (hy0 : 0 ≤ y a)
    (hy : ContinuousOn y (Set.Icc a b))
    (hyd : ∀ s ∈ Set.Ico a b, HasDerivWithinAt y (y' s) (Set.Ici s) s)
    (hge : ∀ s ∈ Set.Ico a b, c - μ * y s ≤ y' s)
    {t : ℝ} (hta : a + τ ≤ t) (htb : t ≤ b) :
    (c / μ) * (1 - Real.exp (-μ * τ)) ≤ y t := by
  have ht : t ∈ Set.Icc a b := ⟨by linarith, htb⟩
  have hbd := ge_affine_exp_Icc_of_hasDerivWithinAt_ge hμ hy hyd hge ht
  have hexp_pos : 0 ≤ Real.exp (-μ * (t - a)) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-μ * (t - a)) ≤ Real.exp (-μ * τ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcμ : 0 ≤ c / μ := div_nonneg hc hμ.le
  nlinarith

/-- Upper affine exponential comparison on `[a, b]` from `y' ≤ -μ * y + c`. -/
lemma le_affine_exp_Icc_of_hasDerivWithinAt_le {y y' : ℝ → ℝ} {a b μ c : ℝ}
    (hμ : 0 < μ) (hy : ContinuousOn y (Set.Icc a b))
    (hyd : ∀ s ∈ Set.Ico a b, HasDerivWithinAt y (y' s) (Set.Ici s) s)
    (hle : ∀ s ∈ Set.Ico a b, y' s ≤ -μ * y s + c) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    y t ≤ y a * Real.exp (-μ * (t - a)) + (c / μ) * (1 - Real.exp (-μ * (t - a))) := by
  let w : ℝ → ℝ := fun s ↦ y s - c / μ
  have hw_cont : ContinuousOn w (Set.Icc a b) := hy.sub continuousOn_const
  have hw_deriv : ∀ s ∈ Set.Ico a b, HasDerivWithinAt w (y' s) (Set.Ici s) s :=
    fun s hs ↦ (hyd s hs).sub_const (c / μ)
  have hw_le : ∀ s ∈ Set.Ico a b, y' s ≤ -μ * w s := fun s hs ↦ by
    have hcm : μ * (c / μ) = c := mul_div_cancel₀ c hμ.ne'
    dsimp [w]
    linarith [hle s hs]
  have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hw_cont hw_deriv hw_le ht
  rw [← neg_mul] at hbd
  dsimp [w] at hbd
  linarith

end ComparisonHelpers

/-! ### 2. Instability of the DFE in Unconstrained `ℝ⁴` at `R₀ = 1` -/

section UnconstrainedBoundaryInstability

/-- **Unconstrained instability at `R₀ = 1`**: for `P = V = 1` with `b = d = ε = γ = 1` and
`β = 4`, we have `R0 p = 1`, yet `dfeState p` is NOT unconstrained `ODE.IsLyapunovStable` in
`ℝ⁴`: trajectories initialized at `(1 + 4c, -2c, -c, -c)` (`c > 0`, outside `omegaSet p`) drift
away along `m = -(L + 2I)`. -/
theorem dfe_not_isLyapunovStable_at_R0_eq_one_witness :
    ∃ p : ModelParams (Fin 1) (Fin 1),
      R0 p = 1 ∧ ¬ ODE.IsLyapunovStable (slirVecField p) (dfeState p) := by
  let p : ModelParams (Fin 1) (Fin 1) :=
    { b := fun _ ↦ 1, d := fun _ ↦ 1, ε := fun _ _ ↦ 1, γ := fun _ _ ↦ 1, β := fun _ _ _ ↦ 4
      hb := fun _ ↦ zero_lt_one, hd := fun _ ↦ zero_lt_one, hε := fun _ _ ↦ zero_lt_one
      hγ := fun _ _ ↦ zero_lt_one, hβ := fun _ _ _ ↦ by norm_num }
  have hR0v0 : R0v p 0 = 1 := by
    have hmul : BvMatrix p 0 *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ 1) := by
      ext q; fin_cases q; simp [Matrix.mulVec, dotProduct, BvMatrix_apply, S0_apply, p]; norm_num
    have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul
      (BvMatrix_nonneg p 0) (fun _ ↦ zero_lt_one) hmul
    rw [R0v_def, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal zero_le_one]
  have hR0 : R0 p = 1 := by
    rw [R0_eq_sup_R0v]
    refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ ?_) ?_
    · obtain rfl : v = 0 := Subsingleton.elim _ _
      exact hR0v0.le
    · exact hR0v0 ▸ Finset.le_sup' (f := R0v p) (Finset.mem_univ 0)
  refine ⟨p, hR0, fun hstab ↦ ?_⟩
  obtain ⟨δ, hδ, hstab_ball⟩ := (ODE.isLyapunovStable_iff.mp hstab).2 1 zero_lt_one
  let c : ℝ := min (δ / 8) (1 / 16)
  have hc : 0 < c := lt_min (by linarith) (by norm_num)
  have hcδ : 4 * c < δ := by linarith [min_le_left (δ / 8) (1 / 16)]
  let x₀ : CompIdx (Fin 1) (Fin 1) → ℝ
    | CompIdx.S _ => 1 + 4 * c
    | CompIdx.L _ _ => -2 * c
    | CompIdx.I _ _ => -c
    | CompIdx.R _ => -c
  have hx₀_le : ‖x₀ - dfeState p‖ ≤ 4 * c := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro comp
    cases comp with
    | S q =>
        rw [Fin.eq_zero q, Pi.sub_apply, dfeState_S, S0_apply]
        simp only [x₀, p, div_one, add_sub_cancel_left, Real.norm_eq_abs]
        rw [abs_of_pos (by linarith)]
    | L q v =>
        rw [Fin.eq_zero q, Fin.eq_zero v, Pi.sub_apply, dfeState_L, sub_zero]
        simp only [x₀, Real.norm_eq_abs, abs_neg, abs_mul]
        rw [abs_of_pos (by norm_num), abs_of_pos hc]; linarith
    | I q v =>
        rw [Fin.eq_zero q, Fin.eq_zero v, Pi.sub_apply, dfeState_I, sub_zero]
        simp only [x₀, Real.norm_eq_abs, abs_neg, abs_of_pos hc]; linarith
    | R q =>
        rw [Fin.eq_zero q, Pi.sub_apply, dfeState_R, sub_zero]
        simp only [x₀, Real.norm_eq_abs, abs_neg, abs_of_pos hc]; linarith
  have hx₀_norm : ‖x₀ - dfeState p‖ < δ := hx₀_le.trans_lt hcδ
  have hv_lip : LocallyLipschitzOn Set.univ (slirVecField p) :=
    (contDiff_slirVecField p).locallyLipschitz.locallyLipschitzOn
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (Set.mem_univ x₀) with
    ⟨x, hx_glob, _⟩ | ⟨T_max, _, x, _, hx_sol, _, hexit⟩
  · have hglob_lt : ∀ t ≥ (0 : ℝ), ‖x t - dfeState p‖ < 1 := fun t ht ↦ by
      have hx0_eq : x 0 = x₀ := hx_glob.apply_zero
      have hloc : ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) t x :=
        hx0_eq.symm ▸ hx_glob.restrict_Icc ht
      exact hstab_ball t ht x hloc (hx0_eq.symm ▸ hx₀_norm) t ⟨ht, le_rfl⟩
    let w : ℝ → ℝ := fun t ↦ x t (CompIdx.S 0) - 1
    let u : ℝ → ℝ := fun t ↦ x t (CompIdx.L 0 0) - 2 * x t (CompIdx.I 0 0)
    let I : ℝ → ℝ := fun t ↦ x t (CompIdx.I 0 0)
    let m : ℝ → ℝ := fun t ↦ -(x t (CompIdx.L 0 0) + 2 * x t (CompIdx.I 0 0))
    have hw_cont : ContinuousOn w (Set.Ici 0) :=
      ((continuous_apply _).comp_continuousOn hx_glob.continuousOn).sub continuousOn_const
    have hI_cont : ContinuousOn I (Set.Ici 0) :=
      (continuous_apply _).comp_continuousOn hx_glob.continuousOn
    have hu_cont : ContinuousOn u (Set.Ici 0) :=
      ((continuous_apply _).comp_continuousOn hx_glob.continuousOn).sub
        (continuousOn_const.mul hI_cont)
    have hm_cont : ContinuousOn m (Set.Ici 0) :=
      (((continuous_apply _).comp_continuousOn hx_glob.continuousOn).add
        (continuousOn_const.mul hI_cont)).neg
    have hS_d : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ x τ (CompIdx.S 0))
        (-w t - 4 * I t * (1 + w t)) (Set.Ici t) t := fun t ht ↦ by
      have hd := slir_coord_deriv_global hx_glob ht (CompIdx.S 0)
      convert hd using 1
      simp only [slirVecField_S, Fin.sum_univ_one, p, w, I]; ring
    have hL_d : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ x τ (CompIdx.L 0 0))
        (4 * I t * (1 + w t) - 2 * x t (CompIdx.L 0 0)) (Set.Ici t) t := fun t ht ↦ by
      have hd := slir_coord_deriv_global hx_glob ht (CompIdx.L 0 0)
      convert hd using 1
      simp only [slirVecField_L, Fin.sum_univ_one, p, w, I]; ring
    have hI_d : ∀ t ≥ (0 : ℝ), HasDerivWithinAt I (u t) (Set.Ici t) t := fun t ht ↦ by
      have hd := slir_coord_deriv_global hx_glob ht (CompIdx.I 0 0)
      convert hd using 1
      simp only [slirVecField_I, p, u]; ring
    have hw_d : ∀ t ≥ (0 : ℝ), HasDerivWithinAt w (-w t - 4 * I t * (1 + w t)) (Set.Ici t) t :=
      fun t ht ↦ (hS_d t ht).sub_const 1
    have hu_d : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (4 * I t * w t - 4 * u t) (Set.Ici t) t :=
      fun t ht ↦ by
        convert (hL_d t ht).sub ((hI_d t ht).const_mul 2) using 1
        dsimp [u]; ring
    have hm_d : ∀ t ≥ (0 : ℝ), HasDerivWithinAt m (-4 * I t * w t) (Set.Ici t) t :=
      fun t ht ↦ by
        convert ((hL_d t ht).add ((hI_d t ht).const_mul 2)).neg using 1
        ring
    have hw0 : w 0 = 4 * c := by simp [w, hx_glob.apply_zero, x₀]
    have hu0 : u 0 = 0 := by simp [u, hx_glob.apply_zero, x₀]
    have hI0 : I 0 = -c := by simp [I, hx_glob.apply_zero, x₀]
    have hm0 : m 0 = 4 * c := by simp [m, hx_glob.apply_zero, x₀]; ring
    have hinv : ∀ t ≥ (0 : ℝ), 3 * c < w t ∧ I t < -c / 2 := by
      let S_bad : Set ℝ := {t : ℝ | 0 ≤ t ∧ (w t ≤ 3 * c ∨ -c / 2 ≤ I t)}
      have hS_bdd : BddBelow S_bad := ⟨0, fun _ h ↦ h.1⟩
      by_contra hnot; push Not at hnot
      have hne : S_bad.Nonempty := by
        obtain ⟨t, ht, hbad⟩ := hnot
        refine ⟨t, ht, ?_⟩
        rcases le_or_gt (w t) (3 * c) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (hbad h1)
      have hS_closed : IsClosed S_bad := by
        have hEq : S_bad = Set.Ici 0 ∩ ({t ∈ Set.Ici 0 | w t ≤ 3 * c} ∪
            {t ∈ Set.Ici 0 | -c / 2 ≤ I t}) := by
          ext t
          simp only [S_bad, Set.mem_inter_iff, Set.mem_Ici, Set.mem_union, Set.mem_ofPred_eq]
          tauto
        rw [hEq]
        exact isClosed_Ici.inter
          ((hw_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).union
            (hI_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici))
      let Tb : ℝ := sInf S_bad
      have hTb_mem : Tb ∈ S_bad := hS_closed.csInf_mem hne hS_bdd
      have hTb_nn : 0 ≤ Tb := hTb_mem.1
      have hTb_pos : 0 < Tb := lt_of_le_of_ne hTb_nn fun h0 ↦ by
        rw [← h0] at hTb_mem
        rcases hTb_mem.2 with hw_bad | hI_bad <;> linarith [hw0, hI0]
      have hgood : ∀ t ∈ Set.Ico 0 Tb, 3 * c < w t ∧ I t < -c / 2 := fun t ht ↦ by
        by_contra hbad; push Not at hbad
        have hmem : t ∈ S_bad := ⟨ht.1, by
          rcases le_or_gt (w t) (3 * c) with hw_le | hw_gt
          · exact Or.inl hw_le
          · exact Or.inr (hbad hw_gt)⟩
        exact absurd (csInf_le hS_bdd hmem) (not_le_of_gt ht.2)
      have hsub : Set.Icc 0 Tb ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
      have hIcc_le : ∀ t ∈ Set.Icc 0 Tb, 3 * c ≤ w t ∧ I t ≤ -c / 2 := by
        intro t ht
        rcases ht.2.eq_or_lt with rfl | ht_lt
        · have hmem : Tb ∈ closure (Set.Ico 0 Tb) := by rw [closure_Ico hTb_pos.ne]; exact ht
          have hw_cl : IsClosed {s ∈ Set.Icc 0 Tb | 3 * c ≤ w s} :=
            (hw_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
          have hI_cl : IsClosed {s ∈ Set.Icc 0 Tb | I s ≤ -c / 2} :=
            (hI_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          exact ⟨(hw_cl.closure_subset_iff.mpr
            (fun s hs ↦ ⟨Set.Ico_subset_Icc_self hs, (hgood s hs).1.le⟩) hmem).2,
            (hI_cl.closure_subset_iff.mpr
            (fun s hs ↦ ⟨Set.Ico_subset_Icc_self hs, (hgood s hs).2.le⟩) hmem).2⟩
        · exact ⟨(hgood t ⟨ht.1, ht_lt⟩).1.le, (hgood t ⟨ht.1, ht_lt⟩).2.le⟩
      have hu_nonpos : ∀ t ∈ Set.Icc 0 Tb, u t ≤ 0 := fun t ht ↦ by
        have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 4)
          (hu_cont.mono hsub) (fun s hs ↦ hu_d s hs.1)
          (fun s hs ↦ by
            have hsw := hIcc_le s (Set.Ico_subset_Icc_self hs)
            have hneg : 4 * I s * w s ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith [hsw.2]) (by linarith [hsw.1])
            linarith) ht
        simpa [hu0] using hbd
      have hI_le_negc : ∀ t ∈ Set.Icc 0 Tb, I t ≤ -c := fun t ht ↦ by
        have hbd := antitone_Icc_of_hasDerivWithinAt_nonpos (hI_cont.mono hsub)
          (fun s hs ↦ hI_d s hs.1) (fun s hs ↦ hu_nonpos s (Set.Ico_subset_Icc_self hs)) ht
        linarith [hI0]
      let z : ℝ → ℝ := fun t ↦ 4 * c - w t
      have hz_nonpos : z Tb ≤ 0 := by
        have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 1)
          (continuousOn_const.sub (hw_cont.mono hsub))
          (fun s hs ↦ (hw_d s hs.1).const_sub (4 * c))
          (fun s hs ↦ by
            have hsm := Set.Ico_subset_Icc_self hs
            have hws := (hIcc_le s hsm).1
            have hIs := hI_le_negc s hsm
            have hquad : 4 * c + 4 * I s * (1 + w s) ≤ 0 := by nlinarith
            change -(-w s - 4 * I s * (1 + w s)) ≤ -1 * (4 * c - w s)
            linarith) ⟨hTb_nn, le_rfl⟩
        simpa [z, hw0] using hbd
      have hI_Tb := hI_le_negc Tb ⟨hTb_nn, le_rfl⟩
      rcases hTb_mem.2 with hw_bad | hI_bad
      · linarith [show 4 * c ≤ w Tb by dsimp [z] at hz_nonpos; linarith]
      · linarith
    let t_big : ℝ := 1 / c ^ 2
    have ht_big : 0 ≤ t_big := by positivity
    have hm_ge : m 0 + (6 * c ^ 2) * t_big ≤ m t_big := by
      have hbd := sub_le_of_hasDerivWithinAt_le_neg_const (g := fun s ↦ -m s)
        (g' := fun s ↦ 4 * I s * w s) (Δ := 6 * c ^ 2) ht_big
        (hm_cont.neg.mono Set.Icc_subset_Ici_self)
        (fun s hs ↦ by convert (hm_d s hs.1).neg using 1; ring)
        (fun s hs ↦ by have hsi := hinv s hs.1; nlinarith [hsi.1, hsi.2])
      change -m t_big ≤ -m 0 - 6 * c ^ 2 * (t_big - 0) at hbd
      linarith
    have hm_val : 6 < m t_big := by
      have hmul : (6 * c ^ 2) * t_big = 6 := by dsimp [t_big]; field_simp [hc.ne']
      linarith [hm0]
    have hm_lt : m t_big < 3 := by
      have hn := hglob_lt t_big ht_big
      have hL : |x t_big (CompIdx.L 0 0)| < 1 := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x t_big - dfeState p)
          (CompIdx.L 0 0)).trans_lt hn
      have hI : |x t_big (CompIdx.I 0 0)| < 1 := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x t_big - dfeState p)
          (CompIdx.I 0 0)).trans_lt hn
      have hL2 := abs_lt.mp hL
      have hI2 := abs_lt.mp hI
      dsimp [m]; linarith
    linarith
  · obtain ⟨t₀, ht₀, hnotK⟩ := hexit (Metric.closedBall (dfeState p) 1)
      (isCompact_closedBall _ _) (Set.subset_univ _)
    have hx0_eq : x 0 = x₀ := hx_sol.apply_zero
    have hloc : ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) t₀ x :=
      hx0_eq.symm ▸ hx_sol.restrict_Icc ht₀.1 ht₀.2
    have hlt := hstab_ball t₀ ht₀.1 x hloc (hx0_eq.symm ▸ hx₀_norm) t₀ ⟨ht₀.1, le_rfl⟩
    exact hnotK t₀ ⟨le_rfl, ht₀.2⟩
      (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hlt.le))

end UnconstrainedBoundaryInstability

/-! ### 3. `2 × 2` Spectral Bound and Case A (Irreducible `β₀₁₁ > 0, β₁₀₁ > 0`) -/

section Pathogen2BoundaryCaseA

private lemma twoByTwo_le_one_bounds {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hper : twoByTwoPerronFormula B ≤ 1) :
    B 0 0 ≤ 1 ∧ B 1 1 ≤ 1 ∧ B 0 1 * B 1 0 ≤ (1 - B 0 0) * (1 - B 1 1) := by
  rw [twoByTwoPerronFormula_apply] at hper
  have hdisc_nn : 0 ≤ (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 := by
    have := hB 0 1; have := hB 1 0; positivity
  have hrt_nn : 0 ≤ Real.sqrt ((B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0) := Real.sqrt_nonneg _
  have hrt_le : Real.sqrt ((B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0) ≤ 2 - (B 0 0 + B 1 1) := by
    linarith
  have hsq : (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 ≤ (2 - (B 0 0 + B 1 1)) ^ 2 := by
    calc (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0
        = (Real.sqrt ((B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0)) ^ 2 :=
          (Real.sq_sqrt hdisc_nn).symm
      _ ≤ (2 - (B 0 0 + B 1 1)) ^ 2 := by nlinarith
  have hdet : B 0 1 * B 1 0 ≤ (1 - B 0 0) * (1 - B 1 1) := by linarith
  have habs_sq : (B 0 0 - B 1 1) ^ 2 ≤ (2 - (B 0 0 + B 1 1)) ^ 2 := by
    have := hB 0 1; have := hB 1 0; nlinarith
  have h2m_nn : 0 ≤ 2 - (B 0 0 + B 1 1) := by linarith
  have habs : |B 0 0 - B 1 1| ≤ 2 - (B 0 0 + B 1 1) := by
    nlinarith [sq_abs (B 0 0 - B 1 1), abs_nonneg (B 0 0 - B 1 1)]
  have h1 := (le_abs_self (B 0 0 - B 1 1)).trans habs
  have h2 := (neg_le_abs (B 0 0 - B 1 1)).trans habs
  exact ⟨by linarith, by linarith, hdet⟩

/-- Entrywise and determinant-like bounds on `BvMatrix p 1` whenever `R0v p 1 ≤ 1`. -/
lemma R0v_one_le_one_bounds (p : ModelParams (Fin 2) (Fin 2)) (hR0 : R0v p 1 ≤ 1) :
    BvMatrix p 1 0 0 ≤ 1 ∧ BvMatrix p 1 1 1 ≤ 1 ∧
      BvMatrix p 1 0 1 * BvMatrix p 1 1 0 ≤
        (1 - BvMatrix p 1 0 0) * (1 - BvMatrix p 1 1 1) := by
  rw [R0v_twoSpeciesTwoPathogens_eq] at hR0
  exact twoByTwo_le_one_bounds (BvMatrix_nonneg p 1) hR0

private def p2CaseAWeight (p : ModelParams (Fin 2) (Fin 2)) (q : Fin 2) : ℝ :=
  if q = 0 then BvMatrix p 1 1 0 else 1 - BvMatrix p 1 0 0

private lemma p2CaseAWeight_zero (p : ModelParams (Fin 2) (Fin 2)) :
    p2CaseAWeight p 0 = BvMatrix p 1 1 0 := by simp [p2CaseAWeight]

private lemma p2CaseAWeight_one (p : ModelParams (Fin 2) (Fin 2)) :
    p2CaseAWeight p 1 = 1 - BvMatrix p 1 0 0 := by simp [p2CaseAWeight]

private def p2CaseALyap (p : ModelParams (Fin 2) (Fin 2))
    (y : CompIdx (Fin 2) (Fin 2) → ℝ) : ℝ :=
  ∑ q : Fin 2, p2CaseAWeight p q *
    (y (CompIdx.L q 1) + ((p.ε q 1 + p.d q) / p.ε q 1) * y (CompIdx.I q 1))

private lemma p2CaseALyap_deriv_le (p : ModelParams (Fin 2) (Fin 2)) (hR0 : R0v p 1 ≤ 1)
    {y : CompIdx (Fin 2) (Fin 2) → ℝ} (hy : y ∈ omegaSet p) :
    (∑ q : Fin 2, p2CaseAWeight p q * (slirVecField p y (CompIdx.L q 1) +
        ((p.ε q 1 + p.d q) / p.ε q 1) * slirVecField p y (CompIdx.I q 1))) ≤
      -(∑ q : Fin 2, p2CaseAWeight p q *
        (p.β q 0 1 * y (CompIdx.I 0 1) + p.β q 1 1 * y (CompIdx.I 1 1)) *
        (y (CompIdx.L q 1) + y (CompIdx.I q 1))) := by
  obtain ⟨hB00, _, hdet⟩ := R0v_one_le_one_bounds p hR0
  have hy_nn := ((mem_omegaSet_iff p y).mp hy).1
  have hw_nn : ∀ q : Fin 2, 0 ≤ p2CaseAWeight p q :=
    Fin.forall_fin_two.mpr
      ⟨by rw [p2CaseAWeight_zero]; exact BvMatrix_nonneg p 1 1 0,
       by rw [p2CaseAWeight_one]; linarith⟩
  have hwB0 : p2CaseAWeight p 0 * BvMatrix p 1 0 0 + p2CaseAWeight p 1 * BvMatrix p 1 1 0 ≤
      p2CaseAWeight p 0 := by
    rw [p2CaseAWeight_zero, p2CaseAWeight_one]; linarith
  have hwB1 : p2CaseAWeight p 0 * BvMatrix p 1 0 1 + p2CaseAWeight p 1 * BvMatrix p 1 1 1 ≤
      p2CaseAWeight p 1 := by
    rw [p2CaseAWeight_zero, p2CaseAWeight_one]; linarith [hdet]
  have he0 : p.ε 0 1 ≠ 0 := (p.hε 0 1).ne'
  have he1 : p.ε 1 1 ≠ 0 := (p.hε 1 1).ne'
  have hterm : ∀ q : Fin 2, slirVecField p y (CompIdx.L q 1) +
      ((p.ε q 1 + p.d q) / p.ε q 1) * slirVecField p y (CompIdx.I q 1) =
      (p.β q 0 1 * y (CompIdx.I 0 1) + p.β q 1 1 * y (CompIdx.I 1 1)) * y (CompIdx.S q) -
        ((p.ε q 1 + p.d q) * (p.γ q 1 + p.d q) / p.ε q 1) * y (CompIdx.I q 1) := fun q ↦ by
    rw [slirVecField_2p2v_L, slirVecField_2p2v_I]
    have hε := (p.hε q 1).ne'
    field_simp [hε]; ring
  have hS_split : ∀ q : Fin 2,
      (p.β q 0 1 * y (CompIdx.I 0 1) + p.β q 1 1 * y (CompIdx.I 1 1)) * y (CompIdx.S q) ≤
        (p.β q 0 1 * y (CompIdx.I 0 1) + p.β q 1 1 * y (CompIdx.I 1 1)) * S0 p q -
          (p.β q 0 1 * y (CompIdx.I 0 1) + p.β q 1 1 * y (CompIdx.I 1 1)) *
            (y (CompIdx.L q 1) + y (CompIdx.I q 1)) := fun q ↦ by
    have hlam_nn : 0 ≤ p.β q 0 1 * y (CompIdx.I 0 1) + p.β q 1 1 * y (CompIdx.I 1 1) :=
      add_nonneg (mul_nonneg (p.hβ q 0 1) (hy_nn _)) (mul_nonneg (p.hβ q 1 1) (hy_nn _))
    have hSLI := omegaSet_S_add_LI_le hy q
    nlinarith
  have hcoeff0 : p2CaseAWeight p 0 * (p.β 0 0 1 * S0 p 0) +
        p2CaseAWeight p 1 * (p.β 1 0 1 * S0 p 1) ≤
      p2CaseAWeight p 0 * ((p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0) / p.ε 0 1) := by
    have he0d : p.ε 0 1 + p.d 0 ≠ 0 := (add_pos (p.hε 0 1) (p.hd 0)).ne'
    have hg0d : p.γ 0 1 + p.d 0 ≠ 0 := (add_pos (p.hγ 0 1) (p.hd 0)).ne'
    have hB00_eq : BvMatrix p 1 0 0 * ((p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0) / p.ε 0 1) =
        p.β 0 0 1 * S0 p 0 := by
      simp only [BvMatrix_apply]; field_simp [he0, he0d, hg0d]
    have hB10_eq : BvMatrix p 1 1 0 * ((p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0) / p.ε 0 1) =
        p.β 1 0 1 * S0 p 1 := by
      simp only [BvMatrix_apply]; field_simp [he0, he0d, hg0d]
    have hk_pos : 0 < (p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0) / p.ε 0 1 :=
      div_pos (mul_pos (add_pos (p.hε 0 1) (p.hd 0)) (add_pos (p.hγ 0 1) (p.hd 0))) (p.hε 0 1)
    rw [← hB00_eq, ← hB10_eq]
    nlinarith
  have hcoeff1 : p2CaseAWeight p 0 * (p.β 0 1 1 * S0 p 0) +
        p2CaseAWeight p 1 * (p.β 1 1 1 * S0 p 1) ≤
      p2CaseAWeight p 1 * ((p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1) / p.ε 1 1) := by
    have he1d : p.ε 1 1 + p.d 1 ≠ 0 := (add_pos (p.hε 1 1) (p.hd 1)).ne'
    have hg1d : p.γ 1 1 + p.d 1 ≠ 0 := (add_pos (p.hγ 1 1) (p.hd 1)).ne'
    have hB01_eq : BvMatrix p 1 0 1 * ((p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1) / p.ε 1 1) =
        p.β 0 1 1 * S0 p 0 := by
      simp only [BvMatrix_apply]; field_simp [he1, he1d, hg1d]
    have hB11_eq : BvMatrix p 1 1 1 * ((p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1) / p.ε 1 1) =
        p.β 1 1 1 * S0 p 1 := by
      simp only [BvMatrix_apply]; field_simp [he1, he1d, hg1d]
    have hk_pos : 0 < (p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1) / p.ε 1 1 :=
      div_pos (mul_pos (add_pos (p.hε 1 1) (p.hd 1)) (add_pos (p.hγ 1 1) (p.hd 1))) (p.hε 1 1)
    rw [← hB01_eq, ← hB11_eq]
    nlinarith
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hterm 0, hterm 1]
  have h0 := mul_le_mul_of_nonneg_left (hS_split 0) (hw_nn 0)
  have h1 := mul_le_mul_of_nonneg_left (hS_split 1) (hw_nn 1)
  have hI0 := hy_nn (CompIdx.I 0 1)
  have hI1 := hy_nn (CompIdx.I 1 1)
  nlinarith

lemma p2_I_lower_of_L_or_I_ge {p : ModelParams (Fin 2) (Fin 2)}
    {x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ} {x₀ : CompIdx (Fin 2) (Fin 2) → ℝ}
    (hx : ODE.IsGlobalForwardODESol (slirVecField p) Set.univ x₀ x)
    (hx_nn : ∀ t ≥ (0 : ℝ), ∀ c, 0 ≤ x t c) {t₀ c_min : ℝ} (ht₀ : 0 ≤ t₀) (hc : 0 ≤ c_min)
    (r : Fin 2) (hr : c_min ≤ x t₀ (CompIdx.L r 1) ∨ c_min ≤ x t₀ (CompIdx.I r 1)) :
    ∀ t ∈ Set.Icc (t₀ + 1 / 2) (t₀ + 1),
      min (c_min * Real.exp (-(p.γ r 1 + p.d r)))
        ((c_min * Real.exp (-(p.ε r 1 + p.d r)) * p.ε r 1 / (p.γ r 1 + p.d r)) *
          (1 - Real.exp (-(p.γ r 1 + p.d r) * (1 / 2)))) ≤ x t (CompIdx.I r 1) := by
  have he := p.hε r 1; have hg := p.hγ r 1; have hd := p.hd r
  have hsub : Set.Icc t₀ (t₀ + 1) ⊆ Set.Ici 0 := fun _ hs ↦ ht₀.trans hs.1
  have hI_cont : ContinuousOn (fun s ↦ x s (CompIdx.I r 1)) (Set.Icc t₀ (t₀ + 1)) :=
    ((continuous_apply _).comp_continuousOn hx.continuousOn).mono hsub
  have hI_deriv : ∀ s ∈ Set.Ico t₀ (t₀ + 1),
      HasDerivWithinAt (fun τ ↦ x τ (CompIdx.I r 1))
        (slirVecField p (x s) (CompIdx.I r 1)) (Set.Ici s) s :=
    fun s hs ↦ slir_coord_deriv_global hx (ht₀.trans hs.1) (CompIdx.I r 1)
  rcases hr with hL0 | hI0
  · have hL_cont : ContinuousOn (fun s ↦ x s (CompIdx.L r 1)) (Set.Icc t₀ (t₀ + 1)) :=
      ((continuous_apply _).comp_continuousOn hx.continuousOn).mono hsub
    have hL_deriv : ∀ s ∈ Set.Ico t₀ (t₀ + 1),
        HasDerivWithinAt (fun τ ↦ x τ (CompIdx.L r 1))
          (slirVecField p (x s) (CompIdx.L r 1)) (Set.Ici s) s :=
      fun s hs ↦ slir_coord_deriv_global hx (ht₀.trans hs.1) (CompIdx.L r 1)
    have hL_low : ∀ s ∈ Set.Icc t₀ (t₀ + 1),
        c_min * Real.exp (-(p.ε r 1 + p.d r)) ≤ x s (CompIdx.L r 1) := fun s hs ↦ by
      have hbd := ge_affine_exp_Icc_of_hasDerivWithinAt_ge (μ := p.ε r 1 + p.d r) (c := 0)
        (add_pos he hd) hL_cont hL_deriv (fun u hu ↦ by
          have hun := hx_nn u (ht₀.trans hu.1)
          rw [slirVecField_2p2v_L]
          have hinf : 0 ≤ (p.β r 0 1 * x u (CompIdx.I 0 1) +
              p.β r 1 1 * x u (CompIdx.I 1 1)) * x u (CompIdx.S r) :=
            mul_nonneg (add_nonneg (mul_nonneg (p.hβ r 0 1) (hun _))
              (mul_nonneg (p.hβ r 1 1) (hun _))) (hun _)
          linarith) hs
      rw [zero_div, zero_mul, add_zero] at hbd
      have hexp : Real.exp (-(p.ε r 1 + p.d r)) ≤ Real.exp (-(p.ε r 1 + p.d r) * (s - t₀)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2, add_pos he hd])
      calc c_min * Real.exp (-(p.ε r 1 + p.d r))
          ≤ x t₀ (CompIdx.L r 1) * Real.exp (-(p.ε r 1 + p.d r) * (s - t₀)) :=
            mul_le_mul hL0 hexp (Real.exp_pos _).le (hx_nn t₀ ht₀ _)
        _ ≤ x s (CompIdx.L r 1) := hbd
    intro t ht
    have hbd := ge_const_exp_Icc_of_nonneg (μ := p.γ r 1 + p.d r) (τ := 1 / 2)
      (c := p.ε r 1 * (c_min * Real.exp (-(p.ε r 1 + p.d r)))) (add_pos hg hd) (by positivity)
      (by norm_num) (hx_nn t₀ ht₀ _) hI_cont hI_deriv (fun u hu ↦ by
        have hLu := hL_low u (Set.Ico_subset_Icc_self hu)
        rw [slirVecField_2p2v_I]; nlinarith)
      (by linarith [ht.1]) ht.2
    have heq : p.ε r 1 * (c_min * Real.exp (-(p.ε r 1 + p.d r))) / (p.γ r 1 + p.d r) =
        c_min * Real.exp (-(p.ε r 1 + p.d r)) * p.ε r 1 / (p.γ r 1 + p.d r) := by ring
    exact (min_le_right _ _).trans (heq ▸ hbd)
  · intro t ht
    have hbd := ge_affine_exp_Icc_of_hasDerivWithinAt_ge (μ := p.γ r 1 + p.d r) (c := 0)
      (add_pos hg hd) hI_cont hI_deriv (fun u hu ↦ by
        have hLu := hx_nn u (ht₀.trans hu.1) (CompIdx.L r 1)
        rw [slirVecField_2p2v_I]; nlinarith) ⟨by linarith [ht.1], ht.2⟩
    rw [zero_div, zero_mul, add_zero] at hbd
    have hexp : Real.exp (-(p.γ r 1 + p.d r)) ≤ Real.exp (-(p.γ r 1 + p.d r) * (t - t₀)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2, add_pos hg hd])
    have hprod : c_min * Real.exp (-(p.γ r 1 + p.d r)) ≤ x t (CompIdx.I r 1) :=
      (mul_le_mul hI0 hexp (Real.exp_pos _).le (hx_nn t₀ ht₀ _)).trans hbd
    exact (min_le_left _ _).trans hprod

private lemma p2_S_lower_of_omegaSet {p : ModelParams (Fin 2) (Fin 2)}
    {x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ} {x₀ : CompIdx (Fin 2) (Fin 2) → ℝ}
    (hx : ODE.IsGlobalForwardODESol (slirVecField p) Set.univ x₀ x)
    (hx_om : ∀ t ≥ (0 : ℝ), x t ∈ omegaSet p) (q : Fin 2) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    let K_S := p.d q + ∑ w : Fin 2, ∑ v : Fin 2, p.β q w v * S0 p w
    ∀ t ∈ Set.Icc (t₀ + 3 / 4) (t₀ + 1),
      (p.b q / K_S) * (1 - Real.exp (-K_S * (1 / 4))) ≤ x t (CompIdx.S q) := by
  intro K_S t ht
  have hx_nn : ∀ t ≥ (0 : ℝ), ∀ c, 0 ≤ x t c :=
    fun s hs ↦ ((mem_omegaSet_iff p _).mp (hx_om s hs)).1
  have hsub : Set.Icc (t₀ + 1 / 2) (t₀ + 1) ⊆ Set.Ici 0 := fun _ hs ↦
    le_trans (add_nonneg ht₀ (by norm_num)) hs.1
  have hS_cont : ContinuousOn (fun s ↦ x s (CompIdx.S q)) (Set.Icc (t₀ + 1 / 2) (t₀ + 1)) :=
    ((continuous_apply _).comp_continuousOn hx.continuousOn).mono hsub
  have hS_deriv : ∀ s ∈ Set.Ico (t₀ + 1 / 2) (t₀ + 1),
      HasDerivWithinAt (fun τ ↦ x τ (CompIdx.S q))
        (slirVecField p (x s) (CompIdx.S q)) (Set.Ici s) s :=
    fun s hs ↦ slir_coord_deriv_global hx (by linarith [ht₀, show t₀ + 1 / 2 ≤ s from hs.1])
      (CompIdx.S q)
  have hKS_pos : 0 < K_S := add_pos_of_pos_of_nonneg (p.hd q)
    (Finset.sum_nonneg fun r _ ↦
      Finset.sum_nonneg fun v _ ↦ mul_nonneg (p.hβ q r v) (S0_pos p r).le)
  exact ge_const_exp_Icc_of_nonneg (μ := K_S) (τ := 1 / 4) (c := p.b q) hKS_pos (p.hb q).le
    (by norm_num) (hx_nn (t₀ + 1 / 2) (by linarith) _) hS_cont hS_deriv
    (fun u hu ↦ by
      have hu0 : 0 ≤ u := le_trans (add_nonneg ht₀ (by norm_num)) hu.1
      have hun := hx_nn u hu0
      have hI_le : ∀ w v : Fin 2, x u (CompIdx.I w v) ≤ S0 p w := fun w v ↦ by
        have hpop := ((mem_omegaSet_iff p _).mp (hx_om u hu0)).2 w
        rw [totalPop_apply] at hpop
        have hIv := Finset.single_le_sum (f := fun v' ↦ x u (CompIdx.I w v'))
          (fun v' _ ↦ hun _) (Finset.mem_univ v)
        have hLsum := Finset.sum_nonneg (s := Finset.univ) fun v' _ ↦ hun (CompIdx.L w v')
        linarith [hun (CompIdx.S w), hun (CompIdx.R w)]
      have hsum_le : ∑ w : Fin 2, ∑ v : Fin 2, p.β q w v * x u (CompIdx.I w v) ≤
          ∑ w : Fin 2, ∑ v : Fin 2, p.β q w v * S0 p w :=
        Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_left (hI_le w v) (p.hβ q w v)
      rw [slirVecField_S]
      have hmul : (∑ w : Fin 2, ∑ v : Fin 2, p.β q w v * x u (CompIdx.I w v) + p.d q) *
          x u (CompIdx.S q) ≤ K_S * x u (CompIdx.S q) :=
        mul_le_mul_of_nonneg_right (by dsimp [K_S]; linarith) (hun _)
      linarith)
    (by linarith [ht.1]) ht.2

private lemma p2_L_lower_of_S_I_lower {p : ModelParams (Fin 2) (Fin 2)}
    {x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ} {x₀ : CompIdx (Fin 2) (Fin 2) → ℝ}
    (hx : ODE.IsGlobalForwardODESol (slirVecField p) Set.univ x₀ x)
    (hx_nn : ∀ t ≥ (0 : ℝ), ∀ c, 0 ≤ x t c) {q r : Fin 2} (hqr : q ≠ r)
    {t₀ η₁ s_min : ℝ} (ht₀ : 0 ≤ t₀) (hη₁ : 0 ≤ η₁) (hs_min : 0 ≤ s_min)
    (hI_low : ∀ t ∈ Set.Icc (t₀ + 1 / 2) (t₀ + 1), η₁ ≤ x t (CompIdx.I r 1))
    (hS_low : ∀ t ∈ Set.Icc (t₀ + 3 / 4) (t₀ + 1), s_min ≤ x t (CompIdx.S q)) :
    ∀ t ∈ Set.Icc (t₀ + 7 / 8) (t₀ + 1),
      (p.β q r 1 * s_min * η₁ / (p.ε q 1 + p.d q)) *
        (1 - Real.exp (-(p.ε q 1 + p.d q) * (1 / 8))) ≤ x t (CompIdx.L q 1) := by
  intro t ht
  have hsub : Set.Icc (t₀ + 3 / 4) (t₀ + 1) ⊆ Set.Ici 0 :=
    fun _ hs ↦ le_trans (add_nonneg ht₀ (by norm_num)) hs.1
  have hL_cont : ContinuousOn (fun s ↦ x s (CompIdx.L q 1)) (Set.Icc (t₀ + 3 / 4) (t₀ + 1)) :=
    ((continuous_apply _).comp_continuousOn hx.continuousOn).mono hsub
  have hL_deriv : ∀ s ∈ Set.Ico (t₀ + 3 / 4) (t₀ + 1),
      HasDerivWithinAt (fun τ ↦ x τ (CompIdx.L q 1))
        (slirVecField p (x s) (CompIdx.L q 1)) (Set.Ici s) s :=
    fun s hs ↦ slir_coord_deriv_global hx (le_trans (add_nonneg ht₀ (by norm_num)) hs.1)
      (CompIdx.L q 1)
  have hc_nn : 0 ≤ p.β q r 1 * s_min * η₁ :=
    mul_nonneg (mul_nonneg (p.hβ q r 1) hs_min) hη₁
  exact ge_const_exp_Icc_of_nonneg (μ := p.ε q 1 + p.d q) (τ := 1 / 8)
    (c := p.β q r 1 * s_min * η₁) (add_pos (p.hε q 1) (p.hd q)) hc_nn (by norm_num)
    (hx_nn (t₀ + 3 / 4) (by linarith) _) hL_cont hL_deriv
    (fun u hu ↦ by
      have hu0 : 0 ≤ u := le_trans (add_nonneg ht₀ (by norm_num)) hu.1
      have hun := hx_nn u hu0
      have hSu := hS_low u (Set.Ico_subset_Icc_self hu)
      have hIu := hI_low u ⟨by linarith [hu.1], hu.2.le⟩
      have hprod : p.β q r 1 * s_min * η₁ ≤
          p.β q r 1 * x u (CompIdx.I r 1) * x u (CompIdx.S q) := by
        calc p.β q r 1 * s_min * η₁
            = (p.β q r 1 * η₁) * s_min := by ring
          _ ≤ (p.β q r 1 * x u (CompIdx.I r 1)) * x u (CompIdx.S q) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hIu (p.hβ q r 1)) hSu hs_min
                (mul_nonneg (p.hβ q r 1) (hun _))
      have hsum_le : p.β q r 1 * x u (CompIdx.I r 1) ≤
          p.β q 0 1 * x u (CompIdx.I 0 1) + p.β q 1 1 * x u (CompIdx.I 1 1) := by
        fin_cases r
        · exact le_add_of_nonneg_right (mul_nonneg (p.hβ q 1 1) (hun _))
        · exact le_add_of_nonneg_left (mul_nonneg (p.hβ q 0 1) (hun _))
      have hsum_mul := mul_le_mul_of_nonneg_right hsum_le (hun (CompIdx.S q))
      rw [slirVecField_2p2v_L]
      linarith)
    (by linarith [ht.1]) ht.2

/-- **Case A (`0 < β₀₁₁, 0 < β₁₀₁`)**: for all `R0v p 1 ≤ 1`, pathogen-2 compartments
`(L_{q1}, I_{q1})` are Lyapunov stable around `0` in `omegaSet p` and converge to `0`. -/
lemma p2CaseA_stable_and_tendsto {p : ModelParams (Fin 2) (Fin 2)}
    (hR0 : R0v p 1 ≤ 1) (h01 : 0 < p.β 0 1 1) (h10 : 0 < p.β 1 0 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
      x 0 ∈ omegaSet p →
      (∀ q : Fin 2, x 0 (CompIdx.L q 1) < δ ∧ x 0 (CompIdx.I q 1) < δ) →
      ∀ t ∈ Set.Icc 0 T, ∀ q : Fin 2, x t (CompIdx.L q 1) < ε ∧ x t (CompIdx.I q 1) < ε) ∧
    (∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
      x 0 ∈ omegaSet p →
      ∀ q : Fin 2,
        Filter.Tendsto (fun t ↦ x t (CompIdx.L q 1)) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun t ↦ x t (CompIdx.I q 1)) Filter.atTop (𝓝 0)) := by
  obtain ⟨_, _, hdet⟩ := R0v_one_le_one_bounds p hR0
  have hB01 : 0 < BvMatrix p 1 0 1 := by
    simp only [BvMatrix_apply]
    have := p.hε 1 1; have := p.hγ 1 1; have := p.hd 1; have := S0_pos p 0; positivity
  have hB10 : 0 < BvMatrix p 1 1 0 := by
    simp only [BvMatrix_apply]
    have := p.hε 0 1; have := p.hγ 0 1; have := p.hd 0; have := S0_pos p 1; positivity
  have hB00_lt : BvMatrix p 1 0 0 < 1 := by
    by_contra hge; push Not at hge
    have hle := (R0v_one_le_one_bounds p hR0).1
    have h1 : 1 - BvMatrix p 1 0 0 = 0 := by linarith
    nlinarith [mul_pos hB01 hB10]
  have hw0 : 0 < p2CaseAWeight p 0 := by rw [p2CaseAWeight_zero]; exact hB10
  have hw1 : 0 < p2CaseAWeight p 1 := by rw [p2CaseAWeight_one]; linarith
  have hw_pos : ∀ q : Fin 2, 0 < p2CaseAWeight p q := fun q ↦ by fin_cases q <;> assumption
  let w_min : ℝ := min (p2CaseAWeight p 0) (p2CaseAWeight p 1)
  have hw_min : 0 < w_min := lt_min hw0 hw1
  let K_max : ℝ := max (p2CaseAWeight p 0 * ((p.ε 0 1 + p.d 0) / p.ε 0 1))
    (p2CaseAWeight p 1 * ((p.ε 1 1 + p.d 1) / p.ε 1 1))
  have hK_max : 0 < K_max := lt_max_of_lt_left
    (mul_pos hw0 (div_pos (add_pos (p.hε 0 1) (p.hd 0)) (p.hε 0 1)))
  have hlow : ∀ {y : CompIdx (Fin 2) (Fin 2) → ℝ}, (∀ c, 0 ≤ y c) → ∀ q : Fin 2,
      w_min * y (CompIdx.L q 1) ≤ p2CaseALyap p y ∧
      w_min * y (CompIdx.I q 1) ≤ p2CaseALyap p y := fun {y} hy q ↦ by
    have hterm : p2CaseAWeight p q *
          (y (CompIdx.L q 1) + ((p.ε q 1 + p.d q) / p.ε q 1) * y (CompIdx.I q 1)) ≤
        p2CaseALyap p y :=
      Finset.single_le_sum (f := fun r ↦ p2CaseAWeight p r * (y (CompIdx.L r 1) +
        ((p.ε r 1 + p.d r) / p.ε r 1) * y (CompIdx.I r 1)))
        (fun r _ ↦ mul_nonneg (hw_pos r).le (add_nonneg (hy _)
          (mul_nonneg (div_pos (add_pos (p.hε r 1) (p.hd r)) (p.hε r 1)).le (hy _))))
        (Finset.mem_univ q)
    have hwq : w_min ≤ p2CaseAWeight p q := by
      fin_cases q <;> [exact min_le_left _ _; exact min_le_right _ _]
    have h1 : 1 ≤ (p.ε q 1 + p.d q) / p.ε q 1 := (one_le_div (p.hε q 1)).mpr (by linarith [p.hd q])
    have hk_nn : 0 ≤ (p.ε q 1 + p.d q) / p.ε q 1 * y (CompIdx.I q 1) :=
      mul_nonneg (by positivity) (hy _)
    refine ⟨?_, ?_⟩
    · calc w_min * y (CompIdx.L q 1)
          ≤ p2CaseAWeight p q * y (CompIdx.L q 1) := mul_le_mul_of_nonneg_right hwq (hy _)
        _ ≤ p2CaseAWeight p q * (y (CompIdx.L q 1) +
              (p.ε q 1 + p.d q) / p.ε q 1 * y (CompIdx.I q 1)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hk_nn) (hw_pos q).le
        _ ≤ p2CaseALyap p y := hterm
    · calc w_min * y (CompIdx.I q 1)
          ≤ p2CaseAWeight p q * y (CompIdx.I q 1) := mul_le_mul_of_nonneg_right hwq (hy _)
        _ ≤ p2CaseAWeight p q * (((p.ε q 1 + p.d q) / p.ε q 1) * y (CompIdx.I q 1)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hy _) h1) (hw_pos q).le
        _ ≤ p2CaseAWeight p q * (y (CompIdx.L q 1) +
              (p.ε q 1 + p.d q) / p.ε q 1 * y (CompIdx.I q 1)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hy _)) (hw_pos q).le
        _ ≤ p2CaseALyap p y := hterm
  have hup : ∀ {y : CompIdx (Fin 2) (Fin 2) → ℝ}, (∀ c, 0 ≤ y c) →
      p2CaseALyap p y ≤ (p2CaseAWeight p 0 + p2CaseAWeight p 1 + 2 * K_max) *
        max (max (y (CompIdx.L 0 1)) (y (CompIdx.I 0 1)))
          (max (y (CompIdx.L 1 1)) (y (CompIdx.I 1 1))) := fun {y} hy ↦ by
    set M := max (max (y (CompIdx.L 0 1)) (y (CompIdx.I 0 1)))
      (max (y (CompIdx.L 1 1)) (y (CompIdx.I 1 1)))
    have hL0 : y (CompIdx.L 0 1) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hI0 : y (CompIdx.I 0 1) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hL1 : y (CompIdx.L 1 1) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hI1 : y (CompIdx.I 1 1) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hK0 : p2CaseAWeight p 0 * ((p.ε 0 1 + p.d 0) / p.ε 0 1) ≤ K_max := le_max_left _ _
    have hK1 : p2CaseAWeight p 1 * ((p.ε 1 1 + p.d 1) / p.ε 1 1) ≤ K_max := le_max_right _ _
    have ht0 : p2CaseAWeight p 0 * (y (CompIdx.L 0 1) +
        (p.ε 0 1 + p.d 0) / p.ε 0 1 * y (CompIdx.I 0 1)) ≤ (p2CaseAWeight p 0 + K_max) * M := by
      rw [mul_add]
      have h1 := mul_le_mul_of_nonneg_left hL0 hw0.le
      have h2 := mul_le_mul hK0 hI0 (hy _) (by positivity)
      linarith
    have ht1 : p2CaseAWeight p 1 * (y (CompIdx.L 1 1) +
        (p.ε 1 1 + p.d 1) / p.ε 1 1 * y (CompIdx.I 1 1)) ≤ (p2CaseAWeight p 1 + K_max) * M := by
      rw [mul_add]
      have h1 := mul_le_mul_of_nonneg_left hL1 hw1.le
      have h2 := mul_le_mul hK1 hI1 (hy _) (by positivity)
      linarith
    rw [p2CaseALyap, Fin.sum_univ_two]
    linarith
  constructor
  · intro ε hε
    let C := p2CaseAWeight p 0 + p2CaseAWeight p 1 + 2 * K_max
    have hC : 0 < C := by positivity
    refine ⟨ε * w_min / (C + 1), by positivity, fun T _ x hx hx₀ hδ t ht q ↦ ?_⟩
    have hx_om := mem_omegaSet_of_isLocalForwardODESol p hx₀ hx
    have hx₀_nn := ((mem_omegaSet_iff p _).mp hx₀).1
    have ht_nn := ((mem_omegaSet_iff p _).mp (hx_om t ht)).1
    let V : ℝ → ℝ := fun s ↦ p2CaseALyap p (x s)
    let V' : ℝ → ℝ := fun s ↦ ∑ r : Fin 2, p2CaseAWeight p r *
      (slirVecField p (x s) (CompIdx.L r 1) +
        ((p.ε r 1 + p.d r) / p.ε r 1) * slirVecField p (x s) (CompIdx.I r 1))
    have hV_cont : ContinuousOn V (Set.Icc 0 T) := continuousOn_finsetSum _ fun r _ ↦
      continuousOn_const.mul (((continuous_apply _).comp_continuousOn hx.continuousOn).add
        (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn)))
    have hV_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
      HasDerivWithinAt.fun_sum fun r _ ↦ ((slir_coord_deriv_local hx hs (CompIdx.L r 1)).add
        ((slir_coord_deriv_local hx hs (CompIdx.I r 1)).const_mul _)).const_mul _
    have hV_le : ∀ s ∈ Set.Ico 0 T, V' s ≤ 0 := fun s hs ↦ by
      have hmem := hx_om s (Set.Ico_subset_Icc_self hs)
      have hs_nn := ((mem_omegaSet_iff p _).mp hmem).1
      have hdrv := p2CaseALyap_deriv_le p hR0 hmem
      have hnonneg : 0 ≤ ∑ r : Fin 2, p2CaseAWeight p r *
          (p.β r 0 1 * x s (CompIdx.I 0 1) + p.β r 1 1 * x s (CompIdx.I 1 1)) *
          (x s (CompIdx.L r 1) + x s (CompIdx.I r 1)) :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg (hw_pos r).le
          (add_nonneg (mul_nonneg (p.hβ r 0 1) (hs_nn _)) (mul_nonneg (p.hβ r 1 1) (hs_nn _))))
          (add_nonneg (hs_nn _) (hs_nn _))
      dsimp [V']; linarith
    have hVt_le := antitone_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV_le ht
    have hM0 : max (max (x 0 (CompIdx.L 0 1)) (x 0 (CompIdx.I 0 1)))
        (max (x 0 (CompIdx.L 1 1)) (x 0 (CompIdx.I 1 1))) < ε * w_min / (C + 1) :=
      max_lt (max_lt (hδ 0).1 (hδ 0).2) (max_lt (hδ 1).1 (hδ 1).2)
    have hV0_lt : V 0 < ε * w_min := by
      have h1 := (hup hx₀_nn).trans_lt (mul_lt_mul_of_pos_left hM0 hC)
      have h2 : C * (ε * w_min / (C + 1)) ≤ ε * w_min := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith [mul_pos hε hw_min]
      exact h1.trans_le h2
    have hlo := hlow ht_nn q
    rw [mul_comm ε w_min] at hV0_lt
    exact ⟨(mul_lt_mul_iff_right₀ hw_min).mp (hlo.1.trans_lt (hVt_le.trans_lt hV0_lt)),
      (mul_lt_mul_iff_right₀ hw_min).mp (hlo.2.trans_lt (hVt_le.trans_lt hV0_lt))⟩
  · intro x hx hx₀
    have hx_om : ∀ t ≥ (0 : ℝ), x t ∈ omegaSet p :=
      fun t ht ↦ isPositivelyInvariant_omegaSet p x hx hx₀ t ht
    have hx_nn : ∀ t ≥ (0 : ℝ), ∀ c, 0 ≤ x t c :=
      fun t ht ↦ ((mem_omegaSet_iff p _).mp (hx_om t ht)).1
    let V : ℝ → ℝ := fun s ↦ p2CaseALyap p (x s)
    let V' : ℝ → ℝ := fun s ↦ ∑ r : Fin 2, p2CaseAWeight p r *
      (slirVecField p (x s) (CompIdx.L r 1) +
        ((p.ε r 1 + p.d r) / p.ε r 1) * slirVecField p (x s) (CompIdx.I r 1))
    have hV_cont : ContinuousOn V (Set.Ici 0) := continuousOn_finsetSum _ fun r _ ↦
      continuousOn_const.mul (((continuous_apply _).comp_continuousOn hx.continuousOn).add
        (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn)))
    have hV_deriv : ∀ s ≥ (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
      HasDerivWithinAt.fun_sum fun r _ ↦ ((slir_coord_deriv_global hx hs (CompIdx.L r 1)).add
        ((slir_coord_deriv_global hx hs (CompIdx.I r 1)).const_mul _)).const_mul _
    have hV_le : ∀ s ≥ (0 : ℝ), V' s ≤
        -(∑ r : Fin 2, p2CaseAWeight p r * (p.β r 0 1 * x s (CompIdx.I 0 1) +
          p.β r 1 1 * x s (CompIdx.I 1 1)) * (x s (CompIdx.L r 1) + x s (CompIdx.I r 1))) :=
      fun s hs ↦ p2CaseALyap_deriv_le p hR0 (hx_om s hs)
    have hV_nonpos : ∀ s ≥ (0 : ℝ), V' s ≤ 0 := fun s hs ↦ by
      have hs_nn := hx_nn s hs
      have hnonneg : 0 ≤ ∑ r : Fin 2, p2CaseAWeight p r * (p.β r 0 1 * x s (CompIdx.I 0 1) +
          p.β r 1 1 * x s (CompIdx.I 1 1)) * (x s (CompIdx.L r 1) + x s (CompIdx.I r 1)) :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg (hw_pos r).le
          (add_nonneg (mul_nonneg (p.hβ r 0 1) (hs_nn _)) (mul_nonneg (p.hβ r 1 1) (hs_nn _))))
          (add_nonneg (hs_nn _) (hs_nn _))
      linarith [hV_le s hs]
    have hV_anti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → V b ≤ V a := fun a b ha hab ↦
      antitone_Icc_of_hasDerivWithinAt_nonpos (hV_cont.mono fun _ ht ↦ ha.trans ht.1)
        (fun s hs ↦ hV_deriv s (ha.trans hs.1)) (fun s hs ↦ hV_nonpos s (ha.trans hs.1))
        ⟨hab, le_rfl⟩
    have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t ht ↦
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw_pos r).le
        (add_nonneg (hx_nn t ht _) (mul_nonneg
          (div_pos (add_pos (p.hε r 1) (p.hd r)) (p.hε r 1)).le (hx_nn t ht _)))
    have hV_lim : Filter.Tendsto V Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      by_contra hnot; push Not at hnot
      obtain ⟨η, hη, hinf⟩ := hnot
      have hV_ge : ∀ s ≥ (0 : ℝ), η ≤ V s := fun s hs ↦ by
        obtain ⟨t, ht, hdist⟩ := hinf s
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hV_nn t (hs.trans ht))] at hdist
        exact hdist.trans (hV_anti hs ht)
      let c_min : ℝ := η / (4 * (p2CaseAWeight p 0 + p2CaseAWeight p 1 + 2 * K_max))
      have hc_min : 0 < c_min := by positivity
      let η_r : Fin 2 → ℝ := fun r ↦ min (c_min * Real.exp (-(p.γ r 1 + p.d r)))
        ((c_min * Real.exp (-(p.ε r 1 + p.d r)) * p.ε r 1 / (p.γ r 1 + p.d r)) *
          (1 - Real.exp (-(p.γ r 1 + p.d r) * (1 / 2))))
      let η₁ : ℝ := min (η_r 0) (η_r 1)
      have hη₁ : 0 < η₁ := by
        have hpos_r : ∀ r : Fin 2, 0 < η_r r := fun r ↦ by
          have := p.hε r 1; have := p.hγ r 1; have := p.hd r
          refine lt_min (by positivity) (mul_pos (by positivity) (sub_pos.mpr
            (Real.exp_lt_one_iff.mpr (by nlinarith [add_pos (p.hγ r 1) (p.hd r)]))))
        exact lt_min (hpos_r 0) (hpos_r 1)
      let K_S : Fin 2 → ℝ := fun q ↦ p.d q + ∑ r : Fin 2, ∑ v : Fin 2, p.β q r v * S0 p r
      let s_q : Fin 2 → ℝ := fun q ↦ (p.b q / K_S q) * (1 - Real.exp (-K_S q * (1 / 4)))
      let s_min : ℝ := min (s_q 0) (s_q 1)
      have hs_min : 0 < s_min := by
        have hKS_pos : ∀ q : Fin 2, 0 < K_S q := fun q ↦
          add_pos_of_pos_of_nonneg (p.hd q) (Finset.sum_nonneg fun r _ ↦
            Finset.sum_nonneg fun v _ ↦ mul_nonneg (p.hβ q r v) (S0_pos p r).le)
        have hs_pos : ∀ q : Fin 2, 0 < s_q q := fun q ↦
          mul_pos (div_pos (p.hb q) (hKS_pos q)) (sub_pos.mpr
            (Real.exp_lt_one_iff.mpr (by nlinarith [hKS_pos q])))
        exact lt_min (hs_pos 0) (hs_pos 1)
      let β_cross : ℝ := min (p.β 0 1 1) (p.β 1 0 1)
      have hβ_cross : 0 < β_cross := lt_min h01 h10
      let l_q : Fin 2 → ℝ := fun q ↦
        (β_cross * s_min * η₁ / (p.ε q 1 + p.d q)) * (1 - Real.exp (-(p.ε q 1 + p.d q) * (1 / 8)))
      let l_min : ℝ := min (l_q 0) (l_q 1)
      have hl_min : 0 < l_min := by
        have hl_pos : ∀ q : Fin 2, 0 < l_q q := fun q ↦ by
          have := add_pos (p.hε q 1) (p.hd q)
          exact mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
        exact lt_min (hl_pos 0) (hl_pos 1)
      let Δ : ℝ := w_min * β_cross * η₁ * l_min
      have hΔ : 0 < Δ := by positivity
      have hstep : ∀ t₀ ≥ (0 : ℝ), V (t₀ + 1) ≤ V t₀ - Δ / 8 := fun t₀ ht₀ ↦ by
        have hM_ge : c_min ≤ max (max (x t₀ (CompIdx.L 0 1)) (x t₀ (CompIdx.I 0 1)))
            (max (x t₀ (CompIdx.L 1 1)) (x t₀ (CompIdx.I 1 1))) := by
          have h1 := hup (hx_nn t₀ ht₀)
          have h2 := hV_ge t₀ ht₀
          by_contra hlt; push Not at hlt
          have h3 : V t₀ < (p2CaseAWeight p 0 + p2CaseAWeight p 1 + 2 * K_max) * c_min :=
            h1.trans_lt (mul_lt_mul_of_pos_left hlt (by positivity))
          have h4 : (p2CaseAWeight p 0 + p2CaseAWeight p 1 + 2 * K_max) * c_min = η / 4 := by
            dsimp [c_min]
            field_simp [(by positivity : 0 < p2CaseAWeight p 0 + p2CaseAWeight p 1 + 2 * K_max).ne']
          linarith
        have hr_ex : ∃ r : Fin 2, c_min ≤ x t₀ (CompIdx.L r 1) ∨ c_min ≤ x t₀ (CompIdx.I r 1) := by
          rcases le_max_iff.mp hM_ge with h0 | h1
          · rcases le_max_iff.mp h0 with hL | hI
            · exact ⟨0, Or.inl hL⟩
            · exact ⟨0, Or.inr hI⟩
          · rcases le_max_iff.mp h1 with hL | hI
            · exact ⟨1, Or.inl hL⟩
            · exact ⟨1, Or.inr hI⟩
        obtain ⟨r, hr⟩ := hr_ex
        have hI_low : ∀ t ∈ Set.Icc (t₀ + 1 / 2) (t₀ + 1), η₁ ≤ x t (CompIdx.I r 1) := fun t ht ↦
          (by fin_cases r <;> [exact min_le_left _ _; exact min_le_right _ _] : η₁ ≤ η_r r).trans
            (p2_I_lower_of_L_or_I_ge hx hx_nn ht₀ hc_min.le r hr t ht)
        let q : Fin 2 := 1 - r
        have hqr : q ≠ r := by fin_cases r <;> decide
        have hβqr : β_cross ≤ p.β q r 1 := by
          fin_cases r <;> [exact min_le_right _ _; exact min_le_left _ _]
        have hS_low : ∀ t ∈ Set.Icc (t₀ + 3 / 4) (t₀ + 1), s_min ≤ x t (CompIdx.S q) := fun t ht ↦
          (by fin_cases r <;> [exact min_le_right _ _; exact min_le_left _ _] :
            s_min ≤ s_q q).trans (p2_S_lower_of_omegaSet hx hx_om q ht₀ t ht)
        have hL_low : ∀ t ∈ Set.Icc (t₀ + 7 / 8) (t₀ + 1), l_min ≤ x t (CompIdx.L q 1) :=
          fun t ht ↦ by
          have hl1 : l_min ≤ l_q q := by
            fin_cases r <;> [exact min_le_right _ _; exact min_le_left _ _]
          have hL := p2_L_lower_of_S_I_lower hx hx_nn hqr ht₀ hη₁.le hs_min.le hI_low hS_low t ht
          have hfac : β_cross * s_min * η₁ ≤ p.β q r 1 * s_min * η₁ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβqr hs_min.le) hη₁.le
          have hdiv : β_cross * s_min * η₁ / (p.ε q 1 + p.d q) ≤
              p.β q r 1 * s_min * η₁ / (p.ε q 1 + p.d q) :=
            div_le_div_of_nonneg_right hfac (add_pos (p.hε q 1) (p.hd q)).le
          have hexp : 0 ≤ 1 - Real.exp (-(p.ε q 1 + p.d q) * (1 / 8)) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [add_pos (p.hε q 1) (p.hd q)]))
          exact hl1.trans ((mul_le_mul_of_nonneg_right hdiv hexp).trans hL)
        have hdrop := sub_le_of_hasDerivWithinAt_le_neg_const (a := t₀ + 7 / 8) (b := t₀ + 1)
          (Δ := Δ) (by linarith)
          (hV_cont.mono fun _ hs ↦ le_trans (add_nonneg ht₀ (by norm_num)) hs.1)
          (fun s hs ↦ hV_deriv s (le_trans (add_nonneg ht₀ (by norm_num)) hs.1))
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := le_trans (add_nonneg ht₀ (by norm_num)) hs.1
            have hsnn := hx_nn s hs0
            have hLu := hL_low s (Set.Ico_subset_Icc_self hs)
            have hIu := hI_low s ⟨by linarith [hs.1], hs.2.le⟩
            have hwq : w_min ≤ p2CaseAWeight p q := by
              fin_cases r <;> [exact min_le_right _ _; exact min_le_left _ _]
            have hlam : β_cross * η₁ ≤
                p.β q 0 1 * x s (CompIdx.I 0 1) + p.β q 1 1 * x s (CompIdx.I 1 1) := by
              have h1 : β_cross * η₁ ≤ p.β q r 1 * x s (CompIdx.I r 1) :=
                mul_le_mul hβqr hIu hη₁.le (p.hβ q r 1)
              fin_cases r
              · exact h1.trans (le_add_of_nonneg_right (mul_nonneg (p.hβ q 1 1) (hsnn _)))
              · exact h1.trans (le_add_of_nonneg_left (mul_nonneg (p.hβ q 0 1) (hsnn _)))
            have hLI : l_min ≤ x s (CompIdx.L q 1) + x s (CompIdx.I q 1) :=
              hLu.trans (le_add_of_nonneg_right (hsnn _))
            have hterm_q : Δ ≤ p2CaseAWeight p q * (p.β q 0 1 * x s (CompIdx.I 0 1) +
                p.β q 1 1 * x s (CompIdx.I 1 1)) * (x s (CompIdx.L q 1) + x s (CompIdx.I q 1)) := by
              calc Δ = (w_min * (β_cross * η₁)) * l_min := by dsimp [Δ]; ring
                _ ≤ (p2CaseAWeight p q * (p.β q 0 1 * x s (CompIdx.I 0 1) +
                      p.β q 1 1 * x s (CompIdx.I 1 1))) *
                      (x s (CompIdx.L q 1) + x s (CompIdx.I q 1)) :=
                    mul_le_mul (mul_le_mul hwq hlam (by positivity) (hw_pos q).le) hLI
                      hl_min.le (mul_nonneg (hw_pos q).le
                        (add_nonneg (mul_nonneg (p.hβ q 0 1) (hsnn _))
                          (mul_nonneg (p.hβ q 1 1) (hsnn _))))
            have hterm_r : 0 ≤ p2CaseAWeight p r * (p.β r 0 1 * x s (CompIdx.I 0 1) +
                p.β r 1 1 * x s (CompIdx.I 1 1)) * (x s (CompIdx.L r 1) + x s (CompIdx.I r 1)) :=
              mul_nonneg (mul_nonneg (hw_pos r).le
                (add_nonneg (mul_nonneg (p.hβ r 0 1) (hsnn _))
                  (mul_nonneg (p.hβ r 1 1) (hsnn _))))
                (add_nonneg (hsnn _) (hsnn _))
            have hsum_le : Δ ≤ ∑ i : Fin 2, p2CaseAWeight p i * (p.β i 0 1 * x s (CompIdx.I 0 1) +
                p.β i 1 1 * x s (CompIdx.I 1 1)) * (x s (CompIdx.L i 1) + x s (CompIdx.I i 1)) := by
              rw [Fin.sum_univ_two]
              rcases (by fin_cases r <;> [exact Or.inl rfl; exact Or.inr rfl] : r = 0 ∨ r = 1) with
                rfl | rfl
              · have hq0 : q = 1 := rfl
                rw [hq0] at hterm_q
                linarith
              · have hq1 : q = 0 := rfl
                rw [hq1] at hterm_q
                linarith
            linarith [hV_le s hs0])
        have hanti1 : V (t₀ + 7 / 8) ≤ V t₀ := hV_anti ht₀ (by linarith)
        have heq : t₀ + 1 - (t₀ + 7 / 8) = 1 / 8 := by ring
        linarith [hdrop, heq]
      have hiter : ∀ k : ℕ, V (k : ℝ) ≤ V 0 - (k : ℝ) * (Δ / 8) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
            have hs := hstep k (Nat.cast_nonneg k)
            push_cast; linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (V 0 / (Δ / 8))
      have hneg := hiter k
      have hk_mul : V 0 < (k : ℝ) * (Δ / 8) := (div_lt_iff₀ (by positivity)).mp hk
      linarith [hV_nn k (Nat.cast_nonneg k)]
    intro q
    have hbd_L : ∀ t ≥ (0 : ℝ), x t (CompIdx.L q 1) ≤ w_min⁻¹ * V t := fun t ht ↦
      (le_inv_mul_iff₀ hw_min).mpr (hlow (hx_nn t ht) q).1
    have hbd_I : ∀ t ≥ (0 : ℝ), x t (CompIdx.I q 1) ≤ w_min⁻¹ * V t := fun t ht ↦
      (le_inv_mul_iff₀ hw_min).mpr (hlow (hx_nn t ht) q).2
    have htop : Filter.Tendsto (fun t ↦ w_min⁻¹ * V t) Filter.atTop (𝓝 0) := by
      simpa [mul_zero] using hV_lim.const_mul w_min⁻¹
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hx_nn t ht _⟩)
        (Filter.eventually_atTop.mpr ⟨0, hbd_L⟩),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hx_nn t ht _⟩)
        (Filter.eventually_atTop.mpr ⟨0, hbd_I⟩)⟩

end Pathogen2BoundaryCaseA

end

end Papers.arxiv_2405_20264
