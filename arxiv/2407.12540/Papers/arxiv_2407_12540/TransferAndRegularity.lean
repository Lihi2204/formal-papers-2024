module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Izzo, Eleonora Messina, Mario
   Pezzella, Antonia Vecchio, "Modified Patankar Linear Multistep methods for
   production-destruction systems", arXiv:2407.12540 (v1), https://arxiv.org/abs/2407.12540,
   DOI: https://doi.org/10.1007/s10915-025-02804-5. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2407_12540.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2407_12540.Consistency
import Papers.arxiv_2407_12540.SchemeProperties

/-!
# Necessary Consistency Condition, $C^1$ Step Regularity, and Discrete Grönwall Bounds

Formalization of the necessary order-$p$ consistency condition (`Them_Con_Neces`) via the
conservative linear transfer system (`Appendix A`) together with Erratum 3 disproofs, the $C^1$
regularity of Patankar matrix inverses, step maps, and `MPLMMethod.mplmStep` (`lem:diff`) plus
the convex `fderivWithin` / Lipschitz bridges, and the multistep discrete Grönwall inequality
(`lem:Limite_Successione`) from Section 3 and Appendix A of Izzo, Messina, Pezzella, and Vecchio
(`arXiv:2407.12540`).

## Main declarations

* **Necessary consistency condition, Appendix A transfer system, and Erratum 3 disproofs**:
  `Papers.arxiv_2407_12540.transferPDS`, `Papers.arxiv_2407_12540.transferPDS_def`,
  `Papers.arxiv_2407_12540.transferPDS_prod`, `Papers.arxiv_2407_12540.transferPDS_dest`,
  `Papers.arxiv_2407_12540.transferTraj`, `Papers.arxiv_2407_12540.transferTraj_def`,
  `Papers.arxiv_2407_12540.transferTraj_apply`,
  `Papers.arxiv_2407_12540.transferPDS_isNonnegPDS`,
  `Papers.arxiv_2407_12540.transferPDS_isFullyConservative`,
  `Papers.arxiv_2407_12540.transferPDS_isPositivePDS`,
  `Papers.arxiv_2407_12540.transferTraj_contDiff`,
  `Papers.arxiv_2407_12540.transferTraj_isODETrajectory`,
  `Papers.arxiv_2407_12540.sigma_approx_of_prodVec_eq_zero_destVec_pos`,
  `Papers.arxiv_2407_12540.sigma_approx_on_transferPDS`,
  `Papers.arxiv_2407_12540.necessary_sigma_approx_of_universal_consistency`,
  `Papers.arxiv_2407_12540.exists_pds_zero_consistent_not_cond_sigma`,
  `Papers.arxiv_2407_12540.exists_dim_one_all_conservative_consistent_not_cond_sigma`,
  `Papers.arxiv_2407_12540.appendixA_literal_not_conservative`.
* **$C^1$ regularity of Patankar matrices and step maps, and Lipschitz-to-`fderivWithin` bridges**:
  `Papers.arxiv_2407_12540.contDiffOn_diag_inv`,
  `Papers.arxiv_2407_12540.contDiffOn_one_sub_matrix_inv`,
  `Papers.arxiv_2407_12540.contDiffOn_stepMap`,
  `Papers.arxiv_2407_12540.contDiffOn_mplmStep`,
  `Papers.arxiv_2407_12540.norm_fderivWithin_le_of_lipschitzOn`,
  `Papers.arxiv_2407_12540.closure_interior_compactOmega_pi`,
  `Papers.arxiv_2407_12540.bounded_norm_fderivWithin_of_contDiffOn`.
* **Multistep discrete Grönwall inequality**:
  `Papers.arxiv_2407_12540.discrete_gronwall_multistep_prefix`,
  `Papers.arxiv_2407_12540.discrete_gronwall_multistep`.

## Source correspondence

* `Izzo_Messina_Pezzella_Vecchio.tex`:
  - Section 3 & Appendix A: `transferPDS`, `transferTraj`,
    `sigma_approx_of_prodVec_eq_zero_destVec_pos`, `sigma_approx_on_transferPDS`,
    `necessary_sigma_approx_of_universal_consistency`.
  - Section 3: `contDiffOn_diag_inv`, `contDiffOn_one_sub_matrix_inv`,
    `contDiffOn_stepMap`, `contDiffOn_mplmStep`.
  - Section 3:
    `discrete_gronwall_multistep_prefix`, `discrete_gronwall_multistep`.

## Formalization Notes

* **Erratum 3**: Literal `\label{Them_Con_Neces}` does not quantify over the underlying
  production–destruction system, failing for fixed degenerate systems (`P = D = 0`, see
  `exists_pds_zero_consistent_not_cond_sigma`) and in dimension `N = 1` where every conservative
  PDS vanishes identically (`exists_dim_one_all_conservative_consistent_not_cond_sigma`). The
  repaired theorem `necessary_sigma_approx_of_universal_consistency` assumes `2 ≤ N` and universal
  consistency across smooth positive fully conservative PDSs. In addition, Appendix A
  (`\label{eq: particular_PDS}`, lines 1323–1325) misprints `P_{j^*}(y) = μ y_{j^*}` instead of
  `μ y_{i^*}`, which fails mass conservation (`appendixA_literal_not_conservative`); `transferPDS`
  implements the intended conservative exchange `p_{j^* i^*}(y) = μ y_{i^*}` from the commented
  lines 1331–1337.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2407_12540

/-! ### 1. Necessary Consistency Condition, Appendix A, and Erratum 3 Disproofs -/

section Theorem32AndAppendixA

/-- Appendix A conservative linear transfer system (`\label{eq: particular_PDS}` repaired from
lines 1331–1337): transfers constituent `iStar` into constituent `jStar` at rate `μ`. -/
def transferPDS (N : ℕ) (iStar jStar : Fin N) (μ : ℝ) : ProdDestruction N where
  prod y i j := if i = jStar ∧ j = iStar then μ * y iStar else 0
  dest y i j := if i = iStar ∧ j = jStar then μ * y iStar else 0

/-- Definitional unfolding of `transferPDS`. -/
lemma transferPDS_def (N : ℕ) (iStar jStar : Fin N) (μ : ℝ) :
    transferPDS N iStar jStar μ =
      ⟨fun y i j ↦ if i = jStar ∧ j = iStar then μ * y iStar else 0,
       fun y i j ↦ if i = iStar ∧ j = jStar then μ * y iStar else 0⟩ := rfl

/-- Entrywise evaluation of `(transferPDS N iStar jStar μ).prod`. -/
@[simp, grind =] lemma transferPDS_prod (N : ℕ) (iStar jStar : Fin N) (μ : ℝ)
    (y : Fin N → ℝ) (i j : Fin N) :
    (transferPDS N iStar jStar μ).prod y i j =
      if i = jStar ∧ j = iStar then μ * y iStar else 0 := rfl

/-- Entrywise evaluation of `(transferPDS N iStar jStar μ).dest`. -/
@[simp, grind =] lemma transferPDS_dest (N : ℕ) (iStar jStar : Fin N) (μ : ℝ)
    (y : Fin N → ℝ) (i j : Fin N) :
    (transferPDS N iStar jStar μ).dest y i j =
      if i = iStar ∧ j = jStar then μ * y iStar else 0 := rfl

/-- Closed-form trajectory for `transferPDS` starting at `(1, …, 1)`:
`y_{i^*}(t) = exp(-μ t)`, `y_{j^*}(t) = 2 - exp(-μ t)`, and `y_l(t) = 1` elsewhere. -/
noncomputable def transferTraj (N : ℕ) (iStar jStar : Fin N) (μ : ℝ) (t : ℝ)
    (l : Fin N) : ℝ :=
  if l = iStar then Real.exp (-μ * t)
  else if l = jStar then 2 - Real.exp (-μ * t)
  else 1

/-- Definitional unfolding of `transferTraj`. -/
lemma transferTraj_def (N : ℕ) (iStar jStar : Fin N) (μ : ℝ) :
    transferTraj N iStar jStar μ = fun t l ↦
      if l = iStar then Real.exp (-μ * t)
      else if l = jStar then 2 - Real.exp (-μ * t)
      else 1 := rfl

/-- Coordinate evaluation of `transferTraj`. -/
@[simp, grind =] lemma transferTraj_apply (N : ℕ) (iStar jStar : Fin N) (μ : ℝ)
    (t : ℝ) (l : Fin N) :
    transferTraj N iStar jStar μ t l =
      if l = iStar then Real.exp (-μ * t)
      else if l = jStar then 2 - Real.exp (-μ * t)
      else 1 := rfl

/-- For `0 ≤ μ`, `transferPDS N iStar jStar μ` is a non-negative PDS. -/
lemma transferPDS_isNonnegPDS {N : ℕ} {iStar jStar : Fin N} {μ : ℝ} (hμ : 0 ≤ μ) :
    IsNonnegPDS (transferPDS N iStar jStar μ) where
  nonneg y hy i j := by
    constructor <;> dsimp [transferPDS] <;> split_ifs <;> nlinarith [hy iStar]

/-- When `iStar ≠ jStar`, `transferPDS N iStar jStar μ` is fully conservative. -/
lemma transferPDS_isFullyConservative {N : ℕ} {iStar jStar : Fin N} (hij : iStar ≠ jStar)
    (μ : ℝ) : IsFullyConservative (transferPDS N iStar jStar μ) where
  conservative z _ i j := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp [transferPDS]
      by_cases hi : i = jStar <;> by_cases hj : j = iStar <;> simp [hi, hj]
    · simp only [transferPDS_prod]
      split_ifs with h
      · exact False.elim (hij (h.2.symm.trans h.1))
      · rfl
    · simp only [transferPDS_dest]
      split_ifs with h
      · exact False.elim (hij (h.1.symm.trans h.2))
      · rfl

private lemma transferPDS_rhsVec_eq {N : ℕ} {iStar jStar : Fin N} (hij : iStar ≠ jStar)
    (μ : ℝ) (z : Fin N → ℝ) (l : Fin N) :
    (transferPDS N iStar jStar μ).rhsVec z l =
      if l = iStar then -(μ * z iStar) else if l = jStar then μ * z iStar else 0 := by
  simp only [ProdDestruction.rhsVec_apply, transferPDS_prod, transferPDS_dest]
  have h1 : (∑ j : Fin N, if l = jStar ∧ j = iStar then μ * z iStar else 0) =
      if l = jStar then μ * z iStar else 0 := by
    by_cases hl : l = jStar <;> [subst hl; skip] <;> simp [*]
  have h2 : (∑ j : Fin N, if l = iStar ∧ j = jStar then μ * z iStar else 0) =
      if l = iStar then μ * z iStar else 0 := by
    by_cases hl : l = iStar <;> [subst hl; skip] <;> simp [*]
  rw [h1, h2]
  by_cases hli : l = iStar
  · subst hli; simp [hij]
  · by_cases hlj : l = jStar
    · subst hlj; simp [hli]
    · simp [hli, hlj]

/-- Every PDS trajectory of `transferPDS` starting at `y₀` with `iStar ≠ jStar` stays strictly
positive on `[0, T]` (`0 ≤ T`) when `0 < y₀ l` for all `l`. -/
lemma transferPDS_isPositivePDS {N : ℕ} {iStar jStar : Fin N} (hij : iStar ≠ jStar)
    {μ : ℝ} (hμ : 0 ≤ μ) : IsPositivePDS (transferPDS N iStar jStar μ) where
  pos_of_pos {T} hT {y} {y₀} hy hy₀ t ht l := by
    have hy_ode := isODETrajectory_iff.mp hy
    have hcomp : ∀ r : Fin N, ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun u ↦ y u r) ((transferPDS N iStar jStar μ).rhsVec (y s) r)
          (Set.Icc 0 T) s :=
      fun r s hs ↦ (hasDerivWithinAt_pi.mp (hy_ode.2 s hs)) r
    have hconst_exp : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun u ↦ Real.exp (μ * u) * y u iStar) 0 (Set.Icc 0 T) s := by
      intro s hs
      have hm : HasDerivWithinAt (fun u ↦ μ * u) μ (Set.Icc 0 T) s := by
        simpa using ((hasDerivWithinAt_id s (Set.Icc 0 T)).const_mul μ)
      have hyi := hcomp iStar s hs
      rw [transferPDS_rhsVec_eq hij, ite_eq_left rfl] at hyi
      convert hm.exp.mul hyi using 1; ring
    have hyi_pos : ∀ s ∈ Set.Icc 0 T, 0 < y s iStar := by
      intro s hs
      have hle :
          ‖Real.exp (μ * s) * y s iStar - Real.exp (μ * 0) * y 0 iStar‖ ≤ 0 * ‖s - 0‖ :=
        (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hconst_exp
          (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ hs
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero, mul_zero, Real.exp_zero, one_mul,
        hy_ode.1] at hle
      exact pos_of_mul_pos_right (hle ▸ hy₀ iStar) (Real.exp_pos _).le
    by_cases hli : l = iStar
    · rw [hli]; exact hyi_pos t ht
    · by_cases hlj : l = jStar
      · rw [hlj]
        have hd_j : ∀ s ∈ Set.Icc 0 T,
            HasDerivWithinAt (fun u ↦ y u jStar) (μ * y s iStar) (Set.Icc 0 T) s := by
          intro s hs
          have h := hcomp jStar s hs
          rwa [transferPDS_rhsVec_eq hij, ite_eq_right hij.symm, ite_eq_left rfl] at h
        have hmono : MonotoneOn (fun u ↦ y u jStar) (Set.Icc 0 T) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ μ * y s iStar)
            (convex_Icc 0 T) (fun s hs ↦ (hd_j s hs).continuousWithinAt)
            (fun s hs ↦ (hd_j s (interior_subset hs)).mono interior_subset)
            (fun s hs ↦ mul_nonneg hμ (hyi_pos s (interior_subset hs)).le)
        have hy0_le : y 0 jStar ≤ y t jStar := hmono ⟨le_rfl, hT⟩ ht ht.1
        rw [hy_ode.1] at hy0_le
        exact lt_of_lt_of_le (hy₀ jStar) hy0_le
      · have hd_l : ∀ s ∈ Set.Icc 0 T,
            HasDerivWithinAt (fun u ↦ y u l) 0 (Set.Icc 0 T) s := by
          intro s hs
          have h := hcomp l s hs
          rwa [transferPDS_rhsVec_eq hij, ite_eq_right hli, ite_eq_right hlj] at h
        have hle : ‖y t l - y 0 l‖ ≤ 0 * ‖t - 0‖ :=
          (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hd_l
            (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hy_ode.1] at hle
        exact hle ▸ hy₀ l

/-- `transferTraj` is smooth (`C^∞`) on `ℝ`. -/
lemma transferTraj_contDiff (N : ℕ) (iStar jStar : Fin N) (μ : ℝ) :
    ContDiff ℝ ∞ (transferTraj N iStar jStar μ) := by
  rw [contDiff_pi]
  intro l; dsimp [transferTraj]
  split_ifs
  · exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  · exact contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const

/-- `transferTraj N iStar jStar μ` is an ODE trajectory for `transferPDS N iStar jStar μ`
starting at `fun _ ↦ 1` on every `Set.Icc 0 T`. -/
lemma transferTraj_isODETrajectory {N : ℕ} {iStar jStar : Fin N} (hij : iStar ≠ jStar)
    (μ T : ℝ) :
    (transferPDS N iStar jStar μ).IsODETrajectory (transferTraj N iStar jStar μ) (fun _ ↦ 1)
      (Set.Icc 0 T) := by
  rw [isODETrajectory_iff]
  refine ⟨?_, fun t _ ↦ ?_⟩
  · ext l; simp only [transferTraj_apply, mul_zero, Real.exp_zero]; split_ifs <;> norm_num
  · rw [hasDerivWithinAt_pi]
    intro l
    rw [transferPDS_rhsVec_eq hij]; dsimp [transferTraj]
    by_cases hli : l = iStar
    · subst hli; simp only [↓reduceIte]
      have hm : HasDerivAt (fun u ↦ -μ * u) (-μ) t := by
        simpa using ((hasDerivAt_id t).const_mul (-μ))
      convert hm.exp.hasDerivWithinAt using 1; ring
    · by_cases hlj : l = jStar
      · subst hlj; simp only [hli, ↓reduceIte]
        have hm : HasDerivAt (fun u ↦ -μ * u) (-μ) t := by
          simpa using ((hasDerivAt_id t).const_mul (-μ))
        convert ((hasDerivAt_const t (2 : ℝ)).fun_sub hm.exp).hasDerivWithinAt using 1; ring
      · simp only [hli, hlj, ↓reduceIte]
        exact (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt

/-- Local extraction step in the proof of the necessary consistency condition
(`\label{Them_Con_Neces}`, Appendix A): whenever a component `i` has vanishing production
`pds.prod (y t) i j = 0`, positive destruction `dmin ≤ pds.destVec (y t) i`, and both
`M.localTruncationError` and `M.deltaLM` are `O(h^(p + 1))` uniformly on `[0, T]`, `σ h n`
satisfies `\eqref{eq:cond_sigma}` at component `i` with `O(h^p)` error. -/
theorem sigma_approx_of_prodVec_eq_zero_destVec_pos {k N p : ℕ} (M : MPLMMethod k)
    [NonnegCoeffs M] (pds : ProdDestruction N) {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} (i : Fin N) (hp : 1 ≤ p) (hcons : M.LMPreConsistent p)
    (hprod_zero : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin N, pds.prod (y t) i j = 0)
    {dmin ymax : ℝ} (hdmin : 0 < dmin)
    (hdest_lb : ∀ t ∈ Set.Icc 0 T, dmin ≤ pds.destVec (y t) i)
    (hy_ub : ∀ t ∈ Set.Icc 0 T, |y t i| ≤ ymax)
    (σ : ℝ → ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ)
    {C_mplm C_lm h₀ : ℝ} (hC_mplm : 0 ≤ C_mplm) (hC_lm : 0 ≤ C_lm) (hh₀ : 0 < h₀)
    (h_mplm : ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
      |M.localTruncationError pds (σ h n) y h n i| ≤ C_mplm * h ^ (p + 1))
    (h_lm : ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
      |M.deltaLM pds y h n i| ≤ C_lm * h ^ (p + 1)) :
    ∃ Cσ ≥ 0, ∃ h₁ > 0, ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
      |σ h n (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i - y ((n : ℝ) * h) i| ≤
        Cσ * h ^ p := by
  let βsum : ℝ := ∑ r : Fin k, M.beta r
  have hβ_ge : 1 ≤ βsum := M.sum_beta_ge_one_of_lmPreConsistent hp hcons
  have hym : 0 ≤ ymax := (abs_nonneg (y 0 i)).trans (hy_ub 0 ⟨le_rfl, hT.le⟩)
  let K : ℝ := (C_mplm + C_lm) / dmin
  have hK_nonneg : 0 ≤ K := div_nonneg (add_nonneg hC_mplm hC_lm) hdmin.le
  let h₁ : ℝ := min h₀ (min 1 (1 / (2 * (K + 1))))
  let Cσ : ℝ := 2 * ymax * K
  refine ⟨Cσ, by positivity, h₁, lt_min hh₀ (lt_min zero_lt_one (by positivity)),
    fun h hh_pos hh_le n hn hnT ↦ ?_⟩
  have hh_h₀ : h ≤ h₀ := hh_le.trans (min_le_left _ _)
  have hh_one : h ≤ 1 := hh_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_K : h ≤ 1 / (2 * (K + 1)) := hh_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let past : Fin k → Fin N → ℝ := fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)
  let σi : ℝ := σ h n past i
  let yi : ℝ := y ((n : ℝ) * h) i
  have hpast_mem : ∀ r : Fin k, (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) ∈ Set.Icc 0 T := fun _ ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh_pos.le).trans hnT⟩
  have hsub_eq : M.localTruncationError pds (σ h n) y h n i - M.deltaLM pds y h n i =
      -(h * (∑ r : Fin k, M.beta r * pds.destVec (past r) i) * (1 - yi / σi)) := by
    rw [localTruncationError_sub_deltaLM_eq]
    have hprod_term : ∀ r : Fin k,
        ∑ j : Fin N, (pds.prod (past r) i j * (1 - y ((n : ℝ) * h) j / σ h n past j) -
            pds.dest (past r) i j * (1 - yi / σi)) =
          -(pds.destVec (past r) i * (1 - yi / σi)) := fun r ↦ by
      rw [Finset.sum_sub_distrib,
        Finset.sum_eq_zero fun j _ ↦ by rw [hprod_zero _ (hpast_mem r) j, zero_mul],
        zero_sub, ← Finset.sum_mul, ← ProdDestruction.destVec_apply]
    have hsum_r : ∑ r : Fin k, M.beta r * ∑ j : Fin N,
          (pds.prod (past r) i j * (1 - y ((n : ℝ) * h) j / σ h n past j) -
            pds.dest (past r) i j * (1 - yi / σi)) =
        -(∑ r : Fin k, M.beta r * pds.destVec (past r) i) * (1 - yi / σi) := by
      have hterm : ∀ r : Fin k, M.beta r * ∑ j : Fin N,
            (pds.prod (past r) i j * (1 - y ((n : ℝ) * h) j / σ h n past j) -
              pds.dest (past r) i j * (1 - yi / σi)) =
          -(M.beta r * pds.destVec (past r) i * (1 - yi / σi)) :=
        fun r ↦ by rw [hprod_term r]; ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
    rw [hsum_r]; ring
  have hdiff_le : |M.localTruncationError pds (σ h n) y h n i - M.deltaLM pds y h n i| ≤
      (C_mplm + C_lm) * h ^ (p + 1) :=
    (abs_sub _ _).trans <| (add_le_add (h_mplm h hh_pos hh_h₀ n hn hnT)
      (h_lm h hh_pos hh_h₀ n hn hnT)).trans_eq (by ring)
  have hS_lb : dmin ≤ ∑ r : Fin k, M.beta r * pds.destVec (past r) i := by
    have hsum_ge :
        ∑ r : Fin k, M.beta r * dmin ≤ ∑ r : Fin k, M.beta r * pds.destVec (past r) i :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (hdest_lb _ (hpast_mem r)) (NonnegCoeffs.beta_nonneg r)
    rw [← Finset.sum_mul] at hsum_ge
    exact (by nlinarith [hβ_ge, hdmin] : dmin ≤ βsum * dmin).trans hsum_ge
  rw [hsub_eq, abs_neg, abs_mul, abs_mul, abs_of_pos hh_pos,
    abs_of_pos (lt_of_lt_of_le hdmin hS_lb)] at hdiff_le
  have hratio_le : |1 - yi / σi| ≤ K * h ^ p := by
    have h1 : (h * dmin) * |1 - yi / σi| ≤ (h * dmin) * (K * h ^ p) :=
      (by gcongr : h * dmin * |1 - yi / σi| ≤
        h * (∑ r : Fin k, M.beta r * pds.destVec (past r) i) * |1 - yi / σi|).trans
        (hdiff_le.trans_eq (by dsimp [K]; rw [pow_succ']; field_simp [hdmin.ne']))
    exact le_of_mul_le_mul_left h1 (mul_pos hh_pos hdmin)
  have hhp_le : h ^ p ≤ h := pow_le_of_le_one hh_pos.le hh_one (by omega)
  have hratio_half : |1 - yi / σi| ≤ 1 / 2 := hratio_le.trans <| by
    calc K * h ^ p ≤ (K + 1) * h := by nlinarith [hhp_le, hh_pos, hK_nonneg]
      _ ≤ (K + 1) * (1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hh_K (by positivity)
      _ = 1 / 2 := by field_simp [show K + 1 ≠ 0 by positivity]
  have hσ_ne : σi ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero, sub_zero, abs_one] at hratio_half; norm_num at hratio_half
  have hσ_bd : |σi| ≤ 2 * ymax := by
    have hlow : 1 / 2 ≤ |yi| / |σi| := by
      rw [← abs_div]
      exact (by linarith [(abs_le.mp hratio_half).2] : 1 / 2 ≤ yi / σi).trans (le_abs_self _)
    rw [le_div_iff₀ (abs_pos.mpr hσ_ne)] at hlow
    linarith [hy_ub ((n : ℝ) * h) ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le, hnT⟩]
  calc |σi - yi| = |σi| * |1 - yi / σi| := by
        rw [show σi - yi = σi * (1 - yi / σi) by field_simp [hσ_ne], abs_mul]
    _ ≤ (2 * ymax) * (K * h ^ p) := by gcongr
    _ = Cσ * h ^ p := by dsimp [Cσ]; ring

/-- Componentwise approximation condition `\eqref{eq:cond_sigma}` on `(transferPDS N iStar jStar μ,
transferTraj N iStar jStar μ)` for any distinct components `iStar ≠ jStar`: if `M` with PWD family
`σ` is consistent of order `p ≥ 1` for every smooth positive fully conservative PDS on `[0, T]` with
constant initial vector `1`, then `σ` satisfies the `O(h^p)` approximation bound at `iStar`. -/
theorem sigma_approx_on_transferPDS {k N p : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (hp : 1 ≤ p) (hcons : M.LMPreConsistent p) {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (σ : ℝ → ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ)
    (h_univ_cons : ∀ (pds : ProdDestruction N),
      IsNonnegPDS pds → IsFullyConservative pds → IsPositivePDS pds →
      (∀ i j : Fin N, ContDiff ℝ ∞ (fun z ↦ pds.prod z i j)) →
      (∀ i j : Fin N, ContDiff ℝ ∞ (fun z ↦ pds.dest z i j)) →
      ∀ (y : ℝ → Fin N → ℝ), pds.IsODETrajectory y (fun _ ↦ 1) (Set.Icc 0 T) →
      ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
        ∀ i : Fin N, |M.localTruncationError pds (σ h n) y h n i| ≤ C * h ^ (p + 1))
    {iStar jStar : Fin N} (hij : iStar ≠ jStar) :
    ∃ Cσ ≥ 0, ∃ h₁ > 0, ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
      |σ h n (fun r ↦ transferTraj N iStar jStar μ
          (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) iStar -
        transferTraj N iStar jStar μ ((n : ℝ) * h) iStar| ≤ Cσ * h ^ p := by
  let pds := transferPDS N iStar jStar μ
  have hprod_cd : ∀ i j : Fin N, ContDiff ℝ ∞ (fun z ↦ pds.prod z i j) := fun i j ↦ by
    simp only [pds, transferPDS_prod]
    split_ifs
    · exact contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) iStar)
    · exact contDiff_const
  have hdest_cd : ∀ i j : Fin N, ContDiff ℝ ∞ (fun z ↦ pds.dest z i j) := fun i j ↦ by
    simp only [pds, transferPDS_dest]
    split_ifs
    · exact contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) iStar)
    · exact contDiff_const
  let y := transferTraj N iStar jStar μ
  have hy_traj := transferTraj_isODETrajectory hij μ T
  obtain ⟨C_mplm, hC_mplm, h₀, hh₀, h_mplm⟩ :=
    h_univ_cons pds (transferPDS_isNonnegPDS hμ.le) (transferPDS_isFullyConservative hij μ)
      (transferPDS_isPositivePDS hij hμ.le) hprod_cd hdest_cd y hy_traj
  have hp_le_infty : ((p : ℕ) : WithTop ℕ∞) ≤ ∞ := by simp
  have hrhs_cd : ContDiffOn ℝ (p : ℕ) pds.rhsVec Set.univ :=
    contDiffOn_pi.mpr fun i ↦ by
      simp only [ProdDestruction.rhsVec_apply]
      exact (ContDiffOn.sum fun j _ ↦ (hprod_cd i j).contDiffOn.of_le hp_le_infty).sub
        (ContDiffOn.sum fun j _ ↦ (hdest_cd i j).contDiffOn.of_le hp_le_infty)
  obtain ⟨C_lm, hC_lm, h_lm⟩ :=
    norm_deltaLM_le M pds hT hy_traj (fun _ _ ↦ Set.mem_univ _) hp hrhs_cd hcons
  have hprod_zero : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin N, pds.prod (y t) iStar j = 0 :=
    fun _ _ _ ↦ by simp [pds, transferPDS_prod, hij]
  have hdest_lb : ∀ t ∈ Set.Icc 0 T, μ * Real.exp (-μ * T) ≤ pds.destVec (y t) iStar := by
    intro t ht
    have hdv : pds.destVec (y t) iStar = μ * Real.exp (-μ * t) := by
      simp [ProdDestruction.destVec_apply, pds, y]
    rw [hdv]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2, hμ.le])) hμ.le
  have hy_ub : ∀ t ∈ Set.Icc 0 T, |y t iStar| ≤ 1 := fun t ht ↦ by
    simp only [y, transferTraj_apply, ↓reduceIte, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hμ.le])
  exact sigma_approx_of_prodVec_eq_zero_destVec_pos M pds hT iStar hp hcons hprod_zero
    (mul_pos hμ (Real.exp_pos _)) hdest_lb hy_ub σ hC_mplm hC_lm hh₀
    (fun h hh0 hhle n hn hnT ↦ h_mplm h hh0 hhle n hn hnT iStar)
    (fun h hh0 _ n hn hnT ↦ h_lm h hh0.le n hn hnT iStar)

/-- Repaired necessary consistency condition: if `2 ≤ N` and `M` with
PWD family `σ` is consistent of order `p ≥ 1` for every smooth positive fully conservative PDS on
`[0, T]` with constant initial vector `1`, then for every component `iStar` there exists a distinct
partner `jStar ≠ iStar` such that `σ` satisfies `\eqref{eq:cond_sigma}` on the transfer system
`(transferPDS N iStar jStar μ, transferTraj N iStar jStar μ)` at component `iStar`. -/
theorem necessary_sigma_approx_of_universal_consistency {k N p : ℕ} (hN : 2 ≤ N)
    (M : MPLMMethod k) [NonnegCoeffs M] (hp : 1 ≤ p) (hcons : M.LMPreConsistent p)
    {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (σ : ℝ → ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ)
    (h_univ_cons : ∀ (pds : ProdDestruction N),
      IsNonnegPDS pds → IsFullyConservative pds → IsPositivePDS pds →
      (∀ i j : Fin N, ContDiff ℝ ∞ (fun z ↦ pds.prod z i j)) →
      (∀ i j : Fin N, ContDiff ℝ ∞ (fun z ↦ pds.dest z i j)) →
      ∀ (y : ℝ → Fin N → ℝ), pds.IsODETrajectory y (fun _ ↦ 1) (Set.Icc 0 T) →
      ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
        ∀ i : Fin N, |M.localTruncationError pds (σ h n) y h n i| ≤ C * h ^ (p + 1)) :
    ∀ iStar : Fin N, ∃ jStar : Fin N, iStar ≠ jStar ∧
      ∃ Cσ ≥ 0, ∃ h₁ > 0, ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T →
        |σ h n (fun r ↦ transferTraj N iStar jStar μ
            (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) iStar -
          transferTraj N iStar jStar μ ((n : ℝ) * h) iStar| ≤ Cσ * h ^ p := by
  intro iStar
  let jStar : Fin N := ⟨if (iStar : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hij : iStar ≠ jStar := by
    intro h0
    have hval := congrArg Fin.val h0
    dsimp [jStar] at hval
    split_ifs at hval <;> omega
  exact ⟨jStar, hij, sigma_approx_on_transferPDS M hp hcons hT hμ σ h_univ_cons hij⟩

private lemma cond_sigma_counterexample_aux {k p : ℕ} (hp : 1 ≤ p)
    {Cσ h₁ : ℝ} (hCσ : 0 ≤ Cσ) (hh₁ : 0 < h₁)
    (hbound : ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ 1 →
      |(1 : ℝ) - 2| ≤ Cσ * h ^ p) : False := by
  have hk_pos : 0 < (k + 1 : ℝ) := by positivity
  let h : ℝ := min h₁ (min (1 / (k + 1 : ℝ)) (1 / (2 * (Cσ + 1))))
  have hh_pos : 0 < h := lt_min hh₁ (lt_min (by positivity) (by positivity))
  have hh_n : (k : ℝ) * h ≤ 1 := by
    have h1 : h ≤ 1 / (k + 1 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    calc (k : ℝ) * h ≤ (k + 1 : ℝ) * h := mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
      _ ≤ (k + 1 : ℝ) * (1 / (k + 1 : ℝ)) := mul_le_mul_of_nonneg_left h1 hk_pos.le
      _ = 1 := by field_simp [hk_pos.ne']
  have hbd := hbound h hh_pos (min_le_left _ _) k le_rfl hh_n
  have h1_le : h ≤ 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans
    (div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg _]) (by positivity))
  have hhp : h ^ p ≤ h := pow_le_of_le_one hh_pos.le h1_le (by omega)
  have hC_lt : Cσ * h ^ p < 1 := by
    have h2 : h ≤ 1 / (2 * (Cσ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc Cσ * h ^ p ≤ (Cσ + 1) * h := by nlinarith [hhp, hh_pos, hCσ]
      _ ≤ (Cσ + 1) * (1 / (2 * (Cσ + 1))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / 2 := by field_simp [show Cσ + 1 ≠ 0 by positivity]
      _ < 1 := by norm_num
  norm_num at hbd; linarith

/-- Erratum 3 (unquantified `\label{Them_Con_Neces}`): for the zero conservative PDS `P = D = 0`,
any pre-consistent method with constant `σ = 1` achieves exact zero local truncation error on
every trajectory while violating `\eqref{eq:cond_sigma}` whenever the initial state differs from
`1`. -/
theorem exists_pds_zero_consistent_not_cond_sigma {k p : ℕ} (M : MPLMMethod k) (hp : 1 ≤ p)
    (hcons : M.LMPreConsistent p) :
    ∃ (pds : ProdDestruction 2) (y : ℝ → Fin 2 → ℝ) (y₀ : Fin 2 → ℝ)
      (σ : (Fin k → Fin 2 → ℝ) → Fin 2 → ℝ),
      IsNonnegPDS pds ∧ IsFullyConservative pds ∧ IsPositivePDS pds ∧
      pds.IsODETrajectory y y₀ (Set.Icc 0 1) ∧ (∀ i, 0 < y₀ i) ∧
      (∀ h : ℝ, 0 < h → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ 1 → ∀ i : Fin 2,
        M.localTruncationError pds σ y h n i = 0) ∧
      ¬(∃ Cσ ≥ 0, ∃ h₁ > 0, ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ 1 →
        ∀ i : Fin 2,
          |σ (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i - y ((n : ℝ) * h) i| ≤
            Cσ * h ^ p) := by
  let pds : ProdDestruction 2 := ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ 0⟩
  let y₀ : Fin 2 → ℝ := fun _ ↦ 2
  let y : ℝ → Fin 2 → ℝ := fun _ ↦ y₀
  let σ : (Fin k → Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ ↦ 1
  have hpos : IsPositivePDS pds := ⟨fun {T} hT {y'} {y₀'} hy' hy₀' t ht i ↦ by
    have hy'_ode := isODETrajectory_iff.mp hy'
    have hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun u ↦ y' u i) 0 (Set.Icc 0 T) s := by
      intro s hs
      have h0 : pds.rhsVec (y' s) i = 0 := by simp [pds, ProdDestruction.rhsVec_apply]
      have hd1 := (hasDerivWithinAt_pi.mp (hy'_ode.2 s hs)) i
      rwa [h0] at hd1
    have hle : ‖y' t i - y' 0 i‖ ≤ 0 * ‖t - 0‖ :=
      (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hd
        (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hy'_ode.1] at hle
    exact hle ▸ hy₀' i⟩
  have hy_traj : pds.IsODETrajectory y y₀ (Set.Icc 0 1) :=
    isODETrajectory_iff.mpr ⟨rfl, fun t _ ↦ by
      rw [show pds.rhsVec (y t) = 0 by ext i; simp [pds, ProdDestruction.rhsVec_apply]]
      exact hasDerivWithinAt_const t (Set.Icc 0 1) y₀⟩
  have hα := ((M.lmPreConsistent_iff p).mp hcons).1
  refine ⟨pds, y, y₀, σ, ⟨fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩, ⟨fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩⟩,
    hpos, hy_traj, fun _ ↦ by norm_num, ?_, ?_⟩
  · intro h _ n _ _ i
    simp only [MPLMMethod.localTruncationError_apply, pds, zero_mul, sub_self,
      Finset.sum_const_zero, mul_zero, sub_zero, y, y₀]
    rw [← Finset.sum_mul, hα, one_mul, sub_self]
  · rintro ⟨Cσ, hCσ, h₁, hh₁, hbound⟩
    exact cond_sigma_counterexample_aux hp hCσ hh₁ fun h hh0 hhle n hn hn1 ↦
      by simpa [σ, y, y₀] using hbound h hh0 hhle n hn hn1 0

/-- Erratum 3 (dimension `N = 1` obstruction): in dimension `N = 1`, every
`[IsFullyConservative pds]` has `pds.prod = pds.dest = 0` on positive states, so `σ = 1` is
consistent of order `p` for every `[IsFullyConservative pds]` yet fails `\eqref{eq:cond_sigma}` on
the positive constant trajectory `y = 2`. -/
theorem exists_dim_one_all_conservative_consistent_not_cond_sigma {k p : ℕ} (M : MPLMMethod k)
    (hp : 1 ≤ p) (hcons : M.LMPreConsistent p) :
    ∃ (σ : (Fin k → Fin 1 → ℝ) → Fin 1 → ℝ) (y : ℝ → Fin 1 → ℝ) (y₀ : Fin 1 → ℝ),
      (∀ i, 0 < y₀ i) ∧
      (∀ (pds : ProdDestruction 1), IsFullyConservative pds →
        pds.IsODETrajectory y y₀ (Set.Icc 0 1) ∧
        ∀ h : ℝ, 0 < h → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ 1 → ∀ i : Fin 1,
          M.localTruncationError pds σ y h n i = 0) ∧
      ¬(∃ Cσ ≥ 0, ∃ h₁ > 0, ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ 1 →
        ∀ i : Fin 1,
          |σ (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i - y ((n : ℝ) * h) i| ≤
            Cσ * h ^ p) := by
  let y₀ : Fin 1 → ℝ := fun _ ↦ 2
  let y : ℝ → Fin 1 → ℝ := fun _ ↦ y₀
  let σ : (Fin k → Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ ↦ 1
  have hα := ((M.lmPreConsistent_iff p).mp hcons).1
  refine ⟨σ, y, y₀, fun _ ↦ by norm_num, ?_, ?_⟩
  · intro pds hfc
    have hpd0 : ∀ i j : Fin 1, pds.prod y₀ i j = 0 ∧ pds.dest y₀ i j = 0 := fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      have hc := (@IsFullyConservative.conservative 1 pds hfc) y₀ (fun _ ↦ by norm_num) 0 0
      exact ⟨hc.2.1, hc.2.2⟩
    refine ⟨isODETrajectory_iff.mpr ⟨rfl, fun t _ ↦ ?_⟩, fun h _ n _ _ i ↦ ?_⟩
    · have hrhs0 : pds.rhsVec (y t) = 0 := by
        ext i
        rw [ProdDestruction.rhsVec_apply]
        simp only [y, Finset.sum_eq_zero fun j _ ↦ (hpd0 i j).1,
          Finset.sum_eq_zero fun j _ ↦ (hpd0 i j).2, sub_self, Pi.zero_apply]
      rw [hrhs0]
      exact hasDerivWithinAt_const t (Set.Icc 0 1) y₀
    · rw [MPLMMethod.localTruncationError_apply]
      have hterm0 : ∀ r : Fin k, ∑ j : Fin 1,
            (pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
              (y ((n : ℝ) * h) j / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) j) -
              pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
              (y ((n : ℝ) * h) i / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) i)) =
          0 :=
        fun _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          dsimp [y]; rw [(hpd0 i j).1, (hpd0 i j).2]; ring
      simp_rw [hterm0]
      simp only [mul_zero, Finset.sum_const_zero, sub_zero, y]
      rw [← Finset.sum_mul, hα, one_mul, sub_self]
  · rintro ⟨Cσ, hCσ, h₁, hh₁, hbound⟩
    exact cond_sigma_counterexample_aux hp hCσ hh₁ fun h hh0 hhle n hn hn1 ↦
      by simpa [σ, y, y₀] using hbound h hh0 hhle n hn hn1 0

/-- Erratum 3 (Appendix A misprint `\label{eq: particular_PDS}`): the literal printed system with
`P_{j^*}(y) = μ y_{j^*}` and `D_{i^*}(y) = μ y_{i^*}` fails mass conservation whenever `μ ≠ 0`
and `y_{j^*} ≠ y_{i^*}`. -/
theorem appendixA_literal_not_conservative {N : ℕ} {iStar jStar : Fin N} (hij : iStar ≠ jStar)
    {μ : ℝ} (hμ : μ ≠ 0) :
    ¬∀ (pds : ProdDestruction N),
      (∀ z, pds.prodVec z = fun i ↦ if i = jStar then μ * z i else 0) →
      (∀ z, pds.destVec z = fun i ↦ if i = iStar then μ * z i else 0) →
      IsFullyConservative pds := by
  intro hall
  let pdsLit : ProdDestruction N :=
    { prod := fun z i j ↦ if i = jStar ∧ j = iStar then μ * z jStar else 0
      dest := fun z i j ↦ if i = iStar ∧ j = jStar then μ * z iStar else 0 }
  have hp : ∀ z, pdsLit.prodVec z = fun i ↦ if i = jStar then μ * z i else 0 := fun z ↦ by
    ext i; simp only [ProdDestruction.prodVec_apply, pdsLit]
    by_cases hi : i = jStar <;> [subst hi; skip] <;> simp [*]
  have hd : ∀ z, pdsLit.destVec z = fun i ↦ if i = iStar then μ * z i else 0 := fun z ↦ by
    ext i; simp only [ProdDestruction.destVec_apply, pdsLit]
    by_cases hi : i = iStar <;> [subst hi; skip] <;> simp [*]
  let z : Fin N → ℝ := fun l ↦ if l = jStar then 2 else 1
  have hsum := @ProdDestruction.sum_rhsVec_eq_zero_of_pos N pdsLit (hall pdsLit hp hd) z
    (fun l ↦ by dsimp [z]; split_ifs <;> norm_num)
  have hprod_sum : ∑ i : Fin N, ∑ j : Fin N, pdsLit.prod z i j = 2 * μ := by
    have h1 : ∀ i : Fin N, ∑ j : Fin N, pdsLit.prod z i j = if i = jStar then 2 * μ else 0 :=
      fun i ↦ by by_cases hi : i = jStar <;> [subst hi; skip] <;> simp [pdsLit, z, *]; ring
    simp_rw [h1]; simp
  have hdest_sum : ∑ i : Fin N, ∑ j : Fin N, pdsLit.dest z i j = μ := by
    have h1 : ∀ i : Fin N, ∑ j : Fin N, pdsLit.dest z i j = if i = iStar then μ else 0 :=
      fun i ↦ by by_cases hi : i = iStar <;> [subst hi; skip] <;> simp [pdsLit, z, *]
    simp_rw [h1]; simp
  simp only [ProdDestruction.rhsVec_apply, Finset.sum_sub_distrib, hprod_sum, hdest_sum] at hsum
  exact hμ (by linarith)

end Theorem32AndAppendixA

/-! ### 2. $C^1$ Regularity and Lipschitz-to-`fderivWithin` Bridges -/

section Lemma33Regularity

private lemma contDiffOn_finset_prod_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {S : Set E} (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ContDiffOn ℝ m (f i) S) :
    ContDiffOn ℝ m (fun z ↦ ∏ i ∈ t, f i z) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a t ha ih =>
    rw [show (fun z ↦ ∏ i ∈ insert a t, f i z) = fun z ↦ f a z * ∏ i ∈ t, f i z from
      funext fun _ ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_matrix_det_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {m : ℕ∞ω} {S : Set E} {M : E → Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j : Fin N, ContDiffOn ℝ m (fun z ↦ M z i j) S) :
    ContDiffOn ℝ m (fun z ↦ (M z).det) S := by
  rw [show (fun z ↦ (M z).det) =
      fun z ↦ ∑ τ : Equiv.Perm (Fin N), Equiv.Perm.sign τ • ∏ i : Fin N, M z (τ i) i from
    funext fun z ↦ Matrix.det_apply (M z)]
  exact ContDiffOn.sum fun τ _ ↦
    (contDiffOn_finset_prod_real Finset.univ fun i _ ↦ hM (τ i) i).const_smul
      (Equiv.Perm.sign τ)

private lemma contDiffOn_matrix_adjugate_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} {m : ℕ∞ω} {S : Set E} {M : E → Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j : Fin N, ContDiffOn ℝ m (fun z ↦ M z i j) S) (p q : Fin N) :
    ContDiffOn ℝ m (fun z ↦ (M z).adjugate p q) S := by
  rw [show (fun z ↦ (M z).adjugate p q) = fun z ↦ ((M z).updateRow q (Pi.single p 1)).det from
    funext fun z ↦ Matrix.adjugate_apply (M z) p q]
  refine contDiffOn_matrix_det_real fun a b ↦ ?_
  by_cases ha : a = q
  · subst ha; simpa [Matrix.updateRow_self] using contDiffOn_const
  · simpa [Matrix.updateRow_ne ha] using hM a b

/-- Diagonal inverse matrix regularity: if `σ i` is `C^1` and strictly
positive on `S`, then `z ↦ Matrix.diagonal (fun i ↦ (σ i z)⁻¹)` is `C^1` on `S` entrywise. -/
theorem contDiffOn_diag_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {S : Set E} {σ : Fin N → E → ℝ} (hσ_cd : ∀ i : Fin N, ContDiffOn ℝ 1 (σ i) S)
    (hσ_pos : ∀ i : Fin N, ∀ z ∈ S, 0 < σ i z) (p q : Fin N) :
    ContDiffOn ℝ 1 (fun z ↦ Matrix.diagonal (fun i ↦ (σ i z)⁻¹) p q) S := by
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq]
    exact (hσ_cd p).inv fun z hz ↦ (hσ_pos p z hz).ne'
  · rw [show (fun z ↦ Matrix.diagonal (fun i ↦ (σ i z)⁻¹) p q) = fun _ ↦ 0 from
      funext fun z ↦ Matrix.diagonal_apply_ne (fun i ↦ (σ i z)⁻¹) hpq]
    exact contDiffOn_const

/-- Matrix inverse regularity: if the entries of `A z` are `C^1` on `S` and
`1 - A z` is invertible on `S`, then `(1 - A z)⁻¹` has `C^1` entries on `S`. -/
theorem contDiffOn_one_sub_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {S : Set E} {A : E → Matrix (Fin N) (Fin N) ℝ}
    (hA_cd : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ A z i j) S)
    (hA_inv : ∀ z ∈ S, IsUnit (1 - A z)) (p q : Fin N) :
    ContDiffOn ℝ 1 (fun z ↦ (1 - A z)⁻¹ p q) S := by
  let B : E → Matrix (Fin N) (Fin N) ℝ := fun z ↦ 1 - A z
  have hB_cd : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ B z i j) S := fun i j ↦ by
    simp only [B, Matrix.sub_apply, Matrix.one_apply]
    exact contDiffOn_const.sub (hA_cd i j)
  have hdet_ne : ∀ z ∈ S, (B z).det ≠ 0 :=
    fun z hz ↦ ((Matrix.isUnit_iff_isUnit_det (B z)).mp (hA_inv z hz)).ne_zero
  simp_rw [show ∀ z, (1 - A z)⁻¹ p q = (B z).det⁻¹ * (B z).adjugate p q from fun z ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']]
  exact ((contDiffOn_matrix_det_real hB_cd).inv hdet_ne).mul
    (contDiffOn_matrix_adjugate_real hB_cd p q)

/-- Step-map regularity: if `A` has `C^1` entries on `S` and `1 - A` is
invertible on `S`, then `x ↦ (1 - A x)⁻¹ *ᵥ (∑ r, α r • x r)` is `C^1` on
`S ⊆ (Fin l → Fin N → ℝ)`. -/
theorem contDiffOn_stepMap {l N : ℕ} {S : Set (Fin l → Fin N → ℝ)}
    (α : Fin l → ℝ) {A : (Fin l → Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (hA_cd : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun x ↦ A x i j) S)
    (hA_inv : ∀ x ∈ S, IsUnit (1 - A x)) :
    ContDiffOn ℝ 1 (fun x ↦ (1 - A x)⁻¹ *ᵥ (∑ r : Fin l, α r • x r)) S := by
  rw [contDiffOn_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ContDiffOn.sum fun j _ ↦ (contDiffOn_one_sub_matrix_inv hA_cd hA_inv i j).mul ?_
  refine ContDiffOn.sum fun r _ ↦ contDiffOn_const.mul ?_
  exact (contDiff_apply_apply ℝ (E := ℝ) r j).contDiffOn

/-- `C^1` regularity of the MPLM step map `M.mplmStep pds h (σ x) x` on `S`: if `x ∈ S` has all
coordinates strictly positive and lying in `Ω`, `pds.prod` and `pds.dest` are `C^1` on `Ω`, and
`σ` is `C^1` and strictly positive on `S`, then `x ↦ M.mplmStep pds h (σ x) x` is `C^1` on `S` for
all `h ≥ 0`. -/
theorem contDiffOn_mplmStep {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds]
    {h : ℝ} (hh : 0 ≤ h) {S : Set (Fin k → Fin N → ℝ)} {Ω : Set (Fin N → ℝ)}
    (hSΩ : ∀ x ∈ S, ∀ r : Fin k, x r ∈ Ω)
    (hS_pos : ∀ x ∈ S, ∀ r : Fin k, ∀ l : Fin N, 0 < x r l)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.prod z i j) Ω)
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun z ↦ pds.dest z i j) Ω)
    {σ : (Fin k → Fin N → ℝ) → Fin N → ℝ}
    (hσ_cd : ∀ i : Fin N, ContDiffOn ℝ 1 (fun x ↦ σ x i) S)
    (hσ_pos : ∀ x ∈ S, ∀ i : Fin N, 0 < σ x i) :
    ContDiffOn ℝ 1 (fun x ↦ M.mplmStep pds h (σ x) x) S := by
  let A : (Fin k → Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
    fun x ↦ h • ∑ r : Fin k, M.beta r • stepCoeffMatrix pds (σ x) (x r)
  have hstep_eq : (fun x ↦ M.mplmStep pds h (σ x) x) =
      fun x ↦ (1 - A x)⁻¹ *ᵥ (∑ r : Fin k, M.alpha r • x r) := by
    ext x i
    rw [MPLMMethod.mplmStep_def, MPLMMethod.stepMatrix_def]
  have hcoeff_cd : ∀ r : Fin k, ∀ i j : Fin N,
      ContDiffOn ℝ 1 (fun x ↦ stepCoeffMatrix pds (σ x) (x r) i j) S := by
    intro r i j
    have hdiag_cd : ∀ m : Fin N,
        ContDiffOn ℝ 1 (fun x ↦ Matrix.diagonal (fun l ↦ (σ x l)⁻¹) m j) S := fun m ↦
      contDiffOn_diag_inv (σ := fun l x ↦ σ x l) hσ_cd (fun l x hx ↦ hσ_pos x hx l) m j
    have hproj : ContDiffOn ℝ 1 (fun x : Fin k → Fin N → ℝ ↦ x r) S :=
      (contDiff_apply ℝ (fun _ : Fin k ↦ Fin N → ℝ) r).contDiffOn
    have hmaps : Set.MapsTo (fun x : Fin k → Fin N → ℝ ↦ x r) S Ω := fun x hx ↦ hSΩ x hx r
    have hleft_cd : ∀ m : Fin N, ContDiffOn ℝ 1
        (fun x ↦ (pds.prodMatrix (x r) - Matrix.diagonal (pds.destVec (x r))) i m) S := by
      intro m
      simp only [Matrix.sub_apply, ProdDestruction.prodMatrix_apply, Matrix.diagonal_apply,
        ProdDestruction.destVec_apply]
      refine ((hprod i m).comp hproj hmaps).sub ?_
      by_cases him : i = m
      · simp only [him, ↓reduceIte]
        exact ContDiffOn.sum fun l _ ↦ (hdest m l).comp hproj hmaps
      · simp only [him, ↓reduceIte]
        exact contDiffOn_const
    have hmul_eq : ∀ x, stepCoeffMatrix pds (σ x) (x r) i j =
        ∑ m : Fin N, (pds.prodMatrix (x r) - Matrix.diagonal (pds.destVec (x r))) i m *
          Matrix.diagonal (fun l ↦ (σ x l)⁻¹) m j := fun x ↦ by
      rw [stepCoeffMatrix_def, Matrix.mul_apply]
    simp_rw [hmul_eq]
    exact ContDiffOn.sum fun m _ ↦ (hleft_cd m).mul (hdiag_cd m)
  have hA_cd : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun x ↦ A x i j) S := fun i j ↦ by
    simp only [A, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact contDiffOn_const.mul (ContDiffOn.sum fun r _ ↦ contDiffOn_const.mul (hcoeff_cd r i j))
  have hA_inv : ∀ x ∈ S, IsUnit (1 - A x) := fun x hx ↦ by
    rw [show 1 - A x = M.stepMatrix pds h (σ x) x by rw [MPLMMethod.stepMatrix_def]]
    exact stepMatrix_isUnit M pds hh (hS_pos x hx) (hσ_pos x hx)
  rw [hstep_eq]
  exact contDiffOn_stepMap M.alpha hA_cd hA_inv

/-- Convex Lipschitz-to-`fderivWithin` bridge: if `f` is `C^1` on `S`, `S ⊆ closure (interior S)`,
and `‖fderivWithin ℝ f S x‖ ≤ M` for all `x ∈ interior S`, then `‖fderivWithin ℝ f S x‖ ≤ M`
for all `x ∈ S`, and when `S` is convex `f` is Lipschitz with constant `M` on `S`. -/
theorem norm_fderivWithin_le_of_lipschitzOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F}
    {M : ℝ} (hS_conv : Convex ℝ S) (hS_ud : UniqueDiffOn ℝ S)
    (hS_cl : S ⊆ closure (interior S)) (hf_cd : ContDiffOn ℝ 1 f S)
    (hf_bd : ∀ x ∈ interior S, ‖fderivWithin ℝ f S x‖ ≤ M) :
    (∀ x ∈ S, ‖fderivWithin ℝ f S x‖ ≤ M) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ M * ‖x - y‖ := by
  have hcont_fd : ContinuousOn (fderivWithin ℝ f S) S :=
    hf_cd.continuousOn_fderivWithin hS_ud le_rfl
  have hbd_all : ∀ x ∈ S, ‖fderivWithin ℝ f S x‖ ≤ M := fun x hx ↦
    ((hcont_fd x hx).norm.mono interior_subset).closure_le (hS_cl hx)
      continuousWithinAt_const fun z hz ↦ hf_bd z hz
  exact ⟨hbd_all, fun x hx y hy ↦
    hS_conv.norm_image_sub_le_of_norm_fderivWithin_le (hf_cd.differentiableOn one_ne_zero)
      hbd_all hy hx⟩

/-- For `μ < η`, the product compact box `Set.univ.pi (fun _ : Fin l ↦ compactOmega N μ η)`
is convex, has unique-diff everywhere, and equals the closure of its interior. -/
lemma closure_interior_compactOmega_pi {l N : ℕ} {μ η : ℝ} (hμη : μ < η) :
    let S : Set (Fin l → Fin N → ℝ) := Set.univ.pi (fun _ ↦ compactOmega N μ η)
    Convex ℝ S ∧ UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) := by
  intro S
  have hpi :
      S = Set.univ.pi (fun _ : Fin l ↦ Set.univ.pi (fun _ : Fin N ↦ Set.Icc μ η)) := by
    ext x; simp only [S, Set.mem_univ_pi, mem_compactOmega_iff, Set.mem_Icc]
  have hconv : Convex ℝ S := hpi ▸ convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_Icc μ η
  have hud : UniqueDiffOn ℝ S :=
    hpi ▸ UniqueDiffOn.univ_pi fun _ ↦ UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc hμη
  let p₀ : Fin l → Fin N → ℝ := fun _ _ ↦ (μ + η) / 2
  have hp₀ : p₀ ∈ interior S := by
    rw [hpi, interior_pi_set Set.finite_univ]
    intro r _
    rw [interior_pi_set Set.finite_univ]
    intro i _
    rw [interior_Icc]
    exact ⟨by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨p₀, hp₀⟩]
  exact ⟨hconv, hud, subset_closure⟩

/-- Any `C^1` map `f` on a compact convex `UniqueDiffOn` set `S` has uniformly bounded
`fderivWithin` norm on `S` and is globally Lipschitz on `S` with that bound. -/
theorem bounded_norm_fderivWithin_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_ud : UniqueDiffOn ℝ S)
    (hf_cd : ContDiffOn ℝ 1 f S) :
    ∃ L ≥ 0, (∀ x ∈ S, ‖fderivWithin ℝ f S x‖ ≤ L) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨0, le_rfl, fun _ hx ↦ False.elim hx, fun _ hx ↦ False.elim hx⟩
  · have hcont_fd : ContinuousOn (fun x ↦ ‖fderivWithin ℝ f S x‖) S :=
      (hf_cd.continuousOn_fderivWithin hS_ud le_rfl).norm
    obtain ⟨x_max, _, hx_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont_fd
    refine ⟨‖fderivWithin ℝ f S x_max‖, norm_nonneg _, fun x hx ↦ hx_max hx, fun x hx y hy ↦ ?_⟩
    exact hS_conv.norm_image_sub_le_of_norm_fderivWithin_le
      (hf_cd.differentiableOn one_ne_zero) (fun z hz ↦ hx_max hz) hy hx

end Lemma33Regularity

/-! ### 3. Multistep Discrete Grönwall Inequality -/

section Lemma34DiscreteGronwall

/-- Finite-prefix multistep discrete Grönwall inequality: if `a_n ≥ 0` satisfies `a_n ≤ b + ∑ r,
c_r * a_{n - 1 - r}` for
`l ≤ n ≤ M_step`, with `1 ≤ l`, `b ≥ 0`, `c_r ≥ 0`, and `c = ∑ r, c_r > 1`, then for all
`0 ≤ n ≤ M_step`, `a_n ≤ (a^* + b / (c - 1)) * exp(n * (c - 1))`, where
`a^* = max_{j < l} a_j`. -/
theorem discrete_gronwall_multistep_prefix {l : ℕ} (hl : 1 ≤ l) {a : ℕ → ℝ} {b : ℝ}
    {c_vec : Fin l → ℝ} {M_step : ℕ} (ha : ∀ n ≤ M_step, 0 ≤ a n) (hb : 0 ≤ b)
    (hc_vec : ∀ r : Fin l, 0 ≤ c_vec r) (hc_gt : 1 < ∑ r : Fin l, c_vec r)
    (hrec : ∀ n : ℕ, l ≤ n → n ≤ M_step →
      a n ≤ b + ∑ r : Fin l, c_vec r * a (n - 1 - (r : ℕ))) :
    let c : ℝ := ∑ r : Fin l, c_vec r
    let a_star : ℝ := (Finset.univ : Finset (Fin l)).sup'
      ⟨⟨0, hl⟩, Finset.mem_univ _⟩ (fun j ↦ a j)
    ∀ n ≤ M_step, a n ≤ (a_star + b / (c - 1)) * Real.exp ((n : ℝ) * (c - 1)) := by
  intro c a_star
  have ha_star : 0 ≤ a_star :=
    (ha 0 (Nat.zero_le _)).trans
      (Finset.le_sup' (fun j : Fin l ↦ a (j : ℕ)) (Finset.mem_univ (⟨0, hl⟩ : Fin l)))
  have hc_pos : 0 < c - 1 := sub_pos.mpr hc_gt
  have hc_nonneg : 0 ≤ c := zero_le_one.trans hc_gt.le
  have hgeom : ∀ n ≤ M_step,
      a n ≤ c ^ n * a_star + b * ∑ j ∈ Finset.range n, c ^ j := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n l with hn_lt | hn_ge
      · have ha_le : a n ≤ a_star :=
          Finset.le_sup' (f := fun j : Fin l ↦ a (j : ℕ)) (Finset.mem_univ ⟨n, hn_lt⟩)
        have hsum_nonneg : 0 ≤ b * ∑ j ∈ Finset.range n, c ^ j :=
          mul_nonneg hb (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hc_nonneg _)
        calc a n ≤ 1 * a_star := by linarith
          _ ≤ c ^ n * a_star := mul_le_mul_of_nonneg_right (one_le_pow₀ hc_gt.le) ha_star
          _ ≤ c ^ n * a_star + b * ∑ j ∈ Finset.range n, c ^ j :=
              le_add_of_nonneg_right hsum_nonneg
      · have hterm : ∀ r : Fin l,
            a (n - 1 - (r : ℕ)) ≤
              c ^ (n - 1) * a_star + b * ∑ j ∈ Finset.range (n - 1), c ^ j := by
          intro r
          have hlt : n - 1 - (r : ℕ) < n := by omega
          have hexp_le : n - 1 - (r : ℕ) ≤ n - 1 := by omega
          exact (ih _ hlt (hlt.le.trans hn)).trans <| add_le_add
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc_gt.le hexp_le) ha_star)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono hexp_le) fun _ _ _ ↦ pow_nonneg hc_nonneg _) hb)
        calc a n ≤ b + ∑ r : Fin l, c_vec r * a (n - 1 - (r : ℕ)) := hrec n hn_ge hn
          _ ≤ b + ∑ r : Fin l, c_vec r *
                (c ^ (n - 1) * a_star + b * ∑ j ∈ Finset.range (n - 1), c ^ j) := by
              gcongr with r _; exacts [hc_vec r, hterm r]
          _ = b + c * (c ^ (n - 1) * a_star + b * ∑ j ∈ Finset.range (n - 1), c ^ j) := by
              rw [← Finset.sum_mul]
          _ = c ^ n * a_star + b * ∑ j ∈ Finset.range n, c ^ j := by
              have hn1 : n = (n - 1) + 1 := by omega
              conv_rhs => rw [hn1, pow_succ', Finset.sum_range_succ', pow_zero]
              have hsum_c : c * ∑ j ∈ Finset.range (n - 1), c ^ j =
                  ∑ j ∈ Finset.range (n - 1), c ^ (j + 1) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ (pow_succ' c _).symm
              calc b + c * (c ^ (n - 1) * a_star + b * ∑ j ∈ Finset.range (n - 1), c ^ j)
                  = c * c ^ (n - 1) * a_star +
                      b * (c * ∑ j ∈ Finset.range (n - 1), c ^ j + 1) := by ring
                _ = c * c ^ (n - 1) * a_star +
                      b * (∑ j ∈ Finset.range (n - 1), c ^ (j + 1) + 1) := by rw [hsum_c]
  intro n hn
  have hsum_eq : ∑ j ∈ Finset.range n, c ^ j = (c ^ n - 1) / (c - 1) :=
    eq_div_of_mul_eq hc_pos.ne' (geom_sum_mul c n)
  have hexp : c ^ n ≤ Real.exp ((n : ℝ) * (c - 1)) := by
    have hstep' : c ≤ Real.exp (c - 1) := by linarith [Real.add_one_le_exp (c - 1)]
    exact (pow_le_pow_left₀ hc_nonneg hstep' n).trans_eq (Real.exp_nat_mul _ _).symm
  have h2 : c ^ n * a_star + b * ∑ j ∈ Finset.range n, c ^ j ≤
      (a_star + b / (c - 1)) * c ^ n := by
    rw [hsum_eq, show b * ((c ^ n - 1) / (c - 1)) = b / (c - 1) * (c ^ n - 1) by ring]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : c ^ n - 1 ≤ c ^ n)
      (div_nonneg hb hc_pos.le)]
  exact ((hgeom n hn).trans h2).trans
    (mul_le_mul_of_nonneg_left hexp (add_nonneg ha_star (div_nonneg hb hc_pos.le)))

/-- Global (unbounded `n : ℕ`) multistep discrete Grönwall inequality. -/
theorem discrete_gronwall_multistep {l : ℕ} (hl : 1 ≤ l) {a : ℕ → ℝ} {b : ℝ}
    {c_vec : Fin l → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : 0 ≤ b)
    (hc_vec : ∀ r : Fin l, 0 ≤ c_vec r) (hc_gt : 1 < ∑ r : Fin l, c_vec r)
    (hrec : ∀ n : ℕ, l ≤ n → a n ≤ b + ∑ r : Fin l, c_vec r * a (n - 1 - (r : ℕ))) :
    let c : ℝ := ∑ r : Fin l, c_vec r
    let a_star : ℝ := (Finset.univ : Finset (Fin l)).sup'
      ⟨⟨0, hl⟩, Finset.mem_univ _⟩ (fun j ↦ a j)
    ∀ n : ℕ, a n ≤ (a_star + b / (c - 1)) * Real.exp ((n : ℝ) * (c - 1)) :=
  fun n ↦ discrete_gronwall_multistep_prefix hl (fun m _ ↦ ha m) hb hc_vec hc_gt
    (fun m hm _ ↦ hrec m hm) n le_rfl

end Lemma34DiscreteGronwall

end Papers.arxiv_2407_12540
