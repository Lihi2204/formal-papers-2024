module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2401_12844.Defs
public import Papers.arxiv_2401_12844.LocalizationDuality
public import Papers.arxiv_2401_12844.LocalizationLimit
public import Papers.arxiv_2401_12844.LocalizationMinor

import PaperLib.LinearAlgebra.Matrix.PerronSpectralBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Variational Localization Minima and Time-Dependence

Interior global minimum attainment for `localizationRate`, unique time-independent Perron
eigenvector minimizers when $A P$ is row-stochastic, necessary row-sum equality for common
minimizers at two distinct times, and a concrete $2 \times 2$ witness whose minimizer depends on
time (`arXiv:2401.12844v1`, Section 2 post-corollary variational remarks).

## Main declarations

* `Papers.«arxiv-2401.12844».exists_isMinOn_posProbSimplex_localizationRate`: interior global
  minimum attainment on $\Delta_m^\circ$ for general irreducible $A$, $p > 0$, and $t > 0$.
* `Papers.«arxiv-2401.12844».isMinOn_localizationRate_of_rowStochastic`: unique time-independent
  Perron eigenvector minimizer $\boldsymbol{\rho}^* \in \Delta_m^\circ$ when $A P$ is
  row-stochastic.
* `Papers.«arxiv-2401.12844».eq_rowSum_of_common_isMinOn_localizationRate`: any common interior
  minimizer at distinct positive times forces all row sums of $A \mathrm{diag}(p)$ to agree.
* `Papers.«arxiv-2401.12844».localizationRate_min_time_dependent_example`: explicit $m = 2$
  subcritical example showing time-dependence of the localization direction in general.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 2 (`\label{cor:localization}` and the post-corollary remark on
row-stochastic versus general $A P$).
-/

public section

noncomputable section

open Filter Real
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2401_12844

section VariationalMinima

private lemma exists_edge_crossing_finset {ι : Type*} {r : ι → ι → Prop} {S : Finset ι}
    {x y : ι} (h : Relation.TransGen r x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, r a b := by
  induction h with
  | single hxy => exact ⟨_, hx, _, hy, hxy⟩
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, hb, c, hy, hbc⟩
    · exact ih hb

private lemma boundary_coord_log_le {t u σstar σu ε : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hσstar : 0 < σstar) (hσu : 0 < σu) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let σe := (1 - ε) * σstar + ε * σu
    (ε * u) * Real.log ((ε * u) / (t * σe)) + t * σe - ε * u - t * σstar ≤
      ε * (u * Real.log ε +
        (u * Real.log (2 * u / (t * σstar)) + t * (σu - σstar) - u)) := by
  intro σe
  have hσ_ge : (1 / 2 : ℝ) * σstar ≤ σe := by dsimp only [σe]; nlinarith
  have hσ_pos : 0 < σe := by linarith
  have hdiv_le : (ε * u) / (t * σe) ≤ ε * (2 * u / (t * σstar)) := by
    rw [show ε * (2 * u / (t * σstar)) = (ε * u) / (t * ((1 / 2 : ℝ) * σstar)) by
      field_simp [ht.ne', hσstar.ne']]
    exact div_le_div_of_nonneg_left (mul_pos hε0 hu).le (mul_pos ht (by positivity))
      (mul_le_mul_of_nonneg_left hσ_ge ht.le)
  have hlog_le : Real.log ((ε * u) / (t * σe)) ≤
      Real.log ε + Real.log (2 * u / (t * σstar)) := by
    have h1 := Real.log_le_log (div_pos (mul_pos hε0 hu) (mul_pos ht hσ_pos)) hdiv_le
    rwa [Real.log_mul hε0.ne' (by positivity)] at h1
  have hmul_le := mul_le_mul_of_nonneg_left hlog_le (mul_pos hε0 hu).le
  have hlin : t * σe - t * σstar = ε * (t * (σu - σstar)) := by dsimp only [σe]; ring
  linarith

/-- **Interior global minimum attainment**: for any nonempty dimension, irreducible $A$,
$p > 0$, and $t > 0$, `localizationRate A p t` attains its global minimum over the open probability
simplex `posProbSimplex m` at an interior point $\boldsymbol{\rho}^* \in \Delta_m^\circ$. -/
theorem exists_isMinOn_posProbSimplex_localizationRate {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {t : ℝ}
    (hA : A.IsIrreducible) (hp : ∀ i : Fin m, 0 < p i) (ht : 0 < t) :
    ∃ ρstar ∈ posProbSimplex m, IsMinOn (localizationRate A p t) (posProbSimplex m) ρstar := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  let u : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹
  have hu_pos : u ∈ posProbSimplex m := by
    rw [mem_posProbSimplex_iff]
    refine ⟨fun _ ↦ inv_pos.mpr hm_pos, ?_⟩
    simp [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_pos.ne']
  have hu_mem : u ∈ probSimplex m := posProbSimplex_subset_probSimplex m hu_pos
  have hlsc : LowerSemicontinuousOn (localizationExtRate A p t) (probSimplex m) :=
    (lowerSemicontinuous_localizationExtRate A p t).lowerSemicontinuousOn _
  obtain ⟨ρstar, hρstar_mem, hρstar_min⟩ :=
    hlsc.exists_isMinOn ⟨u, hu_mem⟩ (isCompact_probSimplex m)
  have hρstar_lt_top : localizationExtRate A p t ρstar < ⊤ := by
    refine lt_of_le_of_lt (hρstar_min hu_mem) ?_
    rw [localizationExtRate_eq_ofReal_localizationRate hA hp ht hu_pos]
    exact ENNReal.ofReal_lt_top
  have hρstar_nn : ∀ l : Fin m, 0 ≤ ρstar l := (mem_probSimplex_iff.mp hρstar_mem).1
  have hσ_nn : ∀ l : Fin m, 0 ≤ ((A * Matrix.diagonal p)ᵀ *ᵥ ρstar) l := fun l ↦ by
    rw [colRate_eq_sum]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hρstar_nn k) (hA.nonneg k l)) (hp l).le
  have hno_sing : ∀ l : Fin m,
      0 < ρstar l → 0 < ((A * Matrix.diagonal p)ᵀ *ᵥ ρstar) l := by
    intro l hρl
    by_contra! hle
    have h0 : ((A * Matrix.diagonal p)ᵀ *ᵥ ρstar) l = 0 := le_antisymm hle (hσ_nn l)
    have hterm_top : (⨆ x : ℝ, ENNReal.ofReal
        (x * ρstar l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρstar) l) * (Real.exp x - 1))) = ⊤ :=
      iSup_ofReal_component_eq_top A p hρl h0
    have hge_top : ⊤ ≤ localizationExtRate A p t ρstar := by
      rw [← hterm_top, localizationExtRate_def]
      exact Finset.single_le_sum (f := fun j : Fin m ↦ ⨆ x : ℝ, ENNReal.ofReal
        (x * ρstar j - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρstar) j) * (Real.exp x - 1)))
        (fun _ _ ↦ zero_le) (Finset.mem_univ l)
    exact (lt_of_le_of_lt hge_top hρstar_lt_top).false
  have hρstar_pos : ρstar ∈ posProbSimplex m := by
    rw [mem_posProbSimplex_iff]
    refine ⟨?_, (mem_probSimplex_iff.mp hρstar_mem).2⟩
    by_contra! hex_zero
    obtain ⟨l₁, hl₁_le⟩ := hex_zero
    have hl₁ : ρstar l₁ = 0 := le_antisymm hl₁_le (hρstar_nn l₁)
    let S : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < ρstar k
    have hS_ne : S.Nonempty := by
      by_contra hS_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      have hall0 : ∀ k : Fin m, ρstar k = 0 := fun k ↦ le_antisymm (not_lt.mp fun hk ↦
        Finset.notMem_empty k (hS_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
        (hρstar_nn k)
      have hsum0 : ∑ k : Fin m, ρstar k = 0 := Finset.sum_eq_zero fun k _ ↦ hall0 k
      exact zero_ne_one (hsum0 ▸ (mem_probSimplex_iff.mp hρstar_mem).2)
    obtain ⟨k₁, hk₁⟩ := hS_ne
    have hl₁_not_S : l₁ ∉ S := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
    have htr := (Matrix.isIrreducible_iff_forall_transGen hA.nonneg).mp hA k₁ l₁
    obtain ⟨k₀, hk₀, l₀, hl₀, hk₀l₀⟩ := exists_edge_crossing_finset htr hk₁ hl₁_not_S
    have hk₀_pos : 0 < ρstar k₀ := (Finset.mem_filter.mp hk₀).2
    have hl₀_zero : ρstar l₀ = 0 := by
      have hnot : ¬ 0 < ρstar l₀ := fun h ↦ hl₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, h⟩)
      exact le_antisymm (not_lt.mp hnot) (hρstar_nn l₀)
    have hσl₀_pos : 0 < ((A * Matrix.diagonal p)ᵀ *ᵥ ρstar) l₀ := by
      rw [colRate_eq_sum]
      refine Finset.sum_pos'
        (fun r _ ↦ mul_nonneg (mul_nonneg (hρstar_nn r) (hA.nonneg r l₀)) (hp l₀).le)
        ⟨k₀, Finset.mem_univ k₀, mul_pos (mul_pos hk₀_pos hk₀l₀) (hp l₀)⟩
    let σstar : Fin m → ℝ := fun l ↦ ((A * Matrix.diagonal p)ᵀ *ᵥ ρstar) l
    let σu : Fin m → ℝ := fun l ↦ ((A * Matrix.diagonal p)ᵀ *ᵥ u) l
    have hσu_pos : ∀ l : Fin m, 0 < σu l := fun l ↦
      colRate_pos_of_pos hA hp (fun _ ↦ inv_pos.mpr hm_pos) l
    let g : Fin m → ℝ := fun l ↦
      if 0 < ρstar l then localizationComponentRate A p t ρstar l else t * σstar l
    have hg_nn : ∀ l : Fin m, 0 ≤ g l := fun l ↦ by
      dsimp only [g]
      split_ifs with hpos
      · exact localizationComponentRate_nonneg_of_pos A p ht (hρstar_nn l) (hno_sing l hpos)
      · exact mul_nonneg ht.le (hσ_nn l)
    have hρstar_ext : localizationExtRate A p t ρstar = ENNReal.ofReal (∑ l : Fin m, g l) := by
      rw [localizationExtRate_def]
      have hcomp : ∀ l : Fin m,
          (⨆ x : ℝ, ENNReal.ofReal
            (x * ρstar l - t * (((A * Matrix.diagonal p)ᵀ *ᵥ ρstar) l) * (Real.exp x - 1))) =
          ENNReal.ofReal (g l) := fun l ↦ by
        dsimp only [g]
        split_ifs with hpos
        · exact iSup_ofReal_component_eq_of_pos A p ht hpos (hno_sing l hpos)
        · have hz : ρstar l = 0 := le_antisymm (not_lt.mp hpos) (hρstar_nn l)
          exact iSup_ofReal_component_eq_of_zero A p ht hz (hσ_nn l)
      simp_rw [hcomp]
      exact (ENNReal.ofReal_sum_of_nonneg fun l _ ↦ hg_nn l).symm
    let ρeps : ℝ → Fin m → ℝ := fun ε ↦ (1 - ε) • ρstar + ε • u
    have hρeps_pos : ∀ ε : ℝ, 0 < ε → ε < 1 → ρeps ε ∈ posProbSimplex m := fun ε hε0 hε1 ↦ by
      rw [mem_posProbSimplex_iff]
      refine ⟨fun l ↦ ?_, ?_⟩
      · simp only [ρeps, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε1.le) (hρstar_nn l))
          (mul_pos hε0 (inv_pos.mpr hm_pos))
      · simp only [ρeps, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, (mem_probSimplex_iff.mp hρstar_mem).2,
          (mem_probSimplex_iff.mp hu_mem).2, mul_one]
        ring
    let σeps : ℝ → Fin m → ℝ := fun ε l ↦ ((A * Matrix.diagonal p)ᵀ *ᵥ ρeps ε) l
    have hσeps_eq : ∀ ε l, σeps ε l = (1 - ε) * σstar l + ε * σu l := fun ε l ↦ by
      simp only [σeps, σstar, σu, ρeps, colRate_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hdiff_coord : ∀ l : Fin m, ∃ C : ℝ, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
        localizationComponentRate A p t (ρeps ε) l - g l ≤ ε * C := by
      intro l
      by_cases hpos : 0 < ρstar l
      · have hσl : 0 < σstar l := hno_sing l hpos
        have hcomp_star : g l = ρstar l * Real.log (ρstar l / (t * σstar l)) +
            t * σstar l - ρstar l := by
          dsimp only [g]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)]
          exact localizationComponentRate_eq_of_pos A p ht hpos hσl
        let C : ℝ := |u l - ρstar l| / ρstar l + 2 * |σstar l - σu l| / σstar l +
          ((u l - ρstar l) * Real.log (ρstar l / (t * σstar l)) +
            t * (σu l - σstar l) - (u l - ρstar l))
        refine ⟨C, fun ε hε ↦ ?_⟩
        have hmem_eps := hρeps_pos ε hε.1 (by linarith [hε.2])
        have hρ_l_pos : 0 < ρeps ε l := (mem_posProbSimplex_iff.mp hmem_eps).1 l
        have hρ_l_le : ρeps ε l ≤ 1 := by
          have hmem_c := posProbSimplex_subset_probSimplex m hmem_eps
          rw [mem_probSimplex_iff] at hmem_c
          exact hmem_c.2 ▸ Finset.single_le_sum (fun j _ ↦ hmem_c.1 j) (Finset.mem_univ l)
        have hσ_l_ge : (1 / 2 : ℝ) * σstar l ≤ σeps ε l := by
          rw [hσeps_eq ε l]
          have h1 : (1 / 2 : ℝ) ≤ 1 - ε := by linarith [hε.2]
          nlinarith [(hσu_pos l).le, hε.1.le]
        have hσ_l_pos : 0 < σeps ε l := by linarith
        have hcomp_eps : localizationComponentRate A p t (ρeps ε) l =
            ρeps ε l * Real.log (ρeps ε l / (t * σeps ε l)) + t * σeps ε l - ρeps ε l :=
          localizationComponentRate_eq_of_pos A p ht hρ_l_pos hσ_l_pos
        have hlog_split : Real.log (ρeps ε l / (t * σeps ε l)) =
            Real.log (ρeps ε l / ρstar l) + Real.log (σstar l / σeps ε l) +
              Real.log (ρstar l / (t * σstar l)) := by
          rw [← Real.log_mul (div_pos hρ_l_pos hpos).ne' (div_pos hσl hσ_l_pos).ne',
            ← Real.log_mul (by positivity) (div_pos hpos (mul_pos ht hσl)).ne']
          congr 1
          field_simp [hpos.ne', hσl.ne', hσ_l_pos.ne', ht.ne']
        have hbound1 : ρeps ε l * Real.log (ρeps ε l / ρstar l) ≤
            ε * (|u l - ρstar l| / ρstar l) := by
          have h2 := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos hρ_l_pos hpos)) hρ_l_pos.le
          have hdiff_ρ : ρeps ε l - ρstar l = ε * (u l - ρstar l) := by
            simp only [ρeps, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hfac : ρeps ε l * (ρeps ε l / ρstar l - 1) =
              ε * ((ρeps ε l / ρstar l) * (u l - ρstar l)) := by
            rw [mul_left_comm ε, ← hdiff_ρ]; field_simp [hpos.ne']
          have hle_abs : (ρeps ε l / ρstar l) * (u l - ρstar l) ≤ |u l - ρstar l| / ρstar l := by
            rw [div_eq_mul_one_div (|u l - ρstar l|), mul_comm _ (1 / ρstar l)]
            exact (mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos hρ_l_pos hpos).le).trans
              (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hρ_l_le hpos.le)
                (abs_nonneg _))
          exact h2.trans (hfac ▸ mul_le_mul_of_nonneg_left hle_abs hε.1.le)
        have hbound2 : ρeps ε l * Real.log (σstar l / σeps ε l) ≤
            ε * (2 * |σstar l - σu l| / σstar l) := by
          have h2 := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos hσl hσ_l_pos)) hρ_l_pos.le
          have hdiff_σ : σstar l - σeps ε l = ε * (σstar l - σu l) := by
            rw [hσeps_eq ε l]; ring
          have hfac : ρeps ε l * (σstar l / σeps ε l - 1) =
              ε * ((ρeps ε l / σeps ε l) * (σstar l - σu l)) := by
            rw [mul_left_comm ε, ← hdiff_σ]; field_simp [hσ_l_pos.ne']
          have hdiv_le : ρeps ε l / σeps ε l ≤ 2 / σstar l := by
            rw [div_le_div_iff₀ hσ_l_pos hσl]; nlinarith [hρ_l_le, hσ_l_ge]
          have hle_abs : (ρeps ε l / σeps ε l) * (σstar l - σu l) ≤
              2 * |σstar l - σu l| / σstar l := by
            rw [← div_mul_eq_mul_div]
            exact (mul_le_mul_of_nonneg_left (le_abs_self _)
              (div_pos hρ_l_pos hσ_l_pos).le).trans
              (mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg _))
          exact h2.trans (hfac ▸ mul_le_mul_of_nonneg_left hle_abs hε.1.le)
        have hlin_part : (ρeps ε l - ρstar l) * Real.log (ρstar l / (t * σstar l)) +
            t * (σeps ε l - σstar l) - (ρeps ε l - ρstar l) =
            ε * ((u l - ρstar l) * Real.log (ρstar l / (t * σstar l)) +
              t * (σu l - σstar l) - (u l - ρstar l)) := by
          have h1 : ρeps ε l - ρstar l = ε * (u l - ρstar l) := by
            simp only [ρeps, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          have h2 : σeps ε l - σstar l = ε * (σu l - σstar l) := by rw [hσeps_eq ε l]; ring
          rw [h1, h2]; ring
        rw [hcomp_eps, hcomp_star, hlog_split]
        have halg : (ρeps ε l * (Real.log (ρeps ε l / ρstar l) + Real.log (σstar l / σeps ε l) +
            Real.log (ρstar l / (t * σstar l))) + t * σeps ε l - ρeps ε l) -
            (ρstar l * Real.log (ρstar l / (t * σstar l)) + t * σstar l - ρstar l) =
            ρeps ε l * Real.log (ρeps ε l / ρstar l) + ρeps ε l * Real.log (σstar l / σeps ε l) +
              ((ρeps ε l - ρstar l) * Real.log (ρstar l / (t * σstar l)) +
                t * (σeps ε l - σstar l) - (ρeps ε l - ρstar l)) := by ring
        rw [halg, hlin_part]; dsimp only [C]; linarith [hbound1, hbound2]
      · have hz : ρstar l = 0 := le_antisymm (not_lt.mp hpos) (hρstar_nn l)
        have hg_val : g l = t * σstar l := by
          dsimp only [g]
          rw [ite_eq_right_iff.mpr (fun h ↦ (hpos h).elim)]
        by_cases hσ0 : σstar l = 0
        · refine ⟨u l * Real.log (u l / (t * σu l)) + t * σu l - u l, fun ε hε ↦ ?_⟩
          have hmem_eps := hρeps_pos ε hε.1 (by linarith [hε.2])
          have hρ_l_pos : 0 < ρeps ε l := (mem_posProbSimplex_iff.mp hmem_eps).1 l
          have hρ_eq : ρeps ε l = ε * u l := by
            simp only [ρeps, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, mul_zero, zero_add]
          have hσ_eq : σeps ε l = ε * σu l := by
            rw [hσeps_eq ε l, hσ0, mul_zero, zero_add]
          have hσ_eq' : ((A * Matrix.diagonal p)ᵀ *ᵥ ρeps ε) l = ε * σu l := hσ_eq
          have hσ_l_pos : 0 < σeps ε l := by rw [hσ_eq]; exact mul_pos hε.1 (hσu_pos l)
          rw [localizationComponentRate_eq_of_pos A p ht hρ_l_pos hσ_l_pos, hg_val, hσ0, mul_zero,
            sub_zero, hρ_eq, hσ_eq', show (ε * u l) / (t * (ε * σu l)) = u l / (t * σu l) by
              field_simp [hε.1.ne']]
          apply le_of_eq
          ring
        · have hσ_l_pos_star : 0 < σstar l := lt_of_le_of_ne (hσ_nn l) (Ne.symm hσ0)
          let C : ℝ := u l * Real.log (2 * u l / (t * σstar l)) + t * (σu l - σstar l) - u l
          refine ⟨C, fun ε hε ↦ ?_⟩
          have hmem_eps := hρeps_pos ε hε.1 (by linarith [hε.2])
          have hρ_l_pos : 0 < ρeps ε l := (mem_posProbSimplex_iff.mp hmem_eps).1 l
          have hρ_eq : ρeps ε l = ε * u l := by
            simp only [ρeps, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, mul_zero, zero_add]
          have hσ_eq : ((A * Matrix.diagonal p)ᵀ *ᵥ ρeps ε) l =
              (1 - ε) * σstar l + ε * σu l := hσeps_eq ε l
          have hσ_l_pos : 0 < σeps ε l := by
            rw [hσeps_eq ε l]; nlinarith [(hσu_pos l).le, hε.1.le, hε.2]
          rw [localizationComponentRate_eq_of_pos A p ht hρ_l_pos hσ_l_pos, hg_val, hρ_eq, hσ_eq]
          have hbd := boundary_coord_log_le ht (inv_pos.mpr hm_pos) hσ_l_pos_star (hσu_pos l)
            hε.1 hε.2
          have hlog_ε_nonpos : Real.log ε ≤ 0 := Real.log_nonpos hε.1.le (by linarith [hε.2])
          have hdrop : ε * (u l * Real.log ε + C) ≤ ε * C := by
            have hle0 : u l * Real.log ε ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hm_pos).le hlog_ε_nonpos
            nlinarith [hε.1]
          exact hbd.trans hdrop
    choose C hC using hdiff_coord
    let Cl0 : ℝ := u l₀ * Real.log (2 * u l₀ / (t * σstar l₀)) + t * (σu l₀ - σstar l₀) - u l₀
    have hl0_bound : ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
        localizationComponentRate A p t (ρeps ε) l₀ - g l₀ ≤
          ε * (u l₀ * Real.log ε + Cl0) := fun ε hε ↦ by
      have hmem_eps := hρeps_pos ε hε.1 (by linarith [hε.2])
      have hρ_l_pos : 0 < ρeps ε l₀ := (mem_posProbSimplex_iff.mp hmem_eps).1 l₀
      have hρ_eq : ρeps ε l₀ = ε * u l₀ := by
        simp only [ρeps, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl₀_zero, mul_zero, zero_add]
      have hσ_eq : ((A * Matrix.diagonal p)ᵀ *ᵥ ρeps ε) l₀ =
          (1 - ε) * σstar l₀ + ε * σu l₀ := hσeps_eq ε l₀
      have hσ_l_pos : 0 < σeps ε l₀ := by
        rw [hσeps_eq ε l₀]; nlinarith [(hσu_pos l₀).le, hε.1.le, hε.2]
      have hg_val : g l₀ = t * σstar l₀ := by
        dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      rw [localizationComponentRate_eq_of_pos A p ht hρ_l_pos hσ_l_pos, hg_val, hρ_eq, hσ_eq]
      exact boundary_coord_log_le ht (inv_pos.mpr hm_pos) hσl₀_pos (hσu_pos l₀) hε.1 hε.2
    let Ctot : ℝ := Cl0 + ∑ l ∈ Finset.univ.erase l₀, C l
    let ε : ℝ := min (1 / 2) (Real.exp (-((|Ctot| + 1) / u l₀)))
    have hu0_pos : 0 < u l₀ := inv_pos.mpr hm_pos
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
    have hε_le : ε ≤ 1 / 2 := min_le_left _ _
    have hlog_ε : Real.log ε ≤ -((|Ctot| + 1) / u l₀) :=
      (Real.log_le_iff_le_exp hε_pos).mpr (min_le_right _ _)
    have hneg_sum : u l₀ * Real.log ε + Ctot < 0 := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ε hu0_pos.le
      rw [show u l₀ * -((|Ctot| + 1) / u l₀) = -(|Ctot| + 1) by field_simp [hu0_pos.ne']] at hmul
      linarith [le_abs_self Ctot]
    have hmem_eps := hρeps_pos ε hε_pos (by linarith)
    have hrate_lt : localizationRate A p t (ρeps ε) < ∑ l : Fin m, g l := by
      rw [localizationRate_eq_sum_sup hA hp ht hmem_eps, ← sub_neg, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ
          (fun l ↦ localizationComponentRate A p t (ρeps ε) l - g l) (Finset.mem_univ l₀)]
      have hrest : ∑ l ∈ Finset.univ.erase l₀,
          (localizationComponentRate A p t (ρeps ε) l - g l) ≤
          ε * ∑ l ∈ Finset.univ.erase l₀, C l := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun l _ ↦ hC l ε ⟨hε_pos, hε_le⟩
      have h0 := hl0_bound ε ⟨hε_pos, hε_le⟩
      have htot_le : (localizationComponentRate A p t (ρeps ε) l₀ - g l₀) +
          ∑ l ∈ Finset.univ.erase l₀,
            (localizationComponentRate A p t (ρeps ε) l - g l) ≤
          ε * (u l₀ * Real.log ε + Ctot) := by dsimp only [Ctot]; linarith
      exact htot_le.trans_lt (mul_neg_of_pos_of_neg hε_pos hneg_sum)
    have hext_lt : localizationExtRate A p t (ρeps ε) < localizationExtRate A p t ρstar := by
      rw [localizationExtRate_eq_ofReal_localizationRate hA hp ht hmem_eps, hρstar_ext]
      exact (ENNReal.ofReal_lt_ofReal_iff (Finset.sum_pos'
        (fun l _ ↦ hg_nn l) ⟨l₀, Finset.mem_univ l₀, by
          dsimp only [g]
          rw [ite_eq_right_iff.mpr (fun h ↦ by linarith)]
          exact mul_pos ht hσl₀_pos⟩)).mpr hrate_lt
    exact hext_lt.not_ge (hρstar_min (posProbSimplex_subset_probSimplex m hmem_eps))
  refine ⟨ρstar, hρstar_pos, fun ρ hρ ↦ ?_⟩
  have hle := hρstar_min (posProbSimplex_subset_probSimplex m hρ)
  dsimp only [IsMinOn, IsMinFilter, Set.mem_ofPred_eq] at hle ⊢
  rw [localizationExtRate_eq_ofReal_localizationRate hA hp ht hρstar_pos,
    localizationExtRate_eq_ofReal_localizationRate hA hp ht hρ] at hle
  by_cases h0 : localizationRate A p t ρ = 0
  · rw [h0, ENNReal.ofReal_zero, le_zero_iff, ENNReal.ofReal_eq_zero] at hle
    linarith [localizationRate_nonneg hA hp ht hρstar_pos]
  · have hpos : 0 < localizationRate A p t ρ :=
      lt_of_le_of_ne (localizationRate_nonneg hA hp ht hρ) (Ne.symm h0)
    exact (ENNReal.ofReal_le_ofReal_iff hpos.le).mp hle

private lemma gibbs_term_ge_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u - v ≤ u * Real.log (u / v) := by
  have hexp := Real.add_one_le_exp (Real.log (v / u))
  have hlog_neg : Real.log (v / u) = -Real.log (u / v) := by
    rw [← Real.log_inv, inv_div]
  rw [Real.exp_log (div_pos hv hu), hlog_neg] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp hu.le
  rw [mul_add, mul_one, mul_div_cancel₀ _ hu.ne'] at hmul
  linarith

private lemma gibbs_term_gt_sub_of_ne {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    u - v < u * Real.log (u / v) := by
  have hne0 : Real.log (v / u) ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h0 | h1 | hm1
    · exact (div_pos hv hu).ne' h0
    · exact hne ((div_eq_one_iff_eq hu.ne').mp h1).symm
    · linarith [div_pos hv hu]
  have hexp := Real.add_one_lt_exp hne0
  have hlog_neg : Real.log (v / u) = -Real.log (u / v) := by
    rw [← Real.log_inv, inv_div]
  rw [Real.exp_log (div_pos hv hu), hlog_neg] at hexp
  have hmul := mul_lt_mul_of_pos_left hexp hu
  rw [mul_add, mul_one, mul_div_cancel₀ _ hu.ne'] at hmul
  linarith

/-- **Time-independent minimizer for row-stochastic $A P$**: when $A$ is irreducible, $p > 0$,
and $A P$ is row-stochastic, there exists a unique interior probability vector $\boldsymbol{\rho}^*
\in \Delta_m^\circ$ satisfying $(A P)^T \boldsymbol{\rho}^* = \boldsymbol{\rho}^*$, and for
every $t > 0$ it is the unique global minimizer of `localizationRate A p t` on $\Delta_m^\circ$.
-/
theorem isMinOn_localizationRate_of_rowStochastic {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA : A.IsIrreducible) (hp : ∀ i : Fin m, 0 < p i)
    (hsto : (A * Matrix.diagonal p) ∈ Matrix.rowStochastic ℝ (Fin m)) :
    ∃! ρstar : Fin m → ℝ, ρstar ∈ posProbSimplex m ∧
      (A * Matrix.diagonal p)ᵀ *ᵥ ρstar = ρstar ∧
      ∀ t : ℝ, 0 < t →
        IsMinOn (localizationRate A p t) (posProbSimplex m) ρstar ∧
        ∀ ρ ∈ posProbSimplex m,
          localizationRate A p t ρ = localizationRate A p t ρstar → ρ = ρstar := by
  let B := A * Matrix.diagonal p
  have hB_irr : B.IsIrreducible := Matrix.isIrreducible_mul_diagonal_of_pos hA hp
  obtain ⟨ρs, ⟨hρs_pos, hρs_sum, hρsB⟩, hρs_uniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hsto hB_irr
  have hρs_mem : ρs ∈ posProbSimplex m := (mem_posProbSimplex_iff).mpr ⟨hρs_pos, hρs_sum⟩
  have hρs_eig : Bᵀ *ᵥ ρs = ρs := by rwa [Matrix.mulVec_transpose]
  have hcol_sum_one : ∀ ρ ∈ posProbSimplex m, ∑ l : Fin m, (Bᵀ *ᵥ ρ) l = 1 := by
    intro ρ hρ
    rw [mem_posProbSimplex_iff] at hρ
    calc
      ∑ l : Fin m, (Bᵀ *ᵥ ρ) l
        = ∑ l : Fin m, ∑ k : Fin m, ρ k * B k l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      _ = ∑ k : Fin m, ρ k * ∑ l : Fin m, B k l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin m, ρ k * 1 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.sum_row_of_mem_rowStochastic hsto k]
      _ = 1 := by simpa using hρ.2
  have hrate_eq : ∀ (t : ℝ), 0 < t → ∀ ρ ∈ posProbSimplex m,
      localizationRate A p t ρ =
        (∑ l : Fin m, ρ l * Real.log (ρ l / (Bᵀ *ᵥ ρ) l)) + (t - Real.log t - 1) := by
    intro t ht ρ hρ
    have hρ' := mem_posProbSimplex_iff.mp hρ
    have hσ : ∀ l : Fin m, 0 < (Bᵀ *ᵥ ρ) l := fun l ↦ colRate_pos_of_pos hA hp hρ'.1 l
    have hB_eq : A * Matrix.diagonal p = B := rfl
    rw [localizationRate_def, hB_eq]
    have hlog : ∀ l : Fin m,
        ρ l * Real.log (ρ l / (t * (Bᵀ *ᵥ ρ) l)) =
          ρ l * Real.log (ρ l / (Bᵀ *ᵥ ρ) l) - ρ l * Real.log t := fun l ↦ by
      rw [show ρ l / (t * (Bᵀ *ᵥ ρ) l) = (ρ l / (Bᵀ *ᵥ ρ) l) / t by
            field_simp [ht.ne', (hσ l).ne'],
        Real.log_div (div_pos (hρ'.1 l) (hσ l)).ne' ht.ne']
      ring
    simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hρ'.2, hcol_sum_one ρ hρ]
    ring
  have hρs_val : ∀ t : ℝ, 0 < t → localizationRate A p t ρs = t - Real.log t - 1 := by
    intro t ht
    rw [hrate_eq t ht ρs hρs_mem, hρs_eig]
    have hzero : (∑ l : Fin m, ρs l * Real.log (ρs l / ρs l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [div_self (hρs_pos l).ne', Real.log_one, mul_zero]
    rw [hzero, zero_add]
  have hmin_props : ∀ t : ℝ, 0 < t →
      IsMinOn (localizationRate A p t) (posProbSimplex m) ρs ∧
      ∀ ρ ∈ posProbSimplex m,
        localizationRate A p t ρ = localizationRate A p t ρs → ρ = ρs := by
    intro t ht
    refine ⟨fun ρ hρ ↦ ?_, fun ρ hρ heq ↦ ?_⟩
    · dsimp only [IsMinOn, IsMinFilter, Set.mem_ofPred_eq]
      rw [hrate_eq t ht ρ hρ, hρs_val t ht]
      have hρ' := mem_posProbSimplex_iff.mp hρ
      have hσ : ∀ l : Fin m, 0 < (Bᵀ *ᵥ ρ) l := fun l ↦ colRate_pos_of_pos hA hp hρ'.1 l
      have hgibbs : 0 ≤ ∑ l : Fin m, ρ l * Real.log (ρ l / (Bᵀ *ᵥ ρ) l) := by
        have hsum_le : (∑ l : Fin m, (ρ l - (Bᵀ *ᵥ ρ) l)) ≤
            ∑ l : Fin m, ρ l * Real.log (ρ l / (Bᵀ *ᵥ ρ) l) :=
          Finset.sum_le_sum fun l _ ↦ gibbs_term_ge_sub (hρ'.1 l) (hσ l)
        rw [Finset.sum_sub_distrib, hρ'.2, hcol_sum_one ρ hρ, sub_self] at hsum_le
        exact hsum_le
      linarith
    · rw [hrate_eq t ht ρ hρ, hρs_val t ht] at heq
      have hρ' := mem_posProbSimplex_iff.mp hρ
      have hσ : ∀ l : Fin m, 0 < (Bᵀ *ᵥ ρ) l := fun l ↦ colRate_pos_of_pos hA hp hρ'.1 l
      have hkl0 : (∑ l : Fin m, ρ l * Real.log (ρ l / (Bᵀ *ᵥ ρ) l)) = 0 := by linarith
      have hdiff0 : (∑ l : Fin m, (ρ l * Real.log (ρ l / (Bᵀ *ᵥ ρ) l) -
          (ρ l - (Bᵀ *ᵥ ρ) l))) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hkl0, hρ'.2, hcol_sum_one ρ hρ]
        ring
      have hterm_nn : ∀ l ∈ (Finset.univ : Finset (Fin m)),
          0 ≤ ρ l * Real.log (ρ l / (Bᵀ *ᵥ ρ) l) - (ρ l - (Bᵀ *ᵥ ρ) l) := fun l _ ↦
        sub_nonneg.mpr (gibbs_term_ge_sub (hρ'.1 l) (hσ l))
      have hall_eq : ∀ l : Fin m, ρ l = (Bᵀ *ᵥ ρ) l := fun l ↦ by
        by_contra hne
        have hgt := gibbs_term_gt_sub_of_ne (hρ'.1 l) (hσ l) hne
        have hpos_sum : 0 < ∑ j : Fin m,
            (ρ j * Real.log (ρ j / (Bᵀ *ᵥ ρ) j) - (ρ j - (Bᵀ *ᵥ ρ) j)) :=
          Finset.sum_pos' hterm_nn ⟨l, Finset.mem_univ l, sub_pos.mpr hgt⟩
        linarith
      have hρ_eig : ρ ᵥ* B = ρ := by
        rw [← Matrix.mulVec_transpose]
        exact funext fun l ↦ (hall_eq l).symm
      exact hρs_uniq ρ ⟨hρ'.1, hρ'.2, hρ_eig⟩
  refine ⟨ρs, ⟨hρs_mem, hρs_eig, hmin_props⟩, fun ρstar ⟨hmem, heig, _⟩ ↦ ?_⟩
  have hmem' := mem_posProbSimplex_iff.mp hmem
  have hvec : ρstar ᵥ* B = ρstar := by rwa [← Matrix.mulVec_transpose]
  exact hρs_uniq ρstar ⟨hmem'.1, hmem'.2, hvec⟩

private lemma hasDerivAt_localizationRate_line {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (hA : A.IsIrreducible) (hp : ∀ i : Fin m, 0 < p i) (ht : 0 < t)
    {ρstar : Fin m → ℝ} (hρstar : ρstar ∈ posProbSimplex m) {v : Fin m → ℝ}
    (hv_sum : ∑ l : Fin m, v l = 0) :
    let σstar : Fin m → ℝ := fun l ↦ ((A * Matrix.diagonal p)ᵀ *ᵥ ρstar) l
    let σv : Fin m → ℝ := fun l ↦ ((A * Matrix.diagonal p)ᵀ *ᵥ v) l
    HasDerivAt (fun s : ℝ ↦ localizationRate A p t (ρstar + s • v))
      ((∑ l : Fin m, v l * Real.log (ρstar l / σstar l)) -
        (∑ l : Fin m, (ρstar l / σstar l) * σv l) +
        t * ∑ l : Fin m, σv l) 0 := by
  intro σstar σv
  have hρstar' := mem_posProbSimplex_iff.mp hρstar
  have hσ_pos : ∀ l : Fin m, 0 < σstar l := fun l ↦ colRate_pos_of_pos hA hp hρstar'.1 l
  have hσ_lin : ∀ l (s : ℝ), ((A * Matrix.diagonal p)ᵀ *ᵥ (ρstar + s • v)) l =
      σstar l + s * σv l := fun l s ↦ by
    simp only [σstar, σv, colRate_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hterm : ∀ l : Fin m,
      HasDerivAt (fun s : ℝ ↦
        (ρstar l + s * v l) * Real.log ((ρstar l + s * v l) / (t * (σstar l + s * σv l))) +
          t * (σstar l + s * σv l))
        (v l * Real.log (ρstar l / σstar l) - (ρstar l / σstar l) * σv l +
          t * σv l + v l - Real.log t * v l) 0 := fun l ↦ by
    have hρl : HasDerivAt (fun s : ℝ ↦ ρstar l + s * v l) (v l) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v l)).const_add (ρstar l)
    have htσl : HasDerivAt (fun s : ℝ ↦ t * (σstar l + s * σv l)) (t * σv l) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (σv l)).const_add (σstar l)).const_mul t
    have hquot : HasDerivAt (fun s : ℝ ↦ (ρstar l + s * v l) / (t * (σstar l + s * σv l)))
        ((v l * (t * σstar l) - ρstar l * (t * σv l)) / (t * σstar l) ^ 2) 0 := by
      simpa only [zero_mul, add_zero] using hρl.fun_div htσl
        (by simpa only [zero_mul, add_zero] using (mul_pos ht (hσ_pos l)).ne')
    have hlog := hquot.log (by
      simpa only [zero_mul, add_zero] using (div_pos (hρstar'.1 l) (mul_pos ht (hσ_pos l))).ne')
    have hcomb := (hρl.fun_mul hlog).fun_add htσl
    simp only [zero_mul, add_zero] at hcomb
    refine hcomb.congr_deriv ?_
    have hlog_eq : Real.log (ρstar l / (t * σstar l)) =
        Real.log (ρstar l / σstar l) - Real.log t := by
      rw [show ρstar l / (t * σstar l) = (ρstar l / σstar l) / t by
            field_simp [ht.ne', (hσ_pos l).ne'],
        Real.log_div (div_pos (hρstar'.1 l) (hσ_pos l)).ne' ht.ne']
    rw [hlog_eq]
    field_simp [(hρstar'.1 l).ne', (hσ_pos l).ne', ht.ne']
    ring
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hterm l).sub_const (1 : ℝ)
  have hrate_fun : (fun s : ℝ ↦ localizationRate A p t (ρstar + s • v)) =
      fun s : ℝ ↦ (∑ l : Fin m, ((ρstar l + s * v l) *
        Real.log ((ρstar l + s * v l) / (t * (σstar l + s * σv l))) +
        t * (σstar l + s * σv l))) - 1 := by
    ext s; rw [localizationRate_def]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hσ_lin l s]; rfl
  rw [← hrate_fun] at hsum
  refine hsum.congr_deriv ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero,
    add_zero, sub_zero]

/-- **Time-dependent minimizer characterization**: if an interior point $\boldsymbol{\rho}^* \in
\Delta_m^\circ$ minimizes `localizationRate A p t` simultaneously at two distinct positive times
$t_1 \ne t_2$, then all rows of $A \mathrm{diag}(p)$ have equal sum. -/
theorem eq_rowSum_of_common_isMinOn_localizationRate {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ} {t₁ t₂ : ℝ} {ρstar : Fin m → ℝ}
    (hA : A.IsIrreducible) (hp : ∀ i : Fin m, 0 < p i) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hne : t₁ ≠ t₂) (hρstar : ρstar ∈ posProbSimplex m)
    (hmin₁ : IsMinOn (localizationRate A p t₁) (posProbSimplex m) ρstar)
    (hmin₂ : IsMinOn (localizationRate A p t₂) (posProbSimplex m) ρstar) :
    ∀ k j : Fin m,
      ∑ l : Fin m, (A * Matrix.diagonal p) k l = ∑ l : Fin m, (A * Matrix.diagonal p) j l := by
  intro k j
  by_cases hkj : k = j
  · subst hkj; rfl
  let v : Fin m → ℝ := fun l ↦ (if l = k then 1 else 0) - (if l = j then 1 else 0)
  have hv_sum : ∑ l : Fin m, v l = 0 := by simp [v, Finset.sum_sub_distrib]
  have hρstar' := mem_posProbSimplex_iff.mp hρstar
  let δ : ℝ := min (ρstar k) (ρstar j)
  have hδ : 0 < δ := lt_min (hρstar'.1 k) (hρstar'.1 j)
  have hmem_Ioo : ∀ s ∈ Set.Ioo (-δ) δ, ρstar + s • v ∈ posProbSimplex m := fun s hs ↦ by
    rw [mem_posProbSimplex_iff]
    refine ⟨fun l ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
      by_cases hlk : l = k
      · subst hlk
        simp only [↓reduceIte, hkj, sub_zero, mul_one]
        linarith [hs.1, min_le_left (ρstar l) (ρstar j)]
      · by_cases hlj : l = j
        · subst hlj
          simp only [hlk, ↓reduceIte, zero_sub, mul_neg, mul_one]
          linarith [hs.2, min_le_right (ρstar k) (ρstar l)]
        · simp only [hlk, hlj, ↓reduceIte, sub_self, mul_zero, add_zero]
          exact hρstar'.1 l
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hρstar'.2, hv_sum, mul_zero, add_zero]
  have hlocal : ∀ {t : ℝ}, IsMinOn (localizationRate A p t) (posProbSimplex m) ρstar →
      IsLocalMin (fun s : ℝ ↦ localizationRate A p t (ρstar + s • v)) 0 := fun {t} hmin ↦ by
    refine Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun s hs ↦ ?_
    have hle : localizationRate A p t ρstar ≤ localizationRate A p t (ρstar + s • v) :=
      hmin (hmem_Ioo s hs)
    simpa only [zero_smul, add_zero] using hle
  have hzero₁ := (hlocal hmin₁).hasDerivAt_eq_zero
    (hasDerivAt_localizationRate_line hA hp ht₁ hρstar hv_sum)
  have hzero₂ := (hlocal hmin₂).hasDerivAt_eq_zero
    (hasDerivAt_localizationRate_line hA hp ht₂ hρstar hv_sum)
  have hS0 : (t₂ - t₁) * ∑ l : Fin m, ((A * Matrix.diagonal p)ᵀ *ᵥ v) l = 0 := by
    rw [sub_mul]; linarith [hzero₁, hzero₂]
  have hsum_σv : (∑ l : Fin m, ((A * Matrix.diagonal p)ᵀ *ᵥ v) l) = 0 :=
    (mul_eq_zero.mp hS0).resolve_left (sub_ne_zero.mpr hne.symm)
  have hrow_diff : (∑ l : Fin m, ((A * Matrix.diagonal p)ᵀ *ᵥ v) l) =
      (∑ l : Fin m, (A * Matrix.diagonal p) k l) -
        ∑ l : Fin m, (A * Matrix.diagonal p) j l := by
    have hcoord : ∀ l : Fin m, ((A * Matrix.diagonal p)ᵀ *ᵥ v) l =
        (A * Matrix.diagonal p) k l - (A * Matrix.diagonal p) j l := fun l ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v, mul_sub, mul_ite,
        mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hcoord, Finset.sum_sub_distrib]
  linarith [hsum_σv, hrow_diff]

/-- Concrete subcritical $m = 2$ example ($A = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 2
\end{smallmatrix}\bigr)$, $p = (1/2, 1/2)$) whose row sums of $A \mathrm{diag}(p)$ differ
($1 \ne 3/2$), showing no $\boldsymbol{\rho}^* \in \Delta_2^\circ$ minimizes
`localizationRate A p` simultaneously at $t_1 = 1/4$ and $t_2 = 1/2$. -/
theorem localizationRate_min_time_dependent_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 2]]
    let p : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    A.IsSymm ∧ A.IsIrreducible ∧ (∀ i j : Fin 2, 0 ≤ A i j) ∧
      (∀ i : Fin 2, 0 < p i) ∧ ∑ i : Fin 2, p i = 1 ∧
      (1 / 4 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) ∧
      (∑ l : Fin 2, (A * Matrix.diagonal p) 0 l = 1) ∧
      (∑ l : Fin 2, (A * Matrix.diagonal p) 1 l = 3 / 2) ∧
      ¬ ∃ ρstar ∈ posProbSimplex 2,
        IsMinOn (localizationRate A p (1 / 4)) (posProbSimplex 2) ρstar ∧
        IsMinOn (localizationRate A p (1 / 2)) (posProbSimplex 2) ρstar := by
  intro A p
  have hAs : A.IsSymm := by
    ext i j; rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;> norm_num [A]
  have hA_pos : ∀ i j : Fin 2, 0 < A i j := fun i j ↦ by
    rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;> norm_num [A]
  have hA_nn : ∀ i j : Fin 2, 0 ≤ A i j := fun i j ↦ (hA_pos i j).le
  have hAi : A.IsIrreducible :=
    (Matrix.isIrreducible_iff_forall_hasAccess hA_nn).mpr fun i j ↦
      ⟨1, le_rfl, by simpa using hA_pos i j⟩
  have hp_pos : ∀ i : Fin 2, 0 < p i := Fin.forall_fin_two.mpr ⟨by norm_num [p], by norm_num [p]⟩
  have hp_sum : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  let B := A * Matrix.diagonal p
  have hB_irr : B.IsIrreducible := Matrix.isIrreducible_mul_diagonal_of_pos hAi hp_pos
  have hB_pos_root : 0 < Matrix.perronRoot B := Matrix.perronRoot_pos_of_isIrreducible hB_irr
  have hrow0 : ∑ l : Fin 2, B 0 l = 1 := by
    rw [Fin.sum_univ_two]; dsimp only [B]; simp only [Matrix.mul_diagonal]; norm_num [A, p]
  have hrow1 : ∑ l : Fin 2, B 1 l = 3 / 2 := by
    rw [Fin.sum_univ_two]; dsimp only [B]; simp only [Matrix.mul_diagonal]; norm_num [A, p]
  have hrow_lt : ∀ i : Fin 2, ∑ j : Fin 2, (B ^ 1) i j < 2 := by
    simpa only [pow_one] using Fin.forall_fin_two.mpr ⟨by linarith [hrow0], by linarith [hrow1]⟩
  have hperron_lt : Matrix.perronRoot B < 2 := by
    simpa only [pow_one] using
      Matrix.perronRoot_lt_of_pow_rowSum_lt hB_irr.nonneg one_pos hrow_lt
  have hhalf_lt : (1 / 2 : ℝ) < criticalGelationTime A p := by
    rw [criticalGelationTime_def, one_div]
    exact (inv_lt_inv₀ (by norm_num) hB_pos_root).mpr hperron_lt
  have ht1 : (1 / 4 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) := ⟨by norm_num, by linarith⟩
  have ht2 : (1 / 2 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) := ⟨by norm_num, hhalf_lt⟩
  have hno_common : ¬ ∃ ρstar ∈ posProbSimplex 2,
      IsMinOn (localizationRate A p (1 / 4)) (posProbSimplex 2) ρstar ∧
      IsMinOn (localizationRate A p (1 / 2)) (posProbSimplex 2) ρstar := by
    rintro ⟨ρstar, hρstar, hmin₁, hmin₂⟩
    have heq := eq_rowSum_of_common_isMinOn_localizationRate hAi hp_pos
      (by norm_num) (by norm_num) (by norm_num) hρstar hmin₁ hmin₂ 0 1
    linarith [hrow0, hrow1]
  exact ⟨hAs, hAi, hA_nn, hp_pos, hp_sum, ht1, ht2, hrow0, hrow1, hno_common⟩

end VariationalMinima

end Papers.arxiv_2401_12844
