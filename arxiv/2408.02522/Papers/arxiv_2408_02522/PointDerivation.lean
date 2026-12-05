/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Deterding, "Approximate Taylor
   theorem for analytic Lipschitz functions", arXiv:2408.02522,
   https://arxiv.org/abs/2408.02522, DOI: https://doi.org/10.1007/s00365-026-09752-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02522.AnalyticLittleHolder

import PaperLib.Analysis.Holder.DeLeeuw
import PaperLib.Analysis.Complex.VitushkinApprox
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Topology.MetricSpace.Holder

/-!
# Bounded Point Derivation Functionals and Taylor Remainders

Vitushkin approximation, continuous point derivation functionals, and Taylor remainders on
`AnalyticLittleHolder U α`:

1. **Vitushkin approximation in `AnalyticLittleHolder`**: any `f : AnalyticLittleHolder U α`
   on a nonempty open set `U` (`0 < α < 1`) is approximated in the `Lip_α(U)` norm by restrictions
   of global little `α`-Hölder functions holomorphic on open neighborhoods of `U ∪ {p}`.
2. **Continuous point derivation functionals and Taylor remainders**: `pointDerivCLM`
   extends `j`-th order differentiation at `x ∈ frontier U` from neighborhood-holomorphic
   functions to all of `AnalyticLittleHolder U α` as a bounded `ℂ`-linear functional,
   evaluates at `0` via `f.evalClosure` (`pointDerivCLM_zero_eq_evalClosure`), vanishes on
   `1` for `1 ≤ j` (`pointDerivCLM_one_eq_zero`), annihilates `(z - x)^m * h` for
   `j < m` (`pointDerivCLM_subPow_mul_eq_zero`), and defines the Taylor remainder
   `AnalyticLittleHolder.taylorRemainder`.

## Main declarations

* `AnalyticLittleHolder.ofLittleHolder`: restriction of a global little `α`-Hölder map
  holomorphic on `U` to `AnalyticLittleHolder U α`, with `ofLittleHolder_apply` and
  `ofLittleHolder_evalClosure`.
* `AnalyticLittleHolder.exists_holomorphic_nhds_approx`: Vitushkin approximation of
  elements of `AnalyticLittleHolder U α` by functions holomorphic near `U ∪ {p}`.
* `pointDerivCLM`, `pointDerivCLM_eq_iteratedDeriv`,
  `pointDerivCLM_zero_eq_evalClosure`, `pointDerivCLM_one_eq_zero`,
  `pointDerivCLM_subPow`, `pointDerivCLM_subPow_mul_eq_zero_of_vanish`,
  `pointDerivCLM_subPow_mul_eq_zero`: bounded `ℂ`-linear point derivation functional.
* `AnalyticLittleHolder.subPow`, `AnalyticLittleHolder.taylorRemainder`,
  `AnalyticLittleHolder.taylorRemainder_evalClosure`,
  `pointDerivCLM_taylorRemainder_eq_zero`, `exists_norm_taylorRemainder_le`:
  monomial `(z - x)^m` and Taylor remainder `R_x^t f` inside `AnalyticLittleHolder U α`.

## Source correspondence

* `main.tex` (`Section 2`, lines 173–189; `Section 4`, lines
  465–498): `pointDerivCLM`, `AnalyticLittleHolder.taylorRemainder`,
  `pointDerivCLM_taylorRemainder_eq_zero`, `exists_norm_taylorRemainder_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Nat BoundedContinuousFunction

namespace Papers.arxiv_2408_02522

/-! ### 1. Restriction and Vitushkin approximation in `AnalyticLittleHolder` -/

section Approx

/-- Continuous `ℝ`-linear restriction of a global bounded `α`-Hölder function to `U ⊆ ℂ`. -/
private def restrictHolder (α : ℝ≥0) (U : Set ℂ) :
    TauCeti.HolderSpace α ℂ ℂ →L[ℝ] TauCeti.HolderSpace α U ℂ :=
  TauCeti.HolderSpace.compLipschitzL Subtype.val (LipschitzWith.subtype_val U)

private lemma restrictHolder_apply {α : ℝ≥0} {U : Set ℂ} (G : TauCeti.HolderSpace α ℂ ℂ)
    (z : U) : restrictHolder α U G z = G z.1 :=
  TauCeti.HolderSpace.compLipschitzL_apply (LipschitzWith.subtype_val U) G z

private lemma norm_restrictHolder_le {α : ℝ≥0} {U : Set ℂ} (G : TauCeti.HolderSpace α ℂ ℂ) :
    ‖restrictHolder α U G‖ ≤ ‖G‖ := by
  have h := (restrictHolder α U).le_opNorm G
  have h1 : ‖restrictHolder α U‖ ≤ 1 :=
    TauCeti.HolderSpace.norm_compLipschitzL_le_one (LipschitzWith.subtype_val U)
  exact h.trans (mul_le_of_le_one_left (norm_nonneg G) h1)

private lemma restrictHolder_mem_littleHolder {α : ℝ≥0} {U : Set ℂ}
    {G : TauCeti.HolderSpace α ℂ ℂ} (hG : G ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ) :
    restrictHolder α U G ∈ TauCeti.HolderSpace.littleHolder α U ℂ :=
  TauCeti.HolderSpace.compLipschitzL_mem_littleHolder (LipschitzWith.subtype_val U) hG

/-- Restriction of a global `G ∈ littleHolder α ℂ ℂ` holomorphic on `U` to
`AnalyticLittleHolder U α`. -/
def AnalyticLittleHolder.ofLittleHolder {α : ℝ≥0} (U : Set ℂ) (G : TauCeti.HolderSpace α ℂ ℂ)
    (hG : G ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ)
    (hdiff : DifferentiableOn ℂ (G : ℂ → ℂ) U) : AnalyticLittleHolder U α :=
  ⟨restrictHolder α U G, restrictHolder_mem_littleHolder hG,
    hdiff.congr fun z hz ↦ by simp [dite_eq_left hz, restrictHolder_apply]⟩

@[simp]
theorem AnalyticLittleHolder.ofLittleHolder_apply {α : ℝ≥0} {U : Set ℂ}
    (G : TauCeti.HolderSpace α ℂ ℂ) (hG : G ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ)
    (hdiff : DifferentiableOn ℂ (G : ℂ → ℂ) U) (z : U) :
    AnalyticLittleHolder.ofLittleHolder U G hG hdiff z = G z.1 := by
  change restrictHolder α U G z = G z.1
  exact restrictHolder_apply G z

@[simp]
theorem AnalyticLittleHolder.ofLittleHolder_evalClosure {α : ℝ≥0} {U : Set ℂ} (hα0 : 0 < α)
    (G : TauCeti.HolderSpace α ℂ ℂ) (hG : G ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ)
    (hdiff : DifferentiableOn ℂ (G : ℂ → ℂ) U) {z : ℂ} (hz : z ∈ closure U) :
    (AnalyticLittleHolder.ofLittleHolder U G hG hdiff).evalClosure hα0 z = G z := by
  let f := AnalyticLittleHolder.ofLittleHolder U G hG hdiff
  let Gcl : TauCeti.HolderSpace α (closure U) ℂ :=
    TauCeti.HolderSpace.compLipschitzL Subtype.val (LipschitzWith.subtype_val (closure U)) G
  have hGcl : ∀ {w : ℂ} (hw : w ∈ U),
      Gcl ⟨w, subset_closure hw⟩ = f ⟨w, hw⟩ := fun {w} hw ↦ by
    change Gcl ⟨w, subset_closure hw⟩ = (restrictHolder α U G) ⟨w, hw⟩
    rw [TauCeti.HolderSpace.compLipschitzL_apply (LipschitzWith.subtype_val (closure U)) G
      ⟨w, subset_closure hw⟩, restrictHolder_apply]
  rw [f.evalClosure_eq_of_eqOn hα0 hGcl hz]
  exact TauCeti.HolderSpace.compLipschitzL_apply (LipschitzWith.subtype_val (closure U)) G ⟨z, hz⟩

/-- Every `f : AnalyticLittleHolder U α` on a nonempty open set `U` (`0 < α < 1`) can be
approximated arbitrarily closely in `TauCeti.HolderSpace α U ℂ` by the restriction of a function
`G ∈ littleHolder α ℂ ℂ` holomorphic on an open neighborhood of `U ∪ {p}`. -/
theorem AnalyticLittleHolder.exists_holomorphic_nhds_approx {U : Set ℂ} (hUop : IsOpen U)
    (hUne : U.Nonempty) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (f : AnalyticLittleHolder U α) (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : TauCeti.HolderSpace α ℂ ℂ) (V : Set ℂ),
      G ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧
      IsOpen V ∧ U ∪ {p} ⊆ V ∧ DifferentiableOn ℂ (G : ℂ → ℂ) V ∧
      ‖f.toHolder - TauCeti.HolderSpace.compLipschitzL Subtype.val
        (LipschitzWith.subtype_val U) G‖ < ε := by
  obtain ⟨F₀, hF₀_mem, hF₀_diff, hF₀_eq⟩ :=
    f.exists_littleHolder_global_extension hUne hα0 hα1
  obtain ⟨G, hG_mem, ⟨V, hV, hUV, hG_diff⟩, hFG⟩ :=
    Complex.exists_littleHolder_differentiableOn_nhds_union_singleton hα0 hα1 hUop
      hF₀_mem hF₀_diff p hε
  refine ⟨G, V, hG_mem, hV, hUV, hG_diff, ?_⟩
  have hres : restrictHolder α U F₀ = f.toHolder := by
    ext z
    rw [restrictHolder_apply, hF₀_eq z.1 (subset_closure z.2),
      AnalyticLittleHolder.evalClosure_of_mem_U f hα0 z.2]
  change ‖f.toHolder - restrictHolder α U G‖ < ε
  rw [← hres, ← map_sub]
  exact (norm_restrictHolder_le (F₀ - G)).trans_lt hFG

end Approx

/-! ### 2. Continuous point derivation functionals and Taylor remainders -/

section PointDerivCLM

private lemma exists_pointDeriv_bound {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hj : AdmitsBoundedPointDerivationAt U α x j) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (g : TauCeti.HolderSpace α U ℂ) (V : Set ℂ) (G : ℂ → ℂ),
        g ∈ TauCeti.HolderSpace.littleHolder α U ℂ →
        IsOpen V → U ∪ {x} ⊆ V → DifferentiableOn ℂ G V → (∀ z : U, G z.1 = g z) →
        ‖iteratedDeriv j G x‖ ≤ C₀ * ‖g‖ := by
  obtain ⟨C, hC⟩ := admitsBoundedPointDerivationAt_iff.1 hj
  refine ⟨max C 0 + 1, by positivity, fun g V G hg hV hUV hGV hGg ↦ ?_⟩
  exact (hC g V G hg hV hUV hGV hGg).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) (norm_nonneg g))

private lemma exists_pointDeriv_limit {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (_hx : x ∈ frontier U) (hj : AdmitsBoundedPointDerivationAt U α x j)
    (f : AnalyticLittleHolder U α) :
    ∃ L : ℂ,
      (∀ (V : Set ℂ) (G : ℂ → ℂ), IsOpen V → U ∪ {x} ⊆ V → DifferentiableOn ℂ G V →
        (∀ z : U, G z.1 = f z) → L = iteratedDeriv j G x) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ (G : TauCeti.HolderSpace α ℂ ℂ) (V : Set ℂ),
        G ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧ IsOpen V ∧ U ∪ {x} ⊆ V ∧
        DifferentiableOn ℂ (G : ℂ → ℂ) V ∧
        ‖f.toHolder - restrictHolder α U G‖ < ε ∧ ‖iteratedDeriv j (G : ℂ → ℂ) x - L‖ < ε) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pointDeriv_bound hj
  have hseq_ex : ∀ n : ℕ, ∃ (G : TauCeti.HolderSpace α ℂ ℂ) (V : Set ℂ),
      G ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧ IsOpen V ∧ U ∪ {x} ⊆ V ∧
      DifferentiableOn ℂ (G : ℂ → ℂ) V ∧
      ‖f.toHolder - restrictHolder α U G‖ < 1 / ((n : ℝ) + 1) := fun n ↦
    f.exists_holomorphic_nhds_approx hUop hUne hα0 hα1 x (by positivity)
  choose Gseq Vseq hG_mem hV_op hUV_seq hG_diff hdist using hseq_ex
  let seq : ℕ → ℂ := fun n ↦ iteratedDeriv j (Gseq n : ℂ → ℂ) x
  have hdiff_bound : ∀ m n : ℕ,
      ‖seq m - seq n‖ ≤ C₀ * (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := fun m n ↦ by
    have hsub_deriv : iteratedDeriv j ((Gseq m : ℂ → ℂ) - (Gseq n : ℂ → ℂ)) x =
        seq m - seq n := by
      have hmA : ContDiffAt ℂ j (Gseq m : ℂ → ℂ) x :=
        ((hG_diff m).analyticOnNhd (hV_op m) x (hUV_seq m (Or.inr rfl))).contDiffAt
      have hnA : ContDiffAt ℂ j (Gseq n : ℂ → ℂ) x :=
        ((hG_diff n).analyticOnNhd (hV_op n) x (hUV_seq n (Or.inr rfl))).contDiffAt
      exact iteratedDeriv_sub hmA hnA
    rw [← hsub_deriv]
    have hVmn : IsOpen (Vseq m ∩ Vseq n) := (hV_op m).inter (hV_op n)
    have hUVmn : U ∪ {x} ⊆ Vseq m ∩ Vseq n := subset_inter (hUV_seq m) (hUV_seq n)
    have hGmn_diff : DifferentiableOn ℂ (fun z ↦ Gseq m z - Gseq n z) (Vseq m ∩ Vseq n) :=
      ((hG_diff m).mono inter_subset_left).sub ((hG_diff n).mono inter_subset_right)
    have hgmn_mem : restrictHolder α U (Gseq m - Gseq n) ∈
        TauCeti.HolderSpace.littleHolder α U ℂ :=
      restrictHolder_mem_littleHolder
        ((TauCeti.HolderSpace.littleHolder α ℂ ℂ).sub_mem (hG_mem m) (hG_mem n))
    have hle := hC₀ (restrictHolder α U (Gseq m - Gseq n)) (Vseq m ∩ Vseq n)
      (fun z ↦ Gseq m z - Gseq n z) hgmn_mem hVmn hUVmn hGmn_diff fun z ↦ by
        rw [map_sub, TauCeti.HolderSpace.sub_apply, restrictHolder_apply, restrictHolder_apply]
    have hnorm_sub : ‖restrictHolder α U (Gseq m - Gseq n)‖ ≤
        1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
      rw [map_sub]
      calc ‖restrictHolder α U (Gseq m) - restrictHolder α U (Gseq n)‖
          = ‖(f.toHolder - restrictHolder α U (Gseq n)) -
              (f.toHolder - restrictHolder α U (Gseq m))‖ := by congr 1; abel
        _ ≤ ‖f.toHolder - restrictHolder α U (Gseq n)‖ +
              ‖f.toHolder - restrictHolder α U (Gseq m)‖ := norm_sub_le _ _
        _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_le_add (hdist n).le (hdist m).le
        _ = 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_comm _ _
    exact hle.trans (mul_le_mul_of_nonneg_left hnorm_sub hC₀_pos.le)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / (2 * C₀))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hm1 : 1 / ((m : ℝ) + 1) < ε / (2 * C₀) :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hm 1)).trans_lt hN
    have hn1 : 1 / ((n : ℝ) + 1) < ε / (2 * C₀) :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
    calc ‖seq m - seq n‖ ≤ C₀ * (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := hdiff_bound m n
      _ < C₀ * (ε / (2 * C₀) + ε / (2 * C₀)) := by gcongr
      _ = ε := by field_simp [hC₀_pos.ne']; ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, fun V G hV hUV hGV hGf ↦ ?_, fun {ε} hε ↦ ?_⟩
  · have hbound_n : ∀ n : ℕ, ‖seq n - iteratedDeriv j G x‖ ≤ C₀ * (1 / ((n : ℝ) + 1)) := by
      intro n
      have hsub_deriv : iteratedDeriv j ((Gseq n : ℂ → ℂ) - G) x =
          seq n - iteratedDeriv j G x := by
        have hnA : ContDiffAt ℂ j (Gseq n : ℂ → ℂ) x :=
          ((hG_diff n).analyticOnNhd (hV_op n) x (hUV_seq n (Or.inr rfl))).contDiffAt
        have hGA : ContDiffAt ℂ j G x :=
          (hGV.analyticOnNhd hV x (hUV (Or.inr rfl))).contDiffAt
        exact iteratedDeriv_sub hnA hGA
      rw [← hsub_deriv]
      have hV' : IsOpen (Vseq n ∩ V) := (hV_op n).inter hV
      have hUV' : U ∪ {x} ⊆ Vseq n ∩ V := subset_inter (hUV_seq n) hUV
      have hG'_diff : DifferentiableOn ℂ (fun z ↦ Gseq n z - G z) (Vseq n ∩ V) :=
        ((hG_diff n).mono inter_subset_left).sub (hGV.mono inter_subset_right)
      have hg_mem : restrictHolder α U (Gseq n) - f.toHolder ∈
          TauCeti.HolderSpace.littleHolder α U ℂ :=
        (TauCeti.HolderSpace.littleHolder α U ℂ).sub_mem
          (restrictHolder_mem_littleHolder (hG_mem n)) f.mem_littleHolder
      have hle := hC₀ (restrictHolder α U (Gseq n) - f.toHolder) (Vseq n ∩ V)
        (fun z ↦ Gseq n z - G z) hg_mem hV' hUV' hG'_diff fun z ↦ by
          rw [TauCeti.HolderSpace.sub_apply, restrictHolder_apply, hGf z,
            AnalyticLittleHolder.coe_toHolder]
      rw [norm_sub_rev] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (hdist n).le hC₀_pos.le)
    have hlim0 : Tendsto (fun n : ℕ ↦ ‖seq n - iteratedDeriv j G x‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := C₀)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbound_n)
    have hlim1 : Tendsto (fun n : ℕ ↦ ‖seq n - iteratedDeriv j G x‖) atTop
        (𝓝 ‖L - iteratedDeriv j G x‖) :=
      (hL.sub tendsto_const_nhds).norm
    exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique hlim1 hlim0))
  · obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (by positivity : 0 < min ε (ε / (2 * C₀)))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hL (ε / 2) (half_pos hε)
    let n := max N₁ N₂
    refine ⟨Gseq n, Vseq n, hG_mem n, hV_op n, hUV_seq n, hG_diff n, ?_, ?_⟩
    · refine (hdist n).trans (lt_of_le_of_lt ?_ (hN₁.trans_le (min_le_left _ _)))
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_left N₁ N₂) 1)
    · have h1 : ‖seq n - L‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₂ n (le_max_right N₁ N₂)
      exact h1.trans (half_lt_self hε)

private noncomputable def pointDerivVal {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (hj : AdmitsBoundedPointDerivationAt U α x j)
    (f : AnalyticLittleHolder U α) : ℂ :=
  Classical.choose (exists_pointDeriv_limit hUop hUne hα0 hα1 hx hj f)

private lemma pointDerivVal_eq_iteratedDeriv {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (hj : AdmitsBoundedPointDerivationAt U α x j)
    (f : AnalyticLittleHolder U α) {V : Set ℂ} {G : ℂ → ℂ} (hV : IsOpen V)
    (hUV : U ∪ {x} ⊆ V) (hGV : DifferentiableOn ℂ G V) (hGf : ∀ z : U, G z.1 = f z) :
    pointDerivVal hUop hUne hα0 hα1 hx hj f = iteratedDeriv j G x :=
  (Classical.choose_spec (exists_pointDeriv_limit hUop hUne hα0 hα1 hx hj f)).1
    V G hV hUV hGV hGf

private lemma pointDerivVal_approx {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (hj : AdmitsBoundedPointDerivationAt U α x j)
    (f : AnalyticLittleHolder U α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : TauCeti.HolderSpace α ℂ ℂ) (V : Set ℂ),
      G ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧ IsOpen V ∧ U ∪ {x} ⊆ V ∧
      DifferentiableOn ℂ (G : ℂ → ℂ) V ∧
      ‖f.toHolder - restrictHolder α U G‖ < ε ∧
      ‖iteratedDeriv j (G : ℂ → ℂ) x - pointDerivVal hUop hUne hα0 hα1 hx hj f‖ < ε :=
  (Classical.choose_spec (exists_pointDeriv_limit hUop hUne hα0 hα1 hx hj f)).2 hε

private lemma pointDerivVal_norm_le {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (hj : AdmitsBoundedPointDerivationAt U α x j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f : AnalyticLittleHolder U α,
      ‖pointDerivVal hUop hUne hα0 hα1 hx hj f‖ ≤ C₀ * ‖f‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pointDeriv_bound hj
  refine ⟨C₀, hC₀_pos.le, fun f ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  let η : ℝ := ε / (C₀ + 1)
  have hη : 0 < η := by positivity
  obtain ⟨G, V, hG_mem, hV, hUV, hG_diff, hdist, hval⟩ :=
    pointDerivVal_approx hUop hUne hα0 hα1 hx hj f hη
  have hG_bound := hC₀ (restrictHolder α U G) V (G : ℂ → ℂ) (restrictHolder_mem_littleHolder hG_mem)
    hV hUV hG_diff fun z ↦ (restrictHolder_apply G z).symm
  have hres_bound : ‖restrictHolder α U G‖ < ‖f‖ + η := by
    calc ‖restrictHolder α U G‖ = ‖f.toHolder - (f.toHolder - restrictHolder α U G)‖ := by
          congr 1; abel
      _ ≤ ‖f.toHolder‖ + ‖f.toHolder - restrictHolder α U G‖ := norm_sub_le _ _
      _ < ‖f‖ + η := add_lt_add_of_le_of_lt (le_of_eq (AnalyticLittleHolder.norm_def f).symm) hdist
  calc ‖pointDerivVal hUop hUne hα0 hα1 hx hj f‖
      ≤ ‖pointDerivVal hUop hUne hα0 hα1 hx hj f - iteratedDeriv j (G : ℂ → ℂ) x‖ +
          ‖iteratedDeriv j (G : ℂ → ℂ) x‖ := by
        simpa [sub_add_cancel] using norm_add_le
          (pointDerivVal hUop hUne hα0 hα1 hx hj f - iteratedDeriv j (G : ℂ → ℂ) x)
          (iteratedDeriv j (G : ℂ → ℂ) x)
    _ < η + C₀ * (‖f‖ + η) := by
        rw [norm_sub_rev]
        exact add_lt_add hval (hG_bound.trans_lt (mul_lt_mul_of_pos_left hres_bound hC₀_pos))
    _ = C₀ * ‖f‖ + (C₀ + 1) * η := by ring
    _ = C₀ * ‖f‖ + ε := by dsimp only [η]; field_simp [show C₀ + 1 ≠ 0 by positivity]

private lemma pointDerivVal_add {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (hj : AdmitsBoundedPointDerivationAt U α x j)
    (f g : AnalyticLittleHolder U α) :
    pointDerivVal hUop hUne hα0 hα1 hx hj (f + g) =
      pointDerivVal hUop hUne hα0 hα1 hx hj f + pointDerivVal hUop hUne hα0 hα1 hx hj g := by
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pointDeriv_bound hj
  let η : ℝ := ε / (3 * C₀ + 4)
  have hη : 0 < η := by positivity
  obtain ⟨Gf, Vf, hGf_mem, hVf, hUVf, hGf_diff, hdf, hvf⟩ :=
    pointDerivVal_approx hUop hUne hα0 hα1 hx hj f hη
  obtain ⟨Gg, Vg, hGg_mem, hVg, hUVg, hGg_diff, hdg, hvg⟩ :=
    pointDerivVal_approx hUop hUne hα0 hα1 hx hj g hη
  obtain ⟨Gfg, Vfg, hGfg_mem, hVfg, hUVfg, hGfg_diff, hdfg, hvfg⟩ :=
    pointDerivVal_approx hUop hUne hα0 hα1 hx hj (f + g) hη
  have hsum_deriv : iteratedDeriv j (fun z ↦ (Gfg z : ℂ) - (Gf z + Gg z)) x =
      iteratedDeriv j (Gfg : ℂ → ℂ) x -
        (iteratedDeriv j (Gf : ℂ → ℂ) x + iteratedDeriv j (Gg : ℂ → ℂ) x) := by
    have hAf : ContDiffAt ℂ j (Gf : ℂ → ℂ) x :=
      (hGf_diff.analyticOnNhd hVf x (hUVf (Or.inr rfl))).contDiffAt
    have hAg : ContDiffAt ℂ j (Gg : ℂ → ℂ) x :=
      (hGg_diff.analyticOnNhd hVg x (hUVg (Or.inr rfl))).contDiffAt
    have hAfg : ContDiffAt ℂ j (Gfg : ℂ → ℂ) x :=
      (hGfg_diff.analyticOnNhd hVfg x (hUVfg (Or.inr rfl))).contDiffAt
    rw [iteratedDeriv_fun_sub hAfg (hAf.add hAg), iteratedDeriv_fun_add hAf hAg]
  have hVint : IsOpen (Vfg ∩ (Vf ∩ Vg)) := hVfg.inter (hVf.inter hVg)
  have hUVint : U ∪ {x} ⊆ Vfg ∩ (Vf ∩ Vg) := subset_inter hUVfg (subset_inter hUVf hUVg)
  have hGint_diff : DifferentiableOn ℂ (fun z ↦ (Gfg z : ℂ) - (Gf z + Gg z))
      (Vfg ∩ (Vf ∩ Vg)) :=
    (hGfg_diff.mono inter_subset_left).sub
      (((hGf_diff.mono inter_subset_left).add
        (hGg_diff.mono inter_subset_right)).mono inter_subset_right)
  have hg_mem : restrictHolder α U (Gfg - (Gf + Gg)) ∈
      TauCeti.HolderSpace.littleHolder α U ℂ :=
    restrictHolder_mem_littleHolder ((TauCeti.HolderSpace.littleHolder α ℂ ℂ).sub_mem
      hGfg_mem ((TauCeti.HolderSpace.littleHolder α ℂ ℂ).add_mem hGf_mem hGg_mem))
  have hder_bound := hC₀ (restrictHolder α U (Gfg - (Gf + Gg))) (Vfg ∩ (Vf ∩ Vg))
    (fun z ↦ (Gfg z : ℂ) - (Gf z + Gg z)) hg_mem hVint hUVint hGint_diff fun z ↦ by
      rw [map_sub, map_add, TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.add_apply,
        restrictHolder_apply, restrictHolder_apply, restrictHolder_apply]
  rw [hsum_deriv] at hder_bound
  have hnorm_res : ‖restrictHolder α U (Gfg - (Gf + Gg))‖ < 3 * η := by
    rw [map_sub, map_add]
    have hsplit : restrictHolder α U Gfg - (restrictHolder α U Gf + restrictHolder α U Gg) =
        ((f.toHolder - restrictHolder α U Gf) + (g.toHolder - restrictHolder α U Gg)) -
          ((f + g).toHolder - restrictHolder α U Gfg) := by
      rw [AnalyticLittleHolder.toHolder_add]; abel
    rw [hsplit]
    calc ‖((f.toHolder - restrictHolder α U Gf) + (g.toHolder - restrictHolder α U Gg)) -
          ((f + g).toHolder - restrictHolder α U Gfg)‖
        ≤ (‖f.toHolder - restrictHolder α U Gf‖ + ‖g.toHolder - restrictHolder α U Gg‖) +
            ‖(f + g).toHolder - restrictHolder α U Gfg‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < (η + η) + η := add_lt_add (add_lt_add hdf hdg) hdfg
      _ = 3 * η := by ring
  have hmid : ‖iteratedDeriv j (Gfg : ℂ → ℂ) x -
      (iteratedDeriv j (Gf : ℂ → ℂ) x + iteratedDeriv j (Gg : ℂ → ℂ) x)‖ < C₀ * (3 * η) :=
    hder_bound.trans_lt (mul_lt_mul_of_pos_left hnorm_res hC₀_pos)
  have htri : ‖pointDerivVal hUop hUne hα0 hα1 hx hj (f + g) -
      (pointDerivVal hUop hUne hα0 hα1 hx hj f +
        pointDerivVal hUop hUne hα0 hα1 hx hj g)‖ < (3 * C₀ + 3) * η := by
    have hid : pointDerivVal hUop hUne hα0 hα1 hx hj (f + g) -
        (pointDerivVal hUop hUne hα0 hα1 hx hj f +
          pointDerivVal hUop hUne hα0 hα1 hx hj g) =
        (pointDerivVal hUop hUne hα0 hα1 hx hj (f + g) - iteratedDeriv j (Gfg : ℂ → ℂ) x) +
        (iteratedDeriv j (Gfg : ℂ → ℂ) x -
          (iteratedDeriv j (Gf : ℂ → ℂ) x + iteratedDeriv j (Gg : ℂ → ℂ) x)) +
        ((iteratedDeriv j (Gf : ℂ → ℂ) x - pointDerivVal hUop hUne hα0 hα1 hx hj f) +
          (iteratedDeriv j (Gg : ℂ → ℂ) x - pointDerivVal hUop hUne hα0 hα1 hx hj g)) := by
      ring
    rw [hid]
    calc ‖_‖ ≤ (‖pointDerivVal hUop hUne hα0 hα1 hx hj (f + g) -
            iteratedDeriv j (Gfg : ℂ → ℂ) x‖ +
          ‖iteratedDeriv j (Gfg : ℂ → ℂ) x -
            (iteratedDeriv j (Gf : ℂ → ℂ) x + iteratedDeriv j (Gg : ℂ → ℂ) x)‖) +
          (‖iteratedDeriv j (Gf : ℂ → ℂ) x - pointDerivVal hUop hUne hα0 hα1 hx hj f‖ +
            ‖iteratedDeriv j (Gg : ℂ → ℂ) x - pointDerivVal hUop hUne hα0 hα1 hx hj g‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ < (η + C₀ * (3 * η)) + (η + η) := by
          rw [norm_sub_rev (pointDerivVal hUop hUne hα0 hα1 hx hj (f + g))]
          exact add_lt_add (add_lt_add hvfg hmid) (add_lt_add hvf hvg)
      _ = (3 * C₀ + 3) * η := by ring
  refine htri.le.trans ?_
  calc (3 * C₀ + 3) * η ≤ (3 * C₀ + 4) * η := by gcongr; linarith
    _ = ε := by dsimp only [η]; field_simp [show 3 * C₀ + 4 ≠ 0 by positivity]

private lemma pointDerivVal_smul {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (hj : AdmitsBoundedPointDerivationAt U α x j)
    (c : ℂ) (f : AnalyticLittleHolder U α) :
    pointDerivVal hUop hUne hα0 hα1 hx hj (c • f) =
      c * pointDerivVal hUop hUne hα0 hα1 hx hj f := by
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pointDeriv_bound hj
  let M : ℝ := C₀ * (‖c‖ + 1) + ‖c‖ + 2
  have hM : 0 < M := by positivity
  let η : ℝ := ε / M
  have hη : 0 < η := by positivity
  obtain ⟨Gf, Vf, hGf_mem, hVf, hUVf, hGf_diff, hdf, hvf⟩ :=
    pointDerivVal_approx hUop hUne hα0 hα1 hx hj f hη
  obtain ⟨Gcf, Vcf, hGcf_mem, hVcf, hUVcf, hGcf_diff, hdcf, hvcf⟩ :=
    pointDerivVal_approx hUop hUne hα0 hα1 hx hj (c • f) hη
  let cGf : TauCeti.HolderSpace α ℂ ℂ := TauCeti.HolderSpace.const c * Gf
  have hcGf_mem : cGf ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ :=
    HolderSpace.const_mul_mem_littleHolder c hGf_mem
  have hsmul_deriv : iteratedDeriv j (fun z ↦ (Gcf z : ℂ) - c * Gf z) x =
      iteratedDeriv j (Gcf : ℂ → ℂ) x - c * iteratedDeriv j (Gf : ℂ → ℂ) x := by
    have hAf : ContDiffAt ℂ j (Gf : ℂ → ℂ) x :=
      (hGf_diff.analyticOnNhd hVf x (hUVf (Or.inr rfl))).contDiffAt
    have hAcf : ContDiffAt ℂ j (Gcf : ℂ → ℂ) x :=
      (hGcf_diff.analyticOnNhd hVcf x (hUVcf (Or.inr rfl))).contDiffAt
    rw [iteratedDeriv_fun_sub hAcf (contDiffAt_const.mul hAf),
      iteratedDeriv_const_mul c hAf]
  have hVint : IsOpen (Vcf ∩ Vf) := hVcf.inter hVf
  have hUVint : U ∪ {x} ⊆ Vcf ∩ Vf := subset_inter hUVcf hUVf
  have hGint_diff : DifferentiableOn ℂ (fun z ↦ (Gcf z : ℂ) - c * Gf z) (Vcf ∩ Vf) :=
    (hGcf_diff.mono inter_subset_left).sub
      ((hGf_diff.mono inter_subset_right).const_mul c)
  have hg_mem : restrictHolder α U (Gcf - cGf) ∈ TauCeti.HolderSpace.littleHolder α U ℂ :=
    restrictHolder_mem_littleHolder ((TauCeti.HolderSpace.littleHolder α ℂ ℂ).sub_mem
      hGcf_mem hcGf_mem)
  have hder_bound := hC₀ (restrictHolder α U (Gcf - cGf)) (Vcf ∩ Vf)
    (fun z ↦ (Gcf z : ℂ) - c * Gf z) hg_mem hVint hUVint hGint_diff fun z ↦ by
      simp [restrictHolder_apply, cGf]
  rw [hsmul_deriv] at hder_bound
  have hconst_le : ‖TauCeti.HolderSpace.const (α := α) (X := U) c‖ ≤ ‖c‖ :=
    TauCeti.HolderSpace.norm_const_le c
  have hres_cGf : restrictHolder α U cGf =
      TauCeti.HolderSpace.const c * restrictHolder α U Gf := by
    ext z; simp [restrictHolder_apply, cGf]
  have hnorm_res : ‖restrictHolder α U (Gcf - cGf)‖ < (‖c‖ + 1) * η := by
    rw [map_sub, hres_cGf]
    have hsplit : restrictHolder α U Gcf - TauCeti.HolderSpace.const c * restrictHolder α U Gf =
        TauCeti.HolderSpace.const c * (f.toHolder - restrictHolder α U Gf) -
          ((c • f).toHolder - restrictHolder α U Gcf) := by
      rw [AnalyticLittleHolder.toHolder_smul, mul_sub]; abel
    rw [hsplit]
    calc ‖TauCeti.HolderSpace.const c * (f.toHolder - restrictHolder α U Gf) -
          ((c • f).toHolder - restrictHolder α U Gcf)‖
        ≤ ‖TauCeti.HolderSpace.const (α := α) (X := U) c‖ *
            ‖f.toHolder - restrictHolder α U Gf‖ +
          ‖(c • f).toHolder - restrictHolder α U Gcf‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ ‖c‖ * ‖f.toHolder - restrictHolder α U Gf‖ +
            ‖(c • f).toHolder - restrictHolder α U Gcf‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hconst_le (norm_nonneg _)) le_rfl
      _ < ‖c‖ * η + η := by
          have h1 : ‖c‖ * ‖f.toHolder - restrictHolder α U Gf‖ ≤ ‖c‖ * η :=
            mul_le_mul_of_nonneg_left hdf.le (norm_nonneg c)
          exact add_lt_add_of_le_of_lt h1 hdcf
      _ = (‖c‖ + 1) * η := by ring
  have hmid : ‖iteratedDeriv j (Gcf : ℂ → ℂ) x - c * iteratedDeriv j (Gf : ℂ → ℂ) x‖ <
      C₀ * ((‖c‖ + 1) * η) := hder_bound.trans_lt (mul_lt_mul_of_pos_left hnorm_res hC₀_pos)
  have htri : ‖pointDerivVal hUop hUne hα0 hα1 hx hj (c • f) -
      c * pointDerivVal hUop hUne hα0 hα1 hx hj f‖ < (C₀ * (‖c‖ + 1) + ‖c‖ + 1) * η := by
    have hid : pointDerivVal hUop hUne hα0 hα1 hx hj (c • f) -
        c * pointDerivVal hUop hUne hα0 hα1 hx hj f =
        (pointDerivVal hUop hUne hα0 hα1 hx hj (c • f) - iteratedDeriv j (Gcf : ℂ → ℂ) x) +
        (iteratedDeriv j (Gcf : ℂ → ℂ) x - c * iteratedDeriv j (Gf : ℂ → ℂ) x) +
        c * (iteratedDeriv j (Gf : ℂ → ℂ) x - pointDerivVal hUop hUne hα0 hα1 hx hj f) := by
      ring
    rw [hid]
    calc ‖_‖ ≤ (‖pointDerivVal hUop hUne hα0 hα1 hx hj (c • f) -
            iteratedDeriv j (Gcf : ℂ → ℂ) x‖ +
          ‖iteratedDeriv j (Gcf : ℂ → ℂ) x - c * iteratedDeriv j (Gf : ℂ → ℂ) x‖) +
          ‖c‖ * ‖iteratedDeriv j (Gf : ℂ → ℂ) x - pointDerivVal hUop hUne hα0 hα1 hx hj f‖ := by
          rw [← norm_mul c]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < (η + C₀ * ((‖c‖ + 1) * η)) + ‖c‖ * η := by
          rw [norm_sub_rev (pointDerivVal hUop hUne hα0 hα1 hx hj (c • f))]
          have hc_le : ‖c‖ *
              ‖iteratedDeriv j (Gf : ℂ → ℂ) x - pointDerivVal hUop hUne hα0 hα1 hx hj f‖ ≤
              ‖c‖ * η := mul_le_mul_of_nonneg_left hvf.le (norm_nonneg c)
          exact add_lt_add_of_lt_of_le (add_lt_add hvcf hmid) hc_le
      _ = (C₀ * (‖c‖ + 1) + ‖c‖ + 1) * η := by ring
  refine htri.le.trans ?_
  calc (C₀ * (‖c‖ + 1) + ‖c‖ + 1) * η ≤ M * η := by gcongr; dsimp only [M]; linarith
    _ = ε := by dsimp only [η]; field_simp [hM.ne']

/-- Continuous `ℂ`-linear `j`-th order point derivation functional on `AnalyticLittleHolder U α`
at `x ∈ frontier U`. On functions extending holomorphically to an open neighborhood of `U ∪ {x}`,
it agrees with `iteratedDeriv j G x`. -/
def pointDerivCLM {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (hj : AdmitsBoundedPointDerivationAt U α x j) :
    AnalyticLittleHolder U α →L[ℂ] ℂ :=
  have hC := pointDerivVal_norm_le hUop hUne hα0 hα1 hx hj
  have hC_pos : 0 ≤ Classical.choose hC + 1 := by linarith [(Classical.choose_spec hC).1]
  LinearMap.mkContinuous
    { toFun := pointDerivVal hUop hUne hα0 hα1 hx hj
      map_add' := pointDerivVal_add hUop hUne hα0 hα1 hx hj
      map_smul' := fun c f ↦ by
        simpa [RingHom.id_apply, smul_eq_mul] using
          pointDerivVal_smul hUop hUne hα0 hα1 hx hj c f }
    (Classical.choose hC + 1) fun f ↦
      ((Classical.choose_spec hC).2 f).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))

/-- On functions `f` extending to a function `G` holomorphic on an open neighborhood `V ⊇ U ∪ {x}`,
`pointDerivCLM` equals `iteratedDeriv j G x`. -/
theorem pointDerivCLM_eq_iteratedDeriv {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (hj : AdmitsBoundedPointDerivationAt U α x j)
    (f : AnalyticLittleHolder U α) {V : Set ℂ} {G : ℂ → ℂ} (hV : IsOpen V)
    (hUV : U ∪ {x} ⊆ V) (hGV : DifferentiableOn ℂ G V) (hGf : ∀ z : U, G z.1 = f z) :
    pointDerivCLM hUop hUne hα0 hα1 hx hj f = iteratedDeriv j G x :=
  pointDerivVal_eq_iteratedDeriv hUop hUne hα0 hα1 hx hj f hV hUV hGV hGf

/-- The `0`-th order bounded point derivation evaluates `f.evalClosure` at `x`. -/
theorem pointDerivCLM_zero_eq_evalClosure {U : Set ℂ} {α : ℝ≥0} {x : ℂ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (h0 : AdmitsBoundedPointDerivationAt U α x 0)
    (f : AnalyticLittleHolder U α) :
    pointDerivCLM hUop hUne hα0 hα1 hx h0 f = f.evalClosure hα0 x := by
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm]
  let η : ℝ := ε / 3
  have hη : 0 < η := by positivity
  obtain ⟨G, V, hG_mem, hV, hUV, hG_diff, hdist, hval⟩ :=
    pointDerivVal_approx hUop hUne hα0 hα1 hx h0 f hη
  have hxcl : x ∈ closure U := frontier_subset_closure hx
  have hcl_eq : ‖f.evalClosure hα0 x - G x‖ ≤ ‖f.toHolder - restrictHolder α U G‖ := by
    let gA : AnalyticLittleHolder U α :=
      AnalyticLittleHolder.ofLittleHolder U G hG_mem (hG_diff.mono (subset_union_left.trans hUV))
    have hgA_cl : gA.evalClosure hα0 x = G x :=
      AnalyticLittleHolder.ofLittleHolder_evalClosure hα0 G hG_mem
        (hG_diff.mono (subset_union_left.trans hUV)) hxcl
    have hdiff_cl : (f - gA).evalClosure hα0 x = f.evalClosure hα0 x - G x := by
      rw [AnalyticLittleHolder.evalClosure_sub, hgA_cl]
    rw [← hdiff_cl]
    refine ((f - gA).norm_evalClosure_le hα0 x).trans ?_
    exact (TauCeti.HolderSpace.norm_toBoundedContinuousFunction_le (f - gA).toHolder).trans_eq
      rfl
  change ‖pointDerivVal hUop hUne hα0 hα1 hx h0 f - f.evalClosure hα0 x‖ ≤ ε
  refine le_of_lt ?_
  calc ‖pointDerivVal hUop hUne hα0 hα1 hx h0 f - f.evalClosure hα0 x‖
      ≤ ‖pointDerivVal hUop hUne hα0 hα1 hx h0 f - G x‖ + ‖G x - f.evalClosure hα0 x‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          (pointDerivVal hUop hUne hα0 hα1 hx h0 f - G x) (G x - f.evalClosure hα0 x)
    _ < η + η := by
        rw [norm_sub_rev (pointDerivVal _ _ _ _ _ _ f) (G x),
          norm_sub_rev (G x) (f.evalClosure hα0 x)]
        exact add_lt_add (by simpa using hval) (hcl_eq.trans_lt hdist)
    _ < ε := by dsimp only [η]; linarith

/-- For `1 ≤ j`, `pointDerivCLM` vanishes on the constant function `1`. -/
@[simp]
theorem pointDerivCLM_one_eq_zero {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUne : U.Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ frontier U) (hj : AdmitsBoundedPointDerivationAt U α x j) (hj1 : 1 ≤ j) :
    pointDerivCLM hUop hUne hα0 hα1 hx hj 1 = 0 := by
  rw [pointDerivCLM_eq_iteratedDeriv hUop hUne hα0 hα1 hx hj 1 isOpen_univ (subset_univ _)
    (differentiableOn_const 1) (fun z ↦ by simp)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [iteratedDeriv_succ']
  have hd : deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 := by ext z; simp
  rw [hd, iteratedDeriv_const]
  simp

end PointDerivCLM

section SubPowAndTaylor

/-- Evaluation of `(f ^ m).evalClosure` equals `(f.evalClosure) ^ m` on `closure U`. -/
@[simp]
theorem AnalyticLittleHolder.evalClosure_pow {U : Set ℂ} {α : ℝ≥0} (f : AnalyticLittleHolder U α)
    (hα0 : 0 < α) (m : ℕ) {z : ℂ} (hz : z ∈ closure U) :
    (f ^ m).evalClosure hα0 z = (f.evalClosure hα0 z) ^ m := by
  induction m with
  | zero => simp [pow_zero, AnalyticLittleHolder.evalClosure_one hα0 hz]
  | succ m ih => rw [pow_succ, AnalyticLittleHolder.evalClosure_mul, ih, pow_succ]

/-- The polynomial `(z - x)^m` as an element of `AnalyticLittleHolder U α` for bounded `U` and
`α < 1`. -/
def AnalyticLittleHolder.subPow {U : Set ℂ} (hUbd : Bornology.IsBounded U) (α : ℝ≥0)
    (hα1 : α < 1) (x : ℂ) (m : ℕ) : AnalyticLittleHolder U α :=
  let R : ℝ := Classical.choose (hUbd.subset_closedBall_lt 0 x)
  have hR_spec := Classical.choose_spec (hUbd.subset_closedBall_lt 0 x)
  let lin₀ : U → ℂ := fun z ↦ z.1 - x
  have hlin₀_bd : ∀ z : U, ‖lin₀ z‖ ≤ R := fun z ↦ by
    have hz := hR_spec.2 z.2
    rwa [mem_closedBall, dist_eq_norm] at hz
  have hlin₀_lip : LipschitzWith 1 lin₀ := LipschitzWith.of_dist_le_mul fun z w ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    simp [lin₀]
  have hlin₀_hol : HolderWith (1 + 2 * ⟨R, hR_spec.1.le⟩) α lin₀ := by
    have h := (hlin₀_lip.lipschitzOnWith (s := Set.univ)).holderOnWith_of_norm_le
      (M := ⟨R, hR_spec.1.le⟩) (fun z _ ↦ hlin₀_bd z) hα1.le
    simpa using holderOnWith_univ.1 h
  let linH : TauCeti.HolderSpace α U ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup lin₀
        (continuous_subtype_val.sub continuous_const) R hlin₀_bd)
      (by simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hlin₀_hol.memHolder)
  let linA : AnalyticLittleHolder U α :=
    ⟨linH, by
      rw [TauCeti.HolderSpace.mem_littleHolder_iff]
      have hcoe : (linH : U → ℂ) = lin₀ := funext fun z ↦ by simp [linH]
      rw [hcoe]
      exact hlin₀_lip.memLittleHolder hα1, by
      refine (differentiableOn_id.sub (differentiableOn_const x)).congr fun z hz ↦ ?_
      simp [linH, lin₀, dite_eq_left hz]⟩
  linA ^ m

@[simp]
theorem AnalyticLittleHolder.subPow_apply {U : Set ℂ} (hUbd : Bornology.IsBounded U) (α : ℝ≥0)
    (hα1 : α < 1) (x : ℂ) (m : ℕ) (z : U) :
    AnalyticLittleHolder.subPow hUbd α hα1 x m z = (z.1 - x) ^ m := by
  induction m with
  | zero => simp [AnalyticLittleHolder.subPow]
  | succ m ih =>
    have hm : AnalyticLittleHolder.subPow hUbd α hα1 x (m + 1) =
        AnalyticLittleHolder.subPow hUbd α hα1 x m *
          AnalyticLittleHolder.subPow hUbd α hα1 x 1 := by
      simp [AnalyticLittleHolder.subPow, pow_succ]
    rw [hm, AnalyticLittleHolder.mul_apply, ih, pow_succ]
    congr 1
    simp [AnalyticLittleHolder.subPow]

@[simp]
theorem AnalyticLittleHolder.subPow_evalClosure {U : Set ℂ} (hUbd : Bornology.IsBounded U)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (x : ℂ) (m : ℕ) {z : ℂ} (hz : z ∈ closure U) :
    (AnalyticLittleHolder.subPow hUbd α hα1 x m).evalClosure hα0 z = (z - x) ^ m := by
  have hpow : AnalyticLittleHolder.subPow hUbd α hα1 x m =
      (AnalyticLittleHolder.subPow hUbd α hα1 x 1) ^ m := by
    simp [AnalyticLittleHolder.subPow]
  rw [hpow, AnalyticLittleHolder.evalClosure_pow _ hα0 m hz]
  congr 1
  let R : ℝ := Classical.choose (hUbd.subset_closedBall_lt 0 x)
  have hR_spec := Classical.choose_spec (hUbd.subset_closedBall_lt 0 x)
  have hcl_bd : ∀ w : closure U, ‖w.1 - x‖ ≤ R := fun w ↦ by
    simpa [mem_closedBall, dist_eq_norm] using closure_minimal hR_spec.2 isClosed_closedBall w.2
  have hcl_lip : LipschitzWith 1 (fun w : closure U ↦ w.1 - x) :=
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      simp
  have hcl_hol : HolderWith (1 + 2 * ⟨R, hR_spec.1.le⟩) α (fun w : closure U ↦ w.1 - x) := by
    have h := (hcl_lip.lipschitzOnWith (s := Set.univ)).holderOnWith_of_norm_le
      (M := ⟨R, hR_spec.1.le⟩) (fun w _ ↦ hcl_bd w) hα1.le
    simpa using holderOnWith_univ.1 h
  let gcl : TauCeti.HolderSpace α (closure U) ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (.ofNormedAddCommGroup (fun w : closure U ↦ w.1 - x)
        (continuous_subtype_val.sub continuous_const) R hcl_bd)
      (by simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hcl_hol.memHolder)
  have hgcl_eq : ∀ {w : ℂ} (hw : w ∈ U),
      gcl ⟨w, subset_closure hw⟩ = (AnalyticLittleHolder.subPow hUbd α hα1 x 1) ⟨w, hw⟩ := by
    intro w hw
    have h1 : AnalyticLittleHolder.subPow hUbd α hα1 x 1 ⟨w, hw⟩ = w - x := by simp
    simp [gcl, h1]
  rw [AnalyticLittleHolder.evalClosure_eq_of_eqOn _ hα0 hgcl_eq hz]
  simp [gcl]

private lemma iteratedDeriv_sub_pow (x : ℂ) (m i : ℕ) :
    iteratedDeriv i (fun z : ℂ ↦ (z - x) ^ m) x = if m = i then (i ! : ℂ) else 0 := by
  have hfun : (fun z : ℂ ↦ (z - x) ^ m) = (fun z : ℂ ↦ (fun w : ℂ ↦ w ^ m) (z - x)) := rfl
  have hcomp : iteratedDeriv i (fun z : ℂ ↦ (z - x) ^ m) =
      fun z ↦ iteratedDeriv i (fun w : ℂ ↦ w ^ m) (z - x) := by
    simpa [hfun] using iteratedDeriv_comp_sub_const i (fun w : ℂ ↦ w ^ m) x
  have hshift := congrFun hcomp x
  rw [hshift, sub_self, iteratedDeriv_pow]
  rcases lt_trichotomy m i with hlt | rfl | hgt
  · simp [hlt.ne, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · simp [Nat.descFactorial_self]
  · simp [hgt.ne', zero_pow (Nat.sub_ne_zero_iff_lt.mpr hgt)]

/-- `pointDerivCLM` of order `j` evaluates `(z - x)^m` at `x` to `j!` when `m = j` and `0`
otherwise. -/
@[simp]
theorem pointDerivCLM_subPow {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hα0 : 0 < α) (hα1 : α < 1) (hx : x ∈ frontier U)
    (hj : AdmitsBoundedPointDerivationAt U α x j) (m : ℕ) :
    pointDerivCLM hUop hUne hα0 hα1 hx hj (AnalyticLittleHolder.subPow hUbd α hα1 x m) =
      if m = j then (j ! : ℂ) else 0 := by
  rw [pointDerivCLM_eq_iteratedDeriv hUop hUne hα0 hα1 hx hj _ isOpen_univ (subset_univ _)
    (by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ (z - x) ^ m) univ) (fun z ↦ by simp)]
  exact iteratedDeriv_sub_pow x m j

/-- If `f : AnalyticLittleHolder U α` has vanishing point derivations of all orders `r ≤ j` at `x`,
then `pointDerivCLM j ((z - x)^m * f) = 0` for every `m : ℕ`. -/
theorem pointDerivCLM_subPow_mul_eq_zero_of_vanish {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j : ℕ}
    (hUop : IsOpen U) (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hα0 : 0 < α) (hα1 : α < 1) (hx : x ∈ frontier U)
    (hj : AdmitsBoundedPointDerivationAt U α x j) (m : ℕ)
    {f : AnalyticLittleHolder U α}
    (hf : ∀ (r : ℕ) (hr : r ≤ j),
      pointDerivCLM hUop hUne hα0 hα1 hx (hj.of_le hUop hUbd hα0 hα1 hx hr) f = 0) :
    pointDerivCLM hUop hUne hα0 hα1 hx hj
      (AnalyticLittleHolder.subPow hUbd α hα1 x m * f) = 0 := by
  let L := pointDerivCLM hUop hUne hα0 hα1 hx hj
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm, sub_zero]
  let C_mul : ℝ := ‖L‖ * ‖AnalyticLittleHolder.subPow hUbd α hα1 x m‖ + 1
  have hC_mul : 0 < C_mul := by positivity
  let wBound : ℕ → ℝ := fun i ↦
    (j.choose i : ℝ) * ‖iteratedDeriv i (fun z : ℂ ↦ (z - x) ^ m) x‖ + 1
  let W : ℝ := ∑ i ∈ Finset.range (j + 1), wBound i
  have hW : 0 < W :=
    Finset.sum_pos (fun i _ ↦ by positivity) ⟨0, Finset.mem_range.2 (Nat.succ_pos j)⟩
  have hδ_ex : ∃ δ > 0, ∀ g : AnalyticLittleHolder U α, ‖f - g‖ < δ →
      ‖L (AnalyticLittleHolder.subPow hUbd α hα1 x m * g) -
        L (AnalyticLittleHolder.subPow hUbd α hα1 x m * f)‖ < ε / 2 ∧
      ∀ (r : ℕ) (hr : r ≤ j),
        ‖pointDerivCLM hUop hUne hα0 hα1 hx (hj.of_le hUop hUbd hα0 hα1 hx hr) g‖ <
          ε / (2 * W) := by
    let M_der : ℝ := ∑ r : Fin (j + 1),
      ‖pointDerivCLM hUop hUne hα0 hα1 hx
        (hj.of_le hUop hUbd hα0 hα1 hx (Nat.lt_succ_iff.1 r.2))‖ + 1
    have hM_der : 0 < M_der := by positivity
    let δ : ℝ := min (ε / (2 * C_mul)) (ε / (2 * W * M_der))
    refine ⟨δ, by positivity, fun g hg ↦ ⟨?_, fun r hr ↦ ?_⟩⟩
    · have h1 : ‖L (AnalyticLittleHolder.subPow hUbd α hα1 x m * g) -
          L (AnalyticLittleHolder.subPow hUbd α hα1 x m * f)‖ ≤
          C_mul * ‖f - g‖ := by
        calc ‖L (AnalyticLittleHolder.subPow hUbd α hα1 x m * g) -
              L (AnalyticLittleHolder.subPow hUbd α hα1 x m * f)‖
            = ‖L (AnalyticLittleHolder.subPow hUbd α hα1 x m * (g - f))‖ := by
              rw [← map_sub, ← mul_sub]
          _ ≤ ‖L‖ * ‖AnalyticLittleHolder.subPow hUbd α hα1 x m * (g - f)‖ := L.le_opNorm _
          _ ≤ ‖L‖ * (‖AnalyticLittleHolder.subPow hUbd α hα1 x m‖ * ‖g - f‖) :=
              mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
          _ = (‖L‖ * ‖AnalyticLittleHolder.subPow hUbd α hα1 x m‖) * ‖f - g‖ := by
              rw [norm_sub_rev, mul_assoc]
          _ ≤ C_mul * ‖f - g‖ :=
              mul_le_mul_of_nonneg_right (by dsimp only [C_mul]; linarith) (norm_nonneg _)
      exact h1.trans_lt ((mul_lt_mul_of_pos_left (hg.trans_le (min_le_left _ _)) hC_mul).trans_le
        (by field_simp [hC_mul.ne']; exact le_rfl))
    · let Lr := pointDerivCLM hUop hUne hα0 hα1 hx (hj.of_le hUop hUbd hα0 hα1 hx hr)
      have hLr_eq : Lr g = Lr (g - f) := by rw [map_sub, hf r hr, sub_zero]
      have hLr_le : ‖Lr‖ ≤ M_der := by
        let rFin : Fin (j + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
        have hmem := Finset.single_le_sum
          (fun k _ ↦ norm_nonneg (pointDerivCLM hUop hUne hα0 hα1 hx
            (hj.of_le hUop hUbd hα0 hα1 hx (Nat.lt_succ_iff.1 k.2))))
          (Finset.mem_univ rFin)
        dsimp only [M_der]
        linarith
      calc ‖Lr g‖ = ‖Lr (g - f)‖ := by rw [hLr_eq]
        _ ≤ ‖Lr‖ * ‖g - f‖ := Lr.le_opNorm _
        _ ≤ M_der * ‖f - g‖ := by
            rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hLr_le (norm_nonneg _)
        _ < M_der * (ε / (2 * W * M_der)) :=
            mul_lt_mul_of_pos_left (hg.trans_le (min_le_right _ _)) hM_der
        _ = ε / (2 * W) := by field_simp [hW.ne', hM_der.ne']
  obtain ⟨δ, hδ, hδ_prop⟩ := hδ_ex
  obtain ⟨G', V', hG'_mem, hV', hUV', hG'_diff, hdist'⟩ :=
    f.exists_holomorphic_nhds_approx hUop hUne hα0 hα1 x hδ
  let gA : AnalyticLittleHolder U α :=
    ⟨restrictHolder α U G', restrictHolder_mem_littleHolder hG'_mem,
      (hG'_diff.mono (subset_union_left.trans hUV')).congr fun z hz ↦ by
        simp [dite_eq_left hz, restrictHolder_apply]⟩
  have hfg_dist : ‖f - gA‖ < δ := by
    change ‖(f - gA).toHolder‖ < δ
    simpa [gA, AnalyticLittleHolder.toHolder_sub, restrictHolder] using hdist'
  obtain ⟨hL_close, hder_small⟩ := hδ_prop gA hfg_dist
  have hprod_deriv : L (AnalyticLittleHolder.subPow hUbd α hα1 x m * gA) =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
        iteratedDeriv i (fun z : ℂ ↦ (z - x) ^ m) x * iteratedDeriv (j - i) (G' : ℂ → ℂ) x := by
    have hVeq : L (AnalyticLittleHolder.subPow hUbd α hα1 x m * gA) =
        iteratedDeriv j (fun z : ℂ ↦ (z - x) ^ m * G' z) x :=
      pointDerivCLM_eq_iteratedDeriv hUop hUne hα0 hα1 hx hj _ hV' hUV'
        ((by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ (z - x) ^ m) V').mul hG'_diff)
        (fun z ↦ by simp [gA, restrictHolder_apply])
    have hGA : ContDiffAt ℂ j (G' : ℂ → ℂ) x :=
      (hG'_diff.analyticOnNhd hV' x (hUV' (Or.inr rfl))).contDiffAt
    have hpowA : ContDiffAt ℂ j (fun z : ℂ ↦ (z - x) ^ m) x :=
      ((contDiffAt_id.sub contDiffAt_const).pow m)
    rw [hVeq, iteratedDeriv_fun_mul hpowA hGA]
  have hprod_norm : ‖L (AnalyticLittleHolder.subPow hUbd α hα1 x m * gA)‖ ≤ ε / 2 := by
    rw [hprod_deriv]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1),
        ‖(j.choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ (z - x) ^ m) x *
          iteratedDeriv (j - i) (G' : ℂ → ℂ) x‖ ≤
          wBound i * (ε / (2 * W)) := fun i hi ↦ by
      have hi_le : j - i ≤ j := Nat.sub_le j i
      have hGi : iteratedDeriv (j - i) (G' : ℂ → ℂ) x =
          pointDerivCLM hUop hUne hα0 hα1 hx (hj.of_le hUop hUbd hα0 hα1 hx hi_le) gA :=
        (pointDerivCLM_eq_iteratedDeriv hUop hUne hα0 hα1 hx
          (hj.of_le hUop hUbd hα0 hα1 hx hi_le) gA hV' hUV' hG'_diff
          fun z ↦ by simp [gA, restrictHolder_apply]).symm
      rw [hGi, norm_mul, norm_mul, Complex.norm_natCast]
      have h1 : (j.choose i : ℝ) * ‖iteratedDeriv i (fun z : ℂ ↦ (z - x) ^ m) x‖ ≤ wBound i := by
        dsimp only [wBound]; linarith
      exact mul_le_mul h1 (hder_small (j - i) hi_le).le (norm_nonneg _) (by positivity)
    calc ∑ i ∈ Finset.range (j + 1),
          ‖(j.choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ (z - x) ^ m) x *
            iteratedDeriv (j - i) (G' : ℂ → ℂ) x‖
        ≤ ∑ i ∈ Finset.range (j + 1), wBound i * (ε / (2 * W)) := Finset.sum_le_sum hterm
      _ = W * (ε / (2 * W)) := by rw [← Finset.sum_mul]
      _ = ε / 2 := by field_simp [hW.ne']
  calc ‖L (AnalyticLittleHolder.subPow hUbd α hα1 x m * f)‖
      ≤ ‖L (AnalyticLittleHolder.subPow hUbd α hα1 x m * f) -
          L (AnalyticLittleHolder.subPow hUbd α hα1 x m * gA)‖ +
        ‖L (AnalyticLittleHolder.subPow hUbd α hα1 x m * gA)‖ := by
          simpa [sub_add_cancel] using norm_add_le
            (L (AnalyticLittleHolder.subPow hUbd α hα1 x m * f) -
              L (AnalyticLittleHolder.subPow hUbd α hα1 x m * gA))
            (L (AnalyticLittleHolder.subPow hUbd α hα1 x m * gA))
    _ ≤ ε / 2 + ε / 2 := by
        rw [norm_sub_rev]
        exact add_le_add hL_close.le hprod_norm
    _ = ε := add_halves ε

/-- If `j < m`, then `pointDerivCLM j ((z - x)^m * h) = 0` for all
`h : AnalyticLittleHolder U α`. -/
theorem pointDerivCLM_subPow_mul_eq_zero {U : Set ℂ} {α : ℝ≥0} {x : ℂ} {j m : ℕ}
    (hUop : IsOpen U) (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hα0 : 0 < α) (hα1 : α < 1) (hx : x ∈ frontier U)
    (hj : AdmitsBoundedPointDerivationAt U α x j) (hm : j < m)
    (h : AnalyticLittleHolder U α) :
    pointDerivCLM hUop hUne hα0 hα1 hx hj
      (AnalyticLittleHolder.subPow hUbd α hα1 x m * h) = 0 := by
  let L := pointDerivCLM hUop hUne hα0 hα1 hx hj
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm, sub_zero]
  let C_mul : ℝ := ‖L‖ * ‖AnalyticLittleHolder.subPow hUbd α hα1 x m‖ + 1
  have hC_mul : 0 < C_mul := by positivity
  let δ : ℝ := ε / C_mul
  have hδ : 0 < δ := by positivity
  obtain ⟨G, V, hG_mem, hV, hUV, hG_diff, hdist⟩ :=
    h.exists_holomorphic_nhds_approx hUop hUne hα0 hα1 x hδ
  let gA : AnalyticLittleHolder U α :=
    ⟨restrictHolder α U G, restrictHolder_mem_littleHolder hG_mem,
      (hG_diff.mono (subset_union_left.trans hUV)).congr fun z hz ↦ by
        simp [dite_eq_left hz, restrictHolder_apply]⟩
  have hLg_zero : L (AnalyticLittleHolder.subPow hUbd α hα1 x m * gA) = 0 := by
    rw [pointDerivCLM_eq_iteratedDeriv hUop hUne hα0 hα1 hx hj _ hV hUV
      ((by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ (z - x) ^ m) V).mul hG_diff)
      (fun z ↦ by simp [gA, restrictHolder_apply])]
    have hGA : ContDiffAt ℂ j (G : ℂ → ℂ) x :=
      (hG_diff.analyticOnNhd hV x (hUV (Or.inr rfl))).contDiffAt
    have hpowA : ContDiffAt ℂ j (fun z : ℂ ↦ (z - x) ^ m) x :=
      ((contDiffAt_id.sub contDiffAt_const).pow m)
    rw [iteratedDeriv_mul hpowA hGA]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : m ≠ i := by have := Finset.mem_range.1 hi; omega
    simp [iteratedDeriv_sub_pow, him]
  have hfg : ‖h - gA‖ < δ := by
    change ‖(h - gA).toHolder‖ < δ
    simpa [gA, AnalyticLittleHolder.toHolder_sub, restrictHolder] using hdist
  calc ‖L (AnalyticLittleHolder.subPow hUbd α hα1 x m * h)‖
      = ‖L (AnalyticLittleHolder.subPow hUbd α hα1 x m * (h - gA))‖ := by
        rw [mul_sub, map_sub, hLg_zero, sub_zero]
    _ ≤ ‖L‖ * ‖AnalyticLittleHolder.subPow hUbd α hα1 x m * (h - gA)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (‖AnalyticLittleHolder.subPow hUbd α hα1 x m‖ * ‖h - gA‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ C_mul * ‖h - gA‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_mul]; linarith) (norm_nonneg _)
    _ ≤ C_mul * δ := mul_le_mul_of_nonneg_left hfg.le hC_mul.le
    _ = ε := by dsimp only [δ]; field_simp [hC_mul.ne']

/-- The `t`-th order Taylor remainder `R_x^t f` in `AnalyticLittleHolder U α`. -/
def AnalyticLittleHolder.taylorRemainder {U : Set ℂ} (hUop : IsOpen U)
    (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) {x : ℂ} (hx : x ∈ frontier U) {t : ℕ}
    (ht : AdmitsBoundedPointDerivationAt U α x t) (f : AnalyticLittleHolder U α) :
    AnalyticLittleHolder U α :=
  f - ∑ k : Fin (t + 1),
    (pointDerivCLM hUop hUne hα0 hα1 hx
      (ht.of_le hUop hUbd hα0 hα1 hx (Nat.lt_succ_iff.1 k.2)) f / (k.1 ! : ℂ)) •
      AnalyticLittleHolder.subPow hUbd α hα1 x k.1

/-- On `closure U`, `taylorRemainder` evaluates to
`f.evalClosure x z - ∑ j ∈ range (t + 1), (D_j f / j!) * (z - x)^j`. -/
theorem AnalyticLittleHolder.taylorRemainder_evalClosure {U : Set ℂ} (hUop : IsOpen U)
    (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℂ} (hx : x ∈ frontier U) {t : ℕ} (ht : AdmitsBoundedPointDerivationAt U α x t)
    (f : AnalyticLittleHolder U α) {z : ℂ} (hz : z ∈ closure U) :
    (AnalyticLittleHolder.taylorRemainder hUop hUbd hUne hα0 hα1 hx ht f).evalClosure hα0 z =
      f.evalClosure hα0 z - ∑ k : Fin (t + 1),
        (pointDerivCLM hUop hUne hα0 hα1 hx
          (ht.of_le hUop hUbd hα0 hα1 hx (Nat.lt_succ_iff.1 k.2)) f / (k.1 ! : ℂ)) *
          (z - x) ^ k.1 := by
  have heval_sum : ∀ (S : Finset (Fin (t + 1))) (T : Fin (t + 1) → AnalyticLittleHolder U α),
      (∑ k ∈ S, T k).evalClosure hα0 z = ∑ k ∈ S, (T k).evalClosure hα0 z := by
    intro S T
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert, ha, ih]
  rw [AnalyticLittleHolder.taylorRemainder, AnalyticLittleHolder.evalClosure_sub, heval_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AnalyticLittleHolder.evalClosure_smul,
    AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 x k.1 hz]

/-- All bounded point derivations of order `r ≤ t` vanish on `taylorRemainder`. -/
theorem pointDerivCLM_taylorRemainder_eq_zero {U : Set ℂ} (hUop : IsOpen U)
    (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℂ} (hx : x ∈ frontier U) {t r : ℕ} (ht : AdmitsBoundedPointDerivationAt U α x t)
    (hrt : r ≤ t) (f : AnalyticLittleHolder U α) :
    pointDerivCLM hUop hUne hα0 hα1 hx (ht.of_le hUop hUbd hα0 hα1 hx hrt)
      (AnalyticLittleHolder.taylorRemainder hUop hUbd hUne hα0 hα1 hx ht f) = 0 := by
  let Lr := pointDerivCLM hUop hUne hα0 hα1 hx (ht.of_le hUop hUbd hα0 hα1 hx hrt)
  rw [AnalyticLittleHolder.taylorRemainder, map_sub, map_sum]
  let rFin : Fin (t + 1) := ⟨r, Nat.lt_succ_of_le hrt⟩
  rw [Finset.sum_eq_single rFin]
  · rw [map_smul, smul_eq_mul]
    change Lr f - (Lr f / (r ! : ℂ)) * Lr (AnalyticLittleHolder.subPow hUbd α hα1 x r) = 0
    dsimp only [Lr]
    rw [pointDerivCLM_subPow hUop hUbd hUne hα0 hα1 hx _ r]
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]
  · intro k _ hkr
    rw [map_smul, smul_eq_mul, pointDerivCLM_subPow hUop hUbd hUne hα0 hα1 hx _ k.1]
    have hne : k.1 ≠ r := fun h ↦ hkr (Fin.ext h)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ rFin) hmem

/-- `taylorRemainder` vanishes at `x` under `evalClosure`. -/
theorem AnalyticLittleHolder.taylorRemainder_evalClosure_self {U : Set ℂ} (hUop : IsOpen U)
    (hUbd : Bornology.IsBounded U) (hUne : U.Nonempty) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) {x : ℂ} (hx : x ∈ frontier U) {t : ℕ}
    (ht : AdmitsBoundedPointDerivationAt U α x t) (f : AnalyticLittleHolder U α) :
    (AnalyticLittleHolder.taylorRemainder hUop hUbd hUne hα0 hα1 hx ht f).evalClosure hα0 x =
      0 := by
  rw [← pointDerivCLM_zero_eq_evalClosure hUop hUne hα0 hα1 hx
    (ht.of_le hUop hUbd hα0 hα1 hx (Nat.zero_le t))]
  exact pointDerivCLM_taylorRemainder_eq_zero hUop hUbd hUne hα0 hα1 hx ht (Nat.zero_le t) f

/-- Linear norm bound `‖taylorRemainder f‖ ≤ C * ‖f‖` with `C > 0` independent of `f`. -/
theorem exists_norm_taylorRemainder_le {U : Set ℂ} (hUop : IsOpen U) (hUbd : Bornology.IsBounded U)
    (hUne : U.Nonempty) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {x : ℂ}
    (hx : x ∈ frontier U) {t : ℕ} (ht : AdmitsBoundedPointDerivationAt U α x t) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : AnalyticLittleHolder U α,
      ‖AnalyticLittleHolder.taylorRemainder hUop hUbd hUne hα0 hα1 hx ht f‖ ≤ C * ‖f‖ := by
  let C : ℝ := 1 + ∑ k : Fin (t + 1),
    (‖pointDerivCLM hUop hUne hα0 hα1 hx
      (ht.of_le hUop hUbd hα0 hα1 hx (Nat.lt_succ_iff.1 k.2))‖ / (k.1 ! : ℝ)) *
      ‖AnalyticLittleHolder.subPow hUbd α hα1 x k.1‖
  refine ⟨C, by positivity, fun f ↦ ?_⟩
  rw [AnalyticLittleHolder.taylorRemainder]
  refine (norm_sub_le _ _).trans ?_
  have hsum : ‖∑ k : Fin (t + 1),
      (pointDerivCLM hUop hUne hα0 hα1 hx
        (ht.of_le hUop hUbd hα0 hα1 hx (Nat.lt_succ_iff.1 k.2)) f / (k.1 ! : ℂ)) •
        AnalyticLittleHolder.subPow hUbd α hα1 x k.1‖ ≤
      (∑ k : Fin (t + 1),
        (‖pointDerivCLM hUop hUne hα0 hα1 hx
          (ht.of_le hUop hUbd hα0 hα1 hx (Nat.lt_succ_iff.1 k.2))‖ / (k.1 ! : ℝ)) *
          ‖AnalyticLittleHolder.subPow hUbd α hα1 x k.1‖) * ‖f‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, norm_div, Complex.norm_natCast]
    have hk := (pointDerivCLM hUop hUne hα0 hα1 hx
      (ht.of_le hUop hUbd hα0 hα1 hx (Nat.lt_succ_iff.1 k.2))).le_opNorm f
    have hfac : (0 : ℝ) < (k.1 ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k.1)
    calc ‖pointDerivCLM hUop hUne hα0 hα1 hx _ f‖ / (k.1 ! : ℝ) *
          ‖AnalyticLittleHolder.subPow hUbd α hα1 x k.1‖
        ≤ (‖pointDerivCLM hUop hUne hα0 hα1 hx _‖ * ‖f‖) / (k.1 ! : ℝ) *
            ‖AnalyticLittleHolder.subPow hUbd α hα1 x k.1‖ := by gcongr
      _ = (‖pointDerivCLM hUop hUne hα0 hα1 hx _‖ / (k.1 ! : ℝ) *
            ‖AnalyticLittleHolder.subPow hUbd α hα1 x k.1‖) * ‖f‖ := by ring
  calc ‖f‖ + ‖∑ k : Fin (t + 1), _‖
      ≤ 1 * ‖f‖ + (∑ k : Fin (t + 1), _) * ‖f‖ := by
        rw [one_mul]; exact add_le_add le_rfl hsum
    _ = C * ‖f‖ := by rw [← add_mul]

end SubPowAndTaylor

end Papers.arxiv_2408_02522
