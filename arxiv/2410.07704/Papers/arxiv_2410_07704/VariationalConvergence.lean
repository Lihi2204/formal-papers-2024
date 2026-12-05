module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sucker, Peter Ochs, "A
   Generalization Result for Convergence in Learning-to-Optimize", arXiv:2410.07704 (v1),
   https://arxiv.org/abs/2410.07704v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07704.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Variational Calculus, Kurdyka–Łojasiewicz Convergence, and Counterexamples

Formalizes the variational-analysis framework of Section 6 and Appendices A–B of
Michael Sucker and Peter Ochs, *"A Generalization Result for Convergence in
Learning-to-Optimize"* (`arXiv:2410.07704v1`):

1. **Appendix A subdifferential & KL calculus (`appendix.tex:2-51`)**: inclusion of regular
   subdifferentials in limiting subdifferentials, emptiness at `⊤`/`⊥`, finiteness guards,
   closedness of `limitingSubdiff` and `partialSubdiff`, sequential characterization
   (`mem_limitingSubdiff_iff_seq`), sequential graph closure (`mem_limitingSubdiff_of_tendsto`),
   and bridges from `HasPaperKLAt` / `IsPaperKLFunction` to `VariationalAnalysis`.
2. **Kurdyka–Łojasiewicz convergence theorem (`Thm:convergence_to_stationary_point`,
   `prelim.tex:50-59`)**: `thm_convergence_to_stationary_point`, derived from
   `TauCeti.summable_norm_sub_and_tendsto_of_kl_descent` via index shifting to guard
   `f (z 0) = ⊤`.
3. **Appendix B counterexamples (`Appendix:counterexamples`, `appendix.tex:54-92`)**:
   * Example 1 (`harmonicState`, `expNegLoss`): sufficient descent holds for a KL loss while
     boundedness and convergence fail.
   * Example 2 (`partialStepSeq`, `quadBowlLoss`): sufficient descent and boundedness/convergence
     hold on a smooth strongly convex loss while relative error and convergence to a critical
     point fail whenever the second coordinate is nonzero.

## Main declarations

* `Papers.arxiv_2410_07704.regularSubdiff_subset_limitingSubdiff`,
  `Papers.arxiv_2410_07704.isClosed_limitingSubdiff`,
  `Papers.arxiv_2410_07704.isClosed_partialSubdiff`,
  `Papers.arxiv_2410_07704.mem_limitingSubdiff_iff_seq`,
  `Papers.arxiv_2410_07704.mem_limitingSubdiff_of_tendsto`,
  `Papers.arxiv_2410_07704.hasPaperKLAt_to_hasLocalSubdiffKLAt`,
  `Papers.arxiv_2410_07704.isPaperKLFunction_to_isSubdiffKLFun`.
* `Papers.arxiv_2410_07704.thm_convergence_to_stationary_point`.
* `Papers.arxiv_2410_07704.harmonicState`, `Papers.arxiv_2410_07704.expNegLoss`,
  `Papers.arxiv_2410_07704.harmonicState_suff_desc`,
  `Papers.arxiv_2410_07704.not_isBounded_harmonicState`,
  `Papers.arxiv_2410_07704.not_exists_tendsto_harmonicState`.
* `Papers.arxiv_2410_07704.quadBowlLoss`, `Papers.arxiv_2410_07704.partialStepSeq`,
  `Papers.arxiv_2410_07704.partialStepSeq_suff_desc`,
  `Papers.arxiv_2410_07704.tendsto_partialStepSeq`,
  `Papers.arxiv_2410_07704.not_isCriticalPoint_partialStepSeq_limit`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_07704

/-! ### 1. Appendix A Subdifferential and Kurdyka–Łojasiewicz Calculus -/

section SubdiffAndKL

/-- First-principles inner-product characterization of `regularSubdiff` (`Definition 10.1`,
part (i), `sections/appendix.tex:L23-30`): `v ∈ \hat{\partial} f(x)` iff `f x` is finite and
`f(y) ≥ f(x) + ⟪v, y - x⟫_ℝ - ε ‖y - x‖` eventually near `x` for every `ε > 0`. -/
theorem mem_regularSubdiff_iff_inner {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ regularSubdiff f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
        ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x,
          (((f x).toReal + inner ℝ v (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y := by
  rw [mem_regularSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
  simp only [InnerProductSpace.toDual_apply_apply]

/-- Every regular (Fréchet) subgradient belongs to the limiting subdifferential
(`Definition 10.1`, `sections/appendix.tex:L23-34`). -/
theorem regularSubdiff_subset_limitingSubdiff {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d)) :
    regularSubdiff f x ⊆ limitingSubdiff f x := by
  intro v hv
  rw [mem_limitingSubdiff_iff]
  rw [mem_regularSubdiff_iff] at hv
  exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff f x hv

/-- The limiting subdifferential is empty wherever `f x = ⊥`. -/
theorem limitingSubdiff_eq_empty_of_eq_bot {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x : EuclideanSpace ℝ (Fin d)} (hx : f x = ⊥) :
    limitingSubdiff f x = ∅ := by
  ext v
  simp only [mem_limitingSubdiff_iff, Set.mem_empty_iff_false, iff_false]
  intro hv
  exact VariationalAnalysis.ne_bot_of_mem_limitingSubdiff hv hx

/-- The limiting subdifferential is empty wherever `f x = ⊤`. -/
theorem limitingSubdiff_eq_empty_of_eq_top {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x : EuclideanSpace ℝ (Fin d)} (hx : f x = ⊤) :
    limitingSubdiff f x = ∅ := by
  ext v
  simp only [mem_limitingSubdiff_iff, Set.mem_empty_iff_false, iff_false]
  intro hv
  exact VariationalAnalysis.ne_top_of_mem_limitingSubdiff hv hx

/-- Any point admitting a limiting subgradient satisfies `f x ≠ ⊤`. -/
theorem ne_top_of_mem_limitingSubdiff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ limitingSubdiff f x) : f x ≠ ⊤ :=
  VariationalAnalysis.ne_top_of_mem_limitingSubdiff (mem_limitingSubdiff_iff.mp hv)

/-- Any point admitting a limiting subgradient satisfies `f x ≠ ⊥`. -/
theorem ne_bot_of_mem_limitingSubdiff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ limitingSubdiff f x) : f x ≠ ⊥ :=
  VariationalAnalysis.ne_bot_of_mem_limitingSubdiff (mem_limitingSubdiff_iff.mp hv)

/-- At every point `x : ℝ^d`, the limiting subdifferential `limitingSubdiff f x` is closed. -/
theorem isClosed_limitingSubdiff {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d)) :
    IsClosed (limitingSubdiff f x) := by
  have hpre :
      limitingSubdiff f x =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ⁻¹'
          VariationalAnalysis.limitingSubdiff f x := by
    ext v
    exact mem_limitingSubdiff_iff
  rw [hpre]
  exact (VariationalAnalysis.isClosed_limitingSubdiff f x).preimage
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous

/-- At every `(z, p)`, the partial limiting subdifferential `partialSubdiff ℓ (z, p)` is
closed. -/
theorem isClosed_partialSubdiff {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (zp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q)) :
    IsClosed (partialSubdiff ℓ zp) := by
  rw [partialSubdiff_def]
  exact isClosed_limitingSubdiff (fun z ↦ (ℓ (z, zp.2) : EReal)) zp.1

/-- Sequential characterization of `limitingSubdiff` (`Definition 10.1`, part (ii),
`sections/appendix.tex:L31-34`). -/
theorem mem_limitingSubdiff_iff_seq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ limitingSubdiff f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
        ∃ (u vseq : ℕ → EuclideanSpace ℝ (Fin d)),
          (∀ t, vseq t ∈ regularSubdiff f (u t)) ∧
            Tendsto u atTop (𝓝 x) ∧
            Tendsto (fun t ↦ (f (u t)).toReal) atTop (𝓝 (f x).toReal) ∧
            Tendsto vseq atTop (𝓝 v) := by
  rw [mem_limitingSubdiff_iff, VariationalAnalysis.mem_limitingSubdiff_iff]
  constructor
  · rintro ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
    refine ⟨hbot, htop, u,
      fun t ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (η t),
      fun t ↦ ?_, hu, hval, ?_⟩
    · rw [mem_regularSubdiff_iff, LinearIsometryEquiv.apply_symm_apply]
      exact hmem t
    · have hcont := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous
      simpa [Function.comp_def] using
        (hcont.tendsto (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v)).comp hη
  · rintro ⟨hbot, htop, u, vseq, hmem, hu, hval, hvseq⟩
    refine ⟨hbot, htop, u,
      fun t ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (vseq t),
      fun t ↦ (mem_regularSubdiff_iff).mp (hmem t), hu, hval, ?_⟩
    have hcont := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous
    exact (hcont.tendsto v).comp hvseq

/-- Sequential graph closure of `limitingSubdiff` on `EuclideanSpace ℝ (Fin d)`. -/
theorem mem_limitingSubdiff_of_tendsto {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x v : EuclideanSpace ℝ (Fin d)}
    {u vseq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (hmem : ∀ t, vseq t ∈ limitingSubdiff f (u t))
    (hu : Tendsto u atTop (𝓝 x))
    (hval : Tendsto (fun t ↦ (f (u t)).toReal) atTop (𝓝 (f x).toReal))
    (hv : Tendsto vseq atTop (𝓝 v)) :
    v ∈ limitingSubdiff f x := by
  rw [mem_limitingSubdiff_iff]
  refine VariationalAnalysis.mem_limitingSubdiff_of_tendsto hbot htop
    (fun t ↦ mem_limitingSubdiff_iff.mp (hmem t)) hu hval ?_
  have hcont := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous
  exact (hcont.tendsto v).comp hv

/-- A point satisfying the paper's Kurdyka–Łojasiewicz property (`appendix.tex`, Def. (a))
satisfies `VariationalAnalysis.HasLocalSubdiffKLAt`. -/
theorem hasPaperKLAt_to_hasLocalSubdiffKLAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasPaperKLAt f x₀) :
    VariationalAnalysis.HasLocalSubdiffKLAt f x₀ := by
  rw [hasPaperKLAt_def] at h
  rcases h with ⟨hx₀_dom, η, U, φ, hη_pos, hU, _, hφ0, hφ_cont, hφ_conc, hφ_diff, hφ_deriv, hkl⟩
  rw [SetValuedMap.mem_dom_iff] at hx₀_dom
  obtain ⟨v₀, hv₀⟩ := hx₀_dom
  have hx₀_bot : f x₀ ≠ ⊥ := ne_bot_of_mem_limitingSubdiff hv₀
  have hx₀_top : f x₀ ≠ ⊤ := ne_top_of_mem_limitingSubdiff hv₀
  have hη_real : ∃ η' : ℝ, 0 < η' ∧ ∀ s : ℝ, s < η' → (s : WithTop ℝ) < η := by
    cases η using WithTop.recTopCoe with
    | top => exact ⟨1, one_pos, fun s _ ↦ WithTop.coe_lt_top s⟩
    | coe r =>
      have hr : 0 < r := WithTop.coe_lt_coe.mp hη_pos
      exact ⟨r, hr, fun s hs ↦ WithTop.coe_lt_coe.mpr hs⟩
  obtain ⟨η', hη'_pos, hη'_lt⟩ := hη_real
  have hIco_sub : Set.Ico 0 η' ⊆ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < η} :=
    fun s hs ↦ ⟨hs.1, hη'_lt s hs.2⟩
  have hIoo_sub : Set.Ioo 0 η' ⊆ {s : ℝ | 0 < s ∧ (s : WithTop ℝ) < η} :=
    fun s hs ↦ ⟨hs.1, hη'_lt s hs.2⟩
  have hdes : TauCeti.IsDesingularizingOn η' φ := by
    refine ⟨hη'_pos, hφ0, hφ_cont.mono hIco_sub, hφ_conc.subset hIco_sub (convex_Ico 0 η'),
      fun s hs ↦ ?_⟩
    have hdiff_s : DifferentiableAt ℝ φ s :=
      ((hφ_diff.mono hIoo_sub).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero
    exact ⟨hdiff_s, hφ_deriv s hs.1 (hη'_lt s hs.2)⟩
  rw [VariationalAnalysis.hasLocalSubdiffKLAt_iff]
  refine ⟨hx₀_bot, hx₀_top, U, hU, η', φ, hdes, fun x hxU _ hx_top hx_val ξ hξ ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ξ
  have hv_mem : v ∈ limitingSubdiff f x := by
    rw [mem_limitingSubdiff_iff, LinearIsometryEquiv.apply_symm_apply]
    exact hξ
  have hgap_pos : 0 < (f x).toReal - (f x₀).toReal := sub_pos.mpr hx_val.1
  have hgap_lt : (f x).toReal - (f x₀).toReal < η' := sub_lt_iff_lt_add'.mpr hx_val.2
  have hineq := hkl x hxU hx_top hx_val.1 (hη'_lt _ hgap_lt) ⟨v, hv_mem⟩
  have hdist_le : Metric.infDist 0 (limitingSubdiff f x) ≤ ‖ξ‖ := by
    calc Metric.infDist 0 (limitingSubdiff f x) ≤ dist 0 v := Metric.infDist_le_dist_of_mem hv_mem
      _ = ‖v‖ := dist_zero_left v
      _ = ‖ξ‖ := LinearIsometryEquiv.norm_map _ ξ
  have hderiv_pos : 0 < deriv φ ((f x).toReal - (f x₀).toReal) :=
    hφ_deriv _ hgap_pos (hη'_lt _ hgap_lt)
  exact hineq.trans (mul_le_mul_of_nonneg_left hdist_le hderiv_pos.le)

/-- Every paper KL function (`Definition 10.2`, `sections/appendix.tex:L37-51`) satisfies
`VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isPaperKLFunction_to_isSubdiffKLFun {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} (h : IsPaperKLFunction f) :
    VariationalAnalysis.IsSubdiffKLFun f := by
  rw [isPaperKLFunction_iff] at h
  rw [VariationalAnalysis.isSubdiffKLFun_iff]
  intro x ⟨ξ, hξ⟩
  have hx_dom : x ∈ SetValuedMap.dom (limitingSubdiff f) := by
    rw [SetValuedMap.mem_dom_iff]
    refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ξ, ?_⟩
    rw [mem_limitingSubdiff_iff, LinearIsometryEquiv.apply_symm_apply]
    exact hξ
  exact hasPaperKLAt_to_hasLocalSubdiffKLAt (h.2.2 x hx_dom)

/-- Extended-real `⨅` characterization of `HasPaperKLAt` (`Definition 10.2`, part (a),
`sections/appendix.tex:L37-48`): guarding `Metric.infDist 0 (limitingSubdiff f x)` by
`(limitingSubdiff f x).Nonempty` is equivalent to the unguarded `EReal` infimum inequality where
`dist(0, ∅) = +∞ = ⊤`. -/
theorem hasPaperKLAt_iff_ereal_edist {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} (hf_bot : ∀ x, f x ≠ ⊥)
    {x₀ : EuclideanSpace ℝ (Fin d)} :
    HasPaperKLAt f x₀ ↔
      x₀ ∈ SetValuedMap.dom (limitingSubdiff f) ∧
        ∃ (η : WithTop ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) (φ : ℝ → ℝ),
          (0 : WithTop ℝ) < η ∧ U ∈ 𝓝 x₀ ∧
            (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < η → 0 ≤ φ s) ∧
            φ 0 = 0 ∧
            ContinuousOn φ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < η} ∧
            ConcaveOn ℝ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < η} φ ∧
            ContDiffOn ℝ 1 φ {s : ℝ | 0 < s ∧ (s : WithTop ℝ) < η} ∧
            (∀ s : ℝ, 0 < s → (s : WithTop ℝ) < η → 0 < deriv φ s) ∧
            ∀ x ∈ U, f x ≠ ⊤ → f x₀ < f x →
              (((f x).toReal - (f x₀).toReal : ℝ) : WithTop ℝ) < η →
              (1 : EReal) ≤ ((deriv φ ((f x).toReal - (f x₀).toReal) : ℝ) : EReal) *
                (⨅ v ∈ limitingSubdiff f x, ((‖v‖ : ℝ) : EReal)) := by
  rw [hasPaperKLAt_def]
  refine and_congr_right fun hx₀_dom ↦ ?_
  obtain ⟨v₀, hv₀⟩ := SetValuedMap.mem_dom_iff.mp hx₀_dom
  have hx₀_top : f x₀ ≠ ⊤ := ne_top_of_mem_limitingSubdiff hv₀
  have hx₀_bot : f x₀ ≠ ⊥ := hf_bot x₀
  refine exists_congr fun η ↦ exists_congr fun U ↦ exists_congr fun φ ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun hφ_deriv ↦ ?_
  constructor
  · intro hkl x hxU hx_top hlt hgap_η
    have hlt_real : (f x₀).toReal < (f x).toReal := by
      rw [← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_toReal hx_top (hf_bot x),
        EReal.coe_lt_coe_iff] at hlt
      exact hlt
    have hderiv_pos : 0 < deriv φ ((f x).toReal - (f x₀).toReal) :=
      hφ_deriv _ (sub_pos.mpr hlt_real) hgap_η
    by_cases hne : (limitingSubdiff f x).Nonempty
    · have hineq := hkl x hxU hx_top hlt_real hgap_η hne
      have hle_inf : ((Metric.infDist 0 (limitingSubdiff f x) : ℝ) : EReal) ≤
          ⨅ v ∈ limitingSubdiff f x, ((‖v‖ : ℝ) : EReal) :=
        le_iInf₂ fun v hv ↦ EReal.coe_le_coe_iff.mpr
          ((Metric.infDist_le_dist_of_mem hv).trans_eq (dist_zero_left v))
      have h1 : (1 : EReal) ≤
          ((deriv φ ((f x).toReal - (f x₀).toReal) : ℝ) : EReal) *
            ((Metric.infDist 0 (limitingSubdiff f x) : ℝ) : EReal) := by
        rw [← EReal.coe_mul]
        exact EReal.coe_le_coe_iff.mpr hineq
      exact h1.trans (mul_le_mul_of_nonneg_left hle_inf (EReal.coe_nonneg.mpr hderiv_pos.le))
    · have hemp : limitingSubdiff f x = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hemp]
      simp only [Set.mem_empty_iff_false, iInf_of_empty, iInf_top,
        EReal.coe_mul_top_of_pos hderiv_pos, le_top]
  · intro hkl x hxU hx_top hlt_real hgap_η hne
    have hlt : f x₀ < f x := by
      rw [← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_toReal hx_top (hf_bot x),
        EReal.coe_lt_coe_iff]
      exact hlt_real
    have hineq := hkl x hxU hx_top hlt hgap_η
    obtain ⟨vmin, hvmin_mem, hvmin_dist⟩ :=
      (isClosed_limitingSubdiff f x).exists_infDist_eq_dist hne 0
    have hinf_le : (⨅ v ∈ limitingSubdiff f x, ((‖v‖ : ℝ) : EReal)) ≤
        ((Metric.infDist 0 (limitingSubdiff f x) : ℝ) : EReal) := by
      refine (biInf_le _ hvmin_mem).trans_eq ?_
      rw [hvmin_dist, dist_zero_left]
    have hderiv_pos : 0 < deriv φ ((f x).toReal - (f x₀).toReal) :=
      hφ_deriv _ (sub_pos.mpr hlt_real) hgap_η
    have h1 : (1 : EReal) ≤
        ((deriv φ ((f x).toReal - (f x₀).toReal) : ℝ) : EReal) *
          ((Metric.infDist 0 (limitingSubdiff f x) : ℝ) : EReal) :=
      hineq.trans (mul_le_mul_of_nonneg_left hinf_le (EReal.coe_nonneg.mpr hderiv_pos.le))
    rw [← EReal.coe_mul] at h1
    exact EReal.coe_le_coe_iff.mp h1

end SubdiffAndKL

/-! ### 2. Convergence to a Stationary Point (`Thm:convergence_to_stationary_point`) -/

section ConvergenceTheorem

/-- **Attouch–Bolte–Svaiter KL descent convergence theorem**
(`Thm:convergence_to_stationary_point`, `prelim.tex:50-59`): every bounded sequence satisfying
sufficient decrease, relative error, and subsequence value continuity for a proper, lower
semicontinuous, bounded-below Kurdyka–Łojasiewicz function converges to a critical point. -/
theorem thm_convergence_to_stationary_point {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {z : ℕ → EuclideanSpace ℝ (Fin d)}
    (hproper : IsProperFun f)
    (hlsc : LowerSemicontinuous f)
    (hbddBelow : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x)
    (hkl : IsPaperKLFunction f)
    (hbounded : Bornology.IsBounded (Set.range z))
    (hdesc : ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ,
      f (z (t + 1)) + ((a * ‖z (t + 1) - z t‖ ^ 2 : ℝ) : EReal) ≤ f (z t))
    (herr : ∃ b : ℝ, 0 < b ∧ ∀ t : ℕ,
      ∃ v ∈ limitingSubdiff f (z (t + 1)), ‖v‖ ≤ b * ‖z (t + 1) - z t‖)
    (hcont : ∀ (zHat : EuclideanSpace ℝ (Fin d)) (σ : ℕ → ℕ),
      StrictMono σ → Filter.Tendsto (z ∘ σ) Filter.atTop (𝓝 zHat) →
        Filter.Tendsto (fun j ↦ f (z (σ j))) Filter.atTop (𝓝 (f zHat))) :
    ∃ zStar : EuclideanSpace ℝ (Fin d),
      Filter.Tendsto z Filter.atTop (𝓝 zStar) ∧ IsCriticalPoint f zStar := by
  let _ := hlsc
  let _ := hbddBelow
  rcases hdesc with ⟨a, ha_pos, hdesc_step⟩
  rcases herr with ⟨b, hb_pos, herr_step⟩
  let w : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ z (k + 1)
  have hbot : ∀ x, f x ≠ ⊥ := fun x ↦ hproper.ne_bot x
  have hbdd_w : Bornology.IsBounded (Set.range w) := by
    refine hbounded.subset ?_
    rintro y ⟨k, rfl⟩
    exact ⟨k + 1, rfl⟩
  have htop_w : ∀ k, f (w k) ≠ ⊤ := fun k ↦ by
    obtain ⟨v, hv, _⟩ := herr_step k
    exact ne_top_of_mem_limitingSubdiff hv
  have hanti_w : ∀ k : ℕ, f (w (k + 1)) ≤ f (w k) := fun k ↦ by
    have hnonneg : (0 : EReal) ≤ ((a * ‖w (k + 1) - w k‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (mul_nonneg ha_pos.le (sq_nonneg _))
    exact (le_add_of_nonneg_right hnonneg).trans (hdesc_step (k + 1))
  have hle_w0 : ∀ k : ℕ, f (w k) ≤ f (w 0) := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hanti_w k).trans ih
  have hH1 : ∃ a' > (0 : ℝ), ∀ k,
      f (w (k + 1)) + ((a' * ‖w (k + 1) - w k‖ ^ 2 : ℝ) : EReal) ≤ f (w k) :=
    ⟨a, ha_pos, fun k ↦ hdesc_step (k + 1)⟩
  have hH2 : ∃ b' > (0 : ℝ), ∀ k,
      ∃ ξ ∈ VariationalAnalysis.limitingSubdiff f (w (k + 1)),
        ‖ξ‖ ≤ b' * ‖w (k + 1) - w k‖ := by
    refine ⟨b, hb_pos, fun k ↦ ?_⟩
    obtain ⟨v, hv, hv_norm⟩ := herr_step (k + 1)
    refine ⟨InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v,
      mem_limitingSubdiff_iff.mp hv, ?_⟩
    simpa [LinearIsometryEquiv.norm_map] using hv_norm
  have hH3 : ∀ (x : EuclideanSpace ℝ (Fin d)) (σ : ℕ → ℕ),
      StrictMono σ → Filter.Tendsto (w ∘ σ) Filter.atTop (𝓝 x) →
        f x ≠ ⊤ ∧ Filter.Tendsto (fun j ↦ (f (w (σ j))).toReal) Filter.atTop
          (𝓝 (f x).toReal) := by
    intro x σ hσ hlim
    have hσ' : StrictMono (fun j ↦ σ j + 1) := fun i j hij ↦ Nat.succ_lt_succ (hσ hij)
    have hf_lim : Filter.Tendsto (fun j ↦ f (w (σ j))) Filter.atTop (𝓝 (f x)) :=
      hcont x (fun j ↦ σ j + 1) hσ' hlim
    have hfx_le : f x ≤ f (w 0) :=
      le_of_tendsto hf_lim (Filter.Eventually.of_forall fun j ↦ hle_w0 (σ j))
    have hfx_top : f x ≠ ⊤ :=
      (lt_of_le_of_lt hfx_le (lt_top_iff_ne_top.mpr (htop_w 0))).ne
    refine ⟨hfx_top, ?_⟩
    have hf_coe : Filter.Tendsto (fun j ↦ (((f (w (σ j))).toReal : ℝ) : EReal)) Filter.atTop
        (𝓝 (((f x).toReal : ℝ) : EReal)) := by
      rw [EReal.coe_toReal hfx_top (hbot x)]
      exact hf_lim.congr fun j ↦ (EReal.coe_toReal (htop_w (σ j)) (hbot (w (σ j)))).symm
    exact EReal.tendsto_coe.mp hf_coe
  obtain ⟨_, _, _, zStar, hzStar_lim, hzStar_crit⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent hbot
      (isPaperKLFunction_to_isSubdiffKLFun hkl) hbdd_w htop_w hH1 hH2 hH3
  refine ⟨zStar, (tendsto_add_atTop_iff_nat 1).mp hzStar_lim, ?_⟩
  rw [isCriticalPoint_iff, mem_limitingSubdiff_iff, map_zero]
  exact hzStar_crit

/-- Finite-length strengthening of `Theorem 6.5` (`\label{Thm:convergence_to_stationary_point}`,
`sections/prelim.tex:L50-59`): under the hypotheses of `thm_convergence_to_stationary_point`, the
trajectory also has finite length `∑ t, ‖z (t + 1) - z t‖ < ∞`. -/
theorem thm_convergence_to_stationary_point_finite_length {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {z : ℕ → EuclideanSpace ℝ (Fin d)}
    (hproper : IsProperFun f)
    (hlsc : LowerSemicontinuous f)
    (hbddBelow : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x)
    (hkl : IsPaperKLFunction f)
    (hbounded : Bornology.IsBounded (Set.range z))
    (hdesc : ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ,
      f (z (t + 1)) + ((a * ‖z (t + 1) - z t‖ ^ 2 : ℝ) : EReal) ≤ f (z t))
    (herr : ∃ b : ℝ, 0 < b ∧ ∀ t : ℕ,
      ∃ v ∈ limitingSubdiff f (z (t + 1)), ‖v‖ ≤ b * ‖z (t + 1) - z t‖)
    (hcont : ∀ (zHat : EuclideanSpace ℝ (Fin d)) (σ : ℕ → ℕ),
      StrictMono σ → Filter.Tendsto (z ∘ σ) Filter.atTop (𝓝 zHat) →
        Filter.Tendsto (fun j ↦ f (z (σ j))) Filter.atTop (𝓝 (f zHat))) :
    Summable (fun t : ℕ ↦ ‖z (t + 1) - z t‖) ∧
      ∃ zStar : EuclideanSpace ℝ (Fin d),
        Filter.Tendsto z Filter.atTop (𝓝 zStar) ∧ IsCriticalPoint f zStar := by
  let _ := hlsc
  let _ := hbddBelow
  rcases hdesc with ⟨a, ha_pos, hdesc_step⟩
  rcases herr with ⟨b, hb_pos, herr_step⟩
  let w : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ z (k + 1)
  have hbot : ∀ x, f x ≠ ⊥ := fun x ↦ hproper.ne_bot x
  have hbdd_w : Bornology.IsBounded (Set.range w) :=
    hbounded.subset (by rintro y ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩)
  have htop_w : ∀ k, f (w k) ≠ ⊤ := fun k ↦ by
    obtain ⟨v, hv, _⟩ := herr_step k
    exact ne_top_of_mem_limitingSubdiff hv
  have hanti_w : ∀ k : ℕ, f (w (k + 1)) ≤ f (w k) := fun k ↦ by
    have hnonneg : (0 : EReal) ≤ ((a * ‖w (k + 1) - w k‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (mul_nonneg ha_pos.le (sq_nonneg _))
    exact (le_add_of_nonneg_right hnonneg).trans (hdesc_step (k + 1))
  have hle_w0 : ∀ k : ℕ, f (w k) ≤ f (w 0) := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hanti_w k).trans ih
  have hH1 : ∃ a' > (0 : ℝ), ∀ k,
      f (w (k + 1)) + ((a' * ‖w (k + 1) - w k‖ ^ 2 : ℝ) : EReal) ≤ f (w k) :=
    ⟨a, ha_pos, fun k ↦ hdesc_step (k + 1)⟩
  have hH2 : ∃ b' > (0 : ℝ), ∀ k,
      ∃ ξ ∈ VariationalAnalysis.limitingSubdiff f (w (k + 1)),
        ‖ξ‖ ≤ b' * ‖w (k + 1) - w k‖ := by
    refine ⟨b, hb_pos, fun k ↦ ?_⟩
    obtain ⟨v, hv, hv_norm⟩ := herr_step (k + 1)
    refine ⟨InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v,
      mem_limitingSubdiff_iff.mp hv, ?_⟩
    simpa [LinearIsometryEquiv.norm_map] using hv_norm
  have hH3 : ∀ (x : EuclideanSpace ℝ (Fin d)) (σ : ℕ → ℕ),
      StrictMono σ → Filter.Tendsto (w ∘ σ) Filter.atTop (𝓝 x) →
        f x ≠ ⊤ ∧ Filter.Tendsto (fun j ↦ (f (w (σ j))).toReal) Filter.atTop
          (𝓝 (f x).toReal) := by
    intro x σ hσ hlim
    have hσ' : StrictMono (fun j ↦ σ j + 1) := fun i j hij ↦ Nat.succ_lt_succ (hσ hij)
    have hf_lim : Filter.Tendsto (fun j ↦ f (w (σ j))) Filter.atTop (𝓝 (f x)) :=
      hcont x (fun j ↦ σ j + 1) hσ' hlim
    have hfx_le : f x ≤ f (w 0) :=
      le_of_tendsto hf_lim (Filter.Eventually.of_forall fun j ↦ hle_w0 (σ j))
    have hfx_top : f x ≠ ⊤ :=
      (lt_of_le_of_lt hfx_le (lt_top_iff_ne_top.mpr (htop_w 0))).ne
    refine ⟨hfx_top, ?_⟩
    have hf_coe : Filter.Tendsto (fun j ↦ (((f (w (σ j))).toReal : ℝ) : EReal)) Filter.atTop
        (𝓝 (((f x).toReal : ℝ) : EReal)) := by
      rw [EReal.coe_toReal hfx_top (hbot x)]
      exact hf_lim.congr fun j ↦ (EReal.coe_toReal (htop_w (σ j)) (hbot (w (σ j)))).symm
    exact EReal.tendsto_coe.mp hf_coe
  obtain ⟨_, _, hsum_w, zStar, hzStar_lim, hzStar_crit⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent hbot
      (isPaperKLFunction_to_isSubdiffKLFun hkl) hbdd_w htop_w hH1 hH2 hH3
  have hsum_z : Summable (fun t : ℕ ↦ ‖z (t + 1) - z t‖) :=
    (summable_nat_add_iff 1).mp hsum_w
  refine ⟨hsum_z, zStar, (tendsto_add_atTop_iff_nat 1).mp hzStar_lim, ?_⟩
  rw [isCriticalPoint_iff, mem_limitingSubdiff_iff, map_zero]
  exact hzStar_crit

/-- Remark 6.6(ii) (`sections/prelim.tex:L64`): every bounded trajectory `ξ ∈ setBoundTilde` in
`EuclideanSpace ℝ (Fin d)` admits a convergent subsequence. -/
theorem exists_subseq_tendsto_of_mem_setBoundTilde {d : ℕ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ setBoundTilde) :
    ∃ (zHat : EuclideanSpace ℝ (Fin d)) (σ : ℕ → ℕ),
      StrictMono σ ∧ Filter.Tendsto (ξ ∘ σ) Filter.atTop (𝓝 zHat) := by
  have hbdd : Bornology.IsBounded (Set.range ξ) := mem_setBoundTilde_iff_isBounded.mp hξ
  obtain ⟨zHat, hzHat⟩ :=
    PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd
  obtain ⟨σ, hσ_mono, hσ_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hzHat
  exact ⟨zHat, σ, hσ_mono, hσ_lim⟩

end ConvergenceTheorem

/-! ### 3. Appendix B Counterexamples (`Appendix:counterexamples`) -/

section Counterexamples

private lemma harmonic_sum_le_one_add_log (t : ℕ) :
    (∑ k ∈ Finset.range (t + 1), (1 : ℝ) / ((k : ℝ) + 1)) ≤ 1 + Real.log ((t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have hratio_pos : (0 : ℝ) < ((t : ℝ) + 1) / ((t : ℝ) + 2) := div_pos ht1 ht2
    have hlog := Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div ht1.ne' ht2.ne'] at hlog
    have hcast : ((t + 1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have hdiv : ((t : ℝ) + 1) / ((t : ℝ) + 2) - 1 = -(1 / ((t : ℝ) + 2)) := by
      field_simp
      ring
    linarith

/-- Example 1 state sequence (`appendix.tex`, lines 57–75): `x^{(0)} = 1` and
`x^{(t+1)} = x^{(t)} + 1 / (t + 2)` (i.e. partial harmonic sums `H_{t+1}` in coordinate `0`). -/
def harmonicState (t : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ ∑ k ∈ Finset.range (t + 1), (1 : ℝ) / ((k : ℝ) + 1))

theorem harmonicState_def (t : ℕ) :
    harmonicState t =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ ∑ k ∈ Finset.range (t + 1), (1 : ℝ) / ((k : ℝ) + 1)) := by
  rfl

@[simp] theorem harmonicState_apply (t : ℕ) (i : Fin 1) :
    harmonicState t i = ∑ k ∈ Finset.range (t + 1), (1 : ℝ) / ((k : ℝ) + 1) := by
  rfl

theorem harmonicState_zero : harmonicState 0 0 = 1 := by simp

theorem harmonicState_succ (t : ℕ) :
    harmonicState (t + 1) 0 = harmonicState t 0 + 1 / ((t : ℝ) + 2) := by
  simp only [harmonicState_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Example 1 objective function `f(z) = exp(-z_0)` (`appendix.tex`, line 57). -/
def expNegLoss (z : EuclideanSpace ℝ (Fin 1)) : EReal :=
  (Real.exp (-(z 0)) : EReal)

theorem expNegLoss_def :
    expNegLoss = fun z : EuclideanSpace ℝ (Fin 1) ↦ (Real.exp (-(z 0)) : EReal) := by
  rfl

@[simp] theorem expNegLoss_apply (z : EuclideanSpace ℝ (Fin 1)) :
    expNegLoss z = (Real.exp (-(z 0)) : EReal) := by
  rfl

theorem isProperFun_expNegLoss : IsProperFun expNegLoss := by
  rw [isProperFun_iff]
  refine ⟨⟨0, ?_⟩, fun x ↦ by simp⟩
  rw [expNegLoss_apply]
  exact EReal.coe_lt_top _

theorem lowerSemicontinuous_expNegLoss : LowerSemicontinuous expNegLoss := by
  have hcont : Continuous expNegLoss := by
    rw [expNegLoss_def, EReal.continuous_coe_iff]
    exact Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).neg
  exact hcont.lowerSemicontinuous

theorem bddBelow_expNegLoss :
    ∃ m : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), (m : EReal) ≤ expNegLoss x :=
  ⟨0, fun x ↦ by rw [expNegLoss_apply, EReal.coe_le_coe_iff]; exact (Real.exp_pos _).le⟩

theorem isPaperKLFunction_expNegLoss : IsPaperKLFunction expNegLoss := by
  rw [isPaperKLFunction_iff]
  refine ⟨isProperFun_expNegLoss, lowerSemicontinuous_expNegLoss, fun x₀ hx₀ ↦ ?_⟩
  rw [hasPaperKLAt_def]
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ Real.exp (-(y 0))
  let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hg_cd : ContDiff ℝ 1 g := Real.contDiff_exp.comp e0.contDiff.neg
  let c : ℝ := Real.exp (x₀ 0 + 1)
  have hc_pos : 0 < c := Real.exp_pos _
  let φ : ℝ → ℝ := fun s ↦ c * s
  refine ⟨hx₀, (1 : WithTop ℝ), Metric.ball x₀ 1, φ, WithTop.coe_lt_coe.mpr one_pos,
    Metric.ball_mem_nhds x₀ one_pos, fun s hs _ ↦ mul_nonneg hc_pos.le hs, mul_zero c,
    (continuous_const.mul continuous_id).continuousOn, ?_,
    (contDiff_const.mul contDiff_id).contDiffOn, fun s _ _ ↦ ?_, ?_⟩
  · refine ⟨?_, fun a _ b _ u v _ _ _ ↦ ?_⟩
    · rw [show {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < (1 : WithTop ℝ)} = Set.Ico 0 1 from by
        ext s; simp]
      exact convex_Ico 0 1
    · dsimp only [φ]; simp only [smul_eq_mul]; nlinarith
  · rw [(by simpa using (hasDerivAt_id s).const_mul c : HasDerivAt φ c s).deriv]
    exact hc_pos
  · intro x hxU _ _ _ hne
    have hderiv_φ : deriv φ ((expNegLoss x).toReal - (expNegLoss x₀).toReal) = c :=
      (by simpa using (hasDerivAt_id _).const_mul c :
        HasDerivAt φ c ((expNegLoss x).toReal - (expNegLoss x₀).toReal)).deriv
    have hsub_single : VariationalAnalysis.limitingSubdiff expNegLoss x = {fderiv ℝ g x} := by
      rw [expNegLoss_def]
      exact VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hg_cd.contDiffAt
    have hfderiv : fderiv ℝ g x = (-Real.exp (-(x 0))) • e0 := by
      have hfd : HasFDerivAt g (Real.exp (-(x 0)) • (-e0)) x := by
        simpa [Function.comp_def, e0] using
          (Real.hasDerivAt_exp (-(x 0))).comp_hasFDerivAt x e0.hasFDerivAt.neg
      rw [smul_neg, ← neg_smul] at hfd
      exact hfd.fderiv
    let u1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have hu1_norm : ‖u1‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).norm_eq_one 0
    have hnorm_fd : Real.exp (-(x 0)) ≤ ‖fderiv ℝ g x‖ := by
      have hle := (fderiv ℝ g x).le_opNorm u1
      rw [hu1_norm, mul_one] at hle
      have heval : (fderiv ℝ g x) u1 = -Real.exp (-(x 0)) := by
        rw [hfderiv, smul_apply, smul_eq_mul, show e0 u1 = 1 by simp [e0, u1], mul_one]
      rwa [heval, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le] at hle
    have hdist_ge : Real.exp (-(x 0)) ≤ Metric.infDist 0 (limitingSubdiff expNegLoss x) := by
      refine (Metric.le_infDist hne).mpr fun v hv ↦ ?_
      have hv' : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) v = fderiv ℝ g x := by
        have hmem := mem_limitingSubdiff_iff.mp hv
        rwa [hsub_single, Set.mem_singleton_iff] at hmem
      rw [dist_zero_left, ← LinearIsometryEquiv.norm_map
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) v, hv']
      exact hnorm_fd
    have hball : |x 0 - x₀ 0| < 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hxU
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x₀) 0).trans_lt hxU
    have hexp_ge : 1 ≤ c * Real.exp (-(x 0)) := by
      have hle : Real.exp (-(x₀ 0 + 1)) ≤ Real.exp (-(x 0)) :=
        Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hball).2])
      calc (1 : ℝ) = c * Real.exp (-(x₀ 0 + 1)) := by
            dsimp [c]; rw [← Real.exp_add]; simp
        _ ≤ c * Real.exp (-(x 0)) := mul_le_mul_of_nonneg_left hle hc_pos.le
    rw [hderiv_φ]
    exact hexp_ge.trans (mul_le_mul_of_nonneg_left hdist_ge hc_pos.le)

/-- Pointwise KL property of `expNegLoss` at every point of `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasPaperKLAt_expNegLoss (x₀ : EuclideanSpace ℝ (Fin 1)) :
    HasPaperKLAt expNegLoss x₀ := by
  have hg_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(y 0))) :=
    Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.neg
  have hsub : VariationalAnalysis.limitingSubdiff expNegLoss x₀ =
      {fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(y 0))) x₀} := by
    rw [expNegLoss_def]
    exact VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hg_cd.contDiffAt
  have hx₀_dom : x₀ ∈ SetValuedMap.dom (limitingSubdiff expNegLoss) := by
    rw [SetValuedMap.mem_dom_iff]
    refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(y 0))) x₀), ?_⟩
    rw [mem_limitingSubdiff_iff, LinearIsometryEquiv.apply_symm_apply, hsub]
    exact Set.mem_singleton _
  exact (isPaperKLFunction_iff.mp isPaperKLFunction_expNegLoss).2.2 x₀ hx₀_dom

/-- Example 1 satisfies sufficient decrease for every `a ∈ (0, 1 / e]`. -/
theorem harmonicState_suff_desc_of_mem {a : ℝ} (ha : a ∈ Set.Ioc 0 (1 / Real.exp 1)) (t : ℕ) :
    expNegLoss (harmonicState (t + 1)) +
        ((a * ‖harmonicState (t + 1) - harmonicState t‖ ^ 2 : ℝ) : EReal) ≤
      expNegLoss (harmonicState t) := by
  have hdiff_norm : ‖harmonicState (t + 1) - harmonicState t‖ = 1 / ((t : ℝ) + 2) := by
    have hdiff_eq :
        harmonicState (t + 1) - harmonicState t =
          ((1 : ℝ) / ((t : ℝ) + 2)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i
      rw [Fin.eq_zero i]
      simp only [PiLp.sub_apply, harmonicState_apply, Finset.sum_range_succ, Nat.cast_add,
        Nat.cast_one, add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul]
      rw [show ((t : ℝ) + 1 + 1) = (t : ℝ) + 2 by ring]
      simp [EuclideanSpace.single]
    rw [hdiff_eq, norm_smul,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).norm_eq_one 0, mul_one,
      Real.norm_of_nonneg (by positivity)]
  rw [expNegLoss_apply, expNegLoss_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, hdiff_norm]
  have hlog : harmonicState t 0 ≤ 1 + Real.log ((t : ℝ) + 1) := by
    rw [harmonicState_apply]; exact harmonic_sum_le_one_add_log t
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht3 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
  have hexp_state : 1 / (Real.exp 1 * ((t : ℝ) + 1)) ≤ Real.exp (-(harmonicState t 0)) := by
    have h1 : Real.exp (-(1 + Real.log ((t : ℝ) + 1))) ≤ Real.exp (-(harmonicState t 0)) :=
      Real.exp_le_exp.mpr (neg_le_neg hlog)
    rwa [show Real.exp (-(1 + Real.log ((t : ℝ) + 1))) = 1 / (Real.exp 1 * ((t : ℝ) + 1)) by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log ht1,
        ← one_div, ← one_div, one_div_mul_one_div]] at h1
  have hexp_step : 1 / ((t : ℝ) + 3) ≤ 1 - Real.exp (-(1 / ((t : ℝ) + 2))) := by
    have hinv : (Real.exp (1 / ((t : ℝ) + 2)))⁻¹ ≤ (1 + 1 / ((t : ℝ) + 2))⁻¹ :=
      inv_anti₀ (by positivity)
        (by simpa [add_comm] using Real.add_one_le_exp (1 / ((t : ℝ) + 2)))
    rw [← Real.exp_neg, show (1 + 1 / ((t : ℝ) + 2))⁻¹ = ((t : ℝ) + 2) / ((t : ℝ) + 3) by
      field_simp; ring] at hinv
    linarith [show (1 : ℝ) - ((t : ℝ) + 2) / ((t : ℝ) + 3) = 1 / ((t : ℝ) + 3) by
      field_simp; ring]
  have hquad :
      a * (1 / ((t : ℝ) + 2)) ^ 2 ≤
        (1 - Real.exp (-(1 / ((t : ℝ) + 2)))) * Real.exp (-(harmonicState t 0)) := by
    have ha_le : a * (1 / ((t : ℝ) + 2)) ^ 2 ≤ (1 / Real.exp 1) / ((t : ℝ) + 2) ^ 2 := by
      calc a * (1 / ((t : ℝ) + 2)) ^ 2 ≤ (1 / Real.exp 1) * (1 / ((t : ℝ) + 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right ha.2 (sq_nonneg _)
        _ = (1 / Real.exp 1) / ((t : ℝ) + 2) ^ 2 := by rw [one_div_pow, mul_one_div]
    have hden : (1 / Real.exp 1) / ((t : ℝ) + 2) ^ 2 ≤
          (1 / ((t : ℝ) + 3)) * (1 / (Real.exp 1 * ((t : ℝ) + 1))) := by
      rw [show (1 / ((t : ℝ) + 3)) * (1 / (Real.exp 1 * ((t : ℝ) + 1))) =
          (1 / Real.exp 1) / (((t : ℝ) + 1) * ((t : ℝ) + 3)) by field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hmul : (1 / ((t : ℝ) + 3)) * (1 / (Real.exp 1 * ((t : ℝ) + 1))) ≤
          (1 - Real.exp (-(1 / ((t : ℝ) + 2)))) * Real.exp (-(harmonicState t 0)) :=
      mul_le_mul hexp_step hexp_state (by positivity)
        ((div_nonneg zero_le_one ht3.le).trans hexp_step)
    exact ha_le.trans (hden.trans hmul)
  have hsplit : Real.exp (-(harmonicState (t + 1) 0)) =
      Real.exp (-(1 / ((t : ℝ) + 2))) * Real.exp (-(harmonicState t 0)) := by
    rw [harmonicState_succ, neg_add, add_comm (-(harmonicState t 0)), Real.exp_add]
  rw [hsplit]
  linarith

/-- Example 1 satisfies the sufficient-decrease condition (`a = 1 / e`, `appendix.tex:57-75`). -/
theorem harmonicState_suff_desc :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ,
      expNegLoss (harmonicState (t + 1)) +
          ((a * ‖harmonicState (t + 1) - harmonicState t‖ ^ 2 : ℝ) : EReal) ≤
        expNegLoss (harmonicState t) :=
  ⟨1 / Real.exp 1, div_pos one_pos (Real.exp_pos 1),
    harmonicState_suff_desc_of_mem ⟨div_pos one_pos (Real.exp_pos 1), le_rfl⟩⟩

private theorem tendsto_harmonicState_coord_atTop :
    Filter.Tendsto (fun t ↦ harmonicState t 0) Filter.atTop Filter.atTop := by
  have hfun : (fun t ↦ harmonicState t 0) =
      (fun n ↦ ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))) ∘ (fun t ↦ t + 1) := by
    ext t; simp [harmonicState_apply]
  rw [hfun]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (Filter.tendsto_add_atTop_nat 1)

/-- `harmonicState` is unbounded (`appendix.tex:75`). -/
theorem not_isBounded_harmonicState :
    ¬ Bornology.IsBounded (Set.range harmonicState) := by
  intro hbdd
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_ball 0).mp hbdd
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp tendsto_harmonicState_coord_atTop (C + 1))
  have hmem : harmonicState N ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) C := hC ⟨N, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hmem
  have hle : |harmonicState N 0| ≤ ‖harmonicState N‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (harmonicState N) 0
  linarith [le_abs_self (harmonicState N 0), hN N le_rfl]

/-- `harmonicState` does not converge to any point in `ℝ` (`appendix.tex:75`). -/
theorem not_exists_tendsto_harmonicState :
    ¬ ∃ zStar : EuclideanSpace ℝ (Fin 1),
      Filter.Tendsto harmonicState Filter.atTop (𝓝 zStar) := by
  rintro ⟨zStar, hz⟩
  exact not_isBounded_harmonicState (Metric.isBounded_range_of_tendsto harmonicState hz)

private lemma log_succ_le_harmonic_sum (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
    rw [Real.log_div hn2.ne' hn1.ne'] at hlog
    have hsub : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hsub] at hlog
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

/-- Example 1 (`harmonicState`, `expNegLoss`) also satisfies the relative-error condition
(`b = 1`), showing boundedness is the sole violated hypothesis of Theorem 6.5. -/
theorem harmonicState_rel_err :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℕ,
      ∃ v ∈ limitingSubdiff expNegLoss (harmonicState (t + 1)),
        ‖v‖ ≤ b * ‖harmonicState (t + 1) - harmonicState t‖ := by
  refine ⟨1, one_pos, fun t ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ Real.exp (-(y 0))
  let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hg_cd : ContDiff ℝ 1 g := Real.contDiff_exp.comp e0.contDiff.neg
  let zNext := harmonicState (t + 1)
  have hsub_single : VariationalAnalysis.limitingSubdiff expNegLoss zNext = {fderiv ℝ g zNext} := by
    rw [expNegLoss_def]
    exact VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hg_cd.contDiffAt
  have hfderiv : fderiv ℝ g zNext = (-Real.exp (-(zNext 0))) • e0 := by
    have hfd : HasFDerivAt g (Real.exp (-(zNext 0)) • (-e0)) zNext := by
      simpa [Function.comp_def, e0] using
        (Real.hasDerivAt_exp (-(zNext 0))).comp_hasFDerivAt zNext e0.hasFDerivAt.neg
    rw [smul_neg, ← neg_smul] at hfd
    exact hfd.fderiv
  let v : EuclideanSpace ℝ (Fin 1) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm (fderiv ℝ g zNext)
  have hv_mem : v ∈ limitingSubdiff expNegLoss zNext := by
    rw [mem_limitingSubdiff_iff, LinearIsometryEquiv.apply_symm_apply, hsub_single]
    exact Set.mem_singleton _
  have hv_norm : ‖v‖ ≤ Real.exp (-(zNext 0)) := by
    rw [← LinearIsometryEquiv.norm_map
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) v,
      LinearIsometryEquiv.apply_symm_apply, hfderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun w ↦ ?_
    simp only [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    have hw : |e0 w| ≤ ‖w‖ := by
      simpa [e0, Real.norm_eq_abs] using PiLp.norm_apply_le w 0
    exact mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
  have hlog_le : Real.log ((t : ℝ) + 3) ≤ zNext 0 := by
    have h1 := log_succ_le_harmonic_sum (t + 2)
    have hcast : ((t + 2 : ℕ) : ℝ) + 1 = (t : ℝ) + 3 := by push_cast; ring
    rw [hcast] at h1
    simpa [zNext, harmonicState_apply] using h1
  have ht3 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
  have hexp_le : Real.exp (-(zNext 0)) ≤ 1 / ((t : ℝ) + 3) := by
    calc Real.exp (-(zNext 0)) ≤ Real.exp (-Real.log ((t : ℝ) + 3)) :=
          Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      _ = 1 / ((t : ℝ) + 3) := by rw [Real.exp_neg, Real.exp_log ht3, one_div]
  have hdiff_norm : ‖harmonicState (t + 1) - harmonicState t‖ = 1 / ((t : ℝ) + 2) := by
    have hdiff_eq :
        harmonicState (t + 1) - harmonicState t =
          ((1 : ℝ) / ((t : ℝ) + 2)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i
      rw [Fin.eq_zero i]
      simp only [PiLp.sub_apply, harmonicState_apply, Finset.sum_range_succ, Nat.cast_add,
        Nat.cast_one, add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul]
      rw [show ((t : ℝ) + 1 + 1) = (t : ℝ) + 2 by ring]
      simp [EuclideanSpace.single]
    rw [hdiff_eq, norm_smul,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).norm_eq_one 0, mul_one,
      Real.norm_of_nonneg (by positivity)]
  refine ⟨v, hv_mem, ?_⟩
  rw [one_mul, hdiff_norm]
  have hden : 1 / ((t : ℝ) + 3) ≤ 1 / ((t : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hv_norm.trans (hexp_le.trans hden)

/-- Sharp Appendix B Example 11.1 (`sections/appendix.tex:L56-76`): `expNegLoss` and
`harmonicState` satisfy all hypotheses of Theorem 6.5 except boundedness, and `harmonicState`
fails to converge. -/
theorem example_violation_of_boundedness_sharp :
    IsProperFun expNegLoss ∧
      LowerSemicontinuous expNegLoss ∧
      (∃ m : ℝ, ∀ x, (m : EReal) ≤ expNegLoss x) ∧
      IsPaperKLFunction expNegLoss ∧
      (∃ a : ℝ, 0 < a ∧ ∀ t : ℕ,
        expNegLoss (harmonicState (t + 1)) +
            ((a * ‖harmonicState (t + 1) - harmonicState t‖ ^ 2 : ℝ) : EReal) ≤
          expNegLoss (harmonicState t)) ∧
      (∃ b : ℝ, 0 < b ∧ ∀ t : ℕ,
        ∃ v ∈ limitingSubdiff expNegLoss (harmonicState (t + 1)),
          ‖v‖ ≤ b * ‖harmonicState (t + 1) - harmonicState t‖) ∧
      (∀ (zHat : EuclideanSpace ℝ (Fin 1)) (σ : ℕ → ℕ),
        StrictMono σ → Filter.Tendsto (harmonicState ∘ σ) Filter.atTop (𝓝 zHat) →
          Filter.Tendsto (fun j ↦ expNegLoss (harmonicState (σ j))) Filter.atTop
            (𝓝 (expNegLoss zHat))) ∧
      ¬ Bornology.IsBounded (Set.range harmonicState) ∧
      ¬ ∃ zStar : EuclideanSpace ℝ (Fin 1),
        Filter.Tendsto harmonicState Filter.atTop (𝓝 zStar) := by
  have hcont : Continuous expNegLoss := by
    rw [expNegLoss_def, EReal.continuous_coe_iff]
    exact Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).neg
  exact ⟨isProperFun_expNegLoss, lowerSemicontinuous_expNegLoss, bddBelow_expNegLoss,
    isPaperKLFunction_expNegLoss, harmonicState_suff_desc, harmonicState_rel_err,
    fun zHat _ _ hlim ↦ (hcont.tendsto zHat).comp hlim,
    not_isBounded_harmonicState, not_exists_tendsto_harmonicState⟩

/-- Example 2 objective function `f(z_0, z_1) = (z_0^2 + z_1^2) / 2` (`appendix.tex:79`). -/
def quadBowlLoss (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((z 0 ^ 2 + z 1 ^ 2) / 2 : ℝ) : EReal)

theorem quadBowlLoss_def :
    quadBowlLoss = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (((z 0 ^ 2 + z 1 ^ 2) / 2 : ℝ) : EReal) := by
  rfl

@[simp] theorem quadBowlLoss_apply (z : EuclideanSpace ℝ (Fin 2)) :
    quadBowlLoss z = (((z 0 ^ 2 + z 1 ^ 2) / 2 : ℝ) : EReal) := by
  rfl

theorem isProperFun_quadBowlLoss : IsProperFun quadBowlLoss := by
  rw [isProperFun_iff]
  exact ⟨⟨0, by simp⟩, fun x ↦ by simp⟩

theorem lowerSemicontinuous_quadBowlLoss : LowerSemicontinuous quadBowlLoss := by
  have hcont : Continuous quadBowlLoss := by
    rw [quadBowlLoss_def, EReal.continuous_coe_iff]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2)).div_const 2
  exact hcont.lowerSemicontinuous

/-- Example 2 partial-update sequence (`appendix.tex:81`):
`z^{(t+1)} = (z_0^{(t)} - 0.1 z_0^{(t)}, z_1^{(t)})`. -/
def partialStepSeq (z₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => z₀
  | t + 1 =>
    WithLp.toLp 2 ![partialStepSeq z₀ t 0 - (1 / 10 : ℝ) * partialStepSeq z₀ t 0,
      partialStepSeq z₀ t 1]

theorem partialStepSeq_def (z₀ : EuclideanSpace ℝ (Fin 2)) :
    partialStepSeq z₀ = fun t ↦ Nat.rec z₀ (fun _ prev ↦
      WithLp.toLp 2 ![prev 0 - (1 / 10 : ℝ) * prev 0, prev 1]) t := by
  funext t
  induction t with
  | zero => rfl
  | succ k ih =>
    have hs : partialStepSeq z₀ (k + 1) =
        WithLp.toLp 2 ![partialStepSeq z₀ k 0 - (1 / 10 : ℝ) * partialStepSeq z₀ k 0,
          partialStepSeq z₀ k 1] := rfl
    rw [hs, ih]

@[simp] theorem partialStepSeq_zero (z₀ : EuclideanSpace ℝ (Fin 2)) :
    partialStepSeq z₀ 0 = z₀ := by
  rfl

@[simp] theorem partialStepSeq_succ_zero (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    partialStepSeq z₀ (t + 1) 0 = (9 / 10 : ℝ) * partialStepSeq z₀ t 0 := by
  change (WithLp.toLp 2 ![partialStepSeq z₀ t 0 - (1 / 10 : ℝ) * partialStepSeq z₀ t 0,
    partialStepSeq z₀ t 1]) 0 = _
  simp only [Matrix.cons_val_zero]
  ring

@[simp] theorem partialStepSeq_succ_one (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    partialStepSeq z₀ (t + 1) 1 = partialStepSeq z₀ t 1 := by
  change (WithLp.toLp 2 ![partialStepSeq z₀ t 0 - (1 / 10 : ℝ) * partialStepSeq z₀ t 0,
    partialStepSeq z₀ t 1]) 1 = _
  simp

theorem partialStepSeq_coord0 (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    partialStepSeq z₀ t 0 = (9 / 10 : ℝ) ^ t * z₀ 0 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [partialStepSeq_succ_zero, ih, pow_succ']
    ring

theorem partialStepSeq_coord1 (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    partialStepSeq z₀ t 1 = z₀ 1 := by
  induction t with
  | zero => simp
  | succ k ih => rw [partialStepSeq_succ_one, ih]

private theorem norm_sq_partialStepSeq_sub (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖ ^ 2 =
      ((1 / 10 : ℝ) * partialStepSeq z₀ t 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, partialStepSeq_succ_zero,
    partialStepSeq_succ_one]
  ring

/-- Exact sufficient-descent identity with `a = 9.5 = 19 / 2` for Example 2
(`appendix.tex:89`). -/
theorem partialStepSeq_suff_desc_eq (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    quadBowlLoss (partialStepSeq z₀ (t + 1)) +
        (((19 / 2 : ℝ) * ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖ ^ 2 : ℝ) : EReal) =
      quadBowlLoss (partialStepSeq z₀ t) := by
  rw [quadBowlLoss_apply, quadBowlLoss_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff,
    norm_sq_partialStepSeq_sub, partialStepSeq_succ_zero, partialStepSeq_succ_one]
  ring

/-- Example 2 satisfies the sufficient-descent condition for `a = 9.5` (`appendix.tex:89-90`). -/
theorem partialStepSeq_suff_desc (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ,
      quadBowlLoss (partialStepSeq z₀ (t + 1)) +
          ((a * ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖ ^ 2 : ℝ) : EReal) ≤
        quadBowlLoss (partialStepSeq z₀ t) :=
  ⟨19 / 2, by norm_num, fun t ↦ (partialStepSeq_suff_desc_eq z₀ t).le⟩

/-- `partialStepSeq z₀` converges to `(0, z₀ 1)` (`appendix.tex:90-91`). -/
theorem tendsto_partialStepSeq (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (partialStepSeq z₀) Filter.atTop (𝓝 (WithLp.toLp 2 ![0, z₀ 1])) := by
  have hpi : Filter.Tendsto (fun t i ↦ partialStepSeq z₀ t i) Filter.atTop
      (𝓝 ![0, z₀ 1]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · dsimp
      have hpow : Filter.Tendsto (fun t : ℕ ↦ (9 / 10 : ℝ) ^ t) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [partialStepSeq_coord0] using hpow.mul_const (z₀ 0)
    · dsimp
      exact tendsto_const_nhds.congr fun t ↦ (partialStepSeq_coord1 z₀ t).symm
  have hcomp : Filter.Tendsto (fun t ↦ WithLp.toLp 2 (fun i ↦ partialStepSeq z₀ t i))
      Filter.atTop (𝓝 (WithLp.toLp 2 ![0, z₀ 1])) :=
    ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).tendsto _).comp hpi
  simpa using hcomp

theorem isBounded_partialStepSeq (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Bornology.IsBounded (Set.range (partialStepSeq z₀)) :=
  Metric.isBounded_range_of_tendsto (partialStepSeq z₀) (tendsto_partialStepSeq z₀)

theorem bddBelow_quadBowlLoss :
    ∃ m : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), (m : EReal) ≤ quadBowlLoss x :=
  ⟨0, fun x ↦ by
    rw [quadBowlLoss_apply, EReal.coe_le_coe_iff]
    positivity⟩

private theorem fderiv_quadBowl (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 ^ 2 + w 1 ^ 2) / 2) z =
      (z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (z 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 ^ 2)
      (((2 : ℝ) * z 0) • e0) z := by
    simpa [e0, nsmul_eq_mul] using e0.hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 ^ 2)
      (((2 : ℝ) * z 1) • e1) z := by
    simpa [e1, nsmul_eq_mul] using e1.hasFDerivAt.pow 2
  have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 ^ 2 + w 1 ^ 2) / 2)
      ((1 / 2 : ℝ) • (((2 : ℝ) * z 0) • e0 + ((2 : ℝ) * z 1) • e1)) z := by
    simpa [div_eq_inv_mul] using (h0.add h1).const_mul (1 / 2 : ℝ)
  have hfd : (1 / 2 : ℝ) • (((2 : ℝ) * z 0) • e0 + ((2 : ℝ) * z 1) • e1) =
      (z 0) • e0 + (z 1) • e1 := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hfd] at hsum
  exact hsum.fderiv

private theorem limitingSubdiff_quadBowlLoss (z : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.limitingSubdiff quadBowlLoss z =
      {(z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (z 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)} := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (w 0 ^ 2 + w 1 ^ 2) / 2
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hg_cd : ContDiff ℝ 1 g :=
    (((e0.contDiff.pow 2).add (e1.contDiff.pow 2)).div_const 2)
  rw [quadBowlLoss_def, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
    hg_cd.contDiffAt, fderiv_quadBowl z]

/-- Whenever `z₀ 1 ≠ 0`, the limit `(0, z₀ 1)` of `partialStepSeq z₀` is not a critical point
of `quadBowlLoss` (`appendix.tex:90-92`). -/
theorem not_isCriticalPoint_partialStepSeq_limit {z₀ : EuclideanSpace ℝ (Fin 2)} (hz : z₀ 1 ≠ 0) :
    ¬ IsCriticalPoint quadBowlLoss (WithLp.toLp 2 ![0, z₀ 1]) := by
  let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, z₀ 1]
  intro hcrit
  rw [isCriticalPoint_iff, mem_limitingSubdiff_iff, map_zero,
    limitingSubdiff_quadBowlLoss zStar, Set.mem_singleton_iff] at hcrit
  have heval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) hcrit
  change (0 : ℝ) =
    zStar 0 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 +
      zStar 1 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 at heval
  have hs0 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
  have hs1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  have hz1 : zStar 1 = z₀ 1 := by simp [zStar]
  rw [hs0, hs1, hz1] at heval
  exact hz (by linarith)

private theorem norm_limitingSubdiff_quadBowlLoss_ge {z : EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ limitingSubdiff quadBowlLoss z) :
    ‖z‖ ≤ ‖v‖ := by
  have hv' : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v =
      (z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (z 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    have hmem := mem_limitingSubdiff_iff.mp hv
    rwa [limitingSubdiff_quadBowlLoss z, Set.mem_singleton_iff] at hmem
  by_cases hz : z = 0
  · subst hz
    simp
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have heval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v) z = ‖z‖ ^ 2 := by
    rw [hv']
    change z 0 * z 0 + z 1 * z 1 = ‖z‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hle : ‖z‖ ^ 2 ≤ ‖v‖ * ‖z‖ := by
    calc ‖z‖ ^ 2 = |(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v) z| := by
          rw [heval, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v‖ * ‖z‖ :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v).le_opNorm z
      _ = ‖v‖ * ‖z‖ := by rw [LinearIsometryEquiv.norm_map]
  exact le_of_mul_le_mul_right (by linarith) hz_pos

theorem isPaperKLFunction_quadBowlLoss : IsPaperKLFunction quadBowlLoss := by
  rw [isPaperKLFunction_iff]
  refine ⟨isProperFun_quadBowlLoss, lowerSemicontinuous_quadBowlLoss, fun x₀ hx₀ ↦ ?_⟩
  rw [hasPaperKLAt_def]
  let φ : ℝ → ℝ := fun s ↦ 2 * Real.sqrt s
  have hset0 : {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < ⊤} = Set.Ici 0 := by
    ext s; simp [WithTop.coe_lt_top]
  have hset1 : {s : ℝ | 0 < s ∧ (s : WithTop ℝ) < ⊤} = Set.Ioi 0 := by
    ext s; simp [WithTop.coe_lt_top]
  have hconc : ConcaveOn ℝ (Set.Ici 0) φ := by
    have h1 : ConcaveOn ℝ (Set.Ici 0) (fun s : ℝ ↦ (2 : ℝ) • s ^ (1 / 2 : ℝ)) :=
      (Real.concaveOn_rpow (by norm_num) (by norm_num)).smul (by norm_num)
    exact h1.congr fun s _ ↦ by dsimp [φ]; rw [Real.sqrt_eq_rpow]
  have hderiv_at : ∀ s : ℝ, 0 < s → HasDerivAt φ (1 / Real.sqrt s) s := fun s hs ↦ by
    have h1 := (Real.hasDerivAt_sqrt hs.ne').const_mul 2
    have hmul : 2 * (1 / (2 * Real.sqrt s)) = 1 / Real.sqrt s := by
      have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      field_simp
    rwa [hmul] at h1
  refine ⟨hx₀, ⊤, Set.univ, φ, WithTop.coe_lt_top 0, Filter.univ_mem,
    fun s _ _ ↦ by dsimp [φ]; positivity, by simp [φ], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hset0]; exact (continuous_const.mul Real.continuous_sqrt).continuousOn
  · rw [hset0]; exact hconc
  · rw [hset1]; exact contDiffOn_const.mul (contDiffOn_id.sqrt fun s hs ↦ hs.ne')
  · intro s hs _
    rw [(hderiv_at s hs).deriv]
    exact div_pos one_pos (Real.sqrt_pos.mpr hs)
  · intro x _ _ hx_gt _ hne
    have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin 2), (quadBowlLoss z).toReal = ‖z‖ ^ 2 / 2 :=
      fun z ↦ by
        rw [quadBowlLoss_apply, EReal.toReal_coe, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
    have hgap_pos : 0 < (quadBowlLoss x).toReal - (quadBowlLoss x₀).toReal := sub_pos.mpr hx_gt
    have hgap_le : (quadBowlLoss x).toReal - (quadBowlLoss x₀).toReal ≤ ‖x‖ ^ 2 / 2 := by
      rw [hnorm_sq x, hnorm_sq x₀]
      linarith [sq_nonneg ‖x₀‖]
    have hx_pos : 0 < ‖x‖ := by
      have hpos : 0 < ‖x‖ ^ 2 / 2 := lt_of_lt_of_le hgap_pos hgap_le
      by_contra hle
      have h0 : ‖x‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0] at hpos
      norm_num at hpos
    have hsqrt_le : Real.sqrt ((quadBowlLoss x).toReal - (quadBowlLoss x₀).toReal) ≤
        ‖x‖ / Real.sqrt 2 := by
      calc Real.sqrt ((quadBowlLoss x).toReal - (quadBowlLoss x₀).toReal) ≤
            Real.sqrt (‖x‖ ^ 2 / 2) := Real.sqrt_le_sqrt hgap_le
        _ = ‖x‖ / Real.sqrt 2 := by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx_pos.le]
    have hderiv_ge : Real.sqrt 2 / ‖x‖ ≤
        deriv φ ((quadBowlLoss x).toReal - (quadBowlLoss x₀).toReal) := by
      rw [(hderiv_at _ hgap_pos).deriv]
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hdiv : Real.sqrt 2 / ‖x‖ = 1 / (‖x‖ / Real.sqrt 2) := by field_simp
      rw [hdiv]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hgap_pos) hsqrt_le
    have hdist : ‖x‖ ≤ Metric.infDist 0 (limitingSubdiff quadBowlLoss x) :=
      (Metric.le_infDist hne).mpr fun v hv ↦ by
        rw [dist_zero_left]; exact norm_limitingSubdiff_quadBowlLoss_ge hv
    have hge1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc (1 : ℝ) ≤ Real.sqrt 2 := hge1
      _ = (Real.sqrt 2 / ‖x‖) * ‖x‖ := by field_simp [hx_pos.ne']
      _ ≤ deriv φ ((quadBowlLoss x).toReal - (quadBowlLoss x₀).toReal) *
          Metric.infDist 0 (limitingSubdiff quadBowlLoss x) :=
          mul_le_mul hderiv_ge hdist (norm_nonneg _)
            ((by positivity : 0 ≤ Real.sqrt 2 / ‖x‖).trans hderiv_ge)

/-- Whenever `z₀ 1 ≠ 0`, `partialStepSeq z₀` violates the relative-error condition for
`quadBowlLoss`. -/
theorem not_relErr_partialStepSeq {z₀ : EuclideanSpace ℝ (Fin 2)} (hz : z₀ 1 ≠ 0) :
    ¬ ∃ b : ℝ, 0 < b ∧ ∀ t : ℕ,
      ∃ v ∈ limitingSubdiff quadBowlLoss (partialStepSeq z₀ (t + 1)),
        ‖v‖ ≤ b * ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖ := by
  rintro ⟨b, _, hrel⟩
  have hnorm_eq : ∀ t : ℕ,
      ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖ =
        (1 / 10 : ℝ) * (9 / 10 : ℝ) ^ t * |z₀ 0| := fun t ↦ by
    have hsq := norm_sq_partialStepSeq_sub z₀ t
    rw [partialStepSeq_coord0] at hsq
    have hpos1 : 0 ≤ ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖ := norm_nonneg _
    have hpos2 : 0 ≤ (1 / 10 : ℝ) * (9 / 10 : ℝ) ^ t * |z₀ 0| := by positivity
    have hsq2 : ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖ ^ 2 =
        ((1 / 10 : ℝ) * (9 / 10 : ℝ) ^ t * |z₀ 0|) ^ 2 := by
      rw [hsq, mul_pow, mul_pow, mul_pow, sq_abs]
      ring
    nlinarith
  have hstep_lim : Filter.Tendsto
      (fun t : ℕ ↦ b * ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun t : ℕ ↦ (9 / 10 : ℝ) ^ t) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [hnorm_eq, mul_assoc] using (hpow.const_mul (b * (1 / 10 : ℝ))).mul_const |z₀ 0|
  obtain ⟨t, ht⟩ := Metric.tendsto_atTop.mp hstep_lim |z₀ 1| (abs_pos.mpr hz)
  have hlt : b * ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖ < |z₀ 1| := by
    have hdist := ht t le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  obtain ⟨v, hv, hv_norm⟩ := hrel t
  have hv_eq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v =
      (partialStepSeq z₀ (t + 1) 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (partialStepSeq z₀ (t + 1) 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    have hmem := mem_limitingSubdiff_iff.mp hv
    rwa [limitingSubdiff_quadBowlLoss (partialStepSeq z₀ (t + 1)), Set.mem_singleton_iff] at hmem
  let u1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hu1_norm : ‖u1‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 1
  have hv_ge : |z₀ 1| ≤ ‖v‖ := by
    have heval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v) u1 = z₀ 1 := by
      rw [hv_eq]
      change partialStepSeq z₀ (t + 1) 0 * u1 0 + partialStepSeq z₀ (t + 1) 1 * u1 1 = z₀ 1
      have hs0 : u1 0 = 0 := by simp [u1]
      have hs1 : u1 1 = 1 := by simp [u1]
      rw [hs0, hs1, partialStepSeq_coord1]
      ring
    calc |z₀ 1| = |(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v) u1| := by rw [heval]
      _ ≤ ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v‖ * ‖u1‖ :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v).le_opNorm u1
      _ = ‖v‖ := by rw [hu1_norm, mul_one, LinearIsometryEquiv.norm_map]
  linarith

/-- Pointwise KL property of `quadBowlLoss` at every point of `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasPaperKLAt_quadBowlLoss (x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasPaperKLAt quadBowlLoss x₀ := by
  have hx₀_dom : x₀ ∈ SetValuedMap.dom (limitingSubdiff quadBowlLoss) := by
    rw [SetValuedMap.mem_dom_iff]
    refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
      ((x₀ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (x₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)), ?_⟩
    rw [mem_limitingSubdiff_iff, LinearIsometryEquiv.apply_symm_apply,
      limitingSubdiff_quadBowlLoss x₀]
    exact Set.mem_singleton _
  exact (isPaperKLFunction_iff.mp isPaperKLFunction_quadBowlLoss).2.2 x₀ hx₀_dom

/-- Sharp Appendix B Example 11.2 (`sections/appendix.tex:L78-92`): for any `z₀` with `z₀ 1 ≠ 0`,
`quadBowlLoss` and `partialStepSeq z₀` satisfy all hypotheses of Theorem 6.5 except the
relative-error condition, and `partialStepSeq z₀` converges to the non-critical point
`(0, z₀ 1)`. -/
theorem example_violation_of_relative_error_sharp {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz : z₀ 1 ≠ 0) :
    IsProperFun quadBowlLoss ∧
      LowerSemicontinuous quadBowlLoss ∧
      (∃ m : ℝ, ∀ x, (m : EReal) ≤ quadBowlLoss x) ∧
      IsPaperKLFunction quadBowlLoss ∧
      Bornology.IsBounded (Set.range (partialStepSeq z₀)) ∧
      (∃ a : ℝ, 0 < a ∧ ∀ t : ℕ,
        quadBowlLoss (partialStepSeq z₀ (t + 1)) +
            ((a * ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖ ^ 2 : ℝ) : EReal) ≤
          quadBowlLoss (partialStepSeq z₀ t)) ∧
      (∀ (zHat : EuclideanSpace ℝ (Fin 2)) (σ : ℕ → ℕ),
        StrictMono σ → Filter.Tendsto (partialStepSeq z₀ ∘ σ) Filter.atTop (𝓝 zHat) →
          Filter.Tendsto (fun j ↦ quadBowlLoss (partialStepSeq z₀ (σ j))) Filter.atTop
            (𝓝 (quadBowlLoss zHat))) ∧
      (¬ ∃ b : ℝ, 0 < b ∧ ∀ t : ℕ,
        ∃ v ∈ limitingSubdiff quadBowlLoss (partialStepSeq z₀ (t + 1)),
          ‖v‖ ≤ b * ‖partialStepSeq z₀ (t + 1) - partialStepSeq z₀ t‖) ∧
      Filter.Tendsto (partialStepSeq z₀) Filter.atTop (𝓝 (WithLp.toLp 2 ![0, z₀ 1])) ∧
      ¬ IsCriticalPoint quadBowlLoss (WithLp.toLp 2 ![0, z₀ 1]) := by
  have hcont : Continuous quadBowlLoss := by
    rw [quadBowlLoss_def, EReal.continuous_coe_iff]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2)).div_const 2
  exact ⟨isProperFun_quadBowlLoss, lowerSemicontinuous_quadBowlLoss, bddBelow_quadBowlLoss,
    isPaperKLFunction_quadBowlLoss, isBounded_partialStepSeq z₀, partialStepSeq_suff_desc z₀,
    fun zHat _ _ hlim ↦ (hcont.tendsto zHat).comp hlim,
    not_relErr_partialStepSeq hz, tendsto_partialStepSeq z₀,
    not_isCriticalPoint_partialStepSeq_limit hz⟩

end Counterexamples

end Papers.arxiv_2410_07704
