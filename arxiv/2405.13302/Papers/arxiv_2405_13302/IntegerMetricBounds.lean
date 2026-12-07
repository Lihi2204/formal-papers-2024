module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonwoo Kang, Heehyun Park, "Accelerated
   Evaluation of Ollivier-Ricci Curvature Lower Bounds: Bridging Theory and Computation",
   arXiv:2405.13302 (v1), https://arxiv.org/abs/2405.13302v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13302.Defs

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Kantorovich Duality and Ollivier–Ricci Curvature Lower Bounds on Integer Metric Spaces

Formalization of Proposition 1, Theorem 1,
Theorem 2, Corollary 1,
Theorem 3, and the Kantorovich duality lower bound in Appendix A.2
of Kang and Park (`arXiv:2405.13302v1`).

## Main declarations

- `Papers.arxiv_2405_13302.wassersteinEDist_one_toReal_eq_sSup_lipschitz`:
  Kantorovich–Rubinstein duality for finitely supported probability
  measures on discrete metric spaces.
- `Papers.arxiv_2405_13302.wassersteinEDist_le_jostLiuGeneralBound`,
  `Papers.arxiv_2405_13302.jostLiuGeneralBound_le_ollivierCurvature`:
  upper bound on `W₁(μ_x, μ_y)` and lower bound on `κ(x, y)` on integer metric spaces
  (Theorem 1, proved via the three-case decomposition in Appendix A.1).
- `Papers.arxiv_2405_13302.wassersteinEDist_lazyMeasure_le`,
  `Papers.arxiv_2405_13302.ollivierCurvature_lazyMeasure_ge`:
  Wasserstein upper bound and curvature lower bound for `α`-lazy random walks.
- `Papers.arxiv_2405_13302.wassersteinEDist_le_fastWassersteinBound`,
  `Papers.arxiv_2405_13302.fastCurvatureBound_le_ollivierCurvature`:
  main laziness-decomposed upper bound on `W₁` and lower bound on `κ`.
- `Papers.arxiv_2405_13302.wassersteinEDist_le_one_add_two_pos`,
  `Papers.arxiv_2405_13302.neg_two_pos_le_ollivierCurvature`:
  direct Kantorovich duality lower bound `κ(x, y) ≥ -2(1 - μ_x(y) - μ_y(x))_+`
  (Appendix A.2, lines 526–544).

## Source correspondence

- Proposition 1 (`main.tex`, lines 162–171):
  `integral_sub_integral_le_wassersteinEDist_one_toReal`,
  `exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one_toReal`,
  `wassersteinEDist_one_toReal_eq_sSup_lipschitz`.
- Theorem 1 (`main.tex`, lines 191–202, proof lines 405–470):
  `jostLiuGeneral_three_case_algebra`, `wassersteinEDist_le_jostLiuGeneralBound`,
  `jostLiuGeneralBound_le_ollivierCurvature`.
- Theorem 2 (`main.tex`, lines 211–216, proof lines 472–484):
  `wassersteinEDist_lazyMeasure_le`.
- Corollary 1, Eq. (6) (`main.tex`, lines 218–224, proof lines 486–503):
  `ollivierCurvature_lazyMeasure_ge`.
- Theorem 3 (`main.tex`, lines 230–242, proof lines 505–523):
  `wassersteinEDist_le_fastWassersteinBound`, `fastCurvatureBound_le_ollivierCurvature`.
- Appendix A.2 (`main.tex`, lines 526–544): `wassersteinEDist_le_one_add_two_pos`,
  `neg_two_pos_le_ollivierCurvature`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2405_13302

/-! ### 1. Finite-Support Measure Utilities and Kantorovich–Rubinstein Duality -/

section KantorovichDuality

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

omit [MetricSpace X] [DiscreteMeasurableSpace X] in
private lemma finset_nonempty_of_measure_compl_eq_zero {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Finset X} (hS : μ (S : Set X)ᶜ = 0) : S.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  simp only [Finset.coe_empty, compl_empty, measure_univ] at hS
  exact one_ne_zero hS

omit [MetricSpace X] in
private lemma measure_finset_eq_sum (μ : Measure X) (S : Finset X) :
    μ (S : Set X) = ∑ x ∈ S, μ {x} := by
  have hbi : (S : Set X) = ⋃ x ∈ S, ({x} : Set X) := by
    ext z
    simp
  rw [hbi, measure_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy])
    (fun x _ ↦ measurableSet_singleton x)]

omit [MetricSpace X] in
private lemma sum_singleton_toReal_eq_one {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Finset X} (hS : μ (S : Set X)ᶜ = 0) :
    ∑ x ∈ S, (μ {x}).toReal = 1 := by
  have huniv : μ (S : Set X) = 1 := by
    have hadd := measure_add_measure_compl (s := (S : Set X)) (μ := μ)
      MeasurableSet.of_discrete
    rw [hS, add_zero, measure_univ] at hadd
    exact hadd
  rw [measure_finset_eq_sum] at huniv
  have hne : ∀ x ∈ S, μ {x} ≠ ⊤ := fun x _ ↦ measure_ne_top μ {x}
  rw [← ENNReal.toReal_sum hne, huniv, ENNReal.toReal_one]

omit [MetricSpace X] in
private lemma measure_eq_finiteProbMeasure_of_compl_eq_zero {μ : Measure X}
    [IsProbabilityMeasure μ] {S : Finset X} (hS : μ (S : Set X)ᶜ = 0) :
    μ = MeasureTheory.finiteProbMeasure (fun x : S ↦ x.1) (fun x : S ↦ (μ {x.1}).toReal) := by
  classical
  ext E _
  rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  have hsplit : μ E = μ (E ∩ (S : Set X)) + μ (E \ (S : Set X)) :=
    (measure_inter_add_sdiff E MeasurableSet.of_discrete).symm
  have hdiff0 : μ (E \ (S : Set X)) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl (s := E) (t := (S : Set X))) hS
  rw [hsplit, hdiff0, add_zero]
  have hinter : E ∩ (S : Set X) = ⋃ x ∈ S.filter (· ∈ E), ({x} : Set X) := by
    ext z
    simp [and_comm]
  rw [hinter, measure_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy])
    (fun x _ ↦ measurableSet_singleton x), Finset.sum_filter, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x.1 ∈ E
  · simp [hx, Set.indicator, ENNReal.ofReal_toReal (measure_ne_top μ {x.1})]
  · simp [hx, Set.indicator]

omit [MetricSpace X] in
private lemma integral_eq_sum_of_compl_eq_zero {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Finset X} (hS : μ (S : Set X)ᶜ = 0) (f : X → ℝ) :
    ∫ z, f z ∂μ = ∑ z ∈ S, (μ {z}).toReal * f z := by
  conv_lhs => rw [measure_eq_finiteProbMeasure_of_compl_eq_zero hS]
  rw [MeasureTheory.integral_finiteProbMeasure
      (x := fun x : S ↦ x.1) (w := fun x : S ↦ (μ {x.1}).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg),
    ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]

omit [MetricSpace X] in
private lemma integrable_of_compl_eq_zero {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Finset X} (hS : μ (S : Set X)ᶜ = 0) (f : X → ℝ) :
    Integrable f μ := by
  rw [measure_eq_finiteProbMeasure_of_compl_eq_zero hS]
  exact MeasureTheory.integrable_finiteProbMeasure _ _ _

/-- For finitely supported probability measures `μ` and `ν` on a discrete metric space,
`W₁(μ, ν) ≠ ⊤`. -/
theorem wassersteinEDist_one_ne_top_of_finset {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Sx Sy : Finset X} (hSx : μ (Sx : Set X)ᶜ = 0) (hSy : ν (Sy : Set X)ᶜ = 0) :
    TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ := by
  rw [measure_eq_finiteProbMeasure_of_compl_eq_zero hSx,
    measure_eq_finiteProbMeasure_of_compl_eq_zero hSy]
  have hwμ : MeasureTheory.IsWeightVec (fun a : Sx ↦ (μ {a.1}).toReal) :=
    ⟨fun _ ↦ ENNReal.toReal_nonneg, by
      rw [Finset.sum_coe_sort Sx (fun a ↦ (μ {a}).toReal)]
      exact sum_singleton_toReal_eq_one hSx⟩
  have hwν : MeasureTheory.IsWeightVec (fun b : Sy ↦ (ν {b.1}).toReal) :=
    ⟨fun _ ↦ ENNReal.toReal_nonneg, by
      rw [Finset.sum_coe_sort Sy (fun b ↦ (ν {b}).toReal)]
      exact sum_singleton_toReal_eq_one hSy⟩
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun a : Sx ↦ a.1) (fun b : Sy ↦ b.1) (MeasureTheory.isDiscreteCoupling_mul hwμ hwν)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun a _ ↦ ENNReal.sum_ne_top.2 fun b _ ↦ ?_) hle
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top a.1 b.1)

/-- **Weak Kantorovich–Rubinstein duality (Proposition 1, upper bound direction).**
For any `1`-Lipschitz function `f : X → ℝ` and finitely supported probability measures `μ, ν`,
`∫ z, f z ∂μ - ∫ z, f z ∂ν ≤ W₁(μ, ν).toReal`. -/
theorem integral_sub_integral_le_wassersteinEDist_one_toReal {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Sx Sy : Finset X} (hSx : μ (Sx : Set X)ᶜ = 0) (hSy : ν (Sy : Set X)ᶜ = 0)
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    ∫ z, f z ∂μ - ∫ z, f z ∂ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf
    (integrable_of_compl_eq_zero hSx f) (integrable_of_compl_eq_zero hSy f)
  exact (ENNReal.ofReal_le_iff_le_toReal
    (wassersteinEDist_one_ne_top_of_finset hSx hSy)).1 hkr

/-- **Kantorovich–Rubinstein dual attainment.**
For finitely supported probability measures `μ, ν`, there exists a `1`-Lipschitz function
`f : X → ℝ` attaining `∫ z, f z ∂μ - ∫ z, f z ∂ν = W₁(μ, ν).toReal`. -/
theorem exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one_toReal {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Sx Sy : Finset X} (hSx : μ (Sx : Set X)ᶜ = 0) (hSy : ν (Sy : Set X)ᶜ = 0) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧
      ∫ z, f z ∂μ - ∫ z, f z ∂ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  classical
  have hSx_ne : Sx.Nonempty := finset_nonempty_of_measure_compl_eq_zero hSx
  have hSy_ne : Sy.Nonempty := finset_nonempty_of_measure_compl_eq_zero hSy
  have hwμ : MeasureTheory.IsWeightVec (fun a : Sx ↦ (μ {a.1}).toReal) :=
    ⟨fun _ ↦ ENNReal.toReal_nonneg, by
      rw [Finset.sum_coe_sort Sx (fun a ↦ (μ {a}).toReal)]
      exact sum_singleton_toReal_eq_one hSx⟩
  have hwν : MeasureTheory.IsWeightVec (fun b : Sy ↦ (ν {b.1}).toReal) :=
    ⟨fun _ ↦ ENNReal.toReal_nonneg, by
      rw [Finset.sum_coe_sort Sy (fun b ↦ (ν {b}).toReal)]
      exact sum_singleton_toReal_eq_one hSy⟩
  let pμ : PMF Sx := PMF.ofFintype (fun a : Sx ↦ μ {a.1}) <| by
    rw [Finset.sum_coe_sort Sx (fun a ↦ μ {a}), ← measure_finset_eq_sum]
    have hadd := measure_add_measure_compl (s := (Sx : Set X)) (μ := μ)
      MeasurableSet.of_discrete
    rw [hSx, add_zero, measure_univ] at hadd
    exact hadd
  let pν : PMF Sy := PMF.ofFintype (fun b : Sy ↦ ν {b.1}) <| by
    rw [Finset.sum_coe_sort Sy (fun b ↦ ν {b}), ← measure_finset_eq_sum]
    have hadd := measure_add_measure_compl (s := (Sy : Set X)) (μ := ν)
      MeasurableSet.of_discrete
    rw [hSy, add_zero, measure_univ] at hadd
    exact hadd
  let c : Sx × Sy → ℝ := fun q ↦ dist q.1.1 q.2.1
  obtain ⟨A, φ, ψ, hAmin, hfeas, heq⟩ := TauCeti.exists_cost_eq_finiteDualValue c pμ pν
  obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun a : Sx ↦ a.1) (fun b : Sy ↦ b.1) hwμ hwν
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
  rw [← measure_eq_finiteProbMeasure_of_compl_eq_zero hSx,
    ← measure_eq_finiteProbMeasure_of_compl_eq_zero hSy] at hWeq
  let Aopt : TauCeti.TransportMatrix pμ pν :=
    TauCeti.TransportMatrix.ofRealFun (f := fun q ↦ W q.1 q.2)
      ⟨fun q ↦ hW.nonneg q.1 q.2,
       fun a ↦ by simpa [pμ] using hW.sum_snd a,
       fun b ↦ by simpa [pν] using hW.sum_fst b⟩
  have hcost_ge : (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ A.cost c := by
    have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      (p := 1) one_ne_zero ENNReal.one_ne_top
      (fun a : Sx ↦ a.1) (fun b : Sy ↦ b.1)
      (W := fun a b ↦ A.toRealFun (a, b))
      ⟨fun a b ↦ A.toRealFun_nonneg (a, b),
       fun a ↦ by simpa [pμ] using A.sum_toRealFun_row a,
       fun b ↦ by simpa [pν] using A.sum_toRealFun_col b⟩
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
    rw [← measure_eq_finiteProbMeasure_of_compl_eq_zero hSx,
      ← measure_eq_finiteProbMeasure_of_compl_eq_zero hSy] at hle
    have hsum_eq : (∑ a : Sx, ∑ b : Sy, ENNReal.ofReal (A.toRealFun (a, b)) * edist a.1 b.1) =
        ENNReal.ofReal (A.cost c) := by
      rw [A.cost_def, Fintype.sum_prod_type,
        ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg dist_nonneg (A.toRealFun_nonneg (a, b)))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun b _ ↦
        mul_nonneg dist_nonneg (A.toRealFun_nonneg (a, b)))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [edist_dist, mul_comm (dist a.1 b.1),
        ENNReal.ofReal_mul (A.toRealFun_nonneg (a, b))]
    rw [hsum_eq] at hle
    have hnn : 0 ≤ A.cost c := by
      rw [A.cost_def]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg dist_nonneg (A.toRealFun_nonneg q)
    simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hopt_cost : Aopt.cost c = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have hsum_eq : ENNReal.ofReal (Aopt.cost c) = TauCeti.wassersteinEDist 1 μ ν := by
      rw [hWeq, TauCeti.TransportMatrix.cost_ofRealFun, Fintype.sum_prod_type,
        ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg dist_nonneg (hW.nonneg a b))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ mul_nonneg dist_nonneg (hW.nonneg a b))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [edist_dist, mul_comm (dist a.1 b.1), ENNReal.ofReal_mul (hW.nonneg a b)]
    have hnn : 0 ≤ Aopt.cost c := by
      rw [TauCeti.TransportMatrix.cost_ofRealFun]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg dist_nonneg (hW.nonneg q.1 q.2)
    rw [← hsum_eq, ENNReal.toReal_ofReal hnn]
  have hcost_eq : A.cost c = (TauCeti.wassersteinEDist 1 μ ν).toReal :=
    le_antisymm (hopt_cost ▸ hAmin Aopt) hcost_ge
  have huniv_ne : (Finset.univ : Finset Sy).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨hSy_ne.choose, hSy_ne.choose_spec⟩⟩
  let f : X → ℝ := fun z ↦ Finset.univ.inf' huniv_ne fun b : Sy ↦ dist z b.1 - ψ b
  have hlip : LipschitzWith 1 f := LipschitzWith.of_le_add fun z₁ z₂ ↦ by
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_eq_inf' huniv_ne (fun b : Sy ↦ dist z₂ b.1 - ψ b)
    have hfz₂ : f z₂ = dist z₂ b₀.1 - ψ b₀ := hb₀
    rw [hfz₂]
    refine (Finset.inf'_le (fun b : Sy ↦ dist z₁ b.1 - ψ b) (Finset.mem_univ b₀)).trans ?_
    linarith [dist_triangle z₁ z₂ b₀.1]
  refine ⟨f, hlip, le_antisymm
    (integral_sub_integral_le_wassersteinEDist_one_toReal hSx hSy hlip) ?_⟩
  rw [← hcost_eq, heq, TauCeti.finiteDualValue_def,
    integral_eq_sum_of_compl_eq_zero hSx f, integral_eq_sum_of_compl_eq_zero hSy f,
    ← Finset.sum_coe_sort Sx, ← Finset.sum_coe_sort Sy]
  have h1 : (∑ a : Sx, (pμ a).toReal * φ a) ≤ ∑ a : Sx, (μ {a.1}).toReal * f a.1 := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    simp only [pμ, PMF.ofFintype_apply]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact Finset.le_inf' (s := Finset.univ) huniv_ne
      (f := fun b : Sy ↦ dist a.1 b.1 - ψ b) fun b _ ↦ by linarith [hfeas a b]
  have h2 : (∑ b : Sy, (pν b).toReal * ψ b) ≤ -(∑ b : Sy, (ν {b.1}).toReal * f b.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    simp only [pν, PMF.ofFintype_apply, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hle : f b.1 ≤ -ψ b := by
      have h0 := Finset.inf'_le (fun d : Sy ↦ dist b.1 d.1 - ψ d) (Finset.mem_univ b)
      simp only [dist_self, zero_sub] at h0
      exact h0
    linarith
  linarith

/-- Normalized Kantorovich–Rubinstein attainment with `f x₀ = 0`. -/
theorem exists_lipschitzWith_one_apply_eq_zero_integral_sub_eq {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Sx Sy : Finset X} (hSx : μ (Sx : Set X)ᶜ = 0) (hSy : ν (Sy : Set X)ᶜ = 0) (x₀ : X) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧ f x₀ = 0 ∧
      ∫ z, f z ∂μ - ∫ z, f z ∂ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  obtain ⟨g, hglip, hg⟩ :=
    exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one_toReal hSx hSy
  let f : X → ℝ := fun z ↦ g z - g x₀
  have hflip : LipschitzWith 1 f := LipschitzWith.of_le_add fun a b ↦ by
    have hab := hglip.le_add_mul a b
    simp only [NNReal.coe_one, one_mul] at hab
    dsimp only [f]
    linarith
  refine ⟨f, hflip, sub_self _, ?_⟩
  rw [integral_eq_sum_of_compl_eq_zero hSx f, integral_eq_sum_of_compl_eq_zero hSy f,
    ← hg, integral_eq_sum_of_compl_eq_zero hSx g, integral_eq_sum_of_compl_eq_zero hSy g]
  simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_singleton_toReal_eq_one hSx, sum_singleton_toReal_eq_one hSy, one_mul]
  ring

/-- **Proposition 1 (Kantorovich Duality).**
For finitely supported probability measures `μ, ν` on a discrete metric space,
`W₁(μ, ν).toReal = sSup { ∫ f dμ - ∫ f dν | f is 1-Lipschitz }`. -/
theorem wassersteinEDist_one_toReal_eq_sSup_lipschitz {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Sx Sy : Finset X} (hSx : μ (Sx : Set X)ᶜ = 0) (hSy : ν (Sy : Set X)ᶜ = 0) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      sSup { r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ r = ∫ z, f z ∂μ - ∫ z, f z ∂ν } := by
  obtain ⟨f, hlip, hf⟩ :=
    exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one_toReal hSx hSy
  symm
  refine IsGreatest.csSup_eq ⟨⟨f, hlip, hf.symm⟩, ?_⟩
  rintro r ⟨g, hglip, rfl⟩
  exact integral_sub_integral_le_wassersteinEDist_one_toReal hSx hSy hglip

end KantorovichDuality

/-! ### 2. Theorem 1: Lower Bound of ORC on Integer Metric Spaces -/

section TheoremGeneral

/-- Three-case algebraic inequality from Appendix A.1 (`main.tex`, lines 418–455):
when `sMin ≤ sMax` and `-1 ≤ t ≤ 1`,
`(1 - sMin) + ((1 - t) / 2) * (A + B) ≤ 1 + (posPart A + posPart B - sMin)`. -/
theorem jostLiuGeneral_three_case_algebra {p_xy p_yx sMax sMin t : ℝ}
    (hs : sMin ≤ sMax) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    let A := 1 - p_xy - p_yx - sMax
    let B := 1 - p_xy - p_yx - sMin
    (1 - sMin) + ((1 - t) / 2) * (A + B) ≤ 1 + (posPart A + posPart B - sMin) := by
  intro A B
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  have hw0 : 0 ≤ (1 - t) / 2 := by linarith
  have hw1 : (1 - t) / 2 ≤ 1 := by linarith
  rcases lt_trichotomy A 0 with hA_neg | hA_zero | hA_pos
  · -- A < 0
    rcases le_or_gt 0 B with hB_nonneg | hB_neg
    · -- Case 2: A < 0 ≤ B
      rw [posPart_of_nonpos hA_neg.le, posPart_of_nonneg hB_nonneg]
      have h1 : ((1 - t) / 2) * (A + B) ≤ ((1 - t) / 2) * B :=
        mul_le_mul_of_nonneg_left (by linarith) hw0
      have h2 : ((1 - t) / 2) * B ≤ 1 * B := mul_le_mul_of_nonneg_right hw1 hB_nonneg
      linarith
    · -- Case 3: A ≤ B < 0
      rw [posPart_of_nonpos hA_neg.le, posPart_of_nonpos hB_neg.le]
      have h1 : ((1 - t) / 2) * (A + B) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw0 (by linarith)
      linarith
  · -- A = 0 ≤ B (Case 1 boundary)
    have hB_nonneg : 0 ≤ B := hA_zero ▸ hAB
    rw [posPart_of_nonneg hA_zero.ge, posPart_of_nonneg hB_nonneg]
    have h1 : ((1 - t) / 2) * (A + B) ≤ 1 * (A + B) :=
      mul_le_mul_of_nonneg_right hw1 (by linarith)
    linarith
  · -- Case 1: 0 < A ≤ B
    have hB_nonneg : 0 ≤ B := le_trans hA_pos.le hAB
    rw [posPart_of_nonneg hA_pos.le, posPart_of_nonneg hB_nonneg]
    have h1 : ((1 - t) / 2) * (A + B) ≤ 1 * (A + B) :=
      mul_le_mul_of_nonneg_right hw1 (by linarith)
    linarith

private lemma pair_max_min_identities (a b : ℝ) :
    min a b + max a b = a + b ∧
    min a b + max 0 (a - b) = a ∧
    min a b + max 0 (b - a) = b := by
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h, max_eq_left (sub_nonpos.2 h),
      max_eq_right (sub_nonneg.2 h)]
  · simp [min_eq_right h, max_eq_left h, max_eq_right (sub_nonneg.2 h),
      max_eq_left (sub_nonpos.2 h), add_comm b a]

/-- **Theorem 1 (Wasserstein upper bound).**
In a metric space `(X, d)` with integer-valued metric equipped with unit-ball-supported,
finitely supported local probability measures `μ_x`, for any adjacent pair `x, y` (`dist x y = 1`)
and finite set `C` of common neighbors (`z ∈ C ↔ dist x z = 1 ∧ dist y z = 1`),
`W₁(μ_x, μ_y).toReal ≤ jostLiuGeneralWassersteinBound μ C x y`. -/
theorem wassersteinEDist_le_jostLiuGeneralBound {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hInt : IsIntegerMetric X) (μ : X → Measure X)
    [∀ z, IsProbabilityMeasure (μ z)] (hsupp : IsUnitBallSupported μ)
    (hfin : IsFinitelySupported μ) {x y : X} (hxy : dist x y = 1)
    {C : Finset X} (hC : ∀ z : X, z ∈ C ↔ dist x z = 1 ∧ dist y z = 1) :
    (TauCeti.wassersteinEDist 1 (μ x) (μ y)).toReal ≤
      jostLiuGeneralWassersteinBound μ C x y := by
  classical
  obtain ⟨Sx0, hSx0⟩ := (isFinitelySupported_def _).1 hfin x
  obtain ⟨Sy0, hSy0⟩ := (isFinitelySupported_def _).1 hfin y
  let Sx : Finset X := Sx0 ∪ ({y} ∪ C)
  let Sy : Finset X := Sy0 ∪ ({x} ∪ C)
  have hSx : μ x (Sx : Set X)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 (Finset.coe_subset.2 Finset.subset_union_left))
      hSx0
  have hSy : μ y (Sy : Set X)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 (Finset.coe_subset.2 Finset.subset_union_left))
      hSy0
  obtain ⟨f, hlip, hfx0, hf_eq⟩ :=
    exists_lipschitzWith_one_apply_eq_zero_integral_sub_eq hSx hSy x
  rw [← hf_eq, integral_eq_sum_of_compl_eq_zero hSx f,
    integral_eq_sum_of_compl_eq_zero hSy f, jostLiuGeneralWassersteinBound_def]
  have hy_not_C : y ∉ C := fun hy ↦ by
    have := (hC y).1 hy
    simp at this
  have hx_not_C : x ∉ C := fun hx ↦ by
    have := (hC x).1 hx
    simp at this
  have hy_sub_Sx : insert y C ⊆ Sx := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzC
    · simp [Sx]
    · simp [Sx, hzC]
  have hx_sub_Sy : insert x C ⊆ Sy := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzC
    · simp [Sy]
    · simp [Sy, hzC]
  let Ox : Finset X := Sx \ insert y C
  let Oy : Finset X := Sy \ insert x C
  have hsum_Sx : ∑ z ∈ Sx, (μ x {z}).toReal * f z =
      (μ x {y}).toReal * f y + ∑ z ∈ C, (μ x {z}).toReal * f z +
        ∑ u ∈ Ox, (μ x {u}).toReal * f u := by
    rw [← Finset.sum_sdiff hy_sub_Sx, Finset.sum_insert hy_not_C]
    ring
  have hsum_Sy : ∑ z ∈ Sy, (μ y {z}).toReal * f z =
      (μ y {x}).toReal * f x + ∑ z ∈ C, (μ y {z}).toReal * f z +
        ∑ v ∈ Oy, (μ y {v}).toReal * f v := by
    rw [← Finset.sum_sdiff hx_sub_Sy, Finset.sum_insert hx_not_C]
    ring
  have hmass_Ox : ∑ u ∈ Ox, (μ x {u}).toReal =
      1 - (μ x {y}).toReal - ∑ z ∈ C, (μ x {z}).toReal := by
    have h1 := sum_singleton_toReal_eq_one hSx
    rw [← Finset.sum_sdiff hy_sub_Sx, Finset.sum_insert hy_not_C] at h1
    linarith
  have hmass_Oy : ∑ v ∈ Oy, (μ y {v}).toReal =
      1 - (μ y {x}).toReal - ∑ z ∈ C, (μ y {z}).toReal := by
    have h1 := sum_singleton_toReal_eq_one hSy
    rw [← Finset.sum_sdiff hx_sub_Sy, Finset.sum_insert hx_not_C] at h1
    linarith
  have hfy_bounds : -1 ≤ f y ∧ f y ≤ 1 := by
    have h1 := hlip.le_add_mul y x
    have h2 := hlip.le_add_mul x y
    simp only [NNReal.coe_one, one_mul, dist_comm, hxy, hfx0] at h1
    simp only [NNReal.coe_one, one_mul, hxy, hfx0] at h2
    exact ⟨by linarith, by linarith⟩
  have hOx_bound : ∑ u ∈ Ox, (μ x {u}).toReal * f u ≤ ∑ u ∈ Ox, (μ x {u}).toReal := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    by_cases hdu : dist x u ≤ 1
    · rcases hInt.eq_or_dist_eq_one_of_dist_le_one hdu with rfl | hdu1
      · simp [hfx0]
      · have hfu : f u ≤ 1 := by
          have h1 := hlip.le_add_mul u x
          simp only [NNReal.coe_one, one_mul, dist_comm, hdu1, hfx0] at h1
          linarith
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hfu
    · push Not at hdu
      simp [(isUnitBallSupported_def _).1 hsupp x u hdu]
  have hOy_neg : -(∑ v ∈ Oy, (μ y {v}).toReal * f v) ≤
      (∑ v ∈ Oy, (μ y {v}).toReal) * (1 - f y) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← mul_neg]
    by_cases hdv : dist y v ≤ 1
    · rcases hInt.eq_or_dist_eq_one_of_dist_le_one hdv with rfl | hdv1
      · exact mul_le_mul_of_nonneg_left (by linarith [hfy_bounds.2]) ENNReal.toReal_nonneg
      · have hfv : -f v ≤ 1 - f y := by
          have h1 := hlip.le_add_mul y v
          simp only [NNReal.coe_one, one_mul, hdv1] at h1
          linarith
        exact mul_le_mul_of_nonneg_left hfv ENNReal.toReal_nonneg
    · push Not at hdv
      simp [(isUnitBallSupported_def _).1 hsupp y v hdv]
  have hC_bound : ∑ z ∈ C, ((μ x {z}).toReal - (μ y {z}).toReal) * f z ≤
      ∑ z ∈ C, (max 0 ((μ x {z}).toReal - (μ y {z}).toReal) * min 1 (1 + f y) +
        max 0 ((μ y {z}).toReal - (μ x {z}).toReal) * min 1 (1 - f y)) := by
    refine Finset.sum_le_sum fun z hz ↦ ?_
    obtain ⟨hxz, hyz⟩ := (hC z).1 hz
    have hfz1 : f z ≤ 1 := by
      have h1 := hlip.le_add_mul z x
      rw [NNReal.coe_one, one_mul, dist_comm, hxz, hfx0] at h1
      linarith
    have hfz_y_pos : f z ≤ 1 + f y := by
      have h1 := hlip.le_add_mul z y
      rw [NNReal.coe_one, one_mul, dist_comm, hyz] at h1
      linarith
    have hfz_min_pos : f z ≤ min 1 (1 + f y) := le_min hfz1 hfz_y_pos
    have hfz_neg1 : -f z ≤ 1 := by
      have h1 := hlip.le_add_mul x z
      rw [NNReal.coe_one, one_mul, hxz, hfx0] at h1
      linarith
    have hfz_y : -f z ≤ 1 - f y := by
      have h1 := hlip.le_add_mul y z
      rw [NNReal.coe_one, one_mul, hyz] at h1
      linarith
    have hfz_min_neg : -f z ≤ min 1 (1 - f y) := le_min hfz_neg1 hfz_y
    rcases le_total (μ x {z}).toReal (μ y {z}).toReal with hle | hge
    · rw [max_eq_left (sub_nonpos.2 hle), max_eq_right (sub_nonneg.2 hle), zero_mul, zero_add]
      have hnonneg : 0 ≤ (μ y {z}).toReal - (μ x {z}).toReal := sub_nonneg.2 hle
      nlinarith
    · rw [max_eq_right (sub_nonneg.2 hge), max_eq_left (sub_nonpos.2 hge), zero_mul, add_zero]
      have hnonneg : 0 ≤ (μ x {z}).toReal - (μ y {z}).toReal := sub_nonneg.2 hge
      nlinarith
  let sMin := ∑ z ∈ C, min (μ x {z}).toReal (μ y {z}).toReal
  let sMax := ∑ z ∈ C, max (μ x {z}).toReal (μ y {z}).toReal
  let A := 1 - (μ x {y}).toReal - (μ y {x}).toReal - sMax
  let B := 1 - (μ x {y}).toReal - (μ y {x}).toReal - sMin
  have hs_le : sMin ≤ sMax :=
    Finset.sum_le_sum fun z _ ↦ min_le_max
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  have hEx : sMin + ∑ z ∈ C, max 0 ((μ x {z}).toReal - (μ y {z}).toReal) =
      ∑ z ∈ C, (μ x {z}).toReal := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ (pair_max_min_identities _ _).2.1
  have hEy : sMin + ∑ z ∈ C, max 0 ((μ y {z}).toReal - (μ x {z}).toReal) =
      ∑ z ∈ C, (μ y {z}).toReal := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ (pair_max_min_identities _ _).2.2
  have hs_sum : sMin + sMax = ∑ z ∈ C, (μ x {z}).toReal + ∑ z ∈ C, (μ y {z}).toReal := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ (pair_max_min_identities _ _).1
  have hsplit : ∑ z ∈ Sx, (μ x {z}).toReal * f z - ∑ z ∈ Sy, (μ y {z}).toReal * f z =
      (μ x {y}).toReal * f y +
      ∑ z ∈ C, ((μ x {z}).toReal - (μ y {z}).toReal) * f z +
      ∑ u ∈ Ox, (μ x {u}).toReal * f u -
      ∑ v ∈ Oy, (μ y {v}).toReal * f v := by
    rw [hsum_Sx, hsum_Sy, hfx0, mul_zero, zero_add]
    have hsub : ∑ z ∈ C, (μ x {z}).toReal * f z - ∑ z ∈ C, (μ y {z}).toReal * f z =
        ∑ z ∈ C, ((μ x {z}).toReal - (μ y {z}).toReal) * f z := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    linarith [hsub]
  have hC_expand : ∑ z ∈ C, (max 0 ((μ x {z}).toReal - (μ y {z}).toReal) * min 1 (1 + f y) +
      max 0 ((μ y {z}).toReal - (μ x {z}).toReal) * min 1 (1 - f y)) =
      (∑ z ∈ C, (μ x {z}).toReal - sMin) * min 1 (1 + f y) +
      (∑ z ∈ C, (μ y {z}).toReal - sMin) * min 1 (1 - f y) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    congr 1 <;> congr 1 <;> linarith [hEx, hEy]
  rw [hsplit]
  rw [hC_expand] at hC_bound
  rw [hmass_Oy] at hOy_neg
  have hlin_comb : ∑ z ∈ Sx, (μ x {z}).toReal * f z - ∑ z ∈ Sy, (μ y {z}).toReal * f z ≤
      (μ x {y}).toReal * f y +
      ((∑ z ∈ C, (μ x {z}).toReal - sMin) * min 1 (1 + f y) +
       (∑ z ∈ C, (μ y {z}).toReal - sMin) * min 1 (1 - f y)) +
      (1 - (μ x {y}).toReal - ∑ z ∈ C, (μ x {z}).toReal) +
      (1 - (μ y {x}).toReal - ∑ z ∈ C, (μ y {z}).toReal) * (1 - f y) := by
    linarith [hC_bound, hOx_bound, hOy_neg, hmass_Ox, hmass_Oy]
  change _ ≤ 1 + (posPart A + posPart B - sMin)
  rcases le_or_gt (f y) 0 with hfy_nonpos | hfy_pos
  · -- Subcase `f y ≤ 0`, so `min 1 (1 + f y) = 1 + f y` and `min 1 (1 - f y) = 1`
    have hmin1 : min 1 (1 + f y) = 1 + f y := min_eq_right (by linarith)
    have hmin2 : min 1 (1 - f y) = 1 := min_eq_left (by linarith)
    rw [hmin1, hmin2] at hlin_comb
    have h_alg : (μ x {y}).toReal * f y +
        ((∑ z ∈ C, (μ x {z}).toReal - sMin) * (1 + f y) +
         (∑ z ∈ C, (μ y {z}).toReal - sMin) * 1) +
        (1 - (μ x {y}).toReal - ∑ z ∈ C, (μ x {z}).toReal) +
        (1 - (μ y {x}).toReal - ∑ z ∈ C, (μ y {z}).toReal) * (1 - f y) =
        (1 - sMin) + B + (-f y) * A := by
      dsimp only [A, B]
      have hs_max : sMax = ∑ z ∈ C, (μ x {z}).toReal + ∑ z ∈ C, (μ y {z}).toReal - sMin := by
        linarith [hs_sum]
      rw [hs_max]
      ring
    have ht0 : 0 ≤ -f y := by linarith
    have ht1 : -f y ≤ 1 := by linarith [hfy_bounds.1]
    rcases le_or_gt 0 B with hB0 | hBneg
    · rw [posPart_of_nonneg hB0]
      rcases le_or_gt 0 A with hA0 | hAneg
      · rw [posPart_of_nonneg hA0]
        have hmul : (-f y) * A ≤ 1 * A := mul_le_mul_of_nonneg_right ht1 hA0
        linarith
      · rw [posPart_of_nonpos hAneg.le]
        have hmul : (-f y) * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hAneg.le
        linarith
    · have hAneg : A < 0 := lt_of_le_of_lt hAB hBneg
      rw [posPart_of_nonpos hAneg.le, posPart_of_nonpos hBneg.le]
      have hmul : (-f y) * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hAneg.le
      linarith
  · -- Subcase `0 < f y ≤ 1`, so `min 1 (1 + f y) = 1` and `min 1 (1 - f y) = 1 - f y`
    have hmin1 : min 1 (1 + f y) = 1 := min_eq_left (by linarith)
    have hmin2 : min 1 (1 - f y) = 1 - f y := min_eq_right (by linarith)
    rw [hmin1, hmin2] at hlin_comb
    have h_alg : (μ x {y}).toReal * f y +
        ((∑ z ∈ C, (μ x {z}).toReal - sMin) * 1 +
         (∑ z ∈ C, (μ y {z}).toReal - sMin) * (1 - f y)) +
        (1 - (μ x {y}).toReal - ∑ z ∈ C, (μ x {z}).toReal) +
        (1 - (μ y {x}).toReal - ∑ z ∈ C, (μ y {z}).toReal) * (1 - f y) =
        (1 - sMin) + (1 - f y) * B := by
      dsimp only [B]
      ring
    have ht0 : 0 ≤ 1 - f y := by linarith [hfy_bounds.2]
    have ht1 : 1 - f y ≤ 1 := by linarith
    have hA_nonneg : 0 ≤ posPart A := posPart_nonneg A
    rcases le_or_gt 0 B with hB0 | hBneg
    · rw [posPart_of_nonneg hB0]
      have hmul : (1 - f y) * B ≤ 1 * B := mul_le_mul_of_nonneg_right ht1 hB0
      linarith
    · rw [posPart_of_nonpos hBneg.le]
      have hmul : (1 - f y) * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hBneg.le
      linarith

/-- **Theorem 1 (Ollivier–Ricci curvature lower bound).**
Under the hypotheses of `wassersteinEDist_le_jostLiuGeneralBound`,
`jostLiuGeneralCurvatureBound μ C x y ≤ ollivierCurvature (localKernel μ) x y`. -/
theorem jostLiuGeneralBound_le_ollivierCurvature {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hInt : IsIntegerMetric X) (μ : X → Measure X)
    [∀ z, IsProbabilityMeasure (μ z)] (hsupp : IsUnitBallSupported μ)
    (hfin : IsFinitelySupported μ) {x y : X} (hxy : dist x y = 1)
    {C : Finset X} (hC : ∀ z : X, z ∈ C ↔ dist x z = 1 ∧ dist y z = 1) :
    jostLiuGeneralCurvatureBound μ C x y ≤ ollivierCurvature (localKernel μ) x y := by
  rw [jostLiuGeneralCurvatureBound_def, ollivierCurvature_localKernel_of_dist_eq_one μ hxy]
  have hW := wassersteinEDist_le_jostLiuGeneralBound hInt μ hsupp hfin hxy hC
  rw [jostLiuGeneralWassersteinBound_def] at hW
  linarith

end TheoremGeneral

/-! ### 3. Theorem 2, Corollary 1, and Theorem 3 -/

section LazinessAndMain

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- **Theorem 2.**
For `α ∈ [0, 1]`, finitely supported probability measures `μ x, μ y`, and adjacent `x, y`
(`dist x y = 1`), the `α`-lazy measures satisfy
`W₁(μ_x^α, μ_y^α).toReal ≤ (1 - α) * W₁(μ_x, μ_y).toReal + α`. -/
theorem wassersteinEDist_lazyMeasure_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (μ : X → Measure X) [∀ z, IsProbabilityMeasure (μ z)] {x y : X}
    {Sx Sy : Finset X} (hSx : μ x (Sx : Set X)ᶜ = 0) (hSy : μ y (Sy : Set X)ᶜ = 0)
    (hxy : dist x y = 1) :
    (TauCeti.wassersteinEDist 1 (lazyMeasure α μ x) (lazyMeasure α μ y)).toReal ≤
      (1 - α) * (TauCeti.wassersteinEDist 1 (μ x) (μ y)).toReal + α := by
  have hfin_orig : TauCeti.wassersteinEDist 1 (μ x) (μ y) ≠ ⊤ :=
    wassersteinEDist_one_ne_top_of_finset hSx hSy
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · have h1 : lazyMeasure 1 μ x = Measure.dirac x := by simp [lazyMeasure_def]
    have h2 : lazyMeasure 1 μ y = Measure.dirac y := by simp [lazyMeasure_def]
    rw [h1, h2, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero x y,
      edist_dist, hxy, ENNReal.ofReal_one, ENNReal.toReal_one]
    ring_nf
    exact le_rfl
  · have h1α_pos : 0 < 1 - α := sub_pos.2 hα_lt
    have hSx_ne : Sx.Nonempty := finset_nonempty_of_measure_compl_eq_zero hSx
    have hSy_ne : Sy.Nonempty := finset_nonempty_of_measure_compl_eq_zero hSy
    have hwμ : MeasureTheory.IsWeightVec (fun a : Sx ↦ (μ x {a.1}).toReal) :=
      ⟨fun _ ↦ ENNReal.toReal_nonneg, by
        rw [Finset.sum_coe_sort Sx (fun a ↦ (μ x {a}).toReal)]
        exact sum_singleton_toReal_eq_one hSx⟩
    have hwν : MeasureTheory.IsWeightVec (fun b : Sy ↦ (μ y {b.1}).toReal) :=
      ⟨fun _ ↦ ENNReal.toReal_nonneg, by
        rw [Finset.sum_coe_sort Sy (fun b ↦ (μ y {b}).toReal)]
        exact sum_singleton_toReal_eq_one hSy⟩
    obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
      (p := 1) one_ne_zero ENNReal.one_ne_top
      (fun a : Sx ↦ a.1) (fun b : Sy ↦ b.1) hwμ hwν
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
    rw [← measure_eq_finiteProbMeasure_of_compl_eq_zero hSx,
      ← measure_eq_finiteProbMeasure_of_compl_eq_zero hSy] at hWeq
    let px : Option Sx → X := fun o ↦ o.elim x Subtype.val
    let py : Option Sy → X := fun o ↦ o.elim y Subtype.val
    let wx : Option Sx → ℝ := fun o ↦ o.elim α fun a ↦ (1 - α) * (μ x {a.1}).toReal
    let wy : Option Sy → ℝ := fun o ↦ o.elim α fun b ↦ (1 - α) * (μ y {b.1}).toReal
    have hlazy_x : lazyMeasure α μ x = MeasureTheory.finiteProbMeasure px wx := by
      rw [lazyMeasure_def, measure_eq_finiteProbMeasure_of_compl_eq_zero hSx,
        MeasureTheory.finiteProbMeasure_def, MeasureTheory.finiteProbMeasure_def,
        Fintype.sum_option, Finset.smul_sum]
      simp only [px, wx, Option.elim_none, Option.elim_some,
        ENNReal.ofReal_mul h1α_pos.le, mul_smul]
    have hlazy_y : lazyMeasure α μ y = MeasureTheory.finiteProbMeasure py wy := by
      rw [lazyMeasure_def, measure_eq_finiteProbMeasure_of_compl_eq_zero hSy,
        MeasureTheory.finiteProbMeasure_def, MeasureTheory.finiteProbMeasure_def,
        Fintype.sum_option, Finset.smul_sum]
      simp only [py, wy, Option.elim_none, Option.elim_some,
        ENNReal.ofReal_mul h1α_pos.le, mul_smul]
    let Wα : Option Sx → Option Sy → ℝ := fun ox oy ↦
      match ox, oy with
      | none, none => α
      | none, some _ => 0
      | some _, none => 0
      | some a, some b => (1 - α) * W a b
    have hWα : MeasureTheory.IsDiscreteCoupling wx wy Wα :=
      ⟨fun ox oy ↦ by
          cases ox <;> cases oy <;> simp [Wα, hα0, mul_nonneg h1α_pos.le (hW.nonneg _ _)],
       fun ox ↦ by
          cases ox with
          | none => simp [Wα, wx, Fintype.sum_option]
          | some a =>
            simp only [Wα, wx, Option.elim_some, Fintype.sum_option, zero_add, ← Finset.mul_sum,
              hW.sum_snd a],
       fun oy ↦ by
          cases oy with
          | none => simp [Wα, wy, Fintype.sum_option]
          | some b =>
            simp only [Wα, wy, Option.elim_some, Fintype.sum_option, zero_add, ← Finset.mul_sum,
              hW.sum_fst b]⟩
    have hcost := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      (p := 1) one_ne_zero ENNReal.one_ne_top px py hWα
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, ← hlazy_x, ← hlazy_y,
      Fintype.sum_option, px, py, Wα, Option.elim_none, Option.elim_some,
      ENNReal.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at hcost
    have hle_ennreal : TauCeti.wassersteinEDist 1 (lazyMeasure α μ x) (lazyMeasure α μ y) ≤
        ENNReal.ofReal α + ENNReal.ofReal (1 - α) * TauCeti.wassersteinEDist 1 (μ x) (μ y) := by
      refine hcost.trans_eq ?_
      rw [edist_dist, hxy, ENNReal.ofReal_one, mul_one, hWeq]
      simp only [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [ENNReal.ofReal_mul h1α_pos.le, mul_assoc]
    have hrhs_ne_top :
        ENNReal.ofReal α + ENNReal.ofReal (1 - α) * TauCeti.wassersteinEDist 1 (μ x) (μ y) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_orig⟩
    have htoReal := ENNReal.toReal_mono hrhs_ne_top hle_ennreal
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_orig),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0,
        ENNReal.toReal_ofReal h1α_pos.le] at htoReal
    linarith

/-- **Corollary 1.**
For `α ∈ [0, 1]`, finitely supported probability measures `μ x, μ y`, and adjacent `x, y`
(`dist x y = 1`), the `α`-lazy Ollivier–Ricci curvature satisfies
`κ^α(x, y) ≥ (1 - α) * κ(x, y)`. -/
theorem ollivierCurvature_lazyMeasure_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (μ : X → Measure X) [∀ z, IsProbabilityMeasure (μ z)] {x y : X}
    {Sx Sy : Finset X} (hSx : μ x (Sx : Set X)ᶜ = 0) (hSy : μ y (Sy : Set X)ᶜ = 0)
    (hxy : dist x y = 1) :
    (1 - α) * ollivierCurvature (localKernel μ) x y ≤
      ollivierCurvature (localKernel (lazyMeasure α μ)) x y := by
  rw [ollivierCurvature_localKernel_of_dist_eq_one μ hxy,
    ollivierCurvature_localKernel_of_dist_eq_one (lazyMeasure α μ) hxy]
  have hW := wassersteinEDist_lazyMeasure_le hα0 hα1 μ hSx hSy hxy
  linarith

omit [MetricSpace X] [DiscreteMeasurableSpace X] in
private lemma singleton_toReal_le_one (μ : Measure X) [IsProbabilityMeasure μ] (z : X) :
    (μ {z}).toReal ≤ 1 := by
  have hle : μ {z} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
  rw [measure_univ] at hle
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

omit [MetricSpace X] in
private lemma measure_apply_eq_finset_sum {ν : Measure X} {S : Finset X}
    (hS : ν (S : Set X)ᶜ = 0) (E : Set X) :
    ν E = ∑ w ∈ S, ν {w} * E.indicator 1 w := by
  classical
  have hsplit : ν E = ν (E ∩ (S : Set X)) + ν (E \ (S : Set X)) :=
    (measure_inter_add_sdiff E MeasurableSet.of_discrete).symm
  have hdiff0 : ν (E \ (S : Set X)) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl (s := E) (t := (S : Set X))) hS
  rw [hsplit, hdiff0, add_zero]
  have hinter : E ∩ (S : Set X) = ⋃ w ∈ S.filter (· ∈ E), ({w} : Set X) := by
    ext a
    simp [and_comm]
  rw [hinter, measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
    (fun a _ ↦ measurableSet_singleton a), Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ E <;> simp [Set.indicator, hw]

omit [MetricSpace X] in
private lemma nonLazyComponent_compl_eq_zero (α : ℝ) (μ : X → Measure X) (z : X)
    {S : Finset X} (_hzS : z ∈ S) (hS : μ z (S : Set X)ᶜ = 0) :
    nonLazyComponent α μ z (S : Set X)ᶜ = 0 := by
  rw [nonLazyComponent_def, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_zero_iff]
  intro w
  rw [smul_apply, smul_eq_mul]
  by_cases hw : w ∈ (S : Set X)ᶜ
  · have hμw : μ z {w} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hw) hS
    simp [hμw]
  · simp [Measure.dirac_apply', hw]

omit [MetricSpace X] in
private lemma lazyMeasure_nonLazyComponent_eq_self {α : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α < 1) (μ : X → Measure X) (z : X) [IsProbabilityMeasure (μ z)]
    {S : Finset X} (hzS : z ∈ S) (hS : μ z (S : Set X)ᶜ = 0) (hz : α ≤ (μ z {z}).toReal) :
    lazyMeasure α (nonLazyComponent α μ) z = μ z := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hS_dirac : (Measure.dirac z) (S : Set X)ᶜ = 0 := by
    simp [hzS]
  have hS_nonLazy : nonLazyComponent α μ z (S : Set X)ᶜ = 0 :=
    nonLazyComponent_compl_eq_zero α μ z hzS hS
  ext E _
  rw [lazyMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_apply_eq_finset_sum hS_dirac E, measure_apply_eq_finset_sum hS_nonLazy E,
    measure_apply_eq_finset_sum hS E, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hwE : w ∈ E
  · simp only [Set.indicator_of_mem hwE, Pi.one_apply, mul_one, nonLazyComponent_singleton]
    have hmul : ENNReal.ofReal (1 - α) * ENNReal.ofReal ((1 - α)⁻¹) = 1 := by
      rw [← ENNReal.ofReal_mul h1α.le, mul_inv_cancel₀ h1α.ne', ENNReal.ofReal_one]
    rw [← mul_assoc, hmul, one_mul]
    by_cases hwz : w = z
    · subst hwz
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_mem (Set.mem_singleton w), Pi.one_apply, mul_one]
      have hle : ENNReal.ofReal α ≤ μ w {w} := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (μ w) {w})]
        exact ENNReal.ofReal_le_ofReal hz
      exact add_tsub_cancel_of_le hle
    · have hind : ({w} : Set X).indicator (1 : X → ℝ≥0∞) z = 0 :=
        Set.indicator_of_notMem (by simp [Ne.symm hwz]) _
      simp [hind]
  · simp [Set.indicator_of_notMem hwE]

omit [MetricSpace X] in
private lemma isProbabilityMeasure_nonLazyComponent_of_le {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (μ : X → Measure X) (z : X) [IsProbabilityMeasure (μ z)]
    {S : Finset X} (hzS : z ∈ S) (hS : μ z (S : Set X)ᶜ = 0) (hz : α ≤ (μ z {z}).toReal) :
    IsProbabilityMeasure (nonLazyComponent α μ z) := by
  refine ⟨?_⟩
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hS_nonLazy : nonLazyComponent α μ z (S : Set X)ᶜ = 0 :=
    nonLazyComponent_compl_eq_zero α μ z hzS hS
  have htop : nonLazyComponent α μ z Set.univ ≠ ⊤ := by
    rw [measure_apply_eq_finset_sum hS_nonLazy Set.univ]
    refine ENNReal.sum_ne_top.2 fun w _ ↦ ENNReal.mul_ne_top ?_ (by simp [Set.indicator])
    rw [nonLazyComponent_singleton]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sub_ne_top (measure_ne_top (μ z) {w}))
  have hrec := congrArg (fun m : Measure X ↦ m Set.univ)
    (lazyMeasure_nonLazyComponent_eq_self hα0 hα1 μ z hzS hS hz)
  rw [lazyMeasure_def, add_apply, smul_apply, smul_apply, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one,
    (inferInstance : IsProbabilityMeasure (μ z)).measure_univ] at hrec
  have hreal := congrArg ENNReal.toReal hrec
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0,
      ENNReal.toReal_ofReal h1α.le, ENNReal.toReal_one] at hreal
  have h1 : (nonLazyComponent α μ z Set.univ).toReal = 1 := by
    apply mul_left_cancel₀ h1α.ne'
    linarith
  exact (ENNReal.toReal_eq_one_iff _).1 h1

/-- **Theorem 3 (main Wasserstein upper bound).**
In an integer metric space `(X, d)` equipped with unit-ball-supported, finitely supported local
probability measures `μ_x`, for any adjacent pair `x, y` (`dist x y = 1`) with
`μ_x(x) ≤ μ_y(y)` and common neighbors `C` (`z ∈ C ↔ dist x z = 1 ∧ dist y z = 1`),
`W₁(μ_x, μ_y).toReal ≤ fastWassersteinBound μ C x y`. -/
theorem wassersteinEDist_le_fastWassersteinBound (hInt : IsIntegerMetric X) (μ : X → Measure X)
    [∀ z, IsProbabilityMeasure (μ z)] (hsupp : IsUnitBallSupported μ)
    (hfin : IsFinitelySupported μ) {x y : X} (hxy : dist x y = 1)
    (hlazy : (μ x {x}).toReal ≤ (μ y {y}).toReal)
    {C : Finset X} (hC : ∀ z : X, z ∈ C ↔ dist x z = 1 ∧ dist y z = 1) :
    (TauCeti.wassersteinEDist 1 (μ x) (μ y)).toReal ≤ fastWassersteinBound μ C x y := by
  classical
  let α := lazinessParam μ x y
  have hα_eq : α = (μ x {x}).toReal := by
    rw [show α = lazinessParam μ x y from rfl, lazinessParam_def, min_eq_left hlazy]
  have hα0 : 0 ≤ α := hα_eq ▸ ENNReal.toReal_nonneg
  have hα_le_x : α ≤ (μ x {x}).toReal := hα_eq.le
  have hα_le_y : α ≤ (μ y {y}).toReal := hα_eq ▸ hlazy
  have hα1 : α ≤ 1 := hα_eq ▸ singleton_toReal_le_one (μ x) x
  obtain ⟨Sx0, hSx0⟩ := (isFinitelySupported_def _).1 hfin x
  obtain ⟨Sy0, hSy0⟩ := (isFinitelySupported_def _).1 hfin y
  let Sx1 : Finset X := insert x Sx0
  let Sy1 : Finset X := insert y Sy0
  have hSx1 : μ x (Sx1 : Set X)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 (Finset.subset_insert _ _)) hSx0
  have hSy1 : μ y (Sy1 : Set X)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 (Finset.subset_insert _ _)) hSy0
  rcases eq_or_lt_of_le hα1 with hα_one | hα_lt_one
  · -- Degenerate pure-Dirac case `α = 1`
    have hx_one : μ x {x} = 1 := (ENNReal.toReal_eq_one_iff _).1 (hα_eq ▸ hα_one)
    have hy_one : μ y {y} = 1 :=
      (ENNReal.toReal_eq_one_iff _).1
        (le_antisymm (singleton_toReal_le_one (μ y) y) (hα_one ▸ hα_le_y))
    have hμx_dirac : μ x = Measure.dirac x := by
      ext E _
      have hcompl : μ x ({x} : Set X)ᶜ = 0 := by
        have hadd := measure_add_measure_compl (s := ({x} : Set X)) (μ := μ x)
          MeasurableSet.of_discrete
        rw [hx_one, measure_univ] at hadd
        by_contra hne
        have hlt := ENNReal.add_lt_add_left ENNReal.one_ne_top (pos_iff_ne_zero.2 hne)
        rw [add_zero, hadd] at hlt
        exact lt_irrefl 1 hlt
      by_cases hxE : x ∈ E
      · have hle : μ x {x} ≤ μ x E := measure_mono (Set.singleton_subset_iff.2 hxE)
        have hge : μ x E ≤ μ x Set.univ := measure_mono (Set.subset_univ E)
        rw [hx_one] at hle; rw [measure_univ] at hge
        simp [hxE, le_antisymm hge hle]
      · have hsub : E ⊆ ({x} : Set X)ᶜ := Set.subset_compl_singleton_iff.2 hxE
        simp [hxE, measure_mono_null hsub hcompl]
    have hμy_dirac : μ y = Measure.dirac y := by
      ext E _
      have hcompl : μ y ({y} : Set X)ᶜ = 0 := by
        have hadd := measure_add_measure_compl (s := ({y} : Set X)) (μ := μ y)
          MeasurableSet.of_discrete
        rw [hy_one, measure_univ] at hadd
        by_contra hne
        have hlt := ENNReal.add_lt_add_left ENNReal.one_ne_top (pos_iff_ne_zero.2 hne)
        rw [add_zero, hadd] at hlt
        exact lt_irrefl 1 hlt
      by_cases hyE : y ∈ E
      · have hle : μ y {y} ≤ μ y E := measure_mono (Set.singleton_subset_iff.2 hyE)
        have hge : μ y E ≤ μ y Set.univ := measure_mono (Set.subset_univ E)
        rw [hy_one] at hle; rw [measure_univ] at hge
        simp [hyE, le_antisymm hge hle]
      · have hsub : E ⊆ ({y} : Set X)ᶜ := Set.subset_compl_singleton_iff.2 hyE
        simp [hyE, measure_mono_null hsub hcompl]
    rw [fastWassersteinBound_def]
    change (TauCeti.wassersteinEDist 1 (μ x) (μ y)).toReal ≤
      α + (1 - α) * jostLiuGeneralWassersteinBound (nonLazyComponent α μ) C x y
    rw [hμx_dirac, hμy_dirac, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero x y,
      edist_dist, hxy, ENNReal.ofReal_one, ENNReal.toReal_one, hα_one]
    ring_nf
    exact le_rfl
  · -- Main case `α < 1`
    let ν : X → Measure X := fun z ↦
      if z = x then nonLazyComponent α μ x
      else if z = y then nonLazyComponent α μ y
      else Measure.dirac z
    have hνx : ν x = nonLazyComponent α μ x := by simp [ν]
    have hνy : ν y = nonLazyComponent α μ y := by
      have hyx : y ≠ x := by rintro rfl; simp at hxy
      simp [ν, hyx]
    have hν_prob : ∀ z, IsProbabilityMeasure (ν z) := fun z ↦ by
      dsimp only [ν]
      split_ifs with hzx hzy
      · subst hzx
        exact isProbabilityMeasure_nonLazyComponent_of_le hα0 hα_lt_one μ z
          (Finset.mem_insert_self z Sx0) hSx1 hα_le_x
      · subst hzy
        exact isProbabilityMeasure_nonLazyComponent_of_le hα0 hα_lt_one μ z
          (Finset.mem_insert_self z Sy0) hSy1 hα_le_y
      · infer_instance
    have hν_supp : IsUnitBallSupported ν := (isUnitBallSupported_def _).2 fun z w hzw ↦ by
      dsimp only [ν]
      split_ifs with hzx hzy
      · subst hzx
        have hwz : w ≠ z := by rintro rfl; simp at hzw; linarith
        simp [nonLazyComponent_singleton, (isUnitBallSupported_def _).1 hsupp z w hzw, hwz]
      · subst hzy
        have hwz : w ≠ z := by rintro rfl; simp at hzw; linarith
        simp [nonLazyComponent_singleton, (isUnitBallSupported_def _).1 hsupp z w hzw, hwz]
      · have hwz : w ≠ z := by rintro rfl; simp at hzw; linarith
        simp [hwz]
    have hν_fin : IsFinitelySupported ν := (isFinitelySupported_def _).2 fun z ↦ by
      dsimp only [ν]
      split_ifs with hzx hzy
      · subst hzx
        exact ⟨Sx1, nonLazyComponent_compl_eq_zero α μ z (Finset.mem_insert_self z Sx0) hSx1⟩
      · subst hzy
        exact ⟨Sy1, nonLazyComponent_compl_eq_zero α μ z (Finset.mem_insert_self z Sy0) hSy1⟩
      · refine ⟨{z}, by simp⟩
    have hμx_eq : lazyMeasure α ν x = μ x := by
      rw [lazyMeasure_def, hνx, ← lazyMeasure_def]
      exact lazyMeasure_nonLazyComponent_eq_self hα0 hα_lt_one μ x
        (Finset.mem_insert_self x Sx0) hSx1 hα_le_x
    have hμy_eq : lazyMeasure α ν y = μ y := by
      rw [lazyMeasure_def, hνy, ← lazyMeasure_def]
      exact lazyMeasure_nonLazyComponent_eq_self hα0 hα_lt_one μ y
        (Finset.mem_insert_self y Sy0) hSy1 hα_le_y
    obtain ⟨Sx, hSx⟩ := (isFinitelySupported_def _).1 hν_fin x
    obtain ⟨Sy, hSy⟩ := (isFinitelySupported_def _).1 hν_fin y
    have h1 := wassersteinEDist_lazyMeasure_le hα0 hα_lt_one.le ν hSx hSy hxy
    rw [hμx_eq, hμy_eq, hνx, hνy] at h1
    have h2 := wassersteinEDist_le_jostLiuGeneralBound hInt ν hν_supp hν_fin hxy hC
    rw [jostLiuGeneralWassersteinBound_def, hνx, hνy,
      ← jostLiuGeneralWassersteinBound_def] at h2
    rw [fastWassersteinBound_def]
    change (TauCeti.wassersteinEDist 1 (μ x) (μ y)).toReal ≤
      α + (1 - α) * jostLiuGeneralWassersteinBound (nonLazyComponent α μ) C x y
    have h1α_nonneg : 0 ≤ 1 - α := sub_nonneg.2 hα_lt_one.le
    nlinarith

/-- **Theorem 3 (main Ollivier–Ricci curvature lower bound).**
Under the hypotheses of `wassersteinEDist_le_fastWassersteinBound`,
`fastCurvatureBound μ C x y ≤ ollivierCurvature (localKernel μ) x y`. -/
theorem fastCurvatureBound_le_ollivierCurvature (hInt : IsIntegerMetric X) (μ : X → Measure X)
    [∀ z, IsProbabilityMeasure (μ z)] (hsupp : IsUnitBallSupported μ)
    (hfin : IsFinitelySupported μ) {x y : X} (hxy : dist x y = 1)
    (hlazy : (μ x {x}).toReal ≤ (μ y {y}).toReal)
    {C : Finset X} (hC : ∀ z : X, z ∈ C ↔ dist x z = 1 ∧ dist y z = 1) :
    fastCurvatureBound μ C x y ≤ ollivierCurvature (localKernel μ) x y := by
  rw [fastCurvatureBound_eq_one_sub, ollivierCurvature_localKernel_of_dist_eq_one μ hxy]
  linarith [wassersteinEDist_le_fastWassersteinBound hInt μ hsupp hfin hxy hlazy hC]

end LazinessAndMain

/-! ### 4. Appendix A.2: Direct Kantorovich Duality Lower Bound -/

section AppendixDirectBound

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- **Appendix A.2 Theorem (`main.tex`, lines 526–531, Wasserstein bound).**
For unit-ball-supported, finitely supported probability measures `μ_x, μ_y` and adjacent `x, y`
(`dist x y = 1`), `W₁(μ_x, μ_y).toReal ≤ 1 + 2 * posPart (1 - μ_x(y) - μ_y(x))`. -/
theorem wassersteinEDist_le_one_add_two_pos (μ : X → Measure X)
    [∀ z, IsProbabilityMeasure (μ z)] (hsupp : IsUnitBallSupported μ)
    (hfin : IsFinitelySupported μ) {x y : X} (hxy : dist x y = 1) :
    (TauCeti.wassersteinEDist 1 (μ x) (μ y)).toReal ≤
      1 + 2 * posPart (1 - (μ x {y}).toReal - (μ y {x}).toReal) := by
  classical
  obtain ⟨Sx0, hSx0⟩ := (isFinitelySupported_def _).1 hfin x
  obtain ⟨Sy0, hSy0⟩ := (isFinitelySupported_def _).1 hfin y
  let Sx : Finset X := insert y Sx0
  let Sy : Finset X := insert x Sy0
  have hSx : μ x (Sx : Set X)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 (Finset.subset_insert _ _)) hSx0
  have hSy : μ y (Sy : Set X)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 (Finset.subset_insert _ _)) hSy0
  obtain ⟨f, hlip, hf_eq⟩ := exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one_toReal
    hSx hSy
  rw [← hf_eq, integral_eq_sum_of_compl_eq_zero hSx f,
    integral_eq_sum_of_compl_eq_zero hSy f]
  have hx_split : ∑ z ∈ Sx, (μ x {z}).toReal * f z =
      (μ x {y}).toReal * f y + ∑ z ∈ Sx.erase y, (μ x {z}).toReal * (f z - f x) +
        (1 - (μ x {y}).toReal) * f x := by
    rw [← Finset.add_sum_erase Sx _ (Finset.mem_insert_self y Sx0)]
    have hmass : ∑ z ∈ Sx.erase y, (μ x {z}).toReal = 1 - (μ x {y}).toReal := by
      have h1 := sum_singleton_toReal_eq_one hSx
      rw [← Finset.add_sum_erase Sx _ (Finset.mem_insert_self y Sx0)] at h1
      linarith
    have hlin : ∑ z ∈ Sx.erase y, (μ x {z}).toReal * (f z - f x) =
        ∑ z ∈ Sx.erase y, (μ x {z}).toReal * f z -
          (∑ z ∈ Sx.erase y, (μ x {z}).toReal) * f x := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, hmass]
    ring
  have hy_split : ∑ z ∈ Sy, (μ y {z}).toReal * f z =
      (μ y {x}).toReal * f x + ∑ z ∈ Sy.erase x, (μ y {z}).toReal * (f z - f y) +
        (1 - (μ y {x}).toReal) * f y := by
    rw [← Finset.add_sum_erase Sy _ (Finset.mem_insert_self x Sy0)]
    have hmass : ∑ z ∈ Sy.erase x, (μ y {z}).toReal = 1 - (μ y {x}).toReal := by
      have h1 := sum_singleton_toReal_eq_one hSy
      rw [← Finset.add_sum_erase Sy _ (Finset.mem_insert_self x Sy0)] at h1
      linarith
    have hlin : ∑ z ∈ Sy.erase x, (μ y {z}).toReal * (f z - f y) =
        ∑ z ∈ Sy.erase x, (μ y {z}).toReal * f z -
          (∑ z ∈ Sy.erase x, (μ y {z}).toReal) * f y := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, hmass]
    ring
  have hx_er_le : ∑ z ∈ Sx.erase y, (μ x {z}).toReal * (f z - f x) ≤ 1 - (μ x {y}).toReal := by
    have h1 : ∑ z ∈ Sx.erase y, (μ x {z}).toReal * (f z - f x) ≤
        ∑ z ∈ Sx.erase y, (μ x {z}).toReal := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hdz : dist x z ≤ 1
      · have hfz : f z - f x ≤ 1 := by
          have h := hlip.le_add_mul z x
          rw [NNReal.coe_one, one_mul, dist_comm] at h
          linarith
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hfz
      · push Not at hdz
        simp [(isUnitBallSupported_def _).1 hsupp x z hdz]
    have hmass : ∑ z ∈ Sx.erase y, (μ x {z}).toReal = 1 - (μ x {y}).toReal := by
      have h := sum_singleton_toReal_eq_one hSx
      rw [← Finset.add_sum_erase Sx _ (Finset.mem_insert_self y Sx0)] at h
      linarith
    linarith
  have hy_er_ge : -(1 - (μ y {x}).toReal) ≤
      ∑ z ∈ Sy.erase x, (μ y {z}).toReal * (f z - f y) := by
    have h1 : ∑ z ∈ Sy.erase x, (μ y {z}).toReal * (-1) ≤
        ∑ z ∈ Sy.erase x, (μ y {z}).toReal * (f z - f y) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hdz : dist y z ≤ 1
      · have hfz : -1 ≤ f z - f y := by
          have h := hlip.le_add_mul y z
          rw [NNReal.coe_one, one_mul] at h
          linarith
        exact mul_le_mul_of_nonneg_left hfz ENNReal.toReal_nonneg
      · push Not at hdz
        simp [(isUnitBallSupported_def _).1 hsupp y z hdz]
    have hmass : ∑ z ∈ Sy.erase x, (μ y {z}).toReal = 1 - (μ y {x}).toReal := by
      have h := sum_singleton_toReal_eq_one hSy
      rw [← Finset.add_sum_erase Sy _ (Finset.mem_insert_self x Sy0)] at h
      linarith
    rw [← Finset.sum_mul, hmass] at h1
    linarith
  have hfxy_abs : |f x - f y| ≤ 1 := by
    have h := hlip.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hxy] at h
    exact h
  have hbound1 : ∑ z ∈ Sx, (μ x {z}).toReal * f z - ∑ z ∈ Sy, (μ y {z}).toReal * f z ≤
      (1 - (μ x {y}).toReal) + (1 - (μ y {x}).toReal) +
        |1 - (μ x {y}).toReal - (μ y {x}).toReal| := by
    rw [hx_split, hy_split]
    have halg : (μ x {y}).toReal * f y + (1 - (μ x {y}).toReal) * f x -
        ((μ y {x}).toReal * f x + (1 - (μ y {x}).toReal) * f y) =
        (1 - (μ x {y}).toReal - (μ y {x}).toReal) * (f x - f y) := by ring
    have habs : (1 - (μ x {y}).toReal - (μ y {x}).toReal) * (f x - f y) ≤
        |1 - (μ x {y}).toReal - (μ y {x}).toReal| := by
      calc (1 - (μ x {y}).toReal - (μ y {x}).toReal) * (f x - f y)
          ≤ |(1 - (μ x {y}).toReal - (μ y {x}).toReal) * (f x - f y)| := le_abs_self _
        _ = |1 - (μ x {y}).toReal - (μ y {x}).toReal| * |f x - f y| := abs_mul _ _
        _ ≤ |1 - (μ x {y}).toReal - (μ y {x}).toReal| * 1 :=
            mul_le_mul_of_nonneg_left hfxy_abs (abs_nonneg _)
        _ = |1 - (μ x {y}).toReal - (μ y {x}).toReal| := mul_one _
    linarith
  let r := 1 - (μ x {y}).toReal - (μ y {x}).toReal
  have hr_id : (1 - (μ x {y}).toReal) + (1 - (μ y {x}).toReal) + |r| = 1 + 2 * posPart r := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr, posPart_of_nonneg hr]
      dsimp only [r]
      ring
    · rw [abs_of_nonpos hr, posPart_of_nonpos hr]
      dsimp only [r]
      ring
  linarith

/-- **Appendix A.2 Theorem (`main.tex`, lines 526–531, curvature bound).**
Under the hypotheses of `wassersteinEDist_le_one_add_two_pos`,
`κ(x, y) ≥ -2 * posPart (1 - μ_x(y) - μ_y(x))`. -/
theorem neg_two_pos_le_ollivierCurvature (μ : X → Measure X)
    [∀ z, IsProbabilityMeasure (μ z)] (hsupp : IsUnitBallSupported μ)
    (hfin : IsFinitelySupported μ) {x y : X} (hxy : dist x y = 1) :
    -2 * posPart (1 - (μ x {y}).toReal - (μ y {x}).toReal) ≤
      ollivierCurvature (localKernel μ) x y := by
  rw [ollivierCurvature_localKernel_of_dist_eq_one μ hxy]
  linarith [wassersteinEDist_le_one_add_two_pos μ hsupp hfin hxy]

end AppendixDirectBound

end Papers.arxiv_2405_13302
