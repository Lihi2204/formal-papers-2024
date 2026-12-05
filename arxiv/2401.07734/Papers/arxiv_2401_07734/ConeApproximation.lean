module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Alessandro Rudi, "Solving
   Moment and Polynomial Optimization Problems on Sobolev Spaces", arXiv:2401.07734v3,
   https://arxiv.org/abs/2401.07734, DOI: https://doi.org/10.1137/24m163133x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07734.PutinarEllipsoid

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Moment Cone Density, Normalized Probability Slices, and Errata Witnesses

Formalization of Propositions 6 and 9 (`\label{outdense}` and `\label{inndense}` in Section 4 of
Didier Henrion and Alessandro Rudi, *Solving Moment and Polynomial Optimization Problems on Sobolev
Spaces*, arXiv:2401.07734v3, `sobolevmoments-arxiv3.tex`),
normalized probability moment slices, and compiling errata counterexamples demonstrating the
necessity of `0 ∈ Set.range A` for closedness of `sobolevMomentConeReal` and full support of `γ`
for inner cone density.

## Main declarations

* `Papers.arxiv_2401_07734.outerMomentConeInf_eq_sobolevMomentConeReal`,
  `Papers.arxiv_2401_07734.isClosed_sobolevMomentConeReal_of_zero_mem`,
  `Papers.arxiv_2401_07734.closure_outerMomentConeInf_eq_closure_sobolevMomentConeReal`,
  `Papers.arxiv_2401_07734.closure_outerMomentConeInf_eq_sobolevMomentConeReal`:
  closedness of the Sobolev moment cone when `0 ∈ Set.range A` and Proposition 6.
* `Papers.arxiv_2401_07734.sobolevMomentSlice`,
  `Papers.arxiv_2401_07734.outerMomentSlice`,
  `Papers.arxiv_2401_07734.innerMomentSlice`,
  `Papers.arxiv_2401_07734.isCompact_sobolevMomentSlice`,
  `Papers.arxiv_2401_07734.isCompact_outerMomentSlice`,
  `Papers.arxiv_2401_07734.iInter_outerMomentSlice_eq_sobolevMomentSlice`:
  normalized probability moment slices (`v i₀ = 1` with `A i₀ = 0`), compactness, and nested
  intersection convergence.
* `Papers.arxiv_2401_07734.innerMomentConeFixedRhoInf`,
  `Papers.arxiv_2401_07734.closure_innerMomentConeFixedRhoInf_eq_closure_sobolevMomentConeReal`,
  `Papers.arxiv_2401_07734.closure_innerMomentConeInf_eq_closure_sobolevMomentConeReal`,
  `Papers.arxiv_2401_07734.closure_innerMomentConeInf_eq_sobolevMomentConeReal`,
  `Papers.arxiv_2401_07734.closure_innerMomentSliceFixedRhoInf_eq_sobolevMomentSlice`:
  fixed-`ρ` and full inner cone density (Proposition 9) and slice density.
* `Papers.arxiv_2401_07734.not_isClosed_sobolevMomentConeReal_of_zero_notMem`,
  `Papers.arxiv_2401_07734.innerMomentConeInf_dirac_zero_ne_sobolevMomentConeReal`:
  compiling errata counterexamples for Propositions 6 and 9.

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2401_07734

/-! ### Private Truncation, Monomial, and Pushforward Helpers -/

section Helpers

private lemma zero_mem_fourierEllipsoidReal (n m : ℕ) :
    (0 : LpReal n) ∈ fourierEllipsoidReal n m := by
  rw [fourierEllipsoidReal_eq_diagWeightOpReal_image]; exact ⟨0, by simp, map_zero _⟩

private lemma truncModeLpReal_zero (n ρ : ℕ) : truncModeLpReal n ρ 0 = 0 := by
  apply Subtype.ext; apply lp.ext; funext a; rw [truncModeLpReal_apply]; simp

private lemma truncModeLpReal_idem (n ρ : ℕ) (c : LpReal n) :
    truncModeLpReal n ρ (truncModeLpReal n ρ c) = truncModeLpReal n ρ c := by
  apply Subtype.ext; apply lp.ext; funext a
  rw [truncModeLpReal_apply, truncModeLpReal_apply]; split_ifs <;> rfl

private lemma fourierMonomial_truncModeLpReal {n ρ : ℕ} {a : Multiset (Fin n → ℤ)}
    (ha : harmonicDegree a ≤ ρ) (c : LpReal n) :
    fourierMonomial a (truncModeLpReal n ρ c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons v a ih =>
    have hv : v ∈ modeBoxInt n ρ := mem_modeBoxInt_iff.2 fun i ↦
      (natAbs_le_harmonicDegree (Multiset.mem_cons_self v a) i).trans ha
    have ha' : harmonicDegree a ≤ ρ := harmonicDegree_le_iff.2 fun w hw ↦
      harmonicDegree_le_iff.1 ha w (Multiset.mem_cons_of_mem hw)
    rw [fourierMonomial_cons, fourierMonomial_cons, truncModeLpReal_apply, ite_eq_left hv, ih ha']

private lemma evalRealPoly_truncModeLpReal {n ρ : ℕ} {p : SobolevPoly n}
    (hp : p.harmonicDegree ≤ ρ) (c : LpReal n) :
    evalRealPoly p (truncModeLpReal n ρ c) = evalRealPoly p c := by
  rw [evalRealPoly_def, evalRealPoly_def, evalFourierPoly_def, evalFourierPoly_def]
  congr 1
  exact Finsupp.sum_congr fun a ha ↦ by
    rw [fourierMonomial_truncModeLpReal (SobolevPoly.harmonicDegree_le_iff.1 hp a ha)]

private lemma norm_fourierMonomial_le_of_mem_fourierEllipsoidReal {n m : ℕ}
    (a : Multiset (Fin n → ℤ)) {c : LpReal n} (hc : c ∈ fourierEllipsoidReal n m) :
    ‖fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ≤ 1 := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons v a ih =>
    rw [fourierMonomial_cons, norm_mul]
    have hv : ‖(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) v‖ ≤ 1 :=
      (fourierEllipsoid_subset_hilbertBox (mem_fourierEllipsoidReal_iff.1 hc) v).trans
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_sobolevWeight n m v) (by norm_num))
    exact (mul_le_mul hv ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma norm_evalFourierPoly_le_of_mem_fourierEllipsoidReal {n m : ℕ} (p : SobolevPoly n)
    {c : LpReal n} (hc : c ∈ fourierEllipsoidReal n m) :
    ‖evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ≤ ∑ a ∈ p.support, ‖p a‖ := by
  rw [evalFourierPoly_def, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_fourierMonomial_le_of_mem_fourierEllipsoidReal a hc)

private def truncToK (n m ρ : ℕ) (c : LpReal n) :
    ↥(truncModeLpReal n ρ '' fourierEllipsoidReal n m) := by
  classical
  exact if hc : c ∈ fourierEllipsoidReal n m then
    ⟨truncModeLpReal n ρ c, ⟨c, hc, rfl⟩⟩
  else
    ⟨0, ⟨0, zero_mem_fourierEllipsoidReal n m, truncModeLpReal_zero n ρ⟩⟩

private lemma truncToK_of_mem {n m ρ : ℕ} {c : LpReal n} (hc : c ∈ fourierEllipsoidReal n m) :
    (truncToK n m ρ c : LpReal n) = truncModeLpReal n ρ c := by
  simp [truncToK, hc]

private lemma measurable_truncToK (n m ρ : ℕ) : Measurable (truncToK n m ρ) := by
  classical
  have hfn : (fun c : LpReal n ↦ (truncToK n m ρ c : LpReal n)) =
      Set.piecewise (fourierEllipsoidReal n m) (truncModeLpReal n ρ) (fun _ ↦ 0) := by
    funext c; by_cases hc : c ∈ fourierEllipsoidReal n m <;> simp [truncToK, Set.piecewise, hc]
  have hval : Measurable (fun c : LpReal n ↦ (truncToK n m ρ c : LpReal n)) := by
    rw [hfn]
    exact Measurable.piecewise (measurableSet_fourierEllipsoidReal n m)
      (continuous_truncModeLpReal n ρ).measurable measurable_const
  exact hval.subtype_mk

private lemma fourierMomentReal_zero {n m : ℕ} (ν : Measure (LpReal n)) :
    fourierMomentReal m ν 0 = ((ν.restrict (fourierEllipsoidReal n m)).real Set.univ : ℂ) := by
  rw [fourierMomentReal_def]
  simp only [fourierMonomial_zero, integral_const, mul_one, Measure.real, Complex.real_smul]

private lemma fourierMomentReal_eq_integral_map_truncToK {n m ρ : ℕ} (ν : Measure (LpReal n))
    {a : Multiset (Fin n → ℤ)} (ha : harmonicDegree a ≤ ρ) :
    fourierMomentReal m ν a =
      ∫ x : ↥(truncModeLpReal n ρ '' fourierEllipsoidReal n m),
        fourierMonomial a (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
          ∂(Measure.map (truncToK n m ρ) (ν.restrict (fourierEllipsoidReal n m))) := by
  have hint := integral_map (μ := ν.restrict (fourierEllipsoidReal n m))
    (f := fun x : ↥(truncModeLpReal n ρ '' fourierEllipsoidReal n m) ↦
      fourierMonomial a (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
    (measurable_truncToK n m ρ).aemeasurable
    ((continuous_fourierMonomial n a).comp
      (continuous_subtype_val.comp continuous_subtype_val)).aestronglyMeasurable
  rw [hint, fourierMomentReal_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
  rw [truncToK_of_mem hc, fourierMonomial_truncModeLpReal ha c]

private lemma map_truncToK_univ_real {n m ρ : ℕ} (ν : Measure (LpReal n)) :
    (Measure.map (truncToK n m ρ) (ν.restrict (fourierEllipsoidReal n m))).real Set.univ =
      (ν.restrict (fourierEllipsoidReal n m)).real Set.univ := by
  rw [Measure.real, Measure.real, Measure.map_apply (measurable_truncToK n m ρ) MeasurableSet.univ,
    Set.preimage_univ]

private lemma integrable_fourierMonomial_mul_evalFourierPoly {n m : ℕ}
    (γ : Measure (LpReal n)) [IsFiniteMeasure (γ.restrict (fourierEllipsoidReal n m))]
    (a : Multiset (Fin n → ℤ)) (p : SobolevPoly n) :
    Integrable
      (fun c : LpReal n ↦
        fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
          evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
      (γ.restrict (fourierEllipsoidReal n m)) := by
  refine Integrable.of_bound
    (((continuous_fourierMonomial n a).mul (continuous_evalFourierPoly p)).comp
      continuous_subtype_val).aestronglyMeasurable
    (∑ b ∈ p.support, ‖p b‖) ?_
  filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
  rw [norm_mul]
  exact (mul_le_mul (norm_fourierMonomial_le_of_mem_fourierEllipsoidReal a hc)
    (norm_evalFourierPoly_le_of_mem_fourierEllipsoidReal p hc) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private lemma mem_of_isClosed_of_clusterPt {X : Type*} [TopologicalSpace X] {s : Set X} {x : X}
    {l : Filter X} (hs : IsClosed s) (hcl : ClusterPt x l) (hle : l ≤ 𝓟 s) : x ∈ s :=
  hs.closure_eq ▸ mem_closure_iff_clusterPt.2 (hcl.mono hle)

end Helpers

/-! ### 1. Closedness of `sobolevMomentConeReal` and Proposition 6 -/

section OuterDensity

/-- Exact equality `C^{out}_{∞,∞}(A) = C(A)` for `1 ≤ m` via the infinite-dimensional
Riesz–Haviland theorem on `fourierEllipsoidReal n m`. -/
theorem outerMomentConeInf_eq_sobolevMomentConeReal {n m N : ℕ} (hm : 1 ≤ m)
    (A : Fin N → Multiset (Fin n → ℤ)) :
    outerMomentConeInf n m N A = sobolevMomentConeReal n m N A := by
  refine Set.Subset.antisymm ?_ (sobolevMomentConeReal_subset_outerMomentConeInf n m N A)
  intro v hv
  rcases mem_outerMomentConeInf_iff.1 hv with ⟨y, hy, hQ, hvy⟩
  obtain ⟨ν, hfin, hsupp, hmom⟩ := exists_measure_of_nonneg_quadModuleInf hm hy hQ
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
  exact ⟨ν, hfin, hsupp, fun i ↦ (hvy i).trans (hmom (A i))⟩

/-- Closedness of `sobolevMomentConeReal n m N A` whenever the zero index `∅` lies in
`Set.range A` (valid for all `m : ℕ`). -/
theorem isClosed_sobolevMomentConeReal_of_zero_mem {n m N : ℕ}
    {A : Fin N → Multiset (Fin n → ℤ)} (h0 : (0 : Multiset (Fin n → ℤ)) ∈ Set.range A) :
    IsClosed (sobolevMomentConeReal n m N A) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u v hu hlim
  rcases h0 with ⟨i₀, hi₀⟩
  let ρ : ℕ := indexHarmDegree A
  let K : Set (LpReal n) := truncModeLpReal n ρ '' fourierEllipsoidReal n m
  have hK_sub : K ⊆ fourierEllipsoidReal n m := by
    rintro _ ⟨c, hc, rfl⟩; exact truncModeLpReal_mem_fourierEllipsoidReal hc
  have hK_comp : IsCompact K := isCompact_truncModeLpReal_image n m ρ
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  have hu' : ∀ k, u k ∈ fourierMomentConeReal n m N A := fun k ↦
    sobolevMomentConeReal_eq_fourierMomentConeReal n m N A ▸ hu k
  choose ν hν_fin hν_supp hν_eq using fun k ↦ mem_fourierMomentConeReal_iff.1 (hu' k)
  let νK : ℕ → Measure K := fun k ↦
    Measure.map (truncToK n m ρ) ((ν k).restrict (fourierEllipsoidReal n m))
  have hνK_fin : ∀ k, IsFiniteMeasure (νK k) := fun k ↦ by
    have : IsFiniteMeasure (ν k) := hν_fin k
    exact Measure.isFiniteMeasure_map _ _
  have hmass : ∀ k, (νK k).real Set.univ = (u k i₀).re := fun k ↦ by
    have h0eq := hν_eq k i₀
    rw [hi₀, fourierMomentReal_zero] at h0eq
    rw [map_truncToK_univ_real, h0eq, Complex.ofReal_re]
  have hlim_re : Tendsto (fun k ↦ (u k i₀).re) atTop (𝓝 (v i₀).re) :=
    (Complex.continuous_re.tendsto _).comp ((continuous_apply i₀).tendsto _ |>.comp hlim)
  obtain ⟨M, hM_ge⟩ : ∃ M : ℝ, ∀ k, (u k i₀).re ≤ M := by
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.1 hlim_re) 1 zero_lt_one
    by_cases hK₀z : K₀ = 0
    · refine ⟨(v i₀).re + 1, fun k ↦ ?_⟩
      have h := hK₀ k (by omega)
      rw [Real.dist_eq] at h; linarith [le_abs_self ((u k i₀).re - (v i₀).re)]
    · refine ⟨max ((v i₀).re + 1) ((Finset.range K₀).sup'
        (Finset.nonempty_range_iff.2 hK₀z) fun k ↦ (u k i₀).re), fun k ↦ ?_⟩
      by_cases hk : k < K₀
      · exact le_trans (Finset.le_sup' (f := fun j ↦ (u j i₀).re) (Finset.mem_range.2 hk))
          (le_max_right _ _)
      · have h := hK₀ k (by omega)
        rw [Real.dist_eq] at h
        exact le_trans (by linarith [le_abs_self ((u k i₀).re - (v i₀).re)]) (le_max_left _ _)
  have hM_nn : 0 ≤ M := by
    have h0nn : 0 ≤ (u 0 i₀).re := by rw [← hmass 0]; exact ENNReal.toReal_nonneg
    exact h0nn.trans (hM_ge 0)
  let φ_seq : ℕ → StrongDual ℝ C(K, ℝ) := fun k ↦ by
    have : IsFiniteMeasure (νK k) := hνK_fin k
    exact LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ x : K, f x ∂(νK k)
        map_add' := fun f g ↦ integral_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        map_smul' := fun r f ↦ by
          change ∫ x : K, r * f x ∂(νK k) = r * ∫ x : K, f x ∂(νK k)
          exact integral_const_mul r f }
      M fun f ↦ by
        rw [Real.norm_eq_abs]
        calc |∫ x : K, f x ∂(νK k)|
            ≤ ∫ x : K, |f x| ∂(νK k) := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := f) (μ := νK k)
          _ ≤ ∫ _ : K, ‖f‖ ∂(νK k) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun x ↦ by
                  simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x)
          _ = (νK k).real Set.univ * ‖f‖ := by rw [integral_const, smul_eq_mul]
          _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right ((hmass k).symm ▸ hM_ge k) (norm_nonneg f)
  have hφ_ball : ∀ k, StrongDual.toWeakDual (φ_seq k) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) M := fun k ↦ by
    change φ_seq k ∈ Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) M
    have : IsFiniteMeasure (νK k) := hνK_fin k
    have hle : ‖φ_seq k‖ ≤ M := LinearMap.mkContinuous_norm_le _ hM_nn _
    exact (@mem_closedBall_zero_iff (StrongDual ℝ C(K, ℝ)) _ (φ_seq k) M).2 hle
  obtain ⟨φW, -, hφW_cl⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(K, ℝ)) M).exists_clusterPt
      (f := Filter.map (fun k ↦ StrongDual.toWeakDual (φ_seq k)) atTop)
      (le_principal_iff.2 (Filter.mem_map.2 (Eventually.of_forall hφ_ball)))
  let φ : StrongDual ℝ C(K, ℝ) := WeakDual.toStrongDual φW
  have hcl_eval : ∀ f : C(K, ℝ),
      ClusterPt (φ f) (Filter.map (fun k ↦ φ_seq k f) atTop) := fun f ↦ by
    have h := hφW_cl.map (WeakDual.eval_continuous f).continuousAt tendsto_map
    rw [Filter.map_map] at h; exact h
  have hφ_nonneg : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ φ f := fun f hf ↦
    mem_of_isClosed_of_clusterPt isClosed_Ici (hcl_eval f)
      (le_principal_iff.2 (Filter.mem_map.2 (Eventually.of_forall fun k ↦
        integral_nonneg fun x ↦ hf x)))
  let μR := MeasureTheory.signedRieszMarkovEquiv φ
  have hμR_nn : 0 ≤ μR := (MeasureTheory.signedRieszMarkovEquiv_nonneg_iff φ).2 hφ_nonneg
  let ν₀ : Measure K := μR.toSignedMeasure.toJordanDecomposition.posPart
  have hneg0 : μR.toSignedMeasure.toJordanDecomposition.negPart = 0 :=
    MeasureTheory.RadonSignedMeasure.negPart_eq_zero_of_nonneg hμR_nn
  have hφ_int : ∀ f : C(K, ℝ), φ f = ∫ x : K, f x ∂ν₀ := fun f ↦ by
    have h := MeasureTheory.signedRieszMarkovEquiv_apply_integral φ f
    change φ f = ∫ x : K, f x ∂ν₀ -
      ∫ x : K, f x ∂μR.toSignedMeasure.toJordanDecomposition.negPart at h
    rw [hneg0] at h; simpa using h
  let ν_lim : Measure (LpReal n) := Measure.map Subtype.val ν₀
  have hν_lim_K : ν_lim Kᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe hK_comp.isClosed.measurableSet.compl]
    have hempty : (Subtype.val : K → LpReal n) ⁻¹' Kᶜ = ∅ := by ext ⟨c, hc⟩; simp
    rw [hempty, measure_empty]
  have hν_lim_E : ν_lim (fourierEllipsoidReal n m)ᶜ = 0 :=
    le_antisymm ((measure_mono (Set.compl_subset_compl.2 hK_sub)).trans_eq hν_lim_K) bot_le
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
  refine ⟨ν_lim, inferInstance, hν_lim_E, fun i ↦ ?_⟩
  let fRe : C(K, ℝ) :=
    ⟨fun x ↦ (fourierMonomial (A i) (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).re,
      Complex.continuous_re.comp ((continuous_fourierMonomial n (A i)).comp
        (continuous_subtype_val.comp continuous_subtype_val))⟩
  let fIm : C(K, ℝ) :=
    ⟨fun x ↦ (fourierMonomial (A i) (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).im,
      Complex.continuous_im.comp ((continuous_fourierMonomial n (A i)).comp
        (continuous_subtype_val.comp continuous_subtype_val))⟩
  have hseq_eq : ∀ k, φ_seq k fRe = (u k i).re ∧ φ_seq k fIm = (u k i).im := fun k ↦ by
    have : IsFiniteMeasure (νK k) := hνK_fin k
    have hmom_k : u k i = ∫ x : K,
        fourierMonomial (A i) (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂(νK k) := by
      rw [hν_eq k i, fourierMomentReal_eq_integral_map_truncToK (ν k)
        (harmonicDegree_le_indexHarmDegree A i)]
    have hint_k : Integrable
        (fun x : K ↦ fourierMonomial (A i) (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) (νK k) :=
      ((continuous_fourierMonomial n (A i)).comp
        (continuous_subtype_val.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact ⟨by rw [hmom_k]; simpa [φ_seq, fRe] using Complex.reCLM.integral_comp_comm hint_k,
      by rw [hmom_k]; simpa [φ_seq, fIm] using Complex.imCLM.integral_comp_comm hint_k⟩
  have hφ_re : φ fRe = (v i).re := by
    have hlim_i : Tendsto (fun k ↦ φ_seq k fRe) atTop (𝓝 (v i).re) :=
      ((Complex.continuous_re.tendsto _).comp ((continuous_apply i).tendsto _ |>.comp hlim)).congr
        fun k ↦ (hseq_eq k).1.symm
    exact eq_of_nhds_neBot ((hcl_eval fRe).mono hlim_i)
  have hφ_im : φ fIm = (v i).im := by
    have hlim_i : Tendsto (fun k ↦ φ_seq k fIm) atTop (𝓝 (v i).im) :=
      ((Complex.continuous_im.tendsto _).comp ((continuous_apply i).tendsto _ |>.comp hlim)).congr
        fun k ↦ (hseq_eq k).2.symm
    exact eq_of_nhds_neBot ((hcl_eval fIm).mono hlim_i)
  have hmom_lim : fourierMomentReal m ν_lim (A i) =
      ∫ x : K, fourierMonomial (A i) (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν₀ := by
    rw [fourierMomentReal_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hν_lim_E)]
    exact integral_map measurable_subtype_coe.aemeasurable
      ((continuous_fourierMonomial n (A i)).comp continuous_subtype_val).aestronglyMeasurable
  have hint_lim : Integrable
      (fun x : K ↦ fourierMonomial (A i) (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) ν₀ :=
    ((continuous_fourierMonomial n (A i)).comp
      (continuous_subtype_val.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_lim : (fourierMomentReal m ν_lim (A i)).re = ∫ x : K, fRe x ∂ν₀ := by
    rw [hmom_lim]; simpa [fRe] using (Complex.reCLM.integral_comp_comm hint_lim).symm
  have him_lim : (fourierMomentReal m ν_lim (A i)).im = ∫ x : K, fIm x ∂ν₀ := by
    rw [hmom_lim]; simpa [fIm] using (Complex.imCLM.integral_comp_comm hint_lim).symm
  exact Complex.ext (by rw [← hφ_re, hφ_int fRe, hre_lim]) (by rw [← hφ_im, hφ_int fIm, him_lim])

/-- Closure equality `closure (C^{out}_{∞,∞}(A)) = closure (C(A))` for all `A` and `1 ≤ m`. -/
theorem closure_outerMomentConeInf_eq_closure_sobolevMomentConeReal {n m N : ℕ} (hm : 1 ≤ m)
    (A : Fin N → Multiset (Fin n → ℤ)) :
    closure (outerMomentConeInf n m N A) = closure (sobolevMomentConeReal n m N A) := by
  rw [outerMomentConeInf_eq_sobolevMomentConeReal hm A]

/-- **Proposition 6**: `closure (C^{out}_{∞,∞}(A)) = C(A)` whenever `1 ≤ m`
and `0 ∈ Set.range A`. -/
theorem closure_outerMomentConeInf_eq_sobolevMomentConeReal {n m N : ℕ} (hm : 1 ≤ m)
    {A : Fin N → Multiset (Fin n → ℤ)} (h0 : (0 : Multiset (Fin n → ℤ)) ∈ Set.range A) :
    closure (outerMomentConeInf n m N A) = sobolevMomentConeReal n m N A := by
  rw [outerMomentConeInf_eq_sobolevMomentConeReal hm A,
    (isClosed_sobolevMomentConeReal_of_zero_mem h0).closure_eq]

end OuterDensity

/-! ### 2. Normalized Probability Moment Slices (`v i₀ = 1` where `A i₀ = 0`) -/

section MomentSlices

/-- Normalized probability moment slice `{v ∈ C(A) | v i₀ = 1}`. -/
def sobolevMomentSlice (n m N : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) (i₀ : Fin N) :
    Set (Fin N → ℂ) :=
  {v ∈ sobolevMomentConeReal n m N A | v i₀ = 1}

theorem sobolevMomentSlice_def (n m N : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) (i₀ : Fin N) :
    sobolevMomentSlice n m N A i₀ = {v ∈ sobolevMomentConeReal n m N A | v i₀ = 1} := by rfl

@[simp] theorem mem_sobolevMomentSlice_iff {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {i₀ : Fin N} {v : Fin N → ℂ} :
    v ∈ sobolevMomentSlice n m N A i₀ ↔ v ∈ sobolevMomentConeReal n m N A ∧ v i₀ = 1 := Iff.rfl

/-- Normalized outer moment slice `{v ∈ C^{out}_{r,ρ}(A) | v i₀ = 1}`. -/
def outerMomentSlice (n m N r ρ : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) (i₀ : Fin N) :
    Set (Fin N → ℂ) :=
  {v ∈ outerMomentCone n m N r ρ A | v i₀ = 1}

theorem outerMomentSlice_def (n m N r ρ : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) (i₀ : Fin N) :
    outerMomentSlice n m N r ρ A i₀ = {v ∈ outerMomentCone n m N r ρ A | v i₀ = 1} := by rfl

@[simp] theorem mem_outerMomentSlice_iff {n m N r ρ : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {i₀ : Fin N} {v : Fin N → ℂ} :
    v ∈ outerMomentSlice n m N r ρ A i₀ ↔ v ∈ outerMomentCone n m N r ρ A ∧ v i₀ = 1 := Iff.rfl

/-- Normalized inner moment slice `{v ∈ C^{inn}_{r,ρ}(A) | v i₀ = 1}`. -/
def innerMomentSlice (n m N r ρ : ℕ) (γ : Measure (LpReal n))
    (A : Fin N → Multiset (Fin n → ℤ)) (i₀ : Fin N) : Set (Fin N → ℂ) :=
  {v ∈ innerMomentCone n m N r ρ γ A | v i₀ = 1}

theorem innerMomentSlice_def (n m N r ρ : ℕ) (γ : Measure (LpReal n))
    (A : Fin N → Multiset (Fin n → ℤ)) (i₀ : Fin N) :
    innerMomentSlice n m N r ρ γ A i₀ = {v ∈ innerMomentCone n m N r ρ γ A | v i₀ = 1} := by rfl

@[simp] theorem mem_innerMomentSlice_iff {n m N r ρ : ℕ} {γ : Measure (LpReal n)}
    {A : Fin N → Multiset (Fin n → ℤ)} {i₀ : Fin N} {v : Fin N → ℂ} :
    v ∈ innerMomentSlice n m N r ρ γ A i₀ ↔
      v ∈ innerMomentCone n m N r ρ γ A ∧ v i₀ = 1 := Iff.rfl

theorem sobolevMomentSlice_subset_outerMomentSlice (n m N r ρ : ℕ)
    (A : Fin N → Multiset (Fin n → ℤ)) (i₀ : Fin N) :
    sobolevMomentSlice n m N A i₀ ⊆ outerMomentSlice n m N r ρ A i₀ :=
  fun _ ⟨hv, h1⟩ ↦ ⟨sobolevMomentConeReal_subset_outerMomentCone n m N r ρ A hv, h1⟩

theorem innerMomentSlice_subset_sobolevMomentSlice (n m N r ρ : ℕ)
    (γ : Measure (LpReal n)) [IsFiniteMeasure (γ.restrict (fourierEllipsoidReal n m))]
    (A : Fin N → Multiset (Fin n → ℤ)) (i₀ : Fin N) :
    innerMomentSlice n m N r ρ γ A i₀ ⊆ sobolevMomentSlice n m N A i₀ :=
  fun _ ⟨hv, h1⟩ ↦ ⟨innerMomentCone_subset_sobolevMomentConeReal n m N r ρ γ A hv, h1⟩

theorem outerMomentSlice_anti {n m N r' r ρ' ρ : ℕ} (hr : r' ≤ r) (hρ : ρ' ≤ ρ)
    (A : Fin N → Multiset (Fin n → ℤ)) (i₀ : Fin N) :
    outerMomentSlice n m N r ρ A i₀ ⊆ outerMomentSlice n m N r' ρ' A i₀ :=
  fun _ ⟨hv, h1⟩ ↦ ⟨outerMomentCone_anti hr hρ A hv, h1⟩

theorem innerMomentSlice_mono {n m N r' r ρ' ρ : ℕ} (hr : r' ≤ r) (hρ : ρ' ≤ ρ)
    (γ : Measure (LpReal n)) (A : Fin N → Multiset (Fin n → ℤ)) (i₀ : Fin N) :
    innerMomentSlice n m N r' ρ' γ A i₀ ⊆ innerMomentSlice n m N r ρ γ A i₀ :=
  fun _ ⟨hv, h1⟩ ↦ ⟨innerMomentCone_mono hr hρ γ A hv, h1⟩

theorem nonempty_sobolevMomentSlice {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {i₀ : Fin N} (hi₀ : A i₀ = 0) :
    (sobolevMomentSlice n m N A i₀).Nonempty := by
  let ν : Measure (LpReal n) := Measure.dirac 0
  have hsupp : ν (fourierEllipsoidReal n m)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_fourierEllipsoidReal n m).compl]
    simp [Set.indicator_of_notMem, zero_mem_fourierEllipsoidReal]
  refine ⟨fun i ↦ fourierMomentReal m ν (A i), ?_, ?_⟩
  · rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
    exact ⟨ν, inferInstance, hsupp, fun _ ↦ rfl⟩
  · dsimp only
    rw [hi₀, fourierMomentReal_zero, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)]
    simp [ν, Measure.real]

theorem isCompact_sobolevMomentSlice {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {i₀ : Fin N} (hi₀ : A i₀ = 0) :
    IsCompact (sobolevMomentSlice n m N A i₀) := by
  have hclosed : IsClosed (sobolevMomentSlice n m N A i₀) :=
    (isClosed_sobolevMomentConeReal_of_zero_mem ⟨i₀, hi₀⟩).inter
      (isClosed_eq (continuous_apply i₀) continuous_const)
  have hsub : sobolevMomentSlice n m N A i₀ ⊆ Metric.closedBall 0 1 := by
    intro v ⟨hv, h1⟩
    rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff] at hv
    rcases hv with ⟨ν, hfin, _, hν⟩
    have : IsFiniteMeasure ν := hfin
    have hmass : (ν.restrict (fourierEllipsoidReal n m)).real Set.univ = 1 := by
      have h0 := hν i₀; rw [h1, hi₀, fourierMomentReal_zero] at h0
      simpa using (congrArg Complex.re h0).symm
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [hν i, fourierMomentReal_def]
    calc ‖∫ c in fourierEllipsoidReal n m,
            fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν‖
        ≤ ∫ c in fourierEllipsoidReal n m,
            ‖fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in fourierEllipsoidReal n m, (1 : ℝ) ∂ν :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (by filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
                exact norm_fourierMonomial_le_of_mem_fourierEllipsoidReal (A i) hc)
      _ = 1 := by rw [integral_const, smul_eq_mul, mul_one, hmass]
  exact (isCompact_closedBall (0 : Fin N → ℂ) 1).of_isClosed_subset hclosed hsub

/-- Compactness of the normalized outer moment slice `outerMomentSlice n m N r ρ A i₀` for all
`m : ℕ` when `A i₀ = 0`, `indexAlgDegree A ≤ 2 * r`, and `indexHarmDegree A ≤ ρ`. -/
theorem isCompact_outerMomentSlice {n m N r ρ : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {i₀ : Fin N} (hi₀ : A i₀ = 0) (hr : indexAlgDegree A ≤ 2 * r) (hρ : indexHarmDegree A ≤ ρ) :
    IsCompact (outerMomentSlice n m N r ρ A i₀) := by
  classical
  let I := monomialIndexFinset n (2 * r) ρ
  have h0I : (0 : Multiset (Fin n → ℤ)) ∈ I := mem_monomialIndexFinset_iff.2 ⟨by simp, by simp⟩
  have hAI : ∀ i : Fin N, A i ∈ I := fun i ↦
    mem_monomialIndexFinset_iff.2
      ⟨(algebraicDegree_le_indexAlgDegree A i).trans hr,
        (harmonicDegree_le_indexHarmDegree A i).trans hρ⟩
  let extSeq : (↥I → ℂ) → Multiset (Fin n → ℤ) → ℂ :=
    fun z a ↦ if ha : a ∈ I then z ⟨a, ha⟩ else 0
  have hext_herm : ∀ z : ↥I → ℂ,
      (∀ a : ↥I, z ⟨a.1.map (-·), map_neg_mem_monomialIndexFinset_iff.2 a.2⟩ =
        starRingEnd ℂ (z a)) → IsHermitianSeq (extSeq z) := fun z hz ↦ by
    rw [isHermitianSeq_def]; intro a
    by_cases ha : a ∈ I
    · have hna : a.map (-·) ∈ I := map_neg_mem_monomialIndexFinset_iff.2 ha
      dsimp only [extSeq]
      rw [dite_eq_left ha, dite_eq_left hna]
      exact hz ⟨a, ha⟩
    · have hna : a.map (-·) ∉ I := fun h ↦ ha (map_neg_mem_monomialIndexFinset_iff.1 h)
      simp [extSeq, ha, hna]
  have hriesz_eq : ∀ {y : Multiset (Fin n → ℤ) → ℂ} {p : SobolevPoly n},
      p ∈ quadModule n m r ρ → rieszEval (extSeq (fun a : ↥I ↦ y a.1)) p = rieszEval y p := by
    intro y p hp; rw [rieszEval_def, rieszEval_def]
    refine Finsupp.sum_congr fun a ha ↦ ?_
    have haI : a ∈ I := mem_monomialIndexFinset_iff.2
      ⟨SobolevPoly.algebraicDegree_le_iff.1 (algebraicDegree_le_of_mem_quadModule hp) a ha,
        SobolevPoly.harmonicDegree_le_iff.1 (harmonicDegree_le_of_mem_quadModule hp) a ha⟩
    simp [extSeq, haI]
  let S : Set (↥I → ℂ) :=
    {z | (∀ a : ↥I, z ⟨a.1.map (-·), map_neg_mem_monomialIndexFinset_iff.2 a.2⟩ =
          starRingEnd ℂ (z a)) ∧
      (∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval (extSeq z) p).re) ∧
      z ⟨0, h0I⟩ = 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {z : ↥I → ℂ | ∀ a : ↥I,
        z ⟨a.1.map (-·), map_neg_mem_monomialIndexFinset_iff.2 a.2⟩ = starRingEnd ℂ (z a)} := by
      rw [show {z : ↥I → ℂ | ∀ a : ↥I,
          z ⟨a.1.map (-·), map_neg_mem_monomialIndexFinset_iff.2 a.2⟩ = starRingEnd ℂ (z a)} =
          ⋂ a : ↥I, {z : ↥I → ℂ |
            z ⟨a.1.map (-·), map_neg_mem_monomialIndexFinset_iff.2 a.2⟩ = starRingEnd ℂ (z a)}
          from by ext z; simp]
      exact isClosed_iInter fun a ↦ isClosed_eq (continuous_apply _)
        (Complex.continuous_conj.comp (continuous_apply a))
    have h2 : IsClosed {z : ↥I → ℂ | ∀ p ∈ quadModule n m r ρ,
        0 ≤ (rieszEval (extSeq z) p).re} := by
      rw [show {z : ↥I → ℂ | ∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval (extSeq z) p).re} =
          ⋂ p : SobolevPoly n, ⋂ (_ : p ∈ quadModule n m r ρ),
            {z : ↥I → ℂ | 0 ≤ (rieszEval (extSeq z) p).re} from by ext z; simp]
      refine isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (Complex.continuous_re.comp ?_)
      have hfn : (fun z : ↥I → ℂ ↦ rieszEval (extSeq z) p) =
          fun z ↦ ∑ a ∈ p.support, p a * extSeq z a := funext fun z ↦ rieszEval_def (extSeq z) p
      rw [hfn]
      refine continuous_finsetSum _ fun a _ ↦ continuous_const.mul ?_
      by_cases ha : a ∈ I
      · simpa [extSeq, ha] using continuous_apply (⟨a, ha⟩ : ↥I)
      · simpa [extSeq, ha] using continuous_const
    exact h1.inter (h2.inter (isClosed_eq (continuous_apply _) continuous_const))
  have hS_sub : S ⊆ Metric.closedBall 0 1 := by
    intro z ⟨hzH, hzQ, hz0⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    have hbd := norm_rieszEval_le_of_quadModule (hext_herm z hzH) hzQ
      (mem_monomialIndexFinset_iff.1 a.2).1 (mem_monomialIndexFinset_iff.1 a.2).2
    simpa [extSeq, a.2, h0I, hz0] using hbd
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : ↥I → ℂ) 1).of_isClosed_subset hS_closed hS_sub
  let proj : (↥I → ℂ) → Fin N → ℂ := fun z i ↦ z ⟨A i, hAI i⟩
  have himg : proj '' S = outerMomentSlice n m N r ρ A i₀ := by
    ext v; constructor
    · rintro ⟨z, ⟨hzH, hzQ, hz0⟩, rfl⟩
      refine mem_outerMomentSlice_iff.2
        ⟨mem_outerMomentCone_iff.2 ⟨extSeq z, hext_herm z hzH, hzQ,
          fun i ↦ by simp [proj, extSeq, hAI i]⟩, ?_⟩
      change z ⟨A i₀, hAI i₀⟩ = 1
      rw [show (⟨A i₀, hAI i₀⟩ : ↥I) = ⟨0, h0I⟩ from Subtype.ext hi₀, hz0]
    · intro hv
      rcases mem_outerMomentSlice_iff.1 hv with ⟨hvC, hv1⟩
      rcases mem_outerMomentCone_iff.1 hvC with ⟨y, hyH, hyQ, hvy⟩
      refine ⟨fun a : ↥I ↦ y a.1, ⟨fun a ↦ (isHermitianSeq_def y ▸ hyH) a.1, fun p hp ↦ ?_, ?_⟩,
        funext fun i ↦ (hvy i).symm⟩
      · rw [hriesz_eq hp]; exact hyQ p hp
      · change y 0 = 1; rw [← hi₀, ← hvy i₀, hv1]
  rw [← himg]
  exact hS_comp.image (continuous_pi fun i ↦ continuous_apply (⟨A i, hAI i⟩ : ↥I))

/-- Nested intersection of normalized outer moment slices equals the Sobolev moment slice
for fixed `ρ ≥ indexHarmDegree A` and all `m : ℕ`. -/
theorem iInter_outerMomentSlice_eq_sobolevMomentSlice {n m N ρ : ℕ}
    {A : Fin N → Multiset (Fin n → ℤ)} {i₀ : Fin N} (hi₀ : A i₀ = 0)
    (hρ : indexHarmDegree A ≤ ρ) :
    (⋂ r ∈ Set.Ici (indexAlgDegree A), outerMomentSlice n m N r ρ A i₀) =
      sobolevMomentSlice n m N A i₀ := by
  refine Set.Subset.antisymm ?_
    (Set.subset_iInter₂ fun r _ ↦ sobolevMomentSlice_subset_outerMomentSlice n m N r ρ A i₀)
  intro v hv
  have hv_all : ∀ k : ℕ, v ∈ outerMomentSlice n m N (indexAlgDegree A + k) ρ A i₀ := fun k ↦
    Set.mem_iInter₂.1 hv (indexAlgDegree A + k) (Nat.le_add_right _ _)
  have hv1 : v i₀ = 1 := (hv_all 0).2
  choose y hyH hyQ hvy using fun k ↦ mem_outerMomentCone_iff.1 (hv_all k).1
  have hy0 : ∀ k, y k 0 = 1 := fun k ↦ by rw [← hi₀, ← hvy k i₀, hv1]
  let yT : ℕ → Multiset (Fin n → ℤ) → ℂ := fun k a ↦
    if harmonicDegree a ≤ ρ ∧ algebraicDegree a ≤ 2 * (indexAlgDegree A + k) then y k a else 0
  let B : Set (Multiset (Fin n → ℤ) → ℂ) :=
    Set.univ.pi fun _ : Multiset (Fin n → ℤ) ↦ Metric.closedBall (0 : ℂ) 1
  have hyT_mem : ∀ k, yT k ∈ B := fun k a _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [yT]
    split_ifs with h
    · simpa [hy0 k] using norm_rieszEval_le_of_quadModule (hyH k) (hyQ k) h.2 h.1
    · simp
  obtain ⟨yLim, -, hyLim_cl⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1).exists_clusterPt
      (f := Filter.map yT atTop)
      (le_principal_iff.2 (Filter.mem_map.2 (Eventually.of_forall hyT_mem)))
  have hyLim_herm : IsHermitianSeq yLim := by
    rw [isHermitianSeq_def]; intro a
    have hcont : Continuous (fun w : Multiset (Fin n → ℤ) → ℂ ↦
        w (a.map (-·)) - starRingEnd ℂ (w a)) :=
      (continuous_apply _).sub (Complex.continuous_conj.comp (continuous_apply a))
    have hzero : ∀ k, yT k (a.map (-·)) - starRingEnd ℂ (yT k a) = 0 := fun k ↦ by
      dsimp only [yT]
      rw [harmonicDegree_map_neg a, show algebraicDegree (a.map (-·)) = algebraicDegree a by
        simp [algebraicDegree_def]]
      split_ifs
      · have hHk : ∀ b, y k (b.map (-·)) = starRingEnd ℂ (y k b) := isHermitianSeq_def (y k) ▸ hyH k
        rw [hHk a, sub_self]
      · simp
    have hcl := hyLim_cl.map hcont.continuousAt tendsto_map
    have heq : yLim (a.map (-·)) - starRingEnd ℂ (yLim a) = 0 :=
      mem_of_isClosed_of_clusterPt isClosed_singleton hcl (le_principal_iff.2 (by
        rw [Filter.map_map, Filter.mem_map]
        exact Eventually.of_forall fun k ↦ Set.mem_singleton_iff.2 (hzero k)))
    exact sub_eq_zero.1 heq
  have hyLim_Q : ∀ r, ∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval yLim p).re := by
    intro r p hp
    have hcont : Continuous (fun w : Multiset (Fin n → ℤ) → ℂ ↦ (rieszEval w p).re) := by
      refine Complex.continuous_re.comp ?_
      have hfn : (fun w : Multiset (Fin n → ℤ) → ℂ ↦ rieszEval w p) =
          fun w ↦ ∑ a ∈ p.support, p a * w a := funext fun w ↦ rieszEval_def w p
      rw [hfn]
      exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_apply a)
    have hcl := hyLim_cl.map hcont.continuousAt tendsto_map
    refine mem_of_isClosed_of_clusterPt isClosed_Ici hcl (le_principal_iff.2 ?_)
    rw [Filter.map_map, Filter.mem_map]
    refine Filter.eventually_atTop.2 ⟨r, fun k hk ↦ ?_⟩
    have hrk : r ≤ indexAlgDegree A + k := by omega
    have hEq : rieszEval (yT k) p = rieszEval (y k) p := by
      rw [rieszEval_def, rieszEval_def]
      refine Finsupp.sum_congr fun a ha ↦ ?_
      have hha : harmonicDegree a ≤ ρ :=
        SobolevPoly.harmonicDegree_le_iff.1 (harmonicDegree_le_of_mem_quadModule hp) a ha
      have hda : algebraicDegree a ≤ 2 * (indexAlgDegree A + k) :=
        (SobolevPoly.algebraicDegree_le_iff.1 (algebraicDegree_le_of_mem_quadModule hp) a ha).trans
          (by omega)
      simp [yT, hha, hda]
    rw [Function.comp_apply, Set.mem_Ici, hEq]
    exact hyQ k p (quadModule_mono hrk le_rfl hp)
  have hyLim_A : ∀ i, v i = yLim (A i) := fun i ↦ by
    have hcl := hyLim_cl.map (continuous_apply (A i)).continuousAt tendsto_map
    have hconst : ∀ k, yT k (A i) = v i := fun k ↦ by
      have hha : harmonicDegree (A i) ≤ ρ := (harmonicDegree_le_indexHarmDegree A i).trans hρ
      have hda : algebraicDegree (A i) ≤ 2 * (indexAlgDegree A + k) :=
        (algebraicDegree_le_indexAlgDegree A i).trans (by omega)
      simp [yT, hha, hda, hvy k i]
    have heq : yLim (A i) = v i :=
      mem_of_isClosed_of_clusterPt isClosed_singleton hcl (le_principal_iff.2 (by
        rw [Filter.map_map, Filter.mem_map]
        exact Eventually.of_forall fun k ↦ Set.mem_singleton_iff.2 (hconst k)))
    exact heq.symm
  obtain ⟨ν, hfin, hsupp, hmom⟩ := exists_measure_of_nonneg_quadModule_fixed_rho hyLim_herm hyLim_Q
  refine ⟨?_, hv1⟩
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
  exact ⟨ν, hfin, hsupp, fun i ↦
    (hyLim_A i).trans (hmom (A i) ((harmonicDegree_le_indexHarmDegree A i).trans hρ))⟩

end MomentSlices

/-! ### 3. Inner Cone Density (Proposition 9) and Fixed-`ρ` Inner Density -/

section InnerDensity

/-- Fixed-harmonic-degree infinite inner moment cone `⋃ r, C^{inn}_{r,ρ}(A)`. -/
def innerMomentConeFixedRhoInf (n m N ρ : ℕ) (γ : Measure (LpReal n))
    (A : Fin N → Multiset (Fin n → ℤ)) : Set (Fin N → ℂ) :=
  ⋃ r, innerMomentCone n m N r ρ γ A

theorem innerMomentConeFixedRhoInf_def (n m N ρ : ℕ) (γ : Measure (LpReal n))
    (A : Fin N → Multiset (Fin n → ℤ)) :
    innerMomentConeFixedRhoInf n m N ρ γ A = ⋃ r, innerMomentCone n m N r ρ γ A := by rfl

@[simp] theorem mem_innerMomentConeFixedRhoInf_iff {n m N ρ : ℕ} {γ : Measure (LpReal n)}
    {A : Fin N → Multiset (Fin n → ℤ)} {v : Fin N → ℂ} :
    v ∈ innerMomentConeFixedRhoInf n m N ρ γ A ↔
      ∃ r, v ∈ innerMomentCone n m N r ρ γ A := by
  simp [innerMomentConeFixedRhoInf]

private def monoRePoly {n : ℕ} (a : Multiset (Fin n → ℤ)) : SobolevPoly n :=
  ((2 : ℂ)⁻¹) • (Finsupp.single a 1 + Finsupp.single (a.map (-·)) 1)

private def monoImPoly {n : ℕ} (a : Multiset (Fin n → ℤ)) : SobolevPoly n :=
  (-(Complex.I / 2)) • (Finsupp.single a 1 - Finsupp.single (a.map (-·)) 1)

private lemma isHermitianPoly_monoRePoly {n : ℕ} (a : Multiset (Fin n → ℤ)) :
    IsHermitianPoly (monoRePoly a) := by
  rw [isHermitianPoly_iff, monoRePoly, polyStar_smul, polyStar_add, polyStar_single,
    polyStar_single, map_inv₀, map_ofNat, map_one, Multiset.map_map]
  have hneg : ((-·) ∘ (-·) : (Fin n → ℤ) → (Fin n → ℤ)) = id := funext neg_neg
  rw [hneg, Multiset.map_id, add_comm]

private lemma isHermitianPoly_monoImPoly {n : ℕ} (a : Multiset (Fin n → ℤ)) :
    IsHermitianPoly (monoImPoly a) := by
  rw [isHermitianPoly_iff, monoImPoly, polyStar_smul, polyStar_sub, polyStar_single,
    polyStar_single, map_neg, map_div₀, Complex.conj_I, map_ofNat, map_one, Multiset.map_map]
  have hneg : ((-·) ∘ (-·) : (Fin n → ℤ) → (Fin n → ℤ)) = id := funext neg_neg
  rw [hneg, Multiset.map_id, neg_div, neg_neg, ← neg_sub (Finsupp.single a 1), smul_neg, ← neg_smul]

private lemma evalRealPoly_monoRePoly {n : ℕ} (a : Multiset (Fin n → ℤ)) (c : LpReal n) :
    evalRealPoly (monoRePoly a) c =
      (fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).re := by
  rw [evalRealPoly_def, monoRePoly, evalFourierPoly_smul, evalFourierPoly_add,
    evalFourierPoly_single, evalFourierPoly_single, one_mul, one_mul, fourierMonomial_map_neg,
    Complex.add_conj]; simp

private lemma evalRealPoly_monoImPoly {n : ℕ} (a : Multiset (Fin n → ℤ)) (c : LpReal n) :
    evalRealPoly (monoImPoly a) c =
      (fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).im := by
  rw [evalRealPoly_def, monoImPoly, evalFourierPoly_smul, evalFourierPoly_sub,
    evalFourierPoly_single, evalFourierPoly_single, one_mul, one_mul, fourierMonomial_map_neg,
    Complex.sub_conj]
  push_cast
  have hI : (-(Complex.I / 2)) * (2 * ↑(fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).im *
      Complex.I) = ((fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).im : ℂ) := by
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).im * this
  rw [hI, Complex.ofReal_re]

private lemma harmonicDegree_monoRePoly_le {n : ℕ} (a : Multiset (Fin n → ℤ)) :
    (monoRePoly a).harmonicDegree ≤ harmonicDegree a :=
  (SobolevPoly.harmonicDegree_smul_le _ _).trans
    ((SobolevPoly.harmonicDegree_add_le _ _).trans
      (max_le (by simp [SobolevPoly.harmonicDegree_single])
        (by simp [SobolevPoly.harmonicDegree_single, harmonicDegree_map_neg])))

private lemma harmonicDegree_monoImPoly_le {n : ℕ} (a : Multiset (Fin n → ℤ)) :
    (monoImPoly a).harmonicDegree ≤ harmonicDegree a :=
  (SobolevPoly.harmonicDegree_smul_le _ _).trans
    ((SobolevPoly.harmonicDegree_sub_le _ _).trans
      (max_le (by simp [SobolevPoly.harmonicDegree_single])
        (by simp [SobolevPoly.harmonicDegree_single, harmonicDegree_map_neg])))

private def truncPolySubalg (n m ρ : ℕ) :
    Subalgebra ℝ C(truncModeLpReal n ρ '' fourierEllipsoidReal n m, ℝ) where
  carrier := {f | ∃ p : SobolevPoly n, IsHermitianPoly p ∧ p.harmonicDegree ≤ ρ ∧
    ∀ c : truncModeLpReal n ρ '' fourierEllipsoidReal n m, f c = evalRealPoly p c.1}
  mul_mem' := by
    rintro f g ⟨p, hpH, hpρ, hp⟩ ⟨q, hqH, hqρ, hq⟩
    refine ⟨polyMul p q, hpH.polyMul hqH,
      (harmonicDegree_polyMul_le p q).trans (max_le hpρ hqρ), fun c ↦ ?_⟩
    rw [ContinuousMap.mul_apply, hp c, hq c, evalRealPoly_polyMul_of_isHermitianPoly hpH hqH]
  one_mem' := ⟨polyOne n, isHermitianPoly_polyOne, by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨p, hpH, hpρ, hp⟩ ⟨q, hqH, hqρ, hq⟩
    refine ⟨p + q, hpH.add hqH, (SobolevPoly.harmonicDegree_add_le p q).trans (max_le hpρ hqρ),
      fun c ↦ ?_⟩
    rw [ContinuousMap.add_apply, hp c, hq c, evalRealPoly_add]
  zero_mem' := ⟨0, by simp [isHermitianPoly_iff], by simp, fun _ ↦ by simp⟩
  algebraMap_mem' r := ⟨(r : ℂ) • polyOne n, isHermitianPoly_polyOne.smul_real r,
    (SobolevPoly.harmonicDegree_smul_le _ _).trans (by simp), fun c ↦ by
      change r = evalRealPoly ((r : ℂ) • polyOne n) c.1
      rw [evalRealPoly_smul_real, evalRealPoly_polyOne, mul_one]⟩

private lemma truncPolySubalg_separatesPoints (n m ρ : ℕ) :
    (truncPolySubalg n m ρ).SeparatesPoints := by
  intro c₁ c₂ hne
  have hex : ∃ a : Fin n → ℤ,
      (c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a ≠ (c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a := by
    by_contra h; push Not at h
    exact hne (Subtype.ext (Subtype.ext (lp.ext (funext h))))
  rcases hex with ⟨a, ha⟩
  have ha_box : a ∈ modeBoxInt n ρ := by
    by_contra hnot
    rcases c₁.2 with ⟨x₁, _, hx₁⟩; rcases c₂.2 with ⟨x₂, _, hx₂⟩
    have h1 : (c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a = 0 := by
      rw [← hx₁, truncModeLpReal_apply, ite_eq_right hnot]
    have h2 : (c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a = 0 := by
      rw [← hx₂, truncModeLpReal_apply, ite_eq_right hnot]
    exact ha (h1.trans h2.symm)
  have hdeg_sing : harmonicDegree ({a} : Multiset (Fin n → ℤ)) ≤ ρ := by
    rw [harmonicDegree_singleton, Finset.sup_le_iff]
    exact fun i _ ↦ mem_modeBoxInt_iff.1 ha_box i
  by_cases hre : ((c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).re ≠
      ((c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).re
  · let f : C(truncModeLpReal n ρ '' fourierEllipsoidReal n m, ℝ) :=
      ⟨fun c ↦ evalRealPoly (monoRePoly {a}) c.1,
        (continuous_evalRealPoly (monoRePoly {a})).comp continuous_subtype_val⟩
    refine ⟨f, ⟨f, ⟨monoRePoly {a}, isHermitianPoly_monoRePoly {a},
      (harmonicDegree_monoRePoly_le {a}).trans hdeg_sing, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
    simpa [f, evalRealPoly_monoRePoly] using hre
  · push Not at hre
    have him : ((c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).im ≠
        ((c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).im := fun him ↦ ha (Complex.ext hre him)
    let f : C(truncModeLpReal n ρ '' fourierEllipsoidReal n m, ℝ) :=
      ⟨fun c ↦ evalRealPoly (monoImPoly {a}) c.1,
        (continuous_evalRealPoly (monoImPoly {a})).comp continuous_subtype_val⟩
    refine ⟨f, ⟨f, ⟨monoImPoly {a}, isHermitianPoly_monoImPoly {a},
      (harmonicDegree_monoImPoly_le {a}).trans hdeg_sing, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
    simpa [f, evalRealPoly_monoImPoly] using him

private lemma zero_mem_innerMomentConeFixedRhoInf (n m N ρ : ℕ) (γ : Measure (LpReal n))
    (A : Fin N → Multiset (Fin n → ℤ)) :
    (0 : Fin N → ℂ) ∈ innerMomentConeFixedRhoInf n m N ρ γ A :=
  mem_innerMomentConeFixedRhoInf_iff.2
    ⟨0, mem_innerMomentCone_iff.2 ⟨0, zero_mem_quadModule n m 0 ρ, fun i ↦ by simp⟩⟩

private lemma add_mem_innerMomentConeFixedRhoInf {n m N ρ : ℕ} {γ : Measure (LpReal n)}
    [IsFiniteMeasure (γ.restrict (fourierEllipsoidReal n m))]
    {A : Fin N → Multiset (Fin n → ℤ)} {v₁ v₂ : Fin N → ℂ}
    (h₁ : v₁ ∈ innerMomentConeFixedRhoInf n m N ρ γ A)
    (h₂ : v₂ ∈ innerMomentConeFixedRhoInf n m N ρ γ A) :
    v₁ + v₂ ∈ innerMomentConeFixedRhoInf n m N ρ γ A := by
  rcases mem_innerMomentConeFixedRhoInf_iff.1 h₁ with ⟨r₁, hr₁⟩
  rcases mem_innerMomentCone_iff.1 hr₁ with ⟨p₁, hp₁, hv₁⟩
  rcases mem_innerMomentConeFixedRhoInf_iff.1 h₂ with ⟨r₂, hr₂⟩
  rcases mem_innerMomentCone_iff.1 hr₂ with ⟨p₂, hp₂, hv₂⟩
  refine mem_innerMomentConeFixedRhoInf_iff.2 ⟨max r₁ r₂, mem_innerMomentCone_iff.2
    ⟨p₁ + p₂, add_mem_quadModule (quadModule_mono (le_max_left _ _) le_rfl hp₁)
        (quadModule_mono (le_max_right _ _) le_rfl hp₂), fun i ↦ ?_⟩⟩
  simp only [Pi.add_apply, hv₁ i, hv₂ i, evalFourierPoly_add, mul_add]
  exact (integral_add (integrable_fourierMonomial_mul_evalFourierPoly γ (A i) p₁)
    (integrable_fourierMonomial_mul_evalFourierPoly γ (A i) p₂)).symm

private lemma smul_mem_innerMomentConeFixedRhoInf {n m N ρ : ℕ} {γ : Measure (LpReal n)}
    {A : Fin N → Multiset (Fin n → ℤ)} {t : ℝ} (ht : 0 ≤ t) {v : Fin N → ℂ}
    (hv : v ∈ innerMomentConeFixedRhoInf n m N ρ γ A) :
    t • v ∈ innerMomentConeFixedRhoInf n m N ρ γ A := by
  rcases mem_innerMomentConeFixedRhoInf_iff.1 hv with ⟨r, hr⟩
  rcases mem_innerMomentCone_iff.1 hr with ⟨p, hp, hv'⟩
  refine mem_innerMomentConeFixedRhoInf_iff.2 ⟨r, mem_innerMomentCone_iff.2
    ⟨(t : ℂ) • p, smul_mem_quadModule ht hp, fun i ↦ ?_⟩⟩
  simp only [Pi.smul_apply, Complex.real_smul, hv' i, evalFourierPoly_smul, ← mul_left_comm,
    integral_const_mul]

private lemma dirac_mem_closure_innerMomentConeFixedRhoInf {n m N ρ : ℕ}
    {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ)
    {A : Fin N → Multiset (Fin n → ℤ)} (hρ : indexHarmDegree A ≤ ρ)
    {c₀ : LpReal n} (hc₀ : c₀ ∈ truncModeLpReal n ρ '' fourierEllipsoidReal n m) :
    (fun i : Fin N ↦ fourierMonomial (A i) (c₀ : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) ∈
      closure (innerMomentConeFixedRhoInf n m N ρ γ A) := by
  rcases hasFullSupportOnEllipsoid_iff.1 hγ with ⟨hγ_fin, _, hγ_open⟩
  have : IsFiniteMeasure γ := hγ_fin
  let K : Set (LpReal n) := truncModeLpReal n ρ '' fourierEllipsoidReal n m
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_truncModeLpReal_image n m ρ)
  have hc₀E : c₀ ∈ fourierEllipsoidReal n m := by
    rcases hc₀ with ⟨x, hx, rfl⟩; exact truncModeLpReal_mem_fourierEllipsoidReal hx
  have hc₀_fix : truncModeLpReal n ρ c₀ = c₀ := by
    rcases hc₀ with ⟨x, _, rfl⟩; exact truncModeLpReal_idem n ρ x
  rw [Metric.mem_closure_iff]
  intro ε hε
  let F : LpReal n → Fin N → ℂ :=
    fun c i ↦ fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
  have hF_cont : Continuous F :=
    continuous_pi fun i ↦ (continuous_fourierMonomial n (A i)).comp continuous_subtype_val
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    Metric.continuousAt_iff.1 (hF_cont.continuousAt (x := c₀)) (ε / 2) (half_pos hε)
  let gE : LpReal n → ℝ := fun c ↦ max 0 (1 - dist (truncModeLpReal n ρ c) c₀ / δ)
  have hgE_cont : Continuous gE :=
    continuous_const.max (continuous_const.sub
      (((continuous_truncModeLpReal n ρ).dist continuous_const).div_const δ))
  have hgE_nn : ∀ c, 0 ≤ gE c := fun _ ↦ le_max_left _ _
  have hgE_le : ∀ c, gE c ≤ 1 := fun c ↦ max_le zero_le_one
    (sub_le_self 1 (div_nonneg dist_nonneg hδ.le))
  have hgE_int : Integrable gE (γ.restrict (fourierEllipsoidReal n m)) :=
    Integrable.of_bound hgE_cont.aestronglyMeasurable 1 (Eventually.of_forall fun c ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgE_nn c)]; exact hgE_le c)
  let U : Set (LpReal n) := (truncModeLpReal n ρ) ⁻¹' Metric.ball c₀ (δ / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage (continuous_truncModeLpReal n ρ)
  have hγU_real_pos : 0 < γ.real (U ∩ fourierEllipsoidReal n m) :=
    ENNReal.toReal_pos (hγ_open U hU_open ⟨c₀, by simp [U, hc₀_fix, half_pos hδ], hc₀E⟩).ne'
      (measure_ne_top γ _)
  let I : ℝ := ∫ c in fourierEllipsoidReal n m, gE c ∂γ
  have hI_pos : 0 < I := by
    have hle1 : (1 / 2 : ℝ) * γ.real (U ∩ fourierEllipsoidReal n m) ≤
        ∫ c in U ∩ fourierEllipsoidReal n m, gE c ∂γ := by
      have hconst : (1 / 2 : ℝ) * γ.real (U ∩ fourierEllipsoidReal n m) =
          ∫ _ in U ∩ fourierEllipsoidReal n m, (1 / 2 : ℝ) ∂γ := by
        rw [integral_const, smul_eq_mul, Measure.real, Measure.real,
          Measure.restrict_apply_univ, mul_comm]
      rw [hconst]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by norm_num)
        (hgE_int.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)) ?_
      filter_upwards [ae_restrict_mem
        (hU_open.measurableSet.inter (measurableSet_fourierEllipsoidReal n m))] with c hc
      have hlt : dist (truncModeLpReal n ρ c) c₀ < δ / 2 := hc.1
      have hdiv : dist (truncModeLpReal n ρ c) c₀ / δ < 1 / 2 := by
        rw [div_lt_div_iff₀ hδ (by norm_num : (0 : ℝ) < 2)]; linarith
      exact le_trans (by linarith) (le_max_right _ _)
    have hle2 : ∫ c in U ∩ fourierEllipsoidReal n m, gE c ∂γ ≤ I :=
      setIntegral_mono_set hgE_int (Eventually.of_forall hgE_nn)
        (Eventually.of_forall fun _ h ↦ h.2)
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hγU_real_pos]
  let h : C(K, ℝ) :=
    ⟨fun x ↦ I⁻¹ * gE x.1, continuous_const.mul (hgE_cont.comp continuous_subtype_val)⟩
  have hI_norm : ∫ c in fourierEllipsoidReal n m, I⁻¹ * gE c ∂γ = 1 := by
    rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  have hint_g : ∀ i : Fin N, Integrable (fun c : LpReal n ↦
      fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) * ((I⁻¹ * gE c : ℝ) : ℂ))
      (γ.restrict (fourierEllipsoidReal n m)) := fun i ↦ by
    refine Integrable.of_bound
      ((((continuous_fourierMonomial n (A i)).comp continuous_subtype_val).mul
        (Complex.continuous_ofReal.comp (continuous_const.mul hgE_cont))).aestronglyMeasurable)
      I⁻¹ ?_
    filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 hI_pos.le) (hgE_nn c))]
    calc ‖fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ * (I⁻¹ * gE c)
        ≤ 1 * (I⁻¹ * 1) := mul_le_mul (norm_fourierMonomial_le_of_mem_fourierEllipsoidReal _ hc)
          (mul_le_mul_of_nonneg_left (hgE_le c) (inv_nonneg.2 hI_pos.le))
          (mul_nonneg (inv_nonneg.2 hI_pos.le) (hgE_nn c)) zero_le_one
      _ = I⁻¹ := by ring
  have hbound1 : ∀ i : Fin N,
      ‖(∫ c in fourierEllipsoidReal n m,
          fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) * ((I⁻¹ * gE c : ℝ) : ℂ) ∂γ) -
        F c₀ i‖ ≤ ε / 2 := by
    intro i
    have hint_rhs : Integrable (fun c : LpReal n ↦ F c₀ i * ((I⁻¹ * gE c : ℝ) : ℂ))
        (γ.restrict (fourierEllipsoidReal n m)) :=
      (hgE_int.const_mul I⁻¹).ofReal.const_mul (F c₀ i)
    have hFc0 : F c₀ i =
        ∫ c in fourierEllipsoidReal n m, F c₀ i * ((I⁻¹ * gE c : ℝ) : ℂ) ∂γ := by
      rw [integral_const_mul, integral_complex_ofReal, hI_norm, Complex.ofReal_one, mul_one]
    conv_lhs => rw [hFc0, ← integral_sub (hint_g i) hint_rhs]
    calc ‖∫ c in fourierEllipsoidReal n m,
            (fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) * ((I⁻¹ * gE c : ℝ) : ℂ) -
              F c₀ i * ((I⁻¹ * gE c : ℝ) : ℂ)) ∂γ‖
        ≤ ∫ c in fourierEllipsoidReal n m,
            ‖fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) * ((I⁻¹ * gE c : ℝ) : ℂ) -
              F c₀ i * ((I⁻¹ * gE c : ℝ) : ℂ)‖ ∂γ := norm_integral_le_integral_norm _
      _ ≤ ∫ c in fourierEllipsoidReal n m, (ε / 2) * (I⁻¹ * gE c) ∂γ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hgE_int.const_mul I⁻¹).const_mul (ε / 2)) (Eventually.of_forall fun c ↦ ?_)
          dsimp only
          rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (inv_nonneg.2 hI_pos.le) (hgE_nn c))]
          by_cases hlt : dist (truncModeLpReal n ρ c) c₀ < δ
          · have hFi : ‖fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) - F c₀ i‖ ≤
                ε / 2 := by
              rw [← fourierMonomial_truncModeLpReal
                ((harmonicDegree_le_indexHarmDegree A i).trans hρ) c]
              have hdist := hδ_ball hlt
              rw [dist_pi_lt_iff (half_pos hε)] at hdist
              rw [← dist_eq_norm]; exact (hdist i).le
            exact mul_le_mul_of_nonneg_right hFi (mul_nonneg (inv_nonneg.2 hI_pos.le) (hgE_nn c))
          · push Not at hlt
            have hge1 : 1 ≤ dist (truncModeLpReal n ρ c) c₀ / δ := (one_le_div hδ).2 hlt
            have hg0 : gE c = 0 := max_eq_left (by linarith)
            simp [hg0]
      _ = ε / 2 := by rw [integral_const_mul, hI_norm, mul_one]
  set Mγ : ℝ := (γ.restrict (fourierEllipsoidReal n m)).real Set.univ
  have hMγ_nn : 0 ≤ Mγ := ENNReal.toReal_nonneg
  set η : ℝ := ε / (6 * (Mγ + 1))
  have hη_pos : 0 < η := div_pos hε (by linarith)
  have hdense : (truncPolySubalg n m ρ).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (truncPolySubalg n m ρ) (truncPolySubalg_separatesPoints n m ρ)
  have hmem_cl : h + η • (1 : C(K, ℝ)) ∈ closure (truncPolySubalg n m ρ : Set C(K, ℝ)) := by
    have htop : h + η • (1 : C(K, ℝ)) ∈ (⊤ : Subalgebra ℝ C(K, ℝ)) := trivial
    rw [← hdense] at htop; exact htop
  obtain ⟨f, ⟨p, hpH, hpρ, hfp⟩, hdist_f⟩ :=
    Metric.mem_closure_iff.1 hmem_cl (η / 2) (half_pos hη_pos)
  have happrox : ∀ c ∈ fourierEllipsoidReal n m,
      |evalRealPoly p c - (I⁻¹ * gE c + η)| < η / 2 := fun c hc ↦ by
    let x : K := ⟨truncModeLpReal n ρ c, ⟨c, hc, rfl⟩⟩
    have hx_p : evalRealPoly p c = f x := by rw [← evalRealPoly_truncModeLpReal hpρ c, hfp x]
    have hx_h : h x = I⁻¹ * gE c := by simp [h, gE, x, truncModeLpReal_idem]
    rw [hx_p, ← hx_h]
    have hle : |(h + η • (1 : C(K, ℝ))) x - f x| ≤ dist (h + η • (1 : C(K, ℝ))) f := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (h + η • (1 : C(K, ℝ)) - f) x
    rw [abs_sub_comm]
    exact lt_of_le_of_lt (by simpa using hle) hdist_f
  have hp_pos : ∀ c ∈ fourierEllipsoidReal n m, 0 < evalRealPoly p c := fun c hc ↦ by
    have h1 := happrox c hc
    have h2 : 0 ≤ I⁻¹ * gE c := mul_nonneg (inv_nonneg.2 hI_pos.le) (hgE_nn c)
    linarith [neg_abs_le (evalRealPoly p c - (I⁻¹ * gE c + η))]
  obtain ⟨r, hr⟩ := putinar_fourierEllipsoidReal hpH hpρ hp_pos
  let v : Fin N → ℂ := fun i ↦ ∫ c in fourierEllipsoidReal n m,
    fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
      evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂γ
  refine ⟨v, mem_innerMomentConeFixedRhoInf_iff.2
    ⟨r, mem_innerMomentCone_iff.2 ⟨p, hr, fun _ ↦ rfl⟩⟩, ?_⟩
  rw [dist_pi_lt_iff hε]; intro i; rw [dist_comm, dist_eq_norm]
  have hbound2 : ‖v i - ∫ c in fourierEllipsoidReal n m,
      fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
        ((I⁻¹ * gE c : ℝ) : ℂ) ∂γ‖ < ε / 2 := by
    dsimp only [v]
    rw [← integral_sub (integrable_fourierMonomial_mul_evalFourierPoly γ (A i) p) (hint_g i)]
    calc ‖∫ c in fourierEllipsoidReal n m,
            (fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
                evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) -
              fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
                ((I⁻¹ * gE c : ℝ) : ℂ)) ∂γ‖
        ≤ ∫ c in fourierEllipsoidReal n m,
            ‖fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
                evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) -
              fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
                ((I⁻¹ * gE c : ℝ) : ℂ)‖ ∂γ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in fourierEllipsoidReal n m, (3 / 2 * η : ℝ) ∂γ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
          rw [← mul_sub, norm_mul, ← hpH.ofReal_evalRealPoly c, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
          have hdiff : |evalRealPoly p c - I⁻¹ * gE c| ≤ 3 / 2 * η := by
            have h1 := (happrox c hc).le
            have htri := abs_add_le (evalRealPoly p c - (I⁻¹ * gE c + η)) η
            have hsum : (evalRealPoly p c - (I⁻¹ * gE c + η)) + η = evalRealPoly p c - I⁻¹ * gE c :=
              by ring
            rw [hsum, abs_of_pos hη_pos] at htri; linarith
          exact (mul_le_mul (norm_fourierMonomial_le_of_mem_fourierEllipsoidReal (A i) hc) hdiff
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = Mγ * (3 / 2 * η) := by rw [integral_const, smul_eq_mul]
      _ < ε / 2 := by
          have hmul : 6 * (Mγ + 1) * η = ε := by dsimp only [η]; field_simp
          nlinarith
  calc ‖v i - F c₀ i‖
      = ‖(v i - ∫ c in fourierEllipsoidReal n m,
            fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
              ((I⁻¹ * gE c : ℝ) : ℂ) ∂γ) +
          ((∫ c in fourierEllipsoidReal n m,
              fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
                ((I⁻¹ * gE c : ℝ) : ℂ) ∂γ) - F c₀ i)‖ := by ring_nf
    _ ≤ ‖v i - ∫ c in fourierEllipsoidReal n m,
            fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
              ((I⁻¹ * gE c : ℝ) : ℂ) ∂γ‖ +
          ‖(∫ c in fourierEllipsoidReal n m,
              fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
                ((I⁻¹ * gE c : ℝ) : ℂ) ∂γ) - F c₀ i‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hbound2 (hbound1 i)
    _ = ε := add_halves ε

/-- Fixed-`ρ` inner cone density: for any full-support reference measure `γ` on
`fourierEllipsoidReal n m` and `ρ ≥ indexHarmDegree A`,
`closure (⋃ r, C^{inn}_{r,ρ}(A)) = closure (C(A))` (valid for all `m : ℕ`). -/
theorem closure_innerMomentConeFixedRhoInf_eq_closure_sobolevMomentConeReal {n m N ρ : ℕ}
    {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ)
    {A : Fin N → Multiset (Fin n → ℤ)} (hρ : indexHarmDegree A ≤ ρ) :
    closure (innerMomentConeFixedRhoInf n m N ρ γ A) = closure (sobolevMomentConeReal n m N A) := by
  have : IsFiniteMeasure γ := (hasFullSupportOnEllipsoid_iff.1 hγ).1
  refine Set.Subset.antisymm (closure_mono fun v hv ↦ by
    rcases mem_innerMomentConeFixedRhoInf_iff.1 hv with ⟨r, hr⟩
    exact innerMomentCone_subset_sobolevMomentConeReal n m N r ρ γ A hr) ?_
  refine closure_minimal ?_ isClosed_closure
  let C_cl : Set (Fin N → ℂ) := closure (innerMomentConeFixedRhoInf n m N ρ γ A)
  have hC_zero : (0 : Fin N → ℂ) ∈ C_cl :=
    subset_closure (zero_mem_innerMomentConeFixedRhoInf n m N ρ γ A)
  have hC_add : ∀ {v₁ v₂}, v₁ ∈ C_cl → v₂ ∈ C_cl → v₁ + v₂ ∈ C_cl := fun {v₁ v₂} h₁ h₂ ↦ by
    have hpair : (v₁, v₂) ∈ closure (innerMomentConeFixedRhoInf n m N ρ γ A ×ˢ
        innerMomentConeFixedRhoInf n m N ρ γ A) := by rw [closure_prod_eq]; exact ⟨h₁, h₂⟩
    exact ((image_closure_subset_closure_image continuous_add).trans (closure_mono (by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact add_mem_innerMomentConeFixedRhoInf ha hb)))
      ⟨(v₁, v₂), hpair, rfl⟩
  have hC_smul : ∀ {t : ℝ}, 0 ≤ t → ∀ {v}, v ∈ C_cl → t • v ∈ C_cl := fun {t} ht {v} hv ↦
    ((image_closure_subset_closure_image (continuous_const_smul t)).trans (closure_mono (by
      rintro _ ⟨a, ha, rfl⟩; exact smul_mem_innerMomentConeFixedRhoInf ht ha))) ⟨v, hv, rfl⟩
  have hC_sum : ∀ {k : ℕ} (s : Finset (Fin k)) (w : Fin k → ℝ) (f : Fin k → Fin N → ℂ),
      (∀ j ∈ s, 0 ≤ w j) → (∀ j ∈ s, f j ∈ C_cl) → (∑ j ∈ s, w j • f j) ∈ C_cl := by
    intro k s w f hw hf; classical
    induction s using Finset.induction_on with
    | empty => simpa using hC_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hC_add (hC_smul (hw a (Finset.mem_insert_self a s)) (hf a (Finset.mem_insert_self a s)))
        (ih (fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
  intro v hv
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff] at hv
  rcases hv with ⟨ν, hν_fin, _, hν_eq⟩
  have : IsFiniteMeasure ν := hν_fin
  let K : Set (LpReal n) := truncModeLpReal n ρ '' fourierEllipsoidReal n m
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_truncModeLpReal_image n m ρ)
  let νK : Measure K := Measure.map (truncToK n m ρ) (ν.restrict (fourierEllipsoidReal n m))
  have : IsFiniteMeasure νK := Measure.isFiniteMeasure_map _ _
  set M : ℝ := νK.real Set.univ
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  by_cases hM0 : M = 0
  · have hνK0 : νK = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (ENNReal.toReal_eq_zero_iff _).1 hM0 |>.resolve_right (measure_ne_top νK Set.univ)
    have hv0 : v = 0 := by
      funext i
      rw [hν_eq i, fourierMomentReal_eq_integral_map_truncToK ν
        ((harmonicDegree_le_indexHarmDegree A i).trans hρ)]
      change ∫ x : K, fourierMonomial (A i) (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂νK = 0
      rw [hνK0, integral_zero_measure]
    rw [hv0]; exact hC_zero
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    rw [← isClosed_closure.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let F : K → Fin N → ℂ :=
      fun x i ↦ fourierMonomial (A i) (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
    have hF_cont : Continuous F :=
      continuous_pi fun i ↦ (continuous_fourierMonomial n (A i)).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hF_cont) (ε / (2 * M))
      (div_pos hε (by positivity))
    obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun x : K ↦ Metric.ball x (δ / 2)) (fun _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (half_pos hδ)⟩)
    classical
    let k : ℕ := Fintype.card ↥t
    let e : Fin k ≃ ↥t := (Fintype.equivFin ↥t).symm
    let x : Fin k → K := fun j ↦ (e j).1
    have hx_cov : (⋃ j : Fin k, Metric.ball (x j) (δ / 2)) = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      have hy := ht_cov (Set.mem_univ y)
      rw [Set.mem_iUnion₂] at hy
      rcases hy with ⟨z, hz, hyz⟩
      exact Set.mem_iUnion.2 ⟨e.symm ⟨z, hz⟩, by simpa [x] using hyz⟩
    let S : Fin k → Set K := fun j ↦
      Metric.ball (x j) (δ / 2) \ ⋃ l : {l : Fin k // l < j}, Metric.ball (x l.1) (δ / 2)
    have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦
      Metric.isOpen_ball.measurableSet.diff
        (MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro j₁ j₂ hne; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hy₂.2 (Set.mem_iUnion.2 ⟨⟨j₁, hlt⟩, hy₁.1⟩)
      · exact hy₁.2 (Set.mem_iUnion.2 ⟨⟨j₂, hgt⟩, hy₂.1⟩)
    have hS_union : (⋃ j : Fin k, S j) = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      have hex : ∃ j : Fin k, y ∈ Metric.ball (x j) (δ / 2) :=
        Set.mem_iUnion.1 (hx_cov.symm ▸ Set.mem_univ y)
      let P : Finset (Fin k) := Finset.univ.filter fun j ↦ y ∈ Metric.ball (x j) (δ / 2)
      have hP : P.Nonempty := by
        rcases hex with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ : Fin k := P.min' hP
      refine Set.mem_iUnion.2 ⟨j₀, (Finset.mem_filter.1 (Finset.min'_mem P hP)).2, fun hy_prev ↦ ?_⟩
      rcases Set.mem_iUnion.1 hy_prev with ⟨⟨l, hl⟩, hyl⟩
      exact not_le_of_gt hl (Finset.min'_le P l (Finset.mem_filter.2 ⟨Finset.mem_univ l, hyl⟩))
    let w : Fin N → ℂ := ∑ j : Fin k, (νK.real (S j)) • F (x j)
    refine ⟨w, hC_sum Finset.univ (fun j ↦ νK.real (S j)) (fun j ↦ F (x j))
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun j _ ↦ dirac_mem_closure_innerMomentConeFixedRhoInf hγ hρ (x j).2), ?_⟩
    rw [dist_pi_lt_iff hε]; intro i; rw [dist_eq_norm]
    have hv_eq : v i = ∑ j : Fin k, ∫ y in S j, F y i ∂νK := by
      have hintF : Integrable (fun y : K ↦ F y i) νK :=
        ((continuous_apply i).comp hF_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hbiInt : ∀ s : Finset (Fin k),
          ∫ y in ⋃ j ∈ s, S j, F y i ∂νK = ∑ j ∈ s, ∫ y in S j, F y i ∂νK := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
            setIntegral_empty, Finset.sum_empty]
        | insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
          refine setIntegral_union ?_ (MeasurableSet.biUnion s.countable_toSet fun j _ ↦ hS_meas j)
            hintF.integrableOn hintF.integrableOn
          rw [Set.disjoint_iUnion₂_right]
          exact fun j hj ↦ hS_disj (fun h ↦ ha (h ▸ hj))
      rw [hν_eq i, fourierMomentReal_eq_integral_map_truncToK ν
        ((harmonicDegree_le_indexHarmDegree A i).trans hρ)]
      change ∫ y : K, F y i ∂νK = _
      rw [← setIntegral_univ, ← hS_union,
        show (⋃ j : Fin k, S j) = ⋃ j ∈ (Finset.univ : Finset (Fin k)), S j by
          ext z; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left],
        hbiInt Finset.univ]
    have hw_eq : w i = ∑ j : Fin k, ∫ _ in S j, F (x j) i ∂νK := by
      simp only [w, Finset.sum_apply, Pi.smul_apply, integral_const, Measure.real,
        Measure.restrict_apply_univ]
    have hsum_mass : (∑ j : Fin k, νK.real (S j)) = M := by
      have hmeas : νK (⋃ j ∈ (Finset.univ : Finset (Fin k)), S j) = ∑ j : Fin k, νK (S j) :=
        measure_biUnion_finset (fun j₁ _ j₂ _ hne ↦ hS_disj hne) (fun j _ ↦ hS_meas j)
      rw [show (⋃ j ∈ (Finset.univ : Finset (Fin k)), S j) = ⋃ j : Fin k, S j by
        ext z; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left],
        hS_union] at hmeas
      simp only [M, Measure.real, hmeas, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top νK (S j))]
    rw [hv_eq, hw_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin k, ((∫ y in S j, F y i ∂νK) - ∫ _ in S j, F (x j) i ∂νK)‖
        ≤ ∑ j : Fin k, ‖(∫ y in S j, F y i ∂νK) - ∫ _ in S j, F (x j) i ∂νK‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin k, (ε / (2 * M)) * νK.real (S j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hint1 : IntegrableOn (fun y : K ↦ F y i) (S j) νK :=
            (((continuous_apply i).comp hF_cont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
          rw [← integral_sub hint1 (integrable_const _)]
          calc ‖∫ y in S j, (F y i - F (x j) i) ∂νK‖
              ≤ ∫ y in S j, ‖F y i - F (x j) i‖ ∂νK := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in S j, (ε / (2 * M)) ∂νK := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (integrable_const _) ?_
                filter_upwards [ae_restrict_mem (hS_meas j)] with y hy
                have hFlt := hδ_unif (lt_trans hy.1 (half_lt_self hδ))
                rw [dist_pi_lt_iff (div_pos hε (by positivity))] at hFlt
                rw [← dist_eq_norm]; exact (hFlt i).le
            _ = (ε / (2 * M)) * νK.real (S j) := by
                rw [integral_const, smul_eq_mul, Measure.real, Measure.real,
                  Measure.restrict_apply_univ, mul_comm]
      _ = (ε / (2 * M)) * M := by rw [← Finset.mul_sum, hsum_mass]
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

/-- Closure equality `closure (C^{inn}_{∞,∞}(A)) = closure (C(A))` for any full-support
reference measure `γ` on `fourierEllipsoidReal n m` (valid for all `m : ℕ`). -/
theorem closure_innerMomentConeInf_eq_closure_sobolevMomentConeReal {n m N : ℕ}
    {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ)
    (A : Fin N → Multiset (Fin n → ℤ)) :
    closure (innerMomentConeInf n m N γ A) = closure (sobolevMomentConeReal n m N A) := by
  have : IsFiniteMeasure γ := (hasFullSupportOnEllipsoid_iff.1 hγ).1
  have h1 : innerMomentConeFixedRhoInf n m N (indexHarmDegree A) γ A ⊆
      innerMomentConeInf n m N γ A := fun v hv ↦ by
    rcases mem_innerMomentConeFixedRhoInf_iff.1 hv with ⟨r, hr⟩
    exact innerMomentCone_subset_innerMomentConeInf n m N r (indexHarmDegree A) γ A hr
  refine Set.Subset.antisymm
    (closure_mono (innerMomentConeInf_subset_sobolevMomentConeReal n m N γ A)) ?_
  rw [← closure_innerMomentConeFixedRhoInf_eq_closure_sobolevMomentConeReal hγ le_rfl]
  exact closure_mono h1

/-- **Proposition 9**: `closure (C^{inn}_{∞,∞}(A)) = C(A)` whenever `γ` has
full support on `fourierEllipsoidReal n m` and `0 ∈ Set.range A` (valid for all `m : ℕ`). -/
theorem closure_innerMomentConeInf_eq_sobolevMomentConeReal {n m N : ℕ}
    {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ)
    {A : Fin N → Multiset (Fin n → ℤ)} (h0 : (0 : Multiset (Fin n → ℤ)) ∈ Set.range A) :
    closure (innerMomentConeInf n m N γ A) = sobolevMomentConeReal n m N A := by
  rw [closure_innerMomentConeInf_eq_closure_sobolevMomentConeReal hγ A,
    (isClosed_sobolevMomentConeReal_of_zero_mem h0).closure_eq]

/-- Fixed-`ρ` inner density on normalized probability slices:
`closure (⋃ r, innerMomentSlice n m N r ρ γ A i₀) = sobolevMomentSlice n m N A i₀`. -/
theorem closure_innerMomentSliceFixedRhoInf_eq_sobolevMomentSlice {n m N ρ : ℕ}
    {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ)
    {A : Fin N → Multiset (Fin n → ℤ)} {i₀ : Fin N} (hi₀ : A i₀ = 0)
    (hρ : indexHarmDegree A ≤ ρ) :
    closure (⋃ r, innerMomentSlice n m N r ρ γ A i₀) = sobolevMomentSlice n m N A i₀ := by
  have : IsFiniteMeasure γ := (hasFullSupportOnEllipsoid_iff.1 hγ).1
  have hclosed : IsClosed (sobolevMomentSlice n m N A i₀) :=
    (isCompact_sobolevMomentSlice hi₀).isClosed
  refine Set.Subset.antisymm
    (closure_minimal (Set.iUnion_subset fun r ↦
      innerMomentSlice_subset_sobolevMomentSlice n m N r ρ γ A i₀) hclosed) ?_
  intro v ⟨hvC, hv1⟩
  have hv_cl : v ∈ closure (innerMomentConeFixedRhoInf n m N ρ γ A) := by
    rw [closure_innerMomentConeFixedRhoInf_eq_closure_sobolevMomentConeReal hγ hρ]
    exact subset_closure hvC
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 hv_cl
  have hu_real : ∀ k, (u k i₀).im = 0 := fun k ↦ by
    rcases mem_innerMomentConeFixedRhoInf_iff.1 (hu_mem k) with ⟨r, hr⟩
    rcases mem_innerMomentCone_iff.1 hr with ⟨p, hp, hup⟩
    rw [hup i₀, hi₀]
    have hfun : (fun c : LpReal n ↦
        fourierMonomial (0 : Multiset (Fin n → ℤ)) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
          evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) =
        fun c ↦ (evalRealPoly p c : ℂ) := funext fun c ↦ by
      rw [fourierMonomial_zero, one_mul,
        (isHermitianPoly_of_mem_quadModule hp).ofReal_evalRealPoly c]
    rw [hfun, integral_complex_ofReal, Complex.ofReal_im]
  have hlim_re : Tendsto (fun k ↦ (u k i₀).re) atTop (𝓝 1) := by
    have h : Tendsto (fun k ↦ (u k i₀).re) atTop (𝓝 (v i₀).re) :=
      (Complex.continuous_re.tendsto _).comp ((continuous_apply i₀).tendsto _ |>.comp hu_lim)
    rwa [hv1, Complex.one_re] at h
  have hev_pos : ∀ᶠ k in atTop, 0 < (u k i₀).re := hlim_re.eventually (Ioi_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev_pos
  rcases hev_pos with ⟨K₀, hK₀⟩
  let w : ℕ → Fin N → ℂ := fun k ↦ ((u (k + K₀) i₀).re)⁻¹ • u (k + K₀)
  have hw_mem : ∀ k, w k ∈ ⋃ r, innerMomentSlice n m N r ρ γ A i₀ := fun k ↦ by
    have hpos : 0 < (u (k + K₀) i₀).re := hK₀ (k + K₀) (Nat.le_add_left _ _)
    have hcone : w k ∈ innerMomentConeFixedRhoInf n m N ρ γ A :=
      smul_mem_innerMomentConeFixedRhoInf (inv_nonneg.2 hpos.le) (hu_mem (k + K₀))
    rcases mem_innerMomentConeFixedRhoInf_iff.1 hcone with ⟨r, hr⟩
    refine Set.mem_iUnion.2 ⟨r, hr, ?_⟩
    simp only [w, Pi.smul_apply, Complex.real_smul]
    set t : ℝ := (u (k + K₀) i₀).re
    have hu_eq : u (k + K₀) i₀ = (t : ℂ) := Complex.ext rfl (hu_real (k + K₀))
    rw [hu_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  have hw_lim : Tendsto w atTop (𝓝 v) := by
    have hshift : Tendsto (fun k ↦ k + K₀) atTop atTop := tendsto_add_atTop_nat K₀
    have hinv : Tendsto (fun k ↦ ((u (k + K₀) i₀).re)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using (hlim_re.comp hshift).inv₀ one_ne_zero
    simpa using hinv.smul (hu_lim.comp hshift)
  exact mem_closure_of_tendsto hw_lim (Eventually.of_forall hw_mem)

end InnerDensity

/-! ### 4. Errata Witnesses for Propositions 6 and 9 -/

section ErrataWitnesses

/-- **Erratum witness for Propositions 6 and 9 (`∅ ∉ A`)**: when the zero index `0` is omitted
from `A`, `sobolevMomentConeReal` need not be closed! For `n = 1, m = 1`,
`A = ![{![0], ![0]}, {![0], ![0], ![0], ![0]}]`, the vector `![1, 0]` lies in
`closure (sobolevMomentConeReal 1 1 2 A)` (approximated by `(k + 1) • δ_{c_k}` with
`c_k(0) = 1 / √(k + 1)`) but not in `sobolevMomentConeReal 1 1 2 A`. -/
theorem not_isClosed_sobolevMomentConeReal_of_zero_notMem :
    let A : Fin 2 → Multiset (Fin 1 → ℤ) := ![{![0], ![0]}, {![0], ![0], ![0], ![0]}]
    (![1, 0] : Fin 2 → ℂ) ∈ closure (sobolevMomentConeReal 1 1 2 A) ∧
      (![1, 0] : Fin 2 → ℂ) ∉ sobolevMomentConeReal 1 1 2 A := by
  intro A
  have hzero_vec : (![0] : Fin 1 → ℤ) = 0 := by ext i; fin_cases i; rfl
  have hA0 : A 0 = ({0, 0} : Multiset (Fin 1 → ℤ)) := by simp [A, hzero_vec]
  have hA1 : A 1 = ({0, 0, 0, 0} : Multiset (Fin 1 → ℤ)) := by simp [A, hzero_vec]
  constructor
  · let c_seq : ℕ → LpReal 1 := fun k ↦
      ⟨lp.single (E := fun _ : Fin 1 → ℤ ↦ ℂ) 2 (0 : Fin 1 → ℤ)
          ((1 / Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ),
        (mem_lpRealSubmodule_iff 1 _).2 fun a ↦ by
          change (lp.single (E := fun _ : Fin 1 → ℤ ↦ ℂ) 2 (0 : Fin 1 → ℤ)
              ((1 / Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ)) (-a) =
            star ((lp.single (E := fun _ : Fin 1 → ℤ ↦ ℂ) 2 (0 : Fin 1 → ℤ)
              ((1 / Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ)) a)
          by_cases ha : a = 0
          · subst ha; simp
          · have hna : -a ≠ 0 := neg_ne_zero.2 ha
            simp [ha, hna]⟩
    have hc0 : ∀ k, (c_seq k : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0 =
        ((1 / Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) := fun k ↦ by simp [c_seq]
    have hc_mem : ∀ k, c_seq k ∈ fourierEllipsoidReal 1 1 := fun k ↦ by
      rw [mem_fourierEllipsoidReal_iff, mem_fourierEllipsoid_iff_summable]
      have hzero : ∀ a : Fin 1 → ℤ, a ∉ ({0} : Finset (Fin 1 → ℤ)) →
          sobolevWeight 1 1 a * ‖(c_seq k : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) a‖ ^ 2 = 0 :=
        fun a ha ↦ by
          have hne : a ≠ 0 := Finset.notMem_singleton.1 ha
          simp [c_seq, hne]
      refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
      rw [tsum_eq_sum hzero, Finset.sum_singleton, hc0 k, sobolevWeight_zero, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 1)]
      exact inv_le_one_of_one_le₀ (by linarith)
    let u : ℕ → Fin 2 → ℂ := fun k ↦ ![1, (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ)]
    have hu_mem : ∀ k, u k ∈ sobolevMomentConeReal 1 1 2 A := fun k ↦ by
      rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
      let ν : Measure (LpReal 1) := ((k + 1 : ℕ) : ℝ≥0∞) • Measure.dirac (c_seq k)
      have hfin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
      have hsupp : ν (fourierEllipsoidReal 1 1)ᶜ = 0 := by
        simp [ν, Measure.dirac_apply' _ (measurableSet_fourierEllipsoidReal 1 1).compl,
          Set.indicator_of_notMem, hc_mem k]
      have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hsq : ((1 / Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) =
          (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, one_div, ← mul_inv, Real.mul_self_sqrt hkpos.le]
      refine ⟨ν, hfin, hsupp, fun i ↦ ?_⟩
      rw [fourierMomentReal_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp),
        integral_smul_measure, integral_dirac]
      have hcast : ((((k + 1 : ℕ) : ℝ≥0∞).toReal : ℝ) : ℂ) = ((k + 1 : ℝ) : ℂ) := by
        rw [ENNReal.toReal_natCast]; push_cast; rfl
      rw [Complex.real_smul, hcast]
      fin_cases i
      · change (1 : ℂ) = ((k + 1 : ℝ) : ℂ) * fourierMonomial (A 0) (c_seq k : lp _ 2)
        rw [hA0, Multiset.insert_eq_cons, fourierMonomial_cons, fourierMonomial_singleton,
          hc0 k, hsq, ← Complex.ofReal_mul, mul_inv_cancel₀ hkpos.ne', Complex.ofReal_one]
      · change (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) =
          ((k + 1 : ℝ) : ℂ) * fourierMonomial (A 1) (c_seq k : lp _ 2)
        rw [hA1, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
          fourierMonomial_cons, fourierMonomial_cons, fourierMonomial_cons,
          fourierMonomial_singleton, hc0 k]
        set z : ℂ := ((1 / Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ)
        have hmul : ((k + 1 : ℝ) : ℂ) * (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hkpos.ne', Complex.ofReal_one]
        calc (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) = 1 * (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) := (one_mul _).symm
          _ = ((k + 1 : ℝ) : ℂ) * (z * z) * (z * z) := by rw [hsq, hmul]
          _ = ((k + 1 : ℝ) : ℂ) * (z * (z * (z * z))) := by ring
    have hu_lim : Tendsto u atTop (𝓝 (![1, 0] : Fin 2 → ℂ)) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · simp [u]
      · have h0 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hc : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [u] using hc
    exact mem_closure_of_tendsto hu_lim (Eventually.of_forall hu_mem)
  · intro hmem
    rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff] at hmem
    rcases hmem with ⟨ν, hfin, _, hν⟩
    have : IsFiniteMeasure ν := hfin
    have hc0_real : ∀ c : LpReal 1,
        (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0 = (((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re : ℂ) :=
      fun c ↦ by
        have h := c.coeff_neg_eq_star 0; rw [neg_zero] at h
        exact (Complex.conj_eq_iff_re.1 h.symm).symm
    have h4 : (∫ c in fourierEllipsoidReal 1 1,
        ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re ^ 4 ∂ν) = 0 := by
      have h1 := hν 1
      change (0 : ℂ) = fourierMomentReal 1 ν (A 1) at h1
      rw [hA1, fourierMomentReal_def] at h1
      have hfun : (fun c : LpReal 1 ↦
          fourierMonomial ({0, 0, 0, 0} : Multiset (Fin 1 → ℤ))
            (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2)) =
          fun c : LpReal 1 ↦ ((((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re ^ 4 : ℝ) : ℂ) :=
        funext fun c ↦ by
          rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
            fourierMonomial_cons, fourierMonomial_cons, fourierMonomial_cons,
            fourierMonomial_singleton]
          set r : ℝ := ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re
          have hcr : (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0 = (r : ℂ) := hc0_real c
          rw [hcr]; push_cast; ring
      rw [hfun, integral_complex_ofReal] at h1
      simpa using (congrArg Complex.re h1).symm
    have hint4 : Integrable
        (fun c : LpReal 1 ↦ ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re ^ 4)
        (ν.restrict (fourierEllipsoidReal 1 1)) := by
      refine Integrable.of_bound
        (((Complex.continuous_re.comp ((lp.evalCLM ℂ (fun _ : Fin 1 → ℤ ↦ ℂ) 2 0).continuous.comp
          continuous_subtype_val)).pow 4).aestronglyMeasurable) 1 ?_
      filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal 1 1)] with c hc
      have hle : |((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re| ≤ 1 := by
        have h1 := norm_fourierMonomial_le_of_mem_fourierEllipsoidReal
          ({0} : Multiset (Fin 1 → ℤ)) hc
        rw [fourierMonomial_singleton] at h1
        exact (Complex.abs_re_le_norm _).trans h1
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hle
    have hae0 : ∀ᵐ (c : LpReal 1) ∂(ν.restrict (fourierEllipsoidReal 1 1)),
        ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re = 0 := by
      have hae4 := (integral_eq_zero_iff_of_nonneg (μ := ν.restrict (fourierEllipsoidReal 1 1))
        (fun c : LpReal 1 ↦ by positivity) hint4).1 h4
      filter_upwards [hae4] with c hc
      rw [Pi.zero_apply] at hc
      have h4' : (((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re ^ 2) ^ 2 = 0 := by linarith
      have h2' : ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re ^ 2 = 0 := by nlinarith
      nlinarith
    have h2 : (∫ c in fourierEllipsoidReal 1 1,
        ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re ^ 2 ∂ν) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with c hc; simp [hc]
    have h0eq := hν 0
    change (1 : ℂ) = fourierMomentReal 1 ν (A 0) at h0eq
    rw [hA0, fourierMomentReal_def] at h0eq
    have hfun2 : (fun c : LpReal 1 ↦
        fourierMonomial ({0, 0} : Multiset (Fin 1 → ℤ))
          (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2)) =
        fun c : LpReal 1 ↦ ((((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re ^ 2 : ℝ) : ℂ) :=
      funext fun c ↦ by
        rw [Multiset.insert_eq_cons, fourierMonomial_cons, fourierMonomial_singleton]
        set r : ℝ := ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0).re
        have hcr : (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0 = (r : ℂ) := hc0_real c
        rw [hcr]; push_cast; ring
    rw [hfun2, integral_complex_ofReal, h2, Complex.ofReal_zero] at h0eq
    exact one_ne_zero h0eq

/-- **Erratum witness for Proposition 9 (full-support necessity)**: for the Borel probability
measure `γ = δ₀` supported on `fourierEllipsoidReal 1 1` (which lacks full topological support),
`closure (C^{inn}_{∞,∞}(![0, {0}])) ≠ C(![0, {0}])` even though `∅ ∈ A`. -/
theorem innerMomentConeInf_dirac_zero_ne_sobolevMomentConeReal :
    let γ : Measure (LpReal 1) := Measure.dirac (0 : LpReal 1)
    let A : Fin 2 → Multiset (Fin 1 → ℤ) := ![0, {(0 : Fin 1 → ℤ)}]
    IsProbabilityMeasure γ ∧ γ (fourierEllipsoidReal 1 1)ᶜ = 0 ∧
      closure (innerMomentConeInf 1 1 2 γ A) ≠ sobolevMomentConeReal 1 1 2 A := by
  dsimp only
  let γ : Measure (LpReal 1) := Measure.dirac (0 : LpReal 1)
  let A : Fin 2 → Multiset (Fin 1 → ℤ) := ![0, {(0 : Fin 1 → ℤ)}]
  have h0E : (0 : LpReal 1) ∈ fourierEllipsoidReal 1 1 := by
    rw [fourierEllipsoidReal_eq_diagWeightOpReal_image]; exact ⟨0, by simp, map_zero _⟩
  have hsupp : γ (fourierEllipsoidReal 1 1)ᶜ = 0 := by
    simp [γ, Measure.dirac_apply' _ (measurableSet_fourierEllipsoidReal 1 1).compl, h0E]
  refine ⟨inferInstance, hsupp, fun heq ↦ ?_⟩
  have hsub : innerMomentConeInf 1 1 2 γ A ⊆ {v : Fin 2 → ℂ | v 1 = 0} := by
    rintro v hv; rcases mem_innerMomentConeInf_iff.1 hv with ⟨r, ρ, hr⟩
    rcases mem_innerMomentCone_iff.1 hr with ⟨p, _, hvp⟩; change v 1 = 0
    rw [hvp 1, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)]
    dsimp only [γ]; rw [integral_dirac]; simp [A]
  have hcl : closure (innerMomentConeInf 1 1 2 γ A) ⊆ {v : Fin 2 → ℂ | v 1 = 0} :=
    closure_minimal hsub (isClosed_eq (continuous_apply (1 : Fin 2)) continuous_const)
  let c₁ : LpReal 1 :=
    ⟨lp.single 2 (0 : Fin 1 → ℤ) (1 : ℂ), (mem_lpRealSubmodule_iff 1 _).2 fun a ↦ by
      by_cases ha : a = 0
      · subst ha; simp
      · simp [ha, neg_ne_zero.2 ha]⟩
  have hc₁E : c₁ ∈ fourierEllipsoidReal 1 1 := by
    rw [mem_fourierEllipsoidReal_iff, mem_fourierEllipsoid_iff_summable]
    have hzero : ∀ a : Fin 1 → ℤ, a ∉ ({0} : Finset (Fin 1 → ℤ)) →
        sobolevWeight 1 1 a * ‖(c₁ : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) a‖ ^ 2 = 0 := fun a ha ↦ by
      simp [c₁, Finset.notMem_singleton.1 ha]
    refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
    rw [tsum_eq_sum hzero, Finset.sum_singleton, sobolevWeight_zero]; simp [c₁]
  have hsupp1 : (Measure.dirac c₁) (fourierEllipsoidReal 1 1)ᶜ = 0 := by
    simp [Measure.dirac_apply' _ (measurableSet_fourierEllipsoidReal 1 1).compl, hc₁E]
  have hmem : (fun i : Fin 2 ↦ fourierMomentReal 1 (Measure.dirac c₁) (A i)) ∈
      sobolevMomentConeReal 1 1 2 A := by
    rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
    exact ⟨Measure.dirac c₁, inferInstance, hsupp1, fun _ ↦ rfl⟩
  rw [← heq] at hmem
  have h10 : fourierMomentReal 1 (Measure.dirac c₁) (A 1) = 0 := hcl hmem
  rw [fourierMomentReal_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp1),
    integral_dirac] at h10
  simp [A, c₁] at h10

end ErrataWitnesses

end Papers.arxiv_2401_07734
