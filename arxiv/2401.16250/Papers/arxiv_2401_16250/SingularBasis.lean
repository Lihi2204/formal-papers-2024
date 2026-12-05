module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.ApproxSingularFunctions

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Order.Filter.Cofinite
import Mathlib.SetTheory.Cardinal.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Existence of Right-Singular Eigenfamilies and Spectral Projection Bounds

This module constructs $\mathbb{N}$-indexed right-singular eigenfamilies of $K^* K$ for **every**
compact operator $K$ on $L^2([0, 1])$ (proving both full Hilbert-basis existence when
$\ker K = \{0\}$ or $\mathrm{rank}(K) < \infty$ and unconditional `IsRightSingularFamily` existence
for arbitrary compact operators via orthogonal decomposition on $(\ker K)^\perp$), and completes
Lemma `\ref{lem002}` (`\eqref{lem1:e1}`, `\eqref{lem002:e2}`, and `\eqref{t2:esttilde}`) of
Griebel and Jahn (2025), `arXiv:2401.16250`.

## Main declarations

- `exists_hilbertBasis_of_injective_or_finiteRank`, `exists_isRightSingularFamily`
- `norm_fredholmOp_sq_approxSingFun_sub_le`, `inner_approxSingFun_proj_bounds`,
  `norm_approxSingFun_sub_proj_sq_le`

## Source correspondence

- `\eqref{lem1:e1}`: `norm_fredholmOp_sq_approxSingFun_sub_le`
- `\label{lem002}`, `\eqref{lem002:e2}`: `inner_approxSingFun_proj_bounds`
- `\eqref{t2:esttilde}`: `norm_approxSingFun_sub_proj_sq_le`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ContinuousLinearMap Filter Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

/-! ### Existence of Right-Singular Eigenfamilies on $L^2([0, 1])$ -/

section RightSingularExistence

private lemma countable_of_orthonormal_sep {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    {v : ι → H} (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.2 (by positivity))
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; ring
  have hnorm : 1 ≤ ‖v i - v j‖ := (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by linarith)
  rw [dist_eq_norm]; linarith

private lemma infinite_of_hilbertBasis {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hH : ¬ FiniteDimensional ℝ H) (b : HilbertBasis ι ℝ H) : Infinite ι := by
  refine not_finite_iff_infinite.mp fun hfin ↦ hH ?_
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  have hcl : (Submodule.span ℝ (Set.range b)).topologicalClosure = ⊤ := b.dense_span
  have htop : Submodule.span ℝ (Set.range b) = ⊤ := by
    rwa [(Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hcl
  have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ hfd
  exact Submodule.topEquiv.finiteDimensional

private lemma spectral_multiplicity_eq_of_compact
    (K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) (hK : IsCompactOperator K) :
    ∃ (s : Type) (b : HilbertBasis s ℝ (Lp ℝ 2 unitIccMeasure)) (nu : s → ℝ),
      (∀ i : s, (K.adjoint.comp K) (b i) = nu i • b i) ∧
      (∀ i : s, 0 ≤ nu i) ∧
      ∀ μ : ℝ, 0 < μ →
        {n : ℕ | (K.singularValue n : ℝ) ^ 2 = μ}.ncard = {i : s | nu i = μ}.ncard ∧
        {n : ℕ | (K.singularValue n : ℝ) ^ 2 = μ}.Finite ∧
        {i : s | nu i = μ}.Finite := by
  classical
  let H := Lp ℝ 2 unitIccMeasure
  let T : H →L[ℝ] H := K.adjoint.comp K
  have hTc : IsCompactOperator T := hK.clm_comp K.adjoint
  have hTsa : IsSelfAdjoint T := (isPositive_adjoint_comp_self K).isSelfAdjoint
  have hTnn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ := fun x ↦ by
    rw [comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  obtain ⟨s, b, nu₀, hb_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hTc hTsa.isSymmetric
  let nu : s → ℝ := fun i ↦ nu₀ i
  have hT_eig : ∀ i : s, T (b i) = nu i • b i := fun i ↦ by
    rw [hb_coe]; exact (hev i).apply_eq_smul
  have hnu_nn : ∀ i : s, 0 ≤ nu i := fun i ↦
    eigenvalue_nonneg_of_nonneg (Module.End.hasEigenvalue_of_hasEigenvector (hev i)) hTnn
  have hT_pair : Pairwise fun i j : s ↦ ⟪T (b i), T (b j)⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only
    rw [hT_eig i, hT_eig j, inner_smul_left, inner_smul_right,
      b.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  have hnorm_T : ∀ i : s, ‖T (b i)‖ = nu i := fun i ↦ by
    rw [hT_eig i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnu_nn i), b.orthonormal.1 i, mul_one]
  let f : ℕ → ℝ := fun n ↦ (K.singularValue n : ℝ) ^ 2
  have hf_rearr : ∀ n : ℕ, f n = TauCeti.decreasingRearrangement nu n := fun n ↦ by
    have h1 : f n = (T.singularValue n : ℝ) := by
      simpa only [f, T, ← NNReal.coe_pow] using
        congrArg NNReal.toReal (singularValue_adjoint_comp K n).symm
    rw [h1, b.singularValue_eq_decreasingRearrangement hT_pair n]
    congr 1; ext i; exact hnorm_T i
  have hnull : Tendsto nu cofinite (nhds 0) := by
    simpa only [hnorm_T] using b.orthonormal.tendsto_norm_apply_cofinite hTc
  have hfin_gt : ∀ a : ℝ, 0 < a → {i : s | a < nu i}.Finite := fun a ha ↦ by
    have hev' := hnull.eventually_lt_const ha
    rw [eventually_cofinite] at hev'
    exact hev'.subset fun i (hi : a < nu i) hlt ↦ lt_asymm hi hlt
  refine ⟨s, b, nu, hT_eig, hnu_nn, fun μ hμ ↦ ?_⟩
  have hS₀ : {i : s | μ / 2 < nu i}.Finite := hfin_gt (μ / 2) (half_pos hμ)
  let T₀ := hS₀.toFinset.filter (fun i : s ↦ nu i < μ)
  obtain ⟨a, ha_pos, ha_lt, ha_iff⟩ : ∃ a : ℝ, 0 < a ∧ a < μ ∧
      ∀ i : s, a < nu i ↔ μ ≤ nu i := by
    by_cases hT₀ : T₀.Nonempty
    · let b₀ := (T₀.image nu).max' (hT₀.image nu)
      obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (T₀.image nu) _)
      have hi₀_lt : nu i₀ < μ := (Finset.mem_filter.mp hi₀).2
      have hi₀_gt : μ / 2 < nu i₀ := hS₀.mem_toFinset.mp (Finset.mem_filter.mp hi₀).1
      have hb₀_eq : b₀ = nu i₀ := hi₀_eq.symm
      refine ⟨b₀, by linarith, by linarith, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ by linarith⟩⟩
      by_contra! hi_lt
      have hi_mem : i ∈ T₀ := Finset.mem_filter.mpr
        ⟨hS₀.mem_toFinset.mpr (show μ / 2 < nu i by linarith), hi_lt⟩
      have hle : nu i ≤ b₀ :=
        Finset.le_max' (T₀.image nu) (nu i) (Finset.mem_image_of_mem nu hi_mem)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hT₀
      refine ⟨μ / 2, half_pos hμ, half_lt_self hμ, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ by linarith⟩⟩
      by_contra! hi_lt
      have hi_mem : i ∈ T₀ := Finset.mem_filter.mpr ⟨hS₀.mem_toFinset.mpr hi, hi_lt⟩
      rw [hT₀] at hi_mem; exact Finset.notMem_empty i hi_mem
  have ha_iff_f : ∀ n : ℕ, a < f n ↔ μ ≤ f n := fun n ↦ ⟨fun hfn ↦ by
    have hpos : 0 < f n := ha_pos.trans hfn
    rw [hf_rearr n] at hpos hfn ⊢
    obtain ⟨i, hi⟩ := TauCeti.exists_eq_decreasingRearrangement hnull hpos
    rw [← hi] at hfn ⊢; exact (ha_iff i).mp hfn, fun hfn ↦ ha_lt.trans_le hfn⟩
  have hfin_a : {i : s | a < nu i}.Finite := hfin_gt a ha_pos
  have hfin_μ : {i : s | μ < nu i}.Finite := hfin_gt μ hμ
  have hIio_a : {n : ℕ | a < f n} = Set.Iio hfin_a.toFinset.card := by
    simpa only [hf_rearr] using TauCeti.setOf_lt_decreasingRearrangement ha_pos.le hfin_a
  have hIio_μ : {n : ℕ | μ < f n} = Set.Iio hfin_μ.toFinset.card := by
    simpa only [hf_rearr] using TauCeti.setOf_lt_decreasingRearrangement hμ.le hfin_μ
  have hfin_fa : {n : ℕ | a < f n}.Finite := hIio_a ▸ Set.finite_Iio _
  have hfin_fμ : {n : ℕ | μ < f n}.Finite := hIio_μ ▸ Set.finite_Iio _
  have hdiff_s : {i : s | nu i = μ} = {i : s | a < nu i} \ {i : s | μ < nu i} := by
    ext i; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, ha_iff i]
    exact ⟨fun h ↦ ⟨h.symm.le, h.not_gt⟩, fun h ↦ le_antisymm (not_lt.mp h.2) h.1⟩
  have hdiff_f : {n : ℕ | f n = μ} = {n : ℕ | a < f n} \ {n : ℕ | μ < f n} := by
    ext n; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, ha_iff_f n]
    exact ⟨fun h ↦ ⟨h.symm.le, h.not_gt⟩, fun h ↦ le_antisymm (not_lt.mp h.2) h.1⟩
  have hsub_s : {i : s | μ < nu i} ⊆ {i : s | a < nu i} := fun _ hi ↦ ha_lt.trans hi
  have hsub_f : {n : ℕ | μ < f n} ⊆ {n : ℕ | a < f n} := fun _ hi ↦ ha_lt.trans hi
  have hcard_a : {n : ℕ | a < f n}.ncard = {i : s | a < nu i}.ncard := by
    rw [hIio_a, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range,
      ← Set.ncard_eq_toFinset_card _ hfin_a]
  have hcard_μ : {n : ℕ | μ < f n}.ncard = {i : s | μ < nu i}.ncard := by
    rw [hIio_μ, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range,
      ← Set.ncard_eq_toFinset_card _ hfin_μ]
  refine ⟨?_, hdiff_f ▸ hfin_fa.sdiff, hdiff_s ▸ hfin_a.sdiff⟩
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hsub_f hfin_fa
  have h2 := Set.ncard_sdiff_add_ncard_of_subset hsub_s hfin_a
  rw [hdiff_f, hdiff_s]; omega

/-- Any compact operator on $L^2([0, 1])$ that is either injective or of finite rank admits a full
$\mathbb{N}$-indexed Hilbert basis of $L^2([0, 1])$ of eigenvectors of $K^* K$ with eigenvalues
$(\sigma_i(K)^2)_{i \in \mathbb{N}}$. -/
theorem exists_hilbertBasis_of_injective_or_finiteRank
    (K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) (hK : IsCompactOperator K)
    (hreg : LinearMap.ker (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) = ⊥ ∨
      FiniteDimensional ℝ
        (LinearMap.range (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))) :
    ∃ v : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIccMeasure),
      ∀ i : ℕ, (K.adjoint.comp K) (v i) = (K.singularValue i : ℝ) ^ 2 • v i := by
  classical
  have hH_inf : ¬ FiniteDimensional ℝ (Lp ℝ 2 unitIccMeasure) :=
    not_finiteDimensional_Lp_unitIccMeasure ℝ
  let T : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure := K.adjoint.comp K
  let f : ℕ → ℝ := fun n ↦ (K.singularValue n : ℝ) ^ 2
  obtain ⟨s, b, nu, hT_eig, hnu_nn, hncard_pos⟩ := spectral_multiplicity_eq_of_compact K hK
  have hsep : TopologicalSpace.SeparableSpace (Lp ℝ 2 unitIccMeasure) := by
    have : MeasureTheory.IsSeparable unitIccMeasure := by
      change MeasureTheory.IsSeparable (volume.restrict (Set.Icc (0 : ℝ) 1)); infer_instance
    have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    have : SecondCountableTopology (Lp ℝ 2 unitIccMeasure) :=
      MeasureTheory.Lp.SecondCountableTopology
    infer_instance
  have hs_count : Countable s := countable_of_orthonormal_sep b.orthonormal
  have hs_inf : Infinite s := infinite_of_hilbertBasis hH_inf b
  have hfib : ∀ y : ℝ, Nonempty ({n : ℕ | f n = y} ≃ {i : s | nu i = y}) := fun y ↦ by
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · have he1 : IsEmpty {n : ℕ | f n = y} := ⟨fun ⟨n, hn⟩ ↦ by
        change f n = y at hn; have : 0 ≤ f n := sq_nonneg _; linarith⟩
      have he2 : IsEmpty {i : s | nu i = y} := ⟨fun ⟨i, hi⟩ ↦ by
        change nu i = y at hi; have := hnu_nn i; linarith⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
    · rcases hreg with hker | hfin_range
      · have hkerT : LinearMap.ker (T : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) = ⊥ := by
          rw [LinearMap.ker_eq_bot']; intro x hx
          have h0 : ⟪x, T x⟫_ℝ = 0 := by rw [show T x = 0 from hx, inner_zero_right]
          rw [comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
            norm_eq_zero] at h0
          exact (LinearMap.ker_eq_bot'.mp hker) x h0
        have hnu_pos : ∀ i : s, nu i ≠ 0 := fun i hi ↦ by
          have hTi : T (b i) = 0 := by rw [hT_eig i, hi, zero_smul]
          exact b.orthonormal.ne_zero i ((LinearMap.ker_eq_bot'.mp hkerT) (b i) hTi)
        have hK_inf_rank : ∀ n : ℕ, (K.singularValue n : ℝ) ≠ 0 := fun n hn ↦ by
          have hrank : K.rank ≤ n :=
            singularValue_eq_zero_iff_rank_le.mp (NNReal.coe_eq_zero.mp hn)
          have : FiniteDimensional ℝ
              (LinearMap.range (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)) :=
            Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
          exact hH_inf (LinearEquiv.ofInjective
            (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)
            (LinearMap.ker_eq_bot.mp hker)).symm.finiteDimensional
        have he1 : IsEmpty {n : ℕ | f n = 0} := ⟨fun ⟨n, hn⟩ ↦ by
          change f n = 0 at hn; exact hK_inf_rank n (sq_eq_zero_iff.mp hn)⟩
        have he2 : IsEmpty {i : s | nu i = 0} := ⟨fun ⟨i, hi⟩ ↦ by
          change nu i = 0 at hi; exact hnu_pos i hi⟩
        exact ⟨Equiv.equivOfIsEmpty _ _⟩
      · have : FiniteDimensional ℝ
            (LinearMap.range (T : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)) := by
          have hle : LinearMap.range (T : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) ≤
              (LinearMap.range (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)).map
                (K.adjoint : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) := by
            rintro _ ⟨x, rfl⟩; exact ⟨K x, ⟨x, rfl⟩, rfl⟩
          exact Submodule.finiteDimensional_of_le hle
        have hnu_pos_fin : {i : s | 0 < nu i}.Finite := by
          let g : {i : s | 0 < nu i} →
              LinearMap.range (T : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) := fun i ↦
            ⟨b i.1, ⟨(nu i.1)⁻¹ • b i.1, by
              change T ((nu i.1)⁻¹ • b i.1) = b i.1
              rw [map_smul, hT_eig i.1, smul_smul, inv_mul_cancel₀ i.2.ne', one_smul]⟩⟩
          have hli : LinearIndependent ℝ g :=
            LinearIndependent.of_comp
              (LinearMap.range (T : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)).subtype
              (b.orthonormal.linearIndependent.comp (fun i : {i : s | 0 < nu i} ↦ i.1)
                Subtype.val_injective)
          exact Set.finite_coe_iff.mp hli.finite
        have hnu0_inf : {i : s | nu i = 0}.Infinite := fun hfin0 ↦ hs_inf.not_finite <| by
          rw [← Set.finite_univ_iff, show (Set.univ : Set s) =
              {i : s | nu i = 0} ∪ {i : s | 0 < nu i} from by
            ext i; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
            exact (eq_or_lt_of_le (hnu_nn i)).imp Eq.symm id]
          exact hfin0.union hnu_pos_fin
        have hr_le : ∀ n : ℕ,
            Module.finrank ℝ
              (LinearMap.range (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)) ≤ n →
            f n = 0 := fun n hn ↦ by
          have hrank : K.rank ≤ n := by
            change Module.rank ℝ
              (LinearMap.range (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)) ≤ n
            rw [← Module.finrank_eq_rank]; exact_mod_cast hn
          simp [f, singularValue_eq_zero_of_rank_le hrank]
        have hf0_inf : {n : ℕ | f n = 0}.Infinite :=
          (Set.Ici_infinite _).mono fun n hn ↦ hr_le n hn
        obtain ⟨_⟩ := Set.countable_infinite_iff_nonempty_denumerable.mp
          ⟨Set.to_countable _, hf0_inf⟩
        obtain ⟨_⟩ := Set.countable_infinite_iff_nonempty_denumerable.mp
          ⟨Set.to_countable _, hnu0_inf⟩
        exact ⟨Denumerable.equiv₂ _ _⟩
    · obtain ⟨hcard, hfin1, hfin2⟩ := hncard_pos y hy_pos
      let _ : Fintype {n : ℕ | f n = y} := hfin1.fintype
      let _ : Fintype {i : s | nu i = y} := hfin2.fintype
      have hcard_fin : Fintype.card {n : ℕ | f n = y} = Fintype.card {i : s | nu i = y} := by
        simpa [Set.ncard_def, Nat.card_eq_fintype_card] using hcard
      exact ⟨Fintype.equivOfCardEq hcard_fin⟩
  let e_fib : ∀ y : ℝ, {n : ℕ | f n = y} ≃ {i : s | nu i = y} := fun y ↦ Classical.choice (hfib y)
  let e : ℕ ≃ s := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e_fib).trans (Equiv.sigmaFiberEquiv nu))
  have he_val : ∀ n : ℕ, nu (e n) = f n := fun n ↦ (e_fib (f n) ⟨n, rfl⟩).2
  have hv_ortho : Orthonormal ℝ (fun n : ℕ ↦ b (e n)) := b.orthonormal.comp e e.injective
  have hv_span : (Submodule.span ℝ (Set.range fun n : ℕ ↦ b (e n)))ᗮ = ⊥ := by
    have hrange : Set.range (fun n : ℕ ↦ b (e n)) = Set.range b := by
      rw [show (fun n : ℕ ↦ b (e n)) = b ∘ e from rfl, Set.range_comp, Equiv.range_eq_univ,
        Set.image_univ]
    rw [hrange, Submodule.eq_bot_iff]
    intro x hx
    have hcl : x ∈ (Submodule.span ℝ (Set.range b)).topologicalClosureᗮ := by
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      have hcont : Continuous fun y : Lp ℝ 2 unitIccMeasure ↦ ⟪y, x⟫_ℝ :=
        continuous_id.inner continuous_const
      have hclosed : IsClosed {y : Lp ℝ 2 unitIccMeasure | ⟪y, x⟫_ℝ = 0} :=
        isClosed_eq hcont continuous_const
      have hsub : (Submodule.span ℝ (Set.range b) : Set (Lp ℝ 2 unitIccMeasure)) ⊆
          {y | ⟪y, x⟫_ℝ = 0} := fun y hy ↦ hx y hy
      exact closure_minimal hsub hclosed hu
    rw [b.dense_span, Submodule.top_orthogonal_eq_bot] at hcl
    exact hcl
  let v := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_span
  refine ⟨v, fun i ↦ ?_⟩
  have hvi : v i = b (e i) := by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  change T (v i) = f i • v i
  rw [hvi, hT_eig (e i), he_val i]

/-- **Unconditional existence of right-singular eigenfamilies**: **every** compact operator $K$ on
$L^2([0, 1])$ (regardless of whether $\ker K$ is trivial or $\mathrm{rank}(K)$ is finite) admits an
$\mathbb{N}$-indexed right-singular eigenfamily `IsRightSingularFamily K v`. -/
theorem exists_isRightSingularFamily
    (K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) (hK : IsCompactOperator K) :
    ∃ v : ℕ → Lp ℝ 2 unitIccMeasure, IsRightSingularFamily K v := by
  classical
  by_cases hfd : FiniteDimensional ℝ
      (LinearMap.range (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))
  · obtain ⟨b, hb⟩ := exists_hilbertBasis_of_injective_or_finiteRank K hK (Or.inr hfd)
    exact ⟨b, isRightSingularFamily_of_hilbertBasis K b hb⟩
  · let T : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure := K.adjoint.comp K
    let f : ℕ → ℝ := fun n ↦ (K.singularValue n : ℝ) ^ 2
    have hf_pos : ∀ n : ℕ, 0 < f n := fun n ↦ by
      refine sq_pos_of_ne_zero fun hn ↦ hfd ?_
      have hrank : K.rank ≤ n := singularValue_eq_zero_iff_rank_le.mp (NNReal.coe_eq_zero.mp hn)
      exact Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
    obtain ⟨s, b, nu, hT_eig, hnu_nn, hncard_pos⟩ := spectral_multiplicity_eq_of_compact K hK
    let Spos : Set s := {i : s | 0 < nu i}
    let nu_pos : Spos → ℝ := fun i ↦ nu i.1
    have hfib : ∀ y : ℝ, Nonempty ({n : ℕ | f n = y} ≃ {i : Spos | nu_pos i = y}) := fun y ↦ by
      rcases le_or_gt y 0 with hy_le | hy_pos
      · have he1 : IsEmpty {n : ℕ | f n = y} := ⟨fun ⟨n, hn⟩ ↦ by
          change f n = y at hn; linarith [hf_pos n]⟩
        have he2 : IsEmpty {i : Spos | nu_pos i = y} := ⟨fun ⟨i, hi⟩ ↦ by
          change nu i.1 = y at hi; have hi2 : 0 < nu i.1 := i.2; linarith⟩
        exact ⟨Equiv.equivOfIsEmpty _ _⟩
      · obtain ⟨hcard, hfin1, hfin2⟩ := hncard_pos y hy_pos
        let _ : Fintype {n : ℕ | f n = y} := hfin1.fintype
        let _ : Fintype {i : s | nu i = y} := hfin2.fintype
        have hcard_fin : Fintype.card {n : ℕ | f n = y} = Fintype.card {i : s | nu i = y} := by
          simpa [Set.ncard_def, Nat.card_eq_fintype_card] using hcard
        let e_sub : {i : s | nu i = y} ≃ {i : Spos | nu_pos i = y} :=
          { toFun := fun i ↦
              ⟨⟨i.1, by change 0 < nu i.1; rw [show nu i.1 = y from i.2]; exact hy_pos⟩, i.2⟩
            invFun := fun i ↦ ⟨i.1.1, i.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact ⟨(Fintype.equivOfCardEq hcard_fin).trans e_sub⟩
    let e_fib : ∀ y : ℝ, {n : ℕ | f n = y} ≃ {i : Spos | nu_pos i = y} :=
      fun y ↦ Classical.choice (hfib y)
    let e : ℕ ≃ Spos := (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight e_fib).trans (Equiv.sigmaFiberEquiv nu_pos))
    have he_val : ∀ n : ℕ, nu (e n).1 = f n := fun n ↦ (e_fib (f n) ⟨n, rfl⟩).2
    let g : ℕ → s := fun n ↦ (e n).1
    have hg_inj : Function.Injective g := Subtype.val_injective.comp e.injective
    refine ⟨fun n ↦ b (g n), ?_⟩
    rw [isRightSingularFamily_iff]
    refine ⟨b.orthonormal.comp g hg_inj, fun n ↦ ?_, fun x hx ↦ ?_⟩
    · change T (b (g n)) = f n • b (g n)
      rw [hT_eig (g n), he_val n]
    · have hfull : HasSum (fun i : s ↦ ⟪b i, x⟫_ℝ • b i) x := by
        simpa only [b.repr_apply_apply] using b.hasSum_repr x
      exact (hg_inj.hasSum_iff (f := fun i : s ↦ ⟪b i, x⟫_ℝ • b i) fun i hi_not ↦ by
        have hnu0 : nu i = 0 := by
          refine le_antisymm (not_lt.mp fun hpos ↦ hi_not ?_) (hnu_nn i)
          exact ⟨e.symm ⟨i, hpos⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hpos⟩)⟩
        have hbi_ker : b i ∈
            LinearMap.ker (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) := by
          rw [LinearMap.mem_ker]
          have hTi : T (b i) = 0 := by rw [hT_eig i, hnu0, zero_smul]
          have h0 : ⟪b i, T (b i)⟫_ℝ = 0 := by rw [hTi, inner_zero_right]
          rwa [comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
            norm_eq_zero] at h0
        have hinner0 : ⟪b i, x⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hx (b i) hbi_ker
        rw [hinner0, zero_smul]).mpr hfull

end RightSingularExistence

/-! ### Lemma `\ref{lem002}` (Part 2): Residual and Spectral Projection Bounds -/

section Lemma002Projection

private lemma isFiniteMeasure_unitIcc : IsFiniteMeasure unitIccMeasure := by
  change IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)); exact ⟨by simp [Real.volume_Icc]⟩

private lemma unitIcc_real_univ : unitIccMeasure.real Set.univ = 1 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1
  simp [Measure.real, Real.volume_Icc]

private lemma integral_unitIcc_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂unitIccMeasure = ∫ x in (0 : ℝ)..1, f x := by
  change ∫ x, f x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = _
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma intervalIntegrable_and_integral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [intervalIntegrable_const]
  | @insert a s ha ih =>
      obtain ⟨hsum_int, hsum_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha_int := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hsum_int, by rw [intervalIntegral.integral_add ha_int hsum_int, hsum_eq]⟩

private lemma norm_le_of_ae_abs_le {f : Lp ℝ 2 unitIccMeasure} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂unitIccMeasure, |f x| ≤ C) : ‖f‖ ≤ C := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc
  refine (Lp.norm_le_of_ae_bound hC (hf.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).trans_eq ?_
  have h1 : (measureUnivNNReal unitIccMeasure : ℝ) = 1 := by
    rw [← ENNReal.coe_toReal, coe_measureUnivNNReal, ← Measure.real_def, unitIcc_real_univ]
  rw [h1]; norm_num

private lemma sum_abs_le_sqrt_of_norm_eq_one {m : ℕ} (w : EuclideanSpace ℝ (Fin m))
    (hw : ‖w‖ = 1) : ∑ l : Fin m, |w l| ≤ Real.sqrt (m : ℝ) := by
  have hsq : (∑ l : Fin m, |w l|) ^ 2 ≤ (m : ℝ) := by
    calc (∑ l : Fin m, |w l|) ^ 2
        ≤ (Fintype.card (Fin m) : ℝ) * ∑ l : Fin m, |w l| ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (m : ℝ) * ‖w‖ ^ 2 := by
          rw [Fintype.card_fin, EuclideanSpace.norm_sq_eq]
          exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs])
      _ = (m : ℝ) := by rw [hw, one_pow, mul_one]
  exact Real.le_sqrt_of_sq_le hsq

private lemma fredholmOp_adj_comp_apply_ae (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m j : ℕ) :
    (((fredholmOp κ hκ).adjoint.comp (fredholmOp κ hκ)) (approxSingFun κ hκ m j) : ℝ → ℝ)
      =ᵐ[unitIccMeasure] fun x ↦
        ∫ y in (0 : ℝ)..1, κ y x * ∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z := by
  have hadj_ae : (adjointKernelL2 (fredholmKernelL2 κ hκ) : ℝ × ℝ → ℝ) =ᵐ[
      unitIccMeasure.prod unitIccMeasure] fun q ↦ κ q.2 q.1 := by
    filter_upwards [coeFn_adjointKernelL2 (fredholmKernelL2 κ hκ),
      (Measure.measurePreserving_swap (μ := unitIccMeasure)
        (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_fredholmKernelL2 κ hκ)] with q h1 h2
    have h2' : fredholmKernelL2 κ hκ q.swap = κ q.2 q.1 := h2
    simp only [h1, starRingEnd_apply, star_trivial, h2']
  have hw_ae : ((fredholmOp κ hκ) (approxSingFun κ hκ m j) : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun y ↦ ∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z := by
    filter_upwards [coeFn_fredholmOp κ hκ (approxSingFun κ hκ m j)] with y hy
    rw [hy, ← integral_unitIcc_eq_intervalIntegral, ← integral_unitIcc_eq_intervalIntegral]
    exact integral_congr_ae ((coeFn_approxSingFun κ hκ m j).mono fun z hz ↦ by dsimp only; rw [hz])
  have hcomp_ae := coeFn_hilbertSchmidtIntegralCLM
    (adjointKernelL2 (fredholmKernelL2 κ hκ)) ((fredholmOp κ hκ) (approxSingFun κ hκ m j))
  rw [comp_apply]
  have hadj_eq : (fredholmOp κ hκ).adjoint =
      hilbertSchmidtIntegralCLM (adjointKernelL2 (fredholmKernelL2 κ hκ)) := by
    rw [fredholmOp_def, adjoint_hilbertSchmidtIntegralCLM]
  rw [hadj_eq]
  filter_upwards [hcomp_ae, Measure.ae_ae_of_ae_prod hadj_ae] with x hx hker
  rw [hx, ← integral_unitIcc_eq_intervalIntegral]
  exact integral_congr_ae ((hker.and hw_ae).mono fun y ⟨hy1, hy2⟩ ↦ by dsimp only; rw [hy1, hy2])

private lemma continuousOn_integral_kernel_mul (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (v : ℝ → ℝ) (hv : ContinuousOn v (Set.Icc 0 1)) :
    ContinuousOn (fun y ↦ ∫ z in (0 : ℝ)..1, κ y z * v z) (Set.Icc 0 1) := by
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hκ.continuousOn
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by simp⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
    hv.norm
  let Mv : ℝ := ‖v z₀‖ + 1
  have hMv : 0 < Mv := by positivity
  intro y₀ hy₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * Mv)) (by positivity)
  refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
  have hint1 : IntervalIntegrable (fun z ↦ κ y z * v z) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((hκ.contDiffOn_snd y hy).continuousOn.mul hv).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint0 : IntervalIntegrable (fun z ↦ κ y₀ z * v z) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((hκ.contDiffOn_snd y₀ hy₀).continuousOn.mul hv).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint0]
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) 1, |κ y z * v z - κ y₀ z * v z| ≤ ε / 2 := fun z hz ↦ by
    have hp : dist (y, z) (y₀, z) < δ := by simpa [Prod.dist_eq, dist_self] using hyd
    have hκd := hδ_uc (y, z) ⟨hy, hz⟩ (y₀, z) ⟨hy₀, hz⟩ hp
    have hv_le : |v z| ≤ Mv := by
      have hmax : ‖v z‖ ≤ ‖v z₀‖ := hz₀ hz
      rw [Real.norm_eq_abs] at hmax; linarith
    calc |κ y z * v z - κ y₀ z * v z|
        = |κ y z - κ y₀ z| * |v z| := by rw [← sub_mul, abs_mul]
      _ ≤ (ε / (2 * Mv)) * Mv := mul_le_mul (le_of_lt (by simpa [Real.dist_eq] using hκd))
          hv_le (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hMv.ne']
  have hint_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (0 : ℝ))
    (b := 1) zero_le_one (f := fun z ↦ κ y z * v z - κ y₀ z * v z)
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    (hint1.sub hint0).abs intervalIntegrable_const hbound
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  linarith [hint_abs.trans hmono]

private lemma midpoint_double_sum_eq_sq_mul_approxSingFunFun (κ : ℝ → ℝ → ℝ) {m j : ℕ}
    (hj_lt : j < m) (hqt_ne : quadSingVal κ m j ≠ 0) (x : ℝ) :
    (1 / (m : ℝ) ^ 2) * ∑ l : Fin m, ∑ l' : Fin m,
        κ (midpointGrid m l') x * κ (midpointGrid m l') (midpointGrid m l) *
          approxSingFunFun κ m j (midpointGrid m l) =
      quadSingVal κ m j ^ 2 * approxSingFunFun κ m j x := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj_lt)
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
  let j' : Fin m := ⟨j, hj_lt⟩
  have hl' : ∀ l' : Fin m,
      ∑ l : Fin m, κ (midpointGrid m l') (midpointGrid m l) *
          approxSingFunFun κ m j (midpointGrid m l) =
        (m : ℝ) * Real.sqrt (m : ℝ) * (quadSingVal κ m j * quadLeftSingVec κ m j' l') := by
    intro l'
    have hmul := congrFun (quadratureMatrix_mulVec_right κ m j') l'
    simp only [Matrix.mulVec, dotProduct, quadratureMatrix_apply, Pi.smul_apply,
      smul_eq_mul] at hmul
    calc ∑ l : Fin m, κ (midpointGrid m l') (midpointGrid m l) *
            approxSingFunFun κ m j (midpointGrid m l)
        = (m : ℝ) * Real.sqrt (m : ℝ) * ∑ l : Fin m,
            (1 / (m : ℝ)) * κ (midpointGrid m l') (midpointGrid m l) *
              quadRightSingVec κ m j' l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [approxSingFunFun_midpointGrid κ hj_lt hqt_ne l]
          dsimp only [j']
          field_simp [hm_pos.ne']
      _ = (m : ℝ) * Real.sqrt (m : ℝ) * (quadSingVal κ m j * quadLeftSingVec κ m j' l') := by
          rw [hmul]
  calc (1 / (m : ℝ) ^ 2) * ∑ l : Fin m, ∑ l' : Fin m,
        κ (midpointGrid m l') x * κ (midpointGrid m l') (midpointGrid m l) *
          approxSingFunFun κ m j (midpointGrid m l)
      = (1 / (m : ℝ) ^ 2) * ∑ l' : Fin m, κ (midpointGrid m l') x *
          ∑ l : Fin m, κ (midpointGrid m l') (midpointGrid m l) *
            approxSingFunFun κ m j (midpointGrid m l) := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = (1 / (m : ℝ) ^ 2) * ∑ l' : Fin m, κ (midpointGrid m l') x *
          ((m : ℝ) * Real.sqrt (m : ℝ) * (quadSingVal κ m j * quadLeftSingVec κ m j' l')) := by
        congr 1; exact Finset.sum_congr rfl fun l' _ ↦ by rw [hl' l']
    _ = quadSingVal κ m j ^ 2 * approxSingFunFun κ m j x := by
        rw [approxSingFunFun_of_lt κ hj_lt, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        dsimp only [j']
        field_simp [hm_pos.ne', hqt_ne, hsqrt_ne]
        rw [Real.sq_sqrt hm_pos.le]; ring

/-- Sharper approximate eigenfunction residual bound with constant `(1 + √2) / 6` (`< 1 / 2`)
before the paper's rounding `(1 + √2)/6 ≤ 1/2`. -/
theorem norm_fredholmOp_sq_approxSingFun_sub_le_sharp (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m j) :
    ‖((fredholmOp κ hκ).adjoint.comp (fredholmOp κ hκ)) (approxSingFun κ hκ m j) -
        quadSingVal κ m j ^ 2 • approxSingFun κ hκ m j‖ ≤
      (1 + Real.sqrt 2) * C_K ^ 3 /
        (6 * ((fredholmOp κ hκ).singularValue j : ℝ) * (m : ℝ) ^ 2) := by
  let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
  have hj_lt : j < m := lt_of_belowSpectralCutoff hκ hm hcut
  have hσj_pos : 0 < σ j := (hcut.apply j le_rfl).1
  have hqt_pos : 0 < quadSingVal κ m j :=
    quadratureSingularValue_pos_of_belowSpectralCutoff hκ hm hcut
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC_nn : 0 ≤ C_K := hκ.nonneg
  have hC_ge : σ j ≤ C_K := fredholmOp_singularValue_le κ hκ j
  have hcont_inner : ContinuousOn
      (fun y ↦ ∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) (Set.Icc 0 1) :=
    continuousOn_integral_kernel_mul κ hκ _ (contDiffOn_approxSingFunFun hκ m j).continuousOn
  have hpointwise : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(∫ y in (0 : ℝ)..1, κ y x * ∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) -
        quadSingVal κ m j ^ 2 * approxSingFunFun κ m j x| ≤
        (1 + Real.sqrt 2) * C_K ^ 3 / (6 * σ j * (m : ℝ) ^ 2) := fun x hx ↦ by
    set I₁ : ℝ := ∫ y in (0 : ℝ)..1, κ y x *
      ((∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) -
        (1 / (m : ℝ)) * ∑ l : Fin m, κ y (midpointGrid m l) *
          approxSingFunFun κ m j (midpointGrid m l))
    set I₂ : ℝ := (1 / (m : ℝ)) * ∑ l : Fin m, approxSingFunFun κ m j (midpointGrid m l) *
      ((∫ y in (0 : ℝ)..1, κ y x * κ y (midpointGrid m l)) -
        (1 / (m : ℝ)) * ∑ l' : Fin m, κ (midpointGrid m l') x *
          κ (midpointGrid m l') (midpointGrid m l))
    have hcont_y : ∀ l : Fin m, IntervalIntegrable
        (fun y ↦ κ y x * (κ y (midpointGrid m l) *
          approxSingFunFun κ m j (midpointGrid m l))) volume 0 1 := fun l ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact ((hκ.contDiffOn_fst x hx).continuousOn.mul
        ((hκ.contDiffOn_fst _ (midpointGrid_mem_Icc m l)).continuousOn.mul
          continuousOn_const)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hcont_left : IntervalIntegrable
        (fun y ↦ κ y x * ∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact ((hκ.contDiffOn_fst x hx).continuousOn.mul
        hcont_inner).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hcont_right : IntervalIntegrable
        (fun y ↦ κ y x * ((1 / (m : ℝ)) * ∑ l : Fin m,
          κ y (midpointGrid m l) * approxSingFunFun κ m j (midpointGrid m l))) volume 0 1 := by
      have hrew : (fun y ↦ κ y x * ((1 / (m : ℝ)) * ∑ l : Fin m,
          κ y (midpointGrid m l) * approxSingFunFun κ m j (midpointGrid m l))) =
          fun y ↦ (1 / (m : ℝ)) * ∑ l : Fin m,
            κ y x * (κ y (midpointGrid m l) * approxSingFunFun κ m j (midpointGrid m l)) := by
        ext y; rw [← mul_assoc, mul_comm (κ y x), mul_assoc, Finset.mul_sum]
      rw [hrew]
      exact (intervalIntegrable_and_integral_finset_sum Finset.univ _
        fun l _ ↦ hcont_y l).1.const_mul _
    have hsplit : (∫ y in (0 : ℝ)..1, κ y x *
        ∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) -
        quadSingVal κ m j ^ 2 * approxSingFunFun κ m j x = I₁ + I₂ := by
      have hterm3 : (1 / (m : ℝ) ^ 2) * ∑ l : Fin m, ∑ l' : Fin m,
          κ (midpointGrid m l') x * κ (midpointGrid m l') (midpointGrid m l) *
            approxSingFunFun κ m j (midpointGrid m l) =
          quadSingVal κ m j ^ 2 * approxSingFunFun κ m j x :=
        midpoint_double_sum_eq_sq_mul_approxSingFunFun κ hj_lt hqt_pos.ne' x
      have hI₁_eq : I₁ = (∫ y in (0 : ℝ)..1, κ y x *
          ∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) -
          (1 / (m : ℝ)) * ∑ l : Fin m, approxSingFunFun κ m j (midpointGrid m l) *
            ∫ y in (0 : ℝ)..1, κ y x * κ y (midpointGrid m l) := by
        have hsub_y : (fun y ↦ κ y x * ((∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) -
            (1 / (m : ℝ)) * ∑ l : Fin m, κ y (midpointGrid m l) *
              approxSingFunFun κ m j (midpointGrid m l))) =
            fun y ↦ κ y x * (∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) -
              κ y x * ((1 / (m : ℝ)) * ∑ l : Fin m, κ y (midpointGrid m l) *
                approxSingFunFun κ m j (midpointGrid m l)) := by ext y; ring
        dsimp only [I₁]; rw [hsub_y, intervalIntegral.integral_sub hcont_left hcont_right]
        congr 1
        have hrew : (fun y ↦ κ y x * ((1 / (m : ℝ)) * ∑ l : Fin m,
            κ y (midpointGrid m l) * approxSingFunFun κ m j (midpointGrid m l))) =
            fun y ↦ (1 / (m : ℝ)) * ∑ l : Fin m,
              κ y x * (κ y (midpointGrid m l) * approxSingFunFun κ m j (midpointGrid m l)) := by
          ext y; rw [← mul_assoc, mul_comm (κ y x), mul_assoc, Finset.mul_sum]
        rw [hrew, intervalIntegral.integral_const_mul,
          (intervalIntegrable_and_integral_finset_sum Finset.univ _ fun l _ ↦ hcont_y l).2]
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hpull : (fun y ↦ κ y x * (κ y (midpointGrid m l) *
            approxSingFunFun κ m j (midpointGrid m l))) =
            fun y ↦ approxSingFunFun κ m j (midpointGrid m l) *
              (κ y x * κ y (midpointGrid m l)) := by ext y; ring
        rw [hpull, intervalIntegral.integral_const_mul]
      have hI₂_eq : I₂ = (1 / (m : ℝ)) * ∑ l : Fin m, approxSingFunFun κ m j (midpointGrid m l) *
            (∫ y in (0 : ℝ)..1, κ y x * κ y (midpointGrid m l)) -
          quadSingVal κ m j ^ 2 * approxSingFunFun κ m j x := by
        rw [← hterm3]; dsimp only [I₂]
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
        congr 1
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact Finset.sum_congr rfl fun l' _ ↦ by ring
      linarith [hI₁_eq, hI₂_eq]
    have hI₁_bound : |I₁| ≤ C_K ^ 3 / (6 * quadSingVal κ m j * (m : ℝ) ^ 2) := by
      have hinner : ∀ y ∈ Set.Icc (0 : ℝ) 1,
          |κ y x * ((∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) -
            (1 / (m : ℝ)) * ∑ l : Fin m, κ y (midpointGrid m l) *
              approxSingFunFun κ m j (midpointGrid m l))| ≤
            C_K ^ 3 / (6 * quadSingVal κ m j * (m : ℝ) ^ 2) := fun y hy ↦ by
        rw [abs_mul]
        have h1 : |κ y x| ≤ C_K := hκ.abs_le y hy x hx
        have h2 : |(∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) -
            (1 / (m : ℝ)) * ∑ l : Fin m, κ y (midpointGrid m l) *
              approxSingFunFun κ m j (midpointGrid m l)| ≤
            C_K ^ 2 / (6 * quadSingVal κ m j * (m : ℝ) ^ 2) := by
          have hq := abs_integral_sub_midpoint_mul_le hm
            (hκ.contDiffOn_snd y hy) (contDiffOn_approxSingFunFun hκ m j)
            (fun z hz ↦ hκ.abs_le y hy z (Set.Ioo_subset_Icc_self hz))
            (fun z hz ↦ hκ.abs_deriv_snd_le y hy z hz)
            (fun z hz ↦ hκ.abs_iteratedDeriv_snd_le y hy z hz)
            (fun z hz ↦ abs_approxSingFunFun_le hκ m j (Set.Ioo_subset_Icc_self hz))
            (fun z hz ↦ abs_deriv_approxSingFunFun_le hκ m j hz)
            (fun z hz ↦ abs_iteratedDeriv_two_approxSingFunFun_le hκ m j hz)
          refine hq.trans_eq ?_; field_simp [hqt_pos.ne', hm_pos.ne']
        calc |κ y x| * _ ≤ C_K * (C_K ^ 2 / (6 * quadSingVal κ m j * (m : ℝ) ^ 2)) :=
              mul_le_mul h1 h2 (abs_nonneg _) hκ.nonneg
          _ = C_K ^ 3 / (6 * quadSingVal κ m j * (m : ℝ) ^ 2) := by ring
      have hint_sub : IntervalIntegrable (fun y ↦ κ y x *
          ((∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) -
            (1 / (m : ℝ)) * ∑ l : Fin m, κ y (midpointGrid m l) *
              approxSingFunFun κ m j (midpointGrid m l))) volume 0 1 := by
        simpa only [mul_sub] using hcont_left.sub hcont_right
      calc |I₁| ≤ ∫ y in (0 : ℝ)..1, |κ y x *
            ((∫ z in (0 : ℝ)..1, κ y z * approxSingFunFun κ m j z) -
              (1 / (m : ℝ)) * ∑ l : Fin m, κ y (midpointGrid m l) *
                approxSingFunFun κ m j (midpointGrid m l))| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, (C_K ^ 3 / (6 * quadSingVal κ m j * (m : ℝ) ^ 2)) :=
            intervalIntegral.integral_mono_on zero_le_one hint_sub.abs
              intervalIntegrable_const hinner
        _ = C_K ^ 3 / (6 * quadSingVal κ m j * (m : ℝ) ^ 2) := by simp
    have hI₂_bound : |I₂| ≤ C_K ^ 2 / (6 * (m : ℝ) ^ 2) := by
      have hq : ∀ l : Fin m,
          |(∫ y in (0 : ℝ)..1, κ y x * κ y (midpointGrid m l)) -
            (1 / (m : ℝ)) * ∑ l' : Fin m, κ (midpointGrid m l') x *
              κ (midpointGrid m l') (midpointGrid m l)| ≤
            C_K ^ 2 / (6 * (m : ℝ) ^ 2) := fun l ↦
        (abs_integral_sub_midpoint_mul_le hm
          (hκ.contDiffOn_fst x hx) (hκ.contDiffOn_fst _ (midpointGrid_mem_Icc m l))
          (fun y hy ↦ hκ.abs_le y (Set.Ioo_subset_Icc_self hy) x hx)
          (fun y hy ↦ hκ.abs_deriv_fst_le y hy x hx)
          (fun y hy ↦ hκ.abs_iteratedDeriv_fst_le y hy x hx)
          (fun y hy ↦ hκ.abs_le y (Set.Ioo_subset_Icc_self hy) _ (midpointGrid_mem_Icc m l))
          (fun y hy ↦ hκ.abs_deriv_fst_le y hy _ (midpointGrid_mem_Icc m l))
          (fun y hy ↦ hκ.abs_iteratedDeriv_fst_le y hy _ (midpointGrid_mem_Icc m l))).trans_eq
            (by ring)
      have hsum_v : (1 / (m : ℝ)) *
          ∑ l : Fin m, |approxSingFunFun κ m j (midpointGrid m l)| ≤ 1 := by
        have hval : ∀ l : Fin m, |approxSingFunFun κ m j (midpointGrid m l)| =
            Real.sqrt (m : ℝ) * |quadRightSingVec κ m ⟨j, hj_lt⟩ l| := fun l ↦ by
          rw [approxSingFunFun_midpointGrid κ hj_lt hqt_pos.ne' l, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
        simp_rw [hval, ← Finset.mul_sum]
        calc (1 / (m : ℝ)) * (Real.sqrt (m : ℝ) *
              ∑ l : Fin m, |quadRightSingVec κ m ⟨j, hj_lt⟩ l|)
            ≤ (1 / (m : ℝ)) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
              gcongr
              exact sum_abs_le_sqrt_of_norm_eq_one _
                ((orthonormal_quadRightSingVec κ m).1 ⟨j, hj_lt⟩)
          _ = 1 := by rw [Real.mul_self_sqrt hm_pos.le, one_div_mul_cancel hm_pos.ne']
      dsimp only [I₂]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (m : ℝ)) * |∑ l : Fin m, approxSingFunFun κ m j (midpointGrid m l) *
            ((∫ y in (0 : ℝ)..1, κ y x * κ y (midpointGrid m l)) -
              (1 / (m : ℝ)) * ∑ l' : Fin m, κ (midpointGrid m l') x *
                κ (midpointGrid m l') (midpointGrid m l))|
          ≤ (1 / (m : ℝ)) * ∑ l : Fin m, |approxSingFunFun κ m j (midpointGrid m l)| *
              (C_K ^ 2 / (6 * (m : ℝ) ^ 2)) := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq l) (abs_nonneg _)
        _ = ((1 / (m : ℝ)) * ∑ l : Fin m, |approxSingFunFun κ m j (midpointGrid m l)|) *
              (C_K ^ 2 / (6 * (m : ℝ) ^ 2)) := by rw [← Finset.sum_mul, mul_assoc]
        _ ≤ 1 * (C_K ^ 2 / (6 * (m : ℝ) ^ 2)) := by gcongr
        _ = C_K ^ 2 / (6 * (m : ℝ) ^ 2) := one_mul _
    have hqt_low : σ j / Real.sqrt 2 ≤ quadSingVal κ m j := by
      have hsq : σ j ^ 2 / 2 < quadSingVal κ m j ^ 2 :=
        sq_quadratureSingularValue_gt_half_sq hκ hm hcut
      have hsq' : (σ j / Real.sqrt 2) ^ 2 ≤ quadSingVal κ m j ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; exact hsq.le
      exact (sq_le_sq₀ (by positivity) hqt_pos.le).mp hsq'
    have h1 : C_K ^ 3 / (6 * quadSingVal κ m j * (m : ℝ) ^ 2) ≤
        Real.sqrt 2 * C_K ^ 3 / (6 * σ j * (m : ℝ) ^ 2) := by
      have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      rw [show Real.sqrt 2 * C_K ^ 3 / (6 * σ j * (m : ℝ) ^ 2) =
        C_K ^ 3 / (6 * (σ j / Real.sqrt 2) * (m : ℝ) ^ 2) by
        field_simp [hsqrt2.ne', hσj_pos.ne', hm_pos.ne']]
      exact div_le_div_of_nonneg_left (pow_nonneg hC_nn 3) (by positivity)
        (by nlinarith [sq_pos_of_pos hm_pos])
    have h2 : C_K ^ 2 / (6 * (m : ℝ) ^ 2) ≤ C_K ^ 3 / (6 * σ j * (m : ℝ) ^ 2) := by
      rw [show C_K ^ 2 / (6 * (m : ℝ) ^ 2) = σ j * C_K ^ 2 / (6 * σ j * (m : ℝ) ^ 2) by
        field_simp [hσj_pos.ne']]
      gcongr
      calc σ j * C_K ^ 2 ≤ C_K * C_K ^ 2 := mul_le_mul_of_nonneg_right hC_ge (sq_nonneg C_K)
        _ = C_K ^ 3 := by ring
    rw [hsplit]
    calc |I₁ + I₂| ≤ |I₁| + |I₂| := abs_add_le I₁ I₂
      _ ≤ C_K ^ 3 / (6 * quadSingVal κ m j * (m : ℝ) ^ 2) + C_K ^ 2 / (6 * (m : ℝ) ^ 2) :=
          add_le_add hI₁_bound hI₂_bound
      _ ≤ Real.sqrt 2 * C_K ^ 3 / (6 * σ j * (m : ℝ) ^ 2) +
            C_K ^ 3 / (6 * σ j * (m : ℝ) ^ 2) := add_le_add h1 h2
      _ = (1 + Real.sqrt 2) * C_K ^ 3 / (6 * σ j * (m : ℝ) ^ 2) := by ring
  refine norm_le_of_ae_abs_le (by positivity) ?_
  filter_upwards [Lp.coeFn_sub
      (((fredholmOp κ hκ).adjoint.comp (fredholmOp κ hκ)) (approxSingFun κ hκ m j))
      (quadSingVal κ m j ^ 2 • approxSingFun κ hκ m j),
    fredholmOp_adj_comp_apply_ae κ hκ m j,
    Lp.coeFn_smul (quadSingVal κ m j ^ 2) (approxSingFun κ hκ m j),
    coeFn_approxSingFun κ hκ m j, ae_restrict_mem measurableSet_Icc]
    with x hsub hcomp hsmul hcoe hx
  rw [hsub, Pi.sub_apply, hcomp, hsmul, Pi.smul_apply, smul_eq_mul, hcoe]
  exact hpointwise x hx

/-- Approximate eigenfunction residual bound (`\eqref{lem1:e1}`): for $j < J_m$,
$\|K^* K \tilde{v}_{jm} - \tilde{\sigma}_{jm}^2 \tilde{v}_{jm}\| \le
\frac{C_K^3}{2 \sigma_j m^2}$. -/
theorem norm_fredholmOp_sq_approxSingFun_sub_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m j) :
    ‖((fredholmOp κ hκ).adjoint.comp (fredholmOp κ hκ)) (approxSingFun κ hκ m j) -
        quadSingVal κ m j ^ 2 • approxSingFun κ hκ m j‖ ≤
      C_K ^ 3 / (2 * ((fredholmOp κ hκ).singularValue j : ℝ) * (m : ℝ) ^ 2) := by
  have hsharp := norm_fredholmOp_sq_approxSingFun_sub_le_sharp κ hκ hm hcut
  have hσj_pos : 0 < ((fredholmOp κ hκ).singularValue j : ℝ) := (hcut.apply j le_rfl).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC_nn : 0 ≤ C_K := hκ.nonneg
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  calc _ ≤ (1 + Real.sqrt 2) * C_K ^ 3 /
          (6 * ((fredholmOp κ hκ).singularValue j : ℝ) * (m : ℝ) ^ 2) := hsharp
    _ ≤ 3 * C_K ^ 3 / (6 * ((fredholmOp κ hκ).singularValue j : ℝ) * (m : ℝ) ^ 2) := by
        gcongr; linarith
    _ = C_K ^ 3 / (2 * ((fredholmOp κ hκ).singularValue j : ℝ) * (m : ℝ) ^ 2) := by ring

/-- Spectral projection lower and upper bounds (Lemma `\ref{lem002}`, `\eqref{lem002:e2}`):
for $j < J_m$ and any right-singular eigenfamily `IsRightSingularFamily (fredholmOp κ hκ) v`,
with $P = P_{\mathrm{span}\{v_{\psi_-(j)}, \dots, v_{\psi_+(j)}\}}$,
$\|\tilde{v}_{jm}\|^2 - \frac{C_K^6}{c_j^2 \sigma_j^2 m^4} \le
\langle \tilde{v}_{jm}, P \tilde{v}_{jm} \rangle \le \|\tilde{v}_{jm}\|^2$. -/
theorem inner_approxSingFun_proj_bounds (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m j) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    let P := spanProj v (Set.Icc (specGroupMin σ j) (specGroupMax σ j))
    ‖approxSingFun κ hκ m j‖ ^ 2 -
        C_K ^ 6 / (specGap σ j ^ 2 * σ j ^ 2 * (m : ℝ) ^ 4) ≤
      ⟪approxSingFun κ hκ m j, P (approxSingFun κ hκ m j)⟫_ℝ ∧
      ⟪approxSingFun κ hκ m j, P (approxSingFun κ hκ m j)⟫_ℝ ≤ ‖approxSingFun κ hκ m j‖ ^ 2 := by
  intro σ P
  have hj := hcut.apply j le_rfl
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC_nn : 0 ≤ C_K := hκ.nonneg
  have hgap_pos : 0 < specGap σ j := hj.2.1
  have hσj_pos : 0 < σ j := hj.1
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hnn : ∀ l, 0 ≤ σ l := fun l ↦ NNReal.coe_nonneg _
  have hlim : Tendsto σ atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hlt1 : 2 * C_K ^ 2 / (3 * specGap σ j * (m : ℝ) ^ 2) < 1 :=
    (le_max_left _ _).trans_lt hj.2.2
  have hpert_lt : C_K ^ 2 / (3 * (m : ℝ) ^ 2) < specGap σ j / 2 := by
    rw [div_lt_one (by positivity)] at hlt1
    exact (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
  have hgap : ∀ i ∉ Set.Icc (specGroupMin σ j) (specGroupMax σ j),
      specGap σ j / 2 ≤ |σ i ^ 2 - quadSingVal κ m j ^ 2| := fun i hi ↦ by
    have h1 := specGap_le_abs_sq_sub hanti hnn hlim hj.1 hi
    have h2 : |σ j ^ 2 - quadSingVal κ m j ^ 2| ≤ C_K ^ 2 / (3 * (m : ℝ) ^ 2) :=
      abs_sq_singularValue_sub_quadSingVal_sq_le κ hκ hm j
    have htri := abs_sub_le (σ i ^ 2) (quadSingVal κ m j ^ 2) (σ j ^ 2)
    rw [abs_sub_comm (quadSingVal κ m j ^ 2) (σ j ^ 2)] at htri
    linarith
  have hw_exp : HasSum (fun i ↦ ⟪v i, approxSingFun κ hκ m j⟫_ℝ • v i) (approxSingFun κ hκ m j) :=
    hv.hasSum_of_mem_ker_orthogonal (approxSingFun_mem_ker_orthogonal κ hκ m j)
  have hlow := inner_spanProj_ge_of_spectral_gap
    ((fredholmOp κ hκ).adjoint.comp (fredholmOp κ hκ)) hv.orthonormal (fun l ↦ σ l ^ 2)
    hv.adjoint_comp_apply (r := quadSingVal κ m j ^ 2) (c := specGap σ j / 2)
    (ε := C_K ^ 3 / (2 * σ j * (m : ℝ) ^ 2)) (half_pos hj.2.1) hgap hw_exp (by positivity)
    (norm_fredholmOp_sq_approxSingFun_sub_le κ hκ hm hcut)
  have hratio : (C_K ^ 3 / (2 * σ j * (m : ℝ) ^ 2)) ^ 2 / (specGap σ j / 2) ^ 2 =
      C_K ^ 6 / (specGap σ j ^ 2 * σ j ^ 2 * (m : ℝ) ^ 4) := by
    field_simp [hgap_pos.ne', hσj_pos.ne', hm_pos.ne']
  rw [hratio] at hlow
  exact ⟨hlow, inner_spanProj_le_norm_sq v _ _⟩

/-- Squared projection residual bound (`\eqref{t2:esttilde}`):
$\|\tilde{v}_{jm} - P \tilde{v}_{jm}\|^2 \le \frac{C_K^6}{c_j^2 \sigma_j^2 m^4}$ for $j < J_m$. -/
theorem norm_approxSingFun_sub_proj_sq_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m j) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    let P := spanProj v (Set.Icc (specGroupMin σ j) (specGroupMax σ j))
    ‖approxSingFun κ hκ m j - P (approxSingFun κ hκ m j)‖ ^ 2 ≤
      C_K ^ 6 / (specGap σ j ^ 2 * σ j ^ 2 * (m : ℝ) ^ 4) := by
  intro σ P
  have h := (inner_approxSingFun_proj_bounds κ hκ hv hm hcut).1
  rw [norm_sub_spanProj_sq_eq]
  linarith

/-- Sharper squared projection residual bound with constant `(1 + √2)² / 9` (`< 2 / 3`), giving
`‖ṽ_{jm}‖² · ‖ṽ_{jm} - P ṽ_{jm}‖² ≤ C_K^6 / (c_j^2 σ_j^2 m^4)` with exact constant `1`. -/
theorem norm_approxSingFun_sub_proj_sq_le_sharp (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m j) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    let P := spanProj v (Set.Icc (specGroupMin σ j) (specGroupMax σ j))
    ‖approxSingFun κ hκ m j - P (approxSingFun κ hκ m j)‖ ^ 2 ≤
      (2 / 3 : ℝ) * (C_K ^ 6 / (specGap σ j ^ 2 * σ j ^ 2 * (m : ℝ) ^ 4)) := by
  intro σ P
  have hj := hcut.apply j le_rfl
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC_nn : 0 ≤ C_K := hκ.nonneg
  have hgap_pos : 0 < specGap σ j := hj.2.1
  have hσj_pos : 0 < σ j := hj.1
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hnn : ∀ l, 0 ≤ σ l := fun l ↦ NNReal.coe_nonneg _
  have hlim : Tendsto σ atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hlt1 : 2 * C_K ^ 2 / (3 * specGap σ j * (m : ℝ) ^ 2) < 1 :=
    (le_max_left _ _).trans_lt hj.2.2
  have hpert_lt : C_K ^ 2 / (3 * (m : ℝ) ^ 2) < specGap σ j / 2 := by
    rw [div_lt_one (by positivity)] at hlt1
    exact (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
  have hgap : ∀ i ∉ Set.Icc (specGroupMin σ j) (specGroupMax σ j),
      specGap σ j / 2 ≤ |σ i ^ 2 - quadSingVal κ m j ^ 2| := fun i hi ↦ by
    have h1 := specGap_le_abs_sq_sub hanti hnn hlim hj.1 hi
    have h2 : |σ j ^ 2 - quadSingVal κ m j ^ 2| ≤ C_K ^ 2 / (3 * (m : ℝ) ^ 2) :=
      abs_sq_singularValue_sub_quadSingVal_sq_le κ hκ hm j
    have htri := abs_sub_le (σ i ^ 2) (quadSingVal κ m j ^ 2) (σ j ^ 2)
    rw [abs_sub_comm (quadSingVal κ m j ^ 2) (σ j ^ 2)] at htri
    linarith
  have hw_exp : HasSum (fun i ↦ ⟪v i, approxSingFun κ hκ m j⟫_ℝ • v i) (approxSingFun κ hκ m j) :=
    hv.hasSum_of_mem_ker_orthogonal (approxSingFun_mem_ker_orthogonal κ hκ m j)
  have hbound := norm_sub_spanProj_sq_le_of_spectral_gap
    ((fredholmOp κ hκ).adjoint.comp (fredholmOp κ hκ)) hv.orthonormal (fun l ↦ σ l ^ 2)
    hv.adjoint_comp_apply (r := quadSingVal κ m j ^ 2) (c := specGap σ j / 2)
    (ε := (1 + Real.sqrt 2) * C_K ^ 3 / (6 * σ j * (m : ℝ) ^ 2)) (half_pos hj.2.1) hgap
    hw_exp (by positivity) (norm_fredholmOp_sq_approxSingFun_sub_le_sharp κ hκ hm hcut)
  have hconst : ((1 + Real.sqrt 2) ^ 2 / 9 : ℝ) ≤ 2 / 3 := by
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hratio : ((1 + Real.sqrt 2) * C_K ^ 3 / (6 * σ j * (m : ℝ) ^ 2)) ^ 2 /
      (specGap σ j / 2) ^ 2 =
      ((1 + Real.sqrt 2) ^ 2 / 9) * (C_K ^ 6 / (specGap σ j ^ 2 * σ j ^ 2 * (m : ℝ) ^ 4)) := by
    field_simp [hgap_pos.ne', hσj_pos.ne', hm_pos.ne']; ring
  rw [hratio] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hconst (by positivity))

end Lemma002Projection

end Papers.arxiv_2401_16250
